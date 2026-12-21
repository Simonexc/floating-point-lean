import FPLean.Bridge.SpecFAdd32
open AsmCore Arm64 FPLean.Bridge

def toQ (x : BitVec 32) : ℚ :=
  (if sign32 x then -1 else 1) *
    (if exp32 x = 0 then (frac32 x : ℚ) * (2 : ℚ) ^ (-149 : ℤ)
     else ((2 ^ 23 + frac32 x : ℕ) : ℚ) * (2 : ℚ) ^ ((exp32 x : ℤ) - 150))
def roundEvenQ (x : ℚ) : ℤ :=
  if x - ⌊x⌋ < 1 / 2 then ⌊x⌋
  else if 1 / 2 < x - ⌊x⌋ then ⌊x⌋ + 1
  else if Even ⌊x⌋ then ⌊x⌋ else ⌊x⌋ + 1
def ulpQ (r : ℚ) : ℤ := max (Int.log 2 |r| - 23) (-149)
def rneQ (r : ℚ) : ℚ := (roundEvenQ (r / (2 : ℚ) ^ ulpQ r) : ℚ) * (2 : ℚ) ^ ulpQ r

-- returns none if OK, some msg if mismatch
def check (a b : BitVec 32) : Option String :=
  if ¬ (IsFinite32 a ∧ IsFinite32 b) then none else
  let r : BitVec 32 := (fpAdd fpFormat32 .RNE a b).1
  let s := toQ a + toQ b
  let q := rneQ s
  let fin := decide (|q| < 2^128)
  let thr := decide (|s| < 2^128 - 2^103)
  if fin != thr then some s!"thr {a.toHex} {b.toHex}" else
  if fin then
    if decide (IsFinite32 r) ∧ toQ r = q then none else some s!"val {a.toHex} {b.toHex} -> {r.toHex}"
  else if r.toNat = (if s < 0 then 0xFF800000 else 0x7F800000) then none else some s!"ovf {a.toHex} {b.toHex}"

def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2^64

def specials : List Nat := [0, 0x80000000, 1, 0x80000001, 2, 0x007FFFFF, 0x807FFFFF, 0x00800000, 0x80800000,
  0x00800001, 0x3F800000, 0xBF800000, 0x3F800001, 0x33800000, 0x33800001, 0xB3800000, 0x34000000, 0x7F7FFFFF, 0xFF7FFFFF,
  0x7F7FFFFE, 0x73800000, 0x73000000, 0x737FFFFF, 0x4B800000, 0x4B7FFFFF, 0x3F7FFFFF, 0xBF7FFFFF, 0x00FFFFFF, 0x80FFFFFF, 0x01000000, 0x0C000000, 0x0C800001]

def run (n : Nat) : Nat × List String := Id.run do
  let mut s := 12345
  let mut bad : List String := []
  let mut cnt := 0
  for a in specials do
    for b in specials do
      cnt := cnt + 1
      match check (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) with
      | some m => bad := m :: bad | none => pure ()
  for _ in [0:n] do
    s := lcg s
    let a := s / 2^32
    s := lcg s
    let mode := s % 4
    s := lcg s
    -- b: random, or near a (cancellation / close exponents)
    let b := if mode == 0 then s / 2^32
      else if mode == 1 then (a ^^^ 0x80000000) ^^^ (s / 2^32 % 2^(s % 26))
      else if mode == 2 then (a + (s / 2^40 % 2^31)) % 2^32
      else (a ^^^ 0x80000000) + (s/2^40 % 64) * 2^23 % 2^32
    cnt := cnt + 1
    match check (BitVec.ofNat 32 a) (BitVec.ofNat 32 (b % 2^32)) with
    | some m => bad := m :: bad | none => pure ()
  return (cnt, bad.take 10)

#eval run 200000
