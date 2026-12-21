import FPLean.Spikes.SveTail.Spec

/-!
# Pinning `tailWords` to the committed sources (build-time checks)

`tailWords` (`Spec.lean`) is the predicated SVE128 tail of `vectorized_inner_sum<float>` as
disassembled from the PyTorch wheel, `kernels/torch_sum/wheel/vis_float_SVE128.raw.s`, addresses
`0x33dc7a0..0x33dc7b8` (exit `0x33dc7bc`), and the `tail` program of the co-simulation corpus,
`tests/fp_cosim/progs.txt` (whose `tail` line is `d2800000` followed by the same seven words; in the
binary, `add x6` / `sub x5` sit between the `mov x0,#0` and the block and set up `x5`/`x6`).

No binary `.so` is committed, so (unlike `Spikes/VSum/Atoms.lean`, which splices `.o` bytes with
`include_bytes%`) the pin is textual: the files are read at elaboration time with `include_str` and
the `#guard`s below fail the build if either source stops containing the words in this order.
`#guard` evaluates with the interpreter at elaboration time and leaves no declaration, proof term or
axiom behind; it is a build check, not a theorem. The words themselves enter the proofs only
through `tailWords` and the `rfl`/`decide` decode facts in `Block.lean`.
-/

set_option autoImplicit false

namespace FPLean.Spikes.SveTail

/-- Lower-case 8-digit hex rendering of a word. -/
def hex8 (w : BitVec 32) : String :=
  let s := String.ofList (Nat.toDigits 16 w.toNat)
  String.ofList (List.replicate (8 - s.length) '0') ++ s

def rawSve128 : String := include_str "../../../../kernels/torch_sum/wheel/vis_float_SVE128.raw.s"
def progsTxt : String := include_str "../../../../tests/fp_cosim/progs.txt"

/-- The disassembly lines `addr: word` for the block, as `objdump` prints them. -/
def rawLines : List String :=
  (List.range 7).zipWith (fun k (w : BitVec 32) =>
    s!" {String.ofList (Nat.toDigits 16 (0x33dc7a0 + 4 * k))}: {hex8 w}") tailWords

/-- The `tail` corpus line's word list. -/
def progsTail : String := " ".intercalate ("d2800000" :: tailWords.map hex8)

-- every word of `tailWords`, at its address, in the wheel disassembly
#guard rawLines.all (fun l => (rawSve128.splitOn l).length = 2)
-- the exit address follows the backward branch (`b.ne 0x33dc7a8`, i.e. `pcAt base 2`)
#guard (rawSve128.splitOn " 33dc7b8: 54ffff81     \tb.ne\t0x33dc7a8 <").length = 2
#guard (rawSve128.splitOn "\n 33dc7bc: ").length = 2
-- the corpus `tail` program is `mov x0,#0` followed by exactly these words
#guard (progsTxt.splitOn ("tail 10000000 x6 " ++ progsTail ++ "\n")).length = 2

end FPLean.Spikes.SveTail
