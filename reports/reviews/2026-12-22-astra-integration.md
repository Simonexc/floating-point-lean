# Independent review of the integration-skeleton spike (vm/work 3291a69)

**NOT READY**

The conditional theorem is genuine, but **four of the 21 open region hypotheses are false as stated** for the pinned binary. Repair the interfaces and rerun the skeleton before using the estimate for funding.

All Lean filenames below are relative to `lean/FPLean/Spikes/Integration/` unless otherwise indicated. Assembly lines refer to `kernels/torch_sum/wheel/vis_float_SVE128.raw.s`.

1. **Blocker — Both tail hypotheses manufacture the initial output value.**  
   `Regions.lean:143–145,346–355,506–511`, `Judgment.lean:146–147,171`, `Compose.lean:161–175`.  
   `CutStore` requires `OutIs E s.mem E.o`. Neither `CutTail` nor `MemOK` supplies that fact. `sveTail` and `sideNoTail` nevertheless promise it. Choose a separate writable output containing `1.0`, with `E.o = +0`. Both preconditions permit this, using respectively `n = 4` and `n = 8`. Neither path writes memory (assembly 248–260, 331–332). The judgment actually derives `hout0` but never passes it to `core`. Thread this invariant through the composition using `outIs_keep` (`Compose.lean:83–85`).

2. **Blocker — `pro1` permits the pointer array to overlap the frame.**  
   `Regions.lean:121,135–150,183–190,430–441`, assembly 10,16.  
   Set `dataP = spF`, initially containing the correct two pointers, and choose different entry `x29,x30`. The `stp` overwrites both pointers before `ldp x14,x17,[x0]`. The required `Ctl` register values consequently fail. Readable pointer bytes are compatible with writable frame permissions. `Disj.ptr` already excludes this case (`Compose.lean:35`), but `Region` does not require it.

3. **Blocker — `store` permits corruption of saved registers.**  
   `Regions.lean:168–174,352–365,513–515`, assembly 261–283.  
   Set `outP = spF`, saved `fp = 0`, `E.o = +0`, vector accumulators zero and `fa` evaluating to `1.0`. The store writes `1.0` over the saved FP's low word. `CutEpi.slots.fp` simultaneously requires the original zero. Supply `Disj.out` to this region. Both separation fixes are available from the existing judgment (`Judgment.lean:155–163`) without changing T1.

4. **Should-fix — One literal exception to the contiguous-region rule.**  
   `Regions.lean:42,461–464`, `tasks/PHASE2_INTEGRATION_SPIKE.md:10–13`.  
   `prom` covers two disjoint ranges, `0x1d0–0x27c` and `0x484–0x4a4`. This is a genuine branch path (assembly 137,291–299) and already proved, so it introduces no remaining proof assumption. Document the exception. All 26 fields otherwise use the common `StepReachesExt` shape. I found no embedded flagship conclusion. `store` computes a local horizontal reduction from arbitrary incoming accumulators, without assuming `innerTree`.

5. **Note — Coverage and other assembly checks pass.**  
   `Regions.lean:36–65,212–232,313–343,367–377`.  
   I mechanically compared the table with every assembly address. Exactly 369 distinct offsets occur, `0x000` through `0x5c0` by four, including 280 open instructions. All 21 duplicated open fields match. Additional checks passed:
   - `pro3` uses the correct shifts for both masks and zeros L1–L3 (52–85). `sideLp` supplies `4,16,15` correctly (326–330).
   - `leftLoop` matches `lfReg`, its four scratch registers, 128-byte stride and `x8` bound (184–200).
   - `epi` restores the specified registers, pops 176 bytes and returns (284–290).

6. **Note — The headline and model proofs are genuine.**  
   `Judgment.lean:96–98,205–206`, `ModelValue.lean:19–32`, `ModelFlags.lean:321–370`, `AxiomCheck.lean:8–66`.  
   The conclusion resolves to the unchanged `Kernels/TorchSum/T1V2.lean:56`. Both model equalities are proved. No prohibited proof mechanisms found. Both headlines are gated, and `ci/AxiomAuditLib.lean:49–78` audits imported declarations generally. One approval discrepancy deserves clarification: `T1V2.lean:1`, `ci/approved_statements.txt:27–30` and `reports/decisions/2026-12-22-checkpoint1.md:20` still classify binary statements as proposed.

7. **Note — All five discharged fields are genuinely proved.**  
   `Open.lean:99–109,129–131`, `Shape.lean:175–178,220–224`, `Outer.lean:240–243,355–364,420–433,536–562`.  
   The construction uses `bodyLoop`, `promoteStep` and the three outer lemmas directly. `outer_iter` separately composes those same proofs. `FrameOnly` constrains changes outside the frame, and the store rule requires `j + 32 ≤ 176`. `OuterWords` checks **six** ranges, despite the report saying three. I verified all 89 words against assembly. It assumes only byte contents and sufficient length.

8. **Should-fix — Re-estimate after repairing the contracts.**  
   `reports/phase2_estimate.md:234–281`, `LOG.md:33–39`.  
   The rows sum correctly to 4.63–14 hours including code words. Raw stepping gives 2.33–5.6 hours. The extrapolation is plausible, but unbudgeted interface repairs, output preservation, SP writeback and alias-sensitive stores weaken the lower bound. Conversely, `Spikes/SveTail/Spec.lean:79–91` requires no incoming P0/FFR invariant. The 16-hour central estimate remains a guess. The 55-minute proof claim fits commits at 10:45:44 and 10:54:44 UTC. The additional 0.3 hours logged for reporting, gates and push cannot be confirmed from those timestamps.
