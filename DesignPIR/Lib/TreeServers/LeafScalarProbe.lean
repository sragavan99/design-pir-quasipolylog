import DesignPIR.Lib.TreeServers.CallbackGlue
import DesignPIR.Lib.TreeServers.PackedProbes

/-! Run the bounded read-only leaf probes inside a separate register bank. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM RamKit TwoServers

private theorem LeafScalarFrame.transport {r W n jStar level : ℕ}
    {bank : Fin 64 → Fin r} {mode : ServerSetupMode} {input : List ℕ}
    {value : ℕ → Contribution (answerLeafLength n jStar level)}
    {i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level)}
    {x y : Data r} (hx : LeafScalarFrame (W := W) bank mode input value i x)
    (hRegs : ∀ j : Fin 64, j.val < 4 ∨ j = 5 ∨ (10 ≤ j.val ∧ j.val ≤ 31) →
      y.regs (bank j) = x.regs (bank j))
    (hIn : ∀ a < answerLeafHeader mode W n jStar level, y.mem a = x.mem a)
    (hOut : ∀ j : Fin (pack W (contributionPrefix value i.val)).length,
      y.mem (answerLeafHeader mode W n jStar level + 1 + j.val) =
        x.mem (answerLeafHeader mode W n jStar level + 1 + j.val)) :
    LeafScalarFrame (W := W) bank mode input value i y := by
  have h := hx.input_frame.registers
  refine ⟨⟨(hRegs 0 (by decide)).trans hx.fold_regs.index_eq,
    (hRegs 1 (by decide)).trans hx.fold_regs.limit_eq,
    (hRegs 2 (by decide)).trans hx.fold_regs.base_eq,
    (hRegs 5 (by decide)).trans hx.fold_regs.increment_eq⟩, ?_,
    fun j => (hOut j).trans (hx.answer_frame j), (hRegs 3 (by decide)).trans hx.coordinate⟩
  refine ⟨⟨(hRegs 10 (by decide)).trans h.stage, (hRegs 11 (by decide)).trans h.queryLength,
    (hRegs 12 (by decide)).trans h.answerLength, (hRegs 13 (by decide)).trans h.componentWidth,
    (hRegs 14 (by decide)).trans h.components, (hRegs 16 (by decide)).trans h.storedLength,
    (hRegs 26 (by decide)).trans h.databaseLength, (hRegs 27 (by decide)).trans h.firstPayload,
    (hRegs 28 (by decide)).trans h.payloadBase, (hRegs 29 (by decide)).trans h.payloadLength,
    (hRegs 30 (by decide)).trans h.header, (hRegs 31 (by decide)).trans h.answerWords⟩, ?_⟩
  intro a ha
  exact (hIn a ha).trans (hx.input_frame.inputMemory a ha)

/-- The leaf callback may write scratch above the packed answer, while retaining its
input, accumulated answer and split coordinate. -/
theorem LeafScalarFrame.of_above_answer {r W n jStar level : ℕ}
    {bank : Fin 64 → Fin r} {mode : ServerSetupMode} {input : List ℕ}
    {value : ℕ → Contribution (answerLeafLength n jStar level)}
    {i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level)}
    {x y : Data r} (hW : 0 < W) (hx : LeafScalarFrame (W := W) bank mode input value i x)
    (hRegs : ∀ j : Fin 64, j.val < 4 ∨ j = 5 ∨ (10 ≤ j.val ∧ j.val ≤ 31) →
      y.regs (bank j) = x.regs (bank j))
    (hMem : ∀ a < answerLeafHeader mode W n jStar level + 1 +
      packedWordCount W (answerLeafLength n jStar level), y.mem a = x.mem a) :
    LeafScalarFrame (W := W) bank mode input value i y := by
  refine hx.transport hRegs (fun a ha => hMem a (by omega)) ?_
  intro j
  have hj : j.val < packedWordCount W (answerLeafLength n jStar level) :=
    j.isLt.trans_le (length_pack hW (contributionPrefix value i.val)).le
  exact hMem _ (Nat.add_lt_add_left hj _)

/-- Run a native probe and copy its exact result to the fold's contribution register.
The online probe uses native result register 4 and the direct probe uses register 2. -/
def bankedLeafScalarProbeCode {r p : ℕ} (bank : Fin 64 → Fin r) (native : Fin p → Fin r)
    (result : Fin p) (probe : Code Basis.standard p) : Code Basis.standard r :=
  .seq (probe.rename native) (.op (.copy (bank 4) (native result)))

/-- A read-only bounded execution in its native bank supplies one exact leaf contribution. -/
theorem banked_leaf_scalar_probe_execBounded {r p W L n jStar level time bit : ℕ}
    {bank : Fin 64 → Fin r} {native : Fin p → Fin r} {result : Fin p}
    {probe : Code Basis.standard p} {mode : ServerSetupMode} {input : List ℕ}
    {value : ℕ → Contribution (answerLeafLength n jStar level)}
    {i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level)}
    {x : Data r} (hBank : bank.Injective) (hNative : native.Injective)
    (hSep : ∀ j k, native k ≠ bank j)
    (hx : LeafScalarFrame (W := W) bank mode input value i x)
    (hProbe : ∃ z, ExecBounded W L probe (x.comap native) z time ∧
      z.regs result = bit ∧ z.mem = x.mem) :
    ∃ y, ExecBounded W L (bankedLeafScalarProbeCode bank native result probe) x y (time + 1) ∧
      LeafScalarFrame (W := W) bank mode input value i y ∧
      y.regs (bank 4) = bit ∧ y.mem = x.mem := by
  obtain ⟨z, hz, ⟨hzBit, hzMem⟩, hzFrame⟩ := TreeMain.execBounded_rename_post (x := x) hNative hProbe
  have hzMem' : z.mem = x.mem := hzMem
  have hzLeaf : LeafScalarFrame (W := W) bank mode input value i z :=
    hx.transport (fun j _ => hzFrame (bank j) (hSep j))
      (fun a _ => congrFun hzMem' a) (fun j => congrFun hzMem' _)
  let y := z.set (bank 4) (z.regs (native result))
  have hy : ExecBounded W L (.op (.copy (bank 4) (native result)) : Code Basis.standard r) z y 1 :=
    ExecBounded.copy
  exact ⟨y, hz.seq hy, hzLeaf.set_result hBank _, (Data.set_regs_self ..).trans hzBit, hzMem'⟩

end DesignPIR.Lib.TreeServers
