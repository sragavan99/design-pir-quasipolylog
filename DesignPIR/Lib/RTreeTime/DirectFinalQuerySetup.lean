import DesignPIR.Lib.RTreeTime.DirectFinalEntryOracle
import DesignPIR.Lib.RTreeTime.DirectScalarAssembly
import DesignPIR.Lib.RTreeTime.DirectWideAdmission

/-! Install and retain the original packed query for the final entry oracle. -/

namespace DesignPIR.Lib.RTreeTime

set_option autoImplicit false

open Cslib.WordRAM DesignPIR.WordRAM RamKit Tables TreeBuild TreeServers TwoServers

/-- The final entry oracle reads the immutable packed query from the direct input block. -/
structure DirectFinalQueryReady {r N : ℕ} (W : ℕ) (regs : DirectFinalEntryOracleRegs r)
    (query : Bits N) (x : Data r) : Prop where
  base : x.regs regs.query = 3
  length : x.regs regs.length = N
  holds : Block.HoldsList 3 (pack W query) x.mem

/-- A record invariant carrying the staged query supplies the final oracle's query contract. -/
theorem DirectFinalQueryReady.oracle_query {r N W : ℕ} {regs : DirectFinalEntryOracleRegs r}
    {query : Bits N} {ready : Data r → Prop}
    (hReady : ∀ x, ready x → DirectFinalQueryReady W regs query x) :
    ∀ x, ready x → x.regs regs.query = 3 ∧ x.regs regs.length = N ∧
      Block.HoldsList 3 (pack W query) x.mem := by
  intro x hx
  exact ⟨(hReady x hx).base, (hReady x hx).length, (hReady x hx).holds⟩

/-- The installed query survives operations that preserve its metadata and its packed words. -/
theorem DirectFinalQueryReady.frame_below {r N W H : ℕ} {regs : DirectFinalEntryOracleRegs r}
    {query : Bits N} {x y : Data r} (hx : DirectFinalQueryReady W regs query x)
    (hBase : y.regs regs.query = x.regs regs.query)
    (hLength : y.regs regs.length = x.regs regs.length)
    (hEnd : 3 + (pack W query).length ≤ H)
    (hMem : ∀ a < H, y.mem a = x.mem a) :
    DirectFinalQueryReady W regs query y :=
  ⟨hBase.trans hx.base, hLength.trans hx.length,
    hx.holds.frame (fun a _ ha => hMem a (ha.trans_le hEnd))⟩

/-- The final oracle's guard and lookup register frames preserve the installed query. -/
theorem DirectFinalQueryReady.scratch {r N W : ℕ} {regs : DirectFinalEntryOracleRegs r}
    {query : Bits N} {x y : Data r} (hx : DirectFinalQueryReady W regs query x)
    (hBase : regs.Fixed regs.query) (hLength : regs.Fixed regs.length)
    (hMem : y.mem = x.mem) (hRegs : ∀ i, regs.Fixed i → y.regs i = x.regs i) :
    DirectFinalQueryReady W regs query y :=
  ⟨(hRegs _ hBase).trans hx.base, (hRegs _ hLength).trans hx.length, hMem.symm ▸ hx.holds⟩

/-- Provider writes in a work interval above the packed query leave it available. -/
theorem DirectFinalQueryReady.frame_words {r N W work span : ℕ} {regs : DirectFinalEntryOracleRegs r}
    {query : Bits N} {x y : Data r} (hx : DirectFinalQueryReady W regs query x)
    (hBase : y.regs regs.query = x.regs regs.query)
    (hLength : y.regs regs.length = x.regs regs.length)
    (hEnd : 3 + (pack W query).length ≤ work) (hMem : FrameWords x y work span) :
    DirectFinalQueryReady W regs query y :=
  hx.frame_below hBase hLength hEnd (fun a ha => hMem a (Or.inl ha))

/-- Interpreter stack stores above the packed input preserve the query invariant. -/
theorem DirectFinalQueryReady.write {r N W H p v : ℕ} {regs : DirectFinalEntryOracleRegs r}
    {query : Bits N} {x : Data r} (hx : DirectFinalQueryReady W regs query x)
    (hEnd : 3 + (pack W query).length ≤ H) (hp : H ≤ p) :
    DirectFinalQueryReady W regs query (x.write p v) :=
  hx.frame_below rfl rfl hEnd (fun _ ha => Data.write_mem_of_ne (ha.trans_le hp).ne v)

/-- Copy the first payload address and logical query length into the oracle bank. -/
def directFinalQuerySetupCode {r : ℕ} (bank : Fin 64 → Fin r) (regs : DirectFinalEntryOracleRegs r) :
    Code Basis.standard r :=
  .seq (.op (.copy regs.query (bank 27))) (.op (.copy regs.length (bank 11)))

/-- The exclusive packed query endpoint fits the machine word, lies within the admission
frontier, and precedes the scratch region. -/
theorem direct_final_query_bounds {n t jStar W B T : ℕ} {b : Fin (t + 1)}
    (hAdmission : DirectWideAdmission n t jStar W B T b)
    (query : Bits (targetLength (firstTreeStage n) jStar (serverLeafLevel t b + 1))) :
    Fits W (3 + (pack W query).length) ∧ 3 + (pack W query).length ≤ B ∧
      3 + (pack W query).length ≤ answerLeafScratchBase .direct W n jStar (serverLeafLevel t b) := by
  have hHeader : 3 + (pack W query).length ≤ answerLeafHeader .direct W n jStar (serverLeafLevel t b) := by
    rw [length_pack hAdmission.setup.width_pos]
    exact Nat.le_add_right _ _
  exact ⟨hAdmission.setup.endpoint_fit.of_le hHeader, hHeader.trans hAdmission.setup.endpoint,
    hHeader.trans (by unfold answerLeafScratchBase; omega)⟩

/-- Install the query metadata without changing the fold state, other evaluator registers,
or any memory. -/
theorem direct_final_query_setup_execBounded {r n t jStar W B T : ℕ} {b : Fin (t + 1)}
    (bank : Fin 64 → Fin r) (regs : DirectFinalEntryOracleRegs r)
    (hDistinct : regs.query ≠ regs.length)
    (hBaseBank : ∀ i, regs.query ≠ bank i) (hLengthBank : ∀ i, regs.length ≠ bank i)
    (hAdmission : DirectWideAdmission n t jStar W B T b)
    (query : Bits (targetLength (firstTreeStage n) jStar (serverLeafLevel t b + 1))) (db : Bits n)
    {value : ℕ → Contribution (answerLeafLength n jStar (serverLeafLevel t b))}
    {i : Fin (answerLeafComponents n jStar (serverLeafLevel t b) *
      answerLeafLength n jStar (serverLeafLevel t b))} {x : Data r}
    (hx : DirectScalarFrame (W := W) bank (n :: b.val :: (pack W query ++ pack W db)) value i x) :
    ∃ y, ExecBounded W B (directFinalQuerySetupCode bank regs) x y 2 ∧
      DirectScalarFrame (W := W) bank (n :: b.val :: (pack W query ++ pack W db)) value i y ∧
      DirectFinalQueryReady W regs query y ∧ y.mem = x.mem ∧
      (∀ k, k ≠ regs.query → k ≠ regs.length → y.regs k = x.regs k) := by
  let a := x.set regs.query (x.regs (bank 27))
  let y := a.set regs.length (a.regs (bank 11))
  have ha : ExecBounded (B := Basis.standard) W B (.op (.copy regs.query (bank 27))) x a 1 :=
    ExecBounded.copy
  have hy : ExecBounded (B := Basis.standard) W B (.op (.copy regs.length (bank 11))) a y 1 :=
    ExecBounded.copy
  have hKeep (k : Fin r) (hBase : k ≠ regs.query) (hLength : k ≠ regs.length) :
      y.regs k = x.regs k :=
    (Data.set_regs_of_ne hLength _).trans (Data.set_regs_of_ne hBase _)
  have hBase : x.regs (bank 27) = 3 := hx.inputFrame.registers.firstPayload
  have hBlocks := hx.inputFrame.holds_packed_inputs hAdmission.setup.width_pos
    hAdmission.setup.endpoint_fit hAdmission.setup.endpoint
  have hFold := hx.frame_scratch hAdmission.setup.width_pos
    (fun k _ => hKeep (bank k) (hBaseBank k).symm (hLengthBank k).symm) (fun _ _ => rfl)
  refine ⟨y, ha.seq hy, hFold, ⟨?_, ?_, ?_⟩, rfl, hKeep⟩
  · exact (Data.set_regs_of_ne hDistinct _).trans ((Data.set_regs_self ..).trans hBase)
  · exact (Data.set_regs_self ..).trans ((Data.set_regs_of_ne (hBaseBank 11).symm _).trans
      hx.inputFrame.registers.queryLength)
  · exact hBase ▸ hBlocks.query_holds

end DesignPIR.Lib.RTreeTime
