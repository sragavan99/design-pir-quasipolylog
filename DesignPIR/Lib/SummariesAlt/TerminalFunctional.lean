import DesignPIR.Lib.Summaries.TraceWorkspace
import DesignPIR.Lib.SummariesAlt.TraceDecodeAgreement
import DesignPIR.Lib.Summaries.PowerBasisCode
import DesignPIR.Lib.Summaries.FunctionalWeights
import DesignPIR.Lib.SummariesAlt.LagrangeRow
import DesignPIR.Lib.RamKit.FieldPower

/-! # The selected terminal functional of a truncation path -/

namespace DesignPIR.Lib.SummariesAlt

open Summaries

private theorem terminalWeight_step {jStar depth : ℕ}
    {earlier : TruncationStages jStar depth} (stage : TruncationStage (jStar + depth))
    (ρ : Fin stage.childLabels.count) (left right : TruncationTrace jStar depth earlier)
    (ν : Fin (2 ^ (depth + 1))) (ζ : StageField (jStar + (depth + 1))) (side : Bool)
    (childIndex : Fin (2 ^ depth)) (hs : splitTerminalIndex depth ν = (side, childIndex)) :
    terminalWeightFormula (depth + 1) (stages := (stage, earlier)) (ρ, left, right) ν ζ =
      terminalWeightFormula depth (if side then right else left) childIndex
        (childWeightFormula stage ρ side ζ) :=
  congrArg (fun s : Bool × Fin (2 ^ depth) =>
    terminalWeightFormula depth (if s.1 then right else left) s.2
      (childWeightFormula stage ρ s.1 ζ)) hs

private theorem terminalFactors_step {jStar depth : ℕ}
    {earlier : TruncationStages jStar depth} (stage : TruncationStage (jStar + depth))
    (ρ : Fin stage.childLabels.count) (left right : TruncationTrace jStar depth earlier)
    (ν : Fin (2 ^ (depth + 1))) (side : Bool)
    (childIndex : Fin (2 ^ depth)) (hs : splitTerminalIndex depth ν = (side, childIndex)) :
    (TruncationTrace.terminalFactors (depth + 1) (stages := (stage, earlier))
      (ρ, left, right) ν).1 =
      (TruncationTrace.terminalFactors depth (if side then right else left) childIndex).1 ∘
        stage.childTrace.childFunctional ρ side := by
  let f (s : Bool × Fin (2 ^ depth)) :=
    let (functional, entryMap) := TruncationTrace.terminalFactors depth
      (if s.1 then right else left) s.2
    (functional ∘ stage.childTrace.childFunctional ρ s.1,
      entryMap ∘ stage.childTrace.childEntries ρ s.1)
  have hf : (f (splitTerminalIndex depth ν)).1 = (f (side, childIndex)).1 :=
    congrArg (fun s => (f s).1) hs
  refine hf.trans ?_
  let child := if side then right else left
  have he (p : ((StageField (jStar + depth) →ₗ[F2] F2) → (StageField jStar →ₗ[F2] F2)) ×
        (StageEntries (jStar + depth) → StageEntries jStar)) :
      (let (functional, entryMap) := p
       (functional ∘ stage.childTrace.childFunctional ρ side,
        entryMap ∘ stage.childTrace.childEntries ρ side)).1 =
      p.1 ∘ stage.childTrace.childFunctional ρ side := by
    cases p
    rfl
  exact he (TruncationTrace.terminalFactors depth child childIndex)

/-- The terminal multiplier represents the functional of the frozen truncation trace. -/
theorem terminalWeightFormula_eq {jStar : ℕ} (depth : ℕ) {stages : TruncationStages jStar depth}
    (hstages : TruncationStages.Valid depth stages) (trace : TruncationTrace jStar depth stages)
    (ν : Fin (2 ^ depth)) : ∀ ζ : StageField (jStar + depth),
    (stageProjection jStar).comp (LinearMap.mulLeft F2 (terminalWeightFormula depth trace ν ζ)) =
      (TruncationTrace.terminalFactors depth trace ν).1
        ((stageProjection (jStar + depth)).comp (LinearMap.mulLeft F2 ζ)) := by
  induction depth with
  | zero => intro ζ; rfl
  | succ depth ih =>
    obtain ⟨stage, earlier⟩ := stages
    obtain ⟨ρ, left, right⟩ := trace
    rcases hs : splitTerminalIndex depth ν with ⟨side, childIndex⟩
    intro ζ
    have hw := terminalWeight_step stage ρ left right ν ζ side childIndex hs
    have hf := terminalFactors_step stage ρ left right ν side childIndex hs
    rw [hw, hf]
    refine (ih hstages.2.2.2 _ childIndex _).trans ?_
    exact congrArg (fun χ =>
      (TruncationTrace.terminalFactors depth (if side then right else left) childIndex).1 χ)
      (childWeightFormula_eq stage hstages.2.1 ρ side ζ)


open Cslib.WordRAM RamKit
open DesignPIR.Lib.TreeMain

private theorem execBoundedExact_op_of_exec {B : Basis} {r W L : ℕ} {o : Op B r} {x y : Data r}
    (h : Exec W (.op o) x y 1) (ha : o.BoundedAccess L x) :
    ExecBoundedExact W L (.op o) x y 1 := by
  cases h with
  | op h => exact .op ha h

private def linearSteps {B : Basis} {r : ℕ} : Code B r → ℕ
  | .seq a b => linearSteps a + linearSteps b
  | _ => 1

private theorem execBoundedExact_linearSeq {B : Basis} {r W L : ℕ} {a b : Code B r} {x y z : Data r}
    (ha : ExecBoundedExact W L a x y (linearSteps a))
    (hb : ExecBoundedExact W L b y z (linearSteps b)) :
    ExecBoundedExact W L (.seq a b) x z (linearSteps (.seq a b)) :=
  .seq ha hb

private theorem execBounded_of_linear {B : Basis} {r W L T : ℕ} {c : Code B r} {x y : Data r}
    (h : ExecBoundedExact W L c x y (linearSteps c)) (hT : linearSteps c ≤ T) :
    ExecBounded W L c x y T := ⟨_, hT, h⟩


private def rowBank (r : Fin 20) : Fin 40 := ⟨r.val, by omega⟩

private def inverseBank : Fin 16 → Fin 40 :=
  ![9, 21, 3, 4, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]

private def dotBank : Fin 20 → Fin 40 :=
  ![2, 38, 37, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]

private def weightMulBank : Fin 9 → Fin 40 := ![24, 8, 3, 4, 39, 30, 31, 32, 33]

private theorem rowBank_injective : rowBank.Injective := by
  intro a b h
  exact Fin.ext (congrArg (fun s : Fin 40 => s.val) h)

private theorem inverseBank_injective : inverseBank.Injective := by decide

private theorem dotBank_injective : dotBank.Injective := by decide

private theorem weightMulBank_injective : weightMulBank.Injective := by decide

private def dotCountCode : Code Basis.standard 40 :=
  .seq (.op (.const 35 1)) (.op (Op.bin .add 38 1 35))

/-- Compute one interpolation weight from a list of the other nodes and a row of
functional values on successive powers of the generator. Registers 0 through 4
hold the node base, node count, coefficient scratch base, modulus and field degree.
Register 36 holds the interpolation point and register 37 holds the functional row
base. Register 39 receives the weight. -/
def interpolationWeightCode : Code Basis.standard 40 :=
  .seq (lagrangeRowCode.rename rowBank) <|
  .seq (.op (.copy 8 36)) <|
  .seq (lagrangeDenominatorCode.rename rowBank) <|
  .seq (fieldInverseCode.rename inverseBank) <|
  .seq dotCountCode <|
  .seq (functionalRowDotCode.rename dotBank) (fieldMulCode.rename weightMulBank)

/-- Instruction budget for the prepared interpolation routine. -/
def interpolationWeightBudget (j M : ℕ) : ℕ :=
  let d := stageFieldDegree j
  lagrangeRowBudget j M + 1 + (M * (11 * d + 15) + 5) +
    ((22 * d + 26) * d + 10) + 2 + (9 * (M + 1) + 5) + (11 * d + 6)

private def interpolationInput (r : Fin 40) : Prop :=
  r.val < 5 ∨ r = 36 ∨ r = 37

private instance (r : Fin 40) : Decidable (interpolationInput r) := by
  unfold interpolationInput
  infer_instance

private theorem rowBank_input : ∀ r, interpolationInput (rowBank r) → r.val < 5 := by decide

private theorem inverseBank_input : ∀ r, interpolationInput (inverseBank r) → r = 2 ∨ r = 3 := by decide

private theorem dotBank_input : ∀ r, interpolationInput (dotBank r) → r.val < 5 := by decide

private theorem weightMulBank_input :
    ∀ r, interpolationInput (weightMulBank r) → r = 2 ∨ r = 3 := by decide

private theorem preservedRegisters_of_rename {n r : ℕ} {bank : Fin n → Fin r}
    {P : Fin n → Prop} {Q : Fin r → Prop} {x y : Data r}
    (hinput : ∀ i, Q (bank i) → P i)
    (hcall : ∀ i, P i → (y.comap bank).regs i = (x.comap bank).regs i)
    (hframe : ∀ i, (∀ k, bank k ≠ i) → y.regs i = x.regs i) :
    ∀ i, Q i → y.regs i = x.regs i := by
  intro i hi
  by_cases h : ∃ k, bank k = i
  · obtain ⟨k, rfl⟩ := h
    exact hcall k (hinput k hi)
  · exact hframe i (fun k hk => h ⟨k, hk⟩)

/-- Execute one interpolation weight. The selected point is excluded from the input
node list, which guarantees a nonzero denominator. The coefficient row is the only
memory region written, and all seven input registers are preserved. -/
theorem interpolationWeightCode_exec_bounded {K : Type*} [Field K] [Algebra F2 K]
    {j W L : ℕ} (hW : stageFieldDegree j < W) (x : Data 40) (θ : K) (ψ : K →ₗ[F2] F2)
    (others : List (StageField j)) (point : StageField j) (hnot : point ∉ others)
    (hcount : x.regs 1 = others.length) (hm : x.regs 3 = stageModulus j)
    (hd : x.regs 4 = stageFieldDegree j) (hp : x.regs 36 = stageWord j point)
    (hnodeAddr : Fits W (x.regs 0 + others.length))
    (hrowAddr : Fits W (x.regs 2 + others.length + 1))
    (hweightAddr : Fits W (x.regs 37 + (others.length + 1)))
    (hnodeBound : x.regs 0 + others.length ≤ L)
    (hrowBound : x.regs 2 + others.length + 1 ≤ L)
    (hweightBound : x.regs 37 + (others.length + 1) ≤ L)
    (hsepNode : x.regs 0 + others.length ≤ x.regs 2 ∨ x.regs 2 + others.length < x.regs 0)
    (hsepWeight : x.regs 37 + (others.length + 1) ≤ x.regs 2 ∨
      x.regs 2 + others.length < x.regs 37)
    (hwords : ∀ i (hi : i < others.length), x.mem (x.regs 0 + i) = stageWord j others[i])
    (hweights : ∀ i ≤ others.length, x.mem (x.regs 37 + i) = (ψ (θ ^ i)).val) :
    ∃ y, ExecBounded W L interpolationWeightCode x y (interpolationWeightBudget j others.length) ∧
      y.regs 39 = stageWord j (interpolationWeightRow θ ψ others point) ∧
      (∀ r : Fin 40, (r.val < 5 ∨ r = 36 ∨ r = 37) → y.regs r = x.regs r) ∧
      (∀ a, a < x.regs 2 ∨ x.regs 2 + others.length < a → y.mem a = x.mem a) := by
  let M := others.length
  let denominator := (others.map (fun z => point - z)).prod
  have hdenNonzero : denominator ≠ 0 := by
    apply List.prod_ne_zero
    rintro h
    obtain ⟨z, hz, he⟩ := List.mem_map.mp h
    exact hnot (sub_eq_zero.mp he ▸ hz)
  have hsmallRow : Fits W (x.regs 2 + M) :=
    hrowAddr.of_le (by omega)
  obtain ⟨a, ha, ⟨harow, haregs, hamem⟩, haframe⟩ :=
    execBounded_rename_post rowBank_injective
      (lagrangeRowCode_exec_bounded (L := L) hW (x.comap rowBank) others hcount hm hd hnodeAddr hsmallRow hnodeBound (by change x.regs 2 + M < L; omega) hsepNode hwords)
  have haKeep := preservedRegisters_of_rename rowBank_input haregs haframe
  have haMem (i : ℕ) (hi : i < x.regs 2 ∨ x.regs 2 + M < i) : a.mem i = x.mem i :=
    hamem i hi
  let b := a.set 8 (stageWord j point)
  have hb : ExecBounded (B := Basis.standard) W L (.op (.copy 8 36)) a b 1 := by
    have hb36 : a.regs 36 = stageWord j point := (haKeep 36 (by decide)).trans hp
    simpa only [b, hb36] using
      (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (d := 8) (s := 36) (x := a))
  have hbKeep (r : Fin 40) (hr : interpolationInput r) : b.regs r = x.regs r := by
    have hn : r ≠ 8 := fun h => (by decide : ¬ interpolationInput 8) (h ▸ hr)
    exact (Data.set_regs_of_ne hn _).trans (haKeep r hr)
  have hbRead (i : ℕ) (hi : i < M) :
      b.mem ((b.comap rowBank).regs 0 + i) = stageWord j others[i] := by
    change a.mem (b.regs 0 + i) = _
    rw [hbKeep 0 (by decide), haMem (x.regs 0 + i) (by omega)]
    exact hwords i hi
  have hbAddr : Fits W ((b.comap rowBank).regs 0 + M) := by
    change Fits W (b.regs 0 + M)
    rw [hbKeep 0 (by decide)]
    exact hnodeAddr
  obtain ⟨c, hc, ⟨hcden, hcregs, _, hcmem⟩, hcframe⟩ :=
    execBounded_rename_post rowBank_injective
      (lagrangeDenominatorCode_exec_bounded (L := L) hW (b.comap rowBank) others point
        ((hbKeep 1 (by decide)).trans hcount) ((hbKeep 3 (by decide)).trans hm)
        ((hbKeep 4 (by decide)).trans hd) (show b.regs 8 = stageWord j point from
          Data.set_regs_self a 8 (stageWord j point)) hbAddr (by change b.regs 0 + M ≤ L; rwa [hbKeep 0 (by decide)]) hbRead)
  have hcKeep (r : Fin 40) (hr : interpolationInput r) : c.regs r = x.regs r :=
    (preservedRegisters_of_rename rowBank_input hcregs hcframe r hr).trans (hbKeep r hr)
  obtain ⟨d, hdinv, ⟨hdinvWord, hdmod, hddegree, hdmem⟩, hdframe⟩ :=
    ExecWithin.rename_post inverseBank_injective
      (stage_word_inverse_code_exec_within j (x := c.comap inverseBank) hW denominator
        hcden hdenNonzero ((hcKeep 3 (by decide)).trans hm) ((hcKeep 4 (by decide)).trans hd))
  have hdKeep (r : Fin 40) (hr : interpolationInput r) : d.regs r = x.regs r := by
    apply Eq.trans ?_ (hcKeep r hr)
    refine preservedRegisters_of_rename inverseBank_input (fun s hs => ?_) hdframe r hr
    rcases hs with rfl | rfl
    · exact hdmod.trans ((hcKeep 3 (by decide)).trans hm).symm
    · exact hddegree.trans ((hcKeep 4 (by decide)).trans hd).symm
  let e := (d.set 35 1).set 38 (M + 1)
  have he : ExecBounded W L dotCountCode d e 2 := by
    have hone : Fits W 1 := Nat.one_lt_two_pow (by omega)
    have hlen : Fits W (M + 1) := hrowAddr.of_le (by omega)
    have hlenReg : d.regs 1 = M := (hdKeep 1 (by decide)).trans hcount
    unfold dotCountCode
    refine ExecBounded.of_execWithin_regOnly (by decide) ?_
    wram_exec [e, hone, hlen, hlenReg]
  have heKeep (r : Fin 40) (hr : interpolationInput r) : e.regs r = x.regs r := by
    have hn : r ≠ 35 := fun h => (by decide : ¬ interpolationInput 35) (h ▸ hr)
    have hm' : r ≠ 38 := fun h => (by decide : ¬ interpolationInput 38) (h ▸ hr)
    simp only [e, Data.set_regs_of_ne hm', Data.set_regs_of_ne hn, hdKeep r hr]
  have heCount : (e.comap dotBank).regs 1 = M + 1 := by
    change e.regs 38 = _
    exact Data.set_regs_self _ _ _
  have heRowBase : (e.comap dotBank).regs 0 = x.regs 2 := heKeep 2 (by decide)
  have heWeightBase : (e.comap dotBank).regs 2 = x.regs 37 := heKeep 37 (by decide)
  have heMem : e.mem = a.mem := hdmem.trans hcmem
  have heRowAddr : Fits W ((e.comap dotBank).regs 0 + (e.comap dotBank).regs 1) := by
    rw [heRowBase, heCount, ← Nat.add_assoc]
    exact hrowAddr
  have heWeightAddr : Fits W ((e.comap dotBank).regs 2 + (e.comap dotBank).regs 1) := by
    rw [heWeightBase, heCount]
    exact hweightAddr
  have heRow : ∀ i < (e.comap dotBank).regs 1,
      (e.comap dotBank).mem ((e.comap dotBank).regs 0 + i) = stageWord j (nodalRow others i) := by
    rw [heCount, heRowBase]
    intro i hi
    change e.mem (x.regs 2 + i) = _
    rw [heMem]
    exact harow i (by omega)
  have heWeight : ∀ i < (e.comap dotBank).regs 1,
      (e.comap dotBank).mem ((e.comap dotBank).regs 2 + i) = (ψ (θ ^ i)).val := by
    rw [heCount, heWeightBase]
    intro i hi
    change e.mem (x.regs 37 + i) = _
    rw [heMem, haMem (x.regs 37 + i) (by omega)]
    exact hweights i (by omega)
  obtain ⟨f, hf, ⟨hfdot, hfregs, hfmem⟩, hfframe⟩ :=
    execBounded_rename_post dotBank_injective
      (functionalRowDotCode_exec_bounded (L := L) hW.le (e.comap dotBank) (nodalRow others) (fun i => ψ (θ ^ i))
        heRowAddr heWeightAddr
        (by rw [heRowBase, heCount, ← Nat.add_assoc]; exact hrowBound)
        (by rw [heWeightBase, heCount]; exact hweightBound) heRow heWeight)
  have hfKeep (r : Fin 40) (hr : interpolationInput r) : f.regs r = x.regs r :=
    (preservedRegisters_of_rename dotBank_input (fun s hs => hfregs s (Or.inl hs))
      hfframe r hr).trans (heKeep r hr)
  have hfInv : f.regs 24 = stageWord j denominator⁻¹ :=
    (hfframe 24 (by decide)).trans
      ((Data.set_regs_of_ne (by decide : (24 : Fin 40) ≠ 38) _).trans
        ((Data.set_regs_of_ne (by decide : (24 : Fin 40) ≠ 35) _).trans hdinvWord))
  rw [heCount] at hf hfdot
  obtain ⟨y, hy, ⟨hyWeight, hymod, hydeg, hymem⟩, hyframe⟩ :=
    ExecWithin.rename_post weightMulBank_injective
      (stage_word_mul_code_exec_within j (x := f.comap weightMulBank) hW _ _ hfInv hfdot
        ((hfKeep 3 (by decide)).trans hm) ((hfKeep 4 (by decide)).trans hd))
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · exact (ha.seq (hb.seq (hc.seq ((ExecBounded.of_execWithin_regOnly (by decide) hdinv).seq
      (he.seq (hf.seq (ExecBounded.of_execWithin_regOnly (by decide) hy))))))).mono
      (by simp only [interpolationWeightBudget, M]; omega)
  · rw [interpolationWeightRow_eq_inv_mul_dot]
    exact hyWeight
  · intro r hr
    apply Eq.trans ?_ (hfKeep r hr)
    refine preservedRegisters_of_rename weightMulBank_input (fun s hs => ?_) hyframe r hr
    rcases hs with rfl | rfl
    · exact hymod.trans ((hfKeep 3 (by decide)).trans hm).symm
    · exact hydeg.trans ((hfKeep 4 (by decide)).trans hd).symm
  · intro addr haddr
    exact (congrFun (hymem.trans (hfmem.trans heMem)) addr).trans (hamem addr haddr)

theorem interpolationWeightCode_exec {K : Type*} [Field K] [Algebra F2 K]
    {j W : ℕ} (hW : stageFieldDegree j < W) (x : Data 40) (θ : K) (ψ : K →ₗ[F2] F2)
    (others : List (StageField j)) (point : StageField j) (hnot : point ∉ others)
    (hcount : x.regs 1 = others.length) (hm : x.regs 3 = stageModulus j)
    (hd : x.regs 4 = stageFieldDegree j) (hp : x.regs 36 = stageWord j point)
    (hnodeAddr : Fits W (x.regs 0 + others.length))
    (hrowAddr : Fits W (x.regs 2 + others.length + 1))
    (hweightAddr : Fits W (x.regs 37 + (others.length + 1)))
    (hsepNode : x.regs 0 + others.length ≤ x.regs 2 ∨ x.regs 2 + others.length < x.regs 0)
    (hsepWeight : x.regs 37 + (others.length + 1) ≤ x.regs 2 ∨
      x.regs 2 + others.length < x.regs 37)
    (hwords : ∀ i (hi : i < others.length), x.mem (x.regs 0 + i) = stageWord j others[i])
    (hweights : ∀ i ≤ others.length, x.mem (x.regs 37 + i) = (ψ (θ ^ i)).val) :
    ∃ y, ExecWithin W interpolationWeightCode x y (interpolationWeightBudget j others.length) ∧
      y.regs 39 = stageWord j (interpolationWeightRow θ ψ others point) ∧
      (∀ r : Fin 40, (r.val < 5 ∨ r = 36 ∨ r = 37) → y.regs r = x.regs r) ∧
      (∀ a, a < x.regs 2 ∨ x.regs 2 + others.length < a → y.mem a = x.mem a) := by
  obtain ⟨y, hy, hpost⟩ := interpolationWeightCode_exec_bounded (L := 2 ^ W) hW x θ ψ others point hnot
    hcount hm hd hp hnodeAddr hrowAddr hweightAddr hnodeAddr.le hrowAddr.le hweightAddr.le
    hsepNode hsepWeight hwords hweights
  exact ⟨y, hy.toExecWithin, hpost⟩

private theorem splitTerminalIndex_nat (depth : ℕ) (ν : Fin (2 ^ (depth + 1))) :
    (splitTerminalIndex depth ν).1 = decide (2 ^ depth ≤ (ν : ℕ)) ∧
      (splitTerminalIndex depth ν).2.val =
        if (ν : ℕ) < 2 ^ depth then (ν : ℕ) else (ν : ℕ) - 2 ^ depth := by
  let t := 2 ^ depth
  let i : Fin (t + t) := Fin.cast (by simp [t, pow_succ]; omega) ν
  let read : Fin (t + t) → Bool × Fin t :=
    Fin.addCases (motive := fun _ => Bool × Fin t) (fun k => (false, k)) (fun k => (true, k))
  change (read i).1 = _ ∧ (read i).2.val = _
  have hi : i.val = ν.val := rfl
  by_cases h : ν.val < t
  · let l : Fin t := ⟨ν.val, h⟩
    have hil : i = Fin.castAdd t l := Fin.ext hi
    rw [hil]
    simp only [read, Fin.addCases_left]
    simp [l, h, Nat.not_le_of_gt h, ← show t = 2 ^ depth from rfl]
  · have hs : t ≤ ν.val := Nat.le_of_not_gt h
    have hν : ν.val < t + t := hi ▸ i.isLt
    let r : Fin t := ⟨ν.val - t, by omega⟩
    have hir : i = Fin.natAdd t r := Fin.ext (by simp [hi, r]; omega)
    rw [hir]
    simp only [read, Fin.addCases_right]
    simp [r, h, hs, ← show t = 2 ^ depth from rfl]

/-- The decoded arithmetic rows track the same branching shape as the frozen trace.
The local relation supplies the correspondence between the fields of a decoded node and
the child label at that node. -/
def FunctionalWorkspace
    (nodeMatches : ∀ {j}, (stage : TruncationStage j) → Fin stage.childLabels.count → DecodedNode → Prop)
    {jStar : ℕ} : (depth : ℕ) → {stages : TruncationStages jStar depth} →
      TruncationTrace jStar depth stages → DecodedPath → Prop
  | 0, _, _, .terminal _ => True
  | depth + 1, (stage, _), (ρ, left, right), .node row l r =>
    row.precedingStage = jStar + depth ∧ row.lowerings.length = jStar + depth ∧
      nodeMatches stage ρ row ∧ FunctionalWorkspace nodeMatches depth left l ∧
      FunctionalWorkspace nodeMatches depth right r
  | _, _, _, _ => False

private theorem workspaceWords_node (row : DecodedNode) (left right : DecodedPath) :
    (DecodedPath.node row left right).workspaceWords =
      row.words ++ left.workspaceWords ++ right.workspaceWords := by
  simp [DecodedPath.workspaceWords, DecodedPath.preorderRows, List.flatMap_append, List.append_assoc]

/-- The two children of a decoded nonterminal have equal workspace lengths, as given by the
logical stage schedule. -/
theorem FunctionalWorkspace.length_words
    {nodeMatches : ∀ {j}, (stage : TruncationStage j) → Fin stage.childLabels.count → DecodedNode → Prop}
    {jStar : ℕ} (depth : ℕ) {stages : TruncationStages jStar depth}
    (trace : TruncationTrace jStar depth stages) (path : DecodedPath)
    (h : FunctionalWorkspace nodeMatches depth trace path) :
    path.workspaceWords.length = nodeWorkspaceWords jStar depth := by
  induction depth generalizing path with
  | zero =>
    cases path with
    | terminal _ => rfl
    | node _ _ _ => exact False.elim h
  | succ depth ih =>
    obtain ⟨stage, earlier⟩ := stages
    obtain ⟨ρ, left, right⟩ := trace
    cases path with
    | terminal _ => exact False.elim h
    | node row l r =>
      obtain ⟨_, hrow, _, hl, hr⟩ := h
      rw [workspaceWords_node, List.length_append, List.length_append, DecodedNode.length_words,
        hrow, ih left l hl, ih right r hr, nodeWorkspaceWords]
      omega

/-- A node and the validity and node-choice facts needed by its arithmetic evaluator. -/
def CanonicalFunctionalNode {j : ℕ} (stage : TruncationStage j)
    (ρ : Fin stage.childLabels.count) (row : DecodedNode) : Prop :=
  row = decodedNodeOfTrace stage ρ ∧ stage.expansionTrace.Valid ∧ stage.childTrace.Valid ∧
    stage.expansionTrace.UsesNodes canonicalNodeChoice ∧ stage.childTrace.nodes = canonicalNodeChoice.child j

/-- The canonical arithmetic tree records each selected node's frozen header and
lowering words, together with the local validity of the common stages. -/
theorem canonicalFunctionalWorkspace {jStar : ℕ} (depth : ℕ)
    {stages : TruncationStages jStar depth} (hvalid : TruncationStages.Valid depth stages)
    (hnodes : TruncationStages.UsesNodes canonicalNodeChoice depth stages)
    (trace : TruncationTrace jStar depth stages) :
    FunctionalWorkspace CanonicalFunctionalNode depth trace (decodedPathOfTrace depth trace) := by
  induction depth with
  | zero => exact True.intro
  | succ depth ih =>
    obtain ⟨stage, earlier⟩ := stages
    obtain ⟨ρ, left, right⟩ := trace
    exact ⟨decodedNodeOfTrace_stage stage ρ, decodedNodeOfTrace_lowering_count stage ρ,
      ⟨rfl, hvalid.2.1, hvalid.2.2.1, hnodes.1, hnodes.2.1⟩,
      ih hvalid.2.2.2 hnodes.2.2 left, ih hvalid.2.2.2 hnodes.2.2 right⟩

/-- The words of a decoded subtree are stored consecutively starting at its base address. -/
def HasWorkspaceWords (mem : ℕ → ℕ) (base : ℕ) (words : List ℕ) : Prop :=
  ∀ i (hi : i < words.length), mem (base + i) = words[i]

private theorem HasWorkspaceWords.append_left {mem : ℕ → ℕ} {base : ℕ} {l r : List ℕ}
    (h : HasWorkspaceWords mem base (l ++ r)) : HasWorkspaceWords mem base l := by
  intro i hi
  rw [h i (by simp only [List.length_append]; omega), List.getElem_append_left hi]

private theorem HasWorkspaceWords.append_right {mem : ℕ → ℕ} {base : ℕ} {l r : List ℕ}
    (h : HasWorkspaceWords mem base (l ++ r)) : HasWorkspaceWords mem (base + l.length) r := by
  intro i hi
  rw [Nat.add_assoc, h (l.length + i) (by simp only [List.length_append]; omega),
    List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]

private def terminalLoopInit : Code Basis.standard 64 :=
  .seq (.op (.const 6 0)) <|
  .seq (.op (.const 7 1)) (.op (Op.bin .shiftLeft 5 7 2))

private def terminalBranchPrep : Code Basis.standard 64 :=
  .seq (.op (.load 8 0)) <|
  .seq (.op (.const 9 5)) <|
  .seq (.op (Op.bin .mul 9 9 8)) <|
  .seq (.op (.const 13 9)) <|
  .seq (.op (Op.bin .add 9 13 9)) <|
  .seq (.op (Op.bin .sub 11 1 9)) <|
  .seq (.op (Op.bin .shiftRight 11 11 7)) <|
  .seq (.op (Op.bin .add 12 0 9)) <|
  .op (Op.bin .shiftRight 5 5 7)

private def terminalBranchRight : Code Basis.standard 64 :=
  .seq (.op (.const 10 1)) <|
  .seq (.op (Op.bin .sub 3 3 5)) (.op (Op.bin .add 12 12 11))

private def terminalSelectBranch : Code Basis.standard 64 :=
  .seq terminalBranchPrep (.branch (.lt 3 5) (.op (.const 10 0)) terminalBranchRight)

private def terminalAdvance : Code Basis.standard 64 :=
  .seq (.op (.copy 0 12)) <|
  .seq (.op (.copy 1 11)) (.op (Op.bin .sub 2 2 7))

private def terminalLoopBody (step : Code Basis.standard 64) : Code Basis.standard 64 :=
  .seq terminalSelectBranch (.seq step terminalAdvance)

/-- Follow one branch of the decoded preorder workspace. Registers 0 to 4 initially contain
the base and length of the workspace, depth, terminal index and incoming multiplier.
The local step reads the current base in register 0, preceding stage in 8, branch bit in
10 and multiplier in 4. It replaces the multiplier in register 4. -/
def terminalFunctionalCode (step : Code Basis.standard 64) : Code Basis.standard 64 :=
  .seq terminalLoopInit (.loop (.lt 6 2) (terminalLoopBody step))

private def terminalLoopBudget (cost : ℕ → ℕ) (jStar : ℕ) : ℕ → ℕ
  | 0 => 2
  | depth + 1 => cost (jStar + depth) + 19 + terminalLoopBudget cost jStar depth

/-- Traversal costs three initialization instructions, then one step and at most 19
control instructions per nonterminal on the selected branch, and a two-instruction exit. -/
def terminalFunctionalBudget (cost : ℕ → ℕ) (jStar depth : ℕ) : ℕ :=
  3 + terminalLoopBudget cost jStar depth

private theorem prepStageHead {mem : ℕ → ℕ} {start : ℕ} {row : DecodedNode}
    (h : HasWorkspaceWords mem start row.words) :
    mem start = row.precedingStage := by
  simpa only [Nat.add_zero, DecodedNode.words, List.cons_append, List.getElem_cons_zero] using
    h 0 (by rw [DecodedNode.length_words]; omega)

/-- Execute the preorder branch selection using only the subtree length and logical depth. -/
private theorem terminalSelectBranch_exec_bounded {W L jStar depth : ℕ} (x : Data 64)
    (ν : Fin (2 ^ (depth + 1))) (row : DecodedNode)
    (hx1 : x.regs 1 = nodeWorkspaceWords jStar (depth + 1)) (hx3 : x.regs 3 = ν.val)
    (hx5 : x.regs 5 = 2 ^ (depth + 1)) (hx7 : x.regs 7 = 1)
    (hhead : x.mem (x.regs 0) = row.precedingStage) (hstage : row.precedingStage = jStar + depth)
    (haddr : Fits W (x.regs 0 + nodeWorkspaceWords jStar (depth + 1)))
    (hfrontier : x.regs 0 < L)
    (hcount : Fits W (2 ^ (depth + 1))) :
    let split := splitTerminalIndex depth ν
    ∃ y, ExecBounded W L terminalSelectBranch x y 14 ∧
      (∀ r : Fin 64, (r.val < 8 ∧ r ≠ 3 ∧ r ≠ 5) ∨ 14 ≤ r.val → y.regs r = x.regs r) ∧
      y.regs 3 = split.2.val ∧ y.regs 5 = 2 ^ depth ∧ y.regs 8 = jStar + depth ∧
      y.regs 10 = split.1.toNat ∧ y.regs 11 = nodeWorkspaceWords jStar depth ∧
      y.regs 12 = x.regs 0 + (9 + 5 * (jStar + depth)) +
        (if split.1 then nodeWorkspaceWords jStar depth else 0) ∧ y.mem = x.mem := by
  let rowSize := 9 + 5 * (jStar + depth)
  let childSize := nodeWorkspaceWords jStar depth
  let half := 2 ^ depth
  have hsize : nodeWorkspaceWords jStar (depth + 1) = rowSize + 2 * childSize := rfl
  have hdouble : 2 ^ (depth + 1) = half * 2 := pow_succ 2 depth
  have hlarge : Fits W (x.regs 0 + rowSize + 2 * childSize) := by
    simpa only [hsize, Nat.add_assoc] using haddr
  have hone : Fits W 1 := hlarge.of_le (by dsimp only [rowSize]; omega)
  have hfive : Fits W 5 := hlarge.of_le (by dsimp only [rowSize]; omega)
  have hnine : Fits W 9 := hlarge.of_le (by dsimp only [rowSize]; omega)
  have hzero : Fits W 0 := Nat.two_pow_pos _
  have hstageFit : Fits W (5 * (jStar + depth)) := hlarge.of_le (by dsimp only [rowSize]; omega)
  have hrowFit : Fits W rowSize := hlarge.of_le (by omega)
  have hremaining : Fits W (2 * childSize) := hlarge.of_le (by omega)
  have hchildFit : Fits W childSize := hlarge.of_le (by omega)
  have hleftFit : Fits W (x.regs 0 + rowSize) := hlarge.of_le (by omega)
  have hrightFit : Fits W (x.regs 0 + rowSize + childSize) := hlarge.of_le (by omega)
  have hhalfFit : Fits W half := hcount.of_le (by rw [hdouble]; omega)
  have hhalf : 2 ^ (depth + 1) >>> 1 = half := by
    rw [Nat.shiftRight_eq_div_pow, hdouble]
    simp
  have hchild : (2 * childSize) >>> 1 = childSize := by
    rw [Nat.shiftRight_eq_div_pow]
    simp
  let a := ((((((((x.set 8 (jStar + depth)).set 9 5).set 9 (5 * (jStar + depth))).set
    13 9).set 9 rowSize).set 11 (2 * childSize)).set 11 childSize).set
    12 (x.regs 0 + rowSize)).set 5 half
  have hRemainingWord : rowSize + 2 * childSize - (9 + 5 * (jStar + depth)) = 2 * childSize := by
    dsimp only [rowSize]
    omega
  have ha : ExecBounded W L terminalBranchPrep x a 9 := by
    unfold terminalBranchPrep
    refine execBounded_of_linear ?_ (Nat.le_refl _)
    iterate 8
      refine' execBoundedExact_linearSeq (y := _) ?_ ?_
      case refine'_2 =>
        refine execBoundedExact_op_of_exec ?_ ?_
        · wram_exec [a, hhead, hstage, hx1, hx5, hx7, hsize, hlarge, hfive, hnine, hstageFit,
            hrowFit, hremaining, hchildFit, hleftFit, hhalfFit, hhalf, hchild, hfrontier, hRemainingWord]
          rfl
        · first | exact hfrontier | exact True.intro
    refine execBoundedExact_op_of_exec ?_ ?_
    · wram_exec [a, hhead, hstage, hx1, hx5, hx7, hsize, hlarge, hfive, hnine, hstageFit,
        hrowFit, hremaining, hchildFit, hleftFit, hhalfFit, hhalf, hchild, hfrontier, hRemainingWord]
    · exact True.intro
  have ha3 : a.regs 3 = ν.val := by simpa [a, Data.set_regs] using hx3
  have ha5 : a.regs 5 = half := Data.set_regs_self _ _ _
  have ha11 : a.regs 11 = childSize := by simp [a, Data.set_regs]
  have ha12 : a.regs 12 = x.regs 0 + rowSize := by simp [a, Data.set_regs]
  have hs := splitTerminalIndex_nat depth ν
  by_cases hl : ν.val < half
  · let y := a.set 10 0
    have hc : (Cond.lt 3 5).Holds a := by simpa only [Cond.holds_lt, ha3, ha5] using hl
    have hleft : (splitTerminalIndex depth ν).1 = false := by
      simpa [half, Nat.not_le_of_gt hl] using hs.1
    have hidx : (splitTerminalIndex depth ν).2.val = ν.val := by
      simpa only [← show half = 2 ^ depth from rfl, ite_eq_left hl] using hs.2
    refine ⟨y, (ha.seq (ExecBounded.branch_pos hc (ExecBounded.const hzero))).mono (by omega),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · intro r hr
      rcases hr with ⟨hv, hn3, hn5⟩ | hv
      · have hn (i : Fin 64) (hi : 8 ≤ i.val) : r ≠ i := fun h => by
          have hh := h ▸ hi
          omega
        simp only [y, a, Data.set_regs_of_ne (hn 10 (by decide)), Data.set_regs_of_ne (hn 8 (by decide)),
          Data.set_regs_of_ne (hn 9 (by decide)), Data.set_regs_of_ne (hn 11 (by decide)),
          Data.set_regs_of_ne (hn 12 (by decide)), Data.set_regs_of_ne (hn 13 (by decide)),
          Data.set_regs_of_ne hn5]
      · have hn (i : Fin 64) (hi : i.val < 14) : r ≠ i := fun h => by
          have hh := h ▸ hi
          omega
        simp only [y, a, Data.set_regs_of_ne (hn 10 (by decide)), Data.set_regs_of_ne (hn 8 (by decide)),
          Data.set_regs_of_ne (hn 9 (by decide)), Data.set_regs_of_ne (hn 11 (by decide)),
          Data.set_regs_of_ne (hn 12 (by decide)), Data.set_regs_of_ne (hn 13 (by decide)),
          Data.set_regs_of_ne (hn 5 (by decide))]
    · simpa [y, Data.set_regs, hidx] using ha3
    · simpa [y, Data.set_regs] using ha5
    · simp [y, a, Data.set_regs]
    · simp [y, Data.set_regs, hleft]
    · simpa [y, Data.set_regs] using ha11
    · simpa [y, Data.set_regs, hleft, rowSize] using ha12
  · let y := ((a.set 10 1).set 3 (ν.val - half)).set 12 (x.regs 0 + rowSize + childSize)
    have hc : ¬ (Cond.lt 3 5).Holds a := by simpa only [Cond.holds_lt, ha3, ha5] using hl
    have hright : (splitTerminalIndex depth ν).1 = true := by
      simpa [half, Nat.le_of_not_gt hl] using hs.1
    have hidx : (splitTerminalIndex depth ν).2.val = ν.val - half := by
      simpa only [← show half = 2 ^ depth from rfl, ite_eq_right hl] using hs.2
    have hindexFit : Fits W (ν.val - half) := hcount.of_le
      ((Nat.sub_le _ _).trans (Nat.le_of_lt ν.isLt))
    have hy : ExecBounded W L terminalBranchRight a y 3 := by
      unfold terminalBranchRight
      refine ExecBounded.of_execWithin_regOnly (by decide) ?_
      wram_exec [y, ha3, ha5, ha11, ha12, hone, hindexFit, hrightFit]
    refine ⟨y, ha.seq (ExecBounded.branch_neg hc hy), ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · intro r hr
      rcases hr with ⟨hv, hn3, hn5⟩ | hv
      · have hn (i : Fin 64) (hi : 8 ≤ i.val) : r ≠ i := fun h => by
          have hh := h ▸ hi
          omega
        simp only [y, a, Data.set_regs_of_ne (hn 10 (by decide)), Data.set_regs_of_ne (hn 8 (by decide)),
          Data.set_regs_of_ne (hn 9 (by decide)), Data.set_regs_of_ne (hn 11 (by decide)),
          Data.set_regs_of_ne (hn 12 (by decide)), Data.set_regs_of_ne (hn 13 (by decide)),
          Data.set_regs_of_ne hn3, Data.set_regs_of_ne hn5]
      · have hn (i : Fin 64) (hi : i.val < 14) : r ≠ i := fun h => by
          have hh := h ▸ hi
          omega
        simp only [y, a, Data.set_regs_of_ne (hn 10 (by decide)), Data.set_regs_of_ne (hn 8 (by decide)),
          Data.set_regs_of_ne (hn 9 (by decide)), Data.set_regs_of_ne (hn 11 (by decide)),
          Data.set_regs_of_ne (hn 12 (by decide)), Data.set_regs_of_ne (hn 13 (by decide)),
          Data.set_regs_of_ne (hn 3 (by decide)), Data.set_regs_of_ne (hn 5 (by decide))]
    · simp [y, Data.set_regs, hidx]
    · simpa [y, Data.set_regs] using ha5
    · simp [y, a, Data.set_regs]
    · simp [y, Data.set_regs, hright]
    · simpa [y, Data.set_regs] using ha11
    · simp [y, Data.set_regs, hright, rowSize, childSize]

private theorem terminalSelectBranch_exec {W jStar depth : ℕ} (x : Data 64)
    (ν : Fin (2 ^ (depth + 1))) (row : DecodedNode)
    (hx1 : x.regs 1 = nodeWorkspaceWords jStar (depth + 1)) (hx3 : x.regs 3 = ν.val)
    (hx5 : x.regs 5 = 2 ^ (depth + 1)) (hx7 : x.regs 7 = 1)
    (hhead : x.mem (x.regs 0) = row.precedingStage) (hstage : row.precedingStage = jStar + depth)
    (haddr : Fits W (x.regs 0 + nodeWorkspaceWords jStar (depth + 1)))
    (hcount : Fits W (2 ^ (depth + 1))) :
    let split := splitTerminalIndex depth ν
    ∃ y, ExecWithin W terminalSelectBranch x y 14 ∧
      (∀ r : Fin 64, (r.val < 8 ∧ r ≠ 3 ∧ r ≠ 5) ∨ 14 ≤ r.val → y.regs r = x.regs r) ∧
      y.regs 3 = split.2.val ∧ y.regs 5 = 2 ^ depth ∧ y.regs 8 = jStar + depth ∧
      y.regs 10 = split.1.toNat ∧ y.regs 11 = nodeWorkspaceWords jStar depth ∧
      y.regs 12 = x.regs 0 + (9 + 5 * (jStar + depth)) +
        (if split.1 then nodeWorkspaceWords jStar depth else 0) ∧ y.mem = x.mem := by
  have hbase : x.regs 0 < 2 ^ W := (Nat.le_add_right _ _).trans_lt haddr
  obtain ⟨y, hy, hpost⟩ :=
    terminalSelectBranch_exec_bounded (L := 2 ^ W) x ν row hx1 hx3 hx5 hx7 hhead hstage haddr hbase hcount
  exact ⟨y, hy.toExecWithin, hpost⟩

/-- The auxiliary bank of a local functional routine starts after the traversal
registers. The condition on this bank can describe modulus tables and scratch. -/
def terminalAuxBank (r : Fin 50) : Fin 64 := ⟨14 + r.val, by omega⟩

private theorem auxReady_of_frame {R : Data 50 → Prop} {x y : Data 64}
    (hregs : ∀ r : Fin 64, 14 ≤ r.val → y.regs r = x.regs r)
    (hmem : y.mem = x.mem) (hx : R (x.comap terminalAuxBank)) :
    R (y.comap terminalAuxBank) := by
  have hy : y.comap terminalAuxBank = x.comap terminalAuxBank := by
    apply Data.ext
    · funext r
      exact hregs (terminalAuxBank r) (by change 14 ≤ 14 + r.val; omega)
    · exact hmem
  exact hy.symm ▸ hx

/-- The arithmetic precondition may depend on the stage and the current subtree
interval. Passing to a contained interval at an earlier stage preserves it. -/
def TerminalReadyMonotone (ready : ℕ → ℕ → ℕ → Data 50 → Prop) : Prop :=
  ∀ {j k base count base' count' aux}, k ≤ j → base ≤ base' →
    base' + count' ≤ base + count → ready j base count aux → ready k base' count' aux

/-- Auxiliary registers read by a terminal call and reused across calls. -/
def TerminalInputRegister (r : Fin 64) : Prop := 14 ≤ r.val ∧ r.val < 18 ∨ r = 19

instance (r : Fin 64) : Decidable (TerminalInputRegister r) := by
  unfold TerminalInputRegister
  infer_instance

/-- A terminal call preserves the arithmetic input registers and every memory cell
outside its arithmetic scratch. -/
structure TerminalScratchFrame (x y : Data 64) : Prop where
  registers : ∀ r, TerminalInputRegister r → y.regs r = x.regs r
  memory : ∀ addr, addr < x.regs 15 ∨ x.regs 17 + (x.regs 19 + 1) ≤ addr →
    y.mem addr = x.mem addr

theorem TerminalScratchFrame.of_memory_eq {x y : Data 64}
    (hregs : ∀ r, TerminalInputRegister r → y.regs r = x.regs r) (hmem : y.mem = x.mem) :
    TerminalScratchFrame x y :=
  ⟨hregs, fun addr _ => congrFun hmem addr⟩

theorem TerminalScratchFrame.trans {x y z : Data 64}
    (hxy : TerminalScratchFrame x y) (hyz : TerminalScratchFrame y z) : TerminalScratchFrame x z where
  registers r hr := (hyz.registers r hr).trans (hxy.registers r hr)
  memory addr ha := by
    apply Eq.trans (hyz.memory addr _) (hxy.memory addr ha)
    rwa [hxy.registers 15 (by decide), hxy.registers 17 (by decide), hxy.registers 19 (by decide)]

private theorem terminalInputRegister_ge {r : Fin 64} (hr : TerminalInputRegister r) : 14 ≤ r.val := by
  rcases hr with ⟨hl, _⟩ | rfl
  · exact hl
  · decide

/-- One local arithmetic step changes only the multiplier among the live traversal
registers. It preserves the selected subtree's decoded words and its auxiliary
invariant so that the next iteration can use them. -/
def TerminalStepCorrect (W : ℕ)
    (nodeMatches : ∀ {j}, (stage : TruncationStage j) → Fin stage.childLabels.count → DecodedNode → Prop)
    (ready : ℕ → ℕ → ℕ → Data 50 → Prop) (step : Code Basis.standard 64) (stepBudget : ℕ → ℕ) : Prop :=
  ∀ {j} (stage : TruncationStage j) (ρ : Fin stage.childLabels.count) (row : DecodedNode)
    (side : Bool) (ζ : StageField (j + 1)) (x : Data 64),
    nodeMatches stage ρ row → x.regs 8 = j → x.regs 10 = side.toNat →
    x.regs 4 = stageWord (j + 1) ζ → Fits W (x.regs 0 + x.regs 1) →
    row.words.length ≤ x.regs 1 → HasWorkspaceWords x.mem (x.regs 0) row.words →
    ready (j + 1) (x.regs 0) (x.regs 1) (x.comap terminalAuxBank) →
    ∃ y, ExecWithin W step x y (stepBudget j) ∧
      y.regs 4 = stageWord j (childWeightFormula stage ρ side ζ) ∧
      (∀ r : Fin 64, (r.val < 8 ∧ r ≠ 4) ∨ r = 11 ∨ r = 12 → y.regs r = x.regs r) ∧
      (∀ addr, x.regs 0 ≤ addr → addr < x.regs 0 + x.regs 1 → y.mem addr = x.mem addr) ∧
      ready (j + 1) (x.regs 0) (x.regs 1) (y.comap terminalAuxBank)

def TerminalStepCorrectBounded (W L : ℕ) (frame : Data 64 → Data 64 → Prop)
    (nodeMatches : ∀ {j}, (stage : TruncationStage j) → Fin stage.childLabels.count → DecodedNode → Prop)
    (ready : ℕ → ℕ → ℕ → Data 50 → Prop) (step : Code Basis.standard 64) (stepBudget : ℕ → ℕ) : Prop :=
  ∀ {j} (stage : TruncationStage j) (ρ : Fin stage.childLabels.count) (row : DecodedNode)
    (side : Bool) (ζ : StageField (j + 1)) (x : Data 64),
    nodeMatches stage ρ row → x.regs 8 = j → x.regs 10 = side.toNat →
    x.regs 4 = stageWord (j + 1) ζ → Fits W (x.regs 0 + x.regs 1) → x.regs 0 + x.regs 1 ≤ L →
    row.words.length ≤ x.regs 1 → HasWorkspaceWords x.mem (x.regs 0) row.words →
    ready (j + 1) (x.regs 0) (x.regs 1) (x.comap terminalAuxBank) →
    ∃ y, ExecBounded W L step x y (stepBudget j) ∧
      y.regs 4 = stageWord j (childWeightFormula stage ρ side ζ) ∧
      (∀ r : Fin 64, (r.val < 8 ∧ r ≠ 4) ∨ r = 11 ∨ r = 12 → y.regs r = x.regs r) ∧
      (∀ addr, x.regs 0 ≤ addr → addr < x.regs 0 + x.regs 1 → y.mem addr = x.mem addr) ∧
      frame x y ∧ ready (j + 1) (x.regs 0) (x.regs 1) (y.comap terminalAuxBank)

private theorem terminalAdvance_exec {W depth : ℕ} (x : Data 64)
    (hdepth : x.regs 2 = depth + 1) (hone : x.regs 7 = 1) (hfit : Fits W depth) :
    ∃ y, ExecWithin W terminalAdvance x y 3 ∧
      y.regs 0 = x.regs 12 ∧ y.regs 1 = x.regs 11 ∧ y.regs 2 = depth ∧
      (∀ r : Fin 64, 3 ≤ r.val → y.regs r = x.regs r) ∧ y.mem = x.mem := by
  let y := ((x.set 0 (x.regs 12)).set 1 (x.regs 11)).set 2 depth
  have hy : ExecWithin W terminalAdvance x y 3 := by
    unfold terminalAdvance
    wram_exec [y, hdepth, hone, hfit]
  refine ⟨y, hy, by simp [y, Data.set_regs], by simp [y, Data.set_regs], Data.set_regs_self _ _ _, ?_, rfl⟩
  intro r hr
  have hn (i : Fin 64) (hi : i.val < 3) : r ≠ i := by
    intro h
    have hh := h ▸ hr
    omega
  simp only [y, Data.set_regs_of_ne (hn 0 (by decide)), Data.set_regs_of_ne (hn 1 (by decide)),
    Data.set_regs_of_ne (hn 2 (by decide))]

private theorem terminalLoop_exec_bounded {W L jStar : ℕ} {step : Code Basis.standard 64}
    {stepBudget : ℕ → ℕ} {frame : Data 64 → Data 64 → Prop} {ready : ℕ → ℕ → ℕ → Data 50 → Prop}
    {nodeMatches : ∀ {j}, (stage : TruncationStage j) → Fin stage.childLabels.count → DecodedNode → Prop}
    (hstep : TerminalStepCorrectBounded W L frame nodeMatches ready step stepBudget)
    (hframe : ∀ {a b : Data 64}, (∀ r, TerminalInputRegister r → b.regs r = a.regs r) →
      b.mem = a.mem → frame a b)
    (htrans : ∀ {a b c}, frame a b → frame b c → frame a c)
    (hready : TerminalReadyMonotone ready)
    (depth : ℕ) {stages : TruncationStages jStar depth}
    (trace : TruncationTrace jStar depth stages) (path : DecodedPath)
    (hworkspace : FunctionalWorkspace nodeMatches depth trace path)
    (ν : Fin (2 ^ depth)) (ζ : StageField (jStar + depth)) (x : Data 64)
    (hx1 : x.regs 1 = nodeWorkspaceWords jStar depth) (hx2 : x.regs 2 = depth)
    (hx3 : x.regs 3 = ν.val) (hx4 : x.regs 4 = stageWord (jStar + depth) ζ)
    (hx5 : x.regs 5 = 2 ^ depth) (hx6 : x.regs 6 = 0) (hx7 : x.regs 7 = 1)
    (haddr : Fits W (x.regs 0 + nodeWorkspaceWords jStar depth)) (hcount : Fits W (2 ^ depth))
    (hfrontier : x.regs 0 + nodeWorkspaceWords jStar depth ≤ L)
    (hwords : HasWorkspaceWords x.mem (x.regs 0) path.workspaceWords)
    (hxReady : ready (jStar + depth) (x.regs 0) (x.regs 1) (x.comap terminalAuxBank)) :
    ∃ y, ExecBounded W L (.loop (.lt 6 2) (terminalLoopBody step)) x y
      (terminalLoopBudget stepBudget jStar depth) ∧
      y.regs 4 = stageWord jStar (terminalWeightFormula depth trace ν ζ) ∧
      frame x y ∧ ready jStar (y.regs 0) (y.regs 1) (y.comap terminalAuxBank) := by
  induction depth generalizing path x with
  | zero =>
    have hc : ¬ (Cond.lt 6 2).Holds x := by simp [Cond.holds_lt, hx6, hx2]
    exact ⟨x, ExecBounded.loop_exit hc, hx4, hframe (fun _ _ => rfl) rfl, hxReady⟩
  | succ depth ih =>
    obtain ⟨stage, earlier⟩ := stages
    obtain ⟨ρ, left, right⟩ := trace
    cases path with
    | terminal _ => exact False.elim hworkspace
    | node row l r =>
      obtain ⟨hrowStage, hrowLength, hnode, hleft, hright⟩ := hworkspace
      have hls := FunctionalWorkspace.length_words depth left l hleft
      have hrs := FunctionalWorkspace.length_words depth right r hright
      have hrowSize : row.words.length = 9 + 5 * (jStar + depth) := by
        rw [DecodedNode.length_words, hrowLength]
      have hwords' : HasWorkspaceWords x.mem (x.regs 0)
          ((row.words ++ l.workspaceWords) ++ r.workspaceWords) := by
        rwa [workspaceWords_node] at hwords
      have hxRow := hwords'.append_left.append_left
      obtain ⟨a, ha, hregs, ha3, ha5, ha8, ha10, ha11, ha12, hamem⟩ :=
        terminalSelectBranch_exec_bounded (L := L) x ν row hx1 hx3 hx5 hx7 (prepStageHead hxRow)
          hrowStage haddr (by rw [nodeWorkspaceWords] at hfrontier; omega) hcount
      rcases hs : splitTerminalIndex depth ν with ⟨side, childIndex⟩
      simp only [hs] at ha3 ha10 ha12
      have ha0 : a.regs 0 = x.regs 0 := hregs 0 (by decide)
      have ha1 : a.regs 1 = x.regs 1 := hregs 1 (by decide)
      have ha2 : a.regs 2 = depth + 1 := (hregs 2 (by decide)).trans hx2
      have ha4 : a.regs 4 = stageWord (jStar + depth + 1) ζ := (hregs 4 (by decide)).trans hx4
      have ha6 : a.regs 6 = 0 := (hregs 6 (by decide)).trans hx6
      have ha7 : a.regs 7 = 1 := (hregs 7 (by decide)).trans hx7
      have haReady : ready (jStar + depth + 1) (a.regs 0) (a.regs 1) (a.comap terminalAuxBank) := by
        rw [ha0, ha1]
        exact auxReady_of_frame (fun s hs => hregs s (Or.inr hs)) hamem hxReady
      have haAddr : Fits W (a.regs 0 + a.regs 1) := by rw [ha0, ha1, hx1]; exact haddr
      have haBound : a.regs 0 + a.regs 1 ≤ L := by rwa [ha0, ha1, hx1]
      have haRow : HasWorkspaceWords a.mem (a.regs 0) row.words := by
        rw [hamem, ha0]
        exact hxRow
      have haRowLen : row.words.length ≤ a.regs 1 := by
        rw [hrowSize, ha1, hx1, nodeWorkspaceWords]
        omega
      obtain ⟨b, hb, hb4, hbregs, hbframe, hbExtra, hbReady⟩ :=
        hstep stage ρ row side ζ a hnode ha8 ha10 ha4 haAddr haBound haRowLen haRow haReady
      have hbWords : HasWorkspaceWords b.mem (x.regs 0)
          ((row.words ++ l.workspaceWords) ++ r.workspaceWords) := by
        intro i hi
        have hi' : i < nodeWorkspaceWords jStar (depth + 1) := by
          simpa only [List.length_append, hrowSize, hls, hrs, nodeWorkspaceWords, two_mul, Nat.add_assoc] using hi
        rw [hbframe (x.regs 0 + i) (by omega) (by omega), hamem]
        exact hwords' i hi
      have hdepthFit : Fits W depth := hcount.of_le
        ((Nat.lt_two_pow_self (n := depth)).le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      obtain ⟨c, hc, hc0, hc1, hc2, hcregs, hcmem⟩ :=
        terminalAdvance_exec b ((hbregs 2 (by decide)).trans ha2)
          ((hbregs 7 (by decide)).trans ha7) hdepthFit
      have hcBase := hc0.trans ((hbregs 12 (by decide)).trans ha12)
      have hc1' := hc1.trans ((hbregs 11 (by decide)).trans ha11)
      have hcontained : c.regs 0 + c.regs 1 ≤ a.regs 0 + a.regs 1 := by
        rw [hcBase, hc1', ha0, ha1, hx1, nodeWorkspaceWords]
        cases side <;> simp <;> omega
      have hcReady : ready (jStar + depth) (c.regs 0) (c.regs 1) (c.comap terminalAuxBank) :=
        hready (by omega) (by rw [hcBase, ha0]; omega) hcontained
          (auxReady_of_frame (fun s hs => hcregs s (by omega)) hcmem hbReady)
      have hc3 := (hcregs 3 (by decide)).trans ((hbregs 3 (by decide)).trans ha3)
      have hc4 := (hcregs 4 (by decide)).trans hb4
      have hc5 := (hcregs 5 (by decide)).trans ((hbregs 5 (by decide)).trans ha5)
      have hc6 := (hcregs 6 (by decide)).trans ((hbregs 6 (by decide)).trans ha6)
      have hc7 := (hcregs 7 (by decide)).trans ((hbregs 7 (by decide)).trans ha7)
      have hCountNext : Fits W (2 ^ depth) :=
        hcount.of_le (Nat.pow_le_pow_right (by decide) (by omega))
      have hcAddr : Fits W (c.regs 0 + nodeWorkspaceWords jStar depth) := by
        apply haddr.of_le
        rw [hcBase, nodeWorkspaceWords]
        cases side <;> simp <;> omega
      have hChild : FunctionalWorkspace nodeMatches depth (if side then right else left)
          (if side then r else l) := by
        cases side
        · exact hleft
        · exact hright
      have hcWords : HasWorkspaceWords c.mem (c.regs 0) (if side then r else l).workspaceWords := by
        rw [hcmem, hcBase, ← hrowSize]
        cases side
        · simpa only [Bool.false_eq_true, ite_false, Nat.add_zero] using
            hbWords.append_left.append_right
        · simpa only [ite_true, List.length_append, hls, Nat.add_assoc] using hbWords.append_right
      obtain ⟨y, hy, hy4, hyExtra, hyReady⟩ := ih (if side then right else left) (if side then r else l)
        hChild childIndex (childWeightFormula stage ρ side ζ) c hc1' hc2 hc3 hc4 hc5 hc6 hc7
          hcAddr hCountNext (by
            rw [← hc1']
            exact hcontained.trans haBound) hcWords hcReady
      have hxCond : (Cond.lt 6 2).Holds x := by simp [Cond.holds_lt, hx6, hx2]
      refine ⟨y, (ExecBounded.loop_iter hxCond (ha.seq (hb.seq (ExecBounded.of_execWithin_regOnly (by decide) hc))) hy).mono ?_, ?_, ?_, hyReady⟩
      · rw [terminalLoopBudget]
        omega
      · rwa [terminalWeight_step stage ρ left right ν ζ side childIndex hs]

      · exact htrans (hframe (fun r hr => hregs r (Or.inr (terminalInputRegister_ge hr))) hamem)
          (htrans hbExtra (htrans (hframe (fun r hr => hcregs r (by have := terminalInputRegister_ge hr; omega))
            hcmem) hyExtra))

private theorem terminalLoop_exec {W jStar : ℕ} {step : Code Basis.standard 64}
    {stepBudget : ℕ → ℕ} {ready : ℕ → ℕ → ℕ → Data 50 → Prop}
    {nodeMatches : ∀ {j}, (stage : TruncationStage j) → Fin stage.childLabels.count → DecodedNode → Prop}
    (hstep : TerminalStepCorrect W nodeMatches ready step stepBudget)
    (hready : TerminalReadyMonotone ready)
    (depth : ℕ) {stages : TruncationStages jStar depth}
    (trace : TruncationTrace jStar depth stages) (path : DecodedPath)
    (hworkspace : FunctionalWorkspace nodeMatches depth trace path)
    (ν : Fin (2 ^ depth)) (ζ : StageField (jStar + depth)) (x : Data 64)
    (hx1 : x.regs 1 = nodeWorkspaceWords jStar depth) (hx2 : x.regs 2 = depth)
    (hx3 : x.regs 3 = ν.val) (hx4 : x.regs 4 = stageWord (jStar + depth) ζ)
    (hx5 : x.regs 5 = 2 ^ depth) (hx6 : x.regs 6 = 0) (hx7 : x.regs 7 = 1)
    (haddr : Fits W (x.regs 0 + nodeWorkspaceWords jStar depth)) (hcount : Fits W (2 ^ depth))
    (hwords : HasWorkspaceWords x.mem (x.regs 0) path.workspaceWords)
    (hxReady : ready (jStar + depth) (x.regs 0) (x.regs 1) (x.comap terminalAuxBank)) :
    ∃ y, ExecWithin W (.loop (.lt 6 2) (terminalLoopBody step)) x y
      (terminalLoopBudget stepBudget jStar depth) ∧
      y.regs 4 = stageWord jStar (terminalWeightFormula depth trace ν ζ) ∧
      ready jStar (y.regs 0) (y.regs 1) (y.comap terminalAuxBank) := by
  induction depth generalizing path x with
  | zero =>
    have hc : ¬ (Cond.lt 6 2).Holds x := by simp [Cond.holds_lt, hx6, hx2]
    exact ⟨x, ExecWithin.loop_exit hc, hx4, hxReady⟩
  | succ depth ih =>
    obtain ⟨stage, earlier⟩ := stages
    obtain ⟨ρ, left, right⟩ := trace
    cases path with
    | terminal _ => exact False.elim hworkspace
    | node row l r =>
      obtain ⟨hrowStage, hrowLength, hnode, hleft, hright⟩ := hworkspace
      have hls := FunctionalWorkspace.length_words depth left l hleft
      have hrs := FunctionalWorkspace.length_words depth right r hright
      have hrowSize : row.words.length = 9 + 5 * (jStar + depth) := by
        rw [DecodedNode.length_words, hrowLength]
      have hwords' : HasWorkspaceWords x.mem (x.regs 0)
          ((row.words ++ l.workspaceWords) ++ r.workspaceWords) := by
        rwa [workspaceWords_node] at hwords
      have hxRow := hwords'.append_left.append_left
      obtain ⟨a, ha, hregs, ha3, ha5, ha8, ha10, ha11, ha12, hamem⟩ :=
        terminalSelectBranch_exec x ν row hx1 hx3 hx5 hx7 (prepStageHead hxRow)
          hrowStage haddr hcount
      rcases hs : splitTerminalIndex depth ν with ⟨side, childIndex⟩
      simp only [hs] at ha3 ha10 ha12
      have ha0 : a.regs 0 = x.regs 0 := hregs 0 (by decide)
      have ha1 : a.regs 1 = x.regs 1 := hregs 1 (by decide)
      have ha2 : a.regs 2 = depth + 1 := (hregs 2 (by decide)).trans hx2
      have ha4 : a.regs 4 = stageWord (jStar + depth + 1) ζ := (hregs 4 (by decide)).trans hx4
      have ha6 : a.regs 6 = 0 := (hregs 6 (by decide)).trans hx6
      have ha7 : a.regs 7 = 1 := (hregs 7 (by decide)).trans hx7
      have haReady : ready (jStar + depth + 1) (a.regs 0) (a.regs 1) (a.comap terminalAuxBank) := by
        rw [ha0, ha1]
        exact auxReady_of_frame (fun s hs => hregs s (Or.inr hs)) hamem hxReady
      have haAddr : Fits W (a.regs 0 + a.regs 1) := by rw [ha0, ha1, hx1]; exact haddr
      have haRow : HasWorkspaceWords a.mem (a.regs 0) row.words := by
        rw [hamem, ha0]
        exact hxRow
      have haRowLen : row.words.length ≤ a.regs 1 := by
        rw [hrowSize, ha1, hx1, nodeWorkspaceWords]
        omega
      obtain ⟨b, hb, hb4, hbregs, hbframe, hbReady⟩ :=
        hstep stage ρ row side ζ a hnode ha8 ha10 ha4 haAddr haRowLen haRow haReady
      have hbWords : HasWorkspaceWords b.mem (x.regs 0)
          ((row.words ++ l.workspaceWords) ++ r.workspaceWords) := by
        intro i hi
        have hi' : i < nodeWorkspaceWords jStar (depth + 1) := by
          simpa only [List.length_append, hrowSize, hls, hrs, nodeWorkspaceWords, two_mul, Nat.add_assoc] using hi
        rw [hbframe (x.regs 0 + i) (by omega) (by omega), hamem]
        exact hwords' i hi
      have hdepthFit : Fits W depth := hcount.of_le
        ((Nat.lt_two_pow_self (n := depth)).le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      obtain ⟨c, hc, hc0, hc1, hc2, hcregs, hcmem⟩ :=
        terminalAdvance_exec b ((hbregs 2 (by decide)).trans ha2)
          ((hbregs 7 (by decide)).trans ha7) hdepthFit
      have hcBase := hc0.trans ((hbregs 12 (by decide)).trans ha12)
      have hc1' := hc1.trans ((hbregs 11 (by decide)).trans ha11)
      have hcontained : c.regs 0 + c.regs 1 ≤ a.regs 0 + a.regs 1 := by
        rw [hcBase, hc1', ha0, ha1, hx1, nodeWorkspaceWords]
        cases side <;> simp <;> omega
      have hcReady : ready (jStar + depth) (c.regs 0) (c.regs 1) (c.comap terminalAuxBank) :=
        hready (by omega) (by rw [hcBase, ha0]; omega) hcontained
          (auxReady_of_frame (fun s hs => hcregs s (by omega)) hcmem hbReady)
      have hc3 := (hcregs 3 (by decide)).trans ((hbregs 3 (by decide)).trans ha3)
      have hc4 := (hcregs 4 (by decide)).trans hb4
      have hc5 := (hcregs 5 (by decide)).trans ((hbregs 5 (by decide)).trans ha5)
      have hc6 := (hcregs 6 (by decide)).trans ((hbregs 6 (by decide)).trans ha6)
      have hc7 := (hcregs 7 (by decide)).trans ((hbregs 7 (by decide)).trans ha7)
      have hCountNext : Fits W (2 ^ depth) :=
        hcount.of_le (Nat.pow_le_pow_right (by decide) (by omega))
      have hcAddr : Fits W (c.regs 0 + nodeWorkspaceWords jStar depth) := by
        apply haddr.of_le
        rw [hcBase, nodeWorkspaceWords]
        cases side <;> simp <;> omega
      have hChild : FunctionalWorkspace nodeMatches depth (if side then right else left)
          (if side then r else l) := by
        cases side
        · exact hleft
        · exact hright
      have hcWords : HasWorkspaceWords c.mem (c.regs 0) (if side then r else l).workspaceWords := by
        rw [hcmem, hcBase, ← hrowSize]
        cases side
        · simpa only [Bool.false_eq_true, ite_false, Nat.add_zero] using
            hbWords.append_left.append_right
        · simpa only [ite_true, List.length_append, hls, Nat.add_assoc] using hbWords.append_right
      obtain ⟨y, hy, hy4, hyReady⟩ := ih (if side then right else left) (if side then r else l)
        hChild childIndex (childWeightFormula stage ρ side ζ) c hc1' hc2 hc3 hc4 hc5 hc6 hc7
          hcAddr hCountNext hcWords hcReady
      have hxCond : (Cond.lt 6 2).Holds x := by simp [Cond.holds_lt, hx6, hx2]
      refine ⟨y, (ExecWithin.loop_iter hxCond (ha.seq (hb.seq hc)) hy).mono ?_, ?_, hyReady⟩
      · rw [terminalLoopBudget]
        omega
      · rwa [terminalWeight_step stage ρ left right ν ζ side childIndex hs]

/-- Run the branch traversal with a verified local child multiplier routine. The
returned field word represents the selected terminal multiplier of the frozen trace. -/
theorem terminalFunctionalCode_exec_withFrame_bounded {W L jStar : ℕ} {step : Code Basis.standard 64}
    {stepBudget : ℕ → ℕ} {frame : Data 64 → Data 64 → Prop} {ready : ℕ → ℕ → ℕ → Data 50 → Prop}
    {nodeMatches : ∀ {j}, (stage : TruncationStage j) → Fin stage.childLabels.count → DecodedNode → Prop}
    (hstep : TerminalStepCorrectBounded W L frame nodeMatches ready step stepBudget)
    (hframe : ∀ {a b : Data 64}, (∀ r, TerminalInputRegister r → b.regs r = a.regs r) →
      b.mem = a.mem → frame a b)
    (htrans : ∀ {a b c}, frame a b → frame b c → frame a c)
    (hready : TerminalReadyMonotone ready)
    (depth : ℕ) {stages : TruncationStages jStar depth}
    (trace : TruncationTrace jStar depth stages) (path : DecodedPath)
    (hworkspace : FunctionalWorkspace nodeMatches depth trace path)
    (ν : Fin (2 ^ depth)) (ζ : StageField (jStar + depth)) (x : Data 64)
    (hx1 : x.regs 1 = nodeWorkspaceWords jStar depth) (hx2 : x.regs 2 = depth)
    (hx3 : x.regs 3 = ν.val) (hx4 : x.regs 4 = stageWord (jStar + depth) ζ)
    (haddr : Fits W (x.regs 0 + nodeWorkspaceWords jStar depth)) (hcount : Fits W (2 ^ depth))
    (hfrontier : x.regs 0 + nodeWorkspaceWords jStar depth ≤ L)
    (hwords : HasWorkspaceWords x.mem (x.regs 0) path.workspaceWords)
    (hxReady : ready (jStar + depth) (x.regs 0) (x.regs 1) (x.comap terminalAuxBank)) :
    ∃ y, ExecBounded W L (terminalFunctionalCode step) x y
      (terminalFunctionalBudget stepBudget jStar depth) ∧
      y.regs 4 = stageWord jStar (terminalWeightFormula depth trace ν ζ) ∧
      frame x y ∧ ready jStar (y.regs 0) (y.regs 1) (y.comap terminalAuxBank) := by
  let a := ((x.set 6 0).set 7 1).set 5 (2 ^ depth)
  have hzero : Fits W 0 := Nat.two_pow_pos _
  have hone : Fits W 1 := hcount.of_le Nat.one_le_two_pow
  have hshift : 1 <<< depth = 2 ^ depth := by rw [Nat.shiftLeft_eq, one_mul]
  have ha : ExecBounded W L terminalLoopInit x a 3 := by
    unfold terminalLoopInit
    refine ExecBounded.of_execWithin_regOnly (by decide) ?_
    wram_exec [a, hx2, hzero, hone, hcount, hshift]
  have haRegs (r : Fin 64) (hr : 14 ≤ r.val) : a.regs r = x.regs r := by
    have hn (i : Fin 64) (hi : i.val < 14) : r ≠ i := by
      intro h
      have hh := h ▸ hr
      omega
    simp only [a, Data.set_regs_of_ne (hn 5 (by decide)), Data.set_regs_of_ne (hn 6 (by decide)),
      Data.set_regs_of_ne (hn 7 (by decide))]
  have haReady : ready (jStar + depth) (a.regs 0) (a.regs 1) (a.comap terminalAuxBank) := by
    have ha0 : a.regs 0 = x.regs 0 := by simp [a, Data.set_regs]
    have ha1 : a.regs 1 = x.regs 1 := by simp [a, Data.set_regs]
    rw [ha0, ha1]
    exact auxReady_of_frame haRegs rfl hxReady
  obtain ⟨y, hy, hy4, hyFrame, hyReady⟩ :=
    terminalLoop_exec_bounded hstep hframe htrans hready depth trace path hworkspace ν ζ a
      (by simpa [a, Data.set_regs] using hx1) (by simpa [a, Data.set_regs] using hx2)
      (by simpa [a, Data.set_regs] using hx3) (by simpa [a, Data.set_regs] using hx4)
      (Data.set_regs_self _ _ _) (by simp [a, Data.set_regs]) (by simp [a, Data.set_regs])
      (by simpa [a, Data.set_regs] using haddr) (by exact hcount)
      (by simpa [a, Data.set_regs] using hfrontier)
      (by simpa [a, Data.set_regs, Data.set_mem] using hwords) haReady
  exact ⟨y, ha.seq hy, hy4,
    htrans (hframe (fun r hr => haRegs r (terminalInputRegister_ge hr)) rfl) hyFrame, hyReady⟩

theorem terminalFunctionalCode_exec {W jStar : ℕ} {step : Code Basis.standard 64}
    {stepBudget : ℕ → ℕ} {ready : ℕ → ℕ → ℕ → Data 50 → Prop}
    {nodeMatches : ∀ {j}, (stage : TruncationStage j) → Fin stage.childLabels.count → DecodedNode → Prop}
    (hstep : TerminalStepCorrect W nodeMatches ready step stepBudget)
    (hready : TerminalReadyMonotone ready)
    (depth : ℕ) {stages : TruncationStages jStar depth} (hstages : TruncationStages.Valid depth stages)
    (trace : TruncationTrace jStar depth stages) (path : DecodedPath)
    (hworkspace : FunctionalWorkspace nodeMatches depth trace path)
    (ν : Fin (2 ^ depth)) (ζ : StageField (jStar + depth)) (x : Data 64)
    (hx1 : x.regs 1 = nodeWorkspaceWords jStar depth) (hx2 : x.regs 2 = depth)
    (hx3 : x.regs 3 = ν.val) (hx4 : x.regs 4 = stageWord (jStar + depth) ζ)
    (haddr : Fits W (x.regs 0 + nodeWorkspaceWords jStar depth)) (hcount : Fits W (2 ^ depth))
    (hwords : HasWorkspaceWords x.mem (x.regs 0) path.workspaceWords)
    (hxReady : ready (jStar + depth) (x.regs 0) (x.regs 1) (x.comap terminalAuxBank)) :
    ∃ y ζTerminal, ExecWithin W (terminalFunctionalCode step) x y
      (terminalFunctionalBudget stepBudget jStar depth) ∧
      y.regs 4 = stageWord jStar ζTerminal ∧
      (stageProjection jStar).comp (LinearMap.mulLeft F2 ζTerminal) =
        (TruncationTrace.terminalFactors depth trace ν).1
          ((stageProjection (jStar + depth)).comp (LinearMap.mulLeft F2 ζ)) ∧
      ready jStar (y.regs 0) (y.regs 1) (y.comap terminalAuxBank) := by
  let a := ((x.set 6 0).set 7 1).set 5 (2 ^ depth)
  have hzero : Fits W 0 := Nat.two_pow_pos _
  have hone : Fits W 1 := hcount.of_le Nat.one_le_two_pow
  have hshift : 1 <<< depth = 2 ^ depth := by rw [Nat.shiftLeft_eq, one_mul]
  have ha : ExecWithin W terminalLoopInit x a 3 := by
    unfold terminalLoopInit
    wram_exec [a, hx2, hzero, hone, hcount, hshift]
  have haRegs (r : Fin 64) (hr : 14 ≤ r.val) : a.regs r = x.regs r := by
    have hn (i : Fin 64) (hi : i.val < 14) : r ≠ i := by
      intro h
      have hh := h ▸ hr
      omega
    simp only [a, Data.set_regs_of_ne (hn 5 (by decide)), Data.set_regs_of_ne (hn 6 (by decide)),
      Data.set_regs_of_ne (hn 7 (by decide))]
  have haReady : ready (jStar + depth) (a.regs 0) (a.regs 1) (a.comap terminalAuxBank) := by
    have ha0 : a.regs 0 = x.regs 0 := by simp [a, Data.set_regs]
    have ha1 : a.regs 1 = x.regs 1 := by simp [a, Data.set_regs]
    rw [ha0, ha1]
    exact auxReady_of_frame haRegs rfl hxReady
  obtain ⟨y, hy, hy4, hyReady⟩ :=
    terminalLoop_exec hstep hready depth trace path hworkspace ν ζ a
      (by simpa [a, Data.set_regs] using hx1) (by simpa [a, Data.set_regs] using hx2)
      (by simpa [a, Data.set_regs] using hx3) (by simpa [a, Data.set_regs] using hx4)
      (Data.set_regs_self _ _ _) (by simp [a, Data.set_regs]) (by simp [a, Data.set_regs])
      (by simpa [a, Data.set_regs] using haddr) (by exact hcount)
      (by simpa [a, Data.set_regs, Data.set_mem] using hwords) haReady
  exact ⟨y, terminalWeightFormula depth trace ν ζ, ha.seq hy, hy4,
    terminalWeightFormula_eq depth hstages trace ν ζ, hyReady⟩


/-- The index at position `i` in the increasing list that skips the selected index. -/
def otherNodeIndex (point i : ℕ) : ℕ := if i < point then i else i + 1

private theorem otherNodeIndex_injective (point : ℕ) : (otherNodeIndex point).Injective := by
  intro a b h
  unfold otherNodeIndex at h
  split at h <;> split at h <;> omega

private theorem otherNodeIndex_range {point count k : ℕ} (hp : point ≤ count) :
    (∃ i < count, otherNodeIndex point i = k) ↔ k < count + 1 ∧ k ≠ point := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    unfold otherNodeIndex
    split <;> omega
  · rintro ⟨hk, hne⟩
    by_cases hb : k < point
    · exact ⟨k, by omega, ite_eq_left hb⟩
    · refine ⟨k - 1, by omega, ?_⟩
      unfold otherNodeIndex
      rw [ite_eq_right (by omega)]
      omega

/-- Canonical word-order list of `count` other nodes in a prefix of `count + 1` nodes. -/
noncomputable def orderedOtherNodes (j count point : ℕ) : List (StageField j) :=
  (List.range count).map (fun i => stageElement j (otherNodeIndex point i))

@[simp] theorem orderedOtherNodes_length (j count point : ℕ) :
    (orderedOtherNodes j count point).length = count := by
  simp [orderedOtherNodes]

/-- The numeric list used by the evaluator orders exactly the nodes of the frozen
erased node set. -/
theorem orderedOtherNodes_perm {j count : ℕ} [DecidableEq (StageField j)] (point : StageField j)
    (hcap : count + 1 ≤ 2 ^ stageFieldDegree j) (hp : stageWord j point ≤ count) :
    List.Perm (orderedOtherNodes j count (stageWord j point))
      ((initialNodes j (count + 1)).erase point).toList := by
  let p := stageWord j point
  have hfit (i : ℕ) (hi : i < count) : otherNodeIndex p i < 2 ^ stageFieldDegree j :=
    ((otherNodeIndex_range hp).mp ⟨i, hi, rfl⟩).1.trans_le hcap
  have hn : (orderedOtherNodes j count p).Nodup := by
    apply (List.nodup_range).map_on
    intro a ha b hb he
    exact otherNodeIndex_injective p
      ((stage_word_stage_element j _ (hfit a (List.mem_range.mp ha))).symm.trans
        ((congrArg (stageWord j) he).trans (stage_word_stage_element j _ (hfit b (List.mem_range.mp hb)))))
  apply List.perm_of_nodup_nodup_toFinset_eq hn (Finset.nodup_toList _)
  rw [Finset.toList_toFinset]
  ext z
  simp only [List.mem_toFinset, orderedOtherNodes, List.mem_map, List.mem_range,
    Finset.mem_erase, mem_initialNodes]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hw := stage_word_stage_element j _ (hfit i hi)
    obtain ⟨hbound, hne⟩ := (otherNodeIndex_range hp).mp ⟨i, hi, rfl⟩
    refine ⟨fun he => hne (hw.symm.trans (congrArg (stageWord j) he)), ?_⟩
    change stageWord j (stageElement j (otherNodeIndex p i)) < count + 1
    exact hw.trans_lt hbound
  · rintro ⟨hz, hidx⟩
    have hne : stageWord j z ≠ p := fun he => hz (stage_word_injective j he)
    obtain ⟨i, hi, he⟩ := (otherNodeIndex_range hp).mpr ⟨hidx, hne⟩
    exact ⟨i, hi, by rw [he, stage_element_stage_word]⟩

/-- Reordering the other nodes changes neither the coefficient row nor the denominator. -/
theorem interpolationWeightRow_perm {K E : Type*} [Field K] [Field E] [Algebra F2 K] [Algebra F2 E]
    (θ : K) (ψ : K →ₗ[F2] F2) {a b : List E} (h : a.Perm b) (point : E) :
    interpolationWeightRow θ ψ a point = interpolationWeightRow θ ψ b point := by
  simp only [interpolationWeightRow, nodalRow_eq_coeff, h.length_eq, (h.map _).prod_eq]

private def writeOtherBranch : Code Basis.standard 7 :=
  .branch (.lt 3 2) (.op (.copy 5 3)) (.op (Op.bin .add 5 3 4))

private def writeOtherStore : Code Basis.standard 7 :=
  .seq (.op (Op.bin .add 6 0 3)) <|
  .seq (.op (.store 6 5)) (.op (Op.bin .add 3 3 4))

private def writeOtherBody : Code Basis.standard 7 :=
  .seq writeOtherBranch writeOtherStore

private def writeOtherInit : Code Basis.standard 7 :=
  .seq (.op (.const 3 0)) (.op (.const 4 1))

/-- Store the initial node prefix with one index omitted. The inputs are output base
in register 0, number of other nodes in 1, and omitted index in 2. -/
def writeOtherNodesCode : Code Basis.standard 7 :=
  .seq writeOtherInit (.loop (.lt 3 1) writeOtherBody)

private theorem writeOtherBranch_exec {W : ℕ} (x : Data 7)
    (hOne : x.regs 4 = 1) (hfit : Fits W (x.regs 3 + 1)) :
    ExecWithin W writeOtherBranch x (x.set 5 (otherNodeIndex (x.regs 2) (x.regs 3))) 3 := by
  unfold writeOtherBranch otherNodeIndex
  by_cases h : x.regs 3 < x.regs 2
  · rw [ite_eq_left h]
    exact (ExecWithin.branch_pos ((Cond.holds_lt).mpr h) ExecWithin.copy).mono (by omega)
  · rw [ite_eq_right h]
    have hsum : Fits W (BinOp.add.eval (x.regs 3) (x.regs 4)) := by
      simpa only [BinOp.eval, hOne] using hfit
    have hcode := ExecWithin.bin (x := x) (d := 5) hsum
    rw [BinOp.eval, hOne] at hcode
    exact ExecWithin.branch_neg (fun hh => h ((Cond.holds_lt).mp hh)) hcode

/-- The prefix writer preserves the input registers and memory outside its output words. -/
theorem writeOtherNodesCode_exec_bounded {W L : ℕ} (hW : 0 < W) (x : Data 7)
    (haddr : Fits W (x.regs 0 + x.regs 1)) (hbound : x.regs 0 + x.regs 1 ≤ L) :
    ∃ y, ExecBounded W L writeOtherNodesCode x y (8 * x.regs 1 + 4) ∧
      (∀ r : Fin 7, r.val < 3 → y.regs r = x.regs r) ∧
      (∀ i < x.regs 1, y.mem (x.regs 0 + i) = otherNodeIndex (x.regs 2) i) ∧
      (∀ addr, addr < x.regs 0 ∨ x.regs 0 + x.regs 1 ≤ addr → y.mem addr = x.mem addr) := by
  let N := x.regs 1
  let I (i : ℕ) (a : Data 7) :=
    (∀ r : Fin 7, r.val < 3 → a.regs r = x.regs r) ∧ a.regs 4 = 1 ∧
    (∀ k < i, a.mem (x.regs 0 + k) = otherNodeIndex (x.regs 2) k) ∧
    (∀ addr, addr < x.regs 0 ∨ x.regs 0 + i ≤ addr → a.mem addr = x.mem addr)
  have hbody (a : Data 7) (ha : I (a.regs 3) a) (hi : a.regs 3 < N) :
      ∃ b, ExecBounded W L writeOtherBody a b 6 ∧ I (a.regs 3 + 1) b ∧ b.regs 3 = a.regs 3 + 1 := by
    obtain ⟨haregs, ha4, harow, haframe⟩ := ha
    let i := a.regs 3
    let index := otherNodeIndex (x.regs 2) i
    let mid := a.set 5 index
    have hfitInc : Fits W (i + 1) := haddr.of_le (by omega)
    have hfitAddr : Fits W (x.regs 0 + i) := haddr.of_le (by omega)
    have hmid : ExecBounded W L writeOtherBranch a mid 3 := by
      simpa only [haregs 2 (by decide)] using
        (ExecBounded.of_execWithin_regOnly (L := L) (by decide) (writeOtherBranch_exec a ha4 hfitInc))
    let b := (((mid.set 6 (x.regs 0 + i)).write (x.regs 0 + i) index).set 3 (i + 1))
    have hb : ExecBounded W L writeOtherStore mid b 3 := by
      unfold writeOtherStore
      have hstoreBound : x.regs 0 + i < L := by omega
      have hm0 : mid.regs 0 = x.regs 0 := (Data.set_regs_of_ne (by decide) _).trans (haregs 0 (by decide))
      have hm3 : mid.regs 3 = i := Data.set_regs_of_ne (by decide) _
      have hm4 : mid.regs 4 = 1 := (Data.set_regs_of_ne (by decide) _).trans ha4
      have hm5 : mid.regs 5 = index := Data.set_regs_self _ _ _
      refine execBounded_of_linear ?_ (Nat.le_refl _)
      iterate 2
        refine' execBoundedExact_linearSeq (y := _) ?_ ?_
        case refine'_2 =>
          refine execBoundedExact_op_of_exec ?_ ?_
          · wram_exec [b, hm0, hm3, hm4, hm5, hfitAddr, hfitInc, hbound]
            rfl
          · first | exact True.intro | exact hstoreBound
      refine execBoundedExact_op_of_exec ?_ ?_
      · wram_exec [b, hm0, hm3, hm4, hm5, hfitAddr, hfitInc, hbound]
      · exact True.intro
    refine ⟨b, hmid.seq hb, ⟨?_, ?_, ?_, ?_⟩, Data.set_regs_self _ _ _⟩
    · intro r hr
      have hn (s : Fin 7) (hs : 3 ≤ s.val) : r ≠ s := by
        intro h
        have hh := h ▸ hr
        omega
      simp only [b, mid, Data.set_regs_of_ne (hn 3 (by decide)), Data.write_regs,
        Data.set_regs_of_ne (hn 6 (by decide)), Data.set_regs_of_ne (hn 5 (by decide)), haregs r hr]
    · simpa [b, mid, Data.set_regs] using ha4
    · intro k hk
      by_cases hki : k = i
      · subst k
        exact Data.write_mem_self _ _ _
      · rw [show b.mem (x.regs 0 + k) = a.mem (x.regs 0 + k) from
          Data.write_mem_of_ne (by omega) _]
        exact harow k (by omega)
    · intro addr houtside
      rw [show b.mem addr = a.mem addr from Data.write_mem_of_ne (by omega) _]
      exact haframe addr (by omega)
  let a := (x.set 3 0).set 4 1
  have ha : ExecBounded W L writeOtherInit x a 2 := by
    unfold writeOtherInit
    exact (ExecBounded.const (Nat.two_pow_pos _)).seq (ExecBounded.const (Nat.one_lt_two_pow hW.ne'))
  have ha3 : a.regs 3 = 0 := by simp [a, Data.set_regs]
  have haI : I (a.regs 3) a := by
    simp only [I, ha3, a, Data.set_regs_self, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true,
      Data.set_mem, and_true]
    intro r hr
    have hn (i : Fin 7) (hi : 3 ≤ i.val) : r ≠ i := by
      intro h
      have hh := h ▸ hr
      omega
    simp only [Data.set_regs_of_ne (hn 3 (by decide)), Data.set_regs_of_ne (hn 4 (by decide))]
  obtain ⟨y, hy, ⟨hyregs, _, hyrow, hyframe⟩, _⟩ :=
    execBounded_loop_count (index := 3) (limit := 1) I (fun s hs => hs.1 1 (by decide)) hbody
      (by rw [ha3]; exact Nat.zero_le _) haI
  exact ⟨y, (ha.seq hy).mono (by rw [ha3]; omega), hyregs, hyrow, hyframe⟩

theorem writeOtherNodesCode_exec {W : ℕ} (hW : 0 < W) (x : Data 7)
    (haddr : Fits W (x.regs 0 + x.regs 1)) :
    ∃ y, ExecWithin W writeOtherNodesCode x y (8 * x.regs 1 + 4) ∧
      (∀ r : Fin 7, r.val < 3 → y.regs r = x.regs r) ∧
      (∀ i < x.regs 1, y.mem (x.regs 0 + i) = otherNodeIndex (x.regs 2) i) ∧
      (∀ addr, addr < x.regs 0 ∨ x.regs 0 + x.regs 1 ≤ addr → y.mem addr = x.mem addr) := by
  obtain ⟨y, hy, hpost⟩ := writeOtherNodesCode_exec_bounded (L := 2 ^ W) hW x haddr haddr.le
  exact ⟨y, hy.toExecWithin, hpost⟩

/-- Each word emitted by the numeric node writer encodes its corresponding element
of the canonical ordered list. -/
theorem orderedOtherNodes_getElem {j count point i : ℕ} (hp : point ≤ count)
    (hcap : count + 1 ≤ 2 ^ stageFieldDegree j)
    (hi : i < (orderedOtherNodes j count point).length) :
    stageWord j (orderedOtherNodes j count point)[i] = otherNodeIndex point i := by
  have hi' : i < count := by simpa only [orderedOtherNodes_length] using hi
  simp only [orderedOtherNodes, List.getElem_map, List.getElem_range]
  exact stage_word_stage_element j _
    (((otherNodeIndex_range hp).mp ⟨i, hi', rfl⟩).1.trans_le hcap)


/-- Successively multiply the coefficient word by the generator represented by `X`. -/
def shiftedFieldWord (degree modulus initial : ℕ) : ℕ → ℕ
  | 0 => initial
  | i + 1 => fieldShift degree modulus (shiftedFieldWord degree modulus initial i)

private theorem shiftedFieldWord_lt {degree modulus initial : ℕ}
    (hlo : 2 ^ degree ≤ modulus) (hhi : modulus < 2 ^ (degree + 1))
    (hinit : initial < 2 ^ degree) (i : ℕ) :
    shiftedFieldWord degree modulus initial i < 2 ^ degree := by
  induction i with
  | zero => exact hinit
  | succ i ih => exact field_shift_lt ih hlo hhi

private theorem shiftedFieldWord_value {K : Type*} [CommRing K] [Algebra F2 K] (θ : K)
    {degree modulus initial : ℕ} (hroot : polynomialWordValue θ modulus = 0) (i : ℕ) :
    polynomialWordValue θ (shiftedFieldWord degree modulus initial i) =
      polynomialWordValue θ initial * θ ^ i := by
  induction i with
  | zero => simp [shiftedFieldWord]
  | succ i ih =>
    rw [shiftedFieldWord, polynomial_word_value_field_shift θ _ _ _ hroot, ih, pow_succ]
    ac_rfl

private def coordinateShiftBank : Fin 4 → Fin 12 := ![5, 2, 8, 7]

private theorem coordinateShiftBank_injective : coordinateShiftBank.Injective := by decide

private def coordinateDigitCode : Code Basis.standard 12 :=
  .seq (.op (Op.bin .shiftRight 9 5 4)) <|
  .seq (.op (Op.bin .and 10 9 7)) <|
  .seq (.op (Op.bin .add 11 0 6)) (.op (.store 11 10))

private def coordinateRowBody : Code Basis.standard 12 :=
  .seq coordinateDigitCode <|
  .seq (fieldShiftCode.rename coordinateShiftBank) (.op (Op.bin .add 6 6 7))

private def coordinateRowInit : Code Basis.standard 12 :=
  .seq (.op (.const 6 0)) <|
  .seq (.op (.const 7 1)) (.op (Op.bin .shiftLeft 8 7 3))

/-- Tabulate one power-basis coordinate of successive multiples of a field word.
Inputs are output base, output length, modulus, field degree, coordinate index,
and initial field word in registers 0 through 5. Each output is a single bit
stored as a word. -/
def coordinateRowCode : Code Basis.standard 12 :=
  .seq coordinateRowInit (.loop (.lt 6 1) coordinateRowBody)

/-- Tabulate the bits in the coordinate after repeatedly multiplying by the generator.
The routine takes a constant number of instructions per output bit using a shift and
one conditional reduction, and writes only its output cells. -/
theorem coordinateRowCode_exec_bounded {m W L : ℕ} (hW : m < W) (x : Data 12)
    (hm : x.regs 3 = m) (hlo : 2 ^ m ≤ x.regs 2) (hhi : x.regs 2 < 2 ^ (m + 1))
    (hinit : x.regs 5 < 2 ^ m) (haddr : Fits W (x.regs 0 + x.regs 1)) (hbound : x.regs 0 + x.regs 1 ≤ L) :
    ∃ y, ExecBounded W L coordinateRowCode x y (11 * x.regs 1 + 5) ∧
      (∀ r : Fin 12, r.val < 5 → y.regs r = x.regs r) ∧
      (∀ i < x.regs 1, y.mem (x.regs 0 + i) =
        wordBit (shiftedFieldWord m (x.regs 2) (x.regs 5) i) (x.regs 4)) ∧
      (∀ addr, addr < x.regs 0 ∨ x.regs 0 + x.regs 1 ≤ addr → y.mem addr = x.mem addr) := by
  let N := x.regs 1
  let z := shiftedFieldWord m (x.regs 2) (x.regs 5)
  let digit (i : ℕ) := wordBit (z i) (x.regs 4)
  have hz (i : ℕ) : z i < 2 ^ m := shiftedFieldWord_lt hlo hhi hinit i
  have hf (i : ℕ) : Fits W (z i) := (hz i).trans_le (Nat.pow_le_pow_right two_pos hW.le)
  have hOne : Fits W 1 := Nat.one_lt_two_pow (by omega)
  let I (i : ℕ) (a : Data 12) :=
    (∀ r : Fin 12, r.val < 5 → a.regs r = x.regs r) ∧
    a.regs 5 = z i ∧ a.regs 7 = 1 ∧ a.regs 8 = 2 ^ m ∧
    (∀ k < i, a.mem (x.regs 0 + k) = digit k) ∧
    (∀ addr, addr < x.regs 0 ∨ x.regs 0 + i ≤ addr → a.mem addr = x.mem addr)
  have hbody (a : Data 12) (ha : I (a.regs 6) a) (hi : a.regs 6 < N) :
      ∃ b, ExecBounded W L coordinateRowBody a b 9 ∧ I (a.regs 6 + 1) b ∧
        b.regs 6 = a.regs 6 + 1 := by
    obtain ⟨haReg, haz, haone, hatop, harow, haframe⟩ := ha
    let i := a.regs 6
    let u := (((a.set 9 (z i >>> x.regs 4)).set 10 (digit i)).set
      11 (x.regs 0 + i)).write (x.regs 0 + i) (digit i)
    have hAddr : Fits W (x.regs 0 + i) := haddr.of_le (by omega)
    have hRight : Fits W (z i >>> x.regs 4) := (hf i).of_le (Nat.shiftRight_le _ _)
    have hDigit : Fits W (digit i) := hOne.of_le (Nat.le_of_lt_succ (word_bit_lt _ _))
    have hu : ExecBounded W L coordinateDigitCode a u 4 := by
      unfold coordinateDigitCode
      refine execBounded_of_linear ?_ (Nat.le_refl _)
      iterate 3
        refine' execBoundedExact_linearSeq (y := _) ?_ ?_
        case refine'_2 =>
          refine execBoundedExact_op_of_exec ?_ ?_
          · wram_exec [u, i, hAddr, hRight, haz, haone, haReg 4 (by decide), haReg 0 (by decide),
              show Fits W ((z i >>> x.regs 4) &&& 1) from hDigit, hbound]
            rfl
          · exact True.intro
      refine execBoundedExact_op_of_exec ?_ ?_
      · wram_exec [u, i, hAddr, hRight, haz, haone, haReg 4 (by decide), haReg 0 (by decide),
          show Fits W ((z i >>> x.regs 4) &&& 1) from hDigit, hbound]
        rfl
      · change x.regs 0 + i < L
        omega
    have huReg (r : Fin 12) (hr : r.val < 9) : u.regs r = a.regs r := by
      have hn (s : Fin 12) (hs : 9 ≤ s.val) : r ≠ s := by
        intro h
        have hh := h ▸ hr
        omega
      simp only [u, Data.write_regs, Data.set_regs_of_ne (hn 9 (by decide)),
        Data.set_regs_of_ne (hn 10 (by decide)), Data.set_regs_of_ne (hn 11 (by decide))]
    have huWord : u.regs 5 = z i := (huReg 5 (by decide)).trans haz
    have huMod : u.regs 2 = x.regs 2 := (huReg 2 (by decide)).trans (haReg 2 (by decide))
    let v := u.set 5 (z (i + 1))
    have hv : ExecWithin W (fieldShiftCode.rename coordinateShiftBank) u v 4 := by
      have hShift := field_shift_code_exec_within (x := u.comap coordinateShiftBank) hW
        (show u.regs 5 < 2 ^ m by rw [huWord]; exact hz i)
        (show 2 ^ m ≤ u.regs 2 by rwa [huMod])
        (show u.regs 2 < 2 ^ (m + 1) by rwa [huMod])
        ((huReg 8 (by decide)).trans hatop) ((huReg 7 (by decide)).trans haone)
      have h := hShift.rename coordinateShiftBank_injective
      rw [Data.extend_set coordinateShiftBank_injective, Data.extend_comap coordinateShiftBank_injective] at h
      change ExecWithin W _ u (u.set 5 (fieldShift m (u.regs 2) (u.regs 5))) 4 at h
      simpa only [v, z, shiftedFieldWord, huWord, huMod] using h
    have hv6 : v.regs 6 = i := (Data.set_regs_of_ne (by decide) _).trans (huReg 6 (by decide))
    have hv7 : v.regs 7 = 1 :=
      (Data.set_regs_of_ne (by decide) _).trans ((huReg 7 (by decide)).trans haone)
    let b := v.set 6 (i + 1)
    have hb : ExecBounded (B := Basis.standard) W L (.op (Op.bin .add 6 6 7)) v b 1 := by
      have hinc : Fits W (i + 1) := haddr.of_le (by omega)
      refine ExecBounded.of_execWithin_regOnly (by decide) ?_
      wram_exec [b, hv6, hv7, hinc]
    refine ⟨b, hu.seq ((ExecBounded.of_execWithin_regOnly (by decide) hv).seq hb), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, Data.set_regs_self _ _ _⟩
    · intro r hr
      have hn (s : Fin 12) (hs : 5 ≤ s.val) : r ≠ s := by
        intro h
        have hh := h ▸ hr
        omega
      simp only [b, v, Data.set_regs_of_ne (hn 6 (by decide)), Data.set_regs_of_ne (hn 5 (by decide)),
        huReg r (by omega), haReg r hr]
    · exact (Data.set_regs_of_ne (by decide) _).trans (Data.set_regs_self _ _ _)
    · simpa [b, Data.set_regs] using hv7
    · simpa [b, v, Data.set_regs] using (huReg 8 (by decide)).trans hatop
    · intro k hk
      by_cases hki : k = i
      · subst k
        exact Data.write_mem_self _ _ _
      · rw [show b.mem (x.regs 0 + k) = a.mem (x.regs 0 + k) from
          Data.write_mem_of_ne (by omega) _]
        exact harow k (by omega)
    · intro addr houtside
      rw [show b.mem addr = a.mem addr from Data.write_mem_of_ne (by omega) _]
      exact haframe addr (by omega)
  let a := ((x.set 6 0).set 7 1).set 8 (2 ^ m)
  have h0 : Fits W 0 := Nat.two_pow_pos _
  have htop : Fits W (1 <<< m) := by
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right one_lt_two hW
  have ha : ExecBounded W L coordinateRowInit x a 3 := by
    unfold coordinateRowInit
    refine ExecBounded.of_execWithin_regOnly (by decide) ?_
    wram_exec [a, hm, h0, hOne, htop]
    simp [a, Nat.shiftLeft_eq]
  have ha6 : a.regs 6 = 0 := by simp [a, Data.set_regs]
  have haI : I (a.regs 6) a := by
    have hReg (r : Fin 12) (hr : r.val < 5) : a.regs r = x.regs r := by
      have hn (s : Fin 12) (hs : 5 ≤ s.val) : r ≠ s := by
        intro h
        have hh := h ▸ hr
        omega
      simp only [a, Data.set_regs_of_ne (hn 6 (by decide)), Data.set_regs_of_ne (hn 7 (by decide)),
        Data.set_regs_of_ne (hn 8 (by decide))]
    simp [I, ha6, a, Data.set_regs, z, shiftedFieldWord]
    exact hReg
  obtain ⟨y, hy, ⟨hyreg, _, _, _, hyrow, hyframe⟩, _⟩ :=
    execBounded_loop_count (index := 6) (limit := 1) I (fun s hs => hs.1 1 (by decide)) hbody
      (by rw [ha6]; exact Nat.zero_le _) haI
  exact ⟨y, (ha.seq hy).mono (by rw [ha6]; omega), hyreg, hyrow, hyframe⟩

theorem coordinateRowCode_exec {m W : ℕ} (hW : m < W) (x : Data 12)
    (hm : x.regs 3 = m) (hlo : 2 ^ m ≤ x.regs 2) (hhi : x.regs 2 < 2 ^ (m + 1))
    (hinit : x.regs 5 < 2 ^ m) (haddr : Fits W (x.regs 0 + x.regs 1)) :
    ∃ y, ExecWithin W coordinateRowCode x y (11 * x.regs 1 + 5) ∧
      (∀ r : Fin 12, r.val < 5 → y.regs r = x.regs r) ∧
      (∀ i < x.regs 1, y.mem (x.regs 0 + i) =
        wordBit (shiftedFieldWord m (x.regs 2) (x.regs 5) i) (x.regs 4)) ∧
      (∀ addr, addr < x.regs 0 ∨ x.regs 0 + x.regs 1 ≤ addr → y.mem addr = x.mem addr) := by
  obtain ⟨y, hy, hpost⟩ := coordinateRowCode_exec_bounded (L := 2 ^ W) hW x hm hlo hhi hinit haddr haddr.le
  exact ⟨y, hy.toExecWithin, hpost⟩

/-- The bit sampled from the reduced word is the corresponding coordinate of the
product in the fixed power basis, for stage and lowering fields alike. -/
theorem coordinateRow_eq_galoisBasis {m initial : ℕ} (hm : 0 < m) (ha : initial < 2 ^ m)
    (index : Fin m) (i : ℕ) :
    wordBit (shiftedFieldWord m (galoisModulus m) initial i) index =
      ((galoisBasis m hm).coord index
        (polynomialWordValue (galoisPowerBasis m).1.gen initial *
          (galoisPowerBasis m).1.gen ^ i)).val := by
  let v := shiftedFieldWord m (galoisModulus m) initial i
  have hv : v < 2 ^ m :=
    shiftedFieldWord_lt (le_galois_modulus m hm) (galois_modulus_lt m) ha i
  rw [← shiftedFieldWord_value _ (polynomial_word_value_galois_modulus m hm),
    polynomial_word_value_eq_galois_basis m hm hv]
  change wordBit v index = (((galoisBasis m hm).equivFun
    ((galoisBasis m hm).equivFun.symm (bitsOfWord m v))) index).val
  rw [LinearEquiv.apply_symm_apply, bits_of_word_val]

/-- Specialized coordinate row for the stage field, starting from a specified field
element as the multiplicative scale. -/
theorem coordinateRow_eq_stageField {j : ℕ} (scale : StageField j)
    (index : Fin (stageFieldDegree j)) (i : ℕ) :
    wordBit (shiftedFieldWord (stageFieldDegree j) (stageModulus j) (stageWord j scale) i) index =
      ((stageFieldBasis j).coord index (scale * stageFieldGenerator j ^ i)).val := by
  have hm : 0 < stageFieldDegree j := by unfold stageFieldDegree; omega
  have h := coordinateRow_eq_galoisBasis hm (stage_word_lt j scale) index i
  rw [← show stageModulus j = galoisModulus (stageFieldDegree j) from rfl,
    ← show stageFieldGenerator j = (galoisPowerBasis (stageFieldDegree j)).1.gen from rfl,
    polynomial_word_value_eq_stage_element j (stage_word_lt j scale), stage_element_stage_word] at h
  exact h


private def canonicalNodeBank : Fin 7 → Fin 44 := ![0, 1, 36, 5, 6, 7, 8]

private def canonicalWeightBank : Fin 12 → Fin 44 := ![37, 38, 40, 41, 42, 34, 5, 6, 7, 8, 9, 10]

private def canonicalInterpolationBank (r : Fin 40) : Fin 44 :=
  ⟨r.val, by omega⟩

private theorem canonicalNodeBank_injective : canonicalNodeBank.Injective := by decide

private theorem canonicalWeightBank_injective : canonicalWeightBank.Injective := by decide

private theorem canonicalInterpolationBank_injective : canonicalInterpolationBank.Injective := by
  intro a b h
  exact Fin.ext (congrArg (fun r : Fin 44 => r.val) h)

private def canonicalWeightSetup : Code Basis.standard 44 :=
  .seq (.op (.const 35 1)) <|
  .seq (.op (Op.bin .add 38 1 35)) (.op (.copy 34 43))

/-- Interpolate at one of the canonical prefix nodes, with a functional given by
one coordinate after multiplication by a specified field word. The input
registers 0 to 4 are other-node scratch base, number of other nodes, coefficient
row base, target modulus and target degree. Registers 36 and 37 hold the
point and binary row base. Registers 40 to 43 hold the functional's modulus,
degree, coordinate and scale. Register 39 receives the weight. -/
def canonicalInterpolationCode : Code Basis.standard 44 :=
  .seq (writeOtherNodesCode.rename canonicalNodeBank) <|
  .seq canonicalWeightSetup <|
  .seq (coordinateRowCode.rename canonicalWeightBank)
    (interpolationWeightCode.rename canonicalInterpolationBank)

/-- Instruction budget including construction of the other-node and functional rows. -/
def canonicalInterpolationBudget (j M : ℕ) : ℕ :=
  (8 * M + 4) + 3 + (11 * (M + 1) + 5) + interpolationWeightBudget j M

private def canonicalInterpolationInput (r : Fin 44) : Prop :=
  r.val < 5 ∨ r = 36 ∨ r = 37 ∨ 40 ≤ r.val

private instance (r : Fin 44) : Decidable (canonicalInterpolationInput r) := by
  unfold canonicalInterpolationInput
  infer_instance

private theorem canonicalNodeBank_input :
    ∀ r, canonicalInterpolationInput (canonicalNodeBank r) → r.val < 3 := by decide

private theorem canonicalWeightBank_input :
    ∀ r, canonicalInterpolationInput (canonicalWeightBank r) → r.val < 5 := by decide

private theorem canonicalInterpolationBank_input :
    ∀ r, canonicalInterpolationInput (canonicalInterpolationBank r) → interpolationInput r := by decide

/-- Run canonical interpolation with three consecutive, disjoint scratch regions.
The only memory writes lie between the node scratch base and the end of the
binary functional row. -/
theorem canonicalInterpolationCode_exec_bounded {m j W L M : ℕ} [DecidableEq (StageField j)]
    (hm : 0 < m) (hmW : m < W) (hjW : stageFieldDegree j < W)
    (hcap : M + 1 ≤ 2 ^ stageFieldDegree j) (x : Data 44)
    (point : initialNodes j (M + 1)) (index : Fin m)
    (hx1 : x.regs 1 = M) (hx3 : x.regs 3 = stageModulus j) (hx4 : x.regs 4 = stageFieldDegree j)
    (hx36 : x.regs 36 = stageWord j point) (hx40 : x.regs 40 = galoisModulus m)
    (hx41 : x.regs 41 = m) (hx42 : x.regs 42 = index.val) (hx43 : x.regs 43 < 2 ^ m)
    (hsepNode : x.regs 0 + M ≤ x.regs 2) (hsepRow : x.regs 2 + M + 1 ≤ x.regs 37)
    (haddr : Fits W (x.regs 37 + (M + 1))) (hbound : x.regs 37 + (M + 1) ≤ L) :
    let θ := (galoisPowerBasis m).1.gen
    let ψ := (galoisBasis m hm).coord index |>.comp (LinearMap.mulLeft F2
      (polynomialWordValue θ (x.regs 43)))
    ∃ y, ExecBounded W L canonicalInterpolationCode x y (canonicalInterpolationBudget j M) ∧
      y.regs 39 = stageWord j (interpolationWeight θ ψ (initialNodes j (M + 1)) point) ∧
      (∀ r : Fin 44, (r.val < 5 ∨ r = 36 ∨ r = 37 ∨ 40 ≤ r.val) → y.regs r = x.regs r) ∧
      (∀ a, a < x.regs 0 ∨ x.regs 37 + (M + 1) ≤ a → y.mem a = x.mem a) := by
  let θ := (galoisPowerBasis m).1.gen
  let ψ := (galoisBasis m hm).coord index |>.comp (LinearMap.mulLeft F2
    (polynomialWordValue θ (x.regs 43)))
  let others := orderedOtherNodes j M (stageWord j point)
  have hpoint : stageWord j point ≤ M := by
    have hp := mem_initialNodes.mp point.property
    change stageWord j point < M + 1 at hp
    omega
  have hperm := orderedOtherNodes_perm point.val hcap hpoint
  have hnot : point.val ∉ others := by
    rw [hperm.mem_iff, Finset.mem_toList, Finset.mem_erase]
    exact fun h => h.1 rfl
  have hnAddr : Fits W (x.regs 0 + M) := haddr.of_le (by omega)
  have hrAddr : Fits W (x.regs 2 + M + 1) := haddr.of_le (by omega)
  have hnAddr' : Fits W ((x.comap canonicalNodeBank).regs 0 + (x.comap canonicalNodeBank).regs 1) := by
    change Fits W (x.regs 0 + x.regs 1)
    rwa [hx1]
  obtain ⟨a, ha, ⟨haregs, haNodes, haMem⟩, haframe⟩ :=
    execBounded_rename_post canonicalNodeBank_injective
      (writeOtherNodesCode_exec_bounded (L := L) (by omega) (x.comap canonicalNodeBank) hnAddr'
        (by change x.regs 0 + x.regs 1 ≤ L; omega))
  have haKeep := preservedRegisters_of_rename canonicalNodeBank_input haregs haframe
  have haCost : ExecBounded W L (writeOtherNodesCode.rename canonicalNodeBank) x a (8 * M + 4) := by
    simpa only [show (x.comap canonicalNodeBank).regs 1 = x.regs 1 from rfl, hx1] using ha
  have haFrame (addr : ℕ) (haddr : addr < x.regs 0 ∨ x.regs 0 + M ≤ addr) :
      a.mem addr = x.mem addr := by
    apply haMem
    change addr < x.regs 0 ∨ x.regs 0 + x.regs 1 ≤ addr
    rwa [hx1]
  have haWords (i : ℕ) (hi : i < others.length) :
      a.mem (x.regs 0 + i) = stageWord j others[i] := by
    have hiM : i < M := by simpa only [others, orderedOtherNodes_length] using hi
    have h := haNodes i (show i < x.regs 1 by rwa [hx1])
    change a.mem (x.regs 0 + i) = otherNodeIndex (x.regs 36) i at h
    rw [h, hx36]
    exact (orderedOtherNodes_getElem hpoint hcap hi).symm
  have hkeep40 : a.regs 40 = galoisModulus m := (haKeep 40 (by decide)).trans hx40
  have hkeep41 : a.regs 41 = m := (haKeep 41 (by decide)).trans hx41
  have hkeep42 : a.regs 42 = index.val := (haKeep 42 (by decide)).trans hx42
  have hkeep43 : a.regs 43 = x.regs 43 := haKeep 43 (by decide)
  let b := ((a.set 35 1).set 38 (M + 1)).set 34 (x.regs 43)
  have hb : ExecBounded W L canonicalWeightSetup a b 3 := by
    unfold canonicalWeightSetup
    have hOne : Fits W 1 := Nat.one_lt_two_pow (by omega)
    have hcount : Fits W (M + 1) := haddr.of_le (by omega)
    have ha1 : a.regs 1 = M := (haKeep 1 (by decide)).trans hx1
    refine ExecBounded.of_execWithin_regOnly (by decide) ?_
    wram_exec [b, hOne, hcount, ha1, hkeep43]
  have hbKeep (r : Fin 44) (hr : canonicalInterpolationInput r) : b.regs r = x.regs r := by
    have hn35 : r ≠ 35 := fun h => (by decide : ¬ canonicalInterpolationInput 35) (h ▸ hr)
    have hn38 : r ≠ 38 := fun h => (by decide : ¬ canonicalInterpolationInput 38) (h ▸ hr)
    have hn34 : r ≠ 34 := fun h => (by decide : ¬ canonicalInterpolationInput 34) (h ▸ hr)
    simp only [b, Data.set_regs_of_ne hn34, Data.set_regs_of_ne hn38, Data.set_regs_of_ne hn35,
      haKeep r hr]
  have hbc : b.regs 38 = M + 1 := by simp [b, Data.set_regs]
  have hb38 : (b.comap canonicalWeightBank).regs 1 = M + 1 := hbc
  have hbMod : (b.comap canonicalWeightBank).regs 2 = galoisModulus m :=
    (hbKeep 40 (by decide)).trans hx40
  have hbDegree : (b.comap canonicalWeightBank).regs 3 = m :=
    (hbKeep 41 (by decide)).trans hx41
  have hbIndex : (b.comap canonicalWeightBank).regs 4 = index.val :=
    (hbKeep 42 (by decide)).trans hx42
  have hbScale : (b.comap canonicalWeightBank).regs 5 = x.regs 43 := by
    change b.regs 34 = _
    exact Data.set_regs_self _ _ _
  have hwAddr : Fits W ((b.comap canonicalWeightBank).regs 0 + (b.comap canonicalWeightBank).regs 1) := by
    change Fits W (b.regs 37 + b.regs 38)
    rwa [hbKeep 37 (by decide), hbc]
  obtain ⟨c, hc, ⟨hcregs, hcBits, hcMem⟩, hcframe⟩ :=
    execBounded_rename_post canonicalWeightBank_injective
      (coordinateRowCode_exec_bounded hmW (b.comap canonicalWeightBank) hbDegree
        (hbMod.symm ▸ le_galois_modulus m hm) (hbMod.symm ▸ galois_modulus_lt m)
        (hbScale.symm ▸ hx43) hwAddr
        (by change b.regs 37 + b.regs 38 ≤ L; rwa [hbKeep 37 (by decide), hbc]))
  have hcCost : ExecBounded W L (coordinateRowCode.rename canonicalWeightBank) b c (11 * (M + 1) + 5) := by
    rwa [hb38] at hc
  have hcKeep (r : Fin 44) (hr : canonicalInterpolationInput r) : c.regs r = x.regs r :=
    (preservedRegisters_of_rename canonicalWeightBank_input hcregs hcframe r hr).trans (hbKeep r hr)
  have hcFrame (addr : ℕ) (haddr : addr < x.regs 37 ∨ x.regs 37 + (M + 1) ≤ addr) :
      c.mem addr = a.mem addr := by
    apply hcMem
    change addr < b.regs 37 ∨ b.regs 37 + b.regs 38 ≤ addr
    rwa [hbKeep 37 (by decide), hbc]
  have hcWords (i : ℕ) (hi : i < others.length) :
      c.mem (x.regs 0 + i) = stageWord j others[i] := by
    rw [hcFrame (x.regs 0 + i) (by
      have hiM : i < M := by simpa only [others, orderedOtherNodes_length] using hi
      omega)]
    exact haWords i hi
  have hcWeights (k : ℕ) (hk : k ≤ M) : c.mem (x.regs 37 + k) = (ψ (θ ^ k)).val := by
    have hb37 : (b.comap canonicalWeightBank).regs 0 = x.regs 37 := hbKeep 37 (by decide)
    rw [hb38, hb37, hbMod, hbScale, hbIndex] at hcBits
    exact (hcBits k (by omega)).trans (coordinateRow_eq_galoisBasis hm hx43 index k)
  have hcWeights' (k : ℕ) (hk : k ≤ others.length) :
      c.mem ((c.comap canonicalInterpolationBank).regs 37 + k) = (ψ (θ ^ k)).val := by
    change c.mem (c.regs 37 + k) = _
    rw [hcKeep 37 (by decide)]
    exact hcWeights k (by simpa only [others, orderedOtherNodes_length] using hk)
  have hcWords' (i : ℕ) (hi : i < others.length) :
      (c.comap canonicalInterpolationBank).mem ((c.comap canonicalInterpolationBank).regs 0 + i) =
        stageWord j others[i] := by
    change c.mem (c.regs 0 + i) = _
    rw [hcKeep 0 (by decide)]
    exact hcWords i hi
  have hcSize : others.length = M := orderedOtherNodes_length _ _ _
  have hc0 : (c.comap canonicalInterpolationBank).regs 0 = x.regs 0 := hcKeep 0 (by decide)
  have hc2 : (c.comap canonicalInterpolationBank).regs 2 = x.regs 2 := hcKeep 2 (by decide)
  have hc37 : (c.comap canonicalInterpolationBank).regs 37 = x.regs 37 := hcKeep 37 (by decide)
  obtain ⟨y, hy, ⟨hy39, hyregs, hymem⟩, hyframe⟩ :=
    execBounded_rename_post canonicalInterpolationBank_injective
      (interpolationWeightCode_exec_bounded (L := L) hjW (c.comap canonicalInterpolationBank) θ ψ others point.val hnot
        (((hcKeep 1 (by decide)).trans hx1).trans hcSize.symm)
        ((hcKeep 3 (by decide)).trans hx3) ((hcKeep 4 (by decide)).trans hx4)
        ((hcKeep 36 (by decide)).trans hx36)
        (by rwa [hc0, hcSize]) (by rwa [hc2, hcSize]) (by rwa [hc37, hcSize])
        (by rw [hc0, hcSize]; omega) (by rw [hc2, hcSize]; omega) (by rwa [hc37, hcSize])
        (Or.inl (by rwa [hc0, hcSize, hc2]))
        (Or.inr (by rw [hc2, hcSize, hc37]; omega)) hcWords' hcWeights')
  have hyCost : ExecBounded W L (interpolationWeightCode.rename canonicalInterpolationBank) c y
      (interpolationWeightBudget j M) := by rwa [hcSize] at hy
  refine ⟨y, (haCost.seq (hb.seq (hcCost.seq hyCost))).mono ?_, ?_, ?_, ?_⟩
  · unfold canonicalInterpolationBudget
    omega
  · calc
    y.regs 39 = stageWord j (interpolationWeightRow θ ψ others point) := hy39
    _ = stageWord j (interpolationWeightRow θ ψ ((initialNodes j (M + 1)).erase point).toList point) :=
      congrArg (stageWord j) (interpolationWeightRow_perm θ ψ hperm point)
    _ = _ := congrArg (stageWord j) (interpolationWeightRow_eq θ ψ _ point)
  · intro r hr
    exact (preservedRegisters_of_rename canonicalInterpolationBank_input hyregs hyframe r hr).trans
      (hcKeep r hr)
  · intro addr haddr
    have hyc : y.mem addr = c.mem addr := by
      apply hymem
      rw [hc2, hcSize]
      omega
    exact hyc.trans ((hcFrame addr (by omega)).trans (haFrame addr (by omega)))

theorem canonicalInterpolationCode_exec {m j W M : ℕ} [DecidableEq (StageField j)]
    (hm : 0 < m) (hmW : m < W) (hjW : stageFieldDegree j < W)
    (hcap : M + 1 ≤ 2 ^ stageFieldDegree j) (x : Data 44)
    (point : initialNodes j (M + 1)) (index : Fin m)
    (hx1 : x.regs 1 = M) (hx3 : x.regs 3 = stageModulus j) (hx4 : x.regs 4 = stageFieldDegree j)
    (hx36 : x.regs 36 = stageWord j point) (hx40 : x.regs 40 = galoisModulus m)
    (hx41 : x.regs 41 = m) (hx42 : x.regs 42 = index.val) (hx43 : x.regs 43 < 2 ^ m)
    (hsepNode : x.regs 0 + M ≤ x.regs 2) (hsepRow : x.regs 2 + M + 1 ≤ x.regs 37)
    (haddr : Fits W (x.regs 37 + (M + 1))) :
    let θ := (galoisPowerBasis m).1.gen
    let ψ := (galoisBasis m hm).coord index |>.comp (LinearMap.mulLeft F2
      (polynomialWordValue θ (x.regs 43)))
    ∃ y, ExecWithin W canonicalInterpolationCode x y (canonicalInterpolationBudget j M) ∧
      y.regs 39 = stageWord j (interpolationWeight θ ψ (initialNodes j (M + 1)) point) ∧
      (∀ r : Fin 44, (r.val < 5 ∨ r = 36 ∨ r = 37 ∨ 40 ≤ r.val) → y.regs r = x.regs r) ∧
      (∀ a, a < x.regs 0 ∨ x.regs 37 + (M + 1) ≤ a → y.mem a = x.mem a) := by
  obtain ⟨y, hy, hpost⟩ := canonicalInterpolationCode_exec_bounded (L := 2 ^ W) hm hmW hjW hcap x point index
    hx1 hx3 hx4 hx36 hx40 hx41 hx42 hx43 hsepNode hsepRow haddr haddr.le
  exact ⟨y, hy.toExecWithin, hpost⟩

/-- The number of other nodes in the canonical two-child interpolation prefix. -/
def childOtherCount (j : ℕ) : ℕ := 2 ^ j * (stageFieldDegree (j + 1) - 1)

private theorem childOtherCount_succ (j : ℕ) : childOtherCount j + 1 = childNodeCount j := by
  simp only [childOtherCount, childNodeCount, Nat.add_comm]

private theorem childOtherCount_fits_field (j : ℕ) :
    childOtherCount j + 1 ≤ 2 ^ stageFieldDegree j := by
  rw [childOtherCount_succ]
  exact (childNodeCount_le j).trans (Nat.pow_le_pow_right two_pos (by unfold stageFieldDegree; omega))

/-- The extent of the arithmetic scratch, including the last functional bit. -/
def terminalScratchEnd (aux : Data 50) : ℕ := aux.regs 3 + (aux.regs 5 + 1)

/-- The auxiliary invariant for canonical arithmetic. Auxiliary registers 0 to 3
hold the modulus table, other-node, coefficient and functional-bit bases. Register 5
holds the capacity of the other-node row. The table is indexed by field degree. -/
structure TerminalArithmeticReady (W top base span : ℕ) (aux : Data 50) : Prop where
  degree : stageFieldDegree top < W
  width : lagrangeWidth top ≤ W
  modAddress : Fits W (aux.regs 0 + stageFieldDegree top)
  modWords : ∀ m, 0 < m → m ≤ stageFieldDegree top →
    aux.mem (aux.regs 0 + m) = galoisModulus m
  nodeSpace : aux.regs 1 + aux.regs 5 ≤ aux.regs 2
  weightSpace : aux.regs 2 + aux.regs 5 + 1 ≤ aux.regs 3
  writeAddress : Fits W (terminalScratchEnd aux)
  modulusFrame : aux.regs 0 + stageFieldDegree top < aux.regs 1 ∨ terminalScratchEnd aux ≤ aux.regs 0
  workspaceFrame : base + span ≤ aux.regs 1 ∨ terminalScratchEnd aux ≤ base
  children : ∀ j < top, childOtherCount j ≤ aux.regs 5
  lowerings : ∀ j ≤ top, ∀ ℓ ≤ 2 * j - 1, loweringNodeCount j ℓ - 1 ≤ aux.regs 5

theorem terminalArithmeticReady_mono (W : ℕ) : TerminalReadyMonotone (TerminalArithmeticReady W) := by
  intro j k base count base' count' aux hk hb hbe h
  have hd : stageFieldDegree k ≤ stageFieldDegree j := by unfold stageFieldDegree; omega
  have hw : lagrangeWidth k ≤ lagrangeWidth j := by
    unfold lagrangeWidth
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (by omega)) 1
  refine ⟨hd.trans_lt h.degree, hw.trans h.width, h.modAddress.of_le (by omega),
    fun m hm hm' => h.modWords m hm (hm'.trans hd), h.nodeSpace,
    h.weightSpace, h.writeAddress, ?_, ?_, ?_, ?_⟩
  · rcases h.modulusFrame with hleft | hright
    · exact Or.inl (by omega)
    · exact Or.inr hright
  · rcases h.workspaceFrame with hleft | hright
    · exact Or.inl (hbe.trans hleft)
    · exact Or.inr (hright.trans hb)
  · exact fun a ha => h.children a (ha.trans_le hk)
  · exact fun a ha ℓ hℓ => h.lowerings a (ha.trans hk) ℓ hℓ

theorem terminalArithmeticReady_frame {W top base span : ℕ} {a b : Data 50}
    (h : TerminalArithmeticReady W top base span a)
    (hregs : ∀ r : Fin 50, r.val < 4 ∨ r = 5 → b.regs r = a.regs r)
    (hmem : ∀ addr, addr < a.regs 1 ∨ terminalScratchEnd a ≤ addr → b.mem addr = a.mem addr) :
    TerminalArithmeticReady W top base span b := by
  have he : terminalScratchEnd b = terminalScratchEnd a := by
    unfold terminalScratchEnd
    rw [hregs 3 (by decide), hregs 5 (by decide)]
  refine ⟨h.degree, h.width, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hregs 0 (by decide)]
    exact h.modAddress
  · intro m hm hm'
    rw [hregs 0 (by decide), hmem _ (by rcases h.modulusFrame with hl | hr <;> omega)]
    exact h.modWords m hm hm'
  · rw [hregs 1 (by decide), hregs 2 (by decide), hregs 5 (by decide)]
    exact h.nodeSpace
  · rw [hregs 2 (by decide), hregs 3 (by decide), hregs 5 (by decide)]
    exact h.weightSpace
  · rw [he]
    exact h.writeAddress
  · rw [hregs 0 (by decide), hregs 1 (by decide), he]
    exact h.modulusFrame
  · rw [hregs 1 (by decide), he]
    exact h.workspaceFrame
  · rw [hregs 5 (by decide)]
    exact h.children
  · rw [hregs 5 (by decide)]
    exact h.lowerings

/-- Memory-address bounds for the auxiliary inputs at a fixed allocation frontier. -/
structure TerminalArithmeticFrontier (L top : ℕ) (aux : Data 50) : Prop where
  modAddress : aux.regs 0 + stageFieldDegree top < L
  writeEnd : terminalScratchEnd aux ≤ L

private theorem TerminalArithmeticFrontier.of_word {W top base span : ℕ} {x : Data 50}
    (h : TerminalArithmeticReady W top base span x) :
    TerminalArithmeticFrontier (2 ^ W) top x :=
  ⟨h.modAddress, h.writeAddress.le⟩

private theorem TerminalArithmeticFrontier.of_frame {L top : ℕ} {x y : Data 64}
    (h : TerminalArithmeticFrontier L top (x.comap terminalAuxBank)) (hf : TerminalScratchFrame x y) :
    TerminalArithmeticFrontier L top (y.comap terminalAuxBank) := by
  constructor
  · change y.regs 14 + stageFieldDegree top < L
    rw [hf.registers 14 (by decide)]
    exact h.modAddress
  · change y.regs 17 + (y.regs 19 + 1) ≤ L
    rw [hf.registers 17 (by decide), hf.registers 19 (by decide)]
    exact h.writeEnd

private def terminalBoundedReady (W L top base span : ℕ) (aux : Data 50) : Prop :=
  TerminalArithmeticReady W top base span aux ∧ TerminalArithmeticFrontier L top aux

private theorem terminalBoundedReady_mono (W L : ℕ) : TerminalReadyMonotone (terminalBoundedReady W L) := by
  intro j k base span base' span' aux hk hb he h
  refine ⟨terminalArithmeticReady_mono W hk hb he h.1, ?_, h.2.writeEnd⟩
  have hd : stageFieldDegree k ≤ stageFieldDegree j := by unfold stageFieldDegree; omega
  exact (Nat.add_le_add_left hd _).trans_lt h.2.modAddress

private theorem stageWord_generator_pow {j : ℕ} (k : Fin (stageFieldDegree j)) :
    stageWord j (stageFieldGenerator j ^ k.val) = 1 <<< k.val := by
  have hfit : 1 <<< k.val < 2 ^ stageFieldDegree j := by
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right one_lt_two k.isLt
  have hword : stageElement j (1 <<< k.val) = stageFieldGenerator j ^ k.val := by
    rw [← polynomial_word_value_eq_stage_element j hfit]
    simp [polynomialWordValue, Cslib.polyOfCode_shiftLeft, Cslib.polyOfCode_one]
  rw [← hword, stage_word_stage_element j _ hfit]

private theorem interpolationWeight_congr_nodes {K E : Type*} [Field K] [Field E] [Algebra F2 K]
    [Algebra F2 E] [DecidableEq E] (θ : K) (ψ : K →ₗ[F2] F2) {A B : Finset E} (h : A = B) (a : A) (b : B)
    (hb : a.val = b.val) : interpolationWeight θ ψ A a = interpolationWeight θ ψ B b := by
  subst B
  rw [show a = b from Subtype.ext hb]

open Classical in
private theorem childWeightFormula_eq_prefix {j : ℕ} (stage : TruncationStage j)
    (ρ : Fin stage.childLabels.count) (side : Bool) (ζ : StageField (j + 1))
    (hnode : stage.childTrace.nodes = canonicalNodeChoice.child j)
    {β : Fin stage.expansion.count} {i : Fin (stageFieldDegree (j + 1))}
    {l r : stage.childTrace.nodes} (hlabel : stage.childTrace.label ρ = (β, i, l, r))
    (p : initialNodes j (childOtherCount j + 1))
    (hp : p.val = if side then r.val else l.val) :
    childWeightFormula stage ρ side ζ =
      interpolationWeight (stageFieldGenerator (j + 1))
        (if side then (stageProjection (j + 1)).comp
          (LinearMap.mulLeft F2
            (ζ * (stageWeightFormula stage (stage.childLabels.parent ρ) *
              stageFieldGenerator (j + 1) ^ i.val)))
          else (stageFieldBasis (j + 1)).coord i)
        (initialNodes j (childOtherCount j + 1)) p := by
  classical
  unfold childWeightFormula
  simp only [hlabel, interpolationWeightRow_eq]
  have hs : stage.childTrace.nodes = initialNodes j (childOtherCount j + 1) := by
    rw [childOtherCount_succ]
    exact hnode
  let χ := if side then (stageProjection (j + 1)).comp
    (LinearMap.mulLeft F2
      (ζ * (stageWeightFormula stage (stage.childLabels.parent ρ) * stageFieldGenerator (j + 1) ^ i.val)))
    else (stageFieldBasis (j + 1)).coord i
  have he : (if side then r else l).val = p.val := by cases side <;> exact hp.symm
  exact interpolationWeight_congr_nodes (stageFieldGenerator (j + 1)) χ hs (if side then r else l) p he

theorem TerminalScratchFrame.workspace {W top : ℕ} {x y : Data 64}
    (h : TerminalScratchFrame x y)
    (hready : TerminalArithmeticReady W top (x.regs 0) (x.regs 1) (x.comap terminalAuxBank))
    (addr : ℕ) (hlo : x.regs 0 ≤ addr) (hhi : addr < x.regs 0 + x.regs 1) :
    y.mem addr = x.mem addr := by
  have hdisj : x.regs 0 + x.regs 1 ≤ x.regs 15 ∨
      x.regs 17 + (x.regs 19 + 1) ≤ x.regs 0 := hready.workspaceFrame
  exact h.memory addr (by omega)

/-- The verifier for a local stage-weight routine used by the right branch.
Register 18 receives the stage weight. The routine preserves the decoded subtree,
the live input registers, and the auxiliary arithmetic workspace invariant. -/
def StageWeightStepCorrect (W : ℕ) (step : Code Basis.standard 64) (cost : ℕ → ℕ) : Prop :=
  ∀ {j} (stage : TruncationStage j) (ρ : Fin stage.childLabels.count) (row : DecodedNode)
    (x : Data 64), CanonicalFunctionalNode stage ρ row →
    x.regs 8 = j → Fits W (x.regs 0 + x.regs 1) →
    row.words.length ≤ x.regs 1 → HasWorkspaceWords x.mem (x.regs 0) row.words →
    TerminalArithmeticReady W (j + 1) (x.regs 0) (x.regs 1) (x.comap terminalAuxBank) →
    ∃ y, ExecWithin W step x y (cost j) ∧
      y.regs 18 = stageWord (j + 1) (stageWeightFormula stage (stage.childLabels.parent ρ)) ∧
      (∀ r : Fin 64, (r.val < 18 ∧ r ≠ 9 ∧ r ≠ 13) ∨ r = 19 → y.regs r = x.regs r) ∧
      (∀ addr, x.regs 0 ≤ addr → addr < x.regs 0 + x.regs 1 → y.mem addr = x.mem addr) ∧
      TerminalArithmeticReady W (j + 1) (x.regs 0) (x.regs 1) (y.comap terminalAuxBank)


def StageWeightStepCorrectBounded (W L : ℕ) (step : Code Basis.standard 64) (cost : ℕ → ℕ) : Prop :=
  ∀ {j} (stage : TruncationStage j) (ρ : Fin stage.childLabels.count) (row : DecodedNode)
    (x : Data 64), CanonicalFunctionalNode stage ρ row →
    x.regs 8 = j → Fits W (x.regs 0 + x.regs 1) → x.regs 0 + x.regs 1 ≤ L →
    row.words.length ≤ x.regs 1 → HasWorkspaceWords x.mem (x.regs 0) row.words →
    terminalBoundedReady W L (j + 1) (x.regs 0) (x.regs 1) (x.comap terminalAuxBank) →
    ∃ y, ExecBounded W L step x y (cost j) ∧
      y.regs 18 = stageWord (j + 1) (stageWeightFormula stage (stage.childLabels.parent ρ)) ∧
      (∀ r : Fin 64, (r.val < 18 ∧ r ≠ 9 ∧ r ≠ 13) ∨ r = 19 → y.regs r = x.regs r) ∧
      TerminalScratchFrame x y ∧
      TerminalArithmeticReady W (j + 1) (x.regs 0) (x.regs 1) (y.comap terminalAuxBank)

private def childInterpolationSetup : Code Basis.standard 64 :=
  .seq (.op (.const 25 1)) <|
  .seq (.op (.const 26 4)) <|
  .seq (.op (.const 27 6)) <|
  .seq (.op (.const 28 7)) <|
  .seq (.op (Op.bin .add 29 8 25)) <|
  .seq (.op (Op.bin .mul 24 29 26)) <|
  .seq (.op (Op.bin .add 61 24 26)) <|
  .seq (.op (Op.bin .add 30 14 24)) <|
  .seq (.op (.load 23 30)) <|
  .seq (.op (Op.bin .add 30 14 61)) <|
  .seq (.op (.load 60 30)) <|
  .seq (.op (Op.bin .shiftLeft 31 25 8)) <|
  .seq (.op (Op.bin .sub 32 61 25)) <|
  .seq (.op (Op.bin .mul 21 31 32)) <|
  .seq (.op (.copy 20 15)) <|
  .seq (.op (.copy 22 16)) <|
  .seq (.op (.copy 57 17)) <|
  .seq (.op (Op.bin .add 30 0 27)) <|
  .seq (.op (.load 62 30)) <|
  .seq (.op (Op.bin .add 30 0 28)) <|
  .seq (.op (Op.bin .add 30 30 10)) (.op (.load 56 30))

private structure ChildInterpolationInputs (x y : Data 64) (j basis point : ℕ) : Prop where
  regs : ∀ r : Fin 64, r.val < 20 → y.regs r = x.regs r
  memory : y.mem = x.mem
  nodesBase : y.regs 20 = x.regs 15
  count : y.regs 21 = childOtherCount j
  rowBase : y.regs 22 = x.regs 16
  childMod : y.regs 23 = stageModulus j
  childDeg : y.regs 24 = stageFieldDegree j
  one : y.regs 25 = 1
  pointWord : y.regs 56 = point
  weightsBase : y.regs 57 = x.regs 17
  parentMod : y.regs 60 = stageModulus (j + 1)
  parentDeg : y.regs 61 = stageFieldDegree (j + 1)
  basisWord : y.regs 62 = basis

private theorem childInterpolationSetup_exec_bounded {j W L basis point : ℕ} (x : Data 64)
    (hstage : x.regs 8 = j) (hside : x.regs 10 ≤ 1)
    (hspan : 9 ≤ x.regs 1) (haddr : Fits W (x.regs 0 + x.regs 1))
    (hbasis : x.mem (x.regs 0 + 6) = basis)
    (hpoint : x.mem (x.regs 0 + 7 + x.regs 10) = point)
    (hready : TerminalArithmeticReady W (j + 1) (x.regs 0) (x.regs 1) (x.comap terminalAuxBank))
    (hfrontier : x.regs 0 + x.regs 1 ≤ L)
    (hmodFrontier : x.regs 14 + stageFieldDegree (j + 1) < L) :
    ∃ y, ExecBounded W L childInterpolationSetup x y 22 ∧ ChildInterpolationInputs x y j basis point := by
  let dc := stageFieldDegree j
  let dp := stageFieldDegree (j + 1)
  have hdc : (j + 1) * 4 = dc := by simp [dc, stageFieldDegree, Nat.mul_comm]
  have hdp : dc + 4 = dp := by unfold dc dp stageFieldDegree; omega
  have hdcPos : 0 < dc := by unfold dc stageFieldDegree; omega
  have hdpPos : 0 < dp := by unfold dp stageFieldDegree; omega
  have hle : dc ≤ dp := by omega
  have hmodFit : Fits W (x.regs 14 + dp) := hready.modAddress
  have hcMod : x.mem (x.regs 14 + dc) = stageModulus j := hready.modWords dc hdcPos hle
  have hpMod : x.mem (x.regs 14 + dp) = stageModulus (j + 1) := hready.modWords dp hdpPos le_rfl
  have hbound : dp < W := hready.degree
  have hchildModFit : Fits W (x.regs 14 + dc) := hmodFit.of_le (by omega)
  have hdcFit : Fits W dc := hmodFit.of_le (by omega)
  have hdpFit : Fits W dp := hmodFit.of_le (by omega)
  have hdpMinusFit : Fits W (dp - 1) := hdpFit.of_le (by omega)
  have hjFit : Fits W (j + 1) := hdcFit.of_le (by unfold dc stageFieldDegree; omega)
  have hone : Fits W 1 := haddr.of_le (by omega)
  have hfour : Fits W 4 := haddr.of_le (by omega)
  have hsix : Fits W 6 := haddr.of_le (by omega)
  have hseven : Fits W 7 := haddr.of_le (by omega)
  have hbasisAddr : Fits W (x.regs 0 + 6) := haddr.of_le (by omega)
  have hpointAddr : Fits W (x.regs 0 + 7) := haddr.of_le (by omega)
  have hpointAddr' : Fits W (x.regs 0 + 7 + x.regs 10) := haddr.of_le (by omega)
  have hpow : Fits W (1 <<< j) := by
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right one_lt_two (by unfold dp stageFieldDegree at hbound; omega)
  have hcountCap : childOtherCount j ≤ x.regs 19 := hready.children j (by omega)
  have hscratchFit : Fits W (x.regs 17 + (x.regs 19 + 1)) := hready.writeAddress
  have hcountFit : Fits W (childOtherCount j) := hscratchFit.of_le (by omega)
  have hcountCalc : (1 <<< j) * (dp - 1) = childOtherCount j := by
    simp only [childOtherCount, Nat.shiftLeft_eq, one_mul, dp]
  let y := (((((((((((((((((((((x.set 25 1).set 26 4).set 27 6).set 28 7).set
    29 (j + 1)).set 24 dc).set 61 dp).set 30 (x.regs 14 + dc)).set 23 (stageModulus j)).set
    30 (x.regs 14 + dp)).set 60 (stageModulus (j + 1))).set 31 (1 <<< j)).set 32 (dp - 1)).set
    21 (childOtherCount j)).set 20 (x.regs 15)).set 22 (x.regs 16)).set 57 (x.regs 17)).set
    30 (x.regs 0 + 6)).set 62 basis).set 30 (x.regs 0 + 7)).set
    30 (x.regs 0 + 7 + x.regs 10)).set 56 point
  have hdpBound : x.regs 14 + dp < L := hmodFrontier
  have hdcBound : x.regs 14 + dc < L := by omega
  have hBasisBound : x.regs 0 + 6 < L := by omega
  have hPointBound : x.regs 0 + 7 + x.regs 10 < L := by omega
  have hy : ExecBounded W L childInterpolationSetup x y 22 := by
    unfold childInterpolationSetup
    refine execBounded_of_linear ?_ (Nat.le_refl _)
    iterate 21
      refine' execBoundedExact_linearSeq (y := _) ?_ ?_
      case refine'_2 =>
        refine execBoundedExact_op_of_exec ?_ ?_
        · wram_exec [y, hstage, hcMod, hpMod, hdc, hdp, hbasis, hpoint, hmodFit, hchildModFit, hdcFit,
            hdpFit, hdpMinusFit, hjFit, hone, hfour, hsix, hseven, hbasisAddr, hpointAddr, hpointAddr',
            hpow, hcountFit, hcountCalc, hdpBound, hdcBound, hBasisBound, hPointBound]
          rfl
        · first | exact True.intro | exact hdcBound | exact hdpBound | exact hBasisBound
    refine execBoundedExact_op_of_exec ?_ ?_
    · wram_exec [y, hstage, hcMod, hpMod, hdc, hdp, hbasis, hpoint, hmodFit, hchildModFit, hdcFit,
        hdpFit, hdpMinusFit, hjFit, hone, hfour, hsix, hseven, hbasisAddr, hpointAddr, hpointAddr',
        hpow, hcountFit, hcountCalc, hdpBound, hdcBound, hBasisBound, hPointBound]
    · exact hPointBound
  refine ⟨y, hy, ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro r hr
    have hn (s : Fin 64) (hs : 20 ≤ s.val) : r ≠ s := by
      intro h
      have hh := h ▸ hr
      omega
    simp only [y, Data.set_regs_of_ne (hn 25 (by decide)), Data.set_regs_of_ne (hn 26 (by decide)),
      Data.set_regs_of_ne (hn 27 (by decide)), Data.set_regs_of_ne (hn 28 (by decide)),
      Data.set_regs_of_ne (hn 29 (by decide)), Data.set_regs_of_ne (hn 24 (by decide)),
      Data.set_regs_of_ne (hn 61 (by decide)), Data.set_regs_of_ne (hn 30 (by decide)),
      Data.set_regs_of_ne (hn 23 (by decide)), Data.set_regs_of_ne (hn 60 (by decide)),
      Data.set_regs_of_ne (hn 31 (by decide)), Data.set_regs_of_ne (hn 32 (by decide)),
      Data.set_regs_of_ne (hn 21 (by decide)), Data.set_regs_of_ne (hn 20 (by decide)),
      Data.set_regs_of_ne (hn 22 (by decide)), Data.set_regs_of_ne (hn 57 (by decide)),
      Data.set_regs_of_ne (hn 62 (by decide)), Data.set_regs_of_ne (hn 56 (by decide))]
  all_goals simp [y, Data.set_regs, dc, dp]

private theorem childInterpolationSetup_exec {j W basis point : ℕ} (x : Data 64)
    (hstage : x.regs 8 = j) (hside : x.regs 10 ≤ 1)
    (hspan : 9 ≤ x.regs 1) (haddr : Fits W (x.regs 0 + x.regs 1))
    (hbasis : x.mem (x.regs 0 + 6) = basis)
    (hpoint : x.mem (x.regs 0 + 7 + x.regs 10) = point)
    (hready : TerminalArithmeticReady W (j + 1) (x.regs 0) (x.regs 1) (x.comap terminalAuxBank)) :
    ∃ y, ExecWithin W childInterpolationSetup x y 22 ∧ ChildInterpolationInputs x y j basis point := by
  obtain ⟨y, hy, hinputs⟩ :=
    childInterpolationSetup_exec_bounded (L := 2 ^ W)
      x hstage hside hspan haddr hbasis hpoint hready haddr.le hready.modAddress
  exact ⟨y, hy.toExecWithin, hinputs⟩

private def childScaleMulBasisBank : Fin 9 → Fin 64 := ![18, 33, 60, 61, 34, 35, 36, 37, 38]

private def childScaleMulRootBank : Fin 9 → Fin 64 := ![4, 34, 60, 61, 63, 35, 36, 37, 38]

private theorem childScaleMulBasisBank_injective : childScaleMulBasisBank.Injective := by decide

private theorem childScaleMulRootBank_injective : childScaleMulRootBank.Injective := by decide

private def childScaleRightCode : Code Basis.standard 64 :=
  .seq (.op (Op.bin .shiftLeft 33 25 62)) <|
  .seq (fieldMulCode.rename childScaleMulBasisBank) <|
  .seq (fieldMulCode.rename childScaleMulRootBank) (.op (.const 62 0))

private def childScaleCode : Code Basis.standard 64 :=
  .branch (.lt 10 25) (.op (.const 63 1)) childScaleRightCode

private def childCoordinate {j : ℕ} (side : Bool) (i : Fin (stageFieldDegree (j + 1))) :
    Fin (stageFieldDegree (j + 1)) :=
  if side then ⟨0, by unfold stageFieldDegree; omega⟩ else i

private def childScaleKept (r : Fin 64) : Prop :=
  (r.val < 25 ∧ r ≠ 4 ∧ r ≠ 18) ∨ r = 56 ∨ r = 57 ∨ r = 60 ∨ r = 61

private instance (r : Fin 64) : Decidable (childScaleKept r) := by
  unfold childScaleKept
  infer_instance

private theorem childScaleMulBasisBank_kept :
    ∀ r, childScaleKept (childScaleMulBasisBank r) → r = 2 ∨ r = 3 := by decide

private theorem childScaleMulRootBank_kept :
    ∀ r, childScaleKept (childScaleMulRootBank r) → r = 2 ∨ r = 3 := by decide

private theorem childScaleCode_exec {j W : ℕ} (x : Data 64)
    (hW : stageFieldDegree (j + 1) < W) (side : Bool)
    (ζ s : StageField (j + 1)) (i : Fin (stageFieldDegree (j + 1)))
    (hside : x.regs 10 = side.toNat) (hζ : x.regs 4 = stageWord (j + 1) ζ)
    (hw : x.regs 18 = stageWord (j + 1) s) (hone : x.regs 25 = 1)
    (hi : x.regs 62 = i.val) (hmod : x.regs 60 = stageModulus (j + 1))
    (hdegree : x.regs 61 = stageFieldDegree (j + 1)) :
    ∃ y, ExecWithin W childScaleCode x y (22 * stageFieldDegree (j + 1) + 16) ∧
      (∀ r : Fin 64, childScaleKept r → y.regs r = x.regs r) ∧ y.mem = x.mem ∧
      y.regs 62 = (childCoordinate side i).val ∧
      y.regs 63 = stageWord (j + 1)
        (if side then ζ * (s * stageFieldGenerator (j + 1) ^ i.val) else 1) := by
  cases side
  · let y := x.set 63 1
    have hc : (Cond.lt 10 25).Holds x := by simp [Cond.holds_lt, hside, hone]
    have hfit : Fits W 1 := Nat.one_lt_two_pow (by omega)
    have hy : ExecWithin W childScaleCode x y 2 := ExecWithin.branch_pos hc (ExecWithin.const hfit)
    refine ⟨y, hy.mono (by omega), ?_, rfl, ?_, ?_⟩
    · intro r hr
      have hn : r ≠ 63 := fun he => (by decide : ¬ childScaleKept 63) (he ▸ hr)
      exact Data.set_regs_of_ne hn _
    · simpa [y, Data.set_regs, childCoordinate] using hi
    · simp [y, Data.set_regs, stage_word_one]
  · let p := stageFieldGenerator (j + 1) ^ i.val
    let a := x.set 33 (stageWord (j + 1) p)
    have hpow := stageWord_generator_pow i
    have hwordFit : Fits W (1 <<< i.val) := by
      rw [← hpow]
      exact (stage_word_lt _ p).trans_le (Nat.pow_le_pow_right two_pos hW.le)
    have ha : ExecWithin (B := Basis.standard) W (.op (Op.bin .shiftLeft 33 25 62)) x a 1 := by
      wram_exec [a, hi, hone, hpow, hwordFit]
      simp only [a, p, hpow]
    have haKeep (r : Fin 64) (hr : childScaleKept r) : a.regs r = x.regs r := by
      have hn : r ≠ 33 := fun he => (by decide : ¬ childScaleKept 33) (he ▸ hr)
      exact Data.set_regs_of_ne hn _
    have ha18 : a.regs 18 = stageWord (j + 1) s := (Data.set_regs_of_ne (by decide) _).trans hw
    have ha33 : a.regs 33 = stageWord (j + 1) p := Data.set_regs_self _ _ _
    obtain ⟨b, hb, ⟨hb34, hbmod, hbdegree, hbmem⟩, hbframe⟩ :=
      ExecWithin.rename_post childScaleMulBasisBank_injective
        (stage_word_mul_code_exec_within (j + 1) (x := a.comap childScaleMulBasisBank) hW
          s p ha18 ha33 ((haKeep 60 (by decide)).trans hmod) ((haKeep 61 (by decide)).trans hdegree))
    have hbKeep (r : Fin 64) (hr : childScaleKept r) : b.regs r = x.regs r := by
      apply Eq.trans ?_ (haKeep r hr)
      refine preservedRegisters_of_rename childScaleMulBasisBank_kept (fun t ht => ?_) hbframe r hr
      rcases ht with rfl | rfl
      · exact hbmod.trans ((haKeep 60 (by decide)).trans hmod).symm
      · exact hbdegree.trans ((haKeep 61 (by decide)).trans hdegree).symm
    have hb4 : b.regs 4 = stageWord (j + 1) ζ :=
      (hbframe 4 (by decide)).trans ((Data.set_regs_of_ne (by decide) _).trans hζ)
    obtain ⟨c, hc, ⟨hc63, hcmod, hcdegree, hcmem⟩, hcframe⟩ :=
      ExecWithin.rename_post childScaleMulRootBank_injective
        (stage_word_mul_code_exec_within (j + 1) (x := b.comap childScaleMulRootBank) hW
          ζ (s * p) hb4 hb34 ((hbKeep 60 (by decide)).trans hmod) ((hbKeep 61 (by decide)).trans hdegree))
    have hcKeep (r : Fin 64) (hr : childScaleKept r) : c.regs r = x.regs r := by
      apply Eq.trans ?_ (hbKeep r hr)
      refine preservedRegisters_of_rename childScaleMulRootBank_kept (fun t ht => ?_) hcframe r hr
      rcases ht with rfl | rfl
      · exact hcmod.trans ((hbKeep 60 (by decide)).trans hmod).symm
      · exact hcdegree.trans ((hbKeep 61 (by decide)).trans hdegree).symm
    let y := c.set 62 0
    have hy : ExecWithin (B := Basis.standard) W (.op (.const 62 0)) c y 1 :=
      ExecWithin.const (Nat.two_pow_pos _)
    have hcond : ¬ (Cond.lt 10 25).Holds x := by simp [Cond.holds_lt, hside, hone]
    refine ⟨y, (ExecWithin.branch_neg hcond (ha.seq (hb.seq (hc.seq hy)))).mono (by omega),
      ?_, hcmem.trans hbmem, ?_, ?_⟩
    · intro r hr
      have hn : r ≠ 62 := fun he => (by decide : ¬ childScaleKept 62) (he ▸ hr)
      exact (Data.set_regs_of_ne hn _).trans (hcKeep r hr)
    · simp [y, Data.set_regs, childCoordinate]
    · exact (Data.set_regs_of_ne (by decide : (63 : Fin 64) ≠ 62) _).trans hc63


private def childInterpolationBank (r : Fin 44) : Fin 64 := ⟨20 + r.val, by omega⟩

private theorem childInterpolationBank_injective : childInterpolationBank.Injective := by
  intro a b he
  have hv := congrArg (fun r : Fin 64 => r.val) he
  change 20 + a.val = 20 + b.val at hv
  exact Fin.ext (by omega)

private theorem childInterpolationBank_outside (r : Fin 64) (hr : r.val < 20) :
    ∀ s, childInterpolationBank s ≠ r := by
  intro s h
  have hv := congrArg (fun k : Fin 64 => k.val) h
  change 20 + s.val = r.val at hv
  omega

/-- Complete the child interpolation after a local calculation of the stage weight.
The canonical node point and basis coordinate are read from the decoded preorder
header, and the returned multiplier replaces register 4. -/
def terminalChildStepCode (stageWeight : Code Basis.standard 64) : Code Basis.standard 64 :=
  .seq stageWeight <|
  .seq childInterpolationSetup <|
  .seq childScaleCode <|
  .seq (canonicalInterpolationCode.rename childInterpolationBank) (.op (.copy 4 59))

/-- Instruction count for the canonical child interpolation and its stage-weight call. -/
def terminalChildStepBudget (stageCost : ℕ → ℕ) (j : ℕ) : ℕ :=
  stageCost j + 22 + (22 * stageFieldDegree (j + 1) + 16) +
    canonicalInterpolationBudget j (childOtherCount j) + 1

private theorem auxReg_childScaleKept : ∀ r : Fin 50, r.val < 4 ∨ r = 5 →
    (terminalAuxBank r).val < 20 ∧ terminalAuxBank r ≠ 4 ∧ terminalAuxBank r ≠ 18 := by decide

/-- The caller's stage weight and the interpolated child coefficient together give the
exact multiplier for the selected branch. -/
theorem terminalChildStepCode_correct_frame_bounded {W L : ℕ} {stageWeight : Code Basis.standard 64}
    {stageCost : ℕ → ℕ} (hstageWeight : StageWeightStepCorrectBounded W L stageWeight stageCost) :
    TerminalStepCorrectBounded W L TerminalScratchFrame CanonicalFunctionalNode (terminalBoundedReady W L)
      (terminalChildStepCode stageWeight) (terminalChildStepBudget stageCost) := by
  classical
  intro j stage ρ row side ζ x hNode hx8 hx10 hx4 hxAddr hxFrontier hxSpan hxWords hxReady
  obtain ⟨hxReady, hxArithmeticFrontier⟩ := hxReady
  obtain ⟨a, ha, haWeight, haReg, haFrame, haReady⟩ :=
    hstageWeight stage ρ row x hNode hx8 hxAddr hxFrontier hxSpan hxWords ⟨hxReady, hxArithmeticFrontier⟩
  have ha0 : a.regs 0 = x.regs 0 := haReg 0 (by decide)
  have ha1 : a.regs 1 = x.regs 1 := haReg 1 (by decide)
  have ha8 : a.regs 8 = j := (haReg 8 (by decide)).trans hx8
  have ha10 : a.regs 10 = side.toNat := (haReg 10 (by decide)).trans hx10
  have ha4 : a.regs 4 = stageWord (j + 1) ζ := (haReg 4 (by decide)).trans hx4
  have haAddr : Fits W (a.regs 0 + a.regs 1) := by rwa [ha0, ha1]
  have haBound : a.regs 0 + a.regs 1 ≤ L := by rwa [ha0, ha1]
  have haFrontier := hxArithmeticFrontier.of_frame haFrame
  have haSpan : row.words.length ≤ a.regs 1 := by rwa [ha1]
  have haReady' : TerminalArithmeticReady W (j + 1) (a.regs 0) (a.regs 1) (a.comap terminalAuxBank) := by
    rwa [ha0, ha1]
  have haRow : HasWorkspaceWords a.mem (a.regs 0) row.words := by
    intro k hk
    rw [ha0, haFrame.workspace hxReady _ (by omega) (by omega)]
    exact hxWords k hk
  obtain ⟨rfl, _, _, _, hChildNodes⟩ := hNode
  rcases hlabel : stage.childTrace.label ρ with ⟨β, index, l, r⟩
  let selected := if side then r else l
  have hs : stage.childTrace.nodes = initialNodes j (childOtherCount j + 1) := by
    rw [childOtherCount_succ]
    exact hChildNodes
  let point : initialNodes j (childOtherCount j + 1) := ⟨selected.val, hs ▸ selected.property⟩
  have hpoint : point.val = if side then r.val else l.val := by cases side <;> rfl
  have haReadBasis : a.mem (a.regs 0 + 6) = index.val := by
    simpa [decodedNodeOfTrace, hlabel, DecodedNode.words] using
      haRow 6 (by rw [DecodedNode.length_words]; omega)
  have haReadPoint : a.mem (a.regs 0 + 7 + a.regs 10) = stageWord j point := by
    rw [ha10]
    cases side
    · simpa [decodedNodeOfTrace, hlabel, DecodedNode.words, point, selected, nodeIndex] using
        haRow 7 (by rw [DecodedNode.length_words]; omega)
    · simpa [decodedNodeOfTrace, hlabel, DecodedNode.words, point, selected, nodeIndex, Nat.add_assoc] using
        haRow 8 (by rw [DecodedNode.length_words]; omega)
  have haMinSpan : 9 ≤ a.regs 1 := by
    rw [DecodedNode.length_words] at haSpan
    omega
  obtain ⟨b, hb, hbInput⟩ := childInterpolationSetup_exec_bounded (L := L) a ha8
    (by rw [ha10]; cases side <;> decide) haMinSpan haAddr haReadBasis haReadPoint haReady' haBound haFrontier.modAddress
  let s := stageWeightFormula stage (stage.childLabels.parent ρ)
  let scale := if side then ζ * (s * stageFieldGenerator (j + 1) ^ index.val) else 1
  let coordinate := childCoordinate side index
  obtain ⟨c, hc, hcRegs, hcMem, hcIndex, hcScale⟩ :=
    childScaleCode_exec b haReady'.degree side ζ s index
      ((hbInput.regs 10 (by decide)).trans ha10) ((hbInput.regs 4 (by decide)).trans ha4)
      ((hbInput.regs 18 (by decide)).trans haWeight) hbInput.one
      hbInput.basisWord hbInput.parentMod hbInput.parentDeg
  let q := c.comap childInterpolationBank
  have hq0 : q.regs 0 = a.regs 15 := (hcRegs 20 (by decide)).trans hbInput.nodesBase
  have hq1 : q.regs 1 = childOtherCount j := (hcRegs 21 (by decide)).trans hbInput.count
  have hq2 : q.regs 2 = a.regs 16 := (hcRegs 22 (by decide)).trans hbInput.rowBase
  have hq3 : q.regs 3 = stageModulus j := (hcRegs 23 (by decide)).trans hbInput.childMod
  have hq4 : q.regs 4 = stageFieldDegree j := (hcRegs 24 (by decide)).trans hbInput.childDeg
  have hq36 : q.regs 36 = stageWord j point := (hcRegs 56 (by decide)).trans hbInput.pointWord
  have hq37 : q.regs 37 = a.regs 17 := (hcRegs 57 (by decide)).trans hbInput.weightsBase
  have hq40 : q.regs 40 = galoisModulus (stageFieldDegree (j + 1)) :=
    (hcRegs 60 (by decide)).trans hbInput.parentMod
  have hq41 : q.regs 41 = stageFieldDegree (j + 1) := (hcRegs 61 (by decide)).trans hbInput.parentDeg
  have hq42 : q.regs 42 = coordinate.val := hcIndex
  have hq43 : q.regs 43 = stageWord (j + 1) scale := hcScale
  have hcap : childOtherCount j ≤ a.regs 19 := haReady'.children j (by omega)
  have hmodWidth : stageFieldDegree j < W :=
    (show stageFieldDegree j ≤ stageFieldDegree (j + 1) by unfold stageFieldDegree; omega).trans_lt haReady'.degree
  have hspace1 : a.regs 15 + a.regs 19 ≤ a.regs 16 := haReady'.nodeSpace
  have hspace2 : a.regs 16 + a.regs 19 + 1 ≤ a.regs 17 := haReady'.weightSpace
  have hwrite : Fits W (a.regs 17 + (a.regs 19 + 1)) := haReady'.writeAddress
  have hm : 0 < stageFieldDegree (j + 1) := by unfold stageFieldDegree; omega
  obtain ⟨d, hd, ⟨hd39, _, hdFrame⟩, hdRegFrame⟩ :=
    execBounded_rename_post childInterpolationBank_injective
      (canonicalInterpolationCode_exec_bounded (L := L) hm haReady'.degree hmodWidth
        (childOtherCount_fits_field j) q point coordinate hq1 hq3 hq4 hq36 hq40 hq41 hq42
        (hq43.symm ▸ stage_word_lt _ scale) (by rw [hq0, hq2]; omega)
        (by rw [hq2, hq37]; omega) (by rw [hq37]; exact hwrite.of_le (by omega))
        (by
          have he : a.regs 17 + (a.regs 19 + 1) ≤ L := haFrontier.writeEnd
          rw [hq37]
          omega))
  have hdFrame' (addr : ℕ) (h : addr < a.regs 15 ∨ a.regs 17 + (a.regs 19 + 1) ≤ addr) :
      d.mem addr = a.mem addr := by
    have he : d.mem addr = c.mem addr := by
      apply hdFrame
      rw [hq0, hq37]
      omega
    exact he.trans (congrFun (hcMem.trans hbInput.memory) addr)
  have hscaleValue : polynomialWordValue (galoisPowerBasis (stageFieldDegree (j + 1))).1.gen
      (q.regs 43) = scale := by
    change polynomialWordValue (stageFieldGenerator (j + 1)) (q.regs 43) = scale
    rw [hq43, polynomial_word_value_eq_stage_element _ (stage_word_lt _ _), stage_element_stage_word]
  change d.regs 59 = _ at hd39
  rw [hscaleValue] at hd39
  have hψ : ((galoisBasis _ hm).coord coordinate).comp (LinearMap.mulLeft F2 scale) =
      if side then (stageProjection (j + 1)).comp
        (LinearMap.mulLeft F2
          (ζ * (stageWeightFormula stage (stage.childLabels.parent ρ) * stageFieldGenerator (j + 1) ^ index.val)))
        else (stageFieldBasis (j + 1)).coord index := by
    cases side
    · ext v
      simp [coordinate, childCoordinate, scale, stageFieldBasis]
    · rfl
  have hresult : d.regs 59 = stageWord j (childWeightFormula stage ρ side ζ) := by
    rw [childWeightFormula_eq_prefix stage ρ side ζ hChildNodes hlabel point hpoint, ← hψ]
    exact hd39
  let y := d.set 4 (d.regs 59)
  have hy : ExecBounded (B := Basis.standard) W L (.op (.copy 4 59)) d y 1 := ExecBounded.copy
  have hyKeep (r : Fin 64) (hr : r.val < 20) (h4 : r ≠ 4) (h18 : r ≠ 18) :
      y.regs r = a.regs r :=
    (Data.set_regs_of_ne h4 _).trans <|
      (hdRegFrame r (childInterpolationBank_outside r hr)).trans <|
        (hcRegs r (Or.inl ⟨by omega, h4, h18⟩)).trans (hbInput.regs r hr)
  have hInterpolationFrame : TerminalScratchFrame a y := by
    refine ⟨?_, hdFrame'⟩
    intro r hr
    have h14 := terminalInputRegister_ge hr
    apply hyKeep r
    · rcases hr with ⟨_, hlt⟩ | rfl
      · omega
      · decide
    · intro h
      subst r
      contradiction
    · intro h
      subst r
      exact (by decide : ¬TerminalInputRegister 18) hr
  refine ⟨y, (ha.seq (hb.seq ((ExecBounded.of_execWithin_regOnly (by decide) hc).seq (hd.seq hy)))).mono ?_,
    (Data.set_regs_self _ _ _).trans hresult, ?_, ?_, ?_, ?_⟩
  · unfold terminalChildStepBudget
    omega
  · intro r hr
    have hsmall : r.val < 18 := by
      rcases hr with ⟨hr8, _⟩ | rfl | rfl <;> omega
    have hne (k : Fin 64) (hk : 18 ≤ k.val) : r ≠ k := by
      intro h
      have hh := h ▸ hsmall
      omega
    have hne4 : r ≠ 4 := by
      rcases hr with ⟨_, hn⟩ | rfl | rfl <;> first | exact hn | decide
    have hn9 : r ≠ 9 := by
      intro he
      subst r
      exact (by decide : ¬ (((9 : Fin 64).val < 8 ∧ (9 : Fin 64) ≠ 4) ∨
        (9 : Fin 64) = 11 ∨ (9 : Fin 64) = 12)) hr
    have hn13 : r ≠ 13 := by
      intro he
      subst r
      exact (by decide : ¬ (((13 : Fin 64).val < 8 ∧ (13 : Fin 64) ≠ 4) ∨
        (13 : Fin 64) = 11 ∨ (13 : Fin 64) = 12)) hr
    exact (hyKeep r (by omega) hne4 (hne 18 (by decide))).trans
      (haReg r (Or.inl ⟨hsmall, hn9, hn13⟩))
  · intro addr hl hr
    have hwf : a.regs 0 + a.regs 1 ≤ a.regs 15 ∨
        a.regs 17 + (a.regs 19 + 1) ≤ a.regs 0 := haReady'.workspaceFrame
    exact (hdFrame' addr (by rw [ha0, ha1] at hwf; omega)).trans (haFrame.workspace hxReady addr hl hr)
  · exact haFrame.trans hInterpolationFrame
  · refine ⟨terminalArithmeticReady_frame haReady (fun r hr => ?_) (fun addr haddr => hdFrame' addr haddr),
      haFrontier.of_frame hInterpolationFrame⟩
    obtain ⟨hr20, hn4, hn18⟩ := auxReg_childScaleKept r hr
    exact hyKeep (terminalAuxBank r) hr20 hn4 hn18

theorem terminalChildStepCode_correct {W : ℕ} {stageWeight : Code Basis.standard 64}
    {stageCost : ℕ → ℕ} (hstageWeight : StageWeightStepCorrect W stageWeight stageCost) :
    TerminalStepCorrect W CanonicalFunctionalNode (TerminalArithmeticReady W)
      (terminalChildStepCode stageWeight) (terminalChildStepBudget stageCost) := by
  classical
  intro j stage ρ row side ζ x hNode hx8 hx10 hx4 hxAddr hxSpan hxWords hxReady
  obtain ⟨a, ha, haWeight, haReg, haFrame, haReady⟩ :=
    hstageWeight stage ρ row x hNode hx8 hxAddr hxSpan hxWords hxReady
  have ha0 : a.regs 0 = x.regs 0 := haReg 0 (by decide)
  have ha1 : a.regs 1 = x.regs 1 := haReg 1 (by decide)
  have ha8 : a.regs 8 = j := (haReg 8 (by decide)).trans hx8
  have ha10 : a.regs 10 = side.toNat := (haReg 10 (by decide)).trans hx10
  have ha4 : a.regs 4 = stageWord (j + 1) ζ := (haReg 4 (by decide)).trans hx4
  have haAddr : Fits W (a.regs 0 + a.regs 1) := by rwa [ha0, ha1]
  have haSpan : row.words.length ≤ a.regs 1 := by rwa [ha1]
  have haReady' : TerminalArithmeticReady W (j + 1) (a.regs 0) (a.regs 1) (a.comap terminalAuxBank) := by
    rwa [ha0, ha1]
  have haRow : HasWorkspaceWords a.mem (a.regs 0) row.words := by
    intro k hk
    rw [ha0, haFrame _ (by omega) (by omega)]
    exact hxWords k hk
  obtain ⟨rfl, _, _, _, hChildNodes⟩ := hNode
  rcases hlabel : stage.childTrace.label ρ with ⟨β, index, l, r⟩
  let selected := if side then r else l
  have hs : stage.childTrace.nodes = initialNodes j (childOtherCount j + 1) := by
    rw [childOtherCount_succ]
    exact hChildNodes
  let point : initialNodes j (childOtherCount j + 1) := ⟨selected.val, hs ▸ selected.property⟩
  have hpoint : point.val = if side then r.val else l.val := by cases side <;> rfl
  have haReadBasis : a.mem (a.regs 0 + 6) = index.val := by
    simpa [decodedNodeOfTrace, hlabel, DecodedNode.words] using
      haRow 6 (by rw [DecodedNode.length_words]; omega)
  have haReadPoint : a.mem (a.regs 0 + 7 + a.regs 10) = stageWord j point := by
    rw [ha10]
    cases side
    · simpa [decodedNodeOfTrace, hlabel, DecodedNode.words, point, selected, nodeIndex] using
        haRow 7 (by rw [DecodedNode.length_words]; omega)
    · simpa [decodedNodeOfTrace, hlabel, DecodedNode.words, point, selected, nodeIndex, Nat.add_assoc] using
        haRow 8 (by rw [DecodedNode.length_words]; omega)
  have haMinSpan : 9 ≤ a.regs 1 := by
    rw [DecodedNode.length_words] at haSpan
    omega
  obtain ⟨b, hb, hbInput⟩ := childInterpolationSetup_exec a ha8
    (by rw [ha10]; cases side <;> decide) haMinSpan haAddr haReadBasis haReadPoint haReady'
  let s := stageWeightFormula stage (stage.childLabels.parent ρ)
  let scale := if side then ζ * (s * stageFieldGenerator (j + 1) ^ index.val) else 1
  let coordinate := childCoordinate side index
  obtain ⟨c, hc, hcRegs, hcMem, hcIndex, hcScale⟩ :=
    childScaleCode_exec b haReady'.degree side ζ s index
      ((hbInput.regs 10 (by decide)).trans ha10) ((hbInput.regs 4 (by decide)).trans ha4)
      ((hbInput.regs 18 (by decide)).trans haWeight) hbInput.one
      hbInput.basisWord hbInput.parentMod hbInput.parentDeg
  let q := c.comap childInterpolationBank
  have hq0 : q.regs 0 = a.regs 15 := (hcRegs 20 (by decide)).trans hbInput.nodesBase
  have hq1 : q.regs 1 = childOtherCount j := (hcRegs 21 (by decide)).trans hbInput.count
  have hq2 : q.regs 2 = a.regs 16 := (hcRegs 22 (by decide)).trans hbInput.rowBase
  have hq3 : q.regs 3 = stageModulus j := (hcRegs 23 (by decide)).trans hbInput.childMod
  have hq4 : q.regs 4 = stageFieldDegree j := (hcRegs 24 (by decide)).trans hbInput.childDeg
  have hq36 : q.regs 36 = stageWord j point := (hcRegs 56 (by decide)).trans hbInput.pointWord
  have hq37 : q.regs 37 = a.regs 17 := (hcRegs 57 (by decide)).trans hbInput.weightsBase
  have hq40 : q.regs 40 = galoisModulus (stageFieldDegree (j + 1)) :=
    (hcRegs 60 (by decide)).trans hbInput.parentMod
  have hq41 : q.regs 41 = stageFieldDegree (j + 1) := (hcRegs 61 (by decide)).trans hbInput.parentDeg
  have hq42 : q.regs 42 = coordinate.val := hcIndex
  have hq43 : q.regs 43 = stageWord (j + 1) scale := hcScale
  have hcap : childOtherCount j ≤ a.regs 19 := haReady'.children j (by omega)
  have hmodWidth : stageFieldDegree j < W :=
    (show stageFieldDegree j ≤ stageFieldDegree (j + 1) by unfold stageFieldDegree; omega).trans_lt haReady'.degree
  have hspace1 : a.regs 15 + a.regs 19 ≤ a.regs 16 := haReady'.nodeSpace
  have hspace2 : a.regs 16 + a.regs 19 + 1 ≤ a.regs 17 := haReady'.weightSpace
  have hwrite : Fits W (a.regs 17 + (a.regs 19 + 1)) := haReady'.writeAddress
  have hm : 0 < stageFieldDegree (j + 1) := by unfold stageFieldDegree; omega
  obtain ⟨d, hd, ⟨hd39, _, hdFrame⟩, hdRegFrame⟩ :=
    ExecWithin.rename_post childInterpolationBank_injective
      (canonicalInterpolationCode_exec hm haReady'.degree hmodWidth
        (childOtherCount_fits_field j) q point coordinate hq1 hq3 hq4 hq36 hq40 hq41 hq42
        (hq43.symm ▸ stage_word_lt _ scale) (by rw [hq0, hq2]; omega)
        (by rw [hq2, hq37]; omega) (by rw [hq37]; exact hwrite.of_le (by omega)))
  have hdFrame' (addr : ℕ) (h : addr < a.regs 15 ∨ a.regs 17 + (a.regs 19 + 1) ≤ addr) :
      d.mem addr = a.mem addr := by
    have he : d.mem addr = c.mem addr := by
      apply hdFrame
      rw [hq0, hq37]
      omega
    exact he.trans (congrFun (hcMem.trans hbInput.memory) addr)
  have hscaleValue : polynomialWordValue (galoisPowerBasis (stageFieldDegree (j + 1))).1.gen
      (q.regs 43) = scale := by
    change polynomialWordValue (stageFieldGenerator (j + 1)) (q.regs 43) = scale
    rw [hq43, polynomial_word_value_eq_stage_element _ (stage_word_lt _ _), stage_element_stage_word]
  change d.regs 59 = _ at hd39
  rw [hscaleValue] at hd39
  have hψ : ((galoisBasis _ hm).coord coordinate).comp (LinearMap.mulLeft F2 scale) =
      if side then (stageProjection (j + 1)).comp
        (LinearMap.mulLeft F2
          (ζ * (stageWeightFormula stage (stage.childLabels.parent ρ) * stageFieldGenerator (j + 1) ^ index.val)))
        else (stageFieldBasis (j + 1)).coord index := by
    cases side
    · ext v
      simp [coordinate, childCoordinate, scale, stageFieldBasis]
    · rfl
  have hresult : d.regs 59 = stageWord j (childWeightFormula stage ρ side ζ) := by
    rw [childWeightFormula_eq_prefix stage ρ side ζ hChildNodes hlabel point hpoint, ← hψ]
    exact hd39
  let y := d.set 4 (d.regs 59)
  have hy : ExecWithin (B := Basis.standard) W (.op (.copy 4 59)) d y 1 := ExecWithin.copy
  have hyKeep (r : Fin 64) (hr : r.val < 20) (h4 : r ≠ 4) (h18 : r ≠ 18) :
      y.regs r = a.regs r :=
    (Data.set_regs_of_ne h4 _).trans <|
      (hdRegFrame r (childInterpolationBank_outside r hr)).trans <|
        (hcRegs r (Or.inl ⟨by omega, h4, h18⟩)).trans (hbInput.regs r hr)
  refine ⟨y, (ha.seq (hb.seq (hc.seq (hd.seq hy)))).mono ?_,
    (Data.set_regs_self _ _ _).trans hresult, ?_, ?_, ?_⟩
  · unfold terminalChildStepBudget
    omega
  · intro r hr
    have hsmall : r.val < 18 := by
      rcases hr with ⟨hr8, _⟩ | rfl | rfl <;> omega
    have hne (k : Fin 64) (hk : 18 ≤ k.val) : r ≠ k := by
      intro h
      have hh := h ▸ hsmall
      omega
    have hne4 : r ≠ 4 := by
      rcases hr with ⟨_, hn⟩ | rfl | rfl <;> first | exact hn | decide
    have hn9 : r ≠ 9 := by
      intro he
      subst r
      exact (by decide : ¬ (((9 : Fin 64).val < 8 ∧ (9 : Fin 64) ≠ 4) ∨
        (9 : Fin 64) = 11 ∨ (9 : Fin 64) = 12)) hr
    have hn13 : r ≠ 13 := by
      intro he
      subst r
      exact (by decide : ¬ (((13 : Fin 64).val < 8 ∧ (13 : Fin 64) ≠ 4) ∨
        (13 : Fin 64) = 11 ∨ (13 : Fin 64) = 12)) hr
    exact (hyKeep r (by omega) hne4 (hne 18 (by decide))).trans
      (haReg r (Or.inl ⟨hsmall, hn9, hn13⟩))
  · intro addr hl hr
    have hwf : a.regs 0 + a.regs 1 ≤ a.regs 15 ∨
        a.regs 17 + (a.regs 19 + 1) ≤ a.regs 0 := haReady'.workspaceFrame
    exact (hdFrame' addr (by rw [ha0, ha1] at hwf; omega)).trans (haFrame addr hl hr)
  · refine terminalArithmeticReady_frame haReady (fun r hr => ?_) (fun addr haddr => hdFrame' addr haddr)
    obtain ⟨hr20, hn4, hn18⟩ := auxReg_childScaleKept r hr
    exact hyKeep (terminalAuxBank r) hr20 hn4 hn18

/-- Follow the decoded trace using the canonical child interpolation. The remaining
local arithmetic assumption is the routine that forms the product of the stage's
lowering weights. -/
theorem terminalFunctionalCode_exec_canonical {W jStar : ℕ}
    {stageWeight : Code Basis.standard 64} {stageCost : ℕ → ℕ}
    (hstageWeight : StageWeightStepCorrect W stageWeight stageCost)
    (depth : ℕ) {stages : TruncationStages jStar depth}
    (hstages : TruncationStages.Valid depth stages)
    (hnodes : TruncationStages.UsesNodes canonicalNodeChoice depth stages)
    (trace : TruncationTrace jStar depth stages)
    (ν : Fin (2 ^ depth)) (ζ : StageField (jStar + depth)) (x : Data 64)
    (hx1 : x.regs 1 = nodeWorkspaceWords jStar depth) (hx2 : x.regs 2 = depth)
    (hx3 : x.regs 3 = ν.val) (hx4 : x.regs 4 = stageWord (jStar + depth) ζ)
    (haddr : Fits W (x.regs 0 + nodeWorkspaceWords jStar depth)) (hcount : Fits W (2 ^ depth))
    (hwords : HasWorkspaceWords x.mem (x.regs 0) (decodedPathOfTrace depth trace).workspaceWords)
    (hxReady : TerminalArithmeticReady W (jStar + depth) (x.regs 0) (x.regs 1)
      (x.comap terminalAuxBank)) :
    ∃ y ζTerminal, ExecWithin W (terminalFunctionalCode (terminalChildStepCode stageWeight)) x y
      (terminalFunctionalBudget (terminalChildStepBudget stageCost) jStar depth) ∧
      y.regs 4 = stageWord jStar ζTerminal ∧
      (stageProjection jStar).comp (LinearMap.mulLeft F2 ζTerminal) =
        (TruncationTrace.terminalFactors depth trace ν).1
          ((stageProjection (jStar + depth)).comp (LinearMap.mulLeft F2 ζ)) ∧
      TerminalArithmeticReady W jStar (y.regs 0) (y.regs 1) (y.comap terminalAuxBank) :=
  terminalFunctionalCode_exec (terminalChildStepCode_correct hstageWeight)
    (terminalArithmeticReady_mono W) depth hstages trace (decodedPathOfTrace depth trace)
    (canonicalFunctionalWorkspace depth hstages hnodes trace)
    ν ζ x hx1 hx2 hx3 hx4 haddr hcount hwords hxReady


/-- Scan the ambient positions of the current answer set. The word in the first
component records which of those positions are outside the subset, and the second
component counts the positions consumed. -/
def compactComplement (current subset : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    let prior := compactComplement current subset n
    if wordBit current n = 0 then prior
    else (prior.1 ||| ((1 - wordBit subset n) <<< prior.2), prior.2 + 1)

private theorem compactComplement_rank (current subset n : ℕ) :
    (compactComplement current subset n).2 = (depositMask current 0 n).2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [compactComplement, depositMask]
    split <;> simp_all

private theorem compactComplement_rank_le (current subset n : ℕ) :
    (compactComplement current subset n).2 ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [compactComplement]
    split <;> omega

private theorem compactComplement_rank_mono (current subset : ℕ) :
    Monotone (fun n => (compactComplement current subset n).2) := by
  apply monotone_nat_of_le_succ
  intro n
  dsimp only [compactComplement]
  split <;> omega

private theorem compactComplement_word_lt (current subset n : ℕ) :
    (compactComplement current subset n).1 < 2 ^ (compactComplement current subset n).2 := by
  induction n with
  | zero => simp [compactComplement]
  | succ n ih =>
    dsimp only [compactComplement]
    split
    · exact ih
    · apply Nat.or_lt_two_pow (ih.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
      rw [Nat.shiftLeft_eq, pow_succ']
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)

private theorem compactComplement_testBit {current subset p n : ℕ}
    (hp : p < n) (hset : wordBit current p = 1) :
    (compactComplement current subset n).1.testBit (compactComplement current subset p).2 =
      !(subset.testBit p) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : p = n
    · subst p
      have hz := Nat.testBit_lt_two_pow (compactComplement_word_lt current subset n)
      have hd : (1 - wordBit subset n).testBit 0 = !(subset.testBit n) := by
        rw [test_bit_eq_decide_word_bit subset n]
        have hb := word_bit_lt subset n
        interval_cases wordBit subset n <;> decide
      simp only [compactComplement, hset, one_ne_zero, ite_false, Nat.testBit_or, hz,
        Nat.testBit_shiftLeft, le_refl, decide_true, Bool.true_and, Nat.sub_self, Bool.false_or, hd]
    · have hp' : p < n := by omega
      by_cases hzero : wordBit current n = 0
      · simpa only [compactComplement, hzero, ite_true] using ih hp'
      · have hrank : (compactComplement current subset p).2 < (compactComplement current subset n).2 := by
          have hm := compactComplement_rank_mono current subset (Nat.succ_le_of_lt hp')
          change (compactComplement current subset (p + 1)).2 ≤
            (compactComplement current subset n).2 at hm
          rw [show (compactComplement current subset (p + 1)).2 =
            (compactComplement current subset p).2 + 1 by simp [compactComplement, hset]] at hm
          omega
        simp only [compactComplement, hzero, ite_false, Nat.testBit_or, Nat.testBit_shiftLeft,
          Nat.not_le_of_gt hrank, decide_false, Bool.false_and, Bool.or_false, ih hp']

private theorem finsetPositionMask_bit_mem {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    (finsetPositionMask s).testBit i.val = decide (i ∈ s) := by
  rw [test_bit_eq_decide_word_bit]
  exact decide_eq_decide.mpr (finsetPositionMask_bit s i)

/-- The compact complement is the coordinate word of the lowering coefficient
before exponentiation. -/
theorem compactComplement_eq_loweringWord {n : ℕ}
    (current subset : Finset (Fin n)) :
    let e := current.orderIsoOfFin rfl
    let coeffs : Bits current.card := fun i => if (e i).val ∈ subset then 0 else 1
    (compactComplement (finsetPositionMask current) (finsetPositionMask subset) n).1 =
      wordOfBits coeffs := by
  classical
  let m := finsetPositionMask current
  let s := finsetPositionMask subset
  let e := current.orderIsoOfFin rfl
  let coeffs : Bits current.card := fun i => if (e i).val ∈ subset then 0 else 1
  have hword : ∀ i : Fin n, wordBit m i.val = 1 ↔ i ∈ current := finsetPositionMask_bit current
  have hcount : (compactComplement m s n).2 = current.card := by
    rw [compactComplement_rank]
    exact depositMask_count_finset current hword
  have hv : (compactComplement m s n).1 < 2 ^ current.card := by
    rw [← hcount]
    exact compactComplement_word_lt m s n
  change (compactComplement m s n).1 = wordOfBits coeffs
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < current.card
  · let t : Fin current.card := ⟨i, hi⟩
    let p := e t
    have hRank : (compactComplement m s p.val.val).2 = i := by
      rw [compactComplement_rank, depositMask_rank_finset current hword]
      exact congrArg Fin.val (e.symm_apply_apply t)
    rw [← hRank, compactComplement_testBit p.val.isLt ((hword p.val).mpr p.property),
      hRank, finsetPositionMask_bit_mem, test_bit_eq_decide_word_bit, word_bit_word_of_bits, dite_eq_left hi]
    change (!decide (p.val ∈ subset)) = decide ((coeffs t).val = 1)
    by_cases hp : (e t).val ∈ subset <;> simp [coeffs, p, hp, ZMod.val_one]
  · have hh := Nat.pow_le_pow_right two_pos (Nat.le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (hv.trans_le hh), Nat.testBit_lt_two_pow ((word_of_bits_lt _).trans_le hh)]

private def compactComplementBody : Code Basis.standard 10 :=
  .seq (.op (Op.bin .shiftRight 8 1 5)) <|
  .seq (.op (Op.bin .and 8 8 6)) <|
  .seq (.branch (.eq 8 7) (.op (.copy 3 3))
    (.seq (.op (Op.bin .shiftRight 9 2 5)) <|
    .seq (.op (Op.bin .and 9 9 6)) <|
    .seq (.op (Op.bin .sub 9 6 9)) <|
    .seq (.op (Op.bin .shiftLeft 9 9 4)) <|
    .seq (.op (Op.bin .or 3 3 9)) (.op (Op.bin .add 4 4 6)))) <|
  .op (Op.bin .add 5 5 6)

/-- Compress the complement of a subset relative to its current answer set.
Register 0 holds the ambient width, 1 and 2 hold the current and subset masks,
and registers 3 and 4 receive the coefficient word and its logical length. -/
def compactComplementCode : Code Basis.standard 10 :=
  .seq (.op (.const 3 0)) <|
  .seq (.op (.const 4 0)) <|
  .seq (.op (.const 5 0)) <|
  .seq (.op (.const 6 1)) <|
  .seq (.op (.const 7 0)) <|
  .loop (.lt 5 0) compactComplementBody

private theorem compactComplementBody_exec {W : ℕ} (x : Data 10)
    (hW : 0 < W) (hn : x.regs 5 < W) (hi : Fits W (x.regs 5 + 1))
    (hcurrent : Fits W (x.regs 1)) (hsubset : Fits W (x.regs 2))
    (hword : x.regs 3 = (compactComplement (x.regs 1) (x.regs 2) (x.regs 5)).1)
    (hcount : x.regs 4 = (compactComplement (x.regs 1) (x.regs 2) (x.regs 5)).2)
    (hone : x.regs 6 = 1) (hzero : x.regs 7 = 0) :
    ∃ y, ExecWithin W compactComplementBody x y 11 ∧
      y.regs 3 = (compactComplement (x.regs 1) (x.regs 2) (x.regs 5 + 1)).1 ∧
      y.regs 4 = (compactComplement (x.regs 1) (x.regs 2) (x.regs 5 + 1)).2 ∧
      y.regs 5 = x.regs 5 + 1 ∧ y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧
      y.regs 6 = 1 ∧ y.regs 7 = 0 ∧ y.mem = x.mem := by
  have hc := hcurrent.of_le (Nat.shiftRight_le (x.regs 1) (x.regs 5))
  have hs := hsubset.of_le (Nat.shiftRight_le (x.regs 2) (x.regs 5))
  have hOne : Fits W 1 := Nat.one_lt_two_pow hW.ne'
  have hbit (x i : ℕ) : Fits W (wordBit x i) := hOne.of_le (Nat.le_of_lt_succ (word_bit_lt _ _))
  have hcurrentBit := hbit (x.regs 1) (x.regs 5)
  have hsubsetBit := hbit (x.regs 2) (x.regs 5)
  have hcompl : Fits W (1 - wordBit (x.regs 2) (x.regs 5)) := hOne.of_le (Nat.sub_le ..)
  have hcount_le : x.regs 4 ≤ x.regs 5 := hcount ▸ compactComplement_rank_le .. 
  have hcFit : Fits W (x.regs 4 + 1) := hi.of_le (by omega)
  have hd : Fits W ((1 - wordBit (x.regs 2) (x.regs 5)) <<< x.regs 4) := by
    rw [Fits, Nat.shiftLeft_eq]
    calc
      _ < 2 * 2 ^ x.regs 4 := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
      _ ≤ 2 ^ W := by rw [← pow_succ']; exact Nat.pow_le_pow_right two_pos (by omega)
  have hwordFit : Fits W (x.regs 3) := by
    rw [hword]
    refine (compactComplement_word_lt _ _ _).trans_le (Nat.pow_le_pow_right two_pos ?_)
    rw [← hcount]
    omega
  have hor := Nat.or_lt_two_pow hwordFit hd
  unfold wordBit at hcurrentBit hsubsetBit hcompl hd hor
  unfold compactComplementBody
  by_cases hkeep : wordBit (x.regs 1) (x.regs 5) = 0
  · have hz : (x.regs 1 >>> x.regs 5) &&& 1 = 0 := hkeep
    wram_exec [hc, hcurrentBit, hi, hone, hzero, hz]
    wram_simp [compactComplement, hkeep, hword, hcount, hone, hzero]
  · have hz : (x.regs 1 >>> x.regs 5) &&& 1 ≠ 0 := hkeep
    wram_exec [hc, hs, hcurrentBit, hsubsetBit, hcompl, hd, hor, hi, hcFit, hone, hzero, hz]
    wram_simp [compactComplement, hkeep, hword, hcount, hone, hzero, wordBit, hz]

/-- Compress in time linear in the logical ambient width. Only scratch registers
and the two outputs are written. -/
theorem compactComplementCode_exec {W : ℕ} (hW : 0 < W) (x : Data 10)
    (hwidth : x.regs 0 ≤ W) (hfit : Fits W (x.regs 0))
    (hcurrent : Fits W (x.regs 1)) (hsubset : Fits W (x.regs 2)) :
    ∃ y, ExecWithin W compactComplementCode x y (13 * x.regs 0 + 7) ∧
      y.regs 3 = (compactComplement (x.regs 1) (x.regs 2) (x.regs 0)).1 ∧
      y.regs 4 = (compactComplement (x.regs 1) (x.regs 2) (x.regs 0)).2 ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧ y.mem = x.mem := by
  let P (i : ℕ) (a : Data 10) :=
    a.regs 3 = (compactComplement (x.regs 1) (x.regs 2) i).1 ∧
    a.regs 4 = (compactComplement (x.regs 1) (x.regs 2) i).2 ∧
    a.regs 0 = x.regs 0 ∧ a.regs 1 = x.regs 1 ∧ a.regs 2 = x.regs 2 ∧
    a.regs 6 = 1 ∧ a.regs 7 = 0 ∧ a.mem = x.mem
  have hbody (a : Data 10) (ha : P (a.regs 5) a) (hi : a.regs 5 < x.regs 0) :
      ∃ b, ExecWithin W compactComplementBody a b 11 ∧ P (a.regs 5 + 1) b ∧
        b.regs 5 = a.regs 5 + 1 := by
    obtain ⟨ha3, ha4, ha0, ha1, ha2, ha6, ha7, hamem⟩ := ha
    obtain ⟨b, hb, hb3, hb4, hb5, hb0, hb1, hb2, hb6, hb7, hbmem⟩ :=
      compactComplementBody_exec a hW (by omega) (hfit.of_le (by omega))
        (by rwa [ha1]) (by rwa [ha2]) (by rwa [ha1, ha2]) (by rwa [ha1, ha2]) ha6 ha7
    refine ⟨b, hb, ⟨?_, ?_, hb0.trans ha0, hb1.trans ha1, hb2.trans ha2, hb6, hb7,
      hbmem.trans hamem⟩, hb5⟩
    · rwa [ha1, ha2] at hb3
    · rwa [ha1, ha2] at hb4
  let a := ((((x.set 3 0).set 4 0).set 5 0).set 6 1).set 7 0
  have ha5 : a.regs 5 = 0 := by simp [a, Data.set_regs]
  have haP : P (a.regs 5) a := by simp [a, P, Data.set_regs, compactComplement]
  obtain ⟨y, hy, hpost, _⟩ := ExecWithin.loop_count (index := 5) (limit := 0) P
    (fun s hs => hs.2.2.1) hbody (by rw [ha5]; exact Nat.zero_le _) haP
  have hz : Fits W 0 := Nat.two_pow_pos _
  have ho : Fits W 1 := Nat.one_lt_two_pow hW.ne'
  unfold compactComplementCode
  exact ⟨y, ((ExecWithin.const hz).seq ((ExecWithin.const hz).seq ((ExecWithin.const hz).seq
    ((ExecWithin.const ho).seq ((ExecWithin.const hz).seq hy))))).mono (by rw [ha5]; omega),
    hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1, hpost.2.2.2.2.1, hpost.2.2.2.2.2.2.2⟩


/-- The number of other interpolation nodes in a canonical lowering step. -/
def loweringOtherCount (j ℓ : ℕ) : ℕ := (2 ^ j + 1) * (ℓ - 1)

private theorem loweringOtherCount_succ (j ℓ : ℕ) :
    loweringOtherCount j ℓ + 1 = loweringNodeCount j ℓ := by
  simp only [loweringOtherCount, loweringNodeCount, Nat.add_comm]

private theorem loweringOtherCount_fits_field (j ℓ : ℕ) (hℓ : ℓ ≤ 2 * j - 1) :
    loweringOtherCount j ℓ + 1 ≤ 2 ^ stageFieldDegree j := by
  rw [loweringOtherCount_succ]
  exact (loweringNodeCount_le _ _ hℓ).trans
    (Nat.pow_le_pow_right two_pos (by unfold stageFieldDegree; omega))

private theorem compactComplement_value {n : ℕ} (current subset : Finset (Fin n))
    (hpos : 0 < current.card) :
    polynomialWordValue (loweringGenerator current)
      (compactComplement (finsetPositionMask current) (finsetPositionMask subset) n).1 =
      ∑ p : current, if p.val ∈ subset then 0 else loweringBasis current hpos p := by
  classical
  let e := current.orderIsoOfFin rfl
  let v : Bits current.card := fun i => if (e i).val ∈ subset then 0 else 1
  have hv : (compactComplement (finsetPositionMask current) (finsetPositionMask subset) n).1 =
      wordOfBits v := compactComplement_eq_loweringWord current subset
  rw [hv]
  change polynomialWordValue (galoisPowerBasis current.card).1.gen (wordOfBits v) = _
  rw [polynomial_word_value_eq_galois_basis current.card hpos (word_of_bits_lt _),
    bits_of_word_word_of_bits, Module.Basis.equivFun_symm_apply]
  apply Fintype.sum_equiv e.toEquiv
  intro i
  change v i • galoisBasis current.card hpos i = if (e i).val ∈ subset then 0
    else loweringBasis current hpos (e i)
  simp only [loweringBasis, Module.Basis.reindex_apply]
  simp only [v, e]
  split <;> simp

private theorem loweringProjection_eq_coord {n : ℕ} (current : Finset (Fin n)) (hpos : 0 < current.card) :
    loweringProjection current hpos = (galoisBasis current.card hpos).coord ⟨0, hpos⟩ := by
  ext v
  simp only [loweringProjection, loweringBasis, Module.Basis.coord_apply, Module.Basis.repr_reindex_apply]
  let e := current.orderIsoOfFin rfl
  change (galoisBasis current.card hpos).repr v (e.symm (e ⟨0, hpos⟩)) = _
  rw [e.symm_apply_apply]

private theorem evalWordFrom_galois {j m v : ℕ} (hm : 0 < m) (hv : v < 2 ^ m) (point : StageField j) :
    evalWordFrom v point 0 m = evaluatePowerBasis (galoisBasis m hm) point
      (polynomialWordValue (galoisPowerBasis m).1.gen v) := by
  rw [evalWordFrom_eq_sum, ← Fin.sum_univ_eq_sum_range,
    polynomial_word_value_eq_galois_basis m hm hv]
  unfold evaluatePowerBasis
  apply Finset.sum_congr rfl
  intro i _
  have he : ((galoisBasis m hm).repr ((galoisBasis m hm).equivFun.symm (bitsOfWord m v))) i =
      bitsOfWord m v i :=
    congrFun (LinearEquiv.apply_symm_apply (galoisBasis m hm).equivFun (bitsOfWord m v)) i
  rw [Module.Basis.coord_apply, he, Nat.zero_add]
  rfl

/-- One scheduled factor of the frozen stage multiplier. A keep row has factor one. -/
noncomputable def stageLoweringFactor {j : ℕ} (stage : TruncationStage j)
    (β : Fin stage.expansion.count) (k : Fin j) : StageField (j + 1) :=
  let trace := (stage.expansionTrace.label β).val
  match trace.choice k with
  | none => 1
  | some (s, x) => (stage.expansionTrace.lowerings k).weight (trace.current k.castSucc) s x

private theorem stageWeightFormula_eq_prod {j : ℕ} (stage : TruncationStage j)
    (hvalid : stage.expansionTrace.Valid) (β : Fin stage.expansion.count) :
    stageWeightFormula stage β = ∏ k : Fin j, stageLoweringFactor stage β k := by
  rw [stageWeightFormula_eq stage hvalid β, (hvalid.2 β).2.2.2.1]
  refine Finset.prod_congr rfl fun k _ => ?_
  unfold stageLoweringFactor
  dsimp only
  cases h : (stage.expansionTrace.label β).val.choice k with
  | none => simp only
  | some sx =>
    obtain ⟨s, x⟩ := sx
    simp only

private theorem stageLoweringFactor_keep {j : ℕ} (stage : TruncationStage j)
    (β : Fin stage.expansion.count) (k : Fin j)
    (hkeep : (decodedLoweringOfTrace (stage.expansionTrace.label β).val k).keep = true) :
    stageLoweringFactor stage β k = 1 := by
  cases h : (stage.expansionTrace.label β).val.choice k with
  | none => simp [stageLoweringFactor, h]
  | some choice =>
    obtain ⟨s, p⟩ := choice
    simp [decodedLoweringOfTrace, h] at hkeep

private theorem loweringFactor_active_data {j : ℕ} (stage : TruncationStage j)
    (β : Fin stage.expansion.count) (k : Fin j)
    (hactive : (decodedLoweringOfTrace (stage.expansionTrace.label β).val k).keep = false) :
    ∃ (s : Finset (Fin (lagrangeWidth (j + 1)))) (x : (stage.expansionTrace.lowerings k).nodes),
      (stage.expansionTrace.label β).val.choice k = some (s, x) := by
  cases h : (stage.expansionTrace.label β).val.choice k with
  | none => simp [decodedLoweringOfTrace, h] at hactive
  | some choice =>
    obtain ⟨s, x⟩ := choice
    exact ⟨s, x, rfl⟩


private theorem loweringRowWords {mem : ℕ → ℕ} {base : ℕ} (rows : List DecodedLowering)
    (k : ℕ) (hk : k < rows.length)
    (h : HasWorkspaceWords mem base (rows.flatMap DecodedLowering.words)) :
    HasWorkspaceWords mem (base + 5 * k) rows[k].words := by
  induction rows generalizing base k with
  | nil => simp at hk
  | cons row rows ih =>
    rw [List.flatMap_cons] at h
    cases k with
    | zero => simpa using h.append_left
    | succ k =>
      have htail : k < rows.length := by simp only [List.length_cons] at hk; omega
      have he := ih k htail h.append_right
      simpa only [DecodedLowering.length_words, Nat.add_assoc, Nat.mul_succ, Nat.add_comm 5,
        List.getElem_cons_succ] using he

private theorem nodeLoweringRowWords {mem : ℕ → ℕ} {base : ℕ} (row : DecodedNode)
    (k : ℕ) (hk : k < row.lowerings.length) (h : HasWorkspaceWords mem base row.words) :
    HasWorkspaceWords mem (base + 9 + 5 * k) row.lowerings[k].words :=
  loweringRowWords row.lowerings k hk h.append_right

private theorem nodeLoweringWords_of_trace {j : ℕ} (stage : TruncationStage j)
    (ρ : Fin stage.childLabels.count) (k : Fin j)
    {mem : ℕ → ℕ} {base : ℕ}
    (h : HasWorkspaceWords mem base (decodedNodeOfTrace stage ρ).words) :
    HasWorkspaceWords mem (base + 9 + 5 * k.val)
      (decodedLoweringOfTrace (stage.expansionTrace.label (stage.childTrace.label ρ).1).val k).words := by
  have hk : k.val < (decodedNodeOfTrace stage ρ).lowerings.length := by
    rw [decodedNodeOfTrace_lowering_count]
    exact k.isLt
  have hrow := nodeLoweringRowWords (decodedNodeOfTrace stage ρ) k.val hk h
  rcases hl : stage.childTrace.label ρ with ⟨β, i, l, r⟩
  simpa only [decodedNodeOfTrace, hl, Prod.fst, List.getElem_ofFn] using hrow

/-- An active row multiplies the accumulator by one lowering factor. Registers 8 and 9
hold the preceding stage and row index. Register 13 points to the five-word row.
Register 18 holds the accumulator. -/
def ActiveLoweringCorrect (W : ℕ) (step : Code Basis.standard 64) (cost : ℕ → ℕ) : Prop :=
  ∀ {j} (stage : TruncationStage j) (β : Fin stage.expansion.count) (k : Fin j)
    (acc : StageField (j + 1)) (x : Data 64),
    stage.expansionTrace.Valid → stage.expansionTrace.UsesNodes canonicalNodeChoice →
    let row := decodedLoweringOfTrace (stage.expansionTrace.label β).val k
    row.keep = false → x.regs 8 = j → x.regs 9 = k.val →
    x.regs 13 = x.regs 0 + 9 + 5 * k.val →
    x.regs 18 = stageWord (j + 1) acc → Fits W (x.regs 0 + x.regs 1) →
    9 + 5 * j ≤ x.regs 1 → HasWorkspaceWords x.mem (x.regs 13) row.words →
    TerminalArithmeticReady W (j + 1) (x.regs 0) (x.regs 1) (x.comap terminalAuxBank) →
    ∃ y, ExecWithin W step x y (cost j) ∧
      y.regs 18 = stageWord (j + 1) (acc * stageLoweringFactor stage β k) ∧
      (∀ r : Fin 64, r.val < 18 ∨ r = 19 → y.regs r = x.regs r) ∧
      (∀ addr, x.regs 0 ≤ addr → addr < x.regs 0 + x.regs 1 → y.mem addr = x.mem addr) ∧
      TerminalArithmeticReady W (j + 1) (x.regs 0) (x.regs 1) (y.comap terminalAuxBank)

def ActiveLoweringCorrectBounded (W L : ℕ) (step : Code Basis.standard 64) (cost : ℕ → ℕ) : Prop :=
  ∀ {j} (stage : TruncationStage j) (β : Fin stage.expansion.count) (k : Fin j)
    (acc : StageField (j + 1)) (x : Data 64),
    stage.expansionTrace.Valid → stage.expansionTrace.UsesNodes canonicalNodeChoice →
    let row := decodedLoweringOfTrace (stage.expansionTrace.label β).val k
    row.keep = false → x.regs 8 = j → x.regs 9 = k.val →
    x.regs 13 = x.regs 0 + 9 + 5 * k.val →
    x.regs 18 = stageWord (j + 1) acc → Fits W (x.regs 0 + x.regs 1) → x.regs 0 + x.regs 1 ≤ L →
    9 + 5 * j ≤ x.regs 1 → HasWorkspaceWords x.mem (x.regs 13) row.words →
    terminalBoundedReady W L (j + 1) (x.regs 0) (x.regs 1) (x.comap terminalAuxBank) →
    ∃ y, ExecBounded W L step x y (cost j) ∧
      y.regs 18 = stageWord (j + 1) (acc * stageLoweringFactor stage β k) ∧
      (∀ r : Fin 64, r.val < 18 ∨ r = 19 → y.regs r = x.regs r) ∧
      TerminalScratchFrame x y ∧
      TerminalArithmeticReady W (j + 1) (x.regs 0) (x.regs 1) (y.comap terminalAuxBank)

private def stageLoweringInit : Code Basis.standard 64 :=
  .seq (.op (.const 18 1)) <|
  .seq (.op (.const 9 0)) <|
  .seq (.op (.const 20 9)) (.op (Op.bin .add 13 0 20))

private def stageLoweringGuard : Code Basis.standard 64 :=
  .seq (.op (.load 20 13)) (.op (.const 21 1))

private def stageLoweringAdvance : Code Basis.standard 64 :=
  .seq (.op (.const 20 5)) <|
  .seq (.op (Op.bin .add 13 13 20)) <|
  .seq (.op (.const 20 1)) (.op (Op.bin .add 9 9 20))

private def stageLoweringBody (active : Code Basis.standard 64) : Code Basis.standard 64 :=
  .seq stageLoweringGuard <|
  .seq (.branch (.eq 20 21) (.op (.copy 18 18)) active) stageLoweringAdvance

/-- Multiply the lowering factors in schedule order, skipping the arithmetic call for
keep rows. Register 18 returns the product. Registers 9 and 13 are the row index and
the cursor over the decoded lowering words. -/
def stageLoweringProductCode (active : Code Basis.standard 64) : Code Basis.standard 64 :=
  .seq stageLoweringInit (.loop (.lt 9 8) (stageLoweringBody active))

def stageLoweringProductBudget (activeCost : ℕ → ℕ) (j : ℕ) : ℕ :=
  j * (activeCost j + 10) + 6

private def stageWeightKept (r : Fin 64) : Prop :=
  (r.val < 18 ∧ r ≠ 9 ∧ r ≠ 13) ∨ r = 19

private instance (r : Fin 64) : Decidable (stageWeightKept r) := by
  unfold stageWeightKept
  infer_instance

private theorem stageWeightKept_active (r : Fin 64) (hr : stageWeightKept r) :
    r.val < 18 ∨ r = 19 := by
  rcases hr with ⟨h, _, _⟩ | rfl
  · exact Or.inl h
  · exact Or.inr rfl

private theorem stageWeightKept_of_terminalInputRegister {r : Fin 64}
    (hr : TerminalInputRegister r) : stageWeightKept r := by
  rcases hr with ⟨hl, hu⟩ | rfl
  · refine Or.inl ⟨hu, ?_, ?_⟩
    · intro h
      subst r
      contradiction
    · intro h
      subst r
      contradiction
  · exact Or.inr rfl

private theorem stageWeightKept_aux :
    ∀ r : Fin 50, (r.val < 4 ∨ r = 5) → stageWeightKept (terminalAuxBank r) := by decide

private theorem stageWeightKept_frame {W top base span : ℕ} {x y : Data 64}
    (h : TerminalArithmeticReady W top base span (x.comap terminalAuxBank))
    (hregs : ∀ r : Fin 64, stageWeightKept r → y.regs r = x.regs r) (hmem : y.mem = x.mem) :
    TerminalArithmeticReady W top base span (y.comap terminalAuxBank) :=
  terminalArithmeticReady_frame h (fun r hr => hregs (terminalAuxBank r) (stageWeightKept_aux r hr))
    (fun addr _ => congrFun hmem addr)

private theorem stageLoweringAdvance_exec {W : ℕ} (x : Data 64)
    (h5 : Fits W 5) (hcursor : Fits W (x.regs 13 + 5)) (hindex : Fits W (x.regs 9 + 1)) :
    let y := ((((x.set 20 5).set 13 (x.regs 13 + 5)).set 20 1).set 9 (x.regs 9 + 1))
    ExecWithin W stageLoweringAdvance x y 4 ∧
      (∀ r, stageWeightKept r → y.regs r = x.regs r) ∧ y.regs 18 = x.regs 18 := by
  intro y
  have hone : Fits W 1 := h5.of_le (by decide)
  refine ⟨?_, ?_, ?_⟩
  · unfold stageLoweringAdvance
    wram_exec [y, hone, h5, hcursor, hindex]
  · intro r hr
    have hn9 : r ≠ 9 := fun h => (by decide : ¬ stageWeightKept 9) (h ▸ hr)
    have hn13 : r ≠ 13 := fun h => (by decide : ¬ stageWeightKept 13) (h ▸ hr)
    have hn20 : r ≠ 20 := fun h => (by decide : ¬ stageWeightKept 20) (h ▸ hr)
    simp only [y, Data.set_regs_of_ne hn9, Data.set_regs_of_ne hn13, Data.set_regs_of_ne hn20]
  · simp [y, Data.set_regs]


private theorem filterFin_succ {j i : ℕ} (hi : i < j) :
    (Finset.univ.filter (fun k : Fin j => k.val < i + 1)) =
      insert ⟨i, hi⟩ (Finset.univ.filter (fun k : Fin j => k.val < i)) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro hk
    by_cases he : k.val = i
    · exact Or.inl (Fin.ext he)
    · exact Or.inr (by omega)
  · rintro (rfl | h)
    · exact Nat.lt_succ_self _
    · omega

/-- The schedule returns the stage multiplier whenever each active lowering row is
computed from its five decoded words. -/
theorem stageLoweringProductCode_correct_frame_bounded {W L : ℕ} {active : Code Basis.standard 64}
    {cost : ℕ → ℕ} (hactive : ActiveLoweringCorrectBounded W L active cost) :
    StageWeightStepCorrectBounded W L (stageLoweringProductCode active) (stageLoweringProductBudget cost) := by
  classical
  intro j stage ρ row x hNode hx8 haddr hbound hspan hwords hready
  obtain ⟨hxReady, hxFrontier⟩ := hready
  obtain ⟨rfl, hValid, hChild, hNodes, _⟩ := hNode
  let β := stage.childLabels.parent ρ
  let trace := (stage.expansionTrace.label β).val
  let acc (i : ℕ) := ∏ k ∈ (Finset.univ.filter (fun k : Fin j => k.val < i)),
    stageLoweringFactor stage β k
  have hacc (i : ℕ) (hi : i < j) :
      acc (i + 1) = acc i * stageLoweringFactor stage β ⟨i, hi⟩ := by
    unfold acc
    rw [filterFin_succ hi, Finset.prod_insert (by simp), mul_comm]
  have hspan' : 9 + 5 * j ≤ x.regs 1 := by
    simpa only [DecodedNode.length_words, decodedNodeOfTrace_lowering_count] using hspan
  have hzero : Fits W 0 := Nat.two_pow_pos _
  have hone : Fits W 1 := haddr.of_le (by omega)
  have hfive : Fits W 5 := haddr.of_le (by omega)
  have hnine : Fits W 9 := haddr.of_le (by omega)
  let P (i : ℕ) (a : Data 64) :=
    (∀ r, stageWeightKept r → a.regs r = x.regs r) ∧
    TerminalScratchFrame x a ∧
    TerminalArithmeticReady W (j + 1) (x.regs 0) (x.regs 1) (a.comap terminalAuxBank) ∧
    a.regs 13 = x.regs 0 + 9 + 5 * i ∧ a.regs 18 = stageWord (j + 1) (acc i)
  have hbody (a : Data 64) (ha : P (a.regs 9) a) (hi : a.regs 9 < j) :
      ∃ b, ExecBounded W L (stageLoweringBody active) a b (cost j + 8) ∧
        P (a.regs 9 + 1) b ∧ b.regs 9 = a.regs 9 + 1 := by
    obtain ⟨haRegs, haMem, haReady, haCursor, haAcc⟩ := ha
    let k : Fin j := ⟨a.regs 9, hi⟩
    let row := decodedLoweringOfTrace trace k
    have ha0 : a.regs 0 = x.regs 0 := haRegs 0 (by decide)
    have ha1 : a.regs 1 = x.regs 1 := haRegs 1 (by decide)
    have ha8 : a.regs 8 = j := (haRegs 8 (by decide)).trans hx8
    have hxRow : HasWorkspaceWords x.mem (x.regs 0 + 9 + 5 * k.val) row.words := by
      dsimp only [row, trace]
      rw [show β = (stage.childTrace.label ρ).1 from hChild.2 ρ]
      exact nodeLoweringWords_of_trace stage ρ k hwords
    have haRow : HasWorkspaceWords a.mem (a.regs 13) row.words := by
      intro z hz
      have hz' : z < 5 := by simpa only [DecodedLowering.length_words] using hz
      rw [haCursor, haMem.workspace hxReady _ (by omega) (by omega)]
      exact hxRow z hz
    have haKeep : a.mem (a.regs 13) = row.keep.toNat := by
      simpa [DecodedLowering.words] using haRow 0 (by rw [DecodedLowering.length_words]; decide)
    let q := (a.set 20 row.keep.toNat).set 21 1
    have hq : ExecBounded W L stageLoweringGuard a q 2 := by
      unfold stageLoweringGuard
      have haLoad : a.regs 13 < L := by omega
      have hload := ExecBounded.load (B := Basis.standard) (w := W) (L := L) (d := 20)
        (x := a) (a := 13) haLoad
      rw [haKeep] at hload
      exact hload.seq (ExecBounded.const hone)
    have hqRegs (r : Fin 64) (hr : r.val < 20) : q.regs r = a.regs r := by
      have hn (s : Fin 64) (hs : 20 ≤ s.val) : r ≠ s := by
        intro h
        have hh := h ▸ hr
        omega
      simp only [q, Data.set_regs_of_ne (hn 20 (by decide)), Data.set_regs_of_ne (hn 21 (by decide))]
    have hqFrame : TerminalScratchFrame a q :=
      TerminalScratchFrame.of_memory_eq (fun r hr => hqRegs r (by
        rcases hr with ⟨_, hlt⟩ | rfl
        · omega
        · decide)) rfl
    have hqReady : TerminalArithmeticReady W (j + 1) (x.regs 0) (x.regs 1) (q.comap terminalAuxBank) :=
      stageWeightKept_frame haReady
        (fun r hr => hqRegs r (by rcases stageWeightKept_active r hr with he | rfl <;> omega)) rfl
    have hqKeep : q.regs 20 = row.keep.toNat := by simp [q, Data.set_regs]
    have hqOne : q.regs 21 = 1 := Data.set_regs_self _ _ _
    have hNext : ∃ d, ExecBounded W L (.branch (.eq 20 21) (.op (.copy 18 18)) active) q d (cost j + 2) ∧
        d.regs 18 = stageWord (j + 1) (acc (a.regs 9 + 1)) ∧
        (∀ r : Fin 64, r.val < 18 ∨ r = 19 → d.regs r = a.regs r) ∧
        TerminalScratchFrame x d ∧
        TerminalArithmeticReady W (j + 1) (x.regs 0) (x.regs 1) (d.comap terminalAuxBank) := by
      cases hkeep : row.keep
      · have hc : ¬ (Cond.eq 20 21).Holds q := by simp [Cond.holds_eq, hqKeep, hqOne, hkeep]
        have hq0 : q.regs 0 = x.regs 0 := (hqRegs 0 (by decide)).trans ha0
        have hq1 : q.regs 1 = x.regs 1 := (hqRegs 1 (by decide)).trans ha1
        have hq13 : q.regs 13 = a.regs 13 := hqRegs 13 (by decide)
        obtain ⟨d, hd, hd18, hdRegs, hdMem, hdReady⟩ :=
          hactive stage β k (acc (a.regs 9)) q hValid hNodes hkeep
            ((hqRegs 8 (by decide)).trans ha8) (hqRegs 9 (by decide))
            (by rw [hq0, hq13, haCursor])
            ((hqRegs 18 (by decide)).trans haAcc) (by rwa [hq0, hq1]) (by rwa [hq0, hq1])
            (by rwa [hq1]) (by rwa [hq13])
            ⟨by rwa [hq0, hq1], hxFrontier.of_frame (haMem.trans hqFrame)⟩
        refine ⟨d, ExecBounded.branch_neg hc hd, ?_, ?_, ?_, ?_⟩
        · rwa [hacc (a.regs 9) hi]
        · intro r hr
          exact (hdRegs r hr).trans (hqRegs r (by rcases hr with he | rfl <;> omega))
        · exact (haMem.trans hqFrame).trans hdMem
        · rwa [hq0, hq1] at hdReady
      · have hc : (Cond.eq 20 21).Holds q := by simp [Cond.holds_eq, hqKeep, hqOne, hkeep]
        have he : ExecBounded (B := Basis.standard) W L (.op (.copy 18 18)) q q 1 := by
          have hset : q.set 18 (q.regs 18) = q :=
            Data.ext (by rw [Data.set_regs, Function.update_eq_self]) rfl
          have he := ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := q) (d := 18) (s := 18)
          rwa [hset] at he
        refine ⟨q, (ExecBounded.branch_pos hc he).mono (by omega), ?_, ?_, haMem.trans hqFrame, hqReady⟩
        · rw [hacc (a.regs 9) hi, stageLoweringFactor_keep stage β k hkeep, mul_one]
          exact (hqRegs 18 (by decide)).trans haAcc
        · intro r hr
          exact hqRegs r (by rcases hr with he | rfl <;> omega)
    obtain ⟨d, hd, hdAcc, hdRegs, hdMem, hdReady⟩ := hNext
    have hd13 := hdRegs 13 (by decide) |>.trans haCursor
    have hd9 := hdRegs 9 (by decide)
    have hcursor : Fits W (d.regs 13 + 5) := haddr.of_le (by rw [hd13]; omega)
    have hindex : Fits W (d.regs 9 + 1) := haddr.of_le (by rw [hd9]; omega)
    let b := ((((d.set 20 5).set 13 (d.regs 13 + 5)).set 20 1).set 9 (d.regs 9 + 1))
    obtain ⟨hb, hbRegs, hbAcc⟩ := stageLoweringAdvance_exec d hfive hcursor hindex
    refine ⟨b, (hq.seq (hd.seq (ExecBounded.of_execWithin_regOnly (by decide) hb))).mono (by omega), ⟨?_, ?_, ?_, ?_, hbAcc.trans hdAcc⟩, ?_⟩
    · intro r hr
      exact (hbRegs r hr).trans ((hdRegs r (stageWeightKept_active r hr)).trans (haRegs r hr))
    · exact hdMem.trans (TerminalScratchFrame.of_memory_eq
        (fun r hr => hbRegs r (stageWeightKept_of_terminalInputRegister hr)) rfl)
    · exact stageWeightKept_frame hdReady hbRegs rfl
    · simp only [b, Data.set_regs_of_ne (by decide : (13 : Fin 64) ≠ 9),
        Data.set_regs_of_ne (by decide : (13 : Fin 64) ≠ 20), Data.set_regs_self, hd13, Nat.mul_succ,
        Nat.add_assoc]
    · exact (Data.set_regs_self _ _ _).trans (congrArg (· + 1) hd9)
  let a := (((x.set 18 1).set 9 0).set 20 9).set 13 (x.regs 0 + 9)
  have ha : ExecBounded W L stageLoweringInit x a 4 := by
    have hinitAddr : Fits W (x.regs 0 + 9) := haddr.of_le (by omega)
    unfold stageLoweringInit
    refine ExecBounded.of_execWithin_regOnly (by decide) ?_
    wram_exec [a, hone, hzero, hnine, hinitAddr]
  have hinit9 : a.regs 9 = 0 := by simp [a, Data.set_regs]
  have haP : P (a.regs 9) a := by
    have hRegs (r : Fin 64) (hr : stageWeightKept r) : a.regs r = x.regs r := by
      have hn9 : r ≠ 9 := fun h => (by decide : ¬ stageWeightKept 9) (h ▸ hr)
      have hn13 : r ≠ 13 := fun h => (by decide : ¬ stageWeightKept 13) (h ▸ hr)
      have hn18 : r ≠ 18 := fun h => (by decide : ¬ stageWeightKept 18) (h ▸ hr)
      have hn20 : r ≠ 20 := fun h => (by decide : ¬ stageWeightKept 20) (h ▸ hr)
      simp only [a, Data.set_regs_of_ne hn9, Data.set_regs_of_ne hn13,
        Data.set_regs_of_ne hn18, Data.set_regs_of_ne hn20]
    refine ⟨hRegs, TerminalScratchFrame.of_memory_eq
      (fun r hr => hRegs r (stageWeightKept_of_terminalInputRegister hr)) rfl,
      stageWeightKept_frame hxReady hRegs rfl, ?_, ?_⟩
    · simp [a, Data.set_regs]
    · simp [a, Data.set_regs, acc, stage_word_one]
  obtain ⟨y, hy, ⟨hyRegs, hyMem, hyReady, _, hyAcc⟩, _⟩ :=
    execBounded_loop_count (index := 9) (limit := 8) P
      (fun t ht => (ht.1 8 (by decide)).trans hx8) hbody
      (by rw [hinit9]; exact Nat.zero_le _) haP
  have hprod : acc j = stageWeightFormula stage β := by
    rw [stageWeightFormula_eq_prod stage hValid β]
    unfold acc
    rw [Finset.filter_true_of_mem (fun t _ => t.isLt)]
  refine ⟨y, (ha.seq hy).mono ?_, ?_, hyRegs, hyMem, hyReady⟩
  · rw [hinit9, Nat.sub_zero, stageLoweringProductBudget]
    exact le_of_eq (by ring)
  · rwa [hprod] at hyAcc

theorem stageLoweringProductCode_correct {W : ℕ} {active : Code Basis.standard 64}
    {cost : ℕ → ℕ} (hactive : ActiveLoweringCorrect W active cost) :
    StageWeightStepCorrect W (stageLoweringProductCode active) (stageLoweringProductBudget cost) := by
  classical
  intro j stage ρ row x hNode hx8 haddr hspan hwords hxReady
  obtain ⟨rfl, hValid, hChild, hNodes, _⟩ := hNode
  let β := stage.childLabels.parent ρ
  let trace := (stage.expansionTrace.label β).val
  let acc (i : ℕ) := ∏ k ∈ (Finset.univ.filter (fun k : Fin j => k.val < i)),
    stageLoweringFactor stage β k
  have hacc (i : ℕ) (hi : i < j) :
      acc (i + 1) = acc i * stageLoweringFactor stage β ⟨i, hi⟩ := by
    unfold acc
    rw [filterFin_succ hi, Finset.prod_insert (by simp), mul_comm]
  have hspan' : 9 + 5 * j ≤ x.regs 1 := by
    simpa only [DecodedNode.length_words, decodedNodeOfTrace_lowering_count] using hspan
  have hzero : Fits W 0 := Nat.two_pow_pos _
  have hone : Fits W 1 := haddr.of_le (by omega)
  have hfive : Fits W 5 := haddr.of_le (by omega)
  have hnine : Fits W 9 := haddr.of_le (by omega)
  let P (i : ℕ) (a : Data 64) :=
    (∀ r, stageWeightKept r → a.regs r = x.regs r) ∧
    (∀ addr, x.regs 0 ≤ addr → addr < x.regs 0 + x.regs 1 → a.mem addr = x.mem addr) ∧
    TerminalArithmeticReady W (j + 1) (x.regs 0) (x.regs 1) (a.comap terminalAuxBank) ∧
    a.regs 13 = x.regs 0 + 9 + 5 * i ∧ a.regs 18 = stageWord (j + 1) (acc i)
  have hbody (a : Data 64) (ha : P (a.regs 9) a) (hi : a.regs 9 < j) :
      ∃ b, ExecWithin W (stageLoweringBody active) a b (cost j + 8) ∧
        P (a.regs 9 + 1) b ∧ b.regs 9 = a.regs 9 + 1 := by
    obtain ⟨haRegs, haMem, haReady, haCursor, haAcc⟩ := ha
    let k : Fin j := ⟨a.regs 9, hi⟩
    let row := decodedLoweringOfTrace trace k
    have ha0 : a.regs 0 = x.regs 0 := haRegs 0 (by decide)
    have ha1 : a.regs 1 = x.regs 1 := haRegs 1 (by decide)
    have ha8 : a.regs 8 = j := (haRegs 8 (by decide)).trans hx8
    have hxRow : HasWorkspaceWords x.mem (x.regs 0 + 9 + 5 * k.val) row.words := by
      dsimp only [row, trace]
      rw [show β = (stage.childTrace.label ρ).1 from hChild.2 ρ]
      exact nodeLoweringWords_of_trace stage ρ k hwords
    have haRow : HasWorkspaceWords a.mem (a.regs 13) row.words := by
      intro z hz
      have hz' : z < 5 := by simpa only [DecodedLowering.length_words] using hz
      rw [haCursor, haMem _ (by omega) (by omega)]
      exact hxRow z hz
    have haKeep : a.mem (a.regs 13) = row.keep.toNat := by
      simpa [DecodedLowering.words] using haRow 0 (by rw [DecodedLowering.length_words]; decide)
    let q := (a.set 20 row.keep.toNat).set 21 1
    have hq : ExecWithin W stageLoweringGuard a q 2 := by
      unfold stageLoweringGuard
      wram_exec [q, haKeep, hone]
    have hqRegs (r : Fin 64) (hr : r.val < 20) : q.regs r = a.regs r := by
      have hn (s : Fin 64) (hs : 20 ≤ s.val) : r ≠ s := by
        intro h
        have hh := h ▸ hr
        omega
      simp only [q, Data.set_regs_of_ne (hn 20 (by decide)), Data.set_regs_of_ne (hn 21 (by decide))]
    have hqReady : TerminalArithmeticReady W (j + 1) (x.regs 0) (x.regs 1) (q.comap terminalAuxBank) :=
      stageWeightKept_frame haReady
        (fun r hr => hqRegs r (by rcases stageWeightKept_active r hr with he | rfl <;> omega)) rfl
    have hqKeep : q.regs 20 = row.keep.toNat := by simp [q, Data.set_regs]
    have hqOne : q.regs 21 = 1 := Data.set_regs_self _ _ _
    have hNext : ∃ d, ExecWithin W (.branch (.eq 20 21) (.op (.copy 18 18)) active) q d (cost j + 2) ∧
        d.regs 18 = stageWord (j + 1) (acc (a.regs 9 + 1)) ∧
        (∀ r : Fin 64, r.val < 18 ∨ r = 19 → d.regs r = a.regs r) ∧
        (∀ addr, x.regs 0 ≤ addr → addr < x.regs 0 + x.regs 1 → d.mem addr = x.mem addr) ∧
        TerminalArithmeticReady W (j + 1) (x.regs 0) (x.regs 1) (d.comap terminalAuxBank) := by
      cases hkeep : row.keep
      · have hc : ¬ (Cond.eq 20 21).Holds q := by simp [Cond.holds_eq, hqKeep, hqOne, hkeep]
        have hq0 : q.regs 0 = x.regs 0 := (hqRegs 0 (by decide)).trans ha0
        have hq1 : q.regs 1 = x.regs 1 := (hqRegs 1 (by decide)).trans ha1
        have hq13 : q.regs 13 = a.regs 13 := hqRegs 13 (by decide)
        obtain ⟨d, hd, hd18, hdRegs, hdMem, hdReady⟩ :=
          hactive stage β k (acc (a.regs 9)) q hValid hNodes hkeep
            ((hqRegs 8 (by decide)).trans ha8) (hqRegs 9 (by decide))
            (by rw [hq0, hq13, haCursor])
            ((hqRegs 18 (by decide)).trans haAcc) (by rwa [hq0, hq1])
            (by rwa [hq1]) (by rwa [hq13]) (by rwa [hq0, hq1])
        refine ⟨d, ExecWithin.branch_neg hc hd, ?_, ?_, ?_, ?_⟩
        · rwa [hacc (a.regs 9) hi]
        · intro r hr
          exact (hdRegs r hr).trans (hqRegs r (by rcases hr with he | rfl <;> omega))
        · intro addr h0 h1
          rw [hdMem _ (by rwa [hq0]) (by rwa [hq0, hq1])]
          exact haMem addr h0 h1
        · rwa [hq0, hq1] at hdReady
      · have hc : (Cond.eq 20 21).Holds q := by simp [Cond.holds_eq, hqKeep, hqOne, hkeep]
        have he : ExecWithin (B := Basis.standard) W (.op (.copy 18 18)) q q 1 := by
          have hset : q.set 18 (q.regs 18) = q :=
            Data.ext (by rw [Data.set_regs, Function.update_eq_self]) rfl
          have he := ExecWithin.copy (B := Basis.standard) (w := W) (x := q) (d := 18) (s := 18)
          rwa [hset] at he
        refine ⟨q, (ExecWithin.branch_pos hc he).mono (by omega), ?_, ?_, haMem, hqReady⟩
        · rw [hacc (a.regs 9) hi, stageLoweringFactor_keep stage β k hkeep, mul_one]
          exact (hqRegs 18 (by decide)).trans haAcc
        · intro r hr
          exact hqRegs r (by rcases hr with he | rfl <;> omega)
    obtain ⟨d, hd, hdAcc, hdRegs, hdMem, hdReady⟩ := hNext
    have hd13 := hdRegs 13 (by decide) |>.trans haCursor
    have hd9 := hdRegs 9 (by decide)
    have hcursor : Fits W (d.regs 13 + 5) := haddr.of_le (by rw [hd13]; omega)
    have hindex : Fits W (d.regs 9 + 1) := haddr.of_le (by rw [hd9]; omega)
    let b := ((((d.set 20 5).set 13 (d.regs 13 + 5)).set 20 1).set 9 (d.regs 9 + 1))
    obtain ⟨hb, hbRegs, hbAcc⟩ := stageLoweringAdvance_exec d hfive hcursor hindex
    refine ⟨b, (hq.seq (hd.seq hb)).mono (by omega), ⟨?_, hdMem, ?_, ?_, hbAcc.trans hdAcc⟩, ?_⟩
    · intro r hr
      exact (hbRegs r hr).trans ((hdRegs r (stageWeightKept_active r hr)).trans (haRegs r hr))
    · exact stageWeightKept_frame hdReady hbRegs rfl
    · simp only [b, Data.set_regs_of_ne (by decide : (13 : Fin 64) ≠ 9),
        Data.set_regs_of_ne (by decide : (13 : Fin 64) ≠ 20), Data.set_regs_self, hd13, Nat.mul_succ,
        Nat.add_assoc]
    · exact (Data.set_regs_self _ _ _).trans (congrArg (· + 1) hd9)
  let a := (((x.set 18 1).set 9 0).set 20 9).set 13 (x.regs 0 + 9)
  have ha : ExecWithin W stageLoweringInit x a 4 := by
    have hinitAddr : Fits W (x.regs 0 + 9) := haddr.of_le (by omega)
    unfold stageLoweringInit
    wram_exec [a, hone, hzero, hnine, hinitAddr]
  have hinit9 : a.regs 9 = 0 := by simp [a, Data.set_regs]
  have haP : P (a.regs 9) a := by
    have hRegs (r : Fin 64) (hr : stageWeightKept r) : a.regs r = x.regs r := by
      have hn9 : r ≠ 9 := fun h => (by decide : ¬ stageWeightKept 9) (h ▸ hr)
      have hn13 : r ≠ 13 := fun h => (by decide : ¬ stageWeightKept 13) (h ▸ hr)
      have hn18 : r ≠ 18 := fun h => (by decide : ¬ stageWeightKept 18) (h ▸ hr)
      have hn20 : r ≠ 20 := fun h => (by decide : ¬ stageWeightKept 20) (h ▸ hr)
      simp only [a, Data.set_regs_of_ne hn9, Data.set_regs_of_ne hn13,
        Data.set_regs_of_ne hn18, Data.set_regs_of_ne hn20]
    refine ⟨hRegs, fun _ _ _ => rfl, stageWeightKept_frame hxReady hRegs rfl, ?_, ?_⟩
    · simp [a, Data.set_regs]
    · simp [a, Data.set_regs, acc, stage_word_one]
  obtain ⟨y, hy, ⟨hyRegs, hyMem, hyReady, _, hyAcc⟩, _⟩ :=
    ExecWithin.loop_count (index := 9) (limit := 8) P
      (fun t ht => (ht.1 8 (by decide)).trans hx8) hbody
      (by rw [hinit9]; exact Nat.zero_le _) haP
  have hprod : acc j = stageWeightFormula stage β := by
    rw [stageWeightFormula_eq_prod stage hValid β]
    unfold acc
    rw [Finset.filter_true_of_mem (fun t _ => t.isLt)]
  refine ⟨y, (ha.seq hy).mono ?_, ?_, hyRegs, hyMem, hyReady⟩
  · rw [hinit9, Nat.sub_zero, stageLoweringProductBudget]
    exact le_of_eq (by ring)
  · rwa [hprod] at hyAcc


private def loweringCompressBank : Fin 10 → Fin 32 := ![0, 1, 2, 10, 11, 12, 13, 14, 15, 16]

private def loweringPowerBank : Fin 16 → Fin 32 :=
  ![10, 13, 4, 3, 15, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]

private def loweringHornerBank : Fin 16 → Fin 32 :=
  ![9, 15, 5, 6, 7, 3, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24]

private theorem loweringCompressBank_injective : loweringCompressBank.Injective := by decide

private theorem loweringPowerBank_injective : loweringPowerBank.Injective := by decide

private theorem loweringHornerBank_injective : loweringHornerBank.Injective := by decide

private def loweringExponentCode : Code Basis.standard 32 :=
  .seq (.op (.const 12 1)) <|
  .seq (.op (Op.bin .shiftLeft 13 12 3)) <|
  .seq (.op (Op.bin .sub 13 13 12)) <|
  .seq (.op (Op.bin .shiftLeft 14 12 8)) <|
  .seq (.op (Op.bin .sub 13 13 14)) (.op (.copy 16 3))

private def loweringPowerRegisters : Code Basis.standard 32 :=
  .seq loweringExponentCode (fieldPowerCode.rename loweringPowerBank)

private theorem loweringPowerRegisters_exec {K : Type*} [CommRing K] [Algebra F2 K]
    (θ : K) {m j W : ℕ} (hm : 0 < m) (hmW : m < W) (hjW : j < W) (x : Data 32)
    (hx3 : x.regs 3 = m) (hx8 : x.regs 8 = j) (hx10 : x.regs 10 < 2 ^ m)
    (hlo : 2 ^ m ≤ x.regs 4) (hhi : x.regs 4 < 2 ^ (m + 1))
    (hroot : polynomialWordValue θ (x.regs 4) = 0) :
    ∃ y, ExecWithin W loweringPowerRegisters x y (6 + ((22 * m + 26) * m + 5)) ∧
      y.regs 15 < 2 ^ m ∧
      polynomialWordValue θ (y.regs 15) =
        polynomialWordValue θ (x.regs 10) ^ (2 ^ m - 1 - 2 ^ j) ∧
      y.regs 3 = m ∧ y.regs 5 = x.regs 5 ∧ y.regs 6 = x.regs 6 ∧
      y.regs 7 = x.regs 7 ∧ y.mem = x.mem := by
  let exp := 2 ^ m - 1 - 2 ^ j
  have hExp : exp < 2 ^ m :=
    (Nat.sub_le _ _).trans_lt (Nat.sub_lt (Nat.two_pow_pos m) (by decide))
  have hExpFit : Fits W exp := hExp.trans_le (Nat.pow_le_pow_right two_pos hmW.le)
  have hOne : Fits W 1 := Nat.one_lt_two_pow (by omega)
  have hShiftM : Fits W (1 <<< m) := by
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right one_lt_two hmW
  have hShiftJ : Fits W (1 <<< j) := by
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right one_lt_two hjW
  have hPred : Fits W ((1 <<< m) - 1) := hShiftM.of_le (Nat.sub_le ..)
  have hExpCalc : (1 <<< m) - 1 - (1 <<< j) = exp := by simp [exp, Nat.shiftLeft_eq]
  let a := (((((x.set 12 1).set 13 (1 <<< m)).set 13 ((1 <<< m) - 1)).set
    14 (1 <<< j)).set 13 exp).set 16 m
  have ha : ExecWithin W loweringExponentCode x a 6 := by
    unfold loweringExponentCode
    wram_exec [a, hx3, hx8, hOne, hShiftM, hShiftJ, hPred, hExpFit, hExpCalc]
  have ha10 : (a.comap loweringPowerBank).regs 0 = x.regs 10 := by
    change a.regs 10 = _
    simp [a, Data.set_regs]
  have ha13 : (a.comap loweringPowerBank).regs 1 = exp := by
    change a.regs 13 = exp
    simp [a, Data.set_regs]
  have ha4 : (a.comap loweringPowerBank).regs 2 = x.regs 4 := by
    change a.regs 4 = x.regs 4
    simp [a, Data.set_regs]
  have ha3 : (a.comap loweringPowerBank).regs 3 = m := by
    change a.regs 3 = m
    simpa [a, Data.set_regs] using hx3
  have ha16 : (a.comap loweringPowerBank).regs 6 = m := by
    change a.regs 16 = m
    exact Data.set_regs_self _ _ _
  obtain ⟨y, hy, ⟨hy15, hyVal, _, hy3, _, hyMem⟩, hyFrame⟩ :=
    ExecWithin.rename_post loweringPowerBank_injective
      (field_power_code_exec_within θ (m := m) (len := m) (x := a.comap loweringPowerBank) hm hmW
        (ha10.symm ▸ hx10) (ha13.symm ▸ hExp) (ha13.symm ▸ hExpFit)
        (ha4.symm ▸ hlo) (ha4.symm ▸ hhi) ha3 ha16
        (hmW.trans Nat.lt_two_pow_self) (ha4.symm ▸ hroot))
  rw [ha10, ha13] at hyVal
  refine ⟨y, ha.seq hy, hy15, hyVal, hy3, ?_, ?_, ?_, hyMem⟩
  · simp [hyFrame 5 (by decide), a, Data.set_regs]
  · simp [hyFrame 6 (by decide), a, Data.set_regs]
  · simp [hyFrame 7 (by decide), a, Data.set_regs]

/-- Evaluate the powered lowering coefficient at a target field point. Registers
0 to 8 hold the ambient width, current and subset masks, lowering degree and
modulus, target point, target modulus and degree, and target stage. Register 9
receives the evaluation. -/
def loweringPowerValueCode : Code Basis.standard 32 :=
  .seq (compactComplementCode.rename loweringCompressBank) <|
  .seq loweringPowerRegisters (powerBasisCode.rename loweringHornerBank)

def loweringPowerValueBudget (j m n : ℕ) : ℕ :=
  (13 * n + 7) + 6 + ((22 * m + 26) * m + 5) + (m * (11 * stageFieldDegree j + 14) + 6)

/-- The powering phase works in the lowering field and the Horner phase works in
the target stage field. Both phases use the logical lowering degree. -/
theorem loweringPowerValueCode_exec {j W n : ℕ} (x : Data 32)
    (current subset : Finset (Fin n)) (hm : 0 < current.card)
    (hW : stageFieldDegree j < W) (hmW : current.card < W) (hnW : n ≤ W)
    (point : StageField j)
    (hx0 : x.regs 0 = n) (hx1 : x.regs 1 = finsetPositionMask current)
    (hx2 : x.regs 2 = finsetPositionMask subset) (hx3 : x.regs 3 = current.card)
    (hx4 : x.regs 4 = galoisModulus current.card) (hx5 : x.regs 5 = stageWord j point)
    (hx6 : x.regs 6 = stageModulus j) (hx7 : x.regs 7 = stageFieldDegree j)
    (hx8 : x.regs 8 = j) :
    let α : GaloisField 2 current.card :=
      ∑ p : current, if p.val ∈ subset then 0 else loweringBasis current hm p
    ∃ y, ExecWithin W loweringPowerValueCode x y (loweringPowerValueBudget j current.card n) ∧
      y.regs 9 = stageWord j (evaluatePowerBasis (galoisBasis current.card hm) point
        (α ^ (2 ^ current.card - 1 - 2 ^ j))) ∧ y.mem = x.mem := by
  classical
  let m := current.card
  let compact := (compactComplement (finsetPositionMask current) (finsetPositionMask subset) n).1
  let θ := loweringGenerator current
  have hWidthFit : Fits W n := hnW.trans_lt Nat.lt_two_pow_self
  have hCurrent : Fits W (finsetPositionMask current) :=
    (finsetPositionMask_fits current).trans_le (Nat.pow_le_pow_right two_pos hnW)
  have hSubset : Fits W (finsetPositionMask subset) :=
    (finsetPositionMask_fits subset).trans_le (Nat.pow_le_pow_right two_pos hnW)
  obtain ⟨a, ha, ⟨ha10, _, _, _, _, haMem⟩, haFrame⟩ :=
    ExecWithin.rename_post loweringCompressBank_injective
      (compactComplementCode_exec (by omega) (x.comap loweringCompressBank)
        ((show (x.comap loweringCompressBank).regs 0 = n from hx0).symm ▸ hnW)
        ((show (x.comap loweringCompressBank).regs 0 = n from hx0).symm ▸ hWidthFit)
        ((show (x.comap loweringCompressBank).regs 1 = finsetPositionMask current from hx1).symm ▸ hCurrent)
        ((show (x.comap loweringCompressBank).regs 2 = finsetPositionMask subset from hx2).symm ▸ hSubset))
  change a.regs 10 = (compactComplement (x.regs 1) (x.regs 2) (x.regs 0)).1 at ha10
  rw [hx0, hx1, hx2] at ha10
  have haCost : ExecWithin W (compactComplementCode.rename loweringCompressBank) x a (13 * n + 7) := by
    simpa only [show (x.comap loweringCompressBank).regs 0 = n from hx0] using ha
  have ha3 : a.regs 3 = m := (haFrame 3 (by decide)).trans hx3
  have ha4 : a.regs 4 = galoisModulus m := (haFrame 4 (by decide)).trans hx4
  have ha8 : a.regs 8 = j := (haFrame 8 (by decide)).trans hx8
  have hcompact : a.regs 10 < 2 ^ m := by
    rw [ha10, compactComplement_eq_loweringWord current subset]
    exact word_of_bits_lt _
  obtain ⟨b, hb, hb15, hbVal, hb3, hb5, hb6, hb7, hbMem⟩ :=
    loweringPowerRegisters_exec θ hm hmW (by unfold stageFieldDegree at hW; omega) a ha3 ha8 hcompact
      (ha4.symm ▸ le_galois_modulus m hm) (ha4.symm ▸ galois_modulus_lt m)
      (ha4.symm ▸ polynomial_word_value_galois_modulus m hm)
  have hbPoint : (b.comap loweringHornerBank).regs 2 = stageWord j point :=
    hb5.trans ((haFrame 5 (by decide)).trans hx5)
  have hbMod : (b.comap loweringHornerBank).regs 3 = stageModulus j :=
    hb6.trans ((haFrame 6 (by decide)).trans hx6)
  have hbDegree : (b.comap loweringHornerBank).regs 4 = stageFieldDegree j :=
    hb7.trans ((haFrame 7 (by decide)).trans hx7)
  have hbCount : (b.comap loweringHornerBank).regs 5 = m := hb3
  have hbFits : Fits W ((b.comap loweringHornerBank).regs 1) :=
    hb15.trans_le (Nat.pow_le_pow_right two_pos hmW.le)
  obtain ⟨y, hy, ⟨hy9, _, _, _, _, _, hyMem⟩, _⟩ :=
    ExecWithin.rename_post loweringHornerBank_injective
      (powerBasisCode_exec hW (b.comap loweringHornerBank) point hbPoint hbMod hbDegree hbFits
        (hbCount.symm ▸ hmW.trans Nat.lt_two_pow_self))
  rw [hbCount] at hy hy9
  refine ⟨y, (haCost.seq (hb.seq hy)).mono ?_, ?_, hyMem.trans (hbMem.trans haMem)⟩
  · simp only [loweringPowerValueBudget, m]
    omega
  · have hyWord : y.regs 9 = stageWord j (evalWordFrom (b.regs 15) point 0 current.card) := hy9
    rw [hyWord, evalWordFrom_galois hm hb15 point]
    change stageWord j (evaluatePowerBasis (galoisBasis current.card hm) point
      (polynomialWordValue θ (b.regs 15))) = _
    rw [hbVal, ha10, compactComplement_value current subset hm]

/-- Source degree of the scheduled lowering at a stage node. -/
def scheduledLoweringDegree (j k : ℕ) : ℕ := 2 * (j + 1) - 1 - k

private def activeInterpolationSetup : Code Basis.standard 64 :=
  .seq (.op (.const 25 1)) <|
  .seq (.op (.const 26 2)) <|
  .seq (.op (.const 27 4)) <|
  .seq (.op (Op.bin .add 28 8 25)) <|
  .seq (.op (Op.bin .mul 29 28 26)) <|
  .seq (.op (Op.bin .sub 29 29 25)) <|
  .seq (.op (Op.bin .sub 61 29 9)) <|
  .seq (.op (Op.bin .add 29 28 25)) <|
  .seq (.op (Op.bin .mul 24 29 27)) <|
  .seq (.op (Op.bin .add 30 14 24)) <|
  .seq (.op (.load 23 30)) <|
  .seq (.op (Op.bin .add 30 14 61)) <|
  .seq (.op (.load 60 30)) <|
  .seq (.op (Op.bin .shiftLeft 31 25 28)) <|
  .seq (.op (Op.bin .add 31 31 25)) <|
  .seq (.op (Op.bin .sub 32 61 25)) <|
  .seq (.op (Op.bin .mul 21 31 32)) <|
  .seq (.op (.copy 20 15)) <|
  .seq (.op (.copy 22 16)) <|
  .seq (.op (.copy 57 17)) <|
  .seq (.op (Op.bin .add 30 13 27)) <|
  .seq (.op (.load 56 30)) <|
  .seq (.op (.const 62 0)) (.op (.copy 63 25))

private structure ActiveInterpolationInputs (x y : Data 64) (j m point : ℕ) : Prop where
  regs : ∀ r : Fin 64, r.val < 20 → y.regs r = x.regs r
  memory : y.mem = x.mem
  nodesBase : y.regs 20 = x.regs 15
  count : y.regs 21 = loweringOtherCount (j + 1) m
  rowBase : y.regs 22 = x.regs 16
  targetMod : y.regs 23 = stageModulus (j + 1)
  targetDeg : y.regs 24 = stageFieldDegree (j + 1)
  pointWord : y.regs 56 = point
  weightsBase : y.regs 57 = x.regs 17
  sourceMod : y.regs 60 = galoisModulus m
  sourceDeg : y.regs 61 = m
  coord : y.regs 62 = 0
  scale : y.regs 63 = 1

private theorem activeInterpolationSetup_exec_bounded {W L j k point : ℕ} (x : Data 64) (hk : k < j)
    (hx8 : x.regs 8 = j) (hx9 : x.regs 9 = k)
    (hpoint : x.mem (x.regs 13 + 4) = point) (hpointAddr : Fits W (x.regs 13 + 4))
    (hready : TerminalArithmeticReady W (j + 1) (x.regs 0) (x.regs 1) (x.comap terminalAuxBank))
    (hmodBound : x.regs 14 + stageFieldDegree (j + 1) < L) (hpointBound : x.regs 13 + 4 < L) :
    let m := scheduledLoweringDegree j k
    ∃ y, ExecBounded W L activeInterpolationSetup x y 24 ∧ ActiveInterpolationInputs x y j m point := by
  let n := j + 1
  let m := scheduledLoweringDegree j k
  let d := stageFieldDegree n
  have hd : (n + 1) * 4 = d := by simp [d, stageFieldDegree, Nat.mul_comm]
  have hdegree : d < W := hready.degree
  have hm : 0 < m := by unfold m scheduledLoweringDegree; omega
  have hmN : m ≤ 2 * n - 1 := by unfold m n scheduledLoweringDegree; omega
  have hmD : m ≤ d := by unfold d stageFieldDegree; omega
  have hmodFit : Fits W (x.regs 14 + d) := hready.modAddress
  have hsrcAddr : Fits W (x.regs 14 + m) := hmodFit.of_le (by omega)
  have hsrc : x.mem (x.regs 14 + m) = galoisModulus m := hready.modWords m hm hmD
  have htarget : x.mem (x.regs 14 + d) = stageModulus n := hready.modWords d (by unfold d stageFieldDegree; omega) le_rfl
  have hdFit : Fits W d := hmodFit.of_le (by omega)
  have hstepFit : Fits W m := hdFit.of_le hmD
  have hmPredFit : Fits W (m - 1) := hstepFit.of_le (by omega)
  have hnFit : Fits W n := hdFit.of_le (by unfold d stageFieldDegree; omega)
  have hnSuccFit : Fits W (n + 1) := hdFit.of_le (by unfold d stageFieldDegree; omega)
  have hn2Fit : Fits W (n * 2) := hdFit.of_le (by unfold d stageFieldDegree; omega)
  have hn2PredFit : Fits W (n * 2 - 1) := hn2Fit.of_le (Nat.sub_le ..)
  have hnCalc : n * 2 - 1 - k = m := by unfold m n scheduledLoweringDegree; omega
  have hone : Fits W 1 := hdFit.of_le (by unfold d stageFieldDegree; omega)
  have htwo : Fits W 2 := hdFit.of_le (by unfold d stageFieldDegree; omega)
  have hfour : Fits W 4 := hdFit.of_le (by unfold d stageFieldDegree; omega)
  have hzero : Fits W 0 := Nat.two_pow_pos _
  have hpow : Fits W (1 <<< n) := by
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right one_lt_two (by unfold d stageFieldDegree at hdegree; omega)
  have hpow1 : Fits W ((1 <<< n) + 1) := by
    rw [Nat.shiftLeft_eq, one_mul]
    apply lt_of_le_of_lt (show 2 ^ n + 1 ≤ 2 ^ (n + 1) by rw [pow_succ 2 n]; have := Nat.two_pow_pos n; omega)
    exact Nat.pow_lt_pow_right one_lt_two (by unfold d stageFieldDegree at hdegree; omega)
  have hcount : loweringOtherCount n m ≤ x.regs 19 := by
    have h := hready.lowerings n le_rfl m hmN
    rw [← loweringOtherCount_succ, Nat.add_sub_cancel] at h
    exact h
  have hwrite : Fits W (x.regs 17 + (x.regs 19 + 1)) := hready.writeAddress
  have hcountFit : Fits W (loweringOtherCount n m) := hwrite.of_le (by omega)
  have hcountCalc : ((1 <<< n) + 1) * (m - 1) = loweringOtherCount n m := by
    simp only [loweringOtherCount, Nat.shiftLeft_eq, one_mul]
  let y := (((((((((((((((((((((((x.set 25 1).set 26 2).set 27 4).set 28 n).set
    29 (n * 2)).set 29 (n * 2 - 1)).set 61 m).set 29 (n + 1)).set
    24 d).set 30 (x.regs 14 + d)).set 23 (stageModulus n)).set 30 (x.regs 14 + m)).set
    60 (galoisModulus m)).set 31 (1 <<< n)).set 31 ((1 <<< n) + 1)).set 32 (m - 1)).set
    21 (loweringOtherCount n m)).set 20 (x.regs 15)).set 22 (x.regs 16)).set 57 (x.regs 17)).set
    30 (x.regs 13 + 4)).set 56 point).set 62 0).set 63 1
  have hdBound : x.regs 14 + d < L := hmodBound
  have hmBound : x.regs 14 + m < L := by omega
  have hy : ExecBounded W L activeInterpolationSetup x y 24 := by
    unfold activeInterpolationSetup
    refine execBounded_of_linear ?_ (Nat.le_refl _)
    iterate 23
      refine' execBoundedExact_linearSeq (y := _) ?_ ?_
      case refine'_2 =>
        refine execBoundedExact_op_of_exec ?_ ?_
        · wram_exec [y, n, hx8, hx9, hnCalc, hd, hcountCalc, hsrc, htarget, hpoint, hmodFit, hsrcAddr,
            hdFit, hstepFit, hmPredFit, hnFit, hnSuccFit, hn2Fit, hn2PredFit, hone, htwo, hfour, hzero,
            hpow, hpow1, hcountFit, hpointAddr, hdBound, hmBound, hpointBound]
          rfl
        · first | exact True.intro | exact hdBound | exact hmBound | exact hpointBound
    refine execBoundedExact_op_of_exec ?_ ?_
    · wram_exec [y, n, hx8, hx9, hnCalc, hd, hcountCalc, hsrc, htarget, hpoint, hmodFit, hsrcAddr,
        hdFit, hstepFit, hmPredFit, hnFit, hnSuccFit, hn2Fit, hn2PredFit, hone, htwo, hfour, hzero,
        hpow, hpow1, hcountFit, hpointAddr, hdBound, hmBound, hpointBound]
    · exact True.intro
  refine ⟨y, hy, ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro r hr
    have hn (s : Fin 64) (hs : 20 ≤ s.val) : r ≠ s := by
      intro h
      have hh := h ▸ hr
      omega
    simp only [y, Data.set_regs_of_ne (hn 25 (by decide)), Data.set_regs_of_ne (hn 26 (by decide)),
      Data.set_regs_of_ne (hn 27 (by decide)), Data.set_regs_of_ne (hn 28 (by decide)),
      Data.set_regs_of_ne (hn 29 (by decide)), Data.set_regs_of_ne (hn 61 (by decide)),
      Data.set_regs_of_ne (hn 24 (by decide)), Data.set_regs_of_ne (hn 30 (by decide)),
      Data.set_regs_of_ne (hn 23 (by decide)), Data.set_regs_of_ne (hn 60 (by decide)),
      Data.set_regs_of_ne (hn 31 (by decide)), Data.set_regs_of_ne (hn 32 (by decide)),
      Data.set_regs_of_ne (hn 21 (by decide)), Data.set_regs_of_ne (hn 20 (by decide)),
      Data.set_regs_of_ne (hn 22 (by decide)), Data.set_regs_of_ne (hn 57 (by decide)),
      Data.set_regs_of_ne (hn 56 (by decide)), Data.set_regs_of_ne (hn 62 (by decide)),
      Data.set_regs_of_ne (hn 63 (by decide))]
  all_goals simp [y, Data.set_regs, n, d, m]

private def activeEvaluationSetup : Code Basis.standard 64 :=
  .seq (.op (.copy 62 23)) <|
  .seq (.op (.copy 63 24)) <|
  .seq (.op (.const 25 1)) <|
  .seq (.op (Op.bin .add 28 8 25)) <|
  .seq (.op (Op.bin .add 29 28 25)) <|
  .seq (.op (Op.bin .shiftLeft 20 25 29)) <|
  .seq (.op (Op.bin .sub 20 20 25)) <|
  .seq (.op (Op.bin .add 30 13 25)) <|
  .seq (.op (.load 21 30)) <|
  .seq (.op (.const 31 3)) <|
  .seq (.op (Op.bin .add 30 13 31)) <|
  .seq (.op (.load 22 30)) <|
  .seq (.op (.copy 23 61)) <|
  .seq (.op (.copy 24 60)) <|
  .seq (.op (.copy 25 56)) <|
  .seq (.op (.copy 26 62)) (.op (.copy 27 63))

private def activeEvaluationBank (r : Fin 32) : Fin 64 := ⟨20 + r.val, by omega⟩

private theorem activeEvaluationBank_injective : activeEvaluationBank.Injective := by
  intro a b h
  have he := congrArg (fun s : Fin 64 => s.val) h
  change 20 + a.val = 20 + b.val at he
  exact Fin.ext (by omega)

private theorem activeEvaluationBank_frame (r : Fin 64) (hr : r.val < 20 ∨ 52 ≤ r.val) :
    ∀ s, activeEvaluationBank s ≠ r := by
  intro s he
  have h := congrArg (fun t : Fin 64 => t.val) he
  change 20 + s.val = r.val at h
  have hs := s.isLt
  omega

private structure ActiveEvaluationInputs (x y : Data 64) (j m current subset : ℕ) : Prop where
  regs : ∀ r : Fin 64, r.val < 20 ∨ r = 59 → y.regs r = x.regs r
  memory : y.mem = x.mem
  width : y.regs 20 = lagrangeWidth (j + 1)
  currentMask : y.regs 21 = current
  subsetMask : y.regs 22 = subset
  sourceDeg : y.regs 23 = m
  sourceMod : y.regs 24 = x.regs 60
  pointWord : y.regs 25 = x.regs 56
  targetMod : y.regs 26 = x.regs 23
  targetDeg : y.regs 27 = x.regs 24
  targetStage : y.regs 28 = j + 1
  savedMod : y.regs 62 = x.regs 23
  savedDeg : y.regs 63 = x.regs 24

private theorem activeEvaluationSetup_exec_bounded {W L j m current subset : ℕ} (x : Data 64)
    (hW : stageFieldDegree (j + 1) < W)
    (hx8 : x.regs 8 = j) (hx61 : x.regs 61 = m)
    (hcurrent : x.mem (x.regs 13 + 1) = current)
    (hsubset : x.mem (x.regs 13 + 3) = subset)
    (haddr : Fits W (x.regs 13 + 3)) (hbound : x.regs 13 + 3 < L) :
    ∃ y, ExecBounded W L activeEvaluationSetup x y 17 ∧ ActiveEvaluationInputs x y j m current subset := by
  let n := j + 1
  have hn : n + 1 < W := by unfold n stageFieldDegree at *; omega
  have hnFit : Fits W n := (show n < W by omega).trans Nat.lt_two_pow_self
  have hnSuccFit : Fits W (n + 1) := hn.trans Nat.lt_two_pow_self
  have hOne : Fits W 1 := haddr.of_le (by omega)
  have hThree : Fits W 3 := haddr.of_le (by omega)
  have hLeft : Fits W (x.regs 13 + 1) := haddr.of_le (by omega)
  have hpow : Fits W (1 <<< (n + 1)) := by
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right one_lt_two hn
  have hpred : Fits W ((1 <<< (n + 1)) - 1) := hpow.of_le (Nat.sub_le ..)
  have hwidth : (1 <<< (n + 1)) - 1 = lagrangeWidth n := by simp [lagrangeWidth, Nat.shiftLeft_eq]
  let y := ((((((((((((((((x.set 62 (x.regs 23)).set 63 (x.regs 24)).set 25 1).set 28 n).set
    29 (n + 1)).set 20 (1 <<< (n + 1))).set 20 (lagrangeWidth n)).set 30 (x.regs 13 + 1)).set
    21 current).set 31 3).set 30 (x.regs 13 + 3)).set 22 subset).set
    23 m).set 24 (x.regs 60)).set 25 (x.regs 56)).set 26 (x.regs 23)).set
    27 (x.regs 24)
  have hy : ExecBounded W L activeEvaluationSetup x y 17 := by
    unfold activeEvaluationSetup
    have hleftBound : x.regs 13 + 1 < L := by omega
    refine execBounded_of_linear ?_ (Nat.le_refl _)
    iterate 16
      refine' execBoundedExact_linearSeq (y := _) ?_ ?_
      case refine'_2 =>
        refine execBoundedExact_op_of_exec ?_ ?_
        · wram_exec [y, n, hx8, hx61, hcurrent, hsubset, hnFit, hnSuccFit, hOne, hThree, hLeft, haddr,
            hpow, hpred, hwidth, hbound, show Fits W (lagrangeWidth n) from hwidth ▸ hpred]
          rfl
        · first | exact True.intro | exact hleftBound | exact hbound
    refine execBoundedExact_op_of_exec ?_ ?_
    · wram_exec [y, n, hx8, hx61, hcurrent, hsubset, hnFit, hnSuccFit, hOne, hThree, hLeft, haddr,
        hpow, hpred, hwidth, hbound, show Fits W (lagrangeWidth n) from hwidth ▸ hpred]
    · exact True.intro
  refine ⟨y, hy, ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro r hr
    have hn (s : Fin 64) (hs : 20 ≤ s.val) (hn : s ≠ 59) : r ≠ s := by
      intro he
      subst r
      exact hr.elim (by omega) hn
    simp only [y, Data.set_regs_of_ne (hn 62 (by decide) (by decide)),
      Data.set_regs_of_ne (hn 63 (by decide) (by decide)), Data.set_regs_of_ne (hn 25 (by decide) (by decide)),
      Data.set_regs_of_ne (hn 28 (by decide) (by decide)), Data.set_regs_of_ne (hn 29 (by decide) (by decide)),
      Data.set_regs_of_ne (hn 20 (by decide) (by decide)), Data.set_regs_of_ne (hn 30 (by decide) (by decide)),
      Data.set_regs_of_ne (hn 21 (by decide) (by decide)), Data.set_regs_of_ne (hn 31 (by decide) (by decide)),
      Data.set_regs_of_ne (hn 22 (by decide) (by decide)), Data.set_regs_of_ne (hn 23 (by decide) (by decide)),
      Data.set_regs_of_ne (hn 24 (by decide) (by decide)), Data.set_regs_of_ne (hn 26 (by decide) (by decide)),
      Data.set_regs_of_ne (hn 27 (by decide) (by decide))]
  all_goals simp [y, Data.set_regs, n]

private def activeLoweringMulBank : Fin 9 → Fin 64 := ![59, 29, 62, 63, 55, 53, 54, 57, 58]

private def activeLoweringProductBank : Fin 9 → Fin 64 := ![18, 55, 62, 63, 56, 53, 54, 57, 58]

private theorem activeLoweringMulBank_injective : activeLoweringMulBank.Injective := by decide

private theorem activeLoweringProductBank_injective : activeLoweringProductBank.Injective := by decide

private def activeLoweringFinish : Code Basis.standard 64 :=
  .seq (fieldMulCode.rename activeLoweringMulBank) <|
  .seq (fieldMulCode.rename activeLoweringProductBank) (.op (.copy 18 56))

private theorem activeLoweringFinish_exec {W j : ℕ} (hW : stageFieldDegree j < W)
    (a : Data 64) (acc weight eval : StageField j)
    (ha18 : a.regs 18 = stageWord j acc) (ha59 : a.regs 59 = stageWord j weight)
    (ha29 : a.regs 29 = stageWord j eval) (ha62 : a.regs 62 = stageModulus j)
    (ha63 : a.regs 63 = stageFieldDegree j) :
    ∃ y, ExecWithin W activeLoweringFinish a y (22 * stageFieldDegree j + 13) ∧
      y.regs 18 = stageWord j (acc * (weight * eval)) ∧
      (∀ r : Fin 64, (r.val < 20 ∧ r ≠ 18) → y.regs r = a.regs r) ∧ y.mem = a.mem := by
  obtain ⟨b, hb, ⟨hb55, hb62, hb63, hbMem⟩, hbFrame⟩ :=
    ExecWithin.rename_post activeLoweringMulBank_injective
      (stage_word_mul_code_exec_within j (x := a.comap activeLoweringMulBank) hW
        weight eval ha59 ha29 ha62 ha63)
  have hb18 : b.regs 18 = stageWord j acc := (hbFrame 18 (by decide)).trans ha18
  obtain ⟨c, hc, ⟨hc56, _, _, hcMem⟩, hcFrame⟩ :=
    ExecWithin.rename_post activeLoweringProductBank_injective
      (stage_word_mul_code_exec_within j (x := b.comap activeLoweringProductBank) hW
        acc (weight * eval) hb18 hb55 hb62 hb63)
  let y := c.set 18 (c.regs 56)
  have hy : ExecWithin (B := Basis.standard) W (.op (.copy 18 56)) c y 1 := ExecWithin.copy
  have hmulOutside : ∀ r : Fin 64, r.val < 20 → ∀ s, activeLoweringMulBank s ≠ r := by decide
  have hprodOutside : ∀ r : Fin 64, r.val < 20 → r ≠ 18 → ∀ s, activeLoweringProductBank s ≠ r := by decide
  exact ⟨y, (hb.seq (hc.seq hy)).mono (by omega), (Data.set_regs_self _ _ _).trans hc56,
    fun r hr => (Data.set_regs_of_ne hr.2 _).trans
      ((hcFrame r (hprodOutside r hr.1 hr.2)).trans (hbFrame r (hmulOutside r hr.1))),
    hcMem.trans hbMem⟩


/-- Evaluate one active lowering factor and multiply it into the stage accumulator. -/
def activeLoweringCode : Code Basis.standard 64 :=
  .seq activeInterpolationSetup <|
  .seq (canonicalInterpolationCode.rename childInterpolationBank) <|
  .seq activeEvaluationSetup <|
  .seq (loweringPowerValueCode.rename activeEvaluationBank) activeLoweringFinish

/-- A bound for an active row, using the maximum scheduled lowering degree. -/
def activeLoweringBudget (j : ℕ) : ℕ :=
  let m := 2 * (j + 1) - 1
  24 + canonicalInterpolationBudget (j + 1) (loweringOtherCount (j + 1) m) + 17 +
    loweringPowerValueBudget (j + 1) m (lagrangeWidth (j + 1)) +
    (22 * stageFieldDegree (j + 1) + 13)

private theorem canonicalInterpolationBudget_mono (j : ℕ) :
    Monotone (canonicalInterpolationBudget j) := by
  intro a b hab
  simp only [canonicalInterpolationBudget, interpolationWeightBudget, lagrangeRowBudget]
  gcongr

private theorem loweringPowerValueBudget_mono (j n : ℕ) :
    Monotone (fun m => loweringPowerValueBudget j m n) := by
  intro a b hab
  simp only [loweringPowerValueBudget]
  gcongr

set_option maxHeartbeats 900000 in
/-- An active lowering uses the frozen field coefficient obtained from the decoded
current and subset masks, and the canonical interpolation at its recorded point. -/
theorem activeLoweringCode_correct_frame_bounded (W L : ℕ) : ActiveLoweringCorrectBounded W L activeLoweringCode activeLoweringBudget := by
  classical
  intro j stage β k acc x hValid hUses row hActive hx8 hx9 hxCursor hxAcc hAddr hBound hSpan hWords hReady
  obtain ⟨hReady, hFrontier⟩ := hReady
  dsimp only [row] at hActive hWords
  obtain ⟨subset, node, hChoice⟩ := loweringFactor_active_data stage β k hActive
  let trace := (stage.expansionTrace.label β).val
  let current := trace.current k.castSucc
  let m := current.card
  let M := loweringOtherCount (j + 1) m
  have hTrace : trace.choice k = some (subset, node) := hChoice
  have hStep := (stage.expansionTrace.label β).property.2.2 k
  simp only [hChoice] at hStep
  obtain ⟨hmEq, hproper, hsubset⟩ := hStep
  have hm : 0 < m := by unfold m; rw [hmEq]; have := k.isLt; omega
  have hmMax : m ≤ 2 * (j + 1) - 1 := by unfold m; rw [hmEq]; omega
  have hmDegree : m < stageFieldDegree (j + 1) := by unfold stageFieldDegree; omega
  have hmW : m < W := hmDegree.trans hReady.degree
  have hnodeSet : (stage.expansionTrace.lowerings k).nodes = initialNodes (j + 1) (M + 1) := by
    unfold M
    rw [loweringOtherCount_succ, show m = 2 * (j + 1) - 1 - k.val from hmEq]
    exact hUses k
  let point : initialNodes (j + 1) (M + 1) := ⟨node.val, hnodeSet ▸ node.property⟩
  have hpointWord : x.mem (x.regs 13 + 4) = stageWord (j + 1) point := by
    simpa [decodedLoweringOfTrace, hChoice, DecodedLowering.words, point, nodeIndex] using
      hWords 4 (by rw [DecodedLowering.length_words]; decide)
  have hcurrentWord : x.mem (x.regs 13 + 1) = finsetPositionMask current := by
    simpa [decodedLoweringOfTrace, hChoice, DecodedLowering.words, current, trace] using
      hWords 1 (by rw [DecodedLowering.length_words]; decide)
  have hsubsetWord : x.mem (x.regs 13 + 3) = finsetPositionMask subset := by
    simpa [decodedLoweringOfTrace, hChoice, DecodedLowering.words] using
      hWords 3 (by rw [DecodedLowering.length_words]; decide)
  have hpointAddr : Fits W (x.regs 13 + 4) := hAddr.of_le (by rw [hxCursor]; have := k.isLt; omega)
  obtain ⟨a, ha, haInputs⟩ := activeInterpolationSetup_exec_bounded (L := L) x k.isLt hx8 hx9 hpointWord hpointAddr hReady
    hFrontier.modAddress (by rw [hxCursor]; have := k.isLt; omega)
  have haInput : ActiveInterpolationInputs x a j m (stageWord (j + 1) point) := by
    rw [show m = scheduledLoweringDegree j k.val from hmEq]
    exact haInputs
  let q := a.comap childInterpolationBank
  have hq0 : q.regs 0 = x.regs 15 := haInput.nodesBase
  have hq2 : q.regs 2 = x.regs 16 := haInput.rowBase
  have hq37 : q.regs 37 = x.regs 17 := haInput.weightsBase
  have hq43 : q.regs 43 = 1 := haInput.scale
  have hcap : M ≤ x.regs 19 := by
    have h := hReady.lowerings (j + 1) le_rfl m hmMax
    rw [← loweringOtherCount_succ, Nat.add_sub_cancel] at h
    exact h
  have hspace1 : x.regs 15 + x.regs 19 ≤ x.regs 16 := hReady.nodeSpace
  have hspace2 : x.regs 16 + x.regs 19 + 1 ≤ x.regs 17 := hReady.weightSpace
  have hwrite : Fits W (x.regs 17 + (x.regs 19 + 1)) := hReady.writeAddress
  let index : Fin m := ⟨0, hm⟩
  obtain ⟨b, hb, ⟨hbResult, hbRegs, hbMem⟩, hbFrame⟩ :=
    execBounded_rename_post childInterpolationBank_injective
      (canonicalInterpolationCode_exec_bounded (L := L) hm hmW hReady.degree
        (loweringOtherCount_fits_field (j + 1) m hmMax) q point index
        haInput.count haInput.targetMod haInput.targetDeg haInput.pointWord haInput.sourceMod
        haInput.sourceDeg haInput.coord (by rw [hq43]; exact Nat.one_lt_two_pow hm.ne')
        (by rw [hq0, hq2]; omega) (by rw [hq2, hq37]; omega)
        (by rw [hq37]; exact hwrite.of_le (by omega))
        (by
          have he : x.regs 17 + (x.regs 19 + 1) ≤ L := hFrontier.writeEnd
          rw [hq37]
          omega))
  let θ := loweringGenerator current
  let weight := interpolationWeight θ (loweringProjection current hm)
      ((stage.expansionTrace.lowerings k).nodes) node
  have hψ : ((galoisBasis m hm).coord index).comp
      (LinearMap.mulLeft F2 (polynomialWordValue (galoisPowerBasis m).1.gen (q.regs 43))) =
      loweringProjection current hm := by
    rw [hq43, loweringProjection_eq_coord]
    ext z
    simp [index, polynomialWordValue, Cslib.polyOfCode_one]
    rfl
  change b.regs 59 = _ at hbResult
  rw [hψ] at hbResult
  have hb59 : b.regs 59 = stageWord (j + 1) weight := by
    change _ = stageWord (j + 1) (interpolationWeight θ (loweringProjection current hm) _ _)
    rw [interpolationWeight_congr_nodes θ (loweringProjection current hm) hnodeSet node point rfl]
    exact hbResult
  have hbMod : b.regs 23 = stageModulus (j + 1) :=
    (hbRegs 3 (by decide)).trans haInput.targetMod
  have hbDeg : b.regs 24 = stageFieldDegree (j + 1) :=
    (hbRegs 4 (by decide)).trans haInput.targetDeg
  have hbPoint : b.regs 56 = stageWord (j + 1) point := (hbRegs 36 (by decide)).trans haInput.pointWord
  have hbSourceMod : b.regs 60 = galoisModulus m := (hbRegs 40 (by decide)).trans haInput.sourceMod
  have hbSourceDeg : b.regs 61 = m := (hbRegs 41 (by decide)).trans haInput.sourceDeg
  have hbKeep (r : Fin 64) (hr : r.val < 20) : b.regs r = x.regs r :=
    (hbFrame r (childInterpolationBank_outside r hr)).trans (haInput.regs r hr)
  have hbMemory (addr : ℕ) (hf : addr < x.regs 15 ∨ x.regs 17 + (x.regs 19 + 1) ≤ addr) :
      b.mem addr = x.mem addr := by
    apply Eq.trans (hbMem addr ?_) (congrFun haInput.memory addr)
    rw [hq0, hq37]
    omega
  have hbWorkspace (addr : ℕ) (h0 : x.regs 0 ≤ addr) (h1 : addr < x.regs 0 + x.regs 1) :
      b.mem addr = x.mem addr := by
    have h : x.regs 0 + x.regs 1 ≤ x.regs 15 ∨
        x.regs 17 + (x.regs 19 + 1) ≤ x.regs 0 := hReady.workspaceFrame
    exact hbMemory addr (by omega)
  have hspanRow (i : ℕ) (hi : i < 5) :
      x.regs 0 ≤ x.regs 13 + i ∧ x.regs 13 + i < x.regs 0 + x.regs 1 := by
    rw [hxCursor]
    have := k.isLt
    omega
  obtain ⟨c, hc, hcInput⟩ := activeEvaluationSetup_exec_bounded
    (L := L) (current := finsetPositionMask current) (subset := finsetPositionMask subset) b hReady.degree
    ((hbKeep 8 (by decide)).trans hx8) hbSourceDeg
    (by rw [hbKeep 13 (by decide), hbWorkspace _ (hspanRow 1 (by decide)).1 (hspanRow 1 (by decide)).2]
        exact hcurrentWord)
    (by rw [hbKeep 13 (by decide), hbWorkspace _ (hspanRow 3 (by decide)).1 (hspanRow 3 (by decide)).2]
        exact hsubsetWord)
    (by rw [hbKeep 13 (by decide)]; exact hpointAddr.of_le (by omega))
    (by have h := (hspanRow 3 (by decide)).2; rw [hbKeep 13 (by decide)]; omega)
  let α : GaloisField 2 m := ∑ p : current, if p.val ∈ subset then 0 else loweringBasis current hm p
  let eval := evaluatePowerBasis (galoisBasis m hm) point.val (α ^ (2 ^ m - 1 - 2 ^ (j + 1)))
  obtain ⟨d, hd, ⟨hd29, hdMem⟩, hdFrame⟩ :=
    ExecWithin.rename_post activeEvaluationBank_injective
      (loweringPowerValueCode_exec (c.comap activeEvaluationBank) current subset hm hReady.degree
        hmW hReady.width point.val hcInput.width hcInput.currentMask hcInput.subsetMask hcInput.sourceDeg
        (hcInput.sourceMod.trans hbSourceMod) (hcInput.pointWord.trans hbPoint)
        (hcInput.targetMod.trans hbMod) (hcInput.targetDeg.trans hbDeg) hcInput.targetStage)
  have hdKeep (r : Fin 64) (hr : r.val < 20) : d.regs r = x.regs r :=
    (hdFrame r (activeEvaluationBank_frame r (Or.inl hr))).trans <|
      (hcInput.regs r (Or.inl hr)).trans (hbKeep r hr)
  have hd59 : d.regs 59 = stageWord (j + 1) weight :=
    (hdFrame 59 (activeEvaluationBank_frame 59 (by decide))).trans
      ((hcInput.regs 59 (by decide)).trans hb59)
  have hd62 : d.regs 62 = stageModulus (j + 1) :=
    (hdFrame 62 (activeEvaluationBank_frame 62 (by decide))).trans (hcInput.savedMod.trans hbMod)
  have hd63 : d.regs 63 = stageFieldDegree (j + 1) :=
    (hdFrame 63 (activeEvaluationBank_frame 63 (by decide))).trans (hcInput.savedDeg.trans hbDeg)
  obtain ⟨y, hy, hy18, hyRegs, hyMem⟩ := activeLoweringFinish_exec hReady.degree d acc weight eval
    ((hdKeep 18 (by decide)).trans hxAcc) hd59 hd29 hd62 hd63
  have hfactor : stageLoweringFactor stage β k = weight * eval := by
    have he := ((hValid.1 k).2 current hmEq hm (trace.current k.succ) hproper subset hsubset node).1
    simpa only [stageLoweringFactor, hChoice, weight, eval, θ, α, trace, current, point, m] using he
  have hyControl (r : Fin 64) (hr : r.val < 18 ∨ r = 19) : y.regs r = x.regs r := by
    have hsmall : r.val < 20 := by rcases hr with hr | rfl <;> omega
    have hne : r ≠ 18 := by
      intro h
      subst r
      exact (by decide : ¬ ((18 : Fin 64).val < 18 ∨ (18 : Fin 64) = 19)) hr
    exact (hyRegs r ⟨hsmall, hne⟩).trans (hdKeep r hsmall)
  have hyFrame (addr : ℕ) (hf : addr < x.regs 15 ∨ x.regs 17 + (x.regs 19 + 1) ≤ addr) :
      y.mem addr = x.mem addr :=
    (congrFun (hyMem.trans (hdMem.trans hcInput.memory)) addr).trans (hbMemory addr hf)
  refine ⟨y, (ha.seq (hb.seq (hc.seq ((ExecBounded.of_execWithin_regOnly (by decide) hd).seq
      (ExecBounded.of_execWithin_regOnly (by decide) hy))))).mono ?_,
    ?_, hyControl, ?_, ?_⟩
  · have hMmax : M ≤ loweringOtherCount (j + 1) (2 * (j + 1) - 1) := by
      unfold M loweringOtherCount
      exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hmMax 1)
    have hInterp := canonicalInterpolationBudget_mono (j + 1) hMmax
    have hPow : loweringPowerValueBudget (j + 1) m (lagrangeWidth (j + 1)) ≤
        loweringPowerValueBudget (j + 1) (2 * (j + 1) - 1) (lagrangeWidth (j + 1)) :=
      loweringPowerValueBudget_mono (j + 1) (lagrangeWidth (j + 1)) hmMax
    change 24 + (canonicalInterpolationBudget (j + 1) M +
      (17 + (loweringPowerValueBudget (j + 1) m (lagrangeWidth (j + 1)) +
      (22 * stageFieldDegree (j + 1) + 13)))) ≤ _
    simp only [activeLoweringBudget]
    omega
  · rwa [hfactor]
  · exact ⟨fun r hr => hyControl r
      (stageWeightKept_active r (stageWeightKept_of_terminalInputRegister hr)), hyFrame⟩
  · refine terminalArithmeticReady_frame hReady (fun r hr => ?_) (fun addr haddr => hyFrame addr haddr)
    exact hyControl (terminalAuxBank r) (stageWeightKept_active _ (stageWeightKept_aux r hr))

theorem activeLoweringCode_correct (W : ℕ) : ActiveLoweringCorrect W activeLoweringCode activeLoweringBudget := by
  intro j stage β k acc x hv hn row hk h8 h9 h13 h18 haddr hspan hwords hready
  obtain ⟨y, hy, h18, hregs, hframe, hyReady⟩ :=
    activeLoweringCode_correct_frame_bounded W (2 ^ W) stage β k acc x hv hn hk h8 h9 h13 h18
      haddr haddr.le hspan hwords ⟨hready, TerminalArithmeticFrontier.of_word hready⟩
  exact ⟨y, hy.toExecWithin, h18, hregs, hframe.workspace hready, hyReady⟩

/-- Uniform terminal functional evaluator on the decoded preorder scratch. -/
def decodedTerminalFunctionalCode : Code Basis.standard 64 :=
  terminalFunctionalCode (terminalChildStepCode (stageLoweringProductCode activeLoweringCode))

/-- The instruction bound for the complete decoded terminal functional evaluator. -/
def decodedTerminalFunctionalBudget (jStar depth : ℕ) : ℕ :=
  terminalFunctionalBudget (terminalChildStepBudget (stageLoweringProductBudget activeLoweringBudget)) jStar depth

/-- Follow the terminal branch and return its multiplier. The only auxiliary input
is the modulus table and the disjoint scratch layout. The returned word represents
the functional of the same frozen trace and terminal index. -/
theorem decodedTerminalFunctionalCode_execBounded {W L jStar : ℕ}
    (depth : ℕ) {stages : TruncationStages jStar depth}
    (hstages : TruncationStages.Valid depth stages)
    (hnodes : TruncationStages.UsesNodes canonicalNodeChoice depth stages)
    (trace : TruncationTrace jStar depth stages)
    (ν : Fin (2 ^ depth)) (ζ : StageField (jStar + depth)) (x : Data 64)
    (hx1 : x.regs 1 = nodeWorkspaceWords jStar depth) (hx2 : x.regs 2 = depth)
    (hx3 : x.regs 3 = ν.val) (hx4 : x.regs 4 = stageWord (jStar + depth) ζ)
    (haddr : Fits W (x.regs 0 + nodeWorkspaceWords jStar depth)) (hcount : Fits W (2 ^ depth))
    (hfrontier : x.regs 0 + nodeWorkspaceWords jStar depth ≤ L)
    (hmodFrontier : x.regs 14 + stageFieldDegree (jStar + depth) < L)
    (hscratchFrontier : x.regs 17 + (x.regs 19 + 1) ≤ L)
    (hwords : HasWorkspaceWords x.mem (x.regs 0) (decodedPathOfTrace depth trace).workspaceWords)
    (hxReady : TerminalArithmeticReady W (jStar + depth) (x.regs 0) (x.regs 1)
      (x.comap terminalAuxBank)) :
    ∃ y, ExecBounded W L decodedTerminalFunctionalCode x y
      (decodedTerminalFunctionalBudget jStar depth) ∧
      y.regs 4 = stageWord jStar (terminalWeightFormula depth trace ν ζ) ∧
      TerminalScratchFrame x y ∧ TerminalArithmeticReady W jStar (y.regs 0) (y.regs 1) (y.comap terminalAuxBank) := by
  have h : terminalBoundedReady W L (jStar + depth) (x.regs 0) (x.regs 1)
      (x.comap terminalAuxBank) := ⟨hxReady, hmodFrontier, hscratchFrontier⟩
  obtain ⟨y, hy, hy4, hyFrame, hyReady⟩ :=
    terminalFunctionalCode_exec_withFrame_bounded
      (terminalChildStepCode_correct_frame_bounded
        (stageLoweringProductCode_correct_frame_bounded (activeLoweringCode_correct_frame_bounded W L)))
    TerminalScratchFrame.of_memory_eq TerminalScratchFrame.trans (terminalBoundedReady_mono W L)
    depth trace (decodedPathOfTrace depth trace)
    (canonicalFunctionalWorkspace depth hstages hnodes trace)
    ν ζ x hx1 hx2 hx3 hx4 haddr hcount hfrontier hwords h
  exact ⟨y, hy, hy4, hyFrame, hyReady.1⟩

theorem decodedTerminalFunctionalCode_exec_frame {W jStar : ℕ}
    (depth : ℕ) {stages : TruncationStages jStar depth}
    (hstages : TruncationStages.Valid depth stages)
    (hnodes : TruncationStages.UsesNodes canonicalNodeChoice depth stages)
    (trace : TruncationTrace jStar depth stages)
    (ν : Fin (2 ^ depth)) (ζ : StageField (jStar + depth)) (x : Data 64)
    (hx1 : x.regs 1 = nodeWorkspaceWords jStar depth) (hx2 : x.regs 2 = depth)
    (hx3 : x.regs 3 = ν.val) (hx4 : x.regs 4 = stageWord (jStar + depth) ζ)
    (haddr : Fits W (x.regs 0 + nodeWorkspaceWords jStar depth)) (hcount : Fits W (2 ^ depth))
    (hwords : HasWorkspaceWords x.mem (x.regs 0) (decodedPathOfTrace depth trace).workspaceWords)
    (hxReady : TerminalArithmeticReady W (jStar + depth) (x.regs 0) (x.regs 1)
      (x.comap terminalAuxBank)) :
    ∃ y, ExecWithin W decodedTerminalFunctionalCode x y
      (decodedTerminalFunctionalBudget jStar depth) ∧
      y.regs 4 = stageWord jStar (terminalWeightFormula depth trace ν ζ) ∧
      TerminalScratchFrame x y ∧ TerminalArithmeticReady W jStar (y.regs 0) (y.regs 1) (y.comap terminalAuxBank) := by
  obtain ⟨y, hy, hy4, hframe, hready⟩ :=
    decodedTerminalFunctionalCode_execBounded depth hstages hnodes trace ν ζ x hx1 hx2 hx3 hx4
      haddr hcount haddr.le hxReady.modAddress hxReady.writeAddress.le hwords hxReady
  exact ⟨y, hy.toExecWithin, hy4, hframe, hready⟩

theorem decodedTerminalFunctionalCode_exec {W jStar : ℕ}
    (depth : ℕ) {stages : TruncationStages jStar depth}
    (hstages : TruncationStages.Valid depth stages)
    (hnodes : TruncationStages.UsesNodes canonicalNodeChoice depth stages)
    (trace : TruncationTrace jStar depth stages)
    (ν : Fin (2 ^ depth)) (ζ : StageField (jStar + depth)) (x : Data 64)
    (hx1 : x.regs 1 = nodeWorkspaceWords jStar depth) (hx2 : x.regs 2 = depth)
    (hx3 : x.regs 3 = ν.val) (hx4 : x.regs 4 = stageWord (jStar + depth) ζ)
    (haddr : Fits W (x.regs 0 + nodeWorkspaceWords jStar depth)) (hcount : Fits W (2 ^ depth))
    (hwords : HasWorkspaceWords x.mem (x.regs 0) (decodedPathOfTrace depth trace).workspaceWords)
    (hxReady : TerminalArithmeticReady W (jStar + depth) (x.regs 0) (x.regs 1)
      (x.comap terminalAuxBank)) :
    ∃ y ζTerminal, ExecWithin W decodedTerminalFunctionalCode x y
      (decodedTerminalFunctionalBudget jStar depth) ∧
      y.regs 4 = stageWord jStar ζTerminal ∧
      (stageProjection jStar).comp (LinearMap.mulLeft F2 ζTerminal) =
        (TruncationTrace.terminalFactors depth trace ν).1
          ((stageProjection (jStar + depth)).comp (LinearMap.mulLeft F2 ζ)) ∧
      TerminalArithmeticReady W jStar (y.regs 0) (y.regs 1) (y.comap terminalAuxBank) := by
  obtain ⟨y, hy, hy4, _, hready⟩ :=
    decodedTerminalFunctionalCode_exec_frame
      depth hstages hnodes trace ν ζ x hx1 hx2 hx3 hx4 haddr hcount hwords hxReady
  exact ⟨y, terminalWeightFormula depth trace ν ζ, hy, hy4,
    terminalWeightFormula_eq depth hstages trace ν ζ, hready⟩


/-- Capacity sufficient for every canonical other-node row at or below the top
stage. The two other scratch rows each require one additional cell. -/
def terminalArithmeticCapacity (top : ℕ) : ℕ := 4 * (top + 1) * 2 ^ top

theorem childOtherCount_le_capacity {j top : ℕ} (hj : j < top) :
    childOtherCount j ≤ terminalArithmeticCapacity top := by
  unfold childOtherCount
  have hd : stageFieldDegree (j + 1) - 1 ≤ 4 * (top + 1) := by
    unfold stageFieldDegree
    omega
  have hp : 2 ^ j ≤ 2 ^ top := Nat.pow_le_pow_right two_pos hj.le
  calc
    _ ≤ 2 ^ top * (4 * (top + 1)) := Nat.mul_le_mul hp hd
    _ = terminalArithmeticCapacity top := by simp only [terminalArithmeticCapacity, Nat.mul_comm]

theorem loweringOtherCount_le_capacity {j top ℓ : ℕ} (hj : j ≤ top) (hℓ : ℓ ≤ 2 * j - 1) :
    loweringNodeCount j ℓ - 1 ≤ terminalArithmeticCapacity top := by
  rw [← loweringOtherCount_succ, Nat.add_sub_cancel]
  unfold loweringOtherCount
  have hpow : 2 ^ j ≤ 2 ^ top := Nat.pow_le_pow_right two_pos hj
  have hpos : 0 < 2 ^ top := Nat.two_pow_pos _
  have hu : 2 ^ j + 1 ≤ 2 * 2 ^ top := by omega
  have hv : ℓ - 1 ≤ 2 * (top + 1) := by omega
  calc
    _ ≤ (2 * 2 ^ top) * (2 * (top + 1)) := Nat.mul_le_mul hu hv
    _ = terminalArithmeticCapacity top := by unfold terminalArithmeticCapacity; ring

/-- The interpolation row and dot product are quadratic in the number of nodes.
The one inversion contributes a separate quadratic term in the field degree. -/
theorem canonicalInterpolationBudget_le (j M : ℕ) :
    canonicalInterpolationBudget j M ≤
      43 * (M + 1) ^ 2 * stageFieldDegree j + 30 * (stageFieldDegree j) ^ 2 := by
  let d := stageFieldDegree j
  have hd : 4 ≤ d := by unfold d stageFieldDegree; omega
  have hRow : lagrangeRowBudget j M ≤ 18 * (M + 1) ^ 2 * d := lagrangeRowBudget_le j M
  have hRecip : (22 * d + 26) * d + 10 ≤ 30 * d ^ 2 := by
    have hm := Nat.mul_le_mul_right d hd
    nlinarith
  have hOther :
      (8 * M + 4) + 3 + (11 * (M + 1) + 5) + 1 + (M * (11 * d + 15) + 5) +
        2 + (9 * (M + 1) + 5) + (11 * d + 6) ≤ 25 * (M + 1) * d := by
    have hm := Nat.mul_le_mul_right (M + 1) hd
    nlinarith
  have hSquare : (M + 1) * d ≤ (M + 1) ^ 2 * d :=
    Nat.mul_le_mul_right d (Nat.le_self_pow (by decide) (M + 1))
  simp only [canonicalInterpolationBudget, interpolationWeightBudget, ← show d = stageFieldDegree j from rfl]
  nlinarith

/-- A uniform bound on the per-node budget gives a bound linear in branch depth.
The extra five instructions initialize and exit the traversal loop. -/
theorem decodedTerminalFunctionalBudget_le {jStar depth B : ℕ}
    (hB : ∀ j < jStar + depth,
      terminalChildStepBudget (stageLoweringProductBudget activeLoweringBudget) j + 19 ≤ B) :
    decodedTerminalFunctionalBudget jStar depth ≤ depth * B + 5 := by
  have hloop : terminalLoopBudget
      (terminalChildStepBudget (stageLoweringProductBudget activeLoweringBudget)) jStar depth ≤
      depth * B + 2 := by
    induction depth with
    | zero => simp [terminalLoopBudget]
    | succ d ih =>
      have hsmall (j : ℕ) (hj : j < jStar + d) :
          terminalChildStepBudget (stageLoweringProductBudget activeLoweringBudget) j + 19 ≤ B :=
        hB j (by omega)
      have hd := hB (jStar + d) (by omega)
      rw [terminalLoopBudget, Nat.succ_mul]
      have htail := ih hsmall
      omega
  unfold decodedTerminalFunctionalBudget terminalFunctionalBudget
  omega

/-- Single-exponential capacity for the arithmetic scratch at the top stage. -/
theorem terminalArithmeticCapacity_le_pow (top : ℕ) :
    terminalArithmeticCapacity top ≤ 2 ^ (4 * (top + 1)) := by
  let B := 2 ^ (top + 1)
  have hB : 2 ≤ B := by change 2 ^ 1 ≤ 2 ^ (_ + 1); exact Nat.pow_le_pow_right two_pos (by omega)
  have ht : top + 1 ≤ B := (Nat.lt_two_pow_self (n := top + 1)).le
  have hp : 2 ^ top ≤ B := Nat.pow_le_pow_right two_pos (by omega)
  have hs : 4 ≤ B ^ 2 := Nat.pow_le_pow_left hB 2
  calc
    terminalArithmeticCapacity top ≤ 4 * B ^ 2 := by
      unfold terminalArithmeticCapacity
      simpa only [pow_two, Nat.mul_assoc] using Nat.mul_le_mul_left 4 (Nat.mul_le_mul ht hp)
    _ ≤ B ^ 4 := by
      rw [show B ^ 4 = B ^ 2 * B ^ 2 by ring]
      exact Nat.mul_le_mul_right _ hs
    _ = _ := by unfold B; rw [← pow_mul, Nat.mul_comm]

/-- The terminal evaluator has a single-exponential instruction bound in the top stage. -/
theorem decodedTerminalFunctionalBudget_le_pow (jStar depth : ℕ) :
    decodedTerminalFunctionalBudget jStar depth ≤ 2 ^ (23 * (jStar + depth + 1)) := by
  let top := jStar + depth
  let B := 2 ^ (top + 1)
  have hB : 2 ≤ B := by change 2 ^ 1 ≤ 2 ^ (_ + 1); exact Nat.pow_le_pow_right two_pos (by omega)
  have htop : top + 1 ≤ B := (Nat.lt_two_pow_self (n := top + 1)).le
  have hpow (k : ℕ) (hk : k ≤ top) : 2 ^ k ≤ B :=
    Nat.pow_le_pow_right two_pos (by omega)
  have hmono (a b : ℕ) (ha : a ≤ b) : B ^ a ≤ B ^ b :=
    Nat.pow_le_pow_right (by omega) ha
  have hlin : B ≤ B ^ 2 := by simpa only [pow_one] using hmono 1 2 (by decide)
  have hquad : B ^ 2 ≤ B ^ 5 := hmono 2 5 (by decide)
  have h5 : 1 ≤ B ^ 5 := by simpa only [pow_zero] using hmono 0 5 (by decide)
  have h6 : 1 ≤ B ^ 6 := by simpa only [pow_zero] using hmono 0 6 (by decide)
  have h7 : 1 ≤ B ^ 7 := by simpa only [pow_zero] using hmono 0 7 (by decide)
  have hcap : terminalArithmeticCapacity top ≤ 4 * B ^ 2 := by
    unfold terminalArithmeticCapacity
    simpa only [pow_two, Nat.mul_assoc] using
      Nat.mul_le_mul_left 4 (Nat.mul_le_mul htop (hpow top le_rfl))
  have hinterp {k M : ℕ} (hk : k ≤ top) (hM : M ≤ terminalArithmeticCapacity top) :
      canonicalInterpolationBudget k M ≤ 12000 * B ^ 5 := by
    have hd : stageFieldDegree k ≤ 4 * B := by unfold stageFieldDegree; omega
    have hM' : M + 1 ≤ 8 * B ^ 2 := by
      have hMcap := hM.trans hcap
      omega
    calc
      _ ≤ 43 * (M + 1) ^ 2 * stageFieldDegree k + 30 * (stageFieldDegree k) ^ 2 :=
        canonicalInterpolationBudget_le k M
      _ ≤ 43 * (8 * B ^ 2) ^ 2 * (4 * B) + 30 * (4 * B) ^ 2 :=
        Nat.add_le_add
          (Nat.mul_le_mul (Nat.mul_le_mul_left 43 (Nat.pow_le_pow_left hM' 2)) hd)
          (Nat.mul_le_mul_left 30 (Nat.pow_le_pow_left hd 2))
      _ = 11008 * B ^ 5 + 480 * B ^ 2 := by ring
      _ ≤ 12000 * B ^ 5 := by omega
  have hstep (j : ℕ) (hj : j < jStar + depth) :
      terminalChildStepBudget (stageLoweringProductBudget activeLoweringBudget) j + 19 ≤ 30000 * B ^ 6 := by
    have hj' : j + 1 ≤ top := by exact hj
    let m := 2 * (j + 1) - 1
    have hm : m ≤ 2 * B := by unfold m; omega
    have hd : stageFieldDegree (j + 1) ≤ 4 * B := by unfold stageFieldDegree; omega
    have hw : lagrangeWidth (j + 1) ≤ B := by
      unfold lagrangeWidth
      exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right two_pos (by omega))
    have hM : loweringOtherCount (j + 1) m ≤ terminalArithmeticCapacity top := by
      rw [← show loweringNodeCount (j + 1) m - 1 = loweringOtherCount (j + 1) m by rw [← loweringOtherCount_succ, Nat.add_sub_cancel]]
      exact loweringOtherCount_le_capacity hj' le_rfl
    have hA := hinterp hj' hM
    have hC := hinterp hj.le (childOtherCount_le_capacity hj)
    have hP : loweringPowerValueBudget (j + 1) m (lagrangeWidth (j + 1)) ≤ 300 * B ^ 2 := by
      unfold loweringPowerValueBudget
      calc
        _ ≤ (13 * B + 7) + 6 + ((22 * (2 * B) + 26) * (2 * B) + 5) +
            ((2 * B) * (11 * (4 * B) + 14) + 6) := by
          have hterm1 : 13 * lagrangeWidth (j + 1) + 7 + 6 ≤ 13 * B + 7 + 6 := by omega
          have hterm2 := Nat.mul_le_mul (show 22 * m + 26 ≤ 22 * (2 * B) + 26 by omega) hm
          have hterm3 := Nat.mul_le_mul hm (show 11 * stageFieldDegree (j + 1) + 14 ≤ 11 * (4 * B) + 14 by omega)
          omega
        _ = 176 * B ^ 2 + 93 * B + 24 := by ring
        _ ≤ _ := by omega
    have hactive : activeLoweringBudget j + 10 ≤ 13000 * B ^ 5 := by
      change 24 + canonicalInterpolationBudget (j + 1) (loweringOtherCount (j + 1) m) + 17 +
        loweringPowerValueBudget (j + 1) m (lagrangeWidth (j + 1)) +
        (22 * stageFieldDegree (j + 1) + 13) + 10 ≤ _
      have hB' := hlin.trans hquad
      omega
    have hjB : j ≤ B := by omega
    have hprod : j * (activeLoweringBudget j + 10) ≤ 13000 * B ^ 6 := by
      calc
        _ ≤ B * (13000 * B ^ 5) := Nat.mul_le_mul hjB hactive
        _ = _ := by ring
    have h56 : B ^ 5 ≤ B ^ 6 := hmono 5 6 (by decide)
    have hB' := hlin.trans (hquad.trans h56)
    unfold terminalChildStepBudget stageLoweringProductBudget
    omega
  have hdepth : depth ≤ B := by omega
  calc
    _ ≤ depth * (30000 * B ^ 6) + 5 := decodedTerminalFunctionalBudget_le hstep
    _ ≤ B * (30000 * B ^ 6) + 5 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hdepth) _
    _ = 30000 * B ^ 7 + 5 := by ring
    _ ≤ 40000 * B ^ 7 := by omega
    _ ≤ B ^ 23 := by
      have hlarge : 40000 ≤ B ^ 16 := (by decide : 40000 ≤ 2 ^ 16).trans (Nat.pow_le_pow_left hB 16)
      rw [show 23 = 16 + 7 by decide, pow_add]
      exact Nat.mul_le_mul_right _ hlarge
    _ = _ := by unfold B top; rw [← pow_mul, Nat.mul_comm]

end DesignPIR.Lib.SummariesAlt
