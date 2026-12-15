import DesignPIR.Lib.TreeBuild.ClientContractNode
import DesignPIR.Lib.TreeClient.Traversal
import CslibFrontier.Computability.WordRAM.BoundedExec

/-! Register bounds for the width-independent tree client routines. A successful arithmetic
instruction checks that its result fits. A memory load leaves the new register unconstrained. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM TreeClient TreeBuild

private def RegistersFit (w : ℕ) {r : ℕ} (R : Finset (Fin r)) (x : Data r) : Prop :=
  ∀ i ∈ R, Fits w (x.regs i)

private def AddressFlow {r : ℕ} (c : Code Basis.standard r) (before after : Finset (Fin r)) : Prop :=
  ∀ {w W L m : ℕ} {x y : Data r}, w ≤ W → 2 ^ w ≤ L →
    ¬ c.ReadsWidth → Exec w c x y m → RegistersFit w before x →
    ExecBoundedExact W L c x y m ∧ RegistersFit w after y

private theorem AddressFlow.seq {r : ℕ} {p q : Code Basis.standard r}
    {before middle after : Finset (Fin r)}
    (hp : AddressFlow p before middle) (hq : AddressFlow q middle after) :
    AddressFlow (.seq p q) before after := by
  intro w W L m x y hW hL hWidth h hIn
  have hWidths : ¬ p.ReadsWidth ∧ ¬ q.ReadsWidth := not_or.mp hWidth
  cases h with
  | seq h₁ h₂ =>
    obtain ⟨h₁, hMid⟩ := hp hW hL hWidths.1 h₁ hIn
    obtain ⟨h₂, hOut⟩ := hq hW hL hWidths.2 h₂ hMid
    exact ⟨h₁.seq h₂, hOut⟩

private theorem AddressFlow.branch {r : ℕ} {pos neg : Code Basis.standard r} {c : Cond r}
    {P Q R : Finset (Fin r)} (hpos : AddressFlow pos P R) (hneg : AddressFlow neg Q R) :
    AddressFlow (.branch c pos neg) (P ∪ Q) R := by
  intro w W L m x y hW hL hWidth h hIn
  have hWidths : ¬ pos.ReadsWidth ∧ ¬ neg.ReadsWidth := not_or.mp hWidth
  cases h with
  | branch_pos hCond h =>
    obtain ⟨hExec, hOut⟩ := hpos hW hL hWidths.1 h (fun i hi => hIn i (Finset.mem_union_left _ hi))
    exact ⟨.branch_pos hCond hExec, hOut⟩
  | branch_neg hCond h =>
    obtain ⟨hExec, hOut⟩ := hneg hW hL hWidths.2 h (fun i hi => hIn i (Finset.mem_union_right _ hi))
    exact ⟨.branch_neg hCond hExec, hOut⟩

private theorem AddressFlow.loop {r : ℕ} {body : Code Basis.standard r} {c : Cond r}
    {P Q R : Finset (Fin r)} (hbody : AddressFlow body Q P) (hQP : Q ⊆ P) (hRP : R ⊆ P) :
    AddressFlow (.loop c body) P R := by
  intro w W L steps x y hW hL hWidth he hIn
  have run : ∀ {steps : ℕ} {x y : Data r}, Exec w (.loop c body) x y steps →
      RegistersFit w P x → ExecBoundedExact W L (.loop c body) x y steps ∧ RegistersFit w P y := by
    intro steps
    induction steps using Nat.strong_induction_on with
    | ind steps ih =>
      intro x y he hIn
      cases he with
      | loop_exit hStop => exact ⟨.loop_exit hStop, hIn⟩
      | loop_iter hGo hIteration hRest =>
        obtain ⟨hBounded, hMid⟩ := hbody hW hL hWidth hIteration (fun i hi => hIn i (hQP hi))
        obtain ⟨hRest, hOut⟩ := ih _ (by omega) hRest hMid
        exact ⟨.loop_iter hGo hBounded hRest, hOut⟩
  obtain ⟨hRun, hOut⟩ := run he hIn
  exact ⟨hRun, fun i hi => hOut i (hRP hi)⟩

private theorem RegistersFit.set {w r : ℕ} {x : Data r} {S : Finset (Fin r)} {d : Fin r}
    {v : ℕ} (hx : RegistersFit w (S.erase d) x) (hv : d ∈ S → Fits w v) :
    RegistersFit w S (x.set d v) := by
  intro i hi
  by_cases hd : i = d
  · subst i
    rw [Data.set_regs_self]
    exact hv hi
  · rw [Data.set_regs_of_ne hd]
    exact hx i (Finset.mem_erase.mpr ⟨hd, hi⟩)

private def instructionInputs {r : ℕ} (o : Op Basis.standard r)
    (output : Finset (Fin r)) : Option (Finset (Fin r)) :=
  match o with
  | .const d _ | .alu _ d _ => some (output.erase d)
  | .copy d s => some (if d ∈ output then insert s (output.erase d) else output)
  | .load d a => if d ∈ output then none else some (insert a output)
  | .store a _ => some (insert a output)

private theorem instruction_flow {r : ℕ} {o : Op Basis.standard r} {P Q : Finset (Fin r)}
    (h : instructionInputs o Q = some P) : AddressFlow (.op o) P Q := by
  intro w W L m x y hW hL hWidth he hIn
  cases he with
  | op he =>
    have heW := Op.eval_mono_width hWidth he hW
    cases o with
    | const d v =>
      simp [instructionInputs] at h
      subst P
      obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp he
      exact ⟨.op trivial heW, hIn.set (fun _ => hv)⟩
    | alu f d is =>
      simp [instructionInputs] at h
      subst P
      cases f with
      | width => exact (hWidth rfl).elim
      | bin f =>
        change x.put w d (f.eval (x.regs (is (0 : Fin 2))) (x.regs (is (1 : Fin 2)))) = some y at he
        obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp he
        exact ⟨.op trivial heW, hIn.set (fun _ => hv)⟩
    | copy d s =>
      change some (x.set d (x.regs s)) = some y at he
      cases he
      simp only [instructionInputs] at h
      by_cases hd : d ∈ Q
      · simp only [hd, ite_true, Option.some.injEq] at h
        subst P
        refine ⟨.op trivial heW, RegistersFit.set ?_ (fun _ => hIn s (Finset.mem_insert_self ..))⟩
        exact fun i hi => hIn i (Finset.mem_insert_of_mem hi)
      · simp only [hd, ite_false, Option.some.injEq] at h
        subst P
        exact ⟨.op trivial heW, RegistersFit.set (fun i hi => hIn i (Finset.mem_erase.mp hi).2)
          (fun h => (hd h).elim)⟩
    | load d a =>
      change some (x.set d (x.mem (x.regs a))) = some y at he
      cases he
      by_cases hd : d ∈ Q
      · simp [instructionInputs, hd] at h
      · simp only [instructionInputs, hd, ite_false, Option.some.injEq] at h
        subst P
        refine ⟨.op ((hIn a (Finset.mem_insert_self ..)).trans_le hL) heW,
          RegistersFit.set (fun i hi => hIn i (Finset.mem_insert_of_mem (Finset.mem_erase.mp hi).2))
            (fun h => (hd h).elim)⟩
    | store a s =>
      change some (x.write (x.regs a) (x.regs s)) = some y at he
      cases he
      simp [instructionInputs] at h
      subst P
      exact ⟨.op ((hIn a (Finset.mem_insert_self ..)).trans_le hL) heW,
        fun i hi => hIn i (Finset.mem_insert_of_mem hi)⟩

private def loopInputs {r : ℕ}
    (step : Finset (Fin r) → Option (Finset (Fin r))) :
    ℕ → Finset (Fin r) → Option (Finset (Fin r))
  | 0, _ => none
  | k + 1, inv => do
    let before ← step inv
    if before ⊆ inv then some inv else loopInputs step k (inv ∪ before)

private theorem loop_inputs_spec {r k : ℕ} {step : Finset (Fin r) → Option (Finset (Fin r))}
    {P Q : Finset (Fin r)} (h : loopInputs step k Q = some P) :
    Q ⊆ P ∧ ∃ R, step P = some R ∧ R ⊆ P := by
  induction k generalizing Q with
  | zero => simp [loopInputs] at h
  | succ k ih =>
    unfold loopInputs at h
    obtain ⟨R, hR, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i hSub
      cases h
      exact ⟨Finset.Subset.refl _, R, hR, hSub⟩
    · obtain ⟨hSub, h⟩ := ih h
      exact ⟨Finset.Subset.trans Finset.subset_union_left hSub, h⟩

private def codeInputs {r : ℕ} :
    Code Basis.standard r → Finset (Fin r) → Option (Finset (Fin r))
  | .op o, after => instructionInputs o after
  | .seq first second, after => do
    let middle ← codeInputs second after
    codeInputs first middle
  | .branch _ pos neg, after => do
    let beforePos ← codeInputs pos after
    let beforeNeg ← codeInputs neg after
    some (beforePos ∪ beforeNeg)
  | .loop _ body, after => loopInputs (codeInputs body) (r + 1) after
  | .rand _ _, _ => none

private theorem code_flow {r : ℕ} {c : Code Basis.standard r} {P Q : Finset (Fin r)}
    (h : codeInputs c Q = some P) : AddressFlow c P Q := by
  induction c generalizing P Q with
  | op o => exact instruction_flow h
  | seq first second ih₁ ih₂ =>
    obtain ⟨mid, hm, hP⟩ := Option.bind_eq_some_iff.mp h
    exact AddressFlow.seq (ih₁ hP) (ih₂ hm)
  | branch cond pos neg ihPos ihNeg =>
    unfold codeInputs at h
    obtain ⟨Ppos, hPos, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨Pneg, hNeg, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact AddressFlow.branch (ihPos hPos) (ihNeg hNeg)
  | loop cond body ih =>
    obtain ⟨hQ, R, hR, hSub⟩ := loop_inputs_spec h
    exact AddressFlow.loop (ih hR) hSub hQ
  | rand dst src => simp [codeInputs] at h


private def targetRegisters : Finset (Fin 36) := {29}

private theorem split_target_flow (offset level leftOffset rightOffset : ℕ) :
    AddressFlow (splitTargetCode offset level leftOffset rightOffset)
      targetRegisters targetRegisters := by
  apply code_flow
  rfl

private theorem target_traversal_flow (T : ServerTree) (level offset : ℕ) :
    AddressFlow (traverseTargetsCode T level offset) targetRegisters targetRegisters := by
  induction T generalizing level offset with
  | nil =>
    apply code_flow
    rfl
  | node label left right ihL ihR =>
    exact AddressFlow.seq (split_target_flow _ _ _ _) (AddressFlow.seq (ihL _ _) (ihR _ _))

private theorem contract_node_flow (offset level leftOffset rightOffset : ℕ) :
    AddressFlow (contractNodeCode offset level leftOffset rightOffset)
      targetRegisters targetRegisters := by
  apply code_flow
  rfl

private theorem split_target_width_independent (offset level leftOffset rightOffset : ℕ) :
    ¬ (splitTargetCode offset level leftOffset rightOffset).ReadsWidth := by
  change ¬ (splitTargetCode 0 0 0 0).ReadsWidth
  decide

private theorem target_traversal_width_independent (T : ServerTree) (level offset : ℕ) :
    ¬ (traverseTargetsCode T level offset).ReadsWidth := by
  induction T generalizing level offset with
  | nil =>
    change ¬(Code.op (.copy (B := Basis.standard) (26 : Fin 36) 26)).ReadsWidth
    decide
  | node label left right ihL ihR =>
    exact not_or.mpr ⟨split_target_width_independent _ _ _ _,
      not_or.mpr ⟨ihL _ _, ihR _ _⟩⟩

private theorem contract_node_width_independent (offset level leftOffset rightOffset : ℕ) :
    ¬ (contractNodeCode offset level leftOffset rightOffset).ReadsWidth := by
  change ¬ (contractNodeCode 0 0 0 0).ReadsWidth
  decide

private theorem address_width {W L endAddr : ℕ} (hL : 2 ≤ L) (hLW : L ≤ 2 ^ W)
    (hSlack : 2 * endAddr ≤ L) :
    0 < L.log2 ∧ L.log2 ≤ W ∧ 2 ^ L.log2 ≤ L ∧ Fits L.log2 endAddr := by
  have hPos : L ≠ 0 := by omega
  have hPow := Nat.log2_self_le hPos
  have hNext := Nat.lt_log2_self (n := L)
  rw [Nat.pow_succ] at hNext
  exact ⟨(Nat.le_log2 hPos).mpr (by simpa using hL : 2 ^ 1 ≤ L),
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hPow.trans hLW), hPow,
    by unfold Fits; omega⟩

private theorem AddressFlow.within {W L w T : ℕ} {c : Code Basis.standard 36} {x y : Data 36}
    (hFlow : AddressFlow c targetRegisters targetRegisters) (hWidth : ¬ c.ReadsWidth)
    (hW : w ≤ W) (hL : 2 ^ w ≤ L) (hFit : Fits w (x.regs 29))
    (h : ExecWithin w c x y T) : ExecBounded W L c x y T := by
  obtain ⟨m, hm, he⟩ := h
  have hRegs : RegistersFit w targetRegisters x := by
    intro i hi
    have hi' : i = 29 := Finset.mem_singleton.mp hi
    exact hi'.symm ▸ hFit
  exact ⟨m, hm, (hFlow hW hL hWidth he hRegs).1⟩

theorem traverse_targets_execBounded {W L J jStar level offset floor : ℕ} (T : ServerTree)
    (target : Bits (targetLength J jStar level)) (seed : Bits (seedLength J jStar T level))
    (x : Data 36) (hL : 2 ≤ L) (hLW : L ≤ 2 ^ W)
    (hDesc : x.regs 27 + (offset + descriptorCount T) ≤ floor)
    (hTable : x.regs 26 + 7 * (level + T.height) ≤ x.regs 27)
    (hLevels : ClientLevelsAt J jStar level (level + T.height) (x.regs 26) x.mem)
    (hTarget : TargetAt (x.regs 27 + offset) floor (x.regs 29) x.mem target)
    (hSeedLo : floor ≤ x.regs 28) (hSeedHi : x.regs 28 + seedLength J jStar T level ≤ x.regs 29)
    (hSeed : BitsAt (x.regs 28) x.mem seed)
    (hSlack : 2 * (x.regs 29 + traverseTargetsSpace J jStar T level) ≤ L) :
    ∃ y, ExecBounded W L (traverseTargetsCode T level offset) x y (traverseTargetsTime J jStar T level) ∧
      y.regs 26 = x.regs 26 ∧ y.regs 27 = x.regs 27 ∧
      y.regs 28 = x.regs 28 + seedLength J jStar T level ∧
      y.regs 29 = x.regs 29 + traverseTargetsSpace J jStar T level ∧
      TargetSubtreeAt J jStar T level (x.regs 27 + offset) floor (y.regs 29) y.mem target seed ∧
      (∀ addr < x.regs 29, addr ≤ x.regs 27 + offset ∨
        x.regs 27 + (offset + descriptorCount T) ≤ addr → y.mem addr = x.mem addr) ∧
      ∀ i, 30 ≤ i.val → y.regs i = x.regs i := by
  obtain ⟨hw, hwW, hwL, hFit⟩ := address_width hL hLW hSlack
  obtain ⟨y, he, hPost⟩ := traverseTargetsCode_execWithin T target seed x hw
    hDesc hTable hLevels hTarget hSeedLo hSeedHi hSeed hFit
  exact ⟨y, AddressFlow.within (target_traversal_flow T level offset)
    (target_traversal_width_independent T level offset) hwW hwL
    (hFit.of_le (Nat.le_add_right ..)) he, hPost⟩

theorem contract_node_execBounded {W L J jStar level offset leftOffset rightOffset
    targetBase leftBase rightBase : ℕ}
    (target : Bits (targetLength J jStar level))
    (left right : Bits (outputCount J jStar (level + 1)))
    (x : Data 36) (hL : 2 ≤ L) (hLW : L ≤ 2 ^ W)
    (hLevel : x.regs 26 + (7 * level + 3) < x.regs 29)
    (hTargetSlot : x.regs 27 + offset < x.regs 29)
    (hParentSlot : x.regs 31 + offset < x.regs 29)
    (hLeftSlot : x.regs 31 + leftOffset < x.regs 29)
    (hRightSlot : x.regs 31 + rightOffset < x.regs 29)
    (hTargetPtr : x.mem (x.regs 27 + offset) = targetBase)
    (hLeftPtr : x.mem (x.regs 31 + leftOffset) = leftBase)
    (hRightPtr : x.mem (x.regs 31 + rightOffset) = rightBase)
    (hN : x.mem (x.regs 26 + 7 * level) = targetLength J jStar level)
    (hA : x.mem (x.regs 26 + (7 * level + 3)) = answerWeightCount J jStar level)
    (hR : x.mem (x.regs 26 + (7 * level + 1)) = outputCount J jStar level)
    (hTargetSep : targetBase + targetLength J jStar level ≤ x.regs 29)
    (hLeftSep : leftBase + outputCount J jStar (level + 1) ≤ x.regs 29)
    (hRightSep : rightBase + outputCount J jStar (level + 1) ≤ x.regs 29)
    (hSlack : 2 * (x.regs 29 + contractNodeSpace J jStar level) ≤ L)
    (hTarget : BitsAt targetBase x.mem target)
    (hLeft : BitsAt leftBase x.mem left) (hRight : BitsAt rightBase x.mem right) :
    ∃ y, ExecBounded W L (contractNodeCode offset level leftOffset rightOffset) x y
        (contractNodeTime J jStar level) ∧
      y.regs 29 = x.regs 29 + contractNodeSpace J jStar level ∧
      y.mem (x.regs 31 + offset) = x.regs 29 + (2 * answerWeightCount J jStar level + 2) ∧
      BitsAt (x.regs 29 + (2 * answerWeightCount J jStar level + 2)) y.mem
        (contractAnswers (monomialTable (selectorDegree jStar level) (J - level * jStar) target)
          left right) ∧
      (∀ addr < x.regs 29, addr ≠ x.regs 31 + offset → y.mem addr = x.mem addr) ∧
      ∀ i, 26 ≤ i.val → i ≠ 29 → y.regs i = x.regs i := by
  obtain ⟨hw, hwW, hwL, hFit⟩ := address_width hL hLW hSlack
  obtain ⟨y, he, hPost⟩ := contractNodeCode_execWithin target left right x hw
    hLevel hTargetSlot hParentSlot hLeftSlot hRightSlot hTargetPtr hLeftPtr hRightPtr hN hA hR
    hTargetSep hLeftSep hRightSep hFit hTarget hLeft hRight
  exact ⟨y, AddressFlow.within (contract_node_flow offset level leftOffset rightOffset)
    (contract_node_width_independent offset level leftOffset rightOffset) hwW hwL
    (hFit.of_le (Nat.le_add_right ..)) he, hPost⟩

end DesignPIR.Lib.RTreeTime
