import DesignPIR.Lib.SummariesAlt.FieldSelectorProducts
import DesignPIR.Lib.SummariesAlt.UnionRankGrid
import DesignPIR.Lib.TreeBuild.Coordinates
import DesignPIR.Lib.TreeClient.ColexOrder
import DesignPIR.Lib.TreeTasks.Child

/-! Write one nonroot selector's binary coefficient row from its prepared terminal term rows. -/

namespace DesignPIR.Lib.SummariesAlt

open Cslib.WordRAM DesignPIR.Lib.Tables Finset RamKit

section Coefficients

variable {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
  {D e j jStar : ℕ} {labels : TruncationLabels j jStar}

/-- Target coordinates of the masked child. -/
abbrev SelectorTarget (X : Type) (e j : ℕ) := MaskCoordinate X e (lagrangeQueryCap j)

private noncomputable def summaryEntryLinear (layout : BlockSummaryLayout Alphabet jStar)
    (σ : Fin (lagrangeWidth jStar) → Alphabet) (u : Finset (Fin (lagrangeWidth jStar))) :
    Bits (summaryLength jStar (Fintype.card Alphabet)) →ₗ[F2] StageField jStar :=
  if hu : u ∈ lagrangeQueryDictionary jStar then
    (stageFieldBasis jStar).equivFun.symm.toLinearMap ∘ₗ
      LinearMap.pi (fun i => LinearMap.proj (layout (⟨⟨u, hu⟩, fun r => σ r⟩, i)))
  else 0

private theorem summaryEntryLinear_apply (layout : BlockSummaryLayout Alphabet jStar)
    (σ : Fin (lagrangeWidth jStar) → Alphabet) (u : Finset (Fin (lagrangeWidth jStar)))
    (h : Bits (summaryLength jStar (Fintype.card Alphabet))) :
    summaryEntryLinear layout σ u h = layout.entries h σ u := by
  by_cases hu : u ∈ lagrangeQueryDictionary jStar
  · simp [summaryEntryLinear, BlockSummaryLayout.entries, BlockSummaryLayout.read, hu]
  · simp [summaryEntryLinear, BlockSummaryLayout.entries, hu]

open Classical in
/-- Each terminal entry is a linear form in the masked-child target. -/
noncomputable def maskedSelectorEntryLinear (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (S : BlockSummaryFamily Alphabet labels)
    (layout : BlockSummaryLayout Alphabet jStar) (κ : I) (p : TabulationPair Alphabet labels)
    (ν : Fin (truncationBlocks j jStar)) (σ : Fin (lagrangeWidth jStar) → Alphabet)
    (u : Finset (Fin (lagrangeWidth jStar))) : (SelectorTarget X e j → F2) →ₗ[F2] StageField jStar :=
  (summaryEntryLinear layout σ u).comp ((S p ν).summarize.comp
    (TreeTasks.maskedTableLinear task hD diamond (lagrangeQueryDictionary j) κ))

open Classical in
/-- The linear form reads the same entry as the frozen summary construction. -/
theorem maskedSelectorEntryLinear_apply (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (S : BlockSummaryFamily Alphabet labels)
    (layout : BlockSummaryLayout Alphabet jStar) (κ : I) (p : TabulationPair Alphabet labels)
    (ν : Fin (truncationBlocks j jStar)) (σ : Fin (lagrangeWidth jStar) → Alphabet)
    (u : Finset (Fin (lagrangeWidth jStar))) (x : SelectorTarget X e j → F2) :
    maskedSelectorEntryLinear task hD diamond S layout κ p ν σ u x =
      layout.entries ((S p ν).summarize (task.maskedTable hD diamond (lagrangeQueryDictionary j) κ x)) σ u := by
  exact summaryEntryLinear_apply layout σ u _

/-- The ordinal of a capped coordinate in the canonical colex dictionary. -/
noncomputable def selectorOrdinal {Y : Type} {N : ℕ} (position : Y ≃ Fin N) (k : ℕ) :
    MaskCoordinate Y 1 k ≃ Fin (TreeClient.maskLength N k) :=
  (TreeBuild.maskCoord position 1 k).trans (finCongr (by rw [one_mul]))

/-- The monomial dictionary associated with the canonical colex mask coordinates. -/
noncomputable def selectorDictionary {Y : Type} {N : ℕ} (position : Y ≃ Fin N) (k : ℕ) :
    Fin (TreeClient.maskLength N k) ↪ Finset Y :=
  (selectorOrdinal position k).symm.toEmbedding.trans (Function.Embedding.subtype _)

@[simp] theorem selectorDictionary_at {Y : Type} {N : ℕ} (position : Y ≃ Fin N) (k : ℕ)
    (s : MaskCoordinate Y 1 k) : selectorDictionary position k (selectorOrdinal position k s) = s.val := by
  exact congrArg Subtype.val ((selectorOrdinal position k).symm_apply_apply s)

/-- The empty coordinate occupies word zero in the colex row. -/
@[simp] theorem selectorOrdinal_empty_val {Y : Type} {N k : ℕ} (position : Y ≃ Fin N) :
    (selectorOrdinal position k ⟨∅, by simp⟩).val = 0 := by
  change (TreeClient.maskCoord N 1 k (TreeBuild.renameMask position 1 k ⟨∅, by simp⟩)).val = 0
  rw [show TreeBuild.renameMask position 1 k ⟨∅, by simp⟩ = ⟨∅, by simp⟩ from
    Subtype.ext (by simp [TreeBuild.renameMask])]
  exact TreeClient.maskCoord_empty

/-- At cap one, the word after position `i` is its unit-target coefficient. -/
@[simp] theorem selectorOrdinal_singleton_val {Y : Type} {N : ℕ} (position : Y ≃ Fin N) (u : Y) :
    (selectorOrdinal position 1 ⟨{u}, by simp⟩).val = (position u).val + 1 := by
  change (TreeClient.maskCoord N 1 1 (TreeBuild.renameMask position 1 1 ⟨{u}, by simp⟩)).val = _
  rw [maskCoord_val_eq_rankPositions]
  change rankPositions N 0 (sparsePositions (({u} : Finset Y).map position.toEmbedding)) = _
  rw [Finset.map_singleton]
  have hs : sparsePositions {position u} = [(position u).val] := by
    unfold sparsePositions
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
      exact congrArg Fin.val (Finset.orderEmbOfFin_singleton _ _)
  change rankPositions N 0 (sparsePositions {position u}) = _
  rw [hs]
  simp [rankPositions, Nat.add_comm]

/-- Renaming target coordinates gives exactly the sparse dictionary used by the RAM union grid. -/
theorem selectorDictionary_map {Y : Type} {N k : ℕ} (position : Y ≃ Fin N)
    (i : Fin (TreeClient.maskLength N k)) :
    (selectorDictionary position k i).map position.toEmbedding = sparseMaskDictionary N k i := by
  change (TreeBuild.renameMask position 1 k
    ((selectorOrdinal position k).symm i)).val = _
  unfold selectorOrdinal
  simp only [Equiv.symm_trans_apply, TreeBuild.maskCoord, Equiv.apply_symm_apply]
  rfl

/-- A linear entry uses its unit-target value at each singleton, with zero at the empty set. -/
noncomputable def selectorLinearRow {Y : Type} [DecidableEq Y] {N jStar : ℕ}
    (position : Y ≃ Fin N) (L : (Y → F2) →ₗ[F2] StageField jStar) :
    Fin (TreeClient.maskLength N 1) → StageField jStar := by
  classical
  exact fun t => if h : ∃ u, selectorDictionary position 1 t = {u} then L (Pi.single h.choose 1) else 0

@[simp] theorem selectorLinearRow_empty {Y : Type} [DecidableEq Y] {N jStar : ℕ}
    (position : Y ≃ Fin N) (L : (Y → F2) →ₗ[F2] StageField jStar) :
    selectorLinearRow position L (selectorOrdinal position 1 ⟨∅, by simp⟩) = 0 := by
  classical
  simp [selectorLinearRow, Finset.empty_ne_singleton]

@[simp] theorem selectorLinearRow_singleton {Y : Type} [DecidableEq Y] {N jStar : ℕ}
    (position : Y ≃ Fin N) (L : (Y → F2) →ₗ[F2] StageField jStar) (u : Y) :
    selectorLinearRow position L (selectorOrdinal position 1 ⟨{u}, by simp⟩) = L (Pi.single u 1) := by
  classical
  let t := selectorOrdinal position 1 ⟨{u}, by simp⟩
  have ht : selectorDictionary position 1 t = {u} := selectorDictionary_at position 1 _
  have he : ∃ v, selectorDictionary position 1 t = {v} := ⟨u, ht⟩
  have huv : he.choose = u := by
    exact Finset.singleton_inj.mp (he.choose_spec.symm.trans ht)
  change selectorLinearRow position L t = _
  unfold selectorLinearRow
  rw [dite_eq_left he, huv]

/-- Unit-target values give the whole linear form in the cap-one colex dictionary. -/
theorem selectorLinearRow_expansion {Y : Type} [Fintype Y] [DecidableEq Y] {N jStar : ℕ}
    (position : Y ≃ Fin N) (L : (Y → F2) →ₗ[F2] StageField jStar) (x : Y → F2) :
    L x = ∑ t : Fin (TreeClient.maskLength N 1), cubeMono (selectorDictionary position 1 t) x •
      selectorLinearRow position L t := by
  classical
  let put : Y ↪ Fin (TreeClient.maskLength N 1) :=
    ⟨fun u => selectorOrdinal position 1 ⟨{u}, by simp⟩, by
      intro u v h
      have hs : ({u} : Finset Y) = {v} := congrArg Subtype.val ((selectorOrdinal position 1).injective h)
      exact Finset.singleton_inj.mp hs⟩
  let term t := cubeMono (selectorDictionary position 1 t) x • selectorLinearRow position L t
  have hx : (∑ u : Y, x u • Pi.single u (1 : F2)) = x := by
    simp_rw [← Pi.single_smul, smul_eq_mul, mul_one, univ_sum_single]
  calc
    L x = ∑ u : Y, x u • L (Pi.single u 1) := by
      simp_rw [← map_smul, ← map_sum, hx]
    _ = ∑ t ∈ (univ : Finset Y).map put, term t := by
      rw [sum_map]
      apply sum_congr rfl
      intro u _
      change _ = term (selectorOrdinal position 1 ⟨{u}, by simp⟩)
      simp [term, cubeMono]
    _ = _ := by
      refine sum_subset (subset_univ _) fun t _ ht => ?_
      have hn : ¬ ∃ u, selectorDictionary position 1 t = {u} := by
        rintro ⟨u, hu⟩
        have hi : put u = t := (selectorDictionary position 1).injective
          ((selectorDictionary_at position 1 _).trans hu.symm)
        exact ht (mem_map.mpr ⟨u, mem_univ _, hi⟩)
      unfold term selectorLinearRow
      rw [dite_eq_right hn, smul_zero]

/-- The fixed tower terms with the required terminal answer set. -/
noncomputable abbrev SelectorMatchingTerm (jStar : ℕ) (answer : Finset (Fin (lagrangeWidth jStar))) :=
  ((lagrangeTower jStar).terms.filter (fun m => m.1 = answer))

/-- The field-valued function obtained by multiplying the entries of one matching term. -/
noncomputable def selectorTermFunction {Y : Type} {jStar : ℕ}
    {answer : Finset (Fin (lagrangeWidth jStar))}
    (entry : Finset (Fin (lagrangeWidth jStar)) → (Y → F2) → StageField jStar)
    (m : SelectorMatchingTerm jStar answer) (x : Y → F2) : StageField jStar :=
  ∏ u ∈ m.val.2, entry u x

/-- The coefficient row emitted for a matching term, using the shared capped colex dictionary. -/
noncomputable def selectorTermRow {Y : Type} [DecidableEq Y] {N jStar : ℕ}
    {answer : Finset (Fin (lagrangeWidth jStar))} (position : Y ≃ Fin N)
    (entry : Finset (Fin (lagrangeWidth jStar)) → (Y → F2) → StageField jStar)
    (m : SelectorMatchingTerm jStar answer) (t : Fin (TreeClient.maskLength N (2 ^ jStar))) : StageField jStar :=
  cubeCoeff (selectorTermFunction entry m) (selectorDictionary position (2 ^ jStar) t)

/-- A checked product plan yields the exact term row once its factors are the prepared terminal
entry forms. The plan uses the same dictionary as the final accumulator. -/
theorem selectorTermRow_eq_products {Y : Type} [Fintype Y] [DecidableEq Y] {N jStar A aBase outBase : ℕ}
    {answer : Finset (Fin (lagrangeWidth jStar))} (position : Y ≃ Fin N)
    (entry : Finset (Fin (lagrangeWidth jStar)) → (Y → F2) → StageField jStar)
    (m : SelectorMatchingTerm jStar answer)
    {p : FieldSelectorProductPlan jStar A aBase (TreeClient.maskLength N (2 ^ jStar)) outBase}
    {left : Fin A ↪ Finset Y} {factors : (Y → F2) → StageField jStar}
    (h : p.Ranks left (selectorDictionary position (2 ^ jStar)) factors)
    (initial : Fin A → StageField jStar) (f : (Y → F2) → StageField jStar)
    (hInitial : ∀ x, f x = ∑ i : Fin A, cubeMono (left i) x • initial i)
    (hTerm : ∀ x, f x * factors x = selectorTermFunction entry m x) :
    p.coefficients initial = selectorTermRow position entry m := by
  funext t
  rw [h.coefficient initial f hInitial, selectorTermRow, funext hTerm]

/-- The field coefficients of the terminal polynomial are the sums of its term rows. -/
theorem selectorTermRow_sum {Y : Type} [DecidableEq Y] {N jStar : ℕ}
    {answer : Finset (Fin (lagrangeWidth jStar))} (position : Y ≃ Fin N)
    (entry : Finset (Fin (lagrangeWidth jStar)) → (Y → F2) → StageField jStar)
    (t : Fin (TreeClient.maskLength N (2 ^ jStar))) :
    (∑ m : SelectorMatchingTerm jStar answer, selectorTermRow position entry m t) =
      cubeCoeff (fun x => (lagrangeTower jStar).evalAnswerCoefficient answer (fun u => entry u x))
        (selectorDictionary position (2 ^ jStar) t) := by
  classical
  simp only [selectorTermRow, cubeCoeff]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp only [selectorTermFunction, MLPoly.evalAnswerCoefficient]
  exact Finset.sum_coe_sort (SelectorMatchingTerm jStar answer)
    (fun m => ∏ v ∈ m.2, entry v (ind u))

open Classical in
/-- The exact selector coefficient at each colex rank. Consistent words use the projected
sum of matching term rows and inconsistent words have an identically zero row. -/
theorem maskedChild_cubeCoeff_at (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (hLabels : labels.Valid)
    (S : BlockSummaryFamily Alphabet labels) (layout : BlockSummaryLayout Alphabet jStar)
    (data : TruncationData labels) (κ : I) (p : TabulationPair Alphabet labels)
    (ν : Fin (truncationBlocks j jStar)) (σ : Fin (lagrangeWidth jStar) → Alphabet)
    {N : ℕ} (position : SelectorTarget X e j ≃ Fin N) (ζ : StageField jStar)
    (hζ : data.functional p.1 ν = (stageProjection jStar).comp (LinearMap.mulLeft F2 ζ))
    (hEval : ∀ h, (S p ν).evaluate h σ =
      if wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 σ then
        data.functional p.1 ν ((lagrangeTower jStar).evalAnswerCoefficient
          ((labels.path p.1).terminalAnswerSet ν) (layout.entries h σ))
      else 0)
    (t : Fin (TreeClient.maskLength N (2 ^ jStar))) :
    cubeCoeff (fun x => (TreeTasks.maskedChild task hD diamond hLabels S).selectors x (κ, p) ν σ)
        (selectorDictionary position (2 ^ jStar) t) =
      if wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 σ then
        stageProjection jStar (ζ *
          ∑ m : SelectorMatchingTerm jStar ((labels.path p.1).terminalAnswerSet ν),
            selectorTermRow position (fun u x => maskedSelectorEntryLinear task hD diamond S layout κ p ν σ u x)
              m t)
      else 0 := by
  classical
  by_cases hw : wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 σ
  · rw [ite_eq_left hw, selectorTermRow_sum, stageProjection_mul_cubeCoeff]
    congr 1
    funext x
    change (S p ν).evaluate _ σ = _
    rw [hEval, ite_eq_left hw, hζ]
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, maskedSelectorEntryLinear_apply]
  · rw [ite_eq_right hw]
    unfold cubeCoeff
    apply Finset.sum_eq_zero
    intro u _
    change (S p ν).evaluate _ σ = 0
    rw [hEval, ite_eq_right hw]

end Coefficients

section Runtime

/-- The persistent writer registers hold length (2), term row base (3), output
base (6), multiplier (12), modulus (18), degree (19), term count (26), and
the consistency bit (27). The term callback receives its ordinal in register 25. -/
def SelectorWriterRegister (i : Fin 56) : Prop :=
  i ∈ ([2, 3, 6, 12, 18, 19, 26, 27] : List (Fin 56))

instance (i : Fin 56) : Decidable (SelectorWriterRegister i) :=
  inferInstanceAs (Decidable (_ ∈ (_ : List (Fin 56))))

private def selectorProjectBank (i : Fin 25) : Fin 56 := i.castLE (by decide)

private abbrev rowLength : Fin 56 := 2
private abbrev termBaseReg : Fin 56 := 3
private abbrev outputBaseReg : Fin 56 := 6
private abbrev rowOne : Fin 56 := 7
private abbrev rowZero : Fin 56 := 8
private abbrev rowIndex : Fin 56 := 10
private abbrev rowAddr : Fin 56 := 13
private abbrev termAddr : Fin 56 := 14
private abbrev rowWord : Fin 56 := 15
private abbrev termWord : Fin 56 := 16

private def rowClearStep : Code Basis.standard 56 :=
  ram[rowAddr ← outputBaseReg + rowIndex; *rowAddr ← rowZero; rowIndex ← rowIndex + rowOne]

private def rowZipStep : Code Basis.standard 56 :=
  ram[
    rowAddr ← outputBaseReg + rowIndex; termAddr ← termBaseReg + rowIndex;
    rowWord ← *rowAddr; termWord ← *termAddr;
    rowWord ← rowWord ^^^ termWord; *rowAddr ← rowWord; rowIndex ← rowIndex + rowOne
  ]

private def rowPass (add : Bool) : Code Basis.standard 56 :=
  ram[rowOne ← #1; rowZero ← #0; rowIndex ← #0;
    while rowIndex < rowLength do [⟪if add then rowZipStep else rowClearStep⟫]]

private theorem writer_add {W L : ℕ} {x : Data 56} {d a b : Fin 56} {v : ℕ}
    (he : x.regs a + x.regs b = v) (hf : Fits W v) :
    ExecBounded W L (.op (.bin .add d a b)) x (x.set d v) 1 := by
  have he' : BinOp.add.eval (x.regs a) (x.regs b) = v := he
  have h := ExecBounded.bin (d := d) (L := L) (he'.symm ▸ hf)
  rw [he'] at h
  exact h

private theorem rowClearStep_exec {W L C base i : ℕ} {x : Data 56}
    (hfit : Fits W (base + C)) (hbelow : base + C ≤ L) (hi : i < C)
    (hbase : x.regs 6 = base) (hidx : x.regs 10 = i)
    (hone : x.regs 7 = 1) (hzero : x.regs 8 = 0) :
    ∃ y, ExecBounded W L rowClearStep x y 3 ∧ y.regs 10 = i + 1 ∧
      y.mem = (x.write (base + i) 0).mem := by
  let a := x.set 13 (base + i)
  let b := a.write (base + i) 0
  let y := b.set 10 (i + 1)
  have ha : ExecBounded W L (.op (.bin .add 13 6 10)) x a 1 :=
    writer_add (by rw [hbase, hidx]) (hfit.of_le (by omega))
  have haBelow : a.regs 13 < L := by wram_simp [a]; omega
  have hb : ExecBounded (B := Basis.standard) W L (.op (.store 13 8)) a b 1 := by
    have haddr : a.regs 13 = base + i := Data.set_regs_self _ _ _
    have hv : a.regs 8 = 0 := by wram_simp [a, hzero]
    simpa only [b, haddr, hv] using (ExecBounded.store (w := W) haBelow (s := 8))
  have hy : ExecBounded W L (.op (.bin .add 10 10 7)) b y 1 :=
    writer_add (by wram_simp [b, a, hidx, hone]) (hfit.of_le (by omega))
  exact ⟨y, ha.seq (hb.seq hy), Data.set_regs_self _ _ _, rfl⟩

private theorem rowZipStep_exec {W L C base src i j : ℕ} {x : Data 56}
    (hW : stageFieldDegree j < W) (hfit : Fits W (base + C)) (hbelow : base + C ≤ L)
    (hsrcfit : Fits W (src + C)) (hsrcbelow : src + C ≤ L) (hi : i < C)
    (hbase : x.regs 6 = base) (hsrc : x.regs 3 = src) (hidx : x.regs 10 = i) (hone : x.regs 7 = 1)
    (u v : StageField j) (hu : x.mem (base + i) = stageWord j u) (hv : x.mem (src + i) = stageWord j v) :
    ∃ y, ExecBounded W L rowZipStep x y 7 ∧ y.regs 10 = i + 1 ∧
      y.mem = (x.write (base + i) (stageWord j (u + v))).mem := by
  let a := x.set 13 (base + i)
  let b := a.set 14 (src + i)
  let c := b.set 15 (stageWord j u)
  let d := c.set 16 (stageWord j v)
  let e := d.set 15 (stageWord j (u + v))
  let f := e.write (base + i) (stageWord j (u + v))
  let y := f.set 10 (i + 1)
  have ha : ExecBounded W L (.op (.bin .add 13 6 10)) x a 1 :=
    writer_add (by rw [hbase, hidx]) (hfit.of_le (by omega))
  have hb : ExecBounded W L (.op (.bin .add 14 3 10)) a b 1 :=
    writer_add (by wram_simp [a, hsrc, hidx]) (hsrcfit.of_le (by omega))
  have hba : b.regs 13 = base + i := by wram_simp [b, a]
  have hca : c.regs 14 = src + i := by wram_simp [c, b]
  have hblt : b.regs 13 < L := by rw [hba]; omega
  have hclt : c.regs 14 < L := by rw [hca]; omega
  have hc : ExecBounded (B := Basis.standard) W L (.op (.load 15 13)) b c 1 := by
    simpa only [c, hba, b, a, Data.set_mem, hu] using (ExecBounded.load (w := W) hblt (d := 15))
  have hd : ExecBounded (B := Basis.standard) W L (.op (.load 16 14)) c d 1 := by
    simpa only [d, hca, c, b, a, Data.set_mem, hv] using (ExecBounded.load (w := W) hclt (d := 16))
  have hde : BinOp.xor.eval (d.regs 15) (d.regs 16) = stageWord j (u + v) := by
    wram_simp [d, c, stage_word_add]
  have hefit : Fits W (stageWord j (u + v)) :=
    (stage_word_lt _ _).trans_le (Nat.pow_le_pow_right two_pos hW.le)
  have he : ExecBounded W L (.op (.bin .xor 15 15 16)) d e 1 := by
    have h := ExecBounded.bin (L := L) (d := 15) (hde.symm ▸ hefit)
    rw [hde] at h
    exact h
  have hea : e.regs 13 = base + i := by wram_simp [e, d, c, hba]
  have hel : e.regs 13 < L := by rw [hea]; omega
  have hev : e.regs 15 = stageWord j (u + v) := Data.set_regs_self _ _ _
  have hf : ExecBounded (B := Basis.standard) W L (.op (.store 13 15)) e f 1 := by
    simpa only [f, hea, hev] using (ExecBounded.store (w := W) hel (s := 15))
  have hy : ExecBounded W L (.op (.bin .add 10 10 7)) f y 1 :=
    writer_add (by wram_simp [f, e, d, c, b, a, hidx, hone]) (hfit.of_le (by omega))
  exact ⟨y, ha.seq (hb.seq (hc.seq (hd.seq (he.seq (hf.seq hy))))),
    Data.set_regs_self _ _ _, rfl⟩

private theorem rowPass_exec {W L j C base src : ℕ} {x : Data 56} (add : Bool)
    (hW : stageFieldDegree j < W) (hfit : Fits W (base + C)) (hbelow : base + C ≤ L)
    (hsize : x.regs 2 = C) (hbase : x.regs 6 = base)
    (a b : Fin C → StageField j)
    (hadd : add = true → x.regs 3 = src ∧ Fits W (src + C) ∧ src + C ≤ L ∧
      DisjointWords base C src C ∧
      ∀ t : Fin C, x.mem (base + t) = stageWord j (a t) ∧ x.mem (src + t) = stageWord j (b t)) :
    ∃ y, ExecBounded W L (rowPass add) x y ((if add then 9 else 5) * C + 5) ∧
      (∀ t : Fin C, y.mem (base + t) = stageWord j (if add then a t + b t else 0)) ∧
      FrameWords x y base C ∧ y.regs rowOne = 1 := by
  let p := x.set 7 1
  let q := p.set 8 0
  let s := q.set 10 0
  have hp : ExecBounded (B := Basis.standard) W L (.op (.const 7 1)) x p 1 :=
    ExecBounded.const (fits_one (Nat.zero_lt_of_lt hW).ne')
  have hq : ExecBounded (B := Basis.standard) W L (.op (.const 8 0)) p q 1 :=
    ExecBounded.const (fits_zero W)
  have hs : ExecBounded (B := Basis.standard) W L (.op (.const 10 0)) q s 1 :=
    ExecBounded.const (fits_zero W)
  let keep (k : Fin 56) := k ∈ ([2, 3, 6, 7, 8] : List (Fin 56))
  let value (t : Fin C) := stageWord j (if add then a t + b t else 0)
  let P (i : ℕ) (z : Data 56) :=
    (∀ k, keep k → z.regs k = s.regs k) ∧
    (∀ t : Fin C, z.mem (base + t) = if t.val < i then value t else x.mem (base + t)) ∧
    FrameWords x z base C
  let step := if add then rowZipStep else rowClearStep
  have hkeep : ∀ k, keep k → step.Preserves k := by
    cases add <;> decide
  have hstart : P (s.regs 10) s := by
    refine ⟨fun _ _ => rfl, fun t => ?_, fun _ _ => rfl⟩
    wram_simp [s, q, p]
  have hlim : ∀ z, P (z.regs 10) z → z.regs 2 = C := by
    intro z hz
    rw [hz.1 2 (by decide)]
    wram_simp [s, q, p, hsize]
  have hstep : ∀ z, P (z.regs 10) z → z.regs 10 < C →
      ∃ u, ExecBounded W L step z u (if add then 7 else 3) ∧
        P (z.regs 10 + 1) u ∧ u.regs 10 = z.regs 10 + 1 := by
    intro z hz hi
    let t : Fin C := ⟨z.regs 10, hi⟩
    have ho : z.regs 6 = base := by rw [hz.1 6 (by decide)]; wram_simp [s, q, p, hbase]
    have hone : z.regs 7 = 1 := by rw [hz.1 7 (by decide)]; wram_simp [s, q, p]
    have hzero : z.regs 8 = 0 := by rw [hz.1 8 (by decide)]; wram_simp [s, q, p]
    have hrun : ∃ u, ExecBounded W L step z u (if add then 7 else 3) ∧
        u.regs 10 = z.regs 10 + 1 ∧ u.mem = (z.write (base + t) (value t)).mem := by
      cases e : add with
      | false =>
        obtain ⟨u, hu, hui, hum⟩ := rowClearStep_exec hfit hbelow hi ho rfl hone hzero
        exact ⟨u, by simpa [step, e] using hu, hui, by simpa [value, e, stage_word_zero] using hum⟩
      | true =>
        obtain ⟨hsrc, hf, hb, hd, hrows⟩ := hadd e
        have hzsrc : z.regs 3 = src := by rw [hz.1 3 (by decide)]; wram_simp [s, q, p, hsrc]
        have ha := hz.2.1 t
        change z.mem (base + t) = (if (t : ℕ) < (t : ℕ) then value t else x.mem (base + t)) at ha
        rw [ite_eq_right (lt_irrefl _), (hrows t).1] at ha
        have hbmem := (hz.2.2 _ (outside_words_of_disjoint hd hi)).trans (hrows t).2
        obtain ⟨u, hu, hui, hum⟩ := rowZipStep_exec hW hfit hbelow hf hb hi ho hzsrc rfl hone
          (a t) (b t) ha hbmem
        exact ⟨u, by simpa [step, e] using hu, hui, by simpa [value, e] using hum⟩
    obtain ⟨u, hu, hui, hum⟩ := hrun
    refine ⟨u, hu, ⟨fun k hk => (hu.regs_eq (hkeep k hk)).trans (hz.1 k hk), ?_, ?_⟩, hui⟩
    · intro f
      by_cases he : f = t
      · subst f
        rw [hum, Data.write_mem_self, ite_eq_left (Nat.lt_succ_self _)]
      · have hne : f.val ≠ t.val := fun h => he (Fin.ext h)
        have haddr : base + f.val ≠ base + t.val := by omega
        have hlt : f.val < z.regs 10 + 1 ↔ f.val < z.regs 10 := by
          change f.val ≠ z.regs 10 at hne
          omega
        rw [hum, Data.write_mem_of_ne haddr, hz.2.1]
        simp only [hlt]
    · exact frame_words_trans hz.2.2 fun addr hf => by
        rw [hum]
        exact frame_words_of_write hi addr hf
  have hsidx : s.regs 10 = 0 := Data.set_regs_self _ _ _
  obtain ⟨y, hy, hyP, _⟩ := TreeMain.execBounded_loop_count P hlim hstep
    (x := s) (by rw [hsidx]; exact Nat.zero_le _) hstart
  have hcost : 1 + (1 + (1 + ((C - s.regs 10) * ((if add then 7 else 3) + 2) + 2))) ≤
      (if add then 9 else 5) * C + 5 := by
    rw [hsidx, Nat.sub_zero]
    cases add <;> simp <;> omega
  have hyone : y.regs rowOne = 1 := by
    rw [hyP.1 7 (by decide)]
    wram_simp [s, q, p]
  exact ⟨y, (hp.seq (hq.seq (hs.seq hy))).mono hcost,
    fun t => (hyP.2.1 t).trans (ite_eq_left t.isLt), hyP.2.2, hyone⟩

private abbrev termIndexReg : Fin 56 := 25
private abbrev termCountReg : Fin 56 := 26
private abbrev consistentReg : Fin 56 := 27

private def selectorTermStep (term : Code Basis.standard 56) : Code Basis.standard 56 :=
  ram[⟪term⟫; ⟪rowPass true⟫; termIndexReg ← termIndexReg + rowOne]

private def selectorFinish (term : Code Basis.standard 56) : Code Basis.standard 56 :=
  ram[termIndexReg ← #0;
    while termIndexReg < termCountReg do [⟪selectorTermStep term⟫];
    ⟪fieldSelectorProjectCode.rename selectorProjectBank⟫]

/-- Clear the output. For a consistent block word, accumulate each prepared term's
field coefficients and project the resulting row with the terminal multiplier.
An inconsistent word finishes after the clear and leaves the term workspace intact. -/
def selectorRowWriterCode (term : Code Basis.standard 56) : Code Basis.standard 56 :=
  .seq (rowPass false)
    (.branch (.lt consistentReg rowOne) (.op (.copy consistentReg consistentReg)) (selectorFinish term))

/-- Uniform instruction allowance for the writer, including the supplied per-term allowance. -/
def selectorRowWriterTime (j C T termTime : ℕ) : ℕ :=
  5 * C + T * (termTime + 9 * C + 8) + (11 * stageFieldDegree j + 14) * C + 14

/-- Memory outside the output row and term workspace is preserved. -/
def SelectorWriterFrame (x y : Data 56) (out C workspace span : ℕ) : Prop :=
  ∀ a, OutsideWords out C a → OutsideWords workspace span a → y.mem a = x.mem a

/-- The term callback can write its row and transient tables within its workspace,
and retains the prepared-state invariant and writer inputs. -/
def SelectorTermCallback {j C T : ℕ} (W L src workspace span termTime : ℕ)
    (rows : Fin T → Fin C → StageField j) (prepared : (ℕ → ℕ) → Prop)
    (origin : Data 56) (term : Code Basis.standard 56) : Prop :=
  ∀ x (m : Fin T), x.regs termIndexReg = m.val → prepared x.mem →
    (∀ r, SelectorWriterRegister r → x.regs r = origin.regs r) →
    ∃ y, ExecBounded W L term x y termTime ∧
      (∀ t : Fin C, y.mem (src + t) = stageWord j (rows m t)) ∧
      FrameWords x y workspace span ∧ prepared y.mem ∧
      (∀ r, SelectorWriterRegister r → y.regs r = x.regs r) ∧
      y.regs termIndexReg = x.regs termIndexReg

/-- Runtime dimensions and field encoding for one selector. -/
structure SelectorWriterInput (W L j C T out src workspace span : ℕ)
    (consistent : Bool) (ζ : StageField j) (x : Data 56) : Prop where
  width : stageFieldDegree j < W
  outputFit : Fits W (out + C)
  outputBelow : out + C ≤ L
  termFit : Fits W (src + C)
  termBelow : src + C ≤ L
  countFit : Fits W T
  workspaceDisjoint : DisjointWords out C workspace span
  termStart : workspace ≤ src
  termEnd : src + C ≤ workspace + span
  sizeReg : x.regs 2 = C
  termBaseReg : x.regs 3 = src
  outputBaseReg : x.regs 6 = out
  scalarReg : x.regs 12 = stageWord j ζ
  modulusReg : x.regs 18 = stageModulus j
  degreeReg : x.regs 19 = stageFieldDegree j
  countReg : x.regs 26 = T
  consistencyReg : x.regs 27 = consistent.toNat

private noncomputable def selectorPrefix {j C T : ℕ}
    (rows : Fin T → Fin C → StageField j) (m : ℕ) (t : Fin C) : StageField j :=
  ∑ k ∈ univ.filter (fun k : Fin T => k.val < m), rows k t

private theorem selectorPrefix_succ {j C T : ℕ} (rows : Fin T → Fin C → StageField j)
    (m : Fin T) (t : Fin C) :
    selectorPrefix rows (m.val + 1) t = selectorPrefix rows m.val t + rows m t := by
  have hs : univ.filter (fun k : Fin T => k.val < m.val + 1) =
      insert m (univ.filter (fun k : Fin T => k.val < m.val)) := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [selectorPrefix, hs, sum_insert (by simp)]
  exact add_comm _ _

private theorem writer_pass_preserves (add : Bool) (r : Fin 56)
    (hr : SelectorWriterRegister r ∨ r = termIndexReg) : (rowPass add).Preserves r := by
  have hdec : ∀ r : Fin 56, SelectorWriterRegister r ∨ r = termIndexReg →
      (rowPass false).Preserves r ∧ (rowPass true).Preserves r := by decide
  cases add
  · exact (hdec r hr).1
  · exact (hdec r hr).2

private theorem selectorProject_exec {W L j C out : ℕ} {x : Data 56}
    (hW : stageFieldDegree j < W) (hfit : Fits W (out + C)) (hbelow : out + C ≤ L)
    (hsize : x.regs 2 = C) (hbase : x.regs 6 = out)
    (hmod : x.regs 18 = stageModulus j) (hdeg : x.regs 19 = stageFieldDegree j)
    (ζ : StageField j) (row : Fin C → StageField j) (hζ : x.regs 12 = stageWord j ζ)
    (hrow : ∀ t : Fin C, x.mem (out + t) = stageWord j (row t)) :
    ∃ y, ExecBounded W L (fieldSelectorProjectCode.rename selectorProjectBank) x y
        ((11 * stageFieldDegree j + 14) * C + 4) ∧
      (∀ t : Fin C, y.mem (out + t) = (stageProjection j (ζ * row t)).val) ∧
      FrameWords x y out C ∧ ∀ r, SelectorWriterRegister r → y.regs r = x.regs r := by
  let Q (z : Data 25) :=
    (∀ t : Fin C, z.mem (out + t) = (stageProjection j (ζ * row t)).val) ∧
    FrameWords (x.comap selectorProjectBank) z out C ∧
    ∀ i : Fin 25, i.val < 7 ∨ i = 12 ∨ i = 18 ∨ i = 19 →
      z.regs i = (x.comap selectorProjectBank).regs i
  obtain ⟨y, hy, hQ, hframe⟩ := TreeMain.execBounded_rename_post
    (x := x) (Q := Q) (by decide : selectorProjectBank.Injective)
    (field_selector_project_execBounded hW hfit hbelow hsize hbase hmod hdeg ζ row hζ hrow)
  refine ⟨y, hy, hQ.1, hQ.2.1, fun r hr => ?_⟩
  by_cases h : ∃ k, selectorProjectBank k = r
  · obtain ⟨k, rfl⟩ := h
    have hk : ∀ k : Fin 25, SelectorWriterRegister (selectorProjectBank k) →
        k.val < 7 ∨ k = 12 ∨ k = 18 ∨ k = 19 := by decide
    exact hQ.2.2 k (hk k hr)
  · exact hframe r (fun k hk => h ⟨k, hk⟩)

/-- Each run returns the binary projection of the sum of its prepared term rows,
using only the supplied address frontier. A zero consistency bit skips all callbacks. -/
theorem selector_row_writer_execBounded {W L j C T out src workspace span termTime : ℕ}
    {consistent : Bool} {ζ : StageField j} {x : Data 56} {term : Code Basis.standard 56}
    (h : SelectorWriterInput W L j C T out src workspace span consistent ζ x)
    (rows : Fin T → Fin C → StageField j) (prepared : (ℕ → ℕ) → Prop)
    (hready : consistent = true → prepared x.mem)
    (hstable : ∀ a b : Data 56, FrameWords a b out C → prepared a.mem → prepared b.mem)
    (hterm : consistent = true → SelectorTermCallback W L src workspace span termTime rows prepared x term) :
    ∃ y, ExecBounded W L (selectorRowWriterCode term) x y (selectorRowWriterTime j C T termTime) ∧
      (∀ t : Fin C, y.mem (out + t) =
        (if consistent then stageProjection j (ζ * ∑ m : Fin T, rows m t) else 0).val) ∧
      SelectorWriterFrame x y out C workspace span ∧
      ∀ r, SelectorWriterRegister r → y.regs r = x.regs r := by
  obtain ⟨a, ha', haz', haf, haone⟩ := rowPass_exec (src := src) false h.width h.outputFit h.outputBelow
    h.sizeReg h.outputBaseReg (fun _ => 0) (fun _ => 0) (fun h => Bool.noConfusion h)
  have ha : ExecBounded W L (rowPass false) x a (5 * C + 5) := ha'
  have haz : ∀ t : Fin C, a.mem (out + t) = stageWord j 0 := haz'
  have hak (r : Fin 56) (hr : SelectorWriterRegister r) : a.regs r = x.regs r :=
    ha.regs_eq (writer_pass_preserves _ _ (Or.inl hr))
  cases hc : consistent with
  | false =>
    have htest : (Cond.lt consistentReg rowOne).Holds a := by
      rw [Cond.holds_lt, haone, hak 27 (by decide), h.consistencyReg, hc]; decide
    have he : ExecBounded (B := Basis.standard) W L (.op (.copy consistentReg consistentReg)) a
        (a.set consistentReg (a.regs consistentReg)) 1 := ExecBounded.copy
    have hself : a.set consistentReg (a.regs consistentReg) = a := by
      apply Data.ext
      · funext r
        by_cases heq : r = consistentReg
        · subst r; exact Data.set_regs_self _ _ _
        · exact Data.set_regs_of_ne heq _
      · rfl
    rw [hself] at he
    refine ⟨a, (ha.seq (ExecBounded.branch_pos htest he)).mono ?_, ?_, fun addr ho _ => haf addr ho, hak⟩
    · unfold selectorRowWriterTime
      omega
    · intro t
      simpa [hc, stage_word_zero] using haz t
  | true =>
    have htest : ¬ (Cond.lt consistentReg rowOne).Holds a := by
      rw [Cond.holds_lt, haone, hak 27 (by decide), h.consistencyReg, hc]; decide
    let b := a.set termIndexReg 0
    have hb : ExecBounded (B := Basis.standard) W L (.op (.const termIndexReg 0)) a b 1 :=
      ExecBounded.const (fits_zero W)
    let P (m : ℕ) (s : Data 56) :=
      (∀ r, SelectorWriterRegister r → s.regs r = x.regs r) ∧
      (∀ t : Fin C, s.mem (out + t) = stageWord j (selectorPrefix rows m t)) ∧
      SelectorWriterFrame x s out C workspace span ∧ prepared s.mem
    have hbidx : b.regs termIndexReg = 0 := Data.set_regs_self _ _ _
    have hstart : P (b.regs termIndexReg) b := by
      refine ⟨?_, ?_, fun addr ho _ => haf addr ho, hstable x a haf (hready hc)⟩
      · intro r hr
        have hne : ∀ r : Fin 56, SelectorWriterRegister r → r ≠ termIndexReg := by decide
        exact (Data.set_regs_of_ne (hne r hr) _).trans (hak r hr)
      · intro t
        simpa only [b, Data.set_mem, hbidx, selectorPrefix, Nat.not_lt_zero, filter_false, sum_empty] using haz t
    have hlim : ∀ s, P (s.regs termIndexReg) s → s.regs termCountReg = T :=
      fun s hs => (hs.1 26 (by decide)).trans h.countReg
    have hsep : DisjointWords out C src C := by
      unfold DisjointWords at *
      rcases h.workspaceDisjoint with h₁ | h₂
      · exact Or.inl (h₁.trans h.termStart)
      · exact Or.inr (h.termEnd.trans h₂)
    have hstep : ∀ s, P (s.regs termIndexReg) s → s.regs termIndexReg < T →
        ∃ u, ExecBounded W L (selectorTermStep term) s u (termTime + 9 * C + 6) ∧
          P (s.regs termIndexReg + 1) u ∧ u.regs termIndexReg = s.regs termIndexReg + 1 := by
      intro s hs hm
      let m : Fin T := ⟨s.regs termIndexReg, hm⟩
      obtain ⟨p, hp, hpRow, hpFrame, hpReady, hpKeep, hpIndex⟩ := hterm hc s m rfl hs.2.2.2 hs.1
      have hpReg (r : Fin 56) (hr : SelectorWriterRegister r) : p.regs r = x.regs r :=
        (hpKeep r hr).trans (hs.1 r hr)
      obtain ⟨q, hq', hqRow, hqFrame, hqOne⟩ := rowPass_exec true h.width h.outputFit h.outputBelow
        ((hpReg 2 (by decide)).trans h.sizeReg) ((hpReg 6 (by decide)).trans h.outputBaseReg)
        (selectorPrefix rows m.val) (rows m) (fun _ =>
          ⟨(hpReg 3 (by decide)).trans h.termBaseReg, h.termFit, h.termBelow, hsep, fun t =>
            ⟨(hpFrame _ (outside_words_of_disjoint h.workspaceDisjoint.symm t.isLt)).trans (hs.2.1 t), hpRow t⟩⟩)
      have hq : ExecBounded W L (rowPass true) p q (9 * C + 5) := hq'
      have hqIndex : q.regs termIndexReg = m.val :=
        (hq.regs_eq (writer_pass_preserves _ _ (Or.inr rfl))).trans hpIndex
      let u := q.set termIndexReg (m.val + 1)
      have hu : ExecBounded W L (.op (.bin .add termIndexReg termIndexReg rowOne)) q u 1 :=
        writer_add (by rw [hqIndex, hqOne]) (h.countFit.of_le (Nat.succ_le_of_lt hm))
      refine ⟨u, (hp.seq (hq.seq hu)).mono (by omega), ⟨?_, ?_, ?_, ?_⟩, Data.set_regs_self _ _ _⟩
      · intro r hr
        have hne : ∀ r : Fin 56, SelectorWriterRegister r → r ≠ termIndexReg := by decide
        exact (Data.set_regs_of_ne (hne r hr) _).trans
          ((hq.regs_eq (writer_pass_preserves _ _ (Or.inl hr))).trans (hpReg r hr))
      · intro t
        rw [selectorPrefix_succ rows m t]
        exact hqRow t
      · intro addr ho hw
        exact (hqFrame addr ho).trans ((hpFrame addr hw).trans (hs.2.2.1 addr ho hw))
      · exact hstable p q hqFrame hpReady
    obtain ⟨d, hd, hdP, _⟩ := TreeMain.execBounded_loop_count P hlim hstep
      (x := b) (by rw [hbidx]; exact Nat.zero_le _) hstart
    have hdRow (t : Fin C) : d.mem (out + t) = stageWord j (∑ m : Fin T, rows m t) := by
      simpa [selectorPrefix] using hdP.2.1 t
    obtain ⟨y, hy, hyrow, hyframe, hykeep⟩ := selectorProject_exec h.width h.outputFit h.outputBelow
      ((hdP.1 2 (by decide)).trans h.sizeReg) ((hdP.1 6 (by decide)).trans h.outputBaseReg)
      ((hdP.1 18 (by decide)).trans h.modulusReg) ((hdP.1 19 (by decide)).trans h.degreeReg)
      ζ (fun t => ∑ m : Fin T, rows m t) ((hdP.1 12 (by decide)).trans h.scalarReg) hdRow
    have hrun := ha.seq (ExecBounded.branch_neg (pos := .op (.copy consistentReg consistentReg))
      htest (hb.seq (hd.seq hy)))
    refine ⟨y, hrun.mono ?_, ?_, fun addr ho hw => (hyframe addr ho).trans (hdP.2.2.1 addr ho hw),
      fun r hr => (hykeep r hr).trans (hdP.1 r hr)⟩
    · unfold selectorRowWriterTime
      rw [hbidx, Nat.sub_zero]
      have he : termTime + 9 * C + 6 + 2 = termTime + 9 * C + 8 := by omega
      rw [he]
      omega
    · simpa [hc] using hyrow

open Classical in
/-- The bounded writer places the frozen masked-child selector's binary coefficient
at each canonical colex coordinate. Both cases return the same layout and retain
length, bases, terminal scalar, modulus, degree, term count and consistency. -/
theorem masked_child_selector_row_execBounded
    {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
    {D e j jStar : ℕ} {labels : TruncationLabels j jStar}
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (hLabels : labels.Valid)
    (S : BlockSummaryFamily Alphabet labels) (layout : BlockSummaryLayout Alphabet jStar)
    (data : TruncationData labels) (κ : I) (p : TabulationPair Alphabet labels)
    (ν : Fin (truncationBlocks j jStar)) (σ : Fin (lagrangeWidth jStar) → Alphabet)
    {N W L T out src workspace span termTime : ℕ} (position : SelectorTarget X e j ≃ Fin N)
    (terms : Fin T ≃ SelectorMatchingTerm jStar ((labels.path p.1).terminalAnswerSet ν))
    {consistent : Bool} {ζ : StageField jStar} {x : Data 56} {term : Code Basis.standard 56}
    (hζ : data.functional p.1 ν = (stageProjection jStar).comp (LinearMap.mulLeft F2 ζ))
    (hEval : ∀ h, (S p ν).evaluate h σ =
      if wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 σ then
        data.functional p.1 ν ((lagrangeTower jStar).evalAnswerCoefficient
          ((labels.path p.1).terminalAnswerSet ν) (layout.entries h σ))
      else 0)
    (hconsistent : consistent = true ↔ wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 σ)
    (h : SelectorWriterInput W L jStar (TreeClient.maskLength N (2 ^ jStar)) T
      out src workspace span consistent ζ x)
    (prepared : (ℕ → ℕ) → Prop)
    (hready : consistent = true → prepared x.mem)
    (hstable : ∀ a b : Data 56, FrameWords a b out (TreeClient.maskLength N (2 ^ jStar)) →
      prepared a.mem → prepared b.mem)
    (hterm : consistent = true → SelectorTermCallback W L src workspace span termTime
      (fun m => selectorTermRow position
        (fun u x => maskedSelectorEntryLinear task hD diamond S layout κ p ν σ u x) (terms m))
      prepared x term) :
    ∃ y, ExecBounded W L (selectorRowWriterCode term) x y
        (selectorRowWriterTime jStar (TreeClient.maskLength N (2 ^ jStar)) T termTime) ∧
      (∀ s : MaskCoordinate (SelectorTarget X e j) 1 (2 ^ jStar),
        y.mem (out + (TreeBuild.maskCoord position 1 (2 ^ jStar) s).val) =
          (cubeCoeff (fun x => (TreeTasks.maskedChild task hD diamond hLabels S).selectors x (κ, p) ν σ)
            s.val).val) ∧
      SelectorWriterFrame x y out (TreeClient.maskLength N (2 ^ jStar)) workspace span ∧
      ∀ r, SelectorWriterRegister r → y.regs r = x.regs r := by
  obtain ⟨y, hy, hrow, hframe, hkeep⟩ :=
    selector_row_writer_execBounded h _ prepared hready hstable hterm
  refine ⟨y, hy, ?_, hframe, hkeep⟩
  intro s
  let t := selectorOrdinal position (2 ^ jStar) s
  have iht : t.val = (TreeBuild.maskCoord position 1 (2 ^ jStar) s).val := rfl
  have hs := maskedChild_cubeCoeff_at task hD diamond hLabels S layout data κ p ν σ position ζ hζ hEval t
  rw [show selectorDictionary position (2 ^ jStar) t = s.val from selectorDictionary_at position _ s] at hs
  have hsum := terms.sum_comp (fun m => selectorTermRow position
    (fun u x => maskedSelectorEntryLinear task hD diamond S layout κ p ν σ u x) m t)
  rw [← iht, hrow t, hs, hsum]
  by_cases hw : wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 σ
  · rw [ite_eq_left hw, ite_eq_left (hconsistent.mpr hw)]
  · rw [ite_eq_right hw, ite_eq_right (fun hc => hw (hconsistent.mp hc))]

private theorem writer_add_wide {W L r : ℕ} {x : Data r} {d a b : Fin r} {v : ℕ}
    (he : x.regs a + x.regs b = v) (hf : Fits W v) :
    ExecBounded W L (.op (.bin .add d a b)) x (x.set d v) 1 := by
  have he' : BinOp.add.eval (x.regs a) (x.regs b) = v := he
  have h := ExecBounded.bin (d := d) (L := L) (he'.symm ▸ hf)
  rw [he'] at h
  exact h


private def wideSelectorTermStep {r : ℕ} (bank : Fin 56 → Fin r)
    (term : Code Basis.standard r) : Code Basis.standard r :=
  .seq term <| .seq ((rowPass true).rename bank)
    (.op (.bin .add (bank termIndexReg) (bank termIndexReg) (bank rowOne)))

private def wideSelectorFinish {r : ℕ} (bank : Fin 56 → Fin r)
    (term : Code Basis.standard r) : Code Basis.standard r :=
  .seq (.op (.const (bank termIndexReg) 0)) <|
  .seq (.loop (.lt (bank termIndexReg) (bank termCountReg)) (wideSelectorTermStep bank term))
    ((fieldSelectorProjectCode.rename selectorProjectBank).rename bank)

/-- Run the selector accumulator with an injected writer bank and a term routine
that may use the rest of the register file. -/
def wideSelectorRowWriterCode {r : ℕ} (bank : Fin 56 → Fin r)
    (term : Code Basis.standard r) : Code Basis.standard r :=
  .seq ((rowPass false).rename bank)
    (.branch (.lt (bank consistentReg) (bank rowOne))
      (.op (.copy (bank consistentReg) (bank consistentReg))) (wideSelectorFinish bank term))

/-- The term routine can use a wider register file. Every iteration retains the
writer's cursor and fixed parameters, and its own preparation invariant. -/
def WideSelectorTermCallback {r j C T : ℕ} (bank : Fin 56 → Fin r)
    (W L src workspace span termTime : ℕ) (rows : Fin T → Fin C → StageField j)
    (prepared : Data r → Prop) (origin : Data r) (term : Code Basis.standard r) : Prop :=
  ∀ x (m : Fin T), x.regs (bank termIndexReg) = m.val → prepared x →
    (∀ k, SelectorWriterRegister k → x.regs (bank k) = origin.regs (bank k)) →
    ∃ y, ExecBounded W L term x y termTime ∧
      (∀ t : Fin C, y.mem (src + t) = stageWord j (rows m t)) ∧
      FrameWords x y workspace span ∧ prepared y ∧
      (∀ k, SelectorWriterRegister k → y.regs (bank k) = x.regs (bank k)) ∧
      y.regs (bank termIndexReg) = x.regs (bank termIndexReg)

/-- The selector writer's passes can only change their register bank and output row. -/
def WideSelectorPreparedStable {r : ℕ} (bank : Fin 56 → Fin r) (out C : ℕ)
    (prepared : Data r → Prop) : Prop :=
  ∀ a b, FrameWords a b out C →
    (∀ k, (∀ j, bank j ≠ k) → b.regs k = a.regs k) → prepared a → prepared b

private theorem wide_selector_row_pass_exec {r W L j C base src : ℕ} {x : Data r}
    (bank : Fin 56 → Fin r) (hBank : bank.Injective) (add : Bool)
    (hW : stageFieldDegree j < W) (hfit : Fits W (base + C)) (hbelow : base + C ≤ L)
    (hsize : x.regs (bank 2) = C) (hbase : x.regs (bank 6) = base)
    (a b : Fin C → StageField j)
    (hadd : add = true → x.regs (bank 3) = src ∧ Fits W (src + C) ∧ src + C ≤ L ∧
      DisjointWords base C src C ∧
      ∀ t : Fin C, x.mem (base + t) = stageWord j (a t) ∧ x.mem (src + t) = stageWord j (b t)) :
    ∃ y, ExecBounded W L ((rowPass add).rename bank) x y ((if add then 9 else 5) * C + 5) ∧
      (∀ t : Fin C, y.mem (base + t) = stageWord j (if add then a t + b t else 0)) ∧
      FrameWords x y base C ∧ y.regs (bank rowOne) = 1 ∧
      (∀ k, SelectorWriterRegister k ∨ k = termIndexReg → y.regs (bank k) = x.regs (bank k)) ∧
      ∀ k, (∀ i, bank i ≠ k) → y.regs k = x.regs k := by
  have hrun : ∃ y, ExecBounded W L (rowPass add) (x.comap bank) y ((if add then 9 else 5) * C + 5) ∧
      (∀ t : Fin C, y.mem (base + t) = stageWord j (if add then a t + b t else 0)) ∧
      FrameWords (x.comap bank) y base C ∧ y.regs rowOne = 1 ∧
      ∀ k, SelectorWriterRegister k ∨ k = termIndexReg → y.regs k = (x.comap bank).regs k := by
    obtain ⟨y, hy, hyRow, hyFrame, hyOne⟩ := rowPass_exec (x := x.comap bank)
      add hW hfit hbelow hsize hbase a b hadd
    exact ⟨y, hy, hyRow, hyFrame, hyOne, fun k hk => hy.regs_eq (writer_pass_preserves add k hk)⟩
  obtain ⟨y, hy, ⟨hyRow, hyFrame, hyOne, hyKeep⟩, hyOuter⟩ :=
    TreeMain.execBounded_rename_post hBank hrun
  exact ⟨y, hy, hyRow, hyFrame, hyOne, hyKeep, hyOuter⟩

/-- Run the wide writer and expose the stronger frame when the consistency test
skips the term callback. Only the output row and writer bank can change in that case. -/
theorem wide_selector_row_writer_execBounded_with_skip {r W L j C T out src workspace span termTime : ℕ}
    {consistent : Bool} {ζ : StageField j} {x : Data r} {term : Code Basis.standard r}
    (bank : Fin 56 → Fin r) (hBank : bank.Injective)
    (h : SelectorWriterInput W L j C T out src workspace span consistent ζ (x.comap bank))
    (rows : Fin T → Fin C → StageField j) (prepared : Data r → Prop)
    (hready : consistent = true → prepared x)
    (hstable : WideSelectorPreparedStable bank out C prepared)
    (hterm : consistent = true → WideSelectorTermCallback bank W L src workspace span termTime rows prepared x term) :
    ∃ y, ExecBounded W L (wideSelectorRowWriterCode bank term) x y (selectorRowWriterTime j C T termTime) ∧
      (∀ t : Fin C, y.mem (out + t) =
        (if consistent then stageProjection j (ζ * ∑ m : Fin T, rows m t) else 0).val) ∧
      SelectorWriterFrame (x.comap bank) (y.comap bank) out C workspace span ∧
      (∀ k, SelectorWriterRegister k → y.regs (bank k) = x.regs (bank k)) ∧
      (consistent = true → prepared y) ∧
      (consistent = false → FrameWords x y out C ∧
        (∀ k, (∀ i, bank i ≠ k) → y.regs k = x.regs k)) := by
  obtain ⟨a, ha', haz', haf, haone, hak, haOuter⟩ :=
    wide_selector_row_pass_exec bank hBank (src := src) false h.width h.outputFit h.outputBelow
      h.sizeReg h.outputBaseReg (fun _ => 0) (fun _ => 0) (fun h => Bool.noConfusion h)
  have ha : ExecBounded W L ((rowPass false).rename bank) x a (5 * C + 5) := ha'
  have haz : ∀ t : Fin C, a.mem (out + t) = stageWord j 0 := haz'
  have hConsistency : a.regs (bank consistentReg) = consistent.toNat :=
    (hak _ (Or.inl (by decide))).trans h.consistencyReg
  cases hc : consistent with
  | false =>
    have htest : (Cond.lt (bank consistentReg) (bank rowOne)).Holds a := by
      rw [Cond.holds_lt, haone, hConsistency, hc]
      decide
    have he : ExecBounded (B := Basis.standard) W L (.op (.copy (bank consistentReg) (bank consistentReg))) a a 1 := by
      simpa [Data.set] using (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := a)
        (d := bank consistentReg) (s := bank consistentReg))
    refine ⟨a, (ha.seq (he.branch_pos htest)).mono ?_, ?_, fun addr ho _ => haf addr ho,
      fun k hk => hak k (Or.inl hk), fun hf => Bool.noConfusion hf, fun _ => ⟨haf, haOuter⟩⟩
    · unfold selectorRowWriterTime
      omega
    · intro t
      simpa [hc, stage_word_zero] using haz t
  | true =>
    have htest : ¬ (Cond.lt (bank consistentReg) (bank rowOne)).Holds a := by
      rw [Cond.holds_lt, haone, hConsistency, hc]
      decide
    have hCursorNe : ∀ k : Fin 56, SelectorWriterRegister k → k ≠ termIndexReg := by decide
    let b := a.set (bank termIndexReg) 0
    have hb : ExecBounded (B := Basis.standard) W L (.op (.const (bank termIndexReg) 0)) a b 1 :=
      ExecBounded.const (fits_zero W)
    let P (m : ℕ) (s : Data r) :=
      (∀ k, SelectorWriterRegister k → s.regs (bank k) = x.regs (bank k)) ∧
      (∀ t : Fin C, s.mem (out + t) = stageWord j (selectorPrefix rows m t)) ∧
      SelectorWriterFrame (x.comap bank) (s.comap bank) out C workspace span ∧ prepared s
    have hbidx : b.regs (bank termIndexReg) = 0 := Data.set_regs_self _ _ _
    have hstart : P (b.regs (bank termIndexReg)) b := by
      refine ⟨?_, ?_, fun addr ho _ => haf addr ho,
        hstable a b (fun _ _ => rfl) (fun k hk => Data.set_regs_of_ne (hk termIndexReg).symm _)
          (hstable x a haf haOuter (hready hc))⟩
      · intro k hk
        exact (Data.set_regs_of_ne (fun he => hCursorNe k hk (hBank he)) _).trans (hak k (Or.inl hk))
      · intro t
        simpa only [b, Data.set_mem, hbidx, selectorPrefix, Nat.not_lt_zero, filter_false, sum_empty] using haz t
    have hlim : ∀ s, P (s.regs (bank termIndexReg)) s → s.regs (bank termCountReg) = T :=
      fun s hs => (hs.1 26 (by decide)).trans h.countReg
    have hsep : DisjointWords out C src C := by
      unfold DisjointWords at *
      rcases h.workspaceDisjoint with h₁ | h₂
      · exact Or.inl (h₁.trans h.termStart)
      · exact Or.inr (h.termEnd.trans h₂)
    have hstep : ∀ s, P (s.regs (bank termIndexReg)) s → s.regs (bank termIndexReg) < T →
        ∃ u, ExecBounded W L (wideSelectorTermStep bank term) s u (termTime + 9 * C + 6) ∧
          P (s.regs (bank termIndexReg) + 1) u ∧ u.regs (bank termIndexReg) = s.regs (bank termIndexReg) + 1 := by
      intro s hs hm
      let m : Fin T := ⟨s.regs (bank termIndexReg), hm⟩
      obtain ⟨p, hp, hpRow, hpFrame, hpReady, hpKeep, hpIndex⟩ := hterm hc s m rfl hs.2.2.2 hs.1
      have hpReg (k : Fin 56) (hk : SelectorWriterRegister k) : p.regs (bank k) = x.regs (bank k) :=
        (hpKeep k hk).trans (hs.1 k hk)
      obtain ⟨q, hq', hqRow, hqFrame, hqOne, hqKeep, hqOuter⟩ :=
        wide_selector_row_pass_exec bank hBank true h.width h.outputFit h.outputBelow
          ((hpReg 2 (by decide)).trans h.sizeReg) ((hpReg 6 (by decide)).trans h.outputBaseReg)
          (selectorPrefix rows m.val) (rows m) (fun _ =>
            ⟨(hpReg 3 (by decide)).trans h.termBaseReg, h.termFit, h.termBelow, hsep, fun t =>
              ⟨(hpFrame _ (outside_words_of_disjoint h.workspaceDisjoint.symm t.isLt)).trans (hs.2.1 t), hpRow t⟩⟩)
      have hq : ExecBounded W L ((rowPass true).rename bank) p q (9 * C + 5) := hq'
      have hqIndex : q.regs (bank termIndexReg) = m.val := (hqKeep _ (Or.inr rfl)).trans hpIndex
      let u := q.set (bank termIndexReg) (m.val + 1)
      have hu : ExecBounded W L (.op (.bin .add (bank termIndexReg) (bank termIndexReg) (bank rowOne))) q u 1 :=
        writer_add_wide (by rw [hqIndex, hqOne]) (h.countFit.of_le (Nat.succ_le_of_lt hm))
      refine ⟨u, (hp.seq (hq.seq hu)).mono (by omega), ⟨?_, ?_, ?_, ?_⟩, Data.set_regs_self _ _ _⟩
      · intro k hk
        exact (Data.set_regs_of_ne (fun he => hCursorNe k hk (hBank he)) _).trans
          ((hqKeep k (Or.inl hk)).trans (hpReg k hk))
      · intro t
        rw [selectorPrefix_succ rows m t]
        exact hqRow t
      · intro addr ho hw
        exact (hqFrame addr ho).trans ((hpFrame addr hw).trans (hs.2.2.1 addr ho hw))
      · exact hstable q u (fun _ _ => rfl) (fun k hk => Data.set_regs_of_ne (hk termIndexReg).symm _)
          (hstable p q hqFrame hqOuter hpReady)
    obtain ⟨d, hd, hdP, _⟩ := TreeMain.execBounded_loop_count P hlim hstep
      (x := b) (by rw [hbidx]; exact Nat.zero_le _) hstart
    have hdRow (t : Fin C) : d.mem (out + t) = stageWord j (∑ m : Fin T, rows m t) := by
      simpa [selectorPrefix] using hdP.2.1 t
    obtain ⟨y, hy, ⟨hyrow, hyframe, hykeep⟩, hyOuter⟩ :=
      TreeMain.execBounded_rename_post (x := d) hBank
        (selectorProject_exec (x := d.comap bank) h.width h.outputFit h.outputBelow
          ((hdP.1 2 (by decide)).trans h.sizeReg) ((hdP.1 6 (by decide)).trans h.outputBaseReg)
          ((hdP.1 18 (by decide)).trans h.modulusReg) ((hdP.1 19 (by decide)).trans h.degreeReg)
          ζ (fun t => ∑ m : Fin T, rows m t) ((hdP.1 12 (by decide)).trans h.scalarReg) hdRow)
    have hrun := ha.seq (ExecBounded.branch_neg (pos := .op (.copy (bank consistentReg) (bank consistentReg)))
      htest (hb.seq (hd.seq hy)))
    refine ⟨y, hrun.mono ?_, ?_, fun addr ho hw => (hyframe addr ho).trans (hdP.2.2.1 addr ho hw),
      fun k hk => (hykeep k hk).trans (hdP.1 k hk),
      fun _ => hstable d y hyframe hyOuter hdP.2.2.2, fun hf => Bool.noConfusion hf⟩
    · unfold selectorRowWriterTime
      rw [hbidx, Nat.sub_zero]
      have he : termTime + 9 * C + 6 + 2 = termTime + 9 * C + 8 := by omega
      rw [he]
      omega
    · simpa [hc] using hyrow

/-- Evaluate and sum exact terminal term rows in one larger bank. The prepared
state can retain initialized metadata and nested oracle parameters. -/
theorem wide_selector_row_writer_execBounded {r W L j C T out src workspace span termTime : ℕ}
    {consistent : Bool} {ζ : StageField j} {x : Data r} {term : Code Basis.standard r}
    (bank : Fin 56 → Fin r) (hBank : bank.Injective)
    (h : SelectorWriterInput W L j C T out src workspace span consistent ζ (x.comap bank))
    (rows : Fin T → Fin C → StageField j) (prepared : Data r → Prop)
    (hready : consistent = true → prepared x)
    (hstable : WideSelectorPreparedStable bank out C prepared)
    (hterm : consistent = true → WideSelectorTermCallback bank W L src workspace span termTime rows prepared x term) :
    ∃ y, ExecBounded W L (wideSelectorRowWriterCode bank term) x y (selectorRowWriterTime j C T termTime) ∧
      (∀ t : Fin C, y.mem (out + t) =
        (if consistent then stageProjection j (ζ * ∑ m : Fin T, rows m t) else 0).val) ∧
      SelectorWriterFrame (x.comap bank) (y.comap bank) out C workspace span ∧
      (∀ k, SelectorWriterRegister k → y.regs (bank k) = x.regs (bank k)) ∧
      (consistent = true → prepared y) := by
  obtain ⟨y, hy, hrow, hframe, hkeep, hyReady, _⟩ :=
    wide_selector_row_writer_execBounded_with_skip bank hBank h rows prepared hready hstable hterm
  exact ⟨y, hy, hrow, hframe, hkeep, hyReady⟩

open Classical in
/-- Write the frozen masked-child selector coefficients, with the output-only memory
frame and register frame when the terminal word is inconsistent. -/
theorem wide_masked_child_selector_row_execBounded_with_skip
    {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
    {D e j jStar : ℕ} {labels : TruncationLabels j jStar}
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (hLabels : labels.Valid)
    (S : BlockSummaryFamily Alphabet labels) (layout : BlockSummaryLayout Alphabet jStar)
    (data : TruncationData labels) (κ : I) (p : TabulationPair Alphabet labels)
    (ν : Fin (truncationBlocks j jStar)) (σ : Fin (lagrangeWidth jStar) → Alphabet)
    {r N W L T out src workspace span termTime : ℕ} (position : SelectorTarget X e j ≃ Fin N)
    (terms : Fin T ≃ SelectorMatchingTerm jStar ((labels.path p.1).terminalAnswerSet ν))
    {consistent : Bool} {ζ : StageField jStar} {x : Data r} {term : Code Basis.standard r}
    (bank : Fin 56 → Fin r) (hBank : bank.Injective)
    (hζ : data.functional p.1 ν = (stageProjection jStar).comp (LinearMap.mulLeft F2 ζ))
    (hEval : ∀ h, (S p ν).evaluate h σ =
      if wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 σ then
        data.functional p.1 ν ((lagrangeTower jStar).evalAnswerCoefficient
          ((labels.path p.1).terminalAnswerSet ν) (layout.entries h σ))
      else 0)
    (hconsistent : consistent = true ↔ wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 σ)
    (h : SelectorWriterInput W L jStar (TreeClient.maskLength N (2 ^ jStar)) T
      out src workspace span consistent ζ (x.comap bank))
    (prepared : Data r → Prop)
    (hready : consistent = true → prepared x)
    (hstable : WideSelectorPreparedStable bank out (TreeClient.maskLength N (2 ^ jStar)) prepared)
    (hterm : consistent = true → WideSelectorTermCallback bank W L src workspace span termTime
      (fun m => selectorTermRow position
        (fun u x => maskedSelectorEntryLinear task hD diamond S layout κ p ν σ u x) (terms m))
      prepared x term) :
    ∃ y, ExecBounded W L (wideSelectorRowWriterCode bank term) x y
        (selectorRowWriterTime jStar (TreeClient.maskLength N (2 ^ jStar)) T termTime) ∧
      (∀ s : MaskCoordinate (SelectorTarget X e j) 1 (2 ^ jStar),
        y.mem (out + (TreeBuild.maskCoord position 1 (2 ^ jStar) s).val) =
          (cubeCoeff (fun x => (TreeTasks.maskedChild task hD diamond hLabels S).selectors x (κ, p) ν σ)
            s.val).val) ∧
      SelectorWriterFrame (x.comap bank) (y.comap bank) out (TreeClient.maskLength N (2 ^ jStar)) workspace span ∧
      (∀ k, SelectorWriterRegister k → y.regs (bank k) = x.regs (bank k)) ∧
      (consistent = true → prepared y) ∧
      (consistent = false → FrameWords x y out (TreeClient.maskLength N (2 ^ jStar)) ∧
        (∀ k, (∀ i, bank i ≠ k) → y.regs k = x.regs k)) := by
  obtain ⟨y, hy, hrow, hframe, hkeep, hyReady, hySkip⟩ :=
    wide_selector_row_writer_execBounded_with_skip bank hBank h _ prepared hready hstable hterm
  refine ⟨y, hy, ?_, hframe, hkeep, hyReady, hySkip⟩
  intro s
  let t := selectorOrdinal position (2 ^ jStar) s
  have iht : t.val = (TreeBuild.maskCoord position 1 (2 ^ jStar) s).val := rfl
  have hs := maskedChild_cubeCoeff_at task hD diamond hLabels S layout data κ p ν σ position ζ hζ hEval t
  rw [show selectorDictionary position (2 ^ jStar) t = s.val from selectorDictionary_at position _ s] at hs
  have hsum := terms.sum_comp (fun m => selectorTermRow position
    (fun u x => maskedSelectorEntryLinear task hD diamond S layout κ p ν σ u x) m t)
  rw [← iht, hrow t, hs, hsum]
  by_cases hw : wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 σ
  · rw [ite_eq_left hw, ite_eq_left (hconsistent.mpr hw)]
  · rw [ite_eq_right hw, ite_eq_right (fun hc => hw (hconsistent.mp hc))]

open Classical in
/-- The wide writer places the frozen masked-child selector's binary coefficient
at each canonical colex coordinate. Both cases return the same layout and retain
length, bases, terminal scalar, modulus, degree, term count and consistency. -/
theorem wide_masked_child_selector_row_execBounded
    {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
    {D e j jStar : ℕ} {labels : TruncationLabels j jStar}
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (hLabels : labels.Valid)
    (S : BlockSummaryFamily Alphabet labels) (layout : BlockSummaryLayout Alphabet jStar)
    (data : TruncationData labels) (κ : I) (p : TabulationPair Alphabet labels)
    (ν : Fin (truncationBlocks j jStar)) (σ : Fin (lagrangeWidth jStar) → Alphabet)
    {r N W L T out src workspace span termTime : ℕ} (position : SelectorTarget X e j ≃ Fin N)
    (terms : Fin T ≃ SelectorMatchingTerm jStar ((labels.path p.1).terminalAnswerSet ν))
    {consistent : Bool} {ζ : StageField jStar} {x : Data r} {term : Code Basis.standard r}
    (bank : Fin 56 → Fin r) (hBank : bank.Injective)
    (hζ : data.functional p.1 ν = (stageProjection jStar).comp (LinearMap.mulLeft F2 ζ))
    (hEval : ∀ h, (S p ν).evaluate h σ =
      if wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 σ then
        data.functional p.1 ν ((lagrangeTower jStar).evalAnswerCoefficient
          ((labels.path p.1).terminalAnswerSet ν) (layout.entries h σ))
      else 0)
    (hconsistent : consistent = true ↔ wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 σ)
    (h : SelectorWriterInput W L jStar (TreeClient.maskLength N (2 ^ jStar)) T
      out src workspace span consistent ζ (x.comap bank))
    (prepared : Data r → Prop)
    (hready : consistent = true → prepared x)
    (hstable : WideSelectorPreparedStable bank out (TreeClient.maskLength N (2 ^ jStar)) prepared)
    (hterm : consistent = true → WideSelectorTermCallback bank W L src workspace span termTime
      (fun m => selectorTermRow position
        (fun u x => maskedSelectorEntryLinear task hD diamond S layout κ p ν σ u x) (terms m))
      prepared x term) :
    ∃ y, ExecBounded W L (wideSelectorRowWriterCode bank term) x y
        (selectorRowWriterTime jStar (TreeClient.maskLength N (2 ^ jStar)) T termTime) ∧
      (∀ s : MaskCoordinate (SelectorTarget X e j) 1 (2 ^ jStar),
        y.mem (out + (TreeBuild.maskCoord position 1 (2 ^ jStar) s).val) =
          (cubeCoeff (fun x => (TreeTasks.maskedChild task hD diamond hLabels S).selectors x (κ, p) ν σ)
            s.val).val) ∧
      SelectorWriterFrame (x.comap bank) (y.comap bank) out (TreeClient.maskLength N (2 ^ jStar)) workspace span ∧
      (∀ k, SelectorWriterRegister k → y.regs (bank k) = x.regs (bank k)) ∧
      (consistent = true → prepared y) := by
  obtain ⟨y, hy, hrow, hframe, hkeep, hyReady, _⟩ :=
    wide_masked_child_selector_row_execBounded_with_skip task hD diamond hLabels S layout data
      κ p ν σ position terms bank hBank hζ hEval hconsistent h prepared hready hstable hterm
  exact ⟨y, hy, hrow, hframe, hkeep, hyReady⟩

end Runtime

end DesignPIR.Lib.SummariesAlt
