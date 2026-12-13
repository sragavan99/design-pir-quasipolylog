import DesignPIR.Lib.SummariesAlt.SelectorProductPrep
import DesignPIR.Lib.SummariesAlt.SelectorRowWriter
import DesignPIR.Lib.SummariesAlt.MaskedTableOracle
import DesignPIR.Lib.TreeParts.MaskDegree
import DesignPIR.Lib.TreeMain.BoundedCalls

/-! Exact colex coefficient rows for selected products of padded selectors. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.Lib.Tables Finset RamKit SummariesAlt TreeClient

private theorem sparseMaskDictionary_zero {N : ℕ} (i : Fin (maskLength N 0)) :
    sparseMaskDictionary N 0 i = ∅ :=
  Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (sparseMaskDictionary_card_le N 0 i))

private theorem maskLength_zero (N : ℕ) : maskLength N 0 = 1 := by
  simp [maskLength]

/-- A constant padded selector or the identity has one coefficient word. -/
noncomputable def constantSelectorFactor {N j : ℕ} (base : ℕ) (b : F2) : SelectorFactor N j :=
  ⟨base, 0, fun _ => algebraMap F2 (StageField j) b⟩

/-- The constant selector factor evaluates to its coefficient at every Boolean point. -/
theorem constantSelectorFactor_eval {N j : ℕ} (base : ℕ) (b : F2) (x : Fin N → F2) :
    (constantSelectorFactor (j := j) base b).eval x = algebraMap F2 (StageField j) b := by
  change (∑ i : Fin (maskLength N 0), cubeMono (sparseMaskDictionary N 0 i) x •
    algebraMap F2 (StageField j) b) = _
  simp [sparseMaskDictionary_zero, cubeMono, maskLength_zero]

/-- The padded product's effective cap and the tree's degree-times-cap parameter
order the same monomials at the same ordinals. -/
theorem selectorOrdinal_symm_val_eq_maskCoord {X : Type} {N e k : ℕ} (position : X ≃ Fin N)
    (i : Fin (maskLength N (e * k))) :
    ((selectorOrdinal position (e * k)).symm i).val = ((TreeBuild.maskCoord position e k).symm i).val := by
  let s := (TreeBuild.maskCoord position e k).symm i
  let t : MaskCoordinate X 1 (e * k) := ⟨s.val, by simpa using s.property⟩
  have hr : (selectorOrdinal position (e * k) t).val = (TreeBuild.maskCoord position e k s).val := by
    change (TreeClient.maskCoord N 1 (e * k) (TreeBuild.renameMask position 1 (e * k) t)).val =
      (TreeClient.maskCoord N e k (TreeBuild.renameMask position e k s)).val
    rw [maskCoord_val_eq_rankPositions, maskCoord_val_eq_rankPositions]
    rfl
  have he : selectorOrdinal position (e * k) t = i := Fin.ext
    (hr.trans (congrArg Fin.val ((TreeBuild.maskCoord position e k).apply_symm_apply i)))
  exact congrArg Subtype.val ((congrArg (selectorOrdinal position (e * k)).symm he).symm.trans
    ((selectorOrdinal position (e * k)).symm_apply_apply t))

section PaddedProduct

variable {DB Alphabet X I O : Type} [Fintype X] [DecidableEq X] [DecidableEq Alphabet]
  {D w N j e : ℕ} {U : Finset (Finset (Fin w))}
  (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ w)
  (diamond : Alphabet) (κ : I) (position : X ≃ Fin N)

/-- A real selector's exact cap-`e` input row, supplied by the caller at `base`. -/
noncomputable def realSelectorFactor (base e j : ℕ) (p : Fin D) (letter : Alphabet) :
    SelectorFactor N j :=
  ⟨base, e, fun i => algebraMap F2 (StageField j)
    (cubeCoeff (fun x => task.selectors x κ p letter) (selectorDictionary position e i))⟩

omit [DecidableEq Alphabet] in
private theorem realSelectorFactor_eval (hDegree : task.hasSelectorDegree e)
    (base : ℕ) (p : Fin D) (letter : Alphabet) (x : Fin N → F2) :
    (realSelectorFactor task κ position base e j p letter).eval x =
      algebraMap F2 (StageField j) (task.selectors (x ∘ position) κ p letter) := by
  let g (y : X → F2) := task.selectors y κ p letter
  have h := TreeParts.eq_sum_maskCoordinate (g := g) (e := 1) (cap := e)
    (by simpa using hDegree κ p letter) (x ∘ position)
  let term (s : MaskCoordinate X 1 e) := cubeMono s.val (x ∘ position) * cubeCoeff g s.val
  have hs : (∑ s, term s) = ∑ i, term ((selectorOrdinal position e).symm i) :=
    ((selectorOrdinal position e).symm.sum_comp term).symm
  change g (x ∘ position) = ∑ s, term s at h
  change (realSelectorFactor task κ position base e j p letter).eval x = algebraMap F2 (StageField j)
    (g (x ∘ position))
  rw [h, hs, map_sum]
  unfold SelectorFactor.eval
  apply Finset.sum_congr rfl
  intro i _
  change Fin (maskLength N e) at i
  have hm : cubeMono (sparseMaskDictionary N e i) x =
      cubeMono (selectorDictionary position e i) (x ∘ position) := by
    rw [← selectorDictionary_map position i]
    exact Finset.prod_map _ _ _
  change cubeMono (sparseMaskDictionary N e i) x • algebraMap F2 (StageField j)
      (cubeCoeff g (selectorDictionary position e i)) =
    algebraMap F2 (StageField j) (cubeMono (selectorDictionary position e i) (x ∘ position) *
      cubeCoeff g (selectorDictionary position e i))
  rw [hm, map_mul, Algebra.smul_def]

/-- The real positions reference the caller's selector rows. Padded positions reference
one of the two one-word constant rows. -/
noncomputable def paddedSelectorFactor (e j : ℕ) (base : Fin D → Alphabet → ℕ)
    (zeroBase oneBase : ℕ) (p : Fin w) (letter : Alphabet) : SelectorFactor N j :=
  Fin.addCases (fun real => realSelectorFactor task κ position (base real letter) e j real letter)
    (fun _ : Fin (w - D) => if letter = diamond then constantSelectorFactor oneBase 1
      else constantSelectorFactor zeroBase 0) (Fin.cast (Nat.add_sub_of_le hD).symm p)

private theorem paddedSelectorFactor_eval (hDegree : task.hasSelectorDegree e)
    (base : Fin D → Alphabet → ℕ) (zeroBase oneBase : ℕ) (p : Fin w) (letter : Alphabet)
    (x : Fin N → F2) :
    (paddedSelectorFactor task hD diamond κ position e j base zeroBase oneBase p letter).eval x =
      algebraMap F2 (StageField j) (padSelectors hD diamond (task.selectors (x ∘ position) κ) p letter) := by
  obtain ⟨i, rfl⟩ := (finCongr (Nat.add_sub_of_le hD)).surjective p
  induction i using Fin.addCases with
  | left i =>
    simpa only [paddedSelectorFactor, padSelectors, finCongr_apply, Fin.cast_cast,
      Fin.cast_eq_self, Fin.addCases_left] using
      realSelectorFactor_eval task κ position hDegree (base i letter) i letter x
  | right i =>
    simp only [paddedSelectorFactor, padSelectors, finCongr_apply, Fin.cast_cast,
      Fin.cast_eq_self, Fin.addCases_right, pointSelectors]
    split <;> apply constantSelectorFactor_eval

omit [Fintype X] in
theorem paddedSelectorFactor_cap_le (e j : ℕ) (base : Fin D → Alphabet → ℕ)
    (zeroBase oneBase : ℕ) (p : Fin w) (letter : Alphabet) :
    (paddedSelectorFactor task hD diamond κ position e j base zeroBase oneBase p letter).cap ≤ e := by
  obtain ⟨i, rfl⟩ := (finCongr (Nat.add_sub_of_le hD)).surjective p
  induction i using Fin.addCases with
  | left i => simp [paddedSelectorFactor, realSelectorFactor]
  | right i =>
    simp only [paddedSelectorFactor, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_right]
    split <;> exact Nat.zero_le e

/-- The selected positions in increasing order, followed by a constant-one factor.
The final factor makes the last convolution emit the requested cap even for an empty set. -/
noncomputable def selectedSelectorFactors (e j : ℕ) (base : Fin D → Alphabet → ℕ)
    (zeroBase oneBase : ℕ) (a : TableCoordinate Alphabet U) : List (SelectorFactor N j) :=
  (List.ofFn fun i =>
    let p := a.1.val.orderIsoOfFin rfl i
    paddedSelectorFactor task hD diamond κ position e j base zeroBase oneBase p (a.2 p)) ++
      [constantSelectorFactor oneBase 1]

omit [Fintype X] in
/-- The descriptor cap condition follows from the task degree and the selected set size. -/
theorem selectedSelectorFactors_caps (e j target : ℕ) (base : Fin D → Alphabet → ℕ)
    (zeroBase oneBase : ℕ) (a : TableCoordinate Alphabet U)
    (hCap : min N (e * a.1.val.card) ≤ target) :
    SelectorPrepCaps target 0
      (selectedSelectorFactors task hD diamond κ position e j base zeroBase oneBase a) := by
  have caps (factors : List (SelectorFactor N j)) (acc : ℕ)
      (h : min N (acc + (factors.map SelectorFactor.cap).sum) ≤ target) :
      SelectorPrepCaps target acc (factors ++ [constantSelectorFactor oneBase 1]) := by
    induction factors generalizing acc with
    | nil =>
      simpa [SelectorPrepCaps, selectorPrepNextCap, constantSelectorFactor] using h
    | cons head tail ih =>
      simp only [List.cons_append, SelectorPrepCaps, selectorPrepNextCap]
      rw [ite_eq_right (by simp)]
      refine ⟨min_le_right _ _, ih _ ?_⟩
      simpa only [List.map_cons, List.sum_cons, Nat.add_assoc] using h
  apply caps
  rw [Nat.zero_add]
  refine (min_le_min_left N ?_).trans hCap
  let f := fun i =>
    let p := a.1.val.orderIsoOfFin rfl i
    paddedSelectorFactor task hD diamond κ position e j base zeroBase oneBase p (a.2 p)
  change ((List.ofFn f).map SelectorFactor.cap).sum ≤ e * a.1.val.card
  rw [List.map_ofFn, List.sum_ofFn]
  calc
    (∑ i, (f i).cap) ≤ ∑ _ : Fin a.1.val.card, e :=
      Finset.sum_le_sum fun i _ => paddedSelectorFactor_cap_le task hD diamond κ position
        e j base zeroBase oneBase _ _
    _ = _ := by simp [Nat.mul_comm]

private theorem selectedSelectorFactors_eval (hDegree : task.hasSelectorDegree e)
    (base : Fin D → Alphabet → ℕ) (zeroBase oneBase : ℕ) (a : TableCoordinate Alphabet U)
    (x : Fin N → F2) :
    selectorPrepProduct (selectedSelectorFactors task hD diamond κ position e j base zeroBase oneBase a) x =
      algebraMap F2 (StageField j)
        (selectorVector (padSelectors hD diamond (task.selectors (x ∘ position) κ)) a) := by
  rw [selectedSelectorFactors, selectorPrepProduct, List.map_append, List.prod_append]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    constantSelectorFactor_eval, map_one, List.map_ofFn, List.prod_ofFn, Function.comp_apply,
    paddedSelectorFactor_eval task hD diamond κ position hDegree]
  rw [← map_prod]
  exact congrArg (algebraMap F2 (StageField j))
    ((a.1.val.orderIsoOfFin rfl).toEquiv.prod_comp (fun p =>
      padSelectors hD diamond (task.selectors (x ∘ position) κ) p (a.2 p)))

omit [Fintype X] in
private theorem lift_cubeCoeff_position (f : (X → F2) → F2) (s : Finset X) :
    cubeCoeff (fun x => algebraMap F2 (StageField j) (f (x ∘ position)))
        (s.map position.toEmbedding) =
      algebraMap F2 (StageField j) (cubeCoeff f s) := by
  let emb := position.toEmbedding
  have hPowers : (s.map emb).powerset = s.powerset.map (Finset.mapEmbedding emb).toEmbedding := by
    ext t
    simp only [Finset.mem_powerset, Finset.mem_map]
    constructor
    · intro ht
      refine ⟨t.map position.symm.toEmbedding, Finset.map_symm_subset.mpr ht, ?_⟩
      change (t.map position.symm.toEmbedding).map emb = t
      have hInv : position.symm.toEmbedding.trans emb = Function.Embedding.refl _ :=
        Function.Embedding.ext position.apply_symm_apply
      rw [Finset.map_map, hInv, Finset.map_refl]
    · rintro ⟨u, hu, rfl⟩
      exact Finset.map_subset_map.mpr hu
  change cubeCoeff (fun x => algebraMap F2 (StageField j) (f (x ∘ position)))
    (s.map emb) = _
  rw [cubeCoeff, hPowers, Finset.sum_map, cubeCoeff, map_sum]
  apply Finset.sum_congr rfl
  intro t _
  congr 2
  funext i
  change ind (t.map emb) (emb i) = ind t i
  simp [ind]

omit [Fintype X] in
/-- A product of exact selector factors produces the binary coefficient row,
including implementations that store the padded selector at a positive cap. -/
theorem selectorProductFactors_coefficient (oneBase rankBase target : ℕ)
    (a : TableCoordinate Alphabet U) (factors : List (SelectorFactor N j))
    (hc : SelectorPrepCaps target 0 factors)
    (hFactors : ∀ x, selectorPrepProduct factors x = algebraMap F2 (StageField j)
      (selectorVector (padSelectors hD diamond (task.selectors (x ∘ position) κ)) a)) :
    let p := selectorPrepPlan target 0 oneBase rankBase factors hc
    ∀ i : Fin (maskLength N p.cap), p.plan.coefficients (fun _ => 1) i =
      algebraMap F2 (StageField j)
        (maskedTableCoefficientRow task hD diamond κ (selectorOrdinal position p.cap) a i) := by
  let p := selectorPrepPlan target 0 oneBase rankBase factors hc
  let f (x : X → F2) := selectorVector (padSelectors hD diamond (task.selectors x κ)) a
  change ∀ i, p.plan.coefficients (fun _ => 1) i = _
  have hr := selectorPrepPlan_ranks (aBase := oneBase) (rankBase := rankBase) factors hc
  intro i
  rw [hr.coefficient (fun _ => 1) (fun _ => 1)
    (fun x => by simp [sparseMaskDictionary_zero, cubeMono, maskLength_zero]) i]
  simp only [one_mul, hFactors]
  rw [← selectorDictionary_map position i]
  exact lift_cubeCoeff_position position f (selectorDictionary position p.cap i)

/-- The prepared field row is the binary coefficient row in the final colex dictionary. -/
theorem selectedSelectorFactors_coefficient (hDegree : task.hasSelectorDegree e)
    (base : Fin D → Alphabet → ℕ) (zeroBase oneBase rankBase target : ℕ)
    (a : TableCoordinate Alphabet U)
    (hc : SelectorPrepCaps target 0
      (selectedSelectorFactors task hD diamond κ position e j base zeroBase oneBase a)) :
    let p := selectorPrepPlan target 0 oneBase rankBase
      (selectedSelectorFactors task hD diamond κ position e j base zeroBase oneBase a) hc
    ∀ i : Fin (maskLength N p.cap), p.plan.coefficients (fun _ => 1) i =
      algebraMap F2 (StageField j)
        (maskedTableCoefficientRow task hD diamond κ (selectorOrdinal position p.cap) a i) :=
  selectorProductFactors_coefficient task hD diamond κ position oneBase rankBase target a _ hc
    (selectedSelectorFactors_eval task hD diamond κ position hDegree base zeroBase oneBase a)

/-- An exact selector row at a common support cap. The padded positions use the
same length and contain only the constant coefficient. -/
noncomputable def uniformPaddedSelectorFactor (base e j : ℕ) (p : Fin w) (letter : Alphabet) :
    SelectorFactor N j :=
  ⟨base, e, fun i => algebraMap F2 (StageField j)
    (cubeCoeff (fun x => padSelectors hD diamond (task.selectors x κ) p letter)
      (selectorDictionary position e i))⟩

private theorem uniform_padded_selector_degree (hDegree : task.hasSelectorDegree e)
    (p : Fin w) (letter : Alphabet) :
    cubeDeg (fun x => padSelectors hD diamond (task.selectors x κ) p letter) ≤ (e : WithBot ℕ) := by
  let a : TableCoordinate Alphabet (cappedDictionary (X := Fin w) 1) :=
    ⟨⟨{p}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩, fun _ => letter⟩
  have ha := TreeParts.cubeDeg_paddedSelectorVector_le task hDegree hD diamond κ a
  have hf : (fun x => selectorVector (padSelectors hD diamond (task.selectors x κ)) a) =
      (fun x => padSelectors hD diamond (task.selectors x κ) p letter) := by
    funext x
    have hterm (i : ({p} : Finset (Fin w))) :
        padSelectors hD diamond (task.selectors x κ) i.val letter =
          padSelectors hD diamond (task.selectors x κ) p letter := by
      rw [Finset.mem_singleton.mp i.property]
    change (∏ i : ({p} : Finset (Fin w)), padSelectors hD diamond (task.selectors x κ) i.val letter) = _
    simp_rw [hterm]
    simp
  simpa only [hf, Nat.mul_one] using ha

/-- The uniform row's field evaluation equals the padded selector, for real and
padding positions alike. -/
theorem uniform_padded_selector_factor_eval (hDegree : task.hasSelectorDegree e)
    (base : ℕ) (p : Fin w) (letter : Alphabet) (x : Fin N → F2) :
    (uniformPaddedSelectorFactor task hD diamond κ position base e j p letter).eval x =
      algebraMap F2 (StageField j) (padSelectors hD diamond (task.selectors (x ∘ position) κ) p letter) := by
  let g (y : X → F2) := padSelectors hD diamond (task.selectors y κ) p letter
  have h := TreeParts.eq_sum_maskCoordinate (g := g) (e := 1) (cap := e)
    (by simpa using uniform_padded_selector_degree task hD diamond κ hDegree p letter) (x ∘ position)
  let term (s : MaskCoordinate X 1 e) := cubeMono s.val (x ∘ position) * cubeCoeff g s.val
  have hs : (∑ s, term s) = ∑ i, term ((selectorOrdinal position e).symm i) :=
    ((selectorOrdinal position e).symm.sum_comp term).symm
  change (uniformPaddedSelectorFactor task hD diamond κ position base e j p letter).eval x =
    algebraMap F2 (StageField j) (g (x ∘ position))
  rw [h, hs, map_sum]
  unfold SelectorFactor.eval
  apply Finset.sum_congr rfl
  intro i _
  change Fin (maskLength N e) at i
  have hm : cubeMono (sparseMaskDictionary N e i) x =
      cubeMono (selectorDictionary position e i) (x ∘ position) := by
    rw [← selectorDictionary_map position i]
    exact Finset.prod_map _ _ _
  change cubeMono (sparseMaskDictionary N e i) x • algebraMap F2 (StageField j)
      (cubeCoeff g (selectorDictionary position e i)) =
    algebraMap F2 (StageField j) (cubeMono (selectorDictionary position e i) (x ∘ position) *
      cubeCoeff g (selectorDictionary position e i))
  rw [hm, map_mul, Algebra.smul_def]

/-- These factor definitions match a runtime array of uniform selector rows. A final
constant-one descriptor makes the multiplication emit the full requested cap. -/
noncomputable def uniformSelectedSelectorFactors (e j : ℕ) (base : Fin w → Alphabet → ℕ)
    (oneBase : ℕ) (a : TableCoordinate Alphabet U) : List (SelectorFactor N j) :=
  (List.ofFn fun i =>
    let p := a.1.val.orderIsoOfFin rfl i
    uniformPaddedSelectorFactor task hD diamond κ position (base p (a.2 p)) e j p (a.2 p)) ++
      [constantSelectorFactor oneBase 1]

theorem uniform_selected_selector_factors_eval (hDegree : task.hasSelectorDegree e)
    (base : Fin w → Alphabet → ℕ) (oneBase : ℕ) (a : TableCoordinate Alphabet U)
    (x : Fin N → F2) :
    selectorPrepProduct (uniformSelectedSelectorFactors task hD diamond κ position e j base oneBase a) x =
      algebraMap F2 (StageField j)
        (selectorVector (padSelectors hD diamond (task.selectors (x ∘ position) κ)) a) := by
  rw [uniformSelectedSelectorFactors, selectorPrepProduct, List.map_append, List.prod_append]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    constantSelectorFactor_eval, map_one, List.map_ofFn, List.prod_ofFn, Function.comp_apply,
    uniform_padded_selector_factor_eval task hD diamond κ position hDegree]
  rw [← map_prod]
  exact congrArg (algebraMap F2 (StageField j))
    ((a.1.val.orderIsoOfFin rfl).toEquiv.prod_comp (fun p =>
      padSelectors hD diamond (task.selectors (x ∘ position) κ) p (a.2 p)))

end PaddedProduct

abbrev selectorProductPrepBank : Fin 53 → Fin 56 := Fin.castLE (by decide)
private abbrev selectorRunBank : Fin 28 → Fin 56 := Fin.castLE (by decide)

private def selectorRunSetup : Code Basis.standard 56 :=
  .seq (.op (.copy 25 53)) <|
    .seq (.op (.copy 26 31)) <|
    .seq (.op (.copy 18 54)) (.op (.copy 19 55))

/-- Prepare and multiply a sequence of capped colex rows. Registers 29–38 use the
preparation ABI. Registers 54 and 55 supply the field modulus and degree. Registers
34–37 return the final row base, cap, length and first free address. The code
uses register 53 to retain the initial descriptor base. -/
def selectorProductCode : Code Basis.standard 56 :=
  .seq (.op (.copy 53 31)) <| .seq (selectorProductPrepCode.rename selectorProductPrepBank) <|
    .seq selectorRunSetup (fieldSelectorProductsCode.rename selectorRunBank)

private theorem selectorRunSetup_exec {W L : ℕ} (x : Data 56) :
    ∃ y, ExecBounded W L selectorRunSetup x y 4 ∧
      y.regs 25 = x.regs 53 ∧ y.regs 26 = x.regs 31 ∧
      y.regs 18 = x.regs 54 ∧ y.regs 19 = x.regs 55 ∧
      y.mem = x.mem ∧ ∀ i : Fin 56, 28 ≤ i.val → y.regs i = x.regs i := by
  let a := x.set 25 (x.regs 53)
  let b := a.set 26 (a.regs 31)
  let c := b.set 18 (b.regs 54)
  let y := c.set 19 (c.regs 55)
  refine ⟨y, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · exact ExecBounded.copy.seq (ExecBounded.copy.seq (ExecBounded.copy.seq ExecBounded.copy))
  all_goals simp [y, c, b, a, Data.set]
  intro i hi
  have hne (k : Fin 56) (hk : k.val < 28) : i ≠ k := fun h => (Nat.not_lt_of_ge hi) (h.symm ▸ hk)
  simp only [Function.update_of_ne (hne 19 (by decide)), Function.update_of_ne (hne 18 (by decide)),
    Function.update_of_ne (hne 26 (by decide)), Function.update_of_ne (hne 25 (by decide))]


/-- Run the product on supplied factor rows and retain the allocation and memory frame
of the preparation. The initial left operand may be any capped row. -/
theorem selectorProductCode_execBounded
    {N j W L scratch cells desc ptr aCap aBase rankBase target : ℕ} {x : Data 56}
    (factors : List (SelectorFactor N j)) (hc : SelectorPrepCaps target aCap factors)
    (a : Fin (maskLength N aCap) → StageField j) (hW : stageFieldDegree j < W)
    (hWorkspace : SelectorPrepWorkspace W cells target aCap factors)
    (hScratch : scratch + cells ≤ desc) (hDesc : desc + 7 * factors.length ≤ rankBase)
    (hMeta : ptr + 2 * factors.length ≤ scratch) (hLeft : aBase + maskLength N aCap ≤ scratch)
    (hRight : ∀ f ∈ factors, f.base + maskLength N f.cap ≤ scratch)
    (hFit : Fits W (selectorPrepPlan target aCap aBase rankBase factors hc).endAddr)
    (hBound : (selectorPrepPlan target aCap aBase rankBase factors hc).endAddr ≤ L)
    (hRegs : SelectorPrepRegisters N scratch desc ptr (ptr + 2 * factors.length) aBase aCap
      rankBase target (x.comap selectorProductPrepBank))
    (hMod : x.regs 54 = stageModulus j) (hDegree : x.regs 55 = stageFieldDegree j)
    (hMetadata : Block.HoldsList ptr (selectorFactorWords factors) x.mem)
    (hRows : SelectorFactorsAt factors x.mem)
    (hInitial : ∀ i : Fin (maskLength N aCap), x.mem (aBase + i) = stageWord j (a i)) :
    let p := selectorPrepPlan target aCap aBase rankBase factors hc
    ∃ y, ExecBounded W L selectorProductCode x y (selectorPrepTime target aCap factors + p.plan.time + 8) ∧
      y.regs 34 = p.base ∧ y.regs 35 = p.cap ∧ y.regs 36 = maskLength N p.cap ∧ y.regs 37 = p.endAddr ∧
      (∀ i : Fin (maskLength N p.cap), y.mem (p.base + i) = stageWord j (p.plan.coefficients a i)) ∧
      ∀ addr, OutsideWords scratch cells addr → OutsideWords desc (7 * factors.length) addr →
        OutsideWords rankBase (p.endAddr - rankBase) addr → y.mem addr = x.mem addr := by
  let p := selectorPrepPlan target aCap aBase rankBase factors hc
  let u := x.set 53 (x.regs 31)
  have hu : ExecBounded (B := Basis.standard) W L (.op (.copy 53 31)) x u 1 := ExecBounded.copy
  have hs : (u.comap selectorProductPrepBank) = x.comap selectorProductPrepBank := by
    apply Data.ext
    · funext i
      exact Data.set_regs_of_ne (Fin.ne_of_lt (show selectorProductPrepBank i < 53 from i.isLt)) _
    · rfl
  have hPrepRegs : SelectorPrepRegisters N scratch desc ptr (ptr + 2 * factors.length) aBase aCap
      rankBase target (u.comap selectorProductPrepBank) := hs.symm ▸ hRegs
  have hOutPrep (i : Fin 56) (hi : 53 ≤ i.val) : ∀ k, selectorProductPrepBank k ≠ i :=
    fun k he => (Nat.not_lt_of_ge hi) (he ▸ k.isLt)
  obtain ⟨v, hv, ⟨vRegs, vLayout, vDesc, vPrepared, vMem⟩, vKeep⟩ :=
    TreeMain.execBounded_rename_post (x := u) (Fin.castLE_injective (show 53 ≤ 56 by decide))
      (selectorProductPrepCode_execBounded factors hc (Nat.zero_lt_of_lt hW) hWorkspace
        hScratch hDesc hMeta hLeft hRight hFit hBound hPrepRegs hMetadata hRows)
  have h53 : v.regs 53 = desc := (vKeep 53 (hOutPrep 53 le_rfl)).trans hRegs.descriptor_eq
  have h54 : v.regs 54 = stageModulus j := (vKeep 54 (hOutPrep 54 (by decide))).trans
    ((Data.set_regs_of_ne (by decide) _).trans hMod)
  have h55 : v.regs 55 = stageFieldDegree j := (vKeep 55 (hOutPrep 55 (by decide))).trans
    ((Data.set_regs_of_ne (by decide) _).trans hDegree)
  obtain ⟨b, hb, hb25, hb26, hb18, hb19, hbMem, hbKeep⟩ := selectorRunSetup_exec (W := W) (L := L) v
  have hScratchRank : scratch ≤ rankBase := by omega
  obtain ⟨hEnd, hLen, hWin, _⟩ := selectorPrepPlan_geometry (rightEnd := scratch) factors hc
    (hLeft.trans hScratchRank) hRight
  have hDescLength : p.plan.words.length = 7 * factors.length :=
    (p.plan.length_words).trans (congrArg (7 * ·) hLen)
  have hBLeft : ∀ i : Fin (maskLength N aCap), b.mem (aBase + i) = stageWord j (a i) := by
    intro i
    have hi := i.isLt
    have hAddr : aBase + i.val < scratch := by omega
    rw [hbMem]
    exact (vMem _ (Or.inl hAddr) (Or.inl (by omega)) (Or.inl (by omega))).trans (hInitial i)
  have hBDesc : Block.HoldsList desc p.plan.words b.mem := hbMem ▸ vDesc
  have hBPrepared : p.plan.HoldsPrepared b.mem := hbMem ▸ vPrepared
  have hb26' : b.regs 26 = desc + p.plan.words.length :=
    hb26.trans (vRegs.descriptor_eq.trans (congrArg (desc + ·) hDescLength.symm))
  obtain ⟨y, hy, ⟨_, _, _, _, yRow, _, _, yMem, _⟩, yKeep⟩ :=
    TreeMain.execBounded_rename_post (x := b) (Fin.castLE_injective (show 28 ≤ 56 by decide))
      (field_selector_products_execBounded p.plan a hW vLayout hBDesc hBPrepared hBLeft
        (hb25.trans h53) hb26' (hb18.trans h54) (hb19.trans h55))
  have hKeep (i : Fin 56) (hi : 28 ≤ i.val) : y.regs i = v.regs i :=
    (yKeep i (fun k he => (Nat.not_lt_of_ge hi) (he ▸ k.isLt))).trans (hbKeep i hi)
  refine ⟨y, ?_, (hKeep 34 (by decide)).trans vRegs.left_base_eq,
    (hKeep 35 (by decide)).trans vRegs.left_cap_eq,
    (hKeep 36 (by decide)).trans vRegs.left_size_eq,
    (hKeep 37 (by decide)).trans vRegs.frontier_eq, yRow, ?_⟩
  · exact (hu.seq (hv.seq (hb.seq hy))).mono
      (by simp only [p]; omega)
  · intro addr hs hd hr
    have ho : p.plan.OutsideOutputs addr := by
      intro s hs'
      obtain ⟨_, _, hRank, hBase, hLast⟩ := hWin s hs'
      rcases hr with hBefore | hAfter
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    exact (yMem addr ho).trans ((congrFun hbMem addr).trans (vMem addr hs hd hr))

/-- Forget the address frontier while retaining the exact row and memory frame. -/
theorem selectorProductCode_execWithin
    {N j W L scratch cells desc ptr aCap aBase rankBase target : ℕ} {x : Data 56}
    (factors : List (SelectorFactor N j)) (hc : SelectorPrepCaps target aCap factors)
    (a : Fin (maskLength N aCap) → StageField j) (hW : stageFieldDegree j < W)
    (hWorkspace : SelectorPrepWorkspace W cells target aCap factors)
    (hScratch : scratch + cells ≤ desc) (hDesc : desc + 7 * factors.length ≤ rankBase)
    (hMeta : ptr + 2 * factors.length ≤ scratch) (hLeft : aBase + maskLength N aCap ≤ scratch)
    (hRight : ∀ f ∈ factors, f.base + maskLength N f.cap ≤ scratch)
    (hFit : Fits W (selectorPrepPlan target aCap aBase rankBase factors hc).endAddr)
    (hBound : (selectorPrepPlan target aCap aBase rankBase factors hc).endAddr ≤ L)
    (hRegs : SelectorPrepRegisters N scratch desc ptr (ptr + 2 * factors.length) aBase aCap
      rankBase target (x.comap selectorProductPrepBank))
    (hMod : x.regs 54 = stageModulus j) (hDegree : x.regs 55 = stageFieldDegree j)
    (hMetadata : Block.HoldsList ptr (selectorFactorWords factors) x.mem)
    (hRows : SelectorFactorsAt factors x.mem)
    (hInitial : ∀ i : Fin (maskLength N aCap), x.mem (aBase + i) = stageWord j (a i)) :
    let p := selectorPrepPlan target aCap aBase rankBase factors hc
    ∃ y, ExecWithin W selectorProductCode x y (selectorPrepTime target aCap factors + p.plan.time + 8) ∧
      y.regs 34 = p.base ∧ y.regs 35 = p.cap ∧ y.regs 36 = maskLength N p.cap ∧ y.regs 37 = p.endAddr ∧
      (∀ i : Fin (maskLength N p.cap), y.mem (p.base + i) = stageWord j (p.plan.coefficients a i)) ∧
      ∀ addr, OutsideWords scratch cells addr → OutsideWords desc (7 * factors.length) addr →
        OutsideWords rankBase (p.endAddr - rankBase) addr → y.mem addr = x.mem addr := by
  obtain ⟨y, hy, hPost⟩ := selectorProductCode_execBounded factors hc a hW hWorkspace hScratch hDesc
    hMeta hLeft hRight hFit hBound hRegs hMod hDegree hMetadata hRows hInitial
  exact ⟨y, hy.toExecWithin, hPost⟩

/-- Emit the one-bit-per-word row of a frozen padded table coordinate. The initial
operand uses the caller's constant-one word and the factors use the caller's
precomputed real and padded selector rows. -/
theorem selectedSelectorProduct_execBounded
    {DB Alphabet X I O : Type} [Fintype X] [DecidableEq X] [DecidableEq Alphabet]
    {D w N j e W L scratch cells desc ptr zeroBase oneBase rankBase target : ℕ}
    {U : Finset (Finset (Fin w))} {x : Data 56}
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ w)
    (diamond : Alphabet) (κ : I) (position : X ≃ Fin N)
    (base : Fin D → Alphabet → ℕ) (a : TableCoordinate Alphabet U)
    (hSelectorDegree : task.hasSelectorDegree e)
    (hCap : min N (e * a.1.val.card) ≤ target)
    (hW : stageFieldDegree j < W)
    (hMod : x.regs 54 = stageModulus j) (hDegree : x.regs 55 = stageFieldDegree j)
    (hOne : x.mem oneBase = 1) :
    let factors := selectedSelectorFactors task hD diamond κ position e j base zeroBase oneBase a
    let hc := selectedSelectorFactors_caps task hD diamond κ position e j target base zeroBase oneBase a hCap
    let p := selectorPrepPlan target 0 oneBase rankBase factors hc
    SelectorPrepWorkspace W cells target 0 factors →
    scratch + cells ≤ desc →
    desc + 7 * factors.length ≤ rankBase →
    ptr + 2 * factors.length ≤ scratch →
    oneBase + maskLength N 0 ≤ scratch →
    (∀ f ∈ factors, f.base + maskLength N f.cap ≤ scratch) →
    Fits W p.endAddr → p.endAddr ≤ L →
    SelectorPrepRegisters N scratch desc ptr (ptr + 2 * factors.length) oneBase 0 rankBase
      target (x.comap selectorProductPrepBank) →
    Block.HoldsList ptr (selectorFactorWords factors) x.mem →
    SelectorFactorsAt factors x.mem →
    ∃ y, ExecBounded W L selectorProductCode x y (selectorPrepTime target 0 factors + p.plan.time + 8) ∧
      y.regs 34 = p.base ∧ y.regs 35 = target ∧ y.regs 36 = maskLength N target ∧ y.regs 37 = p.endAddr ∧
      BitsAt p.base y.mem (maskedTableCoefficientRow task hD diamond κ (selectorOrdinal position target) a) ∧
      ∀ addr, OutsideWords scratch cells addr → OutsideWords desc (7 * factors.length) addr →
        OutsideWords rankBase (p.endAddr - rankBase) addr → y.mem addr = x.mem addr := by
  intro factors hc p hWorkspace hScratch hDesc hMeta hLeft hRight hFit hBound hRegs hMetadata hRows
  have hInitial (i : Fin (maskLength N 0)) : x.mem (oneBase + i) = stageWord j 1 := by
    have hi : i.val < 1 := i.isLt.trans_eq (maskLength_zero N)
    have hv : i.val = 0 := by omega
    simpa [hv, stage_word_one] using hOne
  obtain ⟨y, hy, hyBase, hyCap, hySize, hyEnd, hyRow, hyMem⟩ :=
    selectorProductCode_execBounded factors hc (fun _ => 1) hW hWorkspace hScratch hDesc hMeta
      hLeft hRight hFit hBound hRegs hMod hDegree hMetadata hRows hInitial
  have hNonempty : factors ≠ [] := by simp [factors, selectedSelectorFactors]
  have hFinal : p.cap = target := selectorPrepPlan_cap factors hc hNonempty
  refine ⟨y, hy, hyBase, hyCap.trans hFinal, hySize.trans (congrArg (maskLength N) hFinal), hyEnd, ?_, hyMem⟩
  rw [← hFinal]
  intro i
  rw [hyRow i, selectedSelectorFactors_coefficient task hD diamond κ position hSelectorDegree
    base zeroBase oneBase rankBase target a hc i, stage_word_algebra_map_bit]

/-- The exact selector coefficient row also has an ordinary step-count certificate. -/
theorem selectedSelectorProduct_execWithin
    {DB Alphabet X I O : Type} [Fintype X] [DecidableEq X] [DecidableEq Alphabet]
    {D w N j e W L scratch cells desc ptr zeroBase oneBase rankBase target : ℕ}
    {U : Finset (Finset (Fin w))} {x : Data 56}
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ w)
    (diamond : Alphabet) (κ : I) (position : X ≃ Fin N)
    (base : Fin D → Alphabet → ℕ) (a : TableCoordinate Alphabet U)
    (hSelectorDegree : task.hasSelectorDegree e)
    (hCap : min N (e * a.1.val.card) ≤ target)
    (hW : stageFieldDegree j < W)
    (hMod : x.regs 54 = stageModulus j) (hDegree : x.regs 55 = stageFieldDegree j)
    (hOne : x.mem oneBase = 1) :
    let factors := selectedSelectorFactors task hD diamond κ position e j base zeroBase oneBase a
    let hc := selectedSelectorFactors_caps task hD diamond κ position e j target base zeroBase oneBase a hCap
    let p := selectorPrepPlan target 0 oneBase rankBase factors hc
    SelectorPrepWorkspace W cells target 0 factors →
    scratch + cells ≤ desc →
    desc + 7 * factors.length ≤ rankBase →
    ptr + 2 * factors.length ≤ scratch →
    oneBase + maskLength N 0 ≤ scratch →
    (∀ f ∈ factors, f.base + maskLength N f.cap ≤ scratch) →
    Fits W p.endAddr → p.endAddr ≤ L →
    SelectorPrepRegisters N scratch desc ptr (ptr + 2 * factors.length) oneBase 0 rankBase
      target (x.comap selectorProductPrepBank) →
    Block.HoldsList ptr (selectorFactorWords factors) x.mem →
    SelectorFactorsAt factors x.mem →
    ∃ y, ExecWithin W selectorProductCode x y (selectorPrepTime target 0 factors + p.plan.time + 8) ∧
      y.regs 34 = p.base ∧ y.regs 35 = target ∧ y.regs 36 = maskLength N target ∧ y.regs 37 = p.endAddr ∧
      BitsAt p.base y.mem (maskedTableCoefficientRow task hD diamond κ (selectorOrdinal position target) a) ∧
      ∀ addr, OutsideWords scratch cells addr → OutsideWords desc (7 * factors.length) addr →
        OutsideWords rankBase (p.endAddr - rankBase) addr → y.mem addr = x.mem addr := by
  intro factors hc p hWorkspace hScratch hDesc hMeta hLeft hRight hFit hBound hRegs hMetadata hRows
  obtain ⟨y, hy, hPost⟩ :=
    selectedSelectorProduct_execBounded task hD diamond κ position base a hSelectorDegree hCap
      hW hMod hDegree hOne hWorkspace hScratch hDesc hMeta hLeft hRight hFit hBound hRegs hMetadata hRows
  exact ⟨y, hy.toExecWithin, hPost⟩


/-- The prepared factor rows can use any fitted representation with the correct
pointwise product. In particular the same multiplication program handles
root affine rows, nonroot rows and their padded constants. -/
theorem selectorProductFactors_execBounded
    {DB Alphabet X I O : Type} [DecidableEq X] [DecidableEq Alphabet]
    {D w N j W L scratch cells desc ptr oneBase rankBase target : ℕ}
    {U : Finset (Finset (Fin w))} {x : Data 56}
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ w)
    (diamond : Alphabet) (κ : I) (position : X ≃ Fin N) (a : TableCoordinate Alphabet U)
    (factors : List (SelectorFactor N j)) (hc : SelectorPrepCaps target 0 factors)
    (hnonempty : factors ≠ [])
    (hFactors : ∀ x, selectorPrepProduct factors x = algebraMap F2 (StageField j)
      (selectorVector (padSelectors hD diamond (task.selectors (x ∘ position) κ)) a))
    (hW : stageFieldDegree j < W)
    (hmod : x.regs 54 = stageModulus j) (hdegree : x.regs 55 = stageFieldDegree j)
    (hOne : x.mem oneBase = 1) :
    let p := selectorPrepPlan target 0 oneBase rankBase factors hc
    SelectorPrepWorkspace W cells target 0 factors →
    scratch + cells ≤ desc →
    desc + 7 * factors.length ≤ rankBase →
    ptr + 2 * factors.length ≤ scratch →
    oneBase + maskLength N 0 ≤ scratch →
    (∀ f ∈ factors, f.base + maskLength N f.cap ≤ scratch) →
    Fits W p.endAddr → p.endAddr ≤ L →
    SelectorPrepRegisters N scratch desc ptr (ptr + 2 * factors.length) oneBase 0 rankBase
      target (x.comap selectorProductPrepBank) →
    Block.HoldsList ptr (selectorFactorWords factors) x.mem →
    SelectorFactorsAt factors x.mem →
    ∃ y, ExecBounded W L selectorProductCode x y (selectorPrepTime target 0 factors + p.plan.time + 8) ∧
      y.regs 34 = p.base ∧ y.regs 35 = target ∧ y.regs 36 = maskLength N target ∧ y.regs 37 = p.endAddr ∧
      BitsAt p.base y.mem (maskedTableCoefficientRow task hD diamond κ (selectorOrdinal position target) a) ∧
      ∀ addr, OutsideWords scratch cells addr → OutsideWords desc (7 * factors.length) addr →
        OutsideWords rankBase (p.endAddr - rankBase) addr → y.mem addr = x.mem addr := by
  intro p hWorkspace hScratch hDesc hMeta hLeft hRight hFit hBound hRegs hMetadata hRows
  have hInitial (i : Fin (maskLength N 0)) : x.mem (oneBase + i) = stageWord j 1 := by
    have hi : i.val < 1 := i.isLt.trans_eq (maskLength_zero N)
    have hv : i.val = 0 := by omega
    simpa [hv, stage_word_one] using hOne
  obtain ⟨y, hy, hyBase, hyCap, hySize, hyEnd, hyRow, hyMem⟩ :=
    selectorProductCode_execBounded factors hc (fun _ => 1) hW hWorkspace hScratch hDesc hMeta
      hLeft hRight hFit hBound hRegs hmod hdegree hMetadata hRows hInitial
  have hFinal : p.cap = target := selectorPrepPlan_cap factors hc hnonempty
  refine ⟨y, hy, hyBase, hyCap.trans hFinal, hySize.trans (congrArg (maskLength N) hFinal), hyEnd, ?_, hyMem⟩
  rw [← hFinal]
  intro i
  rw [hyRow i, selectorProductFactors_coefficient task hD diamond κ position oneBase rankBase target a
    factors hc hFactors i, stage_word_algebra_map_bit]

end DesignPIR.Lib.TreeServers
