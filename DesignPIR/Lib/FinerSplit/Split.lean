import DesignPIR.Statements.Finer
import DesignPIR.Lib.FinerSplit.Direction
import DesignPIR.Lib.RowPoly.SplitCounts

/-! A shell expansion that perturbs only detected slots lying in the new direction's kernel. -/

namespace DesignPIR.Lib.FinerSplit

open Finset BooleanCube

variable {V I : Type} [AddCommGroup V] [Module F2 V] [Fintype I]

theorem mem_detectedRows {δ : Difference V I} {i : I} :
    i ∈ δ.detectedRows ↔ δ.forms i δ.direction = 1 := by
  simp [Difference.detectedRows]

theorem card_detectedRows (δ : Difference V I) : δ.detectedRows.card = δ.count := by
  change δ.detectedRows.card = (univ.filter fun i => δ.forms i δ.direction ≠ 0).card
  congr 1
  ext i
  simp only [mem_detectedRows, mem_filter, mem_univ, true_and]
  exact ⟨fun h => h ▸ one_ne_zero, f2_eq_one_of_ne_zero⟩

variable [FiniteDimensional F2 V]

private theorem exists_perturbation (flag : DualFlag V) {p : ℕ} (δ : Difference V I)
    {v : V} (hv : v ∈ (flag.subspace p).dualCoannihilator)
    (hv' : v ∉ (flag.subspace (p + 1)).dualCoannihilator)
    (h : ∃ i ∈ δ.detectedRows, δ.forms i ∈ flag.subspace p) :
    ∃ μ ∈ flag.subspace (p + 1), μ v = 1 ∧ μ δ.direction = 0 := by
  classical
  simp only [Submodule.mem_dualCoannihilator, not_forall] at hv'
  obtain ⟨η, hη, hηv⟩ := hv'
  have hone := f2_eq_one_of_ne_zero hηv
  by_cases hηw : η δ.direction = 0
  · exact ⟨η, hη, hone, hηw⟩
  · obtain ⟨i, hi, hsmall⟩ := h
    have hiv := (Submodule.mem_dualCoannihilator _).mp hv _ hsmall
    refine ⟨η + δ.forms i, (flag.subspace (p + 1)).add_mem hη
      (flag.monotone_subspace (Nat.le_succ p) hsmall), ?_, ?_⟩
    · simp only [LinearMap.add_apply, hone, hiv, add_zero]
    · simp only [LinearMap.add_apply, f2_eq_one_of_ne_zero hηw, mem_detectedRows.mp hi,
        show (1 + 1 : F2) = 0 by decide]

private def support {r : ℕ} (z : Bits r) : Finset (Fin r) :=
  univ.filter fun i => z i = 1

private theorem ind_support {r : ℕ} (z : Bits r) : ind (support z) = z := by
  funext i
  rcases f2_eq_zero_or_one (z i) with h | h <;> simp [ind, support, h]

private theorem card_support {r : ℕ} (z : Bits r) : (support z).card = hammingWeight z := by
  change (support z).card = (univ.filter fun i => z i ≠ 0).card
  congr 1
  ext i
  simp only [support, mem_filter, mem_univ, true_and]
  exact ⟨fun h => h ▸ one_ne_zero, f2_eq_one_of_ne_zero⟩

private theorem shell_nonempty {r d : ℕ} {Z : Finset (Bits r)}
    {S : Finset (Finset (Fin r))} (hd : 0 < d) (hScard : ∀ s ∈ S, s.card = d)
    (hidentity : ∀ (Y : Type) [AddCommGroup Y] [Module F2 Y]
      (coeff : Finset (Fin r) → Y),
      let f := fun z : Bits r => ∑ s, cubeMono s z • coeff s
      f 0 = (∑ z ∈ Z, f z) + ∑ s ∈ S, coeff s) :
    Z.Nonempty := by
  classical
  by_contra h
  have hZ : Z = ∅ := not_nonempty_iff_eq_empty.mp h
  have hS : (∅ : Finset (Fin r)) ∉ S := by
    intro hempty
    exact hd.ne' ((hScard ∅ hempty).symm)
  have heq := hidentity F2 (fun s => if s = ∅ then 1 else 0)
  dsimp only at heq
  rw [hZ] at heq
  simp [hS, cubeMono] at heq

omit [FiniteDimensional F2 V] in
private theorem count_right [DecidableEq I] (δ : Difference V I) (v : V) (μ : Dual V) (T : Finset I)
    (hμv : μ v = 1) (hμw : μ δ.direction = 0) :
    let B := univ.filter fun i => δ.forms i v ≠ 0
    let A := δ.detectedRows \ B
    T ⊆ A →
    (Difference.mk (δ.x + v) δ.y (T.piecewise (fun i => δ.forms i + μ) δ.forms)).count ≤
      (A.card - T.card) + B.card := by
  classical
  intro B A hTA
  let ε : Difference V I := ⟨δ.x + v, δ.y, T.piecewise (fun i => δ.forms i + μ) δ.forms⟩
  have hdir : ε.direction = δ.direction + v := by
    change (δ.x + v) + δ.y = (δ.x + δ.y) + v
    ac_rfl
  have hsub : ε.detectedRows ⊆ (A \ T) ∪ B := by
    intro i hi
    by_cases hiB : i ∈ B
    · exact mem_union_right _ hiB
    · have hiv : δ.forms i v = 0 := by simpa [B] using hiB
      have hie := mem_detectedRows.mp hi
      change (T.piecewise (fun i => δ.forms i + μ) δ.forms i) ε.direction = 1 at hie
      rw [hdir] at hie
      by_cases hiT : i ∈ T
      · have hiw := mem_detectedRows.mp (mem_sdiff.mp (hTA hiT)).1
        rw [piecewise_eq_of_mem _ _ _ hiT,
          show (δ.forms i + μ) (δ.direction + v) = 0 by
            simp only [LinearMap.add_apply, map_add, hiw, hiv, hμw, hμv, add_zero, zero_add,
              show (1 + 1 : F2) = 0 by decide]] at hie
        exact (zero_ne_one hie).elim
      · rw [piecewise_eq_of_notMem _ _ _ hiT, map_add, hiv, add_zero] at hie
        exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_detectedRows.mpr hie, hiB⟩, hiT⟩)
  change ε.count ≤ A.card - T.card + B.card
  rw [← card_detectedRows, ← card_sdiff_of_subset hTA]
  exact (card_le_card hsub).trans (card_union_le _ _)

/-- Apply the shell formula to the slots detected by the parent direction and missed by the
transverse direction. Each shell point gives the two edges through the translated point. -/
theorem exists_finer_split (shell : Statements.lem_shell) (dir : Statements.lem_finer_direction)
    (flag : DualFlag V) (p d : ℕ) (δ : Difference V I) (h : finer_split_allowed flag p d δ) :
    ∃ children, children ≠ [] ∧ is_finer_split_sum flag p d δ children := by
  classical
  obtain ⟨hp, ⟨a, ha⟩, hbudget, hslot⟩ := h
  obtain ⟨v, hv, hv', hsmall⟩ := dir V I flag p δ.forms hp
  obtain ⟨μ, hμ, hμv, hμw⟩ := exists_perturbation flag δ hv hv' hslot
  let B : Finset I := univ.filter fun i => δ.forms i v ≠ 0
  let A := δ.detectedRows \ B
  have hB : (B.card : ℝ) ≤ weightedCount flag p δ.forms := hsmall
  have hr : d ≤ A.card := by
    have hcards : δ.count ≤ A.card + B.card := by
      rw [← card_detectedRows δ]
      exact card_le_card_sdiff_add_card
    have hcards' : (δ.count : ℝ) ≤ A.card + B.card := by exact_mod_cast hcards
    exact_mod_cast (show (d : ℝ) ≤ A.card by linarith only [hB, hbudget, hcards'])
  have hAU : A.card ≤ δ.count := by rw [← card_detectedRows δ]; exact card_le_card sdiff_subset
  have hd : 0 < d := ha ▸ pow_pos (by decide) _
  let r := A.card
  obtain ⟨Z, S, hZ, hS, hidentity⟩ := shell r d ⟨a, ha⟩ hr
  have hZn := shell_nonempty hd hS hidentity
  let e : Fin r ≃ ↥A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let emb : Fin r → I := fun i => (e i).val
  have hinj : Function.Injective emb := Subtype.val_injective.comp e.injective
  let lift (T : Finset (Fin r)) : Finset I := T.image emb
  have hlift (T : Finset (Fin r)) : lift T ⊆ A := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    exact (e j).property
  have hlift_card (T : Finset (Fin r)) : (lift T).card = T.card :=
    card_image_of_injective T hinj
  let replace (T : Finset (Fin r)) : Difference V I :=
    ⟨δ.x, δ.y, (lift T).piecewise (fun _ => μ) δ.forms⟩
  let toggle (T : Finset (Fin r)) : I → Dual V :=
    (lift T).piecewise (fun i => δ.forms i + μ) δ.forms
  let left (T : Finset (Fin r)) : Difference V I := ⟨δ.x, δ.x + v, toggle T⟩
  let right (T : Finset (Fin r)) : Difference V I := ⟨δ.x + v, δ.y, toggle T⟩
  let L := S.toList.map replace ++ Z.toList.flatMap (fun z => [left (support z), right (support z)])
  have hnonempty : L ≠ [] := by
    obtain ⟨z, hz⟩ := hZn
    have hmem : left (support z) ∈ L :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨z, Finset.mem_toList.mpr hz, by simp⟩)
    exact fun hempty => by simp [hempty] at hmem
  let δ₀ : RowPoly.Difference V I := ⟨δ.x, δ.y, δ.forms⟩
  have hcount : δ₀.count = δ.count := rfl
  have hdir : δ₀.direction = δ.direction := rfl
  have hrows : δ₀.detectedRows = δ.detectedRows := by
    ext i
    rw [RowPoly.Difference.mem_detectedRows, mem_detectedRows, hdir]
    exact ⟨f2_eq_one_of_ne_zero, fun h => h ▸ one_ne_zero⟩
  have hcap {n : ℕ} (hn : n ≤ max d (δ.count - d) + B.card) :
      (n : ℝ) ≤ (max d (δ.count - d) : ℕ) + weightedCount flag p δ.forms := by
    have hn' : (n : ℝ) ≤ (max d (δ.count - d) : ℕ) + B.card := by exact_mod_cast hn
    exact hn'.trans (add_le_add_right hB _)
  have hslots (T : Finset (Fin r)) (ε : Difference V I) (hT : T.card ≤ d)
      (hf : ε.forms = (lift T).piecewise (fun _ => μ) δ.forms ∨ ε.forms = toggle T) :
      (univ.filter fun i => ε.forms i ≠ δ.forms i).card ≤ d ∧
      ∀ i, ε.forms i ≠ δ.forms i → i ∈ δ.detectedRows ∧
        (ε.forms i = μ ∨ ε.forms i = δ.forms i + μ) ∧ ε.forms i ∉ flag.subspace p := by
    have hchange (i : I) (hi : ε.forms i ≠ δ.forms i) : i ∈ lift T := by
      by_contra hnot
      apply hi
      rcases hf with h | h
      · rw [h, piecewise_eq_of_notMem _ _ _ hnot]
      · rw [h]
        exact piecewise_eq_of_notMem _ _ _ hnot
    constructor
    · calc
        _ ≤ (lift T).card := card_le_card fun i hi => hchange i (mem_filter.mp hi).2
        _ = T.card := hlift_card T
        _ ≤ d := hT
    · intro i hi
      have hiT := hchange i hi
      have hiA := mem_sdiff.mp (hlift T hiT)
      have hiv : δ.forms i v = 0 := by simpa [B] using hiA.2
      have hform : ε.forms i = μ ∨ ε.forms i = δ.forms i + μ := by
        rcases hf with h | h
        · exact Or.inl (by rw [h, piecewise_eq_of_mem _ _ _ hiT])
        · exact Or.inr (by rw [h]; exact piecewise_eq_of_mem _ _ _ hiT)
      refine ⟨hiA.1, hform, fun hn => ?_⟩
      have hz := (Submodule.mem_dualCoannihilator _).mp hv _ hn
      rcases hform with h | h
      · rw [h, hμv] at hz
        exact one_ne_zero hz
      · simp only [h, LinearMap.add_apply, hiv, hμv, zero_add] at hz
        exact one_ne_zero hz
  refine ⟨L, hnonempty, v, hv, μ, hμ, ?_, ?_⟩
  · intro k X _ _ g _
    have hsum (T : Finset (Fin r)) (x : V) :
        g x (toggle T) = ∑ s ∈ T.powerset, g x (replace s).forms := by
      have h := (g x).map_piecewise_add (fun _ => μ) δ.forms (lift T)
      have ht : toggle T = (lift T).piecewise (fun i => μ + δ.forms i) δ.forms := by
        simp only [toggle, add_comm]
      rw [ht]
      rw [show lift T = T.image emb by rfl, powerset_image, sum_image] at h
      · exact h
      · exact image_injOn_powerset_of_injOn hinj.injOn
    have hpair (z : Bits r) :
        (left (support z)).apply g + (right (support z)).apply g =
          ∑ s : Finset (Fin r), cubeMono s z • (replace s).apply g := by
      change (g δ.x (toggle (support z)) + g (δ.x + v) (toggle (support z))) +
          (g (δ.x + v) (toggle (support z)) + g δ.y (toggle (support z))) = _
      rw [add_assoc (g δ.x (toggle (support z))),
        ← add_assoc (g (δ.x + v) (toggle (support z))),
        ZModModule.add_self, zero_add, hsum, hsum, ← sum_add_distrib]
      nth_rw 2 [← ind_support z]
      simp_rw [cubeMono_ind, ite_smul, one_smul, zero_smul, ← mem_powerset]
      rw [← sum_filter, show univ.filter (· ∈ (support z).powerset) = (support z).powerset by
        ext s; simp]
      rfl
    have hzero : ind (∅ : Finset (Fin r)) = 0 := by ext i; simp [ind]
    have hbase : (∑ s : Finset (Fin r), cubeMono s (0 : Bits r) • (replace s).apply g) =
        δ.apply g := by
      rw [← hzero]
      simp only [cubeMono_ind, subset_empty, ite_smul, one_smul, zero_smul, sum_ite_eq',
        mem_univ, ite_true]
      have hreplace : replace ∅ = δ := by
        apply congrArg (Difference.mk δ.x δ.y)
        funext i
        exact piecewise_eq_of_notMem _ _ _ (by simp [lift])
      rw [hreplace]
    have hs := hidentity X (fun T => (replace T).apply g)
    dsimp only at hs
    rw [hbase] at hs
    rw [Difference.listSum]
    dsimp only [L]
    rw [List.map_append, List.sum_append, List.map_map, RowPoly.sum_list_flatMap, add_comm]
    simpa only [Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Finset.sum_map_toList, hpair] using hs
  · intro ε hε
    rcases List.mem_append.mp hε with hm | hm
    · obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hm
      have hTcard := hS T (Finset.mem_toList.mp hT)
      refine ⟨Or.inl rfl, hcap ?_, hslots T _ hTcard.le (Or.inl rfl)⟩
      have hc := RowPoly.split_replacement_count δ₀ μ (lift T)
        (by rw [hrows]; exact (hlift T).trans sdiff_subset) (hdir.symm ▸ hμw)
      change (replace T).count = δ₀.count - (lift T).card at hc
      rw [hc, hcount, hlift_card, hTcard]
      exact (le_max_right _ _).trans (Nat.le_add_right _ _)
    · obtain ⟨z, hz, hmem⟩ := List.mem_flatMap.mp hm
      obtain ⟨hw, hcw⟩ := hZ z (Finset.mem_toList.mp hz)
      have hT : (support z).card ≤ d := by rwa [card_support]
      rcases List.mem_cons.mp hmem with rfl | hmem
      · refine ⟨Or.inr (Or.inl ?_), hcap ?_, hslots (support z) _ hT (Or.inr rfl)⟩
        · change δ.x + (δ.x + v) = v
          rw [← add_assoc, ZModModule.add_self, zero_add]
        · have hc := RowPoly.split_left_count δ₀ μ (lift (support z)) v
          simp only [add_comm μ] at hc
          change (left (support z)).count ≤ (lift (support z)).card + B.card at hc
          rw [hlift_card] at hc
          exact hc.trans (Nat.add_le_add_right (hT.trans (le_max_left _ _)) _)
      · obtain rfl := List.mem_singleton.mp hmem
        refine ⟨Or.inr (Or.inr ?_), hcap ?_, hslots (support z) _ hT (Or.inr rfl)⟩
        · change (δ.x + v) + δ.y = (δ.x + δ.y) + v
          ac_rfl
        · have hc := count_right δ v μ (lift (support z)) hμv hμw (hlift (support z))
          change (right (support z)).count ≤ A.card - (lift (support z)).card + B.card at hc
          rw [hlift_card, card_support] at hc
          exact hc.trans (Nat.add_le_add_right (hcw.trans
            (max_le_max le_rfl (Nat.sub_le_sub_right hAU _))) _)

end DesignPIR.Lib.FinerSplit
