import DesignPIR.Lib.ForbiddenGraph.Cut

/-! Combining the bipartitions of a forbidden graph. -/

namespace DesignPIR.Lib.ForbiddenGraph

open Classical PrivateProduct

variable {v L m : ℕ} {K : Type} [Field K] [Algebra F2 K] [Fintype K]

private abbrev GraphSeed (P : IndexCDS (v + 1)) (L : ℕ) (K : Type) :=
  zeroSum (Fin L) F2 × (Fin L → CutSeed P K)

private def splitBit (pivot : Fin L) (σ : F2) (z : zeroSum (Fin L) F2) : Bits L :=
  Pi.single pivot σ + z.val

private theorem sum_splitBit (pivot : Fin L) (σ : F2) (z : zeroSum (Fin L) F2) :
    ∑ h, splitBit pivot σ z h = σ := by
  simp [splitBit, Finset.sum_add_distrib, (mem_zeroSum z.val).mp z.property]

private abbrev CutLabels (v L : ℕ) := Fin v ↪ (Fin L → Bool)

private def cutSide (labels : CutLabels v L) (h : Fin L) (x : Fin v) : Bool :=
  labels x h

private noncomputable def graphSharing (P : IndexCDS (v + 1)) (Γ : SimpleGraph (Fin v))
    (π : Fin v ↪ {a : K // a ≠ 0}) (enc : K ≃ Bits m)
    (labels : CutLabels v L) (pivot : Fin L) : ForbiddenGraphSS v where
  Seed := GraphSeed P L K
  seedNonempty := ⟨(0, fun _ => (Classical.choice inferInstance, 0))⟩
  share σ ρ x :=
    (List.ofFn fun h => cutShare P Γ π enc (cutSide labels h) (splitBit pivot σ ρ.1 h) (ρ.2 h) x).flatten

private theorem eq_of_flatten_eq_of_lengths {α : Type} {n : ℕ} {f g : Fin n → List α}
    (hlen : ∀ i, (f i).length = (g i).length)
    (h : (List.ofFn f).flatten = (List.ofFn g).flatten) (i : Fin n) : f i = g i := by
  have hlength : (List.ofFn f).map List.length = (List.ofFn g).map List.length := by
    simpa only [List.map_ofFn, Function.comp_def] using congrArg List.ofFn (funext hlen)
  have hf := List.drop_take_succ_flatten_eq_getElem (List.ofFn f) i.val (by simp)
  have hg := List.drop_take_succ_flatten_eq_getElem (List.ofFn g) i.val (by simp)
  rw [h, hlength, hg] at hf
  simpa using hf.symm

private theorem cutShare_eq_of_share_eq (P : IndexCDS (v + 1)) (Γ : SimpleGraph (Fin v))
    (π : Fin v ↪ {a : K // a ≠ 0}) (enc : K ≃ Bits m)
    (labels : CutLabels v L) (pivot : Fin L) {σ τ : F2} {ρ r : GraphSeed P L K}
    {x : Fin v}
    (hx : (graphSharing P Γ π enc labels pivot).share σ ρ x =
      (graphSharing P Γ π enc labels pivot).share τ r x) (h : Fin L) :
    cutShare P Γ π enc (cutSide labels h) (splitBit pivot σ ρ.1 h) (ρ.2 h) x =
      cutShare P Γ π enc (cutSide labels h) (splitBit pivot τ r.1 h) (r.2 h) x :=
  eq_of_flatten_eq_of_lengths (fun i => cutShare_length_eq P Γ π enc (cutSide labels i) _ _ _ _ x) hx h

private theorem recovers_of_view_eq (S : ForbiddenGraphSS v) (T : Finset (Fin v))
    (h : ∀ σ τ ρ r, S.view T σ ρ = S.view T τ r → σ = τ) : S.Recovers T := by
  refine ⟨fun m => if hm : ∃ σ, ∃ ρ, S.view T σ ρ = m then Classical.choose hm else 0, ?_⟩
  intro σ ρ
  have hm : ∃ τ, ∃ r, S.view T τ r = S.view T σ ρ := ⟨σ, ρ, rfl⟩
  dsimp only
  rw [dite_eq_left hm]
  obtain ⟨r, hr⟩ := Classical.choose_spec hm
  exact h _ _ _ _ hr

private theorem recovers_nonedge (P : IndexCDS (v + 1)) (Γ : SimpleGraph (Fin v))
    (π : Fin v ↪ {a : K // a ≠ 0}) (enc : K ≃ Bits m) (labels : CutLabels v L) (pivot : Fin L)
    (hcorrect : P.Correct (indexPredicate (v + 1))) {x y : Fin v}
    (hxy : x ≠ y) (hnonedge : ¬ Γ.Adj x y) :
    (graphSharing P Γ π enc labels pivot).Recovers {x, y} := by
  apply recovers_of_view_eq
  intro σ τ ρ r hview
  rw [← sum_splitBit pivot σ ρ.1, ← sum_splitBit pivot τ r.1]
  apply Finset.sum_congr rfl
  intro h _
  exact eq_secret_of_cutShare_eq_of_nonedge P Γ π enc (cutSide labels h) hcorrect hxy hnonedge
    (cutShare_eq_of_share_eq P Γ π enc labels pivot (congrFun hview ⟨x, by simp⟩) h)
    (cutShare_eq_of_share_eq P Γ π enc labels pivot (congrFun hview ⟨y, by simp⟩) h)

private theorem recovers_triple (P : IndexCDS (v + 1)) (Γ : SimpleGraph (Fin v))
    (π : Fin v ↪ {a : K // a ≠ 0}) (enc : K ≃ Bits m) (labels : CutLabels v L) (pivot : Fin L)
    (T : Finset (Fin v)) (hT : 3 ≤ T.card) :
    (graphSharing P Γ π enc labels pivot).Recovers T := by
  apply recovers_of_view_eq
  intro σ τ ρ r hview
  rw [← sum_splitBit pivot σ ρ.1, ← sum_splitBit pivot τ r.1]
  apply Finset.sum_congr rfl
  intro h _
  have hn : ¬ Function.Injective (fun x : T => cutSide labels h x.val) := by
    intro hi
    have hc := Fintype.card_le_of_injective _ hi
    simp only [Fintype.card_coe, Fintype.card_bool] at hc
    omega
  obtain ⟨x, y, hs, hxy⟩ := Function.not_injective_iff.mp hn
  exact eq_secret_of_cutShare_eq_of_same_side P Γ π enc (cutSide labels h)
    (fun he => hxy (Subtype.ext he)) hs
    (cutShare_eq_of_share_eq P Γ π enc labels pivot (congrFun hview x) h)
    (cutShare_eq_of_share_eq P Γ π enc labels pivot (congrFun hview y) h)

private theorem hides_of_cutShare_equiv (P : IndexCDS (v + 1)) (Γ : SimpleGraph (Fin v))
    (π : Fin v ↪ {a : K // a ≠ 0}) (enc : K ≃ Bits m) (labels : CutLabels v L) (pivot : Fin L)
    (T : Finset (Fin v)) (j : Fin L) (e : CutSeed P K ≃ CutSeed P K)
    (he : ∀ (ρ : CutSeed P K) (x : T), cutShare P Γ π enc (cutSide labels j) 1 (e ρ) x =
      cutShare P Γ π enc (cutSide labels j) 0 ρ x) :
    (graphSharing P Γ π enc labels pivot).Hides T := by
  intro w
  -- Move the change in parity to the cut whose joint view can be reindexed.
  let f : Bits L := Pi.single j 1
  let g : Bits L := Pi.single pivot 1
  have hsum : ∑ h, f h = ∑ h, g h := by simp [f, g]
  let shift := compensate f g hsum
  let perCut (z : zeroSum (Fin L) F2) (h : Fin L) : CutSeed P K ≃ CutSeed P K :=
    if h = j then
      if z.val j = 0 then e else e.symm
    else Equiv.refl _
  let reindex : GraphSeed P L K ≃ GraphSeed P L K :=
    (Equiv.prodCongrRight fun z => Equiv.piCongrRight (perCut z)).trans
      (Equiv.prodCongr shift (Equiv.refl _))
  apply uniformFiberProb_eq_of_equiv reindex _ w
  intro ρ
  funext x
  change (List.ofFn _).flatten = (List.ofFn _).flatten
  congr 2
  funext h
  change cutShare P Γ π enc (cutSide labels h) (splitBit pivot 0 ρ.1 h) (ρ.2 h) x =
    cutShare P Γ π enc (cutSide labels h) (splitBit pivot 1 (shift ρ.1) h)
      (perCut ρ.1 h (ρ.2 h)) x
  have hs : splitBit pivot 1 (shift ρ.1) h = (Pi.single j (1 : F2) : Bits L) h + ρ.1.val h :=
    compensate_apply f g hsum ρ.1 h
  have h₀ : splitBit pivot 0 ρ.1 h = ρ.1.val h := by simp [splitBit]
  rw [h₀, hs]
  by_cases hEq : h = j
  · subst h
    have hbit : ∀ a : F2, a = 0 ∨ a = 1 := by decide
    rcases hbit (ρ.1.val j) with hzero | hone
    · simpa only [perCut, ite_eq_left rfl, hzero, ite_true, Pi.single_eq_same, add_zero] using (he (ρ.2 j) x).symm
    · have h10 : (1 : F2) ≠ 0 := one_ne_zero
      have h11 : (1 : F2) + 1 = 0 := by decide
      simp only [perCut, ite_eq_left rfl, hone, h10, ite_false, Pi.single_eq_same, h11]
      simpa only [Equiv.apply_symm_apply] using he (e.symm (ρ.2 j)) x
  · simp [perCut, hEq]

private theorem hides_adj (P : IndexCDS (v + 1)) (Γ : SimpleGraph (Fin v))
    (π : Fin v ↪ {a : K // a ≠ 0}) (enc : K ≃ Bits m) (labels : CutLabels v L) (pivot : Fin L)
    (hprivate : P.Private (indexPredicate (v + 1))) {x y : Fin v} (hxy : Γ.Adj x y) :
    (graphSharing P Γ π enc labels pivot).Hides {x, y} := by
  have hs : ∃ j : Fin L, cutSide labels j x ≠ cutSide labels j y := by
    by_contra h
    push Not at h
    exact hxy.ne (labels.injective (funext h))
  obtain ⟨j, hj⟩ := hs
  obtain ⟨e, he⟩ := exists_cutShare_equiv_of_adj P Γ π enc (cutSide labels j) hprivate hxy hj
  exact hides_of_cutShare_equiv P Γ π enc labels pivot {x, y} j e he

private theorem share_size_le (P : IndexCDS (v + 1)) (Γ : SimpleGraph (Fin v))
    (π : Fin v ↪ {a : K // a ≠ 0}) (enc : K ≃ Bits m) (labels : CutLabels v L) (pivot : Fin L)
    {B : ℕ} (h₀ : P.len none ≤ B) (h₁ : P.len (some 0) ≤ B) :
    (graphSharing P Γ π enc labels pivot).shareSize ≤ L * (B + m) := by
  apply Finset.sup_le
  rintro ⟨σ, ρ, x⟩ _
  change (List.ofFn fun h => cutShare P Γ π enc (cutSide labels h) (splitBit pivot σ ρ.1 h)
    (ρ.2 h) x).flatten.length ≤ _
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  calc
    _ ≤ ∑ _ : Fin L, (B + m) := Finset.sum_le_sum
      (fun h _ => cutShare_length_le P Γ π enc (cutSide labels h) _ _ x h₀ h₁)
    _ = _ := by simp

/-- A family of distinct cut labels and field points yields valid sharing at the claimed size. -/
theorem exists_forbiddenGraphSS_of_labels (P : IndexCDS (v + 1)) (Γ : SimpleGraph (Fin v))
    (π : Fin v ↪ {a : K // a ≠ 0}) (enc : K ≃ Bits m)
    (labels : Fin v ↪ (Fin L → Bool)) (pivot : Fin L) (hv : 2 ≤ v) (hcorrect : P.Correct (indexPredicate (v + 1)))
    (hprivate : P.Private (indexPredicate (v + 1))) {B : ℕ}
    (h₀ : P.len none ≤ B) (h₁ : P.len (some 0) ≤ B) :
    ∃ S : ForbiddenGraphSS v, S.Valid Γ ∧ S.shareSize ≤ L * (B + m) := by
  refine ⟨graphSharing P Γ π enc labels pivot,
    ⟨hv, ?_, ?_, ?_, ?_⟩, share_size_le P Γ π enc labels pivot h₀ h₁⟩
  · intro x y
    exact recovers_nonedge P Γ π enc labels pivot hcorrect
  · exact recovers_triple P Γ π enc labels pivot
  · intro x
    obtain ⟨e, he⟩ := exists_cutShare_equiv_singleton P Γ π enc (cutSide labels pivot) hprivate x
    exact hides_of_cutShare_equiv P Γ π enc labels pivot {x} pivot e he
  · intro x y
    exact hides_adj P Γ π enc labels pivot hprivate

end DesignPIR.Lib.ForbiddenGraph
