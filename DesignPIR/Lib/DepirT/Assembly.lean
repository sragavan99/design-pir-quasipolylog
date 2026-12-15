import DesignPIR.Lib.DepirT.Bounds
import DesignPIR.Lib.DepirTwo.Intro

/-! Assemble the probe-model conclusion for a concrete scheme. -/

namespace DesignPIR.Lib.DepirT

/-- A two-server scheme gives the depth-one case of the masked-tree estimates. -/
theorem depirTConclusion_of_two {n : ℕ} (hn : 4 ≤ n) (P : PreprocessedPIRScheme n (1 + 1))
    {α ε' ε C Ks Ka : ℝ} (hε : ε' ≤ ε) (h : P.DepirTwoConclusion α ε' C Ks Ka) :
    P.DepirTConclusion (t := 1) α ε (C + 1) Ks (max Ka 0) := by
  obtain ⟨hcorrect, hprivate, hserver⟩ := h
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  refine ⟨hcorrect, hprivate, ?_, fun b => ⟨(hserver b).2.1, ?_⟩⟩
  · have hdepth : Nat.clog 2 (1 + 1) = 1 := by decide
    rw [hdepth]
    exact Lib.DepirTwo.comm_le_of_per_server hn (fun b => (hserver b).1)
  · obtain ⟨p, g, hp, hg, hread⟩ := (hserver b).2.2
    have hbound : Ka * (n : ℝ) ^ ε' ≤ max Ka 0 * (n : ℝ) ^ ε :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hε) (le_max_right _ _))
    exact ⟨p, g, hp.trans hbound, hg.trans hbound, hread⟩

/-- Assemble the bounds for a fixed scheme from correctness, privacy and the numerical leaf
bounds. It applies to every choice of the interpolation nodes and all the leaf layouts. -/
theorem depirTConclusion_of_leaf_bounds (hcounts : Statements.lem_depir_counts)
    {n t jStar : ℕ} {η ε : ℝ} (hn : 4 ≤ n) (hj : 1 ≤ jStar)
    (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hηε : η + η ≤ ε)
    (P : PreprocessedPIRScheme n (t + 1))
    (hcorrect : P.toPIRScheme.Correct (pirTask n)) (hprivate : P.toPIRScheme.TPrivate t) :
    let r := Nat.clog 2 (t + 1)
    let J := firstTreeStage n
    let α := storageExponent r jStar
    r * jStar < J →
    (r : ℝ) * ((truncationConstant jStar : ℝ) + (2 : ℝ) ^ r * (2 * (jStar : ℝ) + 3)) ≤
      η * (2 : ℝ) ^ jStar →
    outputCoefficient r jStar * (J : ℝ) ^ (2 * r) ≤ η * Real.logb 2 (n : ℝ) →
    (∀ b, ∃ ℓ : Fin r,
      let prev := depirLevelBounds J jStar ℓ.val
      let next := depirLevelBounds J jStar (ℓ.val + 1)
      let d := truncationBlocks (J - ℓ.val * jStar) jStar
      P.qlen b ≤ next.targetLength ∧ P.alen b ≤ next.outputCount ∧
      P.dlen b ≤ next.componentCount * 2 ^ (d * summaryLength jStar (2 ^ prev.alphabetLog)) ∧
      ∃ p g : ℕ, p ≤ next.componentCount ∧ g ≤ next.outputCount * next.componentCount ∧
        ReadsWithXor (P.prep b) (P.toPIRScheme.answer b) p g) →
    P.DepirTConclusion α ε (commCoefficient r jStar) ((2 : ℝ) ^ α) 2 := by
  dsimp only
  intro hStage hcomponent houtput hLeaf
  refine ⟨hcorrect, hprivate, comm_le_of_leaf_bounds hcounts hn hj P hStage ?_, ?_⟩
  · intro b
    obtain ⟨ℓ, hq, ha, _⟩ := hLeaf b
    exact ⟨ℓ.val + 1, ℓ.isLt, hq, ha⟩
  · intro b
    obtain ⟨ℓ, _, _, hd, p, g, hp, hg, hread⟩ := hLeaf b
    obtain ⟨hp', hg', hd'⟩ := leaf_cost_bounds hcounts (by omega) rfl hj hStage ℓ.isLt
      hη hη₁ hηε hcomponent houtput
    exact ⟨(Nat.cast_le.mpr hd).trans hd', p, g, (Nat.cast_le.mpr hp).trans hp',
      (Nat.cast_le.mpr hg).trans hg', hread⟩

/-- Apply the assembly to any concrete scheme following the masked tree, given the length bound
on each leaf's stored string. This bound can be supplied by enumerating the entries of that
leaf's tabulated string in its stored positions. -/
theorem depirTConclusion_of_followsMaskedTree (htree : Legacy.Statements.lem_depir_tree)
    (hcounts : Statements.lem_depir_counts)
    {n t jStar : ℕ} {η ε : ℝ} (ht : 2 ≤ t) (hn : 4 ≤ n) (hj : 1 ≤ jStar)
    (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hηε : η + η ≤ ε)
    (T : ServerTree) (hT : T.numLeaves = t + 1)
    (leaves : Fin (t + 1) ≃ Fin T.numLeaves) (P : PreprocessedPIRScheme n (t + 1)) :
    let r := Nat.clog 2 (t + 1)
    let J := firstTreeStage n
    let α := storageExponent r jStar
    T.height ≤ r → r * jStar < J →
    (r : ℝ) * ((truncationConstant jStar : ℝ) + (2 : ℝ) ^ r * (2 * (jStar : ℝ) + 3)) ≤
      η * (2 : ℝ) ^ jStar →
    outputCoefficient r jStar * (J : ℝ) ^ (2 * r) ≤ η * Real.logb 2 (n : ℝ) →
    P.followsMaskedTree T leaves J jStar →
    (∀ b (ℓ : Fin r), T.leafDepth (leaves b) = ℓ.val + 1 →
      let prev := depirLevelBounds J jStar ℓ.val
      let next := depirLevelBounds J jStar (ℓ.val + 1)
      let d := truncationBlocks (J - ℓ.val * jStar) jStar
      P.dlen b ≤ next.componentCount * 2 ^ (d * summaryLength jStar (2 ^ prev.alphabetLog))) →
    P.DepirTConclusion α ε (commCoefficient r jStar) ((2 : ℝ) ^ α) 2 := by
  dsimp only
  intro hheight hStage hcomponent houtput hfollows hstorage
  obtain ⟨hcorrect, hprivate, hLeaf⟩ :=
    (htree t n jStar ht (by omega) hj hStage T hT hheight).2 leaves P hfollows
  refine depirTConclusion_of_leaf_bounds hcounts hn hj hη hη₁ hηε P hcorrect hprivate
    hStage hcomponent houtput ?_
  intro b
  obtain ⟨ℓ, hdepth, hq, ha, _, hreads⟩ := hLeaf b
  exact ⟨ℓ, hq, ha, hstorage b ℓ hdepth, hreads⟩

end DesignPIR.Lib.DepirT
