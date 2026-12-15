import DesignPIR.Defs.TimingSmallTree
import DesignPIR.Lib.TreeBuild.Coordinates

/-! Privacy of a timed design tree by matching seeds that give the same coalition view. -/

namespace DesignPIR.Lib.RTimingFacts

open Finset
open Classical

/-- A coalition missing a leaf of a timed design tree has the same queries after a seed permutation.
At a node, preserve the target going into the child which the coalition may see in full, and
use the recursively chosen seed permutation in the other child. -/
theorem smallTreeExecution_seed_equiv {DB : Type} {r : ℕ}
    (L : LevelData r) (T : ServerTree) :
    ∀ {level : ℕ} {hLevel : level ≤ r} {X I : Type} [Fintype I] {D : ℕ}
      {servers : Fin T.numLeaves → DepirStoredServer DB}
      (task : TimingDesignTask DB (L.Alphabet level hLevel) X I D)
      (leaf : (S : Fin 1 → DepirStoredServer DB) → DepirSubtreeExecution S X I → Prop)
      (run : DepirSubtreeExecution servers X I),
      followsTimingDesignTree L T level hLevel task leaf run →
      ∀ (K : Finset (Fin T.numLeaves)), K.card < T.numLeaves → ∀ x y : X → F2,
        ∃ σ : Bits run.seedLength ≃ Bits run.seedLength,
          ∀ ω b, b ∈ K → run.query y (σ ω) b = run.query x ω b := by
  induction T with
  | nil =>
    intro level hLevel X I _ D servers task leaf run hRun K hK x y
    have hEmpty : K = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hK))
    exact ⟨Equiv.refl _, fun _ _ hb => (notMem_empty _ (hEmpty ▸ hb)).elim⟩
  | node a left right ihLeft ihRight =>
    intro level hLevel X I _ D servers task leaf run hRun K hK x y
    rw [followsTimingDesignTree] at hRun
    obtain ⟨hNext, hD, _, qLen, _, queryCoord, _, leftRun, rightRun, hSeed, _, _, hQuery, _, hLeft, hRight⟩ := hRun
    let split := (Equiv.arrowCongr (finCongr hSeed) (Equiv.refl F2)).trans
      (TreeBuild.splitSeed queryCoord leftRun.seedLength rightRun.seedLength)
    let KL : Finset (Fin left.numLeaves) :=
      K.preimage (Fin.castAddEmb right.numLeaves) (Fin.castAddEmb right.numLeaves).injective.injOn
    let KR : Finset (Fin right.numLeaves) :=
      K.preimage (Fin.natAddEmb left.numLeaves) (Fin.natAddEmb left.numLeaves).injective.injOn
    have hsmall : KL.card < left.numLeaves ∨ KR.card < right.numLeaves := by
      have hlt : K.card < (univ : Finset (Fin (left.numLeaves + right.numLeaves))).card := by
        simpa only [card_univ, Fintype.card_fin, BinaryTree.numLeaves] using hK
      obtain ⟨b, _, hb⟩ := exists_mem_notMem_of_card_lt_card hlt
      revert hb
      induction b using Fin.addCases with
      | left b =>
        intro hb
        exact Or.inl (by simpa only [Fintype.card_fin] using
          card_lt_univ_of_notMem (s := KL) (x := b) (fun hm => hb (mem_preimage.mp hm)))
      | right b =>
        intro hb
        exact Or.inr (by simpa only [Fintype.card_fin] using
          card_lt_univ_of_notMem (s := KR) (x := b) (fun hm => hb (mem_preimage.mp hm)))
    let Q := I × TableCoordinate (L.Alphabet level hLevel) (L.queryDictionary ⟨level, hNext⟩)
    let δ (x : X → F2) (c : Q) :=
      selectorVector (padSelectors hD task.diamond (task.selectors x c.1)) c.2
    let sx := δ x
    let sy := δ y
    change ∀ x' ω, run.query x' ω =
      Fin.addCases (motive := fun b => Bits (servers b).queryLength)
        (leftRun.query (split ω).1 (split ω).2.1)
        (rightRun.query ((split ω).1 + δ x') (split ω).2.2) at hQuery
    rcases hsmall with hKL | hKR
    · let shift := sx - sy
      have hFix (q : Q → F2) : q + shift + sy = q + sx := by
        dsimp only [shift]
        rw [add_assoc, sub_add_cancel]
      have hL (q : Q → F2) :=
        ihLeft _ _ leftRun hLeft KL hKL q (q + shift)
      let perm := (Equiv.prodCongrRight
        (fun q => (Classical.choose (hL q)).prodCongr (Equiv.refl (Bits rightRun.seedLength)))).trans
          ((Equiv.addRight shift).prodCongr (Equiv.refl _))
      let σ := (split.trans perm).trans split.symm
      have hSplit (ω : Bits run.seedLength) :
          split (σ ω) =
            ((split ω).1 + shift, Classical.choose (hL (split ω).1) (split ω).2.1, (split ω).2.2) := by
        simp only [σ, Equiv.trans_apply, Equiv.apply_symm_apply]
        rfl
      refine ⟨σ, fun ω b hb => ?_⟩
      rw [hQuery, hQuery, hSplit]
      revert hb
      induction b using Fin.addCases with
      | left b =>
        intro hb
        rw [Fin.addCases_left, Fin.addCases_left]
        exact Classical.choose_spec (hL (split ω).1) (split ω).2.1 b (mem_preimage.mpr hb)
      | right b =>
        intro hb
        rw [Fin.addCases_right, Fin.addCases_right]
        change rightRun.query ((split ω).1 + shift + sy) _ b =
          rightRun.query ((split ω).1 + sx) _ b
        rw [hFix]
    · have hR (q : Q → F2) :=
        ihRight _ _ rightRun hRight KR hKR (q + sx) (q + sy)
      let perm := Equiv.prodCongrRight
        (fun q => (Equiv.refl (Bits leftRun.seedLength)).prodCongr (Classical.choose (hR q)))
      let σ := (split.trans perm).trans split.symm
      have hSplit (ω : Bits run.seedLength) :
          split (σ ω) =
            ((split ω).1, (split ω).2.1, Classical.choose (hR (split ω).1) (split ω).2.2) := by
        simp only [σ, Equiv.trans_apply, Equiv.apply_symm_apply]
        rfl
      refine ⟨σ, fun ω b hb => ?_⟩
      rw [hQuery, hQuery, hSplit]
      revert hb
      induction b using Fin.addCases with
      | left b =>
        intro hb
        rw [Fin.addCases_left, Fin.addCases_left]
      | right b =>
        intro hb
        rw [Fin.addCases_right, Fin.addCases_right]
        exact Classical.choose_spec (hR (split ω).1) (split ω).2.2 b (mem_preimage.mpr hb)

/-- The numbered common-storage scheme inherits the privacy of its tree execution. -/
theorem followsTimingSmallTree_tPrivate {n t : ℕ} {P : CommonPreprocessedPIRScheme n (t + 1)}
    {layout : LeafTableLayout n (t + 1)} {G : TimingSmallTreeDesigns n t}
    (h : P.FollowsTimingSmallTree layout G) : P.toPIRScheme.TPrivate t := by
  obtain ⟨_, hLeaves, _, _, _, _, run, hSeed, hq, _, hRun⟩ := h
  let leaves := timingLeafNumber hLeaves
  let seed := Equiv.arrowCongr (finCongr hSeed) (Equiv.refl F2)
  intro K hK i i' v
  let K' := K.map leaves.toEmbedding
  have hK' : K'.card < (timingBalancedTree (t + 1)).numLeaves := by
    rw [card_map, hLeaves]
    omega
  obtain ⟨σ, hσ⟩ := smallTreeExecution_seed_equiv _ _ _ _ run hRun K' hK'
    (timingRecord _ i.val) (timingRecord _ i'.val)
  let g : Bits P.slen ≃ Bits P.slen := (seed.trans σ).trans seed.symm
  have hView (ω : Bits P.slen) :
      P.toPIRScheme.coalitionQuery K i' (g ω) = P.toPIRScheme.coalitionQuery K i ω := by
    funext ⟨b, hb⟩
    obtain ⟨c, rfl⟩ := leaves.symm.surjective b
    change P.query i' (g ω) (leaves.symm c) = P.query i ω (leaves.symm c)
    rw [hq, hq]
    change run.query _ (seed (g ω)) c = run.query _ (seed ω) c
    simpa only [g, Equiv.trans_apply, Equiv.apply_symm_apply] using
      hσ (seed ω) c (by simpa [K', Finset.mem_map_equiv] using hb)
  refine Finset.card_equiv (g : P.toPIRScheme.Seed ≃ P.toPIRScheme.Seed) fun ω => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => (hView ω).trans h, fun h => (hView ω).symm.trans h⟩

end DesignPIR.Lib.RTimingFacts
