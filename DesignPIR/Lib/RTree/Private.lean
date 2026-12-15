import DesignPIR.Defs.MaskedTreeWithGenerators

/-! Privacy of the masked tree with chosen generators and per-node letters.

The induction follows `Lib/MaskedTreeAlt/Private.lean`, using each child's own padding.
-/

namespace DesignPIR.Lib.RTree

open Finset
open Classical

/-- A coalition missing a leaf of a masked tree has the same queries after a seed permutation.
At a node, preserve the target going into the child which the coalition may see in full, and
use the recursively chosen seed permutation in the other child. -/
private theorem execution_seed_equiv {DB : Type} [Finite DB] {jStar : ℕ}
    (choices : LagrangeFieldChoices) (nodes : ℕ → NodeChoice)
    (order : (j : ℕ) → TruncationBlockOrder j jStar)
    (basis : Module.Basis (Fin (stageFieldDegree jStar)) F2 (StageField jStar))
    (stages : (j : ℕ) → Option (DepirStageDataWith choices (nodes j) j jStar (order j)))
    (T : ServerTree) :
    ∀ {j e : ℕ} {Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
      [Fintype I] [Fintype O] {D : ℕ} {servers : Fin T.numLeaves → DepirStoredServer DB}
      (task : PolynomialSelectorTask DB Alphabet X I O D)
      (letters : MaskedTreeLetters jStar T Alphabet)
      (leaf : (S : Fin 1 → DepirStoredServer DB) → DepirSubtreeExecution S X O → Prop)
      (run : DepirSubtreeExecution servers X O),
      followsMaskedTreeWithLetters choices nodes jStar order basis stages T j e task letters leaf run →
      ∀ (K : Finset (Fin T.numLeaves)), K.card < T.numLeaves → ∀ x y : X → F2,
        ∃ σ : Bits run.seedLength ≃ Bits run.seedLength,
          ∀ ω b, b ∈ K → run.query y (σ ω) b = run.query x ω b := by
  induction T with
  | nil =>
    intro j e Alphabet X I O _ _ _ _ _ D servers task letters leaf run hRun K hK x y
    have hEmpty : K = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hK))
    exact ⟨Equiv.refl _, fun _ _ hb => (notMem_empty _ (hEmpty ▸ hb)).elim⟩
  | node a left right ihLeft ihRight =>
    intro j e Alphabet X I O _ _ _ _ _ D servers task letters leaf run hRun K hK x y
    rw [followsMaskedTreeWithLetters] at hRun
    obtain ⟨-, -, -, -, -, -, -, hD, stage, summaries, answer, child,
      leftRun, rightRun, split, -, -, -, -, -, hQuery, -, hLeft, hRight⟩ := hRun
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
    let sx : MaskCoordinate X e (lagrangeQueryCap j) → F2 := fun s => cubeMono s.val x
    let sy : MaskCoordinate X e (lagrangeQueryCap j) → F2 := fun s => cubeMono s.val y
    change ∀ x' ω, run.query x' ω =
      Fin.addCases (motive := fun b => Bits (servers b).queryLength)
        (leftRun.query (split ω).1 (split ω).2.1)
        (rightRun.query ((split ω).1 + fun s => cubeMono s.val x') (split ω).2.2) at hQuery
    rcases hsmall with hKL | hKR
    · let shift := sx - sy
      have hFix (q : MaskCoordinate X e (lagrangeQueryCap j) → F2) : q + shift + sy = q + sx := by
        dsimp only [shift]
        rw [add_assoc, sub_add_cancel]
      have hL (q : MaskCoordinate X e (lagrangeQueryCap j) → F2) :=
        ihLeft child letters.2.1 _ leftRun hLeft KL hKL q (q + shift)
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
    · have hR (q : MaskCoordinate X e (lagrangeQueryCap j) → F2) :=
        ihRight child letters.2.2 _ rightRun hRight KR hKR (q + sx) (q + sy)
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

/-- The leaf renumbering and root seed bijection preserve the matching of coalition views. -/
theorem follows_private {n s J jStar : ℕ} {P : CommonPreprocessedPIRScheme n s}
    {choices : LagrangeFieldChoices} {nodes : ℕ → NodeChoice} {T : ServerTree}
    {leaves : Fin s ≃ Fin T.numLeaves} {order : (j : ℕ) → TruncationBlockOrder j jStar}
    {basis : Module.Basis (Fin (stageFieldDegree jStar)) F2 (StageField jStar)}
    {padding : MaskedTreeLetters.Below jStar T F2}
    {L : LeafTableLayout n s} {hLen : P.dlen = L.storageLength}
    (h : P.FollowsMaskedTreeWithLetters choices nodes T leaves J jStar order basis padding L hLen) :
    P.toPIRScheme.TPrivate (T.numLeaves - 1) := by
  obtain ⟨-, leafAnswer, -, record, task, run, seed, stages, -, -, -, hq, -, hRun⟩ := h
  intro K hK i i' v
  let K' := K.map leaves.toEmbedding
  have hK' : K'.card < T.numLeaves := by
    have h := T.numLeaves_pos
    rw [card_map]
    omega
  obtain ⟨σ, hσ⟩ :=
    execution_seed_equiv choices nodes order basis stages T task _ _ run hRun K' hK'
      (record i) (record i')
  let g : Bits P.slen ≃ Bits P.slen := (seed.trans σ).trans seed.symm
  have hView (ω : Bits P.slen) :
      P.toPIRScheme.coalitionQuery K i' (g ω) = P.toPIRScheme.coalitionQuery K i ω := by
    funext ⟨b, hb⟩
    obtain ⟨c, rfl⟩ := leaves.symm.surjective b
    change P.query i' (g ω) (leaves.symm c) = P.query i ω (leaves.symm c)
    rw [hq, hq]
    simpa only [g, Equiv.trans_apply, Equiv.apply_symm_apply] using
      hσ (seed ω) c (by simpa [K', Finset.mem_map_equiv] using hb)
  refine Finset.card_equiv (g : P.toPIRScheme.Seed ≃ P.toPIRScheme.Seed) fun ω => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => (hView ω).trans h, fun h => (hView ω).symm.trans h⟩

end DesignPIR.Lib.RTree
