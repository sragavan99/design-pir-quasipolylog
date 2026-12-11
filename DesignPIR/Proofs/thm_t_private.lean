import DesignPIR.Proofs.def_tree_data_claim
import DesignPIR.Proofs.lem_stage_level_data
import DesignPIR.Proofs.prop_tree_scheme
import DesignPIR.Proofs.thm_stages
import DesignPIR.Lib.TPrivate.Communication
import DesignPIR.Lib.TPrivate.PIR

namespace DesignPIR

open Lib.TPrivate

theorem thm_t_private : Statements.thm_t_private := by
  intro t ht
  let r := Nat.clog 2 (t + 1)
  refine ⟨stageCommConstant r, 4, ?_⟩
  intro n hn
  let J := firstTreeStage n
  let w := 2 ^ (J + 1) - 1
  have ht' : 2 ≤ t + 1 := by omega
  have hr : 1 ≤ r := Nat.clog_pos (by decide) ht'
  have hs : t + 1 ≤ 2 ^ r := Nat.le_pow_clog (by decide) _
  choose G hG using fun ℓ : Fin r => (thm_stages (J + 10 * ℓ.val)).1
  let L := stageLevelData J r G
  obtain ⟨hL, hcount⟩ := lem_stage_level_data n t hn ht G hG
  obtain ⟨T, hT, hnum, hheight, hThree⟩ :
      ∃ T : ServerTree, T ≠ .nil ∧ T.numLeaves = t + 1 ∧ T.height ≤ r ∧
        (t = 2 → T = threeLeafTree) := by
    by_cases h : t = 2
    · subst t
      exact ⟨threeLeafTree, by decide, rfl, by decide, fun _ => rfl⟩
    · obtain ⟨T, hT, hs, hd⟩ := def_tree_data_claim (t + 1) ht'
      exact ⟨T, hT, hs, hd, fun h' => (h h').elim⟩
  have hw : Nat.clog 2 n ≤ w := clog_le_first_stage_width hn
  have hw₁ : 1 ≤ w := (Nat.clog_pos (by decide) hn).trans_le hw
  have hw' : w ≤ L.width ⟨0, hL.1⟩ := by
    change w ≤ 2 ^ (J + 10 * 0 + 1) - 1
    simp [w]
  have hc : Fintype.card (Fin w → F2) = 2 ^ w := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  let e : Fin n ↪ (Fin w → F2) :=
    (Classical.choice (Fin.nonempty_embedding_iff.mpr ((Nat.le_pow_clog (by decide) n).trans
      (pow_le_pow_right₀ (by decide) hw)))).trans (Fintype.equivFinOfCardEq hc).symm.toEmbedding
  let ξ : Bits n →ₗ[F2] ((Fin w → L.RootAlphabet) → F2) := extendDatabase (Alphabet := F2) e
  let τ : Fin n → Fin w → L.RootAlphabet → F2 := fun i => pointSelectors (Alphabet := F2) (e i)
  obtain ⟨P₀, hCorrect, hPrivacy, hRecon, hLeaves, hSeed⟩ :=
    prop_tree_scheme r L hL T hT hheight (Bits n) w hw₁ hw' ξ
  let P : PIRScheme n T.numLeaves := {
    Seed := P₀.Seed
    State := P₀.State
    qlen := P₀.qlen
    alen := P₀.alen
    query := fun i => P₀.query (τ i)
    answer := P₀.answer
    reconstruct := P₀.reconstruct }
  have hPCorrect : P.Correct (pirTask n) := by
    intro db i ω
    exact (hCorrect db (τ i) ω).trans (product_task_extendDatabase hw₁ e db i)
  have hPPrivacy : P.TPrivate (T.numLeaves - 1) := by
    intro K hK i i' v
    exact hPrivacy K hK (τ i) (τ i') v
  have hPLeaves (b : Fin T.numLeaves) : ∃ ℓ, T.leafDepth b = ℓ.val + 1 ∧ L.LeafAnswers ξ P b ℓ :=
    hLeaves b
  have hPLinear : P.LinearAnswers :=
    linear_answers_of_leaf_answers L P ξ (fun b => by
      obtain ⟨ℓ, _, hA⟩ := hPLeaves b
      exact ⟨ℓ, hA⟩)
  have hPSeed : t = 2 → ∃ m : ℕ, m ≤ (∑ b, P.qlen b) ∧ Nonempty (P.Seed ≃ Bits m) := by
    intro h
    have hr₂ : 2 ≤ r := by
      simpa only [r, h] using (show 2 ≤ Nat.clog 2 (2 + 1) by decide)
    have hTeq := hThree h
    subst T
    exact ⟨L.treeSeedBits threeLeafTree 0, three_leaf_seed_le L hr₂ ξ P hPLeaves, hSeed⟩
  have hPComm (h₄ : 4 ≤ n) :
      (P.comm : ℝ) ≤ (2 : ℝ) ^ (stageCommConstant r * loglog n ^ (r + 1)) := by
    apply stage_comm_le h₄ hr (hnum.trans_le hs) P
    dsimp only
    intro b
    obtain ⟨ℓ, _, hA⟩ := hPLeaves b
    refine ⟨ℓ, ?_⟩
    rw [hA.1, hA.2.1, ← Nat.mul_add]
    simpa only [Nat.cast_mul, Nat.cast_add] using hcount ℓ
  have number_leaves (s : ℕ) (h : T.numLeaves = s) :
      ∃ (leaves : Fin s ≃ Fin T.numLeaves) (Q : PIRScheme n s),
        Q.Correct (pirTask n) ∧ Q.TPrivate (s - 1) ∧ Q.LinearAnswers ∧ Q.LinearReconstruction ∧
        (∀ b : Fin s, ∃ ℓ, T.leafDepth (leaves b) = ℓ.val + 1 ∧ L.LeafAnswers ξ Q b ℓ) ∧
        (t = 2 → ∃ m : ℕ, m ≤ (∑ b, Q.qlen b) ∧ Nonempty (Q.Seed ≃ Bits m)) ∧
        (4 ≤ n → (Q.comm : ℝ) ≤ (2 : ℝ) ^ (stageCommConstant r * loglog n ^ (r + 1))) := by
    subst s
    exact ⟨Equiv.refl _, P, hPCorrect, hPPrivacy, hPLinear, hRecon, hPLeaves, hPSeed, hPComm⟩
  obtain ⟨leaves, Q, hQCorrect, hQPrivate, hQLinear, hQRecon, hQLeaves, hQSeed, hQComm⟩ :=
    number_leaves (t + 1) hnum
  refine ⟨G, hG, hL, T, hT, hheight, leaves, e, Q, hQCorrect, ?_, hQLinear, hQRecon, ?_, hQSeed, hQComm⟩
  · simpa only [Nat.add_sub_cancel] using hQPrivate
  · intro b
    obtain ⟨ℓ, hd, hA⟩ := hQLeaves b
    exact ⟨ℓ, hd, hA⟩

end DesignPIR
