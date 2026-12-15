import DesignPIR.Lib.TreeClient.QueryBounds
import DesignPIR.Lib.RAddr.Core

/-! Bounds on the tree client workspace and dimension arithmetic at every active cutoff. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM TreeBuild TreeClient TreeServers

/-- Each server sends at least one answer bit. -/
theorem tree_leaves_le_comm {n t jStar : ℕ} (cfg : Configuration jStar)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) :
    t + 1 ≤ (scheme cfg n t hn ht hJ).toPIRScheme.comm := by
  let P := scheme cfg n t hn ht hJ
  calc
    t + 1 = ∑ _ : Fin (t + 1), (1 : ℕ) := by simp
    _ ≤ ∑ b : Fin (t + 1), (P.qlen b + P.alen b) := by
      apply Finset.sum_le_sum
      intro b _
      have hA : 1 ≤ P.alen b := by
        change 1 ≤ (scheme cfg n t hn ht hJ).alen b
        rw [scheme_answerLength]
        exact output_count_pos _ _ _
      omega
    _ = P.toPIRScheme.comm := rfl

/-- The address budget is a fixed polynomial in the same scheme's communication. -/
theorem client_address_bound_eq (C : ℕ) :
    clientAddressBound C 100 3 = 100 * (C + 1) ^ 3 := by
  unfold clientAddressBound
  rw [show (100 : ℝ) * ((C : ℝ) + 1) ^ 3 = ((100 * (C + 1) ^ 3 : ℕ) : ℝ) by
    push_cast
    rfl, Nat.floor_natCast]

/-- The official budget strictly exceeds the entire input, metadata and traversal workspace. -/
theorem tree_client_workspace_lt {n t jStar : ℕ} (cfg : Configuration jStar)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) :
    let C := (scheme cfg n t hn ht hJ).toPIRScheme.comm
    40 * (t + 1) * (C + 1) < clientAddressBound C 100 3 := by
  dsimp only
  let C := (scheme cfg n t hn ht hJ).toPIRScheme.comm
  change 40 * (t + 1) * (C + 1) < clientAddressBound C 100 3
  rw [client_address_bound_eq]
  have hC := tree_leaves_le_comm cfg hn ht hJ
  change t + 1 ≤ C at hC
  have hpow : (C + 1) ^ 2 ≤ (C + 1) ^ 3 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  calc
    _ ≤ 40 * (C + 1) * (C + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hC.trans (Nat.le_succ _)))
    _ = 40 * (C + 1) ^ 2 := by ring
    _ ≤ 40 * (C + 1) ^ 3 := Nat.mul_le_mul_left _ hpow
    _ < 100 * (C + 1) ^ 3 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)

/-- The arithmetic in the stage and client metadata fits at the address-admitted word
lengths, including when the communication is larger than the database. -/
theorem tree_client_setup_fits {W n t jStar : ℕ} (cfg : Configuration jStar)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hW : n + clientAddressBound (scheme cfg n t hn ht hJ).toPIRScheme.comm 100 3 ≤ 2 ^ W) :
    Fits W n ∧ Fits W (2 ^ (firstTreeStage n + 1)) ∧
      (∀ level < (tree t).height, MessageDimensionsFit W (firstTreeStage n) jStar level) ∧
      (∀ count ∈ depthWeights (tree t), Fits W count) ∧
      Fits W (seedLength (firstTreeStage n) jStar (tree t) 0) := by
  let C := (scheme cfg n t hn ht hJ).toPIRScheme.comm
  let J := firstTreeStage n
  change n + clientAddressBound C 100 3 ≤ 2 ^ W at hW
  have hLeaves : t + 1 ≤ C := tree_leaves_le_comm cfg hn ht hJ
  have hClog : 1 ≤ Nat.clog 2 (t + 1) := Nat.clog_pos (by decide) (by omega)
  have hStarJ : jStar ≤ J :=
    (Nat.le_mul_of_pos_left jStar hClog).trans hJ.le
  have hWidth : lagrangeWidth J ≤ C :=
    (level_lengths_le_comm cfg hn ht hJ (level := 0) (Nat.zero_le _)).1
  have hPow : 2 ^ (J + 1) ≤ C + 1 := by
    have hp : 0 < 2 ^ (J + 1) := by positivity
    unfold lagrangeWidth at hWidth
    omega
  have hJComm : J ≤ C := by
    have hj : J < 2 ^ (J + 1) := (Nat.lt_succ_self J).trans (Nat.lt_two_pow_self (n := J + 1))
    omega
  have hDegree (level : ℕ) : selectorDegree jStar level + 2 ≤ 3 * (C + 1) := by
    have he := (selectorDegree_le jStar level).trans
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ_of_le hStarJ)).trans hPow)
    omega
  have hFit (v : ℕ) (hv : v ≤ 3 * (C + 1) ^ 3) : Fits W v := by
    apply RAddr.fits_of_address_admission hW
    have hlt : 3 * (C + 1) ^ 3 < clientAddressBound C 100 3 := by
      rw [client_address_bound_eq]
      exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    exact (hv.trans_lt hlt).trans_le (Nat.le_add_left _ _)
  have hSmall (v : ℕ) (hv : v ≤ C + 1) : v ≤ 3 * (C + 1) ^ 3 := by
    have hp : (C + 1) ^ 1 ≤ (C + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    rw [pow_one] at hp
    omega
  have hProduct (a b : ℕ) (ha : a ≤ C) (hb : b ≤ C) : Fits W (a * (b + 1)) := by
    apply hFit
    have hle := Nat.mul_le_mul (ha.trans (Nat.le_succ _)) (Nat.add_le_add_right hb 1)
    rw [← pow_two] at hle
    have hp : (C + 1) ^ 2 ≤ (C + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    exact hle.trans (hp.trans (Nat.le_mul_of_pos_left _ (by decide)))
  refine ⟨?_, hFit _ (hSmall _ hPow), ?_, ?_, ?_⟩
  · apply RAddr.fits_of_address_admission hW
    apply Nat.lt_add_of_pos_right
    rw [client_address_bound_eq]
    positivity
  · intro level hLevel
    have hN := (level_lengths_le_comm cfg hn ht hJ hLevel.le).1
    have hQ := (level_lengths_le_comm cfg hn ht hJ hLevel).1
    have hR := (level_lengths_le_comm cfg hn ht hJ hLevel).2
    have hA : answerWeightCount J jStar level ≤ C :=
      (Nat.le_mul_of_pos_left _ (output_count_pos J jStar level)).trans hR
    have hCaps : (selectorDegree jStar level + 2) * (J + 1) ^ 2 ≤ 3 * (C + 1) ^ 3 := calc
      _ ≤ (3 * (C + 1)) * (C + 1) ^ 2 :=
        Nat.mul_le_mul (hDegree _) (Nat.pow_le_pow_left (Nat.succ_le_succ hJComm) _)
      _ = _ := by ring
    exact ⟨hFit _ hCaps, hProduct _ _ hQ hN, hProduct _ _ hA hN, hFit _ (hSmall _ (hR.trans (Nat.le_succ _)))⟩
  · intro count hCount
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hCount
    have hLen : (internalDepths (tree t) 0).length = t := by
      rw [internal_depths_length, tree_numNodes]
    apply hFit _ (hSmall _ ?_)
    exact (List.count_le_length.trans hLen.le).trans (by omega)
  · rw [← scheme_seedLength cfg hn ht hJ]
    apply hFit
    have hs : (scheme cfg n t hn ht hJ).slen ≤ t * C :=
      scheme_seedLength_le_mul_comm cfg hn ht hJ
    have htc := Nat.mul_le_mul (show t ≤ C + 1 by omega) (show C ≤ C + 1 from Nat.le_succ C)
    rw [← pow_two] at htc
    have hsq : (C + 1) ^ 2 ≤ (C + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    exact hs.trans (htc.trans (hsq.trans (Nat.le_mul_of_pos_left _ (by decide))))

end DesignPIR.Lib.RTreeTime
