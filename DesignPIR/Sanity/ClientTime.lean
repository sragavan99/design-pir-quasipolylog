import DesignPIR.Sanity.WordRAM
import DesignPIR.Statements.ClientTime

/-! # Checks for the client running-time statements -/

namespace DesignPIR.Sanity

open Cslib.WordRAM DesignPIR.WordRAM DesignPIR.WordRAM.Sanity

private theorem timeAtLargeWidths {α : Type} {r n B T : ℕ} {p : Program Basis.standard r}
    {input output : ℕ → α → List ℕ} (h : RunsWithinAddressBound p n B input output T) :
    RunsWithin p (n + B) n input output T := by
  intro W hW
  have hWB : n + B ≤ W := by
    calc
      n + B = (n + B) * 1 := by simp
      _ ≤ logWidth (n + B) n := Nat.mul_le_mul_left _ (Nat.succ_pos _)
      _ ≤ W := hW
  have hRun := h W (hWB.trans W.lt_two_pow_self.le)
  exact ⟨hRun.1, hRun.2.1⟩

/-- At two values of `ε` the client maps and lengths agree even though the
preprocessing layout and the address allowances for the client-lengths program can differ. -/
example (h : Statements.lem_client_time_1) (ε ε' : ℝ)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hε' : 0 < ε') (hε₁' : ε' ≤ 1) :
    ∃ (α α' Ccomm Kstorage Kstorage' Kanswer Kanswer' : ℝ) (N : ℕ),
      2 ≤ N ∧ ∀ n ≥ N, ∃ P Q : CommonPreprocessedPIRScheme n 2,
        P.DepirTwoConclusion α ε Ccomm Kstorage Kanswer ∧
        Q.DepirTwoConclusion α' ε' Ccomm Kstorage' Kanswer' ∧
        P.slen = Q.slen ∧ P.qlen = Q.qlen ∧ P.alen = Q.alen ∧
        HEq P.query Q.query ∧ HEq P.reconstruct Q.reconstruct := by
  obtain ⟨_, Ccomm, _, _, _, _, _, _, _, _, _, hUniform⟩ := h
  obtain ⟨α, Kstorage, Kanswer, _, _, _, _, N, _, _, _, hN, hAt⟩ := hUniform ε hε hε₁
  obtain ⟨α', Kstorage', Kanswer', _, _, _, _, N', _, _, _, _, hAt'⟩ := hUniform ε' hε' hε₁'
  refine ⟨α, α', Ccomm, Kstorage, Kstorage', Kanswer, Kanswer', max N N',
    hN.trans (le_max_left _ _), ?_⟩
  intro n hn
  have hnN := (le_max_left N N').trans hn
  have hnN' := (le_max_right N N').trans hn
  obtain ⟨P, _, _, _, hP, _, hQP, hRP, hLP, _, _⟩ := hAt n (hN.trans hnN)
  obtain ⟨Q, _, _, _, hQ, _, hQQ, hRQ, hLQ, _, _⟩ := hAt' n (hN.trans hnN)
  exact ⟨P, Q, hP hnN, hQ hnN', client_fixed P.toPreprocessedPIRScheme Q.toPreprocessedPIRScheme
    (timeAtLargeWidths hLP) (timeAtLargeWidths hLQ) (timeAtLargeWidths hQP) (timeAtLargeWidths hQQ)
    (timeAtLargeWidths hRP) (timeAtLargeWidths hRQ)⟩

/-- With three leaves and `jStar = 1`, the stage at `n = 128` equals the cutoff and the stage
at `n = 129` is above it. At `n = 129` the shallow leaf's table uses four terminal blocks and
a deeper leaf's table uses two. -/
example :
    let T : ServerTree := .node () (.node () .nil .nil) .nil
    let r := Nat.clog 2 3
    let jStar := 1
    let J := firstTreeStage 129
    let shallowParent := T.leafDepth ⟨2, by decide⟩ - 1
    let deepParent := T.leafDepth ⟨0, by decide⟩ - 1
    firstTreeStage 128 = 2 ∧ r * jStar = firstTreeStage 128 ∧
    J = 3 ∧ r * jStar < J ∧
    truncationBlocks (J - shallowParent * jStar) jStar = 4 ∧
    truncationBlocks (J - deepParent * jStar) jStar = 2 := by
  decide

/-- The database-returning scheme on four bits has eight bits of total communication and
fits the illustrative budget `2 C k_J`. The budget `C k_J` is too small for its reconstruction
program, which takes fourteen steps. -/
example :
    let P := dlScheme 4
    let C := P.toPIRScheme.comm
    let kJ := lagrangeQueryCap (firstTreeStage 4)
    ClientQueryWithin emptyProg 3 P ⌊2 * (C : ℝ) * kJ⌋₊ ∧
    ClientReconstructWithin bitProg 3 P ⌊2 * (C : ℝ) * kJ⌋₊ ∧
    ¬ ClientReconstructWithin bitProg 3 P ⌊(C : ℝ) * kJ⌋₊ := by
  have hComm : (dlScheme 4).toPIRScheme.comm = 8 := by decide
  have hCap : lagrangeQueryCap (firstTreeStage 4) = 1 := by decide
  dsimp only
  rw [hComm, hCap]
  norm_num
  refine ⟨runsWithin_iff.2 ?_, runsWithin_iff.2 ?_, ?_⟩
  · intro a W hW
    have hW' := (logWidth_mono (by decide : 2 ≤ 3) (le_refl 4)).trans hW
    obtain ⟨hfit, m, hm, ht⟩ := runsWithin_iff.1 (dlScheme_clientQueryWithin 4) a W hW'
    exact ⟨hfit, m, hm, ht.trans (by decide)⟩
  · intro a W hW
    obtain ⟨hfit, m, hm, ht⟩ := runsWithin_iff.1 (dlScheme_clientReconstructWithin 4) a W hW
    exact ⟨hfit, m, hm, ht.trans (by decide)⟩
  · intro hFast
    let a : Fin 4 × Bits 0 × (Fin 2 → Bits 4) := (0, 0, 0)
    obtain ⟨_, m, hm, ht⟩ := runsWithin_iff.1 hFast a 9 (by decide)
    have hInput : reconstructInput (dlScheme 4) 9 a = [4, 0, 0, 0] := by decide
    rw [hInput] at hm
    have hActual : ExecutesList 9 bitProg (.init [4, 0, 0, 0]) [0] 14 :=
      bitProg_executes (u := [0]) (v := [0]) (by decide) (by decide) (by decide)
    have := (executesList_unique hm hActual).2
    omega


open DesignPIR DesignPIR.Statements

/-! ## Part (1): the allowance depends on `n` alone

`IsLagrangePIRScheme J` fixes the client's lengths, hence the communication `C` in the client
allowance; the allowance cannot be inflated by the choice of the scheme. -/

/-- The query and answer lengths of a scheme of `H_J`. -/
private theorem lagrange_lengths {n J : ℕ} (P : PIRScheme n 2) (h : IsLagrangePIRScheme J P) :
    ∀ b, P.qlen b = Fintype.card (TableCoordinate F2 (lagrangeQueryDictionary J)) ∧
      P.alen b = Fintype.card (TableCoordinate F2 (lagrangeAnswerDictionary J)) := by
  obtain ⟨_, _, qc, ac, _⟩ := h
  intro b
  exact ⟨by simpa using (Fintype.card_congr (qc b)).symm,
    by simpa using (Fintype.card_congr (ac b)).symm⟩

theorem lagrange_comm {n J : ℕ} (P Q : PIRScheme n 2) (hP : IsLagrangePIRScheme J P)
    (hQ : IsLagrangePIRScheme J Q) : P.comm = Q.comm := by
  unfold Scheme.comm
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [(lagrange_lengths P hP b).1, (lagrange_lengths P hP b).2,
    (lagrange_lengths Q hQ b).1, (lagrange_lengths Q hQ b).2]

/-- The seed length is pinned too (the seed is identified with the query table family). -/
private theorem lagrange_slen {n J : ℕ} (P : PreprocessedPIRScheme n 2)
    (h : IsLagrangePIRScheme J P.toPIRScheme) :
    P.slen = Fintype.card (TableCoordinate F2 (lagrangeQueryDictionary J)) := by
  obtain ⟨_, st, _, _, _⟩ := h
  have h1 : Fintype.card (Bits P.slen) =
      Fintype.card (TableCoordinate F2 (lagrangeQueryDictionary J) → F2) :=
    Fintype.card_congr (st : Bits P.slen ≃ _)
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h1
  exact Nat.pow_right_injective (le_refl 2) h1

/-- So even without `ClientLengthsWithin`, two witnesses of part (1) at the same `n` (for two
values of `ε`) have the same client lengths: the client-lengths program is redundant for
uniformity here, though it adds the claim that the lengths are computed within the bound. -/
theorem clientLengths_pinned {n J : ℕ} (P Q : PreprocessedPIRScheme n 2)
    (hP : IsLagrangePIRScheme J P.toPIRScheme) (hQ : IsLagrangePIRScheme J Q.toPIRScheme) :
    clientLengths P = clientLengths Q := by
  have hq : P.qlen = Q.qlen := funext fun b => by
    have := (lagrange_lengths _ hP b).1
    have := (lagrange_lengths _ hQ b).1
    simp_all [PreprocessedPIRScheme.toPIRScheme]
  have ha : P.alen = Q.alen := funext fun b => by
    have := (lagrange_lengths _ hP b).2
    have := (lagrange_lengths _ hQ b).2
    simp_all [PreprocessedPIRScheme.toPIRScheme]
  simp [clientLengths, lagrange_slen P hP, lagrange_slen Q hQ, hq, ha]

/-- The communication bounds refer to the actual leaf depths of the balanced
tree, and preprocessing costs use the common string length. -/
example (h : lem_client_time_2) (t jStar : ℕ) (ht : 2 ≤ t) (hj : 1 ≤ jStar) :
    let T := timingBalancedTree (t + 1)
    ∃ (hLeaves : T.numLeaves = t + 1) (Kprep Kaddr : ℝ)
      (rP : ℕ) (pP : Program Basis.standard rP) (n₀ : ℕ),
      2 ≤ n₀ ∧ ∀ n ≥ n₀,
        ∃ (P : CommonPreprocessedPIRScheme n (t + 1)) (L : LeafTableLayout n (t + 1)),
          P.FollowsCanonicalTreeAt L jStar ∧
          P.toPIRScheme.comm ≤ ∑ b : Fin (t + 1),
            ((depirLevelBounds (firstTreeStage n) jStar
                (T.leafDepth (timingLeafNumber hLeaves b))).targetLength +
             (depirLevelBounds (firstTreeStage n) jStar
                (T.leafDepth (timingLeafNumber hLeaves b))).outputCount) ∧
          PrepWithinAddressBound pP P (storedAddressBound n L.storageLength Kaddr)
            ⌊Kprep * (L.storageLength : ℝ) * Real.logb 2 n⌋₊ := by
  obtain ⟨_, _, _, hU⟩ := h
  obtain ⟨hLeaves, Kprep, Kaddr, _, _, rP, _, n₀, _, _, pP, _, _, hN, hAt⟩ := hU t jStar ht hj
  refine ⟨hLeaves, Kprep, Kaddr, rP, pP, n₀, hN, fun n hn => ?_⟩
  obtain ⟨hRange, hTree⟩ := hAt n (hN.trans hn)
  obtain ⟨P, L, hStored, _, _, hCanonical, _, _, hPrep, _, hB⟩ := hTree (hRange hn)
  refine ⟨P, L, hCanonical, ?_, by simpa only [hStored] using hPrep⟩
  unfold Scheme.comm
  refine Finset.sum_le_sum fun b _ => ?_
  obtain ⟨ℓ, hDepth, hq, ha, _⟩ := hB b
  change P.qlen b + P.alen b ≤ _
  rw [hDepth]
  exact Nat.add_le_add hq ha

end DesignPIR.Sanity
