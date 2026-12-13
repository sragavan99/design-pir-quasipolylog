import DesignPIR.Lib.DepirTwo.Bounds
import DesignPIR.Lib.TwoMain.Bounds

/-! # Assembly of the two-server theorem for one family of schemes -/

namespace DesignPIR.Lib.TwoMain

open Cslib.WordRAM DesignPIR.WordRAM

/-- Combine the probe conclusion and the five word-RAM bounds for the same padded
tabulation family. The client programs and their width are fixed before the stage choice. -/
theorem thm_depir_two_on_scheme_of_party_bounds
    (F : (n jStar : ℕ) → 1 ≤ jStar → PreprocessedPIRScheme n 2)
    (hbuild : ∃ Ccomm : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (jStar : ℕ) (hjStar : 1 ≤ jStar),
      IsLeast {j : ℕ | 1 ≤ j ∧ (truncationConstant j : ℝ) + 2 * j + 3 ≤ ε * 2 ^ j} jStar →
      ∃ n₀ : ℕ, ∀ n ≥ n₀,
        let α := DepirTwo.storageExponent ε jStar
        (F n jStar hjStar).DepirTwoConclusion α ε Ccomm ((2 : ℝ) ^ α) ((2 : ℝ) ^ ε))
    (hclient : ∃ (Kclient : ℝ) (rQ rR : ℕ) (pQ : Program Basis.standard rQ)
      (pR : Program Basis.standard rR) (kC : ℕ),
      ∀ (jStar : ℕ) (hjStar : 1 ≤ jStar), ∃ n₀ : ℕ, ∀ n ≥ n₀,
        let P := F n jStar hjStar
        let T := ⌊Kclient * (P.toPIRScheme.comm : ℝ) * lagrangeQueryCap (firstTreeStage n)⌋₊
        ClientQueryWithin pQ kC P T ∧ ClientReconstructWithin pR kC P T)
    (hserver : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (jStar : ℕ) (hjStar : 1 ≤ jStar),
      IsLeast {j : ℕ | 1 ≤ j ∧ (truncationConstant j : ℝ) + 2 * j + 3 ≤ ε * 2 ^ j} jStar →
      ∃ (Kserver : ℝ) (rS : ℕ) (pS : Program Basis.standard rS) (kS n₀ : ℕ),
        ∀ n ≥ n₀, ServerWithin pS kS (F n jStar hjStar) ⌊Kserver * (n : ℝ) ^ ε⌋₊)
    (hprep : ∀ (jStar : ℕ) (hjStar : 1 ≤ jStar),
      ∃ (Kprep : ℝ) (rP : ℕ) (pP : Program Basis.standard rP) (kP n₀ : ℕ), ∀ n ≥ n₀,
        let P := F n jStar hjStar
        PrepWithin pP kP P ⌊Kprep * (P.dlen 0 : ℝ) * Real.logb 2 n⌋₊)
    (hlengths : ∃ Klengths : ℝ, ∀ (jStar : ℕ) (hjStar : 1 ≤ jStar),
      ∃ (rL : ℕ) (pL : Program Basis.standard rL) (kL n₀ : ℕ), ∀ n ≥ n₀,
        let P := F n jStar hjStar
        LengthsWithin pL kL P
          ⌊Klengths * (P.toPIRScheme.comm : ℝ) * lagrangeQueryCap (firstTreeStage n)⌋₊) :
    ∃ (Cα Ccomm Cclient : ℝ) (kC : ℕ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (α Kstorage Kanswer Kserver Kprep : ℝ) (jStar rQ rR rS rP rL : ℕ)
        (hjStar : 1 ≤ jStar) (pQ : Program Basis.standard rQ)
        (pR : Program Basis.standard rR) (pS : Program Basis.standard rS)
        (pP : Program Basis.standard rP) (pL : Program Basis.standard rL) (k n₀ : ℕ),
        IsLeast {j : ℕ | 1 ≤ j ∧ (truncationConstant j : ℝ) + 2 * j + 3 ≤ ε * 2 ^ j} jStar ∧
        α ≤ (2 : ℝ) ^ (Cα * Real.logb 2 (2 / ε) ^ 3) ∧ 2 ≤ n₀ ∧
        ∀ n ≥ n₀,
          let P := F n jStar hjStar
          let T := ⌊(2 : ℝ) ^ (Cclient * loglog n ^ 3)⌋₊
          P.DepirTwoConclusion α ε Ccomm Kstorage Kanswer ∧
          ClientQueryWithin pQ kC P T ∧
          ClientReconstructWithin pR kC P T ∧
          ServerWithin pS k P ⌊Kserver * (n : ℝ) ^ ε⌋₊ ∧
          PrepWithin pP k P ⌊Kprep * (n : ℝ) ^ α * Real.logb 2 n⌋₊ ∧
          LengthsWithin pL k P T := by
  obtain ⟨Cα, hα⟩ := DepirTwo.exists_storageExponent_bound
  obtain ⟨Ccomm, hbuild⟩ := hbuild
  obtain ⟨Kclient, rQ, rR, pQ, pR, kC, hclient⟩ := hclient
  obtain ⟨Klengths, hlengths⟩ := hlengths
  obtain ⟨Cclient, htime⟩ := exists_client_time_exponent (Ccomm + 1) (max Kclient Klengths)
  refine ⟨Cα, Ccomm, Cclient, kC, ?_⟩
  intro ε hε hε1
  obtain ⟨jStar, hleast, hα⟩ := hα ε hε hε1
  have hjStar : 1 ≤ jStar := hleast.1.1
  let α := DepirTwo.storageExponent ε jStar
  obtain ⟨nB, hprobe⟩ := hbuild ε hε hε1 jStar hjStar hleast
  obtain ⟨nC, hclient⟩ := hclient jStar hjStar
  obtain ⟨Kserver, rS, pS, kS, nS, hserver⟩ := hserver ε hε hε1 jStar hjStar hleast
  obtain ⟨Kprep, rP, pP, kP, nP, hprep⟩ := hprep jStar hjStar
  obtain ⟨rL, pL, kL, nL, hlengths⟩ := hlengths jStar hjStar
  let k := max kS (max kP kL)
  let n₀ := max 4 (max nB (max nC (max nS (max nP nL))))
  refine ⟨α, (2 : ℝ) ^ α, (2 : ℝ) ^ ε, Kserver, max Kprep 0 * (2 : ℝ) ^ α,
    jStar, rQ, rR, rS, rP, rL, hjStar, pQ, pR, pS, pP, pL, k, n₀, hleast, hα, ?_, ?_⟩
  · exact (show 2 ≤ 4 by decide).trans (le_max_left _ _)
  intro n hn
  dsimp only [n₀] at hn
  have hn4 : 4 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  let P := F n jStar hjStar
  have hc := hprobe n (by omega)
  have hcomm := DepirTwo.comm_le_of_per_server hn4 (P := P.toPIRScheme) (fun b => (hc.2.2 b).1)
  have hbudget (K : ℝ) (hK : K ≤ max Kclient Klengths) :
      ⌊K * (P.toPIRScheme.comm : ℝ) * lagrangeQueryCap (firstTreeStage n)⌋₊ ≤
        ⌊(2 : ℝ) ^ (Cclient * loglog n ^ 3)⌋₊ := by
    apply le_trans _ (htime n hn4 _ hcomm)
    exact Nat.floor_le_floor (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK (by positivity)) (by positivity))
  obtain ⟨hq, hr⟩ := hclient n (by omega)
  have hT := hbudget Kclient (le_max_left _ _)
  exact ⟨hc, runsWithin_mono hq le_rfl hT, runsWithin_mono hr le_rfl hT,
    fun b => runsWithin_mono (hserver n (by omega) b) (le_max_left _ _) le_rfl,
    prepWithin_of_storage_bound hn2 ((le_max_left kP kL).trans (le_max_right _ _))
      (hc.2.2 0).2.1 (hprep n (by omega)),
    runsWithin_mono (hlengths n (by omega)) ((le_max_right kP kL).trans (le_max_right _ _))
      (hbudget Klengths (le_max_right _ _))⟩

end DesignPIR.Lib.TwoMain
