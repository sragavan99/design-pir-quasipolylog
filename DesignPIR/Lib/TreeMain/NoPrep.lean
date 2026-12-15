import DesignPIR.Lib.TreeMain.Assembly
import DesignPIR.Lib.TwoBuild.Client
import DesignPIR.Lib.DepirTwo.Assembly

/-! Add a direct server to an already timed scheme, without changing the scheme. -/

namespace DesignPIR.Lib.TreeMain

open Cslib.WordRAM DesignPIR.WordRAM Filter

/-- The identity-storage family uses the same tower equations for all exponents `ε`. -/
theorem directScheme_conclusion (hLag : Legacy.Statements.cor_lagrange_tower) :
    ∃ (Ccomm : ℝ) (n₀ : ℕ), 2 ≤ n₀ ∧ ∀ n ≥ n₀,
      let P := TwoBuild.directScheme n
      P.toPIRScheme.Correct (pirTask n) ∧ P.toPIRScheme.TPrivate 1 ∧
      ∀ b : Fin 2, ((P.qlen b + P.alen b : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Ccomm * loglog n ^ 3) := by
  obtain ⟨C, n₀, _, hn₀, hbounds⟩ := DepirTwo.lagrange_tower_bounds hLag
  refine ⟨C, n₀, hn₀, fun n hn => ?_⟩
  exact (hbounds n hn).2.2 _ (TwoBuild.directScheme_isLagrange n)

/-- An additional direct program preserves every conclusion and program on the fixed family.
Only the shared minimum width and the database threshold may need to grow. -/
theorem with_direct_servers {t : ℕ} {R : ℕ → Prop}
    (F : ∀ n, R n → PreprocessedPIRScheme n (t + 1)) {ε α Ccomm Kstorage Kanswer : ℝ}
    (htimed :
      ∃ (Cclient Kserver Kprep : ℝ) (rQ rR rS rP rL : ℕ)
        (pQ : Program Basis.standard rQ) (pR : Program Basis.standard rR)
        (pS : Program Basis.standard rS) (pP : Program Basis.standard rP)
        (pL : Program Basis.standard rL) (k kC n₀ : ℕ), 2 ≤ n₀ ∧
        ∀ n ≥ n₀, ∃ hn : R n,
          let P := F n hn
          let depth := Nat.clog 2 (t + 1)
          let clientTime := ⌊(2 : ℝ) ^ (Cclient * loglog n ^ (2 * depth + 1))⌋₊
          P.DepirTConclusion α ε Ccomm Kstorage Kanswer ∧
          ClientQueryWithin pQ kC P clientTime ∧
          ClientReconstructWithin pR kC P clientTime ∧
          ServerWithin pS k P ⌊Kserver * (n : ℝ) ^ ε⌋₊ ∧
          PrepWithin pP k P ⌊Kprep * (n : ℝ) ^ α * Real.logb 2 n⌋₊ ∧
          LengthsWithin pL k P clientTime)
    (hdirect :
      ∃ (Kdirect Kaddr : ℝ) (rD : ℕ) (pD : Program Basis.standard rD) (kD : ℕ),
        ∀ᶠ n in atTop, ∀ hn : R n,
          ServerFromDBWithin pD kD (F n hn) ⌊Kdirect * (n : ℝ) ^ (1 + ε)⌋₊ ⌊Kaddr * n⌋₊) :
    ∃ (Cclient Kserver Kprep Kdirect Kaddr : ℝ) (rQ rR rS rP rL rD : ℕ)
      (pQ : Program Basis.standard rQ) (pR : Program Basis.standard rR)
      (pS : Program Basis.standard rS) (pP : Program Basis.standard rP)
      (pL : Program Basis.standard rL) (pD : Program Basis.standard rD)
      (k kC n₀ : ℕ), 2 ≤ n₀ ∧
      ∀ n ≥ n₀, ∃ hn : R n,
        let P := F n hn
        let depth := Nat.clog 2 (t + 1)
        let clientTime := ⌊(2 : ℝ) ^ (Cclient * loglog n ^ (2 * depth + 1))⌋₊
        P.DepirTConclusion α ε Ccomm Kstorage Kanswer ∧
        ClientQueryWithin pQ kC P clientTime ∧
        ClientReconstructWithin pR kC P clientTime ∧
        ServerWithin pS k P ⌊Kserver * (n : ℝ) ^ ε⌋₊ ∧
        PrepWithin pP k P ⌊Kprep * (n : ℝ) ^ α * Real.logb 2 n⌋₊ ∧
        LengthsWithin pL k P clientTime ∧
        ServerFromDBWithin pD k P ⌊Kdirect * (n : ℝ) ^ (1 + ε)⌋₊ ⌊Kaddr * n⌋₊ := by
  obtain ⟨Cclient, Kserver, Kprep, rQ, rR, rS, rP, rL, pQ, pR, pS, pP, pL,
    k, kC, n₀, hn₀, htimed⟩ := htimed
  obtain ⟨Kdirect, Kaddr, rD, pD, kD, hdirect⟩ := hdirect
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 hdirect
  refine ⟨Cclient, Kserver, Kprep, Kdirect, Kaddr, rQ, rR, rS, rP, rL, rD,
    pQ, pR, pS, pP, pL, pD, max k kD, kC, max n₀ n₁,
    hn₀.trans (le_max_left _ _), fun n hn => ?_⟩
  obtain ⟨hR, hconcl, hq, hr, hs, hp, hl⟩ := htimed n (le_of_max_le_left hn)
  exact ⟨hR, hconcl, hq, hr,
    fun b => TwoMain.runsWithin_mono (hs b) (le_max_left _ _) le_rfl,
    fun b => TwoMain.runsWithin_mono (hp b) (le_max_left _ _) le_rfl,
    TwoMain.runsWithin_mono hl (le_max_left _ _) le_rfl,
    serverFromDBWithin_mono (hn₁ n (le_of_max_le_right hn) hR) (le_max_right _ _) le_rfl le_rfl⟩

/-- The timed two-server family at a lower exponent also witnesses the depth-one
corollary when equipped with a direct program for that family. -/
theorem depth_one_with_direct {ε' ε α Ccomm Cclient Ks Ka Kserver Kprep Kdirect Kaddr : ℝ}
    {rQ rR rS rP rL rD k kC kD nT nD : ℕ} {pQ : Program Basis.standard rQ}
    {pR : Program Basis.standard rR} {pS : Program Basis.standard rS} {pP : Program Basis.standard rP}
    {pL : Program Basis.standard rL} {pD : Program Basis.standard rD}
    (F : (n : ℕ) → PreprocessedPIRScheme n 2) (hε : ε' ≤ ε)
    (htimed : ∀ n ≥ nT,
      let P := F n
      let clientTime := ⌊(2 : ℝ) ^ (Cclient * loglog n ^ 3)⌋₊
      P.DepirTwoConclusion α ε' Ccomm Ks Ka ∧
      ClientQueryWithin pQ kC P clientTime ∧
      ClientReconstructWithin pR kC P clientTime ∧
      ServerWithin pS k P ⌊Kserver * (n : ℝ) ^ ε'⌋₊ ∧
      PrepWithin pP k P ⌊Kprep * (n : ℝ) ^ α * Real.logb 2 n⌋₊ ∧
      LengthsWithin pL k P clientTime)
    (hdirect : ∀ n ≥ nD, ServerFromDBWithin pD kD (F n)
      ⌊Kdirect * (n : ℝ) ^ (1 + ε')⌋₊ ⌊Kaddr * n⌋₊) :
    ∀ n ≥ max 4 (max nT nD),
      let P := F n
      let depth := Nat.clog 2 (1 + 1)
      let clientTime := ⌊(2 : ℝ) ^ (Cclient * loglog n ^ (2 * depth + 1))⌋₊
      P.DepirTConclusion α ε (Ccomm + 1) Ks (max Ka 0) ∧
      ClientQueryWithin pQ kC P clientTime ∧
      ClientReconstructWithin pR kC P clientTime ∧
      ServerWithin pS (max k kD) P ⌊max Kserver 0 * (n : ℝ) ^ ε⌋₊ ∧
      PrepWithin pP (max k kD) P ⌊Kprep * (n : ℝ) ^ α * Real.logb 2 n⌋₊ ∧
      LengthsWithin pL (max k kD) P clientTime ∧
      ServerFromDBWithin pD (max k kD) P ⌊max Kdirect 0 * (n : ℝ) ^ (1 + ε)⌋₊ ⌊Kaddr * n⌋₊ := by
  intro n hn
  obtain ⟨hconcl, hq, hr, hs, hp, hl⟩ := htimed n (by omega)
  have he3 : 2 * Nat.clog 2 (1 + 1) + 1 = 3 := by decide
  simp only [he3]
  refine ⟨DepirT.depirTConclusion_of_two (by omega) (F n) hε hconcl, hq, hr, ?_,
    fun b => TwoMain.runsWithin_mono (hp b) (le_max_left _ _) le_rfl,
    TwoMain.runsWithin_mono hl (le_max_left _ _) le_rfl, ?_⟩
  · intro b
    exact TwoMain.runsWithin_mono (hs b) (le_max_left _ _)
      (Nat.floor_le_floor (mul_rpow_le_max_zero (by omega) hε))
  · exact serverFromDBWithin_mono (hdirect n (by omega)) (le_max_right _ _)
      (Nat.floor_le_floor (mul_rpow_le_max_zero (by omega) (add_le_add (le_refl (1 : ℝ)) hε))) le_rfl

end DesignPIR.Lib.TreeMain
