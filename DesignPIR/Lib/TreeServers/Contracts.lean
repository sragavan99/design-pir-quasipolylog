import DesignPIR.Lib.TreeBuild.Scheme
import DesignPIR.Statements.ServerTime
import DesignPIR.Lib.Legacy.Statements.ServerTime

/-! Time specifications for programs on the same concrete padded tree scheme. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM Filter TreeBuild

/-- Uniform preprocessing of each leaf, charged against that leaf's exact stored length. -/
def PrepFor {t jStar : ℕ} (cfg : Configuration jStar) (ht : 2 ≤ t) : Prop :=
  ∃ (Kprep : ℝ) (rP : ℕ) (pP : Program Basis.standard rP) (k n₀ : ℕ),
    ∀ n ≥ n₀, ∀ (hn : 2 ≤ n) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n),
      let P := scheme cfg n t hn ht hJ
      ∀ b : Fin (t + 1), RunsWithin pP k n (prepInput P b) (fun W x => pack W (P.prep b x))
        ⌊Kprep * (P.dlen b : ℝ) * Real.logb 2 n⌋₊

/-- Uniform exact lengths for the same preprocessing and messages. -/
def LengthsFor (Klengths : ℝ) {t jStar : ℕ} (cfg : Configuration jStar) (ht : 2 ≤ t) : Prop :=
  ∃ (rL : ℕ) (pL : Program Basis.standard rL) (k n₀ : ℕ),
    ∀ n ≥ n₀, ∀ (hn : 2 ≤ n) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n),
      let P := scheme cfg n t hn ht hJ
      LengthsWithin pL k P ⌊Klengths * t * (2 : ℝ) ^ jStar * (firstTreeStage n : ℝ) ^ 2 *
        P.toPIRScheme.comm⌋₊

/-- The uniform online program answers a leaf within the budget for its depth. -/
def OnlineFor {t jStar : ℕ} (cfg : Configuration jStar) (ht : 2 ≤ t) : Prop :=
  let r := Nat.clog 2 (t + 1)
  ∃ (Cserver : ℝ) (rS : ℕ) (pS : Program Basis.standard rS) (k n₀ : ℕ),
    ∀ n ≥ n₀, ∀ (hn : 2 ≤ n) (hJ : r * jStar < firstTreeStage n),
      let J := firstTreeStage n
      let P := scheme cfg n t hn ht hJ
      ∀ (b : Fin (t + 1)) (ℓ : Fin r), (tree t).leafDepth (leaves t b) = ℓ.val + 1 →
        RunsWithin pS k n (serverInput P b) (fun W x => pack W (P.answer b (P.prep b x.1) x.2))
          ⌊((depirLevelBounds J jStar (ℓ.val + 1)).componentCount : ℝ) *
            (2 : ℝ) ^ (Cserver * (J : ℝ) ^ (2 * ℓ.val + 3))⌋₊

/-- The uniform direct program returns the same leaf answers using linear addresses. -/
def DirectFor (ε : ℝ) {t jStar : ℕ} (cfg : Configuration jStar) (ht : 2 ≤ t) : Prop :=
  ∃ (Kserver Kaddr : ℝ) (rS : ℕ) (pS : Program Basis.standard rS) (k n₀ : ℕ),
    ∀ n ≥ n₀, ∀ (hn : 2 ≤ n) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n),
      let P := scheme cfg n t hn ht hJ
      ServerFromDBWithin pS k P ⌊Kserver * (n : ℝ) ^ (1 + ε)⌋₊ ⌊Kaddr * (n : ℝ)⌋₊

private theorem runs_within_width_mono {α : Type} {r n k k' T : ℕ}
    {p : Program Basis.standard r} {enc f : ℕ → α → List ℕ}
    (hk : k ≤ k') (h : RunsWithin p k n enc f T) : RunsWithin p k' n enc f T :=
  fun W hW => h W ((logWidth_mono hk le_rfl).trans hW)

private theorem server_from_db_width_mono {n s r k k' T A : ℕ}
    {p : Program Basis.standard r} {P : PreprocessedPIRScheme n s}
    (hk : k ≤ k') (h : ServerFromDBWithin p k P T A) : ServerFromDBWithin p k' P T A := by
  intro b
  exact ⟨runs_within_width_mono hk (h b).1,
    fun a W hW hfit => (h b).2 a W ((logWidth_mono hk le_rfl).trans hW) hfit⟩

/-- Combine the three timed programs with the already verified storage, privacy, and
correctness of the one tree scheme. -/
theorem lem_depir_t_time_of_programs (hMask : Statements.lem_joint_mask)
    (hTree : Legacy.Statements.lem_depir_tree) (Klengths : ℝ)
    (cfg : ∀ {jStar : ℕ}, 1 ≤ jStar → Configuration jStar)
    (hprep : ∀ {t jStar : ℕ} (ht : 2 ≤ t) (hj : 1 ≤ jStar), PrepFor (cfg hj) ht)
    (hlen : ∀ {t jStar : ℕ} (ht : 2 ≤ t) (hj : 1 ≤ jStar), LengthsFor Klengths (cfg hj) ht)
    (honline : ∀ {t jStar : ℕ} (ht : 2 ≤ t) (hj : 1 ≤ jStar), OnlineFor (cfg hj) ht) :
    Legacy.Statements.lem_depir_t_time := by
  refine ⟨Klengths, fun t ht ε hε => ?_⟩
  let r := Nat.clog 2 (t + 1)
  let jStar := leastStage t ε hε
  have hj := leastStage_pos t ε hε
  let data := cfg hj
  obtain ⟨Kp, rP, pP, kp, np, hp⟩ := hprep ht hj
  obtain ⟨rL, pL, kl, nl, hl⟩ := hlen ht hj
  obtain ⟨Cs, rS, pS, ks, ns, hs⟩ := honline ht hj
  obtain ⟨nmin, hnmin⟩ := eventually_atTop.1 (eventually_standing ht hε)
  let k := max kp (max kl ks)
  let n₀ := max 2 (max nmin (max np (max nl ns)))
  refine ⟨jStar, tree t, leaves t, Cs, Kp, rS, rP, rL, pS, pP, pL, k, n₀,
    leastStage_spec t ε hε, tree_numLeaves t, tree_height_le t, leaves_val t,
    le_max_left _ _, ?_⟩
  intro n hn
  have hn' := le_of_max_le_right hn
  obtain ⟨hn₄, hJ, hcondition₂, hcondition₃⟩ := hnmin n (le_of_max_le_left hn')
  have hn₂ : 2 ≤ n := by omega
  have hp' := hp n (le_of_max_le_left (le_of_max_le_right hn')) hn₂ hJ
  have hl' := hl n (le_of_max_le_left (le_of_max_le_right (le_of_max_le_right hn'))) hn₂ hJ
  have hs' := hs n (le_of_max_le_right (le_of_max_le_right (le_of_max_le_right hn'))) hn₂ hJ
  let P := scheme data n t hn₂ ht hJ
  refine ⟨hJ, hcondition₂, hcondition₃, P,
    scheme_correct data hn₂ ht hJ hMask, scheme_tPrivate data hn₂ ht hJ,
    scheme_followsMaskedTree data hn₂ ht hJ, ?_, ?_, ?_⟩
  · intro b
    exact runs_within_width_mono (le_max_left _ _) (hp' b)
  · exact runs_within_width_mono ((le_max_left _ _).trans (le_max_right _ _)) hl'
  · intro b
    obtain ⟨ℓ, hd, hq, ha, hs, hx⟩ := scheme_leaf_bounds data hn₂ ht hJ hTree b
    exact ⟨ℓ, hd, hq, ha, hs, hx,
      runs_within_width_mono ((le_max_right _ _).trans (le_max_right _ _)) (hs' b ℓ hd)⟩

/-- The direct server and the preprocessing programs describe the same scheme at the
chosen stage. The standing conditions provide the asymptotic probe and storage conclusion. -/
theorem lem_depir_no_prep_t_time_of_programs
    (hTree : Legacy.Statements.lem_depir_tree) (hCounts : Statements.lem_depir_counts) (Klengths : ℝ)
    (cfg : ∀ {jStar : ℕ}, 1 ≤ jStar → Configuration jStar)
    (hprep : ∀ {t jStar : ℕ} (ht : 2 ≤ t) (hj : 1 ≤ jStar), PrepFor (cfg hj) ht)
    (hlen : ∀ {t jStar : ℕ} (ht : 2 ≤ t) (hj : 1 ≤ jStar), LengthsFor Klengths (cfg hj) ht)
    (hdirect : ∀ {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε),
      DirectFor ε (cfg (leastStage_pos t ε hε)) ht) :
    Legacy.Statements.lem_depir_no_prep_t_time := by
  refine ⟨Klengths, fun t ht ε hε => ?_⟩
  let r := Nat.clog 2 (t + 1)
  let jStar := leastStage t ε hε
  have hj := leastStage_pos t ε hε
  let data := cfg hj
  obtain ⟨Kp, rP, pP, kp, np, hp⟩ := hprep ht hj
  obtain ⟨rL, pL, kl, nl, hl⟩ := hlen ht hj
  obtain ⟨Ks, Ka, rS, pS, ks, ns, hs⟩ := hdirect ht hε
  obtain ⟨nmin, hnmin⟩ := eventually_atTop.1 (eventually_standing ht hε)
  let k := max kp (max kl ks)
  let n₀ := max 2 (max nmin (max np (max nl ns)))
  let α := DepirT.storageExponent r jStar
  refine ⟨α, DepirT.commCoefficient r jStar, (2 : ℝ) ^ α, 2, Ks, Ka, Kp, jStar,
    tree t, leaves t, rS, rP, rL, pS, pP, pL, k, n₀,
    leastStage_spec t ε hε, tree_numLeaves t, tree_height_le t, leaves_val t, le_max_left _ _, ?_⟩
  intro n hn
  have hn' := le_of_max_le_right hn
  obtain ⟨hn₄, hJ, hcondition₂, _⟩ := hnmin n (le_of_max_le_left hn')
  have hn₂ : 2 ≤ n := by omega
  have hp' := hp n (le_of_max_le_left (le_of_max_le_right hn')) hn₂ hJ
  have hl' := hl n (le_of_max_le_left (le_of_max_le_right (le_of_max_le_right hn'))) hn₂ hJ
  have hs' := hs n (le_of_max_le_right (le_of_max_le_right (le_of_max_le_right hn'))) hn₂ hJ
  let P := scheme data n t hn₂ ht hJ
  refine ⟨P, scheme_conclusion hTree hCounts data hn₄ ht hJ hε (leastStage_spec t ε hε).1 hcondition₂,
    scheme_followsMaskedTree data hn₂ ht hJ, ?_, ?_, ?_, ?_⟩
  · intro b
    obtain ⟨ℓ, hd, _, _, hs, _⟩ := scheme_leaf_bounds data hn₂ ht hJ hTree b
    exact ⟨ℓ, hd, hs⟩
  · exact server_from_db_width_mono ((le_max_right _ _).trans (le_max_right _ _)) hs'
  · intro b
    exact runs_within_width_mono (le_max_left _ _) (hp' b)
  · exact runs_within_width_mono ((le_max_left _ _).trans (le_max_right _ _)) hl'

end DesignPIR.Lib.TreeServers
