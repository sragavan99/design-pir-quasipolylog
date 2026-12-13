import DesignPIR.Sanity.WordRAM
import DesignPIR.Statements.ServerTime

/-! # Checks for server time and address bounds -/

namespace DesignPIR.Sanity

open Cslib.WordRAM DesignPIR.WordRAM DesignPIR.WordRAM.Sanity

/-- A correct and private four-bit scheme with a timed preprocessing program and a timed
direct server. The server's time allowance is five steps and its address bound is three. -/
example :
    let P := dlScheme 4
    P.toPIRScheme.Correct (pirTask 4) ∧ P.toPIRScheme.TPrivate 1 ∧
    PrepWithin sliceProg 2 P 5 ∧
    ServerFromDBWithin sliceProg 2 P ⌊(5 / 16 : ℝ) * (4 : ℝ) ^ (1 + 1 : ℝ)⌋₊ ⌊(3 / 4 : ℝ) * 4⌋₊ := by
  have ht : ⌊(5 / 16 : ℝ) * (4 : ℝ) ^ (1 + 1 : ℝ)⌋₊ = 5 := by norm_num
  have ha : ⌊(3 / 4 : ℝ) * 4⌋₊ = 3 := by norm_num
  dsimp only
  rw [ht, ha]
  exact ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, dlScheme_prepWithin 4, dlScheme_serverFromDBWithin 4⟩

/-- The direct server cannot meet a time allowance below five or an address bound below three.
Its execution on the zero database takes five steps and includes a store at address two. -/
theorem sliceProg_bounds {T A : ℕ} (h : ServerFromDBWithin sliceProg 2 (dlScheme 4) T A) :
    5 ≤ T ∧ 3 ≤ A := by
  let a : Bits 4 × Bits 0 := (0, 0)
  have hW : logWidth 2 4 ≤ 6 := by decide
  have hin : serverDBInput (dlScheme 4) 0 6 a = [4, 0, 0] := by decide
  obtain ⟨hfit, m, hrun, htime⟩ := runsWithin_iff.1 (h 0).1 a 6 hW
  have haddr := (h 0).2 a 6 hW hfit
  rw [hin] at hfit hrun haddr
  have hsteps := (executesList_unique (sliceProg_executes (by decide : 2 ≤ 6) hfit) hrun).2
  refine ⟨hsteps ▸ htime, ?_⟩
  let d₀ : Data 2 := .init [4, 0, 0]
  let d₁ := d₀.set 0 3
  let d₂ := d₁.set 1 2
  let d₃ := d₂.set 0 1
  have hprefix : Runs 6 sliceProg (.init [4, 0, 0]) ⟨3, d₃⟩ 3 := by
    refine .head _ ⟨1, d₁⟩ _ _ ?_ (.head _ ⟨2, d₂⟩ _ _ ?_ (.single ?_))
    · exact step_op (p := sliceProg) (s := ⟨0, d₀⟩) (o := .load 0 0) rfl rfl
    · exact step_op (p := sliceProg) (s := ⟨1, d₁⟩) (o := .const 1 2) rfl
        (Data.put_of_fits (by decide : Fits 6 2))
    · exact step_op (p := sliceProg) (s := ⟨2, d₂⟩) (o := Op.bin .sub 0 0 1) rfl
        (Data.put_of_fits (by decide : Fits 6 1))
  exact (haddr ⟨3, d₃⟩ 3 hprefix).2 1 0 rfl

example : ¬ ServerFromDBWithin sliceProg 2 (dlScheme 4) 4 3 := fun h => by
  have := (sliceProg_bounds h).1
  omega

example : ¬ ServerFromDBWithin sliceProg 2 (dlScheme 4) 5 2 := fun h => by
  have := (sliceProg_bounds h).2
  omega


/-! ## The stages and layouts of the server statements -/

/-- At `ε = 1` the least two-server truncation stage of `lem:depir-two-time` is `14`. -/
example : IsLeast {j : ℕ | 1 ≤ j ∧
    (truncationConstant j : ℝ) + 2 * j + 3 ≤ (1 : ℝ) * 2 ^ j} 14 := by
  refine ⟨⟨by norm_num, by norm_num [truncationConstant]⟩, ?_⟩
  rintro j ⟨h1, h2⟩
  by_contra hlt
  push Not at hlt
  interval_cases j <;> norm_num [truncationConstant] at h2

/-- At `t = 2` (`r = 2`) and `ε = 1` the least tree truncation stage of `lem:depir-t-time` is
`18`. -/
example : IsLeast {j : ℕ | 1 ≤ j ∧
    ((Nat.clog 2 (2 + 1) : ℕ) : ℝ) * ((truncationConstant j : ℝ) +
      2 ^ (Nat.clog 2 (2 + 1)) * (2 * j + 3)) ≤ min 1 (1 : ℝ) / 8 * 2 ^ j} 18 := by
  have hr : Nat.clog 2 (2 + 1) = 2 := by decide
  rw [hr]
  refine ⟨⟨by norm_num, by norm_num [truncationConstant]⟩, ?_⟩
  rintro j ⟨h1, h2⟩
  by_contra hlt
  push Not at hlt
  interval_cases j <;> norm_num [truncationConstant] at h2

/-- At `t = 2` and `jStar = 18`, condition (iii) of `lem:depir-t-time`, `c₀ J^(2r+1) ≤ J^(3r)`,
reads `c₀ ≤ J` with `c₀ = 3 + 4 · 2^38`. -/
example :
    let r := 2; let jStar := 18
    r + 1 + (r + 2) * 2 ^ ((jStar + 1) * r) = 3 + 4 * 2 ^ 38 := by
  decide

/-- At `t = 4` (`r = 3`) the tree statements admit any tree with five leaves and height at most
three, for example a root split of `1 | 4` leaves. -/
example :
    let T : ServerTree := .node () .nil (.node () (.node () .nil .nil) (.node () .nil .nil))
    T.numLeaves = 4 + 1 ∧ T.height ≤ Nat.clog 2 (4 + 1) := by
  decide

/-- The per-leaf stored length at depth `1` is the two-server layout size of
`lem:depir-two-time` (catches an off-by-one between `ℓ` and `ℓ + 1`). -/
example (J jStar : ℕ) :
    (depirLevelBounds J jStar (0 + 1)).componentCount *
        2 ^ (truncationBlocks (J - 0 * jStar) jStar *
          summaryLength jStar (2 ^ (depirLevelBounds J jStar 0).alphabetLog)) =
      tabulationPairBound J jStar 2 * 2 ^ (truncationBlocks J jStar * summaryLength jStar 2) := by
  simp [depirLevelBounds]

open DesignPIR.Statements

/-! ## The stored lengths are pinned

In `lem:depir-two-time`, `lem:preprocess-time` and `lem:depir-no-prep-time` the stage and the
stored-length equation fix the stored length of every witness at a given `n`, so the
preprocessing allowance cannot be enlarged by padding the stored string. -/

/-- The query and answer lengths of a scheme of `H_J`. -/
private theorem lagrange_lengths {n J : ℕ} (P : PIRScheme n 2) (h : IsLagrangePIRScheme J P) :
    ∀ b, P.qlen b = Fintype.card (TableCoordinate F2 (lagrangeQueryDictionary J)) ∧
      P.alen b = Fintype.card (TableCoordinate F2 (lagrangeAnswerDictionary J)) := by
  obtain ⟨_, _, qc, ac, _⟩ := h
  intro b
  exact ⟨by simpa using (Fintype.card_congr (qc b)).symm,
    by simpa using (Fintype.card_congr (ac b)).symm⟩

/-- Two witnesses with the same stage set have the same stored lengths. -/
theorem twoServer_dlen_pinned {n jStar jStar' : ℕ} {S : Set ℕ} (hj : IsLeast S jStar)
    (hj' : IsLeast S jStar') (P Q : PreprocessedPIRScheme n 2)
    (hP : IsLagrangePIRScheme (firstTreeStage n) P.toPIRScheme)
    (hQ : IsLagrangePIRScheme (firstTreeStage n) Q.toPIRScheme)
    (hPd : ∀ b : Fin 2, P.dlen b = if firstTreeStage n ≤ jStar then 2 ^ P.qlen b * P.alen b else
      tabulationPairBound (firstTreeStage n) jStar 2 *
        2 ^ (truncationBlocks (firstTreeStage n) jStar * summaryLength jStar 2))
    (hQd : ∀ b : Fin 2, Q.dlen b = if firstTreeStage n ≤ jStar' then 2 ^ Q.qlen b * Q.alen b else
      tabulationPairBound (firstTreeStage n) jStar' 2 *
        2 ^ (truncationBlocks (firstTreeStage n) jStar' * summaryLength jStar' 2)) :
    P.dlen = Q.dlen := by
  have hjj : jStar = jStar' := hj.unique hj'
  subst hjj
  funext b
  have hq : P.qlen b = Q.qlen b := by
    have h1 := (lagrange_lengths _ hP b).1
    have h2 := (lagrange_lengths _ hQ b).1
    simp only [PreprocessedPIRScheme.toPIRScheme] at h1 h2
    rw [h1, h2]
  have ha : P.alen b = Q.alen b := by
    have h1 := (lagrange_lengths _ hP b).2
    have h2 := (lagrange_lengths _ hQ b).2
    simp only [PreprocessedPIRScheme.toPIRScheme] at h1 h2
    rw [h1, h2]
  rw [hPd b, hQd b, hq, ha]

/-- Pad every stored string of a scheme with `m` zeros; answers ignore the padding. -/
private def pad {n s : ℕ} (P : PreprocessedPIRScheme n s) (m : ℕ) : PreprocessedPIRScheme n s where
  slen := P.slen
  dlen b := P.dlen b + m
  qlen := P.qlen
  alen := P.alen
  prep b x := Fin.append (P.prep b x) (fun _ => 0)
  query := P.query
  answer b st q := P.answer b (fun i => st (Fin.castAdd m i)) q
  reconstruct := P.reconstruct

private theorem pad_toPIRScheme {n s : ℕ} (P : PreprocessedPIRScheme n s) (m : ℕ) :
    (pad P m).toPIRScheme = P.toPIRScheme := by
  simp only [PreprocessedPIRScheme.toPIRScheme, pad, Fin.append_left]
  rfl

/-- Padding a two-server witness with zeros keeps `IsLagrangePIRScheme` (it preserves the composed
PIR scheme) but breaks the stored-length equation, whatever `m > 0`. -/
theorem pad_breaks_twoServer_length {n jStar m : ℕ} (hm : 0 < m) (P : PreprocessedPIRScheme n 2)
    (hPd : ∀ b : Fin 2, P.dlen b = if firstTreeStage n ≤ jStar then 2 ^ P.qlen b * P.alen b else
      tabulationPairBound (firstTreeStage n) jStar 2 *
        2 ^ (truncationBlocks (firstTreeStage n) jStar * summaryLength jStar 2)) :
    IsLagrangePIRScheme (firstTreeStage n) (pad P m).toPIRScheme ↔
        IsLagrangePIRScheme (firstTreeStage n) P.toPIRScheme ∧
      ¬ ∀ b : Fin 2, (pad P m).dlen b =
        if firstTreeStage n ≤ jStar then 2 ^ (pad P m).qlen b * (pad P m).alen b else
          tabulationPairBound (firstTreeStage n) jStar 2 *
            2 ^ (truncationBlocks (firstTreeStage n) jStar * summaryLength jStar 2) := by
  rw [pad_toPIRScheme]
  refine ⟨fun h => ⟨h, fun h' => ?_⟩, fun h => h.1⟩
  have e1 := h' 0
  have e2 := hPd 0
  simp only [pad] at e1
  omega



/-! ## Each server's preprocessing allowance is its own

The `t`-server statements bound each server's preprocessing by `Kprep · |DB'_b| · log₂ n` for its
own stored string, not by the total over all leaves. These projections would fail to typecheck if
a statement reverted to the total. -/

/-- The per-leaf preprocessing allowance of `lem:depir-t-time`. -/
example : lem_depir_t_time → ∀ t : ℕ, 2 ≤ t → ∀ ε : ℝ, 0 < ε →
    ∃ (Kprep : ℝ) (rP : ℕ) (pP : Program Basis.standard rP) (k n₀ : ℕ), ∀ n ≥ n₀,
      ∃ P : PreprocessedPIRScheme n (t + 1), ∀ b : Fin (t + 1),
        RunsWithin pP k n (prepInput P b) (fun W x => pack W (P.prep b x))
          ⌊Kprep * (P.dlen b : ℝ) * Real.logb 2 n⌋₊ := by
  rintro ⟨_, hK⟩ t ht ε hε
  obtain ⟨_, _, _, _, Kprep, _, rP, _, _, pP, _, k, n₀, -, -, -, -, -, hn⟩ := hK t ht ε hε
  exact ⟨Kprep, rP, pP, k, n₀, fun n hn' => by
    obtain ⟨-, -, -, P, -, -, -, hprep, -⟩ := hn n hn'
    exact ⟨P, hprep⟩⟩

/-- The per-leaf preprocessing allowance of the `t`-server clause of `lem:preprocess-time`. -/
example : lem_preprocess_time → ∀ t : ℕ, 2 ≤ t → ∀ ε : ℝ, 0 < ε →
    ∃ (Kprep : ℝ) (rP : ℕ) (pP : Program Basis.standard rP) (k n₀ : ℕ), ∀ n ≥ n₀,
      ∃ P : PreprocessedPIRScheme n (t + 1), ∀ b : Fin (t + 1),
        RunsWithin pP k n (prepInput P b) (fun W x => pack W (P.prep b x))
          ⌊Kprep * (P.dlen b : ℝ) * Real.logb 2 n⌋₊ := by
  rintro ⟨-, _, hK⟩ t ht ε hε
  obtain ⟨_, _, _, _, _, _, _, Kprep, rP, _, pP, _, k, n₀, -, -, -, -, -, hn⟩ := hK t ht ε hε
  exact ⟨Kprep, rP, pP, k, n₀, fun n hn' => by
    obtain ⟨P, -, -, -, hprep, -⟩ := hn n hn'
    exact ⟨P, hprep⟩⟩

/-- The per-leaf preprocessing allowance of `lem:depir-no-prep-t-time`. -/
example : lem_depir_no_prep_t_time → ∀ t : ℕ, 2 ≤ t → ∀ ε : ℝ, 0 < ε →
    ∃ (Kprep : ℝ) (rP : ℕ) (pP : Program Basis.standard rP) (k n₀ : ℕ), ∀ n ≥ n₀,
      ∃ P : PreprocessedPIRScheme n (t + 1), ∀ b : Fin (t + 1),
        RunsWithin pP k n (prepInput P b) (fun W x => pack W (P.prep b x))
          ⌊Kprep * (P.dlen b : ℝ) * Real.logb 2 n⌋₊ := by
  rintro ⟨_, hK⟩ t ht ε hε
  obtain ⟨_, _, _, _, _, _, Kprep, _, _, _, _, rP, _, _, pP, _, k, n₀, -, -, -, -, -, hn⟩ :=
    hK t ht ε hε
  exact ⟨Kprep, rP, pP, k, n₀, fun n hn' => by
    obtain ⟨P, -, -, -, -, hprep, -⟩ := hn n hn'
    exact ⟨P, hprep⟩⟩

end DesignPIR.Sanity
