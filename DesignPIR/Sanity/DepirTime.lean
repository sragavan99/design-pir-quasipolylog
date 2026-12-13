import DesignPIR.Sanity.WordRAM
import DesignPIR.Statements.DepirTime
import DesignPIR.Statements.Depir

/-! # Checks combining the probe and word-RAM predicates -/

namespace DesignPIR.Sanity

open Cslib.WordRAM DesignPIR.WordRAM DesignPIR.WordRAM.Sanity

/-- Write the lengths `[0, 0, 0, 4, 4, 4, 4]` of the four-bit database-returning scheme.
Addresses `2` and `3` are already zero. -/
private def dlFourLengthsCode : Code Basis.standard 2 :=
  .seq (headerCode 7) <| .seq (.op (.const 0 1)) <| .seq (.op (.store 0 1)) <|
    .seq (.op (.const 1 4)) <| .seq (.op (.const 0 4)) <| .seq (.op (.store 0 1)) <|
    .seq (.op (.const 0 5)) <| .seq (.op (.store 0 1)) <|
    .seq (.op (.const 0 6)) <| .seq (.op (.store 0 1)) <|
    .seq (.op (.const 0 7)) <| .seq (.op (.store 0 1)) (.op (.const 0 0))

private theorem dl_four_lengths_executes {W : ℕ} (hW : logWidth 3 4 ≤ W) :
    ExecutesList W (dlFourLengthsCode.program 0) (.init [4]) (schemeLengths (dlScheme 4)) 15 := by
  have hf : ∀ v, v ≤ 7 → Fits W v := fun v hv => fits_le_seven le_rfl hW hv
  have he := Exec.seq (headerCode_exec (x := (Data.init [4] : Data 2)) rfl (hf 7 le_rfl)) <|
    Exec.seq (Exec.const (d := 0) (hf 1 (by decide))) <| Exec.seq (Exec.store (a := 0) (s := 1)) <|
    Exec.seq (Exec.const (d := 1) (hf 4 (by decide))) <|
    Exec.seq (Exec.const (d := 0) (hf 4 (by decide))) <| Exec.seq (Exec.store (a := 0) (s := 1)) <|
    Exec.seq (Exec.const (d := 0) (hf 5 (by decide))) <| Exec.seq (Exec.store (a := 0) (s := 1)) <|
    Exec.seq (Exec.const (d := 0) (hf 6 (by decide))) <| Exec.seq (Exec.store (a := 0) (s := 1)) <|
    Exec.seq (Exec.const (d := 0) (hf 7 le_rfl)) <| Exec.seq (Exec.store (a := 0) (s := 1)) <|
    Exec.const (d := 0) (hf 0 (by decide))
  exact he.executesList 0 (hf 7 le_rfl)

private theorem dl_four_lengths_within : LengthsWithin (dlFourLengthsCode.program 0) 3 (dlScheme 4) 15 := by
  refine runsWithin_iff.2 fun _ W hW => ⟨inputFits_n (by decide) hW, 15, ?_, le_rfl⟩
  exact dl_four_lengths_executes hW

private theorem runsWithin_mono {α : Type} {r n k k' T T' : ℕ} {p : Program Basis.standard r}
    {enc f : ℕ → α → List ℕ} (h : RunsWithin p k n enc f T) (hk : k ≤ k') (hT : T ≤ T') :
    RunsWithin p k' n enc f T' := by
  intro W hW
  obtain ⟨hfit, hrun⟩ := h W ((logWidth_mono hk le_rfl).trans hW)
  exact ⟨hfit, hrun.mono (fun _ _ => hT) (fun _ _ hw => hw)⟩

private theorem log_two_four : Real.logb 2 4 = 2 := by
  have htwo : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow, htwo]
  norm_num

private theorem loglog_four : loglog 4 = 1 := by
  change Real.logb 2 (Real.logb 2 4) = 1
  rw [log_two_four]
  exact Real.logb_self_eq_one (by norm_num)

/-- On four records, the database-returning scheme meets the probe conclusion together with
all five word-RAM predicates for the same scheme, here with one word-length constant (`kC = k =
3`). -/
example :
    let P := dlScheme 4
    let clientTime := ⌊(2 : ℝ) ^ (5 * loglog 4 ^ 3)⌋₊
    P.DepirTwoConclusion 1 1 2 1 1 ∧
      ClientQueryWithin emptyProg 3 P clientTime ∧
      ClientReconstructWithin bitProg 3 P clientTime ∧
      ServerWithin sliceProg 3 P ⌊2 * (4 : ℝ) ^ (1 : ℝ)⌋₊ ∧
      PrepWithin sliceProg 3 P ⌊(4 : ℝ) ^ (1 : ℝ) * Real.logb 2 4⌋₊ ∧
      LengthsWithin (dlFourLengthsCode.program 0) 3 P clientTime := by
  dsimp only
  have hclient : ⌊(2 : ℝ) ^ (5 * loglog 4 ^ 3)⌋₊ = 32 := by norm_num [loglog_four]
  have hserver : ⌊2 * (4 : ℝ) ^ (1 : ℝ)⌋₊ = 8 := by norm_num
  have hprep : ⌊(4 : ℝ) ^ (1 : ℝ) * Real.logb 2 4⌋₊ = 8 := by norm_num [log_two_four]
  rw [hclient, hserver, hprep]
  refine ⟨?_, runsWithin_mono (dlScheme_clientQueryWithin 4) (by decide) (by decide),
    runsWithin_mono (dlScheme_clientReconstructWithin 4) le_rfl (by decide),
    fun b => runsWithin_mono (dlScheme_serverWithin 4 b) (by decide) (by decide),
    fun b => runsWithin_mono (dlScheme_prepWithin 4 b) (by decide) (by decide),
    runsWithin_mono dl_four_lengths_within le_rfl (by decide)⟩
  refine ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun b => ⟨?_, ?_, 4, 0, ?_, ?_, ?_⟩⟩
  · change (4 : ℝ) ≤ (2 : ℝ) ^ (2 * loglog 4 ^ 3)
    norm_num [loglog_four]
  · change (4 : ℝ) ≤ 1 * (4 : ℝ) ^ (1 : ℝ)
    norm_num
  · norm_num
  · norm_num
  · exact ⟨fun _ i => i, ⟨fun i => i.elim0, fun i => some (.inl i)⟩, fun _ _ => rfl⟩

/-- The same lengths program fails when its allowance drops from fifteen to fourteen steps. -/
example : ¬ LengthsWithin (dlFourLengthsCode.program 0) 3 (dlScheme 4) 14 := by
  intro h
  obtain ⟨_, m, hm, hbound⟩ := runsWithin_iff.1 h () (logWidth 3 4) le_rfl
  have hsteps := (executesList_unique hm (dl_four_lengths_executes le_rfl)).2
  omega

open DesignPIR.Statements

/-! ## The frozen parts survive

Each full statement implies its frozen `_probes` statement: the quantifier prefix and the
conclusion predicate are unchanged. -/

example : thm_depir_two → thm_depir_two_probes := by
  rintro ⟨Cα, Ccomm, Cclient, kC, h⟩
  refine ⟨Cα, Ccomm, fun ε h0 h1 => ?_⟩
  obtain ⟨α, Ks, Ka, Kse, Kp, rQ, rR, rS, rP, rL, pQ, pR, pS, pP, pL, k, n₀, hα, hn₀, hn⟩ :=
    h ε h0 h1
  exact ⟨α, Ks, Ka, n₀, hα, hn₀, fun n hn' => by
    obtain ⟨P, hP⟩ := hn n hn'
    exact ⟨P, hP.1⟩⟩

example : thm_depir_t → thm_depir_t_probes := by
  intro h t ht ε hε
  obtain ⟨α, Cc, Ks, Ka, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, n₀, hn₀, hn⟩ :=
    h t ht ε hε
  exact ⟨α, Cc, Ks, Ka, n₀, hn₀, fun n hn' => by
    obtain ⟨P, hP⟩ := hn n hn'
    exact ⟨P, hP.1⟩⟩

example : thm_intro_depir → thm_intro_depir_probes := by
  rintro ⟨Cα, Ccomm, Cclient, kC, h⟩
  refine ⟨Cα, Ccomm, fun ε h0 h1 => ?_⟩
  obtain ⟨α, Ks, _, _, _, _, _, _, _, _, _, _, _, _, _, n₀, hα, hn₀, hn⟩ := h ε h0 h1
  exact ⟨α, Ks, n₀, hα, hn₀, fun n hn' => by
    obtain ⟨P, hP⟩ := hn n hn'
    exact ⟨P, hP.1⟩⟩

/-- The second part of the corollary contains `thm_depir_t`. -/
example : cor_depir_no_prep → thm_depir_t := by
  rintro ⟨-, h⟩ t ht ε hε
  obtain ⟨α, Cc, Ks, Ka, Ccl, Kse, Kp, _, _, rQ, rR, rS, rP, rL, _, pQ, pR, pS, pP, pL, _, k, kC,
    n₀, hn₀, hn⟩ := h t ht ε hε
  exact ⟨α, Cc, Ks, Ka, Ccl, Kse, Kp, rQ, rR, rS, rP, rL, pQ, pR, pS, pP, pL, k, kC, n₀, hn₀,
    fun n hn' => by
      obtain ⟨P, h1, h2, h3, h4, h5, h6, -⟩ := hn n hn'
      exact ⟨P, h1, h2, h3, h4, h5, h6⟩⟩

/-! ## The threshold `n₀` is needed

At `n = 2` the client allowance is one step whatever the exponent constant, and no lengths
program for a two-server scheme meets one step. So the time predicates cannot hold at `n = 2`,
and the statements' "for all sufficiently large `n`" is necessary. -/

private theorem loglog_two : loglog 2 = 0 := by
  unfold loglog
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, Real.logb_self_eq_one (by norm_num)]
  simp

example (C : ℝ) : ⌊(2 : ℝ) ^ (C * loglog 2 ^ 3)⌋₊ = 1 := by
  rw [loglog_two]; simp

/-- No program computes the seven lengths of a two-server scheme on two records in one step. -/
theorem not_lengthsWithin_one {r k : ℕ} (p : Program Basis.standard r)
    (P : PreprocessedPIRScheme 2 2) : ¬ LengthsWithin p k P 1 := by
  intro h
  have hW : logWidth k 2 ≤ logWidth k 2 := le_rfl
  obtain ⟨hfit, hrun⟩ := h (logWidth k 2) hW
  obtain ⟨m, hm, hle⟩ := hrun () (logWidth k 2) rfl (hfit ())
  obtain ⟨t, m', v, hr, hh, hout, -, rfl⟩ := hm
  simp only at hle
  have hm0 : m' = 0 := by omega
  subst hm0
  have := Relation.RelatesInSteps.zero hr
  subst this
  have hv : v = 0 := by
    unfold step at hh
    split at hh
    · cases hh
    · split at hh <;> cases hh
    · cases hh
    · cases hh
    · cases hh; simp [State.init]
    · cases hh
  subst hv
  change outputList (Data.init [2] : Data r).mem 0 = schemeLengths P at hout
  rw [outputList_init] at hout
  have := congrArg List.length hout
  simp [schemeLengths, clientLengths] at this

/-! ## The identity storage of `cor:depir-no-prep`

A positive instance, and a negative control: a scheme that stores the complement of the
database. -/

example (n : ℕ) : ∃ hlen : ∀ b, (dlScheme n).dlen b = n,
    ∀ b x, (dlScheme n).prep b x = x ∘ Fin.cast (hlen b) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- The database-returning scheme, storing the complement of the database. -/
private def complScheme (n : ℕ) : PreprocessedPIRScheme n 2 :=
  { dlScheme n with prep := fun _ x i => x i + 1 }

example : ¬ ∃ hlen : ∀ b, (complScheme 1).dlen b = 1,
    ∀ b x, (complScheme 1).prep b x = x ∘ Fin.cast (hlen b) := by
  rintro ⟨hlen, h⟩
  have := congrFun (h 0 (fun _ => 0)) ⟨0, by simp [complScheme, dlScheme]⟩
  simp [complScheme, dlScheme] at this


/-! ## The client's constant, `thm:intro-depir`, and `t = 1`

`thm:depir-two` implies `thm:intro-depir` with the same absolute client constant `kC`, and gives
the case `t = 1` of `thm:depir-t` at `min 1 ε`. A zero client constant makes the client predicate
false, not vacuous. -/

private theorem one_le_loglog {n : ℕ} (hn : 4 ≤ n) : 1 ≤ loglog n := by
  unfold loglog
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (2 : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    norm_num; linarith
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
  simpa using h2

/-- `thm_depir_two` still implies `thm_intro_depir`, with the same absolute `kC`. -/
theorem thm_intro_depir_of_thm_depir_two : thm_depir_two → thm_intro_depir := by
  rintro ⟨Cα, Ccomm, Cclient, kC, h⟩
  refine ⟨Cα, Ccomm + 1, Cclient, kC, fun ε h0 h1 => ?_⟩
  obtain ⟨α, Ks, Ka, Kse, Kp, rQ, rR, rS, rP, rL, pQ, pR, pS, pP, pL, k, n₀, hα, hn₀, hn⟩ :=
    h ε h0 h1
  refine ⟨α, Ks, Kse, Kp, rQ, rR, rS, rP, rL, pQ, pR, pS, pP, pL, k, max n₀ 4, hα,
    le_max_of_le_left hn₀, fun n hn' => ?_⟩
  obtain ⟨P, ⟨hc, hpriv, hb⟩, hq, hr, hs, hp, hl⟩ := hn n (le_of_max_le_left hn')
  refine ⟨P, ⟨hc, hpriv, ?_, fun b => (hb b).2.1⟩, hq, hr, hs, hp, hl⟩
  have hx : 1 ≤ loglog n ^ 3 := one_le_pow₀ (one_le_loglog (le_of_max_le_right hn'))
  have hsum : (P.toPIRScheme.comm : ℝ) =
      ((P.qlen 0 + P.alen 0 : ℕ) : ℝ) + ((P.qlen 1 + P.alen 1 : ℕ) : ℝ) := by
    simp [Scheme.comm, PreprocessedPIRScheme.toPIRScheme, Fin.sum_univ_two]
  rw [hsum]
  have e : (2 : ℝ) ^ ((Ccomm + 1) * loglog n ^ 3) =
      (2 : ℝ) ^ (Ccomm * loglog n ^ 3) * (2 : ℝ) ^ (loglog n ^ 3) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (loglog n ^ 3) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hx
  have hpos : 0 ≤ (2 : ℝ) ^ (Ccomm * loglog n ^ 3) := by positivity
  rw [e]
  nlinarith [(hb 0).1, (hb 1).1]

/-- A degenerate client constant is not vacuous: at `kC = 0` the query predicate is false. -/
theorem not_clientQueryWithin_zero {n s r : ℕ} [NeZero n] (p : Program Basis.standard r)
    (P : PreprocessedPIRScheme n s) (T : ℕ) : ¬ ClientQueryWithin p 0 P T := by
  intro h
  obtain ⟨hfit, -⟩ := h 0 (by simp [logWidth])
  have := (hfit (0, 0)).2 n (by simp [queryInput])
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  simp [Fits] at this
  omega

private theorem depirT_one_of_two {n : ℕ} (hn : 4 ≤ n) (P : PreprocessedPIRScheme n 2)
    {α ε Ccomm Ks Ka : ℝ}
    (h : P.DepirTwoConclusion α (min 1 ε) Ccomm Ks Ka) :
    PreprocessedPIRScheme.DepirTConclusion (t := 1) P α ε (Ccomm + 1) Ks (max Ka 0) := by
  obtain ⟨hc, hpriv, hb⟩ := h
  have e3 : 2 * Nat.clog 2 (1 + 1) + 1 = 3 := by decide
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hpow : (n : ℝ) ^ (min 1 ε) ≤ (n : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hn1 (min_le_right _ _)
  have hpow0 : 0 ≤ (n : ℝ) ^ (min 1 ε) := by positivity
  refine ⟨hc, hpriv, ?_, fun b => ⟨(hb b).2.1, ?_⟩⟩
  · rw [e3]
    have hx : 1 ≤ loglog n ^ 3 := one_le_pow₀ (one_le_loglog hn)
    have hsum : (P.toPIRScheme.comm : ℝ) =
        ((P.qlen 0 + P.alen 0 : ℕ) : ℝ) + ((P.qlen 1 + P.alen 1 : ℕ) : ℝ) := by
      simp [Scheme.comm, PreprocessedPIRScheme.toPIRScheme, Fin.sum_univ_two]
    rw [hsum]
    have e : (2 : ℝ) ^ ((Ccomm + 1) * loglog n ^ 3) =
        (2 : ℝ) ^ (Ccomm * loglog n ^ 3) * (2 : ℝ) ^ (loglog n ^ 3) := by
      rw [← Real.rpow_add (by norm_num)]; ring_nf
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (loglog n ^ 3) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hx
    have hpos : 0 ≤ (2 : ℝ) ^ (Ccomm * loglog n ^ 3) := by positivity
    rw [e]
    nlinarith [(hb 0).1, (hb 1).1]
  · obtain ⟨p, g, hp', hg', hr'⟩ := (hb b).2.2
    have : Ka * (n : ℝ) ^ (min 1 ε) ≤ max Ka 0 * (n : ℝ) ^ ε :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow0).trans
        (mul_le_mul_of_nonneg_left hpow (le_max_right _ _))
    exact ⟨p, g, by linarith, by linarith, hr'⟩

private theorem runsWithin_mono_time {α : Type} {r n k T T' : ℕ} {p : Program Basis.standard r}
    {enc f : ℕ → α → List ℕ} (h : RunsWithin p k n enc f T) (hT : T ≤ T') :
    RunsWithin p k n enc f T' := by
  intro W hW
  obtain ⟨hfit, hrun⟩ := h W hW
  exact ⟨hfit, hrun.mono (fun _ _ => hT) (fun _ _ hw => hw)⟩

/-- The case `t = 1` of `thm_depir_t`, from `thm_depir_two` at `min 1 ε`, with its `kC`. -/
theorem thm_depir_t_one_of_thm_depir_two : thm_depir_two →
    ∀ ε : ℝ, 0 < ε →
    ∃ (α Ccomm Kstorage Kanswer Cclient Kserver Kprep : ℝ) (rQ rR rS rP rL : ℕ)
      (pQ : Program Basis.standard rQ) (pR : Program Basis.standard rR)
      (pS : Program Basis.standard rS) (pP : Program Basis.standard rP)
      (pL : Program Basis.standard rL) (k kC n₀ : ℕ), 2 ≤ n₀ ∧
      ∀ n ≥ n₀, ∃ P : PreprocessedPIRScheme n (1 + 1),
        let depth := Nat.clog 2 (1 + 1)
        let clientTime := ⌊(2 : ℝ) ^ (Cclient * loglog n ^ (2 * depth + 1))⌋₊
        P.DepirTConclusion α ε Ccomm Kstorage Kanswer ∧
        ClientQueryWithin pQ kC P clientTime ∧
        ClientReconstructWithin pR kC P clientTime ∧
        ServerWithin pS k P ⌊Kserver * (n : ℝ) ^ ε⌋₊ ∧
        PrepWithin pP k P ⌊Kprep * (n : ℝ) ^ α * Real.logb 2 n⌋₊ ∧
        LengthsWithin pL k P clientTime := by
  rintro ⟨Cα, Ccomm, Cclient, kC, h⟩ ε hε
  obtain ⟨α, Ks, Ka, Kse, Kp, rQ, rR, rS, rP, rL, pQ, pR, pS, pP, pL, k, n₀, -, hn₀, hn⟩ :=
    h (min 1 ε) (lt_min one_pos hε) (min_le_left _ _)
  refine ⟨α, Ccomm + 1, Ks, max Ka 0, Cclient, max Kse 0, Kp, rQ, rR, rS, rP, rL, pQ, pR, pS,
    pP, pL, k, kC, max n₀ 4, le_max_of_le_left hn₀, fun n hn' => ?_⟩
  obtain ⟨P, hc, hq, hr, hs, hp, hl⟩ := hn n (le_of_max_le_left hn')
  have e3 : 2 * Nat.clog 2 (1 + 1) + 1 = 3 := by decide
  have hn4 : 4 ≤ n := le_of_max_le_right hn'
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hpow : (n : ℝ) ^ (min 1 ε) ≤ (n : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hn1 (min_le_right _ _)
  have hpow0 : 0 ≤ (n : ℝ) ^ (min 1 ε) := by positivity
  refine ⟨P, ?_⟩
  simp only [e3]
  refine ⟨depirT_one_of_two hn4 P hc, hq, hr, fun b => ?_, hp, hl⟩
  refine runsWithin_mono_time (hs b) (Nat.floor_le_floor ?_)
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow0).trans
    (mul_le_mul_of_nonneg_left hpow (le_max_right _ _))

end DesignPIR.Sanity
