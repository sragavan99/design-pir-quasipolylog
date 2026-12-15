import DesignPIR.Sanity.WordRAM
import DesignPIR.Statements.DepirTime
import DesignPIR.Statements.Depir
import DesignPIR.Sanity.CommonPreprocessing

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

/-! ## The full and probe statements use the same scheme -/

example : thm_depir_two → thm_depir_two_probes := by
  rintro ⟨Cα, Ccomm, _, _, _, h⟩
  refine ⟨Cα, Ccomm, fun ε hε hle => ?_⟩
  obtain ⟨α, Ks, Ka, _, _, _, _, _, _, _, _, _, _, _, _, _, n₀, hα, hn₀, hn⟩ := h ε hε hle
  exact ⟨α, Ks, Ka, n₀, hα, hn₀, fun n hn' => by
    obtain ⟨P, hP, _⟩ := hn n hn'
    exact ⟨P, hP⟩⟩

example : thm_depir_t → thm_depir_t_probes := by
  intro h t ht ε hε
  obtain ⟨α, Cc, Ks, Ka, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, n₀, hn₀, hn⟩ :=
    h t ht ε hε
  exact ⟨α, Cc, Ks, Ka, n₀, hn₀, fun n hn' => by
    obtain ⟨P, hP, _, htree, _⟩ := hn n hn'
    refine ⟨P, hP, fun ht' => ?_⟩
    obtain ⟨L, _, hprobes⟩ := htree ht'
    exact ⟨L, hprobes⟩⟩

example : thm_intro_depir → thm_intro_depir_probes := by
  rintro ⟨Cα, Ccomm, _, _, _, h⟩
  refine ⟨Cα, Ccomm, fun ε hε hle => ?_⟩
  obtain ⟨α, Ks, _, _, _, _, _, _, _, _, _, _, _, _, _, n₀, hα, hn₀, hn⟩ := h ε hε hle
  exact ⟨α, Ks, n₀, hα, hn₀, fun n hn' => by
    obtain ⟨P, hP, _⟩ := hn n hn'
    exact ⟨P, hP⟩⟩

/-- The second part of the corollary contains `thm_depir_t`. -/
example : cor_depir_no_prep → thm_depir_t := by
  rintro ⟨_, h⟩ t ht ε hε
  obtain ⟨α, Cc, Ks, Ka, Ccl, Kse, Kp, Kca, Ksa, _, _, d, rQ, rR, rS, rP, rL, _,
    pQ, pR, pS, pP, pL, _, n₀, hn₀, hn⟩ := h t ht ε hε
  exact ⟨α, Cc, Ks, Ka, Ccl, Kse, Kp, Kca, Ksa, d, rQ, rR, rS, rP, rL,
    pQ, pR, pS, pP, pL, n₀, hn₀, fun n hn' => by
      obtain ⟨P, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := hn n hn'
      exact ⟨P, h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-! ## The threshold `n₀` is needed

At `n = 2` the client allowance is one step whatever the exponent constant, and no lengths
program for a two-server scheme meets one step. -/

private theorem loglog_two : loglog 2 = 0 := by
  unfold loglog
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, Real.logb_self_eq_one (by norm_num)]
  simp

example (C : ℝ) : ⌊(2 : ℝ) ^ (C * loglog 2 ^ 3)⌋₊ = 1 := by
  rw [loglog_two]; simp

/-- No program computes the six lengths of a common-storage two-server scheme on two records
in one step. -/
theorem not_lengthsWithin_one {r B : ℕ} (p : Program Basis.standard r)
    (P : CommonPreprocessedPIRScheme 2 2) : ¬ LengthsWithinAddressBound p P B 1 := by
  intro h
  let W := 2 + B
  obtain ⟨hfit, hrun, _⟩ := h W W.lt_two_pow_self.le
  obtain ⟨m, hm, hle⟩ := hrun () W rfl (hfit ())
  obtain ⟨t, m', v, hr, hh, hout, _, rfl⟩ := hm
  change m' + 1 ≤ 1 at hle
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
  change outputList (Data.init [2] : Data r).mem 0 = commonSchemeLengths P at hout
  rw [outputList_init] at hout
  have := congrArg List.length hout
  simp [commonSchemeLengths, clientLengths] at this

/-! ## The identity storage of `cor:depir-no-prep` -/

example : sharedBitScheme.StoresDatabase := by
  refine ⟨rfl, fun db => ?_⟩
  funext i
  fin_cases i
  · exact concatenate_at_address bitLeafLayout db 0 0
  · exact concatenate_at_address bitLeafLayout db 1 0

/-- This scheme stores the bitwise complement of the database. -/
private def complScheme : CommonPreprocessedPIRScheme 2 2 :=
  { sharedBitScheme with prep := fun x i => x i + 1 }

example : ¬ complScheme.StoresDatabase := by
  rintro ⟨hlen, h⟩
  have := congrFun (h (fun _ => 0)) ⟨0, by decide⟩
  simp [complScheme] at this

/-! ## The introductory theorem and the two-server case of `thm:depir-t` -/

private theorem one_le_loglog {n : ℕ} (hn : 4 ≤ n) : 1 ≤ loglog n := by
  unfold loglog
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (2 : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    norm_num; linarith
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
  simpa using h2

private theorem total_comm_le {n : ℕ} (hn : 4 ≤ n) (P : CommonPreprocessedPIRScheme n 2)
    (C : ℝ) (hb : ∀ b, ((P.qlen b + P.alen b : ℕ) : ℝ) ≤ 2 ^ (C * loglog n ^ 3)) :
    (P.toPIRScheme.comm : ℝ) ≤ 2 ^ ((C + 1) * loglog n ^ 3) := by
  have hx : 1 ≤ loglog n ^ 3 := one_le_pow₀ (one_le_loglog hn)
  have hsum : (P.toPIRScheme.comm : ℝ) =
      ((P.qlen 0 + P.alen 0 : ℕ) : ℝ) + ((P.qlen 1 + P.alen 1 : ℕ) : ℝ) := by
    simp [Scheme.comm, CommonPreprocessedPIRScheme.toPIRScheme,
      CommonPreprocessedPIRScheme.toPreprocessedPIRScheme, PreprocessedPIRScheme.toPIRScheme,
      Fin.sum_univ_two]
  rw [hsum]
  have e : (2 : ℝ) ^ ((C + 1) * loglog n ^ 3) =
      (2 : ℝ) ^ (C * loglog n ^ 3) * (2 : ℝ) ^ (loglog n ^ 3) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (loglog n ^ 3) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hx
  have hpos : 0 ≤ (2 : ℝ) ^ (C * loglog n ^ 3) := by positivity
  rw [e]
  nlinarith [hb 0, hb 1]

/-- `thm_depir_two` implies `thm_intro_depir` with the same canonical scheme and address
allowances. -/
theorem thm_intro_depir_of_thm_depir_two : thm_depir_two → thm_intro_depir := by
  rintro ⟨Cα, Ccomm, Cclient, KclientAddr, d, h⟩
  refine ⟨Cα, Ccomm + 1, Cclient, KclientAddr, d, fun ε h0 h1 => ?_⟩
  obtain ⟨α, Ks, _, Kse, Kp, Ksa, rQ, rR, rS, rP, rL, pQ, pR, pS, pP, pL, n₀, hα, hn₀, hn⟩ :=
    h ε h0 h1
  refine ⟨α, Ks, Kse, Kp, Ksa, rQ, rR, rS, rP, rL, pQ, pR, pS, pP, pL, max n₀ 4, hα,
    le_max_of_le_left hn₀, fun n hn' => ?_⟩
  obtain ⟨P, ⟨hc, hp, hstore, hb⟩, hcanonical, hq, hr, hs, hprep, hl⟩ := hn n (le_of_max_le_left hn')
  exact ⟨P, ⟨hc, hp, total_comm_le (le_of_max_le_right hn') P Ccomm (fun b => (hb b).1), hstore⟩,
    hcanonical, hq, hr, hs, hprep, hl⟩

/-- A zero address allowance can admit a width at which even the size word cannot fit. -/
example {s r : ℕ} (p : Program Basis.standard r) (P : CommonPreprocessedPIRScheme 4 s) (T : ℕ) :
    ¬ ClientQueryWithinAddressBound p P 0 T := by
  intro h
  obtain ⟨hfit, _⟩ := h 2 (by decide)
  have := (hfit (0, 0)).2 4 (by simp [queryInput])
  norm_num [Fits] at this

private theorem depirT_one_of_two {n : ℕ} (hn : 4 ≤ n) (P : CommonPreprocessedPIRScheme n 2)
    {α ε Ccomm Ks Ka : ℝ} (h : P.DepirTwoConclusion α (min 1 ε) Ccomm Ks Ka) :
    CommonPreprocessedPIRScheme.DepirTConclusion (t := 1) P α ε (Ccomm + 1) Ks (max Ka 0) := by
  obtain ⟨hc, hpriv, hstore, hb⟩ := h
  have e3 : 2 * Nat.clog 2 (1 + 1) + 1 = 3 := by decide
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hpow : (n : ℝ) ^ (min 1 ε) ≤ (n : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hn1 (min_le_right _ _)
  have hpow0 : 0 ≤ (n : ℝ) ^ (min 1 ε) := by positivity
  refine ⟨hc, hpriv, ?_, hstore, fun b => ?_⟩
  · rw [e3]
    exact total_comm_le hn P Ccomm (fun b => (hb b).1)
  · obtain ⟨p, g, hp, hg, hr⟩ := (hb b).2
    have hbound : Ka * (n : ℝ) ^ (min 1 ε) ≤ max Ka 0 * (n : ℝ) ^ ε :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow0).trans
        (mul_le_mul_of_nonneg_left hpow (le_max_right _ _))
    exact ⟨p, g, hp.trans hbound, hg.trans hbound, hr⟩

private theorem addressBounded_mono_time {α : Type} {r n B T T' : ℕ}
    {p : Program Basis.standard r} {enc f : ℕ → α → List ℕ}
    (h : RunsWithinAddressBound p n B enc f T) (hT : T ≤ T') :
    RunsWithinAddressBound p n B enc f T' := by
  intro W hW
  obtain ⟨hfit, hrun, haddr⟩ := h W hW
  exact ⟨hfit, hrun.mono (fun _ _ => hT) (fun _ _ hw => hw), haddr⟩

/-- The full two-server case of `thm_depir_t` uses the scheme at `min 1 ε`, with the same
programs and address allowances. -/
theorem thm_depir_t_one_of_thm_depir_two (h : thm_depir_two) (ε : ℝ) (hε : 0 < ε) :
    ∃ (α Ccomm Kstorage Kanswer Cclient Kserver Kprep KclientAddr KstoredAddr : ℝ)
      (clientAddrDegree rQ rR rS rP rL : ℕ)
      (pQ : Program Basis.standard rQ) (pR : Program Basis.standard rR)
      (pS : Program Basis.standard rS) (pP : Program Basis.standard rP)
      (pL : Program Basis.standard rL) (n₀ : ℕ), 2 ≤ n₀ ∧
      ∀ n ≥ n₀, ∃ P : CommonPreprocessedPIRScheme n (1 + 1),
        let depth := Nat.clog 2 (1 + 1)
        let clientTime := ⌊(2 : ℝ) ^ (Cclient * loglog n ^ (2 * depth + 1))⌋₊
        let clientAddr := clientAddressBound P.toPIRScheme.comm KclientAddr clientAddrDegree
        let storedAddr := storedAddressBound n P.dlen KstoredAddr
        P.DepirTConclusion α ε Ccomm Kstorage Kanswer ∧
        (∀ ht : (1 : ℕ) = 1, CommonPreprocessedPIRScheme.FollowsCanonicalTwo (ht ▸ P) (min 1 ε)) ∧
        (2 ≤ (1 : ℕ) → ∃ L : LeafTableLayout n (1 + 1),
          P.FollowsCanonicalTree L ε ∧ P.LeafProbeBounds L ε Kanswer) ∧
        ClientQueryWithinAddressBound pQ P clientAddr clientTime ∧
        ClientReconstructWithinAddressBound pR P clientAddr clientTime ∧
        ServerWithinAddressBound pS P storedAddr ⌊Kserver * (n : ℝ) ^ ε⌋₊ ∧
        PrepWithinAddressBound pP P storedAddr ⌊Kprep * (P.dlen : ℝ) * Real.logb 2 n⌋₊ ∧
        LengthsWithinAddressBound pL P storedAddr clientTime := by
  obtain ⟨_, Ccomm, Cclient, Kca, d, h⟩ := h
  obtain ⟨α, Ks, Ka, Kse, Kp, Ksa, rQ, rR, rS, rP, rL, pQ, pR, pS, pP, pL, n₀, _, hn₀, hn⟩ :=
    h (min 1 ε) (lt_min one_pos hε) (min_le_left _ _)
  refine ⟨α, Ccomm + 1, Ks, max Ka 0, Cclient, max Kse 0, Kp, Kca, Ksa, d, rQ, rR, rS, rP, rL,
    pQ, pR, pS, pP, pL, max n₀ 4, le_max_of_le_left hn₀, fun n hn' => ?_⟩
  obtain ⟨P, hc, hcanonical, hq, hr, hs, hp, hl⟩ := hn n (le_of_max_le_left hn')
  have e3 : 2 * Nat.clog 2 (1 + 1) + 1 = 3 := by decide
  have hn4 : 4 ≤ n := le_of_max_le_right hn'
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hpow : (n : ℝ) ^ (min 1 ε) ≤ (n : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hn1 (min_le_right _ _)
  have hpow0 : 0 ≤ (n : ℝ) ^ (min 1 ε) := by positivity
  refine ⟨P, ?_⟩
  simp only [e3]
  refine ⟨depirT_one_of_two hn4 P hc, fun ht => ?_, fun ht => by omega, hq, hr, fun b => ?_, hp, hl⟩
  · cases ht
    exact hcanonical
  · refine addressBounded_mono_time (hs b) (Nat.floor_le_floor ?_)
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow0).trans
      (mul_le_mul_of_nonneg_left hpow (le_max_right _ _))

end DesignPIR.Sanity
