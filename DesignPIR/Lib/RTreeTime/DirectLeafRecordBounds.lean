import DesignPIR.Lib.RTreeTime.DirectLeafRecordOracle
import DesignPIR.Lib.RTreeTime.DirectWideAdmission

/-! Uniform numerical admission for the mixed-width leaf record evaluator. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM Filter RAddr RamKit TreeBuild TreeMain TreeServers

set_option autoImplicit false

/-- The numerical premises for a direct record oracle at a leaf's level. -/
structure DirectLeafRecordBounds (n jStar level W B : ℕ) : Prop where
  width : 1 < W
  frontier : Fits W B
  database : Fits W n
  digits : ∀ row ≤ level, alphabetBits jStar row * lagrangeWidth jStar ≤ W
  descendant : ∀ row ≤ level, row ≠ 0 → lagrangeWidth (firstTreeStage n - row * jStar) ≤ W
  field : stageFieldDegree jStar < W
  coefficient : Fits W (2 ^ terminalFactorWidth jStar (2 ^ alphabetBits jStar level)
    (alphabetBits jStar level * lagrangeWidth jStar))

private theorem leaf_record_alphabet_bits_mono (jStar : ℕ) : Monotone (alphabetBits jStar) := by
  have hBase : 0 < lagrangeWidth jStar := by
    unfold lagrangeWidth
    exact Nat.sub_pos_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero _))
  exact fun _ _ h => Nat.pow_le_pow_right hBase h

/-- One threshold fits the terminal keys and the largest projected letters of every leaf. -/
theorem eventually_direct_leaf_record_bounds {t jStar : ℕ} (ht : 2 ≤ t) :
    ∀ᶠ n : ℕ in atTop, ∀ (b : Fin (t + 1)) (W B T : ℕ),
      n + B ≤ 2 ^ W → DirectWideAdmission n t jStar W B T b →
        DirectLeafRecordBounds n jStar (serverLeafLevel t b) W B := by
  let key (level : ℕ) :=
    let bits := alphabetBits jStar level
    terminalFactorWidth jStar (2 ^ bits) (bits * lagrangeWidth jStar)
  let fixed := max 1 ((Finset.range (Nat.clog 2 (t + 1))).sup key)
  filter_upwards [eventually_ge_atTop (2 : ℕ), RTwoTime.eventually_direct_word_widths fixed] with n hn hWords
  intro b W B T hAddr hAdmit
  have hNB : n ≤ B := (Nat.le_add_left ..).trans hAdmit.frontier
  have hFixed := (hWords W B hNB hAddr).2.2.2
  let level := serverLeafLevel t b
  have hLevel := Finset.mem_range.mpr (server_leaf_level_lt_clog ht b)
  have hKey : key level < W := (Finset.le_sup (f := key) hLevel).trans_lt
    ((le_max_right 1 _).trans_lt hFixed)
  have hStage : jStar ≤ firstTreeStage n := by
    have hProduct := Nat.mul_le_mul_right jStar (show 1 ≤ serverLeafLevel t b + 1 by omega)
    simpa only [one_mul] using hProduct.trans hAdmit.setup.stage
  have hField : stageFieldDegree jStar < W := by
    have h := hAdmit.field
    unfold stageFieldDegree at h ⊢
    omega
  refine ⟨(le_max_left 1 _).trans_lt hFixed, (show B < n + B by omega).trans_le hAddr,
    hAdmit.setup.database.of_le (by omega), ?_, fun row _ hrow => hAdmit.nonrootWidth row (by omega),
    hField, Nat.pow_lt_pow_right Nat.one_lt_two hKey⟩
  intro row hr
  have hDigits := Nat.mul_le_mul_right (lagrangeWidth jStar) (leaf_record_alphabet_bits_mono jStar hr)
  apply hDigits.trans
  apply Nat.le_of_lt
  exact (show alphabetBits jStar level * lagrangeWidth jStar ≤ key level by
    dsimp [key, terminalFactorWidth]
    omega).trans_lt hKey

/-- Numerical admission supplies the exact oracle contract for the installed record arrays. -/
theorem DirectLeafRecordBounds.oracle
    {n jStar level j W B : ℕ} (hb : DirectLeafRecordBounds n jStar level W B)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (u : TaskAt n (firstTreeStage n) jStar level j) (h : jStar < j)
    (hu : CanonicalTaskAncestry (configuration tower trunc hStar) u)
    (db : Bits n) (query : Bits (targetLength (firstTreeStage n) jStar (level + 1))) :
    DirectLeafRecordOracle (W := W) (L := B)
      (Trow := canonicalDirectLeafRecordTime (firstTreeStage n) jStar level)
      u (configuration tower trunc hStar) h db query
      (fun κ p x => DirectLeafRecordReady u (configuration tower trunc hStar) h W B κ p
        (x.comap (scanOracleBank 64)))
      (canonicalDirectLeafRecordCode tower trunc hStar level)
      directRecordIndexReg directRecordResultReg 59 directRecordWeightReg := by
  apply direct_leaf_record_oracle tower trunc hStar u h hu db query
    hb.width hb.frontier hb.database hb.digits hb.descendant hb.field
  rw [u.alphabet_card, alphabet_bits_eq, canonical_path_letter_bits hu, alphabet_bits_eq]
  exact hb.coefficient

/-- The canonical record oracle is uniformly admitted under the direct wide setup bounds. -/
theorem eventually_direct_leaf_record_oracle {t jStar : ℕ} (ht : 2 ≤ t)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar) :
    ∀ᶠ n : ℕ in atTop, ∀ (b : Fin (t + 1)) (W B T : ℕ),
      n + B ≤ 2 ^ W → DirectWideAdmission n t jStar W B T b →
      let level := serverLeafLevel t b
      ∀ {j : ℕ} (u : TaskAt n (firstTreeStage n) jStar level j) (h : jStar < j),
        CanonicalTaskAncestry (configuration tower trunc hStar) u →
        ∀ (db : Bits n) (query : Bits (targetLength (firstTreeStage n) jStar (level + 1))),
          DirectLeafRecordOracle (W := W) (L := B)
            (Trow := canonicalDirectLeafRecordTime (firstTreeStage n) jStar level)
            u (configuration tower trunc hStar) h db query
            (fun κ p x => DirectLeafRecordReady u (configuration tower trunc hStar) h W B κ p
              (x.comap (scanOracleBank 64)))
            (canonicalDirectLeafRecordCode tower trunc hStar level)
            directRecordIndexReg directRecordResultReg 59 directRecordWeightReg := by
  filter_upwards [eventually_direct_leaf_record_bounds (jStar := jStar) ht] with n hBounds
  intro b W B T hAddr hAdmit
  exact (hBounds b W B T hAddr hAdmit).oracle tower trunc hStar

/-- The per-leaf record budgets fit one exponent coefficient for the entire tree. -/
theorem eventually_canonical_direct_leaf_record_time_le (t jStar : ℕ) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ b : Fin (t + 1),
      (canonicalDirectLeafRecordTime (firstTreeStage n) jStar (serverLeafLevel t b) : ℝ) ≤
        (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ (2 * serverLeafLevel t b + 3)) := by
  choose C hC using fun b : Fin (t + 1) => canonical_direct_leaf_record_time_le jStar (serverLeafLevel t b)
  let bound := Finset.univ.sup C
  refine ⟨bound, ?_⟩
  filter_upwards [DepirT.tendsto_firstTreeStage.eventually_ge_atTop 1] with n hJ
  intro b
  let J := firstTreeStage n
  let level := serverLeafLevel t b
  have hCoeff : C b ≤ bound := Finset.le_sup (f := C) (Finset.mem_univ b)
  have hPow : J ≤ J ^ (2 * level + 3) := by
    simpa only [pow_one] using (Nat.pow_le_pow_right hJ (show 1 ≤ 2 * level + 3 by omega))
  have hExponent : C b * J ≤ bound * J ^ (2 * level + 3) := Nat.mul_le_mul hCoeff hPow
  have hTime := (hC b J hJ).trans (Nat.pow_le_pow_right two_pos hExponent)
  calc
    _ ≤ ((2 ^ (bound * J ^ (2 * level + 3)) : ℕ) : ℝ) := by exact_mod_cast hTime
    _ = _ := by rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_pow]

end DesignPIR.Lib.RTreeTime
