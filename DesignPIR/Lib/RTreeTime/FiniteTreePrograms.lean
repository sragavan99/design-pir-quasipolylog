import DesignPIR.Lib.RTreeTime.LocalPrepContracts
import DesignPIR.Lib.RTreeTime.TreeFiniteRows

/-! One RAM program across the finite and active branches of the tree. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM TreeBuild RTimingFacts RTwoTime RamKit Filter

private theorem floor_scaled_add {a x : ℝ} (hx : 1 ≤ x) (k : ℕ) :
    ⌊a * x⌋₊ + k ≤ ⌊(max a 0 + k) * x⌋₊ := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hMax : a * x ≤ max a 0 * x := mul_le_mul_of_nonneg_right (le_max_left ..) hx0
  have hf : (⌊max a 0 * x⌋₊ : ℝ) ≤ max a 0 * x :=
    Nat.floor_le (mul_nonneg (le_max_right a 0) hx0)
  have hCast : (⌊a * x⌋₊ : ℝ) ≤ (⌊max a 0 * x⌋₊ : ℝ) := by
    exact_mod_cast Nat.floor_mono hMax
  have hFloor : (⌊a * x⌋₊ : ℝ) ≤ max a 0 * x := hCast.trans hf
  apply Nat.le_floor
  rw [Nat.cast_add, add_mul]
  exact add_le_add hFloor (le_mul_of_one_le_right (Nat.cast_nonneg k) hx)

private theorem fits_scaled_floor_address {K : ℝ} {k : ℕ} {v : ℝ} (hv : 1 ≤ v) :
    k ≤ ⌊max K (k : ℝ) * v⌋₊ := by
  apply Nat.le_floor
  exact (le_max_right K (k : ℝ)).trans
    (le_mul_of_one_le_right ((Nat.cast_nonneg k).trans (le_max_right ..)) hv)

private theorem tree_stored_pos {n t jStar : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hStar : 1 ≤ jStar) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) :
    0 < (TREE n t jStar hn ht hStar hJ).dlen := by
  let L := treeLayout n t jStar hn ht hStar hJ
  let b : Fin (t + 1) := 0
  change 0 < ∑ i, L.length i
  refine (show 0 < L.length b from ?_).trans_le
    (Finset.single_le_sum (f := L.length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b))
  change 0 < (treeLegacy n t jStar hn ht hStar hJ).dlen b
  rw [treeLegacy_storageLength]
  unfold timingTreeLeafStorage
  dsimp only
  rw [TreeServers.component_count_eq_two_pow]
  exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)

private theorem timed_stored_pos (small : SmallTreeConstructor) {t n : ℕ} (ht : 2 ≤ t)
    {ε : ℝ} (hε : 0 < ε) (fallback : TimingFallbackFamily t)
    (hFallback : fallback.Admissible ε) (hn : 2 ≤ n) :
    0 < (timedTreeFamily small ht hε fallback hFallback hn).1.dlen := by
  by_cases hR : depirTreeRange t ε (firstTreeStage n) (leastStage t ε hε)
  · rw [timedTreeFamily_large small ht hε fallback hFallback hn hR]
    exact tree_stored_pos hn ht (leastStage_pos t ε hε) hR.1
  · rw [timedTreeFamily_small small ht hε fallback hFallback hn hR]
    exact small.stored_pos hn ht _ _

private theorem prep_scale_one {n D : ℕ} (hn : 2 ≤ n) (hD : 0 < D) :
    1 ≤ (D : ℝ) * Real.logb 2 n := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hLog := Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) hn' 
  rw [Real.logb_self_eq_one (by norm_num)] at hLog
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hD) hLog

private theorem stored_address_at_least {n D K : ℕ} {Kaddr : ℝ} (hn : 2 ≤ n) :
    K ≤ storedAddressBound n D (max Kaddr (K : ℝ)) :=
  fits_scaled_floor_address (by
    have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    linarith)

private theorem finite_prep_cert {r n s K mask : ℕ} {Kprep Kaddr : ℝ}
    {P : CommonPreprocessedPIRScheme n s} {p : Program Basis.standard r}
    {rows : List (List ℕ × List ℕ)} (hn : 2 ≤ n) (hD : 0 < P.dlen)
    (hK : 1 < K) (hMask : mask < K) (hTime : finiteRowsSteps rows + 1 ≤ K)
    (hRows : wordBit mask n = 1 → ∀ W, n + storedAddressBound n P.dlen (max Kaddr (K : ℝ)) ≤ 2 ^ W →
      ∀ a : Bits n, InputFits W (n :: pack W a) ∧
        ((rows.find? (fun row => row.1 == n :: pack W a)).map Prod.snd = some (pack W (P.prep a))) ∧
        ∀ row ∈ rows, row.1.length < storedAddressBound n P.dlen (max Kaddr (K : ℝ)) ∧
          row.2.length < storedAddressBound n P.dlen (max Kaddr (K : ℝ)) ∧
          (∀ v ∈ row.1, Fits W v) ∧ (∀ v ∈ row.2, Fits W v))
    (hActive : wordBit mask n ≠ 1 →
      PrepWithinAddressBound p P (storedAddressBound n P.dlen Kaddr)
        ⌊Kprep * (P.dlen : ℝ) * Real.logb 2 n⌋₊) :
    PrepWithinAddressBound (withFiniteRows mask rows p) P (storedAddressBound n P.dlen (max Kaddr (K : ℝ)))
      ⌊(max Kprep 0 + ((K + 7 : ℕ) : ℝ)) * (P.dlen : ℝ) * Real.logb 2 n⌋₊ := by
  let B := storedAddressBound n P.dlen (max Kaddr (K : ℝ))
  let T := ⌊Kprep * (P.dlen : ℝ) * Real.logb 2 n⌋₊ + K
  have hAddr : K ≤ B := stored_address_at_least hn
  have he : RunsWithinAddressBound (withFiniteRows mask rows p) n B
      (fun W a => n :: pack W a) (fun W a => pack W (P.prep a)) (T + 7) := by
    apply runsWithinAddressBound_withFiniteRows hn (hK.trans_le hAddr)
      (hMask.trans_le (hAddr.trans (Nat.le_add_left B n))) (fun W a => rfl) hRows
      (fun _ => hTime.trans (Nat.le_add_left K _))
    intro h
    exact RAddr.runsWithinAddressBound_mono (hActive h) (storedAddressBound_mono (le_max_left ..))
      (Nat.le_add_right ..)
  have hSteps := floor_scaled_add (a := Kprep) (prep_scale_one hn hD) (K + 7)
  apply RAddr.runsWithinAddressBound_mono he le_rfl
  simpa only [T, Nat.add_assoc, ← mul_assoc] using hSteps

/-- Fill the valid TREE sizes below the preprocessing program's threshold with exact packed rows. -/
theorem tree_prep_programs_of_eventually {t jStar : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (h : TreePrepProgramsFrom ht hStar) : TreePrepPrograms ht hStar := by
  classical
  obtain ⟨Kprep, Kaddr, r, N, p, hActive⟩ := h
  let selected : ℕ → Prop := fun _ => True
  let mask := finiteSizeMask N selected
  let trivialRole (n : ℕ) : FiniteRoleAt n :=
    ⟨Unit, inferInstance, fun _ _ => [n], fun _ _ => [], 1, fun _ _ => rfl,
      fun _ _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
  let role {n : ℕ} (hn : 2 ≤ n) : FiniteRoleAt n :=
    if hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n then
      finiteTreePrepRole (TREE n t jStar hn ht hStar hJ)
    else trivialRole n
  obtain ⟨rows, A, hA, hMask, hRows⟩ := finite_role_rows_for N selected @role
  let K := max A (finiteRowsSteps rows + 1)
  refine ⟨max Kprep 0 + ((K + 7 : ℕ) : ℝ), max Kaddr (K : ℝ), r + 2,
    withFiniteRows mask rows p, ?_⟩
  intro n hn hJ
  let P := TREE n t jStar hn ht hStar hJ
  let B := storedAddressBound n P.dlen (max Kaddr (K : ℝ))
  have hAddr : K ≤ B := stored_address_at_least hn
  refine finite_prep_cert (Kprep := Kprep) (Kaddr := Kaddr) hn (tree_stored_pos hn ht hStar hJ)
    (hA.trans_le (le_max_left ..)) (hMask.trans_le (le_max_left ..)) (le_max_right ..) ?_ ?_
  · intro hSet W hW
    have hN : n < N := ((word_bit_finite_size_mask N n selected).mp hSet).1
    have hs := hRows hn hN trivial ((le_max_left ..).trans hAddr) hW
    have hRole : role hn = finiteTreePrepRole P := by
      change (if h : Nat.clog 2 (t + 1) * jStar < firstTreeStage n then
        finiteTreePrepRole (TREE n t jStar hn ht hStar h) else trivialRole n) = _
      rw [dite_eq_left hJ]
    rw [hRole] at hs
    exact hs
  · intro hUnset
    have hN : N ≤ n := by
      by_contra! hlt
      exact hUnset ((word_bit_finite_size_mask N n selected).mpr ⟨hlt, trivial⟩)
    exact hActive n hN hn hJ

/-- Use a single finite lookup on the dense inputs and the common prep routine on every
active input. The address and time coefficients precede the supplied design family. -/
theorem timed_tree_prep_from_active (small : SmallTreeConstructor)
    (active : ∀ {t jStar : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar), TreePrepPrograms ht hStar)
    {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    TimedTreePrepOnlyPrograms small ht hε := by
  classical
  let jStar := leastStage t ε hε
  let selected (n : ℕ) := ¬ depirTreeRange t ε (firstTreeStage n) jStar
  obtain ⟨N, hTail⟩ := eventually_atTop.mp (eventually_tree_range ht hε)
  have hTailRange n (hn : N ≤ n) := (hTail n hn).2
  obtain ⟨Kprep, Kaddr, r, p, hActive⟩ := active ht (leastStage_pos t ε hε)
  obtain ⟨K, hK, hMask, hRows⟩ :=
    timed_tree_finite_rows_for small ht hε hTailRange selected finiteTreePrepRole
  refine ⟨max Kprep 0 + ((K + 7 : ℕ) : ℝ), max Kaddr (K : ℝ), fun fallback hFallback => ?_⟩
  obtain ⟨rows, hTime, hRows⟩ := hRows fallback hFallback
  let mask := finiteSizeMask N selected
  refine ⟨r + 2, withFiniteRows mask rows p, fun n hn => ?_⟩
  let P := (timedTreeFamily small ht hε fallback hFallback hn).1
  let B := storedAddressBound n P.dlen (max Kaddr (K : ℝ))
  have hAddr : K ≤ B := stored_address_at_least hn
  refine finite_prep_cert hn (timed_stored_pos small ht hε fallback hFallback hn)
    hK hMask hTime ?_ ?_
  · intro hSet W hW
    obtain ⟨hN, hSel⟩ := (word_bit_finite_size_mask N n selected).mp hSet
    exact hRows hn hN hSel hAddr hW
  · intro hUnset
    have hR : depirTreeRange t ε (firstTreeStage n) jStar := by
      by_contra hContra
      have hN : n < N := by
        by_contra! h
        exact hContra (hTailRange n h)
      exact hUnset ((word_bit_finite_size_mask N n selected).mpr ⟨hN, hContra⟩)
    have he : P = TREE n t jStar hn ht (leastStage_pos t ε hε) hR.1 :=
      congrArg Prod.fst (timedTreeFamily_large small ht hε fallback hFallback hn hR)
    change PrepWithinAddressBound p P (storedAddressBound n P.dlen Kaddr)
      ⌊Kprep * (P.dlen : ℝ) * Real.logb 2 n⌋₊
    rw [he]
    exact hActive hn hR.1

/-- One direct server program on the prescribed tree family, with exact finite rows for
all sizes where the active direct routine has no certificate. -/
theorem timed_tree_direct_from_active (small : SmallTreeConstructor)
    {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε)
    (active : TreeDirectPrograms ht hε) : TimedTreeDirectPrograms small ht hε := by
  classical
  let jStar := leastStage t ε hε
  obtain ⟨Kserver, Kaddr, r, M, p, hActive⟩ := active
  obtain ⟨N₀, hTail⟩ := eventually_atTop.mp (eventually_tree_range ht hε)
  let N := max M N₀
  let selected (_ : ℕ) := True
  have hTailRange n (hn : N ≤ n) := (hTail n ((le_max_right ..).trans hn)).2
  obtain ⟨K, hK, hMask, hRows⟩ :=
    timed_tree_finite_rows_for small ht hε hTailRange selected finiteTreeDirectRole
  refine ⟨max Kserver 0 + ((K + 7 : ℕ) : ℝ), max Kaddr (K : ℝ), fun fallback hFallback => ?_⟩
  obtain ⟨rows, hTime, hRows⟩ := hRows fallback hFallback
  let mask := finiteSizeMask N selected
  refine ⟨r + 2, withFiniteRows mask rows p, fun n hn b => ?_⟩
  let P := (timedTreeFamily small ht hε fallback hFallback hn).1
  let B := ⌊max Kaddr (K : ℝ) * (n : ℝ)⌋₊
  let baseT := ⌊Kserver * (n : ℝ) ^ (1 + ε)⌋₊
  let T := baseT + K
  let enc := serverDBInput P.toPreprocessedPIRScheme b
  let out := fun W (a : Bits n × Bits (P.qlen b)) => pack W (P.answer b (P.prep a.1) a.2)
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hAddr : K ≤ B := fits_scaled_floor_address hn₁
  have he : RunsWithinAddressBound (withFiniteRows mask rows p) n B enc out (T + 7) := by
    apply runsWithinAddressBound_withFiniteRows hn (hK.trans_le hAddr)
      (hMask.trans_le (hAddr.trans (Nat.le_add_left B n))) (fun W a => rfl) ?_
      (fun _ => hTime.trans (Nat.le_add_left K _)) ?_
    · intro hSet W hW a
      have hN := ((word_bit_finite_size_mask N n selected).mp hSet).1
      exact hRows hn hN trivial hAddr hW ⟨b, a⟩
    · intro hUnset
      have hN : N ≤ n := by
        by_contra! h
        exact hUnset ((word_bit_finite_size_mask N n selected).mpr ⟨h, trivial⟩)
      have hR := hTailRange n hN
      have hEq : P = TREE n t jStar hn ht (leastStage_pos t ε hε) hR.1 :=
        congrArg Prod.fst (timedTreeFamily_large small ht hε fallback hFallback hn hR)
      have hRun : ServerFromDBWithinAddressBound p P ⌊Kaddr * (n : ℝ)⌋₊ baseT := by
        rw [hEq]
        exact hActive n ((le_max_left ..).trans hN) hn hR.1
      have hB' : ⌊Kaddr * (n : ℝ)⌋₊ ≤ B :=
        Nat.floor_mono (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg n))
      exact RAddr.runsWithinAddressBound_mono (hRun b) hB' (Nat.le_add_right ..)
  apply RAddr.runsWithinAddressBound_mono he le_rfl
  have hScale : 1 ≤ (n : ℝ) ^ (1 + ε) := Real.one_le_rpow hn₁ (by linarith)
  simpa only [T, baseT, Nat.add_assoc] using floor_scaled_add (a := Kserver) hScale (K + 7)

end DesignPIR.Lib.RTreeTime
