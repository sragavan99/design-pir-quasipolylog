import DesignPIR.Lib.TreeServers.PrepLeaf
import DesignPIR.Lib.TreeServers.Contracts
import DesignPIR.Lib.TreeServers.Dispatch

/-! Compose fitted region callbacks into one preprocessing program for the concrete tree. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeBuild Finset Filter

/-- The fixed depth used by a leaf-specific server body. -/
def serverLeafLevel (t : ℕ) (b : Fin (t + 1)) : ℕ :=
  (tree t).leafDepth (leaves t b) - 1

theorem server_leaf_depth {t n jStar : ℕ} (cfg : Configuration jStar) (hn : 2 ≤ n)
    (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (b : Fin (t + 1)) :
    (tree t).leafDepth (leaves t b) = serverLeafLevel t b + 1 := by
  obtain ⟨ℓ, _, _, _, hd, _⟩ := scheme_leaf_parent cfg hn ht hJ b
  simp only [serverLeafLevel, hd, Nat.add_sub_cancel]

/-- Relate the logical region partition to the exact stored length of the leaf. -/
theorem prep_leaf_length {t n jStar : ℕ} (cfg : Configuration jStar) (hn : 2 ≤ n)
    (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (b : Fin (t + 1)) :
    let ℓ := serverLeafLevel t b
    let J := firstTreeStage n
    (scheme cfg n t hn ht hJ).dlen b =
      2 ^ componentBits J jStar (ℓ + 1) * prepLeafRegionLength J jStar ℓ := by
  dsimp only
  rw [prep_leaf_regions_mul,
    scheme_storageLength cfg hn ht hJ b _ (server_leaf_depth cfg hn ht hJ b), stored_length_eq_two_pow]

/-- View the frozen leaf's preprocessing output as a whole number of padded regions. -/
noncomputable def prepLeafTable {t n jStar : ℕ} (cfg : Configuration jStar) (hn : 2 ≤ n)
    (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (b : Fin (t + 1)) (db : Bits n) :
    let ℓ := serverLeafLevel t b
    let J := firstTreeStage n
    Bits (2 ^ componentBits J jStar (ℓ + 1) * prepLeafRegionLength J jStar ℓ) :=
  fun i => (scheme cfg n t hn ht hJ).prep b db (Fin.cast (prep_leaf_length cfg hn ht hJ b).symm i)

private theorem pack_fin_cast {W a b : ℕ} (h : a = b) (xs : Bits a) :
    pack W (fun i : Fin b => xs (Fin.cast h.symm i)) = pack W xs := by
  subst b
  rfl

@[simp] theorem pack_prep_leaf_table {W t n jStar : ℕ} (cfg : Configuration jStar) (hn : 2 ≤ n)
    (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (b : Fin (t + 1))
    (db : Bits n) :
    pack W (prepLeafTable cfg hn ht hJ b db) = pack W ((scheme cfg n t hn ht hJ).prep b db) :=
  pack_fin_cast (prep_leaf_length cfg hn ht hJ b) _

private abbrev prepBank (scratch : ℕ) : Fin 32 → Fin (32 + scratch) := Fin.castAdd scratch

/-- The one remaining local preprocessing computation. The body is fixed for each leaf
before the database length is given. It preserves the whole input and all other output bits
while installing the chosen logical region. -/
def PrepRegionsFor {t jStar : ℕ} (cfg : Configuration jStar) (ht : 2 ≤ t) : Prop :=
  ∃ (scratch k n₀ K : ℕ) (regionCode : Fin (t + 1) → Code Basis.standard (32 + scratch)),
    ∀ n ≥ n₀, ∀ (hn : 2 ≤ n) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
      (b : Fin (t + 1)) (db : Bits n) (W : ℕ), logWidth k n ≤ W → 0 < W →
      let ℓ := serverLeafLevel t b
      let J := firstTreeStage n
      let C := 2 ^ componentBits J jStar (ℓ + 1)
      let R := prepLeafRegionLength J jStar ℓ
      let d := truncationBlocks (J - ℓ * jStar) jStar
      let header := 3 + packedWordCount W n
      let table := prepLeafTable cfg hn ht hJ b db
      let origin : Data (32 + scratch) := .init (n :: b.val :: pack W db)
      ∀ (slot : Fin C) (x : Data (32 + scratch)),
        PrepLeafRegionCall (prepBank scratch) W n J header C R table origin slot x →
        ∃ y, ExecWithin W (regionCode b) x y (K * (d * R)) ∧
          PrepLeafRegionResult (prepBank scratch) W n J header C R table origin slot y

/-- The sum bounds the word constant of every static leaf setup. -/
def allLeafSetupWidth (t jStar : ℕ) : ℕ :=
  4 + ∑ b : Fin (t + 1), serverSetupWidth jStar (serverLeafLevel t b)

theorem server_setup_width_le_all (t jStar : ℕ) (b : Fin (t + 1)) :
    serverSetupWidth jStar (serverLeafLevel t b) ≤ allLeafSetupWidth t jStar :=
  (single_le_sum (f := fun b => serverSetupWidth jStar (serverLeafLevel t b))
    (fun _ _ => Nat.zero_le _) (mem_univ b)).trans (Nat.le_add_left _ _)

private def prepTreeCode {t jStar scratch : ℕ}
    (regionCode : Fin (t + 1) → Code Basis.standard (32 + scratch)) : Code Basis.standard (32 + scratch) :=
  dispatchLeafFromInitCode (prepBank scratch 0) (prepBank scratch 1) fun b =>
    prepLeafCode (prepBank scratch) (regionCode b) jStar (serverLeafLevel t b)

set_option maxHeartbeats 900000 in
/-- Uniform and exact region callbacks give the frozen preprocessing inequality. -/
theorem prep_for_of_regions (htree : Legacy.Statements.lem_depir_tree) (hcounts : Statements.lem_depir_counts)
    {t jStar : ℕ} (cfg : Configuration jStar) (ht : 2 ≤ t)
    (hregion : PrepRegionsFor cfg ht) : PrepFor cfg ht := by
  obtain ⟨scratch, kRegion, nRegion, K, body, hbody⟩ := hregion
  obtain ⟨nComm, hComm⟩ := eventually_atTop.1 (eventually_comm_le_database htree hcounts cfg ht)
  let r := Nat.clog 2 (t + 1)
  let k := max kRegion (allLeafSetupWidth t jStar)
  let n₀ := max (max 4 t) (max nRegion (max nComm (2 ^ jStar + 2)))
  let Kprep := 2 * (K + 74 + 140 * 2 ^ jStar * r + (3 * t + 6))
  refine ⟨Kprep, 32 + scratch, (prepTreeCode (jStar := jStar) body).program (prepBank scratch 20), k, n₀, ?_⟩
  intro n hn hn₂ hJ
  let P := scheme cfg n t hn₂ ht hJ
  have hn₄ : 4 ≤ n := (le_max_left ..).trans ((le_max_left ..).trans hn)
  have htn : t ≤ n := (le_max_right ..).trans ((le_max_left ..).trans hn)
  have hn' := le_of_max_le_right hn
  have hnr : nRegion ≤ n := le_of_max_le_left hn'
  have hnc : nComm ≤ n := le_of_max_le_left (le_of_max_le_right hn')
  have hcut : 2 ^ jStar + 2 ≤ n := le_of_max_le_right (le_of_max_le_right hn')
  have hcomm := hComm n hnc hn₂ hJ
  dsimp only
  intro b
  let ℓ := serverLeafLevel t b
  let J := firstTreeStage n
  let C := 2 ^ componentBits J jStar (ℓ + 1)
  let R := prepLeafRegionLength J jStar ℓ
  let d := truncationBlocks (J - ℓ * jStar) jStar
  let T := K * (d * R)
  let steps := 3 * b.val + 6 + prepLeafTime n jStar ℓ C T
  have hDepth := server_leaf_depth cfg hn₂ ht hJ b
  have hℓ : ℓ < (tree t).height := by
    have hb := leaf_depth_le_height (tree t) (leaves t b)
    omega
  have hℓr : ℓ + 1 ≤ r := (Nat.succ_le_of_lt hℓ).trans (tree_height_le t)
  have hstage : (ℓ + 1) * jStar ≤ J := (Nat.mul_le_mul_right _ hℓr).trans hJ.le
  have hD : C * R = 2 ^ storageBits J jStar ℓ := prep_leaf_regions_mul ..
  have hpD : P.dlen b = C * R := prep_leaf_length cfg hn₂ ht hJ b
  have hk4 : 4 ≤ k := (Nat.le_add_right _ _).trans (le_max_right ..)
  have hk₁ : 1 ≤ k := by omega
  have setup (W : ℕ) (hW : logWidth k n ≤ W) :
      0 < W ∧ Fits W (2 * n) ∧ (∀ i ≤ ℓ, LevelFits W J jStar i) ∧
        Fits W (3 + packedWordCount W n + 1 + packedWordCount W (C * R)) := by
    have hW' := (logWidth_mono ((server_setup_width_le_all t jStar b).trans (le_max_right ..))
      le_rfl).trans hW
    have hWpos : 0 < W := by
      have hkw : 1 ≤ logWidth k n := Nat.mul_pos hk₁ (Nat.succ_pos _)
      omega
    obtain ⟨hfit, hf, _⟩ :=
      server_setup_fits_of_comm_le .prep cfg hn₄ ht hJ hcomm hℓ hcut hW'
    exact ⟨hWpos, hfit, hf, hD ▸ prep_leaf_output_end_fits hn₂ hW'⟩
  have hrun : RunsWithin ((prepTreeCode (jStar := jStar) body).program (prepBank scratch 20)) k n
      (prepInput P b) (fun W db => pack W (P.prep b db)) (steps + 1) := by
    apply runs_within_of_exec
    · intro W hW db
      obtain ⟨hpos, hfit, _, _⟩ := setup W hW
      have hdb := packed_word_count_le hpos n
      have hb : b.val ≤ n := (Nat.lt_succ_iff.mp b.isLt).trans htn
      change InputFits W (n :: b.val :: pack W db)
      refine ⟨hfit.of_le ?_, ?_⟩
      · simp only [List.length_cons, length_pack hpos]
        omega
      · intro v hv
        simp only [List.mem_cons] at hv
        rcases hv with rfl | rfl | h
        · exact hfit.of_le (by omega)
        · exact hfit.of_le (by omega)
        · exact pack_fits _ h
    · intro W hW db
      obtain ⟨hpos, hfit, hfits, hend⟩ := setup W hW
      have hb : b.val ≤ n := (Nat.lt_succ_iff.mp b.isLt).trans htn
      have hdisp : Fits W (max 2 b.val) :=
        fits_of_le_of_log_width hk₁ hW (max_le hn₂ hb)
      let header := 3 + packedWordCount W n
      let table := prepLeafTable cfg hn₂ ht hJ b db
      let input := n :: b.val :: pack W db
      let leafCode := fun i => prepLeafCode (prepBank scratch) (body i) jStar (serverLeafLevel t i)
      let Q : Data (32 + scratch) → Prop := fun y =>
        y.regs (prepBank scratch 20) = header ∧ outputList y.mem (y.regs (prepBank scratch 20)) = pack W table
      have hh : ∃ y, ExecWithin W (leafCode b) (.init input) y (prepLeafTime n jStar ℓ C T) ∧ Q y := by
        obtain ⟨y, he, hp, hy, _⟩ := prep_leaf_code_execWithin (prepBank scratch)
          (Fin.castAdd_injective ..) (body b) db table (x := .init input)
          rfl hpos hn₂ hfit hstage hfits rfl hD hend
          (hbody n hnr hn₂ hJ b db W ((logWidth_mono (le_max_left ..) le_rfl).trans hW) hpos)
        exact ⟨y, he, hp, hy⟩
      obtain ⟨y, he, hpointer, hlist⟩ :=
        dispatch_leaf_from_init_execWithin (prepBank scratch 0) (prepBank scratch 1)
          (fun he => (by decide : (0 : Fin 32) ≠ 1) (Fin.castAdd_injective 32 scratch he)) leafCode b (pack W db) hdisp Q hh
      rw [pack_prep_leaf_table] at hlist
      refine ⟨y, he, (outputList_eq_iff.mp hlist).1, (outputList_eq_iff.mp hlist).2, ?_⟩
      rw [hpointer, length_pack hpos, hpD]
      exact hend.of_le (by dsimp [header]; omega)
  intro W hW
  obtain ⟨hfit, he⟩ := hrun W hW
  refine ⟨hfit, he.mono (fun _ _ => ?_) (fun _ _ hw => hw)⟩
  have hbudget := prep_leaf_time_le_allowance (K := K) hn₄
    (show 0 < C from Nat.two_pow_pos _) (show 0 < R from Nat.two_pow_pos _)
    (show T ≤ K * (truncationBlocks (firstTreeStage n - ℓ * jStar) jStar * R) from le_rfl)
    (3 * b.val + 6)
  rw [hpD]
  apply (show steps + 1 ≤ _ by convert hbudget using 1; unfold steps; omega).trans
  apply Nat.floor_mono
  have hk' : 2 * (K + 74 + 140 * 2 ^ jStar * (ℓ + 1) + (3 * b.val + 6)) ≤ Kprep := by
    unfold Kprep
    gcongr
    exact Nat.lt_succ_iff.mp b.isLt
  have hlog : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hk') (by positivity)) hlog

end DesignPIR.Lib.TreeServers
