import DesignPIR.Lib.RTreeTime.LocalPrepContracts
import DesignPIR.Lib.RTreeTime.PrepAdmission
import DesignPIR.Lib.RTreeTime.PrepCanonicalGeometry
import DesignPIR.Lib.RTreeTime.PrepLeaf

/-! The canonical regional source, tabulation and bounded local leaf preprocessing. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM TreeBuild TreeServers RTimingFacts RamKit TwoServers Filter

open private canonicalPrepOracleTime canonicalPrepGeometryPoly eventually_canonical_prep_numeric
  canonical_prep_geometry_time_le from DesignPIR.Lib.TreeServers.PrepRegionSource
open private server_setup_time_le_log_succ from DesignPIR.Lib.TreeServers.PrepLeaf

private def prepInverseCoefficient (t jStar : ℕ) : ℕ :=
  let r := Nat.clog 2 (t + 1)
  r * (80 * 2 ^ (r * jStar + 1) + 58) + 49

private def prepRegionCoefficient (t jStar level : ℕ) : ℕ :=
  let q := prepTerminalAlphabet jStar level
  let cost := canonicalPrepOracleTime jStar level
  prepInverseCoefficient t jStar + 24 + (q * (cost + 40) + 110 * q + 24 + 9)

private noncomputable def canonicalRegionPrepCode {jStar : ℕ} (hStar : 1 ≤ jStar)
    (level : ℕ) : Code Basis.standard 392 :=
  prepRegionTabulateCode canonicalPrepRegionBanks canonicalPrepRegionValid
    (prepRegionSourceCode canonicalPrepRegionBanks canonicalPrepRegionValid canonicalPrepInverseBank
      (canonicalPrepRegionGeometry jStar level) 1 jStar level)
    (canonicalPrepTerminalOracle Legacy.lem_tower Legacy.prop_truncation hStar (alphabetBits jStar level))
    prepTerminalFactorSlots

set_option maxHeartbeats 1000000 in
/-- An occupied component runs the checked bounded geometry, inverse, factor table,
and tabulation. The other components keep the zero padding. -/
private theorem canonical_region_prep_code_execBounded {n t jStar W L : ℕ}
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (b : Fin (t + 1)) (db : Bits n) (hB : LocalTreePrepAdmission n t jStar hn ht hStar hJ W L b) :
    let cfg := treeConfiguration hStar
    let level := serverLeafLevel t b
    let J := firstTreeStage n
    let C := 2 ^ componentBits J jStar (level + 1)
    let R := prepLeafRegionLength J jStar level
    let d := truncationBlocks (J - level * jStar) jStar
    let header := 3 + packedWordCount W n
    let H := header + 1 + packedWordCount W (C * R)
    let table := prepLeafTable cfg hn ht hJ b db
    let origin : Data 392 := .init (n :: b.val :: pack W db)
    prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + R →
    4 * lagrangeWidth J ≤ R →
    canonicalPrepGeometryPoly jStar level * (2 ^ J) ^ 9 ≤ R →
    ∀ (slot : Fin C) (x : Data 392),
      PrepLeafRegionCall canonicalPrepRegionBanks.leaf W n J header C R table origin slot x →
      ∃ y, ExecBounded W L (canonicalRegionPrepCode hStar level) x y
          (prepRegionCoefficient t jStar level * (d * R)) ∧
        PrepLeafRegionResult canonicalPrepRegionBanks.leaf W n J header C R table origin slot y := by
  intro cfg level J C R d header H table origin hWork hPair hGeometryTime slot x hLeaf
  let q := prepTerminalAlphabet jStar level
  let μ := summaryLength jStar (2 ^ alphabetBits jStar level)
  let cost := canonicalPrepOracleTime jStar level
  let K := prepInverseCoefficient t jStar
  let dR := d * R
  have hd : 1 ≤ d := Nat.one_le_two_pow
  have hR : 1 ≤ R := Nat.one_le_two_pow
  have hdR : 1 ≤ dR := Nat.mul_pos hd hR
  have hWpos : 0 < W := by have := hB.width; omega
  have hDbFit : Fits W n := hB.database.of_le (by omega)
  have hFitD : Fits W (C * R) := prep_leaf_regions_mul J jStar level ▸
    (hB.levels level le_rfl).stored
  have hFitC : Fits W C := hFitD.of_le (Nat.le_mul_of_pos_right _ hR)
  have hEnd : H + R + (q + 4) * R ≤ L := hB.regionEnd
  have hFitEnd : Fits W (H + R + (q + 4) * R) := hB.frontierFits.of_le hEnd
  have hOutput : header + 1 + (pack W (prepLeafPrefix table slot.val)).length ≤ L := by
    rw [length_pack hWpos]
    exact (Nat.le_add_right H _).trans ((Nat.le_add_right ..).trans hEnd)
  have hTimePath (i : Fin (level + 1)) :
      11 + (22 + readComponentGeometryTime jStar (J - i.val * jStar - jStar) +
        (6 * lagrangeWidth (J - i.val * jStar) + 24)) ≤ 2300 * (2 ^ J) ^ 4 := by
    apply canonical_prep_path_time_le (Nat.sub_le ..)
    have hThis := (Nat.mul_le_mul_right jStar (Nat.succ_le_of_lt i.isLt)).trans hB.stageBound
    rw [Nat.succ_mul] at hThis
    exact Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hThis)
  have hGeom := canonical_prep_region_geometry_execBounded (evalCost := cost)
    Legacy.lem_tower Legacy.prop_truncation hStar ht hn hJ b db hB.width hDbFit hB.stageFits
    hB.rootWidth hB.rootField hB.inverseWidth hB.keyFits le_rfl hB.shiftFits
    hFitC hFitEnd hEnd hWork hPair hTimePath
  have hSetupBank : Function.Injective (prepRegionSetupBank canonicalPrepRegionBanks) :=
    consecutive_prep_region_setup_bank_injective 18 281
  have hInputFit : Fits W (H + 1 * R + (q + 4) * R) := by rwa [one_mul]
  obtain ⟨z, hz, hzReady⟩ := prep_region_source_code_execBounded
    (geometryTime := R) (initialTime := K * dR) (reserve := 1)
    canonical_prep_region_initial_bank hSetupBank hB.stageBound hB.stageFits hLeaf hInputFit
    (fun a hCall hSetup => by
      rw [one_mul] at hSetup
      obtain ⟨w, hw, hwPost⟩ := hGeom slot x a hCall hSetup
      exact ⟨w, hw.mono ((canonical_prep_geometry_time_le hB.stageBound).trans hGeometryTime), hwPost⟩)
  obtain ⟨y, hy, hyPost⟩ := prep_region_tabulate_code_execBounded hd hFitD
    (hB.frontierFits.of_le hOutput) hOutput ⟨z, hz, hzReady⟩
  have hSourceTime : R + K * dR + 23 ≤ (K + 24) * dR := by
    have hRle := Nat.le_mul_of_pos_left R hd
    have h23 := Nat.le_mul_of_pos_right 23 hdR
    rw [Nat.add_mul, show 24 * dR = 1 * dR + 23 * dR by ring, one_mul]
    omega
  have hTime : prepRegionTabulateTime d q μ cost (R + K * dR + 23) ≤
      prepRegionCoefficient t jStar level * dR := by
    let k := q * (cost + 40) + 110 * q + 24 + 9
    change R + K * dR + 23 + k * dR ≤ (K + 24 + k) * dR
    rw [Nat.add_mul (K + 24)]
    exact Nat.add_le_add_right hSourceTime _
  exact ⟨y, hy.mono hTime, hyPost⟩

private theorem prep_leaf_time_le_natural {n jStar level C R T K : ℕ} (hn : 4 ≤ n)
    (hC : 0 < C) (hR : 0 < R)
    (hT : T ≤ K * (truncationBlocks (firstTreeStage n - level * jStar) jStar * R)) :
    prepLeafTime n jStar level C T ≤
      (K + 74 + 140 * 2 ^ jStar * (level + 1)) * (C * R) * (Nat.log 2 n + 1) := by
  let M := Nat.log 2 n + 1
  let d := truncationBlocks (firstTreeStage n - level * jStar) jStar
  let B := 140 * 2 ^ jStar * (level + 1)
  have hD : 1 ≤ C * R := Nat.mul_pos hC hR
  have hd : 1 ≤ d := Nat.one_le_two_pow
  have hdM : d ≤ M :=
    (Nat.pow_le_pow_right two_pos ((Nat.sub_le ..).trans (Nat.sub_le ..))).trans
      (stage_power_le_log_succ (by omega))
  have hsetup : serverSetupTime n jStar level ≤ (53 + B) * (C * R * M) :=
    (server_setup_time_le_log_succ hn).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left M hD))
  have hT' : T + 4 ≤ (K + 4) * (d * R) := by
    rw [Nat.add_mul]
    exact Nat.add_le_add hT (Nat.le_mul_of_pos_right 4 (Nat.mul_pos hd hR))
  have hLoop : C * (T + 4) ≤ (K + 4) * (C * R * M) := by
    calc
      _ ≤ C * ((K + 4) * (d * R)) := Nat.mul_le_mul_left C hT'
      _ = (K + 4) * (C * R * d) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hdM)
  have hglue : 16 ≤ 17 * (C * R * M) :=
    (by decide : 16 ≤ 17).trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hD (Nat.succ_pos _)))
  calc
    _ ≤ (53 + B) * (C * R * M) + (K + 4) * (C * R * M) + 17 * (C * R * M) :=
      Nat.add_le_add (Nat.add_le_add hsetup hLoop) hglue
    _ = _ := by change _ = (K + 74 + B) * (C * R) * M; ring

private noncomputable def canonicalLocalPrepCode {t jStar : ℕ} (hStar : 1 ≤ jStar)
    (b : Fin (t + 1)) : Code Basis.standard 392 :=
  let level := serverLeafLevel t b
  prepLeafCode canonicalPrepRegionBanks.leaf (canonicalRegionPrepCode hStar level) jStar level

set_option maxHeartbeats 1000000 in
/-- The bounded local leaf computation returns its low-first packed table for reordering
and concatenating by the common preprocessing program. -/
theorem local_tree_prep_for (hcounts : Statements.lem_depir_counts) {t jStar : ℕ}
    (ht : 2 ≤ t) (hStar : 1 ≤ jStar) : LocalTreePrepPrograms ht hStar := by
  classical
  obtain ⟨Kwork, Kwidth, hAdmission⟩ := local_tree_prep_admission hcounts ht hStar
  have hEvent (b : Fin (t + 1)) :=
    eventually_atTop.mp (eventually_canonical_prep_numeric jStar (serverLeafLevel t b))
  choose N hN using hEvent
  let N₀ := max 4 (Finset.univ.sup N)
  let cost (b : Fin (t + 1)) := prepRegionCoefficient t jStar (serverLeafLevel t b) +
    74 + 140 * 2 ^ jStar * (serverLeafLevel t b + 1)
  let Ktime := Finset.univ.sup cost
  refine ⟨Kwork, Ktime, Kwidth, N₀, 392, canonicalLocalPrepCode hStar, ?_⟩
  intro n hn₀ hn hJ W P layout frontier hW b db
  let cfg := treeConfiguration hStar
  let level := serverLeafLevel t b
  let J := firstTreeStage n
  let C := 2 ^ componentBits J jStar (level + 1)
  let R := prepLeafRegionLength J jStar level
  let d := truncationBlocks (J - level * jStar) jStar
  let T := prepRegionCoefficient t jStar level * (d * R)
  let header := 3 + packedWordCount W n
  let H := header + 1 + packedWordCount W (C * R)
  let input : Data 392 := .init (n :: b.val :: pack W db)
  let table := prepLeafTable cfg hn ht hJ b db
  let bank := canonicalPrepRegionBanks.leaf
  have hBank : bank.Injective := Fin.castAdd_injective 32 360
  have hB : LocalTreePrepAdmission n t jStar hn ht hStar hJ W frontier b :=
    hAdmission n hn hJ W hW b
  have hWpos : 0 < W := by have := hB.width; omega
  have hH : H ≤ frontier :=
    (Nat.le_add_right H R).trans ((Nat.le_add_right ..).trans hB.regionEnd)
  have hFitEnd : Fits W H := hB.frontierFits.of_le hH
  have hEnd : header + packedWordCount W (C * R) < frontier := by
    dsimp only [H] at hH
    omega
  have hN₀ := (Finset.le_sup (f := N) (Finset.mem_univ b)).trans ((le_max_right ..).trans hn₀)
  obtain ⟨hWork, hPair, hTime⟩ := hN b n hN₀
  obtain ⟨y, hy, hYHeader, hYOutput, _⟩ := prep_leaf_code_execBounded
    bank hBank (canonicalRegionPrepCode hStar level) (x := input) db table rfl hWpos hn
    hB.database hB.stageBound hB.levels (rfl : C = _) (prep_leaf_regions_mul ..) hFitEnd hEnd
    (fun slot x hCall =>
      canonical_region_prep_code_execBounded hn ht hStar hJ b db hB (hWork H) hPair hTime slot x hCall)
  have hLen : layout.length b = C * R := prep_leaf_length cfg hn ht hJ b
  have hExecTime := prep_leaf_time_le_natural ((le_max_left ..).trans hn₀)
    (Nat.two_pow_pos _ : 0 < C) (Nat.two_pow_pos _ : 0 < R) (le_refl T)
  have hTbound : prepLeafTime n jStar level C T ≤ Ktime * layout.length b * (Nat.log 2 n + 1) := by
    rw [hLen]
    exact hExecTime.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Finset.le_sup (f := cost) (Finset.mem_univ b))))
  have hPack : pack W table = pack W (treeLeafLegacyBits hn ht hStar hJ b db) :=
    (pack_prep_leaf_table cfg hn ht hJ b db).trans (pack_treeLeafLegacyBits hn ht hStar hJ b db).symm
  refine ⟨y, hy.mono hTbound, ?_, ?_⟩
  · rwa [hYHeader, hPack, ← length_pack hWpos db] at hYOutput
  · rw [← hPack, length_pack hWpos db, length_pack hWpos table]
    exact hEnd

end DesignPIR.Lib.RTreeTime
