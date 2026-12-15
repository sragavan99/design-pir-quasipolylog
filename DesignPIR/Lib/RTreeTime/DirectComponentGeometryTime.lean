import DesignPIR.Lib.RTreeTime.DirectComponentGeometry
import DesignPIR.Lib.TreeServers.LeafPreparationPrefixBounds
import DesignPIR.Lib.TwoServers.PrepDecoderBounds

/-! The widened root fits the same time allowance as the descendant components. -/

namespace DesignPIR.Lib.RTreeTime

open RAddr Summaries SummariesAlt TreeServers TwoServers

private theorem wide_read_path_time_le_stage (J jStar : ℕ) (hStar : jStar ≤ J) :
    wideReadPathTime jStar (J - jStar) ≤ 2000 * (2 ^ J) ^ 4 := by
  let v := 2 ^ J
  have hStage : J + 1 ≤ v := Nat.lt_two_pow_self
  have hDepth : J - jStar + 2 ≤ 2 * v := by omega
  have hWidth : lagrangeWidth J + 1 = 2 * v := by
    unfold lagrangeWidth v
    rw [Nat.sub_add_cancel (Nat.two_pow_pos _), pow_succ, Nat.mul_comm]
  calc
    _ ≤ (J - jStar + 2) * (500 * (J + 1) ^ 2 * (lagrangeWidth J + 1)) := by
      simpa only [Nat.add_sub_of_le hStar] using wideReadPathTime_le jStar (J - jStar)
    _ ≤ (2 * v) * (500 * v ^ 2 * (2 * v)) := by
      rw [hWidth]
      gcongr
    _ = _ := by dsimp only [v]; ring

private theorem wide_path_geometry_time_le_stage (J jStar : ℕ) (hStar : jStar < J) :
    widePathGeometryTime jStar (J - jStar) ≤ 200 + 220 * (2 ^ J) ^ 2 + 62 * 2 ^ J := by
  let child := J - jStar - 1
  let terminals := 2 ^ child
  let v := 2 ^ J
  have hChild : child = J - 1 - jStar := by dsimp [child]; omega
  have hTerminals : terminals ≤ v := Nat.pow_le_pow_right two_pos (by dsimp [child]; omega)
  have hSlots : terminals * lagrangeWidth jStar ≤ v := by
    calc
      _ ≤ (2 ^ child) * 2 ^ (jStar + 1) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
      _ = v := by
        rw [← pow_add]
        congr 1
        dsimp [child]
        omega
  have hEmit : emitPathGeometryBudget jStar child ≤ 110 * v ^ 2 := by
    calc
      _ ≤ (97 + 13 * lagrangeWidth jStar) * terminals ^ 2 := by
        simpa only [truncationBlocks, terminals, hChild] using
          emitPathGeometryBudget_le_blocks (J - 1) jStar
      _ = 97 * terminals ^ 2 + 13 * terminals * (terminals * lagrangeWidth jStar) := by ring
      _ ≤ 97 * v ^ 2 + 13 * v * v := by gcongr
      _ = 110 * v ^ 2 := by ring
  change 200 + 2 * (emitPathGeometryBudget jStar child + 8 * terminals +
    23 * (terminals * lagrangeWidth jStar)) ≤ 200 + 220 * v ^ 2 + 62 * v
  omega

/-- The widened root component fits the uniform allowance used for the ancestor sweep. -/
theorem direct_root_component_time_le {J jStar : ℕ} (hStar : jStar < J) :
    directRootComponentTime J jStar ≤ leafPreparationAncestorTime J := by
  let v := 2 ^ J
  have hv : 2 ≤ v := Nat.pow_le_pow_right two_pos (by omega : 1 ≤ J)
  have hOne : 1 ≤ v ^ 2 := Nat.pow_pos (by omega)
  have hSquare : v ≤ v ^ 2 := Nat.le_self_pow (by decide) _
  have hFourth : 4 * v ^ 2 ≤ v ^ 4 := by
    calc
      _ ≤ v ^ 2 * v ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hv 2)
      _ = _ := by ring
  have hWidth : lagrangeWidth J ≤ 2 * v := by
    unfold lagrangeWidth v
    rw [pow_succ, Nat.mul_comm]
    exact Nat.sub_le ..
  have hRead : wideReadPathTime jStar (J - jStar) ≤ 2000 * v ^ 4 :=
    wide_read_path_time_le_stage J jStar hStar.le
  have hGeometry : widePathGeometryTime jStar (J - jStar) ≤ 200 + 220 * v ^ 2 + 62 * v :=
    wide_path_geometry_time_le_stage J jStar hStar
  change 120 + wideReadPathTime jStar (J - jStar) + widePathGeometryTime jStar (J - jStar) +
    35 * lagrangeWidth J ≤ 2300 * v ^ 4
  omega

end DesignPIR.Lib.RTreeTime
