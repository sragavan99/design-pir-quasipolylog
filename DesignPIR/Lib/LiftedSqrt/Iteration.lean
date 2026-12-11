import DesignPIR.Defs.DesignsMore

/-! Transport of designs along equal widths and the caps of iterated lifts. -/

namespace DesignPIR.Lib.LiftedSqrt

open Finset

@[simp] theorem rename_finCast_self {w : ℕ} (h : w = w) (F : MLPoly (Fin w)) :
    rename (Fin.cast h) F = F := by
  funext l y
  simp [rename]

theorem properties_rename_finCast {w w' : ℕ} (h : w = w') (F : MLPoly (Fin w))
    (k t d : ℕ) :
    let G := rename (Fin.cast h) F
    (IsDesign G ∧ G.HasQueryCap k ∧ G.HasAnswerCap t ∧ G.HasTableDegree d) ↔
      (IsDesign F ∧ F.HasQueryCap k ∧ F.HasAnswerCap t ∧ F.HasTableDegree d) := by
  subst w'
  simp only [rename_finCast_self]

/-- At each level, the lift keeps the query cap and doubles the preceding table degree.
The answer caps satisfy the recurrence `T ↦ 2 * T + 1`. -/
theorem iteratedLift_properties {w k : ℕ} (F : MLPoly (Fin w))
    (hF : IsDesign F ∧ F.HasQueryCap k ∧ F.HasAnswerCap 0 ∧ F.HasTableDegree 1)
    (hlift : ∀ (w' : ℕ) (G : MLPoly (Fin w')) (t d : ℕ),
        IsDesign G → G.HasQueryCap k → G.HasAnswerCap t → G.HasTableDegree d →
          IsDesign (lift G) ∧ (lift G).HasQueryCap k ∧
            (lift G).HasAnswerCap (2 * t + 1) ∧ (lift G).HasTableDegree (2 * d))
    (ℓ : ℕ) :
    let G := iteratedLift F ℓ
    IsDesign G ∧ G.HasQueryCap k ∧ G.HasAnswerCap (2 ^ ℓ - 1) ∧ G.HasTableDegree (2 ^ ℓ) := by
  induction ℓ with
  | zero =>
    change IsDesign (iteratedLift F 0) ∧ (iteratedLift F 0).HasQueryCap k ∧
      (iteratedLift F 0).HasAnswerCap (2 ^ 0 - 1) ∧ (iteratedLift F 0).HasTableDegree (2 ^ 0)
    unfold iteratedLift
    apply (properties_rename_finCast _ _ _ _ _).mpr
    exact hF
  | succ ℓ ih =>
    change IsDesign (iteratedLift F (ℓ + 1)) ∧ (iteratedLift F (ℓ + 1)).HasQueryCap k ∧
      (iteratedLift F (ℓ + 1)).HasAnswerCap (2 ^ (ℓ + 1) - 1) ∧
      (iteratedLift F (ℓ + 1)).HasTableDegree (2 ^ (ℓ + 1))
    unfold iteratedLift
    apply (properties_rename_finCast _ _ _ _ _).mpr
    rcases ih with ⟨hdesign, hq, ha, hd⟩
    have hpow : 0 < (2 : ℕ) ^ ℓ := by positivity
    have heq : 2 ^ (ℓ + 1) - 1 = 2 * (2 ^ ℓ - 1) + 1 := by
      rw [pow_succ']
      omega
    rw [heq, pow_succ']
    exact hlift _ _ _ _ hdesign hq ha hd

end DesignPIR.Lib.LiftedSqrt
