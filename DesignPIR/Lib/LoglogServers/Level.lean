import DesignPIR.Lib.LoglogServers.CubeDegree
import DesignPIR.Lib.SServers.Recursion

/-! The scalar answer and residual polynomial at one level of the one-sided recursion. -/

namespace DesignPIR.Lib.LoglogServers

open Finset BooleanCube SServers

private noncomputable def quadraticEntries {w w' : ℕ} {s : Finset (Fin w)}
    (place : s ↪ Fin w') (Y : RecursionTable w 2) : QuadraticTable w' :=
  fun u => placedEntries place Y u.val

private noncomputable def residualTerm {w w' : ℕ} {s : Finset (Fin w)}
    (f : QuadraticTable w' → F2) (place : s ↪ Fin w') (Y : RecursionTable w 2)
    (x : Bits w) : F2 :=
  f (quadraticEntries place Y + fun u => shift (placedVariables place x) u.val) + cubeMono s x

/-- The coefficient extraction map on the Boolean cube, truncated at a given degree. -/
noncomputable def boundedCoefficients (w d : ℕ) :
    (Bits w → F2) →ₗ[F2] RecursionTable w d where
  toFun g s := cubeCoeff g s.val
  map_add' g h := by ext s; exact sum_add_distrib
  map_smul' c g := by ext s; exact (mul_sum _ _ _).symm

/-- The bit `κ(g,Y)` returned by the server with the shifted table. -/
noncomputable def oneSidedScalar {w w' : ℕ}
    (f : QuadraticTable w' → F2) (place : (s : BoundedSubset w w') → s.val ↪ Fin w')
    (Y : RecursionTable w 2) : RecursionTable w w' →ₗ[F2] F2 where
  toFun c := ∑ s, c s * f (quadraticEntries (place s) Y)
  map_add' c d := by simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' r c := by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, RingHom.id_apply]

/-- The lower-degree polynomial `g_Y` passed to the next level. -/
noncomputable def oneSidedResidual {w w' : ℕ}
    (f : QuadraticTable w' → F2) (place : (s : BoundedSubset w w') → s.val ↪ Fin w')
    (Y : RecursionTable w 2) : RecursionTable w w' →ₗ[F2] (Bits w → F2) where
  toFun c x := ∑ s, c s * residualTerm f (place s) Y x
  map_add' c d := by funext x; simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' r c := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, RingHom.id_apply]

private theorem cubeDeg_placed_le {w w' d : ℕ} {s : Finset (Fin w)} (place : s ↪ Fin w')
    {g : Bits w' → F2} (hg : cubeDeg g ≤ (d : WithBot ℕ)) :
    cubeDeg (fun x => g (placedVariables place x)) ≤ (d : WithBot ℕ) := by
  classical
  have heq : (fun x => g (placedVariables place x)) =
      fun x => ∑ u, cubeCoeff g u * cubeMono (placedPreimage place u) x := by
    funext x
    rw [eq_sum_cubeMono_smul_cubeCoeff g (placedVariables place x)]
    refine sum_congr rfl fun u _ => ?_
    simp only [smul_eq_mul, (placing place x (0 : RecursionTable w 2)).1 u |>.1, mul_comm]
  rw [heq, cubeDeg_le_iff]
  intro a ha
  rw [cubeCoeff_sum_mul]
  refine sum_eq_zero fun u _ => ?_
  by_cases h : a = placedPreimage place u
  · have hcard := ((placing place (0 : Bits w) (0 : RecursionTable w 2)).1 u).2
    have hu : d < u.card := (h ▸ ha).trans_le hcard
    rw [cubeDeg_le_iff.mp hg u hu, zero_mul]
  · rw [cubeCoeff_cubeMono, ite_eq_right h, mul_zero]

private theorem cubeDeg_residualTerm_le {w w' T : ℕ} {s : Finset (Fin w)}
    {f : QuadraticTable w' → F2} (hf : IsOneSidedStep f T)
    (place : s ↪ Fin w') (Y : RecursionTable w 2) :
    cubeDeg (residualTerm f place Y) ≤ (T : WithBot ℕ) := by
  let g : Bits w' → F2 := fun l => f (quadraticEntries place Y + fun u => shift l u.val) +
    shift l univ
  have hg : cubeDeg g ≤ (T : WithBot ℕ) := hf.2 (quadraticEntries place Y)
  have hdeg := cubeDeg_placed_le (g := g) place hg
  have heq : residualTerm f place Y = fun x => g (placedVariables place x) := by
    funext x
    exact congrArg (fun z => f (quadraticEntries place Y +
      fun u => shift (placedVariables place x) u.val) + z) (placing place x Y).2.1.symm
  rwa [← heq] at hdeg

/-- A one-sided level lowers the degree, and the residual and shifted scalar sum to the
input evaluation. Both operators are linear in the coefficients by construction. -/
theorem one_sided_level {w w' T : ℕ} {f : QuadraticTable w' → F2}
    (hf : IsOneSidedStep f T) (place : (s : BoundedSubset w w') → s.val ↪ Fin w')
    (Y : RecursionTable w 2) (g : Bits w → F2) (hg : cubeDeg g ≤ (w' : WithBot ℕ)) :
    cubeDeg (oneSidedResidual f place Y (boundedCoefficients w w' g)) ≤ (T : WithBot ℕ) ∧
      ∀ x : Bits w,
        oneSidedResidual f place Y (boundedCoefficients w w' g) x +
          oneSidedScalar f place (Y + monomialTable x) (boundedCoefficients w w' g) = g x := by
  constructor
  · change cubeDeg (fun x => ∑ s, boundedCoefficients w w' g s *
        residualTerm f (place s) Y x) ≤ (T : WithBot ℕ)
    apply cubeDeg_sum_mul_le
    intro s _
    exact cubeDeg_residualTerm_le hf (place s) Y
  · intro x
    let c := boundedCoefficients w w' g
    refine Eq.trans ?_ (sum_truncated_cube_coeff hg x)
    change (∑ s, c s * residualTerm f (place s) Y x) +
      (∑ s, c s * f (quadraticEntries (place s) (Y + monomialTable x))) =
        ∑ s, c s * cubeMono s.val x
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    have hshift : quadraticEntries (place s) (Y + monomialTable x) =
        quadraticEntries (place s) Y + fun u => shift (placedVariables (place s) x) u.val := by
      funext u
      exact (placing (place s) x Y).2.2 u.val u.property.2
    rw [residualTerm, hshift, ← mul_add, add_right_comm, ZModModule.add_self, zero_add]

end DesignPIR.Lib.LoglogServers
