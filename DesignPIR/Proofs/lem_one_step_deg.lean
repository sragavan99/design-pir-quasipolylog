import DesignPIR.Lib.SServers.Placing

namespace DesignPIR

open Finset
open Lib.SServers

theorem lem_one_step_deg : Statements.lem_one_step_deg := by
  intro w _
  constructor
  · intro w' k T F _ _ hF hk hT place Y
    exact ⟨answer_recursion_step_linear F place Y, fun c =>
      ⟨answer_recursion_step_degree F hT place Y c, answer_recursion_step_add F hF hk place Y c⟩⟩
  · intro n R _ record width k F place Y _ g hzero hstep j
    induction j using Fin.induction with
    | zero =>
      constructor
      · intro db db'
        funext a
        change cubeCoeff (g 0 (db + db')) a = cubeCoeff (g 0 db) a + cubeCoeff (g 0 db') a
        simp only [cubeCoeff, hzero, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun i _ => ?_
        split <;> simp
      · intro r db
        funext a
        change cubeCoeff (g 0 (r • db)) a = r • cubeCoeff (g 0 db) a
        simp only [cubeCoeff, hzero, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun i _ => ?_
        split <;> simp [Pi.smul_apply, smul_eq_mul]
    | succ j ih =>
      let step := (answer_recursion_step_linear (F j) (place j) (Y j)).mk' _
      let restrict : (Finset (Fin w) → F2) →ₗ[F2] RecursionTable w (width j) :=
        { toFun := fun f a => f a.val
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let comp := step.comp (restrict.comp (ih.mk' _))
      have hcomp : (fun db : Bits n => fun a : Finset (Fin w) => cubeCoeff (g j.succ db) a) =
          (comp : Bits n → (Finset (Fin w) → F2)) := by
        funext db a
        rw [(hstep j db).2]
        rfl
      rw [hcomp]
      exact ⟨comp.map_add, comp.map_smul⟩

end DesignPIR
