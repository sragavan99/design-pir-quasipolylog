import DesignPIR.Defs.Finer
import DesignPIR.Defs.Schemes

/-!
# The introductory two-server PIR theorem
-/

namespace DesignPIR.Statements

open Filter Asymptotics

/-- `thm:intro-main`: for all sufficiently large `n` there is a correct, private one-round
two-server PIR scheme. Its communication satisfies `log₂ C ≤ (c* + o(1))(log₂ log₂ n)²`,
where `c* < 3.777` is the explicit constant of `thm:main-sharp`. The answers and reconstruction
are linear over `F₂` as specified immediately after the theorem. -/
def thm_intro_main : Prop :=
  cStar < 3.777 ∧
    ∃ (f : ℕ → ℝ) (n₀ : ℕ), f =o[atTop] (fun n => loglog n ^ 2) ∧
      ∀ n ≥ n₀, ∃ P : PIRScheme n 2,
        P.Correct (pirTask n) ∧ P.TPrivate 1 ∧ P.LinearAnswers ∧ P.LinearReconstruction ∧
        Real.logb 2 P.comm ≤ cStar * loglog n ^ 2 + f n

end DesignPIR.Statements
