import DesignPIR.Defs.WordRAM
import CslibFrontier.Computability.WordRAM.CountingLoop

/-!
# Word bounds and list outputs

The word-length bounds are mathematical inequalities. A routine can use these inequalities
without ever computing the physical word capacity. List-valued routines supply the length
at their result address and the elements starting one word later.
-/

namespace DesignPIR.Lib.RamKit

open Cslib.WordRAM
variable {r : ℕ}

theorem succ_le_pow_log_succ (n : ℕ) : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) :=
  Nat.lt_pow_succ_log_self one_lt_two n

theorem fits_of_lt_succ_pow {W k n v : ℕ} (hW : logWidth k n ≤ W)
    (hv : v < (n + 1) ^ k) : Fits W v :=
  (fits_of_lt_pow hv).mono hW

theorem fits_of_le_of_log_width {W k n v : ℕ} (hk : 1 ≤ k) (hW : logWidth k n ≤ W)
    (hv : v ≤ n) : Fits W v := by
  refine fits_of_lt_succ_pow hW (hv.trans_lt ?_)
  calc
    n < n + 1 := Nat.lt_succ_self _
    _ = (n + 1) ^ 1 := (pow_one _).symm
    _ ≤ (n + 1) ^ k := Nat.pow_le_pow_right (Nat.succ_pos n) hk

/-- The library's costed structured execution yields a list-valued execution of the compiled
program, charging one instruction for the final halt. -/
theorem executes_list_of_exec_within {B : Basis} {W r T : ℕ} {c : Code B r}
    {x y : Data r} {out : Fin r} {xs : List ℕ} (he : ExecWithin W c x y T)
    (hlen : y.mem (y.regs out) = xs.length) (hxs : Block.HoldsList (y.regs out + 1) xs y.mem)
    (hfit : Fits W (y.regs out + xs.length)) :
    ∃ t, ExecutesList W (c.program out) ⟨0, x⟩ xs t ∧ t ≤ T + 1 := by
  obtain ⟨t, ht, he⟩ := he
  have hlist := outputList_eq_iff.2 ⟨hlen, hxs⟩
  rw [← hlist] at hfit ⊢
  exact ⟨t + 1, he.executesList out hfit, Nat.add_le_add_right ht _⟩

/-- The executable counterpart of the packed-list output convention. Store the list length
at the address returned by the final halt. -/
def writeListHeaderCode (out len : Fin r) : Code Basis.standard r :=
  .op (.store out len)

/-- Installing a list header takes one instruction. -/
theorem write_list_header_code_exec {W r : ℕ} (x : Data r) (out len : Fin r) :
    Exec W (writeListHeaderCode out len) x (x.write (x.regs out) (x.regs len)) 1 :=
  Exec.store

/-- Compose the length-header store with the final halt, when the list already occupies
the words after its designated return address. -/
theorem executes_list_with_header {W r T : ℕ} {c : Code Basis.standard r}
    {x y : Data r} {out len : Fin r} {xs : List ℕ} (he : ExecWithin W c x y T)
    (hlen : y.regs len = xs.length) (hxs : Block.HoldsList (y.regs out + 1) xs y.mem)
    (hfit : Fits W (y.regs out + xs.length)) :
    ∃ t, ExecutesList W ((Code.seq c (writeListHeaderCode out len)).program out) ⟨0, x⟩ xs t ∧
      t ≤ T + 2 := by
  refine executes_list_of_exec_within
    (he.seq (write_list_header_code_exec y out len).within) ?_ ?_ hfit
  · simpa only [Data.write_mem, Data.write_regs, Function.update_self] using hlen
  · apply hxs.frame
    intro a ha _
    exact Function.update_of_ne (by omega) _ _

/-- A convenience form of the frozen time predicate for compiled structured code. -/
theorem runs_within_of_exec {α : Type} {r k n T : ℕ} {c : Code Basis.standard r}
    {out : Fin r} {enc : ℕ → α → List ℕ} {f : ℕ → α → List ℕ}
    (hfit : ∀ W, logWidth k n ≤ W → ∀ a, InputFits W (enc W a))
    (h : ∀ W, logWidth k n ≤ W → ∀ a,
      ∃ y, ExecWithin W c (.init (enc W a)) y T ∧
        y.mem (y.regs out) = (f W a).length ∧
        Block.HoldsList (y.regs out + 1) (f W a) y.mem ∧
        Fits W (y.regs out + (f W a).length)) :
    DesignPIR.WordRAM.RunsWithin (c.program out) k n enc f (T + 1) := by
  intro W hW
  refine ⟨hfit W hW, ?_⟩
  intro a w hw _
  subst w
  obtain ⟨y, he, hlen, hwords, ho⟩ := h W hW a
  exact executes_list_of_exec_within he hlen hwords ho

end DesignPIR.Lib.RamKit
