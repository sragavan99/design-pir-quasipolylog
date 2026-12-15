import DesignPIR.Defs.AddressBoundedRAM
import DesignPIR.Lib.TwoServers.Addresses
import DesignPIR.Lib.TreeMain.BoundedCalls

/-! Address admission and compiled structured execution. -/

namespace DesignPIR.Lib.RAddr

open Cslib.WordRAM DesignPIR.WordRAM

private theorem reaches_of_runs {r W m : ℕ} {p : Program Basis.standard r} {s t : State r}
    (h : Runs W p s t m) : Relation.ReflTransGen (Next W p) s t := by
  induction h with
  | refl => exact .refl
  | tail _ _ _ _ hnext ih => exact ih.tail hnext

private theorem halt_state_unique {r W m n v u : ℕ} {p : Program Basis.standard r}
    {s t z : State r} (ht : Runs W p s t m) (hz : Runs W p s z n)
    (hv : step W p t = .halt v) (hu : step W p z = .halt u) : t = z := by
  have deterministic : Relator.RightUnique (Next W p) := by
    intro a b c hb hc
    exact Outcome.next.inj (hb.symm.trans hc)
  have noNext {a b : State r} {i : ℕ} (ha : step W p a = .halt i)
      (hr : Relation.ReflTransGen (Next W p) a b) : a = b := by
    rcases hr.cases_head with he | ⟨c, hc, _⟩
    · exact he
    · rw [Next, ha] at hc
      cases hc
  rcases (reaches_of_runs ht).total_of_right_unique deterministic (reaches_of_runs hz) with hr | hr
  · exact noNext hv hr
  · exact (noNext hu hr).symm

/-- The returned interval of the structured execution bounds the interval at every halt. -/
theorem returnsBelow_of_exec {r W B m : ℕ} {c : Code Basis.standard r}
    {input : List ℕ} {y : Data r} (h : Exec W c (.init input) y m)
    (out : Fin r) (hout : y.regs out + (outputList y.mem (y.regs out)).length < B) :
    ReturnsBelow W (c.program out) input B := by
  have hr := h.runs (pc := 0) (p := c.program out) (Program.Contains.self _).append_left
  have hh : step W (c.program out) ⟨0 + c.size, y⟩ = .halt (y.regs out) :=
    step_halt (by simp [Code.program])
  intro t n v ht hv
  have he := halt_state_unique ht hr hv hh
  subst t
  have hval := Outcome.halt.inj (hv.symm.trans hh)
  simpa only [hval] using hout

/-- A bounded execution certifies the returned list as soon as its last address is bounded. -/
theorem returnsBelow_of_execBoundedExact {r W B m : ℕ} {c : Code Basis.standard r}
    {input : List ℕ} {y : Data r} (h : ExecBoundedExact W B c (.init input) y m)
    (out : Fin r) (hout : y.regs out + (outputList y.mem (y.regs out)).length < B) :
    ReturnsBelow W (c.program out) input B :=
  returnsBelow_of_exec h.toExec out hout

/-- Transfer the legacy time bound when address admission entails its width hypothesis. -/
theorem runsWithinAddressBound_of_runsWithin {α : Type} {r k n B T : ℕ}
    {p : Program Basis.standard r} {enc f : ℕ → α → List ℕ}
    (htime : RunsWithin p k n enc f T)
    (hwidth : ∀ W, n + B ≤ 2 ^ W → logWidth k n ≤ W)
    (haddr : ∀ W, n + B ≤ 2 ^ W → ∀ a,
      AddressesBelow W p (enc W a) B ∧ ReturnsBelow W p (enc W a) B) :
    RunsWithinAddressBound p n B enc f T := by
  intro W hW
  obtain ⟨hfit, hrun⟩ := htime W (hwidth W hW)
  exact ⟨hfit, hrun, haddr W hW⟩

/-- Any value below the admission threshold fits in one word. -/
theorem fits_of_address_admission {n B W v : ℕ}
    (hW : n + B ≤ 2 ^ W) (hv : v < n + B) : Fits W v :=
  hv.trans_le hW

/-- A threshold at least the power of two for a logarithmic width admits that width. -/
theorem logWidth_le_of_address_admission {k n B W : ℕ}
    (hthreshold : 2 ^ logWidth k n ≤ n + B)
    (hW : n + B ≤ 2 ^ W) : logWidth k n ≤ W :=
  by
    by_contra! hlt
    exact (not_lt_of_ge (hthreshold.trans hW)) (Nat.pow_lt_pow_right Nat.one_lt_two hlt)

/-- Compile fitting structured executions with explicit access and output bounds. -/
theorem runsWithinAddressBound_of_execBounded {α : Type} {r n B T : ℕ}
    {c : Code Basis.standard r} {enc f : ℕ → α → List ℕ} (out : Fin r)
    (hfit : ∀ W, n + B ≤ 2 ^ W → ∀ a, InputFits W (enc W a))
    (hexec : ∀ W, n + B ≤ 2 ^ W → ∀ a, ∃ y m,
      ExecBoundedExact W B c (.init (enc W a)) y m ∧ m + 1 ≤ T ∧
      outputList y.mem (y.regs out) = f W a ∧ y.regs out + (f W a).length < B) :
    RunsWithinAddressBound (c.program out) n B enc f T := by
  intro W hW
  refine ⟨hfit W hW, ?_, ?_⟩
  · intro a w hw _
    subst w
    obtain ⟨y, m, he, ht, hlist, hbound⟩ := hexec W hW a
    have hf : Fits W (y.regs out + (outputList y.mem (y.regs out)).length) := by
      rw [hlist]
      exact fits_of_address_admission hW (hbound.trans_le (Nat.le_add_left B n))
    exact ⟨m + 1, hlist ▸ he.toExec.executesList out hf, ht⟩
  · intro a
    obtain ⟨y, m, he, _, hlist, hbound⟩ := hexec W hW a
    exact ⟨TwoServers.addressesBelow_of_execBoundedExact he out,
      returnsBelow_of_execBoundedExact he out (hlist.symm ▸ hbound)⟩

/-- Increasing the address and time allowances preserves the certificate. -/
theorem runsWithinAddressBound_mono {α : Type} {r n B B' T T' : ℕ}
    {p : Program Basis.standard r} {enc f : ℕ → α → List ℕ}
    (h : RunsWithinAddressBound p n B enc f T) (hB : B ≤ B') (hT : T ≤ T') :
    RunsWithinAddressBound p n B' enc f T' := by
  intro W hW
  obtain ⟨hfit, hrun, haddr⟩ := h W ((Nat.add_le_add_left hB n).trans hW)
  refine ⟨hfit, hrun.mono (fun _ _ => hT) (fun _ _ h => h), ?_⟩
  intro a
  obtain ⟨ha, hr⟩ := haddr a
  refine ⟨?_, fun t m v hreach halt => (hr t m v hreach halt).trans_le hB⟩
  intro t m ht
  obtain ⟨hl, hs⟩ := ha t m ht
  exact ⟨fun d a h => (hl d a h).trans_le hB, fun a v h => (hs a v h).trans_le hB⟩

end DesignPIR.Lib.RAddr
