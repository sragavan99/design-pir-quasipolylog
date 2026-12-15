import DesignPIR.Lib.RTwoTime.FiniteRoles
import DesignPIR.Lib.RTreeTime.FiniteEncoding

/-! Extend a bounded tail program by finite table branches on the remaining database sizes. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM DesignPIR.WordRAM
open DesignPIR.Lib.RTreeTime

private theorem le_list_sum_of_mem {v : ℕ} {xs : List ℕ} (h : v ∈ xs) : v ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | hx
    · simp
    · exact (ih hx).trans (Nat.le_add_left _ _)

/-- A single positive width can be chosen for any bounded list of sizes indexed by the
database length. -/
theorem exists_finite_width (N : ℕ) (size : ℕ → ℕ) :
    ∃ W₀, 0 < W₀ ∧ ∀ n < N, size n ≤ W₀ := by
  let sizes := (List.range N).map size
  refine ⟨sizes.sum + 1, Nat.succ_pos _, fun n hn => ?_⟩
  exact (le_list_sum_of_mem (List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩) :
    size n ≤ sizes.sum).trans (Nat.le_succ _)

private def rowValues (row : List ℕ × List ℕ) : List ℕ :=
  row.1.length :: row.2.length :: (row.1 ++ row.2)

set_option maxHeartbeats 800000 in
/-- A finite table handles the bounded set of database sizes below the tail threshold. A
fixed address floor guarantees that all the finite encodings have stabilized, while the
tail retains the original input memory and the same address bound. -/
theorem extendFiniteRole {α : ℕ → Type} [∀ n, Fintype (α n)] {r N W₀ : ℕ}
    (addr word out : Fin r) (hne : addr ≠ word) (tail : Code Basis.standard r)
    (enc result : ∀ n, ℕ → α n → List ℕ)
    (hnHead : ∀ n W a, (enc n W a).head? = some n)
    (hStable : ∀ n < N, ∀ W ≥ W₀, ∀ a,
      enc n W a = enc n W₀ a ∧ result n W a = result n W₀ a)
    (hDet : ∀ n < N, ∀ a b, enc n W₀ a = enc n W₀ b → result n W₀ a = result n W₀ b) :
    ∃ (minAddr extra : ℕ) (code : Code Basis.standard r),
      ∀ n W L T : ℕ, minAddr ≤ L → n + L ≤ 2 ^ W → ∀ a : α n,
        (N ≤ n → InputFits W (enc n W a) ∧ ∀ x : Data r,
          x.mem = (Data.init (enc n W a) : Data r).mem →
          ∃ y steps, ExecBoundedExact W L tail x y steps ∧ steps + 1 ≤ T ∧
            outputList y.mem (y.regs out) = result n W a ∧ y.regs out + (result n W a).length < L) →
        InputFits W (enc n W a) ∧ ∃ y steps,
          ExecBoundedExact W L code (.init (enc n W a)) y steps ∧ steps + 1 ≤ extra + T ∧
            outputList y.mem (y.regs out) = result n W a ∧ y.regs out + (result n W a).length < L := by
  classical
  let A := (i : Fin N) × α i.val
  let E (a : A) := enc a.1.val W₀ a.2
  let R (a : A) := result a.1.val W₀ a.2
  let rows := rowsOfFinite E R
  let values := rows.flatMap rowValues
  let minAddr := 2 ^ W₀ + values.sum + 1
  have hkeys : ∀ a b : A, E a = E b → R a = R b := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have hi := congrArg List.head? h
    change (enc i.val W₀ a).head? = (enc j.val W₀ b).head? at hi
    rw [hnHead, hnHead] at hi
    have heq : i = j := Fin.ext (Option.some.inj hi)
    subst j
    exact hDet i.val i.isLt a b h
  refine ⟨minAddr, finiteRowsSteps rows + 1, finiteRowsCode addr word out tail rows, ?_⟩
  intro n W L T hL hW a ht
  have hLfit : L ≤ 2 ^ W := (Nat.le_add_left _ _).trans hW
  have hW₀ : W₀ ≤ W := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (show 2 ^ W₀ ≤ minAddr by dsimp only [minAddr]; omega).trans (hL.trans hLfit)
  have hValue (row : List ℕ × List ℕ) (hr : row ∈ rows) (v : ℕ) (hv : v ∈ rowValues row) :
      v < L := by
    have hmem : v ∈ values := List.mem_flatMap.mpr ⟨row, hr, hv⟩
    have hvle := le_list_sum_of_mem hmem
    exact hvle.trans_lt ((Nat.lt_succ_of_le (Nat.le_add_left values.sum (2 ^ W₀))).trans_le hL)
  have hrows : ∀ row ∈ rows, row.1.length < L ∧ row.2.length < L ∧
      (∀ v ∈ row.1, Fits W v) ∧ (∀ v ∈ row.2, Fits W v) := by
    intro row hr
    refine ⟨hValue row hr _ (by simp [rowValues]), hValue row hr _ (by simp [rowValues]), ?_, ?_⟩
    · intro v hv
      exact (hValue row hr v (by simp [rowValues, hv])).trans_le hLfit
    · intro v hv
      exact (hValue row hr v (by simp [rowValues, hv])).trans_le hLfit
  let input := enc n W a
  let desired := result n W a
  let x : Data r := .init input
  have hFindSmall (hn : n < N) :
      (rows.find? (fun row => row.1 == input)).map Prod.snd = some desired := by
    obtain ⟨he, hr⟩ := hStable n hn W hW₀ a
    let sample : A := ⟨⟨n, hn⟩, a⟩
    change (rows.find? (fun row => row.1 == enc n W a)).map Prod.snd = some (result n W a)
    rw [he, hr]
    exact find_rowsOfFinite hkeys sample
  have hFindLarge (hn : N ≤ n) : rows.find? (fun row => row.1 == input) = none := by
    apply List.find?_eq_none.mpr
    intro row hm
    obtain ⟨sample, rfl⟩ := mem_rowsOfFinite.mp hm
    have hne : E sample ≠ input := by
      intro he
      have hh := congrArg List.head? he
      change (enc sample.1.val W₀ sample.2).head? = (enc n W a).head? at hh
      rw [hnHead, hnHead] at hh
      exact (Nat.not_lt_of_ge hn) ((Option.some.inj hh) ▸ sample.1.isLt)
    simp [hne]
  have hf : InputFits W input := by
    by_cases hn : n < N
    · obtain ⟨he, _⟩ := hStable n hn W hW₀ a
      let sample : A := ⟨⟨n, hn⟩, a⟩
      have hs : (E sample, R sample) ∈ rows := mem_rowsOfFinite.mpr ⟨sample, rfl⟩
      obtain ⟨hl, _, hv, _⟩ := hrows _ hs
      change Fits W (enc n W a).length ∧ _
      simpa only [input, he, E, sample, Fits] using And.intro (hl.trans_le hLfit) hv
    · exact (ht (Nat.le_of_not_gt hn)).1
  let Q (y : Data r) := outputList y.mem (y.regs out) = desired ∧
    y.regs out + desired.length < L
  have hFallback (hnone : rows.find? (fun row => row.1 == input) = none) (z : Data r)
      (hz : LookupFrame addr word x z) :
      ∃ y, ExecBounded W L tail z y T ∧ Q y := by
    have hn : N ≤ n := by
      by_contra! hsmall
      have hresult := hFindSmall hsmall
      rw [hnone] at hresult
      cases hresult
    obtain ⟨y, steps, he, htime, hout, hret⟩ := (ht hn).2 z hz.1
    exact ⟨y, he.within.mono (by omega), hout, hret⟩
  obtain ⟨y, ⟨steps, hsteps, he⟩, hout⟩ := finiteRowsCode_exec (T := T) (x := x) (out := out)
    (Q := Q) hne hLfit rows (outputList_init input) hFallback hrows
  refine ⟨hf, y, steps, he, by omega, ?_⟩
  change Q y
  by_cases hn : n < N
  · rw [hFindSmall hn] at hout
    obtain ⟨hPtr, hOut, hEnd⟩ := hout
    exact ⟨by rwa [hPtr], by simpa only [hPtr, Nat.zero_add] using hEnd⟩
  · rw [hFindLarge (Nat.le_of_not_gt hn)] at hout
    exact hout

set_option maxHeartbeats 800000 in
/-- The finite branch absorbs into the fixed time and address coefficients for any work
and space budgets that are at least one on the input range. -/
theorem extendFiniteRole_within {α : ℕ → Type} [∀ n, Fintype (α n)] {r N W₀ Kspace : ℕ}
    {Ktime : ℝ} (addr word out : Fin r) (hne : addr ≠ word) (tail : Code Basis.standard r)
    (enc result : ∀ n, ℕ → α n → List ℕ) (space : ℕ → ℕ) (work : ℕ → ℝ)
    (hspace : ∀ n ≥ 2, 1 ≤ space n) (hwork : ∀ n ≥ 2, 1 ≤ work n)
    (hnHead : ∀ n W a, (enc n W a).head? = some n)
    (hStable : ∀ n < N, ∀ W ≥ W₀, ∀ a,
      enc n W a = enc n W₀ a ∧ result n W a = result n W₀ a)
    (hDet : ∀ n < N, ∀ a b, enc n W₀ a = enc n W₀ b → result n W₀ a = result n W₀ b)
    (hTail : ∀ n ≥ N, ∀ W L : ℕ, Kspace * space n ≤ L → n + L ≤ 2 ^ W → ∀ a : α n,
      InputFits W (enc n W a) ∧ ∀ x : Data r,
        x.mem = (Data.init (enc n W a) : Data r).mem →
        ∃ y steps, ExecBoundedExact W L tail x y steps ∧ steps + 1 ≤ ⌊Ktime * work n⌋₊ ∧
          outputList y.mem (y.regs out) = result n W a ∧ y.regs out + (result n W a).length < L) :
    ∃ (Ka Kt : ℝ) (p : Program Basis.standard r), ∀ n ≥ 2,
      RunsWithinAddressBound p n ⌊Ka * (space n : ℝ)⌋₊ (enc n) (result n) ⌊Kt * work n⌋₊ := by
  obtain ⟨minAddr, extra, code, he⟩ :=
    extendFiniteRole addr word out hne tail enc result hnHead hStable hDet
  let A := max Kspace minAddr
  let K := max Ktime 0
  refine ⟨(A : ℝ), K + extra, code.program out, ?_⟩
  intro n hn
  rw [← Nat.cast_mul, Nat.floor_natCast]
  let L := A * space n
  let T := ⌊Ktime * work n⌋₊
  have hM : minAddr ≤ L := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul (le_max_right Kspace minAddr) (hspace n hn)
  have hL : Kspace * space n ≤ L := Nat.mul_le_mul_right _ (le_max_left _ _)
  have htime : extra + T ≤ ⌊(K + (extra : ℝ)) * work n⌋₊ := by
    have hK : 0 ≤ K := le_max_right _ _
    have hW : 0 ≤ work n := (show (0 : ℝ) ≤ 1 by norm_num).trans (hwork n hn)
    have hT : (T : ℝ) ≤ K * work n := by
      have hf : T ≤ ⌊K * work n⌋₊ :=
        Nat.floor_le_floor (mul_le_mul_of_nonneg_right (le_max_left _ _) hW)
      exact (Nat.cast_le.mpr hf).trans (Nat.floor_le (mul_nonneg hK hW))
    have hE : (extra : ℝ) ≤ (extra : ℝ) * work n :=
      le_mul_of_one_le_right (by positivity) (hwork n hn)
    apply (Nat.le_floor_iff (by positivity)).mpr
    rw [Nat.cast_add, add_mul, add_comm (K * work n)]
    exact add_le_add hE hT
  have hexec (W : ℕ) (hW : n + L ≤ 2 ^ W) (a : α n) :=
    he n W L T hM hW a (fun hN => hTail n hN W L hL hW a)
  apply RAddr.runsWithinAddressBound_of_execBounded out
  · intro W hW a
    exact (hexec W hW a).1
  · intro W hW a
    obtain ⟨y, steps, he, ht, hout, hEnd⟩ := (hexec W hW a).2
    exact ⟨y, steps, he, ht.trans htime, hout, hEnd⟩

end DesignPIR.Lib.RTwoTime
