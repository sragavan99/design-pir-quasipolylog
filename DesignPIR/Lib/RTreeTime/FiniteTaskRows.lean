import DesignPIR.Lib.RTreeTime.FiniteEncoding
import DesignPIR.Lib.RTreeTime.FiniteProgram

/-! Build exact packed lookup rows for an indexed finite case split. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RTwoTime RamKit

/-- One finite data role at a fixed database length, with its packed representations. -/
structure FiniteRoleAt (n : ℕ) where
  Input : Type
  inputFinite : Fintype Input
  enc : ℕ → Input → List ℕ
  out : ℕ → Input → List ℕ
  width : ℕ
  head : ∀ W a, (enc W a).head? = some n
  injective : ∀ W, 0 < W → Function.Injective (enc W)
  encodeStable : ∀ W V, 0 < W → 0 < V → width ≤ W → width ≤ V → ∀ a, enc W a = enc V a
  outputStable : ∀ W V, 0 < W → 0 < V → width ≤ W → width ≤ V → ∀ a, out W a = out V a

/-- The finite collection of sizes that use the lookup branch. -/
abbrev FiniteRoleSize (N : ℕ) (selected : ℕ → Prop) := {i : Fin N // 2 ≤ i.val ∧ selected i.val}

variable {N : ℕ} {selected : ℕ → Prop}

private noncomputable instance : Fintype (FiniteRoleSize N selected) :=
  Fintype.ofFinite _

private noncomputable def finiteRoleWidth (role : ∀ {n}, 2 ≤ n → FiniteRoleAt n) : ℕ := by
  classical
  exact max 1 (Finset.univ.sup fun i : FiniteRoleSize N selected => (role i.property.1).width)

private theorem finite_role_width_le (role : ∀ {n}, 2 ≤ n → FiniteRoleAt n)
    (i : FiniteRoleSize N selected) :
    (role i.property.1).width ≤ finiteRoleWidth (N := N) (selected := selected) role := by
  unfold finiteRoleWidth
  exact (Finset.le_sup (f := fun i : FiniteRoleSize N selected => (role i.property.1).width)
    (Finset.mem_univ i)).trans (le_max_right ..)

private abbrev FiniteRoleInput (N : ℕ) (selected : ℕ → Prop)
    (role : ∀ {n}, 2 ≤ n → FiniteRoleAt n) :=
  Σ i : FiniteRoleSize N selected, (role i.property.1).Input

private noncomputable instance (role : ∀ {n}, 2 ≤ n → FiniteRoleAt n) :
    Fintype (FiniteRoleInput N selected role) := by
  classical
  unfold FiniteRoleInput
  letI (i : FiniteRoleSize N selected) := (role i.property.1).inputFinite
  infer_instance

private def finiteRoleEncode (role : ∀ {n}, 2 ≤ n → FiniteRoleAt n)
    (V : ℕ) (a : FiniteRoleInput N selected role) : List ℕ :=
  (role a.1.property.1).enc V a.2

private def finiteRoleOutput (role : ∀ {n}, 2 ≤ n → FiniteRoleAt n)
    (V : ℕ) (a : FiniteRoleInput N selected role) : List ℕ :=
  (role a.1.property.1).out V a.2

private theorem finite_role_encode_injective (role : ∀ {n}, 2 ≤ n → FiniteRoleAt n)
    {V : ℕ} (hV : 0 < V) :
    Function.Injective (finiteRoleEncode (N := N) (selected := selected) role V) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have he : i = j := by
    have hhead := congrArg List.head? h
    rw [finiteRoleEncode, finiteRoleEncode, (role i.property.1).head, (role j.property.1).head] at hhead
    exact Subtype.ext (Fin.ext (Option.some.inj hhead))
  subst j
  have hab : a = b := (role i.property.1).injective V hV h
  subst b
  rfl

private noncomputable def finiteRoleRows (N : ℕ) (selected : ℕ → Prop)
    (role : ∀ {n}, 2 ≤ n → FiniteRoleAt n) : List (List ℕ × List ℕ) :=
  let V := finiteRoleWidth (N := N) (selected := selected) role
  rowsOfFinite (finiteRoleEncode (N := N) (selected := selected) role V)
    (finiteRoleOutput role V)

/-- A single endpoint bounds all lookup row lengths and row words in the selected code. -/
private def rowLimit (rows : List (List ℕ × List ℕ)) : ℕ :=
  (rows.map fun (key, value) => key.length + value.length + key.sum + value.sum + 1).sum

private theorem row_limit_bounds {rows : List (List ℕ × List ℕ)} {row : List ℕ × List ℕ}
    (h : row ∈ rows) :
    row.1.length < rowLimit rows ∧ row.2.length < rowLimit rows ∧
      (∀ v ∈ row.1, v < rowLimit rows) ∧ (∀ v ∈ row.2, v < rowLimit rows) := by
  have hTerm : row.1.length + row.2.length + row.1.sum + row.2.sum + 1 ≤ rowLimit rows :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨row, h, rfl⟩)
  exact ⟨by omega, by omega, fun _ hv => by have h := List.le_sum_of_mem hv; omega,
    fun v hv => by have h := List.le_sum_of_mem hv; omega⟩

/-- Finite-size rows have a fixed address threshold and return the exact width-dependent
output on every queried input admitted above that threshold. -/
theorem finite_role_rows_for (N : ℕ) (selected : ℕ → Prop)
    (role : ∀ {n}, 2 ≤ n → FiniteRoleAt n) :
    ∃ (rows : List (List ℕ × List ℕ)) (A : ℕ),
      1 < A ∧ finiteSizeMask N selected < A ∧
      ∀ {n W B : ℕ} (hn : 2 ≤ n), n < N → selected n →
        A ≤ B → n + B ≤ 2 ^ W → ∀ a : (role hn).Input,
        InputFits W ((role hn).enc W a) ∧
        ((rows.find? (fun row => row.1 == (role hn).enc W a)).map Prod.snd = some ((role hn).out W a)) ∧
        ∀ row ∈ rows, row.1.length < B ∧ row.2.length < B ∧
          (∀ v ∈ row.1, Fits W v) ∧ (∀ v ∈ row.2, Fits W v) := by
  let rows := finiteRoleRows N selected role
  let V := finiteRoleWidth (N := N) (selected := selected) role
  let A := 2 ^ N + 2 ^ V + rowLimit rows + 2
  have hNBound : 2 ^ N ≤ A :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hVBound : 2 ^ V ≤ A :=
    (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hRowBound : rowLimit rows ≤ A :=
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  refine ⟨rows, A, (by decide : 1 < 2).trans_le (Nat.le_add_left _ _),
    (finite_size_mask_lt N selected).trans_le hNBound, ?_⟩
  intro n W B hn hN hs hA hW a
  have hV : 1 ≤ V := le_max_left ..
  have hWord : V ≤ W := by
    by_contra! hContra
    have hp := Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) hContra
    exact (not_lt_of_ge (hVBound.trans (hA.trans ((Nat.le_add_left B n).trans hW)))) hp
  have hWpos : 0 < W := hV.trans hWord
  let i : FiniteRoleSize N selected := ⟨⟨n, hN⟩, hn, hs⟩
  let key : FiniteRoleInput N selected role := ⟨i, a⟩
  have hWidth : (role hn).width ≤ V := finite_role_width_le role i
  have hEnc : (role hn).enc W a = finiteRoleEncode role V key :=
    (role hn).encodeStable W V hWpos hV (hWidth.trans hWord) hWidth a
  have hOut : (role hn).out W a = finiteRoleOutput role V key :=
    (role hn).outputStable W V hWpos hV (hWidth.trans hWord) hWidth a
  have hRows row (hrow : row ∈ rows) : row.1.length < B ∧ row.2.length < B ∧
      (∀ v ∈ row.1, Fits W v) ∧ (∀ v ∈ row.2, Fits W v) := by
    obtain ⟨hLk, hLv, hk, hv⟩ := row_limit_bounds hrow
    have hLim : rowLimit rows ≤ B := hRowBound.trans hA
    have hBW : B ≤ 2 ^ W := (Nat.le_add_left B n).trans hW
    exact ⟨hLk.trans_le hLim, hLv.trans_le hLim,
      fun w hw => (hk w hw).trans_le (hLim.trans hBW),
      fun w hw => (hv w hw).trans_le (hLim.trans hBW)⟩
  have hMem : (finiteRoleEncode role V key, finiteRoleOutput role V key) ∈ rows :=
    mem_rowsOfFinite.mpr ⟨key, rfl⟩
  obtain ⟨hLen, _, hVals, _⟩ := hRows _ hMem
  rw [hEnc, hOut]
  refine ⟨⟨hLen.trans_le ((Nat.le_add_left B n).trans hW), hVals⟩, ?_, hRows⟩
  exact find_rowsOfFinite (enc := finiteRoleEncode role V) (out := finiteRoleOutput role V)
    (fun a b h => congrArg (finiteRoleOutput role V) (finite_role_encode_injective role hV h)) key

end DesignPIR.Lib.RTreeTime
