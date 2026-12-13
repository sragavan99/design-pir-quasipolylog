import DesignPIR.Lib.TwoClient.Stage

/-! Count the bits in the capped binary table dictionaries. -/

namespace DesignPIR.Lib.TwoClient

open Cslib.WordRAM Finset

/-- The bits in the tables for all position sets up to the given cap. -/
def tableLength (width cap : ℕ) : ℕ :=
  ∑ i ∈ range (cap + 1), width.choose i * 2 ^ i

/-- Capped dictionary words of a given size contribute one binomial term. -/
theorem table_length_eq_cost (width cap : ℕ) :
    tableLength width cap = cost 2 (cappedDictionary (X := Fin width) cap) := by
  let S := cappedDictionary (X := Fin width) cap
  unfold tableLength
  change _ = cost 2 S
  rw [show cost 2 S = ∑ l ∈ range (cap + 1), ∑ s ∈ S with s.card = l, 2 ^ l from
    (sum_fiberwise_of_maps_to' (g := Finset.card)
      (fun s hs => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hs).2)) (fun l => 2 ^ l)).symm]
  apply sum_congr rfl
  intro i hi
  have hfilter : (S.filter fun s => s.card = i) = (univ : Finset (Fin width)).powersetCard i := by
    ext s
    have hle := Nat.le_of_lt_succ (mem_range.mp hi)
    simp only [S, cappedDictionary, mem_filter, mem_univ, true_and,
      mem_powersetCard, subset_univ]
    exact ⟨And.right, fun h => ⟨h ▸ hle, h⟩⟩
  rw [hfilter, sum_const, Nat.nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]

/-- A binary table for every capped subset has exactly the counted number of coordinates. -/
theorem card_table_coordinate (width cap : ℕ) :
    Fintype.card (TableCoordinate F2 (cappedDictionary (X := Fin width) cap)) =
      tableLength width cap := by
  rw [table_length_eq_cost, Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_coe, ZMod.card]
  exact Finset.sum_attach _ (fun a : Finset (Fin width) => 2 ^ a.card)

private theorem table_length_zero (width : ℕ) : tableLength width 0 = 1 := by
  simp [tableLength]

private theorem table_length_succ (width i : ℕ) :
    tableLength width (i + 1) = tableLength width i + width.choose (i + 1) * 2 ^ (i + 1) := by
  exact Finset.sum_range_succ _ _

/-- Dictionary lengths are monotone in the cardinality cap. -/
theorem table_length_mono (width : ℕ) : Monotone (tableLength width) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg
    (range_subset_range.mpr (Nat.succ_le_succ h)) (fun _ _ _ => Nat.zero_le _)

private theorem weighted_term_le (width cap i : ℕ) (hi : i ≤ cap) :
    width.choose i * 2 ^ i ≤ tableLength width cap :=
  Finset.single_le_sum (f := fun i => width.choose i * 2 ^ i)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hi))

private theorem weighted_term_succ (width i : ℕ) :
    (2 * ((width - i) * (width.choose i * 2 ^ i))) / (i + 1) =
      width.choose (i + 1) * 2 ^ (i + 1) := by
  apply Nat.div_eq_of_eq_mul_right (by omega : 0 < i + 1)
  calc
    2 * ((width - i) * (width.choose i * 2 ^ i)) =
        (width.choose i * (width - i)) * (2 ^ i * 2) := by ac_rfl
    _ = _ := by rw [← Nat.choose_succ_right_eq, pow_succ]; ac_rfl

private def tableLengthBody : Code Basis.standard 8 :=
  .seq (.op (.bin .sub 5 0 3))
  (.seq (.op (.bin .mul 5 5 4))
  (.seq (.op (.bin .mul 5 7 5))
  (.seq (.op (.bin .add 3 3 6))
  (.seq (.op (.bin .div 4 5 3))
  (.seq (.op (.bin .add 2 2 4))
    (.op (.const 5 0)))))))

private def tableLengthLoop : Code Basis.standard 8 :=
  .loop (.lt 3 1) tableLengthBody

/-- Read width in register 0 and cap in register 1. Return the number of table bits in
register 2. Registers 3 through 7 are scratch. -/
def tableLengthCode : Code Basis.standard 8 :=
  .seq (.op (.const 2 1))
  (.seq (.op (.const 3 0))
  (.seq (.op (.const 4 1))
  (.seq (.op (.const 5 0))
  (.seq (.op (.const 6 1))
  (.seq (.op (.const 7 2))
    tableLengthLoop)))))

private theorem bin_exec_eq {W r : ℕ} {x : Data r} {d i j : Fin r} {f : BinOp} {v : ℕ}
    (heq : f.eval (x.regs i) (x.regs j) = v) (hv : Fits W v) :
    Exec W (.op (.bin f d i j)) x (x.set d v) 1 := by
  subst v
  exact Exec.bin hv

/-- The length loop multiplies by twice the number of unused positions and divides by the
new cardinality. All temporary products fit under the stated bound. -/
theorem table_length_code_exec {W width cap : ℕ} (x : Data 8)
    (hw : x.regs 0 = width) (hc : x.regs 1 = cap) (hcap : Fits W cap)
    (hfit : Fits W (2 * (width + 1) * tableLength width cap)) :
    ∃ y, ExecWithin W tableLengthCode x y (9 * cap + 8) ∧ y.mem = x.mem ∧
      y.regs 0 = width ∧ y.regs 1 = cap ∧ y.regs 2 = tableLength width cap := by
  let bound := 2 * (width + 1) * tableLength width cap
  have hlen_pos : 1 ≤ tableLength width cap := by
    rw [← table_length_zero width]
    exact table_length_mono width (Nat.zero_le _)
  have hbound : 2 * (width + 1) ≤ bound := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 * (width + 1)) hlen_pos
  have hlen_bound : tableLength width cap ≤ bound := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (tableLength width cap)
      (show 1 ≤ 2 * (width + 1) by omega)
  have hf (v : ℕ) (hv : v ≤ bound) : Fits W v := hv.trans_lt hfit
  have hfTwo : Fits W 2 := hf _ ((show 2 ≤ 2 * (width + 1) by omega).trans hbound)
  have hfOne : Fits W 1 := (show 1 ≤ 2 by decide).trans_lt hfTwo
  have hfZero : Fits W 0 := (show 0 ≤ 2 by decide).trans_lt hfTwo
  let states (i : ℕ) :=
    (((((x.set 2 (tableLength width i)).set 3 i).set 4 (width.choose i * 2 ^ i)).set 5 0).set 6 1).set 7 2
  have hs0 (i : ℕ) : (states i).regs 0 = width := by simp [states, Data.set, hw]
  have hs1 (i : ℕ) : (states i).regs 1 = cap := by simp [states, Data.set, hc]
  have hs2 (i : ℕ) : (states i).regs 2 = tableLength width i := by simp [states, Data.set]
  have hs3 (i : ℕ) : (states i).regs 3 = i := by simp [states, Data.set]
  have hs4 (i : ℕ) : (states i).regs 4 = width.choose i * 2 ^ i := by simp [states, Data.set]
  have hs6 (i : ℕ) : (states i).regs 6 = 1 := by simp [states, Data.set]
  have hs7 (i : ℕ) : (states i).regs 7 = 2 := by simp [states, Data.set]
  have heLoop : Exec W tableLengthLoop (states 0) (states cap) (cap * 9 + 2) := by
    apply Exec.loop states cap 7
    · intro i hi
      change (states i).regs 3 < (states i).regs 1
      rwa [hs3, hs1]
    · change ¬(states cap).regs 3 < (states cap).regs 1
      simp only [hs3, hs1, lt_irrefl, not_false_eq_true]
    · intro i hi
      let t := width.choose i * 2 ^ i
      let t' := width.choose (i + 1) * 2 ^ (i + 1)
      let x1 := (states i).set 5 (width - i)
      let x2 := x1.set 5 ((width - i) * t)
      let x3 := x2.set 5 (2 * ((width - i) * t))
      let x4 := x3.set 3 (i + 1)
      let x5 := x4.set 4 t'
      let x6 := x5.set 2 (tableLength width (i + 1))
      let x7 := x6.set 5 0
      have hprod : 2 * ((width - i) * t) ≤ bound := by
        dsimp [bound]
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega))
          (weighted_term_le width cap i hi.le)
      have h1 : Exec W (.op (.bin .sub 5 0 3)) (states i) x1 1 := by
        apply bin_exec_eq _ (hf _ ((show width - i ≤ 2 * (width + 1) by omega).trans hbound))
        simp only [BinOp.eval, hs0, hs3]
      have h2 : Exec W (.op (.bin .mul 5 5 4)) x1 x2 1 := by
        have hb : (width - i) * t ≤ 2 * ((width - i) * t) := by omega
        apply bin_exec_eq _ (hf _ (hb.trans hprod))
        simp [x1, Data.set, hs4, t]
      have h3 : Exec W (.op (.bin .mul 5 7 5)) x2 x3 1 := by
        apply bin_exec_eq _ (hf _ hprod)
        simp [x2, x1, Data.set, hs7]
      have h4 : Exec W (.op (.bin .add 3 3 6)) x3 x4 1 := by
        apply bin_exec_eq _ (Nat.lt_of_le_of_lt hi hcap)
        simp [x3, x2, x1, Data.set, hs3, hs6]
      have h5 : Exec W (.op (.bin .div 4 5 3)) x4 x5 1 := by
        apply bin_exec_eq _ (hf _ ((weighted_term_le width cap (i + 1) hi).trans hlen_bound))
        simp [x4, x3, Data.set, t, weighted_term_succ]
      have h6 : Exec W (.op (.bin .add 2 2 4)) x5 x6 1 := by
        apply bin_exec_eq _ (hf _ ((table_length_mono width hi).trans hlen_bound))
        simp [x5, x4, x3, x2, x1, Data.set, hs2, t', table_length_succ]
      have h7 : Exec (B := Basis.standard) W (.op (.const 5 0)) x6 x7 1 := Exec.const hfZero
      have hnext : x7 = states (i + 1) := by
        simp only [x7, x6, x5, x4, x3, x2, x1, states, Data.set, Function.update_idem, t']
        congr 1
        ext k
        simp only [Function.update_apply]
        fin_cases k <;> norm_num
      exact hnext ▸ Exec.seq h1
        (Exec.seq h2 (Exec.seq h3 (Exec.seq h4 (Exec.seq h5 (Exec.seq h6 h7)))))
  let x1 := x.set 2 1
  let x2 := x1.set 3 0
  let x3 := x2.set 4 1
  let x4 := x3.set 5 0
  let x5 := x4.set 6 1
  have h0 : x5.set 7 2 = states 0 := by simp [x5, x4, x3, x2, x1, states, table_length_zero]
  have h1 : Exec (B := Basis.standard) W (.op (.const 2 1)) x x1 1 := Exec.const hfOne
  have h2 : Exec (B := Basis.standard) W (.op (.const 3 0)) x1 x2 1 := Exec.const hfZero
  have h3 : Exec (B := Basis.standard) W (.op (.const 4 1)) x2 x3 1 := Exec.const hfOne
  have h4 : Exec (B := Basis.standard) W (.op (.const 5 0)) x3 x4 1 := Exec.const hfZero
  have h5 : Exec (B := Basis.standard) W (.op (.const 6 1)) x4 x5 1 := Exec.const hfOne
  have h6 : Exec (B := Basis.standard) W (.op (.const 7 2)) x5 (states 0) 1 :=
    h0 ▸ Exec.const hfTwo
  refine ⟨states cap, ?_, rfl, hs0 cap, hs1 cap, hs2 cap⟩
  exact (Exec.seq h1 (Exec.seq h2 (Exec.seq h3 (Exec.seq h4
    (Exec.seq h5 (Exec.seq h6 heLoop)))))).within.mono (by omega)

end DesignPIR.Lib.TwoClient
