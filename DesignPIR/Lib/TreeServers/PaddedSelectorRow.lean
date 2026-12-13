import DesignPIR.Lib.TreeServers.SelectedFactorRows
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! Emit the colex coefficient row for a padded selector position. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM RamKit Tables TreeClient Summaries SummariesAlt

private def paddedSelectorInit : Code Basis.standard 8 :=
  .seq (.op (.const 3 1)) <| .seq (.op (.const 4 0)) <|
    .seq (.op (.bin .add 5 0 3)) (.op (.bin .add 6 0 1))

private def paddedSelectorStep : Code Basis.standard 8 :=
  .seq (.op (.store 5 4)) (.op (.bin .add 5 5 3))

/-- Slots 0–3 receive the row base, positive length, selected letter and
padding letter. Write one at the empty monomial exactly when the letters agree. -/
def paddedSelectorRowCode : Code Basis.standard 8 :=
  .seq (.branch (.eq 2 3) (.op (.const 7 1)) (.op (.const 7 0))) <|
  .seq paddedSelectorInit <|
  .seq (.op (.store 0 7)) (.loop (.lt 5 6) paddedSelectorStep)

private structure PaddedSelectorInvariant (base len first remaining : ℕ) (x y : Data 8) : Prop where
  one : y.regs 3 = 1
  zero : y.regs 4 = 0
  cursor : y.regs 5 = base + (len - remaining)
  endAddr : y.regs 6 = base + len
  remaining_lt : remaining < len
  firstValue : y.mem base = first
  zeros : ∀ i, 0 < i → i < len - remaining → y.mem (base + i) = 0
  frame : FrameWords x y base len

/-- Write the binary constant as a complete padded row. -/
theorem padded_selector_row_execBounded {W L base len letter diamond : ℕ} {x : Data 8}
    (hBase : x.regs 0 = base) (hLen : x.regs 1 = len)
    (hLetter : x.regs 2 = letter) (hDiamond : x.regs 3 = diamond)
    (hW : 0 < W) (hLenPos : 0 < len) (hFit : Fits W (base + len)) (hBound : base + len ≤ L) :
    ∃ y, ExecBounded W L paddedSelectorRowCode x y (4 * len + 6) ∧
      (∀ t : Fin len, y.mem (base + t.val) = if t.val = 0 ∧ letter = diamond then 1 else 0) ∧
      FrameWords x y base len := by
  let first := if letter = diamond then 1 else 0
  let a := x.set 7 first
  have ha : ExecBounded (B := Basis.standard) W L (.branch (.eq 2 3) (.op (.const 7 1)) (.op (.const 7 0))) x a 3 := by
    by_cases h : letter = diamond
    · have hc : (Cond.eq 2 3).Holds x := by rw [Cond.holds_eq, hLetter, hDiamond, h]
      rw [show a = x.set 7 1 from by simp [a, first, h]]
      exact ((ExecBounded.const (fits_one hW.ne')).branch_pos hc).mono (by decide)
    · have hc : ¬ (Cond.eq 2 3).Holds x := by rwa [Cond.holds_eq, hLetter, hDiamond]
      simpa only [a, first, ite_eq_right h] using
        (ExecBounded.const (B := Basis.standard) (w := W) (L := L) (x := x) (d := 7)
          (fits_zero W)).branch_neg hc
  have hOne : Fits W 1 := fits_one hW.ne'
  have hZero : Fits W 0 := fits_zero W
  have hNext : Fits W (base + 1) := hFit.of_le (by omega)
  obtain ⟨b, hb, hb0, hb3, hb4, hb5, hb6, hb7, hbMem⟩ : ∃ b,
      ExecWithin W paddedSelectorInit a b 4 ∧ b.regs 0 = base ∧ b.regs 3 = 1 ∧
        b.regs 4 = 0 ∧ b.regs 5 = base + 1 ∧ b.regs 6 = base + len ∧
        b.regs 7 = first ∧ b.mem = x.mem := by
    apply WP.exists_execWithin
    unfold paddedSelectorInit
    wram_exec [a, hBase, hLen, hOne, hZero, hNext, hFit]
    wram_simp [a, hBase, hLen]
  let c := b.write base first
  have hc : ExecBounded W L (.op (.store 0 7) : Code Basis.standard 8) b c 1 := by
    have hbLt : b.regs 0 < L := by rw [hb0]; omega
    simpa only [hb0, hb7, c] using
      (ExecBounded.store (B := Basis.standard) (w := W) (x := b) (L := L) (a := 0) (s := 7) hbLt)
  let I (n : ℕ) (_ : Unit) (y : Data 8) := PaddedSelectorInvariant base len first n x y
  have hcI : I (len - 1) () c := by
    refine ⟨hb3, hb4, ?_, hb6, by omega, ?_, ?_, ?_⟩
    · change b.regs 5 = _
      rw [hb5]
      omega
    · simp [c, Data.write_mem]
    · intro i hi he
      omega
    · intro addr haddr
      have hne : addr ≠ base := fun he => by
        subst addr
        exact haddr.elim (fun h => h.false) (fun h => by omega)
      simp [c, Data.write_mem, Function.update_of_ne hne, hbMem]
  obtain ⟨y, hy, hyI⟩ := ExecBounded.loop_invariant_state_additive
    (cond := .lt 5 6) (code := paddedSelectorStep) (C := 0) (D := 2) I id (fun _ => 0)
    (by intro s z hz; rw [Cond.holds_lt, hz.cursor, hz.endAddr, Nat.sub_zero]; exact Nat.lt_irrefl _)
    (by
      intro n s z hz
      have hread : z.regs 5 < L := by rw [hz.cursor]; have := hz.remaining_lt; omega
      have hcond : (Cond.lt 5 6).Holds z := by
        rw [Cond.holds_lt, hz.cursor, hz.endAddr]
        have := hz.remaining_lt
        omega
      let u := z.write (z.regs 5) (z.regs 4)
      let b := u.set 5 (base + (len - n))
      have hu : ExecBounded (B := Basis.standard) W L (.op (.store 5 4)) z u 1 :=
        ExecBounded.store hread
      have hb : ExecBounded (B := Basis.standard) W L (.op (.bin .add 5 5 3)) u b 1 := by
        have he : BinOp.add.eval (u.regs 5) (u.regs 3) = base + (len - n) := by
          change z.regs 5 + z.regs 3 = _
          rw [hz.cursor, hz.one]
          have := hz.remaining_lt
          omega
        simpa only [b, he] using (ExecBounded.bin (w := W)
          (L := L) (x := u) (f := .add) (d := 5) (i := 5) (j := 3)
          (he.symm ▸ hFit.of_le (Nat.add_le_add_left (Nat.sub_le ..) _)))
      have hremaining := hz.remaining_lt
      refine ⟨hcond, b, hu.seq hb, ?_⟩
      refine ⟨?_, ?_, Data.set_regs_self .., ?_, by omega, ?_, ?_, ?_⟩
      · exact (Data.set_regs_of_ne (by decide : (3 : Fin 8) ≠ 5) _).trans hz.one
      · exact (Data.set_regs_of_ne (by decide : (4 : Fin 8) ≠ 5) _).trans hz.zero
      · exact (Data.set_regs_of_ne (by decide : (6 : Fin 8) ≠ 5) _).trans hz.endAddr
      · change Function.update z.mem (z.regs 5) (z.regs 4) base = first
        rw [hz.cursor, Function.update_of_ne (by omega)]
        exact hz.firstValue
      · intro i hip hil
        change Function.update z.mem (z.regs 5) (z.regs 4) (base + i) = 0
        rw [hz.cursor]
        by_cases he : i = len - (n + 1)
        · rw [he, Function.update_self, hz.zero]
        · rw [Function.update_of_ne (by omega)]
          exact hz.zeros i hip (by omega)
      · intro addr haddr
        change Function.update z.mem (z.regs 5) (z.regs 4) addr = x.mem addr
        rw [hz.cursor, Function.update_of_ne (by rcases haddr with h | h <;> omega)]
        exact hz.frame addr haddr) (s := ()) hcI
  refine ⟨y, (ha.seq ((ExecBounded.of_execWithin_regOnly (by decide) hb).seq (hc.seq hy))).mono ?_,
    ?_, hyI.frame⟩
  · simp
    omega
  · intro t
    by_cases h : t.val = 0
    · simpa only [h, Nat.add_zero, true_and] using hyI.firstValue
    · simpa only [h, false_and, ite_false] using hyI.zeros t.val (Nat.pos_of_ne_zero h)
        (by simp)


private def paddedSelectorArgs {r : ℕ} (padding : Fin 8 → Fin r) (len diamond : Fin r) :
    Code Basis.standard r :=
  .seq (.op (.copy (padding 1) len)) (.op (.copy (padding 3) diamond))

/-- Use the genuine terminal selector row below the arity and the padded
constant row at every other position of the ambient dictionary. -/
def selectedNonrootFactorCode {r : ℕ} (slots : SelectedFactorRowSlots r)
    (arity len diamond : Fin r) (padding : Fin 8 → Fin r) (active : Code Basis.standard r) :
    Code Basis.standard r :=
  .branch (.lt slots.position arity) active <|
    .seq (paddedSelectorArgs padding len diamond) (paddedSelectorRowCode.rename padding)

/-- Join the exact genuine selector call and the constant padding call in the
uniform selected-factor callback used by the nonroot table product. -/
theorem selected_nonroot_factor_row_call {Alphabet : Type} {r W L width D N cap j count cost : ℕ}
    (regions : SelectorFactorRegions) (slots : SelectedFactorRowSlots r)
    (arity len diamond : Fin r) (padding : Fin 8 → Fin r)
    (hPadding : padding.Injective) (hPadRow : padding 0 = slots.row)
    (hPadLetter : padding 2 = slots.letter) (hDiamond : diamond ≠ padding 1)
    (active : Code Basis.standard r) (letterWord : Alphabet → ℕ) (padLetter : Alphabet)
    (coefficients : Fin width → Alphabet → Fin (maskLength N cap) → StageField j)
    (ready : Data r → Prop) (hW : 0 < W) (hLen : 0 < maskLength N cap)
    (inputRegs : ∀ (x : Data r) (p : Fin width) (a : Alphabet) (row : ℕ), ready x →
      let s := slots.setInputs x p.val (letterWord a) row
      s.regs slots.position = p.val ∧ s.regs slots.letter = letterWord a ∧ s.regs slots.row = row ∧
      s.regs arity = D ∧ s.regs len = maskLength N cap ∧ s.regs diamond = letterWord padLetter)
    (hActive : ∀ (x : Data r) (p : Fin width) (a : Alphabet) (row : ℕ), ready x → p.val < D →
      regions.rows ≤ row → row + maskLength N cap ≤ regions.rows + count * maskLength N cap →
      Fits W (row + maskLength N cap) → row + maskLength N cap ≤ L →
      ∃ y, ExecBounded W L active (slots.setInputs x p.val (letterWord a) row) y cost ∧ ready y ∧
      (∀ t : Fin (maskLength N cap), y.mem (row + t.val) = stageWord j (coefficients p a t)) ∧
      ∀ addr, OutsideWords row (maskLength N cap) addr →
        OutsideWords regions.scratch regions.scratchWords addr → y.mem addr = x.mem addr)
    (hPadded : ∀ (p : Fin width) (a : Alphabet) (t : Fin (maskLength N cap)), D ≤ p.val →
      stageWord j (coefficients p a t) = if t.val = 0 ∧ letterWord a = letterWord padLetter then 1 else 0)
    (hPadReady : ∀ x y (p : Fin width) (a : Alphabet) row, ready x →
      regions.rows ≤ row →
      FrameWords x y row (maskLength N cap) →
      (∀ k, (∀ i, padding i ≠ k) → y.regs k = (slots.setInputs x p.val (letterWord a) row).regs k) →
      ready y)
    (hDesc : ∀ x y, ready x → y.regs = x.regs →
      FrameWords x y regions.descriptors (2 * count) → ready y) :
    SelectedFactorRowCall W L (max cost (4 * maskLength N cap + 8) + 2) count regions
      (selectedNonrootFactorCode slots arity len diamond padding active) slots letterWord coefficients ready := by
  refine ⟨?_, hDesc⟩
  intro x p a row hx hRow hEnd hFit hBound
  let s := slots.setInputs x p.val (letterWord a) row
  obtain ⟨hPos, hLetter, hBase, hArity, hLength, hLetterPad⟩ := inputRegs x p a row hx
  change s.regs slots.position = p.val at hPos
  change s.regs slots.letter = letterWord a at hLetter
  change s.regs slots.row = row at hBase
  change s.regs arity = D at hArity
  change s.regs len = maskLength N cap at hLength
  change s.regs diamond = letterWord padLetter at hLetterPad
  have hcond : (Cond.lt slots.position arity).Holds s ↔ p.val < D := by
    rw [Cond.holds_lt, hPos, hArity]
  have hAt (y : Data r) (h : ∀ t : Fin (maskLength N cap),
      y.mem (row + t.val) = stageWord j (coefficients p a t)) :
      SelectorFactorsAt ([⟨row, cap, coefficients p a⟩] : List (SelectorFactor N j)) y.mem := by
    intro f hf
    obtain rfl := List.mem_singleton.mp hf
    exact h
  by_cases hActivePos : p.val < D
  · obtain ⟨y, hy, hyReady, hyRow, hyFrame⟩ := hActive x p a row hx hActivePos hRow hEnd hFit hBound
    exact ⟨y, (hy.branch_pos (hcond.mpr hActivePos)).mono (by omega), hyReady, hAt y hyRow, hyFrame⟩
  · let u := s.set (padding 1) (s.regs len)
    let v := u.set (padding 3) (u.regs diamond)
    have hv : ExecBounded W L (paddedSelectorArgs padding len diamond) s v 2 :=
      ExecBounded.copy.seq ExecBounded.copy
    have hne {i k : Fin 8} (h : i ≠ k) : padding i ≠ padding k := hPadding.ne h
    have hv0 : v.regs (padding 0) = row := by
      rw [show v.regs (padding 0) = s.regs (padding 0) from
        (Data.set_regs_of_ne (hne (by decide : (0 : Fin 8) ≠ 3)) _).trans
          (Data.set_regs_of_ne (hne (by decide : (0 : Fin 8) ≠ 1)) _), hPadRow, hBase]
    have hv1 : v.regs (padding 1) = maskLength N cap := by
      simp only [v, u, Data.set_regs_of_ne (hne (by decide : (1 : Fin 8) ≠ 3)), Data.set_regs_self, hLength]
    have hv2 : v.regs (padding 2) = letterWord a := by
      rw [show v.regs (padding 2) = s.regs (padding 2) from
        (Data.set_regs_of_ne (hne (by decide : (2 : Fin 8) ≠ 3)) _).trans
          (Data.set_regs_of_ne (hne (by decide : (2 : Fin 8) ≠ 1)) _), hPadLetter, hLetter]
    have hv3 : v.regs (padding 3) = letterWord padLetter := by
      simp only [v, u, Data.set_regs_self, Data.set_regs_of_ne hDiamond, hLetterPad]
    obtain ⟨y, hy, ⟨hyRow, hyFrame⟩, hyOutside⟩ :=
      TreeMain.execBounded_rename_post (x := v) hPadding
        (padded_selector_row_execBounded (x := v.comap padding) hv0 hv1 hv2 hv3 hW hLen hFit hBound)
    have hKeep (k : Fin r) (hk : ∀ i, padding i ≠ k) : y.regs k = s.regs k :=
      (hyOutside k hk).trans ((Data.set_regs_of_ne (hk 3).symm _).trans
        (Data.set_regs_of_ne (hk 1).symm _))
    refine ⟨y, ((hv.seq hy).branch_neg (hcond.not.mpr hActivePos)).mono (by omega),
      hPadReady x y p a row hx hRow hyFrame hKeep, hAt y ?_, fun addr hh _ => hyFrame addr hh⟩
    intro t
    rw [hPadded p a t (Nat.le_of_not_gt hActivePos)]
    exact hyRow t

end DesignPIR.Lib.TreeServers
