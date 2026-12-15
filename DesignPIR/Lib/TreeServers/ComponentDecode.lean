import DesignPIR.Lib.TreeServers.StoredLength
import DesignPIR.Lib.TreeServers.RecordShared
import DesignPIR.Lib.TreeBuild.Configuration
import DesignPIR.Lib.TwoBuild.AddressFacts
import CslibFrontier.Computability.WordRAM.BoundedExec

/-! Unpack the fixed-component slot of a padded tree leaf in root-to-leaf order. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM TreeBuild

/-- Radix of the latest pair in a padded component index. -/
def componentPairRadix (J jStar level : ℕ) : ℕ :=
  2 ^ (pairBits jStar level * truncationBlocks (J - level * jStar) jStar)

/-- Radix of the low shared-word field in a pair index. -/
def componentSharedRadix (J jStar level : ℕ) : ℕ :=
  2 ^ (((2 * jStar + 3) * alphabetBits jStar level) *
    truncationBlocks (J - level * jStar) jStar)

theorem component_pow_succ (J jStar level : ℕ) :
    2 ^ componentBits J jStar (level + 1) =
      2 ^ componentBits J jStar level * componentPairRadix J jStar level := by
  rw [componentBits, pow_add, componentPairRadix]

theorem componentPairRadix_eq (J jStar level : ℕ) :
    componentPairRadix J jStar level =
      tabulationPairBound (J - level * jStar) jStar (2 ^ alphabetBits jStar level) := by
  unfold componentPairRadix tabulationPairBound pairBits
  rw [Nat.add_mul, pow_add, ← pow_mul]
  congr 1
  ring

/-- The latest digit is the low pair field. Earlier digits come from the quotient. -/
def componentPairDigit (J jStar : ℕ) : (count : ℕ) → ℕ → Fin count → ℕ
  | 0, _, i => Fin.elim0 i
  | n + 1, slot, i => Fin.lastCases (slot % componentPairRadix J jStar n)
    (componentPairDigit J jStar n (slot / componentPairRadix J jStar n)) i

@[simp] theorem componentPairDigit_last (J jStar count slot : ℕ) :
    componentPairDigit J jStar (count + 1) slot (Fin.last count) =
      slot % componentPairRadix J jStar count := by
  simp only [componentPairDigit, Fin.lastCases_last]

@[simp] theorem componentPairDigit_castSucc (J jStar count slot : ℕ) (i : Fin count) :
    componentPairDigit J jStar (count + 1) slot i.castSucc =
      componentPairDigit J jStar count (slot / componentPairRadix J jStar count) i := by
  simp only [componentPairDigit, Fin.lastCases_castSucc]

/-- Stage, bits per letter, block count, pair index, padded path index, packed shared letters. -/
def componentRow (J jStar level pair : ℕ) : Fin 6 → ℕ :=
  ![J - level * jStar, alphabetBits jStar level, truncationBlocks (J - level * jStar) jStar,
    pair, pair / componentSharedRadix J jStar level, pair % componentSharedRadix J jStar level]

private def componentArithmeticCode (jStar level : ℕ) : Code Basis.standard 13 :=
  .seq (.op (.const 3 (level * jStar))) <|
    .seq (.op (.bin .sub 3 0 3)) <|
    .seq (.op (.const 4 jStar)) <|
    .seq (.op (.bin .sub 4 3 4)) <|
    .seq (.op (.const 5 1)) <|
    .seq (.op (.bin .shiftLeft 4 5 4)) <|
    .seq (.op (.const 6 (pairBits jStar level))) <|
    .seq (.op (.bin .mul 6 6 4)) <|
    .seq (.op (.bin .shiftLeft 6 5 6)) <|
    .seq (.op (.bin .mod 7 1 6)) <|
    .seq (.op (.bin .div 1 1 6)) <|
    .seq (.op (.const 8 ((2 * jStar + 3) * alphabetBits jStar level))) <|
    .seq (.op (.bin .mul 8 8 4)) <|
    .seq (.op (.bin .shiftLeft 8 5 8)) <|
    .seq (.op (.bin .div 9 7 8)) <|
    .seq (.op (.bin .mod 10 7 8)) <|
    .op (.const 11 (alphabetBits jStar level))

private def rowRegisters : Fin 6 → Fin 13 := ![3, 11, 4, 7, 9, 10]

private theorem componentArithmetic_execBounded {W L J jStar level : ℕ} {x : Data 13}
    (hJ : x.regs 0 = J) (hStage : (level + 1) * jStar ≤ J) (hFitJ : Fits W J)
    (hSlot : x.regs 1 < 2 ^ componentBits J jStar (level + 1))
    (hFit : Fits W (2 ^ componentBits J jStar (level + 1))) :
    ∃ y, ExecBounded W L (componentArithmeticCode jStar level) x y 17 ∧
      y.regs 0 = J ∧ y.regs 1 = x.regs 1 / componentPairRadix J jStar level ∧
      y.regs 2 = x.regs 2 ∧ y.mem = x.mem ∧
      ∀ i, y.regs (rowRegisters i) = componentRow J jStar level
        (x.regs 1 % componentPairRadix J jStar level) i := by
  let j := J - level * jStar
  let D := truncationBlocks j jStar
  let P := pairBits jStar level
  let E := (2 * jStar + 3) * alphabetBits jStar level
  let p := x.regs 1 % componentPairRadix J jStar level
  have hD : 2 ^ (j - jStar) = D := rfl
  have hD₁ : 1 ≤ D := Nat.one_le_two_pow
  have hE : E ≤ P := by unfold E P pairBits; omega
  have halphaP : alphabetBits jStar level ≤ E :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hP₁ : 1 ≤ P := by
    have halpha : 1 ≤ alphabetBits jStar level := by
      have hWidth : 1 ≤ lagrangeWidth jStar := by
        unfold lagrangeWidth
        have h' := Nat.one_le_two_pow (n := jStar)
        rw [pow_succ]
        omega
      exact Nat.one_le_pow level _ hWidth
    exact halpha.trans (halphaP.trans hE)
  have hEP : E * D ≤ P * D := Nat.mul_le_mul_right _ hE
  have hBudget : P * D ≤ componentBits J jStar (level + 1) := by
    rw [componentBits]
    exact Nat.le_add_left _ _
  have hFitExp (n : ℕ) (hn : n ≤ P * D) : Fits W n :=
    hFit.of_le ((hn.trans hBudget).trans (Nat.le_of_lt Nat.lt_two_pow_self))
  have hDle : D ≤ P * D := Nat.le_mul_of_pos_left _ hP₁
  have hPle : P ≤ P * D := Nat.le_mul_of_pos_right _ hD₁
  have hFitLev : Fits W (level * jStar) :=
    hFitJ.of_le ((Nat.mul_le_mul_right jStar (Nat.le_succ level)).trans hStage)
  have hFitCut : Fits W jStar := hFitJ.of_le
    ((Nat.le_mul_of_pos_left _ (Nat.succ_pos level)).trans hStage)
  have hFitj : Fits W (J - level * jStar) := hFitJ.of_le (Nat.sub_le ..)
  have hFitSub : Fits W ((J - level * jStar) - jStar) :=
    hFitj.of_le (Nat.sub_le ..)
  have hFitOne : Fits W 1 := hFitExp 1 (hD₁.trans hDle)
  have hFitD : Fits W (2 ^ (j - jStar)) := hD.symm ▸ hFitExp D hDle
  have hFitP : Fits W (P * D) := hFitExp _ le_rfl
  have hFitLet : Fits W P := hFitExp _ hPle
  have hFitShared : Fits W (E * D) := hFitExp _ hEP
  have hFitShareBits : Fits W E := hFitExp _ (hE.trans hPle)
  have hFitAlpha : Fits W (alphabetBits jStar level) := hFitExp _ (halphaP.trans (hE.trans hPle))
  have hFitRadix : Fits W (2 ^ (P * D)) := hFit.of_le (Nat.pow_le_pow_right (by decide) hBudget)
  have hFitSharedRadix : Fits W (2 ^ (E * D)) :=
    hFitRadix.of_le (Nat.pow_le_pow_right (by decide) hEP)
  have hInput : Fits W (x.regs 1) := hFit.of_le hSlot.le
  have hFitPair : Fits W (x.regs 1 % 2 ^ (P * D)) := hInput.of_le (Nat.mod_le ..)
  have hFitParent : Fits W (x.regs 1 / 2 ^ (P * D)) := hInput.of_le (Nat.div_le_self ..)
  have hFitPath : Fits W ((x.regs 1 % 2 ^ (P * D)) / 2 ^ (E * D)) :=
    hFitPair.of_le (Nat.div_le_self ..)
  have hFitWord : Fits W ((x.regs 1 % 2 ^ (P * D)) % 2 ^ (E * D)) :=
    hFitPair.of_le (Nat.mod_le ..)
  obtain ⟨y, hy, hyP⟩ : ∃ y, Exec W (componentArithmeticCode jStar level) x y 17 ∧
      y.regs 0 = J ∧ y.regs 1 = x.regs 1 / componentPairRadix J jStar level ∧
      y.regs 2 = x.regs 2 ∧ y.mem = x.mem ∧
      ∀ i, y.regs (rowRegisters i) = componentRow J jStar level p i := by
    unfold componentArithmeticCode
    wram_exec (disch := assumption) [hJ, Nat.shiftLeft_eq, Nat.one_mul, hD]
    refine ⟨hJ, rfl, rfl, rfl, ?_⟩
    intro i
    fin_cases i <;> simp [rowRegisters, componentRow, p, componentPairRadix,
      componentSharedRadix, truncationBlocks, Data.set]
  have hReg : IsRegOnlyCode (componentArithmeticCode jStar level) := by
    simp [componentArithmeticCode, IsRegOnlyCode, IsRegOnlyOp, Op.bin]
  exact ⟨y, ExecBounded.of_execWithin_regOnly hReg hy.within, hyP⟩

private def writeComponentField (offset : ℕ) (source : Fin 13) : Code Basis.standard 13 :=
  .seq (.op (.const 12 offset)) <|
    .seq (.op (.bin .add 12 2 12)) (.op (.store 12 source))

private theorem writeComponentField_execBounded {W L offset : ℕ} {source : Fin 13} {x : Data 13}
    (hSource : source ≠ 12) (hAddr : x.regs 2 + offset < L) (hFit : Fits W (x.regs 2 + offset)) :
    ∃ y, ExecBounded W L (writeComponentField offset source) x y 3 ∧
      y.mem = Function.update x.mem (x.regs 2 + offset) (x.regs source) ∧
      ∀ i, i ≠ 12 → y.regs i = x.regs i := by
  let u := x.set 12 offset
  let v := u.set 12 (x.regs 2 + offset)
  let y := v.write (x.regs 2 + offset) (x.regs source)
  have hu : ExecBounded W L (.op (.const 12 offset) : Code Basis.standard 13) x u 1 :=
    ExecBounded.const (hFit.of_le (Nat.le_add_left ..))
  have hv : ExecBounded W L (.op (.bin .add 12 2 12) : Code Basis.standard 13) u v 1 := by
    have h := ExecBounded.bin (f := .add) (d := 12) (i := 2) (j := 12) (x := u) (L := L) (w := W)
    simpa [BinOp.eval, u, v, Data.set] using
      (h (by simpa [BinOp.eval, u, Data.set] using hFit))
  have hv12 : v.regs 12 = x.regs 2 + offset := by simp [v, Data.set]
  have hvSrc : v.regs source = x.regs source := by simp [v, u, Data.set, hSource]
  have hy : ExecBounded W L (.op (.store 12 source) : Code Basis.standard 13) v y 1 := by
    simpa only [hv12, hvSrc, y] using
      (ExecBounded.store (w := W) (B := Basis.standard) (s := source) (a := 12) (x := v)
        (show v.regs 12 < L by rwa [hv12]))
  refine ⟨y, hu.seq (hv.seq hy), rfl, fun i hi => ?_⟩
  simp [y, v, u, Data.set, hi]

private def writeComponentFields (offset : ℕ) (source : Fin 13) : List (Fin 13) → Code Basis.standard 13
  | [] => writeComponentField offset source
  | next :: rest => .seq (writeComponentField offset source) (writeComponentFields (offset + 1) next rest)

private theorem writeComponentFields_execBounded {W L offset : ℕ} {source : Fin 13}
    (rest : List (Fin 13)) {x : Data 13}
    (hSrc : ∀ s ∈ source :: rest, s ≠ 12)
    (hAddr : x.regs 2 + offset + (source :: rest).length ≤ L)
    (hFit : Fits W (x.regs 2 + offset + (source :: rest).length)) :
    ∃ y, ExecBounded W L (writeComponentFields offset source rest) x y (3 * (source :: rest).length) ∧
      (∀ i : Fin (source :: rest).length,
        y.mem (x.regs 2 + offset + i.val) = x.regs ((source :: rest)[i.val])) ∧
      (∀ a, a < x.regs 2 + offset ∨ x.regs 2 + offset + (source :: rest).length ≤ a →
        y.mem a = x.mem a) ∧
      ∀ i, i ≠ 12 → y.regs i = x.regs i := by
  induction rest generalizing offset source x with
  | nil =>
    have hL : x.regs 2 + offset < L := by simp only [List.length_singleton] at hAddr; omega
    obtain ⟨u, hu, huMem, huRegs⟩ := writeComponentField_execBounded
      (hSrc source (by simp)) hL (hFit.of_le (Nat.le_add_right _ _))
    refine ⟨u, hu, ?_, ?_, huRegs⟩
    · intro i
      simp [huMem]
    · intro a ha
      have hNe : a ≠ x.regs 2 + offset := by simp only [List.length_singleton] at ha; omega
      rw [huMem, Function.update_of_ne hNe]
  | cons next rest ih =>
    have hL : x.regs 2 + offset < L := by simp only [List.length_cons] at hAddr; omega
    obtain ⟨u, hu, huMem, huRegs⟩ := writeComponentField_execBounded
      (hSrc source (by simp)) hL (hFit.of_le (Nat.le_add_right _ _))
    have hu2 := huRegs 2 (by decide)
    have htail : ∀ s ∈ next :: rest, s ≠ (12 : Fin 13) :=
      fun s hs => hSrc s (List.mem_cons_of_mem _ hs)
    have hvL : u.regs 2 + (offset + 1) + (next :: rest).length ≤ L := by
      simp only [List.length_cons] at hAddr ⊢
      omega
    have hvFit : Fits W (u.regs 2 + (offset + 1) + (next :: rest).length) := by
      simp only [List.length_cons] at hFit ⊢
      convert hFit using 1
      omega
    obtain ⟨v, hv, hvFields, hvMem, hvRegs⟩ := ih (offset := offset + 1) (source := next)
      (x := u) htail hvL hvFit
    refine ⟨v, ?_, ?_, ?_, fun i hi => (hvRegs i hi).trans (huRegs i hi)⟩
    · exact (hu.seq hv).mono (by simp only [List.length_cons]; omega)
    · intro i
      cases i using Fin.cases with
      | zero =>
        change v.mem (x.regs 2 + offset + 0) = x.regs source
        rw [Nat.add_zero, hvMem _ (Or.inl (by omega)), huMem, Function.update_self]
      | succ i =>
        have hi := hvFields i
        rw [huRegs _ (htail _ (List.getElem_mem i.isLt))] at hi
        rw [hu2, show x.regs 2 + (offset + 1) + i.val = x.regs 2 + offset + (i.val + 1)
          by omega] at hi
        simpa only [Fin.val_succ, List.getElem_cons_succ] using hi
    · intro a ha
      have hU := congrFun huMem a
      have hNe : a ≠ x.regs 2 + offset := by simp only [List.length_cons] at ha; omega
      exact (hvMem a (ha.imp (by omega) (by simp only [List.length_cons]; omega))).trans
        (hU.trans (Function.update_of_ne hNe _ _))

private def storeComponentRow (level : ℕ) : Code Basis.standard 13 :=
  writeComponentFields (6 * level) 3 [11, 4, 7, 9, 10]

private def splitComponentRow (jStar level : ℕ) : Code Basis.standard 13 :=
  .seq (componentArithmeticCode jStar level) (storeComponentRow level)

/-- Decode the padded component slot in register 1 into six-word rows starting at register 2.
Register 0 is the initial stage. Row order is root to leaf. -/
def componentDecodeCode (jStar : ℕ) : ℕ → Code Basis.standard 13
  | 0 => .op (.copy 0 0)
  | count + 1 => .seq (splitComponentRow jStar count) (componentDecodeCode jStar count)

/-- Charge each split and six word stores, and the terminal copy. -/
def componentDecodeTime (count : ℕ) : ℕ := 35 * count + 1

private theorem splitComponentRow_execBounded {W L J jStar level : ℕ} {x : Data 13}
    (hJ : x.regs 0 = J) (hStage : (level + 1) * jStar ≤ J) (hFitJ : Fits W J)
    (hSlot : x.regs 1 < 2 ^ componentBits J jStar (level + 1))
    (hFit : Fits W (2 ^ componentBits J jStar (level + 1)))
    (hAddr : x.regs 2 + 6 * (level + 1) ≤ L)
    (hFitAddr : Fits W (x.regs 2 + 6 * (level + 1))) :
    ∃ y, ExecBounded W L (splitComponentRow jStar level) x y 35 ∧
      y.regs 0 = J ∧ y.regs 1 = x.regs 1 / componentPairRadix J jStar level ∧ y.regs 2 = x.regs 2 ∧
      (∀ tag : Fin 6, y.mem (x.regs 2 + 6 * level + tag.val) =
        componentRow J jStar level (x.regs 1 % componentPairRadix J jStar level) tag) ∧
      ∀ a, a < x.regs 2 + 6 * level ∨ x.regs 2 + 6 * (level + 1) ≤ a → y.mem a = x.mem a := by
  obtain ⟨u, hu, hu0, hu1, hu2, huMem, huFields⟩ :=
    componentArithmetic_execBounded (L := L) hJ hStage hFitJ hSlot hFit
  have hOff : u.regs 2 + 6 * level + 6 = x.regs 2 + 6 * (level + 1) := by rw [hu2]; omega
  have hSources : ∀ (s : Fin 13), s ∈ [3, 11, 4, 7, 9, 10] → s ≠ 12 := by decide
  obtain ⟨y, hy, hyFields, hyMem, hyRegs⟩ := writeComponentFields_execBounded
    (offset := 6 * level) (source := 3) [11, 4, 7, 9, 10] (x := u) hSources
    (show u.regs 2 + 6 * level + 6 ≤ L by rwa [hOff])
    (show Fits W (u.regs 2 + 6 * level + 6) by rwa [hOff])
  refine ⟨y, hu.seq hy, (hyRegs 0 (by decide)).trans hu0, (hyRegs 1 (by decide)).trans hu1,
    (hyRegs 2 (by decide)).trans hu2, ?_, ?_⟩
  · intro tag
    have hField : ([3, 11, 4, 7, 9, 10] : List (Fin 13))[tag.val] = rowRegisters tag := by
      fin_cases tag <;> rfl
    have ht := hyFields tag
    rw [hu2, hField] at ht
    exact ht.trans (huFields tag)
  · intro a ha
    refine (hyMem a (ha.imp (by omega) ?_)).trans (congrFun huMem a)
    change x.regs 2 + 6 * (level + 1) ≤ a → u.regs 2 + 6 * level + 6 ≤ a
    intro h
    rwa [hOff]

/-- Extract every padded pair index and its two fields below an exclusive address bound. -/
theorem componentDecodeCode_execBounded {W L J jStar count : ℕ} {x : Data 13}
    (hJ : x.regs 0 = J) (hStage : count * jStar ≤ J) (hFitJ : Fits W J)
    (hSlot : x.regs 1 < 2 ^ componentBits J jStar count)
    (hFit : Fits W (2 ^ componentBits J jStar count))
    (hAddr : x.regs 2 + 6 * count ≤ L) (hFitAddr : Fits W (x.regs 2 + 6 * count)) :
    ∃ y, ExecBounded W L (componentDecodeCode jStar count) x y (componentDecodeTime count) ∧
      y.regs 0 = J ∧ y.regs 1 = 0 ∧ y.regs 2 = x.regs 2 ∧
      (∀ (i : Fin count) (tag : Fin 6), y.mem (x.regs 2 + 6 * i.val + tag.val) =
        componentRow J jStar i.val (componentPairDigit J jStar count (x.regs 1) i) tag) ∧
      ∀ a, a < x.regs 2 ∨ x.regs 2 + 6 * count ≤ a → y.mem a = x.mem a := by
  induction count generalizing x with
  | zero =>
    have hZero : x.regs 1 = 0 := by change x.regs 1 < 1 at hSlot; omega
    refine ⟨x.set 0 (x.regs 0), ExecBounded.copy, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp [hJ]
    · wram_simp [hZero]
    · wram_simp
    · intro i
      exact Fin.elim0 i
    · intros
      rfl
  | succ count ih =>
    obtain ⟨u, hu, hu0, hu1, hu2, huRow, huMem⟩ := splitComponentRow_execBounded
      hJ hStage hFitJ hSlot hFit hAddr hFitAddr
    have hPow : 2 ^ componentBits J jStar count ≤ 2 ^ componentBits J jStar (count + 1) := by
      rw [component_pow_succ]
      exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have huSlot : u.regs 1 < 2 ^ componentBits J jStar count := by
      rw [hu1, Nat.div_lt_iff_lt_mul (by unfold componentPairRadix; positivity),
        ← component_pow_succ]
      exact hSlot
    obtain ⟨y, hy, hy0, hy1, hy2, hyRows, hyMem⟩ := ih (x := u) hu0
      ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hStage) huSlot (hFit.of_le hPow)
      (by omega) (hFitAddr.of_le (by omega))
    refine ⟨y, (hu.seq hy).mono (by unfold componentDecodeTime; omega),
      hy0, hy1, hy2.trans hu2, ?_, ?_⟩
    · intro i tag
      induction i using Fin.lastCases with
      | last =>
        rw [componentPairDigit_last]
        change y.mem (x.regs 2 + 6 * count + tag.val) = _
        rw [hyMem _ (Or.inr (by omega)), huRow, Fin.val_last]
      | cast i =>
        rw [componentPairDigit_castSucc]
        simpa only [Fin.val_castSucc, hu2, hu1] using hyRows i tag
    · intro a ha
      exact (hyMem a (ha.imp (by omega) (by omega))).trans (huMem a (ha.imp (by omega) id))

open TreeBuild Summaries

/-- A leaf uses the same last-digit-first radix as the internal child-component coordinate. -/
theorem childComponentCoord_val {n J jStar level j : ℕ} (u : TaskAt n J jStar level j)
    (cfg : Configuration jStar) (h : jStar < j) (κ : u.I)
    (p : TabulationPair u.Alphabet (cfg.stage j h).labels) :
    (u.childComponentCoord cfg h (κ, p)).val =
      (cfg.pairCoord h u.letterCoord p).val +
        componentPairRadix J jStar level * (u.componentCoord κ).val := by
  have hRad : tabulationPairBound j jStar (2 ^ (depirLevelBounds J jStar level).alphabetLog) =
      componentPairRadix J jStar level := by
    rw [u.stage_eq, alphabet_bits_eq, componentPairRadix_eq]
  rw [← hRad]
  rfl

theorem childComponentCoord_split {n J jStar level j : ℕ} (u : TaskAt n J jStar level j)
    (cfg : Configuration jStar) (h : jStar < j) (κ : u.I)
    (p : TabulationPair u.Alphabet (cfg.stage j h).labels) :
    let slot := (u.childComponentCoord cfg h (κ, p)).val
    slot / componentPairRadix J jStar level = (u.componentCoord κ).val ∧
      slot % componentPairRadix J jStar level = (cfg.pairCoord h u.letterCoord p).val := by
  dsimp only
  have hBound : tabulationPairBound j jStar (2 ^ (depirLevelBounds J jStar level).alphabetLog) =
      componentPairRadix J jStar level := by
    rw [u.stage_eq, alphabet_bits_eq, componentPairRadix_eq]
  have hPair := (cfg.pairCoord h u.letterCoord p).isLt.trans_le hBound.le
  have hRad : 0 < componentPairRadix J jStar level := Nat.two_pow_pos _
  rw [childComponentCoord_val, Nat.add_mul_div_left _ _ hRad, Nat.div_eq_of_lt hPair,
    Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hPair]
  exact ⟨rfl, rfl⟩

/-- The decoder's last digit is the pair associated with the current node. -/
theorem componentPairDigit_used_last {n J jStar level j : ℕ} (u : TaskAt n J jStar level j)
    (cfg : Configuration jStar) (h : jStar < j) (κ : u.I)
    (p : TabulationPair u.Alphabet (cfg.stage j h).labels) :
    componentPairDigit J jStar (level + 1) (u.childComponentCoord cfg h (κ, p)).val
      (Fin.last level) = (cfg.pairCoord h u.letterCoord p).val := by
  rw [componentPairDigit_last, (childComponentCoord_split u cfg h κ p).2]

/-- Earlier decoded digits are exactly those of the parent's component index. -/
theorem componentPairDigit_used_parent {n J jStar level j : ℕ} (u : TaskAt n J jStar level j)
    (cfg : Configuration jStar) (h : jStar < j) (κ : u.I)
    (p : TabulationPair u.Alphabet (cfg.stage j h).labels) (i : Fin level) :
    componentPairDigit J jStar (level + 1) (u.childComponentCoord cfg h (κ, p)).val i.castSucc =
      componentPairDigit J jStar level (u.componentCoord κ).val i := by
  rw [componentPairDigit_castSucc, (childComponentCoord_split u cfg h κ p).1]

/-- A slot is used exactly when both of its component fields are in the respective images. -/
theorem leafComponent_mem_range_iff {n J jStar level j : ℕ} (u : TaskAt n J jStar level j)
    (cfg : Configuration jStar) (h : jStar < j)
    (slot : Fin (depirLevelBounds J jStar (level + 1)).componentCount) :
    slot ∈ Set.range (u.leafLayout cfg h).componentCoord ↔
      (∃ κ : u.I, (u.componentCoord κ).val = slot.val / componentPairRadix J jStar level) ∧
        (∃ p : TabulationPair u.Alphabet (cfg.stage j h).labels,
          (cfg.pairCoord h u.letterCoord p).val = slot.val % componentPairRadix J jStar level) := by
  change slot ∈ Set.range (u.childComponentCoord cfg h) ↔ _
  constructor
  · rintro ⟨⟨κ, p⟩, rfl⟩
    exact ⟨⟨κ, (childComponentCoord_split u cfg h κ p).1.symm⟩,
      ⟨p, (childComponentCoord_split u cfg h κ p).2.symm⟩⟩
  · rintro ⟨⟨κ, hκ⟩, ⟨p, hp⟩⟩
    refine ⟨(κ, p), Fin.ext ?_⟩
    rw [childComponentCoord_val, hκ, hp, Nat.mod_add_div]

theorem componentSharedRadix_eq {n J jStar level j : ℕ} (u : TaskAt n J jStar level j) :
    componentSharedRadix J jStar level =
      (2 ^ (depirLevelBounds J jStar level).alphabetLog) ^
        ((2 * jStar + 3) * truncationBlocks j jStar) := by
  rw [u.stage_eq, alphabet_bits_eq, ← pow_mul, componentSharedRadix]
  congr 1
  ring

/-- In the canonical construction, the path is the high field and the shared letters
form a low-first word in the parent alphabet. -/
theorem canonicalComponentPair_val {n J jStar level j : ℕ} (u : TaskAt n J jStar level j)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (h : jStar < j)
    (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j h).labels) :
    let stage := certifiedStage trunc hStar h
    ((configuration tower trunc hStar).pairCoord h u.letterCoord p).val =
      TwoBuild.listCode (sharedWordCode (depirLevelBounds J jStar level).alphabetLog u.letterCoord p) +
        componentSharedRadix J jStar level * TwoBuild.listCode (pathCode stage.trace p.1) := by
  rw [componentSharedRadix_eq u]
  rfl

theorem canonicalComponentShared_lt {n J jStar level j : ℕ} (u : TaskAt n J jStar level j)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (h : jStar < j)
    (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j h).labels) :
    let m := (depirLevelBounds J jStar level).alphabetLog
    TwoBuild.listCode (sharedWordCode m u.letterCoord p) <
      (2 ^ m) ^ (((configuration tower trunc hStar).stage j h).labels.path p.1).sharedPositions.card := by
  dsimp only
  rw [TwoBuild.listCode_sharedWordCode]
  exact Fin.isLt _

/-- The padded shared field is large enough for the used shared-word digits of each path. -/
theorem canonicalComponentShared_bound {n J jStar level j : ℕ} (u : TaskAt n J jStar level j)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (h : jStar < j)
    (η : Fin ((configuration tower trunc hStar).stage j h).labels.count) :
    let m := (depirLevelBounds J jStar level).alphabetLog
    (2 ^ m) ^ (((configuration tower trunc hStar).stage j h).labels.path η).sharedPositions.card ≤
      componentSharedRadix J jStar level := by
  dsimp only
  rw [componentSharedRadix_eq u]
  exact Nat.pow_le_pow_right (Nat.two_pow_pos _)
    (((configuration tower trunc hStar).stage j h).valid.labels_valid.path_valid η).shared_card_le

theorem canonicalComponentPair_split {n J jStar level j : ℕ} (u : TaskAt n J jStar level j)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (h : jStar < j)
    (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j h).labels) :
    let stage := certifiedStage trunc hStar h
    let word := ((configuration tower trunc hStar).pairCoord h u.letterCoord p).val
    word / componentSharedRadix J jStar level = TwoBuild.listCode (pathCode stage.trace p.1) ∧
      word % componentSharedRadix J jStar level =
        TwoBuild.listCode (sharedWordCode (depirLevelBounds J jStar level).alphabetLog u.letterCoord p) := by
  dsimp only
  have hlt := (canonicalComponentShared_lt u tower trunc hStar h p).trans_le
    (canonicalComponentShared_bound u tower trunc hStar h p.1)
  have hRad : 0 < componentSharedRadix J jStar level := Nat.two_pow_pos _
  rw [canonicalComponentPair_val, Nat.add_mul_div_left _ _ hRad, Nat.div_eq_of_lt hlt,
    Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  exact ⟨rfl, rfl⟩

/-- A pair slot is valid precisely when its path field names a label and its shared field
fits the actual number of letters for that label. -/
theorem canonicalComponentPair_mem_range_iff {n J jStar level j : ℕ} (u : TaskAt n J jStar level j)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (h : jStar < j)
    (word : Fin (tabulationPairBound j jStar (2 ^ (depirLevelBounds J jStar level).alphabetLog))) :
    let stage := certifiedStage trunc hStar h
    let m := (depirLevelBounds J jStar level).alphabetLog
    word ∈ Set.range ((configuration tower trunc hStar).pairCoord h u.letterCoord) ↔
      ∃ η : Fin stage.truncation.labels.count,
        word.val / componentSharedRadix J jStar level = TwoBuild.listCode (pathCode stage.trace η) ∧
          word.val % componentSharedRadix J jStar level <
            (2 ^ m) ^ (stage.truncation.labels.path η).sharedPositions.card := by
  let cfg := configuration tower trunc hStar
  let stage := certifiedStage trunc hStar h
  let m := (depirLevelBounds J jStar level).alphabetLog
  let q := 2 ^ m
  let r := componentSharedRadix J jStar level
  change word ∈ Set.range (cfg.pairCoord h u.letterCoord) ↔
    ∃ η : Fin stage.truncation.labels.count,
      word.val / r = TwoBuild.listCode (pathCode stage.trace η) ∧
        word.val % r < q ^ (stage.truncation.labels.path η).sharedPositions.card
  constructor
  · rintro ⟨p, rfl⟩
    have hFields := canonicalComponentPair_split u tower trunc hStar h p
    refine ⟨p.1, hFields.1, ?_⟩
    rw [(canonicalComponentPair_split u tower trunc hStar h p).2]
    exact canonicalComponentShared_lt u tower trunc hStar h p
  · rintro ⟨η, hPath, hShared⟩
    let S := (stage.truncation.labels.path η).sharedPositions
    let shared : Fin (q ^ S.card) := ⟨word.val % r, hShared⟩
    let digits := (TwoBuild.radixCode q S.card).symm shared
    let p : TabulationPair u.Alphabet (cfg.stage j h).labels :=
      ⟨η, fun x => u.letterCoord.symm (digits ((S.orderIsoOfFin rfl).symm x))⟩
    have hDigits (i : Fin S.card) : u.letterCoord (p.2 (S.orderIsoOfFin rfl i)) = digits i := by
      change u.letterCoord (u.letterCoord.symm (digits
        ((S.orderIsoOfFin rfl).symm (S.orderIsoOfFin rfl i)))) = digits i
      rw [Equiv.apply_symm_apply, OrderIso.symm_apply_apply]
    have hNum : TwoBuild.listCode (sharedWordCode m u.letterCoord p) = word.val % r := by
      rw [TwoBuild.listCode_sharedWordCode]
      change (TwoBuild.radixCode q S.card (fun i => u.letterCoord (p.2 (S.orderIsoOfFin rfl i)))).val = _
      rw [funext hDigits, Equiv.apply_symm_apply]
    refine ⟨p, Fin.ext ?_⟩
    rw [canonicalComponentPair_val u tower trunc hStar h]
    change TwoBuild.listCode (sharedWordCode m u.letterCoord p) +
      r * TwoBuild.listCode (pathCode stage.trace η) = word.val
    rw [hNum, ← hPath, Nat.mod_add_div]

open Finset RamKit

private def componentSharedPaddingStep : Code Basis.standard 10 :=
  .seq (.op (.bin .shiftRight 8 0 5)) <|
  .seq (.op (.bin .and 8 8 7)) <|
  .seq (.op (.bin .add 6 6 8)) (.op (.bin .add 5 5 7))

private def componentSharedPaddingSetup : Code Basis.standard 10 :=
  .seq (.op (.const 7 1)) <|
  .seq (.op (.const 9 0)) <|
  .seq (.op (.const 5 0)) (.op (.const 6 0))

private def componentSharedPaddingShift : Code Basis.standard 10 :=
  .seq (.op (.bin .mul 8 3 6)) (.op (.bin .shiftRight 8 2 8))

private def componentSharedPaddingFinish : Code Basis.standard 10 :=
  .seq componentSharedPaddingShift (.branch (.eq 8 9) (.op (.const 4 1)) (.op (.const 4 0)))

/-- Check the high padding of the shared word for an accepted path. Registers
0–3 contain the shared mask, logical record width, shared word and bits per
letter. Register 4 returns the validity bit and register 6 the shared count. -/
def componentSharedPaddingCode : Code Basis.standard 10 :=
  .seq componentSharedPaddingSetup <|
  .seq (.loop (.lt 5 1) componentSharedPaddingStep) componentSharedPaddingFinish

private structure ComponentSharedPaddingAt (mask width shared letterBits i : ℕ) (x : Data 10) : Prop where
  maskReg : x.regs 0 = mask
  widthReg : x.regs 1 = width
  sharedReg : x.regs 2 = shared
  letterBitsReg : x.regs 3 = letterBits
  cursor : x.regs 5 = i
  rank : x.regs 6 = sharedRank mask i
  one : x.regs 7 = 1
  zero : x.regs 9 = 0

private theorem component_shared_padding_setup_exec {W mask width shared letterBits : ℕ}
    {x : Data 10} (hW : 0 < W) (hMask : x.regs 0 = mask) (hWidth : x.regs 1 = width)
    (hShared : x.regs 2 = shared) (hLetter : x.regs 3 = letterBits) :
    ∃ y, Exec W componentSharedPaddingSetup x y 4 ∧
      ComponentSharedPaddingAt mask width shared letterBits 0 y ∧ y.mem = x.mem := by
  have hone : Fits W 1 := Nat.one_lt_two_pow hW.ne'
  have hzero := fits_zero W
  unfold componentSharedPaddingSetup
  wram_exec (disch := assumption) [hMask, hWidth, hShared, hLetter]
  refine ⟨?_, rfl⟩
  constructor <;> wram_simp [hMask, hWidth, hShared, hLetter, sharedRank]
  simp

private theorem component_shared_padding_step_exec {W mask width shared letterBits i : ℕ}
    {x : Data 10} (hW : 0 < W) (hMask : Fits W mask) (hWidth : Fits W width)
    (hx : ComponentSharedPaddingAt mask width shared letterBits i x) (hi : i < width) :
    ∃ y, Exec W componentSharedPaddingStep x y 4 ∧
      ComponentSharedPaddingAt mask width shared letterBits (i + 1) y ∧ y.mem = x.mem := by
  have hone : Fits W 1 := Nat.one_lt_two_pow hW.ne'
  have hshift := hMask.of_le (Nat.shiftRight_le mask i)
  have hbit : wordBit mask i = (mask.testBit i).toNat := by
    have hb := word_bit_lt mask i
    rw [test_bit_eq_decide_word_bit]
    by_cases he : wordBit mask i = 1
    · simp [he]
    · have hz : wordBit mask i = 0 := by omega
      simp [hz]
  have hfBit : Fits W (wordBit mask i) := hone.of_le (by have := word_bit_lt mask i; omega)
  have hfRank : Fits W (sharedRank mask i + wordBit mask i) := by
    rw [hbit, ← shared_rank_succ]
    exact hWidth.of_le ((shared_rank_le _ _).trans hi)
  have hfInc : Fits W (i + 1) := hWidth.of_le hi
  unfold componentSharedPaddingStep
  wram_exec (disch := assumption) [hx.maskReg, hx.widthReg, hx.sharedReg, hx.letterBitsReg, hx.cursor,
    hx.rank, hx.one, hx.zero]
  refine ⟨?_, rfl⟩
  constructor <;> wram_simp [hx.maskReg, hx.widthReg, hx.sharedReg, hx.letterBitsReg, hx.cursor,
    hx.rank, hx.one, hx.zero]
  change sharedRank mask i + wordBit mask i = sharedRank mask (i + 1)
  rw [hbit, shared_rank_succ]

private theorem component_shared_padding_finish_exec {W mask width shared letterBits : ℕ}
    {x : Data 10} (hW : 0 < W) (hShared : Fits W shared) (hLetter : Fits W (letterBits * width))
    (hx : ComponentSharedPaddingAt mask width shared letterBits width x) :
    ∃ y, ExecWithin W componentSharedPaddingFinish x y 5 ∧
      y.regs 4 < 2 ∧ (y.regs 4 = 1 ↔ shared < 2 ^ (letterBits * sharedRank mask width)) ∧
      y.regs 6 = sharedRank mask width ∧ y.mem = x.mem := by
  let k := letterBits * sharedRank mask width
  let trial := shared >>> k
  have hfit := hLetter.of_le (Nat.mul_le_mul_left letterBits (shared_rank_le mask width))
  have ht := hShared.of_le (Nat.shiftRight_le shared k)
  obtain ⟨a, ha, ha8, ha9, ha6, haMem⟩ : ∃ a, Exec W componentSharedPaddingShift x a 2 ∧
      a.regs 8 = trial ∧ a.regs 9 = 0 ∧ a.regs 6 = sharedRank mask width ∧ a.mem = x.mem := by
    unfold componentSharedPaddingShift
    wram_exec (disch := assumption) [hx.letterBitsReg, hx.rank, hx.sharedReg, hx.zero]
    simp [Data.set, hx.zero, hx.rank, trial, k]
  have hDec : (.eq 8 9 : Cond 10).Holds a ↔ shared < 2 ^ k := by
    rw [Cond.holds_eq, ha8, ha9]
    change shared >>> k = 0 ↔ shared < 2 ^ k
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]
  unfold componentSharedPaddingFinish
  by_cases h : shared < 2 ^ k
  · let y := a.set 4 1
    have he : ExecWithin W (.op (.const 4 1) : Code Basis.standard 10) a y 1 :=
      (Exec.const (Nat.one_lt_two_pow hW.ne')).within
    refine ⟨y, (ha.within.seq (he.branch_pos (hDec.mpr h))).mono (by decide), ?_, ?_, ?_, haMem⟩
    · simp [y, Data.set]
    · simp [y, Data.set, k, h]
    · simp [y, Data.set, ha6]
  · let y := a.set 4 0
    have he : ExecWithin W (.op (.const 4 0) : Code Basis.standard 10) a y 1 :=
      (Exec.const (fits_zero W)).within
    refine ⟨y, ha.within.seq (he.branch_neg (h ∘ hDec.mp)), ?_, ?_, ?_, haMem⟩
    · simp [y, Data.set]
    · simp [y, Data.set, k, h]
    · simp [y, Data.set, ha6]

/-- Validate padding at any admitted width. Counting uses the logical
record width. The final shift tests the bound without constructing a
power of two that might equal the RAM word radix. -/
theorem component_shared_padding_code_execBounded {W L : ℕ} {x : Data 10}
    (hW : 0 < W) (hMask : Fits W (x.regs 0)) (hWidth : Fits W (x.regs 1))
    (hShared : Fits W (x.regs 2)) (hShift : Fits W (x.regs 3 * x.regs 1)) :
    ∃ y, ExecBounded W L componentSharedPaddingCode x y (6 * x.regs 1 + 11) ∧
      y.regs 4 < 2 ∧
      (y.regs 4 = 1 ↔ x.regs 2 < 2 ^ (x.regs 3 * sharedRank (x.regs 0) (x.regs 1))) ∧
      y.regs 6 = sharedRank (x.regs 0) (x.regs 1) ∧
      (∀ i : Fin 4, y.regs (i.castAdd 6) = x.regs (i.castAdd 6)) ∧ y.mem = x.mem := by
  let mask := x.regs 0
  let width := x.regs 1
  let shared := x.regs 2
  let letterBits := x.regs 3
  obtain ⟨a, ha, haI, haMem⟩ := component_shared_padding_setup_exec (x := x) hW
    (rfl : x.regs 0 = mask) (rfl : x.regs 1 = width) (rfl : x.regs 2 = shared) (rfl : x.regs 3 = letterBits)
  let I (r : ℕ) (_ : Unit) (b : Data 10) :=
    r ≤ width ∧ ComponentSharedPaddingAt mask width shared letterBits (width - r) b ∧ b.mem = x.mem
  have ha' : I width () a := ⟨le_rfl, by simpa using haI, haMem⟩
  obtain ⟨b, hb, hbI⟩ := ExecBounded.loop_invariant_state_additive (L := L)
    (cond := .lt 5 1) (code := componentSharedPaddingStep) (C := 0) (D := 4) I id (fun _ => 0)
    (by intro _ _ hz; simp [Cond.holds_lt, hz.2.1.widthReg, hz.2.1.cursor])
    (by
      intro r s z hz
      have hi := hz.1
      have hi' : width - (r + 1) < width := by omega
      refine ⟨Cond.holds_lt.mpr (by rw [hz.2.1.cursor, hz.2.1.widthReg]; exact hi'), ?_⟩
      obtain ⟨t, ht, htI, htMem⟩ := component_shared_padding_step_exec hW hMask hWidth hz.2.1 hi'
      exact ⟨t, ExecBounded.of_execWithin_regOnly (by decide) ht.within, by
        refine ⟨by omega, ?_, htMem.trans hz.2.2⟩
        simpa only [show width - (r + 1) + 1 = width - r by omega] using htI⟩)
    (s := ()) ha'
  obtain ⟨y, hy, hyBit, hyValid, hyCount, hyMem⟩ := component_shared_padding_finish_exec hW hShared hShift
    (by simpa only [Nat.sub_zero] using hbI.2.1)
  have he : ExecBounded W L componentSharedPaddingCode x y (6 * width + 11) := by
    apply (ExecBounded.of_execWithin_regOnly (by decide) ha.within |>.seq
      (hb.seq (ExecBounded.of_execWithin_regOnly (by decide) hy))).mono
    simp
    omega
  refine ⟨y, he, hyBit, hyValid, hyCount, ?_, hyMem.trans hbI.2.2⟩
  intro i
  fin_cases i <;> exact he.regs_eq (by decide)

/-- Scan the whole ambient mask to recover the cardinality of the shared set. -/
theorem shared_rank_eq_card {width mask : ℕ} (S : Finset (Fin width))
    (hMask : ∀ i : Fin width, mask.testBit i.val = true ↔ i ∈ S) :
    sharedRank mask width = S.card := by
  have he : (range width).filter (fun i => mask.testBit i) = S.map Fin.valEmbedding := by
    ext i
    simp only [mem_filter, mem_range, mem_map, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨hi, hb⟩
      exact ⟨⟨i, hi⟩, (hMask ⟨i, hi⟩).mp hb, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i.isLt, (hMask i).mpr hi⟩
  rw [sharedRank, he, card_map]

/-- Once the path-code decoder identifies a label, the padded slot is
occupied exactly when the shared word passes the numeric padding test. -/
theorem canonicalComponentPair_mem_range_iff_shared_padding {n J jStar level j mask : ℕ}
    (u : TaskAt n J jStar level j) (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation)
    (hStar : 1 ≤ jStar) (h : jStar < j)
    (word : Fin (tabulationPairBound j jStar (2 ^ (depirLevelBounds J jStar level).alphabetLog)))
    (η : Fin (certifiedStage trunc hStar h).truncation.labels.count)
    (hPath : word.val / componentSharedRadix J jStar level =
      TwoBuild.listCode (pathCode (certifiedStage trunc hStar h).trace η))
    (hMask : ∀ i : Fin (lagrangeWidth j), mask.testBit i.val = true ↔
      i ∈ ((certifiedStage trunc hStar h).truncation.labels.path η).sharedPositions) :
    word ∈ Set.range ((configuration tower trunc hStar).pairCoord h u.letterCoord) ↔
      word.val % componentSharedRadix J jStar level <
        2 ^ (alphabetBits jStar level * sharedRank mask (lagrangeWidth j)) := by
  let stage := certifiedStage trunc hStar h
  have hRange := canonicalComponentPair_mem_range_iff u tower trunc hStar h word
  dsimp only at hRange
  rw [hRange]
  rw [shared_rank_eq_card (stage.truncation.labels.path η).sharedPositions hMask, ← alphabet_bits_eq J, pow_mul]
  constructor
  · rintro ⟨θ, hθ, hShared⟩
    have hDigits (xs : List Bool) : ∀ v ∈ xs.map Bool.toNat, v < 2 := by
      intro v hv
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
      cases b <;> decide
    have hToNat : Function.Injective Bool.toNat := by
      intro a b
      cases a <;> cases b <;> simp
    have hCode : pathCode stage.trace θ = pathCode stage.trace η := by
      apply List.map_injective_iff.mpr hToNat
      exact Nat.ofDigits_inj_of_len_eq (by decide : 1 < 2)
        (by simp only [List.length_map, length_pathCode]) (hDigits _) (hDigits _) (hθ.symm.trans hPath)
    exact (pathCode_injective stage.trace h stage.trace_nodes hCode) ▸ hShared
  · exact fun hs => ⟨η, hPath, hs⟩

end DesignPIR.Lib.TreeServers
