import DesignPIR.Lib.RTreeTime.DirectComponentGeometry
import DesignPIR.Lib.RTreeTime.DirectRecordEvaluator
import DesignPIR.Lib.RTreeTime.DirectSharedWords
import DesignPIR.Lib.TreeServers.DirectLeafProbeSetup
import DesignPIR.Lib.Summaries.BoundedPathStack

/-! Prepare the native record evaluator's descriptors from the retained component geometry. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM RamKit RAddr Summaries SummariesAlt Tables TreeBuild TreeMain TreeServers

/-- The shared words for a descendant use one physical word per letter. Each descriptor
has its own interval, sized by the maximum record width at the root. -/
def directRecordSharedBase (base J count row : ℕ) : ℕ :=
  base + 9 * count + row * prepComponentGeometryWords J

/-- The two alternating arrays follow the descriptor table and the retained shared letters. -/
def directRecordWorkspaceBuffer (base J count : ℕ) (inB : Bool) : ℕ :=
  directRecordSharedBase base J count (count + inB.toNat)

/-- The exclusive end of the descriptor, shared-letter, and record-buffer workspace. -/
def directRecordWorkspaceEnd (base J count : ℕ) : ℕ :=
  directRecordSharedBase base J count (count + 2)

/-- Intermediate projections produce a record for the next stage. The last projection
produces exactly the active terminal groups. -/
def directRecordProjectedWidth (count row groups : ℕ) : ℕ :=
  if row + 1 = count then groups else groups + groups - 1

/-- The nine consecutive words loaded by the direct evaluator. -/
def directRecordDescriptorWords (width mask shared positions groups groupWidth letterBits outWidth high : ℕ) :
    Fin 9 → ℕ :=
  ![width, mask, shared, positions, groups, groupWidth, letterBits, outWidth, high]

private structure RecordField where
  target : Fin 144
  base : Fin 144
  offset : ℕ
  deriving DecidableEq

private def readRecordFieldCode (f : RecordField) : Code Basis.standard 144 :=
  .seq (.op (.const 31 f.offset)) <|
  .seq (.op (.bin .add 31 f.base 31)) (.op (.load f.target 31))

private def readRecordFieldsCode : List RecordField → Code Basis.standard 144
  | [] => .op (.copy 31 31)
  | f :: fs => .seq (readRecordFieldCode f) (readRecordFieldsCode fs)

private theorem readRecordFieldCode_execBounded {W L : ℕ} (f : RecordField) (x : Data 144)
    (hBase : f.base ≠ 31)
    (hFit : Fits W (x.regs f.base + f.offset)) (hBound : x.regs f.base + f.offset < L) :
    ∃ y, ExecBounded W L (readRecordFieldCode f) x y 3 ∧
      y.regs f.target = x.mem (x.regs f.base + f.offset) ∧ y.mem = x.mem ∧
      ∀ r, r ≠ 31 → r ≠ f.target → y.regs r = x.regs r := by
  let a := x.set 31 f.offset
  let b := a.set 31 (x.regs f.base + f.offset)
  let y := b.set f.target (x.mem (x.regs f.base + f.offset))
  have ha : ExecBounded W L (.op (.const 31 f.offset) : Code Basis.standard 144) x a 1 :=
    ExecBounded.const (hFit.of_le (Nat.le_add_left ..))
  have hb : ExecBounded W L (.op (.bin .add 31 f.base 31)) a b 1 := by
    have he : BinOp.add.eval (a.regs f.base) (a.regs 31) = x.regs f.base + f.offset := by
      simp [a, Data.set_regs, hBase, BinOp.eval]
    rw [← he] at hFit
    simpa only [b, he] using (ExecBounded.bin (L := L) (x := a) (d := 31)
      (i := f.base) (j := 31) hFit)
  have hc : ExecBounded W L (.op (.load f.target 31) : Code Basis.standard 144) b y 1 := by
    have hbAddr : b.regs 31 = x.regs f.base + f.offset := by simp [b, Data.set_regs]
    rw [← hbAddr] at hBound
    simpa only [y, hbAddr, b, a, Data.set_mem] using
      (ExecBounded.load (B := Basis.standard) (w := W) (d := f.target) (a := 31) (x := b) hBound)
  refine ⟨y, ha.seq (hb.seq hc), by simp [y], rfl, ?_⟩
  intro r hr ht
  simp [a, b, y, Data.set_regs, hr, ht]

private theorem readRecordFieldsCode_execBounded {W L : ℕ} (fs : List RecordField) (x : Data 144)
    (hTargets : (fs.map RecordField.target).Nodup)
    (hBank : ∀ f ∈ fs, f.target.val < 31 ∧ 31 < f.base.val)
    (hFit : ∀ f ∈ fs, Fits W (x.regs f.base + f.offset))
    (hBound : ∀ f ∈ fs, x.regs f.base + f.offset < L) :
    ∃ y, ExecBounded W L (readRecordFieldsCode fs) x y (3 * fs.length + 1) ∧ y.mem = x.mem ∧
      (∀ f ∈ fs, y.regs f.target = x.mem (x.regs f.base + f.offset)) ∧
      ∀ r, r ≠ 31 → r ∉ fs.map RecordField.target → y.regs r = x.regs r := by
  induction fs generalizing x with
  | nil =>
    refine ⟨x, ?_, rfl, by simp, fun _ _ _ => rfl⟩
    have hcopy := ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := x) (s := 31) (d := 31)
    simpa [readRecordFieldsCode, Data.set] using hcopy
  | cons f fs ih =>
    have hf : f ∈ f :: fs := by simp
    have hfBase : f.base ≠ 31 := by
      exact fun he => (Nat.ne_of_gt (hBank f hf).2) (congrArg Fin.val he)
    obtain ⟨a, ha, haTarget, haMem, haFrame⟩ :=
      readRecordFieldCode_execBounded f x hfBase (hFit f hf) (hBound f hf)
    have hbases (g : RecordField) (hg : g ∈ fs) : a.regs g.base = x.regs g.base := by
      have h := (hBank g (List.mem_cons_of_mem _ hg)).2
      exact haFrame _ (fun he => (Nat.ne_of_gt h) (congrArg Fin.val he))
        (fun he => (show g.base.val ≠ f.target.val by have := (hBank f hf).1; omega)
          (congrArg Fin.val he))
    obtain ⟨hFresh, hRest⟩ := List.nodup_cons.mp hTargets
    obtain ⟨y, hy, hyMem, hyRead, hyFrame⟩ := ih a hRest
      (fun g hg => hBank g (List.mem_cons_of_mem _ hg))
      (fun g hg => hbases g hg ▸ hFit g (List.mem_cons_of_mem _ hg))
      (fun g hg => hbases g hg ▸ hBound g (List.mem_cons_of_mem _ hg))
    refine ⟨y, (ha.seq hy).mono (by simp; omega), hyMem.trans haMem, ?_, ?_⟩
    · intro g hg
      rcases List.mem_cons.mp hg with he | hg
      · subst g
        exact (hyFrame f.target
          (fun he => (Nat.ne_of_lt (hBank f hf).1) (congrArg Fin.val he)) hFresh).trans haTarget
      · simpa only [haMem, hbases g hg] using hyRead g hg
    · intro r hr hRead
      have hh : r ≠ f.target ∧ r ∉ fs.map RecordField.target := by
        simpa only [List.map_cons, List.mem_cons, not_or] using hRead
      exact (hyFrame _ hr hh.2).trans (haFrame _ hr hh.1)

private def rootRecordFields : List RecordField :=
  [⟨10, 109, 2⟩, ⟨11, 109, 1⟩, ⟨12, 108, 3⟩, ⟨13, 109, 3⟩,
    ⟨14, 104, 2⟩, ⟨16, 104, 1⟩, ⟨18, 108, 4⟩]

private def descendantRecordFields : List RecordField :=
  [⟨10, 109, 2⟩, ⟨11, 109, 1⟩, ⟨13, 109, 3⟩, ⟨14, 104, 2⟩,
    ⟨16, 104, 1⟩, ⟨19, 104, 5⟩]

private def recordFields (row : ℕ) : List RecordField :=
  if row = 0 then rootRecordFields else descendantRecordFields

private def directDescriptorRegisters : List (Fin 144) := [10, 11, 12, 13, 14, 15, 16, 17, 18]

private abbrev descriptorGroupWidth : Fin 144 := 15
private abbrev descriptorGroups : Fin 144 := 14
private abbrev descriptorOutputWidth : Fin 144 := 17
private abbrev descriptorOne : Fin 144 := 131
private abbrev descriptorCursor : Fin 144 := 30
private abbrev descriptorAddress : Fin 144 := 126
private abbrev descriptorSharedAddress : Fin 144 := 127

private def directDescriptorSizeCode (jStar count row : ℕ) : Code Basis.standard 144 :=
  .seq (.op (.const descriptorGroupWidth (lagrangeWidth jStar))) <|
  .seq (.op (.copy descriptorCursor descriptorAddress)) <|
  if row + 1 = count then .op (.copy descriptorOutputWidth descriptorGroups)
  else ram[descriptorOutputWidth ← descriptorGroups + descriptorGroups;
    descriptorOutputWidth ← descriptorOutputWidth - descriptorOne]

private def directDescriptorExpandArgs : Code Basis.standard 144 :=
  ram[descriptorShared ← descriptorSharedAddress; descriptorHigh ← #0;
    packedShared ← compactShared; bitsPerLetter ← inputLetterBits;
    inputLetters ← inputWidth; arrayBase ← descriptorSharedAddress]
where
  descriptorShared : Fin 144 := 12
  descriptorHigh : Fin 144 := 18
  packedShared : Fin 144 := 20
  compactShared : Fin 144 := 19
  bitsPerLetter : Fin 144 := 21
  inputLetterBits : Fin 144 := 16
  inputLetters : Fin 144 := 22
  inputWidth : Fin 144 := 10
  arrayBase : Fin 144 := 23

private abbrev directDescriptorExpandBank : Fin 10 → Fin 144 := fun i => Fin.castAdd 114 (Fin.natAdd 20 i)

private def directDescriptorSharedCode (row : ℕ) : Code Basis.standard 144 :=
  if row = 0 then .op (.copy 31 31)
  else .seq directDescriptorExpandArgs (expandRecordWordsCode.rename directDescriptorExpandBank)

/-- Input addresses in r104, r108, and r109 come from the selected component row.
r126 is the address of this descriptor, r127 the descendant's shared-letter buffer,
and r131 holds one. -/
def directRecordDescriptorRowCode (jStar count row : ℕ) : Code Basis.standard 144 :=
  .seq (readRecordFieldsCode (recordFields row)) <|
  .seq (directDescriptorSizeCode jStar count row) <|
  .seq (directDescriptorSharedCode row)
    (storeRegistersCode descriptorCursor descriptorOne directDescriptorRegisters)

def directRecordDescriptorRowTime (width row : ℕ) : ℕ :=
  if row = 0 then 46 else 55 + 7 * width

/-- Values obtained from the prepared component rows before changing the descriptor workspace. -/
structure DirectRecordRowSource (W L jStar count row : ℕ) (x : Data 144) : Prop where
  componentBound : x.regs 104 + 6 ≤ L
  headerBound : x.regs 109 + 5 ≤ L
  rootBound : row = 0 → x.regs 108 + 5 ≤ L
  wordFit : Fits W L
  groupFit : Fits W (lagrangeWidth jStar)
  outputFit : Fits W (x.mem (x.regs 104 + 2) + x.mem (x.regs 104 + 2))
  one : x.regs 131 = 1
  descriptorBound : x.regs 126 + 9 ≤ L
  compactFit : row ≠ 0 → Fits W (x.mem (x.regs 104 + 5))
  radixFit : row ≠ 0 → Fits W (2 ^ x.mem (x.regs 104 + 1))
  sharedBound : row ≠ 0 → x.regs 127 + x.mem (x.regs 109 + 2) ≤ L
  disjoint : row ≠ 0 → x.regs 126 + 9 ≤ x.regs 127

/-- The actual stored input width. -/
def directRecordSourceWidth (x : Data 144) : ℕ :=
  x.mem (x.regs 109 + 2)

/-- The number of active groups for the current record projection. -/
def directRecordSourceGroups (x : Data 144) : ℕ :=
  x.mem (x.regs 104 + 2)

/-- The row data, expressed in terms of the unchanged source cells. -/
def directRecordSourceWords (jStar count row : ℕ) (x : Data 144) : Fin 9 → ℕ :=
  directRecordDescriptorWords (directRecordSourceWidth x) (x.mem (x.regs 109 + 1))
    (if row = 0 then x.mem (x.regs 108 + 3) else x.regs 127) (x.mem (x.regs 109 + 3))
    (directRecordSourceGroups x) (lagrangeWidth jStar) (x.mem (x.regs 104 + 1))
    (directRecordProjectedWidth count row (directRecordSourceGroups x))
    (if row = 0 then x.mem (x.regs 108 + 4) else 0)


private theorem read_direct_record_source {W L jStar count row : ℕ} {x : Data 144}
    (h : DirectRecordRowSource W L jStar count row x) :
    ∃ y, ExecBounded W L (readRecordFieldsCode (recordFields row)) x y
        (if row = 0 then 22 else 19) ∧ y.mem = x.mem ∧
      y.regs 10 = directRecordSourceWidth x ∧ y.regs 11 = x.mem (x.regs 109 + 1) ∧
      y.regs 13 = x.mem (x.regs 109 + 3) ∧ y.regs 14 = directRecordSourceGroups x ∧
      y.regs 16 = x.mem (x.regs 104 + 1) ∧
      (row = 0 → y.regs 12 = x.mem (x.regs 108 + 3) ∧ y.regs 18 = x.mem (x.regs 108 + 4)) ∧
      (row ≠ 0 → y.regs 19 = x.mem (x.regs 104 + 5)) ∧
      ∀ r : Fin 144, 32 ≤ r.val → y.regs r = x.regs r := by
  have hTargets : ((recordFields row).map RecordField.target).Nodup := by
    by_cases hr : row = 0 <;> simp only [recordFields, hr, ite_true, ite_false] <;> decide
  have hBank : ∀ f ∈ recordFields row, f.target.val < 31 ∧ 31 < f.base.val := by
    by_cases hr : row = 0 <;> simp only [recordFields, hr, ite_true, ite_false] <;> decide
  have hBound : ∀ f ∈ recordFields row, x.regs f.base + f.offset < L := by
    have hc := h.componentBound
    have hh := h.headerBound
    intro f hf
    by_cases hroot : row = 0
    · have ha := h.rootBound hroot
      simp only [recordFields, hroot, ite_true, rootRecordFields, List.mem_cons, List.not_mem_nil,
        or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp <;> omega
    · simp only [recordFields, hroot, ite_false, descendantRecordFields, List.mem_cons, List.not_mem_nil,
        or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp <;> omega
  obtain ⟨y, hy, hym, hyr, hyf⟩ := readRecordFieldsCode_execBounded (recordFields row) x hTargets
    hBank (fun f hf => h.wordFit.of_le (hBound f hf).le) hBound
  have hf : ∀ r : Fin 144, 32 ≤ r.val → y.regs r = x.regs r := by
    intro r hr
    refine hyf _ (fun he => (show r.val ≠ 31 by omega) (congrArg Fin.val he)) ?_
    intro hR
    obtain ⟨f, hf, he⟩ := List.mem_map.mp hR
    have ht := (hBank f hf).1
    rw [he] at ht
    omega
  by_cases hroot : row = 0
  · have hr (f : RecordField) (hf : f ∈ rootRecordFields) :
        y.regs f.target = x.mem (x.regs f.base + f.offset) :=
      hyr f (by simpa only [recordFields, hroot, ite_true] using hf)
    refine ⟨y, ?_, hym, hr ⟨10, 109, 2⟩ (by decide), hr ⟨11, 109, 1⟩ (by decide),
      hr ⟨13, 109, 3⟩ (by decide), hr ⟨14, 104, 2⟩ (by decide), hr ⟨16, 104, 1⟩ (by decide),
      fun _ => ⟨hr ⟨12, 108, 3⟩ (by decide), hr ⟨18, 108, 4⟩ (by decide)⟩,
      fun hn => False.elim (hn hroot), hf⟩
    simpa only [recordFields, hroot, ite_true, rootRecordFields, List.length_cons, List.length_nil] using hy
  · have hr (f : RecordField) (hf : f ∈ descendantRecordFields) :
        y.regs f.target = x.mem (x.regs f.base + f.offset) :=
      hyr f (by simpa only [recordFields, hroot, ite_false] using hf)
    refine ⟨y, ?_, hym, hr ⟨10, 109, 2⟩ (by decide), hr ⟨11, 109, 1⟩ (by decide),
      hr ⟨13, 109, 3⟩ (by decide), hr ⟨14, 104, 2⟩ (by decide), hr ⟨16, 104, 1⟩ (by decide),
      fun hz => False.elim (hroot hz), fun _ => hr ⟨19, 104, 5⟩ (by decide), hf⟩
    simpa only [recordFields, hroot, ite_false, descendantRecordFields, List.length_cons, List.length_nil] using hy

private theorem direct_descriptor_size_execBounded {W L jStar count row : ℕ} {x : Data 144}
    (hone : x.regs 131 = 1) (hgroup : Fits W (lagrangeWidth jStar))
    (hout : Fits W (x.regs 14 + x.regs 14)) :
    ∃ y, ExecBounded W L (directDescriptorSizeCode jStar count row) x y 4 ∧ y.mem = x.mem ∧
      y.regs 15 = lagrangeWidth jStar ∧ y.regs 30 = x.regs 126 ∧
      y.regs 17 = directRecordProjectedWidth count row (x.regs 14) ∧
      ∀ r, r ≠ 15 → r ≠ 17 → r ≠ 30 → y.regs r = x.regs r := by
  have hf (k : ℕ) (hk : k ≤ x.regs 14 + x.regs 14) := hout.of_le hk
  have hOnly : IsRegOnlyCode (directDescriptorSizeCode jStar count row) := by
    by_cases h : row + 1 = count <;> simp only [directDescriptorSizeCode, h, ite_true, ite_false] <;> trivial
  have ⟨y, hy, hym, hg, hp, hw⟩ :
      ∃ y, ExecWithin W (directDescriptorSizeCode jStar count row) x y 4 ∧ y.mem = x.mem ∧
        y.regs 15 = lagrangeWidth jStar ∧ y.regs 30 = x.regs 126 ∧
        y.regs 17 = directRecordProjectedWidth count row (x.regs 14) := by
    by_cases h : row + 1 = count
    · unfold directDescriptorSizeCode directRecordProjectedWidth
      simp only [h, ite_true]
      wram_exec [hgroup]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · unfold directDescriptorSizeCode directRecordProjectedWidth
      simp only [h, ite_false]
      wram_exec (disch := first | assumption | (change Fits W (x.regs 14 + x.regs 14 - 1); exact hf _ (Nat.sub_le ..)))
        [hone, hout, hgroup]
      exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨y, ExecBounded.of_execWithin_regOnly hOnly hy, hym, hg, hp, hw, ?_⟩
  intro r h15 h17 h30
  apply hy.regs_eq
  unfold directDescriptorSizeCode
  split
  · simp only [Code.Preserves, Op.dest, ne_eq, Option.some.injEq]
    change (15 : Fin 144) ≠ r ∧ 30 ≠ r ∧ 17 ≠ r
    exact ⟨Ne.symm h15, Ne.symm h30, Ne.symm h17⟩
  · simp only [Code.Preserves, Op.dest, Op.bin, ne_eq, Option.some.injEq]
    change (15 : Fin 144) ≠ r ∧ 30 ≠ r ∧ 17 ≠ r ∧ 17 ≠ r
    exact ⟨Ne.symm h15, Ne.symm h30, Ne.symm h17, Ne.symm h17⟩

private theorem direct_descriptor_shared_root {W L : ℕ} (x : Data 144) :
    ExecBounded W L (directDescriptorSharedCode 0) x x 1 := by
  have h := ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := x) (d := 31) (s := 31)
  simpa [directDescriptorSharedCode, Data.set] using h

private theorem direct_descriptor_shared_descendant {W L row : ℕ} {x : Data 144}
    (hrow : row ≠ 0) (hcompact : Fits W (x.regs 19)) (hradix : Fits W (2 ^ x.regs 16))
    (hfit : Fits W (x.regs 127 + x.regs 10)) (hend : x.regs 127 + x.regs 10 ≤ L) :
    ∃ y, ExecBounded W L (directDescriptorSharedCode row) x y (13 + 7 * x.regs 10) ∧
      y.regs 12 = x.regs 127 ∧ y.regs 18 = 0 ∧
      (∀ i < x.regs 10, y.mem (x.regs 127 + i) = recordDigit (x.regs 19) (x.regs 16) i) ∧
      (∀ a, a < x.regs 127 ∨ x.regs 127 + x.regs 10 ≤ a → y.mem a = x.mem a) ∧
      ∀ r, (r.val < 20 ∨ 30 ≤ r.val) → r ≠ 12 → r ≠ 18 → y.regs r = x.regs r := by
  obtain ⟨a, ha, haMem, ha12, ha18, ha20, ha21, ha22, ha23⟩ :
      ∃ a, Exec W directDescriptorExpandArgs x a 6 ∧ a.mem = x.mem ∧
        a.regs 12 = x.regs 127 ∧ a.regs 18 = 0 ∧ a.regs 20 = x.regs 19 ∧
        a.regs 21 = x.regs 16 ∧ a.regs 22 = x.regs 10 ∧ a.regs 23 = x.regs 127 := by
    unfold directDescriptorExpandArgs
    wram_exec [fits_zero W]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨y, hy, hyWords, hyFrame, hyRegs⟩ := expand_record_words_execBounded directDescriptorExpandBank
    (by decide) ha20 ha21 ha22 ha23 hcompact hradix hfit hend
  have hyLow (r : Fin 144) (hr : r.val < 20 ∨ 30 ≤ r.val) : y.regs r = a.regs r := by
    apply hyRegs
    intro i he
    have hi := i.isLt
    have hh := congrArg Fin.val he
    change 20 + i.val = r.val at hh
    omega
  have haBounded : ExecBounded W L directDescriptorExpandArgs x a 6 :=
    ExecBounded.of_execWithin_regOnly (by decide) ha.within
  refine ⟨y, ?_, (hyLow 12 (by decide)).trans ha12, (hyLow 18 (by decide)).trans ha18, hyWords,
    fun k hk => (hyFrame k hk).trans (congrFun haMem k), ?_⟩
  · unfold directDescriptorSharedCode
    simp only [hrow, ite_false]
    exact (haBounded.seq hy).mono (by omega)
  · intro r hr h12 h18
    apply (hyLow r hr).trans
    apply ha.regs_eq
    have hout (i : Fin 144) (hi₀ : 20 ≤ i.val) (hi₁ : i.val < 30) : r ≠ i := by
      rintro rfl
      omega
    simp only [directDescriptorExpandArgs, Code.Preserves, Op.dest, ne_eq, Option.some.injEq]
    change (12 : Fin 144) ≠ r ∧ 18 ≠ r ∧ 20 ≠ r ∧ 21 ≠ r ∧ 22 ≠ r ∧ 23 ≠ r
    exact ⟨Ne.symm h12, Ne.symm h18, Ne.symm (hout 20 (by decide) (by decide)),
      Ne.symm (hout 21 (by decide) (by decide)), Ne.symm (hout 22 (by decide) (by decide)),
      Ne.symm (hout 23 (by decide) (by decide))⟩

private theorem store_direct_descriptor_words {W L base : ℕ} {x : Data 144}
    {words : Fin 9 → ℕ} (hbase : x.regs 30 = base) (hone : x.regs 131 = 1)
    (hFit : Fits W (base + 9)) (hBound : base + 9 ≤ L)
    (hWords : directDescriptorRegisters.map x.regs = List.ofFn words) :
    ∃ y, ExecBounded W L (storeRegistersCode descriptorCursor descriptorOne directDescriptorRegisters) x y 19 ∧
      Block.HoldsList base (List.ofFn words) y.mem ∧
      (∀ a, a < base ∨ base + 9 ≤ a → y.mem a = x.mem a) ∧
      ∀ r : Fin 144, r ≠ 30 → y.regs r = x.regs r := by
  have hF : Fits W (x.regs 30 + directDescriptorRegisters.length) := by rw [hbase]; exact hFit
  have hL : x.regs 30 + directDescriptorRegisters.length ≤ L := by rw [hbase]; exact hBound
  obtain ⟨y, hy, _, hyr, hyWords, hyMem⟩ :=
    storeRegistersCode_exec 30 131 directDescriptorRegisters x (by decide) hone (by decide) hF
  obtain ⟨z, hz⟩ := storeRegistersCode_execBounded 30 131 directDescriptorRegisters x (by decide) hone hF hL
  obtain ⟨rfl, _⟩ := hy.unique hz.toExec
  rw [hbase, hWords] at hyWords
  rw [hbase] at hyMem
  exact ⟨y, hz.within, hyWords, hyMem, hyr⟩

/-- Produce one wire-format descriptor and expand its compact descendant shared letters.
The two destination intervals are the complete memory write footprint. -/
theorem direct_record_descriptor_row_execBounded {W L jStar count row : ℕ} {x : Data 144}
    (h : DirectRecordRowSource W L jStar count row x) :
    ∃ y, ExecBounded W L (directRecordDescriptorRowCode jStar count row) x y
        (directRecordDescriptorRowTime (directRecordSourceWidth x) row) ∧
      Block.HoldsList (x.regs 126) (List.ofFn (directRecordSourceWords jStar count row x)) y.mem ∧
      (row ≠ 0 → ∀ i < directRecordSourceWidth x,
        y.mem (x.regs 127 + i) = recordDigit (x.mem (x.regs 104 + 5)) (x.mem (x.regs 104 + 1)) i) ∧
      (∀ a, OutsideWords (x.regs 126) 9 a →
        (row = 0 ∨ OutsideWords (x.regs 127) (directRecordSourceWidth x) a) → y.mem a = x.mem a) ∧
      ∀ r : Fin 144, 32 ≤ r.val → y.regs r = x.regs r := by
  obtain ⟨a, ha, haMem, ha10, ha11, ha13, ha14, ha16, haRoot, haCompact, haFrame⟩ :=
    read_direct_record_source h
  obtain ⟨b, hb, hbMem, hb15, hb30, hb17, hbFrame⟩ :=
    direct_descriptor_size_execBounded (jStar := jStar) (count := count) (row := row)
      ((haFrame 131 (by decide)).trans h.one) h.groupFit (ha14.symm ▸ h.outputFit)
  have hBA (r : Fin 144) (hr : 32 ≤ r.val) : b.regs r = x.regs r := by
    refine (hbFrame r ?_ ?_ ?_).trans (haFrame r hr)
    all_goals intro he; subst r; contradiction
  have hbDst := hb30.trans (haFrame 126 (by decide))
  have hbShared := hBA 127 (by decide)
  have hbOne := (hBA 131 (by decide)).trans h.one
  have hb10 := (hbFrame 10 (by decide) (by decide) (by decide)).trans ha10
  have hb11 := (hbFrame 11 (by decide) (by decide) (by decide)).trans ha11
  have hb13 := (hbFrame 13 (by decide) (by decide) (by decide)).trans ha13
  have hb14 := (hbFrame 14 (by decide) (by decide) (by decide)).trans ha14
  have hb16 := (hbFrame 16 (by decide) (by decide) (by decide)).trans ha16
  have hb17 := hb17.trans (congrArg (directRecordProjectedWidth count row) ha14)
  have hb19 (hr : row ≠ 0) :=
    (hbFrame 19 (by decide) (by decide) (by decide)).trans (haCompact hr)
  obtain ⟨c, hc, hc12, hc18, hcDigits, hcMem, hcFrame⟩ :
      ∃ c, ExecBounded W L (directDescriptorSharedCode row) b c
          (if row = 0 then 1 else 13 + 7 * directRecordSourceWidth x) ∧
        c.regs 12 = (if row = 0 then x.mem (x.regs 108 + 3) else x.regs 127) ∧
        c.regs 18 = (if row = 0 then x.mem (x.regs 108 + 4) else 0) ∧
        (row ≠ 0 → ∀ i < directRecordSourceWidth x,
          c.mem (x.regs 127 + i) = recordDigit (x.mem (x.regs 104 + 5)) (x.mem (x.regs 104 + 1)) i) ∧
        (∀ a, row = 0 ∨ OutsideWords (x.regs 127) (directRecordSourceWidth x) a → c.mem a = x.mem a) ∧
        ∀ r, (r.val < 20 ∨ 30 ≤ r.val) → r ≠ 12 → r ≠ 18 → c.regs r = b.regs r := by
    by_cases hr : row = 0
    · subst row
      obtain ⟨h12, h18⟩ := haRoot rfl
      exact ⟨b, direct_descriptor_shared_root b,
        (hbFrame 12 (by decide) (by decide) (by decide)).trans h12,
        (hbFrame 18 (by decide) (by decide) (by decide)).trans h18,
        fun hn => (hn rfl).elim, fun k _ => congrFun (hbMem.trans haMem) k, fun _ _ _ _ => rfl⟩
    · have hEnd : b.regs 127 + b.regs 10 ≤ L := by rw [hbShared, hb10]; exact h.sharedBound hr
      obtain ⟨c, hc, hc12, hc18, hcDigits, hcFrame, hcRegs⟩ :=
        direct_descriptor_shared_descendant (row := row) hr (by rw [hb19 hr]; exact h.compactFit hr)
          (by rw [hb16]; exact h.radixFit hr) (h.wordFit.of_le hEnd) hEnd
      simp only [hr, ite_false]
      rw [hbShared] at hc12
      rw [hbShared, hb10, hb16, hb19 hr] at hcDigits
      rw [hbShared, hb10] at hcFrame
      refine ⟨c, ?_, hc12, hc18, fun _ => hcDigits, ?_, hcRegs⟩
      · rwa [hb10] at hc
      · intro k hk
        exact (hcFrame k (hk.resolve_left id)).trans (congrFun (hbMem.trans haMem) k)
  have hcDst := (hcFrame 30 (by decide) (by decide) (by decide)).trans hbDst
  have hcOne := (hcFrame 131 (by decide) (by decide) (by decide)).trans hbOne
  have hc10 := (hcFrame 10 (by decide) (by decide) (by decide)).trans hb10
  have hc11 := (hcFrame 11 (by decide) (by decide) (by decide)).trans hb11
  have hc13 := (hcFrame 13 (by decide) (by decide) (by decide)).trans hb13
  have hc14 := (hcFrame 14 (by decide) (by decide) (by decide)).trans hb14
  have hc15 := (hcFrame 15 (by decide) (by decide) (by decide)).trans hb15
  have hc16 := (hcFrame 16 (by decide) (by decide) (by decide)).trans hb16
  have hc17 := (hcFrame 17 (by decide) (by decide) (by decide)).trans hb17
  have hw : directDescriptorRegisters.map c.regs = List.ofFn (directRecordSourceWords jStar count row x) := by
    simp only [directDescriptorRegisters, List.map_cons, List.map_nil, hc10, hc11, hc12, hc13, hc14,
      hc15, hc16, hc17, hc18, directRecordSourceWords, directRecordDescriptorWords]
    rfl
  obtain ⟨y, hy, hyWords, hyMem, hyr⟩ :=
    store_direct_descriptor_words hcDst hcOne (h.wordFit.of_le h.descriptorBound) h.descriptorBound hw
  refine ⟨y, (ha.seq (hb.seq (hc.seq hy))).mono ?_, hyWords, ?_, ?_, ?_⟩
  · by_cases hr : row = 0
    · simp only [directRecordDescriptorRowTime, hr, ite_true]
      omega
    · simp only [directRecordDescriptorRowTime, hr, ite_false]
      omega
  · intro hn i hi
    rw [hyMem _ (Or.inr ((h.disjoint hn).trans (Nat.le_add_right ..)))]
    exact hcDigits hn i hi
  · intro k hDesc hShared
    exact (hyMem k hDesc).trans (hcMem k hShared)
  · intro r hr
    refine (hyr r ?_).trans ((hcFrame r (Or.inr (by omega)) ?_ ?_).trans (hBA r hr))
    all_goals intro he; subst r; contradiction


/-- The runtime row sources read by the physical descriptor emitter. -/
def directRecordSourceState (H J jStar count row base : ℕ) (mem : ℕ → ℕ) : Data 144 :=
  ⟨fun r => if r = 104 then H + 6 * row
    else if r = 108 then prepComponentAncestryBase H J jStar count row
    else if r = 109 then prepComponentHeaderBase H count + 5 * row
    else if r = 126 then base + 9 * row
    else if r = 127 then directRecordSharedBase base J count row
    else if r = 131 then 1 else 0, mem⟩

/-- The data in one retained row necessary to run the word-array emitter. -/
structure DirectRecordSourceAt (W H J jStar count row : ℕ) (mem : ℕ → ℕ) : Prop where
  width : mem (prepComponentHeaderBase H count + 5 * row + 2) ≤ prepComponentGeometryWords J
  groups : mem (H + 6 * row + 2) + mem (H + 6 * row + 2) ≤ prepComponentGeometryWords J
  compact : row ≠ 0 → Fits W (mem (H + 6 * row + 5))
  radix : row ≠ 0 → Fits W (2 ^ mem (H + 6 * row + 1))

private abbrev descriptorTableBase : Fin 144 := 124
private abbrev descriptorAddressScratch : Fin 144 := 125
private abbrev descriptorStride : Fin 144 := 134

private def directDescriptorRowAddressesCode (count row : ℕ) : Code Basis.standard 144 :=
  ram[descriptorAddress ← #(9 * row); descriptorAddress ← descriptorTableBase + descriptorAddress;
    descriptorSharedAddress ← #row; descriptorSharedAddress ← descriptorSharedAddress * descriptorStride;
    descriptorAddressScratch ← #(9 * count); descriptorAddressScratch ← descriptorTableBase + descriptorAddressScratch;
    descriptorSharedAddress ← descriptorAddressScratch + descriptorSharedAddress]

private def directDescriptorSelectedRowCode (jStar count row : ℕ) : Code Basis.standard 144 :=
  .seq (prepComponentSelectRowCode row) <|
  .seq (directDescriptorRowAddressesCode count row) (directRecordDescriptorRowCode jStar count row)

/-- Write the first `done` descriptors, with a static schedule matching the ancestor sweep. -/
def directRecordDescriptorRowsCode (jStar count : ℕ) : ℕ → Code Basis.standard 144
  | 0 => .op (.copy 131 131)
  | done + 1 => .seq (directRecordDescriptorRowsCode jStar count done)
      (directDescriptorSelectedRowCode jStar count done)

private abbrev descriptorBufferA : Fin 144 := 122
private abbrev descriptorBufferB : Fin 144 := 123

private def directDescriptorBuffersCode (count : ℕ) : Code Basis.standard 144 :=
  ram[descriptorBufferA ← #count; descriptorBufferA ← descriptorBufferA * descriptorStride;
    descriptorBufferB ← #(9 * count); descriptorBufferB ← descriptorTableBase + descriptorBufferB;
    descriptorBufferA ← descriptorBufferB + descriptorBufferA;
    descriptorBufferB ← descriptorBufferA + descriptorStride]

/-- Build the descriptor and shared-letter table. r124 holds the descriptor table base
on entry. r122/r123 return the two record-buffer bases. -/
def directRecordDescriptorTableCode (jStar count : ℕ) : Code Basis.standard 144 :=
  .seq (directRecordDescriptorRowsCode jStar count count) (directDescriptorBuffersCode count)

/-- The size of each row's fixed setup and expanded shared-letter work. -/
def directRecordDescriptorTableTime (J count : ℕ) : ℕ :=
  7 + count * (73 + 7 * prepComponentGeometryWords J)

private theorem direct_record_shared_base_mono (base J count : ℕ) :
    Monotone (directRecordSharedBase base J count) := by
  intro i j hij
  unfold directRecordSharedBase
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hij) _

private theorem direct_record_shared_base_succ (base J count row : ℕ) :
    directRecordSharedBase base J count (row + 1) =
      directRecordSharedBase base J count row + prepComponentGeometryWords J := by
  simp only [directRecordSharedBase, Nat.add_mul, Nat.one_mul, Nat.add_assoc]

private theorem direct_descriptor_addresses_execBounded {W L J count row base : ℕ} {x : Data 144}
    (hr : row < count)
    (hBase : x.regs 124 = base) (hStride : x.regs 134 = prepComponentGeometryWords J)
    (hFit : Fits W (directRecordWorkspaceEnd base J count)) :
    ∃ y, ExecBounded W L (directDescriptorRowAddressesCode count row) x y 7 ∧
      y.regs 126 = base + 9 * row ∧ y.regs 127 = directRecordSharedBase base J count row ∧ y.mem = x.mem ∧
      ∀ r : Fin 144, r.val < 125 ∨ 128 ≤ r.val → y.regs r = x.regs r := by
  have hPos : 1 ≤ prepComponentGeometryWords J := Nat.one_le_two_pow
  have hRow := Nat.le_mul_of_pos_right row hPos
  have hDesc := Nat.mul_le_mul_left 9 hr.le
  have hShr := direct_record_shared_base_mono base J count (show row ≤ count + 2 by omega)
  unfold directRecordWorkspaceEnd at hFit
  unfold directRecordSharedBase at hShr
  have hSmall (v : ℕ) (hv : v ≤ directRecordSharedBase base J count (count + 2)) := hFit.of_le hv
  have ⟨y, hy, h126, h127, hMem⟩ :
      ∃ y, Exec W (directDescriptorRowAddressesCode count row) x y 7 ∧
        y.regs 126 = base + 9 * row ∧ y.regs 127 = directRecordSharedBase base J count row ∧
        y.mem = x.mem := by
    unfold directDescriptorRowAddressesCode
    wram_exec (disch := first | assumption | (apply hSmall; unfold directRecordSharedBase; omega))
      [hBase, hStride]
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨y, ExecBounded.of_execWithin_regOnly ?_ hy.within, h126, h127, hMem, ?_⟩
  · unfold directDescriptorRowAddressesCode
    trivial
  · intro r hr
    have hn (i : Fin 144) (hl : 125 ≤ i.val) (hh : i.val < 128) :
        some i ≠ some r := by
      intro he
      have he' := Option.some.inj he
      subst r
      omega
    apply hy.regs_eq
    exact ⟨hn 126 (by decide) (by decide), hn 126 (by decide) (by decide),
      hn 127 (by decide) (by decide), hn 127 (by decide) (by decide), hn 125 (by decide) (by decide),
      hn 125 (by decide) (by decide), hn 127 (by decide) (by decide)⟩

private theorem direct_descriptor_buffers_execBounded {W L J count base : ℕ} {x : Data 144}
    (hBase : x.regs 124 = base) (hStride : x.regs 134 = prepComponentGeometryWords J)
    (hFit : Fits W (directRecordWorkspaceEnd base J count)) :
    ∃ y, ExecBounded W L (directDescriptorBuffersCode count) x y 6 ∧ y.mem = x.mem ∧
      y.regs 122 = directRecordWorkspaceBuffer base J count false ∧
      y.regs 123 = directRecordWorkspaceBuffer base J count true ∧
      ∀ r : Fin 144, r ≠ 122 → r ≠ 123 → y.regs r = x.regs r := by
  have hPos : 1 ≤ prepComponentGeometryWords J := Nat.one_le_two_pow
  have hCount := Nat.le_mul_of_pos_right count hPos
  have hCap := direct_record_shared_base_mono base J count (show count + 1 ≤ count + 2 by omega)
  have hNext := direct_record_shared_base_succ base J count count
  have hFit' (v : ℕ) (hv : v ≤ directRecordWorkspaceEnd base J count) := hFit.of_le hv
  unfold directRecordWorkspaceEnd at hFit
  have ⟨y, hy, hMem, h122, h123⟩ :
      ∃ y, Exec W (directDescriptorBuffersCode count) x y 6 ∧ y.mem = x.mem ∧
        y.regs 122 = directRecordWorkspaceBuffer base J count false ∧
        y.regs 123 = directRecordWorkspaceBuffer base J count true := by
    unfold directDescriptorBuffersCode
    wram_exec (disch := first | assumption | (apply hFit'; unfold directRecordWorkspaceEnd directRecordSharedBase at *; omega))
      [hBase, hStride]
    refine ⟨rfl, rfl, ?_⟩
    change directRecordSharedBase base J count count + prepComponentGeometryWords J =
      directRecordSharedBase base J count (count + 1)
    exact hNext.symm
  refine ⟨y, ExecBounded.of_execWithin_regOnly ?_ hy.within, hMem, h122, h123, ?_⟩
  · unfold directDescriptorBuffersCode
    trivial
  · intro r ha hb
    apply hy.regs_eq
    have ha' : some (122 : Fin 144) ≠ some r := fun h => ha (Option.some.inj h).symm
    have hb' : some (123 : Fin 144) ≠ some r := fun h => hb (Option.some.inj h).symm
    exact ⟨ha', ha', hb', hb', ha', hb'⟩

private theorem direct_descriptor_component_bounds {H J jStar count row : ℕ} (hr : row < count)
    (hJ : 3 ≤ J) :
    H + 6 * row + 6 ≤ prepComponentModuliBase H J jStar count ∧
      prepComponentHeaderBase H count + 5 * row + 5 ≤ prepComponentModuliBase H J jStar count ∧
      (row = 0 → prepComponentAncestryBase H J jStar count row + 5 ≤ prepComponentModuliBase H J jStar count) := by
  have hRoot := directComponentRootMasks_le_next (H := H) (jStar := jStar) (count := count) hJ
  have hPath : prepComponentPathBase H count ≤ prepComponentModuliBase H J jStar count := Nat.le_add_right ..
  have h01 : prepComponentCandidateBase H J jStar count 1 ≤ prepComponentModuliBase H J jStar count :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : 1 ≤ count)) _
  unfold prepComponentPathBase at hPath
  refine ⟨by omega, ?_, ?_⟩
  · unfold prepComponentHeaderBase
    omega
  · intro hrow
    subst row
    exact hRoot.trans h01

/-- The table row reads the width, mask, and position base from the geometry header,
and reads the group count and input letter width from the component digit row. -/
theorem direct_record_source_words_at (H J jStar count row base : ℕ) (m : ℕ → ℕ) :
    directRecordSourceWords jStar count row (directRecordSourceState H J jStar count row base m) =
      directRecordDescriptorWords (m (prepComponentHeaderBase H count + 5 * row + 2))
        (m (prepComponentHeaderBase H count + 5 * row + 1))
        (if row = 0 then m (prepComponentAncestryBase H J jStar count row + 3)
          else directRecordSharedBase base J count row)
        (m (prepComponentHeaderBase H count + 5 * row + 3)) (m (H + 6 * row + 2)) (lagrangeWidth jStar)
        (m (H + 6 * row + 1)) (directRecordProjectedWidth count row (m (H + 6 * row + 2)))
        (if row = 0 then m (prepComponentAncestryBase H J jStar count row + 4) else 0) := rfl

private theorem direct_record_source_fields_frame {H J jStar count row base : ℕ}
    {m m' : ℕ → ℕ} (hr : row < count) (hJ : 3 ≤ J)
    (hframe : ∀ k < prepComponentModuliBase H J jStar count, m' k = m k) :
    directRecordSourceWords jStar count row (directRecordSourceState H J jStar count row base m') =
      directRecordSourceWords jStar count row (directRecordSourceState H J jStar count row base m) := by
  obtain ⟨hc, hh, ha⟩ := direct_descriptor_component_bounds (H := H) (jStar := jStar) hr hJ
  have hC (p : ℕ) (hp : p < 6) : m' (H + 6 * row + p) = m (H + 6 * row + p) :=
    hframe _ (by omega)
  have hH (p : ℕ) (hp : p < 5) : m' (prepComponentHeaderBase H count + 5 * row + p) =
      m (prepComponentHeaderBase H count + 5 * row + p) :=
    hframe _ (by omega)
  rw [direct_record_source_words_at, direct_record_source_words_at, hC 1 (by decide), hC 2 (by decide),
    hH 1 (by decide), hH 2 (by decide), hH 3 (by decide)]
  by_cases h : row = 0
  · have ha' := ha h
    simp only [h, ite_true]
    subst row
    rw [hframe _ (by omega : prepComponentAncestryBase H J jStar count 0 + 3 < _),
      hframe _ (by omega : prepComponentAncestryBase H J jStar count 0 + 4 < _)]
  · simp only [h, ite_false]

private theorem DirectRecordSourceAt.frame {W H J jStar count row : ℕ} {m m' : ℕ → ℕ}
    (h : DirectRecordSourceAt W H J jStar count row m) (hr : row < count) (hJ : 3 ≤ J)
    (hframe : ∀ k < prepComponentModuliBase H J jStar count, m' k = m k) :
    DirectRecordSourceAt W H J jStar count row m' := by
  obtain ⟨hc, hh, _⟩ := direct_descriptor_component_bounds (H := H) (jStar := jStar) hr hJ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hframe _ (by omega)]
    exact h.width
  · rw [hframe _ (by omega)]
    exact h.groups
  · intro hrow
    rw [hframe _ (by omega)]
    exact h.compact hrow
  · intro hrow
    rw [hframe _ (by omega)]
    exact h.radix hrow


private theorem direct_record_layout_frame {H J jStar count slot : ℕ} {x y : Data 144}
    (h : PrepComponentLayoutRegisters H J jStar count slot x)
    (hf : ∀ r : Fin 144, 128 ≤ r.val → y.regs r = x.regs r) :
    PrepComponentLayoutRegisters H J jStar count slot y :=
  ⟨(hf _ (by decide)).trans h.base, (hf _ (by decide)).trans h.stage,
    (hf _ (by decide)).trans h.index, (hf _ (by decide)).trans h.one,
    (hf _ (by decide)).trans h.preorderWords, (hf _ (by decide)).trans h.stackWords,
    (hf _ (by decide)).trans h.geometryWords, (hf _ (by decide)).trans h.stride,
    (hf _ (by decide)).trans h.pathBase, (hf _ (by decide)).trans h.headerBase,
    (hf _ (by decide)).trans h.descriptorBase, (hf _ (by decide)).trans h.moduliBase,
    (hf _ (by decide)).trans h.scalarBase⟩

/-- The materialized row, preserving the source memory view and the descendant's shared letters. -/
structure DirectRecordDescriptorAt (H J jStar count row base : ℕ) (origin mem : ℕ → ℕ) : Prop where
  words : Block.HoldsList (base + 9 * row)
    (List.ofFn (directRecordSourceWords jStar count row
      (directRecordSourceState H J jStar count row base origin))) mem
  digits : row ≠ 0 → ∀ i < origin (prepComponentHeaderBase H count + 5 * row + 2),
    mem (directRecordSharedBase base J count row + i) =
      recordDigit (origin (H + 6 * row + 5)) (origin (H + 6 * row + 1)) i

private theorem direct_descriptor_selected_row_execBounded
    {W L H J jStar count slot row base : ℕ} {x : Data 144}
    (hLayout : PrepComponentLayoutRegisters H J jStar count slot x) (hBase : x.regs 124 = base)
    (hrow : row < count) (hJ : 3 ≤ J) (hj : jStar ≤ J)
    (hSource : DirectRecordSourceAt W H J jStar count row x.mem)
    (hBefore : prepComponentModuliBase H J jStar count ≤ base)
    (hFit : Fits W L) (hEnd : directRecordWorkspaceEnd base J count ≤ L) :
    ∃ y, ExecBounded W L (directDescriptorSelectedRowCode jStar count row) x y
        (73 + 7 * prepComponentGeometryWords J) ∧
      DirectRecordDescriptorAt H J jStar count row base x.mem y.mem ∧
      (∀ a, OutsideWords (base + 9 * row) 9 a →
        OutsideWords (directRecordSharedBase base J count row) (prepComponentGeometryWords J) a →
        y.mem a = x.mem a) ∧
      ∀ r : Fin 144, r = 124 ∨ 128 ≤ r.val → y.regs r = x.regs r := by
  have hSmall (v : ℕ) (hv : v ≤ directRecordWorkspaceEnd base J count) : Fits W v :=
    hFit.of_le (hv.trans hEnd)
  have hSharedEnd : directRecordSharedBase base J count row + prepComponentGeometryWords J ≤
      directRecordWorkspaceEnd base J count := by
    rw [← direct_record_shared_base_succ]
    exact direct_record_shared_base_mono _ _ _ (by omega)
  have hDescEnd : base + 9 * row + 9 ≤ directRecordSharedBase base J count row := by
    unfold directRecordSharedBase
    omega
  have hBaseEnd : base ≤ directRecordWorkspaceEnd base J count := by
    unfold directRecordWorkspaceEnd directRecordSharedBase
    omega
  have hModEnd := hBefore.trans hBaseEnd
  obtain ⟨a, ha, haRow, haMem⟩ :=
    prep_component_select_row_code_execWithin hLayout hrow (hSmall _ hModEnd)
  have haBounded : ExecBounded W L (prepComponentSelectRowCode row) x a 11 :=
    ExecBounded.of_execWithin_regOnly (by unfold prepComponentSelectRowCode; trivial) ha
  have haStable (r : Fin 144) (hr : r = 124 ∨ 128 ≤ r.val) : a.regs r = x.regs r := by
    apply ha.regs_eq
    have hs : ∀ (i : Fin 144), 104 ≤ i.val → i.val < 110 → some i ≠ some r := by
      intro i hl hh he
      have h := Option.some.inj he
      subst r
      rcases hr with rfl | hr <;> omega
    exact ⟨hs 104 (by decide) (by decide), hs 104 (by decide) (by decide),
      hs 105 (by decide) (by decide), hs 105 (by decide) (by decide),
      hs 105 (by decide) (by decide), hs 106 (by decide) (by decide),
      hs 106 (by decide) (by decide), hs 107 (by decide) (by decide),
      hs 108 (by decide) (by decide), hs 109 (by decide) (by decide),
      hs 109 (by decide) (by decide)⟩
  obtain ⟨b, hb, hbDesc, hbShared, hbMem, hbFrame⟩ := direct_descriptor_addresses_execBounded hrow
    ((haStable 124 (Or.inl rfl)).trans hBase)
    ((haStable 134 (Or.inr (by decide))).trans hLayout.geometryWords) (hSmall _ le_rfl)
  have hMem := hbMem.trans haMem
  have h104 := (hbFrame 104 (Or.inl (by decide))).trans haRow.component
  have h108 := (hbFrame 108 (Or.inl (by decide))).trans haRow.ancestry
  have h109 := (hbFrame 109 (Or.inl (by decide))).trans haRow.header
  have h131 := (hbFrame 131 (Or.inr (by decide))).trans
    ((haStable 131 (Or.inr (by decide))).trans hLayout.one)
  have hWidth : directRecordSourceWidth b = x.mem (prepComponentHeaderBase H count + 5 * row + 2) := by
    simp only [directRecordSourceWidth, h109, hMem]
  have hWords : directRecordSourceWords jStar count row b =
      directRecordSourceWords jStar count row (directRecordSourceState H J jStar count row base x.mem) := by
    rw [direct_record_source_words_at]
    simp only [directRecordSourceWords, directRecordSourceWidth, directRecordSourceGroups, h104, h108,
      h109, hbShared, hMem]
  obtain ⟨hComponent, hHeader, hRoot⟩ := direct_descriptor_component_bounds (H := H) (jStar := jStar) hrow hJ
  have hLimit := hModEnd.trans hEnd
  have hStrideEnd := (Nat.le_add_left _ _).trans (hSharedEnd.trans hEnd)
  have hGroupWidth : lagrangeWidth jStar ≤ prepComponentGeometryWords J := by
    unfold lagrangeWidth prepComponentGeometryWords
    exact (Nat.sub_le ..).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hInput : DirectRecordRowSource W L jStar count row b := by
    refine ⟨?_, ?_, ?_, hFit, hFit.of_le (hGroupWidth.trans hStrideEnd), ?_, h131, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h104]
      exact hComponent.trans hLimit
    · rw [h109]
      exact hHeader.trans hLimit
    · intro hr
      rw [h108]
      exact (hRoot hr).trans hLimit
    · rw [h104, hMem]
      exact hFit.of_le (hSource.groups.trans hStrideEnd)
    · rw [hbDesc]
      exact hDescEnd.trans ((Nat.le_add_right ..).trans (hSharedEnd.trans hEnd))
    · intro hr
      rw [h104, hMem]
      exact hSource.compact hr
    · intro hr
      rw [h104, hMem]
      exact hSource.radix hr
    · intro _
      rw [hbShared]
      change _ + directRecordSourceWidth b ≤ L
      rw [hWidth]
      exact (Nat.add_le_add_left hSource.width _).trans (hSharedEnd.trans hEnd)
    · intro _
      rw [hbDesc, hbShared]
      exact hDescEnd
  obtain ⟨y, hy, hyWords, hyDigits, hyMem, hyFrame⟩ := direct_record_descriptor_row_execBounded hInput
  refine ⟨y, (haBounded.seq (hb.seq hy)).mono ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hWidth]
    have hw := hSource.width
    have hPos : 1 ≤ prepComponentGeometryWords J := Nat.one_le_two_pow
    by_cases hr : row = 0
    · simp only [directRecordDescriptorRowTime, hr, ite_true]
      omega
    · simp only [directRecordDescriptorRowTime, hr, ite_false]
      omega
  · simpa only [hbDesc, hWords] using hyWords
  · simpa only [hbShared, hWidth, h104, hMem] using hyDigits
  · intro p hDesc hShared
    rw [← hMem]
    apply hyMem p (hbDesc.symm ▸ hDesc)
    right
    rw [hbShared, hWidth]
    exact hShared.imp_right fun hp => (Nat.add_le_add_left hSource.width _).trans hp
  · intro r hr
    have hyHr : 32 ≤ r.val := by rcases hr with rfl | hr <;> omega
    have hbHr : r.val < 125 ∨ 128 ≤ r.val := by rcases hr with rfl | hr <;> omega
    exact (hyFrame r hyHr).trans ((hbFrame r hbHr).trans (haStable r hr))


private theorem DirectRecordDescriptorAt.frame_source {H J jStar count row base : ℕ}
    {m m' dest : ℕ → ℕ} (h : DirectRecordDescriptorAt H J jStar count row base m' dest)
    (hr : row < count) (hJ : 3 ≤ J) (hf : ∀ p < prepComponentModuliBase H J jStar count, m' p = m p) :
    DirectRecordDescriptorAt H J jStar count row base m dest := by
  obtain ⟨hC, hH, _⟩ := direct_descriptor_component_bounds (H := H) (jStar := jStar) hr hJ
  have hWords := direct_record_source_fields_frame (base := base) hr hJ hf
  refine ⟨hWords ▸ h.words, ?_⟩
  intro hrow
  have hh := h.digits hrow
  rw [hf _ (by omega : prepComponentHeaderBase H count + 5 * row + 2 < _),
    hf _ (by omega : H + 6 * row + 5 < _), hf _ (by omega : H + 6 * row + 1 < _)] at hh
  exact hh

private theorem DirectRecordDescriptorAt.frame_dest {W H J jStar count row base : ℕ}
    {m dest dest' : ℕ → ℕ}
    (h : DirectRecordDescriptorAt H J jStar count row base m dest)
    (hSource : DirectRecordSourceAt W H J jStar count row m)
    (hDesc : ∀ p, base + 9 * row ≤ p → p < base + 9 * row + 9 → dest' p = dest p)
    (hDigits : ∀ p, directRecordSharedBase base J count row ≤ p →
      p < directRecordSharedBase base J count row + prepComponentGeometryWords J → dest' p = dest p) :
    DirectRecordDescriptorAt H J jStar count row base m dest' := by
  refine ⟨h.words.frame ?_, ?_⟩
  · simpa only [List.length_ofFn] using hDesc
  · intro hr i hi
    rw [hDigits _ (Nat.le_add_right ..) (Nat.add_lt_add_left (hi.trans_le hSource.width) _)]
    exact h.digits hr i hi

private theorem direct_descriptor_rows_execBounded
    {W L H J jStar count slot done base : ℕ} {x : Data 144}
    (hLayout : PrepComponentLayoutRegisters H J jStar count slot x) (hBase : x.regs 124 = base)
    (hDone : done ≤ count) (hJ : 3 ≤ J) (hj : jStar ≤ J)
    (hSource : ∀ row < count, DirectRecordSourceAt W H J jStar count row x.mem)
    (hBefore : prepComponentModuliBase H J jStar count ≤ base)
    (hFit : Fits W L) (hEnd : directRecordWorkspaceEnd base J count ≤ L) :
    ∃ y, ExecBounded W L (directRecordDescriptorRowsCode jStar count done) x y
        (1 + done * (73 + 7 * prepComponentGeometryWords J)) ∧
      (∀ row < done, DirectRecordDescriptorAt H J jStar count row base x.mem y.mem) ∧
      (∀ p, p < base ∨ directRecordSharedBase base J count count ≤ p → y.mem p = x.mem p) ∧
      ∀ r : Fin 144, r = 124 ∨ 128 ≤ r.val → y.regs r = x.regs r := by
  induction done with
  | zero =>
    refine ⟨x, ?_, by simp, fun _ _ => rfl, fun _ _ => rfl⟩
    have hc := ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := x) (s := 131) (d := 131)
    simpa [directRecordDescriptorRowsCode, Data.set] using hc
  | succ row ih =>
    have hr : row < count := hDone
    obtain ⟨a, ha, haRows, haMem, haFrame⟩ := ih hr.le
    have haPrefix (p : ℕ) (hp : p < prepComponentModuliBase H J jStar count) : a.mem p = x.mem p :=
      haMem p (Or.inl (hp.trans_le hBefore))
    have haLayout := direct_record_layout_frame hLayout (fun r h => haFrame r (Or.inr h))
    have haBase := (haFrame 124 (Or.inl rfl)).trans hBase
    have haSource := (hSource row hr).frame hr hJ haPrefix
    obtain ⟨y, hy, hyRow, hyMem, hyFrame⟩ :=
      direct_descriptor_selected_row_execBounded haLayout haBase hr hJ hj haSource hBefore hFit hEnd
    have hDescShared (k : ℕ) (hk : k < count) (i : ℕ) :
        base + 9 * k + 9 ≤ directRecordSharedBase base J count i := by
      unfold directRecordSharedBase
      omega
    have hSharedEnd (i j : ℕ) (hij : i < j) :
        directRecordSharedBase base J count i + prepComponentGeometryWords J ≤
          directRecordSharedBase base J count j := by
      rw [← direct_record_shared_base_succ]
      exact direct_record_shared_base_mono _ _ _ hij
    refine ⟨y, (ha.seq hy).mono (by rw [Nat.succ_mul row]; omega), ?_, ?_,
      fun r hr => (hyFrame r hr).trans (haFrame r hr)⟩
    · intro i hi
      by_cases hi' : i = row
      · subst i
        exact hyRow.frame_source hr hJ haPrefix
      · have hiR : i < row := by omega
        apply (haRows i hiR).frame_dest (hSource i (hiR.trans hr))
        · intro p hp hp'
          exact hyMem p (Or.inl (by omega))
            (Or.inl (hp'.trans_le (hDescShared i (hiR.trans hr) row)))
        · intro p hp hp'
          exact hyMem p (Or.inr ((hDescShared row hr i).trans hp))
            (Or.inl (hp'.trans_le (hSharedEnd i row hiR)))
    · intro p hp
      refine (hyMem p ?_ ?_).trans (haMem p hp)
      · rcases hp with hp | hp
        · exact Or.inl (hp.trans_le (Nat.le_add_right ..))
        · exact Or.inr ((hDescShared row hr count).trans hp)
      · rcases hp with hp | hp
        · exact Or.inl (hp.trans_le (by unfold directRecordSharedBase; omega))
        · exact Or.inr ((hSharedEnd row count hr).trans hp)

/-- The prepared descriptor table, its two disjoint scratch pointers, and the memory frame. -/
structure DirectRecordDescriptorTableAt (H J jStar count base : ℕ) (x y : Data 144) : Prop where
  descriptors : ∀ row < count, DirectRecordDescriptorAt H J jStar count row base x.mem y.mem
  baseAddress : y.regs 124 = base
  bufferA : y.regs 122 = directRecordWorkspaceBuffer base J count false
  bufferB : y.regs 123 = directRecordWorkspaceBuffer base J count true
  memory : ∀ p, p < base ∨ directRecordSharedBase base J count count ≤ p → y.mem p = x.mem p
  registers : ∀ r : Fin 144, 128 ≤ r.val → y.regs r = x.regs r

/-- Starting from the retained component layout, build the direct record descriptor table
at the chosen runtime base and return the alternating-buffer addresses. -/
theorem direct_record_descriptor_table_execBounded
    {W L H J jStar count slot base : ℕ} {x : Data 144}
    (hLayout : PrepComponentLayoutRegisters H J jStar count slot x) (hBase : x.regs 124 = base)
    (hJ : 3 ≤ J) (hj : jStar ≤ J)
    (hSource : ∀ row < count, DirectRecordSourceAt W H J jStar count row x.mem)
    (hBefore : prepComponentModuliBase H J jStar count ≤ base)
    (hFit : Fits W L) (hEnd : directRecordWorkspaceEnd base J count ≤ L) :
    ∃ y, ExecBounded W L (directRecordDescriptorTableCode jStar count) x y
        (directRecordDescriptorTableTime J count) ∧
      DirectRecordDescriptorTableAt H J jStar count base x y := by
  obtain ⟨a, ha, haRows, haMem, haFrame⟩ :=
    direct_descriptor_rows_execBounded hLayout hBase le_rfl hJ hj hSource hBefore hFit hEnd
  have hb := (haFrame 124 (Or.inl rfl)).trans hBase
  have hs := (haFrame 134 (Or.inr (by decide))).trans hLayout.geometryWords
  obtain ⟨y, hy, hyMem, hyA, hyB, hyFrame⟩ := direct_descriptor_buffers_execBounded hb hs (hFit.of_le hEnd)
  refine ⟨y, (ha.seq hy).mono (by unfold directRecordDescriptorTableTime; omega), ⟨?_,
    (hyFrame 124 (by decide) (by decide)).trans hb, hyA, hyB, ?_, ?_⟩⟩
  · intro row hr
    rw [hyMem]
    exact haRows row hr
  · intro p hp
    rw [hyMem]
    exact haMem p hp
  · intro r hr
    refine (hyFrame r ?_ ?_).trans (haFrame _ (Or.inr hr))
    all_goals intro he; subst r; contradiction


/-- The descriptor sweep leaves the accepted-component flag in decoder register 94. -/
theorem direct_record_descriptor_table_preserves_validity (jStar count : ℕ) :
    (directRecordDescriptorTableCode jStar count).Preserves 94 := by
  have hRows (done : ℕ) : (directRecordDescriptorRowsCode jStar count done).Preserves 94 := by
    induction done with
    | zero => exact of_decide_eq_true rfl
    | succ row ih =>
      refine ⟨ih, ?_⟩
      have hSelect : (prepComponentSelectRowCode row).Preserves 94 := by
        unfold prepComponentSelectRowCode
        exact of_decide_eq_true rfl
      have hAddresses : (directDescriptorRowAddressesCode count row).Preserves 94 := by
        unfold directDescriptorRowAddressesCode
        exact of_decide_eq_true rfl
      have hRead : (readRecordFieldsCode (recordFields row)).Preserves 94 := by
        unfold recordFields
        split <;> decide
      have hSize : (directDescriptorSizeCode jStar count row).Preserves 94 := by
        by_cases h : row + 1 = count <;> simp only [directDescriptorSizeCode, h, ite_true, ite_false] <;>
          exact of_decide_eq_true rfl
      have hShared : (directDescriptorSharedCode row).Preserves 94 := by
        unfold directDescriptorSharedCode
        split <;> decide
      exact ⟨hSelect, hAddresses, hRead, hSize, hShared, by decide⟩
  refine ⟨hRows count, ?_⟩
  unfold directDescriptorBuffersCode
  exact of_decide_eq_true rfl

end DesignPIR.Lib.RTreeTime
