import DesignPIR.Lib.SummariesAlt.FieldSelectorProducts
import DesignPIR.Lib.Summaries.BoundedPathStack
import DesignPIR.Lib.SummariesAlt.PascalTable
import DesignPIR.Lib.SummariesAlt.SparseMaskRows
import DesignPIR.Lib.TreeServers.Binomial

/-! Prepare the descriptors and rank grids of a field selector product. -/

namespace DesignPIR.Lib.SummariesAlt

open Cslib.WordRAM DesignPIR.Lib.Tables DesignPIR.Lib.TreeClient TreeServers RamKit Finset

/-- One read-only factor row in the size-then-colex dictionary at its support cap. -/
structure SelectorFactor (N j : ℕ) where
  base : ℕ
  cap : ℕ
  coefficients : Fin (maskLength N cap) → StageField j

/-- Factor metadata in traversal order, with two words per factor. -/
def selectorFactorWords {N j : ℕ} (factors : List (SelectorFactor N j)) : List ℕ :=
  factors.flatMap fun f => [f.base, f.cap]

private abbrev ambient : Fin 53 := 29
private abbrev scratchBase : Fin 53 := 30
private abbrev descriptor : Fin 53 := 31
private abbrev factorPtr : Fin 53 := 32
private abbrev factorEnd : Fin 53 := 33
private abbrev leftBase : Fin 53 := 34
private abbrev leftCap : Fin 53 := 35
private abbrev leftSize : Fin 53 := 36
private abbrev frontier : Fin 53 := 37
private abbrev finalCap : Fin 53 := 38
private abbrev one : Fin 53 := 39
private abbrev rightBase : Fin 53 := 40
private abbrev rightCap : Fin 53 := 41
private abbrev outCap : Fin 53 := 42
private abbrev rightSize : Fin 53 := 43
private abbrev outSize : Fin 53 := 44
private abbrev pascalStride : Fin 53 := 45
private abbrev leftDict : Fin 53 := 46
private abbrev rightDict : Fin 53 := 47
private abbrev colexScratch : Fin 53 := 48
private abbrev leftStride : Fin 53 := 49
private abbrev rightStride : Fin 53 := 50
private abbrev outBase : Fin 53 := 51
private abbrev work : Fin 53 := 52

private def prepReadFactor : Code Basis.standard 53 :=
  ram[
    rightBase ← *factorPtr; factorPtr ← factorPtr + one;
    rightCap ← *factorPtr; factorPtr ← factorPtr + one;
    if factorPtr < factorEnd then [outCap ← leftCap + rightCap] else [outCap ← finalCap]
  ]

private def chooseRightBank : Fin 8 → Fin 53 := ![29, 41, 43, 3, 4, 5, 6, 7]
private def chooseOutBank : Fin 8 → Fin 53 := ![29, 42, 44, 3, 4, 5, 6, 7]

private def prepStageAddresses : Code Basis.standard 53 :=
  ram[
    pascalStride ← outCap + one; leftStride ← leftCap + one; rightStride ← rightCap + one;
    work ← ambient + one; work ← work * pascalStride; leftDict ← scratchBase + work;
    work ← leftSize * leftStride; rightDict ← leftDict + work;
    work ← rightSize * rightStride; colexScratch ← rightDict + work;
    work ← leftSize * rightSize; outBase ← frontier + work
  ]

private def prepPascalBank : Fin 12 → Fin 53 := ![0, 1, 2, 3, 29, 30, 45, 7, 8, 9, 10, 11]

private def prepLeftSparseBank : Fin 21 → Fin 53 :=
  ![48, 1, 29, 3, 4, 5, 6, 7, 8, 9, 46, 49, 36, 13, 14, 15, 16, 17, 18, 19, 20]

private def prepRightSparseBank : Fin 21 → Fin 53 :=
  ![48, 1, 29, 3, 4, 5, 6, 7, 8, 9, 47, 50, 43, 13, 14, 15, 16, 17, 18, 19, 20]

private def prepGridBank : Fin 29 → Fin 53 :=
  ![0, 1, 2, 3, 29, 30, 45, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
    46, 47, 49, 50, 36, 43, 37, 25, 26, 27, 28]

private def prepStageGrid : Code Basis.standard 53 :=
  .seq (pascalTableCode.rename prepPascalBank) <|
    .seq (sparseMaskRowsCode.rename prepLeftSparseBank) <|
    .seq (sparseMaskRowsCode.rename prepRightSparseBank) <|
    unionRankGridCode.rename prepGridBank

private def prepDescriptorRegs : List (Fin 53) :=
  [leftSize, rightSize, outSize, leftBase, rightBase, frontier, outBase]

private def prepWriteDescriptor : Code Basis.standard 53 :=
  DesignPIR.Lib.Summaries.storeRegistersCode descriptor one prepDescriptorRegs

private def prepNextStage : Code Basis.standard 53 :=
  ram[
    leftBase ← outBase; leftCap ← outCap; leftSize ← outSize; frontier ← outBase + outSize
  ]

private def selectorProductPrepStep : Code Basis.standard 53 :=
  .seq prepReadFactor <|
    .seq (chooseSumCode.rename chooseRightBank) <|
    .seq (chooseSumCode.rename chooseOutBank) <|
    .seq prepStageAddresses <|
    .seq prepStageGrid <|
    .seq prepWriteDescriptor prepNextStage

/-- Prepare a field selector product from pairs `[bBase,bCap]`. Registers 29–38 hold the
ambient size, shared scratch base, descriptor cursor, factor cursor, factor end, initial
left base, left cap, left length, persistent allocation frontier, and final cap. The
final row base, cap and length are returned in registers 34–36. -/
def selectorProductPrepCode : Code Basis.standard 53 :=
  .seq (.op (.const one 1)) (.loop (.lt factorPtr factorEnd) selectorProductPrepStep)

/-- Shared space for Pascal coefficients, both sparse dictionaries and the colex work array. -/
def selectorPrepScratchSpace (N aCap bCap cCap : ℕ) : ℕ :=
  pascalTableSpace N cCap + sparseMaskRowsSpace N aCap + sparseMaskRowsSpace N bCap + (N + 2)

private theorem maskLength_pos (N cap : ℕ) : 0 < maskLength N cap := by
  have h : N.choose 0 ≤ maskLength N cap :=
    Finset.single_le_sum (f := N.choose) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  change 1 ≤ maskLength N cap
  simpa only [Nat.choose_zero_right] using h

private theorem union_card_le {N aCap bCap cCap : ℕ} (hc : min N (aCap + bCap) ≤ cCap)
    (u : Fin (maskLength N aCap)) (v : Fin (maskLength N bCap)) :
    (sparseMaskDictionary N aCap u ∪ sparseMaskDictionary N bCap v).card ≤ cCap := by
  apply le_trans _ hc
  apply le_min
  · simpa using card_le_univ (sparseMaskDictionary N aCap u ∪ sparseMaskDictionary N bCap v)
  · exact (card_union_le _ _).trans (Nat.add_le_add
      (sparseMaskDictionary_card_le N aCap u) (sparseMaskDictionary_card_le N bCap v))

private theorem sparseDictionaryAt_frame {N A cap base : ℕ} {dict : Fin A → Finset (Fin N)}
    {m m' : ℕ → ℕ} (h : SparseDictionaryAt cap base dict m)
    (hf : ∀ a, base ≤ a → a < base + A * (cap + 1) → m' a = m a) :
    SparseDictionaryAt cap base dict m' := by
  intro i
  have hi := h i
  have hb : (i.val + 1) * (cap + 1) ≤ A * (cap + 1) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at hb
  exact ⟨hi.1, (hf _ (by omega) (by omega)).trans hi.2.1,
    fun j hj => (hf _ (by omega) (by omega)).trans (hi.2.2 j hj)⟩

private theorem pascalAt_frame {N cap base : ℕ} {m m' : ℕ → ℕ} (h : PascalAt N cap base m)
    (hf : ∀ a, base ≤ a → a < base + pascalTableSpace N cap → m' a = m a) :
    PascalAt N cap base m' := by
  intro p hp k hk
  have hb := Nat.mul_le_mul_right (cap + 1) hp
  unfold pascalTableSpace at hf
  rw [Nat.succ_mul] at hf
  exact (hf _ (by omega) (by omega)).trans (h p hp k hk)

private theorem prepPascalBank_inj : prepPascalBank.Injective := by decide
private theorem prepLeftSparseBank_inj : prepLeftSparseBank.Injective := by decide
private theorem prepRightSparseBank_inj : prepRightSparseBank.Injective := by decide
private theorem prepGridBank_inj : prepGridBank.Injective := by decide

private def prepStageGridTime (N aCap bCap cCap : ℕ) : ℕ :=
  pascalTableTime N cCap + (sparseMaskRowsTime N aCap + (sparseMaskRowsTime N bCap +
    unionRankGridTime (maskLength N aCap) (maskLength N bCap) aCap bCap))

/-- A factor evaluated from its sparse square-free coefficients. -/
noncomputable def SelectorFactor.eval {N j : ℕ} (f : SelectorFactor N j) (x : Fin N → F2) : StageField j :=
  ∑ i, cubeMono (sparseMaskDictionary N f.cap i) x • f.coefficients i

/-- Intermediate caps accumulate factor caps. The last output has the requested cap. -/
def selectorPrepNextCap {N j : ℕ} (target aCap bCap : ℕ) (tail : List (SelectorFactor N j)) : ℕ :=
  if tail.isEmpty then target else aCap + bCap

/-- The requested cap contains every union in the last convolution. -/
def SelectorPrepCaps {N j : ℕ} (target : ℕ) : ℕ → List (SelectorFactor N j) → Prop
  | _, [] => True
  | aCap, f :: tail =>
    let cCap := selectorPrepNextCap target aCap f.cap tail
    min N (aCap + f.cap) ≤ cCap ∧ SelectorPrepCaps target cCap tail

/-- One output is allocated directly after the preceding union-rank grid. -/
def selectorPrepDescriptor {N j : ℕ} (aCap aBase rankBase cCap : ℕ) (f : SelectorFactor N j) :
    FieldSelectorDescriptor where
  A := maskLength N aCap
  B := maskLength N f.cap
  C := maskLength N cCap
  aBase := aBase
  bBase := f.base
  rankBase := rankBase
  outBase := rankBase + maskLength N aCap * maskLength N f.cap

private noncomputable def selectorPrepStage {N j : ℕ} (aCap aBase rankBase cCap : ℕ)
    (f : SelectorFactor N j) (hc : min N (aCap + f.cap) ≤ cCap) : FieldSelectorProductStage j where
  descriptor := selectorPrepDescriptor aCap aBase rankBase cCap f
  right := f.coefficients
  rank := unionGridRank (sparseMaskDictionary N aCap) (sparseMaskDictionary N f.cap) (union_card_le hc)

/-- The return addresses and cap of a prepared product with an initial left operand. -/
structure SelectorPrepResult (N j aCap aBase : ℕ) where
  cap : ℕ
  base : ℕ
  endAddr : ℕ
  plan : FieldSelectorProductPlan j (maskLength N aCap) aBase (maskLength N cap) base

/-- The descriptors and dependent plan produced by a sequence of factor rows. -/
noncomputable def selectorPrepPlan {N j : ℕ} (target : ℕ) :
    (aCap aBase rankBase : ℕ) → (factors : List (SelectorFactor N j)) →
    SelectorPrepCaps target aCap factors → SelectorPrepResult N j aCap aBase
  | aCap, aBase, rankBase, [], _ => ⟨aCap, aBase, rankBase, .done _ _⟩
  | aCap, aBase, rankBase, f :: tail, hc =>
    let cCap := selectorPrepNextCap target aCap f.cap tail
    let s := selectorPrepStage aCap aBase rankBase cCap f hc.1
    let d := s.descriptor
    let p := selectorPrepPlan target cCap d.outBase (d.outBase + d.C) tail hc.2
    ⟨p.cap, p.base, p.endAddr, .next s p.plan⟩

/-- Pointwise product in the same order as the factor metadata. -/
noncomputable def selectorPrepProduct {N j : ℕ} (factors : List (SelectorFactor N j))
    (x : Fin N → F2) : StageField j :=
  (factors.map fun f => f.eval x).prod

/-- Each prepared rank is the dictionary index of its corresponding union. -/
theorem selectorPrepPlan_ranks {N j target aCap aBase rankBase : ℕ}
    (factors : List (SelectorFactor N j)) (hc : SelectorPrepCaps target aCap factors) :
    let p := selectorPrepPlan target aCap aBase rankBase factors hc
    p.plan.Ranks (sparseMaskDictionary N aCap) (sparseMaskDictionary N p.cap) (selectorPrepProduct factors) := by
  induction factors generalizing aCap aBase rankBase with
  | nil => exact .done _
  | cons f tail ih =>
    let cCap := selectorPrepNextCap target aCap f.cap tail
    let s := selectorPrepStage aCap aBase rankBase cCap f hc.1
    let d := s.descriptor
    let p := selectorPrepPlan target cCap d.outBase (d.outBase + d.C) tail hc.2
    change (FieldSelectorProductPlan.next s p.plan).Ranks (sparseMaskDictionary N aCap)
      (sparseMaskDictionary N p.cap) (fun x => f.eval x * selectorPrepProduct tail x)
    refine FieldSelectorProductPlan.Ranks.next (s := s) (tail := p.plan)
      (middle := sparseMaskDictionary N cCap) (factor := f.eval) (rest := selectorPrepProduct tail)
      (sparseMaskDictionary N f.cap) (fun _ => rfl) ?_ ?_
    · exact sparseMaskDictionary_unionGridRank (cap := cCap) _ _ (union_card_le hc.1)
    · exact ih (aCap := cCap) (aBase := d.outBase) (rankBase := d.outBase + d.C) hc.2

/-- A nonempty preparation returns a row at the requested cap. -/
theorem selectorPrepPlan_cap {N j target aCap aBase rankBase : ℕ}
    (factors : List (SelectorFactor N j)) (hc : SelectorPrepCaps target aCap factors)
    (hne : factors ≠ []) :
    (selectorPrepPlan target aCap aBase rankBase factors hc).cap = target := by
  induction factors generalizing aCap aBase rankBase with
  | nil => exact (hne rfl).elim
  | cons f tail ih =>
    cases tail with
    | nil => rfl
    | cons g rest => exact ih hc.2 (by simp)

private theorem prepStageAddresses_exec {W N aCap bCap cCap scratch rankBase : ℕ} {x : Data 53}
    (hS : Fits W (scratch + selectorPrepScratchSpace N aCap bCap cCap))
    (hR : Fits W (rankBase + maskLength N aCap * maskLength N bCap))
    (hN : x.regs ambient = N) (hScratch : x.regs scratchBase = scratch)
    (hA : x.regs leftCap = aCap) (hB : x.regs rightCap = bCap) (hC : x.regs outCap = cCap)
    (hAS : x.regs leftSize = maskLength N aCap) (hBS : x.regs rightSize = maskLength N bCap)
    (hF : x.regs frontier = rankBase) (hOne : x.regs one = 1) :
    ∃ y, ExecWithin W prepStageAddresses x y 13 ∧
      y.regs pascalStride = cCap + 1 ∧ y.regs leftStride = aCap + 1 ∧ y.regs rightStride = bCap + 1 ∧
      y.regs leftDict = scratch + pascalTableSpace N cCap ∧
      y.regs rightDict = scratch + pascalTableSpace N cCap + sparseMaskRowsSpace N aCap ∧
      y.regs colexScratch = scratch + pascalTableSpace N cCap + sparseMaskRowsSpace N aCap +
        sparseMaskRowsSpace N bCap ∧
      y.regs outBase = rankBase + maskLength N aCap * maskLength N bCap ∧ y.mem = x.mem := by
  have hP : Fits W (pascalTableSpace N cCap) := hS.of_le (by unfold selectorPrepScratchSpace; omega)
  have ha : Fits W (sparseMaskRowsSpace N aCap) := hS.of_le (by unfold selectorPrepScratchSpace; omega)
  have hb : Fits W (sparseMaskRowsSpace N bCap) := hS.of_le (by unfold selectorPrepScratchSpace; omega)
  have hn : Fits W (N + 1) := hP.of_le (Nat.le_mul_of_pos_right _ (by omega))
  have hc : Fits W (cCap + 1) := hP.of_le (Nat.le_mul_of_pos_left _ (by omega))
  have ha' : Fits W (aCap + 1) := ha.of_le (Nat.le_mul_of_pos_left _ (maskLength_pos N aCap))
  have hb' : Fits W (bCap + 1) := hb.of_le (Nat.le_mul_of_pos_left _ (maskLength_pos N bCap))
  have hl : Fits W (scratch + pascalTableSpace N cCap) := hS.of_le (by unfold selectorPrepScratchSpace; omega)
  have hr : Fits W (scratch + pascalTableSpace N cCap + sparseMaskRowsSpace N aCap) :=
    hS.of_le (by unfold selectorPrepScratchSpace; omega)
  have hs : Fits W (scratch + pascalTableSpace N cCap + sparseMaskRowsSpace N aCap + sparseMaskRowsSpace N bCap) :=
    hS.of_le (by unfold selectorPrepScratchSpace; omega)
  have hg : Fits W (maskLength N aCap * maskLength N bCap) := hR.of_le (Nat.le_add_left ..)
  dsimp only [pascalTableSpace, sparseMaskRowsSpace] at hP ha hb hl hr hs
  apply WP.exists_execWithin
  unfold prepStageAddresses
  wram_exec [hN, hScratch, hA, hB, hC, hAS, hBS, hF, hOne, hP, ha, hb, hn, hc, ha', hb', hl, hr, hs, hg, hR,
    pascalTableSpace, sparseMaskRowsSpace]
  wram_simp [hN, hScratch, hA, hB, hC, hAS, hBS, hF, hOne, pascalTableSpace, sparseMaskRowsSpace]

private theorem prepNextStage_exec {W : ℕ} {x : Data 53}
    (hFit : Fits W (x.regs outBase + x.regs outSize)) :
    ∃ y, ExecWithin W prepNextStage x y 4 ∧
      y.regs leftBase = x.regs outBase ∧ y.regs leftCap = x.regs outCap ∧
      y.regs leftSize = x.regs outSize ∧ y.regs frontier = x.regs outBase + x.regs outSize ∧ y.mem = x.mem := by
  apply WP.exists_execWithin
  unfold prepNextStage
  wram_exec [hFit]
  wram_simp

/-- Allocation facts for each row and grid. The descriptor and input blocks can end before
`rankBase`, and every grid and output lies between `rankBase` and the returned frontier. -/
theorem selectorPrepPlan_geometry {N j target aCap aBase rankBase : ℕ}
    (factors : List (SelectorFactor N j)) (hc : SelectorPrepCaps target aCap factors)
    {rightEnd : ℕ} (hLeft : aBase + maskLength N aCap ≤ rankBase)
    (hRight : ∀ f ∈ factors, f.base + maskLength N f.cap ≤ rightEnd) :
    let p := selectorPrepPlan target aCap aBase rankBase factors hc
    rankBase ≤ p.endAddr ∧
      p.plan.stages.length = factors.length ∧
      (∀ s ∈ p.plan.stages, let d := s.descriptor
        d.aBase + d.A ≤ d.rankBase ∧ d.bBase + d.B ≤ rightEnd ∧ rankBase ≤ d.rankBase ∧
        d.rankBase + d.A * d.B = d.outBase ∧ d.outBase + d.C ≤ p.endAddr) ∧
      (∀ s ∈ p.plan.stages, ∀ t ∈ p.plan.stages,
        DisjointWords s.descriptor.outBase s.descriptor.C t.descriptor.rankBase (t.descriptor.A * t.descriptor.B)) := by
  induction factors generalizing aCap aBase rankBase with
  | nil => simp [selectorPrepPlan, FieldSelectorProductPlan.stages]
  | cons f tail ih =>
    let cCap := selectorPrepNextCap target aCap f.cap tail
    let s := selectorPrepStage aCap aBase rankBase cCap f hc.1
    let d := s.descriptor
    let p := selectorPrepPlan target cCap d.outBase (d.outBase + d.C) tail hc.2
    have he : d.outBase = rankBase + d.A * d.B := rfl
    have hr : d.rankBase = rankBase := rfl
    have hle : rankBase ≤ d.outBase + d.C := by omega
    have hrd (g : SelectorFactor N j) (hg : g ∈ tail) : g.base + maskLength N g.cap ≤ rightEnd :=
      hRight g (List.mem_cons_of_mem _ hg)
    obtain ⟨hEnd, hLen, hBounds, hSep⟩ := ih (aBase := d.outBase) (rankBase := d.outBase + d.C)
      hc.2 le_rfl hrd
    change rankBase ≤ p.endAddr ∧ (s :: p.plan.stages).length = (f :: tail).length ∧
      (∀ t ∈ s :: p.plan.stages, _) ∧ (∀ t ∈ s :: p.plan.stages, ∀ u ∈ s :: p.plan.stages, _)
    refine ⟨hle.trans hEnd, congrArg Nat.succ hLen, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨hLeft, hRight f List.mem_cons_self, le_rfl, he.symm, hEnd⟩
      · obtain ⟨ha, hb, hRank, hout, hLast⟩ := hBounds t ht
        exact ⟨ha, hb, hle.trans hRank, hout, hLast⟩
    · intro t ht u hu
      rcases List.mem_cons.mp ht with rfl | ht <;> rcases List.mem_cons.mp hu with rfl | hu
      · exact Or.inr he.ge
      · exact Or.inl (hBounds u hu).2.2.1
      · have hb := (hBounds t ht).2.2.1
        have hOut := (hBounds t ht).2.2.2.1
        exact Or.inr (by change rankBase + d.A * d.B ≤ t.descriptor.outBase; omega)
      · exact hSep t ht u hu

/-- The generated plan meets the convolution executor's address and nonoverlap contract. -/
theorem selectorPrepPlan_layout {N j W L target aCap aBase rankBase desc : ℕ}
    (factors : List (SelectorFactor N j)) (hc : SelectorPrepCaps target aCap factors)
    (hLeft : aBase + maskLength N aCap ≤ rankBase)
    (hRight : ∀ f ∈ factors, f.base + maskLength N f.cap ≤ rankBase)
    (hDesc : desc + 7 * factors.length ≤ rankBase)
    (hFit : Fits W (selectorPrepPlan target aCap aBase rankBase factors hc).endAddr)
    (hBound : (selectorPrepPlan target aCap aBase rankBase factors hc).endAddr ≤ L) :
    (selectorPrepPlan target aCap aBase rankBase factors hc).plan.Layout W L desc := by
  let p := selectorPrepPlan target aCap aBase rankBase factors hc
  obtain ⟨hEnd, hLen, hBounds, hGrid⟩ := selectorPrepPlan_geometry factors hc hLeft hRight
  change rankBase ≤ p.endAddr at hEnd
  change Fits W p.endAddr at hFit
  change p.endAddr ≤ L at hBound
  change p.plan.Layout W L desc
  have hd : desc + p.plan.words.length ≤ rankBase := by
    rw [FieldSelectorProductPlan.length_words, hLen]
    exact hDesc
  refine ⟨hFit.of_le (hd.trans hEnd), hd.trans (hEnd.trans hBound), ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨ha, hb, hr, he, ho⟩ := hBounds s hs
    have hR : s.descriptor.rankBase + s.descriptor.A * s.descriptor.B ≤ p.endAddr :=
      he.le.trans (Nat.le_add_right _ _ |>.trans ho)
    have hA : s.descriptor.aBase + s.descriptor.A ≤ p.endAddr := by omega
    have hB := hb.trans hEnd
    exact ⟨hFit.of_le hA, hFit.of_le hB, hFit.of_le hR, hFit.of_le ho,
      hA.trans hBound, hB.trans hBound, hR.trans hBound, ho.trans hBound, Or.inr (by omega)⟩
  · intro s hs
    obtain ⟨_, _, hr, he, _⟩ := hBounds s hs
    exact Or.inr (by omega)
  · intro s hs t ht
    obtain ⟨_, _, hr, he, _⟩ := hBounds s hs
    exact ⟨Or.inr (by have hb := (hBounds t ht).2.1; omega), hGrid s hs t ht⟩

/-- Public register contract shared by the caller and the loop. -/
structure SelectorPrepRegisters (N scratch desc ptr last aBase aCap rankBase target : ℕ) (x : Data 53) : Prop where
  ambient_eq : x.regs 29 = N
  scratch_eq : x.regs 30 = scratch
  descriptor_eq : x.regs 31 = desc
  factor_eq : x.regs 32 = ptr
  factor_end_eq : x.regs 33 = last
  left_base_eq : x.regs 34 = aBase
  left_cap_eq : x.regs 35 = aCap
  left_size_eq : x.regs 36 = maskLength N aCap
  frontier_eq : x.regs 37 = rankBase
  target_eq : x.regs 38 = target

private theorem chooseRightBank_inj : chooseRightBank.Injective := by decide
private theorem chooseOutBank_inj : chooseOutBank.Injective := by decide

private def selectorPrepStepTime (N aCap bCap cCap : ℕ) : ℕ :=
  57 + 7 * min N bCap + 7 * min N cCap + prepStageGridTime N aCap bCap cCap

@[simp] theorem selectorFactorWords_length {N j : ℕ} (factors : List (SelectorFactor N j)) :
    (selectorFactorWords factors).length = 2 * factors.length := by
  induction factors with
  | nil => rfl
  | cons f tail ih =>
    change ([f.base, f.cap] ++ selectorFactorWords tail).length = _
    rw [List.length_append, ih]
    simp
    omega

/-- Per-stage word bounds and space for the single shared work area. -/
def SelectorPrepWorkspace {N j : ℕ} (W cells target : ℕ) : ℕ → List (SelectorFactor N j) → Prop
  | _, [] => True
  | aCap, f :: tail =>
    let cCap := selectorPrepNextCap target aCap f.cap tail
    selectorPrepScratchSpace N aCap f.cap cCap ≤ cells ∧ Fits W (aCap + f.cap) ∧
    Fits W (maskLength N f.cap * (N + 1)) ∧ Fits W (maskLength N cCap * (N + 1)) ∧
    SelectorPrepWorkspace W cells target cCap tail

/-- Instruction allowance for setup, traversal and all the rank grids. -/
def selectorPrepTime {N j : ℕ} (target : ℕ) : ℕ → List (SelectorFactor N j) → ℕ
  | _, [] => 3
  | aCap, f :: tail =>
    let cCap := selectorPrepNextCap target aCap f.cap tail
    selectorPrepStepTime N aCap f.cap cCap + 2 + selectorPrepTime target cCap tail

/-- Each factor row is already stored at its own address. -/
def SelectorFactorsAt {N j : ℕ} (factors : List (SelectorFactor N j)) (mem : ℕ → ℕ) : Prop :=
  ∀ f ∈ factors, ∀ i : Fin (maskLength N f.cap), mem (f.base + i) = stageWord j (f.coefficients i)

private theorem prepSparse_execBounded {W L N cap work out : ℕ} {x : Data 53}
    (bank : Fin 21 → Fin 53) (hinj : bank.Injective)
    (hWork : x.regs (bank 0) = work) (hN : x.regs (bank 2) = N)
    (hOut : x.regs (bank 10) = out) (hStride : x.regs (bank 11) = cap + 1)
    (hLen : x.regs (bank 12) = maskLength N cap) (hNFit : Fits W N)
    (hWorkFit : Fits W (work + sparseMaskRowsScratch N cap))
    (hOutFit : Fits W (out + sparseMaskRowsSpace N cap))
    (hSep : DisjointWords out (sparseMaskRowsSpace N cap) work (sparseMaskRowsScratch N cap))
    (hWorkBelow : work + sparseMaskRowsScratch N cap ≤ L)
    (hOutBelow : out + sparseMaskRowsSpace N cap ≤ L) :
    ∃ y, ExecBounded W L (sparseMaskRowsCode.rename bank) x y (sparseMaskRowsTime N cap) ∧
      SparseDictionaryAt cap out (sparseMaskDictionary N cap) y.mem ∧
      (∀ addr, OutsideWords work (sparseMaskRowsScratch N cap) addr →
        OutsideWords out (sparseMaskRowsSpace N cap) addr → y.mem addr = x.mem addr) ∧
      y.regs (bank 0) = work ∧ y.regs (bank 2) = N ∧ y.regs (bank 10) = out ∧
      y.regs (bank 11) = cap + 1 ∧ y.regs (bank 12) = maskLength N cap ∧
      (∀ i, (∀ k, bank k ≠ i) → y.regs i = x.regs i) := by
  obtain ⟨y, hy, ⟨hD, hM, hW, hN, hO, hS, hL⟩, hKeep⟩ := TreeMain.execBounded_rename_post (x := x) hinj
    (sparseMaskRowsCode_execBounded (W := W) (N := N) (cap := cap) (scratchBase := work) (out := out)
      (x.comap bank) hWork hN hOut hStride hLen hNFit hWorkFit hOutFit hSep hWorkBelow hOutBelow)
  exact ⟨y, hy, hD, hM, hW, hN, hO, hS, hL, hKeep⟩

private theorem prepStageGrid_execBounded {W L N aCap bCap cCap scratch rankBase : ℕ} {x : Data 53}
    (hc : min N (aCap + bCap) ≤ cCap)
    (hW : 0 < W) (hCapFit : Fits W (aCap + bCap)) (hCFit : Fits W (maskLength N cCap))
    (hScratch : Fits W (scratch + selectorPrepScratchSpace N aCap bCap cCap))
    (hSep : scratch + selectorPrepScratchSpace N aCap bCap cCap ≤ rankBase)
    (hRank : Fits W (rankBase + maskLength N aCap * maskLength N bCap))
    (hRankBelow : rankBase + maskLength N aCap * maskLength N bCap ≤ L)
    (hN : x.regs ambient = N) (hB : x.regs scratchBase = scratch)
    (hP : x.regs pascalStride = cCap + 1)
    (hA : x.regs leftSize = maskLength N aCap) (hD : x.regs rightSize = maskLength N bCap)
    (hAS : x.regs leftStride = aCap + 1) (hBS : x.regs rightStride = bCap + 1)
    (hL : x.regs leftDict = scratch + pascalTableSpace N cCap)
    (hR : x.regs rightDict = scratch + pascalTableSpace N cCap + sparseMaskRowsSpace N aCap)
    (hS : x.regs colexScratch = scratch + pascalTableSpace N cCap + sparseMaskRowsSpace N aCap +
      sparseMaskRowsSpace N bCap)
    (hO : x.regs frontier = rankBase) :
    ∃ y, ExecBounded W L prepStageGrid x y (prepStageGridTime N aCap bCap cCap) ∧
      (∀ i : Fin (maskLength N aCap * maskLength N bCap), y.mem (rankBase + i.val) =
        (unionGridRank (N := N) (A := maskLength N aCap) (B := maskLength N bCap) (cap := cCap)
          (sparseMaskDictionary N aCap) (sparseMaskDictionary N bCap)
          (union_card_le (N := N) (aCap := aCap) (bCap := bCap) (cCap := cCap) hc) i).val) ∧
      (∀ a, OutsideWords scratch (selectorPrepScratchSpace N aCap bCap cCap) a →
        OutsideWords rankBase (maskLength N aCap * maskLength N bCap) a → y.mem a = x.mem a) := by
  let A := maskLength N aCap
  let B := maskLength N bCap
  let p := pascalTableSpace N cCap
  let a := sparseMaskRowsSpace N aCap
  let b := sparseMaskRowsSpace N bCap
  let l := scratch + p
  let r := l + a
  let s := r + b
  let al := sparseMaskRowsScratch N aCap
  let bl := sparseMaskRowsScratch N bCap
  change Fits W (scratch + (p + a + b + (N + 2))) at hScratch
  change scratch + (p + a + b + (N + 2)) ≤ rankBase at hSep
  change x.regs leftDict = l at hL
  change x.regs rightDict = r at hR
  change x.regs colexScratch = s at hS
  have hpl : Fits W l := hScratch.of_le (by dsimp [l]; omega)
  have har : Fits W r := hScratch.of_le (by dsimp [r, l]; omega)
  have hbs : Fits W s := hScratch.of_le (by dsimp [s, r, l]; omega)
  have hNFit : Fits W N := hScratch.of_le (by omega)
  have hal : al ≤ N + 2 := by dsimp [al, sparseMaskRowsScratch]; omega
  have hbl : bl ≤ N + 2 := by dsimp [bl, sparseMaskRowsScratch]; omega
  have hsFitA : Fits W (s + al) := hScratch.of_le (by dsimp [s, r, l]; omega)
  have hsFitB : Fits W (s + bl) := hScratch.of_le (by dsimp [s, r, l]; omega)
  have hAddrEnd : scratch + (p + a + b + (N + 2)) ≤ L := hSep.trans (by omega)
  have hlBelow : l ≤ L := by dsimp [l]; omega
  have hrBelow : r ≤ L := by dsimp [r, l]; omega
  have hsBelow : s ≤ L := by dsimp [s, r, l]; omega
  have halBelow : s + al ≤ L := by dsimp [s, r, l]; omega
  have hblBelow : s + bl ≤ L := by dsimp [s, r, l]; omega
  obtain ⟨u, hu, ⟨huP, huM, huN, huB, huS⟩, huFrame⟩ := TreeMain.execBounded_rename_post (x := x)
    prepPascalBank_inj (pascalTableCode_execBounded (N := N) (cap := cCap) (base := scratch)
      (x.comap prepPascalBank) hN hB hP hpl hCFit hlBelow)
  have huL : u.regs leftDict = l := (huFrame leftDict (by decide)).trans hL
  have huC : u.regs colexScratch = s := (huFrame colexScratch (by decide)).trans hS
  have huAS : u.regs leftStride = aCap + 1 := (huFrame leftStride (by decide)).trans hAS
  have huA : u.regs leftSize = A := (huFrame leftSize (by decide)).trans hA
  have hlo : DisjointWords l (sparseMaskRowsSpace N aCap) s al :=
    Or.inl (show r ≤ r + b from Nat.le_add_right _ _)
  obtain ⟨v, hv, hvL, hvM, hvC, hvN, hvD, hvAS, hvA, hvFrame⟩ :=
    prepSparse_execBounded (W := W) (N := N) (cap := aCap) (work := s) (out := l) (x := u)
      prepLeftSparseBank prepLeftSparseBank_inj huC huN huL huAS huA hNFit hsFitA har hlo halBelow hrBelow
  have hvR : v.regs rightDict = r := (hvFrame rightDict (by decide)).trans ((huFrame rightDict (by decide)).trans hR)
  have hvBS : v.regs rightStride = bCap + 1 :=
    (hvFrame rightStride (by decide)).trans ((huFrame rightStride (by decide)).trans hBS)
  have hvB : v.regs rightSize = B :=
    (hvFrame rightSize (by decide)).trans ((huFrame rightSize (by decide)).trans hD)
  have hro : DisjointWords r (sparseMaskRowsSpace N bCap) s bl := Or.inl le_rfl
  have hvWork : v.regs (prepRightSparseBank 0) = s :=
    (congrArg v.regs (show prepRightSparseBank 0 = prepLeftSparseBank 0 by decide)).trans hvC
  have hvAmbient : v.regs (prepRightSparseBank 2) = N :=
    (congrArg v.regs (show prepRightSparseBank 2 = prepLeftSparseBank 2 by decide)).trans hvN
  obtain ⟨z, hz, hzR, hzM, _, hzN, hzD, hzBS, hzB, hzFrame⟩ :=
    prepSparse_execBounded (W := W) (N := N) (cap := bCap) (work := s) (out := r) (x := v)
      prepRightSparseBank prepRightSparseBank_inj hvWork hvAmbient hvR hvBS hvB hNFit hsFitB hbs hro hblBelow hsBelow
  have hlr : l ≤ r := Nat.le_add_right _ _
  have hrs : r ≤ s := Nat.le_add_right _ _
  have hsr : s ≤ rankBase := by dsimp [s, r, l]; omega
  have hzP : PascalAt N cCap scratch z.mem := by
    refine pascalAt_frame (N := N) (cap := cCap) (base := scratch) huP ?_
    intro addr _ ha
    change addr < l at ha
    have haR := ha.trans_le hlr
    have haS := haR.trans_le hrs
    exact (hzM addr (Or.inl haS) (Or.inl haR)).trans (hvM addr (Or.inl haS) (Or.inl ha))
  have hzL : SparseDictionaryAt aCap l (sparseMaskDictionary N aCap) z.mem := by
    refine sparseDictionaryAt_frame (N := N) (A := A) (cap := aCap) (base := l)
      (dict := sparseMaskDictionary N aCap) hvL ?_
    intro addr _ ha
    change addr < r at ha
    exact hzM addr (Or.inl (ha.trans_le hrs)) (Or.inl ha)
  have hGrid : UnionRankGridInput W aCap bCap cCap l r scratch rankBase
      (sparseMaskDictionary N aCap) (sparseMaskDictionary N bCap) (z.comap prepGridBank) := by
    refine ⟨hW, har, hbs, hpl, hRank, hCFit, hCapFit, Or.inr (hrs.trans hsr), Or.inr hsr,
      Or.inr (hlr.trans (hrs.trans hsr)), hzL, hzR, hzP, hzN, ?_, ?_, ?_, hzD, ?_, hzBS, ?_, hzB, ?_⟩
    · exact (hzFrame scratchBase (by decide)).trans ((hvFrame scratchBase (by decide)).trans huB)
    · exact (hzFrame pascalStride (by decide)).trans ((hvFrame pascalStride (by decide)).trans huS)
    · exact (hzFrame leftDict (by decide)).trans hvD
    · exact (hzFrame leftStride (by decide)).trans hvAS
    · exact (hzFrame leftSize (by decide)).trans hvA
    · exact (hzFrame frontier (by decide)).trans
        ((hvFrame frontier (by decide)).trans ((huFrame frontier (by decide)).trans hO))
  obtain ⟨y, hy, ⟨hyRank, hyM⟩, _⟩ := TreeMain.execBounded_rename_post (x := z)
    prepGridBank_inj (unionRankGridCode_execBounded (W := W) (N := N) (A := A) (B := B)
      (leftCap := aCap) (rightCap := bCap) (cap := cCap) hGrid
      (union_card_le (N := N) (aCap := aCap) (bCap := bCap) (cCap := cCap) hc)
      ⟨hrBelow, hsBelow, hlBelow, hRankBelow⟩)
  refine ⟨y, hu.seq (hv.seq (hz.seq hy)), hyRank, ?_⟩
  intro addr hm hr
  change addr < scratch ∨ scratch + (p + a + b + (N + 2)) ≤ addr at hm
  have hoP : OutsideWords scratch p addr := by unfold OutsideWords; omega
  have hoA : OutsideWords l a addr := by unfold OutsideWords; dsimp [l]; omega
  have hoB : OutsideWords r b addr := by unfold OutsideWords; dsimp [r, l]; omega
  have hoCL : OutsideWords s al addr := by unfold OutsideWords; dsimp [s, r, l]; omega
  have hoCR : OutsideWords s bl addr := by unfold OutsideWords; dsimp [s, r, l]; omega
  exact (hyM addr hr).trans ((hzM addr hoCR hoB).trans ((hvM addr hoCL hoA).trans (huM addr hoP)))

private theorem prepReadFactor_execBounded {W L N j aCap ptr target : ℕ} {x : Data 53}
    (f : SelectorFactor N j) (tail : List (SelectorFactor N j))
    (hPtr : x.regs factorPtr = ptr) (hEnd : x.regs factorEnd = ptr + 2 * (f :: tail).length)
    (hA : x.regs leftCap = aCap) (hT : x.regs finalCap = target) (hOne : x.regs one = 1)
    (hFit : Fits W (ptr + 2)) (hCap : Fits W (aCap + f.cap))
    (hRead : Block.HoldsList ptr [f.base, f.cap] x.mem) (hBelow : ptr + 2 ≤ L) :
    ∃ y, ExecBounded W L prepReadFactor x y 7 ∧ y.regs factorPtr = ptr + 2 ∧
      y.regs rightBase = f.base ∧ y.regs rightCap = f.cap ∧
      y.regs outCap = selectorPrepNextCap target aCap f.cap tail ∧ y.mem = x.mem := by
  have hAddr0 : x.regs factorPtr < L := by omega
  let u := x.set rightBase f.base
  have hBase := hRead.get 0 (by simp)
  have hRC := hRead.get 1 (by simp)
  simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at hBase hRC
  let v := u.set factorPtr (ptr + 1)
  let z := v.set rightCap f.cap
  let p := z.set factorPtr (ptr + 2)
  have hu : ExecBounded W L (.op (.load rightBase factorPtr) : Code Basis.standard 53) x u 1 := by
    simpa only [u, hPtr, hBase] using
      (ExecBounded.load (w := W) (B := Basis.standard) (d := rightBase) (x := x) hAddr0)
  have hv : ExecBounded W L (.op (.bin .add factorPtr factorPtr one) : Code Basis.standard 53) u v 1 := by
    have h : BinOp.add.eval (u.regs factorPtr) (u.regs one) = ptr + 1 := by
      wram_simp [BinOp.eval, u, hPtr, hOne]
    have hFirst : Fits W (ptr + 1) := hFit.of_le (by omega)
    simpa only [h, v] using (ExecBounded.bin (L := L) (f := .add) (d := factorPtr)
      (i := factorPtr) (j := one) (x := u) (h.symm ▸ hFirst))
  have hz : ExecBounded W L (.op (.load rightCap factorPtr) : Code Basis.standard 53) v z 1 := by
    have hVPtr : v.regs factorPtr = ptr + 1 := Data.set_regs_self _ _ _
    simpa only [z, hVPtr, hRC, v, u, Data.set_mem] using
      (ExecBounded.load (w := W) (B := Basis.standard) (d := rightCap) (x := v)
        (show v.regs factorPtr < L by rw [hVPtr]; omega))
  have hp : ExecBounded W L (.op (.bin .add factorPtr factorPtr one) : Code Basis.standard 53) z p 1 := by
    have h : BinOp.add.eval (z.regs factorPtr) (z.regs one) = ptr + 2 := by
      wram_simp [BinOp.eval, u, v, z, hOne]
    simpa only [h, p] using (ExecBounded.bin (L := L) (f := .add) (d := factorPtr)
      (i := factorPtr) (j := one) (x := z) (h.symm ▸ hFit))
  have hCheck : (Cond.lt factorPtr factorEnd).Holds p ↔ ptr + 2 < ptr + 2 * (f :: tail).length := by
    rw [Cond.holds_lt]
    wram_simp [u, v, z, p, hEnd]
  unfold prepReadFactor
  cases tail with
  | nil =>
    have hLast : ¬ (Cond.lt factorPtr factorEnd).Holds p := fun h => by simpa using hCheck.mp h
    let q := p.set outCap (p.regs finalCap)
    have hq := ExecBounded.branch_neg (pos := .op (.bin .add outCap leftCap rightCap)) hLast
      (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := p) (d := outCap) (s := finalCap))
    refine ⟨q, hu.seq (hv.seq (hz.seq (hp.seq hq))), ?_⟩
    wram_simp [u, v, z, p, q, hT, selectorPrepNextCap]
    rfl
  | cons g tail =>
    have hMore : (Cond.lt factorPtr factorEnd).Holds p := hCheck.mpr (by simp)
    let q := p.set outCap (aCap + f.cap)
    have hq : ExecBounded W L (.op (.bin .add outCap leftCap rightCap) : Code Basis.standard 53) p q 1 := by
      have h : BinOp.add.eval (p.regs leftCap) (p.regs rightCap) = aCap + f.cap := by
        wram_simp [BinOp.eval, u, v, z, p, hA]
      simpa only [h, q] using (ExecBounded.bin (L := L) (f := .add) (d := outCap)
        (i := leftCap) (j := rightCap) (x := p) (h.symm ▸ hCap))
    refine ⟨q, (hu.seq (hv.seq (hz.seq (hp.seq (ExecBounded.branch_pos hMore hq))))).mono (by decide), ?_⟩
    wram_simp [u, v, z, p, q, selectorPrepNextCap]
    rfl

private theorem selectorPrepStep_execBounded {N j W L scratch desc ptr aCap aBase rankBase target : ℕ} {x : Data 53}
    (f : SelectorFactor N j) (tail : List (SelectorFactor N j))
    (hc : min N (aCap + f.cap) ≤ selectorPrepNextCap target aCap f.cap tail)
    (hW : 0 < W) (hPtr : Fits W (ptr + 2)) (hDesc : Fits W (desc + 7))
    (hCap : Fits W (aCap + f.cap)) (hB : Fits W (maskLength N f.cap * (N + 1)))
    (hC : Fits W (maskLength N (selectorPrepNextCap target aCap f.cap tail) * (N + 1)))
    (hScratch : Fits W (scratch + selectorPrepScratchSpace N aCap f.cap (selectorPrepNextCap target aCap f.cap tail)))
    (hBeforeRank : scratch + selectorPrepScratchSpace N aCap f.cap (selectorPrepNextCap target aCap f.cap tail) ≤ rankBase)
    (hAlloc : Fits W ((selectorPrepDescriptor aCap aBase rankBase (selectorPrepNextCap target aCap f.cap tail) f).outBase +
      maskLength N (selectorPrepNextCap target aCap f.cap tail)))
    (hRegs : SelectorPrepRegisters N scratch desc ptr (ptr + 2 * (f :: tail).length) aBase aCap rankBase target x)
    (hOne : x.regs one = 1) (hRead : Block.HoldsList ptr [f.base, f.cap] x.mem)
    (hDescBeforeRank : desc + 7 ≤ rankBase) (hMetadataBelow : ptr + 2 ≤ L)
    (hAllocationBelow : (selectorPrepDescriptor aCap aBase rankBase (selectorPrepNextCap target aCap f.cap tail) f).outBase +
      maskLength N (selectorPrepNextCap target aCap f.cap tail) ≤ L) :
    let cCap := selectorPrepNextCap target aCap f.cap tail
    let s := selectorPrepStage aCap aBase rankBase cCap f hc
    let d := s.descriptor
    ∃ y, ExecBounded W L selectorProductPrepStep x y (selectorPrepStepTime N aCap f.cap cCap) ∧
      SelectorPrepRegisters N scratch (desc + 7) (ptr + 2) (ptr + 2 * (f :: tail).length)
        d.outBase cCap (d.outBase + d.C) target y ∧ y.regs one = 1 ∧
      Block.HoldsList desc d.words y.mem ∧
      (∀ i : Fin (d.A * d.B), y.mem (d.rankBase + i.val) = (s.rank i).val) ∧
      (∀ a, OutsideWords scratch (selectorPrepScratchSpace N aCap f.cap cCap) a →
        OutsideWords desc 7 a → OutsideWords d.rankBase (d.A * d.B) a → y.mem a = x.mem a) := by
  let cCap := selectorPrepNextCap target aCap f.cap tail
  let s := selectorPrepStage aCap aBase rankBase cCap f hc
  let d := s.descriptor
  let A := maskLength N aCap
  let B := maskLength N f.cap
  let C := maskLength N cCap
  have hRank : Fits W (rankBase + A * B) := hAlloc.of_le (Nat.le_add_right _ C)
  have hCFit : Fits W C := hC.of_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  obtain ⟨u, hu, huPtr, huBase, huCap, huOut, huMem⟩ := prepReadFactor_execBounded f tail
    hRegs.factor_eq hRegs.factor_end_eq hRegs.left_cap_eq hRegs.target_eq hOne hPtr hCap hRead hMetadataBelow
  have huN : u.regs ambient = N := (hu.regs_eq (by decide)).trans hRegs.ambient_eq
  obtain ⟨v, hv, ⟨hvB, hvN, hvCap, hvMem⟩, hvFrame⟩ := ExecWithin.rename_post (x := u)
    chooseRightBank_inj (choose_sum_code_exec (x := u.comap chooseRightBank) huN huCap hB)
  have hvOut : v.regs outCap = cCap := (hvFrame _ (by decide)).trans huOut
  obtain ⟨z, hz, ⟨hzC, hzN, hzOut, hzMem⟩, hzFrame⟩ := ExecWithin.rename_post (x := v)
    chooseOutBank_inj (choose_sum_code_exec (x := v.comap chooseOutBank) hvN hvOut hC)
  simp only [Data.comap_mem] at hvMem hzMem
  have hvBounded : ExecBounded W L (chooseSumCode.rename chooseRightBank) u v (7 * min N f.cap + 9) :=
    ExecBounded.of_execWithin_regOnly (by decide) hv
  have hzBounded : ExecBounded W L (chooseSumCode.rename chooseOutBank) v z (7 * min N cCap + 9) :=
    ExecBounded.of_execWithin_regOnly (by decide) hz
  let before := hu.seq (hvBounded.seq hzBounded)
  have hStable (i : Fin 53) (hi : i ∈ ([30, 31, 33, 34, 35, 36, 37, 38, 39] : List (Fin 53))) :
      z.regs i = x.regs i := before.regs_eq
        ((show ∀ i : Fin 53, i ∈ ([30, 31, 33, 34, 35, 36, 37, 38, 39] : List (Fin 53)) →
          (Code.seq prepReadFactor (.seq (chooseSumCode.rename chooseRightBank)
            (chooseSumCode.rename chooseOutBank))).Preserves i from by decide) i hi)
  have hzA : z.regs leftSize = A := (hStable _ (by decide)).trans hRegs.left_size_eq
  have hzScratch : z.regs scratchBase = scratch := (hStable _ (by decide)).trans hRegs.scratch_eq
  have hzRank : z.regs frontier = rankBase := (hStable _ (by decide)).trans hRegs.frontier_eq
  have hzRightSize : z.regs rightSize = B := (hzFrame _ (by decide)).trans hvB
  obtain ⟨p, hp, hpP, hpLS, hpRS, hpL, hpR, hpS, hpO, hpMem⟩ := prepStageAddresses_exec hScratch hRank
    hzN hzScratch ((hStable _ (by decide)).trans hRegs.left_cap_eq) ((hzFrame _ (by decide)).trans hvCap)
    hzOut hzA hzRightSize hzRank ((hStable _ (by decide)).trans hOne)
  have hpBounded : ExecBounded W L prepStageAddresses z p 13 :=
    ExecBounded.of_execWithin_regOnly (by decide) hp
  have hRBelow : rankBase + A * B ≤ L := (Nat.le_add_right _ C).trans hAllocationBelow
  obtain ⟨q, hq, hqGrid, hqMem⟩ := prepStageGrid_execBounded hc hW hCap hCFit hScratch hBeforeRank hRank hRBelow
    ((hp.regs_eq (by decide)).trans hzN) ((hp.regs_eq (by decide)).trans hzScratch) hpP
    ((hp.regs_eq (by decide)).trans hzA) ((hp.regs_eq (by decide)).trans hzRightSize) hpLS hpRS hpL hpR hpS
    ((hp.regs_eq (by decide)).trans hzRank)
  change ExecBounded W L prepStageGrid p q (prepStageGridTime N aCap f.cap cCap) at hq
  have hPQ (i : Fin 53) (hi : i ∈ ([29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 42, 43, 44] : List (Fin 53))) :
      q.regs i = z.regs i := (hpBounded.seq hq).regs_eq
        ((show ∀ i : Fin 53, i ∈ ([29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 42, 43, 44] : List (Fin 53)) →
          (Code.seq prepStageAddresses prepStageGrid).Preserves i from by decide) i hi)
  have hqPtr : q.regs descriptor = desc := (hPQ _ (by decide)).trans ((hStable _ (by decide)).trans hRegs.descriptor_eq)
  have hqOne : q.regs one = 1 := (hPQ _ (by decide)).trans ((hStable _ (by decide)).trans hOne)
  have hqOut : q.regs outBase = d.outBase := (hq.regs_eq (by decide)).trans hpO
  have hqSize : q.regs outSize = C := (hPQ _ (by decide)).trans hzC
  have hqOC : q.regs outCap = cCap := (hPQ _ (by decide)).trans hzOut
  have hqWords : prepDescriptorRegs.map q.regs = d.words := by
    simp only [prepDescriptorRegs, FieldSelectorDescriptor.words, List.map_cons, List.map_nil]
    rw [hqOut, hqSize, (hPQ leftSize (by decide)).trans hzA, (hPQ rightSize (by decide)).trans hzRightSize,
      (hPQ leftBase (by decide)).trans ((hStable _ (by decide)).trans hRegs.left_base_eq),
      (hPQ rightBase (by decide)).trans ((hzFrame _ (by decide)).trans ((hvFrame _ (by decide)).trans huBase)),
      (hPQ frontier (by decide)).trans hzRank]
    rfl
  obtain ⟨r, hr, hrDesc, hrKeep, hrWords, hrMem⟩ := DesignPIR.Lib.Summaries.storeRegistersCode_exec descriptor one
    prepDescriptorRegs q (by decide) hqOne (by decide) (by rw [hqPtr]; exact hDesc)
  have hStoreBelow : q.regs descriptor + prepDescriptorRegs.length ≤ L := by
    rw [hqPtr]
    exact hDescBeforeRank.trans ((Nat.le_add_right _ _).trans hRBelow)
  obtain ⟨r', hr'⟩ := DesignPIR.Lib.Summaries.storeRegistersCode_execBounded descriptor one prepDescriptorRegs q
    (by decide) hqOne (by rw [hqPtr]; exact hDesc) hStoreBelow
  have hrEq : r = r' := (hr.unique hr'.toExec).1
  have hrBounded : ExecBounded W L prepWriteDescriptor q r (2 * prepDescriptorRegs.length + 1) :=
    hrEq.symm ▸ hr'.within
  have hrFrame : FrameWords q r desc 7 := fun a ha => hrMem a (by rw [hqPtr]; exact ha)
  have hrDesc' : r.regs descriptor = desc + 7 := by rw [hrDesc, hqPtr]; rfl
  have hrAlloc : Fits W (r.regs outBase + r.regs outSize) := by
    rw [hrKeep outBase (by decide), hrKeep outSize (by decide), hqOut, hqSize]
    exact hAlloc
  obtain ⟨y, hy, hyBase, hyCap, hyLen, hyEnd, hyMem⟩ := prepNextStage_exec hrAlloc
  have hQY (i : Fin 53) (hi : prepNextStage.Preserves i) (hne : i ≠ descriptor) : y.regs i = q.regs i :=
    (hy.regs_eq hi).trans (hrKeep i hne)
  have hFixed (i : Fin 53) (hi : i ∈ ([30, 33, 38, 39] : List (Fin 53))) : y.regs i = x.regs i := by
    have hDec : ∀ i : Fin 53, i ∈ ([30, 33, 38, 39] : List (Fin 53)) →
        prepNextStage.Preserves i ∧ i ≠ descriptor ∧
          i ∈ ([29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 42, 43, 44] : List (Fin 53)) ∧
          i ∈ ([30, 31, 33, 34, 35, 36, 37, 38, 39] : List (Fin 53)) := by decide
    obtain ⟨hY, hne, hP, hZ⟩ := hDec i hi
    exact (hQY i hY hne).trans ((hPQ i hP).trans (hStable i hZ))
  have hyBounded : ExecBounded W L prepNextStage r y 4 :=
    ExecBounded.of_execWithin_regOnly (by decide) hy
  refine ⟨y, (hu.seq (hvBounded.seq (hzBounded.seq (hpBounded.seq (hq.seq (hrBounded.seq hyBounded)))))).mono ?_,
    ⟨(hQY ambient (by decide) (by decide)).trans ((hPQ _ (by decide)).trans hzN),
      (hFixed _ (by decide)).trans hRegs.scratch_eq,
      (hy.regs_eq (by decide)).trans hrDesc',
      ?_, (hFixed _ (by decide)).trans hRegs.factor_end_eq,
      hyBase.trans ((hrKeep _ (by decide)).trans hqOut), hyCap.trans ((hrKeep _ (by decide)).trans hqOC),
      hyLen.trans ((hrKeep _ (by decide)).trans hqSize), ?_, (hFixed _ (by decide)).trans hRegs.target_eq⟩,
    (hFixed _ (by decide)).trans hOne, ?_, ?_, ?_⟩
  · change _ ≤ selectorPrepStepTime N aCap f.cap cCap
    unfold selectorPrepStepTime prepDescriptorRegs
    simp only [List.length_cons, List.length_nil]
    omega
  · exact (hQY factorPtr (by decide) (by decide)).trans ((hPQ _ (by decide)).trans
      ((hzFrame _ (by decide)).trans ((hvFrame _ (by decide)).trans huPtr)))
  · rw [hyEnd, hrKeep outBase (by decide), hrKeep outSize (by decide), hqOut, hqSize]
    rfl
  · simpa only [hyMem, hqPtr, hqWords] using hrWords
  · intro i
    have ho : OutsideWords desc 7 (rankBase + i.val) := Or.inr (hDescBeforeRank.trans (Nat.le_add_right _ _))
    change y.mem (rankBase + i.val) = (s.rank i).val
    rw [hyMem, hrFrame _ ho]
    exact hqGrid i
  · intro a ha hd hg
    rw [hyMem, hrFrame _ hd, hqMem _ ha hg, hpMem, hzMem, hvMem, huMem]

private theorem selectorPrepLoop_execBounded {N j W L scratch cells desc ptr aCap aBase rankBase target : ℕ}
    {x : Data 53} (factors : List (SelectorFactor N j)) (hc : SelectorPrepCaps target aCap factors)
    (hW : 0 < W) (hWorkspace : SelectorPrepWorkspace W cells target aCap factors)
    (hScratch : scratch + cells ≤ desc) (hDesc : desc + 7 * factors.length ≤ rankBase)
    (hMeta : ptr + 2 * factors.length ≤ scratch) (hLeft : aBase + maskLength N aCap ≤ rankBase)
    (hRight : ∀ f ∈ factors, f.base + maskLength N f.cap ≤ scratch)
    (hFit : Fits W (selectorPrepPlan target aCap aBase rankBase factors hc).endAddr)
    (hBound : (selectorPrepPlan target aCap aBase rankBase factors hc).endAddr ≤ L)
    (hRegs : SelectorPrepRegisters N scratch desc ptr (ptr + 2 * factors.length) aBase aCap rankBase target x)
    (hOne : x.regs one = 1) (hMetadata : Block.HoldsList ptr (selectorFactorWords factors) x.mem)
    (hRows : SelectorFactorsAt factors x.mem) :
    let p := selectorPrepPlan target aCap aBase rankBase factors hc
    ∃ y, ExecBounded W L (.loop (.lt factorPtr factorEnd) selectorProductPrepStep) x y
        (selectorPrepTime target aCap factors - 1) ∧
      SelectorPrepRegisters N scratch (desc + 7 * factors.length) (ptr + 2 * factors.length)
        (ptr + 2 * factors.length) p.base p.cap p.endAddr target y ∧
      Block.HoldsList desc p.plan.words y.mem ∧ p.plan.HoldsPrepared y.mem ∧
      (∀ addr, OutsideWords scratch cells addr → OutsideWords desc (7 * factors.length) addr →
        OutsideWords rankBase (p.endAddr - rankBase) addr → y.mem addr = x.mem addr) := by
  induction factors generalizing aCap aBase rankBase desc ptr x with
  | nil =>
    have hStop : ¬ (Cond.lt factorPtr factorEnd).Holds x := by
      rw [Cond.holds_lt, hRegs.factor_eq, hRegs.factor_end_eq]
      simp
    have hRegs' : SelectorPrepRegisters N scratch (desc + 7 * ([] : List (SelectorFactor N j)).length)
        (ptr + 2 * ([] : List (SelectorFactor N j)).length) (ptr + 2 * ([] : List (SelectorFactor N j)).length)
        aBase aCap rankBase target x := by simpa using hRegs
    refine ⟨x, ExecBounded.loop_exit hStop, hRegs', Block.holdsList_nil _ _, ?_, fun _ _ _ _ => rfl⟩
    intro t ht
    change t ∈ ([] : List (FieldSelectorProductStage j)) at ht
    exact (List.not_mem_nil ht).elim
  | cons f tail ih =>
    let cCap := selectorPrepNextCap target aCap f.cap tail
    let s := selectorPrepStage aCap aBase rankBase cCap f hc.1
    let d := s.descriptor
    let nextRank := d.outBase + d.C
    let p := selectorPrepPlan target cCap d.outBase nextRank tail hc.2
    have hOut : d.outBase = rankBase + d.A * d.B := rfl
    have hRank : d.rankBase = rankBase := rfl
    have hNext : rankBase ≤ nextRank := by dsimp [nextRank]; omega
    have hScratchBelow : scratch ≤ rankBase := by omega
    have hRightTail (f' : SelectorFactor N j) (h : f' ∈ tail) : f'.base + maskLength N f'.cap ≤ scratch :=
      hRight f' (List.mem_cons_of_mem _ h)
    have hFar : nextRank ≤ p.endAddr := (selectorPrepPlan_geometry tail hc.2 (by rfl)
      (fun g hg => (hRightTail g hg).trans (hScratchBelow.trans hNext))).1
    have hFar' : rankBase ≤ p.endAddr := hNext.trans hFar
    have hFit' : Fits W p.endAddr := hFit
    have hBound' : p.endAddr ≤ L := hBound
    have hDesk : desc + 7 + 7 * tail.length ≤ rankBase := by simp only [List.length_cons] at hDesc; omega
    have hScratch' : scratch + cells ≤ desc + 7 := hScratch.trans (Nat.le_add_right _ _)
    have hPtr' : ptr + 2 + 2 * tail.length = ptr + 2 * (f :: tail).length := by simp; omega
    have hMeta' : ptr + 2 + 2 * tail.length ≤ scratch := hPtr'.trans_le hMeta
    have hLimit' : desc + 7 ≤ rankBase := (Nat.le_add_right _ _).trans hDesk
    have hAdvance : ptr + 2 ≤ scratch := (Nat.le_add_right _ _).trans hMeta'
    have hCond : (Cond.lt factorPtr factorEnd).Holds x := by
      rw [Cond.holds_lt, hRegs.factor_eq, hRegs.factor_end_eq, ← hPtr']
      omega
    have hRead : Block.HoldsList ptr [f.base, f.cap] x.mem ∧
        Block.HoldsList (ptr + 2) (selectorFactorWords tail) x.mem := by
      exact Block.holdsList_append_iff.mp hMetadata
    obtain ⟨hSize, hCap, hB, hC, hWork⟩ := hWorkspace
    change selectorPrepScratchSpace N aCap f.cap cCap ≤ cells at hSize
    have hS : scratch + selectorPrepScratchSpace N aCap f.cap cCap ≤ desc := by omega
    obtain ⟨u, hu, huRegs, huOne, huD, huG, huM⟩ := selectorPrepStep_execBounded f tail hc.1 hW
      (hFit'.of_le (hAdvance.trans (hScratchBelow.trans hFar'))) (hFit'.of_le (hLimit'.trans hFar'))
      hCap hB hC (hFit'.of_le (hS.trans ((Nat.le_add_right _ _).trans hLimit' |>.trans hFar')))
      (hS.trans ((Nat.le_add_right _ _).trans hLimit')) (hFit'.of_le hFar) hRegs hOne hRead.1 hLimit'
      (hAdvance.trans (hScratchBelow.trans (hFar'.trans hBound'))) (hFar.trans hBound')
    change (∀ a, OutsideWords scratch (selectorPrepScratchSpace N aCap f.cap cCap) a →
        OutsideWords desc 7 a → OutsideWords rankBase (d.A * d.B) a → u.mem a = x.mem a) at huM
    have huMeta : Block.HoldsList (ptr + 2) (selectorFactorWords tail) u.mem := by
      apply hRead.2.frame
      intro addr ha hb
      rw [selectorFactorWords_length] at hb
      exact huM addr (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    have huRows : SelectorFactorsAt tail u.mem := by
      intro g hg i
      have hi := i.isLt
      have hb := hRightTail g hg
      exact (huM _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))).trans
        (hRows g (List.mem_cons_of_mem _ hg) i)
    have huRegs' : SelectorPrepRegisters N scratch (desc + 7) (ptr + 2) (ptr + 2 + 2 * tail.length)
        d.outBase cCap nextRank target u := hPtr'.symm ▸ huRegs
    obtain ⟨y, hy, hyRegs, hyD, hyPrepared, hyM⟩ := ih hc.2 hWork hScratch'
      (hDesk.trans hNext) hMeta' (by rfl) hRightTail hFit' hBound' huRegs' huOne huMeta huRows
    have hDescEq : desc + 7 + 7 * tail.length = desc + 7 * (f :: tail).length := by simp; omega
    have hStopRegs : SelectorPrepRegisters N scratch (desc + 7 * (f :: tail).length)
        (ptr + 2 * (f :: tail).length) (ptr + 2 * (f :: tail).length) p.base p.cap p.endAddr target y := by
      rw [← hDescEq, ← hPtr']
      exact hyRegs
    refine ⟨y, (ExecBounded.loop_iter hCond hu hy).mono ?_, hStopRegs, ?_, ?_, ?_⟩
    · have hPos : 1 ≤ selectorPrepTime target cCap tail := by
        cases tail <;> simp only [selectorPrepTime] <;> omega
      change selectorPrepStepTime N aCap f.cap cCap + (selectorPrepTime target cCap tail - 1) + 2 ≤
        selectorPrepStepTime N aCap f.cap cCap + 2 + selectorPrepTime target cCap tail - 1
      omega
    · change Block.HoldsList desc (d.words ++ p.plan.words) y.mem
      apply Block.holdsList_append_iff.mpr
      refine ⟨huD.frame ?_, hyD⟩
      intro a ha hb
      change a < desc + 7 at hb
      exact hyM a (Or.inr (hScratch.trans ha)) (Or.inl hb) (Or.inl (by omega))
    · change ∀ t ∈ s :: p.plan.stages, _
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · refine ⟨?_, ?_⟩
        · intro i
          have hi := i.isLt
          have hb := hRight f List.mem_cons_self
          change i.val < maskLength N f.cap at hi
          change y.mem (f.base + i.val) = stageWord j (f.coefficients i)
          trans x.mem (f.base + i.val)
          · exact (hyM _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))).trans
              (huM _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
          · exact hRows f List.mem_cons_self i
        · intro i
          have hi : i.val < d.A * d.B := i.isLt
          change y.mem (rankBase + i.val) = (s.rank i).val
          have hDescCell : desc + 7 + 7 * tail.length ≤ rankBase + i.val := by omega
          have hScratchCell : scratch + cells ≤ rankBase + i.val := by omega
          have hEarlier : rankBase + i.val < nextRank := by dsimp [nextRank]; omega
          exact (hyM _ (Or.inr hScratchCell) (Or.inr hDescCell) (Or.inl hEarlier)).trans (huG i)
      · exact hyPrepared t ht
    · intro addr hs hd hr
      change OutsideWords rankBase (p.endAddr - rankBase) addr at hr
      unfold OutsideWords at hs hd hr
      have h1 : OutsideWords (desc + 7) (7 * tail.length) addr := by unfold OutsideWords; omega
      have h2 : OutsideWords nextRank (p.endAddr - nextRank) addr := by unfold OutsideWords; omega
      exact (hyM _ hs h1 h2).trans (huM _ (by unfold OutsideWords; omega)
        (by unfold OutsideWords; have h := Nat.le_add_right (desc + 7) (7 * tail.length); omega)
        (by unfold OutsideWords; dsimp [nextRank] at hFar; omega))

/-- Prepare all descriptors and immutable ranks while preserving the input coefficient rows.
The resulting plan can be passed to `fieldSelectorProductsCode`. -/
theorem selectorProductPrepCode_execBounded {N j W L scratch cells desc ptr aCap aBase rankBase target : ℕ}
    {x : Data 53} (factors : List (SelectorFactor N j)) (hc : SelectorPrepCaps target aCap factors)
    (hW : 0 < W) (hWorkspace : SelectorPrepWorkspace W cells target aCap factors)
    (hScratch : scratch + cells ≤ desc) (hDesc : desc + 7 * factors.length ≤ rankBase)
    (hMeta : ptr + 2 * factors.length ≤ scratch) (hLeft : aBase + maskLength N aCap ≤ scratch)
    (hRight : ∀ f ∈ factors, f.base + maskLength N f.cap ≤ scratch)
    (hFit : Fits W (selectorPrepPlan target aCap aBase rankBase factors hc).endAddr)
    (hBound : (selectorPrepPlan target aCap aBase rankBase factors hc).endAddr ≤ L)
    (hRegs : SelectorPrepRegisters N scratch desc ptr (ptr + 2 * factors.length) aBase aCap rankBase target x)
    (hMetadata : Block.HoldsList ptr (selectorFactorWords factors) x.mem) (hRows : SelectorFactorsAt factors x.mem) :
    let p := selectorPrepPlan target aCap aBase rankBase factors hc
    ∃ y, ExecBounded W L selectorProductPrepCode x y (selectorPrepTime target aCap factors) ∧
      SelectorPrepRegisters N scratch (desc + 7 * factors.length) (ptr + 2 * factors.length)
        (ptr + 2 * factors.length) p.base p.cap p.endAddr target y ∧
      p.plan.Layout W L desc ∧ Block.HoldsList desc p.plan.words y.mem ∧ p.plan.HoldsPrepared y.mem ∧
      (∀ addr, OutsideWords scratch cells addr → OutsideWords desc (7 * factors.length) addr →
        OutsideWords rankBase (p.endAddr - rankBase) addr → y.mem addr = x.mem addr) := by
  let u := x.set one 1
  have hu : ExecBounded W L (.op (.const one 1) : Code Basis.standard 53) x u 1 :=
    ExecBounded.const (Nat.one_lt_two_pow hW.ne')
  have huOne : u.regs one = 1 := Data.set_regs_self _ _ _
  have huRegs : SelectorPrepRegisters N scratch desc ptr (ptr + 2 * factors.length) aBase aCap rankBase target u := by
    obtain ⟨hN, hS, hD, hP, hE, hB, hC, hA, hR, hT⟩ := hRegs
    constructor <;> rw [Data.set_regs_of_ne (by decide)] <;> assumption
  have hAbove : scratch ≤ rankBase := by omega
  have hRight' (f : SelectorFactor N j) (hf : f ∈ factors) := (hRight f hf).trans hAbove
  obtain ⟨y, hy, hyRegs, hyDesc, hyPrepared, hyMem⟩  := selectorPrepLoop_execBounded factors hc hW hWorkspace
    hScratch hDesc hMeta (hLeft.trans hAbove) hRight hFit hBound huRegs huOne hMetadata hRows
  have hPos : 1 ≤ selectorPrepTime target aCap factors := by
    cases factors <;> simp only [selectorPrepTime] <;> omega
  exact ⟨y, (hu.seq hy).mono (by omega), hyRegs,
    selectorPrepPlan_layout factors hc (hLeft.trans hAbove) hRight' hDesc hFit hBound, hyDesc, hyPrepared, hyMem⟩

/-- Prepare all descriptors and immutable ranks while preserving the input coefficient rows.
The resulting plan can be passed to `fieldSelectorProductsCode`. -/
theorem selectorProductPrepCode_execWithin {N j W L scratch cells desc ptr aCap aBase rankBase target : ℕ}
    {x : Data 53} (factors : List (SelectorFactor N j)) (hc : SelectorPrepCaps target aCap factors)
    (hW : 0 < W) (hWorkspace : SelectorPrepWorkspace W cells target aCap factors)
    (hScratch : scratch + cells ≤ desc) (hDesc : desc + 7 * factors.length ≤ rankBase)
    (hMeta : ptr + 2 * factors.length ≤ scratch) (hLeft : aBase + maskLength N aCap ≤ scratch)
    (hRight : ∀ f ∈ factors, f.base + maskLength N f.cap ≤ scratch)
    (hFit : Fits W (selectorPrepPlan target aCap aBase rankBase factors hc).endAddr)
    (hBound : (selectorPrepPlan target aCap aBase rankBase factors hc).endAddr ≤ L)
    (hRegs : SelectorPrepRegisters N scratch desc ptr (ptr + 2 * factors.length) aBase aCap rankBase target x)
    (hMetadata : Block.HoldsList ptr (selectorFactorWords factors) x.mem) (hRows : SelectorFactorsAt factors x.mem) :
    let p := selectorPrepPlan target aCap aBase rankBase factors hc
    ∃ y, ExecWithin W selectorProductPrepCode x y (selectorPrepTime target aCap factors) ∧
      SelectorPrepRegisters N scratch (desc + 7 * factors.length) (ptr + 2 * factors.length)
        (ptr + 2 * factors.length) p.base p.cap p.endAddr target y ∧
      p.plan.Layout W L desc ∧ Block.HoldsList desc p.plan.words y.mem ∧ p.plan.HoldsPrepared y.mem ∧
      (∀ addr, OutsideWords scratch cells addr → OutsideWords desc (7 * factors.length) addr →
        OutsideWords rankBase (p.endAddr - rankBase) addr → y.mem addr = x.mem addr) := by
  obtain ⟨y, hy, hPost⟩ := selectorProductPrepCode_execBounded factors hc hW hWorkspace
    hScratch hDesc hMeta hLeft hRight hFit hBound hRegs hMetadata hRows
  exact ⟨y, hy.toExecWithin, hPost⟩

end DesignPIR.Lib.SummariesAlt
