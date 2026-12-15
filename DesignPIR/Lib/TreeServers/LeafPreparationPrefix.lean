import DesignPIR.Lib.TreeServers.AnswerScratchSlices
import DesignPIR.Lib.TreeServers.PrepRegionSource

/-! Prepare the shared component geometry and field header at a leaf callback. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM RamKit Summaries SummariesAlt Tables TreeBuild TreeMain

private abbrev prefixDecoder : Fin 144 → Fin 166 := Fin.castAdd 22
private abbrev prefixHeader (i : Fin 7) : Fin 166 := (i.natAdd 144).castAdd 15
private abbrev prefixArithmetic : Fin 15 → Fin 166 := Fin.natAdd 151
private abbrev prefixSlices : Fin 5 → Fin 166 := prefixArithmetic ∘ Fin.castAdd 10
private abbrev prefixStageModuli : Fin 9 → Fin 166 := prefixArithmetic ∘ Fin.castAdd 6

/-- The fold and its already-split component slot remain available to the
continuation. The new bank contains 144 decoder, seven header, and 15
arithmetic registers in that order. -/
structure LeafPreparationBanks (r : ℕ) where
  fold : Fin 64 → Fin r
  component : Fin r
  work : Fin 166 → Fin r
  workInjective : work.Injective
  foldSeparate : ∀ i k, fold i ≠ work k
  componentSeparate : ∀ k, component ≠ work k

def leafPreparationDecoderBank {r : ℕ} (banks : LeafPreparationBanks r) : Fin 144 → Fin r :=
  banks.work ∘ prefixDecoder

def leafPreparationHeaderBank {r : ℕ} (banks : LeafPreparationBanks r) : Fin 7 → Fin r :=
  banks.work ∘ prefixHeader

def leafPreparationValidityReg {r : ℕ} (banks : LeafPreparationBanks r) : Fin r :=
  leafPreparationDecoderBank banks 94

private abbrev prefixInputSources {r : ℕ} (banks : LeafPreparationBanks r) : Fin 6 → Fin r :=
  ![banks.fold 10, banks.component, banks.fold 5, banks.fold 26, banks.fold 30, banks.fold 31]

private abbrev prefixInputDestinations : Fin 6 → Fin 166 :=
  ![prefixDecoder 129, prefixDecoder 130, prefixDecoder 131, prefixArithmetic 0, prefixArithmetic 1, prefixArithmetic 2]

private def leafPreparationInputCode {r : ℕ} (banks : LeafPreparationBanks r) : Code Basis.standard r :=
  copyBank (prefixInputSources banks) (banks.work ∘ prefixInputDestinations) (banks.fold 5)

private def leafPreparationLayoutCode (jStar : ℕ) : Code Basis.standard 166 :=
  .seq (.op (.copy (prefixHeader 0) (prefixDecoder 129))) <|
  .seq (.op (.const (prefixHeader 2) (stageFieldDegree jStar))) <|
  .seq (.op (.copy (prefixHeader 3) (prefixArithmetic 3))) <|
  .seq (.op (.copy (prefixHeader 4) (prefixArithmetic 4))) <|
  .seq (.op (.copy (prefixHeader 5) (prefixArithmetic 3))) <|
  .seq (.op (.bin .add (prefixHeader 6) (prefixArithmetic 3) (prefixArithmetic 4)))
    (.op (.copy (prefixDecoder 128) (prefixArithmetic 3)))

private def leafPreparationInitCode (jStar maxDepth : ℕ) : Code Basis.standard 166 :=
  .seq ((answerScratchSlicesCode (answerScratchSliceCount maxDepth)).rename prefixSlices)
    (leafPreparationLayoutCode jStar)

private structure LeafPreparationInit (jStar J slot H span : ℕ) (x : Data 166) : Prop where
  base : (x.comap prefixDecoder).regs 128 = H
  stage : (x.comap prefixDecoder).regs 129 = J
  slot : (x.comap prefixDecoder).regs 130 = slot
  one : (x.comap prefixDecoder).regs 131 = 1
  headerStage : x.regs (prefixHeader 0) = J
  degree : x.regs (prefixHeader 2) = stageFieldDegree jStar
  scratch : x.regs (prefixHeader 3) = H
  sliceWidth : x.regs (prefixHeader 4) = span
  headerBase : x.regs (prefixHeader 5) = H
  modulusBase : x.regs (prefixHeader 6) = H + span

private structure LeafPreparationSeeds (J slot n header words : ℕ) (x : Data 166) : Prop where
  stage : x.regs (prefixDecoder 129) = J
  slot : x.regs (prefixDecoder 130) = slot
  one : x.regs (prefixDecoder 131) = 1
  size : x.regs (prefixArithmetic 0) = n
  header : x.regs (prefixArithmetic 1) = header
  words : x.regs (prefixArithmetic 2) = words

private theorem leaf_preparation_input_execBounded {r W L J slot n header words : ℕ}
    (banks : LeafPreparationBanks r) {x : Data r}
    (hJ : x.regs (banks.fold 10) = J) (hSlot : x.regs banks.component = slot)
    (hOne : x.regs (banks.fold 5) = 1) (hN : x.regs (banks.fold 26) = n)
    (hHeader : x.regs (banks.fold 30) = header) (hWords : x.regs (banks.fold 31) = words) :
    ∃ y, ExecBounded W L (leafPreparationInputCode banks) x y 7 ∧
      LeafPreparationSeeds J slot n header words (y.comap banks.work) ∧ y.mem = x.mem ∧
      ∀ i, (∀ k, banks.work k ≠ i) → y.regs i = x.regs i := by
  have hd : Function.Injective prefixInputDestinations := by decide
  have hs (i j : Fin 6) : prefixInputSources banks i ≠ (banks.work ∘ prefixInputDestinations) j := by
    fin_cases i
    · exact banks.foldSeparate 10 _
    · exact banks.componentSeparate _
    · exact banks.foldSeparate 5 _
    · exact banks.foldSeparate 26 _
    · exact banks.foldSeparate 30 _
    · exact banks.foldSeparate 31 _
  obtain ⟨y, hy, hm, hcopy, hkeep⟩ := copyBank_execBounded (B := Basis.standard)
    (prefixInputSources banks) (banks.work ∘ prefixInputDestinations) (banks.fold 5)
    (banks.workInjective.comp hd) hs W L x
  exact ⟨y, hy, ⟨(hcopy 0).trans hJ, (hcopy 1).trans hSlot, (hcopy 2).trans hOne,
    (hcopy 3).trans hN, (hcopy 4).trans hHeader, (hcopy 5).trans hWords⟩,
    hm, fun i hi => hkeep i (fun k => hi (prefixInputDestinations k))⟩

set_option maxHeartbeats 650000 in
private theorem leaf_preparation_layout_execBounded {W L jStar J slot H span : ℕ} {x : Data 166}
    (hJ : x.regs (prefixDecoder 129) = J) (hSlot : x.regs (prefixDecoder 130) = slot)
    (hOne : x.regs (prefixDecoder 131) = 1) (hH : x.regs (prefixArithmetic 3) = H)
    (hSpan : x.regs (prefixArithmetic 4) = span)
    (hFit : Fits W (H + span)) (hDegree : Fits W (stageFieldDegree jStar)) :
    ∃ y, ExecBounded W L (leafPreparationLayoutCode jStar) x y 7 ∧
      LeafPreparationInit jStar J slot H span y ∧ y.mem = x.mem := by
  obtain ⟨y, hy, hp, hm⟩ : ∃ y, Exec W (leafPreparationLayoutCode jStar) x y 7 ∧
      LeafPreparationInit jStar J slot H span y ∧ y.mem = x.mem := by
    unfold leafPreparationLayoutCode
    wram_exec [hJ, hSlot, hOne, hH, hSpan, hFit, hDegree]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
    all_goals wram_simp [hJ, hSlot, hOne, hH, hSpan, Data.comap_regs]
  exact ⟨y, (ExecBoundedExact.of_exec_regOnly (by repeat' constructor) hy).within, hp, hm⟩

private theorem leaf_preparation_init_execBounded {W L jStar maxDepth J slot n header words : ℕ}
    {x : Data 166} (hx : LeafPreparationSeeds J slot n header words x)
    (hCount : answerScratchSliceCount maxDepth ≤ n)
    (hFit : Fits W (header + 1 + words + n)) (hDegree : Fits W (stageFieldDegree jStar)) :
    ∃ y, ExecBounded W L (leafPreparationInitCode jStar maxDepth) x y 12 ∧
      LeafPreparationInit jStar J slot (header + 1 + words) (n / answerScratchSliceCount maxDepth) y ∧
      y.mem = x.mem := by
  let M := answerScratchSliceCount maxDepth
  have hM : 0 < M := by unfold M answerScratchSliceCount; omega
  have hInjective : Function.Injective prefixSlices :=
    (Fin.natAdd_injective 15 151).comp (Fin.castAdd_injective 5 10)
  obtain ⟨a, ha, ⟨haBase, haSpan, haMem, _⟩, haRegs⟩ := TreeMain.execBounded_rename_post
    hInjective (answer_scratch_slices_execBounded (x := x.comap prefixSlices) hM hCount
      hx.size hx.header hx.words hFit)
  have haDecode (i : Fin 144) : a.regs (prefixDecoder i) = x.regs (prefixDecoder i) := by
    apply haRegs
    intro k he
    have hi := congrArg Fin.val he
    change 151 + k.val = i.val at hi
    have := i.isLt
    omega
  have hSpan : n / M ≤ n := Nat.div_le_self n M
  obtain ⟨y, hy, hyInit, hyMem⟩ := leaf_preparation_layout_execBounded
    ((haDecode 129).trans hx.stage) ((haDecode 130).trans hx.slot) ((haDecode 131).trans hx.one)
    haBase haSpan (hFit.of_le (Nat.add_le_add_left hSpan _)) hDegree
  exact ⟨y, ha.seq hy, hyInit, hyMem.trans haMem⟩

private theorem prefix_arithmetic_outside {i : Fin 166} (h : i.val < 151) (k : Fin 15) :
    prefixArithmetic k ≠ i := by
  intro hEq
  have he := congrArg Fin.val hEq
  change 151 + k.val = i.val at he
  omega

private def leafDegreeModuliArgs : Code Basis.standard 166 :=
  .seq (.op (.copy (prefixArithmetic 0) (prefixDecoder 140))) <|
  .seq (.op (.bin .add (prefixArithmetic 1) (prefixHeader 0) (prefixDecoder 131))) <|
  .seq (.op (.const (prefixArithmetic 2) 4))
    (.op (.bin .mul (prefixArithmetic 1) (prefixArithmetic 2) (prefixArithmetic 1)))

private def leafStageModuliArgs : Code Basis.standard 166 :=
  .seq (.op (.copy (prefixArithmetic 1) (prefixHeader 6)))
    (.op (.bin .add (prefixArithmetic 2) (prefixHeader 0) (prefixDecoder 131)))

private def leafReadCutoffModulus (jStar : ℕ) : Code Basis.standard 166 :=
  .seq (.op (.const (prefixHeader 1) jStar)) <|
  .seq (.op (.bin .add (prefixHeader 1) (prefixHeader 6) (prefixHeader 1)))
    (.op (.load (prefixHeader 1) (prefixHeader 1)))

private def leafPreparationModuliCode (jStar : ℕ) : Code Basis.standard 166 :=
  .seq leafDegreeModuliArgs <|
  .seq (modulusTableCode.rename prefixArithmetic) <|
  .seq leafStageModuliArgs <|
  .seq (stageModulusTableCode.rename prefixStageModuli) (leafReadCutoffModulus jStar)

set_option maxHeartbeats 450000 in
private theorem leaf_degree_moduli_args_execBounded {W L J base : ℕ} {x : Data 166}
    (hBase : x.regs (prefixDecoder 140) = base) (hJ : x.regs (prefixHeader 0) = J)
    (hOne : x.regs (prefixDecoder 131) = 1) (hD : Fits W (stageFieldDegree J)) :
    ∃ y, ExecBounded W L leafDegreeModuliArgs x y 4 ∧
      (y.comap prefixArithmetic).regs 0 = base ∧ (y.comap prefixArithmetic).regs 1 = stageFieldDegree J ∧
      y.mem = x.mem ∧ ∀ i : Fin 166, i.val < 151 → y.regs i = x.regs i := by
  have hNext : Fits W (J + 1) := hD.of_le (by unfold stageFieldDegree; omega)
  have hFour : Fits W 4 := hD.of_le (by unfold stageFieldDegree; omega)
  have he : 4 * (J + 1) = stageFieldDegree J := rfl
  have hs : ∃ y, Exec W leafDegreeModuliArgs x y 4 ∧
      (y.comap prefixArithmetic).regs 0 = base ∧ (y.comap prefixArithmetic).regs 1 = stageFieldDegree J ∧
      y.mem = x.mem ∧ ∀ i : Fin 166, i.val < 151 → y.regs i = x.regs i := by
    unfold leafDegreeModuliArgs
    wram_exec [hBase, hJ, hOne, hD, hNext, hFour, he]
    refine ⟨?_, ?_, rfl, ?_⟩
    · wram_simp [Data.comap_regs, hBase]
    · wram_simp [Data.comap_regs, he]
    · intro i hi
      wram_simp [(prefix_arithmetic_outside hi 0).symm, (prefix_arithmetic_outside hi 1).symm,
        (prefix_arithmetic_outside hi 2).symm]
  obtain ⟨y, hy, hp⟩ := hs
  exact ⟨y, (ExecBoundedExact.of_exec_regOnly (by repeat' constructor) hy).within, hp⟩

set_option maxHeartbeats 350000 in
private theorem leaf_stage_moduli_args_execBounded {W L J src dst : ℕ} {x : Data 166}
    (hSrc : x.regs (prefixArithmetic 0) = src) (hDst : x.regs (prefixHeader 6) = dst)
    (hJ : x.regs (prefixHeader 0) = J) (hOne : x.regs (prefixDecoder 131) = 1) (hFit : Fits W (J + 1)) :
    ∃ y, ExecBounded W L leafStageModuliArgs x y 2 ∧
      (y.comap prefixStageModuli).regs 0 = src ∧ (y.comap prefixStageModuli).regs 1 = dst ∧
      (y.comap prefixStageModuli).regs 2 = J + 1 ∧
      y.mem = x.mem ∧ ∀ i : Fin 166, i.val < 151 → y.regs i = x.regs i := by
  have hs : ∃ y, Exec W leafStageModuliArgs x y 2 ∧
      (y.comap prefixStageModuli).regs 0 = src ∧ (y.comap prefixStageModuli).regs 1 = dst ∧
      (y.comap prefixStageModuli).regs 2 = J + 1 ∧
      y.mem = x.mem ∧ ∀ i : Fin 166, i.val < 151 → y.regs i = x.regs i := by
    unfold leafStageModuliArgs
    wram_exec [hDst, hJ, hOne, hFit]
    refine ⟨?_, ?_, ?_, rfl, ?_⟩
    · wram_simp [Data.comap_regs, prefixStageModuli]
      exact hSrc
    · wram_simp [Data.comap_regs, prefixStageModuli, hDst]
    · wram_simp [Data.comap_regs, prefixStageModuli, hJ, hOne]
    · intro i hi
      wram_simp [(prefix_arithmetic_outside hi 1).symm, (prefix_arithmetic_outside hi 2).symm]
  obtain ⟨y, hy, hp⟩ := hs
  exact ⟨y, (ExecBoundedExact.of_exec_regOnly (by repeat' constructor) hy).within, hp⟩

private theorem leaf_read_cutoff_modulus_execBounded {W L jStar base : ℕ} {x : Data 166}
    (hBase : x.regs (prefixHeader 6) = base) (hModulus : x.mem (base + jStar) = stageModulus jStar)
    (hFit : Fits W (base + jStar)) (hBelow : base + jStar < L) :
    ∃ y, ExecBounded W L (leafReadCutoffModulus jStar) x y 3 ∧
      y.regs (prefixHeader 1) = stageModulus jStar ∧ y.mem = x.mem ∧
      ∀ i, i ≠ prefixHeader 1 → y.regs i = x.regs i := by
  let a := x.set (prefixHeader 1) jStar
  let b := a.set (prefixHeader 1) (base + jStar)
  let y := b.set (prefixHeader 1) (stageModulus jStar)
  have ha : ExecBounded W L (.op (.const (prefixHeader 1) jStar) : Code Basis.standard 166) x a 1 :=
    ExecBounded.const (hFit.of_le (Nat.le_add_left ..))
  have hVal : BinOp.add.eval (a.regs (prefixHeader 6)) (a.regs (prefixHeader 1)) = base + jStar := by
    simp [a, Data.set, hBase, BinOp.eval, show prefixHeader 6 ≠ prefixHeader 1 by decide]
  have hb : ExecBounded W L (.op (.bin .add (prefixHeader 1) (prefixHeader 6) (prefixHeader 1)) : Code Basis.standard 166) a b 1 := by
    simpa only [hVal, b] using (ExecBounded.bin (w := W) (L := L) (x := a) (d := prefixHeader 1) (f := .add)
      (i := prefixHeader 6) (j := prefixHeader 1) (hVal.symm ▸ hFit))
  have hbAddr : b.regs (prefixHeader 1) = base + jStar := Data.set_regs_self ..
  have hy : ExecBounded (B := Basis.standard) W L (.op (.load (prefixHeader 1) (prefixHeader 1))) b y 1 := by
    simpa only [y, hbAddr, show b.mem = x.mem from rfl, hModulus] using
      (ExecBounded.load (B := Basis.standard) (w := W) (x := b) (d := prefixHeader 1) (a := prefixHeader 1)
        (hbAddr.symm ▸ hBelow))
  exact ⟨y, ha.seq (hb.seq hy), Data.set_regs_self .., rfl,
    fun i hi => by simp [y, b, a, Data.set, hi]⟩

private theorem leaf_preparation_moduli_execBounded {W L J jStar src dst : ℕ} {x : Data 166}
    (hJ : x.regs (prefixHeader 0) = J) (hOne : x.regs (prefixDecoder 131) = 1)
    (hSrc : x.regs (prefixDecoder 140) = src) (hDst : x.regs (prefixHeader 6) = dst)
    (hStage : jStar ≤ J) (hField : stageFieldDegree J < W)
    (hFit : Fits W L) (hSep : src + stageFieldDegree J < dst) (hEnd : dst + (J + 1) ≤ L) :
    ∃ y, ExecBounded W L (leafPreparationModuliCode jStar) x y
        (modulusTableTime (stageFieldDegree J) + stageModulusTableTime (J + 1) + 9) ∧
      y.regs (prefixHeader 1) = stageModulus jStar ∧
      DegreeModuliAt src (stageFieldDegree J) y.mem ∧ EntryModuliAt dst J y.mem ∧
      (∀ i : Fin 166, i.val < 151 → i ≠ prefixHeader 1 → y.regs i = x.regs i) ∧
      ∀ p < src, y.mem p = x.mem p := by
  have hSrcBelow : src + stageFieldDegree J < L := hSep.trans_le ((Nat.le_add_right ..).trans hEnd)
  have hSrcFit := hFit.of_le hSrcBelow.le
  have hDstFit := hFit.of_le hEnd
  have hDegreeFit : Fits W (stageFieldDegree J) := hField.trans Nat.lt_two_pow_self
  have hCountFit : Fits W (J + 1) := hDegreeFit.of_le (by unfold stageFieldDegree; omega)
  obtain ⟨a, ha, haSrc, haDeg, haMem, haRegs⟩ := leaf_degree_moduli_args_execBounded hSrc hJ hOne hDegreeFit
  obtain ⟨b, hb, ⟨hbModuli, hbFrame, hbSrc, _, _⟩, hbRegs⟩ := TreeMain.execBounded_rename_post
    (Fin.natAdd_injective 15 151) (modulus_table_code_execBounded (x := a.comap prefixArithmetic)
      hField hSrcFit hSrcBelow haSrc haDeg)
  have hbLow (i : Fin 166) (hi : i.val < 151) : b.regs i = x.regs i :=
    (hbRegs i (prefix_arithmetic_outside hi)).trans (haRegs i hi)
  obtain ⟨c, hc, hcSrc, hcDst, hcCount, hcMem, hcRegs⟩ := leaf_stage_moduli_args_execBounded hbSrc
    ((hbLow _ (by decide)).trans hDst) ((hbLow _ (by decide)).trans hJ) ((hbLow _ (by decide)).trans hOne) hCountFit
  have hDisjoint : DisjointWords dst (J + 1) (src + 1) (stageFieldDegree J) := Or.inr (by omega)
  have hStageBank : Function.Injective prefixStageModuli :=
    (Fin.natAdd_injective 15 151).comp (Fin.castAdd_injective 9 6)
  obtain ⟨d, hd, ⟨hdModuli, hdFrame, _, _, _⟩, hdRegs⟩ := TreeMain.execBounded_rename_post hStageBank
    (stage_modulus_table_code_execBounded (x := c.comap prefixStageModuli)
      hSrcFit hSrcBelow hDstFit hEnd hDisjoint hcSrc hcDst hcCount (hcMem.symm ▸ hbModuli))
  have hdLow (i : Fin 166) (hi : i.val < 151) : d.regs i = x.regs i :=
    (hdRegs i (fun k => prefix_arithmetic_outside hi (k.castAdd 6))).trans ((hcRegs i hi).trans (hbLow i hi))
  have hCutoffAddr : dst + jStar < L := (Nat.add_lt_add_left (Nat.lt_succ_of_le hStage) _).trans_le hEnd
  obtain ⟨y, hy, hyModulus, hyMem, hyRegs⟩ := leaf_read_cutoff_modulus_execBounded
    ((hdLow _ (by decide)).trans hDst) (hdModuli jStar hStage) (hFit.of_le hCutoffAddr.le) hCutoffAddr
  refine ⟨y, (ha.seq (hb.seq (hc.seq (hd.seq hy)))).mono (by omega), hyModulus, ?_, hyMem.symm ▸ hdModuli, ?_, ?_⟩
  · intro m hm hle
    rw [hyMem]
    have hBefore : src + m < dst := (Nat.add_le_add_left hle _).trans_lt hSep
    exact (hdFrame _ (Or.inl hBefore)).trans ((congrFun hcMem _).trans (hbModuli m hm hle))
  · intro i hlo hi
    exact (hyRegs i hi).trans (hdLow i hlo)
  · intro p hp
    rw [hyMem]
    refine (hdFrame p (Or.inl (by omega))).trans ((congrFun hcMem p).trans ((hbFrame p (Or.inl (by omega))).trans ?_))
    exact congrFun haMem p

/-- The component decoder and the selector provider share this fixed header.
Slot 1 is supplied separately after an occupied component's modulus lookup. -/
structure LeafPreparationHeaderAt {r : ℕ} (header : Fin 7 → Fin r) (J jStar H span : ℕ) (x : Data r) : Prop where
  initialStage : x.regs (header 0) = J
  degree : x.regs (header 2) = stageFieldDegree jStar
  scratchBase : x.regs (header 3) = H
  sliceWidth : x.regs (header 4) = span
  componentBase : x.regs (header 5) = H
  stageModuliBase : x.regs (header 6) = H + span

private theorem LeafPreparationHeaderAt.frame {r J jStar H span : ℕ} {header : Fin 7 → Fin r} {x y : Data r}
    (h : LeafPreparationHeaderAt header J jStar H span x)
    (hFrame : ∀ i : Fin 7, i ≠ 1 → y.regs (header i) = x.regs (header i)) :
    LeafPreparationHeaderAt header J jStar H span y :=
  ⟨(hFrame 0 (by decide)).trans h.initialStage, (hFrame 2 (by decide)).trans h.degree,
    (hFrame 3 (by decide)).trans h.scratchBase, (hFrame 4 (by decide)).trans h.sliceWidth,
    (hFrame 5 (by decide)).trans h.componentBase, (hFrame 6 (by decide)).trans h.stageModuliBase⟩

/-- Accepted ancestors and the two modulus tables remain available to the
selector and terminal callbacks. Unused padded slots leave the flag clear. -/
structure LeafPreparedComponent {r : ℕ} (decoder : Fin 144 → Fin r) (headerBank : Fin 7 → Fin r)
    (H J jStar count slot span : ℕ) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (origin x : Data r) : Prop where
  ancestors : PrepComponentAncestorsResult H J jStar count slot count trunc hStar (origin.comap decoder) (x.comap decoder)
  header : LeafPreparationHeaderAt headerBank J jStar H span x
  modulus : x.regs (decoder 94) = 1 → x.regs (headerBank 1) = stageModulus jStar ∧
    DegreeModuliAt (prepComponentModuliBase H J jStar count) (stageFieldDegree J) x.mem ∧
    EntryModuliAt (H + span) J x.mem

private theorem leaf_prepared_component_frame_origin {r H J jStar count slot span : ℕ}
    {decoder : Fin 144 → Fin r} {header : Fin 7 → Fin r} {trunc : Legacy.Statements.prop_truncation} {hStar : 1 ≤ jStar}
    {x y z : Data r} (h : LeafPreparedComponent decoder header H J jStar count slot span trunc hStar y z)
    (hMem : ∀ a < H, y.mem a = x.mem a) :
    LeafPreparedComponent decoder header H J jStar count slot span trunc hStar x z := by
  have hA := h.ancestors
  exact ⟨⟨hA.layout, hA.valid, hA.rows, hA.component, fun a ha => (hA.preservedPrefix a ha).trans (hMem a ha)⟩,
    h.header, h.modulus⟩

/-- The entire prepared ancestor state persists when later calls keep its
register bank and confine scratch writes to the modulus table or above. -/
theorem PrepComponentAncestorsResult.frame_before_moduli {H J jStar count slot done : ℕ}
    {trunc : Legacy.Statements.prop_truncation} {hStar : 1 ≤ jStar} {origin x y : Data 144}
    (h : PrepComponentAncestorsResult H J jStar count slot done trunc hStar origin x)
    (hRegs : ∀ i, y.regs i = x.regs i)
    (hMem : ∀ p < prepComponentModuliBase H J jStar count, y.mem p = x.mem p) :
    PrepComponentAncestorsResult H J jStar count slot done trunc hStar origin y := by
  have hLayout := h.layout
  have hBase : H + 6 * count ≤ prepComponentModuliBase H J jStar count := by
    unfold prepComponentModuliBase prepComponentCandidateBase prepComponentPathBase
    omega
  refine ⟨⟨(hRegs 128).trans hLayout.base, (hRegs 129).trans hLayout.stage,
    (hRegs 130).trans hLayout.index, (hRegs 131).trans hLayout.one,
    (hRegs 132).trans hLayout.preorderWords, (hRegs 133).trans hLayout.stackWords,
    (hRegs 134).trans hLayout.geometryWords, (hRegs 136).trans hLayout.stride,
    (hRegs 137).trans hLayout.pathBase, (hRegs 138).trans hLayout.headerBase,
    (hRegs 139).trans hLayout.descriptorBase, (hRegs 140).trans hLayout.moduliBase,
    (hRegs 141).trans hLayout.scalarBase⟩, ?_, ?_, ?_, ?_⟩
  · rw [hRegs 94]
    exact h.valid
  · intro i hi hv
    exact (h.rows i hi ((hRegs 94).symm.trans hv)).frame_before_moduli hMem
  · intro i f
    have hi := Nat.mul_le_mul_left 6 (Nat.succ_le_of_lt i.isLt)
    have hf := f.isLt
    exact (hMem _ ((by omega : H + 6 * i.val + f.val < H + 6 * count).trans_le hBase)).trans (h.component i f)
  · intro a ha
    exact (hMem a (ha.trans_le ((Nat.le_add_right ..).trans hBase))).trans (h.preservedPrefix a ha)

private def leafPreparationCoreCode (jStar count maxDepth : ℕ) : Code Basis.standard 166 :=
  .seq (leafPreparationInitCode jStar maxDepth) <|
  .seq ((prepComponentRowsCode jStar count).rename prefixDecoder) <|
  .seq ((prepComponentAncestorsCode jStar count).rename prefixDecoder) <|
  .branch (.eq (prefixDecoder 94) (prefixDecoder 131)) (leafPreparationModuliCode jStar)
    (.op (.copy (prefixDecoder 94) (prefixDecoder 94)))

/-- Run the common preparation after the fold has split its flattened index. -/
def leafPreparationPrefixCode {r : ℕ} (banks : LeafPreparationBanks r) (jStar count maxDepth : ℕ) :
    Code Basis.standard r :=
  .seq (leafPreparationInputCode banks) ((leafPreparationCoreCode jStar count maxDepth).rename banks.work)

/-- The rejected branch skips the two modulus-table loops. This bound also
covers the occupied branch, including all argument copies. -/
def leafPreparationPrefixTime (J count ancestorTime : ℕ) : ℕ :=
  64 + componentDecodeTime count + ((ancestorTime + 3) * count + 1) +
    modulusTableTime (stageFieldDegree J) + stageModulusTableTime (J + 1)

set_option maxHeartbeats 900000 in
private theorem leaf_preparation_core_execBounded {W L J jStar count maxDepth slot n header words T : ℕ}
    {x : Data 166} (hx : LeafPreparationSeeds J slot n header words x)
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (hStage : count * jStar < J) (hCount : 0 < count)
    (hJFit : Fits W J) (hSlot : slot < 2 ^ componentBits J jStar count)
    (hComponent : Fits W (2 ^ componentBits J jStar count))
    (hWidth : lagrangeWidth J < W) (hField : stageFieldDegree J < W)
    (hShift : ∀ i : Fin count, Fits W (alphabetBits jStar i.val * lagrangeWidth (J - i.val * jStar)))
    (hTime : ∀ i : Fin count, 11 + (22 + readComponentGeometryTime jStar (J - i.val * jStar - jStar) +
      (6 * lagrangeWidth (J - i.val * jStar) + 24)) ≤ T)
    (hSize : answerScratchSliceCount maxDepth ≤ n) (hFit : Fits W L) :
    let H := header + 1 + words
    let span := n / answerScratchSliceCount maxDepth
    H + n ≤ L → prepComponentWorkspaceEnd H J jStar count ≤ H + span → J + 1 ≤ span →
    ∃ y, ExecBounded W L (leafPreparationCoreCode jStar count maxDepth) x y
        (57 + componentDecodeTime count + ((T + 3) * count + 1) +
          modulusTableTime (stageFieldDegree J) + stageModulusTableTime (J + 1)) ∧
      LeafPreparedComponent prefixDecoder prefixHeader H J jStar count slot span trunc hStar x y := by
  dsimp only
  let H := header + 1 + words
  let M := answerScratchSliceCount maxDepth
  let span := n / M
  let src := prepComponentModuliBase H J jStar count
  let dst := H + span
  intro hEnd hWorkspace hStageRoom
  change H + n ≤ L at hEnd
  change prepComponentWorkspaceEnd H J jStar count ≤ dst at hWorkspace
  change J + 1 ≤ span at hStageRoom
  have hCutoff : jStar ≤ J := (Nat.le_mul_of_pos_left _ hCount).trans hStage.le
  have hDegreeFit : Fits W (stageFieldDegree jStar) :=
    (show stageFieldDegree jStar ≤ stageFieldDegree J by unfold stageFieldDegree; omega).trans_lt
      (hField.trans Nat.lt_two_pow_self)
  have hSpan : span ≤ n := Nat.div_le_self ..
  have hDst : dst ≤ L := (Nat.add_le_add_left hSpan H).trans hEnd
  have hModuliEnd : src + stageFieldDegree J < dst := by
    have hScalar : prepComponentScalarBase H J jStar count ≤ prepComponentWorkspaceEnd H J jStar count := by
      unfold prepComponentWorkspaceEnd
      omega
    have hd : prepComponentScalarBase H J jStar count = src + (stageFieldDegree J + 1) := rfl
    exact (show src + stageFieldDegree J < prepComponentScalarBase H J jStar count by rw [hd]; omega).trans_le
      (hScalar.trans hWorkspace)
  have hRowsEnd : H + 6 * count ≤ src := by
    unfold src prepComponentModuliBase prepComponentCandidateBase prepComponentPathBase
    omega
  have hSrcBelow : src ≤ L := (Nat.le_add_right ..).trans (hModuliEnd.le.trans hDst)
  have hM : 2 ≤ M := by unfold M answerScratchSliceCount; omega
  have hSpanDouble : 2 * span ≤ n := (Nat.mul_le_mul_right span hM).trans (answer_scratch_slices_words_le n M)
  have hDstEnd : dst + (J + 1) ≤ L := by
    dsimp only [dst]
    omega
  obtain ⟨a, ha, haReady, haMem⟩ := leaf_preparation_init_execBounded (maxDepth := maxDepth)
    hx hSize (hFit.of_le hEnd) hDegreeFit
  have hDecoder : Function.Injective prefixDecoder := Fin.castAdd_injective 144 22
  obtain ⟨b, hb, ⟨hbLayout, hbValid, hbRows, hbMem⟩, hbRegs⟩ := TreeMain.execBounded_rename_post hDecoder
    (prep_component_rows_code_execBounded hStage.le hCount haReady.base haReady.stage haReady.slot haReady.one
      hJFit hSlot hComponent (hFit.of_le (hWorkspace.trans hDst)) hFit (hRowsEnd.trans hSrcBelow))
  have hField' : 2 * J + 2 < W := by unfold stageFieldDegree at hField; omega
  obtain ⟨c, hc, hcRows, hcRegs⟩ := TreeMain.execBounded_rename_post hDecoder
    (prep_component_ancestors_ready_execBounded trunc hStar hbLayout hbValid hStage hWidth hField'
      hShift hComponent hFit hSrcBelow hbRows hTime)
  have hHeaderKeep (i : Fin 7) (k : Fin 144) : prefixDecoder k ≠ prefixHeader i := by
    intro h
    have he := congrArg Fin.val h
    change k.val = 144 + i.val at he
    have := k.isLt
    omega
  have hcHeader (i : Fin 7) : c.regs (prefixHeader i) = a.regs (prefixHeader i) :=
    (hcRegs _ (hHeaderKeep i)).trans (hbRegs _ (hHeaderKeep i))
  have haHeader : LeafPreparationHeaderAt prefixHeader J jStar H span a :=
    ⟨haReady.headerStage, haReady.degree, haReady.scratch, haReady.sliceWidth, haReady.headerBase, haReady.modulusBase⟩
  have hcHeaderAt := haHeader.frame (fun i _ => hcHeader i)
  have hcAncestors : PrepComponentAncestorsResult H J jStar count slot count trunc hStar
      (x.comap prefixDecoder) (c.comap prefixDecoder) :=
    ⟨hcRows.layout, hcRows.valid, hcRows.rows, hcRows.component, fun p hp =>
      (hcRows.preservedPrefix p hp).trans ((hbMem p (Or.inl hp)).trans (congrFun haMem p))⟩
  have hCond : (Cond.eq (prefixDecoder 94) (prefixDecoder 131)).Holds c ↔ c.regs (prefixDecoder 94) = 1 := by
    have he : c.regs (prefixDecoder 131) = 1 := hcRows.layout.one
    rw [Cond.holds_eq, he]
  by_cases hv : c.regs (prefixDecoder 94) = 1
  · obtain ⟨y, hy, hyCutoff, hyDegree, hyModuli, hyRegs, hyMem⟩ := leaf_preparation_moduli_execBounded
      hcHeaderAt.initialStage hcRows.layout.one hcRows.layout.moduliBase hcHeaderAt.stageModuliBase
      hCutoff hField hFit hModuliEnd hDstEnd
    have hKeep (k : Fin 144) : (y.comap prefixDecoder).regs k = (c.comap prefixDecoder).regs k := by
      have hk : (prefixDecoder k).val < 151 := k.isLt.trans (by decide)
      exact hyRegs _ hk (hHeaderKeep 1 k)
    have hHeader (i : Fin 7) (hi : i ≠ 1) : y.regs (prefixHeader i) = c.regs (prefixHeader i) := by
      have hVal : (prefixHeader i).val < 151 := Nat.add_lt_add_left i.isLt _
      apply hyRegs _ hVal
      intro he
      exact hi (Fin.ext (Nat.add_left_cancel (congrArg Fin.val he)))
    have hRun := ha.seq (hb.seq (hc.seq (hy.branch_pos
      (neg := .op (.copy (prefixDecoder 94) (prefixDecoder 94))) (hCond.mpr hv))))
    refine ⟨y, hRun.mono ?_,
      ⟨hcAncestors.frame_before_moduli hKeep hyMem, hcHeaderAt.frame hHeader, fun _ => ⟨hyCutoff, hyDegree, hyModuli⟩⟩⟩
    omega
  · have hIdle : ExecBounded W L (.op (.copy (prefixDecoder 94) (prefixDecoder 94)) : Code Basis.standard 166) c c 1 := by
      simpa only [Data.set, Function.update_eq_self] using
        (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := c) (d := prefixDecoder 94) (s := prefixDecoder 94))
    have hRun := ha.seq (hb.seq (hc.seq (hIdle.branch_neg (pos := leafPreparationModuliCode jStar) (hv ∘ hCond.mp))))
    exact ⟨c, hRun.mono (by omega), hcAncestors, hcHeaderAt, fun he => (hv he).elim⟩

set_option maxHeartbeats 650000 in
/-- Starting from the registers of the split fold, prepare the component and
field header while retaining the fold input, current answer, and remainder. -/
theorem leaf_preparation_prefix_execBounded {r W L n jStar level maxDepth T : ℕ}
    (banks : LeafPreparationBanks r) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    {mode : ServerSetupMode} {input : List ℕ} {value : ℕ → TwoServers.Contribution (answerLeafLength n jStar level)}
    {i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level)} {x : Data r}
    (hx : LeafScalarFrame (W := W) banks.fold mode input value i x)
    (hSlot : x.regs banks.component = i.divNat.val) (hW : 0 < W) :
    let J := firstTreeStage n
    let H := answerLeafScratchBase mode W n jStar level
    let count := level + 1
    let span := n / answerScratchSliceCount maxDepth
    count * jStar < J → Fits W J → Fits W (answerLeafComponents n jStar level) →
    lagrangeWidth J < W → stageFieldDegree J < W →
    (∀ k : Fin count, Fits W (alphabetBits jStar k.val * lagrangeWidth (J - k.val * jStar))) →
    (∀ k : Fin count, 11 + (22 + readComponentGeometryTime jStar (J - k.val * jStar - jStar) +
      (6 * lagrangeWidth (J - k.val * jStar) + 24)) ≤ T) →
    answerScratchSliceCount maxDepth ≤ n → Fits W L → H + n ≤ L →
    prepComponentWorkspaceEnd H J jStar count ≤ H + span → J + 1 ≤ span →
    ∃ y, ExecBounded W L (leafPreparationPrefixCode banks jStar count maxDepth) x y
        (leafPreparationPrefixTime J count T) ∧
      LeafScalarFrame (W := W) banks.fold mode input value i y ∧ y.regs banks.component = i.divNat.val ∧
      LeafPreparedComponent (leafPreparationDecoderBank banks) (leafPreparationHeaderBank banks)
        H J jStar count i.divNat.val span trunc hStar x y := by
  dsimp only
  intro hStage hJFit hComp hWidth hField hShift hTime hSize hFit hEnd hWork hStageRoom
  let J := firstTreeStage n
  let H := answerLeafScratchBase mode W n jStar level
  let span := n / answerScratchSliceCount maxDepth
  let count := level + 1
  have hs := hx.input_frame.registers
  obtain ⟨a, ha, haSeeds, haMem, haRegs⟩ := leaf_preparation_input_execBounded (W := W) (L := L) banks
    hs.stage hSlot hx.fold_regs.increment_eq hs.databaseLength hs.header hs.answerWords
  obtain ⟨y, hy, hyReady, hyRegs⟩ := TreeMain.execBounded_rename_post banks.workInjective
    (leaf_preparation_core_execBounded haSeeds trunc hStar hStage (Nat.succ_pos _) hJFit i.divNat.isLt
      hComp hWidth hField hShift hTime hSize hFit hEnd hWork hStageRoom)
  have hyHeader : LeafPreparationHeaderAt (leafPreparationHeaderBank banks) J jStar H span y :=
    ⟨hyReady.header.initialStage, hyReady.header.degree, hyReady.header.scratchBase,
      hyReady.header.sliceWidth, hyReady.header.componentBase, hyReady.header.stageModuliBase⟩
  have hyPrepared : LeafPreparedComponent (leafPreparationDecoderBank banks) (leafPreparationHeaderBank banks)
      H J jStar count i.divNat.val span trunc hStar a y := ⟨hyReady.ancestors, hyHeader, hyReady.modulus⟩
  have hyOut (k : Fin r) (hk : ∀ j, banks.work j ≠ k) : y.regs k = x.regs k := (hyRegs k hk).trans (haRegs k hk)
  have hPrepared := leaf_prepared_component_frame_origin hyPrepared (fun p _ => congrFun haMem p)
  have hFrame := hx.frame_scratch hW (fun j _ => hyOut _ (fun k => (banks.foldSeparate j k).symm))
    hPrepared.ancestors.preservedPrefix
  have hRun := ha.seq hy
  refine ⟨y, hRun.mono ?_, hFrame,
    (hyOut _ (fun k => (banks.componentSeparate k).symm)).trans hSlot, hPrepared⟩
  unfold leafPreparationPrefixTime
  omega

/-- The runtime validity flag is exactly membership in the canonical padded
leaf layout, including for slots whose early ancestors are occupied. -/
theorem LeafPreparedComponent.occupied_iff {r n J jStar level j H span : ℕ}
    {decoder : Fin 144 → Fin r} {header : Fin 7 → Fin r} {origin x : Data r}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    {u : TaskAt n J jStar level j} (hj : jStar < j)
    (hu : CanonicalTaskAncestry (configuration tower trunc hStar) u)
    (slot : Fin (2 ^ componentBits J jStar (level + 1)))
    (h : LeafPreparedComponent decoder header H J jStar (level + 1) slot.val span trunc hStar origin x) :
    let cfg := configuration tower trunc hStar
    x.regs (decoder 94) = 1 ↔
      Fin.cast (component_count_eq_two_pow ..).symm slot ∈ Set.range (u.leafLayout cfg hj).componentCoord := by
  dsimp only
  let cfg := configuration tower trunc hStar
  have hs := canonical_component_slot_accepted_iff tower trunc hStar (hu.child hj) slot.val
  constructor
  · intro hv
    obtain ⟨⟨κ, p⟩, he⟩ := hs.mpr ⟨slot.isLt, fun k => h.ancestors.valid.mp hv k k.isLt⟩
    exact ⟨(κ, p), Fin.ext he⟩
  · rintro ⟨⟨κ, p⟩, he⟩
    exact h.ancestors.valid.mpr fun k hk => (hs.mp ⟨(κ, p), congrArg Fin.val he⟩).2 ⟨k, hk⟩

end DesignPIR.Lib.TreeServers
