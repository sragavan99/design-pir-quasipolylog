import DesignPIR.Lib.TreeServers.SelectorCompletedWord
import DesignPIR.Lib.TreeServers.RecordForward

/-! Build and verify a terminal word's compatible parent completion. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM RamKit Tables Summaries SummariesAlt

/-- Convert the assignment producer's pointwise result to an array for the
bounded packed-record calculation. -/
theorem RegionAssignmentsAt.holds_packed_assignment_words {base : ℕ}
    {pairs : List (ℕ × ℕ)} {before after : ℕ → ℕ} (h : RegionAssignmentsAt base pairs before after) :
    Block.HoldsList base (packedAssignmentWords pairs) after := by
  induction pairs generalizing base before with
  | nil => exact Block.holdsList_nil base after
  | cons p ps ih =>
    change Block.HoldsList base ([p.1, p.2] ++ packedAssignmentWords ps) after
    rw [Block.holdsList_append_iff]
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · simpa [Block.read] using h.position 0 (by simp)
      · simpa [Block.read] using h.letter 0 (by simp)
    · change Block.HoldsList (base + 2) (packedAssignmentWords ps) after
      apply ih (before := after)
      constructor
      · intro i hi
        have hh := h.position (i + 1) (by simpa using hi)
        rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_cons_succ] at hh
        rw [show base + 2 + 2 * i = base + 2 * (i + 1) by omega, List.getD_eq_getElem _ _ hi]
        exact hh
      · intro i hi
        have hh := h.letter (i + 1) (by simpa using hi)
        rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_cons_succ] at hh
        rw [show base + 2 + 2 * i + 1 = base + 2 * (i + 1) + 1 by omega, List.getD_eq_getElem _ _ hi]
        exact hh
      · intro _ _
        rfl

private abbrev completionAssignmentBank : Fin 18 → Fin 27 := Fin.castAdd 9
private abbrev completionPackBank : Fin 9 → Fin 27 := Fin.natAdd 18

private def completionPackArgs : Code Basis.standard 27 :=
  .seq (.op (.copy 18 0)) (.seq (.op (.copy 19 8)) (.op (.copy 20 4)))

/-- Produce the shared/terminal pairs and pack them into the parent record in
register 21. The input registers 0–7 use the assignment producer's layout. -/
def terminalCompletionCode : Code Basis.standard 27 :=
  .seq (regionAssignmentsCode.rename completionAssignmentBank) <|
    .seq completionPackArgs (packAssignmentCode.rename completionPackBank)

theorem terminal_completion_code_execBounded {W L base geom count width m terminal mask shared : ℕ}
    {positions : ℕ → ℕ} {x : Data 27} (hW : 0 < W)
    (call : RegionAssignmentsCall W base geom count width m terminal mask shared positions
      (x.comap completionAssignmentBank))
    (hGeom : geom + count ≤ L) (hPairs : base + 2 * (count + width) ≤ L)
    (hpos : ∀ i < count, positions i < width) :
    let pairs := regionAssignments positions terminal mask shared m count width
    ∃ y, ExecBounded W L terminalCompletionCode x y
        (regionAssignmentsTime count width + 10 * (count + width) + 8) ∧
      y.regs 21 = packedAssignmentWord m pairs ∧ RegionAssignmentsAt base pairs x.mem y.mem ∧
      ∀ i : Fin 8, y.regs (completionAssignmentBank (i.castAdd 10)) =
        x.regs (completionAssignmentBank (i.castAdd 10)) := by
  intro pairs
  obtain ⟨u, hu, ⟨huCount, huPairs, huInput⟩, _⟩ :=
    TreeMain.execBounded_rename_post (x := x) (Fin.castAdd_injective 18 9)
      (region_assignments_code_execBounded call hGeom hPairs)
  let a := u.set 18 (u.regs 0)
  let b := a.set 19 (a.regs 8)
  let v := b.set 20 (b.regs 4)
  have hvRun : ExecBounded W L completionPackArgs u v 3 :=
    ExecBounded.copy.seq (ExecBounded.copy.seq ExecBounded.copy)
  have hv18 : v.regs 18 = base := by
    simp only [v, b, a, Data.set]
    exact (huInput 0).trans call.pairBase_reg
  have hv19 : v.regs 19 = pairs.length := by
    simpa [v, b, a, Data.set] using huCount
  have hv20 : v.regs 20 = m := by
    simp only [v, b, a, Data.set]
    exact (huInput 4).trans call.letterBits_reg
  have hLen : pairs.length ≤ count + width := by
    simpa [pairs, regionAssignments] using shared_rank_le mask width
  have hfit := call.pair_fits.of_le (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hLen) base)
  have hbelow := (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hLen) base).trans hPairs
  have hArgs (p : ℕ × ℕ) (hp : p ∈ pairs) : Fits W (m * p.1) ∧ Fits W (p.2 <<< (m * p.1)) := by
    apply packed_assignment_args_fit ((Nat.mul_le_mul_left m (le_max_right count width)).trans call.total_bits)
    · rcases mem_region_assignments.mp hp with ⟨i, hi, rfl⟩ | ⟨j, hj, -, rfl⟩
      · exact hpos i hi
      · exact hj
    · rcases mem_region_assignments.mp hp with ⟨i, -, rfl⟩ | ⟨j, -, -, rfl⟩ <;> exact record_digit_lt ..
  obtain ⟨y, hy, ⟨hyValue, hyMem⟩, hyOuter⟩ :=
    TreeMain.execBounded_rename_post (x := v) (Fin.natAdd_injective 9 18)
      (pack_assignment_code_execBounded (x := v.comap completionPackBank)
        pairs hW hv18 hv19 hv20 huPairs.holds_packed_assignment_words hfit hbelow hArgs)
  refine ⟨y, (hu.seq (hvRun.seq hy)).mono (by omega), hyValue, ?_, ?_⟩
  · exact hyMem.symm ▸ huPairs
  · intro i
    let k := completionAssignmentBank (i.castAdd 10)
    have hvKeep : v.regs k = u.regs k := by
      have hk : k.val < 18 := by change i.val < 18; omega
      have hn (j : Fin 27) (hj : 18 ≤ j.val) : j ≠ k := fun he => by subst j; omega
      simp only [v, b, a, Data.set_regs_of_ne (hn 18 (by decide)).symm,
        Data.set_regs_of_ne (hn 19 (by decide)).symm, Data.set_regs_of_ne (hn 20 (by decide)).symm]
    have hne (j : Fin 9) : completionPackBank j ≠ k := by
      intro hej
      have hh := congrArg Fin.val hej
      change 18 + j.val = i.val at hh
      omega
    exact (hyOuter k hne).trans (hvKeep.trans (huInput i))


/-- The packed completion fits even on a contradictory assignment. -/
theorem terminal_completion_word_fits {W count width m terminal mask shared : ℕ}
    (positions : ℕ → ℕ) (hpos : ∀ i < count, positions i < width) (hwidth : m * width ≤ W) :
    Fits W (packedAssignmentWord m (regionAssignments positions terminal mask shared m count width)) := by
  have fit (pairs : List (ℕ × ℕ)) (hs : ∀ p ∈ pairs, p.1 < width ∧ p.2 < 2 ^ m) :
      Fits W (packedAssignmentWord m pairs) := by
    induction pairs with
    | nil => exact fits_zero W
    | cons p ps ih =>
      obtain ⟨hp, hd⟩ := hs p List.mem_cons_self
      exact Nat.or_lt_two_pow (packed_assignment_args_fit hwidth p hp hd).2
        (ih (fun q hq => hs q (List.mem_cons_of_mem _ hq)))
  apply fit
  intro p hp
  rcases mem_region_assignments.mp hp with ⟨i, hi, rfl⟩ | ⟨i, hi, _, rfl⟩
  · exact ⟨hpos i hi, record_digit_lt ..⟩
  · exact ⟨hi, record_digit_lt ..⟩

private abbrev consistencyBank : Fin 24 → Fin 25 := Fin.castAdd 1

/-- Check both restrictions of the packed completion. Registers 0–23 are
the forward traversal bank and register 24 holds the expected terminal word. -/
def terminalConsistencyCode : Code Basis.standard 25 :=
  .seq (recordForwardCode.rename consistencyBank) <|
    .branch (.eq 0 24) (.op (.copy 5 5)) (.op (.const 5 0))

theorem terminal_consistency_code_execBounded {W L record mask shared width m geom count terminal : ℕ}
    {positions : ℕ → ℕ} {x : Data 25}
    (call : RecordForwardCall W L record mask shared width m geom count positions
      (x.comap consistencyBank)) (hTerminal : x.regs 24 = terminal) :
    ∃ y, ExecBounded W L terminalConsistencyCode x y (17 * width + 11 * count + 23) ∧
      y.regs 5 < 2 ∧
      (y.regs 5 = 1 ↔ recordSharedMatches record mask shared m width ∧
        projectRecord record m positions count = terminal) ∧ y.mem = x.mem := by
  obtain ⟨a, ha, ⟨haBit, haFlag, haProject, haMem⟩, haKeep⟩ :=
    TreeMain.execBounded_rename_post (x := x) (Fin.castAdd_injective 24 1)
      (record_forward_code_execBounded call)
  change a.regs 5 < 2 at haBit
  change a.regs 5 = 1 ↔ _ at haFlag
  change a.regs 5 = 1 → a.regs 0 = _ at haProject
  have ha24 : a.regs 24 = terminal := (haKeep 24 (by decide)).trans hTerminal
  by_cases heq : (Cond.eq 0 24).Holds a
  · let y := a.set 5 (a.regs 5)
    have hcopy : ExecBounded (B := Basis.standard) W L (.op (.copy 5 5)) a y 1 :=
      ExecBounded.copy
    have hyFlag : y.regs 5 = a.regs 5 := Data.set_regs_self ..
    have hproj : a.regs 0 = terminal := (Cond.holds_eq.mp heq).trans ha24
    refine ⟨y, (ha.seq (hcopy.branch_pos heq)).mono (by omega), hyFlag ▸ haBit, ?_, haMem⟩
    rw [hyFlag]
    exact ⟨fun h => ⟨haFlag.mp h, (haProject h).symm.trans hproj⟩, fun h => haFlag.mpr h.1⟩
  · let y := a.set 5 0
    have hzero : ExecBounded (B := Basis.standard) W L (.op (.const 5 0)) a y 1 :=
      ExecBounded.const (fits_zero W)
    have hyFlag : y.regs 5 = 0 := Data.set_regs_self ..
    refine ⟨y, (ha.seq (hzero.branch_neg heq)).mono (by omega), by simp [hyFlag], ?_, haMem⟩
    rw [hyFlag]
    constructor
    · simp
    · rintro ⟨hShared, hProject⟩
      exact (heq (Cond.holds_eq.mpr ((haProject (haFlag.mpr hShared)).trans
        (hProject.trans ha24.symm)))).elim

/-- The two numerical tests succeed exactly when the frozen terminal word is consistent. -/
theorem terminal_completion_matches_iff {Alphabet : Type} {j jStar m : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m)) {labels : TruncationLabels j jStar}
    (p : TabulationPair Alphabet labels) (ν : Fin (truncationBlocks j jStar))
    (σ : Fin (lagrangeWidth jStar) → Alphabet) (positions : ℕ → ℕ)
    (hgeom : ∀ i : Fin (lagrangeWidth jStar),
      positions i.val = ((labels.path p.1).terminalEmbedding ν i).val) :
    let path := labels.path p.1
    let mask := recordPositionMask path.sharedPositions
    let shared := (packedSharedCode letter path.sharedPositions p.2).val
    let terminal := (recordCode letter σ).val
    let packed := packedAssignmentWord m
      (regionAssignments positions terminal mask shared m (lagrangeWidth jStar) (lagrangeWidth j))
    (recordSharedMatches packed mask shared m (lagrangeWidth j) ∧
      projectRecord packed m positions (lagrangeWidth jStar) = terminal) ↔
      wordConsistent (path.terminalEmbedding ν) p.2 σ := by
  let path := labels.path p.1
  let mask := recordPositionMask path.sharedPositions
  let shared := (packedSharedCode letter path.sharedPositions p.2).val
  let terminal := (recordCode letter σ).val
  let packed := packedAssignmentWord m
    (regionAssignments positions terminal mask shared m (lagrangeWidth jStar) (lagrangeWidth j))
  change (recordSharedMatches packed mask shared m (lagrangeWidth j) ∧
    projectRecord packed m positions (lagrangeWidth jStar) = terminal) ↔
    wordConsistent (path.terminalEmbedding ν) p.2 σ
  constructor
  · rintro ⟨hs, ht⟩
    have hpos (i : ℕ) (hi : i < lagrangeWidth jStar) : positions i < lagrangeWidth j := by
      rw [hgeom ⟨i, hi⟩]
      exact (path.terminalEmbedding ν ⟨i, hi⟩).isLt
    let z := (recordCode (w := lagrangeWidth j) letter).symm
      ⟨packed, terminal_completion_word_fits positions hpos le_rfl⟩
    have hcode : (recordCode letter z).val = packed :=
      congrArg Fin.val ((recordCode (w := lagrangeWidth j) letter).apply_symm_apply _)
    have hzs : (fun r : path.sharedPositions => z r) = p.2 :=
      (record_shared_matches_code_iff letter path.sharedPositions p.2 z).mp (hcode.symm ▸ hs)
    have hzt : z ∘ path.terminalEmbedding ν = σ := by
      apply (recordCode letter).injective
      apply Fin.ext
      rw [← project_record_eq_record_code letter z (path.terminalEmbedding ν) positions hgeom,
        hcode, ht]
    intro i hi
    exact (congrFun hzt i).symm.trans (congrFun hzs ⟨path.terminalEmbedding ν i, hi⟩)
  · intro h
    obtain ⟨z, hcode, hzs, hzt⟩ := packed_terminal_assignment_extension letter p ν σ positions hgeom h
    change (recordCode letter z).val = packed at hcode
    rw [← hcode, project_record_eq_record_code letter z (path.terminalEmbedding ν) positions hgeom,
      hzt]
    exact ⟨(record_shared_matches_code_iff letter path.sharedPositions p.2 z).mpr hzs, rfl⟩


/-- The completion receives the assignment producer's inputs in its first eighteen slots. -/
abbrev terminalCompletionInputBank : Fin 18 → Fin 52 := Fin.castAdd 34

private abbrev completionBank : Fin 27 → Fin 52 := Fin.castAdd 25
private abbrev completionCheckBank : Fin 25 → Fin 52 := Fin.natAdd 27

private def completionCheckArgs : Code Basis.standard 52 :=
  .seq (.op (.copy 27 21)) <|
  .seq (.op (.copy 28 6)) <|
  .seq (.op (.copy 29 7)) <|
  .seq (.op (.copy 30 3)) <|
  .seq (.op (.copy 31 4)) <|
  .seq (.op (.copy 41 1)) <|
  .seq (.op (.copy 42 2)) (.op (.copy 51 5))

/-- Build the packed parent record in register 21, then check it against both
input restrictions. Register 32 returns the consistency bit. -/
def verifiedTerminalCompletionCode : Code Basis.standard 52 :=
  .seq (terminalCompletionCode.rename completionBank) <|
    .seq completionCheckArgs (terminalConsistencyCode.rename completionCheckBank)

def verifiedTerminalCompletionTime (count width : ℕ) : ℕ :=
  regionAssignmentsTime count width + 10 * (count + width) + 8 +
    (8 + (17 * width + 11 * count + 23))

/-- Run completion on any supplied position row. On contradictory assignments
the numeric flag is zero, and the same packed record remains available. -/
theorem verified_terminal_completion_numeric_execBounded
    {W L base geom count width m terminal mask shared : ℕ}
    {x : Data 52} (positions : ℕ → ℕ)
    (hW : 0 < W) (hWidthFit : Fits W width)
    (hGeom : geom + count ≤ L) (hPairs : base + 2 * (count + width) ≤ L)
    (hpos : ∀ i < count, positions i < width)
    (call : RegionAssignmentsCall W base geom count width m terminal mask shared positions
      (x.comap terminalCompletionInputBank)) :
    let packed := packedAssignmentWord m (regionAssignments positions terminal mask shared m count width)
    ∃ y, ExecBounded W L verifiedTerminalCompletionCode x y
      (verifiedTerminalCompletionTime count width) ∧
      y.regs 21 = packed ∧ y.regs 32 < 2 ∧
      (y.regs 32 = 1 ↔ recordSharedMatches packed mask shared m width ∧
        projectRecord packed m positions count = terminal) ∧
      (∀ k : Fin 8, y.regs (k.castAdd 44) = x.regs (k.castAdd 44)) ∧
      FrameWords x y base (2 * (count + width)) := by
  dsimp only
  let pairs := regionAssignments positions terminal mask shared m count width
  let packed := packedAssignmentWord m pairs
  obtain ⟨u, hu, ⟨huPack, huPairs, huInput⟩, _⟩ :=
    TreeMain.execBounded_rename_post (x := x) (Fin.castAdd_injective 27 25)
      (terminal_completion_code_execBounded hW call hGeom hPairs hpos)
  have hu1 : u.regs 1 = geom := (huInput 1).trans call.geom_reg
  have hu2 : u.regs 2 = count := (huInput 2).trans call.count_reg
  have hu3 : u.regs 3 = width := (huInput 3).trans call.width_reg
  have hu4 : u.regs 4 = m := (huInput 4).trans call.letterBits_reg
  have hu5 : u.regs 5 = terminal := (huInput 5).trans call.terminal_reg
  have hu6 : u.regs 6 = mask := (huInput 6).trans call.mask_reg
  have hu7 : u.regs 7 = shared := (huInput 7).trans call.shared_reg
  change u.regs 21 = packed at huPack
  have hpairLen : pairs.length ≤ count + width := by
    simpa [pairs, regionAssignments] using shared_rank_le mask width
  have huFrame : FrameWords x u base (2 * (count + width)) := by
    intro a ha
    apply huPairs.frame
    change a < base ∨ base + 2 * pairs.length ≤ a
    exact ha.imp id (fun h => by omega)
  let a := u.set 27 (u.regs 21)
  let b := a.set 28 (a.regs 6)
  let c := b.set 29 (b.regs 7)
  let d := c.set 30 (c.regs 3)
  let e := d.set 31 (d.regs 4)
  let f := e.set 41 (e.regs 1)
  let g := f.set 42 (f.regs 2)
  let v := g.set 51 (g.regs 5)
  have hv : ExecBounded W L completionCheckArgs u v 8 :=
    ExecBounded.copy.seq (ExecBounded.copy.seq (ExecBounded.copy.seq (ExecBounded.copy.seq
      (ExecBounded.copy.seq (ExecBounded.copy.seq (ExecBounded.copy.seq ExecBounded.copy))))))
  have hv27 : v.regs 27 = packed := by simp [v, g, f, e, d, c, b, a, Data.set, huPack]
  have hv28 : v.regs 28 = mask := by simp [v, g, f, e, d, c, b, a, Data.set, hu6]
  have hv29 : v.regs 29 = shared := by simp [v, g, f, e, d, c, b, a, Data.set, hu7]
  have hv30 : v.regs 30 = width := by simp [v, g, f, e, d, c, b, a, Data.set, hu3]
  have hv31 : v.regs 31 = m := by simp [v, g, f, e, d, c, b, a, Data.set, hu4]
  have hv41 : v.regs 41 = geom := by simp [v, g, f, e, d, c, b, a, Data.set, hu1]
  have hv42 : v.regs 42 = count := by simp [v, g, f, e, d, c, b, a, Data.set, hu2]
  have hv51 : v.regs 51 = terminal := by simp [v, g, f, e, d, c, b, a, Data.set, hu5]
  have hcountWidth : m * count ≤ W := (Nat.mul_le_mul_left _ (le_max_left _ _)).trans call.total_bits
  have hfullWidth : m * width ≤ W := (Nat.mul_le_mul_left _ (le_max_right _ _)).trans call.total_bits
  have hPacked : Fits W packed := terminal_completion_word_fits positions hpos hfullWidth
  have hForward : RecordForwardCall W L packed mask shared width m geom count positions
      ((v.comap completionCheckBank).comap consistencyBank) := by
    -- Both the shared and projected restrictions read the same computed parent record.
    constructor
    · exact ⟨hv27, hv28, hv29, hv30, hv31, hPacked, call.mask_fits, call.shared_fits, hWidthFit,
        call.digit_fits, hfullWidth⟩
    · refine ⟨hv27, hv41, hv42, hv31, ?_, hPacked,
        call.geom_fits.of_le (Nat.le_add_left _ _), call.geom_fits, hGeom, call.digit_fits, ?_, hcountWidth⟩
      · intro i hi
        change u.mem (geom + i) = _
        exact (huFrame _ (call.disjoint i hi)).trans (call.geometry i hi)
      · intro i hi
        exact (packed_assignment_args_fit hfullWidth (positions i, 0) (hpos i hi) (Nat.two_pow_pos _)).1
  obtain ⟨y, hy, ⟨hyBit, hyFlag, hyMem⟩, hyKeep⟩ :=
    TreeMain.execBounded_rename_post (x := v) (Fin.natAdd_injective 25 27)
      (terminal_consistency_code_execBounded hForward hv51)
  change y.mem = u.mem at hyMem
  have hy21 : y.regs 21 = packed := by
    rw [hyKeep 21 (by decide)]
    simpa [v, g, f, e, d, c, b, a, Data.set] using huPack
  refine ⟨y, hu.seq (hv.seq hy), hy21, hyBit, hyFlag, ?_, ?_⟩
  · intro k
    rw [hyKeep (k.castAdd 44) (fun i hij => by
      have hval := congrArg Fin.val hij
      change 27 + i.val = k.val at hval
      omega)]
    have hvKeep : v.regs (k.castAdd 44) = u.regs (k.castAdd 44) := by
      apply hv.regs_eq
      exact (show ∀ l : Fin 8, completionCheckArgs.Preserves (l.castAdd 44) by decide) k
    exact hvKeep.trans (huInput k)
  · intro addr haddr
    rw [hyMem]
    exact huFrame addr haddr

/-- Run bounded completion and return the exact bit and compatible extension.
The completion modifies only the emitted assignment words. -/
theorem verified_terminal_completion_execBounded {Alphabet : Type} {j jStar m W L base geom : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m)) {labels : TruncationLabels j jStar}
    (p : TabulationPair Alphabet labels) (ν : Fin (truncationBlocks j jStar))
    (σ : Fin (lagrangeWidth jStar) → Alphabet) (positions : ℕ → ℕ) {x : Data 52}
    (hgeom : ∀ i : Fin (lagrangeWidth jStar),
      positions i.val = ((labels.path p.1).terminalEmbedding ν i).val)
    (hW : 0 < W) (hWidthFit : Fits W (lagrangeWidth j))
    (hGeom : geom + lagrangeWidth jStar ≤ L)
    (hPairs : base + 2 * (lagrangeWidth jStar + lagrangeWidth j) ≤ L) :
    let path := labels.path p.1
    let mask := recordPositionMask path.sharedPositions
    let shared := (packedSharedCode letter path.sharedPositions p.2).val
    let terminal := (recordCode letter σ).val
    let count := lagrangeWidth jStar
    let width := lagrangeWidth j
    RegionAssignmentsCall W base geom count width m terminal mask shared positions
      (x.comap terminalCompletionInputBank) →
    ∃ y, ExecBounded W L verifiedTerminalCompletionCode x y
      (verifiedTerminalCompletionTime count width) ∧
      y.regs 32 < 2 ∧
      (y.regs 32 = 1 ↔ wordConsistent (path.terminalEmbedding ν) p.2 σ) ∧
      (y.regs 32 = 1 → ∃ z : Fin width → Alphabet, (recordCode letter z).val = y.regs 21 ∧
        (fun a : path.sharedPositions => z a) = p.2 ∧ z ∘ path.terminalEmbedding ν = σ) ∧
      (∀ k : Fin 8, y.regs (k.castAdd 44) = x.regs (k.castAdd 44)) ∧
      FrameWords x y base (2 * (count + width)) := by
  dsimp only
  intro call
  have hpos (i : ℕ) (hi : i < lagrangeWidth jStar) : positions i < lagrangeWidth j := by
    rw [hgeom ⟨i, hi⟩]
    exact ((labels.path p.1).terminalEmbedding ν ⟨i, hi⟩).isLt
  obtain ⟨y, hy, hyPacked, hyBit, hyFlag, hyInputs, hyFrame⟩ :=
    verified_terminal_completion_numeric_execBounded positions hW hWidthFit hGeom hPairs hpos call
  have hFlag := hyFlag.trans (terminal_completion_matches_iff letter p ν σ positions hgeom)
  refine ⟨y, hy, hyBit, hFlag, ?_, hyInputs, hyFrame⟩
  intro hy
  obtain ⟨z, hzPack, hzShared, hzTerminal⟩ :=
    packed_terminal_assignment_extension letter p ν σ positions hgeom (hFlag.mp hy)
  exact ⟨z, hzPack.trans hyPacked.symm, hzShared, hzTerminal⟩

end DesignPIR.Lib.TreeServers
