import DesignPIR.Lib.RTwoTime.DirectEntryInit
import DesignPIR.Lib.RTwoTime.DirectEntryLowerStep
import DesignPIR.Lib.RTwoTime.DirectEntryChildStep
import DesignPIR.Lib.RTwoTime.DirectEntryTermStep
import DesignPIR.Lib.RTwoTime.DirectEntryTermBits
import DesignPIR.Lib.RTwoTime.DirectEntryEmitStep
import DesignPIR.Lib.RTwoTime.DirectEntryGenerator
import DesignPIR.Lib.RTwoTime.DirectEntryReadiness

/-! Exact traversal of a mixed-width entry descriptor block. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM RAddr Summaries SummariesAlt Tables
open EntryGeneratorRegs

open private EntryGeneratorJob EntryGeneratorJob.words EntryGeneratorJob.step EntryGeneratorJob.levels
  EntryGeneratorJob.tagCorrect EntryGeneratorJob.frameAt EntryGeneratorJob.iterations
  EntryGeneratorJob.descend EntryGeneratorJob.finishChild EntryGeneratorJob.finishBase
  EntryGeneratorJob.terms EntryGeneratorJob.finishTerm
  entryGeneratorWork entry_generator_work_step entry_generator_job_step_words
  entry_generator_job_step_levels entry_generator_job_step_tag entryQueryWords entryChildWords
  entryClearWords entryHornerWords from DesignPIR.Lib.SummariesAlt.EntryInterpreter

/-- The logical descriptor rows and the physical addresses for one direct traversal. -/
structure DirectEntryTraversalLayout where
  top : ℕ
  child : List (Fin 6 → ℕ)
  root : List (Fin 6 → ℕ)
  descriptorBase : ℕ
  frameBase : ℕ
  streamBase : ℕ
  streamSpace : ℕ

namespace DirectEntryTraversalLayout

/-- The logical descriptor order agrees with the original entry traversal. -/
def rows (layout : DirectEntryTraversalLayout) : List (Fin 6 → ℕ) := layout.child ++ layout.root

/-- Address of the first widened root descriptor. -/
def childEnd (layout : DirectEntryTraversalLayout) : ℕ := layout.descriptorBase + 6 * layout.child.length

/-- Address just past the staged descriptor block. -/
def descriptorEnd (layout : DirectEntryTraversalLayout) : ℕ := layout.childEnd + 8 * layout.root.length

/-- The active frame bound, including the terminal query frame. -/
def frameWords (layout : DirectEntryTraversalLayout) : ℕ := 8 * (layout.rows.length + 1)

/-- Address of the first of `remaining` descriptor rows. -/
def cursor (layout : DirectEntryTraversalLayout) (remaining : ℕ) : ℕ :=
  layout.descriptorEnd - (6 * (remaining - layout.root.length) + 8 * min remaining layout.root.length)

private theorem cursor_nil (layout : DirectEntryTraversalLayout) : layout.cursor 0 = layout.descriptorEnd := by
  simp [cursor]

private theorem cursor_full (layout : DirectEntryTraversalLayout) :
    layout.cursor layout.rows.length = layout.descriptorBase := by
  have h := Nat.le_add_left layout.root.length layout.child.length
  simp only [cursor, descriptorEnd, childEnd, rows, List.length_append, min_eq_right h,
    Nat.add_sub_cancel]
  omega

private theorem cursor_step {layout : DirectEntryTraversalLayout} {remaining : ℕ}
    (h : remaining + 1 ≤ layout.rows.length) :
    layout.cursor (remaining + 1) < layout.descriptorEnd ∧
    layout.cursor (remaining + 1) +
      (if layout.cursor (remaining + 1) < layout.childEnd then 6 else 8) = layout.cursor remaining := by
  have hl : remaining + 1 ≤ layout.child.length + layout.root.length := by
    simpa only [rows, List.length_append] using h
  by_cases hn : layout.root.length ≤ remaining
  · have he := Nat.le_succ_of_le hn
    have hlt : layout.cursor (remaining + 1) < layout.childEnd := by
      simp only [cursor, min_eq_right he, descriptorEnd, childEnd]
      omega
    refine ⟨?_, ?_⟩
    · exact hlt.trans_le (Nat.le_add_right _ _)
    · rw [ite_eq_left hlt]
      simp only [cursor, min_eq_right he, min_eq_right hn, descriptorEnd, childEnd]
      omega
  · have ht : remaining + 1 ≤ layout.root.length := by omega
    have hl' : layout.childEnd ≤ layout.cursor (remaining + 1) := by
      simp only [cursor, min_eq_left ht, descriptorEnd]
      omega
    have hr : remaining ≤ layout.root.length := by omega
    rw [ite_eq_right (Nat.not_lt_of_ge hl')]
    simp only [cursor, min_eq_left ht, min_eq_left hr, Nat.sub_eq_zero_of_le ht,
      Nat.sub_eq_zero_of_le hr, Nat.mul_zero, Nat.zero_add, descriptorEnd]
    omega

private theorem cursor_le_end (layout : DirectEntryTraversalLayout) (remaining : ℕ) :
    layout.cursor remaining ≤ layout.descriptorEnd := Nat.sub_le ..

/-- Physical descriptor inputs with one-word child rows and widened root rows. -/
structure Staged (W : ℕ) (layout : DirectEntryTraversalLayout) (mem : ℕ → ℕ) : Prop where
  child : ∀ i (hi : i < layout.child.length),
    directFieldsAt mem (layout.descriptorBase + 6 * i) layout.child[i]
  childFit : ∀ row ∈ layout.child, Fits W (row 1) ∧ Fits W (row 2)
  root : ∀ i (hi : i < layout.root.length),
    directFieldsAt mem (layout.childEnd + 8 * i) (directWideEntryLevelWords W layout.root[i])

/-- Address and size bounds for a staged direct traversal. -/
structure Valid (W L : ℕ) (layout : DirectEntryTraversalLayout) : Prop where
  wordWidth : layout.top + 1 < W
  maskWidth : lagrangeWidth layout.top ≤ 2 * W
  slots : Fits W (2 * layout.rows.length + 2)
  descriptorFit : Fits W layout.descriptorEnd
  frameFit : Fits W (layout.frameBase + layout.frameWords)
  streamFit : Fits W (layout.streamBase + layout.streamSpace)
  descriptorBelow : layout.descriptorEnd ≤ L
  frameBelow : layout.frameBase + layout.frameWords ≤ L
  streamBelow : layout.streamBase + layout.streamSpace ≤ L
  descriptorFrame : DisjointWords layout.descriptorBase (layout.descriptorEnd - layout.descriptorBase)
    layout.frameBase layout.frameWords
  descriptorStream : DisjointWords layout.descriptorBase (layout.descriptorEnd - layout.descriptorBase)
    layout.streamBase layout.streamSpace
  frameStream : DisjointWords layout.frameBase layout.frameWords layout.streamBase layout.streamSpace

private theorem Staged.level {W : ℕ} {layout : DirectEntryTraversalLayout} {mem : ℕ → ℕ}
    (h : layout.Staged W mem) {row : Fin 6 → ℕ} {tail : List (Fin 6 → ℕ)}
    (hs : row :: tail <:+ layout.rows) :
    let addr := layout.cursor (tail.length + 1)
    DirectLevelAt W (decide (addr < layout.childEnd)) mem addr row := by
  obtain ⟨prior, he⟩ := hs
  have hlen : prior.length + (tail.length + 1) = layout.child.length + layout.root.length := by
    have hh := congrArg List.length he
    simpa only [List.length_append, List.length_cons, rows] using hh
  have hget : layout.rows[prior.length]'(by simp only [rows, List.length_append]; omega) = row := by
    have hi : prior.length < (prior ++ row :: tail).length := by simp
    exact (List.getElem_of_eq he hi).symm.trans (by simp [List.getElem_append_right])
  by_cases hn : prior.length < layout.child.length
  · have hc : layout.cursor (tail.length + 1) = layout.descriptorBase + 6 * prior.length := by
      have ht : layout.root.length ≤ tail.length + 1 := by omega
      simp only [cursor, min_eq_right ht, descriptorEnd, childEnd]
      omega
    have ha : layout.cursor (tail.length + 1) < layout.childEnd := by rw [hc, childEnd]; omega
    have hr : layout.child[prior.length] = row := (List.getElem_append_left hn).symm.trans hget
    dsimp only
    rw [show decide (layout.cursor (tail.length + 1) < layout.childEnd) = true from decide_eq_true ha]
    change directFieldsAt mem (layout.cursor (tail.length + 1)) row ∧ _
    rw [hc]
    exact ⟨hr ▸ h.child prior.length hn, h.childFit _ (hr ▸ List.getElem_mem hn)⟩
  · let i := prior.length - layout.child.length
    have hi : i < layout.root.length := by dsimp [i]; omega
    have hc : layout.cursor (tail.length + 1) = layout.childEnd + 8 * i := by
      have ht : tail.length + 1 ≤ layout.root.length := by omega
      simp only [cursor, min_eq_left ht, descriptorEnd, Nat.sub_eq_zero_of_le ht,
        Nat.mul_zero, Nat.zero_add, i]
      omega
    have ha : ¬ layout.cursor (tail.length + 1) < layout.childEnd := by rw [hc]; omega
    have hr : layout.root[i] = row := (List.getElem_append_right (Nat.le_of_not_gt hn)).symm.trans hget
    dsimp only
    rw [show decide (layout.cursor (tail.length + 1) < layout.childEnd) = false from decide_eq_false ha]
    change directFieldsAt mem (layout.cursor (tail.length + 1)) (directWideEntryLevelWords W row)
    rw [hc]
    exact hr ▸ h.root i hi

end DirectEntryTraversalLayout

private def directEncodedWords (W : ℕ) (row : Fin 8 → ℕ) : Fin 8 → ℕ :=
  if row 0 = 0 then ![0, row 1, row 2 % 2 ^ W, row 2 / 2 ^ W, 0, 0, 0, 0] else row

private theorem direct_encoded_instruction {top : ℕ} (W : ℕ) (op : EntryInstruction top) :
    directEncodedWords W op.words = directEntryInstructionWords W op := by
  cases op <;> rfl

private def directJobFrame (layout : DirectEntryTraversalLayout) (job : EntryGeneratorJob) :
    EntryGeneratorFrame :=
  { ((EntryGeneratorJob.frameAt 0 job)) with level := layout.cursor (EntryGeneratorJob.levels job).length }

private def directJobReady (W top : ℕ) : EntryGeneratorJob → Prop
  | EntryGeneratorJob.descend levels mask _ => directEntryReady W top levels mask
  | EntryGeneratorJob.finishChild row _ mask _ => mask < 2 ^ lagrangeWidth top ∧ Fits W (row 3 + 4)
  | EntryGeneratorJob.finishBase row tail mask _ => row 1 < 2 ^ lagrangeWidth top ∧ mask < 2 ^ lagrangeWidth top ∧
      ∀ i, (row 1).testBit i = true → directEntryReady W top tail (mask ||| (1 <<< i))
  | EntryGeneratorJob.terms _ tail mask _ pending _ | EntryGeneratorJob.finishTerm _ tail mask _ pending _ =>
      pending < 2 ^ lagrangeWidth top ∧ mask < 2 ^ lagrangeWidth top ∧
      ∀ i, pending.testBit i = true → directEntryReady W top tail (mask ||| (1 <<< i))

private theorem direct_job_ready_step {W top : ℕ} (job : EntryGeneratorJob) (h : directJobReady W top job) :
    ∀ next ∈ (EntryGeneratorJob.step job).2, directJobReady W top next := by
  intro next hn
  cases job with
  | descend levels mask dst =>
    cases levels with
    | nil => exact False.elim (List.not_mem_nil hn)
    | cons row tail =>
      dsimp only [directJobReady, directEntryReady] at h
      by_cases h0 : row 0 = 0
      · simp only [EntryGeneratorJob.step, ite_eq_left h0, List.mem_singleton] at hn
        subst next
        exact (ite_eq_left h0).mp h.2
      · by_cases h1 : row 0 = 1
        · rw [ite_eq_right h0, ite_eq_left h1] at h
          simp only [EntryGeneratorJob.step, ite_eq_right h0, ite_eq_left h1, List.mem_cons,
            List.not_mem_nil, or_false] at hn
          rcases hn with rfl | rfl
          · exact h.2.2.2.2.2.2.2
          · exact ⟨h.1, h.2.2.2.2.2.2.1⟩
        · rw [ite_eq_right h0, ite_eq_right h1] at h
          simp only [EntryGeneratorJob.step, ite_eq_right h0, ite_eq_right h1, List.mem_cons,
            List.not_mem_nil, or_false] at hn
          rcases hn with rfl | rfl
          · exact h.2.2.1
          · exact ⟨h.2.1, h.1, h.2.2.2⟩
  | finishChild => exact False.elim (List.not_mem_nil hn)
  | finishBase =>
    simp only [EntryGeneratorJob.step, List.mem_singleton] at hn
    subst next
    exact h
  | terms row tail mask dst pending selected =>
    by_cases hz : pending = 0
    · simp [EntryGeneratorJob.step, hz] at hn
    · simp only [EntryGeneratorJob.step, ite_eq_right hz, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl
      · exact h.2.2 _ (Nat.testBit_log2 hz)
      · refine ⟨(Nat.mod_le _ _).trans_lt h.1, h.2.1, ?_⟩
        intro i hi
        rw [Nat.testBit_mod_two_pow, Bool.and_eq_true] at hi
        exact h.2.2 _ hi.2
  | finishTerm =>
    simp only [EntryGeneratorJob.step, List.mem_singleton] at hn
    subst next
    exact h

open private entryRecordsAt entry_records_at_append entry_records_at_split entry_records_at_nil
  entry_records_at_singleton entry_records_at_pair EntryGeneratorLayout EntryGeneratorLayout.mk entry_job_frame_bound
  from DesignPIR.Lib.SummariesAlt.EntryInterpreter

private abbrev directRecordsAt {n : ℕ} (x : Data 64) (base : ℕ) (rows : List (Fin n → ℕ)) : Prop :=
  entryRecordsAt (x.comap directReg) base rows

private def directJobFrames (W : ℕ) (layout : DirectEntryTraversalLayout) (jobs : List EntryGeneratorJob) :
    List (Fin 8 → ℕ) :=
  jobs.reverse.map (directFrameWords W ∘ directJobFrame layout)

private theorem direct_job_frames_append (W : ℕ) (layout : DirectEntryTraversalLayout) (a b : List EntryGeneratorJob) :
    directJobFrames W layout (a ++ b) = directJobFrames W layout b ++ directJobFrames W layout a := by
  simp only [directJobFrames, List.reverse_append, List.map_append]

private theorem direct_job_frames_length (W : ℕ) (layout : DirectEntryTraversalLayout) (jobs : List EntryGeneratorJob) :
    (directJobFrames W layout jobs).length = jobs.length := by
  simp only [directJobFrames, List.length_map, List.length_reverse]

private def directStableRegs : List (Fin 64) := [1, 6, 7, 8, 10, 27, 28, 29, 30, 32, 34, 55]

private structure DirectTraversalState (W : ℕ) (layout : DirectEntryTraversalLayout)
    (jobs : List EntryGeneratorJob) (emitted : List (Fin 8 → ℕ)) (x : Data 64) : Prop where
  top_eq : x.regs 1 = layout.top
  frame_base_eq : x.regs 7 = layout.frameBase
  stream_base_eq : x.regs 8 = layout.streamBase
  level_base_eq : x.regs 6 = layout.descriptorBase
  level_end_eq : x.regs 10 = layout.descriptorEnd
  child_end_eq : x.regs 55 = layout.childEnd
  running_eq : x.regs 35 = if jobs.isEmpty then 0 else 1
  frame_eq : x.regs 11 = layout.frameBase + 8 * (jobs.length - 1)
  stream_eq : x.regs 9 = layout.streamBase + 8 * emitted.length
  constants : DirectEntryConstants x
  descriptors_at : layout.Staged W x.mem
  frames_at : directRecordsAt x layout.frameBase (directJobFrames W layout jobs)
  emitted_at : directRecordsAt x layout.streamBase (emitted.map (directEncodedWords W))
  stream_bound : 8 * (emitted.length + (jobs.flatMap EntryGeneratorJob.words).length) ≤ layout.streamSpace
  ordered_levels : jobs.Pairwise (fun a b => (EntryGeneratorJob.levels a).length < (EntryGeneratorJob.levels b).length)
  suffix_levels : ∀ job ∈ jobs, (EntryGeneratorJob.levels job) <:+ layout.rows
  ready : ∀ job ∈ jobs, directJobReady W layout.top job
  tags : ∀ job ∈ jobs, (EntryGeneratorJob.tagCorrect job)
  dst_bound : ∀ job ∈ jobs, ((EntryGeneratorJob.frameAt 0 job)).destination ≤ 2 * (layout.rows.length - (EntryGeneratorJob.levels job).length)

private theorem direct_job_frame_bound {layout : DirectEntryTraversalLayout} {jobs : List EntryGeneratorJob}
    (hPair : jobs.Pairwise (fun a b => (EntryGeneratorJob.levels a).length < (EntryGeneratorJob.levels b).length))
    (hSuffix : ∀ j ∈ jobs, (EntryGeneratorJob.levels j) <:+ layout.rows) : jobs.length ≤ layout.rows.length + 1 :=
  entry_job_frame_bound (layout := EntryGeneratorLayout.mk layout.top layout.rows layout.descriptorBase
    layout.frameBase layout.streamBase layout.streamSpace) hPair hSuffix

private theorem direct_step_order {layout : DirectEntryTraversalLayout} {job : EntryGeneratorJob}
    {tail : List EntryGeneratorJob}
    (hOrder : (job :: tail).Pairwise (fun a b => (EntryGeneratorJob.levels a).length < (EntryGeneratorJob.levels b).length))
    (hSuffix : ∀ j ∈ job :: tail, (EntryGeneratorJob.levels j) <:+ layout.rows) :
    ((EntryGeneratorJob.step job).2 ++ tail).Pairwise (fun a b => (EntryGeneratorJob.levels a).length < (EntryGeneratorJob.levels b).length) ∧
    ∀ j ∈ (EntryGeneratorJob.step job).2 ++ tail, (EntryGeneratorJob.levels j) <:+ layout.rows := by
  obtain ⟨hn, hnLevels⟩ := entry_generator_job_step_levels job
  obtain ⟨ho, hsorted⟩ := List.pairwise_cons.mp hOrder
  refine ⟨List.pairwise_append.mpr ⟨hn, hsorted, fun a ha b hb =>
    ((hnLevels a ha).1.length_le).trans_lt (ho b hb)⟩, ?_⟩
  intro j hj
  rcases List.mem_append.mp hj with hn' | ht
  · exact (hnLevels j hn').1.trans (hSuffix job List.mem_cons_self)
  · exact hSuffix j (List.mem_cons_of_mem _ ht)

private theorem direct_effect_space {W : ℕ} {layout : DirectEntryTraversalLayout} {job jobs emitted x}
    (h : DirectTraversalState W layout (job :: jobs) emitted x) :
    x.regs 11 + 8 * (EntryGeneratorJob.step job).2.length ≤ layout.frameBase + layout.frameWords ∧
    x.regs 9 + 8 * (EntryGeneratorJob.step job).1.length ≤ layout.streamBase + layout.streamSpace := by
  obtain ⟨horder, hsuffix⟩ := direct_step_order h.ordered_levels h.suffix_levels
  have hc := direct_job_frame_bound horder hsuffix
  rw [List.length_append] at hc
  refine ⟨?_, ?_⟩
  · rw [h.frame_eq, List.length_cons, Nat.add_sub_cancel, DirectEntryTraversalLayout.frameWords]
    omega
  · have hb := h.stream_bound
    rw [List.flatMap_cons, entry_generator_job_step_words job, List.append_assoc, List.length_append] at hb
    rw [h.stream_eq]
    omega

private structure DirectTraversalEffect (W : ℕ) (layout : DirectEntryTraversalLayout)
    (job : EntryGeneratorJob) (jobs : List EntryGeneratorJob) (x y : Data 64) : Prop where
  fixed : ∀ i ∈ directStableRegs, y.regs i = x.regs i
  next_frame : y.regs 11 = layout.frameBase + 8 * (((EntryGeneratorJob.step job).2 ++ jobs).length - 1)
  next_running : y.regs 35 = if ((EntryGeneratorJob.step job).2 ++ jobs).isEmpty then 0 else 1
  stream_next : y.regs 9 = x.regs 9 + 8 * (EntryGeneratorJob.step job).1.length
  new_frames : directRecordsAt y (x.regs 11) (directJobFrames W layout (EntryGeneratorJob.step job).2)
  new_records : directRecordsAt y (x.regs 9) ((EntryGeneratorJob.step job).1.map (directEncodedWords W))
  frame : EntryFrame (x.regs 11) (8 * (EntryGeneratorJob.step job).2.length) (x.regs 9) (8 * (EntryGeneratorJob.step job).1.length) x y

private theorem direct_staged_congr {W : ℕ} {layout : DirectEntryTraversalLayout} {mem mem' : ℕ → ℕ}
    (h : layout.Staged W mem)
    (hm : ∀ p, layout.descriptorBase ≤ p → p < layout.descriptorEnd → mem' p = mem p) :
    layout.Staged W mem' := by
  refine ⟨?_, h.childFit, ?_⟩
  · intro i hi k
    have hk := k.isLt
    rw [hm _ (by omega) (by unfold DirectEntryTraversalLayout.descriptorEnd DirectEntryTraversalLayout.childEnd; omega)]
    exact h.child i hi k
  · intro i hi k
    have hk := k.isLt
    rw [hm _ (by unfold DirectEntryTraversalLayout.childEnd; omega)
      (by unfold DirectEntryTraversalLayout.descriptorEnd; omega)]
    exact h.root i hi k

private theorem direct_effect_state {W L : ℕ} {layout : DirectEntryTraversalLayout} {job jobs emitted x y}
    (hv : layout.Valid W L) (h : DirectTraversalState W layout (job :: jobs) emitted x)
    (e : DirectTraversalEffect W layout job jobs x y) :
    DirectTraversalState W layout ((EntryGeneratorJob.step job).2 ++ jobs) (emitted ++ (EntryGeneratorJob.step job).1) y ∧
      EntryFrame layout.frameBase layout.frameWords layout.streamBase layout.streamSpace x y := by
  obtain ⟨hj, hs⟩ := direct_step_order h.ordered_levels h.suffix_levels
  obtain ⟨hf, hw⟩ := direct_effect_space h
  have hFrame : x.regs 11 = layout.frameBase + 8 * jobs.length := by
    rw [h.frame_eq, List.length_cons, Nat.add_sub_cancel]
  have hOld := direct_job_frame_bound h.ordered_levels h.suffix_levels
  have hStream := h.stream_eq
  have frameOutside (p : ℕ) (hp : OutsideWords layout.frameBase layout.frameWords p) :
      OutsideWords (x.regs 11) (8 * (EntryGeneratorJob.step job).2.length) p := by
    unfold OutsideWords at hp ⊢
    omega
  have streamOutside (p : ℕ) (hp : OutsideWords layout.streamBase layout.streamSpace p) :
      OutsideWords (x.regs 9) (8 * (EntryGeneratorJob.step job).1.length) p := by
    unfold OutsideWords at hp ⊢
    omega
  have hOuter : EntryFrame layout.frameBase layout.frameWords layout.streamBase layout.streamSpace x y :=
    fun p hp hq => e.frame p (frameOutside p hp) (streamOutside p hq)
  have hReady (j : EntryGeneratorJob) (hj : j ∈ (EntryGeneratorJob.step job).2 ++ jobs) : directJobReady W layout.top j := by
    rcases List.mem_append.mp hj with hn | ht
    · exact direct_job_ready_step job (h.ready job List.mem_cons_self) j hn
    · exact h.ready j (List.mem_cons_of_mem _ ht)
  have hTags (j : EntryGeneratorJob) (hj : j ∈ (EntryGeneratorJob.step job).2 ++ jobs) : (EntryGeneratorJob.tagCorrect j) := by
    rcases List.mem_append.mp hj with hn | ht
    · exact entry_generator_job_step_tag job (h.tags job List.mem_cons_self) j hn
    · exact h.tags j (List.mem_cons_of_mem _ ht)
  have hDst (j : EntryGeneratorJob) (hj : j ∈ (EntryGeneratorJob.step job).2 ++ jobs) :
      ((EntryGeneratorJob.frameAt 0 j)).destination ≤ 2 * (layout.rows.length - (EntryGeneratorJob.levels j).length) := by
    rcases List.mem_append.mp hj with hn | ht
    · have hp := (entry_generator_job_step_levels job).2 j hn
      have hl := hp.1.length_le
      have hb := (h.suffix_levels job List.mem_cons_self).length_le
      have hOldDst := h.dst_bound job List.mem_cons_self
      omega
    · exact h.dst_bound j (List.mem_cons_of_mem _ ht)
  refine ⟨⟨(e.fixed 1 (by decide)).trans h.top_eq,
    (e.fixed 7 (by decide)).trans h.frame_base_eq, (e.fixed 8 (by decide)).trans h.stream_base_eq,
    (e.fixed 6 (by decide)).trans h.level_base_eq, (e.fixed 10 (by decide)).trans h.level_end_eq,
    (e.fixed 55 (by decide)).trans h.child_end_eq, e.next_running, e.next_frame, ?_, ?_, ?_, ?_, ?_, ?_,
    hj, hs, hReady, hTags, hDst⟩, hOuter⟩
  · rw [e.stream_next, hStream, List.length_append, Nat.mul_add, Nat.add_assoc]
  · exact ⟨(e.fixed 27 (by decide)).trans h.constants.one, (e.fixed 28 (by decide)).trans h.constants.zero,
      (e.fixed 29 (by decide)).trans h.constants.two, (e.fixed 30 (by decide)).trans h.constants.four,
      (e.fixed 32 (by decide)).trans h.constants.six, (e.fixed 34 (by decide)).trans h.constants.eight⟩
  · apply direct_staged_congr h.descriptors_at
    intro p hlo hhi
    have he : p = layout.descriptorBase + (p - layout.descriptorBase) := by omega
    have hlt : p - layout.descriptorBase < layout.descriptorEnd - layout.descriptorBase := by omega
    exact hOuter p (he.symm ▸ outside_words_of_disjoint hv.descriptorFrame.symm hlt)
      (he.symm ▸ outside_words_of_disjoint hv.descriptorStream.symm hlt)
  · rw [direct_job_frames_append]
    apply entry_records_at_append
    · have hold : directRecordsAt x layout.frameBase (directJobFrames W layout ([job] ++ jobs)) := h.frames_at
      rw [direct_job_frames_append] at hold
      intro i k
      have hi : i.val < jobs.length := direct_job_frames_length W layout jobs ▸ i.isLt
      have hk := k.isLt
      have hbound : 8 * i.val + k.val < layout.frameWords := by
        rw [DirectEntryTraversalLayout.frameWords]; simp only [List.length_cons] at hOld; omega
      have hm := e.frame (layout.frameBase + (8 * i.val + k.val)) (Or.inl (by omega))
        (streamOutside _ (outside_words_of_disjoint hv.frameStream.symm hbound))
      change y.mem (layout.frameBase + 8 * i.val + k.val) = _
      rw [Nat.add_assoc, hm, ← Nat.add_assoc]
      exact (entry_records_at_split hold).1 i k
    · simpa only [hFrame, direct_job_frames_length] using e.new_frames
  · rw [List.map_append]
    apply entry_records_at_append
    · intro i k
      have hi : i.val < emitted.length := by simpa only [List.length_map] using i.isLt
      have hk := k.isLt
      have hb := h.stream_bound
      have hbound : 8 * i.val + k.val < layout.streamSpace := by omega
      have hm := e.frame (layout.streamBase + (8 * i.val + k.val))
        (frameOutside _ (outside_words_of_disjoint hv.frameStream hbound)) (Or.inl (by omega))
      change y.mem (layout.streamBase + 8 * i.val + k.val) = _
      rw [Nat.add_assoc, hm, ← Nat.add_assoc]
      exact h.emitted_at i k
    · simpa only [hStream, List.length_map] using e.new_records
  · have hb := h.stream_bound
    rw [List.flatMap_cons, entry_generator_job_step_words job, List.append_assoc,
      ← List.flatMap_append, List.length_append] at hb
    simpa only [List.length_append, Nat.add_assoc] using hb

/-- Bound for one loaded frame and its dispatch in the direct entry generator. -/
def directEntryWideStepTime (top : ℕ) : ℕ := 17 * lagrangeWidth top + 8 * (top + 1) + 180

private theorem direct_entry_loop_of_step {W L : ℕ} {layout : DirectEntryTraversalLayout}
    (hStep : ∀ job jobs emitted x, DirectTraversalState W layout (job :: jobs) emitted x →
      ∃ y, ExecBounded W L directEntryTraversalStepCode x y (directEntryWideStepTime layout.top) ∧
        DirectTraversalState W layout ((EntryGeneratorJob.step job).2 ++ jobs) (emitted ++ (EntryGeneratorJob.step job).1) y ∧
        EntryFrame layout.frameBase layout.frameWords layout.streamBase layout.streamSpace x y)
    {jobs : List EntryGeneratorJob} {emitted : List (Fin 8 → ℕ)} {x : Data 64}
    (hx : DirectTraversalState W layout jobs emitted x) :
    ∃ y, ExecBounded W L (.loop (.lt 28 35) directEntryTraversalStepCode) x y
        (entryGeneratorWork jobs * (directEntryWideStepTime layout.top + 2) + 2) ∧
      DirectTraversalState W layout [] (emitted ++ jobs.flatMap EntryGeneratorJob.words) y ∧
      EntryFrame layout.frameBase layout.frameWords layout.streamBase layout.streamSpace x y := by
  induction hwork : entryGeneratorWork jobs using Nat.strong_induction_on generalizing jobs emitted x with
  | _ work ih =>
    cases jobs with
    | nil =>
      have hs : ¬ (Cond.lt (28 : Fin 64) 35).Holds x := by
        simp [Cond.holds_lt, hx.constants.zero, hx.running_eq]
      exact ⟨x, (ExecBounded.loop_exit hs).mono (by omega), by simpa only [List.flatMap_nil, List.append_nil] using hx,
        fun _ _ _ => rfl⟩
    | cons job jobs =>
      obtain ⟨z, hz, hzi, hzMem⟩ := hStep job jobs emitted x hx
      have hnext : entryGeneratorWork ((EntryGeneratorJob.step job).2 ++ jobs) < work := by
        rw [entry_generator_work_step] at hwork
        omega
      obtain ⟨y, hy, hyI, hyMem⟩ := ih _ hnext hzi rfl
      have hr : (Cond.lt (28 : Fin 64) 35).Holds x := by
        simp [Cond.holds_lt, hx.constants.zero, hx.running_eq]
      refine ⟨y, (ExecBounded.loop_iter hr hz hy).mono ?_, ?_,
        fun p hp hq => (hyMem p hp hq).trans (hzMem p hp hq)⟩
      · rw [← hwork, entry_generator_work_step, Nat.add_mul, Nat.one_mul]
        omega
      · simpa only [List.flatMap_cons, List.flatMap_append, entry_generator_job_step_words job,
          List.append_assoc] using hyI

private def directControlRegs : List (Fin 64) := [9, 11, 35] ++ directStableRegs

private theorem direct_state_of_read {W : ℕ} {layout : DirectEntryTraversalLayout} {job jobs emitted x y}
    (h : DirectTraversalState W layout (job :: jobs) emitted x) (hm : y.mem = x.mem)
    (hk : ∀ i ∈ directControlRegs, y.regs i = x.regs i) :
    DirectTraversalState W layout (job :: jobs) emitted y := by
  refine ⟨(hk 1 (by decide)).trans h.top_eq, (hk 7 (by decide)).trans h.frame_base_eq,
    (hk 8 (by decide)).trans h.stream_base_eq, (hk 6 (by decide)).trans h.level_base_eq,
    (hk 10 (by decide)).trans h.level_end_eq, (hk 55 (by decide)).trans h.child_end_eq,
    (hk 35 (by decide)).trans h.running_eq, (hk 11 (by decide)).trans h.frame_eq,
    (hk 9 (by decide)).trans h.stream_eq, ?_, hm.symm ▸ h.descriptors_at, ?_, ?_, h.stream_bound,
    h.ordered_levels, h.suffix_levels, h.ready, h.tags, h.dst_bound⟩
  · exact ⟨(hk 27 (by decide)).trans h.constants.one, (hk 28 (by decide)).trans h.constants.zero,
      (hk 29 (by decide)).trans h.constants.two, (hk 30 (by decide)).trans h.constants.four,
      (hk 32 (by decide)).trans h.constants.six, (hk 34 (by decide)).trans h.constants.eight⟩
  · intro i k
    change y.mem _ = _
    rw [hm]
    exact h.frames_at i k
  · intro i k
    change y.mem _ = _
    rw [hm]
    exact h.emitted_at i k

private theorem direct_traversal_read_frame {W L : ℕ} {layout : DirectEntryTraversalLayout} {job jobs emitted x}
    (hv : layout.Valid W L) (h : DirectTraversalState W layout (job :: jobs) emitted x) :
    ∃ y, ExecBounded W L directReadFrameCode x y 18 ∧
      DirectTraversalState W layout (job :: jobs) emitted y ∧ y.mem = x.mem ∧
      directFrameRegisterWords y = directFrameWords W (directJobFrame layout job) := by
  have hcount := direct_job_frame_bound h.ordered_levels h.suffix_levels
  have hf : x.regs 11 = layout.frameBase + 8 * jobs.length := by
    rw [h.frame_eq, List.length_cons, Nat.add_sub_cancel]
  have hb : x.regs 11 + 8 ≤ layout.frameBase + layout.frameWords := by
    rw [hf, DirectEntryTraversalLayout.frameWords]
    simp only [List.length_cons] at hcount
    omega
  have hAt : directFieldsAt x.mem (x.regs 11) (directFrameWords W (directJobFrame layout job)) := by
    have hAt' : directRecordsAt x layout.frameBase (directJobFrames W layout ([job] ++ jobs)) := h.frames_at
    rw [direct_job_frames_append] at hAt'
    have ha := (entry_records_at_split hAt').2
    intro i
    rw [hf]
    rw [direct_job_frames_length W layout jobs] at ha
    exact ha ⟨0, by rw [direct_job_frames_length]; exact Nat.zero_lt_one⟩ i
  obtain ⟨y, hy, hm, hr, _⟩ := direct_read_frame_exec (L := L) h.constants.one
    (hv.frameFit.of_le hb) (hb.trans hv.frameBelow) hAt
  exact ⟨y, hy, direct_state_of_read h hm (fun i hi => hy.regs_eq
    ((by decide : ∀ j ∈ directControlRegs, directReadFrameCode.Preserves j) i hi)), hm, hr⟩

private theorem direct_traversal_read_level {W L : ℕ} {layout : DirectEntryTraversalLayout}
    {job jobs emitted x} {row : Fin 6 → ℕ} {tail : List (Fin 6 → ℕ)}
    (hv : layout.Valid W L) (h : DirectTraversalState W layout (job :: jobs) emitted x)
    (hlevels : EntryGeneratorJob.levels job = row :: tail)
    (hF : directFrameRegisterWords x = directFrameWords W (directJobFrame layout job)) :
    (Cond.lt (12 : Fin 64) 10).Holds x ∧
    ∃ y, ExecBounded W L directReadLevelCode x y 20 ∧
      DirectTraversalState W layout (job :: jobs) emitted y ∧ y.mem = x.mem ∧
      directFrameRegisterWords y = directFrameWords W (directJobFrame layout job) ∧
      directLevelRegisterWords y = directWideEntryLevelWords W row ∧
      directNextLevel y = layout.cursor tail.length := by
  have hlevel : x.regs 12 = layout.cursor (tail.length + 1) := by
    have hl := congrFun hF 0
    change x.regs 12 = layout.cursor (EntryGeneratorJob.levels job).length at hl
    rwa [hlevels] at hl
  have hs := h.suffix_levels job List.mem_cons_self
  rw [hlevels] at hs
  have hk : tail.length + 1 ≤ layout.rows.length := hs.length_le
  obtain ⟨hlt, hnext⟩ := (DirectEntryTraversalLayout.cursor_step hk)
  have hAt := h.descriptors_at.level hs
  change DirectLevelAt W (decide (layout.cursor (tail.length + 1) < layout.childEnd))
    x.mem (layout.cursor (tail.length + 1)) row at hAt
  have haddr : directNextLevel x = layout.cursor tail.length := by
    simp only [directNextLevel, hlevel, h.child_end_eq, hnext]
  have hbound : directNextLevel x ≤ layout.descriptorEnd :=
    haddr ▸ layout.cursor_le_end tail.length
  have hCond : (Cond.lt (12 : Fin 64) 10).Holds x := by
    simpa only [Cond.holds_lt, hlevel, h.level_end_eq] using hlt
  refine ⟨hCond, ?_⟩
  obtain ⟨y, hy, hm, hr, _⟩ := direct_read_level_exec (L := L) h.constants.one h.constants.zero
    (hv.descriptorFit.of_le hbound) (hbound.trans hv.descriptorBelow) (by
      change DirectLevelAt W (decide (x.regs 12 < x.regs 55)) x.mem (x.regs 12) row
      rwa [hlevel, h.child_end_eq])
  have hkeep : ∀ i ∈ directControlRegs ++ directFrameRegs, y.regs i = x.regs i := fun i hi =>
    hy.regs_eq ((by decide : ∀ j ∈ directControlRegs ++ directFrameRegs, directReadLevelCode.Preserves j) i hi)
  have hF' : directFrameRegisterWords y = directFrameRegisterWords x := by
    funext i
    exact hkeep _ (List.mem_append_right _ (List.getElem_mem i.isLt))
  have hNext' : directNextLevel y = layout.cursor tail.length := by
    simpa only [directNextLevel, hkeep 12 (by decide), hkeep 55 (by decide)] using haddr
  exact ⟨y, hy, direct_state_of_read h hm (fun i hi => hkeep i (List.mem_append_left _ hi)), hm,
    hF'.trans hF, hr, hNext'⟩

private theorem direct_frame_top_space {W : ℕ} {layout : DirectEntryTraversalLayout} {job jobs emitted x}
    (h : DirectTraversalState W layout (job :: jobs) emitted x) :
    x.regs 11 + 8 ≤ layout.frameBase + layout.frameWords := by
  have hh := direct_job_frame_bound h.ordered_levels h.suffix_levels
  rw [h.frame_eq, List.length_cons, Nat.add_sub_cancel, DirectEntryTraversalLayout.frameWords]
  simp only [List.length_cons] at hh
  omega

private theorem direct_frame_stream_sep {W L : ℕ} {layout : DirectEntryTraversalLayout} {job jobs emitted x}
    (hv : layout.Valid W L) (h : DirectTraversalState W layout (job :: jobs) emitted x)
    (hS : x.regs 9 + 8 ≤ layout.streamBase + layout.streamSpace) :
    DisjointWords (x.regs 9) 8 (x.regs 11) 8 := by
  have hf := direct_frame_top_space h
  have hs := hv.frameStream
  unfold DisjointWords at hs ⊢
  have he := h.frame_eq
  have hs' := h.stream_eq
  omega

private theorem direct_pop_effect {W : ℕ} {layout : DirectEntryTraversalLayout}
    {job jobs emitted records x y} (h : DirectTraversalState W layout (job :: jobs) emitted x)
    (hstep : EntryGeneratorJob.step job = (records, []))
    (hfixed : ∀ i ∈ directStableRegs, y.regs i = x.regs i)
    (hF : y.regs 11 = if x.regs 7 < x.regs 11 then x.regs 11 - 8 else x.regs 11)
    (hR : y.regs 35 = if x.regs 7 < x.regs 11 then x.regs 35 else 0)
    (hS : y.regs 9 = x.regs 9 + 8 * records.length)
    (hwords : directRecordsAt y (x.regs 9) (records.map (directEncodedWords W)))
    (hm : FrameWords x y (x.regs 9) (8 * records.length)) :
    DirectTraversalEffect W layout job jobs x y := by
  have hf : x.regs 11 = layout.frameBase + 8 * jobs.length := by
    rw [h.frame_eq, List.length_cons, Nat.add_sub_cancel]
  refine ⟨hfixed, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hstep, List.nil_append, hF, h.frame_base_eq, hf]
    cases jobs <;> simp only [List.length_nil, List.length_cons] <;> split <;> omega
  · rw [hstep, List.nil_append, hR, h.frame_base_eq, hf, h.running_eq]
    cases jobs <;> simp
  · simpa only [hstep] using hS
  · rw [hstep]
    exact entry_records_at_nil _ _
  · simpa only [hstep] using hwords
  · exact fun p _ hp => hm p (by simpa only [hstep] using hp)

private theorem direct_emit_pop_effect {W : ℕ} {layout : DirectEntryTraversalLayout}
    {job jobs emitted row x y} (h : DirectTraversalState W layout (job :: jobs) emitted x)
    (hstep : EntryGeneratorJob.step job = ([row], []))
    (hp : DirectEmitPopPost x y (directEncodedWords W row)) :
    DirectTraversalEffect W layout job jobs x y :=
  direct_pop_effect h hstep hp.regs hp.frame hp.running hp.stream (entry_records_at_singleton hp.words) hp.memory

private theorem direct_replace_effect {W : ℕ} {layout : DirectEntryTraversalLayout}
    {job jobs emitted next records x y} (h : DirectTraversalState W layout (job :: jobs) emitted x)
    (hstep : EntryGeneratorJob.step job = (records, [next]))
    (hfixed : ∀ i ∈ directStableRegs, y.regs i = x.regs i)
    (hF : y.regs 11 = x.regs 11) (hR : y.regs 35 = x.regs 35)
    (hS : y.regs 9 = x.regs 9 + 8 * records.length)
    (hframes : directFieldsAt y.mem (x.regs 11) (directFrameWords W (directJobFrame layout next)))
    (hwords : directRecordsAt y (x.regs 9) (records.map (directEncodedWords W)))
    (hm : EntryFrame (x.regs 11) 8 (x.regs 9) (8 * records.length) x y) :
    DirectTraversalEffect W layout job jobs x y := by
  exact ⟨hfixed, by rw [hstep, hF, h.frame_eq]; rfl, by rw [hstep, hR, h.running_eq]; rfl,
    by rw [hstep, hS], by rw [hstep]; exact entry_records_at_singleton hframes,
    by rw [hstep]; exact hwords, by rw [hstep]; exact hm⟩

private theorem direct_emit_resume_effect {W : ℕ} {layout : DirectEntryTraversalLayout}
    {job jobs emitted next row x y} (h : DirectTraversalState W layout (job :: jobs) emitted x)
    (hstep : EntryGeneratorJob.step job = ([row], [next]))
    (hframe : directFrameRegisterWords (x.set 15 2) = directFrameWords W (directJobFrame layout next))
    (hp : DirectEmitResumePost x y (directEncodedWords W row)) :
    DirectTraversalEffect W layout job jobs x y :=
  direct_replace_effect h hstep hp.regs hp.frame hp.running hp.stream
    (hframe ▸ hp.frame_words) (entry_records_at_singleton hp.words) hp.memory

private theorem direct_push_effect {W : ℕ} {layout : DirectEntryTraversalLayout}
    {job jobs emitted child parent x y} (h : DirectTraversalState W layout (job :: jobs) emitted x)
    (hstep : EntryGeneratorJob.step job = ([], [child, parent]))
    (hfixed : ∀ i ∈ directStableRegs, y.regs i = x.regs i)
    (hF : y.regs 11 = x.regs 11 + 8) (hR : y.regs 35 = x.regs 35) (hS : y.regs 9 = x.regs 9)
    (ha : directFieldsAt y.mem (x.regs 11) (directFrameWords W (directJobFrame layout parent)))
    (hb : directFieldsAt y.mem (x.regs 11 + 8) (directFrameWords W (directJobFrame layout child)))
    (hm : FrameWords x y (x.regs 11) 16) :
    DirectTraversalEffect W layout job jobs x y := by
  refine ⟨hfixed, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hstep, hF, h.frame_eq]
    simp only [List.cons_append, List.nil_append, List.length_cons]
    omega
  · rw [hstep, hR, h.running_eq]
    rfl
  · simpa only [hstep, List.length_nil, Nat.mul_zero, Nat.add_zero] using hS
  · rw [hstep]
    exact entry_records_at_pair ha hb
  · rw [hstep]
    exact entry_records_at_nil _ _
  · exact fun p hp _ => hm p (by simpa only [hstep, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul] using hp)

private def directTaggedCode : Code Basis.standard 64 :=
  .branch (.eq 18 28) (.seq directAdvanceLevelCode directWriteFrameCode) <|
  .branch (.eq 18 27) (.branch (.eq 15 28) directEnterChildCode directFinishChildCode)
    directGenerateLowerCode

private def directLoadedCode : Code Basis.standard 64 :=
  .branch (.lt 12 10) (.seq directReadLevelCode directTaggedCode) directEmitQueryCode

private theorem direct_loaded_values {W : ℕ} {x : Data 64} {f : EntryGeneratorFrame}
    (h : directFrameRegisterWords x = directFrameWords W f) :
    x.regs 12 = f.level ∧ x.regs 13 = f.mask % 2 ^ W ∧ x.regs 14 = f.destination ∧
    x.regs 15 = f.phase ∧ x.regs 16 = f.pending % 2 ^ W ∧ x.regs 17 = f.selected ∧
    x.regs 50 = f.mask / 2 ^ W ∧ x.regs 51 = f.pending / 2 ^ W :=
  ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3, congrFun h 4, congrFun h 5,
    congrFun h 6, congrFun h 7⟩

private theorem direct_loaded_row {W : ℕ} {x : Data 64} {row : Fin 6 → ℕ}
    (h : directLevelRegisterWords x = directWideEntryLevelWords W row) :
    x.regs 18 = row 0 ∧ x.regs 19 = row 1 % 2 ^ W ∧ x.regs 20 = row 2 % 2 ^ W ∧
    x.regs 21 = row 3 ∧ x.regs 22 = row 4 ∧ x.regs 23 = row 5 ∧
    x.regs 52 = row 1 / 2 ^ W ∧ x.regs 53 = row 2 / 2 ^ W :=
  ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3, congrFun h 4, congrFun h 5,
    congrFun h 6, congrFun h 7⟩

private theorem direct_query_effect {W L mask dst : ℕ} {layout : DirectEntryTraversalLayout} {jobs emitted x}
    (hv : layout.Valid W L)
    (h : DirectTraversalState W layout (EntryGeneratorJob.descend [] mask dst :: jobs) emitted x)
    (hF : directFrameRegisterWords x = directFrameWords W
      (directJobFrame layout (EntryGeneratorJob.descend [] mask dst))) :
    ∃ y, ExecBounded W L directLoadedCode x y 28 ∧
      DirectTraversalEffect W layout (EntryGeneratorJob.descend [] mask dst) jobs x y := by
  have hstep : EntryGeneratorJob.step (EntryGeneratorJob.descend [] mask dst) =
      ([entryQueryWords mask dst], []) := rfl
  have hs := (direct_effect_space h).2
  rw [hstep] at hs
  have hs' : x.regs 9 + 8 ≤ layout.streamBase + layout.streamSpace := hs
  have hf : x.regs 11 ≤ layout.frameBase + layout.frameWords := by
    have hh := direct_frame_top_space h
    omega
  obtain ⟨y, hy, hp⟩ := direct_emit_query_exec h.constants (hv.frameFit.of_le hf)
    (hv.streamFit.of_le hs') (hs'.trans hv.streamBelow)
  have hd : x.regs 14 = dst := congrFun hF 2
  have hlo : x.regs 13 = mask % 2 ^ W := congrFun hF 1
  have hhi : x.regs 50 = mask / 2 ^ W := congrFun hF 6
  have he : (![0, x.regs 14, x.regs 13, x.regs 50, 0, 0, 0, 0] : Fin 8 → ℕ) =
      directEncodedWords W (entryQueryWords mask dst) := by
    rw [hd, hlo, hhi]
    rfl
  have hl : x.regs 12 = layout.cursor 0 := congrFun hF 0
  have hstop : ¬ (Cond.lt (12 : Fin 64) 10).Holds x := by
    rw [Cond.holds_lt, hl, layout.cursor_nil, h.level_end_eq]
    exact Nat.lt_irrefl _
  exact ⟨y, ExecBounded.branch_neg hstop hy, direct_emit_pop_effect h hstep (he ▸ hp)⟩

private theorem direct_skip_effect {W L mask dst : ℕ} {layout : DirectEntryTraversalLayout}
    {row : Fin 6 → ℕ} {tail : List (Fin 6 → ℕ)} {jobs emitted x}
    (hv : layout.Valid W L)
    (h : DirectTraversalState W layout (EntryGeneratorJob.descend (row :: tail) mask dst :: jobs) emitted x)
    (hF : directFrameRegisterWords x = directFrameWords W
      (directJobFrame layout (EntryGeneratorJob.descend (row :: tail) mask dst)))
    (hNext : directNextLevel x = layout.cursor tail.length) (h0 : row 0 = 0) :
    ∃ y, ExecBounded W L (.seq directAdvanceLevelCode directWriteFrameCode) x y 21 ∧
      DirectTraversalEffect W layout (EntryGeneratorJob.descend (row :: tail) mask dst) jobs x y := by
  have hstep : EntryGeneratorJob.step (EntryGeneratorJob.descend (row :: tail) mask dst) =
      ([], [EntryGeneratorJob.descend tail mask dst]) := by simp only [EntryGeneratorJob.step, h0, ite_true]
  have ha : Fits W (directNextLevel x) := hv.descriptorFit.of_le (hNext ▸ layout.cursor_le_end tail.length)
  let a := x.set 12 (directNextLevel x)
  have haExec : ExecBounded W L directAdvanceLevelCode x a 3 :=
    direct_advance_level_exec h.constants.six h.constants.eight ha
  have hfit := direct_frame_top_space h
  obtain ⟨y, hy, hyWords, hm, _⟩ := direct_write_frame_exec (L := L) (x := a)
    h.constants.one (hv.frameFit.of_le hfit) (hfit.trans hv.frameBelow)
  have he := haExec.seq hy
  have hk : ∀ i ∈ directControlRegs, y.regs i = x.regs i := fun i hi =>
    he.regs_eq ((by decide : ∀ j ∈ directControlRegs,
      (Code.seq directAdvanceLevelCode directWriteFrameCode).Preserves j) i hi)
  have hWords : directFrameRegisterWords a = directFrameWords W
      (directJobFrame layout (EntryGeneratorJob.descend tail mask dst)) := by
    funext i
    fin_cases i
    · exact (Data.set_regs_self ..).trans hNext
    all_goals exact (Data.set_regs_of_ne (by decide) _).trans (congrFun hF _)
  refine ⟨y, he, direct_replace_effect h hstep (fun i hi => hk i (List.mem_append_right _ hi))
    (hk 11 (by decide)) (hk 35 (by decide)) (by simpa using hk 9 (by decide))
    (hWords ▸ hyWords) (entry_records_at_nil _ _) (fun p hp _ => hm p hp)⟩

private theorem direct_push_keep : ∀ i ∈ directStableRegs,
    i ∈ ([1, 6, 7, 8, 9, 10, 27, 28, 29, 30, 32, 34, 35, 55] : List (Fin 64)) := by decide

private theorem direct_enter_child_effect {W L mask dst : ℕ} {layout : DirectEntryTraversalLayout}
    {row : Fin 6 → ℕ} {tail : List (Fin 6 → ℕ)} {jobs emitted x}
    (hv : layout.Valid W L)
    (h : DirectTraversalState W layout (EntryGeneratorJob.descend (row :: tail) mask dst :: jobs) emitted x)
    (hF : directFrameRegisterWords x = directFrameWords W
      (directJobFrame layout (EntryGeneratorJob.descend (row :: tail) mask dst)))
    (hL : directLevelRegisterWords x = directWideEntryLevelWords W row)
    (hNext : directNextLevel x = layout.cursor tail.length) (h1 : row 0 = 1) :
    ∃ y, ExecBounded W L directEnterChildCode x y (17 * lagrangeWidth layout.top + 80) ∧
      DirectTraversalEffect W layout (EntryGeneratorJob.descend (row :: tail) mask dst) jobs x y := by
  let job := EntryGeneratorJob.descend (row :: tail) mask dst
  let rotated := rotateMask (row 1) mask (row 2)
  let child := EntryGeneratorJob.descend tail rotated dst
  let parent := EntryGeneratorJob.finishChild row tail mask dst
  have hstep : EntryGeneratorJob.step job = ([], [child, parent]) := by
    simp only [job, EntryGeneratorJob.step, h1, Nat.one_ne_zero, ite_false, ite_true, child, parent, rotated]
  have hReady := h.ready _ List.mem_cons_self
  change directEntryReady W layout.top (row :: tail) mask at hReady
  simp only [directEntryReady, h1, Nat.one_ne_zero, ite_false, ite_true] at hReady
  obtain ⟨hMask, hWidth, hPair, hw, hMaskN, hShift, _, _⟩ := hReady
  obtain ⟨hf0, hf1, hf2, _, hf4, hf5, hf6, hf7⟩ := direct_loaded_values hF
  obtain ⟨_, hl1, hl2, _, _, _, _, _⟩ := direct_loaded_row hL
  have hxWidth : x.regs 19 = row 1 := hl1.trans (Nat.mod_eq_of_lt hWidth)
  have hxShift : x.regs 20 = row 2 := hl2.trans (Nat.mod_eq_of_lt (hWidth.of_le hShift))
  have hMaskLo : Fits W (x.regs 13) := by
    change x.regs 13 = mask % 2 ^ W at hf1
    rw [hf1]
    exact Nat.mod_lt _ (Nat.two_pow_pos W)
  have hMaskHi : Fits W (x.regs 50) := by
    change x.regs 50 = mask / 2 ^ W at hf6
    rw [hf6, Fits, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos W), ← pow_add, ← two_mul]
    exact hMask.trans_le (Nat.pow_le_pow_right two_pos hv.maskWidth)
  have hMaskPair : twoWordValue W (x.regs 13) (x.regs 50) = mask := by
    rw [hf1, hf6]
    exact twoWordValue_split _ _
  have hb := (direct_effect_space h).1
  change x.regs 11 + 8 * (EntryGeneratorJob.step job).2.length ≤ _ at hb
  rw [hstep] at hb
  have hb' : x.regs 11 + 16 ≤ layout.frameBase + layout.frameWords := hb
  obtain ⟨y, hy, hYframe, hParent, hChild, hm, hk⟩ := direct_enter_child_exec
    (show 0 < W by have := hv.wordWidth; omega) h.constants.one h.constants.zero h.constants.six h.constants.eight
    (hxWidth.symm ▸ hWidth) (hxWidth.symm ▸ hPair) (by rwa [hxWidth, hxShift]) hMaskLo hMaskHi
    (by rwa [hMaskPair, hxWidth]) (hv.descriptorFit.of_le (hNext ▸ layout.cursor_le_end tail.length))
    (hv.frameFit.of_le hb') (hb'.trans hv.frameBelow)
  refine ⟨y, hy.mono (by rw [hxWidth]; omega), direct_push_effect h hstep
    (fun i hi => hk i (direct_push_keep i hi)) hYframe (hk 35 (by decide)) (hk 9 (by decide)) ?_ ?_ hm⟩
  · rw [hf0, hf1, hf2, hf4, hf5, hf6, hf7] at hParent
    exact hParent
  · have hdst : x.regs 14 = dst := congrFun hF 2
    rw [hNext, hxWidth, hMaskPair, hxShift, hdst] at hChild
    simpa only [child, rotated, directJobFrame, EntryGeneratorJob.frameAt, EntryGeneratorJob.levels,
      directFrameWords, Nat.zero_mod, Nat.zero_div] using hChild

private theorem direct_frame_dst_fit {W L : ℕ} {layout : DirectEntryTraversalLayout} {job jobs emitted x}
    (hv : layout.Valid W L) (h : DirectTraversalState W layout (job :: jobs) emitted x)
    (hF : directFrameRegisterWords x = directFrameWords W (directJobFrame layout job)) :
    Fits W (x.regs 14 + 2) := by
  have hdst : x.regs 14 = (EntryGeneratorJob.frameAt 0 job).destination := congrFun hF 2
  have hb := h.dst_bound job List.mem_cons_self
  have hl := Nat.sub_le layout.rows.length (EntryGeneratorJob.levels job).length
  exact hv.slots.of_le (by omega)

private theorem direct_finish_child_effect {W L mask dst : ℕ} {layout : DirectEntryTraversalLayout}
    {row : Fin 6 → ℕ} {tail : List (Fin 6 → ℕ)} {jobs emitted x}
    (hv : layout.Valid W L)
    (h : DirectTraversalState W layout (EntryGeneratorJob.finishChild row tail mask dst :: jobs) emitted x)
    (hF : directFrameRegisterWords x = directFrameWords W
      (directJobFrame layout (EntryGeneratorJob.finishChild row tail mask dst)))
    (hL : directLevelRegisterWords x = directWideEntryLevelWords W row) :
    ∃ y, ExecBounded W L directFinishChildCode x y 23 ∧
      DirectTraversalEffect W layout (EntryGeneratorJob.finishChild row tail mask dst) jobs x y := by
  have hstep : EntryGeneratorJob.step (EntryGeneratorJob.finishChild row tail mask dst) =
      ([entryChildWords row dst], []) := rfl
  have hs := (direct_effect_space h).2
  rw [hstep] at hs
  have hs' : x.regs 9 + 8 ≤ layout.streamBase + layout.streamSpace := hs
  have hf : x.regs 11 ≤ layout.frameBase + layout.frameWords := by
    have hh := direct_frame_top_space h
    omega
  have ha : Fits W (row 3 + 4) := (h.ready _ List.mem_cons_self).2
  obtain ⟨_, _, _, hDeg, hMod, hPoint, _, _⟩ := direct_loaded_row hL
  have hdst : x.regs 14 = dst := congrFun hF 2
  obtain ⟨y, hy, hp⟩ := direct_finish_child_exec h.constants (by rwa [hDeg]) (hv.frameFit.of_le hf)
    (hv.streamFit.of_le hs') (hs'.trans hv.streamBelow)
  have he : (![1, x.regs 14, x.regs 14, x.regs 21 + 4, 0, x.regs 21, x.regs 22, x.regs 23] : Fin 8 → ℕ) =
      directEncodedWords W (entryChildWords row dst) := by
    rw [hdst, hDeg, hMod, hPoint]
    rfl
  exact ⟨y, hy, direct_emit_pop_effect h hstep (he ▸ hp)⟩

private theorem direct_finish_base_effect {W L mask dst : ℕ} {layout : DirectEntryTraversalLayout}
    {row : Fin 6 → ℕ} {tail : List (Fin 6 → ℕ)} {jobs emitted x}
    (hv : layout.Valid W L)
    (h : DirectTraversalState W layout (EntryGeneratorJob.finishBase row tail mask dst :: jobs) emitted x)
    (hF : directFrameRegisterWords x = directFrameWords W
      (directJobFrame layout (EntryGeneratorJob.finishBase row tail mask dst))) :
    ∃ y, ExecBounded W L directFinishBaseCode x y 42 ∧
      DirectTraversalEffect W layout (EntryGeneratorJob.finishBase row tail mask dst) jobs x y := by
  let next := EntryGeneratorJob.terms row tail mask dst (row 1) false
  have hstep : EntryGeneratorJob.step (EntryGeneratorJob.finishBase row tail mask dst) =
      ([entryClearWords dst], [next]) := rfl
  have hs := (direct_effect_space h).2
  rw [hstep] at hs
  have hs' : x.regs 9 + 8 ≤ layout.streamBase + layout.streamSpace := hs
  have hf := direct_frame_top_space h
  have hThree : Fits W 3 := (show 3 < (2 : ℕ) ^ 2 from by decide).trans_le
    (Nat.pow_le_pow_right two_pos (by have := hv.wordWidth; omega))
  obtain ⟨y, hy, hp⟩ := direct_finish_base_exec h.constants hThree (hv.streamFit.of_le hs')
    (hv.frameFit.of_le hf) (hs'.trans hv.streamBelow) (hf.trans hv.frameBelow) (direct_frame_stream_sep hv h hs')
  have hdst : x.regs 14 = dst := congrFun hF 2
  have he : (![3, x.regs 14, 0, 0, 0, 0, 0, 0] : Fin 8 → ℕ) =
      directEncodedWords W (entryClearWords dst) := by rw [hdst]; rfl
  have hFrame : directFrameRegisterWords (x.set 15 2) = directFrameWords W (directJobFrame layout next) := by
    funext i
    fin_cases i
    · exact (Data.set_regs_of_ne (by decide) _).trans (congrFun hF 0)
    · exact (Data.set_regs_of_ne (by decide) _).trans (congrFun hF 1)
    · exact (Data.set_regs_of_ne (by decide) _).trans (congrFun hF 2)
    · exact Data.set_regs_self _ _ _
    · exact (Data.set_regs_of_ne (by decide) _).trans (congrFun hF 4)
    · exact (Data.set_regs_of_ne (by decide) _).trans (congrFun hF 5)
    · exact (Data.set_regs_of_ne (by decide) _).trans (congrFun hF 6)
    · exact (Data.set_regs_of_ne (by decide) _).trans (congrFun hF 7)
  exact ⟨y, hy, direct_emit_resume_effect h hstep hFrame (he ▸ hp)⟩

private theorem direct_finish_term_effect {W L mask dst pending : ℕ} {layout : DirectEntryTraversalLayout}
    {row : Fin 6 → ℕ} {tail : List (Fin 6 → ℕ)} {selected : Bool} {jobs emitted x}
    (hv : layout.Valid W L)
    (h : DirectTraversalState W layout (EntryGeneratorJob.finishTerm row tail mask dst pending selected :: jobs) emitted x)
    (hF : directFrameRegisterWords x = directFrameWords W
      (directJobFrame layout (EntryGeneratorJob.finishTerm row tail mask dst pending selected)))
    (hL : directLevelRegisterWords x = directWideEntryLevelWords W row) :
    ∃ y, ExecBounded W L directFinishTermCode x y 39 ∧
      DirectTraversalEffect W layout (EntryGeneratorJob.finishTerm row tail mask dst pending selected) jobs x y := by
  let next := EntryGeneratorJob.terms row tail mask dst pending selected
  have hstep : EntryGeneratorJob.step (EntryGeneratorJob.finishTerm row tail mask dst pending selected) =
      ([entryHornerWords row dst selected], [next]) := rfl
  have hs := (direct_effect_space h).2
  rw [hstep] at hs
  have hs' : x.regs 9 + 8 ≤ layout.streamBase + layout.streamSpace := hs
  have hf := direct_frame_top_space h
  obtain ⟨y, hy, hp⟩ := direct_finish_term_exec h.constants (direct_frame_dst_fit hv h hF)
    (hv.streamFit.of_le hs') (hv.frameFit.of_le hf) (hs'.trans hv.streamBelow) (hf.trans hv.frameBelow)
    (direct_frame_stream_sep hv h hs')
  have hdst : x.regs 14 = dst := congrFun hF 2
  have hsel : x.regs 17 = selected.toNat := congrFun hF 5
  obtain ⟨_, _, _, hDeg, hMod, hPoint, _, _⟩ := direct_loaded_row hL
  have he : (![2, x.regs 14, x.regs 14 + 2, x.regs 17, x.regs 14 + 1,
      x.regs 21, x.regs 22, x.regs 23] : Fin 8 → ℕ) =
      directEncodedWords W (entryHornerWords row dst selected) := by
    rw [hdst, hsel, hDeg, hMod, hPoint]
    rfl
  have hFrame : directFrameRegisterWords (x.set 15 2) = directFrameWords W (directJobFrame layout next) := by
    funext i
    fin_cases i
    · exact (Data.set_regs_of_ne (by decide) _).trans (congrFun hF 0)
    · exact (Data.set_regs_of_ne (by decide) _).trans (congrFun hF 1)
    · exact (Data.set_regs_of_ne (by decide) _).trans (congrFun hF 2)
    · exact Data.set_regs_self _ _ _
    · exact (Data.set_regs_of_ne (by decide) _).trans (congrFun hF 4)
    · exact (Data.set_regs_of_ne (by decide) _).trans (congrFun hF 5)
    · exact (Data.set_regs_of_ne (by decide) _).trans (congrFun hF 6)
    · exact (Data.set_regs_of_ne (by decide) _).trans (congrFun hF 7)
  exact ⟨y, hy, direct_emit_resume_effect h hstep hFrame (he ▸ hp)⟩

private theorem direct_done_terms_effect {W L mask dst : ℕ} {layout : DirectEntryTraversalLayout}
    {row : Fin 6 → ℕ} {tail : List (Fin 6 → ℕ)} {selected : Bool} {jobs emitted x}
    (hv : layout.Valid W L)
    (h : DirectTraversalState W layout (EntryGeneratorJob.terms row tail mask dst 0 selected :: jobs) emitted x) :
    ∃ y, ExecBounded W L directPopFrameCode x y 3 ∧
      DirectTraversalEffect W layout (EntryGeneratorJob.terms row tail mask dst 0 selected) jobs x y := by
  have hstep : EntryGeneratorJob.step (EntryGeneratorJob.terms row tail mask dst 0 selected) = ([], []) := rfl
  have hf := direct_frame_top_space h
  have hf' : x.regs 11 ≤ layout.frameBase + layout.frameWords := by omega
  obtain ⟨y, hy, hm, hF, hR, hk⟩ := direct_pop_frame_exec (L := L) h.constants.eight h.constants.zero
    (hv.frameFit.of_le hf')
  have hskip : ∀ i ∈ directStableRegs, i ≠ 11 ∧ i ≠ 35 := by decide
  exact ⟨y, hy, direct_pop_effect h hstep (fun i hi => hk i (hskip i hi).1 (hskip i hi).2)
    hF hR (by simpa using hk 9 (by decide) (by decide)) (entry_records_at_nil _ _) (fun _ _ => congrFun hm _)⟩

private theorem direct_enter_lower_effect {W L mask dst : ℕ} {layout : DirectEntryTraversalLayout}
    {row : Fin 6 → ℕ} {tail : List (Fin 6 → ℕ)} {jobs emitted x}
    (hv : layout.Valid W L)
    (h : DirectTraversalState W layout (EntryGeneratorJob.descend (row :: tail) mask dst :: jobs) emitted x)
    (hF : directFrameRegisterWords x = directFrameWords W
      (directJobFrame layout (EntryGeneratorJob.descend (row :: tail) mask dst)))
    (hL : directLevelRegisterWords x = directWideEntryLevelWords W row)
    (hNext : directNextLevel x = layout.cursor tail.length) (h0 : row 0 ≠ 0) (h1 : row 0 ≠ 1) :
    ∃ y, ExecBounded W L directEnterLowerCode x y 49 ∧
      DirectTraversalEffect W layout (EntryGeneratorJob.descend (row :: tail) mask dst) jobs x y := by
  let job := EntryGeneratorJob.descend (row :: tail) mask dst
  let child := EntryGeneratorJob.descend tail mask (dst + 1)
  let parent := EntryGeneratorJob.finishBase row tail mask dst
  have hstep : EntryGeneratorJob.step job = ([], [child, parent]) := by
    simp only [job, EntryGeneratorJob.step, ite_eq_right h0, ite_eq_right h1, child, parent]
  have hb := (direct_effect_space h).1
  change x.regs 11 + 8 * (EntryGeneratorJob.step job).2.length ≤ _ at hb
  rw [hstep] at hb
  have hb' : x.regs 11 + 16 ≤ layout.frameBase + layout.frameWords := hb
  obtain ⟨y, hy, hYframe, hParent, hChild, hm, hk⟩ := direct_enter_lower_exec h.constants
    ((direct_frame_dst_fit hv h hF).of_le (by omega))
    (hv.descriptorFit.of_le (hNext ▸ layout.cursor_le_end tail.length))
    (hv.frameFit.of_le hb') (hb'.trans hv.frameBelow)
  have hf2 : x.regs 14 = dst := congrFun hF 2
  obtain ⟨hf0, hf1, _, _, _, hf5, hf6, _⟩ := direct_loaded_values hF
  obtain ⟨_, hl1, _, _, _, _, hl6, _⟩ := direct_loaded_row hL
  refine ⟨y, hy, direct_push_effect h hstep (fun i hi => hk i (direct_push_keep i hi))
    hYframe (hk 35 (by decide)) (hk 9 (by decide)) ?_ ?_ hm⟩
  · rw [hf0, hf1, hf2, hl1, hf5, hf6, hl6] at hParent
    exact hParent
  · rw [hNext, hf1, hf2, hf6] at hChild
    simpa only [child, directJobFrame, EntryGeneratorJob.frameAt, EntryGeneratorJob.levels,
      directFrameWords, Nat.zero_mod, Nat.zero_div] using hChild

private theorem direct_split_hi_fit {W top a : ℕ} (hWidth : lagrangeWidth top ≤ 2 * W)
    (ha : a < 2 ^ lagrangeWidth top) : Fits W (a / 2 ^ W) := by
  rw [Fits, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos W), ← pow_add, ← two_mul]
  exact ha.trans_le (Nat.pow_le_pow_right two_pos hWidth)

private theorem direct_enter_term_effect {W L mask dst pending : ℕ} {layout : DirectEntryTraversalLayout}
    {row : Fin 6 → ℕ} {tail : List (Fin 6 → ℕ)} {selected : Bool} {jobs emitted x}
    (hv : layout.Valid W L)
    (h : DirectTraversalState W layout (EntryGeneratorJob.terms row tail mask dst pending selected :: jobs) emitted x)
    (hF : directFrameRegisterWords x = directFrameWords W
      (directJobFrame layout (EntryGeneratorJob.terms row tail mask dst pending selected)))
    (hL : directLevelRegisterWords x = directWideEntryLevelWords W row)
    (hNext : directNextLevel x = layout.cursor tail.length) (hp : pending ≠ 0) (high : Bool)
    (hh : if high then 0 < pending / 2 ^ W else pending / 2 ^ W = 0) :
    ∃ y, ExecBounded W L (directEnterTermCode high) x y (8 * (layout.top + 1) + 80) ∧
      DirectTraversalEffect W layout (EntryGeneratorJob.terms row tail mask dst pending selected) jobs x y := by
  let job := EntryGeneratorJob.terms row tail mask dst pending selected
  let child := EntryGeneratorJob.descend tail (mask ||| (1 <<< pending.log2)) (dst + 2)
  let parent := EntryGeneratorJob.finishTerm row tail mask dst (pending % 2 ^ pending.log2) ((row 2).testBit pending.log2)
  have hstep : EntryGeneratorJob.step job = ([], [child, parent]) := by
    simp only [job, EntryGeneratorJob.step, ite_eq_right hp, child, parent]
  have hb := (direct_effect_space h).1
  change x.regs 11 + 8 * (EntryGeneratorJob.step job).2.length ≤ _ at hb
  rw [hstep] at hb
  have hb' : x.regs 11 + 16 ≤ layout.frameBase + layout.frameWords := hb
  have hReady : pending < 2 ^ lagrangeWidth layout.top ∧ mask < 2 ^ lagrangeWidth layout.top ∧ _ :=
    h.ready _ List.mem_cons_self
  have hf0 : x.regs 12 = layout.cursor (tail.length + 1) := congrFun hF 0
  have hf1 : x.regs 13 = mask % 2 ^ W := congrFun hF 1
  have hf2 : x.regs 14 = dst := congrFun hF 2
  have hf4 : x.regs 16 = pending % 2 ^ W := congrFun hF 4
  have hf6 : x.regs 50 = mask / 2 ^ W := congrFun hF 6
  have hf7 : x.regs 51 = pending / 2 ^ W := congrFun hF 7
  obtain ⟨_, _, hl2, _, _, _, _, hl7⟩ := direct_loaded_row hL
  have hlp : 0 < x.regs (if high then 51 else 16) := by
    cases high
    · have he := Nat.mod_add_div pending (2 ^ W)
      change pending / 2 ^ W = 0 at hh
      rw [hh, mul_zero, Nat.add_zero] at he
      rw [show (if false then (51 : Fin 64) else 16) = 16 from rfl, hf4, he]
      exact Nat.zero_lt_of_ne_zero hp
    · exact hf7.symm ▸ hh
  have hBound : x.regs (if high then 51 else 16) < 2 ^ (2 ^ (x.regs 1 + 1)) := by
    rw [h.top_eq]
    have he : 2 ^ lagrangeWidth layout.top ≤ 2 ^ (2 ^ (layout.top + 1)) :=
      Nat.pow_le_pow_right two_pos (Nat.sub_le ..)
    apply lt_of_le_of_lt _ (hReady.1.trans_le he)
    cases high
    · exact hf4.symm ▸ Nat.mod_le _ _
    · exact hf7.symm ▸ Nat.div_le_self _ _
  have hPendingFit : Fits W (x.regs (if high then 51 else 16)) := by
    cases high
    · exact hf4.symm ▸ Nat.mod_lt _ (Nat.two_pow_pos W)
    · exact hf7.symm ▸ direct_split_hi_fit hv.maskWidth hReady.1
  have hMaskFit : Fits W (x.regs (if high then 50 else 13)) := by
    cases high
    · exact hf1.symm ▸ Nat.mod_lt _ (Nat.two_pow_pos W)
    · exact hf6.symm ▸ direct_split_hi_fit hv.maskWidth hReady.2.1
  obtain ⟨y, hy, hYframe, hParent, hChild, hm, hk⟩ := direct_enter_term_exec high h.constants.one
    h.constants.zero h.constants.two h.constants.six h.constants.eight (by rw [h.top_eq]; exact hv.wordWidth)
    hlp hBound hPendingFit hMaskFit (direct_frame_dst_fit hv h hF)
    (hv.descriptorFit.of_le (hNext ▸ layout.cursor_le_end tail.length))
    (hv.frameFit.of_le hb') (hb'.trans hv.frameBelow)
  have hOrders : directTermParentWords high x = directFrameWords W (directJobFrame layout parent) ∧
      directTermChildWords high x = directFrameWords W (directJobFrame layout child) := by
    cases high
    · obtain ⟨_, _, hpl, hph, hml, hmh, hs⟩ := directTermBitLow (mask := mask) (subset := row 2)
        (Nat.zero_lt_of_ne_zero hp) hh
      constructor
      · simp only [directTermParentWords, directTermBit, Bool.false_eq_true, ite_false,
          hf0, hf1, hf2, hf4, hf6, hf7, hl2, directTermSelectedBit, parent, directJobFrame,
          EntryGeneratorJob.frameAt, EntryGeneratorJob.levels, List.length_cons, directFrameWords,
          hpl, hph, hs]
      · simp only [directTermChildWords, directTermBit, Bool.false_eq_true, ite_false,
          hNext, hf1, hf2, hf4, hf6, child, directJobFrame, EntryGeneratorJob.frameAt,
          EntryGeneratorJob.levels, directFrameWords, hml, hmh, Nat.zero_mod, Nat.zero_div]
    · obtain ⟨_, hpl, hph, hml, hmh, hs⟩ := directTermBitHigh (mask := mask) (subset := row 2) hh
      constructor
      · simp only [directTermParentWords, directTermBit, ite_true, hf0, hf1, hf2, hf4, hf6, hf7, hl7,
          directTermSelectedBit, parent, directJobFrame, EntryGeneratorJob.frameAt, EntryGeneratorJob.levels,
          List.length_cons, directFrameWords, hpl, hph, hs]
      · simp only [directTermChildWords, directTermBit, ite_true, hNext, hf1, hf2, hf6, hf7,
          child, directJobFrame, EntryGeneratorJob.frameAt, EntryGeneratorJob.levels, directFrameWords,
          hml, hmh, Nat.zero_mod, Nat.zero_div]
  refine ⟨y, by rwa [h.top_eq] at hy,
    direct_push_effect h hstep (fun i hi => hk i (direct_push_keep i hi)) hYframe
      (hk 35 (by decide)) (hk 9 (by decide)) (hOrders.1 ▸ hParent) (hOrders.2 ▸ hChild) hm⟩

private theorem direct_terms_dispatch {W L mask dst pending : ℕ} {layout : DirectEntryTraversalLayout}
    {row : Fin 6 → ℕ} {tail : List (Fin 6 → ℕ)} {selected : Bool} {jobs emitted x}
    (hv : layout.Valid W L)
    (h : DirectTraversalState W layout (EntryGeneratorJob.terms row tail mask dst pending selected :: jobs) emitted x)
    (hF : directFrameRegisterWords x = directFrameWords W
      (directJobFrame layout (EntryGeneratorJob.terms row tail mask dst pending selected)))
    (hL : directLevelRegisterWords x = directWideEntryLevelWords W row)
    (hNext : directNextLevel x = layout.cursor tail.length) :
    ∃ y, ExecBounded W L directGenerateLowerCode x y (8 * (layout.top + 1) + 90) ∧
      DirectTraversalEffect W layout (EntryGeneratorJob.terms row tail mask dst pending selected) jobs x y := by
  have hphase : x.regs 15 = 2 := congrFun hF 3
  have hP0 : ¬ (Cond.eq (15 : Fin 64) 28).Holds x := by
    change ¬ x.regs 15 = x.regs 28
    simp only [hphase, h.constants.zero, Nat.reduceEqDiff, not_false_eq_true]
  have hP1 : ¬ (Cond.eq (15 : Fin 64) 27).Holds x := by
    change ¬ x.regs 15 = x.regs 27
    simp only [hphase, h.constants.one, Nat.reduceEqDiff, not_false_eq_true]
  have hP2 : (Cond.eq (15 : Fin 64) 29).Holds x := by
    change x.regs 15 = x.regs 29
    rw [hphase, h.constants.two]
  have hLo : x.regs 16 = pending % 2 ^ W := congrFun hF 4
  have hHi : x.regs 51 = pending / 2 ^ W := congrFun hF 7
  by_cases hp : pending = 0
  · subst pending
    have hLoN : ¬ (Cond.lt (28 : Fin 64) 16).Holds x := by
      simp only [Cond.holds_lt, h.constants.zero, hLo, Nat.zero_mod, Nat.lt_irrefl, not_false_eq_true]
    have hHiN : ¬ (Cond.lt (28 : Fin 64) 51).Holds x := by
      simp only [Cond.holds_lt, h.constants.zero, hHi, Nat.zero_div, Nat.lt_irrefl, not_false_eq_true]
    obtain ⟨y, hy, he⟩ := direct_done_terms_effect hv h
    have hr : ExecBounded W L directGenerateLowerCode x y 12 :=
      ExecBounded.branch_neg hP0 (ExecBounded.branch_neg hP1 (ExecBounded.branch_pos hP2
        (ExecBounded.branch_neg hHiN (ExecBounded.branch_neg hLoN hy))))
    exact ⟨y, hr.mono (by omega), he⟩
  · by_cases hHiP : 0 < pending / 2 ^ W
    · have hc : (Cond.lt (28 : Fin 64) 51).Holds x := by
        simpa only [Cond.holds_lt, h.constants.zero, hHi] using hHiP
      obtain ⟨y, hy, he⟩ := direct_enter_term_effect hv h hF hL hNext hp true hHiP
      have hr : ExecBounded W L directGenerateLowerCode x y (8 * (layout.top + 1) + 80 + 6) :=
        ExecBounded.branch_neg hP0 (ExecBounded.branch_neg hP1 (ExecBounded.branch_pos hP2
          (ExecBounded.branch_pos hc hy)))
      exact ⟨y, hr.mono (by omega), he⟩
    · have hHz : pending / 2 ^ W = 0 := Nat.eq_zero_of_not_pos hHiP
      have hc : ¬ (Cond.lt (28 : Fin 64) 51).Holds x := by
        simpa only [Cond.holds_lt, h.constants.zero, hHi] using hHiP
      have hLowN : pending % 2 ^ W = pending := by
        simpa only [hHz, mul_zero, Nat.add_zero] using Nat.mod_add_div pending (2 ^ W)
      have hl : (Cond.lt (28 : Fin 64) 16).Holds x := by
        simpa only [Cond.holds_lt, h.constants.zero, hLo, hLowN] using Nat.zero_lt_of_ne_zero hp
      obtain ⟨y, hy, he⟩ := direct_enter_term_effect hv h hF hL hNext hp false hHz
      have hr : ExecBounded W L directGenerateLowerCode x y (8 * (layout.top + 1) + 80 + 8) :=
        ExecBounded.branch_neg hP0 (ExecBounded.branch_neg hP1 (ExecBounded.branch_pos hP2
          (ExecBounded.branch_neg hc (ExecBounded.branch_pos hl hy))))
      exact ⟨y, hr.mono (by omega), he⟩

private theorem direct_tagged_effect {W L : ℕ} {layout : DirectEntryTraversalLayout} {job jobs emitted x}
    {row : Fin 6 → ℕ} {tail : List (Fin 6 → ℕ)}
    (hv : layout.Valid W L) (h : DirectTraversalState W layout (job :: jobs) emitted x)
    (hlevels : EntryGeneratorJob.levels job = row :: tail)
    (hF : directFrameRegisterWords x = directFrameWords W (directJobFrame layout job))
    (hL : directLevelRegisterWords x = directWideEntryLevelWords W row)
    (hNext : directNextLevel x = layout.cursor tail.length) :
    ∃ y, ExecBounded W L directTaggedCode x y (17 * lagrangeWidth layout.top + 8 * (layout.top + 1) + 120) ∧
      DirectTraversalEffect W layout job jobs x y := by
  have hTag : x.regs 18 = row 0 := congrFun hL 0
  have hT0 : (Cond.eq (18 : Fin 64) 28).Holds x ↔ row 0 = 0 := by
    change x.regs 18 = x.regs 28 ↔ _
    rw [hTag, h.constants.zero]
  have hT1 : (Cond.eq (18 : Fin 64) 27).Holds x ↔ row 0 = 1 := by
    change x.regs 18 = x.regs 27 ↔ _
    rw [hTag, h.constants.one]
  have hPhase : x.regs 15 = (EntryGeneratorJob.frameAt 0 job).phase := congrFun hF 3
  have hp0 : (Cond.eq (15 : Fin 64) 28).Holds x ↔ (EntryGeneratorJob.frameAt 0 job).phase = 0 := by
    change x.regs 15 = x.regs 28 ↔ _
    rw [hPhase, h.constants.zero]
  have hp1 : (Cond.eq (15 : Fin 64) 27).Holds x ↔ (EntryGeneratorJob.frameAt 0 job).phase = 1 := by
    change x.regs 15 = x.regs 27 ↔ _
    rw [hPhase, h.constants.one]
  have hp2 : (Cond.eq (15 : Fin 64) 29).Holds x ↔ (EntryGeneratorJob.frameAt 0 job).phase = 2 := by
    change x.regs 15 = x.regs 29 ↔ _
    rw [hPhase, h.constants.two]
  have htag := h.tags job List.mem_cons_self
  unfold directTaggedCode
  cases job with
  | descend levels mask dst =>
    change levels = row :: tail at hlevels
    subst levels
    by_cases h0 : row 0 = 0
    · obtain ⟨y, hy, e⟩ := direct_skip_effect hv h hF hNext h0
      exact ⟨y, (ExecBounded.branch_pos (hT0.mpr h0) hy).mono (by omega), e⟩
    · by_cases h1 : row 0 = 1
      · obtain ⟨y, hy, e⟩ := direct_enter_child_effect hv h hF hL hNext h1
        exact ⟨y, (ExecBounded.branch_neg (fun p => h0 (hT0.mp p)) (ExecBounded.branch_pos (hT1.mpr h1)
          (ExecBounded.branch_pos (hp0.mpr rfl) hy))).mono (by omega), e⟩
      · obtain ⟨y, hy, e⟩ := direct_enter_lower_effect hv h hF hL hNext h0 h1
        exact ⟨y, (ExecBounded.branch_neg (fun p => h0 (hT0.mp p)) (ExecBounded.branch_neg (fun p => h1 (hT1.mp p))
          (ExecBounded.branch_pos (hp0.mpr rfl) hy))).mono (by omega), e⟩
  | finishChild r t mask dst =>
    change r :: t = row :: tail at hlevels
    injection hlevels with hr ht
    subst r; subst t
    have h1 : row 0 = 1 := htag
    have h0 : row 0 ≠ 0 := by rw [h1]; decide
    obtain ⟨y, hy, e⟩ := direct_finish_child_effect hv h hF hL
    exact ⟨y, (ExecBounded.branch_neg (fun p => h0 (hT0.mp p)) (ExecBounded.branch_pos (hT1.mpr h1)
      (ExecBounded.branch_neg (fun p => Nat.one_ne_zero (hp0.mp p)) hy))).mono (by omega), e⟩
  | finishBase r t mask dst =>
    change r :: t = row :: tail at hlevels
    injection hlevels with hr ht
    subst r; subst t
    obtain ⟨h0, h1⟩ := htag
    obtain ⟨y, hy, e⟩ := direct_finish_base_effect hv h hF
    exact ⟨y, (ExecBounded.branch_neg (fun p => h0 (hT0.mp p)) (ExecBounded.branch_neg (fun p => h1 (hT1.mp p))
      (ExecBounded.branch_neg (fun p => Nat.one_ne_zero (hp0.mp p))
        (ExecBounded.branch_pos (hp1.mpr rfl) hy)))).mono (by omega), e⟩
  | terms r t mask dst pending selected =>
    change r :: t = row :: tail at hlevels
    injection hlevels with hr ht
    subst r; subst t
    obtain ⟨h0, h1⟩ := htag
    obtain ⟨y, hy, e⟩ := direct_terms_dispatch hv h hF hL hNext
    exact ⟨y, (ExecBounded.branch_neg (fun p => h0 (hT0.mp p))
      (ExecBounded.branch_neg (fun p => h1 (hT1.mp p)) hy)).mono (by omega), e⟩
  | finishTerm r t mask dst pending selected =>
    change r :: t = row :: tail at hlevels
    injection hlevels with hr ht
    subst r; subst t
    obtain ⟨h0, h1⟩ := htag
    obtain ⟨y, hy, e⟩ := direct_finish_term_effect hv h hF hL
    exact ⟨y, (ExecBounded.branch_neg (fun p => h0 (hT0.mp p)) (ExecBounded.branch_neg (fun p => h1 (hT1.mp p))
      (ExecBounded.branch_neg (fun p => (by decide : 3 ≠ 0) (hp0.mp p))
        (ExecBounded.branch_neg (fun p => (by decide : 3 ≠ 1) (hp1.mp p))
          (ExecBounded.branch_neg (fun p => (by decide : 3 ≠ 2) (hp2.mp p)) hy))))).mono (by omega), e⟩

private theorem direct_entry_traversal_step {W L : ℕ} {layout : DirectEntryTraversalLayout}
    (hv : layout.Valid W L) (job : EntryGeneratorJob) (jobs : List EntryGeneratorJob)
    (emitted : List (Fin 8 → ℕ)) (x : Data 64) (h : DirectTraversalState W layout (job :: jobs) emitted x) :
    ∃ y, ExecBounded W L directEntryTraversalStepCode x y (directEntryWideStepTime layout.top) ∧
      DirectTraversalState W layout ((EntryGeneratorJob.step job).2 ++ jobs) (emitted ++ (EntryGeneratorJob.step job).1) y ∧
      EntryFrame layout.frameBase layout.frameWords layout.streamBase layout.streamSpace x y := by
  obtain ⟨a, ha, haI, haM, haF⟩ := direct_traversal_read_frame hv h
  cases he : EntryGeneratorJob.levels job with
  | nil =>
    have hj : ∃ mask dst, job = EntryGeneratorJob.descend [] mask dst := by
      cases job with
      | descend levels mask dst =>
        change levels = [] at he
        exact ⟨mask, dst, by rw [he]⟩
      | finishChild | finishBase | terms | finishTerm => contradiction
    obtain ⟨mask, dst, rfl⟩ := hj
    obtain ⟨y, hy, e⟩ := direct_query_effect hv haI haF
    obtain ⟨hyI, hyM⟩ := direct_effect_state hv haI e
    exact ⟨y, (ha.seq hy).mono (by unfold directEntryWideStepTime; omega), hyI,
      fun addr hf hs => (hyM addr hf hs).trans (congrFun haM addr)⟩
  | cons row tail =>
    obtain ⟨hcond, b, hb, hbI, hbM, hbF, hbL, hNext⟩ := direct_traversal_read_level hv haI he haF
    obtain ⟨y, hy, e⟩ := direct_tagged_effect hv hbI he hbF hbL hNext
    obtain ⟨hyI, hyM⟩ := direct_effect_state hv hbI e
    have hExec : ExecBounded W L directEntryTraversalStepCode x y
        (18 + (20 + (17 * lagrangeWidth layout.top + 8 * (layout.top + 1) + 120) + 1)) :=
      ha.seq (ExecBounded.branch_pos hcond (hb.seq hy))
    exact ⟨y, hExec.mono (by unfold directEntryWideStepTime; omega), hyI,
      fun addr hf hs => (hyM addr hf hs).trans ((congrFun hbM addr).trans (congrFun haM addr))⟩

private theorem direct_stream_of_records {W top base : ℕ} {x : Data 64} {stream : List (EntryInstruction top)}
    (h : directRecordsAt x base ((stream.map EntryInstruction.words).map (directEncodedWords W))) :
    DirectEntryStreamAt W x base stream := by
  have he : directEncodedWords W ∘ EntryInstruction.words = @directEntryInstructionWords top W :=
    funext (direct_encoded_instruction W)
  rw [List.map_map, he] at h
  intro i k
  have hi : i.val < (stream.map (directEntryInstructionWords W)).length := by rw [List.length_map]; exact i.isLt
  have hh := h ⟨i.val, hi⟩ k
  change x.mem (base + 8 * i.val + k.val) = (stream.map (directEntryInstructionWords W))[i.val] k at hh
  rw [List.getElem_map] at hh
  exact hh

/-- From the staged descriptor block, generate the exact direct instruction encoding
within the frame and stream areas. The cursor in register 9 is the first unused word. -/
theorem direct_entry_traversal_execBounded {W L top : ℕ} {layout : DirectEntryTraversalLayout} {x : Data 64}
    {stream : List (EntryInstruction top)}
    (hv : layout.Valid W L) (hTop : x.regs 1 = layout.top) (hLevel : x.regs 6 = layout.descriptorBase)
    (hEnd : x.regs 10 = layout.descriptorEnd) (hChild : x.regs 55 = layout.childEnd)
    (hFrame : x.regs 7 = layout.frameBase) (hStream : x.regs 8 = layout.streamBase)
    (hc : DirectEntryConstants x) (hMaskFit : Fits W (x.regs 3)) (hStaged : layout.Staged W x.mem)
    (hReady : directEntryReady W layout.top layout.rows (x.regs 3))
    (hWords : entryWordsFromLevels layout.rows (x.regs 3) 0 = stream.map EntryInstruction.words)
    (hSpace : 8 * stream.length ≤ layout.streamSpace) :
    ∃ y, ExecBounded W L directEntryTraversalCode x y
        (32 + entryLevelIterations layout.rows * (directEntryWideStepTime layout.top + 2) + 2) ∧
      y.regs 9 = layout.streamBase + 8 * stream.length ∧ DirectEntryStreamAt W y layout.streamBase stream ∧
      EntryFrame layout.frameBase layout.frameWords layout.streamBase layout.streamSpace x y := by
  let job := EntryGeneratorJob.descend layout.rows (x.regs 3) 0
  have hf : x.regs 7 + 8 ≤ layout.frameBase + layout.frameWords := by
    rw [hFrame, DirectEntryTraversalLayout.frameWords]
    omega
  obtain ⟨a, ha, haS, haF, haR, haFields, haMem, haKeep⟩ := direct_entry_init_exec hc
    (hv.frameFit.of_le hf) (hf.trans hv.frameBelow)
  have haFrame (p : ℕ) (hp : OutsideWords layout.frameBase layout.frameWords p) : a.mem p = x.mem p := by
    apply haMem
    unfold OutsideWords at hp ⊢
    omega
  have haStaged : layout.Staged W a.mem := by
    apply direct_staged_congr hStaged
    intro p hlo hhi
    have he : p = layout.descriptorBase + (p - layout.descriptorBase) := by omega
    have hlt : p - layout.descriptorBase < layout.descriptorEnd - layout.descriptorBase := by omega
    exact haFrame p (he.symm ▸ outside_words_of_disjoint hv.descriptorFrame.symm hlt)
  have haFrameData : directFrameWords W (directJobFrame layout job) =
      ![x.regs 6, x.regs 3, 0, 0, 0, 0, 0, 0] := by
    simp only [job, directJobFrame, EntryGeneratorJob.frameAt, EntryGeneratorJob.levels,
      layout.cursor_full, directFrameWords, hLevel, Nat.mod_eq_of_lt hMaskFit,
      Nat.div_eq_of_lt hMaskFit, Nat.zero_mod, Nat.zero_div]
  have haI : DirectTraversalState W layout [job] [] a := by
    refine ⟨(haKeep 1 (by decide)).trans hTop, (haKeep 7 (by decide)).trans hFrame,
      (haKeep 8 (by decide)).trans hStream, (haKeep 6 (by decide)).trans hLevel,
      (haKeep 10 (by decide)).trans hEnd, (haKeep 55 (by decide)).trans hChild,
      haR, by simpa only [List.length_singleton, Nat.sub_self, Nat.mul_zero, Nat.add_zero] using haF.trans hFrame,
      by simpa only [List.length_nil, Nat.mul_zero, Nat.add_zero] using haS.trans hStream,
      ?_, haStaged, ?_, entry_records_at_nil _ _, ?_, by simp, ?_, ?_, ?_, ?_⟩
    · exact ⟨(haKeep 27 (by decide)).trans hc.one, (haKeep 28 (by decide)).trans hc.zero,
        (haKeep 29 (by decide)).trans hc.two, (haKeep 30 (by decide)).trans hc.four,
        (haKeep 32 (by decide)).trans hc.six, (haKeep 34 (by decide)).trans hc.eight⟩
    · apply entry_records_at_singleton
      intro k
      change a.mem (layout.frameBase + k.val) = directFrameWords W (directJobFrame layout job) k
      rw [haFrameData, ← hFrame]
      exact haFields k
    · simpa only [List.length_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.zero_add,
        job, EntryGeneratorJob.words, hWords, List.length_map] using hSpace
    · intro j hj
      rcases List.mem_singleton.mp hj with rfl
      exact ⟨[], rfl⟩
    · intro j hj
      rcases List.mem_singleton.mp hj with rfl
      exact hReady
    · intro j hj
      rcases List.mem_singleton.mp hj with rfl
      trivial
    · intro j hj
      rcases List.mem_singleton.mp hj with rfl
      exact Nat.zero_le _
  obtain ⟨y, hy, hyI, hyMem⟩ := direct_entry_loop_of_step (direct_entry_traversal_step hv) haI
  have hVal : [] ++ [job].flatMap EntryGeneratorJob.words = stream.map EntryInstruction.words := by
    simpa only [job, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      EntryGeneratorJob.words] using hWords
  refine ⟨y, (ha.seq hy).mono ?_, ?_, direct_stream_of_records ?_,
    fun p hp hs => (hyMem p hp hs).trans (haFrame p hp)⟩
  · change 32 + (entryLevelIterations layout.rows * (directEntryWideStepTime layout.top + 2) + 2) ≤ _
    omega
  · rw [hyI.stream_eq, hVal, List.length_map]
  · have hAt := hyI.emitted_at
    rwa [hVal] at hAt

end DesignPIR.Lib.RTwoTime
