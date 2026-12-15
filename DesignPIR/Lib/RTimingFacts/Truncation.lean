import DesignPIR.Defs.TimingLayouts
import DesignPIR.Lib.TreeBuild.Configuration
import DesignPIR.Lib.Legacy.Proofs.prop_truncation

namespace DesignPIR.Lib.RTimingFacts

theorem timingRecord_eq_bitsOfWord (w index : ℕ) :
    timingRecord w index = RamKit.bitsOfWord w index := by
  funext p
  simp only [timingRecord, RamKit.bitsOfWord, RamKit.test_bit_eq_decide_word_bit,
    decide_eq_true_eq]
  have hp := RamKit.word_bit_lt index p
  interval_cases RamKit.wordBit index p <;> simp_all

theorem timingInitialNodes_eq (j count : ℕ) :
    timingInitialNodes j count = Summaries.initialNodes j count := by
  classical
  unfold timingInitialNodes Summaries.initialNodes
  congr 1
  funext index
  unfold Summaries.nodeOfIndex RamKit.stageElement
  congr 1
  exact timingRecord_eq_bitsOfWord _ _

theorem timingNodeChoice_eq : timingNodeChoice = Summaries.canonicalNodeChoice := by
  unfold timingNodeChoice Summaries.canonicalNodeChoice
  congr 1
  · funext j ℓ
    exact timingInitialNodes_eq _ _
  · funext j
    exact timingInitialNodes_eq _ _

theorem timingNodeChoice_valid : timingNodeChoice.Valid :=
  timingNodeChoice_eq ▸ Summaries.canonicalNodeChoice_valid

/-- The timing trace is the very same trace used by the ordered legacy routines. -/
noncomputable def timingTruncation {j jStar : ℕ} (hStar : 1 ≤ jStar) (hj : jStar < j) :
    TimingTruncation j jStar :=
  let stage := TreeBuild.certifiedStage Legacy.prop_truncation hStar hj
  ⟨stage.truncation, stage.trace, stage.trace_valid, timingNodeChoice_eq ▸ stage.trace_nodes,
    stage.trace_matches⟩

/-- The canonical schedule is defined at all stages above the cutoff. -/
noncomputable def timingStages {jStar : ℕ} (hStar : 1 ≤ jStar) (j : ℕ) :
    Option (TimingTruncation j jStar) :=
  if hj : jStar < j then some (timingTruncation hStar hj) else none

@[simp] theorem timingStages_of_lt {j jStar : ℕ} (hStar : 1 ≤ jStar) (hj : jStar < j) :
    timingStages hStar j = some (timingTruncation hStar hj) := by
  simp [timingStages, hj]

end DesignPIR.Lib.RTimingFacts
