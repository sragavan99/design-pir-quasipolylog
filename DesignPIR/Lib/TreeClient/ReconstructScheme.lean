import DesignPIR.Lib.TreeClient.ReconstructBounds
import DesignPIR.Lib.TreeClient.QueryScheme

namespace DesignPIR.Lib.TreeClient

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeBuild TreeServers Filter

/-- The uniform reconstruction code, sharing the query's root and dimension setup. -/
def treeReconstructCode (t jStar : ℕ) : Code Basis.standard 36 :=
  .seq (clientInitCode (tree t) jStar (descriptorCount (tree t)))
    (reconstructInitializedCode (tree t))

def treeReconstructTime (n t jStar : ℕ) : ℕ :=
  clientInitTime n (tree t) jStar + reconstructInitializedTime (firstTreeStage n) jStar (tree t)

/-- List the packed answers in the leaf order of the canonical tree. -/
theorem packedAnswerLists_eq_scheme {W t : ℕ} {len : Fin (t + 1) → ℕ}
    (answers : (b : Fin (t + 1)) → Bits (len b)) :
    packedAnswerLists W (fun b => List.ofFn (answers ((leaves t).symm b))) = packAll W answers := by
  unfold packedAnswerLists packAll
  rw [flatMap_finRange_eq_flatten_ofFn]
  congr 1
  simp only [packBitList_ofFn]
  exact ofFn_finCongr (tree_numLeaves t) (fun b => pack W (answers b))

theorem answerListsSized_scheme {n t jStar : ℕ} (cfg : Configuration jStar)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (answers : (b : Fin (t + 1)) → Bits ((scheme cfg n t hn ht hJ).alen b)) :
    AnswerListsSized (firstTreeStage n) jStar (tree t) 0
      (fun b => List.ofFn (answers ((leaves t).symm b))) := by
  intro b
  have h := scheme_answerLength cfg hn ht hJ ((leaves t).symm b)
  simpa only [List.length_ofFn, Nat.zero_add, Equiv.apply_symm_apply] using h

/-- Taking the unique root coordinate agrees with the frozen reconstruction for all answers. -/
theorem subtreeAnswer_eq_scheme {n t jStar : ℕ} (cfg : Configuration jStar)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (i : Fin n) (ω : Bits (scheme cfg n t hn ht hJ).slen)
    (answers : (b : Fin (t + 1)) → Bits ((scheme cfg n t hn ht hJ).alen b)) :
    let hLen := scheme_seedLength cfg hn ht hJ
    subtreeAnswer (firstTreeStage n) jStar (tree t) 0 (record n i)
      (fun b => ω (Fin.cast hLen.symm b)) (fun b => List.ofFn (answers ((leaves t).symm b))) (0 : Fin 1) =
      (scheme cfg n t hn ht hJ).reconstruct i ω answers := by
  let J := firstTreeStage n
  let T := tree t
  let hLen := scheme_seedLength cfg hn ht hJ
  let seed : Bits (seedLength J jStar T 0) := fun b => ω (Fin.cast hLen.symm b)
  let target : Bits (targetLength J jStar 0) := record n i
  let a : Fin T.numLeaves → List F2 := fun b => List.ofFn (answers ((leaves t).symm b))
  have hSeed : List.ofFn seed = List.ofFn ω := ofFn_cast_bits hLen ω
  have hList := subtreeAnswer_eq_encoded J jStar T 0 target seed a (answerListsSized_scheme cfg hn ht hJ answers)
  rw [hSeed] at hList
  have hReconstruct := scheme_reconstruct cfg hn ht hJ i ω answers
  have hBit := congrArg (fun l : List F2 => l[0]?.getD 0) hList
  change subtreeAnswer J jStar T 0 target seed a (0 : Fin 1) = _
  rw [hReconstruct]
  simp only [List.getElem?_ofFn, show 0 < outputCount J jStar 0 from Nat.one_pos,
    dite_true, Option.getD_some] at hBit
  exact hBit

private theorem packed_scheme_answers_length_le {W n t jStar : ℕ} (cfg : Configuration jStar)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (answers : (b : Fin (t + 1)) → Bits ((scheme cfg n t hn ht hJ).alen b)) (hW : 0 < W) :
    (packAll W answers).length ≤ (scheme cfg n t hn ht hJ).toPIRScheme.comm * (t + 1) := by
  have hBound := packedAnswerLists_length_le (W := W) (tree t) 0 _ hW
    (answerListsSized_scheme cfg hn ht hJ answers)
    (fun d _ hd => (level_lengths_le_comm cfg hn ht hJ (by simpa only [Nat.zero_add] using hd)).2)
  simpa only [packedAnswerLists_eq_scheme, tree_numLeaves] using hBound

set_option maxHeartbeats 1500000 in
/-- Execute the reconstruction against every word size, seed and answer array in the party API. -/
theorem treeReconstructCode_execWithin {W n t jStar : ℕ} (cfg : Configuration jStar)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hC : (scheme cfg n t hn ht hJ).toPIRScheme.comm ≤ n) (hCut : 2 ^ jStar + 2 ≤ n)
    (hLinear : 40 * (t + 1) ≤ n) (hW : logWidth clientWidth n ≤ W) (i : Fin n)
    (ω : Bits (scheme cfg n t hn ht hJ).slen)
    (answers : (b : Fin (t + 1)) → Bits ((scheme cfg n t hn ht hJ).alen b)) :
    let P := scheme cfg n t hn ht hJ
    ∃ y, ExecWithin W (treeReconstructCode t jStar) (Data.init (reconstructInput P W (i, ω, answers))) y
      (treeReconstructTime n t jStar) ∧ y.mem (y.regs 29) = 1 ∧
      Block.HoldsList (y.regs 29 + 1) [(P.reconstruct i ω answers).val] y.mem ∧ Fits W (y.regs 29 + 1) := by
  let P := scheme cfg n t hn ht hJ
  let C := P.toPIRScheme.comm
  let J := firstTreeStage n
  let T := tree t
  let hLen := scheme_seedLength cfg hn ht hJ
  let seed : Bits (seedLength J jStar T 0) := fun b => ω (Fin.cast hLen.symm b)
  let target : Bits (targetLength J jStar 0) := record n i
  let a : Fin T.numLeaves → List F2 := fun b => List.ofFn (answers ((leaves t).symm b))
  let suffix := packedAnswerLists W a
  let input := [n, i.val] ++ (pack W seed ++ suffix)
  let S := seedLength J jStar T 0
  let ST := traverseTargetsSpace J jStar T 0
  let SA := traverseAnswersSpace J jStar T 0
  let D := descriptorCount T
  let frontier := input.length + 1 + 7 * T.height + D + D + S + lagrangeWidth J
  have hW₀ : 0 < W := by unfold clientWidth logWidth at hW; omega
  have h1J : 1 ≤ J := by omega
  have h1C : 1 ≤ C := (output_count_pos J jStar 0).trans
    (level_lengths_le_comm cfg hn ht hJ (level := 0) (Nat.zero_le _)).2
  have htn : t ≤ n := by omega
  have hN : lagrangeWidth J ≤ C :=
    (level_lengths_le_comm cfg hn ht hJ (level := 0) (Nat.zero_le _)).1
  have hS : S ≤ t * C := by
    change seedLength (firstTreeStage n) jStar (tree t) 0 ≤ t * C
    rw [← hLen]
    exact scheme_seedLength_le_mul_comm cfg hn ht hJ
  have hPackSeed : (pack W seed).length ≤ t * C := (length_pack_le hW₀ _).trans hS
  have hSuffix : suffix = packAll W answers := packedAnswerLists_eq_scheme answers
  have hSuffixLen : suffix.length ≤ C * (t + 1) := by
    rw [hSuffix]
    exact packed_scheme_answers_length_le cfg hn ht hJ answers hW₀
  have hLevels : ∀ d, 0 ≤ d → d ≤ 0 + T.height →
      targetLength J jStar d ≤ C ∧ outputCount J jStar d ≤ C :=
    fun d _ hd => level_lengths_le_comm cfg hn ht hJ (by simpa only [Nat.zero_add] using hd)
  have hST := (traverseTargets_bounds (jStar := jStar) T 0 h1J h1C (fun d ha hb => (hLevels d ha hb).1)).1
  have hSA := (traverseAnswers_bounds (jStar := jStar) T 0 h1J h1C (fun d ha hb => (hLevels d ha hb).2)).1
  change ST ≤ 5 * C * (tree t).numNodes at hST
  change SA ≤ 5 * C * D at hSA
  rw [tree_numNodes] at hST
  have hHeight : T.height ≤ t := tree_height_le_numNodes t
  have hD : D = 2 * t + 1 := by simp only [D, T, descriptorCount_eq, tree_numNodes]
  rw [hD] at hSA
  have hAddr : frontier + ST + SA + 1 ≤ 40 * (t + 1) * (C + 1) := by
    have ha : frontier ≤ 3 + t * C + C * (t + 1) + 7 * t + (2 * t + 1) +
        (2 * t + 1) + t * C + C := by
      unfold frontier input
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    refine (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add ha hST) hSA) 1).trans ?_
    ring_nf
    omega
  have hFits := linear_address_fits hW hLinear hC hAddr
  have h2n : Fits W (2 * n) := linear_address_fits hW (show 2 ≤ n from hn) (le_refl n)
    (show 2 * n ≤ 2 * (n + 1) by omega)
  obtain ⟨hDim, hCounts, _⟩ := clientSetupFits_of_comm_le cfg hn ht hJ hC htn hCut hW
  have hTStage : T.height * jStar ≤ J := (Nat.mul_le_mul_right _ (tree_height_le t)).trans hJ.le
  obtain ⟨x, hx, hx26, hx27, hx28, hx29, hx30, hx31, _, hxPtr, hxSeed, hxTarget, hxDims, hxMem⟩ :=
    clientInitCode_execWithin (descriptorCount := D) T i seed suffix hW₀ hn (descriptorCount_pos T)
      hTStage h2n hDim hCounts (show Fits W frontier from hFits.of_le (by omega))
  have hx29' : x.regs 29 = frontier := hx29
  have hTable : x.regs 26 + 7 * T.height ≤ x.regs 27 := by omega
  have hDescT : x.regs 27 + D ≤ x.regs 31 := by omega
  have hDescA : x.regs 31 + D ≤ x.regs 28 := by omega
  have hDims : ClientLevelsAt J jStar 0 T.height (x.regs 26) x.mem := by
    intro d _ hd tag
    rw [hx26]
    exact hxDims d hd tag
  have hTarget : TargetAt (x.regs 27) (x.regs 28) (x.regs 29) x.mem target := by
    refine ⟨x.regs 28 + S, ?_, by omega, ?_, ?_⟩
    · rw [hx27, hx28]
      exact hxPtr
    · rw [hx29, hx28]
      exact Nat.le_refl _
    · rw [hx28]
      exact hxTarget
  have hSized := answerListsSized_scheme cfg hn ht hJ answers
  have hInputEnd : x.regs 30 + suffix.length ≤ x.regs 26 := by
    rw [hx30, hx26]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hAllInput : Block.HoldsList 1 input (Data.init input : Data 36).mem :=
    (outputList_eq_iff.mp (outputList_init input)).2
  have hInitSuffix : Block.HoldsList (x.regs 30) suffix (Data.init input : Data 36).mem := by
    have hSplit : input = ([n, i.val] ++ pack W seed) ++ suffix := by simp only [input, List.append_assoc]
    rw [hSplit, Block.holdsList_append_iff] at hAllInput
    have hBase : x.regs 30 = 1 + ([n, i.val] ++ pack W seed).length := by
      rw [hx30]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    rw [hBase, hSplit]
    exact hAllInput.2
  have hAnswerInput : Block.HoldsList (x.regs 30) suffix x.mem :=
    hInitSuffix.frame (fun addr _ ha => hxMem addr (by omega))
  have hSeedEnd : x.regs 28 + S ≤ x.regs 29 := by
    rw [hx28, hx29]
    exact Nat.le_add_right _ _
  obtain ⟨y, hy, hyHead, hyWords, hyFit⟩ := reconstructInitializedCode_execWithin target seed a x hW₀
    (TreeBuild.tree_ne_nil (by omega)) hDescT hDescA hTable hDims hTarget le_rfl hSeedEnd
    (by rw [hx28]; exact hxSeed) hSized hInputEnd hAnswerInput
    (by change Fits W (x.regs 29 + ST + SA + 1); rwa [hx29'])
  have hBit := subtreeAnswer_eq_scheme cfg hn ht hJ i ω answers
  change subtreeAnswer J jStar T 0 target seed a (0 : Fin 1) = P.reconstruct i ω answers at hBit
  change Block.HoldsList (y.regs 29 + 1) [(subtreeAnswer J jStar T 0 target seed a (0 : Fin 1)).val] y.mem at hyWords
  rw [hBit] at hyWords
  have hPack : pack W seed = pack W ω := pack_cast_bits W hLen ω
  have hInput : input = reconstructInput P W (i, ω, answers) := by
    simp only [input, reconstructInput, hPack, hSuffix, List.append_assoc]
  change ExecWithin W (clientInitCode T jStar D) (Data.init input) x (clientInitTime n T jStar) at hx
  rw [hInput] at hx
  exact ⟨y, hx.seq hy, hyHead, hyWords, hyFit⟩

/-- The compiled TREE reconstruction runs within an absolute communication-time allowance. -/
theorem reconstruct_for (htree : Legacy.Statements.lem_depir_tree) (hcounts : Statements.lem_depir_counts)
    {t jStar : ℕ} (cfg : Configuration jStar) (ht : 2 ≤ t) : ReconstructFor 800 cfg ht := by
  obtain ⟨nC, hComm⟩ := eventually_atTop.1 (eventually_comm_le_database htree hcounts cfg ht)
  let n₀ := max nC (max (2 ^ jStar + 2) (40 * (t + 1)))
  refine ⟨36, (treeReconstructCode t jStar).program 29, n₀, fun n hn hn₂ hJ => ?_⟩
  let P := scheme cfg n t hn₂ ht hJ
  let C := P.toPIRScheme.comm
  have hC : C ≤ n := hComm n ((le_max_left ..).trans hn) hn₂ hJ
  have hCut : 2 ^ jStar + 2 ≤ n := by dsimp only [n₀] at hn; omega
  have hLinear : 40 * (t + 1) ≤ n := by dsimp only [n₀] at hn; omega
  have hRuntime : ClientReconstructWithin ((treeReconstructCode t jStar).program 29)
      clientWidth P (treeReconstructTime n t jStar + 1) := by
    apply runs_within_of_exec
    · intro W hW a
      obtain ⟨i, ω, answers⟩ := a
      have hW₀ : 0 < W := by unfold clientWidth logWidth at hW; omega
      have hS := (length_pack_le hW₀ ω).trans (scheme_seedLength_le_mul_comm cfg hn₂ ht hJ)
      have hA := packed_scheme_answers_length_le cfg hn₂ ht hJ answers hW₀
      refine ⟨linear_address_fits hW hLinear hC ?_, ?_⟩
      · unfold reconstructInput
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
        have hLen : 2 + t * C + C * (t + 1) ≤ 40 * (t + 1) * (C + 1) := by ring_nf; omega
        exact (Nat.add_le_add (Nat.add_le_add_left hS 2) hA).trans hLen
      · intro v hv
        simp only [reconstructInput, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with ((rfl | rfl) | hv) | hv
        · exact fits_of_le_of_log_width (by decide : 1 ≤ 3) hW le_rfl
        · exact fits_of_le_of_log_width (by decide : 1 ≤ 3) hW i.isLt.le
        · exact pack_fits _ hv
        · exact pack_all_fits _ hv
    · intro W hW a
      exact treeReconstructCode_execWithin cfg hn₂ ht hJ hC hCut hLinear hW a.1 a.2.1 a.2.2
  dsimp only
  intro W hW
  obtain ⟨hfit, hprog⟩ := hRuntime W hW
  exact ⟨hfit, hprog.mono (fun _ _ => reconstruct_time_le cfg hn₂ ht hJ) (fun _ _ hw => hw)⟩

end DesignPIR.Lib.TreeClient
