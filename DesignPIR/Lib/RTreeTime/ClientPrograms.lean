import DesignPIR.Lib.RTreeTime.ClientExecution
import DesignPIR.Lib.RTreeTime.ClientInit
import DesignPIR.Lib.RTreeTime.ClientBounds
import DesignPIR.Lib.RTreeTime.Contracts
import DesignPIR.Lib.TreeClient.ReconstructScheme

/-! The canonical timed tree's fixed query and reconstruction programs. -/

open private packed_scheme_answers_length_le from DesignPIR.Lib.TreeClient.ReconstructScheme

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeBuild TreeClient TreeServers RTimingFacts

private theorem client_workspace_slack {n t jStar : ℕ} (cfg : Configuration jStar)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) :
    let C := (scheme cfg n t hn ht hJ).toPIRScheme.comm
    2 * (40 * (t + 1) * (C + 1)) ≤ clientAddressBound C 100 3 := by
  let C := (scheme cfg n t hn ht hJ).toPIRScheme.comm
  change 2 * (40 * (t + 1) * (C + 1)) ≤ clientAddressBound C 100 3
  rw [client_address_bound_eq]
  have hC : t + 1 ≤ C := tree_leaves_le_comm cfg hn ht hJ
  have hpow : (C + 1) ^ 2 ≤ (C + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hle : 40 * (t + 1) * (C + 1) ≤ 40 * (C + 1) ^ 2 := by
    calc
      _ ≤ 40 * (C + 1) * (C + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hC.trans (Nat.le_succ _)))
      _ = _ := by ring
  exact (Nat.mul_le_mul_left 2 (hle.trans (Nat.mul_le_mul_left 40 hpow))).trans (by omega)

private theorem client_budget_nontrivial (C : ℕ) : 2 ≤ clientAddressBound C 100 3 := by
  rw [client_address_bound_eq]
  have hp : 0 < (C + 1) ^ 3 := by positivity
  omega

private theorem client_width_pos {W n B : ℕ} (hn : 2 ≤ n) (hW : n + B ≤ 2 ^ W) : 0 < W := by
  by_contra hw
  have : W = 0 := by omega
  rw [this, Nat.pow_zero] at hW
  omega

set_option maxHeartbeats 1500000 in
theorem tree_query_execBounded {W n t jStar : ℕ} (cfg : Configuration jStar)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hW : n + clientAddressBound (scheme cfg n t hn ht hJ).toPIRScheme.comm 100 3 ≤ 2 ^ W)
    (i : Fin n)
    (ω : Bits (scheme cfg n t hn ht hJ).slen) :
    let P := scheme cfg n t hn ht hJ
    let B := clientAddressBound P.toPIRScheme.comm 100 3
    ∃ y, ExecBounded W B (treeQueryCode t jStar) (Data.init (queryInput P W (i, ω))) y (treeQueryTime n t jStar) ∧
      y.mem (y.regs 29) = (packAll W (P.query i ω)).length ∧
      Block.HoldsList (y.regs 29 + 1) (packAll W (P.query i ω)) y.mem ∧
      y.regs 29 + (packAll W (P.query i ω)).length < B := by
  let P := scheme cfg n t hn ht hJ
  let C := P.toPIRScheme.comm
  let B := clientAddressBound C 100 3
  change n + B ≤ 2 ^ W at hW
  let J := firstTreeStage n
  let T := tree t
  let hLen := scheme_seedLength cfg hn ht hJ
  let seed : Bits (seedLength J jStar T 0) := fun b => ω (Fin.cast hLen.symm b)
  let target := record n i
  let S := seedLength J jStar T 0
  let words := packedTreeQuery W J jStar T 0 target seed
  let space := traverseTargetsSpace J jStar T 0
  let D := descriptorCount T
  let frontier := (([n, i.val] ++ (pack W seed ++ [])).length + 1 + 7 * T.height) + D + D + S +
    lagrangeWidth J
  have hW₀ : 0 < W := client_width_pos hn hW
  have h1J : 1 ≤ J := by omega
  have h1C : 1 ≤ C := (output_count_pos J jStar 0).trans
    (level_lengths_le_comm cfg hn ht hJ (level := 0) (Nat.zero_le _)).2
  have hN : lagrangeWidth J ≤ C :=
    (level_lengths_le_comm cfg hn ht hJ (level := 0) (Nat.zero_le _)).1
  have hS : S ≤ t * C := by
    change seedLength (firstTreeStage n) jStar (tree t) 0 ≤ t * C
    rw [← hLen]
    exact scheme_seedLength_le_mul_comm cfg hn ht hJ
  have hSeedPack : (pack W seed).length ≤ t * C := (length_pack_le hW₀ _).trans hS
  have hLevels : ∀ d, 0 ≤ d → d ≤ 0 + T.height → targetLength J jStar d ≤ C :=
    fun d _ hd => (level_lengths_le_comm cfg hn ht hJ (by simpa only [Nat.zero_add] using hd)).1
  have hSpace := (traverseTargets_bounds (jStar := jStar) T 0 h1J h1C hLevels).1
  have hWords := (packedQuery_bounds T 0 target seed hW₀ h1C hLevels).1
  change space ≤ 5 * C * (tree t).numNodes at hSpace
  change words.length ≤ C * (tree t).numLeaves at hWords
  rw [tree_numNodes] at hSpace
  rw [tree_numLeaves] at hWords
  have hHeight : T.height ≤ t := tree_height_le_numNodes t
  have hD : D = 2 * t + 1 := by simp only [D, T, descriptorCount_eq, tree_numNodes]
  have hAddr : frontier + space + 1 + words.length ≤ 40 * (t + 1) * (C + 1) := by
    have ha : frontier ≤ 3 + t * C + 7 * t + (2 * t + 1) + (2 * t + 1) + t * C + C := by
      unfold frontier
      simp only [List.append_nil, List.length_append, List.length_cons, List.length_nil]
      omega
    refine (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add ha hSpace) 1) hWords).trans ?_
    ring_nf
    omega
  have hSlack : 2 * (frontier + space + 1 + words.length) ≤ B :=
    (Nat.mul_le_mul_left 2 hAddr).trans (client_workspace_slack cfg hn ht hJ)
  have hB : 2 ≤ B := client_budget_nontrivial C
  have hBW : B ≤ 2 ^ W := (Nat.le_add_left _ _).trans hW
  have hFits : Fits W frontier := by unfold Fits; omega
  obtain ⟨hNFit, hPowFit, hDim, hCounts, _⟩ := tree_client_setup_fits cfg hn ht hJ hW
  have hTStage : T.height * jStar ≤ J := (Nat.mul_le_mul_right _ (tree_height_le t)).trans hJ.le
  obtain ⟨x, hx, hx26, hx27, hx28, hx29, _, hx31, _, hxPtr, hxSeed, hxTarget, hxDims, _⟩ :=
    client_init_execBounded (descriptorCount := D) T i seed [] hW₀ hn (descriptorCount_pos T)
      hTStage hNFit hPowFit hDim hCounts hFits (by omega : frontier ≤ B)
  have hx29' : x.regs 29 = frontier := hx29
  have hDesc : x.regs 27 + descriptorCount T ≤ x.regs 28 := by change _ + D ≤ _; omega
  have hTable : x.regs 26 + 7 * T.height ≤ x.regs 27 := by omega
  have hDims : ClientLevelsAt J jStar 0 T.height (x.regs 26) x.mem := by
    intro d _ hd tag
    rw [hx26]
    exact hxDims d hd tag
  have hTarget : TargetAt (x.regs 27) (x.regs 28) (x.regs 29) x.mem target := by
    refine ⟨x.regs 28 + S, ?_, by omega, ?_, ?_⟩
    · rw [hx27, hx28]
      exact hxPtr
    · rw [hx29, hx28]
    · rw [hx28]
      exact hxTarget
  obtain ⟨y, hy, hyHead, hyWords, hyFit⟩ := query_initialized_execBounded target seed x hW₀
    (TreeBuild.tree_ne_nil (by omega)) hB hBW hDesc hTable hDims hTarget le_rfl (by rw [hx29, hx28]; omega)
    (by rw [hx28]; exact hxSeed) (by change 2 * (x.regs 29 + space + 1 + words.length) ≤ B; rwa [hx29'])
  have hOut := packedTreeQuery_eq_scheme (W := W) cfg hn ht hJ i ω
  change words = packAll W (P.query i ω) at hOut
  have hPack : pack W seed = pack W ω := pack_cast_bits W hLen ω
  have hInput : ([n, i.val] ++ (pack W seed ++ [])) = queryInput P W (i, ω) := by
    simp only [queryInput, List.append_nil, hPack]
  rw [hInput] at hx
  change y.mem (y.regs 29) = words.length at hyHead
  change Block.HoldsList (y.regs 29 + 1) words y.mem at hyWords
  change y.regs 29 + words.length < B at hyFit
  rw [hOut] at hyHead hyWords hyFit
  exact ⟨y, hx.seq hy, hyHead, hyWords, hyFit⟩

set_option maxHeartbeats 1500000 in
theorem tree_reconstruct_execBounded {W n t jStar : ℕ} (cfg : Configuration jStar)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hW : n + clientAddressBound (scheme cfg n t hn ht hJ).toPIRScheme.comm 100 3 ≤ 2 ^ W)
    (i : Fin n)
    (ω : Bits (scheme cfg n t hn ht hJ).slen)
    (answers : (b : Fin (t + 1)) → Bits ((scheme cfg n t hn ht hJ).alen b)) :
    let P := scheme cfg n t hn ht hJ
    let B := clientAddressBound P.toPIRScheme.comm 100 3
    ∃ y, ExecBounded W B (treeReconstructCode t jStar) (Data.init (reconstructInput P W (i, ω, answers))) y
      (treeReconstructTime n t jStar) ∧ y.mem (y.regs 29) = 1 ∧
      Block.HoldsList (y.regs 29 + 1) [(P.reconstruct i ω answers).val] y.mem ∧ y.regs 29 + 1 < B := by
  let P := scheme cfg n t hn ht hJ
  let C := P.toPIRScheme.comm
  let B := clientAddressBound C 100 3
  change n + B ≤ 2 ^ W at hW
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
  have hW₀ : 0 < W := client_width_pos hn hW
  have h1J : 1 ≤ J := by omega
  have h1C : 1 ≤ C := (output_count_pos J jStar 0).trans
    (level_lengths_le_comm cfg hn ht hJ (level := 0) (Nat.zero_le _)).2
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
  have hSlack : 2 * (frontier + ST + SA + 1) ≤ B :=
    (Nat.mul_le_mul_left 2 hAddr).trans (client_workspace_slack cfg hn ht hJ)
  have hB : 2 ≤ B := client_budget_nontrivial C
  have hBW : B ≤ 2 ^ W := (Nat.le_add_left _ _).trans hW
  have hFits : Fits W frontier := by unfold Fits; omega
  obtain ⟨hNFit, hPowFit, hDim, hCounts, _⟩ := tree_client_setup_fits cfg hn ht hJ hW
  have hTStage : T.height * jStar ≤ J := (Nat.mul_le_mul_right _ (tree_height_le t)).trans hJ.le
  obtain ⟨x, hx, hx26, hx27, hx28, hx29, hx30, hx31, _, hxPtr, hxSeed, hxTarget, hxDims, hxMem⟩ :=
    client_init_execBounded (descriptorCount := D) T i seed suffix hW₀ hn (descriptorCount_pos T)
      hTStage hNFit hPowFit hDim hCounts hFits (by omega : frontier ≤ B)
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
  obtain ⟨y, hy, hyHead, hyWords, hyFit⟩ := reconstruct_initialized_execBounded target seed a x hW₀
    (TreeBuild.tree_ne_nil (by omega)) hB hBW hDescT hDescA hTable hDims hTarget le_rfl hSeedEnd
    (by rw [hx28]; exact hxSeed) hSized hInputEnd hAnswerInput
    (by change 2 * (x.regs 29 + ST + SA + 1) ≤ B; rwa [hx29'])
  have hBit := subtreeAnswer_eq_scheme cfg hn ht hJ i ω answers
  change subtreeAnswer J jStar T 0 target seed a (0 : Fin 1) = P.reconstruct i ω answers at hBit
  change Block.HoldsList (y.regs 29 + 1) [(subtreeAnswer J jStar T 0 target seed a (0 : Fin 1)).val] y.mem at hyWords
  rw [hBit] at hyWords
  have hPack : pack W seed = pack W ω := pack_cast_bits W hLen ω
  have hInput : input = reconstructInput P W (i, ω, answers) := by
    simp only [input, reconstructInput, hPack, hSuffix, List.append_assoc]
  change ExecBounded W B (clientInitCode T jStar D) (Data.init input) x (clientInitTime n T jStar) at hx
  rw [hInput] at hx
  exact ⟨y, hx.seq hy, hyHead, hyWords, hyFit⟩


private theorem tree_client_input_fits {W n t jStar : ℕ} (cfg : Configuration jStar)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hW : n + clientAddressBound (scheme cfg n t hn ht hJ).toPIRScheme.comm 100 3 ≤ 2 ^ W)
    (i : Fin n) (ω : Bits (scheme cfg n t hn ht hJ).slen) (suffix : List ℕ)
    (hSuffix : suffix.length ≤ (scheme cfg n t hn ht hJ).toPIRScheme.comm * (t + 1))
    (hWords : ∀ v ∈ suffix, Fits W v) :
    InputFits W ([n, i.val] ++ pack W ω ++ suffix) := by
  let C := (scheme cfg n t hn ht hJ).toPIRScheme.comm
  let B := clientAddressBound C 100 3
  change n + B ≤ 2 ^ W at hW
  change suffix.length ≤ C * (t + 1) at hSuffix
  have hWpos := client_width_pos hn hW
  have hSeed := (length_pack_le hWpos ω).trans (scheme_seedLength_le_mul_comm cfg hn ht hJ)
  change (pack W ω).length ≤ t * C at hSeed
  have hLen : ([n, i.val] ++ pack W ω ++ suffix).length ≤ 40 * (t + 1) * (C + 1) := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    calc
      _ ≤ t * C + C * (t + 1) + 2 := by omega
      _ ≤ 40 * (t + 1) * (C + 1) := by ring_nf; omega
  have hSpace := tree_client_workspace_lt cfg hn ht hJ
  change 40 * (t + 1) * (C + 1) < B at hSpace
  have hN : Fits W n := RAddr.fits_of_address_admission hW (by omega)
  refine ⟨RAddr.fits_of_address_admission hW (by omega), ?_⟩
  intro v hv
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with ((rfl | rfl) | hv) | hv
  · exact hN
  · exact hN.of_le i.isLt.le
  · exact pack_fits _ hv
  · exact hWords _ hv

/-- The fixed tree client programs meet the absolute time and address bounds at every
admitted word length and every active cutoff. -/
theorem tree_client_for :
    ∃ (Kclient KclientAddr : ℝ) (degree : ℕ),
      ∀ {t jStar : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar),
        TreeClientPrograms Kclient KclientAddr degree ht hStar := by
  refine ⟨800, 100, 3, ?_⟩
  intro t jStar ht hStar
  refine ⟨36, 36, (treeQueryCode t jStar).program 29, (treeReconstructCode t jStar).program 29, ?_⟩
  intro n hn hJ
  let cfg := treeConfiguration hStar
  let P := treeLegacy n t jStar hn ht hStar hJ
  let B := clientAddressBound P.toPIRScheme.comm 100 3
  let T := clientTime 800 jStar P
  change RunsWithinAddressBound ((treeQueryCode t jStar).program 29) n B (queryInput P)
      (fun W a => packAll W (P.query a.1 a.2)) T ∧
    RunsWithinAddressBound ((treeReconstructCode t jStar).program 29) n B (reconstructInput P)
      (fun _ a => [(P.reconstruct a.1 a.2.1 a.2.2).val]) T
  constructor
  · apply RAddr.runsWithinAddressBound_of_execBounded 29
    · intro W hW a
      obtain ⟨i, ω⟩ := a
      have hFits := tree_client_input_fits cfg hn ht hJ hW i ω [] (by simp) (by simp)
      rw [List.append_nil] at hFits
      exact hFits
    · intro W hW a
      obtain ⟨i, ω⟩ := a
      obtain ⟨y, ⟨m, hm, he⟩, hHeader, hWords, hEnd⟩ :=
        tree_query_execBounded cfg hn ht hJ hW i ω
      have hTime : treeQueryTime n t jStar + 1 ≤ T :=
        (query_time_le cfg hn ht hJ).trans (clientTime_mono P (by norm_num))
      exact ⟨y, m, he, (Nat.add_le_add_right hm 1).trans hTime,
        outputList_eq_iff.mpr ⟨hHeader, hWords⟩, hEnd⟩
  · apply RAddr.runsWithinAddressBound_of_execBounded 29
    · intro W hW a
      obtain ⟨i, ω, answers⟩ := a
      have hLen := packed_scheme_answers_length_le cfg hn ht hJ answers (client_width_pos hn hW)
      exact tree_client_input_fits cfg hn ht hJ hW i ω (packAll W answers) hLen
        (fun _ h => pack_all_fits _ h)
    · intro W hW a
      obtain ⟨i, ω, answers⟩ := a
      obtain ⟨y, ⟨m, hm, he⟩, hHeader, hWords, hEnd⟩ :=
        tree_reconstruct_execBounded cfg hn ht hJ hW i ω answers
      have hTime : treeReconstructTime n t jStar + 1 ≤ T := reconstruct_time_le cfg hn ht hJ
      exact ⟨y, m, he, (Nat.add_le_add_right hm 1).trans hTime,
        outputList_eq_iff.mpr ⟨hHeader, hWords⟩, hEnd⟩

end DesignPIR.Lib.RTreeTime
