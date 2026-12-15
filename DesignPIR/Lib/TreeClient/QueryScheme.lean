import DesignPIR.Lib.TreeClient.QueryBounds

namespace DesignPIR.Lib.TreeClient

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeBuild TreeServers Filter

/-- The client query on the canonical tree, including program-independent initialization. -/
def treeQueryCode (t jStar : ℕ) : Code Basis.standard 36 :=
  .seq (clientInitCode (tree t) jStar (descriptorCount (tree t))) (queryInitializedCode (tree t))

def treeQueryTime (n t jStar : ℕ) : ℕ :=
  clientInitTime n (tree t) jStar + queryInitializedTime (firstTreeStage n) jStar (tree t)

theorem ofFn_finCongr {α : Type} {s s' : ℕ} (h : s = s') (f : Fin s' → α) :
    List.ofFn (fun b => f (finCongr h b)) = List.ofFn f := by
  subst s'
  rfl

/-- The packed tree traversal lists the frozen scheme's server queries in server order. -/
theorem packedTreeQuery_eq_scheme {W n t jStar : ℕ} (cfg : Configuration jStar)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (i : Fin n) (ω : Bits (scheme cfg n t hn ht hJ).slen) :
    let hLen := scheme_seedLength cfg hn ht hJ
    packedTreeQuery W (firstTreeStage n) jStar (tree t) 0 (record n i)
      (fun b => ω (Fin.cast hLen.symm b)) =
      packAll W ((scheme cfg n t hn ht hJ).query i ω) := by
  let P := scheme cfg n t hn ht hJ
  let J := firstTreeStage n
  let f (b : Fin (tree t).numLeaves) := packBitList W
    (encodedQuery J jStar (tree t) 0 (List.ofFn (record n i)) (List.ofFn ω) b)
  let target : Bits (targetLength J jStar 0) := record n i
  let hLen := scheme_seedLength cfg hn ht hJ
  let seed : Bits (seedLength J jStar (tree t) 0) := fun b => ω (Fin.cast hLen.symm b)
  change packedTreeQuery W J jStar (tree t) 0 target seed = packAll W (P.query i ω)
  have hSeed : List.ofFn seed = List.ofFn ω := ofFn_cast_bits hLen ω
  rw [packedTreeQuery_eq_encoded, hSeed]
  change (List.ofFn f).flatten = packAll W (P.query i ω)
  rw [packAll, flatMap_finRange_eq_flatten_ofFn]
  congr 1
  calc
    List.ofFn f = List.ofFn (fun b => f (leaves t b)) :=
      (ofFn_finCongr (tree_numLeaves t).symm f).symm
    _ = List.ofFn (fun b => pack W (P.query i ω b)) := by
      apply congrArg List.ofFn
      funext b
      change packBitList W (encodedQuery J jStar (tree t) 0
        (List.ofFn (record n i)) (List.ofFn ω) (leaves t b)) = _
      exact (congrArg (packBitList W) (scheme_query cfg hn ht hJ i ω b).symm).trans
        (packBitList_ofFn _ _ _)

/-- Every wider admitted word size executes the query in the same bounded number of steps. -/
theorem treeQueryCode_execWithin {W n t jStar : ℕ} (cfg : Configuration jStar)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hC : (scheme cfg n t hn ht hJ).toPIRScheme.comm ≤ n) (hCut : 2 ^ jStar + 2 ≤ n)
    (hLinear : 40 * (t + 1) ≤ n) (hW : logWidth clientWidth n ≤ W) (i : Fin n)
    (ω : Bits (scheme cfg n t hn ht hJ).slen) :
    let P := scheme cfg n t hn ht hJ
    ∃ y, ExecWithin W (treeQueryCode t jStar) (Data.init (queryInput P W (i, ω))) y (treeQueryTime n t jStar) ∧
      y.mem (y.regs 29) = (packAll W (P.query i ω)).length ∧
      Block.HoldsList (y.regs 29 + 1) (packAll W (P.query i ω)) y.mem ∧
      Fits W (y.regs 29 + (packAll W (P.query i ω)).length) := by
  let P := scheme cfg n t hn ht hJ
  let C := P.toPIRScheme.comm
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
  have hFits := linear_address_fits hW hLinear hC hAddr
  have h2n : Fits W (2 * n) := linear_address_fits hW (show 2 ≤ n from hn) (le_refl n)
    (show 2 * n ≤ 2 * (n + 1) by omega)
  obtain ⟨hDim, hCounts, _⟩ := clientSetupFits_of_comm_le cfg hn ht hJ hC htn hCut hW
  have hTStage : T.height * jStar ≤ J := (Nat.mul_le_mul_right _ (tree_height_le t)).trans hJ.le
  obtain ⟨x, hx, hx26, hx27, hx28, hx29, _, hx31, _, hxPtr, hxSeed, hxTarget, hxDims, _⟩ :=
    clientInitCode_execWithin (descriptorCount := D) T i seed [] hW₀ hn (descriptorCount_pos T)
      hTStage h2n hDim hCounts (show Fits W frontier from hFits.of_le (by omega))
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
  obtain ⟨y, hy, hyHead, hyWords, hyFit⟩ := queryInitializedCode_execWithin target seed x hW₀
    (TreeBuild.tree_ne_nil (by omega)) hDesc hTable hDims hTarget le_rfl (by rw [hx29, hx28]; omega)
    (by rw [hx28]; exact hxSeed) (by change Fits W (x.regs 29 + space + 1 + words.length); rwa [hx29'])
  have hOut := packedTreeQuery_eq_scheme (W := W) cfg hn ht hJ i ω
  change words = packAll W (P.query i ω) at hOut
  have hPack : pack W seed = pack W ω := pack_cast_bits W hLen ω
  have hInput : ([n, i.val] ++ (pack W seed ++ [])) = queryInput P W (i, ω) := by
    simp only [queryInput, List.append_nil, hPack]
  rw [hInput] at hx
  change y.mem (y.regs 29) = words.length at hyHead
  change Block.HoldsList (y.regs 29 + 1) words y.mem at hyWords
  change Fits W (y.regs 29 + words.length) at hyFit
  rw [hOut] at hyHead hyWords hyFit
  exact ⟨y, hx.seq hy, hyHead, hyWords, hyFit⟩

/-- The fixed TREE query program has an absolute communication-time constant. -/
theorem query_for (htree : Legacy.Statements.lem_depir_tree) (hcounts : Statements.lem_depir_counts)
    {t jStar : ℕ} (cfg : Configuration jStar) (ht : 2 ≤ t) : QueryFor 600 cfg ht := by
  obtain ⟨nC, hComm⟩ := eventually_atTop.1 (eventually_comm_le_database htree hcounts cfg ht)
  let n₀ := max nC (max (2 ^ jStar + 2) (40 * (t + 1)))
  refine ⟨36, (treeQueryCode t jStar).program 29, n₀, fun n hn hn₂ hJ => ?_⟩
  let P := scheme cfg n t hn₂ ht hJ
  let C := P.toPIRScheme.comm
  have hC : C ≤ n := hComm n ((le_max_left ..).trans hn) hn₂ hJ
  have hCut : 2 ^ jStar + 2 ≤ n := by dsimp only [n₀] at hn; omega
  have hLinear : 40 * (t + 1) ≤ n := by dsimp only [n₀] at hn; omega
  have hRuntime : ClientQueryWithin ((treeQueryCode t jStar).program 29) clientWidth P (treeQueryTime n t jStar + 1) := by
    apply runs_within_of_exec
    · intro W hW a
      obtain ⟨i, ω⟩ := a
      have hW₀ : 0 < W := by unfold clientWidth logWidth at hW; omega
      have hS := (length_pack_le hW₀ ω).trans (scheme_seedLength_le_mul_comm cfg hn₂ ht hJ)
      refine ⟨linear_address_fits hW hLinear hC ?_, ?_⟩
      · unfold queryInput
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
        have hLen : 2 + t * C ≤ 40 * (t + 1) * (C + 1) := by ring_nf; omega
        exact (Nat.add_le_add_left hS 2).trans hLen
      · intro v hv
        simp only [queryInput, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with (rfl | rfl) | hv
        · exact fits_of_le_of_log_width (by decide : 1 ≤ 3) hW le_rfl
        · exact fits_of_le_of_log_width (by decide : 1 ≤ 3) hW i.isLt.le
        · exact pack_fits _ hv
    · intro W hW a
      exact treeQueryCode_execWithin cfg hn₂ ht hJ hC hCut hLinear hW a.1 a.2
  dsimp only
  intro W hW
  obtain ⟨hfit, hprog⟩ := hRuntime W hW
  exact ⟨hfit, hprog.mono (fun _ _ => query_time_le cfg hn₂ ht hJ) (fun _ _ hw => hw)⟩

end DesignPIR.Lib.TreeClient
