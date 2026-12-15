import DesignPIR.Lib.TreeServers.RecordInverse
import DesignPIR.Lib.TreeServers.StoredLength
import DesignPIR.Lib.TreeServers.ComponentDecode
import DesignPIR.Lib.TreeServers.DescriptorNormalize
import DesignPIR.Lib.SummariesAlt.TraceGeometryAgreement
import DesignPIR.Lib.TreeBuild.Scheme
import DesignPIR.Lib.Tables.Packed

/-! The concrete leaf parent retains its root and canonical alphabet encoding. -/

namespace DesignPIR.Lib.TreeMain

open TreeBuild TreeServers

/-- The actual path and alphabet encoding inherited from the root of the tree. -/
structure InverseTaskAt {n J jStar level j : ℕ} (u : TaskAt n J jStar level j) : Prop where
  rootCode : hasBinaryRoot u.path
  pathDepth : inversePathDepth u.path = level
  letterCode : ∀ a : u.Alphabet, (inversePathLetterCode u.path a).val = (u.letterCoord a).val

theorem inverseTaskAt_root (n jStar : ℕ) : InverseTaskAt (TreeBuild.root n jStar) := by
  refine ⟨hasBinaryRoot_root n jStar, rfl, ?_⟩
  intro a
  rfl

theorem InverseTaskAt.child {n J jStar level j : ℕ} {u : TaskAt n J jStar level j}
    (hu : InverseTaskAt u) (cfg : Configuration jStar) (h : jStar < j) :
    InverseTaskAt (u.child cfg h) := by
  refine ⟨hasBinaryRoot_child u cfg h hu.rootCode, ?_, ?_⟩
  · change inversePathDepth u.path + 1 = level + 1
    rw [hu.pathDepth]
  · intro a
    let word : Fin (lagrangeWidth jStar) → u.Alphabet := a
    change (childLetterCoord (inversePathLetterCode u.path) word).val =
      (childLetterCoord u.letterCoord word).val
    rw [childLetterCoord_val, childLetterCoord_val]
    apply Finset.sum_congr rfl
    intro k _
    rw [hu.letterCode]
    have hm : inversePathLetterBits u.path = (depirLevelBounds J jStar level).alphabetLog := by
      rw [inverse_path_letter_bits_eq_pow, hu.pathDepth, alphabet_bits_eq]
      rfl
    exact congrArg (fun m => (u.letterCoord (word k)).val * (2 ^ m) ^ k.val) hm

/-- A task reached from the canonical root by the configured child transitions. -/
inductive CanonicalTaskAncestry {n jStar : ℕ} (cfg : Configuration jStar) :
    {J level j : ℕ} → TaskAt n J jStar level j → Prop
  | root : CanonicalTaskAncestry cfg (TreeBuild.root n jStar)
  | child {J level j : ℕ} {u : TaskAt n J jStar level j} (h : jStar < j) :
    CanonicalTaskAncestry cfg u → CanonicalTaskAncestry cfg (u.child cfg h)

theorem CanonicalTaskAncestry.inverse {n J jStar level j : ℕ} {cfg : Configuration jStar}
    {u : TaskAt n J jStar level j} (h : CanonicalTaskAncestry cfg u) : InverseTaskAt u := by
  induction h with
  | root => exact inverseTaskAt_root n jStar
  | child hj _ ih => exact ih.child cfg hj

/-- The server is the tabulation of a concrete parent with the root-to-leaf encoding. -/
def HasInverseLeafParent {n J jStar : ℕ} (cfg : Configuration jStar) (depth : ℕ)
    (server : DepirStoredServer (Bits n)) : Prop :=
  ∃ (level j : ℕ) (u : TaskAt n J jStar level j) (h : jStar < j),
    depth = level + 1 ∧ server = u.leaf cfg h ∧ CanonicalTaskAncestry cfg u

private theorem node_child_heights {left right : ServerTree} {level r : ℕ}
    (hHeight : level + (BinaryTree.node () left right).height ≤ r) :
    level + 1 + left.height ≤ r ∧ level + 1 + right.height ≤ r := by
  have hl := le_max_left left.height right.height
  have hr := le_max_right left.height right.height
  rw [BinaryTree.height] at hHeight
  omega

private theorem node_cutoff_lt {n J jStar r level j : ℕ} {left right : ServerTree}
    (u : TaskAt n J jStar level j) (hJ : r * jStar < J)
    (hHeight : level + (BinaryTree.node () left right).height ≤ r) : jStar < j := by
  have hl := (node_child_heights hHeight).1
  have hlevel : level + 1 ≤ r := by omega
  have hmul := Nat.mul_le_mul_right jStar hlevel
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have := u.stage_eq
  omega

/-- The recursive execution retains the inverse encoding at the parent of every leaf. -/
theorem execution_inverse_leaf_parent {n J jStar r : ℕ} (cfg : Configuration jStar) (hJ : r * jStar < J)
    (T : ServerTree) :
    ∀ {level j : ℕ} (u : TaskAt n J jStar level j) (hHeight : level + T.height ≤ r)
    (base : T = .nil → Branch n .nil u.X u.O), CanonicalTaskAncestry cfg u →
      (∀ ht, @HasInverseLeafParent n J jStar cfg level ((base ht).servers (0 : Fin 1))) →
      ∀ b : Fin T.numLeaves, HasInverseLeafParent (J := J) cfg (level + T.leafDepth b)
        ((execution cfg hJ T u hHeight base).servers b) := by
  induction T with
  | nil =>
    intro level j u hHeight base _ hBase b
    have hb : b = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst b
    simpa only [execution, ServerTree.leafDepth, Nat.add_zero] using hBase rfl
  | node a left right ihLeft ihRight =>
    cases a
    intro level j u hHeight base hu _ b
    let h := node_cutoff_lt u hJ hHeight
    let child := u.child cfg h
    let nextBase := u.leafBranch cfg h
    obtain ⟨hl, hr⟩ := node_child_heights hHeight
    let L : Branch n left u.Query u.Output := execution cfg hJ left child hl (fun _ => nextBase)
    let R : Branch n right u.Query u.Output := execution cfg hJ right child hr (fun _ => nextBase)
    have hBase : HasInverseLeafParent (J := J) cfg (level + 1) (nextBase.servers (0 : Fin 1)) :=
      ⟨level, j, u, h, rfl, rfl, hu⟩
    induction b using Fin.addCases with
    | left b =>
      have hDepth : ServerTree.leafDepth (BinaryTree.node () left right) (Fin.castAdd right.numLeaves b) =
          ServerTree.leafDepth left b + 1 := Fin.addCases_left b
      change HasInverseLeafParent (J := J) cfg (level + ServerTree.leafDepth (BinaryTree.node () left right)
        (Fin.castAdd right.numLeaves b)) (Branch.forkServers L R (Fin.castAdd right.numLeaves b))
      rw [Branch.forkServers_left, hDepth, show level + (ServerTree.leafDepth left b + 1) =
        level + 1 + ServerTree.leafDepth left b by omega]
      exact ihLeft child hl (fun _ => nextBase) (.child h hu) (fun _ => hBase) b
    | right b =>
      have hDepth : ServerTree.leafDepth (BinaryTree.node () left right) (Fin.natAdd left.numLeaves b) =
          ServerTree.leafDepth right b + 1 := Fin.addCases_right b
      change HasInverseLeafParent (J := J) cfg (level + ServerTree.leafDepth (BinaryTree.node () left right)
        (Fin.natAdd left.numLeaves b)) (Branch.forkServers L R (Fin.natAdd left.numLeaves b))
      rw [Branch.forkServers_right, hDepth, show level + (ServerTree.leafDepth right b + 1) =
        level + 1 + ServerTree.leafDepth right b by omega]
      exact ihRight child hr (fun _ => nextBase) (.child h hu) (fun _ => hBase) b

private theorem inverse_rootScheme_leaf_parent {jStar n r : ℕ} (cfg : Configuration jStar) (T : ServerTree)
    (hT : T ≠ .nil) (hHeight : T.height ≤ r) (hJ : r * jStar < firstTreeStage n)
    (b : Fin T.numLeaves) :
    HasInverseLeafParent (J := firstTreeStage n) cfg (T.leafDepth b)
      (serverAt (rootScheme cfg T hT hHeight hJ) b) := by
  change HasInverseLeafParent (J := firstTreeStage n) cfg (T.leafDepth b)
    ((rootBranch cfg T hT hHeight hJ).servers b)
  simpa only [Nat.zero_add, rootBranch] using execution_inverse_leaf_parent cfg hJ T (root n jStar)
    (by simpa only [Nat.zero_add] using hHeight) (fun h => (hT h).elim) (.root)
    (fun h => (hT h).elim) b

private theorem inverse_serverAt_cast {n s s' : ℕ}
    (P : PreprocessedPIRScheme n s) (h : s = s') (b : Fin s') :
    serverAt (h ▸ P : PreprocessedPIRScheme n s') b = serverAt P (finCongr h.symm b) := by
  subst s'
  rfl

/-- The scheme's leaf server has the same canonical parent used by the inverse initializer. -/
theorem scheme_inverse_leaf_parent {n t jStar : ℕ} (cfg : Configuration jStar) (hn : 2 ≤ n)
    (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (b : Fin (t + 1)) :
    HasInverseLeafParent (J := firstTreeStage n) cfg ((tree t).leafDepth (leaves t b))
      (serverAt (scheme cfg n t hn ht hJ) b) := by
  rw [scheme, inverse_serverAt_cast]
  exact inverse_rootScheme_leaf_parent cfg _ _ (tree_height_le t) hJ (leaves t b)


theorem InverseTaskAt.alphabet_bits {n J jStar level j : ℕ} {u : TaskAt n J jStar level j}
    (hu : InverseTaskAt u) : inversePathLetterBits u.path = alphabetBits jStar level := by
  rw [inverse_path_letter_bits_eq_pow, hu.pathDepth]
  rfl

/-- The two encodings give the same numerical shared word for the selected component. -/
theorem InverseTaskAt.shared_code_val {n J jStar level j : ℕ} {u : TaskAt n J jStar level j}
    (hu : InverseTaskAt u) (s : Finset (Fin (lagrangeWidth j))) (γ : s → u.Alphabet) :
    (packedSharedCode (inversePathLetterCode u.path) s γ).val = (packedSharedCode u.letterCoord s γ).val := by
  rw [packedSharedCode, packedSharedCode, record_code_val, record_code_val]
  apply Finset.sum_congr rfl
  intro k _
  rw [hu.letterCode]
  have hbits := hu.alphabet_bits.trans (alphabet_bits_eq J jStar level).symm
  exact congrArg (fun m => (u.letterCoord ((γ ∘ s.orderIsoOfFin rfl) k)).val * 2 ^ (m * k.val)) hbits

/-- The descriptor that the inverse consumes for a canonical, occupied pair slot. -/
noncomputable def inverseTaskDescriptor {n J jStar level j : ℕ} (u : TaskAt n J jStar level j)
    (cfg : Configuration jStar) (h : jStar < j)
    (p : TabulationPair u.Alphabet (cfg.stage j h).labels) (geomBase : ℕ) : InverseDescriptor :=
  let path := (cfg.stage j h).labels.path p.1
  ⟨recordPositionMask path.sharedPositions, (packedSharedCode u.letterCoord path.sharedPositions p.2).val,
    lagrangeWidth j, (depirLevelBounds J jStar level).alphabetLog, geomBase,
    truncationBlocks j jStar * lagrangeWidth jStar⟩

open Cslib.WordRAM in
/-- An occupied component slot determines the exact normalized row of each ancestor. -/
theorem CanonicalTaskAncestry.inverse_path_ready {n J jStar level j W T keep : ℕ}
    {cfg : Configuration jStar} {u : TaskAt n J jStar level j} (hu : CanonicalTaskAncestry cfg u)
    (κ : u.I) (geometry : ℕ → ℕ × (ℕ → ℕ)) {x : Data 40}
    (hRows : ∀ (i : Fin level) {j'} (v : TaskAt n J jStar i.val j') (h : jStar < j')
      (p : TabulationPair v.Alphabet (cfg.stage j' h).labels),
      CanonicalTaskAncestry cfg v →
      componentPairDigit J jStar level (u.componentCoord κ).val i = (cfg.pairCoord h v.letterCoord p).val →
      InverseStageBeforeScratch W i.val T keep
        (inverseTaskDescriptor v cfg h p (geometry i.val).1) (geometry i.val).2 x ∧
      (depirLevelBounds J jStar i.val).alphabetLog * lagrangeWidth jStar * lagrangeWidth (j' - jStar) ≤ W ∧
      ∀ (ν : Fin (truncationBlocks j' jStar)) (k : Fin (lagrangeWidth jStar)),
        (geometry i.val).2 (ν.val * lagrangeWidth jStar + k.val) =
          (((cfg.stage j' h).labels.path p.1).terminalEmbedding ν k).val) :
    InversePathReady W T keep geometry x u.path κ := by
  induction hu with
  | root => trivial
  | @child J level j u h hu ih =>
    have huInv := hu.inverse
    let component : u.I × TabulationPair u.Alphabet (cfg.stage j h).labels := κ
    change InversePathReady W T keep geometry x
      (TreeArrayPath.child u.path u.arity_le (cfg.stage j h) (u.summaries cfg h) u.maskedAnswer
        (u.childTask cfg h) (u.childTask_spec cfg h)) component
    rw [InversePathReady]
    refine ⟨?_, ?_⟩
    · apply ih component.1
      intro i j' v hp p hv hdigit
      exact hRows i.castSucc v hp p hv ((componentPairDigit_used_parent u cfg h component.1 component.2 i).trans hdigit)
    · have hRow := hRows (Fin.last level) u h component.2 hu
        (componentPairDigit_used_last u cfg h component.1 component.2)
      have hm := huInv.alphabet_bits.trans (alphabet_bits_eq J jStar level).symm
      rw [huInv.pathDepth]
      refine ⟨?_, ?_, hRow.2.2⟩
      · let s := ((cfg.stage j h).labels.path component.2.1).sharedPositions
        let row (word bits : ℕ) : InverseDescriptor := ⟨recordPositionMask s, word, lagrangeWidth j, bits,
          (geometry level).1, truncationBlocks j jStar * lagrangeWidth jStar⟩
        have hr : row (packedSharedCode (inversePathLetterCode u.path) s component.2.2).val
            (inversePathLetterBits u.path) = inverseTaskDescriptor u cfg h component.2 (geometry level).1 :=
          congrArg₂ row (huInv.shared_code_val s component.2.2) hm
        change InverseStageBeforeScratch W level T keep
          (row (packedSharedCode (inversePathLetterCode u.path) s component.2.2).val
            (inversePathLetterBits u.path)) (geometry level).2 x
        rw [hr]
        exact hRow.1
      · rw [hm]
        exact hRow.2.1


open Classical in
/-- The canonical child has the precise terminal array required by the tabulation of its parent. -/
theorem inverse_initial_bits_eq_task_region {n J jStar level j : ℕ} (u : TaskAt n J jStar level j)
    (cfg : Configuration jStar) (h : jStar < j) (hu : InverseTaskAt u) (κ : u.I)
    (p : TabulationPair u.Alphabet (cfg.stage j h).labels) (db : Bits n) :
    let child := u.child cfg h
    let N := (2 ^ (depirLevelBounds J jStar (level + 1)).alphabetLog) ^ truncationBlocks j jStar
    ∃ hN : N ≤ 2 ^ (inversePathLetterBits child.path * lagrangeWidth (j - jStar)),
      inverseInitialBits child.path (κ, p) child.arity_le hN db =
        (regionTables (u.summaries cfg h) p (padArray u.arity_le u.diamond (u.task.arrays db κ))
          (childLetterCoord u.letterCoord) leafSummaryCode).1 := by
  let child := u.child cfg h
  have hchild := hu.child cfg h
  let m := (depirLevelBounds J jStar (level + 1)).alphabetLog
  have hm : inversePathLetterBits child.path = m :=
    hchild.alphabet_bits.trans (alphabet_bits_eq J jStar (level + 1)).symm
  have hN : (2 ^ m) ^ truncationBlocks j jStar ≤
      2 ^ (inversePathLetterBits child.path * lagrangeWidth (j - jStar)) := by
    rw [← hm]
    exact inverse_initial_terminal_size child.path child.arity_le
  refine ⟨hN, (inverse_initial_bits_eq_array_of_coord child.path (κ, p) child.arity_le
    child.letterCoord hm hchild.letterCode hN hchild.rootCode db).trans ?_⟩
  obtain ⟨arrays, harrays, hfiber⟩ := (u.childTask_spec cfg h).2.1
  funext a
  change (u.childTask cfg h).arrays db (κ, p)
    (fun k => (childLetterCoord u.letterCoord).symm (finFunctionFinEquiv.symm a k)) = _
  rw [harrays, Function.comp_apply, hfiber]
  unfold regionTables fiberArray
  dsimp only
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, terminalRecord, funext_iff]
  rfl

open Classical Cslib.WordRAM DesignPIR.WordRAM RamKit in
/-- Initialize exactly the first region table of the canonical leaf in packed memory. -/
theorem inverse_initial_array_code_exec_task_region {n J jStar level j W base T : ℕ}
    (u : TaskAt n J jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (hu : InverseTaskAt u) (κ : u.I) (p : TabulationPair u.Alphabet (cfg.stage j h).labels)
    (geometry : ℕ → ℕ × (ℕ → ℕ)) (db : Bits n) {x : Data 48}
    (hW : 0 < W) (hone : x.regs 37 = 1) (hbase : x.regs 40 = base)
    (hlen : x.regs 36 = n) (hn : Fits W n)
    (hready : InversePathReady W T base geometry (x.comap inverseInitialBank) (u.child cfg h).path (κ, p))
    (hdb : Block.HoldsList (x.regs 35) (pack W db) x.mem)
    (hdbEnd : x.regs 35 + (pack W db).length ≤ base)
    (hsize : x.regs 42 = (2 ^ (depirLevelBounds J jStar (level + 1)).alphabetLog) ^ truncationBlocks j jStar)
    (hfitN : Fits W (x.regs 42)) (hend : Fits W (base + packedWordCount W (x.regs 42)))
    (hscratch : base + packedWordCount W (x.regs 42) ≤ x.regs 33 ∧
      base + packedWordCount W (x.regs 42) ≤ x.regs 34) :
    let tables := regionTables (u.summaries cfg h) p (padArray u.arity_le u.diamond (u.task.arrays db κ))
      (childLetterCoord u.letterCoord) leafSummaryCode
    ∃ y, ExecWithin W (inverseInitialArrayCode (level + 1)) x y
        (5 * packedWordCount W (x.regs 42) + 16 + x.regs 42 * ((level + 1) * (T + 2) + 28)) ∧
      Tables.PackedTableAt W y base tables.1 ∧ y.regs 40 = base ∧
      InitialLookupFrame base x (y.comap inverseInitialBank) := by
  obtain ⟨hN, hArray⟩ := inverse_initial_bits_eq_task_region u cfg h hu κ p db
  obtain ⟨y, hy, hyArray, hyBase, hyFrame⟩ := inverse_initial_array_code_exec_padded
    (u.child cfg h).path (κ, p) (u.child cfg h).arity_le hN geometry db hW hone hbase hsize hlen hn
    (hsize ▸ hfitN) (hsize ▸ hend) (hsize ▸ hscratch) hready hdb hdbEnd
  rw [(hu.child cfg h).pathDepth, ← hsize] at hy
  rw [hArray] at hyArray
  refine ⟨y, hy, ?_, hyBase, hyFrame⟩
  intro i hi
  exact (hyArray.get i hi).trans (List.getD_eq_getElem _ _ hi).symm


open Cslib.WordRAM in
/-- A normalized row in the reserved prefix satisfies all inverse machine bounds
at the word width for the fixed tree depth. -/
theorem inverse_task_descriptor_before_scratch {n jStar level j r W keep geomBase : ℕ}
    (u : TaskAt n (firstTreeStage n) jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (p : TabulationPair u.Alphabet (cfg.stage j h).labels) (positions : ℕ → ℕ) {x : Data 40}
    (hn : 2 ≤ n) (hlevel : level < r) (hr : r * jStar ≤ firstTreeStage n)
    (hW : logWidth (2 ^ (r + 1)) n ≤ W)
    (hone : x.regs 37 = 1) (hkeep : keep ≤ x.regs 33)
    (hdescEnd : x.regs 32 + 6 * level + 5 < keep)
    (hgeomEnd : geomBase + truncationBlocks j jStar * lagrangeWidth jStar ≤ keep)
    (hpairEnd : x.regs 33 + 2 * (truncationBlocks j jStar * lagrangeWidth jStar + lagrangeWidth j) ≤
      x.regs 34)
    (hrecordEnd : Fits W (x.regs 34 + lagrangeWidth j))
    (hrow : Block.HoldsList (x.regs 32 + 6 * level) (inverseTaskDescriptor u cfg h p geomBase).words x.mem)
    (hgeom : ∀ a < truncationBlocks j jStar * lagrangeWidth jStar, x.mem (geomBase + a) = positions a) :
    let T := (80 * 2 ^ (r * jStar + 1) + 56) * 2 ^ (firstTreeStage n - r * jStar)
    InverseStageBeforeScratch W level T keep (inverseTaskDescriptor u cfg h p geomBase) positions x ∧
      (depirLevelBounds (firstTreeStage n) jStar level).alphabetLog *
        lagrangeWidth jStar * lagrangeWidth (j - jStar) ≤ W := by
  let J := firstTreeStage n
  let m := (depirLevelBounds J jStar level).alphabetLog
  let count := truncationBlocks j jStar * lagrangeWidth jStar
  let width := lagrangeWidth j
  have hdepth : (level + 1) * jStar ≤ J := (Nat.mul_le_mul_right _ hlevel).trans hr
  have hpDepth : level * jStar ≤ J := (Nat.mul_le_mul_right _ hlevel.le).trans hr
  have hcount : count ≤ width := inverse_terminal_count_le_width h.le
  have hParent : m * width ≤ W := by
    change (depirLevelBounds J jStar level).alphabetLog * lagrangeWidth j ≤ W
    rw [alphabet_bits_eq, u.stage_eq]
    exact inverse_ancestor_word_width_at_log hn hlevel.le hpDepth hW
  have hChild : m * lagrangeWidth jStar * lagrangeWidth (j - jStar) ≤ W := by
    have he : j - jStar = J - (level + 1) * jStar := by
      rw [u.stage_eq, Nat.add_mul, Nat.one_mul, Nat.sub_sub]
    have hm : m * lagrangeWidth jStar = alphabetBits jStar (level + 1) := alphabet_bits_eq J jStar (level + 1)
    rw [he, hm]
    exact inverse_ancestor_word_width_at_log hn hlevel hdepth hW
  have hWidth : 1 < width := by
    have hp : (2 : ℕ) ^ 2 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right two_pos (by omega)
    norm_num at hp
    unfold width lagrangeWidth
    omega
  have hM : 0 < m := by
    change 0 < (depirLevelBounds J jStar level).alphabetLog
    rw [alphabet_bits_eq]
    apply pow_pos
    have hp := Nat.two_pow_pos jStar
    unfold lagrangeWidth
    rw [pow_succ]
    omega
  have hDigit : Fits W (2 ^ m) := by
    apply Nat.pow_lt_pow_right one_lt_two
    have hmWidth := (Nat.mul_lt_mul_of_pos_left hWidth hM).trans_le hParent
    simpa only [Nat.mul_one] using hmWidth
  have hDescFit : Fits W (x.regs 32 + 6 * level + 5) :=
    hrecordEnd.of_le (by omega)
  have hGeomFit : Fits W (geomBase + count) :=
    hrecordEnd.of_le (by dsimp [count]; omega)
  have hPairFit : Fits W (x.regs 33 + 2 * (count + width)) :=
    hrecordEnd.of_le (hpairEnd.trans (Nat.le_add_right _ _))
  have hj : j ≤ J := u.stage_eq.le.trans (Nat.sub_le ..)
  have hTime := inverse_stage_time_le_region h.le hj hr
  have hSpace : InverseStageSpace W level (inverseTaskDescriptor u cfg h p geomBase) positions x := by
    refine ⟨hone, hDescFit, hrow, hgeom, hGeomFit, hPairFit, hrecordEnd, hDigit, ?_, ?_, Or.inl hpairEnd⟩
    · change m * max count width ≤ W
      rwa [max_eq_right hcount]
    · intro a ha
      change a < count at ha
      apply Or.inl
      change geomBase + a < x.regs 33
      dsimp [count] at ha
      omega
  exact ⟨⟨hSpace, hdescEnd, hgeomEnd, hTime⟩, hChild⟩


open Summaries RamKit in
/-- The geometry decoder and the inverse record program use the same position mask. -/
theorem finset_position_mask_eq_record_position_mask {w : ℕ} (s : Finset (Fin w)) :
    finsetPositionMask s = recordPositionMask s := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · apply Bool.eq_iff_iff.mpr
    have hbit : (finsetPositionMask s).testBit i = true ↔ (⟨i, hi⟩ : Fin w) ∈ s := by
      rw [test_bit_eq_decide_word_bit, decide_eq_true_eq]
      exact finsetPositionMask_bit s ⟨i, hi⟩
    exact hbit.trans (record_position_mask_testBit s ⟨i, hi⟩).symm
  · have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_of_not_gt hi)
    unfold recordPositionMask
    rw [Nat.testBit_eq_false_of_lt ((finsetPositionMask_fits s).trans_le hpow),
      Nat.testBit_eq_false_of_lt ((word_of_bits_lt (ind s)).trans_le hpow)]

private theorem inverse_geometry_flatten_ofFn {d w : ℕ} (f : Fin d → Fin w → ℕ) :
    (List.ofFn fun ν => List.ofFn (f ν)).flatten =
      List.ofFn (fun k : Fin (d * w) => f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) := by
  symm
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext ν
  apply congrArg List.ofFn
  funext i
  have he (hi : ν.val * w + i.val < d * w) :
      (⟨ν.val * w + i.val, hi⟩ : Fin (d * w)) = finProdFinEquiv (ν, i) := by
    apply Fin.ext
    change ν.val * w + i.val = i.val + w * ν.val
    ac_rfl
  simp only [he, Equiv.symm_apply_apply]

open Cslib.WordRAM Summaries in
/-- A decoded geometry block supplies exactly the shared mask and the indexed
terminal positions consumed by the inverse assignment routine. -/
theorem inverse_decoded_geometry_layout {j jStar base : ℕ} {labels : TruncationLabels j jStar}
    (construction : TruncationConstruction labels) (hvalid : construction.Valid)
    (η : Fin labels.count) (mem : ℕ → ℕ)
    (hwords : Block.HoldsList base
      ((decodedPathOfTrace (j - jStar) (construction.label η).val).geometryWords jStar) mem) :
    let d := truncationBlocks j jStar
    let decoded := decodedPathOfTrace (j - jStar) (construction.label η).val
    decoded.sharedMask = recordPositionMask (labels.path η).sharedPositions ∧
      (decoded.geometryWords jStar).length = d + d * lagrangeWidth jStar ∧
      ∀ (ν : Fin d) (i : Fin (lagrangeWidth jStar)),
        mem (base + d + (ν.val * lagrangeWidth jStar + i.val)) = ((labels.path η).terminalEmbedding ν i).val := by
  let d := truncationBlocks j jStar
  let path := labels.path η
  let decoded := decodedPathOfTrace (j - jStar) (construction.label η).val
  let f : Fin d → Fin (lagrangeWidth jStar) → ℕ := fun ν i => (path.terminalEmbedding ν i).val
  have hgeom := decodedPathOfLabel_geometry construction hvalid η
  change decoded.sharedMask = _ ∧ (decoded.geometryWords jStar).length = d + d * lagrangeWidth jStar ∧ _
  have hFlatten := inverse_geometry_flatten_ofFn f
  have hLists : Block.HoldsList base
      ((List.ofFn fun ν => finsetPositionMask (path.terminalAnswerSet ν)) ++
        List.ofFn (fun k : Fin (d * lagrangeWidth jStar) =>
          f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)) mem := by
    rw [← hFlatten]
    exact hgeom.2.2 ▸ hwords
  refine ⟨hgeom.2.1.trans (finset_position_mask_eq_record_position_mask _), ?_, ?_⟩
  · rw [hgeom.2.2, show (fun ν => List.ofFn fun i => (path.terminalEmbedding ν i).val) =
        (fun ν => List.ofFn (f ν)) from rfl, hFlatten]
    simp [d]
  · intro ν i
    let k : Fin (d * lagrangeWidth jStar) := finProdFinEquiv (ν, i)
    have hk : k.val = ν.val * lagrangeWidth jStar + i.val := by
      change i.val + lagrangeWidth jStar * ν.val = _
      ac_rfl
    have hlen : d + k.val <
        ((List.ofFn fun ν => finsetPositionMask (path.terminalAnswerSet ν)) ++
          List.ofFn (fun q : Fin (d * lagrangeWidth jStar) =>
            f (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2)).length := by
      simpa only [List.length_append, List.length_ofFn] using Nat.add_lt_add_left k.isLt d
    have he := hLists.get (d + k.val) hlen
    rw [List.getElem_append_right (by simp [d])] at he
    have he' : mem (base + (d + k.val)) = f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
      simpa only [List.getElem_ofFn, List.length_ofFn, show truncationBlocks j jStar = d from rfl,
        Nat.add_sub_cancel_left] using he
    simp only [k, Equiv.symm_apply_apply] at he'
    rw [← hk, Nat.add_assoc]
    exact he'

open Summaries in
/-- The computed component and geometry rows normalize to the descriptor of the
same occupied canonical pair, including its packed shared word. -/
theorem inverse_task_descriptor_normalized {n J jStar level j geomBase : ℕ}
    (u : TaskAt n J jStar level j) (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation)
    (hStar : 1 ≤ jStar) (h : jStar < j)
    (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j h).labels) :
    let cfg := configuration tower trunc hStar
    let path := (cfg.stage j h).labels.path p.1
    let pair := (cfg.pairCoord h u.letterCoord p).val
    let geometry : DescriptorGeometry :=
      ⟨1, finsetPositionMask path.sharedPositions, lagrangeWidth j, geomBase,
        truncationBlocks j jStar * lagrangeWidth jStar⟩
    descriptorWords (componentRow J jStar level pair) geometry =
      (inverseTaskDescriptor u cfg h p geomBase).words := by
  let cfg := configuration tower trunc hStar
  let path := (cfg.stage j h).labels.path p.1
  let pair := (cfg.pairCoord h u.letterCoord p).val
  have hshared : componentRow J jStar level pair 5 =
      (packedSharedCode u.letterCoord path.sharedPositions p.2).val := by
    change pair % componentSharedRadix J jStar level = _
    rw [(canonicalComponentPair_split u tower trunc hStar h p).2, shared_word_code_eq_digits]
    exact TwoBuild.listCode_binaryDigits_of_lt (packedSharedCode u.letterCoord path.sharedPositions p.2).isLt
  have hm : componentRow J jStar level pair 1 = (depirLevelBounds J jStar level).alphabetLog :=
    (alphabet_bits_eq J jStar level).symm
  change [finsetPositionMask path.sharedPositions, componentRow J jStar level pair 5, lagrangeWidth j,
    componentRow J jStar level pair 1, geomBase, truncationBlocks j jStar * lagrangeWidth jStar] = _
  rw [finset_position_mask_eq_record_position_mask, hshared, hm]
  rfl

end DesignPIR.Lib.TreeMain
