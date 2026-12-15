import DesignPIR.Defs.MaskedTreeWithGenerators
import DesignPIR.Sanity.CommonPreprocessing
import DesignPIR.Sanity.LagrangeFields

/-! # Leaf addresses and zero padding in the common stored string -/

namespace DesignPIR.Sanity

open Finset

/-- The inherited letter of a child node is the constant word of the root letter. -/
example (diamond : F2) (i : Fin (lagrangeWidth 1)) :
    (MaskedTreeLetters.inherited 1 (.node () .nil (.node () .nil .nil)) diamond).2.2.1 i =
      diamond := rfl

/-- The all-zero letters below the root, with the root's letter zero, are the all-zero letters
of the whole tree. -/
example (jStar : ℕ) (T : ServerTree) :
    MaskedTreeLetters.withRoot jStar (0 : F2) T
        ((MaskedTreeLetters.inherited jStar T (0 : F2)).below jStar T) =
      MaskedTreeLetters.inherited jStar T 0 := by
  cases T <;> rfl

/-- The two children of a node may use different padding letters. -/
example : ∃ letters : MaskedTreeLetters.Below 1
      (.node () (.node () .nil .nil) (.node () .nil .nil)) F2,
    letters.1.1 ≠ letters.2.1 :=
  ⟨(((fun _ => 0), (), ()), ((fun _ => 1), (), ())),
    fun h => zero_ne_one (congrFun h ⟨0, by decide⟩)⟩

/-- The letters that give both children of each internal node the same letter, the one
`MaskedTreePadding` records at that node. -/
def sharedLetters (jStar : ℕ) :
    (T : ServerTree) → {Alphabet : Type} → Alphabet → MaskedTreePadding jStar T Alphabet →
      MaskedTreeLetters jStar T Alphabet
  | .nil, _, _, _ => ()
  | .node _ left right, _, diamond, padding =>
      (diamond, sharedLetters jStar left padding.1 padding.2.1,
        sharedLetters jStar right padding.1 padding.2.2)

/-- With one letter shared by the two children of each node and the summary coordinates in the
powers of the chosen generator of `E_jStar`, the masked tree with a letter for each node is
`followsMaskedTreeWith`. -/
theorem followsMaskedTreeWith_iff_shared {DB : Type} [Finite DB]
    (choices : LagrangeFieldChoices) (nodes : ℕ → NodeChoice) (jStar : ℕ)
    (order : (j : ℕ) → TruncationBlockOrder j jStar)
    (stages : (j : ℕ) → Option (DepirStageDataWith choices (nodes j) j jStar (order j)))
    (T : ServerTree) :
    ∀ (j e : ℕ) {Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
      [Fintype I] [Fintype O] {D : ℕ} {servers : Fin T.numLeaves → DepirStoredServer DB}
      (task : PolynomialSelectorTask DB Alphabet X I O D) (diamond : Alphabet)
      (padding : MaskedTreePadding jStar T Alphabet)
      (leaf : (S : Fin 1 → DepirStoredServer DB) → DepirSubtreeExecution S X O → Prop)
      (run : DepirSubtreeExecution servers X O),
      followsMaskedTreeWith choices nodes jStar order stages T j e task diamond padding leaf run ↔
        followsMaskedTreeWithLetters choices nodes jStar order (choices.stageBasis jStar) stages
          T j e task (sharedLetters jStar T diamond padding) leaf run := by
  induction T with
  | nil => intros; rfl
  | node x left right ihl ihr =>
    intros
    simp only [followsMaskedTreeWith, followsMaskedTreeWithLetters, sharedLetters, ihl, ihr,
      summaryLayoutIn_stageBasis]

/-- The same holds for the scheme with a common stored string, when the root's letter is zero. -/
theorem FollowsMaskedTreeWith_iff_shared {n s : ℕ} (P : CommonPreprocessedPIRScheme n s)
    (choices : LagrangeFieldChoices) (nodes : ℕ → NodeChoice) (T : ServerTree)
    (leaves : Fin s ≃ Fin T.numLeaves) (J jStar : ℕ)
    (order : (j : ℕ) → TruncationBlockOrder j jStar) (padding : MaskedTreePadding jStar T F2)
    (L : LeafTableLayout n s) (h : P.dlen = L.storageLength) :
    P.FollowsMaskedTreeWith choices nodes T leaves J jStar order 0 padding L h ↔
      P.FollowsMaskedTreeWithLetters choices nodes T leaves J jStar order
        (choices.stageBasis jStar) ((sharedLetters jStar T 0 padding).below jStar T) L h := by
  have hroot : MaskedTreeLetters.withRoot jStar 0 T
      ((sharedLetters jStar T 0 padding).below jStar T) = sharedLetters jStar T 0 padding := by
    cases T <;> rfl
  simp only [CommonPreprocessedPIRScheme.FollowsMaskedTreeWith,
    CommonPreprocessedPIRScheme.FollowsMaskedTreeWithLetters, hroot, followsMaskedTreeWith_iff_shared]

/-- Constant words inherited from one letter are shared by the two children of each node. -/
theorem sharedLetters_inherited (jStar : ℕ) (T : ServerTree) {Alphabet : Type}
    (diamond : Alphabet) :
    sharedLetters jStar T diamond (MaskedTreePadding.inherited jStar T diamond) =
      MaskedTreeLetters.inherited jStar T diamond := by
  induction T generalizing Alphabet with
  | nil => rfl
  | node x left right ihl ihr =>
    simp only [sharedLetters, MaskedTreePadding.inherited, ihl, ihr]
    rfl

/-- The canonical fields and identity block order recover the canonical stage construction. -/
example {nodes : NodeChoice} {j jStar : ℕ}
    (stage : DepirStageDataWith LagrangeFieldChoices.canonical nodes j jStar
      (fun _ _ => Equiv.refl _)) : stage.data.HasConstruction (stageProjection j) := by
  obtain ⟨trace, hvalid, -, hmatches⟩ := stage.construction
  exact ⟨trace, (truncationConstructionValidWith_canonical trace).mp hvalid,
    (truncationMatchesDataWith_canonical trace stage.data (stageProjection j)).mp hmatches⟩

/-- Reading a leaf address from the concatenation gives the leaf's tabulated bit. -/
theorem readLeafAddress {n s : ℕ} {P : CommonPreprocessedPIRScheme n s}
    {L : LeafTableLayout n s} {h : P.dlen = L.storageLength}
    (stored : ∀ db, P.prep db = L.concatenate db ∘ Fin.cast h)
    (b : Fin s) (db : Bits n) (i : Fin (L.length b)) :
    P.prep db (Fin.cast h.symm (L.address b i)) = L.table b db i := by
  rw [stored db]
  simpa only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
    using concatenate_at_address L db b i

/-- A local set of possibly nonzero bits gives a set of the same size in the common string. -/
theorem transportLeafSupport {n s : ℕ} {P : CommonPreprocessedPIRScheme n s}
    {L : LeafTableLayout n s} {h : P.dlen = L.storageLength}
    (stored : ∀ db, P.prep db = L.concatenate db ∘ Fin.cast h)
    (b : Fin s) (S : Finset (Fin (L.length b))) (bound : ℕ) (hcard : S.card ≤ bound)
    (hzero : ∀ db i, i ∉ S → L.table b db i = 0) : P.LeafSupportBound L h b bound := by
  classical
  let address := fun i : Fin (L.length b) => Fin.cast h.symm (L.address b i)
  have hinj : Function.Injective address := by
    intro i k hik
    have haddr : L.address b i = L.address b k := Fin.cast_injective h.symm hik
    have hpair : (⟨b, i⟩ : Σ b, Fin (L.length b)) = ⟨b, k⟩ :=
      finSigmaFinEquiv.injective haddr
    exact eq_of_heq (Sigma.mk.inj_iff.mp hpair).2
  refine ⟨S.image address, image_subset_image (subset_univ S), ?_, ?_⟩
  · simpa only [card_image_of_injective _ hinj] using hcard
  · intro db i hi
    rw [readLeafAddress stored]
    exact hzero db i fun hin => hi (mem_image_of_mem address hin)

/-- The leaf read predicate gives physical addresses in the single stored string. -/
example {n s : ℕ} {P : CommonPreprocessedPIRScheme n s} {L : LeafTableLayout n s}
    {h : P.dlen = L.storageLength} {b : Fin s} {p g : ℕ}
    (reads : P.ReadsLeafWithXor L h b p g) :
    ∃ (address : Bits (P.qlen b) → Fin p → Fin P.dlen) (C : XorCircuit p g (P.alen b)),
      (∀ query i, ∃ k : Fin (L.length b), address query i = Fin.cast h.symm (L.address b k)) ∧
      ∀ db query, P.toPIRScheme.answer b db query = C.eval (fun i => P.prep db (address query i)) := by
  obtain ⟨address, C, hreads⟩ := reads
  exact ⟨fun q i => Fin.cast h.symm (L.address b (address q i)), C,
    fun q i => ⟨address q i, rfl⟩, hreads⟩

example (b : Fin 2) : sharedBitScheme.LeafSupportBound bitLeafLayout rfl b 1 :=
  transportLeafSupport (fun _ => rfl) b univ 1 (by simp [bitLeafLayout]) (by simp)

/-- A leaf whose table can store a one needs a nonempty support. -/
example : ¬ sharedBitScheme.LeafSupportBound bitLeafLayout rfl 0 0 := by
  classical
  rintro ⟨S, -, hsize, hzero⟩
  have hS : S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hsize)
  have hbit := hzero (fun _ => 1) 0 (by simp [hS])
  change bitLeafLayout.concatenate (fun _ => 1) (bitLeafLayout.address 0 0) = 0 at hbit
  rw [concatenate_at_address] at hbit
  exact one_ne_zero hbit

end DesignPIR.Sanity
