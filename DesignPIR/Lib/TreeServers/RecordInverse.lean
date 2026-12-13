import DesignPIR.Lib.TreeServers.RegionAssignments
import DesignPIR.Lib.TreeServers.DirectRecords
import DesignPIR.Lib.TreeServers.RegionRecord
import DesignPIR.Lib.TreeServers.SharedEncoding
import DesignPIR.Lib.TreeMain.RecordInversion
import DesignPIR.Lib.RamKit.PackedUpdate
import DesignPIR.Lib.TwoClient.Stage

/-! Invert one masked-tree record transition and check padding and overlap. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM Finset RamKit

/-- Membership in the pair list is exactly a terminal slot or a selected shared position. -/
theorem mem_region_assignments {positions : ℕ → ℕ} {terminal mask shared m count width : ℕ}
    {pair : ℕ × ℕ} :
    pair ∈ regionAssignments positions terminal mask shared m count width ↔
      (∃ i < count, (positions i, recordDigit terminal m i) = pair) ∨
      (∃ p < width, mask.testBit p = true ∧
        (p, recordDigit shared m (sharedRank mask p)) = pair) := by
  simp only [regionAssignments, terminalAssignments, sharedAssignments, List.mem_append,
    List.mem_map, List.mem_range, List.mem_filter, and_assoc]

private theorem region_assignments_getD_mem {pairs : List (ℕ × ℕ)} {i : ℕ} (hi : i < pairs.length) :
    pairs.getD i (0, 0) ∈ pairs := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

private theorem region_assignments_forall_getD_iff (pairs : List (ℕ × ℕ)) (P : ℕ × ℕ → Prop) :
    (∀ i < pairs.length, P (pairs.getD i (0, 0))) ↔ ∀ p ∈ pairs, P p := by
  constructor
  · intro h p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    simpa only [List.getD_eq_getElem _ _ hi] using h i hi
  · exact fun h i hi => h _ (region_assignments_getD_mem hi)

private theorem terminal_slot_val {d w : ℕ} (ν : Fin d) (i : Fin w) :
    (finProdFinEquiv (ν, i)).val = ν.val * w + i.val := by
  change i.val + w * ν.val = ν.val * w + i.val
  ac_rfl

/-- Geometry in terminal-major order and the path cover ensure that assigning every pair
produces exactly one parent letter per position. -/
theorem region_assignments_cover {j jStar m terminal shared : ℕ}
    (path : TruncationPath j jStar) (hpath : path.Valid) (positions : ℕ → ℕ)
    (hgeom : ∀ (ν : Fin (truncationBlocks j jStar)) (i : Fin (lagrangeWidth jStar)),
      positions (ν.val * lagrangeWidth jStar + i.val) = (path.terminalEmbedding ν i).val) :
    let count := truncationBlocks j jStar * lagrangeWidth jStar
    let width := lagrangeWidth j
    let pairs := regionAssignments positions terminal (recordPositionMask path.sharedPositions) shared m count width
    (∀ i < pairs.length, (pairs.getD i (0, 0)).1 < width) ∧
    (∀ i < pairs.length, (pairs.getD i (0, 0)).2 < 2 ^ m) ∧
    (∀ p : Fin width, ∃ i, i < pairs.length ∧ (pairs.getD i (0, 0)).1 = p.val) := by
  let count := truncationBlocks j jStar * lagrangeWidth jStar
  let mask := recordPositionMask path.sharedPositions
  let pairs := regionAssignments positions terminal mask shared m count (lagrangeWidth j)
  have hterm (ν : Fin (truncationBlocks j jStar)) (i : Fin (lagrangeWidth jStar)) :
      ν.val * lagrangeWidth jStar + i.val < count := by
    simpa only [terminal_slot_val] using (finProdFinEquiv (ν, i)).isLt
  have hpos (i : ℕ) (hi : i < count) : positions i < lagrangeWidth j := by
    let p : Fin count := ⟨i, hi⟩
    obtain ⟨⟨v, k⟩, he⟩ := finProdFinEquiv.surjective p
    have he' : v.val * lagrangeWidth jStar + k.val = i := by
      have hh := congrArg Fin.val he
      change k.val + lagrangeWidth jStar * v.val = i at hh
      rw [Nat.mul_comm, Nat.add_comm] at hh
      exact hh
    rw [← he', hgeom]
    exact (path.terminalEmbedding v k).isLt
  change (∀ i < pairs.length, (pairs.getD i (0, 0)).1 < lagrangeWidth j) ∧
    (∀ i < pairs.length, (pairs.getD i (0, 0)).2 < 2 ^ m) ∧ _
  refine ⟨?_, ?_, ?_⟩
  · apply (region_assignments_forall_getD_iff pairs (fun p => p.1 < lagrangeWidth j)).2
    intro pair hp
    rcases mem_region_assignments.1 hp with ⟨i, hi, rfl⟩ | ⟨p, hp', -, rfl⟩
    · exact hpos i hi
    · exact hp'
  · apply (region_assignments_forall_getD_iff pairs (fun p => p.2 < 2 ^ m)).2
    intro pair hp
    rcases mem_region_assignments.1 hp with ⟨i, -, rfl⟩ | ⟨p, -, -, rfl⟩ <;> exact record_digit_lt ..
  · intro p
    have hp : p ∈ path.sharedPositions ∪ univ.biUnion path.terminalBlock := by
      rw [hpath.cover]
      exact mem_univ _
    have hex : ∃ a, (p.val, a) ∈ pairs := by
      rcases mem_union.1 hp with hs | ht
      · refine ⟨recordDigit shared m (sharedRank mask p.val), mem_region_assignments.2 (Or.inr ?_)⟩
        exact ⟨p.val, p.isLt, (record_position_mask_testBit _ _).2 hs, rfl⟩
      · obtain ⟨ν, -, hν⟩ := mem_biUnion.1 ht
        obtain ⟨i, -, rfl⟩ := mem_map.1 hν
        refine ⟨recordDigit terminal m (ν.val * lagrangeWidth jStar + i.val),
          mem_region_assignments.2 (Or.inl ?_)⟩
        exact ⟨_, hterm ν i, congrArg (fun k => (k, _)) (hgeom ν i)⟩
    obtain ⟨a, ha⟩ := hex
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 ha
    exact ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi, he]⟩

private def flattenTerminal {Alphabet : Type} {d jStar : ℕ}
    (σ : Fin d → Fin (lagrangeWidth jStar) → Alphabet) : Fin (d * lagrangeWidth jStar) → Alphabet :=
  fun i => let (ν, p) := finProdFinEquiv.symm i; σ ν p

private theorem flat_terminal_code {Alphabet : Type} {d jStar m : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m)) (σ : Fin d → Fin (lagrangeWidth jStar) → Alphabet) :
    (recordCode letter (flattenTerminal σ)).val =
      (recordCode (TreeBuild.childLetterCoord letter) σ).val := by
  let w := lagrangeWidth jStar
  let z := flattenTerminal σ
  have hg (ν : Fin d) (p : Fin w) :
      id (ν.val * w + p.val) = (finProdFinEquiv (ν, p)).val := by
    change ν.val * w + p.val = p.val + w * ν.val
    ac_rfl
  have ht := project_record_eq_terminal_words letter z (fun ν p => finProdFinEquiv (ν, p)) id hg
  have hproj : projectRecord (recordCode letter z).val m id (d * w) = (recordCode letter z).val :=
    project_record_eq_record_code letter z id id (fun _ => rfl)
  have hs : (fun ν p => z (finProdFinEquiv (ν, p))) = σ := by
    funext ν p
    simp [z, flattenTerminal]
  rwa [hproj, hs] at ht

/-- The machine's high-field check is exactly the diamond condition on padding positions. -/
theorem record_code_padding_iff {Alphabet : Type} {m d w : ℕ} (letter : Alphabet ≃ Fin (2 ^ m))
    (diamond : Alphabet) (hzero : (letter diamond).val = 0) (hd : d ≤ w) (z : Fin w → Alphabet) :
    (recordCode letter z).val >>> (m * d) = 0 ↔ ∀ p : Fin w, d ≤ p.val → z p = diamond := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff, or_iff_right (Nat.two_pow_pos _).ne']
  constructor
  · intro hz p hp
    have hlt : (recordCode letter z).val < (2 ^ m) ^ p.val := by
      rw [← pow_mul]
      exact hz.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hp))
    have hv : recordDigit (recordCode letter z).val m p.val = 0 := by
      rw [record_digit_eq_div_mod, Nat.div_eq_of_lt hlt, Nat.zero_mod]
    rw [record_digit_code, ← hzero] at hv
    exact letter.injective (Fin.ext hv)
  · intro hz
    let a : Fin d → Alphabet := fun p => z (Fin.castLE hd p)
    have hz' : z = fun p : Fin w => if h : p.val < d then a ⟨p.val, h⟩ else diamond := by
      funext p
      by_cases hp : p.val < d
      · rw [dite_eq_left hp]
        rfl
      · rw [dite_eq_right hp]
        exact hz p (Nat.le_of_not_gt hp)
    have he := record_code_pad letter diamond hzero a hd
    rw [← hz'] at he
    rw [he]
    exact (recordCode letter a).isLt

/-- Extracting the numeric field at a terminal-major slot recovers its alphabet letter. -/
theorem record_digit_terminal_code {Alphabet : Type} {d jStar m : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m)) (σ : Fin d → Fin (lagrangeWidth jStar) → Alphabet)
    (ν : Fin d) (i : Fin (lagrangeWidth jStar)) :
    recordDigit (recordCode (TreeBuild.childLetterCoord letter) σ).val m
      (ν.val * lagrangeWidth jStar + i.val) = (letter (σ ν i)).val := by
  rw [← flat_terminal_code letter σ, ← terminal_slot_val, record_digit_code]
  simp [flattenTerminal]

/-- The emitted pairs match a parent record exactly when the supplied terminal and shared
words are its restrictions. -/
theorem region_assignments_match_iff {Alphabet : Type} {j jStar m : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m)) (path : TruncationPath j jStar) (positions : ℕ → ℕ)
    (hgeom : ∀ (ν : Fin (truncationBlocks j jStar)) (i : Fin (lagrangeWidth jStar)),
      positions (ν.val * lagrangeWidth jStar + i.val) = (path.terminalEmbedding ν i).val)
    (γ : path.sharedPositions → Alphabet)
    (σ : Fin (truncationBlocks j jStar) → Fin (lagrangeWidth jStar) → Alphabet)
    (z : Fin (lagrangeWidth j) → Alphabet) :
    let mask := recordPositionMask path.sharedPositions
    let shared := (packedSharedCode letter path.sharedPositions γ).val
    let terminal := (recordCode (TreeBuild.childLetterCoord letter) σ).val
    let count := truncationBlocks j jStar * lagrangeWidth jStar
    let pairs := regionAssignments positions terminal mask shared m count (lagrangeWidth j)
    (∀ i < pairs.length,
      recordDigit (recordCode letter z).val m (pairs.getD i (0, 0)).1 = (pairs.getD i (0, 0)).2) ↔
      (fun p : path.sharedPositions => z p) = γ ∧ terminalRecord path z = σ := by
  dsimp only
  let mask := recordPositionMask path.sharedPositions
  let shared := (packedSharedCode letter path.sharedPositions γ).val
  let terminal := (recordCode (TreeBuild.childLetterCoord letter) σ).val
  let count := truncationBlocks j jStar * lagrangeWidth jStar
  let pairs := regionAssignments positions terminal mask shared m count (lagrangeWidth j)
  let code := (recordCode letter z).val
  change (∀ i < pairs.length, recordDigit code m (pairs.getD i (0, 0)).1 = (pairs.getD i (0, 0)).2) ↔ _
  rw [show (∀ i < pairs.length, recordDigit code m (pairs.getD i (0, 0)).1 = (pairs.getD i (0, 0)).2) ↔
      ∀ p ∈ pairs, recordDigit code m p.1 = p.2 from region_assignments_forall_getD_iff pairs (fun p => recordDigit code m p.1 = p.2)]
  constructor
  · intro h
    constructor
    · apply (record_shared_matches_code_iff letter path.sharedPositions γ z).1
      intro p hp hsel
      exact h _ (mem_region_assignments.2 (Or.inr ⟨p, hp, hsel, rfl⟩))
    · funext ν i
      let k := ν.val * lagrangeWidth jStar + i.val
      have hk : k < count := by
        simpa only [k, terminal_slot_val] using (finProdFinEquiv (ν, i)).isLt
      have hT := h (positions k, recordDigit terminal m k)
        (mem_region_assignments.2 (Or.inl ⟨k, hk, rfl⟩))
      change recordDigit (recordCode letter z).val m (positions k) =
        recordDigit (recordCode (TreeBuild.childLetterCoord letter) σ).val m k at hT
      rw [show positions k = _ from hgeom ν i, record_digit_code] at hT
      rw [show k = ν.val * lagrangeWidth jStar + i.val from rfl, record_digit_terminal_code] at hT
      exact letter.injective (Fin.ext hT)
  · rintro ⟨hshared, hterminal⟩ p hp
    rcases mem_region_assignments.1 hp with ⟨k, hk, rfl⟩ | ⟨p, hp', hsel, rfl⟩
    · let a : Fin count := ⟨k, hk⟩
      obtain ⟨⟨ν, i⟩, he⟩ := finProdFinEquiv.surjective a
      have he' : k = ν.val * lagrangeWidth jStar + i.val := by
        simpa only [terminal_slot_val, a] using (congrArg Fin.val he).symm
      change recordDigit (recordCode letter z).val m (positions k) =
        recordDigit (recordCode (TreeBuild.childLetterCoord letter) σ).val m k
      rw [he', hgeom, record_digit_code, record_digit_terminal_code]
      exact congrArg (fun a => (letter a).val) (congrFun (congrFun hterminal ν) i)
    · exact (record_shared_matches_code_iff letter path.sharedPositions γ z).2 hshared p hp' hsel

/-- The record assembler returns the same parent as the pure recovery operation. -/
theorem assembled_region_recovers_parent {Alphabet : Type} [DecidableEq Alphabet]
    {j jStar m recordBase flag : ℕ} {before after : ℕ → ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m)) (diamond : Alphabet)
    (path : TruncationPath j jStar) (hpath : path.Valid) (positions : ℕ → ℕ)
    (hgeom : ∀ (ν : Fin (truncationBlocks j jStar)) (i : Fin (lagrangeWidth jStar)),
      positions (ν.val * lagrangeWidth jStar + i.val) = (path.terminalEmbedding ν i).val)
    (γ : path.sharedPositions → Alphabet)
    (σ : Fin (truncationBlocks j jStar) → Fin (lagrangeWidth jStar) → Alphabet)
    (z : Fin (lagrangeWidth j) → Alphabet)
    (hresult :
      let pairs := regionAssignments positions
        (recordCode (TreeBuild.childLetterCoord letter) σ).val (recordPositionMask path.sharedPositions)
        (packedSharedCode letter path.sharedPositions γ).val m (truncationBlocks j jStar * lagrangeWidth jStar)
          (lagrangeWidth j)
      RegionRecordResult recordBase pairs.length (2 ^ m) (lagrangeWidth j)
        (fun i => (pairs.getD i (0, 0)).1) (fun i => (pairs.getD i (0, 0)).2) before after flag) :
    TreeMain.recoverParentWord diamond path γ σ = some z ↔
      flag = 1 ∧ ∀ p : Fin (lagrangeWidth j), after (recordBase + p.val) = (letter (z p)).val := by
  let pairs := regionAssignments positions
    (recordCode (TreeBuild.childLetterCoord letter) σ).val (recordPositionMask path.sharedPositions)
    (packedSharedCode letter path.sharedPositions γ).val m (truncationBlocks j jStar * lagrangeWidth jStar)
      (lagrangeWidth j)
  change RegionRecordResult recordBase pairs.length _ _
    (fun i => (pairs.getD i (0, 0)).1) (fun i => (pairs.getD i (0, 0)).2) before after flag at hresult
  obtain ⟨hpos, _, hcover⟩ := region_assignments_cover path hpath positions hgeom
    (terminal := (recordCode (TreeBuild.childLetterCoord letter) σ).val)
    (shared := (packedSharedCode letter path.sharedPositions γ).val)
  have hm := region_assignments_match_iff letter path positions hgeom γ σ z
  dsimp only at hm
  rw [TreeMain.recoverParentWord_eq_some_iff diamond hpath, ← hm]
  change (∀ i < pairs.length,
    recordDigit (recordCode letter z).val m (pairs.getD i (0, 0)).1 = (pairs.getD i (0, 0)).2) ↔ _
  constructor
  · intro h
    have hflag : flag = 1 := hresult.consistent.2 (fun i hi k hk he =>
      (h i hi).symm.trans ((congrArg (recordDigit (recordCode letter z).val m) he).trans (h k hk)))
    refine ⟨hflag, fun p => ?_⟩
    obtain ⟨i, hi, hp⟩ := hcover p
    have hread := hresult.assigned hflag i hi
    change after (recordBase + (pairs.getD i (0, 0)).1) = (pairs.getD i (0, 0)).2 at hread
    rw [hp] at hread
    have he := h i hi
    rw [hp, record_digit_code] at he
    exact hread.trans he.symm
  · rintro ⟨hf, hread⟩ i hi
    let p : Fin (lagrangeWidth j) := ⟨(pairs.getD i (0, 0)).1, hpos i hi⟩
    change recordDigit (recordCode letter z).val m p.val = _
    rw [record_digit_code, ← hread p]
    exact hresult.assigned hf i hi

private def inverseFillBody : Code Basis.standard 6 :=
  .seq (.op (.bin .add 5 0 3)) <|
  .seq (.op (.store 5 2)) <|
       (.op (.bin .add 3 3 4))

private def inverseFillCode : Code Basis.standard 6 :=
  .seq (.op (.const 3 0)) <|
  .seq (.op (.const 4 1)) <|
       (.loop (.lt 3 1) inverseFillBody)

private structure InverseFillState (base width value : ℕ) (origin : Data 6) (i : ℕ) (x : Data 6) : Prop where
  baseReg : x.regs 0 = base
  widthReg : x.regs 1 = width
  valueReg : x.regs 2 = value
  cursor : x.regs 3 = i
  one : x.regs 4 = 1
  filled : ∀ p < i, x.mem (base + p) = value
  frame : ∀ a, a < base ∨ base + i ≤ a → x.mem a = origin.mem a

private theorem inverse_fill_body_exec {W base width value i : ℕ} {origin x : Data 6}
    (hx : InverseFillState base width value origin i x) (hi : i < width)
    (hend : Fits W (base + width)) :
    ∃ y, ExecWithin W inverseFillBody x y 3 ∧ InverseFillState base width value origin (i + 1) y := by
  have haddr : Fits W (base + i) := hend.of_le (Nat.add_le_add_left hi.le _)
  have hnext : Fits W (i + 1) := hend.of_le (by omega)
  obtain ⟨y, hy, hstate⟩ : ∃ y, Exec W inverseFillBody x y 3 ∧
      InverseFillState base width value origin (i + 1) y := by
    unfold inverseFillBody
    wram_exec (disch := assumption) [hx.baseReg, hx.cursor, hx.one, hx.valueReg]
    refine ⟨hx.baseReg, hx.widthReg, hx.valueReg, rfl, hx.one, ?_, ?_⟩
    · intro p hp
      change Function.update x.mem (base + i) value (base + p) = value
      by_cases he : p = i
      · subst p
        rw [Function.update_self]
      · rw [Function.update_of_ne (by omega)]
        exact hx.filled p (by omega)
    · intro a ha
      change Function.update x.mem (base + i) value a = origin.mem a
      rw [Function.update_of_ne (by omega)]
      exact hx.frame a (by omega)
  exact ⟨y, hy.within, hstate⟩

private theorem inverse_fill_code_exec {W base width value : ℕ} {x : Data 6} (hW : 0 < W)
    (hbase : x.regs 0 = base) (hwidth : x.regs 1 = width) (hv : x.regs 2 = value)
    (hend : Fits W (base + width)) :
    ∃ y, ExecWithin W inverseFillCode x y (5 * width + 4) ∧
      (∀ p < width, y.mem (base + p) = value) ∧
      (∀ a, a < base ∨ base + width ≤ a → y.mem a = x.mem a) := by
  let a := x.set 3 0
  let b := a.set 4 1
  have ha : ExecWithin W (.op (.const 3 0) : Code Basis.standard 6) x a 1 :=
    ExecWithin.const (fits_zero W)
  have hb : ExecWithin W (.op (.const 4 1) : Code Basis.standard 6) a b 1 :=
    ExecWithin.const (fits_one hW.ne')
  have hI : InverseFillState base width value x 0 b := by
    refine ⟨hbase, hwidth, hv, rfl, rfl, ?_, fun _ _ => rfl⟩
    exact fun _ hh => (Nat.not_lt_zero _ hh).elim
  obtain ⟨y, hy, hyI, _⟩ := ExecWithin.loop_count (index := 3) (limit := 1)
    (body := inverseFillBody) (T := 3) (InverseFillState base width value x)
    (fun _ h => h.widthReg) (fun _ h hi => by
      obtain ⟨u, hu, huI⟩ := inverse_fill_body_exec h hi hend
      exact ⟨u, hu, huI, huI.cursor⟩)
    (x := b) (by rw [hI.cursor]; exact Nat.zero_le _) (by rw [hI.cursor]; exact hI)
  rw [hI.cursor, Nat.sub_zero] at hy
  exact ⟨y, (ha.seq (hb.seq hy)).mono (by omega), hyI.filled, hyI.frame⟩

/-- Numeric packed code of the parent letters stored one per scratch word. -/
def packedRecordWords (mem : ℕ → ℕ) (base m count : ℕ) : ℕ :=
  ∑ i ∈ range count, mem (base + i) * 2 ^ (m * i)

private theorem packed_record_words_lt {mem : ℕ → ℕ} {base m count : ℕ}
    (h : ∀ i < count, mem (base + i) < 2 ^ m) :
    packedRecordWords mem base m count < 2 ^ (m * count) := by
  induction count with
  | zero => simp [packedRecordWords]
  | succ i ih =>
    simp only [packedRecordWords, sum_range_succ]
    have ha := h i (Nat.lt_succ_self _)
    have hb := ih (fun j hj => h j (hj.trans (Nat.lt_succ_self _)))
    calc
      _ < 2 ^ (m * i) + mem (base + i) * 2 ^ (m * i) := Nat.add_lt_add_right hb _
      _ = (mem (base + i) + 1) * 2 ^ (m * i) := by ring
      _ ≤ 2 ^ m * 2 ^ (m * i) := Nat.mul_le_mul_right _ ha
      _ = _ := by rw [Nat.mul_succ, pow_add, Nat.mul_comm]

/-- Packing a memory row of encoded letters gives the numerical code of the record. -/
theorem packed_record_words_eq_record_code {Alphabet : Type} {w m base : ℕ} {mem : ℕ → ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m)) (z : Fin w → Alphabet)
    (h : ∀ p : Fin w, mem (base + p.val) = (letter (z p)).val) :
    packedRecordWords mem base m w = (recordCode letter z).val := by
  unfold packedRecordWords
  rw [record_code_val, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => by rw [h i]

private def inversePackBody : Code Basis.standard 9 :=
  .seq (.op (.bin .add 6 0 4)) <|
  .seq (.op (.load 8 6)) <|
  .seq (.op (.bin .mul 7 2 4)) <|
  .seq (.op (.bin .shiftLeft 8 8 7)) <|
  .seq (.op (.bin .add 3 3 8)) <|
       (.op (.bin .add 4 4 5))

private def inversePackCode : Code Basis.standard 9 :=
  .seq (.op (.const 3 0)) <|
  .seq (.op (.const 4 0)) <|
  .seq (.op (.const 5 1)) <|
       (.loop (.lt 4 1) inversePackBody)

private structure InversePackState (base width m : ℕ) (origin : Data 9) (i : ℕ) (x : Data 9) : Prop where
  baseReg : x.regs 0 = base
  widthReg : x.regs 1 = width
  letterBits : x.regs 2 = m
  result : x.regs 3 = packedRecordWords origin.mem base m i
  cursor : x.regs 4 = i
  one : x.regs 5 = 1
  mem : x.mem = origin.mem

private theorem inverse_pack_body_exec {W base width m i : ℕ} {origin x : Data 9}
    (hx : InversePackState base width m origin i x) (hi : i < width)
    (hend : Fits W (base + width)) (hm : m * width ≤ W)
    (hdigits : ∀ j < width, origin.mem (base + j) < 2 ^ m) :
    ∃ y, ExecWithin W inversePackBody x y 6 ∧ InversePackState base width m origin (i + 1) y := by
  have haddr : Fits W (base + i) := hend.of_le (Nat.add_le_add_left hi.le _)
  have hnext : Fits W (i + 1) := hend.of_le (by omega)
  have hsh : Fits W (m * i) := (show Fits W W from Nat.lt_two_pow_self).of_le
    ((Nat.mul_le_mul_left _ hi.le).trans hm)
  have hpos : m * (i + 1) ≤ W := (Nat.mul_le_mul_left _ hi).trans hm
  have hsumFit : Fits W (packedRecordWords origin.mem base m (i + 1)) :=
    (packed_record_words_lt (fun j hj => hdigits j (hj.trans_le hi))).trans_le
      (Nat.pow_le_pow_right (by decide) hpos)
  have hsum : packedRecordWords origin.mem base m i + (origin.mem (base + i) <<< (m * i)) =
      packedRecordWords origin.mem base m (i + 1) := by simp [packedRecordWords, sum_range_succ, Nat.shiftLeft_eq]
  have hproduct : Fits W (origin.mem (base + i) <<< (m * i)) := hsumFit.of_le (by omega)
  have hsumFit' : Fits W (packedRecordWords origin.mem base m i + (origin.mem (base + i) <<< (m * i))) :=
    hsum ▸ hsumFit
  obtain ⟨y, hy, hI⟩ : ∃ y, Exec W inversePackBody x y 6 ∧
      InversePackState base width m origin (i + 1) y := by
    unfold inversePackBody
    wram_exec (disch := assumption) [hx.baseReg, hx.letterBits, hx.result, hx.cursor, hx.one, hx.mem]
    exact ⟨hx.baseReg, hx.widthReg, hx.letterBits, hsum, rfl, hx.one, hx.mem⟩
  exact ⟨y, hy.within, hI⟩

private theorem inverse_pack_code_exec {W base width m : ℕ} {x : Data 9} (hW : 0 < W)
    (hbase : x.regs 0 = base) (hwidth : x.regs 1 = width) (hmReg : x.regs 2 = m)
    (hend : Fits W (base + width)) (hm : m * width ≤ W)
    (hdigits : ∀ j < width, x.mem (base + j) < 2 ^ m) :
    ∃ y, ExecWithin W inversePackCode x y (8 * width + 5) ∧
      y.regs 3 = packedRecordWords x.mem base m width ∧ y.mem = x.mem := by
  let a := x.set 3 0
  let b := a.set 4 0
  let c := b.set 5 1
  have ha : ExecWithin W (.op (.const 3 0) : Code Basis.standard 9) x a 1 :=
    ExecWithin.const (fits_zero W)
  have hb : ExecWithin W (.op (.const 4 0) : Code Basis.standard 9) a b 1 :=
    ExecWithin.const (fits_zero W)
  have hc : ExecWithin W (.op (.const 5 1) : Code Basis.standard 9) b c 1 :=
    ExecWithin.const (fits_one hW.ne')
  have hI : InversePackState base width m x 0 c :=
    ⟨hbase, hwidth, hmReg, by simp [packedRecordWords, c, b, a, Data.set], rfl, rfl, rfl⟩
  obtain ⟨y, hy, hyI, _⟩ := ExecWithin.loop_count (index := 4) (limit := 1)
    (body := inversePackBody) (T := 6) (InversePackState base width m x)
    (fun _ h => h.widthReg) (fun _ h hi => by
      obtain ⟨u, hu, huI⟩ := inverse_pack_body_exec h hi hend hm hdigits
      exact ⟨u, hu, huI, huI.cursor⟩)
    (x := c) (by rw [hI.cursor]; exact Nat.zero_le _) (by rw [hI.cursor]; exact hI)
  rw [hI.cursor, Nat.sub_zero] at hy
  exact ⟨y, (ha.seq (hb.seq (hc.seq hy))).mono (by omega), hyI.result, hyI.mem⟩

private def inverseAssignBank : Fin 18 → Fin 32 := Fin.castAdd 14
private def inverseFillBank : Fin 6 → Fin 32 := ![18, 3, 21, 25, 26, 27]
private def inverseAssembleBank : Fin 11 → Fin 32 := ![0, 18, 8, 21, 19, 9, 10, 11, 12, 13, 14]
private def inversePackBank : Fin 9 → Fin 32 := ![18, 3, 4, 20, 25, 26, 27, 28, 29]

private def inversePaddingCode : Code Basis.standard 32 :=
  .seq (.op (.const 23 0)) <|
  .seq (.op (.bin .mul 24 4 2)) <|
       (.op (.bin .shiftRight 24 5 24))

private def inverseSentinelCode : Code Basis.standard 32 :=
  .seq (.op (.const 22 1)) (.op (.bin .shiftLeft 21 22 4))

private def inverseRecordValidCode : Code Basis.standard 32 :=
  .seq (regionAssignmentsCode.rename inverseAssignBank) <|
  .seq inverseSentinelCode <|
  .seq (inverseFillCode.rename inverseFillBank) <|
  .seq (assembleRegionRecordCode inverseAssembleBank) <|
       .branch (.eq 19 22) (inversePackCode.rename inversePackBank) (.op (.const 20 0))

private def inverseRejectCode : Code Basis.standard 32 :=
  .seq (.op (.const 19 0)) (.op (.const 20 0))

/-- Follow one ancestor backwards. Slots 0–7 are the assignment inputs, slot 18 is the
sentinel record scratch base, and slots 19 and 20 return the validity bit and packed parent. -/
def recordInverseCode : Code Basis.standard 32 :=
  .seq inversePaddingCode (.branch (.eq 24 23) inverseRecordValidCode inverseRejectCode)

/-- The geometric positions and packed words are supplied by the decoder, which retains its
memory outside the disjoint pair and parent-record buffers. -/
structure RecordInverseCall (W pairBase recordBase geom count width m child mask shared : ℕ)
    (positions : ℕ → ℕ) (x : Data 32) : Prop where
  assignments : RegionAssignmentsCall W pairBase geom count width m child mask shared positions
    (x.comap inverseAssignBank)
  recordBase_reg : x.regs 18 = recordBase
  record_end_fits : Fits W (recordBase + width)
  disjoint : pairBase + 2 * (count + width) ≤ recordBase ∨ recordBase + width ≤ pairBase
  position_lt : let pairs := regionAssignments positions child mask shared m count width
    ∀ i < pairs.length, (pairs.getD i (0, 0)).1 < width
  letter_lt : let pairs := regionAssignments positions child mask shared m count width
    ∀ i < pairs.length, (pairs.getD i (0, 0)).2 < 2 ^ m
  cover : let pairs := regionAssignments positions child mask shared m count width
    ∀ p : Fin width, ∃ i, i < pairs.length ∧ (pairs.getD i (0, 0)).1 = p.val

/-- Observable validity, packed code and memory frame after the inverse transition. -/
structure RecordInverseResult (pairBase recordBase count width m child : ℕ)
    (pairs : List (ℕ × ℕ)) (x y : Data 32) : Prop where
  flagBit : y.regs 19 = 0 ∨ y.regs 19 = 1
  valid : y.regs 19 = 1 ↔ child >>> (m * count) = 0 ∧
    RegionPairsAgree (fun i => (pairs.getD i (0, 0)).1) (fun i => (pairs.getD i (0, 0)).2) pairs.length
  packed : y.regs 19 = 1 → y.regs 20 = packedRecordWords y.mem recordBase m width
  rejected : y.regs 19 = 0 → y.regs 20 = 0
  assembled : child >>> (m * count) = 0 → ∃ before,
    RegionRecordResult recordBase pairs.length (2 ^ m) width
      (fun i => (pairs.getD i (0, 0)).1) (fun i => (pairs.getD i (0, 0)).2) before y.mem (y.regs 19)
  frame : ∀ a, (a < pairBase ∨ pairBase + 2 * pairs.length ≤ a) →
    (a < recordBase ∨ recordBase + width ≤ a) → y.mem a = x.mem a

private theorem inverse_padding_code_exec {W count m child : ℕ} {x : Data 32}
    (hc : x.regs 2 = count) (hm : x.regs 4 = m) (hchild : x.regs 5 = child)
    (hChildFit : Fits W child) (hwidth : m * count ≤ W) :
    ∃ y, ExecWithin W inversePaddingCode x y 3 ∧
      y.regs 23 = 0 ∧ y.regs 24 = child >>> (m * count) ∧ y.mem = x.mem := by
  have hz := fits_zero W
  have hshift : Fits W (m * count) := (show Fits W W from Nat.lt_two_pow_self).of_le hwidth
  have hval := hChildFit.of_le (Nat.shiftRight_le child (m * count))
  obtain ⟨y, hy, hd⟩ : ∃ y, Exec W inversePaddingCode x y 3 ∧
      y.regs 23 = 0 ∧ y.regs 24 = child >>> (m * count) ∧ y.mem = x.mem := by
    unfold inversePaddingCode
    wram_exec (disch := assumption) [hc, hm, hchild]
    exact ⟨rfl, rfl, rfl⟩
  exact ⟨y, hy.within, hd⟩

private theorem inverse_sentinel_code_exec {W m : ℕ} {x : Data 32} (hm : x.regs 4 = m)
    (hFit : Fits W (2 ^ m)) :
    ∃ y, ExecWithin W inverseSentinelCode x y 2 ∧ y.regs 21 = 2 ^ m ∧ y.regs 22 = 1 ∧ y.mem = x.mem := by
  have hone := hFit.of_le Nat.one_le_two_pow
  obtain ⟨y, hy, hd⟩ : ∃ y, Exec W inverseSentinelCode x y 2 ∧
      y.regs 21 = 2 ^ m ∧ y.regs 22 = 1 ∧ y.mem = x.mem := by
    unfold inverseSentinelCode
    wram_exec (disch := assumption) [hm, Nat.shiftLeft_eq, one_mul]
    exact ⟨rfl, rfl, rfl⟩
  exact ⟨y, hy.within, hd⟩

private theorem inverse_reject_code_exec {W : ℕ} {x : Data 32} :
    ∃ y, ExecWithin W inverseRejectCode x y 2 ∧ y.regs 19 = 0 ∧ y.regs 20 = 0 ∧ y.mem = x.mem := by
  let a := x.set 19 0
  let y := a.set 20 0
  have ha : ExecWithin W (.op (.const 19 0) : Code Basis.standard 32) x a 1 :=
    ExecWithin.const (fits_zero W)
  have hy : ExecWithin W (.op (.const 20 0) : Code Basis.standard 32) a y 1 :=
    ExecWithin.const (fits_zero W)
  exact ⟨y, ha.seq hy, rfl, rfl, rfl⟩

set_option maxHeartbeats 900000 in
private theorem inverse_record_valid_code_exec {W pairBase recordBase geom count width m child mask shared : ℕ}
    {positions : ℕ → ℕ} {x : Data 32} (hW : 0 < W)
    (call : RecordInverseCall W pairBase recordBase geom count width m child mask shared positions x)
    (hpad : child >>> (m * count) = 0) :
    let pairs := regionAssignments positions child mask shared m count width
    ∃ y, ExecWithin W inverseRecordValidCode x y
      (regionAssignmentsTime count width + 2 + (5 * width + 4) + (15 * pairs.length + 5) + (8 * width + 7)) ∧
      RecordInverseResult pairBase recordBase count width m child pairs x y := by
  let pairs := regionAssignments positions child mask shared m count width
  have hlen : pairs.length ≤ count + width := by
    change (regionAssignments positions child mask shared m count width).length ≤ _
    simpa [regionAssignments] using shared_rank_le mask width
  obtain ⟨a, ha, ⟨haCount, haMem, haInputs⟩, haFrame⟩ := ExecWithin.rename_post
    (Fin.castAdd_injective 18 14) (region_assignments_code_execWithin call.assignments)
  have ha4 : a.regs 4 = m := (haInputs 4).trans call.assignments.letterBits_reg
  have ha3 : a.regs 3 = width := (haInputs 3).trans call.assignments.width_reg
  have ha0 : a.regs 0 = pairBase := (haInputs 0).trans call.assignments.pairBase_reg
  have ha18 : a.regs 18 = recordBase := (haFrame 18 (by decide)).trans call.recordBase_reg
  obtain ⟨b, hb, hbQ, hbOne, hbMem⟩ := inverse_sentinel_code_exec ha4 call.assignments.digit_fits
  have hb18 : b.regs 18 = recordBase := (hb.regs_eq (by decide)).trans ha18
  have hb3 : b.regs 3 = width := (hb.regs_eq (by decide)).trans ha3
  have hb4 : b.regs 4 = m := (hb.regs_eq (by decide)).trans ha4
  have hb0 : b.regs 0 = pairBase := (hb.regs_eq (by decide)).trans ha0
  have hb8 : b.regs 8 = pairs.length := (hb.regs_eq (by decide)).trans haCount
  have hfill : ∃ y, ExecWithin W inverseFillCode (b.comap inverseFillBank) y (5 * width + 4) ∧
      (∀ p < width, y.mem (recordBase + p) = 2 ^ m) ∧
      (∀ a, a < recordBase ∨ recordBase + width ≤ a → y.mem a = b.mem a) :=
    inverse_fill_code_exec hW hb18 hb3 hbQ call.record_end_fits
  obtain ⟨c, hc, ⟨hcSentinel, hcMem⟩, hcFrame⟩ := ExecWithin.rename_post
    (show inverseFillBank.Injective by decide) hfill
  change ∀ a, a < recordBase ∨ recordBase + width ≤ a → c.mem a = b.mem a at hcMem
  have hc18 : c.regs 18 = recordBase := (hc.regs_eq (by decide)).trans hb18
  have hc0 : c.regs 0 = pairBase := (hcFrame 0 (by decide)).trans hb0
  have hc8 : c.regs 8 = pairs.length := (hcFrame 8 (by decide)).trans hb8
  have hcQ : c.regs 21 = 2 ^ m := (hc.regs_eq (by decide)).trans hbQ
  have hsep (i : ℕ) (hi : i < pairs.length) :
      (pairBase + 2 * i < recordBase ∨ recordBase + width ≤ pairBase + 2 * i) ∧
      (pairBase + 2 * i + 1 < recordBase ∨ recordBase + width ≤ pairBase + 2 * i + 1) := by
    have hdis := call.disjoint
    omega
  have hbounds : RegionRecordBounds W (c.regs (inverseAssembleBank 0)) (c.regs (inverseAssembleBank 1))
      (c.regs (inverseAssembleBank 2)) (c.regs (inverseAssembleBank 3)) width
      (fun i => (pairs.getD i (0, 0)).1) (fun i => (pairs.getD i (0, 0)).2) c.mem := by
    change RegionRecordBounds W (c.regs 0) (c.regs 18) (c.regs 8) (c.regs 21) width _ _ c.mem
    rw [hc0, hc18, hc8, hcQ]
    refine ⟨call.assignments.pair_fits.of_le (by omega), ?_, ?_, call.position_lt,
      call.letter_lt, ?_, ?_, hcSentinel, hsep⟩
    · intro i hi
      exact call.assignments.pair_fits.of_le (by omega)
    · intro p hp
      exact call.record_end_fits.of_le (Nat.add_le_add_left hp.le _)
    · intro i hi
      rw [hcMem _ (hsep i hi).1, hbMem]
      exact haMem.position i hi
    · intro i hi
      rw [hcMem _ (hsep i hi).2, hbMem]
      exact haMem.letter i hi
  obtain ⟨d, hd, hdAsm, _, hdFrame⟩ := assembleRegionRecordCode_execWithin inverseAssembleBank
    (by decide) hW hbounds
  change ExecWithin W _ _ _ (15 * c.regs 8 + 5) at hd
  rw [hc8] at hd
  change RegionRecordResult (c.regs 18) (c.regs 8) (c.regs 21) width _ _ c.mem d.mem (d.regs 19) at hdAsm
  rw [hc18, hc8, hcQ] at hdAsm
  have hdOne : d.regs 22 = 1 := (hdFrame 22 (by decide)).trans ((hcFrame 22 (by decide)).trans hbOne)
  have hd18 : d.regs 18 = recordBase := (hd.regs_eq (by decide)).trans hc18
  have hd3 : d.regs 3 = width := (hdFrame 3 (by decide)).trans ((hc.regs_eq (by decide)).trans hb3)
  have hd4 : d.regs 4 = m := (hdFrame 4 (by decide)).trans ((hcFrame 4 (by decide)).trans hb4)
  let finish : Code Basis.standard 32 :=
    .branch (.eq 19 22) (inversePackCode.rename inversePackBank) (.op (.const 20 0))
  obtain ⟨y, hy, hyFlag, hyData, hyZero, hyMem⟩ : ∃ y,
      ExecWithin W finish d y (8 * width + 7) ∧
      y.regs 19 = d.regs 19 ∧ (y.regs 19 = 1 → y.regs 20 = packedRecordWords d.mem recordBase m width) ∧
      (y.regs 19 = 0 → y.regs 20 = 0) ∧ y.mem = d.mem := by
    by_cases hdFlag : d.regs 19 = 1
    · have hdDigits (p : ℕ) (hp : p < width) : d.mem (recordBase + p) < 2 ^ m := by
        obtain ⟨i, hi, he⟩ := call.cover ⟨p, hp⟩
        change (pairs.getD i (0, 0)).1 = p at he
        rw [← he, hdAsm.assigned hdFlag i hi]
        exact call.letter_lt i hi
      have hwidth : m * width ≤ W :=
        (Nat.mul_le_mul_left m (le_max_right count width)).trans call.assignments.total_bits
      have hp : ∃ y, ExecWithin W inversePackCode (d.comap inversePackBank) y (8 * width + 5) ∧
          y.regs 3 = packedRecordWords d.mem recordBase m width ∧ y.mem = d.mem :=
        inverse_pack_code_exec hW hd18 hd3 hd4 call.record_end_fits hwidth hdDigits
      obtain ⟨y, hy, ⟨hyValue, hyMem⟩, hyFrame⟩ := ExecWithin.rename_post
        (show inversePackBank.Injective by decide) hp
      have hcond : (Cond.eq 19 22).Holds d := by simp [Cond.holds_eq, hdOne, hdFlag]
      have hyFlag := hyFrame 19 (by decide)
      refine ⟨y, (hy.branch_pos hcond).mono (by omega), hyFlag, fun _ => hyValue, ?_, hyMem⟩
      intro hz
      omega
    · have hz := hdAsm.flagBit.resolve_right hdFlag
      have hcond : ¬ (Cond.eq 19 22).Holds d := by simp [Cond.holds_eq, hdOne, hdFlag]
      let y := d.set 20 0
      have hy : ExecWithin W (.op (.const 20 0) : Code Basis.standard 32) d y 1 :=
        ExecWithin.const (fits_zero W)
      have hyFlag : y.regs 19 = d.regs 19 := rfl
      refine ⟨y, (hy.branch_neg hcond).mono (by omega), hyFlag, ?_, fun _ => rfl, rfl⟩
      intro hh
      omega
  refine ⟨y, ?_, ?_⟩
  · change ExecWithin W inverseRecordValidCode x y
      (regionAssignmentsTime count width + 2 + (5 * width + 4) + (15 * pairs.length + 5) + (8 * width + 7))
    exact (ha.seq (hb.seq (hc.seq (hd.seq hy)))).mono (by omega)
  refine ⟨hyFlag ▸ hdAsm.flagBit, ?_, ?_, hyZero, ?_, ?_⟩
  · rw [hyFlag, hdAsm.consistent, and_iff_right hpad]
  · intro h
    simpa only [hyMem] using hyData h
  · intro _
    refine ⟨c.mem, ?_⟩
    simpa only [hyMem, hyFlag] using hdAsm
  · intro p hp hr
    exact (congrFun hyMem p).trans ((hdAsm.wordsOutside p hr).trans
      ((hcMem p hr).trans ((congrFun hbMem p).trans (haMem.frame p hp))))

/-- At most linear work in the logical terminal count and current parent width. -/
def recordInverseTime (count width : ℕ) : ℕ := 30 * count + 50 * width + 40

/-- Reject nonzero high padding, otherwise invert the checked assignments and pack their
parent record. The caller supplies the decoded geometry row and valid pair placement. -/
theorem record_inverse_code_execWithin {W pairBase recordBase geom count width m child mask shared : ℕ}
    {positions : ℕ → ℕ} {x : Data 32} (hW : 0 < W)
    (call : RecordInverseCall W pairBase recordBase geom count width m child mask shared positions x) :
    let pairs := regionAssignments positions child mask shared m count width
    ∃ y, ExecWithin W recordInverseCode x y (recordInverseTime count width) ∧
      RecordInverseResult pairBase recordBase count width m child pairs x y := by
  let pairs := regionAssignments positions child mask shared m count width
  have hlen : pairs.length ≤ count + width := by
    change (regionAssignments positions child mask shared m count width).length ≤ _
    simpa [regionAssignments] using shared_rank_le mask width
  have hwidth : m * count ≤ W :=
    (Nat.mul_le_mul_left m (le_max_left count width)).trans call.assignments.total_bits
  obtain ⟨a, ha, haZero, haHigh, haMem⟩ := inverse_padding_code_exec
    call.assignments.count_reg call.assignments.letterBits_reg call.assignments.terminal_reg
    call.assignments.terminal_fits hwidth
  by_cases hpad : child >>> (m * count) = 0
  · have hcond : (Cond.eq 24 23).Holds a := by simp [Cond.holds_eq, haZero, haHigh, hpad]
    have hcall : RecordInverseCall W pairBase recordBase geom count width m child mask shared positions a := by
      refine ⟨?_, (ha.regs_eq (by decide)).trans call.recordBase_reg, call.record_end_fits,
        call.disjoint, call.position_lt, call.letter_lt, call.cover⟩
      have hgeometry := call.assignments
      refine ⟨(ha.regs_eq (by decide)).trans hgeometry.pairBase_reg,
        (ha.regs_eq (by decide)).trans hgeometry.geom_reg,
        (ha.regs_eq (by decide)).trans hgeometry.count_reg,
        (ha.regs_eq (by decide)).trans hgeometry.width_reg,
        (ha.regs_eq (by decide)).trans hgeometry.letterBits_reg,
        (ha.regs_eq (by decide)).trans hgeometry.terminal_reg,
        (ha.regs_eq (by decide)).trans hgeometry.mask_reg,
        (ha.regs_eq (by decide)).trans hgeometry.shared_reg, ?_,
        hgeometry.geom_fits, hgeometry.pair_fits, hgeometry.terminal_fits,
        hgeometry.mask_fits, hgeometry.shared_fits, hgeometry.digit_fits, hgeometry.total_bits,
        hgeometry.disjoint⟩
      intro j hj
      change a.mem _ = _
      rw [haMem]
      exact hgeometry.geometry j hj
    obtain ⟨y, hy, hpost⟩ := inverse_record_valid_code_exec hW hcall hpad
    refine ⟨y, (ha.seq (hy.branch_pos hcond)).mono ?_, ?_⟩
    · unfold regionAssignmentsTime recordInverseTime
      dsimp only [pairs] at hlen
      omega
    · exact ⟨hpost.flagBit, hpost.valid, hpost.packed, hpost.rejected, hpost.assembled,
        fun p hp hr => (hpost.frame p hp hr).trans (congrFun haMem p)⟩
  · have hcond : ¬ (Cond.eq 24 23).Holds a := by simp [Cond.holds_eq, haZero, haHigh, hpad]
    obtain ⟨y, hy, hyFlag, hyResult, hyMem⟩ := inverse_reject_code_exec (W := W) (x := a)
    refine ⟨y, (ha.seq (hy.branch_neg hcond)).mono ?_, ?_⟩
    · unfold recordInverseTime
      omega
    · refine ⟨Or.inl hyFlag, ?_, ?_, fun _ => hyResult, ?_, ?_⟩
      · simp [hyFlag, hpad]
      · simp [hyFlag]
      · exact fun h => (hpad h).elim
      · exact fun p _ _ => congrFun (hyMem.trans haMem) p

/-- For a terminal word without extra fields, the machine returns precisely the code of
the parent recovered by the pure inverse. -/
theorem record_inverse_result_terminal {Alphabet : Type} [DecidableEq Alphabet]
    {j jStar m pairBase recordBase : ℕ} {x y : Data 32}
    (letter : Alphabet ≃ Fin (2 ^ m)) (diamond : Alphabet)
    (path : TruncationPath j jStar) (hpath : path.Valid) (positions : ℕ → ℕ)
    (hgeom : ∀ (ν : Fin (truncationBlocks j jStar)) (i : Fin (lagrangeWidth jStar)),
      positions (ν.val * lagrangeWidth jStar + i.val) = (path.terminalEmbedding ν i).val)
    (γ : path.sharedPositions → Alphabet)
    (σ : Fin (truncationBlocks j jStar) → Fin (lagrangeWidth jStar) → Alphabet)
    (hresult :
      let count := truncationBlocks j jStar * lagrangeWidth jStar
      let child := (recordCode (TreeBuild.childLetterCoord letter) σ).val
      let pairs := regionAssignments positions child (recordPositionMask path.sharedPositions)
        (packedSharedCode letter path.sharedPositions γ).val m count (lagrangeWidth j)
      RecordInverseResult pairBase recordBase count (lagrangeWidth j) m child pairs x y) :
    (TreeMain.recoverParentWord diamond path γ σ).map (fun z => (recordCode letter z).val) =
      if y.regs 19 = 1 then some (y.regs 20) else none := by
  let child := (recordCode (TreeBuild.childLetterCoord letter) σ).val
  let shared := (packedSharedCode letter path.sharedPositions γ).val
  let count := truncationBlocks j jStar * lagrangeWidth jStar
  have hpad : child >>> (m * count) = 0 := by
    have hlt := (recordCode (TreeBuild.childLetterCoord letter) σ).isLt
    have he : m * lagrangeWidth jStar * truncationBlocks j jStar = m * count := by
      dsimp [count]
      ring
    change child < 2 ^ (m * lagrangeWidth jStar * truncationBlocks j jStar) at hlt
    rw [he] at hlt
    exact (Nat.shiftRight_eq_div_pow ..).trans (Nat.div_eq_of_lt hlt)
  obtain ⟨before, hasm⟩ := hresult.assembled hpad
  by_cases hflag : y.regs 19 = 1
  · obtain ⟨_, hletter, hcover⟩ := region_assignments_cover path hpath positions hgeom
      (terminal := child) (shared := shared) (m := m)
    have hread (p : Fin (lagrangeWidth j)) : y.mem (recordBase + p.val) < 2 ^ m := by
      obtain ⟨i, hi, hp⟩ := hcover p
      rw [← hp, hasm.assigned hflag i hi]
      exact hletter i hi
    let z : Fin (lagrangeWidth j) → Alphabet := fun p => letter.symm ⟨y.mem (recordBase + p.val), hread p⟩
    have hword (p : Fin (lagrangeWidth j)) : y.mem (recordBase + p.val) = (letter (z p)).val := by
      simp [z]
    have hz := (assembled_region_recovers_parent letter diamond path hpath positions hgeom γ σ z hasm).2
      ⟨hflag, hword⟩
    rw [hz, ite_eq_left hflag, hresult.packed hflag, packed_record_words_eq_record_code letter z hword]
    rfl
  · rw [ite_eq_right hflag]
    cases he : TreeMain.recoverParentWord diamond path γ σ with
    | none => rfl
    | some z =>
      have hz := (assembled_region_recovers_parent letter diamond path hpath positions hgeom γ σ z hasm).1 he
      exact (hflag hz.1).elim

/-- The numeric inverse on a padded child returns the canonical recovered parent code.
Geometry is an exact premise on the decoded row and no machine-dependent width occurs in the test. -/
theorem record_inverse_result_padded {Alphabet : Type} [DecidableEq Alphabet]
    {j jStar m pairBase recordBase w : ℕ} {x y : Data 32}
    (letter : Alphabet ≃ Fin (2 ^ m)) (diamond : Alphabet) (hzero : (letter diamond).val = 0)
    (path : TruncationPath j jStar) (hpath : path.Valid) (positions : ℕ → ℕ)
    (hgeom : ∀ (ν : Fin (truncationBlocks j jStar)) (i : Fin (lagrangeWidth jStar)),
      positions (ν.val * lagrangeWidth jStar + i.val) = (path.terminalEmbedding ν i).val)
    (γ : path.sharedPositions → Alphabet) (childWord : Fin w → Fin (lagrangeWidth jStar) → Alphabet)
    (hd : truncationBlocks j jStar ≤ w)
    (hresult :
      let count := truncationBlocks j jStar * lagrangeWidth jStar
      let child := (recordCode (TreeBuild.childLetterCoord letter) childWord).val
      let pairs := regionAssignments positions child (recordPositionMask path.sharedPositions)
        (packedSharedCode letter path.sharedPositions γ).val m count (lagrangeWidth j)
      RecordInverseResult pairBase recordBase count (lagrangeWidth j) m child pairs x y) :
    (if ∀ p : Fin w, truncationBlocks j jStar ≤ p.val → childWord p = fun _ => diamond then
      (TreeMain.recoverParentWord diamond path γ (fun p => childWord (Fin.castLE hd p))).map
        (fun z => (recordCode letter z).val)
    else none) = if y.regs 19 = 1 then some (y.regs 20) else none := by
  let d := truncationBlocks j jStar
  let childLetter := TreeBuild.childLetterCoord (jStar := jStar) letter
  let blank : Fin (lagrangeWidth jStar) → Alphabet := fun _ => diamond
  have hblank : (childLetter blank).val = 0 := by
    rw [show childLetter = TreeBuild.childLetterCoord letter from rfl, TreeBuild.childLetterCoord_val]
    simp [blank, hzero]
  have hshift : m * (d * lagrangeWidth jStar) = (m * lagrangeWidth jStar) * d := by ring
  have he := record_code_padding_iff childLetter blank hblank hd childWord
  by_cases hpad : ∀ p : Fin w, d ≤ p.val → childWord p = blank
  · rw [ite_eq_left hpad]
    let σ : Fin d → Fin (lagrangeWidth jStar) → Alphabet := fun p => childWord (Fin.castLE hd p)
    have hpadWord : childWord = fun p : Fin w => if h : p.val < d then σ ⟨p.val, h⟩ else blank := by
      funext p
      by_cases hp : p.val < d
      · rw [dite_eq_left hp]
        rfl
      · rw [dite_eq_right hp]
        exact hpad p (Nat.le_of_not_gt hp)
    have hcode := record_code_pad childLetter blank hblank σ hd
    rw [← hpadWord] at hcode
    dsimp only at hresult
    change RecordInverseResult pairBase recordBase (d * lagrangeWidth jStar) (lagrangeWidth j) m
      (recordCode childLetter childWord).val _ x y at hresult
    rw [hcode] at hresult
    exact record_inverse_result_terminal letter diamond path hpath positions hgeom γ σ hresult
  · rw [ite_eq_right hpad]
    have hf : y.regs 19 ≠ 1 := by
      intro hov
      have hvalid := (hresult.valid.1 hov).1
      change (recordCode childLetter childWord).val >>> (m * (d * lagrangeWidth jStar)) = 0 at hvalid
      rw [hshift] at hvalid
      exact hpad (he.1 hvalid)
    rw [ite_eq_right hf]

open Classical in
/-- Undo the padded child word, returning the parent if all coordinates agree. -/
noncomputable def recoverPaddedParent {Alphabet : Type} {j jStar : ℕ} (diamond : Alphabet)
    (labels : TruncationLabels j jStar) (p : TabulationPair Alphabet labels)
    (hwidth : truncationBlocks j jStar ≤ lagrangeWidth (j - jStar))
    (z : Fin (lagrangeWidth (j - jStar)) → Fin (lagrangeWidth jStar) → Alphabet) :
    Option (Fin (lagrangeWidth j) → Alphabet) :=
  if ∀ i : Fin (lagrangeWidth (j - jStar)), truncationBlocks j jStar ≤ i.val → z i = fun _ => diamond then
    TreeMain.recoverParentWord diamond (labels.path p.1) p.2 (fun i => z (Fin.castLE hwidth i))
  else none

private theorem region_blocks_le_child_width (j jStar : ℕ) :
    truncationBlocks j jStar ≤ lagrangeWidth (j - jStar) := by
  have hp := Nat.two_pow_pos (j - jStar)
  simp only [truncationBlocks, lagrangeWidth, pow_succ]
  omega

open Classical in
/-- A parent survives inversion exactly when the forward component step yields this word. -/
theorem recover_padded_parent_eq_some_iff {Alphabet : Type} {j jStar : ℕ} (diamond : Alphabet)
    (labels : TruncationLabels j jStar) (p : TabulationPair Alphabet labels)
    (hpath : (labels.path p.1).Valid)
    (hwidth : truncationBlocks j jStar ≤ lagrangeWidth (j - jStar))
    (z : Fin (lagrangeWidth (j - jStar)) → Fin (lagrangeWidth jStar) → Alphabet)
    (v : Fin (lagrangeWidth j) → Alphabet) :
    recoverPaddedParent diamond labels p hwidth z = some v ↔
      (fun i : (labels.path p.1).sharedPositions => v i) = p.2 ∧
        TreeMain.componentChildWord diamond labels p.1 v = z := by
  unfold recoverPaddedParent
  constructor
  · intro h
    split at h
    · rename_i hpad
      obtain ⟨hshared, hterminal⟩ := (TreeMain.recoverParentWord_eq_some_iff diamond hpath _ _ _).1 h
      refine ⟨hshared, ?_⟩
      funext i
      unfold TreeMain.componentChildWord
      split
      · rename_i hi
        exact congrFun hterminal ⟨i.val, hi⟩
      · rename_i hi
        exact (hpad i (Nat.le_of_not_gt hi)).symm
    · contradiction
  · rintro ⟨hshared, rfl⟩
    have hpad (i : Fin (lagrangeWidth (j - jStar))) (hi : truncationBlocks j jStar ≤ i.val) :
        TreeMain.componentChildWord diamond labels p.1 v i = fun _ => diamond := by
      unfold TreeMain.componentChildWord
      exact dite_eq_right (Nat.not_lt_of_ge hi)
    rw [ite_eq_left hpad, TreeMain.recoverParentWord_eq_some_iff diamond hpath]
    refine ⟨hshared, ?_⟩
    funext i
    change v ∘ (labels.path p.1).terminalEmbedding i =
      TreeMain.componentChildWord diamond labels p.1 v (Fin.castLE hwidth i)
    unfold TreeMain.componentChildWord
    have hi : (Fin.castLE hwidth i).val < truncationBlocks j jStar := i.isLt
    rw [dite_eq_left hi]
    have hindex : (⟨(Fin.castLE hwidth i).val, hi⟩ : Fin (truncationBlocks j jStar)) = i := Fin.ext rfl
    rw [hindex]

/-- The root embedding carried by a component path. -/
def inversePathRootRecord {n J jStar : ℕ} :
    {j e : ℕ} → {Alphabet X I O : Type} → {D : ℕ} →
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} → {diamond : Alphabet} →
    TreeArrayPath n J jStar j e task diamond → (Fin n ↪ Bits (lagrangeWidth J))
  | _, _, _, _, _, _, _, _, _, .root record _ _ => record
  | _, _, _, _, _, _, _, _, _,
      @TreeArrayPath.child _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ parent _ _ _ _ _ _ =>
    inversePathRootRecord parent

open Classical in
/-- Recover a root record by following the selected component backwards. -/
noncomputable def recoverRootRecord {n J jStar : ℕ} :
    {j e : ℕ} → {Alphabet X I O : Type} → {D : ℕ} →
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} → {diamond : Alphabet} →
    TreeArrayPath n J jStar j e task diamond → I → (Fin (lagrangeWidth j) → Alphabet) →
      Option (Bits (lagrangeWidth J))
  | _, _, _, _, _, _, _, _, _, .root _ _ _, _, z => some z
  | _, _, _, _, _, _, _, _, _,
      @TreeArrayPath.child _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ diamond parent _ stage _ _ _ _, κ, z =>
    (recoverPaddedParent diamond stage.labels κ.2 (region_blocks_le_child_width _ _) z).bind
      (recoverRootRecord parent κ.1)

open Classical in
/-- The reverse path returns an original record exactly when forwarding that record
through the same selected component yields the supplied child word. -/
theorem recover_root_record_eq_some_iff {n J jStar j e : ℕ} {Alphabet X I O : Type}
    {D : ℕ} {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) (κ : I) (z : Fin (lagrangeWidth j) → Alphabet)
    (i : Fin n) :
    recoverRootRecord path κ z = some (inversePathRootRecord path i) ↔ componentRecordAt path κ i = some z := by
  induction path with
  | root record _ _ => simp [recoverRootRecord, inversePathRootRecord, componentRecordAt, eq_comm]
  | child parent _ stage _ _ _ _ ih =>
    rw [recoverRootRecord, inversePathRootRecord, componentRecordAt]
    simp only [Bind.bind, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨v, hv, he⟩
      refine ⟨v, (ih κ.1 v).1 he, ?_⟩
      obtain ⟨hm, hchild⟩ := (recover_padded_parent_eq_some_iff _ _ κ.2
        (stage.valid.labels_valid.path_valid κ.2.1) _ _ _).1 hv
      rwa [ite_eq_left hm, Option.some.injEq]
    · rintro ⟨v, hv, he⟩
      have hc : (fun p : (stage.labels.path κ.2.1).sharedPositions => v p) = κ.2.2 := by
        by_contra h
        rw [ite_eq_right h] at he
        contradiction
      rw [ite_eq_left hc, Option.some.injEq] at he
      refine ⟨v, ?_, (ih κ.1 v).2 hv⟩
      exact (recover_padded_parent_eq_some_iff _ _ κ.2
        (stage.valid.labels_valid.path_valid κ.2.1) _ _ _).2 ⟨hc, he⟩

private theorem padding_positions_iff {A : Type} {d w : ℕ} (hd : d ≤ w) (blank : A)
    (z : Fin w → A) :
    (∀ p : Fin (w - d), z (Fin.cast (Nat.add_sub_of_le hd) (Fin.natAdd d p)) = blank) ↔
      ∀ p : Fin w, d ≤ p.val → z p = blank := by
  constructor
  · intro h p hp
    let i : Fin (w - d) := ⟨p.val - d, by have := p.isLt; omega⟩
    have hi : Fin.cast (Nat.add_sub_of_le hd) (Fin.natAdd d i) = p := by
      apply Fin.ext
      change d + (p.val - d) = p.val
      omega
    exact hi ▸ h i
  · intro h p
    apply h
    change d ≤ d + p.val
    omega

open Classical in
/-- The pure backward traversal with one root lookup is the padded array lookup. -/
theorem padded_array_lookup_eq_recover_root {n J jStar j e : ℕ} {Alphabet X I O : Type}
    {D : ℕ} {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) (hD : D ≤ lagrangeWidth j)
    (db : Bits n) (κ : I) (z : Fin (lagrangeWidth j) → Alphabet) :
    TreeMain.paddedArrayLookup path hD db κ z =
      ((recoverRootRecord path κ z).map (TreeMain.readRootWord db)).getD 0 := by
  induction path with
  | root => rfl
  | @child j e Alphabet X I O _ _ _ _ _ D task diamond parent hParent stage _ _ _ _ ih =>
    rw [TreeMain.paddedArrayLookup, recoverRootRecord, recoverPaddedParent]
    unfold padArray
    by_cases hp : ∀ p : Fin (lagrangeWidth (j - jStar) - truncationBlocks j jStar),
        z (Fin.cast (Nat.add_sub_of_le hD) (Fin.natAdd (truncationBlocks j jStar) p)) = fun _ => diamond
    · rw [ite_eq_left hp, ite_eq_left ((padding_positions_iff hD _ z).1 hp)]
      let recovered := TreeMain.recoverParentWord diamond (stage.labels.path κ.2.1) κ.2.2
        (fun i => z (Fin.castLE hD i))
      change (recovered.map (TreeMain.paddedArrayLookup parent hParent db κ.1)).getD 0 =
        ((recovered.bind (recoverRootRecord parent κ.1)).map (TreeMain.readRootWord db)).getD 0
      cases recovered with
      | none => rfl
      | some v => exact ih hParent κ.1 v
    · rw [ite_eq_right hp, ite_eq_right (fun h => hp ((padding_positions_iff hD _ z).2 h))]
      rfl

/-- Runtime words for one ancestor, normalized after the decoder has produced its geometry. -/
structure InverseDescriptor where
  sharedMask : ℕ
  sharedWord : ℕ
  recordWidth : ℕ
  letterBits : ℕ
  geometryPositionBase : ℕ
  positionCount : ℕ

/-- The six-word format read at `descriptorBase + 6 * stage`. -/
def InverseDescriptor.words (row : InverseDescriptor) : List ℕ :=
  [row.sharedMask, row.sharedWord, row.recordWidth, row.letterBits, row.geometryPositionBase,
    row.positionCount]

private def inverseStageBank : Fin 32 → Fin 40 := Fin.castAdd 8

private def loadInverseDescriptorCode (i : ℕ) : Code Basis.standard 40 :=
  .seq (.op (.const 38 (6 * i))) <|
  .seq (.op (.bin .add 38 32 38)) <|
  .seq (.op (.load 6 38)) <|
  .seq (.op (.bin .add 38 38 37)) <|
  .seq (.op (.load 7 38)) <|
  .seq (.op (.bin .add 38 38 37)) <|
  .seq (.op (.load 3 38)) <|
  .seq (.op (.bin .add 38 38 37)) <|
  .seq (.op (.load 4 38)) <|
  .seq (.op (.bin .add 38 38 37)) <|
  .seq (.op (.load 1 38)) <|
  .seq (.op (.bin .add 38 38 37)) <|
  .seq (.op (.load 2 38)) <|
  .seq (.op (.copy 0 33)) <|
  .seq (.op (.copy 18 34)) <|
       (.op (.copy 5 20))

/-- One normalized-row stage. Slot 20 holds its input record and becomes the parent record.
Slots 32–34 are the descriptor table, pair scratch and parent scratch addresses. -/
def inverseStageCode (i : ℕ) : Code Basis.standard 40 :=
  .seq (loadInverseDescriptorCode i) (recordInverseCode.rename inverseStageBank)

/-- The normalized geometry descriptor and the live record read by a stage. -/
structure InverseStageLoaded (row : InverseDescriptor) (before after : Data 40) : Prop where
  pairBase : after.regs 0 = before.regs 33
  geomBase : after.regs 1 = row.geometryPositionBase
  count : after.regs 2 = row.positionCount
  width : after.regs 3 = row.recordWidth
  letterBits : after.regs 4 = row.letterBits
  child : after.regs 5 = before.regs 20
  mask : after.regs 6 = row.sharedMask
  shared : after.regs 7 = row.sharedWord
  recordBase : after.regs 18 = before.regs 34
  descriptorBase : after.regs 32 = before.regs 32
  pairScratch : after.regs 33 = before.regs 33
  recordScratch : after.regs 34 = before.regs 34
  one : after.regs 37 = before.regs 37
  mem : after.mem = before.mem

set_option maxHeartbeats 900000 in
private theorem load_inverse_descriptor_exec {W i : ℕ} {x : Data 40} (row : InverseDescriptor)
    (hone : x.regs 37 = 1) (hfit : Fits W (x.regs 32 + 6 * i + 5))
    (hrow : Block.HoldsList (x.regs 32 + 6 * i) row.words x.mem) :
    ∃ y, ExecWithin W (loadInverseDescriptorCode i) x y 16 ∧ InverseStageLoaded row x y := by
  let base := x.regs 32 + 6 * i
  have hrow0 : x.mem base = row.sharedMask := by
    simpa [base, InverseDescriptor.words] using hrow.get 0 (by simp [InverseDescriptor.words])
  have hrow1 : x.mem (base + 1) = row.sharedWord := hrow.get 1 (by simp [InverseDescriptor.words])
  have hrow2 : x.mem (base + 2) = row.recordWidth := hrow.get 2 (by simp [InverseDescriptor.words])
  have hrow3 : x.mem (base + 3) = row.letterBits := hrow.get 3 (by simp [InverseDescriptor.words])
  have hrow4 : x.mem (base + 4) = row.geometryPositionBase := hrow.get 4 (by simp [InverseDescriptor.words])
  have hrow5 : x.mem (base + 5) = row.positionCount := hrow.get 5 (by simp [InverseDescriptor.words])
  have hfitOffset : Fits W (6 * i) := hfit.of_le (by omega)
  have hfitBase : Fits W base := hfit.of_le (by dsimp [base]; omega)
  have hfit1 : Fits W (base + 1) := hfit.of_le (by dsimp [base]; omega)
  have hfit2 : Fits W (base + 2) := hfit.of_le (by dsimp [base]; omega)
  have hfit3 : Fits W (base + 3) := hfit.of_le (by dsimp [base]; omega)
  have hfit4 : Fits W (base + 4) := hfit.of_le (by dsimp [base]; omega)
  change Fits W (base + 5) at hfit
  obtain ⟨y, hy, hdata⟩ : ∃ y, Exec W (loadInverseDescriptorCode i) x y 16 ∧ InverseStageLoaded row x y := by
    unfold loadInverseDescriptorCode
    wram_exec (disch := assumption) [hone]
    constructor <;> wram_simp [hone] <;> assumption
  exact ⟨y, hy.within, hdata⟩

/-- Run one checked descriptor stage. The callback hypothesis here supplies only the
arithmetic and geometry premises of the already fixed machine program. -/
theorem inverse_stage_code_execWithin {W i : ℕ} {x : Data 40} (hW : 0 < W)
    (row : InverseDescriptor) (positions : ℕ → ℕ)
    (hone : x.regs 37 = 1) (hfit : Fits W (x.regs 32 + 6 * i + 5))
    (hrow : Block.HoldsList (x.regs 32 + 6 * i) row.words x.mem)
    (hcall : ∀ a, InverseStageLoaded row x a →
      RecordInverseCall W (x.regs 33) (x.regs 34) row.geometryPositionBase row.positionCount
        row.recordWidth row.letterBits (x.regs 20) row.sharedMask row.sharedWord positions
        (a.comap inverseStageBank)) :
    let pairs := regionAssignments positions (x.regs 20) row.sharedMask row.sharedWord row.letterBits
      row.positionCount row.recordWidth
    ∃ y, ExecWithin W (inverseStageCode i) x y (recordInverseTime row.positionCount row.recordWidth + 16) ∧
      RecordInverseResult (x.regs 33) (x.regs 34) row.positionCount row.recordWidth row.letterBits
        (x.regs 20) pairs (x.comap inverseStageBank) (y.comap inverseStageBank) ∧
      y.regs 32 = x.regs 32 ∧ y.regs 33 = x.regs 33 ∧ y.regs 34 = x.regs 34 ∧ y.regs 37 = x.regs 37 := by
  obtain ⟨a, ha, haLoaded⟩ := load_inverse_descriptor_exec row hone hfit hrow
  obtain ⟨y, hy, hresult, hframe⟩ := ExecWithin.rename_post (Fin.castAdd_injective 32 8)
    (record_inverse_code_execWithin hW (hcall a haLoaded))
  refine ⟨y, (ha.seq hy).mono (by omega), ?_, (hframe 32 (by decide)).trans haLoaded.descriptorBase,
    (hframe 33 (by decide)).trans haLoaded.pairScratch, (hframe 34 (by decide)).trans haLoaded.recordScratch,
    (hframe 37 (by decide)).trans haLoaded.one⟩
  exact ⟨hresult.flagBit, hresult.valid, hresult.packed, hresult.rejected, hresult.assembled,
    fun p hp hr => (hresult.frame p hp hr).trans (congrFun haLoaded.mem p)⟩

private def inversePathNop : Code Basis.standard 40 := .op (.copy 20 20)

/-- Unroll the fixed ancestor count from leaf to root. A rejected record skips every
remaining stage. Slot 37 must hold one, and stages preserve it. -/
def inversePathCode : ℕ → Code Basis.standard 40
  | 0 => inversePathNop
  | i + 1 => .branch (.eq 19 37) (.seq (inverseStageCode i) (inversePathCode i)) inversePathNop

/-- The meaning of the validity bit and packed record slots. -/
def inversePathValue (x : Data 40) : Option ℕ := if x.regs 19 = 1 then some (x.regs 20) else none

/-- Address and word bounds for an already decoded inverse row and its scratch space. -/
structure InverseStageSpace (W i : ℕ) (row : InverseDescriptor) (positions : ℕ → ℕ)
    (x : Data 40) : Prop where
  one : x.regs 37 = 1
  rowFits : Fits W (x.regs 32 + 6 * i + 5)
  rowStored : Block.HoldsList (x.regs 32 + 6 * i) row.words x.mem
  geomStored : ∀ p < row.positionCount, x.mem (row.geometryPositionBase + p) = positions p
  geomFits : Fits W (row.geometryPositionBase + row.positionCount)
  pairFits : Fits W (x.regs 33 + 2 * (row.positionCount + row.recordWidth))
  recordFits : Fits W (x.regs 34 + row.recordWidth)
  digitFits : Fits W (2 ^ row.letterBits)
  wordBits : row.letterBits * max row.positionCount row.recordWidth ≤ W
  geomOutsidePairs : ∀ p < row.positionCount,
    row.geometryPositionBase + p < x.regs 33 ∨
      x.regs 33 + 2 * (row.positionCount + row.recordWidth) ≤ row.geometryPositionBase + p
  buffersDisjoint : x.regs 33 + 2 * (row.positionCount + row.recordWidth) ≤ x.regs 34 ∨
    x.regs 34 + row.recordWidth ≤ x.regs 33

open Classical in
/-- A row for one selected component. The packed child enters in slot 20, and
the resulting optional parent code agrees with the typed padded inverse. -/
theorem inverse_stage_code_exec_padded {Alphabet : Type}
    {W i j jStar m : ℕ} {x : Data 40} (hW : 0 < W) (hm : 0 < m)
    (letter : Alphabet ≃ Fin (2 ^ m)) (diamond : Alphabet) (hzero : (letter diamond).val = 0)
    (labels : TruncationLabels j jStar) (p : TabulationPair Alphabet labels)
    (hpath : (labels.path p.1).Valid)
    (z : Fin (lagrangeWidth (j - jStar)) → Fin (lagrangeWidth jStar) → Alphabet)
    (hchild : x.regs 20 = (recordCode (TreeBuild.childLetterCoord letter) z).val)
    (hchildWidth : m * lagrangeWidth jStar * lagrangeWidth (j - jStar) ≤ W)
    (geomBase : ℕ) (positions : ℕ → ℕ)
    (hgeom : ∀ (ν : Fin (truncationBlocks j jStar)) (k : Fin (lagrangeWidth jStar)),
      positions (ν.val * lagrangeWidth jStar + k.val) = ((labels.path p.1).terminalEmbedding ν k).val)
    (space : InverseStageSpace W i
      ⟨recordPositionMask (labels.path p.1).sharedPositions,
        (packedSharedCode letter (labels.path p.1).sharedPositions p.2).val, lagrangeWidth j, m,
        geomBase, truncationBlocks j jStar * lagrangeWidth jStar⟩ positions x) :
    let count := truncationBlocks j jStar * lagrangeWidth jStar
    let width := lagrangeWidth j
    ∃ y, ExecWithin W (inverseStageCode i) x y (recordInverseTime count width + 16) ∧
      inversePathValue y = (recoverPaddedParent diamond labels p (region_blocks_le_child_width j jStar) z).map
        (fun word => (recordCode letter word).val) ∧
      (∀ a, (a < x.regs 33 ∨ x.regs 33 + 2 * (count + width) ≤ a) →
        (a < x.regs 34 ∨ x.regs 34 + width ≤ a) → y.mem a = x.mem a) ∧
      ∀ q : Fin 40, 32 ≤ q.val → q ≠ 38 → y.regs q = x.regs q := by
  let path := labels.path p.1
  let width := lagrangeWidth j
  let count := truncationBlocks j jStar * lagrangeWidth jStar
  let row : InverseDescriptor := ⟨recordPositionMask path.sharedPositions,
    (packedSharedCode letter path.sharedPositions p.2).val, width, m, geomBase, count⟩
  have hspace : InverseStageSpace W i row positions x := space
  have hwidth : m * width ≤ W :=
    (Nat.mul_le_mul_left m (le_max_right count width)).trans hspace.wordBits
  have hmask : Fits W row.sharedMask :=
    (word_of_bits_lt (ind path.sharedPositions)).trans_le
      (Nat.pow_le_pow_right (by decide) ((Nat.le_mul_of_pos_left _ hm).trans hwidth))
  have hshared : Fits W row.sharedWord :=
    (packedSharedCode letter path.sharedPositions p.2).isLt.trans_le
      (Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left m (card_le_univ _)).trans
        (by simpa only [Fintype.card_fin] using hwidth)))
  have hchildFit : Fits W (x.regs 20) := by
    rw [hchild]
    exact (recordCode (TreeBuild.childLetterCoord letter) z).isLt.trans_le
      (Nat.pow_le_pow_right (by decide) hchildWidth)
  have hcall (a : Data 40) (ha : InverseStageLoaded row x a) :
      RecordInverseCall W (x.regs 33) (x.regs 34) geomBase count width m (x.regs 20)
        row.sharedMask row.sharedWord positions (a.comap inverseStageBank) := by
    obtain ⟨hpos, hletter, hcover⟩ := region_assignments_cover path hpath positions hgeom
      (terminal := x.regs 20) (shared := row.sharedWord) (m := m)
    refine ⟨?_, ha.recordBase, hspace.recordFits, hspace.buffersDisjoint, hpos, hletter, hcover⟩
    refine ⟨ha.pairBase, ha.geomBase, ha.count, ha.width, ha.letterBits, ha.child, ha.mask, ha.shared,
      ?_, hspace.geomFits, hspace.pairFits, hchildFit, hmask, hshared, hspace.digitFits, hspace.wordBits,
      hspace.geomOutsidePairs⟩
    intro k hk
    exact (congrFun ha.mem (geomBase + k)).trans (hspace.geomStored k hk)
  obtain ⟨y, hy, hyResult, _⟩ := inverse_stage_code_execWithin hW row positions hspace.one hspace.rowFits
    hspace.rowStored hcall
  refine ⟨y, hy, ?_, ?_, ?_⟩
  · rw [hchild] at hyResult
    have hresult := record_inverse_result_padded letter diamond hzero path hpath positions hgeom p.2 z
      (region_blocks_le_child_width j jStar) hyResult
    change _ = inversePathValue y at hresult
    unfold recoverPaddedParent
    by_cases hpad : ∀ k : Fin (lagrangeWidth (j - jStar)), truncationBlocks j jStar ≤ k.val →
        z k = fun _ => diamond
    · rw [ite_eq_left hpad] at hresult ⊢
      exact hresult.symm
    · rw [ite_eq_right hpad] at hresult ⊢
      exact hresult.symm
  · have hcount : (regionAssignments positions (x.regs 20) row.sharedMask row.sharedWord m count width).length ≤
        count + width := by
      simpa [regionAssignments] using shared_rank_le row.sharedMask width
    intro a ha hr
    apply hyResult.frame a _ hr
    change a < x.regs 33 ∨ x.regs 33 + 2 *
      (regionAssignments positions (x.regs 20) row.sharedMask row.sharedWord m count width).length ≤ a
    exact ha.imp id (fun h => by omega)
  · intro q hq ht
    apply hy.regs_eq
    change (loadInverseDescriptorCode i).Preserves q ∧ (recordInverseCode.rename inverseStageBank).Preserves q
    constructor
    · change (loadInverseDescriptorCode 0).Preserves q
      exact (show ∀ k : Fin 40, 32 ≤ k.val → k ≠ 38 → (loadInverseDescriptorCode 0).Preserves k by
        decide) q hq ht
    · apply Code.preserves_rename_of_forall_ne
      intro k hk
      have hk' : (inverseStageBank k).val < 32 := k.isLt
      rw [hk] at hk'
      omega

/-- Compose the numerical inverse maps in descending row order. -/
def inversePathResult (step : ℕ → ℕ → Option ℕ) : ℕ → Option ℕ → Option ℕ
  | 0, value => value
  | i + 1, value => inversePathResult step i (value.bind (step i))

@[simp] theorem inverse_path_result_none (step : ℕ → ℕ → Option ℕ) (depth : ℕ) :
    inversePathResult step depth none = none := by
  induction depth with
  | zero => rfl
  | succ i ih => exact ih

private theorem inverse_path_nop_exec {W : ℕ} {x : Data 40} :
    ExecWithin W inversePathNop x x 1 := by
  have he : x.set 20 (x.regs 20) = x := by cases x; simp [Data.set]
  simpa only [inversePathNop, he] using
    (ExecWithin.copy (B := Basis.standard) (w := W) (x := x) (d := 20) (s := 20))

/-- Run the guarded ancestor sequence with a caller invariant on decoded geometry and scratch.
Only successful steps can supply a record to the next stage. -/
theorem inverse_path_code_execWithin {W depth T : ℕ} (P : Data 40 → Prop)
    (step : ℕ → ℕ → Option ℕ) (hone : ∀ x, P x → x.regs 37 = 1)
    (hstage : ∀ i < depth, ∀ x, P x → x.regs 19 = 1 →
      ∃ y, ExecWithin W (inverseStageCode i) x y T ∧ P y ∧ inversePathValue y = step i (x.regs 20))
    {x : Data 40} (hx : P x) :
    ∃ y, ExecWithin W (inversePathCode depth) x y (depth * (T + 2) + 1) ∧ P y ∧
      inversePathValue y = inversePathResult step depth (inversePathValue x) := by
  induction depth generalizing x with
  | zero =>
    exact ⟨x, by simpa [inversePathCode] using (inverse_path_nop_exec (W := W) (x := x)), hx, rfl⟩
  | succ i ih =>
    by_cases hflag : x.regs 19 = 1
    · have hc : (Cond.eq 19 37).Holds x := by rwa [Cond.holds_eq, hone x hx]
      obtain ⟨a, ha, haP, haResult⟩ := hstage i (Nat.lt_succ_self _) x hx hflag
      obtain ⟨y, hy, hyP, hyResult⟩ := ih (fun k hk => hstage k (hk.trans (Nat.lt_succ_self _))) haP
      refine ⟨y, ((ha.seq hy).branch_pos hc).mono (by rw [Nat.succ_mul]; omega), hyP, ?_⟩
      rw [hyResult, haResult, inversePathResult, inversePathValue, ite_eq_left hflag]
      rfl
    · have hc : ¬ (Cond.eq 19 37).Holds x := by rwa [Cond.holds_eq, hone x hx]
      refine ⟨x, ((inverse_path_nop_exec (W := W) (x := x)).branch_neg hc).mono ?_, hx, ?_⟩
      · rw [Nat.succ_mul]
        omega
      · simp [inversePathValue, hflag]

/-- Read the database bit for a recovered index, returning zero for rejection or padding. -/
def inverseRootValue {n : ℕ} (db : Bits n) (value : Option ℕ) : F2 :=
  match value with
  | none => 0
  | some a => if ha : a < n then db ⟨a, ha⟩ else 0

theorem inverse_root_value_eq_read_root_word {n w : ℕ} (db : Bits n) (z : Option (Bits w)) :
    inverseRootValue db (z.map fun a => (recordCode (m := 1) TwoBuild.binaryLetter a).val) =
      (z.map (TreeMain.readRootWord db)).getD 0 := by
  cases z with
  | none => rfl
  | some a =>
    have hcode : (recordCode (m := 1) TwoBuild.binaryLetter a).val = (TwoBuild.bitCode a).val := by
      rw [record_code_val, TwoBuild.bitCode_val]
      simp only [one_mul]
      rfl
    simp only [Option.map_some, Option.getD_some, inverseRootValue, TreeMain.readRootWord, hcode]

private def inverseRootZeroCode : Code Basis.standard 40 := .op (.const 21 0)

/-- Read a packed root from slots 35–36 (database base and length). The recovered index
and flags remain in slots 19, 20 and 37. The result goes in slot 21. -/
def inverseRootReadCode : Code Basis.standard 40 :=
  .branch (.eq 19 37)
    (.branch (.lt 20 36) (readBitCode 21 35 20 30 22 23) inverseRootZeroCode)
    inverseRootZeroCode

theorem inverse_root_read_code_execWithin {W n : ℕ} {x : Data 40} (hW : 0 < W)
    (db : Bits n) (hone : x.regs 37 = 1) (hlen : x.regs 36 = n) (hn : Fits W n)
    (hdb : Block.HoldsList (x.regs 35) (pack W db) x.mem)
    (haddr : ∀ i : Fin n, Fits W (x.regs 35 + i.val / W)) :
    ∃ y, ExecWithin W inverseRootReadCode x y 10 ∧
      y.regs 21 = (inverseRootValue db (inversePathValue x)).val ∧ y.mem = x.mem := by
  have hzero : ExecWithin W inverseRootZeroCode x (x.set 21 0) 1 := ExecWithin.const (fits_zero W)
  unfold inverseRootReadCode
  by_cases hv : x.regs 19 = 1
  · have hvalid : (Cond.eq 19 37).Holds x := by rwa [Cond.holds_eq, hone]
    by_cases hi : x.regs 20 < n
    · have hindex : (Cond.lt 20 36).Holds x := by rwa [Cond.holds_lt, hlen]
      let i : Fin n := ⟨x.regs 20, hi⟩
      obtain ⟨y, hy, hvalue, _, _, hmem, _⟩ := read_bit_code_exec_of_pack
        (x := x) (dst := 21) (base := 35) (index := 20) (width := 30) (addr := 22) (offset := 23)
        (by decide) hW i rfl (hn.of_le hi.le) hdb (haddr i)
      exact ⟨y, (hy.within.branch_pos hindex).branch_pos hvalid,
        by simpa only [inversePathValue, ite_eq_left hv, inverseRootValue, dite_eq_left hi] using hvalue, hmem⟩
    · have hindex : ¬(Cond.lt 20 36).Holds x := by rwa [Cond.holds_lt, hlen]
      refine ⟨x.set 21 0, ((hzero.branch_neg hindex).branch_pos hvalid).mono (by decide), ?_, rfl⟩
      simp [Data.set, inversePathValue, hv, inverseRootValue, hi]
  · have hvalid : ¬(Cond.eq 19 37).Holds x := by rwa [Cond.holds_eq, hone]
    refine ⟨x.set 21 0, (hzero.branch_neg hvalid).mono (by decide), ?_, rfl⟩
    simp [Data.set, inversePathValue, hv, inverseRootValue]

/-- Traverse the ancestors and then read the selected bit from the packed database. -/
def inverseArrayLookupCode (depth : ℕ) : Code Basis.standard 40 :=
  .seq (inversePathCode depth) inverseRootReadCode

theorem inverse_array_lookup_code_execWithin {W n depth T : ℕ} {x : Data 40} (hW : 0 < W)
    (db : Bits n) (hn : Fits W n) (P : Data 40 → Prop) (step : ℕ → ℕ → Option ℕ)
    (hone : ∀ a, P a → a.regs 37 = 1)
    (hdb : ∀ a, P a → a.regs 36 = n ∧ Block.HoldsList (a.regs 35) (pack W db) a.mem ∧
      ∀ i : Fin n, Fits W (a.regs 35 + i.val / W))
    (hstage : ∀ i < depth, ∀ a, P a → a.regs 19 = 1 →
      ∃ b, ExecWithin W (inverseStageCode i) a b T ∧ P b ∧ inversePathValue b = step i (a.regs 20))
    (hx : P x) :
    ∃ y, ExecWithin W (inverseArrayLookupCode depth) x y (depth * (T + 2) + 11) ∧
      y.regs 21 = (inverseRootValue db (inversePathResult step depth (inversePathValue x))).val ∧
      ∃ a, P a ∧ y.mem = a.mem := by
  obtain ⟨a, ha, haP, haResult⟩ := inverse_path_code_execWithin P step hone hstage hx
  obtain ⟨hlen, hpack, haddr⟩ := hdb a haP
  obtain ⟨y, hy, hvalue, hmem⟩ := inverse_root_read_code_execWithin hW db (hone a haP) hlen hn hpack haddr
  exact ⟨y, (ha.seq hy).mono (by omega), hvalue.trans (congrArg (fun a => (inverseRootValue db a).val) haResult),
    a, haP, hmem⟩

/-- The number of inverse transitions from a component to the root. -/
def inversePathDepth {n J jStar : ℕ} :
    {j e : ℕ} → {Alphabet X I O : Type} → {D : ℕ} →
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} → {diamond : Alphabet} →
    TreeArrayPath n J jStar j e task diamond → ℕ
  | _, _, _, _, _, _, _, _, _, .root _ _ _ => 0
  | _, _, _, _, _, _, _, _, _,
      @TreeArrayPath.child _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ parent _ _ _ _ _ _ =>
    inversePathDepth parent + 1

/-- The canonical number of packed bits per letter at the end of the path. -/
def inversePathLetterBits {n J jStar : ℕ} :
    {j e : ℕ} → {Alphabet X I O : Type} → {D : ℕ} →
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} → {diamond : Alphabet} →
    TreeArrayPath n J jStar j e task diamond → ℕ
  | _, _, _, _, _, _, _, _, _, .root _ _ _ => 1
  | _, _, _, _, _, _, _, _, _,
      @TreeArrayPath.child _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ parent _ _ _ _ _ _ =>
    inversePathLetterBits parent * lagrangeWidth jStar

/-- The record alphabet is binary at the root and packed in position order at each child. -/
noncomputable def inversePathLetterCode {n J jStar : ℕ} :
    {j e : ℕ} → {Alphabet X I O : Type} → {D : ℕ} →
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} → {diamond : Alphabet} →
    (path : TreeArrayPath n J jStar j e task diamond) → Alphabet ≃ Fin (2 ^ inversePathLetterBits path)
  | _, _, _, _, _, _, _, _, _, .root _ _ _ => TwoBuild.binaryLetter
  | _, _, _, _, _, _, _, _, _,
      @TreeArrayPath.child _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ parent _ _ _ _ _ _ =>
    TreeBuild.childLetterCoord (inversePathLetterCode parent)

theorem inverse_path_letter_bits_pos {n J jStar j e : ℕ} {Alphabet X I O : Type}
    {D : ℕ} {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) : 0 < inversePathLetterBits path := by
  induction path with
  | root => exact Nat.one_pos
  | child parent _ _ _ _ _ _ ih =>
    rw [inversePathLetterBits]
    apply Nat.mul_pos ih
    unfold lagrangeWidth
    have hp := Nat.two_pow_pos jStar
    rw [pow_succ]
    omega

theorem inverse_path_letter_code_zero {n J jStar j e : ℕ} {Alphabet X I O : Type}
    {D : ℕ} {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) : (inversePathLetterCode path diamond).val = 0 := by
  induction path with
  | root => rfl
  | @child _ _ _ _ _ _ _ _ _ _ _ _ _ blank parent _ _ _ _ _ _ ih =>
    change (TreeBuild.childLetterCoord (inversePathLetterCode parent)
      (fun _ : Fin (lagrangeWidth jStar) => blank)).val = 0
    rw [TreeBuild.childLetterCoord_val]
    simp [ih]

/-- The descriptor and geometry for this transition live before the reusable scratch. -/
structure InverseStageBeforeScratch (W i T keep : ℕ) (row : InverseDescriptor) (positions : ℕ → ℕ)
    (x : Data 40) : Prop where
  space : InverseStageSpace W i row positions x
  descriptorEnd : x.regs 32 + 6 * i + 5 < keep
  geometryEnd : row.geometryPositionBase + row.positionCount ≤ keep
  time : recordInverseTime row.positionCount row.recordWidth + 16 ≤ T

private theorem InverseStageBeforeScratch.transfer {W i T keep : ℕ} {row : InverseDescriptor}
    {positions : ℕ → ℕ} {x y : Data 40}
    (h : InverseStageBeforeScratch W i T keep row positions x)
    (hregs : ∀ q : Fin 40, 32 ≤ q.val → q ≠ 38 → y.regs q = x.regs q)
    (hmem : ∀ a < keep, y.mem a = x.mem a) :
    InverseStageBeforeScratch W i T keep row positions y := by
  have h32 := hregs 32 (by decide) (by decide)
  have h33 := hregs 33 (by decide) (by decide)
  have h34 := hregs 34 (by decide) (by decide)
  have h37 := hregs 37 (by decide) (by decide)
  refine ⟨?_, h32.symm ▸ h.descriptorEnd, h.geometryEnd, h.time⟩
  refine ⟨h37.trans h.space.one, h32.symm ▸ h.space.rowFits, ?_, ?_,
    h.space.geomFits, h33.symm ▸ h.space.pairFits, h34.symm ▸ h.space.recordFits,
    h.space.digitFits, h.space.wordBits, ?_, ?_⟩
  · rw [h32]
    intro k
    have hk : k.val < row.words.length := k.isLt
    have hk' : k.val < 6 := by simpa [InverseDescriptor.words] using hk
    have hkEnd : x.regs 32 + 6 * i + k.val < keep := by have := h.descriptorEnd; omega
    exact (hmem _ hkEnd).trans (h.space.rowStored.get _ hk)
  · intro k hk
    exact (hmem _ (by have := h.geometryEnd; omega)).trans (h.space.geomStored k hk)
  · rw [h33]
    exact h.space.geomOutsidePairs
  · rw [h33, h34]
    exact h.space.buffersDisjoint

private noncomputable def pathInverseRow {Alphabet : Type} {j jStar m : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m)) (labels : TruncationLabels j jStar)
    (p : TabulationPair Alphabet labels) (geomBase : ℕ) : InverseDescriptor :=
  ⟨recordPositionMask (labels.path p.1).sharedPositions,
    (packedSharedCode letter (labels.path p.1).sharedPositions p.2).val, lagrangeWidth j, m,
    geomBase, truncationBlocks j jStar * lagrangeWidth jStar⟩

/-- The decoded rows for the selected component, with the exact position data and
the bounds for the padded child at each step. -/
noncomputable def InversePathReady {n J jStar : ℕ} (W T keep : ℕ)
    (geometry : ℕ → ℕ × (ℕ → ℕ)) (x : Data 40) :
    {j e : ℕ} → {Alphabet X I O : Type} → {D : ℕ} →
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} → {diamond : Alphabet} →
    TreeArrayPath n J jStar j e task diamond → I → Prop
  | _, _, _, _, _, _, _, _, _, .root _ _ _, _ => True
  | _, _, _, _, _, _, _, _, _,
      @TreeArrayPath.child _ _ _ j _ _ _ _ _ _ _ _ _ _ _ _ _ parent _ stage _ _ _ _, κ =>
    let idx := inversePathDepth parent
    let row := pathInverseRow (inversePathLetterCode parent) stage.labels κ.2 (geometry idx).1
    InversePathReady W T keep geometry x parent κ.1 ∧
      InverseStageBeforeScratch W idx T keep row (geometry idx).2 x ∧
      inversePathLetterBits parent * lagrangeWidth jStar * lagrangeWidth (j - jStar) ≤ W ∧
      ∀ (ν : Fin (truncationBlocks j jStar)) (k : Fin (lagrangeWidth jStar)),
        (geometry idx).2 (ν.val * lagrangeWidth jStar + k.val) =
          ((stage.labels.path κ.2.1).terminalEmbedding ν k).val

theorem InversePathReady.transfer {n J jStar j e W T keep : ℕ} {Alphabet X I O : Type}
    {D : ℕ} {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    {x y : Data 40} {geometry : ℕ → ℕ × (ℕ → ℕ)} (path : TreeArrayPath n J jStar j e task diamond)
    (κ : I) (h : InversePathReady W T keep geometry x path κ)
    (hregs : ∀ q : Fin 40, 32 ≤ q.val → q ≠ 38 → y.regs q = x.regs q)
    (hmem : ∀ a < keep, y.mem a = x.mem a) : InversePathReady W T keep geometry y path κ := by
  induction path with
  | root => trivial
  | child parent _ _ _ _ _ _ ih =>
    rw [InversePathReady] at h ⊢
    exact ⟨ih κ.1 h.1, h.2.1.transfer hregs hmem, h.2.2⟩

/-- Run the inverse on the actual selected component path. The terminal input may
already be rejected. Descriptors, database and all other memory before scratch survive. -/
theorem inverse_path_code_exec_recover {n J jStar j e W T keep : ℕ} {Alphabet X I O : Type}
    {D : ℕ} {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) (κ : I)
    (geometry : ℕ → ℕ × (ℕ → ℕ)) (z : Option (Fin (lagrangeWidth j) → Alphabet))
    {x : Data 40} (hW : 0 < W) (hone : x.regs 37 = 1)
    (hkeep : keep ≤ x.regs 33 ∧ keep ≤ x.regs 34)
    (hready : InversePathReady W T keep geometry x path κ)
    (hz : inversePathValue x = z.map (fun v => (recordCode (inversePathLetterCode path) v).val)) :
    ∃ y, ExecWithin W (inversePathCode (inversePathDepth path)) x y
        (inversePathDepth path * (T + 2) + 1) ∧
      inversePathValue y = (z.bind (recoverRootRecord path κ)).map
        (fun r => (recordCode (m := 1) TwoBuild.binaryLetter r).val) ∧
      (∀ a < keep, y.mem a = x.mem a) ∧
      ∀ q : Fin 40, 32 ≤ q.val → q ≠ 38 → y.regs q = x.regs q := by
  induction path generalizing x with
  | root =>
    refine ⟨x, ?_, ?_, fun _ _ => rfl, fun _ _ _ => rfl⟩
    · simpa only [inversePathDepth, inversePathCode, Nat.zero_mul, Nat.zero_add] using
        (inverse_path_nop_exec (W := W) (x := x))
    · cases z <;> exact hz
  | @child j e Alphabet X I O _ _ _ _ _ D task diamond parent hParent stage _ _ _ _ ih =>
    rw [inversePathDepth, inversePathCode]
    rw [InversePathReady] at hready
    obtain ⟨hancestor, hstage, hchildWidth, hgeom⟩ := hready
    cases z with
    | none =>
      have hflag : x.regs 19 ≠ 1 := by
        intro hf
        simp [inversePathValue, hf] at hz
      have hcond : ¬ (Cond.eq 19 37).Holds x := by rwa [Cond.holds_eq, hone]
      refine ⟨x, (inverse_path_nop_exec.branch_neg hcond).mono ?_, hz,
        fun _ _ => rfl, fun _ _ _ => rfl⟩
      rw [Nat.succ_mul]
      omega
    | some z =>
      have hflag : x.regs 19 = 1 := by
        by_contra hf
        simp [inversePathValue, hf] at hz
      have hcond : (Cond.eq 19 37).Holds x := by rwa [Cond.holds_eq, hone]
      have hrecord : x.regs 20 = (recordCode (TreeBuild.childLetterCoord (inversePathLetterCode parent)) z).val := by
        rw [inversePathValue, ite_eq_left hflag] at hz
        exact Option.some.inj hz
      obtain ⟨a, ha, hav, haMem, haRegs⟩ := inverse_stage_code_exec_padded hW
        (inverse_path_letter_bits_pos parent) (inversePathLetterCode parent) diamond
        (inverse_path_letter_code_zero parent) stage.labels κ.2
        (stage.valid.labels_valid.path_valid κ.2.1) z hrecord hchildWidth
        (geometry (inversePathDepth parent)).1 (geometry (inversePathDepth parent)).2 hgeom hstage.space
      have hmem (k : ℕ) (hk : k < keep) : a.mem k = x.mem k :=
        haMem k (Or.inl (hk.trans_le hkeep.1)) (Or.inl (hk.trans_le hkeep.2))
      have hone' := (haRegs 37 (by decide) (by decide)).trans hone
      have hkeep' : keep ≤ a.regs 33 ∧ keep ≤ a.regs 34 := by
        rw [haRegs 33 (by decide) (by decide), haRegs 34 (by decide) (by decide)]
        exact hkeep
      obtain ⟨y, hy, hyv, hyMem, hyRegs⟩ := ih κ.1 _ hone' hkeep'
        (InversePathReady.transfer parent κ.1 hancestor haRegs hmem) hav
      have ha' := ha.mono hstage.time
      refine ⟨y, ((ha'.seq hy).branch_pos hcond).mono ?_, hyv,
        fun k hk => (hyMem k hk).trans (hmem k hk),
        fun q hq ht => (hyRegs q hq ht).trans (haRegs q hq ht)⟩
      rw [Nat.succ_mul]
      omega

/-- Evaluate the padded array entry using only the decoded component rows and a
single packed database read after successful inversion. -/
theorem inverse_array_lookup_code_exec_padded {n J jStar j e W T keep : ℕ} {Alphabet X I O : Type}
    {D : ℕ} {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) (κ : I) (hD : D ≤ lagrangeWidth j)
    (geometry : ℕ → ℕ × (ℕ → ℕ)) (z : Fin (lagrangeWidth j) → Alphabet) (db : Bits n)
    {x : Data 40} (hW : 0 < W) (hone : x.regs 37 = 1) (hlen : x.regs 36 = n) (hn : Fits W n)
    (hkeep : keep ≤ x.regs 33 ∧ keep ≤ x.regs 34)
    (hready : InversePathReady W T keep geometry x path κ)
    (hdb : Block.HoldsList (x.regs 35) (pack W db) x.mem)
    (hdbEnd : x.regs 35 + (pack W db).length ≤ keep)
    (haddr : ∀ i : Fin n, Fits W (x.regs 35 + i.val / W))
    (hz : inversePathValue x = some (recordCode (inversePathLetterCode path) z).val) :
    ∃ y, ExecWithin W (inverseArrayLookupCode (inversePathDepth path)) x y
        (inversePathDepth path * (T + 2) + 11) ∧
      y.regs 21 = (TreeMain.paddedArrayLookup path hD db κ z).val ∧
      (∀ a < keep, y.mem a = x.mem a) ∧
      ∀ q : Fin 40, 32 ≤ q.val → q ≠ 38 → y.regs q = x.regs q := by
  obtain ⟨a, ha, hav, hamem, hareg⟩ := inverse_path_code_exec_recover path κ geometry (some z)
    hW hone hkeep hready hz
  have hbase := hareg 35 (by decide) (by decide)
  have hlen' := (hareg 36 (by decide) (by decide)).trans hlen
  have hone' := (hareg 37 (by decide) (by decide)).trans hone
  have hpack' : Block.HoldsList (a.regs 35) (pack W db) a.mem := by
    rw [hbase]
    intro k
    have hk : k.val < (pack W db).length := k.isLt
    have hkEnd : x.regs 35 + k.val < keep := by omega
    exact (hamem _ hkEnd).trans (hdb.get _ hk)
  obtain ⟨y, hy, hyv, hymem⟩ := inverse_root_read_code_execWithin hW db hone' hlen' hn hpack'
    (fun i => hbase.symm ▸ haddr i)
  refine ⟨y, (ha.seq hy).mono (by omega), ?_, fun k hk => (congrFun hymem k).trans (hamem k hk), ?_⟩
  · rw [hyv, hav]
    change (inverseRootValue db ((recoverRootRecord path κ z).map
      (fun r => (recordCode (m := 1) TwoBuild.binaryLetter r).val))).val = _
    rw [inverse_root_value_eq_read_root_word, padded_array_lookup_eq_recover_root]
  · intro q hq hq38
    have hp : inverseRootReadCode.Preserves q :=
      (show ∀ r : Fin 40, 32 ≤ r.val → inverseRootReadCode.Preserves r by decide) q hq
    exact (hy.regs_eq hp).trans (hareg q hq hq38)

/-- The inverse lookup occupies the low registers of the initial-array writer. -/
def inverseInitialBank : Fin 40 → Fin 48 := Fin.castAdd 8
private def inverseInitialFillBank : Fin 6 → Fin 48 := ![40, 43, 44, 45, 46, 47]

private def inverseInitialClearCode : Code Basis.standard 48 :=
  .seq (packedWordCountCode 43 42 44 45 46) <|
  .seq (.op (.const 44 0)) <|
  .seq (inverseFillCode.rename inverseInitialFillBank) <|
       (.op (.const 41 0))

private def inverseInitialLoadCode : Code Basis.standard 48 :=
  .seq (.op (.copy 20 41)) (.op (.copy 19 37))

private def inverseInitialArrayStep (depth : ℕ) : Code Basis.standard 48 :=
  .seq inverseInitialLoadCode <|
  .seq ((inverseArrayLookupCode depth).rename inverseInitialBank) <|
  .seq (writeBitCode 40 41 21 43 44 45 46 47) <|
       (.op (.bin .add 41 41 37))

/-- Write the bit at every terminal record code into the packed tabulation input.
Slots 40 and 42 hold the output base and number of logical bits. -/
def inverseInitialArrayCode (depth : ℕ) : Code Basis.standard 48 :=
  .seq inverseInitialClearCode (.loop (.lt 41 42) (inverseInitialArrayStep depth))

private def inverseInitialPrefix {N : ℕ} (bits : Bits N) (i : ℕ) : Bits N :=
  fun k => if k.val < i then bits k else 0

private theorem inverse_initial_prefix_step {N : ℕ} (bits : Bits N) (i : Fin N) :
    Function.update (inverseInitialPrefix bits i.val) i (bits i) =
      inverseInitialPrefix bits (i.val + 1) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [inverseInitialPrefix]
  · rw [Function.update_of_ne h]
    have hne : j.val ≠ i.val := fun he => h (Fin.ext he)
    have he : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp [inverseInitialPrefix, he]

/-- The lookup sees the original descriptor, geometry and packed database prefix. -/
def InitialLookupFrame (base : ℕ) (origin : Data 48) (x : Data 40) : Prop :=
  (∀ q : Fin 40, 32 ≤ q.val → q ≠ 38 → x.regs q = origin.regs (inverseInitialBank q)) ∧
  ∀ a < base, x.mem a = origin.mem a

private structure InverseInitialState {W N : ℕ} (bits : Bits N) (base : ℕ)
    (origin : Data 48) (i : ℕ) (x : Data 48) : Prop where
  baseReg : x.regs 40 = base
  limit : x.regs 42 = N
  cursor : x.regs 41 = i
  lookupFrame : InitialLookupFrame base origin (x.comap inverseInitialBank)
  packed : Block.HoldsList base (pack W (inverseInitialPrefix bits i)) x.mem

private theorem inverse_initial_clear_exec {W N base : ℕ} {x : Data 48} (hW : 0 < W)
    (bits : Bits N) (hbase : x.regs 40 = base) (hN : x.regs 42 = N) (hfitN : Fits W N)
    (hend : Fits W (base + packedWordCount W N)) :
    ∃ y, ExecWithin W inverseInitialClearCode x y (5 * packedWordCount W N + 14) ∧
      InverseInitialState (W := W) bits base x 0 y := by
  obtain ⟨a, ha, haCount, haN, haMem, haFrame⟩ := packed_word_count_code_exec_within
    (x := x) (dst := 43) (len := 42) (width := 44) (rem := 45) (scratch := 46)
    (by decide) hW (hN.symm ▸ hfitN)
  let b := a.set 44 0
  have hb : ExecWithin W (.op (.const 44 0) : Code Basis.standard 48) a b 1 :=
    ExecWithin.const (fits_zero W)
  have hbbase : b.regs 40 = base := (haFrame 40 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hbase
  have hbN : b.regs 42 = N := haN.trans hN
  have hbcount : b.regs 43 = packedWordCount W N := haCount.trans (congrArg (packedWordCount W) hN)
  have hclear : ∃ c, ExecWithin W inverseFillCode (b.comap inverseInitialFillBank) c
      (5 * packedWordCount W N + 4) ∧
      (∀ p < packedWordCount W N, c.mem (base + p) = 0) ∧
      ∀ k, k < base ∨ base + packedWordCount W N ≤ k → c.mem k = b.mem k :=
    inverse_fill_code_exec hW hbbase hbcount rfl hend
  obtain ⟨c, hc, ⟨hcClear, hcMem⟩, hcFrame⟩ := ExecWithin.rename_post
    (show inverseInitialFillBank.Injective by decide) hclear
  change ∀ p < packedWordCount W N, c.mem (base + p) = 0 at hcClear
  let y := c.set 41 0
  have hy : ExecWithin W (.op (.const 41 0) : Code Basis.standard 48) c y 1 :=
    ExecWithin.const (fits_zero W)
  have hrun : ExecWithin W inverseInitialClearCode x y (5 * packedWordCount W N + 14) :=
    (ha.seq (hb.seq (hc.seq hy))).mono (by omega)
  have hmem (k : ℕ) (hk : k < base) : y.mem k = x.mem k :=
    (hcMem k (Or.inl hk)).trans (congrFun haMem k)
  refine ⟨y, hrun, ?_⟩
  refine ⟨(hrun.regs_eq (by decide)).trans hbase, (hrun.regs_eq (by decide)).trans hN,
    rfl, ⟨?_, hmem⟩, ?_⟩
  · intro q _ _
    apply hrun.regs_eq
    exact (show ∀ q : Fin 40, inverseInitialClearCode.Preserves (inverseInitialBank q) by decide) q
  · intro k
    have hk : k.val < (pack W (inverseInitialPrefix bits 0)).length := k.isLt
    have hk' : k.val < packedWordCount W N := by simpa only [length_pack hW] using hk
    change c.mem (base + k.val) = (pack W (inverseInitialPrefix bits 0))[k.val]
    rw [hcClear _ hk', get_elem_pack _ _ hk]
    unfold wordOfBits
    symm
    apply sum_eq_zero
    intro j _
    simp [chunkBits, inverseInitialPrefix]

private theorem inverse_initial_array_step_exec {W N base depth T i : ℕ} {origin x : Data 48}
    (bits : Bits N) (hW : 0 < W) (hone : origin.regs 37 = 1) (hfitN : Fits W N)
    (hend : Fits W (base + packedWordCount W N))
    (hlookup : ∀ (k : Fin N) (a : Data 40), InitialLookupFrame base origin a →
      a.regs 19 = 1 → a.regs 20 = k.val →
      ∃ b, ExecWithin W (inverseArrayLookupCode depth) a b T ∧ b.regs 21 = (bits k).val ∧
        (∀ p < base + packedWordCount W N, b.mem p = a.mem p) ∧
        InitialLookupFrame base origin b)
    (hx : InverseInitialState (W := W) bits base origin i x) (hi : i < N) :
    ∃ y, ExecWithin W (inverseInitialArrayStep depth) x y (T + 15) ∧
      InverseInitialState (W := W) bits base origin (i + 1) y ∧ y.regs 41 = i + 1 := by
  let k : Fin N := ⟨i, hi⟩
  let a := (x.set 20 (x.regs 41)).set 19 (x.regs 37)
  have ha : ExecWithin W inverseInitialLoadCode x a 2 := by
    exact (ExecWithin.copy (x := x) (d := 20) (s := 41)).seq
      (ExecWithin.copy (x := x.set 20 (x.regs 41)) (d := 19) (s := 37))
  have haReady : InitialLookupFrame base origin (a.comap inverseInitialBank) := by
    refine ⟨?_, hx.lookupFrame.2⟩
    intro q hq hq38
    have hp := (show ∀ q : Fin 40, 32 ≤ q.val →
      inverseInitialLoadCode.Preserves (inverseInitialBank q) by decide) q hq
    exact (ha.regs_eq hp).trans (hx.lookupFrame.1 q hq hq38)
  have haFlag : (a.comap inverseInitialBank).regs 19 = 1 :=
    (hx.lookupFrame.1 37 (by decide) (by decide)).trans hone
  have haCode : (a.comap inverseInitialBank).regs 20 = k.val := hx.cursor
  obtain ⟨b, hb, ⟨hbBit, hbMem, hbReady⟩, hbOuter⟩ := ExecWithin.rename_post
    (Fin.castAdd_injective 40 8) (hlookup k _ haReady haFlag haCode)
  change b.regs 21 = (bits k).val at hbBit
  have hbBase : b.regs 40 = base := (hbOuter 40 (by decide)).trans hx.baseReg
  have hbIndex : b.regs 41 = i := (hbOuter 41 (by decide)).trans hx.cursor
  have hbN : b.regs 42 = N := (hbOuter 42 (by decide)).trans hx.limit
  have hm (p : ℕ) (hp : p < (pack W (inverseInitialPrefix bits i)).length) : b.mem (base + p) =
      x.mem (base + p) := by
    rw [length_pack hW] at hp
    exact hbMem _ (by omega)
  have hpack : Block.HoldsList base (pack W (inverseInitialPrefix bits i)) b.mem := by
    intro p
    exact (hm p.val p.isLt).trans (hx.packed.get _ p.isLt)
  have hfitIndex : Fits W (b.regs 41) := hbIndex.symm ▸ hfitN.of_le hi.le
  have hword := div_lt_pack_length hW (inverseInitialPrefix bits i) k
  have haddr : Fits W (b.regs 40 + b.regs 41 / W) := by
    rw [hbBase, hbIndex]
    exact hend.of_le (Nat.add_le_add_left (by simpa only [length_pack hW] using hword.le) _)
  have hmemFit : Fits W (b.mem (b.regs 40 + b.regs 41 / W)) := by
    rw [hbBase, hbIndex, hpack.get (i / W) hword]
    exact pack_fits _ (List.getElem_mem _)
  obtain ⟨c, hc, hcMem, hcBase, hcIndex, _, hcRegs⟩ := write_bit_code_exec
    (x := b) (base := 40) (index := 41) (src := 21) (width := 43) (addr := 44)
    (offset := 45) (mask := 46) (word := 47) (by decide) hW hfitIndex haddr hmemFit
    (hbBit.symm ▸ (bits k).val_lt)
  have hcOne : c.regs 37 = 1 :=
    (hcRegs 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hbReady.1 37 (by decide) (by decide)).trans hone)
  let y := c.set 41 (i + 1)
  have hnext : Fits W (i + 1) := hfitN.of_le (by omega)
  have hy : ExecWithin W (.op (.bin .add 41 41 37) : Code Basis.standard 48) c y 1 := by
    simpa only [y, BinOp.eval, hcIndex, hbIndex, hcOne] using
      (ExecWithin.bin (w := W) (x := c) (d := 41) (i := 41) (j := 37) (f := .add)
        (by simpa only [BinOp.eval, hcIndex, hbIndex, hcOne] using hnext))
  have hpackedNext : Block.HoldsList base (pack W (inverseInitialPrefix bits (i + 1))) y.mem := by
    change Block.HoldsList base _ c.mem
    rw [hcMem, hbBase, hbIndex, hbBit, ← inverse_initial_prefix_step bits k]
    exact holds_pack_write_bit hW hpack k (bits k)
  have hbaseMem (p : ℕ) (hp : p < base) : y.mem p = origin.mem p := by
    change c.mem p = origin.mem p
    have hne : p ≠ base + b.regs 41 / W := (hp.trans_le (Nat.le_add_right _ _)).ne
    rw [hcMem, hbBase, write_bit_outside_word _ hne]
    exact hbReady.2 p hp
  refine ⟨y, (ha.seq (hb.seq (hc.within.seq hy))).mono (by omega),
    ⟨hcBase.trans hbBase, ((hc.within.regs_eq (by decide))).trans hbN, rfl,
      ⟨?_, hbaseMem⟩, hpackedNext⟩, rfl⟩
  intro q hq hq38
  have hp : (writeBitCode 40 41 21 43 44 45 46 47 : Code Basis.standard 48).Preserves (inverseInitialBank q) :=
    (show ∀ q : Fin 40, 32 ≤ q.val →
      (writeBitCode 40 41 21 43 44 45 46 47 : Code Basis.standard 48).Preserves (inverseInitialBank q)
      by decide) q hq
  have hyKeep : (.op (.bin .add 41 41 37) : Code Basis.standard 48).Preserves (inverseInitialBank q) :=
    (show ∀ q : Fin 40, (.op (.bin .add 41 41 37) : Code Basis.standard 48).Preserves (inverseInitialBank q)
      by decide) q
  exact (hy.regs_eq hyKeep).trans ((hc.regs_eq hp).trans (hbReady.1 q hq hq38))

/-- Initialize one tabulation array using the inverse lookup at each terminal record code. -/
theorem inverse_initial_array_code_execWithin {W N base depth T : ℕ} {x : Data 48}
    (bits : Bits N) (hW : 0 < W) (hone : x.regs 37 = 1)
    (hbase : x.regs 40 = base) (hN : x.regs 42 = N) (hfitN : Fits W N)
    (hend : Fits W (base + packedWordCount W N))
    (hlookup : ∀ (k : Fin N) (a : Data 40), InitialLookupFrame base x a →
      a.regs 19 = 1 → a.regs 20 = k.val →
      ∃ b, ExecWithin W (inverseArrayLookupCode depth) a b T ∧ b.regs 21 = (bits k).val ∧
        (∀ p < base + packedWordCount W N, b.mem p = a.mem p) ∧ InitialLookupFrame base x b) :
    ∃ y, ExecWithin W (inverseInitialArrayCode depth) x y
        (5 * packedWordCount W N + 16 + N * (T + 17)) ∧
      Block.HoldsList base (pack W bits) y.mem ∧
      y.regs 40 = base ∧ InitialLookupFrame base x (y.comap inverseInitialBank) := by
  obtain ⟨a, ha, haI⟩ := inverse_initial_clear_exec hW bits hbase hN hfitN hend
  let P := InverseInitialState (W := W) bits base x
  have haIn : P (a.regs 41) a := haI.cursor.symm ▸ haI
  obtain ⟨y, hy, hyI, _⟩ := ExecWithin.loop_count (body := inverseInitialArrayStep depth)
    (index := 41) (limit := 42) (T := T + 15) P (fun _ h => h.limit)
    (fun _ h hk => inverse_initial_array_step_exec bits hW hone hfitN hend hlookup h hk)
    (x := a) (by rw [haI.cursor]; exact Nat.zero_le _) haIn
  have heq : inverseInitialPrefix bits N = bits := by
    funext k
    exact ite_eq_left k.isLt
  refine ⟨y, (ha.seq hy).mono ?_, heq ▸ hyI.packed, hyI.baseReg, hyI.lookupFrame⟩
  rw [haI.cursor, Nat.sub_zero]
  have he : T + 15 + 2 = T + 17 := by omega
  rw [he]
  omega


theorem InversePathReady.le_keep {n J jStar j e W T base keep : ℕ} {Alphabet X I O : Type}
    {D : ℕ} {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    {x : Data 40} {geometry : ℕ → ℕ × (ℕ → ℕ)}
    (path : TreeArrayPath n J jStar j e task diamond) (κ : I)
    (h : InversePathReady W T base geometry x path κ) (hkeep : base ≤ keep) :
    InversePathReady W T keep geometry x path κ := by
  induction path with
  | root => trivial
  | child parent _ _ _ _ _ _ ih =>
    rw [InversePathReady] at h ⊢
    refine ⟨ih κ.1 h.1, ⟨h.2.1.space, h.2.1.descriptorEnd.trans_le hkeep,
      h.2.1.geometryEnd.trans hkeep, h.2.1.time⟩, h.2.2⟩

/-- Logical array entries in increasing packed terminal record order. -/
noncomputable def inverseInitialBits {n J jStar j e D N : ℕ} {Alphabet X I O : Type}
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) (κ : I) (hD : D ≤ lagrangeWidth j)
    (hN : N ≤ 2 ^ (inversePathLetterBits path * lagrangeWidth j)) (db : Bits n) : Bits N :=
  fun a => TreeMain.paddedArrayLookup path hD db κ
    ((recordCode (inversePathLetterCode path)).symm (Fin.castLE hN a))

/-- The bounded inverse supplies the initializer's exact bits directly from the
normalized descriptors, without an algorithmic hypothesis for individual entries. -/
theorem inverse_initial_array_code_exec_padded {n J jStar j e D N W base T : ℕ} {Alphabet X I O : Type}
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) (κ : I) (hD : D ≤ lagrangeWidth j)
    (hN : N ≤ 2 ^ (inversePathLetterBits path * lagrangeWidth j))
    (geometry : ℕ → ℕ × (ℕ → ℕ)) (db : Bits n)
    {x : Data 48} (hW : 0 < W) (hone : x.regs 37 = 1) (hbase : x.regs 40 = base) (hsize : x.regs 42 = N)
    (hlen : x.regs 36 = n) (hn : Fits W n) (hfitN : Fits W N)
    (hend : Fits W (base + packedWordCount W N))
    (hscratch : base + packedWordCount W N ≤ x.regs 33 ∧ base + packedWordCount W N ≤ x.regs 34)
    (hready : InversePathReady W T base geometry (x.comap inverseInitialBank) path κ)
    (hdb : Block.HoldsList (x.regs 35) (pack W db) x.mem)
    (hdbEnd : x.regs 35 + (pack W db).length ≤ base) :
    ∃ y, ExecWithin W (inverseInitialArrayCode (inversePathDepth path)) x y
        (5 * packedWordCount W N + 16 + N * (inversePathDepth path * (T + 2) + 28)) ∧
      Block.HoldsList base (pack W (inverseInitialBits path κ hD hN db)) y.mem ∧
      y.regs 40 = base ∧ InitialLookupFrame base x (y.comap inverseInitialBank) := by
  let keep := base + packedWordCount W N
  have hkeep : base ≤ keep := Nat.le_add_right _ _
  have hlookup (k : Fin N) (a : Data 40) (ha : InitialLookupFrame base x a)
      (hflag : a.regs 19 = 1) (hcode : a.regs 20 = k.val) :
      ∃ b, ExecWithin W (inverseArrayLookupCode (inversePathDepth path)) a b
          (inversePathDepth path * (T + 2) + 11) ∧
        b.regs 21 = (inverseInitialBits path κ hD hN db k).val ∧
        (∀ p < keep, b.mem p = a.mem p) ∧ InitialLookupFrame base x b := by
    have haBase : a.regs 35 = x.regs 35 := ha.1 35 (by decide) (by decide)
    have haDbEnd : a.regs 35 + (pack W db).length ≤ base := haBase.symm ▸ hdbEnd
    have haddr (p : Fin n) : Fits W (a.regs 35 + p.val / W) :=
      hend.of_le (((Nat.add_le_add_left (div_lt_pack_length hW db p).le _).trans haDbEnd).trans hkeep)
    have haDb : Block.HoldsList (a.regs 35) (pack W db) a.mem := by
      rw [haBase]
      intro i
      have hi : i.val < (pack W db).length := i.isLt
      have hi' : x.regs 35 + i.val < base := by omega
      exact (ha.2 _ hi').trans (hdb.get _ hi)
    have haReady := (InversePathReady.transfer path κ hready ha.1 ha.2).le_keep path κ hkeep
    have haScratch : keep ≤ a.regs 33 ∧ keep ≤ a.regs 34 := by
      rw [ha.1 33 (by decide) (by decide), ha.1 34 (by decide) (by decide)]
      exact hscratch
    let z := (recordCode (inversePathLetterCode path)).symm (Fin.castLE hN k)
    have hz : inversePathValue a = some (recordCode (inversePathLetterCode path) z).val := by
      rw [inversePathValue, ite_eq_left hflag, hcode]
      simp [z]
    obtain ⟨b, hb, hbBit, hbMem, hbRegs⟩ := inverse_array_lookup_code_exec_padded path κ hD
      geometry z db hW ((ha.1 37 (by decide) (by decide)).trans hone)
      ((ha.1 36 (by decide) (by decide)).trans hlen) hn haScratch haReady haDb
      (haDbEnd.trans hkeep) haddr hz
    exact ⟨b, hb, hbBit, hbMem,
      fun q hq hq38 => (hbRegs q hq hq38).trans (ha.1 q hq hq38),
      fun p hp => (hbMem p (hp.trans_le hkeep)).trans (ha.2 p hp)⟩
  obtain ⟨y, hy, hyBits, hyBase, hyFrame⟩ := inverse_initial_array_code_execWithin
    (inverseInitialBits path κ hD hN db) hW hone hbase hsize hfitN hend hlookup
  refine ⟨y, hy.mono ?_, hyBits, hyBase, hyFrame⟩
  have htime : inversePathDepth path * (T + 2) + 11 + 17 = inversePathDepth path * (T + 2) + 28 :=
    by omega
  rw [htime]

/-- The number of unpadded terminal records fits in the full padded record encoding. -/
theorem inverse_initial_terminal_size {n J jStar j e D : ℕ} {Alphabet X I O : Type}
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) (hD : D ≤ lagrangeWidth j) :
    (2 ^ inversePathLetterBits path) ^ D ≤ 2 ^ (inversePathLetterBits path * lagrangeWidth j) := by
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hD)

open Classical in
/-- The loop's increasing codes use the same digit order as the tabulation array. -/
theorem inverse_initial_bits_eq_array_of_coord {n J jStar j e D m : ℕ} {Alphabet X I O : Type}
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) (κ : I) (hD : D ≤ lagrangeWidth j)
    (letter : Alphabet ≃ Fin (2 ^ m)) (hm : inversePathLetterBits path = m)
    (hletter : ∀ v, (inversePathLetterCode path v).val = (letter v).val)
    (hN : (2 ^ m) ^ D ≤ 2 ^ (inversePathLetterBits path * lagrangeWidth j))
    (hroot : TreeMain.hasBinaryRoot path) (db : Bits n) :
    inverseInitialBits path κ hD hN db =
      fun a => task.arrays db κ (fun p => letter.symm (finFunctionFinEquiv.symm a p)) := by
  funext a
  let u : Fin D → Alphabet := fun p => letter.symm (finFunctionFinEquiv.symm a p)
  let pathLetter := inversePathLetterCode path
  let z : Fin (lagrangeWidth j) → Alphabet := fun p => if hi : p.val < D then u ⟨p.val, hi⟩ else diamond
  have hu : (recordCode letter u).val = a.val := by
    change (finFunctionFinEquiv (fun p => letter (u p))).val = a.val
    have he : (fun p => letter (u p)) = finFunctionFinEquiv.symm a := by
      funext p
      exact letter.apply_symm_apply _
    rw [he, Equiv.apply_symm_apply]
  have huCode : (recordCode pathLetter u).val = (recordCode letter u).val := by
    rw [record_code_val, record_code_val]
    apply sum_congr rfl
    intro p _
    rw [hletter]
    exact congrArg (fun bits => (letter (u p)).val * 2 ^ (bits * p.val)) hm
  have hz : (recordCode pathLetter).symm (Fin.castLE hN a) = z := by
    apply (recordCode pathLetter).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    exact ((record_code_pad pathLetter diamond (inverse_path_letter_code_zero path) u hD).trans
      (huCode.trans hu)).symm
  change TreeMain.paddedArrayLookup path hD db κ
    ((recordCode pathLetter).symm (Fin.castLE hN a)) = task.arrays db κ u
  rw [hz, ← TreeMain.paddedArray_eq_lookup path hD hroot db κ]
  unfold padArray
  have hpadding (p : Fin (lagrangeWidth j - D)) :
      z (Fin.cast (Nat.add_sub_of_le hD) (Fin.natAdd D p)) = diamond := by
    unfold z
    have hp : ¬ (Fin.cast (Nat.add_sub_of_le hD) (Fin.natAdd D p)).val < D := by
      change ¬ D + p.val < D
      omega
    rw [dite_eq_right hp]
  rw [ite_eq_left hpadding]
  congr 1
  funext p
  have hp : (Fin.castLE hD p).val < D := p.isLt
  exact dite_eq_left hp

/-- The tabulation array encoded by the inverse path's own letter coordinates. -/
theorem inverse_initial_bits_eq_array {n J jStar j e D : ℕ} {Alphabet X I O : Type}
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) (κ : I) (hD : D ≤ lagrangeWidth j)
    (hroot : TreeMain.hasBinaryRoot path) (db : Bits n) :
    inverseInitialBits path κ hD (inverse_initial_terminal_size path hD) db =
      fun a => task.arrays db κ
        (fun p => (inversePathLetterCode path).symm (finFunctionFinEquiv.symm a p)) :=
  inverse_initial_bits_eq_array_of_coord path κ hD (inversePathLetterCode path) rfl (fun _ => rfl)
    (inverse_initial_terminal_size path hD) hroot db

open Classical in
/-- The unpadded child array is the first input table for region tabulation. -/
theorem inverse_initial_bits_eq_region_array {n J jStar j e D : ℕ} {Alphabet X I O : Type}
    [Fintype Alphabet] [Fintype X] [DecidableEq X] [Fintype I] [Fintype O]
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (parent : TreeArrayPath n J jStar j e task diamond) (hD : D ≤ lagrangeWidth j)
    (stage : DepirStageData j jStar) (summaries : BlockSummaryFamily Alphabet stage.labels)
    (answer : Bits n → (MaskCoordinate X e (lagrangeQueryCap j) → F2) → (O × MaskCoordinate X e j → F2))
    (childTask : PolynomialSelectorTask (Bits n) (Fin (lagrangeWidth jStar) → Alphabet)
      (MaskCoordinate X e (lagrangeQueryCap j)) (I × TabulationPair Alphabet stage.labels)
      (O × MaskCoordinate X e j) (truncationBlocks j jStar))
    (hchild : task.isMaskedChild hD diamond stage.valid.labels_valid summaries answer childTask)
    (κ : I) (p : TabulationPair Alphabet stage.labels) (hroot : TreeMain.hasBinaryRoot parent)
    (db : Bits n) (summary : Bits (summaryLength jStar (Fintype.card Alphabet)) ≃
      Fin (2 ^ summaryLength jStar (Fintype.card Alphabet))) :
    let child := TreeArrayPath.child parent hD stage summaries answer childTask hchild
    let hChildD := region_blocks_le_child_width j jStar
    inverseInitialBits child (κ, p) hChildD (inverse_initial_terminal_size child hChildD) db =
      (regionTables summaries p (padArray hD diamond (task.arrays db κ))
        (TreeBuild.childLetterCoord (inversePathLetterCode parent)) summary).1 := by
  let child := TreeArrayPath.child parent hD stage summaries answer childTask hchild
  have hroot' : TreeMain.hasBinaryRoot child := hroot
  change inverseInitialBits child (κ, p) (region_blocks_le_child_width j jStar) _ db = _
  refine (inverse_initial_bits_eq_array child (κ, p) _ hroot' db).trans ?_
  obtain ⟨arrays, harrays, hfiber⟩ := hchild.2.1
  funext a
  rw [harrays, Function.comp_apply, hfiber]
  unfold regionTables fiberArray
  dsimp only
  congr 1
  ext z
  simp only [mem_filter, mem_univ, true_and, terminalRecord, funext_iff]
  rfl

/-- The path length fixes the current numerical stage. -/
theorem inverse_path_stage_eq {n J jStar j e D : ℕ} {Alphabet X I O : Type}
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) :
    j = J - inversePathDepth path * jStar := by
  induction path with
  | root => simp [inversePathDepth]
  | child parent _ _ _ _ _ _ ih =>
    rw [inversePathDepth, Nat.add_mul, Nat.one_mul, ← Nat.sub_sub, ← ih]

/-- The code of a letter uses one binary field per terminal coordinate of each ancestor. -/
theorem inverse_path_letter_bits_eq_pow {n J jStar j e D : ℕ} {Alphabet X I O : Type}
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) :
    inversePathLetterBits path = lagrangeWidth jStar ^ inversePathDepth path := by
  induction path with
  | root => simp [inversePathLetterBits, inversePathDepth]
  | child parent _ _ _ _ _ _ ih =>
    rw [inversePathLetterBits, inversePathDepth, pow_succ, ih]

theorem inverse_path_depth_eq_of_stage {n J jStar j e D level : ℕ} {Alphabet X I O : Type}
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) (hjStar : 0 < jStar) (hj : 0 < j)
    (hstage : j = J - level * jStar) : inversePathDepth path = level := by
  have hp := inverse_path_stage_eq path
  have he : inversePathDepth path * jStar = level * jStar := by omega
  exact Nat.eq_of_mul_eq_mul_right hjStar he

/-- The packed terminal prefix has at most as many fields as the parent word. -/
theorem inverse_terminal_count_le_width {j jStar : ℕ} (hj : jStar ≤ j) :
    truncationBlocks j jStar * lagrangeWidth jStar ≤ lagrangeWidth j := by
  unfold truncationBlocks lagrangeWidth
  rw [Nat.mul_sub_left_distrib, ← pow_add, Nat.mul_one,
    show j - jStar + (jStar + 1) = j + 1 by omega]
  exact Nat.sub_le_sub_left (Nat.one_le_two_pow (n := j - jStar)) _

/-- A packed ancestor record occupies a constant times the binary root width. -/
theorem inverse_ancestor_word_width_le {J jStar level : ℕ} (hstage : level * jStar ≤ J) :
    lagrangeWidth jStar ^ level * lagrangeWidth (J - level * jStar) ≤ 2 ^ (J + level + 1) := by
  have hl (j : ℕ) : lagrangeWidth j ≤ 2 ^ (j + 1) := Nat.sub_le .. 
  calc
    _ ≤ (2 ^ (jStar + 1)) ^ level * 2 ^ (J - level * jStar + 1) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (hl jStar) _) (hl _)
    _ = _ := by
      rw [← pow_mul, ← pow_add]
      congr 1
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm jStar level]
      omega

/-- Fit the padded record, each active prefix, and the one-letter sentinel at the
width constant for the fixed ancestor count. -/
theorem inverse_ancestor_word_width_at_log {n jStar level r W : ℕ} (hn : 2 ≤ n)
    (hlevel : level ≤ r) (hstage : level * jStar ≤ firstTreeStage n)
    (hW : logWidth (2 ^ (r + 1)) n ≤ W) :
    lagrangeWidth jStar ^ level * lagrangeWidth (firstTreeStage n - level * jStar) ≤ W := by
  have hp : 2 ^ firstTreeStage n ≤ Nat.log 2 n + 1 := by
    rw [TwoClient.first_tree_stage_eq_log_clog hn]
    have hc : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
    exact (Nat.pow_log_le_self 2 hc.ne').trans
      (Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) n).le)
  apply (inverse_ancestor_word_width_le hstage).trans
  apply le_trans _ hW
  rw [show firstTreeStage n + level + 1 = (level + 1) + firstTreeStage n by omega, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hlevel _)) hp

/-- Every ancestor transition is linear in the number of blocks at the selected leaf. -/
theorem inverse_stage_time_le_region {J jStar levels j : ℕ}
    (hj : jStar ≤ j) (hJ : j ≤ J) (hlevels : levels * jStar ≤ J) :
    recordInverseTime (truncationBlocks j jStar * lagrangeWidth jStar) (lagrangeWidth j) + 16 ≤
      (80 * 2 ^ (levels * jStar + 1) + 56) * 2 ^ (J - levels * jStar) := by
  have hcount := inverse_terminal_count_le_width hj
  have hwidth : lagrangeWidth j ≤ 2 ^ (J + 1) :=
    (Nat.sub_le ..).trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hJ _))
  have hpos : 1 ≤ 2 ^ (J - levels * jStar) := Nat.one_le_two_pow
  unfold recordInverseTime
  calc
    _ ≤ 80 * 2 ^ (J + 1) + 56 := by omega
    _ = (80 * 2 ^ (levels * jStar + 1)) * 2 ^ (J - levels * jStar) + 56 := by
      rw [mul_assoc, ← pow_add, show levels * jStar + 1 + (J - levels * jStar) = J + 1 by omega]
    _ ≤ _ := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hpos) _

theorem inverse_terminal_alphabet_bits_le_summary (jStar m : ℕ) :
    m * lagrangeWidth jStar ≤ summaryLength jStar (2 ^ m) := by
  have hc : 1 ≤ lagrangeQueryCap jStar := by unfold lagrangeQueryCap; omega
  have hd : 1 ≤ stageFieldDegree jStar := by unfold stageFieldDegree; omega
  have hq : m ≤ (2 ^ m) ^ lagrangeQueryCap jStar := by
    exact Nat.lt_two_pow_self.le.trans
      (by simpa only [pow_one] using Nat.pow_le_pow_right (Nat.two_pow_pos m) hc)
  have hw : lagrangeWidth jStar ≤ (lagrangeWidth jStar + 1) ^ lagrangeQueryCap jStar := by
    exact (Nat.le_succ _).trans
      (by simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos (lagrangeWidth jStar)) hc)
  unfold summaryLength
  rw [mul_comm m]
  exact Nat.mul_le_mul (hw.trans (Nat.le_mul_of_pos_left _ hd)) hq

/-- Per-region packed initialization fits the leaf preprocessing allowance. -/
theorem inverse_initial_time_le {W N R depth T d K : ℕ}
    (hW : 0 < W) (hN : N ≤ R) (hR : 0 < R) (hd : 0 < d) (hT : T ≤ K * d) :
    5 * packedWordCount W N + 16 + N * (depth * (T + 2) + 28) ≤
      (depth * (K + 2) + 49) * (d * R) := by
  have hwords := (packed_word_count_le hW N).trans hN
  have ht : T + 2 ≤ (K + 2) * d := by
    rw [Nat.add_mul]
    exact Nat.add_le_add hT (Nat.le_mul_of_pos_right _ hd)
  have hsteps : depth * (T + 2) + 28 ≤ (depth * (K + 2) + 28) * d := by
    rw [Nat.add_mul, mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left depth ht) (Nat.le_mul_of_pos_right _ hd)
  have hfix : 5 * packedWordCount W N + 16 ≤ 21 * (d * R) := by
    have hrd : R ≤ d * R := Nat.le_mul_of_pos_left _ hd
    have hone : 1 ≤ d * R := Nat.mul_pos hd hR
    omega
  calc
    _ ≤ 21 * (d * R) + R * ((depth * (K + 2) + 28) * d) :=
      Nat.add_le_add hfix (Nat.mul_le_mul hN hsteps)
    _ = _ := by ring

end DesignPIR.Lib.TreeServers
