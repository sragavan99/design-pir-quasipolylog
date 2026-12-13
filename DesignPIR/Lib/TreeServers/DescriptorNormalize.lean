import CslibFrontier.Computability.WordRAM.BoundedExec
import CslibFrontier.Computability.WordRAM.ListArray

/-! Convert a decoded component and its path geometry to the record descriptor
used by both tree server routines. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM

/-- The geometry row. The positions begin at a separate word address. -/
structure DescriptorGeometry where
  valid : ℕ
  sharedMask : ℕ
  recordWidth : ℕ
  positionBase : ℕ
  positionCount : ℕ

def DescriptorGeometry.words (row : DescriptorGeometry) : List ℕ :=
  [row.valid, row.sharedMask, row.recordWidth, row.positionBase, row.positionCount]

/-- The word order used by forward projection and guarded inversion. -/
def descriptorWords (component : Fin 6 → ℕ) (row : DescriptorGeometry) : List ℕ :=
  [row.sharedMask, component 5, row.recordWidth, component 1, row.positionBase, row.positionCount]

private def normalizeSource (row : Fin 2) : Fin 6 := row.castAdd 4

private def copyDescriptorField (row : Fin 2) (src dst : ℕ) : Code Basis.standard 6 :=
  .seq (.op (.const 3 src)) <|
  .seq (.op (.bin .add 3 (normalizeSource row) 3)) <|
  .seq (.op (.load 4 3)) <|
  .seq (.op (.const 3 dst)) <|
  .seq (.op (.bin .add 3 2 3)) (.op (.store 3 4))

private def copyDescriptorFields (dst : ℕ) : List (Fin 2 × ℕ) → Code Basis.standard 6
  | [] => .op (.copy 5 5)
  | (row, src) :: rest =>
    .seq (copyDescriptorField row src dst) (copyDescriptorFields (dst + 1) rest)

private def descriptorFields : List (Fin 2 × ℕ) :=
  [(1, 1), (0, 5), (1, 2), (0, 1), (1, 3), (1, 4)]

/-- Registers 0–2 hold the component, geometry and output bases. Register 5
returns the geometry validity word. A zero validity word leaves the output untouched. -/
def descriptorNormalizeCode : Code Basis.standard 6 :=
  .seq (.op (.load 5 1)) <|
  .seq (.op (.const 3 1)) <|
    .branch (.eq 5 3) (copyDescriptorFields 0 descriptorFields) (.op (.copy 5 5))

private theorem descriptor_idle_execBounded {W L : ℕ} {x : Data 6} :
    ExecBounded W L (.op (.copy 5 5) : Code Basis.standard 6) x x 1 := by
  have h : x.set 5 (x.regs 5) = x := Data.ext (Function.update_eq_self _ _) rfl
  simpa only [h] using (ExecBounded.copy (B := Basis.standard) (w := W) (L := L)
    (d := 5) (s := 5) (x := x))

private theorem copy_descriptor_field_execBounded {W L src dst : ℕ} {row : Fin 2} {x : Data 6}
    (hSource : x.regs (normalizeSource row) + src < L) (hDest : x.regs 2 + dst < L)
    (hFitSource : Fits W (x.regs (normalizeSource row) + src))
    (hFitDest : Fits W (x.regs 2 + dst)) :
    ∃ y, ExecBounded W L (copyDescriptorField row src dst) x y 6 ∧
      y.mem = Function.update x.mem (x.regs 2 + dst) (x.mem (x.regs (normalizeSource row) + src)) ∧
      ∀ reg, reg ≠ 3 → reg ≠ 4 → y.regs reg = x.regs reg := by
  let source := x.regs (normalizeSource row) + src
  let target := x.regs 2 + dst
  let a := x.set 3 src
  let b := a.set 3 source
  let c := b.set 4 (x.mem source)
  let d := c.set 3 dst
  let e := d.set 3 target
  let y := e.write target (x.mem source)
  have h3 : normalizeSource row ≠ 3 := by
    intro eq
    have h := congrArg Fin.val eq
    change row.val = 3 at h
    exact (by omega : row.val ≠ 3) h
  have ha : ExecBounded W L (.op (.const 3 src) : Code Basis.standard 6) x a 1 :=
    ExecBounded.const (hFitSource.of_le (Nat.le_add_left ..))
  have hb : ExecBounded W L (.op (.bin .add 3 (normalizeSource row) 3) : Code Basis.standard 6) a b 1 := by
    have hValue : BinOp.add.eval (a.regs (normalizeSource row)) (a.regs 3) = source := by
      simp [a, Data.set, h3, BinOp.eval, source]
    simpa only [hValue, b] using
      (ExecBounded.bin (f := .add) (L := L) (d := 3) (i := normalizeSource row) (j := 3) (x := a)
        (by rw [hValue]; exact hFitSource))
  have hc : ExecBounded W L (.op (.load 4 3) : Code Basis.standard 6) b c 1 := by
    simpa [b, a, c, Data.set_regs, Data.set_mem] using
      (ExecBounded.load (B := Basis.standard) (w := W) (x := b) (d := 4) (a := 3)
        (L := L) (by simpa [b, Data.set_regs] using hSource))
  have hd : ExecBounded W L (.op (.const 3 dst) : Code Basis.standard 6) c d 1 :=
    ExecBounded.const (hFitDest.of_le (Nat.le_add_left ..))
  have he : ExecBounded W L (.op (.bin .add 3 2 3) : Code Basis.standard 6) d e 1 := by
    have hValue : BinOp.add.eval (d.regs 2) (d.regs 3) = target := by
      simp [d, c, b, a, Data.set, BinOp.eval, target]
    simpa only [hValue, e] using
      (ExecBounded.bin (f := .add) (L := L) (d := 3) (i := 2) (j := 3) (x := d)
        (by rw [hValue]; exact hFitDest))
  have hy : ExecBounded W L (.op (.store 3 4) : Code Basis.standard 6) e y 1 := by
    simpa [y, e, d, c, b, a, Data.set_regs] using
      (ExecBounded.store (B := Basis.standard) (w := W) (x := e) (s := 4) (a := 3)
        (L := L) (by simpa [e, Data.set_regs] using hDest))
  refine ⟨y, ha.seq (hb.seq (hc.seq (hd.seq (he.seq hy)))), rfl, fun reg hreg3 hreg4 => ?_⟩
  simp [y, e, d, c, b, a, Data.set, hreg3, hreg4]

private theorem copy_descriptor_fields_execBounded {W L dst : ℕ}
    (fields : List (Fin 2 × ℕ)) {x : Data 6}
    (hSources : ∀ f ∈ fields,
      let addr := x.regs (normalizeSource f.1) + f.2
      addr < L ∧ Fits W addr ∧ (addr < x.regs 2 + dst ∨ x.regs 2 + dst + fields.length ≤ addr))
    (hDest : ∀ i < fields.length, x.regs 2 + dst + i < L ∧ Fits W (x.regs 2 + dst + i)) :
    ∃ y, ExecBounded W L (copyDescriptorFields dst fields) x y (6 * fields.length + 1) ∧
      Block.HoldsList (x.regs 2 + dst)
        (fields.map fun f => x.mem (x.regs (normalizeSource f.1) + f.2)) y.mem ∧
      (∀ addr, addr < x.regs 2 + dst ∨ x.regs 2 + dst + fields.length ≤ addr →
        y.mem addr = x.mem addr) ∧
      ∀ reg, reg ≠ 3 → reg ≠ 4 → y.regs reg = x.regs reg := by
  induction fields generalizing x dst with
  | nil =>
    exact ⟨x, descriptor_idle_execBounded, Block.holdsList_nil (x.regs 2 + dst) x.mem,
      fun _ _ => rfl, fun _ _ _ => rfl⟩
  | cons field rest ih =>
    obtain ⟨sourceBound, sourceFits, _⟩ := hSources field (by simp)
    obtain ⟨destBound, destFits⟩ := hDest 0 (by simp)
    simp only [Nat.add_zero] at destBound destFits
    obtain ⟨a, ha, haMem, haRegs⟩ := copy_descriptor_field_execBounded
      sourceBound destBound sourceFits destFits
    have ha2 := haRegs 2 (by decide) (by decide)
    have haSource (row : Fin 2) : a.regs (normalizeSource row) = x.regs (normalizeSource row) := by
      apply haRegs
      · intro eq
        have h := congrArg Fin.val eq
        change row.val = 3 at h
        omega
      · intro eq
        have h := congrArg Fin.val eq
        change row.val = 4 at h
        omega
    have hTail f (hf : f ∈ rest) := hSources f (List.mem_cons_of_mem _ hf)
    have hTailSources (f : Fin 2 × ℕ) (hf : f ∈ rest) :
        let addr := a.regs (normalizeSource f.1) + f.2
        addr < L ∧ Fits W addr ∧ (addr < a.regs 2 + (dst + 1) ∨
          a.regs 2 + (dst + 1) + rest.length ≤ addr) := by
      dsimp only
      rw [haSource, ha2]
      obtain ⟨hb, hp, hd⟩ := hTail f hf
      simp only [List.length_cons] at hd
      exact ⟨hb, hp, hd.imp (by omega) (by omega)⟩
    have hTailDest i (hi : i < rest.length) :
        a.regs 2 + (dst + 1) + i < L ∧ Fits W (a.regs 2 + (dst + 1) + i) := by
      rw [ha2, show x.regs 2 + (dst + 1) + i = x.regs 2 + dst + (i + 1) by omega]
      exact hDest (i + 1) (by simp; omega)
    obtain ⟨y, hy, hyList, hyMem, hyRegs⟩ := ih hTailSources hTailDest
    have hTailWords :
        (rest.map fun f => a.mem (a.regs (normalizeSource f.1) + f.2)) =
          (rest.map fun f => x.mem (x.regs (normalizeSource f.1) + f.2)) := by
      apply List.map_congr_left
      intro f hf
      rw [haSource, haMem, Function.update_of_ne]
      obtain ⟨_, _, h⟩ := hTail f hf
      simp only [List.length_cons] at h
      omega
    refine ⟨y, ?_, ?_, ?_, fun reg h3 h4 => (hyRegs reg h3 h4).trans (haRegs reg h3 h4)⟩
    · exact (ha.seq hy).mono (by simp; omega)
    · rw [List.map_cons, Block.holdsList_cons_iff]
      rw [ha2, hTailWords] at hyList
      refine ⟨?_, by simpa only [Nat.add_assoc] using hyList⟩
      rw [hyMem _ (Or.inl (by omega)), haMem, Function.update_self]
    · intro addr h
      simp only [List.length_cons] at h
      rw [hyMem addr (h.imp (by omega) (by omega)), haMem, Function.update_of_ne (by omega)]

/-- Address and representation premises at the call site. The source rows
may be placed in either order. Each fits below the memory frontier, as does
the disjoint destination row. -/
structure DescriptorNormalizeCall (W L : ℕ) (component : Fin 6 → ℕ)
    (geometry : DescriptorGeometry) (x : Data 6) : Prop where
  componentRow : ∀ i : Fin 6, x.mem (x.regs 0 + i.val) = component i
  geometryRow : Block.HoldsList (x.regs 1) geometry.words x.mem
  componentBound : x.regs 0 + 5 < L
  geometryBound : x.regs 1 + 4 < L
  outputBound : x.regs 2 + 5 < L
  componentFits : Fits W (x.regs 0 + 5)
  geometryFits : Fits W (x.regs 1 + 4)
  outputFits : Fits W (x.regs 2 + 5)
  componentSeparate : x.regs 0 + 6 ≤ x.regs 2 ∨ x.regs 2 + 6 ≤ x.regs 0
  geometrySeparate : x.regs 1 + 5 ≤ x.regs 2 ∨ x.regs 2 + 6 ≤ x.regs 1

/-- Evaluate one descriptor. This writes only the six destination words on
success and preserves the whole memory on rejection. The three base
registers and the loaded validity word are available to the caller. -/
theorem descriptor_normalize_code_execBounded {W L : ℕ} {component : Fin 6 → ℕ}
    {geometry : DescriptorGeometry} {x : Data 6} (call : DescriptorNormalizeCall W L component geometry x) :
    ∃ y, ExecBounded W L descriptorNormalizeCode x y 40 ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧
      y.regs 5 = geometry.valid ∧
      (geometry.valid = 1 → Block.HoldsList (x.regs 2) (descriptorWords component geometry) y.mem) ∧
      (geometry.valid ≠ 1 → y.mem = x.mem) ∧
      ∀ addr, addr < x.regs 2 ∨ x.regs 2 + 6 ≤ addr → y.mem addr = x.mem addr := by
  let a := x.set 5 geometry.valid
  let b := a.set 3 1
  have hFlag : x.mem (x.regs 1) = geometry.valid := by
    simpa [DescriptorGeometry.words] using
      call.geometryRow.get 0 (by simp [DescriptorGeometry.words])
  have ha : ExecBounded W L (.op (.load 5 1) : Code Basis.standard 6) x a 1 := by
    simpa only [a, hFlag] using
      (ExecBounded.load (B := Basis.standard) (w := W) (L := L) (x := x) (d := 5) (a := 1)
        (by have := call.geometryBound; omega))
  have hb : ExecBounded W L (.op (.const 3 1) : Code Basis.standard 6) a b 1 :=
    ExecBounded.const (call.outputFits.of_le (by omega))
  have hInputs : b.regs 0 = x.regs 0 ∧ b.regs 1 = x.regs 1 ∧ b.regs 2 = x.regs 2 ∧
      b.regs 5 = geometry.valid ∧ b.mem = x.mem := by
    simp [a, b, Data.set]
  obtain ⟨h0, h1, h2, h5, hMem⟩ := hInputs
  have h3 : b.regs 3 = 1 := by simp [b, Data.set]
  have hValid : (.eq 5 3 : Cond 6).Holds b ↔ geometry.valid = 1 := by
    simp [Cond.holds_eq, h5, h3]
  by_cases h : geometry.valid = 1
  · have hSource (f : Fin 2 × ℕ) (hf : f ∈ descriptorFields) :
        let addr := b.regs (normalizeSource f.1) + f.2
        addr < L ∧ Fits W addr ∧ (addr < b.regs 2 + 0 ∨
          b.regs 2 + 0 + descriptorFields.length ≤ addr) := by
      have hComponent (offset : ℕ) (ho : offset ≤ 5) :
          x.regs 0 + offset < L ∧ Fits W (x.regs 0 + offset) ∧
            (x.regs 0 + offset < x.regs 2 ∨ x.regs 2 + 6 ≤ x.regs 0 + offset) :=
        ⟨(Nat.add_le_add_left ho _).trans_lt call.componentBound,
          call.componentFits.of_le (Nat.add_le_add_left ho _), call.componentSeparate.imp (by omega) (by omega)⟩
      have hGeometry (offset : ℕ) (ho : offset ≤ 4) :
          x.regs 1 + offset < L ∧ Fits W (x.regs 1 + offset) ∧
            (x.regs 1 + offset < x.regs 2 ∨ x.regs 2 + 6 ≤ x.regs 1 + offset) :=
        ⟨(Nat.add_le_add_left ho _).trans_lt call.geometryBound,
          call.geometryFits.of_le (Nat.add_le_add_left ho _), call.geometrySeparate.imp (by omega) (by omega)⟩
      simp only [descriptorFields, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
      | exact h0.symm ▸ h2.symm ▸ hComponent _ (by decide)
      | exact h1.symm ▸ h2.symm ▸ hGeometry _ (by decide)
    have hDest (i : ℕ) (hi : i < descriptorFields.length) :
        b.regs 2 + 0 + i < L ∧ Fits W (b.regs 2 + 0 + i) := by
      rw [h2, Nat.add_zero]
      have hi' : i ≤ 5 := by simpa [descriptorFields, Nat.lt_succ_iff] using hi
      exact ⟨(Nat.add_le_add_left hi' _).trans_lt call.outputBound,
        call.outputFits.of_le (Nat.add_le_add_left hi' _)⟩
    obtain ⟨y, hy, hyList, hyMem, hyRegs⟩ := copy_descriptor_fields_execBounded
      descriptorFields hSource hDest
    have hMapped :
        (descriptorFields.map fun f => b.mem (b.regs (normalizeSource f.1) + f.2)) =
          descriptorWords component geometry := by
      have hg (i : ℕ) (hi : i < geometry.words.length) := call.geometryRow.get i hi
      change [b.mem (b.regs 1 + 1), b.mem (b.regs 0 + 5), b.mem (b.regs 1 + 2),
        b.mem (b.regs 0 + 1), b.mem (b.regs 1 + 3), b.mem (b.regs 1 + 4)] = _
      rw [h0, h1, hMem, hg 1 (by simp [DescriptorGeometry.words]),
        hg 2 (by simp [DescriptorGeometry.words]), hg 3 (by simp [DescriptorGeometry.words]),
        hg 4 (by simp [DescriptorGeometry.words])]
      rw [show x.mem (x.regs 0 + 5) = component 5 from call.componentRow 5,
        show x.mem (x.regs 0 + 1) = component 1 from call.componentRow 1]
      rfl
    refine ⟨y, ha.seq (hb.seq (hy.branch_pos (hValid.mpr h))),
      (hyRegs 0 (by decide) (by decide)).trans h0, (hyRegs 1 (by decide) (by decide)).trans h1,
      (hyRegs 2 (by decide) (by decide)).trans h2, (hyRegs 5 (by decide) (by decide)).trans h5,
      fun _ => ?_, fun hh => (hh h).elim, fun addr hd => ?_⟩
    · simpa only [h2, Nat.add_zero, hMapped] using hyList
    · rw [hyMem addr, hMem]
      simpa only [h2, Nat.add_zero, show descriptorFields.length = 6 from rfl] using hd
  · have hy : ExecBounded W L (.op (.copy 5 5) : Code Basis.standard 6) b b 1 :=
      descriptor_idle_execBounded
    exact ⟨b, (ha.seq (hb.seq (hy.branch_neg (h ∘ hValid.mp)))).mono (by decide),
      h0, h1, h2, h5, fun hh => (h hh).elim, fun _ => hMem, fun addr _ => congrFun hMem addr⟩

end DesignPIR.Lib.TreeServers
