import CslibFrontier.Computability.WordRAM.BoundedExec

/-! Run an existing bounded routine with its scratch memory moved past the common database. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM

variable {r : ℕ}

/-- The number of physical addresses reserved for the rest of the common database. -/
def gapSizeReg : Fin (r + 3) := ⟨r, by omega⟩

/-- The first address reserved for the rest of the common database. -/
def gapStartReg : Fin (r + 3) := ⟨r + 1, by omega⟩

/-- Scratch register for each translated address. -/
def gapAddressReg : Fin (r + 3) := Fin.last (r + 2)

private theorem castAdd_ne_base (i : Fin r) : i.castAdd 3 ≠ gapSizeReg := by
  intro h
  exact (Nat.ne_of_lt i.isLt) (congrArg Fin.val h)

private theorem castAdd_ne_address (i : Fin r) : i.castAdd 3 ≠ gapAddressReg := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = r + 2 at hv
  omega

private theorem base_ne_address : (gapSizeReg : Fin (r + 3)) ≠ gapAddressReg := by
  intro he
  have hv := congrArg Fin.val he
  change r = r + 2 at hv
  omega

private theorem castAdd_ne_gap_start (i : Fin r) : i.castAdd 3 ≠ gapStartReg := by
  intro h
  have hval : i.val = r + 1 := congrArg Fin.val h
  omega

private theorem gap_start_ne_address : (gapStartReg : Fin (r + 3)) ≠ gapAddressReg := by
  intro h
  have hval : r + 1 = r + 2 := congrArg Fin.val h
  omega

/-- Keep addresses below the virtual output start and shift the rest past the common input. -/
def addressWithGap (start size a : ℕ) : ℕ :=
  if a < start then a else a + size

theorem addressWithGap_injective (start size : ℕ) : (addressWithGap start size).Injective := by
  intro a b h
  unfold addressWithGap at h
  split at h <;> split at h <;> omega

theorem addressWithGap_lt {start size a L : ℕ} (h : a < L) :
    addressWithGap start size a < L + size := by
  unfold addressWithGap
  split <;> omega

private theorem addressWithGap_avoids_gap {start size a u : ℕ} (h₁ : start ≤ u)
    (h₂ : u < start + size) : u ≠ addressWithGap start size a := by
  unfold addressWithGap
  split <;> omega

private def gapAddressCode (a : Fin r) : Code Basis.standard (r + 3) :=
  .branch (.lt (a.castAdd 3) gapStartReg) (.op (.copy gapAddressReg (a.castAdd 3)))
    (.op (.bin .add gapAddressReg (a.castAdd 3) gapSizeReg))

private def gapOp : Op Basis.standard r → Code Basis.standard (r + 3)
  | .load d a =>
      .seq (gapAddressCode a) (.op (.load (d.castAdd 3) gapAddressReg))
  | .store a s =>
      .seq (gapAddressCode a) (.op (.store gapAddressReg (s.castAdd 3)))
  | o => .op (o.rename (Fin.castAdd 3))

/-- Map the routine's loads and stores past the inserted memory gap. Register computations
and word widths are shared with the original routine. -/
def codeWithMemoryGap : Code Basis.standard r → Code Basis.standard (r + 3)
  | .op o => gapOp o
  | .seq a b => .seq (codeWithMemoryGap a) (codeWithMemoryGap b)
  | .branch c a b => .branch (c.rename (Fin.castAdd 3)) (codeWithMemoryGap a) (codeWithMemoryGap b)
  | .loop c a => .loop (c.rename (Fin.castAdd 3)) (codeWithMemoryGap a)
  | .rand d s => .rand (d.castAdd 3) (s.castAdd 3)

/-- The embedded registers and translated memory agree with the original data. -/
structure MemoryGapMatches (start size L : ℕ) (x : Data r) (y : Data (r + 3)) : Prop where
  regs : ∀ i : Fin r, y.regs (i.castAdd 3) = x.regs i
  mem : ∀ a < L, y.mem (addressWithGap start size a) = x.mem a
  start_eq : y.regs gapStartReg = start
  size_eq : y.regs gapSizeReg = size

namespace MemoryGapMatches

variable {start size L : ℕ} {x : Data r} {y : Data (r + 3)}

/-- Setting a corresponding pair of registers preserves the memory translation. -/
theorem set (h : MemoryGapMatches start size L x y) (i : Fin r) (v : ℕ) :
    MemoryGapMatches start size L (x.set i v) (y.set (i.castAdd 3) v) := by
  refine ⟨?_, h.mem, ?_, ?_⟩
  · intro j
    by_cases hji : j = i
    · subst j
      simp [Data.set]
    · have hc : j.castAdd 3 ≠ i.castAdd 3 := fun he => hji (Fin.castAdd_injective _ _ he)
      simpa [Data.set, hji, hc] using h.regs j
  · simpa [Data.set, (castAdd_ne_gap_start i).symm] using h.start_eq
  · simpa [Data.set, (castAdd_ne_base i).symm] using h.size_eq

private theorem temp (h : MemoryGapMatches start size L x y) (v : ℕ) :
    MemoryGapMatches start size L x (y.set gapAddressReg v) := by
  exact ⟨fun i => by simpa [Data.set, castAdd_ne_address] using h.regs i,
    h.mem, by simpa [Data.set, gap_start_ne_address] using h.start_eq,
    by simpa [Data.set, base_ne_address] using h.size_eq⟩

private theorem write (h : MemoryGapMatches start size L x y) (a v : ℕ) :
    MemoryGapMatches start size L (x.write a v) (y.write (addressWithGap start size a) v) := by
  refine ⟨h.regs, ?_, h.start_eq, h.size_eq⟩
  intro j hj
  by_cases he : j = a
  · subst j
    simp [Data.write]
  · have hh : addressWithGap start size j ≠ addressWithGap start size a :=
      fun hh => he (addressWithGap_injective start size hh)
    simpa [Data.write, he, hh] using h.mem j hj

private theorem holds (h : MemoryGapMatches start size L x y) (c : Cond r) :
    (c.rename (Fin.castAdd 3)).Holds y ↔ c.Holds x := by
  cases c <;> simp only [Cond.rename, Cond.Holds, h.regs]

end MemoryGapMatches

private theorem execBounded_gapOp {W start size L : ℕ} {o : Op Basis.standard r}
    {x x' : Data r} {y : Data (r + 3)}
    (hb : o.BoundedAccess L x) (he : o.eval W x = some x')
    (hfit : L + size ≤ 2 ^ W) (hxy : MemoryGapMatches start size L x y) :
    ∃ y', ExecBounded W (L + size) (gapOp o) y y' 4 ∧ MemoryGapMatches start size L x' y' ∧
      ∀ a, (start ≤ a ∧ a < start + size) ∨ L + size ≤ a → y'.mem a = y.mem a := by
  have addressStep (a : Fin r) (ha : x.regs a < L) :
      ExecBounded W (L + size) (gapAddressCode a)
        y (y.set gapAddressReg (addressWithGap start size (x.regs a))) 3 := by
    by_cases h : x.regs a < start
    · have hc : (Cond.lt (a.castAdd 3) gapStartReg).Holds y := by
        rwa [Cond.holds_lt, hxy.regs, hxy.start_eq]
      simpa only [gapAddressCode, addressWithGap, ite_eq_left h, hxy.regs] using
        (ExecBounded.branch_pos hc (ExecBounded.copy (w := W) (L := L + size)
          (B := Basis.standard) (x := y) (d := gapAddressReg) (s := a.castAdd 3))).mono
          (by decide : 1 + 1 ≤ 3)
    · have hc : ¬ (Cond.lt (a.castAdd 3) gapStartReg).Holds y := by
        rwa [Cond.holds_lt, hxy.regs, hxy.start_eq]
      have hAddr : Fits W (x.regs a + size) := (Nat.add_lt_add_right ha _).trans_le hfit
      have hAdd : Fits W (BinOp.add.eval (y.regs (a.castAdd 3)) (y.regs gapSizeReg)) := by
        simpa only [BinOp.eval, hxy.regs, hxy.size_eq] using hAddr
      simpa only [gapAddressCode, addressWithGap, ite_eq_right h, BinOp.eval, hxy.regs, hxy.size_eq] using
        (ExecBounded.branch_neg hc (ExecBounded.bin (f := .add) (x := y) (d := gapAddressReg)
          (i := a.castAdd 3) (j := gapSizeReg) hAdd))
  cases o with
  | const d v =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.1 he
    exact ⟨_, (ExecBounded.const hv).mono (by decide), hxy.set d v, fun _ _ => rfl⟩
  | copy d s =>
    simp only [Op.eval, Option.some.injEq] at he
    subst x'
    refine ⟨_, ?_, hxy.set d (x.regs s), fun _ _ => rfl⟩
    simpa only [gapOp, Op.rename, hxy.regs s] using
      (ExecBounded.copy (w := W) (L := L + size) (B := Basis.standard) (d := d.castAdd 3)
        (s := s.castAdd 3) (x := y)).mono (by decide : 1 ≤ 4)
  | alu f d args =>
    obtain ⟨v, hf, hv, rfl⟩ := Op.eval_alu_eq_some.1 he
    have hargs : y.regs ∘ (Fin.castAdd 3 ∘ args) = x.regs ∘ args := by
      funext i
      exact hxy.regs (args i)
    exact ⟨_, (ExecBounded.alu (by rw [hargs]; exact hf) hv).mono (by decide),
      hxy.set d v, fun _ _ => rfl⟩
  | load d a =>
    simp only [Op.eval, Option.some.injEq] at he
    subst x'
    have ha : x.regs a < L := hb
    let z := y.set gapAddressReg (addressWithGap start size (x.regs a))
    have hz : MemoryGapMatches start size L x z := hxy.temp _
    have hzAddr : z.regs gapAddressReg = addressWithGap start size (x.regs a) := by simp [z, Data.set]
    have hload : ExecBounded (B := Basis.standard) W (L + size) (.op (.load (d.castAdd 3) gapAddressReg))
        z (z.set (d.castAdd 3) (x.mem (x.regs a))) 1 := by
      simpa only [hzAddr, hz.mem _ ha] using
        (ExecBounded.load (w := W) (B := Basis.standard) (d := d.castAdd 3) (x := z)
          (show z.regs gapAddressReg < L + size by rw [hzAddr]; exact addressWithGap_lt ha))
    exact ⟨_, (addressStep a ha).seq hload, hz.set d _, fun _ _ => rfl⟩
  | store a s =>
    simp only [Op.eval, Option.some.injEq] at he
    subst x'
    have ha : x.regs a < L := hb
    let z := y.set gapAddressReg (addressWithGap start size (x.regs a))
    have hz : MemoryGapMatches start size L x z := hxy.temp _
    have hzAddr : z.regs gapAddressReg = addressWithGap start size (x.regs a) := by simp [z, Data.set]
    have hstore : ExecBounded (B := Basis.standard) W (L + size) (.op (.store gapAddressReg (s.castAdd 3)))
        z (z.write (addressWithGap start size (x.regs a)) (x.regs s)) 1 := by
      simpa only [hzAddr, hz.regs s] using
        (ExecBounded.store (w := W) (B := Basis.standard) (s := s.castAdd 3) (x := z)
          (show z.regs gapAddressReg < L + size by rw [hzAddr]; exact addressWithGap_lt ha))
    refine ⟨_, (addressStep a ha).seq hstore, hz.write _ _, ?_⟩
    intro j hj
    have hne : j ≠ addressWithGap start size (x.regs a) := by
      rcases hj with h | h
      · exact addressWithGap_avoids_gap h.1 h.2
      · exact fun he => (not_le_of_gt (addressWithGap_lt (start := start) (size := size) ha)) (he ▸ h)
    exact Function.update_of_ne hne _ _

private theorem execBoundedExact_memory_gap {W start size L steps : ℕ} {c : Code Basis.standard r}
    {x x' : Data r} (he : ExecBoundedExact W L c x x' steps)
    (hfit : L + size ≤ 2 ^ W) {y : Data (r + 3)} (hxy : MemoryGapMatches start size L x y) :
    ∃ y', ExecBounded W (L + size) (codeWithMemoryGap c) y y' (4 * steps) ∧
      MemoryGapMatches start size L x' y' ∧
      ∀ a, (start ≤ a ∧ a < start + size) ∨ L + size ≤ a → y'.mem a = y.mem a := by
  induction he generalizing y with
  | op hb ho => exact execBounded_gapOp hb ho hfit hxy
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨z, hz, hzm, hzf⟩ := ih₁ hxy
    obtain ⟨z', hz', hz'm, hz'f⟩ := ih₂ hzm
    exact ⟨z', (hz.seq hz').mono (by omega), hz'm, fun a ha => (hz'f a ha).trans (hzf a ha)⟩
  | branch_pos hp _ ih =>
    obtain ⟨z, hz, hzm, hzf⟩ := ih hxy
    exact ⟨z, (ExecBounded.branch_pos ((hxy.holds _).2 hp) hz).mono (by omega), hzm, hzf⟩
  | branch_neg hp _ ih =>
    obtain ⟨z, hz, hzm, hzf⟩ := ih hxy
    exact ⟨z, (ExecBounded.branch_neg (fun h => hp ((hxy.holds _).1 h)) hz).mono (by omega),
      hzm, hzf⟩
  | loop_exit hp =>
    exact ⟨y, (ExecBounded.loop_exit (fun h => hp ((hxy.holds _).1 h))).mono (by omega),
      hxy, fun _ _ => rfl⟩
  | loop_iter hp _ _ ih₁ ih₂ =>
    obtain ⟨z, hz, hzm, hzf⟩ := ih₁ hxy
    obtain ⟨z', hz', hz'm, hz'f⟩ := ih₂ hzm
    exact ⟨z', (ExecBounded.loop_iter ((hxy.holds _).2 hp) hz hz').mono (by omega),
      hz'm, fun a ha => (hz'f a ha).trans (hzf a ha)⟩

/-- Run a bounded routine with a gap in its address space. This preserves the words
in the gap and bounds each translated access by the enlarged frontier. -/
theorem execBounded_memory_gap {W start size L T : ℕ} {c : Code Basis.standard r} {x x' : Data r}
    (he : ExecBounded W L c x x' T) (hfit : L + size ≤ 2 ^ W)
    {y : Data (r + 3)} (hxy : MemoryGapMatches start size L x y) :
    ∃ y', ExecBounded W (L + size) (codeWithMemoryGap c) y y' (4 * T) ∧
      MemoryGapMatches start size L x' y' ∧
      ∀ a, (start ≤ a ∧ a < start + size) ∨ L + size ≤ a → y'.mem a = y.mem a := by
  obtain ⟨steps, hsteps, hex⟩ := he
  obtain ⟨y', hy', hm, hframe⟩ := execBoundedExact_memory_gap hex hfit hxy
  exact ⟨y', hy'.mono (Nat.mul_le_mul_left 4 hsteps), hm, hframe⟩

end DesignPIR.Lib.RTreeTime
