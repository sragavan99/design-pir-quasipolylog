import DesignPIR.Lib.TreeClient.Monomial
import DesignPIR.Lib.TreeMain.BoundedCalls
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! Fill the leaf's terminal-major pointer table with independently produced coefficient rows. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM TreeClient

private def terminalRowsSetup : Code Basis.standard 11 :=
  .seq (.op (.bin .mul 10 0 1)) <| .seq (.op (.const 4 0)) (.op (.const 8 1))

private def terminalRowsDecode : Code Basis.standard 11 :=
  .seq (.op (.bin .div 5 4 1)) (.op (.bin .mod 6 4 1))

private def terminalRowsAddress : Code Basis.standard 11 := .op (.bin .add 9 2 4)

private def terminalRowsCommit : Code Basis.standard 11 :=
  .seq terminalRowsAddress <| .seq (.op (.store 9 7)) (.op (.bin .add 4 4 8))

private def terminalRowsBody {r : ℕ} (bank : Fin 11 → Fin r) (emit : Code Basis.standard r) :
    Code Basis.standard r :=
  .seq (terminalRowsDecode.rename bank) (.seq emit (terminalRowsCommit.rename bank))

/-- Registers 0–3 in the supplied bank hold the block count, block width, table
base and row allocation frontier. Each callback receives the block and bit ordinals
in slots 5 and 6, returns a row pointer in slot 7 and advances the frontier in slot 3. -/
def terminalQueryRowsCode {r : ℕ} (bank : Fin 11 → Fin r) (emit : Code Basis.standard r) :
    Code Basis.standard r :=
  .seq (terminalRowsSetup.rename bank) (.loop (.lt (bank 4) (bank 10)) (terminalRowsBody bank emit))

/-- Cost including setup, ordinal decoding, pointer stores and loop control. -/
def terminalQueryRowsCost (d μ T : ℕ) : ℕ := 5 + (d * μ) * (T + 7)

/-- Slots retained by the callback for the pointer-table iteration. -/
abbrev TerminalQueryRowLoopRegister (i : Fin 11) : Prop :=
  i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 8 ∨ i = 10

/-- The callback may use scratch above its incoming frontier. Its new row must
lie entirely below the returned frontier and all cells below the incoming frontier
are preserved. The frontier allowance grows by one row budget per ordinal.
Protected caller registers can supply its immutable inputs. -/
def TerminalQuerySizedRowCallback {r W L d μ : ℕ} (bank : Fin 11 → Fin r) (emit : Code Basis.standard r)
    (T tableBase initialFrontier rowBudget : ℕ) (protectedReg : Fin r → Prop) (reference : Data r)
    {rowLength : Fin d → Fin μ → ℕ}
    (coefficients : (ν : Fin d) → (bit : Fin μ) → Bits (rowLength ν bit)) : Prop :=
  ∀ (a : Data r) (ν : Fin d) (bit : Fin μ),
    let ordinal := ν.val * μ + bit.val
    a.regs (bank 5) = ν.val → a.regs (bank 6) = bit.val →
    initialFrontier ≤ a.regs (bank 3) →
    a.regs (bank 3) ≤ initialFrontier + ordinal * rowBudget →
    (∀ addr < tableBase, a.mem addr = reference.mem addr) →
    (∀ i, protectedReg i → a.regs i = reference.regs i) →
    ∃ b, ExecBounded W L emit a b T ∧
      a.regs (bank 3) ≤ b.regs (bank 7) ∧ b.regs (bank 7) + rowLength ν bit ≤ b.regs (bank 3) ∧
      b.regs (bank 3) ≤ initialFrontier + (ordinal + 1) * rowBudget ∧
      BitsAt (b.regs (bank 7)) b.mem (coefficients ν bit) ∧
      (∀ addr < a.regs (bank 3), b.mem addr = a.mem addr) ∧
      (∀ i, TerminalQueryRowLoopRegister i → b.regs (bank i) = a.regs (bank i)) ∧
      ∀ i, protectedReg i → b.regs i = a.regs i

/-- A row callback can also keep a specified set of memory cells fixed. -/
def TerminalQuerySizedRowCallbackFramed {r W L d μ : ℕ} (bank : Fin 11 → Fin r) (emit : Code Basis.standard r)
    (T tableBase initialFrontier rowBudget : ℕ) (protectedReg : Fin r → Prop) (protectedAddr : ℕ → Prop) (reference : Data r)
    {rowLength : Fin d → Fin μ → ℕ}
    (coefficients : (ν : Fin d) → (bit : Fin μ) → Bits (rowLength ν bit)) : Prop :=
  ∀ (a : Data r) (ν : Fin d) (bit : Fin μ),
    let ordinal := ν.val * μ + bit.val
    a.regs (bank 5) = ν.val → a.regs (bank 6) = bit.val →
    initialFrontier ≤ a.regs (bank 3) →
    a.regs (bank 3) ≤ initialFrontier + ordinal * rowBudget →
    (∀ addr, addr < tableBase ∨ protectedAddr addr → a.mem addr = reference.mem addr) →
    (∀ i, protectedReg i → a.regs i = reference.regs i) →
    ∃ b, ExecBounded W L emit a b T ∧
      a.regs (bank 3) ≤ b.regs (bank 7) ∧ b.regs (bank 7) + rowLength ν bit ≤ b.regs (bank 3) ∧
      b.regs (bank 3) ≤ initialFrontier + (ordinal + 1) * rowBudget ∧
      BitsAt (b.regs (bank 7)) b.mem (coefficients ν bit) ∧
      (∀ addr, addr < a.regs (bank 3) ∨ protectedAddr addr → b.mem addr = a.mem addr) ∧
      (∀ i, TerminalQueryRowLoopRegister i → b.regs (bank i) = a.regs (bank i)) ∧
      ∀ i, protectedReg i → b.regs i = a.regs i

/-- The ordinary callback has an empty additional memory frame. -/
theorem TerminalQuerySizedRowCallback.toFramed {r W L d μ : ℕ}
    {bank : Fin 11 → Fin r} {emit : Code Basis.standard r} {T tableBase initialFrontier rowBudget : ℕ}
    {protectedReg : Fin r → Prop} {reference : Data r}
    {rowLength : Fin d → Fin μ → ℕ}
    {coefficients : (ν : Fin d) → (bit : Fin μ) → Bits (rowLength ν bit)}
    (h : TerminalQuerySizedRowCallback (W := W) (L := L) bank emit T
      tableBase initialFrontier rowBudget protectedReg reference coefficients) :
    TerminalQuerySizedRowCallbackFramed (W := W) (L := L) bank emit T
      tableBase initialFrontier rowBudget protectedReg (fun _ => False) reference coefficients := by
  intro a ν bit
  dsimp only
  intro hBlock hBit hLow hHigh hMem hRegs
  obtain ⟨b, hb, hbLow, hbEnd, hbHigh, hbRow, hbMem, hbLoop, hbRegs⟩ :=
    h a ν bit hBlock hBit hLow hHigh (fun addr ha => hMem addr (Or.inl ha)) hRegs
  exact ⟨b, hb, hbLow, hbEnd, hbHigh, hbRow,
    fun addr ha => hbMem addr (ha.resolve_right id), hbLoop, hbRegs⟩

private theorem terminal_rows_setup_exec {W L d μ : ℕ} {a : Data 11}
    (hW : 0 < W) (hCount : a.regs 0 = d) (hWidth : a.regs 1 = μ) (hTotal : Fits W (d * μ)) :
    ∃ b, ExecBounded W L terminalRowsSetup a b 3 ∧
      b.regs 4 = 0 ∧ b.regs 8 = 1 ∧ b.regs 10 = d * μ ∧ b.mem = a.mem := by
  have h0 := fits_zero W
  have h1 := fits_one hW.ne'
  obtain ⟨b, h, hPost⟩ : ∃ b, Exec W terminalRowsSetup a b 3 ∧
      b.regs 4 = 0 ∧ b.regs 8 = 1 ∧ b.regs 10 = d * μ ∧ b.mem = a.mem := by
    unfold terminalRowsSetup
    wram_exec [h0, h1, hCount, hWidth, hTotal]
    exact ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨b, ExecBounded.of_execWithin_regOnly (by decide) h.within, hPost⟩

private theorem terminal_rows_decode_exec {W L d μ : ℕ} {a : Data 11} (t : Fin (d * μ))
    (hWidth : a.regs 1 = μ) (hIndex : a.regs 4 = t.val) (hFit : Fits W t.val) :
    ∃ b, ExecBounded W L terminalRowsDecode a b 2 ∧
      b.regs 5 = (finProdFinEquiv.symm t).1.val ∧
      b.regs 6 = (finProdFinEquiv.symm t).2.val ∧ b.mem = a.mem := by
  have hDiv := hFit.of_le (Nat.div_le_self t.val μ)
  have hMod := hFit.of_le (Nat.mod_le t.val μ)
  obtain ⟨b, h, hPost⟩ : ∃ b, Exec W terminalRowsDecode a b 2 ∧
      b.regs 5 = (finProdFinEquiv.symm t).1.val ∧
      b.regs 6 = (finProdFinEquiv.symm t).2.val ∧ b.mem = a.mem := by
    unfold terminalRowsDecode
    wram_exec [hWidth, hIndex, hDiv, hMod]
    exact ⟨rfl, rfl, rfl⟩
  exact ⟨b, ExecBounded.of_execWithin_regOnly (by decide) h.within, hPost⟩

private theorem terminal_rows_commit_exec {W L base k ptr : ℕ} {a : Data 11}
    (hBase : a.regs 2 = base) (hIndex : a.regs 4 = k) (hPtr : a.regs 7 = ptr)
    (hOne : a.regs 8 = 1) (hAddress : Fits W (base + k)) (hBelow : base + k < L)
    (hNext : Fits W (k + 1)) :
    ∃ c, ExecBounded W L terminalRowsCommit a c 3 ∧
      c.regs 4 = k + 1 ∧ c.mem = Function.update a.mem (base + k) ptr := by
  let b := a.set 9 (base + k)
  let c := b.write (base + k) ptr
  have hb : ExecBounded W L terminalRowsAddress a b 1 := by
    have h : Fits W (BinOp.add.eval (a.regs 2) (a.regs 4)) := by
      simpa [BinOp.eval, hBase, hIndex] using hAddress
    unfold terminalRowsAddress
    simpa [b, BinOp.eval, hBase, hIndex] using (ExecBounded.bin (L := L) (d := 9) h)
  have hb9 : b.regs 9 = base + k := Data.set_regs_self ..
  have hb7 : b.regs 7 = ptr :=
    (Data.set_regs_of_ne (by decide : (7 : Fin 11) ≠ 9) (base + k)).trans hPtr
  have hc : ExecBounded W L (.op (.store 9 7) : Code Basis.standard 11) b c 1 := by
    simpa only [c, hb9, hb7] using
      (ExecBounded.store (x := b) (a := 9) (s := 7) (w := W) (L := L) (hb9.symm ▸ hBelow))
  have hc4 : c.regs 4 = k :=
    (Data.set_regs_of_ne (by decide : (4 : Fin 11) ≠ 9) (base + k)).trans hIndex
  have hc8 : c.regs 8 = 1 :=
    (Data.set_regs_of_ne (by decide : (8 : Fin 11) ≠ 9) (base + k)).trans hOne
  have ht : ExecBounded W L (.op (.bin .add 4 4 8)) c (c.set 4 (k + 1)) 1 := by
    have h : Fits W (BinOp.add.eval (c.regs 4) (c.regs 8)) := by
      simpa [BinOp.eval, hc4, hc8] using hNext
    simpa [BinOp.eval, hc4, hc8] using (ExecBounded.bin (L := L) (d := 4) h)
  exact ⟨_, hb.seq (hc.seq ht), Data.set_regs_self .., rfl⟩

/-- The callback contract for a table whose rows have one common dimension. -/
abbrev TerminalQueryRowCallback {r W L d μ N : ℕ}
    (bank : Fin 11 → Fin r) (emit : Code Basis.standard r)
    (T tableBase initialFrontier rowBudget : ℕ) (protectedReg : Fin r → Prop) (reference : Data r)
    (coefficients : Fin d → Fin μ → Bits N) : Prop :=
  TerminalQuerySizedRowCallback (W := W) (L := L) bank emit T tableBase initialFrontier rowBudget
    protectedReg reference (rowLength := fun _ _ => N) coefficients

/-- Produce the terminal-major table of row pointers. Previously produced rows
survive each callback and pointer store. The returned frontier bounds their endpoints. -/
theorem terminal_query_sized_rows_execBounded_framed {r W L d μ T tableBase initialFrontier rowBudget limit : ℕ}
    {x : Data r} (bank : Fin 11 → Fin r) (hBank : bank.Injective) (emit : Code Basis.standard r)
    (protectedReg : Fin r → Prop) (hProtected : ∀ i, ¬protectedReg (bank i))
    (protectedAddr : ℕ → Prop)
    (hProtectedAddr : ∀ addr, protectedAddr addr → addr < tableBase ∨ tableBase + d * μ ≤ addr)
    {rowLength : Fin d → Fin μ → ℕ}
    (coefficients : (ν : Fin d) → (bit : Fin μ) → Bits (rowLength ν bit))
    (hCallback : TerminalQuerySizedRowCallbackFramed (W := W) (L := L) bank emit T
      tableBase initialFrontier rowBudget protectedReg protectedAddr x coefficients)
    (hW : 0 < W) (hCount : x.regs (bank 0) = d) (hWidth : x.regs (bank 1) = μ)
    (hBase : x.regs (bank 2) = tableBase) (hFrontier : x.regs (bank 3) = initialFrontier)
    (hDisjoint : tableBase + d * μ ≤ initialFrontier)
    (hSpace : initialFrontier + (d * μ) * rowBudget ≤ limit)
    (hFit : Fits W limit) (hLimit : limit ≤ L) :
    ∃ y, ExecBounded W L (terminalQueryRowsCode bank emit) x y (terminalQueryRowsCost d μ T) ∧
      initialFrontier ≤ y.regs (bank 3) ∧ y.regs (bank 3) ≤ limit ∧
      (∃ rowBase : Fin d → Fin μ → ℕ, ∀ ν bit,
        y.mem (tableBase + ν.val * μ + bit.val) = rowBase ν bit ∧
        initialFrontier ≤ rowBase ν bit ∧ rowBase ν bit + rowLength ν bit ≤ y.regs (bank 3) ∧
        BitsAt (rowBase ν bit) y.mem (coefficients ν bit)) ∧
      (∀ addr, addr < tableBase ∨ protectedAddr addr → y.mem addr = x.mem addr) ∧
      (∀ i, protectedReg i → y.regs i = x.regs i) ∧
      ∀ i : Fin 11, i.val < 3 → y.regs (bank i) = x.regs (bank i) := by
  let total := d * μ
  let split (t : Fin total) : Fin d × Fin μ := finProdFinEquiv.symm t
  let P (k : ℕ) (a : Data r) : Prop :=
    (∀ i : Fin 11, i.val < 3 → a.regs (bank i) = x.regs (bank i)) ∧
    a.regs (bank 8) = 1 ∧ a.regs (bank 10) = total ∧
    initialFrontier ≤ a.regs (bank 3) ∧ a.regs (bank 3) ≤ initialFrontier + k * rowBudget ∧
    (∀ addr, addr < tableBase ∨ protectedAddr addr → a.mem addr = x.mem addr) ∧
    (∀ i, protectedReg i → a.regs i = x.regs i) ∧
    ∀ t : Fin total, t.val < k →
      let ptr := a.mem (tableBase + t.val)
      initialFrontier ≤ ptr ∧ ptr + rowLength (split t).1 (split t).2 ≤ a.regs (bank 3) ∧
        BitsAt ptr a.mem (coefficients (split t).1 (split t).2)
  have hInitial : initialFrontier ≤ limit := by omega
  have hTableFit := hFit.of_le (hDisjoint.trans hInitial)
  have hTableBound := hDisjoint.trans (hInitial.trans hLimit)
  have hTotalFit := hTableFit.of_le (Nat.le_add_left total tableBase)
  have hOutside (i : Fin r) (hi : protectedReg i) (j : Fin 11) : bank j ≠ i := by
    intro h
    exact hProtected j (h.symm ▸ hi)
  obtain ⟨s, hs, ⟨hs4, hs8, hs10, hsMem⟩, hsOutside⟩ :=
    TreeMain.execBounded_rename_post (x := x) hBank
      (terminal_rows_setup_exec (L := L) (a := x.comap bank) hW hCount hWidth hTotalFit)
  change s.regs (bank 4) = 0 at hs4
  have hP : P (s.regs (bank 4)) s := by
    have hsPreserve : ∀ i : Fin 11, i.val < 3 ∨ i = 3 → terminalRowsSetup.Preserves i := by decide
    refine ⟨fun i hi => hs.regs_eq (Code.preserves_rename hBank (hsPreserve i (Or.inl hi))),
      hs8, hs10, ?_, ?_, fun addr _ => congrFun hsMem addr,
      fun i hi => hsOutside i (hOutside i hi), ?_⟩
    · rw [hs.regs_eq (Code.preserves_rename hBank (hsPreserve 3 (by decide))), hFrontier]
    · rw [hs.regs_eq (Code.preserves_rename hBank (hsPreserve 3 (by decide))), hFrontier]
      simp [hs4]
    · intro t ht
      rw [hs4] at ht
      omega
  have hStep (a : Data r) (ha : P (a.regs (bank 4)) a) (hk : a.regs (bank 4) < total) :
      ∃ y, ExecBounded W L (terminalRowsBody bank emit) a y (T + 5) ∧
        P (a.regs (bank 4) + 1) y ∧ y.regs (bank 4) = a.regs (bank 4) + 1 := by
    rcases ha with ⟨haInput, haOne, haTotal, haLow, haHigh, haMem, haRegs, haRows⟩
    let k := a.regs (bank 4)
    let t : Fin total := ⟨k, hk⟩
    have hkFit := hTotalFit.of_le (Nat.le_of_lt hk)
    obtain ⟨b, hb, ⟨hb5, hb6, hbMem⟩, hbOutside⟩ :=
      TreeMain.execBounded_rename_post (x := a) hBank
        (terminal_rows_decode_exec (L := L) (a := a.comap bank) t
          ((haInput 1 (by decide)).trans hWidth) rfl hkFit)
    change b.mem = a.mem at hbMem
    have hbKeep (i : Fin 11) (hi : TerminalQueryRowLoopRegister i ∨ i = 3) :
        b.regs (bank i) = a.regs (bank i) :=
      hb.regs_eq (Code.preserves_rename hBank
        ((by decide : ∀ i : Fin 11, TerminalQueryRowLoopRegister i ∨ i = 3 →
          terminalRowsDecode.Preserves i) i hi))
    have hbFrontier := hbKeep 3 (by decide)
    have hOrdinal : (split t).1.val * μ + (split t).2.val = k := by
      calc
        _ = (finProdFinEquiv (split t)).val := by
          change _ = (split t).2.val + μ * (split t).1.val
          ac_rfl
        _ = k := by rw [show finProdFinEquiv (split t) = t from Equiv.apply_symm_apply _ _]
    have hbHigh : b.regs (bank 3) ≤ initialFrontier +
        ((split t).1.val * μ + (split t).2.val) * rowBudget := by
      rw [hbFrontier, hOrdinal]
      exact haHigh
    obtain ⟨c, hc, hcLow, hcEnd, hcHigh, hcRow, hcMem, hcLoop, hcRegs⟩ :=
      hCallback b (split t).1 (split t).2 hb5 hb6 (hbFrontier.symm ▸ haLow)
        hbHigh (fun addr haddr => (congrFun hbMem addr).trans (haMem addr haddr))
        (fun i hi => (hbOutside i (hOutside i hi)).trans (haRegs i hi))
    rw [hOrdinal] at hcHigh
    have hcFrontier : a.regs (bank 3) ≤ c.regs (bank 3) := by rw [← hbFrontier]; omega
    have hcKeep (i : Fin 11) (hi : TerminalQueryRowLoopRegister i) :
        c.regs (bank i) = a.regs (bank i) :=
      (hcLoop i hi).trans (hbKeep i (Or.inl hi))
    have hBelow : tableBase + k < L := by dsimp [k] at *; omega
    obtain ⟨y, hd, ⟨hy4, hyMem⟩, hyOutside⟩ :=
      TreeMain.execBounded_rename_post (x := c) hBank
        (terminal_rows_commit_exec (W := W) (L := L) (a := c.comap bank)
          ((hcKeep 2 (by decide)).trans ((haInput 2 (by decide)).trans hBase))
          (hcKeep 4 (by decide)) rfl ((hcKeep 8 (by decide)).trans haOne)
          (hTableFit.of_le (by dsimp [k] at *; omega)) hBelow (hTotalFit.of_le (by omega)))
    change y.regs (bank 4) = k + 1 at hy4
    change y.mem = Function.update c.mem (tableBase + k) (c.regs (bank 7)) at hyMem
    have hyKeep (i : Fin 11) (hi : i.val < 4 ∨ i = 8 ∨ i = 10) :
        y.regs (bank i) = c.regs (bank i) :=
      hd.regs_eq (Code.preserves_rename hBank
        ((by decide : ∀ i : Fin 11, i.val < 4 ∨ i = 8 ∨ i = 10 →
          terminalRowsCommit.Preserves i) i hi))
    have hyFrontier := hyKeep 3 (by decide)
    have hInputs : ∀ i : Fin 11, i.val < 3 → TerminalQueryRowLoopRegister i := by decide
    have hSlotLow (j : ℕ) (hj : j < total) : tableBase + j < b.regs (bank 3) := by
      rw [hbFrontier]
      omega
    refine ⟨y, (hb.seq (hc.seq hd)).mono (by omega), ?_, hy4⟩
    refine ⟨fun i hi => (hyKeep i (Or.inl (by omega))).trans
      ((hcKeep i (hInputs i hi)).trans (haInput i hi)),
      (hyKeep 8 (by decide)).trans ((hcKeep 8 (by decide)).trans haOne),
      (hyKeep 10 (by decide)).trans ((hcKeep 10 (by decide)).trans haTotal),
      by rw [hyFrontier]; exact haLow.trans hcFrontier, hyFrontier ▸ hcHigh, ?_, ?_, ?_⟩
    · intro addr haddr
      have hKeep : addr < b.regs (bank 3) ∨ protectedAddr addr :=
        haddr.imp (fun h => lt_trans h (by rw [hbFrontier]; omega)) id
      have hNe : addr ≠ tableBase + k := by
        rcases haddr with h | h
        · omega
        · rcases hProtectedAddr addr h with h | h <;> omega
      rw [hyMem, Function.update_of_ne hNe, hcMem _ hKeep, hbMem]
      exact haMem addr haddr
    · intro i hi
      exact (hyOutside i (hOutside i hi)).trans
        ((hcRegs i hi).trans ((hbOutside i (hOutside i hi)).trans (haRegs i hi)))
    · intro q hq
      change q.val < k + 1 at hq
      by_cases heq : q = t
      · subst q
        have hValue : y.mem (tableBase + t.val) = c.regs (bank 7) := by
          rw [hyMem]
          exact Function.update_self _ _ _
        dsimp only
        rw [hValue, hyFrontier]
        refine ⟨haLow.trans (hbFrontier ▸ hcLow), hcEnd, ?_⟩
        intro j
        rw [hyMem, Function.update_of_ne (by
          have hcStart := hbFrontier ▸ hcLow
          omega)]
        exact hcRow j
      · have hlt : q.val < k := by
          have hne : q.val ≠ k := fun h => heq (Fin.ext h)
          omega
        have hRead : y.mem (tableBase + q.val) = a.mem (tableBase + q.val) := by
          rw [hyMem, Function.update_of_ne (by omega), hcMem _ (Or.inl (hSlotLow q.val q.isLt)), hbMem]
        obtain ⟨hpLow, hpHigh, hpRow⟩ := haRows q hlt
        dsimp only
        rw [hRead, hyFrontier]
        refine ⟨hpLow, hpHigh.trans hcFrontier, ?_⟩
        intro j
        have hpAddr : a.mem (tableBase + q.val) + j.val < b.regs (bank 3) := by
          have := j.isLt
          rw [hbFrontier]
          omega
        rw [hyMem, Function.update_of_ne (by omega), hcMem _ (Or.inl hpAddr), hbMem]
        exact hpRow j
  obtain ⟨y, hy, ⟨hyInputs, _, _, hyLow, hyHigh, hyMem, hyRegs, hyRows⟩, _⟩ :=
    TreeMain.execBounded_loop_count (body := terminalRowsBody bank emit) (limit := bank 10)
      (index := bank 4) P (fun _ h => h.2.2.1) hStep (by rw [hs4]; exact Nat.zero_le _) hP
  have hBudget := (hs.seq hy).mono (show 3 + ((total - s.regs (bank 4)) * (T + 5 + 2) + 2) ≤
      terminalQueryRowsCost d μ T by simp [hs4, terminalQueryRowsCost, Nat.add_assoc, total]; omega)
  refine ⟨y, hBudget, hyLow, hyHigh.trans hSpace, ?_, hyMem, hyRegs, hyInputs⟩
  refine ⟨fun ν bit => y.mem (tableBase + ν.val * μ + bit.val), fun ν bit => ?_⟩
  let i : Fin total := finProdFinEquiv (ν, bit)
  have hi : tableBase + i.val = tableBase + ν.val * μ + bit.val := by
    change tableBase + (bit.val + μ * ν.val) = _
    ac_rfl
  have hPair : split i = (ν, bit) := Equiv.symm_apply_apply finProdFinEquiv _
  have h := hyRows i i.isLt
  dsimp only at h
  rw [hi, hPair] at h
  exact ⟨rfl, h⟩

/-- Preserve the input below the table when no additional frame is needed. -/
theorem terminal_query_sized_rows_execBounded {r W L d μ T tableBase initialFrontier rowBudget limit : ℕ}
    {x : Data r} (bank : Fin 11 → Fin r) (hBank : bank.Injective) (emit : Code Basis.standard r)
    (protectedReg : Fin r → Prop) (hProtected : ∀ i, ¬protectedReg (bank i))
    {rowLength : Fin d → Fin μ → ℕ}
    (coefficients : (ν : Fin d) → (bit : Fin μ) → Bits (rowLength ν bit))
    (hCallback : TerminalQuerySizedRowCallback (W := W) (L := L) bank emit T
      tableBase initialFrontier rowBudget protectedReg x coefficients)
    (hW : 0 < W) (hCount : x.regs (bank 0) = d) (hWidth : x.regs (bank 1) = μ)
    (hBase : x.regs (bank 2) = tableBase) (hFrontier : x.regs (bank 3) = initialFrontier)
    (hDisjoint : tableBase + d * μ ≤ initialFrontier)
    (hSpace : initialFrontier + (d * μ) * rowBudget ≤ limit)
    (hFit : Fits W limit) (hLimit : limit ≤ L) :
    ∃ y, ExecBounded W L (terminalQueryRowsCode bank emit) x y (terminalQueryRowsCost d μ T) ∧
      initialFrontier ≤ y.regs (bank 3) ∧ y.regs (bank 3) ≤ limit ∧
      (∃ rowBase : Fin d → Fin μ → ℕ, ∀ ν bit,
        y.mem (tableBase + ν.val * μ + bit.val) = rowBase ν bit ∧
        initialFrontier ≤ rowBase ν bit ∧ rowBase ν bit + rowLength ν bit ≤ y.regs (bank 3) ∧
        BitsAt (rowBase ν bit) y.mem (coefficients ν bit)) ∧
      (∀ addr < tableBase, y.mem addr = x.mem addr) ∧
      (∀ i, protectedReg i → y.regs i = x.regs i) ∧
      ∀ i : Fin 11, i.val < 3 → y.regs (bank i) = x.regs (bank i) := by
  obtain ⟨y, hy, hyLow, hyHigh, hyRows, hyMem, hyRegs, hyInputs⟩ :=
    terminal_query_sized_rows_execBounded_framed bank hBank emit protectedReg hProtected
      (fun _ => False) (fun _ h => h.elim) coefficients hCallback.toFramed
      hW hCount hWidth hBase hFrontier hDisjoint hSpace hFit hLimit
  exact ⟨y, hy, hyLow, hyHigh, hyRows, fun addr ha => hyMem addr (Or.inl ha), hyRegs, hyInputs⟩

/-- Produce the pointer table for equal-length rows, including the terminal summary table. -/
theorem terminal_query_rows_execBounded {r W L d μ N T tableBase initialFrontier rowBudget limit : ℕ}
    {x : Data r} (bank : Fin 11 → Fin r) (hBank : bank.Injective) (emit : Code Basis.standard r)
    (protectedReg : Fin r → Prop) (hProtected : ∀ i, ¬protectedReg (bank i))
    (coefficients : Fin d → Fin μ → Bits N)
    (hCallback : TerminalQueryRowCallback (W := W) (L := L) bank emit T
      tableBase initialFrontier rowBudget protectedReg x coefficients)
    (hW : 0 < W) (hCount : x.regs (bank 0) = d) (hWidth : x.regs (bank 1) = μ)
    (hBase : x.regs (bank 2) = tableBase) (hFrontier : x.regs (bank 3) = initialFrontier)
    (hDisjoint : tableBase + d * μ ≤ initialFrontier)
    (hSpace : initialFrontier + (d * μ) * rowBudget ≤ limit)
    (hFit : Fits W limit) (hLimit : limit ≤ L) :
    ∃ y, ExecBounded W L (terminalQueryRowsCode bank emit) x y (terminalQueryRowsCost d μ T) ∧
      initialFrontier ≤ y.regs (bank 3) ∧ y.regs (bank 3) ≤ limit ∧
      (∃ rowBase : Fin d → Fin μ → ℕ, ∀ ν bit,
        y.mem (tableBase + ν.val * μ + bit.val) = rowBase ν bit ∧
        initialFrontier ≤ rowBase ν bit ∧ rowBase ν bit + N ≤ y.regs (bank 3) ∧
        BitsAt (rowBase ν bit) y.mem (coefficients ν bit)) ∧
      (∀ addr < tableBase, y.mem addr = x.mem addr) ∧
      (∀ i, protectedReg i → y.regs i = x.regs i) ∧
      ∀ i : Fin 11, i.val < 3 → y.regs (bank i) = x.regs (bank i) :=
  terminal_query_sized_rows_execBounded bank hBank emit protectedReg hProtected coefficients
    hCallback hW hCount hWidth hBase hFrontier hDisjoint hSpace hFit hLimit

end DesignPIR.Lib.TreeServers
