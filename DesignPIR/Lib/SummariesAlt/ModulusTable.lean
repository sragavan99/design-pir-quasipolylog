import DesignPIR.Lib.RamKit.PrimitiveSearch
import DesignPIR.Lib.SummariesAlt.EntryLevels
import DesignPIR.Lib.TreeMain.BoundedCalls

/-! Uniform construction of the degree-indexed modulus table and its stage-indexed view. -/

namespace DesignPIR.Lib.SummariesAlt

set_option autoImplicit false

open Cslib.WordRAM DesignPIR.Lib.Tables RamKit

/-- At positive degree `m`, the table holds the frozen least primitive modulus at
offset `m`. The word at offset zero is reserved. -/
def DegreeModuliAt (base degree : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ m, 0 < m → m ≤ degree → mem (base + m) = galoisModulus m

private def modulusSearchBank (i : Fin 10) : Fin 15 := i.natAdd 5

private theorem modulus_search_bank_injective : Function.Injective modulusSearchBank := by decide

private theorem find_modulus_reg_only : IsRegOnlyCode findPrimitiveModulusCode := by decide

private abbrev degreeBase : Fin 15 := 0
private abbrev degreeLimit : Fin 15 := 1
private abbrev degreeIndex : Fin 15 := 2
private abbrev degreeOne : Fin 15 := 3
private abbrev degreeAddr : Fin 15 := 4
private abbrev searchDegree : Fin 15 := modulusSearchBank 7
private abbrev searchModulus : Fin 15 := modulusSearchBank 1

private def modulusTableInit : Code Basis.standard 15 :=
  ram[degreeOne ← #1; degreeIndex ← #0]

private def modulusTableStep : Code Basis.standard 15 :=
  ram[
    searchDegree ← degreeIndex + degreeOne; ⟪findPrimitiveModulusCode.rename modulusSearchBank⟫;
    degreeAddr ← degreeBase + searchDegree; *degreeAddr ← searchModulus; degreeIndex ← searchDegree
  ]

/-- Build the degree table in registers 0 and 1, holding its base address and greatest degree.
The search and the output are uniform in these registers. -/
def modulusTableCode : Code Basis.standard 15 :=
  .seq modulusTableInit (.loop (.lt degreeIndex degreeLimit) modulusTableStep)

/-- Each degree uses at most the search budget at the maximum degree. -/
def modulusTableTime (degree : ℕ) : ℕ :=
  degree * (10 * (2 ^ degree) ^ 2 + 13) + 4

private theorem modulus_bin {W L r : ℕ} {x : Data r}
    {op : BinOp} {dst left right : Fin r} {v : ℕ}
    (he : op.eval (x.regs left) (x.regs right) = v) (hf : Fits W v) :
    ExecBounded W L (.op (.bin op dst left right)) x (x.set dst v) 1 := by
  have h := ExecBounded.bin (L := L) (d := dst) (i := left) (j := right) (f := op) (he.symm ▸ hf)
  rw [he] at h
  exact h

private theorem modulusTableStep_exec {W L base degree done : ℕ} {x : Data 15}
    (hW : degree < W) (hfit : Fits W (base + degree)) (hbelow : base + degree < L)
    (hbase : x.regs degreeBase = base) (hindex : x.regs degreeIndex = done)
    (hone : x.regs degreeOne = 1) (hdone : done < degree) :
    ∃ y, ExecBounded W L modulusTableStep x y (10 * (2 ^ degree) ^ 2 + 11) ∧
      y.regs degreeIndex = done + 1 ∧
      y.mem = (x.write (base + (done + 1)) (galoisModulus (done + 1))).mem := by
  let m := done + 1
  let a := x.set searchDegree m
  have hm : m ≤ degree := by omega
  have ha : ExecBounded W L (.op (.bin .add searchDegree degreeIndex degreeOne)) x a 1 :=
    modulus_bin (by simp [BinOp.eval, hindex, hone, m]) (hfit.of_le (by omega))
  have hinput : (a.comap modulusSearchBank).regs 7 = m := by
    change a.regs searchDegree = m
    exact Data.set_regs_self ..
  have hcall : ∃ u, ExecBounded W L findPrimitiveModulusCode (a.comap modulusSearchBank) u
      (10 * (2 ^ m) ^ 2 + 7) ∧
      u.regs 1 = galoisModulus m ∧ u.regs 7 = m ∧ u.mem = a.mem := by
    obtain ⟨u, hu, hv, _, hdeg, hmem⟩ :=
      find_primitive_modulus_code_exec_within (by omega : 0 < m) (hm.trans_lt hW) hinput
    exact ⟨u, ExecBounded.of_execWithin_regOnly find_modulus_reg_only hu, hv, hdeg, hmem⟩
  obtain ⟨b, hb, ⟨hbValue, hbDegree, hbMem⟩, hbRegs⟩ :=
    TreeMain.execBounded_rename_post modulus_search_bank_injective hcall
  have hbBase : b.regs degreeBase = base :=
    (hbRegs _ (by decide)).trans ((Data.set_regs_of_ne (by decide) _).trans hbase)
  have hbModulus : b.regs searchModulus = galoisModulus m := hbValue
  have hbM : b.regs searchDegree = m := hbDegree
  let c := b.set degreeAddr (base + m)
  let d := c.write (base + m) (galoisModulus m)
  let y := d.set degreeIndex m
  have hc : ExecBounded W L (.op (.bin .add degreeAddr degreeBase searchDegree)) b c 1 :=
    modulus_bin (by simp [BinOp.eval, hbBase, hbM]) (hfit.of_le (by omega))
  have hcAddr : c.regs degreeAddr = base + m := Data.set_regs_self ..
  have hcBelow : c.regs degreeAddr < L := by rw [hcAddr]; omega
  have hcModulus : c.regs searchModulus = galoisModulus m :=
    (Data.set_regs_of_ne (by decide) _).trans hbModulus
  have hd : ExecBounded (B := Basis.standard) W L (.op (.store degreeAddr searchModulus)) c d 1 := by
    simpa only [d, hcAddr, hcModulus] using (ExecBounded.store (w := W) hcBelow (s := searchModulus))
  have hdDegree : d.regs searchDegree = m := by
    change c.regs searchDegree = m
    exact (Data.set_regs_of_ne (by decide) _).trans hbM
  have hy : ExecBounded (B := Basis.standard) W L (.op (.copy degreeIndex searchDegree)) d y 1 := by
    simpa only [y, hdDegree] using
      (ExecBounded.copy (w := W) (L := L) (x := d) (d := degreeIndex) (s := searchDegree))
  refine ⟨y, (ha.seq (hb.seq (hc.seq (hd.seq hy)))).mono ?_, Data.set_regs_self .., ?_⟩
  · have hp : (2 : ℕ) ^ m ≤ 2 ^ degree := Nat.pow_le_pow_right two_pos hm
    have hbudget := Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hp 2)
    omega
  · change Function.update b.mem (base + m) (galoisModulus m) =
      Function.update x.mem (base + m) (galoisModulus m)
    exact congrArg (fun mem => Function.update mem (base + m) (galoisModulus m)) hbMem

private theorem modulusTableStep_preserves (r : Fin 15)
    (hr : r = degreeBase ∨ r = degreeLimit ∨ r = degreeOne) : modulusTableStep.Preserves r := by
  have hp : ∀ k : Fin 15, k = degreeBase ∨ k = degreeLimit ∨ k = degreeOne →
      modulusTableStep.Preserves k := by decide
  exact hp r hr

/-- Populate every positive degree using the verified search. All target addresses are
strictly below the frontier. The reserved zero slot and memory outside the table are preserved. -/
theorem modulus_table_code_execBounded {W L base degree : ℕ} {x : Data 15}
    (hW : degree < W) (hfit : Fits W (base + degree)) (hbelow : base + degree < L)
    (hbase : x.regs 0 = base) (hdegree : x.regs 1 = degree) :
    ∃ y, ExecBounded W L modulusTableCode x y (modulusTableTime degree) ∧
      DegreeModuliAt base degree y.mem ∧ FrameWords x y (base + 1) degree ∧
      y.regs 0 = base ∧ y.regs 1 = degree ∧ y.regs 2 = degree := by
  let a := x.set degreeOne 1
  let start := a.set degreeIndex 0
  have ha : ExecBounded (B := Basis.standard) W L (.op (.const degreeOne 1)) x a 1 :=
    ExecBounded.const (fits_one (by omega))
  have hb : ExecBounded (B := Basis.standard) W L (.op (.const degreeIndex 0)) a start 1 :=
    ExecBounded.const (fits_zero W)
  let P (k : ℕ) (z : Data 15) :=
    z.regs degreeBase = base ∧ z.regs degreeLimit = degree ∧ z.regs degreeOne = 1 ∧
    DegreeModuliAt base k z.mem ∧ FrameWords x z (base + 1) degree
  have hindex : start.regs degreeIndex = 0 := Data.set_regs_self ..
  have hstart : P (start.regs degreeIndex) start := by
    refine ⟨?_, ?_, ?_, ?_, fun _ _ => rfl⟩
    · wram_simp [start, a, hbase]
    · wram_simp [start, a, hdegree]
    · wram_simp [start, a]
    · intro m hm hle
      rw [hindex] at hle
      omega
  have hstep (z : Data 15) (hz : P (z.regs degreeIndex) z) (hk : z.regs degreeIndex < degree) :
      ∃ y, ExecBounded W L modulusTableStep z y (10 * (2 ^ degree) ^ 2 + 11) ∧
        P (z.regs degreeIndex + 1) y ∧ y.regs degreeIndex = z.regs degreeIndex + 1 := by
    obtain ⟨hzBase, hzLimit, hzOne, hzMod, hzFrame⟩ := hz
    obtain ⟨y, hy, hyIndex, hyMem⟩ := modulusTableStep_exec hW hfit hbelow hzBase rfl hzOne hk
    have hkeep := fun r hr => hy.regs_eq (modulusTableStep_preserves r hr)
    refine ⟨y, hy, ⟨(hkeep _ (by decide)).trans hzBase, (hkeep _ (by decide)).trans hzLimit,
      (hkeep _ (by decide)).trans hzOne, ?_, ?_⟩, hyIndex⟩
    · intro m hm hle
      by_cases he : m = z.regs degreeIndex + 1
      · subst m
        rw [hyMem, Data.write_mem_self]
      · rw [hyMem, Data.write_mem_of_ne (by omega : base + m ≠ base + (z.regs degreeIndex + 1))]
        exact hzMod _ hm (by omega)
    · intro addr haddr
      have hne : addr ≠ base + (z.regs degreeIndex + 1) := by
        unfold OutsideWords at haddr
        omega
      rw [hyMem, Data.write_mem_of_ne hne, hzFrame addr haddr]
  obtain ⟨y, hy, ⟨hyBase, hyLimit, _, hyWords, hyFrame⟩, hyIndex⟩ :=
    TreeMain.execBounded_loop_count P (fun _ hz => hz.2.1) hstep
      (x := start) (by rw [hindex]; exact Nat.zero_le _) hstart
  refine ⟨y, ((ha.seq hb).seq hy).mono ?_, hyWords, hyFrame, hyBase, hyLimit, hyIndex⟩
  rw [hindex, Nat.sub_zero, modulusTableTime, show 10 * (2 ^ degree) ^ 2 + 11 + 2 =
    10 * (2 ^ degree) ^ 2 + 13 by omega]
  omega

private abbrev stageSource : Fin 9 := 0
private abbrev stageDest : Fin 9 := 1
private abbrev stageCount : Fin 9 := 2
private abbrev stageIndex : Fin 9 := 3
private abbrev stageOne : Fin 9 := 4
private abbrev stageFour : Fin 9 := 5
private abbrev stageDegree : Fin 9 := 6
private abbrev stageAddr : Fin 9 := 7
private abbrev stageValue : Fin 9 := 8

private def stageModulusTableInit : Code Basis.standard 9 :=
  ram[stageOne ← #1; stageFour ← #4; stageIndex ← #0]

private def stageModulusTableStep : Code Basis.standard 9 :=
  ram[
    stageDegree ← stageIndex + stageOne; stageDegree ← stageFour * stageDegree;
    stageAddr ← stageSource + stageDegree; stageValue ← *stageAddr;
    stageAddr ← stageDest + stageIndex; *stageAddr ← stageValue; stageIndex ← stageIndex + stageOne
  ]

/-- Copy the degree-indexed entries for the stage fields into the layout used by EntryLevels.
Registers 0–2 contain the degree table base, stage table base and number of stages. -/
def stageModulusTableCode : Code Basis.standard 9 :=
  .seq stageModulusTableInit (.loop (.lt stageIndex stageCount) stageModulusTableStep)

/-- Copy allowance, including setup and the exit test. -/
def stageModulusTableTime (count : ℕ) : ℕ := 9 * count + 5

private theorem stageModulusTableStep_exec {W L src dst top i : ℕ} {x : Data 9}
    (hsrcFit : Fits W (src + stageFieldDegree top)) (hsrcBelow : src + stageFieldDegree top < L)
    (hdstFit : Fits W (dst + (top + 1))) (hdstBelow : dst + (top + 1) ≤ L)
    (hsrc : x.regs stageSource = src) (hdst : x.regs stageDest = dst)
    (hone : x.regs stageOne = 1) (hfour : x.regs stageFour = 4)
    (hindex : x.regs stageIndex = i) (hi : i ≤ top)
    (hrow : DegreeModuliAt src (stageFieldDegree top) x.mem) :
    ∃ y, ExecBounded W L stageModulusTableStep x y 7 ∧ y.regs stageIndex = i + 1 ∧
      y.mem = (x.write (dst + i) (stageModulus i)).mem := by
  let m := stageFieldDegree i
  have hm : m = 4 * (i + 1) := by unfold m stageFieldDegree; omega
  have hmPos : 0 < m := by omega
  have hmLe : m ≤ stageFieldDegree top := by unfold m stageFieldDegree; omega
  let a := x.set stageDegree (i + 1)
  let b := a.set stageDegree m
  let c := b.set stageAddr (src + m)
  let d := c.set stageValue (stageModulus i)
  let e := d.set stageAddr (dst + i)
  let f := e.write (dst + i) (stageModulus i)
  let y := f.set stageIndex (i + 1)
  have hincFit : Fits W (i + 1) := hdstFit.of_le (by omega)
  have ha : ExecBounded W L (.op (.bin .add stageDegree stageIndex stageOne)) x a 1 :=
    modulus_bin (by simp [BinOp.eval, hindex, hone]) hincFit
  have hb : ExecBounded W L (.op (.bin .mul stageDegree stageFour stageDegree)) a b 1 :=
    modulus_bin (by wram_simp [BinOp.eval, a, hfour, hm]) (hsrcFit.of_le (by omega))
  have hc : ExecBounded W L (.op (.bin .add stageAddr stageSource stageDegree)) b c 1 :=
    modulus_bin (by wram_simp [BinOp.eval, b, a, hsrc]) (hsrcFit.of_le (by omega))
  have hcAddr : c.regs stageAddr = src + m := Data.set_regs_self ..
  have hcBelow : c.regs stageAddr < L := by rw [hcAddr]; omega
  have hd : ExecBounded (B := Basis.standard) W L (.op (.load stageValue stageAddr)) c d 1 := by
    simpa only [d, hcAddr, c, b, a, Data.set_mem, hrow m hmPos hmLe, stageModulus, m] using
      (ExecBounded.load (w := W) hcBelow (d := stageValue))
  have he : ExecBounded W L (.op (.bin .add stageAddr stageDest stageIndex)) d e 1 :=
    modulus_bin (by wram_simp [BinOp.eval, d, c, b, a, hdst, hindex]) (hdstFit.of_le (by omega))
  have heAddr : e.regs stageAddr = dst + i := Data.set_regs_self ..
  have heBelow : e.regs stageAddr < L := by rw [heAddr]; omega
  have hvalue : e.regs stageValue = stageModulus i := by wram_simp [e, d]
  have hf : ExecBounded (B := Basis.standard) W L (.op (.store stageAddr stageValue)) e f 1 := by
    simpa only [f, heAddr, hvalue] using (ExecBounded.store (w := W) heBelow (s := stageValue))
  have hy : ExecBounded W L (.op (.bin .add stageIndex stageIndex stageOne)) f y 1 :=
    modulus_bin (by wram_simp [BinOp.eval, f, e, d, c, b, a, hindex, hone]) hincFit
  exact ⟨y, ha.seq (hb.seq (hc.seq (hd.seq (he.seq (hf.seq hy))))), Data.set_regs_self .., rfl⟩

private theorem stageModulusTableStep_preserves (r : Fin 9)
    (hr : r = stageSource ∨ r = stageDest ∨ r = stageCount ∨ r = stageOne ∨ r = stageFour) :
    stageModulusTableStep.Preserves r := by
  have hp : ∀ k : Fin 9, k = stageSource ∨ k = stageDest ∨ k = stageCount ∨ k = stageOne ∨ k = stageFour →
      stageModulusTableStep.Preserves k := by decide
  exact hp r hr

/-- Assemble the stage-indexed view from a prepared degree table, preserving the source
table and all memory outside the stage output. -/
theorem stage_modulus_table_code_execBounded {W L src dst top : ℕ} {x : Data 9}
    (hsrcFit : Fits W (src + stageFieldDegree top)) (hsrcBelow : src + stageFieldDegree top < L)
    (hdstFit : Fits W (dst + (top + 1))) (hdstBelow : dst + (top + 1) ≤ L)
    (hsep : DisjointWords dst (top + 1) (src + 1) (stageFieldDegree top))
    (hsrc : x.regs 0 = src) (hdst : x.regs 1 = dst) (hcount : x.regs 2 = top + 1)
    (hrow : DegreeModuliAt src (stageFieldDegree top) x.mem) :
    ∃ y, ExecBounded W L stageModulusTableCode x y (stageModulusTableTime (top + 1)) ∧
      EntryModuliAt dst top y.mem ∧ FrameWords x y dst (top + 1) ∧
      y.regs 0 = src ∧ y.regs 1 = dst ∧ y.regs 2 = top + 1 := by
  have hfour : Fits W 4 := hsrcFit.of_le (by unfold stageFieldDegree; omega)
  let a := x.set stageOne 1
  let b := a.set stageFour 4
  let start := b.set stageIndex 0
  have ha : ExecBounded (B := Basis.standard) W L (.op (.const stageOne 1)) x a 1 :=
    ExecBounded.const (hfour.of_le (by decide))
  have hb : ExecBounded (B := Basis.standard) W L (.op (.const stageFour 4)) a b 1 :=
    ExecBounded.const hfour
  have hc : ExecBounded (B := Basis.standard) W L (.op (.const stageIndex 0)) b start 1 :=
    ExecBounded.const (fits_zero W)
  let P (k : ℕ) (z : Data 9) :=
    z.regs stageSource = src ∧ z.regs stageDest = dst ∧ z.regs stageCount = top + 1 ∧
    z.regs stageOne = 1 ∧ z.regs stageFour = 4 ∧
    (∀ i < k, z.mem (dst + i) = stageModulus i) ∧ FrameWords x z dst (top + 1)
  have hindex : start.regs stageIndex = 0 := Data.set_regs_self ..
  have hstart : P (start.regs stageIndex) start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
    · wram_simp [start, b, a, hsrc]
    · wram_simp [start, b, a, hdst]
    · wram_simp [start, b, a, hcount]
    · wram_simp [start, b, a]
    · wram_simp [start, b, a]
    · intro i hi
      rw [hindex] at hi
      omega
  have hstep (z : Data 9) (hz : P (z.regs stageIndex) z) (hidx : z.regs stageIndex < top + 1) :
      ∃ y, ExecBounded W L stageModulusTableStep z y 7 ∧
        P (z.regs stageIndex + 1) y ∧ y.regs stageIndex = z.regs stageIndex + 1 := by
    obtain ⟨hzSrc, hzDst, hzCount, hzOne, hzFour, hzRow, hzFrame⟩ := hz
    have hzMod : DegreeModuliAt src (stageFieldDegree top) z.mem := by
      intro m hm hle
      have hpos : m - 1 < stageFieldDegree top := by omega
      have he : src + 1 + (m - 1) = src + m := by omega
      exact (hzFrame _ (he ▸ outside_words_of_disjoint hsep hpos)).trans (hrow m hm hle)
    obtain ⟨y, hy, hyIndex, hyMem⟩ :=
      stageModulusTableStep_exec hsrcFit hsrcBelow hdstFit hdstBelow hzSrc hzDst hzOne hzFour
        rfl (Nat.le_of_lt_succ hidx) hzMod
    have hkeep := fun r hr => hy.regs_eq (stageModulusTableStep_preserves r hr)
    refine ⟨y, hy, ⟨(hkeep _ (by decide)).trans hzSrc, (hkeep _ (by decide)).trans hzDst,
      (hkeep _ (by decide)).trans hzCount, (hkeep _ (by decide)).trans hzOne,
      (hkeep _ (by decide)).trans hzFour, ?_, ?_⟩, hyIndex⟩
    · intro i hi
      by_cases he : i = z.regs stageIndex
      · subst i
        rw [hyMem, Data.write_mem_self]
      · rw [hyMem, Data.write_mem_of_ne (by omega : dst + i ≠ dst + z.regs stageIndex)]
        exact hzRow _ (by omega)
    · intro addr haddr
      have hne : addr ≠ dst + z.regs stageIndex := by unfold OutsideWords at haddr; omega
      rw [hyMem, Data.write_mem_of_ne hne, hzFrame addr haddr]
  obtain ⟨y, hy, ⟨hySrc, hyDst, hyCount, _, _, hyWords, hyFrame⟩, _⟩ :=
    TreeMain.execBounded_loop_count P (fun _ hz => hz.2.2.1) hstep
      (x := start) (by rw [hindex]; exact Nat.zero_le _) hstart
  refine ⟨y, ((ha.seq (hb.seq hc)).seq hy).mono ?_, fun i hi => hyWords i (by omega),
    hyFrame, hySrc, hyDst, hyCount⟩
  rw [hindex, Nat.sub_zero, stageModulusTableTime]
  omega

end DesignPIR.Lib.SummariesAlt
