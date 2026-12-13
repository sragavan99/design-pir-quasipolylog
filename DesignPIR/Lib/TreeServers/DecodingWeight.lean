import DesignPIR.Lib.TreeServers.PathRecords

/-! The decoding weight is the product of one selector coefficient per ancestor and the leaf. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM

/-- A selector coefficient before multiplying it by the task's existing output weight. -/
noncomputable def bareDecodingWeight {DB Alphabet X I O : Type} {D w : ℕ}
    [DecidableEq X] [DecidableEq Alphabet] {A : Finset (Finset (Fin w))}
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ w)
    (diamond : Alphabet) (κ : I) (a : TableCoordinate Alphabet A) (s : Finset X) : F2 := by
  exact cubeCoeff (fun x => selectorVector (padSelectors hD diamond (task.selectors x κ)) a) s

/-- The old output weight is a scalar independent of the target bits. -/
theorem decoding_coefficient_eq_weight_mul {DB Alphabet X I O : Type} {D w : ℕ}
    [DecidableEq X] [DecidableEq Alphabet] {A : Finset (Finset (Fin w))}
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ w)
    (diamond : Alphabet) (o : O) (κ : I) (a : TableCoordinate Alphabet A) (s : Finset X) :
    task.decodingCoefficient hD diamond o κ a s =
      task.coefficients o κ * bareDecodingWeight task hD diamond κ a s := by
  unfold PolynomialSelectorTask.decodingCoefficient bareDecodingWeight cubeCoeff
  exact (Finset.mul_sum _ _ _).symm

open Classical in
/-- The coefficient factors along the ancestors in the output and component coordinates.
The root coefficient occupies the first position. -/
noncomputable def ancestorDecodingWeights {n J jStar : ℕ} :
    {j e : ℕ} → {Alphabet X I O : Type} → {D : ℕ} →
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} → {diamond : Alphabet} →
    TreeArrayPath n J jStar j e task diamond → O → I → List F2
  | _, _, _, _, _, _, _, _, _, .root _ task _, o, κ => [task.coefficients o κ]
  | _, _, _, _, _, _, _, _, _,
      @TreeArrayPath.child _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ task diamond parent hD stage _ _ _ _, o, κ =>
    ancestorDecodingWeights parent o.1 κ.1 ++
      [bareDecodingWeight task hD diamond κ.1 (tabulationCoordinate stage.valid.labels_valid κ.2) o.2.val]

/-- The factors reconstruct the full task coefficient, including the root. -/
theorem ancestor_decoding_weights_prod {n J jStar j e D : ℕ} {Alphabet X I O : Type}
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) (o : O) (κ : I) :
    (ancestorDecodingWeights path o κ).prod = task.coefficients o κ := by
  classical
  induction path with
  | root => simp [ancestorDecodingWeights]
  | child parent _ stage _ _ _ hchild ih =>
    rw [ancestorDecodingWeights, List.prod_append, List.prod_singleton, ih]
    rw [hchild.2.2.2.1]
    exact (decoding_coefficient_eq_weight_mul ..).symm

open Classical in
/-- The final weighted probe takes one more selector coefficient at the leaf. -/
theorem leaf_decoding_weights_prod {n J jStar j e D : ℕ} {Alphabet X I O : Type}
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) (hD : D ≤ lagrangeWidth j)
    (stage : DepirStageData j jStar) (o : O) (κ : I)
    (p : TabulationPair Alphabet stage.labels) (s : Finset X) :
    (ancestorDecodingWeights path o κ ++
      [bareDecodingWeight task hD diamond κ (tabulationCoordinate stage.valid.labels_valid p) s]).prod =
    task.decodingCoefficient hD diamond o κ (tabulationCoordinate stage.valid.labels_valid p) s := by
  rw [List.prod_append, List.prod_singleton, ancestor_decoding_weights_prod]
  exact (decoding_coefficient_eq_weight_mul ..).symm

private def weightProductStep : Code Basis.standard 4 :=
  .seq (.op (.load 3 0)) <|
  .seq (.op (.bin .mul 2 2 3)) (.op (.bin .add 0 0 1))

private def weightProductBody : ℕ → Code Basis.standard 4
  | 0 => .op (.copy 2 2)
  | count + 1 => .seq weightProductStep (weightProductBody count)

/-- Read one binary factor per memory word. Register 0 starts at the first factor
and advances to the end. Register 2 returns their product. -/
def decodingWeightCode (count : ℕ) : Code Basis.standard 4 :=
  .seq (.op (.const 1 1)) (.seq (.op (.const 2 1)) (weightProductBody count))

private theorem f2_val_mul : ∀ a b : F2, (a * b).val = a.val * b.val := by decide

private theorem weight_product_step_exec {W L base : ℕ} {x : Data 4}
    (u v : F2) (hW : 0 < W) (hbase : x.regs 0 = base) (hone : x.regs 1 = 1)
    (hu : x.regs 2 = u.val) (hv : x.mem base = v.val)
    (hf : Fits W (base + 1)) (hb : base < L) :
    ∃ y, ExecBounded W L weightProductStep x y 3 ∧
      y.regs 0 = base + 1 ∧ y.regs 1 = 1 ∧ y.regs 2 = (u * v).val ∧ y.mem = x.mem := by
  let a := x.set 3 v.val
  let b := a.set 2 (u * v).val
  let y := b.set 0 (base + 1)
  have ha : ExecBounded (B := Basis.standard) W L (.op (.load 3 0)) x a 1 := by
    simpa only [a, hbase, hv] using (ExecBounded.load (B := Basis.standard) (w := W)
      (d := 3) (x := x) (a := 0) (hbase.symm ▸ hb))
  have hmul : BinOp.mul.eval (a.regs 2) (a.regs 3) = (u * v).val := by
    simp [a, Data.set, hu, f2_val_mul, BinOp.eval]
  have hmulFit : Fits W ((u * v).val) := (fits_one hW.ne').of_le (Nat.le_of_lt_succ (ZMod.val_lt _))
  have he : ExecBounded W L (.op (.bin .mul 2 2 3)) a b 1 := by
    dsimp only [b]
    rw [← hmul]
    exact ExecBounded.bin (hmul.symm ▸ hmulFit)
  have hadd : BinOp.add.eval (b.regs 0) (b.regs 1) = base + 1 := by
    simp [b, a, Data.set, hbase, hone, BinOp.eval]
  have hlast : ExecBounded W L (.op (.bin .add 0 0 1)) b y 1 := by
    dsimp only [y]
    rw [← hadd]
    exact ExecBounded.bin (hadd.symm ▸ hf)
  exact ⟨y, ha.seq (he.seq hlast), by simp [y, Data.set], by simp [y, b, a, Data.set, hone],
    by simp [y, b, Data.set], rfl⟩

private theorem weight_product_body_exec {W L base : ℕ} {x : Data 4}
    (weights : List F2) (bit : F2) (hW : 0 < W)
    (hbase : x.regs 0 = base) (hone : x.regs 1 = 1) (hbit : x.regs 2 = bit.val)
    (hfit : Fits W (base + weights.length)) (hbelow : base + weights.length ≤ L)
    (hmem : Block.HoldsList base (weights.map ZMod.val) x.mem) :
    ∃ y, ExecBounded W L (weightProductBody weights.length) x y (3 * weights.length + 1) ∧
      y.regs 0 = base + weights.length ∧ y.regs 2 = (bit * weights.prod).val ∧ y.mem = x.mem := by
  induction weights generalizing base x bit with
  | nil =>
    refine ⟨x, ?_, by simpa using hbase, by simpa using hbit, rfl⟩
    simpa [weightProductBody, Data.set] using (ExecBounded.copy (B := Basis.standard)
      (w := W) (L := L) (x := x) (d := 2) (s := 2))
  | cons head ws ih =>
    have hhead : x.mem base = head.val := by simpa using hmem.get 0 (by simp)
    obtain ⟨a, ha, haBase, haOne, haBit, haMem⟩ := weight_product_step_exec (L := L) bit head hW hbase hone hbit hhead
      (hfit.of_le (by simp only [List.length_cons]; omega)) (by simp only [List.length_cons] at hbelow; omega)
    have hend : base + 1 + ws.length = base + (head :: ws).length := by simp only [List.length_cons]; omega
    have htail : Block.HoldsList (base + 1) (ws.map ZMod.val) a.mem := by
      intro i
      have hi : i.val + 1 < ((head :: ws).map ZMod.val).length := by
        simp only [List.length_map, List.length_cons]; exact Nat.succ_lt_succ (by simpa using i.isLt)
      have h := hmem.get (i.val + 1) hi
      change a.mem (base + 1 + i.val) = (ws.map ZMod.val)[i.val]'(i.isLt)
      rw [haMem, Nat.add_assoc base 1 i.val, Nat.add_comm 1 i.val]
      simpa only [List.map_cons, List.getElem_cons_succ] using h
    obtain ⟨y, hy, hyBase, hyBit, hyMem⟩ :=
      ih (bit * head) haBase haOne haBit (hend ▸ hfit) (hend ▸ hbelow) htail
    exact ⟨y, (ha.seq hy).mono (by omega), hyBase.trans hend,
      by simpa only [List.prod_cons, mul_assoc] using hyBit, hyMem.trans haMem⟩

/-- Multiply the prepared per-level coefficients under the caller's address frontier. -/
theorem decoding_weight_code_execBounded {W L base : ℕ} {x : Data 4}
    (weights : List F2) (hW : 0 < W) (hbase : x.regs 0 = base)
    (hfit : Fits W (base + weights.length)) (hbelow : base + weights.length ≤ L)
    (hmem : Block.HoldsList base (weights.map ZMod.val) x.mem) :
    ∃ y, ExecBounded W L (decodingWeightCode weights.length) x y (3 * weights.length + 3) ∧
      y.regs 0 = base + weights.length ∧ y.regs 2 = weights.prod.val ∧ y.mem = x.mem := by
  let a := x.set 1 1
  let b := a.set 2 1
  have ha : ExecBounded (B := Basis.standard) W L (.op (.const 1 1)) x a 1 :=
    ExecBounded.const (fits_one hW.ne')
  have hb : ExecBounded (B := Basis.standard) W L (.op (.const 2 1)) a b 1 :=
    ExecBounded.const (fits_one hW.ne')
  obtain ⟨y, hy, hbase', hyVal, hyMem⟩ := weight_product_body_exec weights 1 hW
    (show b.regs 0 = base by simp [b, a, Data.set, hbase])
    (show b.regs 1 = 1 by simp [b, a, Data.set])
    (show b.regs 2 = (1 : F2).val by simp [b, Data.set, show (1 : F2).val = 1 from rfl]) hfit hbelow hmem
  exact ⟨y, (ha.seq (hb.seq hy)).mono (by omega), hbase', by simpa using hyVal, hyMem⟩

end DesignPIR.Lib.TreeServers
