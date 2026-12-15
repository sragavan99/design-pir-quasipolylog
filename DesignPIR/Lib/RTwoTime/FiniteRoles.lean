import DesignPIR.Lib.RAddr.Core
import CslibFrontier.Computability.WordRAM.InputArray

/-! Finite lookup branches for fixed database sizes and the width-stable packed inputs. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM DesignPIR.WordRAM

private def writeWordsCode {r : ℕ} (addr word out : Fin r) :
    ℕ → List ℕ → Code Basis.standard r
  | _, [] => .op (.const out 0)
  | i, v :: vs =>
    .seq (.op (.const addr i)) <| .seq (.op (.const word v)) <|
      .seq (.op (.store addr word)) (writeWordsCode addr word out (i + 1) vs)

private theorem writeWordsCode_exec {r W B : ℕ} {addr word out : Fin r} (hne : addr ≠ word)
    (hB : B ≤ 2 ^ W) (xs : List ℕ) (i : ℕ) (x : Data r)
    (hlim : i + xs.length ≤ B) (hf : ∀ v ∈ xs, Fits W v) :
    ∃ y, ExecBounded W B (writeWordsCode addr word out i xs) x y (3 * xs.length + 1) ∧
      y.regs out = 0 ∧ Block.HoldsList i xs y.mem ∧
      ∀ j, j < i ∨ i + xs.length ≤ j → y.mem j = x.mem j := by
  induction xs generalizing i x with
  | nil =>
    refine ⟨x.set out 0, ?_, ?_, Block.holdsList_nil _ _, fun _ _ => ?_⟩
    · exact ExecBounded.const (Nat.two_pow_pos W)
    · simp [Data.set]
    · rfl
  | cons v vs ih =>
    let z₁ := x.set addr i
    let z₂ := z₁.set word v
    let z := z₂.write i v
    have hi : i < B := by simp at hlim; omega
    have ha : z₂.regs addr = i := by simp [z₂, z₁, Data.set, hne]
    have hv : z₂.regs word = v := by simp [z₂, Data.set]
    have he₁ : ExecBounded (B := Basis.standard) W B (.op (.const addr i)) x z₁ 1 :=
      ExecBounded.const (hi.trans_le hB)
    have he₂ : ExecBounded (B := Basis.standard) W B (.op (.const word v)) z₁ z₂ 1 :=
      ExecBounded.const (hf v (by simp))
    have he₃ : ExecBounded (B := Basis.standard) W B (.op (.store addr word)) z₂ z 1 := by
      simpa only [z, ha, hv] using (ExecBounded.store (w := W) (x := z₂) (s := word)
        (show z₂.regs addr < B by simpa only [ha] using hi))
    have hlim' : i + 1 + vs.length ≤ B := by simp at hlim; omega
    obtain ⟨y, he, hout, hlist, hframe⟩ := ih (i + 1) z hlim'
      (fun u hu => hf u (List.mem_cons_of_mem _ hu))
    refine ⟨y, (he₁.seq (he₂.seq (he₃.seq he))).mono (by simp; omega), hout, ?_, ?_⟩
    · apply Block.holdsList_cons_iff.mpr
      refine ⟨?_, hlist⟩
      rw [hframe i (Or.inl (by omega))]
      simp [z, z₂, z₁, Data.set, Data.write]
    · intro j hj
      have hj' : j < i + 1 ∨ i + 1 + vs.length ≤ j := by simp at hj; omega
      have hji : j ≠ i := by simp at hj; omega
      rw [hframe j hj']
      simp [z, z₂, z₁, Data.set, Data.write, Function.update, hji]

private def testWordsCode {r : ℕ} (addr word : Fin r)
    (yes no : Code Basis.standard r) : ℕ → List ℕ → Code Basis.standard r
  | _, [] => yes
  | i, v :: vs =>
    .seq (.op (.const addr i)) <| .seq (.op (.load word addr)) <|
      .seq (.op (.const addr v)) <|
        .branch (.eq addr word) (testWordsCode addr word yes no (i + 1) vs) no

/-- The comparisons preserve memory and all registers except the two comparison registers. -/
def LookupFrame {r : ℕ} (addr word : Fin r) (x y : Data r) : Prop :=
  y.mem = x.mem ∧ ∀ k, k ≠ addr → k ≠ word → y.regs k = x.regs k

namespace LookupFrame

theorem refl {r : ℕ} (addr word : Fin r) (x : Data r) : LookupFrame addr word x x :=
  ⟨rfl, fun _ _ _ => rfl⟩

theorem trans {r : ℕ} {addr word : Fin r} {x y z : Data r}
    (h₁ : LookupFrame addr word x y) (h₂ : LookupFrame addr word y z) :
    LookupFrame addr word x z :=
  ⟨h₂.1.trans h₁.1, fun k ha hw => (h₂.2 k ha hw).trans (h₁.2 k ha hw)⟩

end LookupFrame

private theorem testWordsCode_exec {r W B T : ℕ} {addr word : Fin r} (hne : addr ≠ word)
    (hB : B ≤ 2 ^ W) (xs : List ℕ) (i : ℕ) (x : Data r)
    (hlim : i + xs.length ≤ B) (hf : ∀ v ∈ xs, Fits W v)
    {yes no : Code Basis.standard r} {Q : Data r → Prop}
    (hRun : ∀ z, LookupFrame addr word x z →
      ∃ y, ExecBounded W B (@ite _ (Block.HoldsList i xs x.mem)
        (Classical.propDecidable _) yes no) z y T ∧ Q y) :
    ∃ y, ExecBounded W B (testWordsCode addr word yes no i xs) x y (5 * xs.length + T) ∧ Q y := by
  classical
  induction xs generalizing i x with
  | nil =>
    simpa [testWordsCode, Block.holdsList_nil] using hRun x (LookupFrame.refl addr word x)
  | cons v vs ih =>
    let z₁ := x.set addr i
    let z₂ := z₁.set word (x.mem i)
    let z := z₂.set addr v
    have hi : i < B := by simp at hlim; omega
    have haddr : z₁.regs addr = i := by simp [z₁, Data.set]
    have he₁ : ExecBounded (B := Basis.standard) W B (.op (.const addr i)) x z₁ 1 :=
      ExecBounded.const (hi.trans_le hB)
    have he₂ : ExecBounded (B := Basis.standard) W B (.op (.load word addr)) z₁ z₂ 1 := by
      simpa only [z₂, haddr, z₁, Data.set_mem] using
        (ExecBounded.load (w := W) (x := z₁) (d := word)
          (show z₁.regs addr < B by simpa only [haddr] using hi))
    have he₃ : ExecBounded (B := Basis.standard) W B (.op (.const addr v)) z₂ z 1 :=
      ExecBounded.const (hf v (by simp))
    have hAllow : LookupFrame addr word x z := by
      refine ⟨rfl, fun k ha hw => ?_⟩
      simp [z, z₂, z₁, Data.set, ha, hw]
    have hcond : (Cond.eq addr word).Holds z ↔ x.mem i = v := by
      simp [z, z₂, Data.set, hne.symm, Cond.holds_eq, eq_comm]
    by_cases hhead : x.mem i = v
    · have hlim' : i + 1 + vs.length ≤ B := by simp at hlim; omega
      have htail : ∀ u ∈ vs, Fits W u := fun u hu => hf u (List.mem_cons_of_mem _ hu)
      obtain ⟨y, he, hQ⟩ := ih (i + 1) z hlim' htail (fun u hu => by
        have hmatch : Block.HoldsList i (v :: vs) x.mem ↔ Block.HoldsList (i + 1) vs z.mem :=
          by simp only [Block.holdsList_cons_iff, hhead, true_and, hAllow.1]
        simpa only [hmatch] using hRun u (hAllow.trans hu))
      exact ⟨y, (he₁.seq (he₂.seq (he₃.seq (.branch_pos (hcond.mpr hhead) he)))).mono
        (by simp; omega), hQ⟩
    · have hnot : ¬Block.HoldsList i (v :: vs) x.mem := by
        simp only [Block.holdsList_cons_iff, hhead, false_and, not_false_eq_true]
      obtain ⟨y, he, hQ⟩ := hRun z hAllow
      rw [ite_eq_right hnot] at he
      exact ⟨y, (he₁.seq (he₂.seq (he₃.seq (.branch_neg (fun h => hhead (hcond.mp h)) he)))).mono
        (by simp; omega), hQ⟩

/-- Compare each full input list against the initialized list. On a match, write the
associated output. With no match, run the supplied program. -/
def finiteRowsCode {r : ℕ} (addr word out : Fin r) (fallback : Code Basis.standard r) :
    List (List ℕ × List ℕ) → Code Basis.standard r
  | [] => fallback
  | (input, output) :: rows =>
    testWordsCode addr word (writeWordsCode addr word out 0 (output.length :: output))
      (finiteRowsCode addr word out fallback rows) 0 (input.length :: input)

def finiteRowsSteps : List (List ℕ × List ℕ) → ℕ
  | [] => 0
  | (input, output) :: rows => 5 * (input.length + 1) + (3 * (output.length + 1) + 1) + finiteRowsSteps rows

/-- Only the row entry values and the row bounds matter, regardless of the size or shape of
the current input or the word length used for it. -/
theorem finiteRowsCode_exec {r W B T : ℕ} {addr word out : Fin r}
    (hne : addr ≠ word) (hB : B ≤ 2 ^ W) (rows : List (List ℕ × List ℕ))
    {input : List ℕ} {x : Data r} (hx : outputList x.mem 0 = input)
    {fallback : Code Basis.standard r} {Q : Data r → Prop}
    (hfallback : rows.find? (fun row => row.1 == input) = none →
      ∀ z, LookupFrame addr word x z → ∃ y, ExecBounded W B fallback z y T ∧ Q y)
    (hrows : ∀ row ∈ rows, row.1.length < B ∧ row.2.length < B ∧
      (∀ v ∈ row.1, Fits W v) ∧ (∀ v ∈ row.2, Fits W v)) :
    ∃ y, ExecBounded W B (finiteRowsCode addr word out fallback rows) x y (finiteRowsSteps rows + T) ∧
      match (rows.find? (fun row => row.1 == input)).map Prod.snd with
      | none => Q y
      | some output => y.regs out = 0 ∧ outputList y.mem 0 = output ∧ output.length < B := by
  classical
  induction rows generalizing x with
  | nil => simpa [finiteRowsCode, finiteRowsSteps] using hfallback rfl x (LookupFrame.refl addr word x)
  | cons row rows ih =>
    rcases row with ⟨key, value⟩
    obtain ⟨hK, hV, hfK, hfV⟩ := hrows (key, value) (by simp)
    have hmatches : Block.HoldsList 0 (key.length :: key) x.mem ↔ key = input := by
      rw [Block.holdsList_cons_iff, ← outputList_eq_iff, hx, eq_comm]
    have hK' : ∀ v ∈ key.length :: key, Fits W v := by
      intro v hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hK.trans_le hB
      · exact hfK v hm
    have hrun : ∀ z, LookupFrame addr word x z → ∃ y,
        ExecBounded W B
          (if Block.HoldsList 0 (key.length :: key) x.mem then
            writeWordsCode addr word out 0 (value.length :: value)
          else finiteRowsCode addr word out fallback rows) z y
          (3 * (value.length + 1) + 1 + finiteRowsSteps rows + T) ∧
        match (((key, value) :: rows).find? (fun row => row.1 == input)).map Prod.snd with
        | none => Q y
        | some output => y.regs out = 0 ∧ outputList y.mem 0 = output ∧ output.length < B := by
      intro z hz
      by_cases h : key = input
      · have hV' : ∀ v ∈ value.length :: value, Fits W v := by
          intro v hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact hV.trans_le hB
          · exact hfV v hm
        obtain ⟨y, he, hout, hlist, _⟩ := writeWordsCode_exec hne hB (value.length :: value) 0 z
          (by simp; omega) hV'
        rw [hmatches, ite_eq_left h]
        have hy : outputList y.mem 0 = value := by
          rw [outputList_eq_iff]
          exact Block.holdsList_cons_iff.mp hlist
        have hStep : 3 * (value.length :: value).length + 1 ≤
            3 * (value.length + 1) + 1 + finiteRowsSteps rows + T := by simp; omega
        refine ⟨y, he.mono hStep, ?_⟩
        simpa [h, List.find?_cons] using And.intro hout (And.intro hy hV)
      · rw [hmatches, ite_eq_right h]
        obtain ⟨y, he, hQ⟩ := ih (x := z) (by rwa [hz.1])
          (fun hnone u hu => hfallback (by simpa [List.find?_cons, h] using hnone) u (hz.trans hu))
          (fun p hp => hrows p (List.mem_cons_of_mem _ hp))
        refine ⟨y, he.mono (by omega), ?_⟩
        simpa [h, List.find?_cons] using hQ
    obtain ⟨y, he, hQ⟩ := testWordsCode_exec hne hB (key.length :: key) 0 x
      (by simp; omega) hK' hrun
    exact ⟨y, he.mono (by simp [finiteRowsSteps]; omega), hQ⟩

end DesignPIR.Lib.RTwoTime
