import DesignPIR.Lib.RamKit.Word
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! Read the level lengths and emit the server lists in the fixed left-to-right leaf order. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM

/-- The lengths payload consists of the seed length followed by one list per length kind. -/
def treeLengthPayload (depths : List ℕ) (Q A D : ℕ → ℕ) (seed : ℕ) : List ℕ :=
  seed :: (depths.map Q ++ depths.map A ++ depths.map D)

theorem treeLengthPayload_length (depths : List ℕ) (Q A D : ℕ → ℕ) (seed : ℕ) :
    (treeLengthPayload depths Q A D seed).length = 1 + 3 * depths.length := by
  simp only [treeLengthPayload, List.length_cons, List.length_append, List.length_map]
  omega

private def treeLengthSources (depths : List ℕ) (levelBase : ℕ) : List ℕ :=
  depths.map (fun depth => levelBase + 3 * depth + 0) ++
    depths.map (fun depth => levelBase + 3 * depth + 1) ++
    depths.map (fun depth => levelBase + 3 * depth + 2)

private theorem treeLengthSources_length (depths : List ℕ) (levelBase : ℕ) :
    (treeLengthSources depths levelBase).length = 3 * depths.length := by
  simp only [treeLengthSources, List.length_append, List.length_map]
  omega

private def copyFixedWordCode (src dst : ℕ) : Code Basis.standard 4 :=
  .seq (.op (.const 2 src)) <|
  .seq (.op (.load 3 2)) <|
  .seq (.op (.const 2 dst)) <|
  .op (.store 2 3)

private def appendFixedCopies : List ℕ → ℕ → Code Basis.standard 4 → Code Basis.standard 4
  | [], _, preceding => preceding
  | src :: sources, dst, preceding =>
    appendFixedCopies sources (dst + 1) (.seq preceding (copyFixedWordCode src dst))

private def emitTreeLengthHeaderCode (outBase length : ℕ) : Code Basis.standard 4 :=
  .seq (.op (.const 1 outBase)) <|
  .seq (.op (.const 3 length)) <|
  .seq (.op (.store 1 3)) <|
  .seq (.op (.const 2 (outBase + 1))) <|
  .op (.store 2 0)

private def emitTreeLengthsCore (depths : List ℕ) (levelBase outBase : ℕ) :
    Code Basis.standard 4 :=
  appendFixedCopies (treeLengthSources depths levelBase) (outBase + 2)
    (emitTreeLengthHeaderCode outBase (1 + 3 * depths.length))

/-- The fixed-tree length emitter. The bank contains the seed length, output pointer,
address scratch and value scratch in that order. -/
def emitTreeLengthsCode {r : ℕ} (depths : List ℕ) (levelBase outBase : ℕ)
    (bank : Fin 4 → Fin r) : Code Basis.standard r :=
  (emitTreeLengthsCore depths levelBase outBase).rename bank

private theorem copyFixedWordCode_exec {W src dst : ℕ} {x : Data 4}
    (hsrc : Fits W src) (hdst : Fits W dst) :
    ∃ y, Exec W (copyFixedWordCode src dst) x y 4 ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧
      y.mem = Function.update x.mem dst (x.mem src) := by
  unfold copyFixedWordCode
  wram_exec [hsrc, hdst]
  wram_simp

private theorem appendFixedCopies_exec {W : ℕ} (sources : List ℕ) {dst steps : ℕ}
    {preceding : Code Basis.standard 4} {x y : Data 4}
    (hprefix : Exec W preceding x y steps)
    (hsrc : ∀ a ∈ sources, Fits W a)
    (hdst : ∀ i < sources.length, Fits W (dst + i))
    (hsep : ∀ a ∈ sources, a < dst ∨ dst + sources.length ≤ a) :
    ∃ z, Exec W (appendFixedCopies sources dst preceding) x z (steps + 4 * sources.length) ∧
      z.regs 0 = y.regs 0 ∧ z.regs 1 = y.regs 1 ∧
      Block.HoldsList dst (sources.map y.mem) z.mem ∧
      ∀ a, (a < dst ∨ dst + sources.length ≤ a) → z.mem a = y.mem a := by
  induction sources generalizing dst steps preceding y with
  | nil =>
    exact ⟨y, hprefix, rfl, rfl, Block.holdsList_nil _ _, fun _ _ => rfl⟩
  | cons src sources ih =>
    obtain ⟨v, hv, hv0, hv1, hvm⟩ := copyFixedWordCode_exec (x := y)
      (hsrc src (List.mem_cons_self ..))
      (by simpa only [Nat.add_zero] using hdst 0 (List.length_pos_of_mem (List.mem_cons_self ..)))
    have hsrcTail : ∀ a ∈ sources, Fits W a := fun a ha => hsrc a (List.mem_cons_of_mem _ ha)
    have hdstTail : ∀ i < sources.length, Fits W (dst + 1 + i) := by
      intro i hi
      have hf := hdst (i + 1) (by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hi)
      simpa only [Nat.add_assoc, Nat.add_comm 1] using hf
    have hsepTail : ∀ a ∈ sources, a < dst + 1 ∨ dst + 1 + sources.length ≤ a := by
      intro a ha
      have hs := hsep a (List.mem_cons_of_mem _ ha)
      simp only [List.length_cons] at hs
      omega
    obtain ⟨z, hz, hz0, hz1, hztail, hzframe⟩ :=
      ih (hprefix.seq hv) hsrcTail hdstTail hsepTail
    have hmap : sources.map v.mem = sources.map y.mem := by
      apply List.map_congr_left
      intro a ha
      rw [hvm, Function.update_of_ne]
      have h := hsep a (List.mem_cons_of_mem _ ha)
      simp only [List.length_cons] at h
      omega
    refine ⟨z, ?_, hz0.trans hv0, hz1.trans hv1, ?_, ?_⟩
    · simpa only [appendFixedCopies, List.length_cons, Nat.mul_succ, Nat.add_assoc,
        Nat.add_comm 4] using hz
    · rw [List.map_cons, Block.holdsList_cons_iff]
      refine ⟨?_, hmap ▸ hztail⟩
      rw [hzframe dst (Or.inl (Nat.lt_succ_self _)), hvm, Function.update_self]
    · intro a ha
      have hvframe : a < dst + 1 ∨ dst + 1 + sources.length ≤ a := by
        simp only [List.length_cons] at ha
        omega
      rw [hzframe a hvframe, hvm, Function.update_of_ne]
      simp only [List.length_cons] at ha
      omega

private theorem emitTreeLengthHeaderCode_exec {W outBase length : ℕ} {x : Data 4}
    (hout : Fits W (outBase + 1)) (hlen : Fits W length) :
    ∃ y, Exec W (emitTreeLengthHeaderCode outBase length) x y 5 ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = outBase ∧
      y.mem = Function.update (Function.update x.mem outBase length) (outBase + 1) (x.regs 0) := by
  have hbase : Fits W outBase := hout.of_le (by omega)
  unfold emitTreeLengthHeaderCode
  wram_exec [hbase, hout, hlen]
  wram_simp

private theorem treeLengthSource_lt {depths : List ℕ} {levelBase levelCount outBase : ℕ}
    (hdepth : ∀ depth ∈ depths, depth < levelCount) (hseparate : levelBase + 3 * levelCount ≤ outBase)
    {address : ℕ} (haddress : address ∈ treeLengthSources depths levelBase) :
    address < outBase := by
  simp only [treeLengthSources, List.mem_append, List.mem_map] at haddress
  rcases haddress with (⟨depth, hd, rfl⟩ | ⟨depth, hd, rfl⟩) | ⟨depth, hd, rfl⟩ <;>
    have := hdepth depth hd <;> omega

private theorem treeLengthSources_read {depths : List ℕ} {levelBase levelCount : ℕ}
    {Q A D mem : ℕ → ℕ} (hdepth : ∀ depth ∈ depths, depth < levelCount)
    (htable : ∀ depth < levelCount, ∀ tag : Fin 3,
      mem (levelBase + 3 * depth + tag.val) = ![Q depth, A depth, D depth] tag) :
    (treeLengthSources depths levelBase).map mem = depths.map Q ++ depths.map A ++ depths.map D := by
  simp only [treeLengthSources, List.map_append, List.map_map]
  have hQ : depths.map (mem ∘ fun depth => levelBase + 3 * depth + 0) = depths.map Q := by
    apply List.map_congr_left
    intro depth hd
    exact htable depth (hdepth depth hd) 0
  have hA : depths.map (mem ∘ fun depth => levelBase + 3 * depth + 1) = depths.map A := by
    apply List.map_congr_left
    intro depth hd
    exact htable depth (hdepth depth hd) 1
  have hD : depths.map (mem ∘ fun depth => levelBase + 3 * depth + 2) = depths.map D := by
    apply List.map_congr_left
    intro depth hd
    exact htable depth (hdepth depth hd) 2
  rw [hQ, hA, hD]

private theorem emitTreeLengthsCore_exec {W levelCount levelBase outBase : ℕ} {x : Data 4}
    (depths : List ℕ) (Q A D : ℕ → ℕ)
    (hdepth : ∀ depth ∈ depths, depth < levelCount)
    (htable : ∀ depth < levelCount, ∀ tag : Fin 3,
      x.mem (levelBase + 3 * depth + tag.val) = ![Q depth, A depth, D depth] tag)
    (hseparate : levelBase + 3 * levelCount ≤ outBase)
    (hfit : Fits W (outBase + (1 + 3 * depths.length))) :
    ∃ y, Exec W (emitTreeLengthsCore depths levelBase outBase) x y (12 * depths.length + 5) ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = outBase ∧
      y.mem outBase = (treeLengthPayload depths Q A D (x.regs 0)).length ∧
      Block.HoldsList (outBase + 1) (treeLengthPayload depths Q A D (x.regs 0)) y.mem ∧
      ∀ address, (address < outBase ∨ outBase + (1 + 3 * depths.length) < address) →
        y.mem address = x.mem address := by
  obtain ⟨a, he, ha0, ha1, hamem⟩ := emitTreeLengthHeaderCode_exec (x := x)
    (hfit.of_le (by omega) : Fits W (outBase + 1))
    (hfit.of_le (by omega) : Fits W (1 + 3 * depths.length))
  have hlt {addr : ℕ} (ha : addr ∈ treeLengthSources depths levelBase) : addr < outBase :=
    treeLengthSource_lt hdepth hseparate ha
  obtain ⟨y, hy, hy0, hy1, hywords, hyframe⟩ :=
    appendFixedCopies_exec (treeLengthSources depths levelBase) (dst := outBase + 2) he
      (fun addr ha => hfit.of_le (by have := hlt ha; omega))
      (by
        intro i hi
        rw [treeLengthSources_length] at hi
        exact hfit.of_le (by omega))
      (fun addr ha => Or.inl (by have := hlt ha; omega))
  have hmap : (treeLengthSources depths levelBase).map a.mem =
      depths.map Q ++ depths.map A ++ depths.map D := by
    rw [← treeLengthSources_read hdepth htable]
    apply List.map_congr_left
    intro addr ha
    have h := hlt ha
    rw [hamem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  refine ⟨y, ?_, hy0.trans ha0, hy1.trans ha1, ?_, ?_, ?_⟩
  · unfold emitTreeLengthsCore
    rw [treeLengthSources_length, ← Nat.mul_assoc, Nat.add_comm 5] at hy
    exact hy
  · rw [hyframe outBase (Or.inl (by omega)), hamem,
      Function.update_of_ne (by omega), Function.update_self, treeLengthPayload_length]
  · unfold treeLengthPayload
    apply Block.holdsList_cons_iff.mpr
    refine ⟨?_, ?_⟩
    · rw [hyframe (outBase + 1) (Or.inl (by omega)), hamem, Function.update_self]
    · rw [hmap] at hywords
      exact hywords
  · intro address ha
    have hframe : address < outBase + 2 ∨
        outBase + 2 + (treeLengthSources depths levelBase).length ≤ address := by
      rw [treeLengthSources_length]
      omega
    rw [hyframe address hframe, hamem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

/-- The emitter installs the frozen lengths payload and its list header, preserving the
level table and the memory outside the list. -/
theorem emitTreeLengthsCode_exec {W r levelCount : ℕ} {x : Data r}
    (depths : List ℕ) (levelBase outBase : ℕ) (bank : Fin 4 → Fin r) (Q A D : ℕ → ℕ)
    (hbank : Function.Injective bank) (hdepth : ∀ depth ∈ depths, depth < levelCount)
    (htable : ∀ depth < levelCount, ∀ tag : Fin 3,
      x.mem (levelBase + 3 * depth + tag.val) = ![Q depth, A depth, D depth] tag)
    (hseparate : levelBase + 3 * levelCount ≤ outBase)
    (hfit : Fits W (outBase + (1 + 3 * depths.length))) :
    ∃ y, Exec W (emitTreeLengthsCode depths levelBase outBase bank) x y (12 * depths.length + 5) ∧
      y.regs (bank 0) = x.regs (bank 0) ∧ y.regs (bank 1) = outBase ∧
      y.mem outBase = (treeLengthPayload depths Q A D (x.regs (bank 0))).length ∧
      Block.HoldsList (outBase + 1) (treeLengthPayload depths Q A D (x.regs (bank 0))) y.mem ∧
      (∀ address, (address < outBase ∨ outBase + (1 + 3 * depths.length) < address) →
        y.mem address = x.mem address) ∧
      ∀ i, (∀ j, bank j ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, he, ⟨hy0, hy1, hyhead, hywords, hymem⟩, hframe⟩ :=
    Exec.rename_post hbank
      (emitTreeLengthsCore_exec (x := x.comap bank) depths Q A D hdepth htable hseparate hfit)
  exact ⟨y, he, hy0, hy1, hyhead, hywords, hymem, hframe⟩

end DesignPIR.Lib.TreeServers
