import DesignPIR.Lib.RTimingFacts.Tree
import DesignPIR.Lib.Legacy.Proofs.lem_depir_tree

/-! # Probe bounds for the common leaf-table concatenation -/

namespace DesignPIR.Lib.RProbes

open Filter RTimingFacts

/-- The sum of the leaf storage allowances bounds the length of the concatenation. -/
theorem commonLeafStorage_length_le {n s : ℕ} (P : PreprocessedPIRScheme n s) {B : ℝ}
    (h : ∀ b, (P.dlen b : ℝ) ≤ B) :
    ((withCommonLeafStorage P).dlen : ℝ) ≤ (s : ℝ) * B := by
  change ((∑ b, P.dlen b : ℕ) : ℝ) ≤ _
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _ : Fin s, B := Finset.sum_le_sum fun b _ => h b
    _ = _ := by simp

/-- A circuit using positions in a single leaf block also reads the common string. -/
theorem readsWithXor_of_readsLeafWithXor {n s : ℕ} {P : CommonPreprocessedPIRScheme n s}
    {L : LeafTableLayout n s} {h : P.dlen = L.storageLength} {b : Fin s} {p g : ℕ}
    (hreads : P.ReadsLeafWithXor L h b p g) : ReadsWithXor P.prep (P.toPIRScheme.answer b) p g := by
  obtain ⟨addr, C, hanswer⟩ := hreads
  exact ⟨fun q i => Fin.cast h.symm (L.address b (addr q i)), C, hanswer⟩

/-- A circuit on a legacy leaf table reads the corresponding block of the concatenation. -/
theorem withCommonLeafStorage_readsLeafWithXor {n s : ℕ} (P : PreprocessedPIRScheme n s)
    {b : Fin s} {p g : ℕ} (h : ReadsWithXor (P.prep b) (P.toPIRScheme.answer b) p g) :
    (withCommonLeafStorage P).ReadsLeafWithXor (leafLayoutOf P) rfl b p g := by
  unfold CommonPreprocessedPIRScheme.ReadsLeafWithXor
  rw [withCommonLeafStorage_toPIRScheme]
  change ReadsWithXor (fun x i => (leafLayoutOf P).concatenate x ((leafLayoutOf P).address b i))
    (P.toPIRScheme.answer b) p g
  simpa only [concatenate_at_address, leafLayoutOf] using h

/-- Concatenating the storage preserves correctness, privacy, communication and each leaf's
probe and gate bounds. The storage constant absorbs the number of leaves. -/
theorem withCommonLeafStorage_probe_bounds {n t : ℕ} (P : PreprocessedPIRScheme n (t + 1))
    {α ε C Ks Ka : ℝ} (h : P.DepirTConclusion α ε C Ks Ka) :
    (withCommonLeafStorage P).DepirTConclusion α ε C (((t + 1 : ℕ) : ℝ) * Ks) Ka ∧
      (withCommonLeafStorage P).LeafProbeBounds (leafLayoutOf P) ε Ka := by
  obtain ⟨hc, hp, hcomm, hserver⟩ := h
  have hstorage := commonLeafStorage_length_le P (fun b => (hserver b).1)
  have hleaf : (withCommonLeafStorage P).LeafProbeBounds (leafLayoutOf P) ε Ka := by
    refine ⟨rfl, fun _ => rfl, fun b => ?_⟩
    obtain ⟨p, g, hp, hg, hread⟩ := (hserver b).2
    exact ⟨p, g, hp, hg, withCommonLeafStorage_readsLeafWithXor P hread⟩
  refine ⟨?_, hleaf⟩
  unfold CommonPreprocessedPIRScheme.DepirTConclusion
  rw [withCommonLeafStorage_toPIRScheme]
  refine ⟨hc, hp, hcomm, by simpa only [mul_assoc] using hstorage, fun b => ?_⟩
  obtain ⟨hEq, _, hb⟩ := hleaf
  obtain ⟨p, g, hp, hg, hreads⟩ := hb b
  have hglobal := readsWithXor_of_readsLeafWithXor hreads
  rw [withCommonLeafStorage_toPIRScheme] at hglobal
  exact ⟨p, g, hp, hg, hglobal⟩

/-- The change from the legacy order to the canonical order preserves the probe and gate bounds,
since each local address can be translated by the inverse storage permutation. -/
theorem treeLocal_probe_bounds {n t jStar : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hStar : 1 ≤ jStar) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    {α ε C Ks Ka : ℝ} (h : (treeLegacy n t jStar hn ht hStar hJ).DepirTConclusion α ε C Ks Ka) :
    (treeLocal n t jStar hn ht hStar hJ).DepirTConclusion α ε C Ks Ka := by
  obtain ⟨hc, hp, hcomm, hserver⟩ := h
  unfold PreprocessedPIRScheme.DepirTConclusion
  rw [treeLocal_toPIRScheme]
  refine ⟨hc, hp, hcomm, fun b => ⟨(hserver b).1, ?_⟩⟩
  obtain ⟨p, g, hp, hg, addr, circuit, hanswer⟩ := (hserver b).2
  let coord := treeLeafAddress n t jStar hn ht hStar hJ b
  refine ⟨p, g, hp, hg, fun q i => coord.symm (addr q i), circuit, fun x q => ?_⟩
  have hbits :
      (fun i => (treeLegacy n t jStar hn ht hStar hJ).prep b x (addr q i)) =
        fun i => (treeLocal n t jStar hn ht hStar hJ).prep b x (coord.symm (addr q i)) := by
    funext i
    change _ = (treeLegacy n t jStar hn ht hStar hJ).prep b x (coord (coord.symm (addr q i)))
    rw [Equiv.apply_symm_apply]
  exact (hanswer x q).trans (congrArg circuit.eval hbits)

/-- The balanced canonical tree at the least admissible cutoff has the stated probe budgets
on one common string, with all probes of each server in its own block. -/
theorem tree_probe_bounds (hcounts : Statements.lem_depir_counts) {t : ℕ} (ht : 2 ≤ t)
    {ε : ℝ} (hε : 0 < ε) :
    let r := Nat.clog 2 (t + 1)
    let jStar := TreeBuild.leastStage t ε hε
    let α := DepirT.storageExponent r jStar
    ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n ≥ n₀,
      ∃ (hn₂ : 2 ≤ n) (hJ : r * jStar < firstTreeStage n),
        let hStar := TreeBuild.leastStage_pos t ε hε
        let P := TREE n t jStar hn₂ ht hStar hJ
        P.DepirTConclusion α ε (DepirT.commCoefficient r jStar) (((t + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ α)) 2 ∧
          P.LeafProbeBounds (treeLayout n t jStar hn₂ ht hStar hJ) ε 2 := by
  obtain ⟨n₀, hstand⟩ := eventually_atTop.mp (TreeBuild.eventually_standing ht hε)
  refine ⟨max 4 n₀, le_max_left _ _, fun n hn => ?_⟩
  obtain ⟨hn₄, hJ, hout, _⟩ := hstand n (le_of_max_le_right hn)
  have hn₂ : 2 ≤ n := by omega
  let hStar := TreeBuild.leastStage_pos t ε hε
  have hLegacy := TreeBuild.scheme_conclusion Legacy.lem_depir_tree hcounts
    (treeConfiguration hStar) hn₄ ht hJ hε (TreeBuild.leastStage_spec t ε hε).1 hout
  refine ⟨hn₂, hJ, ?_⟩
  exact withCommonLeafStorage_probe_bounds _ (treeLocal_probe_bounds hn₂ ht hStar hJ hLegacy)

end DesignPIR.Lib.RProbes
