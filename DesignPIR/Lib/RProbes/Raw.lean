import DesignPIR.Lib.RTimingFacts.Tree
import DesignPIR.Lib.DepirT.ReadOnly

/-! # Moving the fixed XOR circuits to the client -/

namespace DesignPIR.Lib.RProbes

open RTimingFacts

/-- Keep the common stored string and queries, but send the tuple of read bits as the answer.
The client computes each original answer from the tuple before reconstructing. -/
def probeOnly {n s : ℕ} (P : CommonPreprocessedPIRScheme n s) (p g : Fin s → ℕ)
    (addr : (b : Fin s) → Bits (P.qlen b) → Fin (p b) → Fin P.dlen)
    (C : (b : Fin s) → XorCircuit (p b) (g b) (P.alen b)) :
    CommonPreprocessedPIRScheme n s :=
  let raw := DepirT.probeOnly P.toPreprocessedPIRScheme p g addr C
  { P with alen := raw.alen, answer := raw.answer, reconstruct := raw.reconstruct }

/-- Return raw probes from the common string, using the addresses in the designated
leaf blocks whenever a leaf layout is required. -/
theorem exists_probeOnly_of_depirT {n t : ℕ} {P : CommonPreprocessedPIRScheme n (t + 1)}
    {α ε C Ks Ka : ℝ} (h : P.DepirTConclusion α ε C Ks Ka)
    (hLeaf : 2 ≤ t → ∃ L : LeafTableLayout n (t + 1), P.LeafProbeBounds L ε Ka) :
    ∃ Q : CommonPreprocessedPIRScheme n (t + 1),
      Q.toPIRScheme.Correct (pirTask n) ∧ Q.toPIRScheme.TPrivate t ∧
      (Q.toPIRScheme.comm : ℝ) ≤
        (P.toPIRScheme.comm : ℝ) + ((t + 1 : ℕ) : ℝ) * (Ka * (n : ℝ) ^ ε) ∧
      Q.dlen = P.dlen ∧
      (∀ b, (Q.alen b : ℝ) ≤ Ka * (n : ℝ) ^ ε ∧ ReadsOnly Q.prep (Q.toPIRScheme.answer b)) ∧
      (2 ≤ t → ∃ (L : LeafTableLayout n (t + 1)) (h : Q.dlen = L.storageLength),
        (∀ x, Q.prep x = L.concatenate x ∘ Fin.cast h) ∧ ∀ b, Q.ReadsLeafOnly L h b) := by
  classical
  obtain ⟨hcorrect, hprivate, _, _, hserver⟩ := h
  obtain ⟨p, g, hp, addr, circuits, hanswer, hlocal⟩ :
      ∃ p g : Fin (t + 1) → ℕ, (∀ b, (p b : ℝ) ≤ Ka * (n : ℝ) ^ ε) ∧
        ∃ (addr : (b : Fin (t + 1)) → Bits (P.qlen b) → Fin (p b) → Fin P.dlen)
          (circuits : (b : Fin (t + 1)) → XorCircuit (p b) (g b) (P.alen b)),
          (∀ b x q, P.toPIRScheme.answer b x q =
            (circuits b).eval (fun i => P.prep x (addr b q i))) ∧
          (2 ≤ t → ∃ (L : LeafTableLayout n (t + 1)) (h : P.dlen = L.storageLength),
            (∀ x, P.prep x = L.concatenate x ∘ Fin.cast h) ∧
            ∃ a : (b : Fin (t + 1)) → Bits (P.qlen b) → Fin (p b) → Fin (L.length b),
              ∀ b q i, addr b q i = Fin.cast h.symm (L.address b (a b q i))) := by
    by_cases ht : 2 ≤ t
    · obtain ⟨L, hlen, hprep, hb⟩ := hLeaf ht
      choose p g hp _ hreads using hb
      simp only [CommonPreprocessedPIRScheme.ReadsLeafWithXor, ReadsWithXor] at hreads
      choose a C hanswer using hreads
      exact ⟨p, g, hp, fun b q i => Fin.cast hlen.symm (L.address b (a b q i)), C, hanswer,
        fun _ => ⟨L, hlen, hprep, a, fun _ _ _ => rfl⟩⟩
    · choose p g hp _ hreads using hserver
      unfold ReadsWithXor at hreads
      choose addr C hanswer using hreads
      exact ⟨p, g, hp, addr, C, hanswer, fun ht' => (ht ht').elim⟩
  let Q := probeOnly P p g addr circuits
  refine ⟨Q, DepirT.probeOnly_correct P.toPreprocessedPIRScheme p g addr circuits hcorrect hanswer,
    DepirT.probeOnly_tPrivate P.toPreprocessedPIRScheme p g addr circuits hprivate,
    DepirT.probeOnly_comm_le P.toPreprocessedPIRScheme p g addr circuits hp, rfl,
    fun b => ⟨hp b, addr b, fun _ _ => rfl⟩, ?_⟩
  intro ht
  obtain ⟨L, hlen, hprep, a, ha⟩ := hlocal ht
  refine ⟨L, hlen, hprep, fun b => ⟨a b, fun x q => ?_⟩⟩
  funext i
  exact congrArg (P.prep x) (ha b q i)

/-- For a fixed small database, every server can return its own block, which stores
the whole database. All queries are empty and each answer consists solely of raw reads. -/
theorem fullDatabaseCommon_probe_bounds (n t : ℕ) :
    let Q := withCommonLeafStorage (DepirT.fullDatabaseScheme n t)
    Q.toPIRScheme.Correct (pirTask n) ∧ Q.toPIRScheme.TPrivate t ∧
      Q.toPIRScheme.comm = (t + 1) * n ∧ Q.dlen = (t + 1) * n ∧
      (∀ b, Q.alen b = n ∧ ReadsOnly Q.prep (Q.toPIRScheme.answer b)) ∧
      ∃ (L : LeafTableLayout n (t + 1)) (h : Q.dlen = L.storageLength),
        (∀ x, Q.prep x = L.concatenate x ∘ Fin.cast h) ∧ ∀ b, Q.ReadsLeafOnly L h b := by
  let P := DepirT.fullDatabaseScheme n t
  let L := leafLayoutOf P
  let Q := withCommonLeafStorage P
  have hlen : Q.dlen = (t + 1) * n := by
    change L.storageLength = _
    simp [L, P, LeafTableLayout.storageLength, leafLayoutOf, DepirT.fullDatabaseScheme]
  change Q.toPIRScheme.Correct (pirTask n) ∧ _
  rw [show Q.toPIRScheme = P.toPIRScheme from withCommonLeafStorage_toPIRScheme P]
  refine ⟨DepirT.fullDatabaseScheme_correct n t, DepirT.fullDatabaseScheme_tPrivate n t,
    DepirT.fullDatabaseScheme_comm n t, hlen, fun b => ⟨rfl, ?_⟩, L, rfl, fun _ => rfl, ?_⟩
  · refine ⟨fun _ i => L.address b i, fun x q => ?_⟩
    change x = fun i => L.concatenate x (L.address b i)
    simp only [concatenate_at_address]
    rfl
  · intro b
    exact ⟨fun _ i => i, fun _ _ => rfl⟩

end DesignPIR.Lib.RProbes
