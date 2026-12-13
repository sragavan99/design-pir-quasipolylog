import DesignPIR.Lib.TreeBuild.Coordinates

/-! Join two masked executions. Its seed order agrees with the client coordinates. -/

namespace DesignPIR.Lib.TreeBuild

/-- A subtree with explicitly chosen leaf servers and a client execution. -/
structure Branch (n : ℕ) (T : ServerTree) (X O : Type) where
  servers : Fin T.numLeaves → DepirStoredServer (Bits n)
  run : DepirSubtreeExecution servers X O

namespace Branch

variable {n : ℕ} {left right : ServerTree} {Q R : Type}
variable (L : Branch n left Q R) (R₁ : Branch n right Q R)

/-- Join the leaves of two branches in their server order. -/
def forkServers : Fin (BinaryTree.node () left right).numLeaves → DepirStoredServer (Bits n) :=
  Fin.addCases L.servers R₁.servers

theorem forkServers_left (b : Fin left.numLeaves) :
    forkServers L R₁ (Fin.castAdd right.numLeaves b) = L.servers b :=
  Fin.addCases_left b

theorem forkServers_right (b : Fin right.numLeaves) :
    forkServers L R₁ (Fin.natAdd left.numLeaves b) = R₁.servers b :=
  Fin.addCases_right b

private theorem forkServers_eq_left :
    L.servers = fun b => forkServers L R₁ (Fin.castAdd right.numLeaves b) :=
  (funext (forkServers_left L R₁)).symm

private theorem forkServers_eq_right :
    R₁.servers = fun b => forkServers L R₁ (Fin.natAdd left.numLeaves b) :=
  (funext (forkServers_right L R₁)).symm

/-- Regard the left execution as using the left interval of the joined servers. -/
def forkLeft : DepirSubtreeExecution (fun b => forkServers L R₁ (Fin.castAdd right.numLeaves b)) Q R :=
  forkServers_eq_left L R₁ ▸ L.run

/-- Regard the right execution as using the right interval of the joined servers. -/
def forkRight : DepirSubtreeExecution (fun b => forkServers L R₁ (Fin.natAdd left.numLeaves b)) Q R :=
  forkServers_eq_right L R₁ ▸ R₁.run

private theorem transport_seedLength {S S' : Fin left.numLeaves → DepirStoredServer (Bits n)}
    (h : S = S') (run : DepirSubtreeExecution S Q R) :
    (h ▸ run : DepirSubtreeExecution S' Q R).seedLength = run.seedLength := by
  subst S'
  rfl

@[simp] theorem forkLeft_seedLength : (forkLeft L R₁).seedLength = L.run.seedLength :=
  transport_seedLength (forkServers_eq_left L R₁) L.run

@[simp] theorem forkRight_seedLength : (forkRight L R₁).seedLength = R₁.run.seedLength :=
  transport_seedLength (forkServers_eq_right L R₁) R₁.run

section Masks

variable {X O : Type} [Fintype X] {e j q : ℕ}
variable {left right : ServerTree}
variable (queryCoord : MaskCoordinate X e (lagrangeQueryCap j) ≃ Fin q)
variable (L : Branch n left (MaskCoordinate X e (lagrangeQueryCap j)) (O × MaskCoordinate X e j))
variable (R₁ : Branch n right (MaskCoordinate X e (lagrangeQueryCap j)) (O × MaskCoordinate X e j))

/-- The right mask is the left mask plus the target monomials. -/
def rightQuery (mask : MaskCoordinate X e (lagrangeQueryCap j) → F2) (x : X → F2) :
    MaskCoordinate X e (lagrangeQueryCap j) → F2 :=
  fun s => mask s + cubeMono s.val x

/-- Execute the two branches on their masked queries, then contract the XOR outputs
against the target monomials. -/
noncomputable def fork : Branch n (.node () left right) X O :=
  let servers := forkServers L R₁
  let runL := forkLeft L R₁
  let runR := forkRight L R₁
  let seed := splitSeed queryCoord runL.seedLength runR.seedLength
  ⟨servers, ⟨q + (runL.seedLength + runR.seedLength),
    fun x ω =>
      Fin.addCases (motive := fun b => Bits (servers b).queryLength)
        (runL.query (seed ω).1 (seed ω).2.1)
        (runR.query (rightQuery (seed ω).1 x) (seed ω).2.2),
    fun x ω answers o => ∑ s : MaskCoordinate X e j, cubeMono s.val x *
      (runL.reconstruct (seed ω).1 (seed ω).2.1
        (fun b => answers (Fin.castAdd right.numLeaves b)) (o, s) +
      runR.reconstruct (rightQuery (seed ω).1 x) (seed ω).2.2
        (fun b => answers (Fin.natAdd left.numLeaves b)) (o, s))⟩⟩

@[simp] theorem fork_seedLength :
    (fork queryCoord L R₁).run.seedLength = q + (L.run.seedLength + R₁.run.seedLength) := by
  change q + ((forkLeft L R₁).seedLength + (forkRight L R₁).seedLength) = _
  rw [forkLeft_seedLength, forkRight_seedLength]

end Masks

section Follows

variable {jStar j e D q : ℕ} {Alphabet X I O : Type} [Fintype Alphabet]
variable [Fintype X] [DecidableEq X] [Fintype I] [Fintype O]
variable {stages : (j : ℕ) → Option (DepirStageData j jStar)}
variable {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}

private theorem transport_follows {T : ServerTree}
    {S S' : Fin T.numLeaves → DepirStoredServer (Bits n)}
    {leaf : (S : Fin 1 → DepirStoredServer (Bits n)) → DepirSubtreeExecution S X O → Prop}
    {run : DepirSubtreeExecution S X O} (hEq : S = S')
    (h : followsMaskedTree jStar stages T j e task diamond leaf run) :
    followsMaskedTree jStar stages T j e task diamond leaf
      (hEq ▸ run : DepirSubtreeExecution S' X O) := by
  subst S'
  exact h

open Classical in
/-- The two concrete child executions satisfy the recursive masked-tree specification. -/
theorem fork_follows
    (hStar : 1 ≤ jStar) (hj : jStar < j) (hAlphabet : 2 ≤ Fintype.card Alphabet)
    (hX : 1 ≤ Fintype.card X) (he : 1 ≤ e) (hO : 1 ≤ Fintype.card O)
    (hDegree : task.hasSelectorDegree e) (hD : D ≤ lagrangeWidth j)
    (stage : DepirStageData j jStar) (hStage : stages j = some stage)
    (summaries : BlockSummaryFamily Alphabet stage.labels)
    (hSummaries : summaries.Valid stage.data) (hLayout : summaries.HasEntryLayout stage.data)
    (answer : Bits n → (MaskCoordinate X e (lagrangeQueryCap j) → F2) → O × MaskCoordinate X e j → F2)
    (hAnswer : task.isMaskedAnswer (lagrangeTower j) hD diamond
      (lagrangeQueryDictionary j) (lagrangeAnswerDictionary j) answer)
    (child : PolynomialSelectorTask (Bits n) (Fin (lagrangeWidth jStar) → Alphabet)
      (MaskCoordinate X e (lagrangeQueryCap j)) (I × TabulationPair Alphabet stage.labels)
      (O × MaskCoordinate X e j) (truncationBlocks j jStar))
    (hChild : task.isMaskedChild hD diamond stage.valid.labels_valid summaries answer child)
    (queryCoord : MaskCoordinate X e (lagrangeQueryCap j) ≃ Fin q)
    (L : Branch n left (MaskCoordinate X e (lagrangeQueryCap j)) (O × MaskCoordinate X e j))
    (R₁ : Branch n right (MaskCoordinate X e (lagrangeQueryCap j)) (O × MaskCoordinate X e j))
    (leaf : (S : Fin 1 → DepirStoredServer (Bits n)) → DepirSubtreeExecution S X O → Prop) :
    let nextLeaf :=
      fun (S : Fin 1 → DepirStoredServer (Bits n))
          (run : DepirSubtreeExecution S (MaskCoordinate X e (lagrangeQueryCap j)) (O × MaskCoordinate X e j)) =>
        run.seedLength = 0 ∧
        ∃ (g : ℕ) (qc : MaskCoordinate X e (lagrangeQueryCap j) ≃ Fin (S 0).queryLength)
          (ac : (O × MaskCoordinate X e j) ≃ Fin (S 0).answerLength),
          task.tabulatesMaskedAnswer hD diamond stage.valid.labels_valid summaries answer (S 0) g qc ac ∧
          (∀ q ω i, run.query q ω 0 i = q (qc.symm i)) ∧
          ∀ q ω answers a, run.reconstruct q ω answers a = answers 0 (ac a)
    followsMaskedTree jStar stages left (j - jStar) (2 ^ jStar) child (fun _ => diamond) nextLeaf L.run →
    followsMaskedTree jStar stages right (j - jStar) (2 ^ jStar) child (fun _ => diamond) nextLeaf R₁.run →
    followsMaskedTree jStar stages (.node () left right) j e task diamond leaf
      (fork queryCoord L R₁).run := by
  dsimp only
  intro hL hR
  rw [followsMaskedTree]
  exact ⟨hStar, hj, hAlphabet, hX, he, hO, hDegree, hD, stage, summaries, answer, child,
    forkLeft L R₁, forkRight L R₁, splitSeed queryCoord _ _, hStage, hSummaries, hLayout, hAnswer, hChild,
    fun _ _ => rfl, fun _ _ _ _ => rfl, transport_follows (forkServers_eq_left L R₁) hL,
    transport_follows (forkServers_eq_right L R₁) hR⟩

end Follows

end Branch

end DesignPIR.Lib.TreeBuild
