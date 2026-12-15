import DesignPIR.Lib.RAddr.WideMasks
import DesignPIR.Lib.SummariesAlt.EmitPathGeometry

/-! The physical preorder workspace when masks at the root can occupy two words. -/

namespace DesignPIR.Lib.RAddr

open Cslib.WordRAM Summaries

/-- The high-word suffix starts after the original preorder workspace. -/
def rootMaskSuffixBase (base jStar depth : ℕ) : ℕ :=
  base + nodeWorkspaceWords jStar depth

/-- Root lowering high words are current, next and subset, in that order. -/
def rootLoweringHighOffset (row : ℕ) (field : Fin 3) : ℕ :=
  2 + 3 * row + field.val

/-- The low words of root lowerings retain their original preorder locations. -/
def rootLoweringLowOffset (row : ℕ) (field : Fin 3) : ℕ :=
  10 + 5 * row + field.val

/-- The root suffix contains the final and lifted masks followed by the three
position masks of every lowering row. A terminal path uses no suffix. -/
def rootMaskSuffixWords (W : ℕ) : DecodedPath → List ℕ
  | .terminal _ => []
  | .node row _ _ =>
      [row.finalAnswer / 2 ^ W, row.liftedAnswer / 2 ^ W] ++
        row.lowerings.flatMap fun rl => [rl.current / 2 ^ W, rl.next / 2 ^ W, rl.subset / 2 ^ W]

/-- Earlier preorder offsets contain low words, followed by the root suffix.
A word already fitting the physical width retains its old value. -/
def wideRootWorkspaceWords (W : ℕ) (path : DecodedPath) : List ℕ :=
  path.workspaceWords.map (· % 2 ^ W) ++ rootMaskSuffixWords W path

/-- Extra words reserved by the compiler for the root. -/
def rootMaskSuffixSize (jStar : ℕ) : ℕ → ℕ
  | 0 => 0
  | depth + 1 => 2 + 3 * (jStar + depth)

@[simp]
theorem rootMaskSuffixWords_length_node (W : ℕ) (row : DecodedNode) (left right : DecodedPath) :
    (rootMaskSuffixWords W (.node row left right)).length = 2 + 3 * row.lowerings.length := by
  simp only [rootMaskSuffixWords, List.length_append, List.length_cons, List.length_nil]
  induction row.lowerings with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at *; omega

theorem rootMaskSuffixWords_length {W jStar depth : ℕ} {path : DecodedPath}
    (h : GeometryWorkspace jStar depth path) :
    (rootMaskSuffixWords W path).length = rootMaskSuffixSize jStar depth := by
  cases depth <;> cases path <;>
    simp_all [GeometryWorkspace, rootMaskSuffixWords, rootMaskSuffixSize]
  omega

theorem wideRootWorkspaceWords_length {W jStar depth : ℕ} {path : DecodedPath}
    (h : GeometryWorkspace jStar depth path) :
    (wideRootWorkspaceWords W path).length =
      nodeWorkspaceWords jStar depth + rootMaskSuffixSize jStar depth := by
  simp only [wideRootWorkspaceWords, List.length_append, List.length_map, h.length_words,
    rootMaskSuffixWords_length h]

/-- A pre-existing slot contains the low word of the same logical value. -/
theorem wideRootWorkspaceWords_low {W : ℕ} {path : DecodedPath} {i v : ℕ}
    (h : path.workspaceWords[i]? = some v) :
    (wideRootWorkspaceWords W path)[i]? = some (v % 2 ^ W) := by
  have hi : i < path.workspaceWords.length := by
    by_contra! hn
    rw [List.getElem?_eq_none hn] at h
    cases h
  rw [wideRootWorkspaceWords, List.getElem?_append_left (by simpa using hi),
    List.getElem?_map, h]
  rfl

/-- A high word is found after the original preorder packet. -/
theorem wideRootWorkspaceWords_high {W : ℕ} {path : DecodedPath} (i : ℕ) :
    (wideRootWorkspaceWords W path)[path.workspaceWords.length + i]? =
      (rootMaskSuffixWords W path)[i]? := by
  rw [wideRootWorkspaceWords, List.getElem?_append_right (by simp)]
  simp

@[simp]
theorem rootMaskSuffixWords_final (W : ℕ) (row : DecodedNode) (left right : DecodedPath) :
    (rootMaskSuffixWords W (.node row left right))[0]? = some (row.finalAnswer / 2 ^ W) := rfl

@[simp]
theorem rootMaskSuffixWords_lifted (W : ℕ) (row : DecodedNode) (left right : DecodedPath) :
    (rootMaskSuffixWords W (.node row left right))[1]? = some (row.liftedAnswer / 2 ^ W) := rfl

private theorem getElem?_flatMap_fixed {α β : Type} (f : α → List β) (size : ℕ)
    (hf : ∀ a, (f a).length = size) {l : List α} {i : ℕ} {a : α}
    (hl : l[i]? = some a) (k : ℕ) (hk : k < size) :
    (l.flatMap f)[size * i + k]? = (f a)[k]? := by
  induction l generalizing i with
  | nil => simp at hl
  | cons b l ih =>
    cases i with
    | zero =>
      have he : b = a := Option.some.inj hl
      subst b
      simp [List.flatMap_cons, List.getElem?_append_left (show k < (f a).length by rwa [hf])]
    | succ i =>
      have hp : (f b).length ≤ size * (i + 1) + k := by
        rw [hf, Nat.mul_add]
        omega
      rw [List.flatMap_cons, List.getElem?_append_right hp, hf,
        show size * (i + 1) + k - size = size * i + k by rw [Nat.mul_add]; omega]
      exact ih hl

/-- The three high words of lowering `i` begin at suffix offset `2 + 3*i`. -/
theorem rootMaskSuffixWords_lowering {W : ℕ} {row : DecodedNode}
    {left right : DecodedPath} {i : ℕ} {rl : DecodedLowering}
    (hrow : row.lowerings[i]? = some rl) (field : Fin 3) :
    (rootMaskSuffixWords W (.node row left right))[rootLoweringHighOffset i field]? =
      some (![rl.current / 2 ^ W, rl.next / 2 ^ W, rl.subset / 2 ^ W] field) := by
  let f (r : DecodedLowering) := [r.current / 2 ^ W, r.next / 2 ^ W, r.subset / 2 ^ W]
  let hdr := [row.finalAnswer / 2 ^ W, row.liftedAnswer / 2 ^ W]
  change (hdr ++ row.lowerings.flatMap f)[2 + 3 * i + field.val]? = _
  have hk : hdr.length ≤ 2 + 3 * i + field.val := by change 2 ≤ _; omega
  rw [List.getElem?_append_right hk, show hdr.length = 2 by rfl,
    show 2 + 3 * i + field.val - 2 = 3 * i + field.val by omega,
    getElem?_flatMap_fixed f 3 (fun _ => rfl) hrow field.val field.isLt]
  fin_cases field <;> rfl

/-- The three low words of lowering `i` use its original current, next and subset slots. -/
theorem rootWorkspaceWords_lowering {row : DecodedNode}
    {left right : DecodedPath} {i : ℕ} {rl : DecodedLowering}
    (hrow : row.lowerings[i]? = some rl) (field : Fin 3) :
    (DecodedPath.node row left right).workspaceWords[rootLoweringLowOffset i field]? =
      some (![rl.current, rl.next, rl.subset] field) := by
  change (row.words ++ ((left.preorderRows ++ right.preorderRows).flatMap DecodedNode.words))[10 + 5 * i + field.val]? = _
  have hi : i < row.lowerings.length := by
    by_contra! hn
    rw [List.getElem?_eq_none hn] at hrow
    cases hrow
  rw [List.getElem?_append_left (by rw [DecodedNode.length_words]; have := field.isLt; omega)]
  let hdr := [row.precedingStage, row.pivot, row.leftAnswer, row.rightAnswer, row.finalAnswer,
    row.liftedAnswer, row.basisIndex, row.leftPoint, row.rightPoint]
  change (hdr ++ row.lowerings.flatMap DecodedLowering.words)[10 + 5 * i + field.val]? = _
  have hk : hdr.length ≤ 10 + 5 * i + field.val := by change 9 ≤ _; omega
  rw [List.getElem?_append_right hk, show hdr.length = 9 by rfl,
    show 10 + 5 * i + field.val - 9 = 5 * i + (1 + field.val) by omega,
    getElem?_flatMap_fixed DecodedLowering.words 5 (fun _ => rfl) hrow (1 + field.val)
      (by have := field.isLt; omega)]
  fin_cases field <;> rfl

/-- Reading the two physical cells of a mask recovers the original natural-number mask. -/
theorem twoWordValue_split (W v : ℕ) :
    twoWordValue W (v % 2 ^ W) (v / 2 ^ W) = v := by
  rw [twoWordValue_eq_add (Nat.mod_lt _ (Nat.two_pow_pos W)), Nat.mul_comm]
  exact Nat.mod_add_div _ _

end DesignPIR.Lib.RAddr
