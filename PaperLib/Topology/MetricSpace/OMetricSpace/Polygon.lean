module

public import PaperLib.Topology.MetricSpace.OMetricSpace.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Tree.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Polygon $O$-Inequalities, Parenthesization Trees, $\mathbf{o}$-Series, and $b$-Metric Evaluations

Under standard Lean axioms, this module develops binary-tree parenthesization evaluations, Catalan
enumeration of $n$-ary $\mathbf{o}$-expressions, polygon $O$-inequalities, split-index patterns
and canonical trees, associativity collapse, and closed-form $b$-metric evaluations:

1. **Binary tree evaluation, Catalan bounds, and polygon $O$-inequality**: recursive slice
   evaluation `PaperLib.OMetric.evalTreeAt`, finite-tuple evaluation `PaperLib.OMetric.evalTree`,
   the family `PaperLib.OMetric.omegaFamily` of $n$-node parenthesizations with cardinality bounded
   by `catalan n`, closure and monotonicity preservation, and the general polygon inequalities
   `PaperLib.OMetric.IsOMetric.polygon_inequality` and
   `PaperLib.OMetric.IsOMetric.polygon_inequality_evalTree`.
2. **Integer patterns and $\mathbf{o}$-series**: split-index pattern sequences
   `PaperLib.OMetric.IsPatternSeq`, pattern trees `PaperLib.OMetric.patternTree`, canonical trees
   `PaperLib.OMetric.fifoTree`, `PaperLib.OMetric.lifoTree`, `PaperLib.OMetric.aisoTree`, and
   `PaperLib.OMetric.dyadicTree`, general tree patterns `PaperLib.OMetric.IsTreePattern`, partial
   $\mathbf{o}$-sums `PaperLib.OMetric.oSeriesPartial`, and $\mathbf{o}$-series convergence
   `PaperLib.OMetric.IsOComposable`.
3. **Associativity collapse**: reduction of arbitrary parenthesizations to the FIFO tree
   `PaperLib.OMetric.fifoTree` for associative operations closed on $I$, with specializations to
   sums, products, and suprema.
4. **$b$-Metric scaling (`o u v = s * (u + v)`)**: leaf-depth formula, exact closed forms for
   `PaperLib.OMetric.lifoTree` and `PaperLib.OMetric.fifoTree`, exact power-of-two formula and
   logarithmic $s^{\lceil \log_2 n \rceil}$ upper bounds for `PaperLib.OMetric.dyadicTree` and
   `PaperLib.OMetric.aisoTree`, and the dyadic $b$-metric polygon inequality.
5. **Non-associative witnesses**: concrete $b$-metric polygon bound on
   $(\mathbb{R}, \mathrm{sqDist})$, explicit separation between `PaperLib.OMetric.fifoTree` and
   `PaperLib.OMetric.lifoTree` at $s = 2$, and a geometric sequence that is
   $\mathbf{o}$-composable under `PaperLib.OMetric.lifoTree` but diverges under
   `PaperLib.OMetric.fifoTree`.

## Main definitions

- `PaperLib.OMetric.evalTreeAt`, `PaperLib.OMetric.evalTree`,
  `PaperLib.OMetric.evalTreeOfNumNodes`, `PaperLib.OMetric.omegaFamily`.
- `PaperLib.OMetric.IsPatternSeq`, `PaperLib.OMetric.patternTree`, `PaperLib.OMetric.fifoTree`,
  `PaperLib.OMetric.lifoTree`, `PaperLib.OMetric.aisoTree`, `PaperLib.OMetric.dyadicTree`.
- `PaperLib.OMetric.IsTreePattern`, `PaperLib.OMetric.oSeriesPartial`,
  `PaperLib.OMetric.IsOComposable`, `PaperLib.OMetric.leafDepth`.

## Main results

- `PaperLib.OMetric.omegaFamily_finite`, `PaperLib.OMetric.omegaFamily_ncard_le_catalan`,
  `PaperLib.OMetric.IsOMetric.polygon_inequality`,
  `PaperLib.OMetric.IsOMetric.polygon_inequality_evalTree`.
- `PaperLib.OMetric.evalTreeAt_eq_evalTreeAt_fifoTree_of_assoc`,
  `PaperLib.OMetric.evalTreeAt_eq_of_numLeaves_eq_of_assoc`, `PaperLib.OMetric.evalTreeAt_add`,
  `PaperLib.OMetric.evalTreeAt_mul`, `PaperLib.OMetric.evalTreeAt_max`.
- `PaperLib.OMetric.evalTreeAt_bMetric_eq_sum_leafDepth`,
  `PaperLib.OMetric.evalTreeAt_bMetric_lifoTree`,
  `PaperLib.OMetric.evalTreeAt_bMetric_fifoTree`,
  `PaperLib.OMetric.evalTreeAt_bMetric_dyadicTree_pow_two`,
  `PaperLib.OMetric.evalTreeAt_bMetric_dyadicTree_le`,
  `PaperLib.OMetric.evalTreeAt_bMetric_aisoTree_le`,
  `PaperLib.OMetric.isBMetric_polygon_dyadic_le`.
- `PaperLib.OMetric.sqDist_polygon_dyadic_le`,
  `PaperLib.OMetric.evalTreeAt_bMetric_fifoTree_three_ne_lifoTree_three`,
  `PaperLib.OMetric.isOComposable_bMetric_lifoTree_geom`,
  `PaperLib.OMetric.not_isOComposable_bMetric_fifoTree_geom`.

## References

- H. O. Olaoluwa, A. O. Ige, and J. O. Olaleru, *O-metrics: new metric-types, polygon inequalities
  and fixed point theorems*, Arabian Journal of Mathematics (2025),
  `doi:10.1007/s40065-025-00493-4`.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge Studies in Advanced Mathematics,
  Cambridge University Press, 1999, `doi:10.1017/cbo9780511609589`.
- S. Czerwik, *Nonlinear set-valued contraction mappings in b-metric spaces*, Atti del Seminario
  Matematico e Fisico dell'Università di Modena **46** (1998), 263–276.
- W. A. Kirk and N. Shahzad, *Fixed Point Theory in Distance Spaces*, Springer, 2014,
  `doi:10.1007/978-3-319-10927-5`.
-/

public section

namespace PaperLib.OMetric

/-! ### Binary Tree Evaluation, Catalan Enumeration, and Polygon $O$-Inequalities -/

section TreeEvaluation

/-- Evaluate a binary parenthesization tree `t` with respect to a binary operation `o` on the
contiguous slice `seq k, seq (k + 1), ..., seq (k + t.numLeaves - 1)`. -/
@[expose]
def evalTreeAt (o : ℝ → ℝ → ℝ) : BinaryTree Unit → (ℕ → ℝ) → ℕ → ℝ
  | .nil, seq, k => seq k
  | .node _ l r, seq, k =>
    o (evalTreeAt o l seq k) (evalTreeAt o r seq (k + l.numLeaves))

/-- Definitional unfolding of `PaperLib.OMetric.evalTreeAt`. -/
lemma evalTreeAt_def (o : ℝ → ℝ → ℝ) (t : BinaryTree Unit) (seq : ℕ → ℝ) (k : ℕ) :
    evalTreeAt o t seq k =
      match t with
      | .nil => seq k
      | .node _ l r => o (evalTreeAt o l seq k) (evalTreeAt o r seq (k + l.numLeaves)) := by
  cases t <;> rfl

/-- Evaluation of a single-leaf tree `.nil` returns `seq k`. -/
@[simp, grind =]
lemma evalTreeAt_nil (o : ℝ → ℝ → ℝ) (seq : ℕ → ℝ) (k : ℕ) :
    evalTreeAt o .nil seq k = seq k := rfl

/-- Evaluation of a node combines the evaluations of the left slice at `k` and the right slice
at `k + l.numLeaves` using `o`. -/
@[simp, grind =]
lemma evalTreeAt_node (o : ℝ → ℝ → ℝ) (l r : BinaryTree Unit) (seq : ℕ → ℝ) (k : ℕ) :
    evalTreeAt o (.node () l r) seq k =
      o (evalTreeAt o l seq k) (evalTreeAt o r seq (k + l.numLeaves)) := rfl

/-- `PaperLib.OMetric.evalTreeAt` depends only on values of `seq` in `[k, k + t.numLeaves)`. -/
theorem evalTreeAt_congr (o : ℝ → ℝ → ℝ) (t : BinaryTree Unit) {seq₁ seq₂ : ℕ → ℝ} {k : ℕ}
    (hseq : ∀ i, k ≤ i → i < k + t.numLeaves → seq₁ i = seq₂ i) :
    evalTreeAt o t seq₁ k = evalTreeAt o t seq₂ k := by
  induction t using BinaryTree.unitRecOn generalizing k with
  | base =>
    exact hseq k le_rfl (by simp)
  | ind l r ihl ihr =>
    simp only [evalTreeAt_node, BinaryTree.numLeaves] at hseq ⊢
    rw [ihl (fun i hi₁ hi₂ ↦ hseq i hi₁ (by omega)),
      ihr (fun i hi₁ hi₂ ↦ hseq i (by omega) (by omega))]

/-- Shifting the input sequence by `m` shifts the starting index of `PaperLib.OMetric.evalTreeAt` by
`m`. -/
theorem evalTreeAt_shift (o : ℝ → ℝ → ℝ) (t : BinaryTree Unit) (seq : ℕ → ℝ) (k m : ℕ) :
    evalTreeAt o t (fun i ↦ seq (i + m)) k = evalTreeAt o t seq (k + m) := by
  induction t using BinaryTree.unitRecOn generalizing k with
  | base => rfl
  | ind l r ihl ihr =>
    simp only [evalTreeAt_node]
    rw [ihl k, ihr (k + l.numLeaves), add_right_comm]

/-- Closure of `I` under `o` is preserved by `PaperLib.OMetric.evalTreeAt` whenever all slice
entries lie in `I`. -/
theorem evalTreeAt_mem {I : Set ℝ} {o : ℝ → ℝ → ℝ}
    (hclosed : ∀ u ∈ I, ∀ v ∈ I, o u v ∈ I) (t : BinaryTree Unit) {seq : ℕ → ℝ} {k : ℕ}
    (hseq : ∀ i, k ≤ i → i < k + t.numLeaves → seq i ∈ I) :
    evalTreeAt o t seq k ∈ I := by
  induction t using BinaryTree.unitRecOn generalizing k with
  | base =>
    exact hseq k le_rfl (by simp)
  | ind l r ihl ihr =>
    simp only [evalTreeAt_node, BinaryTree.numLeaves] at hseq ⊢
    exact hclosed _ (ihl (fun i hi₁ hi₂ ↦ hseq i hi₁ (by omega)))
      _ (ihr (fun i hi₁ hi₂ ↦ hseq i (by omega) (by omega)))

/-- Coordinatewise monotonicity of `o` on `I × I` extends to `PaperLib.OMetric.evalTreeAt`. -/
theorem evalTreeAt_mono {I : Set ℝ} {o : ℝ → ℝ → ℝ}
    (hclosed : ∀ u ∈ I, ∀ v ∈ I, o u v ∈ I)
    (hmono : ∀ u₁ u₂ v₁ v₂, u₁ ∈ I → u₂ ∈ I → v₁ ∈ I → v₂ ∈ I →
      u₁ ≤ u₂ → v₁ ≤ v₂ → o u₁ v₁ ≤ o u₂ v₂)
    (t : BinaryTree Unit) {seq₁ seq₂ : ℕ → ℝ} {k : ℕ}
    (hmem₁ : ∀ i, k ≤ i → i < k + t.numLeaves → seq₁ i ∈ I)
    (hmem₂ : ∀ i, k ≤ i → i < k + t.numLeaves → seq₂ i ∈ I)
    (hle : ∀ i, k ≤ i → i < k + t.numLeaves → seq₁ i ≤ seq₂ i) :
    evalTreeAt o t seq₁ k ≤ evalTreeAt o t seq₂ k := by
  induction t using BinaryTree.unitRecOn generalizing k with
  | base =>
    exact hle k le_rfl (by simp)
  | ind l r ihl ihr =>
    simp only [evalTreeAt_node, BinaryTree.numLeaves] at hmem₁ hmem₂ hle ⊢
    have hl₁ : evalTreeAt o l seq₁ k ∈ I :=
      evalTreeAt_mem hclosed l (fun i hi₁ hi₂ ↦ hmem₁ i hi₁ (by omega))
    have hl₂ : evalTreeAt o l seq₂ k ∈ I :=
      evalTreeAt_mem hclosed l (fun i hi₁ hi₂ ↦ hmem₂ i hi₁ (by omega))
    have hr₁ : evalTreeAt o r seq₁ (k + l.numLeaves) ∈ I :=
      evalTreeAt_mem hclosed r (fun i hi₁ hi₂ ↦ hmem₁ i (by omega) (by omega))
    have hr₂ : evalTreeAt o r seq₂ (k + l.numLeaves) ∈ I :=
      evalTreeAt_mem hclosed r (fun i hi₁ hi₂ ↦ hmem₂ i (by omega) (by omega))
    have hl_le := ihl (fun i hi₁ hi₂ ↦ hmem₁ i hi₁ (by omega))
      (fun i hi₁ hi₂ ↦ hmem₂ i hi₁ (by omega)) (fun i hi₁ hi₂ ↦ hle i hi₁ (by omega))
    have hr_le := ihr (k := k + l.numLeaves) (fun i hi₁ hi₂ ↦ hmem₁ i (by omega) (by omega))
      (fun i hi₁ hi₂ ↦ hmem₂ i (by omega) (by omega)) (fun i hi₁ hi₂ ↦ hle i (by omega) (by omega))
    exact hmono _ _ _ _ hl₁ hl₂ hr₁ hr₂ hl_le hr_le

/-- Evaluate a binary parenthesization tree `t` on a finite tuple `v : Fin t.numLeaves → ℝ`. -/
@[expose]
def evalTree (o : ℝ → ℝ → ℝ) (t : BinaryTree Unit) (v : Fin t.numLeaves → ℝ) : ℝ :=
  evalTreeAt o t (fun i ↦ if h : i < t.numLeaves then v ⟨i, h⟩ else 0) 0

/-- Definitional unfolding of `PaperLib.OMetric.evalTree`. -/
lemma evalTree_def (o : ℝ → ℝ → ℝ) (t : BinaryTree Unit) (v : Fin t.numLeaves → ℝ) :
    evalTree o t v =
      evalTreeAt o t (fun i ↦ if h : i < t.numLeaves then v ⟨i, h⟩ else 0) 0 := rfl

/-- `PaperLib.OMetric.evalTree` agrees with `PaperLib.OMetric.evalTreeAt` on any sequence extending
`v` from index `k`. -/
theorem evalTree_eq_evalTreeAt_shift (o : ℝ → ℝ → ℝ) (t : BinaryTree Unit)
    (v : Fin t.numLeaves → ℝ) (seq : ℕ → ℝ) (k : ℕ)
    (hseq : ∀ i : Fin t.numLeaves, seq (k + i.1) = v i) :
    evalTree o t v = evalTreeAt o t seq k := by
  have hshift : evalTreeAt o t seq k = evalTreeAt o t (fun i ↦ seq (i + k)) 0 := by
    rw [evalTreeAt_shift, zero_add]
  rw [evalTree_def, hshift]
  refine evalTreeAt_congr o t fun i _ hi₂ ↦ ?_
  rw [zero_add] at hi₂
  rw [dite_eq_left hi₂, add_comm i k, hseq ⟨i, hi₂⟩]

/-- `PaperLib.OMetric.evalTree` agrees with `PaperLib.OMetric.evalTreeAt` at `0` on any sequence
extending `v`. -/
theorem evalTree_eq_evalTreeAt (o : ℝ → ℝ → ℝ) (t : BinaryTree Unit)
    (v : Fin t.numLeaves → ℝ) (seq : ℕ → ℝ)
    (hseq : ∀ i : Fin t.numLeaves, seq i.1 = v i) :
    evalTree o t v = evalTreeAt o t seq 0 :=
  evalTree_eq_evalTreeAt_shift o t v seq 0 fun i ↦ by simpa using hseq i

/-- Evaluating `.nil` on a `1`-tuple returns its unique entry. -/
@[simp]
lemma evalTree_nil (o : ℝ → ℝ → ℝ) (v : Fin BinaryTree.nil.numLeaves → ℝ) :
    evalTree o .nil v = v ⟨0, Nat.zero_lt_one⟩ := by
  simp [evalTree]

/-- Recursive splitting of `PaperLib.OMetric.evalTree` at an internal node. -/
lemma evalTree_node (o : ℝ → ℝ → ℝ) (l r : BinaryTree Unit)
    (v : Fin (BinaryTree.node () l r).numLeaves → ℝ) :
    evalTree o (.node () l r) v =
      o (evalTree o l fun i ↦ v (Fin.castAdd r.numLeaves i))
        (evalTree o r fun i ↦ v (Fin.natAdd l.numLeaves i)) := by
  let seq : ℕ → ℝ := fun i ↦
    if h : i < (BinaryTree.node () l r).numLeaves then v ⟨i, h⟩ else 0
  have h0 : evalTree o (.node () l r) v = evalTreeAt o (.node () l r) seq 0 := rfl
  rw [h0, evalTreeAt_node, zero_add]
  have hl : evalTree o l (fun i ↦ v (Fin.castAdd r.numLeaves i)) = evalTreeAt o l seq 0 := by
    refine evalTree_eq_evalTreeAt o l _ seq fun i ↦ ?_
    have hi : i.1 < (BinaryTree.node () l r).numLeaves :=
      Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
    change (if h : i.1 < (BinaryTree.node () l r).numLeaves then v ⟨i.1, h⟩ else 0) =
      v (Fin.castAdd r.numLeaves i)
    rw [dite_eq_left hi]
    rfl
  have hr : evalTree o r (fun i ↦ v (Fin.natAdd l.numLeaves i)) =
      evalTreeAt o r seq l.numLeaves := by
    refine evalTree_eq_evalTreeAt_shift o r _ seq l.numLeaves fun i ↦ ?_
    have hi : l.numLeaves + i.1 < (BinaryTree.node () l r).numLeaves :=
      Nat.add_lt_add_left i.isLt _
    change (if h : l.numLeaves + i.1 < (BinaryTree.node () l r).numLeaves then
      v ⟨l.numLeaves + i.1, h⟩ else 0) = v (Fin.natAdd l.numLeaves i)
    rw [dite_eq_left hi]
    rfl
  rw [hl, hr]

/-- Closure of `I` under `o` is preserved by `PaperLib.OMetric.evalTree`. -/
theorem evalTree_mem {I : Set ℝ} {o : ℝ → ℝ → ℝ}
    (hclosed : ∀ u ∈ I, ∀ v ∈ I, o u v ∈ I) (t : BinaryTree Unit)
    {v : Fin t.numLeaves → ℝ} (hv : ∀ i, v i ∈ I) :
    evalTree o t v ∈ I := by
  refine evalTreeAt_mem hclosed t fun i _ hi ↦ ?_
  rw [zero_add] at hi
  rw [dite_eq_left hi]
  exact hv ⟨i, hi⟩

/-- Coordinatewise monotonicity of `o` on `I × I` extends to `PaperLib.OMetric.evalTree`. -/
theorem evalTree_mono {I : Set ℝ} {o : ℝ → ℝ → ℝ}
    (hclosed : ∀ u ∈ I, ∀ v ∈ I, o u v ∈ I)
    (hmono : ∀ u₁ u₂ v₁ v₂, u₁ ∈ I → u₂ ∈ I → v₁ ∈ I → v₂ ∈ I →
      u₁ ≤ u₂ → v₁ ≤ v₂ → o u₁ v₁ ≤ o u₂ v₂)
    (t : BinaryTree Unit) {v₁ v₂ : Fin t.numLeaves → ℝ}
    (hmem₁ : ∀ i, v₁ i ∈ I) (hmem₂ : ∀ i, v₂ i ∈ I) (hle : ∀ i, v₁ i ≤ v₂ i) :
    evalTree o t v₁ ≤ evalTree o t v₂ := by
  refine evalTreeAt_mono hclosed hmono t (fun i _ hi ↦ ?_) (fun i _ hi ↦ ?_) (fun i _ hi ↦ ?_)
  · rw [zero_add] at hi; rw [dite_eq_left hi]; exact hmem₁ ⟨i, hi⟩
  · rw [zero_add] at hi; rw [dite_eq_left hi]; exact hmem₂ ⟨i, hi⟩
  · rw [zero_add] at hi; rw [dite_eq_left hi, dite_eq_left hi]; exact hle ⟨i, hi⟩

/-- Evaluate a tree `t` known to have `n` internal nodes (hence `n + 1` leaves) on a tuple
`v : Fin (n + 1) → ℝ`. -/
@[expose]
def evalTreeOfNumNodes (o : ℝ → ℝ → ℝ) {n : ℕ} (t : BinaryTree Unit) (ht : t.numNodes = n)
    (v : Fin (n + 1) → ℝ) : ℝ :=
  evalTree o t (fun i ↦ v (Fin.cast (by rw [BinaryTree.numLeaves_eq_numNodes_succ, ht]) i))

/-- Definitional unfolding of `PaperLib.OMetric.evalTreeOfNumNodes`. -/
lemma evalTreeOfNumNodes_def (o : ℝ → ℝ → ℝ) {n : ℕ} (t : BinaryTree Unit) (ht : t.numNodes = n)
    (v : Fin (n + 1) → ℝ) :
    evalTreeOfNumNodes o t ht v =
      evalTree o t (fun i ↦ v (Fin.cast (by rw [BinaryTree.numLeaves_eq_numNodes_succ, ht]) i)) :=
  rfl

/-- The family $\Omega_{n + 1}$ of all `(n + 1)`-ary operations realized by parenthesization
trees with `n` internal nodes. -/
@[expose]
def omegaFamily (o : ℝ → ℝ → ℝ) (n : ℕ) : Set ((Fin (n + 1) → ℝ) → ℝ) :=
  Set.range fun t : { t : BinaryTree Unit // t.numNodes = n } ↦ evalTreeOfNumNodes o t.1 t.2

/-- Definitional unfolding of `PaperLib.OMetric.omegaFamily`. -/
lemma omegaFamily_def (o : ℝ → ℝ → ℝ) (n : ℕ) :
    omegaFamily o n =
      Set.range fun t : { t : BinaryTree Unit // t.numNodes = n } ↦
        evalTreeOfNumNodes o t.1 t.2 := rfl

/-- Membership characterization for `PaperLib.OMetric.omegaFamily`. -/
@[grind =]
lemma mem_omegaFamily_iff {o : ℝ → ℝ → ℝ} {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ} :
    f ∈ omegaFamily o n ↔
      ∃ (t : BinaryTree Unit) (ht : t.numNodes = n), evalTreeOfNumNodes o t ht = f :=
  ⟨fun ⟨t, ht⟩ ↦ ⟨t.1, t.2, ht⟩, fun ⟨t, ht, h⟩ ↦ ⟨⟨t, ht⟩, h⟩⟩

/-- Auxiliary characterization of `PaperLib.OMetric.omegaFamily o n` as the range over the finset
`BinaryTree.treesOfNumNodesEq n`. -/
private lemma omegaFamily_eq_range_finset (o : ℝ → ℝ → ℝ) (n : ℕ) :
    omegaFamily o n =
      Set.range (fun t : BinaryTree.treesOfNumNodesEq n ↦
        evalTreeOfNumNodes o t.1 (BinaryTree.mem_treesOfNumNodesEq.mp t.2)) := by
  ext f
  simp only [mem_omegaFamily_iff, Set.mem_range, Subtype.exists]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, BinaryTree.mem_treesOfNumNodesEq.mpr ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, BinaryTree.mem_treesOfNumNodesEq.mp ht, rfl⟩

/-- The parenthesization family `PaperLib.OMetric.omegaFamily o n` is finite for every `n`. -/
theorem omegaFamily_finite (o : ℝ → ℝ → ℝ) (n : ℕ) : (omegaFamily o n).Finite := by
  rw [omegaFamily_eq_range_finset]
  exact Set.finite_range _

/-- The number of distinct `(n + 1)`-ary operations in `PaperLib.OMetric.omegaFamily o n` is at most
`catalan n`. -/
theorem omegaFamily_ncard_le_catalan (o : ℝ → ℝ → ℝ) (n : ℕ) :
    (omegaFamily o n).ncard ≤ catalan n := by
  rw [omegaFamily_eq_range_finset, ← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe,
    BinaryTree.treesOfNumNodesEq_card_eq_catalan]

/-- Monotonicity of Catalan numbers: `catalan n ≤ catalan (n + 1)`. -/
theorem catalan_le_succ (n : ℕ) : catalan n ≤ catalan (n + 1) := by
  rw [catalan_succ]
  have hle : catalan 0 * catalan (n - 0) ≤
      ∑ i : Fin n.succ, catalan i * catalan (n - i) :=
    Finset.single_le_sum (f := fun i : Fin n.succ ↦ catalan i * catalan (n - i))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin n.succ))
  simpa using hle

/-- The cardinality bound `(omegaFamily o n).ncard ≤ catalan (n + 1)`. -/
theorem omegaFamily_ncard_le_catalan_succ (o : ℝ → ℝ → ℝ) (n : ℕ) :
    (omegaFamily o n).ncard ≤ catalan (n + 1) :=
  (omegaFamily_ncard_le_catalan o n).trans (catalan_le_succ n)

/-- General polygon $O$-inequality for an arbitrary binary tree parenthesization `t`. -/
theorem IsOMetric.polygon_inequality {X : Type*} {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ}
    {d : X → X → ℝ} (hd : IsOMetric I a o d)
    (hclosed : ∀ u ∈ I, ∀ v ∈ I, o u v ∈ I)
    (hmono : ∀ u₁ u₂ v₁ v₂, u₁ ∈ I → u₂ ∈ I → v₁ ∈ I → v₂ ∈ I →
      u₁ ≤ u₂ → v₁ ≤ v₂ → o u₁ v₁ ≤ o u₂ v₂)
    (t : BinaryTree Unit) (x : ℕ → X) (k : ℕ) :
    d (x k) (x (k + t.numLeaves)) ≤ evalTreeAt o t (fun i ↦ d (x i) (x (i + 1))) k := by
  induction t using BinaryTree.unitRecOn generalizing k with
  | base =>
    simp
  | ind l r ihl ihr =>
    simp only [BinaryTree.numLeaves, evalTreeAt_node, ← add_assoc]
    have hl_le : d (x k) (x (k + l.numLeaves)) ≤
        evalTreeAt o l (fun i ↦ d (x i) (x (i + 1))) k := ihl k
    have hr_le : d (x (k + l.numLeaves)) (x (k + l.numLeaves + r.numLeaves)) ≤
        evalTreeAt o r (fun i ↦ d (x i) (x (i + 1))) (k + l.numLeaves) := ihr (k + l.numLeaves)
    have hl_mem : evalTreeAt o l (fun i ↦ d (x i) (x (i + 1))) k ∈ I :=
      evalTreeAt_mem hclosed l fun i _ _ ↦ hd.dist_mem (x i) (x (i + 1))
    have hr_mem : evalTreeAt o r (fun i ↦ d (x i) (x (i + 1))) (k + l.numLeaves) ∈ I :=
      evalTreeAt_mem hclosed r fun i _ _ ↦ hd.dist_mem (x i) (x (i + 1))
    have htri : d (x k) (x (k + l.numLeaves + r.numLeaves)) ≤
        o (d (x k) (x (k + l.numLeaves))) (d (x (k + l.numLeaves))
          (x (k + l.numLeaves + r.numLeaves))) :=
      hd.triangle (x k) (x (k + l.numLeaves)) (x (k + l.numLeaves + r.numLeaves))
    exact htri.trans (hmono _ _ _ _ (hd.dist_mem _ _) hl_mem (hd.dist_mem _ _) hr_mem hl_le hr_le)

/-- Polygon $O$-inequality phrased for any `(n + 1)`-ary parenthesization `f ∈ omegaFamily o n`
and tuple `x : Fin (n + 2) → X`. -/
theorem IsOMetric.polygon_inequality_evalTree {X : Type*} {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ}
    {d : X → X → ℝ} (hd : IsOMetric I a o d)
    (hclosed : ∀ u ∈ I, ∀ v ∈ I, o u v ∈ I)
    (hmono : ∀ u₁ u₂ v₁ v₂, u₁ ∈ I → u₂ ∈ I → v₁ ∈ I → v₂ ∈ I →
      u₁ ≤ u₂ → v₁ ≤ v₂ → o u₁ v₁ ≤ o u₂ v₂)
    {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ} (hf : f ∈ omegaFamily o n)
    (x : Fin (n + 2) → X) :
    d (x 0) (x (Fin.last (n + 1))) ≤ f (fun i ↦ d (x i.castSucc) (x i.succ)) := by
  rcases mem_omegaFamily_iff.mp hf with ⟨t, ht, rfl⟩
  let xNat : ℕ → X := fun i ↦ if h : i < n + 2 then x ⟨i, h⟩ else x 0
  have hleaves : t.numLeaves = n + 1 := by rw [BinaryTree.numLeaves_eq_numNodes_succ, ht]
  have hpoly := hd.polygon_inequality hclosed hmono t xNat 0
  have h0 : xNat 0 = x 0 := by simp [xNat]
  have hlast : xNat (0 + t.numLeaves) = x (Fin.last (n + 1)) := by
    have hlt : n + 1 < n + 2 := Nat.lt_succ_self (n + 1)
    dsimp only [xNat]
    rw [zero_add, hleaves, dite_eq_left hlt]
    rfl
  have heval : evalTreeAt o t (fun i ↦ d (xNat i) (xNat (i + 1))) 0 =
      evalTreeOfNumNodes o t ht (fun i ↦ d (x i.castSucc) (x i.succ)) := by
    rw [evalTreeOfNumNodes_def]
    refine (evalTree_eq_evalTreeAt o t _ _ fun i ↦ ?_).symm
    have hi1 : i.1 < n + 2 := by omega
    have hi2 : i.1 + 1 < n + 2 := by omega
    dsimp only [xNat]
    rw [dite_eq_left hi1, dite_eq_left hi2]
    exact congrArg₂ (fun a b ↦ d (x a) (x b)) (Fin.ext rfl) (Fin.ext rfl)
  rw [h0, hlast, heval] at hpoly
  exact hpoly

end TreeEvaluation

/-! ### Integer Patterns, Canonical Trees, and $O$-Series -/

section PatternsAndSeries

/-- A sequence `α : ℕ → ℕ` is an admissible split-index *pattern sequence* if `1 ≤ α n ≤ n - 1`
for every `n ≥ 2`. -/
@[expose]
def IsPatternSeq (α : ℕ → ℕ) : Prop :=
  ∀ n, 2 ≤ n → 1 ≤ α n ∧ α n ≤ n - 1

/-- Definitional unfolding of `PaperLib.OMetric.IsPatternSeq`. -/
lemma isPatternSeq_def (α : ℕ → ℕ) :
    IsPatternSeq α = (∀ n, 2 ≤ n → 1 ≤ α n ∧ α n ≤ n - 1) := rfl

/-- Unfolding characterization of `PaperLib.OMetric.IsPatternSeq`. -/
@[grind =]
lemma isPatternSeq_iff {α : ℕ → ℕ} :
    IsPatternSeq α ↔ ∀ n, 2 ≤ n → 1 ≤ α n ∧ α n ≤ n - 1 := Iff.rfl

/-- Lower bound `1 ≤ α n` for `n ≥ 2` from a pattern sequence. -/
lemma IsPatternSeq.one_le {α : ℕ → ℕ} (hα : IsPatternSeq α) {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ α n := (hα n hn).1

/-- Upper bound `α n ≤ n - 1` for `n ≥ 2` from a pattern sequence. -/
lemma IsPatternSeq.le_sub_one {α : ℕ → ℕ} (hα : IsPatternSeq α) {n : ℕ} (hn : 2 ≤ n) :
    α n ≤ n - 1 := (hα n hn).2

/-- Strict bound `α n < n` for `n ≥ 2` from a pattern sequence. -/
lemma IsPatternSeq.lt_self {α : ℕ → ℕ} (hα : IsPatternSeq α) {n : ℕ} (hn : 2 ≤ n) :
    α n < n := by
  have := hα.le_sub_one hn
  omega

/-- Lower bound `1 ≤ n - α n` for `n ≥ 2` from a pattern sequence. -/
lemma IsPatternSeq.one_le_sub {α : ℕ → ℕ} (hα : IsPatternSeq α) {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ n - α n := by
  have := hα.le_sub_one hn
  omega

/-- Strict bound `n - α n < n` for `n ≥ 2` from a pattern sequence. -/
lemma IsPatternSeq.sub_lt_self {α : ℕ → ℕ} (hα : IsPatternSeq α) {n : ℕ} (hn : 2 ≤ n) :
    n - α n < n := by
  have := hα.one_le hn
  omega

/-- Binary parenthesization tree generated recursively by an admissible split-index pattern `α`:
for `n ≤ 1`, `.nil`; for `n ≥ 2`,
`.node () (patternTree α hα (α n)) (patternTree α hα (n - α n))`. -/
@[expose]
def patternTree (α : ℕ → ℕ) (hα : IsPatternSeq α) (n : ℕ) : BinaryTree Unit :=
  if n ≤ 1 then .nil
  else
    .node () (patternTree α hα (α n)) (patternTree α hα (n - α n))
decreasing_by
  · exact hα.lt_self (by omega)
  · exact hα.sub_lt_self (by omega)

/-- For `n ≤ 1`, `PaperLib.OMetric.patternTree` evaluates to `.nil`. -/
lemma patternTree_le_one (α : ℕ → ℕ) (hα : IsPatternSeq α) {n : ℕ} (hn : n ≤ 1) :
    patternTree α hα n = .nil := by
  rw [patternTree, ite_eq_left hn]

/-- At `0`, `PaperLib.OMetric.patternTree` is `.nil`. -/
@[simp]
lemma patternTree_zero (α : ℕ → ℕ) (hα : IsPatternSeq α) : patternTree α hα 0 = .nil :=
  patternTree_le_one α hα (Nat.zero_le 1)

/-- At `1`, `PaperLib.OMetric.patternTree` is `.nil`. -/
@[simp]
lemma patternTree_one (α : ℕ → ℕ) (hα : IsPatternSeq α) : patternTree α hα 1 = .nil :=
  patternTree_le_one α hα le_rfl

/-- Unfolding of `PaperLib.OMetric.patternTree` for `n ≥ 2`. -/
lemma patternTree_of_two_le (α : ℕ → ℕ) (hα : IsPatternSeq α) {n : ℕ} (hn : 2 ≤ n) :
    patternTree α hα n =
      .node () (patternTree α hα (α n)) (patternTree α hα (n - α n)) := by
  rw [patternTree, ite_eq_right (by omega)]

/-- For `n ≥ 1`, `PaperLib.OMetric.patternTree α hα n` has exactly `n` leaves. -/
theorem numLeaves_patternTree (α : ℕ → ℕ) (hα : IsPatternSeq α) {n : ℕ} (hn : 1 ≤ n) :
    (patternTree α hα n).numLeaves = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n 1 with hn1 | hn2
    · have : n = 1 := by omega
      subst this
      simp
    · rw [patternTree_of_two_le α hα hn2, BinaryTree.numLeaves]
      have hl := ih (α n) (hα.lt_self hn2) (hα.one_le hn2)
      have hr := ih (n - α n) (hα.sub_lt_self hn2) (hα.one_le_sub hn2)
      have hlt : α n ≤ n := (hα.lt_self hn2).le
      omega

/-- For `n ≥ 1`, `PaperLib.OMetric.patternTree α hα n` has `n - 1` internal nodes. -/
theorem numNodes_patternTree (α : ℕ → ℕ) (hα : IsPatternSeq α) {n : ℕ} (hn : 1 ≤ n) :
    (patternTree α hα n).numNodes = n - 1 := by
  have h := (patternTree α hα n).numLeaves_eq_numNodes_succ
  rw [numLeaves_patternTree α hα hn] at h
  omega

/-- Left-nested FIFO parenthesization tree on `n` leaves (`α n = n - 1`). -/
@[expose]
def fifoTree : ℕ → BinaryTree Unit
  | 0 => .nil
  | 1 => .nil
  | n + 2 => .node () (fifoTree (n + 1)) .nil

/-- `fifoTree 0 = .nil`. -/
@[simp]
lemma fifoTree_zero : fifoTree 0 = .nil := rfl

/-- `fifoTree 1 = .nil`. -/
@[simp]
lemma fifoTree_one : fifoTree 1 = .nil := rfl

/-- Recursive step for `fifoTree` at `n + 2`. -/
@[simp]
lemma fifoTree_succ_succ (n : ℕ) : fifoTree (n + 2) = .node () (fifoTree (n + 1)) .nil := rfl

/-- Admissibility of the FIFO split pattern `α n = n - 1`. -/
theorem isPatternSeq_fifo : IsPatternSeq (fun n ↦ n - 1) := by
  intro n hn
  dsimp only
  exact ⟨by omega, le_rfl⟩

/-- `PaperLib.OMetric.fifoTree` coincides with `PaperLib.OMetric.patternTree` for `α n = n - 1`. -/
theorem fifoTree_eq_patternTree (n : ℕ) :
    fifoTree n = patternTree (fun n ↦ n - 1) isPatternSeq_fifo n := by
  match n with
  | 0 => simp
  | 1 => simp
  | n + 2 =>
    rw [fifoTree_succ_succ, patternTree_of_two_le _ isPatternSeq_fifo (by omega)]
    have h1 : n + 2 - 1 = n + 1 := by omega
    have h2 : n + 2 - (n + 1) = 1 := by omega
    rw [h1, h2, patternTree_one, fifoTree_eq_patternTree (n + 1)]

/-- For `n ≥ 1`, `fifoTree n` has `n` leaves. -/
@[simp]
theorem numLeaves_fifoTree {n : ℕ} (hn : 1 ≤ n) : (fifoTree n).numLeaves = n := by
  rw [fifoTree_eq_patternTree, numLeaves_patternTree _ isPatternSeq_fifo hn]

/-- For `n ≥ 1`, `fifoTree n` has `n - 1` internal nodes. -/
theorem numNodes_fifoTree {n : ℕ} (hn : 1 ≤ n) : (fifoTree n).numNodes = n - 1 := by
  rw [fifoTree_eq_patternTree, numNodes_patternTree _ isPatternSeq_fifo hn]

/-- Right-nested LIFO parenthesization tree on `n` leaves (`α n = 1`). -/
@[expose]
def lifoTree : ℕ → BinaryTree Unit
  | 0 => .nil
  | 1 => .nil
  | n + 2 => .node () .nil (lifoTree (n + 1))

/-- `lifoTree 0 = .nil`. -/
@[simp]
lemma lifoTree_zero : lifoTree 0 = .nil := rfl

/-- `lifoTree 1 = .nil`. -/
@[simp]
lemma lifoTree_one : lifoTree 1 = .nil := rfl

/-- Recursive step for `lifoTree` at `n + 2`. -/
@[simp]
lemma lifoTree_succ_succ (n : ℕ) : lifoTree (n + 2) = .node () .nil (lifoTree (n + 1)) := rfl

/-- Admissibility of the LIFO split pattern `α n = 1`. -/
theorem isPatternSeq_lifo : IsPatternSeq (fun _ ↦ 1) := by
  intro n hn
  dsimp only
  exact ⟨le_rfl, by omega⟩

/-- `PaperLib.OMetric.lifoTree` coincides with `PaperLib.OMetric.patternTree` for `α n = 1`. -/
theorem lifoTree_eq_patternTree (n : ℕ) :
    lifoTree n = patternTree (fun _ ↦ 1) isPatternSeq_lifo n := by
  match n with
  | 0 => simp
  | 1 => simp
  | n + 2 =>
    rw [lifoTree_succ_succ, patternTree_of_two_le _ isPatternSeq_lifo (by omega)]
    have h2 : n + 2 - 1 = n + 1 := by omega
    rw [h2, patternTree_one, lifoTree_eq_patternTree (n + 1)]

/-- For `n ≥ 1`, `lifoTree n` has `n` leaves. -/
@[simp]
theorem numLeaves_lifoTree {n : ℕ} (hn : 1 ≤ n) : (lifoTree n).numLeaves = n := by
  rw [lifoTree_eq_patternTree, numLeaves_patternTree _ isPatternSeq_lifo hn]

/-- For `n ≥ 1`, `lifoTree n` has `n - 1` internal nodes. -/
theorem numNodes_lifoTree {n : ℕ} (hn : 1 ≤ n) : (lifoTree n).numNodes = n - 1 := by
  rw [lifoTree_eq_patternTree, numNodes_patternTree _ isPatternSeq_lifo hn]

/-- Balanced AISO parenthesization tree with split index `α n = (n + 1) / 2`
($\lceil n / 2 \rceil$). -/
@[expose]
def aisoTree (n : ℕ) : BinaryTree Unit :=
  if n ≤ 1 then .nil
  else .node () (aisoTree ((n + 1) / 2)) (aisoTree (n / 2))
decreasing_by all_goals omega

/-- For `n ≤ 1`, `aisoTree n = .nil`. -/
lemma aisoTree_le_one {n : ℕ} (hn : n ≤ 1) : aisoTree n = .nil := by
  rw [aisoTree, ite_eq_left hn]

/-- `aisoTree 0 = .nil`. -/
@[simp]
lemma aisoTree_zero : aisoTree 0 = .nil := aisoTree_le_one (Nat.zero_le 1)

/-- `aisoTree 1 = .nil`. -/
@[simp]
lemma aisoTree_one : aisoTree 1 = .nil := aisoTree_le_one le_rfl

/-- Unfolding of `PaperLib.OMetric.aisoTree` for `n ≥ 2`. -/
lemma aisoTree_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    aisoTree n = .node () (aisoTree ((n + 1) / 2)) (aisoTree (n / 2)) := by
  rw [aisoTree, ite_eq_right (by omega)]

/-- Admissibility of the AISO split pattern `α n = (n + 1) / 2`. -/
theorem isPatternSeq_aiso : IsPatternSeq (fun n ↦ (n + 1) / 2) := by
  intro n hn
  dsimp only
  exact ⟨by omega, by omega⟩

/-- `PaperLib.OMetric.aisoTree` coincides with `PaperLib.OMetric.patternTree` for
`α n = (n + 1) / 2`. -/
theorem aisoTree_eq_patternTree (n : ℕ) :
    aisoTree n = patternTree (fun n ↦ (n + 1) / 2) isPatternSeq_aiso n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n 1 with hn1 | hn2
    · rw [aisoTree_le_one hn1, patternTree_le_one _ isPatternSeq_aiso hn1]
    · rw [aisoTree_of_two_le hn2, patternTree_of_two_le _ isPatternSeq_aiso hn2]
      have hsub : n - (n + 1) / 2 = n / 2 := by omega
      rw [hsub, ih ((n + 1) / 2) (by omega), ih (n / 2) (by omega)]

/-- For `n ≥ 1`, `aisoTree n` has `n` leaves. -/
@[simp]
theorem numLeaves_aisoTree {n : ℕ} (hn : 1 ≤ n) : (aisoTree n).numLeaves = n := by
  rw [aisoTree_eq_patternTree, numLeaves_patternTree _ isPatternSeq_aiso hn]

/-- For `n ≥ 1`, `aisoTree n` has `n - 1` internal nodes. -/
theorem numNodes_aisoTree {n : ℕ} (hn : 1 ≤ n) : (aisoTree n).numNodes = n - 1 := by
  rw [aisoTree_eq_patternTree, numNodes_patternTree _ isPatternSeq_aiso hn]

/-- Dyadic parenthesization tree with split index `α n = 2 ^ (Nat.clog 2 n - 1)`, isolating the
largest power of `2` strictly below `n`. -/
@[expose]
def dyadicTree (n : ℕ) : BinaryTree Unit :=
  if n ≤ 1 then .nil
  else
    let m := 2 ^ (Nat.clog 2 n - 1)
    .node () (dyadicTree m) (dyadicTree (n - m))
decreasing_by
  · exact Nat.pow_pred_clog_lt_self 2 (by omega)
  · have hpos : 0 < 2 ^ (Nat.clog 2 n - 1) := Nat.pow_pos zero_lt_two
    omega

/-- For `n ≤ 1`, `dyadicTree n = .nil`. -/
lemma dyadicTree_le_one {n : ℕ} (hn : n ≤ 1) : dyadicTree n = .nil := by
  rw [dyadicTree, ite_eq_left hn]

/-- `dyadicTree 0 = .nil`. -/
@[simp]
lemma dyadicTree_zero : dyadicTree 0 = .nil := dyadicTree_le_one (Nat.zero_le 1)

/-- `dyadicTree 1 = .nil`. -/
@[simp]
lemma dyadicTree_one : dyadicTree 1 = .nil := dyadicTree_le_one le_rfl

/-- Unfolding of `PaperLib.OMetric.dyadicTree` for `n ≥ 2`. -/
lemma dyadicTree_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    dyadicTree n =
      .node () (dyadicTree (2 ^ (Nat.clog 2 n - 1)))
        (dyadicTree (n - 2 ^ (Nat.clog 2 n - 1))) := by
  rw [dyadicTree, ite_eq_right (by omega)]

/-- Admissibility of the dyadic split pattern `α n = 2 ^ (Nat.clog 2 n - 1)`. -/
theorem isPatternSeq_dyadic : IsPatternSeq (fun n ↦ 2 ^ (Nat.clog 2 n - 1)) := by
  intro n hn
  dsimp only
  have h1 : 1 ≤ 2 ^ (Nat.clog 2 n - 1) := Nat.one_le_pow _ 2 zero_lt_two
  have h2 : 2 ^ (Nat.clog 2 n - 1) < n :=
    Nat.pow_pred_clog_lt_self 2 (by omega)
  exact ⟨h1, by omega⟩

/-- `PaperLib.OMetric.dyadicTree` coincides with `PaperLib.OMetric.patternTree` for
`α n = 2 ^ (Nat.clog 2 n - 1)`. -/
theorem dyadicTree_eq_patternTree (n : ℕ) :
    dyadicTree n = patternTree (fun n ↦ 2 ^ (Nat.clog 2 n - 1)) isPatternSeq_dyadic n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n 1 with hn1 | hn2
    · rw [dyadicTree_le_one hn1, patternTree_le_one _ isPatternSeq_dyadic hn1]
    · rw [dyadicTree_of_two_le hn2, patternTree_of_two_le _ isPatternSeq_dyadic hn2]
      rw [ih _ (isPatternSeq_dyadic.lt_self hn2), ih _ (isPatternSeq_dyadic.sub_lt_self hn2)]

/-- For `n ≥ 1`, `dyadicTree n` has `n` leaves. -/
@[simp]
theorem numLeaves_dyadicTree {n : ℕ} (hn : 1 ≤ n) : (dyadicTree n).numLeaves = n := by
  rw [dyadicTree_eq_patternTree, numLeaves_patternTree _ isPatternSeq_dyadic hn]

/-- For `n ≥ 1`, `dyadicTree n` has `n - 1` internal nodes. -/
theorem numNodes_dyadicTree {n : ℕ} (hn : 1 ≤ n) : (dyadicTree n).numNodes = n - 1 := by
  rw [dyadicTree_eq_patternTree, numNodes_patternTree _ isPatternSeq_dyadic hn]

/-- A family of parenthesization trees `h : ℕ → BinaryTree Unit` is a *tree pattern* if `h n`
has `n` leaves for every `n ≥ 1`. -/
@[expose]
def IsTreePattern (h : ℕ → BinaryTree Unit) : Prop :=
  ∀ n, 1 ≤ n → (h n).numLeaves = n

/-- Definitional unfolding of `PaperLib.OMetric.IsTreePattern`. -/
lemma isTreePattern_def (h : ℕ → BinaryTree Unit) :
    IsTreePattern h = (∀ n, 1 ≤ n → (h n).numLeaves = n) := rfl

/-- Unfolding characterization of `PaperLib.OMetric.IsTreePattern`. -/
@[grind =]
lemma isTreePattern_iff {h : ℕ → BinaryTree Unit} :
    IsTreePattern h ↔ ∀ n, 1 ≤ n → (h n).numLeaves = n := Iff.rfl

/-- Every `PaperLib.OMetric.patternTree α hα` is a tree pattern. -/
theorem isTreePattern_patternTree (α : ℕ → ℕ) (hα : IsPatternSeq α) :
    IsTreePattern (patternTree α hα) :=
  fun _ hn ↦ numLeaves_patternTree α hα hn

/-- `PaperLib.OMetric.fifoTree` is a tree pattern. -/
theorem isTreePattern_fifoTree : IsTreePattern fifoTree :=
  fun _ hn ↦ numLeaves_fifoTree hn

/-- `PaperLib.OMetric.lifoTree` is a tree pattern. -/
theorem isTreePattern_lifoTree : IsTreePattern lifoTree :=
  fun _ hn ↦ numLeaves_lifoTree hn

/-- `PaperLib.OMetric.aisoTree` is a tree pattern. -/
theorem isTreePattern_aisoTree : IsTreePattern aisoTree :=
  fun _ hn ↦ numLeaves_aisoTree hn

/-- `PaperLib.OMetric.dyadicTree` is a tree pattern. -/
theorem isTreePattern_dyadicTree : IsTreePattern dyadicTree :=
  fun _ hn ↦ numLeaves_dyadicTree hn

/-- The `(n + 1)`-term partial $\mathbf{o}$-sum of a sequence `t : ℕ → ℝ` relative to a
parenthesization family `h : ℕ → BinaryTree Unit`. -/
@[expose]
def oSeriesPartial (o : ℝ → ℝ → ℝ) (h : ℕ → BinaryTree Unit) (t : ℕ → ℝ) (n : ℕ) : ℝ :=
  evalTreeAt o (h (n + 1)) t 0

/-- Definitional unfolding of `PaperLib.OMetric.oSeriesPartial`. -/
lemma oSeriesPartial_def (o : ℝ → ℝ → ℝ) (h : ℕ → BinaryTree Unit) (t : ℕ → ℝ) (n : ℕ) :
    oSeriesPartial o h t n = evalTreeAt o (h (n + 1)) t 0 := rfl

/-- A sequence `t : ℕ → ℝ` is $\mathbf{o}$-composable (convergent as an $\mathbf{o}$-series)
with respect to `(o, h)` if its partial $\mathbf{o}$-sums `oSeriesPartial o h t` converge in `ℝ`.
-/
@[expose]
def IsOComposable (o : ℝ → ℝ → ℝ) (h : ℕ → BinaryTree Unit) (t : ℕ → ℝ) : Prop :=
  ∃ L : ℝ, Filter.Tendsto (oSeriesPartial o h t) Filter.atTop (nhds L)

/-- Definitional unfolding of `PaperLib.OMetric.IsOComposable`. -/
lemma isOComposable_def (o : ℝ → ℝ → ℝ) (h : ℕ → BinaryTree Unit) (t : ℕ → ℝ) :
    IsOComposable o h t = ∃ L : ℝ, Filter.Tendsto (oSeriesPartial o h t) Filter.atTop (nhds L) :=
  rfl

/-- Unfolding characterization of `PaperLib.OMetric.IsOComposable`. -/
@[grind =]
lemma isOComposable_iff {o : ℝ → ℝ → ℝ} {h : ℕ → BinaryTree Unit} {t : ℕ → ℝ} :
    IsOComposable o h t ↔ ∃ L : ℝ, Filter.Tendsto (oSeriesPartial o h t) Filter.atTop (nhds L) :=
  Iff.rfl

end PatternsAndSeries

/-! ### Associativity Collapse -/

section Associativity

/-- Auxiliary tail-recursive left fold of `o` from initial accumulator `acc` across `n` entries
starting at `seq k`. -/
private def leftFoldO (o : ℝ → ℝ → ℝ) (acc : ℝ) (seq : ℕ → ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => acc
  | n + 1 => leftFoldO o (o acc (seq k)) seq (k + 1) n

private lemma leftFoldO_add (o : ℝ → ℝ → ℝ) (acc : ℝ) (seq : ℕ → ℝ) (k m n : ℕ) :
    leftFoldO o (leftFoldO o acc seq k m) seq (k + m) n =
      leftFoldO o acc seq k (m + n) := by
  induction m generalizing acc k with
  | zero => simp [leftFoldO]
  | succ m ih =>
    simp only [leftFoldO]
    rw [show k + (m + 1) = k + 1 + m by omega, show m + 1 + n = m + n + 1 by omega]
    exact ih (o acc (seq k)) (k + 1)

private lemma leftFoldO_mem {I : Set ℝ} {o : ℝ → ℝ → ℝ}
    (hclosed : ∀ u ∈ I, ∀ v ∈ I, o u v ∈ I) {acc : ℝ} (hacc : acc ∈ I)
    {seq : ℕ → ℝ} {k n : ℕ} (hseq : ∀ i, k ≤ i → i < k + n → seq i ∈ I) :
    leftFoldO o acc seq k n ∈ I := by
  induction n generalizing acc k with
  | zero => exact hacc
  | succ n ih =>
    simp only [leftFoldO]
    exact ih (hclosed acc hacc (seq k) (hseq k le_rfl (by omega)))
      (fun i hi₁ hi₂ ↦ hseq i (by omega) (by omega))

private lemma o_evalTreeAt_eq_leftFoldO {I : Set ℝ} {o : ℝ → ℝ → ℝ}
    (hclosed : ∀ u ∈ I, ∀ v ∈ I, o u v ∈ I)
    (hassoc : ∀ u ∈ I, ∀ v ∈ I, ∀ w ∈ I, o (o u v) w = o u (o v w))
    {acc : ℝ} (hacc : acc ∈ I) (t : BinaryTree Unit) {seq : ℕ → ℝ} {k : ℕ}
    (hseq : ∀ i, k ≤ i → i < k + t.numLeaves → seq i ∈ I) :
    o acc (evalTreeAt o t seq k) = leftFoldO o acc seq k t.numLeaves := by
  induction t using BinaryTree.unitRecOn generalizing acc k with
  | base =>
    simp [leftFoldO]
  | ind l r ihl ihr =>
    simp only [evalTreeAt_node, BinaryTree.numLeaves] at hseq ⊢
    have hl_mem : evalTreeAt o l seq k ∈ I :=
      evalTreeAt_mem hclosed l fun i hi₁ hi₂ ↦ hseq i hi₁ (by omega)
    have hr_mem : evalTreeAt o r seq (k + l.numLeaves) ∈ I :=
      evalTreeAt_mem hclosed r fun i hi₁ hi₂ ↦ hseq i (by omega) (by omega)
    rw [← hassoc acc hacc _ hl_mem _ hr_mem]
    rw [ihl hacc (fun i hi₁ hi₂ ↦ hseq i hi₁ (by omega))]
    have hfold_mem : leftFoldO o acc seq k l.numLeaves ∈ I :=
      leftFoldO_mem hclosed hacc fun i hi₁ hi₂ ↦ hseq i hi₁ (by omega)
    rw [ihr hfold_mem (fun i hi₁ hi₂ ↦ hseq i (by omega) (by omega))]
    exact leftFoldO_add o acc seq k l.numLeaves r.numLeaves

private lemma evalTreeAt_eq_leftFoldO {I : Set ℝ} {o : ℝ → ℝ → ℝ}
    (hclosed : ∀ u ∈ I, ∀ v ∈ I, o u v ∈ I)
    (hassoc : ∀ u ∈ I, ∀ v ∈ I, ∀ w ∈ I, o (o u v) w = o u (o v w))
    (t : BinaryTree Unit) {seq : ℕ → ℝ} {k : ℕ}
    (hseq : ∀ i, k ≤ i → i < k + t.numLeaves → seq i ∈ I) :
    evalTreeAt o t seq k = leftFoldO o (seq k) seq (k + 1) (t.numLeaves - 1) := by
  cases t with
  | nil => simp [leftFoldO]
  | node u l r =>
    cases u
    simp only [evalTreeAt_node, BinaryTree.numLeaves] at hseq ⊢
    have hl_mem : evalTreeAt o l seq k ∈ I :=
      evalTreeAt_mem hclosed l fun i hi₁ hi₂ ↦ hseq i hi₁ (by omega)
    have hfold := o_evalTreeAt_eq_leftFoldO hclosed hassoc hl_mem r (k := k + l.numLeaves)
      (fun i hi₁ hi₂ ↦ hseq i (by omega) (by omega))
    have hrec := evalTreeAt_eq_leftFoldO hclosed hassoc l
      (fun i hi₁ hi₂ ↦ hseq i hi₁ (by omega))
    rw [hfold, hrec]
    have hpos : 1 ≤ l.numLeaves := l.numLeaves_pos
    have hk : (k + 1) + (l.numLeaves - 1) = k + l.numLeaves := by omega
    have hsub : (l.numLeaves - 1) + r.numLeaves = l.numLeaves + r.numLeaves - 1 := by omega
    rw [← hsub]
    conv_rhs => rw [← leftFoldO_add o (seq k) seq (k + 1) (l.numLeaves - 1) r.numLeaves]
    rw [hk]

/-- When `o` is closed and associative on `I`, `PaperLib.OMetric.evalTreeAt o t seq k` coincides
with the left-nested FIFO evaluation of length `t.numLeaves`. -/
theorem evalTreeAt_eq_evalTreeAt_fifoTree_of_assoc {I : Set ℝ} {o : ℝ → ℝ → ℝ}
    (hclosed : ∀ u ∈ I, ∀ v ∈ I, o u v ∈ I)
    (hassoc : ∀ u ∈ I, ∀ v ∈ I, ∀ w ∈ I, o (o u v) w = o u (o v w))
    (t : BinaryTree Unit) {seq : ℕ → ℝ} {k : ℕ}
    (hseq : ∀ i, k ≤ i → i < k + t.numLeaves → seq i ∈ I) :
    evalTreeAt o t seq k = evalTreeAt o (fifoTree t.numLeaves) seq k := by
  have h1 := evalTreeAt_eq_leftFoldO hclosed hassoc t hseq
  have hfifo_leaves : (fifoTree t.numLeaves).numLeaves = t.numLeaves :=
    numLeaves_fifoTree t.numLeaves_pos
  have h2 := evalTreeAt_eq_leftFoldO hclosed hassoc (fifoTree t.numLeaves)
    (fun i hi₁ hi₂ ↦ hseq i hi₁ (hfifo_leaves ▸ hi₂))
  rw [h1, h2, hfifo_leaves]

/-- When `o` is closed and associative on `I`, `PaperLib.OMetric.evalTreeAt o t seq k` depends
only on `t.numLeaves`. -/
theorem evalTreeAt_eq_of_numLeaves_eq_of_assoc {I : Set ℝ} {o : ℝ → ℝ → ℝ}
    (hclosed : ∀ u ∈ I, ∀ v ∈ I, o u v ∈ I)
    (hassoc : ∀ u ∈ I, ∀ v ∈ I, ∀ w ∈ I, o (o u v) w = o u (o v w))
    {t₁ t₂ : BinaryTree Unit} (hleaves : t₁.numLeaves = t₂.numLeaves)
    {seq : ℕ → ℝ} {k : ℕ}
    (hseq : ∀ i, k ≤ i → i < k + t₁.numLeaves → seq i ∈ I) :
    evalTreeAt o t₁ seq k = evalTreeAt o t₂ seq k := by
  rw [evalTreeAt_eq_evalTreeAt_fifoTree_of_assoc hclosed hassoc t₁ hseq,
    evalTreeAt_eq_evalTreeAt_fifoTree_of_assoc hclosed hassoc t₂ (fun i hi₁ hi₂ ↦
      hseq i hi₁ (hleaves ▸ hi₂)),
    hleaves]

/-- When `o` is closed and associative on `I`, `PaperLib.OMetric.evalTreeOfNumNodes o t ht v`
depends only on `n` and `v`, not on the choice of parenthesization tree `t`. -/
theorem evalTreeOfNumNodes_eq_of_assoc {I : Set ℝ} {o : ℝ → ℝ → ℝ}
    (hclosed : ∀ u ∈ I, ∀ v ∈ I, o u v ∈ I)
    (hassoc : ∀ u ∈ I, ∀ v ∈ I, ∀ w ∈ I, o (o u v) w = o u (o v w))
    {n : ℕ} {t₁ t₂ : BinaryTree Unit} (ht₁ : t₁.numNodes = n) (ht₂ : t₂.numNodes = n)
    {v : Fin (n + 1) → ℝ} (hv : ∀ i, v i ∈ I) :
    evalTreeOfNumNodes o t₁ ht₁ v = evalTreeOfNumNodes o t₂ ht₂ v := by
  let seq : ℕ → ℝ := fun i ↦ if h : i < n + 1 then v ⟨i, h⟩ else v 0
  have hmem : ∀ i, seq i ∈ I := by
    intro i
    dsimp [seq]
    split_ifs with h
    · exact hv ⟨i, h⟩
    · exact hv 0
  have h1 : evalTreeOfNumNodes o t₁ ht₁ v = evalTreeAt o t₁ seq 0 := by
    rw [evalTreeOfNumNodes_def]
    refine evalTree_eq_evalTreeAt o t₁ _ seq fun i ↦ ?_
    have hi : i.1 < n + 1 := by
      rw [← ht₁, ← BinaryTree.numLeaves_eq_numNodes_succ]
      exact i.isLt
    dsimp only [seq]
    rw [dite_eq_left hi]
    exact congrArg v (Fin.ext rfl)
  have h2 : evalTreeOfNumNodes o t₂ ht₂ v = evalTreeAt o t₂ seq 0 := by
    rw [evalTreeOfNumNodes_def]
    refine evalTree_eq_evalTreeAt o t₂ _ seq fun i ↦ ?_
    have hi : i.1 < n + 1 := by
      rw [← ht₂, ← BinaryTree.numLeaves_eq_numNodes_succ]
      exact i.isLt
    dsimp only [seq]
    rw [dite_eq_left hi]
    exact congrArg v (Fin.ext rfl)
  rw [h1, h2]
  have hleaves : t₁.numLeaves = t₂.numLeaves := by
    rw [BinaryTree.numLeaves_eq_numNodes_succ, BinaryTree.numLeaves_eq_numNodes_succ, ht₁, ht₂]
  exact evalTreeAt_eq_of_numLeaves_eq_of_assoc hclosed hassoc hleaves fun i _ _ ↦ hmem i

/-- For addition `(· + ·)`, `PaperLib.OMetric.evalTreeAt` equals the range sum over `t.numLeaves`
terms. -/
@[simp]
theorem evalTreeAt_add (t : BinaryTree Unit) (seq : ℕ → ℝ) (k : ℕ) :
    evalTreeAt (· + ·) t seq k = ∑ i ∈ Finset.range t.numLeaves, seq (k + i) := by
  induction t using BinaryTree.unitRecOn generalizing k with
  | base => simp
  | ind l r ihl ihr =>
    simp only [evalTreeAt_node, BinaryTree.numLeaves]
    rw [ihl k, ihr (k + l.numLeaves), Finset.sum_range_add]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [add_assoc]

/-- For addition `(· + ·)`, `PaperLib.OMetric.evalTree` equals `∑ i, v i`. -/
@[simp]
theorem evalTree_add (t : BinaryTree Unit) (v : Fin t.numLeaves → ℝ) :
    evalTree (· + ·) t v = ∑ i : Fin t.numLeaves, v i := by
  rw [evalTree_def, evalTreeAt_add, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [zero_add, dite_eq_left i.isLt]

/-- For any tree pattern `h`, the partial $\mathbf{o}$-sum under addition equals the standard
partial sum. -/
theorem oSeriesPartial_add {h : ℕ → BinaryTree Unit} (hh : IsTreePattern h)
    (t : ℕ → ℝ) (n : ℕ) :
    oSeriesPartial (· + ·) h t n = ∑ i ∈ Finset.range (n + 1), t i := by
  rw [oSeriesPartial_def, evalTreeAt_add, hh (n + 1) (Nat.succ_pos n)]
  simp

/-- For a nonnegative sequence `t` and any tree pattern `h`, `(· + ·)`-composability is
equivalent to `Summable t`. -/
theorem isOComposable_add_iff_summable_of_nonneg {h : ℕ → BinaryTree Unit}
    (hh : IsTreePattern h) {t : ℕ → ℝ} (ht : ∀ i, 0 ≤ t i) :
    IsOComposable (· + ·) h t ↔ Summable t := by
  have heq : oSeriesPartial (· + ·) h t = fun n ↦ ∑ i ∈ Finset.range (n + 1), t i :=
    funext fun n ↦ oSeriesPartial_add hh t n
  rw [isOComposable_iff, heq]
  constructor
  · rintro ⟨L, hL⟩
    have hL' : Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, t i) Filter.atTop (nhds L) := by
      rw [← Filter.tendsto_add_atTop_iff_nat 1]
      exact hL
    exact ⟨L, (hasSum_iff_tendsto_nat_of_nonneg ht L).mpr hL'⟩
  · rintro ⟨L, hL⟩
    exact ⟨L, ((hasSum_iff_tendsto_nat_of_nonneg ht L).mp hL).comp (Filter.tendsto_add_atTop_nat 1)⟩

/-- For multiplication `(· * ·)`, `PaperLib.OMetric.evalTreeAt` equals the range product over
`t.numLeaves` terms. -/
@[simp]
theorem evalTreeAt_mul (t : BinaryTree Unit) (seq : ℕ → ℝ) (k : ℕ) :
    evalTreeAt (· * ·) t seq k = ∏ i ∈ Finset.range t.numLeaves, seq (k + i) := by
  induction t using BinaryTree.unitRecOn generalizing k with
  | base => simp
  | ind l r ihl ihr =>
    simp only [evalTreeAt_node, BinaryTree.numLeaves]
    rw [ihl k, ihr (k + l.numLeaves), Finset.prod_range_add]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
    rw [add_assoc]

/-- For multiplication `(· * ·)`, `PaperLib.OMetric.evalTree` equals `∏ i, v i`. -/
@[simp]
theorem evalTree_mul (t : BinaryTree Unit) (v : Fin t.numLeaves → ℝ) :
    evalTree (· * ·) t v = ∏ i : Fin t.numLeaves, v i := by
  rw [evalTree_def, evalTreeAt_mul, Finset.prod_range]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [zero_add, dite_eq_left i.isLt]

/-- For `max`, `PaperLib.OMetric.evalTreeAt` equals `Finset.sup'` over the nonempty range of length
`t.numLeaves`. -/
@[simp]
theorem evalTreeAt_max (t : BinaryTree Unit) (seq : ℕ → ℝ) (k : ℕ) :
    evalTreeAt max t seq k =
      (Finset.range t.numLeaves).sup'
        (Finset.nonempty_range_iff.mpr t.numLeaves_pos.ne')
        (fun i ↦ seq (k + i)) := by
  induction t using BinaryTree.unitRecOn generalizing k with
  | base => simp
  | ind l r ihl ihr =>
    simp only [evalTreeAt_node, BinaryTree.numLeaves]
    rw [ihl k, ihr (k + l.numLeaves)]
    refine le_antisymm ?_ ?_
    · refine max_le ?_ ?_
      · refine Finset.sup'_le _ _ fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        exact Finset.le_sup' (fun j ↦ seq (k + j))
          (Finset.mem_range.mpr (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)))
      · refine Finset.sup'_le _ _ fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        have hmem : l.numLeaves + i ∈ Finset.range (l.numLeaves + r.numLeaves) :=
          Finset.mem_range.mpr (Nat.add_lt_add_left hi _)
        have hle := Finset.le_sup' (fun j ↦ seq (k + j)) hmem
        rw [← add_assoc k l.numLeaves i] at hle
        exact hle
    · refine Finset.sup'_le _ _ fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rcases lt_or_ge i l.numLeaves with hlt | hge
      · exact (Finset.le_sup' (fun j ↦ seq (k + j))
          (Finset.mem_range.mpr hlt)).trans (le_max_left _ _)
      · have hlt : i - l.numLeaves < r.numLeaves := by omega
        have hle := Finset.le_sup' (fun j ↦ seq (k + l.numLeaves + j))
          (Finset.mem_range.mpr hlt)
        have hidx : k + l.numLeaves + (i - l.numLeaves) = k + i := by omega
        rw [hidx] at hle
        exact hle.trans (le_max_right _ _)

/-- For `max`, `PaperLib.OMetric.evalTree` equals `Finset.univ.sup' _ v`. -/
@[simp]
theorem evalTree_max (t : BinaryTree Unit) (v : Fin t.numLeaves → ℝ) :
    evalTree max t v =
      Finset.univ.sup' ⟨⟨0, t.numLeaves_pos⟩, Finset.mem_univ _⟩ v := by
  rw [evalTree_def, evalTreeAt_max]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [zero_add, dite_eq_left hi]
    exact Finset.le_sup' v (Finset.mem_univ ⟨i, hi⟩)
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hle := Finset.le_sup'
      (fun j ↦ if h : 0 + j < t.numLeaves then v ⟨0 + j, h⟩ else 0)
      (Finset.mem_range.mpr i.isLt)
    have hi : 0 + i.1 < t.numLeaves := by simp
    have hzero : v i = if h : 0 + i.1 < t.numLeaves then v ⟨0 + i.1, h⟩ else 0 := by
      rw [dite_eq_left hi]
      exact congrArg v (Fin.ext (by simp))
    exact hzero.trans_le hle

end Associativity

/-! ### $b$-Metric Scaling Closed Forms and Dyadic Bounds -/

section BMetricScaling

/-- Depth (number of edges from the root) of the `i`-th leaf (`0`-indexed) of a binary tree `t`.
-/
@[expose]
def leafDepth : BinaryTree Unit → ℕ → ℕ
  | .nil, _ => 0
  | .node _ l r, i =>
    if i < l.numLeaves then leafDepth l i + 1
    else leafDepth r (i - l.numLeaves) + 1

/-- Every leaf of `.nil` has depth `0`. -/
@[simp, grind =]
lemma leafDepth_nil (i : ℕ) : leafDepth .nil i = 0 := rfl

/-- Depth of the `i`-th leaf in `.node () l r`. -/
@[simp, grind =]
lemma leafDepth_node (l r : BinaryTree Unit) (i : ℕ) :
    leafDepth (.node () l r) i =
      if i < l.numLeaves then leafDepth l i + 1 else leafDepth r (i - l.numLeaves) + 1 := rfl

/-- Under $b$-metric scaling `o u v = s * (u + v)`, every binary tree `t` evaluates to the
depth-weighted sum $\sum_{i = 0}^{|t| - 1} s^{h_t(i)} \, \mathrm{seq}(k + i)$. -/
theorem evalTreeAt_bMetric_eq_sum_leafDepth (s : ℝ) (t : BinaryTree Unit) (seq : ℕ → ℝ)
    (k : ℕ) :
    evalTreeAt (fun u v ↦ s * (u + v)) t seq k =
      ∑ i ∈ Finset.range t.numLeaves, s ^ leafDepth t i * seq (k + i) := by
  induction t using BinaryTree.unitRecOn generalizing k with
  | base => simp
  | ind l r ihl ihr =>
    simp only [evalTreeAt_node, BinaryTree.numLeaves]
    rw [ihl k, ihr (k + l.numLeaves), mul_add, Finset.mul_sum, Finset.mul_sum,
      Finset.sum_range_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [leafDepth_node, ite_eq_left hi, pow_succ', mul_assoc]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hnot : ¬ (l.numLeaves + j < l.numLeaves) := by omega
      rw [leafDepth_node, ite_eq_right hnot, Nat.add_sub_cancel_left, pow_succ', mul_assoc,
        add_assoc]

/-- Closed form (`0`-indexed `Finset.range`) for `PaperLib.OMetric.lifoTree (n + 1)` under
$b$-metric scaling `o u v = s * (u + v)`. -/
theorem evalTreeAt_bMetric_lifoTree_range (s : ℝ) (n : ℕ) (t : ℕ → ℝ) (k : ℕ) :
    evalTreeAt (fun u v ↦ s * (u + v)) (lifoTree (n + 1)) t k =
      (∑ i ∈ Finset.range n, s ^ (i + 1) * t (k + i)) + s ^ n * t (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [lifoTree_succ_succ, evalTreeAt_node, evalTreeAt_nil, BinaryTree.numLeaves, ih (k + 1)]
    rw [mul_add, mul_add, ← mul_assoc, ← pow_succ', Finset.mul_sum]
    have hsum : ∑ i ∈ Finset.range n, s * (s ^ (i + 1) * t (k + 1 + i)) =
        ∑ i ∈ Finset.range n, s ^ (i + 2) * t (k + (i + 1)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, ← pow_succ', show k + 1 + i = k + (i + 1) by omega]
    rw [hsum]
    have hsplit : ∑ i ∈ Finset.range (n + 1), s ^ (i + 1) * t (k + i) =
        s * t k + ∑ i ∈ Finset.range n, s ^ (i + 2) * t (k + (i + 1)) := by
      rw [Finset.sum_range_succ', add_comm]
      simp
    rw [add_assoc, ← add_assoc (s * t k), ← hsplit]
    rw [show k + (1 + n) = k + (n + 1) by omega]

/-- Closed form (`Finset.Icc 1 n`) for `PaperLib.OMetric.lifoTree (n + 1)` under $b$-metric scaling
`o u v = s * (u + v)`. -/
theorem evalTreeAt_bMetric_lifoTree (s : ℝ) (n : ℕ) (t : ℕ → ℝ) (k : ℕ) :
    evalTreeAt (fun u v ↦ s * (u + v)) (lifoTree (n + 1)) t k =
      (∑ i ∈ Finset.Icc 1 n, s ^ i * t (k + i - 1)) + s ^ n * t (k + n) := by
  rw [evalTreeAt_bMetric_lifoTree_range]
  congr 1
  have hIcc : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext x
    simp
  rw [hIcc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [add_comm 1 i]
  have hsub : k + (i + 1) - 1 = k + i := by omega
  rw [hsub]

/-- Closed form (`0`-indexed `Finset.range`) for `PaperLib.OMetric.fifoTree (n + 1)` under
$b$-metric scaling `o u v = s * (u + v)`. -/
theorem evalTreeAt_bMetric_fifoTree_range (s : ℝ) (n : ℕ) (t : ℕ → ℝ) (k : ℕ) :
    evalTreeAt (fun u v ↦ s * (u + v)) (fifoTree (n + 1)) t k =
      s ^ n * t k + ∑ i ∈ Finset.range n, s ^ (n - i) * t (k + i + 1) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [fifoTree_succ_succ, evalTreeAt_node, evalTreeAt_nil, numLeaves_fifoTree (Nat.succ_pos n),
      ih k]
    rw [mul_add, mul_add, ← mul_assoc, ← pow_succ', Finset.mul_sum]
    have hsum : ∑ i ∈ Finset.range n, s * (s ^ (n - i) * t (k + i + 1)) =
        ∑ i ∈ Finset.range n, s ^ (n + 1 - i) * t (k + i + 1) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_comm hi.le]
    rw [hsum, Finset.sum_range_succ, show n + 1 - n = 1 by omega, pow_one, add_assoc]
    rw [show k + n.succ = k + n + 1 by omega]

/-- Closed form (`Finset.Icc 1 n`) for `PaperLib.OMetric.fifoTree (n + 1)` under $b$-metric scaling
`o u v = s * (u + v)`. -/
theorem evalTreeAt_bMetric_fifoTree (s : ℝ) (n : ℕ) (t : ℕ → ℝ) (k : ℕ) :
    evalTreeAt (fun u v ↦ s * (u + v)) (fifoTree (n + 1)) t k =
      s ^ n * t k + ∑ i ∈ Finset.Icc 1 n, s ^ i * t (k + n - i + 1) := by
  rw [evalTreeAt_bMetric_fifoTree_range]
  congr 1
  have hIcc : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext x
    simp
  rw [hIcc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have h1 : n - (n - 1 - i) = 1 + i := by omega
  have h2 : k + (n - 1 - i) + 1 = k + n - (1 + i) + 1 := by omega
  rw [h1, h2]

/-- Recursive halving identity for `PaperLib.OMetric.dyadicTree` at powers of `2`. -/
lemma dyadicTree_pow_two_succ (r : ℕ) :
    dyadicTree (2 ^ (r + 1)) = .node () (dyadicTree (2 ^ r)) (dyadicTree (2 ^ r)) := by
  have h2 : 2 ≤ 2 ^ (r + 1) := by
    have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 zero_lt_two
    omega
  rw [dyadicTree_of_two_le h2, Nat.clog_pow 2 (r + 1) Nat.one_lt_two, Nat.add_sub_cancel]
  have hsub : 2 ^ (r + 1) - 2 ^ r = 2 ^ r := by
    rw [pow_succ']
    omega
  rw [hsub]

/-- Exact evaluation of `PaperLib.OMetric.dyadicTree (2 ^ r)` under $b$-metric scaling
`o u v = s * (u + v)`. -/
theorem evalTreeAt_bMetric_dyadicTree_pow_two (s : ℝ) (r : ℕ) (t : ℕ → ℝ) (k : ℕ) :
    evalTreeAt (fun u v ↦ s * (u + v)) (dyadicTree (2 ^ r)) t k =
      s ^ r * ∑ i ∈ Finset.range (2 ^ r), t (k + i) := by
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
    rw [dyadicTree_pow_two_succ, evalTreeAt_node,
      numLeaves_dyadicTree (Nat.one_le_pow r 2 zero_lt_two), ih k, ih (k + 2 ^ r)]
    rw [← mul_add, ← mul_assoc, ← pow_succ']
    congr 1
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by
      rw [pow_succ']
      omega
    rw [hpow, Finset.sum_range_add]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [add_assoc]

/-- Logarithmic upper bound for `PaperLib.OMetric.dyadicTree n` under $b$-metric scaling with
`1 ≤ s` when `t` is nonnegative on `[k, k + n)`. -/
theorem evalTreeAt_bMetric_dyadicTree_le_of_nonneg {s : ℝ} (hs : 1 ≤ s) {n : ℕ} (hn : 1 ≤ n)
    (t : ℕ → ℝ) {k : ℕ} (ht : ∀ i, k ≤ i → i < k + n → 0 ≤ t i) :
    evalTreeAt (fun u v ↦ s * (u + v)) (dyadicTree n) t k ≤
      s ^ (Nat.clog 2 n) * ∑ i ∈ Finset.range n, t (k + i) := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    rcases le_or_gt n 1 with hn1 | hn2
    · have : n = 1 := by omega
      subst this
      simp
    · set l := Nat.clog 2 n
      have hl_pos : 1 ≤ l := Nat.clog_pos Nat.one_lt_two (by omega)
      set m := 2 ^ (l - 1)
      have hm_pos : 1 ≤ m := Nat.one_le_pow _ 2 zero_lt_two
      have hm_lt : m < n := Nat.pow_pred_clog_lt_self 2 (by omega)
      have hn_le : n ≤ 2 ^ l := Nat.le_pow_clog Nat.one_lt_two n
      have hpow_l : 2 ^ l = m + m := by
        have hl : l = (l - 1) + 1 := by omega
        rw [hl, pow_succ']
        dsimp [m]
        omega
      have hnm_pos : 1 ≤ n - m := by omega
      have hnm_lt : n - m < n := by omega
      have hnm_le : n - m ≤ m := by omega
      rw [dyadicTree_of_two_le hn2, evalTreeAt_node, numLeaves_dyadicTree hm_pos]
      have hleft : evalTreeAt (fun u v ↦ s * (u + v)) (dyadicTree m) t k =
          s ^ (l - 1) * ∑ i ∈ Finset.range m, t (k + i) :=
        evalTreeAt_bMetric_dyadicTree_pow_two s (l - 1) t k
      have hright_ih : evalTreeAt (fun u v ↦ s * (u + v)) (dyadicTree (n - m)) t (k + m) ≤
          s ^ (Nat.clog 2 (n - m)) * ∑ i ∈ Finset.range (n - m), t (k + m + i) :=
        ih (n - m) hnm_lt hnm_pos (fun i hi₁ hi₂ ↦ ht i (by omega) (by omega))
      have hclog : Nat.clog 2 (n - m) ≤ l - 1 :=
        Nat.clog_le_of_le_pow hnm_le
      have hspow : s ^ (Nat.clog 2 (n - m)) ≤ s ^ (l - 1) :=
        pow_le_pow_right₀ hs hclog
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (n - m), t (k + m + i) := by
        refine Finset.sum_nonneg fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        exact ht (k + m + i) (by omega) (by omega)
      have hright : evalTreeAt (fun u v ↦ s * (u + v)) (dyadicTree (n - m)) t (k + m) ≤
          s ^ (l - 1) * ∑ i ∈ Finset.range (n - m), t (k + m + i) :=
        hright_ih.trans (mul_le_mul_of_nonneg_right hspow hsum_nn)
      have hs0 : 0 ≤ s := zero_le_one.trans hs
      have hstep : s * (evalTreeAt (fun u v ↦ s * (u + v)) (dyadicTree m) t k +
            evalTreeAt (fun u v ↦ s * (u + v)) (dyadicTree (n - m)) t (k + m)) ≤
          s * (s ^ (l - 1) * ∑ i ∈ Finset.range m, t (k + i) +
            s ^ (l - 1) * ∑ i ∈ Finset.range (n - m), t (k + m + i)) := by
        rw [hleft]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hright) hs0
      refine hstep.trans_eq ?_
      have hadd : m + (n - m) = n := by omega
      have hsums : ∑ i ∈ Finset.range m, t (k + i) +
            ∑ i ∈ Finset.range (n - m), t (k + m + i) =
          ∑ i ∈ Finset.range n, t (k + i) := by
        conv_rhs => rw [← hadd, Finset.sum_range_add]
        refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [add_assoc]
      rw [← mul_add, ← mul_assoc, ← pow_succ', hsums]
      have hl1 : l - 1 + 1 = l := by omega
      rw [hl1]

/-- Logarithmic upper bound for `PaperLib.OMetric.dyadicTree n` under $b$-metric scaling with
`1 ≤ s` and globally nonnegative `t`. -/
theorem evalTreeAt_bMetric_dyadicTree_le {s : ℝ} (hs : 1 ≤ s) {n : ℕ} (hn : 1 ≤ n)
    (t : ℕ → ℝ) (ht : ∀ i, 0 ≤ t i) (k : ℕ) :
    evalTreeAt (fun u v ↦ s * (u + v)) (dyadicTree n) t k ≤
      s ^ (Nat.clog 2 n) * ∑ i ∈ Finset.range n, t (k + i) :=
  evalTreeAt_bMetric_dyadicTree_le_of_nonneg hs hn t fun i _ _ ↦ ht i

/-- Power-of-two upper bound for `PaperLib.OMetric.dyadicTree n` whenever `1 ≤ n ≤ 2 ^ m` and
`1 ≤ s`. -/
theorem evalTreeAt_bMetric_dyadicTree_le_pow {s : ℝ} (hs : 1 ≤ s) {m n : ℕ} (hn : 1 ≤ n)
    (hnm : n ≤ 2 ^ m) (t : ℕ → ℝ) (ht : ∀ i, 0 ≤ t i) (k : ℕ) :
    evalTreeAt (fun u v ↦ s * (u + v)) (dyadicTree n) t k ≤
      s ^ m * ∑ i ∈ Finset.range n, t (k + i) := by
  have hle := evalTreeAt_bMetric_dyadicTree_le hs hn t ht k
  have hclog : Nat.clog 2 n ≤ m := Nat.clog_le_of_le_pow hnm
  have hspow : s ^ (Nat.clog 2 n) ≤ s ^ m := pow_le_pow_right₀ hs hclog
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range n, t (k + i) := Finset.sum_nonneg fun i _ ↦ ht _
  exact hle.trans (mul_le_mul_of_nonneg_right hspow hsum_nn)

/-- Logarithmic upper bound for `PaperLib.OMetric.aisoTree n` under $b$-metric scaling with `1 ≤ s`
when `t` is nonnegative on `[k, k + n)`. -/
theorem evalTreeAt_bMetric_aisoTree_le_of_nonneg {s : ℝ} (hs : 1 ≤ s) {n : ℕ} (hn : 1 ≤ n)
    (t : ℕ → ℝ) {k : ℕ} (ht : ∀ i, k ≤ i → i < k + n → 0 ≤ t i) :
    evalTreeAt (fun u v ↦ s * (u + v)) (aisoTree n) t k ≤
      s ^ (Nat.clog 2 n) * ∑ i ∈ Finset.range n, t (k + i) := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    rcases le_or_gt n 1 with hn1 | hn2
    · have : n = 1 := by omega
      subst this
      simp
    · set l := Nat.clog 2 n
      have hl_pos : 1 ≤ l := Nat.clog_pos Nat.one_lt_two (by omega)
      have hn_le : n ≤ 2 ^ l := Nat.le_pow_clog Nat.one_lt_two n
      have hpow_l : 2 ^ l = 2 * 2 ^ (l - 1) := by
        conv_lhs => rw [show l = (l - 1) + 1 by omega, pow_succ']
      have hleft_le : (n + 1) / 2 ≤ 2 ^ (l - 1) := by omega
      have hright_le : n / 2 ≤ 2 ^ (l - 1) := by omega
      have hleft_ih := ih ((n + 1) / 2) (by omega) (by omega)
        (fun i hi₁ hi₂ ↦ ht i hi₁ (by omega))
      have hright_ih := ih (n / 2) (by omega) (by omega) (k := k + (n + 1) / 2)
        (fun i hi₁ hi₂ ↦ ht i (by omega) (by omega))
      have hleft_spow : s ^ (Nat.clog 2 ((n + 1) / 2)) ≤ s ^ (l - 1) :=
        pow_le_pow_right₀ hs (Nat.clog_le_of_le_pow hleft_le)
      have hright_spow : s ^ (Nat.clog 2 (n / 2)) ≤ s ^ (l - 1) :=
        pow_le_pow_right₀ hs (Nat.clog_le_of_le_pow hright_le)
      have hsumL_nn : 0 ≤ ∑ i ∈ Finset.range ((n + 1) / 2), t (k + i) := by
        refine Finset.sum_nonneg fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        exact ht (k + i) (by omega) (by omega)
      have hsumR_nn : 0 ≤ ∑ i ∈ Finset.range (n / 2), t (k + (n + 1) / 2 + i) := by
        refine Finset.sum_nonneg fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        exact ht (k + (n + 1) / 2 + i) (by omega) (by omega)
      have hleft := hleft_ih.trans (mul_le_mul_of_nonneg_right hleft_spow hsumL_nn)
      have hright := hright_ih.trans (mul_le_mul_of_nonneg_right hright_spow hsumR_nn)
      rw [aisoTree_of_two_le hn2, evalTreeAt_node, numLeaves_aisoTree (by omega)]
      have hs0 : 0 ≤ s := zero_le_one.trans hs
      have hstep : s * (evalTreeAt (fun u v ↦ s * (u + v)) (aisoTree ((n + 1) / 2)) t k +
            evalTreeAt (fun u v ↦ s * (u + v)) (aisoTree (n / 2)) t (k + (n + 1) / 2)) ≤
          s * (s ^ (l - 1) * ∑ i ∈ Finset.range ((n + 1) / 2), t (k + i) +
            s ^ (l - 1) * ∑ i ∈ Finset.range (n / 2), t (k + (n + 1) / 2 + i)) :=
        mul_le_mul_of_nonneg_left (add_le_add hleft hright) hs0
      refine hstep.trans_eq ?_
      have hadd : (n + 1) / 2 + n / 2 = n := by omega
      have hsums : ∑ i ∈ Finset.range ((n + 1) / 2), t (k + i) +
            ∑ i ∈ Finset.range (n / 2), t (k + (n + 1) / 2 + i) =
          ∑ i ∈ Finset.range n, t (k + i) := by
        conv_rhs => rw [← hadd, Finset.sum_range_add]
        refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [add_assoc]
      rw [← mul_add, ← mul_assoc, ← pow_succ', hsums]
      have hl1 : l - 1 + 1 = l := by omega
      rw [hl1]

/-- Logarithmic upper bound for `PaperLib.OMetric.aisoTree n` under $b$-metric scaling with `1 ≤ s`
and globally nonnegative `t`. -/
theorem evalTreeAt_bMetric_aisoTree_le {s : ℝ} (hs : 1 ≤ s) {n : ℕ} (hn : 1 ≤ n)
    (t : ℕ → ℝ) (ht : ∀ i, 0 ≤ t i) (k : ℕ) :
    evalTreeAt (fun u v ↦ s * (u + v)) (aisoTree n) t k ≤
      s ^ (Nat.clog 2 n) * ∑ i ∈ Finset.range n, t (k + i) :=
  evalTreeAt_bMetric_aisoTree_le_of_nonneg hs hn t fun i _ _ ↦ ht i

/-- Dyadic polygon inequality for any Bakhtin–Czerwik $b$-metric `BMetric.IsBMetric s d`. -/
theorem isBMetric_polygon_dyadic_le {X : Type*} {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) {n : ℕ} (hn : 1 ≤ n) (x : ℕ → X) (k : ℕ) :
    d (x k) (x (k + n)) ≤
      s ^ (Nat.clog 2 n) * ∑ i ∈ Finset.range n, d (x (k + i)) (x (k + i + 1)) := by
  have ho : IsOMetric (Set.Ici 0) 0 (fun u v ↦ s * (u + v)) d :=
    (isOMetric_of_isBMetric hd).isOMetric
  have hclosed : ∀ u ∈ Set.Ici (0 : ℝ), ∀ v ∈ Set.Ici (0 : ℝ), s * (u + v) ∈ Set.Ici 0 :=
    fun _ hu _ hv ↦ mul_nonneg hd.s_nonneg (add_nonneg hu hv)
  have hmono : ∀ u₁ u₂ v₁ v₂, u₁ ∈ Set.Ici (0 : ℝ) → u₂ ∈ Set.Ici (0 : ℝ) →
      v₁ ∈ Set.Ici (0 : ℝ) → v₂ ∈ Set.Ici (0 : ℝ) →
      u₁ ≤ u₂ → v₁ ≤ v₂ → s * (u₁ + v₁) ≤ s * (u₂ + v₂) :=
    fun _ _ _ _ _ _ _ _ hu hv ↦ mul_le_mul_of_nonneg_left (add_le_add hu hv) hd.s_nonneg
  have hpoly := ho.polygon_inequality hclosed hmono (dyadicTree n) x k
  rw [numLeaves_dyadicTree hn] at hpoly
  have hbound := evalTreeAt_bMetric_dyadicTree_le hd.one_le hn
    (fun i ↦ d (x i) (x (i + 1))) (fun i ↦ hd.nonneg _ _) k
  exact hpoly.trans hbound

end BMetricScaling

/-! ### Concrete Witnesses and Non-Associative Separation -/

section Witnesses

/-- Concrete dyadic polygon bound for the squared Euclidean distance `BMetric.sqDist` on `ℝ`
(`s = 2`). -/
theorem sqDist_polygon_dyadic_le {n : ℕ} (hn : 1 ≤ n) (x : ℕ → ℝ) (k : ℕ) :
    BMetric.sqDist (x k) (x (k + n)) ≤
      (2 : ℝ) ^ (Nat.clog 2 n) *
        ∑ i ∈ Finset.range n, BMetric.sqDist (x (k + i)) (x (k + i + 1)) :=
  isBMetric_polygon_dyadic_le BMetric.isBMetric_two_sqDist hn x k

/-- Non-associativity separation: at `n = 3` and `s = 2`, `PaperLib.OMetric.fifoTree 3` and
`PaperLib.OMetric.lifoTree 3` produce distinct evaluations on `(1, 0, 0)`. -/
theorem evalTreeAt_bMetric_fifoTree_three_ne_lifoTree_three :
    evalTreeAt (fun u v ↦ (2 : ℝ) * (u + v)) (fifoTree 3) (fun i ↦ if i = 0 then 1 else 0) 0 ≠
      evalTreeAt (fun u v ↦ (2 : ℝ) * (u + v)) (lifoTree 3) (fun i ↦ if i = 0 then 1 else 0) 0 := by
  have hfifo : evalTreeAt (fun u v ↦ (2 : ℝ) * (u + v)) (fifoTree 3)
      (fun i ↦ if i = 0 then (1 : ℝ) else 0) 0 = 4 := by
    simp [fifoTree]
    norm_num
  have hlifo : evalTreeAt (fun u v ↦ (2 : ℝ) * (u + v)) (lifoTree 3)
      (fun i ↦ if i = 0 then (1 : ℝ) else 0) 0 = 2 := by
    simp [lifoTree]
  rw [hfifo, hlifo]
  norm_num

/-- Non-vacuity witness for `PaperLib.OMetric.IsOComposable`: under $b$-metric scaling with
`s = 2`, the geometric sequence `(1 / 4) ^ i` is $\mathbf{o}$-composable with respect to
`PaperLib.OMetric.lifoTree` (with limit `4`). -/
theorem isOComposable_bMetric_lifoTree_geom :
    IsOComposable (fun u v ↦ (2 : ℝ) * (u + v)) lifoTree (fun i ↦ (1 / 4 : ℝ) ^ i) := by
  refine ⟨4, ?_⟩
  have hval : oSeriesPartial (fun u v ↦ (2 : ℝ) * (u + v)) lifoTree (fun i ↦ (1 / 4 : ℝ) ^ i) =
      fun n ↦ (∑ i ∈ Finset.range n, (2 : ℝ) * (1 / 2 : ℝ) ^ i) + (1 / 2 : ℝ) ^ n := by
    ext n
    rw [oSeriesPartial_def, evalTreeAt_bMetric_lifoTree_range]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [zero_add, pow_succ', mul_assoc, ← mul_pow]
      norm_num
    · rw [zero_add, ← mul_pow]
      norm_num
  rw [hval]
  have hsum : Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (2 : ℝ) * (1 / 2 : ℝ) ^ i)
      Filter.atTop (nhds 4) := by
    have hgeom : HasSum (fun i : ℕ ↦ (2 : ℝ) * (1 / 2 : ℝ) ^ i) 4 := by
      have h1 : HasSum (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i) 2 := by
        convert hasSum_geometric_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) using 1
        norm_num
      convert h1.mul_left 2 using 1
      norm_num
    exact hgeom.tendsto_sum_nat
  have htail : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using hsum.add htail

/-- Pattern separation witness: on the same geometric sequence `(1 / 4) ^ i` with `s = 2`,
`PaperLib.OMetric.fifoTree` fails `PaperLib.OMetric.IsOComposable` because the leading weight
`2 ^ n` diverges. -/
theorem not_isOComposable_bMetric_fifoTree_geom :
    ¬ IsOComposable (fun u v ↦ (2 : ℝ) * (u + v)) fifoTree (fun i ↦ (1 / 4 : ℝ) ^ i) := by
  rintro ⟨L, hL⟩
  have hge : ∀ n : ℕ, (2 : ℝ) ^ n ≤
      oSeriesPartial (fun u v ↦ (2 : ℝ) * (u + v)) fifoTree (fun i ↦ (1 / 4 : ℝ) ^ i) n := by
    intro n
    rw [oSeriesPartial_def, evalTreeAt_bMetric_fifoTree_range]
    simp only [zero_add, pow_zero, mul_one]
    have hnn : 0 ≤ ∑ i ∈ Finset.range n, (2 : ℝ) ^ (n - i) * (1 / 4 : ℝ) ^ (i + 1) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (by positivity)
    linarith
  have htend : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  rcases Filter.tendsto_atTop_atTop.mp htend (L + 1) with ⟨N₁, hN₁⟩
  rcases Metric.tendsto_atTop.mp hL 1 zero_lt_one with ⟨N₂, hN₂⟩
  let N := max N₁ N₂
  have h1 : L + 1 ≤ (2 : ℝ) ^ N := hN₁ N (le_max_left _ _)
  have h2 := hN₂ N (le_max_right _ _)
  rw [Real.dist_eq, abs_lt] at h2
  linarith [hge N]

end Witnesses

end PaperLib.OMetric
