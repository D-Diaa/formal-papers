module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.BivariatePolynomial
public import PaperLib.Analysis.SeveralComplexVariablesDbar.FiniteTypeDomain
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Fornæss–Stensønes Resolution Trees and Mother-Curve Weights in $\mathbb{C}^3$

This module formalizes concrete rooted Newton–Puiseux resolution-tree structures
(`PaperLib.Analysis.SeveralComplexVariablesDbar.FSResolutionTree`), Galois-symmetrized recursive
tangential barriers (`FSResolutionTree.barrierEval`) with away-from-harmonic-lines conical
cutoffs and `Complex.shearedBranchedPushforward` fiber averaging, principal-branch right-inverse
sections (`fsCoordSection`), mother-curve leaf weights (`FSBranchStep`, `motherCurveBarrier`,
`motherCurveWeight`), structural invariants, continuity on $\mathbb{C}^2$ at all tree depths,
depth-$0$ radial, depth-$1$ linear-shear, and genuine non-linear Newton–Puiseux cusp ($k_0 \ge 2$)
and parabola witnesses, sharpness counterexamples (including the Levi-flat half-space and exterior
closed ball in $\mathbb{C}^3$), local resolution-tree boundary bumpability (`IsTreeBumpableAt`),
unconditional zero-locus isolation, and unconditional Euclidean unit-ball realizations under
standard Lean axioms.

## Main declarations

* `FSResolutionTree`, `FSResolutionTree.leafCount`, `FSResolutionTree.treeHeight`,
  `FSResolutionTree.rootHalfDeg`, `FSResolutionTree.excHalfDeg`, `FSResolutionTree.barrierEval`,
  `treeSupportFn`, `fsCoordSection`, `IsAdmissibleResolutionTree`:
  resolution trees, Galois-symmetrized barrier $\mathcal{D}_T$, support function $\Phi_{T, A}$,
  principal-branch section, and admissibility predicate.
* `FSResolutionTree.one_le_leafCount`, `IsAdmissibleResolutionTree.barrierEval_zero`,
  `IsAdmissibleResolutionTree.barrierEval_nonneg`,
  `IsAdmissibleResolutionTree.barrierEval_pos_of_ne_zero`,
  `IsAdmissibleResolutionTree.continuous_barrierEval`,
  `IsAdmissibleResolutionTree.continuous_treeSupportFn`, `treeSupportFn_eq_zero_iff_of_re_le`:
  positivity, global continuity on $\mathbb{C}^2$ and $\mathbb{C}^3$, and zero-locus isolation.
* `isAdmissibleResolutionTree_radialLeaf_stdQuad`, `depthOneLineTree`,
  `barrierEval_depthOneLineTree`, `isAdmissibleResolutionTree_depthOneLineTree`,
  `stdConicalBump`, `stdConicalCutoff`, `puiseuxBranchTree`,
  `isAdmissibleResolutionTree_puiseuxBranchTree`, `isAdmissibleResolutionTree_cuspTree`,
  `isAdmissibleResolutionTree_parabolaTree`:
  depth-$0$, linear-shear, $(2, 3)$-cusp, and parabola admissibility witnesses.
* `FSBranchStep`, `IsAdmissibleBranchPath`, `isAdmissibleBranchPath_singleton`,
  `motherCurveBarrier`, `motherCurveWeight`, `isRegLogPSH_motherCurveBarrier`,
  `motherCurveBarrier_zero`, `continuousOn_motherCurveWeight`,
  `isPlurisubharmonicOn_motherCurveWeight`:
  mother-curve paths, `IsRegLogPSH`, and $\mathbb{C}^3 \setminus \{0\}$ continuity and PSH.
* `not_isAdmissibleResolutionTree_radialLeaf_zero`, `not_isAdmissibleBranchPath_zero_step`,
  `not_hasDAngeloOneTypeAtMost_leviFlatHalfSpace_fin3`: sharpness counterexamples.
* `IsTreeBumpableAt`, `IsTreeBumpableAt.isLocallyBumpableAt`,
  `IsTreeBumpableAt.exists_isolated_treeSupportFn`, `isTreeBumpableAt_unitBall`,
  `not_isTreeBumpableAt_compl_closedBall`:
  local tree-bumping, isolated support functions, unit-ball witness, and exterior obstruction.
-/

public section

open Metric Set
open scoped ContDiff

namespace PaperLib.Analysis.SeveralComplexVariablesDbar

open Complex

/-! ### Rooted Newton–Puiseux Resolution Trees and Admissibility -/

section ResolutionTreeDefs

/-- Rooted finite Fornæss–Stensønes / Grundmeier–Simon–Stensønes Newton–Puiseux resolution tree on
$\mathbb{C}^2$. The Newton-diagram, harmonic-line, exceptional-divisor, conical-cutoff, and
step-growth invariants are asserted by `IsAdmissibleResolutionTree`. -/
inductive FSResolutionTree : Type where
  /-- Leaf without a further slope-$< -1$ Newton blow-up, carrying $v$-half-exponent $p \ge 1$ so
  $\mathcal{D}(u, v) = \|v\|^{2 p}$. -/
  | noEdgeLeaf (vHalfPow : ℕ) : FSResolutionTree
  /-- Radial leaf carrying lowest homogeneous half-degree $d$ and exceptional $v$-half-degree
  $e < d$ ($e = 0$ at the root), so $\mathcal{D}(u, v) = \|v\|^{2 e} \|(u, v)\|^{2 (d - e)}$. -/
  | radialLeaf (halfDeg excHalfDeg : ℕ) : FSResolutionTree
  /-- Internal branching node with `arity + 1` harmonic complex lines $u = \tau_i v$, lowest
  homogeneous degree $2 d$, exceptional $v$-degree $2 e$ ($e < d$), per-branch slope-$-1$ extreme
  $v$-degrees $2 q_i$ ($e \le q_i \le d$), sheared monomial exponents $(k_i, l_i)$, conical
  degree-$0$ cutoffs $\chi_i$, and child resolution subtrees `children i`. -/
  | branch (arity halfDeg excHalfDeg : ℕ)
      (slopeOneHalfDeg : Fin (arity + 1) → ℕ)
      (slopes : Fin (arity + 1) → ℂ)
      (kExp lExp : Fin (arity + 1) → ℕ)
      (cutoffs : Fin (arity + 1) → EuclideanSpace ℂ (Fin 2) → ℝ)
      (children : Fin (arity + 1) → FSResolutionTree) : FSResolutionTree

namespace FSResolutionTree

/-- Number of leaves in a finite resolution tree `T` ($J \ge 1$). -/
@[expose] def leafCount : FSResolutionTree → ℕ
  | noEdgeLeaf _ => 1
  | radialLeaf _ _ => 1
  | branch _ _ _ _ _ _ _ _ ch => ∑ i, (ch i).leafCount

/-- A no-edge leaf has leaf count `1`. -/
@[simp, grind =]
lemma leafCount_noEdgeLeaf (p : ℕ) : (noEdgeLeaf p).leafCount = 1 := rfl

/-- A radial leaf has leaf count `1`. -/
@[simp, grind =]
lemma leafCount_radialLeaf (d e : ℕ) : (radialLeaf d e).leafCount = 1 := rfl

/-- The leaf count of a branch node is the sum of its children's leaf counts. -/
@[simp, grind =]
lemma leafCount_branch (r d e : ℕ) (q : Fin (r + 1) → ℕ) (τ : Fin (r + 1) → ℂ)
    (k l : Fin (r + 1) → ℕ) (χ : Fin (r + 1) → EuclideanSpace ℂ (Fin 2) → ℝ)
    (ch : Fin (r + 1) → FSResolutionTree) :
    (branch r d e q τ k l χ ch).leafCount = ∑ i, (ch i).leafCount := rfl

/-- Every `FSResolutionTree` has at least one leaf ($1 \le \mathrm{leafCount}\,T$). -/
theorem one_le_leafCount (T : FSResolutionTree) : 1 ≤ T.leafCount := by
  induction T with
  | noEdgeLeaf _ => exact le_rfl
  | radialLeaf _ _ => exact le_rfl
  | branch r _ _ _ _ _ _ _ ch ih =>
    rw [leafCount_branch]
    have h0 : 1 ≤ (ch 0).leafCount := ih 0
    exact h0.trans (Finset.single_le_sum (fun i _ ↦ (ih i).trans' zero_le_one) (Finset.mem_univ 0))

/-- Combinatorial height (maximum root-to-leaf edge length) of `FSResolutionTree`. -/
@[expose] def treeHeight : FSResolutionTree → ℕ
  | noEdgeLeaf _ => 0
  | radialLeaf _ _ => 0
  | branch _ _ _ _ _ _ _ _ ch => 1 + Finset.univ.sup fun i ↦ (ch i).treeHeight

/-- A no-edge leaf has tree height `0`. -/
@[simp, grind =]
lemma treeHeight_noEdgeLeaf (p : ℕ) : (noEdgeLeaf p).treeHeight = 0 := rfl

/-- A radial leaf has tree height `0`. -/
@[simp, grind =]
lemma treeHeight_radialLeaf (d e : ℕ) : (radialLeaf d e).treeHeight = 0 := rfl

/-- The height of a branch node is `1` plus the supremum of its children's heights. -/
@[simp, grind =]
lemma treeHeight_branch (r d e : ℕ) (q : Fin (r + 1) → ℕ) (τ : Fin (r + 1) → ℂ)
    (k l : Fin (r + 1) → ℕ) (χ : Fin (r + 1) → EuclideanSpace ℂ (Fin 2) → ℝ)
    (ch : Fin (r + 1) → FSResolutionTree) :
    (branch r d e q τ k l χ ch).treeHeight = 1 + Finset.univ.sup fun i ↦ (ch i).treeHeight := rfl

/-- Leading half-degree at the root node of `FSResolutionTree`. -/
@[expose] def rootHalfDeg : FSResolutionTree → ℕ
  | noEdgeLeaf p => p
  | radialLeaf d _ => d
  | branch _ d _ _ _ _ _ _ _ => d

/-- Leading half-degree of a no-edge leaf. -/
@[simp, grind =]
lemma rootHalfDeg_noEdgeLeaf (p : ℕ) : (noEdgeLeaf p).rootHalfDeg = p := rfl

/-- Leading half-degree of a radial leaf. -/
@[simp, grind =]
lemma rootHalfDeg_radialLeaf (d e : ℕ) : (radialLeaf d e).rootHalfDeg = d := rfl

/-- Leading half-degree of a branch node. -/
@[simp, grind =]
lemma rootHalfDeg_branch (r d e : ℕ) (q : Fin (r + 1) → ℕ) (τ : Fin (r + 1) → ℂ)
    (k l : Fin (r + 1) → ℕ) (χ : Fin (r + 1) → EuclideanSpace ℂ (Fin 2) → ℝ)
    (ch : Fin (r + 1) → FSResolutionTree) :
    (branch r d e q τ k l χ ch).rootHalfDeg = d := rfl

/-- Exceptional $v$-half-degree at the root node of `FSResolutionTree`. -/
@[expose] def excHalfDeg : FSResolutionTree → ℕ
  | noEdgeLeaf _ => 0
  | radialLeaf _ e => e
  | branch _ _ e _ _ _ _ _ _ => e

/-- Exceptional $v$-half-degree of a no-edge leaf is `0`. -/
@[simp, grind =]
lemma excHalfDeg_noEdgeLeaf (p : ℕ) : (noEdgeLeaf p).excHalfDeg = 0 := rfl

/-- Exceptional $v$-half-degree of a radial leaf. -/
@[simp, grind =]
lemma excHalfDeg_radialLeaf (d e : ℕ) : (radialLeaf d e).excHalfDeg = e := rfl

/-- Exceptional $v$-half-degree of a branch node. -/
@[simp, grind =]
lemma excHalfDeg_branch (r d e : ℕ) (q : Fin (r + 1) → ℕ) (τ : Fin (r + 1) → ℂ)
    (k l : Fin (r + 1) → ℕ) (χ : Fin (r + 1) → EuclideanSpace ℂ (Fin 2) → ℝ)
    (ch : Fin (r + 1) → FSResolutionTree) :
    (branch r d e q τ k l χ ch).excHalfDeg = e := rfl

/-- Backward-inductive Galois-symmetrized tangential barrier
$\mathcal{D}_T : \mathbb{C}^2 \to \mathbb{R}$ associated with `FSResolutionTree`, combining the
away-from-harmonic-lines weighted radial term
$(1 - \sum_i \chi_i(u, v)) \|v\|^{2 e} \|(u, v)\|^{2 (d - e)}$ with the conical harmonic-line terms
(adding the linear-shear vertex terms when $k_i = 1$ and averaging the child subtree barrier over
the $k_i l_i$-fold fiber of `Complex.fsCoordMap (k i) (l i) (τ i)` via
`Complex.shearedBranchedPushforward`). -/
@[expose] noncomputable def barrierEval : FSResolutionTree → EuclideanSpace ℂ (Fin 2) → ℝ
  | noEdgeLeaf p, uv => ‖uv.ofLp 1‖ ^ (2 * p)
  | radialLeaf d e, uv => ‖uv.ofLp 1‖ ^ (2 * e) * ‖uv‖ ^ (2 * (d - e))
  | branch r d e q τ k l χ ch, uv =>
      (1 - ∑ i : Fin (r + 1), χ i uv) * (‖uv.ofLp 1‖ ^ (2 * e) * ‖uv‖ ^ (2 * (d - e))) +
        ∑ i : Fin (r + 1), χ i uv *
          ((if k i = 1 then
              ‖uv.ofLp 1‖ ^ (2 * e) * ‖uv.ofLp 0 - τ i * uv.ofLp 1‖ ^ (2 * (d - e)) +
                ‖uv.ofLp 0 - τ i * uv.ofLp 1‖ ^ (2 * d - 2 * q i) * ‖uv.ofLp 1‖ ^ (2 * q i)
            else 0) +
            shearedBranchedPushforward (k i) (l i) (τ i) (ch i).barrierEval uv)

/-- Tangential barrier evaluation at a no-edge leaf. -/
@[simp, grind =]
lemma barrierEval_noEdgeLeaf (p : ℕ) (uv : EuclideanSpace ℂ (Fin 2)) :
    (noEdgeLeaf p).barrierEval uv = ‖uv.ofLp 1‖ ^ (2 * p) := rfl

/-- Tangential barrier evaluation at a radial leaf. -/
@[simp, grind =]
lemma barrierEval_radialLeaf (d e : ℕ) (uv : EuclideanSpace ℂ (Fin 2)) :
    (radialLeaf d e).barrierEval uv = ‖uv.ofLp 1‖ ^ (2 * e) * ‖uv‖ ^ (2 * (d - e)) := rfl

/-- Recursive tangential barrier evaluation at a branch node. -/
@[simp, grind =]
lemma barrierEval_branch (r d e : ℕ) (q : Fin (r + 1) → ℕ) (τ : Fin (r + 1) → ℂ)
    (k l : Fin (r + 1) → ℕ) (χ : Fin (r + 1) → EuclideanSpace ℂ (Fin 2) → ℝ)
    (ch : Fin (r + 1) → FSResolutionTree) (uv : EuclideanSpace ℂ (Fin 2)) :
    (branch r d e q τ k l χ ch).barrierEval uv =
      (1 - ∑ i : Fin (r + 1), χ i uv) * (‖uv.ofLp 1‖ ^ (2 * e) * ‖uv‖ ^ (2 * (d - e))) +
        ∑ i : Fin (r + 1), χ i uv *
          ((if k i = 1 then
              ‖uv.ofLp 1‖ ^ (2 * e) * ‖uv.ofLp 0 - τ i * uv.ofLp 1‖ ^ (2 * (d - e)) +
                ‖uv.ofLp 0 - τ i * uv.ofLp 1‖ ^ (2 * d - 2 * q i) * ‖uv.ofLp 1‖ ^ (2 * q i)
            else 0) +
            shearedBranchedPushforward (k i) (l i) (τ i) (ch i).barrierEval uv) := rfl

end FSResolutionTree

/-- Tree support function $\Phi_{T, A}(\xi, z, w) = \xi - A \cdot \mathcal{D}_T(z, w)$ on
$\mathbb{C}^3$. -/
@[expose] noncomputable def treeSupportFn (T : FSResolutionTree) (A : ℝ)
    (w : EuclideanSpace ℂ (Fin 3)) : ℂ :=
  w.ofLp 0 - ((A * T.barrierEval (euclideanTail w) : ℝ) : ℂ)

/-- Explicit unfolding of `treeSupportFn`. -/
lemma treeSupportFn_def (T : FSResolutionTree) (A : ℝ) (w : EuclideanSpace ℂ (Fin 3)) :
    treeSupportFn T A w = w.ofLp 0 - ((A * T.barrierEval (euclideanTail w) : ℝ) : ℂ) := rfl

/-- Real part of `treeSupportFn`. -/
@[grind =]
theorem re_treeSupportFn (T : FSResolutionTree) (A : ℝ) (w : EuclideanSpace ℂ (Fin 3)) :
    (treeSupportFn T A w).re = (w.ofLp 0).re - A * T.barrierEval (euclideanTail w) := by
  simp [treeSupportFn_def]

/-- Canonical origin-pinned principal-branch right-inverse section
$\sigma_{k, l, \tau}(u, v) = \sigma_{(k, l)}(u - \tau v, v)$ of `Complex.fsCoordMap k l τ` on
$\mathbb{C}^2$. -/
@[expose] noncomputable def fsCoordSection (k l : ℕ) (τ : ℂ)
    (uv : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  if uv = 0 then 0 else monomialRootSection ![k, l] (shearCLM (-τ) uv)

/-- Explicit unfolding of `Complex.fsCoordSection`. -/
lemma fsCoordSection_def (k l : ℕ) (τ : ℂ) (uv : EuclideanSpace ℂ (Fin 2)) :
    fsCoordSection k l τ uv =
      if uv = 0 then 0 else monomialRootSection ![k, l] (shearCLM (-τ) uv) := rfl

/-- The origin-pinned coordinate section `fsCoordSection k l τ` fixes `0`. -/
@[simp, grind =]
lemma fsCoordSection_zero (k l : ℕ) (τ : ℂ) :
    fsCoordSection k l τ 0 = 0 := by
  simp [fsCoordSection_def]

/-- `fsCoordSection k l τ` is a pointwise right inverse of `fsCoordMap k l τ` for `k, l > 0`. -/
@[simp, grind =]
lemma fsCoordMap_fsCoordSection {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (τ : ℂ)
    (uv : EuclideanSpace ℂ (Fin 2)) :
    fsCoordMap k l τ (fsCoordSection k l τ uv) = uv := by
  by_cases huv : uv = 0
  · subst huv
    ext i
    fin_cases i
    · simp [fsCoordMap_ofLp_zero, fsCoordSection_zero, zero_pow hk.ne', zero_pow hl.ne']
    · simp [fsCoordMap_ofLp_one, fsCoordSection_zero, zero_pow hl.ne']
  · have hw : ∀ i : Fin 2, 0 < (![k, l] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> assumption
    have hsec : fsCoordSection k l τ uv = monomialRootSection ![k, l] (shearCLM (-τ) uv) := by
      simp [fsCoordSection_def, huv]
    rw [hsec, fsCoordMap_def, monomialPowerMap_monomialRootSection hw, shearCLM_neg_comp]

/-- Structural admissibility predicate for a Fornæss–Stensønes / Grundmeier–Simon–Stensønes
resolution tree `T` at type parameter $L \ge 1$, immediate parent blow-up $k$-exponent `prevK`
(initialized at `1` at the root), and cumulative ancestor $l$-product `ancLProd` (initialized at
`1` at the root):
* at `noEdgeLeaf p`, $1 \le L$, $1 \le \mathrm{ancLProd}$, and $p = L \cdot \mathrm{ancLProd}$;
* at `radialLeaf d e`, $1 \le L$, $1 \le d$, $e < d$, $\mathrm{prevK} = 1 \to e = 0$, and
  $\mathrm{prevK} < 2 d$;
* at `branch r d e q τ k l χ ch`, $1 \le L$, $1 \le d$, $e < d$, $\mathrm{prevK} = 1 \to e = 0$,
  $e \le q_i \le d$ for every branch $i$, $\mathrm{prevK} < 2 d$, the slopes $\tau_i$ are pairwise
  distinct (`Function.Injective τ`), $1 \le l_i \le k_i$ with $\gcd(k_i, l_i) = 1$, each cutoff
  $\chi_i$ is $C^\infty$ on $\mathbb{C}^2 \setminus \{0\}$, positively scaling-invariant
  ($\chi_i(t \cdot uv) = \chi_i(uv)$ for $t > 0$), and nonnegative with $\sum_i \chi_i(uv) \le 1$
  for $uv \ne 0$, there exists a conical aperture $\delta > 0$ such that $\chi_i(uv) = 1$ whenever
  $uv \ne 0$ and $\|u - \tau_i v\| \le \delta \|v\|$ and $\delta \|u - \tau_i v\| \le \|v\|$
  wherever $\chi_i(uv) \ne 0$ when $k_i \ge 2$, and every child subtree `ch i` is admissible at
  `(L, k i, ancLProd * l i)` with `ch i` a `noEdgeLeaf` iff $k_i = 1$ and, along every genuine
  Newton blow-up $k_i \ge 2$, $q_i < d$, $l_i q_i \le (\mathrm{ch}\,i).\mathrm{excHalfDeg}$, and
  $k_i (d - q_i) + l_i q_i \le (\mathrm{ch}\,i).\mathrm{rootHalfDeg}$. -/
@[expose] def IsAdmissibleResolutionTree (L prevK ancLProd : ℕ) : FSResolutionTree → Prop
  | .noEdgeLeaf p => 1 ≤ L ∧ 1 ≤ ancLProd ∧ p = L * ancLProd
  | .radialLeaf d e => 1 ≤ L ∧ 1 ≤ d ∧ e < d ∧ (prevK = 1 → e = 0) ∧ prevK < 2 * d
  | .branch _ d e q τ k l χ ch =>
      1 ≤ L ∧ 1 ≤ d ∧ e < d ∧ (prevK = 1 → e = 0) ∧ (∀ i, e ≤ q i ∧ q i ≤ d) ∧ prevK < 2 * d ∧
      Function.Injective τ ∧
      (∀ i, 1 ≤ l i ∧ l i ≤ k i ∧ Nat.Coprime (k i) (l i)) ∧
      (∀ i, ContDiffOn ℝ ∞ (χ i) {0}ᶜ ∧
        (∀ t : ℝ, 0 < t → ∀ uv, χ i (t • uv) = χ i uv) ∧ ∀ uv, 0 ≤ χ i uv) ∧
      (∀ uv : EuclideanSpace ℂ (Fin 2), uv ≠ 0 → ∑ i, χ i uv ≤ 1) ∧
      (∃ δ : ℝ, 0 < δ ∧
        (∀ i, ∀ uv : EuclideanSpace ℂ (Fin 2), uv ≠ 0 →
          ‖uv.ofLp 0 - τ i * uv.ofLp 1‖ ≤ δ * ‖uv.ofLp 1‖ → χ i uv = 1) ∧
        (∀ i, 2 ≤ k i → ∀ uv : EuclideanSpace ℂ (Fin 2), χ i uv ≠ 0 →
          δ * ‖uv.ofLp 0 - τ i * uv.ofLp 1‖ ≤ ‖uv.ofLp 1‖)) ∧
      (∀ i, ((∃ p, ch i = .noEdgeLeaf p) ↔ k i = 1) ∧
        (2 ≤ k i → q i < d ∧ l i * q i ≤ (ch i).excHalfDeg ∧
          k i * (d - q i) + l i * q i ≤ (ch i).rootHalfDeg) ∧
        IsAdmissibleResolutionTree L (k i) (ancLProd * l i) (ch i))

/-- Admissibility characterization for a no-edge leaf. -/
@[grind =]
lemma isAdmissibleResolutionTree_noEdgeLeaf_iff {L prevK ancL p : ℕ} :
    IsAdmissibleResolutionTree L prevK ancL (.noEdgeLeaf p) ↔
      1 ≤ L ∧ 1 ≤ ancL ∧ p = L * ancL := Iff.rfl

/-- Admissibility characterization for a radial leaf. -/
@[grind =]
lemma isAdmissibleResolutionTree_radialLeaf_iff {L prevK ancL d e : ℕ} :
    IsAdmissibleResolutionTree L prevK ancL (.radialLeaf d e) ↔
      1 ≤ L ∧ 1 ≤ d ∧ e < d ∧ (prevK = 1 → e = 0) ∧ prevK < 2 * d := Iff.rfl

/-- Recursive admissibility characterization for a branch node. -/
@[grind =]
lemma isAdmissibleResolutionTree_branch_iff {L prevK ancL r d e : ℕ}
    {q : Fin (r + 1) → ℕ} {τ : Fin (r + 1) → ℂ} {k l : Fin (r + 1) → ℕ}
    {χ : Fin (r + 1) → EuclideanSpace ℂ (Fin 2) → ℝ}
    {ch : Fin (r + 1) → FSResolutionTree} :
    IsAdmissibleResolutionTree L prevK ancL (.branch r d e q τ k l χ ch) ↔
      1 ≤ L ∧ 1 ≤ d ∧ e < d ∧ (prevK = 1 → e = 0) ∧ (∀ i, e ≤ q i ∧ q i ≤ d) ∧ prevK < 2 * d ∧
      Function.Injective τ ∧
      (∀ i, 1 ≤ l i ∧ l i ≤ k i ∧ Nat.Coprime (k i) (l i)) ∧
      (∀ i, ContDiffOn ℝ ∞ (χ i) {0}ᶜ ∧
        (∀ t : ℝ, 0 < t → ∀ uv, χ i (t • uv) = χ i uv) ∧ ∀ uv, 0 ≤ χ i uv) ∧
      (∀ uv : EuclideanSpace ℂ (Fin 2), uv ≠ 0 → ∑ i, χ i uv ≤ 1) ∧
      (∃ δ : ℝ, 0 < δ ∧
        (∀ i, ∀ uv : EuclideanSpace ℂ (Fin 2), uv ≠ 0 →
          ‖uv.ofLp 0 - τ i * uv.ofLp 1‖ ≤ δ * ‖uv.ofLp 1‖ → χ i uv = 1) ∧
        (∀ i, 2 ≤ k i → ∀ uv : EuclideanSpace ℂ (Fin 2), χ i uv ≠ 0 →
          δ * ‖uv.ofLp 0 - τ i * uv.ofLp 1‖ ≤ ‖uv.ofLp 1‖)) ∧
      (∀ i, ((∃ p, ch i = .noEdgeLeaf p) ↔ k i = 1) ∧
        (2 ≤ k i → q i < d ∧ l i * q i ≤ (ch i).excHalfDeg ∧
          k i * (d - q i) + l i * q i ≤ (ch i).rootHalfDeg) ∧
        IsAdmissibleResolutionTree L (k i) (ancL * l i) (ch i)) := Iff.rfl

end ResolutionTreeDefs

/-! ### Tree Invariants, Continuity, Zero-Locus Isolation, and Linear-Shear Models -/

section ResolutionTreeInvariantsAndLinearModel

private lemma shearedBranchedPushforward_zero {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (τ : ℂ)
    {f : EuclideanSpace ℂ (Fin 2) → ℝ} (hf0 : f 0 = 0) :
    shearedBranchedPushforward k l τ f 0 = 0 := by
  have hzero_vec : shearCLM (-τ) 0 = monomialPowerMap ![k, l] 0 := by
    rw [map_zero]
    ext i
    fin_cases i
    · simp [monomialPowerMap_ofLp, zero_pow hk.ne']
    · simp [monomialPowerMap_ofLp, zero_pow hl.ne']
  have hw_pos : ∀ i : Fin 2, 0 < (![k, l] : Fin 2 → ℕ) i :=
    fun i ↦ by fin_cases i <;> assumption
  rw [shearedBranchedPushforward_apply, hzero_vec,
    branchedPushforward_monomialPowerMap hw_pos, galoisAverage_apply hw_pos]
  have hact0 : ∀ α, galoisAct ![k, l] α 0 = 0 := fun α ↦ by
    ext i
    simp [galoisAct_ofLp]
  simp [hact0, hf0]

private lemma shearedBranchedPushforward_nonneg {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (τ : ℂ)
    {f : EuclideanSpace ℂ (Fin 2) → ℝ} (hf_nn : ∀ uv, 0 ≤ f uv)
    (uv : EuclideanSpace ℂ (Fin 2)) :
    0 ≤ shearedBranchedPushforward k l τ f uv := by
  have hw_pos : ∀ i : Fin 2, 0 < (![k, l] : Fin 2 → ℕ) i :=
    fun i ↦ by fin_cases i <;> assumption
  rw [shearedBranchedPushforward_apply, branchedPushforward_apply, galoisAverage_apply hw_pos]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun α _ ↦ hf_nn _)

private lemma continuous_finset_sum' {ι β : Type*} {s : Finset ι} [TopologicalSpace β]
    {f : ι → β → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_shearedBranchedPushforward {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (τ : ℂ)
    {f : EuclideanSpace ℂ (Fin 2) → ℝ} (hf_cont : Continuous f) :
    Continuous (shearedBranchedPushforward k l τ f) := by
  have hw_pos : ∀ i : Fin 2, 0 < (![k, l] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> assumption
  have hga_cont : Continuous (galoisAverage ![k, l] f) := by
    have : ∀ i, NeZero (![k, l] i) := fun i ↦ ⟨(hw_pos i).ne'⟩
    have hs : ∀ α ∈ (Finset.univ : Finset ((i : Fin 2) → ZMod (![k, l] i))),
        Continuous fun uv ↦ f (galoisAct ![k, l] α uv) := fun α _ ↦
      hf_cont.comp ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ continuous_const.mul (PiLp.continuous_apply 2 _ i)))
    exact (continuous_const.mul (continuous_finset_sum' hs)).congr
      fun uv ↦ (galoisAverage_apply hw_pos f uv).symm
  have hbr_cont : Continuous (branchedPushforward ![k, l] f) := by
    refine continuous_iff_seqContinuous.2 fun w w₀ hw ↦ ?_
    let u : ℕ → EuclideanSpace ℂ (Fin 2) := fun n ↦ monomialRootSection ![k, l] (w n)
    have hu_pi : ∀ n, monomialPowerMap ![k, l] (u n) = w n := fun n ↦
      monomialPowerMap_monomialRootSection hw_pos (w n)
    obtain ⟨M, _, hM⟩ := (isBounded_range_of_tendsto w hw).exists_pos_norm_le
    have hM1 : (0 : ℝ) < max M 1 := lt_max_of_lt_right zero_lt_one
    have hu_bdd : ∀ n, u n ∈ closedBall (0 : EuclideanSpace ℂ (Fin 2)) (2 * max M 1) := fun n ↦ by
      rw [mem_closedBall_zero_iff]
      have hcoord : ∀ i : Fin 2, ‖(u n).ofLp i‖ ≤ max M 1 := fun i ↦ by
        have hpow : ‖(u n).ofLp i‖ ^ (![k, l] i) = ‖(w n).ofLp i‖ := by
          simpa [monomialPowerMap_ofLp, norm_pow] using congrArg (fun x ↦ ‖x.ofLp i‖) (hu_pi n)
        have hwi : ‖(w n).ofLp i‖ ≤ max M 1 :=
          (PiLp.norm_apply_le (w n) i).trans ((hM (w n) ⟨n, rfl⟩).trans (le_max_left M 1))
        by_cases h1 : ‖(u n).ofLp i‖ ≤ 1
        · exact h1.trans (le_max_right M 1)
        · push Not at h1; exact (le_self_pow₀ h1.le (hw_pos i).ne').trans (hpow.trans_le hwi)
      have hsq : ‖u n‖ ^ 2 ≤ (2 * max M 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        nlinarith [hcoord 0, hcoord 1, norm_nonneg ((u n).ofLp 0), norm_nonneg ((u n).ofLp 1)]
      nlinarith [norm_nonneg (u n), hM1]
    refine Filter.tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
    obtain ⟨u₀, _, ψ, hψ_mono, hψ_tend⟩ := (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin 2))
      (2 * max M 1)).tendsto_subseq fun k ↦ hu_bdd (φ k)
    have ht2 : Filter.Tendsto (fun m ↦ monomialPowerMap ![k, l] (u (φ (ψ m))))
        Filter.atTop (nhds w₀) := by
      simp_rw [hu_pi]; exact hw.comp (hφ.comp hψ_mono.tendsto_atTop)
    have hF_eq : galoisAverage ![k, l] f u₀ = branchedPushforward ![k, l] f w₀ := by
      rw [← tendsto_nhds_unique (((continuous_monomialPowerMap ![k, l]).tendsto u₀).comp hψ_tend)
        ht2, branchedPushforward_monomialPowerMap hw_pos]
    exact ⟨ψ, by simpa only [Function.comp_def, hF_eq, branchedPushforward_apply] using
      (hga_cont.tendsto u₀).comp hψ_tend⟩
  exact hbr_cont.comp (shearCLM (-τ)).continuous

/-- Every admissible `FSResolutionTree` has vanishing barrier at $(0, 0)$:
$\mathcal{D}_T(0) = 0$. -/
theorem IsAdmissibleResolutionTree.barrierEval_zero {L prevK ancL : ℕ} {T : FSResolutionTree}
    (hT : IsAdmissibleResolutionTree L prevK ancL T) :
    T.barrierEval 0 = 0 := by
  induction T generalizing prevK ancL with
  | noEdgeLeaf p =>
    rcases hT with ⟨hL, hanc, rfl⟩
    simp [zero_pow (Nat.mul_ne_zero two_ne_zero (Nat.mul_pos hL hanc).ne')]
  | radialLeaf d e =>
    rcases hT with ⟨_, _, hed, _, _⟩
    simp [zero_pow (by omega : 2 * (d - e) ≠ 0)]
  | branch r d e q τ k l χ ch ih =>
    rcases hT with ⟨_, hd, hed, _, _, _, _, hkl, _, _, _, hch⟩
    have h2d : 2 * d ≠ 0 := by omega
    have h2de : 2 * (d - e) ≠ 0 := by omega
    rw [FSResolutionTree.barrierEval_branch]
    have haway : (1 - ∑ i : Fin (r + 1), χ i 0) *
        (‖((0 : EuclideanSpace ℂ (Fin 2)).ofLp 1)‖ ^ (2 * e) *
          ‖(0 : EuclideanSpace ℂ (Fin 2))‖ ^ (2 * (d - e))) = 0 := by simp [zero_pow h2de]
    rw [haway, zero_add]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hk_pos : 0 < k i := lt_of_lt_of_le zero_lt_one ((hkl i).1.trans (hkl i).2.1)
    have hl_pos : 0 < l i := lt_of_lt_of_le zero_lt_one (hkl i).1
    rw [shearedBranchedPushforward_zero hk_pos hl_pos (τ i) (ih i (hch i).2.2), add_zero]
    have hmid : (0 : ℝ) ^ (2 * d - 2 * q i) * (0 : ℝ) ^ (2 * q i) = 0 := by
      cases q i <;> simp [zero_pow h2d]
    simp [zero_pow h2de, hmid]

/-- Nonnegativity $\mathcal{D}_T(u, v) \ge 0$ everywhere on $\mathbb{C}^2$ for any admissible
`FSResolutionTree`. -/
theorem IsAdmissibleResolutionTree.barrierEval_nonneg {L prevK ancL : ℕ} {T : FSResolutionTree}
    (hT : IsAdmissibleResolutionTree L prevK ancL T) (uv : EuclideanSpace ℂ (Fin 2)) :
    0 ≤ T.barrierEval uv := by
  by_cases huv0 : uv = 0
  · rw [huv0, hT.barrierEval_zero]
  · induction T generalizing prevK ancL uv with
    | noEdgeLeaf _ => simp
    | radialLeaf _ _ => rw [FSResolutionTree.barrierEval_radialLeaf]; positivity
    | branch r d e q τ k l χ ch ih =>
      rcases hT with ⟨_, _, _, _, _, _, _, hkl, hχ, hsum_le, _, hch⟩
      rw [FSResolutionTree.barrierEval_branch]
      refine add_nonneg (mul_nonneg (sub_nonneg.mpr (hsum_le uv huv0)) (by positivity))
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg ((hχ i).2.2 uv)
          (add_nonneg (by split_ifs <;> positivity) (shearedBranchedPushforward_nonneg
            (lt_of_lt_of_le zero_lt_one ((hkl i).1.trans (hkl i).2.1))
            (lt_of_lt_of_le zero_lt_one (hkl i).1) (τ i) (fun w ↦ by
              by_cases hw0 : w = 0
              · rw [hw0, (hch i).2.2.barrierEval_zero]
              · exact ih i (hch i).2.2 w hw0) uv)))

/-- Strict positivity $\mathcal{D}_T(u, v) > 0$ for $(u, v) \ne (0, 0)$ for any admissible
`FSResolutionTree` whenever `noEdgeLeaf` and positive exceptional $v$-degree nodes are evaluated
away from $\{v = 0\}$ (which holds automatically at the root when `excHalfDeg = 0` and along every
internal branching step). -/
theorem IsAdmissibleResolutionTree.barrierEval_pos_of_ne_zero {L prevK ancL : ℕ}
    {T : FSResolutionTree} (hT : IsAdmissibleResolutionTree L prevK ancL T)
    {uv : EuclideanSpace ℂ (Fin 2)} (huv : uv ≠ 0)
    (hleaf : ∀ p, T = .noEdgeLeaf p → uv.ofLp 1 ≠ 0)
    (hexc : T.excHalfDeg ≠ 0 → uv.ofLp 1 ≠ 0) :
    0 < T.barrierEval uv := by
  induction T generalizing prevK ancL uv with
  | noEdgeLeaf p => exact pow_pos (norm_pos_iff.mpr (hleaf p rfl)) (2 * p)
  | radialLeaf d e =>
    have hve : 0 < ‖uv.ofLp 1‖ ^ (2 * e) := by
      rcases Nat.eq_zero_or_pos e with rfl | he
      · simp
      · exact pow_pos (norm_pos_iff.mpr (hexc he.ne')) (2 * e)
    exact mul_pos hve (pow_pos (norm_pos_iff.mpr huv) (2 * (d - e)))
  | branch r d e q τ k l χ ch ih =>
    rcases hT with ⟨_, _, _, _, _, _, _, hkl, hχ, hsum_le, ⟨δ, hδ_pos, _, hcone_supp⟩, hch⟩
    rw [FSResolutionTree.barrierEval_branch]
    have hve : 0 < ‖uv.ofLp 1‖ ^ (2 * e) := by
      rcases Nat.eq_zero_or_pos e with rfl | he
      · simp
      · exact pow_pos (norm_pos_iff.mpr (hexc he.ne')) (2 * e)
    have hterm_nn : ∀ i : Fin (r + 1), 0 ≤
        (if k i = 1 then
            ‖uv.ofLp 1‖ ^ (2 * e) * ‖uv.ofLp 0 - τ i * uv.ofLp 1‖ ^ (2 * (d - e)) +
              ‖uv.ofLp 0 - τ i * uv.ofLp 1‖ ^ (2 * d - 2 * q i) * ‖uv.ofLp 1‖ ^ (2 * q i)
          else 0) + shearedBranchedPushforward (k i) (l i) (τ i) (ch i).barrierEval uv :=
      fun i ↦ by
        have hk_pos : 0 < k i := lt_of_lt_of_le zero_lt_one ((hkl i).1.trans (hkl i).2.1)
        have hl_pos : 0 < l i := lt_of_lt_of_le zero_lt_one (hkl i).1
        have hc := shearedBranchedPushforward_nonneg hk_pos hl_pos (τ i)
          (hch i).2.2.barrierEval_nonneg uv
        split_ifs <;> positivity
    rcases lt_or_eq_of_le (hsum_le uv huv) with hlt | hsum1
    · have hsum_nn : 0 ≤ ∑ i : Fin (r + 1), χ i uv * _ :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg ((hχ i).2.2 uv) (hterm_nn i)
      have haway_pos : 0 < (1 - ∑ i, χ i uv) * (‖uv.ofLp 1‖ ^ (2 * e) * ‖uv‖ ^ (2 * (d - e))) :=
        mul_pos (sub_pos.mpr hlt) (mul_pos hve (pow_pos (norm_pos_iff.mpr huv) (2 * (d - e))))
      linarith
    · have haway0 : (1 - ∑ i, χ i uv) * (‖uv.ofLp 1‖ ^ (2 * e) * ‖uv‖ ^ (2 * (d - e))) = 0 := by
        simp [hsum1]
      rw [haway0, zero_add]
      have hsum_pos : 0 < ∑ i, χ i uv := by rw [hsum1]; exact zero_lt_one
      obtain ⟨i₀, _, hi₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
      have hχ_pos : 0 < χ i₀ uv := lt_of_le_of_ne ((hχ i₀).2.2 uv) (Ne.symm hi₀_ne)
      refine Finset.sum_pos' (fun i _ ↦ mul_nonneg ((hχ i).2.2 uv) (hterm_nn i))
        ⟨i₀, Finset.mem_univ i₀, mul_pos hχ_pos ?_⟩
      have hk_pos : 0 < k i₀ := lt_of_lt_of_le zero_lt_one ((hkl i₀).1.trans (hkl i₀).2.1)
      have hl_pos : 0 < l i₀ := lt_of_lt_of_le zero_lt_one (hkl i₀).1
      have hchild_pos_of_v (hv_ne : uv.ofLp 1 ≠ 0) :
          0 < shearedBranchedPushforward (k i₀) (l i₀) (τ i₀) (ch i₀).barrierEval uv := by
        have hw_pos : ∀ j : Fin 2, 0 < (![k i₀, l i₀] : Fin 2 → ℕ) j :=
          fun j ↦ by fin_cases j <;> assumption
        have : ∀ j, NeZero (![k i₀, l i₀] j) := fun j ↦ ⟨(hw_pos j).ne'⟩
        let root := monomialRootSection ![k i₀, l i₀] (shearCLM (-τ i₀) uv)
        have hroot_v_pow : root.ofLp 1 ^ l i₀ = uv.ofLp 1 := by
          have h := congrArg (fun x ↦ x.ofLp 1)
            (monomialPowerMap_monomialRootSection hw_pos (shearCLM (-τ i₀) uv))
          simpa [monomialPowerMap_ofLp, shearCLM_ofLp_one, root] using h
        have hroot_v_ne : root.ofLp 1 ≠ 0 := fun h0 ↦ hv_ne <| by
          rw [h0, zero_pow hl_pos.ne'] at hroot_v_pow; exact hroot_v_pow.symm
        rw [shearedBranchedPushforward_apply, branchedPushforward_apply, galoisAverage_apply hw_pos]
        refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos (hw_pos 0) (hw_pos 1))))
          (Finset.sum_pos (fun α _ ↦ ?_) Finset.univ_nonempty)
        have hact_v_ne : (galoisAct ![k i₀, l i₀] α root).ofLp 1 ≠ 0 := by
          rw [galoisAct_ofLp]; exact mul_ne_zero (Complex.exp_ne_zero _) hroot_v_ne
        exact ih i₀ (hch i₀).2.2 (fun h0 ↦ hact_v_ne (congrArg (fun x ↦ x.ofLp 1) h0))
          (fun _ _ ↦ hact_v_ne) (fun _ ↦ hact_v_ne)
      by_cases hk1 : k i₀ = 1
      · by_cases hline : uv.ofLp 0 - τ i₀ * uv.ofLp 1 = 0
        · have hv_ne : uv.ofLp 1 ≠ 0 := fun hv0 ↦ huv <| by
            rw [hv0, mul_zero, sub_zero] at hline; ext j; fin_cases j <;> assumption
          simpa [hk1] using add_pos_of_nonneg_of_pos (by positivity) (hchild_pos_of_v hv_ne)
        · have hpos1 : 0 <
              ‖uv.ofLp 1‖ ^ (2 * e) * ‖uv.ofLp 0 - τ i₀ * uv.ofLp 1‖ ^ (2 * (d - e)) :=
            mul_pos hve (pow_pos (norm_pos_iff.mpr hline) _)
          simpa [hk1] using add_pos_of_pos_of_nonneg
            (add_pos_of_pos_of_nonneg hpos1 (by positivity))
            (shearedBranchedPushforward_nonneg hk_pos hl_pos (τ i₀)
              (hch i₀).2.2.barrierEval_nonneg uv)
      · simp only [hk1, ↓reduceIte, zero_add]
        have hk2 : 2 ≤ k i₀ := by omega
        refine hchild_pos_of_v fun hv0 ↦ huv ?_
        have hcs := hcone_supp i₀ hk2 uv hi₀_ne
        rw [hv0, mul_zero, sub_zero, norm_zero] at hcs
        have hu0 : uv.ofLp 0 = 0 := norm_eq_zero.mp (le_antisymm
          (nonpos_of_mul_nonpos_right hcs hδ_pos) (norm_nonneg _))
        ext j; fin_cases j <;> assumption

private lemma continuous_cutoff_mul {F g : EuclideanSpace ℂ (Fin 2) → ℝ}
    (hF_cont : Continuous F) (hF0 : F 0 = 0) (hg_cont : ContDiffOn ℝ ∞ g {0}ᶜ)
    (hg_nn : ∀ uv, 0 ≤ g uv) (hg_le : ∀ uv, uv ≠ 0 → g uv ≤ 1) :
    Continuous fun uv ↦ g uv * F uv := by
  rw [continuous_iff_continuousAt]; intro uv₀
  by_cases huv₀ : uv₀ = 0
  · subst huv₀
    rw [ContinuousAt, hF0, mul_zero, Metric.tendsto_nhds]; intro ε hε
    have hF_t := Metric.tendsto_nhds.mp (hF_cont.continuousAt (x := 0)).tendsto ε hε
    rw [hF0] at hF_t
    refine hF_t.mono fun uv huv ↦ ?_
    rw [Real.dist_eq, sub_zero] at huv ⊢
    by_cases huv0 : uv = 0
    · simp [huv0, hF0, hε]
    · calc |g uv * F uv| = g uv * |F uv| := by rw [abs_mul, abs_of_nonneg (hg_nn uv)]
        _ ≤ 1 * |F uv| := mul_le_mul_of_nonneg_right (hg_le uv huv0) (abs_nonneg _)
        _ < ε := by simpa using huv
  · exact (hg_cont.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds huv₀)).mul
      hF_cont.continuousAt

/-- **Global Continuity of Galois-Symmetrized Resolution-Tree Barriers**: for every admissible
`FSResolutionTree`, $\mathcal{D}_T : \mathbb{C}^2 \to \mathbb{R}$ is continuous on all of
$\mathbb{C}^2$ (at every tree depth, including across all conical cutoff transition boundaries and
branched ramification loci). -/
theorem IsAdmissibleResolutionTree.continuous_barrierEval {L prevK ancL : ℕ}
    {T : FSResolutionTree} (hT : IsAdmissibleResolutionTree L prevK ancL T) :
    Continuous T.barrierEval := by
  induction T generalizing prevK ancL with
  | noEdgeLeaf p =>
    exact (((EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).continuous.norm).pow (2 * p)).congr
      fun uv ↦ (FSResolutionTree.barrierEval_noEdgeLeaf p uv).symm
  | radialLeaf d e =>
    exact ((((EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).continuous.norm).pow (2 * e)).mul
      (continuous_norm.pow (2 * (d - e)))).congr
      fun uv ↦ (FSResolutionTree.barrierEval_radialLeaf d e uv).symm
  | branch r d e q τ k l χ ch ih =>
    rcases hT with ⟨_, hd, hed, _, _, _, _, hkl, hχ, hsum_le, _, hch⟩
    have h2d : 2 * d ≠ 0 := by omega
    have h2de : 2 * (d - e) ≠ 0 := by omega
    let R : EuclideanSpace ℂ (Fin 2) → ℝ := fun uv ↦
      ‖uv.ofLp 1‖ ^ (2 * e) * ‖uv‖ ^ (2 * (d - e))
    let term : Fin (r + 1) → EuclideanSpace ℂ (Fin 2) → ℝ := fun i uv ↦
      (if k i = 1 then
          ‖uv.ofLp 1‖ ^ (2 * e) * ‖uv.ofLp 0 - τ i * uv.ofLp 1‖ ^ (2 * (d - e)) +
            ‖uv.ofLp 0 - τ i * uv.ofLp 1‖ ^ (2 * d - 2 * q i) * ‖uv.ofLp 1‖ ^ (2 * q i)
        else 0) + shearedBranchedPushforward (k i) (l i) (τ i) (ch i).barrierEval uv
    have hR_cont : Continuous R :=
      (((EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).continuous.norm).pow (2 * e)).mul
        (continuous_norm.pow (2 * (d - e)))
    have hR_zero : R 0 = 0 := by simp [R, zero_pow h2de]
    have hχ_le1 : ∀ i : Fin (r + 1), ∀ uv : EuclideanSpace ℂ (Fin 2), uv ≠ 0 → χ i uv ≤ 1 :=
      fun i uv huv ↦ (Finset.single_le_sum (fun j _ ↦ (hχ j).2.2 uv)
        (Finset.mem_univ i)).trans (hsum_le uv huv)
    have hterm_cont : ∀ i, Continuous (term i) := fun i ↦ by
      have hk_pos : 0 < k i := lt_of_lt_of_le zero_lt_one ((hkl i).1.trans (hkl i).2.1)
      have hl_pos : 0 < l i := lt_of_lt_of_le zero_lt_one (hkl i).1
      have hlin : Continuous fun uv : EuclideanSpace ℂ (Fin 2) ↦
          ‖uv.ofLp 0 - τ i * uv.ofLp 1‖ :=
        ((EuclideanSpace.proj (𝕜 := ℂ) 0).continuous.sub
          (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℂ) 1).continuous)).norm
      have hv : Continuous fun uv : EuclideanSpace ℂ (Fin 2) ↦ ‖uv.ofLp 1‖ :=
        (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).continuous.norm
      have hite : Continuous fun uv : EuclideanSpace ℂ (Fin 2) ↦
          if k i = 1 then
            ‖uv.ofLp 1‖ ^ (2 * e) * ‖uv.ofLp 0 - τ i * uv.ofLp 1‖ ^ (2 * (d - e)) +
              ‖uv.ofLp 0 - τ i * uv.ofLp 1‖ ^ (2 * d - 2 * q i) * ‖uv.ofLp 1‖ ^ (2 * q i)
          else 0 := by
        by_cases hk1 : k i = 1
        · simp only [hk1, ↓reduceIte]
          exact ((hv.pow (2 * e)).mul (hlin.pow (2 * (d - e)))).add
            ((hlin.pow (2 * d - 2 * q i)).mul (hv.pow (2 * q i)))
        · simp only [hk1, ↓reduceIte]; exact continuous_const
      exact hite.add (continuous_shearedBranchedPushforward hk_pos hl_pos (τ i) (ih i (hch i).2.2))
    have hterm_zero : ∀ i, term i 0 = 0 := fun i ↦ by
      have hk_pos : 0 < k i := lt_of_lt_of_le zero_lt_one ((hkl i).1.trans (hkl i).2.1)
      have hl_pos : 0 < l i := lt_of_lt_of_le zero_lt_one (hkl i).1
      dsimp only [term]
      rw [shearedBranchedPushforward_zero hk_pos hl_pos (τ i) (hch i).2.2.barrierEval_zero,
        add_zero]
      split_ifs
      · have hmid : (0 : ℝ) ^ (2 * d - 2 * q i) * (0 : ℝ) ^ (2 * q i) = 0 := by
          cases q i <;> simp [zero_pow h2d]
        simp [zero_pow h2de, hmid]
      · rfl
    have hsum_cut : Continuous fun uv ↦ (∑ i : Fin (r + 1), χ i uv) * R uv :=
      (continuous_finset_sum' fun i _ ↦
        continuous_cutoff_mul hR_cont hR_zero (hχ i).1 (hχ i).2.2 (hχ_le1 i)).congr
        fun uv ↦ (Finset.sum_mul _ _ _).symm
    have haway : Continuous fun uv ↦ (1 - ∑ i : Fin (r + 1), χ i uv) * R uv :=
      (hR_cont.sub hsum_cut).congr fun uv ↦ by dsimp; ring
    have hbranches : Continuous fun uv ↦ ∑ i : Fin (r + 1), χ i uv * term i uv :=
      continuous_finset_sum' fun i _ ↦
        continuous_cutoff_mul (hterm_cont i) (hterm_zero i) (hχ i).1 (hχ i).2.2 (hχ_le1 i)
    exact (haway.add hbranches).congr fun uv ↦
      (FSResolutionTree.barrierEval_branch r d e q τ k l χ ch uv).symm

/-- Global continuity of the tree support function `treeSupportFn T A` on $\mathbb{C}^3$ for any
admissible `FSResolutionTree`. -/
theorem IsAdmissibleResolutionTree.continuous_treeSupportFn {L prevK ancL : ℕ}
    {T : FSResolutionTree} (hT : IsAdmissibleResolutionTree L prevK ancL T) (A : ℝ) :
    Continuous (treeSupportFn T A) := by
  let p_tail : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (ContinuousLinearMap.snd ℂ ℂ (EuclideanSpace ℂ (Fin 2))).comp
      (normalSplitCLE 2).toContinuousLinearMap
  have hc0 : Continuous fun w : EuclideanSpace ℂ (Fin 3) ↦ w.ofLp 0 :=
    (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 3)).continuous
  exact hc0.sub (Complex.continuous_ofReal.comp
    (continuous_const.mul (hT.continuous_barrierEval.comp p_tail.continuous)))

/-- **Unconditional Zero-Locus Isolation of `treeSupportFn` on Bumped Domains**: whenever a tree
`T` has nonnegative `T.barrierEval` vanishing at `0` and strictly positive away from `0`, and a
local chart $\Phi_{\mathrm{hol}}$ ($\Phi_{\mathrm{hol}}(p) = 0$, injective on $U$) satisfies
$\mathrm{Re}((\Phi_{\mathrm{hol}}\,z)_0) \le c_2 \cdot
\mathcal{D}_T(\mathrm{tail}(\Phi_{\mathrm{hol}}\,z))$ on $S \subseteq U$, for every $A > c_2$
and $z \in S$ one has $\Phi_{T, A}(\Phi_{\mathrm{hol}}\,z) = 0 \iff z = p$. -/
theorem treeSupportFn_eq_zero_iff_of_re_le {T : FSResolutionTree}
    (hT_zero : T.barrierEval 0 = 0)
    (hT_nn : ∀ zw : EuclideanSpace ℂ (Fin 2), 0 ≤ T.barrierEval zw)
    (hT_pos : ∀ zw : EuclideanSpace ℂ (Fin 2), zw ≠ 0 → 0 < T.barrierEval zw)
    {U S : Set (EuclideanSpace ℂ (Fin 3))} (hSU : S ⊆ U) {p : EuclideanSpace ℂ (Fin 3)}
    (hpU : p ∈ U) {Φ_hol : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    (hp0 : Φ_hol p = 0) (hinj : InjOn Φ_hol U) {c₂ A : ℝ} (hA : c₂ < A)
    (hre : ∀ z ∈ S, ((Φ_hol z).ofLp 0).re ≤ c₂ * T.barrierEval (euclideanTail (Φ_hol z)))
    {z : EuclideanSpace ℂ (Fin 3)} (hz : z ∈ S) :
    treeSupportFn T A (Φ_hol z) = 0 ↔ z = p := by
  refine ⟨fun h0 ↦ ?_, fun hzp ↦ ?_⟩
  · have hxi_eq : (Φ_hol z).ofLp 0 = ((A * T.barrierEval (euclideanTail (Φ_hol z)) : ℝ) : ℂ) :=
      sub_eq_zero.mp h0
    have hre_eq : ((Φ_hol z).ofLp 0).re = A * T.barrierEval (euclideanTail (Φ_hol z)) := by
      simpa using congrArg Complex.re hxi_eq
    have hbar_zero : T.barrierEval (euclideanTail (Φ_hol z)) = 0 := by
      nlinarith [hre z hz, hre_eq, hT_nn (euclideanTail (Φ_hol z))]
    have htail0 : euclideanTail (Φ_hol z) = 0 := by
      by_contra hne; linarith [hT_pos _ hne, hbar_zero]
    have hΦz0 : Φ_hol z = 0 := by
      ext j; refine Fin.cases (by simp [hxi_eq, hbar_zero]) (fun i ↦ congrArg (·.ofLp i) htail0) j
    exact hinj (hSU hz) hpU (hΦz0.trans hp0.symm)
  · rw [hzp, hp0, treeSupportFn_def, euclideanTail_zero, hT_zero]; simp

/-- **Unconditional Depth-$0$ (Noell) Base Case**: for any $L \ge 1$ and $d \ge 1$ (in particular
$d = 1$ for `Complex.stdQuadBivarPoly`), `.radialLeaf d 0` is an admissible depth-$0$
`FSResolutionTree` with `prevK = 1` and `ancLProd = 1`. -/
theorem isAdmissibleResolutionTree_radialLeaf_stdQuad {L d : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d) :
    IsAdmissibleResolutionTree L 1 1 (.radialLeaf d 0) :=
  ⟨hL, hd, hd, fun _ ↦ rfl, by omega⟩

/-- Sharpness counterexample: `.radialLeaf 0 e` fails `IsAdmissibleResolutionTree` for all
parameters. -/
theorem not_isAdmissibleResolutionTree_radialLeaf_zero (L prevK ancL e : ℕ) :
    ¬ IsAdmissibleResolutionTree L prevK ancL (.radialLeaf 0 e) := by
  rw [isAdmissibleResolutionTree_radialLeaf_iff]; omega

/-- Explicit depth-$1$ single-line resolution tree corresponding to a single complex line
$u = \tau v$ without a slope-$< -1$ Newton blow-up ($k_0 = l_0 = 1$, $e = 0$). -/
@[expose] noncomputable def depthOneLineTree (L d q : ℕ) (τ : ℂ) : FSResolutionTree :=
  .branch 0 d 0 (fun _ ↦ q) (fun _ ↦ τ) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ _ ↦ 1) (fun _ ↦ .noEdgeLeaf L)

/-- Explicit unfolding of `depthOneLineTree`. -/
lemma depthOneLineTree_def (L d q : ℕ) (τ : ℂ) :
    depthOneLineTree L d q τ =
      .branch 0 d 0 (fun _ ↦ q) (fun _ ↦ τ) (fun _ ↦ 1) (fun _ ↦ 1)
        (fun _ _ ↦ 1) (fun _ ↦ .noEdgeLeaf L) := rfl

/-- `depthOneLineTree L d q τ` has leaf count `1`. -/
@[simp, grind =]
lemma leafCount_depthOneLineTree (L d q : ℕ) (τ : ℂ) :
    (depthOneLineTree L d q τ).leafCount = 1 := by simp [depthOneLineTree_def]

/-- `depthOneLineTree L d q τ` has tree height `1`. -/
@[simp, grind =]
lemma treeHeight_depthOneLineTree (L d q : ℕ) (τ : ℂ) :
    (depthOneLineTree L d q τ).treeHeight = 1 := by simp [depthOneLineTree_def]

/-- Exact evaluation formula for `depthOneLineTree`:
$\mathcal{D}(z, w) = \|z - \tau w\|^{2d} + \|z - \tau w\|^{2d - 2q}\|w\|^{2q} + \|w\|^{2L}$. -/
@[simp, grind =]
theorem barrierEval_depthOneLineTree (L d q : ℕ) (τ : ℂ) (zw : EuclideanSpace ℂ (Fin 2)) :
    (depthOneLineTree L d q τ).barrierEval zw =
      ‖zw.ofLp 0 - τ * zw.ofLp 1‖ ^ (2 * d) +
        ‖zw.ofLp 0 - τ * zw.ofLp 1‖ ^ (2 * d - 2 * q) * ‖zw.ofLp 1‖ ^ (2 * q) +
        ‖zw.ofLp 1‖ ^ (2 * L) := by
  have h11 : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℕ) i :=
    fun i ↦ by fin_cases i <;> exact zero_lt_one
  have : ∀ i, NeZero (![1, 1] i) := fun i ↦ ⟨(h11 i).ne'⟩
  have hsub : Subsingleton ((i : Fin 2) → ZMod (![1, 1] i)) := by
    refine ⟨fun α β ↦ funext fun i ↦ ?_⟩
    fin_cases i
    · exact @Subsingleton.elim (ZMod 1) inferInstance (α 0) (β 0)
    · exact @Subsingleton.elim (ZMod 1) inferInstance (α 1) (β 1)
  have hroot : (monomialRootSection ![1, 1] (shearCLM (-τ) zw)).ofLp 1 = zw.ofLp 1 := by
    simpa [monomialPowerMap_ofLp, shearCLM_ofLp_one] using
      congrArg (fun x ↦ x.ofLp 1) (monomialPowerMap_monomialRootSection h11 (shearCLM (-τ) zw))
  rw [depthOneLineTree_def, FSResolutionTree.barrierEval_branch]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one,
    one_mul, sub_self, zero_mul, zero_add, ↓reduceIte, mul_zero, pow_zero, Nat.sub_zero,
    shearedBranchedPushforward_apply, branchedPushforward_apply, galoisAverage_apply h11,
    FSResolutionTree.barrierEval_noEdgeLeaf]
  have hα0 : Finset.univ = ({0} : Finset ((i : Fin 2) → ZMod (![1, 1] i))) :=
    (Finset.eq_univ_iff_forall.mpr fun α ↦ Finset.mem_singleton.mpr (hsub.elim α 0)).symm
  rw [hα0, Finset.sum_singleton, galoisAct_zero, hroot]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Nat.cast_one, inv_one, one_mul]

/-- **Unconditional Depth-$1$ Linear-Shear Witness**: `depthOneLineTree L d q τ` satisfies
`IsAdmissibleResolutionTree L 1 1` for every $L \ge 1$, $d \ge 1$, and $0 \le q \le d$. -/
theorem isAdmissibleResolutionTree_depthOneLineTree {L d q : ℕ} (τ : ℂ)
    (hL : 1 ≤ L) (hd : 1 ≤ d) (hqd : q ≤ d) :
    IsAdmissibleResolutionTree L 1 1 (depthOneLineTree L d q τ) := by
  rw [depthOneLineTree_def, isAdmissibleResolutionTree_branch_iff]
  refine ⟨hL, hd, hd, fun _ ↦ rfl, fun _ ↦ ⟨Nat.zero_le q, hqd⟩, by omega,
    fun _ _ _ ↦ Fin.ext (by omega), fun _ ↦ ⟨le_rfl, le_rfl, Nat.coprime_one_left 1⟩,
    fun _ ↦ ⟨contDiffOn_const, fun _ _ _ ↦ rfl, fun _ ↦ zero_le_one⟩,
    fun _ _ ↦ by simp, ⟨1, zero_lt_one, fun _ _ _ _ ↦ rfl, fun _ hk ↦ absurd hk (by decide)⟩,
    fun _ ↦ ⟨⟨fun _ ↦ rfl, fun _ ↦ ⟨L, rfl⟩⟩, fun hk ↦ absurd hk (by decide),
      ⟨hL, le_rfl, by omega⟩⟩⟩

end ResolutionTreeInvariantsAndLinearModel

/-! ### Conical Cutoffs and Non-Linear Newton–Puiseux Branch Witnesses -/

section PuiseuxBranchResolutionWitnesses

/-- Standard smooth radial bump on $\mathbb{R}$ centered at $0$ with inner radius $1/4$ and outer
radius $1/2$. -/
@[expose] noncomputable def stdConicalBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- Explicit unfolding of `stdConicalBump`. -/
lemma stdConicalBump_def :
    stdConicalBump = (⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)) := rfl

/-- Inner radius of `stdConicalBump` is `1 / 4`. -/
@[simp, grind =]
lemma stdConicalBump_rIn : stdConicalBump.rIn = 1 / 4 := rfl

/-- Outer radius of `stdConicalBump` is `1 / 2`. -/
@[simp, grind =]
lemma stdConicalBump_rOut : stdConicalBump.rOut = 1 / 2 := rfl

/-- Canonical smooth positively $0$-homogeneous conical cutoff on $\mathbb{C}^2$ equal to $1$ near
$u = \tau v$ and supported away from $\{v = 0\}$. -/
@[expose] noncomputable def stdConicalCutoff (τ : ℂ) (uv : EuclideanSpace ℂ (Fin 2)) : ℝ :=
  if uv = 0 then 0 else
    stdConicalBump (‖(shearCLM (-τ) uv).ofLp 0‖ ^ 2 / ‖shearCLM (-τ) uv‖ ^ 2)

/-- Explicit unfolding of `stdConicalCutoff`. -/
lemma stdConicalCutoff_def (τ : ℂ) (uv : EuclideanSpace ℂ (Fin 2)) :
    stdConicalCutoff τ uv =
      if uv = 0 then 0 else
        stdConicalBump (‖(shearCLM (-τ) uv).ofLp 0‖ ^ 2 / ‖shearCLM (-τ) uv‖ ^ 2) := rfl

/-- The conical cutoff `stdConicalCutoff τ` vanishes at the origin. -/
@[simp, grind =]
lemma stdConicalCutoff_zero (τ : ℂ) : stdConicalCutoff τ 0 = 0 := by
  simp [stdConicalCutoff_def]

private lemma contDiffOn_stdConicalCutoff (τ : ℂ) :
    ContDiffOn ℝ ∞ (stdConicalCutoff τ) {0}ᶜ := by
  let p0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
    (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).comp (shearCLM (-τ)).toContinuousLinearMap
  have hnum : ContDiff ℝ ∞ (fun uv : EuclideanSpace ℂ (Fin 2) ↦
      ‖(shearCLM (-τ) uv).ofLp 0‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (p0.restrictScalars ℝ).contDiff
  have hden : ContDiff ℝ ∞ (fun uv : EuclideanSpace ℂ (Fin 2) ↦ ‖shearCLM (-τ) uv‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp ((shearCLM (-τ)).restrictScalars ℝ).contDiff
  have hne : ∀ x ∈ ({0}ᶜ : Set (EuclideanSpace ℂ (Fin 2))), ‖shearCLM (-τ) x‖ ^ 2 ≠ 0 := by
    intro x hx h0
    apply hx
    have hs0 : shearCLM (-τ) x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    simpa [shearCLM_neg_comp] using congrArg (shearCLM τ) hs0
  have hsm : ContDiffOn ℝ ∞ (fun uv ↦
      stdConicalBump (‖(shearCLM (-τ) uv).ofLp 0‖ ^ 2 / ‖shearCLM (-τ) uv‖ ^ 2)) {0}ᶜ :=
    stdConicalBump.contDiff.comp_contDiffOn (hnum.contDiffOn.div hden.contDiffOn hne)
  refine hsm.congr fun uv huv ↦ ?_
  have huv_ne : uv ≠ 0 := mem_compl_singleton_iff.mp huv
  simp [stdConicalCutoff_def, huv_ne]

private lemma stdConicalCutoff_properties (τ : ℂ) :
    (∀ t : ℝ, 0 < t → ∀ uv, stdConicalCutoff τ (t • uv) = stdConicalCutoff τ uv) ∧
    (∀ uv, 0 ≤ stdConicalCutoff τ uv) ∧
    (∀ uv, stdConicalCutoff τ uv ≤ 1) ∧
    (∀ uv : EuclideanSpace ℂ (Fin 2), uv ≠ 0 →
      ‖uv.ofLp 0 - τ * uv.ofLp 1‖ ≤ (1 / 2 : ℝ) * ‖uv.ofLp 1‖ → stdConicalCutoff τ uv = 1) ∧
    (∀ uv : EuclideanSpace ℂ (Fin 2), stdConicalCutoff τ uv ≠ 0 →
      (1 / 2 : ℝ) * ‖uv.ofLp 0 - τ * uv.ofLp 1‖ ≤ ‖uv.ofLp 1‖) := by
  have hsh_norm_sq : ∀ uv : EuclideanSpace ℂ (Fin 2),
      ‖shearCLM (-τ) uv‖ ^ 2 = ‖uv.ofLp 0 - τ * uv.ofLp 1‖ ^ 2 + ‖uv.ofLp 1‖ ^ 2 := fun uv ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, shearCLM_ofLp_zero, shearCLM_ofLp_one]
    simp [sub_eq_add_neg]
  have hsh0 : ∀ uv : EuclideanSpace ℂ (Fin 2),
      ‖(shearCLM (-τ) uv).ofLp 0‖ = ‖uv.ofLp 0 - τ * uv.ofLp 1‖ := fun uv ↦ by
    rw [shearCLM_ofLp_zero]; simp [sub_eq_add_neg]
  have hden_pos : ∀ {uv : EuclideanSpace ℂ (Fin 2)}, uv ≠ 0 →
      0 < ‖uv.ofLp 0 - τ * uv.ofLp 1‖ ^ 2 + ‖uv.ofLp 1‖ ^ 2 := fun {uv} huv ↦ by
    rw [← hsh_norm_sq]; refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ huv ?_)
    simpa [shearCLM_neg_comp] using congrArg (shearCLM τ) h0
  refine ⟨fun t ht uv ↦ ?_, fun uv ↦ ?_, fun uv ↦ ?_, fun uv huv hcone ↦ ?_, fun uv hne ↦ ?_⟩
  · by_cases huv : uv = 0
    · simp [huv]
    · have htuv : t • uv ≠ 0 := smul_ne_zero ht.ne' huv
      have hlin : shearCLM (-τ) (t • uv) = t • shearCLM (-τ) uv :=
        ((shearCLM (-τ)).restrictScalars ℝ).map_smul t uv
      have hnum : ‖(shearCLM (-τ) (t • uv)).ofLp 0‖ ^ 2 =
          t ^ 2 * ‖(shearCLM (-τ) uv).ofLp 0‖ ^ 2 := by
        rw [hlin, PiLp.smul_apply, norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
      have hden : ‖shearCLM (-τ) (t • uv)‖ ^ 2 = t ^ 2 * ‖shearCLM (-τ) uv‖ ^ 2 := by
        rw [hlin, norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
      simp only [stdConicalCutoff_def, huv, htuv, ↓reduceIte, hnum, hden]
      rw [mul_div_mul_left _ _ (pow_ne_zero 2 ht.ne')]
  · rw [stdConicalCutoff_def]; split_ifs; exacts [le_rfl, stdConicalBump.nonneg]
  · rw [stdConicalCutoff_def]; split_ifs; exacts [zero_le_one, stdConicalBump.le_one]
  · have hsq : ‖uv.ofLp 0 - τ * uv.ofLp 1‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖uv.ofLp 1‖ ^ 2 := by
      nlinarith [norm_nonneg (uv.ofLp 0 - τ * uv.ofLp 1), norm_nonneg (uv.ofLp 1)]
    have hdiv_le : ‖uv.ofLp 0 - τ * uv.ofLp 1‖ ^ 2 /
        (‖uv.ofLp 0 - τ * uv.ofLp 1‖ ^ 2 + ‖uv.ofLp 1‖ ^ 2) ≤ 1 / 4 := by
      rw [div_le_iff₀ (hden_pos huv)]; nlinarith [sq_nonneg ‖uv.ofLp 0 - τ * uv.ofLp 1‖]
    simp only [stdConicalCutoff_def, huv, ↓reduceIte, hsh_norm_sq, hsh0]
    exact stdConicalBump.one_of_mem_closedBall (by
      rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]; exact hdiv_le)
  · have huv : uv ≠ 0 := fun h0 ↦ hne (by simp [stdConicalCutoff_def, h0])
    have hlt_half : ‖uv.ofLp 0 - τ * uv.ofLp 1‖ ^ 2 /
        (‖uv.ofLp 0 - τ * uv.ofLp 1‖ ^ 2 + ‖uv.ofLp 1‖ ^ 2) < 1 / 2 := by
      by_contra! hge; apply hne
      simp only [stdConicalCutoff_def, huv, ↓reduceIte, hsh_norm_sq, hsh0]
      exact stdConicalBump.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]; exact hge)
    have hmul_lt := (div_lt_iff₀ (hden_pos huv)).mp hlt_half
    have hle_norm : ‖uv.ofLp 0 - τ * uv.ofLp 1‖ ≤ ‖uv.ofLp 1‖ := by
      nlinarith [norm_nonneg (uv.ofLp 0 - τ * uv.ofLp 1), norm_nonneg (uv.ofLp 1)]
    linarith [norm_nonneg (uv.ofLp 0 - τ * uv.ofLp 1)]

/-- Explicit depth-$1$ Newton–Puiseux branched resolution tree along $u = \tau v$ with coprime
monomial blow-up exponents $(k_0, l_0)$, conical cutoff supported away from $\{v = 0\}$, and child
radial leaf of half-degree $d_1$ and exceptional $v$-half-degree $l_0 q$. -/
@[expose] noncomputable def puiseuxBranchTree (d q : ℕ) (τ : ℂ) (k₀ l₀ d₁ : ℕ) :
    FSResolutionTree :=
  .branch 0 d 0 (fun _ ↦ q) (fun _ ↦ τ) (fun _ ↦ k₀) (fun _ ↦ l₀)
    (fun _ ↦ stdConicalCutoff τ) (fun _ ↦ .radialLeaf d₁ (l₀ * q))

/-- Explicit unfolding of `puiseuxBranchTree`. -/
lemma puiseuxBranchTree_def (d q : ℕ) (τ : ℂ) (k₀ l₀ d₁ : ℕ) :
    puiseuxBranchTree d q τ k₀ l₀ d₁ =
      .branch 0 d 0 (fun _ ↦ q) (fun _ ↦ τ) (fun _ ↦ k₀) (fun _ ↦ l₀)
        (fun _ ↦ stdConicalCutoff τ) (fun _ ↦ .radialLeaf d₁ (l₀ * q)) := rfl

/-- `puiseuxBranchTree d q τ k₀ l₀ d₁` has leaf count `1`. -/
@[simp, grind =]
lemma leafCount_puiseuxBranchTree (d q : ℕ) (τ : ℂ) (k₀ l₀ d₁ : ℕ) :
    (puiseuxBranchTree d q τ k₀ l₀ d₁).leafCount = 1 := by
  simp [puiseuxBranchTree_def]

/-- `puiseuxBranchTree d q τ k₀ l₀ d₁` has tree height `1`. -/
@[simp, grind =]
lemma treeHeight_puiseuxBranchTree (d q : ℕ) (τ : ℂ) (k₀ l₀ d₁ : ℕ) :
    (puiseuxBranchTree d q τ k₀ l₀ d₁).treeHeight = 1 := by
  simp [puiseuxBranchTree_def]

/-- **Genuine Non-Linear Newton–Puiseux Resolution Witness ($k_0 \ge 2$)**: whenever $1 \le L$,
$q < d$, $1 \le l_0 < k_0$ with $\gcd(k_0, l_0) = 1$, and $k_0 (d - q) + l_0 q \le d_1$,
`puiseuxBranchTree d q τ k₀ l₀ d₁` satisfies `IsAdmissibleResolutionTree L 1 1`. -/
theorem isAdmissibleResolutionTree_puiseuxBranchTree {L d q k₀ l₀ d₁ : ℕ} (τ : ℂ)
    (hL : 1 ≤ L) (hqd : q < d) (hl₀ : 1 ≤ l₀) (hlk : l₀ < k₀) (hcop : Nat.Coprime k₀ l₀)
    (hd₁_ge : k₀ * (d - q) + l₀ * q ≤ d₁) :
    IsAdmissibleResolutionTree L 1 1 (puiseuxBranchTree d q τ k₀ l₀ d₁) := by
  have hd : 1 ≤ d := by omega
  have hpos_kd : 2 ≤ k₀ * (d - q) := Nat.mul_le_mul (by omega : 2 ≤ k₀) (by omega : 1 ≤ d - q)
  have hexc : l₀ * q < d₁ := by omega
  have hd₁ : 1 ≤ d₁ := by omega
  have hgrow : k₀ < 2 * d₁ := by
    have hk_le : k₀ ≤ k₀ * (d - q) := Nat.le_mul_of_pos_right k₀ (by omega)
    omega
  obtain ⟨hscale, hnn, hle1, hcone1, hcone_supp⟩ := stdConicalCutoff_properties τ
  rw [puiseuxBranchTree_def, isAdmissibleResolutionTree_branch_iff]
  refine ⟨hL, hd, hd, fun _ ↦ rfl, fun _ ↦ ⟨Nat.zero_le q, hqd.le⟩, by omega,
    fun _ _ _ ↦ Fin.ext (by omega), fun _ ↦ ⟨hl₀, hlk.le, hcop⟩,
    fun _ ↦ ⟨contDiffOn_stdConicalCutoff τ, hscale, hnn⟩,
    fun uv _ ↦ by simpa using hle1 uv,
    ⟨1 / 2, by norm_num, fun _ ↦ hcone1, fun _ _ ↦ hcone_supp⟩,
    fun _ ↦ ⟨⟨fun ⟨_, h⟩ ↦ FSResolutionTree.noConfusion h, fun hk1 ↦ absurd hk1 (by omega)⟩,
      fun _ ↦ ⟨hqd, le_rfl, hd₁_ge⟩, ⟨hL, hd₁, hexc, fun hk1 ↦ absurd hk1 (by omega), hgrow⟩⟩⟩

/-- **Concrete $(2, 3)$-Cusp Newton–Puiseux Resolution Witness ($d = 2, q = 0, k_0 = 3, l_0 = 2,
d_1 = 6$)**: for the cusp model $|u|^4 + |v|^6$ (and the initial blow-up of $|u^2 - v^3|^2$) with
slope-$-1$ extreme vertex $(4, 0)$, coprime edge weights $(3, 2)$, and pullback half-degree
$d_1 = 6$, `puiseuxBranchTree 2 0 0 3 2 6` satisfies `IsAdmissibleResolutionTree L 1 1` for every
$L \ge 1$. -/
theorem isAdmissibleResolutionTree_cuspTree {L : ℕ} (hL : 1 ≤ L) :
    IsAdmissibleResolutionTree L 1 1 (puiseuxBranchTree 2 0 0 3 2 6) :=
  isAdmissibleResolutionTree_puiseuxBranchTree 0 hL (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- **Concrete Quadratic-Parabola Newton–Puiseux Resolution Witness ($d = 1, q = 0, k_0 = 2,
l_0 = 1, d_1 = 2$)**: for the tangential parabola blow-up $(k_0, l_0) = (2, 1)$ with slope-$-1$
extreme vertex $(2, 0)$ and child radial half-degree $d_1 = 2$, `puiseuxBranchTree 1 0 0 2 1 2`
satisfies `IsAdmissibleResolutionTree L 1 1` for every $L \ge 1$. -/
theorem isAdmissibleResolutionTree_parabolaTree {L : ℕ} (hL : 1 ≤ L) :
    IsAdmissibleResolutionTree L 1 1 (puiseuxBranchTree 1 0 0 2 1 2) :=
  isAdmissibleResolutionTree_puiseuxBranchTree 0 hL (by decide) le_rfl (by decide) (by decide)
    (by decide)

end PuiseuxBranchResolutionWitnesses

/-! ### Mother-Curve Branch Paths and Logarithmic PSH Weights -/

section MotherCurveBranchPathsAndDefs

/-- One ancestor-to-child step along a root-to-leaf mother-curve path in a Fornæss–Stensønes
resolution tree; positivity and degree constraints are asserted by `IsAdmissibleBranchPath`. -/
@[ext]
structure FSBranchStep where
  /-- Half-degree $d_j$ of the lowest homogeneous term at the parent node. -/
  halfDeg : ℕ
  /-- Half-degree $q_j$ of the slope-$-1$ extreme $v$-exponent at the parent node. -/
  slopeOneHalfDeg : ℕ
  /-- Complex slope $\tau_j \in \mathbb{C}$ of the harmonic line $u = \tau_j v$. -/
  slope : ℂ
  /-- First coprime monomial exponent $k_j \in \mathbb{N}$ of $\Psi_{k_j, l_j, \tau_j}$. -/
  kExp : ℕ
  /-- Second coprime monomial exponent $l_j \in \mathbb{N}$ of $\Psi_{k_j, l_j, \tau_j}$. -/
  lExp : ℕ

/-- Admissibility predicate for a mother-curve branch path `steps : List FSBranchStep`: at every
step, $1 \le d$, $0 \le q \le d$, and $1 \le l \le k$. -/
@[expose] def IsAdmissibleBranchPath (steps : List FSBranchStep) : Prop :=
  ∀ s ∈ steps, 1 ≤ s.halfDeg ∧ s.slopeOneHalfDeg ≤ s.halfDeg ∧
    1 ≤ s.lExp ∧ s.lExp ≤ s.kExp

/-- Explicit unfolding of `IsAdmissibleBranchPath`. -/
lemma isAdmissibleBranchPath_def (steps : List FSBranchStep) :
    IsAdmissibleBranchPath steps =
      (∀ s ∈ steps, 1 ≤ s.halfDeg ∧ s.slopeOneHalfDeg ≤ s.halfDeg ∧
        1 ≤ s.lExp ∧ s.lExp ≤ s.kExp) := rfl

/-- Characterization of `IsAdmissibleBranchPath`. -/
@[grind =]
lemma isAdmissibleBranchPath_iff {steps : List FSBranchStep} :
    IsAdmissibleBranchPath steps ↔
      ∀ s ∈ steps, 1 ≤ s.halfDeg ∧ s.slopeOneHalfDeg ≤ s.halfDeg ∧
        1 ≤ s.lExp ∧ s.lExp ≤ s.kExp := Iff.rfl

/-- Positive witness: any single branch step with $1 \le d$, $0 \le q \le d$, and $1 \le l \le k$
satisfies `IsAdmissibleBranchPath`. -/
theorem isAdmissibleBranchPath_singleton {d q k l : ℕ} (τ : ℂ)
    (hd : 1 ≤ d) (hqd : q ≤ d) (hl : 1 ≤ l) (hlk : l ≤ k) :
    IsAdmissibleBranchPath [⟨d, q, τ, k, l⟩] := by
  intro s hs
  rcases List.mem_singleton.mp hs with rfl
  exact ⟨hd, hqd, hl, hlk⟩

/-- Sharpness counterexample: a degenerate zero-exponent branch step fails
`IsAdmissibleBranchPath`. -/
theorem not_isAdmissibleBranchPath_zero_step (τ : ℂ) :
    ¬ IsAdmissibleBranchPath [⟨0, 0, τ, 0, 0⟩] := by
  simp [isAdmissibleBranchPath_iff]

/-- Galois-symmetrized mother-curve barrier $H_{\mathrm{path}} : \mathbb{C}^2 \to \mathbb{R}$
defined from a leaf barrier $D_{\mathrm{leaf}}$ by backward iteration of
$\|u - \tau v\|^{2d} + \|u - \tau v\|^{2d - 2q}\|v\|^{2q}$ plus
`Complex.shearedBranchedPushforward`. -/
@[expose] noncomputable def motherCurveBarrier :
    List FSBranchStep → (EuclideanSpace ℂ (Fin 2) → ℝ) → EuclideanSpace ℂ (Fin 2) → ℝ
  | [], D_leaf => D_leaf
  | s :: rest, D_leaf =>
      let E_child := motherCurveBarrier rest D_leaf
      fun uv ↦
        ‖uv.ofLp 0 - s.slope * uv.ofLp 1‖ ^ (2 * s.halfDeg) +
          ‖uv.ofLp 0 - s.slope * uv.ofLp 1‖ ^ (2 * s.halfDeg - 2 * s.slopeOneHalfDeg) *
            ‖uv.ofLp 1‖ ^ (2 * s.slopeOneHalfDeg) +
          shearedBranchedPushforward s.kExp s.lExp s.slope E_child uv

/-- For the empty branch path, `motherCurveBarrier [] D_leaf` equals `D_leaf`. -/
@[simp, grind =]
lemma motherCurveBarrier_nil (D_leaf : EuclideanSpace ℂ (Fin 2) → ℝ) :
    motherCurveBarrier [] D_leaf = D_leaf := rfl

/-- Recursive unfolding of `motherCurveBarrier (s :: rest) D_leaf`. -/
@[simp, grind =]
lemma motherCurveBarrier_cons (s : FSBranchStep) (rest : List FSBranchStep)
    (D_leaf : EuclideanSpace ℂ (Fin 2) → ℝ) (uv : EuclideanSpace ℂ (Fin 2)) :
    motherCurveBarrier (s :: rest) D_leaf uv =
      ‖uv.ofLp 0 - s.slope * uv.ofLp 1‖ ^ (2 * s.halfDeg) +
        ‖uv.ofLp 0 - s.slope * uv.ofLp 1‖ ^ (2 * s.halfDeg - 2 * s.slopeOneHalfDeg) *
          ‖uv.ofLp 1‖ ^ (2 * s.slopeOneHalfDeg) +
        shearedBranchedPushforward s.kExp s.lExp s.slope (motherCurveBarrier rest D_leaf) uv := rfl

/-- Mother-curve logarithmic plurisubharmonic weight
$\rho_{\mathrm{path}}(\xi, z, w) = \log(\|\xi\| + \|\xi\|^2 + H_{\mathrm{path}}(z, w))$ on
$\mathbb{C}^3$. -/
@[expose] noncomputable def motherCurveWeight (steps : List FSBranchStep)
    (D_leaf : EuclideanSpace ℂ (Fin 2) → ℝ) (w : EuclideanSpace ℂ (Fin 3)) : ℝ :=
  Real.log (‖w.ofLp 0‖ + ‖w.ofLp 0‖ ^ 2 + motherCurveBarrier steps D_leaf (euclideanTail w))

/-- Explicit unfolding of `motherCurveWeight`. -/
lemma motherCurveWeight_def (steps : List FSBranchStep)
    (D_leaf : EuclideanSpace ℂ (Fin 2) → ℝ) (w : EuclideanSpace ℂ (Fin 3)) :
    motherCurveWeight steps D_leaf w =
      Real.log (‖w.ofLp 0‖ + ‖w.ofLp 0‖ ^ 2 +
        motherCurveBarrier steps D_leaf (euclideanTail w)) := rfl

end MotherCurveBranchPathsAndDefs

section MotherCurvePlurisubharmonicity

/-- **Unconditional Regularized Log-PSH Closure of `motherCurveBarrier`**: for any admissible
branch path `steps` and any leaf barrier $D_{\mathrm{leaf}}$ satisfying `Complex.IsRegLogPSH`
(including both $\|v\|^{2p}$ and $\|(u, v)\|^{2d}$), `motherCurveBarrier steps D_leaf` satisfies
`Complex.IsRegLogPSH` on all of $\mathbb{C}^2$ (including across all sheared ramification loci). -/
theorem isRegLogPSH_motherCurveBarrier {steps : List FSBranchStep}
    (hpath : IsAdmissibleBranchPath steps)
    {D_leaf : EuclideanSpace ℂ (Fin 2) → ℝ} (hleaf : IsRegLogPSH D_leaf) :
    IsRegLogPSH (motherCurveBarrier steps D_leaf) := by
  induction steps with
  | nil => exact hleaf
  | cons s rest ih =>
    have hs := hpath s List.mem_cons_self
    have hchild := ih fun s' hs' ↦ hpath s' (List.mem_cons_of_mem s hs')
    have hk_pos : 0 < s.kExp := lt_of_lt_of_le zero_lt_one (hs.2.2.1.trans hs.2.2.2)
    have hl_pos : 0 < s.lExp := lt_of_lt_of_le zero_lt_one hs.2.2.1
    have hpush := hchild.shearedBranchedPushforward hk_pos hl_pos s.slope
    let L_sh : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
      EuclideanSpace.proj (𝕜 := ℂ) 0 - s.slope • EuclideanSpace.proj (𝕜 := ℂ) 1
    have hL_sh : ∀ uv, L_sh uv = uv.ofLp 0 - s.slope * uv.ofLp 1 := fun _ ↦ by simp [L_sh]
    have ht1 : IsRegLogPSH (fun uv : EuclideanSpace ℂ (Fin 2) ↦
        ‖uv.ofLp 0 - s.slope * uv.ofLp 1‖ ^ (2 * s.halfDeg)) :=
      (isRegLogPSH_norm_pow_comp L_sh.differentiable (2 * s.halfDeg)).congr fun _ ↦ by simp [hL_sh]
    have ht2 : IsRegLogPSH (fun uv : EuclideanSpace ℂ (Fin 2) ↦
        ‖uv.ofLp 0 - s.slope * uv.ofLp 1‖ ^ (2 * s.halfDeg - 2 * s.slopeOneHalfDeg) *
          ‖uv.ofLp 1‖ ^ (2 * s.slopeOneHalfDeg)) := by
      have hhol : Differentiable ℂ fun uv : EuclideanSpace ℂ (Fin 2) ↦
          (L_sh uv) ^ (s.halfDeg - s.slopeOneHalfDeg) * (uv.ofLp 1) ^ s.slopeOneHalfDeg :=
        (L_sh.differentiable.pow _).mul
          ((EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).differentiable.pow _)
      refine (isRegLogPSH_norm_pow_comp hhol 2).congr fun uv ↦ ?_
      rw [hL_sh, norm_mul, norm_pow, norm_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm _ 2,
        mul_comm s.slopeOneHalfDeg 2, Nat.mul_sub 2 s.halfDeg s.slopeOneHalfDeg]
    exact (ht1.add ht2).add hpush

/-- Vanishing at $(0, 0)$ of `motherCurveBarrier` when $D_{\mathrm{leaf}}(0) = 0$. -/
theorem motherCurveBarrier_zero {steps : List FSBranchStep}
    (hpath : IsAdmissibleBranchPath steps)
    {D_leaf : EuclideanSpace ℂ (Fin 2) → ℝ} (hleaf0 : D_leaf 0 = 0) :
    motherCurveBarrier steps D_leaf 0 = 0 := by
  induction steps with
  | nil => exact hleaf0
  | cons s rest ih =>
    have hs := hpath s List.mem_cons_self
    have hchild0 := ih fun s' hs' ↦ hpath s' (List.mem_cons_of_mem s hs')
    have hk_pos : 0 < s.kExp := lt_of_lt_of_le zero_lt_one (hs.2.2.1.trans hs.2.2.2)
    have hl_pos : 0 < s.lExp := lt_of_lt_of_le zero_lt_one hs.2.2.1
    have hd_ne : 2 * s.halfDeg ≠ 0 := by have := hs.1; omega
    have hmid : (0 : ℝ) ^ (2 * s.halfDeg - 2 * s.slopeOneHalfDeg) *
        (0 : ℝ) ^ (2 * s.slopeOneHalfDeg) = 0 := by
      cases s.slopeOneHalfDeg <;> simp [zero_pow hd_ne]
    rw [motherCurveBarrier_cons, shearedBranchedPushforward_zero hk_pos hl_pos s.slope hchild0]
    simp [zero_pow hd_ne, hmid]

private lemma motherCurveSum_pos_of_ne_zero {steps : List FSBranchStep}
    (hpath : IsAdmissibleBranchPath steps)
    {D_leaf : EuclideanSpace ℂ (Fin 2) → ℝ} (hleaf : IsRegLogPSH D_leaf)
    (hpos : ∀ zw : EuclideanSpace ℂ (Fin 2), zw ≠ 0 →
      0 < motherCurveBarrier steps D_leaf zw)
    {w : EuclideanSpace ℂ (Fin 3)} (hw : w ≠ 0) :
    0 < ‖w.ofLp 0‖ + ‖w.ofLp 0‖ ^ 2 + motherCurveBarrier steps D_leaf (euclideanTail w) := by
  by_cases hxi : w.ofLp 0 = 0
  · have htail_ne : euclideanTail w ≠ 0 := fun ht0 ↦ hw <| by
      ext j; refine Fin.cases hxi (fun i ↦ congrArg (fun u ↦ u.ofLp i) ht0) j
    simpa [hxi] using hpos (euclideanTail w) htail_ne
  · have hxi_pos : 0 < ‖w.ofLp 0‖ := norm_pos_iff.mpr hxi
    have hH_nn := (isRegLogPSH_motherCurveBarrier hpath hleaf).nonneg (euclideanTail w)
    positivity

/-- **Unconditional Continuity of `motherCurveWeight` on $\mathbb{C}^3 \setminus \{0\}$**:
whenever `steps` satisfies `IsAdmissibleBranchPath` and $D_{\mathrm{leaf}}$ satisfies
`Complex.IsRegLogPSH` with `0 < motherCurveBarrier steps D_leaf zw` for all `zw ≠ 0`,
`motherCurveWeight steps D_leaf` is continuous on $\{w \in \mathbb{C}^3 \mid w \ne 0\}$. -/
theorem continuousOn_motherCurveWeight {steps : List FSBranchStep}
    (hpath : IsAdmissibleBranchPath steps)
    {D_leaf : EuclideanSpace ℂ (Fin 2) → ℝ} (hleaf : IsRegLogPSH D_leaf)
    (hpos : ∀ zw : EuclideanSpace ℂ (Fin 2), zw ≠ 0 →
      0 < motherCurveBarrier steps D_leaf zw) :
    ContinuousOn (motherCurveWeight steps D_leaf)
      {w : EuclideanSpace ℂ (Fin 3) | w ≠ 0} := by
  let p_tail : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (ContinuousLinearMap.snd ℂ ℂ (EuclideanSpace ℂ (Fin 2))).comp
      (normalSplitCLE 2).toContinuousLinearMap
  have hc0 : Continuous (fun w : EuclideanSpace ℂ (Fin 3) ↦ ‖w.ofLp 0‖) :=
    ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 3)).continuous).norm
  have hcH : Continuous (fun w : EuclideanSpace ℂ (Fin 3) ↦
      motherCurveBarrier steps D_leaf (euclideanTail w)) :=
    (isRegLogPSH_motherCurveBarrier hpath hleaf).continuous.comp p_tail.continuous
  exact ((hc0.add (hc0.pow 2)).add hcH).continuousOn.log fun w hw ↦
    (motherCurveSum_pos_of_ne_zero hpath hleaf hpos hw).ne'

/-- **Unconditional Plurisubharmonicity of `motherCurveWeight` on $\mathbb{C}^3 \setminus \{0\}$**:
whenever `steps` satisfies `IsAdmissibleBranchPath` and $D_{\mathrm{leaf}}$ satisfies
`Complex.IsRegLogPSH` with `0 < motherCurveBarrier steps D_leaf zw` for all `zw ≠ 0`, the weight
$\rho(\xi, z, w) = \log(\|\xi\| + \|\xi\|^2 + H(z, w))$ is plurisubharmonic on
$\{w \in \mathbb{C}^3 \mid w \ne 0\}$ (in particular on every bumped domain $\Omega_0^{**}$ with
$0 \in \partial\Omega_0^{**}$). -/
theorem isPlurisubharmonicOn_motherCurveWeight {steps : List FSBranchStep}
    (hpath : IsAdmissibleBranchPath steps)
    {D_leaf : EuclideanSpace ℂ (Fin 2) → ℝ} (hleaf : IsRegLogPSH D_leaf)
    (hpos : ∀ zw : EuclideanSpace ℂ (Fin 2), zw ≠ 0 →
      0 < motherCurveBarrier steps D_leaf zw) :
    IsPlurisubharmonicOn (fun w ↦ (motherCurveWeight steps D_leaf w : EReal))
      {w : EuclideanSpace ℂ (Fin 3) | w ≠ 0} := by
  let p0 : EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) 0
  let p_tail : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (ContinuousLinearMap.snd ℂ ℂ (EuclideanSpace ℂ (Fin 2))).comp
      (normalSplitCLE 2).toContinuousLinearMap
  have h1 : IsRegLogPSH (fun w : EuclideanSpace ℂ (Fin 3) ↦ ‖w.ofLp 0‖) :=
    (isRegLogPSH_norm_pow_comp p0.differentiable 1).congr fun w ↦ by rw [pow_one]; rfl
  have htot := (h1.add (isRegLogPSH_norm_pow_comp p0.differentiable 2)).add
    ((isRegLogPSH_motherCurveBarrier hpath hleaf).comp_continuousLinearMap p_tail)
  exact htot.plurisubharmonicOn_log_of_pos fun w hw ↦
    motherCurveSum_pos_of_ne_zero hpath hleaf hpos hw

end MotherCurvePlurisubharmonicity

/-! ### Resolution-Tree Boundary Bumping, Unit-Ball Realization, and Sharpness Obstructions -/

section FornaessStensonesTreeBumping

/-- Sharpness counterexample in $\mathbb{C}^3$: the Levi-flat half-space
$\{z \in \mathbb{C}^3 \mid \mathrm{Re}(z_0) < 0\}$ fails the finite D'Angelo $1$-type hypothesis
`Complex.HasDAngeloOneTypeAtMost _ 0 (2 * L)` for every $L : \mathbb{N}$. -/
theorem not_hasDAngeloOneTypeAtMost_leviFlatHalfSpace_fin3 (L : ℕ) :
    ¬ HasDAngeloOneTypeAtMost
        {z : EuclideanSpace ℂ (Fin 3) | (z.ofLp 0).re < 0} 0 (2 * (L : ℝ)) :=
  not_hasDAngeloOneTypeAtMost_leviFlatHalfSpace 1 (2 * (L : ℝ))

/-- Local resolution-tree boundary bumpability of a domain $\Omega \subseteq \mathbb{C}^3$ at a
boundary point $p \in \partial\Omega$ with type parameter $L$: asserts the existence of local
biholomorphic coordinates $(\Phi_{\mathrm{hol}}, \Psi_{\mathrm{hol}})$ on open neighborhoods
$U \ni p$ and $V \ni 0$ with $\Phi_{\mathrm{hol}}(p) = 0$, nested boundary-pinned pseudoconvex
bumped domains $\Omega_p^{**} \subseteq \Omega_p^*$ (`IsBoundaryBumpingAt Ω p U Ω_half` and
`IsBoundaryBumpingAt Ω p U Ω_star`) with comparable boundary distances on $\partial\Omega \cap U$,
an admissible resolution tree `T : FSResolutionTree` (`IsAdmissibleResolutionTree L 1 1 T`) with
`T.barrierEval` strictly positive away from $0$, and constants $c_1, c_2 > 0$ such that
$\mathrm{Re}((\Phi_{\mathrm{hol}}\,z)_0) \le c_2 \cdot
\mathcal{D}_T(\mathrm{tail}(\Phi_{\mathrm{hol}}\,z))$ on $\overline{\Omega_p^*} \cap U$ and
$c_1 \cdot \mathcal{D}_T(\mathrm{tail}(\Phi_{\mathrm{hol}}\,q)) \le
\mathrm{dist}(q, \partial\Omega_p^*)$ on $\partial\Omega \cap U$. -/
@[expose] def IsTreeBumpableAt (Ω : Set (EuclideanSpace ℂ (Fin 3)))
    (p : EuclideanSpace ℂ (Fin 3)) (L : ℕ) : Prop :=
  ∃ (U V Ω_half Ω_star : Set (EuclideanSpace ℂ (Fin 3)))
    (Φ_hol Ψ_hol : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (T : FSResolutionTree) (c₁ c₂ : ℝ),
    IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧ AnalyticOnNhd ℂ Φ_hol U ∧ AnalyticOnNhd ℂ Ψ_hol V ∧
    Φ_hol p = 0 ∧ BijOn Φ_hol U V ∧ (∀ z ∈ U, Ψ_hol (Φ_hol z) = z) ∧
    (∀ w ∈ V, Φ_hol (Ψ_hol w) = w) ∧ IsBoundaryBumpingAt Ω p U Ω_half ∧
    IsBoundaryBumpingAt Ω p U Ω_star ∧ Ω_half ⊆ Ω_star ∧
    IsComparableOn (frontier Ω ∩ U) (fun q ↦ infDist q (frontier Ω_half))
      (fun q ↦ infDist q (frontier Ω_star)) ∧
    IsAdmissibleResolutionTree L 1 1 T ∧
    (∀ zw : EuclideanSpace ℂ (Fin 2), zw ≠ 0 → 0 < T.barrierEval zw) ∧ 0 < c₁ ∧ 0 < c₂ ∧
    (∀ z ∈ closure Ω_star ∩ U,
      ((Φ_hol z).ofLp 0).re ≤ c₂ * T.barrierEval (euclideanTail (Φ_hol z))) ∧
    ∀ q ∈ frontier Ω ∩ U,
      c₁ * T.barrierEval (euclideanTail (Φ_hol q)) ≤ infDist q (frontier Ω_star)

/-- Explicit unfolding of `IsTreeBumpableAt`. -/
lemma isTreeBumpableAt_def (Ω : Set (EuclideanSpace ℂ (Fin 3)))
    (p : EuclideanSpace ℂ (Fin 3)) (L : ℕ) :
    IsTreeBumpableAt Ω p L =
      ∃ (U V Ω_half Ω_star : Set (EuclideanSpace ℂ (Fin 3)))
        (Φ_hol Ψ_hol : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3))
        (T : FSResolutionTree) (c₁ c₂ : ℝ),
        IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧ AnalyticOnNhd ℂ Φ_hol U ∧ AnalyticOnNhd ℂ Ψ_hol V ∧
        Φ_hol p = 0 ∧ BijOn Φ_hol U V ∧ (∀ z ∈ U, Ψ_hol (Φ_hol z) = z) ∧
        (∀ w ∈ V, Φ_hol (Ψ_hol w) = w) ∧ IsBoundaryBumpingAt Ω p U Ω_half ∧
        IsBoundaryBumpingAt Ω p U Ω_star ∧ Ω_half ⊆ Ω_star ∧
        IsComparableOn (frontier Ω ∩ U) (fun q ↦ infDist q (frontier Ω_half))
          (fun q ↦ infDist q (frontier Ω_star)) ∧
        IsAdmissibleResolutionTree L 1 1 T ∧
        (∀ zw : EuclideanSpace ℂ (Fin 2), zw ≠ 0 → 0 < T.barrierEval zw) ∧ 0 < c₁ ∧ 0 < c₂ ∧
        (∀ z ∈ closure Ω_star ∩ U,
          ((Φ_hol z).ofLp 0).re ≤ c₂ * T.barrierEval (euclideanTail (Φ_hol z))) ∧
        ∀ q ∈ frontier Ω ∩ U,
          c₁ * T.barrierEval (euclideanTail (Φ_hol q)) ≤ infDist q (frontier Ω_star) := rfl

/-- Characterization of `IsTreeBumpableAt`. -/
@[grind =]
lemma isTreeBumpableAt_iff {Ω : Set (EuclideanSpace ℂ (Fin 3))}
    {p : EuclideanSpace ℂ (Fin 3)} {L : ℕ} :
    IsTreeBumpableAt Ω p L ↔
      ∃ (U V Ω_half Ω_star : Set (EuclideanSpace ℂ (Fin 3)))
        (Φ_hol Ψ_hol : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3))
        (T : FSResolutionTree) (c₁ c₂ : ℝ),
        IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧ AnalyticOnNhd ℂ Φ_hol U ∧ AnalyticOnNhd ℂ Ψ_hol V ∧
        Φ_hol p = 0 ∧ BijOn Φ_hol U V ∧ (∀ z ∈ U, Ψ_hol (Φ_hol z) = z) ∧
        (∀ w ∈ V, Φ_hol (Ψ_hol w) = w) ∧ IsBoundaryBumpingAt Ω p U Ω_half ∧
        IsBoundaryBumpingAt Ω p U Ω_star ∧ Ω_half ⊆ Ω_star ∧
        IsComparableOn (frontier Ω ∩ U) (fun q ↦ infDist q (frontier Ω_half))
          (fun q ↦ infDist q (frontier Ω_star)) ∧
        IsAdmissibleResolutionTree L 1 1 T ∧
        (∀ zw : EuclideanSpace ℂ (Fin 2), zw ≠ 0 → 0 < T.barrierEval zw) ∧ 0 < c₁ ∧ 0 < c₂ ∧
        (∀ z ∈ closure Ω_star ∩ U,
          ((Φ_hol z).ofLp 0).re ≤ c₂ * T.barrierEval (euclideanTail (Φ_hol z))) ∧
        ∀ q ∈ frontier Ω ∩ U,
          c₁ * T.barrierEval (euclideanTail (Φ_hol q)) ≤ infDist q (frontier Ω_star) := Iff.rfl

/-- Every boundary point satisfying `IsTreeBumpableAt Ω p L` is locally pseudoconvexly
bumpable (`Complex.IsLocallyBumpableAt Ω p`). -/
theorem IsTreeBumpableAt.isLocallyBumpableAt {Ω : Set (EuclideanSpace ℂ (Fin 3))}
    {p : EuclideanSpace ℂ (Fin 3)} {L : ℕ} (h : IsTreeBumpableAt Ω p L) :
    IsLocallyBumpableAt Ω p := by
  obtain ⟨U, _, _, Ω_star, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hB_star, _⟩ := h
  exact isLocallyBumpableAt_iff.mpr ⟨U, Ω_star, hB_star⟩

/-- Every boundary point satisfying `IsTreeBumpableAt Ω p L` admits a local tree support
function $\Phi_{T, A} \circ \Phi_{\mathrm{hol}}$ whose zero locus on $\overline{\Omega_p^*} \cap U$
is $\{p\}$. -/
theorem IsTreeBumpableAt.exists_isolated_treeSupportFn {Ω : Set (EuclideanSpace ℂ (Fin 3))}
    {p : EuclideanSpace ℂ (Fin 3)} {L : ℕ} (h : IsTreeBumpableAt Ω p L) :
    ∃ (U Ω_star : Set (EuclideanSpace ℂ (Fin 3)))
      (Φ_hol : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3))
      (T : FSResolutionTree) (A : ℝ),
      IsBoundaryBumpingAt Ω p U Ω_star ∧ AnalyticOnNhd ℂ Φ_hol U ∧ Φ_hol p = 0 ∧
      IsAdmissibleResolutionTree L 1 1 T ∧ 0 < A ∧
      {z ∈ closure Ω_star ∩ U | treeSupportFn T A (Φ_hol z) = 0} = {p} := by
  obtain ⟨U, _, _, Ω_star, Φ_hol, _, T, _, c₂, _, hpU, _, _, hΦ, _, hp0, hbij, _, _, _, hB_star,
    _, _, hT, hT_pos, _, hc₂, hre, _⟩ := h
  refine ⟨U, Ω_star, Φ_hol, T, c₂ + 1, hB_star, hΦ, hp0, hT, by linarith, ?_⟩
  have hp_cl : p ∈ closure Ω_star :=
    frontier_subset_closure (isBoundaryBumpingAt_iff.mp hB_star).2.2.2.2.1
  ext z; simp only [mem_ofPred_eq, mem_singleton_iff]
  refine ⟨fun ⟨hz, h0⟩ ↦
      (treeSupportFn_eq_zero_iff_of_re_le hT.barrierEval_zero hT.barrierEval_nonneg hT_pos
        inter_subset_right hpU hp0 hbij.injOn (by linarith) hre hz).mp h0,
    fun hzp ↦ ?_⟩
  subst hzp
  exact ⟨⟨hp_cl, hpU⟩, (treeSupportFn_eq_zero_iff_of_re_le hT.barrierEval_zero hT.barrierEval_nonneg
    hT_pos inter_subset_right hpU hp0 hbij.injOn (by linarith) hre ⟨hp_cl, hpU⟩).mpr rfl⟩

private lemma infDist_sphere_eq_sub_of_le {c q : EuclideanSpace ℂ (Fin 3)} {R : ℝ}
    (hR : 0 < R) (hq : ‖q - c‖ ≤ R) :
    infDist q (sphere c R) = R - ‖q - c‖ := by
  let e₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hne : (sphere c R).Nonempty := ⟨c + (R : ℂ) • e₀, by
    simp [norm_smul, Real.norm_of_nonneg hR.le, he₀]⟩
  refine le_antisymm ?_ ?_
  · by_cases hqc : q = c
    · subst hqc
      simpa [dist_eq_norm, norm_smul, Real.norm_of_nonneg hR.le, he₀] using
        infDist_le_dist_of_mem (x := q) (y := q + (R : ℂ) • e₀)
          (by simp [norm_smul, Real.norm_of_nonneg hR.le, he₀])
    · have hpos : 0 < ‖q - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqc)
      let x : EuclideanSpace ℂ (Fin 3) := c + ((R / ‖q - c‖ : ℝ) : ℂ) • (q - c)
      have hx : x ∈ sphere c R := by
        simp [x, norm_smul, Complex.norm_real, abs_of_pos hR, div_mul_cancel₀ _ hpos.ne']
      have hsub : q - x = ((1 - R / ‖q - c‖ : ℝ) : ℂ) • (q - c) := by
        dsimp only [x]; rw [Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul]; abel
      have hdist : dist q x = R - ‖q - c‖ := by
        rw [dist_eq_norm, hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr ((one_le_div hpos).mpr hq)), neg_sub, sub_mul,
          div_mul_cancel₀ _ hpos.ne', one_mul]
      exact (infDist_le_dist_of_mem hx).trans_eq hdist
  · rw [le_infDist hne]; intro x hx; rw [mem_sphere, dist_eq_norm] at hx
    have htri : ‖x - c‖ ≤ ‖x - q‖ + ‖q - c‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - q) (q - c)
    rw [dist_comm, dist_eq_norm]; linarith

private lemma unitBall_tangentBall_props {p : EuclideanSpace ℂ (Fin 3)}
    (hp : p ∈ frontier (ball (0 : EuclideanSpace ℂ (Fin 3)) 1))
    (b : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3))) (hb0 : b 0 = p)
    {R : ℝ} (hR1 : 1 < R) :
    let c : EuclideanSpace ℂ (Fin 3) := ((1 - R : ℝ) : ℂ) • p
    let Φ_hol : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3) := fun z ↦ b.repr (z - p)
    IsBoundaryBumpingAt (ball (0 : EuclideanSpace ℂ (Fin 3)) 1) p univ (ball c R) ∧
      (∀ z ∈ closure (ball c R), ((Φ_hol z).ofLp 0).re ≤ 0) ∧
      (∀ q ∈ frontier (ball (0 : EuclideanSpace ℂ (Fin 3)) 1),
        ((R - 1) / (2 * R)) * ‖Φ_hol q‖ ^ 2 ≤ infDist q (frontier (ball c R)) ∧
          infDist q (frontier (ball c R)) ≤ ((R - 1) / R) * ‖Φ_hol q‖ ^ 2) := by
  intro c Φ_hol
  have hR_pos : 0 < R := by linarith
  let e₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
  have hrepr_p : b.repr p = e₀ := by rw [← hb0]; ext i; simp [e₀]
  have hpyth (s : ℝ) (z : EuclideanSpace ℂ (Fin 3)) :
      ‖z - ((1 - s : ℝ) : ℂ) • p‖ ^ 2 - s ^ 2 = 2 * s * ((Φ_hol z).ofLp 0).re + ‖Φ_hol z‖ ^ 2 := by
    have h1 : z - ((1 - s : ℝ) : ℂ) • p = (z - p) + (s : ℂ) • p := by
      rw [Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul]; abel
    have hzc : b.repr (z - ((1 - s : ℝ) : ℂ) • p) = Φ_hol z + (s : ℂ) • e₀ := by
      rw [h1, map_add, map_smul, hrepr_p]
    rw [← b.repr.norm_map (z - ((1 - s : ℝ) : ℂ) • p), hzc, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    have h0 : ‖(Φ_hol z + (s : ℂ) • e₀).ofLp 0‖ ^ 2 =
        (((Φ_hol z).ofLp 0).re + s) ^ 2 + ((Φ_hol z).ofLp 0).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [e₀, sq]
    have h0' : ‖(Φ_hol z).ofLp 0‖ ^ 2 =
        ((Φ_hol z).ofLp 0).re ^ 2 + ((Φ_hol z).ofLp 0).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    simp only [e₀, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, Fin.isValue,
      show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, smul_zero,
      add_zero] at h0 ⊢
    linarith
  have hcomb (z : EuclideanSpace ℂ (Fin 3)) :
      ‖z - c‖ ^ 2 - R ^ 2 = R * (‖z‖ ^ 2 - 1) - (R - 1) * ‖Φ_hol z‖ ^ 2 := by
    have hz1 : ‖z‖ ^ 2 - 1 = 2 * ((Φ_hol z).ofLp 0).re + ‖Φ_hol z‖ ^ 2 := by simpa using hpyth 1 z
    linarith [hpyth R z, congrArg (R * ·) hz1]
  have hp_fr : p ∈ frontier (ball c R) := by
    rw [frontier_ball c hR_pos.ne', mem_sphere, dist_eq_norm]
    have h0 : ‖p - c‖ ^ 2 - R ^ 2 = 0 := by rw [hpyth R p]; simp [Φ_hol]
    nlinarith [norm_nonneg (p - c)]
  refine ⟨⟨hp, isOpen_univ, mem_univ p, isPseudoconvex_ball_euclideanSpace c hR_pos, hp_fr, ?_⟩,
    fun z hz ↦ ?_, fun q hq ↦ ?_⟩
  · rintro z ⟨⟨hz_cl, hzp⟩, _⟩
    rw [closure_ball (0 : EuclideanSpace ℂ (Fin 3)) one_ne_zero, mem_closedBall_zero_iff] at hz_cl
    have hz1 : ‖z‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg z)).mpr hz_cl
    have hΦ_pos : 0 < ‖Φ_hol z‖ ^ 2 := by
      rw [b.repr.norm_map]; exact sq_pos_of_pos (norm_sub_pos_iff.mpr hzp)
    have hneg : ‖z - c‖ ^ 2 - R ^ 2 < 0 := by rw [hcomb z]; nlinarith
    rw [mem_ball, dist_eq_norm]; nlinarith [norm_nonneg (z - c)]
  · rw [closure_ball c hR_pos.ne', mem_closedBall, dist_eq_norm] at hz
    have hle : ‖z - c‖ ^ 2 - R ^ 2 ≤ 0 := by nlinarith [norm_nonneg (z - c)]
    nlinarith [hpyth R z, sq_nonneg ‖Φ_hol z‖]
  · rw [frontier_ball (0 : EuclideanSpace ℂ (Fin 3)) one_ne_zero, mem_sphere_zero_iff_norm] at hq
    have hdiff : R ^ 2 - ‖q - c‖ ^ 2 = (R - 1) * ‖Φ_hol q‖ ^ 2 := by
      have := hcomb q; rw [hq, one_pow, sub_self, mul_zero, zero_sub] at this; linarith
    have hqc_le : ‖q - c‖ ≤ R := by
      have hnn : 0 ≤ R ^ 2 - ‖q - c‖ ^ 2 := by rw [hdiff]; positivity
      nlinarith [norm_nonneg (q - c)]
    rw [frontier_ball c hR_pos.ne', infDist_sphere_eq_sub_of_le hR_pos hqc_le]
    have hsub_nn : 0 ≤ R - ‖q - c‖ := sub_nonneg.mpr hqc_le
    have hfac : (R + ‖q - c‖) * (R - ‖q - c‖) = (R - 1) * ‖Φ_hol q‖ ^ 2 := by linarith [hdiff]
    refine ⟨le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * R),
      le_of_mul_le_mul_left ?_ hR_pos⟩
    · have h1 : (2 * R) * (((R - 1) / (2 * R)) * ‖Φ_hol q‖ ^ 2) =
          (R + ‖q - c‖) * (R - ‖q - c‖) := by rw [hfac]; field_simp [hR_pos.ne']
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : R + ‖q - c‖ ≤ 2 * R) hsub_nn]
    · have h2 : R * (((R - 1) / R) * ‖Φ_hol q‖ ^ 2) =
          (R + ‖q - c‖) * (R - ‖q - c‖) := by rw [hfac]; field_simp [hR_pos.ne']
      nlinarith [mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (a := R)
        (norm_nonneg (q - c))) hsub_nn]

/-- **Unconditional Unit-Ball Realization of `IsTreeBumpableAt` in $\mathbb{C}^3$**: for every
$L \ge 1$ and every boundary point $p \in \partial B(0, 1)$ of the Euclidean unit ball in
$\mathbb{C}^3$, `IsTreeBumpableAt (ball 0 1) p L` holds via nested tangent balls
$B(-\frac{1}{3}p, \frac{4}{3}) \subseteq B(-p, 2)$, a unitary affine frame centered at $p$, and the
depth-$0$ radial resolution tree `.radialLeaf 1 0`. -/
theorem isTreeBumpableAt_unitBall {L : ℕ} (hL : 1 ≤ L)
    {p : EuclideanSpace ℂ (Fin 3)} (hp : p ∈ frontier (ball (0 : EuclideanSpace ℂ (Fin 3)) 1)) :
    IsTreeBumpableAt (ball (0 : EuclideanSpace ℂ (Fin 3)) 1) p L := by
  have hp_norm : ‖p‖ = 1 := by
    rwa [frontier_ball (0 : EuclideanSpace ℂ (Fin 3)) one_ne_zero, mem_sphere_zero_iff_norm] at hp
  have hortho : Orthonormal ℂ (({0} : Set (Fin 3)).domRestrict (fun _ ↦ p)) := by
    rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hsub : (⟨i, hi⟩ : ({0} : Set (Fin 3))) = ⟨j, hj⟩ :=
      Subtype.ext ((mem_singleton_iff.mp hi).trans (mem_singleton_iff.mp hj).symm)
    simp [hsub, inner_self_eq_norm_sq_to_K, hp_norm]
  obtain ⟨b, hb⟩ := hortho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b 0 = p := hb 0 (mem_singleton 0)
  obtain ⟨hB_half, _, hdist_half⟩ := unitBall_tangentBall_props hp b hb0 (R := 4 / 3) (by norm_num)
  obtain ⟨hB_star, hre_star, hdist_star⟩ :=
    unitBall_tangentBall_props hp b hb0 (R := 2) (by norm_num)
  let c_half : EuclideanSpace ℂ (Fin 3) := ((1 - (4 / 3 : ℝ) : ℝ) : ℂ) • p
  let c_star : EuclideanSpace ℂ (Fin 3) := ((1 - (2 : ℝ) : ℝ) : ℂ) • p
  let Φ_hol : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3) := fun z ↦ b.repr (z - p)
  let Ψ_hol : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3) := fun w ↦ b.repr.symm w + p
  have hΦ_an : AnalyticOnNhd ℂ Φ_hol univ := fun z _ ↦
    b.repr.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt (z - p) |>.comp_of_eq
      (analyticAt_id.sub analyticAt_const) rfl
  have hΨ_an : AnalyticOnNhd ℂ Ψ_hol univ := fun w _ ↦
    (b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt w).add analyticAt_const
  have hleft : Function.LeftInverse Ψ_hol Φ_hol := fun z ↦ by simp [Φ_hol, Ψ_hol]
  have hright : Function.RightInverse Ψ_hol Φ_hol := fun w ↦ by simp [Φ_hol, Ψ_hol]
  have hsub_balls : ball c_half (4 / 3) ⊆ ball c_star 2 := fun z hz ↦ by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have hdiff : z - c_star = (z - c_half) + ((2 / 3 : ℝ) : ℂ) • p := by
      dsimp only [c_half, c_star]
      rw [← sub_add_sub_cancel z (((1 - 4 / 3 : ℝ) : ℂ) • p) (((1 - 2 : ℝ) : ℂ) • p)]
      congr 1; rw [← sub_smul]; congr 1; push_cast; ring
    have hcc : ‖((2 / 3 : ℝ) : ℂ) • p‖ = 2 / 3 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), hp_norm, mul_one]
    have hle : ‖z - c_star‖ ≤ ‖z - c_half‖ + ‖((2 / 3 : ℝ) : ℂ) • p‖ := hdiff ▸ norm_add_le _ _
    linarith
  refine ⟨univ, univ, ball c_half (4 / 3), ball c_star 2, Φ_hol, Ψ_hol, .radialLeaf 1 0, 1 / 4, 1,
    isOpen_univ, mem_univ p, isOpen_univ, mem_univ 0, hΦ_an, hΨ_an, by simp [Φ_hol],
    Set.bijOn_univ.mpr ⟨hleft.injective, hright.surjective⟩,
    fun z _ ↦ hleft z, fun w _ ↦ hright w, hB_half, hB_star, hsub_balls, ?_,
    isAdmissibleResolutionTree_radialLeaf_stdQuad hL le_rfl,
    fun zw hzw ↦ by simp [FSResolutionTree.barrierEval_radialLeaf, norm_pos_iff.mpr hzw],
    by norm_num, zero_lt_one, fun z ⟨hz_cl, _⟩ ↦ ?_, fun q ⟨hq_fr, _⟩ ↦ ?_⟩
  · refine isComparableOn_iff.mpr ⟨1 / 4, 1, by norm_num, zero_lt_one, fun q ⟨hq, _⟩ ↦ ?_⟩
    obtain ⟨hlo_h, hhi_h⟩ := hdist_half q hq; obtain ⟨hlo_s, hhi_s⟩ := hdist_star q hq
    dsimp only [c_half, c_star, Φ_hol] at hlo_h hhi_h hlo_s hhi_s ⊢
    exact ⟨by linarith, by linarith⟩
  · linarith [hre_star z hz_cl, show 0 ≤ (FSResolutionTree.radialLeaf 1 0).barrierEval
      (euclideanTail (Φ_hol z)) by simp [FSResolutionTree.barrierEval_radialLeaf]]
  · obtain ⟨hlo_s, _⟩ := hdist_star q hq_fr
    have := norm_sq_eq_norm_zero_sq_add_norm_euclideanTail_sq (Φ_hol q)
    simp only [FSResolutionTree.barrierEval_radialLeaf, mul_zero, pow_zero, one_mul, Nat.sub_zero,
      mul_one]
    dsimp only [c_star, Φ_hol] at hlo_s ⊢; nlinarith [sq_nonneg ‖(Φ_hol q).ofLp 0‖]

/-- Sharpness obstruction (Kontinuitätssatz): the exterior of the closed unit ball
$(\overline{B}(0, 1))^c \subseteq \mathbb{C}^3$ fails `IsTreeBumpableAt` at $e_0$ for every
$L : \mathbb{N}$. -/
theorem not_isTreeBumpableAt_compl_closedBall (L : ℕ) :
    ¬ IsTreeBumpableAt ((closedBall (0 : EuclideanSpace ℂ (Fin 3)) 1)ᶜ)
        (EuclideanSpace.single 0 1) L :=
  fun h ↦ not_isLocallyBumpableAt_compl_closedBall 1 h.isLocallyBumpableAt

end FornaessStensonesTreeBumping

end PaperLib.Analysis.SeveralComplexVariablesDbar
