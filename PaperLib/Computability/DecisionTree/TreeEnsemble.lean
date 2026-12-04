module

public import PaperLib.Computability.DecisionTree.ObliqueDecisionTree
public import Mathlib.Algebra.Order.Field.Basic

/-!
# Weighted Decision Tree Ensembles, Proximity Pseudo-Metrics, and Class Probabilities

This module formalizes weighted ensembles of multivariate (oblique) decision trees over general
semirings, rings, linearly ordered rings, and linearly ordered fields, building on
`PaperLib.Computability.DecisionTree.ObliqueDecisionTree`:

- Weighted decision tree ensembles (`TreeEnsemble`), weighted ensemble scores
  (`TreeEnsemble.ensembleScore`), binary thresholded ensemble predictions
  (`TreeEnsemble.predictEnsemble`) in $\{-1, 1\}$ with unit square and unit absolute value, and
  specialization to single-tree ensembles (`TreeEnsemble.predictEnsemble_unique`).
- Per-tree same-leaf indicators (`sameLeafIndicator`) with symmetry, $[0, 1]$ bounds, and the
  discrete per-tree triangle inequality (`one_sub_sameLeafIndicator_triangle`); normalized weighted
  ensemble proximity measures (`TreeEnsemble.proximityMeasure`) with symmetry, $[0, 1]$ bounds, and
  characterizations of proximity $1$ and $0$; and the complementary ensemble distance
  (`TreeEnsemble.ensembleDistance`) satisfying the pseudo-metric axioms including the triangle
  inequality (`TreeEnsemble.ensembleDistance_triangle`).
- Empirical leaf sample counts (`treeLeafSampleCount`), class-specific leaf sample counts
  (`treeLeafClassSampleCount`), per-tree leaf class ratios (`treeLeafClassRatio`), ensemble class
  probability estimates (`TreeEnsemble.ensembleClassProb`), and maximum binary class probability
  (`TreeEnsemble.maxClassProb`) with $[0, 1]$ bounds, binary probability conservation, and the
  $1/2 \le \max(p_{c_1}, p_{c_2}) \le 1$ envelope.
- Carrier nontriviality (`instNontrivialTreeEnsemble`) and an explicit unit-weight separation
  witness (`exists_proximityMeasure_eq_zero_and_one`).

## Main declarations

- `BinaryDecisionTree.TreeEnsemble`, `BinaryDecisionTree.TreeEnsemble.ensembleScore`,
  `BinaryDecisionTree.TreeEnsemble.predictEnsemble`,
  `BinaryDecisionTree.TreeEnsemble.predictEnsemble_unique`: weighted ensembles and predictions.
- `BinaryDecisionTree.sameLeafIndicator`, `BinaryDecisionTree.one_sub_sameLeafIndicator_triangle`,
  `BinaryDecisionTree.TreeEnsemble.proximityMeasure`,
  `BinaryDecisionTree.TreeEnsemble.ensembleDistance`,
  `BinaryDecisionTree.TreeEnsemble.ensembleDistance_triangle`: proximity and pseudo-metric API.
- `BinaryDecisionTree.treeLeafSampleCount`, `BinaryDecisionTree.treeLeafClassSampleCount`,
  `BinaryDecisionTree.treeLeafClassRatio`, `BinaryDecisionTree.TreeEnsemble.ensembleClassProb`,
  `BinaryDecisionTree.TreeEnsemble.maxClassProb`,
  `BinaryDecisionTree.TreeEnsemble.half_le_maxClassProb`: leaf class probabilities and bounds.
- `BinaryDecisionTree.instNontrivialTreeEnsemble`,
  `BinaryDecisionTree.exists_proximityMeasure_eq_zero_and_one`: nontriviality and active witness.
-/

@[expose] public section

namespace BinaryDecisionTree

/-- A weighted ensemble of oblique decision trees indexed by $E$, pairing each member $e \in E$
with an oblique decision tree $T_e$ over $(J, R)$ and a scalar weight $w_e \in R$. -/
@[ext]
structure TreeEnsemble (E J R : Type*) where
  /-- Component oblique decision tree $T_e$ indexed by $e \in E$. -/
  tree : E → ObliqueDecisionTree J R
  /-- Scalar ensemble weight $w_e \in R$ assigned to component tree $T_e$. -/
  treeWeight : E → R

namespace TreeEnsemble

section MkProjections

variable {E J R : Type*}

/-- Constructor projection for `TreeEnsemble.tree`. -/
@[simp]
lemma mk_tree (t : E → ObliqueDecisionTree J R) (w : E → R) : (TreeEnsemble.mk t w).tree = t := rfl

/-- Constructor projection for `TreeEnsemble.treeWeight`. -/
@[simp]
lemma mk_treeWeight (t : E → ObliqueDecisionTree J R) (w : E → R) :
    (TreeEnsemble.mk t w).treeWeight = w := rfl

end MkProjections

section EnsembleScore

variable {E J R : Type*} [Fintype E] [Fintype J] [Semiring R] [LinearOrder R]

/-- Weighted ensemble score $S_{\mathcal{E}}(x) = \sum_{e \in E} w_e F_{T_e}(x)$ at
$x : J \to R$. -/
def ensembleScore (TE : TreeEnsemble E J R) (x : J → R) : R :=
  ∑ e : E, TE.treeWeight e * (TE.tree e).predict x

/-- Definitional equality for `TreeEnsemble.ensembleScore`. -/
lemma ensembleScore_def (TE : TreeEnsemble E J R) :
    TE.ensembleScore = fun x ↦ ∑ e : E, TE.treeWeight e * (TE.tree e).predict x := rfl

/-- Unfolding formula for the weighted ensemble score $S_{\mathcal{E}}(x)$. -/
@[grind =]
lemma ensembleScore_apply (TE : TreeEnsemble E J R) (x : J → R) :
    TE.ensembleScore x = ∑ e : E, TE.treeWeight e * (TE.tree e).predict x := rfl

/-- For a singleton ensemble indexed by a `Unique` type $E$, the ensemble score reduces to the
single weighted tree prediction $w_{\mathrm{default}} F_{T_{\mathrm{default}}}(x)$. -/
lemma ensembleScore_unique [Unique E] (TE : TreeEnsemble E J R) (x : J → R) :
    TE.ensembleScore x = TE.treeWeight default * (TE.tree default).predict x := by
  rw [ensembleScore_apply, Fintype.sum_unique]

end EnsembleScore

section PredictEnsembleRing

variable {E J R : Type*} [Fintype E] [Fintype J] [Ring R] [LinearOrder R]

/-- Binary thresholded ensemble prediction $F_{\mathcal{E}}(x) \in \{-1, 1\} \subseteq R$,
returning $-1$ when $S_{\mathcal{E}}(x) \le 0$ and $1$ when $S_{\mathcal{E}}(x) > 0$. -/
def predictEnsemble (TE : TreeEnsemble E J R) (x : J → R) : R :=
  if TE.ensembleScore x ≤ 0 then -1 else 1

/-- Definitional equality for `TreeEnsemble.predictEnsemble`. -/
lemma predictEnsemble_def (TE : TreeEnsemble E J R) :
    TE.predictEnsemble = fun x ↦ if TE.ensembleScore x ≤ 0 then -1 else 1 := rfl

/-- Unfolding formula for binary thresholded ensemble prediction $F_{\mathcal{E}}(x)$. -/
@[grind =]
lemma predictEnsemble_apply (TE : TreeEnsemble E J R) (x : J → R) :
    TE.predictEnsemble x = if TE.ensembleScore x ≤ 0 then -1 else 1 := rfl

/-- When $S_{\mathcal{E}}(x) \le 0$, the binary ensemble prediction equals $-1$. -/
lemma predictEnsemble_of_score_le_zero (TE : TreeEnsemble E J R) {x : J → R}
    (h : TE.ensembleScore x ≤ 0) : TE.predictEnsemble x = -1 := by
  simp only [predictEnsemble_apply, h, ↓reduceIte]

/-- When $0 < S_{\mathcal{E}}(x)$, the binary ensemble prediction equals $1$. -/
lemma predictEnsemble_of_score_pos (TE : TreeEnsemble E J R) {x : J → R}
    (h : 0 < TE.ensembleScore x) : TE.predictEnsemble x = 1 := by
  simp only [predictEnsemble_apply, not_le.mpr h, ↓reduceIte]

/-- Every binary thresholded ensemble prediction $F_{\mathcal{E}}(x)$ equals $-1$ or $1$. -/
lemma predictEnsemble_eq_neg_one_or_one (TE : TreeEnsemble E J R) (x : J → R) :
    TE.predictEnsemble x = -1 ∨ TE.predictEnsemble x = 1 := by
  rw [predictEnsemble_apply]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The square of any binary thresholded ensemble prediction equals $1$. -/
@[simp]
lemma sq_predictEnsemble (TE : TreeEnsemble E J R) (x : J → R) :
    (TE.predictEnsemble x) ^ 2 = 1 := by
  rcases TE.predictEnsemble_eq_neg_one_or_one x with h | h <;> rw [h] <;> simp

/-- Multiplying any binary thresholded ensemble prediction by itself yields $1$. -/
@[simp]
lemma predictEnsemble_mul_self (TE : TreeEnsemble E J R) (x : J → R) :
    TE.predictEnsemble x * TE.predictEnsemble x = 1 := by
  rcases TE.predictEnsemble_eq_neg_one_or_one x with h | h <;> rw [h] <;> simp

end PredictEnsembleRing

section PredictEnsembleOrderedRing

variable {E J R : Type*} [Fintype E] [Fintype J] [Ring R] [LinearOrder R] [IsOrderedRing R]

/-- Over any linearly ordered ring $R$, $|F_{\mathcal{E}}(x)| = 1$. -/
@[simp]
lemma abs_predictEnsemble (TE : TreeEnsemble E J R) (x : J → R) : |TE.predictEnsemble x| = 1 := by
  rcases TE.predictEnsemble_eq_neg_one_or_one x with h | h <;> rw [h] <;> simp

/-- Single-tree specialization: when $E$ is `Unique`, $0 < w_{\mathrm{default}}$, and
$F_{T_{\mathrm{default}}}(x) \in \{-1, 1\}$, then
$F_{\mathcal{E}}(x) = F_{T_{\mathrm{default}}}(x)$. -/
theorem predictEnsemble_unique [Unique E] (TE : TreeEnsemble E J R) {x : J → R}
    (hw : 0 < TE.treeWeight default)
    (hpred : (TE.tree default).predict x = -1 ∨ (TE.tree default).predict x = 1) :
    TE.predictEnsemble x = (TE.tree default).predict x := by
  rcases hpred with h | h
  · have hscore : TE.ensembleScore x ≤ 0 := by
      rw [TE.ensembleScore_unique x, h, mul_neg_one]
      exact neg_nonpos.mpr hw.le
    rw [TE.predictEnsemble_of_score_le_zero hscore, h]
  · have hscore : 0 < TE.ensembleScore x := by
      rw [TE.ensembleScore_unique x, h, mul_one]
      exact hw
    rw [TE.predictEnsemble_of_score_pos hscore, h]

end PredictEnsembleOrderedRing

end TreeEnsemble

section SameLeafIndicator

variable {J R : Type*} [Fintype J] [Semiring R] [LinearOrder R]

/-- Per-tree same-leaf indicator $\mathbf{1}_{\ell_T(x) = \ell_T(y)} \in R$, taking the value $1$
when $T$ routes $x$ and $y$ to the same terminal leaf and $0$ otherwise. -/
def sameLeafIndicator (T : ObliqueDecisionTree J R) (x y : J → R) : R :=
  if T.routedLeaf x = T.routedLeaf y then 1 else 0

/-- Definitional equality for `sameLeafIndicator`. -/
lemma sameLeafIndicator_def (T : ObliqueDecisionTree J R) :
    sameLeafIndicator T = fun x y ↦ if T.routedLeaf x = T.routedLeaf y then 1 else 0 := rfl

/-- Unfolding formula for $\mathbf{1}_{\ell_T(x) = \ell_T(y)}$. -/
@[grind =]
lemma sameLeafIndicator_apply (T : ObliqueDecisionTree J R) (x y : J → R) :
    sameLeafIndicator T x y = if T.routedLeaf x = T.routedLeaf y then 1 else 0 := rfl

/-- Every feature vector shares a terminal leaf with itself:
$\mathbf{1}_{\ell_T(x) = \ell_T(x)} = 1$. -/
@[simp]
lemma sameLeafIndicator_self (T : ObliqueDecisionTree J R) (x : J → R) :
    sameLeafIndicator T x x = 1 := by
  simp only [sameLeafIndicator_apply, ↓reduceIte]

/-- The per-tree same-leaf indicator is symmetric in $x$ and $y$. -/
lemma sameLeafIndicator_comm (T : ObliqueDecisionTree J R) (x y : J → R) :
    sameLeafIndicator T x y = sameLeafIndicator T y x := by
  simp only [sameLeafIndicator_apply, eq_comm]

/-- When $\ell_T(x) = \ell_T(y)$, the same-leaf indicator equals $1$. -/
lemma sameLeafIndicator_of_eq (T : ObliqueDecisionTree J R) {x y : J → R}
    (h : T.routedLeaf x = T.routedLeaf y) : sameLeafIndicator T x y = 1 := by
  simp only [sameLeafIndicator_apply, h, ↓reduceIte]

/-- When $\ell_T(x) \ne \ell_T(y)$, the same-leaf indicator equals $0$. -/
lemma sameLeafIndicator_of_ne (T : ObliqueDecisionTree J R) {x y : J → R}
    (h : T.routedLeaf x ≠ T.routedLeaf y) : sameLeafIndicator T x y = 0 := by
  simp only [sameLeafIndicator_apply, h, ↓reduceIte]

/-- Over a nontrivial semiring $R$, $\mathbf{1}_{\ell_T(x) = \ell_T(y)} = 1$ iff
$\ell_T(x) = \ell_T(y)$. -/
@[simp]
lemma sameLeafIndicator_eq_one_iff [Nontrivial R] (T : ObliqueDecisionTree J R) (x y : J → R) :
    sameLeafIndicator T x y = 1 ↔ T.routedLeaf x = T.routedLeaf y := by
  rw [sameLeafIndicator_apply]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

/-- Over a nontrivial semiring $R$, $\mathbf{1}_{\ell_T(x) = \ell_T(y)} = 0$ iff
$\ell_T(x) \ne \ell_T(y)$. -/
@[simp]
lemma sameLeafIndicator_eq_zero_iff [Nontrivial R] (T : ObliqueDecisionTree J R) (x y : J → R) :
    sameLeafIndicator T x y = 0 ↔ T.routedLeaf x ≠ T.routedLeaf y := by
  rw [sameLeafIndicator_apply]
  split_ifs with h
  · exact iff_of_false one_ne_zero (not_not.mpr h)
  · exact iff_of_true rfl h

/-- Over a linearly ordered semiring $R$, $0 \le \mathbf{1}_{\ell_T(x) = \ell_T(y)}$. -/
lemma sameLeafIndicator_nonneg [IsOrderedRing R] (T : ObliqueDecisionTree J R) (x y : J → R) :
    0 ≤ sameLeafIndicator T x y := by
  rw [sameLeafIndicator_apply]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

/-- Over a linearly ordered semiring $R$, $\mathbf{1}_{\ell_T(x) = \ell_T(y)} \le 1$. -/
lemma sameLeafIndicator_le_one [IsOrderedRing R] (T : ObliqueDecisionTree J R) (x y : J → R) :
    sameLeafIndicator T x y ≤ 1 := by
  rw [sameLeafIndicator_apply]
  split_ifs
  · exact le_rfl
  · exact zero_le_one

end SameLeafIndicator

section SameLeafTriangle

variable {J R : Type*} [Fintype J] [Ring R] [LinearOrder R] [IsOrderedRing R]

/-- Per-tree discrete triangle inequality for $1 - \mathbf{1}_{\ell_T(x) = \ell_T(y)}$ over any
linearly ordered ring $R$. -/
lemma one_sub_sameLeafIndicator_triangle (T : ObliqueDecisionTree J R) (x y z : J → R) :
    (1 - sameLeafIndicator T x z) ≤
      (1 - sameLeafIndicator T x y) + (1 - sameLeafIndicator T y z) := by
  by_cases hxz : T.routedLeaf x = T.routedLeaf z
  · rw [sameLeafIndicator_of_eq T hxz, sub_self]
    exact add_nonneg (sub_nonneg.mpr (sameLeafIndicator_le_one T x y))
      (sub_nonneg.mpr (sameLeafIndicator_le_one T y z))
  · rw [sameLeafIndicator_of_ne T hxz, sub_zero]
    by_cases hxy : T.routedLeaf x = T.routedLeaf y
    · have hyz : T.routedLeaf y ≠ T.routedLeaf z := fun hyz ↦ hxz (hxy.trans hyz)
      rw [sameLeafIndicator_of_eq T hxy, sameLeafIndicator_of_ne T hyz, sub_self, sub_zero,
        zero_add]
    · rw [sameLeafIndicator_of_ne T hxy, sub_zero]
      exact le_add_of_nonneg_right (sub_nonneg.mpr (sameLeafIndicator_le_one T y z))

end SameLeafTriangle

namespace TreeEnsemble

section ProximityField

variable {E J K : Type*} [Fintype E] [Fintype J] [Field K] [LinearOrder K]

/-- Normalized weighted ensemble proximity measure
$P_{\mathcal{E}}(x, y) = \frac{1}{|E|} \sum_{e \in E} w_e \mathbf{1}_{\ell_{T_e}(x) =
\ell_{T_e}(y)}$ between feature vectors $x, y : J \to K$. -/
def proximityMeasure (TE : TreeEnsemble E J K) (x y : J → K) : K :=
  (1 / (Fintype.card E : K)) * ∑ e : E, TE.treeWeight e * sameLeafIndicator (TE.tree e) x y

/-- Definitional equality for `TreeEnsemble.proximityMeasure`. -/
lemma proximityMeasure_def (TE : TreeEnsemble E J K) :
    TE.proximityMeasure = fun x y ↦
      (1 / (Fintype.card E : K)) *
        ∑ e : E, TE.treeWeight e * sameLeafIndicator (TE.tree e) x y := rfl

/-- Unfolding formula for the weighted ensemble proximity measure $P_{\mathcal{E}}(x, y)$. -/
@[grind =]
lemma proximityMeasure_apply (TE : TreeEnsemble E J K) (x y : J → K) :
    TE.proximityMeasure x y =
      (1 / (Fintype.card E : K)) *
        ∑ e : E, TE.treeWeight e * sameLeafIndicator (TE.tree e) x y := rfl

/-- Symmetry of the proximity measure: $P_{\mathcal{E}}(x, y) = P_{\mathcal{E}}(y, x)$. -/
lemma proximityMeasure_comm (TE : TreeEnsemble E J K) (x y : J → K) :
    TE.proximityMeasure x y = TE.proximityMeasure y x := by
  simp only [proximityMeasure_apply, sameLeafIndicator_comm]

/-- Self-proximity equals the average tree weight:
$P_{\mathcal{E}}(x, x) = \frac{1}{|E|} \sum_{e \in E} w_e$. -/
lemma proximityMeasure_self_eq (TE : TreeEnsemble E J K) (x : J → K) :
    TE.proximityMeasure x x = (1 / (Fintype.card E : K)) * ∑ e : E, TE.treeWeight e := by
  simp only [proximityMeasure_apply, sameLeafIndicator_self, mul_one]

/-- Complementary ensemble distance $d_{\mathcal{E}}(x, y) = 1 - P_{\mathcal{E}}(x, y)$. -/
def ensembleDistance (TE : TreeEnsemble E J K) (x y : J → K) : K :=
  1 - TE.proximityMeasure x y

/-- Definitional equality for `TreeEnsemble.ensembleDistance`. -/
lemma ensembleDistance_def (TE : TreeEnsemble E J K) :
    TE.ensembleDistance = fun x y ↦ 1 - TE.proximityMeasure x y := rfl

/-- Unfolding formula for $d_{\mathcal{E}}(x, y) = 1 - P_{\mathcal{E}}(x, y)$. -/
@[grind =]
lemma ensembleDistance_apply (TE : TreeEnsemble E J K) (x y : J → K) :
    TE.ensembleDistance x y = 1 - TE.proximityMeasure x y := rfl

/-- Symmetry of the ensemble distance: $d_{\mathcal{E}}(x, y) = d_{\mathcal{E}}(y, x)$. -/
lemma ensembleDistance_comm (TE : TreeEnsemble E J K) (x y : J → K) :
    TE.ensembleDistance x y = TE.ensembleDistance y x := by
  rw [ensembleDistance_apply, ensembleDistance_apply, proximityMeasure_comm]

end ProximityField

section ProximityOrderedField

variable {E J K : Type*} [Fintype E] [Fintype J] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- When all ensemble weights are nonnegative, $0 \le P_{\mathcal{E}}(x, y)$. -/
lemma proximityMeasure_nonneg (TE : TreeEnsemble E J K)
    (hw : ∀ e : E, 0 ≤ TE.treeWeight e) (x y : J → K) :
    0 ≤ TE.proximityMeasure x y := by
  rw [proximityMeasure_apply]
  refine mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) ?_
  exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (hw e) (sameLeafIndicator_nonneg (TE.tree e) x y)

/-- For a nonempty ensemble with nonnegative weights summing to at most $|E|$,
$P_{\mathcal{E}}(x, y) \le 1$. -/
lemma proximityMeasure_le_one [Nonempty E] (TE : TreeEnsemble E J K)
    (hw : ∀ e : E, 0 ≤ TE.treeWeight e) (hsum : ∑ e : E, TE.treeWeight e ≤ (Fintype.card E : K))
    (x y : J → K) : TE.proximityMeasure x y ≤ 1 := by
  have hcard : (0 : K) < (Fintype.card E : K) := Nat.cast_pos.mpr Fintype.card_pos
  have hle : ∑ e : E, TE.treeWeight e * sameLeafIndicator (TE.tree e) x y ≤ (Fintype.card E : K) :=
    (Finset.sum_le_sum fun e _ ↦
      mul_le_of_le_one_right (hw e) (sameLeafIndicator_le_one (TE.tree e) x y)).trans hsum
  rw [proximityMeasure_apply]
  calc
    (1 / (Fintype.card E : K)) * ∑ e : E, TE.treeWeight e * sameLeafIndicator (TE.tree e) x y
      ≤ (1 / (Fintype.card E : K)) * (Fintype.card E : K) :=
        mul_le_mul_of_nonneg_left hle (one_div_nonneg.mpr hcard.le)
    _ = 1 := one_div_mul_cancel hcard.ne'

/-- Corollary of `proximityMeasure_le_one`: when $0 \le w_e \le 1$ on nonempty $E$,
$P_{\mathcal{E}}(x, y) \le 1$. -/
lemma proximityMeasure_le_one_of_le_one [Nonempty E] (TE : TreeEnsemble E J K)
    (hw₀ : ∀ e : E, 0 ≤ TE.treeWeight e) (hw₁ : ∀ e : E, TE.treeWeight e ≤ 1) (x y : J → K) :
    TE.proximityMeasure x y ≤ 1 := by
  refine TE.proximityMeasure_le_one hw₀ ?_ x y
  calc
    ∑ e : E, TE.treeWeight e ≤ ∑ _e : E, (1 : K) := Finset.sum_le_sum fun e _ ↦ hw₁ e
    _ = (Fintype.card E : K) := by simp

/-- If a nonempty ensemble has weights summing to $|E|$, then $P_{\mathcal{E}}(x, x) = 1$. -/
lemma proximityMeasure_self_of_sum_eq [Nonempty E] (TE : TreeEnsemble E J K)
    (hsum : ∑ e : E, TE.treeWeight e = (Fintype.card E : K)) (x : J → K) :
    TE.proximityMeasure x x = 1 := by
  have hcard : (Fintype.card E : K) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [proximityMeasure_self_eq, hsum, one_div_mul_cancel hcard]

/-- For a nonempty unit-weighted ensemble ($w_e = 1$), $P_{\mathcal{E}}(x, x) = 1$. -/
lemma proximityMeasure_self [Nonempty E] (TE : TreeEnsemble E J K)
    (hw : ∀ e : E, TE.treeWeight e = 1) (x : J → K) : TE.proximityMeasure x x = 1 :=
  TE.proximityMeasure_self_of_sum_eq (by simp [hw]) x

/-- For a nonempty unit-weighted ensemble, $P_{\mathcal{E}}(x, y) = 1$ iff every tree routes $x$
and $y$ to the same terminal leaf. -/
theorem proximityMeasure_eq_one_iff [Nonempty E] (TE : TreeEnsemble E J K)
    (hw : ∀ e : E, TE.treeWeight e = 1) (x y : J → K) :
    TE.proximityMeasure x y = 1 ↔ ∀ e : E, (TE.tree e).routedLeaf x = (TE.tree e).routedLeaf y := by
  have hcard : (Fintype.card E : K) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  constructor
  · intro h e
    have hsum : ∑ e' : E, sameLeafIndicator (TE.tree e') x y = (Fintype.card E : K) := by
      rw [proximityMeasure_apply] at h
      have h1 : (1 / (Fintype.card E : K)) * ∑ e' : E, sameLeafIndicator (TE.tree e') x y = 1 := by
        simpa [hw] using h
      have h2 := congrArg ((Fintype.card E : K) * ·) h1
      simpa [← mul_assoc, mul_one_div_cancel hcard] using h2
    have hzero : ∑ e' : E, (1 - sameLeafIndicator (TE.tree e') x y) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hsum,
        sub_self]
    have hmem : 1 - sameLeafIndicator (TE.tree e) x y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦
        sub_nonneg.mpr (sameLeafIndicator_le_one (TE.tree e') x y)).mp hzero e (Finset.mem_univ e)
    exact (sameLeafIndicator_eq_one_iff (TE.tree e) x y).mp (sub_eq_zero.mp hmem).symm
  · intro hall
    rw [proximityMeasure_apply]
    simp only [hw, sameLeafIndicator_of_eq (TE.tree _) (hall _), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, one_div_mul_cancel hcard]

/-- For a nonempty ensemble with strictly positive weights ($w_e > 0$),
$P_{\mathcal{E}}(x, y) = 0$ iff no tree routes $x$ and $y$ to the same terminal leaf. -/
theorem proximityMeasure_eq_zero_iff [Nonempty E] (TE : TreeEnsemble E J K)
    (hw : ∀ e : E, 0 < TE.treeWeight e) (x y : J → K) :
    TE.proximityMeasure x y = 0 ↔ ∀ e : E, (TE.tree e).routedLeaf x ≠ (TE.tree e).routedLeaf y := by
  have hcard : (1 / (Fintype.card E : K)) ≠ 0 :=
    one_div_ne_zero (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [proximityMeasure_apply, mul_eq_zero, or_iff_right hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
      mul_nonneg (hw e).le (sameLeafIndicator_nonneg (TE.tree e) x y)]
  constructor
  · intro h e
    have he := h e (Finset.mem_univ e)
    rw [mul_eq_zero, or_iff_right (hw e).ne'] at he
    exact (sameLeafIndicator_eq_zero_iff (TE.tree e) x y).mp he
  · intro h e _
    rw [sameLeafIndicator_of_ne (TE.tree e) (h e), mul_zero]

/-- When weights on nonempty $E$ sum to $|E|$, the ensemble distance equals the normalized
weighted average of the per-tree discrete distances $1 - \mathbf{1}_{\ell_{T_e}(x) =
\ell_{T_e}(y)}$. -/
lemma ensembleDistance_eq_avg_sub [Nonempty E] (TE : TreeEnsemble E J K)
    (hsum : ∑ e : E, TE.treeWeight e = (Fintype.card E : K)) (x y : J → K) :
    TE.ensembleDistance x y =
      (1 / (Fintype.card E : K)) *
        ∑ e : E, TE.treeWeight e * (1 - sameLeafIndicator (TE.tree e) x y) := by
  have hcard : (Fintype.card E : K) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hsub :
      ∑ e : E, TE.treeWeight e * (1 - sameLeafIndicator (TE.tree e) x y) =
        (Fintype.card E : K) - ∑ e : E, TE.treeWeight e * sameLeafIndicator (TE.tree e) x y := by
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, hsum]
  rw [hsub, mul_sub, one_div_mul_cancel hcard, ensembleDistance_apply, proximityMeasure_apply]

/-- If a nonempty ensemble has weights summing to $|E|$, then $d_{\mathcal{E}}(x, x) = 0$. -/
lemma ensembleDistance_self [Nonempty E] (TE : TreeEnsemble E J K)
    (hsum : ∑ e : E, TE.treeWeight e = (Fintype.card E : K)) (x : J → K) :
    TE.ensembleDistance x x = 0 := by
  rw [ensembleDistance_apply, TE.proximityMeasure_self_of_sum_eq hsum x, sub_self]

/-- Unit-weight corollary: if $w_e = 1$ on nonempty $E$, then $d_{\mathcal{E}}(x, x) = 0$. -/
lemma ensembleDistance_self_of_unit [Nonempty E] (TE : TreeEnsemble E J K)
    (hw : ∀ e : E, TE.treeWeight e = 1) (x : J → K) : TE.ensembleDistance x x = 0 :=
  TE.ensembleDistance_self (by simp [hw]) x

/-- For a nonempty ensemble with nonnegative weights summing to at most $|E|$,
$0 \le d_{\mathcal{E}}(x, y)$. -/
lemma ensembleDistance_nonneg [Nonempty E] (TE : TreeEnsemble E J K)
    (hw : ∀ e : E, 0 ≤ TE.treeWeight e) (hsum : ∑ e : E, TE.treeWeight e ≤ (Fintype.card E : K))
    (x y : J → K) : 0 ≤ TE.ensembleDistance x y :=
  sub_nonneg.mpr (TE.proximityMeasure_le_one hw hsum x y)

/-- When all ensemble weights are nonnegative, $d_{\mathcal{E}}(x, y) \le 1$. -/
lemma ensembleDistance_le_one (TE : TreeEnsemble E J K)
    (hw : ∀ e : E, 0 ≤ TE.treeWeight e) (x y : J → K) : TE.ensembleDistance x y ≤ 1 :=
  sub_le_self 1 (TE.proximityMeasure_nonneg hw x y)

/-- For a nonempty unit-weighted ensemble, $d_{\mathcal{E}}(x, y) = 0$ iff every tree routes $x$
and $y$ to the same terminal leaf. -/
theorem ensembleDistance_eq_zero_iff [Nonempty E] (TE : TreeEnsemble E J K)
    (hw : ∀ e : E, TE.treeWeight e = 1) (x y : J → K) :
    TE.ensembleDistance x y = 0 ↔ ∀ e : E, (TE.tree e).routedLeaf x = (TE.tree e).routedLeaf y := by
  rw [ensembleDistance_apply, sub_eq_zero, eq_comm, TE.proximityMeasure_eq_one_iff hw x y]

/-- Pseudo-metric triangle inequality: if $E$ is nonempty, all weights are nonnegative, and
$\sum_{e \in E} w_e = |E|$, then
$d_{\mathcal{E}}(x, z) \le d_{\mathcal{E}}(x, y) + d_{\mathcal{E}}(y, z)$. -/
theorem ensembleDistance_triangle [Nonempty E] (TE : TreeEnsemble E J K)
    (hw : ∀ e : E, 0 ≤ TE.treeWeight e) (hsum : ∑ e : E, TE.treeWeight e = (Fintype.card E : K))
    (x y z : J → K) :
    TE.ensembleDistance x z ≤ TE.ensembleDistance x y + TE.ensembleDistance y z := by
  rw [TE.ensembleDistance_eq_avg_sub hsum x z, TE.ensembleDistance_eq_avg_sub hsum x y,
    TE.ensembleDistance_eq_avg_sub hsum y z, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (Nat.cast_nonneg _))
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (one_sub_sameLeafIndicator_triangle (TE.tree e) x y z) (hw e)

end ProximityOrderedField

end TreeEnsemble

section LeafSampleCounts

variable {I J R : Type*} [Fintype I] [Fintype J] [Semiring R] [LinearOrder R]

/-- Number of samples $i \in I$ routed by oblique decision tree $T$ to the same terminal leaf as
feature vector $x : J \to R$. -/
def treeLeafSampleCount (T : ObliqueDecisionTree J R) (X : I → J → R) (x : J → R) : ℕ :=
  (Finset.univ.filter fun i : I ↦ T.routedLeaf (X i) = T.routedLeaf x).card

/-- Definitional equality for `treeLeafSampleCount`. -/
lemma treeLeafSampleCount_def (T : ObliqueDecisionTree J R) (X : I → J → R) :
    treeLeafSampleCount T X = fun x ↦
      (Finset.univ.filter fun i : I ↦ T.routedLeaf (X i) = T.routedLeaf x).card := rfl

/-- Unfolding formula for the empirical leaf sample count of $T$ at $x$. -/
@[grind =]
lemma treeLeafSampleCount_apply (T : ObliqueDecisionTree J R) (X : I → J → R) (x : J → R) :
    treeLeafSampleCount T X x =
      (Finset.univ.filter fun i : I ↦ T.routedLeaf (X i) = T.routedLeaf x).card := rfl

/-- Every training sample $X_i$ belongs to its own terminal leaf, so its leaf sample count is
strictly positive. -/
lemma treeLeafSampleCount_pos_of_mem (T : ObliqueDecisionTree J R) (X : I → J → R) (i : I) :
    0 < treeLeafSampleCount T X (X i) := by
  rw [treeLeafSampleCount_apply]
  exact Finset.card_pos.mpr ⟨i, by simp⟩

end LeafSampleCounts

section LeafClassSampleCounts

variable {I J R C : Type*} [Fintype I] [Fintype J] [Semiring R] [LinearOrder R] [DecidableEq C]

/-- Number of samples $i \in I$ with class label $y_i = c$ routed by $T$ to the same terminal leaf
as feature vector $x : J \to R$. -/
def treeLeafClassSampleCount (T : ObliqueDecisionTree J R) (X : I → J → R) (y : I → C)
    (x : J → R) (c : C) : ℕ :=
  (Finset.univ.filter fun i : I ↦ T.routedLeaf (X i) = T.routedLeaf x ∧ y i = c).card

/-- Definitional equality for `treeLeafClassSampleCount`. -/
lemma treeLeafClassSampleCount_def (T : ObliqueDecisionTree J R) (X : I → J → R) (y : I → C) :
    treeLeafClassSampleCount T X y = fun x c ↦
      (Finset.univ.filter fun i : I ↦ T.routedLeaf (X i) = T.routedLeaf x ∧ y i = c).card := rfl

/-- Unfolding formula for the class-specific leaf sample count of $T$ at $(x, c)$. -/
@[grind =]
lemma treeLeafClassSampleCount_apply (T : ObliqueDecisionTree J R) (X : I → J → R) (y : I → C)
    (x : J → R) (c : C) :
    treeLeafClassSampleCount T X y x c =
      (Finset.univ.filter fun i : I ↦ T.routedLeaf (X i) = T.routedLeaf x ∧ y i = c).card := rfl

/-- Every class-specific leaf sample count is bounded above by the total leaf sample count. -/
lemma treeLeafClassSampleCount_le_treeLeafSampleCount (T : ObliqueDecisionTree J R)
    (X : I → J → R) (y : I → C) (x : J → R) (c : C) :
    treeLeafClassSampleCount T X y x c ≤ treeLeafSampleCount T X x := by
  rw [treeLeafClassSampleCount_apply, treeLeafSampleCount_apply]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.1

/-- For binary labels $y_i \in \{c_1, c_2\}$ ($c_1 \ne c_2$), the class-specific leaf counts sum
to the total leaf sample count. -/
lemma treeLeafClassSampleCount_add_eq (T : ObliqueDecisionTree J R) (X : I → J → R)
    {y : I → C} {c₁ c₂ : C} (hc : c₁ ≠ c₂) (hy : ∀ i : I, y i = c₁ ∨ y i = c₂) (x : J → R) :
    treeLeafClassSampleCount T X y x c₁ + treeLeafClassSampleCount T X y x c₂ =
      treeLeafSampleCount T X x := by
  classical
  rw [treeLeafClassSampleCount_apply, treeLeafClassSampleCount_apply, treeLeafSampleCount_apply]
  have hdisj :
      Disjoint
        (Finset.univ.filter fun i : I ↦ T.routedLeaf (X i) = T.routedLeaf x ∧ y i = c₁)
        (Finset.univ.filter fun i : I ↦ T.routedLeaf (X i) = T.routedLeaf x ∧ y i = c₂) := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact hc (hi₁.2.symm.trans hi₂.2)
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext i
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    rcases hy i with h₁ | h₂
    · exact Or.inl ⟨h, h₁⟩
    · exact Or.inr ⟨h, h₂⟩

end LeafClassSampleCounts

section LeafClassRatioField

variable {I J K C : Type*} [Fintype I] [Fintype J] [Field K] [LinearOrder K] [DecidableEq C]

/-- Empirical leaf class proportion for tree $T$ at $(x, c)$, defined as the ratio of class-$c$
samples in leaf $\ell_T(x)$ to total samples in $\ell_T(x)$ (totalized to $0$ when empty). -/
def treeLeafClassRatio (T : ObliqueDecisionTree J K) (X : I → J → K) (y : I → C)
    (x : J → K) (c : C) : K :=
  (treeLeafClassSampleCount T X y x c : K) / (treeLeafSampleCount T X x : K)

/-- Definitional equality for `treeLeafClassRatio`. -/
lemma treeLeafClassRatio_def (T : ObliqueDecisionTree J K) (X : I → J → K) (y : I → C) :
    treeLeafClassRatio T X y = fun x c ↦
      (treeLeafClassSampleCount T X y x c : K) / (treeLeafSampleCount T X x : K) := rfl

/-- Unfolding formula for the empirical per-tree leaf class proportion. -/
@[grind =]
lemma treeLeafClassRatio_apply (T : ObliqueDecisionTree J K) (X : I → J → K) (y : I → C)
    (x : J → K) (c : C) :
    treeLeafClassRatio T X y x c =
      (treeLeafClassSampleCount T X y x c : K) / (treeLeafSampleCount T X x : K) := rfl

end LeafClassRatioField

section LeafClassRatioOrderedField

variable {I J K C : Type*} [Fintype I] [Fintype J] [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] [DecidableEq C]

/-- Every empirical per-tree leaf class proportion is nonnegative. -/
lemma treeLeafClassRatio_nonneg (T : ObliqueDecisionTree J K) (X : I → J → K) (y : I → C)
    (x : J → K) (c : C) : 0 ≤ treeLeafClassRatio T X y x c := by
  rw [treeLeafClassRatio_apply]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Every empirical per-tree leaf class proportion is at most $1$. -/
lemma treeLeafClassRatio_le_one (T : ObliqueDecisionTree J K) (X : I → J → K) (y : I → C)
    (x : J → K) (c : C) : treeLeafClassRatio T X y x c ≤ 1 := by
  rw [treeLeafClassRatio_apply]
  exact div_le_one_of_le₀
    (Nat.cast_le.mpr (treeLeafClassSampleCount_le_treeLeafSampleCount T X y x c))
    (Nat.cast_nonneg _)

/-- For binary labels $y_i \in \{c_1, c_2\}$ ($c_1 \ne c_2$), whenever leaf $\ell_T(x)$ contains
at least one training sample, the two class proportions sum to $1$. -/
lemma treeLeafClassRatio_add_eq_one (T : ObliqueDecisionTree J K) (X : I → J → K)
    {y : I → C} {c₁ c₂ : C} (hc : c₁ ≠ c₂) (hy : ∀ i : I, y i = c₁ ∨ y i = c₂)
    {x : J → K} (hx : 0 < treeLeafSampleCount T X x) :
    treeLeafClassRatio T X y x c₁ + treeLeafClassRatio T X y x c₂ = 1 := by
  rw [treeLeafClassRatio_apply, treeLeafClassRatio_apply, ← add_div, ← Nat.cast_add,
    treeLeafClassSampleCount_add_eq T X hc hy x, div_self (Nat.cast_pos.mpr hx).ne']

/-- Corollary of `treeLeafClassRatio_add_eq_one` at any training sample $X_i$. -/
lemma treeLeafClassRatio_add_eq_one_of_mem (T : ObliqueDecisionTree J K) (X : I → J → K)
    {y : I → C} {c₁ c₂ : C} (hc : c₁ ≠ c₂) (hy : ∀ i : I, y i = c₁ ∨ y i = c₂) (i : I) :
    treeLeafClassRatio T X y (X i) c₁ + treeLeafClassRatio T X y (X i) c₂ = 1 :=
  treeLeafClassRatio_add_eq_one T X hc hy (treeLeafSampleCount_pos_of_mem T X i)

end LeafClassRatioOrderedField

namespace TreeEnsemble

section EnsembleClassProbField

variable {E I J K C : Type*} [Fintype E] [Fintype I] [Fintype J] [Field K] [LinearOrder K]
  [DecidableEq C]

/-- Weighted ensemble class probability estimate
$p_{\mathcal{E}}(c \mid x) = \frac{1}{|E|} \sum_{e \in E} w_e \hat{p}_{T_e}(c \mid x)$. -/
def ensembleClassProb (TE : TreeEnsemble E J K) (X : I → J → K) (y : I → C)
    (x : J → K) (c : C) : K :=
  (1 / (Fintype.card E : K)) * ∑ e : E, TE.treeWeight e * treeLeafClassRatio (TE.tree e) X y x c

/-- Definitional equality for `TreeEnsemble.ensembleClassProb`. -/
lemma ensembleClassProb_def (TE : TreeEnsemble E J K) (X : I → J → K) (y : I → C) :
    TE.ensembleClassProb X y = fun x c ↦
      (1 / (Fintype.card E : K)) *
        ∑ e : E, TE.treeWeight e * treeLeafClassRatio (TE.tree e) X y x c := rfl

/-- Unfolding formula for the ensemble class probability estimate $p_{\mathcal{E}}(c \mid x)$. -/
@[grind =]
lemma ensembleClassProb_apply (TE : TreeEnsemble E J K) (X : I → J → K) (y : I → C)
    (x : J → K) (c : C) :
    TE.ensembleClassProb X y x c =
      (1 / (Fintype.card E : K)) *
        ∑ e : E, TE.treeWeight e * treeLeafClassRatio (TE.tree e) X y x c := rfl

/-- Maximum estimated binary class probability
$\max(p_{\mathcal{E}}(c_1 \mid x), p_{\mathcal{E}}(c_2 \mid x))$. -/
def maxClassProb (TE : TreeEnsemble E J K) (X : I → J → K) (y : I → C)
    (x : J → K) (c₁ c₂ : C) : K :=
  max (TE.ensembleClassProb X y x c₁) (TE.ensembleClassProb X y x c₂)

/-- Definitional equality for `TreeEnsemble.maxClassProb`. -/
lemma maxClassProb_def (TE : TreeEnsemble E J K) (X : I → J → K) (y : I → C) :
    TE.maxClassProb X y = fun x c₁ c₂ ↦
      max (TE.ensembleClassProb X y x c₁) (TE.ensembleClassProb X y x c₂) := rfl

/-- Unfolding formula for the maximum binary class probability estimate. -/
@[grind =]
lemma maxClassProb_apply (TE : TreeEnsemble E J K) (X : I → J → K) (y : I → C)
    (x : J → K) (c₁ c₂ : C) :
    TE.maxClassProb X y x c₁ c₂ =
      max (TE.ensembleClassProb X y x c₁) (TE.ensembleClassProb X y x c₂) := rfl

end EnsembleClassProbField

section EnsembleClassProbOrderedField

variable {E I J K C : Type*} [Fintype E] [Fintype I] [Fintype J] [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] [DecidableEq C]

/-- When all ensemble weights are nonnegative, $0 \le p_{\mathcal{E}}(c \mid x)$. -/
lemma ensembleClassProb_nonneg (TE : TreeEnsemble E J K)
    (hw : ∀ e : E, 0 ≤ TE.treeWeight e) (X : I → J → K) (y : I → C) (x : J → K) (c : C) :
    0 ≤ TE.ensembleClassProb X y x c := by
  rw [ensembleClassProb_apply]
  refine mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) ?_
  exact Finset.sum_nonneg fun e _ ↦
    mul_nonneg (hw e) (treeLeafClassRatio_nonneg (TE.tree e) X y x c)

/-- For a nonempty ensemble with nonnegative weights summing to at most $|E|$,
$p_{\mathcal{E}}(c \mid x) \le 1$. -/
lemma ensembleClassProb_le_one [Nonempty E] (TE : TreeEnsemble E J K)
    (hw : ∀ e : E, 0 ≤ TE.treeWeight e) (hsum : ∑ e : E, TE.treeWeight e ≤ (Fintype.card E : K))
    (X : I → J → K) (y : I → C) (x : J → K) (c : C) : TE.ensembleClassProb X y x c ≤ 1 := by
  have hcard : (0 : K) < (Fintype.card E : K) := Nat.cast_pos.mpr Fintype.card_pos
  have hle :
      ∑ e : E, TE.treeWeight e * treeLeafClassRatio (TE.tree e) X y x c ≤ (Fintype.card E : K) :=
    (Finset.sum_le_sum fun e _ ↦
      mul_le_of_le_one_right (hw e) (treeLeafClassRatio_le_one (TE.tree e) X y x c)).trans hsum
  rw [ensembleClassProb_apply]
  calc
    (1 / (Fintype.card E : K)) * ∑ e : E, TE.treeWeight e * treeLeafClassRatio (TE.tree e) X y x c
      ≤ (1 / (Fintype.card E : K)) * (Fintype.card E : K) :=
        mul_le_mul_of_nonneg_left hle (one_div_nonneg.mpr hcard.le)
    _ = 1 := one_div_mul_cancel hcard.ne'

/-- Corollary of `ensembleClassProb_le_one`: when $0 \le w_e \le 1$ on nonempty $E$,
$p_{\mathcal{E}}(c \mid x) \le 1$. -/
lemma ensembleClassProb_le_one_of_le_one [Nonempty E] (TE : TreeEnsemble E J K)
    (hw₀ : ∀ e : E, 0 ≤ TE.treeWeight e) (hw₁ : ∀ e : E, TE.treeWeight e ≤ 1)
    (X : I → J → K) (y : I → C) (x : J → K) (c : C) : TE.ensembleClassProb X y x c ≤ 1 := by
  refine TE.ensembleClassProb_le_one hw₀ ?_ X y x c
  calc
    ∑ e : E, TE.treeWeight e ≤ ∑ _e : E, (1 : K) := Finset.sum_le_sum fun e _ ↦ hw₁ e
    _ = (Fintype.card E : K) := by simp

/-- Binary probability conservation: for a nonempty ensemble whose weights sum to $|E|$ and
binary labels $y_i \in \{c_1, c_2\}$ ($c_1 \ne c_2$), if every component tree's leaf at $x$
contains a training sample, then
$p_{\mathcal{E}}(c_1 \mid x) + p_{\mathcal{E}}(c_2 \mid x) = 1$. -/
theorem ensembleClassProb_add_eq_one [Nonempty E] (TE : TreeEnsemble E J K)
    (hsum : ∑ e : E, TE.treeWeight e = (Fintype.card E : K))
    (X : I → J → K) {y : I → C} {c₁ c₂ : C} (hc : c₁ ≠ c₂) (hy : ∀ i : I, y i = c₁ ∨ y i = c₂)
    {x : J → K} (hx : ∀ e : E, 0 < treeLeafSampleCount (TE.tree e) X x) :
    TE.ensembleClassProb X y x c₁ + TE.ensembleClassProb X y x c₂ = 1 := by
  have hcard : (Fintype.card E : K) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [ensembleClassProb_apply, ensembleClassProb_apply, ← mul_add, ← Finset.sum_add_distrib]
  have hterm :
      ∀ e : E,
        TE.treeWeight e * treeLeafClassRatio (TE.tree e) X y x c₁ +
          TE.treeWeight e * treeLeafClassRatio (TE.tree e) X y x c₂ = TE.treeWeight e := by
    intro e
    rw [← mul_add, treeLeafClassRatio_add_eq_one (TE.tree e) X hc hy (hx e), mul_one]
  simp_rw [hterm]
  rw [hsum, one_div_mul_cancel hcard]

/-- Unit-weight corollary of `ensembleClassProb_add_eq_one`. -/
lemma ensembleClassProb_add_eq_one_of_unit [Nonempty E] (TE : TreeEnsemble E J K)
    (hw : ∀ e : E, TE.treeWeight e = 1)
    (X : I → J → K) {y : I → C} {c₁ c₂ : C} (hc : c₁ ≠ c₂) (hy : ∀ i : I, y i = c₁ ∨ y i = c₂)
    {x : J → K} (hx : ∀ e : E, 0 < treeLeafSampleCount (TE.tree e) X x) :
    TE.ensembleClassProb X y x c₁ + TE.ensembleClassProb X y x c₂ = 1 :=
  TE.ensembleClassProb_add_eq_one (by simp [hw]) X hc hy hx

/-- Training-sample corollary of `ensembleClassProb_add_eq_one` at $x = X_i$. -/
lemma ensembleClassProb_add_eq_one_of_mem [Nonempty E] (TE : TreeEnsemble E J K)
    (hsum : ∑ e : E, TE.treeWeight e = (Fintype.card E : K))
    (X : I → J → K) {y : I → C} {c₁ c₂ : C} (hc : c₁ ≠ c₂) (hy : ∀ i : I, y i = c₁ ∨ y i = c₂)
    (i : I) : TE.ensembleClassProb X y (X i) c₁ + TE.ensembleClassProb X y (X i) c₂ = 1 :=
  TE.ensembleClassProb_add_eq_one hsum X hc hy fun e ↦
    treeLeafSampleCount_pos_of_mem (TE.tree e) X i

/-- Lower bound $\frac{1}{2} \le \max(p_{\mathcal{E}}(c_1 \mid x), p_{\mathcal{E}}(c_2 \mid x))$
when weights sum to $|E|$ and every tree's leaf at $x$ contains a training sample. -/
theorem half_le_maxClassProb [Nonempty E] (TE : TreeEnsemble E J K)
    (hsum : ∑ e : E, TE.treeWeight e = (Fintype.card E : K))
    (X : I → J → K) {y : I → C} {c₁ c₂ : C} (hc : c₁ ≠ c₂) (hy : ∀ i : I, y i = c₁ ∨ y i = c₂)
    {x : J → K} (hx : ∀ e : E, 0 < treeLeafSampleCount (TE.tree e) X x) :
    (1 / 2 : K) ≤ TE.maxClassProb X y x c₁ c₂ := by
  have hadd := TE.ensembleClassProb_add_eq_one hsum X hc hy hx
  rw [maxClassProb_apply, div_le_iff₀' (two_pos : (0 : K) < 2), two_mul, ← hadd]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

/-- Upper bound $\max(p_{\mathcal{E}}(c_1 \mid x), p_{\mathcal{E}}(c_2 \mid x)) \le 1$ when
$E$ is nonempty and weights are nonnegative and sum to at most $|E|$. -/
theorem maxClassProb_le_one [Nonempty E] (TE : TreeEnsemble E J K)
    (hw : ∀ e : E, 0 ≤ TE.treeWeight e) (hsum : ∑ e : E, TE.treeWeight e ≤ (Fintype.card E : K))
    (X : I → J → K) (y : I → C) (x : J → K) (c₁ c₂ : C) :
    TE.maxClassProb X y x c₁ c₂ ≤ 1 := by
  rw [maxClassProb_apply]
  exact max_le (TE.ensembleClassProb_le_one hw hsum X y x c₁)
    (TE.ensembleClassProb_le_one hw hsum X y x c₂)

end EnsembleClassProbOrderedField

end TreeEnsemble

section NontrivialityAndWitnesses

/-- Whenever $E$ is nonempty and $R$ is nontrivial, `TreeEnsemble E J R` is nontrivial. -/
instance instNontrivialTreeEnsemble {E J R : Type*} [Nonempty E] [Nontrivial R] :
    Nontrivial (TreeEnsemble E J R) := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  obtain ⟨r₀, r₁, hne⟩ := exists_pair_ne R
  let T₀ : ObliqueDecisionTree J R :=
    ObliqueDecisionTree.mk 0 (fun _ _ ↦ r₀) (fun _ ↦ r₀) (fun _ ↦ r₀)
  refine ⟨TreeEnsemble.mk (fun _ ↦ T₀) (fun _ ↦ r₀),
    TreeEnsemble.mk (fun _ ↦ T₀) (fun _ ↦ r₁), fun h ↦ ?_⟩
  exact hne (congrFun (congrArg TreeEnsemble.treeWeight h) e₀)

/-- Non-vacuity and separation witness: over finite nonempty $E$, finite nontrivial $J$, and a
linearly ordered field $K$, there exist a unit-weighted ensemble `TE` and feature vectors
`x, y : J → K` achieving proximity $1$ and $0$, distance $0$ and $1$, and distinct binary
ensemble predictions. -/
theorem exists_proximityMeasure_eq_zero_and_one {E J K : Type*}
    [Nonempty E] [Fintype E] [Fintype J] [Nontrivial J]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ∃ (TE : TreeEnsemble E J K) (x y : J → K),
      (∀ e : E, TE.treeWeight e = 1) ∧
      TE.proximityMeasure x x = 1 ∧
      TE.proximityMeasure x y = 0 ∧
      TE.ensembleDistance x x = 0 ∧
      TE.ensembleDistance x y = 1 ∧
      TE.predictEnsemble x ≠ TE.predictEnsemble y := by
  classical
  obtain ⟨j₀, j₁, hne⟩ := exists_pair_ne J
  let T : ObliqueDecisionTree J K := univariateStump j₁ 0
  let TE : TreeEnsemble E J K := TreeEnsemble.mk (fun _ ↦ T) (fun _ ↦ 1)
  let x : J → K := univariateWeight j₀
  let y : J → K := univariateWeight j₁
  have hw : ∀ e : E, TE.treeWeight e = 1 := fun _ ↦ rfl
  have hwpos : ∀ e : E, 0 < TE.treeWeight e := fun _ ↦ zero_lt_one
  have hpxx : TE.proximityMeasure x x = 1 := TE.proximityMeasure_self hw x
  have hpxy : TE.proximityMeasure x y = 0 :=
    (TE.proximityMeasure_eq_zero_iff hwpos x y).mpr fun _ ↦ routedLeaf_univStump_ne hne
  have hdxx : TE.ensembleDistance x x = 0 := TE.ensembleDistance_self_of_unit hw x
  have hdxy : TE.ensembleDistance x y = 1 := by
    rw [TE.ensembleDistance_apply, hpxy, sub_zero]
  have hle : x j₁ ≤ 0 := by simp only [x, univWeight_apply, hne.symm, ↓reduceIte, le_refl]
  have hlt : (0 : K) < y j₁ := by simp only [y, univWeight_apply, ↓reduceIte, zero_lt_one]
  have hpx : T.predict x = -1 := predict_univStump_of_le j₁ 0 hle
  have hpy : T.predict y = 1 := predict_univStump_of_lt j₁ 0 hlt
  have hcard : (0 : K) < (Fintype.card E : K) := Nat.cast_pos.mpr Fintype.card_pos
  have hscore_x : TE.ensembleScore x ≤ 0 := by
    rw [TE.ensembleScore_apply]
    simp only [TE, hpx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg_one]
    exact neg_nonpos.mpr hcard.le
  have hscore_y : 0 < TE.ensembleScore y := by
    rw [TE.ensembleScore_apply]
    simp only [TE, hpy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact hcard
  have hpred : TE.predictEnsemble x ≠ TE.predictEnsemble y := by
    rw [TE.predictEnsemble_of_score_le_zero hscore_x, TE.predictEnsemble_of_score_pos hscore_y]
    exact (neg_one_lt_zero.trans zero_lt_one).ne
  exact ⟨TE, x, y, hw, hpxx, hpxy, hdxx, hdxy, hpred⟩

end NontrivialityAndWitnesses

end BinaryDecisionTree
