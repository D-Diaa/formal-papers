module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Discretized Non-Concentration and the Two-Ends Condition

Discretized incidence problems in geometric measure theory—including the Kakeya, Nikodym, and
Furstenberg problems—translate Hausdorff dimension lower bounds into cardinality estimates for
finite point sets and $\delta$-tubes satisfying quantitative non-concentration bounds across
scales. Three scale-controlled conditions govern finite subsets $P$ of a pseudo-metric space
$(X, \mathrm{dist})$: the *Katz–Tao condition*, bounding ball populations relative to a bottom
scale $\delta$; the *discretized Frostman condition*, bounding ball populations as a power-law
fraction of $\# P$; and Wolff's single-scale *two-ends condition*, ensuring that no closed
$\rho$-ball captures more than an $\eta$-fraction of $P$.

## Main declarations

- `Metric.IsKatzTaoSet`: finite sets $P \subseteq X$ satisfying
  $\#(P \cap \overline{B}(x, r)) \le C (r / \delta)^s$ for all $x \in X$ and $r \ge \delta$.
- `Metric.IsFrostmanFiniteSet`: finite sets $P \subseteq X$ satisfying
  $\#(P \cap \overline{B}(x, r)) \le C r^s (\# P)$ for all $x \in X$ and $r \ge \delta$.
- `Metric.IsTwoEndsSet`: nonempty finite sets $P \subseteq X$ satisfying
  $\#(P \cap \overline{B}(x, \rho)) \le \eta (\# P)$ for all $x \in X$.
- `Metric.IsKatzTaoSet.mono_subset`, `Metric.IsKatzTaoSet.mono_const`, `Metric.IsKatzTaoSet.mono`,
  `Metric.IsFrostmanFiniteSet.mono`, `Metric.IsTwoEndsSet.mono_eta`,
  `Metric.IsTwoEndsSet.anti_rho`, `Isometry.isKatzTaoSet_image`,
  `Isometry.isFrostmanFiniteSet_image`, `Isometry.isTwoEndsSet_image`: hereditary subset closure,
  parameter monotonicity, and bijective isometry invariance.
- `Metric.IsFrostmanFiniteSet.isKatzTaoSet`, `Metric.IsKatzTaoSet.isFrostmanFiniteSet`,
  `Metric.IsFrostmanFiniteSet.isTwoEndsSet`, `Metric.IsKatzTaoSet.isTwoEndsSet`: bidirectional
  rescaling bridge between Katz–Tao and discretized Frostman sets, and single-scale reduction to
  two-ends sets.
- `Metric.IsTwoEndsSet.one_le_eta_mul_ncard`, `Metric.IsTwoEndsSet.eta_pos`,
  `Metric.IsTwoEndsSet.le_ncard_diff_closedBall`, `Metric.IsTwoEndsSet.exists_lt_dist`,
  `Metric.IsTwoEndsSet.two_le_ncard`, `Metric.IsTwoEndsSet.lt_diam`,
  `Metric.IsTwoEndsSet.le_ncard_separated_pairs`: quantitative exterior concentration, pairwise
  separation, diameter lower bound, and quadratic separated-pair lower bound for two-ends sets.
- `Metric.exists_twoEnds_subset_or_lt_ncard_inter_closedBall`,
  `Metric.exists_twoEnds_subset_of_ncard_inter_closedBall_le`,
  `Metric.IsKatzTaoSet.exists_twoEnds_subset`: multiscale stopping-time dichotomy and unconditional
  two-ends subset extraction.
- `Metric.isTwoEndsSet_pair_zero_one`, `Metric.not_isTwoEndsSet_singleton`,
  `Metric.not_isTwoEndsSet_clustered_triple`, `Metric.exists_isTwoEndsSet_real`,
  `Metric.exists_not_isTwoEndsSet_real`, `Metric.isKatzTaoSet_pair_zero_one`,
  `Metric.isFrostmanFiniteSet_pair_zero_one`, `Metric.not_isKatzTaoSet_clustered_triple`,
  `Metric.not_isFrostmanFiniteSet_clustered_triple`, `Metric.exists_isKatzTaoSet_real`,
  `Metric.exists_not_isKatzTaoSet_real`, `Metric.exists_isFrostmanFiniteSet_real`,
  `Metric.exists_not_isFrostmanFiniteSet_real`: explicit positive and negative witnesses for
  two-ends, Katz–Tao, and discretized Frostman sets.

## Source correspondence

- `\label{sec:two_ends_nonconcentration}`:
  `Metric.IsKatzTaoSet`, `Metric.IsFrostmanFiniteSet`, `Metric.IsTwoEndsSet`,
  `Metric.exists_twoEnds_subset_or_lt_ncard_inter_closedBall`
- `\label{def:katz_tao_frostman_two_ends}`:
  `Metric.IsKatzTaoSet`, `Metric.isKatzTaoSet_def`, `Metric.isKatzTaoSet_iff`,
  `Metric.IsKatzTaoSet.finite`, `Metric.IsKatzTaoSet.ncard_inter_closedBall_le`,
  `Metric.IsFrostmanFiniteSet`, `Metric.isFrostmanFiniteSet_def`, `Metric.isFrostmanFiniteSet_iff`,
  `Metric.IsFrostmanFiniteSet.finite`, `Metric.IsFrostmanFiniteSet.ncard_inter_closedBall_le`,
  `Metric.IsTwoEndsSet`, `Metric.isTwoEndsSet_def`, `Metric.isTwoEndsSet_iff`,
  `Metric.IsTwoEndsSet.finite`, `Metric.IsTwoEndsSet.nonempty`,
  `Metric.IsTwoEndsSet.ncard_inter_closedBall_le`
- `\label{lem:frostman_katz_tao_two_ends}`:
  `Metric.isKatzTaoSet_empty`, `Metric.isFrostmanFiniteSet_empty`,
  `Metric.IsKatzTaoSet.mono_subset`, `Metric.IsKatzTaoSet.mono_const`, `Metric.IsKatzTaoSet.mono`,
  `Metric.IsFrostmanFiniteSet.mono_const`, `Metric.IsFrostmanFiniteSet.mono_delta`,
  `Metric.IsFrostmanFiniteSet.mono`, `Metric.IsTwoEndsSet.mono_eta`, `Metric.IsTwoEndsSet.anti_rho`,
  `Isometry.isKatzTaoSet_image`, `Isometry.isFrostmanFiniteSet_image`,
  `Isometry.isTwoEndsSet_image`, `IsometryEquiv.isKatzTaoSet_image`,
  `IsometryEquiv.isFrostmanFiniteSet_image`, `IsometryEquiv.isTwoEndsSet_image`,
  `Metric.IsFrostmanFiniteSet.isKatzTaoSet`, `Metric.IsKatzTaoSet.isFrostmanFiniteSet`,
  `Metric.IsFrostmanFiniteSet.isTwoEndsSet`, `Metric.IsKatzTaoSet.isTwoEndsSet`
- `\label{prop:two_ends_separation}`:
  `Metric.IsTwoEndsSet.one_le_eta_mul_ncard`, `Metric.IsTwoEndsSet.eta_pos`,
  `Metric.IsTwoEndsSet.le_ncard_diff_closedBall`, `Metric.IsTwoEndsSet.exists_lt_dist`,
  `Metric.IsTwoEndsSet.two_le_ncard`, `Metric.IsTwoEndsSet.lt_diam`,
  `Metric.IsTwoEndsSet.le_ncard_separated_pairs`
- `\label{thm:multiscale_two_ends_extraction}`:
  `Metric.exists_twoEnds_subset_or_lt_ncard_inter_closedBall`,
  `Metric.exists_twoEnds_subset_of_ncard_inter_closedBall_le`,
  `Metric.IsKatzTaoSet.exists_twoEnds_subset`
- `\label{prop:two_ends_witnesses}`:
  `Metric.isTwoEndsSet_pair_zero_one`, `Metric.not_isTwoEndsSet_singleton`,
  `Metric.not_isTwoEndsSet_clustered_triple`, `Metric.exists_isTwoEndsSet_real`,
  `Metric.exists_not_isTwoEndsSet_real` (together with companion positive and negative witnesses for
  `Metric.IsKatzTaoSet` and `Metric.IsFrostmanFiniteSet`: `Metric.isKatzTaoSet_pair_zero_one`,
  `Metric.isFrostmanFiniteSet_pair_zero_one`, `Metric.not_isKatzTaoSet_clustered_triple`,
  `Metric.not_isFrostmanFiniteSet_clustered_triple`, `Metric.exists_isKatzTaoSet_real`,
  `Metric.exists_not_isKatzTaoSet_real`, `Metric.exists_isFrostmanFiniteSet_real`,
  `Metric.exists_not_isFrostmanFiniteSet_real`)
-/

@[expose] public section

open Function Set

namespace Metric

/-! ### Core definitions -/

section Defs

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset $P \subseteq X$ of a pseudo-metric space is a Katz–Tao $(\delta, s, C)$-set if $P$ is
finite and $\#(P \cap \overline{B}(x, r)) \le C (r / \delta)^s$ for all $x \in X$ and all
$r \ge \delta$. -/
def IsKatzTaoSet (δ s C : ℝ) (P : Set X) : Prop :=
  P.Finite ∧ ∀ x : X, ∀ r : ℝ, δ ≤ r → ((P ∩ Metric.closedBall x r).ncard : ℝ) ≤ C * (r / δ) ^ s

/-- Definitional unfolding of `Metric.IsKatzTaoSet`. -/
lemma isKatzTaoSet_def (δ s C : ℝ) (P : Set X) :
    IsKatzTaoSet δ s C P =
      (P.Finite ∧
        ∀ x : X, ∀ r : ℝ, δ ≤ r → ((P ∩ Metric.closedBall x r).ncard : ℝ) ≤ C * (r / δ) ^ s) :=
  rfl

/-- Logical characterization of `Metric.IsKatzTaoSet` by finiteness and closed-ball cardinality
bounds across all scales $r \ge \delta$. -/
@[simp, grind =]
lemma isKatzTaoSet_iff {δ s C : ℝ} {P : Set X} :
    IsKatzTaoSet δ s C P ↔
      P.Finite ∧
        ∀ x : X, ∀ r : ℝ, δ ≤ r → ((P ∩ Metric.closedBall x r).ncard : ℝ) ≤ C * (r / δ) ^ s :=
  Iff.rfl

/-- Every Katz–Tao set is finite. -/
lemma IsKatzTaoSet.finite {δ s C : ℝ} {P : Set X} (hP : IsKatzTaoSet δ s C P) : P.Finite :=
  hP.1

/-- Closed-ball cardinality bound for a Katz–Tao $(\delta, s, C)$-set at scale $r \ge \delta$. -/
lemma IsKatzTaoSet.ncard_inter_closedBall_le {δ s C : ℝ} {P : Set X} (hP : IsKatzTaoSet δ s C P)
    (x : X) {r : ℝ} (hr : δ ≤ r) :
    ((P ∩ Metric.closedBall x r).ncard : ℝ) ≤ C * (r / δ) ^ s :=
  hP.2 x r hr

/-- A subset $P \subseteq X$ of a pseudo-metric space is a discretized Frostman
$(\delta, s, C)$-set if $P$ is finite and $\#(P \cap \overline{B}(x, r)) \le C r^s (\# P)$ for all
$x \in X$ and all $r \ge \delta$. -/
def IsFrostmanFiniteSet (δ s C : ℝ) (P : Set X) : Prop :=
  P.Finite ∧ ∀ x : X, ∀ r : ℝ, δ ≤ r →
    ((P ∩ Metric.closedBall x r).ncard : ℝ) ≤ C * r ^ s * (P.ncard : ℝ)

/-- Definitional unfolding of `Metric.IsFrostmanFiniteSet`. -/
lemma isFrostmanFiniteSet_def (δ s C : ℝ) (P : Set X) :
    IsFrostmanFiniteSet δ s C P =
      (P.Finite ∧ ∀ x : X, ∀ r : ℝ, δ ≤ r →
        ((P ∩ Metric.closedBall x r).ncard : ℝ) ≤ C * r ^ s * (P.ncard : ℝ)) :=
  rfl

/-- Logical characterization of `Metric.IsFrostmanFiniteSet` by finiteness and relative closed-ball
cardinality bounds across all scales $r \ge \delta$. -/
@[simp, grind =]
lemma isFrostmanFiniteSet_iff {δ s C : ℝ} {P : Set X} :
    IsFrostmanFiniteSet δ s C P ↔
      P.Finite ∧ ∀ x : X, ∀ r : ℝ, δ ≤ r →
        ((P ∩ Metric.closedBall x r).ncard : ℝ) ≤ C * r ^ s * (P.ncard : ℝ) :=
  Iff.rfl

/-- Every discretized Frostman set is finite. -/
lemma IsFrostmanFiniteSet.finite {δ s C : ℝ} {P : Set X} (hP : IsFrostmanFiniteSet δ s C P) :
    P.Finite :=
  hP.1

/-- Closed-ball cardinality bound for a discretized Frostman $(\delta, s, C)$-set at scale
$r \ge \delta$. -/
lemma IsFrostmanFiniteSet.ncard_inter_closedBall_le {δ s C : ℝ} {P : Set X}
    (hP : IsFrostmanFiniteSet δ s C P) (x : X) {r : ℝ} (hr : δ ≤ r) :
    ((P ∩ Metric.closedBall x r).ncard : ℝ) ≤ C * r ^ s * (P.ncard : ℝ) :=
  hP.2 x r hr

/-- A subset $P \subseteq X$ of a pseudo-metric space is a $(\rho, \eta)$-two-ends set if $P$ is
finite and nonempty and $\#(P \cap \overline{B}(x, \rho)) \le \eta (\# P)$ for every $x \in X$. -/
def IsTwoEndsSet (ρ η : ℝ) (P : Set X) : Prop :=
  P.Finite ∧ P.Nonempty ∧ ∀ x : X, ((P ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ η * (P.ncard : ℝ)

/-- Definitional unfolding of `Metric.IsTwoEndsSet`. -/
lemma isTwoEndsSet_def (ρ η : ℝ) (P : Set X) :
    IsTwoEndsSet ρ η P =
      (P.Finite ∧ P.Nonempty ∧
        ∀ x : X, ((P ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ η * (P.ncard : ℝ)) :=
  rfl

/-- Logical characterization of `Metric.IsTwoEndsSet` by finiteness, nonemptiness, and uniform
non-concentration in closed $\rho$-balls. -/
@[simp, grind =]
lemma isTwoEndsSet_iff {ρ η : ℝ} {P : Set X} :
    IsTwoEndsSet ρ η P ↔
      P.Finite ∧ P.Nonempty ∧
        ∀ x : X, ((P ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ η * (P.ncard : ℝ) :=
  Iff.rfl

/-- Every two-ends set is finite. -/
lemma IsTwoEndsSet.finite {ρ η : ℝ} {P : Set X} (hP : IsTwoEndsSet ρ η P) : P.Finite :=
  hP.1

/-- Every two-ends set is nonempty. -/
lemma IsTwoEndsSet.nonempty {ρ η : ℝ} {P : Set X} (hP : IsTwoEndsSet ρ η P) : P.Nonempty :=
  hP.2.1

/-- Closed-ball non-concentration bound for a $(\rho, \eta)$-two-ends set at center $x \in X$. -/
lemma IsTwoEndsSet.ncard_inter_closedBall_le {ρ η : ℝ} {P : Set X} (hP : IsTwoEndsSet ρ η P)
    (x : X) :
    ((P ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ η * (P.ncard : ℝ) :=
  hP.2.2 x

end Defs

/-! ### Closure, parameter monotonicity, isometry invariance, and rescaling bridges -/

section BridgeAndClosure

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The empty set is a Katz–Tao $(\delta, s, C)$-set whenever $\delta > 0$ and $C \ge 0$. -/
theorem isKatzTaoSet_empty {δ : ℝ} (hδ : 0 < δ) (s : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    IsKatzTaoSet δ s C (∅ : Set X) := by
  refine ⟨finite_empty, fun _ r hr ↦ ?_⟩
  rw [empty_inter, ncard_empty, Nat.cast_zero]
  exact mul_nonneg hC (Real.rpow_nonneg (div_nonneg (hδ.le.trans hr) hδ.le) s)

/-- The empty set is a discretized Frostman $(\delta, s, C)$-set for any real parameters
$\delta, s, C \in \mathbb{R}$. -/
theorem isFrostmanFiniteSet_empty (δ s C : ℝ) :
    IsFrostmanFiniteSet δ s C (∅ : Set X) := by
  refine ⟨finite_empty, fun _ _ _ ↦ ?_⟩
  rw [empty_inter, ncard_empty, Nat.cast_zero, mul_zero]

/-- Hereditary subset property: every subset $Q \subseteq P$ of a Katz–Tao $(\delta, s, C)$-set
$P \subseteq X$ is a Katz–Tao $(\delta, s, C)$-set. -/
theorem IsKatzTaoSet.mono_subset {δ s C : ℝ} {P Q : Set X} (hQP : Q ⊆ P)
    (hP : IsKatzTaoSet δ s C P) :
    IsKatzTaoSet δ s C Q := by
  refine ⟨hP.finite.subset hQP, fun x r hr ↦ ?_⟩
  have hle : ((Q ∩ Metric.closedBall x r).ncard : ℝ) ≤ ((P ∩ Metric.closedBall x r).ncard : ℝ) := by
    exact_mod_cast
      ncard_le_ncard (inter_subset_inter_left _ hQP) (hP.finite.subset inter_subset_left)
  exact hle.trans (hP.ncard_inter_closedBall_le x hr)

/-- Constant monotonicity for Katz–Tao sets: if $\delta > 0$ and $C \le C'$, every Katz–Tao
$(\delta, s, C)$-set is a Katz–Tao $(\delta, s, C')$-set. -/
theorem IsKatzTaoSet.mono_const {δ s C C' : ℝ} {P : Set X} (hδ : 0 < δ) (hCC' : C ≤ C')
    (hP : IsKatzTaoSet δ s C P) :
    IsKatzTaoSet δ s C' P := by
  refine ⟨hP.finite, fun x r hr ↦ (hP.ncard_inter_closedBall_le x hr).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hCC' (Real.rpow_nonneg (div_nonneg (hδ.le.trans hr) hδ.le) s)

/-- Joint scale and constant monotonicity for Katz–Tao sets in the nonpositive-exponent regime:
if $0 < \delta \le \delta'$, $0 \le C \le C'$, and $s \le 0$, every Katz–Tao $(\delta, s, C)$-set is
a Katz–Tao $(\delta', s, C')$-set. -/
theorem IsKatzTaoSet.mono {δ δ' s C C' : ℝ} {P : Set X} (hδ : 0 < δ) (hδδ' : δ ≤ δ')
    (hs : s ≤ 0) (hC : 0 ≤ C) (hCC' : C ≤ C') (hP : IsKatzTaoSet δ s C P) :
    IsKatzTaoSet δ' s C' P := by
  refine ⟨hP.finite, fun x r hr ↦ ?_⟩
  have hδ' : 0 < δ' := hδ.trans_le hδδ'
  have hr0 : 0 < r := hδ'.trans_le hr
  have hC' : 0 ≤ C' := hC.trans hCC'
  calc ((P ∩ Metric.closedBall x r).ncard : ℝ)
    _ ≤ C * (r / δ) ^ s := hP.ncard_inter_closedBall_le x (hδδ'.trans hr)
    _ ≤ C' * (r / δ) ^ s :=
      mul_le_mul_of_nonneg_right hCC' (Real.rpow_nonneg (div_pos hr0 hδ).le s)
    _ ≤ C' * (r / δ') ^ s := by
      refine mul_le_mul_of_nonneg_left ?_ hC'
      have hneg := Real.rpow_le_rpow (div_pos hr0 hδ').le
        (div_le_div_of_nonneg_left hr0.le hδ hδδ') (neg_nonneg.mpr hs)
      rwa [Real.rpow_neg (div_pos hr0 hδ').le, Real.rpow_neg (div_pos hr0 hδ).le,
        inv_le_inv₀ (Real.rpow_pos_of_pos (div_pos hr0 hδ') s)
          (Real.rpow_pos_of_pos (div_pos hr0 hδ) s)] at hneg

/-- Constant monotonicity for discretized Frostman sets: if $\delta \ge 0$ and $C \le C'$, every
discretized Frostman $(\delta, s, C)$-set is a discretized Frostman $(\delta, s, C')$-set. -/
theorem IsFrostmanFiniteSet.mono_const {δ s C C' : ℝ} {P : Set X} (hδ : 0 ≤ δ) (hCC' : C ≤ C')
    (hP : IsFrostmanFiniteSet δ s C P) :
    IsFrostmanFiniteSet δ s C' P := by
  refine ⟨hP.finite, fun x r hr ↦ (hP.ncard_inter_closedBall_le x hr).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right hCC' (Real.rpow_nonneg (hδ.trans hr) s)

/-- Scale-threshold monotonicity for discretized Frostman sets: if $\delta \le \delta'$, every
discretized Frostman $(\delta, s, C)$-set is a discretized Frostman $(\delta', s, C)$-set. -/
theorem IsFrostmanFiniteSet.mono_delta {δ δ' s C : ℝ} {P : Set X} (hδδ' : δ ≤ δ')
    (hP : IsFrostmanFiniteSet δ s C P) :
    IsFrostmanFiniteSet δ' s C P :=
  ⟨hP.finite, fun x _ hr ↦ hP.ncard_inter_closedBall_le x (hδδ'.trans hr)⟩

/-- Joint scale-threshold and constant monotonicity for discretized Frostman sets: if
$0 \le \delta \le \delta'$ and $C \le C'$, every discretized Frostman $(\delta, s, C)$-set is a
discretized Frostman $(\delta', s, C')$-set. -/
theorem IsFrostmanFiniteSet.mono {δ δ' s C C' : ℝ} {P : Set X} (hδ : 0 ≤ δ) (hδδ' : δ ≤ δ')
    (hCC' : C ≤ C') (hP : IsFrostmanFiniteSet δ s C P) :
    IsFrostmanFiniteSet δ' s C' P :=
  (hP.mono_const hδ hCC').mono_delta hδδ'

/-- Concentration-fraction monotonicity for two-ends sets: if $\eta \le \eta'$, every
$(\rho, \eta)$-two-ends set is a $(\rho, \eta')$-two-ends set. -/
theorem IsTwoEndsSet.mono_eta {ρ η η' : ℝ} {P : Set X} (hη : η ≤ η') (hP : IsTwoEndsSet ρ η P) :
    IsTwoEndsSet ρ η' P :=
  ⟨hP.finite, hP.nonempty, fun x ↦
    (hP.ncard_inter_closedBall_le x).trans (mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg _))⟩

/-- Radius antitonicity for two-ends sets: if $\rho' \le \rho$, every $(\rho, \eta)$-two-ends set is
a $(\rho', \eta)$-two-ends set. -/
theorem IsTwoEndsSet.anti_rho {ρ ρ' η : ℝ} {P : Set X} (hρ : ρ' ≤ ρ) (hP : IsTwoEndsSet ρ η P) :
    IsTwoEndsSet ρ' η P := by
  refine ⟨hP.finite, hP.nonempty, fun x ↦ ?_⟩
  have hle : ((P ∩ Metric.closedBall x ρ').ncard : ℝ) ≤
      ((P ∩ Metric.closedBall x ρ).ncard : ℝ) := by
    exact_mod_cast ncard_le_ncard (inter_subset_inter_right _ (closedBall_subset_closedBall hρ))
      (hP.finite.subset inter_subset_left)
  exact hle.trans (hP.ncard_inter_closedBall_le x)

private lemma isometry_image_inter_closedBall {f : X → Y} (hf : Isometry f) (P : Set X) (x : X)
    (r : ℝ) :
    f '' P ∩ Metric.closedBall (f x) r = f '' (P ∩ Metric.closedBall x r) := by
  ext y
  simp only [mem_inter_iff, mem_image, Metric.mem_closedBall]
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hd⟩
    exact ⟨z, ⟨hz, by rwa [hf.dist_eq] at hd⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hd⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, by rwa [hf.dist_eq]⟩

/-- Bijective isometries preserve Katz–Tao $(\delta, s, C)$-sets in both directions. -/
theorem _root_.Isometry.isKatzTaoSet_image {f : X → Y} (hf : Isometry f) (hbij : Bijective f)
    {δ s C : ℝ} {P : Set X} :
    IsKatzTaoSet δ s C (f '' P) ↔ IsKatzTaoSet δ s C P := by
  constructor
  · rintro ⟨hfin_img, hbound⟩
    refine ⟨hfin_img.of_finite_image hbij.injective.injOn, fun x r hr ↦ ?_⟩
    have h := hbound (f x) r hr
    rwa [isometry_image_inter_closedBall hf, ncard_image_of_injective _ hbij.injective] at h
  · rintro ⟨hfin, hbound⟩
    refine ⟨hfin.image f, fun y r hr ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hbij.surjective y
    rw [isometry_image_inter_closedBall hf, ncard_image_of_injective _ hbij.injective]
    exact hbound x r hr

/-- Bijective isometries preserve discretized Frostman $(\delta, s, C)$-sets in both directions. -/
theorem _root_.Isometry.isFrostmanFiniteSet_image {f : X → Y} (hf : Isometry f)
    (hbij : Bijective f) {δ s C : ℝ} {P : Set X} :
    IsFrostmanFiniteSet δ s C (f '' P) ↔ IsFrostmanFiniteSet δ s C P := by
  constructor
  · rintro ⟨hfin_img, hbound⟩
    refine ⟨hfin_img.of_finite_image hbij.injective.injOn, fun x r hr ↦ ?_⟩
    have h := hbound (f x) r hr
    rwa [isometry_image_inter_closedBall hf, ncard_image_of_injective _ hbij.injective,
      ncard_image_of_injective _ hbij.injective] at h
  · rintro ⟨hfin, hbound⟩
    refine ⟨hfin.image f, fun y r hr ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hbij.surjective y
    rw [isometry_image_inter_closedBall hf, ncard_image_of_injective _ hbij.injective,
      ncard_image_of_injective _ hbij.injective]
    exact hbound x r hr

/-- Bijective isometries preserve $(\rho, \eta)$-two-ends sets in both directions. -/
theorem _root_.Isometry.isTwoEndsSet_image {f : X → Y} (hf : Isometry f) (hbij : Bijective f)
    {ρ η : ℝ} {P : Set X} :
    IsTwoEndsSet ρ η (f '' P) ↔ IsTwoEndsSet ρ η P := by
  constructor
  · rintro ⟨hfin_img, hne_img, hbound⟩
    refine ⟨hfin_img.of_finite_image hbij.injective.injOn, hne_img.of_image, fun x ↦ ?_⟩
    have h := hbound (f x)
    rwa [isometry_image_inter_closedBall hf, ncard_image_of_injective _ hbij.injective,
      ncard_image_of_injective _ hbij.injective] at h
  · rintro ⟨hfin, hne, hbound⟩
    refine ⟨hfin.image f, hne.image f, fun y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hbij.surjective y
    rw [isometry_image_inter_closedBall hf, ncard_image_of_injective _ hbij.injective,
      ncard_image_of_injective _ hbij.injective]
    exact hbound x

/-- Isometric equivalences preserve Katz–Tao $(\delta, s, C)$-sets. -/
theorem _root_.IsometryEquiv.isKatzTaoSet_image (e : X ≃ᵢ Y) {δ s C : ℝ} {P : Set X} :
    IsKatzTaoSet δ s C (e '' P) ↔ IsKatzTaoSet δ s C P :=
  e.isometry.isKatzTaoSet_image e.bijective

/-- Isometric equivalences preserve discretized Frostman $(\delta, s, C)$-sets. -/
theorem _root_.IsometryEquiv.isFrostmanFiniteSet_image (e : X ≃ᵢ Y) {δ s C : ℝ} {P : Set X} :
    IsFrostmanFiniteSet δ s C (e '' P) ↔ IsFrostmanFiniteSet δ s C P :=
  e.isometry.isFrostmanFiniteSet_image e.bijective

/-- Isometric equivalences preserve $(\rho, \eta)$-two-ends sets. -/
theorem _root_.IsometryEquiv.isTwoEndsSet_image (e : X ≃ᵢ Y) {ρ η : ℝ} {P : Set X} :
    IsTwoEndsSet ρ η (e '' P) ↔ IsTwoEndsSet ρ η P :=
  e.isometry.isTwoEndsSet_image e.bijective

/-- Rescaling bridge from discretized Frostman to Katz–Tao: if $P$ is a discretized Frostman
$(\delta, s, C)$-set with $\delta > 0$, $C \ge 0$, and $\# P \le M$, then $P$ is a Katz–Tao
$(\delta, s, C \delta^s M)$-set. -/
theorem IsFrostmanFiniteSet.isKatzTaoSet {δ s C M : ℝ} {P : Set X}
    (hP : IsFrostmanFiniteSet δ s C P) (hδ : 0 < δ) (hC : 0 ≤ C) (hM : (P.ncard : ℝ) ≤ M) :
    IsKatzTaoSet δ s (C * δ ^ s * M) P := by
  refine ⟨hP.finite, fun x r hr ↦ ?_⟩
  have hr0 : 0 ≤ r := hδ.le.trans hr
  have hδs : 0 < δ ^ s := Real.rpow_pos_of_pos hδ s
  calc ((P ∩ Metric.closedBall x r).ncard : ℝ)
    _ ≤ C * r ^ s * (P.ncard : ℝ) := hP.ncard_inter_closedBall_le x hr
    _ ≤ C * r ^ s * M :=
      mul_le_mul_of_nonneg_left hM (mul_nonneg hC (Real.rpow_nonneg hr0 s))
    _ = C * δ ^ s * M * (r / δ) ^ s := by
      rw [Real.div_rpow hr0 hδ.le s]
      field_simp [hδs.ne']

/-- Rescaling bridge from Katz–Tao to discretized Frostman: if $P$ is a Katz–Tao
$(\delta, s, C)$-set with $\delta > 0$, $C \ge 0$, and $0 < m \le \# P$, then $P$ is a discretized
Frostman $(\delta, s, C / (m \delta^s))$-set. -/
theorem IsKatzTaoSet.isFrostmanFiniteSet {δ s C m : ℝ} {P : Set X} (hP : IsKatzTaoSet δ s C P)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hm0 : 0 < m) (hm : m ≤ (P.ncard : ℝ)) :
    IsFrostmanFiniteSet δ s (C / (m * δ ^ s)) P := by
  refine ⟨hP.finite, fun x r hr ↦ ?_⟩
  have hr0 : 0 ≤ r := hδ.le.trans hr
  have hδs : 0 < δ ^ s := Real.rpow_pos_of_pos hδ s
  calc ((P ∩ Metric.closedBall x r).ncard : ℝ)
    _ ≤ C * (r / δ) ^ s := hP.ncard_inter_closedBall_le x hr
    _ = C / (m * δ ^ s) * r ^ s * m := by
      rw [Real.div_rpow hr0 hδ.le s]
      field_simp [hm0.ne', hδs.ne']
    _ ≤ C / (m * δ ^ s) * r ^ s * (P.ncard : ℝ) := by
      refine mul_le_mul_of_nonneg_left hm ?_
      exact mul_nonneg (div_nonneg hC (mul_pos hm0 hδs).le) (Real.rpow_nonneg hr0 s)

/-- Evaluating a nonempty discretized Frostman $(\delta, s, C)$-set at any scale $\rho \ge \delta$
yields a $(\rho, C \rho^s)$-two-ends set. -/
theorem IsFrostmanFiniteSet.isTwoEndsSet {δ s C ρ : ℝ} {P : Set X}
    (hP : IsFrostmanFiniteSet δ s C P) (hne : P.Nonempty) (hρ : δ ≤ ρ) :
    IsTwoEndsSet ρ (C * ρ ^ s) P :=
  ⟨hP.finite, hne, fun x ↦ hP.ncard_inter_closedBall_le x hρ⟩

/-- Evaluating a nonempty Katz–Tao $(\delta, s, C)$-set with $0 < \delta \le \rho$, $C \ge 0$, and
$0 < M \le \# P$ at scale $\rho$ yields a $(\rho, C (\rho / \delta)^s / M)$-two-ends set. -/
theorem IsKatzTaoSet.isTwoEndsSet {δ s C M ρ : ℝ} {P : Set X} (hP : IsKatzTaoSet δ s C P)
    (hne : P.Nonempty) (hM0 : 0 < M) (hM : M ≤ (P.ncard : ℝ)) (hδ : 0 < δ) (hρ : δ ≤ ρ)
    (hC : 0 ≤ C) :
    IsTwoEndsSet ρ (C * (ρ / δ) ^ s / M) P := by
  refine ⟨hP.finite, hne, fun x ↦ ?_⟩
  have hρ0 : 0 ≤ ρ := hδ.le.trans hρ
  calc ((P ∩ Metric.closedBall x ρ).ncard : ℝ)
    _ ≤ C * (ρ / δ) ^ s := hP.ncard_inter_closedBall_le x hρ
    _ = C * (ρ / δ) ^ s / M * M := (div_mul_cancel₀ _ hM0.ne').symm
    _ ≤ C * (ρ / δ) ^ s / M * (P.ncard : ℝ) := by
      refine mul_le_mul_of_nonneg_left hM ?_
      exact div_nonneg (mul_nonneg hC (Real.rpow_nonneg (div_nonneg hρ0 hδ.le) s)) hM0.le

end BridgeAndClosure

/-! ### Quantitative separation of two-ends sets -/

section Separation

variable {X : Type*} [PseudoMetricSpace X]

/-- Every $(\rho, \eta)$-two-ends set with $\rho \ge 0$ satisfies $1 \le \eta (\# P)$. -/
theorem IsTwoEndsSet.one_le_eta_mul_ncard {ρ η : ℝ} {P : Set X} (hP : IsTwoEndsSet ρ η P)
    (hρ : 0 ≤ ρ) :
    1 ≤ η * (P.ncard : ℝ) := by
  obtain ⟨x₀, hx₀⟩ := hP.nonempty
  have hmem : x₀ ∈ P ∩ Metric.closedBall x₀ ρ := ⟨hx₀, mem_closedBall_self hρ⟩
  have hpos : 1 ≤ (P ∩ Metric.closedBall x₀ ρ).ncard :=
    Nat.succ_le_of_lt ((ncard_pos (hP.finite.subset inter_subset_left)).mpr ⟨x₀, hmem⟩)
  exact (by exact_mod_cast hpos : (1 : ℝ) ≤ _).trans (hP.ncard_inter_closedBall_le x₀)

/-- Every $(\rho, \eta)$-two-ends set with $\rho \ge 0$ has $\eta > 0$. -/
theorem IsTwoEndsSet.eta_pos {ρ η : ℝ} {P : Set X} (hP : IsTwoEndsSet ρ η P) (hρ : 0 ≤ ρ) :
    0 < η := by
  have h1 : 1 ≤ η * (P.ncard : ℝ) := hP.one_le_eta_mul_ncard hρ
  have hcard : 0 < (P.ncard : ℝ) := by exact_mod_cast (ncard_pos hP.finite).mpr hP.nonempty
  exact pos_of_mul_pos_left (zero_lt_one.trans_le h1) hcard.le

/-- Exterior non-concentration: for any $(\rho, \eta)$-two-ends set $P$ and any center $x \in X$,
at least $(1 - \eta)(\# P)$ points of $P$ lie outside $\overline{B}(x, \rho)$. -/
theorem IsTwoEndsSet.le_ncard_diff_closedBall {ρ η : ℝ} {P : Set X} (hP : IsTwoEndsSet ρ η P)
    (x : X) :
    (1 - η) * (P.ncard : ℝ) ≤ ((P \ Metric.closedBall x ρ).ncard : ℝ) := by
  have hadd : ((P ∩ Metric.closedBall x ρ).ncard : ℝ) +
      ((P \ Metric.closedBall x ρ).ncard : ℝ) = (P.ncard : ℝ) := by
    exact_mod_cast ncard_inter_add_ncard_sdiff_eq_ncard P (Metric.closedBall x ρ) hP.finite
  have hub := hP.ncard_inter_closedBall_le x
  linarith

/-- If $P$ is a $(\rho, \eta)$-two-ends set with $\eta < 1$ (holding in particular whenever
$\rho \ge 0$ and $\eta < 1$), then for every $x \in X$ there exists $y \in P$ with
$\mathrm{dist}(y, x) > \rho$. -/
theorem IsTwoEndsSet.exists_lt_dist {ρ η : ℝ} {P : Set X} (hP : IsTwoEndsSet ρ η P) (hη : η < 1)
    (x : X) :
    ∃ y ∈ P, ρ < dist y x := by
  have hcard : 0 < (P.ncard : ℝ) := by exact_mod_cast (ncard_pos hP.finite).mpr hP.nonempty
  have hpos : 0 < ((P \ Metric.closedBall x ρ).ncard : ℝ) :=
    lt_of_lt_of_le (mul_pos (sub_pos.mpr hη) hcard) (hP.le_ncard_diff_closedBall x)
  obtain ⟨y, hyP, hyB⟩ := nonempty_of_ncard_ne_zero (by exact_mod_cast hpos.ne')
  exact ⟨y, hyP, not_le.mp (hyB ∘ mem_closedBall.mpr)⟩

/-- Every $(\rho, \eta)$-two-ends set with $\rho \ge 0$ and $\eta < 1$ has cardinality at least
$2$. -/
theorem IsTwoEndsSet.two_le_ncard {ρ η : ℝ} {P : Set X} (hP : IsTwoEndsSet ρ η P) (hρ : 0 ≤ ρ)
    (hη : η < 1) :
    2 ≤ P.ncard := by
  obtain ⟨x, hx⟩ := hP.nonempty
  obtain ⟨y, hy, hdist⟩ := hP.exists_lt_dist hη x
  have hyx : y ≠ x := by
    rintro rfl
    rw [dist_self] at hdist
    linarith
  have hsub : ({x, y} : Set X) ⊆ P := pair_subset hx hy
  calc 2 = ({x, y} : Set X).ncard := (ncard_pair hyx.symm).symm
    _ ≤ P.ncard := ncard_le_ncard hsub hP.finite

/-- Every $(\rho, \eta)$-two-ends set with $\eta < 1$ (holding in particular whenever $\rho \ge 0$
and $\eta < 1$) has metric diameter strictly larger than $\rho$. -/
theorem IsTwoEndsSet.lt_diam {ρ η : ℝ} {P : Set X} (hP : IsTwoEndsSet ρ η P) (hη : η < 1) :
    ρ < Metric.diam P := by
  obtain ⟨x, hx⟩ := hP.nonempty
  obtain ⟨y, hy, hdist⟩ := hP.exists_lt_dist hη x
  exact hdist.trans_le (dist_le_diam_of_mem hP.finite.isBounded hy hx)

/-- Quadratic lower bound on $\rho$-separated ordered pairs: every $(\rho, \eta)$-two-ends set $P$
contains at least $(1 - \eta)(\# P)^2$ ordered pairs $(x, y) \in P \times P$ with
$\mathrm{dist}(x, y) > \rho$. -/
theorem IsTwoEndsSet.le_ncard_separated_pairs {ρ η : ℝ} {P : Set X} (hP : IsTwoEndsSet ρ η P) :
    (1 - η) * (P.ncard : ℝ) ^ 2 ≤
      ({q : X × X | q.1 ∈ P ∧ q.2 ∈ P ∧ ρ < dist q.1 q.2}.ncard : ℝ) := by
  let S := {q : X × X | q.1 ∈ P ∧ q.2 ∈ P ∧ ρ < dist q.1 q.2}
  have hU : S = ⋃ x ∈ P, ({x} ×ˢ (P \ Metric.closedBall x ρ)) := by
    ext ⟨x, y⟩
    simp only [S, mem_ofPred_eq, mem_iUnion, mem_prod, mem_singleton_iff, mem_sdiff,
      Metric.mem_closedBall, not_le, dist_comm x y]
    exact ⟨fun ⟨hx, hy, hd⟩ ↦ ⟨x, hx, rfl, hy, hd⟩, fun ⟨_, hz, rfl, hy, hd⟩ ↦ ⟨hz, hy, hd⟩⟩
  have hdisj : P.PairwiseDisjoint fun x ↦ ({x} : Set X) ×ˢ (P \ Metric.closedBall x ρ) := by
    intro x₁ _ x₂ _ hne
    refine disjoint_left.mpr fun ⟨a, _⟩ h₁ h₂ ↦ hne ?_
    exact (mem_singleton_iff.mp h₁.1).symm.trans (mem_singleton_iff.mp h₂.1)
  have hcard : S.ncard = ∑ x ∈ hP.finite.toFinset, (P \ Metric.closedBall x ρ).ncard := by
    rw [hU, hP.finite.ncard_biUnion (fun x _ ↦ (finite_singleton x).prod hP.finite.sdiff) hdisj,
      finsum_mem_eq_finite_toFinset_sum _ hP.finite]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ncard_prod, ncard_singleton, one_mul]
  have hcast :
      (S.ncard : ℝ) = ∑ x ∈ hP.finite.toFinset, ((P \ Metric.closedBall x ρ).ncard : ℝ) := by
    exact_mod_cast hcard
  calc (1 - η) * (P.ncard : ℝ) ^ 2
    _ = (P.ncard : ℝ) * ((1 - η) * (P.ncard : ℝ)) := by ring
    _ = ∑ _ ∈ hP.finite.toFinset, (1 - η) * (P.ncard : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, ncard_eq_toFinset_card P hP.finite]
    _ ≤ ∑ x ∈ hP.finite.toFinset, ((P \ Metric.closedBall x ρ).ncard : ℝ) :=
      Finset.sum_le_sum fun x _ ↦ hP.le_ncard_diff_closedBall x
    _ = (S.ncard : ℝ) := hcast.symm

end Separation

/-! ### Multiscale two-ends stopping-time extraction -/

section MultiscaleExtraction

variable {X : Type*} [PseudoMetricSpace X]

/-- Multiscale two-ends stopping-time dichotomy: given a scale sequence
$r : \mathbb{N} \to \mathbb{R}$, a fraction $\eta > 0$, a step horizon $K > 0$, a center
$x_0 \in X$, and a nonempty finite set $P \subseteq \overline{B}(x_0, r(0))$, either some step
$k < K$ produces a subset $P' \subseteq P \cap \overline{B}(z, r(k))$ of size
$\# P' \ge \eta^k (\# P)$ that is an $(r(k + 1), \eta)$-two-ends set, or some closed ball
$\overline{B}(z, r(K))$ at the bottom scale captures strictly more than $\eta^K (\# P)$ points of
$P$. -/
theorem exists_twoEnds_subset_or_lt_ncard_inter_closedBall (r : ℕ → ℝ) {η : ℝ} (hη : 0 < η)
    {K : ℕ} (hK : 0 < K) (x₀ : X) {P : Set X} (hfin : P.Finite) (hne : P.Nonempty)
    (hsub₀ : P ⊆ Metric.closedBall x₀ (r 0)) :
    (∃ k < K, ∃ z : X, ∃ P' ⊆ P ∩ Metric.closedBall z (r k),
      η ^ k * (P.ncard : ℝ) ≤ (P'.ncard : ℝ) ∧ IsTwoEndsSet (r (k + 1)) η P') ∨
      ∃ z : X, η ^ K * (P.ncard : ℝ) < ((P ∩ Metric.closedBall z (r K)).ncard : ℝ) := by
  by_contra! h
  rcases h with ⟨hno, hbot⟩
  have hpos_P : 0 < (P.ncard : ℝ) := by exact_mod_cast (ncard_pos hfin).mpr hne
  have hstep : ∀ m ≤ K, ∃ z : X, ∃ Q ⊆ P ∩ Metric.closedBall z (r m),
      (m = 0 → Q = P) ∧ (0 < m → η ^ m * (P.ncard : ℝ) < (Q.ncard : ℝ)) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨x₀, P, subset_inter Subset.rfl hsub₀, fun _ ↦ rfl, fun hm ↦ (lt_irrefl 0 hm).elim⟩
    | succ k ih =>
      intro hkK
      have hk_lt : k < K := Nat.lt_of_succ_le hkK
      obtain ⟨z, Q, hQ_sub, hQ_zero, hQ_pos⟩ := ih hk_lt.le
      have hQ_fin : Q.Finite := hfin.subset (hQ_sub.trans inter_subset_left)
      have hQ_card_ge : η ^ k * (P.ncard : ℝ) ≤ (Q.ncard : ℝ) := by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · rw [hQ_zero rfl, pow_zero, one_mul]
        · exact (hQ_pos hk0).le
      have hQ_card_pos : 0 < (Q.ncard : ℝ) :=
        lt_of_lt_of_le (mul_pos (pow_pos hη k) hpos_P) hQ_card_ge
      have hQ_ne : Q.Nonempty := nonempty_of_ncard_ne_zero (by exact_mod_cast hQ_card_pos.ne')
      have hnot_twoEnds : ¬ IsTwoEndsSet (r (k + 1)) η Q :=
        fun hte ↦ hno k hk_lt z Q hQ_sub hQ_card_ge hte
      have hex_z' :
          ∃ z' : X, η * (Q.ncard : ℝ) < ((Q ∩ Metric.closedBall z' (r (k + 1))).ncard : ℝ) := by
        by_contra! hall
        exact hnot_twoEnds ⟨hQ_fin, hQ_ne, hall⟩
      obtain ⟨z', hz'⟩ := hex_z'
      refine ⟨z', Q ∩ Metric.closedBall z' (r (k + 1)),
        inter_subset_inter_left _ (hQ_sub.trans inter_subset_left),
        fun h0 ↦ (Nat.succ_ne_zero k h0).elim, fun _ ↦ ?_⟩
      calc η ^ (k + 1) * (P.ncard : ℝ)
        _ = η * (η ^ k * (P.ncard : ℝ)) := by rw [pow_succ']; ring
        _ ≤ η * (Q.ncard : ℝ) := mul_le_mul_of_nonneg_left hQ_card_ge hη.le
        _ < ((Q ∩ Metric.closedBall z' (r (k + 1))).ncard : ℝ) := hz'
  obtain ⟨z, Q, hQ_sub, -, hQ_pos⟩ := hstep K le_rfl
  have hle_P : (Q.ncard : ℝ) ≤ ((P ∩ Metric.closedBall z (r K)).ncard : ℝ) := by
    exact_mod_cast ncard_le_ncard hQ_sub (hfin.subset inter_subset_left)
  exact ((hQ_pos hK).trans_le hle_P).not_ge (hbot z)

/-- Unconditional multiscale two-ends extraction: if $P \subseteq \overline{B}(x_0, r(0))$ is
finite and nonempty and every closed ball of radius $r(K)$ contains at most $\eta^K (\# P)$ points
of $P$ ($\eta > 0$, $K > 0$), then there exist $k < K$, $z \in X$, and an
$(r(k + 1), \eta)$-two-ends subset $P' \subseteq P \cap \overline{B}(z, r(k))$ with
$\# P' \ge \eta^k (\# P)$. -/
theorem exists_twoEnds_subset_of_ncard_inter_closedBall_le (r : ℕ → ℝ) {η : ℝ} (hη : 0 < η)
    {K : ℕ} (hK : 0 < K) (x₀ : X) {P : Set X} (hfin : P.Finite) (hne : P.Nonempty)
    (hsub₀ : P ⊆ Metric.closedBall x₀ (r 0))
    (hbot : ∀ z : X, ((P ∩ Metric.closedBall z (r K)).ncard : ℝ) ≤ η ^ K * (P.ncard : ℝ)) :
    ∃ k < K, ∃ z : X, ∃ P' ⊆ P ∩ Metric.closedBall z (r k),
      η ^ k * (P.ncard : ℝ) ≤ (P'.ncard : ℝ) ∧ IsTwoEndsSet (r (k + 1)) η P' := by
  rcases exists_twoEnds_subset_or_lt_ncard_inter_closedBall r hη hK x₀ hfin hne hsub₀ with
    h | ⟨z, hz⟩
  · exact h
  · exact (hz.not_ge (hbot z)).elim

/-- Multiscale two-ends extraction for Katz–Tao sets: if $P \subseteq \overline{B}(x_0, r(0))$ is a
nonempty Katz–Tao $(\delta, s, C)$-set with $\eta > 0$, $K > 0$, $\delta \le r(K)$, and
$C (r(K) / \delta)^s \le \eta^K (\# P)$, then there exist $k < K$, $z \in X$, and an
$(r(k + 1), \eta)$-two-ends subset $P' \subseteq P \cap \overline{B}(z, r(k))$ with
$\# P' \ge \eta^k (\# P)$. -/
theorem IsKatzTaoSet.exists_twoEnds_subset {δ s C : ℝ} {P : Set X} (hP : IsKatzTaoSet δ s C P)
    (r : ℕ → ℝ) {η : ℝ} (hη : 0 < η) {K : ℕ} (hK : 0 < K) (x₀ : X) (hne : P.Nonempty)
    (hsub₀ : P ⊆ Metric.closedBall x₀ (r 0)) (hrK : δ ≤ r K)
    (hcap : C * (r K / δ) ^ s ≤ η ^ K * (P.ncard : ℝ)) :
    ∃ k < K, ∃ z : X, ∃ P' ⊆ P ∩ Metric.closedBall z (r k),
      η ^ k * (P.ncard : ℝ) ≤ (P'.ncard : ℝ) ∧ IsTwoEndsSet (r (k + 1)) η P' :=
  exists_twoEnds_subset_of_ncard_inter_closedBall_le r hη hK x₀ hP.finite hne hsub₀ fun z ↦
    (hP.ncard_inter_closedBall_le z hrK).trans hcap

end MultiscaleExtraction

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

private lemma ncard_pair_zero_one_inter_closedBall_le_one (x : ℝ) {r : ℝ} (hr : r < 1 / 2) :
    (({0, 1} : Set ℝ) ∩ Metric.closedBall x r).ncard ≤ 1 := by
  have hsub : ({0, 1} : Set ℝ) ∩ Metric.closedBall x r ⊆ {0} ∨
      ({0, 1} : Set ℝ) ∩ Metric.closedBall x r ⊆ {1} := by
    by_cases h0 : (0 : ℝ) ∈ Metric.closedBall x r
    · left
      rintro y ⟨hy, hyb⟩
      rcases hy with rfl | rfl
      · rfl
      · exfalso
        rw [Metric.mem_closedBall] at h0 hyb
        have h1 : (1 : ℝ) = dist (1 : ℝ) 0 := by
          rw [Real.dist_eq]
          norm_num
        have htri : dist (1 : ℝ) 0 ≤ dist 1 x + dist 0 x := dist_triangle_right 1 0 x
        linarith
    · right
      rintro y ⟨hy, hyb⟩
      rcases hy with rfl | rfl
      · exact (h0 hyb).elim
      · rfl
  rcases hsub with h | h
  · exact (ncard_le_ncard h (finite_singleton 0)).trans_eq (ncard_singleton 0)
  · exact (ncard_le_ncard h (finite_singleton 1)).trans_eq (ncard_singleton 1)

private lemma ncard_clustered_triple : ({0, 1 / 10, 1} : Set ℝ).ncard = 3 := by
  rw [ncard_insert_of_notMem (by norm_num) ((finite_singleton (1 : ℝ)).insert (1 / 10)),
    ncard_pair (by norm_num)]

private lemma two_le_ncard_clustered_triple_inter_closedBall {r : ℝ} (hr : 1 / 10 ≤ r) :
    2 ≤ (({0, 1 / 10, 1} : Set ℝ) ∩ Metric.closedBall 0 r).ncard := by
  have hfin : ({0, 1 / 10, 1} : Set ℝ).Finite :=
    ((finite_singleton (1 : ℝ)).insert (1 / 10)).insert 0
  have hsub : ({0, 1 / 10} : Set ℝ) ⊆ ({0, 1 / 10, 1} : Set ℝ) ∩ Metric.closedBall 0 r := by
    intro y hy
    rcases hy with rfl | rfl
    · exact ⟨Or.inl rfl, Metric.mem_closedBall_self (by linarith)⟩
    · refine ⟨Or.inr (Or.inl rfl), ?_⟩
      rw [Metric.mem_closedBall, Real.dist_eq]
      norm_num
      linarith
  calc 2 = ({0, 1 / 10} : Set ℝ).ncard := (ncard_pair (by norm_num)).symm
    _ ≤ (({0, 1 / 10, 1} : Set ℝ) ∩ Metric.closedBall 0 r).ncard :=
      ncard_le_ncard hsub (hfin.subset inter_subset_left)

/-- In $\mathbb{R}$, the two-point set $\{0, 1\}$ is a $(1/3, 1/2)$-two-ends set. -/
theorem isTwoEndsSet_pair_zero_one : IsTwoEndsSet (1 / 3) (1 / 2) ({0, 1} : Set ℝ) := by
  refine ⟨(finite_singleton (1 : ℝ)).insert 0, insert_nonempty 0 {1}, fun x ↦ ?_⟩
  rw [ncard_pair zero_ne_one]
  have hle1' : ((({0, 1} : Set ℝ) ∩ Metric.closedBall x (1 / 3)).ncard : ℝ) ≤ 1 := by
    exact_mod_cast ncard_pair_zero_one_inter_closedBall_le_one x (by norm_num)
  linarith

/-- No singleton $\{x\}$ in a pseudo-metric space is a $(\rho, \eta)$-two-ends set when $\rho \ge 0$
and $\eta < 1$. -/
theorem not_isTwoEndsSet_singleton {X : Type*} [PseudoMetricSpace X] (x : X) {ρ η : ℝ}
    (hρ : 0 ≤ ρ) (hη : η < 1) :
    ¬ IsTwoEndsSet ρ η ({x} : Set X) := by
  intro h
  have h2 : 2 ≤ ({x} : Set X).ncard := h.two_le_ncard hρ hη
  rw [ncard_singleton] at h2
  omega

/-- In $\mathbb{R}$, the clustered three-point set $\{0, 1/10, 1\}$ fails to be a
$(1/5, 1/2)$-two-ends set because $\overline{B}(0, 1/5)$ captures $\{0, 1/10\}$. -/
theorem not_isTwoEndsSet_clustered_triple :
    ¬ IsTwoEndsSet (1 / 5) (1 / 2) ({0, 1 / 10, 1} : Set ℝ) := by
  intro h
  have h2' : (2 : ℝ) ≤ ((({0, 1 / 10, 1} : Set ℝ) ∩ Metric.closedBall 0 (1 / 5)).ncard : ℝ) := by
    exact_mod_cast two_le_ncard_clustered_triple_inter_closedBall (by norm_num)
  have hub := h.ncard_inter_closedBall_le 0
  rw [ncard_clustered_triple] at hub
  norm_num at hub
  linarith

/-- Domain-authentic positive witness: there exists a subset of $\mathbb{R}$ that is a
$(1/3, 1/2)$-two-ends set with non-degenerate parameters $\rho > 0$ and $\eta < 1$. -/
theorem exists_isTwoEndsSet_real :
    ∃ P : Set ℝ, IsTwoEndsSet (1 / 3) (1 / 2) P :=
  ⟨{0, 1}, isTwoEndsSet_pair_zero_one⟩

/-- Domain-authentic negative witness: there exists a nonempty finite subset of $\mathbb{R}$ with at
least three elements that is not a $(1/5, 1/2)$-two-ends set. -/
theorem exists_not_isTwoEndsSet_real :
    ∃ P : Set ℝ, P.Finite ∧ 3 ≤ P.ncard ∧ ¬ IsTwoEndsSet (1 / 5) (1 / 2) P :=
  ⟨{0, 1 / 10, 1}, ((finite_singleton (1 : ℝ)).insert (1 / 10)).insert 0,
    ncard_clustered_triple.ge, not_isTwoEndsSet_clustered_triple⟩

/-- In $\mathbb{R}$, the two-point set $\{0, 1\}$ is a Katz–Tao $(1/4, 1, 1)$-set. -/
theorem isKatzTaoSet_pair_zero_one : IsKatzTaoSet (1 / 4) 1 1 ({0, 1} : Set ℝ) := by
  have hfin : ({0, 1} : Set ℝ).Finite := (finite_singleton (1 : ℝ)).insert 0
  refine ⟨hfin, fun x r hr ↦ ?_⟩
  rw [one_mul, Real.rpow_one]
  by_cases hlt : r < 1 / 2
  · have hle1 : ((({0, 1} : Set ℝ) ∩ Metric.closedBall x r).ncard : ℝ) ≤ 1 := by
      exact_mod_cast ncard_pair_zero_one_inter_closedBall_le_one x hlt
    linarith
  · have hle2 : ((({0, 1} : Set ℝ) ∩ Metric.closedBall x r).ncard : ℝ) ≤ 2 := by
      exact_mod_cast (ncard_le_ncard inter_subset_left hfin).trans_eq (ncard_pair zero_ne_one)
    linarith

/-- In $\mathbb{R}$, the two-point set $\{0, 1\}$ is a discretized Frostman $(1/4, 1, 2)$-set. -/
theorem isFrostmanFiniteSet_pair_zero_one : IsFrostmanFiniteSet (1 / 4) 1 2 ({0, 1} : Set ℝ) := by
  have hcard : (2 : ℝ) ≤ (({0, 1} : Set ℝ).ncard : ℝ) := by
    rw [ncard_pair zero_ne_one]
    norm_num
  have h := isKatzTaoSet_pair_zero_one.isFrostmanFiniteSet (by norm_num) zero_le_one
    zero_lt_two hcard
  convert h using 1
  norm_num

/-- In $\mathbb{R}$, the clustered three-point set $\{0, 1/10, 1\}$ fails to be a Katz–Tao
$(1/4, 1, 1)$-set because $\overline{B}(0, 1/4)$ captures $\{0, 1/10\}$. -/
theorem not_isKatzTaoSet_clustered_triple :
    ¬ IsKatzTaoSet (1 / 4) 1 1 ({0, 1 / 10, 1} : Set ℝ) := by
  intro h
  have h2' : (2 : ℝ) ≤ ((({0, 1 / 10, 1} : Set ℝ) ∩ Metric.closedBall 0 (1 / 4)).ncard : ℝ) := by
    exact_mod_cast two_le_ncard_clustered_triple_inter_closedBall (by norm_num)
  have hub := h.ncard_inter_closedBall_le 0 le_rfl
  rw [div_self (by norm_num), Real.rpow_one, mul_one] at hub
  linarith

/-- In $\mathbb{R}$, the clustered three-point set $\{0, 1/10, 1\}$ fails to be a discretized
Frostman $(1/4, 1, 2)$-set because $\overline{B}(0, 1/4)$ captures $\{0, 1/10\}$. -/
theorem not_isFrostmanFiniteSet_clustered_triple :
    ¬ IsFrostmanFiniteSet (1 / 4) 1 2 ({0, 1 / 10, 1} : Set ℝ) := by
  intro h
  have h2' : (2 : ℝ) ≤ ((({0, 1 / 10, 1} : Set ℝ) ∩ Metric.closedBall 0 (1 / 4)).ncard : ℝ) := by
    exact_mod_cast two_le_ncard_clustered_triple_inter_closedBall (by norm_num)
  have hub := h.ncard_inter_closedBall_le 0 le_rfl
  rw [ncard_clustered_triple] at hub
  norm_num at hub
  linarith

/-- Domain-authentic positive witness: there exists a subset of $\mathbb{R}$ with at least two
elements that is a Katz–Tao $(1/4, 1, 1)$-set. -/
theorem exists_isKatzTaoSet_real :
    ∃ P : Set ℝ, 2 ≤ P.ncard ∧ IsKatzTaoSet (1 / 4) 1 1 P :=
  ⟨{0, 1}, (ncard_pair zero_ne_one).ge, isKatzTaoSet_pair_zero_one⟩

/-- Domain-authentic negative witness: there exists a finite subset of $\mathbb{R}$ with at least
three elements that is not a Katz–Tao $(1/4, 1, 1)$-set. -/
theorem exists_not_isKatzTaoSet_real :
    ∃ P : Set ℝ, P.Finite ∧ 3 ≤ P.ncard ∧ ¬ IsKatzTaoSet (1 / 4) 1 1 P :=
  ⟨{0, 1 / 10, 1}, ((finite_singleton (1 : ℝ)).insert (1 / 10)).insert 0,
    ncard_clustered_triple.ge, not_isKatzTaoSet_clustered_triple⟩

/-- Domain-authentic positive witness: there exists a subset of $\mathbb{R}$ with at least two
elements that is a discretized Frostman $(1/4, 1, 2)$-set. -/
theorem exists_isFrostmanFiniteSet_real :
    ∃ P : Set ℝ, 2 ≤ P.ncard ∧ IsFrostmanFiniteSet (1 / 4) 1 2 P :=
  ⟨{0, 1}, (ncard_pair zero_ne_one).ge, isFrostmanFiniteSet_pair_zero_one⟩

/-- Domain-authentic negative witness: there exists a finite subset of $\mathbb{R}$ with at least
three elements that is not a discretized Frostman $(1/4, 1, 2)$-set. -/
theorem exists_not_isFrostmanFiniteSet_real :
    ∃ P : Set ℝ, P.Finite ∧ 3 ≤ P.ncard ∧ ¬ IsFrostmanFiniteSet (1 / 4) 1 2 P :=
  ⟨{0, 1 / 10, 1}, ((finite_singleton (1 : ℝ)).insert (1 / 10)).insert 0,
    ncard_clustered_triple.ge, not_isFrostmanFiniteSet_clustered_triple⟩

end Witnesses

end Metric
