module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Solovay Interval Partitions, Effective Gaps, and Overlap Estimates

This module develops the combinatorial interval-partition machinery used in quantitative shearing
estimates for unipotent flows (Ratner 1979, Solovay's existence of large intervals):

1. **Interval length, distance, and effective gaps**: `intervalLength`, `intervalDist`,
   `HasEffectiveGap`, `HasNoEffectiveGapFromZero`, `intervalFamilyMeasure`, and
   `IsDisjointSubintervalFamily`, together with monotonicity under interval containment
   (`hasNoEffectiveGapFromZero_of_subset`), symmetric gap properties, and geometric span bounds for
   chains without effective gaps.
2. **Dyadic scale-step and Solovay's existence of large intervals theorem**: for any exponent
   `ρ > 0`, we define the explicit constant `solovayTheta ρ ∈ (0, 1)` and prove that if a finite
   family of disjoint good subintervals in `[a, b]` (`b - a > 1`) satisfies pairwise
   `ρ`-effective gaps, pairwise separation `≥ 1` (or every good interval has length `≥ 1`, or
   every complementary bad interval has length `≥ 1`), and every good interval has length
   `≤ (3/4)(b - a)`, then the complement ("bad") measure is at least `solovayTheta ρ * (b - a)`.
   In contrapositive form, if the good intervals cover measure `> (1 - solovayTheta ρ) * (b - a)`,
   there exists a good interval of length `> (3/4)(b - a)`.
3. **Subinterval overlap lemmas**: any two subintervals of `[0, L]` (`L > 0`) of length
   `> (3/4) L` overlap in an interval of length `> (1/2) L`, and any three subintervals of `[0, L]`
   each of length `> (3/4) L` have triple intersection of length `> (1/4) L` (and `> 0` already
   for length `> (2/3) L`).

## Main definitions

- `PaperLib.Dynamics.intervalLength`, `PaperLib.Dynamics.intervalDist`,
  `PaperLib.Dynamics.intervalFamilyMeasure`, `PaperLib.Dynamics.HasEffectiveGap`,
  `PaperLib.Dynamics.HasNoEffectiveGapFromZero`, `PaperLib.Dynamics.IsDisjointSubintervalFamily`
- `PaperLib.Dynamics.solovayStepConst`, `PaperLib.Dynamics.solovayTheta`

## Main results

- `PaperLib.Dynamics.hasEffectiveGap_symm`, `PaperLib.Dynamics.hasNoEffectiveGapFromZero_of_subset`,
  `PaperLib.Dynamics.bar_l_succ_le_three_mul_rpow_of_no_effective_gap`,
  `PaperLib.Dynamics.intervalFamilyMeasure_le`
- `PaperLib.Dynamics.solovayTheta_mem_Ioo`, `PaperLib.Dynamics.solovayScaleBadMeasure_step`,
  `PaperLib.Dynamics.exp_neg_div_le_prod_inv_one_add_geom`
- `PaperLib.Dynamics.solovay_bad_measure_ge`,
  `PaperLib.Dynamics.solovay_bad_measure_ge_of_good_length_ge_one`,
  `PaperLib.Dynamics.solovay_partition_bad_measure_ge`,
  `PaperLib.Dynamics.exists_good_interval_gt_three_fourths`
- `PaperLib.Dynamics.overlapping_subintervals_of_length_gt_three_fourths`,
  `PaperLib.Dynamics.triple_overlapping_subintervals_of_length_gt_three_fourths`,
  `PaperLib.Dynamics.triple_overlapping_subintervals_of_length_gt_two_thirds`

## References

- M. Ratner, *The cartesian square of the horocycle flow is not loosely Bernoulli*,
  Israel J. Math. (1979), doi:10.1007/bf02761825.
- M. Ratner, *On Raghunathan's Measure Conjecture*,
  Ann. of Math. (1991), doi:10.2307/2944357.
- M. Einsiedler and T. Ward, *Ergodic Theory*, Graduate Texts in Mathematics 259,
  Springer-Verlag, London, 2011, doi:10.1007/978-0-85729-021-2.
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Encyclopedia of Mathematics and its Applications 54, Cambridge University Press, Cambridge, 1995,
  doi:10.1017/cbo9780511809187.
-/

public section

namespace PaperLib.Dynamics

open Finset

section BasicIntervalDefs

/-- The nonnegative length $\max(0, y - x)$ of a closed real interval $[x, y]$. -/
@[expose]
def intervalLength (x y : ℝ) : ℝ :=
  max 0 (y - x)

/-- Definitional unfolding of `intervalLength`. -/
lemma intervalLength_def (x y : ℝ) : intervalLength x y = max 0 (y - x) := rfl

/-- Evaluation formula for `intervalLength`. -/
@[grind =]
lemma intervalLength_apply (x y : ℝ) : intervalLength x y = max 0 (y - x) := rfl

/-- The interval length `intervalLength x y` is always nonnegative. -/
lemma intervalLength_nonneg (x y : ℝ) : 0 ≤ intervalLength x y :=
  le_max_left 0 (y - x)

/-- When `x ≤ y`, `intervalLength x y` equals `y - x`. -/
lemma intervalLength_of_le {x y : ℝ} (h : x ≤ y) : intervalLength x y = y - x :=
  max_eq_right (sub_nonneg.mpr h)

/-- The symmetric gap distance $\max(0, \max(x_2 - y_1, x_1 - y_2))$ between two closed real
intervals $[x_1, y_1]$ and $[x_2, y_2]$. -/
@[expose]
def intervalDist (x₁ y₁ x₂ y₂ : ℝ) : ℝ :=
  max 0 (max (x₂ - y₁) (x₁ - y₂))

/-- Definitional unfolding of `intervalDist`. -/
lemma intervalDist_def (x₁ y₁ x₂ y₂ : ℝ) :
    intervalDist x₁ y₁ x₂ y₂ = max 0 (max (x₂ - y₁) (x₁ - y₂)) := rfl

/-- Evaluation formula for `intervalDist`. -/
@[grind =]
lemma intervalDist_apply (x₁ y₁ x₂ y₂ : ℝ) :
    intervalDist x₁ y₁ x₂ y₂ = max 0 (max (x₂ - y₁) (x₁ - y₂)) := rfl

/-- The gap distance `intervalDist` between two intervals is always nonnegative. -/
lemma intervalDist_nonneg (x₁ y₁ x₂ y₂ : ℝ) : 0 ≤ intervalDist x₁ y₁ x₂ y₂ :=
  le_max_left 0 _

/-- Symmetry of the gap distance `intervalDist` between two intervals. -/
lemma intervalDist_symm (x₁ y₁ x₂ y₂ : ℝ) :
    intervalDist x₁ y₁ x₂ y₂ = intervalDist x₂ y₂ x₁ y₁ := by
  simp only [intervalDist_apply, max_comm (x₂ - y₁) (x₁ - y₂)]

/-- When `[x₁, y₁]` lies to the left of `[x₂, y₂]` (`x₁ ≤ y₁ ≤ x₂ ≤ y₂`), their gap distance equals
`x₂ - y₁`. -/
lemma intervalDist_of_le {x₁ y₁ x₂ y₂ : ℝ} (h₁ : x₁ ≤ y₁) (h₂ : x₂ ≤ y₂) (h12 : y₁ ≤ x₂) :
    intervalDist x₁ y₁ x₂ y₂ = x₂ - y₁ := by
  rw [intervalDist_apply]
  have hge : x₁ - y₂ ≤ x₂ - y₁ := by linarith
  rw [max_eq_left hge, max_eq_right (sub_nonneg.mpr h12)]

/-- Two intervals $[x_1, y_1]$ and $[x_2, y_2]$ have a $\rho$-effective gap if their separation
satisfies $d([x_1, y_1], [x_2, y_2]) \ge (\min(\mathrm{len}([x_1, y_1]),
\mathrm{len}([x_2, y_2])))^{1 + \rho}$. -/
@[expose]
def HasEffectiveGap (ρ x₁ y₁ x₂ y₂ : ℝ) : Prop :=
  (min (intervalLength x₁ y₁) (intervalLength x₂ y₂)) ^ (1 + ρ) ≤ intervalDist x₁ y₁ x₂ y₂

/-- Definitional unfolding of `HasEffectiveGap`. -/
lemma hasEffectiveGap_def (ρ x₁ y₁ x₂ y₂ : ℝ) :
    HasEffectiveGap ρ x₁ y₁ x₂ y₂ =
      ((min (intervalLength x₁ y₁) (intervalLength x₂ y₂)) ^ (1 + ρ) ≤
        intervalDist x₁ y₁ x₂ y₂) := rfl

/-- Characterization of `HasEffectiveGap` in terms of `intervalLength` and `intervalDist`. -/
@[grind =]
lemma hasEffectiveGap_iff (ρ x₁ y₁ x₂ y₂ : ℝ) :
    HasEffectiveGap ρ x₁ y₁ x₂ y₂ ↔
      (min (intervalLength x₁ y₁) (intervalLength x₂ y₂)) ^ (1 + ρ) ≤
        intervalDist x₁ y₁ x₂ y₂ := Iff.rfl

/-- Symmetry of the $\rho$-effective gap relation between two intervals. -/
theorem hasEffectiveGap_symm {ρ x₁ y₁ x₂ y₂ : ℝ} (h : HasEffectiveGap ρ x₁ y₁ x₂ y₂) :
    HasEffectiveGap ρ x₂ y₂ x₁ y₁ := by
  rw [hasEffectiveGap_iff] at h ⊢
  rwa [min_comm, intervalDist_symm]

/-- There exist intervals and an exponent `ρ > 0` satisfying `HasEffectiveGap`. -/
theorem exists_hasEffectiveGap : ∃ ρ x₁ y₁ x₂ y₂ : ℝ, 0 < ρ ∧ HasEffectiveGap ρ x₁ y₁ x₂ y₂ := by
  refine ⟨1, 0, 1, 3, 4, zero_lt_one, ?_⟩
  rw [hasEffectiveGap_iff, intervalLength_of_le (by norm_num),
    intervalLength_of_le (by norm_num),
    intervalDist_of_le (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- There exist intervals and an exponent `ρ > 0` failing `HasEffectiveGap`. -/
theorem exists_not_hasEffectiveGap :
    ∃ ρ x₁ y₁ x₂ y₂ : ℝ, 0 < ρ ∧ ¬ HasEffectiveGap ρ x₁ y₁ x₂ y₂ := by
  refine ⟨1, 0, 2, 3, 5, zero_lt_one, ?_⟩
  rw [hasEffectiveGap_iff, intervalLength_of_le (by norm_num),
    intervalLength_of_le (by norm_num),
    intervalDist_of_le (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Non-strict separation bound between an initial interval $[0, \bar{l}]$ and a subsequent
interval $[l', \bar{l}']$: $l' - \bar{l} \le (\min(\bar{l}, \bar{l}' - l'))^{1 + \rho}$.
For ordered intervals ($0 \le \bar{l}$, $l' \le \bar{l}'$), this expresses the absence of a
strict $\rho$-effective gap (overlapping `HasEffectiveGap` at equality). -/
@[expose]
def HasNoEffectiveGapFromZero (ρ lBar l' lBar' : ℝ) : Prop :=
  l' - lBar ≤ (min lBar (lBar' - l')) ^ (1 + ρ)

/-- Definitional unfolding of `HasNoEffectiveGapFromZero`. -/
lemma hasNoEffectiveGapFromZero_def (ρ lBar l' lBar' : ℝ) :
    HasNoEffectiveGapFromZero ρ lBar l' lBar' =
      (l' - lBar ≤ (min lBar (lBar' - l')) ^ (1 + ρ)) := rfl

/-- Characterization of `HasNoEffectiveGapFromZero` as an explicit separation inequality. -/
@[grind =]
lemma hasNoEffectiveGapFromZero_iff (ρ lBar l' lBar' : ℝ) :
    HasNoEffectiveGapFromZero ρ lBar l' lBar' ↔
      l' - lBar ≤ (min lBar (lBar' - l')) ^ (1 + ρ) := Iff.rfl

/-- There exist ordered intervals and `ρ > 0` satisfying `HasNoEffectiveGapFromZero`. -/
theorem exists_hasNoEffectiveGapFromZero :
    ∃ ρ lBar l' lBar' : ℝ, 0 < ρ ∧ 0 < lBar ∧ lBar < l' ∧ l' < lBar' ∧
      HasNoEffectiveGapFromZero ρ lBar l' lBar' := by
  refine ⟨1, 2, 3, 5, zero_lt_one, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hasNoEffectiveGapFromZero_iff]
  norm_num

/-- There exist ordered intervals and `ρ > 0` failing `HasNoEffectiveGapFromZero`. -/
theorem exists_not_hasNoEffectiveGapFromZero :
    ∃ ρ lBar l' lBar' : ℝ, 0 < ρ ∧ 0 < lBar ∧ lBar < l' ∧ l' < lBar' ∧
      ¬ HasNoEffectiveGapFromZero ρ lBar l' lBar' := by
  refine ⟨1, 2, 10, 12, zero_lt_one, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hasNoEffectiveGapFromZero_iff]
  norm_num

/-- Monotonicity of `HasNoEffectiveGapFromZero` under enlarging both intervals: if
$[0, \bar{l}_1] \subseteq [0, \bar{l}_2]$ and $[l'_1, \bar{l}'_1] \subseteq [l'_2, \bar{l}'_2]$
with $\rho \ge 0$, $0 \le \bar{l}_1$, and $l'_1 \le \bar{l}'_1$, then `HasNoEffectiveGapFromZero`
for the smaller intervals implies the same for the larger ones. -/
theorem hasNoEffectiveGapFromZero_of_subset {ρ xBar_g y_g yBar_g xBar_h y_h yBar_h : ℝ}
    (hρ : 0 ≤ ρ) (hx_nonneg : 0 ≤ xBar_g) (hy_g : y_g ≤ yBar_g)
    (hx_le : xBar_g ≤ xBar_h) (hy_le : y_h ≤ y_g) (hyBar_le : yBar_g ≤ yBar_h)
    (hgap_g : HasNoEffectiveGapFromZero ρ xBar_g y_g yBar_g) :
    HasNoEffectiveGapFromZero ρ xBar_h y_h yBar_h := by
  rw [hasNoEffectiveGapFromZero_iff] at hgap_g ⊢
  have hsub_le : y_h - xBar_h ≤ y_g - xBar_g := by linarith
  have hmin_le : min xBar_g (yBar_g - y_g) ≤ min xBar_h (yBar_h - y_h) :=
    min_le_min hx_le (by linarith)
  have hmin_nonneg : 0 ≤ min xBar_g (yBar_g - y_g) := le_min hx_nonneg (by linarith)
  have hrpow_le :
      (min xBar_g (yBar_g - y_g)) ^ (1 + ρ) ≤ (min xBar_h (yBar_h - y_h)) ^ (1 + ρ) :=
    Real.rpow_le_rpow hmin_nonneg hmin_le (by linarith)
  exact (hsub_le.trans hgap_g).trans hrpow_le

/-- Geometric-growth span bound when two intervals $[0, \bar{l}]$ and $[l', \bar{l}']$ have no
$\rho$-effective gap from zero and the second interval is no longer than the gap: if
$1 \le \bar{l}$, $l' \le \bar{l}'$, $\bar{l}' - l' \le l' - \bar{l}$, and
`HasNoEffectiveGapFromZero ρ lBar l' lBar'`, then $\bar{l}' \le 3 \bar{l}^{1 + \rho}$. -/
theorem bar_l_succ_le_three_mul_rpow_of_no_effective_gap {ρ lBar l' lBar' : ℝ}
    (hρ : 0 ≤ ρ) (hlBar : 1 ≤ lBar) (hle : l' ≤ lBar')
    (hlen : lBar' - l' ≤ l' - lBar)
    (hgap : HasNoEffectiveGapFromZero ρ lBar l' lBar') :
    lBar' ≤ 3 * lBar ^ (1 + ρ) := by
  rw [hasNoEffectiveGapFromZero_iff] at hgap
  have hlBar_pos : 0 < lBar := lt_of_lt_of_le zero_lt_one hlBar
  have hmin_nonneg : 0 ≤ min lBar (lBar' - l') := le_min hlBar_pos.le (sub_nonneg.mpr hle)
  have hgap_le : l' - lBar ≤ lBar ^ (1 + ρ) :=
    hgap.trans (Real.rpow_le_rpow hmin_nonneg (min_le_left _ _) (by linarith))
  have hlBar_le_rpow : lBar ≤ lBar ^ (1 + ρ) := by
    calc lBar = lBar ^ (1 : ℝ) := (Real.rpow_one lBar).symm
      _ ≤ lBar ^ (1 + ρ) := Real.rpow_le_rpow_of_exponent_le hlBar (by linarith)
  linarith

/-- Total length $\sum_{i \in s} \mathrm{len}([x_i, y_i])$ of a finite family of intervals. -/
@[expose]
def intervalFamilyMeasure {ι : Type*} (s : Finset ι) (x y : ι → ℝ) : ℝ :=
  ∑ i ∈ s, intervalLength (x i) (y i)

/-- Definitional unfolding of `intervalFamilyMeasure`. -/
lemma intervalFamilyMeasure_def {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    intervalFamilyMeasure s x y = ∑ i ∈ s, intervalLength (x i) (y i) := rfl

/-- Evaluation formula for `intervalFamilyMeasure`. -/
@[grind =]
lemma intervalFamilyMeasure_apply {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    intervalFamilyMeasure s x y = ∑ i ∈ s, intervalLength (x i) (y i) := rfl

/-- The total length `intervalFamilyMeasure s x y` of a finite interval family is nonnegative. -/
lemma intervalFamilyMeasure_nonneg {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    0 ≤ intervalFamilyMeasure s x y :=
  Finset.sum_nonneg fun i _ ↦ intervalLength_nonneg (x i) (y i)

/-- A finite family $\{[x_i, y_i]\}_{i \in s}$ is a disjoint subinterval family inside $[a, b]$ if
each interval satisfies $a \le x_i \le y_i \le b$ and distinct intervals are separated in the
linear order ($y_i \le x_j$ or $y_j \le x_i$). -/
@[expose]
def IsDisjointSubintervalFamily {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (a b : ℝ) : Prop :=
  (∀ i ∈ s, a ≤ x i ∧ x i ≤ y i ∧ y i ≤ b) ∧
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → y i ≤ x j ∨ y j ≤ x i)

/-- Definitional unfolding of `IsDisjointSubintervalFamily`. -/
lemma isDisjointSubintervalFamily_def {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (a b : ℝ) :
    IsDisjointSubintervalFamily s x y a b =
      ((∀ i ∈ s, a ≤ x i ∧ x i ≤ y i ∧ y i ≤ b) ∧
        (∀ i ∈ s, ∀ j ∈ s, i ≠ j → y i ≤ x j ∨ y j ≤ x i)) := rfl

/-- Characterization of `IsDisjointSubintervalFamily` via endpoint bounds and pairwise
separation. -/
@[grind =]
lemma isDisjointSubintervalFamily_iff {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (a b : ℝ) :
    IsDisjointSubintervalFamily s x y a b ↔
      (∀ i ∈ s, a ≤ x i ∧ x i ≤ y i ∧ y i ≤ b) ∧
        (∀ i ∈ s, ∀ j ∈ s, i ≠ j → y i ≤ x j ∨ y j ≤ x i) := Iff.rfl

/-- There exists a nonempty disjoint subinterval family on `Fin 2`. -/
theorem exists_isDisjointSubintervalFamily :
    ∃ (s : Finset (Fin 2)) (x y : Fin 2 → ℝ) (a b : ℝ),
      s.Nonempty ∧ a < b ∧ IsDisjointSubintervalFamily s x y a b := by
  refine ⟨Finset.univ, fun i ↦ if i = 0 then 0 else 2, fun i ↦ if i = 0 then 1 else 3,
    0, 3, Finset.univ_nonempty, by norm_num, ?_⟩
  rw [isDisjointSubintervalFamily_iff]
  refine ⟨fun i _ ↦ ?_, fun i _ j _ hij ↦ ?_⟩
  · fin_cases i <;> norm_num
  · fin_cases i <;> fin_cases j <;> simp_all

/-- There exists a nonempty interval family on `Fin 2` that is not disjoint. -/
theorem exists_not_isDisjointSubintervalFamily :
    ∃ (s : Finset (Fin 2)) (x y : Fin 2 → ℝ) (a b : ℝ),
      s.Nonempty ∧ a < b ∧ ¬ IsDisjointSubintervalFamily s x y a b := by
  refine ⟨Finset.univ, fun i ↦ if i = 0 then 0 else 1, fun i ↦ if i = 0 then 2 else 3,
    0, 3, Finset.univ_nonempty, by norm_num, ?_⟩
  rw [isDisjointSubintervalFamily_iff]
  rintro ⟨_, hdisj⟩
  have h := hdisj 0 (Finset.mem_univ _) 1 (Finset.mem_univ _) (by decide)
  norm_num at h

/-- Restriction of a disjoint subinterval family to any subfinset preserves disjointness. -/
lemma isDisjointSubintervalFamily_subset {ι : Type*} {s t : Finset ι} {x y : ι → ℝ} {a b : ℝ}
    (hst : t ⊆ s) (h : IsDisjointSubintervalFamily s x y a b) :
    IsDisjointSubintervalFamily t x y a b := by
  rw [isDisjointSubintervalFamily_iff] at h ⊢
  exact ⟨fun i hi ↦ h.1 i (hst hi), fun i hi j hj hij ↦ h.2 i (hst hi) j (hst hj) hij⟩

end BasicIntervalDefs

section SolovayCombinatorics

/-- Induction on cardinality to order any finite disjoint subinterval family inside `[a, b]`
from left to right: `y (e k₁) ≤ x (e k₂)` whenever `k₁ < k₂`. -/
private lemma exists_ordered_equiv_of_isDisjointSubintervalFamily {ι : Type*}
    (s : Finset ι) (x y : ι → ℝ) {a b : ℝ}
    (hdisj : IsDisjointSubintervalFamily s x y a b) :
    ∃ e : Fin s.card ≃ s,
      (∀ k : Fin s.card, a ≤ x (e k).1 ∧ x (e k).1 ≤ y (e k).1 ∧ y (e k).1 ≤ b) ∧
      (∀ k₁ k₂ : Fin s.card, k₁ < k₂ → y (e k₁).1 ≤ x (e k₂).1) := by
  classical
  induction hcard : s.card generalizing s with
  | zero =>
    have hempty : s = ∅ := Finset.card_eq_zero.mp hcard
    subst hempty
    exact ⟨Equiv.equivOfIsEmpty (Fin 0) (∅ : Finset ι), fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩
  | succ n ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun i ↦ x i + y i) hne
    let s' := s.erase i₀
    have hs'_card : s'.card = n := by
      rw [Finset.card_erase_of_mem hi₀, hcard]; rfl
    have hs'_sub : s' ⊆ s := Finset.erase_subset i₀ s
    have hdisj' : IsDisjointSubintervalFamily s' x y a b :=
      isDisjointSubintervalFamily_subset hs'_sub hdisj
    obtain ⟨e', _, hord'⟩ := ih s' hdisj' hs'_card
    have hright : ∀ j ∈ s', y j ≤ x i₀ := by
      intro j hj
      have hj_s : j ∈ s := hs'_sub hj
      have hj_ne : j ≠ i₀ := Finset.ne_of_mem_erase hj
      have hsum_le : x j + y j ≤ x i₀ + y i₀ := hmax j hj_s
      rcases hdisj.2 j hj_s i₀ hi₀ hj_ne with h1 | h2
      · exact h1
      · linarith
    let f : Fin (n + 1) → s := fun k ↦
      Fin.lastCases ⟨i₀, hi₀⟩ (fun k' ↦ ⟨(e' k').1, hs'_sub (e' k').2⟩) k
    have hf_inj : Function.Injective f := by
      intro k₁ k₂
      induction k₁ using Fin.lastCases with
      | last =>
        induction k₂ using Fin.lastCases with
        | last => intro _; rfl
        | cast k₂' =>
          intro h
          simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc, Subtype.mk.injEq] at h
          have hmem : (e' k₂').1 ∈ s' := (e' k₂').2
          rw [← h] at hmem
          exact absurd hmem (Finset.notMem_erase i₀ s)
      | cast k₁' =>
        induction k₂ using Fin.lastCases with
        | last =>
          intro h
          simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc, Subtype.mk.injEq] at h
          have hmem : (e' k₁').1 ∈ s' := (e' k₁').2
          rw [h] at hmem
          exact absurd hmem (Finset.notMem_erase i₀ s)
        | cast k₂' =>
          intro h
          simp only [f, Fin.lastCases_castSucc, Subtype.mk.injEq] at h
          exact congrArg Fin.castSucc (e'.injective (Subtype.ext h))
    have hf_bij : Function.Bijective f := by
      refine ⟨hf_inj, ?_⟩
      have hcards : Fintype.card (Fin (n + 1)) = Fintype.card s := by simp [hcard]
      exact ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcards⟩).2
    let e : Fin (n + 1) ≃ s := Equiv.ofBijective f hf_bij
    refine ⟨e, fun k ↦ hdisj.1 (e k).1 (e k).2, fun k₁ k₂ ↦ ?_⟩
    induction k₁ using Fin.lastCases with
    | last =>
      intro hk
      exact absurd hk (not_lt_of_ge (Fin.le_last k₂))
    | cast k₁' =>
      induction k₂ using Fin.lastCases with
      | last =>
        intro _
        simp only [e, Equiv.ofBijective_apply, f, Fin.lastCases_castSucc, Fin.lastCases_last]
        exact hright _ (e' k₁').2
      | cast k₂' =>
        intro hlt
        simp only [e, Equiv.ofBijective_apply, f, Fin.lastCases_castSucc]
        exact hord' k₁' k₂' (Fin.castSucc_lt_castSucc_iff.mp hlt)

/-- Reindexing `intervalFamilyMeasure` along an ordering equivalence `e : Fin s.card ≃ s`. -/
private lemma intervalFamilyMeasure_eq_sum_equiv {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (e : Fin s.card ≃ s) (hmem : ∀ k : Fin s.card, x (e k).1 ≤ y (e k).1) :
    intervalFamilyMeasure s x y = ∑ k : Fin s.card, (y (e k).1 - x (e k).1) := by
  rw [intervalFamilyMeasure_apply, ← Finset.sum_attach s]
  have hbij : ∑ z ∈ s.attach, intervalLength (x z.1) (y z.1) =
      ∑ k : Fin s.card, intervalLength (x (e k).1) (y (e k).1) := by
    refine Finset.sum_bij (fun (z : s) _ ↦ e.symm z) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro z₁ _ z₂ _ h; exact e.symm.injective h
    · intro k _; exact ⟨e k, Finset.mem_attach _ _, e.symm_apply_apply k⟩
    · intro z _; simp [Equiv.apply_symm_apply]
  rw [hbij]
  exact Finset.sum_congr rfl fun k _ ↦ intervalLength_of_le (hmem k)

/-- Telescoping lower bound on the complement of `n` ordered disjoint subintervals in `[a, b]`
with consecutive gaps `≥ d`: `(n - 1) * d ≤ (b - a) - ∑ k, (v k - u k)`. -/
private lemma ordered_intervals_complement_ge {n : ℕ} {a b d : ℝ} {u v : Fin n → ℝ}
    (hab : a ≤ b)
    (hm : ∀ k, a ≤ u k ∧ u k ≤ v k ∧ v k ≤ b)
    (hgap : ∀ k₁ k₂ : Fin n, k₁ < k₂ → v k₁ + d ≤ u k₂) :
    ((n - 1 : ℕ) : ℝ) * d ≤ (b - a) - ∑ k : Fin n, (v k - u k) := by
  induction n generalizing b with
  | zero =>
    simp [sub_nonneg.mpr hab]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    cases m with
    | zero =>
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, Finset.univ_eq_empty, Finset.sum_empty,
        zero_add]
      have h0 := hm (Fin.last 0)
      linarith
    | succ m' =>
      have hlast_mem := hm (Fin.last (m' + 1))
      have hsub_ub : ∀ k : Fin (m' + 1), v (Fin.castSucc k) ≤ u (Fin.last (m' + 1)) - d := by
        intro k
        have h1 := hgap (Fin.castSucc k) (Fin.last (m' + 1)) (Fin.castSucc_lt_last k)
        linarith
      have h0_mem := hm (Fin.castSucc 0)
      have ha_le_ud : a ≤ u (Fin.last (m' + 1)) - d :=
        (h0_mem.1.trans h0_mem.2.1).trans (hsub_ub 0)
      have hih := ih (b := u (Fin.last (m' + 1)) - d) ha_le_ud
        (fun k ↦ ⟨(hm (Fin.castSucc k)).1, (hm (Fin.castSucc k)).2.1, hsub_ub k⟩)
        (fun k₁ k₂ hk ↦ hgap (Fin.castSucc k₁) (Fin.castSucc k₂)
          (Fin.castSucc_lt_castSucc_iff.mpr hk))
      have hcast : ((m' + 1 + 1 - 1 : ℕ) : ℝ) = ((m' + 1 - 1 : ℕ) : ℝ) + 1 := by norm_cast
      rw [hcast]
      linarith

/-- Total measure of any disjoint subinterval family in `[a, b]` is at most `b - a`. -/
theorem intervalFamilyMeasure_le {ι : Type*} (s : Finset ι) (x y : ι → ℝ) {a b : ℝ}
    (hab : a ≤ b) (hdisj : IsDisjointSubintervalFamily s x y a b) :
    intervalFamilyMeasure s x y ≤ b - a := by
  obtain ⟨e, hmem, hord⟩ := exists_ordered_equiv_of_isDisjointSubintervalFamily s x y hdisj
  rw [intervalFamilyMeasure_eq_sum_equiv s x y e (fun k ↦ (hmem k).2.1)]
  have hcomp := ordered_intervals_complement_ge (d := 0) hab hmem
    (fun k₁ k₂ hk ↦ by simpa using hord k₁ k₂ hk)
  simp only [mul_zero] at hcomp
  linarith

/-- One-interval-gap inequality: for a finite disjoint family `t` of at least 2 intervals inside
`[a, b]` each of length `≤ M` and with pairwise distance `≥ d` (`0 ≤ d`),
`d * intervalFamilyMeasure t x y ≤ 2 * M * ((b - a) - intervalFamilyMeasure t x y)`. -/
private lemma disjoint_family_measure_le_of_gap {ι : Type*} (t : Finset ι) (x y : ι → ℝ)
    {a b M d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d) (hcard : 2 ≤ t.card)
    (hdisj : IsDisjointSubintervalFamily t x y a b)
    (hlen : ∀ i ∈ t, y i - x i ≤ M)
    (hgap : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → d ≤ intervalDist (x i) (y i) (x j) (y j)) :
    d * intervalFamilyMeasure t x y ≤ 2 * M * ((b - a) - intervalFamilyMeasure t x y) := by
  obtain ⟨e, hmem, hord⟩ := exists_ordered_equiv_of_isDisjointSubintervalFamily t x y hdisj
  rw [intervalFamilyMeasure_eq_sum_equiv t x y e (fun k ↦ (hmem k).2.1)]
  have hgap_ord : ∀ k₁ k₂ : Fin t.card, k₁ < k₂ → y (e k₁).1 + d ≤ x (e k₂).1 := by
    intro k₁ k₂ hk
    have hne : (e k₁).1 ≠ (e k₂).1 := fun heq ↦ ne_of_lt hk (e.injective (Subtype.ext heq))
    have hdist := hgap (e k₁).1 (e k₁).2 (e k₂).1 (e k₂).2 hne
    rw [intervalDist_of_le (hmem k₁).2.1 (hmem k₂).2.1 (hord k₁ k₂ hk)] at hdist
    linarith
  have hcomp := ordered_intervals_complement_ge hab hmem hgap_ord
  have hG_le : ∑ k : Fin t.card, (y (e k).1 - x (e k).1) ≤ (t.card : ℝ) * M := by
    calc ∑ k : Fin t.card, (y (e k).1 - x (e k).1)
        ≤ ∑ _k : Fin t.card, M := Finset.sum_le_sum fun k _ ↦ hlen (e k).1 (e k).2
      _ = (t.card : ℝ) * M := by simp
  have hcard_ineq : (t.card : ℝ) ≤ 2 * ((t.card - 1 : ℕ) : ℝ) := by
    have h1 : t.card ≤ 2 * (t.card - 1) := by omega
    exact_mod_cast h1
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
    exact (sub_nonneg.mpr (hdisj.1 i hi).2.1).trans (hlen i hi)
  calc d * ∑ k : Fin t.card, (y (e k).1 - x (e k).1)
      ≤ d * ((t.card : ℝ) * M) := mul_le_mul_of_nonneg_left hG_le hd
    _ = M * ((t.card : ℝ) * d) := by ring
    _ ≤ M * (2 * ((t.card - 1 : ℕ) : ℝ) * d) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_ineq hd) hM_nonneg
    _ = 2 * M * (((t.card - 1 : ℕ) : ℝ) * d) := by ring
    _ ≤ 2 * M * ((b - a) - ∑ k : Fin t.card, (y (e k).1 - x (e k).1)) :=
        mul_le_mul_of_nonneg_left hcomp (by linarith)

/-- Exact telescoping identity for the `n + 1` complementary gap intervals of `n` ordered
intervals `[P k, Q k]` inside `[a, b]`:
`∑ r : Fin (n + 1), (v r - u r) = (b - a) - ∑ k : Fin n, (Q k - P k)`. -/
private lemma sum_complementary_gaps_eq {a b : ℝ} (n : ℕ) (P Q : Fin n → ℝ) :
    ∑ r : Fin (n + 1),
      ((Fin.lastCases b P r) - (Fin.cases a Q r)) =
    (b - a) - ∑ k : Fin n, (Q k - P k) := by
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Fin.cases_zero, Fin.cases_succ,
    Finset.sum_sub_distrib]
  ring

/-- Complementary-gap partition step when `sPrev` is nonempty and every interval in `sNew` is
separated by at least `d` from every other interval in `sPrev ∪ sNew`. -/
private lemma solovay_complement_partition_step_of_nonempty {ι : Type*} [DecidableEq ι]
    (sPrev sNew : Finset ι) (x y : ι → ℝ) {a b M d : ℝ}
    (hM : 0 ≤ M) (hd : 0 < d) (hprev_ne : sPrev.Nonempty)
    (hdisj_union : IsDisjointSubintervalFamily (sPrev ∪ sNew) x y a b)
    (hdisj_sets : Disjoint sPrev sNew)
    (hlen_new : ∀ i ∈ sNew, y i - x i ≤ M)
    (hgap_new : ∀ i ∈ sNew, ∀ j ∈ sPrev ∪ sNew, i ≠ j →
      d ≤ intervalDist (x i) (y i) (x j) (y j)) :
    (b - a) - intervalFamilyMeasure sPrev x y ≤
      (1 + 2 * M / d) * ((b - a) - intervalFamilyMeasure (sPrev ∪ sNew) x y) := by
  classical
  have hdisj_prev : IsDisjointSubintervalFamily sPrev x y a b :=
    isDisjointSubintervalFamily_subset Finset.subset_union_left hdisj_union
  obtain ⟨e, hmem_e, hord_e⟩ :=
    exists_ordered_equiv_of_isDisjointSubintervalFamily sPrev x y hdisj_prev
  let m := sPrev.card
  have hm_pos : 0 < m := Finset.card_pos.mpr hprev_ne
  let P : Fin m → ℝ := fun k ↦ x (e k).1
  let Q : Fin m → ℝ := fun k ↦ y (e k).1
  let u : Fin (m + 1) → ℝ := Fin.cases a Q
  let v : Fin (m + 1) → ℝ := Fin.lastCases b P
  have huv_le : ∀ r : Fin (m + 1), u r ≤ v r := by
    intro r
    induction r using Fin.cases with
    | zero =>
      dsimp only [u, v]
      rw [Fin.cases_zero]
      have h0 : (0 : Fin (m + 1)) = Fin.castSucc ⟨0, hm_pos⟩ := Fin.ext rfl
      rw [h0, Fin.lastCases_castSucc]
      exact (hmem_e ⟨0, hm_pos⟩).1
    | succ r' =>
      dsimp only [u, v]
      rw [Fin.cases_succ]
      by_cases hrm : r'.1 + 1 = m
      · have heq : r'.succ = Fin.last m := Fin.ext (by simp [hrm])
        rw [heq, Fin.lastCases_last]
        exact (hmem_e r').2.2
      · have hlt : r'.1 + 1 < m := by omega
        have heq : r'.succ = Fin.castSucc ⟨r'.1 + 1, hlt⟩ := Fin.ext rfl
        rw [heq, Fin.lastCases_castSucc]
        exact hord_e r' ⟨r'.1 + 1, hlt⟩ (Fin.mk_lt_mk.mpr (by omega))
  have huv_adj : ∀ r : Fin (m + 1),
      (∃ p ∈ sPrev, u r = y p) ∨ (∃ p ∈ sPrev, v r = x p) := by
    intro r
    induction r using Fin.cases with
    | zero =>
      right
      refine ⟨(e ⟨0, hm_pos⟩).1, (e ⟨0, hm_pos⟩).2, ?_⟩
      dsimp only [v, P]
      have h0 : (0 : Fin (m + 1)) = Fin.castSucc ⟨0, hm_pos⟩ := Fin.ext rfl
      rw [h0, Fin.lastCases_castSucc]
    | succ r' =>
      left
      refine ⟨(e r').1, (e r').2, ?_⟩
      simp only [u, Q, Fin.cases_succ]
  have hsum_gaps : ∑ r : Fin (m + 1), (v r - u r) =
      (b - a) - intervalFamilyMeasure sPrev x y := by
    rw [intervalFamilyMeasure_eq_sum_equiv sPrev x y e (fun k ↦ (hmem_e k).2.1)]
    exact sum_complementary_gaps_eq m P Q
  let countLeft : ι → ℕ := fun i ↦ (Finset.univ.filter fun k : Fin m ↦ y (e k).1 ≤ x i).card
  have hcount_le : ∀ i, countLeft i ≤ m := fun i ↦ by
    simpa [Fintype.card_fin] using Finset.card_le_univ
      (Finset.univ.filter fun k : Fin m ↦ y (e k).1 ≤ x i)
  let gapOf : ι → Fin (m + 1) := fun i ↦ ⟨countLeft i, Nat.lt_succ_of_le (hcount_le i)⟩
  have hgapOf_mem : ∀ i ∈ sNew, u (gapOf i) ≤ x i ∧ y i ≤ v (gapOf i) := by
    intro i hi
    have hi_union : i ∈ sPrev ∪ sNew := Finset.mem_union_right _ hi
    have hi_mem := hdisj_union.1 i hi_union
    have hnot_prev : i ∉ sPrev := Finset.disjoint_right.mp hdisj_sets hi
    let S := Finset.univ.filter fun k : Fin m ↦ y (e k).1 ≤ x i
    have hS_card : S.card = countLeft i := rfl
    have hS_le : S.card ≤ m := hcount_le i
    have hdown : ∀ k₁ k₂ : Fin m, k₁ < k₂ → k₂ ∈ S → k₁ ∈ S := by
      intro k₁ k₂ hk h2
      rw [Finset.mem_filter] at h2 ⊢
      exact ⟨Finset.mem_univ _, (hord_e k₁ k₂ hk).trans ((hmem_e k₂).2.1.trans h2.2)⟩
    have hprefix : ∀ k : Fin m, k ∈ S ↔ k.1 < S.card := by
      intro k
      constructor
      · intro hk
        have hsub : Finset.Iic k ⊆ S := by
          intro j hj
          rw [Finset.mem_Iic] at hj
          rcases eq_or_lt_of_le hj with rfl | hlt
          · exact hk
          · exact hdown j k hlt hk
        have hcard_le := Finset.card_le_card hsub
        rw [Fin.card_Iic] at hcard_le
        omega
      · intro hk
        by_contra hnot
        have hsub : S ⊆ Finset.Iio k := by
          intro j hj
          rw [Finset.mem_Iio]
          by_contra hge
          have hle : k ≤ j := le_of_not_gt hge
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact hnot hj
          · exact hnot (hdown k j hlt hj)
        have hcard_le := Finset.card_le_card hsub
        rw [Fin.card_Iio] at hcard_le
        omega
    refine ⟨?_, ?_⟩
    · by_cases hc0 : countLeft i = 0
      · have h0 : gapOf i = 0 := Fin.ext hc0
        rw [h0]; simp only [u, Fin.cases_zero]; exact hi_mem.1
      · have hc_pos : 0 < countLeft i := Nat.pos_of_ne_zero hc0
        have hk_lt : countLeft i - 1 < m := by omega
        let k0 : Fin m := ⟨countLeft i - 1, hk_lt⟩
        have hsucc : gapOf i = k0.succ := Fin.ext (by simp [gapOf, k0]; omega)
        rw [hsucc]; simp only [u, Q, Fin.cases_succ]
        have hk0_mem : k0 ∈ S := (hprefix k0).mpr (by dsimp only [k0]; omega)
        exact (Finset.mem_filter.mp hk0_mem).2
    · by_cases hcm : countLeft i = m
      · have hlast : gapOf i = Fin.last m := Fin.ext hcm
        rw [hlast]; simp only [v, Fin.lastCases_last]; exact hi_mem.2.2
      · have hk_lt : countLeft i < m := by omega
        let k1 : Fin m := ⟨countLeft i, hk_lt⟩
        have hcs : gapOf i = Fin.castSucc k1 := Fin.ext rfl
        rw [hcs]; simp only [v, P, Fin.lastCases_castSucc]
        have hk1_not : k1 ∉ S := by rw [hprefix]; dsimp only [k1]; omega
        have hnot_le : ¬ y (e k1).1 ≤ x i := fun hle ↦
          hk1_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
        have hne : (e k1).1 ≠ i := fun heq ↦ hnot_prev (heq ▸ (e k1).2)
        have hp_union : (e k1).1 ∈ sPrev ∪ sNew := Finset.mem_union_left _ (e k1).2
        rcases hdisj_union.2 (e k1).1 hp_union i hi_union hne with h12 | h21
        · exact absurd h12 hnot_le
        · exact h21
  let bucket : Fin (m + 1) → Finset ι := fun r ↦ sNew.filter (fun i ↦ gapOf i = r)
  have hsum_new : intervalFamilyMeasure sNew x y =
      ∑ r : Fin (m + 1), intervalFamilyMeasure (bucket r) x y := by
    rw [intervalFamilyMeasure_apply]
    have hpart := Finset.sum_fiberwise_of_maps_to (s := sNew) (t := Finset.univ)
      (g := gapOf) (f := fun i ↦ intervalLength (x i) (y i)) (fun _ _ ↦ Finset.mem_univ _)
    rw [← hpart]
    exact Finset.sum_congr rfl fun r _ ↦ rfl
  have hunion_meas : intervalFamilyMeasure (sPrev ∪ sNew) x y =
      intervalFamilyMeasure sPrev x y + intervalFamilyMeasure sNew x y := by
    simp only [intervalFamilyMeasure_apply, Finset.sum_union hdisj_sets]
  have hMd_nonneg : 0 ≤ 2 * M / d := by positivity
  have hper_gap : ∀ r : Fin (m + 1),
      v r - u r ≤ (1 + 2 * M / d) * ((v r - u r) - intervalFamilyMeasure (bucket r) x y) := by
    intro r
    have hbucket_sub : bucket r ⊆ sNew := Finset.filter_subset _ _
    have hdisj_r : IsDisjointSubintervalFamily (bucket r) x y (u r) (v r) := by
      rw [isDisjointSubintervalFamily_iff]
      refine ⟨fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
      · have hi_new : i ∈ sNew := hbucket_sub hi
        have hgi : gapOf i = r := (Finset.mem_filter.mp hi).2
        have hmem_i := hgapOf_mem i hi_new
        rw [hgi] at hmem_i
        exact ⟨hmem_i.1, (hdisj_union.1 i (Finset.mem_union_right _ hi_new)).2.1, hmem_i.2⟩
      · exact hdisj_union.2 i (Finset.mem_union_right _ (hbucket_sub hi))
          j (Finset.mem_union_right _ (hbucket_sub hj)) hij
    by_cases hcard0 : (bucket r).card = 0
    · have hempty : bucket r = ∅ := Finset.card_eq_zero.mp hcard0
      rw [hempty, intervalFamilyMeasure_apply, Finset.sum_empty, sub_zero]
      have hlen_r : 0 ≤ v r - u r := sub_nonneg.mpr (huv_le r)
      nlinarith
    · by_cases hcard1 : (bucket r).card = 1
      · obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hcard1
        have hi_mem : i ∈ bucket r := hi_eq ▸ Finset.mem_singleton_self i
        have hi_new : i ∈ sNew := hbucket_sub hi_mem
        have hgi : gapOf i = r := (Finset.mem_filter.mp hi_mem).2
        have hmem_i := hgapOf_mem i hi_new
        rw [hgi] at hmem_i
        have hxi_le : x i ≤ y i := (hdisj_union.1 i (Finset.mem_union_right _ hi_new)).2.1
        have hmeas_i : intervalFamilyMeasure (bucket r) x y = y i - x i := by
          rw [hi_eq, intervalFamilyMeasure_apply, Finset.sum_singleton, intervalLength_of_le hxi_le]
        rw [hmeas_i]
        have hrem_ge_d : d ≤ (v r - u r) - (y i - x i) := by
          rcases huv_adj r with ⟨p, hp_prev, hu_eq⟩ | ⟨p, hp_prev, hv_eq⟩
          · have hne : i ≠ p := fun heq ↦
              Finset.disjoint_right.mp hdisj_sets hi_new (heq ▸ hp_prev)
            have hdist := hgap_new i hi_new p (Finset.mem_union_left _ hp_prev) hne
            rw [intervalDist_symm, intervalDist_of_le (hdisj_prev.1 p hp_prev).2.1 hxi_le
              (hu_eq ▸ hmem_i.1)] at hdist
            linarith
          · have hne : i ≠ p := fun heq ↦
              Finset.disjoint_right.mp hdisj_sets hi_new (heq ▸ hp_prev)
            have hdist := hgap_new i hi_new p (Finset.mem_union_left _ hp_prev) hne
            rw [intervalDist_of_le hxi_le (hdisj_prev.1 p hp_prev).2.1 (hv_eq ▸ hmem_i.2)] at hdist
            linarith
        have hlen_i : y i - x i ≤ M := hlen_new i hi_new
        have hratio_i : y i - x i ≤ (2 * M / d) * ((v r - u r) - (y i - x i)) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hd]
          nlinarith
        linarith
      · have hcard2 : 2 ≤ (bucket r).card := by omega
        have hstep := disjoint_family_measure_le_of_gap (bucket r) x y (huv_le r) hd.le hcard2
          hdisj_r (fun i hi ↦ hlen_new i (hbucket_sub hi))
          (fun i hi j hj hij ↦ hgap_new i (hbucket_sub hi) j
            (Finset.mem_union_right _ (hbucket_sub hj)) hij)
        have hdiv : intervalFamilyMeasure (bucket r) x y ≤
            (2 * M / d) * ((v r - u r) - intervalFamilyMeasure (bucket r) x y) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hd]
          linarith
        linarith
  have hsum_ineq := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hper_gap r
  rw [← Finset.mul_sum, Finset.sum_sub_distrib (f := fun r ↦ v r - u r),
    hsum_gaps, ← hsum_new] at hsum_ineq
  rw [hunion_meas]
  linarith

/-- One-scale Solovay step constant $C(\rho) = 2 \cdot (4/3)^{2(1+\rho)}$ appearing in the
dyadic ratio estimate. -/
@[expose]
noncomputable def solovayStepConst (ρ : ℝ) : ℝ :=
  2 * (4 / 3 : ℝ) ^ (2 * (1 + ρ))

/-- Definitional unfolding of `solovayStepConst`. -/
lemma solovayStepConst_def (ρ : ℝ) :
    solovayStepConst ρ = 2 * (4 / 3 : ℝ) ^ (2 * (1 + ρ)) := rfl

/-- Evaluation formula for `solovayStepConst`. -/
@[grind =]
lemma solovayStepConst_apply (ρ : ℝ) :
    solovayStepConst ρ = 2 * (4 / 3 : ℝ) ^ (2 * (1 + ρ)) := rfl

/-- The one-scale Solovay step constant `solovayStepConst ρ` is strictly positive for all `ρ`. -/
lemma solovayStepConst_pos (ρ : ℝ) : 0 < solovayStepConst ρ := by
  rw [solovayStepConst_apply]
  positivity

/-- The explicit Solovay lower-bound constant $\theta(\rho) \in (0, 1)$:
$$\theta(\rho) = \frac{1}{16} \exp\!\left(-\frac{C(\rho)}{1 - (3/4)^\rho}\right), \qquad
C(\rho) = 2\left(\frac{4}{3}\right)^{2(1+\rho)}.$$ -/
@[expose]
noncomputable def solovayTheta (ρ : ℝ) : ℝ :=
  (1 / 16 : ℝ) * Real.exp (-(solovayStepConst ρ / (1 - (3 / 4 : ℝ) ^ ρ)))

/-- Definitional unfolding of `solovayTheta`. -/
lemma solovayTheta_def (ρ : ℝ) :
    solovayTheta ρ =
      (1 / 16 : ℝ) * Real.exp (-(solovayStepConst ρ / (1 - (3 / 4 : ℝ) ^ ρ))) := rfl

/-- Evaluation formula for `solovayTheta`. -/
@[grind =]
lemma solovayTheta_apply (ρ : ℝ) :
    solovayTheta ρ =
      (1 / 16 : ℝ) * Real.exp (-(solovayStepConst ρ / (1 - (3 / 4 : ℝ) ^ ρ))) := rfl

/-- For every $\rho > 0$, $\theta(\rho) \in (0, 1)$. -/
theorem solovayTheta_mem_Ioo {ρ : ℝ} (hρ : 0 < ρ) :
    solovayTheta ρ ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [Set.mem_Ioo, solovayTheta_apply]
  have hr_lt : (3 / 4 : ℝ) ^ ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hρ
  have hden : 0 < 1 - (3 / 4 : ℝ) ^ ρ := sub_pos.mpr hr_lt
  have hnum : 0 < solovayStepConst ρ := solovayStepConst_pos ρ
  have hexp_lt : Real.exp (-(solovayStepConst ρ / (1 - (3 / 4 : ℝ) ^ ρ))) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hnum hden))
  refine ⟨by positivity, by linarith⟩

/-- Exponential lower bound on the finite geometric product: for $C \ge 0$, $0 \le r < 1$, and any
$N \in \mathbb{N}$,
$$\exp\!\left(-\frac{C}{1 - r}\right) \le \prod_{m=0}^{N-1} \left(1 + C r^m\right)^{-1}.$$ -/
theorem exp_neg_div_le_prod_inv_one_add_geom {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (N : ℕ) :
    Real.exp (-(C / (1 - r))) ≤ ∏ m ∈ Finset.range N, (1 + C * r ^ m)⁻¹ := by
  have hterm : ∀ m ∈ Finset.range N, Real.exp (-(C * r ^ m)) ≤ (1 + C * r ^ m)⁻¹ := by
    intro m _
    have hnonneg : 0 ≤ C * r ^ m := mul_nonneg hC (pow_nonneg hr0 m)
    have h1 : 1 + C * r ^ m ≤ Real.exp (C * r ^ m) := by
      linarith [Real.add_one_le_exp (C * r ^ m)]
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) h1
  have hprod : ∏ m ∈ Finset.range N, Real.exp (-(C * r ^ m)) ≤
      ∏ m ∈ Finset.range N, (1 + C * r ^ m)⁻¹ := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      exact mul_le_mul (ih fun m hm ↦ hterm m (Finset.mem_range.mpr
          (Nat.lt_succ_of_lt (Finset.mem_range.mp hm))))
        (hterm n (Finset.mem_range.mpr (Nat.lt_succ_self n)))
        (Real.exp_pos _).le
        (Finset.prod_nonneg fun m _ ↦ inv_nonneg.mpr (by
          have : 0 ≤ C * r ^ m := mul_nonneg hC (pow_nonneg hr0 m); linarith))
  rw [← Real.exp_sum] at hprod
  refine le_trans ?_ hprod
  refine Real.exp_le_exp.mpr ?_
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, neg_le_neg_iff]
  have hgeom : ∑ m ∈ Finset.range N, r ^ m ≤ (1 - r)⁻¹ := by
    rw [geom_sum_eq (ne_of_lt hr1)]
    have h1 : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
      have hne : r - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hr1)
      have hne' : 1 - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr1)
      field_simp
      ring
    rw [h1, div_eq_mul_inv]
    have hle1 : 1 - r ^ N ≤ 1 := by linarith [pow_nonneg hr0 N]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (sub_nonneg.mpr hr1.le)) hle1
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hgeom hC

/-- Algebraic ratio comparison for scale `n ≤ k`: when `(4/3)^(k - 1) ≤ lam` (`lam > 1`) and
`ρ > 0`, `2 * ((3/4)^n * lam) / ((3/4)^(n+1) * lam)^(1 + ρ) ≤ C(ρ) * ((3/4)^ρ)^(k - n)`. -/
private lemma solovay_scale_ratio_le {lam ρ : ℝ} {k n : ℕ}
    (hρ : 0 < ρ) (hlam_gt : 1 < lam) (hnk : n ≤ k) (hk_lo : (4 / 3 : ℝ) ^ (k - 1) ≤ lam) :
    2 * ((3 / 4 : ℝ) ^ n * lam) / (((3 / 4 : ℝ) ^ (n + 1) * lam) ^ (1 + ρ)) ≤
      solovayStepConst ρ * ((3 / 4 : ℝ) ^ ρ) ^ (k - n) := by
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam_gt
  have hlam_pow_lo : (4 / 3 : ℝ) ^ ((k : ℝ) - 1) ≤ lam := by
    by_cases hk0 : k = 0
    · subst hk0
      have h1 : (4 / 3 : ℝ) ^ (((0 : ℕ) : ℝ) - 1) ≤ 1 := by
        have hexp : ((0 : ℕ) : ℝ) - 1 = -1 := by norm_num
        rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_one]
        norm_num
      exact h1.trans hlam_gt.le
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; norm_num
      rw [← hcast, Real.rpow_natCast]
      exact hk_lo
  have hlam_rpow : lam ^ (-ρ) ≤ (4 / 3 : ℝ) ^ (-((k : ℝ) - 1) * ρ) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hlam_pow_lo (neg_nonpos.mpr hρ.le)
    rw [← Real.rpow_mul (by norm_num)] at h1
    convert h1 using 2
    ring
  have hd_eq : ((3 / 4 : ℝ) ^ (n + 1) * lam) ^ (1 + ρ) =
      (3 / 4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * (1 + ρ)) * lam ^ (1 + ρ) := by
    rw [Real.mul_rpow (by positivity) hlam_pos.le, ← Real.rpow_natCast (3 / 4 : ℝ) (n + 1),
      ← Real.rpow_mul (by norm_num)]
  have hMd_eq : 2 * ((3 / 4 : ℝ) ^ n * lam) / (((3 / 4 : ℝ) ^ (n + 1) * lam) ^ (1 + ρ)) =
      2 * (4 / 3 : ℝ) ^ (1 + ((n : ℝ) + 1) * ρ) * lam ^ (-ρ) := by
    rw [hd_eq]
    have h34_inv : ((3 / 4 : ℝ))⁻¹ = 4 / 3 := by norm_num
    have hpow_n : (3 / 4 : ℝ) ^ n = (3 / 4 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
    have hlam_div : lam / lam ^ (1 + ρ) = lam ^ (-ρ) := by
      have h1 : lam ^ (1 : ℝ) / lam ^ (1 + ρ) = lam ^ (-ρ) := by
        rw [← Real.rpow_sub hlam_pos]; congr 1; ring
      simpa [Real.rpow_one] using h1
    have h34_div : (3 / 4 : ℝ) ^ (n : ℝ) / (3 / 4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * (1 + ρ)) =
        (4 / 3 : ℝ) ^ (1 + ((n : ℝ) + 1) * ρ) := by
      rw [← Real.rpow_sub (by norm_num)]
      have hexp : (n : ℝ) - ((n + 1 : ℕ) : ℝ) * (1 + ρ) = -(1 + ((n : ℝ) + 1) * ρ) := by
        push_cast; ring
      rw [hexp, Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), h34_inv]
    calc 2 * ((3 / 4 : ℝ) ^ n * lam) /
          ((3 / 4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * (1 + ρ)) * lam ^ (1 + ρ))
        = 2 * ((3 / 4 : ℝ) ^ (n : ℝ) / (3 / 4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * (1 + ρ))) *
            (lam / lam ^ (1 + ρ)) := by rw [hpow_n]; ring
      _ = 2 * (4 / 3 : ℝ) ^ (1 + ((n : ℝ) + 1) * ρ) * lam ^ (-ρ) := by rw [h34_div, hlam_div]
  rw [hMd_eq, solovayStepConst_apply]
  have hstep1 : 2 * (4 / 3 : ℝ) ^ (1 + ((n : ℝ) + 1) * ρ) * lam ^ (-ρ) ≤
      2 * (4 / 3 : ℝ) ^ (1 + ((n : ℝ) + 1) * ρ) * (4 / 3 : ℝ) ^ (-((k : ℝ) - 1) * ρ) :=
    mul_le_mul_of_nonneg_left hlam_rpow (by positivity)
  have hcomb : (4 / 3 : ℝ) ^ (1 + ((n : ℝ) + 1) * ρ) * (4 / 3 : ℝ) ^ (-((k : ℝ) - 1) * ρ) =
      (4 / 3 : ℝ) ^ (1 + 2 * ρ + ((n : ℝ) - (k : ℝ)) * ρ) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hrhs_eq : (4 / 3 : ℝ) ^ (2 * (1 + ρ)) * ((3 / 4 : ℝ) ^ ρ) ^ (k - n) =
      (4 / 3 : ℝ) ^ (2 + 2 * ρ - ((k - n : ℕ) : ℝ) * ρ) := by
    have h34 : ((3 / 4 : ℝ) ^ ρ) ^ (k - n) = (4 / 3 : ℝ) ^ (-(((k - n : ℕ) : ℝ) * ρ)) := by
      rw [← Real.rpow_natCast ((3 / 4 : ℝ) ^ ρ), ← Real.rpow_mul (by norm_num)]
      have hinv : (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ := by norm_num
      rw [hinv, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      congr 1; ring
    rw [h34, ← Real.rpow_add (by norm_num)]; congr 1; ring
  refine hstep1.trans ?_
  rw [mul_assoc, hcomb, mul_assoc, hrhs_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  rw [Nat.cast_sub hnk]
  nlinarith

/-- Single-scale Solovay bad-measure step: when `sPrev` is nonempty and consists of intervals
of length at least `(3/4)^n (b - a)`, while `sNew` (disjoint from `sPrev`) consists of intervals
of length in `[(3/4)^(n+1) (b - a), (3/4)^n (b - a)]` (`n ≤ k`, `(4/3)^(k-1) ≤ b - a`) with
pairwise `ρ`-effective gaps across `sPrev ∪ sNew`, we have
`(b - a) - |sPrev| ≤ (1 + solovayStepConst ρ * ((3/4)^ρ)^(k - n)) * ((b - a) - |sPrev ∪ sNew|)`. -/
theorem solovayScaleBadMeasure_step {ι : Type*} [DecidableEq ι]
    (sPrev sNew : Finset ι) (x y : ι → ℝ) {a b ρ : ℝ} {k n : ℕ}
    (hρ : 0 < ρ) (hlam_gt : 1 < b - a) (hnk : n ≤ k)
    (hk_lo : (4 / 3 : ℝ) ^ (k - 1) ≤ b - a) (hprev_ne : sPrev.Nonempty)
    (hdisj_union : IsDisjointSubintervalFamily (sPrev ∪ sNew) x y a b)
    (hdisj_sets : Disjoint sPrev sNew)
    (hlen_prev : ∀ p ∈ sPrev, (3 / 4 : ℝ) ^ n * (b - a) ≤ y p - x p)
    (hlen_lo : ∀ i ∈ sNew, (3 / 4 : ℝ) ^ (n + 1) * (b - a) ≤ y i - x i)
    (hlen_hi : ∀ i ∈ sNew, y i - x i ≤ (3 / 4 : ℝ) ^ n * (b - a))
    (hgap : ∀ i ∈ sNew, ∀ j ∈ sPrev ∪ sNew, i ≠ j →
      HasEffectiveGap ρ (x i) (y i) (x j) (y j)) :
    (b - a) - intervalFamilyMeasure sPrev x y ≤
      (1 + solovayStepConst ρ * ((3 / 4 : ℝ) ^ ρ) ^ (k - n)) *
        ((b - a) - intervalFamilyMeasure (sPrev ∪ sNew) x y) := by
  have hab : a ≤ b := by linarith
  let M : ℝ := (3 / 4 : ℝ) ^ n * (b - a)
  let d : ℝ := ((3 / 4 : ℝ) ^ (n + 1) * (b - a)) ^ (1 + ρ)
  have hM_nonneg : 0 ≤ M := by dsimp only [M]; positivity
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  have hgap_d : ∀ i ∈ sNew, ∀ j ∈ sPrev ∪ sNew, i ≠ j →
      d ≤ intervalDist (x i) (y i) (x j) (y j) := by
    intro i hi j hj hij
    have hg := hgap i hi j hj hij
    rw [hasEffectiveGap_iff] at hg
    have hi_le : x i ≤ y i := (hdisj_union.1 i (Finset.mem_union_right _ hi)).2.1
    have hj_le : x j ≤ y j := (hdisj_union.1 j hj).2.1
    rw [intervalLength_of_le hi_le, intervalLength_of_le hj_le] at hg
    have hj_lo : (3 / 4 : ℝ) ^ (n + 1) * (b - a) ≤ y j - x j := by
      rcases Finset.mem_union.mp hj with hj_prev | hj_new
      · have hstep : (3 / 4 : ℝ) ^ (n + 1) * (b - a) ≤ (3 / 4 : ℝ) ^ n * (b - a) := by
          rw [pow_succ]; nlinarith [show (0 : ℝ) ≤ (3 / 4 : ℝ) ^ n * (b - a) by positivity]
        exact hstep.trans (hlen_prev j hj_prev)
      · exact hlen_lo j hj_new
    have hmin : (3 / 4 : ℝ) ^ (n + 1) * (b - a) ≤ min (y i - x i) (y j - x j) :=
      le_min (hlen_lo i hi) hj_lo
    exact (Real.rpow_le_rpow (by positivity) hmin (by linarith)).trans hg
  have hbase := solovay_complement_partition_step_of_nonempty sPrev sNew x y hM_nonneg hd_pos
    hprev_ne hdisj_union hdisj_sets hlen_hi hgap_d
  have hratio := solovay_scale_ratio_le hρ hlam_gt hnk hk_lo
  have hrem_nonneg : 0 ≤ (b - a) - intervalFamilyMeasure (sPrev ∪ sNew) x y :=
    sub_nonneg.mpr (intervalFamilyMeasure_le _ _ _ hab hdisj_union)
  exact hbase.trans (mul_le_mul_of_nonneg_right (by linarith) hrem_nonneg)

/-- Existence of the dyadic scale `k ≥ 1` satisfying `(4/3)^(k - 1) ≤ lam ≤ (4/3)^k` for any
`lam > 1`. -/
private lemma exists_dyadic_scale_four_thirds {lam : ℝ} (hlam : 1 < lam) :
    ∃ k : ℕ, 1 ≤ k ∧ (4 / 3 : ℝ) ^ (k - 1) ≤ lam ∧ lam ≤ (4 / 3 : ℝ) ^ k := by
  have hex : ∃ n : ℕ, lam ≤ (4 / 3 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (3 * lam)
    refine ⟨n, ?_⟩
    have hbern : 1 + (n : ℝ) * (1 / 3 : ℝ) ≤ (1 + (1 / 3 : ℝ)) ^ n :=
      one_add_mul_le_pow (by norm_num) n
    have h43 : (1 + (1 / 3 : ℝ)) ^ n = (4 / 3 : ℝ) ^ n := by norm_num
    rw [h43] at hbern
    linarith
  classical
  let k := Nat.find hex
  have hk_spec : lam ≤ (4 / 3 : ℝ) ^ k := Nat.find_spec hex
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hk_spec
    linarith
  have hk_prev : ¬ lam ≤ (4 / 3 : ℝ) ^ (k - 1) := Nat.find_min hex (by omega)
  exact ⟨k, hk_pos, le_of_not_ge hk_prev, hk_spec⟩

/-- Solovay bad-measure lower bound when every good interval has length at least `1` and at most
`(3/4)(b - a)`: under pairwise `ρ`-effective gaps (`ρ > 0`) on `[a, b]` (`b - a > 1`),
the complement measure is at least `4 * θ(ρ) * (b - a)`. -/
private lemma solovay_dyadic_big_measure_ge {ι : Type*}
    (sBig : Finset ι) (x y : ι → ℝ) {a b ρ : ℝ}
    (hlam : 1 < b - a) (hρ : 0 < ρ)
    (hdisj : IsDisjointSubintervalFamily sBig x y a b)
    (hlen_lo : ∀ i ∈ sBig, 1 ≤ y i - x i)
    (hlen_hi : ∀ i ∈ sBig, y i - x i ≤ 3 / 4 * (b - a))
    (hgap : ∀ i ∈ sBig, ∀ j ∈ sBig, i ≠ j → HasEffectiveGap ρ (x i) (y i) (x j) (y j)) :
    4 * solovayTheta ρ * (b - a) ≤ (b - a) - intervalFamilyMeasure sBig x y := by
  classical
  have hab : a ≤ b := by linarith
  obtain ⟨k, _, hk_lo, hk_hi⟩ := exists_dyadic_scale_four_thirds hlam
  let G_le : ℕ → Finset ι := fun n ↦
    sBig.filter (fun i ↦ (3 / 4 : ℝ) ^ (n + 1) * (b - a) < y i - x i)
  have hG0 : G_le 0 = ∅ := by
    ext i
    simp only [G_le, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
    intro hi
    simpa [pow_one] using hlen_hi i hi
  have hGk : G_le k = sBig := by
    ext i
    simp only [G_le, Finset.mem_filter, and_iff_left_iff_imp]
    intro hi
    have hpow_le : (3 / 4 : ℝ) ^ k * (b - a) ≤ 1 := by
      have hmul : (3 / 4 : ℝ) ^ k * (4 / 3 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      calc (3 / 4 : ℝ) ^ k * (b - a)
          ≤ (3 / 4 : ℝ) ^ k * (4 / 3 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left hk_hi (by positivity)
        _ = 1 := hmul
    have hlt : (3 / 4 : ℝ) ^ (k + 1) * (b - a) < 1 := by rw [pow_succ']; linarith
    exact lt_of_lt_of_le hlt (hlen_lo i hi)
  have hG_mono : ∀ n, G_le n ⊆ G_le (n + 1) := by
    intro n i hi
    simp only [G_le, Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, lt_trans ?_ hi.2⟩
    rw [pow_succ]
    have hpos : 0 < (3 / 4 : ℝ) ^ (n + 1) * (b - a) := by positivity
    linarith
  let factor : ℕ → ℝ := fun m ↦ (1 + solovayStepConst ρ * ((3 / 4 : ℝ) ^ ρ) ^ (k - (m + 1)))⁻¹
  have hfactor_pos : ∀ m, 0 < factor m := by
    intro m; dsimp only [factor]; have := solovayStepConst_pos ρ; positivity
  have hfactor_le_one : ∀ m, factor m ≤ 1 := by
    intro m; dsimp only [factor]
    have h1 : 0 ≤ solovayStepConst ρ * ((3 / 4 : ℝ) ^ ρ) ^ (k - (m + 1)) :=
      mul_nonneg (solovayStepConst_pos ρ).le (by positivity)
    exact inv_le_one_of_one_le₀ (by linarith)
  have hprod_le_one : ∀ n, ∏ m ∈ Finset.range n, factor m ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ]
      have hfn := hfactor_le_one n
      have hfn0 := (hfactor_pos n).le
      nlinarith
  have hind : ∀ n ≤ k,
      (1 / 4 : ℝ) * (∏ m ∈ Finset.range n, factor m) * (b - a) ≤
        (b - a) - intervalFamilyMeasure (G_le n) x y := by
    intro n hn
    induction n with
    | zero =>
      simp only [hG0, intervalFamilyMeasure_apply, Finset.sum_empty, sub_zero,
        Finset.range_zero, Finset.prod_empty, mul_one]
      linarith
    | succ n ih =>
      have ih_bound := ih (Nat.le_of_succ_le hn)
      rw [Finset.prod_range_succ]
      let sPrev := G_le n
      let sNew := G_le (n + 1) \ G_le n
      have hunion : sPrev ∪ sNew = G_le (n + 1) := Finset.union_sdiff_of_subset (hG_mono n)
      have hdisj_sets : Disjoint sPrev sNew := Finset.disjoint_sdiff
      have hunion_sub : sPrev ∪ sNew ⊆ sBig := by
        rw [hunion]; exact Finset.filter_subset _ _
      have hdisj_union : IsDisjointSubintervalFamily (sPrev ∪ sNew) x y a b :=
        isDisjointSubintervalFamily_subset hunion_sub hdisj
      have hsNew_sub : sNew ⊆ sBig := fun i hi ↦ hunion_sub (Finset.mem_union_right _ hi)
      have hlen_lo_new : ∀ i ∈ sNew, (3 / 4 : ℝ) ^ (n + 2) * (b - a) ≤ y i - x i := fun i hi ↦
        le_of_lt (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
      have hlen_hi_new : ∀ i ∈ sNew, y i - x i ≤ (3 / 4 : ℝ) ^ (n + 1) * (b - a) := by
        intro i hi
        have hnot := (Finset.mem_sdiff.mp hi).2
        have hnot_lt : ¬ (3 / 4 : ℝ) ^ (n + 1) * (b - a) < y i - x i := fun hlt ↦
          hnot (Finset.mem_filter.mpr ⟨hsNew_sub hi, hlt⟩)
        exact le_of_not_gt hnot_lt
      have hpos_f : 0 < 1 + solovayStepConst ρ * ((3 / 4 : ℝ) ^ ρ) ^ (k - (n + 1)) := by
        have := solovayStepConst_pos ρ; positivity
      by_cases hprev_ne : sPrev.Nonempty
      · have hlen_prev : ∀ p ∈ sPrev, (3 / 4 : ℝ) ^ (n + 1) * (b - a) ≤ y p - x p := fun p hp ↦
          le_of_lt (Finset.mem_filter.mp hp).2
        have hstep := solovayScaleBadMeasure_step sPrev sNew x y (k := k) (n := n + 1)
          hρ hlam hn hk_lo hprev_ne hdisj_union hdisj_sets hlen_prev hlen_lo_new hlen_hi_new
          (fun i hi j hj hij ↦ hgap i (hsNew_sub hi) j (hunion_sub hj) hij)
        rw [hunion] at hstep
        have hmul : factor n * ((b - a) - intervalFamilyMeasure sPrev x y) ≤
            (b - a) - intervalFamilyMeasure (G_le (n + 1)) x y := by
          dsimp only [factor]
          rw [inv_mul_le_iff₀ hpos_f]
          exact hstep
        calc (1 / 4 : ℝ) * ((∏ m ∈ Finset.range n, factor m) * factor n) * (b - a)
            = factor n * ((1 / 4 : ℝ) * (∏ m ∈ Finset.range n, factor m) * (b - a)) := by ring
          _ ≤ factor n * ((b - a) - intervalFamilyMeasure sPrev x y) :=
              mul_le_mul_of_nonneg_left ih_bound (hfactor_pos n).le
          _ ≤ (b - a) - intervalFamilyMeasure (G_le (n + 1)) x y := hmul
      · have hprev_empty : sPrev = ∅ := Finset.not_nonempty_iff_eq_empty.mp hprev_ne
        by_cases hnew_card : sNew.card ≤ 1
        · have hmeas_le : intervalFamilyMeasure (G_le (n + 1)) x y ≤ 3 / 4 * (b - a) := by
            rw [← hunion, hprev_empty, Finset.empty_union]
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hnew_card with hc0 | hc1
            · rw [Finset.card_eq_zero.mp hc0, intervalFamilyMeasure_apply, Finset.sum_empty]
              positivity
            · obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hc1
              have hi_big : i ∈ sBig := hsNew_sub (hi_eq ▸ Finset.mem_singleton_self i)
              rw [hi_eq, intervalFamilyMeasure_apply, Finset.sum_singleton,
                intervalLength_of_le (hdisj.1 i hi_big).2.1]
              exact hlen_hi i hi_big
          have hprod_le : (∏ m ∈ Finset.range n, factor m) * factor n ≤ 1 := by
            have h1 := hprod_le_one n
            have h2 := hfactor_le_one n
            nlinarith [hfactor_pos n]
          have hquarter : (1 / 4 : ℝ) * (b - a) ≤
              (b - a) - intervalFamilyMeasure (G_le (n + 1)) x y := by linarith
          calc (1 / 4 : ℝ) * ((∏ m ∈ Finset.range n, factor m) * factor n) * (b - a)
              ≤ (1 / 4 : ℝ) * 1 * (b - a) := by
                have : 0 ≤ (1 / 4 : ℝ) * (b - a) := by positivity
                nlinarith
            _ = (1 / 4 : ℝ) * (b - a) := by ring
            _ ≤ (b - a) - intervalFamilyMeasure (G_le (n + 1)) x y := hquarter
        · have hcard2 : 2 ≤ sNew.card := by omega
          let M : ℝ := (3 / 4 : ℝ) ^ (n + 1) * (b - a)
          let d : ℝ := ((3 / 4 : ℝ) ^ (n + 2) * (b - a)) ^ (1 + ρ)
          have hd_pos : 0 < d := by dsimp only [d]; positivity
          have hdisj_new : IsDisjointSubintervalFamily sNew x y a b :=
            isDisjointSubintervalFamily_subset hsNew_sub hdisj
          have hgap_d : ∀ i ∈ sNew, ∀ j ∈ sNew, i ≠ j →
              d ≤ intervalDist (x i) (y i) (x j) (y j) := by
            intro i hi j hj hij
            have hg := hgap i (hsNew_sub hi) j (hsNew_sub hj) hij
            rw [hasEffectiveGap_iff, intervalLength_of_le (hdisj_new.1 i hi).2.1,
              intervalLength_of_le (hdisj_new.1 j hj).2.1] at hg
            exact (Real.rpow_le_rpow (by positivity)
              (le_min (hlen_lo_new i hi) (hlen_lo_new j hj)) (by linarith)).trans hg
          have hstep0 := disjoint_family_measure_le_of_gap sNew x y hab hd_pos.le hcard2
            hdisj_new hlen_hi_new hgap_d
          have hstep1 : (b - a) ≤
              (1 + 2 * M / d) * ((b - a) - intervalFamilyMeasure sNew x y) := by
            have hdiv : intervalFamilyMeasure sNew x y ≤
                (2 * M / d) * ((b - a) - intervalFamilyMeasure sNew x y) := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hd_pos]; linarith
            linarith
          have hratio := solovay_scale_ratio_le hρ hlam hn hk_lo
          have hrem_nonneg : 0 ≤ (b - a) - intervalFamilyMeasure sNew x y :=
            sub_nonneg.mpr (intervalFamilyMeasure_le _ _ _ hab hdisj_new)
          have hstep : (b - a) ≤
              (1 + solovayStepConst ρ * ((3 / 4 : ℝ) ^ ρ) ^ (k - (n + 1))) *
                ((b - a) - intervalFamilyMeasure (G_le (n + 1)) x y) := by
            rw [← hunion, hprev_empty, Finset.empty_union]
            exact hstep1.trans (mul_le_mul_of_nonneg_right (by linarith) hrem_nonneg)
          have hmul : factor n * (b - a) ≤
              (b - a) - intervalFamilyMeasure (G_le (n + 1)) x y := by
            dsimp only [factor]; rw [inv_mul_le_iff₀ hpos_f]; exact hstep
          have hih_eq : (1 / 4 : ℝ) * (∏ m ∈ Finset.range n, factor m) * (b - a) ≤ b - a := by
            have h1 := hprod_le_one n
            nlinarith
          calc (1 / 4 : ℝ) * ((∏ m ∈ Finset.range n, factor m) * factor n) * (b - a)
              = factor n * ((1 / 4 : ℝ) * (∏ m ∈ Finset.range n, factor m) * (b - a)) := by ring
            _ ≤ factor n * (b - a) := mul_le_mul_of_nonneg_left hih_eq (hfactor_pos n).le
            _ ≤ (b - a) - intervalFamilyMeasure (G_le (n + 1)) x y := hmul
  have hfinal := hind k le_rfl
  rw [hGk] at hfinal
  have hprod_eq : ∏ m ∈ Finset.range k, factor m =
      ∏ j ∈ Finset.range k, (1 + solovayStepConst ρ * ((3 / 4 : ℝ) ^ ρ) ^ j)⁻¹ := by
    refine Finset.prod_bij (fun m _ ↦ k - (m + 1)) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_range] at hm ⊢; omega
    · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_range] at hm₁ hm₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨k - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  rw [hprod_eq] at hfinal
  have hexp := exp_neg_div_le_prod_inv_one_add_geom (solovayStepConst_pos ρ).le
    (by positivity : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ ρ)
    (Real.rpow_lt_one (by norm_num) (by norm_num) hρ) k
  have htheta : 4 * solovayTheta ρ =
      (1 / 4 : ℝ) * Real.exp (-(solovayStepConst ρ / (1 - (3 / 4 : ℝ) ^ ρ))) := by
    rw [solovayTheta_apply]; ring
  rw [htheta]
  have hmul : (1 / 4 : ℝ) * Real.exp (-(solovayStepConst ρ / (1 - (3 / 4 : ℝ) ^ ρ))) * (b - a) ≤
      (1 / 4 : ℝ) * (∏ j ∈ Finset.range k, (1 + solovayStepConst ρ * ((3 / 4 : ℝ) ^ ρ) ^ j)⁻¹) *
        (b - a) := by
    have : 0 ≤ (1 / 4 : ℝ) * (b - a) := by positivity
    nlinarith
  exact hmul.trans hfinal

/-- Solovay's bad-measure lower bound when every good interval has length at least $1$ and at most
$\frac{3}{4}(b - a)$, with pairwise $\rho$-effective gaps on $[a, b]$ ($b - a > 1$). -/
theorem solovay_bad_measure_ge_of_good_length_ge_one {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (a b ρ : ℝ) (hlam : 1 < b - a) (hρ : 0 < ρ)
    (hdisj : IsDisjointSubintervalFamily s x y a b)
    (hlen_lo : ∀ i ∈ s, 1 ≤ y i - x i)
    (hlen_hi : ∀ i ∈ s, y i - x i ≤ 3 / 4 * (b - a))
    (hgap : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → HasEffectiveGap ρ (x i) (y i) (x j) (y j)) :
    solovayTheta ρ * (b - a) ≤ (b - a) - intervalFamilyMeasure s x y := by
  have hbig := solovay_dyadic_big_measure_ge s x y hlam hρ hdisj hlen_lo hlen_hi hgap
  have hth_pos : 0 < solovayTheta ρ := (solovayTheta_mem_Ioo hρ).1
  nlinarith

/-- Solovay's bad-measure lower bound: for any finite disjoint subinterval family $s$ inside
$[a, b]$ ($b - a > 1$) with pairwise $\rho$-effective gaps ($\rho > 0$), pairwise distance at least
$1$, and every good interval of length at most $\frac{3}{4}(b - a)$, the complement ("bad") measure
is at least $\theta(\rho)(b - a)$. -/
theorem solovay_bad_measure_ge {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (a b ρ : ℝ) (hlam : 1 < b - a) (hρ : 0 < ρ)
    (hdisj : IsDisjointSubintervalFamily s x y a b)
    (hlen_hi : ∀ i ∈ s, y i - x i ≤ 3 / 4 * (b - a))
    (hgap : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → HasEffectiveGap ρ (x i) (y i) (x j) (y j))
    (hdist1 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ intervalDist (x i) (y i) (x j) (y j)) :
    solovayTheta ρ * (b - a) ≤ (b - a) - intervalFamilyMeasure s x y := by
  classical
  have hab : a ≤ b := by linarith
  let sBig := s.filter (fun i ↦ 1 ≤ y i - x i)
  let sSmall := s.filter (fun i ↦ ¬ 1 ≤ y i - x i)
  have hunion : sBig ∪ sSmall = s := by
    ext i; simp only [sBig, sSmall, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj_sets : Disjoint sBig sSmall := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact (Finset.mem_filter.mp hi2).2 (Finset.mem_filter.mp hi1).2
  have hsBig_sub : sBig ⊆ s := Finset.filter_subset _ _
  have hsSmall_sub : sSmall ⊆ s := Finset.filter_subset _ _
  have hlen_small : ∀ i ∈ sSmall, y i - x i ≤ 1 := fun i hi ↦
    le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hi).2)
  have hth_pos : 0 < solovayTheta ρ := (solovayTheta_mem_Ioo hρ).1
  by_cases hbig_ne : sBig.Nonempty
  · have hbig := solovay_dyadic_big_measure_ge sBig x y hlam hρ
      (isDisjointSubintervalFamily_subset hsBig_sub hdisj)
      (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      (fun i hi ↦ hlen_hi i (hsBig_sub hi))
      (fun i hi j hj hij ↦ hgap i (hsBig_sub hi) j (hsBig_sub hj) hij)
    have hdisj_union : IsDisjointSubintervalFamily (sBig ∪ sSmall) x y a b := by rwa [hunion]
    have hstep := solovay_complement_partition_step_of_nonempty sBig sSmall x y
      zero_le_one zero_lt_one hbig_ne hdisj_union hdisj_sets hlen_small
      (fun i hi j hj hij ↦ hdist1 i (hsSmall_sub hi) j (hunion ▸ hj) hij)
    rw [hunion] at hstep
    have hcoeff : (1 : ℝ) + 2 * 1 / 1 = 3 := by norm_num
    rw [hcoeff] at hstep
    have hrem_nonneg : 0 ≤ (b - a) - intervalFamilyMeasure s x y :=
      sub_nonneg.mpr (intervalFamilyMeasure_le s x y hab hdisj)
    nlinarith
  · have hbig_empty : sBig = ∅ := Finset.not_nonempty_iff_eq_empty.mp hbig_ne
    have hs_eq : s = sSmall := by rw [← hunion, hbig_empty, Finset.empty_union]
    have hth_le : solovayTheta ρ ≤ 1 / 16 := by
      rw [solovayTheta_apply]
      have hr_lt : (3 / 4 : ℝ) ^ ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hρ
      have hexp_le : Real.exp (-(solovayStepConst ρ / (1 - (3 / 4 : ℝ) ^ ρ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (solovayStepConst_pos ρ).le
          (sub_nonneg.mpr hr_lt.le)))
      linarith
    by_cases hcard : s.card ≤ 1
    · have hmeas_le : intervalFamilyMeasure s x y ≤ 3 / 4 * (b - a) := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc0 | hc1
        · rw [Finset.card_eq_zero.mp hc0, intervalFamilyMeasure_apply, Finset.sum_empty]
          positivity
        · obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hc1
          have hi_s : i ∈ s := hi_eq ▸ Finset.mem_singleton_self i
          rw [hi_eq, intervalFamilyMeasure_apply, Finset.sum_singleton,
            intervalLength_of_le (hdisj.1 i hi_s).2.1]
          exact hlen_hi i hi_s
      nlinarith
    · have hcard2 : 2 ≤ s.card := by omega
      have hstep := disjoint_family_measure_le_of_gap s x y hab zero_le_one hcard2 hdisj
        (fun i hi ↦ hlen_small i (hs_eq ▸ hi)) hdist1
      nlinarith

/-- Partition form of Solovay's existence of large intervals: if `sG` (good intervals) and `sB`
(bad intervals) partition `[a, b]` (`b - a > 1`), with pairwise `ρ`-effective gaps among `sG`,
every good interval of length `≤ (3/4)(b - a)`, and every bad interval of length `≥ 1`, then the
total measure of the bad intervals is at least `solovayTheta ρ * (b - a)`. -/
theorem solovay_partition_bad_measure_ge {ι : Type*} [DecidableEq ι]
    (sG sB : Finset ι) (x y : ι → ℝ) (a b ρ : ℝ)
    (hlam : 1 < b - a) (hρ : 0 < ρ)
    (hdisj_union : IsDisjointSubintervalFamily (sG ∪ sB) x y a b)
    (hcover : intervalFamilyMeasure sG x y + intervalFamilyMeasure sB x y = b - a)
    (hgap : ∀ i ∈ sG, ∀ j ∈ sG, i ≠ j → HasEffectiveGap ρ (x i) (y i) (x j) (y j))
    (hlen_good : ∀ i ∈ sG, y i - x i ≤ 3 / 4 * (b - a))
    (hlen_bad : ∀ j ∈ sB, 1 ≤ y j - x j)
    (hsep : ∀ i ∈ sG, ∀ j ∈ sG, i ≠ j →
      ∃ k ∈ sB, (y i ≤ x k ∧ y k ≤ x j) ∨ (y j ≤ x k ∧ y k ≤ x i)) :
    solovayTheta ρ * (b - a) ≤ intervalFamilyMeasure sB x y := by
  have hdist1 : ∀ i ∈ sG, ∀ j ∈ sG, i ≠ j → 1 ≤ intervalDist (x i) (y i) (x j) (y j) := by
    intro i hi j hj hij
    obtain ⟨k, hk, hmid⟩ := hsep i hi j hj hij
    have hk_len : 1 ≤ y k - x k := hlen_bad k hk
    have hi_le : x i ≤ y i := (hdisj_union.1 i (Finset.mem_union_left _ hi)).2.1
    have hj_le : x j ≤ y j := (hdisj_union.1 j (Finset.mem_union_left _ hj)).2.1
    rcases hmid with ⟨hik, hkj⟩ | ⟨hjk, hki⟩
    · rw [intervalDist_of_le hi_le hj_le (by linarith)]
      linarith
    · rw [intervalDist_symm, intervalDist_of_le hj_le hi_le (by linarith)]
      linarith
  have hbad := solovay_bad_measure_ge sG x y a b ρ hlam hρ
    (isDisjointSubintervalFamily_subset Finset.subset_union_left hdisj_union)
    hlen_good hgap hdist1
  linarith

/-- Contrapositive form of Solovay's existence of large intervals: if a finite disjoint subinterval
family $s$ inside $[a, b]$ ($b - a > 1$) satisfies pairwise $\rho$-effective gaps ($\rho > 0$) and
pairwise distance at least $1$, and its total measure exceeds $(1 - \theta(\rho))(b - a)$, then
there exists an interval $i \in s$ of length $y_i - x_i > \frac{3}{4}(b - a)$. -/
theorem exists_good_interval_gt_three_fourths {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (a b ρ : ℝ) (hlam : 1 < b - a) (hρ : 0 < ρ)
    (hdisj : IsDisjointSubintervalFamily s x y a b)
    (hgap : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → HasEffectiveGap ρ (x i) (y i) (x j) (y j))
    (hdist1 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ intervalDist (x i) (y i) (x j) (y j))
    (hmeas : (1 - solovayTheta ρ) * (b - a) < intervalFamilyMeasure s x y) :
    ∃ i ∈ s, 3 / 4 * (b - a) < y i - x i := by
  by_contra hno
  push Not at hno
  have hbad := solovay_bad_measure_ge s x y a b ρ hlam hρ hdisj hno hgap hdist1
  linarith

end SolovayCombinatorics

section OverlapLemmas

/-- Pairwise overlap of large subintervals: if $[a_1, b_1], [a_2, b_2] \subseteq [0, L]$ both have
length strictly greater than $\frac{3}{4} L$, then their intersection
$[\max(a_1, a_2), \min(b_1, b_2)]$ has length strictly greater than $\frac{1}{2} L$. -/
theorem overlapping_subintervals_of_length_gt_three_fourths {L a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : b₁ ≤ L) (ha₂ : 0 ≤ a₂) (hb₂ : b₂ ≤ L)
    (hlen₁ : 3 / 4 * L < b₁ - a₁) (hlen₂ : 3 / 4 * L < b₂ - a₂) :
    1 / 2 * L < min b₁ b₂ - max a₁ a₂ := by
  rcases le_total b₁ b₂ with h12 | h21 <;> rcases le_total a₁ a₂ with ha12 | ha21
  · rw [min_eq_left h12, max_eq_right ha12]; linarith
  · rw [min_eq_left h12, max_eq_left ha21]; linarith
  · rw [min_eq_right h21, max_eq_right ha12]; linarith
  · rw [min_eq_right h21, max_eq_left ha21]; linarith

/-- Triple overlap of large subintervals: if $[a_1, b_1], [a_2, b_2], [a_3, b_3] \subseteq [0, L]$
($L > 0$) each have length strictly greater than $\frac{3}{4} L$, then their triple intersection
$[\max(a_1, \max(a_2, a_3)), \min(b_1, \min(b_2, b_3))]$ has length strictly greater than
$\frac{1}{4} L$. -/
theorem triple_overlapping_subintervals_of_length_gt_three_fourths
    {L a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (hL : 0 < L)
    (ha₁ : 0 ≤ a₁) (hb₁ : b₁ ≤ L)
    (ha₂ : 0 ≤ a₂) (hb₂ : b₂ ≤ L)
    (ha₃ : 0 ≤ a₃) (hb₃ : b₃ ≤ L)
    (hlen₁ : 3 / 4 * L < b₁ - a₁)
    (hlen₂ : 3 / 4 * L < b₂ - a₂)
    (hlen₃ : 3 / 4 * L < b₃ - a₃) :
    1 / 4 * L < min b₁ (min b₂ b₃) - max a₁ (max a₂ a₃) := by
  have h1 : a₁ < 1 / 4 * L := by linarith
  have h2 : a₂ < 1 / 4 * L := by linarith
  have h3 : a₃ < 1 / 4 * L := by linarith
  have hb1 : 3 / 4 * L < b₁ := by linarith
  have hb2 : 3 / 4 * L < b₂ := by linarith
  have hb3 : 3 / 4 * L < b₃ := by linarith
  have hmax : max a₁ (max a₂ a₃) < 1 / 4 * L := max_lt h1 (max_lt h2 h3)
  have hmin : 3 / 4 * L < min b₁ (min b₂ b₃) := lt_min hb1 (lt_min hb2 hb3)
  linarith

/-- Sharp threshold triple overlap of subintervals of length $> \frac{2}{3} L$: if
$[a_1, b_1], [a_2, b_2], [a_3, b_3] \subseteq [0, L]$ each have length strictly greater than
$\frac{2}{3} L$, then their triple intersection has strictly positive length. -/
theorem triple_overlapping_subintervals_of_length_gt_two_thirds
    {L a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : b₁ ≤ L) (ha₂ : 0 ≤ a₂) (hb₂ : b₂ ≤ L) (ha₃ : 0 ≤ a₃) (hb₃ : b₃ ≤ L)
    (hlen₁ : 2 / 3 * L < b₁ - a₁) (hlen₂ : 2 / 3 * L < b₂ - a₂) (hlen₃ : 2 / 3 * L < b₃ - a₃) :
    0 < min b₁ (min b₂ b₃) - max a₁ (max a₂ a₃) := by
  have hmax : max a₁ (max a₂ a₃) < 1 / 3 * L :=
    max_lt (by linarith) (max_lt (by linarith) (by linarith))
  have hmin : 2 / 3 * L < min b₁ (min b₂ b₃) :=
    lt_min (by linarith) (lt_min (by linarith) (by linarith))
  linarith

end OverlapLemmas

end PaperLib.Dynamics
