module

public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Tactic

/-!
# Metric Modulars, Convexity, Modular Sets, and Modular Convergence

This module develops the foundational theory of Chistyakov's metric modular spaces:

1. **Metric modulars, strictness, and convexity**: `PaperLib.MetricModular.IsMetricModular`,
   `PaperLib.MetricModular.IsStrictModular`, `PaperLib.MetricModular.IsConvexModular`, antitonicity
   in the scale parameter $\lambda > 0$, finite-sum iterated triangle and convexity bounds,
   asymptotic limits as $\lambda \to \infty$ and $\lambda \to 0^+$, and the scaled convex modular
   $w_\lambda / \lambda$.
2. **Modular sets**: `PaperLib.MetricModular.modularSet` ($X_w(x_0)$) and
   `PaperLib.MetricModular.modularSetStar` ($X_w^*(x_0)$), their equivalence-relation and partition
   properties, the general inclusion $X_w(x_0) \subseteq X_w^*(x_0)$, and equality
   $X_w(x_0) = X_w^*(x_0)$ when $w$ is convex.
3. **Modular convergence, Cauchy sequences, and completeness**:
   `PaperLib.MetricModular.ModularConvergesTo`, `PaperLib.MetricModular.IsModularCauchy`,
   `PaperLib.MetricModular.IsModularCompleteOn`, `PaperLib.MetricModular.IsModularComplete`,
   uniqueness of limits for strict modulars, and closedness of $X_w^*(x_0)$ under modular
   convergence.
4. **Canonical examples and separation witnesses on $\mathbb{R}$**:
   `PaperLib.MetricModular.realDivModular`, `PaperLib.MetricModular.realDistModular`, and
   `PaperLib.MetricModular.realThreshModular`, witnessing strictness, convexity, non-convexity, and
   non-strictness.

## Main declarations

- `PaperLib.MetricModular.IsMetricModular`, `PaperLib.MetricModular.IsStrictModular`,
  `PaperLib.MetricModular.IsConvexModular`, `PaperLib.MetricModular.isConvexModular_of_axioms`.
- `PaperLib.MetricModular.IsMetricModular.antitoneOn`,
  `PaperLib.MetricModular.IsMetricModular.triangle_sum`,
  `PaperLib.MetricModular.IsConvexModular.le_div_mul_of_le`,
  `PaperLib.MetricModular.IsConvexModular.tendsto_atTop_of_ne_top`,
  `PaperLib.MetricModular.IsConvexModular.tendsto_nhds_top_nhdsWithin_zero_of_ne`,
  `PaperLib.MetricModular.IsConvexModular.convex_triangle_sum`,
  `PaperLib.MetricModular.IsConvexModular.div_isConvexModular`.
- `PaperLib.MetricModular.modularSet`, `PaperLib.MetricModular.modularSetStar`,
  `PaperLib.MetricModular.modularSet_subset_modularSetStar`,
  `PaperLib.MetricModular.IsConvexModular.modularSet_eq_modularSetStar`,
  `PaperLib.MetricModular.IsMetricModular.modularSet_eq_iff`,
  `PaperLib.MetricModular.IsMetricModular.modularSetStar_eq_iff`.
- `PaperLib.MetricModular.ModularConvergesTo`, `PaperLib.MetricModular.IsModularCauchy`,
  `PaperLib.MetricModular.IsModularCompleteOn`, `PaperLib.MetricModular.IsModularComplete`,
  `PaperLib.MetricModular.IsMetricModular.modularConvergesTo_unique_of_isStrict`,
  `PaperLib.MetricModular.IsMetricModular.isModularCauchy_of_modularConvergesTo`,
  `PaperLib.MetricModular.IsModularComplete.isModularCompleteOn_modularSetStar`.
- `PaperLib.MetricModular.realDivModular`, `PaperLib.MetricModular.realDistModular`,
  `PaperLib.MetricModular.realThreshModular`.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MetricModular

/-! ### Metric Modulars, Strictness, and Convexity -/

section Definition

variable {X : Type*}

/-- A function $w : \mathbb{R} \to X \to X \to [0, \infty]$ is a *metric modular* on $X$ if on
$(0, \infty) \times X \times X$: (1) $(\forall \lambda > 0,\, w_\lambda(x, y) = 0) \iff x = y$,
(2) $w_\lambda(x, y) = w_\lambda(y, x)$ for all $\lambda > 0$, and
(3) $w_{\lambda + \mu}(x, y) \le w_\lambda(x, z) + w_\mu(y, z)$ for all $\lambda, \mu > 0$. -/
@[expose] def IsMetricModular (w : ℝ → X → X → ℝ≥0∞) : Prop :=
  (∀ x y : X, (∀ ⦃lam : ℝ⦄, 0 < lam → w lam x y = 0) ↔ x = y) ∧
    (∀ ⦃lam : ℝ⦄, 0 < lam → ∀ x y : X, w lam x y = w lam y x) ∧
    (∀ ⦃lam mu : ℝ⦄, 0 < lam → 0 < mu → ∀ x y z : X, w (lam + mu) x y ≤ w lam x z + w mu y z)

/-- Definitional unfolding of `PaperLib.MetricModular.IsMetricModular`. -/
lemma isMetricModular_def (w : ℝ → X → X → ℝ≥0∞) :
    IsMetricModular w =
      ((∀ x y : X, (∀ ⦃lam : ℝ⦄, 0 < lam → w lam x y = 0) ↔ x = y) ∧
        (∀ ⦃lam : ℝ⦄, 0 < lam → ∀ x y : X, w lam x y = w lam y x) ∧
        (∀ ⦃lam mu : ℝ⦄, 0 < lam → 0 < mu →
          ∀ x y z : X, w (lam + mu) x y ≤ w lam x z + w mu y z)) :=
  rfl

/-- Unfolding characterization of `PaperLib.MetricModular.IsMetricModular`. -/
@[grind =]
lemma isMetricModular_iff {w : ℝ → X → X → ℝ≥0∞} :
    IsMetricModular w ↔
      (∀ x y : X, (∀ ⦃lam : ℝ⦄, 0 < lam → w lam x y = 0) ↔ x = y) ∧
        (∀ ⦃lam : ℝ⦄, 0 < lam → ∀ x y : X, w lam x y = w lam y x) ∧
        (∀ ⦃lam mu : ℝ⦄, 0 < lam → 0 < mu →
          ∀ x y z : X, w (lam + mu) x y ≤ w lam x z + w mu y z) :=
  Iff.rfl

/-- A function $w : \mathbb{R} \to X \to X \to [0, \infty]$ is *strict* if
$w_\lambda(x, y) > 0$ for all $\lambda > 0$ whenever $x \ne y$. -/
@[expose] def IsStrictModular (w : ℝ → X → X → ℝ≥0∞) : Prop :=
  ∀ ⦃lam : ℝ⦄, 0 < lam → ∀ ⦃x y : X⦄, x ≠ y → 0 < w lam x y

/-- Definitional unfolding of `PaperLib.MetricModular.IsStrictModular`. -/
lemma isStrictModular_def (w : ℝ → X → X → ℝ≥0∞) :
    IsStrictModular w = (∀ ⦃lam : ℝ⦄, 0 < lam → ∀ ⦃x y : X⦄, x ≠ y → 0 < w lam x y) :=
  rfl

/-- Unfolding characterization of `PaperLib.MetricModular.IsStrictModular`. -/
@[grind =]
lemma isStrictModular_iff {w : ℝ → X → X → ℝ≥0∞} :
    IsStrictModular w ↔ ∀ ⦃lam : ℝ⦄, 0 < lam → ∀ ⦃x y : X⦄, x ≠ y → 0 < w lam x y :=
  Iff.rfl

/-- A function $w : \mathbb{R} \to X \to X \to [0, \infty]$ is a *convex modular* if it is a
metric modular satisfying $w_{\lambda + \mu}(x, y) \le \frac{\lambda}{\lambda + \mu}
w_\lambda(x, z) + \frac{\mu}{\lambda + \mu} w_\mu(z, y)$ for all $\lambda, \mu > 0$ and
$x, y, z \in X$. -/
@[expose] def IsConvexModular (w : ℝ → X → X → ℝ≥0∞) : Prop :=
  IsMetricModular w ∧
    ∀ ⦃lam mu : ℝ⦄, 0 < lam → 0 < mu → ∀ x y z : X,
      w (lam + mu) x y ≤
        ENNReal.ofReal (lam / (lam + mu)) * w lam x z +
          ENNReal.ofReal (mu / (lam + mu)) * w mu z y

/-- Definitional unfolding of `PaperLib.MetricModular.IsConvexModular`. -/
lemma isConvexModular_def (w : ℝ → X → X → ℝ≥0∞) :
    IsConvexModular w =
      (IsMetricModular w ∧
        ∀ ⦃lam mu : ℝ⦄, 0 < lam → 0 < mu → ∀ x y z : X,
          w (lam + mu) x y ≤
            ENNReal.ofReal (lam / (lam + mu)) * w lam x z +
              ENNReal.ofReal (mu / (lam + mu)) * w mu z y) :=
  rfl

/-- Unfolding characterization of `PaperLib.MetricModular.IsConvexModular`. -/
@[grind =]
lemma isConvexModular_iff {w : ℝ → X → X → ℝ≥0∞} :
    IsConvexModular w ↔
      IsMetricModular w ∧
        ∀ ⦃lam mu : ℝ⦄, 0 < lam → 0 < mu → ∀ x y z : X,
          w (lam + mu) x y ≤
            ENNReal.ofReal (lam / (lam + mu)) * w lam x z +
              ENNReal.ofReal (mu / (lam + mu)) * w mu z y :=
  Iff.rfl

/-- Construct `IsConvexModular` directly from identity separation, symmetry, and the convexity
inequality (which implies the modular triangle inequality automatically). -/
theorem isConvexModular_of_axioms {w : ℝ → X → X → ℝ≥0∞}
    (h_id : ∀ x y : X, (∀ ⦃lam : ℝ⦄, 0 < lam → w lam x y = 0) ↔ x = y)
    (h_symm : ∀ ⦃lam : ℝ⦄, 0 < lam → ∀ x y : X, w lam x y = w lam y x)
    (h_conv : ∀ ⦃lam mu : ℝ⦄, 0 < lam → 0 < mu → ∀ x y z : X,
      w (lam + mu) x y ≤
        ENNReal.ofReal (lam / (lam + mu)) * w lam x z +
          ENNReal.ofReal (mu / (lam + mu)) * w mu z y) :
    IsConvexModular w := by
  refine ⟨⟨h_id, h_symm, fun lam mu hlam hmu x y z ↦ ?_⟩, h_conv⟩
  have hsum : 0 < lam + mu := add_pos hlam hmu
  have h1 : ENNReal.ofReal (lam / (lam + mu)) ≤ 1 :=
    ENNReal.ofReal_le_one.mpr ((div_le_one hsum).mpr (le_add_of_nonneg_right hmu.le))
  have h2 : ENNReal.ofReal (mu / (lam + mu)) ≤ 1 :=
    ENNReal.ofReal_le_one.mpr ((div_le_one hsum).mpr (le_add_of_nonneg_left hlam.le))
  calc
    w (lam + mu) x y
        ≤ ENNReal.ofReal (lam / (lam + mu)) * w lam x z +
            ENNReal.ofReal (mu / (lam + mu)) * w mu z y := h_conv hlam hmu x y z
    _ ≤ 1 * w lam x z + 1 * w mu z y := by gcongr
    _ = w lam x z + w mu y z := by rw [one_mul, one_mul, h_symm hmu z y]

end Definition

/-! ### Basic Properties of Metric Modulars -/

section ModularProperties

variable {X : Type*} {w : ℝ → X → X → ℝ≥0∞}

/-- Diagonal values of a metric modular vanish for every $\lambda > 0$. -/
lemma IsMetricModular.self (hw : IsMetricModular w) {lam : ℝ} (hlam : 0 < lam) (x : X) :
    w lam x x = 0 :=
  (hw.1 x x).mpr rfl hlam

/-- Point separation from vanishing at all $\lambda > 0$. -/
lemma IsMetricModular.eq_of_forall_eq_zero (hw : IsMetricModular w) {x y : X}
    (h : ∀ ⦃lam : ℝ⦄, 0 < lam → w lam x y = 0) : x = y :=
  (hw.1 x y).mp h

/-- Symmetry of a metric modular. -/
lemma IsMetricModular.symm (hw : IsMetricModular w) {lam : ℝ} (hlam : 0 < lam) (x y : X) :
    w lam x y = w lam y x :=
  hw.2.1 hlam x y

/-- Triangle inequality of a metric modular in the form $w_{\lambda + \mu}(x, y) \le
w_\lambda(x, z) + w_\mu(y, z)$. -/
lemma IsMetricModular.triangle (hw : IsMetricModular w) {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (x y z : X) :
    w (lam + mu) x y ≤ w lam x z + w mu y z :=
  hw.2.2 hlam hmu x y z

/-- Symmetric-order triangle inequality $w_{\lambda + \mu}(x, y) \le w_\lambda(x, z) +
w_\mu(z, y)$. -/
lemma IsMetricModular.triangle' (hw : IsMetricModular w) {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (x y z : X) :
    w (lam + mu) x y ≤ w lam x z + w mu z y := by
  rw [← hw.symm hmu y z]
  exact hw.triangle hlam hmu x y z

/-- Distinct points have strictly positive modular value at every $\lambda > 0$ under strictness. -/
lemma IsStrictModular.pos_of_ne (hs : IsStrictModular w) {lam : ℝ} (hlam : 0 < lam)
    {x y : X} (hxy : x ≠ y) : 0 < w lam x y :=
  hs hlam hxy

/-- Under a strict metric modular, $w_\lambda(x, y) = 0$ if and only if $x = y$ for any fixed
$\lambda > 0$. -/
lemma IsMetricModular.eq_zero_iff_of_isStrict (hw : IsMetricModular w) (hs : IsStrictModular w)
    {lam : ℝ} (hlam : 0 < lam) {x y : X} : w lam x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hw.self hlam x⟩
  by_contra hne
  exact (hs.pos_of_ne hlam hne).ne' h

/-- Under a strict metric modular, $w_\lambda(x, y) = 0$ at a single $\lambda > 0$ implies
$x = y$. -/
lemma IsMetricModular.eq_of_eq_zero_of_isStrict (hw : IsMetricModular w) (hs : IsStrictModular w)
    {lam : ℝ} (hlam : 0 < lam) {x y : X} (h : w lam x y = 0) : x = y :=
  (hw.eq_zero_iff_of_isStrict hs hlam).mp h

/-- For a metric modular, $\lambda \mapsto w_\lambda(x, y)$ is non-increasing on $(0, \infty)$. -/
lemma IsMetricModular.antitone_le (hw : IsMetricModular w) {lam lam' : ℝ} (hlam : 0 < lam)
    (hle : lam ≤ lam') (x y : X) : w lam' x y ≤ w lam x y := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have hsub : 0 < lam' - lam := sub_pos.mpr hlt
    have hsum : lam + (lam' - lam) = lam' := add_sub_cancel lam lam'
    calc
      w lam' x y = w (lam + (lam' - lam)) x y := by rw [hsum]
      _ ≤ w lam x y + w (lam' - lam) y y := hw.triangle' hlam hsub x y y
      _ = w lam x y := by rw [hw.self hsub y, add_zero]

/-- For a metric modular, $\lambda \mapsto w_\lambda(x, y)$ is `AntitoneOn` on `Ioi 0`. -/
theorem IsMetricModular.antitoneOn (hw : IsMetricModular w) (x y : X) :
    AntitoneOn (fun lam ↦ w lam x y) (Ioi 0) :=
  fun _ hlam _ _ hle ↦ hw.antitone_le hlam hle x y

/-- Iterated modular triangle inequality over a nonempty interval `Finset.Ico n m`. -/
theorem IsMetricModular.triangle_sum (hw : IsMetricModular w) (u : ℕ → X) (lam : ℕ → ℝ)
    {n m : ℕ} (hnm : n < m) (hpos : ∀ j ∈ Finset.Ico n m, 0 < lam j) :
    w (∑ j ∈ Finset.Ico n m, lam j) (u n) (u m) ≤
      ∑ j ∈ Finset.Ico n m, w (lam j) (u j) (u (j + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hnm
  clear hnm
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hk : n ≤ n + k + 1 := by omega
    have hpos_head : ∀ j ∈ Finset.Ico n (n + k + 1), 0 < lam j :=
      fun j hj ↦ hpos j (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1,
        lt_trans (Finset.mem_Ico.mp hj).2 (by omega)⟩)
    have hsum_pos : 0 < ∑ j ∈ Finset.Ico n (n + k + 1), lam j :=
      Finset.sum_pos (fun j hj ↦ hpos_head j hj) ⟨n, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    have hlast_pos : 0 < lam (n + k + 1) :=
      hpos (n + k + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have hsum_eq : ∑ j ∈ Finset.Ico n (n + (k + 1) + 1), lam j =
        (∑ j ∈ Finset.Ico n (n + k + 1), lam j) + lam (n + k + 1) := by
      simpa [Nat.add_assoc] using Finset.sum_Ico_succ_top hk lam
    have hrhs_eq : ∑ j ∈ Finset.Ico n (n + (k + 1) + 1), w (lam j) (u j) (u (j + 1)) =
        (∑ j ∈ Finset.Ico n (n + k + 1), w (lam j) (u j) (u (j + 1))) +
          w (lam (n + k + 1)) (u (n + k + 1)) (u (n + k + 2)) := by
      simpa [Nat.add_assoc] using
        Finset.sum_Ico_succ_top hk (fun j ↦ w (lam j) (u j) (u (j + 1)))
    rw [hsum_eq, hrhs_eq]
    have hstep := hw.triangle' hsum_pos hlast_pos (u n) (u (n + (k + 1) + 1)) (u (n + k + 1))
    rw [show n + (k + 1) + 1 = n + k + 2 by omega] at hstep
    exact hstep.trans (add_le_add (ih hpos_head) le_rfl)

end ModularProperties

/-! ### Convex Modular Properties -/

section ConvexProperties

variable {X : Type*} {w : ℝ → X → X → ℝ≥0∞}

/-- Extract the underlying `IsMetricModular` predicate from `IsConvexModular`. -/
lemma IsConvexModular.isMetricModular (hw : IsConvexModular w) : IsMetricModular w := hw.1

/-- Convex triangle inequality for `IsConvexModular`. -/
lemma IsConvexModular.convex_triangle (hw : IsConvexModular w) {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (x y z : X) :
    w (lam + mu) x y ≤
      ENNReal.ofReal (lam / (lam + mu)) * w lam x z +
        ENNReal.ofReal (mu / (lam + mu)) * w mu z y :=
  hw.2 hlam hmu x y z

/-- Linear decay estimate $w_{\lambda'}(x, y) \le \frac{\lambda}{\lambda'} w_\lambda(x, y)$ for
$0 < \lambda \le \lambda'$ when $w$ is convex. -/
theorem IsConvexModular.le_div_mul_of_le (hw : IsConvexModular w) {lam lam' : ℝ}
    (hlam : 0 < lam) (hle : lam ≤ lam') (x y : X) :
    w lam' x y ≤ ENNReal.ofReal (lam / lam') * w lam x y := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rw [div_self hlam.ne', ENNReal.ofReal_one, one_mul]
  · have hsub : 0 < lam' - lam := sub_pos.mpr hlt
    have hsum : lam + (lam' - lam) = lam' := add_sub_cancel lam lam'
    calc
      w lam' x y = w (lam + (lam' - lam)) x y := by rw [hsum]
      _ ≤ ENNReal.ofReal (lam / (lam + (lam' - lam))) * w lam x y +
            ENNReal.ofReal ((lam' - lam) / (lam + (lam' - lam))) * w (lam' - lam) y y :=
        hw.convex_triangle hlam hsub x y y
      _ = ENNReal.ofReal (lam / lam') * w lam x y := by
        rw [hsum, hw.isMetricModular.self hsub y, mul_zero, add_zero]

/-- If $w$ is convex and $w_{\lambda_0}(x, y) < \infty$ for some $\lambda_0 > 0$, then
$w_\lambda(x, y) \to 0$ as $\lambda \to \infty$. -/
theorem IsConvexModular.tendsto_atTop_of_ne_top (hw : IsConvexModular w) {x y : X}
    (hfin : ∃ lam₀ > 0, w lam₀ x y ≠ ⊤) :
    Tendsto (fun lam ↦ w lam x y) atTop (𝓝 0) := by
  rcases hfin with ⟨lam₀, hlam₀, hne_top⟩
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact Eventually.of_forall fun _ ↦ le_top
  · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
    have hC_nonneg : 0 ≤ (w lam₀ x y).toReal := ENNReal.toReal_nonneg
    refine eventually_atTop.mpr ⟨max lam₀ (lam₀ * ((w lam₀ x y).toReal + 1) / ε.toReal),
      fun lam hlam ↦ ?_⟩
    have hlam_ge : lam₀ ≤ lam := (le_max_left _ _).trans hlam
    have hbound : lam₀ * ((w lam₀ x y).toReal + 1) / ε.toReal ≤ lam :=
      (le_max_right _ _).trans hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le hlam₀ hlam_ge
    have hconv := hw.le_div_mul_of_le hlam₀ hlam_ge x y
    have hmul_le : ENNReal.ofReal (lam₀ / lam) * w lam₀ x y ≤ ε := by
      have hreal : (lam₀ / lam) * (w lam₀ x y).toReal ≤ ε.toReal := by
        have h1 : lam₀ * ((w lam₀ x y).toReal + 1) ≤ lam * ε.toReal :=
          (div_le_iff₀ hε_pos).mp hbound
        have h2 : lam₀ * (w lam₀ x y).toReal ≤ ε.toReal * lam := by nlinarith
        calc
          (lam₀ / lam) * (w lam₀ x y).toReal = (lam₀ * (w lam₀ x y).toReal) / lam :=
            div_mul_eq_mul_div _ _ _
          _ ≤ ε.toReal := (div_le_iff₀ hlam_pos).mpr h2
      calc
        ENNReal.ofReal (lam₀ / lam) * w lam₀ x y
            = ENNReal.ofReal (lam₀ / lam) * ENNReal.ofReal (w lam₀ x y).toReal := by
          rw [ENNReal.ofReal_toReal hne_top]
        _ = ENNReal.ofReal ((lam₀ / lam) * (w lam₀ x y).toReal) := by
          rw [← ENNReal.ofReal_mul (div_nonneg hlam₀.le hlam_pos.le)]
        _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal hreal
        _ = ε := ENNReal.ofReal_toReal hε_top
    exact hconv.trans hmul_le

/-- For a convex modular $w$ and distinct points $x \ne y$, $w_\lambda(x, y) \to \infty$ as
$\lambda \to 0^+$. -/
theorem IsConvexModular.tendsto_nhds_top_nhdsWithin_zero_of_ne (hw : IsConvexModular w)
    {x y : X} (hne : x ≠ y) :
    Tendsto (fun lam ↦ w lam x y) (𝓝[>] 0) (𝓝 ⊤) := by
  have hnot : ¬ ∀ ⦃lam : ℝ⦄, 0 < lam → w lam x y = 0 :=
    fun h ↦ hne (hw.isMetricModular.eq_of_forall_eq_zero h)
  push Not at hnot
  rcases hnot with ⟨lam₁, hlam₁, hpos_ne⟩
  have hpos : 0 < w lam₁ x y := pos_iff_ne_zero.mpr hpos_ne
  refine ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun M ↦ ?_
  rcases eq_or_ne (w lam₁ x y) ⊤ with htop | hne_top
  · refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr ⟨lam₁, hlam₁,
      fun lam hdist hmem ↦ ?_⟩)
    have hlam_pos : 0 < lam := hmem
    have hle : lam ≤ lam₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hlam_pos] at hdist
      exact hdist.le
    calc
      (M : ℝ≥0∞) < ⊤ := ENNReal.coe_lt_top
      _ = w lam₁ x y := htop.symm
      _ ≤ w lam x y := hw.isMetricModular.antitone_le hlam_pos hle x y
  · have hval_pos : 0 < (w lam₁ x y).toReal := ENNReal.toReal_pos hpos.ne' hne_top
    let δ : ℝ := min lam₁ (lam₁ * (w lam₁ x y).toReal / ((M : ℝ) + 1))
    have hδ_pos : 0 < δ := lt_min hlam₁ (div_pos (mul_pos hlam₁ hval_pos) (by positivity))
    refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos,
      fun lam hdist hmem ↦ ?_⟩)
    have hlam_pos : 0 < lam := hmem
    have hlam_lt_δ : lam < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hlam_pos] at hdist
      exact hdist
    have hlam_lt_lam₁ : lam < lam₁ := hlam_lt_δ.trans_le (min_le_left _ _)
    have hconv := hw.le_div_mul_of_le hlam_pos hlam_lt_lam₁.le x y
    have hlt_frac : lam < lam₁ * (w lam₁ x y).toReal / ((M : ℝ) + 1) :=
      hlam_lt_δ.trans_le (min_le_right _ _)
    have hmul_lt : (M : ℝ) + 1 < (lam₁ / lam) * (w lam₁ x y).toReal := by
      have h1 : lam * ((M : ℝ) + 1) < lam₁ * (w lam₁ x y).toReal :=
        (lt_div_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) + 1)).mp hlt_frac
      rw [div_mul_eq_mul_div, lt_div_iff₀ hlam_pos]
      linarith
    have hM_lt_real : (M : ℝ) < (lam₁ / lam) * (w lam₁ x y).toReal := by linarith
    by_cases hw_top : w lam x y = ⊤
    · simp [hw_top]
    · have hreal_le : (lam₁ / lam) * (w lam₁ x y).toReal ≤ (w lam x y).toReal := by
        have hconv' : w lam₁ x y ≤ ENNReal.ofReal (lam / lam₁) * w lam x y := hconv
        have hcoe : ENNReal.ofReal (lam / lam₁) * w lam x y =
            ENNReal.ofReal ((lam / lam₁) * (w lam x y).toReal) := by
          rw [ENNReal.ofReal_mul (div_nonneg hlam_pos.le hlam₁.le), ENNReal.ofReal_toReal hw_top]
        rw [hcoe, ← ENNReal.ofReal_toReal hne_top] at hconv'
        have hre := ENNReal.ofReal_le_ofReal_iff (mul_nonneg (div_nonneg hlam_pos.le hlam₁.le)
          ENNReal.toReal_nonneg) |>.mp hconv'
        calc
          (lam₁ / lam) * (w lam₁ x y).toReal
              ≤ (lam₁ / lam) * ((lam / lam₁) * (w lam x y).toReal) :=
            mul_le_mul_of_nonneg_left hre (div_nonneg hlam₁.le hlam_pos.le)
          _ = (w lam x y).toReal := by field_simp [hlam_pos.ne', hlam₁.ne']
      have hlt_real : (M : ℝ) < (w lam x y).toReal := hM_lt_real.trans_le hreal_le
      have hpos_real : 0 < (w lam x y).toReal := lt_of_le_of_lt M.coe_nonneg hlt_real
      rw [← ENNReal.ofReal_toReal hw_top, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos_real).mpr hlt_real

/-- Iterated convex combination bound for a convex modular over a nonempty interval
`Finset.Ico n m`. -/
theorem IsConvexModular.convex_triangle_sum (hw : IsConvexModular w) (u : ℕ → X) (lam : ℕ → ℝ)
    {n m : ℕ} (hnm : n < m) (hpos : ∀ j ∈ Finset.Ico n m, 0 < lam j) :
    w (∑ j ∈ Finset.Ico n m, lam j) (u n) (u m) ≤
      ∑ j ∈ Finset.Ico n m,
        ENNReal.ofReal (lam j / ∑ i ∈ Finset.Ico n m, lam i) * w (lam j) (u j) (u (j + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hnm
  clear hnm
  induction k with
  | zero =>
    have hlam_pos : 0 < lam n := hpos n (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self n⟩)
    simp [div_self hlam_pos.ne']
  | succ k ih =>
    have hk : n ≤ n + k + 1 := by omega
    have hpos_head : ∀ j ∈ Finset.Ico n (n + k + 1), 0 < lam j :=
      fun j hj ↦ hpos j (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1,
        lt_trans (Finset.mem_Ico.mp hj).2 (by omega)⟩)
    set Λ₁ := ∑ j ∈ Finset.Ico n (n + k + 1), lam j
    set μ := lam (n + k + 1)
    have hΛ₁_pos : 0 < Λ₁ :=
      Finset.sum_pos (fun j hj ↦ hpos_head j hj) ⟨n, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    have hμ_pos : 0 < μ := hpos (n + k + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have hΛ_pos : 0 < Λ₁ + μ := add_pos hΛ₁_pos hμ_pos
    have hsum_eq : ∑ j ∈ Finset.Ico n (n + (k + 1) + 1), lam j = Λ₁ + μ := by
      simpa [Nat.add_assoc, Λ₁, μ] using Finset.sum_Ico_succ_top hk lam
    rw [hsum_eq]
    have hstep := hw.convex_triangle hΛ₁_pos hμ_pos (u n) (u (n + k + 2)) (u (n + k + 1))
    have hIH := ih hpos_head
    have hmul_IH : ENNReal.ofReal (Λ₁ / (Λ₁ + μ)) * w Λ₁ (u n) (u (n + k + 1)) ≤
        ∑ j ∈ Finset.Ico n (n + k + 1),
          ENNReal.ofReal (lam j / (Λ₁ + μ)) * w (lam j) (u j) (u (j + 1)) := by
      calc
        ENNReal.ofReal (Λ₁ / (Λ₁ + μ)) * w Λ₁ (u n) (u (n + k + 1))
            ≤ ENNReal.ofReal (Λ₁ / (Λ₁ + μ)) *
                ∑ j ∈ Finset.Ico n (n + k + 1),
                  ENNReal.ofReal (lam j / Λ₁) * w (lam j) (u j) (u (j + 1)) := by gcongr
        _ = ∑ j ∈ Finset.Ico n (n + k + 1),
              ENNReal.ofReal (Λ₁ / (Λ₁ + μ)) *
                (ENNReal.ofReal (lam j / Λ₁) * w (lam j) (u j) (u (j + 1))) :=
          Finset.mul_sum _ _ _
        _ = ∑ j ∈ Finset.Ico n (n + k + 1),
              ENNReal.ofReal (lam j / (Λ₁ + μ)) * w (lam j) (u j) (u (j + 1)) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hΛ₁_pos.le hΛ_pos.le)]
          have hfrac : (Λ₁ / (Λ₁ + μ)) * (lam j / Λ₁) = lam j / (Λ₁ + μ) := by
            field_simp [hΛ₁_pos.ne', hΛ_pos.ne']
          rw [hfrac]
    have hhead_split :
        ∑ j ∈ Finset.Ico n (n + (k + 1) + 1),
            ENNReal.ofReal (lam j / (Λ₁ + μ)) * w (lam j) (u j) (u (j + 1)) =
          (∑ j ∈ Finset.Ico n (n + k + 1),
            ENNReal.ofReal (lam j / (Λ₁ + μ)) * w (lam j) (u j) (u (j + 1))) +
            ENNReal.ofReal (μ / (Λ₁ + μ)) * w μ (u (n + k + 1)) (u (n + k + 2)) := by
      simpa [Nat.add_assoc, μ] using
        Finset.sum_Ico_succ_top hk
          (fun j ↦ ENNReal.ofReal (lam j / (Λ₁ + μ)) * w (lam j) (u j) (u (j + 1)))
    rw [hhead_split, show n + (k + 1) + 1 = n + k + 2 by omega]
    exact hstep.trans (add_le_add hmul_IH le_rfl)

/-- For a convex modular $w$, the scaled function $v_\lambda(x, y) = w_\lambda(x, y) / \lambda$
is again a convex metric modular on $X$. -/
theorem IsConvexModular.div_isConvexModular (hw : IsConvexModular w) :
    IsConvexModular (fun lam x y ↦ w lam x y / ENNReal.ofReal lam) := by
  refine isConvexModular_of_axioms ?_ ?_ ?_
  · intro x y
    constructor
    · intro h
      refine hw.isMetricModular.eq_of_forall_eq_zero fun lam hlam ↦ ?_
      have h0 := h hlam
      have hne_top : ENNReal.ofReal lam ≠ ⊤ := ENNReal.ofReal_ne_top
      exact (ENNReal.div_eq_zero_iff.mp h0).resolve_right hne_top
    · intro h lam hlam
      subst h
      simp [hw.isMetricModular.self hlam x]
  · intro lam hlam x y
    rw [hw.isMetricModular.symm hlam x y]
  · intro lam mu hlam hmu x y z
    have hconv := hw.convex_triangle hlam hmu x y z
    have hsum_pos : 0 < lam + mu := add_pos hlam hmu
    have hdiv : w (lam + mu) x y / ENNReal.ofReal (lam + mu) ≤
        (ENNReal.ofReal (lam / (lam + mu)) * w lam x z +
          ENNReal.ofReal (mu / (lam + mu)) * w mu z y) / ENNReal.ofReal (lam + mu) :=
      ENNReal.div_le_div_right hconv _
    refine hdiv.trans ?_
    rw [ENNReal.add_div]
    have hterm1 : ENNReal.ofReal (lam / (lam + mu)) * w lam x z / ENNReal.ofReal (lam + mu) ≤
        ENNReal.ofReal (lam / (lam + mu)) * (w lam x z / ENNReal.ofReal lam) := by
      have hratio : ENNReal.ofReal (lam / (lam + mu)) / ENNReal.ofReal (lam + mu) ≤
          ENNReal.ofReal (lam / (lam + mu)) / ENNReal.ofReal lam := by
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
        have heq1 : (ENNReal.ofReal (lam + mu))⁻¹ * ENNReal.ofReal (lam / (lam + mu)) =
            ENNReal.ofReal (lam / (lam + mu) / (lam + mu)) := by
          rw [← ENNReal.ofReal_inv_of_pos hsum_pos,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hsum_pos.le), inv_mul_eq_div]
        have heq2 : (ENNReal.ofReal lam)⁻¹ * ENNReal.ofReal (lam / (lam + mu)) =
            ENNReal.ofReal (lam / (lam + mu) / lam) := by
          rw [← ENNReal.ofReal_inv_of_pos hlam,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le), inv_mul_eq_div]
        rw [heq1, heq2]
        refine ENNReal.ofReal_le_ofReal ?_
        have hle_lam : lam ≤ lam + mu := le_add_of_nonneg_right hmu.le
        exact div_le_div_of_nonneg_left (div_nonneg hlam.le hsum_pos.le) hlam hle_lam
      calc
        ENNReal.ofReal (lam / (lam + mu)) * w lam x z / ENNReal.ofReal (lam + mu)
            = (ENNReal.ofReal (lam / (lam + mu)) / ENNReal.ofReal (lam + mu)) * w lam x z := by
          simp only [ENNReal.div_eq_inv_mul]; ring
        _ ≤ (ENNReal.ofReal (lam / (lam + mu)) / ENNReal.ofReal lam) * w lam x z := by gcongr
        _ = ENNReal.ofReal (lam / (lam + mu)) * (w lam x z / ENNReal.ofReal lam) := by
          simp only [ENNReal.div_eq_inv_mul]; ring
    have hterm2 : ENNReal.ofReal (mu / (lam + mu)) * w mu z y / ENNReal.ofReal (lam + mu) ≤
        ENNReal.ofReal (mu / (lam + mu)) * (w mu z y / ENNReal.ofReal mu) := by
      have hratio : ENNReal.ofReal (mu / (lam + mu)) / ENNReal.ofReal (lam + mu) ≤
          ENNReal.ofReal (mu / (lam + mu)) / ENNReal.ofReal mu := by
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
        have heq1 : (ENNReal.ofReal (lam + mu))⁻¹ * ENNReal.ofReal (mu / (lam + mu)) =
            ENNReal.ofReal (mu / (lam + mu) / (lam + mu)) := by
          rw [← ENNReal.ofReal_inv_of_pos hsum_pos,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hsum_pos.le), inv_mul_eq_div]
        have heq2 : (ENNReal.ofReal mu)⁻¹ * ENNReal.ofReal (mu / (lam + mu)) =
            ENNReal.ofReal (mu / (lam + mu) / mu) := by
          rw [← ENNReal.ofReal_inv_of_pos hmu,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hmu.le), inv_mul_eq_div]
        rw [heq1, heq2]
        refine ENNReal.ofReal_le_ofReal ?_
        have hle_mu : mu ≤ lam + mu := le_add_of_nonneg_left hlam.le
        exact div_le_div_of_nonneg_left (div_nonneg hmu.le hsum_pos.le) hmu hle_mu
      calc
        ENNReal.ofReal (mu / (lam + mu)) * w mu z y / ENNReal.ofReal (lam + mu)
            = (ENNReal.ofReal (mu / (lam + mu)) / ENNReal.ofReal (lam + mu)) * w mu z y := by
          simp only [ENNReal.div_eq_inv_mul]; ring
        _ ≤ (ENNReal.ofReal (mu / (lam + mu)) / ENNReal.ofReal mu) * w mu z y := by gcongr
        _ = ENNReal.ofReal (mu / (lam + mu)) * (w mu z y / ENNReal.ofReal mu) := by
          simp only [ENNReal.div_eq_inv_mul]; ring
    exact add_le_add hterm1 hterm2

/-- Dividing a convex modular by $\lambda$ preserves strictness. -/
theorem IsStrictModular.div_isStrictModular (hs : IsStrictModular w) :
    IsStrictModular (fun lam x y ↦ w lam x y / ENNReal.ofReal lam) := by
  intro lam hlam x y hne
  exact ENNReal.div_pos (hs.pos_of_ne hlam hne).ne' ENNReal.ofReal_ne_top

end ConvexProperties

/-! ### Modular Sets and Partition Properties -/

section ModularSets

variable {X : Type*} {w : ℝ → X → X → ℝ≥0∞}

/-- The modular set $X_w(x_0) = \{x \in X : w_\lambda(x, x_0) \to 0 \text{ as } \lambda \to
\infty\}$. -/
@[expose] def modularSet (w : ℝ → X → X → ℝ≥0∞) (x₀ : X) : Set X :=
  {x : X | Tendsto (fun lam ↦ w lam x x₀) atTop (𝓝 0)}

/-- Definitional unfolding of `PaperLib.MetricModular.modularSet`. -/
lemma modularSet_def (w : ℝ → X → X → ℝ≥0∞) (x₀ : X) :
    modularSet w x₀ = {x : X | Tendsto (fun lam ↦ w lam x x₀) atTop (𝓝 0)} :=
  rfl

/-- Membership characterization for `PaperLib.MetricModular.modularSet`. -/
@[simp, grind =]
lemma mem_modularSet_iff {w : ℝ → X → X → ℝ≥0∞} {x₀ x : X} :
    x ∈ modularSet w x₀ ↔ Tendsto (fun lam ↦ w lam x x₀) atTop (𝓝 0) :=
  Iff.rfl

/-- The modular set $X_w^*(x_0) = \{x \in X : \exists \lambda > 0,\, w_\lambda(x, x_0) <
\infty\}$. -/
@[expose] def modularSetStar (w : ℝ → X → X → ℝ≥0∞) (x₀ : X) : Set X :=
  {x : X | ∃ lam > 0, w lam x x₀ ≠ ⊤}

/-- Definitional unfolding of `PaperLib.MetricModular.modularSetStar`. -/
lemma modularSetStar_def (w : ℝ → X → X → ℝ≥0∞) (x₀ : X) :
    modularSetStar w x₀ = {x : X | ∃ lam > 0, w lam x x₀ ≠ ⊤} :=
  rfl

/-- Membership characterization for `PaperLib.MetricModular.modularSetStar`. -/
@[grind =]
lemma mem_modularSetStar_iff {w : ℝ → X → X → ℝ≥0∞} {x₀ x : X} :
    x ∈ modularSetStar w x₀ ↔ ∃ lam > 0, w lam x x₀ ≠ ⊤ :=
  Iff.rfl

/-- Every center point belongs to its own modular set $X_w(x_0)$. -/
lemma IsMetricModular.self_mem_modularSet (hw : IsMetricModular w) (x₀ : X) :
    x₀ ∈ modularSet w x₀ := by
  rw [mem_modularSet_iff]
  refine tendsto_atTop_of_eventually_const (i₀ := 1) fun lam hlam ↦ ?_
  exact hw.self (lt_of_lt_of_le zero_lt_one hlam) x₀

/-- Every center point belongs to its own modular set $X_w^*(x_0)$. -/
lemma IsMetricModular.self_mem_modularSetStar (hw : IsMetricModular w) (x₀ : X) :
    x₀ ∈ modularSetStar w x₀ :=
  ⟨1, zero_lt_one, by simp [hw.self zero_lt_one x₀]⟩

/-- In general, $X_w(x_0) \subseteq X_w^*(x_0)$. -/
theorem modularSet_subset_modularSetStar (w : ℝ → X → X → ℝ≥0∞) (x₀ : X) :
    modularSet w x₀ ⊆ modularSetStar w x₀ := by
  intro x hx
  rw [mem_modularSet_iff] at hx
  have hev : ∀ᶠ lam : ℝ in atTop, w lam x x₀ < 1 := hx.eventually (gt_mem_nhds zero_lt_one)
  rcases eventually_atTop.mp hev with ⟨M, hM⟩
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), ?_⟩
  exact ne_top_of_lt (lt_trans (hM (max M 1) (le_max_left M 1)) ENNReal.one_lt_top)

/-- Symmetry of $X_w(x_0)$: $x \in X_w(y) \iff y \in X_w(x)$. -/
lemma IsMetricModular.mem_modularSet_comm (hw : IsMetricModular w) {x y : X} :
    x ∈ modularSet w y ↔ y ∈ modularSet w x := by
  simp only [mem_modularSet_iff]
  constructor <;> intro h <;> refine h.congr' ?_ <;>
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam <;>
    exact hw.symm hlam _ _

/-- Transitivity of $X_w(x_0)$: if $x \in X_w(z)$ and $z \in X_w(y)$, then $x \in X_w(y)$. -/
theorem IsMetricModular.mem_modularSet_trans (hw : IsMetricModular w) {x y z : X}
    (hxz : x ∈ modularSet w z) (hzy : z ∈ modularSet w y) : x ∈ modularSet w y := by
  rw [mem_modularSet_iff] at hxz hzy ⊢
  have h1 : Tendsto (fun lam : ℝ ↦ w (lam / 2) x z) atTop (𝓝 0) :=
    hxz.comp (tendsto_id.atTop_div_const zero_lt_two)
  have h2 : Tendsto (fun lam : ℝ ↦ w (lam / 2) z y) atTop (𝓝 0) :=
    hzy.comp (tendsto_id.atTop_div_const zero_lt_two)
  have hsum : Tendsto (fun lam : ℝ ↦ w (lam / 2) x z + w (lam / 2) z y) atTop (𝓝 (0 + 0)) :=
    h1.add h2
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hhalf : 0 < lam / 2 := half_pos hlam
  simpa [add_halves] using hw.triangle' hhalf hhalf x y z

/-- Equivalence characterization for $X_w$: $x \in X_w(y) \iff X_w(x) = X_w(y)$. -/
theorem IsMetricModular.modularSet_eq_iff (hw : IsMetricModular w) {x y : X} :
    x ∈ modularSet w y ↔ modularSet w x = modularSet w y := by
  constructor
  · intro hxy
    ext z
    exact ⟨fun hzx ↦ hw.mem_modularSet_trans hzx hxy,
      fun hzy ↦ hw.mem_modularSet_trans hzy (hw.mem_modularSet_comm.mp hxy)⟩
  · intro heq
    rw [← heq]
    exact hw.self_mem_modularSet x

/-- Symmetry of $X_w^*(x_0)$: $x \in X_w^*(y) \iff y \in X_w^*(x)$. -/
lemma IsMetricModular.mem_modularSetStar_comm (hw : IsMetricModular w) {x y : X} :
    x ∈ modularSetStar w y ↔ y ∈ modularSetStar w x := by
  simp only [mem_modularSetStar_iff]
  constructor <;> rintro ⟨lam, hlam, hne⟩ <;> exact ⟨lam, hlam, by rwa [hw.symm hlam]⟩

/-- Transitivity of $X_w^*(x_0)$: if $x \in X_w^*(z)$ and $z \in X_w^*(y)$, then
$x \in X_w^*(y)$. -/
theorem IsMetricModular.mem_modularSetStar_trans (hw : IsMetricModular w) {x y z : X}
    (hxz : x ∈ modularSetStar w z) (hzy : z ∈ modularSetStar w y) :
    x ∈ modularSetStar w y := by
  rcases hxz with ⟨lam, hlam, hne1⟩
  rcases hzy with ⟨mu, hmu, hne2⟩
  refine ⟨lam + mu, add_pos hlam hmu, ?_⟩
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) (hw.triangle' hlam hmu x y z)

/-- Equivalence characterization for $X_w^*$: $x \in X_w^*(y) \iff X_w^*(x) = X_w^*(y)$. -/
theorem IsMetricModular.modularSetStar_eq_iff (hw : IsMetricModular w) {x y : X} :
    x ∈ modularSetStar w y ↔ modularSetStar w x = modularSetStar w y := by
  constructor
  · intro hxy
    ext z
    exact ⟨fun hzx ↦ hw.mem_modularSetStar_trans hzx hxy,
      fun hzy ↦ hw.mem_modularSetStar_trans hzy (hw.mem_modularSetStar_comm.mp hxy)⟩
  · intro heq
    rw [← heq]
    exact hw.self_mem_modularSetStar x

/-- Any two points in the same modular set $X_w^*(x_0)$ have finite modular value for some
$\lambda > 0$. -/
lemma IsMetricModular.exists_ne_top_of_mem_modularSetStar (hw : IsMetricModular w) {x₀ x y : X}
    (hx : x ∈ modularSetStar w x₀) (hy : y ∈ modularSetStar w x₀) :
    ∃ lam > 0, w lam x y ≠ ⊤ :=
  hw.mem_modularSetStar_trans hx (hw.mem_modularSetStar_comm.mp hy)

/-- If $w$ is a convex modular, then $X_w(x_0) = X_w^*(x_0)$. -/
theorem IsConvexModular.modularSet_eq_modularSetStar (hw : IsConvexModular w) (x₀ : X) :
    modularSet w x₀ = modularSetStar w x₀ := by
  refine subset_antisymm (modularSet_subset_modularSetStar w x₀) fun x hx ↦ ?_
  rw [mem_modularSet_iff]
  exact hw.tendsto_atTop_of_ne_top hx

end ModularSets

/-! ### Modular Convergence, Cauchy Sequences, and Completeness -/

section Convergence

variable {X : Type*} {w : ℝ → X → X → ℝ≥0∞}

/-- A sequence $u : \mathbb{N} \to X$ is *$w$-convergent* to $x \in X$ if there exists $\lambda > 0$
such that $\lim_{n \to \infty} w_\lambda(u_n, x) = 0$. -/
@[expose] def ModularConvergesTo (w : ℝ → X → X → ℝ≥0∞) (u : ℕ → X) (x : X) : Prop :=
  ∃ lam > 0, Tendsto (fun n ↦ w lam (u n) x) atTop (𝓝 0)

/-- Definitional unfolding of `PaperLib.MetricModular.ModularConvergesTo`. -/
lemma modularConvergesTo_def (w : ℝ → X → X → ℝ≥0∞) (u : ℕ → X) (x : X) :
    ModularConvergesTo w u x = (∃ lam > 0, Tendsto (fun n ↦ w lam (u n) x) atTop (𝓝 0)) :=
  rfl

/-- Unfolding characterization of `PaperLib.MetricModular.ModularConvergesTo`. -/
@[grind =]
lemma modularConvergesTo_iff {w : ℝ → X → X → ℝ≥0∞} {u : ℕ → X} {x : X} :
    ModularConvergesTo w u x ↔ ∃ lam > 0, Tendsto (fun n ↦ w lam (u n) x) atTop (𝓝 0) :=
  Iff.rfl

/-- A sequence $u : \mathbb{N} \to X$ is *$w$-Cauchy* if there exists $\lambda > 0$ such that
$\lim_{m, n \to \infty} w_\lambda(u_m, u_n) = 0$. -/
@[expose] def IsModularCauchy (w : ℝ → X → X → ℝ≥0∞) (u : ℕ → X) : Prop :=
  ∃ lam > 0, Tendsto (fun p : ℕ × ℕ ↦ w lam (u p.1) (u p.2)) atTop (𝓝 0)

/-- Definitional unfolding of `PaperLib.MetricModular.IsModularCauchy`. -/
lemma isModularCauchy_def (w : ℝ → X → X → ℝ≥0∞) (u : ℕ → X) :
    IsModularCauchy w u =
      (∃ lam > 0, Tendsto (fun p : ℕ × ℕ ↦ w lam (u p.1) (u p.2)) atTop (𝓝 0)) :=
  rfl

/-- Unfolding characterization of `PaperLib.MetricModular.IsModularCauchy`. -/
@[grind =]
lemma isModularCauchy_iff {w : ℝ → X → X → ℝ≥0∞} {u : ℕ → X} :
    IsModularCauchy w u ↔
      ∃ lam > 0, Tendsto (fun p : ℕ × ℕ ↦ w lam (u p.1) (u p.2)) atTop (𝓝 0) :=
  Iff.rfl

/-- A subset $S \subseteq X$ is *$w$-complete* if for every sequence $u$ in $S$ and every
$\lambda > 0$ with $w_\lambda(u_m, u_n) \to 0$ as $m, n \to \infty$, there exists $x \in S$ with
$w_\lambda(u_n, x) \to 0$ as $n \to \infty$ (with the same $\lambda$). -/
@[expose] def IsModularCompleteOn (w : ℝ → X → X → ℝ≥0∞) (S : Set X) : Prop :=
  ∀ ⦃u : ℕ → X⦄, (∀ n, u n ∈ S) → ∀ ⦃lam : ℝ⦄, 0 < lam →
    Tendsto (fun p : ℕ × ℕ ↦ w lam (u p.1) (u p.2)) atTop (𝓝 0) →
      ∃ x ∈ S, Tendsto (fun n ↦ w lam (u n) x) atTop (𝓝 0)

/-- Definitional unfolding of `PaperLib.MetricModular.IsModularCompleteOn`. -/
lemma isModularCompleteOn_def (w : ℝ → X → X → ℝ≥0∞) (S : Set X) :
    IsModularCompleteOn w S =
      (∀ ⦃u : ℕ → X⦄, (∀ n, u n ∈ S) → ∀ ⦃lam : ℝ⦄, 0 < lam →
        Tendsto (fun p : ℕ × ℕ ↦ w lam (u p.1) (u p.2)) atTop (𝓝 0) →
          ∃ x ∈ S, Tendsto (fun n ↦ w lam (u n) x) atTop (𝓝 0)) :=
  rfl

/-- Unfolding characterization of `PaperLib.MetricModular.IsModularCompleteOn`. -/
@[grind =]
lemma isModularCompleteOn_iff {w : ℝ → X → X → ℝ≥0∞} {S : Set X} :
    IsModularCompleteOn w S ↔
      ∀ ⦃u : ℕ → X⦄, (∀ n, u n ∈ S) → ∀ ⦃lam : ℝ⦄, 0 < lam →
        Tendsto (fun p : ℕ × ℕ ↦ w lam (u p.1) (u p.2)) atTop (𝓝 0) →
          ∃ x ∈ S, Tendsto (fun n ↦ w lam (u n) x) atTop (𝓝 0) :=
  Iff.rfl

/-- Ambient space $w$-completeness: `IsModularCompleteOn w Set.univ`. -/
@[expose] def IsModularComplete (w : ℝ → X → X → ℝ≥0∞) : Prop :=
  IsModularCompleteOn w Set.univ

/-- Definitional unfolding of `PaperLib.MetricModular.IsModularComplete`. -/
lemma isModularComplete_def (w : ℝ → X → X → ℝ≥0∞) :
    IsModularComplete w = IsModularCompleteOn w Set.univ :=
  rfl

/-- Unfolding characterization of `PaperLib.MetricModular.IsModularComplete`. -/
@[grind =]
lemma isModularComplete_iff {w : ℝ → X → X → ℝ≥0∞} :
    IsModularComplete w ↔
      ∀ ⦃u : ℕ → X⦄ ⦃lam : ℝ⦄, 0 < lam →
        Tendsto (fun p : ℕ × ℕ ↦ w lam (u p.1) (u p.2)) atTop (𝓝 0) →
          ∃ x : X, Tendsto (fun n ↦ w lam (u n) x) atTop (𝓝 0) := by
  simp [IsModularComplete, isModularCompleteOn_iff]

/-- Every constant sequence is $w$-convergent to its constant value. -/
theorem IsMetricModular.modularConvergesTo_const (hw : IsMetricModular w) (c : X) :
    ModularConvergesTo w (fun _ ↦ c) c :=
  ⟨1, zero_lt_one, by simp [hw.self zero_lt_one c]⟩

/-- Every $w$-convergent sequence is $w$-Cauchy. -/
theorem IsMetricModular.isModularCauchy_of_modularConvergesTo (hw : IsMetricModular w)
    {u : ℕ → X} {x : X} (hu : ModularConvergesTo w u x) : IsModularCauchy w u := by
  rcases hu with ⟨lam, hlam, hconv⟩
  refine ⟨lam + lam, add_pos hlam hlam, ?_⟩
  have hfst : Tendsto (fun p : ℕ × ℕ ↦ p.1) atTop atTop :=
    tendsto_atTop.mpr fun N ↦ eventually_atTop.mpr ⟨(N, 0), fun _ hp ↦ hp.1⟩
  have hsnd : Tendsto (fun p : ℕ × ℕ ↦ p.2) atTop atTop :=
    tendsto_atTop.mpr fun N ↦ eventually_atTop.mpr ⟨(0, N), fun _ hp ↦ hp.2⟩
  have h1 : Tendsto (fun p : ℕ × ℕ ↦ w lam (u p.1) x) atTop (𝓝 0) := hconv.comp hfst
  have h2 : Tendsto (fun p : ℕ × ℕ ↦ w lam x (u p.2)) atTop (𝓝 0) :=
    (hconv.comp hsnd).congr (fun p ↦ hw.symm hlam (u p.2) x)
  have hsum : Tendsto (fun p : ℕ × ℕ ↦ w lam (u p.1) x + w lam x (u p.2)) atTop (𝓝 0) := by
    simpa using h1.add h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ zero_le)
    (Eventually.of_forall fun p ↦ hw.triangle' hlam hlam (u p.1) (u p.2) x)

/-- Uniqueness of modular limits when $w$ is strict. -/
theorem IsMetricModular.modularConvergesTo_unique_of_isStrict (hw : IsMetricModular w)
    (hs : IsStrictModular w) {u : ℕ → X} {x y : X}
    (hx : ModularConvergesTo w u x) (hy : ModularConvergesTo w u y) : x = y := by
  rcases hx with ⟨lam, hlam, htx⟩
  rcases hy with ⟨mu, hmu, hty⟩
  have htx' : Tendsto (fun n ↦ w lam x (u n)) atTop (𝓝 0) :=
    htx.congr (fun n ↦ hw.symm hlam (u n) x)
  have hsum : Tendsto (fun n ↦ w lam x (u n) + w mu (u n) y) atTop (𝓝 0) := by
    simpa using htx'.add hty
  have hle : ∀ n, w (lam + mu) x y ≤ w lam x (u n) + w mu (u n) y :=
    fun n ↦ hw.triangle' hlam hmu x y (u n)
  have hzero : w (lam + mu) x y = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hsum hle) zero_le
  exact hw.eq_of_eq_zero_of_isStrict hs (add_pos hlam hmu) hzero

/-- Modular sets $X_w^*(x_0)$ are closed under $w$-convergence. -/
theorem IsMetricModular.mem_modularSetStar_of_modularConvergesTo (hw : IsMetricModular w)
    {x₀ : X} {u : ℕ → X} {x : X} (hu : ∀ n, u n ∈ modularSetStar w x₀)
    (hconv : ModularConvergesTo w u x) : x ∈ modularSetStar w x₀ := by
  rcases hconv with ⟨lam, hlam, ht⟩
  rcases eventually_atTop.mp (ht.eventually (gt_mem_nhds zero_lt_one)) with ⟨N, hN⟩
  have hmem : x ∈ modularSetStar w (u N) := by
    refine ⟨lam, hlam, ?_⟩
    rw [hw.symm hlam]
    exact ne_top_of_lt (lt_trans (hN N le_rfl) ENNReal.one_lt_top)
  exact hw.mem_modularSetStar_trans hmem (hu N)

/-- If $X$ is $w$-complete, then every modular set $X_w^*(x_0)$ is $w$-complete. -/
theorem IsModularComplete.isModularCompleteOn_modularSetStar (hw : IsMetricModular w)
    (hc : IsModularComplete w) (x₀ : X) :
    IsModularCompleteOn w (modularSetStar w x₀) := by
  intro u hu lam hlam hcauchy
  rcases isModularComplete_iff.mp hc hlam hcauchy with ⟨x, hconv⟩
  exact ⟨x, hw.mem_modularSetStar_of_modularConvergesTo hu ⟨lam, hlam, hconv⟩, hconv⟩

end Convergence

/-! ### Canonical Modular Examples and Separation Witnesses on `ℝ` -/

section Witnesses

/-- The canonical convex strict modular $w_{\mathrm{div}}(\lambda, x, y) = |x - y| / \lambda$ on
$\mathbb{R}$. -/
@[expose] noncomputable def realDivModular (lam x y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (|x - y| / lam)

/-- Definitional unfolding of `PaperLib.MetricModular.realDivModular`. -/
lemma realDivModular_def (lam x y : ℝ) :
    realDivModular lam x y = ENNReal.ofReal (|x - y| / lam) :=
  rfl

/-- Evaluation lemma for `PaperLib.MetricModular.realDivModular`. -/
@[simp, grind =]
lemma realDivModular_apply (lam x y : ℝ) :
    realDivModular lam x y = ENNReal.ofReal (|x - y| / lam) :=
  rfl

/-- `realDivModular` is a convex metric modular on $\mathbb{R}$. -/
theorem isConvexModular_realDiv : IsConvexModular (realDivModular : ℝ → ℝ → ℝ → ℝ≥0∞) := by
  refine isConvexModular_of_axioms ?_ ?_ ?_
  · intro x y
    constructor
    · intro h
      have h0 := h zero_lt_one
      simp only [realDivModular_apply, div_one, ENNReal.ofReal_eq_zero] at h0
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
    · intro h lam hlam
      subst h
      simp [realDivModular_apply]
  · intro lam _ x y
    simp [realDivModular_apply, abs_sub_comm]
  · intro lam mu hlam hmu x y z
    have hsum : 0 < lam + mu := add_pos hlam hmu
    have hdiv : |x - y| / (lam + mu) ≤
        (lam / (lam + mu)) * (|x - z| / lam) + (mu / (lam + mu)) * (|z - y| / mu) := by
      have h1 : (lam / (lam + mu)) * (|x - z| / lam) = |x - z| / (lam + mu) := by
        field_simp [hlam.ne']
      have h2 : (mu / (lam + mu)) * (|z - y| / mu) = |z - y| / (lam + mu) := by
        field_simp [hmu.ne']
      rw [h1, h2, ← add_div]
      exact div_le_div_of_nonneg_right (abs_sub_le x z y) hsum.le
    calc
      realDivModular (lam + mu) x y = ENNReal.ofReal (|x - y| / (lam + mu)) := rfl
      _ ≤ ENNReal.ofReal ((lam / (lam + mu)) * (|x - z| / lam) +
            (mu / (lam + mu)) * (|z - y| / mu)) := ENNReal.ofReal_le_ofReal hdiv
      _ = ENNReal.ofReal (lam / (lam + mu)) * realDivModular lam x z +
            ENNReal.ofReal (mu / (lam + mu)) * realDivModular mu z y := by
        rw [ENNReal.ofReal_add (mul_nonneg (div_nonneg hlam.le hsum.le)
            (div_nonneg (abs_nonneg _) hlam.le))
          (mul_nonneg (div_nonneg hmu.le hsum.le) (div_nonneg (abs_nonneg _) hmu.le)),
          ENNReal.ofReal_mul (div_nonneg hlam.le hsum.le),
          ENNReal.ofReal_mul (div_nonneg hmu.le hsum.le)]
        rfl

/-- `realDivModular` is strict on $\mathbb{R}$. -/
theorem isStrictModular_realDiv : IsStrictModular (realDivModular : ℝ → ℝ → ℝ → ℝ≥0∞) := by
  intro lam hlam x y hne
  simp only [realDivModular_apply, ENNReal.ofReal_pos]
  exact div_pos (abs_sub_pos.mpr hne) hlam

/-- The constant-in-$\lambda$ distance modular $w_{\mathrm{dist}}(\lambda, x, y) = |x - y|$ on
$\mathbb{R}$. -/
@[expose] noncomputable def realDistModular (_lam x y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |x - y|

/-- Definitional unfolding of `PaperLib.MetricModular.realDistModular`. -/
lemma realDistModular_def (lam x y : ℝ) :
    realDistModular lam x y = ENNReal.ofReal |x - y| :=
  rfl

/-- Evaluation lemma for `PaperLib.MetricModular.realDistModular`. -/
@[simp, grind =]
lemma realDistModular_apply (lam x y : ℝ) :
    realDistModular lam x y = ENNReal.ofReal |x - y| :=
  rfl

/-- `realDistModular` is a strict metric modular on $\mathbb{R}$ that is not convex. -/
theorem isMetricModular_realDist : IsMetricModular (realDistModular : ℝ → ℝ → ℝ → ℝ≥0∞) := by
  refine ⟨fun x y ↦ ?_, fun _ _ x y ↦ ?_, fun _ _ _ _ x y z ↦ ?_⟩
  · constructor
    · intro h
      have h0 := h zero_lt_one
      simp only [realDistModular_apply, ENNReal.ofReal_eq_zero] at h0
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
    · intro h _ _
      subst h
      simp [realDistModular_apply]
  · simp [realDistModular_apply, abs_sub_comm]
  · calc
      realDistModular _ x y = ENNReal.ofReal |x - y| := rfl
      _ ≤ ENNReal.ofReal (|x - z| + |y - z|) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_sub_comm y z]
        exact abs_sub_le x z y
      _ = realDistModular _ x z + realDistModular _ y z :=
        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)

/-- `realDistModular` is strict on $\mathbb{R}$. -/
theorem isStrictModular_realDist : IsStrictModular (realDistModular : ℝ → ℝ → ℝ → ℝ≥0∞) := by
  intro lam _ x y hne
  simp [realDistModular_apply, abs_sub_pos.mpr hne]

/-- `realDistModular` is not convex on $\mathbb{R}$. -/
theorem not_isConvexModular_realDist : ¬ IsConvexModular (realDistModular : ℝ → ℝ → ℝ → ℝ≥0∞) := by
  intro hconv
  have htri := hconv.convex_triangle zero_lt_one zero_lt_one (0 : ℝ) 1 1
  simp only [realDistModular_apply] at htri
  norm_num at htri

/-- Threshold jump modular on $\mathbb{R}$: $0$ if $\lambda \ge |x - y|$ and $\infty$ if
$\lambda < |x - y|$. -/
@[expose] noncomputable def realThreshModular (lam x y : ℝ) : ℝ≥0∞ :=
  if |x - y| ≤ lam then 0 else ⊤

/-- Definitional unfolding of `PaperLib.MetricModular.realThreshModular`. -/
lemma realThreshModular_def (lam x y : ℝ) :
    realThreshModular lam x y = if |x - y| ≤ lam then 0 else ⊤ :=
  rfl

/-- Evaluation lemma for `PaperLib.MetricModular.realThreshModular`. -/
@[simp, grind =]
lemma realThreshModular_apply (lam x y : ℝ) :
    realThreshModular lam x y = if |x - y| ≤ lam then 0 else ⊤ :=
  rfl

/-- `realThreshModular` is a convex metric modular on $\mathbb{R}$ that is not strict. -/
theorem isConvexModular_realThresh : IsConvexModular (realThreshModular : ℝ → ℝ → ℝ → ℝ≥0∞) := by
  refine isConvexModular_of_axioms ?_ ?_ ?_
  · intro x y
    constructor
    · intro h
      have hle : |x - y| ≤ 0 := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        rw [zero_add]
        by_contra hlt
        push Not at hlt
        have h0 := h hε
        simp [realThreshModular_apply, hlt.not_ge] at h0
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
    · intro h lam hlam
      subst h
      simp [realThreshModular_apply, hlam.le]
  · intro lam _ x y
    simp [realThreshModular_apply, abs_sub_comm]
  · intro lam mu hlam hmu x y z
    by_cases hxy : |x - y| ≤ lam + mu
    · simp [realThreshModular_apply, hxy]
    · have htri : |x - y| ≤ |x - z| + |z - y| := abs_sub_le x z y
      have hnot : ¬ (|x - z| ≤ lam ∧ |z - y| ≤ mu) :=
        fun ⟨h1, h2⟩ ↦ hxy (htri.trans (add_le_add h1 h2))
      have hsum : 0 < lam + mu := add_pos hlam hmu
      rcases not_and_or.mp hnot with h1 | h2
      · have hpos : ENNReal.ofReal (lam / (lam + mu)) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (div_pos hlam hsum)).ne'
        simp [realThreshModular_apply, hxy, h1, ENNReal.mul_top hpos]
      · have hpos : ENNReal.ofReal (mu / (lam + mu)) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (div_pos hmu hsum)).ne'
        simp [realThreshModular_apply, hxy, h2, ENNReal.mul_top hpos]

/-- `realThreshModular` is not strict on $\mathbb{R}$. -/
theorem not_isStrictModular_realThresh :
    ¬ IsStrictModular (realThreshModular : ℝ → ℝ → ℝ → ℝ≥0∞) := by
  intro hs
  have hpos := hs.pos_of_ne (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) ≠ 1)
  norm_num [realThreshModular_apply] at hpos

end Witnesses

end PaperLib.MetricModular
