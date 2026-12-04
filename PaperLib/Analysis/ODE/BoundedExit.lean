module

public import PaperLib.Analysis.ODE.GlobalRay
public import PaperLib.Analysis.ODE.PeriodicPoincare

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Global Nonautonomous ODE Existence on Half-Lines via Radial Cutoffs and A Priori Bounds

This module develops global existence, uniqueness, and `C¹` regularity on shifted half-lines
`[t₀, ∞)` and compact intervals `[t₀, T]` for nonautonomous ordinary differential equations
`x'(t) = f(t, x(t))` in arbitrary real Banach spaces under local spatial Lipschitzness on closed
balls together with a priori trajectory bounds, using the `2`-Lipschitz radial projection retraction
onto closed balls:

1. **`2`-Lipschitz radial projection on arbitrary real normed spaces**: extending the Hilbert-space
   `1`-Lipschitz property `ODE.lipschitzWith_one_radialProj` from
   `PaperLib.Analysis.ODE.PeriodicPoincare`, we prove that `ODE.radialProj c R` (`0 ≤ R`)
   satisfies `‖radialProj c R x - radialProj c R y‖ ≤ 2 * ‖x - y‖`
   (`ODE.lipschitzWith_two_radialProj`) on **every** real normed space without any inner product
   structure, via a three-regime norm decomposition inside, across, and outside
   `Metric.closedBall c R`.
2. **Shifted half-line global ODE solutions on `[t₀, ∞)`**: we introduce
   `ODE.IsGlobalODESolutionFrom f t₀ x₀ x` for continuous curves `x : ℝ → E` satisfying `x t₀ = x₀`
   and `HasDerivWithinAt x (f t (x t)) (Set.Ici t₀) t` for all `t ≥ t₀`, together with its full
   restriction, interior `HasDerivAt`, Picard integral-equation, time-shift equivalence with
   `ODE.IsGlobalODESolutionIci`, and `ContDiffOn ℝ 1` upgrade API.
3. **Compact-interval and global half-line existence and uniqueness under a priori bounds**: on a
   real Banach space `E`, if `f : ℝ → E → E` is continuous in time for each fixed state and
   spatially Lipschitz on every `Metric.closedBall c r` (`r ≥ 0`) uniformly on compact time
   intervals, then:
   - any two solutions on `[t₀, T]` (or `[t₀, ∞)`) with the same initial state coincide
     (`ODE.eqOn_Icc_of_lipschitzOn_closedBall`,
     `ODE.eqOn_Ici_of_isGlobalODESolutionFrom_of_lipschitzOn_closedBall`);
   - an a priori closed-ball bound on `[t₀, τ]` for all intermediate horizons `τ ∈ [t₀, T]` implies
     existence and uniqueness of a solution on `[t₀, T]` staying in `closedBall c R`
     (`ODE.exists_isNonautODESolOn_Icc_of_apriori`), obtained by truncating `f` via
     `ODE.radialProj c (R + 1)` and ruling out first exit at
     `sInf {s ∈ [t₀, T] | R + 1 ≤ ‖x s - c‖}`;
   - a horizon-indexed family of compact-interval a priori bounds on `[t₀, T]` for every `T ≥ t₀`
     yields a global solution on `[t₀, ∞)` (`ODE.exists_isGlobalODESolutionFrom_of_apriori`), unique
     on `[t₀, ∞)` and literally unique (`∃!`) when clamped to `x₀` for `t < t₀`
     (`ODE.existsUnique_isGlobalODESolutionFrom_of_apriori`).
4. **Cubic dissipation and finite-time Riccati blowup examples**:
   - On any nontrivial complete real inner product space `E`, the cubic dissipative field
     `u ↦ -(‖u‖ ^ 2) • u` is Lipschitz with constant `3 * r ^ 2` on `closedBall 0 r`, fails to be
     globally Lipschitz on `E`, satisfies the dissipative energy bound `‖y s‖ ≤ ‖x₀‖` along every
     compact-interval solution, and hence admits a unique global solution on `[t₀, ∞)` for every
     `t₀ : ℝ` and `x₀ : E` (`ODE.exists_isGlobalODESolutionFrom_cubicDissipative`).
   - On `ℝ`, the autonomous quadratic Riccati field `u ↦ u ^ 2` satisfies all continuity and
     closed-ball Lipschitz hypotheses (`LipschitzOnWith (2 * r) _ (closedBall 0 r)`), yet lacks
     a priori bounds and admits **no** global solution on `[0, ∞)` from `x₀ = 1`
     (`ODE.not_exists_isGlobalODESolutionFrom_sq_one`).

## Main declarations

- `ODE.norm_radialProj_sub_radialProj_le`, `ODE.lipschitzWith_two_radialProj`,
  `ODE.continuous_radialProj_normed`: `2`-Lipschitz property and continuity of `ODE.radialProj` on
  arbitrary real normed spaces.
- `ODE.IsGlobalODESolutionFrom`, `ODE.isGlobalODESolutionFrom_def`,
  `ODE.isGlobalODESolutionFrom_iff`, `ODE.IsGlobalODESolutionFrom.continuousOn`,
  `ODE.IsGlobalODESolutionFrom.continuousOn_Icc`, `ODE.IsGlobalODESolutionFrom.apply_init`,
  `ODE.IsGlobalODESolutionFrom.isNonautODESolOn`,
  `ODE.IsGlobalODESolutionFrom.isNonautODESolOn_Icc`,
  `ODE.IsGlobalODESolutionFrom.hasDerivWithinAt`,
  `ODE.IsGlobalODESolutionFrom.hasDerivWithinAt_Ici`,
  `ODE.IsGlobalODESolutionFrom.hasDerivWithinAt_Icc`, `ODE.IsGlobalODESolutionFrom.hasDerivAt`,
  `ODE.IsGlobalODESolutionFrom.eq_add_intervalIntegral`,
  `ODE.isGlobalODESolutionFrom_of_eq_add_intervalIntegral`,
  `ODE.isGlobalODESolutionFrom_zero_iff`,
  `ODE.isGlobalODESolutionFrom_iff_isGlobalODESolutionIci_shift`,
  `ODE.IsGlobalODESolutionFrom.derivWithin_Ici_eq`,
  `ODE.IsGlobalODESolutionFrom.contDiffOn_one`: shifted half-line global solution predicate on
  `[t₀, ∞)` and its calculus, integral, shift, and `C¹` regularity API.
- `ODE.eqOn_Icc_of_lipschitzOn_closedBall`,
  `ODE.eqOn_Icc_of_isNonautODESolOn_of_lipschitzOn_closedBall`,
  `ODE.exists_isNonautODESolOn_Icc_of_apriori`: compact-interval `[t₀, T]` uniqueness and existence
  under closed-ball Lipschitzness and a priori trajectory bounds.
- `ODE.eqOn_Ici_of_isGlobalODESolutionFrom_of_lipschitzOn_closedBall`,
  `ODE.exists_isGlobalODESolutionFrom_of_apriori`,
  `ODE.existsUnique_isGlobalODESolutionFrom_of_apriori`: global half-line `[t₀, ∞)` uniqueness and
  existence via radial cutoffs and gluing across compact horizons.
- `ODE.lipschitzOnWith_cubicDissipative_closedBall`,
  `ODE.norm_le_init_of_isNonautODESolOn_cubicDissipative`,
  `ODE.exists_isGlobalODESolutionFrom_cubicDissipative`,
  `ODE.not_isGlobalODESolutionFrom_cubicDissipative_const_of_ne_zero`,
  `ODE.lipschitzOnWith_sq_closedBall`,
  `ODE.not_exists_isGlobalODESolutionFrom_sq_one`: global existence for the cubic dissipative
  vector field and finite-time blowup for the scalar Riccati equation.
-/

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped NNReal Topology InnerProductSpace

namespace ODE

/-! ## 1. `2`-Lipschitz Property of `ODE.radialProj` on Arbitrary Real Normed Spaces -/

section NormedRadialProjLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_radialProj_sub_radialProj_le_of_norm_le {c x y : E} {R : ℝ} (hR : 0 ≤ R)
    (hxy : ‖x - c‖ ≤ ‖y - c‖) :
    ‖radialProj c R x - radialProj c R y‖ ≤ 2 * ‖x - y‖ := by
  set u : E := x - c
  set v : E := y - c
  have huv_sub : u - v = x - y := sub_sub_sub_cancel_right x y c
  by_cases hv : ‖v‖ ≤ R
  · have hu : ‖u‖ ≤ R := hxy.trans hv
    have hx_mem : x ∈ closedBall c R := by simpa only [mem_closedBall, dist_eq_norm] using hu
    have hy_mem : y ∈ closedBall c R := by simpa only [mem_closedBall, dist_eq_norm] using hv
    rw [radialProj_eq_self hx_mem, radialProj_eq_self hy_mem]
    linarith [norm_nonneg (x - y)]
  · have hv_gt : R < ‖v‖ := lt_of_not_ge hv
    have hv_pos : 0 < ‖v‖ := lt_of_le_of_lt hR hv_gt
    have hy_eq : radialProj c R y = c + (R / ‖v‖) • v := radialProj_eq_of_lt hv_gt
    by_cases hu : ‖u‖ ≤ R
    · have hx_mem : x ∈ closedBall c R := by simpa only [mem_closedBall, dist_eq_norm] using hu
      rw [radialProj_eq_self hx_mem, hy_eq]
      have hdecomp : x - (c + (R / ‖v‖) • v) = (u - v) + ((‖v‖ - R) / ‖v‖) • v := by
        have h1 : (1 - R / ‖v‖) = (‖v‖ - R) / ‖v‖ := by field_simp [hv_pos.ne']
        rw [← h1, sub_smul, one_smul]
        dsimp only [u, v]
        abel
      have hnonneg : 0 ≤ (‖v‖ - R) / ‖v‖ := div_nonneg (sub_nonneg.mpr hv_gt.le) hv_pos.le
      have hterm2 : ‖((‖v‖ - R) / ‖v‖) • v‖ = ‖v‖ - R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg, div_mul_cancel₀ _ hv_pos.ne']
      have hdiff_le : ‖v‖ - R ≤ ‖u - v‖ := by
        have htri : ‖v‖ - ‖u‖ ≤ ‖v - u‖ := norm_sub_norm_le v u
        have hrev : ‖v - u‖ = ‖u - v‖ := norm_sub_rev v u
        linarith
      calc
        ‖x - (c + (R / ‖v‖) • v)‖ = ‖(u - v) + ((‖v‖ - R) / ‖v‖) • v‖ := by rw [hdecomp]
        _ ≤ ‖u - v‖ + ‖((‖v‖ - R) / ‖v‖) • v‖ := norm_add_le _ _
        _ = ‖u - v‖ + (‖v‖ - R) := by rw [hterm2]
        _ ≤ 2 * ‖u - v‖ := by linarith
        _ = 2 * ‖x - y‖ := by rw [huv_sub]
    · have hu_gt : R < ‖u‖ := lt_of_not_ge hu
      have hu_pos : 0 < ‖u‖ := lt_of_le_of_lt hR hu_gt
      have hx_eq : radialProj c R x = c + (R / ‖u‖) • u := radialProj_eq_of_lt hu_gt
      rw [hx_eq, hy_eq]
      have hdecomp :
          (c + (R / ‖u‖) • u) - (c + (R / ‖v‖) • v) =
            (R / ‖u‖) • (u - v) + (R * (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖)) • v := by
        have hscalar : R / ‖u‖ - R / ‖v‖ = R * (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) := by
          field_simp [hu_pos.ne', hv_pos.ne']
        rw [add_sub_add_left_eq_sub, ← hscalar]
        module
      have h1_nonneg : 0 ≤ R / ‖u‖ := div_nonneg hR hu_pos.le
      have h1_le : R / ‖u‖ ≤ 1 := (div_le_one hu_pos).mpr hu_gt.le
      have h2_nonneg : 0 ≤ R * (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) :=
        div_nonneg (mul_nonneg hR (sub_nonneg.mpr hxy)) (mul_pos hu_pos hv_pos).le
      have hterm1 : ‖(R / ‖u‖) • (u - v)‖ ≤ ‖u - v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1_nonneg]
        exact mul_le_of_le_one_left (norm_nonneg _) h1_le
      have hterm2 : ‖(R * (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖)) • v‖ ≤ ‖u - v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h2_nonneg]
        have hsimp : R * (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) * ‖v‖ = (R / ‖u‖) * (‖v‖ - ‖u‖) := by
          field_simp [hu_pos.ne', hv_pos.ne']
        rw [hsimp]
        have htri : ‖v‖ - ‖u‖ ≤ ‖u - v‖ := by
          have h1 : ‖v‖ - ‖u‖ ≤ ‖v - u‖ := norm_sub_norm_le v u
          rw [norm_sub_rev v u] at h1
          exact h1
        calc
          (R / ‖u‖) * (‖v‖ - ‖u‖) ≤ 1 * (‖v‖ - ‖u‖) :=
            mul_le_mul_of_nonneg_right h1_le (sub_nonneg.mpr hxy)
          _ = ‖v‖ - ‖u‖ := one_mul _
          _ ≤ ‖u - v‖ := htri
      calc
        ‖(c + (R / ‖u‖) • u) - (c + (R / ‖v‖) • v)‖
          = ‖(R / ‖u‖) • (u - v) + (R * (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖)) • v‖ := by rw [hdecomp]
        _ ≤ ‖(R / ‖u‖) • (u - v)‖ + ‖(R * (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖)) • v‖ := norm_add_le _ _
        _ ≤ ‖u - v‖ + ‖u - v‖ := add_le_add hterm1 hterm2
        _ = 2 * ‖x - y‖ := by rw [huv_sub]; ring

/-- On any real normed space `E`, the radial projection `ODE.radialProj c R` onto
`Metric.closedBall c R` (`0 ≤ R`) satisfies the global `2`-Lipschitz norm bound
`‖radialProj c R x - radialProj c R y‖ ≤ 2 * ‖x - y‖`. -/
public theorem norm_radialProj_sub_radialProj_le (c : E) {R : ℝ} (hR : 0 ≤ R) (x y : E) :
    ‖radialProj c R x - radialProj c R y‖ ≤ 2 * ‖x - y‖ := by
  rcases le_total ‖x - c‖ ‖y - c‖ with hxy | hyx
  · exact norm_radialProj_sub_radialProj_le_of_norm_le hR hxy
  · rw [norm_sub_rev, norm_sub_rev x y]
    exact norm_radialProj_sub_radialProj_le_of_norm_le hR hyx

/-- On any real normed space `E`, `ODE.radialProj c R` (`0 ≤ R`) is `2`-Lipschitz
(`LipschitzWith 2`) without requiring an inner product structure. -/
public theorem lipschitzWith_two_radialProj (c : E) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith 2 (radialProj c R) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [NNReal.coe_ofNat, dist_eq_norm] using norm_radialProj_sub_radialProj_le c hR x y

/-- Continuity of `ODE.radialProj c R` (`0 ≤ R`) on an arbitrary real normed space. -/
public theorem continuous_radialProj_normed (c : E) {R : ℝ} (hR : 0 ≤ R) :
    Continuous (radialProj c R) :=
  (lipschitzWith_two_radialProj c hR).continuous

end NormedRadialProjLipschitz

/-! ## 2. Shifted Half-Line Global ODE Solution Predicate `ODE.IsGlobalODESolutionFrom` -/

section GlobalFromDefs

private lemma Icc_mem_nhdsWithin_Ici_of_lt {a b t : ℝ} (ht : t < b) : Icc a b ∈ 𝓝[Ici a] t :=
  mem_of_superset (inter_mem_nhdsWithin (Ici a) (Iio_mem_nhds ht)) fun _ hs ↦ ⟨hs.1, hs.2.le⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` is a **global ODE solution on `[t₀, ∞)`** for the nonautonomous vector
field `f : ℝ → E → E` with initial condition `x t₀ = x₀` if `x` is continuous on `Set.Ici t₀`,
satisfies `x t₀ = x₀`, and has forward derivative `f t (x t)` within `Set.Ici t₀` at every
`t ∈ Set.Ici t₀`. -/
def IsGlobalODESolutionFrom (f : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (x : ℝ → E) : Prop :=
  ContinuousOn x (Ici t₀) ∧ x t₀ = x₀ ∧ ∀ t ∈ Ici t₀, HasDerivWithinAt x (f t (x t)) (Ici t₀) t

/-- Defining equality for `ODE.IsGlobalODESolutionFrom`. -/
theorem isGlobalODESolutionFrom_def (f : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (x : ℝ → E) :
    IsGlobalODESolutionFrom f t₀ x₀ x =
      (ContinuousOn x (Ici t₀) ∧ x t₀ = x₀ ∧
        ∀ t ∈ Ici t₀, HasDerivWithinAt x (f t (x t)) (Ici t₀) t) :=
  rfl

/-- Characterization of `ODE.IsGlobalODESolutionFrom` by continuity on `Set.Ici t₀`, initial value
at `t₀`, and within-ray differentiability on `Set.Ici t₀`. -/
@[grind =]
theorem isGlobalODESolutionFrom_iff {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {x : ℝ → E} :
    IsGlobalODESolutionFrom f t₀ x₀ x ↔
      ContinuousOn x (Ici t₀) ∧ x t₀ = x₀ ∧
        ∀ t ∈ Ici t₀, HasDerivWithinAt x (f t (x t)) (Ici t₀) t :=
  Iff.rfl

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {x : ℝ → E}

/-- A global ODE solution on `[t₀, ∞)` is continuous on `Set.Ici t₀`. -/
theorem IsGlobalODESolutionFrom.continuousOn (hx : IsGlobalODESolutionFrom f t₀ x₀ x) :
    ContinuousOn x (Ici t₀) :=
  hx.1

/-- A global ODE solution on `[t₀, ∞)` is continuous on every compact interval `[t₀, T]`. -/
theorem IsGlobalODESolutionFrom.continuousOn_Icc (hx : IsGlobalODESolutionFrom f t₀ x₀ x)
    (T : ℝ) : ContinuousOn x (Icc t₀ T) :=
  hx.1.mono Icc_subset_Ici_self

/-- A global ODE solution on `[t₀, ∞)` satisfies the initial condition `x t₀ = x₀`. -/
theorem IsGlobalODESolutionFrom.apply_init (hx : IsGlobalODESolutionFrom f t₀ x₀ x) :
    x t₀ = x₀ :=
  hx.2.1

/-- A global ODE solution on `[t₀, ∞)` has derivative `f t (x t)` within `Set.Ici t₀` at every
`t ∈ Set.Ici t₀`. -/
theorem IsGlobalODESolutionFrom.hasDerivWithinAt (hx : IsGlobalODESolutionFrom f t₀ x₀ x)
    {t : ℝ} (ht : t ∈ Ici t₀) : HasDerivWithinAt x (f t (x t)) (Ici t₀) t :=
  hx.2.2 t ht

/-- A global ODE solution on `[t₀, ∞)` is a nonautonomous ODE solution `ODE.IsNonautODESolOn` on
`Set.Ici t₀`. -/
theorem IsGlobalODESolutionFrom.isNonautODESolOn (hx : IsGlobalODESolutionFrom f t₀ x₀ x) :
    IsNonautODESolOn f x (Ici t₀) :=
  hx.2.2

/-- A global ODE solution on `[t₀, ∞)` restricts to an `ODE.IsNonautODESolOn` solution on every
compact interval `[t₀, T]`. -/
theorem IsGlobalODESolutionFrom.isNonautODESolOn_Icc (hx : IsGlobalODESolutionFrom f t₀ x₀ x)
    (T : ℝ) : IsNonautODESolOn f x (Icc t₀ T) :=
  hx.isNonautODESolOn.mono Icc_subset_Ici_self

/-- A global ODE solution on `[t₀, ∞)` has right derivative `f t (x t)` within `Set.Ici t` at every
`t ≥ t₀`. -/
theorem IsGlobalODESolutionFrom.hasDerivWithinAt_Ici (hx : IsGlobalODESolutionFrom f t₀ x₀ x)
    {t : ℝ} (ht : t ∈ Ici t₀) : HasDerivWithinAt x (f t (x t)) (Ici t) t :=
  (hx.hasDerivWithinAt ht).mono (Ici_subset_Ici.mpr ht)

/-- A global ODE solution on `[t₀, ∞)` has derivative `f t (x t)` within `[t₀, T]` at every
`t ∈ [t₀, T]`. -/
theorem IsGlobalODESolutionFrom.hasDerivWithinAt_Icc (hx : IsGlobalODESolutionFrom f t₀ x₀ x)
    (T : ℝ) {t : ℝ} (ht : t ∈ Icc t₀ T) : HasDerivWithinAt x (f t (x t)) (Icc t₀ T) t :=
  (hx.hasDerivWithinAt ht.1).mono Icc_subset_Ici_self

/-- At every interior time `t₀ < t`, a global ODE solution on `[t₀, ∞)` has two-sided derivative
`HasDerivAt x (f t (x t)) t`. -/
theorem IsGlobalODESolutionFrom.hasDerivAt (hx : IsGlobalODESolutionFrom f t₀ x₀ x)
    {t : ℝ} (ht : t₀ < t) : HasDerivAt x (f t (x t)) t :=
  (hx.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Anchoring `ODE.IsGlobalODESolutionFrom` at `t₀ = 0` coincides with
`ODE.IsGlobalODESolutionIci`. -/
@[simp]
theorem isGlobalODESolutionFrom_zero_iff {f : ℝ → E → E} {x₀ : E} {x : ℝ → E} :
    IsGlobalODESolutionFrom f 0 x₀ x ↔ IsGlobalODESolutionIci f x₀ x :=
  Iff.rfl

/-- **Time-shift equivalence** between `ODE.IsGlobalODESolutionFrom` on `[t₀, ∞)` and
`ODE.IsGlobalODESolutionIci` on `[0, ∞)`. -/
theorem isGlobalODESolutionFrom_iff_isGlobalODESolutionIci_shift {f : ℝ → E → E} {t₀ : ℝ}
    {x₀ : E} {x : ℝ → E} :
    IsGlobalODESolutionFrom f t₀ x₀ x ↔
      IsGlobalODESolutionIci (fun s u ↦ f (t₀ + s) u) x₀ (fun s ↦ x (t₀ + s)) := by
  rw [isGlobalODESolutionFrom_iff, isGlobalODESolutionIci_iff]
  constructor
  · rintro ⟨hx_cont, hx_init, hx_deriv⟩
    refine ⟨?_, by simpa using hx_init, fun s hs ↦ ?_⟩
    · exact hx_cont.comp (continuous_const.add continuous_id).continuousOn
        fun s hs ↦ by simpa only [mem_Ici, le_add_iff_nonneg_right] using hs
    · have hd_add : HasDerivWithinAt (fun r : ℝ ↦ t₀ + r) 1 (Ici 0) s :=
        ((hasDerivAt_id' s).const_add t₀).hasDerivWithinAt
      have hmaps : MapsTo (fun r : ℝ ↦ t₀ + r) (Ici 0) (Ici t₀) :=
        fun r hr ↦ by simpa only [mem_Ici, le_add_iff_nonneg_right] using hr
      simpa only [Function.comp_def, one_smul] using
        (hx_deriv (t₀ + s) (hmaps hs)).scomp s hd_add hmaps
  · rintro ⟨hy_cont, hy_init, hy_deriv⟩
    have hx_init : x t₀ = x₀ := by simpa using hy_init
    refine ⟨?_, hx_init, fun t ht ↦ ?_⟩
    · have hcomp := hy_cont.comp (continuous_id.sub continuous_const).continuousOn
        (fun t (ht : t ∈ Ici t₀) ↦ sub_nonneg.mpr ht)
      exact hcomp.congr fun t _ ↦ by simp
    · have hs : t - t₀ ∈ Ici (0 : ℝ) := sub_nonneg.mpr ht
      have hd_sub : HasDerivWithinAt (fun r : ℝ ↦ r - t₀) 1 (Ici t₀) t :=
        ((hasDerivAt_id' t).sub_const t₀).hasDerivWithinAt
      have hmaps : MapsTo (fun r : ℝ ↦ r - t₀) (Ici t₀) (Ici 0) :=
        fun r hr ↦ sub_nonneg.mpr hr
      have hcomp := (hy_deriv (t - t₀) hs).scomp t hd_sub hmaps
      have heq_f : f (t₀ + (t - t₀)) (x (t₀ + (t - t₀))) = f t (x t) := by
        rw [add_sub_cancel]
      simpa only [Function.comp_def, one_smul, add_sub_cancel, heq_f] using hcomp

/-- **Integral equation for a global ODE solution on `[t₀, ∞)`**: on a real Banach space `E`, if
`t ↦ f t (x t)` is continuous on `Set.Ici t₀`, then `x t = x₀ + ∫ s in t₀..t, f s (x s)` for all
`t ≥ t₀`. -/
theorem IsGlobalODESolutionFrom.eq_add_intervalIntegral [CompleteSpace E]
    (hx : IsGlobalODESolutionFrom f t₀ x₀ x) (hfx : ContinuousOn (fun t ↦ f t (x t)) (Ici t₀))
    {t : ℝ} (ht : t ∈ Ici t₀) :
    x t = x₀ + ∫ s in t₀..t, f s (x s) := by
  have hint : IntervalIntegrable (fun s ↦ f s (x s)) volume t₀ t :=
    (hfx.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hftc : ∫ s in t₀..t, f s (x s) = x t - x t₀ :=
    integral_eq_sub_of_hasDeriv_right (by rw [uIcc_of_le ht]; exact hx.continuousOn_Icc t)
      (fun s hs ↦ by
        rw [min_eq_left ht] at hs
        exact (hx.hasDerivAt hs.1).hasDerivWithinAt) hint
  rw [hftc, hx.apply_init, add_sub_cancel]

/-- **Converse integral characterization on `[t₀, ∞)`**: on a real Banach space `E`, a continuous
curve `x` on `Set.Ici t₀` with continuous `t ↦ f t (x t)` on `Set.Ici t₀` satisfying
`x t = x₀ + ∫ s in t₀..t, f s (x s)` for all `t ≥ t₀` is a global ODE solution on `[t₀, ∞)`. -/
theorem isGlobalODESolutionFrom_of_eq_add_intervalIntegral [CompleteSpace E]
    (hx : ContinuousOn x (Ici t₀)) (hfx : ContinuousOn (fun t ↦ f t (x t)) (Ici t₀))
    (hint_eq : ∀ t ∈ Ici t₀, x t = x₀ + ∫ s in t₀..t, f s (x s)) :
    IsGlobalODESolutionFrom f t₀ x₀ x := by
  refine ⟨hx, by simpa using hint_eq t₀ le_rfl, fun t ht ↦ ?_⟩
  let T : ℝ := t + 1
  have ht_mem : t ∈ Icc t₀ T := ⟨ht, by linarith⟩
  have : Fact (t ∈ Icc t₀ T) := ⟨ht_mem⟩
  have hprim : HasDerivWithinAt (fun τ ↦ x₀ + ∫ s in t₀..τ, f s (x s))
      (f t (x t)) (Icc t₀ T) t := by
    apply HasDerivWithinAt.const_add
    refine integral_hasDerivWithinAt_right
      ((hfx.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable)
      ((hfx.mono Icc_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      ((hfx.mono Icc_subset_Ici_self) t ht_mem)
  exact (hprim.congr (fun s hs ↦ hint_eq s hs.1) (hint_eq t ht)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsWithin_Ici_of_lt (by linarith))

/-- Pointwise evaluation of `derivWithin x (Ici t₀) t` along a global ODE solution on `[t₀, ∞)`. -/
theorem IsGlobalODESolutionFrom.derivWithin_Ici_eq (hx : IsGlobalODESolutionFrom f t₀ x₀ x)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    derivWithin x (Ici t₀) t = f t (x t) :=
  (hx.hasDerivWithinAt ht).derivWithin (uniqueDiffOn_Ici t₀ t ht)

/-- **`C¹` regularity on `[t₀, ∞)`**: if `x` is a global ODE solution on `[t₀, ∞)` and
`t ↦ f t (x t)` is continuous on `Set.Ici t₀`, then `ContDiffOn ℝ 1 x (Ici t₀)`. -/
theorem IsGlobalODESolutionFrom.contDiffOn_one (hx : IsGlobalODESolutionFrom f t₀ x₀ x)
    (hfx : ContinuousOn (fun t ↦ f t (x t)) (Ici t₀)) :
    ContDiffOn ℝ 1 x (Ici t₀) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici t₀)]
  refine ⟨fun t ht ↦ (hx.hasDerivWithinAt ht).differentiableWithinAt, ?_⟩
  exact hfx.congr fun t ht ↦ hx.derivWithin_Ici_eq ht

end GlobalFromDefs

/-! ## 3. Compact-Interval & Half-Line Well-Posedness via Radial Cutoffs and A Priori Bounds -/

section BoundedExitWellPosedness

section UniquenessNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Uniqueness on `[t₀, T]` under local Lipschitzness on closed balls**: if `f` is uniformly
Lipschitz in space on every `closedBall c r` (`r ≥ 0`) across `t ∈ [t₀, T]`, and `x, y : ℝ → E` are
continuous on `[t₀, T]`, agree at `t₀`, and solve `HasDerivAt _ (f t (_ t)) t` on `(t₀, T)`, then
`EqOn x y (Icc t₀ T)`. -/
theorem eqOn_Icc_of_lipschitzOn_closedBall {f : ℝ → E → E} {t₀ T : ℝ} (c : E)
    (hf_lip : ∀ r ≥ 0, ∃ K : ℝ≥0, ∀ t ∈ Icc t₀ T, LipschitzOnWith K (f t) (closedBall c r))
    {x y : ℝ → E} (hx_cont : ContinuousOn x (Icc t₀ T)) (hy_cont : ContinuousOn y (Icc t₀ T))
    (hinit : x t₀ = y t₀) (hx_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt x (f t (x t)) t)
    (hy_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt y (f t (y t)) t) :
    EqOn x y (Icc t₀ T) := by
  obtain ⟨Rx, hRx⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hx_cont.sub continuousOn_const)
  obtain ⟨Ry, hRy⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hy_cont.sub continuousOn_const)
  set r : ℝ := max (max Rx Ry) 0
  have hr : 0 ≤ r := le_max_right _ _
  obtain ⟨K, hK⟩ := hf_lip r hr
  have hx_ball : ∀ t ∈ Icc t₀ T, x t ∈ closedBall c r := fun t ht ↦ by
    rw [mem_closedBall, dist_eq_norm]
    exact (hRx t ht).trans ((le_max_left Rx Ry).trans (le_max_left _ _))
  have hy_ball : ∀ t ∈ Icc t₀ T, y t ∈ closedBall c r := fun t ht ↦ by
    rw [mem_closedBall, dist_eq_norm]
    exact (hRy t ht).trans ((le_max_right Rx Ry).trans (le_max_left _ _))
  intro t ht
  have hgr := norm_sol_sub_le_of_perturbed (v₁ := f) (v₂ := f) (s := fun _ ↦ closedBall c r)
    (a := t₀) (b := T) (L := K) (δ := 0) hx_cont hx_deriv
    (fun s hs ↦ hx_ball s (Ioo_subset_Icc_self hs)) hy_cont hy_deriv
    (fun s hs ↦ hy_ball s (Ioo_subset_Icc_self hs))
    (fun s hs u hu w hw ↦ (hK s (Ioo_subset_Icc_self hs)).norm_sub_le hu hw)
    (fun _ _ ↦ by simp) t ht
  rw [hinit, sub_self, norm_zero, gronwallBound_ε0_δ0] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

/-- **Uniqueness on `[t₀, T]` for `ODE.IsNonautODESolOn` solutions under local Lipschitzness on
closed balls**: if `f` is uniformly Lipschitz in space on every `closedBall c r` (`r ≥ 0`) across
`t ∈ [t₀, T]`, and `x, y : ℝ → E` are `ODE.IsNonautODESolOn` solutions of `f` on `[t₀, T]` agreeing
at `t₀`, then `EqOn x y (Icc t₀ T)`. -/
theorem eqOn_Icc_of_isNonautODESolOn_of_lipschitzOn_closedBall {f : ℝ → E → E} {t₀ T : ℝ} (c : E)
    (hf_lip : ∀ r ≥ 0, ∃ K : ℝ≥0, ∀ t ∈ Icc t₀ T, LipschitzOnWith K (f t) (closedBall c r))
    {x y : ℝ → E} (hx : IsNonautODESolOn f x (Icc t₀ T)) (hy : IsNonautODESolOn f y (Icc t₀ T))
    (hinit : x t₀ = y t₀) :
    EqOn x y (Icc t₀ T) :=
  eqOn_Icc_of_lipschitzOn_closedBall c hf_lip hx.continuousOn hy.continuousOn hinit
    (fun t ht ↦ hx.hasDerivAt_of_mem_interior (by rwa [interior_Icc]))
    (fun t ht ↦ hy.hasDerivAt_of_mem_interior (by rwa [interior_Icc]))

/-- **Global forward uniqueness on `[t₀, ∞)`** under local Lipschitzness on closed balls across
compact subintervals. -/
theorem eqOn_Ici_of_isGlobalODESolutionFrom_of_lipschitzOn_closedBall {f : ℝ → E → E} {t₀ : ℝ}
    {x₀ : E} (c : E)
    (hf_lip : ∀ T ≥ t₀, ∀ r ≥ 0, ∃ K : ℝ≥0, ∀ t ∈ Icc t₀ T,
      LipschitzOnWith K (f t) (closedBall c r))
    {x y : ℝ → E} (hx : IsGlobalODESolutionFrom f t₀ x₀ x)
    (hy : IsGlobalODESolutionFrom f t₀ x₀ y) :
    EqOn x y (Ici t₀) := fun t ht ↦
  eqOn_Icc_of_isNonautODESolOn_of_lipschitzOn_closedBall c (hf_lip t ht)
    (hx.isNonautODESolOn_Icc t) (hy.isNonautODESolOn_Icc t)
    (hx.apply_init.trans hy.apply_init.symm) ⟨ht, le_rfl⟩

end UniquenessNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Compact-interval existence and uniqueness under local closed-ball Lipschitzness and a priori
trajectory bounds**: let `E` be a real Banach space, `t₀ ≤ T`, and `c x₀ : E`. Suppose:
1. `f` is continuous in `t ∈ [t₀, T]` for each fixed state `u : E`,
2. for every `r ≥ 0`, `f t` is uniformly `K`-Lipschitz on `closedBall c r` across `t ∈ [t₀, T]`,
3. there exists `R ≥ 0` such that every nonautonomous solution `y` of `y' = f t (y t)` on any
   subinterval `[t₀, τ]` (`τ ∈ [t₀, T]`) starting at `y t₀ = x₀` remains in `closedBall c R` on
   `[t₀, τ]`.

Then there exists a solution `x` of `ODE.IsNonautODESolOn f x (Icc t₀ T)` with `x t₀ = x₀`, and
every continuous curve `y` on `[t₀, T]` with `y t₀ = x₀` solving `HasDerivAt y (f t (y t)) t` on
`(t₀, T)` agrees with `x` on `[t₀, T]`. -/
theorem exists_isNonautODESolOn_Icc_of_apriori {f : ℝ → E → E} {t₀ T : ℝ} (c x₀ : E)
    (hT : t₀ ≤ T)
    (hf_cont : ∀ u : E, ContinuousOn (fun t ↦ f t u) (Icc t₀ T))
    (hf_lip : ∀ r ≥ 0, ∃ K : ℝ≥0, ∀ t ∈ Icc t₀ T, LipschitzOnWith K (f t) (closedBall c r))
    (hapriori : ∃ R ≥ 0, ∀ τ ∈ Icc t₀ T, ∀ y : ℝ → E, y t₀ = x₀ →
      IsNonautODESolOn f y (Icc t₀ τ) → ∀ s ∈ Icc t₀ τ, y s ∈ closedBall c R) :
    ∃ x : ℝ → E, x t₀ = x₀ ∧ IsNonautODESolOn f x (Icc t₀ T) ∧
      ∀ y : ℝ → E, ContinuousOn y (Icc t₀ T) → y t₀ = x₀ →
        (∀ t ∈ Ioo t₀ T, HasDerivAt y (f t (y t)) t) → EqOn y x (Icc t₀ T) := by
  obtain ⟨R, hR, hbound⟩ := hapriori
  have hR1 : 0 ≤ R + 1 := by linarith
  obtain ⟨K, hK⟩ := hf_lip (R + 1) hR1
  let fR : ℝ → E → E := fun t u ↦ f t (radialProj c (R + 1) u)
  have hfR_cont : ∀ u : E, ContinuousOn (fun t ↦ fR t u) (Icc t₀ T) :=
    fun u ↦ hf_cont (radialProj c (R + 1) u)
  have hfR_lip : ∀ t ∈ Icc t₀ T, LipschitzWith (K * 2) (fR t) := fun t ht ↦
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      have h1 := (hK t ht).dist_le_mul (radialProj c (R + 1) u) (radialProj_mem_closedBall hR1 u)
        (radialProj c (R + 1) v) (radialProj_mem_closedBall hR1 v)
      have h2 := (lipschitzWith_two_radialProj c hR1).dist_le_mul u v
      push_cast
      calc
        dist (fR t u) (fR t v)
          ≤ (K : ℝ) * dist (radialProj c (R + 1) u) (radialProj c (R + 1) v) := h1
        _ ≤ (K : ℝ) * ((2 : ℝ≥0) * dist u v) := mul_le_mul_of_nonneg_left h2 K.2
        _ = (K : ℝ) * 2 * dist u v := by simp [mul_assoc]
  obtain ⟨x, hx_cont, hx_init, hx_dIcc, -, -, -⟩ :=
    existsUnique_sol_on_Icc_of_lipschitz hT hfR_cont hfR_lip x₀
  have hx₀_ball : x₀ ∈ closedBall c R := by
    have hconst_sol : IsNonautODESolOn f (fun _ ↦ x₀) (Icc t₀ t₀) := fun t ht ↦ by
      have hsingleton : Icc t₀ t₀ = {t₀} := Icc_self t₀
      have ht_eq : t = t₀ := by simpa only [hsingleton, mem_singleton_iff] using ht
      subst ht_eq
      rw [hsingleton, hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_self, nhdsWithin_empty]
      exact tendsto_bot
    exact hbound t₀ ⟨le_rfl, hT⟩ (fun _ ↦ x₀) rfl hconst_sol t₀ ⟨le_rfl, le_rfl⟩
  have hx₀_norm : ‖x₀ - c‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hx₀_ball
  have hx_in_R1 : ∀ s ∈ Icc t₀ T, x s ∈ closedBall c (R + 1) := by
    by_contra hnot
    push Not at hnot
    obtain ⟨s₁, hs₁_mem, hs₁_out⟩ := hnot
    have hs₁_gt : R + 1 < ‖x s₁ - c‖ := by
      rw [mem_closedBall, dist_eq_norm] at hs₁_out
      exact lt_of_not_ge hs₁_out
    let S : Set ℝ := {s ∈ Icc t₀ T | R + 1 ≤ ‖x s - c‖}
    have hS_closed : IsClosed S :=
      ((hx_cont.sub continuousOn_const).norm).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Ici
    have hS_ne : S.Nonempty := ⟨s₁, hs₁_mem, hs₁_gt.le⟩
    have hS_bdd : BddBelow S := ⟨t₀, fun _ hs ↦ hs.1.1⟩
    set τ : ℝ := sInf S
    have hτ_mem : τ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht₀_lt_τ : t₀ < τ := by
      refine lt_of_le_of_ne hτ_mem.1.1 fun heq ↦ ?_
      have hge : R + 1 ≤ ‖x t₀ - c‖ := heq ▸ hτ_mem.2
      rw [hx_init] at hge
      linarith
    have hle_left : ∀ s ∈ Ico t₀ τ, ‖x s - c‖ ≤ R + 1 := fun s hs ↦ by
      by_contra hgt
      push Not at hgt
      have hsS : s ∈ S := ⟨⟨hs.1, hs.2.le.trans hτ_mem.1.2⟩, hgt.le⟩
      exact (not_le_of_gt hs.2) (csInf_le hS_bdd hsS)
    have hτ_le : ‖x τ - c‖ ≤ R + 1 := by
      have hcont_l : ContinuousWithinAt (fun s ↦ ‖x s - c‖) (Ico t₀ τ) τ :=
        (((hx_cont.sub continuousOn_const).norm) τ hτ_mem.1).mono fun s hs ↦
          ⟨hs.1, hs.2.le.trans hτ_mem.1.2⟩
      have hne : (𝓝[Ico t₀ τ] τ).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT ht₀_lt_τ]; infer_instance
      exact le_of_tendsto hcont_l (eventually_nhdsWithin_of_forall hle_left)
    have hball_Icc_τ : ∀ s ∈ Icc t₀ τ, x s ∈ closedBall c (R + 1) := fun s hs ↦ by
      rw [mem_closedBall, dist_eq_norm]
      rcases hs.2.eq_or_lt with rfl | hlt
      · exact hτ_le
      · exact hle_left s ⟨hs.1, hlt⟩
    have hx_sol_τ : IsNonautODESolOn f x (Icc t₀ τ) := fun s hs ↦ by
      have hd := (hx_dIcc s ⟨hs.1, hs.2.trans hτ_mem.1.2⟩).mono
        (Icc_subset_Icc_right hτ_mem.1.2)
      have heq_f : fR s (x s) = f s (x s) := by
        dsimp only [fR]
        rw [radialProj_eq_self (hball_Icc_τ s hs)]
      rwa [heq_f] at hd
    have hτ_in_R : x τ ∈ closedBall c R :=
      hbound τ hτ_mem.1 x hx_init hx_sol_τ τ ⟨ht₀_lt_τ.le, le_rfl⟩
    have hτ_norm_R : ‖x τ - c‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hτ_in_R
    linarith [hτ_mem.2]
  have hx_sol : IsNonautODESolOn f x (Icc t₀ T) := fun s hs ↦ by
    have hd := hx_dIcc s hs
    have heq_f : fR s (x s) = f s (x s) := by
      dsimp only [fR]
      rw [radialProj_eq_self (hx_in_R1 s hs)]
    rwa [heq_f] at hd
  refine ⟨x, hx_init, hx_sol, fun y hy_cont hy_init hy_deriv ↦ ?_⟩
  exact eqOn_Icc_of_lipschitzOn_closedBall c hf_lip hy_cont hx_cont (hy_init.trans hx_init.symm)
    hy_deriv (fun t ht ↦ hx_sol.hasDerivAt_of_mem_interior (by rwa [interior_Icc]))

/-- **Global half-line existence on `[t₀, ∞)` under local closed-ball Lipschitzness and a priori
bounds on compact horizons**: let `E` be a real Banach space, `t₀ : ℝ`, and `c x₀ : E`. Suppose:
1. `f` is continuous in `t ∈ [t₀, ∞)` for each fixed state `u : E`,
2. for every `T ≥ t₀` and `r ≥ 0`, `f t` is uniformly `K`-Lipschitz on `closedBall c r` across
   `t ∈ [t₀, T]`,
3. for every horizon `T ≥ t₀`, there exists `R ≥ 0` such that every solution `y` of
   `y' = f t (y t)` on any `[t₀, τ]` (`τ ∈ [t₀, T]`) with `y t₀ = x₀` remains in `closedBall c R`.

Then there exists a global ODE solution `x` of `ODE.IsGlobalODESolutionFrom f t₀ x₀ x` on
`[t₀, ∞)`. -/
theorem exists_isGlobalODESolutionFrom_of_apriori {f : ℝ → E → E} {t₀ : ℝ} (c x₀ : E)
    (hf_cont : ∀ u : E, ContinuousOn (fun t ↦ f t u) (Ici t₀))
    (hf_lip : ∀ T ≥ t₀, ∀ r ≥ 0, ∃ K : ℝ≥0, ∀ t ∈ Icc t₀ T,
      LipschitzOnWith K (f t) (closedBall c r))
    (hapriori : ∀ T ≥ t₀, ∃ R ≥ 0, ∀ τ ∈ Icc t₀ T, ∀ y : ℝ → E, y t₀ = x₀ →
      IsNonautODESolOn f y (Icc t₀ τ) → ∀ s ∈ Icc t₀ τ, y s ∈ closedBall c R) :
    ∃ x : ℝ → E, IsGlobalODESolutionFrom f t₀ x₀ x := by
  classical
  let TN : ℕ → ℝ := fun N ↦ t₀ + ((N : ℝ) + 1)
  have hTN_ge : ∀ N : ℕ, t₀ ≤ TN N := fun N ↦ by
    dsimp only [TN]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hex_nat : ∀ N : ℕ, ∃ x : ℝ → E, x t₀ = x₀ ∧ IsNonautODESolOn f x (Icc t₀ (TN N)) :=
    fun N ↦ by
      obtain ⟨x, hx₀, hx_sol, -⟩ := exists_isNonautODESolOn_Icc_of_apriori c x₀ (hTN_ge N)
        (fun u ↦ (hf_cont u).mono Icc_subset_Ici_self) (hf_lip (TN N) (hTN_ge N))
        (hapriori (TN N) (hTN_ge N))
      exact ⟨x, hx₀, hx_sol⟩
  choose xN hxN_init hxN_sol using hex_nat
  have hagree : ∀ {M N : ℕ}, M ≤ N → EqOn (xN M) (xN N) (Icc t₀ (TN M)) := by
    intro M N hMN
    have hsub : Icc t₀ (TN M) ⊆ Icc t₀ (TN N) :=
      Icc_subset_Icc_right (by dsimp only [TN]; gcongr)
    exact eqOn_Icc_of_isNonautODESolOn_of_lipschitzOn_closedBall c
      (hf_lip (TN M) (hTN_ge M)) (hxN_sol M) ((hxN_sol N).mono hsub)
      ((hxN_init M).trans (hxN_init N).symm)
  let x : ℝ → E := fun t ↦ if t < t₀ then x₀ else xN ⌊t - t₀⌋₊ t
  have hx_eq : ∀ (N : ℕ) {t : ℝ}, t ∈ Icc t₀ (TN N) → x t = xN N t := fun N t ht ↦ by
    have hnot_lt : ¬ t < t₀ := not_lt.mpr ht.1
    dsimp only [x]
    rw [ite_eq_right_iff.mpr fun hlt ↦ (hnot_lt hlt).elim]
    set M : ℕ := ⌊t - t₀⌋₊
    have htM : t ∈ Icc t₀ (TN M) := by
      refine ⟨ht.1, ?_⟩
      have hlt : t - t₀ < (M : ℝ) + 1 := Nat.lt_floor_add_one (t - t₀)
      dsimp only [TN]
      linarith
    rcases le_total M N with hMN | hNM
    · exact hagree hMN htM
    · exact (hagree hNM ht).symm
  have hlt_TN : ∀ {t : ℝ}, t₀ ≤ t → t < TN ⌊t - t₀⌋₊ := fun {t} _ ↦ by
    have hlt : t - t₀ < (⌊t - t₀⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (t - t₀)
    dsimp only [TN]
    linarith
  refine ⟨x, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · set N : ℕ := ⌊t - t₀⌋₊
    have htlt : t < TN N := hlt_TN ht
    have ht_mem : t ∈ Icc t₀ (TN N) := ⟨ht, htlt.le⟩
    exact (((hxN_sol N).continuousOn t ht_mem).congr (fun s hs ↦ hx_eq N hs)
      (hx_eq N ht_mem)).mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici_of_lt htlt)
  · rw [hx_eq 0 ⟨le_rfl, hTN_ge 0⟩, hxN_init 0]
  · set N : ℕ := ⌊t - t₀⌋₊
    have htlt : t < TN N := hlt_TN ht
    have ht_mem : t ∈ Icc t₀ (TN N) := ⟨ht, htlt.le⟩
    have hxt : x t = xN N t := hx_eq N ht_mem
    rw [hxt]
    exact ((hxN_sol N t ht_mem).congr (fun s hs ↦ hx_eq N hs) hxt).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsWithin_Ici_of_lt htlt)

/-- **Literal `∃!` global half-line existence and uniqueness on `[t₀, ∞)`**: clamping trajectories
to `x₀` on `(-∞, t₀)` makes the global ODE solution of
`ODE.exists_isGlobalODESolutionFrom_of_apriori` literally unique as a total function `ℝ → E`. -/
theorem existsUnique_isGlobalODESolutionFrom_of_apriori {f : ℝ → E → E} {t₀ : ℝ} (c x₀ : E)
    (hf_cont : ∀ u : E, ContinuousOn (fun t ↦ f t u) (Ici t₀))
    (hf_lip : ∀ T ≥ t₀, ∀ r ≥ 0, ∃ K : ℝ≥0, ∀ t ∈ Icc t₀ T,
      LipschitzOnWith K (f t) (closedBall c r))
    (hapriori : ∀ T ≥ t₀, ∃ R ≥ 0, ∀ τ ∈ Icc t₀ T, ∀ y : ℝ → E, y t₀ = x₀ →
      IsNonautODESolOn f y (Icc t₀ τ) → ∀ s ∈ Icc t₀ τ, y s ∈ closedBall c R) :
    ∃! x : ℝ → E, IsGlobalODESolutionFrom f t₀ x₀ x ∧ ∀ t < t₀, x t = x₀ := by
  classical
  obtain ⟨x₀Sol, hx₀Sol⟩ := exists_isGlobalODESolutionFrom_of_apriori c x₀ hf_cont hf_lip hapriori
  let x : ℝ → E := fun t ↦ if t < t₀ then x₀ else x₀Sol t
  have hx_eqOn : EqOn x x₀Sol (Ici t₀) := fun t ht ↦ by
    dsimp only [x]
    exact ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr ht hlt).elim
  have hx_sol : IsGlobalODESolutionFrom f t₀ x₀ x := by
    refine ⟨hx₀Sol.continuousOn.congr hx_eqOn, ?_, fun t ht ↦ ?_⟩
    · rw [hx_eqOn (mem_Ici.mpr le_rfl), hx₀Sol.apply_init]
    · have hxt : x t = x₀Sol t := hx_eqOn ht
      rw [hxt]
      exact (hx₀Sol.hasDerivWithinAt ht).congr hx_eqOn hxt
  refine ⟨x, ⟨hx_sol, fun t ht ↦ ite_eq_left_iff.mpr fun hnot ↦ (hnot ht).elim⟩,
    fun y ⟨hy_sol, hy_clamp⟩ ↦ funext fun t ↦ ?_⟩
  rcases lt_or_ge t t₀ with ht | ht
  · rw [hy_clamp t ht]
    dsimp only [x]
    exact (ite_eq_left_iff.mpr fun hnot ↦ (hnot ht).elim).symm
  · exact eqOn_Ici_of_isGlobalODESolutionFrom_of_lipschitzOn_closedBall c hf_lip hy_sol hx_sol ht

end BoundedExitWellPosedness

/-! ## 4. Active `[Nontrivial]` Cubic Dissipation and Riccati Blowup Sharpness Witnesses -/

section Witnesses

section CubicDissipativeGlobal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On every closed ball `closedBall 0 r` (`0 ≤ r`), the cubic dissipative vector field
`u ↦ -(‖u‖ ^ 2) • u` is `(3 * r ^ 2)`-Lipschitz (`LipschitzOnWith (3 * r ^ 2).toNNReal`). -/
theorem lipschitzOnWith_cubicDissipative_closedBall {r : ℝ} (hr : 0 ≤ r) :
    LipschitzOnWith (3 * r ^ 2).toNNReal (fun u : E ↦ -(‖u‖ ^ 2) • u)
      (closedBall (0 : E) r) := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
  have hu_le : ‖u‖ ≤ r := by simpa only [mem_closedBall_zero_iff] using hu
  have hv_le : ‖v‖ ≤ r := by simpa only [mem_closedBall_zero_iff] using hv
  have hdecomp :
      -(‖u‖ ^ 2) • u - -(‖v‖ ^ 2) • v =
        -(‖u‖ ^ 2) • (u - v) - ((‖u‖ + ‖v‖) * (‖u‖ - ‖v‖)) • v := by
    rw [show (‖u‖ + ‖v‖) * (‖u‖ - ‖v‖) = ‖u‖ ^ 2 - ‖v‖ ^ 2 by ring, sub_smul, smul_sub]
    simp only [neg_smul]
    abel
  have hterm1 : ‖-(‖u‖ ^ 2) • (u - v)‖ ≤ r ^ 2 * ‖u - v‖ := by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (sq_nonneg ‖u‖)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg u]) (norm_nonneg _)
  have hterm2 : ‖((‖u‖ + ‖v‖) * (‖u‖ - ‖v‖)) • v‖ ≤ 2 * r ^ 2 * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have habs : |‖u‖ - ‖v‖| ≤ ‖u - v‖ := abs_norm_sub_norm_le u v
    calc
      (‖u‖ + ‖v‖) * |‖u‖ - ‖v‖| * ‖v‖
        ≤ (2 * r) * ‖u - v‖ * r := by
          have h1 : (‖u‖ + ‖v‖) * |‖u‖ - ‖v‖| ≤ (2 * r) * ‖u - v‖ :=
            mul_le_mul (by linarith) habs (abs_nonneg _) (by positivity)
          exact mul_le_mul h1 hv_le (norm_nonneg _) (by positivity)
      _ = 2 * r ^ 2 * ‖u - v‖ := by ring
  calc
    ‖-(‖u‖ ^ 2) • u - -(‖v‖ ^ 2) • v‖
      = ‖-(‖u‖ ^ 2) • (u - v) - ((‖u‖ + ‖v‖) * (‖u‖ - ‖v‖)) • v‖ := by rw [hdecomp]
    _ ≤ ‖-(‖u‖ ^ 2) • (u - v)‖ + ‖((‖u‖ + ‖v‖) * (‖u‖ - ‖v‖)) • v‖ := norm_sub_le _ _
    _ ≤ r ^ 2 * ‖u - v‖ + 2 * r ^ 2 * ‖u - v‖ := add_le_add hterm1 hterm2
    _ = 3 * r ^ 2 * ‖u - v‖ := by ring

/-- **Dissipative energy a priori bound** for `u ↦ -(‖u‖ ^ 2) • u`: along any solution `y` of
`y' = -(‖y‖ ^ 2) • y` on `[t₀, τ]`, `(d/ds) ‖y s‖ ^ 2 = -2 * ‖y s‖ ^ 4 ≤ 0`, hence
`‖y s‖ ≤ ‖y t₀‖` for every `s ∈ [t₀, τ]`. -/
theorem norm_le_init_of_isNonautODESolOn_cubicDissipative {t₀ τ : ℝ} {y : ℝ → E}
    (hy : IsNonautODESolOn (fun _ (u : E) ↦ -(‖u‖ ^ 2) • u) y (Icc t₀ τ))
    {s : ℝ} (hs : s ∈ Icc t₀ τ) :
    ‖y s‖ ≤ ‖y t₀‖ := by
  let g : ℝ → ℝ := fun t ↦ ‖y t‖ ^ 2
  have hg_cont : ContinuousOn g (Icc t₀ τ) := (hy.continuousOn.norm).pow 2
  have hg_deriv : ∀ t ∈ interior (Icc t₀ τ),
      HasDerivWithinAt g (-2 * ‖y t‖ ^ 4) (interior (Icc t₀ τ)) t := by
    intro t ht
    have hyd : HasDerivAt y (-(‖y t‖ ^ 2) • y t) t := hy.hasDerivAt_of_mem_interior ht
    have hin := hyd.inner ℝ hyd
    simp only [real_inner_self_eq_norm_sq] at hin
    have hval : ⟪y t, -(‖y t‖ ^ 2) • y t⟫_ℝ + ⟪-(‖y t‖ ^ 2) • y t, y t⟫_ℝ =
        -2 * ‖y t‖ ^ 4 := by
      rw [neg_smul, inner_neg_right, inner_neg_left, inner_smul_right, inner_smul_left,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      ring
    exact (hin.congr_deriv hval).hasDerivWithinAt
  have hg_nonpos : ∀ t ∈ interior (Icc t₀ τ), -2 * ‖y t‖ ^ 4 ≤ 0 := fun t _ ↦ by
    nlinarith [pow_nonneg (norm_nonneg (y t)) 4]
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ τ) hg_cont hg_deriv hg_nonpos
  have hsq : ‖y s‖ ^ 2 ≤ ‖y t₀‖ ^ 2 :=
    hanti ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1
  nlinarith [norm_nonneg (y s), norm_nonneg (y t₀)]

/-- **Active `[Nontrivial]` positive witness**: on any nontrivial complete real inner product space
`E`, the autonomous cubic dissipative field `f _ u = -(‖u‖ ^ 2) • u` is not globally `K`-Lipschitz
for any `K : ℝ≥0`, yet satisfies all hypotheses of
`ODE.existsUnique_isGlobalODESolutionFrom_of_apriori` and admits a unique global solution on
`[t₀, ∞)` staying in `closedBall 0 ‖x₀‖` for every `t₀ : ℝ` and `x₀ : E`. -/
theorem exists_isGlobalODESolutionFrom_cubicDissipative [CompleteSpace E] [Nontrivial E]
    (t₀ : ℝ) (x₀ : E) :
    (∀ K : ℝ≥0, ¬ LipschitzWith K (fun u : E ↦ -(‖u‖ ^ 2) • u)) ∧
    ∃ x : ℝ → E,
      IsGlobalODESolutionFrom (fun _ (u : E) ↦ -(‖u‖ ^ 2) • u) t₀ x₀ x ∧
      (∀ t ∈ Ici t₀, ‖x t‖ ≤ ‖x₀‖) ∧
      ∀ y : ℝ → E,
        IsGlobalODESolutionFrom (fun _ (u : E) ↦ -(‖u‖ ^ 2) • u) t₀ x₀ y → EqOn y x (Ici t₀) := by
  have hnot_lip : ∀ K : ℝ≥0, ¬ LipschitzWith K (fun u : E ↦ -(‖u‖ ^ 2) • u) := by
    intro K hlip
    obtain ⟨v, hv⟩ := NormedSpace.exists_lt_norm ℝ E (max (K : ℝ) 1)
    have hv_pos : 0 < ‖v‖ := (zero_lt_one.trans_le (le_max_right _ _)).trans hv
    have hK : (K : ℝ) < ‖v‖ ^ 2 := by nlinarith [le_max_left (K : ℝ) 1, le_max_right (K : ℝ) 1]
    have hd := hlip.dist_le_mul v 0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      smul_zero, dist_zero_right, neg_smul, norm_neg, norm_smul,
      Real.norm_of_nonneg (sq_nonneg ‖v‖)] at hd
    have hlt : (K : ℝ) * ‖v‖ < ‖v‖ ^ 3 := by
      calc
        (K : ℝ) * ‖v‖ < ‖v‖ ^ 2 * ‖v‖ := mul_lt_mul_of_pos_right hK hv_pos
        _ = ‖v‖ ^ 3 := by ring
    have hnorm3 : ‖v‖ ^ 2 * ‖v‖ = ‖v‖ ^ 3 := by ring
    linarith
  refine ⟨hnot_lip, ?_⟩
  have hf_lip : ∀ T ≥ t₀, ∀ r ≥ 0, ∃ K : ℝ≥0, ∀ t ∈ Icc t₀ T,
      LipschitzOnWith K (fun u : E ↦ -(‖u‖ ^ 2) • u) (closedBall (0 : E) r) :=
    fun _ _ r hr ↦ ⟨(3 * r ^ 2).toNNReal, fun _ _ ↦ lipschitzOnWith_cubicDissipative_closedBall hr⟩
  have hapriori : ∀ T ≥ t₀, ∃ R ≥ 0, ∀ τ ∈ Icc t₀ T, ∀ y : ℝ → E, y t₀ = x₀ →
      IsNonautODESolOn (fun _ (u : E) ↦ -(‖u‖ ^ 2) • u) y (Icc t₀ τ) →
        ∀ s ∈ Icc t₀ τ, y s ∈ closedBall (0 : E) R :=
    fun _ _ ↦ ⟨‖x₀‖, norm_nonneg x₀, fun _ _ y hy₀ hy s hs ↦ by
      rw [mem_closedBall_zero_iff, ← hy₀]
      exact norm_le_init_of_isNonautODESolOn_cubicDissipative hy hs⟩
  obtain ⟨x, hx⟩ := exists_isGlobalODESolutionFrom_of_apriori (f := fun _ (u : E) ↦ -(‖u‖ ^ 2) • u)
    (0 : E) x₀ (fun _ ↦ continuousOn_const) hf_lip hapriori
  refine ⟨x, hx, fun t ht ↦ ?_, fun y hy ↦ ?_⟩
  · have hle := norm_le_init_of_isNonautODESolOn_cubicDissipative (hx.isNonautODESolOn_Icc t)
      ⟨ht, le_rfl⟩
    rwa [hx.apply_init] at hle
  · exact eqOn_Ici_of_isGlobalODESolutionFrom_of_lipschitzOn_closedBall (0 : E) hf_lip hy hx

/-- **Nontrivial negative witness for `ODE.IsGlobalODESolutionFrom`**: on any nontrivial real inner
product space `E`, for any nonzero `x₀ ≠ 0`, the constant curve `fun _ ↦ x₀` is **not** a global
solution of `x' = -(‖x‖ ^ 2) • x` on `[t₀, ∞)`. -/
theorem not_isGlobalODESolutionFrom_cubicDissipative_const_of_ne_zero
    (t₀ : ℝ) {x₀ : E} (hx₀ : x₀ ≠ 0) :
    ¬ IsGlobalODESolutionFrom (fun _ (u : E) ↦ -(‖u‖ ^ 2) • u) t₀ x₀ (fun _ ↦ x₀) := by
  intro hsol
  have hd1 : HasDerivAt (fun _ : ℝ ↦ x₀) (-(‖x₀‖ ^ 2) • x₀) (t₀ + 1) :=
    hsol.hasDerivAt (by linarith)
  have hd0 : HasDerivAt (fun _ : ℝ ↦ x₀) 0 (t₀ + 1) := hasDerivAt_const (t₀ + 1) x₀
  have heq : -(‖x₀‖ ^ 2) • x₀ = 0 := hd1.unique hd0
  have hnorm : ‖-(‖x₀‖ ^ 2) • x₀‖ = 0 := by rw [heq, norm_zero]
  rw [neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg (sq_nonneg ‖x₀‖)] at hnorm
  have hpow : ‖x₀‖ ^ 3 = 0 := by
    calc
      ‖x₀‖ ^ 3 = ‖x₀‖ ^ 2 * ‖x₀‖ := by ring
      _ = 0 := hnorm
  exact hx₀ (norm_eq_zero.mp (eq_zero_of_pow_eq_zero hpow))

end CubicDissipativeGlobal

section RiccatiBlowupSharpness

/-- On `ℝ`, the quadratic vector field `u ↦ u ^ 2` is `(2 * r)`-Lipschitz on `closedBall 0 r` for
every `0 ≤ r`. -/
theorem lipschitzOnWith_sq_closedBall {r : ℝ} (hr : 0 ≤ r) :
    LipschitzOnWith (2 * r).toNNReal (fun u : ℝ ↦ u ^ 2) (closedBall (0 : ℝ) r) := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
  have hu_le : |u| ≤ r := by simpa only [mem_closedBall_zero_iff, Real.norm_eq_abs] using hu
  have hv_le : |v| ≤ r := by simpa only [mem_closedBall_zero_iff, Real.norm_eq_abs] using hv
  calc
    |u ^ 2 - v ^ 2| = |u + v| * |u - v| := by rw [← abs_mul]; ring_nf
    _ ≤ (|u| + |v|) * |u - v| := mul_le_mul_of_nonneg_right (abs_add_le u v) (abs_nonneg _)
    _ ≤ (2 * r) * |u - v| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

/-- **Finite-time Riccati blowup sharpness witness**: the autonomous scalar ODE `x'(t) = x(t) ^ 2`
satisfies time-continuity and uniform Lipschitzness on every `closedBall 0 r`, yet lacks a priori
bounds and admits **no** global solution `ODE.IsGlobalODESolutionFrom (fun _ u ↦ u ^ 2) 0 1 x` on
`[0, ∞)` starting at `x 0 = 1` (since uniqueness on `[0, 1 - ε]` forces `x(t) = (1 - t)⁻¹`,
contradicting boundedness of `x` on the compact interval `[0, 1]`). -/
theorem not_exists_isGlobalODESolutionFrom_sq_one :
    ¬ ∃ x : ℝ → ℝ, IsGlobalODESolutionFrom (fun _ u ↦ u ^ 2) 0 1 x := by
  rintro ⟨x, hx⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hx.continuousOn_Icc 1)
  set ε : ℝ := (max M 1 + 1)⁻¹
  have hden_gt_one : 1 < max M 1 + 1 := by linarith [le_max_right M 1]
  have hden_pos : 0 < max M 1 + 1 := zero_lt_one.trans hden_gt_one
  have hε_pos : 0 < ε := inv_pos.mpr hden_pos
  have hε_lt_one : ε < 1 := inv_lt_one_of_one_lt₀ hden_gt_one
  set T : ℝ := 1 - ε
  have hT_nonneg : 0 ≤ T := by dsimp only [T]; linarith
  have hT_le_one : T ≤ 1 := by dsimp only [T]; linarith
  let z : ℝ → ℝ := fun t ↦ (1 - t)⁻¹
  have hz_pos : ∀ t ∈ Icc 0 T, 0 < 1 - t := fun t ht ↦ by dsimp only [T] at ht; linarith [ht.2]
  have hz_deriv_all : ∀ t ∈ Icc 0 T, HasDerivAt z ((z t) ^ 2) t := fun t ht ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
    have hinv := hsub.inv (hz_pos t ht).ne'
    refine hinv.congr_deriv ?_
    dsimp only [z]
    rw [neg_neg, one_div, inv_pow]
  have hz_cont : ContinuousOn z (Icc 0 T) :=
    fun t ht ↦ (hz_deriv_all t ht).continuousAt.continuousWithinAt
  have heq : EqOn x z (Icc 0 T) :=
    eqOn_Icc_of_lipschitzOn_closedBall (0 : ℝ)
      (fun r hr ↦ ⟨(2 * r).toNNReal, fun _ _ ↦ lipschitzOnWith_sq_closedBall hr⟩)
      (hx.continuousOn_Icc T) hz_cont (by simp [hx.apply_init, z])
      (fun t ht ↦ hx.hasDerivAt ht.1) (fun t ht ↦ hz_deriv_all t (Ioo_subset_Icc_self ht))
  have hxT_eq : x T = max M 1 + 1 := by
    rw [heq ⟨hT_nonneg, le_rfl⟩]
    dsimp only [z, T, ε]
    rw [sub_sub_cancel, inv_inv]
  have hxT_bound : ‖x T‖ ≤ M := hM T ⟨hT_nonneg, hT_le_one⟩
  rw [hxT_eq, Real.norm_eq_abs, abs_of_pos hden_pos] at hxT_bound
  linarith [le_max_left M 1]

end RiccatiBlowupSharpness

end Witnesses

end ODE
