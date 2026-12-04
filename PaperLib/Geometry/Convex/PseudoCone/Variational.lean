module

public import PaperLib.Geometry.Convex.PseudoCone.GaussianCovolume
public import PaperLib.Geometry.Convex.PseudoCone.GaussianSurfaceFiniteness
public import PaperLib.Geometry.Convex.PseudoCone.GaussianSurfaceMeasure
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Aleksandrov-Type Variational Formulas for $C$-Pseudo-Cones under Gaussian Measure

This module develops the Aleksandrov-type variational lemma for cone Wulff shapes and the
variational derivatives of Gaussian covolume and Gaussian measure in a finite-dimensional real inner
product space $E$ of dimension $n = \dim_{\mathbb{R}} E$:

- **Linear Wulff perturbations and Lipschitz regularity**: `Convex.coneWulffPerturb` $[h + t f]$,
  uniform positive lower/upper bounds and $C$-determinedness on a neighborhood of $t = 0$
  (`Convex.exists_pos_bounds_coneWulffPerturb`), and uniform Lipschitz bounds in $t$ for
  $\varrho_{[h + t f]}(v)^{-1}$ and $\varrho_{[h + t f]}(v)$ across $v \in \Omega_C$.
- **Directional derivatives of radial functions**: unique minimizer characterization via the radial
  Gauss map (`Convex.radialGaussMapPC_unique_minimizer_coneWulffShape`) and derivatives at $t = 0$
  of $\varrho_{[h + t f]}(v)$, $\varrho_{[h + t f]}(v)^{-1}$, $\log \varrho_{[h + t f]}(v)$, and
  $\varrho_{[h + t f]}(v)^q$ at nonsingular radial directions $v \in \Omega_C \setminus \eta_{[h]}$.
- **Gaussian variational formulas**: derivatives at $t = 0$ of
  `Convex.gaussianCovolumeReal C (coneWulffPerturb C ω h f t)` and
  `(stdGaussian E).real (coneWulffPerturb C ω h f t)` expressed both as spherical integrals over
  $\Omega_C$ and as integrals against `Convex.gaussianSurfaceAreaMeasure` and
  `Convex.lpGaussianSurfaceAreaMeasure C 0` over $\Omega_{C^\circ}$.
- **Non-vacuity witness**: strict positivity of the variational derivative on `diagWulffFinTwo` in
  `EuclideanSpace ℝ (Fin 2)` (`Convex.hasDerivAt_gaussianCovolumeReal_diagWulffFinTwo_pos`).

## Main declarations

- `Convex.nontrivial_of_nonempty_sphere`.
- `Convex.coneWulffPerturb`, `Convex.coneWulffPerturb_def`, `Convex.mem_coneWulffPerturb_iff`,
  `Convex.coneWulffPerturb_zero`, `Convex.exists_pos_bounds_coneWulffPerturb`,
  `Convex.exists_lipschitz_inv_pseudoRadialFun_coneWulffPerturb`,
  `Convex.exists_lipschitz_pseudoRadialFun_coneWulffPerturb`.
- `Convex.hasDerivAt_pseudoRadialFun_coneWulffPerturb_of_unique`,
  `Convex.radialGaussMapPC_unique_minimizer_coneWulffShape`,
  `Convex.hasDerivAt_pseudoRadialFun_coneWulffPerturb`,
  `Convex.hasDerivAt_inv_pseudoRadialFun_coneWulffPerturb`,
  `Convex.hasDerivAt_log_pseudoRadialFun_coneWulffPerturb`,
  `Convex.hasDerivAt_rpow_pseudoRadialFun_coneWulffPerturb`.
- `Convex.hasDerivAt_gaussianCovolumeReal_coneWulffPerturb`,
  `Convex.hasDerivAt_gaussianCovolumeReal_coneWulffPerturb_eq_integral_gaussianSurfaceAreaMeasure`,
  `Convex.hasDerivAt_stdGaussian_real_coneWulffPerturb`.
- `Convex.hasDerivAt_gaussianCovolumeReal_diagWulffFinTwo_pos`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Module ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Convex

/-! ### Sphere nonemptiness and private analytic helpers -/

private lemma ne_zero_of_sphere {E : Type*} [NormedAddCommGroup E] (u : sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1

private lemma norm_sphere_one {E : Type*} [NormedAddCommGroup E] (u : sphere (0 : E) 1) :
    ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u

/-- Any ambient normed group admitting a nonempty subset of the unit sphere is `Nontrivial`. -/
theorem nontrivial_of_nonempty_sphere {E : Type*} [NormedAddCommGroup E]
    {ω : Set (sphere (0 : E) 1)} (hω : ω.Nonempty) : Nontrivial E :=
  let ⟨u, _⟩ := hω; ⟨⟨u.1, 0, ne_zero_of_sphere u⟩⟩

private lemma aemeasurable_comp_of_continuousOn {α β γ : Type*}
    [MeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    [TopologicalSpace γ] [MeasurableSpace γ] [BorelSpace γ] [Zero γ]
    {μ : Measure α} {φ : α → β} {f : β → γ} {S : Set β}
    (hf : ContinuousOn f S) (hS : MeasurableSet S)
    (hφ : AEMeasurable φ μ) (hmem : ∀ᵐ a ∂μ, φ a ∈ S) :
    AEMeasurable (f ∘ φ) μ := by
  classical
  have hind : Measurable (S.indicator f) := by
    change Measurable (fun x ↦ if hx : x ∈ S then S.domRestrict f ⟨x, hx⟩ else (0 : γ))
    exact Measurable.dite (continuousOn_iff_continuous_domRestrict.mp hf).measurable
      measurable_const hS
  refine (hind.comp_aemeasurable hφ).congr ?_
  filter_upwards [hmem] with a ha
  simp only [Function.comp_apply, Set.indicator_of_mem ha]

private lemma exists_rpow_mul_exp_bound (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ r : ℝ, 0 ≤ r → r ^ k * Real.exp (-r ^ 2 / 2) ≤ M := by
  refine ⟨max 1 ((2 : ℝ) ^ k * (k.factorial : ℝ)), by positivity, fun r hr ↦ ?_⟩
  rcases le_or_gt r 1 with hr1 | hr1
  · calc r ^ k * Real.exp (-r ^ 2 / 2) ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ hr hr1)
            (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])) (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
      _ ≤ max 1 ((2 : ℝ) ^ k * (k.factorial : ℝ)) := le_max_left _ _
  · have hpow_le : r ^ k ≤ r ^ (2 * k) :=
      two_mul k ▸ pow_le_pow_right₀ hr1.le (Nat.le_add_left k k)
    have hexp := Real.pow_div_factorial_le_exp (r ^ 2 / 2) (by positivity) k
    have hk_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hmul : (r ^ 2 / 2) ^ k ≤ (k.factorial : ℝ) * Real.exp (r ^ 2 / 2) := by
      rwa [div_le_iff₀ hk_pos, mul_comm] at hexp
    have hr2k : r ^ (2 * k) * Real.exp (-r ^ 2 / 2) ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) := by
      rw [show r ^ (2 * k) = (2 : ℝ) ^ k * (r ^ 2 / 2) ^ k by
        rw [← mul_pow, mul_div_cancel₀ _ two_ne_zero, ← pow_mul, mul_comm 2 k]]
      calc (2 : ℝ) ^ k * (r ^ 2 / 2) ^ k * Real.exp (-r ^ 2 / 2)
          = (2 : ℝ) ^ k * ((r ^ 2 / 2) ^ k * Real.exp (-r ^ 2 / 2)) := by ring
        _ ≤ (2 : ℝ) ^ k * (((k.factorial : ℝ) * Real.exp (r ^ 2 / 2)) *
              Real.exp (-r ^ 2 / 2)) := by gcongr
        _ = (2 : ℝ) ^ k * (k.factorial : ℝ) := by
            rw [mul_assoc, ← Real.exp_add, show r ^ 2 / 2 + -r ^ 2 / 2 = 0 by ring, Real.exp_zero,
              mul_one]
    exact ((mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le).trans hr2k).trans
      (le_max_right _ _)

private lemma integrableOn_Ioi_exp_mul_pow (k : ℕ) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-r ^ 2 / 2) * r ^ k) (Set.Ioi 0) volume := by
  obtain ⟨M, _, hM⟩ := exists_rpow_mul_exp_bound (k + 2)
  have h1 : IntegrableOn (fun r : ℝ ↦ Real.exp (-r ^ 2 / 2) * r ^ k) (Set.Ioc 0 1) volume :=
    ((by fun_prop : Continuous fun r : ℝ ↦
      Real.exp (-r ^ 2 / 2) * r ^ k).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun r : ℝ ↦ Real.exp (-r ^ 2 / 2) * r ^ k) (Set.Ioi 1) volume := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
      M).mono' (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r (hr : 1 < r) ↦ ?_)
    have hr0 : 0 < r := zero_lt_one.trans hr
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hr0.le _))]
    have hbound := hM r hr0.le
    rw [pow_add] at hbound
    calc Real.exp (-r ^ 2 / 2) * r ^ k
        = (r ^ k * r ^ 2 * Real.exp (-r ^ 2 / 2)) * (r ^ 2)⁻¹ := by
          field_simp [hr0.ne']
      _ ≤ M * (r ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hbound (inv_nonneg.mpr (sq_nonneg r))
      _ = M * r ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr0.le, Real.rpow_natCast]
  have hu : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 :=
    Set.Ioc_union_Ioi_eq_Ioi zero_le_one
  exact hu ▸ h1.union h2

/-! ### Aleksandrov-type variational lemma for cone Wulff shapes -/

section WulffPerturbation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **linear perturbation** $[h + t f]$ of `coneWulffShape C ω h`. -/
@[expose] def coneWulffPerturb (C : ProperCone ℝ E) (ω : Set (Metric.sphere (0 : E) 1))
    (h f : Metric.sphere (0 : E) 1 → ℝ) (t : ℝ) : Set E :=
  coneWulffShape C ω fun u ↦ h u + t * f u

theorem coneWulffPerturb_def (C : ProperCone ℝ E) (ω : Set (Metric.sphere (0 : E) 1))
    (h f : Metric.sphere (0 : E) 1 → ℝ) (t : ℝ) :
    coneWulffPerturb C ω h f t = coneWulffShape C ω (fun u ↦ h u + t * f u) := rfl

@[simp, grind =]
theorem mem_coneWulffPerturb_iff {C : ProperCone ℝ E} {ω : Set (Metric.sphere (0 : E) 1)}
    {h f : Metric.sphere (0 : E) 1 → ℝ} {t : ℝ} {x : E} :
    x ∈ coneWulffPerturb C ω h f t ↔ x ∈ C ∧ ∀ u ∈ ω, ⟪x, u.1⟫ ≤ -(h u + t * f u) :=
  mem_coneWulffShape

@[simp]
theorem coneWulffPerturb_zero (C : ProperCone ℝ E) (ω : Set (Metric.sphere (0 : E) 1))
    (h f : Metric.sphere (0 : E) 1 → ℝ) :
    coneWulffPerturb C ω h f 0 = coneWulffShape C ω h := by
  simp only [coneWulffPerturb_def, zero_mul, add_zero]

variable [FiniteDimensional ℝ E]

/-- Uniform positive lower/upper bounds and $C$-determinedness of `coneWulffPerturb C ω h f t`
for small `|t|`. -/
theorem exists_pos_bounds_coneWulffPerturb {C : ProperCone ℝ E} (hC : ∃ p ∈ C, p ≠ 0)
    {ω : Set (Metric.sphere (0 : E) 1)} (hω_cpt : IsCompact ω) (hω_ne : ω.Nonempty)
    (hω_sub : ω ⊆ omegaDualCone C) {h f : Metric.sphere (0 : E) 1 → ℝ}
    (hh_cont : ContinuousOn h ω) (hh_pos : ∀ u ∈ ω, 0 < h u) (hf_cont : ContinuousOn f ω) :
    ∃ δ > 0, ∃ r > 0, ∃ R : ℝ, r ≤ R ∧
      ∀ t : ℝ, |t| < δ →
        (∀ u ∈ ω, r ≤ h u + t * f u ∧ h u + t * f u ≤ R) ∧
          IsCPseudoCone C (coneWulffPerturb C ω h f t) ∧
          IsCDetermined C ω (coneWulffPerturb C ω h f t) := by
  obtain ⟨u₀, hu₀, hmin⟩ := hω_cpt.exists_isMinOn hω_ne hh_cont
  obtain ⟨u₁, _, hmax⟩ := hω_cpt.exists_isMaxOn hω_ne hh_cont
  obtain ⟨u₂, _, hmaxf⟩ := hω_cpt.exists_isMaxOn hω_ne hf_cont.abs
  set m₀ := h u₀; set M₀ := h u₁; set Mf := |f u₂|
  have hm₀ : 0 < m₀ := hh_pos u₀ hu₀
  have hm₀_le : m₀ ≤ M₀ := hmax hu₀
  set δ := m₀ / (2 * (Mf + 1))
  refine ⟨δ, div_pos hm₀ (by positivity), m₀ / 2, half_pos hm₀, M₀ + m₀ / 2,
    by linarith, fun t ht ↦ ?_⟩
  have hbd : ∀ u ∈ ω, m₀ / 2 ≤ h u + t * f u ∧ h u + t * f u ≤ M₀ + m₀ / 2 := fun u hu ↦ by
    have htf : |t * f u| ≤ m₀ / 2 := by
      rw [abs_mul]
      calc |t| * |f u| ≤ |t| * (Mf + 1) := mul_le_mul_of_nonneg_left
            ((hmaxf hu).trans (by linarith)) (abs_nonneg t)
        _ ≤ δ * (Mf + 1) := mul_le_mul_of_nonneg_right ht.le (by positivity)
        _ = m₀ / 2 := by dsimp [δ]; field_simp [(by positivity : (0 : ℝ) < Mf + 1).ne']
    have htf' := abs_le.mp htf
    have hmin_u : m₀ ≤ h u := hmin hu
    have hmax_u : h u ≤ M₀ := hmax hu
    exact ⟨by linarith [htf'.1], by linarith [htf'.2]⟩
  have hcont_t : ContinuousOn (fun u ↦ h u + t * f u) ω :=
    hh_cont.add (continuousOn_const.mul hf_cont)
  have hpos_t : ∀ u ∈ ω, 0 < h u + t * f u := fun u hu ↦ (half_pos hm₀).trans_le (hbd u hu).1
  exact ⟨hbd, isCPseudoCone_coneWulffShape hC hω_ne hω_cpt hω_sub hcont_t hpos_t,
    isCDetermined_coneWulffShape hC hω_ne hω_cpt hω_sub hcont_t hpos_t⟩

/-- Uniform Lipschitz bound in `t` for `(pseudoRadialFun (coneWulffPerturb C ω h f t) v.1)⁻¹`
across all `v ∈ omegaCone C`. -/
theorem exists_lipschitz_inv_pseudoRadialFun_coneWulffPerturb {C : ProperCone ℝ E}
    {ω : Set (Metric.sphere (0 : E) 1)} (hω_cpt : IsCompact ω) (hω_ne : ω.Nonempty)
    (hω_sub : ω ⊆ omegaDualCone C) {h f : Metric.sphere (0 : E) 1 → ℝ}
    (hh_cont : ContinuousOn h ω) (hh_pos : ∀ u ∈ ω, 0 < h u) (hf_cont : ContinuousOn f ω) :
    ∃ δ > 0, ∃ L : ℝ≥0, ∀ v ∈ omegaCone C,
      LipschitzOnWith L
        (fun t ↦ (pseudoRadialFun (coneWulffPerturb C ω h f t) v.1)⁻¹) (Metric.ball 0 δ) := by
  by_cases h_om : (omegaCone C).Nonempty
  · obtain ⟨v₁, hv₁⟩ := h_om
    obtain ⟨δ, hδ, r, hr, _, _, hbounds⟩ := exists_pos_bounds_coneWulffPerturb
      ⟨v₁.1, interior_subset hv₁, ne_zero_of_sphere v₁⟩ hω_cpt hω_ne hω_sub hh_cont hh_pos hf_cont
    obtain ⟨u₂, _, hmaxf⟩ := hω_cpt.exists_isMaxOn hω_ne hf_cont.abs
    set Mf := |f u₂|
    refine ⟨δ, hδ, ⟨Mf / r ^ 2, by positivity⟩,
      fun v hv ↦ LipschitzOnWith.of_dist_le_mul fun t ht s hs ↦ ?_⟩
    have hinv : ∀ τ ∈ Metric.ball (0 : ℝ) δ,
        IsLeast ((fun u : Metric.sphere (0 : E) 1 ↦ |⟪v.1, u.1⟫| / (h u + τ * f u)) '' ω)
          (pseudoRadialFun (coneWulffPerturb C ω h f τ) v.1)⁻¹ := fun τ hτ ↦
      isLeast_inv_pseudoRadialFun_coneWulffShape hω_ne hω_cpt hω_sub
        (hh_cont.add (continuousOn_const.mul hf_cont))
        (fun u hu ↦ hr.trans_le ((hbounds τ (mem_ball_zero_iff.mp hτ)).1 u hu).1) hv
    have hle_side : ∀ τ₁ ∈ Metric.ball (0 : ℝ) δ, ∀ τ₂ ∈ Metric.ball (0 : ℝ) δ,
        (pseudoRadialFun (coneWulffPerturb C ω h f τ₁) v.1)⁻¹ -
          (pseudoRadialFun (coneWulffPerturb C ω h f τ₂) v.1)⁻¹ ≤ (Mf / r ^ 2) * |τ₁ - τ₂| :=
      fun τ₁ hτ₁ τ₂ hτ₂ ↦ by
      obtain ⟨⟨u, hu, heq₂⟩, _⟩ := hinv τ₂ hτ₂
      have hle₁ := (hinv τ₁ hτ₁).2 ⟨u, hu, rfl⟩
      have hbd₁ := (hbounds τ₁ (mem_ball_zero_iff.mp hτ₁)).1 u hu
      have hbd₂ := (hbounds τ₂ (mem_ball_zero_iff.mp hτ₂)).1 u hu
      have hcs : |⟪v.1, u.1⟫| ≤ 1 := by
        simpa only [norm_sphere_one v, norm_sphere_one u, mul_one] using
          abs_real_inner_le_norm v.1 u.1
      have hdiff : |⟪v.1, u.1⟫| / (h u + τ₁ * f u) - |⟪v.1, u.1⟫| / (h u + τ₂ * f u) ≤
          (Mf / r ^ 2) * |τ₁ - τ₂| := by
        rw [div_sub_div _ _ (hr.trans_le hbd₁.1).ne' (hr.trans_le hbd₂.1).ne']
        have hnum : |⟪v.1, u.1⟫| * (h u + τ₂ * f u) - (h u + τ₁ * f u) * |⟪v.1, u.1⟫| ≤
            Mf * |τ₁ - τ₂| := by
          rw [show |⟪v.1, u.1⟫| * (h u + τ₂ * f u) - (h u + τ₁ * f u) * |⟪v.1, u.1⟫| =
              |⟪v.1, u.1⟫| * (τ₂ - τ₁) * f u by ring]
          calc _ ≤ |(|⟪v.1, u.1⟫| * (τ₂ - τ₁) * f u)| := le_abs_self _
            _ = |⟪v.1, u.1⟫| * (|τ₁ - τ₂| * |f u|) := by
                rw [abs_mul, abs_mul, abs_abs, abs_sub_comm, mul_assoc]
            _ ≤ 1 * (|τ₁ - τ₂| * Mf) := by gcongr; exact hmaxf hu
            _ = Mf * |τ₁ - τ₂| := by ring
        have hden : r ^ 2 ≤ (h u + τ₁ * f u) * (h u + τ₂ * f u) := by
          rw [sq]; exact mul_le_mul hbd₁.1 hbd₂.1 hr.le (hr.trans_le hbd₁.1).le
        rw [div_le_iff₀ (mul_pos (hr.trans_le hbd₁.1) (hr.trans_le hbd₂.1))]
        calc _ ≤ Mf * |τ₁ - τ₂| := hnum
          _ = (Mf / r ^ 2) * |τ₁ - τ₂| * r ^ 2 := by field_simp [(sq_pos_of_pos hr).ne']
          _ ≤ _ := by gcongr
      linarith
    have h1 := hle_side t ht s hs
    have h2 := hle_side s hs t ht; rw [abs_sub_comm] at h2
    rw [Real.dist_eq, Real.dist_eq, abs_le]
    change -(Mf / r ^ 2 * |t - s|) ≤ _ ∧ _ ≤ Mf / r ^ 2 * |t - s|
    exact ⟨by linarith, h1⟩
  · exact ⟨1, zero_lt_one, 0, fun v hv ↦ False.elim (h_om ⟨v, hv⟩)⟩

/-- Uniform Lipschitz bound in `t` for `pseudoRadialFun (coneWulffPerturb C ω h f t) v.1`
across all `v ∈ omegaCone C`. -/
theorem exists_lipschitz_pseudoRadialFun_coneWulffPerturb {C : ProperCone ℝ E}
    {ω : Set (Metric.sphere (0 : E) 1)} (hω_cpt : IsCompact ω) (hω_ne : ω.Nonempty)
    (hω_sub : ω ⊆ omegaDualCone C) {h f : Metric.sphere (0 : E) 1 → ℝ}
    (hh_cont : ContinuousOn h ω) (hh_pos : ∀ u ∈ ω, 0 < h u) (hf_cont : ContinuousOn f ω) :
    ∃ δ > 0, ∃ L : ℝ≥0, ∀ v ∈ omegaCone C,
      LipschitzOnWith L
        (fun t ↦ pseudoRadialFun (coneWulffPerturb C ω h f t) v.1) (Metric.ball 0 δ) := by
  by_cases h_om : (omegaCone C).Nonempty
  · obtain ⟨v₁, hv₁⟩ := h_om
    obtain ⟨δ₁, hδ₁, r, hr, R, _, hbounds⟩ := exists_pos_bounds_coneWulffPerturb
      ⟨v₁.1, interior_subset hv₁, ne_zero_of_sphere v₁⟩ hω_cpt hω_ne hω_sub hh_cont hh_pos hf_cont
    obtain ⟨δ₂, hδ₂, L₁, hLip₁⟩ := exists_lipschitz_inv_pseudoRadialFun_coneWulffPerturb
      hω_cpt hω_ne hω_sub hh_cont hh_pos hf_cont
    obtain ⟨a, ha, ha_bound⟩ :=
      exists_pos_mul_norm_le_neg_inner_of_isCompact_subset_omegaDualCone hω_cpt hω_sub
    have ⟨u₀, hu₀⟩ := hω_ne
    have hR : 0 < R := hr.trans_le (by
      have hb := (hbounds 0 (by simpa only [abs_zero] using hδ₁)).1 u₀ hu₀
      exact hb.1.trans hb.2)
    let M : ℝ≥0 := ⟨R / a, by positivity⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, M ^ 2 * L₁,
      fun v hv ↦ LipschitzOnWith.of_dist_le_mul fun t ht s hs ↦ ?_⟩
    have hρ_bound : ∀ τ ∈ Metric.ball (0 : ℝ) (min δ₁ δ₂),
        0 < pseudoRadialFun (coneWulffPerturb C ω h f τ) v.1 ∧
          pseudoRadialFun (coneWulffPerturb C ω h f τ) v.1 ≤ R / a := fun τ hτ ↦ by
      have hb := hbounds τ ((mem_ball_zero_iff.mp hτ).trans_le (min_le_left _ _))
      have hρ_pos := (exists_smul_eq_pseudoRadialFun hb.2.1.isPseudoCone
        (omegaCone_subset_omegaConeSet hb.2.1 hv)).1
      have hinv := inv_pseudoRadialFun_coneWulffShape hω_ne hω_cpt hω_sub
        (show ContinuousOn (fun u ↦ h u + τ * f u) ω from
          hh_cont.add (continuousOn_const.mul hf_cont))
        (fun u hu ↦ hr.trans_le (hb.1 u hu).1) hv
      rw [← coneWulffPerturb_def] at hinv
      have ha_le : a / R ≤ (pseudoRadialFun (coneWulffPerturb C ω h f τ) v.1)⁻¹ := by
        rw [hinv]; refine le_csInf (hω_ne.image _) ?_
        rintro _ ⟨u, hu, rfl⟩
        have h1 := ha_bound v.1 (interior_subset hv) u hu; rw [norm_sphere_one v, mul_one] at h1
        exact div_le_div₀ (by positivity) (h1.trans (neg_le_abs _)) (hr.trans_le (hb.1 u hu).1)
          (hb.1 u hu).2
      refine ⟨hρ_pos, ?_⟩
      rw [← inv_inv (pseudoRadialFun (coneWulffPerturb C ω h f τ) v.1), ← inv_div a R]
      exact inv_anti₀ (by positivity) ha_le
    obtain ⟨ht_pos, ht_le⟩ := hρ_bound t ht; obtain ⟨hs_pos, hs_le⟩ := hρ_bound s hs
    have hsub : pseudoRadialFun (coneWulffPerturb C ω h f t) v.1 -
        pseudoRadialFun (coneWulffPerturb C ω h f s) v.1 =
        pseudoRadialFun (coneWulffPerturb C ω h f t) v.1 *
          pseudoRadialFun (coneWulffPerturb C ω h f s) v.1 *
          ((pseudoRadialFun (coneWulffPerturb C ω h f s) v.1)⁻¹ -
            (pseudoRadialFun (coneWulffPerturb C ω h f t) v.1)⁻¹) := by
      field_simp [ht_pos.ne', hs_pos.ne']
    have hLip_ts := (hLip₁ v hv).dist_le_mul t
      (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp ht).trans_le (min_le_right _ _)))
      s (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hs).trans_le (min_le_right _ _)))
    rw [Real.dist_eq, Real.dist_eq] at hLip_ts
    rw [Real.dist_eq, hsub, abs_mul, abs_mul, abs_of_pos ht_pos, abs_of_pos hs_pos, abs_sub_comm]
    have hmul_le : pseudoRadialFun (coneWulffPerturb C ω h f t) v.1 *
        pseudoRadialFun (coneWulffPerturb C ω h f s) v.1 ≤ (M : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul ht_le hs_le hs_pos.le (by positivity)
    calc _ ≤ (M : ℝ) ^ 2 * ((L₁ : ℝ) * |t - s|) :=
          mul_le_mul hmul_le hLip_ts (abs_nonneg _) (by positivity)
      _ = ((M ^ 2 * L₁ : ℝ≥0) : ℝ) * |t - s| := by push_cast; ring
  · exact ⟨1, zero_lt_one, 0, fun v hv ↦ False.elim (h_om ⟨v, hv⟩)⟩

/-- **Directional derivative of $t \mapsto \varrho_{[h + t f]}(v)$ at $t = 0$** under a unique
minimizer `u₀ ∈ ω`. -/
theorem hasDerivAt_pseudoRadialFun_coneWulffPerturb_of_unique {C : ProperCone ℝ E}
    (hC : ∃ p ∈ C, p ≠ 0) {ω : Set (Metric.sphere (0 : E) 1)} (hω_cpt : IsCompact ω)
    (hω_ne : ω.Nonempty) (hω_sub : ω ⊆ omegaDualCone C) {h f : Metric.sphere (0 : E) 1 → ℝ}
    (hh_cont : ContinuousOn h ω) (hh_pos : ∀ u ∈ ω, 0 < h u) (hf_cont : ContinuousOn f ω)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) {u₀ : Metric.sphere (0 : E) 1}
    (hu₀ : u₀ ∈ ω)
    (hmin : |⟪v.1, u₀.1⟫| / h u₀ = (pseudoRadialFun (coneWulffShape C ω h) v.1)⁻¹)
    (huniq : ∀ u ∈ ω, |⟪v.1, u.1⟫| / h u = (pseudoRadialFun (coneWulffShape C ω h) v.1)⁻¹ →
      u = u₀) :
    HasDerivAt
      (fun t ↦ pseudoRadialFun (coneWulffPerturb C ω h f t) v.1)
      (pseudoRadialFun (coneWulffShape C ω h) v.1 * (f u₀ / h u₀)) 0 := by
  obtain ⟨δ₁, hδ₁, r, hr, _, _, hbounds⟩ :=
    exists_pos_bounds_coneWulffPerturb hC hω_cpt hω_ne hω_sub hh_cont hh_pos hf_cont
  obtain ⟨δ₂, hδ₂, _, hLip₁⟩ := exists_lipschitz_inv_pseudoRadialFun_coneWulffPerturb
    hω_cpt hω_ne hω_sub hh_cont hh_pos hf_cont
  obtain ⟨u₂, _, hmaxf⟩ := hω_cpt.exists_isMaxOn hω_ne hf_cont.abs
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hinner_pos : ∀ u ∈ ω, 0 < |⟪v.1, u.1⟫| := fun u hu ↦ by
    have hneg : ⟪v.1, u.1⟫ < 0 := by
      rw [real_inner_comm]
      exact (interior_polarCone_iff C u.1).mp (hω_sub hu) v.1 (interior_subset hv)
        (ne_zero_of_sphere v)
    exact abs_pos.mpr hneg.ne
  have hρ_pos : 0 < pseudoRadialFun (coneWulffShape C ω h) v.1 := by
    have hb0 := hbounds 0 (by simpa only [abs_zero] using hδ₁); rw [coneWulffPerturb_zero] at hb0
    exact (exists_smul_eq_pseudoRadialFun hb0.2.1.isPseudoCone
      (omegaCone_subset_omegaConeSet hb0.2.1 hv)).1
  have hderiv_val : pseudoRadialFun (coneWulffShape C ω h) v.1 * (f u₀ / h u₀) =
      f u₀ / |⟪v.1, u₀.1⟫| := by
    have heq : h u₀ / |⟪v.1, u₀.1⟫| = pseudoRadialFun (coneWulffShape C ω h) v.1 := by
      rw [← inv_inv (pseudoRadialFun (coneWulffShape C ω h) v.1), ← hmin, inv_div]
    rw [← heq]; field_simp [(hh_pos u₀ hu₀).ne', (hinner_pos u₀ hu₀).ne']
  have hchoose : ∀ t : ℝ, |t| < δ → ∃ u ∈ ω,
      (pseudoRadialFun (coneWulffPerturb C ω h f t) v.1)⁻¹ =
        |⟪v.1, u.1⟫| / (h u + t * f u) := fun t ht ↦ by
    obtain ⟨⟨u, hu, heq⟩, _⟩ := isLeast_inv_pseudoRadialFun_coneWulffShape hω_ne hω_cpt hω_sub
      (hh_cont.add (continuousOn_const.mul hf_cont))
      (fun u hu ↦ hr.trans_le ((hbounds t (ht.trans_le (min_le_left _ _))).1 u hu).1) hv
    exact ⟨u, hu, heq.symm⟩
  choose u_map hu_map_mem hu_map_eq using fun t : {t : ℝ // |t| < δ} ↦ hchoose t.1 t.2
  let u_of : ℝ → Metric.sphere (0 : E) 1 := fun t ↦ if ht : |t| < δ then u_map ⟨t, ht⟩ else u₀
  have hu_of_mem : ∀ t : ℝ, u_of t ∈ ω := fun t ↦ by
    dsimp [u_of]; split_ifs with ht
    · exact hu_map_mem ⟨t, ht⟩
    · exact hu₀
  have hu_of_eq : ∀ t : ℝ, |t| < δ →
      (pseudoRadialFun (coneWulffPerturb C ω h f t) v.1)⁻¹ =
        |⟪v.1, (u_of t).1⟫| / (h (u_of t) + t * f (u_of t)) := fun t ht ↦ by
    dsimp [u_of]; split_ifs; exact hu_map_eq ⟨t, ht⟩
  have htend_u : Tendsto u_of (𝓝 0) (𝓝 u₀) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let K_diff := ω \ Metric.ball u₀ ε
    by_cases hK_ne : K_diff.Nonempty
    · obtain ⟨w, hw, hw_min⟩ := (hω_cpt.diff Metric.isOpen_ball).exists_isMinOn hK_ne
        ((((continuous_const.inner continuous_subtype_val).abs.continuousOn).div hh_cont
          fun u hu ↦ (hh_pos u hu).ne').mono Set.sdiff_subset)
      have hw_gt : (pseudoRadialFun (coneWulffShape C ω h) v.1)⁻¹ < |⟪v.1, w.1⟫| / h w := by
        have hle := (isLeast_inv_pseudoRadialFun_coneWulffShape hω_ne hω_cpt hω_sub hh_cont
          hh_pos hv).2 ⟨w, hw.1, rfl⟩
        exact lt_of_le_of_ne hle fun heq ↦ hw.2 (huniq w hw.1 heq.symm ▸ Metric.mem_ball_self hε)
      set η := (|⟪v.1, w.1⟫| / h w - (pseudoRadialFun (coneWulffShape C ω h) v.1)⁻¹) / 2
      have hdiff_tend : Tendsto (fun t : ℝ ↦
          |⟪v.1, (u_of t).1⟫| / h (u_of t) -
            (pseudoRadialFun (coneWulffPerturb C ω h f t) v.1)⁻¹) (𝓝 0) (𝓝 0) := by
        rw [Metric.tendsto_nhds]; intro α hα
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ (by positivity :
          0 < α * r ^ 2 / (|f u₂| + 1)))] with t ht
        have ht_δ : |t| < δ := (mem_ball_zero_iff.mp ht).trans_le (min_le_left _ _)
        have ht_bd := (hbounds t (ht_δ.trans_le (min_le_left _ _))).1 (u_of t) (hu_of_mem t)
        rw [hu_of_eq t ht_δ, Real.dist_eq, sub_zero]
        have hcs : |⟪v.1, (u_of t).1⟫| ≤ 1 := by
          simpa only [norm_sphere_one v, norm_sphere_one (u_of t), mul_one] using
            abs_real_inner_le_norm v.1 (u_of t).1
        rw [div_sub_div _ _ (hh_pos _ (hu_of_mem t)).ne' (hr.trans_le ht_bd.1).ne',
          show |⟪v.1, (u_of t).1⟫| * (h (u_of t) + t * f (u_of t)) -
            h (u_of t) * |⟪v.1, (u_of t).1⟫| = |⟪v.1, (u_of t).1⟫| * (t * f (u_of t)) by ring,
          abs_div, abs_mul, abs_mul, abs_abs,
          abs_of_pos (mul_pos (hh_pos _ (hu_of_mem t)) (hr.trans_le ht_bd.1))]
        have hnum : |⟪v.1, (u_of t).1⟫| * (|t| * |f (u_of t)|) ≤ |t| * (|f u₂| + 1) := by
          have hfu : |f (u_of t)| ≤ |f u₂| + 1 := (hmaxf (hu_of_mem t)).trans (by linarith)
          calc _ ≤ 1 * (|t| * (|f u₂| + 1)) := by gcongr
            _ = |t| * (|f u₂| + 1) := one_mul _
        have hden : r ^ 2 ≤ h (u_of t) * (h (u_of t) + t * f (u_of t)) := by
          have hb0 := (hbounds 0 (by simpa only [abs_zero] using hδ₁)).1 (u_of t) (hu_of_mem t)
          simp only [zero_mul, add_zero] at hb0
          rw [sq]; exact mul_le_mul hb0.1 ht_bd.1 hr.le (hh_pos _ (hu_of_mem t)).le
        have hlt_t : |t| < α * r ^ 2 / (|f u₂| + 1) :=
          (mem_ball_zero_iff.mp ht).trans_le (min_le_right _ _)
        calc _ ≤ (|t| * (|f u₂| + 1)) / r ^ 2 :=
              div_le_div₀ (by positivity) hnum (sq_pos_of_pos hr) hden
          _ < α := (div_lt_iff₀ (sq_pos_of_pos hr)).mpr
              ((lt_div_iff₀ (by positivity : (0 : ℝ) < |f u₂| + 1)).mp hlt_t)
      have hinv_tend : Tendsto (fun t : ℝ ↦ (pseudoRadialFun (coneWulffPerturb C ω h f t) v.1)⁻¹)
          (𝓝 0) (𝓝 (pseudoRadialFun (coneWulffShape C ω h) v.1)⁻¹) := by
        simpa only [coneWulffPerturb_zero] using
          ((hLip₁ v hv).continuousOn.continuousAt (Metric.ball_mem_nhds 0 hδ₂)).tendsto
      have hsum_tend := hdiff_tend.add hinv_tend
      simp only [sub_add_cancel, zero_add] at hsum_tend
      filter_upwards [hsum_tend.eventually (Iio_mem_nhds hw_gt)] with t ht
      by_contra hge
      have h1 : |⟪v.1, w.1⟫| / h w ≤ |⟪v.1, (u_of t).1⟫| / h (u_of t) :=
        hw_min ⟨hu_of_mem t, fun hb ↦ hge (by simpa only [Metric.mem_ball, dist_comm] using hb)⟩
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
      filter_upwards with t; by_contra hge
      have hm : u_of t ∈ K_diff :=
        ⟨hu_of_mem t, fun hb ↦ hge (by simpa only [Metric.mem_ball, dist_comm] using hb)⟩
      rw [hK_ne] at hm; exact hm
  have hcomp_tend : Tendsto (fun t : ℝ ↦ f (u_of t) / |⟪v.1, (u_of t).1⟫|) (𝓝 0)
      (𝓝 (f u₀ / |⟪v.1, u₀.1⟫|)) :=
    ((hf_cont.div ((continuous_const.inner continuous_subtype_val).abs.continuousOn)
      fun u hu ↦ (hinner_pos u hu).ne') u₀ hu₀).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨htend_u, Eventually.of_forall hu_of_mem⟩)
  rw [hderiv_val, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ', hδ', hball'⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Metric.ball_mem_nhds (0 : ℝ) hδ) (Metric.tendsto_nhds.mp hcomp_tend ε hε))
  refine Filter.mem_of_superset
    (inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ')) self_mem_nhdsWithin)
    fun t ⟨ht_ball, ht_ne⟩ ↦ ?_
  have ht_mem := hball' ht_ball
  have ht_δ : |t| < δ := mem_ball_zero_iff.mp ht_mem.1
  have hcomp_dist : abs (f (u_of t) / |⟪v.1, (u_of t).1⟫| - f u₀ / |⟪v.1, u₀.1⟫|) < ε := by
    simpa only [Set.mem_ofPred_eq, Metric.mem_ball, Real.dist_eq] using ht_mem.2
  have hb_t := hbounds t (ht_δ.trans_le (min_le_left _ _))
  have hρ_t_inv_le := (isLeast_inv_pseudoRadialFun_coneWulffShape hω_ne hω_cpt hω_sub
    (hh_cont.add (continuousOn_const.mul hf_cont)) (fun u hu ↦ hr.trans_le (hb_t.1 u hu).1)
    hv).2 ⟨u₀, hu₀, rfl⟩
  have hρ_0_inv_le := (isLeast_inv_pseudoRadialFun_coneWulffShape hω_ne hω_cpt hω_sub hh_cont
    hh_pos hv).2 ⟨u_of t, hu_of_mem t, rfl⟩
  have hρ_t_pos := (exists_smul_eq_pseudoRadialFun hb_t.2.1.isPseudoCone
    (omegaCone_subset_omegaConeSet hb_t.2.1 hv)).1
  have hρ_t_ge : (h u₀ + t * f u₀) / |⟪v.1, u₀.1⟫| ≤
      pseudoRadialFun (coneWulffPerturb C ω h f t) v.1 := by
    rw [← inv_inv (pseudoRadialFun (coneWulffPerturb C ω h f t) v.1),
      ← inv_div |⟪v.1, u₀.1⟫| (h u₀ + t * f u₀)]
    exact inv_anti₀ (inv_pos.mpr hρ_t_pos) hρ_t_inv_le
  have hρ_t_eq : pseudoRadialFun (coneWulffPerturb C ω h f t) v.1 =
      (h (u_of t) + t * f (u_of t)) / |⟪v.1, (u_of t).1⟫| := by
    rw [← inv_inv (pseudoRadialFun (coneWulffPerturb C ω h f t) v.1), hu_of_eq t ht_δ, inv_div]
  have hρ_0_ge : h (u_of t) / |⟪v.1, (u_of t).1⟫| ≤
      pseudoRadialFun (coneWulffShape C ω h) v.1 := by
    rw [← inv_inv (pseudoRadialFun (coneWulffShape C ω h) v.1),
      ← inv_div |⟪v.1, (u_of t).1⟫| (h (u_of t))]
    exact inv_anti₀ (inv_pos.mpr hρ_pos) hρ_0_inv_le
  have hρ_0_eq : pseudoRadialFun (coneWulffShape C ω h) v.1 = h u₀ / |⟪v.1, u₀.1⟫| := by
    rw [← inv_inv (pseudoRadialFun (coneWulffShape C ω h) v.1), ← hmin, inv_div]
  have hlow_diff : t * (f u₀ / |⟪v.1, u₀.1⟫|) ≤
      pseudoRadialFun (coneWulffPerturb C ω h f t) v.1 -
        pseudoRadialFun (coneWulffShape C ω h) v.1 := by
    rw [hρ_0_eq]; linarith [show (h u₀ + t * f u₀) / |⟪v.1, u₀.1⟫| - h u₀ / |⟪v.1, u₀.1⟫| =
      t * (f u₀ / |⟪v.1, u₀.1⟫|) by ring]
  have hup_diff : pseudoRadialFun (coneWulffPerturb C ω h f t) v.1 -
      pseudoRadialFun (coneWulffShape C ω h) v.1 ≤ t * (f (u_of t) / |⟪v.1, (u_of t).1⟫|) := by
    rw [hρ_t_eq]; linarith [show (h (u_of t) + t * f (u_of t)) / |⟪v.1, (u_of t).1⟫| -
      h (u_of t) / |⟪v.1, (u_of t).1⟫| = t * (f (u_of t) / |⟪v.1, (u_of t).1⟫|) by ring]
  rw [Set.mem_ofPred_eq]
  change dist (t⁻¹ • (pseudoRadialFun (coneWulffPerturb C ω h f (0 + t)) v.1 -
    pseudoRadialFun (coneWulffPerturb C ω h f 0) v.1)) (f u₀ / |⟪v.1, u₀.1⟫|) < ε
  rw [zero_add, coneWulffPerturb_zero, smul_eq_mul, Real.dist_eq]
  rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp ht_ne) with ht_neg | ht_pos
  · have h1 := (inv_mul_eq_div t _).symm ▸ (le_div_iff_of_neg ht_neg).mpr (mul_comm t _ ▸ hup_diff)
    have h2 := (inv_mul_eq_div t _).symm ▸ (div_le_iff_of_neg ht_neg).mpr (mul_comm t _ ▸ hlow_diff)
    rw [abs_of_nonpos (sub_nonpos.mpr h2), neg_sub]
    calc _ ≤ f u₀ / |⟪v.1, u₀.1⟫| - f (u_of t) / |⟪v.1, (u_of t).1⟫| := by linarith
      _ ≤ abs (f (u_of t) / |⟪v.1, (u_of t).1⟫| - f u₀ / |⟪v.1, u₀.1⟫|) := by
          rw [abs_sub_comm]; exact le_abs_self _
      _ < ε := hcomp_dist
  · have h1 := (inv_mul_eq_div t _).symm ▸ (le_div_iff₀ ht_pos).mpr (mul_comm t _ ▸ hlow_diff)
    have h2 := (inv_mul_eq_div t _).symm ▸ (div_le_iff₀ ht_pos).mpr (mul_comm t _ ▸ hup_diff)
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    calc _ ≤ f (u_of t) / |⟪v.1, (u_of t).1⟫| - f u₀ / |⟪v.1, u₀.1⟫| := by linarith
      _ ≤ abs (f (u_of t) / |⟪v.1, (u_of t).1⟫| - f u₀ / |⟪v.1, u₀.1⟫|) := le_abs_self _
      _ < ε := hcomp_dist

/-- At every nonsingular direction `v ∈ omegaCone C \ singularRadialDirs (coneWulffShape C ω h)`,
the radial Gauss image `u₀ = radialGaussMapPC K v` lies in `ω`, satisfies
`absPseudoSupportFun K u₀.1 = h u₀`, and is the unique minimizer of `u ↦ |⟪v.1, u.1⟫| / h u`
over `ω`. -/
theorem radialGaussMapPC_unique_minimizer_coneWulffShape
    {C : ProperCone ℝ E} (hC : ∃ p ∈ C, p ≠ 0) {ω : Set (Metric.sphere (0 : E) 1)}
    (hω_cpt : IsCompact ω) (hω_ne : ω.Nonempty) (hω_sub : ω ⊆ omegaDualCone C)
    {h : Metric.sphere (0 : E) 1 → ℝ} (hh_cont : ContinuousOn h ω) (hh_pos : ∀ u ∈ ω, 0 < h u)
    {v : Metric.sphere (0 : E) 1}
    (hv : v ∈ omegaCone C \ singularRadialDirs (coneWulffShape C ω h)) :
    let K := coneWulffShape C ω h; let u₀ := radialGaussMapPC K v
    u₀ ∈ ω ∧ absPseudoSupportFun K u₀.1 = h u₀ ∧
      |⟪v.1, u₀.1⟫| / h u₀ = (pseudoRadialFun K v.1)⁻¹ ∧
      ∀ u ∈ ω, |⟪v.1, u.1⟫| / h u = (pseudoRadialFun K v.1)⁻¹ → u = u₀ := by
  let K := coneWulffShape C ω h
  have : Nontrivial E := nontrivial_of_nonempty_sphere hω_ne
  have hK_det := isCDetermined_coneWulffShape hC hω_ne hω_cpt hω_sub hh_cont hh_pos
  have hK := hK_det.isCPseudoCone
  have hu₀_mem := radialGaussMapPC_mem_of_isCDetermined hω_cpt hω_sub hK_det hv
  have hy_if := pseudoRadialMap_mem_innerFrontier hK hv.1
  have hy_mem := hK.isClosed.frontier_subset hy_if.1
  have hρ_pos := (exists_smul_eq_pseudoRadialFun hK.isPseudoCone
    (omegaCone_subset_omegaConeSet hK hv.1)).1
  have huniq : ∀ u ∈ ω, |⟪v.1, u.1⟫| / h u = (pseudoRadialFun K v.1)⁻¹ →
      u = radialGaussMapPC K v := fun u hu heq ↦ by
    have hneg : ⟪v.1, u.1⟫ < 0 := by
      rw [real_inner_comm]; exact (interior_polarCone_iff C u.1).mp (hω_sub hu) v.1
        (interior_subset hv.1) (ne_zero_of_sphere v)
    have hinner_eq : ⟪pseudoRadialMap K v, u.1⟫ = -h u := by
      calc ⟪pseudoRadialMap K v, u.1⟫ = pseudoRadialFun K v.1 * ⟪v.1, u.1⟫ := by
            rw [pseudoRadialMap_def, real_inner_smul_left]
        _ = -(pseudoRadialFun K v.1 * |⟪v.1, u.1⟫|) := by rw [abs_of_neg hneg]; ring
        _ = -(pseudoRadialFun K v.1 * ((pseudoRadialFun K v.1)⁻¹ * h u)) := by
            rw [(div_eq_iff (hh_pos u hu).ne').mp heq]
        _ = -h u := by rw [← mul_assoc, mul_inv_cancel₀ hρ_pos.ne', one_mul]
    have hle_supp := inner_le_pseudoSupportFun hK.subset (interior_subset (hω_sub hu)) hy_mem
    have hsupp_le : pseudoSupportFun K u.1 ≤ -h u := by
      rw [← neg_le_neg_iff, neg_neg, ← absPseudoSupportFun_def]
      exact le_absPseudoSupportFun_coneWulffShape hK.nonempty hu (interior_subset (hω_sub hu))
    exact eq_sphericalImageMap_of_isPseudoOuterNormal ⟨hy_if.1, hv.2⟩
      ((isPseudoOuterNormal_iff_inner_eq_pseudoSupportFun hK hy_if.1
        (subset_closure (hω_sub hu))).mpr
        (le_antisymm (by rw [real_inner_comm]; exact hle_supp) (by rw [hinner_eq]; exact hsupp_le)))
  obtain ⟨⟨u₁, hu₁, heq₁⟩, _⟩ :=
    isLeast_inv_pseudoRadialFun_coneWulffShape hω_ne hω_cpt hω_sub hh_cont hh_pos hv.1
  have heq₁' : |⟪v.1, u₁.1⟫| / h u₁ = (pseudoRadialFun K v.1)⁻¹ := heq₁
  have heq₀ : |⟪v.1, (radialGaussMapPC K v).1⟫| / h (radialGaussMapPC K v) =
      (pseudoRadialFun K v.1)⁻¹ := huniq u₁ hu₁ heq₁' ▸ heq₁'
  have habs_eq : absPseudoSupportFun K (radialGaussMapPC K v).1 = h (radialGaussMapPC K v) := by
    rw [absPseudoSupportFun_radialGaussMapPC_eq hK hv.1,
      (div_eq_iff (hh_pos _ hu₀_mem).ne').mp heq₀, ← mul_assoc, mul_inv_cancel₀ hρ_pos.ne',
      one_mul]
  exact ⟨hu₀_mem, habs_eq, heq₀, huniq⟩

/-- **Aleksandrov-type directional derivative of $\varrho_{[h + t f]}(v)$ at $t = 0$**. -/
theorem hasDerivAt_pseudoRadialFun_coneWulffPerturb
    {C : ProperCone ℝ E} (hC : ∃ p ∈ C, p ≠ 0) {ω : Set (Metric.sphere (0 : E) 1)}
    (hω_cpt : IsCompact ω) (hω_ne : ω.Nonempty) (hω_sub : ω ⊆ omegaDualCone C)
    {h f : Metric.sphere (0 : E) 1 → ℝ} (hh_cont : ContinuousOn h ω) (hh_pos : ∀ u ∈ ω, 0 < h u)
    (hf_cont : ContinuousOn f ω) {v : Metric.sphere (0 : E) 1}
    (hv : v ∈ omegaCone C \ singularRadialDirs (coneWulffShape C ω h)) :
    let K := coneWulffShape C ω h
    HasDerivAt (fun t ↦ pseudoRadialFun (coneWulffPerturb C ω h f t) v.1)
      (pseudoRadialFun K v.1 * (f (radialGaussMapPC K v) / h (radialGaussMapPC K v))) 0 := by
  obtain ⟨hu₀, _, heq₀, huniq⟩ :=
    radialGaussMapPC_unique_minimizer_coneWulffShape hC hω_cpt hω_ne hω_sub hh_cont hh_pos hv
  exact hasDerivAt_pseudoRadialFun_coneWulffPerturb_of_unique hC hω_cpt hω_ne hω_sub hh_cont hh_pos
    hf_cont hv.1 hu₀ heq₀ huniq

private lemma pseudoRadialFun_coneWulffShape_pos {C : ProperCone ℝ E} (hC : ∃ p ∈ C, p ≠ 0)
    {ω : Set (Metric.sphere (0 : E) 1)} (hω_cpt : IsCompact ω) (hω_ne : ω.Nonempty)
    (hω_sub : ω ⊆ omegaDualCone C) {h : Metric.sphere (0 : E) 1 → ℝ}
    (hh_cont : ContinuousOn h ω) (hh_pos : ∀ u ∈ ω, 0 < h u)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    0 < pseudoRadialFun (coneWulffShape C ω h) v.1 := by
  have hK := isCPseudoCone_coneWulffShape hC hω_ne hω_cpt hω_sub hh_cont hh_pos
  exact (exists_smul_eq_pseudoRadialFun hK.isPseudoCone (omegaCone_subset_omegaConeSet hK hv)).1

/-- Directional derivative of $\varrho_{[h + t f]}(v)^{-1}$ at $t = 0$. -/
theorem hasDerivAt_inv_pseudoRadialFun_coneWulffPerturb
    {C : ProperCone ℝ E} (hC : ∃ p ∈ C, p ≠ 0) {ω : Set (Metric.sphere (0 : E) 1)}
    (hω_cpt : IsCompact ω) (hω_ne : ω.Nonempty) (hω_sub : ω ⊆ omegaDualCone C)
    {h f : Metric.sphere (0 : E) 1 → ℝ} (hh_cont : ContinuousOn h ω) (hh_pos : ∀ u ∈ ω, 0 < h u)
    (hf_cont : ContinuousOn f ω) {v : Metric.sphere (0 : E) 1}
    (hv : v ∈ omegaCone C \ singularRadialDirs (coneWulffShape C ω h)) :
    let K := coneWulffShape C ω h
    HasDerivAt (fun t ↦ (pseudoRadialFun (coneWulffPerturb C ω h f t) v.1)⁻¹)
      (-((pseudoRadialFun K v.1)⁻¹ * (f (radialGaussMapPC K v) / h (radialGaussMapPC K v)))) 0 := by
  have hρ_pos := pseudoRadialFun_coneWulffShape_pos hC hω_cpt hω_ne hω_sub hh_cont hh_pos hv.1
  refine ((hasDerivAt_pseudoRadialFun_coneWulffPerturb hC hω_cpt hω_ne hω_sub hh_cont hh_pos
    hf_cont hv).inv (by simpa only [coneWulffPerturb_zero] using hρ_pos.ne')).congr_deriv ?_
  simp only [coneWulffPerturb_zero]; field_simp [hρ_pos.ne']

/-- Logarithmic directional derivative of $\log \varrho_{[h + t f]}(v)$ at $t = 0$. -/
theorem hasDerivAt_log_pseudoRadialFun_coneWulffPerturb
    {C : ProperCone ℝ E} (hC : ∃ p ∈ C, p ≠ 0) {ω : Set (Metric.sphere (0 : E) 1)}
    (hω_cpt : IsCompact ω) (hω_ne : ω.Nonempty) (hω_sub : ω ⊆ omegaDualCone C)
    {h f : Metric.sphere (0 : E) 1 → ℝ} (hh_cont : ContinuousOn h ω) (hh_pos : ∀ u ∈ ω, 0 < h u)
    (hf_cont : ContinuousOn f ω) {v : Metric.sphere (0 : E) 1}
    (hv : v ∈ omegaCone C \ singularRadialDirs (coneWulffShape C ω h)) :
    let K := coneWulffShape C ω h
    HasDerivAt (fun t ↦ Real.log (pseudoRadialFun (coneWulffPerturb C ω h f t) v.1))
      (f (radialGaussMapPC K v) / h (radialGaussMapPC K v)) 0 := by
  have hρ_pos := pseudoRadialFun_coneWulffShape_pos hC hω_cpt hω_ne hω_sub hh_cont hh_pos hv.1
  refine ((hasDerivAt_pseudoRadialFun_coneWulffPerturb hC hω_cpt hω_ne hω_sub hh_cont hh_pos
    hf_cont hv).log (by simpa only [coneWulffPerturb_zero] using hρ_pos.ne')).congr_deriv ?_
  simp only [coneWulffPerturb_zero]; field_simp [hρ_pos.ne']

/-- Power directional derivative of $\varrho_{[h + t f]}(v)^q$ at $t = 0$. -/
theorem hasDerivAt_rpow_pseudoRadialFun_coneWulffPerturb
    {C : ProperCone ℝ E} (hC : ∃ p ∈ C, p ≠ 0) {ω : Set (Metric.sphere (0 : E) 1)}
    (hω_cpt : IsCompact ω) (hω_ne : ω.Nonempty) (hω_sub : ω ⊆ omegaDualCone C)
    {h f : Metric.sphere (0 : E) 1 → ℝ} (hh_cont : ContinuousOn h ω) (hh_pos : ∀ u ∈ ω, 0 < h u)
    (hf_cont : ContinuousOn f ω) {v : Metric.sphere (0 : E) 1}
    (hv : v ∈ omegaCone C \ singularRadialDirs (coneWulffShape C ω h)) (q : ℝ) :
    let K := coneWulffShape C ω h
    HasDerivAt (fun t ↦ pseudoRadialFun (coneWulffPerturb C ω h f t) v.1 ^ q)
      (q * pseudoRadialFun K v.1 ^ q *
        (f (radialGaussMapPC K v) / h (radialGaussMapPC K v))) 0 := by
  have hρ_pos := pseudoRadialFun_coneWulffShape_pos hC hω_cpt hω_ne hω_sub hh_cont hh_pos hv.1
  refine ((hasDerivAt_pseudoRadialFun_coneWulffPerturb hC hω_cpt hω_ne hω_sub hh_cont hh_pos
    hf_cont hv).rpow_const
    (Or.inl (by simpa only [coneWulffPerturb_zero] using hρ_pos.ne'))).congr_deriv ?_
  simp only [coneWulffPerturb_zero]
  have hrpow : pseudoRadialFun (coneWulffShape C ω h) v.1 ^ (q - 1) *
      pseudoRadialFun (coneWulffShape C ω h) v.1 =
      pseudoRadialFun (coneWulffShape C ω h) v.1 ^ q := by
    conv_rhs => rw [show q = (q - 1) + 1 by ring, Real.rpow_add hρ_pos, Real.rpow_one]
  change (pseudoRadialFun (coneWulffShape C ω h) v.1 *
      (f (radialGaussMapPC (coneWulffShape C ω h) v) /
        h (radialGaussMapPC (coneWulffShape C ω h) v))) *
      q * pseudoRadialFun (coneWulffShape C ω h) v.1 ^ (q - 1) = _
  calc _ = q * (pseudoRadialFun (coneWulffShape C ω h) v.1 ^ (q - 1) *
            pseudoRadialFun (coneWulffShape C ω h) v.1) *
          (f (radialGaussMapPC (coneWulffShape C ω h) v) /
            h (radialGaussMapPC (coneWulffShape C ω h) v)) := by ring
    _ = _ := by rw [hrpow]

end WulffPerturbation

/-! ### Gaussian variational formulas -/

section GaussianVariational

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma aemeasurable_radialGaussMapPC_variational {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) :
    AEMeasurable (radialGaussMapPC K)
      ((volume : Measure E).toSphere.restrict (omegaCone C)) := by
  by_cases hint : (interior (C : Set E)).Nonempty
  · obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ :=
      exists_measurable_superset_of_null (toSphere_singularRadialDirs_eq_zero hK)
    have hrestr : (volume : Measure E).toSphere.restrict (omegaCone C \ N) =
        (volume : Measure E).toSphere.restrict (omegaCone C) :=
      Measure.restrict_congr_set (sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right
        hN_zero))
    rw [← hrestr]
    exact ((continuousOn_radialGaussMapPC hK hint).mono
      (Set.sdiff_subset_sdiff_right hN_sub)).aemeasurable
      ((isOpen_omegaCone C).measurableSet.diff hN_meas)
  · have hemp : omegaCone C = ∅ := by
      ext v; simp only [mem_omegaCone, Set.mem_empty_iff_false, iff_false]
      exact fun hv ↦ hint ⟨v.1, hv⟩
    rw [hemp, Measure.restrict_empty]; exact aemeasurable_zero_measure

/-- **Variational formula for Gaussian covolume (spherical integral form)**. -/
theorem hasDerivAt_gaussianCovolumeReal_coneWulffPerturb {C : ProperCone ℝ E} (hC : ∃ p ∈ C, p ≠ 0)
    {ω : Set (Metric.sphere (0 : E) 1)} (hω_cpt : IsCompact ω) (hω_ne : ω.Nonempty)
    (hω_sub : ω ⊆ omegaDualCone C) {h f : Metric.sphere (0 : E) 1 → ℝ}
    (hh_cont : ContinuousOn h ω) (hh_pos : ∀ u ∈ ω, 0 < h u) (hf_cont : ContinuousOn f ω) :
    let K := coneWulffShape C ω h
    HasDerivAt (fun t ↦ gaussianCovolumeReal C (coneWulffPerturb C ω h f t))
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ∫ v in omegaCone C,
          (f (radialGaussMapPC K v) / h (radialGaussMapPC K v)) *
            pseudoRadialFun K v.1 ^ Module.finrank ℝ E *
            Real.exp (-pseudoRadialFun K v.1 ^ 2 / 2) ∂(volume : Measure E).toSphere) 0 := by
  let K := coneWulffShape C ω h
  have : Nontrivial E := nontrivial_of_nonempty_sphere hω_ne
  obtain ⟨δ₁, hδ₁, _, _, _, _, hbounds⟩ :=
    exists_pos_bounds_coneWulffPerturb hC hω_cpt hω_ne hω_sub hh_cont hh_pos hf_cont
  obtain ⟨δ₂, hδ₂, L, hLip⟩ := exists_lipschitz_pseudoRadialFun_coneWulffPerturb
    hω_cpt hω_ne hω_sub hh_cont hh_pos hf_cont
  set δ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let ϕ : ℝ → ℝ := fun s ↦ Real.exp (-s ^ 2 / 2) * s ^ (Module.finrank ℝ E - 1)
  have hϕ_cont : Continuous ϕ := by fun_prop
  let G : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, ϕ s
  have hG_cont : Continuous G := by
    rw [continuous_iff_continuousAt]
    exact fun x ↦ (hϕ_cont.integral_hasStrictDerivAt 0 x).hasDerivAt.continuousAt
  obtain ⟨M, hM_pos, hM⟩ := exists_rpow_mul_exp_bound (Module.finrank ℝ E - 1)
  let M_nn : ℝ≥0 := ⟨M, hM_pos.le⟩
  have hG_lip : LipschitzOnWith M_nn G (Set.Ici 0) := by
    refine (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x _ ↦ ((hϕ_cont.integral_hasStrictDerivAt 0 x).hasDerivAt).hasDerivWithinAt)
      (fun x hx ↦ ?_)
    change ‖ϕ x‖ ≤ M
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (Set.mem_Ici.mp hx) _))]
    simpa only [ϕ, mul_comm] using hM x (Set.mem_Ici.mp hx)
  let F : ℝ → Metric.sphere (0 : E) 1 → ℝ :=
    fun t v ↦ G (pseudoRadialFun (coneWulffPerturb C ω h f t) v.1)
  have hF_lip : ∀ᵐ v ∂((volume : Measure E).toSphere.restrict (omegaCone C)),
      LipschitzOnWith (Real.nnabs ((M_nn * L : ℝ≥0) : ℝ)) (fun t ↦ F t v)
        (Metric.ball 0 δ) := by
    rw [ae_restrict_iff' (isOpen_omegaCone C).measurableSet]
    refine Eventually.of_forall fun v hv ↦ ?_
    have hnn : Real.nnabs ((M_nn * L : ℝ≥0) : ℝ) = M_nn * L := by
      ext; exact abs_of_nonneg (NNReal.coe_nonneg _)
    rw [hnn]
    refine LipschitzOnWith.of_dist_le_mul fun t ht s hs ↦ ?_
    have h1 := hG_lip.dist_le_mul
      (pseudoRadialFun (coneWulffPerturb C ω h f t) v.1)
      (pseudoRadialFun_nonneg (coneWulffPerturb C ω h f t) v.1)
      (pseudoRadialFun (coneWulffPerturb C ω h f s) v.1)
      (pseudoRadialFun_nonneg (coneWulffPerturb C ω h f s) v.1)
    have h2 := (hLip v hv).dist_le_mul t
      (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp ht).trans_le (min_le_right _ _)))
      s (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hs).trans_le (min_le_right _ _)))
    calc dist (F t v) (F s v)
        ≤ M * dist (pseudoRadialFun (coneWulffPerturb C ω h f t) v.1)
            (pseudoRadialFun (coneWulffPerturb C ω h f s) v.1) := h1
      _ ≤ M * ((L : ℝ) * dist t s) := mul_le_mul_of_nonneg_left h2 hM_pos.le
      _ = ((M_nn * L : ℝ≥0) : ℝ) * dist t s := by
          rw [NNReal.coe_mul, mul_assoc]; rfl
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (F t) ((volume : Measure E).toSphere.restrict (omegaCone C)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    have hK_t := (hbounds t ((mem_ball_zero_iff.mp ht).trans_le (min_le_left _ _))).2.1
    exact (hG_cont.comp_continuousOn
      (continuousOn_pseudoRadialFun_omegaCone hK_t)).aestronglyMeasurable
      (isOpen_omegaCone C).measurableSet
  have hF_int0 : Integrable (F 0) ((volume : Measure E).toSphere.restrict (omegaCone C)) := by
    have hK_0 := (hbounds 0 (by simpa only [abs_zero] using hδ₁)).2.1
    rw [coneWulffPerturb_zero] at hK_0
    have hF0_meas : AEStronglyMeasurable (F 0)
        ((volume : Measure E).toSphere.restrict (omegaCone C)) := by
      change AEStronglyMeasurable (fun v : Metric.sphere (0 : E) 1 ↦
        G (pseudoRadialFun (coneWulffPerturb C ω h f 0) v.1)) _
      rw [coneWulffPerturb_zero]
      exact (hG_cont.comp_continuousOn
        (continuousOn_pseudoRadialFun_omegaCone hK_0)).aestronglyMeasurable
        (isOpen_omegaCone C).measurableSet
    refine Integrable.of_bound hF0_meas (∫ r in Set.Ioi (0 : ℝ), ϕ r)
      (Eventually.of_forall fun v ↦ ?_)
    have hnn : 0 ≤ F 0 v := by
      dsimp [F, G]; rw [intervalIntegral.integral_of_le (pseudoRadialFun_nonneg _ _)]
      exact setIntegral_nonneg measurableSet_Ioc fun r hr ↦
        mul_nonneg (Real.exp_pos _).le (pow_nonneg hr.1.le _)
    rw [Real.norm_of_nonneg hnn]
    dsimp [F, G]; rw [intervalIntegral.integral_of_le (pseudoRadialFun_nonneg _ _)]
    exact setIntegral_mono_set (integrableOn_Ioi_exp_mul_pow (Module.finrank ℝ E - 1))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r (hr : 0 < r) ↦
        mul_nonneg (Real.exp_pos _).le (pow_nonneg hr.le _)))
      (Eventually.of_forall fun _ h ↦ h.1)
  have hK_det := isCDetermined_coneWulffShape hC hω_ne hω_cpt hω_sub hh_cont hh_pos
  have hF'_meas : AEStronglyMeasurable
      (fun v : Metric.sphere (0 : E) 1 ↦
        (f (radialGaussMapPC K v) / h (radialGaussMapPC K v)) *
          pseudoRadialFun K v.1 ^ Module.finrank ℝ E *
          Real.exp (-pseudoRadialFun K v.1 ^ 2 / 2))
      ((volume : Measure E).toSphere.restrict (omegaCone C)) := by
    have hmem : ∀ᵐ v ∂((volume : Measure E).toSphere.restrict (omegaCone C)),
        radialGaussMapPC K v ∈ ω := by
      rw [ae_restrict_iff' (isOpen_omegaCone C).measurableSet]
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp
        (toSphere_singularRadialDirs_eq_zero hK_det.isCPseudoCone)] with v hv_ns hv_om
      exact radialGaussMapPC_mem_of_isCDetermined hω_cpt hω_sub hK_det ⟨hv_om, hv_ns⟩
    have hm_rat : AEMeasurable (fun v ↦ f (radialGaussMapPC K v) / h (radialGaussMapPC K v))
        ((volume : Measure E).toSphere.restrict (omegaCone C)) :=
      aemeasurable_comp_of_continuousOn
        (hf_cont.div hh_cont fun u hu ↦ (hh_pos u hu).ne') hω_cpt.isClosed.measurableSet
        (aemeasurable_radialGaussMapPC_variational hK_det.isCPseudoCone) hmem
    have hm_rad : AEMeasurable (fun v : Metric.sphere (0 : E) 1 ↦ pseudoRadialFun K v.1)
        ((volume : Measure E).toSphere.restrict (omegaCone C)) :=
      (continuousOn_pseudoRadialFun_omegaCone hK_det.isCPseudoCone).aemeasurable
        (isOpen_omegaCone C).measurableSet
    exact ((hm_rat.mul (hm_rad.pow_const _)).mul
      (((hm_rad.pow_const 2).neg.div_const 2).exp)).aestronglyMeasurable
  have hF_deriv : ∀ᵐ v ∂((volume : Measure E).toSphere.restrict (omegaCone C)),
      HasDerivAt (fun t ↦ F t v) ((f (radialGaussMapPC K v) / h (radialGaussMapPC K v)) *
        pseudoRadialFun K v.1 ^ Module.finrank ℝ E *
        Real.exp (-pseudoRadialFun K v.1 ^ 2 / 2)) 0 := by
    rw [ae_restrict_iff' (isOpen_omegaCone C).measurableSet]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (toSphere_singularRadialDirs_eq_zero
      (isCPseudoCone_coneWulffShape hC hω_ne hω_cpt hω_sub hh_cont hh_pos))] with v hv_ns hv_om
    refine ((hϕ_cont.integral_hasStrictDerivAt 0
      (pseudoRadialFun (coneWulffPerturb C ω h f 0) v.1)).hasDerivAt.comp 0
      (hasDerivAt_pseudoRadialFun_coneWulffPerturb hC hω_cpt hω_ne hω_sub hh_cont hh_pos
        hf_cont ⟨hv_om, hv_ns⟩)).congr_deriv ?_
    simp only [coneWulffPerturb_zero, ϕ, K]
    have hpow : pseudoRadialFun K v.1 ^ (Module.finrank ℝ E - 1) * pseudoRadialFun K v.1 =
        pseudoRadialFun K v.1 ^ Module.finrank ℝ E := by
      conv_rhs => rw [← Nat.sub_add_cancel (Module.finrank_pos (R := ℝ) (M := E)), pow_succ]
    calc _ = (f (radialGaussMapPC K v) / h (radialGaussMapPC K v)) *
            (pseudoRadialFun K v.1 ^ (Module.finrank ℝ E - 1) * pseudoRadialFun K v.1) *
            Real.exp (-pseudoRadialFun K v.1 ^ 2 / 2) := by ring
      _ = _ := by rw [hpow]
  refine ((hasDerivAt_integral_of_dominated_loc_of_lip (Metric.ball_mem_nhds (0 : ℝ) hδ)
    hF_meas hF_int0 hF'_meas hF_lip (integrable_const ((M_nn * L : ℝ≥0) : ℝ))
    hF_deriv).2.const_mul _).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  rw [gaussianCovolumeReal_eq_integral_omegaCone
    (hbounds t ((mem_ball_zero_iff.mp ht).trans_le (min_le_left _ _))).2.1]
  congr 1; refine setIntegral_congr_fun (isOpen_omegaCone C).measurableSet fun v _ ↦ ?_
  dsimp [F, G]; rw [intervalIntegral.integral_of_le (pseudoRadialFun_nonneg _ _),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

/-- **Variational formula for Gaussian covolume ($S_{\gamma_E}$ and $S_{0,\gamma_E}$ forms)**. -/
theorem hasDerivAt_gaussianCovolumeReal_coneWulffPerturb_eq_integral_gaussianSurfaceAreaMeasure
    [Nontrivial E] {C : ProperCone ℝ E} (hC : ∃ p ∈ C, p ≠ 0)
    {ω : Set (Metric.sphere (0 : E) 1)} (hω_cpt : IsCompact ω) (hω_ne : ω.Nonempty)
    (hω_sub : ω ⊆ omegaDualCone C) {h f : Metric.sphere (0 : E) 1 → ℝ}
    (hh_cont : ContinuousOn h ω) (hh_pos : ∀ u ∈ ω, 0 < h u) (hf_cont : ContinuousOn f ω) :
    let K := coneWulffShape C ω h
    HasDerivAt (fun t ↦ gaussianCovolumeReal C (coneWulffPerturb C ω h f t))
      (∫ u in omegaDualCone C, f u ∂gaussianSurfaceAreaMeasure C K) 0 ∧
    HasDerivAt (fun t ↦ gaussianCovolumeReal C (coneWulffPerturb C ω h f t))
      (∫ u in omegaDualCone C, f u / h u ∂lpGaussianSurfaceAreaMeasure C 0 K) 0 := by
  let K := coneWulffShape C ω h
  have hK_det := isCDetermined_coneWulffShape hC hω_ne hω_cpt hω_sub hh_cont hh_pos
  have hK := hK_det.isCPseudoCone
  have hd_om := hasDerivAt_gaussianCovolumeReal_coneWulffPerturb hC hω_cpt hω_ne hω_sub hh_cont
    hh_pos hf_cont
  have hnull := measure_eq_zero_iff_ae_notMem.mp (toSphere_singularRadialDirs_eq_zero hK)
  have hint_eq1 :
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ∫ v in omegaCone C,
          (f (radialGaussMapPC K v) / h (radialGaussMapPC K v)) *
            pseudoRadialFun K v.1 ^ Module.finrank ℝ E *
            Real.exp (-pseudoRadialFun K v.1 ^ 2 / 2) ∂(volume : Measure E).toSphere =
      ∫ u in omegaDualCone C, f u ∂gaussianSurfaceAreaMeasure C K := by
    rw [integral_gaussianSurfaceAreaMeasure hK
      (aestronglyMeasurable_of_continuousOn_isCDetermined hω_cpt hω_sub hK_det 1 hf_cont)]
    congr 1; refine setIntegral_congr_ae (isOpen_omegaCone C).measurableSet ?_
    filter_upwards [hnull] with v hv_ns hv_om
    obtain ⟨hu₀, habs, _, _⟩ := radialGaussMapPC_unique_minimizer_coneWulffShape hC hω_cpt hω_ne
      hω_sub hh_cont hh_pos ⟨hv_om, hv_ns⟩
    rw [Set.indicator_of_mem (hω_sub hu₀), habs, Real.rpow_neg_one]; ring
  have hint_eq0 :
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ∫ v in omegaCone C,
          (f (radialGaussMapPC K v) / h (radialGaussMapPC K v)) *
            pseudoRadialFun K v.1 ^ Module.finrank ℝ E *
            Real.exp (-pseudoRadialFun K v.1 ^ 2 / 2) ∂(volume : Measure E).toSphere =
      ∫ u in omegaDualCone C, f u / h u ∂lpGaussianSurfaceAreaMeasure C 0 K := by
    have haem_div : AEStronglyMeasurable (fun u ↦ f u / h u) (lpGaussianSurfaceAreaMeasure C 0 K) :=
      aestronglyMeasurable_of_continuousOn_isCDetermined hω_cpt hω_sub hK_det 0
        (hf_cont.div hh_cont fun u hu ↦ (hh_pos u hu).ne')
    rw [integral_lpGaussianSurfaceAreaMeasure hK 0 haem_div]
    congr 1; refine setIntegral_congr_ae (isOpen_omegaCone C).measurableSet ?_
    filter_upwards [hnull] with v hv_ns hv_om
    obtain ⟨hu₀, _, _, _⟩ := radialGaussMapPC_unique_minimizer_coneWulffShape hC hω_cpt hω_ne
      hω_sub hh_cont hh_pos ⟨hv_om, hv_ns⟩
    rw [Set.indicator_of_mem (hω_sub hu₀), neg_zero, Real.rpow_zero, one_mul]; ring
  exact ⟨hint_eq1 ▸ hd_om, hint_eq0 ▸ hd_om⟩

/-- **Variational formula for Gaussian measure `(stdGaussian E).real`**. -/
theorem hasDerivAt_stdGaussian_real_coneWulffPerturb [Nontrivial E] {C : ProperCone ℝ E}
    (hC : ∃ p ∈ C, p ≠ 0) {ω : Set (Metric.sphere (0 : E) 1)} (hω_cpt : IsCompact ω)
    (hω_ne : ω.Nonempty) (hω_sub : ω ⊆ omegaDualCone C) {h f : Metric.sphere (0 : E) 1 → ℝ}
    (hh_cont : ContinuousOn h ω) (hh_pos : ∀ u ∈ ω, 0 < h u) (hf_cont : ContinuousOn f ω) :
    let K := coneWulffShape C ω h
    HasDerivAt (fun t ↦ (stdGaussian E).real (coneWulffPerturb C ω h f t))
      (-∫ u in omegaDualCone C, f u ∂gaussianSurfaceAreaMeasure C K) 0 ∧
    HasDerivAt (fun t ↦ (stdGaussian E).real (coneWulffPerturb C ω h f t))
      (-∫ u in omegaDualCone C, f u / h u ∂lpGaussianSurfaceAreaMeasure C 0 K) 0 := by
  obtain ⟨δ, hδ, _, _, _, _, hbounds⟩ :=
    exists_pos_bounds_coneWulffPerturb hC hω_cpt hω_ne hω_sub hh_cont hh_pos hf_cont
  obtain ⟨hd1, hd0⟩ :=
    hasDerivAt_gaussianCovolumeReal_coneWulffPerturb_eq_integral_gaussianSurfaceAreaMeasure
      hC hω_cpt hω_ne hω_sub hh_cont hh_pos hf_cont
  have heq : ∀ᶠ t in 𝓝 (0 : ℝ), (stdGaussian E).real (coneWulffPerturb C ω h f t) =
      (stdGaussian E).real (C : Set E) - gaussianCovolumeReal C (coneWulffPerturb C ω h f t) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    linarith [stdGaussian_real_add_gaussianCovolumeReal_eq
      (hbounds t (mem_ball_zero_iff.mp ht)).2.1]
  exact ⟨(hd1.const_sub _).congr_of_eventuallyEq heq,
    (hd0.const_sub _).congr_of_eventuallyEq heq⟩

end GaussianVariational

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section EuclideanFinTwoWitnesses

private def vecFinTwo (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

private lemma nonempty_cone_vecFinTwo :
    ∃ p ∈ nonnegQuadrantFinTwo, p ≠ 0 :=
  ⟨vecFinTwo 1 1, ⟨zero_le_one, zero_le_one⟩, fun h0 ↦ by
    have h : vecFinTwo 1 1 0 = 0 := by rw [h0]; rfl
    simp [vecFinTwo] at h⟩

/-- Positive variational non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the derivative of
`gaussianCovolumeReal` along the unit constant Wulff perturbation of `diagWulffFinTwo` at `t = 0`
exists and is strictly positive. -/
theorem hasDerivAt_gaussianCovolumeReal_diagWulffFinTwo_pos :
    ∃ D : ℝ, 0 < D ∧ HasDerivAt
      (fun t ↦ gaussianCovolumeReal nonnegQuadrantFinTwo
        (coneWulffPerturb nonnegQuadrantFinTwo {negDiagUnitFinTwo} (fun _ ↦ 1) (fun _ ↦ 1) t))
      D 0 := by
  obtain ⟨hd, _⟩ :=
    hasDerivAt_gaussianCovolumeReal_coneWulffPerturb_eq_integral_gaussianSurfaceAreaMeasure
      nonempty_cone_vecFinTwo isCompact_singleton (Set.singleton_nonempty negDiagUnitFinTwo)
      (Set.singleton_subset_iff.mpr mem_omegaDualCone_negDiagUnitFinTwo)
      continuousOn_const (fun _ _ ↦ zero_lt_one) continuousOn_const
  let D := ∫ _ in omegaDualCone nonnegQuadrantFinTwo, (1 : ℝ)
    ∂gaussianSurfaceAreaMeasure nonnegQuadrantFinTwo diagWulffFinTwo
  have hK := isCDetermined_diagWulffFinTwo.isCPseudoCone
  have hfin := isFiniteMeasure_gaussianSurfaceAreaMeasure hK
  have hD_pos : 0 < D := by
    rw [show D = (gaussianSurfaceAreaMeasure nonnegQuadrantFinTwo diagWulffFinTwo
        (omegaDualCone nonnegQuadrantFinTwo)).toReal by
      dsimp [D]; rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]]
    exact ENNReal.toReal_pos
      gaussianSurfaceAreaMeasure_omegaDualCone_diagWulffFinTwo_pos.ne'
      (measure_lt_top _ _).ne
  refine ⟨D, hD_pos, ?_⟩
  rw [← diagWulffFinTwo_def] at hd
  exact hd

end EuclideanFinTwoWitnesses

end Convex
