module

public import PaperLib.Analysis.Complex.HalfPlaneHardy.BochnerHardy
public import PaperLib.Analysis.Complex.HalfPlaneHardy.KramersKronig

import PaperLib.Analysis.Complex.PoissonKernelUHP
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Upper-Half-Plane Hardy Space Boundary Traces, Cauchy Representations, and Kramers–Kronig Relations

This module establishes the boundary-value theory for vector-valued upper-half-plane Hardy spaces
$H^p_+(\mathbb{H}_+; E)$ ($1 < p < \infty$) over complex Banach and finite-dimensional spaces,
using only standard Lean axioms:

1. **Vertical boundary trace (`Complex.uhpBoundaryTrace`)**: vertical limit
   $\lim_{y \to 0^+} F(\omega + i y)$ with definitional unfolding, uniqueness from convergence,
   agreement with closed-half-plane boundary values under continuity, upper-half-plane congruence,
   and commutation with continuous $\mathbb{C}$-linear maps.
2. **Uniform half-plane bounds (`Complex.exists_norm_le_of_memUHPHardy`)**: every
   $F \in H^p_+(\mathbb{H}_+; E)$ ($1 < p < \infty$) is uniformly bounded on every shifted
   half-plane $\{\mathrm{Im}\, w \ge y\}$ ($y > 0$), proved via the 2D mean-value property on
   discs, polar coordinates, and Tonelli/Hölder slice estimates.
3. **Shifted Cauchy representation and lower-half-plane orthogonality
   (`Complex.uhp_cauchy_and_orthogonal_shift_of_memUHPHardy`)**: for every $y > 0$ and
   $z \in \mathbb{H}_+$, the shifted slice $t \mapsto F(t + i y)$ reproduces $F(z + i y)$ by the
   Cauchy integral and annihilates $(t - \overline{z})^{-1}$, proved via damped rectangular
   Cauchy–Goursat integration and dominated convergence.
4. **Scalar weak-$*$ boundary extraction
   (`Complex.exists_memLp_cauchy_orthogonal_of_memUHPHardy_scalar`)**: Banach–Alaoglu compactness
   in the weak-$*$ dual of $L^q(\mathbb{R}; \mathbb{C})$ paired with the $L^p$–$L^q$ Riesz
   isometry yields an $L^p(\mathbb{R}; \mathbb{C})$ boundary function with norm bounded by
   $\|F\|_{H^p_+}$ satisfying both the Cauchy integral representation and lower-half-plane
   orthogonality.
5. **Finite-dimensional Hardy boundary traces and Kramers–Kronig relations
   (`Complex.uhpBoundaryTrace_memLp_cauchy_orthogonal_of_memUHPHardy`,
   `Complex.memUHPHardy_kramersKronig_involution`, `Complex.memUHPHardy_kramersKronig_scalar`)**:
   coordinate recombination and the Cauchy-orthogonal Plemelj theorem identify the $L^p$ boundary
   representative a.e. with `Complex.uhpBoundaryTrace F`, yielding a.e. vertical convergence,
   standard and once-subtracted involution-split Kramers–Kronig relations, and scalar dispersion
   relations.
6. **Inverse-decay $H^2_+$ criterion
   (`Complex.memUHPHardy_two_of_continuousOn_closedUHP_inv_decay`)**: any function continuous on
   $\{\mathrm{Im}\, w \ge 0\}$, holomorphic on $\mathbb{H}_+$, and decaying as $O(\|w\|^{-1})$
   belongs to $H^2_+(\mathbb{H}_+; E)$ with pointwise boundary trace equal to $F|_{\mathbb{R}}$.

## Main declarations

* `Complex.uhpBoundaryTrace`, `Complex.uhpBoundaryTrace_def`, `Complex.uhpBoundaryTrace_apply`,
  `Complex.uhpBoundaryTrace_eq_of_tendsto`, `Complex.uhpBoundaryTrace_of_continuousWithinAt`,
  `Complex.uhpBoundaryTrace_congr_uhp`, `Complex.uhpBoundaryTrace_comp_continuousAt`,
  `Complex.uhpBoundaryTrace_comp_continuousLinearMap`: vertical boundary trace and its basic API.
* `Complex.enorm_le_of_memUHPHardy`, `Complex.exists_norm_le_of_memUHPHardy`: quantitative and
  uniform norm bounds on $\{\mathrm{Im}\, w \ge y\}$.
* `Complex.uhp_cauchy_and_orthogonal_shift_of_memUHPHardy`: shifted Cauchy formula and
  lower-half-plane orthogonality for $F \in H^p_+(\mathbb{H}_+; E)$.
* `Complex.exists_memLp_cauchy_orthogonal_of_memUHPHardy_scalar`: weak-$*$ boundary extraction
  for scalar $H^p_+(\mathbb{H}_+; \mathbb{C})$.
* `Complex.uhpBoundaryTrace_memLp_cauchy_orthogonal_of_memUHPHardy`: $L^p$ boundary trace,
  a.e. vertical convergence, Cauchy representation, and orthogonality in finite dimensions.
* `Complex.memUHPHardy_kramersKronig_involution`, `Complex.memUHPHardy_kramersKronig_scalar`:
  vector-valued involution-split and scalar Kramers–Kronig dispersion relations on $H^p_+$.
* `Complex.memUHPHardy_two_of_continuousOn_closedUHP_inv_decay`: sufficient $O(\|w\|^{-1})$
  criterion for membership in $H^2_+(\mathbb{H}_+; E)$.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

open PaperLib.Analysis.Complex

/-! ### 1. Vertical Boundary Trace on $\mathbb{H}_+$ -/

section BoundaryTrace

/-- Vertical boundary trace $\lim_{y \to 0^+} F(\omega + i y)$ of a function $F \colon \mathbb{C}
\to E$ at a real frequency $\omega \in \mathbb{R}$. -/
noncomputable def uhpBoundaryTrace {E : Type*} [TopologicalSpace E] (F : ℂ → E) (ω : ℝ) : E :=
  have : Nonempty E := ⟨F 0⟩
  limUnder (𝓝[>] (0 : ℝ)) (fun y : ℝ ↦ F ((ω : ℂ) + (y : ℂ) * Complex.I))

/-- Unapplied definitional unfolding of `Complex.uhpBoundaryTrace`. -/
theorem uhpBoundaryTrace_def {E : Type*} [TopologicalSpace E] [Nonempty E] (F : ℂ → E) :
    uhpBoundaryTrace F =
      fun ω : ℝ ↦ limUnder (𝓝[>] (0 : ℝ)) (fun y : ℝ ↦ F ((ω : ℂ) + (y : ℂ) * Complex.I)) := by
  rfl

/-- Applied definitional unfolding of `Complex.uhpBoundaryTrace`. -/
theorem uhpBoundaryTrace_apply {E : Type*} [TopologicalSpace E] [Nonempty E]
    (F : ℂ → E) (ω : ℝ) :
    uhpBoundaryTrace F ω =
      limUnder (𝓝[>] (0 : ℝ)) (fun y : ℝ ↦ F ((ω : ℂ) + (y : ℂ) * Complex.I)) := by
  rfl

/-- If $F(\omega + i y) \to v$ as $y \to 0^+$ in a Hausdorff space, then
`uhpBoundaryTrace F ω = v`. -/
theorem uhpBoundaryTrace_eq_of_tendsto {E : Type*} [TopologicalSpace E] [T2Space E]
    {F : ℂ → E} {ω : ℝ} {v : E}
    (h : Tendsto (fun y : ℝ ↦ F ((ω : ℂ) + (y : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ)) (𝓝 v)) :
    uhpBoundaryTrace F ω = v := by
  have : Nonempty E := ⟨v⟩
  rw [uhpBoundaryTrace_apply]
  exact h.limUnder_eq

/-- If $F$ is continuous on the closed upper half-plane at $\omega \in \mathbb{R}$ into a Hausdorff
space, then `uhpBoundaryTrace F ω = F ω`. -/
theorem uhpBoundaryTrace_of_continuousWithinAt {E : Type*} [TopologicalSpace E] [T2Space E]
    {F : ℂ → E} {ω : ℝ}
    (hF : ContinuousWithinAt F {w : ℂ | 0 ≤ w.im} (ω : ℂ)) :
    uhpBoundaryTrace F ω = F (ω : ℂ) := by
  have hpath : Tendsto (fun y : ℝ ↦ (ω : ℂ) + (y : ℂ) * Complex.I)
      (𝓝[>] (0 : ℝ)) (𝓝[{w : ℂ | 0 ≤ w.im}] (ω : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun y : ℝ ↦ (ω : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      simpa using hy.le
  exact uhpBoundaryTrace_eq_of_tendsto (hF.tendsto.comp hpath)

/-- `uhpBoundaryTrace` depends only on the values of $F$ on `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem uhpBoundaryTrace_congr_uhp {E : Type*} [TopologicalSpace E] {F₁ F₂ : ℂ → E}
    (h : Set.EqOn F₁ F₂ UpperHalfPlane.upperHalfPlaneSet) (ω : ℝ) :
    uhpBoundaryTrace F₁ ω = uhpBoundaryTrace F₂ ω := by
  have : Nonempty E := ⟨F₁ 0⟩
  rw [uhpBoundaryTrace_apply, uhpBoundaryTrace_apply]
  change lim (Filter.map _ _) = lim (Filter.map _ _)
  rw [Filter.map_congr (eventually_mem_nhdsWithin.mono fun y (hy : 0 < y) ↦
    h (by simpa [UpperHalfPlane.upperHalfPlaneSet] using hy))]

/-- Any map continuous at the vertical limit commutes with `uhpBoundaryTrace`. -/
theorem uhpBoundaryTrace_comp_continuousAt {E G : Type*} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace G] [T2Space G] {f : E → G} {F : ℂ → E} {ω : ℝ} {v : E}
    (hf : ContinuousAt f v)
    (h : Tendsto (fun y : ℝ ↦ F ((ω : ℂ) + (y : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ)) (𝓝 v)) :
    uhpBoundaryTrace (f ∘ F) ω = f (uhpBoundaryTrace F ω) := by
  rw [uhpBoundaryTrace_eq_of_tendsto h, uhpBoundaryTrace_eq_of_tendsto (hf.tendsto.comp h)]

/-- Continuous $\mathbb{C}$-linear maps commute with `uhpBoundaryTrace` wherever the vertical limit
exists. -/
theorem uhpBoundaryTrace_comp_continuousLinearMap {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (L : E →L[ℂ] G) {F : ℂ → E} {ω : ℝ} {v : E}
    (h : Tendsto (fun y : ℝ ↦ F ((ω : ℂ) + (y : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ)) (𝓝 v)) :
    uhpBoundaryTrace (L ∘ F) ω = L (uhpBoundaryTrace F ω) :=
  uhpBoundaryTrace_comp_continuousAt L.continuous.continuousAt h

end BoundaryTrace

/-! ### 2. Uniform Half-Plane Bound for $H^p_+(\mathbb{H}_+; E)$ -/

section UniformBound

private lemma holderConjugate_of_one_lt_ne_top {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ q : ℝ≥0∞, 1 < q ∧ q ≠ ⊤ ∧ ENNReal.HolderConjugate p q := by
  have hpinv_lt : p⁻¹ < 1 := by simpa using ENNReal.inv_lt_inv.mpr hp
  let q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  have hpq : ENNReal.HolderConjugate p q := by
    rw [ENNReal.holderConjugate_iff]; dsimp [q]; rw [inv_inv, add_tsub_cancel_of_le hpinv_lt.le]
  exact ⟨q, (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).mp hp_top.lt_top,
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp).ne, hpq⟩

private lemma realHolderConjugate_of_ennreal {p q : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hq : 1 < q) (hpq : p.HolderConjugate q) :
    p.toReal.HolderConjugate q.toReal := by
  rw [Real.holderConjugate_iff]
  refine ⟨by rwa [← ENNReal.toReal_one, ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top], ?_⟩
  have hsum := congrArg ENNReal.toReal hpq.inv_add_inv_eq_one
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hq0),
    ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at hsum
  simpa [one_div] using hsum

private lemma closedBall_subset_uhp_of_im_ge {w : ℂ} {y ρ : ℝ}
    (hy : 0 < y) (hw : y ≤ w.im) (hρ : ρ ≤ y / 2) :
    Metric.closedBall w ρ ⊆ UpperHalfPlane.upperHalfPlaneSet := by
  intro z hz
  have hdist : ‖z - w‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have h1 : |z.im - w.im| ≤ ‖z - w‖ := by
    simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - w)
  have h2 : w.im - z.im ≤ |z.im - w.im| := by rw [abs_sub_comm]; exact le_abs_self _
  change 0 < z.im
  linarith

private lemma enorm_le_circleAverage_lintegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {F : ℂ → E} {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hdiff : DifferentiableOn ℂ F (Metric.closedBall w ρ)) :
    ‖F w‖ₑ ≤ (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ‖F (w + Complex.polarCoord.symm (ρ, θ))‖ₑ := by
  have hmv : Real.circleAverage F w ρ = F w := by
    refine DiffContOnCl.circleAverage (f := F) (c := w) (R := ρ) ?_
    rw [abs_of_pos hρ]
    exact ⟨hdiff.mono Metric.ball_subset_closedBall,
      hdiff.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
  have hshift : Real.circleAverage F w ρ =
      (2 * Real.pi)⁻¹ • ∫ θ in (-Real.pi)..Real.pi, F (circleMap w ρ θ) := by
    rw [Real.circleAverage_eq_integral_add (-Real.pi),
      intervalIntegral.integral_comp_add_right (fun θ ↦ F (circleMap w ρ θ))]
    congr 2 <;> ring
  have hcont_c : Continuous (fun θ : ℝ ↦ F (circleMap w ρ θ)) := by
    refine hdiff.continuousOn.comp_continuous (by fun_prop) fun θ ↦ ?_
    simp [Metric.mem_closedBall, dist_eq_norm, circleMap, abs_of_pos hρ]
  have hnorm_le : ‖F w‖ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, ‖F (circleMap w ρ θ)‖ := by
    rw [← hmv, hshift, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos]))
      (by positivity)
  have hint_eq : (∫ θ in (-Real.pi)..Real.pi, ‖F (circleMap w ρ θ)‖) =
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖F (circleMap w ρ θ)‖ := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hint_on : IntegrableOn (fun θ : ℝ ↦ ‖F (circleMap w ρ θ)‖)
      (Set.Ioo (-Real.pi) Real.pi) volume :=
    (hcont_c.norm.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hof : ENNReal.ofReal (∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖F (circleMap w ρ θ)‖) =
      ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ‖F (circleMap w ρ θ)‖ₑ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_on (.of_forall fun _ ↦ norm_nonneg _)]
    exact lintegral_congr fun θ ↦ ofReal_norm (F (circleMap w ρ θ))
  have hpolar : ∀ θ : ℝ, circleMap w ρ θ = w + Complex.polarCoord.symm (ρ, θ) := fun θ ↦ by
    simp [circleMap, Complex.polarCoord_symm_apply, Complex.exp_mul_I]
  rw [← ofReal_norm]
  calc ENNReal.ofReal ‖F w‖
      ≤ ENNReal.ofReal ((2 * Real.pi)⁻¹ * ∫ θ in Set.Ioo (-Real.pi) Real.pi,
          ‖F (circleMap w ρ θ)‖) := ENNReal.ofReal_le_ofReal (hint_eq ▸ hnorm_le)
    _ = (ENNReal.ofReal (2 * Real.pi))⁻¹ *
          ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ‖F (w + Complex.polarCoord.symm (ρ, θ))‖ₑ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos Real.two_pi_pos, hof]
        congr 1; exact lintegral_congr fun θ ↦ by rw [hpolar θ]

/-- Quantitative pointwise `ℝ≥0∞` bound on $H^p_+(\mathbb{H}_+; E)$ in terms of `uhpHardyENorm`:
for $1 < p < \infty$ with Hölder conjugate $q$, $F \in H^p_+(\mathbb{H}_+; E)$, and
$\mathrm{Im}\, w \ge y > 0$,
$\|F(w)\|_e \le (\pi (y/2)^2)^{-1} \cdot y \cdot \|F\|_{H^p_+} \cdot y^{1/q}$. -/
theorem enorm_le_of_memUHPHardy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {p q : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) (hpq : p.HolderConjugate q)
    {F : ℂ → E} (hF : MemUHPHardy p F) {y : ℝ} (hy : 0 < y) {w : ℂ} (hw : y ≤ w.im) :
    ‖F w‖ₑ ≤ (ENNReal.ofReal (Real.pi * (y / 2) ^ 2))⁻¹ *
      (ENNReal.ofReal y * (uhpHardyENorm p F * (ENNReal.ofReal y) ^ (1 / q.toReal))) := by
  have : p.HolderConjugate q := hpq
  have hq1 : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).mp hp_top.lt_top
  set r : ℝ := y / 2 with hr_def
  have hr : 0 < r := half_pos hy
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hp_top
  have hpq_real : p.toReal.HolderConjugate q.toReal :=
    realHolderConjugate_of_ennreal hp hp_top hq1 hpq
  -- Step 1: integrate circle-average bound against ρ dρ on (0, r)
  have hstep1 : ENNReal.ofReal (r ^ 2 / 2) * ‖F w‖ₑ ≤
      (ENNReal.ofReal (2 * Real.pi))⁻¹ * ∫⁻ z in Metric.ball w r, ‖F z‖ₑ := by
    have hrad : ∫⁻ ρ in Set.Ioo (0 : ℝ) r, ENNReal.ofReal ρ = ENNReal.ofReal (r ^ 2 / 2) := by
      have hint : IntegrableOn (fun ρ : ℝ ↦ ρ) (Set.Ioo (0 : ℝ) r) volume :=
        continuous_id.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioo fun _ h ↦ h.1.le),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hr.le, integral_id]
      simp [sub_zero]
    have hinner : ∀ ρ ∈ Set.Ioo (0 : ℝ) r, ENNReal.ofReal ρ * ‖F w‖ₑ ≤
        (ENNReal.ofReal (2 * Real.pi))⁻¹ *
          ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal ρ * ‖F (w + Complex.polarCoord.symm (ρ, θ))‖ₑ := fun ρ hρ ↦ by
      have hcb := closedBall_subset_uhp_of_im_ge hy hw (hr_def ▸ hρ.2.le)
      have hca := enorm_le_circleAverage_lintegral hρ.1 (hF.differentiableOn.mono hcb)
      calc ENNReal.ofReal ρ * ‖F w‖ₑ
          ≤ ENNReal.ofReal ρ * ((ENNReal.ofReal (2 * Real.pi))⁻¹ *
              ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
                ‖F (w + Complex.polarCoord.symm (ρ, θ))‖ₑ) := by gcongr
        _ = (ENNReal.ofReal (2 * Real.pi))⁻¹ *
              ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
                ENNReal.ofReal ρ * ‖F (w + Complex.polarCoord.symm (ρ, θ))‖ₑ := by
            rw [← mul_assoc, mul_comm (ENNReal.ofReal ρ), mul_assoc,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hprod_meas : AEMeasurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal p.1 * ‖F (w + Complex.polarCoord.symm p)‖ₑ)
        ((volume.restrict (Set.Ioo (0 : ℝ) r)).prod
          (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
      rw [Measure.prod_restrict]
      have hpolar_cont : Continuous (fun p : ℝ × ℝ ↦ w + Complex.polarCoord.symm p) := by
        simp_rw [Complex.polarCoord_symm_apply]; fun_prop
      have hcontF : ContinuousOn (fun p : ℝ × ℝ ↦ ‖F (w + Complex.polarCoord.symm p)‖ₑ)
          (Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
        refine continuous_eNorm.comp_continuousOn
          (hF.differentiableOn.continuousOn.comp hpolar_cont.continuousOn fun p hp ↦ ?_)
        refine closedBall_subset_uhp_of_im_ge hy hw (le_of_eq hr_def) ?_
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
          Complex.norm_polarCoord_symm, abs_of_pos hp.1.1]
        exact hp.1.2.le
      exact (ENNReal.measurable_ofReal.comp measurable_fst).aemeasurable.mul
        (hcontF.aemeasurable (measurableSet_Ioo.prod measurableSet_Ioo))
    have hball_eq : ∫⁻ z in Metric.ball w r, ‖F z‖ₑ =
        ∫⁻ z : ℂ, Set.indicator (Metric.ball 0 r) (fun u ↦ ‖F (w + u)‖ₑ) z := by
      rw [← lintegral_indicator measurableSet_ball, ← lintegral_add_left_eq_self _ w]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ Metric.ball (0 : ℂ) r
      · have hwu : w + u ∈ Metric.ball w r := by
          simpa [Metric.mem_ball, dist_eq_norm] using hu
        rw [Set.indicator_of_mem hwu, Set.indicator_of_mem hu]
      · have hwu : w + u ∉ Metric.ball w r := by
          simpa [Metric.mem_ball, dist_eq_norm] using hu
        rw [Set.indicator_of_notMem hwu, Set.indicator_of_notMem hu]
    calc ENNReal.ofReal (r ^ 2 / 2) * ‖F w‖ₑ
        = ∫⁻ ρ in Set.Ioo (0 : ℝ) r, ENNReal.ofReal ρ * ‖F w‖ₑ := by
          rw [lintegral_mul_const _ ENNReal.measurable_ofReal, hrad]
      _ ≤ ∫⁻ ρ in Set.Ioo (0 : ℝ) r, (ENNReal.ofReal (2 * Real.pi))⁻¹ *
            ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal ρ * ‖F (w + Complex.polarCoord.symm (ρ, θ))‖ₑ :=
          setLIntegral_mono' measurableSet_Ioo hinner
      _ = (ENNReal.ofReal (2 * Real.pi))⁻¹ *
            ∫⁻ p in Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal p.1 * ‖F (w + Complex.polarCoord.symm p)‖ₑ := by
          rw [lintegral_const_mul' _ _
            (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'),
            Measure.volume_eq_prod, ← Measure.prod_restrict, ← lintegral_prod _ hprod_meas]
      _ ≤ (ENNReal.ofReal (2 * Real.pi))⁻¹ *
            ∫⁻ p in polarCoord.target,
              ENNReal.ofReal p.1 •
                Set.indicator (Metric.ball 0 r) (fun u ↦ ‖F (w + u)‖ₑ)
                  (Complex.polarCoord.symm p) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          have hsub : Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target :=
            fun p hp ↦ ⟨hp.1.1, hp.2⟩
          refine (setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp ↦ ?_).trans
            (lintegral_mono_set hsub)
          have hmem : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) r := by
            rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hp.1.1]
            exact hp.1.2
          rw [Set.indicator_of_mem hmem, smul_eq_mul]
      _ = (ENNReal.ofReal (2 * Real.pi))⁻¹ * ∫⁻ z in Metric.ball w r, ‖F z‖ₑ := by
          rw [Complex.lintegral_comp_polarCoord_symm, hball_eq]
  -- Step 2: dominate ball integral by box integral and apply Tonelli + Hölder on horizontal slices
  have hstep2 : ∫⁻ z in Metric.ball w r, ‖F z‖ₑ ≤
      ENNReal.ofReal (2 * r) * (uhpHardyENorm p F * (ENNReal.ofReal (2 * r)) ^ (1 / q.toReal)) := by
    let I : Set ℝ := Set.Icc (w.re - r) (w.re + r)
    let J : Set ℝ := Set.Icc (w.im - r) (w.im + r)
    have hball_sub : Metric.ball w r ⊆ I ×ℂ J := by
      intro z hz
      have hd : ‖z - w‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hre0 : |z.re - w.re| ≤ ‖z - w‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - w)
      have him0 : |z.im - w.im| ≤ ‖z - w‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - w)
      have hre := abs_le.mp (hre0.trans hd.le)
      have him := abs_le.mp (him0.trans hd.le)
      exact ⟨⟨by linarith [hre.1], by linarith [hre.2]⟩, ⟨by linarith [him.1], by linarith [him.2]⟩⟩
    have hbox_eq : ∫⁻ z in I ×ℂ J, ‖F z‖ₑ =
        ∫⁻ v in J, ∫⁻ u in I, ‖F ((u : ℂ) + (v : ℂ) * Complex.I)‖ₑ := by
      have hmeas_box : AEMeasurable (fun p : ℝ × ℝ ↦
          ‖F ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ₑ)
          ((volume.restrict I).prod (volume.restrict J)) := by
        rw [Measure.prod_restrict]
        have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ ‖F ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ₑ)
            (I ×ˢ J) := by
          refine continuous_eNorm.comp_continuousOn (hF.differentiableOn.continuousOn.comp
            (by fun_prop : Continuous fun p : ℝ × ℝ ↦
              (p.1 : ℂ) + (p.2 : ℂ) * Complex.I).continuousOn fun p hp ↦ ?_)
          change 0 < ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).im
          simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
            add_zero, zero_add]
          have : w.im - r ≤ p.2 := hp.2.1
          linarith [hr_def]
        exact hcont.aemeasurable (measurableSet_Icc.prod measurableSet_Icc)
      calc ∫⁻ z in I ×ℂ J, ‖F z‖ₑ
          = ∫⁻ z : ℂ, Set.indicator (I ×ℂ J) (fun z ↦ ‖F z‖ₑ) z :=
            (lintegral_indicator (isClosed_Icc.reProdIm isClosed_Icc).measurableSet _).symm
        _ = ∫⁻ p : ℝ × ℝ,
              Set.indicator (I ×ℂ J) (fun z ↦ ‖F z‖ₑ) (Complex.measurableEquivRealProd.symm p) := by
            rw [← Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp_emb
              Complex.measurableEquivRealProd.symm.measurableEmbedding]
        _ = ∫⁻ p in I ×ˢ J, ‖F ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ₑ := by
            rw [← lintegral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
            refine lintegral_congr fun p ↦ ?_
            have hsymm : Complex.measurableEquivRealProd.symm p =
                (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
              apply Complex.ext <;> simp
            have hmem : Complex.measurableEquivRealProd.symm p ∈ I ×ℂ J ↔ p ∈ I ×ˢ J := by
              rw [hsymm]; simp [Complex.reProdIm]
            by_cases hp : p ∈ I ×ˢ J
            · rw [Set.indicator_of_mem (hmem.mpr hp), Set.indicator_of_mem hp, hsymm]
            · rw [Set.indicator_of_notMem (mt hmem.mp hp), Set.indicator_of_notMem hp]
        _ = ∫⁻ v in J, ∫⁻ u in I, ‖F ((u : ℂ) + (v : ℂ) * Complex.I)‖ₑ := by
            rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm _ hmeas_box]
    have hslice_le : ∀ v ∈ J, ∫⁻ u in I, ‖F ((u : ℂ) + (v : ℂ) * Complex.I)‖ₑ ≤
        uhpHardyENorm p F * (ENNReal.ofReal (2 * r)) ^ (1 / q.toReal) := fun v hv ↦ by
      have hv_pos : 0 < v := by have := hv.1; linarith [hr_def]
      have hcont_u : Continuous (fun u : ℝ ↦ F ((u : ℂ) + (v : ℂ) * Complex.I)) :=
        hF.differentiableOn.continuousOn.comp_continuous (by fun_prop) fun u ↦ by
          simpa [UpperHalfPlane.upperHalfPlaneSet] using hv_pos
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict I) hpq_real
        (f := fun u : ℝ ↦ ‖F ((u : ℂ) + (v : ℂ) * Complex.I)‖ₑ) (g := fun _ ↦ 1)
        hcont_u.eNorm.aemeasurable aemeasurable_const
      dsimp only [Pi.mul_apply, I] at hhold
      simp only [mul_one, ENNReal.one_rpow, lintegral_const, MeasurableSet.univ,
        Measure.restrict_apply, Set.univ_inter, one_mul, Real.volume_Icc] at hhold
      have hlen : (w.re + r) - (w.re - r) = 2 * r := by ring
      rw [hlen] at hhold
      have hp_eq : (∫⁻ u in I, ‖F ((u : ℂ) + (v : ℂ) * Complex.I)‖ₑ ^ p.toReal) ^ (1 / p.toReal) ≤
          uhpHardyENorm p F := by
        calc (∫⁻ u in I, ‖F ((u : ℂ) + (v : ℂ) * Complex.I)‖ₑ ^ p.toReal) ^ (1 / p.toReal)
            ≤ (∫⁻ u : ℝ, ‖F ((u : ℂ) + (v : ℂ) * Complex.I)‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
              ENNReal.rpow_le_rpow (setLIntegral_le_lintegral I _) (by positivity)
          _ = eLpNorm (fun u : ℝ ↦ F ((u : ℂ) + (v : ℂ) * Complex.I)) p volume := by
              rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp).ne' hp_top
                hcont_u.aestronglyMeasurable]
          _ ≤ uhpHardyENorm p F := eLpNorm_slice_le_uhpHardyENorm p F hv_pos
      exact hhold.trans (mul_le_mul_of_nonneg_right hp_eq zero_le)
    calc ∫⁻ z in Metric.ball w r, ‖F z‖ₑ
        ≤ ∫⁻ z in I ×ℂ J, ‖F z‖ₑ := lintegral_mono_set hball_sub
      _ = ∫⁻ v in J, ∫⁻ u in I, ‖F ((u : ℂ) + (v : ℂ) * Complex.I)‖ₑ := hbox_eq
      _ ≤ ∫⁻ _ in J, (uhpHardyENorm p F * (ENNReal.ofReal (2 * r)) ^ (1 / q.toReal)) :=
          setLIntegral_mono' measurableSet_Icc hslice_le
      _ = ENNReal.ofReal (2 * r) *
            (uhpHardyENorm p F * (ENNReal.ofReal (2 * r)) ^ (1 / q.toReal)) := by
          rw [setLIntegral_const, Real.volume_Icc]
          have hlen : (w.im + r) - (w.im - r) = 2 * r := by ring
          rw [hlen, mul_comm]
  -- Step 3: combine steps 1 and 2
  have hprod_le : ENNReal.ofReal (r ^ 2 / 2) * ‖F w‖ₑ ≤
      (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        (ENNReal.ofReal (2 * r) *
          (uhpHardyENorm p F * (ENNReal.ofReal (2 * r)) ^ (1 / q.toReal))) :=
    hstep1.trans (by gcongr)
  have hfac_pos : 0 < ENNReal.ofReal (r ^ 2 / 2) := ENNReal.ofReal_pos.mpr (by positivity)
  calc ‖F w‖ₑ
      = (ENNReal.ofReal (r ^ 2 / 2))⁻¹ * (ENNReal.ofReal (r ^ 2 / 2) * ‖F w‖ₑ) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hfac_pos.ne' ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal (r ^ 2 / 2))⁻¹ * ((ENNReal.ofReal (2 * Real.pi))⁻¹ *
          (ENNReal.ofReal (2 * r) *
            (uhpHardyENorm p F * (ENNReal.ofReal (2 * r)) ^ (1 / q.toReal)))) := by gcongr
    _ = (ENNReal.ofReal (Real.pi * (y / 2) ^ 2))⁻¹ *
          (ENNReal.ofReal y * (uhpHardyENorm p F * (ENNReal.ofReal y) ^ (1 / q.toReal))) := by
        rw [← mul_assoc, ← ENNReal.mul_inv (Or.inl hfac_pos.ne') (Or.inl ENNReal.ofReal_ne_top),
          ← ENNReal.ofReal_mul (by positivity)]
        have h2r : 2 * r = y := by rw [hr_def]; ring
        have harea : r ^ 2 / 2 * (2 * Real.pi) = Real.pi * (y / 2) ^ 2 := by rw [hr_def]; ring
        rw [harea, h2r]

/-- **Uniform half-plane bound on $H^p_+(\mathbb{H}_+; E)$**: for every $1 < p < \infty$,
$F \in H^p_+(\mathbb{H}_+; E)$, and $y > 0$, there exists $C \ge 0$ such that $\|F(w)\| \le C$
for all $w \in \mathbb{C}$ with $\mathrm{Im}\, w \ge y$. -/
theorem exists_norm_le_of_memUHPHardy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) {F : ℂ → E}
    (hF : MemUHPHardy p F) {y : ℝ} (hy : 0 < y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, y ≤ w.im → ‖F w‖ ≤ C := by
  obtain ⟨q, hq1, hq_top, hpq⟩ := holderConjugate_of_one_lt_ne_top hp hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
  let M : ℝ≥0∞ := (ENNReal.ofReal (Real.pi * (y / 2) ^ 2))⁻¹ *
    (ENNReal.ofReal y * (uhpHardyENorm p F * (ENNReal.ofReal y) ^ (1 / q.toReal)))
  have hM_lt : M < ⊤ :=
    ENNReal.mul_lt_top
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne').lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top hF.uhpHardyENorm_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)))
  refine ⟨M.toReal, ENNReal.toReal_nonneg, fun w hw ↦ ?_⟩
  have h : ‖F w‖ₑ ≤ M := enorm_le_of_memUHPHardy hp hp_top hpq hF hy hw
  rw [← ofReal_norm] at h
  exact (ENNReal.ofReal_le_iff_le_toReal hM_lt.ne).mp h

end UniformBound

/-! ### 3. Shifted Cauchy Representation & Lower-Half-Plane Orthogonality -/

section ShiftedCauchy

private lemma integrable_sub_inv_smul_of_memLp_local {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {f : ℝ → E}
    (hf : MemLp f p volume) {w : ℂ} (hw : w.im ≠ 0) :
    Integrable (fun t : ℝ ↦ ((t : ℂ) - w)⁻¹ • f t) volume := by
  have hf_abs := integrable_inv_one_add_abs_smul_of_memLp hp hp_top hf
  have hpos : ∀ t : ℝ, 0 < 1 + |t| := fun t ↦ add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg t)
  have hw_pos : 0 < |w.im| := abs_pos.mpr hw
  have hne : ∀ t : ℝ, (t : ℂ) - w ≠ 0 :=
    fun t h ↦ hw (by have := congrArg im h; simp at this; linarith)
  let C : ℝ := (1 + ‖w‖) / |w.im| + 1
  refine (hf_abs.norm.const_mul C).mono'
    (((Complex.continuous_ofReal.sub continuous_const).inv₀ hne).aestronglyMeasurable.smul
      hf.aestronglyMeasurable) (.of_forall fun t ↦ ?_)
  rw [norm_smul, norm_inv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos t).le), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have him_le : |w.im| ≤ ‖(t : ℂ) - w‖ := by simpa [sub_im] using abs_im_le_norm ((t : ℂ) - w)
  have htri : 1 + |t| ≤ C * ‖(t : ℂ) - w‖ := by
    have h1 : |t| ≤ ‖w‖ + ‖(t : ℂ) - w‖ := by
      calc |t| = ‖(t : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ = ‖w + ((t : ℂ) - w)‖ := by congr 1; ring
        _ ≤ ‖w‖ + ‖(t : ℂ) - w‖ := norm_add_le _ _
    have h2 : 1 + ‖w‖ ≤ ((1 + ‖w‖) / |w.im|) * ‖(t : ℂ) - w‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hw_pos]
      exact mul_le_mul_of_nonneg_left him_le (by positivity)
    dsimp [C]; linarith
  rw [inv_le_iff_one_le_mul₀ (hw_pos.trans_le him_le)]
  calc (1 : ℝ) = (1 + |t|) * (1 + |t|)⁻¹ := (mul_inv_cancel₀ (hpos t).ne').symm
    _ ≤ (C * ‖(t : ℂ) - w‖) * (1 + |t|)⁻¹ :=
        mul_le_mul_of_nonneg_right htri (inv_nonneg.mpr (hpos t).le)
    _ = C * (1 + |t|)⁻¹ * ‖(t : ℂ) - w‖ := by ring

private lemma norm_one_sub_I_mul_ge {δ : ℝ} (hδ : 0 < δ) {w : ℂ} (hw : 0 ≤ w.im) :
    1 ≤ ‖(1 : ℂ) - Complex.I * (δ : ℂ) * w‖ ∧
      δ * ‖w‖ ≤ ‖(1 : ℂ) - Complex.I * (δ : ℂ) * w‖ := by
  have hre : ((1 : ℂ) - Complex.I * (δ : ℂ) * w).re = 1 + δ * w.im := by simp [mul_re, mul_im]
  have him : ((1 : ℂ) - Complex.I * (δ : ℂ) * w).im = -(δ * w.re) := by simp [mul_re, mul_im]
  constructor
  · have h1 : 1 ≤ ((1 : ℂ) - Complex.I * (δ : ℂ) * w).re := by rw [hre]; nlinarith
    exact h1.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  · have hsq : (δ * ‖w‖) ^ 2 ≤ ‖(1 : ℂ) - Complex.I * (δ : ℂ) * w‖ ^ 2 := by
      rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
        hre, him]
      nlinarith [sq_nonneg w.re, sq_nonneg w.im]
    exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma norm_sub_inv_le_two_div {w z : ℂ} (hR : 2 * ‖z‖ + 1 ≤ ‖w‖) :
    ‖w - z‖⁻¹ ≤ 2 / ‖w‖ := by
  have hw_pos : 0 < ‖w‖ := by linarith [norm_nonneg z]
  have hhalf : ‖w‖ / 2 ≤ ‖w - z‖ := by linarith [norm_sub_norm_le w z]
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < ‖w - z‖)]
  calc (1 : ℝ) = (2 / ‖w‖) * (‖w‖ / 2) := by field_simp [hw_pos.ne']
    _ ≤ (2 / ‖w‖) * ‖w - z‖ := mul_le_mul_of_nonneg_left hhalf (by positivity)

private lemma integral_eq_zero_of_rect_decay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H : ℂ → E} {s : Set ℂ} (hs : s.Countable)
    (hc : ContinuousOn H {w : ℂ | 0 ≤ w.im})
    (hd : ∀ w ∈ UpperHalfPlane.upperHalfPlaneSet \ s, DifferentiableAt ℂ H w)
    (hint : Integrable (fun t : ℝ ↦ H (t : ℂ)) volume)
    (hdecay : ∃ K R₀ : ℝ, 0 ≤ K ∧ 0 < R₀ ∧
      ∀ w : ℂ, 0 ≤ w.im → R₀ ≤ ‖w‖ → ‖H w‖ ≤ K / ‖w‖ ^ 2) :
    ∫ t : ℝ, H (t : ℂ) = 0 := by
  obtain ⟨K, R₀, hK, hR₀, hbd⟩ := hdecay
  have hbot : Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, H (x : ℂ)) atTop (𝓝 (∫ t : ℝ, H (t : ℂ))) :=
    intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have hrect : ∀ R : ℝ, 0 < R →
      (∫ x in (-R)..R, H (x : ℂ)) =
        (∫ x in (-R)..R, H ((x : ℂ) + (R : ℂ) * Complex.I)) -
          Complex.I • (∫ v in (0 : ℝ)..R, H ((R : ℂ) + (v : ℂ) * Complex.I)) +
          Complex.I • (∫ v in (0 : ℝ)..R, H ((-R : ℂ) + (v : ℂ) * Complex.I)) := fun R hR ↦ by
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      H ((-R : ℂ)) ((R : ℂ) + (R : ℂ) * Complex.I) s hs
      (hc.mono fun w hw ↦ by
        have him := hw.2
        simp only [Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
          Set.uIcc_of_le hR.le] at him
        exact him.1)
      (fun w hw ↦ hd w ⟨by
        have him := hw.1.2
        simp only [Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
          min_eq_left hR.le, max_eq_right hR.le] at him
        exact him.1, hw.2⟩)
    simp only [Complex.neg_re, Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_self, add_zero, Complex.neg_im, neg_zero,
      Complex.add_im, Complex.mul_im, zero_add] at h0
    rw [sub_eq_zero] at h0
    have h1 : (∫ x in (-R)..R, H (x : ℂ)) - (∫ x in (-R)..R, H ((x : ℂ) + (R : ℂ) * Complex.I)) =
        Complex.I • (∫ v in (0 : ℝ)..R, H ((-R : ℂ) + (v : ℂ) * Complex.I)) -
          Complex.I • (∫ v in (0 : ℝ)..R, H ((R : ℂ) + (v : ℂ) * Complex.I)) := by
      have := eq_sub_of_add_eq h0
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
    calc ∫ x in (-R)..R, H (x : ℂ)
        = ((∫ x in (-R)..R, H (x : ℂ)) - (∫ x in (-R)..R, H ((x : ℂ) + (R : ℂ) * Complex.I))) +
            (∫ x in (-R)..R, H ((x : ℂ) + (R : ℂ) * Complex.I)) := by abel
      _ = _ := by rw [h1]; abel
  have hnorm_zero : Tendsto (fun R : ℝ ↦ ‖∫ x in (-R)..R, H (x : ℂ)‖) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R : ℝ ↦ (4 * K) / R) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop R₀] with R hR
      have hR_pos : 0 < R := hR₀.trans_le hR
      rw [Real.norm_of_nonneg (norm_nonneg _), hrect R hR_pos]
      have htop : ‖∫ x in (-R)..R, H ((x : ℂ) + (R : ℂ) * Complex.I)‖ ≤ (2 * K) / R := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R)
          (C := K / R ^ 2) (f := fun x : ℝ ↦ H ((x : ℂ) + (R : ℂ) * Complex.I)) fun x _ ↦ by
            have him : 0 ≤ ((x : ℂ) + (R : ℂ) * Complex.I).im := by simpa using hR_pos.le
            have hge : R ≤ ‖(x : ℂ) + (R : ℂ) * Complex.I‖ := by
              simpa [abs_of_pos hR_pos] using
                Complex.abs_im_le_norm ((x : ℂ) + (R : ℂ) * Complex.I)
            exact (hbd _ him (hR.trans hge)).trans
              (div_le_div_of_nonneg_left hK (sq_pos_of_pos hR_pos)
                (pow_le_pow_left₀ hR_pos.le hge 2))
        refine h1.trans_eq ?_
        rw [sub_neg_eq_add, abs_of_pos (by linarith)]; field_simp [hR_pos.ne']; ring
      have hside : ∀ σ : ℝ, |σ| = R →
          ‖∫ v in (0 : ℝ)..R, H ((σ : ℂ) + (v : ℂ) * Complex.I)‖ ≤ K / R := fun σ hσ ↦ by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := R)
          (C := K / R ^ 2) (f := fun v : ℝ ↦ H ((σ : ℂ) + (v : ℂ) * Complex.I)) fun v hv ↦ by
            rw [Set.uIoc_of_le hR_pos.le] at hv
            have him : 0 ≤ ((σ : ℂ) + (v : ℂ) * Complex.I).im := by simpa using hv.1.le
            have hge : R ≤ ‖(σ : ℂ) + (v : ℂ) * Complex.I‖ := by
              simpa [hσ] using Complex.abs_re_le_norm ((σ : ℂ) + (v : ℂ) * Complex.I)
            exact (hbd _ him (hR.trans hge)).trans
              (div_le_div_of_nonneg_left hK (sq_pos_of_pos hR_pos)
                (pow_le_pow_left₀ hR_pos.le hge 2))
        refine h1.trans_eq ?_
        rw [sub_zero, abs_of_pos hR_pos]; field_simp [hR_pos.ne']
      have hright := hside R (abs_of_pos hR_pos)
      have hleft := hside (-R) (by rw [abs_neg, abs_of_pos hR_pos])
      rw [Complex.ofReal_neg] at hleft
      calc ‖(∫ x in (-R)..R, H ((x : ℂ) + (R : ℂ) * Complex.I)) -
              Complex.I • (∫ v in (0 : ℝ)..R, H ((R : ℂ) + (v : ℂ) * Complex.I)) +
              Complex.I • (∫ v in (0 : ℝ)..R, H ((-R : ℂ) + (v : ℂ) * Complex.I))‖
          ≤ ‖(∫ x in (-R)..R, H ((x : ℂ) + (R : ℂ) * Complex.I)) -
              Complex.I • (∫ v in (0 : ℝ)..R, H ((R : ℂ) + (v : ℂ) * Complex.I))‖ +
            ‖Complex.I • (∫ v in (0 : ℝ)..R, H ((-R : ℂ) + (v : ℂ) * Complex.I))‖ :=
            norm_add_le _ _
        _ ≤ ‖∫ x in (-R)..R, H ((x : ℂ) + (R : ℂ) * Complex.I)‖ +
            ‖∫ v in (0 : ℝ)..R, H ((R : ℂ) + (v : ℂ) * Complex.I)‖ +
            ‖∫ v in (0 : ℝ)..R, H ((-R : ℂ) + (v : ℂ) * Complex.I)‖ := by
            have := norm_sub_le (∫ x in (-R)..R, H ((x : ℂ) + (R : ℂ) * Complex.I))
              (Complex.I • ∫ v in (0 : ℝ)..R, H ((R : ℂ) + (v : ℂ) * Complex.I))
            simp only [norm_smul, Complex.norm_I, one_mul] at this ⊢
            linarith
        _ ≤ (4 * K) / R := by linarith [show (2 * K) / R + K / R + K / R = (4 * K) / R by ring]
    · simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul (4 * K))
  exact norm_eq_zero.mp (tendsto_nhds_unique hbot.norm hnorm_zero)

/-- **Shifted Cauchy representation and lower-half-plane orthogonality on
$H^p_+(\mathbb{H}_+; E)$**: for $1 < p < \infty$, $F \in H^p_+(\mathbb{H}_+; E)$, and $y > 0$,
every $z \in \mathbb{H}_+$ satisfies both the Cauchy integral formula for $F(z + i y)$ and
lower-half-plane orthogonality against the shifted slice $t \mapsto F(t + i y)$. -/
theorem uhp_cauchy_and_orthogonal_shift_of_memUHPHardy {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤)
    {F : ℂ → E} (hF : MemUHPHardy p F) {y : ℝ} (hy : 0 < y) :
    (∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      F (z + (y : ℂ) * Complex.I) =
        (2 * Real.pi * Complex.I)⁻¹ •
          ∫ t : ℝ, ((t : ℂ) - z)⁻¹ • F ((t : ℂ) + (y : ℂ) * Complex.I)) ∧
    (∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      ∫ t : ℝ, ((t : ℂ) - starRingEnd ℂ z)⁻¹ • F ((t : ℂ) + (y : ℂ) * Complex.I) = 0) := by
  obtain ⟨C, hC_nn, hC_bd⟩ := exists_norm_le_of_memUHPHardy hp hp_top hF hy
  let G : ℂ → E := fun w ↦ F (w + (y : ℂ) * Complex.I)
  have hG_diff : DifferentiableOn ℂ G {w : ℂ | -y < w.im} :=
    hF.differentiableOn.comp (differentiableOn_id.add (differentiableOn_const _)) fun w hw ↦ by
      change 0 < (w + (y : ℂ) * Complex.I).im
      simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
      have : -y < w.im := hw
      linarith
  have hG_bd : ∀ w : ℂ, 0 ≤ w.im → ‖G w‖ ≤ C := fun w hw ↦
    hC_bd _ (by simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
      add_zero]; linarith)
  have hG_slice : MemLp (fun t : ℝ ↦ G (t : ℂ)) p volume := hF.memLp_slice hy
  have hdamp_ne : ∀ {δ : ℝ}, 0 < δ → ∀ {w : ℂ}, 0 ≤ w.im →
      (1 : ℂ) - Complex.I * (δ : ℂ) * w ≠ 0 := fun {_} hδ {_} hw ↦
    norm_pos_iff.mp (zero_lt_one.trans_le (norm_one_sub_I_mul_ge hδ hw).1)
  have hdamp_diff : ∀ {δ : ℝ}, 0 < δ →
      DifferentiableOn ℂ (fun w : ℂ ↦ ((1 : ℂ) - Complex.I * (δ : ℂ) * w)⁻¹ • G w)
        {w : ℂ | 0 ≤ w.im} := fun {δ} hδ ↦ by
    have hsub : {w : ℂ | 0 ≤ w.im} ⊆ {w : ℂ | -y < w.im} := fun w hw ↦ by
      change -y < w.im; have : 0 ≤ w.im := hw; linarith
    exact (((differentiableOn_const (1 : ℂ)).sub
      ((differentiableOn_const _).mul differentiableOn_id)).inv
        (fun w hw ↦ hdamp_ne hδ hw)).smul (hG_diff.mono hsub)
  have hGd_at : ∀ {δ : ℝ}, 0 < δ → ∀ {w : ℂ}, 0 < w.im →
      DifferentiableAt ℂ (fun u : ℂ ↦ ((1 : ℂ) - Complex.I * (δ : ℂ) * u)⁻¹ • G u) w :=
    fun {_} hδ {_} hw ↦
      (hdamp_diff hδ).differentiableAt
        (Filter.mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw)
          fun _ hu ↦ le_of_lt hu)
  have hdamp_int : ∀ {δ : ℝ}, 0 < δ → ∀ {w₀ : ℂ}, w₀.im ≠ 0 →
      Integrable (fun t : ℝ ↦ ((t : ℂ) - w₀)⁻¹ •
        (((1 : ℂ) - Complex.I * (δ : ℂ) * (t : ℂ))⁻¹ • G (t : ℂ))) volume :=
    fun {δ} hδ {w₀} hw₀ ↦ by
    have hint := integrable_sub_inv_smul_of_memLp_local hp.le hp_top hG_slice hw₀
    have hcont : Continuous (fun t : ℝ ↦ ((1 : ℂ) - Complex.I * (δ : ℂ) * (t : ℂ))⁻¹) :=
      (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).inv₀
        fun t ↦ hdamp_ne hδ (by simp)
    have hcont2 : Continuous (fun t : ℝ ↦ ((t : ℂ) - w₀)⁻¹) :=
      (Complex.continuous_ofReal.sub continuous_const).inv₀ fun t h ↦
        hw₀ (by have := congrArg im h; simp at this; linarith)
    refine hint.norm.mono'
      (hcont2.aestronglyMeasurable.smul
        (hcont.aestronglyMeasurable.smul hG_slice.aestronglyMeasurable))
      (.of_forall fun t ↦ ?_)
    rw [smul_comm, norm_smul, norm_inv]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (norm_one_sub_I_mul_ge hδ (w := (t : ℂ)) (by simp)).1)
  have hdom_shift : ∀ {w₀ : ℂ}, w₀.im ≠ 0 →
      Tendsto (fun δ : ℝ ↦ ∫ t : ℝ, ((t : ℂ) - w₀)⁻¹ •
          (((1 : ℂ) - Complex.I * (δ : ℂ) * (t : ℂ))⁻¹ • G (t : ℂ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ t : ℝ, ((t : ℂ) - w₀)⁻¹ • G (t : ℂ))) := fun {w₀} hw₀ ↦ by
    have hint := integrable_sub_inv_smul_of_memLp_local hp.le hp_top hG_slice hw₀
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ ↦ ‖((t : ℂ) - w₀)⁻¹ • G (t : ℂ)‖)
      (eventually_mem_nhdsWithin.mono fun δ hδ ↦ (hdamp_int hδ hw₀).aestronglyMeasurable)
      (eventually_mem_nhdsWithin.mono fun δ hδ ↦ .of_forall fun t ↦ by
        rw [smul_comm, norm_smul, norm_inv]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (inv_le_one_of_one_le₀ (norm_one_sub_I_mul_ge hδ (w := (t : ℂ)) (by simp)).1))
      hint.norm (.of_forall fun t ↦ ?_)
    have hc : Continuous (fun δ : ℝ ↦ (1 : ℂ) - Complex.I * (δ : ℂ) * (t : ℂ)) := by fun_prop
    have hlim : Tendsto (fun δ : ℝ ↦ ((1 : ℂ) - Complex.I * (δ : ℂ) * (t : ℂ))⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
      simpa using ((hc.tendsto 0).inv₀ (by simp)).mono_left nhdsWithin_le_nhds
    simpa using (hlim.smul_const (G (t : ℂ))).const_smul ((t : ℂ) - w₀)⁻¹
  constructor
  · -- Part 1: Cauchy integral representation
    intro z hz
    have hzim : 0 < z.im := hz
    have hcz_ne : ∀ w : ℂ, 0 ≤ w.im → w - starRingEnd ℂ z ≠ 0 := fun w hw h ↦ by
      have := congrArg im h; simp at this; linarith
    let φ : ℂ → ℂ := fun w ↦ (z - starRingEnd ℂ z) * (w - starRingEnd ℂ z)⁻¹
    have hφ_z : φ z = 1 := mul_inv_cancel₀ (hcz_ne z hzim.le)
    have hφ_diff : DifferentiableOn ℂ φ {w : ℂ | 0 ≤ w.im} :=
      (differentiableOn_const _).mul
        ((differentiableOn_id.sub (differentiableOn_const _)).inv hcz_ne)
    have hφ_at : ∀ w : ℂ, 0 < w.im → DifferentiableAt ℂ φ w := fun w hw ↦
      hφ_diff.differentiableAt
        (Filter.mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw)
          fun _ hu ↦ le_of_lt hu)
    have hpois : ∀ t : ℝ, ((t : ℂ) - z)⁻¹ * φ (t : ℂ) =
        (2 * Real.pi * Complex.I) * (poissonKernelUHP z t : ℂ) := fun t ↦ by
      have hden : (((z.re - t) ^ 2 + z.im ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      have hprod : ((t : ℂ) - z) * ((t : ℂ) - starRingEnd ℂ z) =
          (((z.re - t) ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
        apply Complex.ext
        · rw [Complex.ofReal_re]; simp [Complex.mul_re, sq]; ring
        · rw [Complex.ofReal_im]; simp [Complex.mul_im]; ring
      have hdiff_c : z - starRingEnd ℂ z = 2 * (z.im : ℂ) * Complex.I := by
        apply Complex.ext
        · simp
        · simp; ring
      dsimp [φ]; rw [poissonKernelUHP_def]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      calc ((t : ℂ) - z)⁻¹ * ((z - starRingEnd ℂ z) * ((t : ℂ) - starRingEnd ℂ z)⁻¹)
          = (z - starRingEnd ℂ z) * (((t : ℂ) - z) * ((t : ℂ) - starRingEnd ℂ z))⁻¹ := by
            rw [mul_inv]; ring
        _ = (2 * (z.im : ℂ) * Complex.I) * (((z.re - t) ^ 2 + z.im ^ 2 : ℝ) : ℂ)⁻¹ := by
            rw [hdiff_c, hprod]
        _ = (2 * Real.pi * Complex.I) *
              ((1 / Real.pi * (z.im / ((z.re - t) ^ 2 + z.im ^ 2)) : ℝ) : ℂ) := by
            push_cast
            have hden' : (↑z.re - ↑t : ℂ) ^ 2 + (↑z.im : ℂ) ^ 2 ≠ 0 := by
              simpa only [ofReal_add, ofReal_pow, ofReal_sub] using hden
            field_simp [hpi, hden']
    have hdamp_eq : ∀ δ : ℝ, 0 < δ →
        ∫ t : ℝ, ((t : ℂ) - z)⁻¹ • (((1 : ℂ) - Complex.I * (δ : ℂ) * (t : ℂ))⁻¹ • G (t : ℂ)) =
          (2 * Real.pi * Complex.I) •
            (((1 : ℂ) - Complex.I * (δ : ℂ) * z)⁻¹ • G z) := fun δ hδ ↦ by
      let Gδ : ℂ → E := fun w ↦ ((1 : ℂ) - Complex.I * (δ : ℂ) * w)⁻¹ • G w
      let Q : ℂ → E := fun w ↦ Gδ w - φ w • Gδ z
      let H : ℂ → E := Function.update (fun w ↦ (w - z)⁻¹ • Q w) z (deriv Q z)
      have hQ_diff : DifferentiableOn ℂ Q {w : ℂ | 0 ≤ w.im} :=
        (hdamp_diff hδ).sub (hφ_diff.smul_const (Gδ z))
      have hQ_at_z : DifferentiableAt ℂ Q z :=
        (hGd_at hδ hzim).sub ((hφ_at z hzim).smul_const (Gδ z))
      have hQz : Q z = 0 := by dsimp [Q]; rw [hφ_z, one_smul, sub_self]
      have hH_cont : ContinuousOn H {w : ℂ | 0 ≤ w.im} := by
        intro w hw
        by_cases hwz : w = z
        · rw [hwz]
          have hlim : Tendsto (fun u : ℂ ↦ (u - z)⁻¹ • Q u) (𝓝[≠] z) (𝓝 (deriv Q z)) :=
            (hasDerivAt_iff_tendsto_slope.mp hQ_at_z.hasDerivAt).congr fun u ↦ by
              simp [slope_def_module, hQz]
          have hcont_at : ContinuousAt H z := by
            rw [ContinuousAt, show H z = deriv Q z from Function.update_self z _ _,
              Metric.tendsto_nhds]
            intro ε hε
            have hne := eventually_nhdsWithin_iff.mp ((Metric.tendsto_nhds.mp hlim) ε hε)
            filter_upwards [hne] with u hu
            by_cases huz : u = z
            · subst huz; simpa [H] using hε
            · simpa [H, Function.update_of_ne huz] using hu huz
          exact hcont_at.continuousWithinAt
        · have hcont_w : ContinuousWithinAt (fun u : ℂ ↦ (u - z)⁻¹ • Q u) {u : ℂ | 0 ≤ u.im} w :=
            ((continuousWithinAt_id.sub continuousWithinAt_const).inv₀ (sub_ne_zero.mpr hwz)).smul
              (hQ_diff w hw).continuousWithinAt
          have heq : H =ᶠ[𝓝[{u : ℂ | 0 ≤ u.im}] w] fun u ↦ (u - z)⁻¹ • Q u :=
            Filter.eventually_of_mem (nhdsWithin_le_nhds (isOpen_ne.mem_nhds hwz)) fun u hu ↦
              Function.update_of_ne hu _ _
          exact hcont_w.congr_of_eventuallyEq heq (Function.update_of_ne hwz _ _)
      have hH_diff : ∀ w ∈ UpperHalfPlane.upperHalfPlaneSet \ {z}, DifferentiableAt ℂ H w := by
        rintro w ⟨hw, hwz⟩
        have hne : w ≠ z := by simpa using hwz
        exact (((differentiableAt_id.sub_const z).inv (sub_ne_zero.mpr hne)).smul
          ((hGd_at hδ hw).sub ((hφ_at w hw).smul_const (Gδ z)))).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_ne.mem_nhds hne) fun u hu ↦
            Function.update_of_ne hu _ _)
      have hH_real : ∀ t : ℝ, H (t : ℂ) =
          ((t : ℂ) - z)⁻¹ • Gδ (t : ℂ) -
            (((2 * Real.pi * Complex.I) * (poissonKernelUHP z t : ℂ)) • Gδ z) := fun t ↦ by
        have htz : (t : ℂ) ≠ z := fun h ↦ by have := congrArg im h; simp at this; linarith
        dsimp only [H]; rw [Function.update_of_ne htz]
        dsimp only [Q]; rw [smul_sub]; congr 1; rw [smul_smul, hpois t]
      have hterm1 : Integrable (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹ • Gδ (t : ℂ)) volume :=
        hdamp_int hδ hzim.ne'
      have hterm2 : Integrable (fun t : ℝ ↦
          ((2 * Real.pi * Complex.I) * (poissonKernelUHP z t : ℂ)) • Gδ z) volume := by
        have hP := (integrable_poissonKernelUHP hzim).smul_const
          ((2 * Real.pi * Complex.I) • Gδ z)
        refine hP.congr (.of_forall fun t ↦ ?_)
        dsimp only
        rw [← Complex.coe_smul, smul_smul, mul_comm]
      have hH_int : Integrable (fun t : ℝ ↦ H (t : ℂ)) volume :=
        (hterm1.sub hterm2).congr (.of_forall fun t ↦ (hH_real t).symm)
      have hH_decay : ∃ K R₀ : ℝ, 0 ≤ K ∧ 0 < R₀ ∧
          ∀ w : ℂ, 0 ≤ w.im → R₀ ≤ ‖w‖ → ‖H w‖ ≤ K / ‖w‖ ^ 2 := by
        refine ⟨2 * C / δ + 4 * ‖z - starRingEnd ℂ z‖ * ‖Gδ z‖, 2 * ‖z‖ + 1, by positivity,
          by positivity, fun w hw hR ↦ ?_⟩
        have hw_pos : 0 < ‖w‖ := by linarith [norm_nonneg z]
        have hwz : w ≠ z := fun h ↦ by subst h; linarith
        have h1 : ‖w - z‖⁻¹ ≤ 2 / ‖w‖ := norm_sub_inv_le_two_div hR
        have h1c : ‖w - starRingEnd ℂ z‖⁻¹ ≤ 2 / ‖w‖ :=
          norm_sub_inv_le_two_div (by rwa [RCLike.norm_conj])
        have hb1 : ‖(w - z)⁻¹ • Gδ w‖ ≤ (2 * C / δ) / ‖w‖ ^ 2 := by
          dsimp only [Gδ]; rw [norm_smul, norm_smul, norm_inv, norm_inv]
          have h2 : ‖(1 : ℂ) - Complex.I * (δ : ℂ) * w‖⁻¹ ≤ (δ * ‖w‖)⁻¹ :=
            inv_anti₀ (mul_pos hδ hw_pos) (norm_one_sub_I_mul_ge hδ hw).2
          calc ‖w - z‖⁻¹ * (‖(1 : ℂ) - Complex.I * (δ : ℂ) * w‖⁻¹ * ‖G w‖)
              ≤ (2 / ‖w‖) * ((δ * ‖w‖)⁻¹ * C) := by gcongr; exact hG_bd w hw
            _ = (2 * C / δ) / ‖w‖ ^ 2 := by field_simp [hδ.ne', hw_pos.ne']
        have hb2 : ‖(w - z)⁻¹ • (φ w • Gδ z)‖ ≤
            (4 * ‖z - starRingEnd ℂ z‖ * ‖Gδ z‖) / ‖w‖ ^ 2 := by
          dsimp only [φ]; rw [norm_smul, norm_smul, norm_mul, norm_inv, norm_inv]
          calc ‖w - z‖⁻¹ * (‖z - starRingEnd ℂ z‖ * ‖w - starRingEnd ℂ z‖⁻¹ * ‖Gδ z‖)
              ≤ (2 / ‖w‖) * (‖z - starRingEnd ℂ z‖ * (2 / ‖w‖) * ‖Gδ z‖) := by gcongr
            _ = (4 * ‖z - starRingEnd ℂ z‖ * ‖Gδ z‖) / ‖w‖ ^ 2 := by field_simp [hw_pos.ne']; ring
        dsimp only [H]; rw [Function.update_of_ne hwz]
        dsimp only [Q]; rw [smul_sub]
        exact (norm_sub_le _ _).trans (by rw [add_div]; exact add_le_add hb1 hb2)
      have hzero := integral_eq_zero_of_rect_decay (Set.countable_singleton z)
        hH_cont hH_diff hH_int hH_decay
      have hsplit : (∫ t : ℝ, H (t : ℂ)) =
          (∫ t : ℝ, ((t : ℂ) - z)⁻¹ • Gδ (t : ℂ)) - (2 * Real.pi * Complex.I) • Gδ z := by
        rw [integral_congr_ae (.of_forall hH_real), integral_sub hterm1 hterm2]
        congr 1
        calc ∫ t : ℝ, ((2 * Real.pi * Complex.I) * (poissonKernelUHP z t : ℂ)) • Gδ z
            = ∫ t : ℝ, poissonKernelUHP z t • ((2 * Real.pi * Complex.I) • Gδ z) := by
              refine integral_congr_ae (.of_forall fun t ↦ ?_)
              dsimp only; rw [mul_comm (2 * Real.pi * Complex.I), ← smul_smul, Complex.coe_smul]
          _ = (∫ t : ℝ, poissonKernelUHP z t) • ((2 * Real.pi * Complex.I) • Gδ z) :=
              integral_smul_const _ _
          _ = (2 * Real.pi * Complex.I) • Gδ z := by
              rw [integral_poissonKernelUHP hzim, one_smul]
      exact sub_eq_zero.mp (hsplit.symm.trans hzero)
    have hlim_rhs : Tendsto (fun δ : ℝ ↦ (2 * Real.pi * Complex.I) •
        (((1 : ℂ) - Complex.I * (δ : ℂ) * z)⁻¹ • G z))
        (𝓝[>] (0 : ℝ)) (𝓝 ((2 * Real.pi * Complex.I) • G z)) := by
      have hc : Continuous (fun δ : ℝ ↦ (1 : ℂ) - Complex.I * (δ : ℂ) * z) := by fun_prop
      have h1 : Tendsto (fun δ : ℝ ↦ ((1 : ℂ) - Complex.I * (δ : ℂ) * z)⁻¹)
          (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
        simpa using ((hc.tendsto 0).inv₀ (by simp)).mono_left nhdsWithin_le_nhds
      simpa using (h1.smul_const (G z)).const_smul (2 * Real.pi * Complex.I)
    have heq_int : ∫ t : ℝ, ((t : ℂ) - z)⁻¹ • G (t : ℂ) = (2 * Real.pi * Complex.I) • G z :=
      tendsto_nhds_unique (hdom_shift hzim.ne')
        (hlim_rhs.congr' (eventually_mem_nhdsWithin.mono fun δ hδ ↦ (hdamp_eq δ hδ).symm))
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    rw [heq_int, smul_smul, inv_mul_cancel₀ h2piI, one_smul]
  · -- Part 2: Lower-half-plane orthogonality
    intro z hz
    have hzim : 0 < z.im := hz
    have hcz_im : (starRingEnd ℂ z).im ≠ 0 := by simp [hzim.ne']
    have hcz_ne : ∀ w : ℂ, 0 ≤ w.im → w - starRingEnd ℂ z ≠ 0 := fun w hw h ↦ by
      have := congrArg im h; simp at this; linarith
    have hdamp_zero : ∀ δ : ℝ, 0 < δ →
        ∫ t : ℝ, ((t : ℂ) - starRingEnd ℂ z)⁻¹ •
          (((1 : ℂ) - Complex.I * (δ : ℂ) * (t : ℂ))⁻¹ • G (t : ℂ)) = 0 := fun δ hδ ↦ by
      let H : ℂ → E := fun w ↦ (w - starRingEnd ℂ z)⁻¹ •
        (((1 : ℂ) - Complex.I * (δ : ℂ) * w)⁻¹ • G w)
      have hH_diff : DifferentiableOn ℂ H {w : ℂ | 0 ≤ w.im} :=
        ((differentiableOn_id.sub (differentiableOn_const _)).inv hcz_ne).smul (hdamp_diff hδ)
      refine integral_eq_zero_of_rect_decay Set.countable_empty hH_diff.continuousOn
        (fun w hw ↦ hH_diff.differentiableAt
          (Filter.mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw.1)
            fun _ hu ↦ le_of_lt hu)) (hdamp_int hδ hcz_im) ?_
      refine ⟨2 * C / δ, 2 * ‖z‖ + 1, by positivity, by positivity, fun w hw hR ↦ ?_⟩
      have hw_pos : 0 < ‖w‖ := by linarith [norm_nonneg z]
      have h1 : ‖w - starRingEnd ℂ z‖⁻¹ ≤ 2 / ‖w‖ :=
        norm_sub_inv_le_two_div (by rwa [RCLike.norm_conj])
      have h2 : ‖(1 : ℂ) - Complex.I * (δ : ℂ) * w‖⁻¹ ≤ (δ * ‖w‖)⁻¹ :=
        inv_anti₀ (mul_pos hδ hw_pos) (norm_one_sub_I_mul_ge hδ hw).2
      dsimp [H]; rw [norm_smul, norm_smul, norm_inv, norm_inv]
      calc ‖w - starRingEnd ℂ z‖⁻¹ * (‖(1 : ℂ) - Complex.I * (δ : ℂ) * w‖⁻¹ * ‖G w‖)
          ≤ (2 / ‖w‖) * ((δ * ‖w‖)⁻¹ * C) := by gcongr; exact hG_bd w hw
        _ = (2 * C / δ) / ‖w‖ ^ 2 := by field_simp [hδ.ne', hw_pos.ne']
    exact tendsto_nhds_unique (hdom_shift hcz_im)
      (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun δ hδ ↦
        (hdamp_zero δ hδ).symm))

end ShiftedCauchy

/-! ### 4. Scalar Weak-$*$ Boundary Extraction on $H^p_+(\mathbb{H}_+; \mathbb{C})$ -/

section ScalarWeakStar

private lemma memLp_sub_inv_of_im_ne_zero {q : ℝ≥0∞} (hq : 1 < q) {w : ℂ} (hw : w.im ≠ 0) :
    MemLp (fun t : ℝ ↦ ((t : ℂ) - w)⁻¹) q volume := by
  have hslice := (memUHPHardy_inv_add_I hq).memLp_slice (y := 1) zero_lt_one
  have hw_pos : 0 < |w.im| := abs_pos.mpr hw
  have hne : ∀ t : ℝ, (t : ℂ) - w ≠ 0 := fun t h ↦
    hw (by have := congrArg im h; simp at this; linarith)
  have hcont : Continuous (fun t : ℝ ↦ ((t : ℂ) - w)⁻¹) :=
    (Complex.continuous_ofReal.sub continuous_const).inv₀ hne
  let C : ℝ := (2 + ‖w‖) / |w.im| + 1
  refine (hslice.const_mul (C : ℂ)).mono hcont.aestronglyMeasurable (.of_forall fun t ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_inv, norm_inv]
  have him_le : |w.im| ≤ ‖(t : ℂ) - w‖ := by simpa [sub_im] using abs_im_le_norm ((t : ℂ) - w)
  have htri : ‖(t : ℂ) + (1 : ℂ) * Complex.I + Complex.I‖ ≤ C * ‖(t : ℂ) - w‖ := by
    have h1 : ‖(t : ℂ) + (1 : ℂ) * Complex.I + Complex.I‖ ≤ 2 + |t| := by
      calc ‖(t : ℂ) + (1 : ℂ) * Complex.I + Complex.I‖
          = ‖(t : ℂ) + (2 : ℂ) * Complex.I‖ := by congr 1; ring
        _ ≤ ‖(t : ℂ)‖ + ‖(2 : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = 2 + |t| := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_ofNat,
              Complex.norm_I, mul_one]; ring
    have h2 : |t| ≤ ‖w‖ + ‖(t : ℂ) - w‖ := by
      calc |t| = ‖(t : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ = ‖w + ((t : ℂ) - w)‖ := by congr 1; ring
        _ ≤ ‖w‖ + ‖(t : ℂ) - w‖ := norm_add_le _ _
    have h3 : 2 + ‖w‖ ≤ ((2 + ‖w‖) / |w.im|) * ‖(t : ℂ) - w‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hw_pos]
      exact mul_le_mul_of_nonneg_left him_le (by positivity)
    dsimp [C]; linarith
  have hn_pos : 0 < ‖(t : ℂ) + (1 : ℂ) * Complex.I + Complex.I‖ :=
    norm_pos_iff.mpr fun h ↦ by have := congrArg im h; simp at this
  rw [inv_le_iff_one_le_mul₀ (hw_pos.trans_le him_le)]
  calc (1 : ℝ) = ‖(t : ℂ) + (1 : ℂ) * Complex.I + Complex.I‖ *
          ‖(t : ℂ) + (1 : ℂ) * Complex.I + Complex.I‖⁻¹ := (mul_inv_cancel₀ hn_pos.ne').symm
    _ ≤ (C * ‖(t : ℂ) - w‖) * ‖(t : ℂ) + (1 : ℂ) * Complex.I + Complex.I‖⁻¹ :=
        mul_le_mul_of_nonneg_right htri (by positivity)
    _ = C * ‖(t : ℂ) + (1 : ℂ) * Complex.I + Complex.I‖⁻¹ * ‖(t : ℂ) - w‖ := by ring

/-- **Scalar weak-$*$ boundary extraction for $H^p_+(\mathbb{H}_+; \mathbb{C})$**: for
$1 < p < \infty$ and $F \in H^p_+(\mathbb{H}_+; \mathbb{C})$, there exists $f \in L^p(\mathbb{R};
\mathbb{C})$ with $\|f\|_{L^p} \le \|F\|_{H^p_+}$ reproducing $F$ via the upper-half-plane Cauchy
integral and orthogonal to $(t - \overline{z})^{-1}$ for all $z \in \mathbb{H}_+$. -/
theorem exists_memLp_cauchy_orthogonal_of_memUHPHardy_scalar {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ ⊤) {F : ℂ → ℂ} (hF : MemUHPHardy p F) :
    ∃ f : ℝ → ℂ, MemLp f p volume ∧ eLpNorm f p volume ≤ uhpHardyENorm p F ∧
      (∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
        F z = (2 * Real.pi * Complex.I)⁻¹ • ∫ t : ℝ, ((t : ℂ) - z)⁻¹ • f t) ∧
      (∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
        ∫ t : ℝ, ((t : ℂ) - starRingEnd ℂ z)⁻¹ • f t = 0) := by
  obtain ⟨q, hq1, hq_top, hpq⟩ := holderConjugate_of_one_lt_ne_top hp hp_top
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  have : Fact (1 ≤ q) := ⟨hq1.le⟩
  have := hpq
  let e : Lp ℂ p (volume : Measure ℝ) ≃ₗᵢ[ℂ] StrongDual ℂ (Lp ℂ q (volume : Measure ℝ)) :=
    MeasureTheory.Lp.dualEquiv ℂ (volume : Measure ℝ) p q hq1 hq_top
  let yn : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hyn_pos : ∀ n : ℕ, 0 < yn n := fun n ↦ by dsimp [yn]; positivity
  let gn : ℕ → Lp ℂ p (volume : Measure ℝ) := fun n ↦
    (hF.memLp_slice (hyn_pos n)).toLp (fun t : ℝ ↦ F ((t : ℂ) + (yn n : ℂ) * Complex.I))
  let un : ℕ → WeakDual ℂ (Lp ℂ q (volume : Measure ℝ)) := fun n ↦
    StrongDual.toWeakDual (e (gn n))
  let K : Set (WeakDual ℂ (Lp ℂ q (volume : Measure ℝ))) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 (uhpHardyNorm p F)
  have hK_comp : IsCompact K := WeakDual.isCompact_closedBall 0 (uhpHardyNorm p F)
  have hun_mem : ∀ n : ℕ, un n ∈ K := fun n ↦ by
    change WeakDual.toStrongDual (StrongDual.toWeakDual (e (gn n))) ∈
      Metric.closedBall 0 (uhpHardyNorm p F)
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖e (gn n)‖ ≤ uhpHardyNorm p F
    rw [e.norm_map, MeasureTheory.Lp.norm_toLp, uhpHardyNorm_def]
    exact ENNReal.toReal_mono hF.uhpHardyENorm_ne_top
      (eLpNorm_slice_le_uhpHardyENorm p F (hyn_pos n))
  obtain ⟨Λ, hΛ_mem, hΛ_cl⟩ :=
    hK_comp.exists_clusterPt (f := Filter.map un atTop) (Filter.le_principal_iff.mpr
      (Filter.mem_map.mpr (Filter.Eventually.of_forall hun_mem)))
  let Λs : StrongDual ℂ (Lp ℂ q (volume : Measure ℝ)) := WeakDual.toStrongDual Λ
  let flp : Lp ℂ p (volume : Measure ℝ) := e.symm Λs
  refine ⟨(flp : ℝ → ℂ), MeasureTheory.Lp.memLp flp, ?_, ?_, ?_⟩
  · have hΛ_norm : ‖Λs‖ ≤ uhpHardyNorm p F := by
      have hm : Λs ∈ Metric.closedBall 0 (uhpHardyNorm p F) := hΛ_mem
      simpa [Metric.mem_closedBall, dist_zero_right] using hm
    have hflp_norm : ‖flp‖ ≤ uhpHardyNorm p F := by
      simpa [flp, e.symm.norm_map] using hΛ_norm
    rw [MeasureTheory.Lp.norm_def, uhpHardyNorm_def] at hflp_norm
    exact (ENNReal.toReal_le_toReal (MeasureTheory.Lp.memLp flp).eLpNorm_ne_top
      hF.uhpHardyENorm_ne_top).mp hflp_norm
  · intro z hz
    have hzim : 0 < z.im := hz
    have hφ : MemLp (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹) q volume :=
      memLp_sub_inv_of_im_ne_zero hq1 hzim.ne'
    let ψ : Lp ℂ q (volume : Measure ℝ) := hφ.toLp (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹)
    have hcl_eval : ClusterPt (Λs ψ) (Filter.map (fun n : ℕ ↦ e (gn n) ψ) atTop) := by
      have hev : Continuous
          (fun L : WeakDual ℂ (Lp ℂ q (volume : Measure ℝ)) ↦ WeakDual.toStrongDual L ψ) :=
        WeakBilin.eval_continuous (topDualPairing ℂ (Lp ℂ q (volume : Measure ℝ))) ψ
      have h1 := hΛ_cl.map hev.continuousAt tendsto_map
      rw [Filter.map_map] at h1
      exact h1
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hseq_eq : ∀ n : ℕ, e (gn n) ψ =
        (2 * Real.pi * Complex.I) * F (z + (yn n : ℂ) * Complex.I) := fun n ↦ by
      rw [MeasureTheory.Lp.dualEquiv_apply]
      have hshift := (uhp_cauchy_and_orthogonal_shift_of_memUHPHardy hp hp_top hF
        (hyn_pos n)).1 z hz
      have hint_eq : ∫ t : ℝ, gn n t * ψ t =
          ∫ t : ℝ, ((t : ℂ) - z)⁻¹ • F ((t : ℂ) + (yn n : ℂ) * Complex.I) := by
        refine integral_congr_ae ?_
        filter_upwards [(hF.memLp_slice (hyn_pos n)).coeFn_toLp, hφ.coeFn_toLp] with t ht1 ht2
        dsimp [gn, ψ] at *; rw [ht1, ht2, mul_comm]
      rw [hint_eq, hshift, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ h2piI, one_mul]
    have hyn_lim : Tendsto yn atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by simp [yn, one_div]
    have hz_lim : Tendsto (fun n : ℕ ↦ z + (yn n : ℂ) * Complex.I) atTop (𝓝 z) := by
      have hc : Continuous (fun y : ℝ ↦ z + (y : ℂ) * Complex.I) := by fun_prop
      simpa [Function.comp_def] using (hc.tendsto 0).comp hyn_lim
    have hF_cont : ContinuousAt F z :=
      (hF.differentiableOn.differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hzim)).continuousAt
    have hseq_lim : Tendsto (fun n : ℕ ↦ e (gn n) ψ) atTop
        (𝓝 ((2 * Real.pi * Complex.I) * F z)) :=
      ((hF_cont.tendsto.comp hz_lim).const_mul (2 * Real.pi * Complex.I)).congr fun n ↦
        (hseq_eq n).symm
    have hΛ_val : Λs ψ = (2 * Real.pi * Complex.I) * F z :=
      eq_of_nhds_neBot (hcl_eval.mono hseq_lim)
    have hrepr : ∫ t : ℝ, ((t : ℂ) - z)⁻¹ • (flp : ℝ → ℂ) t = Λs ψ := by
      rw [← MeasureTheory.Lp.integral_dualEquiv_symm_mul (p := p) hq1 hq_top Λs ψ]
      refine integral_congr_ae ?_
      filter_upwards [hφ.coeFn_toLp] with t ht
      dsimp [flp, e, ψ]; rw [ht, mul_comm]
    rw [hrepr, hΛ_val, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h2piI, one_mul]
  · intro z hz
    have hcz_im : (starRingEnd ℂ z).im ≠ 0 := by
      have hzim : 0 < z.im := hz; simp [hzim.ne']
    have hφ : MemLp (fun t : ℝ ↦ ((t : ℂ) - starRingEnd ℂ z)⁻¹) q volume :=
      memLp_sub_inv_of_im_ne_zero hq1 hcz_im
    let ψ : Lp ℂ q (volume : Measure ℝ) :=
      hφ.toLp (fun t : ℝ ↦ ((t : ℂ) - starRingEnd ℂ z)⁻¹)
    have hcl_eval : ClusterPt (Λs ψ) (Filter.map (fun n : ℕ ↦ e (gn n) ψ) atTop) := by
      have hev : Continuous
          (fun L : WeakDual ℂ (Lp ℂ q (volume : Measure ℝ)) ↦ WeakDual.toStrongDual L ψ) :=
        WeakBilin.eval_continuous (topDualPairing ℂ (Lp ℂ q (volume : Measure ℝ))) ψ
      have h1 := hΛ_cl.map hev.continuousAt tendsto_map
      rw [Filter.map_map] at h1
      exact h1
    have hseq_eq : ∀ n : ℕ, e (gn n) ψ = 0 := fun n ↦ by
      rw [MeasureTheory.Lp.dualEquiv_apply]
      have hshift := (uhp_cauchy_and_orthogonal_shift_of_memUHPHardy hp hp_top hF
        (hyn_pos n)).2 z hz
      have hint_eq : ∫ t : ℝ, gn n t * ψ t =
          ∫ t : ℝ, ((t : ℂ) - starRingEnd ℂ z)⁻¹ • F ((t : ℂ) + (yn n : ℂ) * Complex.I) := by
        refine integral_congr_ae ?_
        filter_upwards [(hF.memLp_slice (hyn_pos n)).coeFn_toLp, hφ.coeFn_toLp] with t ht1 ht2
        dsimp [gn, ψ] at *; rw [ht1, ht2, mul_comm]
      rw [hint_eq, hshift]
    have hseq_lim : Tendsto (fun n : ℕ ↦ e (gn n) ψ) atTop (𝓝 (0 : ℂ)) :=
      tendsto_const_nhds.congr fun n ↦ (hseq_eq n).symm
    have hΛ_val : Λs ψ = 0 := eq_of_nhds_neBot (hcl_eval.mono hseq_lim)
    rw [← hΛ_val, ← MeasureTheory.Lp.integral_dualEquiv_symm_mul (p := p) hq1 hq_top Λs ψ]
    refine integral_congr_ae ?_
    filter_upwards [hφ.coeFn_toLp] with t ht
    dsimp [flp, e, ψ]; rw [ht, mul_comm]

end ScalarWeakStar

/-! ### 5. Finite-Dimensional Boundary Trace & Kramers–Kronig Relations -/

section FiniteDimensionalBoundary

private lemma memLp_finsetSum {ι E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    (s : Finset ι) {f : ι → ℝ → E} (hf : ∀ i ∈ s, MemLp (f i) p volume) :
    MemLp (fun t : ℝ ↦ ∑ i ∈ s, f i t) p volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Finite-dimensional Hardy boundary trace and Cauchy–orthogonal representation**: for a
finite-dimensional complex normed space $E$, $1 < p < \infty$, and $F \in H^p_+(\mathbb{H}_+; E)$,
`uhpBoundaryTrace F` lies in $L^p(\mathbb{R}; E)$, equals the vertical limit $\lim_{y \to 0^+}
F(\omega + i y)$ for almost every $\omega \in \mathbb{R}$, reproduces $F$ on $\mathbb{H}_+$ via
the Cauchy integral, and is orthogonal to $(t - \overline{z})^{-1}$ for all $z \in \mathbb{H}_+$.
-/
theorem uhpBoundaryTrace_memLp_cauchy_orthogonal_of_memUHPHardy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) {F : ℂ → E} (hF : MemUHPHardy p F) :
    MemLp (uhpBoundaryTrace F) p volume ∧
      (∀ᵐ ω : ℝ ∂volume,
        Tendsto (fun y : ℝ ↦ F ((ω : ℂ) + (y : ℂ) * Complex.I)) (𝓝[>] 0)
          (𝓝 (uhpBoundaryTrace F ω))) ∧
      (∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
        F z = (2 * Real.pi * Complex.I)⁻¹ •
          ∫ t : ℝ, ((t : ℂ) - z)⁻¹ • uhpBoundaryTrace F t) ∧
      (∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
        ∫ t : ℝ, ((t : ℂ) - starRingEnd ℂ z)⁻¹ • uhpBoundaryTrace F t = 0) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let b := Module.finBasis ℂ E
  have hcoord : ∀ j : Fin (Module.finrank ℂ E),
      ∃ fj : ℝ → ℂ, MemLp fj p volume ∧
        (∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
          b.coord j (F z) = (2 * Real.pi * Complex.I)⁻¹ • ∫ t : ℝ, ((t : ℂ) - z)⁻¹ • fj t) ∧
        (∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
          ∫ t : ℝ, ((t : ℂ) - starRingEnd ℂ z)⁻¹ • fj t = 0) := fun j ↦ by
    obtain ⟨fj, hfj, _, hCj, hOj⟩ := exists_memLp_cauchy_orthogonal_of_memUHPHardy_scalar hp hp_top
      (hF.comp_continuousLinearMap (b.coord j).toContinuousLinearMap)
    exact ⟨fj, hfj, hCj, hOj⟩
  choose f hf_lp hf_C hf_O using hcoord
  let f₀ : ℝ → E := fun t ↦ ∑ j : Fin (Module.finrank ℂ E), f j t • b j
  have hf₀_lp : MemLp f₀ p volume :=
    memLp_finsetSum Finset.univ fun j _ ↦
      ((hf_lp j).norm.const_mul ‖b j‖).mono
        ((hf_lp j).aestronglyMeasurable.smul aestronglyMeasurable_const)
        (.of_forall fun t ↦ by
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
            mul_comm])
  have hsum_int : ∀ {w : ℂ}, w.im ≠ 0 →
      (∫ t : ℝ, ((t : ℂ) - w)⁻¹ • f₀ t) =
        ∑ j : Fin (Module.finrank ℂ E), (∫ t : ℝ, ((t : ℂ) - w)⁻¹ • f j t) • b j := fun {w} hw ↦ by
    have hint_j : ∀ j : Fin (Module.finrank ℂ E),
        Integrable (fun t : ℝ ↦ ((t : ℂ) - w)⁻¹ • (f j t • b j)) volume := fun j ↦ by
      have h1 := integrable_sub_inv_smul_of_memLp_local hp.le hp_top (hf_lp j) hw
      exact (h1.smul_const (b j)).congr (.of_forall fun t ↦ by dsimp; rw [mul_smul])
    calc ∫ t : ℝ, ((t : ℂ) - w)⁻¹ • f₀ t
        = ∫ t : ℝ, ∑ j : Fin (Module.finrank ℂ E), ((t : ℂ) - w)⁻¹ • (f j t • b j) := by
          refine integral_congr_ae (.of_forall fun t ↦ ?_); dsimp [f₀]; rw [Finset.smul_sum]
      _ = ∑ j : Fin (Module.finrank ℂ E), ∫ t : ℝ, ((t : ℂ) - w)⁻¹ • (f j t • b j) :=
          integral_finsetSum Finset.univ fun j _ ↦ hint_j j
      _ = ∑ j : Fin (Module.finrank ℂ E), (∫ t : ℝ, ((t : ℂ) - w)⁻¹ • f j t) • b j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← integral_smul_const]
          refine integral_congr_ae (.of_forall fun t ↦ ?_); dsimp; rw [mul_smul]
  have hC₀ : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      F z = (2 * Real.pi * Complex.I)⁻¹ • ∫ t : ℝ, ((t : ℂ) - z)⁻¹ • f₀ t := fun z hz ↦ by
    have hzim : 0 < z.im := hz
    rw [hsum_int hzim.ne', Finset.smul_sum, ← b.sum_repr (F z)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change b.coord j (F z) • b j = _
    rw [hf_C j z hz, smul_assoc]
  have hO₀ : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      ∫ t : ℝ, ((t : ℂ) - starRingEnd ℂ z)⁻¹ • f₀ t = 0 := fun z hz ↦ by
    have hcz_im : (starRingEnd ℂ z).im ≠ 0 := by
      have hzim : 0 < z.im := hz; simp [hzim.ne']
    rw [hsum_int hcz_im]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hf_O j z hz, zero_smul]
  have hkk := cauchy_orthogonal_kramersKronig_ae hp.le hp_top hf₀_lp hC₀ hO₀
  have hae : f₀ =ᵐ[volume] uhpBoundaryTrace F := by
    filter_upwards [hkk] with ω ⟨hlim, _⟩
    exact (uhpBoundaryTrace_eq_of_tendsto hlim).symm
  refine ⟨hf₀_lp.ae_eq hae, ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · filter_upwards [hkk, hae] with ω ⟨hlim, _⟩ hω
    rwa [← hω]
  · rw [hC₀ z hz]
    congr 1
    exact integral_congr_ae (hae.mono fun t ht ↦ by dsimp; rw [ht])
  · rw [← hO₀ z hz]
    exact integral_congr_ae (hae.symm.mono fun t ht ↦ by dsimp; rw [ht])

/-- **Involution-split Kramers–Kronig dispersion relations on $H^p_+(\mathbb{H}_+; E)$**: for a
finite-dimensional complex normed space $E$, $1 < p < \infty$, $F \in H^p_+(\mathbb{H}_+; E)$,
and any continuous conjugate-linear map $J \colon E \to E$, the boundary trace
$f = \mathrm{uhpBoundaryTrace}\, F$ belongs to $L^p(\mathbb{R}; E)$, equals the a.e. vertical limit
of $F$, and satisfies both standard (a.e.) and once-subtracted (at all pairs of continuity points
and a.e.) Kramers–Kronig dispersion relations under $J$. -/
theorem memUHPHardy_kramersKronig_involution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) {F : ℂ → E} (hF : MemUHPHardy p F)
    (J : E →SL[starRingEnd ℂ] E) :
    MemLp (uhpBoundaryTrace F) p volume ∧
      (∀ᵐ ω : ℝ ∂volume,
        Tendsto (fun y : ℝ ↦ F ((ω : ℂ) + (y : ℂ) * Complex.I)) (𝓝[>] 0)
          (𝓝 (uhpBoundaryTrace F ω))) ∧
      (∀ᵐ ω : ℝ ∂volume,
        HasUHPDispersionPV (fun ω' ↦ involutionIm J (uhpBoundaryTrace F ω')) ω
          (involutionRe J (uhpBoundaryTrace F ω)) ∧
        HasUHPDispersionPV (fun ω' ↦ involutionRe J (uhpBoundaryTrace F ω')) ω
          (-involutionIm J (uhpBoundaryTrace F ω))) ∧
      (∀ ω₀ ω : ℝ, ContinuousAt (uhpBoundaryTrace F) ω₀ → ContinuousAt (uhpBoundaryTrace F) ω →
        HasUHPSubtractedDispersionPV (fun ω' ↦ involutionIm J (uhpBoundaryTrace F ω')) ω₀ ω
          (involutionRe J (uhpBoundaryTrace F ω) - involutionRe J (uhpBoundaryTrace F ω₀))) ∧
      (∀ᵐ ω : ℝ ∂volume, ∀ᵐ ω₀ : ℝ ∂volume,
        HasUHPSubtractedDispersionPV (fun ω' ↦ involutionIm J (uhpBoundaryTrace F ω')) ω₀ ω
          (involutionRe J (uhpBoundaryTrace F ω) - involutionRe J (uhpBoundaryTrace F ω₀))) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  obtain ⟨hf, hlim, hC, hO⟩ :=
    uhpBoundaryTrace_memLp_cauchy_orthogonal_of_memUHPHardy hp hp_top hF
  have hae := cauchy_orthogonal_kramersKronig_ae hp.le hp_top hf hC hO
  have hann : ∀ ω : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun ω' : ℝ ↦ (ω' - ω)⁻¹ • uhpBoundaryTrace F ω')
        {ω' : ℝ | ε ≤ |ω' - ω|} volume := fun ω ↦
    eventually_mem_nhdsWithin.mono fun _ hε ↦
      integrableOn_uhpDispersionTrunc_of_memLp hp.le hp_top hf ω hε
  refine ⟨hf, hlim, ?_, ?_, ?_⟩
  · filter_upwards [hae] with ω ⟨_, hPV⟩
    exact hPV.kramersKronig_involution J (hann ω)
  · intro ω₀ ω hω₀ hω
    have hPV_ω₀ := (cauchy_orthogonal_kramersKronig_of_continuousAt hp.le hp_top hf hC hO hω₀).2
    have hPV_ω := (cauchy_orthogonal_kramersKronig_of_continuousAt hp.le hp_top hf hC hO hω).2
    exact hPV_ω.subtracted_kramersKronig_involution J hPV_ω₀ (hann ω) (hann ω₀)
  · filter_upwards [hae] with ω ⟨_, hPV_ω⟩
    filter_upwards [hae] with ω₀ ⟨_, hPV_ω₀⟩
    exact hPV_ω.subtracted_kramersKronig_involution J hPV_ω₀ (hann ω) (hann ω₀)

/-- **Scalar Kramers–Kronig dispersion relations on $H^p_+(\mathbb{H}_+; \mathbb{C})$**: for
$1 < p < \infty$ and $F \in H^p_+(\mathbb{H}_+; \mathbb{C})$, the boundary trace
$f = \mathrm{uhpBoundaryTrace}\, F$ belongs to $L^p(\mathbb{R}; \mathbb{C})$, equals the a.e.
vertical limit of $F$, and satisfies pointwise (at every continuity point, with explicit annulus
integrability) and a.e. standard and once-subtracted scalar Kramers–Kronig relations. -/
theorem memUHPHardy_kramersKronig_scalar {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤)
    {F : ℂ → ℂ} (hF : MemUHPHardy p F) :
    MemLp (uhpBoundaryTrace F) p volume ∧
      (∀ᵐ ω : ℝ ∂volume,
        Tendsto (fun y : ℝ ↦ F ((ω : ℂ) + (y : ℂ) * Complex.I)) (𝓝[>] 0)
          (𝓝 (uhpBoundaryTrace F ω))) ∧
      (∀ ω : ℝ, ContinuousAt (uhpBoundaryTrace F) ω →
        HasUHPDispersionPV (fun ω' ↦ (uhpBoundaryTrace F ω').im) ω (uhpBoundaryTrace F ω).re ∧
        HasUHPDispersionPV (fun ω' ↦ (uhpBoundaryTrace F ω').re) ω
          (-(uhpBoundaryTrace F ω).im) ∧
        ∀ ε : ℝ, 0 < ε →
          IntegrableOn (fun ω' : ℝ ↦ (ω' - ω)⁻¹ • (uhpBoundaryTrace F ω').im)
            {ω' : ℝ | ε ≤ |ω' - ω|} volume) ∧
      (∀ᵐ ω : ℝ ∂volume,
        HasUHPDispersionPV (fun ω' ↦ (uhpBoundaryTrace F ω').im) ω (uhpBoundaryTrace F ω).re ∧
        HasUHPDispersionPV (fun ω' ↦ (uhpBoundaryTrace F ω').re) ω
          (-(uhpBoundaryTrace F ω).im)) ∧
      (∀ ω₀ ω : ℝ, ContinuousAt (uhpBoundaryTrace F) ω₀ → ContinuousAt (uhpBoundaryTrace F) ω →
        HasUHPSubtractedDispersionPV (fun ω' ↦ (uhpBoundaryTrace F ω').im) ω₀ ω
          ((uhpBoundaryTrace F ω).re - (uhpBoundaryTrace F ω₀).re)) ∧
      (∀ᵐ ω : ℝ ∂volume, ∀ᵐ ω₀ : ℝ ∂volume,
        HasUHPSubtractedDispersionPV (fun ω' ↦ (uhpBoundaryTrace F ω').im) ω₀ ω
          ((uhpBoundaryTrace F ω).re - (uhpBoundaryTrace F ω₀).re)) := by
  obtain ⟨hf, hlim, hC, hO⟩ :=
    uhpBoundaryTrace_memLp_cauchy_orthogonal_of_memUHPHardy hp hp_top hF
  have hae := cauchy_orthogonal_kramersKronig_ae hp.le hp_top hf hC hO
  have hf_im : MemLp (fun ω' : ℝ ↦ (uhpBoundaryTrace F ω').im) p volume :=
    hf.mono (Complex.continuous_im.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (.of_forall fun ω' ↦ by rw [Real.norm_eq_abs]; exact Complex.abs_im_le_norm _)
  have hann : ∀ ω : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun ω' : ℝ ↦ (ω' - ω)⁻¹ • uhpBoundaryTrace F ω')
        {ω' : ℝ | ε ≤ |ω' - ω|} volume := fun ω ↦
    eventually_mem_nhdsWithin.mono fun _ hε ↦
      integrableOn_uhpDispersionTrunc_of_memLp hp.le hp_top hf ω hε
  refine ⟨hf, hlim, ?_, ?_, ?_, ?_⟩
  · intro ω hω
    have hPV := (cauchy_orthogonal_kramersKronig_of_continuousAt hp.le hp_top hf hC hO hω).2
    obtain ⟨h1, h2⟩ := hPV.kramersKronig_scalar (hann ω)
    exact ⟨h1, h2, fun ε hε ↦ integrableOn_uhpDispersionTrunc_of_memLp hp.le hp_top hf_im ω hε⟩
  · filter_upwards [hae] with ω ⟨_, hPV⟩
    exact hPV.kramersKronig_scalar (hann ω)
  · intro ω₀ ω hω₀ hω
    have hPV_ω₀ := (cauchy_orthogonal_kramersKronig_of_continuousAt hp.le hp_top hf hC hO hω₀).2
    have hPV_ω := (cauchy_orthogonal_kramersKronig_of_continuousAt hp.le hp_top hf hC hO hω).2
    exact hPV_ω.subtracted_kramersKronig_scalar hPV_ω₀ (hann ω) (hann ω₀)
  · filter_upwards [hae] with ω ⟨_, hPV_ω⟩
    filter_upwards [hae] with ω₀ ⟨_, hPV_ω₀⟩
    exact hPV_ω.subtracted_kramersKronig_scalar hPV_ω₀ (hann ω) (hann ω₀)

end FiniteDimensionalBoundary

/-! ### 6. Inverse-Decay Criterion for $H^2_+(\mathbb{H}_+; E)$ -/

section H2Criterion

/-- **Inverse-decay $H^2_+$ criterion**: if $F \colon \mathbb{C} \to E$ is continuous on the closed
upper half-plane $\{\mathrm{Im}\, w \ge 0\}$, holomorphic on $\mathbb{H}_+$, and satisfies
$\|F(w)\| \le C / \|w\|$ for all $w$ with $\mathrm{Im}\, w \ge 0$ and $\|w\| \ge R$, then
$F \in H^2_+(\mathbb{H}_+; E)$ and `uhpBoundaryTrace F ω = F ω` for every $\omega \in \mathbb{R}$.
-/
theorem memUHPHardy_two_of_continuousOn_closedUHP_inv_decay
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : ℂ → E}
    (hcont : ContinuousOn F {w : ℂ | 0 ≤ w.im})
    (hdiff : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet)
    (hdecay : ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧
      ∀ w : ℂ, 0 ≤ w.im → R ≤ ‖w‖ → ‖F w‖ ≤ C / ‖w‖) :
    MemUHPHardy 2 F ∧ ∀ ω : ℝ, uhpBoundaryTrace F ω = F (ω : ℂ) := by
  rw [memUHPHardy_iff]
  refine ⟨⟨hdiff, ?_⟩, fun ω ↦
    uhpBoundaryTrace_of_continuousWithinAt (hcont (ω : ℂ) (by simp))⟩
  obtain ⟨C, R, hC, hR, hbd⟩ := hdecay
  let K : Set ℂ := {w : ℂ | 0 ≤ w.im} ∩ Metric.closedBall 0 R
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R).inter_left (isClosed_le continuous_const Complex.continuous_im)
  have hK_ne : K.Nonempty := ⟨0, by simp [K, hR.le]⟩
  obtain ⟨w₀, _, hw₀_max⟩ := hK_comp.exists_isMaxOn hK_ne
    (hcont.norm.mono Set.inter_subset_left)
  set M : ℝ := ‖F w₀‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  set B : ℝ := max (M * (1 + R)) (C * (1 + R⁻¹))
  have hB_nn : 0 ≤ B := le_trans (by positivity) (le_max_left _ _)
  have hB_bd : ∀ w : ℂ, 0 ≤ w.im → ‖F w‖ ≤ B / (1 + |w.re|) := fun w hw ↦ by
    have hpos : 0 < 1 + |w.re| := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
    rw [le_div_iff₀ hpos]
    rcases le_total ‖w‖ R with hle | hge
    · have hwK : w ∈ K := ⟨hw, by simpa [Metric.mem_closedBall, dist_zero_right] using hle⟩
      have h1 : ‖F w‖ ≤ M := hw₀_max hwK
      have h2 : 1 + |w.re| ≤ 1 + R := by linarith [Complex.abs_re_le_norm w]
      exact (mul_le_mul h1 h2 hpos.le hM_nn).trans (le_max_left _ _)
    · have hw_pos : 0 < ‖w‖ := hR.trans_le hge
      have h1 : ‖F w‖ ≤ C / ‖w‖ := hbd w hw hge
      have h2 : 1 + |w.re| ≤ (1 + R⁻¹) * ‖w‖ := by
        have hre : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
        have hinv : 1 ≤ R⁻¹ * ‖w‖ := by rw [inv_mul_eq_div, one_le_div hR]; exact hge
        nlinarith
      calc ‖F w‖ * (1 + |w.re|)
          ≤ (C / ‖w‖) * ((1 + R⁻¹) * ‖w‖) := mul_le_mul h1 h2 hpos.le (by positivity)
        _ = C * (1 + R⁻¹) := by field_simp [hw_pos.ne']
        _ ≤ B := le_max_right _ _
  let L : ℝ≥0∞ := (ENNReal.ofReal (B ^ 2 * Real.pi)) ^ (1 / (2 : ℝ))
  have hL_lt : L < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  refine (uhpHardyENorm_le_iff.mpr fun y hy ↦ ?_).trans_lt hL_lt
  have hcont_y : Continuous (fun x : ℝ ↦ F ((x : ℂ) + (y : ℂ) * Complex.I)) :=
    hcont.comp_continuous (by fun_prop) fun x ↦ by simpa using hy.le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hcont_y.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hint_eq : ENNReal.ofReal (B ^ 2 * Real.pi) =
      ∫⁻ x : ℝ, ENNReal.ofReal (B ^ 2 * (1 + x ^ 2)⁻¹) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_inv_one_add_sq.const_mul (B ^ 2))
      (.of_forall fun _ ↦ by positivity), integral_const_mul, integral_univ_inv_one_add_sq]
  rw [hint_eq]
  refine lintegral_mono fun x ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity), Real.rpow_two]
  refine ENNReal.ofReal_le_ofReal ?_
  have hle := hB_bd ((x : ℂ) + (y : ℂ) * Complex.I) (by simpa using hy.le)
  have hre : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
  rw [hre] at hle
  have hpos : 0 < 1 + |x| := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
  have hsq_le : 1 + x ^ 2 ≤ (1 + |x|) ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
  calc ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2
      ≤ (B / (1 + |x|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = B ^ 2 * ((1 + |x|) ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]
    _ ≤ B ^ 2 * (1 + x ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsq_le) (sq_nonneg B)

end H2Criterion

end Complex
