/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hyperbolic.SingularPerturbation.LinearDichotomy
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import PaperLib.Dynamics.SingularPerturbation.SlowlyVaryingDichotomy
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.Gronwall

/-!
# Normally Hyperbolic Critical Manifolds and Uniform Exponential Dichotomy

Roughness, projection continuity, and uniform exponential dichotomy across compact normally
hyperbolic critical manifolds $M_0 \subseteq \{f(x, y, 0) = 0\}$ for singularly perturbed
fast--slow ODE systems $x' = f(x, y, \varepsilon)$, $y' = \varepsilon g(x, y, \varepsilon)$
(Fenichel 1979, Sections 5--6; Jones 1995; Coppel 1978):

1. **Riccati--Sylvester roughness and Lipschitz projections (`HasLinearExpDichotomy.perturb`)**:
   for any operator $B$ close to $A_0$ on a real Banach space, an explicit Bochner-integral
   Sylvester inverse and Banach fixed-point contraction produce an intertwining continuous linear
   equivalence $J_B \in \mathrm{GL}(E_f)$ and Lipschitz-varying commuting dichotomy projection
   $P_B = J_B P_0 J_B^{-1}$ with uniform exponential dichotomy bounds.
2. **Compact uniform exponential dichotomy and spectral gap (`HasUniformExpDichotomy`,
   `IsCompactNormallyHyperbolicCritical`, `exists_uniformExpDichotomy_of_compact`,
   `exists_uniformSpectralGap_of_compact`, `tfae_compact_normallyHyperbolic_dichotomy`)**:
   equivalence on compact sets between pointwise absence of purely imaginary eigenvalues, a uniform
   spectral gap off the imaginary axis, and a uniform exponential dichotomy with continuous
   commuting spectral projections.
3. **Fiber-dimension constancy (`HasUniformExpDichotomy.finrank_range_eq_of_isPreconnected`)**:
   constancy of the stable fiber dimension $\dim_{\mathbb{R}} \mathrm{range}(P(y))$ across every
   preconnected subset of $K$.
4. **Compact critical-manifold specialization
   (`exists_uniformExpDichotomy_of_compactNormallyHyperbolicCritical`)**: uniform exponential
   dichotomy and spectral gap for $y \mapsto D_x f(h_0(y), y, 0)$ along any compact normally
   hyperbolic critical manifold base $K_s \subseteq U_s$.

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations (in `PaperLib.Dynamics.Hyperbolic.SingularPerturbation`)

* `HasLinearExpDichotomy.perturb`.
* `HasUniformExpDichotomy`, `IsCompactNormallyHyperbolicCritical`.
* `exists_uniformExpDichotomy_of_compact`, `exists_uniformSpectralGap_of_compact`,
  `tfae_compact_normallyHyperbolic_dichotomy`,
  `HasUniformExpDichotomy.finrank_range_eq_of_isPreconnected`,
  `exists_uniformExpDichotomy_of_compactNormallyHyperbolicCritical`.

## References

* N. Fenichel, *Geometric singular perturbation theory for ordinary differential equations*,
  J. Differential Equations **31** (1979), 53--98, Sections 5--6.
  DOI: `10.1016/0022-0396(79)90152-9`.
* C. K. R. T. Jones, *Geometric singular perturbation theory*, in *Dynamical Systems*
  (Montecatini Terme, 1994), Lecture Notes in Math. **1609**, Springer, Berlin, 1995, pp. 44--118.
  DOI: `10.1007/bfb0095239`.
* W. A. Coppel, *Dichotomies in Stability Theory*, Lecture Notes in Math. **629**,
  Springer-Verlag, Berlin, 1978. DOI: `10.1007/bfb0067780`, ISBN: `978-3-540-08536-2`.
-/

public section

namespace PaperLib.Dynamics.Hyperbolic.SingularPerturbation

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

/-! ### Section 1: Riccati--Sylvester roughness and Lipschitz projections -/

section Roughness

variable {Ef : Type*} [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]

private lemma opNorm_exp_comp_proj_le {A P : Ef →L[ℝ] Ef} {K α : ℝ}
    (h : HasLinearExpDichotomy A P K α) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • A) * P‖ ≤ K * Real.exp (-α * t) := by
  have hK0 : 0 ≤ K := by linarith [h.1]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simpa [mul_apply_eq_comp] using h.stable_bound ht v

private lemma opNorm_exp_neg_comp_compl_le {A P : Ef →L[ℝ] Ef} {K α : ℝ}
    (h : HasLinearExpDichotomy A P K α) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp ((-t) • A) * (1 - P)‖ ≤ K * Real.exp (-α * t) := by
  have hK0 : 0 ≤ K := by linarith [h.1]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have h1 := h.unstable_bound (neg_nonpos.mpr ht) v
  rw [show α * (-t) = -α * t by ring] at h1
  simpa [mul_apply_eq_comp] using h1

private lemma exists_riccati_graph_solution [CompleteSpace Ef]
    {A₀ P₀ : Ef →L[ℝ] Ef} {K₀ α₀ : ℝ}
    (h₀ : HasLinearExpDichotomy A₀ P₀ K₀ α₀)
    {E : Ef →L[ℝ] Ef} (hE : (K₀ ^ 2 / (2 * α₀)) * ‖E‖ ≤ 1 / 8) :
    let Q₀ : Ef →L[ℝ] Ef := 1 - P₀
    ∃ S : Ef →L[ℝ] Ef, Q₀ * S * P₀ = S ∧ ‖S‖ ≤ 2 * (K₀ ^ 2 / (2 * α₀)) * ‖E‖ ∧
      Q₀ * (A₀ + E) * (P₀ + S) = S * P₀ * (A₀ + E) * (P₀ + S) := by
  intro Q₀
  let +nondep : NormedAlgebra ℚ (Ef →L[ℝ] Ef) := .restrictScalars ℚ ℝ _
  have hK₀ : 0 < K₀ := by linarith [h₀.1]
  have hα₀ : 0 < α₀ := h₀.rate_pos
  have hP₀_idem : P₀ * P₀ = P₀ := h₀.isIdempotentElem.eq
  have hQ₀_idem : Q₀ * Q₀ = Q₀ := h₀.neg.isIdempotentElem.eq
  have hQ₀P₀ : Q₀ * P₀ = 0 := by simp [Q₀, sub_mul, one_mul, hP₀_idem]
  have hP₀Q₀ : P₀ * Q₀ = 0 := by simp [Q₀, mul_sub, mul_one, hP₀_idem]
  have hcomm_Q : Commute A₀ Q₀ := Commute.one_right A₀ |>.sub_right h₀.commute
  let Cψ : ℝ := K₀ ^ 2 / (2 * α₀)
  have hCψ_pos : 0 < Cψ := by positivity
  let g : (Ef →L[ℝ] Ef) → ℝ → (Ef →L[ℝ] Ef) :=
    fun M t ↦ (NormedSpace.exp ((-t) • A₀) * Q₀) * M * (NormedSpace.exp (t • A₀) * P₀)
  let Ψ : (Ef →L[ℝ] Ef) → (Ef →L[ℝ] Ef) := fun M ↦ ∫ t in Ioi (0 : ℝ), g M t
  have hg_cont : ∀ M : Ef →L[ℝ] Ef, Continuous (g M) := fun M ↦ by
    have h1 : Continuous fun t : ℝ ↦ NormedSpace.exp ((-t) • A₀) :=
      NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)
    have h2 : Continuous fun t : ℝ ↦ NormedSpace.exp (t • A₀) :=
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    exact ((h1.mul continuous_const).mul continuous_const).mul (h2.mul continuous_const)
  have hg_norm : ∀ (M : Ef →L[ℝ] Ef) {t : ℝ}, 0 ≤ t →
      ‖g M t‖ ≤ K₀ ^ 2 * ‖M‖ * Real.exp (-(2 * α₀) * t) := fun M t ht ↦ by
    have h1 := opNorm_exp_neg_comp_compl_le h₀ ht
    have h2 := opNorm_exp_comp_proj_le h₀ ht
    calc ‖g M t‖
        ≤ ‖NormedSpace.exp ((-t) • A₀) * Q₀‖ * ‖M‖ * ‖NormedSpace.exp (t • A₀) * P₀‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (K₀ * Real.exp (-α₀ * t)) * ‖M‖ * (K₀ * Real.exp (-α₀ * t)) := by gcongr
      _ = K₀ ^ 2 * ‖M‖ * (Real.exp (-α₀ * t) * Real.exp (-α₀ * t)) := by ring
      _ = K₀ ^ 2 * ‖M‖ * Real.exp (-(2 * α₀) * t) := by
          rw [← Real.exp_add]; congr 2; ring
  have hg_int : ∀ M : Ef →L[ℝ] Ef, IntegrableOn (g M) (Ioi (0 : ℝ)) := fun M ↦ by
    have hdom : IntegrableOn (fun t : ℝ ↦ K₀ ^ 2 * ‖M‖ * Real.exp (-(2 * α₀) * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
    exact hdom.mono' (hg_cont M).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ hg_norm M (le_of_lt ht))
  have hΨ_norm : ∀ M : Ef →L[ℝ] Ef, ‖Ψ M‖ ≤ Cψ * ‖M‖ := fun M ↦ by
    have h1 : ‖Ψ M‖ ≤ ∫ t in Ioi (0 : ℝ), ‖g M t‖ := norm_integral_le_integral_norm _
    have h2 : ∫ t in Ioi (0 : ℝ), ‖g M t‖ ≤
        ∫ t in Ioi (0 : ℝ), K₀ ^ 2 * ‖M‖ * Real.exp (-(2 * α₀) * t) :=
      integral_mono_of_nonneg (ae_of_all _ fun t ↦ norm_nonneg _)
        ((integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ hg_norm M (le_of_lt ht))
    have h3 : ∫ t in Ioi (0 : ℝ), K₀ ^ 2 * ‖M‖ * Real.exp (-(2 * α₀) * t) = Cψ * ‖M‖ := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
      simp only [Cψ, mul_zero, Real.exp_zero]
      field_simp [hα₀.ne']
    exact h1.trans (h2.trans_eq h3)
  have hΨ_sub : ∀ M₁ M₂ : Ef →L[ℝ] Ef, Ψ M₁ - Ψ M₂ = Ψ (M₁ - M₂) := fun M₁ M₂ ↦ by
    rw [← integral_sub (hg_int M₁) (hg_int M₂)]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp [g, mul_sub, sub_mul]
  have hΨ_proj : ∀ M : Ef →L[ℝ] Ef, Q₀ * Ψ M * P₀ = Ψ M := fun M ↦ by
    have hleft : Q₀ * Ψ M = ∫ t in Ioi (0 : ℝ), Q₀ * g M t := by
      simpa using ((ContinuousLinearMap.mul ℝ (Ef →L[ℝ] Ef) Q₀).integral_comp_comm (hg_int M)).symm
    have hright : (Q₀ * Ψ M) * P₀ = ∫ t in Ioi (0 : ℝ), (Q₀ * g M t) * P₀ := by
      have hintQ : IntegrableOn (fun t ↦ Q₀ * g M t) (Ioi (0 : ℝ)) :=
        (ContinuousLinearMap.mul ℝ (Ef →L[ℝ] Ef) Q₀).integrable_comp (hg_int M)
      rw [hleft]
      simpa using
        (((ContinuousLinearMap.mul ℝ (Ef →L[ℝ] Ef)).flip P₀).integral_comp_comm hintQ).symm
    rw [hright]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    have hcQ := (commute_exp_smul hcomm_Q (-t)).eq
    calc Q₀ * g M t * P₀
        = (Q₀ * NormedSpace.exp ((-t) • A₀) * Q₀) * M *
            (NormedSpace.exp (t • A₀) * (P₀ * P₀)) := by simp only [g, mul_assoc]
      _ = (NormedSpace.exp ((-t) • A₀) * (Q₀ * Q₀)) * M *
            (NormedSpace.exp (t • A₀) * P₀) := by rw [← hcQ, hP₀_idem]; simp only [mul_assoc]
      _ = g M t := by rw [hQ₀_idem]
  have hΨ_sylvester : ∀ M : Ef →L[ℝ] Ef, A₀ * Ψ M - Ψ M * A₀ = Q₀ * M * P₀ := fun M ↦ by
    have hg_deriv : ∀ t : ℝ, HasDerivAt (g M) (-A₀ * g M t + g M t * A₀) t := fun t ↦ by
      have he1 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • A₀))
          ((-A₀) * NormedSpace.exp ((-t) • A₀)) t := by
        have h1 := hasDerivAt_exp_smul_const' (-A₀) t
        have hfun : (fun r : ℝ ↦ NormedSpace.exp (r • (-A₀))) =
            (fun r : ℝ ↦ NormedSpace.exp ((-r) • A₀)) := by
          ext r; rw [smul_neg, ← neg_smul]
        rw [hfun, show t • (-A₀) = (-t) • A₀ by rw [smul_neg, ← neg_smul]] at h1
        exact h1
      have he2 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A₀))
          (NormedSpace.exp (t • A₀) * A₀) t := hasDerivAt_exp_smul_const A₀ t
      have hleft := ((he1.mul_const Q₀).mul_const M)
      have hright : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A₀) * P₀)
          (NormedSpace.exp (t • A₀) * P₀ * A₀) t := by
        refine (he2.mul_const P₀).congr_deriv ?_
        rw [mul_assoc, h₀.commute.eq, ← mul_assoc]
      refine (hleft.mul hright).congr_deriv ?_
      simp only [g, mul_assoc]
    have hftc : ∀ T : ℝ, 0 ≤ T →
        g M T - g M 0 =
          (-A₀) * (∫ t in (0 : ℝ)..T, g M t) + (∫ t in (0 : ℝ)..T, g M t) * A₀ := fun T _ ↦ by
      have hint_d : IntervalIntegrable (fun t ↦ -A₀ * g M t + g M t * A₀) volume 0 T :=
        ((continuous_const.mul (hg_cont M)).add
          ((hg_cont M).mul continuous_const)).intervalIntegrable 0 T
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg_deriv t) hint_d
      have hi : IntervalIntegrable (g M) volume 0 T := (hg_cont M).intervalIntegrable 0 T
      have hi1 : IntervalIntegrable (fun t ↦ (-A₀) * g M t) volume 0 T :=
        (continuous_const.mul (hg_cont M)).intervalIntegrable 0 T
      have hi2 : IntervalIntegrable (fun t ↦ g M t * A₀) volume 0 T :=
        ((hg_cont M).mul continuous_const).intervalIntegrable 0 T
      have h2 : ∫ t in (0 : ℝ)..T, (-A₀ * g M t + g M t * A₀) =
          (-A₀) * (∫ t in (0 : ℝ)..T, g M t) + (∫ t in (0 : ℝ)..T, g M t) * A₀ := by
        rw [intervalIntegral.integral_add hi1 hi2]
        have hl := (ContinuousLinearMap.mul ℝ (Ef →L[ℝ] Ef) (-A₀)).intervalIntegral_comp_comm hi
        have hr := ((ContinuousLinearMap.mul ℝ (Ef →L[ℝ] Ef)).flip A₀).intervalIntegral_comp_comm hi
        simpa using congrArg₂ (· + ·) hl hr
      exact h1.symm.trans h2
    have htend_I : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, g M t) atTop (𝓝 (Ψ M)) :=
      intervalIntegral_tendsto_integral_Ioi 0 (hg_int M) tendsto_id
    have htend_g : Tendsto (fun T : ℝ ↦ g M T) atTop (𝓝 0) := by
      have h0 : Tendsto (fun T : ℝ ↦ K₀ ^ 2 * ‖M‖ * Real.exp (-(2 * α₀) * T)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (by linarith : -(2 * α₀) < 0))).const_mul
          (K₀ ^ 2 * ‖M‖)
      exact squeeze_zero_norm' (eventually_atTop.mpr ⟨0, fun T hT ↦ hg_norm M hT⟩) h0
    have htend_lhs : Tendsto (fun T : ℝ ↦ g M T - g M 0) atTop (𝓝 (0 - g M 0)) :=
      htend_g.sub tendsto_const_nhds
    have htend_rhs : Tendsto
        (fun T : ℝ ↦ (-A₀) * (∫ t in (0 : ℝ)..T, g M t) + (∫ t in (0 : ℝ)..T, g M t) * A₀)
        atTop (𝓝 ((-A₀) * Ψ M + Ψ M * A₀)) :=
      ((continuous_const.mul continuous_id).continuousAt.tendsto.comp htend_I).add
        ((continuous_id.mul continuous_const).continuousAt.tendsto.comp htend_I)
    have heq_lim : 0 - g M 0 = (-A₀) * Ψ M + Ψ M * A₀ :=
      tendsto_nhds_unique htend_lhs
        (htend_rhs.congr' (eventually_atTop.mpr ⟨0, fun T hT ↦ (hftc T hT).symm⟩))
    have hg0 : g M 0 = Q₀ * M * P₀ := by simp [g]
    rw [hg0, zero_sub] at heq_lim
    have : -(Q₀ * M * P₀) = -(A₀ * Ψ M - Ψ M * A₀) := by
      simpa [neg_mul, sub_eq_add_neg, add_comm] using heq_lim
    exact (neg_inj.mp this).symm
  let Bset : Set (Ef →L[ℝ] Ef) := {S | Q₀ * S * P₀ = S ∧ ‖S‖ ≤ 1 / 4}
  let Φ : (Ef →L[ℝ] Ef) → (Ef →L[ℝ] Ef) := fun S ↦ -(Ψ (E + E * S - S * E - S * E * S))
  have hB_closed : IsClosed Bset :=
    (isClosed_eq ((continuous_const.mul continuous_id).mul continuous_const) continuous_id).inter
      (isClosed_le continuous_norm continuous_const)
  have h0_mem : (0 : Ef →L[ℝ] Ef) ∈ Bset := ⟨by simp, by norm_num⟩
  have hΦ_norm : ∀ S ∈ Bset, ‖Φ S‖ ≤ 2 * Cψ * ‖E‖ := fun S hS ↦ by
    have hSn : ‖S‖ ≤ 1 / 4 := hS.2
    have hSn0 : 0 ≤ ‖S‖ := norm_nonneg S
    have hM_bd : ‖E + E * S - S * E - S * E * S‖ ≤ 2 * ‖E‖ := by
      have h1 := norm_mul_le E S
      have h2 := norm_mul_le S E
      have h3 := (norm_mul_le (S * E) S).trans (mul_le_mul_of_nonneg_right h2 hSn0)
      have htri : ‖E + E * S - S * E - S * E * S‖ ≤
          ‖E‖ + ‖E * S‖ + ‖S * E‖ + ‖S * E * S‖ := by
        calc _ ≤ ‖E + E * S - S * E‖ + ‖S * E * S‖ := norm_sub_le _ _
          _ ≤ (‖E + E * S‖ + ‖S * E‖) + ‖S * E * S‖ := by gcongr; exact norm_sub_le _ _
          _ ≤ (‖E‖ + ‖E * S‖ + ‖S * E‖) + ‖S * E * S‖ := by gcongr; exact norm_add_le _ _
      have hpoly : 1 + 2 * ‖S‖ + ‖S‖ ^ 2 ≤ 2 := by nlinarith
      have hE0 : 0 ≤ ‖E‖ := norm_nonneg E
      nlinarith
    calc ‖Φ S‖ = ‖Ψ (E + E * S - S * E - S * E * S)‖ := norm_neg _
      _ ≤ Cψ * (2 * ‖E‖) := (hΨ_norm _).trans (mul_le_mul_of_nonneg_left hM_bd hCψ_pos.le)
      _ = 2 * Cψ * ‖E‖ := by ring
  have hΦ_maps : MapsTo Φ Bset Bset := fun S hS ↦
    ⟨by simp only [Φ, mul_neg, neg_mul, hΨ_proj], (hΦ_norm S hS).trans (by linarith)⟩
  have hΦ_lip : ∀ S₁ ∈ Bset, ∀ S₂ ∈ Bset, ‖Φ S₁ - Φ S₂‖ ≤ (1 / 2 : ℝ) * ‖S₁ - S₂‖ := by
    intro S₁ hS₁ S₂ hS₂
    have hdiff : Φ S₁ - Φ S₂ =
        -Ψ (E * (S₁ - S₂) - (S₁ - S₂) * E - (S₁ - S₂) * E * S₁ - S₂ * E * (S₁ - S₂)) := by
      have h1 : Φ S₁ - Φ S₂ = -(Ψ (E + E * S₁ - S₁ * E - S₁ * E * S₁) -
          Ψ (E + E * S₂ - S₂ * E - S₂ * E * S₂)) := by simp [Φ]; abel
      rw [h1, hΨ_sub]; congr 2; noncomm_ring
    rw [hdiff, norm_neg]
    have hM_bd : ‖E * (S₁ - S₂) - (S₁ - S₂) * E - (S₁ - S₂) * E * S₁ - S₂ * E * (S₁ - S₂)‖ ≤
        3 * ‖E‖ * ‖S₁ - S₂‖ := by
      have hE0 : 0 ≤ ‖E‖ := norm_nonneg E
      have hD0 : 0 ≤ ‖S₁ - S₂‖ := norm_nonneg _
      have h1 := norm_mul_le E (S₁ - S₂)
      have h2 := norm_mul_le (S₁ - S₂) E
      have h3 : ‖(S₁ - S₂) * E * S₁‖ ≤ (1 / 4 : ℝ) * ‖E‖ * ‖S₁ - S₂‖ := by
        calc ‖(S₁ - S₂) * E * S₁‖
            ≤ ‖(S₁ - S₂) * E‖ * ‖S₁‖ := norm_mul_le _ _
          _ ≤ (‖S₁ - S₂‖ * ‖E‖) * (1 / 4 : ℝ) := by gcongr; exact hS₁.2
          _ = (1 / 4 : ℝ) * ‖E‖ * ‖S₁ - S₂‖ := by ring
      have h4 : ‖S₂ * E * (S₁ - S₂)‖ ≤ (1 / 4 : ℝ) * ‖E‖ * ‖S₁ - S₂‖ := by
        calc ‖S₂ * E * (S₁ - S₂)‖
            ≤ ‖S₂ * E‖ * ‖S₁ - S₂‖ := norm_mul_le _ _
          _ ≤ (‖S₂‖ * ‖E‖) * ‖S₁ - S₂‖ := by gcongr; exact norm_mul_le _ _
          _ ≤ ((1 / 4 : ℝ) * ‖E‖) * ‖S₁ - S₂‖ := by gcongr; exact hS₂.2
      have htri : ‖E * (S₁ - S₂) - (S₁ - S₂) * E - (S₁ - S₂) * E * S₁ - S₂ * E * (S₁ - S₂)‖ ≤
          ‖E * (S₁ - S₂)‖ + ‖(S₁ - S₂) * E‖ + ‖(S₁ - S₂) * E * S₁‖ + ‖S₂ * E * (S₁ - S₂)‖ := by
        calc _ ≤ ‖E * (S₁ - S₂) - (S₁ - S₂) * E - (S₁ - S₂) * E * S₁‖ + ‖S₂ * E * (S₁ - S₂)‖ :=
              norm_sub_le _ _
          _ ≤ (‖E * (S₁ - S₂) - (S₁ - S₂) * E‖ + ‖(S₁ - S₂) * E * S₁‖) +
                ‖S₂ * E * (S₁ - S₂)‖ := by gcongr; exact norm_sub_le _ _
          _ ≤ (‖E * (S₁ - S₂)‖ + ‖(S₁ - S₂) * E‖ + ‖(S₁ - S₂) * E * S₁‖) +
                ‖S₂ * E * (S₁ - S₂)‖ := by gcongr; exact norm_sub_le _ _
      nlinarith
    calc ‖Ψ (E * (S₁ - S₂) - (S₁ - S₂) * E - (S₁ - S₂) * E * S₁ - S₂ * E * (S₁ - S₂))‖
        ≤ Cψ * (3 * ‖E‖ * ‖S₁ - S₂‖) :=
          (hΨ_norm _).trans (mul_le_mul_of_nonneg_left hM_bd hCψ_pos.le)
      _ = (3 * (Cψ * ‖E‖)) * ‖S₁ - S₂‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖S₁ - S₂‖ := by gcongr; linarith
  have : CompleteSpace Bset := hB_closed.completeSpace_coe
  have : Nonempty Bset := ⟨⟨0, h0_mem⟩⟩
  let Φ_sub : Bset → Bset := fun x ↦ ⟨Φ x.1, hΦ_maps x.2⟩
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) Φ_sub := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    simpa [Subtype.dist_eq, dist_eq_norm] using hΦ_lip x.1 x.2 y.1 y.2
  let S : Ef →L[ℝ] Ef := (hcontr.fixedPoint Φ_sub).1
  have hS_mem : S ∈ Bset := (hcontr.fixedPoint Φ_sub).2
  have hS_fix : Φ S = S := congrArg Subtype.val hcontr.fixedPoint_isFixedPt
  refine ⟨S, hS_mem.1, hS_fix ▸ hΦ_norm S hS_mem, ?_⟩
  have hSP : S * P₀ = S := by
    calc S * P₀ = Q₀ * S * (P₀ * P₀) := by rw [← mul_assoc, hS_mem.1]
      _ = S := by rw [hP₀_idem, hS_mem.1]
  have hQS : Q₀ * S = S := by
    calc Q₀ * S = Q₀ * (Q₀ * S * P₀) := by rw [hS_mem.1]
      _ = (Q₀ * Q₀) * S * P₀ := by simp only [mul_assoc]
      _ = S := by rw [hQ₀_idem, hS_mem.1]
  have hPS : P₀ * S = 0 := by rw [← hQS, ← mul_assoc, hP₀Q₀, zero_mul]
  have hsylv : A₀ * S - S * A₀ = -(Q₀ * (E + E * S - S * E - S * E * S) * P₀) := by
    have h1 := hΨ_sylvester (E + E * S - S * E - S * E * S)
    have h2 : Ψ (E + E * S - S * E - S * E * S) = -S := by
      simpa [Φ] using congrArg Neg.neg hS_fix
    rw [h2] at h1
    exact neg_eq_iff_eq_neg.mp (by simpa [mul_neg, neg_mul, sub_eq_add_neg, add_comm] using h1)
  have hQAP : Q₀ * A₀ * P₀ = 0 := by rw [← hcomm_Q.eq, mul_assoc, hQ₀P₀, mul_zero]
  have hQAS : Q₀ * A₀ * S = A₀ * S := by rw [← hcomm_Q.eq, mul_assoc, hQS]
  have hSPAP : S * P₀ * A₀ * P₀ = S * A₀ := by
    calc S * P₀ * A₀ * P₀ = S * A₀ * P₀ := by rw [hSP]
      _ = S * (A₀ * P₀) := by rw [mul_assoc]
      _ = S * (P₀ * A₀) := by rw [h₀.commute.eq]
      _ = (S * P₀) * A₀ := by rw [mul_assoc]
      _ = S * A₀ := by rw [hSP]
  have hSPAS : S * P₀ * A₀ * S = 0 := by
    calc S * P₀ * A₀ * S = S * (P₀ * A₀) * S := by simp only [mul_assoc]
      _ = S * (A₀ * P₀) * S := by rw [← h₀.commute.eq]
      _ = S * A₀ * (P₀ * S) := by simp only [mul_assoc]
      _ = 0 := by rw [hPS, mul_zero]
  have hQEP : Q₀ * (E + E * S - S * E - S * E * S) * P₀ =
      Q₀ * E * P₀ + Q₀ * E * S - S * E * P₀ - S * E * S := by
    calc Q₀ * (E + E * S - S * E - S * E * S) * P₀
        = Q₀ * E * P₀ + Q₀ * E * (S * P₀) - (Q₀ * S) * E * P₀ - (Q₀ * S) * E * (S * P₀) := by
            noncomm_ring
      _ = Q₀ * E * P₀ + Q₀ * E * S - S * E * P₀ - S * E * S := by rw [hQS, hSP]
  have hRHS : S * P₀ * (A₀ + E) * (P₀ + S) = S * A₀ + S * E * P₀ + S * E * S := by
    have : S * P₀ * (A₀ + E) * (P₀ + S) =
        S * P₀ * A₀ * P₀ + S * P₀ * A₀ * S + S * P₀ * E * P₀ + S * P₀ * E * S := by noncomm_ring
    rw [this, hSPAP, hSPAS, hSP, add_zero]
  have hLHS : Q₀ * (A₀ + E) * (P₀ + S) = A₀ * S + Q₀ * E * P₀ + Q₀ * E * S := by
    have : Q₀ * (A₀ + E) * (P₀ + S) =
        Q₀ * A₀ * P₀ + Q₀ * A₀ * S + Q₀ * E * P₀ + Q₀ * E * S := by noncomm_ring
    rw [this, hQAP, hQAS, zero_add]
  rw [hLHS, hRHS]
  rw [hQEP] at hsylv
  apply sub_eq_zero.mp
  calc (A₀ * S + Q₀ * E * P₀ + Q₀ * E * S) - (S * A₀ + S * E * P₀ + S * E * S)
      = (A₀ * S - S * A₀) + (Q₀ * E * P₀ + Q₀ * E * S - S * E * P₀ - S * E * S) := by abel
    _ = 0 := by rw [hsylv]; abel

private lemma duhamel_perturb_stable_bound [CompleteSpace Ef]
    {A₀ B P₀ : Ef →L[ℝ] Ef} {K₀ α₀ : ℝ}
    (h₀ : HasLinearExpDichotomy A₀ P₀ K₀ α₀)
    (hcommB : Commute B P₀) {t : ℝ} (ht : 0 ≤ t) (v : Ef) :
    ‖NormedSpace.exp (t • B) (P₀ v)‖ ≤
      K₀ * Real.exp (-(α₀ - K₀ * ‖B - A₀‖) * t) * ‖v‖ := by
  let +nondep : NormedAlgebra ℚ (Ef →L[ℝ] Ef) := .restrictScalars ℚ ℝ _
  have hK₀ : 0 ≤ K₀ := by linarith [h₀.1]
  let w : ℝ → Ef := fun s ↦ NormedSpace.exp (s • B) (P₀ v)
  have hw_P : ∀ s : ℝ, P₀ (w s) = w s := fun s ↦ by
    have hc := (commute_exp_smul hcommB s).eq
    have hidem := DFunLike.congr_fun h₀.isIdempotentElem.eq v
    simp only [mul_apply_eq_comp] at hidem
    calc P₀ (w s) = NormedSpace.exp (s • B) (P₀ (P₀ v)) := by
          simpa [w, mul_apply_eq_comp] using (DFunLike.congr_fun hc (P₀ v)).symm
      _ = w s := by rw [hidem]
  have hw_cont : Continuous w :=
    (NormedSpace.exp_continuous.comp
      (continuous_id.smul continuous_const)).clm_apply continuous_const
  have hduhamel : ∀ s ∈ Icc 0 t,
      w s = NormedSpace.exp (s • A₀) (P₀ v) +
        ∫ r in (0 : ℝ)..s, NormedSpace.exp ((s - r) • A₀) (P₀ ((B - A₀) (w r))) := by
    intro s _
    let φ : ℝ → Ef := fun r ↦ NormedSpace.exp ((s - r) • A₀) (w r)
    have hφ_deriv : ∀ r : ℝ,
        HasDerivAt φ (NormedSpace.exp ((s - r) • A₀) (P₀ ((B - A₀) (w r)))) r := fun r ↦ by
      have he : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((s - u) • A₀))
          (-(NormedSpace.exp ((s - r) • A₀) * A₀)) r := by
        simpa only [Function.comp_def, neg_one_smul] using
          (hasDerivAt_exp_smul_const A₀ (s - r)).scomp r ((hasDerivAt_id r).const_sub s)
      have hw_d : HasDerivAt w (B (w r)) r :=
        ((hasDerivAt_exp_smul_const' B r).clm_apply (hasDerivAt_const r (P₀ v))).congr_deriv
          (by simp [w, mul_apply_eq_comp])
      refine (he.clm_apply hw_d).congr_deriv ?_
      have hPBA : P₀ ((B - A₀) (w r)) = (B - A₀) (w r) := by
        rw [sub_apply, map_sub]
        have h1 : P₀ (B (w r)) = B (w r) := by
          have hc := DFunLike.congr_fun hcommB.eq (w r)
          simp only [mul_apply_eq_comp] at hc
          rw [← hc, hw_P r]
        have h2 : P₀ (A₀ (w r)) = A₀ (w r) := by
          have hc := DFunLike.congr_fun h₀.commute.eq (w r)
          simp only [mul_apply_eq_comp] at hc
          rw [← hc, hw_P r]
        rw [h1, h2]
      rw [hPBA]
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        neg_apply, sub_apply, map_sub]
      abel
    have hφ_cont : Continuous (fun r : ℝ ↦ NormedSpace.exp ((s - r) • A₀) (P₀ ((B - A₀) (w r)))) :=
      (NormedSpace.exp_continuous.comp
        ((continuous_const.sub continuous_id).smul continuous_const)).clm_apply
        (P₀.continuous.comp ((B - A₀).continuous.comp hw_cont))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hφ_deriv r)
      (hφ_cont.intervalIntegrable 0 s)
    have hφs : φ s = w s := by simp [φ]
    have hφ0 : φ 0 = NormedSpace.exp (s • A₀) (P₀ v) := by simp [φ, w]
    rw [hφs, hφ0] at hftc
    exact eq_add_of_sub_eq' hftc.symm
  let u : ℝ → ℝ := fun s ↦ Real.exp (α₀ * s) * ‖w s‖
  have hu_cont : ContinuousOn u (Icc 0 t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hw_cont.norm).continuousOn
  have hu_le : ∀ s ∈ Icc 0 t,
      u s ≤ K₀ * ‖v‖ + (K₀ * ‖B - A₀‖) * ∫ r in (0 : ℝ)..s, u r := by
    intro s hs
    have h1 : ‖w s‖ ≤ K₀ * Real.exp (-α₀ * s) * ‖v‖ +
        ∫ r in (0 : ℝ)..s, K₀ * Real.exp (-α₀ * (s - r)) * ‖B - A₀‖ * ‖w r‖ := by
      rw [hduhamel s hs]
      refine (norm_add_le _ _).trans (add_le_add (h₀.stable_bound hs.1 v) ?_)
      have hint_b : IntervalIntegrable
          (fun r : ℝ ↦ K₀ * Real.exp (-α₀ * (s - r)) * ‖B - A₀‖ * ‖w r‖) volume 0 s :=
        (((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id)))).mul continuous_const).mul
          hw_cont.norm).intervalIntegrable 0 s
      have hint_a : IntervalIntegrable
          (fun r : ℝ ↦ ‖NormedSpace.exp ((s - r) • A₀) (P₀ ((B - A₀) (w r)))‖) volume 0 s :=
        ((NormedSpace.exp_continuous.comp
          ((continuous_const.sub continuous_id).smul continuous_const)).clm_apply
          (P₀.continuous.comp ((B - A₀).continuous.comp hw_cont))).norm.intervalIntegrable 0 s
      refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans
        (intervalIntegral.integral_mono_on hs.1 hint_a hint_b fun r hr ↦ ?_)
      calc ‖NormedSpace.exp ((s - r) • A₀) (P₀ ((B - A₀) (w r)))‖
          ≤ K₀ * Real.exp (-α₀ * (s - r)) * ‖(B - A₀) (w r)‖ :=
            h₀.stable_bound (sub_nonneg.mpr hr.2) _
        _ ≤ K₀ * Real.exp (-α₀ * (s - r)) * (‖B - A₀‖ * ‖w r‖) :=
            mul_le_mul_of_nonneg_left ((B - A₀).le_opNorm _) (by positivity)
        _ = K₀ * Real.exp (-α₀ * (s - r)) * ‖B - A₀‖ * ‖w r‖ := by ring
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (α₀ * s))
    have h3 : Real.exp (α₀ * s) * (K₀ * Real.exp (-α₀ * s) * ‖v‖) = K₀ * ‖v‖ := by
      calc Real.exp (α₀ * s) * (K₀ * Real.exp (-α₀ * s) * ‖v‖)
          = K₀ * (Real.exp (α₀ * s) * Real.exp (-α₀ * s)) * ‖v‖ := by ring
        _ = K₀ * ‖v‖ := by rw [← Real.exp_add]; simp
    have h4 : Real.exp (α₀ * s) *
          (∫ r in (0 : ℝ)..s, K₀ * Real.exp (-α₀ * (s - r)) * ‖B - A₀‖ * ‖w r‖) =
        (K₀ * ‖B - A₀‖) * ∫ r in (0 : ℝ)..s, u r := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      dsimp only [u]
      calc Real.exp (α₀ * s) * (K₀ * Real.exp (-α₀ * (s - r)) * ‖B - A₀‖ * ‖w r‖)
          = K₀ * ‖B - A₀‖ * (Real.exp (α₀ * s) * Real.exp (-α₀ * (s - r))) * ‖w r‖ := by ring
        _ = K₀ * ‖B - A₀‖ * Real.exp (α₀ * r) * ‖w r‖ := by
            rw [← Real.exp_add]; congr 3; ring
        _ = K₀ * ‖B - A₀‖ * (Real.exp (α₀ * r) * ‖w r‖) := by ring
    rwa [mul_add, h3, h4] at h2
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hu_cont
    (mul_nonneg hK₀ (norm_nonneg _)) hu_le t ⟨ht, le_rfl⟩
  rw [sub_zero] at hgron
  have hmul := mul_le_mul_of_nonneg_left hgron (Real.exp_nonneg (-α₀ * t))
  calc ‖w t‖ = Real.exp (-α₀ * t) * u t := by
        dsimp only [u]; rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (-α₀ * t) * (K₀ * ‖v‖ * Real.exp ((K₀ * ‖B - A₀‖) * t)) := hmul
    _ = K₀ * (Real.exp (-α₀ * t) * Real.exp ((K₀ * ‖B - A₀‖) * t)) * ‖v‖ := by ring
    _ = K₀ * Real.exp (-(α₀ - K₀ * ‖B - A₀‖) * t) * ‖v‖ := by
        rw [← Real.exp_add]; congr 3; ring

/-- **Perturbation roughness and Lipschitz continuity of dichotomy projections**: if $(A_0, P_0)$
satisfies a linear exponential dichotomy with constants $(K_0, \alpha_0)$ on a real Banach space
$E_f$, then for every $\alpha \in (0, \alpha_0)$ there exist $\delta > 0$, $K \ge 1$, and
$C_P \ge 0$ such that every $B \in \mathcal{L}(E_f)$ with $\|B - A_0\| \le \delta$ admits a
continuous linear equivalence $J_B \in \mathrm{GL}(E_f)$ and projection $P_B = J_B P_0 J_B^{-1}$
satisfying a linear exponential dichotomy with $(K, \alpha)$ and
$\|P_B - P_0\| \le C_P \|B - A_0\|$. -/
theorem HasLinearExpDichotomy.perturb [CompleteSpace Ef]
    {A₀ P₀ : Ef →L[ℝ] Ef} {K₀ α₀ α : ℝ}
    (h₀ : HasLinearExpDichotomy A₀ P₀ K₀ α₀) (hα_pos : 0 < α) (hα_lt : α < α₀) :
    ∃ (δ K C_P : ℝ), 0 < δ ∧ 1 ≤ K ∧ 0 ≤ C_P ∧
      ∀ B : Ef →L[ℝ] Ef, ‖B - A₀‖ ≤ δ →
        ∃ (J_B : Ef ≃L[ℝ] Ef) (P_B : Ef →L[ℝ] Ef),
          HasLinearExpDichotomy B P_B K α ∧
          ‖P_B - P₀‖ ≤ C_P * ‖B - A₀‖ ∧
          (J_B : Ef →L[ℝ] Ef).comp P₀ = P_B.comp (J_B : Ef →L[ℝ] Ef) ∧
          (J_B : Ef →L[ℝ] Ef).comp (1 - P₀) = (1 - P_B).comp (J_B : Ef →L[ℝ] Ef) := by
  have hK₀ : 0 < K₀ := by linarith [h₀.1]
  have hα₀ : 0 < α₀ := h₀.rate_pos
  let Cψ : ℝ := K₀ ^ 2 / (2 * α₀)
  have hCψ_pos : 0 < Cψ := by positivity
  let M_B : ℝ := 3 + 16 * Cψ * ‖A₀‖
  have hM_B_pos : 0 < M_B := by positivity
  let δ : ℝ := min (1 / (8 * Cψ)) ((α₀ - α) / (K₀ * M_B))
  have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos (sub_pos.mpr hα_lt) (mul_pos hK₀ hM_B_pos))
  refine ⟨δ, 3 * K₀, 16 * Cψ * ‖P₀‖, hδ_pos, by linarith [h₀.1], by positivity, fun B hB ↦ ?_⟩
  let Q₀ : Ef →L[ℝ] Ef := 1 - P₀
  let E : Ef →L[ℝ] Ef := B - A₀
  have hBE : B = A₀ + E := (add_sub_cancel A₀ B).symm
  have hE_le : Cψ * ‖E‖ ≤ 1 / 8 := by
    have h1 : ‖E‖ ≤ 1 / (8 * Cψ) := hB.trans (min_le_left _ _)
    calc Cψ * ‖E‖ ≤ Cψ * (1 / (8 * Cψ)) := mul_le_mul_of_nonneg_left h1 hCψ_pos.le
      _ = 1 / 8 := by field_simp [hCψ_pos.ne']
  obtain ⟨S, hSQP, hS_norm, hS_inv⟩ := exists_riccati_graph_solution h₀ hE_le
  have hE_neg_le : Cψ * ‖-E‖ ≤ 1 / 8 := by simpa [norm_neg] using hE_le
  obtain ⟨U, hUPQ, hU_norm, hU_inv⟩ := exists_riccati_graph_solution h₀.neg hE_neg_le
  have h1Q : (1 : Ef →L[ℝ] Ef) - Q₀ = P₀ := by simp [Q₀]
  rw [h1Q] at hUPQ hU_inv
  have hU_norm' : ‖U‖ ≤ 2 * Cψ * ‖E‖ := by simpa [norm_neg] using hU_norm
  have hP₀_idem : P₀ * P₀ = P₀ := h₀.isIdempotentElem.eq
  have hQ₀_idem : Q₀ * Q₀ = Q₀ := h₀.neg.isIdempotentElem.eq
  have hQ₀P₀ : Q₀ * P₀ = 0 := by simp [Q₀, sub_mul, one_mul, hP₀_idem]
  have hP₀Q₀ : P₀ * Q₀ = 0 := by simp [Q₀, mul_sub, mul_one, hP₀_idem]
  have hSP : S * P₀ = S := by
    calc S * P₀ = Q₀ * S * (P₀ * P₀) := by rw [← mul_assoc, hSQP]
      _ = S := by rw [hP₀_idem, hSQP]
  have hUQ : U * Q₀ = U := by
    calc U * Q₀ = P₀ * U * (Q₀ * Q₀) := by rw [← mul_assoc, hUPQ]
      _ = U := by rw [hQ₀_idem, hUPQ]
  have hUP : U * P₀ = 0 := by rw [← hUQ, mul_assoc, hQ₀P₀, mul_zero]
  have hSQ : S * Q₀ = 0 := by rw [← hSP, mul_assoc, hP₀Q₀, mul_zero]
  let D : Ef →L[ℝ] Ef := S + U
  have hD_le : ‖D‖ ≤ 4 * Cψ * ‖E‖ := by
    calc ‖S + U‖ ≤ ‖S‖ + ‖U‖ := norm_add_le S U
      _ ≤ 2 * Cψ * ‖E‖ + 2 * Cψ * ‖E‖ := add_le_add hS_norm hU_norm'
      _ = 4 * Cψ * ‖E‖ := by ring
  have hD_half : ‖D‖ ≤ 1 / 2 := hD_le.trans (by linarith)
  have hD_lt : ‖-D‖ < 1 := by rw [norm_neg]; linarith
  let uJ : (Ef →L[ℝ] Ef)ˣ := Units.oneSub (-D) hD_lt
  have huJ_val : (uJ : Ef →L[ℝ] Ef) = 1 + D := by rw [Units.val_oneSub, sub_neg_eq_add]
  let J_clm : Ef →L[ℝ] Ef := uJ.val
  let J_inv : Ef →L[ℝ] Ef := uJ.inv
  have hJ_mul_inv : J_clm * J_inv = 1 := uJ.val_inv
  have hJ_inv_mul : J_inv * J_clm = 1 := uJ.inv_val
  let J_B : Ef ≃L[ℝ] Ef :=
    { toLinearMap := J_clm.toLinearMap
      invFun := J_inv
      left_inv := fun v ↦ by simpa [mul_apply_eq_comp] using DFunLike.congr_fun hJ_inv_mul v
      right_inv := fun v ↦ by simpa [mul_apply_eq_comp] using DFunLike.congr_fun hJ_mul_inv v
      continuous_toFun := J_clm.continuous
      continuous_invFun := J_inv.continuous }
  have hJ_norm : ‖J_clm‖ ≤ 3 / 2 := by
    rw [show J_clm = 1 + D from huJ_val]
    have h1 : ‖(1 : Ef →L[ℝ] Ef)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    exact (norm_add_le _ _).trans (by linarith)
  have hJinv_norm : ‖J_inv‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦ ?_
    have h1 : J_inv w + D (J_inv w) = w := by
      have h0 := DFunLike.congr_fun hJ_mul_inv w
      simp only [J_clm, huJ_val, mul_apply_eq_comp, add_apply, one_apply_eq_self] at h0
      exact h0
    have h2 : ‖J_inv w‖ ≤ ‖w‖ + ‖D (J_inv w)‖ :=
      (congrArg norm (eq_sub_of_add_eq h1)).le.trans (norm_sub_le _ _)
    have h3 : ‖D (J_inv w)‖ ≤ (1 / 2) * ‖J_inv w‖ :=
      (D.le_opNorm _).trans (mul_le_mul_of_nonneg_right hD_half (norm_nonneg _))
    linarith
  let B_tilde : Ef →L[ℝ] Ef := J_inv * B * J_clm
  have hJP : J_clm * P₀ = P₀ + S := by
    have hJ : J_clm = 1 + S + U := by rw [show J_clm = 1 + D from huJ_val, add_assoc]
    rw [hJ]; simp [add_mul, one_mul, hSP, hUP]
  have hJQ : J_clm * Q₀ = Q₀ + U := by
    have hJ : J_clm = 1 + S + U := by rw [show J_clm = 1 + D from huJ_val, add_assoc]
    rw [hJ]; simp [add_mul, one_mul, hSQ, hUQ]
  have hB_P : B * (J_clm * P₀) = J_clm * P₀ * (P₀ * B * (P₀ + S)) := by
    rw [hJP]
    have hPQ1 : P₀ + Q₀ = 1 := by simp [Q₀]
    have hsplit : B * (P₀ + S) = P₀ * B * (P₀ + S) + Q₀ * B * (P₀ + S) := by
      calc B * (P₀ + S) = (P₀ + Q₀) * (B * (P₀ + S)) := by rw [hPQ1, one_mul]
        _ = P₀ * B * (P₀ + S) + Q₀ * B * (P₀ + S) := by noncomm_ring
    rw [hsplit, hBE, hS_inv]
    calc P₀ * (A₀ + E) * (P₀ + S) + S * P₀ * (A₀ + E) * (P₀ + S)
        = (P₀ * P₀) * (A₀ + E) * (P₀ + S) + S * P₀ * (A₀ + E) * (P₀ + S) := by rw [hP₀_idem]
      _ = (P₀ + S) * (P₀ * (A₀ + E) * (P₀ + S)) := by noncomm_ring
  have hB_Q : B * (J_clm * Q₀) = J_clm * Q₀ * (Q₀ * B * (Q₀ + U)) := by
    rw [hJQ]
    have hU_inv' : P₀ * B * (Q₀ + U) = U * Q₀ * B * (Q₀ + U) := by
      rw [show -A₀ + -E = -B by rw [hBE]; abel] at hU_inv
      simpa [mul_neg, neg_mul] using congrArg Neg.neg hU_inv
    have hQP1 : Q₀ + P₀ = 1 := by simp [Q₀]
    have hsplit : B * (Q₀ + U) = Q₀ * B * (Q₀ + U) + P₀ * B * (Q₀ + U) := by
      calc B * (Q₀ + U) = (Q₀ + P₀) * (B * (Q₀ + U)) := by rw [hQP1, one_mul]
        _ = Q₀ * B * (Q₀ + U) + P₀ * B * (Q₀ + U) := by noncomm_ring
    rw [hsplit, hU_inv']
    calc Q₀ * B * (Q₀ + U) + U * Q₀ * B * (Q₀ + U)
        = (Q₀ * Q₀) * B * (Q₀ + U) + U * Q₀ * B * (Q₀ + U) := by rw [hQ₀_idem]
      _ = (Q₀ + U) * (Q₀ * B * (Q₀ + U)) := by noncomm_ring
  have hQBtP : Q₀ * B_tilde * P₀ = 0 := by
    calc Q₀ * B_tilde * P₀ = Q₀ * J_inv * (B * (J_clm * P₀)) := by simp only [B_tilde, mul_assoc]
      _ = Q₀ * ((J_inv * J_clm) * (P₀ * (P₀ * B * (P₀ + S)))) := by
            rw [hB_P]; simp only [mul_assoc]
      _ = (Q₀ * P₀) * (P₀ * B * (P₀ + S)) := by rw [hJ_inv_mul, one_mul, ← mul_assoc]
      _ = 0 := by rw [hQ₀P₀, zero_mul]
  have hPBtQ : P₀ * B_tilde * Q₀ = 0 := by
    calc P₀ * B_tilde * Q₀ = P₀ * J_inv * (B * (J_clm * Q₀)) := by simp only [B_tilde, mul_assoc]
      _ = P₀ * ((J_inv * J_clm) * (Q₀ * (Q₀ * B * (Q₀ + U)))) := by
            rw [hB_Q]; simp only [mul_assoc]
      _ = (P₀ * Q₀) * (Q₀ * B * (Q₀ + U)) := by rw [hJ_inv_mul, one_mul, ← mul_assoc]
      _ = 0 := by rw [hP₀Q₀, zero_mul]
  have hcomm_Bt : Commute B_tilde P₀ := by
    rw [Commute, SemiconjBy]
    have hPQ1 : P₀ + Q₀ = 1 := by simp [Q₀]
    calc B_tilde * P₀ = (P₀ + Q₀) * (B_tilde * P₀) := by rw [hPQ1, one_mul]
      _ = P₀ * B_tilde * P₀ + Q₀ * B_tilde * P₀ := by noncomm_ring
      _ = P₀ * B_tilde * P₀ := by rw [hQBtP, add_zero]
      _ = P₀ * B_tilde * P₀ + P₀ * B_tilde * Q₀ := by rw [hPBtQ, add_zero]
      _ = P₀ * B_tilde * (P₀ + Q₀) := by noncomm_ring
      _ = P₀ * B_tilde := by rw [hPQ1, mul_one]
  have hBt_diff : ‖B_tilde - A₀‖ ≤ M_B * ‖E‖ := by
    have heq : B_tilde - A₀ = J_inv * (E * J_clm + A₀ * D - D * A₀) := by
      have h1 : B * J_clm - J_clm * A₀ = E * J_clm + A₀ * D - D * A₀ := by
        have hJ : J_clm = 1 + D := huJ_val
        rw [hBE, hJ]
        noncomm_ring
      calc B_tilde - A₀ = J_inv * B * J_clm - J_inv * J_clm * A₀ := by rw [hJ_inv_mul, one_mul]
        _ = J_inv * (B * J_clm - J_clm * A₀) := by noncomm_ring
        _ = J_inv * (E * J_clm + A₀ * D - D * A₀) := by rw [h1]
    rw [heq]
    have hinner : ‖E * J_clm + A₀ * D - D * A₀‖ ≤ (3 / 2 + 8 * Cψ * ‖A₀‖) * ‖E‖ := by
      have h1 := (norm_mul_le E J_clm).trans (mul_le_mul_of_nonneg_left hJ_norm (norm_nonneg E))
      have h2 := (norm_mul_le A₀ D).trans (mul_le_mul_of_nonneg_left hD_le (norm_nonneg A₀))
      have h3 := (norm_mul_le D A₀).trans (mul_le_mul_of_nonneg_right hD_le (norm_nonneg A₀))
      have htri : ‖E * J_clm + A₀ * D - D * A₀‖ ≤ ‖E * J_clm‖ + ‖A₀ * D‖ + ‖D * A₀‖ := by
        calc ‖E * J_clm + A₀ * D - D * A₀‖
            ≤ ‖E * J_clm + A₀ * D‖ + ‖D * A₀‖ := norm_sub_le _ _
          _ ≤ (‖E * J_clm‖ + ‖A₀ * D‖) + ‖D * A₀‖ := by gcongr; exact norm_add_le _ _
      linarith
    calc ‖J_inv * (E * J_clm + A₀ * D - D * A₀)‖
        ≤ ‖J_inv‖ * ‖E * J_clm + A₀ * D - D * A₀‖ := norm_mul_le _ _
      _ ≤ 2 * ((3 / 2 + 8 * Cψ * ‖A₀‖) * ‖E‖) := by gcongr
      _ = M_B * ‖E‖ := by simp only [M_B]; ring
  have hrate_ge : α ≤ α₀ - K₀ * ‖B_tilde - A₀‖ := by
    have h1 : K₀ * M_B * ‖E‖ ≤ α₀ - α := by
      linarith [(le_div_iff₀ (mul_pos hK₀ hM_B_pos)).mp (hB.trans (min_le_right _ _))]
    have h2 : K₀ * ‖B_tilde - A₀‖ ≤ K₀ * (M_B * ‖E‖) :=
      mul_le_mul_of_nonneg_left hBt_diff hK₀.le
    linarith
  have hBt_dich : HasLinearExpDichotomy B_tilde P₀ K₀ α := by
    refine ⟨h₀.1, hα_pos, h₀.isIdempotentElem, hcomm_Bt, ?_, ?_, inferInstance⟩
    · intro t ht v
      have hexp : Real.exp (-(α₀ - K₀ * ‖B_tilde - A₀‖) * t) ≤ Real.exp (-α * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact (duhamel_perturb_stable_bound h₀ hcomm_Bt ht v).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hK₀.le) (norm_nonneg v))
    · intro t ht v
      have hcomm_neg : Commute (-B_tilde) Q₀ :=
        (Commute.one_right B_tilde |>.sub_right hcomm_Bt).neg_left
      have h1 := duhamel_perturb_stable_bound h₀.neg hcomm_neg (neg_nonneg.mpr ht) v
      rw [show -B_tilde - (-A₀) = -(B_tilde - A₀) by abel, norm_neg,
        show (-t) • (-B_tilde) = t • B_tilde by rw [smul_neg, ← neg_smul, neg_neg],
        show Q₀ v = v - P₀ v by simp [Q₀]] at h1
      have hexp : Real.exp (-(α₀ - K₀ * ‖B_tilde - A₀‖) * (-t)) ≤ Real.exp (α * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact h1.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hK₀.le) (norm_nonneg v))
  let P_B : Ef →L[ℝ] Ef := J_clm * P₀ * J_inv
  have hconj_B : (J_B : Ef →L[ℝ] Ef).comp (B_tilde.comp (J_B.symm : Ef →L[ℝ] Ef)) = B := by
    change J_clm * (J_inv * B * J_clm * J_inv) = B
    calc J_clm * (J_inv * B * J_clm * J_inv)
        = (J_clm * J_inv) * B * (J_clm * J_inv) := by simp only [mul_assoc]
      _ = B := by rw [hJ_mul_inv, one_mul, mul_one]
  have hconj_P : (J_B : Ef →L[ℝ] Ef).comp (P₀.comp (J_B.symm : Ef →L[ℝ] Ef)) = P_B := by
    change J_clm * (P₀ * J_inv) = J_clm * P₀ * J_inv; simp only [mul_assoc]
  have hB_dich_raw := hBt_dich.conj J_B
  rw [hconj_B, hconj_P] at hB_dich_raw
  have hK_le : max 1 (‖(J_B : Ef →L[ℝ] Ef)‖ * ‖(J_B.symm : Ef →L[ℝ] Ef)‖ * K₀) ≤ 3 * K₀ := by
    have hJcoe : (J_B : Ef →L[ℝ] Ef) = J_clm := rfl
    have hJscoe : (J_B.symm : Ef →L[ℝ] Ef) = J_inv := rfl
    rw [hJcoe, hJscoe]
    exact max_le (by linarith [h₀.1])
      (mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg J_clm, norm_nonneg J_inv]) hK₀.le)
  have hPB_lip : ‖P_B - P₀‖ ≤ 16 * Cψ * ‖P₀‖ * ‖E‖ := by
    have heq : P_B - P₀ = (D * P₀ - P₀ * D) * J_inv := by
      have hJ : J_clm = 1 + D := huJ_val
      calc P_B - P₀ = J_clm * P₀ * J_inv - P₀ * (J_clm * J_inv) := by rw [hJ_mul_inv, mul_one]
        _ = (J_clm * P₀ - P₀ * J_clm) * J_inv := by noncomm_ring
        _ = (D * P₀ - P₀ * D) * J_inv := by rw [hJ]; noncomm_ring
    rw [heq]
    calc ‖(D * P₀ - P₀ * D) * J_inv‖
        ≤ ‖D * P₀ - P₀ * D‖ * ‖J_inv‖ := norm_mul_le _ _
      _ ≤ (‖D * P₀‖ + ‖P₀ * D‖) * 2 := by gcongr; exact norm_sub_le _ _
      _ ≤ (‖D‖ * ‖P₀‖ + ‖P₀‖ * ‖D‖) * 2 := by gcongr <;> exact norm_mul_le _ _
      _ = 4 * ‖P₀‖ * ‖D‖ := by ring
      _ ≤ 4 * ‖P₀‖ * (4 * Cψ * ‖E‖) := by gcongr
      _ = 16 * Cψ * ‖P₀‖ * ‖E‖ := by ring
  have hinter_P : (J_B : Ef →L[ℝ] Ef).comp P₀ = P_B.comp (J_B : Ef →L[ℝ] Ef) := by
    change J_clm * P₀ = J_clm * P₀ * J_inv * J_clm
    rw [mul_assoc (J_clm * P₀) J_inv J_clm, hJ_inv_mul, mul_one]
  have hinter_Q : (J_B : Ef →L[ℝ] Ef).comp (1 - P₀) = (1 - P_B).comp (J_B : Ef →L[ℝ] Ef) := by
    change J_clm * (1 - P₀) = (1 - P_B) * J_clm
    rw [mul_sub, sub_mul, mul_one, one_mul]
    exact congrArg (J_clm - ·) hinter_P
  exact ⟨J_B, P_B, hB_dich_raw.mono_const hK_le, hPB_lip, hinter_P, hinter_Q⟩

end Roughness

/-! ### Section 2: Uniform exponential dichotomy on compact normally hyperbolic manifolds -/

section UniformDichotomy

variable {Ef Es : Type*}

/-- Predicate that a family $L : E_s \to \mathcal{L}(E_f)$ on a real Banach space $E_f$ enjoys a
uniform exponential dichotomy across $K \subseteq E_s$ with continuous commuting projections
$P : E_s \to \mathcal{L}(E_f)$ and uniform constants $C \ge 1$, $\alpha > 0$. -/
@[expose] def HasUniformExpDichotomy [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    [TopologicalSpace Es]
    (L : Es → Ef →L[ℝ] Ef) (K : Set Es) (P : Es → Ef →L[ℝ] Ef) (C α : ℝ) : Prop :=
  1 ≤ C ∧ 0 < α ∧ ContinuousOn P K ∧ (∀ y ∈ K, HasLinearExpDichotomy (L y) (P y) C α) ∧
    CompleteSpace Ef

/-- Definitional equality for `HasUniformExpDichotomy`. -/
lemma hasUniformExpDichotomy_def [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    [TopologicalSpace Es]
    (L : Es → Ef →L[ℝ] Ef) (K : Set Es) (P : Es → Ef →L[ℝ] Ef) (C α : ℝ) :
    HasUniformExpDichotomy L K P C α =
      (1 ≤ C ∧ 0 < α ∧ ContinuousOn P K ∧ (∀ y ∈ K, HasLinearExpDichotomy (L y) (P y) C α) ∧
        CompleteSpace Ef) :=
  rfl

/-- Characterization of `HasUniformExpDichotomy`. -/
lemma hasUniformExpDichotomy_iff [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    [TopologicalSpace Es]
    {L : Es → Ef →L[ℝ] Ef} {K : Set Es} {P : Es → Ef →L[ℝ] Ef} {C α : ℝ} :
    HasUniformExpDichotomy L K P C α ↔
      1 ≤ C ∧ 0 < α ∧ ContinuousOn P K ∧ (∀ y ∈ K, HasLinearExpDichotomy (L y) (P y) C α) ∧
        CompleteSpace Ef :=
  Iff.rfl

/-- Predicate that $K_s \subseteq U_s$ is a compact normally hyperbolic critical manifold base for
the fast vector field $f(x, y, 0) = 0$ along $x = h_0(y)$. -/
@[expose] def IsCompactNormallyHyperbolicCritical [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    [TopologicalSpace Es]
    (f : Ef → Es → ℝ → Ef) (Uf : Set Ef) (Us Ks : Set Es) (h0 : Es → Ef) : Prop :=
  IsCompact Ks ∧ Ks ⊆ Us ∧ Dynamics.IsNormallyHyperbolicFast f Uf Us h0

/-- Definitional equality for `IsCompactNormallyHyperbolicCritical`. -/
lemma isCompactNormallyHyperbolicCritical_def [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    [TopologicalSpace Es]
    (f : Ef → Es → ℝ → Ef) (Uf : Set Ef) (Us Ks : Set Es) (h0 : Es → Ef) :
    IsCompactNormallyHyperbolicCritical f Uf Us Ks h0 =
      (IsCompact Ks ∧ Ks ⊆ Us ∧ Dynamics.IsNormallyHyperbolicFast f Uf Us h0) :=
  rfl

/-- Characterization of `IsCompactNormallyHyperbolicCritical`. -/
lemma isCompactNormallyHyperbolicCritical_iff [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    [TopologicalSpace Es]
    {f : Ef → Es → ℝ → Ef} {Uf : Set Ef} {Us Ks : Set Es} {h0 : Es → Ef} :
    IsCompactNormallyHyperbolicCritical f Uf Us Ks h0 ↔
      IsCompact Ks ∧ Ks ⊆ Us ∧ Dynamics.IsNormallyHyperbolicFast f Uf Us h0 :=
  Iff.rfl

/-- **Uniform exponential dichotomy on compact sets**: if $L : E_s \to \mathcal{L}(E_f)$ is
continuous on a compact set $K \subseteq E_s$ with $\sigma_{\mathbb{C}}(L(y)) \cap i\mathbb{R} =
\emptyset$ for all $y \in K$, then $L$ admits a uniform exponential dichotomy on $K$ with
continuous commuting projections $P : E_s \to \mathcal{L}(E_f)$ and uniform constants $C \ge 1$,
$\alpha > 0$. -/
theorem exists_uniformExpDichotomy_of_compact
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [FiniteDimensional ℝ Ef]
    [TopologicalSpace Es]
    {K : Set Es} (hK : IsCompact K) {L : Es → Ef →L[ℝ] Ef} (hL : ContinuousOn L K)
    (hspec : ∀ y ∈ K, ∀ z ∈ Dynamics.complexifiedSpectrum (L y).toLinearMap, z.re ≠ 0) :
    ∃ (P : Es → Ef →L[ℝ] Ef) (C α : ℝ), HasUniformExpDichotomy L K P C α := by
  classical
  by_cases hKne : K.Nonempty
  · have hloc : ∀ y : K, ∃ (U : Set Es) (Ky αy : ℝ) (Py : Es → Ef →L[ℝ] Ef),
        IsOpen U ∧ (y : Es) ∈ U ∧ 1 ≤ Ky ∧ 0 < αy ∧
        ContinuousOn Py (K ∩ U) ∧
        ∀ y' ∈ K ∩ U, HasLinearExpDichotomy (L y') (Py y') Ky αy := by
      intro y
      obtain ⟨P₀, α₀, K₀, hα₀, hK₀, hP₀_idem, hcomm, hs, hu⟩ :=
        Dynamics.exists_hyperbolicDichotomy_of_complexifiedSpectrum_re_ne_zero (L y) (hspec y y.2)
      have h₀ : HasLinearExpDichotomy (L y) P₀ K₀ α₀ :=
        ⟨hK₀, hα₀, hP₀_idem, hcomm, hs, hu, inferInstance⟩
      obtain ⟨δ, Ky, C_P, hδ, hKy, _, hpert⟩ := h₀.perturb (half_pos hα₀) (half_lt_self hα₀)
      have hnhds : {y' : Es | ‖L y' - L y‖ < δ} ∈ 𝓝[K] (y : Es) := by
        have hopen : IsOpen {A : Ef →L[ℝ] Ef | ‖A - L y‖ < δ} :=
          isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
        exact (hL y y.2).preimage_mem_nhdsWithin (hopen.mem_nhds (by simpa using hδ))
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hnhds
      obtain ⟨V, hV_nhds, hV_sub⟩ := hnhds
      obtain ⟨U, hUV, hU_open, hyU⟩ := mem_nhds_iff.mp hV_nhds
      have hKU_sub : ∀ y' ∈ K ∩ U, ‖L y' - L y‖ ≤ δ := fun y' hy' ↦
        (hV_sub ⟨hUV hy'.2, hy'.1⟩).le
      let Py : Es → Ef →L[ℝ] Ef := fun y' ↦
        if hy' : y' ∈ K ∩ U then (hpert (L y') (hKU_sub y' hy')).choose_spec.choose else 0
      have hPy_dich : ∀ y' ∈ K ∩ U, HasLinearExpDichotomy (L y') (Py y') Ky (α₀ / 2) :=
        fun y' hy' ↦ by
          simp only [Py, dite_eq_left, hy']
          exact (hpert (L y') (hKU_sub y' hy')).choose_spec.choose_spec.1
      have hPy_cont : ContinuousOn Py (K ∩ U) := by
        intro x hx
        obtain ⟨δx, _, Cx, hδx, _, hCx, hpertx⟩ :=
          (hPy_dich x hx).perturb (half_pos (half_pos hα₀)) (half_lt_self (half_pos hα₀))
        rw [ContinuousWithinAt, Metric.tendsto_nhds]
        intro ε hε
        let ρ : ℝ := min δx (ε / (Cx + 1))
        have hρ : 0 < ρ := lt_min hδx (div_pos hε (by linarith))
        have hL_x : ContinuousWithinAt L (K ∩ U) x := (hL x hx.1).mono Set.inter_subset_left
        have hmem := (Metric.tendsto_nhds.mp hL_x) ρ hρ
        filter_upwards [hmem, self_mem_nhdsWithin] with y' hy'_L hy'_mem
        have hLy' : ‖L y' - L x‖ ≤ δx :=
          (dist_eq_norm (L y') (L x) ▸ hy'_L.le).trans (min_le_left _ _)
        obtain ⟨_, P_tmp, htmp_dich, htmp_lip, _, _⟩ := hpertx (L y') hLy'
        have hPeq : Py y' = P_tmp := (hPy_dich y' hy'_mem).proj_eq htmp_dich
        rw [dist_eq_norm, hPeq]
        have hLy'_lt : ‖L y' - L x‖ < ε / (Cx + 1) :=
          (dist_eq_norm (L y') (L x) ▸ hy'_L).trans_le (min_le_right _ _)
        calc ‖P_tmp - Py x‖ ≤ Cx * ‖L y' - L x‖ := htmp_lip
          _ ≤ (Cx + 1) * ‖L y' - L x‖ := by nlinarith [norm_nonneg (L y' - L x)]
          _ < (Cx + 1) * (ε / (Cx + 1)) := mul_lt_mul_of_pos_left hLy'_lt (by linarith)
          _ = ε := mul_div_cancel₀ ε (by linarith)
      exact ⟨U, Ky, α₀ / 2, Py, hU_open, hyU, hKy, half_pos hα₀, hPy_cont, hPy_dich⟩
    choose U Ky αy Py hU_open hyU hKy hαy hPy_cont hPy_dich using hloc
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun y : K ↦ U y) (fun y ↦ hU_open y)
      (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hyU ⟨x, hx⟩⟩)
    have ht_ne : t.Nonempty := by
      obtain ⟨x, hx⟩ := hKne
      have hx' := ht hx
      simp only [mem_iUnion, exists_prop] at hx'
      obtain ⟨y, hy, _⟩ := hx'
      exact ⟨y, hy⟩
    let C_unif : ℝ := t.sup' ht_ne Ky
    let α_unif : ℝ := t.inf' ht_ne αy
    have hC_unif : 1 ≤ C_unif := by
      obtain ⟨y₀, hy₀⟩ := ht_ne
      exact (hKy y₀).trans (Finset.le_sup' Ky hy₀)
    have hα_unif : 0 < α_unif := (Finset.lt_inf'_iff ht_ne).mpr fun y _ ↦ hαy y
    let P : Es → Ef →L[ℝ] Ef := fun x ↦
      if hx : ∃ y ∈ t, x ∈ K ∩ U y then Py hx.choose x else 0
    have hP_eq_on : ∀ y ∈ t, ∀ x ∈ K ∩ U y, P x = Py y x := fun y hy x hx ↦ by
      have hex : ∃ y' ∈ t, x ∈ K ∩ U y' := ⟨y, hy, hx⟩
      have hPx : P x = Py hex.choose x := by simp only [P, dite_eq_left, hex]
      rw [hPx]
      exact (hPy_dich hex.choose x hex.choose_spec.2).proj_eq (hPy_dich y x hx)
    have hP_dich : ∀ x ∈ K, HasLinearExpDichotomy (L x) (P x) C_unif α_unif := fun x hx ↦ by
      have hx' := ht hx
      simp only [mem_iUnion, exists_prop] at hx'
      obtain ⟨y, hy, hxU⟩ := hx'
      rw [hP_eq_on y hy x ⟨hx, hxU⟩]
      exact ((hPy_dich y x ⟨hx, hxU⟩).mono_const (Finset.le_sup' Ky hy)).mono_rate
        hα_unif (Finset.inf'_le αy hy)
    have hP_cont : ContinuousOn P K := fun x hx ↦ by
      have hx' := ht hx
      simp only [mem_iUnion, exists_prop] at hx'
      obtain ⟨y, hy, hxU⟩ := hx'
      have hcont_patch : ContinuousWithinAt (Py y) (K ∩ U y) x := hPy_cont y x ⟨hx, hxU⟩
      have hcongr : P =ᶠ[𝓝[K] x] Py y := by
        filter_upwards [nhdsWithin_le_nhds ((hU_open y).mem_nhds hxU), self_mem_nhdsWithin]
          with z hzU hzK
        exact hP_eq_on y hy z ⟨hzK, hzU⟩
      have hcont_K : ContinuousWithinAt (Py y) K x := by
        rw [ContinuousWithinAt, nhdsWithin_inter_of_mem'
          (nhdsWithin_le_nhds ((hU_open y).mem_nhds hxU))] at hcont_patch
        exact hcont_patch
      exact hcont_K.congr_of_eventuallyEq hcongr (hP_eq_on y hy x ⟨hx, hxU⟩)
    exact ⟨P, C_unif, α_unif, hC_unif, hα_unif, hP_cont, hP_dich, inferInstance⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨fun _ ↦ 0, 1, 1, le_rfl, zero_lt_one, continuousOn_empty _, fun _ h ↦ h.elim,
      inferInstance⟩

/-- **Uniform spectral gap on compact sets**: if $L : E_s \to \mathcal{L}(E_f)$ is continuous on a
compact set $K \subseteq E_s$ and has no purely imaginary eigenvalues on $K$, then there exists
$\gamma > 0$ such that $|\mathrm{Re}(z)| \ge \gamma$ for all $y \in K$ and
$z \in \sigma_{\mathbb{C}}(L(y))$. -/
theorem exists_uniformSpectralGap_of_compact
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [FiniteDimensional ℝ Ef]
    [TopologicalSpace Es]
    {K : Set Es} (hK : IsCompact K) {L : Es → Ef →L[ℝ] Ef} (hL : ContinuousOn L K)
    (hspec : ∀ y ∈ K, ∀ z ∈ Dynamics.complexifiedSpectrum (L y).toLinearMap, z.re ≠ 0) :
    ∃ γ : ℝ, HasUniformSpectralGap L K γ := by
  obtain ⟨P, C, α, _, hα, _, hdich, _⟩ := exists_uniformExpDichotomy_of_compact hK hL hspec
  exact ⟨α, hα, fun y hy ↦ (hdich y hy).hasSpectralGap, inferInstance⟩

/-- **Three-way equivalence on compact sets**: for continuous $L : E_s \to \mathcal{L}(E_f)$ on a
compact set $K$, pointwise absence of purely imaginary eigenvalues, existence of a uniform spectral
gap off the imaginary axis, and existence of a uniform exponential dichotomy with continuous
commuting projections are equivalent. -/
theorem tfae_compact_normallyHyperbolic_dichotomy
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [FiniteDimensional ℝ Ef]
    [TopologicalSpace Es]
    {K : Set Es} (hK : IsCompact K) {L : Es → Ef →L[ℝ] Ef} (hL : ContinuousOn L K) :
    List.TFAE
      [ ∀ y ∈ K, ∀ z ∈ Dynamics.complexifiedSpectrum (L y).toLinearMap, z.re ≠ 0
      , ∃ γ : ℝ, HasUniformSpectralGap L K γ
      , ∃ (P : Es → Ef →L[ℝ] Ef) (C α : ℝ), HasUniformExpDichotomy L K P C α ] := by
  tfae_have 1 → 3 := exists_uniformExpDichotomy_of_compact hK hL
  tfae_have 3 → 2 := fun ⟨P, C, α, _, hα, _, hdich, _⟩ ↦
    ⟨α, hα, fun y hy ↦ (hdich y hy).hasSpectralGap, inferInstance⟩
  tfae_have 2 → 1 := fun ⟨γ, _, hgap, _⟩ y hy z hz ↦ (hgap y hy).re_ne_zero hz
  tfae_finish

/-- **Local constancy of stable fiber dimension**: if $L$ enjoys a uniform exponential dichotomy
with continuous projections $P$ on $K$, then $\dim_{\mathbb{R}} \mathrm{range}(P(y))$ is constant
on every preconnected subset $S \subseteq K$. -/
theorem HasUniformExpDichotomy.finrank_range_eq_of_isPreconnected
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [FiniteDimensional ℝ Ef]
    [TopologicalSpace Es]
    {L : Es → Ef →L[ℝ] Ef} {K S : Set Es} {P : Es → Ef →L[ℝ] Ef} {C α : ℝ}
    (h : HasUniformExpDichotomy L K P C α) (hSK : S ⊆ K) (hS : IsPreconnected S)
    {y₁ y₂ : Es} (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S) :
    Module.finrank ℝ (LinearMap.range (P y₁).toLinearMap) =
      Module.finrank ℝ (LinearMap.range (P y₂).toLinearMap) := by
  have hloc_const : ∀ y₀ ∈ S, ∀ᶠ y in 𝓝[S] y₀,
      Module.finrank ℝ (LinearMap.range (P y).toLinearMap) =
        Module.finrank ℝ (LinearMap.range (P y₀).toLinearMap) := by
    intro y₀ hy₀
    have hP₀ : IsIdempotentElem (P y₀) := (h.2.2.2.1 y₀ (hSK hy₀)).isIdempotentElem
    have hcont : ContinuousWithinAt P S y₀ := (h.2.2.1 y₀ (hSK hy₀)).mono hSK
    let r : ℝ := 1 / (‖(2 : ℝ) • P y₀ - 1‖ + 1)
    have hr : 0 < r := by positivity
    have hball : ∀ᶠ y in 𝓝[S] y₀, ‖P y - P y₀‖ < r := by
      have := (Metric.tendsto_nhds.mp hcont) r hr
      filter_upwards [this] with y hy
      rwa [← dist_eq_norm]
    filter_upwards [hball, self_mem_nhdsWithin] with y hy_norm hyS
    have hPy : IsIdempotentElem (P y) := (h.2.2.2.1 y (hSK hyS)).isIdempotentElem
    let D : Ef →L[ℝ] Ef := (P y - P y₀) * ((2 : ℝ) • P y₀ - 1)
    have hD_lt : ‖-D‖ < 1 := by
      rw [norm_neg]
      calc ‖D‖ ≤ ‖P y - P y₀‖ * ‖(2 : ℝ) • P y₀ - 1‖ := norm_mul_le _ _
        _ ≤ r * ‖(2 : ℝ) • P y₀ - 1‖ :=
            mul_le_mul_of_nonneg_right hy_norm.le (norm_nonneg _)
        _ < 1 := by
            dsimp only [r]
            rw [one_div, inv_mul_lt_iff₀ (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one)]
            linarith
    let uW : (Ef →L[ℝ] Ef)ˣ := Units.oneSub (-D) hD_lt
    have huW_val : (uW : Ef →L[ℝ] Ef) = P y * P y₀ + (1 - P y) * (1 - P y₀) := by
      rw [Units.val_oneSub, sub_neg_eq_add]
      dsimp only [D]
      rw [two_smul ℝ (P y₀)]
      calc 1 + (P y - P y₀) * (P y₀ + P y₀ - 1)
          = 1 + 2 • (P y * P y₀) - 2 • (P y₀ * P y₀) - P y + P y₀ := by noncomm_ring
        _ = 1 + 2 • (P y * P y₀) - 2 • P y₀ - P y + P y₀ := by rw [hP₀.eq]
        _ = P y * P y₀ + (1 - P y) * (1 - P y₀) := by noncomm_ring
    let W : Ef ≃ₗ[ℝ] Ef :=
      { toLinearMap := (uW : Ef →L[ℝ] Ef).toLinearMap
        invFun := uW.inv
        left_inv := fun v ↦ by
          change (uW.inv * uW.val) v = v
          rw [uW.inv_val]; rfl
        right_inv := fun v ↦ by
          change (uW.val * uW.inv) v = v
          rw [uW.val_inv]; rfl }
    have hW_inter : (uW : Ef →L[ℝ] Ef) * P y₀ = P y * (uW : Ef →L[ℝ] Ef) := by
      rw [huW_val]
      have h1 : (P y * P y₀ + (1 - P y) * (1 - P y₀)) * P y₀ = P y * P y₀ := by
        calc (P y * P y₀ + (1 - P y) * (1 - P y₀)) * P y₀
            = P y * (P y₀ * P y₀) + (1 - P y) * (P y₀ - P y₀ * P y₀) := by noncomm_ring
          _ = P y * P y₀ := by rw [hP₀.eq, sub_self, mul_zero, add_zero]
      have h2 : P y * (P y * P y₀ + (1 - P y) * (1 - P y₀)) = P y * P y₀ := by
        calc P y * (P y * P y₀ + (1 - P y) * (1 - P y₀))
            = (P y * P y) * P y₀ + (P y - P y * P y) * (1 - P y₀) := by noncomm_ring
          _ = P y * P y₀ := by rw [hPy.eq, sub_self, zero_mul, add_zero]
      exact h1.trans h2.symm
    have hmap : Submodule.map W.toLinearMap (LinearMap.range (P y₀).toLinearMap) =
        LinearMap.range (P y).toLinearMap := by
      ext z
      simp only [Submodule.mem_map, LinearMap.mem_range]
      constructor
      · rintro ⟨w, ⟨v, rfl⟩, rfl⟩
        refine ⟨W v, ?_⟩
        simpa [W, mul_apply_eq_comp] using (DFunLike.congr_fun hW_inter v).symm
      · rintro ⟨v, rfl⟩
        refine ⟨P y₀ (W.symm v), ⟨W.symm v, rfl⟩, ?_⟩
        have h1 := DFunLike.congr_fun hW_inter (W.symm v)
        simp only [mul_apply_eq_comp] at h1
        change (uW : Ef →L[ℝ] Ef) (P y₀ (W.symm v)) = P y v
        rw [h1]
        have h2 : (uW : Ef →L[ℝ] Ef) (W.symm v) = v := W.apply_symm_apply v
        rw [h2]
    rw [← hmap, LinearEquiv.finrank_map_eq]
  let d : Es → ℕ := fun y ↦ Module.finrank ℝ (LinearMap.range (P y).toLinearMap)
  have hcont_d : ContinuousOn d S := fun y₀ hy₀ ↦ by
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    exact hloc_const y₀ hy₀
  exact (hS.image d hcont_d).subsingleton ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩

/-- **Uniform exponential dichotomy along a compact normally hyperbolic critical manifold**:
given a $C^1$ fast vector field $f$ on $U_f \times U_s \times I$ ($0 \in I$), a continuous critical
manifold $h_0$ on $U_s$, and a compact normally hyperbolic base $K_s \subseteq U_s$, the transverse
Jacobian family $y \mapsto D_x f(h_0(y), y, 0)$ enjoys both a uniform exponential dichotomy with
continuous commuting projections and a uniform spectral gap on $K_s$. -/
theorem exists_uniformExpDichotomy_of_compactNormallyHyperbolicCritical
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [FiniteDimensional ℝ Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    {f : Ef → Es → ℝ → Ef} {Uf : Set Ef} {Us Ks : Set Es} {I : Set ℝ} {h0 : Es → Ef}
    (hI : IsOpen I) (h0I : (0 : ℝ) ∈ I)
    (hf : ContDiffOn ℝ 1 (fun q : Ef × Es × ℝ ↦ f q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I))
    (hh0_cont : ContinuousOn h0 Us)
    (hcrit : IsCompactNormallyHyperbolicCritical f Uf Us Ks h0) :
    ∃ (P : Es → Ef →L[ℝ] Ef) (C α : ℝ),
      HasUniformExpDichotomy (fun y ↦ fderiv ℝ (fun x ↦ f x y 0) (h0 y)) Ks P C α ∧
      HasUniformSpectralGap (fun y ↦ fderiv ℝ (fun x ↦ f x y 0) (h0 y)) Ks α := by
  have hUf : IsOpen Uf := hcrit.2.2.1.1
  have hUs : IsOpen Us := hcrit.2.2.1.2.1
  have hh0_mem : ∀ y ∈ Us, h0 y ∈ Uf := hcrit.2.2.1.2.2.1
  let F : Ef × Es × ℝ → Ef := fun q ↦ f q.1 q.2.1 q.2.2
  have hF_open : IsOpen (Uf ×ˢ Us ×ˢ I) := hUf.prod (hUs.prod hI)
  have hF_fderiv_cont : ContinuousOn (fderiv ℝ F) (Uf ×ˢ Us ×ˢ I) :=
    hf.continuousOn_fderiv_of_isOpen hF_open le_rfl
  let incl : Ef →L[ℝ] Ef × Es × ℝ := ContinuousLinearMap.inl ℝ Ef (Es × ℝ)
  have hL_eq : ∀ y ∈ Us,
      fderiv ℝ (fun x ↦ f x y 0) (h0 y) = (fderiv ℝ F (h0 y, y, 0)).comp incl := fun y hy ↦ by
    have hmem : (h0 y, y, (0 : ℝ)) ∈ Uf ×ˢ Us ×ˢ I := ⟨hh0_mem y hy, hy, h0I⟩
    have hFd : HasFDerivAt F (fderiv ℝ F (h0 y, y, 0)) (h0 y, y, 0) :=
      ((hf.differentiableOn one_ne_zero _ hmem).differentiableAt
        (hF_open.mem_nhds hmem)).hasFDerivAt
    have hin : HasFDerivAt (fun x : Ef ↦ (x, y, (0 : ℝ))) incl (h0 y) :=
      (hasFDerivAt_id (h0 y)).prodMk (hasFDerivAt_const (y, (0 : ℝ)) (h0 y))
    exact (hFd.comp (h0 y) hin).fderiv
  have hL_cont : ContinuousOn (fun y ↦ fderiv ℝ (fun x ↦ f x y 0) (h0 y)) Ks := by
    have hcomp_cont : ContinuousOn (fun y ↦ (fderiv ℝ F (h0 y, y, 0)).comp incl) Us := by
      have hmap : ContinuousOn (fun y : Es ↦ (h0 y, y, (0 : ℝ))) Us :=
        hh0_cont.prodMk (continuousOn_id.prodMk continuousOn_const)
      have hmaps : MapsTo (fun y : Es ↦ (h0 y, y, (0 : ℝ))) Us (Uf ×ˢ Us ×ˢ I) :=
        fun y hy ↦ ⟨hh0_mem y hy, hy, h0I⟩
      have hpost : Continuous fun T : (Ef × Es × ℝ) →L[ℝ] Ef ↦ T.comp incl :=
        ((ContinuousLinearMap.compL ℝ Ef (Ef × Es × ℝ) Ef).flip incl).continuous
      exact hpost.comp_continuousOn (hF_fderiv_cont.comp hmap hmaps)
    exact (hcomp_cont.congr hL_eq).mono hcrit.2.1
  have hspec : ∀ y ∈ Ks, ∀ z ∈ Dynamics.complexifiedSpectrum
      (fderiv ℝ (fun x ↦ f x y 0) (h0 y)).toLinearMap, z.re ≠ 0 :=
    fun y hy z hz ↦ (hcrit.2.2.2 y (hcrit.2.1 hy)).2 z hz
  obtain ⟨P, C, α, hdich⟩ := exists_uniformExpDichotomy_of_compact hcrit.1 hL_cont hspec
  exact ⟨P, C, α, hdich, hdich.2.1, fun y hy ↦ (hdich.2.2.2.1 y hy).hasSpectralGap, inferInstance⟩

end UniformDichotomy

/-! ### Section 3: Non-degenerate saddle critical-manifold witness -/

section Witnesses

-- Non-degenerate saddle-type hyperbolic critical manifold on `(ℝ × ℝ) × ℝ`:
-- `f((x₁, x₂), y, ε) = (-2 (x₁ - y²), 3 (x₂ + y))` along `h0(y) = (y², -y)` on `[-1, 1]`.
example :
    ∃ (P : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (C α : ℝ),
      HasUniformExpDichotomy
        (fun y : ℝ ↦ fderiv ℝ (fun x : ℝ × ℝ ↦ (-2 * (x.1 - y ^ 2), 3 * (x.2 + y))) (y ^ 2, -y))
        (Icc (-1 : ℝ) 1) P C α ∧
      HasUniformSpectralGap
        (fun y : ℝ ↦ fderiv ℝ (fun x : ℝ × ℝ ↦ (-2 * (x.1 - y ^ 2), 3 * (x.2 + y))) (y ^ 2, -y))
        (Icc (-1 : ℝ) 1) α := by
  let f : (ℝ × ℝ) → ℝ → ℝ → ℝ × ℝ := fun x y _ ↦ (-2 * (x.1 - y ^ 2), 3 * (x.2 + y))
  let h0 : ℝ → ℝ × ℝ := fun y ↦ (y ^ 2, -y)
  have hf_cd : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) := by
    have h1 : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ -2 * (q.1.1 - q.2.1 ^ 2)) :=
      contDiff_const.mul ((contDiff_fst.comp contDiff_fst).sub
        ((contDiff_fst.comp contDiff_snd).pow 2))
    have h2 : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ 3 * (q.1.2 + q.2.1)) :=
      contDiff_const.mul ((contDiff_snd.comp contDiff_fst).add
        (contDiff_fst.comp contDiff_snd))
    exact h1.prodMk h2
  have hh0_cont : Continuous h0 := (continuous_pow 2).prodMk continuous_neg
  let L₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((-2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hderiv : ∀ y : ℝ, HasFDerivAt (fun x : ℝ × ℝ ↦ f x y 0) L₀ (h0 y) := fun y ↦ by
    have h1 : HasFDerivAt (fun x : ℝ × ℝ ↦ -2 * (x.1 - y ^ 2))
        ((-2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (h0 y) := by
      simpa using ((hasFDerivAt_fst.sub (hasFDerivAt_const (y ^ 2) (h0 y))).const_mul (-2 : ℝ))
    have h2 : HasFDerivAt (fun x : ℝ × ℝ ↦ 3 * (x.2 + y))
        ((3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (h0 y) := by
      simpa using ((hasFDerivAt_snd.add (hasFDerivAt_const y (h0 y))).const_mul (3 : ℝ))
    exact h1.prodMk h2
  have hspecL₀ : ∀ z ∈ Dynamics.complexifiedSpectrum L₀.toLinearMap, z.re ≠ 0 := by
    let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
      Module.Basis.ofEquivFun (LinearEquiv.finTwoArrow ℝ ℝ).symm
    have hb0 : b 0 = (1, 0) := by ext <;> simp [b, LinearEquiv.finTwoArrow]
    have hb1 : b 1 = (0, 1) := by ext <;> simp [b, LinearEquiv.finTwoArrow]
    let d : Fin 2 → ℝ := fun i ↦ if i = 0 then -2 else 3
    have hdiag : ∀ i : Fin 2, L₀.toLinearMap (b i) = d i • b i := fun i ↦ by
      fin_cases i
      · simp [hb0, L₀, d]
      · simp [hb1, L₀, d]
    intro z hz
    rw [Dynamics.mem_complexifiedSpectrum_iff_of_basis_diagonal b hdiag] at hz
    rcases hz with ⟨i, rfl⟩
    fin_cases i <;> norm_num [d]
  have hnh : Dynamics.IsNormallyHyperbolicFast f univ univ h0 := by
    refine ⟨⟨isOpen_univ, isOpen_univ, fun _ _ ↦ mem_univ _, fun y _ ↦ by simp [f, h0]⟩, ?_⟩
    intro y _
    refine ⟨(hderiv y).differentiableAt, ?_⟩
    rw [(hderiv y).fderiv]
    exact hspecL₀
  exact exists_uniformExpDichotomy_of_compactNormallyHyperbolicCritical
    isOpen_univ (mem_univ 0) hf_cd.contDiffOn hh0_cont.continuousOn
    ⟨isCompact_Icc, subset_univ _, hnh⟩

-- Sharpness check: compactness of `K` is necessary — `y ↦ (-y) • id` is pointwise hyperbolic on
-- the non-compact set `(0, ∞)` yet admits no uniform spectral gap.
example :
    ¬ ∃ γ : ℝ, HasUniformSpectralGap (fun y : ℝ ↦ (-y) • ContinuousLinearMap.id ℝ ℝ)
      (Set.Ioi (0 : ℝ)) γ := by
  rintro ⟨γ, hγ_pos, hgap, _⟩
  have hy_mem : (γ / 2 : ℝ) ∈ Set.Ioi (0 : ℝ) := half_pos hγ_pos
  have hspec : ((-(γ / 2) : ℝ) : ℂ) ∈ Dynamics.complexifiedSpectrum
      (((-(γ / 2)) • ContinuousLinearMap.id ℝ ℝ).toLinearMap) :=
    Dynamics.mem_complexifiedSpectrum_of_smul (v := (1 : ℝ)) one_ne_zero (by simp)
  have hle := (hgap (γ / 2) hy_mem).le_abs_re hspec
  simp only [Complex.ofReal_re, abs_neg, abs_of_pos (half_pos hγ_pos)] at hle
  linarith

end Witnesses

end PaperLib.Dynamics.Hyperbolic.SingularPerturbation
