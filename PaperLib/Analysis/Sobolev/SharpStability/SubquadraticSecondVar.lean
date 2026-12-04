module

public import PaperLib.Analysis.Sobolev.SharpStability.SubquadraticDensity

import PaperLib.Analysis.Sobolev.SharpStability.D1p0Compactness
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Subquadratic `D^{1,p}_0` Spectral Gap and Second-Variation `L²` Helpers (`1 < p < n`, `2 < p*`)

This module extends the linearized `p`-Laplace spectral gap from compactly supported smooth
functions constant near the origin (`flatOriginSubmodule n`) to the full energy space
`D^{1,p}_0(ℝⁿ)` under weighted `L²(|V'(‖y‖)|^{p-2})` gradient integrability, and supplies the
symmetric square-root operator `talentiSecondVarSqrt` together with weak `L²` identification
and `D^{1,p}_0` weak-limit orthogonality lemmas needed for subquadratic coercivity (`1 < p ≤ 2`).

## Main declarations

* `TauCeti.talenti_secondVar_spectral_gap_d1p0`:
  full `D^{1,p}_0(ℝⁿ)` linearized `p`-Laplace spectral gap across `1 < p < n`, `2 < p*` under
  integrability of `|V'(‖y‖)|^{p-2} * ‖∇w(y)‖²`.
* `TauCeti.orthogonality_of_tendsto_toWeakSpace_d1p0`:
  preservation of `(n + 2)`-orthogonality under weak convergence in `D^{1,p}_0(ℝⁿ)`.
* `TauCeti.talentiSecondVarSqrt`:
  symmetric pointwise square root `T_y(ξ)` of
  `PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ξ`.
* `TauCeti.integrable_talentiLinMass_pos_of_ne`:
  strict positivity of `talentiLinMass` for nonzero `w ∈ D^{1,p}_0(ℝⁿ)`.
* `TauCeti.ae_eq_talentiSecondVarSqrt_of_weak_limit`:
  almost everywhere identification of weak `L²` limits of `talentiSecondVarSqrt p y (ζ_k y)`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Module Real Set
  TopologicalSpace Topology
open scoped BigOperators ContDiff Convolution Distributions ENNReal Gradient NNReal
  RealInnerProductSpace

namespace TauCeti

/-! ### 1. Subquadratic weighted `D^{1,p}_0` spectral gap (`1 < p < n`, `2 < p*`) -/

section SubquadraticSpectralGap

private lemma volume_le_restrict_top_sub {n : ℕ} :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma pLaplaceSecondVar_aestronglyMeasurable {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_meas : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) (g y)) volume := by
  let E := EuclideanSpace ℝ (Fin n)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn1 : 1 ≤ n := by exact_mod_cast (hp0.trans hpn)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hae_ne : ∀ᵐ y : E ∂volume, y ≠ 0 := by rw [ae_iff]; simp
  have hV_grad_cont : Continuous (gradient (talentiProfile p) : E → E) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((contDiff_talentiProfile (n := n) hp).continuous_fderiv one_ne_zero)
  have hV_rpow_meas : Measurable (fun y : E ↦ ‖gradient (talentiProfile p) y‖ ^ (p - 2)) :=
    hV_grad_cont.norm.measurable.pow_const (p - 2)
  have her_meas : Measurable (fun y : E ↦ ‖y‖⁻¹ • y) :=
    (measurable_norm.inv).smul measurable_id
  have hinn : AEStronglyMeasurable (fun y : E ↦ ⟪g y, ‖y‖⁻¹ • y⟫) volume :=
    hg_meas.inner her_meas.aestronglyMeasurable
  have hexpr_meas : AEStronglyMeasurable (fun y : E ↦
      (p / 2) * ‖gradient (talentiProfile p) y‖ ^ (p - 2) *
        ((p - 1) * ⟪g y, ‖y‖⁻¹ • y⟫ ^ 2 +
          (‖g y‖ ^ 2 - ⟪g y, ‖y‖⁻¹ • y⟫ ^ 2))) volume :=
    (measurable_const.mul hV_rpow_meas).aestronglyMeasurable.mul
      (((hinn.pow 2).const_mul (p - 1)).add ((hg_meas.norm.pow 2).sub (hinn.pow 2)))
  refine hexpr_meas.congr (hae_ne.mono fun y hy ↦ ?_)
  dsimp only
  rw [pLaplaceSecondVar_gradient_talentiProfile_of_ne hp hpn hy,
    norm_gradient_talentiProfile hp hpn y]

private lemma integrable_pLaplaceSecondVar_of_weighted_grad_sq {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_meas : AEStronglyMeasurable g volume)
    (hint : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖g y‖ ^ 2) volume) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) (g y)) volume := by
  refine (hint.const_mul (max 1 (p - 1) * (p / 2))).mono'
    (pLaplaceSecondVar_aestronglyMeasurable hp hpn hg_meas) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (PDE.pLaplaceSecondVar_nonneg hp _ _),
    ← norm_gradient_talentiProfile hp hpn y]
  have hb := PDE.pLaplaceSecondVar_le_mul_norm_rpow_mul_norm_sq hp
    (gradient (talentiProfile p) y) (g y)
  linarith

private lemma abs_pLaplaceSecondVar_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℝ} (hp : 1 < p) (a ξ ζ : E) :
    |PDE.pLaplaceSecondVar p a ξ - PDE.pLaplaceSecondVar p a ζ| ≤
      (p / 2) * (1 + |p - 2|) * ‖a‖ ^ (p - 2) * (‖ξ - ζ‖ * ‖ξ + ζ‖) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [PDE.pLaplaceSecondVar_zero_left, sub_self, abs_zero, norm_zero]
    have : 0 ≤ (0 : ℝ) ^ (p - 2) := Real.rpow_nonneg le_rfl _
    positivity
  · rw [PDE.pLaplaceSecondVar_of_ne p ha, PDE.pLaplaceSecondVar_of_ne p ha, ← mul_sub]
    have h1 : ‖ξ‖ ^ 2 - ‖ζ‖ ^ 2 = ⟪ξ - ζ, ξ + ζ⟫ := by
      rw [inner_add_right, inner_sub_left, inner_sub_left, real_inner_comm ζ ξ,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
    have h2 : ⟪a, ξ⟫ ^ 2 / ‖a‖ ^ 2 - ⟪a, ζ⟫ ^ 2 / ‖a‖ ^ 2 =
        (⟪a, ξ - ζ⟫ * ⟪a, ξ + ζ⟫) / ‖a‖ ^ 2 := by
      rw [inner_sub_right, inner_add_right, ← sub_div]; congr 1; ring
    have hsub_rew : (‖ξ‖ ^ 2 + (p - 2) * (⟪a, ξ⟫ ^ 2 / ‖a‖ ^ 2)) -
        (‖ζ‖ ^ 2 + (p - 2) * (⟪a, ζ⟫ ^ 2 / ‖a‖ ^ 2)) =
        (‖ξ‖ ^ 2 - ‖ζ‖ ^ 2) +
          (p - 2) * (⟪a, ξ⟫ ^ 2 / ‖a‖ ^ 2 - ⟪a, ζ⟫ ^ 2 / ‖a‖ ^ 2) := by ring
    rw [hsub_rew, h1, h2, abs_mul,
      abs_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg a) _))]
    have hcs1 : |⟪ξ - ζ, ξ + ζ⟫| ≤ ‖ξ - ζ‖ * ‖ξ + ζ‖ := abs_real_inner_le_norm _ _
    have hcs2 : |(⟪a, ξ - ζ⟫ * ⟪a, ξ + ζ⟫) / ‖a‖ ^ 2| ≤ ‖ξ - ζ‖ * ‖ξ + ζ‖ := by
      have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos ha_pos),
        div_le_iff₀ (sq_pos_of_pos ha_pos)]
      calc |⟪a, ξ - ζ⟫| * |⟪a, ξ + ζ⟫|
          ≤ (‖a‖ * ‖ξ - ζ‖) * (‖a‖ * ‖ξ + ζ‖) :=
            mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
              (abs_nonneg _) (by positivity)
        _ = ‖ξ - ζ‖ * ‖ξ + ζ‖ * ‖a‖ ^ 2 := by ring
    have habs_sum :
        |⟪ξ - ζ, ξ + ζ⟫ + (p - 2) * ((⟪a, ξ - ζ⟫ * ⟪a, ξ + ζ⟫) / ‖a‖ ^ 2)| ≤
        (1 + |p - 2|) * (‖ξ - ζ‖ * ‖ξ + ζ‖) := by
      calc |⟪ξ - ζ, ξ + ζ⟫ + (p - 2) * ((⟪a, ξ - ζ⟫ * ⟪a, ξ + ζ⟫) / ‖a‖ ^ 2)|
          ≤ |⟪ξ - ζ, ξ + ζ⟫| +
              |(p - 2) * ((⟪a, ξ - ζ⟫ * ⟪a, ξ + ζ⟫) / ‖a‖ ^ 2)| := abs_add_le _ _
        _ = |⟪ξ - ζ, ξ + ζ⟫| +
              |p - 2| * |(⟪a, ξ - ζ⟫ * ⟪a, ξ + ζ⟫) / ‖a‖ ^ 2| := by rw [abs_mul]
        _ ≤ ‖ξ - ζ‖ * ‖ξ + ζ‖ + |p - 2| * (‖ξ - ζ‖ * ‖ξ + ζ‖) :=
            add_le_add hcs1 (mul_le_mul_of_nonneg_left hcs2 (abs_nonneg _))
        _ = (1 + |p - 2|) * (‖ξ - ζ‖ * ‖ξ + ζ‖) := by ring
    have := mul_le_mul_of_nonneg_left habs_sum
      (mul_nonneg (by positivity : 0 ≤ p / 2) (Real.rpow_nonneg (norm_nonneg a) (p - 2)))
    linarith

private lemma integrable_weighted_sub_add_sq {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg₁_meas : AEStronglyMeasurable g₁ volume)
    (hg₂_meas : AEStronglyMeasurable g₂ volume)
    (hg₁_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖g₁ y‖ ^ 2) volume)
    (hg₂_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖g₂ y‖ ^ 2) volume) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖g₁ y - g₂ y‖ ^ 2) volume ∧
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖g₁ y + g₂ y‖ ^ 2) volume := by
  let E := EuclideanSpace ℝ (Fin n)
  have hV_grad_cont : Continuous (gradient (talentiProfile p) : E → E) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((contDiff_talentiProfile (n := n) hp).continuous_fderiv one_ne_zero)
  have hV_meas : AEStronglyMeasurable
      (fun y : E ↦ |talentiRadialDeriv n p ‖y‖| ^ (p - 2)) volume :=
    (hV_grad_cont.norm.measurable.pow_const (p - 2)).aestronglyMeasurable.congr
      (ae_of_all _ fun y ↦ by dsimp only; rw [norm_gradient_talentiProfile hp hpn y])
  constructor
  · refine ((hg₁_int.add hg₂_int).const_mul 2).mono'
      (hV_meas.mul ((hg₁_meas.sub hg₂_meas).norm.pow 2)) (ae_of_all _ fun y ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)),
      ← mul_add, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (abs_nonneg _) _)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (g₁ y) (g₂ y)) 2
    nlinarith [sq_nonneg (‖g₁ y‖ - ‖g₂ y‖)]
  · refine ((hg₁_int.add hg₂_int).const_mul 2).mono'
      (hV_meas.mul ((hg₁_meas.add hg₂_meas).norm.pow 2)) (ae_of_all _ fun y ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)),
      ← mul_add, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (abs_nonneg _) _)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (g₁ y) (g₂ y)) 2
    nlinarith [sq_nonneg (‖g₁ y‖ - ‖g₂ y‖)]

/-- Weighted `L²(|V'|^{p-2})` Cauchy–Schwarz continuity of `∫ PDE.pLaplaceSecondVar p (∇V) g`. -/
private lemma abs_integral_pLaplaceSecondVar_sub_le {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg₁_meas : AEStronglyMeasurable g₁ volume)
    (hg₂_meas : AEStronglyMeasurable g₂ volume)
    (hg₁_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖g₁ y‖ ^ 2) volume)
    (hg₂_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖g₂ y‖ ^ 2) volume) :
    |(∫ y : EuclideanSpace ℝ (Fin n),
        PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) (g₁ y)) -
      ∫ y : EuclideanSpace ℝ (Fin n),
        PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) (g₂ y)| ≤
      (p / 2) * (1 + |p - 2|) *
        Real.sqrt (∫ y : EuclideanSpace ℝ (Fin n),
          |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖g₁ y - g₂ y‖ ^ 2) *
        Real.sqrt (∫ y : EuclideanSpace ℝ (Fin n),
          |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖g₁ y + g₂ y‖ ^ 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn1 : 1 ≤ n := by exact_mod_cast (hp0.trans hpn)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hae_ne : ∀ᵐ y : E ∂volume, y ≠ 0 := by rw [ae_iff]; simp
  have hV_grad_cont : Continuous (gradient (talentiProfile p) : E → E) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((contDiff_talentiProfile (n := n) hp).continuous_fderiv one_ne_zero)
  have hV_half_meas : Measurable (fun y : E ↦
      |talentiRadialDeriv n p ‖y‖| ^ ((p - 2) / 2)) := by
    have h1 : Continuous (fun y : E ↦ |talentiRadialDeriv n p ‖y‖|) :=
      (funext fun y ↦ (norm_gradient_talentiProfile hp hpn y).symm) ▸ hV_grad_cont.norm
    exact h1.measurable.pow_const ((p - 2) / 2)
  obtain ⟨hsub_int, hadd_int⟩ :=
    integrable_weighted_sub_add_sq hp hpn hg₁_meas hg₂_meas hg₁_int hg₂_int
  let f₁ : E → ℝ := fun y ↦ |talentiRadialDeriv n p ‖y‖| ^ ((p - 2) / 2) * ‖g₁ y - g₂ y‖
  let f₂ : E → ℝ := fun y ↦ |talentiRadialDeriv n p ‖y‖| ^ ((p - 2) / 2) * ‖g₁ y + g₂ y‖
  have hf₁_sq : (fun y ↦ f₁ y ^ 2) =ᵐ[volume] fun y ↦
      |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖g₁ y - g₂ y‖ ^ 2 :=
    hae_ne.mono fun y hy ↦ by
      dsimp only [f₁]
      have hpos : 0 < |talentiRadialDeriv n p ‖y‖| :=
        abs_talentiRadialDeriv_pos hp hpn (norm_pos_iff.mpr hy)
      rw [mul_pow, ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hpos.le,
        show (p - 2) / 2 * (2 : ℕ) = p - 2 by push_cast; ring]
  have hf₂_sq : (fun y ↦ f₂ y ^ 2) =ᵐ[volume] fun y ↦
      |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖g₁ y + g₂ y‖ ^ 2 :=
    hae_ne.mono fun y hy ↦ by
      dsimp only [f₂]
      have hpos : 0 < |talentiRadialDeriv n p ‖y‖| :=
        abs_talentiRadialDeriv_pos hp hpn (norm_pos_iff.mpr hy)
      rw [mul_pow, ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hpos.le,
        show (p - 2) / 2 * (2 : ℕ) = p - 2 by push_cast; ring]
  have hf₁_mem : MemLp f₁ 2 volume :=
    (memLp_two_iff_integrable_sq
      (hV_half_meas.aestronglyMeasurable.mul (hg₁_meas.sub hg₂_meas).norm)).mpr
      (hsub_int.congr hf₁_sq.symm)
  have hf₂_mem : MemLp f₂ 2 volume :=
    (memLp_two_iff_integrable_sq
      (hV_half_meas.aestronglyMeasurable.mul (hg₁_meas.add hg₂_meas).norm)).mpr
      (hadd_int.congr hf₂_sq.symm)
  have hf₁_r : MemLp f₁ (ENNReal.ofReal 2) volume := by simpa using hf₁_mem
  have hf₂_r : MemLp f₂ (ENNReal.ofReal 2) volume := by simpa using hf₂_mem
  have hhold := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    hf₁_r hf₂_r
  have hr1 : (∫ y : E, ‖f₁ y‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
      Real.sqrt (∫ y : E, |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖g₁ y - g₂ y‖ ^ 2) := by
    rw [← Real.sqrt_eq_rpow]
    congr 1
    refine integral_congr_ae (hf₁_sq.mono fun y hy ↦ ?_)
    dsimp only at hy ⊢
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, hy]
  have hr2 : (∫ y : E, ‖f₂ y‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
      Real.sqrt (∫ y : E, |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖g₁ y + g₂ y‖ ^ 2) := by
    rw [← Real.sqrt_eq_rpow]
    congr 1
    refine integral_congr_ae (hf₂_sq.mono fun y hy ↦ ?_)
    dsimp only at hy ⊢
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, hy]
  have hpt_ae : ∀ᵐ y : E ∂volume,
      |PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) (g₁ y) -
        PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) (g₂ y)| ≤
      (p / 2) * (1 + |p - 2|) * (‖f₁ y‖ * ‖f₂ y‖) :=
    hae_ne.mono fun y hy ↦ by
      refine (abs_pLaplaceSecondVar_sub_le hp _ _ _).trans_eq ?_
      have hpos : 0 < |talentiRadialDeriv n p ‖y‖| :=
        abs_talentiRadialDeriv_pos hp hpn (norm_pos_iff.mpr hy)
      have hr : |talentiRadialDeriv n p ‖y‖| ^ ((p - 2) / 2) *
          |talentiRadialDeriv n p ‖y‖| ^ ((p - 2) / 2) =
          |talentiRadialDeriv n p ‖y‖| ^ (p - 2) := by
        rw [← Real.rpow_add hpos]; congr 1; ring
      rw [norm_gradient_talentiProfile hp hpn y,
        Real.norm_of_nonneg (by dsimp [f₁]; positivity),
        Real.norm_of_nonneg (by dsimp [f₂]; positivity)]
      dsimp only [f₁, f₂]
      linear_combination (p / 2) * (1 + |p - 2|) *
        ‖g₁ y - g₂ y‖ * ‖g₁ y + g₂ y‖ * hr.symm
  have hint1 := integrable_pLaplaceSecondVar_of_weighted_grad_sq hp hpn hg₁_meas hg₁_int
  have hint2 := integrable_pLaplaceSecondVar_of_weighted_grad_sq hp hpn hg₂_meas hg₂_int
  have hint_f12 :=
    (hf₁_mem.norm.integrable_mul hf₂_mem.norm).const_mul ((p / 2) * (1 + |p - 2|))
  rw [← integral_sub hint1 hint2]
  calc |∫ y : E, (PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) (g₁ y) -
        PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) (g₂ y))|
      ≤ ∫ y : E, |PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) (g₁ y) -
        PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) (g₂ y)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y : E, (p / 2) * (1 + |p - 2|) * (‖f₁ y‖ * ‖f₂ y‖) :=
        integral_mono_ae (hint1.sub hint2).abs hint_f12 hpt_ae
    _ = (p / 2) * (1 + |p - 2|) * ∫ y : E, ‖f₁ y‖ * ‖f₂ y‖ := integral_const_mul _ _
    _ ≤ (p / 2) * (1 + |p - 2|) *
          ((∫ y : E, ‖f₁ y‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
            (∫ y : E, ‖f₂ y‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hhold (by positivity)
    _ = _ := by rw [hr1, hr2]; ring

/-- **Full `D^{1,p}_0(ℝⁿ)` linearized `p`-Laplace spectral gap** (`1 < p < n`, `2 < p*`):
extends `talenti_secondVar_spectral_gap_of_compactSupport_contDiff` to every `w ∈ D^{1,p}_0(ℝⁿ)`
satisfying the `(n + 2)` orthogonality conditions and `∫ |V'(‖y‖)|^{p-2} ‖∇w(y)‖² < ∞`. -/
theorem talenti_secondVar_spectral_gap_d1p0 {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) (hps2 : 2 < sobolevConjugate n p)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (w : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p))
    (hw_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      |talentiRadialDeriv n p ‖y‖| ^ (p - 2) *
        ‖(w : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
            (⊤ : Opens (EuclideanSpace ℝ (Fin n))))) y‖ ^ 2) volume)
    (horth :
      let fv := (D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn) w :
        EuclideanSpace ℝ (Fin n) → ℝ)
      (∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiAmpMode p y * fv y = 0) ∧
      (∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiDilMode p y * fv y = 0) ∧
      (∀ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiTransMode p i y * fv y = 0)) :
    (p / 2) * talentiSpectralGap n p *
        talentiLinMass n p (D1p0.sobolevEmbeddingL
          (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn) w) ≤
      ∫ y : EuclideanSpace ℝ (Fin n),
        PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y)
          ((w : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
            ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
              (⊤ : Opens (EuclideanSpace ℝ (Fin n))))) y) := by
  rcases le_total 2 p with hp2 | hp2
  · exact talenti_secondVar_spectral_gap_d1p0_of_two_le hp2 hpn w horth
  let E := EuclideanSpace ℝ (Fin n)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hps_fact : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevConjugate n p)) :=
    ⟨one_le_ofReal_sobolevConjugate hp hpn⟩
  let hexp := sobolevConjugate_inv_add_finrank_inv_of_pos hp0 hpn
  let nu : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  have hnu_one : (volume : Measure E) ≤ (1 : ℝ≥0∞) • nu := by
    rw [one_smul]; exact volume_le_restrict_top_sub
  let isoLp : Lp ℝ (ENNReal.ofReal (sobolevConjugate n p)) nu →L[ℝ]
      Lp ℝ (ENNReal.ofReal (sobolevConjugate n p)) volume :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hnu_one
  let fw_lp := isoLp (D1p0.sobolevEmbeddingL hexp w)
  have hfw_ae : (fw_lp : E → ℝ) =ᵐ[volume] (D1p0.sobolevEmbeddingL hexp w : E → ℝ) :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hnu_one (D1p0.sobolevEmbeddingL hexp w)
  let L := talentiOrthogonalityLpCLM n p hp hpn hps2
  have hLw : L fw_lp = 0 := by
    rw [talentiOrthogonalityLpCLM_apply_eq_zero_iff]
    refine ⟨?_, ?_, fun i ↦ ?_⟩
    · exact (integral_congr_ae (hfw_ae.mono fun y hy ↦ by rw [hy])).trans horth.1
    · exact (integral_congr_ae (hfw_ae.mono fun y hy ↦ by rw [hy])).trans horth.2.1
    · exact (integral_congr_ae (hfw_ae.mono fun y hy ↦ by rw [hy])).trans (horth.2.2 i)
  obtain ⟨R₀, G, C_G, hCG_nn, hR₀_mem, hG_inv, hG_lp, hG_en⟩ :=
    exists_flatOrigin_orthogonality_corrector hp hpn hps2
  have hex_φ (k : ℕ) := exists_flatOrigin_approx_weighted_of_le_two hp hp2 hpn hps2 w hw_int
    (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  choose ψ_k hψ_lp hψ_en using hex_φ
  let ιLp (φ : flatOriginSubmodule n) : Lp ℝ (ENNReal.ofReal (sobolevConjugate n p)) volume :=
    (φ.2.1.continuous.memLp_of_hasCompactSupport
      (μ := volume) (p := ENNReal.ofReal (sobolevConjugate n p)) φ.2.2.1).toLp φ.1
  let z_k : ℕ → R₀ := fun k ↦ ⟨L (ιLp (ψ_k k)), hR₀_mem (ψ_k k)⟩
  let φ_k : ℕ → flatOriginSubmodule n := fun k ↦ ψ_k k - G (z_k k)
  have hιLp_sub (φ₁ φ₂ : flatOriginSubmodule n) : ιLp (φ₁ - φ₂) = ιLp φ₁ - ιLp φ₂ := by
    apply Lp.ext
    filter_upwards [(φ₁ - φ₂).2.1.continuous.memLp_of_hasCompactSupport
        (φ₁ - φ₂).2.2.1 |>.coeFn_toLp,
      Lp.coeFn_sub (ιLp φ₁) (ιLp φ₂),
      (φ₁.2.1.continuous.memLp_of_hasCompactSupport φ₁.2.2.1).coeFn_toLp,
      (φ₂.2.1.continuous.memLp_of_hasCompactSupport φ₂.2.2.1).coeFn_toLp]
      with y h12 hsub h1 h2
    rw [h12, hsub, Pi.sub_apply, h1, h2]; rfl
  have hzk_norm (k : ℕ) : ‖z_k k‖ ≤ ‖L‖ * (1 / ((k : ℝ) + 1)) := by
    change ‖L (ιLp (ψ_k k))‖ ≤ _
    rw [← sub_zero (L (ιLp (ψ_k k))), ← hLw, ← map_sub]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hψ_lp k).le (norm_nonneg L))
  have hzk_lim : Tendsto (fun k ↦ ‖z_k k‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hzk_norm
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ‖L‖)
  have hφ_lp_lim : Tendsto (fun k ↦ ιLp (φ_k k)) atTop (𝓝 fw_lp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound_lim : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) + C_G * ‖z_k k‖) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.add (hzk_lim.const_mul C_G)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hbound_lim
    calc ‖ιLp (φ_k k) - fw_lp‖
        = ‖(ιLp (ψ_k k) - fw_lp) - ιLp (G (z_k k))‖ := by
          dsimp [φ_k]; rw [hιLp_sub, sub_right_comm]
      _ ≤ ‖ιLp (ψ_k k) - fw_lp‖ + ‖ιLp (G (z_k k))‖ := norm_sub_le _ _
      _ ≤ 1 / ((k : ℝ) + 1) + C_G * ‖z_k k‖ := add_le_add (hψ_lp k).le (hG_lp (z_k k))
  have hLφ_zero (k : ℕ) : L (ιLp (φ_k k)) = 0 := by
    dsimp [φ_k]
    rw [hιLp_sub, map_sub, hG_inv (z_k k), sub_self]
  have hgap_k (k : ℕ) :
      (p / 2) * talentiSpectralGap n p * talentiLinMass n p (ιLp (φ_k k)) ≤
        ∫ y : E, PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y)
          (gradient (φ_k k).1 y) := by
    have hval_ae : (ιLp (φ_k k) : E → ℝ) =ᵐ[volume] (φ_k k).1 :=
      ((φ_k k).2.1.continuous.memLp_of_hasCompactSupport (φ_k k).2.2.1).coeFn_toLp
    have horth_φ := (talentiOrthogonalityLpCLM_apply_eq_zero_iff hp hpn hps2 (ιLp (φ_k k))).mp
      (hLφ_zero k)
    have hamp : ∫ y : E, talentiProfile p y ^ (sobolevConjugate n p - 2) *
        talentiAmpMode p y * (φ_k k).1 y = 0 :=
      (integral_congr_ae (hval_ae.mono fun y hy ↦ by rw [hy])).symm.trans horth_φ.1
    have hdil : ∫ y : E, talentiProfile p y ^ (sobolevConjugate n p - 2) *
        talentiDilMode p y * (φ_k k).1 y = 0 :=
      (integral_congr_ae (hval_ae.mono fun y hy ↦ by rw [hy])).symm.trans horth_φ.2.1
    have htrans (i : Fin n) : ∫ y : E, talentiProfile p y ^ (sobolevConjugate n p - 2) *
        talentiTransMode p i y * (φ_k k).1 y = 0 :=
      (integral_congr_ae (hval_ae.mono fun y hy ↦ by rw [hy])).symm.trans (horth_φ.2.2 i)
    have hmass_eq : talentiLinMass n p (ιLp (φ_k k)) = talentiLinMass n p (φ_k k).1 := by
      have hint_eq : ∫ y : E, talentiProfile p y ^ (sobolevConjugate n p - 2) *
          (ιLp (φ_k k) : E → ℝ) y ^ 2 =
          ∫ y : E, talentiProfile p y ^ (sobolevConjugate n p - 2) * (φ_k k).1 y ^ 2 :=
        integral_congr_ae (hval_ae.mono fun y hy ↦ by dsimp only; rw [hy])
      rw [talentiLinMass_def, talentiLinMass_def, hint_eq]
    rw [hmass_eq]
    exact talenti_secondVar_spectral_gap_of_compactSupport_contDiff hp hpn
      (φ_k k).2.1 (φ_k k).2.2.1
      (integrable_weighted_grad_sq_of_mem_flatOriginSubmodule hp hpn (φ_k k).2)
      hamp hdil htrans
  have hφ_en_lim : Tendsto (fun k ↦ ∫ y : E,
      |talentiRadialDeriv n p ‖y‖| ^ (p - 2) *
        ‖gradient (φ_k k).1 y - (w.1 : E → E) y‖ ^ 2) atTop (𝓝 0) := by
    have hbound2_lim : Tendsto (fun k : ℕ ↦ 2 * (1 / ((k : ℝ) + 1) + C_G * ‖z_k k‖ ^ 2))
        atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.add
        ((hzk_lim.pow 2).const_mul C_G)).const_mul 2
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)) (fun k ↦ ?_) hbound2_lim
    have hgrad_sub (y : E) : gradient (φ_k k).1 y =
        gradient (ψ_k k).1 y - gradient (G (z_k k)).1 y := by
      have hcoe : (φ_k k).1 = (ψ_k k).1 - (G (z_k k)).1 := rfl
      apply (InnerProductSpace.toDual ℝ E).injective
      rw [hcoe, toDual_gradient,
        fderiv_sub ((ψ_k k).2.1.differentiable one_ne_zero y)
          ((G (z_k k)).2.1.differentiable one_ne_zero y),
        map_sub, toDual_gradient, toDual_gradient]
    have hgw_meas : AEStronglyMeasurable (w.1 : E → E) volume :=
      (Lp.aestronglyMeasurable w.1).mono_measure volume_le_restrict_top_sub
    have hgφ_meas : AEStronglyMeasurable (gradient (φ_k k).1) volume :=
      ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        ((φ_k k).2.1.continuous_fderiv one_ne_zero)).aestronglyMeasurable
    have hgψ_meas : AEStronglyMeasurable (gradient (ψ_k k).1) volume :=
      ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        ((ψ_k k).2.1.continuous_fderiv one_ne_zero)).aestronglyMeasurable
    have hint_diff := (integrable_weighted_sub_add_sq hp hpn hgφ_meas hgw_meas
      (integrable_weighted_grad_sq_of_mem_flatOriginSubmodule hp hpn (φ_k k).2) hw_int).1
    have hint_ψw := (integrable_weighted_sub_add_sq hp hpn hgψ_meas hgw_meas
      (integrable_weighted_grad_sq_of_mem_flatOriginSubmodule hp hpn (ψ_k k).2) hw_int).1
    have hint_G := integrable_weighted_grad_sq_of_mem_flatOriginSubmodule hp hpn (G (z_k k)).2
    calc ∫ y : E, |talentiRadialDeriv n p ‖y‖| ^ (p - 2) *
            ‖gradient (φ_k k).1 y - (w.1 : E → E) y‖ ^ 2
        ≤ ∫ y : E, 2 * (|talentiRadialDeriv n p ‖y‖| ^ (p - 2) *
            ‖gradient (ψ_k k).1 y - (w.1 : E → E) y‖ ^ 2 +
          |talentiRadialDeriv n p ‖y‖| ^ (p - 2) *
            ‖gradient (G (z_k k)).1 y‖ ^ 2) := by
          refine integral_mono hint_diff ((hint_ψw.add hint_G).const_mul 2) fun y ↦ ?_
          dsimp only
          rw [hgrad_sub y, ← mul_add, mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (abs_nonneg _) _)
          have hrew : gradient (ψ_k k).1 y - gradient (G (z_k k)).1 y - (w.1 : E → E) y =
              (gradient (ψ_k k).1 y - (w.1 : E → E) y) - gradient (G (z_k k)).1 y := by abel
          rw [hrew]
          have htri := norm_sub_le (gradient (ψ_k k).1 y - (w.1 : E → E) y)
            (gradient (G (z_k k)).1 y)
          have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (‖gradient (ψ_k k).1 y - (w.1 : E → E) y‖ -
            ‖gradient (G (z_k k)).1 y‖)]
      _ = 2 * ((∫ y : E, |talentiRadialDeriv n p ‖y‖| ^ (p - 2) *
            ‖gradient (ψ_k k).1 y - (w.1 : E → E) y‖ ^ 2) +
          ∫ y : E, |talentiRadialDeriv n p ‖y‖| ^ (p - 2) *
            ‖gradient (G (z_k k)).1 y‖ ^ 2) := by
          rw [integral_const_mul, integral_add hint_ψw hint_G]
      _ ≤ 2 * (1 / ((k : ℝ) + 1) + C_G * ‖z_k k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add (hψ_en k).le (hG_en (z_k k))) zero_le_two
  have hrhs_lim : Tendsto (fun k ↦ ∫ y : E,
      PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) (gradient (φ_k k).1 y))
      atTop (𝓝 (∫ y : E, PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) (w.1 y))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let W_w : ℝ := ∫ y : E, |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖w.1 y‖ ^ 2
    have hsqrt1 : Tendsto (fun k ↦ Real.sqrt (∫ y : E,
        |talentiRadialDeriv n p ‖y‖| ^ (p - 2) *
          ‖gradient (φ_k k).1 y - (w.1 : E → E) y‖ ^ 2)) atTop (𝓝 0) := by
      have h := Real.continuous_sqrt.continuousAt.tendsto.comp hφ_en_lim
      simpa only [Function.comp_def, Real.sqrt_zero] using h
    have hsqrt2 : Tendsto (fun k ↦ Real.sqrt (2 * (∫ y : E,
        |talentiRadialDeriv n p ‖y‖| ^ (p - 2) *
          ‖gradient (φ_k k).1 y - (w.1 : E → E) y‖ ^ 2) + 8 * W_w))
        atTop (𝓝 (Real.sqrt (2 * 0 + 8 * W_w))) := by
      have h := Real.continuous_sqrt.continuousAt.tendsto.comp
        ((hφ_en_lim.const_mul 2).add (tendsto_const_nhds (x := 8 * W_w)))
      simpa only [Function.comp_def] using h
    have hbound3_lim : Tendsto (fun k ↦ (p / 2) * (1 + |p - 2|) *
        Real.sqrt (∫ y : E,
          |talentiRadialDeriv n p ‖y‖| ^ (p - 2) *
            ‖gradient (φ_k k).1 y - (w.1 : E → E) y‖ ^ 2) *
        Real.sqrt (2 * (∫ y : E,
          |talentiRadialDeriv n p ‖y‖| ^ (p - 2) *
            ‖gradient (φ_k k).1 y - (w.1 : E → E) y‖ ^ 2) + 8 * W_w)) atTop (𝓝 0) := by
      have h := ((hsqrt1.const_mul ((p / 2) * (1 + |p - 2|))).mul hsqrt2)
      simpa only [mul_zero, zero_mul] using h
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hbound3_lim
    rw [Real.norm_eq_abs]
    have hgφ_meas : AEStronglyMeasurable (gradient (φ_k k).1) volume :=
      ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        ((φ_k k).2.1.continuous_fderiv one_ne_zero)).aestronglyMeasurable
    have hgw_meas : AEStronglyMeasurable (w.1 : E → E) volume :=
      (Lp.aestronglyMeasurable w.1).mono_measure volume_le_restrict_top_sub
    have hint_φ := integrable_weighted_grad_sq_of_mem_flatOriginSubmodule hp hpn (φ_k k).2
    refine (abs_integral_pLaplaceSecondVar_sub_le hp hpn hgφ_meas hgw_meas hint_φ hw_int).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
    obtain ⟨hsub_int, hadd_int⟩ :=
      integrable_weighted_sub_add_sq hp hpn hgφ_meas hgw_meas hint_φ hw_int
    rw [← integral_const_mul 2, ← integral_const_mul 8,
      ← integral_add (hsub_int.const_mul 2) (hw_int.const_mul 8)]
    refine integral_mono hadd_int ((hsub_int.const_mul 2).add (hw_int.const_mul 8)) fun y ↦ ?_
    dsimp only
    have hrew : gradient (φ_k k).1 y + (w.1 : E → E) y =
        (gradient (φ_k k).1 y - (w.1 : E → E) y) + (2 : ℝ) • (w.1 : E → E) y := by
      rw [two_smul]; abel
    have htri : ‖gradient (φ_k k).1 y + (w.1 : E → E) y‖ ≤
        ‖gradient (φ_k k).1 y - (w.1 : E → E) y‖ + 2 * ‖(w.1 : E → E) y‖ := by
      rw [hrew]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hquad : ‖gradient (φ_k k).1 y + (w.1 : E → E) y‖ ^ 2 ≤
        2 * ‖gradient (φ_k k).1 y - (w.1 : E → E) y‖ ^ 2 + 8 * ‖(w.1 : E → E) y‖ ^ 2 := by
      nlinarith [sq_nonneg (‖gradient (φ_k k).1 y - (w.1 : E → E) y‖ - 2 * ‖(w.1 : E → E) y‖)]
    have := mul_le_mul_of_nonneg_left hquad
      (Real.rpow_nonneg (abs_nonneg (talentiRadialDeriv n p ‖y‖)) (p - 2))
    linarith
  have hlhs_lim : Tendsto (fun k ↦ (p / 2) * talentiSpectralGap n p *
      talentiLinMass n p (ιLp (φ_k k))) atTop
      (𝓝 ((p / 2) * talentiSpectralGap n p *
        talentiLinMass n p (D1p0.sobolevEmbeddingL hexp w))) := by
    have h1 := tendsto_talentiLinMass_of_tendsto_Lp hp hpn hps2 hφ_lp_lim
    have hmass_w : talentiLinMass n p fw_lp =
        talentiLinMass n p (D1p0.sobolevEmbeddingL hexp w) := by
      have hint_eq : ∫ y : E, talentiProfile p y ^ (sobolevConjugate n p - 2) *
          (fw_lp : E → ℝ) y ^ 2 =
          ∫ y : E, talentiProfile p y ^ (sobolevConjugate n p - 2) *
            (D1p0.sobolevEmbeddingL hexp w : E → ℝ) y ^ 2 :=
        integral_congr_ae (hfw_ae.mono fun y hy ↦ by dsimp only; rw [hy])
      rw [talentiLinMass_def, talentiLinMass_def, hint_eq]
    rw [← hmass_w]
    exact h1.const_mul _
  exact le_of_tendsto_of_tendsto' hlhs_lim hrhs_lim hgap_k

end SubquadraticSpectralGap

/-! ### 2. Weak-limit orthogonality and symmetric second-variation square root -/

section SecondVarSqrt

/-- `(n + 2)`-orthogonality passes to weak limits in `D^{1,p}_0(ℝⁿ)`. -/
theorem orthogonality_of_tendsto_toWeakSpace_d1p0 {n : ℕ} {p : ℝ}
    (hp1 : 1 < p) (hpn : p < n) (hps2 : 2 < sobolevConjugate n p)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    {w : ℕ → D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)}
    {w₀ : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)}
    (hweak : Tendsto
      (fun k ↦ toWeakSpace ℝ
        (D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) (w k))
      atTop
      (𝓝 (toWeakSpace ℝ
        (D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) w₀)))
    (horth : ∀ k,
      let fv := (D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn) (w k) :
        EuclideanSpace ℝ (Fin n) → ℝ)
      (∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiAmpMode p y * fv y = 0) ∧
      (∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiDilMode p y * fv y = 0) ∧
      (∀ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiTransMode p i y * fv y = 0)) :
    let fv₀ := (D1p0.sobolevEmbeddingL
      (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn) w₀ :
      EuclideanSpace ℝ (Fin n) → ℝ)
    (∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiAmpMode p y * fv₀ y = 0) ∧
    (∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiDilMode p y * fv₀ y = 0) ∧
    (∀ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiTransMode p i y * fv₀ y = 0) := by
  let E := EuclideanSpace ℝ (Fin n)
  have _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevConjugate n p)) :=
    ⟨one_le_ofReal_sobolevConjugate hp1 hpn⟩
  let hexp := sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn
  let nu : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  have hnu_one : (volume : Measure E) ≤ (1 : ℝ≥0∞) • nu := by
    rw [one_smul]; exact volume_le_restrict_top_sub
  let isoLp : Lp ℝ (ENNReal.ofReal (sobolevConjugate n p)) nu →L[ℝ]
      Lp ℝ (ENNReal.ofReal (sobolevConjugate n p)) volume :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hnu_one
  let L := talentiOrthogonalityLpCLM n p hp1 hpn hps2
  let M : D1p0 volume ⊤ (ENNReal.ofReal p) →L[ℝ] ℝ × ℝ × (Fin n → ℝ) :=
    (L.comp isoLp).comp (D1p0.sobolevEmbeddingL hexp)
  have hM_zero (k : ℕ) : M (w k) = 0 := by
    dsimp [M]
    rw [talentiOrthogonalityLpCLM_apply_eq_zero_iff]
    have hae := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hnu_one
      (D1p0.sobolevEmbeddingL hexp (w k))
    exact ⟨(integral_congr_ae (hae.mono fun y hy ↦ by rw [hy])).trans (horth k).1,
      (integral_congr_ae (hae.mono fun y hy ↦ by rw [hy])).trans (horth k).2.1,
      fun i ↦ (integral_congr_ae (hae.mono fun y hy ↦ by rw [hy])).trans ((horth k).2.2 i)⟩
  have hMw₀ : M w₀ = 0 := by
    have hweak_proj (f : StrongDual ℝ (ℝ × ℝ × (Fin n → ℝ))) : f (M w₀) = 0 := by
      have hlim := (tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) (f.comp M)
      have hz : (fun k ↦ (f.comp M) (w k)) = fun _ ↦ 0 := funext fun k ↦ by
        simp [hM_zero k]
      rw [hz] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    ext1
    · exact hweak_proj (ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin n → ℝ)))
    · ext1
      · exact hweak_proj ((ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin n → ℝ))))
      · ext i
        exact hweak_proj (((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) i).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin n → ℝ))))
  have horth₀ := (talentiOrthogonalityLpCLM_apply_eq_zero_iff hp1 hpn hps2
    (isoLp (D1p0.sobolevEmbeddingL hexp w₀))).mp hMw₀
  have hae₀ := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hnu_one
    (D1p0.sobolevEmbeddingL hexp w₀)
  exact ⟨(integral_congr_ae (hae₀.mono fun y hy ↦ by rw [hy])).symm.trans horth₀.1,
    (integral_congr_ae (hae₀.mono fun y hy ↦ by rw [hy])).symm.trans horth₀.2.1,
    fun i ↦ (integral_congr_ae (hae₀.mono fun y hy ↦ by rw [hy])).symm.trans (horth₀.2.2 i)⟩

/-- Pointwise symmetric square root of the radial-tangential quadratic form
`y ↦ pLaplaceSecondVar p (gradient (talentiProfile p) y)` on `EuclideanSpace ℝ (Fin n)`:
at `y ≠ 0`, `‖T y ξ‖² = pLaplaceSecondVar p (∇V y) ξ` and `⟪T y ξ, η⟫ = ⟪ξ, T y η⟫`. -/
def talentiSecondVarSqrt {n : ℕ} (p : ℝ)
    (y ξ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if y = 0 then 0 else
    Real.sqrt (p / 2) •
      (|talentiRadialDeriv n p ‖y‖| ^ ((p - 2) / 2) •
        (((Real.sqrt (p - 1) - 1) * ⟪ξ, ‖y‖⁻¹ • y⟫) • (‖y‖⁻¹ • y) + ξ))

@[simp]
theorem talentiSecondVarSqrt_zero_left {n : ℕ} (p : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    talentiSecondVarSqrt p 0 ξ = 0 := by
  simp [talentiSecondVarSqrt]

@[simp]
theorem talentiSecondVarSqrt_zero_right {n : ℕ} (p : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    talentiSecondVarSqrt p y 0 = 0 := by
  by_cases hy : y = 0
  · simp [talentiSecondVarSqrt, hy]
  · simp [talentiSecondVarSqrt, hy]

/-- Squared Euclidean norm of `talentiSecondVarSqrt p y ξ` equals
`PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ξ` whenever `y ≠ 0`. -/
theorem norm_sq_talentiSecondVarSqrt {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖talentiSecondVarSqrt p y ξ‖ ^ 2 =
      PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ξ := by
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
  let e : EuclideanSpace ℝ (Fin n) := ‖y‖⁻¹ • y
  have he_norm : ‖e‖ = 1 := by
    dsimp [e]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have he_sq : ‖e‖ ^ 2 = 1 := by rw [he_norm, one_pow]
  let α : ℝ := Real.sqrt (p - 1) - 1
  let c : ℝ := ⟪ξ, e⟫
  have hinner_vec : ‖(α * c) • e + ξ‖ ^ 2 =
      (p - 1) * c ^ 2 + (‖ξ‖ ^ 2 - c ^ 2) := by
    rw [norm_add_sq_real, norm_smul, real_inner_smul_left,
      Real.norm_eq_abs, mul_pow, sq_abs, he_sq, mul_one]
    have hsqrt : Real.sqrt (p - 1) ^ 2 = p - 1 := Real.sq_sqrt hp1
    have hcalc : (α * c) ^ 2 + 2 * (α * c * c) + ‖ξ‖ ^ 2 =
        (α ^ 2 + 2 * α + 1) * c ^ 2 + (‖ξ‖ ^ 2 - c ^ 2) := by ring
    have hα : α ^ 2 + 2 * α + 1 = p - 1 := by
      dsimp [α]; linear_combination hsqrt
    have h2 : (α * c) ^ 2 + 2 * (α * c * ⟪e, ξ⟫) + ‖ξ‖ ^ 2 =
        (α * c) ^ 2 + 2 * (α * c * c) + ‖ξ‖ ^ 2 := by
      have hcomm : ⟪e, ξ⟫ = c := (real_inner_comm e ξ).symm
      rw [hcomm]
    rw [h2, hcalc, hα]
  have hpow : (|talentiRadialDeriv n p ‖y‖| ^ ((p - 2) / 2)) ^ 2 =
      |talentiRadialDeriv n p ‖y‖| ^ (p - 2) := by
    rw [← Real.rpow_natCast (_ ^ _) 2,
      ← Real.rpow_mul (abs_nonneg (talentiRadialDeriv n p ‖y‖))]
    congr 1; push_cast; ring
  have hsq_sqrt : Real.sqrt (p / 2) ^ 2 = p / 2 := Real.sq_sqrt (by positivity)
  simp only [talentiSecondVarSqrt, hy, ↓reduceIte, norm_smul, mul_pow,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    hsq_sqrt, hpow]
  change (p / 2) * (|talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖(α * c) • e + ξ‖ ^ 2) = _
  rw [hinner_vec, pLaplaceSecondVar_gradient_talentiProfile_of_ne hp hpn hy ξ]
  ring

/-- Symmetry of `talentiSecondVarSqrt p y` as a linear endomorphism on
`EuclideanSpace ℝ (Fin n)`. -/
theorem inner_talentiSecondVarSqrt_symm {n : ℕ} (p : ℝ)
    (y ξ η : EuclideanSpace ℝ (Fin n)) :
    ⟪talentiSecondVarSqrt p y ξ, η⟫ = ⟪ξ, talentiSecondVarSqrt p y η⟫ := by
  by_cases hy : y = 0
  · simp [talentiSecondVarSqrt, hy]
  · simp only [talentiSecondVarSqrt, hy, ↓reduceIte, real_inner_smul_left, real_inner_smul_right,
      inner_add_left, inner_add_right]
    rw [real_inner_comm y η, real_inner_comm η y]
    ring

/-- Strict positivity of `talentiLinMass` for any nonzero `w ∈ D^{1,p}_0(ℝⁿ)`. -/
theorem integrable_talentiLinMass_pos_of_ne {n : ℕ} {p : ℝ}
    (hp1 : 1 < p) (hpn : p < n) (hps2 : 2 < sobolevConjugate n p)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    {w : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)}
    (hw : w ≠ 0) :
    0 < talentiLinMass n p (D1p0.sobolevEmbeddingL
      (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn) w) := by
  let E := EuclideanSpace ℝ (Fin n)
  let hexp := sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn
  have _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevConjugate n p)) :=
    ⟨one_le_ofReal_sobolevConjugate hp1 hpn⟩
  let f : E → ℝ := D1p0.sobolevEmbeddingL hexp w
  let W : E → ℝ := fun y ↦ talentiProfile p y ^ (sobolevConjugate n p - 2)
  have hf_mem : MemLp f (ENNReal.ofReal (sobolevConjugate n p)) volume :=
    (Lp.memLp (D1p0.sobolevEmbeddingL hexp w)).mono_measure volume_le_restrict_top_sub
  have hW_mem : MemLp W (ENNReal.ofReal
      (sobolevConjugate n p / (sobolevConjugate n p - 2))) volume := by
    have hq2 : 0 < sobolevConjugate n p - 2 := sub_pos.mpr hps2
    have hq_pos : 0 < sobolevConjugate n p := by linarith
    have hr_pos : 0 < sobolevConjugate n p / (sobolevConjugate n p - 2) := div_pos hq_pos hq2
    have hcont : Continuous W :=
      (contDiff_talentiProfile hp1).continuous.rpow_const fun _ ↦ Or.inr hq2.le
    rw [← integrable_norm_rpow_iff hcont.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr_pos.le]
    refine (integrable_talentiProfile_rpow_sobolevConjugate hp1 hpn).congr (ae_of_all _ fun y ↦ ?_)
    dsimp only [W]
    have hV_nn := talentiProfile_nonneg hp1 hpn y
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hV_nn _), ← Real.rpow_mul hV_nn,
      mul_div_cancel₀ _ hq2.ne']
  obtain ⟨hint, -⟩ := integral_mul_sq_le_eLpNorm_mul hps2 hW_mem hf_mem
  have hS_pos : 0 < sharpSobolevConst n p ^ (-p) :=
    Real.rpow_pos_of_pos (sharpSobolevConst_pos hp1 hpn) _
  rw [talentiLinMass_def]
  refine mul_pos hS_pos ?_
  rw [integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun y ↦ mul_nonneg
      (Real.rpow_nonneg (talentiProfile_nonneg hp1 hpn y) _) (sq_nonneg _)) hint]
  by_contra hsupp
  simp only [not_lt, nonpos_iff_eq_zero] at hsupp
  have hnull : volume {y : E | W y * f y ^ 2 ≠ 0} = 0 := by
    simpa only [Function.support, ne_eq, W] using hsupp
  have hae_zero : f =ᵐ[volume] 0 := by
    filter_upwards [ae_iff.mpr (by simpa only [ne_eq, not_not] using hnull)] with y hy
    have hW_pos : 0 < W y := Real.rpow_pos_of_pos (talentiProfile_pos hp1 hpn y) _
    rcases mul_eq_zero.mp hy with hW0 | hf2
    · exact absurd hW0 hW_pos.ne'
    · exact sq_eq_zero_iff.mp hf2
  have hemb0 : D1p0.sobolevEmbeddingL hexp w = 0 := by
    apply Lp.ext
    have h0 := (Lp.coeFn_zero ℝ (ENNReal.ofReal (sobolevConjugate n p))
      ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))).symm
    exact EventuallyEq.trans (ae_restrict_of_ae hae_zero) h0
  exact hw (D1p0.sobolevEmbeddingL_injective ENNReal.ofReal_ne_top hexp
    (hemb0.trans (map_zero _).symm))

/-- Measurability of `y ↦ talentiSecondVarSqrt p y (g y)` for measurable vector fields `g`. -/
theorem measurable_talentiSecondVarSqrt_comp {n : ℕ} {p : ℝ}
    (hp1 : 1 < p) (hpn : p < n) {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : Measurable g) :
    Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ talentiSecondVarSqrt p y (g y)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hV_grad_cont : Continuous (gradient (talentiProfile p) : E → E) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((contDiff_talentiProfile (n := n) hp1).continuous_fderiv one_ne_zero)
  have hV'_half_meas : Measurable (fun y : E ↦
      |talentiRadialDeriv n p ‖y‖| ^ ((p - 2) / 2)) := by
    have h1 : Continuous (fun y : E ↦ |talentiRadialDeriv n p ‖y‖|) :=
      (funext fun y ↦ (norm_gradient_talentiProfile hp1 hpn y).symm) ▸ hV_grad_cont.norm
    exact h1.measurable.pow_const ((p - 2) / 2)
  have her_meas : Measurable (fun y : E ↦ ‖y‖⁻¹ • y) :=
    (continuous_norm.measurable.inv).smul measurable_id
  have hinn_meas : Measurable (fun y : E ↦ ⟪g y, ‖y‖⁻¹ • y⟫) :=
    continuous_inner.measurable.comp (hg.prodMk her_meas)
  refine Measurable.ite (measurableSet_singleton (0 : E)) measurable_const ?_
  refine (measurable_const (a := Real.sqrt (p / 2))).smul (hV'_half_meas.smul ?_)
  exact (((measurable_const.mul hinn_meas).smul her_meas).add hg)

private lemma talentiSecondVarSqrt_bounded_on_annulus {n : ℕ} {p : ℝ}
    (hp1 : 1 < p) (hpn : p < n) (m : ℕ) :
    let E := EuclideanSpace ℝ (Fin n)
    let A : Set E := closedBall 0 ((m : ℝ) + 1) \ ball 0 (1 / ((m : ℝ) + 1))
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ A, ∀ ξ : E,
      ‖talentiSecondVarSqrt p y ξ‖ ≤ C * ‖ξ‖ := by
  intro E A
  have hA_cpt : IsCompact A :=
    (isCompact_closedBall (0 : E) _).diff isOpen_ball
  have hV_grad_cont : Continuous (gradient (talentiProfile p) : E → E) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((contDiff_talentiProfile (n := n) hp1).continuous_fderiv one_ne_zero)
  have hcont : ContinuousOn (fun y : E ↦ |talentiRadialDeriv n p ‖y‖| ^ ((p - 2) / 2)) A := by
    have h1 : Continuous (fun y : E ↦ |talentiRadialDeriv n p ‖y‖|) :=
      (funext fun y ↦ (norm_gradient_talentiProfile hp1 hpn y).symm) ▸ hV_grad_cont.norm
    refine h1.continuousOn.rpow_const fun y hy ↦ Or.inl ?_
    have hy0 : y ≠ 0 := by
      intro h0; subst h0
      have : ‖(0 : E)‖ < 1 / ((m : ℝ) + 1) := by rw [norm_zero]; positivity
      exact hy.2 (mem_ball_zero_iff.mpr this)
    exact (abs_talentiRadialDeriv_pos hp1 hpn (norm_pos_iff.mpr hy0)).ne'
  obtain ⟨M, hM⟩ := hA_cpt.exists_bound_of_continuousOn hcont
  let K : ℝ := Real.sqrt (p / 2) * max M 0 * (|Real.sqrt (p - 1) - 1| + 1)
  refine ⟨K, by dsimp [K]; positivity, fun y hy ξ ↦ ?_⟩
  have hy0 : y ≠ 0 := by
    intro h0; subst h0
    have : ‖(0 : E)‖ < 1 / ((m : ℝ) + 1) := by rw [norm_zero]; positivity
    exact hy.2 (mem_ball_zero_iff.mpr this)
  let e : E := ‖y‖⁻¹ • y
  have he_norm : ‖e‖ = 1 := by
    dsimp [e]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
  have hvec : ‖((Real.sqrt (p - 1) - 1) * ⟪ξ, e⟫) • e + ξ‖ ≤
      (|Real.sqrt (p - 1) - 1| + 1) * ‖ξ‖ := by
    calc ‖((Real.sqrt (p - 1) - 1) * ⟪ξ, e⟫) • e + ξ‖
        ≤ ‖((Real.sqrt (p - 1) - 1) * ⟪ξ, e⟫) • e‖ + ‖ξ‖ := norm_add_le _ _
      _ = |Real.sqrt (p - 1) - 1| * |⟪ξ, e⟫| * ‖e‖ + ‖ξ‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul]
      _ ≤ |Real.sqrt (p - 1) - 1| * ‖ξ‖ * 1 + ‖ξ‖ := by
          rw [he_norm, mul_one]
          have hinn : |⟪ξ, e⟫| ≤ ‖ξ‖ := by simpa [he_norm] using abs_real_inner_le_norm ξ e
          have h1 : |Real.sqrt (p - 1) - 1| * |⟪ξ, e⟫| ≤ |Real.sqrt (p - 1) - 1| * ‖ξ‖ :=
            mul_le_mul_of_nonneg_left hinn (abs_nonneg _)
          linarith
      _ = (|Real.sqrt (p - 1) - 1| + 1) * ‖ξ‖ := by ring
  have hMy := hM y hy
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at hMy
  simp only [talentiSecondVarSqrt, hy0, ↓reduceIte, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc Real.sqrt (p / 2) * (|talentiRadialDeriv n p ‖y‖| ^ ((p - 2) / 2) *
          ‖((Real.sqrt (p - 1) - 1) * ⟪ξ, e⟫) • e + ξ‖)
      ≤ Real.sqrt (p / 2) * (max M 0 * ((|Real.sqrt (p - 1) - 1| + 1) * ‖ξ‖)) := by
        gcongr; exact hMy.trans (le_max_left _ _)
    _ = K * ‖ξ‖ := by dsimp [K]; ring

/-- Almost-everywhere identification of weak `L²` limits of `talentiSecondVarSqrt p y (ζ_k y)`
with `talentiSecondVarSqrt p y (w₀.1 y)` whenever `ζ_k ⇀ w₀.1` weakly in `L^p`. -/
theorem ae_eq_talentiSecondVarSqrt_of_weak_limit {n : ℕ} {p : ℝ}
    (hp1 : 1 < p) (hpn : p < n)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    {ζ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hζ_mem : ∀ k, MemLp (ζ k) (ENNReal.ofReal p) volume)
    {Φ : ℕ → Lp (EuclideanSpace ℝ (Fin n)) 2 volume}
    {Φ₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 volume}
    {w₀ : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)}
    (hΦ_ae : ∀ k, (Φ k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume]
      fun y ↦ talentiSecondVarSqrt p y (ζ k y))
    (hΦ_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin n)) 2 volume) (Φ k))
      atTop (𝓝 (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin n)) 2 volume) Φ₀)))
    (hζ_weak : Tendsto (fun k ↦ toWeakSpace ℝ
      (Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) volume) ((hζ_mem k).toLp (ζ k)))
      atTop (𝓝 (toWeakSpace ℝ
        (Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) volume)
        (((Lp.memLp w₀.1).mono_measure (by
          rw [Opens.coe_top, Measure.restrict_univ])).toLp _)))) :
    (Φ₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume]
      fun y ↦ talentiSecondVarSqrt p y (w₀.1 y) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hn1 : 1 ≤ n := by exact_mod_cast hp0.trans hpn
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let q : ℝ := p / (p - 1)
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hq_pos : 0 < q := div_pos hp0 hp_sub
  have hq_fact : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal q) :=
    ⟨ENNReal.one_le_ofReal.mpr ((le_div_iff₀ hp_sub).mpr (by linarith))⟩
  have hconj_qp : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal p) :=
    (holderConjugate_ofReal_div_sub_one hp1).symm
  have hconj_22 : (2 : ℝ≥0∞).HolderConjugate 2 := by
    simpa using (Real.HolderConjugate.two_two).ennrealOfReal
  let B_inn : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hvol_top : (volume : Measure E) ≤
      (volume : Measure E).restrict ((⊤ : Opens E) : Set E) := by
    rw [Opens.coe_top, Measure.restrict_univ]
  let w₀_lp : Lp E (ENNReal.ofReal p) volume :=
    ((Lp.memLp w₀.1).mono_measure hvol_top).toLp _
  have hw₀_lp_ae : (w₀_lp : E → E) =ᵐ[volume] w₀.1 :=
    ((Lp.memLp w₀.1).mono_measure hvol_top).coeFn_toLp
  have hΦ₀_int_fin : ∀ s, MeasurableSet s → volume s < ⊤ →
      IntegrableOn (Φ₀ : E → E) s volume := by
    intro s hs hfin
    have h2 : MemLp (Φ₀ : E → E) 2 (volume.restrict s) :=
      (Lp.memLp Φ₀).mono_measure Measure.restrict_le_self
    have : IsFiniteMeasure (volume.restrict s) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    exact (h2.mono_exponent one_le_two).integrable le_rfl
  let A_ann (m : ℕ) : Set E := closedBall 0 ((m : ℝ) + 1) \ ball 0 (1 / ((m : ℝ) + 1))
  have hA_meas (m : ℕ) : MeasurableSet (A_ann m) :=
    isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet
  have hA_fin (m : ℕ) : volume (A_ann m) < ⊤ :=
    ((isCompact_closedBall (0 : E) _).diff isOpen_ball).isBounded.measure_lt_top
  have hAm_eq (m : ℕ) :
      (Φ₀ : E → E) =ᵐ[volume.restrict (A_ann m)] fun y ↦ talentiSecondVarSqrt p y (w₀.1 y) := by
    obtain ⟨C_m, hCm_nn, hCm⟩ := talentiSecondVarSqrt_bounded_on_annulus hp1 hpn m
    have hTw₀_int : IntegrableOn (fun y ↦ talentiSecondVarSqrt p y (w₀.1 y)) (A_ann m) volume := by
      have hw_loc : IntegrableOn (w₀.1 : E → E) (A_ann m) volume := by
        have hp_mem : MemLp (w₀.1 : E → E) (ENNReal.ofReal p) (volume.restrict (A_ann m)) :=
          ((Lp.memLp w₀.1).mono_measure hvol_top).mono_measure
            Measure.restrict_le_self
        have : IsFiniteMeasure (volume.restrict (A_ann m)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hA_fin m⟩
        exact hp_mem.integrable (ENNReal.one_le_ofReal.mpr hp1.le)
      have hmeas : AEStronglyMeasurable (fun y ↦ talentiSecondVarSqrt p y (w₀.1 y))
          (volume.restrict (A_ann m)) := by
        obtain ⟨g_m, hg_m, hgw⟩ :=
          ((Lp.memLp w₀.1).mono_measure hvol_top).aestronglyMeasurable
        refine (measurable_talentiSecondVarSqrt_comp hp1 hpn
          hg_m.measurable).aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_of_ae hgw] with y hy
        rw [hy]
      refine (hw_loc.norm.const_mul C_m).mono' hmeas ?_
      filter_upwards [ae_restrict_mem (hA_meas m)] with y hy
      exact hCm y hy (w₀.1 y)
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
      (hΦ₀_int_fin (A_ann m) (hA_meas m) (hA_fin m)) hTw₀_int fun s hs _ ↦ ?_
    have hs_sub : s ∩ A_ann m ⊆ A_ann m := inter_subset_right
    have hs_meas : MeasurableSet (s ∩ A_ann m) := hs.inter (hA_meas m)
    have hs_fin : volume (s ∩ A_ann m) < ⊤ := (measure_mono hs_sub).trans_lt (hA_fin m)
    rw [Measure.restrict_restrict hs]
    change ∫ y in s ∩ A_ann m, (Φ₀ : E → E) y =
      ∫ y in s ∩ A_ann m, talentiSecondVarSqrt p y (w₀.1 y)
    rw [← sub_eq_zero, ← integral_sub (hΦ₀_int_fin (s ∩ A_ann m) hs_meas hs_fin)
      (hTw₀_int.mono_set hs_sub)]
    refine integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _
      ((hΦ₀_int_fin (s ∩ A_ann m) hs_meas hs_fin).sub (hTw₀_int.mono_set hs_sub))
      fun (c : E) ↦ ?_
    let g : E → E := (s ∩ A_ann m).indicator fun _ ↦ c
    let Tg : E → E := fun y ↦ talentiSecondVarSqrt p y (g y)
    have hg_meas : Measurable g := measurable_const.indicator hs_meas
    have hTg_meas : Measurable Tg := measurable_talentiSecondVarSqrt_comp hp1 hpn hg_meas
    have hTg_bd (y : E) : ‖Tg y‖ ≤ (s ∩ A_ann m).indicator (fun _ ↦ C_m * ‖c‖) y := by
      by_cases hy : y ∈ s ∩ A_ann m
      · simp only [Tg, g, indicator_of_mem hy]
        exact hCm y hy.2 c
      · simp [Tg, g, hy]
    have hg_mem2 : MemLp g 2 volume := by
      refine (memLp_two_iff_integrable_sq_norm hg_meas.aestronglyMeasurable).mpr ?_
      refine ((integrableOn_const hs_fin.ne (C := ‖c‖ ^ 2)).integrable_indicator hs_meas).mono'
        (hg_meas.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hy : y ∈ s ∩ A_ann m
      · simp [g, hy]
      · simp [g, hy]
    have hTg_memq : MemLp Tg (ENNReal.ofReal q) volume := by
      rw [← integrable_norm_rpow_iff hTg_meas.aestronglyMeasurable
        (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hq_pos.le]
      refine ((integrableOn_const hs_fin.ne (C := (C_m * ‖c‖) ^ q)).integrable_indicator
        hs_meas).mono'
        (hTg_meas.norm.pow_const q).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      by_cases hy : y ∈ s ∩ A_ann m
      · simp only [indicator_of_mem hy]
        have h1 : ‖Tg y‖ ≤ C_m * ‖c‖ := by simpa [hy] using hTg_bd y
        exact Real.rpow_le_rpow (norm_nonneg _) h1 hq_pos.le
      · have h0 : Tg y = 0 := by simp [Tg, g, hy]
        simp [hy, h0, Real.zero_rpow hq_pos.ne']
    let L2 : Lp E 2 volume →L[ℝ] ℝ := B_inn.lpPairing volume 2 2 (hg_mem2.toLp g)
    let Lq : Lp E (ENNReal.ofReal p) volume →L[ℝ] ℝ :=
      B_inn.lpPairing volume (ENNReal.ofReal q) (ENNReal.ofReal p) (hTg_memq.toLp Tg)
    have hL2_lim : Tendsto (fun k ↦ L2 (Φ k)) atTop (𝓝 (L2 Φ₀)) :=
      (tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hΦ_weak) L2
    have hLq_lim : Tendsto (fun k ↦ Lq ((hζ_mem k).toLp (ζ k))) atTop (𝓝 (Lq w₀_lp)) :=
      (tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hζ_weak) Lq
    have hL_eq (k : ℕ) : L2 (Φ k) = Lq ((hζ_mem k).toLp (ζ k)) := by
      dsimp [L2, Lq]
      rw [B_inn.lpPairing_eq_integral, B_inn.lpPairing_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [hg_mem2.coeFn_toLp, hTg_memq.coeFn_toLp, hΦ_ae k,
        (hζ_mem k).coeFn_toLp] with y hy_g hy_Tg hy_Φ hy_ζ
      change ⟪(hg_mem2.toLp g : E → E) y, (Φ k : E → E) y⟫ =
        ⟪(hTg_memq.toLp Tg : E → E) y, ((hζ_mem k).toLp (ζ k) : E → E) y⟫
      rw [hy_g, hy_Tg, hy_Φ, hy_ζ]
      exact ((real_inner_comm (talentiSecondVarSqrt p y (ζ k y)) (g y)).trans
        (inner_talentiSecondVarSqrt_symm p y (ζ k y) (g y))).trans
        (real_inner_comm (Tg y) (ζ k y))
    have hlim_eq : L2 Φ₀ = Lq w₀_lp :=
      tendsto_nhds_unique (hL2_lim.congr hL_eq) hLq_lim
    have hL2_val : L2 Φ₀ = ∫ y in s ∩ A_ann m, ⟪c, (Φ₀ : E → E) y⟫ := by
      dsimp [L2]
      rw [B_inn.lpPairing_eq_integral, ← integral_indicator hs_meas]
      refine integral_congr_ae (hg_mem2.coeFn_toLp.mono fun y hy ↦ ?_)
      change ⟪(hg_mem2.toLp g : E → E) y, (Φ₀ : E → E) y⟫ = _
      rw [hy]
      by_cases hy_m : y ∈ s ∩ A_ann m <;> simp [g, hy_m]
    have hLq_val : Lq w₀_lp = ∫ y in s ∩ A_ann m, ⟪c, talentiSecondVarSqrt p y (w₀.1 y)⟫ := by
      dsimp [Lq]
      rw [B_inn.lpPairing_eq_integral, ← integral_indicator hs_meas]
      refine integral_congr_ae ?_
      filter_upwards [hTg_memq.coeFn_toLp, hw₀_lp_ae] with y hy_Tg hy_w
      change ⟪(hTg_memq.toLp Tg : E → E) y, (w₀_lp : E → E) y⟫ = _
      rw [hy_Tg, hy_w]
      by_cases hy_m : y ∈ s ∩ A_ann m
      · simp only [Tg, g, indicator_of_mem hy_m]
        exact inner_talentiSecondVarSqrt_symm p y c (w₀.1 y)
      · have h0 : Tg y = 0 := by simp [Tg, g, hy_m]
        simp [hy_m, h0]
    have hdiff_int : ∫ y in s ∩ A_ann m,
        @inner ℝ E _ c ((Φ₀ : E → E) y - talentiSecondVarSqrt p y (w₀.1 y)) = 0 := by
      have h1 := (hΦ₀_int_fin (s ∩ A_ann m) hs_meas hs_fin).const_inner (𝕜 := ℝ) c
      have h2 := (hTw₀_int.mono_set hs_sub).const_inner (𝕜 := ℝ) c
      have heq : (fun y ↦ @inner ℝ E _ c
            ((Φ₀ : E → E) y - talentiSecondVarSqrt p y (w₀.1 y))) =
          fun y ↦ ⟪c, (Φ₀ : E → E) y⟫ - ⟪c, talentiSecondVarSqrt p y (w₀.1 y)⟫ := by
        ext y; exact inner_sub_right _ _ _
      rw [heq, integral_sub h1 h2, ← hL2_val, ← hLq_val, hlim_eq, sub_self]
    simpa only [Pi.sub_apply] using hdiff_int
  have hcov : {y : E | y ≠ 0} ⊆ ⋃ m : ℕ, A_ann m := by
    intro y hy
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    obtain ⟨m₁, hm₁⟩ := exists_nat_ge ‖y‖
    obtain ⟨m₂, hm₂⟩ := exists_nat_gt (1 / ‖y‖)
    refine mem_iUnion.mpr ⟨max m₁ m₂, ?_⟩
    refine ⟨mem_closedBall_zero_iff.mpr (hm₁.trans (by
      exact_mod_cast (le_max_left m₁ m₂).trans (Nat.le_succ _))), ?_⟩
    rw [mem_ball_zero_iff, not_lt]
    have hlt : 1 / ‖y‖ < (max m₁ m₂ : ℝ) + 1 :=
      lt_of_lt_of_le hm₂ (by
        have hcast : (m₂ : ℝ) ≤ (max m₁ m₂ : ℝ) := by exact_mod_cast le_max_right m₁ m₂
        linarith)
    exact (one_div_le hy_pos (by positivity : (0 : ℝ) < ((max m₁ m₂ : ℕ) : ℝ) + 1)).mp
      (by push_cast; exact hlt.le)
  rw [EventuallyEq, ae_iff]
  have hnull_sub : {x : E | ¬(Φ₀ : E → E) x = talentiSecondVarSqrt p x (w₀.1 x)} ⊆
      ({(0 : E)} ∪ ⋃ m : ℕ, (A_ann m ∩
        {x : E | ¬(Φ₀ : E → E) x = talentiSecondVarSqrt p x (w₀.1 x)})) := by
    intro x hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · obtain ⟨m, hm⟩ := mem_iUnion.mp (hcov hx0)
      exact Or.inr (mem_iUnion.mpr ⟨m, hm, hx⟩)
  refine measure_mono_null hnull_sub (measure_union_null (by simp) ?_)
  refine measure_iUnion_null fun m ↦ ?_
  have hm_null := ae_iff.mp (hAm_eq m)
  rwa [Measure.restrict_apply' (hA_meas m), inter_comm] at hm_null

end SecondVarSqrt

end TauCeti
