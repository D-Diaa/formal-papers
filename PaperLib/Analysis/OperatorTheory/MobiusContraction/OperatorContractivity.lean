module

public import PaperLib.Analysis.OperatorTheory.MobiusContraction.UnboundedNumericalRange
public import Mathlib.Analysis.Normed.Algebra.Exponential

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Bounded Lumer–Phillips Semigroups and Contractivity of Operator Möbius Transforms

Building on `PaperLib.Analysis.OperatorTheory.MobiusContraction.UnboundedNumericalRange`, this
module characterizes contractivity of operator semigroups `e^{-t T}` and operator Möbius
transforms `(I + λ T)(I + μ T)⁻¹` on complex inner product and Hilbert spaces via numerical
ranges, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Bounded Lumer–Phillips contraction-semigroup criterion
   (`PaperLib.ContinuousLinearMap.opNorm_exp_neg_smul_le_one_iff`)**: on a complete complex Hilbert
   space, `‖NormedSpace.exp (-(t : ℂ) • T)‖ ≤ 1` for all `t > 0` if and only if
   `T.numericalRange ⊆ {z : ℂ | 0 ≤ z.re}`.
2. **Support-function criterion for operator Möbius contractivity
   (`PaperLib.ContinuousLinearMap.opNorm_one_add_smul_mul_inverse_le_one_iff`)**: for an injective
   bounded operator `T` and invertible `1 + μ • T`,
   `‖(1 + lam • T) * Ring.inverse (1 + μ • T)‖ ≤ 1` holds if and only if
   `2 * h_{W(T⁻¹)}(lam - μ) ≤ ‖μ‖ ^ 2 - ‖lam‖ ^ 2`.
3. **Unbounded inverse lower bounds and right-half-plane classification**: norm lower bound `≥ 1`
   whenever `W(T⁻¹)` is unbounded, strict non-contractivity `> 1` when `W(T⁻¹) = Set.univ` and
   `lam ≠ μ`, invertibility of `1 + μ • T` when `W(T⁻¹) ⊆ {Re z ≥ 0}` and `0 < μ.re`, and the
   exact unit-norm characterization when `W(T⁻¹) = {z : ℂ | 0 ≤ z.re}`.

## Main results

* `PaperLib.ContinuousLinearMap.opNorm_exp_neg_smul_le_one_iff`: bounded Lumer–Phillips
  contraction-semigroup characterization.
* `PaperLib.ContinuousLinearMap.mem_inverse_toPMap_top_numericalRange_iff`,
  `PaperLib.ContinuousLinearMap.numericalRange_subset_rightHalfPlane_of_inverse`: inverse
  numerical-range representation and right-half-plane inheritance.
* `PaperLib.ContinuousLinearMap.opNorm_one_add_smul_mul_inverse_le_one_iff`: support-function
  contractivity criterion for operator Möbius transforms.
* `PaperLib.ContinuousLinearMap.one_le_opNorm_one_add_smul_mul_inverse_of_not_isBounded`,
  `PaperLib.ContinuousLinearMap.one_lt_opNorm_one_add_smul_mul_inverse_of_numericalRange_eq_univ`:
  operator-norm lower bounds for unbounded and full-plane inverse numerical ranges.
* `PaperLib.ContinuousLinearMap.isUnit_one_add_smul_of_inverse_numericalRange_subset_rightHalfPlane`
  and `PaperLib.ContinuousLinearMap.isUnit_and_opNorm_one_add_smul_mul_inverse_eq_one_iff`:
  invertibility and unit-norm Möbius classification on the closed right half-plane.

## References

* Gunter Lumer and R. S. Phillips, *Dissipative operators in a Banach space*, Pacific J. Math.
  **11** (1961), 679–698, `doi:10.2140/pjm.1961.11.679`.
* Tosio Kato, *Perturbation Theory for Linear Operators*, Springer, Berlin, 1995,
  `doi:10.1007/978-3-642-66282-9`.
* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer, New York, 1983, `doi:10.1007/978-1-4612-5561-1`.
* Béla Sz.-Nagy, Ciprian Foias, Hari Bercovici, and László Kérchy, *Harmonic Analysis of
  Operators on Hilbert Space*, Springer, New York, 2010, `doi:10.1007/978-1-4419-6094-8`.

## Tags

Lumer-Phillips, contraction semigroup, Mobius transform, numerical range, support function
-/

public section

open scoped InnerProductSpace ComplexConjugate

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section LumerPhillips

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Bounded Lumer–Phillips contraction-semigroup characterization**: for a bounded linear
operator `T : H →L[ℂ] H` on a complex Hilbert space, the operator semigroup `e^{-t T}` consists
of contractions (`‖NormedSpace.exp (-(t : ℂ) • T)‖ ≤ 1`) for all `t > 0` if and only if the
numerical range `T.numericalRange` is contained in the closed right half-plane
`{z : ℂ | 0 ≤ z.re}`. -/
theorem opNorm_exp_neg_smul_le_one_iff (T : H →L[ℂ] H) :
    (∀ t : ℝ, 0 < t → ‖NormedSpace.exp (-(t : ℂ) • T)‖ ≤ 1) ↔
      T.numericalRange ⊆ {z : ℂ | 0 ≤ z.re} := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  have hexp_eq : ∀ t : ℝ, NormedSpace.exp (-(t : ℂ) • T) = NormedSpace.exp (t • (-T)) := by
    intro t
    congr 1
    ext x
    simp [neg_smul]
  have hderiv_norm_sq :
      ∀ (x : H) (t : ℝ),
        HasDerivAt (fun s : ℝ ↦ ‖NormedSpace.exp (s • (-T)) x‖ ^ 2)
          (-2 * (⟪NormedSpace.exp (t • (-T)) x, T (NormedSpace.exp (t • (-T)) x)⟫_ℂ).re) t := by
    intro x t
    have hE : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (-T)))
        ((-T) * NormedSpace.exp (t • (-T))) t := by
      simpa [mul_comm] using hasDerivAt_exp_smul_const' (-T) t
    let ev : (H →L[ℂ] H) →L[ℝ] H := (_root_.ContinuousLinearMap.apply ℂ H x).restrictScalars ℝ
    have hu : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (-T)) x)
        (-T (NormedSpace.exp (t • (-T)) x)) t :=
      ev.hasFDerivAt.comp_hasDerivAt t hE
    have hinner := hu.inner (𝕜 := ℝ) hu
    have hfn : (fun s : ℝ ↦ ⟪NormedSpace.exp (s • (-T)) x, NormedSpace.exp (s • (-T)) x⟫_ℝ) =
        fun s : ℝ ↦ ‖NormedSpace.exp (s • (-T)) x‖ ^ 2 := by
      funext s; exact real_inner_self_eq_norm_sq _
    rw [hfn] at hinner
    convert hinner using 1
    rw [real_inner_comm (NormedSpace.exp (t • (-T)) x), ← two_mul, inner_neg_right]
    change -2 * (⟪NormedSpace.exp (t • (-T)) x, T (NormedSpace.exp (t • (-T)) x)⟫_ℂ).re =
      2 * -(⟪NormedSpace.exp (t • (-T)) x, T (NormedSpace.exp (t • (-T)) x)⟫_ℂ).re
    ring
  refine ⟨fun h z hz ↦ ?_, fun h t ht ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
    rw [Set.mem_ofPred_eq]
    have h0 := hderiv_norm_sq x 0
    simp only [zero_smul, NormedSpace.exp_zero, one_apply_eq_self] at h0
    by_contra hlt
    push Not at hlt
    have hpos : 0 < -2 * (⟪x, T x⟫_ℂ).re := by linarith
    have htend := h0.tendsto_slope_zero_right
    rw [Metric.tendsto_nhds] at htend
    have hev := htend (-2 * (⟪x, T x⟫_ℂ).re) hpos
    rw [Filter.eventually_iff_exists_mem] at hev
    obtain ⟨S, hS, hball⟩ := hev
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hS
    obtain ⟨U, hU, hUS⟩ := hS
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hU
    have hδ2_pos : 0 < δ / 2 := half_pos hδ
    have hδ2_ball : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ2_pos]
      exact half_lt_self hδ
    have hmemS : δ / 2 ∈ S := hUS ⟨hδU hδ2_ball, hδ2_pos⟩
    have hdist := hball (δ / 2) hmemS
    rw [Real.dist_eq] at hdist
    simp only [zero_add, zero_smul, NormedSpace.exp_zero, one_apply_eq_self] at hdist
    have hslope_pos :
        0 < (δ / 2)⁻¹ • (‖NormedSpace.exp ((δ / 2) • (-T)) x‖ ^ 2 - ‖x‖ ^ 2) := by
      have := abs_lt.mp hdist
      linarith
    have hle1 : ‖NormedSpace.exp ((δ / 2) • (-T)) x‖ ≤ 1 := by
      rw [← hexp_eq]
      calc ‖NormedSpace.exp (-((δ / 2 : ℝ) : ℂ) • T) x‖
          ≤ ‖NormedSpace.exp (-((δ / 2 : ℝ) : ℂ) • T)‖ * ‖x‖ := le_opNorm _ _
        _ ≤ 1 * 1 := mul_le_mul (h (δ / 2) hδ2_pos) hx.le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hsq_le : ‖NormedSpace.exp ((δ / 2) • (-T)) x‖ ^ 2 - ‖x‖ ^ 2 ≤ 0 := by
      rw [hx]
      nlinarith [norm_nonneg (NormedSpace.exp ((δ / 2) • (-T)) x)]
    have hslope_nonpos :
        (δ / 2)⁻¹ • (‖NormedSpace.exp ((δ / 2) • (-T)) x‖ ^ 2 - ‖x‖ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hδ2_pos.le) hsq_le
    linarith
  · rw [hexp_eq]
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    have hnonneg : ∀ y : H, 0 ≤ (⟪y, T y⟫_ℂ).re := by
      intro y
      rcases eq_or_ne y 0 with rfl | hy
      · simp
      · let u : H := ((‖y‖ : ℂ)⁻¹) • y
        have hne : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hy
        have hu : ‖u‖ = 1 := by
          rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
        have hquad : ⟪y, T y⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) * ⟪u, T u⟫_ℂ := by
          conv_lhs => rw [show y = (‖y‖ : ℂ) • u by rw [smul_smul, mul_inv_cancel₀ hne, one_smul]]
          rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
          push_cast; ring
        rw [hquad, Complex.re_ofReal_mul]
        exact mul_nonneg (sq_nonneg _) (h (T.inner_apply_self_mem_numericalRange hu))
    let f : ℝ → ℝ := fun s ↦ ‖NormedSpace.exp (s • (-T)) x‖ ^ 2
    have hf_diff : Differentiable ℝ f := fun s ↦ (hderiv_norm_sq x s).differentiableAt
    have hf_cont : ContinuousOn f (Set.Icc 0 t) := hf_diff.continuous.continuousOn
    have hft : f t ≤ f 0 :=
      image_le_of_deriv_right_le_deriv_boundary (B := fun _ ↦ f 0) (B' := fun _ ↦ 0) hf_cont
        (fun s _ ↦ (hderiv_norm_sq x s).hasDerivWithinAt) le_rfl continuousOn_const
        (fun s _ ↦ hasDerivWithinAt_const s (Set.Ici s) (f 0))
        (fun s _ ↦ by linarith [hnonneg (NormedSpace.exp (s • (-T)) x)])
        ⟨ht.le, le_rfl⟩
    simp only [f, zero_smul, NormedSpace.exp_zero, one_apply_eq_self] at hft
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact hft

end LumerPhillips

section MobiusAbstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma ker_toPMap_top_eq_bot_of_injective {T : H →L[ℂ] H} (hT : Function.Injective T) :
    (T.toLinearMap.toPMap ⊤).ker = ⊥ := by
  rw [LinearPMap.ker_eq_bot]
  intro x y hxy
  ext
  exact hT hxy

private lemma mem_inverse_toPMap_top_domain (T : H →L[ℂ] H) (x : H) :
    T x ∈ (T.toLinearMap.toPMap ⊤).inverse.domain := by
  rw [LinearPMap.inverse_domain, LinearMap.mem_range]
  exact ⟨⟨x, Submodule.mem_top⟩, rfl⟩

private lemma inverse_toPMap_top_apply {T : H →L[ℂ] H} (hT : Function.Injective T) (x : H) :
    (T.toLinearMap.toPMap ⊤).inverse ⟨T x, mem_inverse_toPMap_top_domain T x⟩ = x :=
  LinearPMap.inverse_apply_eq (ker_toPMap_top_eq_bot_of_injective hT) (x := ⟨x, Submodule.mem_top⟩)
    rfl

/-- Characterization of membership in
`PaperLib.LinearPMap.numericalRange (T.toLinearMap.toPMap ⊤).inverse` for an injective bounded
operator `T : H →L[ℂ] H`: a complex number `w` lies in $W(T^{-1})$ if and only if
`w = ⟪T x, x⟫_ℂ` for some `x : H` with `‖T x‖ = 1`. -/
theorem mem_inverse_toPMap_top_numericalRange_iff {T : H →L[ℂ] H} (hT : Function.Injective T)
    {w : ℂ} :
    w ∈ PaperLib.LinearPMap.numericalRange (T.toLinearMap.toPMap ⊤).inverse ↔
      ∃ x : H, ‖T x‖ = 1 ∧ ⟪T x, x⟫_ℂ = w := by
  rw [PaperLib.LinearPMap.mem_numericalRange_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨y, hy⟩, hynorm, hyw⟩
    have hy' : y ∈ ((T.toLinearMap.toPMap ⊤).toFun).range := by
      rwa [LinearPMap.inverse_domain] at hy
    rw [LinearMap.mem_range] at hy'
    obtain ⟨u, hu⟩ := hy'
    have htx : T u.1 = y := hu
    subst htx
    refine ⟨u.1, hynorm, ?_⟩
    rw [← hyw, inverse_toPMap_top_apply hT u.1]
  · rintro ⟨x, hnorm, rfl⟩
    exact ⟨⟨T x, mem_inverse_toPMap_top_domain T x⟩, hnorm, by
      rw [inverse_toPMap_top_apply hT x]⟩

/-- Support-function contractivity characterization for operator Möbius transforms: if
`T : H →L[ℂ] H` is injective and `1 + μ • T` is invertible, then `(1 + lam • T)(1 + μ • T)⁻¹`
is a contraction (`‖(1 + lam • T) * Ring.inverse (1 + μ • T)‖ ≤ 1`) if and only if
`2 * h_{W(T⁻¹)}(lam - μ) ≤ ‖μ‖ ^ 2 - ‖lam‖ ^ 2`. -/
theorem opNorm_one_add_smul_mul_inverse_le_one_iff
    {T : H →L[ℂ] H} (hT : Function.Injective T) {lam μ : ℂ} (hμ : IsUnit (1 + μ • T)) :
    ‖(1 + lam • T) * Ring.inverse (1 + μ • T)‖ ≤ 1 ↔
      (2 : EReal) * PaperLib.Complex.supportFunction
        (PaperLib.LinearPMap.numericalRange (T.toLinearMap.toPMap ⊤).inverse) (lam - μ) ≤
          ((‖μ‖ ^ 2 - ‖lam‖ ^ 2 : ℝ) : EReal) := by
  have hnorm_iff :
      ‖(1 + lam • T) * Ring.inverse (1 + μ • T)‖ ≤ 1 ↔
        ∀ x : H, ‖(1 + lam • T) x‖ ^ 2 ≤ ‖(1 + μ • T) x‖ ^ 2 := by
    refine ⟨fun hle x ↦ ?_, fun hpt ↦ ?_⟩
    · have h1 : (1 + lam • T) x =
          ((1 + lam • T) * Ring.inverse (1 + μ • T)) ((1 + μ • T) x) := by
        change (1 + lam • T) x =
          ((1 + lam • T) * (Ring.inverse (1 + μ • T) * (1 + μ • T))) x
        rw [Ring.inverse_mul_cancel _ hμ, mul_one]
      have hle_x : ‖(1 + lam • T) x‖ ≤ ‖(1 + μ • T) x‖ := by
        rw [h1]
        calc ‖((1 + lam • T) * Ring.inverse (1 + μ • T)) ((1 + μ • T) x)‖
            ≤ ‖(1 + lam • T) * Ring.inverse (1 + μ • T)‖ * ‖(1 + μ • T) x‖ := le_opNorm _ _
          _ ≤ 1 * ‖(1 + μ • T) x‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
          _ = ‖(1 + μ • T) x‖ := one_mul _
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle_x
    · refine opNorm_le_bound _ zero_le_one fun y ↦ ?_
      rw [one_mul]
      let x : H := Ring.inverse (1 + μ • T) y
      have hx : (1 + μ • T) x = y := by
        change ((1 + μ • T) * Ring.inverse (1 + μ • T)) y = y
        rw [Ring.mul_inverse_cancel _ hμ, one_apply_eq_self]
      have hsq := hpt x
      rw [hx] at hsq
      have h_eq : ((1 + lam • T) * Ring.inverse (1 + μ • T)) y = (1 + lam • T) x := rfl
      rw [h_eq, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      exact hsq
  have hexpand : ∀ (c : ℂ) (x : H),
      ‖(1 + c • T) x‖ ^ 2 =
        ‖x‖ ^ 2 + 2 * (c * star ⟪T x, x⟫_ℂ).re + ‖c‖ ^ 2 * ‖T x‖ ^ 2 := by
    intro c x
    have h1 : (1 + c • T) x = x + c • T x := by simp [add_apply, smul_apply]
    rw [h1, @norm_add_sq ℂ, norm_smul, mul_pow, inner_smul_right, Complex.star_def,
      inner_conj_symm]
    change ‖x‖ ^ 2 + 2 * (c * ⟪x, T x⟫_ℂ).re + ‖c‖ ^ 2 * ‖T x‖ ^ 2 =
      ‖x‖ ^ 2 + 2 * (c * ⟪x, T x⟫_ℂ).re + ‖c‖ ^ 2 * ‖T x‖ ^ 2
    rfl
  have hquad_iff :
      (∀ x : H, ‖(1 + lam • T) x‖ ^ 2 ≤ ‖(1 + μ • T) x‖ ^ 2) ↔
        ∀ w ∈ PaperLib.LinearPMap.numericalRange (T.toLinearMap.toPMap ⊤).inverse,
          2 * ((lam - μ) * star w).re ≤ ‖μ‖ ^ 2 - ‖lam‖ ^ 2 := by
    refine ⟨fun h w hw ↦ ?_, fun h x ↦ ?_⟩
    · obtain ⟨x, hxnorm, rfl⟩ := (mem_inverse_toPMap_top_numericalRange_iff hT).mp hw
      have hx := h x
      rw [hexpand lam x, hexpand μ x, hxnorm, one_pow, mul_one, mul_one] at hx
      have hsub : (lam * star ⟪T x, x⟫_ℂ).re - (μ * star ⟪T x, x⟫_ℂ).re =
          ((lam - μ) * star ⟪T x, x⟫_ℂ).re := by
        rw [sub_mul, Complex.sub_re]
      linarith
    · rw [hexpand lam x, hexpand μ x]
      rcases eq_or_ne (T x) 0 with hTx | hTx
      · simp [hTx]
      · have hpos : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
        have hc_ne : ((‖T x‖ : ℂ)) ≠ 0 := by exact_mod_cast hpos.ne'
        let x' : H := ((‖T x‖ : ℂ)⁻¹) • x
        have hTx' : T x' = ((‖T x‖ : ℂ)⁻¹) • T x := map_smul T _ x
        have hnorm_Tx' : ‖T x'‖ = 1 := by
          rw [hTx', norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hpos.ne']
        have hw_mem :
            ⟪T x', x'⟫_ℂ ∈ PaperLib.LinearPMap.numericalRange (T.toLinearMap.toPMap ⊤).inverse :=
          (mem_inverse_toPMap_top_numericalRange_iff hT).mpr ⟨x', hnorm_Tx', rfl⟩
        have hw_val : ⟪T x, x⟫_ℂ = ((‖T x‖ ^ 2 : ℝ) : ℂ) * ⟪T x', x'⟫_ℂ := by
          rw [hTx', inner_smul_left, inner_smul_right, Complex.conj_inv, Complex.conj_ofReal]
          have hinv_cancel : ((‖T x‖ ^ 2 : ℝ) : ℂ) * ((‖T x‖ : ℂ)⁻¹ * (‖T x‖ : ℂ)⁻¹) = 1 := by
            push_cast; field_simp [hc_ne]
          calc ⟪T x, x⟫_ℂ
              = (((‖T x‖ ^ 2 : ℝ) : ℂ) * ((‖T x‖ : ℂ)⁻¹ * (‖T x‖ : ℂ)⁻¹)) * ⟪T x, x⟫_ℂ := by
                rw [hinv_cancel, one_mul]
            _ = ((‖T x‖ ^ 2 : ℝ) : ℂ) * ((‖T x‖ : ℂ)⁻¹ * ((‖T x‖ : ℂ)⁻¹ * ⟪T x, x⟫_ℂ)) := by ring
        have hineq := h _ hw_mem
        have hmul := mul_le_mul_of_nonneg_right hineq (sq_nonneg ‖T x‖)
        have hre_scale :
            ((lam - μ) * star ⟪T x, x⟫_ℂ).re =
              ((lam - μ) * star ⟪T x', x'⟫_ℂ).re * ‖T x‖ ^ 2 := by
          rw [hw_val, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
          have hcomm : (lam - μ) * (((‖T x‖ ^ 2 : ℝ) : ℂ) * star ⟪T x', x'⟫_ℂ) =
              ((‖T x‖ ^ 2 : ℝ) : ℂ) * ((lam - μ) * star ⟪T x', x'⟫_ℂ) := by ring
          rw [hcomm, Complex.re_ofReal_mul, mul_comm]
        have hsub : (lam * star ⟪T x, x⟫_ℂ).re - (μ * star ⟪T x, x⟫_ℂ).re =
            ((lam - μ) * star ⟪T x, x⟫_ℂ).re := by
          rw [sub_mul, Complex.sub_re]
        linarith
  have hereal_iff :
      (∀ w ∈ PaperLib.LinearPMap.numericalRange (T.toLinearMap.toPMap ⊤).inverse,
          2 * ((lam - μ) * star w).re ≤ ‖μ‖ ^ 2 - ‖lam‖ ^ 2) ↔
        (2 : EReal) * PaperLib.Complex.supportFunction
          (PaperLib.LinearPMap.numericalRange (T.toLinearMap.toPMap ⊤).inverse) (lam - μ) ≤
            ((‖μ‖ ^ 2 - ‖lam‖ ^ 2 : ℝ) : EReal) := by
    have h2_pos : (0 : EReal) < 2 := by norm_num
    refine ⟨fun h ↦ ?_, fun h w hw ↦ ?_⟩
    · have hS : PaperLib.Complex.supportFunction
          (PaperLib.LinearPMap.numericalRange (T.toLinearMap.toPMap ⊤).inverse) (lam - μ) ≤
            (((‖μ‖ ^ 2 - ‖lam‖ ^ 2) / 2 : ℝ) : EReal) := by
        refine PaperLib.Complex.supportFunction_le_iff.mpr fun w hw ↦ ?_
        rw [EReal.coe_le_coe_iff]
        linarith [h w hw]
      generalize hEq :
          PaperLib.Complex.supportFunction
            (PaperLib.LinearPMap.numericalRange (T.toLinearMap.toPMap ⊤).inverse) (lam - μ) = S
        at hS ⊢
      induction S with
      | bot =>
        rw [EReal.mul_bot_of_pos h2_pos]
        exact bot_le
      | top =>
        exact absurd hS (not_le_of_gt (EReal.coe_lt_top _))
      | coe r =>
        have hr : r ≤ (‖μ‖ ^ 2 - ‖lam‖ ^ 2) / 2 := EReal.coe_le_coe_iff.mp hS
        have h2 : (2 : EReal) * (r : EReal) = ((2 * r : ℝ) : EReal) :=
          (EReal.coe_mul 2 r).symm
        rw [h2, EReal.coe_le_coe_iff]
        linarith
    · have hw_le : (((lam - μ) * star w).re : EReal) ≤
          PaperLib.Complex.supportFunction
            (PaperLib.LinearPMap.numericalRange (T.toLinearMap.toPMap ⊤).inverse) (lam - μ) :=
        PaperLib.Complex.le_supportFunction hw (lam - μ)
      generalize hEq :
          PaperLib.Complex.supportFunction
            (PaperLib.LinearPMap.numericalRange (T.toLinearMap.toPMap ⊤).inverse) (lam - μ) = S
        at hw_le h
      induction S with
      | bot =>
        exact absurd (le_bot_iff.mp hw_le) (EReal.coe_ne_bot _)
      | top =>
        rw [EReal.mul_top_of_pos h2_pos] at h
        exact absurd h (not_le_of_gt (EReal.coe_lt_top _))
      | coe r =>
        have hr1 : ((lam - μ) * star w).re ≤ r := EReal.coe_le_coe_iff.mp hw_le
        have h2 : (2 : EReal) * (r : EReal) = ((2 * r : ℝ) : EReal) :=
          (EReal.coe_mul 2 r).symm
        rw [h2, EReal.coe_le_coe_iff] at h
        linarith
  exact hnorm_iff.trans (hquad_iff.trans hereal_iff)

/-- Strict non-contractivity when the inverse numerical range is the full complex plane: if
`T : H →L[ℂ] H` is injective with `W(T⁻¹) = Set.univ`, `lam ≠ μ`, and `1 + μ • T` is invertible,
then `1 < ‖(1 + lam • T) * Ring.inverse (1 + μ • T)‖`. -/
theorem one_lt_opNorm_one_add_smul_mul_inverse_of_numericalRange_eq_univ
    {T : H →L[ℂ] H} (hT : Function.Injective T)
    (hW : PaperLib.LinearPMap.numericalRange (T.toLinearMap.toPMap ⊤).inverse = Set.univ)
    {lam μ : ℂ} (hne : lam ≠ μ) (hμ : IsUnit (1 + μ • T)) :
    1 < ‖(1 + lam • T) * Ring.inverse (1 + μ • T)‖ := by
  by_contra hle
  push Not at hle
  have hsupp := (opNorm_one_add_smul_mul_inverse_le_one_iff hT hμ).mp hle
  have h2_pos : (0 : EReal) < 2 := by norm_num
  rw [hW, PaperLib.Complex.supportFunction_univ (sub_ne_zero.mpr hne),
    EReal.mul_top_of_pos h2_pos] at hsupp
  exact not_le_of_gt (EReal.coe_lt_top _) hsupp

/-- If the unbounded inverse numerical range $W(T^{-1})$ is unbounded, then for every invertible
`1 + μ • T` and every `lam : ℂ`, the Möbius operator `(1 + lam • T) * Ring.inverse (1 + μ • T)`
has operator norm at least `1`. -/
theorem one_le_opNorm_one_add_smul_mul_inverse_of_not_isBounded
    {T : H →L[ℂ] H} (hT : Function.Injective T)
    (hunb : ¬ Bornology.IsBounded
      (PaperLib.LinearPMap.numericalRange (T.toLinearMap.toPMap ⊤).inverse))
    (lam μ : ℂ) (hμ : IsUnit (1 + μ • T)) :
    1 ≤ ‖(1 + lam • T) * Ring.inverse (1 + μ • T)‖ := by
  set M := (1 + lam • T) * Ring.inverse (1 + μ • T)
  by_contra hlt
  push Not at hlt
  have h1_sub : 0 < 1 - ‖M‖ := sub_pos.mpr hlt
  let R : ℝ := (‖lam‖ + ‖μ‖ + 1) / (1 - ‖M‖)
  have hex_gt : ∃ w ∈ PaperLib.LinearPMap.numericalRange (T.toLinearMap.toPMap ⊤).inverse,
      R < ‖w‖ := by
    by_contra hball
    push Not at hball
    exact hunb ((Metric.isBounded_iff_subset_closedBall 0).mpr
      ⟨R, fun w hw ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hball w hw⟩)
  obtain ⟨w, hw_mem, hw_gt⟩ := hex_gt
  obtain ⟨x, hxTx, rfl⟩ := (mem_inverse_toPMap_top_numericalRange_iff hT).mp hw_mem
  have hx_ge : R < ‖x‖ := calc
    R < ‖⟪T x, x⟫_ℂ‖ := hw_gt
    _ ≤ ‖T x‖ * ‖x‖ := norm_inner_le_norm _ _
    _ = ‖x‖ := by rw [hxTx, one_mul]
  have hMx : M ((1 + μ • T) x) = (1 + lam • T) x := by
    change ((1 + lam • T) * (Ring.inverse (1 + μ • T) * (1 + μ • T))) x = (1 + lam • T) x
    rw [Ring.inverse_mul_cancel _ hμ, mul_one]
  have hlow : ‖x‖ - ‖lam‖ ≤ ‖(1 + lam • T) x‖ := by
    have h1 : (1 + lam • T) x = x + lam • T x := by simp [add_apply, smul_apply]
    have htri := norm_sub_norm_le x (-(lam • T x))
    rw [sub_neg_eq_add, norm_neg, norm_smul, hxTx, mul_one, ← h1] at htri
    exact htri
  have hhigh : ‖M ((1 + μ • T) x)‖ ≤ ‖M‖ * (‖x‖ + ‖μ‖) := by
    have h1 : (1 + μ • T) x = x + μ • T x := by simp [add_apply, smul_apply]
    calc ‖M ((1 + μ • T) x)‖
        ≤ ‖M‖ * ‖(1 + μ • T) x‖ := le_opNorm M _
      _ ≤ ‖M‖ * (‖x‖ + ‖μ • T x‖) := by
          rw [h1]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg M)
      _ = ‖M‖ * (‖x‖ + ‖μ‖) := by rw [norm_smul, hxTx, mul_one]
  rw [hMx] at hhigh
  have hineq : (1 - ‖M‖) * ‖x‖ ≤ ‖lam‖ + ‖μ‖ := by
    nlinarith [norm_nonneg M, norm_nonneg μ]
  have hR_lt : ‖lam‖ + ‖μ‖ + 1 < (1 - ‖M‖) * ‖x‖ := by
    have := mul_lt_mul_of_pos_left hx_ge h1_sub
    rwa [mul_div_cancel₀ _ h1_sub.ne'] at this
  linarith

/-- If $W(T^{-1})$ is contained in the closed right half-plane, then $W(T)$ is also contained in
the closed right half-plane. -/
theorem numericalRange_subset_rightHalfPlane_of_inverse
    {T : H →L[ℂ] H} (hT : Function.Injective T)
    (hW : PaperLib.LinearPMap.numericalRange (T.toLinearMap.toPMap ⊤).inverse ⊆
      {z : ℂ | 0 ≤ z.re}) :
    T.numericalRange ⊆ {z : ℂ | 0 ≤ z.re} := by
  intro z hz
  obtain ⟨x, -, rfl⟩ := mem_numericalRange_iff.mp hz
  rcases eq_or_ne (T x) 0 with hTx | hTx
  · simp [hTx]
  · have hpos : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
    have hc_ne : ((‖T x‖ : ℂ)) ≠ 0 := by exact_mod_cast hpos.ne'
    let x' : H := ((‖T x‖ : ℂ)⁻¹) • x
    have hTx' : T x' = ((‖T x‖ : ℂ)⁻¹) • T x := map_smul T _ x
    have hnorm : ‖T x'‖ = 1 := by
      rw [hTx', norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hpos.ne']
    have hw : 0 ≤ (⟪T x', x'⟫_ℂ).re :=
      hW ((mem_inverse_toPMap_top_numericalRange_iff hT).mpr ⟨x', hnorm, rfl⟩)
    have hrel : ⟪x, T x⟫_ℂ = ((‖T x‖ ^ 2 : ℝ) : ℂ) * star ⟪T x', x'⟫_ℂ := by
      rw [hTx', inner_smul_left, inner_smul_right, Complex.conj_inv, Complex.conj_ofReal,
        star_mul', star_mul', Complex.star_def, inner_conj_symm, Complex.conj_inv,
        Complex.conj_ofReal]
      have hinv_cancel : ((‖T x‖ ^ 2 : ℝ) : ℂ) * ((‖T x‖ : ℂ)⁻¹ * (‖T x‖ : ℂ)⁻¹) = 1 := by
        push_cast; field_simp [hc_ne]
      calc ⟪x, T x⟫_ℂ
          = (((‖T x‖ ^ 2 : ℝ) : ℂ) * ((‖T x‖ : ℂ)⁻¹ * (‖T x‖ : ℂ)⁻¹)) * ⟪x, T x⟫_ℂ := by
            rw [hinv_cancel, one_mul]
        _ = ((‖T x‖ ^ 2 : ℝ) : ℂ) * ((‖T x‖ : ℂ)⁻¹ * ((‖T x‖ : ℂ)⁻¹ * ⟪x, T x⟫_ℂ)) := by ring
    rw [Set.mem_ofPred_eq, hrel, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_re]
    exact mul_nonneg (sq_nonneg _) hw

end MobiusAbstract

section MobiusHalfPlane

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On a complete complex Hilbert space, if `T : H →L[ℂ] H` is injective with
$W(T^{-1}) \subseteq \{z \in \mathbb{C} : \mathrm{Re}\,z \ge 0\}$, then $\sigma(T)$ is contained
in $\{z \in \mathbb{C} : \mathrm{Re}\,z \ge 0\}$ and `1 + μ • T` is invertible whenever
`0 < μ.re`. -/
theorem isUnit_one_add_smul_of_inverse_numericalRange_subset_rightHalfPlane
    {T : H →L[ℂ] H} (hT : Function.Injective T)
    (hW : PaperLib.LinearPMap.numericalRange (T.toLinearMap.toPMap ⊤).inverse ⊆
      {z : ℂ | 0 ≤ z.re})
    {μ : ℂ} (hμ : 0 < μ.re) :
    IsUnit (1 + μ • T) := by
  have hspec : spectrum ℂ T ⊆ {z : ℂ | 0 ≤ z.re} := by
    have hclosed : IsClosed {z : ℂ | 0 ≤ z.re} :=
      isClosed_le continuous_const Complex.continuous_re
    exact T.spectrum_subset_closure_numericalRange.trans
      (closure_minimal (numericalRange_subset_rightHalfPlane_of_inverse hT hW) hclosed)
  have hμ_ne : μ ≠ 0 := fun h ↦ by simp [h] at hμ
  have hneg_inv_notMem : -μ⁻¹ ∉ spectrum ℂ T := by
    intro hmem
    have hre := hspec hmem
    simp only [Set.mem_ofPred_eq, Complex.neg_re, Complex.inv_re] at hre
    have hpos : 0 < μ.re / Complex.normSq μ :=
      div_pos hμ (Complex.normSq_pos.mpr hμ_ne)
    linarith
  rw [spectrum.mem_iff, not_not] at hneg_inv_notMem
  have hμ_unit : IsUnit (algebraMap ℂ (H →L[ℂ] H) (-μ)) :=
    (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hμ_ne)).map (algebraMap ℂ (H →L[ℂ] H))
  have hprod :
      algebraMap ℂ (H →L[ℂ] H) (-μ) * (algebraMap ℂ (H →L[ℂ] H) (-μ⁻¹) - T) = 1 + μ • T := by
    rw [mul_sub, ← map_mul, neg_mul_neg, mul_inv_cancel₀ hμ_ne, map_one,
      Algebra.algebraMap_eq_smul_one]
    ext v
    simp
  exact hprod ▸ hμ_unit.mul hneg_inv_notMem

/-- Right-half-plane Möbius characterization: for an injective bounded operator `T : H →L[ℂ] H`
on a complex Hilbert space with `W(T⁻¹) = {z : ℂ | 0 ≤ z.re}` and distinct `lam ≠ μ`,
`1 + μ • T` is invertible and `‖(1 + lam • T) * Ring.inverse (1 + μ • T)‖ = 1` if and only if
`0 < μ.re` and `lam ∈ PaperLib.Complex.conjHalfOpenSegment μ`. -/
theorem isUnit_and_opNorm_one_add_smul_mul_inverse_eq_one_iff
    {T : H →L[ℂ] H} (hT : Function.Injective T)
    (hW : PaperLib.LinearPMap.numericalRange (T.toLinearMap.toPMap ⊤).inverse =
      {z : ℂ | 0 ≤ z.re})
    {lam μ : ℂ} (hne : lam ≠ μ) :
    (IsUnit (1 + μ • T) ∧ ‖(1 + lam • T) * Ring.inverse (1 + μ • T)‖ = 1) ↔
      0 < μ.re ∧ lam ∈ PaperLib.Complex.conjHalfOpenSegment μ := by
  have hunb : ¬ Bornology.IsBounded
      (PaperLib.LinearPMap.numericalRange (T.toLinearMap.toPMap ⊤).inverse) := by
    rw [hW, Metric.isBounded_iff_subset_closedBall 0]
    rintro ⟨R, hR⟩
    have hmem : ((max R 0 + 1 : ℝ) : ℂ) ∈ {z : ℂ | 0 ≤ z.re} := by
      simp only [Set.mem_ofPred_eq, Complex.ofReal_re]
      linarith [le_max_right R 0]
    have hle := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [le_max_right R 0])] at hle
    linarith [le_max_left R 0]
  have hle_iff :
      IsUnit (1 + μ • T) →
        (‖(1 + lam • T) * Ring.inverse (1 + μ • T)‖ ≤ 1 ↔
          0 < μ.re ∧ lam ∈ PaperLib.Complex.conjHalfOpenSegment μ) := by
    intro hμ
    rw [opNorm_one_add_smul_mul_inverse_le_one_iff hT hμ, hW,
      PaperLib.Complex.supportFunction_rightHalfPlane (lam - μ),
      ← PaperLib.Complex.im_eq_zero_and_re_le_zero_and_norm_le_iff_conjHalfOpenSegment hne]
    split_ifs with hcond
    · rw [mul_zero, EReal.coe_nonneg]
      refine ⟨fun hsq ↦ ⟨hcond.1, hcond.2, ?_⟩, fun ⟨_, _, hnorm⟩ ↦ ?_⟩
      · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
        linarith
      · have hsq : ‖lam‖ ^ 2 ≤ ‖μ‖ ^ 2 :=
          (sq_le_sq₀ (norm_nonneg lam) (norm_nonneg μ)).mpr hnorm
        linarith
    · have h2_pos : (0 : EReal) < 2 := by norm_num
      rw [EReal.mul_top_of_pos h2_pos]
      refine ⟨fun htop ↦ (not_le_of_gt (EReal.coe_lt_top _) htop).elim,
        fun ⟨him, hre, _⟩ ↦ (hcond ⟨him, hre⟩).elim⟩
  refine ⟨fun ⟨hμ, heq⟩ ↦ (hle_iff hμ).mp heq.le, fun hseg ↦ ?_⟩
  have hμ : IsUnit (1 + μ • T) :=
    isUnit_one_add_smul_of_inverse_numericalRange_subset_rightHalfPlane hT hW.subset hseg.1
  refine ⟨hμ, le_antisymm ((hle_iff hμ).mpr hseg) ?_⟩
  exact one_le_opNorm_one_add_smul_mul_inverse_of_not_isBounded hT hunb lam μ hμ

end MobiusHalfPlane

/-- Non-vacuity and non-tautology witness on `ℂ →L[ℂ] ℂ`: for `T = 1`, there exist scalar pairs
`(lam, μ)` with invertible `1 + μ • T` such that `(1 + lam • T) * Ring.inverse (1 + μ • T)` is a
contraction (`≤ 1`) and pairs for which its operator norm strictly exceeds `1`. -/
theorem exists_mobius_contraction_and_not_contraction :
    let T : ℂ →L[ℂ] ℂ := 1
    (∃ lam μ : ℂ, IsUnit (1 + μ • T) ∧ ‖(1 + lam • T) * Ring.inverse (1 + μ • T)‖ ≤ 1) ∧
    (∃ lam μ : ℂ, IsUnit (1 + μ • T) ∧ ¬ ‖(1 + lam • T) * Ring.inverse (1 + μ • T)‖ ≤ 1) := by
  intro T
  have h00 : (1 : ℂ →L[ℂ] ℂ) + (0 : ℂ) • T = 1 := by
    apply _root_.ContinuousLinearMap.ext
    intro x
    simp
  have h10 : (1 : ℂ →L[ℂ] ℂ) + (1 : ℂ) • T = 1 + 1 := by
    apply _root_.ContinuousLinearMap.ext
    intro x
    simp [T]
  refine ⟨⟨0, 0, ?_, ?_⟩, ⟨1, 0, ?_, ?_⟩⟩
  · rw [h00]
    exact isUnit_one
  · rw [h00, Ring.inverse_one, mul_one, norm_one]
  · rw [h00]
    exact isUnit_one
  · rw [h00, h10, Ring.inverse_one, mul_one]
    intro hle
    let S : ℂ →L[ℂ] ℂ := 1 + 1
    change ‖S‖ ≤ 1 at hle
    have happ := le_opNorm S (1 : ℂ)
    have hS1 : ‖S 1‖ = 2 := by
      change ‖(1 : ℂ) + 1‖ = 2
      norm_num
    rw [hS1, norm_one, mul_one] at happ
    linarith

end PaperLib.ContinuousLinearMap
