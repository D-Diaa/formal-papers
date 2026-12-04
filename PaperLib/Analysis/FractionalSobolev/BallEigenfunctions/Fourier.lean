module

public import PaperLib.Analysis.Fourier.BesselHankel.Plancherel
public import PaperLib.Analysis.Fourier.RadialBessel
public import PaperLib.Analysis.FractionalSobolev.BallEigenfunctions.Orthogonality
public import PaperLib.Analysis.FractionalSobolev.BallEigenfunctions.Sonine

import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Fourier Transform of Ball Eigenfunctions and Weber–Schafheitlin Plancherel Orthogonality

Computes the exact Bochner–Fourier transform of the unit-ball eigenfunction `fracBallEigenfun`
(for all `n ≥ 1`, `0 < s`, `m : ℕ`) and of the 1D odd Jacobi function `oneDJacobiOddFun`, and
proves Weber–Schafheitlin Plancherel orthogonality
`∫ ξ in Ioi 0, J_{ν + 2m}(ξ) * J_{ν + 2q}(ξ) / ξ = δ_{mq} / (2 (ν + 2m))` for all `ν > 0`
via `MeasureTheory.hankelTransform1D`.

## Main declarations

* `TauCeti.RealFracSobolev.fourier_fracBallEigenfun`,
  `TauCeti.RealFracSobolev.fourier_oneDJacobiOddFun`.
* `TauCeti.RealFracSobolev.integral_besselJ_mul_div_self`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Polynomial Set Topology
open scoped ENNReal FourierTransform InnerProductSpace Nat Real

private lemma measurable_besselJ (μ : ℝ) : Measurable (Real.besselJ μ) := by
  have heq : Real.besselJ μ = fun x : ℝ ↦
      ∑' j : ℕ, (-1 : ℝ) ^ j * (x / 2) ^ (2 * (j : ℝ) + μ) /
        ((j ! : ℝ) * Real.Gamma ((j : ℝ) + μ + 1)) :=
    funext fun x ↦ (Real.hasSum_besselJ μ x).tsum_eq.symm
  rw [heq]
  refine Measurable.tsum fun j ↦ ?_
  exact (measurable_const.mul ((measurable_id.div_const 2).pow_const _)).div_const _

private lemma integral_neg_one_one_of_odd {f : ℝ → ℝ} (hf_int : IntervalIntegrable f volume (-1) 1)
    (hf : ∀ t : ℝ, f (-t) = -f t) : ∫ t in (-1 : ℝ)..1, f t = 0 := by
  have h1 : ∫ t in (-1 : ℝ)..1, f t = (∫ t in (-1 : ℝ)..0, f t) + ∫ t in (0 : ℝ)..1, f t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_int.mono_set (Set.uIcc_subset_uIcc_left (by norm_num)))
      (hf_int.mono_set (Set.uIcc_subset_uIcc_right (by norm_num)))).symm
  have h2 : ∫ t in (-1 : ℝ)..0, f t = -∫ t in (0 : ℝ)..1, f t := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) f
    simp only [neg_zero, hf, intervalIntegral.integral_neg] at hcomp
    linarith
  linarith

private lemma integral_neg_one_one_of_even {f : ℝ → ℝ} (hf_int : IntervalIntegrable f volume (-1) 1)
    (hf : ∀ t : ℝ, f (-t) = f t) : ∫ t in (-1 : ℝ)..1, f t = 2 * ∫ t in (0 : ℝ)..1, f t := by
  have h1 : ∫ t in (-1 : ℝ)..1, f t = (∫ t in (-1 : ℝ)..0, f t) + ∫ t in (0 : ℝ)..1, f t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_int.mono_set (Set.uIcc_subset_uIcc_left (by norm_num)))
      (hf_int.mono_set (Set.uIcc_subset_uIcc_right (by norm_num)))).symm
  have h2 : ∫ t in (-1 : ℝ)..0, f t = ∫ t in (0 : ℝ)..1, f t := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) f
    simp only [neg_zero, hf] at hcomp
    exact hcomp.symm
  linarith

/-! ### 1. Exact Bochner–Fourier Transforms -/

section FourierTransforms

private lemma fourier_euclideanFinOne {g : ℝ → ℂ} (ξ : EuclideanSpace ℝ (Fin 1)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0)) ξ =
      ∫ t : ℝ, Complex.exp (-Complex.I * ((2 * π * t * ξ 0 : ℝ) : ℂ)) * g t := by
  let e_lp : (Fin 1 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toHomeomorph.toMeasurableEquiv
  have h_lp : MeasurePreserving e_lp volume volume :=
    PiLp.volume_preserving_toLp (Fin 1)
  let e1 : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    e_lp.symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he1_mp : MeasurePreserving e1 volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp h_lp.symm
  have hξ_eq : ∀ x : EuclideanSpace ℝ (Fin 1), ⟪x, ξ⟫_ℝ = x 0 * ξ 0 := fun x ↦ by
    rw [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      RCLike.inner_apply, conj_trivial, mul_comm]
  rw [Real.fourier_eq']
  simp only [smul_eq_mul]
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦
      Complex.exp (((-2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * g (x 0)) =
      (fun t : ℝ ↦ Complex.exp (-Complex.I * ((2 * π * t * ξ 0 : ℝ) : ℂ)) * g t) ∘ e1 := by
    ext x
    have he1x : e1 x = x 0 := by simp [e1, e_lp]
    simp only [Function.comp_apply, he1x, hξ_eq x]
    congr 2; push_cast; ring
  rw [heq]
  exact he1_mp.integral_comp' (g := fun t : ℝ ↦
    Complex.exp (-Complex.I * ((2 * π * t * ξ 0 : ℝ) : ℂ)) * g t)

/-- **Exact Bochner–Fourier transform of `fracBallEigenfun`**: for all `n ≥ 1`, `s > 0`, `m : ℕ`,
and `ξ ≠ 0` in `EuclideanSpace ℝ (Fin n)`,
`𝓕 (fun x ↦ (fracBallEigenfun n m s x : ℂ)) ξ` equals
`(-1)^m * (Γ(s/2 + m + 1) / m!) * π^(-s/2) * ‖ξ‖^(-(n+s)/2) * J_{(n+s)/2 + 2m}(2π ‖ξ‖)`. -/
theorem fourier_fracBallEigenfun {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {s : ℝ} (hs : 0 < s)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦ (fracBallEigenfun n m s x : ℂ)) ξ =
      (((-1 : ℝ) ^ m * (Real.Gamma (s / 2 + m + 1) / (m ! : ℝ)) *
        Real.pi ^ (-s / 2) * ‖ξ‖ ^ (-(((n : ℝ) + s) / 2)) *
        Real.besselJ (((n : ℝ) + s) / 2 + 2 * m) (2 * Real.pi * ‖ξ‖) : ℝ) : ℂ) := by
  have hs2 : -2 < s := by linarith
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hint_real := integrable_fracBallEigenfun hn m hs2
  have hint_c : Integrable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (fracBallEigenfun n m s x : ℂ)) volume :=
    hint_real.ofReal
  let g : ℝ → ℝ := fun r ↦ if r < 1 then
    (1 - r ^ 2) ^ (s / 2) * (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) m).eval (2 * r ^ 2 - 1)
    else 0
  have hg_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      (fracBallEigenfun n m s x : ℂ) = (g ‖x‖ : ℂ) := fun x ↦ by
    dsimp only [g, fracBallEigenfun_def]
  have hβ_gt : -1 < (n : ℝ) / 2 - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsonine := integral_one_sub_rpow_mul_jacobiPoly_mul_besselJ
    (α := s / 2) (β := (n : ℝ) / 2 - 1) (by linarith) hβ_gt m (by positivity : 0 < 2 * π * ‖ξ‖)
  have hord : s / 2 + ((n : ℝ) / 2 - 1) + 2 * (m : ℝ) + 1 = ((n : ℝ) + s) / 2 + 2 * (m : ℝ) := by
    ring
  rw [hord] at hsonine
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hnorm_ξ : ‖ξ‖ = |ξ 0| := by
      rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]
    have hg1 : ∀ x : EuclideanSpace ℝ (Fin 1),
        (fracBallEigenfun 1 m s x : ℂ) = (g |x 0| : ℂ) := fun x ↦ by
      rw [hg_eq x, PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]
    have hg_int1 : Integrable (fun t : ℝ ↦ (g |t| : ℂ)) volume := by
      let e_lp : (Fin 1 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
        (EuclideanSpace.equiv (Fin 1) ℝ).symm.toHomeomorph.toMeasurableEquiv
      have h_lp : MeasurePreserving e_lp volume volume :=
        PiLp.volume_preserving_toLp (Fin 1)
      let e1 : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
        (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans e_lp
      have he1_mp : MeasurePreserving e1 volume volume :=
        h_lp.comp (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
      have hc : (fun t : ℝ ↦ (g |t| : ℂ)) =
          (fun x : EuclideanSpace ℝ (Fin 1) ↦ (fracBallEigenfun 1 m s x : ℂ)) ∘ e1 := by
        ext t
        rw [Function.comp_apply, hg1]
        have h0 : (e1 t) 0 = t := by simp [e1, e_lp]
        rw [h0]
      rw [hc]
      exact (he1_mp.integrable_comp_emb e1.measurableEmbedding).mpr hint_c
    have h_f1 := fourier_euclideanFinOne (g := fun t ↦ (g |t| : ℂ)) ξ
    have hf_eq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (fracBallEigenfun 1 m s x : ℂ)) =
        fun x ↦ (g |x 0| : ℂ) := funext hg1
    rw [hf_eq, h_f1]
    have h_symm : ∫ t : ℝ, Complex.exp (-Complex.I * ((2 * π * t * ξ 0 : ℝ) : ℂ)) * (g |t| : ℂ) =
        ((2 * ∫ r in Ioo (0 : ℝ) 1, g r * Real.cos (2 * π * ‖ξ‖ * r) : ℝ) : ℂ) := by
      have hsupp : ∫ t : ℝ, Complex.exp (-Complex.I * ((2 * π * t * ξ 0 : ℝ) : ℂ)) * (g |t| : ℂ) =
          ∫ t in Ioo (-1 : ℝ) 1,
            Complex.exp (-Complex.I * ((2 * π * t * ξ 0 : ℝ) : ℂ)) * (g |t| : ℂ) := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro t ht
        have h1t : 1 ≤ |t| := by
          rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
          rcases ht with hle | hge
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; linarith
        simp [g, not_lt.mpr h1t]
      rw [hsupp, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
      have hre_even : ∀ t : ℝ,
          Complex.exp (-Complex.I * ((2 * π * t * ξ 0 : ℝ) : ℂ)) * (g |t| : ℂ) =
          ((Real.cos (2 * π * ‖ξ‖ * t) * g |t| : ℝ) : ℂ) +
            (-Complex.I * ((Real.sin (2 * π * t * ξ 0) * g |t| : ℝ) : ℂ)) := fun t ↦ by
        rw [show -Complex.I * ((2 * π * t * ξ 0 : ℝ) : ℂ) =
          ((-(2 * π * t * ξ 0) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, hnorm_ξ]
        have hcos_abs : Real.cos (2 * π * t * ξ 0) = Real.cos (2 * π * |ξ 0| * t) := by
          rcases abs_choice (ξ 0) with h | h <;> rw [h]
          · ring_nf
          · rw [show 2 * π * (-ξ 0) * t = -(2 * π * t * ξ 0) by ring, Real.cos_neg]
        rw [hcos_abs]; push_cast; ring
      have hint_Icc : IntervalIntegrable
          (fun t : ℝ ↦ Complex.exp (-Complex.I * ((2 * π * t * ξ 0 : ℝ) : ℂ)) * (g |t| : ℂ))
          volume (-1) 1 :=
        (hg_int1.bdd_mul (by fun_prop) (Eventually.of_forall fun t ↦ by
          rw [show -Complex.I * ((2 * π * t * ξ 0 : ℝ) : ℂ) =
            ((-(2 * π * t * ξ 0) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I])).intervalIntegrable
      have hcont_gabs : Continuous (fun t : ℝ ↦ g |t|) := by
        have heq : (fun t : ℝ ↦ g |t|) =
            fun t : ℝ ↦ fracBallEigenfun 1 m s (WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) := by
          ext t
          have hnrm : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ t)‖ = |t| := by
            rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]
          rw [fracBallEigenfun_def, hnrm]
        rw [heq]
        exact (continuous_fracBallEigenfun 1 m hs).comp
          ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
            (continuous_pi fun _ ↦ continuous_id))
      have hint_re_real : IntervalIntegrable
          (fun t : ℝ ↦ Real.cos (2 * π * ‖ξ‖ * t) * g |t|) volume (-1) 1 :=
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
          hcont_gabs).intervalIntegrable (-1) 1
      have hint_re : IntervalIntegrable
          (fun t : ℝ ↦ ((Real.cos (2 * π * ‖ξ‖ * t) * g |t| : ℝ) : ℂ)) volume (-1) 1 :=
        (Complex.continuous_ofReal.comp
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
            hcont_gabs)).intervalIntegrable (-1) 1
      have hint_im_real : IntervalIntegrable
          (fun t : ℝ ↦ Real.sin (2 * π * t * ξ 0) * g |t|) volume (-1) 1 :=
        ((Real.continuous_sin.comp ((continuous_const.mul continuous_id).mul continuous_const)).mul
          hcont_gabs).intervalIntegrable (-1) 1
      have hint_im : IntervalIntegrable
          (fun t : ℝ ↦ -Complex.I * ((Real.sin (2 * π * t * ξ 0) * g |t| : ℝ) : ℂ))
          volume (-1) 1 :=
        (hint_Icc.sub hint_re).congr (fun t _ ↦ by rw [hre_even t]; ring)
      rw [intervalIntegral.integral_congr (fun t _ ↦ hre_even t),
        intervalIntegral.integral_add hint_re hint_im]
      have him_zero : ∫ t in (-1 : ℝ)..1,
          -Complex.I * ((Real.sin (2 * π * t * ξ 0) * g |t| : ℝ) : ℂ) = 0 := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
        have hodd : ∫ t in (-1 : ℝ)..1, Real.sin (2 * π * t * ξ 0) * g |t| = 0 :=
          integral_neg_one_one_of_odd hint_im_real (fun t ↦ by
            simp [Real.sin_neg, abs_neg])
        simp [hodd]
      rw [him_zero, add_zero, intervalIntegral.integral_ofReal]
      congr 1
      have heven : ∫ t in (-1 : ℝ)..1, Real.cos (2 * π * ‖ξ‖ * t) * g |t| =
          2 * ∫ t in (0 : ℝ)..1, Real.cos (2 * π * ‖ξ‖ * t) * g |t| :=
        integral_neg_one_one_of_even hint_re_real (fun t ↦ by
          simp [Real.cos_neg, abs_neg])
      rw [heven, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      rw [abs_of_pos hr.1, mul_comm]
    rw [h_symm]
    have hcos_bessel : ∀ r ∈ Ioo (0 : ℝ) 1,
        2 * (g r * Real.cos (2 * π * ‖ξ‖ * r)) =
        (π * ‖ξ‖ ^ (1 / 2 : ℝ)) * ((2 * r) *
          ((1 - r ^ 2) ^ (s / 2) * (r ^ 2) ^ (((1 : ℝ) / 2 - 1) / 2) *
            (jacobiPoly ℝ (s / 2) ((1 : ℝ) / 2 - 1) m).eval (2 * r ^ 2 - 1) *
            Real.besselJ ((1 : ℝ) / 2 - 1) (2 * π * ‖ξ‖ * Real.sqrt (r ^ 2)))) := by
      intro r hr
      have hr0 : 0 < r := hr.1
      have harg : 0 < 2 * π * ‖ξ‖ * r := by positivity
      have hb := Real.besselJ_neg_one_half harg
      rw [show (-1 : ℝ) / 2 = -(1 / 2) by norm_num] at hb
      rw [Real.sqrt_sq hr0.le]
      have hcos : Real.cos (2 * π * ‖ξ‖ * r) =
          Real.sqrt (π * (2 * π * ‖ξ‖ * r) / 2) * Real.besselJ (-(1 / 2)) (2 * π * ‖ξ‖ * r) := by
        rw [hb, ← mul_assoc, ← Real.sqrt_mul (by positivity)]
        have h1 : π * (2 * π * ‖ξ‖ * r) / 2 * (2 / (π * (2 * π * ‖ξ‖ * r))) = 1 := by
          field_simp [Real.pi_ne_zero, hξ_pos.ne', hr0.ne']
        rw [h1, Real.sqrt_one, one_mul]
      have hsqrt_fac : 2 * Real.sqrt (π * (2 * π * ‖ξ‖ * r) / 2) =
          π * ‖ξ‖ ^ (1 / 2 : ℝ) * (2 * r) * (r ^ 2) ^ (((1 : ℝ) / 2 - 1) / 2) := by
        have h1 : π * (2 * π * ‖ξ‖ * r) / 2 = π ^ 2 * (‖ξ‖ * r) := by ring
        rw [h1, Real.sqrt_mul (sq_nonneg π), Real.sqrt_sq Real.pi_pos.le,
          Real.sqrt_mul hξ_pos.le, Real.sqrt_eq_rpow ‖ξ‖,
          ← Real.rpow_two r, ← Real.rpow_mul hr0.le, Real.sqrt_eq_rpow r]
        have hr_pow : r * r ^ (2 * (((1 : ℝ) / 2 - 1) / 2)) = r ^ (1 / 2 : ℝ) := by
          calc r * r ^ (2 * (((1 : ℝ) / 2 - 1) / 2))
              = r ^ (1 : ℝ) * r ^ (2 * (((1 : ℝ) / 2 - 1) / 2)) := by rw [Real.rpow_one]
            _ = r ^ ((1 : ℝ) + 2 * (((1 : ℝ) / 2 - 1) / 2)) := (Real.rpow_add hr0 _ _).symm
            _ = r ^ (1 / 2 : ℝ) := by congr 1; ring
        calc 2 * (π * (‖ξ‖ ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ)))
            = π * ‖ξ‖ ^ (1 / 2 : ℝ) * (2 * r ^ (1 / 2 : ℝ)) := by ring
          _ = π * ‖ξ‖ ^ (1 / 2 : ℝ) *
                (2 * (r * r ^ (2 * (((1 : ℝ) / 2 - 1) / 2)))) := by rw [hr_pow]
          _ = _ := by ring
      dsimp only [g]
      rw [ite_eq_left hr.2, hcos, Nat.cast_one]
      calc 2 * ((1 - r ^ 2) ^ (s / 2) *
            (jacobiPoly ℝ (s / 2) ((1 : ℝ) / 2 - 1) m).eval (2 * r ^ 2 - 1) *
            (Real.sqrt (π * (2 * π * ‖ξ‖ * r) / 2) *
              Real.besselJ (-(1 / 2)) (2 * π * ‖ξ‖ * r)))
          = (2 * Real.sqrt (π * (2 * π * ‖ξ‖ * r) / 2)) *
              ((1 - r ^ 2) ^ (s / 2) *
                (jacobiPoly ℝ (s / 2) ((1 : ℝ) / 2 - 1) m).eval (2 * r ^ 2 - 1) *
                Real.besselJ (-(1 / 2)) (2 * π * ‖ξ‖ * r)) := by ring
        _ = _ := by
            rw [hsqrt_fac, show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num]; ring
    have h_int_eq : 2 * ∫ r in Ioo (0 : ℝ) 1, g r * Real.cos (2 * π * ‖ξ‖ * r) =
        (π * ‖ξ‖ ^ (1 / 2 : ℝ)) * ∫ u in Ioo (0 : ℝ) 1,
          (1 - u) ^ (s / 2) * u ^ (((1 : ℝ) / 2 - 1) / 2) *
            (jacobiPoly ℝ (s / 2) ((1 : ℝ) / 2 - 1) m).eval (2 * u - 1) *
            Real.besselJ ((1 : ℝ) / 2 - 1) (2 * π * ‖ξ‖ * Real.sqrt u) := by
      rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Ioo hcos_bessel,
        integral_const_mul]
      congr 1
      simpa only [smul_eq_mul] using setIntegral_Ioo_sq (f := fun u : ℝ ↦
        (1 - u) ^ (s / 2) * u ^ (((1 : ℝ) / 2 - 1) / 2) *
          (jacobiPoly ℝ (s / 2) ((1 : ℝ) / 2 - 1) m).eval (2 * u - 1) *
          Real.besselJ ((1 : ℝ) / 2 - 1) (2 * π * ‖ξ‖ * Real.sqrt u))
    rw [h_int_eq]
    rw [Nat.cast_one] at hsonine ⊢
    rw [hsonine]
    congr 1
    have h2pi_pow : (2 * π * ‖ξ‖ / 2) ^ (-(s / 2 + 1)) =
        π ^ (-(s / 2 + 1)) * ‖ξ‖ ^ (-(s / 2 + 1)) := by
      rw [show 2 * π * ‖ξ‖ / 2 = π * ‖ξ‖ by ring,
        Real.mul_rpow Real.pi_pos.le hξ_pos.le]
    have hpi_comb : π * π ^ (-(s / 2 + 1)) = π ^ (-s / 2) := by
      calc π * π ^ (-(s / 2 + 1))
          = π ^ (1 : ℝ) * π ^ (-(s / 2 + 1)) := by rw [Real.rpow_one]
        _ = π ^ ((1 : ℝ) + -(s / 2 + 1)) := (Real.rpow_add Real.pi_pos _ _).symm
        _ = π ^ (-s / 2) := by congr 1; ring
    have hxi_comb : ‖ξ‖ ^ (1 / 2 : ℝ) * ‖ξ‖ ^ (-(s / 2 + 1)) =
        ‖ξ‖ ^ (-(((1 : ℝ) + s) / 2)) := by
      rw [← Real.rpow_add hξ_pos]
      congr 1; ring
    rw [h2pi_pow]
    calc π * ‖ξ‖ ^ (1 / 2 : ℝ) *
          ((-1 : ℝ) ^ m * (Real.Gamma (s / 2 + m + 1) / (m ! : ℝ)) *
            (π ^ (-(s / 2 + 1)) * ‖ξ‖ ^ (-(s / 2 + 1))) *
            Real.besselJ (((1 : ℝ) + s) / 2 + 2 * m) (2 * π * ‖ξ‖))
        = (-1 : ℝ) ^ m * (Real.Gamma (s / 2 + m + 1) / (m ! : ℝ)) *
            (π * π ^ (-(s / 2 + 1))) * (‖ξ‖ ^ (1 / 2 : ℝ) * ‖ξ‖ ^ (-(s / 2 + 1))) *
            Real.besselJ (((1 : ℝ) + s) / 2 + 2 * m) (2 * π * ‖ξ‖) := by ring
      _ = _ := by rw [hpi_comb, hxi_comb]
  · have hn2' : 2 ≤ n := hn2
    have hfr := MeasureTheory.fourier_radial hn2' (g := fun r ↦ (g r : ℂ))
      (hint_c.congr (.of_forall hg_eq)) hξ
    have hf_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦ (fracBallEigenfun n m s x : ℂ)) =
        fun x ↦ (g ‖x‖ : ℂ) := funext hg_eq
    rw [hf_eq, hfr]
    have hsupp : ∫ r in Ioi (0 : ℝ),
          (g r : ℂ) * (Real.besselJ (((n : ℝ) - 2) / 2) (2 * π * r * ‖ξ‖) : ℂ) *
            ((r ^ ((n : ℝ) / 2) : ℝ) : ℂ) =
        ∫ r in Ioo (0 : ℝ) 1,
          (g r : ℂ) * (Real.besselJ (((n : ℝ) - 2) / 2) (2 * π * r * ‖ξ‖) : ℂ) *
            ((r ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        Ioo_subset_Ioi_self fun r hr ↦ ?_
      have hge : 1 ≤ r := by
        by_contra hlt
        exact hr.2 ⟨hr.1, not_le.mp hlt⟩
      simp [g, not_lt.mpr hge]
    have hreal_int : ∫ r in Ioo (0 : ℝ) 1,
          (g r : ℂ) * (Real.besselJ (((n : ℝ) - 2) / 2) (2 * π * r * ‖ξ‖) : ℂ) *
            ((r ^ ((n : ℝ) / 2) : ℝ) : ℂ) =
        ((∫ r in Ioo (0 : ℝ) 1,
          g r * Real.besselJ (((n : ℝ) - 2) / 2) (2 * π * r * ‖ξ‖) *
            r ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
      have hfun : (fun r : ℝ ↦ (g r : ℂ) *
          (Real.besselJ (((n : ℝ) - 2) / 2) (2 * π * r * ‖ξ‖) : ℂ) *
            ((r ^ ((n : ℝ) / 2) : ℝ) : ℂ)) =
          fun r : ℝ ↦ ((g r * Real.besselJ (((n : ℝ) - 2) / 2) (2 * π * r * ‖ξ‖) *
            r ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
        ext r; push_cast; ring
      rw [hfun]
      exact integral_ofReal
    rw [hsupp, hreal_int, ← Complex.ofReal_mul]
    congr 1
    have hsub_eq : ∫ r in Ioo (0 : ℝ) 1,
          g r * Real.besselJ (((n : ℝ) - 2) / 2) (2 * π * r * ‖ξ‖) * r ^ ((n : ℝ) / 2) =
        2⁻¹ * ∫ u in Ioo (0 : ℝ) 1,
          (1 - u) ^ (s / 2) * u ^ (((n : ℝ) / 2 - 1) / 2) *
            (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) m).eval (2 * u - 1) *
            Real.besselJ ((n : ℝ) / 2 - 1) (2 * π * ‖ξ‖ * Real.sqrt u) := by
      have hrew : ∀ r ∈ Ioo (0 : ℝ) 1,
          g r * Real.besselJ (((n : ℝ) - 2) / 2) (2 * π * r * ‖ξ‖) * r ^ ((n : ℝ) / 2) =
          2⁻¹ * ((2 * r) * ((1 - r ^ 2) ^ (s / 2) * (r ^ 2) ^ (((n : ℝ) / 2 - 1) / 2) *
            (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) m).eval (2 * r ^ 2 - 1) *
            Real.besselJ ((n : ℝ) / 2 - 1) (2 * π * ‖ξ‖ * Real.sqrt (r ^ 2)))) := by
        intro r hr
        have hr0 : 0 < r := hr.1
        rw [Real.sqrt_sq hr0.le, show ((n : ℝ) - 2) / 2 = (n : ℝ) / 2 - 1 by ring]
        have hr_pow : r * (r ^ 2) ^ (((n : ℝ) / 2 - 1) / 2) = r ^ ((n : ℝ) / 2) := by
          rw [← Real.rpow_two r, ← Real.rpow_mul hr0.le]
          calc r * r ^ (2 * (((n : ℝ) / 2 - 1) / 2))
              = r ^ (1 : ℝ) * r ^ (2 * (((n : ℝ) / 2 - 1) / 2)) := by rw [Real.rpow_one]
            _ = r ^ ((1 : ℝ) + 2 * (((n : ℝ) / 2 - 1) / 2)) := (Real.rpow_add hr0 _ _).symm
            _ = r ^ ((n : ℝ) / 2) := by congr 1; ring
        dsimp only [g]
        rw [ite_eq_left hr.2]
        calc (1 - r ^ 2) ^ (s / 2) *
              (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) m).eval (2 * r ^ 2 - 1) *
              Real.besselJ ((n : ℝ) / 2 - 1) (2 * π * r * ‖ξ‖) * r ^ ((n : ℝ) / 2)
            = (1 - r ^ 2) ^ (s / 2) *
                (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) m).eval (2 * r ^ 2 - 1) *
                Real.besselJ ((n : ℝ) / 2 - 1) (2 * π * ‖ξ‖ * r) *
                (r * (r ^ 2) ^ (((n : ℝ) / 2 - 1) / 2)) := by
              rw [hr_pow, show 2 * π * r * ‖ξ‖ = 2 * π * ‖ξ‖ * r by ring]
          _ = _ := by ring
      rw [setIntegral_congr_fun measurableSet_Ioo hrew, integral_const_mul]
      congr 1
      simpa only [smul_eq_mul] using setIntegral_Ioo_sq (f := fun u : ℝ ↦
        (1 - u) ^ (s / 2) * u ^ (((n : ℝ) / 2 - 1) / 2) *
          (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) m).eval (2 * u - 1) *
          Real.besselJ ((n : ℝ) / 2 - 1) (2 * π * ‖ξ‖ * Real.sqrt u))
    rw [hsub_eq, hsonine]
    have h2pi_pow : (2 * π * ‖ξ‖ / 2) ^ (-(s / 2 + 1)) =
        π ^ (-(s / 2 + 1)) * ‖ξ‖ ^ (-(s / 2 + 1)) := by
      rw [show 2 * π * ‖ξ‖ / 2 = π * ‖ξ‖ by ring,
        Real.mul_rpow Real.pi_pos.le hξ_pos.le]
    have hpi_comb : π * π ^ (-(s / 2 + 1)) = π ^ (-s / 2) := by
      calc π * π ^ (-(s / 2 + 1))
          = π ^ (1 : ℝ) * π ^ (-(s / 2 + 1)) := by rw [Real.rpow_one]
        _ = π ^ ((1 : ℝ) + -(s / 2 + 1)) := (Real.rpow_add Real.pi_pos _ _).symm
        _ = π ^ (-s / 2) := by congr 1; ring
    have hxi_comb : ‖ξ‖ ^ (-(((n : ℝ) - 2) / 2)) * ‖ξ‖ ^ (-(s / 2 + 1)) =
        ‖ξ‖ ^ (-(((n : ℝ) + s) / 2)) := by
      rw [← Real.rpow_add hξ_pos]; congr 1; ring
    rw [h2pi_pow]
    calc 2 * π * ‖ξ‖ ^ (-(((n : ℝ) - 2) / 2)) *
          (2⁻¹ * ((-1 : ℝ) ^ m * (Real.Gamma (s / 2 + m + 1) / (m ! : ℝ)) *
            (π ^ (-(s / 2 + 1)) * ‖ξ‖ ^ (-(s / 2 + 1))) *
            Real.besselJ (((n : ℝ) + s) / 2 + 2 * m) (2 * π * ‖ξ‖)))
        = (2 * 2⁻¹) * (-1 : ℝ) ^ m * (Real.Gamma (s / 2 + m + 1) / (m ! : ℝ)) *
            (π * π ^ (-(s / 2 + 1))) *
            (‖ξ‖ ^ (-(((n : ℝ) - 2) / 2)) * ‖ξ‖ ^ (-(s / 2 + 1))) *
            Real.besselJ (((n : ℝ) + s) / 2 + 2 * m) (2 * π * ‖ξ‖) := by ring
      _ = _ := by rw [mul_inv_cancel₀ two_ne_zero, one_mul, hpi_comb, hxi_comb]

/-- **Exact 1D Fourier transform of `oneDJacobiOddFun m s`** for `0 < s`, `m : ℕ`, and `ξ ≠ 0`:
`𝓕 (fun t ↦ (oneDJacobiOddFun m s t : ℂ)) ξ` equals
`-I * (if 0 < ξ then 1 else -1) * (-1)^m * (Γ(s/2 + m + 1) / m!) * π^(-s/2) * |ξ|^(-(1 + s)/2) *
  J_{(1 + s)/2 + 2m + 1}(2π |ξ|)`. -/
theorem fourier_oneDJacobiOddFun (m : ℕ) {s : ℝ} (hs : 0 < s) {ξ : ℝ} (hξ : ξ ≠ 0) :
    𝓕 (fun t : ℝ ↦ (oneDJacobiOddFun m s t : ℂ)) ξ =
      -Complex.I * (((if 0 < ξ then (1 : ℝ) else -1 : ℝ) : ℂ)) *
        (((-1 : ℝ) ^ m * (Real.Gamma (s / 2 + m + 1) / (m ! : ℝ)) *
          Real.pi ^ (-s / 2) * |ξ| ^ (-((1 + s) / 2)) *
          Real.besselJ ((1 + s) / 2 + 2 * m + 1) (2 * Real.pi * |ξ|) : ℝ) : ℂ) := by
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
  have hcont : Continuous (oneDJacobiOddFun m s) := continuous_oneDJacobiOddFun m hs
  rw [Real.fourier_eq']
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  have hsupp : ∫ t : ℝ, Complex.exp (((-2 * π * (ξ * t) : ℝ) : ℂ) * Complex.I) *
        (oneDJacobiOddFun m s t : ℂ) =
      ∫ t in Ioo (-1 : ℝ) 1,
        Complex.exp (((-2 * π * (ξ * t) : ℝ) : ℂ) * Complex.I) *
          (oneDJacobiOddFun m s t : ℂ) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro t ht
    have h1t : 1 ≤ |t| := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
      rcases ht with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    simp [oneDJacobiOddFun_apply_of_one_le_abs h1t]
  rw [hsupp, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
  have hodd_fun : ∀ t : ℝ, oneDJacobiOddFun m s (-t) = -oneDJacobiOddFun m s t := fun t ↦ by
    rw [oneDJacobiOddFun_def, oneDJacobiOddFun_def, abs_neg]
    split_ifs <;> simp
  have hsplit : ∀ t : ℝ,
      Complex.exp (((-2 * π * (ξ * t) : ℝ) : ℂ) * Complex.I) * (oneDJacobiOddFun m s t : ℂ) =
      ((Real.cos (2 * π * t * ξ) * oneDJacobiOddFun m s t : ℝ) : ℂ) +
        (-Complex.I * ((Real.sin (2 * π * t * ξ) * oneDJacobiOddFun m s t : ℝ) : ℂ)) := fun t ↦ by
    rw [show ((-2 * π * (ξ * t) : ℝ) : ℂ) * Complex.I =
        ((-(2 * π * t * ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hint_re_real : IntervalIntegrable
      (fun t : ℝ ↦ Real.cos (2 * π * t * ξ) * oneDJacobiOddFun m s t) volume (-1) 1 :=
    ((Real.continuous_cos.comp ((continuous_const.mul continuous_id).mul continuous_const)).mul
      hcont).intervalIntegrable (-1) 1
  have hint_im_real : IntervalIntegrable
      (fun t : ℝ ↦ Real.sin (2 * π * t * ξ) * oneDJacobiOddFun m s t) volume (-1) 1 :=
    ((Real.continuous_sin.comp ((continuous_const.mul continuous_id).mul continuous_const)).mul
      hcont).intervalIntegrable (-1) 1
  have hint_re_c : IntervalIntegrable
      (fun t : ℝ ↦ ((Real.cos (2 * π * t * ξ) * oneDJacobiOddFun m s t : ℝ) : ℂ)) volume (-1) 1 :=
    (Complex.continuous_ofReal.comp
      ((Real.continuous_cos.comp ((continuous_const.mul continuous_id).mul continuous_const)).mul
        hcont)).intervalIntegrable (-1) 1
  have hint_im_c : IntervalIntegrable
      (fun t : ℝ ↦ -Complex.I * ((Real.sin (2 * π * t * ξ) * oneDJacobiOddFun m s t : ℝ) : ℂ))
      volume (-1) 1 :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      ((Real.continuous_sin.comp ((continuous_const.mul continuous_id).mul continuous_const)).mul
        hcont))).intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_congr (fun t _ ↦ hsplit t),
    intervalIntegral.integral_add hint_re_c hint_im_c]
  have hre_zero : ∫ t in (-1 : ℝ)..1,
      ((Real.cos (2 * π * t * ξ) * oneDJacobiOddFun m s t : ℝ) : ℂ) = 0 := by
    rw [intervalIntegral.integral_ofReal]
    have hodd : ∫ t in (-1 : ℝ)..1, Real.cos (2 * π * t * ξ) * oneDJacobiOddFun m s t = 0 :=
      integral_neg_one_one_of_odd hint_re_real (fun t ↦ by
        rw [show 2 * π * (-t) * ξ = -(2 * π * t * ξ) by ring, Real.cos_neg, hodd_fun t]; ring)
    simp [hodd]
  rw [hre_zero, zero_add, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  have heven : ∫ t in (-1 : ℝ)..1, Real.sin (2 * π * t * ξ) * oneDJacobiOddFun m s t =
      2 * ∫ t in (0 : ℝ)..1, Real.sin (2 * π * t * ξ) * oneDJacobiOddFun m s t :=
    integral_neg_one_one_of_even hint_im_real (fun t ↦ by
      rw [show 2 * π * (-t) * ξ = -(2 * π * t * ξ) by ring, Real.sin_neg, hodd_fun t]; ring)
  rw [heven, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  let sgn : ℝ := if 0 < ξ then 1 else -1
  have hsin_sign : ∀ t : ℝ, Real.sin (2 * π * t * ξ) =
      sgn * Real.sin (2 * π * |ξ| * t) := fun t ↦ by
    dsimp only [sgn]
    rcases lt_trichotomy ξ 0 with hneg | rfl | hpos
    · rw [ite_eq_right (not_lt.mpr hneg.le), abs_of_neg hneg,
        show 2 * π * (-ξ) * t = -(2 * π * t * ξ) by ring, Real.sin_neg]; ring
    · exact absurd rfl hξ
    · rw [ite_eq_left hpos, abs_of_pos hpos, one_mul]; ring_nf
  have hrew : ∀ t ∈ Ioo (0 : ℝ) 1,
      2 * (Real.sin (2 * π * t * ξ) * oneDJacobiOddFun m s t) =
      (sgn * (π * |ξ| ^ (1 / 2 : ℝ))) * ((2 * t) *
        ((1 - t ^ 2) ^ (s / 2) * (t ^ 2) ^ ((1 / 2 : ℝ) / 2) *
          (jacobiPoly ℝ (s / 2) (1 / 2) m).eval (2 * t ^ 2 - 1) *
          Real.besselJ (1 / 2) (2 * π * |ξ| * Real.sqrt (t ^ 2)))) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have harg : 0 < 2 * π * |ξ| * t := by positivity
    have hb := Real.besselJ_one_half harg
    have hsin : Real.sin (2 * π * |ξ| * t) =
        Real.sqrt (π * (2 * π * |ξ| * t) / 2) * Real.besselJ (1 / 2) (2 * π * |ξ| * t) := by
      rw [hb, ← mul_assoc, ← Real.sqrt_mul (by positivity)]
      have h1 : π * (2 * π * |ξ| * t) / 2 * (2 / (π * (2 * π * |ξ| * t))) = 1 := by
        field_simp [Real.pi_ne_zero, hξ_pos.ne', ht0.ne']
      rw [h1, Real.sqrt_one, one_mul]
    have hsqrt_fac : 2 * Real.sqrt (π * (2 * π * |ξ| * t) / 2) * t =
        π * |ξ| ^ (1 / 2 : ℝ) * (2 * t) * (t ^ 2) ^ ((1 / 2 : ℝ) / 2) := by
      have h1 : π * (2 * π * |ξ| * t) / 2 = π ^ 2 * (|ξ| * t) := by ring
      rw [h1, Real.sqrt_mul (sq_nonneg π), Real.sqrt_sq Real.pi_pos.le,
        Real.sqrt_mul hξ_pos.le, Real.sqrt_eq_rpow |ξ|, Real.sqrt_eq_rpow t,
        ← Real.rpow_two t, ← Real.rpow_mul ht0.le]
      have ht_pow : t * t ^ (2 * ((1 / 2 : ℝ) / 2)) = t ^ (1 / 2 : ℝ) * t := by
        rw [show (2 : ℝ) * ((1 / 2 : ℝ) / 2) = 1 / 2 by ring]; ring
      calc 2 * (π * (|ξ| ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ))) * t
          = π * |ξ| ^ (1 / 2 : ℝ) * (2 * (t ^ (1 / 2 : ℝ) * t)) := by ring
        _ = π * |ξ| ^ (1 / 2 : ℝ) * (2 * (t * t ^ (2 * ((1 / 2 : ℝ) / 2)))) := by rw [ht_pow]
        _ = _ := by ring
    rw [Real.sqrt_sq ht0.le, hsin_sign t, hsin,
      oneDJacobiOddFun_apply_of_abs_lt (by rw [abs_of_pos ht0]; exact ht.2)]
    calc 2 * (sgn * (Real.sqrt (π * (2 * π * |ξ| * t) / 2) *
            Real.besselJ (1 / 2) (2 * π * |ξ| * t)) *
          ((1 - t ^ 2) ^ (s / 2) * t *
            (jacobiPoly ℝ (s / 2) (1 / 2) m).eval (2 * t ^ 2 - 1)))
        = sgn * ((2 * Real.sqrt (π * (2 * π * |ξ| * t) / 2) * t) *
            ((1 - t ^ 2) ^ (s / 2) *
              (jacobiPoly ℝ (s / 2) (1 / 2) m).eval (2 * t ^ 2 - 1) *
              Real.besselJ (1 / 2) (2 * π * |ξ| * t))) := by ring
      _ = _ := by rw [hsqrt_fac]; ring
  have hsonine := integral_one_sub_rpow_mul_jacobiPoly_mul_besselJ
    (α := s / 2) (β := 1 / 2) (by linarith) (by norm_num) m (by positivity : 0 < 2 * π * |ξ|)
  have hsq : ∫ r in Ioo (0 : ℝ) 1, (2 * r) *
      ((1 - r ^ 2) ^ (s / 2) * (r ^ 2) ^ ((1 / 2 : ℝ) / 2) *
        (jacobiPoly ℝ (s / 2) (1 / 2) m).eval (2 * r ^ 2 - 1) *
        Real.besselJ (1 / 2) (2 * π * |ξ| * Real.sqrt (r ^ 2))) =
      ∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ (s / 2) * u ^ ((1 / 2 : ℝ) / 2) *
        (jacobiPoly ℝ (s / 2) (1 / 2) m).eval (2 * u - 1) *
        Real.besselJ (1 / 2) (2 * π * |ξ| * Real.sqrt u) := by
    simpa [smul_eq_mul] using setIntegral_Ioo_sq (f := fun u : ℝ ↦
      (1 - u) ^ (s / 2) * u ^ ((1 / 2 : ℝ) / 2) *
        (jacobiPoly ℝ (s / 2) (1 / 2) m).eval (2 * u - 1) *
        Real.besselJ (1 / 2) (2 * π * |ξ| * Real.sqrt u))
  have hreal_eq : 2 * ∫ t in Ioo (0 : ℝ) 1, Real.sin (2 * π * t * ξ) * oneDJacobiOddFun m s t =
      sgn * ((-1 : ℝ) ^ m * (Real.Gamma (s / 2 + m + 1) / (m ! : ℝ)) *
        π ^ (-s / 2) * |ξ| ^ (-((1 + s) / 2)) *
        Real.besselJ ((1 + s) / 2 + 2 * m + 1) (2 * π * |ξ|)) := by
    rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Ioo hrew,
      integral_const_mul, hsq, hsonine]
    have h2pi_pow : (2 * π * |ξ| / 2) ^ (-(s / 2 + 1)) =
        π ^ (-(s / 2 + 1)) * |ξ| ^ (-(s / 2 + 1)) := by
      rw [show 2 * π * |ξ| / 2 = π * |ξ| by ring, Real.mul_rpow Real.pi_pos.le hξ_pos.le]
    have hpi_comb : π * π ^ (-(s / 2 + 1)) = π ^ (-s / 2) := by
      calc π * π ^ (-(s / 2 + 1))
          = π ^ (1 : ℝ) * π ^ (-(s / 2 + 1)) := by rw [Real.rpow_one]
        _ = π ^ ((1 : ℝ) + -(s / 2 + 1)) := (Real.rpow_add Real.pi_pos _ _).symm
        _ = π ^ (-s / 2) := by congr 1; ring
    have hxi_comb : |ξ| ^ (1 / 2 : ℝ) * |ξ| ^ (-(s / 2 + 1)) = |ξ| ^ (-((1 + s) / 2)) := by
      rw [← Real.rpow_add hξ_pos]; congr 1; ring
    have hord : s / 2 + 1 / 2 + 2 * (m : ℝ) + 1 = (1 + s) / 2 + 2 * (m : ℝ) + 1 := by ring
    rw [h2pi_pow, hord]
    calc sgn * (π * |ξ| ^ (1 / 2 : ℝ)) *
          ((-1 : ℝ) ^ m * (Real.Gamma (s / 2 + m + 1) / (m ! : ℝ)) *
            (π ^ (-(s / 2 + 1)) * |ξ| ^ (-(s / 2 + 1))) *
            Real.besselJ ((1 + s) / 2 + 2 * m + 1) (2 * π * |ξ|))
        = sgn * ((-1 : ℝ) ^ m * (Real.Gamma (s / 2 + m + 1) / (m ! : ℝ)) *
            (π * π ^ (-(s / 2 + 1))) * (|ξ| ^ (1 / 2 : ℝ) * |ξ| ^ (-(s / 2 + 1))) *
            Real.besselJ ((1 + s) / 2 + 2 * m + 1) (2 * π * |ξ|)) := by ring
      _ = _ := by rw [hpi_comb, hxi_comb]
  rw [hreal_eq, Complex.ofReal_mul]
  dsimp only [sgn]; ring

end FourierTransforms

/-! ### 2. Weber–Schafheitlin Plancherel Orthogonality via `hankelTransform1D` -/

section WeberSchafheitlin

/-- **Weber–Schafheitlin orthogonality integral**: for every `ν > 0` and `m, q : ℕ`,
`ξ ↦ J_{ν + 2m}(ξ) * J_{ν + 2q}(ξ) / ξ` is integrable on `Ioi 0`, and
`∫ ξ in Ioi 0, J_{ν + 2m}(ξ) * J_{ν + 2q}(ξ) / ξ = if m = q then (2 * (ν + 2 * m))⁻¹ else 0`. -/
theorem integral_besselJ_mul_div_self {ν : ℝ} (hν : 0 < ν) (m q : ℕ) :
    IntegrableOn (fun ξ : ℝ ↦ Real.besselJ (ν + 2 * m) ξ * Real.besselJ (ν + 2 * q) ξ / ξ)
      (Ioi 0) volume ∧
    ∫ ξ in Ioi (0 : ℝ), Real.besselJ (ν + 2 * m) ξ * Real.besselJ (ν + 2 * q) ξ / ξ =
      if m = q then (2 * (ν + 2 * (m : ℝ)))⁻¹ else 0 := by
  set α₀ : ℝ := 2 * ν - 1
  have hα₀ : -1 < α₀ := by dsimp [α₀]; linarith
  let g_raw : ℕ → ℝ → ℝ := fun k r ↦
    if r < 1 then (jacobiPoly ℝ 0 (ν - 1) k).eval (2 * r ^ 2 - 1) else 0
  let f : ℕ → PosHalfLine → ℂ := fun k r ↦ (g_raw k r.val : ℂ)
  have hf_meas : ∀ k : ℕ, Measurable (f k) := fun k ↦
    Complex.continuous_ofReal.measurable.comp
      ((Measurable.ite (measurableSet_Iio (a := (1 : ℝ)))
        ((jacobiPoly ℝ 0 (ν - 1) k).continuous.measurable.comp
          ((measurable_const.mul (measurable_id.pow_const 2)).sub measurable_const))
        measurable_const).comp measurable_subtype_coe)
  have hf_supp_meas : besselMeasure1DSub α₀ {r : PosHalfLine | r.val < 1} < ⊤ := by
    have hset : Subtype.val '' {r : PosHalfLine | r.val < 1} = Ioo (0 : ℝ) 1 := by
      ext x; simp only [mem_image, mem_ofPred_eq, mem_Ioo, Subtype.exists]
      exact ⟨by rintro ⟨y, hy0, hy1, rfl⟩; exact ⟨hy0, hy1⟩,
        by rintro ⟨hx0, hx1⟩; exact ⟨x, hx0, hx1, rfl⟩⟩
    have hm : MeasurableSet {r : PosHalfLine | r.val < 1} :=
      measurableSet_lt measurable_subtype_coe measurable_const
    rw [besselMeasure1DSub_apply α₀ hm, hset, besselMeasure1D_Ioo hα₀ le_rfl zero_le_one]
    exact ENNReal.ofReal_lt_top
  have hf_bound : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ r : PosHalfLine, ‖f k r‖ ≤ M ∧
      (1 ≤ r.val → f k r = 0) := by
    intro k
    have hcont_poly : Continuous (fun r : ℝ ↦
        (jacobiPoly ℝ 0 (ν - 1) k).eval (2 * r ^ 2 - 1)) :=
      (jacobiPoly ℝ 0 (ν - 1) k).continuous.comp (by fun_prop)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_poly.continuousOn
    refine ⟨max M 0, le_max_right M 0, fun r ↦ ⟨?_, fun hr ↦ by simp [f, g_raw, not_lt.mpr hr]⟩⟩
    dsimp only [f, g_raw]
    split_ifs with hr
    · have hnr : ‖(((jacobiPoly ℝ 0 (ν - 1) k).eval (2 * r.val ^ 2 - 1) : ℝ) : ℂ)‖ ≤ M := by
        simpa [Real.norm_eq_abs] using hM r.val ⟨(Set.mem_Ioi.mp r.prop).le, hr.le⟩
      exact hnr.trans (le_max_left _ _)
    · simp
  have hf_mem : ∀ k : ℕ, MemLp (f k) 2 (besselMeasure1DSub α₀) := fun k ↦ by
    have hmeas_ae : AEStronglyMeasurable (f k) (besselMeasure1DSub α₀) :=
      (hf_meas k).aestronglyMeasurable
    obtain ⟨M, hM0, hM⟩ := hf_bound k
    have hnorm_lt : MeasureTheory.eLpNorm (f k) 2 (besselMeasure1DSub α₀) < ⊤ := by
      rw [MeasureTheory.eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero
        ENNReal.ofNat_ne_top]
      · have hle : (∫⁻ r : PosHalfLine, ‖f k r‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(besselMeasure1DSub α₀)) ≤
            ∫⁻ r : PosHalfLine, ({r : PosHalfLine | r.val < 1}).indicator
              (fun _ ↦ (ENNReal.ofReal M) ^ (2 : ℝ≥0∞).toReal) r ∂(besselMeasure1DSub α₀) := by
          refine lintegral_mono fun r ↦ ?_
          by_cases hr : r.val < 1
          · rw [indicator_of_mem hr, ENNReal.toReal_ofNat]
            have hnr : ‖f k r‖ₑ ≤ ENNReal.ofReal M := by
              rw [← ofReal_norm (f k r)]
              exact ENNReal.ofReal_le_ofReal (hM r).1
            exact ENNReal.rpow_le_rpow hnr (by positivity)
          · rw [indicator_of_notMem hr, (hM r).2 (not_lt.mp hr), eNorm_zero, ENNReal.toReal_ofNat,
              ENNReal.zero_rpow_of_pos two_pos]
        refine hle.trans_lt ?_
        rw [lintegral_indicator (measurableSet_lt measurable_subtype_coe measurable_const),
          setLIntegral_const]
        exact ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top) hf_supp_meas
      · exact hmeas_ae
    exact hnorm_lt
  have hf_int1 : ∀ k : ℕ, Integrable (f k) (besselMeasure1DSub α₀) := fun k ↦ by
    obtain ⟨M, hM0, hM⟩ := hf_bound k
    refine ⟨(hf_meas k).aestronglyMeasurable, ?_⟩
    have hle : (∫⁻ r : PosHalfLine, ‖f k r‖ₑ ∂(besselMeasure1DSub α₀)) ≤
        ∫⁻ r : PosHalfLine, ({r : PosHalfLine | r.val < 1}).indicator
          (fun _ ↦ ENNReal.ofReal M) r ∂(besselMeasure1DSub α₀) := by
      refine lintegral_mono fun r ↦ ?_
      by_cases hr : r.val < 1
      · rw [indicator_of_mem hr, ← ofReal_norm (f k r)]
        exact ENNReal.ofReal_le_ofReal (hM r).1
      · rw [indicator_of_notMem hr, (hM r).2 (not_lt.mp hr), eNorm_zero]
    refine hle.trans_lt ?_
    rw [lintegral_indicator (measurableSet_lt measurable_subtype_coe measurable_const),
      setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_supp_meas
  let F : ℕ → Lp ℂ 2 (besselMeasure1DSub α₀) := fun k ↦ (hf_mem k).toLp (f k)
  have hF_eval : ∀ k : ℕ,
      ⇑(hankelTransform1D α₀ hα₀ (F k)) =ᵐ[besselMeasure1DSub α₀]
        fun ξ : PosHalfLine ↦
          (((-1 : ℝ) ^ k * ξ.val ^ (-ν) * Real.besselJ (ν + 2 * k) ξ.val : ℝ) : ℂ) := by
    intro k
    have hf1 : Integrable (F k : PosHalfLine → ℂ) (besselMeasure1DSub α₀) :=
      (hf_int1 k).congr (hf_mem k).coeFn_toLp.symm
    have hsupp : ∀ᵐ x : PosHalfLine ∂(besselMeasure1DSub α₀), (1 : ℝ) < x.val → F k x = 0 := by
      filter_upwards [(hf_mem k).coeFn_toLp] with x hx h1
      rw [hx, ((hf_bound k).choose_spec.2 x).2 h1.le]
    have htr := hankelTransform1D_eq_hankelIntegral1D_of_boundedSupport hα₀ (F k) hf1 hsupp
    filter_upwards [htr] with ξ hξ
    rw [hξ]
    have hξ0 : 0 < ξ.val := Set.mem_Ioi.mp ξ.prop
    have h1 : hankelIntegral1D α₀ (fun x ↦ if hx : 0 < x then (F k) ⟨x, hx⟩ else 0) ξ.val =
        ∫ x : PosHalfLine, (F k) x * (hankelKernel1D α₀ (x.val * ξ.val) : ℂ)
          ∂(besselMeasure1DSub α₀) := by
      rw [hankelIntegral1D_def]
      have hcon : ∫ x : PosHalfLine, (F k) x * (hankelKernel1D α₀ (x.val * ξ.val) : ℂ)
          ∂(besselMeasure1DSub α₀) =
          ∫ x in Ioi (0 : ℝ), (x ^ α₀) • ((if hx : 0 < x then (F k) ⟨x, hx⟩ else 0) *
            (hankelKernel1D α₀ (x * ξ.val) : ℂ)) := by
        rw [← integral_besselMeasure1DSub_eq_setIntegral α₀
          (fun x ↦ (if hx : 0 < x then (F k) ⟨x, hx⟩ else 0) *
            (hankelKernel1D α₀ (x * ξ.val) : ℂ))]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp [Set.mem_Ioi.mp x.prop]
      rw [hcon]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [Complex.real_smul]; ring
    have h2 : ∫ x : PosHalfLine, (F k) x * (hankelKernel1D α₀ (x.val * ξ.val) : ℂ)
          ∂(besselMeasure1DSub α₀) =
        ∫ x : PosHalfLine, f k x * (hankelKernel1D α₀ (x.val * ξ.val) : ℂ)
          ∂(besselMeasure1DSub α₀) := by
      refine integral_congr_ae ?_
      filter_upwards [(hf_mem k).coeFn_toLp] with x hx
      rw [hx]
    have h3 : ∫ x : PosHalfLine, f k x * (hankelKernel1D α₀ (x.val * ξ.val) : ℂ)
          ∂(besselMeasure1DSub α₀) =
        ∫ x in Ioi (0 : ℝ), (x ^ α₀) • ((g_raw k x : ℂ) * (hankelKernel1D α₀ (x * ξ.val) : ℂ)) := by
      rw [← integral_besselMeasure1DSub_eq_setIntegral α₀
        (fun x ↦ (g_raw k x : ℂ) * (hankelKernel1D α₀ (x * ξ.val) : ℂ))]
    rw [h1, h2, h3]
    have h4 : ∫ x in Ioi (0 : ℝ), (x ^ α₀) • ((g_raw k x : ℂ) *
          (hankelKernel1D α₀ (x * ξ.val) : ℂ)) =
        ((∫ x in Ioo (0 : ℝ) 1,
          (jacobiPoly ℝ 0 (ν - 1) k).eval (2 * x ^ 2 - 1) *
            (x * ξ.val) ^ (-(α₀ - 1) / 2) * Real.besselJ ((α₀ - 1) / 2) (x * ξ.val) *
            x ^ α₀ : ℝ) : ℂ) := by
      have hsub : ∫ x in Ioi (0 : ℝ), (x ^ α₀) • ((g_raw k x : ℂ) *
            (hankelKernel1D α₀ (x * ξ.val) : ℂ)) =
          ∫ x in Ioo (0 : ℝ) 1, (x ^ α₀) • ((g_raw k x : ℂ) *
            (hankelKernel1D α₀ (x * ξ.val) : ℂ)) := by
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
          Ioo_subset_Ioi_self fun x hx ↦ ?_
        have h1x : 1 ≤ x := by by_contra hlt; exact hx.2 ⟨hx.1, not_le.mp hlt⟩
        simp [g_raw, not_lt.mpr h1x]
      rw [hsub]
      have hfun : (fun x : ℝ ↦ (x ^ α₀) • ((g_raw k x : ℂ) *
            (hankelKernel1D α₀ (x * ξ.val) : ℂ))) =
          fun x : ℝ ↦ ((g_raw k x * hankelKernel1D α₀ (x * ξ.val) * x ^ α₀ : ℝ) : ℂ) := by
        ext x; rw [Complex.real_smul]; push_cast; ring
      have hofreal : ∫ x in Ioo (0 : ℝ) 1,
            ((g_raw k x * hankelKernel1D α₀ (x * ξ.val) * x ^ α₀ : ℝ) : ℂ) =
          ((∫ x in Ioo (0 : ℝ) 1,
            g_raw k x * hankelKernel1D α₀ (x * ξ.val) * x ^ α₀ : ℝ) : ℂ) :=
        integral_ofReal (μ := volume.restrict (Ioo (0 : ℝ) 1))
      rw [hfun, hofreal]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hx0 : 0 < x := hx.1
      have hne : x * ξ.val ≠ 0 := (mul_pos hx0 hξ0).ne'
      dsimp only [g_raw]
      rw [ite_eq_left hx.2, hankelKernel1D_of_ne_zero α₀ hne]
      ring
    rw [h4]
    congr 1
    have hcov : ∫ x in Ioo (0 : ℝ) 1,
          (jacobiPoly ℝ 0 (ν - 1) k).eval (2 * x ^ 2 - 1) *
            (x * ξ.val) ^ (-(α₀ - 1) / 2) * Real.besselJ ((α₀ - 1) / 2) (x * ξ.val) * x ^ α₀ =
        (2⁻¹ * ξ.val ^ (-(ν - 1))) * ∫ u in Ioo (0 : ℝ) 1,
          (1 - u) ^ (0 : ℝ) * u ^ ((ν - 1) / 2) *
            (jacobiPoly ℝ 0 (ν - 1) k).eval (2 * u - 1) *
            Real.besselJ (ν - 1) (ξ.val * Real.sqrt u) := by
      have hrew : ∀ x ∈ Ioo (0 : ℝ) 1,
          (jacobiPoly ℝ 0 (ν - 1) k).eval (2 * x ^ 2 - 1) *
            (x * ξ.val) ^ (-(α₀ - 1) / 2) * Real.besselJ ((α₀ - 1) / 2) (x * ξ.val) * x ^ α₀ =
          (2⁻¹ * ξ.val ^ (-(ν - 1))) * ((2 * x) *
            ((1 - x ^ 2) ^ (0 : ℝ) * (x ^ 2) ^ ((ν - 1) / 2) *
              (jacobiPoly ℝ 0 (ν - 1) k).eval (2 * x ^ 2 - 1) *
              Real.besselJ (ν - 1) (ξ.val * Real.sqrt (x ^ 2)))) := by
        intro x hx
        have hx0 : 0 < x := hx.1
        rw [Real.sqrt_sq hx0.le, Real.rpow_zero, one_mul,
          show (α₀ - 1) / 2 = ν - 1 by dsimp [α₀]; ring,
          show -(α₀ - 1) / 2 = -(ν - 1) by dsimp [α₀]; ring,
          Real.mul_rpow hx0.le hξ0.le]
        have hx2 : (x ^ 2) ^ ((ν - 1) / 2) = x ^ (2 * ((ν - 1) / 2)) := by
          rw [← Real.rpow_two x, ← Real.rpow_mul hx0.le]
        have hxpow : x ^ (-(ν - 1)) * x ^ α₀ = x * x ^ (2 * ((ν - 1) / 2)) := by
          rw [← Real.rpow_add hx0]
          calc x ^ (-(ν - 1) + α₀)
              = x ^ ((1 : ℝ) + 2 * ((ν - 1) / 2)) := by congr 1; dsimp [α₀]; ring
            _ = x ^ (1 : ℝ) * x ^ (2 * ((ν - 1) / 2)) := Real.rpow_add hx0 _ _
            _ = x * x ^ (2 * ((ν - 1) / 2)) := by rw [Real.rpow_one]
        rw [hx2, mul_comm x ξ.val]
        calc (jacobiPoly ℝ 0 (ν - 1) k).eval (2 * x ^ 2 - 1) *
              (x ^ (-(ν - 1)) * ξ.val ^ (-(ν - 1))) *
              Real.besselJ (ν - 1) (ξ.val * x) * x ^ α₀
            = ξ.val ^ (-(ν - 1)) * (x ^ (-(ν - 1)) * x ^ α₀) *
                (jacobiPoly ℝ 0 (ν - 1) k).eval (2 * x ^ 2 - 1) *
                Real.besselJ (ν - 1) (ξ.val * x) := by ring
          _ = ξ.val ^ (-(ν - 1)) * (x * x ^ (2 * ((ν - 1) / 2))) *
                (jacobiPoly ℝ 0 (ν - 1) k).eval (2 * x ^ 2 - 1) *
                Real.besselJ (ν - 1) (ξ.val * x) := by rw [hxpow]
          _ = _ := by ring
      rw [setIntegral_congr_fun measurableSet_Ioo hrew, integral_const_mul]
      congr 1
      simpa only [smul_eq_mul] using setIntegral_Ioo_sq (f := fun u : ℝ ↦
        (1 - u) ^ (0 : ℝ) * u ^ ((ν - 1) / 2) *
          (jacobiPoly ℝ 0 (ν - 1) k).eval (2 * u - 1) *
          Real.besselJ (ν - 1) (ξ.val * Real.sqrt u))
    rw [hcov]
    have hson := integral_one_sub_rpow_mul_jacobiPoly_mul_besselJ
      (α := 0) (β := ν - 1) (by norm_num) (by linarith) k hξ0
    rw [hson]
    have hgam : Real.Gamma (0 + (k : ℝ) + 1) = (k ! : ℝ) := by
      rw [zero_add, Real.Gamma_nat_eq_factorial]
    have hord : 0 + (ν - 1) + 2 * (k : ℝ) + 1 = ν + 2 * k := by ring
    have hxi_pow : ξ.val ^ (-(ν - 1)) * (ξ.val / 2) ^ (-(0 + 1 : ℝ)) = 2 * ξ.val ^ (-ν) := by
      rw [show -(0 + 1 : ℝ) = -1 by ring, Real.rpow_neg_one, inv_div, div_eq_mul_inv,
        ← mul_assoc, mul_comm (ξ.val ^ (-(ν - 1))) 2, mul_assoc,
        ← Real.rpow_neg_one ξ.val, ← Real.rpow_add hξ0]
      congr 2; ring
    have hfac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [hgam, hord, div_self hfac_ne, mul_one]
    calc 2⁻¹ * ξ.val ^ (-(ν - 1)) * ((-1 : ℝ) ^ k * (ξ.val / 2) ^ (-(0 + 1 : ℝ)) *
          Real.besselJ (ν + 2 * k) ξ.val)
        = 2⁻¹ * (-1 : ℝ) ^ k * (ξ.val ^ (-(ν - 1)) * (ξ.val / 2) ^ (-(0 + 1 : ℝ))) *
            Real.besselJ (ν + 2 * k) ξ.val := by ring
      _ = 2⁻¹ * (-1 : ℝ) ^ k * (2 * ξ.val ^ (-ν)) * Real.besselJ (ν + 2 * k) ξ.val := by
          rw [hxi_pow]
      _ = _ := by ring
  have hint_sub : Integrable (fun ξ : PosHalfLine ↦
      Real.besselJ (ν + 2 * m) ξ.val * Real.besselJ (ν + 2 * q) ξ.val * ξ.val ^ (-2 * ν))
      (besselMeasure1DSub α₀) := by
    have hL2 := L2.integrable_inner (𝕜 := ℂ)
      (hankelTransform1D α₀ hα₀ (F m)) (hankelTransform1D α₀ hα₀ (F q))
    have hL2_congr : Integrable (fun ξ : PosHalfLine ↦
        (((-1 : ℝ) ^ (m + q) * Real.besselJ (ν + 2 * m) ξ.val * Real.besselJ (ν + 2 * q) ξ.val *
          ξ.val ^ (-2 * ν) : ℝ) : ℂ)) (besselMeasure1DSub α₀) := by
      refine hL2.congr ?_
      filter_upwards [hF_eval m, hF_eval q] with ξ hm hq
      have hξ0 : 0 < ξ.val := Set.mem_Ioi.mp ξ.prop
      rw [hm, hq, RCLike.inner_apply, Complex.conj_ofReal]
      have hpow1 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ q = (-1 : ℝ) ^ (m + q) := (pow_add (-1) m q).symm
      have hpow2 : ξ.val ^ (-ν) * ξ.val ^ (-ν) = ξ.val ^ (-2 * ν) := by
        rw [← Real.rpow_add hξ0]; congr 1; ring
      push_cast
      calc (-1 : ℂ) ^ q * ((ξ.val ^ (-ν) : ℝ) : ℂ) * (Real.besselJ (ν + 2 * q) ξ.val : ℂ) *
            ((-1 : ℂ) ^ m * ((ξ.val ^ (-ν) : ℝ) : ℂ) * (Real.besselJ (ν + 2 * m) ξ.val : ℂ))
          = (((-1 : ℝ) ^ m * (-1 : ℝ) ^ q : ℝ) : ℂ) *
              (Real.besselJ (ν + 2 * m) ξ.val : ℂ) * (Real.besselJ (ν + 2 * q) ξ.val : ℂ) *
              ((ξ.val ^ (-ν) * ξ.val ^ (-ν) : ℝ) : ℂ) := by push_cast; ring
        _ = _ := by rw [hpow1, hpow2]; push_cast; ring
    have hreal_int : Integrable (fun ξ : PosHalfLine ↦
        (-1 : ℝ) ^ (m + q) * Real.besselJ (ν + 2 * m) ξ.val *
          Real.besselJ (ν + 2 * q) ξ.val * ξ.val ^ (-2 * ν)) (besselMeasure1DSub α₀) := by
      simpa [Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.ofReal_re] using
        Complex.reCLM.integrable_comp hL2_congr
    have hneg := hreal_int.const_mul ((-1 : ℝ) ^ (m + q))
    refine hneg.congr (.of_forall fun ξ ↦ ?_)
    have hsq : (-1 : ℝ) ^ (m + q) * (-1 : ℝ) ^ (m + q) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc (-1 : ℝ) ^ (m + q) * ((-1 : ℝ) ^ (m + q) * Real.besselJ (ν + 2 * m) ξ.val *
          Real.besselJ (ν + 2 * q) ξ.val * ξ.val ^ (-2 * ν))
        = ((-1 : ℝ) ^ (m + q) * (-1 : ℝ) ^ (m + q)) *
            (Real.besselJ (ν + 2 * m) ξ.val * Real.besselJ (ν + 2 * q) ξ.val *
              ξ.val ^ (-2 * ν)) := by ring
      _ = _ := by rw [hsq, one_mul]
  have hint_vol : IntegrableOn
      (fun ξ : ℝ ↦ Real.besselJ (ν + 2 * m) ξ * Real.besselJ (ν + 2 * q) ξ / ξ)
      (Ioi 0) volume := by
    have hfin : (∫⁻ ξ in Ioi (0 : ℝ),
        ‖Real.besselJ (ν + 2 * m) ξ * Real.besselJ (ν + 2 * q) ξ / ξ‖ₑ) < ⊤ := by
      have hlint : (∫⁻ ξ in Ioi (0 : ℝ),
          ‖Real.besselJ (ν + 2 * m) ξ * Real.besselJ (ν + 2 * q) ξ / ξ‖ₑ) =
          ∫⁻ ξ : PosHalfLine,
            ‖Real.besselJ (ν + 2 * m) ξ.val * Real.besselJ (ν + 2 * q) ξ.val *
              ξ.val ^ (-2 * ν)‖ₑ ∂(besselMeasure1DSub α₀) := by
        rw [lintegral_besselMeasure1DSub_eq_setLIntegral α₀
          (f := fun ξ : ℝ ↦
            ‖Real.besselJ (ν + 2 * m) ξ * Real.besselJ (ν + 2 * q) ξ * ξ ^ (-2 * ν)‖ₑ)
          (((measurable_besselJ (ν + 2 * m)).mul (measurable_besselJ (ν + 2 * q)) |>.mul
            (measurable_id.pow_const (-2 * ν))).eNorm)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ ?_
        have hξ0 : 0 < ξ := Set.mem_Ioi.mp hξ
        have hpow : ξ ^ (-2 * ν) * ξ ^ α₀ = ξ⁻¹ := by
          rw [← Real.rpow_add hξ0, show -2 * ν + α₀ = -1 by dsimp [α₀]; ring, Real.rpow_neg_one]
        rw [← Real.eNorm_eq_ofReal (Real.rpow_nonneg hξ0.le α₀), ← eNorm_mul, mul_comm (ξ ^ α₀),
          div_eq_mul_inv, ← hpow, ← mul_assoc]
      rw [hlint]
      exact hint_sub.hasFiniteIntegral
    refine ⟨?_, hfin⟩
    exact (((measurable_besselJ (ν + 2 * m)).mul (measurable_besselJ (ν + 2 * q))).div
      measurable_id).aestronglyMeasurable.restrict
  refine ⟨hint_vol, ?_⟩
  have hplan : ∫ ξ : PosHalfLine,
        ⟪hankelTransform1D α₀ hα₀ (F m) ξ, hankelTransform1D α₀ hα₀ (F q) ξ⟫_ℂ
          ∂(besselMeasure1DSub α₀) =
      ∫ r : PosHalfLine, ⟪(F m) r, (F q) r⟫_ℂ ∂(besselMeasure1DSub α₀) := by
    have hinner := (hankelTransform1D α₀ hα₀).inner_map_map (F m) (F q)
    rw [L2.inner_def, L2.inner_def] at hinner
    exact hinner
  have hlhs_plan :
      ∫ ξ : PosHalfLine, ⟪hankelTransform1D α₀ hα₀ (F m) ξ, hankelTransform1D α₀ hα₀ (F q) ξ⟫_ℂ
        ∂(besselMeasure1DSub α₀) =
      (((-1 : ℝ) ^ (m + q) * ∫ ξ in Ioi (0 : ℝ),
        Real.besselJ (ν + 2 * m) ξ * Real.besselJ (ν + 2 * q) ξ / ξ : ℝ) : ℂ) := by
    have h1 : ∫ ξ : PosHalfLine,
          ⟪hankelTransform1D α₀ hα₀ (F m) ξ, hankelTransform1D α₀ hα₀ (F q) ξ⟫_ℂ
          ∂(besselMeasure1DSub α₀) =
        ∫ ξ : PosHalfLine,
          (((-1 : ℝ) ^ (m + q) * Real.besselJ (ν + 2 * m) ξ.val *
            Real.besselJ (ν + 2 * q) ξ.val * ξ.val ^ (-2 * ν) : ℝ) : ℂ)
          ∂(besselMeasure1DSub α₀) := by
      refine integral_congr_ae ?_
      filter_upwards [hF_eval m, hF_eval q] with ξ hm hq
      have hξ0 : 0 < ξ.val := Set.mem_Ioi.mp ξ.prop
      rw [hm, hq, RCLike.inner_apply, Complex.conj_ofReal]
      have hpow1 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ q = (-1 : ℝ) ^ (m + q) := (pow_add (-1) m q).symm
      have hpow2 : ξ.val ^ (-ν) * ξ.val ^ (-ν) = ξ.val ^ (-2 * ν) := by
        rw [← Real.rpow_add hξ0]; congr 1; ring
      push_cast
      calc (-1 : ℂ) ^ q * ((ξ.val ^ (-ν) : ℝ) : ℂ) * (Real.besselJ (ν + 2 * q) ξ.val : ℂ) *
            ((-1 : ℂ) ^ m * ((ξ.val ^ (-ν) : ℝ) : ℂ) * (Real.besselJ (ν + 2 * m) ξ.val : ℂ))
          = (((-1 : ℝ) ^ m * (-1 : ℝ) ^ q : ℝ) : ℂ) *
              (Real.besselJ (ν + 2 * m) ξ.val : ℂ) * (Real.besselJ (ν + 2 * q) ξ.val : ℂ) *
              ((ξ.val ^ (-ν) * ξ.val ^ (-ν) : ℝ) : ℂ) := by push_cast; ring
        _ = _ := by rw [hpow1, hpow2]; push_cast; ring
    rw [h1, integral_besselMeasure1DSub_eq_setIntegral α₀
      (fun ξ ↦ (((-1 : ℝ) ^ (m + q) * Real.besselJ (ν + 2 * m) ξ *
        Real.besselJ (ν + 2 * q) ξ * ξ ^ (-2 * ν) : ℝ) : ℂ))]
    have hfun : (fun ξ : ℝ ↦ (ξ ^ α₀) •
          (((-1 : ℝ) ^ (m + q) * Real.besselJ (ν + 2 * m) ξ *
            Real.besselJ (ν + 2 * q) ξ * ξ ^ (-2 * ν) : ℝ) : ℂ)) =
        fun ξ : ℝ ↦ (((-1 : ℝ) ^ (m + q) *
          (Real.besselJ (ν + 2 * m) ξ * Real.besselJ (ν + 2 * q) ξ * (ξ ^ (-2 * ν) * ξ ^ α₀)) :
          ℝ) : ℂ) := by
      ext ξ; rw [Complex.real_smul]; push_cast; ring
    have hofreal1 : ∫ ξ in Ioi (0 : ℝ),
          (((-1 : ℝ) ^ (m + q) *
            (Real.besselJ (ν + 2 * m) ξ * Real.besselJ (ν + 2 * q) ξ * (ξ ^ (-2 * ν) * ξ ^ α₀)) :
            ℝ) : ℂ) =
        ((∫ ξ in Ioi (0 : ℝ),
          (-1 : ℝ) ^ (m + q) *
            (Real.besselJ (ν + 2 * m) ξ * Real.besselJ (ν + 2 * q) ξ * (ξ ^ (-2 * ν) * ξ ^ α₀)) :
          ℝ) : ℂ) := integral_ofReal (μ := volume.restrict (Ioi (0 : ℝ)))
    rw [hfun, hofreal1]
    congr 1
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ ?_
    have hξ0 : 0 < ξ := Set.mem_Ioi.mp hξ
    have hpow : ξ ^ (-2 * ν) * ξ ^ α₀ = ξ⁻¹ := by
      rw [← Real.rpow_add hξ0, show -2 * ν + α₀ = -1 by dsimp [α₀]; ring, Real.rpow_neg_one]
    rw [hpow, div_eq_mul_inv]
  have hrhs_plan :
      ∫ r : PosHalfLine, ⟪(F m) r, (F q) r⟫_ℂ ∂(besselMeasure1DSub α₀) =
      (((if m = q then (2 * (ν + 2 * (m : ℝ)))⁻¹ else 0 : ℝ) : ℝ) : ℂ) := by
    have h1 : ∫ r : PosHalfLine, ⟪(F m) r, (F q) r⟫_ℂ ∂(besselMeasure1DSub α₀) =
        ∫ r : PosHalfLine, ((g_raw m r.val * g_raw q r.val : ℝ) : ℂ) ∂(besselMeasure1DSub α₀) := by
      refine integral_congr_ae ?_
      filter_upwards [(hf_mem m).coeFn_toLp, (hf_mem q).coeFn_toLp] with r hm hq
      rw [hm, hq, RCLike.inner_apply, Complex.conj_ofReal]
      dsimp only [f]; push_cast; ring
    rw [h1, integral_besselMeasure1DSub_eq_setIntegral α₀
      (fun r ↦ ((g_raw m r * g_raw q r : ℝ) : ℂ))]
    have hfun : (fun r : ℝ ↦ (r ^ α₀) • ((g_raw m r * g_raw q r : ℝ) : ℂ)) =
        fun r : ℝ ↦ ((g_raw m r * g_raw q r * r ^ α₀ : ℝ) : ℂ) := by
      ext r; rw [Complex.real_smul]; push_cast; ring
    have hofreal2 : ∫ r in Ioi (0 : ℝ), ((g_raw m r * g_raw q r * r ^ α₀ : ℝ) : ℂ) =
        ((∫ r in Ioi (0 : ℝ), g_raw m r * g_raw q r * r ^ α₀ : ℝ) : ℂ) :=
      integral_ofReal (μ := volume.restrict (Ioi (0 : ℝ)))
    rw [hfun, hofreal2]
    congr 1
    have hsupp : ∫ r in Ioi (0 : ℝ), g_raw m r * g_raw q r * r ^ α₀ =
        ∫ r in Ioo (0 : ℝ) 1, g_raw m r * g_raw q r * r ^ α₀ := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        Ioo_subset_Ioi_self fun r hr ↦ ?_
      have h1r : 1 ≤ r := by by_contra hlt; exact hr.2 ⟨hr.1, not_le.mp hlt⟩
      simp [g_raw, not_lt.mpr h1r]
    rw [hsupp]
    have hcov : ∫ r in Ioo (0 : ℝ) 1, g_raw m r * g_raw q r * r ^ α₀ =
        (2 : ℝ) ^ (-ν - 1) * ∫ t in (-1 : ℝ)..1, (1 - t) ^ (0 : ℝ) * (1 + t) ^ (ν - 1) *
          (jacobiPoly ℝ 0 (ν - 1) m).eval t * (jacobiPoly ℝ 0 (ν - 1) q).eval t := by
      have hrew : ∀ r ∈ Ioo (0 : ℝ) 1,
          g_raw m r * g_raw q r * r ^ α₀ =
          (2 : ℝ) ^ (-ν - 1) *
            (((1 - (2 * r ^ 2 - 1)) ^ (0 : ℝ) * (1 + (2 * r ^ 2 - 1)) ^ (ν - 1) *
              (jacobiPoly ℝ 0 (ν - 1) m).eval (2 * r ^ 2 - 1) *
              (jacobiPoly ℝ 0 (ν - 1) q).eval (2 * r ^ 2 - 1)) * (4 * r)) := by
        intro r hr
        have hr0 : 0 < r := hr.1
        dsimp only [g_raw]
        rw [ite_eq_left hr.2, ite_eq_left hr.2, Real.rpow_zero, one_mul,
          show 1 + (2 * r ^ 2 - 1) = 2 * r ^ 2 by ring,
          Real.mul_rpow two_pos.le (sq_nonneg r)]
        have hr2 : (r ^ 2) ^ (ν - 1) = r ^ (2 * (ν - 1)) := by
          rw [← Real.rpow_two r, ← Real.rpow_mul hr0.le]
        have h2pow : (2 : ℝ) ^ (-ν - 1) * (2 : ℝ) ^ (ν - 1) * 4 = 1 := by
          have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
          rw [h4, mul_assoc, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          rw [show -ν - 1 + (ν - 1 + 2) = 0 by ring, Real.rpow_zero]
        have hrpow : r ^ (2 * (ν - 1)) * r = r ^ α₀ := by
          calc r ^ (2 * (ν - 1)) * r
              = r ^ (2 * (ν - 1)) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = r ^ (2 * (ν - 1) + (1 : ℝ)) := (Real.rpow_add hr0 _ _).symm
            _ = r ^ α₀ := by congr 1; dsimp [α₀]; ring
        rw [hr2]
        calc (jacobiPoly ℝ 0 (ν - 1) m).eval (2 * r ^ 2 - 1) *
              (jacobiPoly ℝ 0 (ν - 1) q).eval (2 * r ^ 2 - 1) * r ^ α₀
            = 1 * ((r ^ (2 * (ν - 1)) * r) *
                ((jacobiPoly ℝ 0 (ν - 1) m).eval (2 * r ^ 2 - 1) *
                  (jacobiPoly ℝ 0 (ν - 1) q).eval (2 * r ^ 2 - 1))) := by
              rw [one_mul, hrpow]; ring
          _ = ((2 : ℝ) ^ (-ν - 1) * (2 : ℝ) ^ (ν - 1) * 4) *
                ((r ^ (2 * (ν - 1)) * r) *
                  ((jacobiPoly ℝ 0 (ν - 1) m).eval (2 * r ^ 2 - 1) *
                    (jacobiPoly ℝ 0 (ν - 1) q).eval (2 * r ^ 2 - 1))) := by rw [h2pow]
          _ = _ := by ring
      rw [setIntegral_congr_fun measurableSet_Ioo hrew, integral_const_mul,
        setIntegral_Ioo_two_mul_sq_sub_one (f := fun t : ℝ ↦
          (1 - t) ^ (0 : ℝ) * (1 + t) ^ (ν - 1) *
            (jacobiPoly ℝ 0 (ν - 1) m).eval t * (jacobiPoly ℝ 0 (ν - 1) q).eval t),
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        integral_Ioc_eq_integral_Ioo]
    rw [hcov]
    split_ifs with hmq
    · subst hmq
      have heq1 : (fun t : ℝ ↦ (1 - t) ^ (0 : ℝ) * (1 + t) ^ (ν - 1) *
          (jacobiPoly ℝ 0 (ν - 1) m).eval t * (jacobiPoly ℝ 0 (ν - 1) m).eval t) =
          fun t : ℝ ↦ (1 - t) ^ (0 : ℝ) * (1 + t) ^ (ν - 1) *
            ((jacobiPoly ℝ 0 (ν - 1) m).eval t) ^ 2 := by ext t; ring
      rw [heq1, integral_jacobiPoly_sq (α := 0) (β := ν - 1) (by norm_num) (by linarith) m
        (Or.inr (by linarith))]
      have hΓ1 : Real.Gamma ((m : ℝ) + 0 + 1) = (m ! : ℝ) := by
        rw [add_zero, Real.Gamma_nat_eq_factorial]
      have hΓ2_ne : Real.Gamma ((m : ℝ) + (ν - 1) + 1) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).ne'
      have hfac_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have h2pow : (2 : ℝ) ^ (-ν - 1) * (2 : ℝ) ^ (0 + (ν - 1) + 1) = 2⁻¹ := by
        rw [← Real.rpow_add two_pos, show -ν - 1 + (0 + (ν - 1) + 1) = -1 by ring,
          Real.rpow_neg_one]
      rw [hΓ1, show (m : ℝ) + 0 + (ν - 1) + 1 = (m : ℝ) + (ν - 1) + 1 by ring,
        show 2 * (m : ℝ) + 0 + (ν - 1) + 1 = ν + 2 * m by ring]
      calc (2 : ℝ) ^ (-ν - 1) * ((2 : ℝ) ^ (0 + (ν - 1) + 1) / (ν + 2 * m) *
            ((m ! : ℝ) * Real.Gamma ((m : ℝ) + (ν - 1) + 1) /
              (Real.Gamma ((m : ℝ) + (ν - 1) + 1) * (m ! : ℝ))))
          = ((2 : ℝ) ^ (-ν - 1) * (2 : ℝ) ^ (0 + (ν - 1) + 1)) / (ν + 2 * m) * 1 := by
            field_simp [hΓ2_ne, hfac_ne]
        _ = (2 * (ν + 2 * (m : ℝ)))⁻¹ := by rw [h2pow]; field_simp
    · rw [integral_jacobiPoly_mul_eq_zero (by norm_num) (by linarith) hmq, mul_zero]
  rw [hlhs_plan, hrhs_plan] at hplan
  have hreal := congrArg Complex.re hplan
  simp only [Complex.ofReal_re] at hreal
  split_ifs at hreal ⊢ with hmq
  · subst hmq
    have hsq : (-1 : ℝ) ^ (m + m) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    rwa [hsq, one_mul] at hreal
  · have hsign : (-1 : ℝ) ^ (m + q) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (mul_eq_zero.mp hreal).resolve_left hsign

end WeberSchafheitlin

end TauCeti.RealFracSobolev
