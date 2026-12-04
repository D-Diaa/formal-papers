module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Coordinate-Space Fourier Inversion on `Fin m → ℝ`

This module proves Fourier inversion on coordinate space `Fin m → ℝ` for bounded continuous `L¹`
functions with `L¹` Fourier transform, using the multivariate Gaussian approximate identity
`G_ε(x) = ∏ j, exp (-π ε x_j²)` and dominated convergence.

## Main declarations

- `PaperLib.AlgebraicGeometry.Toric.fourier_inversion_pi`: Fourier inversion on `Fin m → ℝ` for a
  bounded
  continuous `L¹` function whose explicit Fourier transform is also `L¹`.

All results are proved under standard Lean axioms.
-/

public section

namespace PaperLib.AlgebraicGeometry.Toric

open Complex Filter MeasureTheory Topology
open scoped BigOperators Real

private lemma fourier_gaussian_oneD {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    ∫ x : ℝ,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (r : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * (ε : ℂ) * (x : ℂ) ^ 2) =
      (((Real.sqrt ε)⁻¹ * Real.exp (-Real.pi * r ^ 2 / ε) : ℝ) : ℂ) := by
  have hb : (0 : ℝ) < ((Real.pi : ℂ) * (ε : ℂ)).re := by
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_pos Real.pi_pos hε
  have h1 := fourierIntegral_gaussian (b := (Real.pi : ℂ) * (ε : ℂ)) hb
    ((2 * Real.pi * r : ℝ) : ℂ)
  have hlhs :
      (fun x : ℝ ↦
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (r : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * (ε : ℂ) * (x : ℂ) ^ 2)) =
      fun x : ℝ ↦
        Complex.exp (Complex.I * ((2 * Real.pi * r : ℝ) : ℂ) * (x : ℂ)) *
          Complex.exp (-((Real.pi : ℂ) * (ε : ℂ)) * (x : ℂ) ^ 2) := by
    ext x
    congr 2 <;> push_cast <;> ring
  rw [hlhs, h1]
  have hdiv : (Real.pi : ℂ) / ((Real.pi : ℂ) * (ε : ℂ)) = ((ε⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, div_mul_eq_div_div,
      div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), one_div]
  have hcpow : ((ε⁻¹ : ℝ) : ℂ) ^ ((1 : ℂ) / 2) = (((Real.sqrt ε)⁻¹ : ℝ) : ℂ) := by
    rw [show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (inv_nonneg.mpr hε.le), Real.inv_rpow hε.le, ← Real.sqrt_eq_rpow]
  have hexp_arg :
      -(((2 * Real.pi * r : ℝ) : ℂ) ^ 2) / (4 * ((Real.pi : ℂ) * (ε : ℂ))) =
        ((-Real.pi * r ^ 2 / ε : ℝ) : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    push_cast
    field_simp [hpi, hεc]
    ring
  rw [hdiv, hcpow, hexp_arg, ← Complex.ofReal_exp, ← Complex.ofReal_mul]

private lemma integral_comp_mul_pi {m : ℕ} {c : ℝ} (hc : 0 < c) (H : (Fin m → ℝ) → ℂ) :
    ∫ u : Fin m → ℝ, H u = (c : ℂ) ^ m * ∫ v : Fin m → ℝ, H (fun j ↦ c * v j) := by
  let e : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) :=
    MeasurableEquiv.piCongrRight fun _ ↦ MeasurableEquiv.mulLeft₀ c hc.ne'
  have hmap : Measure.map e (volume : Measure (Fin m → ℝ)) =
      ENNReal.ofReal c⁻¹ ^ m • (volume : Measure (Fin m → ℝ)) := by
    have : SigmaFinite (Measure.map (fun t : ℝ ↦ c * t) (volume : Measure ℝ)) := by
      rw [Real.map_volume_mul_left hc.ne']
      exact ⟨⟨{
        set := fun n ↦ Set.Icc (-(n : ℝ)) n
        set_mem := fun _ ↦ trivial
        finite := fun n ↦ by
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Real.volume_Icc]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
        spanning := Set.iUnion_eq_univ_iff.mpr fun x ↦
          ⟨Nat.ceil |x|, by
            have h := Nat.le_ceil |x|
            exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩⟩ }⟩⟩
    have hpi := Measure.pi_map_pi (μ := fun _ : Fin m ↦ (volume : Measure ℝ))
      (f := fun _ (t : ℝ) ↦ c * t) fun _ ↦ (measurable_const_mul c).aemeasurable
    have he_eq : (e : (Fin m → ℝ) → (Fin m → ℝ)) = fun v j ↦ c * v j := rfl
    rw [he_eq]
    change Measure.map (fun v j ↦ c * v j) (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)) = _
    rw [hpi]
    have hsf' : SigmaFinite (ENNReal.ofReal c⁻¹ • (volume : Measure ℝ)) := by
      rwa [Real.map_volume_mul_left hc.ne', abs_of_pos (inv_pos.mpr hc)] at this
    simp_rw [Real.map_volume_mul_left hc.ne', abs_of_pos (inv_pos.mpr hc)]
    refine Measure.pi_eq (μ := fun _ : Fin m ↦ ENNReal.ofReal c⁻¹ • (volume : Measure ℝ))
      fun s _ ↦ ?_
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    exact Measure.pi_pi (fun _ : Fin m ↦ (volume : Measure ℝ)) s
  have h1 := e.measurableEmbedding.integral_map (μ := (volume : Measure (Fin m → ℝ))) H
  rw [hmap, integral_smul_measure] at h1
  have htoReal : (ENNReal.ofReal c⁻¹ ^ m).toReal = (c ^ m)⁻¹ := by
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le), inv_pow]
  rw [htoReal, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow] at h1
  have hcm : (c : ℂ) ^ m ≠ 0 := pow_ne_zero m (Complex.ofReal_ne_zero.mpr hc.ne')
  have h2 := congrArg (fun z : ℂ ↦ (c : ℂ) ^ m * z) h1
  rw [← mul_assoc, mul_inv_cancel₀ hcm, one_mul] at h2
  exact h2

private lemma integral_gaussian_pi_real (m : ℕ) :
    ∫ v : Fin m → ℝ, ∏ j : Fin m, Real.exp (-Real.pi * (v j) ^ 2) = 1 := by
  have h := integral_fintype_prod_eq_prod (μ := fun _ : Fin m ↦ (volume : Measure ℝ))
    (f := fun (_ : Fin m) (t : ℝ) ↦ Real.exp (-Real.pi * t ^ 2))
  change (∫ v : Fin m → ℝ, ∏ j : Fin m, Real.exp (-Real.pi * (v j) ^ 2)
      ∂Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)) = 1
  rw [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin, integral_gaussian,
    div_self Real.pi_ne_zero, Real.sqrt_one, one_pow]

private lemma integrable_gaussian_pi_real {m : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : Fin m → ℝ ↦ ∏ j : Fin m, Real.exp (-a * (x j) ^ 2)) volume := by
  change Integrable (fun x : Fin m → ℝ ↦ ∏ j : Fin m, Real.exp (-a * (x j) ^ 2))
    (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ))
  exact Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq ha

private lemma fourier_gaussian_mul_eq {m : ℕ} {f g : (Fin m → ℝ) → ℂ}
    (hf_int : Integrable f volume)
    (hg : ∀ x : Fin m → ℝ, g x = ∫ u : Fin m → ℝ,
      f u * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ∑ j : Fin m, (u j : ℂ) * (x j : ℂ)))
    (y : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∫ x : Fin m → ℝ,
      g x * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin m, (x j : ℂ) * (y j : ℂ)) *
        ∏ j : Fin m, Complex.exp (-(Real.pi : ℂ) * (ε : ℂ) * (x j : ℂ) ^ 2)) =
      ∫ v : Fin m → ℝ,
        f (fun j ↦ y j - Real.sqrt ε * v j) *
          ((∏ j : Fin m, Real.exp (-Real.pi * (v j) ^ 2) : ℝ) : ℂ) := by
  let G : (Fin m → ℝ) → ℂ := fun x ↦
    ∏ j : Fin m, Complex.exp (-(Real.pi : ℂ) * (ε : ℂ) * (x j : ℂ) ^ 2)
  have hG_norm : ∀ x : Fin m → ℝ, ‖G x‖ = ∏ j : Fin m, Real.exp (-(Real.pi * ε) * (x j) ^ 2) := by
    intro x
    simp only [G, norm_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [show -(Real.pi : ℂ) * (ε : ℂ) * (x j : ℂ) ^ 2 = ((-(Real.pi * ε) * (x j) ^ 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_exp_ofReal]
  have hG_cont : Continuous G := by
    dsimp only [G]
    fun_prop
  have hG_int : Integrable (fun x : Fin m → ℝ ↦ ‖G x‖) volume := by
    simp_rw [hG_norm]
    exact integrable_gaussian_pi_real (mul_pos Real.pi_pos hε)
  let K : (Fin m → ℝ) × (Fin m → ℝ) → ℂ := fun p ↦
    f p.2 *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ∑ j : Fin m, (p.1 j : ℂ) * ((y j - p.2 j : ℝ) : ℂ)) * G p.1
  have hK_norm : ∀ p : (Fin m → ℝ) × (Fin m → ℝ), ‖K p‖ = ‖G p.1‖ * ‖f p.2‖ := fun p ↦ by
    have hre : (2 * (Real.pi : ℂ) * Complex.I *
        ∑ j : Fin m, (p.1 j : ℂ) * ((y j - p.2 j : ℝ) : ℂ)).re = 0 := by
      have : 2 * (Real.pi : ℂ) * Complex.I *
          ∑ j : Fin m, (p.1 j : ℂ) * ((y j - p.2 j : ℝ) : ℂ) =
          (((2 * Real.pi * ∑ j : Fin m, p.1 j * (y j - p.2 j) : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    dsimp only [K]
    rw [norm_mul, norm_mul, Complex.norm_exp, hre, Real.exp_zero, mul_one, mul_comm]
  have hK_meas : AEStronglyMeasurable K (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ f p.2)
        (volume.prod volume) := hf_int.aestronglyMeasurable.comp_snd
    have h2 : Continuous (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ∑ j : Fin m, (p.1 j : ℂ) * ((y j - p.2 j : ℝ) : ℂ)) * G p.1) := by
      fun_prop
    exact (h1.mul h2.aestronglyMeasurable).congr (Filter.Eventually.of_forall fun p ↦ by
      simp only [K, Pi.mul_apply]; ring)
  have hK_int : Integrable K (volume.prod volume) :=
    (hG_int.mul_prod hf_int.norm).mono' hK_meas (Filter.Eventually.of_forall fun p ↦ by
      rw [hK_norm p])
  have hstep1 :
      (∫ x : Fin m → ℝ,
        g x * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin m, (x j : ℂ) * (y j : ℂ)) *
          G x) =
      ∫ x : Fin m → ℝ, ∫ u : Fin m → ℝ, K (x, u) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hg x, ← integral_mul_const, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only [K]
    rw [mul_assoc (f u), mul_assoc (f u), ← Complex.exp_add]
    have harg :
        -2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin m, (u j : ℂ) * (x j : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin m, (x j : ℂ) * (y j : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I *
            ∑ j : Fin m, (x j : ℂ) * ((y j - u j : ℝ) : ℂ) := by
      simp_rw [Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib, mul_comm (u _ : ℂ)]
      ring
    rw [harg, ← mul_assoc]
  rw [hstep1, integral_integral_swap hK_int]
  have hinner : ∀ u : Fin m → ℝ,
      (∫ x : Fin m → ℝ, K (x, u)) =
        f u * (((Real.sqrt ε)⁻¹ ^ m : ℝ) : ℂ) *
          ((∏ j : Fin m, Real.exp (-Real.pi * (y j - u j) ^ 2 / ε) : ℝ) : ℂ) := fun u ↦ by
    have hfact : ∀ x : Fin m → ℝ,
        K (x, u) = f u * ∏ j : Fin m,
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x j : ℂ) * ((y j - u j : ℝ) : ℂ)) *
            Complex.exp (-(Real.pi : ℂ) * (ε : ℂ) * (x j : ℂ) ^ 2)) := fun x ↦ by
      dsimp only [K, G]
      rw [mul_assoc, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 2; ring
    simp_rw [hfact, integral_const_mul]
    have hprod_int := integral_fintype_prod_eq_prod (μ := fun _ : Fin m ↦ (volume : Measure ℝ))
      (f := fun (j : Fin m) (t : ℝ) ↦
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * ((y j - u j : ℝ) : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * (ε : ℂ) * (t : ℂ) ^ 2))
    change f u * (∫ x : Fin m → ℝ,
        ∏ j : Fin m,
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x j : ℂ) * ((y j - u j : ℝ) : ℂ)) *
            Complex.exp (-(Real.pi : ℂ) * (ε : ℂ) * (x j : ℂ) ^ 2))
        ∂Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)) = _
    rw [hprod_int]
    simp_rw [fourier_gaussian_oneD hε, Complex.ofReal_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Complex.ofReal_pow, ← Complex.ofReal_prod, mul_assoc]
  simp_rw [hinner]
  rw [← integral_sub_left_eq_self _ volume y]
  have hsub_simp : ∀ u : Fin m → ℝ,
      f (y - u) * (((Real.sqrt ε)⁻¹ ^ m : ℝ) : ℂ) *
          ((∏ j : Fin m, Real.exp (-Real.pi * (y j - (y - u) j) ^ 2 / ε) : ℝ) : ℂ) =
        f (y - u) * (((Real.sqrt ε)⁻¹ ^ m : ℝ) : ℂ) *
          ((∏ j : Fin m, Real.exp (-Real.pi * (u j) ^ 2 / ε) : ℝ) : ℂ) := fun u ↦ by
    congr 1
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ by simp
  simp_rw [hsub_simp]
  rw [integral_comp_mul_pi (Real.sqrt_pos.mpr hε), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only
  have hsq_ne : (Real.sqrt ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hε).ne'
  have hprod_eq : (∏ j : Fin m, Real.exp (-Real.pi * (Real.sqrt ε * v j) ^ 2 / ε)) =
      ∏ j : Fin m, Real.exp (-Real.pi * (v j) ^ 2) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    rw [mul_pow, Real.sq_sqrt hε.le]
    field_simp [hε.ne']
  rw [hprod_eq]
  have hcancel : (Real.sqrt ε : ℂ) ^ m * (((Real.sqrt ε)⁻¹ ^ m : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_pow, Complex.ofReal_inv, ← mul_pow, mul_inv_cancel₀ hsq_ne, one_pow]
  have hfun : (y - fun j : Fin m ↦ Real.sqrt ε * v j) = fun j ↦ y j - Real.sqrt ε * v j := rfl
  rw [hfun]
  calc
    (Real.sqrt ε : ℂ) ^ m *
        (f (fun j ↦ y j - Real.sqrt ε * v j) * (((Real.sqrt ε)⁻¹ ^ m : ℝ) : ℂ) *
          ((∏ j : Fin m, Real.exp (-Real.pi * (v j) ^ 2) : ℝ) : ℂ))
        = ((Real.sqrt ε : ℂ) ^ m * (((Real.sqrt ε)⁻¹ ^ m : ℝ) : ℂ)) *
            (f (fun j ↦ y j - Real.sqrt ε * v j) *
              ((∏ j : Fin m, Real.exp (-Real.pi * (v j) ^ 2) : ℝ) : ℂ)) := by ring
    _ = f (fun j ↦ y j - Real.sqrt ε * v j) *
          ((∏ j : Fin m, Real.exp (-Real.pi * (v j) ^ 2) : ℝ) : ℂ) := by rw [hcancel, one_mul]

/-- Fourier inversion on `Fin m → ℝ` for a bounded continuous `L¹` function `f` whose explicit
Fourier transform `g x = ∫ u, f u * exp (-2πi ∑ u_j x_j)` is also `L¹`. -/
theorem fourier_inversion_pi {m : ℕ} {f g : (Fin m → ℝ) → ℂ}
    (hf_cont : Continuous f) (hf_int : Integrable f volume)
    (hf_bdd : ∃ B : ℝ, ∀ u : Fin m → ℝ, ‖f u‖ ≤ B)
    (hg_int : Integrable g volume)
    (hg : ∀ x : Fin m → ℝ, g x = ∫ u : Fin m → ℝ,
      f u * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ∑ j : Fin m, (u j : ℂ) * (x j : ℂ)))
    (y : Fin m → ℝ) :
    f y = ∫ x : Fin m → ℝ,
      g x * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ∑ j : Fin m, (x j : ℂ) * (y j : ℂ)) := by
  obtain ⟨B, hB⟩ := hf_bdd
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by positivity
  have hε_tendsto : Tendsto ε atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let I : ℕ → ℂ := fun n ↦
    ∫ x : Fin m → ℝ,
      g x * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin m, (x j : ℂ) * (y j : ℂ)) *
        ∏ j : Fin m, Complex.exp (-(Real.pi : ℂ) * (ε n : ℂ) * (x j : ℂ) ^ 2)
  have hI_lhs : Tendsto I atTop (𝓝 (∫ x : Fin m → ℝ,
      g x * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ∑ j : Fin m, (x j : ℂ) * (y j : ℂ)))) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖) ?_ hg_int.norm ?_ ?_
    · intro n
      have hcont : Continuous (fun x : Fin m → ℝ ↦
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin m, (x j : ℂ) * (y j : ℂ)) *
            ∏ j : Fin m, Complex.exp (-(Real.pi : ℂ) * (ε n : ℂ) * (x j : ℂ) ^ 2)) := by
        fun_prop
      exact (hg_int.aestronglyMeasurable.mul hcont.aestronglyMeasurable).congr
        (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.mul_apply]; ring)
    · intro n
      refine Filter.Eventually.of_forall fun x ↦ ?_
      have hre : (2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin m, (x j : ℂ) * (y j : ℂ)).re = 0 := by
        have : 2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin m, (x j : ℂ) * (y j : ℂ) =
            (((2 * Real.pi * ∑ j : Fin m, x j * y j : ℝ) : ℂ)) * Complex.I := by
          push_cast; ring
        rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
      have hG_le : ‖∏ j : Fin m, Complex.exp (-(Real.pi : ℂ) * (ε n : ℂ) * (x j : ℂ) ^ 2)‖ ≤ 1 := by
        rw [norm_prod]
        have hfac : ∀ j : Fin m,
            ‖Complex.exp (-(Real.pi : ℂ) * (ε n : ℂ) * (x j : ℂ) ^ 2)‖ ≤ 1 := fun j ↦ by
          rw [show -(Real.pi : ℂ) * (ε n : ℂ) * (x j : ℂ) ^ 2 =
            ((-Real.pi * ε n * (x j) ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal]
          have hnn : 0 ≤ Real.pi * ε n * (x j) ^ 2 := by positivity
          exact Real.exp_le_one_iff.mpr (by linarith)
        exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hfac j)
      rw [norm_mul, norm_mul, Complex.norm_exp, hre, Real.exp_zero, mul_one]
      exact mul_le_of_le_one_right (norm_nonneg _) hG_le
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      have hcont_e : Continuous (fun t : ℝ ↦
          ∏ j : Fin m, Complex.exp (-(Real.pi : ℂ) * (t : ℂ) * (x j : ℂ) ^ 2)) := by
        fun_prop
      have hprod : Tendsto (fun n : ℕ ↦
          ∏ j : Fin m, Complex.exp (-(Real.pi : ℂ) * (ε n : ℂ) * (x j : ℂ) ^ 2)) atTop (𝓝 1) := by
        simpa [Function.comp_def] using hcont_e.continuousAt.tendsto.comp hε_tendsto
      simpa only [mul_one] using tendsto_const_nhds.mul hprod
  have hI_rhs : Tendsto I atTop (𝓝 (f y)) := by
    have hI_eq : I = fun n : ℕ ↦
        ∫ v : Fin m → ℝ,
          f (fun j ↦ y j - Real.sqrt (ε n) * v j) *
            ((∏ j : Fin m, Real.exp (-Real.pi * (v j) ^ 2) : ℝ) : ℂ) :=
      funext fun n ↦ fourier_gaussian_mul_eq hf_int hg y (hε_pos n)
    rw [hI_eq]
    have hfy_eq : f y = ∫ v : Fin m → ℝ,
        f y * ((∏ j : Fin m, Real.exp (-Real.pi * (v j) ^ 2) : ℝ) : ℂ) := by
      have hofR : (∫ v : Fin m → ℝ, ((∏ j : Fin m, Real.exp (-Real.pi * (v j) ^ 2) : ℝ) : ℂ)) =
          ((∫ v : Fin m → ℝ, ∏ j : Fin m, Real.exp (-Real.pi * (v j) ^ 2) : ℝ) : ℂ) :=
        integral_ofReal
      rw [integral_const_mul, hofR, integral_gaussian_pi_real m, Complex.ofReal_one, mul_one]
    rw [hfy_eq]
    refine tendsto_integral_of_dominated_convergence
      (fun v : Fin m → ℝ ↦ max B 0 * ∏ j : Fin m, Real.exp (-Real.pi * (v j) ^ 2)) ?_
      ((integrable_gaussian_pi_real Real.pi_pos).const_mul (max B 0)) ?_ ?_
    · intro n
      have hcont : Continuous (fun v : Fin m → ℝ ↦
          f (fun j ↦ y j - Real.sqrt (ε n) * v j) *
            ((∏ j : Fin m, Real.exp (-Real.pi * (v j) ^ 2) : ℝ) : ℂ)) := by
        fun_prop
      exact hcont.aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun v ↦ ?_
      have hpos : 0 ≤ ∏ j : Fin m, Real.exp (-Real.pi * (v j) ^ 2) :=
        Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos]
      exact mul_le_mul_of_nonneg_right ((hB _).trans (le_max_left B 0)) hpos
    · refine Filter.Eventually.of_forall fun v ↦ ?_
      have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (ε n)) atTop (𝓝 (0 : ℝ)) := by
        simpa [Real.sqrt_zero, Function.comp_def] using
          Real.continuous_sqrt.continuousAt.tendsto.comp hε_tendsto
      have harg :
          Tendsto (fun n : ℕ ↦ fun j : Fin m ↦ y j - Real.sqrt (ε n) * v j) atTop (𝓝 y) := by
        rw [tendsto_pi_nhds]
        intro j
        simpa using tendsto_const_nhds.sub (hsqrt.mul tendsto_const_nhds)
      exact (hf_cont.continuousAt.tendsto.comp harg).mul tendsto_const_nhds
  exact tendsto_nhds_unique hI_rhs hI_lhs

end PaperLib.AlgebraicGeometry.Toric
