module

public import PaperLib.Analysis.Sobolev.PeriodicBox.Embedding
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Periodic Box Reality, Mean Projections, Derivatives, and 2D Vector Calculus

This module develops Fourier-space reality symmetry, zero-mean conditions, directional spectral
partial derivatives, two-dimensional horizontal/vertical mean and oscillation projections, and
two-dimensional Hilbert vector fields (`PeriodicVecField`, `vorticity`, `biotSavart`) on
`PeriodicBoxSobolev L s` (`PeriodicBox.Basic` and `PeriodicBox.Embedding`).

## Main declarations

* Reality symmetry: `PaperLib.PeriodicBox.IsReal`, `PaperLib.PeriodicBox.isReal_iff_coeff`,
  `PaperLib.PeriodicBox.isReal_zero`, `PaperLib.PeriodicBox.IsReal.mul`,
  `PaperLib.PeriodicBox.IsReal.eval_im_eq_zero`,
  `PaperLib.PeriodicBox.IsReal.toL2_im_ae_eq_zero`.
* Zero spatial mean: `PaperLib.PeriodicBox.IsZeroMean`, `PaperLib.PeriodicBox.isZeroMean_iff`,
  `PaperLib.PeriodicBox.integral_toL2_eq_boxVol_mul_coeff_zero`,
  `PaperLib.PeriodicBox.isZeroMean_iff_integral_toL2_eq_zero`,
  `PaperLib.PeriodicBox.integral_eval_eq_boxVol_mul_coeff_zero`,
  `PaperLib.PeriodicBox.isZeroMean_iff_integral_eval_eq_zero`.
* Spectral derivatives: `PaperLib.PeriodicBox.partialDeriv`,
  `PaperLib.PeriodicBox.norm_partialDeriv_le`, `PaperLib.PeriodicBox.partialDeriv_comm`,
  `PaperLib.PeriodicBox.negLaplacian_eq_neg_sum_partialDeriv`,
  `PaperLib.PeriodicBox.partialDeriv_mul`, `PaperLib.PeriodicBox.HasPartialDerivIn`,
  `PaperLib.PeriodicBox.toPartialDerivIn`, `PaperLib.PeriodicBox.partialDerivInNormSq`,
  `PaperLib.PeriodicBox.partialDerivInNormSq_eq_norm_partialDeriv_sq`.
* 2D directional means: `PaperLib.PeriodicBox.maskProj`, `PaperLib.PeriodicBox.horizMean`,
  `PaperLib.PeriodicBox.horizOsc`, `PaperLib.PeriodicBox.vertMean`,
  `PaperLib.PeriodicBox.vertOsc`, `PaperLib.PeriodicBox.norm_sq_eq_horizMean_add_horizOsc`,
  `PaperLib.PeriodicBox.norm_sq_eq_vertMean_add_vertOsc`,
  `PaperLib.PeriodicBox.eval_horizMean_eq_intervalIntegral`,
  `PaperLib.PeriodicBox.eval_vertMean_eq_intervalIntegral`,
  `PaperLib.PeriodicBox.toL2_horizMean_ae_eq_intervalIntegral`,
  `PaperLib.PeriodicBox.toL2_vertMean_ae_eq_intervalIntegral`.
* 2D vector fields: `PaperLib.PeriodicBox.PeriodicVecField`,
  `PaperLib.PeriodicBox.inclusionVec`, `PaperLib.PeriodicBox.partialDerivVec`,
  `PaperLib.PeriodicBox.IsRealVec`, `PaperLib.PeriodicBox.IsDivFree`,
  `PaperLib.PeriodicBox.vorticity`, `PaperLib.PeriodicBox.norm_vorticity_le`,
  `PaperLib.PeriodicBox.freqSq_pos_of_ne_zero`, `PaperLib.PeriodicBox.one_add_freqSq_div_le`,
  `PaperLib.PeriodicBox.biotSavart`, `PaperLib.PeriodicBox.isDivFree_biotSavart`,
  `PaperLib.PeriodicBox.vorticity_biotSavart_of_isZeroMean`,
  `PaperLib.PeriodicBox.biotSavart_vorticity_eq_of_isDivFree`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology _root_.PeriodicBox
open scoped ENNReal InnerProductSpace

namespace PaperLib.PeriodicBox

/-! ### 1. Reality Symmetry (`IsReal`) -/

section RealitySymmetry
variable {d : ℕ} {L : Fin d → ℝ} {s t : ℝ}

/-- A periodic Sobolev function `u` is real-valued (`IsReal u`) if `conj u = u`. -/
@[expose] def IsReal (u : PeriodicBoxSobolev L s) : Prop := _root_.PeriodicBox.conj u = u
theorem isReal_def (u : PeriodicBoxSobolev L s) : IsReal u ↔ _root_.PeriodicBox.conj u = u :=
  Iff.rfl
@[simp, grind =] theorem isReal_iff_coeff (u : PeriodicBoxSobolev L s) :
    IsReal u ↔ ∀ k, u.coeff (-k) = starRingEnd ℂ (u.coeff k) := by
  rw [isReal_def, PeriodicBoxSobolev.ext_iff, funext_iff]; refine forall_congr' fun k ↦ ?_
  rw [conj_coeff]; exact ⟨fun h ↦ by simpa using congrArg (starRingEnd ℂ) h,
    fun h ↦ by simpa using congrArg (starRingEnd ℂ) h⟩
theorem isReal_zero : IsReal (0 : PeriodicBoxSobolev L s) := by simp [isReal_iff_coeff]
theorem IsReal.add {u v : PeriodicBoxSobolev L s} (hu : IsReal u) (hv : IsReal v) :
    IsReal (u + v) := by rw [isReal_def, conj_add, hu, hv]
theorem IsReal.neg {u : PeriodicBoxSobolev L s} (hu : IsReal u) : IsReal (-u) := by
  rw [isReal_iff_coeff] at hu ⊢; intro k; simp [hu k]
theorem IsReal.sub {u v : PeriodicBoxSobolev L s} (hu : IsReal u) (hv : IsReal v) :
    IsReal (u - v) := by simpa only [sub_eq_add_neg] using hu.add hv.neg
theorem IsReal.smul_real {u : PeriodicBoxSobolev L s} (hu : IsReal u) (c : ℝ) :
    IsReal (c • u) := by rw [isReal_iff_coeff] at hu ⊢; intro k; simp [hu k]
theorem IsReal.inclusion {u : PeriodicBoxSobolev L s} (hu : IsReal u) (h : t ≤ s) :
    IsReal (PeriodicBox.inclusion h u) := by
  rw [isReal_iff_coeff] at hu ⊢; intro k; simpa [inclusion_coeff] using hu k
theorem IsReal.mul {u v : PeriodicBoxSobolev L s} (hu : IsReal u) (hv : IsReal v)
    (hs : (d : ℝ) / 2 < s) : IsReal (PeriodicBox.mul hs u v) := by
  rw [isReal_def, conj_mul hs u v, hu, hv]
/-- The zero-frequency Fourier coefficient of a real-valued function has zero imaginary part. -/
theorem IsReal.coeff_zero_im {u : PeriodicBoxSobolev L s} (hu : IsReal u) : (u.coeff 0).im = 0 := by
  have h0 := (isReal_iff_coeff u).1 hu 0; rw [neg_zero] at h0
  exact Complex.conj_eq_iff_im.1 h0.symm
/-- Pointwise Fourier synthesis `eval a b u x` of a real-valued function has zero imaginary part. -/
theorem IsReal.eval_im_eq_zero {a b : Fin d → ℝ} {u : PeriodicBoxSobolev (fun j ↦ b j - a j) s}
    (hu : IsReal u) (x : Fin d → ℝ) : (PeriodicBox.eval a b u x).im = 0 := by
  have h := eval_conj a b u x; rw [hu] at h; exact Complex.conj_eq_iff_im.1 h.symm
/-- The `L²(Ω)` representative `toL2 a b hab u` of a real-valued `H⁰` element has almost
everywhere vanishing imaginary part on `boxDomain a b`. -/
theorem IsReal.toL2_im_ae_eq_zero {a b : Fin d → ℝ}
    {u : PeriodicBoxSobolev (fun j ↦ b j - a j) 0} (hu : IsReal u) (hab : ∀ j, a j < b j) :
    (fun x ↦ ((PeriodicBox.toL2 a b hab u) x).im) =ᵐ[volume.restrict (boxDomain a b)] 0 := by
  have h := toL2_conj a b hab u; rw [hu] at h
  filter_upwards [h] with x hx; exact Complex.conj_eq_iff_im.1 hx.symm

end RealitySymmetry

/-! ### 2. Zero Spatial Mean (`IsZeroMean`) -/

section ZeroSpatialMean
variable {d : ℕ} {L : Fin d → ℝ} {s t : ℝ}

/-- A periodic Sobolev function `u` has zero spatial mean (`IsZeroMean u`) if `u.coeff 0 = 0`. -/
@[expose] def IsZeroMean (u : PeriodicBoxSobolev L s) : Prop := u.coeff 0 = 0
theorem isZeroMean_def (u : PeriodicBoxSobolev L s) : IsZeroMean u ↔ u.coeff 0 = 0 := Iff.rfl
@[simp, grind =] theorem isZeroMean_iff (u : PeriodicBoxSobolev L s) :
    IsZeroMean u ↔ u.coeff 0 = 0 := Iff.rfl
theorem isZeroMean_zero : IsZeroMean (0 : PeriodicBoxSobolev L s) := by simp
theorem IsZeroMean.add {u v : PeriodicBoxSobolev L s} (hu : IsZeroMean u) (hv : IsZeroMean v) :
    IsZeroMean (u + v) := by rw [isZeroMean_iff] at hu hv ⊢; simp [hu, hv]
theorem IsZeroMean.neg {u : PeriodicBoxSobolev L s} (hu : IsZeroMean u) : IsZeroMean (-u) := by
  rw [isZeroMean_iff] at hu ⊢; simp [hu]
theorem IsZeroMean.sub {u v : PeriodicBoxSobolev L s} (hu : IsZeroMean u) (hv : IsZeroMean v) :
    IsZeroMean (u - v) := by rw [isZeroMean_iff] at hu hv ⊢; simp [hu, hv]
theorem IsZeroMean.smul {u : PeriodicBoxSobolev L s} (hu : IsZeroMean u) (c : ℂ) :
    IsZeroMean (c • u) := by rw [isZeroMean_iff] at hu ⊢; simp [hu]
theorem IsZeroMean.inclusion {u : PeriodicBoxSobolev L s} (hu : IsZeroMean u) (h : t ≤ s) :
    IsZeroMean (PeriodicBox.inclusion h u) := by simpa [isZeroMean_iff] using hu
theorem IsZeroMean.conj {u : PeriodicBoxSobolev L s} (hu : IsZeroMean u) :
    IsZeroMean (PeriodicBox.conj u) := by rw [isZeroMean_iff] at hu ⊢; simp [hu]

/-- The box integral of `toL2 a b hab u` equals `boxVol (b - a) * u.coeff 0`. -/
theorem integral_toL2_eq_boxVol_mul_coeff_zero (a b : Fin d → ℝ) (hab : ∀ j, a j < b j)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) 0) :
    ∫ x in boxDomain a b, (PeriodicBox.toL2 a b hab u) x =
      (boxVol (fun j ↦ b j - a j) : ℂ) * u.coeff 0 := by
  have hfc := boxFourierCoeff_toL2 a b hab u 0
  rw [boxFourierCoeff_def] at hfc; simp only [boxChar_zero, map_one, mul_one] at hfc
  have hV : ((boxVol (fun j ↦ b j - a j) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (boxVol_pos _).ne'
  rw [← hfc, ← _root_.mul_assoc, mul_inv_cancel₀ hV, one_mul]

/-- An `H⁰` function has zero spatial mean iff the box integral of `toL2 a b hab u` vanishes. -/
theorem isZeroMean_iff_integral_toL2_eq_zero (a b : Fin d → ℝ) (hab : ∀ j, a j < b j)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) 0) :
    IsZeroMean u ↔ ∫ x in boxDomain a b, (PeriodicBox.toL2 a b hab u) x = 0 := by
  rw [integral_toL2_eq_boxVol_mul_coeff_zero a b hab u, mul_eq_zero,
    or_iff_right (Complex.ofReal_ne_zero.2 (boxVol_pos _).ne'), isZeroMean_iff]

/-- For `s > d / 2`, the box integral of `eval a b u` equals `boxVol (b - a) * u.coeff 0`. -/
theorem integral_eval_eq_boxVol_mul_coeff_zero (a b : Fin d → ℝ) (hab : ∀ j, a j < b j)
    {s : ℝ} (hs : (d : ℝ) / 2 < s) (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) :
    ∫ x in boxDomain a b, PeriodicBox.eval a b u x =
      (boxVol (fun j ↦ b j - a j) : ℂ) * u.coeff 0 := by
  rw [← integral_congr_ae (toL2_inclusion_ae_eq_eval a b hab hs u),
    integral_toL2_eq_boxVol_mul_coeff_zero a b hab _, inclusion_coeff]

/-- For `s > d / 2`, `u` has zero spatial mean iff the box integral of `eval a b u` vanishes. -/
theorem isZeroMean_iff_integral_eval_eq_zero (a b : Fin d → ℝ) (hab : ∀ j, a j < b j)
    {s : ℝ} (hs : (d : ℝ) / 2 < s) (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) :
    IsZeroMean u ↔ ∫ x in boxDomain a b, PeriodicBox.eval a b u x = 0 := by
  rw [integral_eval_eq_boxVol_mul_coeff_zero a b hab hs u, mul_eq_zero,
    or_iff_right (Complex.ofReal_ne_zero.2 (boxVol_pos _).ne'), isZeroMean_iff]

end ZeroSpatialMean

/-! ### 3. Directional Spectral Partial Derivatives (`partialDeriv`, `HasPartialDerivIn`) -/

section PartialDerivatives
variable {d : ℕ}

/-- Pointwise Sobolev term bound for directional spectral differentiation. -/
theorem partialDeriv_coeff_sq_le (L : Fin d → ℝ) (j : Fin d) (s : ℝ)
    (u : PeriodicBoxSobolev L (s + 1)) (k : Fin d → ℤ) :
    boxVol L * (1 + freqSq L k) ^ s * ‖Complex.I * (freq L k j : ℂ) * u.coeff k‖ ^ 2 ≤
      boxVol L * (1 + freqSq L k) ^ (s + 1) * ‖u.coeff k‖ ^ 2 := by
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs]
  have h1 : freq L k j ^ 2 ≤ 1 + freqSq L k := by
    rw [freqSq_def]; exact (Finset.single_le_sum (fun i _ ↦ sq_nonneg (freq L k i))
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
  have h2 : (1 + freqSq L k) ^ (s + 1) = (1 + freqSq L k) ^ s * (1 + freqSq L k) := by
    rw [Real.rpow_add (by linarith [freqSq_nonneg L k]), Real.rpow_one]
  have hpos : 0 ≤ boxVol L * (1 + freqSq L k) ^ s :=
    mul_nonneg (boxVol_pos L).le (Real.rpow_nonneg (by linarith [freqSq_nonneg L k]) s)
  calc boxVol L * (1 + freqSq L k) ^ s * (freq L k j ^ 2 * ‖u.coeff k‖ ^ 2)
    _ ≤ boxVol L * (1 + freqSq L k) ^ s * ((1 + freqSq L k) * ‖u.coeff k‖ ^ 2) := by gcongr
    _ = boxVol L * (1 + freqSq L k) ^ (s + 1) * ‖u.coeff k‖ ^ 2 := by rw [h2]; ring

/-- The directional spectral partial derivative
`∂_j : PeriodicBoxSobolev L (s + 1) →L[ℂ] PeriodicBoxSobolev L s`. -/
def partialDeriv (L : Fin d → ℝ) (j : Fin d) (s : ℝ) :
    PeriodicBoxSobolev L (s + 1) →L[ℂ] PeriodicBoxSobolev L s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun k ↦ Complex.I * (freq L k j : ℂ) * u.coeff k, by
        rw [memℓp_gen_iff (by norm_num)]
        refine ((hasSum_norm_sq u).summable).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul,
          Real.norm_of_nonneg (normWeight_nonneg L s k), mul_pow, normWeight_sq] using
          partialDeriv_coeff_sq_le L j s u k⟩
      map_add' := fun u v ↦ by ext k; simp [_root_.mul_add]
      map_smul' := fun c u ↦ by ext k; simp [mul_left_comm] }
    1 fun u ↦ by
      rw [one_mul]; refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq _) (hasSum_norm_sq u)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; exact partialDeriv_coeff_sq_le L j s u k

theorem partialDeriv_def (L : Fin d → ℝ) (j : Fin d) (s : ℝ) (u : PeriodicBoxSobolev L (s + 1)) :
    (partialDeriv L j s u).coeff = fun k ↦ Complex.I * (freq L k j : ℂ) * u.coeff k := by rfl
@[simp, grind =] theorem partialDeriv_coeff (L : Fin d → ℝ) (j : Fin d) (s : ℝ)
    (u : PeriodicBoxSobolev L (s + 1)) (k : Fin d → ℤ) :
    (partialDeriv L j s u).coeff k = Complex.I * (freq L k j : ℂ) * u.coeff k := by rfl
/-- Directional spectral partial derivatives are contractions `H^{s+1} → H^s`. -/
theorem norm_partialDeriv_le (L : Fin d → ℝ) (j : Fin d) (s : ℝ)
    (u : PeriodicBoxSobolev L (s + 1)) : ‖partialDeriv L j s u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using
    (partialDeriv L j s).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) u
theorem partialDeriv_inclusion (L : Fin d → ℝ) (j : Fin d) {t s : ℝ} (h : t ≤ s)
    (u : PeriodicBoxSobolev L (s + 1)) : PeriodicBox.inclusion h (partialDeriv L j s u) =
      partialDeriv L j t (PeriodicBox.inclusion (by linarith : t + 1 ≤ s + 1) u) := by ext k; simp
/-- Directional spectral partial derivatives commute (`∂_i ∂_j u = ∂_j ∂_i u`). -/
theorem partialDeriv_comm (L : Fin d → ℝ) (i j : Fin d) (s : ℝ)
    (u : PeriodicBoxSobolev L (s + 1 + 1)) :
    partialDeriv L i s (partialDeriv L j (s + 1) u) =
      partialDeriv L j s (partialDeriv L i (s + 1) u) := by ext k; simp; ring
theorem IsReal.partialDeriv {L : Fin d → ℝ} {j : Fin d} {s : ℝ}
    {u : PeriodicBoxSobolev L (s + 1)} (hu : IsReal u) :
    IsReal (PeriodicBox.partialDeriv L j s u) := by
  rw [isReal_iff_coeff] at hu ⊢; intro k; simp [hu k]
theorem partialDeriv_coeff_zero (L : Fin d → ℝ) (j : Fin d) (s : ℝ)
    (u : PeriodicBoxSobolev L (s + 1)) : (partialDeriv L j s u).coeff 0 = 0 := by simp
theorem isZeroMean_partialDeriv (L : Fin d → ℝ) (j : Fin d) (s : ℝ)
    (u : PeriodicBoxSobolev L (s + 1)) : IsZeroMean (partialDeriv L j s u) := by
  simp [isZeroMean_iff]

/-- The periodic negative Laplacian equals `-∑ j, ∂_j^2`. -/
theorem negLaplacian_eq_neg_sum_partialDeriv (L : Fin d → ℝ) (s : ℝ)
    (u : PeriodicBoxSobolev L (s + 2)) : negLaplacian L s u = -∑ j : Fin d, partialDeriv L j s
      (partialDeriv L j (s + 1) (PeriodicBox.inclusion (by linarith : s + 1 + 1 ≤ s + 2) u)) := by
  ext k; rw [negLaplacian_coeff, neg_coeff, sum_coeff, freqSq_def, Complex.ofReal_sum,
    Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [partialDeriv_coeff, inclusion_coeff, Complex.ofReal_pow]
  calc (freq L k j : ℂ) ^ 2 * u.coeff k
    _ = -(Complex.I * Complex.I) * (freq L k j : ℂ) ^ 2 * u.coeff k := by
      rw [Complex.I_mul_I, neg_neg, one_mul]
    _ = -(Complex.I * (freq L k j : ℂ) * (Complex.I * (freq L k j : ℂ) * u.coeff k)) := by ring

private lemma summable_mul_coeff_of_div_two_lt {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (a b : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    Summable fun m ↦ a.coeff m * b.coeff (k - m) := by
  have hbound (m : Fin d → ℤ) : ‖b.coeff (k - m)‖ ≤ (Real.sqrt (boxVol L))⁻¹ * ‖b‖ := by
    rw [le_inv_mul_iff₀ (Real.sqrt_pos.2 (boxVol_pos L))]
    refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (norm_coeff_le b (k - m))
    rw [normWeight_def]; exact le_mul_of_one_le_right (Real.sqrt_nonneg _)
      (one_le_sobolevWeight L (nonneg_of_div_two_lt hs) _)
  exact ((summable_norm_coeff hs a).mul_right ((Real.sqrt (boxVol L))⁻¹ * ‖b‖)).of_norm_bounded
    fun m ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hbound m) (norm_nonneg _)

/-- **Leibniz rule** for `partialDeriv` and supercritical Sobolev multiplication `mul`. -/
theorem partialDeriv_mul (L : Fin d → ℝ) (j : Fin d) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v : PeriodicBoxSobolev L (s + 1)) :
    partialDeriv L j s (PeriodicBox.mul (by linarith : (d : ℝ) / 2 < s + 1) u v) =
      PeriodicBox.mul hs (partialDeriv L j s u)
          (PeriodicBox.inclusion (by linarith : s ≤ s + 1) v) +
        PeriodicBox.mul hs (PeriodicBox.inclusion (by linarith : s ≤ s + 1) u)
          (partialDeriv L j s v) := by
  have hle : s ≤ s + 1 := by linarith
  have hsum1 (k : Fin d → ℤ) :=
    summable_mul_coeff_of_div_two_lt hs (partialDeriv L j s u) (inclusion hle v) k
  have hsum2 (k : Fin d → ℤ) :=
    summable_mul_coeff_of_div_two_lt hs (inclusion hle u) (partialDeriv L j s v) k
  ext k; rw [add_coeff, mul_coeff, mul_coeff, ← (hsum1 k).tsum_add (hsum2 k),
    partialDeriv_coeff, mul_coeff, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hfreq : freq L k j = freq L m j + freq L (k - m) j := by rw [← freq_add, add_sub_cancel]
  simp only [partialDeriv_coeff, inclusion_coeff, hfreq, Complex.ofReal_add]; ring

/-- Higher-order partial derivative membership: `∂_j u ∈ H^s` when `u ∈ H^r`. -/
def HasPartialDerivIn (L : Fin d → ℝ) (j : Fin d) (s : ℝ) {r : ℝ}
    (u : PeriodicBoxSobolev L r) : Prop :=
  Memℓp (fun k ↦ PeriodicBox.normWeight L s k •
    (Complex.I * (PeriodicBox.freq L k j : ℂ) * u.coeff k)) 2
theorem hasPartialDerivIn_def (L : Fin d → ℝ) (j : Fin d) (s : ℝ) {r : ℝ}
    (u : PeriodicBoxSobolev L r) : HasPartialDerivIn L j s u ↔
      Memℓp (fun k ↦ PeriodicBox.normWeight L s k •
        (Complex.I * (PeriodicBox.freq L k j : ℂ) * u.coeff k)) 2 := Iff.rfl

/-- Upgrade `u` satisfying `HasPartialDerivIn L j s u` to `∂_j u ∈ PeriodicBoxSobolev L s`. -/
def toPartialDerivIn {L : Fin d → ℝ} {j : Fin d} {s r : ℝ}
    {u : PeriodicBoxSobolev L r} (hu : HasPartialDerivIn L j s u) : PeriodicBoxSobolev L s where
  coeff k := Complex.I * (freq L k j : ℂ) * u.coeff k
  memℓp := hu
theorem toPartialDerivIn_def {L : Fin d → ℝ} {j : Fin d} {s r : ℝ}
    {u : PeriodicBoxSobolev L r} (hu : HasPartialDerivIn L j s u) :
    (toPartialDerivIn hu).coeff = fun k ↦ Complex.I * (freq L k j : ℂ) * u.coeff k := by rfl
@[simp, grind =] theorem toPartialDerivIn_coeff {L : Fin d → ℝ} {j : Fin d} {s r : ℝ}
    {u : PeriodicBoxSobolev L r} (hu : HasPartialDerivIn L j s u) (k : Fin d → ℤ) :
    (toPartialDerivIn hu).coeff k = Complex.I * (freq L k j : ℂ) * u.coeff k := by rfl

/-- The squared `H^s` norm of the `j`-th spectral partial derivative of `u` (zero if divergent). -/
def partialDerivInNormSq (L : Fin d → ℝ) (j : Fin d) (s : ℝ) {r : ℝ}
    (u : PeriodicBoxSobolev L r) : ℝ :=
  boxVol L * ∑' k : Fin d → ℤ, (1 + freqSq L k) ^ s * freq L k j ^ 2 * ‖u.coeff k‖ ^ 2
theorem partialDerivInNormSq_def (L : Fin d → ℝ) (j : Fin d) (s : ℝ) {r : ℝ}
    (u : PeriodicBoxSobolev L r) : partialDerivInNormSq L j s u =
      boxVol L * ∑' k : Fin d → ℤ, (1 + freqSq L k) ^ s * freq L k j ^ 2 * ‖u.coeff k‖ ^ 2 := by rfl
theorem partialDerivInNormSq_nonneg (L : Fin d → ℝ) (j : Fin d) (s : ℝ) {r : ℝ}
    (u : PeriodicBoxSobolev L r) : 0 ≤ partialDerivInNormSq L j s u := by
  rw [partialDerivInNormSq_def]; exact mul_nonneg (boxVol_pos L).le <| tsum_nonneg fun k ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [freqSq_nonneg L k]) s) (sq_nonneg _))
      (sq_nonneg _)
theorem partialDerivInNormSq_eq_norm_toPartialDerivIn_sq {L : Fin d → ℝ} {j : Fin d} {s r : ℝ}
    {u : PeriodicBoxSobolev L r} (hu : HasPartialDerivIn L j s u) :
    partialDerivInNormSq L j s u = ‖toPartialDerivIn hu‖ ^ 2 := by
  rw [partialDerivInNormSq_def, norm_sq_eq_tsum]; congr 1; refine tsum_congr fun k ↦ ?_
  simp only [toPartialDerivIn_coeff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, _root_.mul_assoc]
theorem HasPartialDerivIn.mono {L : Fin d → ℝ} {j : Fin d} {s r : ℝ}
    {u : PeriodicBoxSobolev L r} (hu : HasPartialDerivIn L j s u) {t : ℝ} (h : t ≤ s) :
    HasPartialDerivIn L j t u := by
  refine Memℓp.mono' hu fun k ↦ ?_
  simp only [norm_smul, Real.norm_of_nonneg (normWeight_nonneg L _ k)]
  exact mul_le_mul_of_nonneg_right (normWeight_le_of_le L h k) (norm_nonneg _)
theorem inclusion_toPartialDerivIn {L : Fin d → ℝ} {j : Fin d} {s r : ℝ}
    {u : PeriodicBoxSobolev L r} (hu : HasPartialDerivIn L j s u) {t : ℝ} (h : t ≤ s) :
    PeriodicBox.inclusion h (toPartialDerivIn hu) = toPartialDerivIn (hu.mono h) := by ext k; simp
theorem norm_toPartialDerivIn_mono {L : Fin d → ℝ} {j : Fin d} {s r : ℝ}
    {u : PeriodicBoxSobolev L r} (hu : HasPartialDerivIn L j s u) {t : ℝ} (h : t ≤ s) :
    ‖toPartialDerivIn (hu.mono h)‖ ≤ ‖toPartialDerivIn hu‖ := by
  rw [← inclusion_toPartialDerivIn hu h]; exact norm_inclusion_le h (toPartialDerivIn hu)
theorem HasPartialDerivIn.add {L : Fin d → ℝ} {j : Fin d} {s r : ℝ}
    {u v : PeriodicBoxSobolev L r} (hu : HasPartialDerivIn L j s u)
    (hv : HasPartialDerivIn L j s v) : HasPartialDerivIn L j s (u + v) := by
  rw [hasPartialDerivIn_def]; convert Memℓp.add hu hv using 1
  ext k; simp only [add_coeff, Pi.add_apply, Complex.real_smul]; ring
theorem HasPartialDerivIn.neg {L : Fin d → ℝ} {j : Fin d} {s r : ℝ}
    {u : PeriodicBoxSobolev L r} (hu : HasPartialDerivIn L j s u) :
    HasPartialDerivIn L j s (-u) := by
  rw [hasPartialDerivIn_def]; convert Memℓp.neg hu using 1; ext k; simp
theorem HasPartialDerivIn.sub {L : Fin d → ℝ} {j : Fin d} {s r : ℝ}
    {u v : PeriodicBoxSobolev L r} (hu : HasPartialDerivIn L j s u)
    (hv : HasPartialDerivIn L j s v) : HasPartialDerivIn L j s (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg
theorem HasPartialDerivIn.smul {L : Fin d → ℝ} {j : Fin d} {s r : ℝ}
    {u : PeriodicBoxSobolev L r} (hu : HasPartialDerivIn L j s u) (c : ℂ) :
    HasPartialDerivIn L j s (c • u) := by
  rw [hasPartialDerivIn_def]; convert Memℓp.const_smul hu c using 1
  ext k; simp only [Pi.smul_apply, smul_coeff, Complex.real_smul, smul_eq_mul]; ring
theorem HasPartialDerivIn.conj {L : Fin d → ℝ} {j : Fin d} {s r : ℝ}
    {u : PeriodicBoxSobolev L r} (hu : HasPartialDerivIn L j s u) :
    HasPartialDerivIn L j s (PeriodicBox.conj u) := by
  rw [hasPartialDerivIn_def, memℓp_gen_iff (by norm_num)] at hu ⊢
  rw [← (Equiv.neg (Fin d → ℤ)).summable_iff]; convert hu using 1; ext k
  simp only [Function.comp_def, Equiv.neg_apply, conj_coeff, freq_neg, neg_neg, norm_smul,
    Real.norm_of_nonneg (normWeight_nonneg L s _), normWeight_neg_right, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_real, norm_neg, Complex.norm_conj]
theorem hasPartialDerivIn_of_le {L : Fin d → ℝ} {j : Fin d} {s r : ℝ} (h : s + 1 ≤ r)
    (u : PeriodicBoxSobolev L r) : HasPartialDerivIn L j s u := by
  simpa [hasPartialDerivIn_def] using (partialDeriv L j s (PeriodicBox.inclusion h u)).memℓp
theorem partialDerivInNormSq_eq_norm_partialDeriv_sq (L : Fin d → ℝ) (j : Fin d) (s : ℝ)
    (u : PeriodicBoxSobolev L (s + 1)) :
    partialDerivInNormSq L j s u = ‖partialDeriv L j s u‖ ^ 2 := by
  rw [partialDerivInNormSq_eq_norm_toPartialDerivIn_sq (hasPartialDerivIn_of_le le_rfl u)]; congr 2

end PartialDerivatives

/-! ### 4. 2D Directional Means and Oscillations (`horizMean`, `horizOsc`, `vertMean`, `vertOsc`) -/

section DirectionalMeans

/-- Fourier mask projection onto predicate `P`, used for `horizMean` and `vertMean`. -/
def maskProj {d : ℕ} (L : Fin d → ℝ) (s : ℝ) (P : (Fin d → ℤ) → Prop) [DecidablePred P] :
    PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun k ↦ if P k then u.coeff k else 0, u.memℓp.mono' fun k ↦ by
        split_ifs <;> [exact le_rfl; (simp only [smul_zero, norm_zero]; exact norm_nonneg _)]⟩
      map_add' := fun u v ↦ by ext k; simp only [add_coeff]; split_ifs <;> simp
      map_smul' := fun c u ↦ by
        ext k; simp only [RingHom.id_apply, smul_coeff]; split_ifs <;> simp }
    1 fun u ↦ by
      rw [one_mul]; refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq _) (hasSum_norm_sq u)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; split_ifs
      · exact le_rfl
      · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          MulZeroClass.mul_zero]
        exact mul_nonneg (mul_nonneg (boxVol_pos L).le
          (Real.rpow_nonneg (by linarith [freqSq_nonneg L k]) s)) (sq_nonneg _)

theorem maskProj_def {d : ℕ} (L : Fin d → ℝ) (s : ℝ) (P : (Fin d → ℤ) → Prop) [DecidablePred P]
    (u : PeriodicBoxSobolev L s) :
    (maskProj L s P u).coeff = fun k ↦ if P k then u.coeff k else 0 := by rfl
@[simp, grind =] theorem maskProj_coeff {d : ℕ} (L : Fin d → ℝ) (s : ℝ) (P : (Fin d → ℤ) → Prop)
    [DecidablePred P] (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (maskProj L s P u).coeff k = if P k then u.coeff k else 0 := by rfl

/-- Horizontal Fourier mean projection in 2D: keeps modes with `k 0 = 0`. -/
def horizMean (L : Fin 2 → ℝ) (s : ℝ) : PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L s :=
  maskProj L s fun k ↦ k 0 = 0
/-- Horizontal Fourier oscillation projection in 2D: `id - horizMean L s`. -/
def horizOsc (L : Fin 2 → ℝ) (s : ℝ) : PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L s :=
  ContinuousLinearMap.id ℂ _ - horizMean L s
/-- Vertical Fourier mean projection in 2D: keeps modes with `k 1 = 0`. -/
def vertMean (L : Fin 2 → ℝ) (s : ℝ) : PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L s :=
  maskProj L s fun k ↦ k 1 = 0
/-- Vertical Fourier oscillation projection in 2D: `id - vertMean L s`. -/
def vertOsc (L : Fin 2 → ℝ) (s : ℝ) : PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L s :=
  ContinuousLinearMap.id ℂ _ - vertMean L s

theorem horizMean_def (L : Fin 2 → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L s) :
    (horizMean L s u).coeff = fun k ↦ if k 0 = 0 then u.coeff k else 0 := by rfl
@[simp, grind =] theorem horizMean_coeff (L : Fin 2 → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L s)
    (k : Fin 2 → ℤ) : (horizMean L s u).coeff k = if k 0 = 0 then u.coeff k else 0 := by rfl
theorem horizOsc_def (L : Fin 2 → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L s) :
    horizOsc L s u = u - horizMean L s u := by rfl
@[simp, grind =] theorem horizOsc_coeff (L : Fin 2 → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L s)
    (k : Fin 2 → ℤ) : (horizOsc L s u).coeff k = if k 0 = 0 then 0 else u.coeff k := by
  rw [horizOsc_def, sub_coeff, horizMean_coeff]; split_ifs <;> simp
theorem vertMean_def (L : Fin 2 → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L s) :
    (vertMean L s u).coeff = fun k ↦ if k 1 = 0 then u.coeff k else 0 := by rfl
@[simp, grind =] theorem vertMean_coeff (L : Fin 2 → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L s)
    (k : Fin 2 → ℤ) : (vertMean L s u).coeff k = if k 1 = 0 then u.coeff k else 0 := by rfl
theorem vertOsc_def (L : Fin 2 → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L s) :
    vertOsc L s u = u - vertMean L s u := by rfl
@[simp, grind =] theorem vertOsc_coeff (L : Fin 2 → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L s)
    (k : Fin 2 → ℤ) : (vertOsc L s u).coeff k = if k 1 = 0 then 0 else u.coeff k := by
  rw [vertOsc_def, sub_coeff, vertMean_coeff]; split_ifs <;> simp

@[simp] theorem horizMean_idem (L : Fin 2 → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L s) :
    horizMean L s (horizMean L s u) = horizMean L s u := by
  ext k; simp only [horizMean_coeff]; split_ifs <;> rfl
@[simp] theorem horizOsc_idem (L : Fin 2 → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L s) :
    horizOsc L s (horizOsc L s u) = horizOsc L s u := by
  ext k; simp only [horizOsc_coeff]; split_ifs <;> rfl
@[simp] theorem horizMean_horizOsc (L : Fin 2 → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L s) :
    horizMean L s (horizOsc L s u) = 0 := by
  ext k; simp only [horizMean_coeff, horizOsc_coeff, zero_coeff]; split_ifs <;> rfl
@[simp] theorem horizOsc_horizMean (L : Fin 2 → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L s) :
    horizOsc L s (horizMean L s u) = 0 := by
  ext k; simp only [horizOsc_coeff, horizMean_coeff, zero_coeff]; split_ifs <;> rfl
@[simp] theorem vertMean_idem (L : Fin 2 → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L s) :
    vertMean L s (vertMean L s u) = vertMean L s u := by
  ext k; simp only [vertMean_coeff]; split_ifs <;> rfl
@[simp] theorem vertOsc_idem (L : Fin 2 → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L s) :
    vertOsc L s (vertOsc L s u) = vertOsc L s u := by
  ext k; simp only [vertOsc_coeff]; split_ifs <;> rfl
@[simp] theorem vertMean_vertOsc (L : Fin 2 → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L s) :
    vertMean L s (vertOsc L s u) = 0 := by
  ext k; simp only [vertMean_coeff, vertOsc_coeff, zero_coeff]; split_ifs <;> rfl
@[simp] theorem vertOsc_vertMean (L : Fin 2 → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L s) :
    vertOsc L s (vertMean L s u) = 0 := by
  ext k; simp only [vertOsc_coeff, vertMean_coeff, zero_coeff]; split_ifs <;> rfl

theorem inner_horizMean_left (L : Fin 2 → ℝ) (s : ℝ) (u v : PeriodicBoxSobolev L s) :
    ⟪horizMean L s u, v⟫_ℂ = ⟪u, horizMean L s v⟫_ℂ := by
  refine (hasSum_inner (horizMean L s u) v).unique ?_
  convert hasSum_inner u (horizMean L s v) using 2 with k
  simp only [horizMean_coeff]; split_ifs <;> simp
theorem inner_horizMean_horizOsc (L : Fin 2 → ℝ) (s : ℝ) (u v : PeriodicBoxSobolev L s) :
    ⟪horizMean L s u, horizOsc L s v⟫_ℂ = 0 := by
  rw [inner_horizMean_left, horizMean_horizOsc, inner_zero_right]
theorem inner_vertMean_left (L : Fin 2 → ℝ) (s : ℝ) (u v : PeriodicBoxSobolev L s) :
    ⟪vertMean L s u, v⟫_ℂ = ⟪u, vertMean L s v⟫_ℂ := by
  refine (hasSum_inner (vertMean L s u) v).unique ?_
  convert hasSum_inner u (vertMean L s v) using 2 with k
  simp only [vertMean_coeff]; split_ifs <;> simp
theorem inner_vertMean_vertOsc (L : Fin 2 → ℝ) (s : ℝ) (u v : PeriodicBoxSobolev L s) :
    ⟪vertMean L s u, vertOsc L s v⟫_ℂ = 0 := by
  rw [inner_vertMean_left, vertMean_vertOsc, inner_zero_right]

/-- Orthogonal Pythagoras identity `‖u‖^2 = ‖horizMean u‖^2 + ‖horizOsc u‖^2`. -/
theorem norm_sq_eq_horizMean_add_horizOsc (L : Fin 2 → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L s) :
    ‖u‖ ^ 2 = ‖horizMean L s u‖ ^ 2 + ‖horizOsc L s u‖ ^ 2 := by
  conv_lhs => rw [show u = horizMean L s u + horizOsc L s u by rw [horizOsc_def]; abel]
  rw [@norm_add_sq ℂ, inner_horizMean_horizOsc, map_zero, MulZeroClass.mul_zero, add_zero]
/-- Orthogonal Pythagoras identity `‖u‖^2 = ‖vertMean u‖^2 + ‖vertOsc u‖^2`. -/
theorem norm_sq_eq_vertMean_add_vertOsc (L : Fin 2 → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L s) :
    ‖u‖ ^ 2 = ‖vertMean L s u‖ ^ 2 + ‖vertOsc L s u‖ ^ 2 := by
  conv_lhs => rw [show u = vertMean L s u + vertOsc L s u by rw [vertOsc_def]; abel]
  rw [@norm_add_sq ℂ, inner_vertMean_vertOsc, map_zero, MulZeroClass.mul_zero, add_zero]

theorem norm_horizMean_le (L : Fin 2 → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L s) :
    ‖horizMean L s u‖ ≤ ‖u‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 <| by
    rw [norm_sq_eq_horizMean_add_horizOsc L s u]; exact le_add_of_nonneg_right (sq_nonneg _)
theorem norm_horizOsc_le (L : Fin 2 → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L s) :
    ‖horizOsc L s u‖ ≤ ‖u‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 <| by
    rw [norm_sq_eq_horizMean_add_horizOsc L s u]; exact le_add_of_nonneg_left (sq_nonneg _)
theorem norm_vertMean_le (L : Fin 2 → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L s) :
    ‖vertMean L s u‖ ≤ ‖u‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 <| by
    rw [norm_sq_eq_vertMean_add_vertOsc L s u]; exact le_add_of_nonneg_right (sq_nonneg _)
theorem norm_vertOsc_le (L : Fin 2 → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L s) :
    ‖vertOsc L s u‖ ≤ ‖u‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 <| by
    rw [norm_sq_eq_vertMean_add_vertOsc L s u]; exact le_add_of_nonneg_left (sq_nonneg _)

theorem IsReal.horizMean {L : Fin 2 → ℝ} {s : ℝ} {u : PeriodicBoxSobolev L s} (hu : IsReal u) :
    IsReal (PeriodicBox.horizMean L s u) := by
  rw [isReal_iff_coeff] at hu ⊢; intro k
  simp only [horizMean_coeff, Pi.neg_apply, neg_eq_zero]; split_ifs <;> simp [hu k]
theorem IsReal.horizOsc {L : Fin 2 → ℝ} {s : ℝ} {u : PeriodicBoxSobolev L s} (hu : IsReal u) :
    IsReal (PeriodicBox.horizOsc L s u) := by rw [horizOsc_def]; exact hu.sub hu.horizMean
theorem IsReal.vertMean {L : Fin 2 → ℝ} {s : ℝ} {u : PeriodicBoxSobolev L s} (hu : IsReal u) :
    IsReal (PeriodicBox.vertMean L s u) := by
  rw [isReal_iff_coeff] at hu ⊢; intro k
  simp only [vertMean_coeff, Pi.neg_apply, neg_eq_zero]; split_ifs <;> simp [hu k]
theorem IsReal.vertOsc {L : Fin 2 → ℝ} {s : ℝ} {u : PeriodicBoxSobolev L s} (hu : IsReal u) :
    IsReal (PeriodicBox.vertOsc L s u) := by rw [vertOsc_def]; exact hu.sub hu.vertMean

theorem horizMean_inclusion (L : Fin 2 → ℝ) {t s : ℝ} (h : t ≤ s) (u : PeriodicBoxSobolev L s) :
    PeriodicBox.inclusion h (horizMean L s u) = horizMean L t (PeriodicBox.inclusion h u) := by
  ext k; simp
theorem horizOsc_inclusion (L : Fin 2 → ℝ) {t s : ℝ} (h : t ≤ s) (u : PeriodicBoxSobolev L s) :
    PeriodicBox.inclusion h (horizOsc L s u) = horizOsc L t (PeriodicBox.inclusion h u) := by
  ext k; simp
theorem vertMean_inclusion (L : Fin 2 → ℝ) {t s : ℝ} (h : t ≤ s) (u : PeriodicBoxSobolev L s) :
    PeriodicBox.inclusion h (vertMean L s u) = vertMean L t (PeriodicBox.inclusion h u) := by
  ext k; simp
theorem vertOsc_inclusion (L : Fin 2 → ℝ) {t s : ℝ} (h : t ≤ s) (u : PeriodicBoxSobolev L s) :
    PeriodicBox.inclusion h (vertOsc L s u) = vertOsc L t (PeriodicBox.inclusion h u) := by
  ext k; simp

@[simp] theorem horizMean_partialDeriv_zero (L : Fin 2 → ℝ) (s : ℝ)
    (u : PeriodicBoxSobolev L (s + 1)) : horizMean L s (partialDeriv L 0 s u) = 0 := by
  ext k; simp only [horizMean_coeff, partialDeriv_coeff, zero_coeff]
  split_ifs with hk <;> [simp [freq_def, hk]; rfl]
@[simp] theorem partialDeriv_zero_horizMean (L : Fin 2 → ℝ) (s : ℝ)
    (u : PeriodicBoxSobolev L (s + 1)) : partialDeriv L 0 s (horizMean L (s + 1) u) = 0 := by
  ext k; simp only [partialDeriv_coeff, horizMean_coeff, zero_coeff]
  split_ifs with hk <;> simp [freq_def, hk]
theorem partialDeriv_zero_horizOsc (L : Fin 2 → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L (s + 1)) :
    partialDeriv L 0 s (horizOsc L (s + 1) u) = partialDeriv L 0 s u := by
  rw [horizOsc_def, map_sub, partialDeriv_zero_horizMean, sub_zero]
theorem horizMean_partialDeriv_one (L : Fin 2 → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L (s + 1)) :
    horizMean L s (partialDeriv L 1 s u) = partialDeriv L 1 s (horizMean L (s + 1) u) := by
  ext k; simp only [horizMean_coeff, partialDeriv_coeff]; split_ifs <;> simp
theorem horizOsc_partialDeriv_one (L : Fin 2 → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L (s + 1)) :
    horizOsc L s (partialDeriv L 1 s u) = partialDeriv L 1 s (horizOsc L (s + 1) u) := by
  ext k; simp only [horizOsc_coeff, partialDeriv_coeff]; split_ifs <;> simp
@[simp] theorem vertMean_partialDeriv_one (L : Fin 2 → ℝ) (s : ℝ)
    (u : PeriodicBoxSobolev L (s + 1)) : vertMean L s (partialDeriv L 1 s u) = 0 := by
  ext k; simp only [vertMean_coeff, partialDeriv_coeff, zero_coeff]
  split_ifs with hk <;> [simp [freq_def, hk]; rfl]
@[simp] theorem partialDeriv_one_vertMean (L : Fin 2 → ℝ) (s : ℝ)
    (u : PeriodicBoxSobolev L (s + 1)) : partialDeriv L 1 s (vertMean L (s + 1) u) = 0 := by
  ext k; simp only [partialDeriv_coeff, vertMean_coeff, zero_coeff]
  split_ifs with hk <;> simp [freq_def, hk]
theorem partialDeriv_one_vertOsc (L : Fin 2 → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L (s + 1)) :
    partialDeriv L 1 s (vertOsc L (s + 1) u) = partialDeriv L 1 s u := by
  rw [vertOsc_def, map_sub, partialDeriv_one_vertMean, sub_zero]
theorem vertMean_partialDeriv_zero (L : Fin 2 → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L (s + 1)) :
    vertMean L s (partialDeriv L 0 s u) = partialDeriv L 0 s (vertMean L (s + 1) u) := by
  ext k; simp only [vertMean_coeff, partialDeriv_coeff]; split_ifs <;> simp
theorem vertOsc_partialDeriv_zero (L : Fin 2 → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L (s + 1)) :
    vertOsc L s (partialDeriv L 0 s u) = partialDeriv L 0 s (vertOsc L (s + 1) u) := by
  ext k; simp only [vertOsc_coeff, partialDeriv_coeff]; split_ifs <;> simp
theorem horizMean_vertMean_comm (L : Fin 2 → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L s) :
    horizMean L s (vertMean L s u) = vertMean L s (horizMean L s u) := by
  ext k; simp only [horizMean_coeff, vertMean_coeff]
  by_cases h0 : k 0 = 0 <;> by_cases h1 : k 1 = 0 <;> simp [h0, h1]

/-! #### Physical Fubini Integral Identities for `horizMean` and `vertMean` -/

private lemma boxChar_two_split (a b : Fin 2 → ℝ) (k : Fin 2 → ℤ) (x : Fin 2 → ℝ) :
    boxChar a b k x =
      Complex.exp (Complex.I * ((freq (fun j ↦ b j - a j) k 0 * (x 0 - a 0) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((freq (fun j ↦ b j - a j) k 1 * (x 1 - a 1) : ℝ) : ℂ)) := by
  rw [boxChar_def, Fin.sum_univ_two, Complex.ofReal_add, _root_.mul_add, Complex.exp_add]

private lemma intervalIntegral_exp_freq {a₀ b₀ : ℝ} (hab : a₀ < b₀) (m : ℤ) :
    ∫ y in a₀..b₀, Complex.exp (Complex.I *
        (((2 * Real.pi * (m : ℝ) / (b₀ - a₀)) * (y - a₀) : ℝ) : ℂ)) =
      if m = 0 then ((b₀ - a₀ : ℝ) : ℂ) else 0 := by
  have hL : b₀ - a₀ ≠ 0 := (sub_pos.2 hab).ne'
  split_ifs with hm
  · subst hm; simp
  · have hLc : (b₀ : ℂ) - (a₀ : ℂ) ≠ 0 := by exact_mod_cast hL
    set c : ℂ := Complex.I * ((2 * Real.pi * (m : ℝ) / (b₀ - a₀) : ℝ) : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero <| Complex.ofReal_ne_zero.2 <|
      div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.2 hm)) hL
    have hderiv (y : ℝ) : HasDerivAt (fun t : ℝ ↦ c⁻¹ * Complex.exp (c * ((t - a₀ : ℝ) : ℂ)))
        (Complex.exp (Complex.I *
          (((2 * Real.pi * (m : ℝ) / (b₀ - a₀)) * (y - a₀) : ℝ) : ℂ))) y := by
      have hg : HasDerivAt (fun t : ℝ ↦ c * ((t - a₀ : ℝ) : ℂ)) c y := by
        simpa [c] using (((hasDerivAt_id y).sub_const a₀).ofReal_comp).const_mul c
      convert (hg.cexp).const_mul c⁻¹ using 1
      rw [_root_.mul_comm _ c, ← _root_.mul_assoc, inv_mul_cancel₀ hc, one_mul]
      congr 1; simp [c]; ring
    have hint : IntervalIntegrable (fun y ↦ Complex.exp (Complex.I *
        (((2 * Real.pi * (m : ℝ) / (b₀ - a₀)) * (y - a₀) : ℝ) : ℂ))) volume a₀ b₀ :=
      (Complex.continuous_exp.comp <| continuous_const.mul <| Complex.continuous_ofReal.comp <|
        continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a₀ b₀
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hderiv y) hint]
    have hb : Complex.exp (c * ((b₀ - a₀ : ℝ) : ℂ)) = 1 := by
      have harg : c * ((b₀ - a₀ : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [c]; push_cast; field_simp [hLc]
      rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I m
    have ha : Complex.exp (c * ((a₀ - a₀ : ℝ) : ℂ)) = 1 := by simp
    change c⁻¹ * Complex.exp (c * ((b₀ - a₀ : ℝ) : ℂ)) -
      c⁻¹ * Complex.exp (c * ((a₀ - a₀ : ℝ) : ℂ)) = 0
    rw [hb, ha, sub_self]

private lemma intervalIntegral_conj_exp_freq {a₀ b₀ : ℝ} (hab : a₀ < b₀) (m : ℤ) :
    ∫ y in a₀..b₀, starRingEnd ℂ (Complex.exp (Complex.I *
        (((2 * Real.pi * (m : ℝ) / (b₀ - a₀)) * (y - a₀) : ℝ) : ℂ))) =
      if m = 0 then ((b₀ - a₀ : ℝ) : ℂ) else 0 := by
  have heq : (fun y ↦ starRingEnd ℂ (Complex.exp (Complex.I *
      (((2 * Real.pi * (m : ℝ) / (b₀ - a₀)) * (y - a₀) : ℝ) : ℂ)))) =
      fun y ↦ Complex.exp (Complex.I *
        (((2 * Real.pi * ((-m : ℤ) : ℝ) / (b₀ - a₀)) * (y - a₀) : ℝ) : ℂ)) := by
    ext y; rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Int.cast_neg]; push_cast; ring
  rw [heq, intervalIntegral_exp_freq hab (-m)]; simp only [neg_eq_zero]

private lemma eval_coordMean_tsum_aux {a₀ b₀ : ℝ} (hab : a₀ < b₀) {L : Fin 2 → ℝ} {s : ℝ}
    (hs : (2 : ℕ) / 2 < s) (u : PeriodicBoxSobolev L s) (f : (Fin 2 → ℤ) → ℝ → ℂ)
    (hf_cont : ∀ k, Continuous (f k)) (hf_norm : ∀ k y, ‖f k y‖ = ‖u.coeff k‖) :
    ∫ y in a₀..b₀, ∑' k : Fin 2 → ℤ, f k y = ∑' k : Fin 2 → ℤ, ∫ y in a₀..b₀, f k y := by
  rw [intervalIntegral.integral_of_le hab.le]
  let μ : Measure ℝ := volume.restrict (Set.Ioc a₀ b₀)
  have : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hF_int (k : Fin 2 → ℤ) : Integrable (f k) μ :=
    Integrable.of_bound (hf_cont k).aestronglyMeasurable ‖u.coeff k‖
      (Eventually.of_forall fun y ↦ (hf_norm k y).le)
  have hF_sum : Summable fun k ↦ ∫ y, ‖f k y‖ ∂μ := by
    have hnorm (k : Fin 2 → ℤ) : ∫ y, ‖f k y‖ ∂μ = ‖u.coeff k‖ * μ.real Set.univ := by
      simp_rw [hf_norm k, integral_const, smul_eq_mul, _root_.mul_comm]
    simpa only [hnorm] using (summable_norm_coeff hs u).mul_right (μ.real Set.univ)
  simpa only [intervalIntegral.integral_of_le hab.le] using
    (integral_tsum_of_summable_integral_norm hF_int hF_sum).symm

/-- Physical horizontal averaging identity for `eval a b u` (`1 < s`). -/
theorem eval_horizMean_eq_intervalIntegral (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j)
    {s : ℝ} (hs : 1 < s) (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) (x : Fin 2 → ℝ) :
    PeriodicBox.eval a b (horizMean (fun j ↦ b j - a j) s u) x =
      ((b 0 - a 0 : ℝ) : ℂ)⁻¹ * ∫ y in a 0..b 0, PeriodicBox.eval a b u ![y, x 1] := by
  have hs2 : (2 : ℕ) / 2 < s := by norm_num; exact hs
  have hL0 : ((b 0 - a 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sub_pos.2 (hab 0)).ne'
  let F : (Fin 2 → ℤ) → ℝ → ℂ := fun k y ↦ u.coeff k * boxChar a b k ![y, x 1]
  rw [show (fun y ↦ eval a b u ![y, x 1]) = fun y ↦ ∑' k, F k y from
    funext fun y ↦ eval_def a b u ![y, x 1], eval_coordMean_tsum_aux (hab 0) hs2 u F
    (fun k ↦ continuous_const.mul ((continuous_boxChar a b k).comp
      (continuous_pi <| Fin.forall_fin_two.2 ⟨continuous_id, continuous_const⟩)))
    (fun k y ↦ by simp [F]), ← tsum_mul_left, eval_def]
  refine tsum_congr fun k ↦ ?_
  have hterm : (∫ y in a 0..b 0, F k y) = u.coeff k *
      Complex.exp (Complex.I * ((freq (fun j ↦ b j - a j) k 1 * (x 1 - a 1) : ℝ) : ℂ)) *
      ∫ y in a 0..b 0, Complex.exp (Complex.I *
        (((2 * Real.pi * (k 0 : ℝ) / (b 0 - a 0)) * (y - a 0) : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp only [F]; rw [boxChar_two_split, freq_of_pos (j := 0) (sub_pos.2 (hab 0)) k]; simp; ring
  rw [hterm, intervalIntegral_exp_freq (hab 0) (k 0), horizMean_coeff]
  split_ifs with hk
  · rw [boxChar_two_split, freq_of_pos (j := 0) (sub_pos.2 (hab 0)) k, hk]
    simp only [Int.cast_zero, MulZeroClass.mul_zero, zero_div, MulZeroClass.zero_mul,
      Complex.ofReal_zero, Complex.exp_zero, one_mul]; field_simp [hL0]
  · simp

/-- Physical vertical averaging identity for `eval a b u` (`1 < s`). -/
theorem eval_vertMean_eq_intervalIntegral (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j)
    {s : ℝ} (hs : 1 < s) (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) (x : Fin 2 → ℝ) :
    PeriodicBox.eval a b (vertMean (fun j ↦ b j - a j) s u) x =
      ((b 1 - a 1 : ℝ) : ℂ)⁻¹ * ∫ y in a 1..b 1, PeriodicBox.eval a b u ![x 0, y] := by
  have hs2 : (2 : ℕ) / 2 < s := by norm_num; exact hs
  have hL1 : ((b 1 - a 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sub_pos.2 (hab 1)).ne'
  let F : (Fin 2 → ℤ) → ℝ → ℂ := fun k y ↦ u.coeff k * boxChar a b k ![x 0, y]
  rw [show (fun y ↦ eval a b u ![x 0, y]) = fun y ↦ ∑' k, F k y from
    funext fun y ↦ eval_def a b u ![x 0, y], eval_coordMean_tsum_aux (hab 1) hs2 u F
    (fun k ↦ continuous_const.mul ((continuous_boxChar a b k).comp
      (continuous_pi <| Fin.forall_fin_two.2 ⟨continuous_const, continuous_id⟩)))
    (fun k y ↦ by simp [F]), ← tsum_mul_left, eval_def]
  refine tsum_congr fun k ↦ ?_
  have hterm : (∫ y in a 1..b 1, F k y) = u.coeff k *
      Complex.exp (Complex.I * ((freq (fun j ↦ b j - a j) k 0 * (x 0 - a 0) : ℝ) : ℂ)) *
      ∫ y in a 1..b 1, Complex.exp (Complex.I *
        (((2 * Real.pi * (k 1 : ℝ) / (b 1 - a 1)) * (y - a 1) : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp only [F]; rw [boxChar_two_split, freq_of_pos (j := 1) (sub_pos.2 (hab 1)) k]; simp; ring
  rw [hterm, intervalIntegral_exp_freq (hab 1) (k 1), vertMean_coeff]
  split_ifs with hk
  · rw [boxChar_two_split, freq_of_pos (j := 1) (sub_pos.2 (hab 1)) k, hk]
    simp only [Int.cast_zero, MulZeroClass.mul_zero, zero_div, MulZeroClass.zero_mul,
      Complex.ofReal_zero, Complex.exp_zero, mul_one]; field_simp [hL1]
  · simp

private lemma measurePreserving_finTwoArrow_box (a b : Fin 2 → ℝ) :
    MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)
      (volume.restrict (boxDomain a b))
      ((volume.restrict (Set.Ioo (a 0) (b 0))).prod (volume.restrict (Set.Ioo (a 1) (b 1)))) := by
  have hpre : (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) → ℝ × ℝ) ⁻¹'
      (Set.Ioo (a 0) (b 0) ×ˢ Set.Ioo (a 1) (b 1)) = boxDomain a b := by
    ext x; simp [mem_boxDomain, Fin.forall_fin_two]
  have hmp := (volume_preserving_finTwoArrow ℝ).restrict_preimage_emb
    MeasurableEquiv.finTwoArrow.measurableEmbedding (Set.Ioo (a 0) (b 0) ×ˢ Set.Ioo (a 1) (b 1))
  rwa [hpre, Measure.volume_eq_prod, ← Measure.prod_restrict] at hmp

private lemma finTwoArrow_symm_eq (y z : ℝ) :
    (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ).symm (y, z) = ![y, z] := by
  ext j; fin_cases j <;> rfl

private lemma memLp_prod_snd_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₀ : Measure α) (μ₁ : Measure β) [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    {G : α × β → ℂ} (hG : MemLp G 2 (μ₀.prod μ₁)) (c : ℂ) :
    MemLp (fun p : α × β ↦ c * ∫ y, G (y, p.2) ∂μ₀) 2 (μ₀.prod μ₁) := by
  have hG_meas := hG.aestronglyMeasurable
  have h_meas : AEStronglyMeasurable (fun p : α × β ↦ c * ∫ y, G (y, p.2) ∂μ₀) (μ₀.prod μ₁) :=
    ((hG_meas.prod_swap.integral_prod_right').const_mul c).comp_snd
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top h_meas]
  simp only [ENNReal.toReal_ofNat]; refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
  rw [lintegral_prod_symm _ (h_meas.eNorm.pow_const _)]
  have hpt : ∀ᵐ x₁ ∂μ₁, ‖c * ∫ y, G (y, x₁) ∂μ₀‖ₑ ^ (2 : ℝ) ≤
      ‖c‖ₑ ^ (2 : ℝ) * (μ₀ Set.univ * ∫⁻ y, ‖G (y, x₁)‖ₑ ^ (2 : ℝ) ∂μ₀) := by
    filter_upwards [hG_meas.prodMk_right] with x₁ hx₁
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ₀ Real.HolderConjugate.two_two
      (f := fun _ ↦ (1 : ℝ≥0∞)) (g := fun y ↦ ‖G (y, x₁)‖ₑ) aemeasurable_const hx₁.eNorm
    simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const] at hcs
    have h2 : (∫⁻ y, ‖G (y, x₁)‖ₑ ∂μ₀) ^ (2 : ℝ) ≤
        μ₀ Set.univ * ∫⁻ y, ‖G (y, x₁)‖ₑ ^ (2 : ℝ) ∂μ₀ := by
      have hr := ENNReal.rpow_le_rpow hcs (zero_le_two : (0 : ℝ) ≤ 2)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (zero_le_two : (0 : ℝ) ≤ 2),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hr; simpa using hr
    have hmul : ‖c * ∫ y, G (y, x₁) ∂μ₀‖ₑ ^ (2 : ℝ) ≤
        ‖c‖ₑ ^ (2 : ℝ) * (∫⁻ y, ‖G (y, x₁)‖ₑ ∂μ₀) ^ (2 : ℝ) := by
      rw [eNorm_mul, ← ENNReal.mul_rpow_of_nonneg _ _ (zero_le_two : (0 : ℝ) ≤ 2)]
      exact ENNReal.rpow_le_rpow
        (mul_le_mul_of_nonneg_left (eNorm_integral_le_lintegral_eNorm _) bot_le)
        (zero_le_two : (0 : ℝ) ≤ 2)
    exact hmul.trans (mul_le_mul_of_nonneg_left h2 bot_le)
  have hG_lt : (∫⁻ p, ‖G p‖ₑ ^ (2 : ℝ) ∂(μ₀.prod μ₁)) < ⊤ := by
    have h := hG.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hG_meas] at h
    simp only [ENNReal.toReal_ofNat] at h
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h; exact lt_irrefl ⊤ h
  have h1 : (∫⁻ x₁, ‖c * ∫ y, G (y, x₁) ∂μ₀‖ₑ ^ (2 : ℝ) ∂μ₁) ≤
      (‖c‖ₑ ^ (2 : ℝ) * μ₀ Set.univ) * ∫⁻ p, ‖G p‖ₑ ^ (2 : ℝ) ∂(μ₀.prod μ₁) := by
    refine (lintegral_mono_ae hpt).trans_eq ?_
    rw [lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ (by finiteness),
      ← lintegral_prod_symm _ (hG_meas.eNorm.pow_const _), ← _root_.mul_assoc]
  simp only [lintegral_const]; rw [lintegral_mul_const' _ _ (MeasureTheory.measure_ne_top μ₀ _)]
  exact (mul_le_mul_of_nonneg_right h1 bot_le).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by finiteness) hG_lt) (measure_lt_top μ₀ _))

private lemma integrable_mul_char_prod {μ : Measure (ℝ × ℝ)} {H : ℝ × ℝ → ℂ} (hH : Integrable H μ)
    (e0 e1 : ℝ → ℂ) (he0 : Continuous e0) (he1 : Continuous e1)
    (hb0 : ∀ x, ‖e0 x‖ = 1) (hb1 : ∀ x, ‖e1 x‖ = 1) :
    Integrable (fun p : ℝ × ℝ ↦ H p * (starRingEnd ℂ (e0 p.1) * starRingEnd ℂ (e1 p.2))) μ :=
  hH.mul_bdd (c := 1)
    ((Complex.continuous_conj.comp (he0.comp continuous_fst)).mul
      (Complex.continuous_conj.comp (he1.comp continuous_snd))).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ by simp [hb0, hb1])

private lemma integral_prod_avg_left (μ₀ μ₁ : Measure ℝ) [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    {G : ℝ × ℝ → ℂ} {c L₀ : ℂ} (hLc : L₀ * c = 1)
    {P : Prop} [Decidable P] (e0 e1 : ℝ → ℂ)
    (he0_int : ∫ x₀, starRingEnd ℂ (e0 x₀) ∂μ₀ = if P then L₀ else 0)
    (he0_one : P → ∀ y, starRingEnd ℂ (e0 y) = 1)
    (hΦ : Integrable (fun p : ℝ × ℝ ↦
      (c * ∫ y, G (y, p.2) ∂μ₀) * (starRingEnd ℂ (e0 p.1) * starRingEnd ℂ (e1 p.2))) (μ₀.prod μ₁))
    (hGΦ : Integrable (fun p : ℝ × ℝ ↦
      G p * (starRingEnd ℂ (e0 p.1) * starRingEnd ℂ (e1 p.2))) (μ₀.prod μ₁)) :
    (∫ p : ℝ × ℝ, (c * ∫ y, G (y, p.2) ∂μ₀) * (starRingEnd ℂ (e0 p.1) * starRingEnd ℂ (e1 p.2))
      ∂(μ₀.prod μ₁)) =
      if P then ∫ p : ℝ × ℝ, G p * (starRingEnd ℂ (e0 p.1) * starRingEnd ℂ (e1 p.2))
        ∂(μ₀.prod μ₁) else 0 := by
  have hinner (x₀ : ℝ) :
      (∫ x₁, (c * ∫ y, G (y, x₁) ∂μ₀) * (starRingEnd ℂ (e0 x₀) * starRingEnd ℂ (e1 x₁)) ∂μ₁) =
        starRingEnd ℂ (e0 x₀) *
          ∫ x₁, (c * ∫ y, G (y, x₁) ∂μ₀) * starRingEnd ℂ (e1 x₁) ∂μ₁ := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun x₁ ↦ by ring)
  rw [integral_prod _ hΦ]; simp_rw [hinner, integral_mul_const, he0_int]
  split_ifs with hP
  · rw [← integral_const_mul]
    have hstep : (∫ x₁, L₀ * ((c * ∫ y, G (y, x₁) ∂μ₀) * starRingEnd ℂ (e1 x₁)) ∂μ₁) =
        ∫ x₁, ∫ y, G (y, x₁) * (starRingEnd ℂ (e0 y) * starRingEnd ℂ (e1 x₁)) ∂μ₀ ∂μ₁ := by
      refine integral_congr_ae (Eventually.of_forall fun x₁ ↦ ?_); dsimp only
      rw [show L₀ * ((c * ∫ y, G (y, x₁) ∂μ₀) * starRingEnd ℂ (e1 x₁)) =
          (L₀ * c) * ((∫ y, G (y, x₁) ∂μ₀) * starRingEnd ℂ (e1 x₁)) by ring,
        hLc, one_mul, ← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by
        dsimp only; rw [he0_one hP y, one_mul])
    rw [hstep, ← integral_prod_symm _ hGΦ]
  · simp

private lemma toL2_ae_eq_of_boxFourierCoeff_eq (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j)
    (v : PeriodicBoxSobolev (fun j ↦ b j - a j) 0) {H : (Fin 2 → ℝ) → ℂ}
    (hH_mem : MemLp H 2 (volume.restrict (boxDomain a b)))
    (hcoeff : ∀ k, boxFourierCoeff a b H k = v.coeff k) :
    (PeriodicBox.toL2 a b hab v : (Fin 2 → ℝ) → ℂ) =ᵐ[volume.restrict (boxDomain a b)] H := by
  have hL2 : PeriodicBox.toL2 a b hab v = hH_mem.toLp H := by
    apply (PeriodicBox.toL2 a b hab).symm.injective; ext k
    rw [LinearIsometryEquiv.symm_apply_apply, toL2_symm_coeff, ← hcoeff k,
      boxFourierCoeff_def, boxFourierCoeff_def]
    congr 1; exact integral_congr_ae (hH_mem.coeFn_toLp.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hL2]; exact hH_mem.coeFn_toLp

private lemma continuous_exp_freq (a₀ b₀ : ℝ) (m : ℤ) : Continuous (fun y : ℝ ↦
    Complex.exp (Complex.I * (((2 * Real.pi * (m : ℝ) / (b₀ - a₀)) * (y - a₀) : ℝ) : ℂ))) :=
  Complex.continuous_exp.comp <| continuous_const.mul <| Complex.continuous_ofReal.comp <|
    continuous_const.mul (continuous_id.sub continuous_const)

private lemma norm_exp_freq (a₀ b₀ : ℝ) (m : ℤ) (y : ℝ) :
    ‖Complex.exp (Complex.I * (((2 * Real.pi * (m : ℝ) / (b₀ - a₀)) * (y - a₀) : ℝ) : ℂ))‖ = 1 := by
  rw [_root_.mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

/-- Physical horizontal averaging identity for `toL2` at `s = 0` via Fourier coefficients. -/
theorem toL2_horizMean_ae_eq_intervalIntegral (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) 0) :
    (PeriodicBox.toL2 a b hab (horizMean (fun j ↦ b j - a j) 0 u) : (Fin 2 → ℝ) → ℂ) =ᵐ[
      volume.restrict (boxDomain a b)]
      fun x ↦ ((b 0 - a 0 : ℝ) : ℂ)⁻¹ *
        ∫ y in a 0..b 0, (PeriodicBox.toL2 a b hab u) ![y, x 1] := by
  let μ := volume.restrict (boxDomain a b)
  let μ₀ := volume.restrict (Set.Ioo (a 0) (b 0)); let μ₁ := volume.restrict (Set.Ioo (a 1) (b 1))
  have : IsFiniteMeasure μ := isFiniteMeasure_boxDomain hab
  have : IsFiniteMeasure μ₀ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μ₁ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e μ (μ₀.prod μ₁) := measurePreserving_finTwoArrow_box a b
  let G : (Fin 2 → ℝ) → ℂ := PeriodicBox.toL2 a b hab u
  let G' : ℝ × ℝ → ℂ := fun p ↦ G (e.symm p)
  have hG'_mem : MemLp G' 2 (μ₀.prod μ₁) := (Lp.memLp _).comp_measurePreserving hmp.symm
  let c₀ : ℂ := ((b 0 - a 0 : ℝ) : ℂ)⁻¹
  have hH'_mem := memLp_prod_snd_integral μ₀ μ₁ hG'_mem c₀
  let H : (Fin 2 → ℝ) → ℂ := fun x ↦ c₀ * ∫ y, G' (y, (e x).2) ∂μ₀
  have hH_mem : MemLp H 2 μ := hH'_mem.comp_measurePreserving hmp
  have hH_eq (x : Fin 2 → ℝ) : H x = c₀ * ∫ y in a 0..b 0, G ![y, x 1] := by
    simp only [H, e, MeasurableEquiv.finTwoArrow_apply]
    rw [intervalIntegral.integral_of_le (hab 0).le, integral_Ioc_eq_integral_Ioo]; congr 1
  refine (toL2_ae_eq_of_boxFourierCoeff_eq a b hab _ hH_mem fun k ↦ ?_).trans
    (Eventually.of_forall hH_eq)
  rw [boxFourierCoeff_def, ← hmp.symm.integral_comp'
    (g := fun x ↦ H x * starRingEnd ℂ (boxChar a b k x))]
  let e0 : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I *
    (((2 * Real.pi * (k 0 : ℝ) / (b 0 - a 0)) * (y - a 0) : ℝ) : ℂ))
  let e1 : ℝ → ℂ := fun z ↦ Complex.exp (Complex.I *
    (((2 * Real.pi * (k 1 : ℝ) / (b 1 - a 1)) * (z - a 1) : ℝ) : ℂ))
  have hsplit (p : ℝ × ℝ) : starRingEnd ℂ (boxChar a b k (e.symm p)) =
      starRingEnd ℂ (e0 p.1) * starRingEnd ℂ (e1 p.2) := by
    rw [← Prod.eta p, finTwoArrow_symm_eq, boxChar_two_split, map_mul,
      freq_of_pos (j := 0) (sub_pos.2 (hab 0)) k, freq_of_pos (j := 1) (sub_pos.2 (hab 1)) k]
    simp [e0, e1]
  have he0_int : (∫ x₀, starRingEnd ℂ (e0 x₀) ∂μ₀) =
      if k 0 = 0 then ((b 0 - a 0 : ℝ) : ℂ) else 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hab 0).le]
    exact intervalIntegral_conj_exp_freq (hab 0) (k 0)
  have hc0 : ((b 0 - a 0 : ℝ) : ℂ) * c₀ = 1 :=
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (sub_pos.2 (hab 0)).ne')
  have hΦ := integrable_mul_char_prod (hH'_mem.integrable one_le_two) e0 e1
    (continuous_exp_freq (a 0) (b 0) (k 0)) (continuous_exp_freq (a 1) (b 1) (k 1))
    (norm_exp_freq (a 0) (b 0) (k 0)) (norm_exp_freq (a 1) (b 1) (k 1))
  have hGΦ := integrable_mul_char_prod (hG'_mem.integrable one_le_two) e0 e1
    (continuous_exp_freq (a 0) (b 0) (k 0)) (continuous_exp_freq (a 1) (b 1) (k 1))
    (norm_exp_freq (a 0) (b 0) (k 0)) (norm_exp_freq (a 1) (b 1) (k 1))
  have hce :
      (∫ p, H (e.symm p) * starRingEnd ℂ (boxChar a b k (e.symm p)) ∂(μ₀.prod μ₁)) =
        ∫ p, (c₀ * ∫ y, G' (y, p.2) ∂μ₀) * (starRingEnd ℂ (e0 p.1) * starRingEnd ℂ (e1 p.2))
          ∂(μ₀.prod μ₁) :=
    integral_congr_ae (Eventually.of_forall fun p ↦ by simp only [H, e.apply_symm_apply, hsplit])
  rw [hce, integral_prod_avg_left μ₀ μ₁ hc0 e0 e1 he0_int (fun hk y ↦ by simp [e0, hk]) hΦ hGΦ,
    horizMean_coeff]
  split_ifs with hk
  · have hback : (∫ p, G' p * (starRingEnd ℂ (e0 p.1) * starRingEnd ℂ (e1 p.2)) ∂(μ₀.prod μ₁)) =
        ∫ x, G x * starRingEnd ℂ (boxChar a b k x) ∂μ := by
      rw [← hmp.symm.integral_comp' (g := fun x ↦ G x * starRingEnd ℂ (boxChar a b k x))]
      exact integral_congr_ae (Eventually.of_forall fun p ↦ by dsimp only [G']; rw [hsplit p])
    rw [hback, ← boxFourierCoeff_def, boxFourierCoeff_toL2 a b hab u k]
  · simp

private def swapBoxEquiv : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) :=
  (MeasurableEquiv.finTwoArrow.trans MeasurableEquiv.prodComm).trans
    MeasurableEquiv.finTwoArrow.symm
private lemma swapBoxEquiv_apply (x : Fin 2 → ℝ) : swapBoxEquiv x = ![x 1, x 0] := by
  ext j; fin_cases j <;> rfl
private lemma measurePreserving_swapBoxEquiv (a b : Fin 2 → ℝ) :
    MeasurePreserving swapBoxEquiv (volume.restrict (boxDomain a b))
      (volume.restrict (boxDomain ![a 1, a 0] ![b 1, b 0])) := by
  have hs_mp : MeasurePreserving swapBoxEquiv volume volume :=
    ((volume_preserving_finTwoArrow ℝ).symm.comp Measure.measurePreserving_swap).comp
      (volume_preserving_finTwoArrow ℝ)
  have hpre : swapBoxEquiv ⁻¹' boxDomain ![a 1, a 0] ![b 1, b 0] = boxDomain a b := by
    ext x; simp only [Set.mem_preimage, swapBoxEquiv_apply, mem_boxDomain, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; exact and_comm
  have hres := hs_mp.restrict_preimage_emb swapBoxEquiv.measurableEmbedding
    (boxDomain ![a 1, a 0] ![b 1, b 0])
  rwa [hpre] at hres

private def swapBoxSobolev (a b : Fin 2 → ℝ) (u : PeriodicBoxSobolev (fun j ↦ b j - a j) 0) :
    PeriodicBoxSobolev (fun j ↦ ![b 1, b 0] j - ![a 1, a 0] j) 0 where
  coeff k := u.coeff ![k 1, k 0]
  memℓp := by
    let σ : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) :=
      { toFun := fun k ↦ ![k 1, k 0], invFun := fun k ↦ ![k 1, k 0]
        left_inv := fun k ↦ by ext j; fin_cases j <;> rfl
        right_inv := fun k ↦ by ext j; fin_cases j <;> rfl }
    have hvol : boxVol (fun j ↦ ![b 1, b 0] j - ![a 1, a 0] j) =
        boxVol (fun j ↦ b j - a j) := by
      rw [boxVol_def, boxVol_def, Fin.prod_univ_two, Fin.prod_univ_two, _root_.mul_comm]; rfl
    have hfsq (k : Fin 2 → ℤ) :
        freqSq (fun j ↦ ![b 1, b 0] j - ![a 1, a 0] j) k = freqSq (fun j ↦ b j - a j) (σ k) := by
      rw [freqSq_def, freqSq_def, Fin.sum_univ_two, Fin.sum_univ_two, _root_.add_comm]
      simp [σ, freq_def]
    have hnw (k : Fin 2 → ℤ) : normWeight (fun j ↦ ![b 1, b 0] j - ![a 1, a 0] j) 0 k =
        normWeight (fun j ↦ b j - a j) 0 (σ k) := by
      simp [normWeight_def, sobolevWeight_def, hvol, hfsq]
    rw [memℓp_gen_iff (by norm_num)]
    have hu := (memℓp_gen_iff (by norm_num)).1 u.memℓp
    rw [← σ.summable_iff] at hu; convert hu using 1; ext k; simp [σ, hnw]

/-- Physical vertical averaging identity for `toL2` at `s = 0`. -/
theorem toL2_vertMean_ae_eq_intervalIntegral (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) 0) :
    (PeriodicBox.toL2 a b hab (vertMean (fun j ↦ b j - a j) 0 u) : (Fin 2 → ℝ) → ℂ) =ᵐ[
      volume.restrict (boxDomain a b)]
      fun x ↦ ((b 1 - a 1 : ℝ) : ℂ)⁻¹ *
        ∫ y in a 1..b 1, (PeriodicBox.toL2 a b hab u) ![x 0, y] := by
  let a' : Fin 2 → ℝ := ![a 1, a 0]; let b' : Fin 2 → ℝ := ![b 1, b 0]
  have hab' : ∀ j, a' j < b' j := Fin.forall_fin_two.2 ⟨hab 1, hab 0⟩
  have hmp := measurePreserving_swapBoxEquiv a b; let u' := swapBoxSobolev a b u
  have hvol : boxVol (fun j ↦ b' j - a' j) = boxVol (fun j ↦ b j - a j) := by
    rw [boxVol_def, boxVol_def, Fin.prod_univ_two, Fin.prod_univ_two, _root_.mul_comm]; rfl
  have htoL2_swap (v : PeriodicBoxSobolev (fun j ↦ b j - a j) 0)
      (v' : PeriodicBoxSobolev (fun j ↦ b' j - a' j) 0)
      (hv : ∀ k, v'.coeff k = v.coeff ![k 1, k 0]) :
      (fun x ↦ (PeriodicBox.toL2 a' b' hab' v' : (Fin 2 → ℝ) → ℂ) (swapBoxEquiv x)) =ᵐ[
        volume.restrict (boxDomain a b)] (PeriodicBox.toL2 a b hab v : (Fin 2 → ℝ) → ℂ) := by
    have hmem : MemLp (fun x ↦ (PeriodicBox.toL2 a' b' hab' v' : (Fin 2 → ℝ) → ℂ)
        (swapBoxEquiv x)) 2 (volume.restrict (boxDomain a b)) :=
      (Lp.memLp _).comp_measurePreserving hmp
    refine (toL2_ae_eq_of_boxFourierCoeff_eq a b hab v hmem fun k ↦ ?_).symm
    rw [boxFourierCoeff_def, hvol.symm]
    have hint : (∫ x, (PeriodicBox.toL2 a' b' hab' v' : (Fin 2 → ℝ) → ℂ) (swapBoxEquiv x) *
          starRingEnd ℂ (boxChar a b k x) ∂volume.restrict (boxDomain a b)) =
        ∫ x', (PeriodicBox.toL2 a' b' hab' v' : (Fin 2 → ℝ) → ℂ) x' *
          starRingEnd ℂ (boxChar a' b' ![k 1, k 0] x') ∂volume.restrict (boxDomain a' b') := by
      rw [← hmp.integral_comp' (g := fun x' ↦ (PeriodicBox.toL2 a' b' hab' v' : _ → ℂ) x' *
        starRingEnd ℂ (boxChar a' b' ![k 1, k 0] x'))]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have hchar : boxChar a' b' ![k 1, k 0] (swapBoxEquiv x) = boxChar a b k x := by
        rw [swapBoxEquiv_apply, boxChar_two_split, boxChar_two_split, _root_.mul_comm]; congr 1
        · congr 2; rw [freq_of_pos (j := 0) (sub_pos.2 (hab 0)),
            freq_of_pos (j := 1) (sub_pos.2 (hab' 1))]; simp [a', b']
        · congr 2; rw [freq_of_pos (j := 1) (sub_pos.2 (hab 1)),
            freq_of_pos (j := 0) (sub_pos.2 (hab' 0))]; simp [a', b']
      dsimp only; rw [hchar]
    rw [hint, ← boxFourierCoeff_def, boxFourierCoeff_toL2 a' b' hab' v' ![k 1, k 0], hv]
    congr 1; ext j; fin_cases j <;> rfl
  have h1 := htoL2_swap (vertMean (fun j ↦ b j - a j) 0 u) (horizMean (fun j ↦ b' j - a' j) 0 u')
    fun k ↦ by simp only [horizMean_coeff, vertMean_coeff]; rfl
  have h2 := hmp.quasiMeasurePreserving.ae_eq_comp
    (toL2_horizMean_ae_eq_intervalIntegral a' b' hab' u')
  have h3 := htoL2_swap u u' fun _ ↦ rfl
  have hsw : ∀ᵐ x' ∂volume.restrict (boxDomain a' b'),
      (PeriodicBox.toL2 a' b' hab' u' : (Fin 2 → ℝ) → ℂ) x' =
        (PeriodicBox.toL2 a b hab u : (Fin 2 → ℝ) → ℂ) ![x' 1, x' 0] := by
    filter_upwards [hmp.symm.quasiMeasurePreserving.ae_eq_comp h3] with x' hx'
    have hss : swapBoxEquiv (swapBoxEquiv.symm x') = x' := swapBoxEquiv.apply_symm_apply x'
    have hss2 : swapBoxEquiv.symm x' = ![x' 1, x' 0] := by
      calc swapBoxEquiv.symm x' = swapBoxEquiv (swapBoxEquiv (swapBoxEquiv.symm x')) := by
            rw [swapBoxEquiv_apply, swapBoxEquiv_apply]; ext j; fin_cases j <;> rfl
        _ = ![x' 1, x' 0] := by rw [hss, swapBoxEquiv_apply]
    dsimp only [Function.comp_def] at hx'; rw [hss, hss2] at hx'; exact hx'
  have hprod : ∀ᵐ p ∂((volume.restrict (Set.Ioo (a' 0) (b' 0))).prod
      (volume.restrict (Set.Ioo (a' 1) (b' 1)))),
      (PeriodicBox.toL2 a' b' hab' u' : (Fin 2 → ℝ) → ℂ) ![p.1, p.2] =
        (PeriodicBox.toL2 a b hab u : (Fin 2 → ℝ) → ℂ) ![p.2, p.1] := by
    have hmp' := (measurePreserving_finTwoArrow_box a' b').symm.quasiMeasurePreserving
    filter_upwards [hmp'.ae_eq_comp hsw] with p hp
    have hp' : (PeriodicBox.toL2 a' b' hab' u' : (Fin 2 → ℝ) → ℂ)
        (MeasurableEquiv.finTwoArrow.symm p) = (PeriodicBox.toL2 a b hab u : (Fin 2 → ℝ) → ℂ)
          ![MeasurableEquiv.finTwoArrow.symm p 1, MeasurableEquiv.finTwoArrow.symm p 0] := hp
    rw [finTwoArrow_symm_eq] at hp'; simpa using hp'
  have h3_int := ((measurePreserving_finTwoArrow_box a b).quasiMeasurePreserving.fst).ae_eq_comp
    (g₁ := fun x₀ ↦ ∫ y in a 1..b 1, (PeriodicBox.toL2 a' b' hab' u') ![y, x₀])
    (g₂ := fun x₀ ↦ ∫ y in a 1..b 1, (PeriodicBox.toL2 a b hab u) ![x₀, y]) (by
      filter_upwards [Measure.ae_ae_of_ae_prod
        (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hprod)] with x₀ hx₀
      rw [intervalIntegral.integral_of_le (hab 1).le, intervalIntegral.integral_of_le (hab 1).le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae hx₀)
  filter_upwards [h1, h2, h3_int] with x hx1 hx2 hx3
  have hx2' : (PeriodicBox.toL2 a' b' hab' (horizMean (fun j ↦ b' j - a' j) 0 u') :
      (Fin 2 → ℝ) → ℂ) ![x 1, x 0] = ((b 1 - a 1 : ℝ) : ℂ)⁻¹ *
        ∫ y in a 1..b 1, (PeriodicBox.toL2 a' b' hab' u') ![y, x 0] := by
    simpa [a', b', swapBoxEquiv_apply] using hx2
  simp only [Function.comp_def, MeasurableEquiv.finTwoArrow_apply] at hx3
  rw [← hx1, swapBoxEquiv_apply, hx2', hx3]

end DirectionalMeans

/-! ### 5. 2D Vector Fields (`PeriodicVecField`, `IsDivFree`, `vorticity`, `biotSavart`) -/

section VectorFields

/-- Two-dimensional periodic Sobolev vector field `H^s(Ω; ℂ²)`. -/
abbrev PeriodicVecField (L : Fin 2 → ℝ) (s : ℝ) : Type _ :=
  PiLp 2 (fun _ : Fin 2 ↦ PeriodicBoxSobolev L s)

/-- Componentwise Sobolev inclusion `PeriodicVecField L s →L[ℂ] PeriodicVecField L t`. -/
def inclusionVec {L : Fin 2 → ℝ} {t s : ℝ} (h : t ≤ s) :
    PeriodicVecField L s →L[ℂ] PeriodicVecField L t :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 fun i ↦ PeriodicBox.inclusion h (u i)
      map_add' := fun u v ↦ by ext i k; simp
      map_smul' := fun c u ↦ by ext i k; simp }
    1 fun u ↦ by
      rw [one_mul]; refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_inclusion_le h _) 2

theorem inclusionVec_def {L : Fin 2 → ℝ} {t s : ℝ} (h : t ≤ s) (u : PeriodicVecField L s) :
    inclusionVec h u = WithLp.toLp 2 fun i ↦ PeriodicBox.inclusion h (u i) := by rfl
@[simp, grind =] theorem inclusionVec_apply {L : Fin 2 → ℝ} {t s : ℝ} (h : t ≤ s)
    (u : PeriodicVecField L s) (i : Fin 2) :
    inclusionVec h u i = PeriodicBox.inclusion h (u i) := by rfl
theorem norm_inclusionVec_le {L : Fin 2 → ℝ} {t s : ℝ} (h : t ≤ s) (u : PeriodicVecField L s) :
    ‖inclusionVec h u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using
    (inclusionVec h).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) u
@[simp] theorem inclusionVec_comp {L : Fin 2 → ℝ} {r t s : ℝ} (h₁ : r ≤ t) (h₂ : t ≤ s)
    (u : PeriodicVecField L s) :
    inclusionVec h₁ (inclusionVec h₂ u) = inclusionVec (h₁.trans h₂) u := by ext i k; simp
@[simp] theorem inclusionVec_refl {L : Fin 2 → ℝ} {s : ℝ} (u : PeriodicVecField L s) :
    inclusionVec (L := L) (s := s) le_rfl u = u := by ext i k; simp

/-- Directional partial derivative on 2D periodic vector fields `H^{s+1} →L[ℂ] H^s`. -/
def partialDerivVec (L : Fin 2 → ℝ) (j : Fin 2) (s : ℝ) :
    PeriodicVecField L (s + 1) →L[ℂ] PeriodicVecField L s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 fun i ↦ partialDeriv L j s (u i)
      map_add' := fun u v ↦ by ext i k; simp
      map_smul' := fun c u ↦ by ext i k; simp }
    1 fun u ↦ by
      rw [one_mul]; refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_partialDeriv_le L j s _) 2

theorem partialDerivVec_def (L : Fin 2 → ℝ) (j : Fin 2) (s : ℝ) (u : PeriodicVecField L (s + 1)) :
    partialDerivVec L j s u = WithLp.toLp 2 fun i ↦ partialDeriv L j s (u i) := by rfl
@[simp, grind =] theorem partialDerivVec_apply (L : Fin 2 → ℝ) (j : Fin 2) (s : ℝ)
    (u : PeriodicVecField L (s + 1)) (i : Fin 2) :
    partialDerivVec L j s u i = partialDeriv L j s (u i) := by rfl
theorem norm_partialDerivVec_le (L : Fin 2 → ℝ) (j : Fin 2) (s : ℝ)
    (u : PeriodicVecField L (s + 1)) : ‖partialDerivVec L j s u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using
    (partialDerivVec L j s).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) u
theorem partialDerivVec_inclusionVec (L : Fin 2 → ℝ) (j : Fin 2) {t s : ℝ} (h : t ≤ s)
    (u : PeriodicVecField L (s + 1)) :
    inclusionVec h (partialDerivVec L j s u) =
      partialDerivVec L j t (inclusionVec (by linarith : t + 1 ≤ s + 1) u) := by
  ext i k; simp

/-- A 2D vector field is real-valued if each component satisfies `IsReal`. -/
@[expose] def IsRealVec {L : Fin 2 → ℝ} {s : ℝ} (u : PeriodicVecField L s) : Prop :=
  ∀ i, IsReal (u i)
theorem isRealVec_def {L : Fin 2 → ℝ} {s : ℝ} (u : PeriodicVecField L s) :
    IsRealVec u ↔ ∀ i, IsReal (u i) := Iff.rfl
@[grind =] theorem isRealVec_iff {L : Fin 2 → ℝ} {s : ℝ} (u : PeriodicVecField L s) :
    IsRealVec u ↔ ∀ i, IsReal (u i) := Iff.rfl
theorem isRealVec_zero {L : Fin 2 → ℝ} {s : ℝ} : IsRealVec (0 : PeriodicVecField L s) :=
  fun _ ↦ isReal_zero
theorem IsRealVec.add {L : Fin 2 → ℝ} {s : ℝ} {u v : PeriodicVecField L s}
    (hu : IsRealVec u) (hv : IsRealVec v) : IsRealVec (u + v) := fun i ↦ (hu i).add (hv i)
theorem IsRealVec.neg {L : Fin 2 → ℝ} {s : ℝ} {u : PeriodicVecField L s} (hu : IsRealVec u) :
    IsRealVec (-u) := fun i ↦ (hu i).neg
theorem IsRealVec.sub {L : Fin 2 → ℝ} {s : ℝ} {u v : PeriodicVecField L s}
    (hu : IsRealVec u) (hv : IsRealVec v) : IsRealVec (u - v) := fun i ↦ (hu i).sub (hv i)
theorem IsRealVec.smul_real {L : Fin 2 → ℝ} {s : ℝ} {u : PeriodicVecField L s}
    (hu : IsRealVec u) (c : ℝ) : IsRealVec (c • u) := fun i ↦ (hu i).smul_real c
theorem IsRealVec.inclusionVec {L : Fin 2 → ℝ} {t s : ℝ} {u : PeriodicVecField L s}
    (hu : IsRealVec u) (h : t ≤ s) : IsRealVec (PeriodicBox.inclusionVec h u) :=
  fun i ↦ (hu i).inclusion h
theorem IsRealVec.partialDerivVec {L : Fin 2 → ℝ} {s : ℝ} {u : PeriodicVecField L (s + 1)}
    (hu : IsRealVec u) (j : Fin 2) : IsRealVec (PeriodicBox.partialDerivVec L j s u) :=
  fun i ↦ (hu i).partialDeriv

/-- A 2D vector field `u ∈ H^{s+1}` is divergence-free if `∂_0 u_0 + ∂_1 u_1 = 0`. -/
@[expose] def IsDivFree {L : Fin 2 → ℝ} {s : ℝ} (u : PeriodicVecField L (s + 1)) : Prop :=
  partialDeriv L 0 s (u 0) + partialDeriv L 1 s (u 1) = 0
theorem isDivFree_def {L : Fin 2 → ℝ} {s : ℝ} (u : PeriodicVecField L (s + 1)) :
    IsDivFree u ↔ partialDeriv L 0 s (u 0) + partialDeriv L 1 s (u 1) = 0 := Iff.rfl
@[simp, grind =] theorem isDivFree_iff_coeff {L : Fin 2 → ℝ} {s : ℝ}
    (u : PeriodicVecField L (s + 1)) : IsDivFree u ↔ ∀ k : Fin 2 → ℤ,
      (freq L k 0 : ℂ) * (u 0).coeff k + (freq L k 1 : ℂ) * (u 1).coeff k = 0 := by
  rw [isDivFree_def, PeriodicBoxSobolev.ext_iff, funext_iff]
  refine forall_congr' fun k ↦ ?_; simp only [add_coeff, partialDeriv_coeff, zero_coeff]
  have heq : Complex.I * (freq L k 0 : ℂ) * (u 0).coeff k +
      Complex.I * (freq L k 1 : ℂ) * (u 1).coeff k =
      Complex.I * ((freq L k 0 : ℂ) * (u 0).coeff k + (freq L k 1 : ℂ) * (u 1).coeff k) := by
    ring
  rw [heq, mul_eq_zero, or_iff_right Complex.I_ne_zero]
theorem isDivFree_zero {L : Fin 2 → ℝ} {s : ℝ} :
    IsDivFree (0 : PeriodicVecField L (s + 1)) := by simp
theorem IsDivFree.add {L : Fin 2 → ℝ} {s : ℝ} {u v : PeriodicVecField L (s + 1)}
    (hu : IsDivFree u) (hv : IsDivFree v) : IsDivFree (u + v) := by
  rw [isDivFree_iff_coeff] at hu hv ⊢; intro k
  simp only [PiLp.add_apply, add_coeff]; linear_combination hu k + hv k
theorem IsDivFree.neg {L : Fin 2 → ℝ} {s : ℝ} {u : PeriodicVecField L (s + 1)}
    (hu : IsDivFree u) : IsDivFree (-u) := by
  rw [isDivFree_iff_coeff] at hu ⊢; intro k
  simp only [PiLp.neg_apply, neg_coeff, mul_neg]; linear_combination -hu k
theorem IsDivFree.sub {L : Fin 2 → ℝ} {s : ℝ} {u v : PeriodicVecField L (s + 1)}
    (hu : IsDivFree u) (hv : IsDivFree v) : IsDivFree (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg
theorem IsDivFree.smul {L : Fin 2 → ℝ} {s : ℝ} {u : PeriodicVecField L (s + 1)}
    (hu : IsDivFree u) (c : ℂ) : IsDivFree (c • u) := by
  rw [isDivFree_iff_coeff] at hu ⊢; intro k
  simp only [PiLp.smul_apply, smul_coeff]; linear_combination c * hu k
theorem IsDivFree.inclusionVec {L : Fin 2 → ℝ} {t s : ℝ} {u : PeriodicVecField L (s + 1)}
    (hu : IsDivFree u) (h : t ≤ s) :
    IsDivFree (PeriodicBox.inclusionVec (by linarith : t + 1 ≤ s + 1) u) := by
  rw [isDivFree_iff_coeff] at hu ⊢; intro k
  simpa only [inclusionVec_apply, inclusion_coeff] using hu k

/-- Scalar vorticity `ω(u) = ∂_0 u_1 - ∂_1 u_0` for a 2D vector field `u ∈ H^{s+1}`. -/
def vorticity {L : Fin 2 → ℝ} {s : ℝ} :
    PeriodicVecField L (s + 1) →L[ℂ] PeriodicBoxSobolev L s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ partialDeriv L 0 s (u 1) - partialDeriv L 1 s (u 0)
      map_add' := fun u v ↦ by simp only [PiLp.add_apply, map_add]; abel
      map_smul' := fun c u ↦ by simp only [PiLp.smul_apply, map_smul, RingHom.id_apply, smul_sub] }
    1 fun u ↦ by
      rw [one_mul]; refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq _)
        ((hasSum_norm_sq (u 0)).add (hasSum_norm_sq (u 1)))
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; simp only [sub_coeff, partialDeriv_coeff]
      rw [show Complex.I * (freq L k 0 : ℂ) * (u 1).coeff k -
          Complex.I * (freq L k 1 : ℂ) * (u 0).coeff k =
          Complex.I * ((freq L k 0 : ℂ) * (u 1).coeff k - (freq L k 1 : ℂ) * (u 0).coeff k)
        by ring, norm_mul, Complex.norm_I, one_mul]
      have hcs : ‖(freq L k 0 : ℂ) * (u 1).coeff k - (freq L k 1 : ℂ) * (u 0).coeff k‖ ^ 2 ≤
          (freq L k 0 ^ 2 + freq L k 1 ^ 2) * (‖(u 1).coeff k‖ ^ 2 + ‖(u 0).coeff k‖ ^ 2) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im]
        nlinarith [sq_nonneg (freq L k 0 * ((u 0).coeff k).re + freq L k 1 * ((u 1).coeff k).re),
          sq_nonneg (freq L k 0 * ((u 0).coeff k).im + freq L k 1 * ((u 1).coeff k).im)]
      have hfreq : freq L k 0 ^ 2 + freq L k 1 ^ 2 ≤ 1 + freqSq L k := by
        rw [freqSq_def, Fin.sum_univ_two]; linarith
      have hle1 : (1 + freqSq L k) ^ (s + 1) = (1 + freqSq L k) ^ s * (1 + freqSq L k) := by
        rw [Real.rpow_add (by linarith [freqSq_nonneg L k]), Real.rpow_one]
      have hpos_w : 0 ≤ (1 + freqSq L k) ^ s :=
        Real.rpow_nonneg (by linarith [freqSq_nonneg L k]) s
      have hV := (boxVol_pos L).le
      calc boxVol L * (1 + freqSq L k) ^ s *
            ‖(freq L k 0 : ℂ) * (u 1).coeff k - (freq L k 1 : ℂ) * (u 0).coeff k‖ ^ 2
        _ ≤ boxVol L * (1 + freqSq L k) ^ s * ((freq L k 0 ^ 2 + freq L k 1 ^ 2) *
            (‖(u 1).coeff k‖ ^ 2 + ‖(u 0).coeff k‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (mul_nonneg hV hpos_w)
        _ ≤ boxVol L * (1 + freqSq L k) ^ s * ((1 + freqSq L k) *
            (‖(u 0).coeff k‖ ^ 2 + ‖(u 1).coeff k‖ ^ 2)) := by
          rw [add_comm (‖(u 0).coeff k‖ ^ 2)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hfreq (add_nonneg (sq_nonneg _) (sq_nonneg _)))
            (mul_nonneg hV hpos_w)
        _ = boxVol L * (1 + freqSq L k) ^ (s + 1) * ‖(u 0).coeff k‖ ^ 2 +
            boxVol L * (1 + freqSq L k) ^ (s + 1) * ‖(u 1).coeff k‖ ^ 2 := by rw [hle1]; ring

theorem vorticity_def {L : Fin 2 → ℝ} {s : ℝ} (u : PeriodicVecField L (s + 1)) :
    vorticity u = partialDeriv L 0 s (u 1) - partialDeriv L 1 s (u 0) := by rfl
@[simp, grind =] theorem vorticity_coeff {L : Fin 2 → ℝ} {s : ℝ} (u : PeriodicVecField L (s + 1))
    (k : Fin 2 → ℤ) : (vorticity u).coeff k =
      Complex.I * (freq L k 0 : ℂ) * (u 1).coeff k -
        Complex.I * (freq L k 1 : ℂ) * (u 0).coeff k := by rfl
/-- The scalar vorticity operator is a contraction `H^{s+1}(Ω; ℂ²) → H^s(Ω; ℂ)`. -/
theorem norm_vorticity_le {L : Fin 2 → ℝ} {s : ℝ} (u : PeriodicVecField L (s + 1)) :
    ‖vorticity u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using
    (vorticity (L := L) (s := s)).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) u
theorem IsRealVec.vorticity {L : Fin 2 → ℝ} {s : ℝ} {u : PeriodicVecField L (s + 1)}
    (hu : IsRealVec u) : IsReal (PeriodicBox.vorticity u) :=
  (hu 1).partialDeriv.sub (hu 0).partialDeriv
theorem isZeroMean_vorticity {L : Fin 2 → ℝ} {s : ℝ} (u : PeriodicVecField L (s + 1)) :
    IsZeroMean (vorticity u) := by
  rw [vorticity_def]
  exact (isZeroMean_partialDeriv L 0 s (u 1)).sub (isZeroMean_partialDeriv L 1 s (u 0))
theorem vorticity_inclusion {L : Fin 2 → ℝ} {t s : ℝ} (h : t ≤ s)
    (u : PeriodicVecField L (s + 1)) : PeriodicBox.inclusion h (vorticity u) =
      vorticity (inclusionVec (by linarith : t + 1 ≤ s + 1) u) := by ext k; simp

/-- Nonzero integer modes have strictly positive `freqSq`. -/
theorem freqSq_pos_of_ne_zero {d : ℕ} (L : Fin d → ℝ) {k : Fin d → ℤ} (hk : k ≠ 0) :
    0 < freqSq L k := by
  obtain ⟨j, hj⟩ : ∃ j : Fin d, k j ≠ 0 := by
    by_contra h; push Not at h; exact hk (funext h)
  have hfreq : freq L k j ≠ 0 := by
    rw [freq_def]; exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      (Int.cast_ne_zero.2 hj)) (safeLen_pos (L j)).ne'
  rw [freqSq_def]; exact lt_of_lt_of_le (sq_pos_of_ne_zero hfreq)
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg (freq L k i)) (Finset.mem_univ j))

/-- Spectral gap on nonzero modes: `(1 + freqSq L k) / freqSq L k ≤ 1 + (maxLen L / (2 * π))^2`. -/
theorem one_add_freqSq_div_le {d : ℕ} (hd : 0 < d) (L : Fin d → ℝ) {k : Fin d → ℤ} (hk : k ≠ 0) :
    (1 + freqSq L k) / freqSq L k ≤ 1 + (maxLen L / (2 * Real.pi)) ^ 2 := by
  obtain ⟨j, hj⟩ : ∃ j : Fin d, k j ≠ 0 := by
    by_contra h; push Not at h; exact hk (funext h)
  have h1 : (1 : ℝ) ≤ |(k j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
  have hLmax : 0 < maxLen L := maxLen_pos L hd
  have hfreq : 2 * Real.pi / maxLen L ≤ |freq L k j| := by
    rw [freq_def, abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos,
      abs_of_pos (safeLen_pos (L j))]
    exact div_le_div₀ (by positivity) (by nlinarith [Real.pi_pos]) (safeLen_pos (L j))
      (le_maxLen L j)
  have hFge : (2 * Real.pi / maxLen L) ^ 2 ≤ freqSq L k := calc
    (2 * Real.pi / maxLen L) ^ 2 ≤ |freq L k j| ^ 2 := pow_le_pow_left₀ (by positivity) hfreq 2
    _ = freq L k j ^ 2 := sq_abs _
    _ ≤ freqSq L k := by
      rw [freqSq_def]; exact Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hFpos := freqSq_pos_of_ne_zero L hk
  have hinv : (freqSq L k)⁻¹ ≤ (maxLen L / (2 * Real.pi)) ^ 2 := by
    rw [← one_div, div_le_iff₀ hFpos]
    have hm : (maxLen L / (2 * Real.pi)) ^ 2 * (2 * Real.pi / maxLen L) ^ 2 = 1 := by
      field_simp [hLmax.ne', Real.pi_pos.ne']
    exact hm.symm.trans_le (mul_le_mul_of_nonneg_left hFge (sq_nonneg _))
  rw [add_div, div_self hFpos.ne', one_div]; linarith

/-- Pointwise Fourier norm bound for the Biot–Savart multiplier pair. -/
theorem biotSavart_coeff_sq_bound (L : Fin 2 → ℝ) (s : ℝ) (ω : PeriodicBoxSobolev L s)
    (k : Fin 2 → ℤ) :
    boxVol L * (1 + freqSq L k) ^ (s + 1) *
        ‖if k = 0 then 0 else Complex.I * (freq L k 1 : ℂ) / (freqSq L k : ℂ) * ω.coeff k‖ ^ 2 +
      boxVol L * (1 + freqSq L k) ^ (s + 1) *
        ‖if k = 0 then 0 else -Complex.I * (freq L k 0 : ℂ) / (freqSq L k : ℂ) * ω.coeff k‖ ^ 2 ≤
      (1 + (maxLen L / (2 * Real.pi)) ^ 2) *
        (boxVol L * (1 + freqSq L k) ^ s * ‖ω.coeff k‖ ^ 2) := by
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, MulZeroClass.mul_zero, add_zero, freqSq_zero, Real.one_rpow, mul_one]
    exact mul_nonneg (by positivity) (mul_nonneg (boxVol_pos L).le (sq_nonneg _))
  · have hFpos := freqSq_pos_of_ne_zero L hk
    have hratio := one_add_freqSq_div_le (by norm_num) L hk
    have h2 : freq L k 1 ^ 2 + freq L k 0 ^ 2 = freqSq L k := by
      rw [freqSq_def, Fin.sum_univ_two, add_comm]
    simp only [hk, ↓reduceIte, norm_mul, norm_div, Complex.norm_I, norm_neg, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (freqSq_nonneg L k)]
    rw [show (1 + freqSq L k) ^ (s + 1) = (1 + freqSq L k) ^ s * (1 + freqSq L k) by
      rw [Real.rpow_add (by linarith [freqSq_nonneg L k]), Real.rpow_one]]
    have hcomb :
        boxVol L * ((1 + freqSq L k) ^ s * (1 + freqSq L k)) *
            (|freq L k 1| / freqSq L k * ‖ω.coeff k‖) ^ 2 +
          boxVol L * ((1 + freqSq L k) ^ s * (1 + freqSq L k)) *
            (|freq L k 0| / freqSq L k * ‖ω.coeff k‖) ^ 2 =
          ((1 + freqSq L k) / freqSq L k) *
            (boxVol L * (1 + freqSq L k) ^ s * ‖ω.coeff k‖ ^ 2) := by
      have hd : |freq L k 1| ^ 2 + |freq L k 0| ^ 2 = freqSq L k := by rw [sq_abs, sq_abs, h2]
      calc _ = boxVol L * ((1 + freqSq L k) ^ s * (1 + freqSq L k)) *
              ((|freq L k 1| ^ 2 + |freq L k 0| ^ 2) / freqSq L k ^ 2 * ‖ω.coeff k‖ ^ 2) := by ring
        _ = ((1 + freqSq L k) / freqSq L k) *
              (boxVol L * (1 + freqSq L k) ^ s * ‖ω.coeff k‖ ^ 2) := by
          rw [hd]; field_simp [hFpos.ne']
    rw [hcomb]; exact mul_le_mul_of_nonneg_right hratio (mul_nonneg (mul_nonneg (boxVol_pos L).le
      (Real.rpow_nonneg (by linarith [freqSq_nonneg L k]) _)) (sq_nonneg _))

/-- `Memℓp` membership in `H^{s+1}` for both Biot–Savart coordinate components. -/
theorem memℓp_biotSavart_comp (L : Fin 2 → ℝ) (s : ℝ) (ω : PeriodicBoxSobolev L s) :
    Memℓp (fun k ↦ normWeight L (s + 1) k •
      if k = 0 then 0 else Complex.I * (freq L k 1 : ℂ) / (freqSq L k : ℂ) * ω.coeff k) 2 ∧
    Memℓp (fun k ↦ normWeight L (s + 1) k •
      if k = 0 then 0 else -Complex.I * (freq L k 0 : ℂ) / (freqSq L k : ℂ) * ω.coeff k) 2 := by
  have hsum := (hasSum_norm_sq ω).summable.mul_left (1 + (maxLen L / (2 * Real.pi)) ^ 2)
  constructor <;> rw [memℓp_gen_iff (by norm_num)] <;>
    refine hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_ <;>
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul,
      Real.norm_of_nonneg (normWeight_nonneg L _ k), mul_pow, normWeight_sq]
  · exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (boxVol_pos L).le
      (Real.rpow_nonneg (by linarith [freqSq_nonneg L k]) _)) (sq_nonneg _))).trans
      (biotSavart_coeff_sq_bound L s ω k)
  · exact (le_add_of_nonneg_left (mul_nonneg (mul_nonneg (boxVol_pos L).le
      (Real.rpow_nonneg (by linarith [freqSq_nonneg L k]) _)) (sq_nonneg _))).trans
      (biotSavart_coeff_sq_bound L s ω k)

/-- The 2D periodic Biot–Savart operator recovering the unique zero-mean divergence-free velocity
`u = (∂_1 (-Δ)⁻¹ ω, -∂_0 (-Δ)⁻¹ ω)` from scalar vorticity `ω ∈ H^s`. -/
def biotSavart (L : Fin 2 → ℝ) (s : ℝ) :
    PeriodicBoxSobolev L s →L[ℂ] PeriodicVecField L (s + 1) :=
  LinearMap.mkContinuous
    { toFun := fun ω ↦ WithLp.toLp 2 ![
        ⟨fun k ↦ if k = 0 then 0 else Complex.I * (freq L k 1 : ℂ) / (freqSq L k : ℂ) * ω.coeff k,
          (memℓp_biotSavart_comp L s ω).1⟩,
        ⟨fun k ↦ if k = 0 then 0 else -Complex.I * (freq L k 0 : ℂ) / (freqSq L k : ℂ) * ω.coeff k,
          (memℓp_biotSavart_comp L s ω).2⟩]
      map_add' := fun ω₁ ω₂ ↦ by
        ext i k; rcases i with ⟨_ | _ | n, hi⟩
        · have h0 : (⟨0, hi⟩ : Fin 2) = 0 := by rfl
          rw [h0, PiLp.add_apply, PiLp.toLp_apply, Matrix.cons_val_zero, add_coeff]
          dsimp only; by_cases hk : k = 0 <;> simp [hk, _root_.mul_add]
        · have h1 : (⟨1, hi⟩ : Fin 2) = 1 := by rfl
          rw [h1, PiLp.add_apply, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
            add_coeff]; dsimp only; by_cases hk : k = 0 <;> simp [hk, _root_.mul_add]
        · exact absurd hi (by omega)
      map_smul' := fun c ω ↦ by
        ext i k; rcases i with ⟨_ | _ | n, hi⟩
        · have h0 : (⟨0, hi⟩ : Fin 2) = 0 := by rfl
          rw [h0, PiLp.smul_apply, PiLp.toLp_apply, Matrix.cons_val_zero, smul_coeff,
            RingHom.id_apply]; dsimp only; by_cases hk : k = 0 <;> simp [hk, mul_left_comm]
        · have h1 : (⟨1, hi⟩ : Fin 2) = 1 := by rfl
          rw [h1, PiLp.smul_apply, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
            smul_coeff, RingHom.id_apply]
          dsimp only; by_cases hk : k = 0 <;> simp [hk, mul_left_comm]
        · exact absurd hi (by omega) }
    (Real.sqrt (1 + (maxLen L / (2 * Real.pi)) ^ 2)) fun ω ↦ by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) two_ne_zero).1 ?_
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, mul_pow, Real.sq_sqrt (by positivity)]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      refine hasSum_le (fun k ↦ ?_) ((hasSum_norm_sq _).add (hasSum_norm_sq _))
        ((hasSum_norm_sq ω).mul_left (1 + (maxLen L / (2 * Real.pi)) ^ 2))
      exact biotSavart_coeff_sq_bound L s ω k

@[simp, grind =] theorem biotSavart_zero_coeff (L : Fin 2 → ℝ) (s : ℝ)
    (ω : PeriodicBoxSobolev L s) (k : Fin 2 → ℤ) : (biotSavart L s ω 0).coeff k =
      if k = 0 then 0 else Complex.I * (freq L k 1 : ℂ) / (freqSq L k : ℂ) * ω.coeff k := by rfl
@[simp, grind =] theorem biotSavart_one_coeff (L : Fin 2 → ℝ) (s : ℝ)
    (ω : PeriodicBoxSobolev L s) (k : Fin 2 → ℤ) : (biotSavart L s ω 1).coeff k =
      if k = 0 then 0 else -Complex.I * (freq L k 0 : ℂ) / (freqSq L k : ℂ) * ω.coeff k := by rfl
/-- Explicit operator norm bound for the periodic Biot–Savart operator `H^s → H^{s+1}`. -/
theorem norm_biotSavart_le (L : Fin 2 → ℝ) (s : ℝ) (ω : PeriodicBoxSobolev L s) :
    ‖biotSavart L s ω‖ ≤ Real.sqrt (1 + (maxLen L / (2 * Real.pi)) ^ 2) * ‖ω‖ :=
  (biotSavart L s).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _) ω
theorem isZeroMean_biotSavart_zero (L : Fin 2 → ℝ) (s : ℝ) (ω : PeriodicBoxSobolev L s) :
    IsZeroMean (biotSavart L s ω 0) := by simp [isZeroMean_iff]
theorem isZeroMean_biotSavart_one (L : Fin 2 → ℝ) (s : ℝ) (ω : PeriodicBoxSobolev L s) :
    IsZeroMean (biotSavart L s ω 1) := by simp [isZeroMean_iff]
theorem isDivFree_biotSavart (L : Fin 2 → ℝ) (s : ℝ) (ω : PeriodicBoxSobolev L s) :
    IsDivFree (biotSavart L s ω) := by
  rw [isDivFree_iff_coeff]; intro k; simp only [biotSavart_zero_coeff, biotSavart_one_coeff]
  split_ifs <;> ring

/-- Right-inverse identity `vorticity (biotSavart L s ω) = ω` for zero-mean vorticity `ω`. -/
theorem vorticity_biotSavart_of_isZeroMean {L : Fin 2 → ℝ} {s : ℝ}
    {ω : PeriodicBoxSobolev L s} (hω : IsZeroMean ω) : vorticity (biotSavart L s ω) = ω := by
  ext k; rw [vorticity_coeff, biotSavart_one_coeff, biotSavart_zero_coeff]
  by_cases hk : k = 0
  · subst hk; simpa [isZeroMean_iff] using hω.symm
  · have hF : (freqSq L k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (freqSq_pos_of_ne_zero L hk).ne'
    have hsum : (freq L k 0 : ℂ) ^ 2 + (freq L k 1 : ℂ) ^ 2 = (freqSq L k : ℂ) := by
      rw [freqSq_def, Fin.sum_univ_two]; push_cast; ring
    simp only [hk, ↓reduceIte]
    calc Complex.I * (freq L k 0 : ℂ) *
            (-Complex.I * (freq L k 0 : ℂ) / (freqSq L k : ℂ) * ω.coeff k) -
          Complex.I * (freq L k 1 : ℂ) *
            (Complex.I * (freq L k 1 : ℂ) / (freqSq L k : ℂ) * ω.coeff k)
      _ = (-(Complex.I * Complex.I) * ((freq L k 0 : ℂ) ^ 2 + (freq L k 1 : ℂ) ^ 2)) /
            (freqSq L k : ℂ) * ω.coeff k := by ring
      _ = ω.coeff k := by rw [Complex.I_mul_I, neg_neg, one_mul, hsum, div_self hF, one_mul]

/-- Left-inverse identity `biotSavart L s (vorticity u) = u` for zero-mean divergence-free `u`. -/
theorem biotSavart_vorticity_eq_of_isDivFree {L : Fin 2 → ℝ} {s : ℝ}
    {u : PeriodicVecField L (s + 1)} (hdiv : IsDivFree u)
    (h0 : IsZeroMean (u 0)) (h1 : IsZeroMean (u 1)) : biotSavart L s (vorticity u) = u := by
  rw [isDivFree_iff_coeff] at hdiv; ext i k
  by_cases hk : k = 0
  · subst hk; fin_cases i <;> [simpa [isZeroMean_iff] using h0.symm;
      simpa [isZeroMean_iff] using h1.symm]
  · have hF : (freqSq L k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (freqSq_pos_of_ne_zero L hk).ne'
    have hsum : (freq L k 0 : ℂ) ^ 2 + (freq L k 1 : ℂ) ^ 2 = (freqSq L k : ℂ) := by
      rw [freqSq_def, Fin.sum_univ_two]; push_cast; ring
    have hd := hdiv k; fin_cases i
    · change (biotSavart L s (vorticity u) 0).coeff k = (u 0).coeff k
      simp only [biotSavart_zero_coeff, hk, ↓reduceIte, vorticity_coeff]
      have hrel : (freq L k 1 : ℂ) * (u 1).coeff k = -((freq L k 0 : ℂ) * (u 0).coeff k) :=
        eq_neg_of_add_eq_zero_right hd
      calc Complex.I * (freq L k 1 : ℂ) / (freqSq L k : ℂ) *
            (Complex.I * (freq L k 0 : ℂ) * (u 1).coeff k -
              Complex.I * (freq L k 1 : ℂ) * (u 0).coeff k)
        _ = (-(Complex.I * Complex.I) * ((freq L k 1 : ℂ) ^ 2 * (u 0).coeff k -
              (freq L k 0 : ℂ) * ((freq L k 1 : ℂ) * (u 1).coeff k))) / (freqSq L k : ℂ) := by ring
        _ = ((freq L k 0 : ℂ) ^ 2 + (freq L k 1 : ℂ) ^ 2) / (freqSq L k : ℂ) * (u 0).coeff k := by
          rw [hrel, Complex.I_mul_I]; ring
        _ = (u 0).coeff k := by rw [hsum, div_self hF, one_mul]
    · change (biotSavart L s (vorticity u) 1).coeff k = (u 1).coeff k
      simp only [biotSavart_one_coeff, hk, ↓reduceIte, vorticity_coeff]
      have hrel : (freq L k 0 : ℂ) * (u 0).coeff k = -((freq L k 1 : ℂ) * (u 1).coeff k) :=
        eq_neg_of_add_eq_zero_left hd
      calc -Complex.I * (freq L k 0 : ℂ) / (freqSq L k : ℂ) *
            (Complex.I * (freq L k 0 : ℂ) * (u 1).coeff k -
              Complex.I * (freq L k 1 : ℂ) * (u 0).coeff k)
        _ = (-(Complex.I * Complex.I) * ((freq L k 0 : ℂ) ^ 2 * (u 1).coeff k -
              (freq L k 1 : ℂ) * ((freq L k 0 : ℂ) * (u 0).coeff k))) / (freqSq L k : ℂ) := by ring
        _ = ((freq L k 0 : ℂ) ^ 2 + (freq L k 1 : ℂ) ^ 2) / (freqSq L k : ℂ) * (u 1).coeff k := by
          rw [hrel, Complex.I_mul_I]; ring
        _ = (u 1).coeff k := by rw [hsum, div_self hF, one_mul]

theorem IsReal.biotSavart {L : Fin 2 → ℝ} {s : ℝ} {ω : PeriodicBoxSobolev L s}
    (hω : IsReal ω) : IsRealVec (PeriodicBox.biotSavart L s ω) := by
  rw [isReal_iff_coeff] at hω; intro i; rw [isReal_iff_coeff]; intro k; fin_cases i
  · change (PeriodicBox.biotSavart L s ω 0).coeff (-k) =
      starRingEnd ℂ ((PeriodicBox.biotSavart L s ω 0).coeff k)
    simp only [biotSavart_zero_coeff, neg_eq_zero]; split_ifs <;> simp [hω k, freq_neg, freqSq_neg]
  · change (PeriodicBox.biotSavart L s ω 1).coeff (-k) =
      starRingEnd ℂ ((PeriodicBox.biotSavart L s ω 1).coeff k)
    simp only [biotSavart_one_coeff, neg_eq_zero]; split_ifs <;> simp [hω k, freq_neg, freqSq_neg]

theorem biotSavart_inclusion (L : Fin 2 → ℝ) {t s : ℝ} (h : t ≤ s) (ω : PeriodicBoxSobolev L s) :
    inclusionVec (by linarith : t + 1 ≤ s + 1) (biotSavart L s ω) =
      biotSavart L t (PeriodicBox.inclusion h ω) := by
  ext i k; fin_cases i
  · change (inclusionVec (by linarith : t + 1 ≤ s + 1) (biotSavart L s ω) 0).coeff k =
      (biotSavart L t (inclusion h ω) 0).coeff k; simp
  · change (inclusionVec (by linarith : t + 1 ≤ s + 1) (biotSavart L s ω) 1).coeff k =
      (biotSavart L t (inclusion h ω) 1).coeff k; simp

end VectorFields

/-! ### 6. Concrete Nontrivial Single-Mode Witnesses -/

section ConcreteWitnesses

/-- Concrete witness 1: a stratified horizontal shear mode `(cos(2π x₂ / L₁), 0)` built from
`single` modes at `±(0, 1)`. -/
private theorem single_shear_witness (L : Fin 2 → ℝ) (s : ℝ) :
    let k : Fin 2 → ℤ := ![0, 1]
    let f : PeriodicBoxSobolev L (s + 1) := single L (s + 1) k 1 + single L (s + 1) (-k) 1
    let u : PeriodicVecField L (s + 1) := WithLp.toLp 2 ![f, 0]
    u ≠ 0 ∧ IsRealVec u ∧ IsDivFree u ∧ IsZeroMean (u 0) ∧ horizMean L (s + 1) f = f ∧
      vertMean L (s + 1) f = 0 ∧ vorticity u ≠ 0 ∧ biotSavart L s (vorticity u) = u := by
  intro k f u
  have hk0 : k ≠ 0 := fun h ↦ by have := congrFun h 1; simp [k] at this
  have hkm : k ≠ -k := fun h ↦ by have := congrFun h 1; simp [k] at this
  have hf_k : f.coeff k = 1 := by simp [f, hkm]
  have hf_ne : f ≠ 0 := fun h ↦ by
    have := congrArg (fun w : PeriodicBoxSobolev L (s + 1) ↦ w.coeff k) h; simp [hf_k] at this
  have hu_ne : u ≠ 0 := fun h ↦
    hf_ne (by simpa [u] using congrArg (fun w : PeriodicVecField L (s + 1) ↦ w 0) h)
  have hf_real : IsReal f := by
    rw [isReal_iff_coeff]; intro m; simp only [f, add_coeff, single_coeff, map_add]
    split_ifs <;> simp_all [neg_eq_iff_eq_neg]
  have hu0_zm : IsZeroMean (u 0) := by simp [isZeroMean_iff, u, f, hk0, hk0.symm]
  have hu_div : IsDivFree u := by
    rw [isDivFree_iff_coeff]; intro m
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, zero_coeff, f, add_coeff, single_coeff]
    split_ifs with h1 h2 h2 <;> simp_all [k, freq_def]
  have hvort_ne : vorticity u ≠ 0 := by
    intro h; have hmk := congrArg (fun w : PeriodicBoxSobolev L s ↦ w.coeff k) h
    have hfreq1 : (freq L k 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 <| by
      rw [freq_def]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by simp [k]))
        (safeLen_pos (L 1)).ne'
    simp [u, hf_k, hfreq1] at hmk
  exact ⟨hu_ne, fun i ↦ by fin_cases i <;> [exact hf_real; exact isReal_zero], hu_div, hu0_zm,
    by ext m; simp only [horizMean_coeff, f, add_coeff, single_coeff]
       split_ifs with hm h1 h2 h2 <;> simp_all [k],
    by ext m; simp only [vertMean_coeff, zero_coeff, f, add_coeff, single_coeff]
       split_ifs with hm h1 h2 h2 <;> simp_all [k],
    hvort_ne, biotSavart_vorticity_eq_of_isDivFree hu_div hu0_zm (by simp [u])⟩

/-- Concrete witness 2: a horizontally oscillatory scalar vorticity mode `ω` supported on
`±(1, 0)` and its Biot–Savart velocity `biotSavart L s ω`. -/
private theorem single_biotSavart_witness (L : Fin 2 → ℝ) (s : ℝ) :
    let k : Fin 2 → ℤ := ![1, 0]
    let ω : PeriodicBoxSobolev L s := single L s k 1 + single L s (-k) 1
    let u : PeriodicVecField L (s + 1) := biotSavart L s ω
    ω ≠ 0 ∧ IsReal ω ∧ IsZeroMean ω ∧ horizMean L s ω = 0 ∧ vertMean L s ω = ω ∧
      u ≠ 0 ∧ IsRealVec u ∧ IsDivFree u ∧ vorticity u = ω := by
  intro k ω u
  have hk0 : k ≠ 0 := fun h ↦ by have := congrFun h 0; simp [k] at this
  have hkm : k ≠ -k := fun h ↦ by have := congrFun h 0; simp [k] at this
  have hω_k : ω.coeff k = 1 := by simp [ω, hkm]
  have hω_ne : ω ≠ 0 := fun h ↦ by
    have := congrArg (fun w : PeriodicBoxSobolev L s ↦ w.coeff k) h; simp [hω_k] at this
  have hω_real : IsReal ω := by
    rw [isReal_iff_coeff]; intro m; simp only [ω, add_coeff, single_coeff, map_add]
    split_ifs <;> simp_all [neg_eq_iff_eq_neg]
  have hω_zm : IsZeroMean ω := by simp [isZeroMean_iff, ω, hk0, hk0.symm]
  have hvort : vorticity u = ω := vorticity_biotSavart_of_isZeroMean hω_zm
  exact ⟨hω_ne, hω_real, hω_zm,
    by ext m; simp only [horizMean_coeff, zero_coeff, ω, add_coeff, single_coeff]
       split_ifs with hm h1 h2 h2 <;> simp_all [k],
    by ext m; simp only [vertMean_coeff, ω, add_coeff, single_coeff]
       split_ifs with hm h1 h2 h2 <;> simp_all [k],
    fun h ↦ hω_ne <| by rw [← hvort, h, map_zero],
    hω_real.biotSavart, isDivFree_biotSavart L s ω, hvort⟩

end ConcreteWitnesses

end PaperLib.PeriodicBox
