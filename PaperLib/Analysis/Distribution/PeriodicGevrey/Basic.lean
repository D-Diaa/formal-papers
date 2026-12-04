module

public import PaperLib.Analysis.Sobolev.PeriodicBox.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.Sobolev.PeriodicBox.Embedding
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Mean-Free Periodic Gevrey–Sobolev Hilbert Spaces on `(ℝ / 2πℤ)^d`

Mean-free periodic Gevrey–Sobolev Hilbert spaces
`PaperLib.PeriodicGevrey.PeriodicGevreySpace d r s φ E` on `(ℝ / 2πℤ)^d` with values in a
complex inner product space `E`, bridged to `PeriodicBox.PeriodicBoxSobolev` on `(0, 2π)^d`.
Elements have zero-mean Fourier coefficients `u.coeff 0 = 0` and finite weighted `ℓ²` norm
`∑' k, gevreyWeight r s φ k ^ 2 * ‖u.coeff k‖²`, with
`gevreyWeight r s φ k = |k|^r * exp(φ |k|^(1/s))` for `k ≠ 0`.

## Main declarations

* Frequency geometry & weights: `PaperLib.PeriodicGevrey.twoPiVec`,
  `PaperLib.PeriodicGevrey.freqNorm`, `PaperLib.PeriodicGevrey.freqNorm_eq_sqrt_freqSq`,
  `PaperLib.PeriodicGevrey.one_le_freqNorm_of_ne_zero`,
  `PaperLib.PeriodicGevrey.freqNorm_pos_of_ne_zero`, `PaperLib.PeriodicGevrey.freqNorm_sq`,
  `PaperLib.PeriodicGevrey.freqNorm_add_le`, `PaperLib.PeriodicGevrey.abs_freqNorm_sub_le`,
  `PaperLib.PeriodicGevrey.gevreyWeight`, `PaperLib.PeriodicGevrey.gevreyWeight_pos`,
  `PaperLib.PeriodicGevrey.gevreyWeight_le_of_le`.
* Hilbert space: `PaperLib.PeriodicGevrey.PeriodicGevreySpace`, `PaperLib.PeriodicGevrey.toℓ2`,
  `PaperLib.PeriodicGevrey.ofℓ2`, `PaperLib.PeriodicGevrey.toℓ2Equiv`,
  `PaperLib.PeriodicGevrey.toℓ2ₗᵢ`, `PaperLib.PeriodicGevrey.hasSum_norm_sq`,
  `PaperLib.PeriodicGevrey.norm_sq_eq_tsum`, `PaperLib.PeriodicGevrey.hasSum_inner`,
  `PaperLib.PeriodicGevrey.norm_coeff_le`, `PaperLib.PeriodicGevrey.coeffCLM`,
  `PaperLib.PeriodicGevrey.single`, `PaperLib.PeriodicGevrey.hasSum_single`,
  `PaperLib.PeriodicGevrey.tendsto_of_tendsto_coeff`.
* Inclusions & Sobolev bridge: `PaperLib.PeriodicGevrey.inclusion`,
  `PaperLib.PeriodicGevrey.norm_inclusion_le`, `PaperLib.PeriodicGevrey.toPeriodicBoxSobolev`,
  `PaperLib.PeriodicGevrey.norm_toPeriodicBoxSobolev_le_of_nonpos`,
  `PaperLib.PeriodicGevrey.norm_toPeriodicBoxSobolev_le`,
  `PaperLib.PeriodicGevrey.le_norm_toPeriodicBoxSobolev_zero_phi`.
* Physical-space synthesis & smoothness: `PaperLib.PeriodicGevrey.torusChar`,
  `PaperLib.PeriodicGevrey.torusChar_eq_boxChar`, `PaperLib.PeriodicGevrey.eval`,
  `PaperLib.PeriodicGevrey.summable_norm_coeff_of_gt`,
  `PaperLib.PeriodicGevrey.summable_freqNorm_pow_mul_norm_coeff_of_pos_phi`,
  `PaperLib.PeriodicGevrey.continuous_eval`, `PaperLib.PeriodicGevrey.eval_periodic`,
  `PaperLib.PeriodicGevrey.eval_add`, `PaperLib.PeriodicGevrey.eval_smul`,
  `PaperLib.PeriodicGevrey.eval_inclusion`, `PaperLib.PeriodicGevrey.contDiff_eval_of_pos_phi`.
* Real Hermitian split & incompressibility: `PaperLib.PeriodicGevrey.euclidConjLIE`,
  `PaperLib.PeriodicGevrey.conjMap`, `PaperLib.PeriodicGevrey.IsRealHermitian`,
  `PaperLib.PeriodicGevrey.realPart`, `PaperLib.PeriodicGevrey.imagPart`,
  `PaperLib.PeriodicGevrey.eq_realPart_add_I_smul`,
  `PaperLib.PeriodicGevrey.norm_sq_eq_norm_realPart_sq_add_norm_imagPart_sq`,
  `PaperLib.PeriodicGevrey.cxInner`, `PaperLib.PeriodicGevrey.cxInner_eq_real_imag`,
  `PaperLib.PeriodicGevrey.IsDivFree`.
* Witnesses: `PaperLib.PeriodicGevrey.shearMode2D`, `PaperLib.PeriodicGevrey.shearMode2D_ne_zero`,
  `PaperLib.PeriodicGevrey.isRealHermitian_shearMode2D`,
  `PaperLib.PeriodicGevrey.isDivFree_shearMode2D`, `PaperLib.PeriodicGevrey.compressiveMode2D`,
  `PaperLib.PeriodicGevrey.not_isDivFree_compressiveMode2D`.

## References

* C. Foias and R. Temam, *J. Funct. Anal.* 87 (1989), doi:10.1016/0022-1236(89)90015-3.
* C. D. Levermore and M. Oliver, *J. Differential Equations* 133 (1997),
  doi:10.1006/jdeq.1996.3200.
* I. Kukavica and V. Vicol, *Proc. Amer. Math. Soc.* 137 (2009), doi:10.1090/s0002-9939-08-09693-7.
* L. Rodino, *Linear Partial Differential Operators in Gevrey Spaces*, World Scientific, 1993,
  doi:10.1142/1550.
* H. Bahouri, J.-Y. Chemin, and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, doi:10.1007/978-3-642-16830-7.
-/

public section

noncomputable section

open Filter Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace PaperLib.PeriodicGevrey

/-! ### 1. Frequency Geometry and Gevrey Weights on `(ℝ / 2πℤ)^d` -/

section FrequencyGeometry

variable {d : ℕ}

/-- Constant side-length vector `(2π, …, 2π)` of the standard `d`-torus `(ℝ / 2πℤ)^d`. -/
def twoPiVec (d : ℕ) : Fin d → ℝ := fun _ ↦ 2 * Real.pi

theorem twoPiVec_def (d : ℕ) : twoPiVec d = fun _ ↦ 2 * Real.pi := by rfl
@[simp, grind =] theorem twoPiVec_apply (d : ℕ) (i : Fin d) : twoPiVec d i = 2 * Real.pi := by rfl

/-- Each coordinate of `twoPiVec d` is strictly positive. -/
theorem twoPiVec_pos (d : ℕ) (i : Fin d) : 0 < twoPiVec d i := by
  rw [twoPiVec_apply]; exact mul_pos two_pos Real.pi_pos

@[simp] theorem boxVol_twoPiVec (d : ℕ) :
    PeriodicBox.boxVol (twoPiVec d) = (2 * Real.pi) ^ d := by
  rw [PeriodicBox.boxVol_eq_prod (twoPiVec_pos d)]; simp

@[simp] theorem freq_twoPiVec (k : Fin d → ℤ) (i : Fin d) :
    PeriodicBox.freq (twoPiVec d) k i = (k i : ℝ) := by
  rw [PeriodicBox.freq_of_pos (twoPiVec_pos d i), twoPiVec_apply]
  have hpi : 2 * Real.pi ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
  field_simp [hpi]

@[simp] theorem freqSq_twoPiVec (k : Fin d → ℤ) :
    PeriodicBox.freqSq (twoPiVec d) k = ∑ i : Fin d, (k i : ℝ) ^ 2 := by
  simp [PeriodicBox.freqSq_def]

/-- Euclidean norm `√(∑ i, (k i) ^ 2)` of an integer frequency vector `k : Fin d → ℤ`. -/
def freqNorm (k : Fin d → ℤ) : ℝ := Real.sqrt (∑ i : Fin d, (k i : ℝ) ^ 2)

theorem freqNorm_def (k : Fin d → ℤ) :
    freqNorm k = Real.sqrt (∑ i : Fin d, (k i : ℝ) ^ 2) := by rfl

/-- `freqNorm k` coincides with `√(PeriodicBox.freqSq (twoPiVec d) k)`. -/
theorem freqNorm_eq_sqrt_freqSq (k : Fin d → ℤ) :
    freqNorm k = Real.sqrt (PeriodicBox.freqSq (twoPiVec d) k) := by
  rw [freqNorm_def, freqSq_twoPiVec]

private def freqEuclid (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ (k i : ℝ)

private theorem freqNorm_eq_norm_freqEuclid (k : Fin d → ℤ) : freqNorm k = ‖freqEuclid k‖ := by
  rw [freqNorm_def, EuclideanSpace.norm_eq]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]; rfl

@[simp, grind =] theorem freqNorm_zero : freqNorm (0 : Fin d → ℤ) = 0 := by simp [freqNorm_def]
@[simp, grind =] theorem freqNorm_neg (k : Fin d → ℤ) : freqNorm (-k) = freqNorm k := by
  simp [freqNorm_def]

/-- `freqNorm k` is nonnegative for every `k : Fin d → ℤ`. -/
theorem freqNorm_nonneg (k : Fin d → ℤ) : 0 ≤ freqNorm k := Real.sqrt_nonneg _

/-- The square of `freqNorm k` equals `∑ i, (k i : ℝ) ^ 2`. -/
theorem freqNorm_sq (k : Fin d → ℤ) : freqNorm k ^ 2 = ∑ i : Fin d, (k i : ℝ) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Every nonzero integer lattice vector `k ≠ 0` satisfies `1 ≤ freqNorm k`. -/
theorem one_le_freqNorm_of_ne_zero {k : Fin d → ℤ} (hk : k ≠ 0) : 1 ≤ freqNorm k := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, k i ≠ 0 := by by_contra! h; exact hk (funext h)
  have h1 : (1 : ℤ) ≤ (k i₀) ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ (Int.one_le_abs hi₀)
  have h1r : (1 : ℝ) ≤ (k i₀ : ℝ) ^ 2 := by exact_mod_cast h1
  have hsum : (1 : ℝ) ≤ ∑ i : Fin d, (k i : ℝ) ^ 2 :=
    h1r.trans (Finset.single_le_sum (fun i _ ↦ sq_nonneg (k i : ℝ)) (Finset.mem_univ i₀))
  simpa only [Real.sqrt_one, ← freqNorm_def] using Real.sqrt_le_sqrt hsum

/-- Every nonzero integer lattice vector `k ≠ 0` has strictly positive Euclidean norm. -/
theorem freqNorm_pos_of_ne_zero {k : Fin d → ℤ} (hk : k ≠ 0) : 0 < freqNorm k :=
  zero_lt_one.trans_le (one_le_freqNorm_of_ne_zero hk)

@[simp] theorem freqNorm_eq_zero {k : Fin d → ℤ} : freqNorm k = 0 ↔ k = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ freqNorm_zero⟩
  by_contra hk; linarith [freqNorm_pos_of_ne_zero hk]

/-- Triangle inequality for `freqNorm`. -/
theorem freqNorm_add_le (k m : Fin d → ℤ) : freqNorm (k + m) ≤ freqNorm k + freqNorm m := by
  have hadd : freqEuclid (k + m) = freqEuclid k + freqEuclid m := by ext i; simp [freqEuclid]
  rw [freqNorm_eq_norm_freqEuclid, freqNorm_eq_norm_freqEuclid, freqNorm_eq_norm_freqEuclid, hadd]
  exact norm_add_le _ _

/-- Reverse triangle inequality for `freqNorm`. -/
theorem abs_freqNorm_sub_le (k m : Fin d → ℤ) : |freqNorm k - freqNorm m| ≤ freqNorm (k - m) := by
  have hsub : freqEuclid (k - m) = freqEuclid k - freqEuclid m := by ext i; simp [freqEuclid]
  rw [freqNorm_eq_norm_freqEuclid, freqNorm_eq_norm_freqEuclid, freqNorm_eq_norm_freqEuclid, hsub]
  exact abs_norm_sub_norm_le _ _

/-- Periodic Gevrey–Sobolev weight `|k|^r exp(φ |k|^(1/s))` at nonzero modes and `1` at `k = 0`. -/
def gevreyWeight (r s φ : ℝ) (k : Fin d → ℤ) : ℝ :=
  if k = 0 then 1 else freqNorm k ^ r * Real.exp (φ * freqNorm k ^ (1 / s))

theorem gevreyWeight_def (r s φ : ℝ) (k : Fin d → ℤ) :
    gevreyWeight r s φ k =
      if k = 0 then 1 else freqNorm k ^ r * Real.exp (φ * freqNorm k ^ (1 / s)) := by rfl

@[simp, grind =] theorem gevreyWeight_zero (r s φ : ℝ) :
    gevreyWeight r s φ (0 : Fin d → ℤ) = 1 := by simp [gevreyWeight_def]

/-- Explicit formula for `gevreyWeight` at a nonzero frequency `k ≠ 0`. -/
theorem gevreyWeight_of_ne_zero (r s φ : ℝ) {k : Fin d → ℤ} (hk : k ≠ 0) :
    gevreyWeight r s φ k = freqNorm k ^ r * Real.exp (φ * freqNorm k ^ (1 / s)) := by
  simp [gevreyWeight_def, hk]

@[simp, grind =] theorem gevreyWeight_neg (r s φ : ℝ) (k : Fin d → ℤ) :
    gevreyWeight r s φ (-k) = gevreyWeight r s φ k := by simp [gevreyWeight_def]

/-- `gevreyWeight r s φ k` is strictly positive for all `r, s, φ : ℝ` and `k : Fin d → ℤ`. -/
theorem gevreyWeight_pos (r s φ : ℝ) (k : Fin d → ℤ) : 0 < gevreyWeight r s φ k := by
  rw [gevreyWeight_def]; split_ifs with hk
  · exact zero_lt_one
  · exact mul_pos (Real.rpow_pos_of_pos (freqNorm_pos_of_ne_zero hk) r) (Real.exp_pos _)

/-- `gevreyWeight r s φ k` is nonnegative. -/
theorem gevreyWeight_nonneg (r s φ : ℝ) (k : Fin d → ℤ) : 0 ≤ gevreyWeight r s φ k :=
  (gevreyWeight_pos r s φ k).le

private theorem norm_gevreyWeight (r s φ : ℝ) (k : Fin d → ℤ) :
    ‖gevreyWeight r s φ k‖ = gevreyWeight r s φ k :=
  Real.norm_of_nonneg (gevreyWeight_nonneg r s φ k)

/-- Monotonicity of `gevreyWeight` in the Sobolev order `r` and Gevrey radius `φ` when `0 ≤ s`. -/
theorem gevreyWeight_le_of_le {r₁ r₂ s φ₁ φ₂ : ℝ} (hr : r₁ ≤ r₂) (hφ : φ₁ ≤ φ₂) (hs : 0 ≤ s)
    (k : Fin d → ℤ) : gevreyWeight r₁ s φ₁ k ≤ gevreyWeight r₂ s φ₂ k := by
  rw [gevreyWeight_def, gevreyWeight_def]; split_ifs with hk
  · exact le_rfl
  · have hk1 : 1 ≤ freqNorm k := one_le_freqNorm_of_ne_zero hk
    have hpow : freqNorm k ^ r₁ ≤ freqNorm k ^ r₂ := Real.rpow_le_rpow_of_exponent_le hk1 hr
    have hks : 0 ≤ freqNorm k ^ (1 / s) :=
      zero_le_one.trans (Real.one_le_rpow hk1 (one_div_nonneg.2 hs))
    have hexp : Real.exp (φ₁ * freqNorm k ^ (1 / s)) ≤ Real.exp (φ₂ * freqNorm k ^ (1 / s)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hφ hks)
    exact mul_le_mul hpow hexp (Real.exp_nonneg _) (Real.rpow_nonneg (freqNorm_nonneg k) r₂)

end FrequencyGeometry

/-! ### 2. Mean-Free Periodic Gevrey–Sobolev Hilbert Space -/

/-- Mean-free periodic Gevrey–Sobolev space on `(ℝ / 2πℤ)^d` with Sobolev regularity `r`,
Gevrey index `s`, Gevrey radius `φ`, and complex inner product fiber `E`. -/
@[ext]
structure PeriodicGevreySpace (d : ℕ) (r s φ : ℝ) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  /-- Multivariate Fourier coefficient sequence `(Fin d → ℤ) → E`. -/
  coeff : (Fin d → ℤ) → E
  /-- Mean-free condition: the zero-frequency Fourier coefficient vanishes. -/
  coeff_zero : coeff 0 = 0
  /-- Weighted square-summability of the Fourier coefficients. -/
  memℓp : Memℓp (fun k ↦ gevreyWeight r s φ k • coeff k) 2

section HilbertSpace

variable {d : ℕ} {r s φ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Extensionality via injectivity of `PeriodicGevreySpace.coeff`. -/
theorem coeff_injective :
    Function.Injective (PeriodicGevreySpace.coeff (d := d) (r := r) (s := s) (φ := φ) (E := E)) :=
  fun _ _ ↦ PeriodicGevreySpace.ext

@[simp] theorem coeff_zero_eq (u : PeriodicGevreySpace d r s φ E) : u.coeff 0 = 0 := u.coeff_zero

/-- Zero element of `PeriodicGevreySpace d r s φ E`. -/
instance : Zero (PeriodicGevreySpace d r s φ E) :=
  ⟨⟨0, rfl, by simp only [Pi.zero_apply, smul_zero]; exact zero_memℓp⟩⟩

/-- Pointwise Fourier addition on `PeriodicGevreySpace d r s φ E`. -/
instance : Add (PeriodicGevreySpace d r s φ E) :=
  ⟨fun u v ↦ ⟨u.coeff + v.coeff, by simp [u.coeff_zero, v.coeff_zero], by
    convert u.memℓp.add v.memℓp using 1; ext k; simp [smul_add]⟩⟩

/-- Pointwise Fourier negation on `PeriodicGevreySpace d r s φ E`. -/
instance : Neg (PeriodicGevreySpace d r s φ E) :=
  ⟨fun u ↦ ⟨-u.coeff, by simp [u.coeff_zero], by convert u.memℓp.neg using 1; ext k; simp⟩⟩

/-- Pointwise Fourier subtraction on `PeriodicGevreySpace d r s φ E`. -/
instance : Sub (PeriodicGevreySpace d r s φ E) :=
  ⟨fun u v ↦ ⟨u.coeff - v.coeff, by simp [u.coeff_zero, v.coeff_zero], by
    convert u.memℓp.sub v.memℓp using 1; ext k; simp [smul_sub]⟩⟩

/-- Complex scalar multiplication on `PeriodicGevreySpace d r s φ E`. -/
instance : SMul ℂ (PeriodicGevreySpace d r s φ E) :=
  ⟨fun c u ↦ ⟨c • u.coeff, by simp [u.coeff_zero], by
    convert u.memℓp.const_smul c using 1
    ext k; exact smul_comm (gevreyWeight r s φ k) c (u.coeff k)⟩⟩

/-- Natural-number scalar multiplication on `PeriodicGevreySpace d r s φ E`. -/
instance : SMul ℕ (PeriodicGevreySpace d r s φ E) := ⟨fun n u ↦ (n : ℂ) • u⟩
/-- Integer scalar multiplication on `PeriodicGevreySpace d r s φ E`. -/
instance : SMul ℤ (PeriodicGevreySpace d r s φ E) := ⟨fun n u ↦ (n : ℂ) • u⟩

@[simp, grind =] theorem zero_coeff (k : Fin d → ℤ) :
    (0 : PeriodicGevreySpace d r s φ E).coeff k = 0 := by rfl
@[simp, grind =] theorem add_coeff (u v : PeriodicGevreySpace d r s φ E) (k : Fin d → ℤ) :
    (u + v).coeff k = u.coeff k + v.coeff k := by rfl
@[simp, grind =] theorem neg_coeff (u : PeriodicGevreySpace d r s φ E) (k : Fin d → ℤ) :
    (-u).coeff k = -u.coeff k := by rfl
@[simp, grind =] theorem sub_coeff (u v : PeriodicGevreySpace d r s φ E) (k : Fin d → ℤ) :
    (u - v).coeff k = u.coeff k - v.coeff k := by rfl
@[simp, grind =] theorem smul_coeff (c : ℂ) (u : PeriodicGevreySpace d r s φ E) (k : Fin d → ℤ) :
    (c • u).coeff k = c • u.coeff k := by rfl

/-- Additive commutative group structure on `PeriodicGevreySpace d r s φ E`. -/
instance : AddCommGroup (PeriodicGevreySpace d r s φ E) :=
  coeff_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ funext fun _ ↦ Nat.cast_smul_eq_nsmul ℂ _ _)
    (fun _ _ ↦ funext fun _ ↦ Int.cast_smul_eq_zsmul ℂ _ _)

/-- Complex module structure on `PeriodicGevreySpace d r s φ E` (inducing `SMul ℝ` and `Module ℝ`
via `Module.complexToReal`). -/
instance : Module ℂ (PeriodicGevreySpace d r s φ E) :=
  coeff_injective.module ℂ ⟨⟨PeriodicGevreySpace.coeff, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

@[simp] theorem real_smul_coeff (a : ℝ) (u : PeriodicGevreySpace d r s φ E) (k : Fin d → ℤ) :
    (a • u).coeff k = a • u.coeff k := by rw [← Complex.coe_smul, smul_coeff, Complex.coe_smul]

private def coeffLinearMap : PeriodicGevreySpace d r s φ E →ₗ[ℂ] (Fin d → ℤ) → E where
  toFun := PeriodicGevreySpace.coeff
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem sum_coeff {ι : Type*} (S : Finset ι) (u : ι → PeriodicGevreySpace d r s φ E)
    (k : Fin d → ℤ) : (∑ i ∈ S, u i).coeff k = ∑ i ∈ S, (u i).coeff k := by
  have h := congrFun (map_sum (coeffLinearMap (d := d) (r := r) (s := s) (φ := φ) (E := E)) u S) k
  simpa only [coeffLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply] using h

private theorem hasSum_subtype_ne_zero {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {f : (Fin d → ℤ) → α} (hf0 : f 0 = 0) {a : α} :
    HasSum (fun k : {k : Fin d → ℤ // k ≠ 0} ↦ f k.1) a ↔ HasSum f a := by
  refine hasSum_subtype_iff_of_support_subset (s := {k : Fin d → ℤ | k ≠ 0}) fun k hk ↦ ?_
  rw [Set.mem_ofPred_eq]
  rintro rfl; exact hk hf0

private theorem summable_subtype_ne_zero {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {f : (Fin d → ℤ) → α} (hf0 : f 0 = 0) :
    Summable (fun k : {k : Fin d → ℤ // k ≠ 0} ↦ f k.1) ↔ Summable f :=
  ⟨fun ⟨a, ha⟩ ↦ ⟨a, (hasSum_subtype_ne_zero hf0).1 ha⟩,
    fun ⟨a, ha⟩ ↦ ⟨a, (hasSum_subtype_ne_zero hf0).2 ha⟩⟩

/-- Weighted nonzero-mode Fourier map into `ℓ²({k : Fin d → ℤ // k ≠ 0}, E)`. -/
def toℓ2 (u : PeriodicGevreySpace d r s φ E) :
    lp (fun _ : {k : Fin d → ℤ // k ≠ 0} ↦ E) 2 :=
  ⟨fun k ↦ gevreyWeight r s φ k.1 • u.coeff k.1, show Memℓp _ 2 from by
    rw [memℓp_gen_iff (by norm_num)]
    exact (summable_subtype_ne_zero (by simp [u.coeff_zero])).2
      ((memℓp_gen_iff (by norm_num)).1 u.memℓp)⟩

theorem toℓ2_def (u : PeriodicGevreySpace d r s φ E) :
    (toℓ2 u : {k : Fin d → ℤ // k ≠ 0} → E) =
      fun k ↦ gevreyWeight r s φ k.1 • u.coeff k.1 := by rfl
@[simp, grind =] theorem toℓ2_apply (u : PeriodicGevreySpace d r s φ E)
    (k : {k : Fin d → ℤ // k ≠ 0}) : toℓ2 u k = gevreyWeight r s φ k.1 • u.coeff k.1 := by rfl

/-- Inverse of `toℓ2`, reconstructing a mean-free Gevrey element from weighted nonzero modes. -/
def ofℓ2 (x : lp (fun _ : {k : Fin d → ℤ // k ≠ 0} ↦ E) 2) :
    PeriodicGevreySpace d r s φ E where
  coeff k := if hk : k = 0 then 0 else (gevreyWeight r s φ k)⁻¹ • x ⟨k, hk⟩
  coeff_zero := by simp
  memℓp := by
    rw [memℓp_gen_iff (by norm_num)]
    refine (summable_subtype_ne_zero (by simp)).1 ?_
    convert (memℓp_gen_iff (by norm_num)).1 (lp.memℓp x) using 1
    ext ⟨k, hk⟩
    simp only [hk, ↓reduceDIte, smul_smul, mul_inv_cancel₀ (gevreyWeight_pos r s φ k).ne', one_smul]

theorem ofℓ2_def (x : lp (fun _ : {k : Fin d → ℤ // k ≠ 0} ↦ E) 2) :
    (ofℓ2 (r := r) (s := s) (φ := φ) x).coeff =
      fun k ↦ if hk : k = 0 then 0 else (gevreyWeight r s φ k)⁻¹ • x ⟨k, hk⟩ := by rfl
@[simp] theorem ofℓ2_coeff_of_ne_zero (x : lp (fun _ : {k : Fin d → ℤ // k ≠ 0} ↦ E) 2)
    {k : Fin d → ℤ} (hk : k ≠ 0) :
    (ofℓ2 (r := r) (s := s) (φ := φ) x).coeff k = (gevreyWeight r s φ k)⁻¹ • x ⟨k, hk⟩ := by
  simp [ofℓ2_def, hk]

/-- Complex linear equivalence between `PeriodicGevreySpace d r s φ E` and
`ℓ²({k : Fin d → ℤ // k ≠ 0}, E)`. -/
def toℓ2Equiv :
    PeriodicGevreySpace d r s φ E ≃ₗ[ℂ] lp (fun _ : {k : Fin d → ℤ // k ≠ 0} ↦ E) 2 where
  toFun := toℓ2
  map_add' u v := by ext k; simp [smul_add]
  map_smul' c u := by
    ext k; simp only [toℓ2_apply, smul_coeff, RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply]
    exact smul_comm (gevreyWeight r s φ k.1) c (u.coeff k.1)
  invFun := ofℓ2
  left_inv u := by
    ext k; by_cases hk : k = 0
    · subst hk; simp [u.coeff_zero]
    · simp only [ofℓ2_coeff_of_ne_zero _ hk, toℓ2_apply, smul_smul,
        inv_mul_cancel₀ (gevreyWeight_pos r s φ k).ne', one_smul]
  right_inv x := by
    ext ⟨k, hk⟩
    simp only [toℓ2_apply, ofℓ2_coeff_of_ne_zero _ hk, smul_smul,
      mul_inv_cancel₀ (gevreyWeight_pos r s φ k).ne', one_smul]

@[simp] theorem toℓ2Equiv_apply (u : PeriodicGevreySpace d r s φ E) :
    toℓ2Equiv u = toℓ2 u := by rfl
@[simp] theorem toℓ2Equiv_symm_apply (x : lp (fun _ : {k : Fin d → ℤ // k ≠ 0} ↦ E) 2) :
    (toℓ2Equiv (d := d) (r := r) (s := s) (φ := φ) (E := E)).symm x = ofℓ2 x := by rfl

/-- Normed group structure induced from `ℓ²({k : Fin d → ℤ // k ≠ 0}, E)`. -/
instance : NormedAddCommGroup (PeriodicGevreySpace d r s φ E) :=
  NormedAddCommGroup.induced _ _
    (toℓ2Equiv : PeriodicGevreySpace d r s φ E ≃ₗ[ℂ] _) toℓ2Equiv.injective

/-- Complex normed space structure on `PeriodicGevreySpace d r s φ E`. -/
instance : NormedSpace ℂ (PeriodicGevreySpace d r s φ E) :=
  NormedSpace.induced ℂ _ _ (toℓ2Equiv : PeriodicGevreySpace d r s φ E ≃ₗ[ℂ] _)

/-- Complex inner product space structure on `PeriodicGevreySpace d r s φ E`. -/
instance : InnerProductSpace ℂ (PeriodicGevreySpace d r s φ E) :=
  InnerProductSpace.induced (toℓ2Equiv : PeriodicGevreySpace d r s φ E ≃ₗ[ℂ] _)

@[simp] theorem norm_toℓ2 (u : PeriodicGevreySpace d r s φ E) : ‖toℓ2 u‖ = ‖u‖ := by rfl
@[simp] theorem inner_toℓ2 (u v : PeriodicGevreySpace d r s φ E) :
    ⟪toℓ2 u, toℓ2 v⟫_ℂ = ⟪u, v⟫_ℂ := by rfl

/-- Isometric complex linear equivalence with `ℓ²({k : Fin d → ℤ // k ≠ 0}, E)`. -/
def toℓ2ₗᵢ :
    PeriodicGevreySpace d r s φ E ≃ₗᵢ[ℂ] lp (fun _ : {k : Fin d → ℤ // k ≠ 0} ↦ E) 2 :=
  { toℓ2Equiv with norm_map' := norm_toℓ2 }

@[simp] theorem toℓ2ₗᵢ_apply (u : PeriodicGevreySpace d r s φ E) : toℓ2ₗᵢ u = toℓ2 u := by rfl
@[simp] theorem toℓ2ₗᵢ_symm_apply (x : lp (fun _ : {k : Fin d → ℤ // k ≠ 0} ↦ E) 2) :
    (toℓ2ₗᵢ (d := d) (r := r) (s := s) (φ := φ) (E := E)).symm x = ofℓ2 x := by rfl

/-- Completeness of `PeriodicGevreySpace d r s φ E` when the fiber `E` is complete. -/
instance [CompleteSpace E] : CompleteSpace (PeriodicGevreySpace d r s φ E) :=
  (toℓ2ₗᵢ (d := d) (r := r) (s := s) (φ := φ) (E := E)).toIsometryEquiv.completeSpace_iff.2
    inferInstance

private theorem hasSum_sq_gevreyWeight_mul_norm_coeff (u : PeriodicGevreySpace d r s φ E) :
    HasSum (fun k : Fin d → ℤ ↦ (gevreyWeight r s φ k * ‖u.coeff k‖) ^ 2) (‖u‖ ^ 2) := by
  refine (hasSum_subtype_ne_zero (by simp [u.coeff_zero])).1 ?_
  have h := lp.hasSum_norm (p := 2) (by norm_num) (toℓ2 u)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, toℓ2_apply, norm_smul, norm_gevreyWeight,
    norm_toℓ2] using h

/-- Parseval's norm identity for `PeriodicGevreySpace d r s φ E`. -/
theorem hasSum_norm_sq (u : PeriodicGevreySpace d r s φ E) :
    HasSum (fun k : Fin d → ℤ ↦ gevreyWeight r s φ k ^ 2 * ‖u.coeff k‖ ^ 2) (‖u‖ ^ 2) := by
  convert hasSum_sq_gevreyWeight_mul_norm_coeff u using 2 with k; ring

/-- Parseval's norm formula `‖u‖ ^ 2 = ∑' k, gevreyWeight r s φ k ^ 2 * ‖u.coeff k‖ ^ 2`. -/
theorem norm_sq_eq_tsum (u : PeriodicGevreySpace d r s φ E) :
    ‖u‖ ^ 2 = ∑' k : Fin d → ℤ, gevreyWeight r s φ k ^ 2 * ‖u.coeff k‖ ^ 2 :=
  (hasSum_norm_sq u).tsum_eq.symm

/-- Parseval's inner product identity for `PeriodicGevreySpace d r s φ E`. -/
theorem hasSum_inner (u v : PeriodicGevreySpace d r s φ E) :
    HasSum (fun k : Fin d → ℤ ↦
      ((gevreyWeight r s φ k ^ 2 : ℝ) : ℂ) * ⟪u.coeff k, v.coeff k⟫_ℂ) ⟪u, v⟫_ℂ := by
  refine (hasSum_subtype_ne_zero (by simp [u.coeff_zero])).1 ?_
  rw [← inner_toℓ2 u v]
  convert lp.hasSum_inner (toℓ2 u) (toℓ2 v) using 1
  ext k
  rw [toℓ2_apply, toℓ2_apply, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, sq]

/-- Each weighted Fourier coefficient is bounded by the Gevrey norm. -/
theorem norm_coeff_le (u : PeriodicGevreySpace d r s φ E) (k : Fin d → ℤ) :
    gevreyWeight r s φ k * ‖u.coeff k‖ ≤ ‖u‖ := by
  by_cases hk : k = 0
  · subst hk; simp [u.coeff_zero, norm_nonneg u]
  · have h := lp.norm_apply_le_norm (by norm_num) (toℓ2 u) ⟨k, hk⟩
    simpa only [toℓ2_apply, norm_smul, norm_gevreyWeight, norm_toℓ2] using h

/-- Continuous evaluation of the `k`-th Fourier coefficient on `PeriodicGevreySpace d r s φ E`. -/
def coeffCLM (r s φ : ℝ) (k : Fin d → ℤ) : PeriodicGevreySpace d r s φ E →L[ℂ] E :=
  (LinearMap.proj k ∘ₗ coeffLinearMap).mkContinuous (gevreyWeight r s φ k)⁻¹ fun u ↦ by
    change ‖u.coeff k‖ ≤ (gevreyWeight r s φ k)⁻¹ * ‖u‖
    rw [le_inv_mul_iff₀ (gevreyWeight_pos r s φ k)]; exact norm_coeff_le u k

theorem coeffCLM_def (r s φ : ℝ) (k : Fin d → ℤ) (u : PeriodicGevreySpace d r s φ E) :
    coeffCLM r s φ k u = u.coeff k := by rfl
@[simp, grind =] theorem coeffCLM_apply (r s φ : ℝ) (k : Fin d → ℤ)
    (u : PeriodicGevreySpace d r s φ E) : coeffCLM r s φ k u = u.coeff k := by rfl

/-- Single-mode Fourier monomial at frequency `k` with amplitude `v` (`0` when `k = 0`). -/
def single (r s φ : ℝ) (k : Fin d → ℤ) (v : E) : PeriodicGevreySpace d r s φ E where
  coeff m := if m = k ∧ k ≠ 0 then v else 0
  coeff_zero := by split_ifs with h <;> [exact absurd h.1.symm h.2; rfl]
  memℓp := by
    by_cases hk : k = 0
    · subst hk; simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, smul_zero]
      exact zero_memℓp
    · convert lp.memℓp (lp.single (E := fun _ : Fin d → ℤ ↦ E) 2 k (gevreyWeight r s φ k • v))
        using 1
      ext m; by_cases hm : m = k
      · subst hm; simp [hk]
      · simp [hm]

theorem single_def (r s φ : ℝ) (k : Fin d → ℤ) (v : E) :
    (single r s φ k v).coeff = fun m ↦ if m = k ∧ k ≠ 0 then v else 0 := by rfl
@[simp, grind =] theorem single_coeff (r s φ : ℝ) (k m : Fin d → ℤ) (v : E) :
    (single r s φ k v).coeff m = if m = k ∧ k ≠ 0 then v else 0 := by rfl
theorem single_coeff_of_ne_zero (r s φ : ℝ) {k : Fin d → ℤ} (hk : k ≠ 0) (m : Fin d → ℤ) (v : E) :
    (single r s φ k v).coeff m = if m = k then v else 0 := by simp [hk]
@[simp] theorem single_zero_left (r s φ : ℝ) (v : E) : single r s φ (0 : Fin d → ℤ) v = 0 := by
  ext m; simp
@[simp] theorem single_zero_right (r s φ : ℝ) (k : Fin d → ℤ) : single r s φ k (0 : E) = 0 := by
  ext m; simp
theorem single_add (r s φ : ℝ) (k : Fin d → ℤ) (v w : E) :
    single r s φ k (v + w) = single r s φ k v + single r s φ k w := by
  ext m; simp only [single_coeff, add_coeff]; split_ifs <;> simp
theorem single_smul (r s φ : ℝ) (k : Fin d → ℤ) (c : ℂ) (v : E) :
    single r s φ k (c • v) = c • single r s φ k v := by
  ext m; simp only [single_coeff, smul_coeff]; split_ifs <;> simp

@[simp] theorem toℓ2_single_of_ne_zero (r s φ : ℝ) {k : Fin d → ℤ} (hk : k ≠ 0) (v : E) :
    toℓ2 (single r s φ k v) = lp.single 2 ⟨k, hk⟩ (gevreyWeight r s φ k • v) := by
  ext ⟨m, hm⟩; by_cases hmk : m = k
  · subst hmk; simp [hk]
  · have hne : (⟨m, hm⟩ : {n : Fin d → ℤ // n ≠ 0}) ≠ ⟨k, hk⟩ :=
      fun h ↦ hmk (congrArg Subtype.val h)
    simp [hmk, hne]

/-- The Gevrey norm of `single r s φ k v` for `k ≠ 0` is `gevreyWeight r s φ k * ‖v‖`. -/
@[simp] theorem norm_single_of_ne_zero (r s φ : ℝ) {k : Fin d → ℤ} (hk : k ≠ 0) (v : E) :
    ‖single r s φ k v‖ = gevreyWeight r s φ k * ‖v‖ := by
  rw [← norm_toℓ2, toℓ2_single_of_ne_zero r s φ hk v, lp.norm_single (by norm_num), norm_smul,
    norm_gevreyWeight]

/-- Unconditional Fourier series expansion of `u : PeriodicGevreySpace d r s φ E` in norm. -/
theorem hasSum_single (u : PeriodicGevreySpace d r s φ E) :
    HasSum (fun k : Fin d → ℤ ↦ single r s φ k (u.coeff k)) u := by
  refine (hasSum_subtype_ne_zero (by simp)).1 ?_
  have h := (lp.hasSum_single (p := 2) (by norm_num) (toℓ2 u)).mapL
    ((toℓ2ₗᵢ (d := d) (r := r) (s := s) (φ := φ) (E := E)).symm.toContinuousLinearEquiv :
      _ →L[ℂ] PeriodicGevreySpace d r s φ E)
  convert h using 1
  · ext ⟨k, hk⟩ : 1; apply toℓ2Equiv.injective
    simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      toℓ2ₗᵢ_symm_apply, toℓ2Equiv_apply, toℓ2_single_of_ne_zero r s φ hk]
    rw [← toℓ2Equiv_apply, ← toℓ2Equiv_symm_apply, LinearEquiv.apply_symm_apply]; simp
  · simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      toℓ2ₗᵢ_symm_apply]
    exact (toℓ2Equiv.symm_apply_apply u).symm

/-- Dominated convergence in `PeriodicGevreySpace d r s φ E`. -/
theorem tendsto_of_tendsto_coeff {α : Type*} {l : Filter α}
    {u : α → PeriodicGevreySpace d r s φ E} {v : PeriodicGevreySpace d r s φ E}
    {bound : (Fin d → ℤ) → ℝ} (hbound : Summable bound)
    (hcoeff : ∀ k, Tendsto (fun x ↦ (u x).coeff k) l (𝓝 (v.coeff k)))
    (hle : ∀ᶠ x in l, ∀ k, (gevreyWeight r s φ k * ‖(u x).coeff k - v.coeff k‖) ^ 2 ≤ bound k) :
    Tendsto u l (𝓝 v) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun x ↦ ‖u x - v‖ ^ 2) l (𝓝 0) := by
    have hlim (k : Fin d → ℤ) :
        Tendsto (fun x ↦ (gevreyWeight r s φ k * ‖(u x).coeff k - v.coeff k‖) ^ 2) l (𝓝 0) := by
      have h := ((hcoeff k).sub_const (v.coeff k)).norm
      rw [sub_self, norm_zero] at h
      simpa using (h.const_mul (gevreyWeight r s φ k)).pow 2
    have h := tendsto_tsum_of_dominated_convergence hbound hlim
      (hle.mono fun x hx k ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx k)
    simp only [tsum_zero] at h
    exact h.congr fun x ↦ by rw [← (hasSum_sq_gevreyWeight_mul_norm_coeff (u x - v)).tsum_eq]; simp
  have h := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using h

end HilbertSpace

/-! ### 3. Nested Continuous Inclusions and `PeriodicBoxSobolev` Bridge -/

section InclusionsAndSobolevBridge

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem norm_le_of_forall_weight_le {r₁ s₁ φ₁ r₂ s₂ φ₂ : ℝ}
    {u : PeriodicGevreySpace d r₂ s₂ φ₂ E} {v : PeriodicGevreySpace d r₁ s₁ φ₁ E}
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, gevreyWeight r₁ s₁ φ₁ k * ‖v.coeff k‖ ≤ C * (gevreyWeight r₂ s₂ φ₂ k * ‖u.coeff k‖)) :
    ‖v‖ ≤ C * ‖u‖ := by
  have hle : ‖v‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun k ↦ ?_) (hasSum_sq_gevreyWeight_mul_norm_coeff v)
      ((hasSum_sq_gevreyWeight_mul_norm_coeff u).mul_left (C ^ 2))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (gevreyWeight_nonneg r₁ s₁ φ₁ k) (norm_nonneg _)) (h k) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) two_ne_zero).1 hle

private theorem memℓp_of_forall_weight_le {r₁ s₁ φ₁ r₂ s₂ φ₂ : ℝ}
    {u : PeriodicGevreySpace d r₂ s₂ φ₂ E} {c : (Fin d → ℤ) → E} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, gevreyWeight r₁ s₁ φ₁ k * ‖c k‖ ≤ C * (gevreyWeight r₂ s₂ φ₂ k * ‖u.coeff k‖)) :
    Memℓp (fun k ↦ gevreyWeight r₁ s₁ φ₁ k • c k) 2 := by
  refine (u.memℓp.const_smul C).mono' fun k ↦ ?_
  rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul, norm_gevreyWeight, norm_gevreyWeight,
    Real.norm_of_nonneg hC]
  exact h k

private theorem gevreyWeight_mul_norm_le {r₁ r₂ s φ₁ φ₂ : ℝ} (hr : r₁ ≤ r₂) (hφ : φ₁ ≤ φ₂)
    (hs : 0 ≤ s) (u : PeriodicGevreySpace d r₂ s φ₂ E) (k : Fin d → ℤ) :
    gevreyWeight r₁ s φ₁ k * ‖u.coeff k‖ ≤ 1 * (gevreyWeight r₂ s φ₂ k * ‖u.coeff k‖) := by
  rw [one_mul]; exact mul_le_mul_of_nonneg_right (gevreyWeight_le_of_le hr hφ hs k) (norm_nonneg _)

/-- Continuous inclusion between periodic Gevrey spaces when `r₁ ≤ r₂`, `φ₁ ≤ φ₂`, and `0 ≤ s`. -/
def inclusion {r₁ r₂ s φ₁ φ₂ : ℝ} (hr : r₁ ≤ r₂) (hφ : φ₁ ≤ φ₂) (hs : 0 ≤ s) :
    PeriodicGevreySpace d r₂ s φ₂ E →L[ℂ] PeriodicGevreySpace d r₁ s φ₁ E :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u.coeff, u.coeff_zero,
        memℓp_of_forall_weight_le zero_le_one (gevreyWeight_mul_norm_le hr hφ hs u)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun u ↦ norm_le_of_forall_weight_le zero_le_one (gevreyWeight_mul_norm_le hr hφ hs u)

theorem inclusion_def {r₁ r₂ s φ₁ φ₂ : ℝ} (hr : r₁ ≤ r₂) (hφ : φ₁ ≤ φ₂) (hs : 0 ≤ s)
    (u : PeriodicGevreySpace d r₂ s φ₂ E) : (inclusion hr hφ hs u).coeff = u.coeff := by rfl
@[simp, grind =] theorem inclusion_coeff {r₁ r₂ s φ₁ φ₂ : ℝ} (hr : r₁ ≤ r₂) (hφ : φ₁ ≤ φ₂)
    (hs : 0 ≤ s) (u : PeriodicGevreySpace d r₂ s φ₂ E) (k : Fin d → ℤ) :
    (inclusion hr hφ hs u).coeff k = u.coeff k := by rfl

/-- The Gevrey inclusion `inclusion hr hφ hs` is a contraction. -/
theorem norm_inclusion_le {r₁ r₂ s φ₁ φ₂ : ℝ} (hr : r₁ ≤ r₂) (hφ : φ₁ ≤ φ₂) (hs : 0 ≤ s)
    (u : PeriodicGevreySpace d r₂ s φ₂ E) : ‖inclusion hr hφ hs u‖ ≤ ‖u‖ := by
  simpa using norm_le_of_forall_weight_le (u := u) (v := inclusion hr hφ hs u) zero_le_one
    (gevreyWeight_mul_norm_le hr hφ hs u)

/-- Injectivity of `inclusion hr hφ hs`. -/
theorem inclusion_injective {r₁ r₂ s φ₁ φ₂ : ℝ} (hr : r₁ ≤ r₂) (hφ : φ₁ ≤ φ₂) (hs : 0 ≤ s) :
    Function.Injective (inclusion (d := d) (E := E) hr hφ hs) :=
  fun _ _ h ↦ PeriodicGevreySpace.ext <| funext fun k ↦ by
    simpa only [inclusion_coeff] using congrArg (fun w ↦ w.coeff k) h

@[simp] theorem inclusion_comp {r₁ r₂ r₃ s φ₁ φ₂ φ₃ : ℝ} (hr₁ : r₁ ≤ r₂) (hr₂ : r₂ ≤ r₃)
    (hφ₁ : φ₁ ≤ φ₂) (hφ₂ : φ₂ ≤ φ₃) (hs : 0 ≤ s) (u : PeriodicGevreySpace d r₃ s φ₃ E) :
    inclusion hr₁ hφ₁ hs (inclusion hr₂ hφ₂ hs u) =
      inclusion (hr₁.trans hr₂) (hφ₁.trans hφ₂) hs u := by ext k; simp
@[simp] theorem inclusion_refl {r s φ : ℝ} (hs : 0 ≤ s) (u : PeriodicGevreySpace d r s φ E) :
    inclusion le_rfl le_rfl hs u = u := by ext k; simp

private theorem sobolevWeight_twoPiVec_le_of_ne_zero {r s φ : ℝ} (hφ : 0 ≤ φ) (hs : 0 ≤ s)
    {k : Fin d → ℤ} (hk : k ≠ 0) :
    PeriodicBox.sobolevWeight (twoPiVec d) r k ≤
      (2 : ℝ) ^ (max r 0 / 2) * gevreyWeight r s φ k := by
  have hk1 : 1 ≤ freqNorm k := one_le_freqNorm_of_ne_zero hk
  have hk0 : 0 < freqNorm k := zero_lt_one.trans_le hk1
  have hsq1 : 1 ≤ freqNorm k ^ 2 := one_le_pow₀ hk1
  have hfreq : PeriodicBox.freqSq (twoPiVec d) k = freqNorm k ^ 2 := by
    rw [freqSq_twoPiVec, freqNorm_sq]
  have hrpow_sq : (freqNorm k ^ 2) ^ (r / 2) = freqNorm k ^ r := by
    rw [← Real.rpow_natCast (freqNorm k) 2, ← Real.rpow_mul hk0.le]; congr 1; ring
  have hg0 : freqNorm k ^ r = gevreyWeight r s 0 k := by simp [gevreyWeight_of_ne_zero r s 0 hk]
  have hmono : gevreyWeight r s 0 k ≤ gevreyWeight r s φ k :=
    gevreyWeight_le_of_le le_rfl hφ hs k
  rw [PeriodicBox.sobolevWeight_def, hfreq]
  rcases le_or_gt r 0 with hr | hr
  · rw [max_eq_right hr, zero_div, Real.rpow_zero, one_mul]
    have hle : (1 + freqNorm k ^ 2) ^ (r / 2) ≤ (freqNorm k ^ 2) ^ (r / 2) :=
      Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hk0) (by linarith) (by linarith)
    exact hle.trans (hrpow_sq.trans_le (hg0.le.trans hmono))
  · rw [max_eq_left hr.le]
    have hle : (1 + freqNorm k ^ 2) ^ (r / 2) ≤ (2 * freqNorm k ^ 2) ^ (r / 2) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    rw [Real.mul_rpow zero_le_two (sq_nonneg _), hrpow_sq, hg0] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left hmono (by positivity))

private theorem normWeight_mul_coeff_le_gevrey {r s φ : ℝ} (hφ : 0 ≤ φ) (hs : 0 ≤ s)
    (u : PeriodicGevreySpace d r s φ ℂ) (k : Fin d → ℤ) :
    PeriodicBox.normWeight (twoPiVec d) r k * ‖u.coeff k‖ ≤
      ((2 : ℝ) ^ (max r 0 / 2) * Real.sqrt ((2 * Real.pi) ^ d)) *
        (gevreyWeight r s φ k * ‖u.coeff k‖) := by
  by_cases hk : k = 0
  · subst hk; simp [u.coeff_zero]
  · rw [PeriodicBox.normWeight_def, boxVol_twoPiVec]
    have h := sobolevWeight_twoPiVec_le_of_ne_zero (d := d) (r := r) hφ hs hk
    calc
      Real.sqrt ((2 * Real.pi) ^ d) * PeriodicBox.sobolevWeight (twoPiVec d) r k * ‖u.coeff k‖
        ≤ Real.sqrt ((2 * Real.pi) ^ d) *
            ((2 : ℝ) ^ (max r 0 / 2) * gevreyWeight r s φ k) * ‖u.coeff k‖ := by gcongr
      _ = ((2 : ℝ) ^ (max r 0 / 2) * Real.sqrt ((2 * Real.pi) ^ d)) *
            (gevreyWeight r s φ k * ‖u.coeff k‖) := by ring

private def toPeriodicBoxSobolevAux {r s φ : ℝ} (hφ : 0 ≤ φ) (hs : 0 ≤ s)
    (u : PeriodicGevreySpace d r s φ ℂ) : PeriodicBox.PeriodicBoxSobolev (twoPiVec d) r where
  coeff := u.coeff
  memℓp := by
    let C : ℝ := (2 : ℝ) ^ (max r 0 / 2) * Real.sqrt ((2 * Real.pi) ^ d)
    have hC : 0 ≤ C := by positivity
    refine (u.memℓp.const_smul C).mono' fun k ↦ ?_
    rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul,
      Real.norm_of_nonneg (PeriodicBox.normWeight_nonneg _ _ _),
      norm_gevreyWeight, Real.norm_of_nonneg hC]
    exact normWeight_mul_coeff_le_gevrey hφ hs u k

private theorem norm_toPeriodicBoxSobolevAux_le {r s φ : ℝ} (hφ : 0 ≤ φ) (hs : 0 ≤ s)
    (u : PeriodicGevreySpace d r s φ ℂ) :
    ‖toPeriodicBoxSobolevAux hφ hs u‖ ≤
      ((2 : ℝ) ^ (max r 0 / 2) * Real.sqrt ((2 * Real.pi) ^ d)) * ‖u‖ := by
  let C : ℝ := (2 : ℝ) ^ (max r 0 / 2) * Real.sqrt ((2 * Real.pi) ^ d)
  have hC : 0 ≤ C := by positivity
  have hsq : ‖toPeriodicBoxSobolevAux hφ hs u‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun k ↦ ?_)
      (PeriodicBox.hasSum_norm_sq (toPeriodicBoxSobolevAux hφ hs u))
      ((hasSum_sq_gevreyWeight_mul_norm_coeff u).mul_left (C ^ 2))
    have hk := normWeight_mul_coeff_le_gevrey hφ hs u k
    have hsqk := pow_le_pow_left₀
      (mul_nonneg (PeriodicBox.normWeight_nonneg _ _ _) (norm_nonneg _)) hk 2
    rw [mul_pow, PeriodicBox.normWeight_sq, mul_pow] at hsqk
    exact hsqk
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) two_ne_zero).1 hsq

/-- Continuous linear embedding into `PeriodicBox.PeriodicBoxSobolev (twoPiVec d) r`. -/
def toPeriodicBoxSobolev {r s φ : ℝ} (hφ : 0 ≤ φ) (hs : 0 ≤ s) :
    PeriodicGevreySpace d r s φ ℂ →L[ℂ] PeriodicBox.PeriodicBoxSobolev (twoPiVec d) r :=
  LinearMap.mkContinuous
    { toFun := toPeriodicBoxSobolevAux hφ hs
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ((2 : ℝ) ^ (max r 0 / 2) * Real.sqrt ((2 * Real.pi) ^ d))
    (norm_toPeriodicBoxSobolevAux_le hφ hs)

theorem toPeriodicBoxSobolev_def {r s φ : ℝ} (hφ : 0 ≤ φ) (hs : 0 ≤ s)
    (u : PeriodicGevreySpace d r s φ ℂ) :
    (toPeriodicBoxSobolev hφ hs u).coeff = u.coeff := by rfl
@[simp, grind =] theorem toPeriodicBoxSobolev_coeff {r s φ : ℝ} (hφ : 0 ≤ φ) (hs : 0 ≤ s)
    (u : PeriodicGevreySpace d r s φ ℂ) (k : Fin d → ℤ) :
    (toPeriodicBoxSobolev hφ hs u).coeff k = u.coeff k := by rfl

/-- Injectivity of `toPeriodicBoxSobolev hφ hs`. -/
theorem toPeriodicBoxSobolev_injective {r s φ : ℝ} (hφ : 0 ≤ φ) (hs : 0 ≤ s) :
    Function.Injective (toPeriodicBoxSobolev (d := d) (r := r) hφ hs) :=
  fun _ _ h ↦ PeriodicGevreySpace.ext <| funext fun k ↦ by
    simpa only [toPeriodicBoxSobolev_coeff] using congrArg (fun w ↦ w.coeff k) h

/-- General operator-norm bound for `toPeriodicBoxSobolev` across arbitrary real `r`. -/
theorem norm_toPeriodicBoxSobolev_le_max {r s φ : ℝ} (hφ : 0 ≤ φ) (hs : 0 ≤ s)
    (u : PeriodicGevreySpace d r s φ ℂ) :
    ‖toPeriodicBoxSobolev hφ hs u‖ ≤
      (2 : ℝ) ^ (max r 0 / 2) * Real.sqrt ((2 * Real.pi) ^ d) * ‖u‖ :=
  norm_toPeriodicBoxSobolevAux_le hφ hs u

/-- Upper Sobolev norm bound for `0 ≤ r`. -/
theorem norm_toPeriodicBoxSobolev_le {r s φ : ℝ} (hr : 0 ≤ r) (hφ : 0 ≤ φ) (hs : 0 ≤ s)
    (u : PeriodicGevreySpace d r s φ ℂ) :
    ‖toPeriodicBoxSobolev hφ hs u‖ ≤
      (2 : ℝ) ^ (r / 2) * Real.sqrt ((2 * Real.pi) ^ d) * ‖u‖ := by
  simpa only [max_eq_left hr] using norm_toPeriodicBoxSobolev_le_max hφ hs u

/-- Sharp upper Sobolev norm bound for `r ≤ 0`. -/
theorem norm_toPeriodicBoxSobolev_le_of_nonpos {r s φ : ℝ} (hr : r ≤ 0) (hφ : 0 ≤ φ) (hs : 0 ≤ s)
    (u : PeriodicGevreySpace d r s φ ℂ) :
    ‖toPeriodicBoxSobolev hφ hs u‖ ≤ Real.sqrt ((2 * Real.pi) ^ d) * ‖u‖ := by
  simpa only [max_eq_right hr, zero_div, Real.rpow_zero, one_mul] using
    norm_toPeriodicBoxSobolev_le_max hφ hs u

/-- Lower Sobolev norm equivalence at `φ = 0` when `0 ≤ r`. -/
theorem le_norm_toPeriodicBoxSobolev_zero_phi {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (u : PeriodicGevreySpace d r s 0 ℂ) :
    Real.sqrt ((2 * Real.pi) ^ d) * ‖u‖ ≤ ‖toPeriodicBoxSobolev (le_refl 0) hs u‖ := by
  have hsq : (Real.sqrt ((2 * Real.pi) ^ d) * ‖u‖) ^ 2 ≤
      ‖toPeriodicBoxSobolev (le_refl 0) hs u‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine hasSum_le (fun k ↦ ?_)
      ((hasSum_norm_sq u).mul_left ((2 * Real.pi) ^ d))
      (PeriodicBox.hasSum_norm_sq (toPeriodicBoxSobolev (le_refl 0) hs u))
    by_cases hk : k = 0
    · subst hk; simp [u.coeff_zero]
    · simp only [boxVol_twoPiVec, freqSq_twoPiVec, ← freqNorm_sq, toPeriodicBoxSobolev_coeff]
      have hk0 : 0 < freqNorm k := freqNorm_pos_of_ne_zero hk
      have hg : gevreyWeight r s 0 k ^ 2 = (freqNorm k ^ 2) ^ r := by
        rw [gevreyWeight_of_ne_zero r s 0 hk, zero_mul, Real.exp_zero, mul_one,
          ← Real.rpow_natCast (freqNorm k) 2, ← Real.rpow_natCast (freqNorm k ^ r) 2,
          ← Real.rpow_mul hk0.le, ← Real.rpow_mul hk0.le]; congr 1; ring
      rw [hg, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sq_nonneg _) (by linarith) hr)
          (by positivity)) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 hsq

/-- Exact Parseval rescaling identity at `r = 0` and `φ = 0`. -/
theorem norm_toPeriodicBoxSobolev_zero_eq {s : ℝ} (hs : 0 ≤ s)
    (u : PeriodicGevreySpace d 0 s 0 ℂ) :
    ‖toPeriodicBoxSobolev (r := 0) (le_refl 0) hs u‖ = Real.sqrt ((2 * Real.pi) ^ d) * ‖u‖ :=
  le_antisymm (norm_toPeriodicBoxSobolev_le_of_nonpos le_rfl le_rfl hs u)
    (le_norm_toPeriodicBoxSobolev_zero_phi le_rfl hs u)

end InclusionsAndSobolevBridge

/-! ### 4. Physical-Space Fourier Synthesis and Smoothness -/

section PhysicalSpaceEval

variable {d : ℕ}

/-- Multivariate Fourier character `exp(i ∑ i, k i * x i)` on `(ℝ / 2πℤ)^d`. -/
def torusChar (k : Fin d → ℤ) (x : Fin d → ℝ) : ℂ :=
  Complex.exp (Complex.I * ((∑ i : Fin d, (k i : ℝ) * x i : ℝ) : ℂ))

theorem torusChar_def (k : Fin d → ℤ) (x : Fin d → ℝ) :
    torusChar k x = Complex.exp (Complex.I * ((∑ i : Fin d, (k i : ℝ) * x i : ℝ) : ℂ)) := by rfl

/-- Exact identification of `torusChar` with `PeriodicBox.boxChar 0 (twoPiVec d)`. -/
theorem torusChar_eq_boxChar (k : Fin d → ℤ) (x : Fin d → ℝ) :
    torusChar k x = PeriodicBox.boxChar 0 (twoPiVec d) k x := by
  have hsub : (fun i : Fin d ↦ twoPiVec d i - (0 : Fin d → ℝ) i) = twoPiVec d := by ext i; simp
  rw [PeriodicBox.boxChar_def, hsub, torusChar_def]
  congr 3; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [freq_twoPiVec, Pi.zero_apply, sub_zero]

@[simp] theorem norm_torusChar (k : Fin d → ℤ) (x : Fin d → ℝ) : ‖torusChar k x‖ = 1 := by
  rw [torusChar_def, mul_comm, Complex.norm_exp_ofReal_mul_I]
@[simp] theorem torusChar_zero_left (x : Fin d → ℝ) : torusChar (0 : Fin d → ℤ) x = 1 := by
  simp [torusChar_def]
@[simp] theorem torusChar_zero_right (k : Fin d → ℤ) : torusChar k (0 : Fin d → ℝ) = 1 := by
  simp [torusChar_def]
theorem torusChar_add (k m : Fin d → ℤ) (x : Fin d → ℝ) :
    torusChar (k + m) x = torusChar k x * torusChar m x := by
  rw [torusChar_eq_boxChar, torusChar_eq_boxChar, torusChar_eq_boxChar, PeriodicBox.boxChar_add]
@[simp] theorem starRingEnd_torusChar (k : Fin d → ℤ) (x : Fin d → ℝ) :
    starRingEnd ℂ (torusChar k x) = torusChar (-k) x := by
  rw [torusChar_eq_boxChar, torusChar_eq_boxChar, PeriodicBox.starRingEnd_boxChar]

/-- Lattice `(2πℤ)^d`-periodicity of `torusChar k`. -/
theorem torusChar_periodic_zsmul (k : Fin d → ℤ) (x : Fin d → ℝ) (n : Fin d → ℤ) :
    torusChar k (fun i ↦ x i + (n i : ℝ) * (2 * Real.pi)) = torusChar k x := by
  rw [torusChar_eq_boxChar, torusChar_eq_boxChar]
  have hab : ∀ i : Fin d, (0 : Fin d → ℝ) i < twoPiVec d i := fun i ↦ twoPiVec_pos d i
  convert PeriodicBox.boxChar_periodic hab k x n using 2; ext i; simp

/-- Coordinatewise `2π`-periodicity of `torusChar k`. -/
theorem torusChar_periodic (k : Fin d → ℤ) (x : Fin d → ℝ) (i : Fin d) :
    torusChar k (Function.update x i (x i + 2 * Real.pi)) = torusChar k x := by
  convert torusChar_periodic_zsmul k x (Pi.single i 1) using 2
  ext j; by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- Continuity of `torusChar k`. -/
theorem continuous_torusChar (k : Fin d → ℤ) : Continuous (torusChar k) := by
  rw [funext (torusChar_eq_boxChar k)]
  exact PeriodicBox.continuous_boxChar 0 (twoPiVec d) k

section EvalAndSummability

variable {r s φ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Physical-space Fourier synthesis `eval u x = ∑' k, torusChar k x • u.coeff k`. -/
def eval (u : PeriodicGevreySpace d r s φ E) (x : Fin d → ℝ) : E :=
  ∑' k : Fin d → ℤ, torusChar k x • u.coeff k

theorem eval_def (u : PeriodicGevreySpace d r s φ E) (x : Fin d → ℝ) :
    eval u x = ∑' k : Fin d → ℤ, torusChar k x • u.coeff k := by rfl
@[simp] theorem eval_zero (x : Fin d → ℝ) :
    eval (0 : PeriodicGevreySpace d r s φ E) x = 0 := by simp [eval_def]
theorem eval_neg (u : PeriodicGevreySpace d r s φ E) (x : Fin d → ℝ) :
    eval (-u) x = -eval u x := by
  rw [eval_def, eval_def, ← tsum_neg]; exact tsum_congr fun k ↦ by simp

/-- Complex homogeneity of `eval`. -/
theorem eval_smul (c : ℂ) (u : PeriodicGevreySpace d r s φ E) (x : Fin d → ℝ) :
    eval (c • u) x = c • eval u x := by
  rw [eval_def, eval_def, ← tsum_const_smul'' c]
  exact tsum_congr fun k ↦ smul_comm (torusChar k x) c (u.coeff k)

/-- Compatibility of `eval` with `inclusion`. -/
@[simp] theorem eval_inclusion {r₁ r₂ φ₁ φ₂ : ℝ} (hr : r₁ ≤ r₂) (hφ : φ₁ ≤ φ₂) (hs : 0 ≤ s)
    (u : PeriodicGevreySpace d r₂ s φ₂ E) (x : Fin d → ℝ) :
    eval (inclusion hr hφ hs u) x = eval u x := by simp [eval_def]

@[simp] theorem eval_single_of_ne_zero (r s φ : ℝ) {k : Fin d → ℤ} (hk : k ≠ 0) (v : E)
    (x : Fin d → ℝ) : eval (single r s φ k v) x = torusChar k x • v := by
  rw [eval_def, tsum_eq_single k fun m hm ↦ by simp [hm]]; simp [hk]

/-- Coordinatewise `2π`-periodicity of `eval u`. -/
theorem eval_periodic (u : PeriodicGevreySpace d r s φ E) (x : Fin d → ℝ) (i : Fin d) :
    eval u (Function.update x i (x i + 2 * Real.pi)) = eval u x :=
  tsum_congr fun k ↦ by rw [torusChar_periodic]

/-- Lattice `(2πℤ)^d`-periodicity of `eval u`. -/
theorem eval_periodic_zsmul (u : PeriodicGevreySpace d r s φ E) (x : Fin d → ℝ) (n : Fin d → ℤ) :
    eval u (fun i ↦ x i + (n i : ℝ) * (2 * Real.pi)) = eval u x :=
  tsum_congr fun k ↦ by rw [torusChar_periodic_zsmul]

/-- Supercritical Sobolev summability of Fourier coefficient norms when `d / 2 < r`, `0 ≤ φ`,
`0 ≤ s`. -/
theorem summable_norm_coeff_of_gt (hr : (d : ℝ) / 2 < r) (hφ : 0 ≤ φ) (hs : 0 ≤ s)
    (u : PeriodicGevreySpace d r s φ E) : Summable fun k : Fin d → ℤ ↦ ‖u.coeff k‖ := by
  let v : PeriodicGevreySpace d r s φ ℂ :=
    { coeff := fun k ↦ (‖u.coeff k‖ : ℂ)
      coeff_zero := by simp [u.coeff_zero]
      memℓp := u.memℓp.mono' fun k ↦ by rw [norm_smul, norm_smul, Complex.norm_real, norm_norm] }
  exact (PeriodicBox.summable_norm_coeff hr (toPeriodicBoxSobolev hφ hs v)).congr
    fun k ↦ by simp [v]

/-- Exponential Gevrey decay dominates every polynomial weight `freqNorm k ^ m` when `0 < φ` and
`0 < s ≤ 1`. -/
theorem summable_freqNorm_pow_mul_norm_coeff_of_pos_phi (m : ℝ) (hφ : 0 < φ) (hs₀ : 0 < s)
    (hs₁ : s ≤ 1) (u : PeriodicGevreySpace d r s φ E) :
    Summable fun k : Fin d → ℤ ↦ freqNorm k ^ m * ‖u.coeff k‖ := by
  let R : ℝ := (d : ℝ) + 1
  have hR_gt : (d : ℝ) / 2 < R / 2 := by have := Nat.cast_nonneg (α := ℝ) d; linarith
  let N : ℕ := ⌈max (m - r + R) 0⌉₊
  let A : ℝ := (N.factorial : ℝ) / φ ^ N * (2 : ℝ) ^ (R / 2) * ‖u‖
  have hA : 0 ≤ A := by positivity
  have hbase : Summable fun k : Fin d → ℤ ↦
      A * (1 + PeriodicBox.freqSq (twoPiVec d) k) ^ (-(R / 2)) :=
    (PeriodicBox.summable_inv_one_add_freqSq_rpow (twoPiVec d) hR_gt).mul_left A
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (Real.rpow_nonneg (freqNorm_nonneg k) m) (norm_nonneg _))
    (fun k ↦ ?_) hbase
  by_cases hk : k = 0
  · subst hk; simp [u.coeff_zero, hA]
  · set t := freqNorm k
    have ht1 : 1 ≤ t := one_le_freqNorm_of_ne_zero hk
    have ht0 : 0 < t := zero_lt_one.trans_le ht1
    have hts : t ≤ t ^ (1 / s) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le ht1 (one_le_one_div hs₀ hs₁)
    have hexp_ge : (φ * t) ^ N / (N.factorial : ℝ) ≤ Real.exp (φ * t ^ (1 / s)) :=
      (Real.pow_div_factorial_le_exp (φ * t) (by positivity) N).trans
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hts hφ.le))
    have htN : t ^ (m - r + R) ≤
        ((N.factorial : ℝ) / φ ^ N) * Real.exp (φ * t ^ (1 / s)) := by
      have hmN : m - r + R ≤ (N : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
      have h1 : t ^ (m - r + R) ≤ t ^ N := by
        simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le ht1 hmN
      have hφN : 0 < φ ^ N := pow_pos hφ N
      have hfac : 0 < (N.factorial : ℝ) := Nat.cast_pos.2 N.factorial_pos
      have h2 : t ^ N ≤ ((N.factorial : ℝ) / φ ^ N) * Real.exp (φ * t ^ (1 / s)) := by
        have h3 : (φ * t) ^ N ≤ Real.exp (φ * t ^ (1 / s)) * (N.factorial : ℝ) :=
          (div_le_iff₀ hfac).1 hexp_ge
        rw [div_mul_eq_mul_div, le_div_iff₀ hφN]
        calc
          t ^ N * φ ^ N = (φ * t) ^ N := by rw [mul_comm, mul_pow]
          _ ≤ Real.exp (φ * t ^ (1 / s)) * (N.factorial : ℝ) := h3
          _ = (N.factorial : ℝ) * Real.exp (φ * t ^ (1 / s)) := mul_comm _ _
      exact h1.trans h2
    have hsplit : t ^ m = t ^ (m - r + R) * t ^ (-R) * t ^ r := by
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 1; ring
    have htR : t ^ (-R) ≤
        (2 : ℝ) ^ (R / 2) * (1 + PeriodicBox.freqSq (twoPiVec d) k) ^ (-(R / 2)) := by
      rw [freqSq_twoPiVec, ← freqNorm_sq]
      have hsq1 : 1 ≤ t ^ 2 := one_le_pow₀ ht1
      have hrp : (2 * t ^ 2) ^ (-(R / 2)) ≤ (1 + t ^ 2) ^ (-(R / 2)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.2 (by positivity))
      have h2t : (2 * t ^ 2) ^ (-(R / 2)) = (2 : ℝ) ^ (-(R / 2)) * t ^ (-R) := by
        rw [Real.mul_rpow zero_le_two (sq_nonneg _), ← Real.rpow_natCast t 2,
          ← Real.rpow_mul ht0.le]; congr 2; ring
      rw [h2t, Real.rpow_neg zero_le_two] at hrp
      exact (inv_mul_le_iff₀ (by positivity)).1 hrp
    have hgew : t ^ r * Real.exp (φ * t ^ (1 / s)) * ‖u.coeff k‖ ≤ ‖u‖ := by
      simpa only [gevreyWeight_of_ne_zero r s φ hk] using norm_coeff_le u k
    have h1 : t ^ m * ‖u.coeff k‖ ≤
        ((N.factorial : ℝ) / φ ^ N) * t ^ (-R) *
          (t ^ r * Real.exp (φ * t ^ (1 / s)) * ‖u.coeff k‖) := by
      calc
        t ^ m * ‖u.coeff k‖ = t ^ (m - r + R) * (t ^ (-R) * (t ^ r * ‖u.coeff k‖)) := by
          rw [hsplit]; ring
        _ ≤ (((N.factorial : ℝ) / φ ^ N) * Real.exp (φ * t ^ (1 / s))) *
              (t ^ (-R) * (t ^ r * ‖u.coeff k‖)) :=
          mul_le_mul_of_nonneg_right htN (by positivity)
        _ = _ := by ring
    have hfp : 0 ≤ (1 + PeriodicBox.freqSq (twoPiVec d) k) ^ (-(R / 2)) :=
      Real.rpow_nonneg (by linarith [PeriodicBox.freqSq_nonneg (twoPiVec d) k]) _
    have h2 : ((N.factorial : ℝ) / φ ^ N) * t ^ (-R) *
          (t ^ r * Real.exp (φ * t ^ (1 / s)) * ‖u.coeff k‖) ≤
        A * (1 + PeriodicBox.freqSq (twoPiVec d) k) ^ (-(R / 2)) := by
      have hm1 : ((N.factorial : ℝ) / φ ^ N) * t ^ (-R) ≤
          ((N.factorial : ℝ) / φ ^ N) *
            ((2 : ℝ) ^ (R / 2) * (1 + PeriodicBox.freqSq (twoPiVec d) k) ^ (-(R / 2))) :=
        mul_le_mul_of_nonneg_left htR (by positivity)
      refine (mul_le_mul hm1 hgew (by positivity) ?_).trans_eq (by dsimp only [A]; ring)
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) hfp)
    exact h1.trans h2

private theorem summable_norm_coeff_of_pos_phi (hφ : 0 < φ) (hs₀ : 0 < s) (hs₁ : s ≤ 1)
    (u : PeriodicGevreySpace d r s φ E) : Summable fun k : Fin d → ℤ ↦ ‖u.coeff k‖ := by
  simpa only [Real.rpow_zero, one_mul] using
    summable_freqNorm_pow_mul_norm_coeff_of_pos_phi 0 hφ hs₀ hs₁ u

private theorem continuous_eval_of_summable [CompleteSpace E]
    {u : PeriodicGevreySpace d r s φ E} (hsum : Summable fun k : Fin d → ℤ ↦ ‖u.coeff k‖) :
    Continuous (eval u) :=
  continuous_tsum (fun k ↦ (continuous_torusChar k).smul continuous_const) hsum
    fun k x ↦ by rw [norm_smul, norm_torusChar, one_mul]

private theorem eval_add_of_summable [CompleteSpace E] {u v : PeriodicGevreySpace d r s φ E}
    (hu : Summable fun k : Fin d → ℤ ↦ ‖u.coeff k‖)
    (hv : Summable fun k : Fin d → ℤ ↦ ‖v.coeff k‖) (x : Fin d → ℝ) :
    eval (u + v) x = eval u x + eval v x := by
  have hu' : Summable fun k ↦ torusChar k x • u.coeff k :=
    hu.of_norm_bounded fun k ↦ by rw [norm_smul, norm_torusChar, one_mul]
  have hv' : Summable fun k ↦ torusChar k x • v.coeff k :=
    hv.of_norm_bounded fun k ↦ by rw [norm_smul, norm_torusChar, one_mul]
  rw [eval_def, eval_def, eval_def, ← hu'.tsum_add hv']
  exact tsum_congr fun k ↦ smul_add (torusChar k x) (u.coeff k) (v.coeff k)

/-- Continuity of physical-space evaluation `eval u` when `d / 2 < r`, `0 ≤ φ`, `0 ≤ s`. -/
theorem continuous_eval [CompleteSpace E] (hr : (d : ℝ) / 2 < r) (hφ : 0 ≤ φ) (hs : 0 ≤ s)
    (u : PeriodicGevreySpace d r s φ E) : Continuous (eval u) :=
  continuous_eval_of_summable (summable_norm_coeff_of_gt hr hφ hs u)

/-- Additivity of `eval` when `d / 2 < r`, `0 ≤ φ`, `0 ≤ s`. -/
theorem eval_add [CompleteSpace E] (hr : (d : ℝ) / 2 < r) (hφ : 0 ≤ φ) (hs : 0 ≤ s)
    (u v : PeriodicGevreySpace d r s φ E) (x : Fin d → ℝ) :
    eval (u + v) x = eval u x + eval v x :=
  eval_add_of_summable (summable_norm_coeff_of_gt hr hφ hs u)
    (summable_norm_coeff_of_gt hr hφ hs v) x

/-- Additivity of `eval` for positive Gevrey radius `0 < φ` and `0 < s ≤ 1`. -/
theorem eval_add_of_pos_phi [CompleteSpace E] (hφ : 0 < φ) (hs₀ : 0 < s) (hs₁ : s ≤ 1)
    (u v : PeriodicGevreySpace d r s φ E) (x : Fin d → ℝ) :
    eval (u + v) x = eval u x + eval v x :=
  eval_add_of_summable (summable_norm_coeff_of_pos_phi hφ hs₀ hs₁ u)
    (summable_norm_coeff_of_pos_phi hφ hs₀ hs₁ v) x

private def phaseCLM (k : Fin d → ℤ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin d, (k i : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i

private theorem phaseCLM_apply (k : Fin d → ℤ) (x : Fin d → ℝ) :
    phaseCLM k x = ∑ i : Fin d, (k i : ℝ) * x i := by simp [phaseCLM]

private theorem norm_phaseCLM_le (k : Fin d → ℤ) : ‖phaseCLM k‖ ≤ (d : ℝ) * freqNorm k := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Nat.cast_nonneg d) (freqNorm_nonneg k)) fun x ↦ ?_
  rw [phaseCLM_apply, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hk_coord (i : Fin d) : |(k i : ℝ)| ≤ freqNorm k := by
    rw [← Real.sqrt_sq_eq_abs, freqNorm_def]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (k j : ℝ)) (Finset.mem_univ i))
  calc
    ∑ i : Fin d, |(k i : ℝ) * x i| = ∑ i : Fin d, |(k i : ℝ)| * |x i| :=
      Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ _i : Fin d, freqNorm k * ‖x‖ :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul (hk_coord i) (norm_le_pi_norm x i) (abs_nonneg _) (freqNorm_nonneg k)
    _ = (d : ℝ) * freqNorm k * ‖x‖ := by simp [mul_assoc]

private def expIChar (t : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ))

private theorem contDiff_expIChar : ContDiff ℝ ∞ expIChar :=
  Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

private theorem iteratedDeriv_expIChar :
    ∀ n : ℕ, iteratedDeriv n expIChar = fun t ↦ Complex.I ^ n * expIChar t
  | 0 => by ext t; simp
  | n + 1 => by
    ext t; rw [iteratedDeriv_succ, iteratedDeriv_expIChar n]
    have hexp : HasDerivAt expIChar (expIChar t * (Complex.I * 1)) t :=
      (((hasDerivAt_id (t : ℂ)).const_mul Complex.I).cexp).comp_ofReal
    rw [(hexp.const_mul (Complex.I ^ n)).deriv]; ring

private theorem norm_iteratedFDeriv_expIChar (n : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ n expIChar t‖ = 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_expIChar, norm_mul, norm_pow,
    Complex.norm_I, one_pow, one_mul, expIChar, mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem contDiff_torusChar_smul (k : Fin d → ℤ) (v : E) :
    ContDiff ℝ ∞ (fun x : Fin d → ℝ ↦ torusChar k x • v) := by
  have hfun : torusChar k = expIChar ∘ phaseCLM k := by
    ext x; simp [torusChar_def, expIChar, phaseCLM_apply]
  have hc : ContDiff ℝ ∞ (torusChar k) := by
    rw [hfun]; exact contDiff_expIChar.comp (phaseCLM k).contDiff
  exact hc.smul (contDiff_const (c := v))

private theorem norm_iteratedFDeriv_torusChar_smul_le (k : Fin d → ℤ) (v : E) (n : ℕ)
    (x : Fin d → ℝ) :
    ‖iteratedFDeriv ℝ n (fun y : Fin d → ℝ ↦ torusChar k y • v) x‖ ≤
      (d : ℝ) ^ n * (freqNorm k ^ (n : ℝ) * ‖v‖) := by
  let S : ℂ →L[ℝ] E := (ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ
  have hS_norm : ‖S‖ ≤ ‖v‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun z ↦ ?_
    simp only [S, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, norm_smul, mul_comm]; exact le_rfl
  have hf_eq : (fun y : Fin d → ℝ ↦ torusChar k y • v) = S ∘ (expIChar ∘ phaseCLM k) := by
    ext y; simp [S, expIChar, torusChar_def, phaseCLM_apply]
  have he_cd : ContDiff ℝ ∞ (expIChar ∘ phaseCLM k) :=
    contDiff_expIChar.comp (phaseCLM k).contDiff
  rw [hf_eq]
  have h1 : ‖iteratedFDeriv ℝ n (S ∘ (expIChar ∘ phaseCLM k)) x‖ ≤
      ‖S‖ * ‖iteratedFDeriv ℝ n (expIChar ∘ phaseCLM k) x‖ :=
    S.norm_iteratedFDeriv_comp_left he_cd.contDiffAt (by simp)
  have h2 : ‖iteratedFDeriv ℝ n (expIChar ∘ phaseCLM k) x‖ ≤ ((d : ℝ) * freqNorm k) ^ n := by
    rw [(phaseCLM k).iteratedFDeriv_comp_right contDiff_expIChar x (by simp)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [norm_iteratedFDeriv_expIChar, one_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_phaseCLM_le k) n
  calc
    ‖iteratedFDeriv ℝ n (S ∘ (expIChar ∘ phaseCLM k)) x‖
        ≤ ‖S‖ * ‖iteratedFDeriv ℝ n (expIChar ∘ phaseCLM k) x‖ := h1
    _ ≤ ‖v‖ * ((d : ℝ) * freqNorm k) ^ n :=
        mul_le_mul hS_norm h2 (norm_nonneg _) (norm_nonneg _)
    _ = (d : ℝ) ^ n * (freqNorm k ^ (n : ℝ) * ‖v‖) := by rw [mul_pow, Real.rpow_natCast]; ring

/-- Every element of `PeriodicGevreySpace d r s φ E` with `0 < φ` and `0 < s ≤ 1` synthesizes to a
`C^∞`-smooth periodic function on `ℝᵈ`. -/
theorem contDiff_eval_of_pos_phi [CompleteSpace E] (hφ : 0 < φ) (hs₀ : 0 < s) (hs₁ : s ≤ 1)
    (u : PeriodicGevreySpace d r s φ E) : ContDiff ℝ ∞ (eval u) := by
  rw [show eval u = fun x ↦ ∑' k : Fin d → ℤ, torusChar k x • u.coeff k from funext (eval_def u)]
  exact contDiff_tsum (N := (⊤ : ℕ∞))
    (v := fun n k ↦ (d : ℝ) ^ n * (freqNorm k ^ (n : ℝ) * ‖u.coeff k‖))
    (fun k ↦ contDiff_torusChar_smul k (u.coeff k))
    (fun n _ ↦ (summable_freqNorm_pow_mul_norm_coeff_of_pos_phi (n : ℝ) hφ hs₀ hs₁ u).mul_left
      ((d : ℝ) ^ n))
    (fun n k x _ ↦ norm_iteratedFDeriv_torusChar_smul_le k (u.coeff k) n x)

/-- Continuity of `eval u` when `0 < φ` and `0 < s ≤ 1`. -/
theorem continuous_eval_of_pos_phi [CompleteSpace E] (hφ : 0 < φ) (hs₀ : 0 < s) (hs₁ : s ≤ 1)
    (u : PeriodicGevreySpace d r s φ E) : Continuous (eval u) :=
  (contDiff_eval_of_pos_phi hφ hs₀ hs₁ u).continuous

end EvalAndSummability

end PhysicalSpaceEval

/-! ### 5. Real Hermitian Subspace, Complexification Split, and Divergence-Free Subspace -/

section RealHermitianAndDivFree

/-- Coordinatewise complex conjugation on `EuclideanSpace ℂ (Fin m)`. -/
def euclidConjLIE (m : ℕ) : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin m) where
  toFun v := WithLp.toLp 2 fun j : Fin m ↦ Complex.conjLIE (v j)
  invFun v := WithLp.toLp 2 fun j : Fin m ↦ Complex.conjLIE (v j)
  map_add' v w := by ext j; exact map_add Complex.conjLIE (v j) (w j)
  map_smul' a v := by ext j; exact Complex.conjLIE.toLinearEquiv.map_smul a (v j)
  left_inv v := by ext j; exact Complex.conj_conj (v j)
  right_inv v := by ext j; exact Complex.conj_conj (v j)
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Complex.conjLIE_apply]

@[simp, grind =] theorem euclidConjLIE_apply (m : ℕ) (v : EuclideanSpace ℂ (Fin m)) (j : Fin m) :
    euclidConjLIE m v j = starRingEnd ℂ (v j) := by rfl

/-- `euclidConjLIE m` is conjugate-linear with respect to `ℂ`-scalar multiplication. -/
theorem euclidConjLIE_smul_complex (m : ℕ) (c : ℂ) (v : EuclideanSpace ℂ (Fin m)) :
    euclidConjLIE m (c • v) = starRingEnd ℂ c • euclidConjLIE m v := by ext j; simp

/-- `euclidConjLIE m` is an involution. -/
@[simp] theorem euclidConjLIE_involutive (m : ℕ) (v : EuclideanSpace ℂ (Fin m)) :
    euclidConjLIE m (euclidConjLIE m v) = v := by ext j; simp

section AntilinearInvolution

variable {d : ℕ} {r s φ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem hasSum_sq_conjMap (J : E ≃ₗᵢ[ℝ] E) (u : PeriodicGevreySpace d r s φ E) :
    HasSum (fun k : Fin d → ℤ ↦ (gevreyWeight r s φ k * ‖J (u.coeff (-k))‖) ^ 2) (‖u‖ ^ 2) := by
  have h := (Equiv.neg (Fin d → ℤ)).hasSum_iff.2 (hasSum_sq_gevreyWeight_mul_norm_coeff u)
  simpa only [Function.comp_def, Equiv.neg_apply, gevreyWeight_neg, J.norm_map] using h

private def conjMapAux (J : E ≃ₗᵢ[ℝ] E) (u : PeriodicGevreySpace d r s φ E) :
    PeriodicGevreySpace d r s φ E where
  coeff k := J (u.coeff (-k))
  coeff_zero := by simp [u.coeff_zero]
  memℓp := by
    rw [memℓp_gen_iff (by norm_num)]
    convert (hasSum_sq_conjMap J u).summable using 1
    ext k; simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, norm_gevreyWeight]

/-- Isometric conjugate-linear Fourier conjugation `u ↦ (k ↦ J (u.coeff (-k)))`. -/
def conjMap (J : E ≃ₗᵢ[ℝ] E) (hJc : ∀ (c : ℂ) (v : E), J (c • v) = starRingEnd ℂ c • J v) :
    PeriodicGevreySpace d r s φ E ≃ₛₗᵢ[starRingEnd ℂ] PeriodicGevreySpace d r s φ E where
  toFun := conjMapAux J
  invFun := conjMapAux J.symm
  map_add' u v := by ext k; simp [conjMapAux]
  map_smul' c u := by ext k; simp [conjMapAux, hJc]
  left_inv u := by ext k; simp [conjMapAux]
  right_inv u := by ext k; simp [conjMapAux]
  norm_map' u :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      ((hasSum_sq_gevreyWeight_mul_norm_coeff (conjMapAux J u)).unique (hasSum_sq_conjMap J u))

theorem conjMap_def (J : E ≃ₗᵢ[ℝ] E) (hJc : ∀ (c : ℂ) (v : E), J (c • v) = starRingEnd ℂ c • J v)
    (u : PeriodicGevreySpace d r s φ E) :
    (conjMap J hJc u).coeff = fun k ↦ J (u.coeff (-k)) := by rfl
@[simp, grind =] theorem conjMap_coeff (J : E ≃ₗᵢ[ℝ] E)
    (hJc : ∀ (c : ℂ) (v : E), J (c • v) = starRingEnd ℂ c • J v)
    (u : PeriodicGevreySpace d r s φ E) (k : Fin d → ℤ) :
    (conjMap J hJc u).coeff k = J (u.coeff (-k)) := by rfl

/-- When `J` is an involution, `conjMap J hJc` is an involution. -/
theorem conjMap_involutive (J : E ≃ₗᵢ[ℝ] E)
    (hJc : ∀ (c : ℂ) (v : E), J (c • v) = starRingEnd ℂ c • J v)
    (hJJ : ∀ v, J (J v) = v) (u : PeriodicGevreySpace d r s φ E) :
    conjMap J hJc (conjMap J hJc u) = u := by ext k; simp [hJJ]

private theorem inner_semilinearIsometry {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (f : F ≃ₛₗᵢ[starRingEnd ℂ] F) (x y : F) : ⟪f x, f y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ := by
  have hre (a b : F) : (⟪f a, f b⟫_ℂ).re = (⟪a, b⟫_ℂ).re := by
    have h1 := norm_add_sq (𝕜 := ℂ) (f a) (f b)
    have h2 := norm_add_sq (𝕜 := ℂ) a b
    rw [← map_add f a b, f.norm_map, f.norm_map, f.norm_map] at h1
    simp only [RCLike.re_to_complex] at h1 h2; linarith
  apply Complex.ext
  · exact (hre x y).trans (Complex.conj_re _).symm
  · have him1 : (⟪f x, Complex.I • f y⟫_ℂ).re = -(⟪f x, f y⟫_ℂ).im := by rw [inner_smul_right]; simp
    have hfy : Complex.I • f y = f ((-Complex.I) • y) := by rw [f.map_smulₛₗ]; simp
    have him2 : (⟪x, (-Complex.I) • y⟫_ℂ).re = (⟪x, y⟫_ℂ).im := by rw [inner_smul_right]; simp
    have h3 := hre x ((-Complex.I) • y)
    rw [← hfy, him1, him2] at h3; simp only [Complex.conj_im]; linarith

/-- `conjMap J hJc` conjugates the complex Hilbert inner product. -/
theorem inner_conjMap (J : E ≃ₗᵢ[ℝ] E)
    (hJc : ∀ (c : ℂ) (v : E), J (c • v) = starRingEnd ℂ c • J v)
    (u v : PeriodicGevreySpace d r s φ E) :
    ⟪conjMap J hJc u, conjMap J hJc v⟫_ℂ = starRingEnd ℂ ⟪u, v⟫_ℂ :=
  inner_semilinearIsometry (conjMap J hJc) u v

/-- Reality (Hermitian Fourier symmetry) predicate `∀ k, u.coeff (-k) = J (u.coeff k)`. -/
def IsRealHermitian (J : E ≃ₗᵢ[ℝ] E) (u : PeriodicGevreySpace d r s φ E) : Prop :=
  ∀ k : Fin d → ℤ, u.coeff (-k) = J (u.coeff k)

theorem isRealHermitian_def (J : E ≃ₗᵢ[ℝ] E) (u : PeriodicGevreySpace d r s φ E) :
    IsRealHermitian J u = ∀ k : Fin d → ℤ, u.coeff (-k) = J (u.coeff k) := by rfl
@[grind =] theorem isRealHermitian_iff (J : E ≃ₗᵢ[ℝ] E)
    (u : PeriodicGevreySpace d r s φ E) :
    IsRealHermitian J u ↔ ∀ k : Fin d → ℤ, u.coeff (-k) = J (u.coeff k) := by rfl

/-- Fixed-point characterization `IsRealHermitian J u ↔ conjMap J hJc u = u` when `J` is
involutive. -/
theorem isRealHermitian_iff_conjMap_eq (J : E ≃ₗᵢ[ℝ] E)
    (hJc : ∀ (c : ℂ) (v : E), J (c • v) = starRingEnd ℂ c • J v)
    (hJJ : ∀ v, J (J v) = v) (u : PeriodicGevreySpace d r s φ E) :
    IsRealHermitian J u ↔ conjMap J hJc u = u := by
  refine ⟨fun hu ↦ ?_, fun hu k ↦ ?_⟩
  · ext k; rw [conjMap_coeff, hu k, hJJ]
  · simpa only [conjMap_coeff, neg_neg] using (congrArg (fun w ↦ w.coeff (-k)) hu).symm

/-- `0` is real-Hermitian. -/
theorem IsRealHermitian.zero (J : E ≃ₗᵢ[ℝ] E) :
    IsRealHermitian J (0 : PeriodicGevreySpace d r s φ E) := fun _ ↦ by simp
/-- Closure of `IsRealHermitian J` under addition. -/
theorem IsRealHermitian.add {J : E ≃ₗᵢ[ℝ] E} {u v : PeriodicGevreySpace d r s φ E}
    (hu : IsRealHermitian J u) (hv : IsRealHermitian J v) : IsRealHermitian J (u + v) :=
  fun k ↦ by simp [hu k, hv k]
/-- Closure of `IsRealHermitian J` under negation. -/
theorem IsRealHermitian.neg {J : E ≃ₗᵢ[ℝ] E} {u : PeriodicGevreySpace d r s φ E}
    (hu : IsRealHermitian J u) : IsRealHermitian J (-u) := fun k ↦ by simp [hu k]
/-- Closure of `IsRealHermitian J` under subtraction. -/
theorem IsRealHermitian.sub {J : E ≃ₗᵢ[ℝ] E} {u v : PeriodicGevreySpace d r s φ E}
    (hu : IsRealHermitian J u) (hv : IsRealHermitian J v) : IsRealHermitian J (u - v) :=
  fun k ↦ by simp [hu k, hv k]
/-- Closure of `IsRealHermitian J` under real scalar multiplication. -/
theorem IsRealHermitian.smul_real {J : E ≃ₗᵢ[ℝ] E} (a : ℝ) {u : PeriodicGevreySpace d r s φ E}
    (hu : IsRealHermitian J u) : IsRealHermitian J (a • u) :=
  fun k ↦ by rw [real_smul_coeff, real_smul_coeff, hu k, J.map_smul]

/-- The complex inner product of two real-Hermitian elements has zero imaginary part. -/
theorem inner_im_eq_zero_of_isRealHermitian {J : E ≃ₗᵢ[ℝ] E}
    (hJc : ∀ (c : ℂ) (v : E), J (c • v) = starRingEnd ℂ c • J v)
    (hJJ : ∀ v, J (J v) = v) {u v : PeriodicGevreySpace d r s φ E}
    (hu : IsRealHermitian J u) (hv : IsRealHermitian J v) : (⟪u, v⟫_ℂ).im = 0 := by
  have hu' := (isRealHermitian_iff_conjMap_eq J hJc hJJ u).1 hu
  have hv' := (isRealHermitian_iff_conjMap_eq J hJc hJJ v).1 hv
  have h := inner_conjMap J hJc u v
  rw [hu', hv'] at h
  have him := congrArg Complex.im h
  simp only [Complex.conj_im] at him; linarith

/-- Mathematics-convention sesquilinear inner product `cxInner u v = ⟪v, u⟫_ℂ`. -/
def cxInner (u v : PeriodicGevreySpace d r s φ E) : ℂ := ⟪v, u⟫_ℂ

theorem cxInner_def (u v : PeriodicGevreySpace d r s φ E) : cxInner u v = ⟪v, u⟫_ℂ := by rfl
@[simp] theorem cxInner_zero_left (v : PeriodicGevreySpace d r s φ E) : cxInner 0 v = 0 := by
  simp [cxInner_def]
@[simp] theorem cxInner_zero_right (u : PeriodicGevreySpace d r s φ E) : cxInner u 0 = 0 := by
  simp [cxInner_def]
theorem cxInner_add_left (u₁ u₂ v : PeriodicGevreySpace d r s φ E) :
    cxInner (u₁ + u₂) v = cxInner u₁ v + cxInner u₂ v := inner_add_right v u₁ u₂
theorem cxInner_add_right (u v₁ v₂ : PeriodicGevreySpace d r s φ E) :
    cxInner u (v₁ + v₂) = cxInner u v₁ + cxInner u v₂ := inner_add_left v₁ v₂ u
/-- `cxInner` is `ℂ`-linear in its first argument. -/
theorem cxInner_smul_left (c : ℂ) (u v : PeriodicGevreySpace d r s φ E) :
    cxInner (c • u) v = c * cxInner u v := inner_smul_right v u c
/-- `cxInner` is conjugate-linear in its second argument. -/
theorem cxInner_smul_right (c : ℂ) (u v : PeriodicGevreySpace d r s φ E) :
    cxInner u (c • v) = starRingEnd ℂ c * cxInner u v := inner_smul_left v u c
theorem cxInner_conj_symm (u v : PeriodicGevreySpace d r s φ E) :
    starRingEnd ℂ (cxInner u v) = cxInner v u := inner_conj_symm u v
theorem cxInner_self_eq_norm_sq (u : PeriodicGevreySpace d r s φ E) :
    cxInner u u = (‖u‖ ^ 2 : ℂ) := inner_self_eq_norm_sq_to_K u
theorem norm_cxInner_le (u v : PeriodicGevreySpace d r s φ E) :
    ‖cxInner u v‖ ≤ ‖u‖ * ‖v‖ := by rw [cxInner_def, mul_comm]; exact norm_inner_le_norm v u

section ComplexificationSplit

variable (J : E ≃ₗᵢ[ℝ] E) (hJc : ∀ (c : ℂ) (v : E), J (c • v) = starRingEnd ℂ c • J v)
  (hJJ : ∀ v, J (J v) = v)

private def realPartSubtype (u : PeriodicGevreySpace d r s φ E) :
    { w : PeriodicGevreySpace d r s φ E // IsRealHermitian J w } :=
  ⟨(2 : ℂ)⁻¹ • (u + conjMap J hJc u), by
    rw [isRealHermitian_iff_conjMap_eq J hJc hJJ, map_smulₛₗ, map_add,
      conjMap_involutive J hJc hJJ, map_inv₀, map_ofNat, add_comm]⟩

private def imagPartSubtype (u : PeriodicGevreySpace d r s φ E) :
    { w : PeriodicGevreySpace d r s φ E // IsRealHermitian J w } :=
  ⟨(-(2 : ℂ)⁻¹ * Complex.I) • (u - conjMap J hJc u), by
    rw [isRealHermitian_iff_conjMap_eq J hJc hJJ, map_smulₛₗ, map_sub,
      conjMap_involutive J hJc hJJ]
    have hc : (starRingEnd ℂ) (-(2 : ℂ)⁻¹ * Complex.I) = (2 : ℂ)⁻¹ * Complex.I := by
      simp [map_ofNat]
    rw [hc, ← neg_sub u (conjMap J hJc u), smul_neg, ← neg_smul]; congr 1; ring⟩

/-- Real-Hermitian real part `(1 / 2) • (u + conjMap J hJc u)` of `u`. -/
def realPart (u : PeriodicGevreySpace d r s φ E) : PeriodicGevreySpace d r s φ E :=
  (realPartSubtype J hJc hJJ u).1

theorem realPart_def (u : PeriodicGevreySpace d r s φ E) :
    realPart J hJc hJJ u = (2 : ℂ)⁻¹ • (u + conjMap J hJc u) := by rfl

/-- Real-Hermitian imaginary part `(-(1 / 2) * I) • (u - conjMap J hJc u)` of `u`. -/
def imagPart (u : PeriodicGevreySpace d r s φ E) : PeriodicGevreySpace d r s φ E :=
  (imagPartSubtype J hJc hJJ u).1

theorem imagPart_def (u : PeriodicGevreySpace d r s φ E) :
    imagPart J hJc hJJ u = (-(2 : ℂ)⁻¹ * Complex.I) • (u - conjMap J hJc u) := by rfl

/-- `realPart J hJc hJJ u` lies in the real-Hermitian subspace. -/
theorem isRealHermitian_realPart (u : PeriodicGevreySpace d r s φ E) :
    IsRealHermitian J (realPart J hJc hJJ u) := (realPartSubtype J hJc hJJ u).2

/-- `imagPart J hJc hJJ u` lies in the real-Hermitian subspace. -/
theorem isRealHermitian_imagPart (u : PeriodicGevreySpace d r s φ E) :
    IsRealHermitian J (imagPart J hJc hJJ u) := (imagPartSubtype J hJc hJJ u).2

/-- Complexification decomposition `u = realPart u + I • imagPart u`. -/
theorem eq_realPart_add_I_smul (u : PeriodicGevreySpace d r s φ E) :
    u = realPart J hJc hJJ u + Complex.I • imagPart J hJc hJJ u := by
  rw [realPart_def, imagPart_def, smul_smul]
  have hI : Complex.I * (-(2 : ℂ)⁻¹ * Complex.I) = (2 : ℂ)⁻¹ := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [hI, ← smul_add]
  have hsum : u + conjMap J hJc u + (u - conjMap J hJc u) = (2 : ℂ) • u := by
    rw [two_smul]; abel
  rw [hsum, smul_smul]; norm_num

/-- Orthogonal norm decomposition `‖u‖ ^ 2 = ‖realPart u‖ ^ 2 + ‖imagPart u‖ ^ 2`. -/
theorem norm_sq_eq_norm_realPart_sq_add_norm_imagPart_sq (u : PeriodicGevreySpace d r s φ E) :
    ‖u‖ ^ 2 = ‖realPart J hJc hJJ u‖ ^ 2 + ‖imagPart J hJc hJJ u‖ ^ 2 := by
  have hdecomp := eq_realPart_add_I_smul J hJc hJJ u
  have him0 := inner_im_eq_zero_of_isRealHermitian hJc hJJ
    (isRealHermitian_realPart J hJc hJJ u) (isRealHermitian_imagPart J hJc hJJ u)
  have horth : (⟪realPart J hJc hJJ u, Complex.I • imagPart J hJc hJJ u⟫_ℂ).re = 0 := by
    rw [inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
      him0, neg_zero]
  conv_lhs => rw [hdecomp]
  rw [norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex, horth, mul_zero, add_zero, norm_smul,
    Complex.norm_I, one_mul]

/-- Contraction bound `‖realPart J hJc hJJ u‖ ≤ ‖u‖`. -/
theorem norm_realPart_le (u : PeriodicGevreySpace d r s φ E) :
    ‖realPart J hJc hJJ u‖ ≤ ‖u‖ := by
  have hsq : ‖realPart J hJc hJJ u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    linarith [norm_sq_eq_norm_realPart_sq_add_norm_imagPart_sq J hJc hJJ u,
      sq_nonneg ‖imagPart J hJc hJJ u‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-- Contraction bound `‖imagPart J hJc hJJ u‖ ≤ ‖u‖`. -/
theorem norm_imagPart_le (u : PeriodicGevreySpace d r s φ E) :
    ‖imagPart J hJc hJJ u‖ ≤ ‖u‖ := by
  have hsq : ‖imagPart J hJc hJJ u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    linarith [norm_sq_eq_norm_realPart_sq_add_norm_imagPart_sq J hJc hJJ u,
      sq_nonneg ‖realPart J hJc hJJ u‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-- Expansion of `cxInner u v` into real-Hermitian components `realPart` and `imagPart`. -/
theorem cxInner_eq_real_imag (u v : PeriodicGevreySpace d r s φ E) :
    cxInner u v =
      (cxInner (realPart J hJc hJJ u) (realPart J hJc hJJ v) +
        cxInner (imagPart J hJc hJJ u) (imagPart J hJc hJJ v)) +
      Complex.I *
        (cxInner (imagPart J hJc hJJ u) (realPart J hJc hJJ v) -
          cxInner (realPart J hJc hJJ u) (imagPart J hJc hJJ v)) := by
  conv_lhs => rw [eq_realPart_add_I_smul J hJc hJJ u, eq_realPart_add_I_smul J hJc hJJ v]
  simp only [cxInner_add_left, cxInner_add_right, cxInner_smul_left, cxInner_smul_right,
    Complex.conj_I]
  ring_nf; rw [Complex.I_sq]; ring

end ComplexificationSplit

end AntilinearInvolution

section DivergenceFree

variable {d : ℕ} {r s φ : ℝ}

/-- Fourier-space incompressibility (`∇ · u = 0`) predicate on `EuclideanSpace ℂ (Fin d)`-valued
periodic Gevrey vector fields. -/
def IsDivFree (u : PeriodicGevreySpace d r s φ (EuclideanSpace ℂ (Fin d))) : Prop :=
  ∀ k : Fin d → ℤ, ∑ j : Fin d, ((k j : ℝ) : ℂ) * u.coeff k j = 0

theorem isDivFree_def (u : PeriodicGevreySpace d r s φ (EuclideanSpace ℂ (Fin d))) :
    IsDivFree u = ∀ k : Fin d → ℤ, ∑ j : Fin d, ((k j : ℝ) : ℂ) * u.coeff k j = 0 := by rfl
@[grind =] theorem isDivFree_iff
    (u : PeriodicGevreySpace d r s φ (EuclideanSpace ℂ (Fin d))) :
    IsDivFree u ↔ ∀ k : Fin d → ℤ, ∑ j : Fin d, ((k j : ℝ) : ℂ) * u.coeff k j = 0 := by rfl

/-- `0` is divergence-free. -/
theorem IsDivFree.zero :
    IsDivFree (0 : PeriodicGevreySpace d r s φ (EuclideanSpace ℂ (Fin d))) := fun _ ↦ by simp
/-- Closure of `IsDivFree` under addition. -/
theorem IsDivFree.add {u v : PeriodicGevreySpace d r s φ (EuclideanSpace ℂ (Fin d))}
    (hu : IsDivFree u) (hv : IsDivFree v) : IsDivFree (u + v) := by
  rw [isDivFree_iff] at hu hv ⊢
  intro k
  simp only [add_coeff, PiLp.add_apply, mul_add, Finset.sum_add_distrib, hu k, hv k, add_zero]
/-- Closure of `IsDivFree` under negation. -/
theorem IsDivFree.neg {u : PeriodicGevreySpace d r s φ (EuclideanSpace ℂ (Fin d))}
    (hu : IsDivFree u) : IsDivFree (-u) := by
  rw [isDivFree_iff] at hu ⊢
  intro k; simp only [neg_coeff, PiLp.neg_apply, mul_neg, Finset.sum_neg_distrib, hu k, neg_zero]
/-- Closure of `IsDivFree` under subtraction. -/
theorem IsDivFree.sub {u v : PeriodicGevreySpace d r s φ (EuclideanSpace ℂ (Fin d))}
    (hu : IsDivFree u) (hv : IsDivFree v) : IsDivFree (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg
/-- Closure of `IsDivFree` under complex scalar multiplication. -/
theorem IsDivFree.smul (c : ℂ) {u : PeriodicGevreySpace d r s φ (EuclideanSpace ℂ (Fin d))}
    (hu : IsDivFree u) : IsDivFree (c • u) := by
  rw [isDivFree_iff] at hu ⊢; intro k
  have h : (∑ j : Fin d, ((k j : ℝ) : ℂ) * (c • u).coeff k j) =
      c * ∑ j : Fin d, ((k j : ℝ) : ℂ) * u.coeff k j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [smul_coeff, PiLp.smul_apply, smul_eq_mul]; ring
  rw [h, hu k, mul_zero]
/-- Closure of `IsDivFree` under real scalar multiplication. -/
theorem IsDivFree.smul_real (a : ℝ) {u : PeriodicGevreySpace d r s φ (EuclideanSpace ℂ (Fin d))}
    (hu : IsDivFree u) : IsDivFree (a • u) := by
  rw [← Complex.coe_smul]; exact hu.smul (a : ℂ)
/-- Closure of `IsDivFree` under `conjMap` with respect to `euclidConjLIE d`. -/
theorem IsDivFree.conjMap {u : PeriodicGevreySpace d r s φ (EuclideanSpace ℂ (Fin d))}
    (hu : IsDivFree u) :
    IsDivFree (PeriodicGevrey.conjMap (euclidConjLIE d) (euclidConjLIE_smul_complex d) u) := by
  rw [isDivFree_iff] at hu ⊢; intro k
  have hneg := congrArg (starRingEnd ℂ) (hu (-k))
  simp only [map_zero, map_sum, map_mul, Pi.neg_apply, Int.cast_neg, Complex.ofReal_neg, map_neg,
    Complex.conj_ofReal, neg_mul, Finset.sum_neg_distrib, neg_eq_zero] at hneg
  simpa only [conjMap_coeff, euclidConjLIE_apply] using hneg

end DivergenceFree

end RealHermitianAndDivFree

/-! ### 6. Non-Vacuity and Sharpness Witnesses on `d = 2` -/

section Witnesses

/-- Nonzero horizontal wavevector `(1, 0)` on `Fin 2 → ℤ`. -/
def modeOneZero2D : Fin 2 → ℤ := Pi.single 0 1

@[simp] theorem modeOneZero2D_ne_zero : modeOneZero2D ≠ 0 := by
  intro h; have h0 := congrFun h 0; simp [modeOneZero2D] at h0

private theorem modeOneZero2D_ne_neg : modeOneZero2D ≠ -modeOneZero2D := fun hn ↦ by
  have h0 := congrFun hn 0; simp [modeOneZero2D] at h0

/-- Concrete 2D shear-wave witness at modes `±(1, 0)` with vertical velocity `(0, 1)`. -/
def shearMode2D (r s φ : ℝ) : PeriodicGevreySpace 2 r s φ (EuclideanSpace ℂ (Fin 2)) :=
  single r s φ modeOneZero2D (PiLp.single 2 (1 : Fin 2) 1) +
    single r s φ (-modeOneZero2D) (PiLp.single 2 (1 : Fin 2) 1)

/-- `shearMode2D r s φ` is nonzero for all `r, s, φ : ℝ`. -/
theorem shearMode2D_ne_zero (r s φ : ℝ) : shearMode2D r s φ ≠ 0 := by
  intro h
  have h1 := congrArg (fun u ↦ u.coeff modeOneZero2D 1) h
  simp [shearMode2D, modeOneZero2D_ne_zero, modeOneZero2D_ne_neg] at h1

/-- `shearMode2D r s φ` satisfies `IsRealHermitian (euclidConjLIE 2)`. -/
theorem isRealHermitian_shearMode2D (r s φ : ℝ) :
    IsRealHermitian (euclidConjLIE 2) (shearMode2D r s φ) := by
  rw [isRealHermitian_iff]
  intro k; ext j
  simp only [shearMode2D, add_coeff, single_coeff, euclidConjLIE_apply, PiLp.add_apply]
  by_cases hk1 : k = modeOneZero2D
  · subst hk1; simp [modeOneZero2D_ne_neg, Ne.symm modeOneZero2D_ne_neg]
  · by_cases hk2 : k = -modeOneZero2D
    · subst hk2; simp [modeOneZero2D_ne_neg, Ne.symm modeOneZero2D_ne_neg]
    · have hnk1 : -k ≠ modeOneZero2D := fun h ↦ hk2 (by rw [← h, neg_neg])
      have hnk2 : -k ≠ -modeOneZero2D := fun h ↦ hk1 (neg_inj.1 h)
      simp [hk1, hk2, hnk1, hnk2]

/-- `shearMode2D r s φ` is divergence-free (`IsDivFree`). -/
theorem isDivFree_shearMode2D (r s φ : ℝ) : IsDivFree (shearMode2D r s φ) := by
  have hpos : IsDivFree (single r s φ modeOneZero2D (PiLp.single 2 (1 : Fin 2) (1 : ℂ))) := by
    rw [isDivFree_iff]; intro k; rw [Fin.sum_univ_two]
    by_cases hk : k = modeOneZero2D
    · subst hk; simp [modeOneZero2D]
    · simp [hk]
  have hneg : IsDivFree (single r s φ (-modeOneZero2D) (PiLp.single 2 (1 : Fin 2) (1 : ℂ))) := by
    rw [isDivFree_iff]; intro k; rw [Fin.sum_univ_two]
    by_cases hk : k = -modeOneZero2D
    · subst hk; simp [modeOneZero2D]
    · simp [hk]
  exact hpos.add hneg

/-- Concrete 2D compressive mode at `±(1, 0)` with longitudinal velocity `(1, 0)`. -/
def compressiveMode2D (r s φ : ℝ) : PeriodicGevreySpace 2 r s φ (EuclideanSpace ℂ (Fin 2)) :=
  single r s φ modeOneZero2D (PiLp.single 2 (0 : Fin 2) 1) +
    single r s φ (-modeOneZero2D) (PiLp.single 2 (0 : Fin 2) 1)

/-- `compressiveMode2D r s φ` fails `IsDivFree`. -/
theorem not_isDivFree_compressiveMode2D (r s φ : ℝ) : ¬ IsDivFree (compressiveMode2D r s φ) := by
  rw [isDivFree_iff]; push Not
  refine ⟨modeOneZero2D, ?_⟩
  rw [Fin.sum_univ_two]
  simp only [compressiveMode2D, add_coeff, single_coeff, modeOneZero2D_ne_neg, false_and,
    ↓reduceIte, add_zero]
  simp [modeOneZero2D]

end Witnesses

end PaperLib.PeriodicGevrey
