module

public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Real Bessel-Potential Sobolev Spaces on the Flat Unit Torus

This module develops the real-valued periodic Bessel-potential Sobolev scale `ToroidalSobolev n s`
on the `n`-dimensional flat unit torus `(ℝ / ℤ)^n` for arbitrary real regularity order `s : ℝ`.

An element `u : ToroidalSobolev n s` is represented by a Hermitian-symmetric Fourier coefficient
sequence `u.coeff : (Fin n → ℤ) → ℂ` (`u.coeff (-ξ) = starRingEnd ℂ (u.coeff ξ)`) with finite
weighted `ℓ²` norm `‖u‖² = ∑' ξ, (1 + waveNormSq ξ) ^ s * ‖u.coeff ξ‖²`. Multiplying coefficients
by `besselWeight s ξ = (1 + waveNormSq ξ) ^ (s / 2)` embeds `ToroidalSobolev n s` isometrically as
a closed real subspace `hermitianℓ2Submodule n` of `ℓ²(ℤⁿ, ℂ)`, inducing the complete real Hilbert
space structure (`toℓ2ₗᵢ`, `equivHermitianℓ2`).

We further develop the closed zero-mean subspace `ToroidalZeroMean n s`, `PiLp 2` vector and matrix
product spaces (`ToroidalVec`, `ToroidalVecZeroMean`, `ToroidalMat`), continuous inclusions across
regularity orders (`inclusion`, `zeroMeanInclusion`, `vecInclusion`, `vecZeroMeanInclusion`), and
log-convex Sobolev interpolation (`norm_interpolation`, `vecNorm_interpolation`). Duality pairings,
Riesz representation, real cosine/sine basis modes, spectral truncation, and the Plancherel
identification with `L²(UnitAddTorus (Fin n); ℝ)` are developed in
`PaperLib.Analysis.Sobolev.UnitTorus.Duality`.

## Main declarations

* Geometry and weights: `UnitAddTorus.waveNormSq`, `UnitAddTorus.rhoWeight`,
  `UnitAddTorus.besselWeight`, `UnitAddTorus.rhoWeight_add_le`, `UnitAddTorus.besselWeight_add_le`,
  `UnitAddTorus.besselWeight_add_le_two_max`.
* Real Sobolev Hilbert spaces: `UnitAddTorus.ToroidalSobolev`, `UnitAddTorus.toℓ2`,
  `UnitAddTorus.hermitianℓ2Submodule`, `UnitAddTorus.toℓ2ₗᵢ`, `UnitAddTorus.equivHermitianℓ2`,
  `UnitAddTorus.hasSum_norm_sq`, `UnitAddTorus.norm_sq_eq_tsum`, `UnitAddTorus.hasSum_inner`,
  `UnitAddTorus.inner_eq_re_tsum`, `UnitAddTorus.norm_coeff_le`, `UnitAddTorus.coeffCLM`,
  `UnitAddTorus.tendsto_of_tendsto_coeff`.
* Zero-mean and product Hilbert spaces: `UnitAddTorus.toroidalZeroMeanSubmodule`,
  `UnitAddTorus.ToroidalZeroMean`, `UnitAddTorus.ToroidalVec`, `UnitAddTorus.ToroidalVecZeroMean`,
  `UnitAddTorus.ToroidalVecZeroMean.toVecCLM`, `UnitAddTorus.ToroidalMat`.
* Inclusions and interpolation: `UnitAddTorus.recast`, `UnitAddTorus.inclusion`,
  `UnitAddTorus.zeroMeanInclusion`, `UnitAddTorus.vecInclusion`,
  `UnitAddTorus.vecZeroMeanInclusion`, `UnitAddTorus.norm_interpolation`,
  `UnitAddTorus.vecNorm_interpolation`.
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace UnitAddTorus

/-! ### 1. Frequency Geometry and Bessel Weights -/

section GeometryAndWeights

variable {n : ℕ}

/-- Squared Euclidean norm `∑ j, (ξ j : ℝ) ^ 2` of an integer wavevector `ξ : Fin n → ℤ`. -/
def waveNormSq (ξ : Fin n → ℤ) : ℝ := ∑ j : Fin n, (ξ j : ℝ) ^ 2

theorem waveNormSq_def (ξ : Fin n → ℤ) :
    waveNormSq ξ = ∑ j : Fin n, (ξ j : ℝ) ^ 2 := by rfl

/-- `waveNormSq ξ` is nonnegative. -/
theorem waveNormSq_nonneg (ξ : Fin n → ℤ) : 0 ≤ waveNormSq ξ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp] theorem waveNormSq_zero : waveNormSq (0 : Fin n → ℤ) = 0 := by simp [waveNormSq_def]

@[simp] theorem waveNormSq_neg (ξ : Fin n → ℤ) : waveNormSq (-ξ) = waveNormSq ξ := by
  simp [waveNormSq_def]

/-- Every nonzero integer wavevector satisfies `1 ≤ waveNormSq ξ`. -/
theorem waveNormSq_pos_of_ne_zero {ξ : Fin n → ℤ} (hξ : ξ ≠ 0) : 1 ≤ waveNormSq ξ := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hξ
  have hj1 : (1 : ℝ) ≤ (ξ j₀ : ℝ) ^ 2 := by
    have hge : (1 : ℤ) ≤ |ξ j₀| := Int.one_le_abs hj₀
    have hle : (1 : ℝ) ≤ |(ξ j₀ : ℝ)| := by exact_mod_cast hge
    nlinarith [sq_abs (ξ j₀ : ℝ)]
  calc
    (1 : ℝ) ≤ (ξ j₀ : ℝ) ^ 2 := hj1
    _ ≤ ∑ j : Fin n, (ξ j : ℝ) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (ξ j : ℝ)) (Finset.mem_univ j₀)

/-- Japanese bracket frequency weight `ρ(ξ) = √(1 + waveNormSq ξ)`. -/
def rhoWeight (ξ : Fin n → ℤ) : ℝ := Real.sqrt (1 + waveNormSq ξ)

theorem rhoWeight_def (ξ : Fin n → ℤ) :
    rhoWeight ξ = Real.sqrt (1 + waveNormSq ξ) := by rfl

private theorem one_le_one_add_waveNormSq (ξ : Fin n → ℤ) : 1 ≤ 1 + waveNormSq ξ :=
  le_add_of_nonneg_right (waveNormSq_nonneg ξ)

private theorem sq_rhoWeight (ξ : Fin n → ℤ) : rhoWeight ξ ^ 2 = 1 + waveNormSq ξ :=
  Real.sq_sqrt (zero_le_one.trans (one_le_one_add_waveNormSq ξ))

/-- `rhoWeight ξ` is at least `1`. -/
theorem one_le_rhoWeight (ξ : Fin n → ℤ) : 1 ≤ rhoWeight ξ := by
  rw [rhoWeight_def]
  conv_lhs => rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (one_le_one_add_waveNormSq ξ)

/-- `rhoWeight ξ` is strictly positive. -/
theorem rhoWeight_pos (ξ : Fin n → ℤ) : 0 < rhoWeight ξ :=
  zero_lt_one.trans_le (one_le_rhoWeight ξ)

/-- `rhoWeight ξ` is nonnegative. -/
theorem rhoWeight_nonneg (ξ : Fin n → ℤ) : 0 ≤ rhoWeight ξ :=
  (rhoWeight_pos ξ).le

@[simp] theorem rhoWeight_neg (ξ : Fin n → ℤ) : rhoWeight (-ξ) = rhoWeight ξ := by
  simp [rhoWeight_def]

@[simp] theorem rhoWeight_zero : rhoWeight (0 : Fin n → ℤ) = 1 := by
  simp [rhoWeight_def]

/-- Subadditivity of `rhoWeight`: `rhoWeight (ξ + η) ≤ rhoWeight ξ + rhoWeight η`. -/
theorem rhoWeight_add_le (ξ η : Fin n → ℤ) :
    rhoWeight (ξ + η) ≤ rhoWeight ξ + rhoWeight η := by
  let v (ζ : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ (ζ j : ℝ)
  have hv (ζ : Fin n → ℤ) : ‖v ζ‖ ^ 2 = waveNormSq ζ := by
    rw [EuclideanSpace.real_norm_sq_eq]; rfl
  have htri : ‖v (ξ + η)‖ ≤ ‖v ξ‖ + ‖v η‖ := by
    have hadd : v (ξ + η) = v ξ + v η := by ext j; simp [v]
    exact hadd ▸ norm_add_le (v ξ) (v η)
  have hle (ζ : Fin n → ℤ) : ‖v ζ‖ ≤ rhoWeight ζ := by
    rw [rhoWeight_def, ← Real.sqrt_sq (norm_nonneg _), hv]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)
  have hsq : 1 + waveNormSq (ξ + η) ≤ (rhoWeight ξ + rhoWeight η) ^ 2 := by
    calc
      1 + waveNormSq (ξ + η) = 1 + ‖v (ξ + η)‖ ^ 2 := by rw [hv]
      _ ≤ 1 + (‖v ξ‖ + ‖v η‖) ^ 2 := by gcongr
      _ = 1 + ‖v ξ‖ ^ 2 + 2 * ‖v ξ‖ * ‖v η‖ + ‖v η‖ ^ 2 := by ring
      _ = 1 + waveNormSq ξ + 2 * ‖v ξ‖ * ‖v η‖ + waveNormSq η := by rw [hv, hv]
      _ ≤ (1 + waveNormSq ξ) + 2 * (rhoWeight ξ * rhoWeight η) + (1 + waveNormSq η) := by
            nlinarith [hle ξ, hle η, norm_nonneg (v ξ), norm_nonneg (v η),
              rhoWeight_nonneg ξ, rhoWeight_nonneg η]
      _ = (rhoWeight ξ + rhoWeight η) ^ 2 := by rw [← sq_rhoWeight ξ, ← sq_rhoWeight η]; ring
  rw [rhoWeight_def]
  exact Real.sqrt_le_iff.2 ⟨add_nonneg (rhoWeight_nonneg ξ) (rhoWeight_nonneg η), hsq⟩

/-- `rhoWeight (ξ + η) ≤ 2 * max (rhoWeight ξ) (rhoWeight η)`. -/
theorem rhoWeight_add_le_two_max (ξ η : Fin n → ℤ) :
    rhoWeight (ξ + η) ≤ 2 * max (rhoWeight ξ) (rhoWeight η) :=
  (rhoWeight_add_le ξ η).trans (by
    linarith [le_max_left (rhoWeight ξ) (rhoWeight η), le_max_right (rhoWeight ξ) (rhoWeight η)])

/-- Lower comparison on nonzero frequencies: `1 / 2 * rhoWeight ξ ^ 2 ≤ waveNormSq ξ`. -/
theorem half_rhoWeight_sq_le_waveNormSq {ξ : Fin n → ℤ} (hξ : ξ ≠ 0) :
    1 / 2 * rhoWeight ξ ^ 2 ≤ waveNormSq ξ := by
  rw [sq_rhoWeight]; linarith [waveNormSq_pos_of_ne_zero hξ]

/-- Upper comparison: `waveNormSq ξ ≤ rhoWeight ξ ^ 2`. -/
theorem waveNormSq_le_rhoWeight_sq (ξ : Fin n → ℤ) : waveNormSq ξ ≤ rhoWeight ξ ^ 2 := by
  rw [sq_rhoWeight]; linarith

/-- The Bessel Sobolev weight `(1 + waveNormSq ξ) ^ (s / 2)`. -/
def besselWeight (s : ℝ) (ξ : Fin n → ℤ) : ℝ := (1 + waveNormSq ξ) ^ (s / 2)

theorem besselWeight_def (s : ℝ) (ξ : Fin n → ℤ) :
    besselWeight s ξ = (1 + waveNormSq ξ) ^ (s / 2) := by rfl

/-- `besselWeight s ξ` equals `rhoWeight ξ ^ s`. -/
theorem besselWeight_eq_rhoWeight_rpow (s : ℝ) (ξ : Fin n → ℤ) :
    besselWeight s ξ = rhoWeight ξ ^ s := by
  rw [besselWeight_def, rhoWeight_def, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (zero_le_one.trans (one_le_one_add_waveNormSq ξ))]
  congr 1; ring

/-- `besselWeight s ξ` is strictly positive. -/
theorem besselWeight_pos (s : ℝ) (ξ : Fin n → ℤ) : 0 < besselWeight s ξ :=
  Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_one_add_waveNormSq ξ)) (s / 2)

/-- `besselWeight s ξ` is nonnegative. -/
theorem besselWeight_nonneg (s : ℝ) (ξ : Fin n → ℤ) : 0 ≤ besselWeight s ξ :=
  (besselWeight_pos s ξ).le

/-- Norm of `besselWeight s ξ` equals `besselWeight s ξ`. -/
theorem norm_besselWeight (s : ℝ) (ξ : Fin n → ℤ) :
    ‖besselWeight s ξ‖ = besselWeight s ξ :=
  Real.norm_of_nonneg (besselWeight_nonneg s ξ)

/-- The square of `besselWeight s ξ` equals `(1 + waveNormSq ξ) ^ s`. -/
theorem besselWeight_sq (s : ℝ) (ξ : Fin n → ℤ) :
    besselWeight s ξ ^ 2 = (1 + waveNormSq ξ) ^ s := by
  rw [besselWeight_def, ← Real.rpow_natCast,
    ← Real.rpow_mul (zero_le_one.trans (one_le_one_add_waveNormSq ξ))]
  norm_num

/-- Multiplicativity of `besselWeight` in the regularity order `s`. -/
theorem besselWeight_add (s t : ℝ) (ξ : Fin n → ℤ) :
    besselWeight (s + t) ξ = besselWeight s ξ * besselWeight t ξ := by
  rw [besselWeight_def, besselWeight_def, besselWeight_def, add_div,
    Real.rpow_add (zero_lt_one.trans_le (one_le_one_add_waveNormSq ξ))]

/-- Monotonicity of `besselWeight` in the regularity order. -/
theorem besselWeight_le_of_le {t s : ℝ} (h : t ≤ s) (ξ : Fin n → ℤ) :
    besselWeight t ξ ≤ besselWeight s ξ :=
  Real.rpow_le_rpow_of_exponent_le (one_le_one_add_waveNormSq ξ) (by linarith)

@[simp] theorem besselWeight_zero_left (ξ : Fin n → ℤ) : besselWeight 0 ξ = 1 := by
  simp [besselWeight_def]

@[simp] theorem besselWeight_zero_right (s : ℝ) : besselWeight s (0 : Fin n → ℤ) = 1 := by
  simp [besselWeight_def]

@[simp] theorem besselWeight_neg_right (s : ℝ) (ξ : Fin n → ℤ) :
    besselWeight s (-ξ) = besselWeight s ξ := by
  simp [besselWeight_def]

/-- Subadditive `rhoWeight` power bound for `besselWeight` when `0 ≤ s`. -/
theorem besselWeight_add_le_rhoWeight {s : ℝ} (hs : 0 ≤ s) (ξ η : Fin n → ℤ) :
    besselWeight s (ξ + η) ≤ (rhoWeight ξ + rhoWeight η) ^ s := by
  rw [besselWeight_eq_rhoWeight_rpow]
  exact Real.rpow_le_rpow (rhoWeight_nonneg _) (rhoWeight_add_le ξ η) hs

/-- Peetre-type submultiplicative inequality for `besselWeight` when `0 ≤ s`. -/
theorem besselWeight_add_le {s : ℝ} (hs : 0 ≤ s) (ξ η : Fin n → ℤ) :
    besselWeight s (ξ + η) ≤ (2 : ℝ) ^ (s / 2) * besselWeight s ξ * besselWeight s η := by
  let v (ζ : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ (ζ j : ℝ)
  have hv (ζ : Fin n → ℤ) : ‖v ζ‖ ^ 2 = waveNormSq ζ := by
    rw [EuclideanSpace.real_norm_sq_eq]; rfl
  have hsq : 1 + waveNormSq (ξ + η) ≤ 2 * (1 + waveNormSq ξ) * (1 + waveNormSq η) := by
    have hadd : v (ξ + η) = v ξ + v η := by ext j; simp [v]
    have htri : ‖v (ξ + η)‖ ≤ ‖v ξ‖ + ‖v η‖ := hadd ▸ norm_add_le (v ξ) (v η)
    have h2 : waveNormSq (ξ + η) ≤ 2 * waveNormSq ξ + 2 * waveNormSq η := by
      rw [← hv, ← hv, ← hv]
      nlinarith [norm_nonneg (v (ξ + η)), norm_nonneg (v ξ), norm_nonneg (v η),
        sq_nonneg (‖v ξ‖ - ‖v η‖)]
    nlinarith [waveNormSq_nonneg ξ, waveNormSq_nonneg η]
  have h1 : 0 ≤ 1 + waveNormSq (ξ + η) := zero_le_one.trans (one_le_one_add_waveNormSq _)
  have hpow := Real.rpow_le_rpow h1 hsq (by linarith : 0 ≤ s / 2)
  have h0ξ : 0 ≤ 1 + waveNormSq ξ := zero_le_one.trans (one_le_one_add_waveNormSq ξ)
  have h0η : 0 ≤ 1 + waveNormSq η := zero_le_one.trans (one_le_one_add_waveNormSq η)
  rw [Real.mul_rpow (mul_nonneg zero_le_two h0ξ) h0η, Real.mul_rpow zero_le_two h0ξ] at hpow
  simpa only [besselWeight_def, mul_assoc] using hpow

/-- Max-form subadditive bound for `besselWeight` when `0 ≤ s`:
`besselWeight s (ξ + η) ≤ (2 : ℝ) ^ s * max (besselWeight s ξ) (besselWeight s η)`. -/
theorem besselWeight_add_le_two_max {s : ℝ} (hs : 0 ≤ s) (ξ η : Fin n → ℤ) :
    besselWeight s (ξ + η) ≤ (2 : ℝ) ^ s * max (besselWeight s ξ) (besselWeight s η) := by
  rw [besselWeight_eq_rhoWeight_rpow, besselWeight_eq_rhoWeight_rpow,
    besselWeight_eq_rhoWeight_rpow]
  have h := Real.rpow_le_rpow (rhoWeight_nonneg _) (rhoWeight_add_le_two_max ξ η) hs
  rw [Real.mul_rpow zero_le_two (le_max_of_le_left (rhoWeight_nonneg ξ))] at h
  refine h.trans_eq ?_
  congr 1
  rcases le_total (rhoWeight ξ) (rhoWeight η) with hxy | hxy
  · rw [max_eq_right hxy, max_eq_right (Real.rpow_le_rpow (rhoWeight_nonneg _) hxy hs)]
  · rw [max_eq_left hxy, max_eq_left (Real.rpow_le_rpow (rhoWeight_nonneg _) hxy hs)]

end GeometryAndWeights

/-! ### 2. Real Toroidal Sobolev Space `ToroidalSobolev n s` -/

/-- The real toroidal Bessel-potential Sobolev space `H^s_#(𝕋ⁿ)` represented by
Hermitian-symmetric Fourier coefficient sequences `coeff : (Fin n → ℤ) → ℂ` with finite
weighted `ℓ²` norm `‖u‖² = ∑' ξ, (1 + waveNormSq ξ) ^ s * ‖coeff ξ‖² < ∞`. -/
@[ext]
structure ToroidalSobolev (n : ℕ) (s : ℝ) where
  /-- The `ξ`-th Fourier coefficient. -/
  coeff : (Fin n → ℤ) → ℂ
  /-- Hermitian symmetry ensuring real-valuedness on the unit torus. -/
  hermitian : ∀ ξ, coeff (-ξ) = starRingEnd ℂ (coeff ξ)
  /-- Square-summability of the Bessel-weighted Fourier coefficients. -/
  memℓp : Memℓp (fun ξ ↦ besselWeight s ξ • coeff ξ) 2

section SobolevSpace

variable {n : ℕ} {s t : ℝ}

/-- The Fourier coefficient map `ToroidalSobolev n s → (Fin n → ℤ) → ℂ` is injective. -/
theorem coeff_injective : Function.Injective (ToroidalSobolev.coeff (n := n) (s := s)) :=
  fun _ _ ↦ ToroidalSobolev.ext

/-- Hermitian symmetry of Fourier coefficients in `ToroidalSobolev n s`. -/
theorem coeff_neg_eq_conj (u : ToroidalSobolev n s) (ξ : Fin n → ℤ) :
    u.coeff (-ξ) = starRingEnd ℂ (u.coeff ξ) :=
  u.hermitian ξ

/-- The zero-frequency Fourier coefficient of a real toroidal Sobolev function is real. -/
theorem coeff_zero_im (u : ToroidalSobolev n s) : (u.coeff 0).im = 0 := by
  have h := u.hermitian 0
  rw [neg_zero] at h
  exact Complex.conj_eq_iff_im.1 h.symm

instance : Zero (ToroidalSobolev n s) :=
  ⟨⟨0, fun _ ↦ by simp, by simp only [Pi.zero_apply, smul_zero]; exact zero_memℓp⟩⟩

instance : Add (ToroidalSobolev n s) :=
  ⟨fun u v ↦ ⟨u.coeff + v.coeff, fun ξ ↦ by simp [u.hermitian ξ, v.hermitian ξ], by
    convert u.memℓp.add v.memℓp using 1; ext ξ; simp [smul_add]⟩⟩

instance : Neg (ToroidalSobolev n s) :=
  ⟨fun u ↦ ⟨-u.coeff, fun ξ ↦ by simp [u.hermitian ξ], by
    convert u.memℓp.neg using 1; ext ξ; simp⟩⟩

instance : Sub (ToroidalSobolev n s) :=
  ⟨fun u v ↦ ⟨u.coeff - v.coeff, fun ξ ↦ by simp [u.hermitian ξ, v.hermitian ξ], by
    convert u.memℓp.sub v.memℓp using 1; ext ξ; simp [smul_sub]⟩⟩

instance : SMul ℝ (ToroidalSobolev n s) :=
  ⟨fun r u ↦ ⟨fun ξ ↦ (r : ℂ) * u.coeff ξ,
    fun ξ ↦ by simp [u.hermitian ξ, Complex.conj_ofReal], by
    convert u.memℓp.const_smul r using 1
    ext ξ; simp only [Pi.smul_apply, Complex.real_smul]; ring⟩⟩

instance : SMul ℕ (ToroidalSobolev n s) := ⟨fun k u ↦ (k : ℝ) • u⟩

instance : SMul ℤ (ToroidalSobolev n s) := ⟨fun k u ↦ (k : ℝ) • u⟩

@[simp, grind =] theorem zero_coeff (ξ : Fin n → ℤ) :
    (0 : ToroidalSobolev n s).coeff ξ = 0 := by rfl

@[simp, grind =] theorem add_coeff (u v : ToroidalSobolev n s) (ξ : Fin n → ℤ) :
    (u + v).coeff ξ = u.coeff ξ + v.coeff ξ := by rfl

@[simp, grind =] theorem neg_coeff (u : ToroidalSobolev n s) (ξ : Fin n → ℤ) :
    (-u).coeff ξ = -u.coeff ξ := by rfl

@[simp, grind =] theorem sub_coeff (u v : ToroidalSobolev n s) (ξ : Fin n → ℤ) :
    (u - v).coeff ξ = u.coeff ξ - v.coeff ξ := by rfl

@[simp, grind =] theorem smul_coeff (r : ℝ) (u : ToroidalSobolev n s) (ξ : Fin n → ℤ) :
    (r • u).coeff ξ = (r : ℂ) * u.coeff ξ := by rfl

instance : AddCommGroup (ToroidalSobolev n s) :=
  coeff_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ funext fun _ ↦ Nat.cast_smul_eq_nsmul ℝ _ _)
    (fun _ _ ↦ funext fun _ ↦ Int.cast_smul_eq_zsmul ℝ _ _)

instance : Module ℝ (ToroidalSobolev n s) :=
  coeff_injective.module ℝ ⟨⟨ToroidalSobolev.coeff, rfl⟩, fun _ _ ↦ rfl⟩
    fun r u ↦ funext fun ξ ↦ by simp [Complex.real_smul]

private def coeffLinearMap : ToroidalSobolev n s →ₗ[ℝ] (Fin n → ℤ) → ℂ where
  toFun := ToroidalSobolev.coeff
  map_add' _ _ := rfl
  map_smul' r u := by ext ξ; simp [Complex.real_smul]

@[simp] theorem sum_coeff {ι : Type*} (S : Finset ι) (u : ι → ToroidalSobolev n s)
    (ξ : Fin n → ℤ) : (∑ i ∈ S, u i).coeff ξ = ∑ i ∈ S, (u i).coeff ξ := by
  have h := congrFun (map_sum (coeffLinearMap (n := n) (s := s)) u S) ξ
  simpa only [coeffLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply] using h

/-! ### Identification with Hermitian `ℓ²(ℤⁿ, ℂ)` and Real Hilbert Structure -/

/-- Weighted Fourier sequence map `ToroidalSobolev n s →ₗ[ℝ] ℓ²(ℤⁿ, ℂ)`. -/
def toℓ2 : ToroidalSobolev n s →ₗ[ℝ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2 where
  toFun u := ⟨fun ξ ↦ besselWeight s ξ • u.coeff ξ, u.memℓp⟩
  map_add' u v := by
    ext ξ
    change (besselWeight s ξ : ℂ) * (u.coeff ξ + v.coeff ξ) =
      (besselWeight s ξ : ℂ) * u.coeff ξ + (besselWeight s ξ : ℂ) * v.coeff ξ
    ring
  map_smul' r u := by ext ξ; simp [Complex.real_smul, mul_left_comm]

theorem toℓ2_def (u : ToroidalSobolev n s) :
    toℓ2 u = ⟨fun ξ ↦ besselWeight s ξ • u.coeff ξ, u.memℓp⟩ := by rfl

@[simp, grind =] theorem toℓ2_apply (u : ToroidalSobolev n s) (ξ : Fin n → ℤ) :
    toℓ2 u ξ = (besselWeight s ξ : ℂ) * u.coeff ξ := by simp [toℓ2_def, Complex.real_smul]

/-- `toℓ2` is injective. -/
theorem toℓ2_injective : Function.Injective (toℓ2 (n := n) (s := s)) := by
  intro u v huv
  ext ξ
  have hξ := congrFun (congrArg Subtype.val huv) ξ
  simp only [toℓ2_def, Complex.real_smul] at hξ
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (besselWeight_pos s ξ).ne') hξ

/-- Closed real subspace of Hermitian-symmetric sequences in `ℓ²(ℤⁿ, ℂ)`. -/
def hermitianℓ2Submodule (n : ℕ) : Submodule ℝ (lp (fun _ : Fin n → ℤ ↦ ℂ) 2) where
  carrier := {x | ∀ ξ, x (-ξ) = starRingEnd ℂ (x ξ)}
  zero_mem' ξ := by simp
  add_mem' hx hy ξ := by simp [hx ξ, hy ξ]
  smul_mem' r _ hx ξ := by
    simp only [lp.coeFn_smul, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
      hx ξ]

@[simp] theorem mem_hermitianℓ2Submodule {x : lp (fun _ : Fin n → ℤ ↦ ℂ) 2} :
    x ∈ hermitianℓ2Submodule n ↔ ∀ ξ, x (-ξ) = starRingEnd ℂ (x ξ) := Iff.rfl

/-- `hermitianℓ2Submodule n` is closed in `ℓ²(ℤⁿ, ℂ)`. -/
theorem isClosed_hermitianℓ2Submodule (n : ℕ) :
    IsClosed (hermitianℓ2Submodule n : Set (lp (fun _ : Fin n → ℤ ↦ ℂ) 2)) := by
  have hset : (hermitianℓ2Submodule n : Set (lp (fun _ : Fin n → ℤ ↦ ℂ) 2)) =
      ⋂ ξ : Fin n → ℤ, {x | x (-ξ) = starRingEnd ℂ (x ξ)} := by
    ext x; simp
  rw [hset]
  refine isClosed_iInter fun ξ ↦ isClosed_eq ?_ ?_
  · exact (lp.lipschitzWith_one_eval 2 (-ξ)).continuous
  · exact Complex.continuous_conj.comp (lp.lipschitzWith_one_eval 2 ξ).continuous

instance (n : ℕ) : CompleteSpace (hermitianℓ2Submodule n) :=
  (isClosed_hermitianℓ2Submodule n).completeSpace_coe

instance : NormedAddCommGroup (ToroidalSobolev n s) :=
  NormedAddCommGroup.induced _ _ (toℓ2 : ToroidalSobolev n s →ₗ[ℝ] _) toℓ2_injective

instance : NormedSpace ℝ (ToroidalSobolev n s) :=
  NormedSpace.induced ℝ _ _ (toℓ2 : ToroidalSobolev n s →ₗ[ℝ] _)

instance : Inner ℝ (ToroidalSobolev n s) :=
  ⟨fun u v ↦ Complex.re ⟪toℓ2 u, toℓ2 v⟫_ℂ⟩

instance : InnerProductSpace ℝ (ToroidalSobolev n s) where
  norm_sq_eq_re_inner u := by
    change ‖toℓ2 u‖ ^ 2 = (⟪toℓ2 u, toℓ2 u⟫_ℂ).re
    simpa using norm_sq_eq_re_inner (𝕜 := ℂ) (toℓ2 u)
  conj_inner_symm u v := by
    change starRingEnd ℝ (⟪toℓ2 v, toℓ2 u⟫_ℂ).re = (⟪toℓ2 u, toℓ2 v⟫_ℂ).re
    rw [starRingEnd_apply, star_trivial]
    exact (inner_re_symm (𝕜 := ℂ) (toℓ2 u) (toℓ2 v)).symm
  add_left u v w := by
    change (⟪toℓ2 (u + v), toℓ2 w⟫_ℂ).re = (⟪toℓ2 u, toℓ2 w⟫_ℂ).re + (⟪toℓ2 v, toℓ2 w⟫_ℂ).re
    rw [map_add, InnerProductSpace.add_left (𝕜 := ℂ) (toℓ2 u) (toℓ2 v) (toℓ2 w), Complex.add_re]
  smul_left u v r := by
    change (⟪toℓ2 (r • u), toℓ2 v⟫_ℂ).re = r * (⟪toℓ2 u, toℓ2 v⟫_ℂ).re
    rw [map_smul, inner_smul_left_eq_smul, Complex.real_smul, Complex.re_ofReal_mul]

@[simp] theorem norm_toℓ2 (u : ToroidalSobolev n s) : ‖toℓ2 u‖ = ‖u‖ := by rfl

theorem inner_eq_re_inner_toℓ2 (u v : ToroidalSobolev n s) :
    ⟪u, v⟫_ℝ = Complex.re ⟪toℓ2 u, toℓ2 v⟫_ℂ := by rfl

/-- Real linear isometry embedding `ToroidalSobolev n s →ₗᵢ[ℝ] ℓ²(ℤⁿ, ℂ)`. -/
def toℓ2ₗᵢ : ToroidalSobolev n s →ₗᵢ[ℝ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2 where
  __ := toℓ2
  norm_map' := norm_toℓ2

@[simp] theorem toℓ2ₗᵢ_apply (u : ToroidalSobolev n s) : toℓ2ₗᵢ u = toℓ2 u := by rfl

private def ofHermitianℓ2 (x : hermitianℓ2Submodule n) : ToroidalSobolev n s where
  coeff ξ := (besselWeight s ξ)⁻¹ • x.1 ξ
  hermitian ξ := by
    have hx := x.2 ξ
    simp only [Complex.real_smul, Complex.ofReal_inv, besselWeight_neg_right, hx, map_mul,
      map_inv₀, Complex.conj_ofReal]
  memℓp := by
    convert lp.memℓp x.1 using 1
    ext ξ
    simp only [Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (besselWeight_pos s ξ).ne'), one_mul]

/-- Isometric real linear equivalence `ToroidalSobolev n s ≃ₗᵢ[ℝ] hermitianℓ2Submodule n`. -/
def equivHermitianℓ2 : ToroidalSobolev n s ≃ₗᵢ[ℝ] hermitianℓ2Submodule n where
  toFun u := ⟨toℓ2 u, fun ξ ↦ by
    simp only [toℓ2_apply, besselWeight_neg_right, u.hermitian ξ, map_mul, Complex.conj_ofReal]⟩
  map_add' u v := by ext ξ; simp
  map_smul' r u := by ext ξ; simp [Complex.real_smul]
  invFun := ofHermitianℓ2
  left_inv u := by
    ext ξ
    simp only [ofHermitianℓ2, toℓ2_apply, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (besselWeight_pos s ξ).ne'), one_mul]
  right_inv x := by
    ext ξ
    simp only [toℓ2_apply, ofHermitianℓ2, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (besselWeight_pos s ξ).ne'), one_mul]
  norm_map' _ := rfl

@[simp] theorem equivHermitianℓ2_apply (u : ToroidalSobolev n s) :
    (equivHermitianℓ2 u : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) = toℓ2 u := by rfl

@[simp] theorem equivHermitianℓ2_symm_coeff (x : hermitianℓ2Submodule n) (ξ : Fin n → ℤ) :
    ((equivHermitianℓ2 (n := n) (s := s)).symm x).coeff ξ =
      ((besselWeight s ξ)⁻¹ : ℂ) * x.1 ξ := by
  change (ofHermitianℓ2 x).coeff ξ = _
  simp [ofHermitianℓ2, Complex.real_smul]

instance : CompleteSpace (ToroidalSobolev n s) :=
  (equivHermitianℓ2 (n := n) (s := s)).toIsometryEquiv.completeSpace_iff.2 inferInstance

/-- Bessel-weighted square-summability of `besselWeight s ξ * ‖u.coeff ξ‖` to `‖u‖ ^ 2`. -/
theorem hasSum_sq_besselWeight_mul_norm_coeff (u : ToroidalSobolev n s) :
    HasSum (fun ξ ↦ (besselWeight s ξ * ‖u.coeff ξ‖) ^ 2) (‖u‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (toℓ2 u)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, toℓ2_apply, norm_mul, Complex.norm_real,
    norm_besselWeight, norm_toℓ2] using h

/-- Parseval's norm identity for `ToroidalSobolev n s`:
`HasSum (fun ξ ↦ (1 + waveNormSq ξ) ^ s * ‖u.coeff ξ‖ ^ 2) (‖u‖ ^ 2)`. -/
theorem hasSum_norm_sq (u : ToroidalSobolev n s) :
    HasSum (fun ξ ↦ (1 + waveNormSq ξ) ^ s * ‖u.coeff ξ‖ ^ 2) (‖u‖ ^ 2) := by
  convert hasSum_sq_besselWeight_mul_norm_coeff u using 2 with ξ
  rw [mul_pow, besselWeight_sq]

/-- Parseval's norm formula as a `tsum`:
`‖u‖ ^ 2 = ∑' ξ, (1 + waveNormSq ξ) ^ s * ‖u.coeff ξ‖ ^ 2`. -/
theorem norm_sq_eq_tsum (u : ToroidalSobolev n s) :
    ‖u‖ ^ 2 = ∑' ξ, (1 + waveNormSq ξ) ^ s * ‖u.coeff ξ‖ ^ 2 :=
  (hasSum_norm_sq u).tsum_eq.symm

/-- Complex Parseval inner product series converging to `⟪toℓ2 u, toℓ2 v⟫_ℂ`. -/
theorem hasSum_inner_complex (u v : ToroidalSobolev n s) :
    HasSum (fun ξ ↦ ((1 + waveNormSq ξ) ^ s : ℝ) • (starRingEnd ℂ (u.coeff ξ) * v.coeff ξ))
      ⟪toℓ2 u, toℓ2 v⟫_ℂ := by
  convert lp.hasSum_inner (toℓ2 u) (toℓ2 v) using 1
  ext ξ
  rw [toℓ2_apply, toℓ2_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
    Complex.real_smul, ← besselWeight_sq s ξ, Complex.ofReal_pow]
  ring

/-- Real Parseval inner product identity for `ToroidalSobolev n s`. -/
theorem hasSum_inner (u v : ToroidalSobolev n s) :
    HasSum (fun ξ ↦ (1 + waveNormSq ξ) ^ s * Complex.re (starRingEnd ℂ (u.coeff ξ) * v.coeff ξ))
      ⟪u, v⟫_ℝ := by
  change HasSum _ (Complex.re ⟪toℓ2 u, toℓ2 v⟫_ℂ)
  have h := Complex.reCLM.hasSum (hasSum_inner_complex u v)
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.real_smul, Complex.re_ofReal_mul]
    using h

/-- Real inner product formula in `ToroidalSobolev n s`. -/
theorem inner_eq_re_tsum (u v : ToroidalSobolev n s) :
    ⟪u, v⟫_ℝ = Complex.re (∑' ξ,
      ((1 + waveNormSq ξ) ^ s : ℝ) • (starRingEnd ℂ (u.coeff ξ) * v.coeff ξ)) := by
  rw [inner_eq_re_inner_toℓ2, (hasSum_inner_complex u v).tsum_eq]

/-- Each weighted Fourier coefficient is bounded by the Sobolev norm:
`besselWeight s ξ * ‖u.coeff ξ‖ ≤ ‖u‖`. -/
theorem norm_coeff_le (u : ToroidalSobolev n s) (ξ : Fin n → ℤ) :
    besselWeight s ξ * ‖u.coeff ξ‖ ≤ ‖u‖ := by
  have h := lp.norm_apply_le_norm (by norm_num) (toℓ2 u) ξ
  simpa only [toℓ2_apply, norm_mul, Complex.norm_real, norm_besselWeight, norm_toℓ2] using h

/-- Dominated convergence in `ToroidalSobolev n s`: coefficientwise convergence with a summable
bound on `(besselWeight s ξ * ‖(u x).coeff ξ - v.coeff ξ‖) ^ 2` implies norm convergence. -/
theorem tendsto_of_tendsto_coeff {α : Type*} {l : Filter α} {u : α → ToroidalSobolev n s}
    {v : ToroidalSobolev n s} {bound : (Fin n → ℤ) → ℝ} (hbound : Summable bound)
    (hcoeff : ∀ ξ, Tendsto (fun x ↦ (u x).coeff ξ) l (𝓝 (v.coeff ξ)))
    (hle : ∀ᶠ x in l, ∀ ξ, (besselWeight s ξ * ‖(u x).coeff ξ - v.coeff ξ‖) ^ 2 ≤ bound ξ) :
    Tendsto u l (𝓝 v) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun x ↦ ‖u x - v‖ ^ 2) l (𝓝 0) := by
    have hlim (ξ : Fin n → ℤ) :
        Tendsto (fun x ↦ (besselWeight s ξ * ‖(u x).coeff ξ - v.coeff ξ‖) ^ 2) l (𝓝 0) := by
      have h := ((hcoeff ξ).sub_const (v.coeff ξ)).norm
      rw [sub_self, norm_zero] at h
      simpa using (h.const_mul (besselWeight s ξ)).pow 2
    have h := tendsto_tsum_of_dominated_convergence hbound hlim
      (hle.mono fun x hx ξ ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hx ξ)
    simp only [tsum_zero] at h
    refine h.congr fun x ↦ ?_
    rw [← (hasSum_sq_besselWeight_mul_norm_coeff (u x - v)).tsum_eq]; simp
  have h := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using h

/-- Continuous real-linear evaluation of the `ξ`-th Fourier coefficient on `ToroidalSobolev n s`. -/
def coeffCLM (n : ℕ) (s : ℝ) (ξ : Fin n → ℤ) : ToroidalSobolev n s →L[ℝ] ℂ :=
  (LinearMap.proj ξ ∘ₗ coeffLinearMap).mkContinuous (besselWeight s ξ)⁻¹ fun u ↦ by
    change ‖u.coeff ξ‖ ≤ (besselWeight s ξ)⁻¹ * ‖u‖
    rw [le_inv_mul_iff₀ (besselWeight_pos s ξ)]
    exact norm_coeff_le u ξ

theorem coeffCLM_def (n : ℕ) (s : ℝ) (ξ : Fin n → ℤ) (u : ToroidalSobolev n s) :
    coeffCLM n s ξ u = u.coeff ξ := by rfl

@[simp, grind =] theorem coeffCLM_apply (n : ℕ) (s : ℝ) (ξ : Fin n → ℤ) (u : ToroidalSobolev n s) :
    coeffCLM n s ξ u = u.coeff ξ := by rfl

/-- Pointwise Bessel-weighted comparison yields the norm bound `‖v‖ ≤ C * ‖u‖`. -/
theorem norm_le_of_forall_le {u : ToroidalSobolev n s} {v : ToroidalSobolev n t} {C : ℝ}
    (hC : 0 ≤ C)
    (h : ∀ ξ, besselWeight t ξ * ‖v.coeff ξ‖ ≤ C * (besselWeight s ξ * ‖u.coeff ξ‖)) :
    ‖v‖ ≤ C * ‖u‖ := by
  have hle : ‖v‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun ξ ↦ ?_) (hasSum_sq_besselWeight_mul_norm_coeff v)
      ((hasSum_sq_besselWeight_mul_norm_coeff u).mul_left (C ^ 2))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (besselWeight_nonneg t ξ) (norm_nonneg _)) (h ξ) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hle

/-- Pointwise Bessel-weighted comparison yields `Memℓp (fun ξ ↦ besselWeight t ξ • c ξ) 2`. -/
theorem memℓp_of_forall_le {u : ToroidalSobolev n s} {c : (Fin n → ℤ) → ℂ} {C : ℝ}
    (hC : 0 ≤ C)
    (h : ∀ ξ, besselWeight t ξ * ‖c ξ‖ ≤ C * (besselWeight s ξ * ‖u.coeff ξ‖)) :
    Memℓp (fun ξ ↦ besselWeight t ξ • c ξ) 2 := by
  refine (u.memℓp.const_smul C).mono' fun ξ ↦ ?_
  rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul, norm_besselWeight, norm_besselWeight,
    Real.norm_of_nonneg hC]
  exact h ξ

end SobolevSpace

/-! ### 3. Zero-Mean Subspace and Product Hilbert Spaces -/

section ZeroMeanAndProducts

/-- The closed zero-mean real submodule `Ḣ^s_#(𝕋ⁿ) = {u ∈ H^s_#(𝕋ⁿ) : u.coeff 0 = 0}`. -/
def toroidalZeroMeanSubmodule (n : ℕ) (s : ℝ) : Submodule ℝ (ToroidalSobolev n s) :=
  LinearMap.ker (coeffCLM n s 0 : ToroidalSobolev n s →ₗ[ℝ] ℂ)

/-- `toroidalZeroMeanSubmodule n s` is closed in `ToroidalSobolev n s`. -/
theorem isClosed_toroidalZeroMeanSubmodule (n : ℕ) (s : ℝ) :
    IsClosed (toroidalZeroMeanSubmodule n s : Set (ToroidalSobolev n s)) :=
  isClosed_singleton.preimage (coeffCLM n s 0).continuous

instance (n : ℕ) (s : ℝ) : CompleteSpace (toroidalZeroMeanSubmodule n s) :=
  (isClosed_toroidalZeroMeanSubmodule n s).completeSpace_coe

/-- The homogeneous zero-mean real toroidal Sobolev Hilbert space `Ḣ^s_#(𝕋ⁿ)`. -/
abbrev ToroidalZeroMean (n : ℕ) (s : ℝ) : Type := ↥(toroidalZeroMeanSubmodule n s)

@[simp, grind =] theorem mem_toroidalZeroMeanSubmodule {n : ℕ} {s : ℝ}
    {u : ToroidalSobolev n s} :
    u ∈ toroidalZeroMeanSubmodule n s ↔ u.coeff 0 = 0 := by
  simp [toroidalZeroMeanSubmodule]

@[simp] theorem coeff_zero_eq_zero {n : ℕ} {s : ℝ} (u : ToroidalZeroMean n s) :
    (u : ToroidalSobolev n s).coeff 0 = 0 :=
  mem_toroidalZeroMeanSubmodule.1 u.2

/-- Norm of a zero-mean Sobolev element agrees with its ambient `ToroidalSobolev` norm. -/
theorem ToroidalZeroMean.norm_subtype {n : ℕ} {s : ℝ} (u : ToroidalZeroMean n s) :
    ‖(u : ToroidalSobolev n s)‖ = ‖u‖ := by rfl

/-- Inner product on `ToroidalZeroMean` agrees with the ambient `ToroidalSobolev` inner product. -/
theorem ToroidalZeroMean.inner_subtype {n : ℕ} {s : ℝ} (u v : ToroidalZeroMean n s) :
    ⟪(u : ToroidalSobolev n s), (v : ToroidalSobolev n s)⟫_ℝ = ⟪u, v⟫_ℝ := by rfl

/-- The `n`-component vector-valued toroidal Sobolev Hilbert space `(H^s_#(𝕋ⁿ))ⁿ`. -/
abbrev ToroidalVec (n : ℕ) (s : ℝ) : Type := PiLp 2 (fun _ : Fin n ↦ ToroidalSobolev n s)

/-- The `n`-component zero-mean vector-valued toroidal Sobolev Hilbert space `(Ḣ^s_#(𝕋ⁿ))ⁿ`. -/
abbrev ToroidalVecZeroMean (n : ℕ) (s : ℝ) : Type := PiLp 2 (fun _ : Fin n ↦ ToroidalZeroMean n s)

/-- Canonical isometric embedding `ToroidalVecZeroMean n s →L[ℝ] ToroidalVec n s`. -/
def ToroidalVecZeroMean.toVecCLM (n : ℕ) (s : ℝ) :
    ToroidalVecZeroMean n s →L[ℝ] ToroidalVec n s :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 fun j ↦ (v j : ToroidalSobolev n s)
      map_add' := fun u v ↦ by ext j; simp
      map_smul' := fun r u ↦ by ext j; simp }
    1 fun v ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp

@[simp, grind =] theorem ToroidalVecZeroMean.toVecCLM_apply {n : ℕ} {s : ℝ}
    (v : ToroidalVecZeroMean n s) (j : Fin n) :
    ToroidalVecZeroMean.toVecCLM n s v j = (v j : ToroidalSobolev n s) := by rfl

/-- `ToroidalVecZeroMean.toVecCLM` is a linear isometry. -/
@[simp] theorem norm_toVecCLM {n : ℕ} {s : ℝ} (v : ToroidalVecZeroMean n s) :
    ‖ToroidalVecZeroMean.toVecCLM n s v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2]
  simp

/-- `ToroidalVecZeroMean.toVecCLM` is injective. -/
theorem toVecCLM_injective (n : ℕ) (s : ℝ) :
    Function.Injective (ToroidalVecZeroMean.toVecCLM n s) := fun u v huv ↦ by
  apply WithLp.ofLp_injective 2
  ext1 j
  exact Subtype.ext (congrArg (fun w : ToroidalVec n s ↦ w j) huv)

/-- The `n × n` matrix-valued toroidal Sobolev Hilbert space `(H^s_#(𝕋ⁿ))^(n × n)`. -/
abbrev ToroidalMat (n : ℕ) (s : ℝ) : Type :=
  PiLp 2 (fun _ : Fin n × Fin n ↦ ToroidalSobolev n s)

end ZeroMeanAndProducts

/-! ### 4. Inclusions and Log-Convex Sobolev Interpolation -/

section InclusionsAndInterpolation

variable {n : ℕ} {r s t : ℝ}

/-- Isometric regularity-index transport `ToroidalSobolev n s ≃ₗᵢ[ℝ] ToroidalSobolev n t`
when `s = t`. -/
def recast (h : s = t) : ToroidalSobolev n s ≃ₗᵢ[ℝ] ToroidalSobolev n t where
  toFun u := ⟨u.coeff, u.hermitian, h ▸ u.memℓp⟩
  map_add' _ _ := by ext ξ; rfl
  map_smul' _ _ := by ext ξ; rfl
  invFun v := ⟨v.coeff, v.hermitian, h.symm ▸ v.memℓp⟩
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_tsum, norm_sq_eq_tsum]
    congr 1; ext ξ; simp [h]

@[simp, grind =] theorem recast_coeff (h : s = t) (u : ToroidalSobolev n s) (ξ : Fin n → ℤ) :
    (recast h u).coeff ξ = u.coeff ξ := by rfl

@[simp, grind =] theorem recast_symm_coeff (h : s = t) (v : ToroidalSobolev n t) (ξ : Fin n → ℤ) :
    ((recast h).symm v).coeff ξ = v.coeff ξ := by rfl

@[simp] theorem recast_refl (u : ToroidalSobolev n s) : recast rfl u = u := by
  ext ξ; rfl

private theorem besselWeight_mul_norm_le_of_le (h : t ≤ s) (u : ToroidalSobolev n s)
    (ξ : Fin n → ℤ) :
    besselWeight t ξ * ‖u.coeff ξ‖ ≤ 1 * (besselWeight s ξ * ‖u.coeff ξ‖) := by
  rw [one_mul]; exact mul_le_mul_of_nonneg_right (besselWeight_le_of_le h ξ) (norm_nonneg _)

/-- Continuous coefficient-preserving Sobolev inclusion `H^s_#(𝕋ⁿ) →L[ℝ] H^t_#(𝕋ⁿ)`
for `t ≤ s`. -/
def inclusion (h : t ≤ s) : ToroidalSobolev n s →L[ℝ] ToroidalSobolev n t :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u.coeff, u.hermitian,
        memℓp_of_forall_le zero_le_one (besselWeight_mul_norm_le_of_le h u)⟩
      map_add' := fun _ _ ↦ by ext ξ; rfl
      map_smul' := fun _ _ ↦ by ext ξ; rfl }
    1 fun u ↦ norm_le_of_forall_le zero_le_one (besselWeight_mul_norm_le_of_le h u)

theorem inclusion_def (h : t ≤ s) (u : ToroidalSobolev n s) :
    (inclusion h u).coeff = u.coeff := by rfl

@[simp, grind =] theorem inclusion_coeff (h : t ≤ s) (u : ToroidalSobolev n s) (ξ : Fin n → ℤ) :
    (inclusion h u).coeff ξ = u.coeff ξ := by rfl

/-- The Sobolev inclusion `H^s_# → H^t_#` (`t ≤ s`) is a contraction. -/
theorem norm_inclusion_le (h : t ≤ s) (u : ToroidalSobolev n s) : ‖inclusion h u‖ ≤ ‖u‖ := by
  simpa using norm_le_of_forall_le (u := u) (v := inclusion h u) zero_le_one
    (besselWeight_mul_norm_le_of_le h u)

/-- The Sobolev inclusion `H^s_# → H^t_#` (`t ≤ s`) is injective. -/
theorem inclusion_injective (h : t ≤ s) : Function.Injective (inclusion (n := n) h) :=
  fun _ _ huv ↦ ToroidalSobolev.ext <| funext fun ξ ↦ by
    simpa only [inclusion_coeff] using congrArg (fun w : ToroidalSobolev n t ↦ w.coeff ξ) huv

@[simp] theorem inclusion_comp (h₁ : r ≤ t) (h₂ : t ≤ s) (u : ToroidalSobolev n s) :
    inclusion h₁ (inclusion h₂ u) = inclusion (h₁.trans h₂) u := by ext ξ; simp

@[simp] theorem inclusion_refl (u : ToroidalSobolev n s) : inclusion le_rfl u = u := by
  ext ξ; simp

/-- Continuous zero-mean Sobolev inclusion `Ḣ^s_#(𝕋ⁿ) →L[ℝ] Ḣ^t_#(𝕋ⁿ)` for `t ≤ s`. -/
def zeroMeanInclusion (h : t ≤ s) : ToroidalZeroMean n s →L[ℝ] ToroidalZeroMean n t :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨inclusion h u.1, mem_toroidalZeroMeanSubmodule.2 (by simp)⟩
      map_add' := fun u v ↦ Subtype.ext (map_add (inclusion h) u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (map_smul (inclusion h) c u.1) }
    1 fun u ↦ by
      rw [one_mul]; exact norm_inclusion_le h u.1

theorem zeroMeanInclusion_def (h : t ≤ s) (u : ToroidalZeroMean n s) :
    (zeroMeanInclusion h u : ToroidalSobolev n t) = inclusion h u := by rfl

@[simp, grind =] theorem zeroMeanInclusion_coe (h : t ≤ s) (u : ToroidalZeroMean n s) :
    (zeroMeanInclusion h u : ToroidalSobolev n t) = inclusion h u := by rfl

/-- The zero-mean Sobolev inclusion `Ḣ^s_# → Ḣ^t_#` (`t ≤ s`) is a contraction. -/
theorem norm_zeroMeanInclusion_le (h : t ≤ s) (u : ToroidalZeroMean n s) :
    ‖zeroMeanInclusion h u‖ ≤ ‖u‖ :=
  norm_inclusion_le h u.1

/-- The zero-mean Sobolev inclusion `Ḣ^s_# → Ḣ^t_#` (`t ≤ s`) is injective. -/
theorem zeroMeanInclusion_injective (h : t ≤ s) :
    Function.Injective (zeroMeanInclusion (n := n) h) := fun _ _ huv ↦
  Subtype.ext (inclusion_injective h (congrArg Subtype.val huv))

@[simp] theorem zeroMeanInclusion_comp (h₁ : r ≤ t) (h₂ : t ≤ s) (u : ToroidalZeroMean n s) :
    zeroMeanInclusion h₁ (zeroMeanInclusion h₂ u) = zeroMeanInclusion (h₁.trans h₂) u :=
  Subtype.ext (inclusion_comp h₁ h₂ u.1)

@[simp] theorem zeroMeanInclusion_refl (u : ToroidalZeroMean n s) :
    zeroMeanInclusion le_rfl u = u :=
  Subtype.ext (inclusion_refl u.1)

/-- Continuous vector Sobolev inclusion `ToroidalVec n s →L[ℝ] ToroidalVec n t` for `t ≤ s`. -/
def vecInclusion (h : t ≤ s) : ToroidalVec n s →L[ℝ] ToroidalVec n t :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 fun j ↦ inclusion h (v j)
      map_add' := fun u v ↦ by apply WithLp.ofLp_injective 2; ext1 j; simp
      map_smul' := fun c u ↦ by apply WithLp.ofLp_injective 2; ext1 j; simp }
    1 fun v ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_le_sum fun j _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_inclusion_le h (v j)) 2

theorem vecInclusion_def (h : t ≤ s) (v : ToroidalVec n s) :
    vecInclusion h v = WithLp.toLp 2 fun j ↦ inclusion h (v j) := by rfl

@[simp, grind =] theorem vecInclusion_apply (h : t ≤ s) (v : ToroidalVec n s) (j : Fin n) :
    vecInclusion h v j = inclusion h (v j) := by rfl

/-- The vector Sobolev inclusion is a contraction. -/
theorem norm_vecInclusion_le (h : t ≤ s) (v : ToroidalVec n s) : ‖vecInclusion h v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum fun j _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (norm_inclusion_le h (v j)) 2

/-- The vector Sobolev inclusion is injective. -/
theorem vecInclusion_injective (h : t ≤ s) : Function.Injective (vecInclusion (n := n) h) :=
  fun _ _ huv ↦ by
    apply WithLp.ofLp_injective 2
    ext1 j
    exact inclusion_injective h (congrArg (fun w : ToroidalVec n t ↦ w j) huv)

@[simp] theorem vecInclusion_comp (h₁ : r ≤ t) (h₂ : t ≤ s) (v : ToroidalVec n s) :
    vecInclusion h₁ (vecInclusion h₂ v) = vecInclusion (h₁.trans h₂) v := by
  apply WithLp.ofLp_injective 2; ext1 j; simp

@[simp] theorem vecInclusion_refl (v : ToroidalVec n s) : vecInclusion le_rfl v = v := by
  apply WithLp.ofLp_injective 2; ext1 j; simp

/-- Continuous zero-mean vector Sobolev inclusion
`ToroidalVecZeroMean n s →L[ℝ] ToroidalVecZeroMean n t` for `t ≤ s`. -/
def vecZeroMeanInclusion (h : t ≤ s) :
    ToroidalVecZeroMean n s →L[ℝ] ToroidalVecZeroMean n t :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 fun j ↦ zeroMeanInclusion h (v j)
      map_add' := fun u v ↦ by apply WithLp.ofLp_injective 2; ext1 j; simp
      map_smul' := fun c u ↦ by apply WithLp.ofLp_injective 2; ext1 j; simp }
    1 fun v ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_le_sum fun j _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_zeroMeanInclusion_le h (v j)) 2

theorem vecZeroMeanInclusion_def (h : t ≤ s) (v : ToroidalVecZeroMean n s) :
    vecZeroMeanInclusion h v = WithLp.toLp 2 fun j ↦ zeroMeanInclusion h (v j) := by rfl

@[simp, grind =] theorem vecZeroMeanInclusion_apply (h : t ≤ s) (v : ToroidalVecZeroMean n s)
    (j : Fin n) : vecZeroMeanInclusion h v j = zeroMeanInclusion h (v j) := by rfl

/-- The zero-mean vector Sobolev inclusion is a contraction. -/
theorem norm_vecZeroMeanInclusion_le (h : t ≤ s) (v : ToroidalVecZeroMean n s) :
    ‖vecZeroMeanInclusion h v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum fun j _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (norm_zeroMeanInclusion_le h (v j)) 2

/-- The zero-mean vector Sobolev inclusion is injective. -/
theorem vecZeroMeanInclusion_injective (h : t ≤ s) :
    Function.Injective (vecZeroMeanInclusion (n := n) h) := fun _ _ huv ↦ by
  apply WithLp.ofLp_injective 2
  ext1 j
  exact zeroMeanInclusion_injective h (congrArg (fun w : ToroidalVecZeroMean n t ↦ w j) huv)

@[simp] theorem vecZeroMeanInclusion_comp (h₁ : r ≤ t) (h₂ : t ≤ s)
    (v : ToroidalVecZeroMean n s) :
    vecZeroMeanInclusion h₁ (vecZeroMeanInclusion h₂ v) =
      vecZeroMeanInclusion (h₁.trans h₂) v := by
  apply WithLp.ofLp_injective 2; ext1 j; simp

@[simp] theorem vecZeroMeanInclusion_refl (v : ToroidalVecZeroMean n s) :
    vecZeroMeanInclusion le_rfl v = v := by
  apply WithLp.ofLp_injective 2; ext1 j; simp

/-- **Sobolev interpolation inequality**: for `t = (1 - θ) * r + θ * s` with `θ ∈ [0, 1]`,
`‖inclusion hts u‖ ≤ ‖inclusion hr u‖ ^ (1 - θ) * ‖u‖ ^ θ`. -/
theorem norm_interpolation {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ht : t = (1 - θ) * r + θ * s) (u : ToroidalSobolev n s) (hr : r ≤ s) (hts : t ≤ s) :
    ‖inclusion hts u‖ ≤ ‖inclusion hr u‖ ^ (1 - θ) * ‖u‖ ^ θ := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθ0'
  · have htr : t = r := by linarith
    subst htr; simp
  rcases eq_or_lt_of_le hθ1 with rfl | hθ1'
  · have hts_eq : t = s := by linarith
    subst hts_eq; simp
  have hpq : (1 - θ)⁻¹.HolderConjugate θ⁻¹ :=
    Real.holderConjugate_iff.2 ⟨one_lt_inv_iff₀.2 ⟨by linarith, by linarith⟩, by
      rw [inv_inv, inv_inv]; ring⟩
  let w (q : ℝ) (ξ : Fin n → ℤ) : ℝ := (1 + waveNormSq ξ) ^ q * ‖u.coeff ξ‖ ^ 2
  have hw_nn (q : ℝ) (ξ : Fin n → ℤ) : 0 ≤ w q ξ :=
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (one_le_one_add_waveNormSq ξ)) q)
      (sq_nonneg _)
  have hf_pow (ξ : Fin n → ℤ) : (w r ξ ^ (1 - θ)) ^ (1 - θ)⁻¹ = w r ξ := by
    rw [← Real.rpow_mul (hw_nn r ξ), mul_inv_cancel₀ (by linarith), Real.rpow_one]
  have hg_pow (ξ : Fin n → ℤ) : (w s ξ ^ θ) ^ θ⁻¹ = w s ξ := by
    rw [← Real.rpow_mul (hw_nn s ξ), mul_inv_cancel₀ hθ0'.ne', Real.rpow_one]
  have hfg (ξ : Fin n → ℤ) : w r ξ ^ (1 - θ) * w s ξ ^ θ = w t ξ := by
    have hF : 0 < 1 + waveNormSq ξ := zero_lt_one.trans_le (one_le_one_add_waveNormSq ξ)
    have hC : 0 ≤ ‖u.coeff ξ‖ ^ 2 := sq_nonneg _
    have hc : (‖u.coeff ξ‖ ^ 2) ^ (1 - θ) * (‖u.coeff ξ‖ ^ 2) ^ θ = ‖u.coeff ξ‖ ^ 2 := by
      rcases eq_or_lt_of_le hC with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
      · rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
    dsimp only [w]
    rw [Real.mul_rpow (Real.rpow_nonneg hF.le r) hC,
      Real.mul_rpow (Real.rpow_nonneg hF.le s) hC,
      ← Real.rpow_mul hF.le, ← Real.rpow_mul hF.le]
    calc
      _ = ((‖u.coeff ξ‖ ^ 2) ^ (1 - θ) * (‖u.coeff ξ‖ ^ 2) ^ θ) *
          ((1 + waveNormSq ξ) ^ (r * (1 - θ)) * (1 + waveNormSq ξ) ^ (s * θ)) := by ring
      _ = ‖u.coeff ξ‖ ^ 2 * (1 + waveNormSq ξ) ^ t := by
            rw [hc, ← Real.rpow_add hF, ht]; congr 2; ring
      _ = (1 + waveNormSq ξ) ^ t * ‖u.coeff ξ‖ ^ 2 := by ring
  have hsum_r : HasSum (fun ξ ↦ (w r ξ ^ (1 - θ)) ^ (1 - θ)⁻¹) (‖inclusion hr u‖ ^ 2) := by
    simpa only [hf_pow, w, inclusion_coeff] using hasSum_norm_sq (inclusion hr u)
  have hsum_s : HasSum (fun ξ ↦ (w s ξ ^ θ) ^ θ⁻¹) (‖u‖ ^ 2) := by
    simpa only [hg_pow, w] using hasSum_norm_sq u
  have hsum_t : HasSum (fun ξ ↦ w r ξ ^ (1 - θ) * w s ξ ^ θ) (‖inclusion hts u‖ ^ 2) := by
    simpa only [hfg, w, inclusion_coeff] using hasSum_norm_sq (inclusion hts u)
  have hholder := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hpq
    (fun ξ ↦ Real.rpow_nonneg (hw_nn r ξ) _) (fun ξ ↦ Real.rpow_nonneg (hw_nn s ξ) _)
    hsum_r.summable hsum_s.summable
  rw [hsum_t.tsum_eq, hsum_r.tsum_eq, hsum_s.tsum_eq, one_div, inv_inv, one_div, inv_inv]
    at hholder
  have hsq : ‖inclusion hts u‖ ^ 2 ≤ (‖inclusion hr u‖ ^ (1 - θ) * ‖u‖ ^ θ) ^ 2 := by
    refine hholder.trans_eq ?_
    rw [mul_pow, ← Real.rpow_two ‖inclusion hr u‖, ← Real.rpow_two ‖u‖,
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_two (‖inclusion hr u‖ ^ (1 - θ)), ← Real.rpow_two (‖u‖ ^ θ),
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
    simp [mul_comm]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- Vector Sobolev log-convex interpolation inequality on `ToroidalVec n s`. -/
theorem vecNorm_interpolation {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ht : t = (1 - θ) * r + θ * s) (v : ToroidalVec n s) (hr : r ≤ s) (hts : t ≤ s) :
    ‖vecInclusion hts v‖ ≤ ‖vecInclusion hr v‖ ^ (1 - θ) * ‖v‖ ^ θ := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθ0'
  · have htr : t = r := by linarith
    subst htr; simp
  rcases eq_or_lt_of_le hθ1 with rfl | hθ1'
  · have hts_eq : t = s := by linarith
    subst hts_eq; simp
  have hpq : (1 - θ)⁻¹.HolderConjugate θ⁻¹ :=
    Real.holderConjugate_iff.2 ⟨one_lt_inv_iff₀.2 ⟨by linarith, by linarith⟩, by
      rw [inv_inv, inv_inv]; ring⟩
  let a (j : Fin n) : ℝ := (‖inclusion hr (v j)‖ ^ 2) ^ (1 - θ)
  let b (j : Fin n) : ℝ := (‖v j‖ ^ 2) ^ θ
  have hcoord (j : Fin n) : ‖inclusion hts (v j)‖ ^ 2 ≤ a j * b j := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_interpolation hθ0 hθ1 ht (v j) hr hts) 2
    refine h1.trans_eq ?_
    dsimp only [a, b]
    rw [mul_pow]
    congr 1 <;> rw [← Real.rpow_two, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_mul (norm_nonneg _), mul_comm]
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) (f := a) (g := b) hpq
    (fun j _ ↦ Real.rpow_nonneg (sq_nonneg _) _) (fun j _ ↦ Real.rpow_nonneg (sq_nonneg _) _)
  have ha_pow (j : Fin n) : a j ^ (1 - θ)⁻¹ = ‖inclusion hr (v j)‖ ^ 2 := by
    rw [← Real.rpow_mul (sq_nonneg _), mul_inv_cancel₀ (by linarith), Real.rpow_one]
  have hb_pow (j : Fin n) : b j ^ θ⁻¹ = ‖v j‖ ^ 2 := by
    rw [← Real.rpow_mul (sq_nonneg _), mul_inv_cancel₀ hθ0'.ne', Real.rpow_one]
  have hsq : ‖vecInclusion hts v‖ ^ 2 ≤ (‖vecInclusion hr v‖ ^ (1 - θ) * ‖v‖ ^ θ) ^ 2 := by
    calc
      ‖vecInclusion hts v‖ ^ 2 = ∑ j : Fin n, ‖inclusion hts (v j)‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]; simp
      _ ≤ ∑ j : Fin n, a j * b j := Finset.sum_le_sum fun j _ ↦ hcoord j
      _ ≤ (∑ j : Fin n, a j ^ (1 - θ)⁻¹) ^ (1 / (1 - θ)⁻¹) *
            (∑ j : Fin n, b j ^ θ⁻¹) ^ (1 / θ⁻¹) := hholder
      _ = (‖vecInclusion hr v‖ ^ 2) ^ (1 - θ) * (‖v‖ ^ 2) ^ θ := by
            simp_rw [ha_pow, hb_pow, one_div, inv_inv]
            rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
            simp
      _ = (‖vecInclusion hr v‖ ^ (1 - θ) * ‖v‖ ^ θ) ^ 2 := by
            rw [mul_pow, ← Real.rpow_two ‖vecInclusion hr v‖, ← Real.rpow_two ‖v‖,
              ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
              ← Real.rpow_two (‖vecInclusion hr v‖ ^ (1 - θ)), ← Real.rpow_two (‖v‖ ^ θ),
              ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
            simp [mul_comm]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

end InclusionsAndInterpolation

end UnitAddTorus
