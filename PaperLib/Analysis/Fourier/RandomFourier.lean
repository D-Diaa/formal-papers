/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Bochner.CharFun.Bochner
public import TauCeti.Analysis.Bochner.Gaussian.Basic

import Mathlib.Probability.Independence.Integration
import PaperLib.Analysis.PositiveDefinite.Aronszajn

/-!
# Random Fourier Features, Centered Kernel Maps, and Gaussian Spectral Measures

This module develops centered Hilbert feature maps and Rahimi–Recht trigonometric random Fourier
feature approximations on real inner-product spaces, together with Bochner spectral representations
and Gaussian RBF kernel unbiasedness. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `InnerProductSpace.basepointCenteredFeature`: orthogonal projection of a Hilbert-space feature
  map `φ : X → H` against a normalized basepoint feature `φ x₀` (`‖φ x₀‖ = 1`).
* `ProbabilityTheory.randomFourierFeature`: normalized `K * 2`-dimensional Euclidean sine/cosine
  feature map `V → EuclideanSpace ℝ (Fin (K * 2))` on a real inner-product space `V`.
* `MeasureTheory.bochnerSpectralMeasure`: unique Borel probability measure representing a
  continuous normalized difference-positive-definite real kernel `k : V → ℝ` via Bochner's
  theorem.
* `ProbabilityTheory.gaussianSpectralMeasure`: scaled Gaussian spectral probability measure
  obtained by pushing forward `stdGaussian V` along `q ↦ √(2 * γ) • q`.

## Main results

* `InnerProductSpace.inner_basepointCenteredFeature_eq`, `Matrix.PosSemidef.sub_mul_of_diag_eq_one`,
  `Matrix.PosSemidef.shift_sub_mul`: exact inner-product identity and positive semidefiniteness of
  the centered remainder kernels `k x y - k x x₀ * k y x₀` and `k (x - y) - k x * k y`.
* `Matrix.PosSemidef.sub_neg_eq`, `Matrix.PosSemidef.isPositiveDefiniteSub_ofReal`: symmetry and
  complex positive-definiteness bridge for real shift-invariant positive-semidefinite kernels.
* `ProbabilityTheory.inner_randomFourierFeature_eq`,
  `ProbabilityTheory.inner_randomFourierFeature_self_eq`,
  `ProbabilityTheory.norm_randomFourierFeature`,
  `ProbabilityTheory.abs_inner_randomFourierFeature_le`,
  `ProbabilityTheory.posSemidef_inner_randomFourierFeature`: deterministic cosine difference-sum
  identities, unit-sphere normalization for `0 < K`, Cauchy–Schwarz bound, and positive
  semidefiniteness for trigonometric random Fourier features.
* `MeasureTheory.integral_cos_inner_eq_re_charFun`,
  `MeasureTheory.integral_sin_inner_eq_im_charFun`,
  `MeasureTheory.charFun_bochnerSpectralMeasure`: real-part and imaginary-part characteristic
  function identities and Bochner spectral representation.
* `ProbabilityTheory.integral_inner_randomFourierFeature_eq`,
  `ProbabilityTheory.integral_inner_randomFourierFeature_indep_eq`: exact unbiasedness for
  shift-invariant kernels and independent cross-feature product kernels.
* `ProbabilityTheory.charFun_gaussianSpectralMeasure`,
  `ProbabilityTheory.integral_inner_randomFourierFeature_gaussian`,
  `ProbabilityTheory.exists_product_randomFourierFeature_gaussian`,
  `ProbabilityTheory.exp_neg_two_ne_exp_neg_half`: Gaussian spectral characteristic function
  `exp (-γ * ‖v‖ ^ 2)`, RBF random Fourier feature unbiasedness, canonical product-space
  realization, and bandwidth parameter sharpness at `γ = 2`.

## Implementation notes

* At `K = 0`, `ProbabilityTheory.randomFourierFeature` uses Mathlib's totalized division `1 / 0 = 0`
  and evaluates to `0`.
* `PaperLib.Analysis.PositiveDefinite.Aronszajn` is imported privately since it is needed only
  for the Moore–Aronszajn feature realization inside positive-semidefiniteness proofs.

## References

* S. Bochner, *Harmonic Analysis and the Theory of Probability*, University of California Press,
  1955 (`doi:10.1525/9780520345294`).
* A. Rahimi and B. Recht, *Random Features for Large-Scale Kernel Machines*, Advances in Neural
  Information Processing Systems **20** (2007), 1177–1184.
* F. Liu, X. Huang, Y. Chen, and J. A. K. Suykens, *Random Features for Kernel Approximation: A
  Survey on Algorithms, Theory, and Beyond*, IEEE Trans. Pattern Anal. Mach. Intell. **44** (2022),
  7128–7148 (`doi:10.1109/tpami.2021.3097011`).
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., Chapman and Hall/CRC, 2016
  (`doi:10.1201/b19172`).
* W. Rudin, *Fourier Analysis on Groups*, Wiley, 1990 (`doi:10.1002/9781118165621`).

## Tags

random Fourier features, Bochner theorem, positive semidefinite kernel, Gaussian spectral measure
-/

public section

open Complex Filter Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix NNReal
  Topology

/-! ### 1. Centered Hilbert Feature Maps -/

namespace InnerProductSpace

section BasepointCenteredFeature

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma inner_self_eq_one_of_norm_eq_one {v : H} (hv : ‖v‖ = 1) : ⟪v, v⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, hv, one_pow]

/-- Basepoint-centered Hilbert feature map `x ↦ φ x - ⟪φ x, φ x₀⟫_ℝ • φ x₀` given by
subtracting the orthogonal projection of `φ x` onto the basepoint feature vector `φ x₀`. -/
@[expose]
def basepointCenteredFeature (φ : X → H) (x₀ x : X) : H :=
  φ x - ⟪φ x, φ x₀⟫_ℝ • φ x₀

/-- Unfolding equation for `InnerProductSpace.basepointCenteredFeature`. -/
lemma basepointCenteredFeature_def (φ : X → H) (x₀ : X) :
    basepointCenteredFeature φ x₀ = fun x ↦ φ x - ⟪φ x, φ x₀⟫_ℝ • φ x₀ :=
  rfl

/-- Evaluation formula for `InnerProductSpace.basepointCenteredFeature`. -/
@[simp, grind =]
lemma basepointCenteredFeature_apply (φ : X → H) (x₀ x : X) :
    basepointCenteredFeature φ x₀ x = φ x - ⟪φ x, φ x₀⟫_ℝ • φ x₀ :=
  rfl

/-- At the basepoint `x₀`, if `‖φ x₀‖ = 1` then
`InnerProductSpace.basepointCenteredFeature φ x₀ x₀ = 0`. -/
lemma basepointCenteredFeature_basepoint {φ : X → H} {x₀ : X} (h0 : ‖φ x₀‖ = 1) :
    basepointCenteredFeature φ x₀ x₀ = 0 := by
  rw [basepointCenteredFeature_apply, inner_self_eq_one_of_norm_eq_one h0, one_smul, sub_self]

/-- **Basepoint-centered feature inner-product identity**: when `‖φ x₀‖ = 1`, the inner product
of basepoint-centered features equals `⟪φ x, φ y⟫_ℝ - ⟪φ x, φ x₀⟫_ℝ * ⟪φ y, φ x₀⟫_ℝ`. -/
theorem inner_basepointCenteredFeature_eq {φ : X → H} {x₀ : X} (h0 : ‖φ x₀‖ = 1) (x y : X) :
    ⟪basepointCenteredFeature φ x₀ x, basepointCenteredFeature φ x₀ y⟫_ℝ =
      ⟪φ x, φ y⟫_ℝ - ⟪φ x, φ x₀⟫_ℝ * ⟪φ y, φ x₀⟫_ℝ := by
  have hnorm := inner_self_eq_one_of_norm_eq_one h0
  simp only [basepointCenteredFeature_apply, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, hnorm, mul_one]
  rw [real_inner_comm (φ x₀) (φ y)]
  ring

end BasepointCenteredFeature

end InnerProductSpace

namespace Matrix

section CenteredPosSemidef

/-- For any positive-semidefinite real kernel `k : X → X → ℝ` normalized by `k x₀ x₀ = 1` at a
basepoint `x₀ : X`, the centered remainder kernel `(x, y) ↦ k x y - k x x₀ * k y x₀` is positive
semidefinite. -/
theorem PosSemidef.sub_mul_of_diag_eq_one {X : Type*} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) {x₀ : X} (h0 : k x₀ x₀ = 1) :
    Matrix.PosSemidef (fun x y : X ↦ k x y - k x x₀ * k y x₀) := by
  have h1 := (TauCeti.posSemidef_feature_rkhs_tfae k).out 1 2
  obtain ⟨E, _, _, _, φ, hφ⟩ := h1.mp hk
  have hnorm : ‖φ x₀‖ = 1 := by
    have hsq : ‖φ x₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hφ, h0]
    nlinarith [norm_nonneg (φ x₀)]
  refine TauCeti.posSemidef_of_inner_eq
    (E₀ := E) (Φ₀ := InnerProductSpace.basepointCenteredFeature φ x₀) fun x y ↦ ?_
  rw [InnerProductSpace.inner_basepointCenteredFeature_eq hnorm x y, hφ x y, hφ x x₀, hφ y x₀]

/-- For any real shift-invariant kernel `k : E → ℝ` on an additive commutative group `E` with
`k 0 = 1` and `(x, y) ↦ k (x - y)` positive semidefinite, `(x, y) ↦ k (x - y) - k x * k y` is
positive semidefinite. -/
theorem PosSemidef.shift_sub_mul {E : Type*} [AddCommGroup E] {k : E → ℝ}
    (hk : Matrix.PosSemidef (fun x y : E ↦ k (x - y))) (h0 : k 0 = 1) :
    Matrix.PosSemidef (fun x y : E ↦ k (x - y) - k x * k y) := by
  have h := hk.sub_mul_of_diag_eq_one (x₀ := (0 : E)) (by simpa using h0)
  simpa only [sub_zero] using h

/-- Symmetry `k (-v) = k v` of any real shift-invariant positive-semidefinite kernel on an additive
commutative group. -/
theorem PosSemidef.sub_neg_eq {V : Type*} [AddCommGroup V] {k : V → ℝ}
    (hk : Matrix.PosSemidef (fun x y : V ↦ k (x - y))) (v : V) :
    k (-v) = k v := by
  have h := hk.isHermitian.apply (0 : V) v
  simp only [star_trivial, sub_zero, zero_sub] at h
  exact h.symm

/-- Bridge from `Matrix.PosSemidef (fun x y : V ↦ k (x - y))` on a real kernel `k : V → ℝ` to
`TauCeti.IsPositiveDefiniteSub (fun v ↦ (k v : ℂ))`. -/
theorem PosSemidef.isPositiveDefiniteSub_ofReal {V : Type*} [AddCommGroup V] {k : V → ℝ}
    (hk : Matrix.PosSemidef (fun x y : V ↦ k (x - y))) :
    TauCeti.IsPositiveDefiniteSub (fun v : V ↦ (k v : ℂ)) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_posSemidef]
  refine TauCeti.posSemidef_iff_finite_sum.mpr ⟨fun a b ↦ ?_, fun {ι : Type} _ v c ↦ ?_⟩
  · simp [RCLike.star_def, show k (b - a) = k (a - b) by rw [← neg_sub a b, hk.sub_neg_eq]]
  · have ha := (TauCeti.posSemidef_iff_finite_sum.mp hk).2 v (fun i ↦ (c i).re)
    have hb := (TauCeti.posSemidef_iff_finite_sum.mp hk).2 v (fun i ↦ (c i).im)
    simp only [star_trivial] at ha hb
    have hcross : ∑ i : ι, ∑ j : ι, (c i).re * k (v i - v j) * (c j).im =
        ∑ i : ι, ∑ j : ι, (c i).im * k (v i - v j) * (c j).re := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show k (v i - v j) = k (v j - v i) by rw [← neg_sub (v j) (v i), hk.sub_neg_eq]]
      ring
    have hterm_eq (i j : ι) : star (c i) * (k (v i - v j) : ℂ) * c j =
        (((c i).re * k (v i - v j) * (c j).re +
          (c i).im * k (v i - v j) * (c j).im : ℝ) : ℂ) +
        (((c i).re * k (v i - v j) * (c j).im -
          (c i).im * k (v i - v j) * (c j).re : ℝ) : ℂ) * Complex.I := by
      simp only [Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        RCLike.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, mul_one]
      constructor <;> ring
    have heq : (∑ i : ι, ∑ j : ι, star (c i) * (k (v i - v j) : ℂ) * c j) =
        (((∑ i : ι, ∑ j : ι, (c i).re * k (v i - v j) * (c j).re) +
          (∑ i : ι, ∑ j : ι, (c i).im * k (v i - v j) * (c j).im) : ℝ) : ℂ) := by
      simp only [hterm_eq, Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum]
      have him : ∑ i : ι, ∑ j : ι, ((c i).re * k (v i - v j) * (c j).im -
          (c i).im * k (v i - v j) * (c j).re) = 0 := by
        simp only [Finset.sum_sub_distrib]
        linarith [hcross]
      rw [him, Complex.ofReal_zero, zero_mul, add_zero]
    rw [heq, Complex.nonneg_iff]
    simp only [Complex.ofReal_re]
    exact ⟨by linarith, rfl⟩

end CenteredPosSemidef

end Matrix

/-! ### 2. Trigonometric Random Fourier Maps -/

namespace ProbabilityTheory

section TrigonometricRFF

variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Normalized `K * 2`-dimensional Rahimi–Recht trigonometric random Fourier feature map on a real
inner-product space `V`, sending frequency tuple `ω : Fin K → V` and point `x : V` to the vector
in `EuclideanSpace ℝ (Fin (K * 2))` with coordinate pairs
`(√(1 / K) * sin ⟪ω j, x⟫_ℝ, √(1 / K) * cos ⟪ω j, x⟫_ℝ)`. -/
@[expose]
noncomputable def randomFourierFeature {K : ℕ} (ω : Fin K → V) (x : V) :
    EuclideanSpace ℝ (Fin (K * 2)) :=
  WithLp.toLp 2 fun r : Fin (K * 2) ↦
    let jb := (finProdFinEquiv (m := K) (n := 2)).symm r
    if jb.2 = 0 then
      Real.sqrt (1 / (K : ℝ)) * Real.sin ⟪ω jb.1, x⟫_ℝ
    else
      Real.sqrt (1 / (K : ℝ)) * Real.cos ⟪ω jb.1, x⟫_ℝ

/-- Unfolding equation for `ProbabilityTheory.randomFourierFeature`. -/
lemma randomFourierFeature_def {K : ℕ} (ω : Fin K → V) (x : V) :
    randomFourierFeature ω x =
      WithLp.toLp 2 fun r : Fin (K * 2) ↦
        let jb := (finProdFinEquiv (m := K) (n := 2)).symm r
        if jb.2 = 0 then
          Real.sqrt (1 / (K : ℝ)) * Real.sin ⟪ω jb.1, x⟫_ℝ
        else
          Real.sqrt (1 / (K : ℝ)) * Real.cos ⟪ω jb.1, x⟫_ℝ :=
  rfl

/-- Evaluation of `ProbabilityTheory.randomFourierFeature` on the sine coordinate `(j, 0)`. -/
@[simp]
lemma randomFourierFeature_apply_zero {K : ℕ} (ω : Fin K → V) (x : V) (j : Fin K) :
    randomFourierFeature ω x (finProdFinEquiv (j, 0)) =
      Real.sqrt (1 / (K : ℝ)) * Real.sin ⟪ω j, x⟫_ℝ := by
  dsimp only [randomFourierFeature_def]
  rw [Equiv.symm_apply_apply]
  rfl

/-- Evaluation of `ProbabilityTheory.randomFourierFeature` on the cosine coordinate `(j, 1)`. -/
@[simp]
lemma randomFourierFeature_apply_one {K : ℕ} (ω : Fin K → V) (x : V) (j : Fin K) :
    randomFourierFeature ω x (finProdFinEquiv (j, 1)) =
      Real.sqrt (1 / (K : ℝ)) * Real.cos ⟪ω j, x⟫_ℝ := by
  dsimp only [randomFourierFeature_def]
  rw [Equiv.symm_apply_apply]
  simp

/-- Exact inner-product expansion for two trigonometric random Fourier feature vectors across
independent or distinct frequency tuples `ω₁, ω₂ : Fin K → V`. -/
theorem inner_randomFourierFeature_eq {K : ℕ} (ω₁ ω₂ : Fin K → V) (x₁ x₂ : V) :
    ⟪randomFourierFeature ω₁ x₁, randomFourierFeature ω₂ x₂⟫_ℝ =
      (K : ℝ)⁻¹ * ∑ j : Fin K,
        (Real.sin ⟪ω₁ j, x₁⟫_ℝ * Real.sin ⟪ω₂ j, x₂⟫_ℝ +
          Real.cos ⟪ω₁ j, x₁⟫_ℝ * Real.cos ⟪ω₂ j, x₂⟫_ℝ) := by
  rw [PiLp.inner_apply, ← Equiv.sum_comp (finProdFinEquiv (m := K) (n := 2)),
    Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, randomFourierFeature_apply_zero,
    randomFourierFeature_apply_one]
  have hsq : Real.sqrt (1 / (K : ℝ)) * Real.sqrt (1 / (K : ℝ)) = (K : ℝ)⁻¹ := by
    rw [Real.mul_self_sqrt (by positivity), one_div]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc (Real.sqrt (1 / (K : ℝ)) * Real.sin ⟪ω₂ j, x₂⟫_ℝ) *
          (Real.sqrt (1 / (K : ℝ)) * Real.sin ⟪ω₁ j, x₁⟫_ℝ) +
        (Real.sqrt (1 / (K : ℝ)) * Real.cos ⟪ω₂ j, x₂⟫_ℝ) *
          (Real.sqrt (1 / (K : ℝ)) * Real.cos ⟪ω₁ j, x₁⟫_ℝ)
      = (Real.sqrt (1 / (K : ℝ)) * Real.sqrt (1 / (K : ℝ))) *
          (Real.sin ⟪ω₁ j, x₁⟫_ℝ * Real.sin ⟪ω₂ j, x₂⟫_ℝ +
            Real.cos ⟪ω₁ j, x₁⟫_ℝ * Real.cos ⟪ω₂ j, x₂⟫_ℝ) := by ring
    _ = (K : ℝ)⁻¹ * (Real.sin ⟪ω₁ j, x₁⟫_ℝ * Real.sin ⟪ω₂ j, x₂⟫_ℝ +
          Real.cos ⟪ω₁ j, x₁⟫_ℝ * Real.cos ⟪ω₂ j, x₂⟫_ℝ) := by rw [hsq]

/-- Exact cosine shift-difference formula for
`⟪randomFourierFeature ω x, randomFourierFeature ω x'⟫_ℝ`. -/
theorem inner_randomFourierFeature_self_eq {K : ℕ} (ω : Fin K → V) (x x' : V) :
    ⟪randomFourierFeature ω x, randomFourierFeature ω x'⟫_ℝ =
      (K : ℝ)⁻¹ * ∑ j : Fin K, Real.cos ⟪ω j, x - x'⟫_ℝ := by
  rw [inner_randomFourierFeature_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_sub_right, Real.cos_sub]
  ring

/-- For `0 < K`, every trigonometric random Fourier feature vector has squared norm `1`. -/
theorem norm_sq_randomFourierFeature {K : ℕ} (hK : 0 < K) (ω : Fin K → V) (x : V) :
    ‖randomFourierFeature ω x‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_randomFourierFeature_self_eq]
  simp only [sub_self, inner_zero_right, Real.cos_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hK.ne')

/-- For `0 < K`, every trigonometric random Fourier feature vector has Euclidean norm `1`. -/
@[simp]
theorem norm_randomFourierFeature {K : ℕ} (hK : 0 < K) (ω : Fin K → V) (x : V) :
    ‖randomFourierFeature ω x‖ = 1 := by
  have hsq := norm_sq_randomFourierFeature hK ω x
  nlinarith [norm_nonneg (randomFourierFeature ω x)]

/-- For every `K : ℕ`, `ω : Fin K → V`, and `x, x' : V`, the random Fourier feature inner product
satisfies `|⟪randomFourierFeature ω x, randomFourierFeature ω x'⟫_ℝ| ≤ 1`. -/
theorem abs_inner_randomFourierFeature_le {K : ℕ} (ω : Fin K → V) (x x' : V) :
    |⟪randomFourierFeature ω x, randomFourierFeature ω x'⟫_ℝ| ≤ 1 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [inner_randomFourierFeature_self_eq]
    simp
  · calc |⟪randomFourierFeature ω x, randomFourierFeature ω x'⟫_ℝ|
        ≤ ‖randomFourierFeature ω x‖ * ‖randomFourierFeature ω x'‖ :=
          abs_real_inner_le_norm _ _
      _ = 1 * 1 := by rw [norm_randomFourierFeature hK, norm_randomFourierFeature hK]
      _ = 1 := one_mul 1

/-- For every `K : ℕ` and frequency tuple `ω : Fin K → V`, the induced feature kernel
`(x, x') ↦ ⟪randomFourierFeature ω x, randomFourierFeature ω x'⟫_ℝ` is positive semidefinite. -/
theorem posSemidef_inner_randomFourierFeature {K : ℕ} (ω : Fin K → V) :
    Matrix.PosSemidef (fun x x' : V ↦ ⟪randomFourierFeature ω x, randomFourierFeature ω x'⟫_ℝ) :=
  TauCeti.posSemidef_of_inner_eq fun _ _ ↦ rfl

end TrigonometricRFF

end ProbabilityTheory

/-! ### 3. Bochner Spectral Measures and Random Fourier Unbiasedness -/

namespace MeasureTheory

section BochnerRFF

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private lemma integrable_exp_inner_mul_I (μ : Measure V) [IsFiniteMeasure μ] (v : V) :
    Integrable (fun ω : V ↦ Complex.exp (⟪ω, v⟫_ℝ * Complex.I)) μ := by
  refine Integrable.of_bound (by fun_prop) 1 (ae_of_all μ fun ω ↦ ?_)
  have hmul : (⟪ω, v⟫_ℝ : ℂ) * Complex.I = ((⟪ω, v⟫_ℝ : ℝ) : ℂ) * Complex.I := rfl
  rw [hmul, Complex.norm_exp_ofReal_mul_I]

/-- For any finite Borel measure `μ` on a finite-dimensional real inner-product space `V`, the
cosine integral `∫ ω, cos ⟪ω, v⟫_ℝ ∂μ` equals `(charFun μ v).re`. -/
theorem integral_cos_inner_eq_re_charFun (μ : Measure V) [IsFiniteMeasure μ] (v : V) :
    ∫ ω, Real.cos ⟪ω, v⟫_ℝ ∂μ = (charFun μ v).re := by
  rw [charFun_apply]
  have hre := integral_re (integrable_exp_inner_mul_I μ v)
  simp only [RCLike.re_to_complex] at hre
  rw [← hre]
  refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
  dsimp only
  rw [Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- For any finite Borel measure `μ` on a finite-dimensional real inner-product space `V`, the
sine integral `∫ ω, sin ⟪ω, v⟫_ℝ ∂μ` equals `(charFun μ v).im`. -/
theorem integral_sin_inner_eq_im_charFun (μ : Measure V) [IsFiniteMeasure μ] (v : V) :
    ∫ ω, Real.sin ⟪ω, v⟫_ℝ ∂μ = (charFun μ v).im := by
  rw [charFun_apply]
  have him := integral_im (integrable_exp_inner_mul_I μ v)
  simp only [RCLike.im_to_complex] at him
  rw [← him]
  refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
  dsimp only
  rw [Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Canonical Bochner spectral probability measure on `V` associated with a continuous,
normalized, difference-positive-definite real kernel `k : V → ℝ`. -/
@[expose]
noncomputable def bochnerSpectralMeasure {k : V → ℝ} (hcont : Continuous k)
    (hpd : TauCeti.IsPositiveDefiniteSub (fun v ↦ (k v : ℂ))) (h0 : k 0 = 1) : Measure V :=
  (TauCeti.bochner_charFun_probabilityMeasure (V := V) (fun v ↦ (k v : ℂ))).mp
    ⟨Complex.continuous_ofReal.comp hcont, hpd, by simp [h0]⟩ |>.choose

/-- Unfolding equation for `MeasureTheory.bochnerSpectralMeasure`. -/
lemma bochnerSpectralMeasure_def {k : V → ℝ} (hcont : Continuous k)
    (hpd : TauCeti.IsPositiveDefiniteSub (fun v ↦ (k v : ℂ))) (h0 : k 0 = 1) :
    bochnerSpectralMeasure hcont hpd h0 =
      ((TauCeti.bochner_charFun_probabilityMeasure (V := V) (fun v ↦ (k v : ℂ))).mp
        ⟨Complex.continuous_ofReal.comp hcont, hpd, by simp [h0]⟩).choose :=
  rfl

/-- `MeasureTheory.bochnerSpectralMeasure` is a Borel probability measure on `V`. -/
instance instIsProbabilityMeasureBochnerSpectralMeasure {k : V → ℝ} (hcont : Continuous k)
    (hpd : TauCeti.IsPositiveDefiniteSub (fun v ↦ (k v : ℂ))) (h0 : k 0 = 1) :
    IsProbabilityMeasure (bochnerSpectralMeasure hcont hpd h0) :=
  ((TauCeti.bochner_charFun_probabilityMeasure (V := V) (fun v ↦ (k v : ℂ))).mp
    ⟨Complex.continuous_ofReal.comp hcont, hpd, by simp [h0]⟩).choose_spec.1.1

/-- Characteristic function identity
`charFun (bochnerSpectralMeasure hcont hpd h0) v = (k v : ℂ)`. -/
@[simp]
theorem charFun_bochnerSpectralMeasure {k : V → ℝ} (hcont : Continuous k)
    (hpd : TauCeti.IsPositiveDefiniteSub (fun v ↦ (k v : ℂ))) (h0 : k 0 = 1) (v : V) :
    charFun (bochnerSpectralMeasure hcont hpd h0) v = (k v : ℂ) := by
  have h := ((TauCeti.bochner_charFun_probabilityMeasure (V := V) (fun v ↦ (k v : ℂ))).mp
    ⟨Complex.continuous_ofReal.comp hcont, hpd, by simp [h0]⟩).choose_spec.1.2
  exact congrFun h v

/-- Cosine expectation identity
`∫ ω, cos ⟪ω, v⟫_ℝ ∂(bochnerSpectralMeasure hcont hpd h0) = k v`. -/
@[simp]
theorem integral_cos_bochnerSpectralMeasure {k : V → ℝ} (hcont : Continuous k)
    (hpd : TauCeti.IsPositiveDefiniteSub (fun v ↦ (k v : ℂ))) (h0 : k 0 = 1) (v : V) :
    ∫ ω, Real.cos ⟪ω, v⟫_ℝ ∂(bochnerSpectralMeasure hcont hpd h0) = k v := by
  rw [integral_cos_inner_eq_re_charFun, charFun_bochnerSpectralMeasure, Complex.ofReal_re]

/-- Sine expectation identity
`∫ ω, sin ⟪ω, v⟫_ℝ ∂(bochnerSpectralMeasure hcont hpd h0) = 0`. -/
@[simp]
theorem integral_sin_bochnerSpectralMeasure {k : V → ℝ} (hcont : Continuous k)
    (hpd : TauCeti.IsPositiveDefiniteSub (fun v ↦ (k v : ℂ))) (h0 : k 0 = 1) (v : V) :
    ∫ ω, Real.sin ⟪ω, v⟫_ℝ ∂(bochnerSpectralMeasure hcont hpd h0) = 0 := by
  rw [integral_sin_inner_eq_im_charFun, charFun_bochnerSpectralMeasure, Complex.ofReal_im]

end BochnerRFF

end MeasureTheory

namespace ProbabilityTheory

section UnbiasedRFF

variable {Ω V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Ω] {P : Measure Ω}

omit [FiniteDimensional ℝ V] in
private lemma integrable_trig_inner_of_hasLaw [IsProbabilityMeasure P] {X : Ω → V}
    {μ : Measure V} (hX : HasLaw X μ P) {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_bd : ∀ t, |g t| ≤ 1) (x : V) :
    Integrable (fun θ ↦ g ⟪X θ, x⟫_ℝ) P := by
  have hcont : Continuous (fun u : V ↦ g ⟪u, x⟫_ℝ) := by fun_prop
  exact Integrable.of_bound
    (hcont.aemeasurable.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable 1
    (ae_of_all P fun θ ↦ by simpa [Real.norm_eq_abs] using hg_bd ⟪X θ, x⟫_ℝ)

omit [FiniteDimensional ℝ V] in
private lemma integrable_mul_of_abs_le_one [IsFiniteMeasure P] {f₁ f₂ : Ω → ℝ}
    (hf₁ : Integrable f₁ P) (hf₂ : Integrable f₂ P)
    (hb₁ : ∀ θ, |f₁ θ| ≤ 1) (hb₂ : ∀ θ, |f₂ θ| ≤ 1) :
    Integrable (fun θ ↦ f₁ θ * f₂ θ) P :=
  Integrable.of_bound (hf₁.aestronglyMeasurable.mul hf₂.aestronglyMeasurable) 1
    (ae_of_all P fun θ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hb₁ θ) (hb₂ θ) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))

private lemma integral_cos_inner_of_hasLaw [IsProbabilityMeasure P] {X : Ω → V} {μ : Measure V}
    (hX : HasLaw X μ P) {k : V → ℝ} (hchar : ∀ v, charFun μ v = (k v : ℂ)) (x : V) :
    ∫ θ, Real.cos ⟪X θ, x⟫_ℝ ∂P = k x := by
  have hμ : IsProbabilityMeasure μ := hX.isProbabilityMeasure_iff.mp ‹_›
  have hcont : Continuous (fun u : V ↦ Real.cos ⟪u, x⟫_ℝ) := by fun_prop
  have hmap := integral_map hX.aemeasurable hcont.aemeasurable.aestronglyMeasurable
  rw [hX.map_eq] at hmap
  rw [← hmap, MeasureTheory.integral_cos_inner_eq_re_charFun, hchar, Complex.ofReal_re]

private lemma integral_sin_inner_of_hasLaw [IsProbabilityMeasure P] {X : Ω → V} {μ : Measure V}
    (hX : HasLaw X μ P) {k : V → ℝ} (hchar : ∀ v, charFun μ v = (k v : ℂ)) (x : V) :
    ∫ θ, Real.sin ⟪X θ, x⟫_ℝ ∂P = 0 := by
  have hμ : IsProbabilityMeasure μ := hX.isProbabilityMeasure_iff.mp ‹_›
  have hcont : Continuous (fun u : V ↦ Real.sin ⟪u, x⟫_ℝ) := by fun_prop
  have hmap := integral_map hX.aemeasurable hcont.aemeasurable.aestronglyMeasurable
  rw [hX.map_eq] at hmap
  rw [← hmap, MeasureTheory.integral_sin_inner_eq_im_charFun, hchar, Complex.ofReal_im]

/-- **Unbiasedness of trigonometric random Fourier features**: for `0 < K`, if each frequency
coordinate `ω j : Ω → V` has marginal law `μ` under probability measure `P` with real-valued
characteristic function `charFun μ v = (k v : ℂ)`, then the random Fourier feature inner product
has expectation `k (x - x')`. -/
theorem integral_inner_randomFourierFeature_eq [IsProbabilityMeasure P] {K : ℕ} (hK : 0 < K)
    {ω : Fin K → Ω → V} {μ : Measure V} (hω : ∀ j, HasLaw (ω j) μ P) {k : V → ℝ}
    (hchar : ∀ v, charFun μ v = (k v : ℂ)) (x x' : V) :
    ∫ θ, ⟪randomFourierFeature (fun j ↦ ω j θ) x,
        randomFourierFeature (fun j ↦ ω j θ) x'⟫_ℝ ∂P =
      k (x - x') := by
  simp_rw [inner_randomFourierFeature_self_eq]
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin K)),
      Integrable (fun θ ↦ Real.cos ⟪ω j θ, x - x'⟫_ℝ) P := fun j _ ↦
    integrable_trig_inner_of_hasLaw (hω j) Real.continuous_cos Real.abs_cos_le_one (x - x')
  rw [integral_const_mul, integral_finsetSum Finset.univ hint]
  simp only [integral_cos_inner_of_hasLaw (hω _) hchar, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hK.ne'), one_mul]

/-- **Independent cross-feature expectation**: for `0 < K`, if for each `j : Fin K` the frequency
vectors `ω₁ j` and `ω₂ j` are independent (`IndepFun (ω₁ j) (ω₂ j) P`) with marginal laws `μ₁` and
`μ₂` satisfying `charFun μ₁ x₁ = (k₁ x₁ : ℂ)` and `charFun μ₂ x₂ = (k₂ x₂ : ℂ)`, then the cross
random Fourier feature inner product has expectation `k₁ x₁ * k₂ x₂`. -/
theorem integral_inner_randomFourierFeature_indep_eq [IsProbabilityMeasure P] {K : ℕ}
    (hK : 0 < K) {ω₁ ω₂ : Fin K → Ω → V} (hindep : ∀ j, IndepFun (ω₁ j) (ω₂ j) P)
    {μ₁ μ₂ : Measure V} (hω₁ : ∀ j, HasLaw (ω₁ j) μ₁ P) (hω₂ : ∀ j, HasLaw (ω₂ j) μ₂ P)
    {k₁ k₂ : V → ℝ} (hchar₁ : ∀ v, charFun μ₁ v = (k₁ v : ℂ))
    (hchar₂ : ∀ v, charFun μ₂ v = (k₂ v : ℂ)) (x₁ x₂ : V) :
    ∫ θ, ⟪randomFourierFeature (fun j ↦ ω₁ j θ) x₁,
        randomFourierFeature (fun j ↦ ω₂ j θ) x₂⟫_ℝ ∂P =
      k₁ x₁ * k₂ x₂ := by
  simp_rw [inner_randomFourierFeature_eq]
  have hsin₁_int : ∀ j, Integrable (fun θ ↦ Real.sin ⟪ω₁ j θ, x₁⟫_ℝ) P := fun j ↦
    integrable_trig_inner_of_hasLaw (hω₁ j) Real.continuous_sin Real.abs_sin_le_one x₁
  have hsin₂_int : ∀ j, Integrable (fun θ ↦ Real.sin ⟪ω₂ j θ, x₂⟫_ℝ) P := fun j ↦
    integrable_trig_inner_of_hasLaw (hω₂ j) Real.continuous_sin Real.abs_sin_le_one x₂
  have hcos₁_int : ∀ j, Integrable (fun θ ↦ Real.cos ⟪ω₁ j θ, x₁⟫_ℝ) P := fun j ↦
    integrable_trig_inner_of_hasLaw (hω₁ j) Real.continuous_cos Real.abs_cos_le_one x₁
  have hcos₂_int : ∀ j, Integrable (fun θ ↦ Real.cos ⟪ω₂ j θ, x₂⟫_ℝ) P := fun j ↦
    integrable_trig_inner_of_hasLaw (hω₂ j) Real.continuous_cos Real.abs_cos_le_one x₂
  have hs12 : ∀ j, Integrable (fun θ ↦ Real.sin ⟪ω₁ j θ, x₁⟫_ℝ * Real.sin ⟪ω₂ j θ, x₂⟫_ℝ) P :=
    fun j ↦ integrable_mul_of_abs_le_one (hsin₁_int j) (hsin₂_int j)
      (fun _ ↦ Real.abs_sin_le_one _) (fun _ ↦ Real.abs_sin_le_one _)
  have hc12 : ∀ j, Integrable (fun θ ↦ Real.cos ⟪ω₁ j θ, x₁⟫_ℝ * Real.cos ⟪ω₂ j θ, x₂⟫_ℝ) P :=
    fun j ↦ integrable_mul_of_abs_le_one (hcos₁_int j) (hcos₂_int j)
      (fun _ ↦ Real.abs_cos_le_one _) (fun _ ↦ Real.abs_cos_le_one _)
  have hterm_int : ∀ j ∈ (Finset.univ : Finset (Fin K)),
      Integrable (fun θ ↦ Real.sin ⟪ω₁ j θ, x₁⟫_ℝ * Real.sin ⟪ω₂ j θ, x₂⟫_ℝ +
        Real.cos ⟪ω₁ j θ, x₁⟫_ℝ * Real.cos ⟪ω₂ j θ, x₂⟫_ℝ) P :=
    fun j _ ↦ (hs12 j).add (hc12 j)
  rw [integral_const_mul, integral_finsetSum Finset.univ hterm_int]
  have hterm : ∀ j : Fin K,
      (∫ θ, Real.sin ⟪ω₁ j θ, x₁⟫_ℝ * Real.sin ⟪ω₂ j θ, x₂⟫_ℝ +
        Real.cos ⟪ω₁ j θ, x₁⟫_ℝ * Real.cos ⟪ω₂ j θ, x₂⟫_ℝ ∂P) = k₁ x₁ * k₂ x₂ := fun j ↦ by
    rw [integral_add (hs12 j) (hc12 j)]
    have hind_sin : IndepFun (fun θ ↦ Real.sin ⟪ω₁ j θ, x₁⟫_ℝ)
        (fun θ ↦ Real.sin ⟪ω₂ j θ, x₂⟫_ℝ) P :=
      (hindep j).comp
        (show Continuous (fun u : V ↦ Real.sin ⟪u, x₁⟫_ℝ) by fun_prop).measurable
        (show Continuous (fun u : V ↦ Real.sin ⟪u, x₂⟫_ℝ) by fun_prop).measurable
    have hind_cos : IndepFun (fun θ ↦ Real.cos ⟪ω₁ j θ, x₁⟫_ℝ)
        (fun θ ↦ Real.cos ⟪ω₂ j θ, x₂⟫_ℝ) P :=
      (hindep j).comp
        (show Continuous (fun u : V ↦ Real.cos ⟪u, x₁⟫_ℝ) by fun_prop).measurable
        (show Continuous (fun u : V ↦ Real.cos ⟪u, x₂⟫_ℝ) by fun_prop).measurable
    rw [IndepFun.integral_fun_mul_eq_mul_integral hind_sin
        (hsin₁_int j).aestronglyMeasurable (hsin₂_int j).aestronglyMeasurable,
      IndepFun.integral_fun_mul_eq_mul_integral hind_cos
        (hcos₁_int j).aestronglyMeasurable (hcos₂_int j).aestronglyMeasurable,
      integral_sin_inner_of_hasLaw (hω₁ j) hchar₁ x₁,
      integral_sin_inner_of_hasLaw (hω₂ j) hchar₂ x₂,
      integral_cos_inner_of_hasLaw (hω₁ j) hchar₁ x₁,
      integral_cos_inner_of_hasLaw (hω₂ j) hchar₂ x₂]
    ring
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hK.ne'), one_mul]

end UnbiasedRFF

/-! ### 4. Gaussian Spectral Measure and Squared-Exponential Random Features -/

section GaussianRFF

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Scaled Gaussian spectral probability measure on a real inner-product space `V` with bandwidth
parameter `γ : ℝ`, defined as the pushforward of `stdGaussian V` under `q ↦ √(2 * γ) • q`. When
`V` is finite-dimensional and `γ ≥ 0`, its characteristic function is `v ↦ exp (-γ * ‖v‖ ^ 2)`. -/
@[expose]
noncomputable def gaussianSpectralMeasure (γ : ℝ) : Measure V :=
  (stdGaussian V).map (fun q : V ↦ Real.sqrt (2 * γ) • q)

omit [BorelSpace V] in
/-- Unfolding equation for `ProbabilityTheory.gaussianSpectralMeasure`. -/
lemma gaussianSpectralMeasure_def (γ : ℝ) :
    gaussianSpectralMeasure V γ = (stdGaussian V).map (fun q : V ↦ Real.sqrt (2 * γ) • q) :=
  rfl

/-- `ProbabilityTheory.gaussianSpectralMeasure V γ` is a Borel probability measure on `V` for
every `γ : ℝ`. -/
instance instIsProbabilityMeasureGaussianSpectralMeasure (γ : ℝ) :
    IsProbabilityMeasure (gaussianSpectralMeasure V γ) :=
  ⟨by rw [gaussianSpectralMeasure_def, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

variable {V}

/-- For `0 ≤ γ`, the characteristic function of `gaussianSpectralMeasure V γ` at `v` equals
`Complex.exp (-(γ * ‖v‖ ^ 2 : ℝ))`. -/
@[simp]
theorem charFun_gaussianSpectralMeasure {γ : ℝ} (hγ : 0 ≤ γ) (v : V) :
    charFun (gaussianSpectralMeasure V γ) v = Complex.exp (-(γ * ‖v‖ ^ 2 : ℝ)) := by
  rw [gaussianSpectralMeasure_def, charFun_map_smul, TauCeti.charFun_stdGaussian_sqrt_smul hγ]

/-- For `0 ≤ γ`, `∫ ω, cos ⟪ω, v⟫_ℝ ∂(gaussianSpectralMeasure V γ) = exp (-γ * ‖v‖ ^ 2)`. -/
@[simp]
theorem integral_cos_gaussianSpectralMeasure {γ : ℝ} (hγ : 0 ≤ γ) (v : V) :
    ∫ ω, Real.cos ⟪ω, v⟫_ℝ ∂(gaussianSpectralMeasure V γ) = Real.exp (-γ * ‖v‖ ^ 2) := by
  rw [MeasureTheory.integral_cos_inner_eq_re_charFun, charFun_gaussianSpectralMeasure hγ]
  rw [show (-(γ * ‖v‖ ^ 2 : ℝ) : ℂ) = ((-γ * ‖v‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Complex.ofReal_re]

/-- For `0 ≤ γ`, `∫ ω, sin ⟪ω, v⟫_ℝ ∂(gaussianSpectralMeasure V γ) = 0`. -/
@[simp]
theorem integral_sin_gaussianSpectralMeasure {γ : ℝ} (hγ : 0 ≤ γ) (v : V) :
    ∫ ω, Real.sin ⟪ω, v⟫_ℝ ∂(gaussianSpectralMeasure V γ) = 0 := by
  rw [MeasureTheory.integral_sin_inner_eq_im_charFun, charFun_gaussianSpectralMeasure hγ]
  rw [show (-(γ * ‖v‖ ^ 2 : ℝ) : ℂ) = ((-γ * ‖v‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Complex.ofReal_im]

/-- **Gaussian random Fourier feature unbiasedness**: for `0 < K` and `0 ≤ γ`, if each frequency
coordinate `ω j : Ω → V` has marginal law `gaussianSpectralMeasure V γ` under probability measure
`P`, then the random Fourier feature inner product is an unbiased estimator of the squared
exponential RBF kernel `x, x' ↦ exp (-γ * ‖x - x'‖ ^ 2)`. -/
theorem integral_inner_randomFourierFeature_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} (hK : 0 < K) {γ : ℝ} (hγ : 0 ≤ γ)
    {ω : Fin K → Ω → V} (hω : ∀ j, HasLaw (ω j) (gaussianSpectralMeasure V γ) P)
    (x x' : V) :
    ∫ θ, ⟪randomFourierFeature (fun j ↦ ω j θ) x,
        randomFourierFeature (fun j ↦ ω j θ) x'⟫_ℝ ∂P =
      Real.exp (-γ * ‖x - x'‖ ^ 2) :=
  integral_inner_randomFourierFeature_eq hK hω (k := fun v : V ↦ Real.exp (-γ * ‖v‖ ^ 2))
    (fun v ↦ by
      rw [charFun_gaussianSpectralMeasure hγ, Complex.ofReal_exp]
      congr 1
      push_cast
      ring) x x'

/-- **Canonical product-space realization**: for every `K > 0` and `γ ≥ 0` on `V`, the product
probability measure `(gaussianSpectralMeasure V γ)` on `Fin K → V` yields an independent family
of frequency projections whose random Fourier feature inner product has exact expectation
`exp (-γ * ‖x - x'‖ ^ 2)`. -/
theorem exists_product_randomFourierFeature_gaussian {K : ℕ} (hK : 0 < K) {γ : ℝ}
    (hγ : 0 ≤ γ) :
    ∃ (P : Measure (Fin K → V)), IsProbabilityMeasure P ∧
      iIndepFun (fun (j : Fin K) (θ : Fin K → V) ↦ θ j) P ∧
      ∀ x x' : V,
        (∫ θ : Fin K → V,
          ⟪randomFourierFeature θ x, randomFourierFeature θ x'⟫_ℝ ∂P) =
          Real.exp (-γ * ‖x - x'‖ ^ 2) := by
  let P : Measure (Fin K → V) := Measure.pi fun _ : Fin K ↦ gaussianSpectralMeasure V γ
  have hP : IsProbabilityMeasure P := inferInstance
  have hind : iIndepFun (fun (j : Fin K) (θ : Fin K → V) ↦ θ j) P :=
    iIndepFun_pi (X := fun _ ↦ (id : V → V)) fun _ ↦ aemeasurable_id
  have hlaw : ∀ j : Fin K, HasLaw (fun θ : Fin K → V ↦ θ j) (gaussianSpectralMeasure V γ) P :=
    fun j ↦ ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
  exact ⟨P, hP, hind, fun x x' ↦ integral_inner_randomFourierFeature_gaussian hK hγ hlaw x x'⟩

/-- **Bandwidth parameter sharpness**: with spectral covariance `2 * γ` at `γ = 2` on `ℝ`
and `x = 1, x' = 0`, the exact RBF kernel value `exp (-2 * ‖1 - 0‖ ^ 2)` differs from the inverted
exponent `exp (-2⁻¹ * ‖1 - 0‖ ^ 2)`. -/
theorem exp_neg_two_ne_exp_neg_half :
    Real.exp (-(2 : ℝ) * ‖(1 : ℝ) - 0‖ ^ 2) ≠
      Real.exp (-(2 : ℝ)⁻¹ * ‖(1 : ℝ) - 0‖ ^ 2) := by
  simp only [sub_zero, norm_one, one_pow, mul_one, ne_eq, Real.exp_eq_exp]
  norm_num

end GaussianRFF

end ProbabilityTheory
