module

public import PaperLib.Analysis.Spectral.HolomorphicCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Primary Matrix Functions via Riesz–Dunford Holomorphic Functional Calculus

For finite square complex matrices `A : Matrix n n ℂ`, this module defines the primary matrix
function `PaperLib.Matrix.primaryFun U f A` by transporting the Riesz–Dunford holomorphic
functional calculus `PaperLib.ContinuousLinearMap.holoCalc` across the canonical `StarAlgEquiv`
`Matrix.toEuclideanCLM`, and establishes its full algebraic, spectral, compatibility, duality, and
positive-definite reduction theory.

## Main declarations

* `PaperLib.ContinuousLinearMap.holoCalc_exp`: `holoCalc Set.univ Complex.exp T = NormedSpace.exp T`
  on any complex Banach space.
* `PaperLib.Matrix.spectrum_toEuclideanCLM`, `PaperLib.Matrix.spectrum_diagonal`: spectral
  identification across `Matrix.toEuclideanCLM` and for diagonal matrices.
* `PaperLib.Matrix.primaryFun`, `PaperLib.Matrix.toEuclideanCLM_primaryFun`: primary matrix
  function and its defining Euclidean-operator characterization.
* `PaperLib.Matrix.primaryFun_congr`, `PaperLib.Matrix.primaryFun_domain_indep`,
  `PaperLib.Matrix.primaryFun_one`, `PaperLib.Matrix.primaryFun_const`,
  `PaperLib.Matrix.primaryFun_id`, `PaperLib.Matrix.primaryFun_add`,
  `PaperLib.Matrix.primaryFun_sub`, `PaperLib.Matrix.primaryFun_smul`,
  `PaperLib.Matrix.primaryFun_mul`, `PaperLib.Matrix.primaryFun_fun_pow`,
  `PaperLib.Matrix.primaryFun_pow`, `PaperLib.Matrix.primaryFun_polynomial`,
  `PaperLib.Matrix.primaryFun_inv`, `PaperLib.Matrix.primaryFun_sub_inv`,
  `PaperLib.Matrix.primaryFun_const_div`: domain invariance and unital algebra homomorphism laws.
* `PaperLib.Matrix.primaryFun_comm`, `PaperLib.Matrix.primaryFun_conj`,
  `PaperLib.Matrix.primaryFun_mulVec_of_mulVec_eq_smul`, `PaperLib.Matrix.primaryFun_diagonal`,
  `PaperLib.Matrix.primaryFun_eq_conj_diagonal`,
  `PaperLib.Matrix.primaryFun_eq_cfc_of_isHermitian`, `PaperLib.Matrix.primaryFun_exp`,
  `PaperLib.Matrix.spectrum_primaryFun`, `PaperLib.Matrix.primaryFun_comp`: commutation,
  similarity equivariance, eigenvector and diagonalizable formulas, Hermitian `cfc` compatibility,
  matrix exponential agreement, spectral mapping, and composition.
* `PaperLib.Matrix.dualScalar`, `PaperLib.Matrix.dualScalar_apply`,
  `PaperLib.Matrix.dualScalar_dualScalar`, `PaperLib.Matrix.differentiableOn_dualScalar`,
  `PaperLib.Matrix.spectrum_inv_mul_eq_inv_spectrum_inv_mul`,
  `PaperLib.Matrix.mul_primaryFun_inv_mul_eq_mul_primaryFun_dualScalar`: dual scalar function and
  the matrix duality identity `A * f(A⁻¹ B) = B * dualScalar(f)(B⁻¹ A)`.
* `PaperLib.Matrix.PosDef.inv_mul_eq_conj_hermitian`,
  `PaperLib.Matrix.isHermitian_inv_sqrt_mul_mul_inv_sqrt`,
  `PaperLib.Matrix.PosDef.exists_isUnit_conj_diagonal_of_isHermitian`,
  `PaperLib.Matrix.PosDef.spectrum_inv_mul_eq_ofReal_image`,
  `PaperLib.Matrix.PosDef.mul_primaryFun_inv_mul_eq_sqrt_mul`:
  square-root similarity of `A⁻¹ * B` (`A` positive definite, `B` Hermitian) to a Hermitian matrix,
  real diagonalizability, and primary-function reduction.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter Matrix Metric Polynomial Set Topology

namespace PaperLib.ContinuousLinearMap

/-- On a complex Banach space, the Riesz–Dunford functional calculus of `Complex.exp` on
`Set.univ` coincides with the Banach-algebra exponential `NormedSpace.exp`. -/
theorem holoCalc_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) : holoCalc Set.univ Complex.exp T = NormedSpace.exp T := by
  have hTR : spectrum ℂ T ⊆ Metric.ball (0 : ℂ) (‖T‖ + 1) := fun z hz ↦ by
    have hnorm : ‖z‖ ≤ ‖T‖ :=
      (_root_.spectrum.norm_le_norm_mul_of_mem hz).trans
        (mul_le_of_le_one_right (norm_nonneg T) norm_id_le)
    simpa [Metric.mem_ball, dist_zero_right] using hnorm.trans_lt (lt_add_one ‖T‖)
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) (‖T‖ + 1),
      HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℂ) * z ^ k) (Complex.exp z) := fun z _ ↦ by
    simpa [Complex.exp_eq_exp_ℂ, smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z
  have hcalc := holoCalc_hasSum_pow isOpen_univ (subset_univ _) hTR
    Complex.differentiable_exp.differentiableOn hsum
  exact hcalc.unique (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) T)

end PaperLib.ContinuousLinearMap

namespace PaperLib.Matrix

/-! ## Spectrum across `toEuclideanCLM` and primary matrix functions -/

section PrimaryFun

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The spectrum of `Matrix.toEuclideanCLM A` coincides with the spectrum of `A`. -/
theorem spectrum_toEuclideanCLM {𝕜 : Type*} [RCLike 𝕜] (A : Matrix n n 𝕜) :
    spectrum 𝕜 (toEuclideanCLM (n := n) (𝕜 := 𝕜) A) = spectrum 𝕜 A :=
  AlgEquiv.spectrum_eq (toEuclideanCLM (n := n) (𝕜 := 𝕜)).toAlgEquiv A

/-- The spectrum of a diagonal matrix over a field is the range of its diagonal entries. -/
theorem spectrum_diagonal {𝕜 : Type*} [Field 𝕜] (d : n → 𝕜) :
    spectrum 𝕜 (diagonal d) = Set.range d := by
  ext z
  have hsub : algebraMap 𝕜 (Matrix n n 𝕜) z - diagonal d = diagonal (fun i ↦ z - d i) := by
    ext i j
    by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij]
  rw [spectrum.mem_iff, hsub, isUnit_diagonal]
  simp [Pi.isUnit_iff, sub_eq_zero, eq_comm]

/-- The **primary matrix function** `f(A)` of a square complex matrix `A : Matrix n n ℂ`, defined
for `f` holomorphic on an open neighborhood `U ⊇ spectrum ℂ A` via the Riesz–Dunford holomorphic
functional calculus of `Matrix.toEuclideanCLM A` (and `0` otherwise). -/
def primaryFun (U : Set ℂ) (f : ℂ → ℂ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm
    (ContinuousLinearMap.holoCalc U f (toEuclideanCLM (n := n) (𝕜 := ℂ) A))

/-- Applying `Matrix.toEuclideanCLM` to `primaryFun U f A` yields `holoCalc` of
`toEuclideanCLM A`. -/
@[simp, grind =]
theorem toEuclideanCLM_primaryFun (U : Set ℂ) (f : ℂ → ℂ) (A : Matrix n n ℂ) :
    toEuclideanCLM (n := n) (𝕜 := ℂ) (primaryFun U f A) =
      ContinuousLinearMap.holoCalc U f (toEuclideanCLM (n := n) (𝕜 := ℂ) A) := by
  rw [primaryFun, StarAlgEquiv.apply_symm_apply]

private theorem eq_of_toEuclideanCLM_eq {A B : Matrix n n ℂ}
    (h : toEuclideanCLM (n := n) (𝕜 := ℂ) A = toEuclideanCLM (n := n) (𝕜 := ℂ) B) : A = B :=
  (toEuclideanCLM (n := n) (𝕜 := ℂ)).injective h

/-- `primaryFun U f A` depends only on the values of `f` on `U`. -/
theorem primaryFun_congr {U : Set ℂ} {f g : ℂ → ℂ} {A : Matrix n n ℂ}
    (hU : IsOpen U) (hAU : spectrum ℂ A ⊆ U) (h : Set.EqOn f g U) :
    primaryFun U f A = primaryFun U g A :=
  eq_of_toEuclideanCLM_eq <| by
    simpa only [toEuclideanCLM_primaryFun] using
      ContinuousLinearMap.holoCalc_congr hU (by simpa using hAU) h

/-- **Open-domain independence** for `PaperLib.Matrix.primaryFun`. -/
theorem primaryFun_domain_indep {U₁ U₂ : Set ℂ} {f : ℂ → ℂ} {A : Matrix n n ℂ}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hAU₁ : spectrum ℂ A ⊆ U₁) (hAU₂ : spectrum ℂ A ⊆ U₂)
    (hf₁ : DifferentiableOn ℂ f U₁) (hf₂ : DifferentiableOn ℂ f U₂) :
    primaryFun U₁ f A = primaryFun U₂ f A :=
  eq_of_toEuclideanCLM_eq <| by
    simpa only [toEuclideanCLM_primaryFun] using
      ContinuousLinearMap.holoCalc_domain_indep hU₁ hU₂ (by simpa using hAU₁)
        (by simpa using hAU₂) hf₁ hf₂

/-- `primaryFun` maps the constant function `1` to the identity matrix `1`. -/
theorem primaryFun_one {U : Set ℂ} {A : Matrix n n ℂ} (hU : IsOpen U) (hAU : spectrum ℂ A ⊆ U) :
    primaryFun U (fun _ ↦ 1) A = 1 :=
  eq_of_toEuclideanCLM_eq <| by
    simpa only [toEuclideanCLM_primaryFun, map_one] using
      ContinuousLinearMap.holoCalc_one hU (by simpa using hAU)

/-- `primaryFun` maps a constant function `c` to `c • 1`. -/
theorem primaryFun_const {U : Set ℂ} (c : ℂ) {A : Matrix n n ℂ}
    (hU : IsOpen U) (hAU : spectrum ℂ A ⊆ U) :
    primaryFun U (fun _ ↦ c) A = c • 1 :=
  eq_of_toEuclideanCLM_eq <| by
    simpa only [toEuclideanCLM_primaryFun, map_smul, map_one] using
      ContinuousLinearMap.holoCalc_const c hU (by simpa using hAU)

/-- `primaryFun` maps the identity function `id` to `A`. -/
theorem primaryFun_id {U : Set ℂ} {A : Matrix n n ℂ} (hU : IsOpen U) (hAU : spectrum ℂ A ⊆ U) :
    primaryFun U id A = A :=
  eq_of_toEuclideanCLM_eq <| by
    simpa only [toEuclideanCLM_primaryFun] using
      ContinuousLinearMap.holoCalc_id hU (by simpa using hAU)

/-- Additivity of `PaperLib.Matrix.primaryFun` in the holomorphic scalar function. -/
theorem primaryFun_add {U : Set ℂ} {f g : ℂ → ℂ} {A : Matrix n n ℂ}
    (hU : IsOpen U) (hAU : spectrum ℂ A ⊆ U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) :
    primaryFun U (fun z ↦ f z + g z) A = primaryFun U f A + primaryFun U g A :=
  eq_of_toEuclideanCLM_eq <| by
    simpa only [toEuclideanCLM_primaryFun, map_add] using
      ContinuousLinearMap.holoCalc_add hU (by simpa using hAU) hf hg

/-- Subtractivity of `PaperLib.Matrix.primaryFun` in the holomorphic scalar function. -/
theorem primaryFun_sub {U : Set ℂ} {f g : ℂ → ℂ} {A : Matrix n n ℂ}
    (hU : IsOpen U) (hAU : spectrum ℂ A ⊆ U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) :
    primaryFun U (fun z ↦ f z - g z) A = primaryFun U f A - primaryFun U g A :=
  eq_of_toEuclideanCLM_eq <| by
    simpa only [toEuclideanCLM_primaryFun, map_sub] using
      ContinuousLinearMap.holoCalc_sub hU (by simpa using hAU) hf hg

/-- Scalar multiplication law for `PaperLib.Matrix.primaryFun`. -/
theorem primaryFun_smul (U : Set ℂ) (c : ℂ) (f : ℂ → ℂ) (A : Matrix n n ℂ) :
    primaryFun U (fun z ↦ c * f z) A = c • primaryFun U f A :=
  eq_of_toEuclideanCLM_eq <| by
    simpa only [toEuclideanCLM_primaryFun, map_smul] using
      ContinuousLinearMap.holoCalc_smul U c f (toEuclideanCLM (n := n) (𝕜 := ℂ) A)

/-- Multiplicativity of `Matrix.primaryFun`. -/
theorem primaryFun_mul {U : Set ℂ} {f g : ℂ → ℂ} {A : Matrix n n ℂ}
    (hU : IsOpen U) (hAU : spectrum ℂ A ⊆ U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) :
    primaryFun U (fun z ↦ f z * g z) A = primaryFun U f A * primaryFun U g A :=
  eq_of_toEuclideanCLM_eq <| by
    simpa only [toEuclideanCLM_primaryFun, map_mul] using
      ContinuousLinearMap.holoCalc_mul hU (by simpa using hAU) hf hg

/-- `primaryFun` maps `z ↦ f z ^ k` to `(primaryFun U f A) ^ k`. -/
theorem primaryFun_fun_pow {U : Set ℂ} {f : ℂ → ℂ} {A : Matrix n n ℂ}
    (hU : IsOpen U) (hAU : spectrum ℂ A ⊆ U) (hf : DifferentiableOn ℂ f U) (k : ℕ) :
    primaryFun U (fun z ↦ f z ^ k) A = primaryFun U f A ^ k :=
  eq_of_toEuclideanCLM_eq <| by
    simpa only [toEuclideanCLM_primaryFun, map_pow] using
      ContinuousLinearMap.holoCalc_fun_pow hU (by simpa using hAU) hf k

/-- `primaryFun` maps the monomial `z ↦ z ^ k` to `A ^ k`. -/
theorem primaryFun_pow {U : Set ℂ} {A : Matrix n n ℂ} (hU : IsOpen U) (hAU : spectrum ℂ A ⊆ U)
    (k : ℕ) : primaryFun U (fun z ↦ z ^ k) A = A ^ k :=
  eq_of_toEuclideanCLM_eq <| by
    simpa only [toEuclideanCLM_primaryFun, map_pow] using
      ContinuousLinearMap.holoCalc_pow hU (by simpa using hAU) k

/-- `primaryFun` agrees with `Polynomial.aeval A` on complex polynomials. -/
theorem primaryFun_polynomial {U : Set ℂ} {A : Matrix n n ℂ}
    (hU : IsOpen U) (hAU : spectrum ℂ A ⊆ U) (p : ℂ[X]) :
    primaryFun U (fun z ↦ p.eval z) A = Polynomial.aeval A p :=
  eq_of_toEuclideanCLM_eq <| by
    rw [toEuclideanCLM_primaryFun,
      ContinuousLinearMap.holoCalc_polynomial hU (by simpa using hAU) p,
      ← Polynomial.aeval_algHom_apply (toEuclideanCLM (n := n) (𝕜 := ℂ)) A p]

/-- If `w ∉ U`, then `w • 1 - A` is invertible and `primaryFun U (fun z ↦ (w - z)⁻¹) A` is its
matrix inverse `(w • 1 - A)⁻¹`. -/
theorem primaryFun_sub_inv {U : Set ℂ} {w : ℂ} {A : Matrix n n ℂ}
    (hU : IsOpen U) (hAU : spectrum ℂ A ⊆ U) (hw : w ∉ U) :
    IsUnit (w • (1 : Matrix n n ℂ) - A) ∧
      primaryFun U (fun z ↦ (w - z)⁻¹) A = (w • (1 : Matrix n n ℂ) - A)⁻¹ := by
  have h := ContinuousLinearMap.holoCalc_sub_inv hU
    (T := toEuclideanCLM (n := n) (𝕜 := ℂ) A) (by simpa using hAU) hw
  have hmap : toEuclideanCLM (n := n) (𝕜 := ℂ) (w • (1 : Matrix n n ℂ) - A) =
      w • 1 - toEuclideanCLM (n := n) (𝕜 := ℂ) A := by
    simp
  have hunit : IsUnit (w • (1 : Matrix n n ℂ) - A) := by
    have h' := h.1.map (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm.toMonoidHom
    change IsUnit ((toEuclideanCLM (n := n) (𝕜 := ℂ)).symm
      (w • 1 - toEuclideanCLM (n := n) (𝕜 := ℂ) A)) at h'
    rwa [← hmap, StarAlgEquiv.symm_apply_apply] at h'
  have hdet : IsUnit (w • (1 : Matrix n n ℂ) - A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  refine ⟨hunit, eq_of_toEuclideanCLM_eq ?_⟩
  rw [toEuclideanCLM_primaryFun, h.2]
  have hmul : (w • (1 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) -
      toEuclideanCLM (n := n) (𝕜 := ℂ) A) *
      toEuclideanCLM (n := n) (𝕜 := ℂ) (w • (1 : Matrix n n ℂ) - A)⁻¹ = 1 := by
    rw [← hmap, ← map_mul, Matrix.mul_nonsing_inv _ hdet, map_one]
  calc Ring.inverse (w • (1 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) -
        toEuclideanCLM (n := n) (𝕜 := ℂ) A)
      = Ring.inverse (w • 1 - toEuclideanCLM (n := n) (𝕜 := ℂ) A) *
          ((w • 1 - toEuclideanCLM (n := n) (𝕜 := ℂ) A) *
            toEuclideanCLM (n := n) (𝕜 := ℂ) (w • (1 : Matrix n n ℂ) - A)⁻¹) := by
        rw [hmul, mul_one]
    _ = toEuclideanCLM (n := n) (𝕜 := ℂ) (w • (1 : Matrix n n ℂ) - A)⁻¹ := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ h.1, one_mul]

/-- If `0 ∉ U`, then `A` is invertible and `primaryFun U (·⁻¹) A = A⁻¹`. -/
theorem primaryFun_inv {U : Set ℂ} {A : Matrix n n ℂ}
    (hU : IsOpen U) (hAU : spectrum ℂ A ⊆ U) (h0 : (0 : ℂ) ∉ U) :
    IsUnit A ∧ primaryFun U (·⁻¹) A = A⁻¹ := by
  have h := ContinuousLinearMap.holoCalc_inv hU
    (T := toEuclideanCLM (n := n) (𝕜 := ℂ) A) (by simpa using hAU) h0
  have hunit : IsUnit A := by
    simpa using h.1.map (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm.toMonoidHom
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hunit
  refine ⟨hunit, eq_of_toEuclideanCLM_eq ?_⟩
  rw [toEuclideanCLM_primaryFun, h.2]
  have hmul : toEuclideanCLM (n := n) (𝕜 := ℂ) A * toEuclideanCLM (n := n) (𝕜 := ℂ) A⁻¹ = 1 := by
    rw [← map_mul, Matrix.mul_nonsing_inv _ hdet, map_one]
  calc Ring.inverse (toEuclideanCLM (n := n) (𝕜 := ℂ) A)
      = Ring.inverse (toEuclideanCLM (n := n) (𝕜 := ℂ) A) *
          (toEuclideanCLM (n := n) (𝕜 := ℂ) A * toEuclideanCLM (n := n) (𝕜 := ℂ) A⁻¹) := by
        rw [hmul, mul_one]
    _ = toEuclideanCLM (n := n) (𝕜 := ℂ) A⁻¹ := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ h.1, one_mul]

/-- If `0 ∉ U`, then `primaryFun U (fun z ↦ c / z) A = c • A⁻¹`. -/
theorem primaryFun_const_div {U : Set ℂ} (c : ℂ) {A : Matrix n n ℂ}
    (hU : IsOpen U) (hAU : spectrum ℂ A ⊆ U) (h0 : (0 : ℂ) ∉ U) :
    primaryFun U (fun z ↦ c / z) A = c • A⁻¹ := by
  simpa only [div_eq_mul_inv, primaryFun_smul] using congrArg (c • ·) (primaryFun_inv hU hAU h0).2

/-- Any matrix commuting with `A` commutes with `primaryFun U f A`. -/
theorem primaryFun_comm {U : Set ℂ} {f : ℂ → ℂ} {A B : Matrix n n ℂ}
    (hU : IsOpen U) (hAU : spectrum ℂ A ⊆ U) (hf : DifferentiableOn ℂ f U) (hBA : B * A = A * B) :
    B * primaryFun U f A = primaryFun U f A * B := by
  refine eq_of_toEuclideanCLM_eq ?_
  have hcomm : toEuclideanCLM (n := n) (𝕜 := ℂ) B ∘L toEuclideanCLM (n := n) (𝕜 := ℂ) A =
      toEuclideanCLM (n := n) (𝕜 := ℂ) A ∘L toEuclideanCLM (n := n) (𝕜 := ℂ) B := by
    change toEuclideanCLM (n := n) (𝕜 := ℂ) B * toEuclideanCLM (n := n) (𝕜 := ℂ) A =
      toEuclideanCLM (n := n) (𝕜 := ℂ) A * toEuclideanCLM (n := n) (𝕜 := ℂ) B
    rw [← map_mul, ← map_mul, hBA]
  have h := ContinuousLinearMap.holoCalc_comm hU (by simpa using hAU) hf hcomm
  change toEuclideanCLM (n := n) (𝕜 := ℂ) B *
      ContinuousLinearMap.holoCalc U f (toEuclideanCLM (n := n) (𝕜 := ℂ) A) =
      ContinuousLinearMap.holoCalc U f (toEuclideanCLM (n := n) (𝕜 := ℂ) A) *
      toEuclideanCLM (n := n) (𝕜 := ℂ) B at h
  simpa only [map_mul, toEuclideanCLM_primaryFun] using h

/-- **Similarity equivariance:** for an invertible matrix `P`,
`primaryFun U f (P * A * P⁻¹) = P * primaryFun U f A * P⁻¹`. -/
theorem primaryFun_conj {U : Set ℂ} {f : ℂ → ℂ} {P A : Matrix n n ℂ}
    (hP : IsUnit P) (hU : IsOpen U) (hAU : spectrum ℂ A ⊆ U) (hf : DifferentiableOn ℂ f U) :
    primaryFun U f (P * A * P⁻¹) = P * primaryFun U f A * P⁻¹ := by
  have hPdet : P.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det P).mp hP).ne_zero
  let S : EuclideanSpace ℂ n ≃L[ℂ] EuclideanSpace ℂ n := P.toEuclideanCLE hPdet
  have hS : S.toContinuousLinearMap = toEuclideanCLM (n := n) (𝕜 := ℂ) P :=
    Matrix.coe_toEuclideanCLE P hPdet
  have hSinv : S.symm.toContinuousLinearMap = toEuclideanCLM (n := n) (𝕜 := ℂ) P⁻¹ := by
    ext x
    simp [S, Matrix.toEuclideanCLE_symm_apply]
  have hconj := ContinuousLinearMap.holoCalc_conj S hU
    (T := toEuclideanCLM (n := n) (𝕜 := ℂ) A) (by simpa using hAU) hf
  refine eq_of_toEuclideanCLM_eq ?_
  have hL : toEuclideanCLM (n := n) (𝕜 := ℂ) (P * A * P⁻¹) =
      S.toContinuousLinearMap ∘L toEuclideanCLM (n := n) (𝕜 := ℂ) A ∘L
        S.symm.toContinuousLinearMap := by
    change toEuclideanCLM (n := n) (𝕜 := ℂ) (P * A * P⁻¹) =
      S.toContinuousLinearMap * toEuclideanCLM (n := n) (𝕜 := ℂ) A * S.symm.toContinuousLinearMap
    rw [hS, hSinv, map_mul, map_mul]
  have hR : toEuclideanCLM (n := n) (𝕜 := ℂ) (P * primaryFun U f A * P⁻¹) =
      S.toContinuousLinearMap ∘L
        ContinuousLinearMap.holoCalc U f (toEuclideanCLM (n := n) (𝕜 := ℂ) A) ∘L
        S.symm.toContinuousLinearMap := by
    change toEuclideanCLM (n := n) (𝕜 := ℂ) (P * primaryFun U f A * P⁻¹) =
      S.toContinuousLinearMap *
        ContinuousLinearMap.holoCalc U f (toEuclideanCLM (n := n) (𝕜 := ℂ) A) *
        S.symm.toContinuousLinearMap
    rw [hS, hSinv, map_mul, map_mul, toEuclideanCLM_primaryFun]
  rw [toEuclideanCLM_primaryFun, hL, hconj, ← hR]

/-- **Eigenvector action:** if `A *ᵥ v = μ • v`, then `primaryFun U f A *ᵥ v = f μ • v`. -/
theorem primaryFun_mulVec_of_mulVec_eq_smul {U : Set ℂ} {f : ℂ → ℂ} {A : Matrix n n ℂ}
    {μ : ℂ} {v : n → ℂ} (hU : IsOpen U) (hAU : spectrum ℂ A ⊆ U)
    (hf : DifferentiableOn ℂ f U) (hv : A *ᵥ v = μ • v) :
    primaryFun U f A *ᵥ v = f μ • v := by
  have hCLM : toEuclideanCLM (n := n) (𝕜 := ℂ) A (WithLp.toLp 2 v) = μ • WithLp.toLp 2 v := by
    rw [toEuclideanCLM_toLp, hv, WithLp.toLp_smul]
  have heig := ContinuousLinearMap.holoCalc_apply_eigenvector hU (by simpa using hAU) hf hCLM
  rw [← toEuclideanCLM_primaryFun] at heig
  have hof := congrArg WithLp.ofLp heig
  simpa only [ofLp_toEuclideanCLM, WithLp.ofLp_smul] using hof

/-- **Diagonal formula:** `primaryFun U f (diagonal d) = diagonal (f ∘ d)` whenever every
diagonal entry lies in `U`. -/
theorem primaryFun_diagonal {U : Set ℂ} {f : ℂ → ℂ} {d : n → ℂ}
    (hU : IsOpen U) (hd : ∀ i, d i ∈ U) (hf : DifferentiableOn ℂ f U) :
    primaryFun U f (diagonal d) = diagonal (f ∘ d) := by
  have hspec : spectrum ℂ (diagonal d) ⊆ U := by
    rw [spectrum_diagonal]
    rintro _ ⟨i, rfl⟩
    exact hd i
  ext i j
  have hmul : diagonal d *ᵥ Pi.single j (1 : ℂ) = d j • Pi.single j (1 : ℂ) := by
    ext k
    by_cases hkj : k = j <;> simp [hkj, mulVec_diagonal]
  have hcol := primaryFun_mulVec_of_mulVec_eq_smul hU hspec hf hmul
  have hi := congrFun hcol i
  by_cases hij : i = j
  · subst hij
    simpa using hi
  · simpa [hij] using hi

/-- **Diagonalizable formula:** for `A = Z * diagonal d * Z⁻¹` with `IsUnit Z`,
`primaryFun U f A = Z * diagonal (f ∘ d) * Z⁻¹`. -/
theorem primaryFun_eq_conj_diagonal {U : Set ℂ} {f : ℂ → ℂ} {A Z : Matrix n n ℂ} {d : n → ℂ}
    (hZ : IsUnit Z) (hA : A = Z * diagonal d * Z⁻¹)
    (hU : IsOpen U) (hd : ∀ i, d i ∈ U) (hf : DifferentiableOn ℂ f U) :
    primaryFun U f A = Z * diagonal (f ∘ d) * Z⁻¹ := by
  have hspec : spectrum ℂ (diagonal d) ⊆ U := by
    rw [spectrum_diagonal]
    rintro _ ⟨i, rfl⟩
    exact hd i
  rw [hA, primaryFun_conj hZ hU hspec hf, primaryFun_diagonal hU hd hf]

/-- **Compatibility with Hermitian continuous functional calculus:** for Hermitian `A`,
`primaryFun U f A = cfc g A` whenever `f (x : ℂ) = (g x : ℂ)` on `spectrum ℝ A`. -/
theorem primaryFun_eq_cfc_of_isHermitian {U : Set ℂ} {f : ℂ → ℂ} {g : ℝ → ℝ} {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (hU : IsOpen U) (hAU : spectrum ℂ A ⊆ U) (hf : DifferentiableOn ℂ f U)
    (hfg : ∀ x ∈ spectrum ℝ A, f (x : ℂ) = (g x : ℂ)) :
    primaryFun U f A = cfc g A := by
  refine eq_of_toEuclideanCLM_eq ?_
  apply ContinuousLinearMap.coe_injective
  apply hA.eigenvectorBasis.toBasis.ext
  intro j
  change toEuclideanCLM (n := n) (𝕜 := ℂ) (primaryFun U f A) (hA.eigenvectorBasis j) =
    toEuclideanCLM (n := n) (𝕜 := ℂ) (cfc g A) (hA.eigenvectorBasis j)
  have h1 : toEuclideanCLM (n := n) (𝕜 := ℂ) A (hA.eigenvectorBasis j) =
      (hA.eigenvalues j : ℂ) • hA.eigenvectorBasis j := by
    rw [toEuclideanCLM_apply, toLpLin_apply, hA.mulVec_eigenvectorBasis,
      RCLike.real_smul_eq_coe_smul (K := ℂ), WithLp.toLp_smul]
    rfl
  have h2 := ContinuousLinearMap.holoCalc_apply_eigenvector hU (by simpa using hAU) hf h1
  rw [← toEuclideanCLM_primaryFun] at h2
  rw [h2, toEuclideanCLM_apply,
    hA.toEuclideanLin_cfc_apply_of_apply_eq_smul g (by simpa [toEuclideanCLM_apply] using h1),
    hfg (hA.eigenvalues j) (hA.eigenvalues_mem_spectrum_real j)]
  rfl

/-- **Exponential compatibility:** `primaryFun Set.univ Complex.exp A = NormedSpace.exp A`. -/
theorem primaryFun_exp (A : Matrix n n ℂ) :
    primaryFun Set.univ Complex.exp A = NormedSpace.exp A := by
  refine eq_of_toEuclideanCLM_eq ?_
  rw [toEuclideanCLM_primaryFun, ContinuousLinearMap.holoCalc_exp]
  have hsum_mat : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℂ) • A ^ k) (NormedSpace.exp A) := by
    refine Pi.hasSum.mpr fun i ↦ Pi.hasSum.mpr fun j ↦ ?_
    refine (exp_series_hasSum_exp_apply A i j).congr_fun fun k ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul, Rat.smul_def]
    push_cast
    rfl
  have hsum_clm : HasSum
      (fun k : ℕ ↦ (k.factorial⁻¹ : ℂ) • (toEuclideanCLM (n := n) (𝕜 := ℂ) A) ^ k)
      (toEuclideanCLM (n := n) (𝕜 := ℂ) (NormedSpace.exp A)) := by
    have hmap := hsum_mat.map (toEuclideanCLM (n := n) (𝕜 := ℂ)).toAddMonoidHom
      continuous_toEuclideanCLM
    refine hmap.congr_fun fun k ↦ ?_
    change (k.factorial⁻¹ : ℂ) • (toEuclideanCLM (n := n) (𝕜 := ℂ) A) ^ k =
      toEuclideanCLM (n := n) (𝕜 := ℂ) ((k.factorial⁻¹ : ℂ) • A ^ k)
    rw [map_smul, map_pow]
  exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
    (toEuclideanCLM (n := n) (𝕜 := ℂ) A)).unique hsum_clm

/-- **Spectral Mapping Theorem** for `PaperLib.Matrix.primaryFun`:
`spectrum ℂ (primaryFun U f A) = f '' spectrum ℂ A`. -/
theorem spectrum_primaryFun {U : Set ℂ} {f : ℂ → ℂ} {A : Matrix n n ℂ}
    (hU : IsOpen U) (hAU : spectrum ℂ A ⊆ U) (hf : DifferentiableOn ℂ f U) :
    spectrum ℂ (primaryFun U f A) = f '' spectrum ℂ A := by
  rw [← spectrum_toEuclideanCLM (primaryFun U f A), toEuclideanCLM_primaryFun,
    ContinuousLinearMap.spectrum_holoCalc hU (by simpa using hAU) hf, spectrum_toEuclideanCLM]

/-- **Composition Theorem** for `PaperLib.Matrix.primaryFun`. -/
theorem primaryFun_comp {U V : Set ℂ} {f g : ℂ → ℂ} {A : Matrix n n ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hAU : spectrum ℂ A ⊆ U)
    (hg : DifferentiableOn ℂ g U) (hUV : Set.MapsTo g U V) (hf : DifferentiableOn ℂ f V) :
    spectrum ℂ (primaryFun U g A) ⊆ V ∧
      primaryFun U (f ∘ g) A = primaryFun V f (primaryFun U g A) := by
  have hcomp := ContinuousLinearMap.holoCalc_comp hU hV (T := toEuclideanCLM (n := n) (𝕜 := ℂ) A)
    (by simpa using hAU) hg hUV hf
  refine ⟨?_, eq_of_toEuclideanCLM_eq ?_⟩
  · simpa only [← spectrum_toEuclideanCLM, toEuclideanCLM_primaryFun] using hcomp.1
  · simpa only [toEuclideanCLM_primaryFun] using hcomp.2

end PrimaryFun

/-! ## Dual scalar function and matrix duality identity -/

section Duality

/-- The **dual scalar transform** `(dualScalar f)(z) = z * f(z⁻¹)`. -/
def dualScalar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * f z⁻¹

/-- Evaluation lemma for `PaperLib.Matrix.dualScalar`. -/
@[grind =]
theorem dualScalar_apply (f : ℂ → ℂ) (z : ℂ) : dualScalar f z = z * f z⁻¹ := by
  rw [dualScalar]

/-- `PaperLib.Matrix.dualScalar` is an involution at nonzero points:
`dualScalar (dualScalar f) z = f z`. -/
theorem dualScalar_dualScalar (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    dualScalar (dualScalar f) z = f z := by
  simp [dualScalar_apply, inv_inv, ← mul_assoc, mul_inv_cancel₀ hz]

/-- If `f` is holomorphic on `U`, then `dualScalar f` is holomorphic on `{z | z ≠ 0 ∧ z⁻¹ ∈ U}`. -/
theorem differentiableOn_dualScalar {U : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (dualScalar f) {z : ℂ | z ≠ 0 ∧ z⁻¹ ∈ U} := by
  have hinv : DifferentiableOn ℂ (fun z : ℂ ↦ z⁻¹) {z : ℂ | z ≠ 0 ∧ z⁻¹ ∈ U} :=
    differentiableOn_id.inv fun _ hz ↦ hz.1
  have hcomp : DifferentiableOn ℂ (fun z : ℂ ↦ f z⁻¹) {z : ℂ | z ≠ 0 ∧ z⁻¹ ∈ U} :=
    hf.comp hinv fun _ hz ↦ hz.2
  have hfun : dualScalar f = fun z ↦ z * f z⁻¹ := rfl
  simpa only [hfun, id_eq] using differentiableOn_id.fun_mul hcomp

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `A` and `B` are invertible matrices over a field, then
`spectrum 𝕜 (B⁻¹ * A) = Inv.inv '' spectrum 𝕜 (A⁻¹ * B)`. -/
theorem spectrum_inv_mul_eq_inv_spectrum_inv_mul {𝕜 : Type*} [Field 𝕜] {A B : Matrix n n 𝕜}
    (hA : IsUnit A) (hB : IsUnit B) :
    spectrum 𝕜 (B⁻¹ * A) = Inv.inv '' spectrum 𝕜 (A⁻¹ * B) := by
  let u : (Matrix n n 𝕜)ˣ := hA.unit⁻¹ * hB.unit
  have hu : (u : Matrix n n 𝕜) = A⁻¹ * B := by
    simp [u, Matrix.nonsing_inv_eq_ringInverse]
  have huinv : ((u⁻¹ : (Matrix n n 𝕜)ˣ) : Matrix n n 𝕜) = B⁻¹ * A := by
    simp [u, Matrix.nonsing_inv_eq_ringInverse]
  rw [← huinv, ← spectrum.map_inv u, hu]
  ext z
  simp [Set.mem_inv]

/-- **Duality identity for primary matrix functions:** for invertible `A, B : Matrix n n ℂ` and `f`
holomorphic on an open neighborhood `U` of `spectrum ℂ (A⁻¹ * B)`,
`A * primaryFun U f (A⁻¹ * B) = B * primaryFun {z | z ≠ 0 ∧ z⁻¹ ∈ U} (dualScalar f) (B⁻¹ * A)`. -/
theorem mul_primaryFun_inv_mul_eq_mul_primaryFun_dualScalar {U : Set ℂ} {f : ℂ → ℂ}
    {A B : Matrix n n ℂ} (hA : IsUnit A) (hB : IsUnit B) (hU : IsOpen U)
    (hspec : spectrum ℂ (A⁻¹ * B) ⊆ U) (hf : DifferentiableOn ℂ f U) :
    A * primaryFun U f (A⁻¹ * B) =
      B * primaryFun {z : ℂ | z ≠ 0 ∧ z⁻¹ ∈ U} (dualScalar f) (B⁻¹ * A) := by
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hAinv : IsUnit A⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hA
  have hXunit : IsUnit (A⁻¹ * B) := hAinv.mul hB
  have hYinv : (B⁻¹ * A)⁻¹ = A⁻¹ * B := by
    rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hBdet]
  let U₀ : Set ℂ := U \ {0}
  let V : Set ℂ := {z : ℂ | z ≠ 0 ∧ z⁻¹ ∈ U}
  have hU₀ : IsOpen U₀ := hU.sdiff isClosed_singleton
  have hV_eq : V = ({0} : Set ℂ)ᶜ ∩ ((·⁻¹) ⁻¹' U) := rfl
  have hV_open : IsOpen V := by
    rw [hV_eq]
    exact continuousOn_inv₀.isOpen_inter_preimage isOpen_compl_singleton hU
  have hspec₀ : spectrum ℂ (A⁻¹ * B) ⊆ U₀ := fun z hz ↦
    ⟨hspec hz, fun h0 ↦ spectrum.zero_notMem ℂ hXunit (h0 ▸ hz)⟩
  have hYspec : spectrum ℂ (B⁻¹ * A) ⊆ V := by
    rw [spectrum_inv_mul_eq_inv_spectrum_inv_mul hA hB]
    rintro _ ⟨w, hw, rfl⟩
    have hw0 : w ≠ 0 := fun h0 ↦ spectrum.zero_notMem ℂ hXunit (h0 ▸ hw)
    exact ⟨inv_ne_zero hw0, by simpa only [inv_inv] using hspec hw⟩
  have hinv_diff : DifferentiableOn ℂ (fun z : ℂ ↦ z⁻¹) V :=
    differentiableOn_id.inv fun _ hz ↦ hz.1
  have hmaps : Set.MapsTo (fun z : ℂ ↦ z⁻¹) V U₀ := fun _ hz ↦ ⟨hz.2, inv_ne_zero hz.1⟩
  have hcomp := (primaryFun_comp hV_open hU₀ hYspec hinv_diff hmaps (hf.mono Set.sdiff_subset)).2
  have hinv_mat : primaryFun V (fun z : ℂ ↦ z⁻¹) (B⁻¹ * A) = A⁻¹ * B := by
    rw [(primaryFun_inv hV_open hYspec (fun h0 ↦ h0.1 rfl)).2, hYinv]
  have hdual : primaryFun V (dualScalar f) (B⁻¹ * A) =
      (B⁻¹ * A) * primaryFun U f (A⁻¹ * B) := by
    have hmul := primaryFun_mul hV_open hYspec differentiableOn_id
      ((hf.mono Set.sdiff_subset).comp hinv_diff hmaps)
    have hcongr : primaryFun V (dualScalar f) (B⁻¹ * A) =
        primaryFun V (fun z ↦ id z * (f ∘ fun z ↦ z⁻¹) z) (B⁻¹ * A) :=
      primaryFun_congr hV_open hYspec fun _ _ ↦ dualScalar_apply f _
    rw [hcongr, hmul, primaryFun_id hV_open hYspec, hcomp, hinv_mat,
      primaryFun_domain_indep hU hU₀ hspec hspec₀ hf (hf.mono Set.sdiff_subset)]
  rw [hdual, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hBdet, Matrix.one_mul]

end Duality

/-! ## Positive-definite square-root similarity and real diagonalizability -/

section PosDefReduction

open scoped ComplexOrder MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Square-root conjugation identity:** for positive-definite `A` and any square matrix `B`,
`A⁻¹ * B = (CFC.sqrt A)⁻¹ * ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A`. -/
theorem PosDef.inv_mul_eq_conj_hermitian {𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜}
    (hA : A.PosDef) (B : Matrix n n 𝕜) :
    A⁻¹ * B = (CFC.sqrt A)⁻¹ * ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A := by
  have hsqrt_sq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hsqrt_unit : IsUnit (CFC.sqrt A) :=
    open scoped Matrix.Norms.L2Operator in hA.isStrictlyPositive.isUnit_cfcSqrt A
  have hsqrt_det : IsUnit (CFC.sqrt A).det :=
    (Matrix.isUnit_iff_isUnit_det (CFC.sqrt A)).mp hsqrt_unit
  calc A⁻¹ * B
      = (CFC.sqrt A * CFC.sqrt A)⁻¹ * B := by rw [hsqrt_sq]
    _ = ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹) * B := by rw [Matrix.mul_inv_rev]
    _ = ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ * B) * ((CFC.sqrt A)⁻¹ * CFC.sqrt A) := by
        rw [Matrix.nonsing_inv_mul _ hsqrt_det, Matrix.mul_one]
    _ = (CFC.sqrt A)⁻¹ * ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A := by
        simp only [Matrix.mul_assoc]

/-- For any `A` and Hermitian `B`, the sandwiched matrix
`(CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹` is Hermitian. -/
theorem isHermitian_inv_sqrt_mul_mul_inv_sqrt {𝕜 : Type*} [RCLike 𝕜] (A : Matrix n n 𝕜)
    {B : Matrix n n 𝕜} (hB : B.IsHermitian) :
    ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹).IsHermitian := by
  have hsqrt_herm : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian
  have hinv_herm : (CFC.sqrt A)⁻¹.IsHermitian := by
    rw [IsHermitian, Matrix.conjTranspose_nonsing_inv, hsqrt_herm.eq]
  simpa only [hinv_herm.eq] using isHermitian_conjTranspose_mul_mul (CFC.sqrt A)⁻¹ hB

/-- If `A` is positive definite and `B` is Hermitian, then `A⁻¹ * B` is diagonalizable with real
eigenvalues. -/
theorem PosDef.exists_isUnit_conj_diagonal_of_isHermitian {𝕜 : Type*} [RCLike 𝕜]
    {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.IsHermitian) :
    ∃ (Z : Matrix n n 𝕜) (d : n → ℝ),
      IsUnit Z ∧ A⁻¹ * B = Z * diagonal (RCLike.ofReal ∘ d) * Z⁻¹ := by
  let H := (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹
  have hH : H.IsHermitian := isHermitian_inv_sqrt_mul_mul_inv_sqrt A hB
  let U : Matrix n n 𝕜 := hH.eigenvectorUnitary
  have hU_unit : IsUnit U := Unitary.isUnit_coe
  have hsqrt_unit : IsUnit (CFC.sqrt A) :=
    open scoped Matrix.Norms.L2Operator in hA.isStrictlyPositive.isUnit_cfcSqrt A
  have hinv_unit : IsUnit (CFC.sqrt A)⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hsqrt_unit
  let Z : Matrix n n 𝕜 := (CFC.sqrt A)⁻¹ * U
  have hZ_unit : IsUnit Z := hinv_unit.mul hU_unit
  have hU_inv : U⁻¹ = star U := Matrix.inv_eq_right_inv (Unitary.coe_mul_star_self _)
  have hZ_inv : Z⁻¹ = star U * CFC.sqrt A := by
    have hsqrt_det : IsUnit (CFC.sqrt A).det :=
      (Matrix.isUnit_iff_isUnit_det (CFC.sqrt A)).mp hsqrt_unit
    rw [Matrix.mul_inv_rev, hU_inv, Matrix.nonsing_inv_nonsing_inv _ hsqrt_det]
  refine ⟨Z, hH.eigenvalues, hZ_unit, ?_⟩
  rw [PosDef.inv_mul_eq_conj_hermitian hA B, hZ_inv]
  conv_lhs =>
    rw [show (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹ = H from rfl, hH.spectral_theorem,
      Unitary.conjStarAlgAut_apply]
  simp only [Z, U, Matrix.mul_assoc]

/-- For positive-definite `A` and Hermitian `B`, the spectrum of `A⁻¹ * B` coincides with the real
image of the spectrum of `(CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹`. -/
theorem PosDef.spectrum_inv_mul_eq_ofReal_image {𝕜 : Type*} [RCLike 𝕜] {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.IsHermitian) :
    spectrum 𝕜 (A⁻¹ * B) =
      RCLike.ofReal '' spectrum ℝ ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) := by
  have hsqrt_unit : IsUnit (CFC.sqrt A) :=
    open scoped Matrix.Norms.L2Operator in hA.isStrictlyPositive.isUnit_cfcSqrt A
  have hinv_unit : IsUnit (CFC.sqrt A)⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hsqrt_unit
  have hsqrt_det : IsUnit (CFC.sqrt A).det :=
    (Matrix.isUnit_iff_isUnit_det (CFC.sqrt A)).mp hsqrt_unit
  have hconj : A⁻¹ * B =
      ((hinv_unit.unit : Matrix n n 𝕜) *
        ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) *
        ((hinv_unit.unit⁻¹ : (Matrix n n 𝕜)ˣ) : Matrix n n 𝕜)) := by
    have hinv_eq : ((hinv_unit.unit⁻¹ : (Matrix n n 𝕜)ˣ) : Matrix n n 𝕜) = CFC.sqrt A := by
      simp [Matrix.nonsing_inv_nonsing_inv _ hsqrt_det]
    rw [hinv_eq]
    exact PosDef.inv_mul_eq_conj_hermitian hA B
  rw [hconj, spectrum.units_conjugate,
    (isHermitian_inv_sqrt_mul_mul_inv_sqrt A hB).spectrum_eq_image_range,
    (isHermitian_inv_sqrt_mul_mul_inv_sqrt A hB).spectrum_real_eq_range_eigenvalues]

/-- **Square-root reduction for primary matrix functions:** for positive-definite `A : Matrix n n ℂ`
and any `B : Matrix n n ℂ`,
`A * primaryFun U f (A⁻¹ * B) = CFC.sqrt A * primaryFun U f H * CFC.sqrt A` where
`H = (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹`. -/
theorem PosDef.mul_primaryFun_inv_mul_eq_sqrt_mul {U : Set ℂ} {f : ℂ → ℂ} {A : Matrix n n ℂ}
    (hA : A.PosDef) (B : Matrix n n ℂ) (hU : IsOpen U)
    (hspec : spectrum ℂ (A⁻¹ * B) ⊆ U) (hf : DifferentiableOn ℂ f U) :
    A * primaryFun U f (A⁻¹ * B) =
      CFC.sqrt A * primaryFun U f ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A := by
  have hsqrt_unit : IsUnit (CFC.sqrt A) :=
    open scoped Matrix.Norms.L2Operator in hA.isStrictlyPositive.isUnit_cfcSqrt A
  have hinv_unit : IsUnit (CFC.sqrt A)⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hsqrt_unit
  have hsqrt_det : IsUnit (CFC.sqrt A).det :=
    (Matrix.isUnit_iff_isUnit_det (CFC.sqrt A)).mp hsqrt_unit
  have hsqrt_sq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hspec_H : spectrum ℂ ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) ⊆ U := by
    have hconj : (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹ =
        ((hsqrt_unit.unit : Matrix n n ℂ) * (A⁻¹ * B) *
          ((hsqrt_unit.unit⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) := by
      have hinv_eq : ((hsqrt_unit.unit⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = (CFC.sqrt A)⁻¹ := by
        simp
      rw [hinv_eq]
      calc (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹
          = (CFC.sqrt A * (CFC.sqrt A)⁻¹) * ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hsqrt_det, Matrix.one_mul]
        _ = CFC.sqrt A * (((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹) * B) * (CFC.sqrt A)⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = CFC.sqrt A * (A⁻¹ * B) * (CFC.sqrt A)⁻¹ := by
            rw [← Matrix.mul_inv_rev, hsqrt_sq]
    rwa [hconj, spectrum.units_conjugate]
  have hinv_inv : ((CFC.sqrt A)⁻¹)⁻¹ = CFC.sqrt A := Matrix.nonsing_inv_nonsing_inv _ hsqrt_det
  have hconj_pf : primaryFun U f ((CFC.sqrt A)⁻¹ * ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) *
        ((CFC.sqrt A)⁻¹)⁻¹) =
      (CFC.sqrt A)⁻¹ * primaryFun U f ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) *
        ((CFC.sqrt A)⁻¹)⁻¹ :=
    primaryFun_conj hinv_unit hU hspec_H hf
  rw [hinv_inv] at hconj_pf
  calc A * primaryFun U f (A⁻¹ * B)
      = (CFC.sqrt A * CFC.sqrt A) *
          primaryFun U f ((CFC.sqrt A)⁻¹ * ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A) := by
        rw [hsqrt_sq, PosDef.inv_mul_eq_conj_hermitian hA B]
    _ = (CFC.sqrt A * CFC.sqrt A) *
          ((CFC.sqrt A)⁻¹ * primaryFun U f ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A) := by
        rw [hconj_pf]
    _ = CFC.sqrt A * (CFC.sqrt A * (CFC.sqrt A)⁻¹) *
          primaryFun U f ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A := by
        simp only [Matrix.mul_assoc]
    _ = CFC.sqrt A * primaryFun U f ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A := by
        rw [Matrix.mul_nonsing_inv _ hsqrt_det, Matrix.mul_one]

end PosDefReduction

/-! ## Concrete `Fin 2` witnesses -/

section Witnesses

open scoped ComplexOrder MatrixOrder

/-- Upper unitriangular similarity matrix `[[1, 1], [0, 1]]` for the diagonalizable witness. -/
private def diagWitnessZFin2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0

/-- Entrywise evaluation of `diagWitnessZFin2`. -/
private theorem diagWitnessZFin2_apply (i j : Fin 2) :
    diagWitnessZFin2 i j = if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0 := by
  rw [diagWitnessZFin2]; rfl

/-- Diagonalizable non-normal `2 × 2` matrix `Z * diag(2, 5) * Z⁻¹ = [[2, 3], [0, 5]]`. -/
private def diagWitnessFin2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 2 else if i = 0 ∧ j = 1 then 3 else if i = 1 ∧ j = 1 then 5 else 0

/-- Entrywise evaluation of `diagWitnessFin2`. -/
private theorem diagWitnessFin2_apply (i j : Fin 2) :
    diagWitnessFin2 i j =
      if i = 0 ∧ j = 0 then 2 else if i = 0 ∧ j = 1 then 3 else if i = 1 ∧ j = 1 then 5 else 0 := by
  rw [diagWitnessFin2]; rfl

/-- Invertibility of `diagWitnessZFin2`. -/
private theorem isUnit_diagWitnessZFin2 : IsUnit diagWitnessZFin2 := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : diagWitnessZFin2.det = 1 := by
    rw [Matrix.det_fin_two]
    simp [diagWitnessZFin2_apply]
  rw [hdet]
  exact isUnit_one

/-- Closed-form inverse of `diagWitnessZFin2`. -/
private theorem diagWitnessZFin2_inv :
    diagWitnessZFin2⁻¹ =
      Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 ∧ j = 1 then -1 else 0 := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, diagWitnessZFin2_apply]

/-- Diagonalization identity `diagWitnessFin2 = Z * diag(2, 5) * Z⁻¹`. -/
private theorem diagWitnessFin2_eq :
    diagWitnessFin2 = diagWitnessZFin2 * diagonal ![2, 5] * diagWitnessZFin2⁻¹ := by
  rw [diagWitnessZFin2_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, diagWitnessFin2_apply, diagWitnessZFin2_apply]
  norm_num

-- Diagonalizable non-normal `Fin 2` witness: `diagWitnessFin2` is non-normal, has spectrum
-- `{2, 5}`, and `primaryFun U f diagWitnessFin2` has `(0, 1)` entry `f 5 - f 2`.
example {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U) (h2 : (2 : ℂ) ∈ U) (h5 : (5 : ℂ) ∈ U)
    (hf : DifferentiableOn ℂ f U) :
    diagWitnessFin2 * diagWitnessFin2ᴴ ≠ diagWitnessFin2ᴴ * diagWitnessFin2 ∧
      spectrum ℂ diagWitnessFin2 = {2, 5} ∧
      primaryFun U f diagWitnessFin2 =
        diagWitnessZFin2 * diagonal (f ∘ ![2, 5]) * diagWitnessZFin2⁻¹ ∧
      primaryFun U f diagWitnessFin2 0 1 = f 5 - f 2 := by
  have hnn : diagWitnessFin2 * diagWitnessFin2ᴴ ≠ diagWitnessFin2ᴴ * diagWitnessFin2 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      diagWitnessFin2_apply] at h00
    norm_num [Complex.ext_iff] at h00
  have hspec : spectrum ℂ diagWitnessFin2 = {2, 5} := by
    rw [diagWitnessFin2_eq]
    have hconj := spectrum.units_conjugate (R := ℂ) (a := diagonal (![(2 : ℂ), 5]))
      (u := isUnit_diagWitnessZFin2.unit)
    have hinv_u : ((isUnit_diagWitnessZFin2.unit⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :
        Matrix (Fin 2) (Fin 2) ℂ) = diagWitnessZFin2⁻¹ := by
      simp [Matrix.nonsing_inv_eq_ringInverse]
    rw [hinv_u] at hconj
    change spectrum ℂ (diagWitnessZFin2 * diagonal ![2, 5] * diagWitnessZFin2⁻¹) =
      spectrum ℂ (diagonal ![2, 5]) at hconj
    rw [hconj, spectrum_diagonal]
    ext z
    simp only [Set.mem_range, Fin.exists_fin_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hd : ∀ i : Fin 2, (![(2 : ℂ), 5] i) ∈ U := fun i ↦ by fin_cases i <;> assumption
  have hpf := primaryFun_eq_conj_diagonal isUnit_diagWitnessZFin2 diagWitnessFin2_eq hU hd hf
  have h01 : primaryFun U f diagWitnessFin2 0 1 = f 5 - f 2 := by
    rw [hpf, diagWitnessZFin2_inv]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply]
    simp [diagWitnessZFin2_apply]
    ring
  exact ⟨hnn, hspec, hpf, h01⟩

/-- Nilpotent `2 × 2` Jordan block `[[0, 1], [0, 0]]`. -/
private def jordanBlockFin2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Entrywise evaluation of `jordanBlockFin2`. -/
private theorem jordanBlockFin2_apply (i j : Fin 2) :
    jordanBlockFin2 i j = if i = 0 ∧ j = 1 then 1 else 0 := by
  rw [jordanBlockFin2]; rfl

/-- Nilpotence of `jordanBlockFin2`: `jordanBlockFin2 ^ 2 = 0`. -/
private theorem jordanBlockFin2_sq : jordanBlockFin2 ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, jordanBlockFin2_apply]

/-- Spectrum of `jordanBlockFin2`: `spectrum ℂ jordanBlockFin2 = {0}`. -/
private theorem spectrum_jordanBlockFin2 : spectrum ℂ jordanBlockFin2 = {0} := by
  ext z
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one (A := Matrix (Fin 2) (Fin 2) ℂ),
    Matrix.isUnit_iff_isUnit_det]
  have hdet : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - jordanBlockFin2).det = z * z := by
    rw [Matrix.det_fin_two]
    simp [jordanBlockFin2_apply]
  rw [hdet, isUnit_iff_ne_zero, mul_self_ne_zero, not_not, Set.mem_singleton_iff]

-- Non-diagonalizable Jordan-block `Fin 2` witness: `jordanBlockFin2` is nilpotent with
-- spectrum `{0}`, is not diagonalizable, and satisfies
-- `primaryFun U f jordanBlockFin2 = f 0 • 1 + deriv f 0 • jordanBlockFin2` (in particular
-- `primaryFun Set.univ Complex.exp jordanBlockFin2 = 1 + jordanBlockFin2`).
example {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) (hf : DifferentiableOn ℂ f U) :
    jordanBlockFin2 ^ 2 = 0 ∧
      spectrum ℂ jordanBlockFin2 = {0} ∧
      (¬ ∃ (Z : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℂ),
        IsUnit Z ∧ jordanBlockFin2 = Z * diagonal d * Z⁻¹) ∧
      primaryFun U f jordanBlockFin2 = f 0 • 1 + deriv f 0 • jordanBlockFin2 ∧
      primaryFun Set.univ Complex.exp jordanBlockFin2 = (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        jordanBlockFin2 := by
  have hJ2 : jordanBlockFin2 ^ 2 = 0 := jordanBlockFin2_sq
  have hspec : spectrum ℂ jordanBlockFin2 = {0} := spectrum_jordanBlockFin2
  have hnot_diag : ¬ ∃ (Z : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℂ),
      IsUnit Z ∧ jordanBlockFin2 = Z * diagonal d * Z⁻¹ := by
    rintro ⟨Z, d, hZ, hEq⟩
    have hspec_d : spectrum ℂ (diagonal d) = {0} := by
      have hconj := spectrum.units_conjugate (R := ℂ) (a := diagonal d) (u := hZ.unit)
      have hinv_u : ((hZ.unit⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :
          Matrix (Fin 2) (Fin 2) ℂ) = Z⁻¹ := by
        simp [Matrix.nonsing_inv_eq_ringInverse]
      rw [hinv_u] at hconj
      change spectrum ℂ (Z * diagonal d * Z⁻¹) = spectrum ℂ (diagonal d) at hconj
      rw [← hEq, hspec] at hconj
      exact hconj.symm
    have hd0 : d = 0 := by
      ext i
      have hi : d i ∈ ({0} : Set ℂ) := by
        rw [← hspec_d, spectrum_diagonal]
        exact ⟨i, rfl⟩
      exact Set.mem_singleton_iff.mp hi
    have hdiag0 : diagonal (0 : Fin 2 → ℂ) = 0 := by ext; simp
    rw [hd0, hdiag0, Matrix.mul_zero, Matrix.zero_mul] at hEq
    have h01 := congrFun (congrFun hEq 0) 1
    simp [jordanBlockFin2_apply] at h01
  have hformula : ∀ {V : Set ℂ} {φ : ℂ → ℂ}, IsOpen V → (0 : ℂ) ∈ V →
      DifferentiableOn ℂ φ V →
      primaryFun V φ jordanBlockFin2 = φ 0 • 1 + deriv φ 0 • jordanBlockFin2 := by
    intro V φ hV h0V hφV
    have hd1 : DifferentiableOn ℂ (dslope φ 0) V :=
      (Complex.differentiableOn_dslope (hV.mem_nhds h0V)).mpr hφV
    have hd2 : DifferentiableOn ℂ (dslope (dslope φ 0) 0) V :=
      (Complex.differentiableOn_dslope (hV.mem_nhds h0V)).mpr hd1
    have hexp : Set.EqOn φ (fun z ↦ (φ 0 + deriv φ 0 * id z) +
        z ^ 2 * dslope (dslope φ 0) 0 z) V := fun z _ ↦ by
      have h1 := sub_smul_dslope φ 0 z
      have h2 := sub_smul_dslope (dslope φ 0) 0 z
      simp only [sub_zero, smul_eq_mul, dslope_same, id_eq] at h1 h2 ⊢
      linear_combination -h1 - z * h2
    have hlin : DifferentiableOn ℂ (fun z : ℂ ↦ φ 0 + deriv φ 0 * id z) V :=
      (differentiableOn_const _).fun_add (differentiableOn_id.const_mul _)
    have hsq : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ 2) V := (differentiable_pow 2).differentiableOn
    have hJV : spectrum ℂ jordanBlockFin2 ⊆ V := hspec ▸ Set.singleton_subset_iff.mpr h0V
    rw [primaryFun_congr hV hJV hexp, primaryFun_add hV hJV hlin (hsq.fun_mul hd2),
      primaryFun_add hV hJV (differentiableOn_const _) (differentiableOn_id.const_mul _),
      primaryFun_const (φ 0) hV hJV, primaryFun_smul, primaryFun_id hV hJV,
      primaryFun_mul hV hJV hsq hd2, primaryFun_pow hV hJV 2, hJ2, Matrix.zero_mul, add_zero]
  have hpf := hformula hU h0 hf
  have hexp_J : primaryFun Set.univ Complex.exp jordanBlockFin2 =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) + jordanBlockFin2 := by
    rw [hformula isOpen_univ (Set.mem_univ 0) Complex.differentiable_exp.differentiableOn,
      Complex.exp_zero, one_smul, Complex.deriv_exp, Complex.exp_zero, one_smul]
  exact ⟨hJ2, hspec, hnot_diag, hpf, hexp_J⟩

/-- Diagonal positive-definite `2 × 2` matrix `diag(1, 2)` for the non-commuting dual witness. -/
private def dualWitnessAFin2 : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![1, 2]

/-- Entrywise evaluation of `dualWitnessAFin2`. -/
private theorem dualWitnessAFin2_apply (i j : Fin 2) :
    dualWitnessAFin2 i j = diagonal (![(1 : ℂ), 2]) i j := by
  rw [dualWitnessAFin2]

/-- Symmetric positive-definite `2 × 2` matrix `[[2, 1], [1, 1]]` not commuting with
`dualWitnessAFin2`. -/
private def dualWitnessBFin2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 2 else 1) else 1

/-- Entrywise evaluation of `dualWitnessBFin2`. -/
private theorem dualWitnessBFin2_apply (i j : Fin 2) :
    dualWitnessBFin2 i j = if i = j then (if i = 0 then 2 else 1) else 1 := by
  rw [dualWitnessBFin2]; rfl

-- Non-commuting dual-identity `Fin 2` witness: `dualWitnessAFin2` and `dualWitnessBFin2`
-- are invertible positive-definite matrices that do not commute (`A * B ≠ B * A` and
-- `A⁻¹ * B ≠ B⁻¹ * A`), satisfying the dual identity
-- `A * primaryFun U f (A⁻¹ * B) = B * primaryFun {z | z ≠ 0 ∧ z⁻¹ ∈ U} (dualScalar f) (B⁻¹ * A)`
-- and the square-root Hermitian similarity reduction.
example {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hspec : spectrum ℂ (dualWitnessAFin2⁻¹ * dualWitnessBFin2) ⊆ U)
    (hf : DifferentiableOn ℂ f U) :
    IsUnit dualWitnessAFin2 ∧ IsUnit dualWitnessBFin2 ∧
      dualWitnessAFin2.PosDef ∧ dualWitnessBFin2.IsHermitian ∧
      dualWitnessAFin2 * dualWitnessBFin2 ≠ dualWitnessBFin2 * dualWitnessAFin2 ∧
      dualWitnessAFin2⁻¹ * dualWitnessBFin2 ≠ dualWitnessBFin2⁻¹ * dualWitnessAFin2 ∧
      dualWitnessAFin2 * primaryFun U f (dualWitnessAFin2⁻¹ * dualWitnessBFin2) =
        dualWitnessBFin2 *
          primaryFun {z : ℂ | z ≠ 0 ∧ z⁻¹ ∈ U} (dualScalar f)
            (dualWitnessBFin2⁻¹ * dualWitnessAFin2) ∧
      dualWitnessAFin2 * primaryFun U f (dualWitnessAFin2⁻¹ * dualWitnessBFin2) =
        CFC.sqrt dualWitnessAFin2 *
          primaryFun U f ((CFC.sqrt dualWitnessAFin2)⁻¹ * dualWitnessBFin2 *
            (CFC.sqrt dualWitnessAFin2)⁻¹) * CFC.sqrt dualWitnessAFin2 := by
  have hA_unit : IsUnit dualWitnessAFin2 := by
    rw [Matrix.isUnit_iff_isUnit_det, dualWitnessAFin2, Matrix.det_diagonal]
    simp [Fin.prod_univ_two, isUnit_iff_ne_zero]
  have hB_unit : IsUnit dualWitnessBFin2 := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp [dualWitnessBFin2_apply]; norm_num
  have hA_pos : dualWitnessAFin2.PosDef := by
    rw [dualWitnessAFin2, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hB_herm : dualWitnessBFin2.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [dualWitnessBFin2_apply]
  have hnc1 : dualWitnessAFin2 * dualWitnessBFin2 ≠ dualWitnessBFin2 * dualWitnessAFin2 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, dualWitnessAFin2_apply,
      dualWitnessBFin2_apply] at h01
  have hnc2 : dualWitnessAFin2⁻¹ * dualWitnessBFin2 ≠ dualWitnessBFin2⁻¹ * dualWitnessAFin2 := by
    intro h
    have hAinv : dualWitnessAFin2⁻¹ = diagonal ![1, 2⁻¹] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, dualWitnessAFin2_apply]
    have hBinv : dualWitnessBFin2⁻¹ =
        Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then 1 else 2) else -1 := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, dualWitnessBFin2_apply] <;> norm_num
    have h01 := congrFun (congrFun h 0) 1
    rw [hAinv, hBinv] at h01
    simp [Matrix.mul_apply, Fin.sum_univ_two, dualWitnessAFin2_apply,
      dualWitnessBFin2_apply] at h01
    norm_num at h01
  exact ⟨hA_unit, hB_unit, hA_pos, hB_herm, hnc1, hnc2,
    mul_primaryFun_inv_mul_eq_mul_primaryFun_dualScalar hA_unit hB_unit hU hspec hf,
    PosDef.mul_primaryFun_inv_mul_eq_sqrt_mul hA_pos dualWitnessBFin2 hU hspec hf⟩

end Witnesses

end PaperLib.Matrix

end
