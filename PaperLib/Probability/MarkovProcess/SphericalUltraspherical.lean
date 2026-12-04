module

public import PaperLib.Analysis.MvPolynomial.ZonalHarmonicGeneral
public import PaperLib.Geometry.Riemannian.SphereExitTime.Coordinates

import PaperLib.Analysis.MvPolynomial.CircleZonal
import PaperLib.Geometry.Riemannian.SphereLaplacian
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Geometry.Sphere.LinearIsometry

/-!
# Spherical Harmonics Eigenvalues, Two-Point Transitivity, and Ultraspherical Radial Polynomials

Standard Lean axioms spectral and polynomial infrastructure for the heat kernel on the `d`-sphere
`S^d = Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1` (`d : ℕ`):

1. **Eigenvalues and dimension bounds**:
   `PaperLib.ProbabilityTheory.sphericalEigenvalue d k := k * (k + d - 1)`,
   with nonnegativity, positivity for `1 ≤ d, 1 ≤ k`, quadratic lower bound `k² / 2 ≤ λ_{d, k}`
   (`2 ≤ k`), shift identity `λ_{d, k + 1} = λ_{d + 2, k} + d`, `d = 0` harmonic vanishing for
   `2 ≤ k`, and general harmonic dimension bounds `dim Y_k(S^d) ≤ (d + k).choose d ≤ (k + 1)^d`.
2. **Two-point orthogonal transitivity**: any pairs `(x₁, y₁)` and `(x₂, y₂)` on a unit sphere
   with `⟪x₁, y₁⟫ = ⟪x₂, y₂⟫` are conjugate under a single ambient linear isometry
   (`PaperLib.ProbabilityTheory.exists_linearIsometryEquiv_sphere_eq_of_inner_eq`).
3. **Normalized ultraspherical radial polynomials**:
   `PaperLib.ProbabilityTheory.sphericalZonalCoeff` and
   `PaperLib.ProbabilityTheory.sphericalZonalPoly`, satisfying the ultraspherical ODE
   `(1 - s²) p_{d, k}''(s) - d s p_{d, k}'(s) = -λ_{d, k} p_{d, k}(s)`, the coefficient growth
   bound `|a_{d, k, j}| ≤ (dim Y_k(S^d)) * 2 ^ (4k + d)`, the exact derivative-shift identity
   `p'_{d, k + 1} = (d + 1) * p_{d + 2, k}`, and the zonal harmonic identification
   `Z_k(y, x) = p_{d, k}(⟪x, y⟫)` for all `1 ≤ d`.

## Main definitions

* `PaperLib.ProbabilityTheory.sphericalEigenvalue`,
  `PaperLib.ProbabilityTheory.sphericalZonalCoeff`,
  `PaperLib.ProbabilityTheory.sphericalZonalPoly`.

## Main results

* `PaperLib.ProbabilityTheory.sphericalEigenvalue_def`,
  `PaperLib.ProbabilityTheory.sphericalEigenvalue_nonneg`,
  `PaperLib.ProbabilityTheory.sphericalEigenvalue_pos`,
  `PaperLib.ProbabilityTheory.sphericalEigenvalue_ge_half_sq`,
  `PaperLib.ProbabilityTheory.sphericalEigenvalue_add_two`.
* `PaperLib.ProbabilityTheory.finrank_harmonicSubmodule_fin_one`,
  `PaperLib.ProbabilityTheory.finrank_harmonicSubmodule_le_choose`,
  `PaperLib.ProbabilityTheory.finrank_harmonicSubmodule_le_pow`,
  `PaperLib.ProbabilityTheory.zonalHarmonic_fin_one_eq_zero`.
* `PaperLib.ProbabilityTheory.exists_linearIsometryEquiv_sphere_eq_of_inner_eq`.
* `PaperLib.ProbabilityTheory.sphericalZonalPoly_ode`,
  `PaperLib.ProbabilityTheory.abs_sphericalZonalCoeff_le`,
  `PaperLib.ProbabilityTheory.derivative_sphericalZonalPoly_succ`,
  `PaperLib.ProbabilityTheory.zonalHarmonic_eq_eval_sphericalZonalPoly`.

## References

* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  Mathematical Series, vol. 32, Princeton University Press, 1972
  (DOI: `10.1515/9781400883899`).
* I. Chavel, *Eigenvalues in Riemannian Geometry*, Pure and Applied Mathematics, vol. 115,
  Academic Press, 1984 (DOI: `10.1016/s0079-8169(08)x6051-9`).
* G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Encyclopedia of Mathematics and its
  Applications, vol. 71, Cambridge University Press, 1999 (DOI: `10.1017/cbo9781107325937`).
-/

public section

noncomputable section

open MeasureTheory Metric Module Polynomial ProbabilityTheory Set TauCeti
open scoped ContDiff Manifold Polynomial Real RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### 1. Spherical Laplace–Beltrami Eigenvalues and Dimension Bounds -/

/-- Spherical Laplace–Beltrami eigenvalue magnitude $\lambda_{d, k} = k (k + d - 1)$ on
$\mathbb{S}^d \subset \mathbb{R}^{d+1}$. -/
@[expose] def sphericalEigenvalue (d k : ℕ) : ℝ :=
  (k : ℝ) * ((k : ℝ) + (d : ℝ) - 1)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.sphericalEigenvalue`. -/
theorem sphericalEigenvalue_def (d k : ℕ) :
    sphericalEigenvalue d k = (k : ℝ) * ((k : ℝ) + (d : ℝ) - 1) := rfl

@[simp, grind =] theorem sphericalEigenvalue_zero_right (d : ℕ) :
    sphericalEigenvalue d 0 = 0 := by
  simp [sphericalEigenvalue_def]

@[simp, grind =] theorem sphericalEigenvalue_zero_one :
    sphericalEigenvalue 0 1 = 0 := by
  simp [sphericalEigenvalue_def]

/-- Nonnegativity of `sphericalEigenvalue d k` for all `d, k : ℕ`. -/
theorem sphericalEigenvalue_nonneg (d k : ℕ) : 0 ≤ sphericalEigenvalue d k := by
  rw [sphericalEigenvalue_def]
  rcases k with _ | k
  · simp
  · have hkd : (0 : ℝ) ≤ (k + 1 : ℕ) + (d : ℝ) - 1 := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) d]
    exact mul_nonneg (Nat.cast_nonneg _) hkd

/-- Strict positivity of `sphericalEigenvalue d k` when `1 ≤ d` and `1 ≤ k`. -/
theorem sphericalEigenvalue_pos {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    0 < sphericalEigenvalue d k := by
  rw [sphericalEigenvalue_def]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact mul_pos (by linarith) (by linarith)

/-- Quadratic lower bound `k² / 2 ≤ λ_{d, k}` for all `d : ℕ` and `2 ≤ k`. -/
theorem sphericalEigenvalue_ge_half_sq (d : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ 2 / 2 ≤ sphericalEigenvalue d k := by
  rw [sphericalEigenvalue_def]
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hd' : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

/-- Degree-dimension shift identity: `λ_{d, k + 1} = λ_{d + 2, k} + d`. -/
theorem sphericalEigenvalue_add_two (d k : ℕ) :
    sphericalEigenvalue d (k + 1) = sphericalEigenvalue (d + 2) k + (d : ℝ) := by
  simp only [sphericalEigenvalue_def, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- On `S⁰ ⊂ ℝ¹`, `finrank ℝ (harmonicSubmodule (Fin 1) ℝ k)` equals `1` for `k ≤ 1` and `0` for
`2 ≤ k`. -/
theorem finrank_harmonicSubmodule_fin_one (k : ℕ) :
    Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 1) ℝ k) =
      if k ≤ 1 then 1 else 0 := by
  rcases k with _ | _ | e
  · simp [MvPolynomial.finrank_harmonicSubmodule_of_le_one]
  · simp [MvPolynomial.finrank_harmonicSubmodule_of_le_one]
  · rw [MvPolynomial.finrank_harmonicSubmodule_add_two, Fintype.card_fin]
    have hm (m : ℕ) : (1 : ℕ).multichoose m = 1 := by
      rw [Nat.multichoose_eq]
      simp
    rw [hm (e + 2), hm e, Nat.sub_self]
    simp

/-- On `S⁰ ⊂ ℝ¹`, every zonal harmonic of degree `2 ≤ k` vanishes identically. -/
theorem zonalHarmonic_fin_one_eq_zero {k : ℕ} (hk : 2 ≤ k)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    (MvPolynomial.zonalHarmonic k ξ : C(sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, ℝ)) = 0 := by
  have hzero : Module.finrank ℝ (MvPolynomial.sphericalHarmonicSubmodule (Fin 1) k) = 0 := by
    rw [MvPolynomial.finrank_sphericalHarmonicSubmodule, finrank_harmonicSubmodule_fin_one,
      ite_eq_right (by omega)]
  have hbot : MvPolynomial.sphericalHarmonicSubmodule (Fin 1) k = ⊥ :=
    Submodule.finrank_eq_zero.mp hzero
  exact (Submodule.mem_bot ℝ).mp (hbot ▸ (MvPolynomial.zonalHarmonic k ξ).2)

/-- General harmonic dimension bound: `dim Y_k(S^d) ≤ (d + k).choose d` for all `d, k : ℕ`. -/
theorem finrank_harmonicSubmodule_le_choose (d k : ℕ) :
    Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ k) ≤ (d + k).choose d := by
  rcases k with _ | _ | e
  · simp [MvPolynomial.finrank_harmonicSubmodule_of_le_one]
  · simp [MvPolynomial.finrank_harmonicSubmodule_of_le_one]
  · rw [MvPolynomial.finrank_harmonicSubmodule_add_two, Fintype.card_fin, Nat.multichoose_eq,
      show d + 1 + (e + 2) - 1 = d + (e + 2) by omega, Nat.choose_symm_add]
    exact Nat.sub_le _ _

/-- Polynomial growth bound: `(d + k).choose d ≤ (k + 1) ^ d` for all `d, k : ℕ`. -/
theorem choose_add_le_succ_pow (d k : ℕ) : (d + k).choose d ≤ (k + 1) ^ d := by
  have hprod_fac : ∀ m : ℕ, (m.factorial : ℝ) = ∏ i ∈ Finset.range m, ((i + 1 : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, ih]
      ring
  have hreal : ((d + k).choose d : ℝ) ≤ ((k + 1 : ℝ)) ^ d := by
    have hfac : ((d + k).choose d : ℝ) =
        ∏ i ∈ Finset.range d, (((k + 1 + i : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)) := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose (d + k) d
      have hdesc_cast : ((d + k).descFactorial d : ℝ) =
          ((d.factorial : ℕ) : ℝ) * ((d + k).choose d : ℝ) := by exact_mod_cast hdesc
      have hprod_desc : ((d + k).descFactorial d : ℝ) =
          ∏ i ∈ Finset.range d, ((k + 1 + i : ℕ) : ℝ) := by
        rw [Nat.add_comm d k, Nat.descFactorial_eq_prod_range]
        have hperm : ∏ i ∈ Finset.range d, (k + d - i) =
            ∏ i ∈ Finset.range d, (k + 1 + i) := by
          rw [← Finset.prod_range_reflect (fun i ↦ k + 1 + i) d]
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hid : i < d := Finset.mem_range.mp hi
          omega
        exact_mod_cast hperm
      have hfac_ne : (d.factorial : ℝ) ≠ 0 := by positivity
      rw [Finset.prod_div_distrib, ← hprod_desc, ← hprod_fac d, hdesc_cast]
      field_simp [hfac_ne]
    have hpow : ((k + 1 : ℝ)) ^ d = ∏ _i ∈ Finset.range d, (k + 1 : ℝ) := by simp
    rw [hfac, hpow]
    refine Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) i]
  exact_mod_cast hreal

/-- Polynomial growth bound on spherical harmonic dimension:
`dim Y_k(S^d) ≤ (k + 1) ^ d` for all `d, k : ℕ`. -/
theorem finrank_harmonicSubmodule_le_pow (d k : ℕ) :
    Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ k) ≤ (k + 1) ^ d :=
  (finrank_harmonicSubmodule_le_choose d k).trans (choose_add_le_succ_pow d k)

/-! ### 2. Two-Point Orthogonal Transitivity on Unit Spheres -/

/-- **Two-point `O(E)` transitivity on unit spheres**: if `x₁, y₁, x₂, y₂` lie on the unit sphere
of a real inner product space `E` and satisfy `⟪x₁, y₁⟫ = ⟪x₂, y₂⟫`, then there exists a linear
isometry `U : E ≃ₗᵢ[ℝ] E` mapping `x₁ ↦ x₂` and `y₁ ↦ y₂`. -/
theorem exists_linearIsometryEquiv_sphere_eq_of_inner_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x₁ y₁ x₂ y₂ : sphere (0 : E) 1}
    (hinner : ⟪(x₁ : E), (y₁ : E)⟫ = ⟪(x₂ : E), (y₂ : E)⟫) :
    ∃ U : E ≃ₗᵢ[ℝ] E, U.unitSphereEquiv x₁ = x₂ ∧ U.unitSphereEquiv y₁ = y₂ := by
  let U₁ : E ≃ₗᵢ[ℝ] E := (ℝ ∙ ((x₁ : E) - (x₂ : E)))ᗮ.reflection
  have hx₁ : U₁ (x₁ : E) = (x₂ : E) := by
    simpa [U₁] using Submodule.reflection_sub
      ((norm_eq_of_mem_sphere x₁).trans (norm_eq_of_mem_sphere x₂).symm)
  let z₁ : E := U₁ (y₁ : E)
  have hz₁_norm : ‖z₁‖ = 1 := by
    simp [z₁]
  let U₂ : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (z₁ - (y₂ : E)))ᗮ.reflection
  have hx₂_mem : (x₂ : E) ∈ (ℝ ∙ (z₁ - (y₂ : E)))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
    have hxz : ⟪z₁, (x₂ : E)⟫ = ⟪(y₂ : E), (x₂ : E)⟫ := by
      calc ⟪z₁, (x₂ : E)⟫
          = ⟪U₁ (y₁ : E), U₁ (x₁ : E)⟫ := by rw [← hx₁]
        _ = ⟪(y₁ : E), (x₁ : E)⟫ := U₁.inner_map_map _ _
        _ = ⟪(x₁ : E), (y₁ : E)⟫ := real_inner_comm _ _
        _ = ⟪(x₂ : E), (y₂ : E)⟫ := hinner
        _ = ⟪(y₂ : E), (x₂ : E)⟫ := real_inner_comm _ _
    rw [inner_smul_left, inner_sub_left, hxz, sub_self, starRingEnd_apply, star_trivial,
      mul_zero]
  have hx₂ : U₂ (x₂ : E) = (x₂ : E) := Submodule.reflection_mem_subspace_eq_self hx₂_mem
  have hy₂ : U₂ z₁ = (y₂ : E) := by
    simpa [U₂] using Submodule.reflection_sub (hz₁_norm.trans (norm_eq_of_mem_sphere y₂).symm)
  refine ⟨U₁.trans U₂, Subtype.ext ?_, Subtype.ext ?_⟩
  · simp [hx₁, hx₂]
  · simp [z₁, hy₂]

/-! ### 3. Normalized Ultraspherical Polynomials and Zonal Harmonic Identification -/

/-- Taylor coefficients around `u = (1 - s) / 2` of the normalized ultraspherical polynomial
`sphericalZonalPoly d k`:
`a_{d, k, 0} = dim Y_k(S^d)` and
`a_{d, k, j + 1} = -2 (k - j)(k + j + d - 1) / ((j + 1)(2j + d)) * a_{d, k, j}`. -/
@[expose] def sphericalZonalCoeff (d k : ℕ) : ℕ → ℝ
  | 0 => (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ k) : ℝ)
  | j + 1 =>
      -(2 * ((k : ℝ) - (j : ℝ)) * ((k : ℝ) + (j : ℝ) + (d : ℝ) - 1) /
        (((j : ℝ) + 1) * (2 * (j : ℝ) + (d : ℝ)))) * sphericalZonalCoeff d k j

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.sphericalZonalCoeff` at `0`. -/
theorem sphericalZonalCoeff_zero (d k : ℕ) :
    sphericalZonalCoeff d k 0 =
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ k) : ℝ) :=
  rfl

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.sphericalZonalCoeff` at `j + 1`. -/
theorem sphericalZonalCoeff_succ (d k j : ℕ) :
    sphericalZonalCoeff d k (j + 1) =
      -(2 * ((k : ℝ) - (j : ℝ)) * ((k : ℝ) + (j : ℝ) + (d : ℝ) - 1) /
        (((j : ℝ) + 1) * (2 * (j : ℝ) + (d : ℝ)))) * sphericalZonalCoeff d k j :=
  rfl

/-- Vanishing of `sphericalZonalCoeff d k j` above degree `k`. -/
theorem sphericalZonalCoeff_eq_zero_of_gt (d k : ℕ) :
    ∀ {j : ℕ}, k < j → sphericalZonalCoeff d k j = 0
  | 0, h => by omega
  | j + 1, h => by
    rw [sphericalZonalCoeff_succ]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp h) with rfl | hgt
    · simp
    · rw [sphericalZonalCoeff_eq_zero_of_gt d k hgt, mul_zero]

/-- Two-term recurrence relation in product form for `sphericalZonalCoeff d k` (`1 ≤ d`). -/
theorem sphericalZonalCoeff_recurrence {d : ℕ} (hd : 1 ≤ d) (k j : ℕ) :
    (((j : ℝ) + 1) * (2 * (j : ℝ) + (d : ℝ))) * sphericalZonalCoeff d k (j + 1) =
      -(2 * ((k : ℝ) - (j : ℝ)) * ((k : ℝ) + (j : ℝ) + (d : ℝ) - 1)) *
        sphericalZonalCoeff d k j := by
  have hden : (((j : ℝ) + 1) * (2 * (j : ℝ) + (d : ℝ))) ≠ 0 := by
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  rw [sphericalZonalCoeff_succ]
  field_simp [hden]

/-- Normalized ultraspherical polynomial
$p_{d, k}(s) = \sum_{j=0}^k a_{d, k, j} ((1 - s) / 2)^j$.
For $d \ge 1$, this equals the univariate polynomial factor of the degree-$k$ zonal harmonic on
$\mathbb{S}^d$. -/
@[expose] def sphericalZonalPoly (d k : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (k + 1),
    Polynomial.C (sphericalZonalCoeff d k j) *
      (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)) ^ j

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.sphericalZonalPoly`. -/
theorem sphericalZonalPoly_def (d k : ℕ) :
    sphericalZonalPoly d k =
      ∑ j ∈ Finset.range (k + 1),
        Polynomial.C (sphericalZonalCoeff d k j) *
          (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)) ^ j :=
  rfl

/-- Evaluation of `sphericalZonalPoly d k` at `1` equals `dim Y_k(S^d)`. -/
@[simp] theorem eval_one_sphericalZonalPoly (d k : ℕ) :
    (sphericalZonalPoly d k).eval 1 =
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ k) : ℝ) := by
  rw [sphericalZonalPoly_def, Polynomial.eval_finsetSum, Finset.sum_range_succ']
  simp [sphericalZonalCoeff_zero]

/-- Degree bound `(sphericalZonalPoly d k).natDegree ≤ k`. -/
theorem natDegree_sphericalZonalPoly_le (d k : ℕ) :
    (sphericalZonalPoly d k).natDegree ≤ k := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hlin : (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_pow_le).trans ((Nat.mul_le_mul_left j hlin).trans (by simpa using hjk)))

/-- Inductive binomial coefficient bound for `sphericalZonalCoeff d k j` (`1 ≤ d`). -/
theorem abs_sphericalZonalCoeff_le_choose {d : ℕ} (hd : 1 ≤ d) (k j : ℕ) :
    |sphericalZonalCoeff d k j| ≤
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ k) : ℝ) *
        (k.choose j : ℝ) * (2 : ℝ) ^ j * ((k + d + j).choose j : ℝ) := by
  induction j with
  | zero =>
    rw [sphericalZonalCoeff_zero, abs_of_nonneg (Nat.cast_nonneg _)]
    simp
  | succ j ih =>
    by_cases hjk : k ≤ j
    · have hkgt : k < j + 1 := Nat.lt_succ_of_le hjk
      rw [sphericalZonalCoeff_eq_zero_of_gt d k hkgt, abs_zero]
      positivity
    · have hjk_lt : j < k := lt_of_not_ge hjk
      have hhd : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hk_sub : (0 : ℝ) ≤ (k : ℝ) - (j : ℝ) := by
        have hk1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk_lt
        linarith
      have hnum : |2 * ((k : ℝ) - (j : ℝ)) * ((k : ℝ) + (j : ℝ) + (d : ℝ) - 1) /
          (((j : ℝ) + 1) * (2 * (j : ℝ) + (d : ℝ)))| ≤
          ((k - j : ℕ) : ℝ) / ((j : ℝ) + 1) * 2 *
            (((k + d + j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
        have hpos_num : 0 ≤ 2 * ((k : ℝ) - (j : ℝ)) * ((k : ℝ) + (j : ℝ) + (d : ℝ) - 1) := by
          have : (0 : ℝ) ≤ (k : ℝ) + (j : ℝ) + (d : ℝ) - 1 := by linarith
          positivity
        have hpos_den : 0 < (((j : ℝ) + 1) * (2 * (j : ℝ) + (d : ℝ))) := by positivity
        rw [abs_of_nonneg (div_nonneg hpos_num hpos_den.le), Nat.cast_sub hjk_lt.le]
        have h1 : (k : ℝ) + (j : ℝ) + (d : ℝ) - 1 ≤ (k + d + j + 1 : ℕ) := by
          push_cast; linarith
        have h2 : ((j + 1 : ℕ) : ℝ) ≤ 2 * (j : ℝ) + (d : ℝ) := by
          push_cast; linarith
        calc 2 * ((k : ℝ) - (j : ℝ)) * ((k : ℝ) + (j : ℝ) + (d : ℝ) - 1) /
              (((j : ℝ) + 1) * (2 * (j : ℝ) + (d : ℝ)))
            ≤ 2 * ((k : ℝ) - (j : ℝ)) * ((k + d + j + 1 : ℕ) : ℝ) /
                (((j : ℝ) + 1) * ((j + 1 : ℕ) : ℝ)) := by
              gcongr
          _ = ((k : ℝ) - (j : ℝ)) / ((j : ℝ) + 1) * 2 *
                (((k + d + j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
              push_cast; field_simp
      have hchoose1 : (k.choose (j + 1) : ℝ) =
          (k.choose j : ℝ) * (((k - j : ℕ) : ℝ) / ((j : ℝ) + 1)) := by
        have h : k.choose (j + 1) * (j + 1) = k.choose j * (k - j) :=
          Nat.choose_succ_right_eq k j
        have h' : (k.choose (j + 1) : ℝ) * ((j : ℝ) + 1) =
            (k.choose j : ℝ) * ((k - j : ℕ) : ℝ) := by exact_mod_cast h
        rw [← mul_div_assoc, eq_div_iff (by positivity)]
        linarith
      have hchoose2 : ((k + d + (j + 1)).choose (j + 1) : ℝ) =
          ((k + d + j).choose j : ℝ) * (((k + d + j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
        have h := Nat.add_one_mul_choose_eq (k + d + j) j
        have h' : ((k + d + (j + 1)).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
            ((k + d + j + 1 : ℕ) : ℝ) * ((k + d + j).choose j : ℝ) := by
          rw [show k + d + j + 1 = k + d + (j + 1) by omega]
          exact_mod_cast h.symm
        rw [← mul_div_assoc, eq_div_iff (by positivity)]
        linarith
      rw [sphericalZonalCoeff_succ, abs_mul, abs_neg]
      calc |2 * ((k : ℝ) - (j : ℝ)) * ((k : ℝ) + (j : ℝ) + (d : ℝ) - 1) /
              (((j : ℝ) + 1) * (2 * (j : ℝ) + (d : ℝ)))| * |sphericalZonalCoeff d k j|
          ≤ (((k - j : ℕ) : ℝ) / ((j : ℝ) + 1) * 2 *
              (((k + d + j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ))) *
              ((Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ k) : ℝ) *
                (k.choose j : ℝ) * (2 : ℝ) ^ j * ((k + d + j).choose j : ℝ)) :=
            mul_le_mul hnum ih (abs_nonneg _) (by positivity)
        _ = (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ k) : ℝ) *
              (k.choose (j + 1) : ℝ) * (2 : ℝ) ^ (j + 1) *
                ((k + d + (j + 1)).choose (j + 1) : ℝ) := by
            rw [hchoose1, hchoose2, pow_succ]
            ring

/-- Exponential coefficient bound
`|a_{d, k, j}| ≤ (dim Y_k(S^d)) * 2 ^ (4k + d)` (`1 ≤ d`). -/
theorem abs_sphericalZonalCoeff_le {d : ℕ} (hd : 1 ≤ d) (k j : ℕ) :
    |sphericalZonalCoeff d k j| ≤
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ k) : ℝ) *
        (2 : ℝ) ^ (4 * k + d) := by
  by_cases hjk : k < j
  · rw [sphericalZonalCoeff_eq_zero_of_gt d k hjk, abs_zero]
    positivity
  · have hjle : j ≤ k := not_lt.mp hjk
    have hc1 : (k.choose j : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast Nat.choose_le_two_pow k j
    have hc2 : ((k + d + j).choose j : ℝ) ≤ (2 : ℝ) ^ (2 * k + d) := by
      have hle : (k + d + j).choose j ≤ 2 ^ (k + d + j) := Nat.choose_le_two_pow (k + d + j) j
      have hpow : 2 ^ (k + d + j) ≤ 2 ^ (2 * k + d) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast hle.trans hpow
    have hpj : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) hjle
    refine (abs_sphericalZonalCoeff_le_choose hd k j).trans ?_
    have hmul : (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ k) : ℝ) *
          (k.choose j : ℝ) * (2 : ℝ) ^ j * ((k + d + j).choose j : ℝ) ≤
        (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ k) : ℝ) *
          ((2 : ℝ) ^ k) * ((2 : ℝ) ^ k) * ((2 : ℝ) ^ (2 * k + d)) := by
      gcongr
    refine hmul.trans_eq ?_
    have hexp : 4 * k + d = k + k + (2 * k + d) := by ring
    rw [hexp, pow_add, pow_add]
    ring

/-- Polynomial ODE for any polynomial `h = ∑_{j=0}^k a_j X^j` generated by a two-term
`sphericalZonalCoeff`-style recurrence. -/
private theorem coeff_hypergeometric_ode {d k : ℕ} (hd : 1 ≤ d) :
    let h : ℝ[X] := ∑ j ∈ Finset.range (k + 1), Polynomial.C (sphericalZonalCoeff d k j) * X ^ j
    (X * (1 - X)) * h.derivative.derivative +
        (Polynomial.C ((d : ℝ) / 2) - Polynomial.C (d : ℝ) * X) * h.derivative +
        Polynomial.C (sphericalEigenvalue d k) * h = 0 := by
  intro h
  have hcoeff : ∀ m, h.coeff m = sphericalZonalCoeff d k m := fun m ↦ by
    simp only [h, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with hm
    · rfl
    · exact (sphericalZonalCoeff_eq_zero_of_gt d k
        (Nat.lt_of_succ_le (Nat.not_lt.mp (Finset.mem_range.not.mp hm)))).symm
  ext m
  have h1 : (X * (1 - X) * h.derivative.derivative).coeff m =
      (m : ℝ) * ((m : ℝ) + 1) * h.coeff (m + 1) -
        ((m : ℝ) * ((m : ℝ) - 1)) * h.coeff m := by
    rw [show X * (1 - X) * h.derivative.derivative =
        X * h.derivative.derivative - X ^ 2 * h.derivative.derivative by ring,
      Polynomial.coeff_sub]
    rcases m with _ | _ | m
    · simp
    · simp [Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_derivative]
      ring
    · simp [Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_derivative]
      ring
  have h2 : ((Polynomial.C ((d : ℝ) / 2) - Polynomial.C (d : ℝ) * X) * h.derivative).coeff m =
      ((d : ℝ) / 2) * ((m : ℝ) + 1) * h.coeff (m + 1) - (d : ℝ) * (m : ℝ) * h.coeff m := by
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_derivative,
      mul_assoc (Polynomial.C (d : ℝ)) X, Polynomial.coeff_C_mul]
    rcases m with _ | m
    · simp
    · simp [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      ring
  have h3 : (Polynomial.C (sphericalEigenvalue d k) * h).coeff m =
      sphericalEigenvalue d k * h.coeff m := by
    simp
  rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_zero, h1, h2, h3, hcoeff, hcoeff]
  have hrec := sphericalZonalCoeff_recurrence hd k m
  have hre :
      ((m : ℝ) * ((m : ℝ) + 1) * sphericalZonalCoeff d k (m + 1) -
          (m : ℝ) * ((m : ℝ) - 1) * sphericalZonalCoeff d k m) +
        ((d : ℝ) / 2 * ((m : ℝ) + 1) * sphericalZonalCoeff d k (m + 1) -
          (d : ℝ) * (m : ℝ) * sphericalZonalCoeff d k m) +
        sphericalEigenvalue d k * sphericalZonalCoeff d k m =
      (1 / 2 : ℝ) * ((((m : ℝ) + 1) * (2 * (m : ℝ) + (d : ℝ))) *
          sphericalZonalCoeff d k (m + 1) +
        2 * ((k : ℝ) - (m : ℝ)) * ((k : ℝ) + (m : ℝ) + (d : ℝ) - 1) *
          sphericalZonalCoeff d k m) := by
    rw [sphericalEigenvalue_def]
    ring
  rw [hre, hrec]
  ring

/-- **Normalized ultraspherical ODE** (`1 ≤ d`):
`(1 - X²) * p_{d, k}'' - d * X * p_{d, k}' + λ_{d, k} * p_{d, k} = 0`. -/
theorem sphericalZonalPoly_ode {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    (1 - X ^ 2) * (sphericalZonalPoly d k).derivative.derivative -
        Polynomial.C (d : ℝ) * X * (sphericalZonalPoly d k).derivative +
        Polynomial.C (sphericalEigenvalue d k) * sphericalZonalPoly d k = 0 := by
  let u : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)
  let h : ℝ[X] := ∑ j ∈ Finset.range (k + 1), Polynomial.C (sphericalZonalCoeff d k j) * X ^ j
  have hp_eq : sphericalZonalPoly d k = h.comp u := by
    refine Polynomial.funext fun s ↦ ?_
    rw [sphericalZonalPoly_def]
    simp [h, u, Polynomial.eval_finsetSum]
  have hu_deriv : u.derivative = Polynomial.C (-(1 / 2 : ℝ)) := by
    simp [u]
  have hp' : (sphericalZonalPoly d k).derivative =
      Polynomial.C (-(1 / 2 : ℝ)) * h.derivative.comp u := by
    rw [hp_eq, Polynomial.derivative_comp, hu_deriv, mul_comm]
  have hp'' : (sphericalZonalPoly d k).derivative.derivative =
      Polynomial.C (1 / 4 : ℝ) * h.derivative.derivative.comp u := by
    rw [hp', Polynomial.derivative_C_mul, Polynomial.derivative_comp, hu_deriv]
    refine Polynomial.funext fun s ↦ ?_
    simp
    ring
  have hcomp := congrArg (Polynomial.comp · u) (coeff_hypergeometric_ode (k := k) hd)
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.one_comp,
    Polynomial.X_comp, Polynomial.C_comp, Polynomial.zero_comp] at hcomp
  change (u * (1 - u)) * h.derivative.derivative.comp u +
      (Polynomial.C ((d : ℝ) / 2) - Polynomial.C (d : ℝ) * u) * h.derivative.comp u +
      Polynomial.C (sphericalEigenvalue d k) * h.comp u = 0 at hcomp
  rw [hp'', hp', hp_eq]
  refine (Polynomial.funext fun s ↦ ?_).trans hcomp
  dsimp only [u]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_comp]
  ring

/-- Evaluation form of the normalized ultraspherical ODE at every `s : ℝ`. -/
theorem eval_sphericalZonalPoly_ode {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (s : ℝ) :
    (1 - s ^ 2) * (sphericalZonalPoly d k).derivative.derivative.eval s -
        (d : ℝ) * s * (sphericalZonalPoly d k).derivative.eval s =
      -(sphericalEigenvalue d k * (sphericalZonalPoly d k).eval s) := by
  have h := congrArg (Polynomial.eval s) (sphericalZonalPoly_ode hd k)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero] at h
  linarith

/-- Binomial dimension ratio linking `Y_{k+1}(S^d)` and `Y_k(S^{d+2})` for `1 ≤ d`:
`d * (d + 1) * dim Y_k(S^{d+2}) = (k + 1) * (k + d) * dim Y_{k+1}(S^d)`. -/
private theorem finrank_harmonicSubmodule_shift {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    d * (d + 1) * Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 3)) ℝ k) =
      (k + 1) * (k + d) *
        Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ (k + 1)) := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · have h3 : 2 * Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 4) ℝ k) =
        (2 * k + 3 - 1) * (k + 3 - 2).choose k := by
      simpa using MvPolynomial.finrank_harmonicSubmodule_fin_succ (n := 3) (by omega) k
    have hch : (k + 1).choose k = k + 1 := by simp
    have h3' : Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 4) ℝ k) =
        (k + 1) * (k + 1) := by
      rw [show k + 3 - 2 = k + 1 by omega, hch, show 2 * k + 3 - 1 = 2 * (k + 1) by omega] at h3
      exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) (by rw [h3]; ring)
    have h2 : Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 2) ℝ (k + 1)) = 2 := by
      rw [MvPolynomial.finrank_harmonicSubmodule_fin_two]
      simp
    change 1 * (1 + 1) * Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 4) ℝ k) =
      (k + 1) * (k + 1) * Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 2) ℝ (k + 1))
    rw [h3', h2]
    ring
  · have hleft : (d + 1) * Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 3)) ℝ k) =
        (2 * k + d + 1) * (k + d).choose k := by
      have h := MvPolynomial.finrank_harmonicSubmodule_fin_succ (n := d + 2) (by omega) k
      change (d + 1) * Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 3)) ℝ k) =
        (2 * k + d + 1) * (k + d).choose k
      rw [show d + 2 - 1 = d + 1 by omega, show k + (d + 2) - 2 = k + d by omega,
        show 2 * k + (d + 2) - 1 = 2 * k + d + 1 by omega] at h
      exact h
    have hright :
        (d - 1) * Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ (k + 1)) =
          (2 * k + d + 1) * (k + d - 1).choose (k + 1) := by
      have h := MvPolynomial.finrank_harmonicSubmodule_fin_succ (n := d) (by omega) (k + 1)
      simpa [show 2 * (k + 1) + d - 1 = 2 * k + d + 1 by omega,
        show k + 1 + d - 2 = k + d - 1 by omega] using h
    have hchoose : (k + 1) * (k + d) * (k + d - 1).choose (k + 1) =
        d * (d - 1) * (k + d).choose k := by
      have h1 := Nat.choose_succ_right_eq (k + d - 1) k
      rw [show k + d - 1 - k = d - 1 by omega] at h1
      have h2 := Nat.choose_mul_succ_eq (k + d - 1) k
      rw [show k + d - 1 + 1 = k + d by omega, show k + d - k = d by omega] at h2
      calc (k + 1) * (k + d) * (k + d - 1).choose (k + 1)
          = (k + d) * ((k + d - 1).choose (k + 1) * (k + 1)) := by ring
        _ = (k + d) * ((k + d - 1).choose k * (d - 1)) := by rw [h1]
        _ = (d - 1) * ((k + d - 1).choose k * (k + d)) := by ring
        _ = (d - 1) * ((k + d).choose k * d) := by rw [h2]
        _ = d * (d - 1) * (k + d).choose k := by ring
    have hd1 : 0 < d - 1 := by omega
    apply Nat.eq_of_mul_eq_mul_left hd1
    calc (d - 1) *
          (d * (d + 1) * Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 3)) ℝ k))
        = d * (d - 1) *
            ((d + 1) * Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 3)) ℝ k)) := by
            ring
      _ = d * (d - 1) * (k + d).choose k * (2 * k + d + 1) := by rw [hleft]; ring
      _ = (k + 1) * (k + d) * ((2 * k + d + 1) * (k + d - 1).choose (k + 1)) := by
            rw [← hchoose]; ring
      _ = (k + 1) * (k + d) *
            ((d - 1) * Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ (k + 1))) :=
            by rw [← hright]
      _ = (d - 1) *
            ((k + 1) * (k + d) *
              Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ (k + 1))) := by
            ring

/-- Termwise derivative-shift recurrence for `sphericalZonalCoeff`:
`-((j + 1) / 2) * a_{d, k+1, j+1} = (d + 1) * a_{d+2, k, j}` (`1 ≤ d`). -/
theorem sphericalZonalCoeff_derivative_shift {d : ℕ} (hd : 1 ≤ d) (k j : ℕ) :
    -(((j : ℝ) + 1) / 2) * sphericalZonalCoeff d (k + 1) (j + 1) =
      ((d : ℝ) + 1) * sphericalZonalCoeff (d + 2) k j := by
  induction j with
  | zero =>
    rw [sphericalZonalCoeff_succ, sphericalZonalCoeff_zero, sphericalZonalCoeff_zero]
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hshift : ((d : ℝ) * ((d : ℝ) + 1)) *
        (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 3)) ℝ k) : ℝ) =
        ((k : ℝ) + 1) * ((k : ℝ) + (d : ℝ)) *
          (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ (k + 1)) : ℝ) := by
      exact_mod_cast finrank_harmonicSubmodule_shift hd k
    simp only [Nat.cast_zero, zero_add, add_zero, Nat.cast_add, Nat.cast_one, mul_zero]
    field_simp [hd_pos.ne']
    nlinarith
  | succ j ih =>
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hden1 : (j : ℝ) + 2 ≠ 0 := by positivity
    have hden2 : 2 * ((j : ℝ) + 1) + (d : ℝ) ≠ 0 := by positivity
    have hden3 : 2 * (j : ℝ) + ((d + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have h1 : sphericalZonalCoeff d (k + 1) (j + 2) =
        -(2 * (((k + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) *
            (((k + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) + (d : ℝ) - 1) /
          ((((j + 1 : ℕ) : ℝ) + 1) * (2 * ((j + 1 : ℕ) : ℝ) + (d : ℝ)))) *
        sphericalZonalCoeff d (k + 1) (j + 1) :=
      sphericalZonalCoeff_succ d (k + 1) (j + 1)
    have h2 : sphericalZonalCoeff (d + 2) k (j + 1) =
        -(2 * ((k : ℝ) - (j : ℝ)) * ((k : ℝ) + (j : ℝ) + ((d + 2 : ℕ) : ℝ) - 1) /
          (((j : ℝ) + 1) * (2 * (j : ℝ) + ((d + 2 : ℕ) : ℝ)))) *
        sphericalZonalCoeff (d + 2) k j :=
      sphericalZonalCoeff_succ (d + 2) k j
    rw [h1, h2, mul_left_comm ((d : ℝ) + 1), ← ih]
    push_cast
    field_simp [hden1, hden2, hden3, show (j : ℝ) + 1 ≠ 0 by positivity]
    ring

/-- **Exact derivative-shift identity** (`1 ≤ d`):
`p'_{d, k + 1} = (d + 1) * p_{d + 2, k}`. -/
theorem derivative_sphericalZonalPoly_succ {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    (sphericalZonalPoly d (k + 1)).derivative =
      Polynomial.C ((d : ℝ) + 1) * sphericalZonalPoly (d + 2) k := by
  let u : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)
  have hu_deriv : u.derivative = Polynomial.C (-(1 / 2 : ℝ)) := by simp [u]
  have hp_eq : sphericalZonalPoly d (k + 1) =
      ∑ j ∈ Finset.range (k + 2), Polynomial.C (sphericalZonalCoeff d (k + 1) j) * u ^ j := rfl
  rw [hp_eq, Polynomial.derivative_sum, Finset.sum_range_succ']
  simp only [pow_zero, mul_one, Polynomial.derivative_C, add_zero]
  rw [sphericalZonalPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow, hu_deriv]
  refine Polynomial.funext fun s ↦ ?_
  dsimp only [u]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  linear_combination (1 / 2 * (1 - s)) ^ j * sphericalZonalCoeff_derivative_shift hd k j

/-- Coordinate-sign reflection fixing index `0` and negating index `1` on `ℝ^{d+1}` (`1 ≤ d`). -/
private def coordFlipOne {d : ℕ} (hd : 1 ≤ d) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  let e1 : Fin (d + 1) := ⟨1, by omega⟩
  (Submodule.orthogonal (ℝ ∙ EuclideanSpace.single e1 (1 : ℝ))).reflection

private lemma coordFlipOne_apply_single_zero {d : ℕ} (hd : 1 ≤ d) :
    coordFlipOne hd (EuclideanSpace.single 0 (1 : ℝ)) = EuclideanSpace.single 0 1 := by
  let e1 : Fin (d + 1) := ⟨1, by omega⟩
  refine Submodule.reflection_mem_subspace_eq_self ?_
  rw [Submodule.mem_orthogonal]
  intro v hv
  rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
  simp [inner_smul_left, EuclideanSpace.inner_single_left]

private lemma coordFlipOne_apply_single_one {d : ℕ} (hd : 1 ≤ d) :
    coordFlipOne hd (EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)) =
      -(EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)) := by
  let e1 : Fin (d + 1) := ⟨1, by omega⟩
  have horth : (EuclideanSpace.single e1 (1 : ℝ)) ∈
      (Submodule.orthogonal (ℝ ∙ EuclideanSpace.single e1 (1 : ℝ)))ᗮ := by
    rw [Submodule.orthogonal_orthogonal]
    exact Submodule.subset_span (Set.mem_singleton _)
  exact Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg horth

private lemma unit_plane_mem_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e₀ e₁ : E} (h0 : ‖e₀‖ = 1) (h1 : ‖e₁‖ = 1) (h01 : ⟪e₀, e₁⟫ = 0)
    {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    s • e₀ + Real.sqrt (1 - s ^ 2) • e₁ ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have horth : ⟪s • e₀, Real.sqrt (1 - s ^ 2) • e₁⟫ = 0 := by
    rw [inner_smul_left, inner_smul_right, h01, mul_zero, mul_zero]
  have hr2 : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith [hs.1, hs.2])
  have hsq : ‖s • e₀ + Real.sqrt (1 - s ^ 2) • e₁‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, horth, norm_smul, norm_smul, h0, h1, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hr2]
    ring
  nlinarith [norm_nonneg (s • e₀ + Real.sqrt (1 - s ^ 2) • e₁), hsq]

private lemma inner_unit_plane {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e₀ e₁ : E} (h0 : ‖e₀‖ = 1) (h01 : ⟪e₀, e₁⟫ = 0) (s r : ℝ) :
    ⟪e₀, s • e₀ + r • e₁⟫ = s := by
  rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, h0, h01]
  ring

/-- Existential univariate polynomial reduction of `zonalHarmonic k e₀` along great circles in
`span {e₀, e₁}` (`1 ≤ d`). -/
private theorem exists_poly_zonalHarmonic {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    ∃ q : ℝ[X], q.natDegree ≤ k ∧
      ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (MvPolynomial.zonalHarmonic k x : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) y =
          q.eval ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let S := sphere (0 : E) 1
  let i1 : Fin (d + 1) := ⟨1, by omega⟩
  have hi01 : (0 : Fin (d + 1)) ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i1] at this
  have he0_norm : ‖(EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ) : E)‖ = 1 := by
    rw [PiLp.norm_single]; norm_num
  have he1_norm : ‖(EuclideanSpace.single i1 (1 : ℝ) : E)‖ = 1 := by
    rw [PiLp.norm_single]; norm_num
  let e₀ : S := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr he0_norm⟩
  let e₁ : E := EuclideanSpace.single i1 1
  have horth01 : ⟪(e₀ : E), e₁⟫ = 0 := by
    dsimp only [e₀, e₁]
    rw [EuclideanSpace.inner_single_left, PiLp.single_apply]
    simp [hi01]
  rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp
      (MvPolynomial.zonalHarmonic k e₀).2 with ⟨P, hP, hPe⟩
  let q : ℝ[X] := ∑ m ∈ P.support,
    if (∀ i : Fin (d + 1), i ≠ 0 → i ≠ i1 → m i = 0) ∧ m i1 % 2 = 0 then
      Polynomial.C (P.coeff m) * Polynomial.X ^ m 0 *
        (1 - Polynomial.X ^ 2) ^ (m i1 / 2)
    else 0
  have hP_deg : ∀ m ∈ P.support, ∑ i, m i = k := fun m hm ↦ by
    have hhom : P.IsHomogeneous k := (MvPolynomial.mem_harmonicSubmodule_iff.mp hP).1
    have hsum := hhom (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_eq_sum] at hsum
    simpa using hsum
  have hq_deg : q.natDegree ≤ k := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
    split_ifs with hc
    · have hsum : ∑ i, m i = k := hP_deg m hm
      have hm_le : m 0 + m i1 ≤ k := by
        rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (d + 1)))]
        have hi1_mem : i1 ∈ Finset.univ.erase (0 : Fin (d + 1)) :=
          Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hi1_mem]
        omega
      have h1 : (Polynomial.C (P.coeff m) * Polynomial.X ^ m 0).natDegree ≤ m 0 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have h2 : ((1 - Polynomial.X ^ 2 : ℝ[X]) ^ (m i1 / 2)).natDegree ≤ m i1 := by
        refine (Polynomial.natDegree_pow_le).trans ?_
        have hsub : (1 - Polynomial.X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
          (Polynomial.natDegree_sub_le _ _).trans (by simp)
        calc (m i1 / 2) * (1 - Polynomial.X ^ 2 : ℝ[X]).natDegree
            ≤ (m i1 / 2) * 2 := Nat.mul_le_mul_left _ hsub
          _ ≤ m i1 := by omega
      exact (Polynomial.natDegree_mul_le).trans (by omega)
    · simp
  let U := coordFlipOne hd
  have hUe₀ : U.unitSphereEquiv e₀ = e₀ := Subtype.ext (by
    simpa [U, e₀] using coordFlipOne_apply_single_zero hd)
  have hq_eval (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) :
      let r : ℝ := Real.sqrt (1 - s ^ 2)
      let yv : E := s • (e₀ : E) + r • e₁
      let hy_mem : yv ∈ S := unit_plane_mem_sphere he0_norm he1_norm horth01 hs
      (MvPolynomial.zonalHarmonic k e₀ : C(S, ℝ)) ⟨yv, hy_mem⟩ = q.eval s := by
    intro r yv hy_mem
    let y : S := ⟨yv, hy_mem⟩
    have hr2 : r ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith [hs.1, hs.2])
    let yneg : E := s • (e₀ : E) + (-r) • e₁
    have hUy : (U.unitSphereEquiv y : E) = yneg := by
      rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply]
      change U (s • (e₀ : E) + r • e₁) = yneg
      simp only [yneg, map_add, map_smul, e₁, U]
      rw [show (e₀ : E) = EuclideanSpace.single 0 1 from rfl, coordFlipOne_apply_single_zero hd,
        coordFlipOne_apply_single_one hd, smul_neg, neg_smul]
    have hflip : MvPolynomial.sphereEval P y = MvPolynomial.eval yneg P := by
      rw [hPe]
      have hinv := MvPolynomial.zonalHarmonic_map_linearIsometryEquiv k U e₀ y
      rw [hUe₀] at hinv
      rw [← hinv, ← hPe, MvPolynomial.sphereEval_apply, hUy]
    have havg : (MvPolynomial.zonalHarmonic k e₀ : C(S, ℝ)) y =
        (MvPolynomial.eval yv P + MvPolynomial.eval yneg P) / 2 := by
      have h1 : (MvPolynomial.zonalHarmonic k e₀ : C(S, ℝ)) y = MvPolynomial.eval yv P := by
        rw [← hPe, MvPolynomial.sphereEval_apply]
      have h2 : (MvPolynomial.zonalHarmonic k e₀ : C(S, ℝ)) y = MvPolynomial.eval yneg P := by
        rw [← hPe, hflip]
      linarith
    rw [havg, MvPolynomial.eval_eq', MvPolynomial.eval_eq', ← Finset.sum_add_distrib,
      Finset.sum_div, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hy_coord (i : Fin (d + 1)) :
        yv i = (if i = 0 then s else 0) + (if i = i1 then r else 0) := by
      dsimp only [yv, E, e₀, e₁]
      simp
    have hyneg_coord (i : Fin (d + 1)) :
        yneg i = (if i = 0 then s else 0) + (if i = i1 then -r else 0) := by
      dsimp only [yneg, E, e₀, e₁]
      simp [eq_comm]
      split_ifs <;> ring
    by_cases hother : ∀ i : Fin (d + 1), i ≠ 0 → i ≠ i1 → m i = 0
    · have hprod_pos : ∏ i : Fin (d + 1), yv i ^ m i = s ^ m 0 * r ^ m i1 := by
        rw [← Finset.prod_subset (s₁ := {0, i1}) (Finset.subset_univ _)]
        · rw [Finset.prod_pair hi01, hy_coord 0, hy_coord i1]
          simp [hi01, hi01.symm]
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          rw [hother i hi.1 hi.2, pow_zero]
      have hprod_neg : ∏ i : Fin (d + 1), yneg i ^ m i = s ^ m 0 * (-r) ^ m i1 := by
        rw [← Finset.prod_subset (s₁ := {0, i1}) (Finset.subset_univ _)]
        · rw [Finset.prod_pair hi01, hyneg_coord 0, hyneg_coord i1]
          simp [hi01, hi01.symm]
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          rw [hother i hi.1 hi.2, pow_zero]
      rw [hprod_pos, hprod_neg]
      rcases Nat.even_or_odd (m i1) with ⟨t, ht⟩ | ⟨t, ht⟩
      · have hmod : m i1 % 2 = 0 := by omega
        have hdiv : m i1 / 2 = t := by omega
        rw [ite_eq_left ⟨hother, hmod⟩, hdiv]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one, ← hr2]
        have hrpos : r ^ m i1 = (r ^ 2) ^ t := by rw [ht, ← two_mul, pow_mul]
        have hrneg : (-r) ^ m i1 = (r ^ 2) ^ t := by rw [ht, ← two_mul, pow_mul, neg_sq]
        rw [hrpos, hrneg]
        ring
      · have hmod : m i1 % 2 ≠ 0 := by omega
        rw [ite_eq_right (fun h ↦ hmod h.2), Polynomial.eval_zero,
          show (-r) ^ m i1 = -(r ^ m i1) by rw [ht, pow_succ, pow_mul, neg_sq, ← pow_mul]; ring]
        ring
    · push Not at hother
      obtain ⟨j, hj0, hji1, hmj⟩ := hother
      have hp1 : ∏ i : Fin (d + 1), yv i ^ m i = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hy_coord j]; simp [hj0, hji1, hmj])
      have hp2 : ∏ i : Fin (d + 1), yneg i ^ m i = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hyneg_coord j]; simp [hj0, hji1, hmj])
      rw [hp1, hp2, ite_eq_right (fun h ↦ hmj (h.1 j hj0 hji1)), Polynomial.eval_zero]
      ring
  refine ⟨q, hq_deg, fun x y ↦ ?_⟩
  set s : ℝ := ⟪(x : E), (y : E)⟫
  have hs : s ∈ Icc (-1 : ℝ) 1 :=
    abs_le.mp <| by
      have h := abs_real_inner_le_norm (x : E) (y : E)
      rwa [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one] at h
  let r : ℝ := Real.sqrt (1 - s ^ 2)
  let yv : E := s • (e₀ : E) + r • e₁
  have hy_mem : yv ∈ S := unit_plane_mem_sphere he0_norm he1_norm horth01 hs
  let y₀ : S := ⟨yv, hy_mem⟩
  have hinner_y₀ : ⟪(e₀ : E), (y₀ : E)⟫ = s := inner_unit_plane he0_norm horth01 s r
  obtain ⟨V, hVx, hVy⟩ := exists_linearIsometryEquiv_sphere_eq_of_inner_eq hinner_y₀.symm
  rw [← MvPolynomial.zonalHarmonic_map_linearIsometryEquiv k V x y, hVx, hVy]
  exact hq_eval s hs

private lemma contDiff_eval_poly (q : ℝ[X]) (n : WithTop ℕ∞) :
    ContDiff ℝ n fun x : ℝ ↦ q.eval x := by
  induction q using Polynomial.induction_on' with
  | add f g hf hg => simpa only [Polynomial.eval_add] using hf.add hg
  | monomial m a => simpa using contDiff_const.mul (contDiff_id.pow m)

/-- **Ultraspherical representation of zonal harmonics** (`1 ≤ d`):
`Z_k(y, x) = p_{d, k}(⟪x, y⟫)` for all `x, y ∈ S^d`. -/
theorem zonalHarmonic_eq_eval_sphericalZonalPoly {d : ℕ} (hd : 1 ≤ d) (k : ℕ)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    (MvPolynomial.zonalHarmonic k x : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) y =
      (sphericalZonalPoly d k).eval
        ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let S := sphere (0 : E) 1
  obtain ⟨q, hq_deg, hq⟩ := exists_poly_zonalHarmonic hd k
  let i1 : Fin (d + 1) := ⟨1, by omega⟩
  have he0_norm : ‖(EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ) : E)‖ = 1 := by
    rw [PiLp.norm_single]; norm_num
  have he1_norm : ‖(EuclideanSpace.single i1 (1 : ℝ) : E)‖ = 1 := by
    rw [PiLp.norm_single]; norm_num
  have hi01 : (0 : Fin (d + 1)) ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i1] at this
  let e₀ : S := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr he0_norm⟩
  let e₁ : E := EuclideanSpace.single i1 1
  have horth01 : ⟪(e₀ : E), e₁⟫ = 0 := by
    dsimp only [e₀, e₁]
    rw [EuclideanSpace.inner_single_left, PiLp.single_apply]
    simp [hi01]
  let Rpoly : ℝ[X] := (1 - X ^ 2) * q.derivative.derivative -
    Polynomial.C (d : ℝ) * X * q.derivative + Polynomial.C (sphericalEigenvalue d k) * q
  have hR_Ioo : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, Rpoly.eval s = 0 := fun s hs ↦ by
    let r : ℝ := Real.sqrt (1 - s ^ 2)
    let yv : E := s • (e₀ : E) + r • e₁
    have hy_mem : yv ∈ S :=
      unit_plane_mem_sphere he0_norm he1_norm horth01 ⟨hs.1.le, hs.2.le⟩
    let y₀ : S := ⟨yv, hy_mem⟩
    have hinner : ⟪(e₀ : E), (y₀ : E)⟫ = s := inner_unit_plane he0_norm horth01 s r
    have hfun : (MvPolynomial.zonalHarmonic k e₀ : S → ℝ) =
        fun z : S ↦ q.eval ⟪(e₀ : E), (z : E)⟫ := funext (hq e₀)
    have hlap1 : TauCeti.Manifold.laplaceBeltrami (𝓡 d)
        (MvPolynomial.zonalHarmonic k e₀ : S → ℝ) y₀ =
        -(sphericalEigenvalue d k * (MvPolynomial.zonalHarmonic k e₀ : C(S, ℝ)) y₀) := by
      rw [MvPolynomial.laplaceBeltrami_of_mem_sphericalHarmonicSubmodule
        (MvPolynomial.zonalHarmonic k e₀).2 y₀, sphericalEigenvalue_def]
      ring
    have hq_c2 : ContDiffAt ℝ 2 q.eval ⟪(e₀ : E), (y₀ : E)⟫ :=
      (contDiff_eval_poly q 2).contDiffAt
    have hlap2 : TauCeti.Manifold.laplaceBeltrami (𝓡 d)
        (fun z : S ↦ q.eval ⟪(e₀ : E), (z : E)⟫) y₀ =
        (1 - s ^ 2) * q.derivative.derivative.eval s - (d : ℝ) * s * q.derivative.eval s := by
      have hc := TauCeti.Manifold.laplaceBeltrami_comp_inner_coe_sphere (n := d) e₀ hq_c2 (q := y₀)
      simp only [hinner] at hc
      rw [hc]
      have hd1 : deriv q.eval = q.derivative.eval := funext fun _ ↦ Polynomial.deriv q
      have hd2 : deriv (deriv q.eval) s = q.derivative.derivative.eval s := by
        rw [hd1]
        exact Polynomial.deriv q.derivative
      rw [hd2, hd1]
    rw [← hfun] at hlap2
    rw [hlap1, hq e₀ y₀, hinner] at hlap2
    have hev : Rpoly.eval s = (1 - s ^ 2) * q.derivative.derivative.eval s -
        (d : ℝ) * s * q.derivative.eval s + sphericalEigenvalue d k * q.eval s := by
      simp [Rpoly]
    linarith
  have hR_zero : Rpoly = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot Rpoly
      ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono hR_Ioo)
  let v : ℝ[X] := 1 - Polynomial.C (2 : ℝ) * X
  let h : ℝ[X] := q.comp v
  have h_ode : (X * (1 - X)) * h.derivative.derivative +
      (Polynomial.C ((d : ℝ) / 2) - Polynomial.C (d : ℝ) * X) * h.derivative +
      Polynomial.C (sphericalEigenvalue d k) * h = 0 := by
    have hc := congrArg (Polynomial.comp · v) hR_zero
    simp only [Rpoly, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp,
      Polynomial.zero_comp] at hc
    have hcomp_deriv : v.derivative = Polynomial.C (-2 : ℝ) := by simp [v]
    have hderiv1 : q.derivative.comp v = Polynomial.C (-(1 / 2 : ℝ)) * h.derivative := by
      have hdq : h.derivative = Polynomial.C (-2 : ℝ) * q.derivative.comp v := by
        rw [Polynomial.derivative_comp, hcomp_deriv, mul_comm]
      rw [hdq, ← mul_assoc, ← Polynomial.C_mul]
      norm_num
    have hderiv2 : q.derivative.derivative.comp v =
        Polynomial.C (1 / 4 : ℝ) * h.derivative.derivative := by
      have hdq : (q.derivative.comp v).derivative =
          Polynomial.C (-2 : ℝ) * q.derivative.derivative.comp v := by
        rw [Polynomial.derivative_comp, hcomp_deriv, mul_comm]
      rw [hderiv1, Polynomial.derivative_C_mul] at hdq
      refine Polynomial.funext fun s ↦ ?_
      have hdq_s := congrArg (Polynomial.eval s) hdq
      simp only [Polynomial.eval_mul, Polynomial.eval_C] at hdq_s ⊢
      linarith
    rw [hderiv2, hderiv1] at hc
    change (1 - v ^ 2) * (Polynomial.C (1 / 4 : ℝ) * h.derivative.derivative) -
        Polynomial.C (d : ℝ) * v * (Polynomial.C (-(1 / 2 : ℝ)) * h.derivative) +
        Polynomial.C (sphericalEigenvalue d k) * h = 0 at hc
    refine (Polynomial.funext fun s ↦ ?_).symm.trans hc
    dsimp only [v]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    ring
  have hh_coeff (j : ℕ) : h.coeff j = sphericalZonalCoeff d k j := by
    induction j with
    | zero =>
      rw [sphericalZonalCoeff_zero, Polynomial.coeff_zero_eq_eval_zero]
      change (q.comp v).eval 0 = _
      rw [Polynomial.eval_comp]
      have hv0 : v.eval 0 = 1 := by simp [v]
      rw [hv0, ← show ⟪(e₀ : E), (e₀ : E)⟫ = 1 by
          rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere e₀, one_pow], ← hq e₀ e₀,
        MvPolynomial.zonalHarmonic_apply_self]
    | succ j ih =>
      have hcoef := congrArg (fun P : ℝ[X] ↦ P.coeff j) h_ode
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_zero] at hcoef
      have h1 : (X * (1 - X) * h.derivative.derivative).coeff j =
          (j : ℝ) * ((j : ℝ) + 1) * h.coeff (j + 1) - (j : ℝ) * ((j : ℝ) - 1) * h.coeff j := by
        rw [show X * (1 - X) * h.derivative.derivative =
            X * h.derivative.derivative - X ^ 2 * h.derivative.derivative by ring,
          Polynomial.coeff_sub]
        rcases j with _ | _ | j
        · simp
        · simp [Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_derivative]
          ring
        · simp [Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_derivative]
          ring
      have h2 : ((Polynomial.C ((d : ℝ) / 2) - Polynomial.C (d : ℝ) * X) * h.derivative).coeff j =
          ((d : ℝ) / 2) * ((j : ℝ) + 1) * h.coeff (j + 1) - (d : ℝ) * (j : ℝ) * h.coeff j := by
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_derivative,
          mul_assoc (Polynomial.C (d : ℝ)) X, Polynomial.coeff_C_mul]
        rcases j with _ | j
        · simp
        · simp [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
          ring
      have h3 : (Polynomial.C (sphericalEigenvalue d k) * h).coeff j =
          sphericalEigenvalue d k * h.coeff j := by simp
      rw [h1, h2, h3, ih] at hcoef
      have hden : (((j : ℝ) + 1) * (2 * (j : ℝ) + (d : ℝ))) ≠ 0 := by
        have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
        positivity
      have hrec := sphericalZonalCoeff_recurrence hd k j
      have hcomb : (((j : ℝ) + 1) * (2 * (j : ℝ) + (d : ℝ))) * h.coeff (j + 1) =
          -(2 * ((k : ℝ) - (j : ℝ)) * ((k : ℝ) + (j : ℝ) + (d : ℝ) - 1)) *
            sphericalZonalCoeff d k j := by
        rw [sphericalEigenvalue_def] at hcoef
        linarith
      exact mul_left_cancel₀ hden (hcomb.trans hrec.symm)
  have hh_deg : h.natDegree ≤ k := by
    refine (Polynomial.natDegree_comp_le).trans ?_
    have h12 : v.natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans (by simp)
    exact (Nat.mul_le_mul_left _ h12).trans (by simpa using hq_deg)
  have hh_sum : h = ∑ j ∈ Finset.range (k + 1),
      Polynomial.C (sphericalZonalCoeff d k j) * X ^ j := by
    rw [Polynomial.as_sum_range_C_mul_X_pow' h (Nat.lt_succ_of_le hh_deg)]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [hh_coeff j]
  have hq_eq : q = sphericalZonalPoly d k := by
    refine Polynomial.funext fun s ↦ ?_
    have hv : v.eval (1 / 2 * (1 - s)) = s := by simp [v]
    calc q.eval s
        = q.eval (v.eval (1 / 2 * (1 - s))) := by rw [hv]
      _ = h.eval (1 / 2 * (1 - s)) := by simp [h, Polynomial.eval_comp]
      _ = (sphericalZonalPoly d k).eval s := by
            rw [hh_sum, sphericalZonalPoly_def]
            simp [Polynomial.eval_finsetSum]
  rw [hq x y, hq_eq]

end PaperLib.ProbabilityTheory

end
