module

public import PaperLib.NumericalAnalysis.FiniteDifference.Stencil
public import Mathlib.Algebra.Polynomial.HasseDeriv

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor

/-!
# Shifted Vandermonde Stencils, Polynomial Exactness, and Local Truncation Errors

This module develops the shifted Vandermonde formulation of arbitrary-order finite-difference
weights on arbitrary finite stencils `x : Fin n → K`, proves polynomial exactness, bridges the
Vandermonde weight matrix directly to Lagrange basis derivatives and Fornberg differentiation
matrices, establishes affine covariance laws, and derives analytic local truncation error bounds
including `O(h^{2L})` superconvergence on symmetric stencils.

## Main declarations

* `NumericalAnalysis.shiftedVandermonde`, `NumericalAnalysis.det_shiftedVandermonde_ne_zero`,
  `NumericalAnalysis.isUnit_shiftedVandermonde`, `NumericalAnalysis.vandermondeWeights`,
  `NumericalAnalysis.vandermondeWeights_mul_shiftedVandermonde`,
  `NumericalAnalysis.shiftedVandermonde_mul_vandermondeWeights`,
  `NumericalAnalysis.vandermondeWeights_mulVec_sub_pow`: shifted Vandermonde matrix, invertibility,
  weight matrix, and monomial moment identities.
* `NumericalAnalysis.vandermondeWeights_mulVec_eval_eq_hasseDeriv`,
  `NumericalAnalysis.vandermondeWeights_mulVec_eval_eq_deriv`,
  `NumericalAnalysis.vandermondeWeights_eq_lagrange_deriv`,
  `NumericalAnalysis.vandermondeWeights_zero_eq_lagrange`,
  `NumericalAnalysis.vandermondeWeights_zero_at_node`,
  `NumericalAnalysis.vandermondeWeights_at_node_eq_fornbergDiffMatrix`: polynomial exactness and
  bridges to Lagrange basis derivatives and `fornbergDiffMatrix`.
* `NumericalAnalysis.vandermondeWeights_add_const`, `NumericalAnalysis.vandermondeWeights_smul`,
  `NumericalAnalysis.vandermondeWeights_affine_firstDeriv`: affine covariance laws.
* `NumericalAnalysis.abs_vandermonde_deriv_sub_iteratedDeriv_le`,
  `NumericalAnalysis.abs_vandermonde_deriv_scaled_le`,
  `NumericalAnalysis.vandermondeWeights_symm_rev`,
  `NumericalAnalysis.sum_vandermondeWeights_symm_even_pow_eq_zero`,
  `NumericalAnalysis.abs_vandermonde_firstDeriv_symm_scaled_le`: analytic local truncation error
  bounds and `O(h^{2L})` symmetric-stencil superconvergence.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace NumericalAnalysis

/-! ### Shifted Vandermonde Matrix and Weight Matrix -/

section ShiftedVandermonde

variable {K : Type*} [Field K] {n : ℕ}

/-- The shifted Vandermonde matrix for nodes `x : Fin n → K` centered at `x₀ : K`, with `(j, m)`
entry `(x j - x₀) ^ (m : ℕ)`. -/
def shiftedVandermonde (x : Fin n → K) (x₀ : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.vandermonde fun j ↦ x j - x₀

/-- Definitional characterization of `NumericalAnalysis.shiftedVandermonde`. -/
theorem shiftedVandermonde_def (x : Fin n → K) (x₀ : K) :
    shiftedVandermonde x x₀ = Matrix.vandermonde fun j ↦ x j - x₀ :=
  rfl

@[simp, grind =]
theorem shiftedVandermonde_apply (x : Fin n → K) (x₀ : K) (j m : Fin n) :
    shiftedVandermonde x x₀ j m = (x j - x₀) ^ (m : ℕ) :=
  rfl

/-- On an injective stencil `x : Fin n → K`, the shifted Vandermonde matrix at any point `x₀` has
nonzero determinant. -/
theorem det_shiftedVandermonde_ne_zero {x : Fin n → K} (hx : Function.Injective x) (x₀ : K) :
    (shiftedVandermonde x x₀).det ≠ 0 := by
  rw [shiftedVandermonde_def, Matrix.det_vandermonde_sub, Matrix.det_vandermonde_ne_zero_iff]
  exact hx

/-- On an injective stencil `x : Fin n → K`, the shifted Vandermonde matrix at any point `x₀` is a
unit in `Matrix (Fin n) (Fin n) K`. -/
theorem isUnit_shiftedVandermonde {x : Fin n → K} (hx : Function.Injective x) (x₀ : K) :
    IsUnit (shiftedVandermonde x x₀) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr (det_shiftedVandermonde_ne_zero hx x₀)

/-- The Vandermonde stencil weight matrix `(shiftedVandermonde x x₀)⁻¹`, whose `k`-th row encodes
the Taylor-scaled weights approximating `(k ! : K)⁻¹ * f^{(k)}(x₀)` from nodal values at `x`. -/
noncomputable def vandermondeWeights (x : Fin n → K) (x₀ : K) : Matrix (Fin n) (Fin n) K :=
  (shiftedVandermonde x x₀)⁻¹

/-- Definitional characterization of `NumericalAnalysis.vandermondeWeights`. -/
theorem vandermondeWeights_def (x : Fin n → K) (x₀ : K) :
    vandermondeWeights x x₀ = (shiftedVandermonde x x₀)⁻¹ :=
  rfl

/-- Left inverse identity for `vandermondeWeights` on an injective stencil. -/
theorem vandermondeWeights_mul_shiftedVandermonde {x : Fin n → K} (hx : Function.Injective x)
    (x₀ : K) :
    vandermondeWeights x x₀ * shiftedVandermonde x x₀ = 1 :=
  Matrix.nonsing_inv_mul (shiftedVandermonde x x₀)
    (isUnit_iff_ne_zero.mpr (det_shiftedVandermonde_ne_zero hx x₀))

/-- Right inverse identity for `vandermondeWeights` on an injective stencil. -/
theorem shiftedVandermonde_mul_vandermondeWeights {x : Fin n → K} (hx : Function.Injective x)
    (x₀ : K) :
    shiftedVandermonde x x₀ * vandermondeWeights x x₀ = 1 :=
  Matrix.mul_nonsing_inv (shiftedVandermonde x x₀)
    (isUnit_iff_ne_zero.mpr (det_shiftedVandermonde_ne_zero hx x₀))

/-- **Fundamental moment / Taylor-exactness identity**: on an injective stencil `x : Fin n → K`,
the `k`-th row of `vandermondeWeights x x₀` paired with `(x j - x₀) ^ (m : ℕ)` equals the
Kronecker delta `if k = m then 1 else 0`. -/
theorem vandermondeWeights_mulVec_sub_pow {x : Fin n → K} (hx : Function.Injective x)
    (x₀ : K) (k m : Fin n) :
    (vandermondeWeights x x₀ *ᵥ fun j ↦ (x j - x₀) ^ (m : ℕ)) k = if k = m then 1 else 0 := by
  have hmul :
      (vandermondeWeights x x₀ *ᵥ fun j ↦ (x j - x₀) ^ (m : ℕ)) k =
        (vandermondeWeights x x₀ * shiftedVandermonde x x₀) k m := rfl
  rw [hmul, vandermondeWeights_mul_shiftedVandermonde hx x₀, Matrix.one_apply]

/-- **Polynomial exactness in Hasse-derivative form**: for every injective stencil `x : Fin n → K`
and polynomial `p : K[X]` of degree `< n`, applying `vandermondeWeights x x₀` to the nodal values
`p.eval (x j)` recovers `(Polynomial.hasseDeriv k p).eval x₀` in row `k`. -/
theorem vandermondeWeights_mulVec_eval_eq_hasseDeriv {x : Fin n → K} (hx : Function.Injective x)
    (x₀ : K) {p : Polynomial K} (hp : p.degree < n) (k : Fin n) :
    (vandermondeWeights x x₀ *ᵥ fun j ↦ p.eval (x j)) k = (Polynomial.hasseDeriv k p).eval x₀ := by
  by_cases hp0 : p = 0
  · subst hp0; simp [Matrix.mulVec, dotProduct]
  · have hnat : p.natDegree < n := by
      rw [Polynomial.degree_eq_natDegree hp0] at hp; exact WithBot.coe_lt_coe.mp hp
    have htaylor_deg : (Polynomial.taylor x₀ p).natDegree < n :=
      (Polynomial.natDegree_taylor p x₀).symm ▸ hnat
    have heval : (fun j ↦ p.eval (x j)) = ∑ m : Fin n,
        ((Polynomial.hasseDeriv m p).eval x₀) • fun j ↦ (x j - x₀) ^ (m : ℕ) := by
      ext j
      rw [← Polynomial.taylor_eval_sub (r := x₀) (f := p) (x j),
        Polynomial.eval_eq_sum_range' htaylor_deg (x j - x₀), ← Fin.sum_univ_eq_sum_range,
        Finset.sum_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Polynomial.taylor_coeff, Pi.smul_apply, smul_eq_mul]
    rw [heval, Matrix.mulVec_sum, Finset.sum_apply]
    have hterm : ∀ m : Fin n,
        (vandermondeWeights x x₀ *ᵥ
            (((Polynomial.hasseDeriv m p).eval x₀) • fun j ↦ (x j - x₀) ^ (m : ℕ))) k =
          if k = m then (Polynomial.hasseDeriv m p).eval x₀ else 0 := fun m ↦ by
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
        vandermondeWeights_mulVec_sub_pow hx x₀ k m]
      split_ifs <;> simp
    simp_rw [hterm]; simp

/-- **Polynomial exactness in iterated-derivative form**: over any field `K`, for an injective
stencil `x : Fin n → K` and `p : K[X]` with `p.degree < n`, scaling the `k`-th row of
`vandermondeWeights x x₀ *ᵥ (fun j ↦ p.eval (x j))` by `k !` equals
`(Polynomial.derivative^[k] p).eval x₀`. -/
theorem vandermondeWeights_mulVec_eval_eq_deriv {x : Fin n → K}
    (hx : Function.Injective x) (x₀ : K) {p : Polynomial K} (hp : p.degree < n) (k : Fin n) :
    (k.val.factorial : K) * (vandermondeWeights x x₀ *ᵥ fun j ↦ p.eval (x j)) k =
      (Polynomial.derivative^[k.val] p).eval x₀ := by
  rw [vandermondeWeights_mulVec_eval_eq_hasseDeriv hx x₀ hp k]
  have hfac := congrArg (fun q : K[X] ↦ q.eval x₀)
    (congrFun (Polynomial.factorial_smul_hasseDeriv (R := K) (k := k.val)) p)
  simpa [LinearMap.smul_apply, Polynomial.eval_smul, nsmul_eq_mul] using hfac

private theorem degree_lagrange_basis_fin_lt (x : Fin n → K) (j : Fin n) :
    (Lagrange.basis Finset.univ x j).degree < n := by
  have h := degree_lagrange_interpolate_lt x (Pi.single j (1 : K))
  rw [Fintype.card_fin] at h
  have hsingle : Lagrange.interpolate Finset.univ x (Pi.single j (1 : K)) =
      Lagrange.basis Finset.univ x j := by
    simpa [lagrangeInterpLinearMap_apply] using lagrangeInterpLinearMap_single x j
  rwa [hsingle] at h

private theorem lagrange_basis_eval_eq_single {x : Fin n → K} (hx : Function.Injective x)
    (j : Fin n) :
    (fun r : Fin n ↦ (Lagrange.basis Finset.univ x j).eval (x r)) = Pi.single j (1 : K) := by
  ext r
  by_cases hr : r = j
  · subst hr; simp [Lagrange.eval_basis_self hx.injOn (Finset.mem_univ r)]
  · simp [hr, Lagrange.eval_basis_of_ne (Ne.symm hr) (Finset.mem_univ r)]

/-- **Lagrange-derivative identification**: over any field `K` and injective stencil
`x : Fin n → K`, the `(k, j)` entry of `vandermondeWeights x x₀` scaled by `k !` equals the
`k`-th derivative of the `j`-th Lagrange basis polynomial evaluated at `x₀`. -/
theorem vandermondeWeights_eq_lagrange_deriv {x : Fin n → K}
    (hx : Function.Injective x) (x₀ : K) (k j : Fin n) :
    (k.val.factorial : K) * vandermondeWeights x x₀ k j =
      (Polynomial.derivative^[k.val] (Lagrange.basis Finset.univ x j)).eval x₀ := by
  have heq := vandermondeWeights_mulVec_eval_eq_deriv hx x₀ (degree_lagrange_basis_fin_lt x j) k
  rwa [lagrange_basis_eval_eq_single hx j, Matrix.mulVec_single_one] at heq

/-- Zeroth-row Vandermonde weights coincide with the Lagrange basis polynomials evaluated at `x₀`.
-/
theorem vandermondeWeights_zero_eq_lagrange {x : Fin n → K} (hx : Function.Injective x)
    (x₀ : K) (hn : 0 < n) (j : Fin n) :
    vandermondeWeights x x₀ ⟨0, hn⟩ j = (Lagrange.basis Finset.univ x j).eval x₀ := by
  have heq := vandermondeWeights_mulVec_eval_eq_hasseDeriv hx x₀
    (degree_lagrange_basis_fin_lt x j) ⟨0, hn⟩
  rw [lagrange_basis_eval_eq_single hx j, Matrix.mulVec_single_one] at heq
  simpa [Polynomial.hasseDeriv_zero] using heq

/-- Node coincidence for zeroth-row Vandermonde weights: when the target point `x₀ = x j₀` is a
stencil node, the zeroth row is the Kronecker delta at `j₀`. -/
theorem vandermondeWeights_zero_at_node {x : Fin n → K} (hx : Function.Injective x)
    (hn : 0 < n) (j₀ j : Fin n) :
    vandermondeWeights x (x j₀) ⟨0, hn⟩ j = if j = j₀ then 1 else 0 := by
  rw [vandermondeWeights_zero_eq_lagrange hx (x j₀) hn j]
  by_cases hj : j = j₀
  · subst hj; simp [Lagrange.eval_basis_self hx.injOn (Finset.mem_univ j)]
  · simp [hj, Lagrange.eval_basis_of_ne hj (Finset.mem_univ j₀)]

/-- **Bridge to Fornberg differentiation matrices**: over any field `K`, evaluating
`vandermondeWeights` at a stencil node `x i` recovers `fornbergDiffMatrix x k i j` after
multiplying by `k !`. -/
theorem vandermondeWeights_at_node_eq_fornbergDiffMatrix {x : Fin n → K}
    (hx : Function.Injective x) (k i j : Fin n) :
    (k.val.factorial : K) * vandermondeWeights x (x i) k j = fornbergDiffMatrix x k.val i j := by
  rw [vandermondeWeights_eq_lagrange_deriv hx (x i) k j, fornbergDiffMatrix_apply]

/-- **Translation invariance** of Vandermonde weights: shifting both the stencil `x` and target
point `x₀` by a constant `c` leaves `vandermondeWeights` unchanged. -/
theorem vandermondeWeights_add_const (x : Fin n → K) (x₀ c : K) :
    vandermondeWeights (fun j ↦ x j + c) (x₀ + c) = vandermondeWeights x x₀ := by
  rw [vandermondeWeights_def, vandermondeWeights_def]
  congr 1; ext j m; simp [shiftedVandermonde_apply]

/-- **Scaling covariance** of Vandermonde weights: rescaling an injective stencil `x` and target
point `x₀` by a nonzero scalar `h` scales row `k` of `vandermondeWeights` by `(h ^ (k : ℕ))⁻¹`. -/
theorem vandermondeWeights_smul {x : Fin n → K} (hx : Function.Injective x) (x₀ : K)
    {h : K} (hh : h ≠ 0) (k j : Fin n) :
    vandermondeWeights (fun r ↦ h * x r) (h * x₀) k j =
      (h ^ (k : ℕ))⁻¹ * vandermondeWeights x x₀ k j := by
  let B : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun r s ↦ (h ^ (r : ℕ))⁻¹ * vandermondeWeights x x₀ r s
  have hBA : B * shiftedVandermonde (fun r ↦ h * x r) (h * x₀) = 1 := by
    ext r m
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum :
        (∑ s : Fin n, B r s * shiftedVandermonde (fun t ↦ h * x t) (h * x₀) s m) =
          (h ^ (r : ℕ))⁻¹ * h ^ (m : ℕ) *
            (vandermondeWeights x x₀ * shiftedVandermonde x x₀) r m := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [B, Matrix.of_apply, shiftedVandermonde_apply, ← mul_sub, mul_pow]; ring
    rw [hsum, vandermondeWeights_mul_shiftedVandermonde hx x₀, Matrix.one_apply]
    split_ifs with hrm
    · subst hrm; rw [inv_mul_cancel₀ (pow_ne_zero _ hh), mul_one]
    · rw [mul_zero]
  have hinv : vandermondeWeights (fun r ↦ h * x r) (h * x₀) = B := by
    rw [vandermondeWeights_def]; exact Matrix.inv_eq_left_inv hBA
  rw [hinv]; rfl

/-- **Affine covariance for first-derivative weights**: for `1 < n`, nonzero `h`, and injective
`x`, applying the affine map `t ↦ h * t + c` to both nodes and target divides the first-derivative
row (`k = 1`) of `vandermondeWeights` by `h`. -/
theorem vandermondeWeights_affine_firstDeriv {x : Fin n → K} (hx : Function.Injective x)
    (x₀ h c : K) (hh : h ≠ 0) (hn : 1 < n) (j : Fin n) :
    vandermondeWeights (fun r ↦ h * x r + c) (h * x₀ + c) ⟨1, hn⟩ j =
      h⁻¹ * vandermondeWeights x x₀ ⟨1, hn⟩ j := by
  rw [vandermondeWeights_add_const (fun r ↦ h * x r) (h * x₀) c,
    vandermondeWeights_smul hx x₀ hh ⟨1, hn⟩ j, pow_one]

end ShiftedVandermonde

/-! ### Analytic Local Truncation Error and Symmetric Stencil Superconvergence -/

section AnalyticError

private theorem abs_sub_taylor_sum_le {f : ℝ → ℝ} {a b x₀ y M : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hx₀ : x₀ ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b)
    (hf : ContDiff ℝ n f) (hM : ∀ t ∈ Set.Icc a b, |iteratedDeriv n f t| ≤ M) :
    |f y - ∑ m ∈ Finset.range n,
        ((m.factorial : ℝ)⁻¹ * (y - x₀) ^ m) * iteratedDeriv m f x₀| ≤
      (M / n.factorial) * |y - x₀| ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  by_cases hxy : x₀ = y
  · subst hxy
    have hsum : (∑ r ∈ Finset.range (m + 1),
        ((r.factorial : ℝ)⁻¹ * (x₀ - x₀) ^ r) * iteratedDeriv r f x₀) = f x₀ := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro r _ hr0; simp [zero_pow hr0]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h0
    rw [hsum, sub_self, abs_zero, sub_self, abs_zero, zero_pow (Nat.succ_ne_zero m), mul_zero]
  · have hsub : Set.uIcc x₀ y ⊆ Set.Icc a b := Set.uIcc_subset_Icc hx₀ hy
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hxy hf.contDiffOn
    have hu : UniqueDiffOn ℝ (Set.uIcc x₀ y) := uniqueDiffOn_uIcc hxy
    have htaylor : taylorWithinEval f m (Set.uIcc x₀ y) x₀ y = ∑ r ∈ Finset.range (m + 1),
        ((r.factorial : ℝ)⁻¹ * (y - x₀) ^ r) * iteratedDeriv r f x₀ := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hcd : ContDiffAt ℝ r f x₀ :=
        (hf.of_le (Nat.cast_le.mpr (le_of_lt (Finset.mem_range.mp hr)))).contDiffAt
      rw [smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv hu hcd Set.left_mem_uIcc]
    rw [← htaylor, hξ_eq, abs_div, abs_mul, abs_pow, Nat.abs_cast, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hM ξ (hsub (Set.Ioo_subset_Icc_self hξ_mem)))
        (pow_nonneg (abs_nonneg _) _))
      (le_of_lt (Nat.cast_pos.mpr (Nat.factorial_pos (m + 1))))

private theorem sum_vandermondeWeights_taylor_poly {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) (x₀ : ℝ) (f : ℝ → ℝ) (k : Fin n) :
    (∑ j : Fin n, vandermondeWeights x x₀ k j *
        ∑ m ∈ Finset.range n,
          ((m.factorial : ℝ)⁻¹ * (x j - x₀) ^ m) * iteratedDeriv m f x₀) =
      (k.val.factorial : ℝ)⁻¹ * iteratedDeriv k f x₀ := by
  calc
    (∑ j : Fin n, vandermondeWeights x x₀ k j *
        ∑ m ∈ Finset.range n,
          ((m.factorial : ℝ)⁻¹ * (x j - x₀) ^ m) * iteratedDeriv m f x₀)
        = ∑ j : Fin n, vandermondeWeights x x₀ k j *
            ∑ m : Fin n,
              ((m.val.factorial : ℝ)⁻¹ * (x j - x₀) ^ (m : ℕ)) * iteratedDeriv m f x₀ :=
          Finset.sum_congr rfl fun j _ ↦ by rw [← Fin.sum_univ_eq_sum_range]
    _ = ∑ m : Fin n, ((m.val.factorial : ℝ)⁻¹ * iteratedDeriv m f x₀) *
          (vandermondeWeights x x₀ *ᵥ fun j ↦ (x j - x₀) ^ (m : ℕ)) k := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ m : Fin n, ((m.val.factorial : ℝ)⁻¹ * iteratedDeriv m f x₀) *
          if k = m then 1 else 0 :=
          Finset.sum_congr rfl fun m _ ↦ by rw [vandermondeWeights_mulVec_sub_pow hx x₀ k m]
    _ = (k.val.factorial : ℝ)⁻¹ * iteratedDeriv k f x₀ := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro m _ hmk; simp [Ne.symm hmk]
          · intro hk; exact absurd (Finset.mem_univ k) hk

private theorem vandermondeWeights_scaled_at {n : ℕ} {ξ : Fin n → ℝ} (hξ : Function.Injective ξ)
    (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) (k j : Fin n) :
    vandermondeWeights (fun r ↦ x₀ + h * ξ r) x₀ k j =
      (h ^ (k : ℕ))⁻¹ * vandermondeWeights ξ 0 k j := by
  have hshift : vandermondeWeights (fun r ↦ x₀ + h * ξ r) x₀ =
      vandermondeWeights (fun r ↦ h * ξ r) (h * 0) := by
    simpa [add_comm] using vandermondeWeights_add_const (fun r ↦ h * ξ r) 0 x₀
  rw [hshift, vandermondeWeights_smul hξ 0 hh k j]

/-- **Analytic local truncation error on an arbitrary finite stencil**: for `n ≥ 1`, an injective
real stencil `x : Fin n → ℝ` and target point `x₀` inside `[a, b]`, and `f ∈ C^n(ℝ)` with
`|iteratedDeriv n f t| ≤ M` on `[a, b]`, the `k`-th Vandermonde finite-difference approximation at
`x₀` satisfies the sharp Taylor remainder bound. -/
theorem abs_vandermonde_deriv_sub_iteratedDeriv_le {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → ℝ} (hx : Function.Injective x) {x₀ a b M : ℝ}
    (hx₀ : x₀ ∈ Set.Icc a b) (hx_mem : ∀ j : Fin n, x j ∈ Set.Icc a b)
    {f : ℝ → ℝ} (hf : ContDiff ℝ n f)
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDeriv n f t| ≤ M) (k : Fin n) :
    |(k.val.factorial : ℝ) * (∑ j : Fin n, vandermondeWeights x x₀ k j * f (x j)) -
        iteratedDeriv k f x₀| ≤
      (k.val.factorial : ℝ) * (M / n.factorial) *
        ∑ j : Fin n, |vandermondeWeights x x₀ k j| * |x j - x₀| ^ n := by
  let R : Fin n → ℝ := fun j ↦
    f (x j) - ∑ m ∈ Finset.range n,
      ((m.factorial : ℝ)⁻¹ * (x j - x₀) ^ m) * iteratedDeriv m f x₀
  have hfac_ne : (k.val.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k.val)
  have herr : (k.val.factorial : ℝ) * (∑ j : Fin n, vandermondeWeights x x₀ k j * f (x j)) -
        iteratedDeriv k f x₀ =
      (k.val.factorial : ℝ) * ∑ j : Fin n, vandermondeWeights x x₀ k j * R j := by
    have hsplit : (∑ j : Fin n, vandermondeWeights x x₀ k j * R j) =
        (∑ j : Fin n, vandermondeWeights x x₀ k j * f (x j)) -
          (k.val.factorial : ℝ)⁻¹ * iteratedDeriv k f x₀ := by
      simp only [R, mul_sub, Finset.sum_sub_distrib, sum_vandermondeWeights_taylor_poly hx x₀ f k]
    rw [hsplit, mul_sub, ← mul_assoc, mul_inv_cancel₀ hfac_ne, one_mul]
  rw [herr, abs_mul, Nat.abs_cast]
  have htri : |∑ j : Fin n, vandermondeWeights x x₀ k j * R j| ≤
      (M / n.factorial) * ∑ j : Fin n, |vandermondeWeights x x₀ k j| * |x j - x₀| ^ n := by
    calc
      |∑ j : Fin n, vandermondeWeights x x₀ k j * R j|
          ≤ ∑ j : Fin n, |vandermondeWeights x x₀ k j * R j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |vandermondeWeights x x₀ k j| * |R j| := by simp_rw [abs_mul]
      _ ≤ ∑ j : Fin n, |vandermondeWeights x x₀ k j| * ((M / n.factorial) * |x j - x₀| ^ n) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              (abs_sub_taylor_sum_le hn hx₀ (hx_mem j) hf hM) (abs_nonneg _)
      _ = (M / n.factorial) * ∑ j : Fin n, |vandermondeWeights x x₀ k j| * |x j - x₀| ^ n := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  calc
    (k.val.factorial : ℝ) * |∑ j : Fin n, vandermondeWeights x x₀ k j * R j|
        ≤ (k.val.factorial : ℝ) *
            ((M / n.factorial) * ∑ j : Fin n, |vandermondeWeights x x₀ k j| * |x j - x₀| ^ n) :=
          mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg _)
    _ = (k.val.factorial : ℝ) * (M / n.factorial) *
          ∑ j : Fin n, |vandermondeWeights x x₀ k j| * |x j - x₀| ^ n := by ring

/-- **Scaled-stencil local truncation error (`O(h^{n - k})`)**: for nodes `x j = x₀ + h * ξ j`
with `h > 0` and injective dimensionless stencil `ξ : Fin n → ℝ`, the `k`-th derivative error
scales like `h ^ (n - k.val)` with an explicit stencil constant. -/
theorem abs_vandermonde_deriv_scaled_le {n : ℕ} (hn : 1 ≤ n)
    {ξ : Fin n → ℝ} (hξ : Function.Injective ξ) {x₀ h a b M : ℝ} (hh : 0 < h)
    (hx₀ : x₀ ∈ Set.Icc a b) (hx_mem : ∀ j : Fin n, x₀ + h * ξ j ∈ Set.Icc a b)
    {f : ℝ → ℝ} (hf : ContDiff ℝ n f)
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDeriv n f t| ≤ M) (k : Fin n) :
    |(k.val.factorial : ℝ) *
          (∑ j : Fin n,
            vandermondeWeights (fun r ↦ x₀ + h * ξ r) x₀ k j * f (x₀ + h * ξ j)) -
        iteratedDeriv k f x₀| ≤
      (k.val.factorial : ℝ) * (M / n.factorial) *
        (∑ j : Fin n, |vandermondeWeights ξ 0 k j| * |ξ j| ^ n) * h ^ (n - k.val) := by
  have hx_inj : Function.Injective (fun r ↦ x₀ + h * ξ r) := fun i j hij ↦
    hξ (mul_left_cancel₀ (ne_of_gt hh) (add_left_cancel hij))
  have hbase := abs_vandermonde_deriv_sub_iteratedDeriv_le hn hx_inj hx₀ hx_mem hf hM k
  have hsum_eq : (∑ j : Fin n,
        |vandermondeWeights (fun r ↦ x₀ + h * ξ r) x₀ k j| * |(x₀ + h * ξ j) - x₀| ^ n) =
      (∑ j : Fin n, |vandermondeWeights ξ 0 k j| * |ξ j| ^ n) * h ^ (n - k.val) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [vandermondeWeights_scaled_at hξ x₀ (ne_of_gt hh) k j, add_sub_cancel_left, abs_mul,
      abs_mul, abs_inv, abs_pow, abs_of_pos hh, mul_pow]
    have hpow : (h ^ k.val)⁻¹ * h ^ n = h ^ (n - k.val) := by
      have hadd : h ^ n = h ^ k.val * h ^ (n - k.val) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt k.isLt)]
      rw [hadd, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (ne_of_gt hh)), one_mul]
    calc
      (h ^ k.val)⁻¹ * |vandermondeWeights ξ 0 k j| * (h ^ n * |ξ j| ^ n)
          = |vandermondeWeights ξ 0 k j| * |ξ j| ^ n * ((h ^ k.val)⁻¹ * h ^ n) := by ring
      _ = |vandermondeWeights ξ 0 k j| * |ξ j| ^ n * h ^ (n - k.val) := by rw [hpow]
  refine hbase.trans_eq ?_; rw [hsum_eq]; ring

/-- **Parity symmetry of Vandermonde weights**: if a stencil `ξ : Fin n → K` is injective and
antisymmetric under index reversal (`ξ (Fin.rev j) = -ξ j`), then its Vandermonde weights at `0`
satisfy `vandermondeWeights ξ 0 k (Fin.rev j) = (-1) ^ (k : ℕ) * vandermondeWeights ξ 0 k j`. -/
theorem vandermondeWeights_symm_rev {K : Type*} [Field K] {n : ℕ}
    {ξ : Fin n → K} (hξ : Function.Injective ξ) (hsymm : ∀ j : Fin n, ξ (Fin.rev j) = -ξ j)
    (k j : Fin n) :
    vandermondeWeights ξ 0 k (Fin.rev j) = (-1) ^ (k : ℕ) * vandermondeWeights ξ 0 k j := by
  let B : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun r s ↦ (-1 : K) ^ (r : ℕ) * vandermondeWeights ξ 0 r (Fin.rev s)
  have hBA : B * shiftedVandermonde ξ 0 = 1 := by
    ext r m
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : (∑ s : Fin n, B r s * shiftedVandermonde ξ 0 s m) =
        (-1 : K) ^ (r : ℕ) * (-1 : K) ^ (m : ℕ) *
          (vandermondeWeights ξ 0 * shiftedVandermonde ξ 0) r m := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Fintype.sum_equiv Fin.revPerm _ _ fun s ↦ ?_
      simp only [B, Matrix.of_apply, shiftedVandermonde_apply, sub_zero, Fin.revPerm_apply]
      have hξs : ξ s = -ξ (Fin.rev s) := by simpa [Fin.rev_rev] using hsymm (Fin.rev s)
      rw [hξs, neg_eq_neg_one_mul, mul_pow]; ring
    rw [hsum, vandermondeWeights_mul_shiftedVandermonde hξ 0, Matrix.one_apply]
    split_ifs with hrm
    · subst hrm; rw [← mul_pow]; simp
    · rw [mul_zero]
  have hinv : vandermondeWeights ξ 0 = B := by
    rw [vandermondeWeights_def]; exact Matrix.inv_eq_left_inv hBA
  have hentry : vandermondeWeights ξ 0 k j =
      (-1 : K) ^ (k : ℕ) * vandermondeWeights ξ 0 k (Fin.rev j) := by
    simpa [B] using congrFun (congrFun hinv k) j
  calc
    vandermondeWeights ξ 0 k (Fin.rev j)
        = (-1 : K) ^ (k : ℕ) * ((-1 : K) ^ (k : ℕ) * vandermondeWeights ξ 0 k (Fin.rev j)) := by
          rw [← mul_assoc, ← mul_pow]; simp
    _ = (-1 : K) ^ (k : ℕ) * vandermondeWeights ξ 0 k j := by rw [← hentry]

/-- **Automatic even-moment cancellation on symmetric stencils**: for an injective antisymmetric
stencil `ξ : Fin n → K` over a field of characteristic zero, pairing any odd-order derivative row
`k` of `vandermondeWeights ξ 0` with any even power `ξ j ^ m` vanishes identically. -/
theorem sum_vandermondeWeights_symm_even_pow_eq_zero {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {ξ : Fin n → K} (hξ : Function.Injective ξ) (hsymm : ∀ j : Fin n, ξ (Fin.rev j) = -ξ j)
    (k : Fin n) (hk : Odd k.val) {m : ℕ} (hm : Even m) :
    ∑ j : Fin n, vandermondeWeights ξ 0 k j * ξ j ^ m = 0 := by
  have hneg : (∑ j : Fin n, vandermondeWeights ξ 0 k j * ξ j ^ m) =
      -(∑ j : Fin n, vandermondeWeights ξ 0 k j * ξ j ^ m) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
    simp only [Fin.revPerm_apply]
    rw [vandermondeWeights_symm_rev hξ hsymm k j, hsymm j, hk.neg_one_pow, hm.neg_pow]; ring
  have htwo : (2 : K) * (∑ j : Fin n, vandermondeWeights ξ 0 k j * ξ j ^ m) = 0 := by
    calc
      (2 : K) * (∑ j : Fin n, vandermondeWeights ξ 0 k j * ξ j ^ m)
          = (∑ j : Fin n, vandermondeWeights ξ 0 k j * ξ j ^ m) +
              (∑ j : Fin n, vandermondeWeights ξ 0 k j * ξ j ^ m) := by ring
      _ = (∑ j : Fin n, vandermondeWeights ξ 0 k j * ξ j ^ m) +
            -(∑ j : Fin n, vandermondeWeights ξ 0 k j * ξ j ^ m) := by nth_rw 2 [hneg]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- **Symmetric-stencil superconvergence (`O(h^{2L})`) for the first derivative**: on a symmetric
`2L`-node stencil (`0 < L`, `ξ (Fin.rev j) = -ξ j`), automatic cancellation of the `2L`-th even
moment upgrades the first-derivative truncation error from `O(h^{2L - 1})` to `O(h^{2L})` for
`f ∈ C^{2L + 1}(ℝ)`. -/
theorem abs_vandermonde_firstDeriv_symm_scaled_le {L : ℕ} (hL : 0 < L)
    {ξ : Fin (2 * L) → ℝ} (hξ : Function.Injective ξ)
    (hsymm : ∀ j : Fin (2 * L), ξ (Fin.rev j) = -ξ j)
    {x₀ h a b M : ℝ} (hh : 0 < h)
    (hx₀ : x₀ ∈ Set.Icc a b) (hx_mem : ∀ j : Fin (2 * L), x₀ + h * ξ j ∈ Set.Icc a b)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (2 * L + 1) f)
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDeriv (2 * L + 1) f t| ≤ M) :
    |(∑ j : Fin (2 * L),
          vandermondeWeights (fun r ↦ x₀ + h * ξ r) x₀ ⟨1, by omega⟩ j * f (x₀ + h * ξ j)) -
        deriv f x₀| ≤
      (M / (2 * L + 1).factorial) *
        (∑ j : Fin (2 * L), |vandermondeWeights ξ 0 ⟨1, by omega⟩ j| * |ξ j| ^ (2 * L + 1)) *
        h ^ (2 * L) := by
  let k₁ : Fin (2 * L) := ⟨1, by omega⟩
  let x : Fin (2 * L) → ℝ := fun r ↦ x₀ + h * ξ r
  have hx_inj : Function.Injective x := fun i j hij ↦
    hξ (mul_left_cancel₀ (ne_of_gt hh) (add_left_cancel hij))
  have hweights : ∀ j : Fin (2 * L),
      vandermondeWeights x x₀ k₁ j = h⁻¹ * vandermondeWeights ξ 0 k₁ j := fun j ↦ by
    simpa [x, k₁] using vandermondeWeights_scaled_at hξ x₀ (ne_of_gt hh) k₁ j
  let R : Fin (2 * L) → ℝ := fun j ↦
    f (x j) - ∑ m ∈ Finset.range (2 * L + 1),
      ((m.factorial : ℝ)⁻¹ * (x j - x₀) ^ m) * iteratedDeriv m f x₀
  have hterm_2L : (∑ j : Fin (2 * L), vandermondeWeights x x₀ k₁ j *
        (((2 * L).factorial : ℝ)⁻¹ * (x j - x₀) ^ (2 * L)) * iteratedDeriv (2 * L) f x₀) = 0 := by
    have hfactor : (∑ j : Fin (2 * L), vandermondeWeights x x₀ k₁ j *
          (((2 * L).factorial : ℝ)⁻¹ * (x j - x₀) ^ (2 * L)) * iteratedDeriv (2 * L) f x₀) =
        (h⁻¹ * (((2 * L).factorial : ℝ)⁻¹ * h ^ (2 * L)) * iteratedDeriv (2 * L) f x₀) *
          ∑ j : Fin (2 * L), vandermondeWeights ξ 0 k₁ j * ξ j ^ (2 * L) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hweights j]; simp only [x, add_sub_cancel_left, mul_pow]; ring
    rw [hfactor, sum_vandermondeWeights_symm_even_pow_eq_zero hξ hsymm k₁ odd_one
      (even_two_mul L), mul_zero]
  have hlin_2L : (∑ j : Fin (2 * L), vandermondeWeights x x₀ k₁ j *
        ∑ m ∈ Finset.range (2 * L),
          ((m.factorial : ℝ)⁻¹ * (x j - x₀) ^ m) * iteratedDeriv m f x₀) = deriv f x₀ := by
    simpa [k₁, iteratedDeriv_one] using sum_vandermondeWeights_taylor_poly hx_inj x₀ f k₁
  have herr : (∑ j : Fin (2 * L), vandermondeWeights x x₀ k₁ j * f (x j)) - deriv f x₀ =
      ∑ j : Fin (2 * L), vandermondeWeights x x₀ k₁ j * R j := by
    have hsplit : (∑ j : Fin (2 * L), vandermondeWeights x x₀ k₁ j * R j) =
        (∑ j : Fin (2 * L), vandermondeWeights x x₀ k₁ j * f (x j)) -
          ((∑ j : Fin (2 * L), vandermondeWeights x x₀ k₁ j *
              ∑ m ∈ Finset.range (2 * L),
                ((m.factorial : ℝ)⁻¹ * (x j - x₀) ^ m) * iteratedDeriv m f x₀) +
            ∑ j : Fin (2 * L), vandermondeWeights x x₀ k₁ j *
              (((2 * L).factorial : ℝ)⁻¹ * (x j - x₀) ^ (2 * L)) *
              iteratedDeriv (2 * L) f x₀) := by
      simp only [R, Finset.sum_range_succ, mul_sub, mul_add, mul_assoc,
        Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hsplit, hlin_2L, hterm_2L, add_zero]
  rw [herr]
  calc
    |∑ j : Fin (2 * L), vandermondeWeights x x₀ k₁ j * R j|
        ≤ ∑ j : Fin (2 * L), |vandermondeWeights x x₀ k₁ j * R j| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin (2 * L), |vandermondeWeights x x₀ k₁ j| * |R j| := by simp_rw [abs_mul]
    _ ≤ ∑ j : Fin (2 * L),
          |vandermondeWeights x x₀ k₁ j| *
            ((M / (2 * L + 1).factorial) * |x j - x₀| ^ (2 * L + 1)) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (abs_sub_taylor_sum_le (by omega) hx₀ (hx_mem j) hf hM) (abs_nonneg _)
    _ = (M / (2 * L + 1).factorial) *
          (∑ j : Fin (2 * L), |vandermondeWeights ξ 0 k₁ j| * |ξ j| ^ (2 * L + 1)) *
          h ^ (2 * L) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hweights j]
          simp only [x, add_sub_cancel_left, abs_mul, abs_inv, abs_of_pos hh, mul_pow, pow_succ]
          have hh_ne : h ≠ 0 := ne_of_gt hh
          field_simp [hh_ne]

end AnalyticError

end NumericalAnalysis
