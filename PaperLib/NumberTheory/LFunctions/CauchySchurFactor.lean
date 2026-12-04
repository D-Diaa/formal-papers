module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
public import TauCeti.RingTheory.PowerSeries.Log

import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.JacobiTrudi
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Unramified Cauchy–Schur Euler Factors, Casselman–Shalika Values, and Log-Derivative Positivity

Algebraic and analytic theory of unramified local Rankin–Selberg Euler factors over complex Satake
tuples on general linear groups:
1. **Formal Rankin–Selberg series**: `geomFactor`, `cauchyEulerPoly`, and `cauchyEulerSeries` in
   `PowerSeries ℂ`, unit invertibility, symmetry, Weyl invariance, and `Fin.append` splitting.
2. **Symmetric polynomials and Cauchy–Schur**: `completeSymm`, `completeSymmInt`, `elemSymm`,
   `newtonPowSum`, `schurDiagram`, `schurPart`, `jacobiTrudiMatrix`, formal Cauchy–Schur over
   `boundedPartitions`, and convergent evaluation on `‖α_i β_j z‖ < 1`.
3. **Casselman–Shalika and Jacquet–Shalika**: `weylHalfSumPair`, real-power Borel moduli for
   `2 ≤ q`, `schurWeight`, `casselmanWhittaker`, fundamental Hecke eigenvalues, and unconditional
   `HasSum` torus sums over `Fin n → ℕ`.
4. **Logarithmic derivative and Hermitian positivity**: `rankinLogDeriv` with coefficients
   `p_k(α) p_k(β)`, Newton–Girard recurrence, convergent log series, Hermitian positivity, diagonal
   Schur nonnegativity, closed `GL_2`/`GL_3` realizations, and sharpness counterexamples.

## References
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford, 1995, Ch. I, §§2–4.
* H. Jacquet and J. A. Shalika, *Amer. J. Math.* 103 (1981), 499–558, Proposition 2.3.
* W. Casselman and J. Shalika, *Compositio Math.* 41 (1980), 207–231.
* D. Bump, *Automorphic Forms and Representations*, Cambridge Univ. Press, 1997, §3.8 and Ch. 4.
-/

public section

namespace NumberTheory.LFunctions.CauchySchurFactor

open Finset MvPolynomial

/-! ### 1. Geometric Factors and Unramified Rankin–Selberg Formal Euler Series -/

section GeometricAndEulerSeries

/-- Single formal geometric Euler factor `(1 - c X)⁻¹ = ∑_{d ≥ 0} c^d X^d` in `PowerSeries ℂ`. -/
@[expose]
noncomputable def geomFactor (c : ℂ) : PowerSeries ℂ := PowerSeries.mk fun d ↦ c ^ d

/-- Degree-`d` coefficient of `geomFactor c`. -/
@[scoped simp]
theorem coeff_geomFactor (c : ℂ) (d : ℕ) : PowerSeries.coeff d (geomFactor c) = c ^ d :=
  PowerSeries.coeff_mk d _

/-- The constant coefficient of `geomFactor c` is `1`. -/
@[scoped simp]
theorem constantCoeff_geomFactor (c : ℂ) : PowerSeries.constantCoeff (geomFactor c) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_geomFactor, pow_zero]

/-- At `c = 0`, `geomFactor 0` is the multiplicative identity `1` of `PowerSeries ℂ`. -/
@[scoped simp]
theorem geomFactor_zero : geomFactor 0 = 1 := by
  ext (_ | d)
  · simp [geomFactor]
  · simp [geomFactor]

/-- Multiplicative inverse identity `(1 - c X) * geomFactor c = 1` in `PowerSeries ℂ`. -/
theorem one_sub_mul_geomFactor (c : ℂ) :
    (1 - PowerSeries.C c * PowerSeries.X) * geomFactor c = 1 := by
  rw [mul_comm, geomFactor]
  exact TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one c

/-- Every linear factor `1 - c X` is a multiplicative unit in `PowerSeries ℂ`. -/
theorem isUnit_one_sub_factor (c : ℂ) : IsUnit (1 - PowerSeries.C c * PowerSeries.X) :=
  IsUnit.of_mul_eq_one (geomFactor c) (one_sub_mul_geomFactor c)

/-- Exact inverse formula `geomFactor c = (1 - c X)⁻¹` in `PowerSeries ℂ`. -/
theorem geomFactor_eq_inv (c : ℂ) : geomFactor c = (1 - PowerSeries.C c * PowerSeries.X)⁻¹ := by
  have hne : PowerSeries.constantCoeff (1 - PowerSeries.C c * PowerSeries.X) ≠ 0 := by simp
  apply (isUnit_one_sub_factor c).mul_left_cancel
  rw [one_sub_mul_geomFactor, PowerSeries.mul_inv_cancel _ hne]

/-- Unramified local Rankin–Selberg inverse Euler polynomial `∏_{i, j} (1 - α_i β_j X)`. -/
@[expose]
noncomputable def cauchyEulerPoly {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) : Polynomial ℂ :=
  ∏ i : Fin n, ∏ j : Fin m, (1 - Polynomial.C (α i * β j) * Polynomial.X)

/-- Complex evaluation of `cauchyEulerPoly α β` at `z ∈ ℂ`. -/
theorem eval_cauchyEulerPoly {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (z : ℂ) :
    (cauchyEulerPoly α β).eval z = ∏ i : Fin n, ∏ j : Fin m, (1 - α i * β j * z) := by
  simp [cauchyEulerPoly, Polynomial.eval_prod]

/-- Unramified local Rankin–Selberg formal Euler series `∏_{i, j} (1 - α_i β_j X)⁻¹`. -/
@[expose]
noncomputable def cauchyEulerSeries {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) : PowerSeries ℂ :=
  ∏ i : Fin n, ∏ j : Fin m, geomFactor (α i * β j)

/-- Constant coefficient normalization `constantCoeff (cauchyEulerSeries α β) = 1`. -/
@[scoped simp]
theorem constantCoeff_cauchyEulerSeries {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) :
    PowerSeries.constantCoeff (cauchyEulerSeries α β) = 1 := by simp [cauchyEulerSeries, map_prod]

private theorem coe_cauchyEulerPoly {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) :
    (cauchyEulerPoly α β : PowerSeries ℂ) =
      ∏ i : Fin n, ∏ j : Fin m, (1 - PowerSeries.C (α i * β j) * PowerSeries.X) := by
  rw [cauchyEulerPoly, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [map_prod]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]

/-- Inverse polynomial relation `(cauchyEulerPoly α β) * cauchyEulerSeries α β = 1`. -/
theorem coe_cauchyEulerPoly_mul_series {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) :
    (cauchyEulerPoly α β : PowerSeries ℂ) * cauchyEulerSeries α β = 1 := by
  rw [coe_cauchyEulerPoly, cauchyEulerSeries, ← prod_mul_distrib]
  refine prod_eq_one fun i _ ↦ ?_
  rw [← prod_mul_distrib]
  exact prod_eq_one fun j _ ↦ one_sub_mul_geomFactor (α i * β j)

/-- Every local Rankin–Selberg formal Euler series is a multiplicative unit in `PowerSeries ℂ`. -/
theorem isUnit_cauchyEulerSeries {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) :
    IsUnit (cauchyEulerSeries α β) :=
  IsUnit.of_mul_eq_one (cauchyEulerPoly α β : PowerSeries ℂ)
    (by rw [mul_comm, coe_cauchyEulerPoly_mul_series])

/-- Exact inverse identity `cauchyEulerSeries α β = (cauchyEulerPoly α β)⁻¹` in `PowerSeries ℂ`. -/
theorem cauchyEulerSeries_eq_inv {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) :
    cauchyEulerSeries α β = (cauchyEulerPoly α β : PowerSeries ℂ)⁻¹ := by
  have hunit : IsUnit (cauchyEulerPoly α β : PowerSeries ℂ) :=
    IsUnit.of_mul_eq_one _ (coe_cauchyEulerPoly_mul_series α β)
  have hne : PowerSeries.constantCoeff (cauchyEulerPoly α β : PowerSeries ℂ) ≠ 0 :=
    isUnit_iff_ne_zero.mp (PowerSeries.isUnit_iff_constantCoeff.mp hunit)
  apply hunit.mul_left_cancel
  rw [coe_cauchyEulerPoly_mul_series, PowerSeries.mul_inv_cancel _ hne]

/-- Symmetry `L_v(X, α × β) = L_v(X, β × α)` of the formal Rankin–Selberg Euler series. -/
theorem cauchyEulerSeries_comm {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) :
    cauchyEulerSeries α β = cauchyEulerSeries β α := by
  rw [cauchyEulerSeries, cauchyEulerSeries, prod_comm]
  exact prod_congr rfl fun j _ ↦ prod_congr rfl fun i _ ↦ by rw [mul_comm (α i) (β j)]

/-- Invariance of `cauchyEulerSeries α β` under Weyl-group permutations `S_n × S_m`. -/
theorem cauchyEulerSeries_perm {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ)
    (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) :
    cauchyEulerSeries (α ∘ σ) (β ∘ τ) = cauchyEulerSeries α β := by
  rw [cauchyEulerSeries, cauchyEulerSeries]
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp σ fun i ↦ ∏ j : Fin m, geomFactor (α i * β (τ j))]
  exact prod_congr rfl fun i _ ↦ Equiv.prod_comp τ fun j ↦ geomFactor (α i * β j)

/-- Isobaric direct-sum multiplicativity in the first Satake alphabet via `Fin.append`. -/
theorem cauchyEulerSeries_append_left {n₁ n₂ m : ℕ}
    (α₁ : Fin n₁ → ℂ) (α₂ : Fin n₂ → ℂ) (β : Fin m → ℂ) :
    cauchyEulerSeries (Fin.append α₁ α₂) β =
      cauchyEulerSeries α₁ β * cauchyEulerSeries α₂ β := by
  simp only [cauchyEulerSeries, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

end GeometricAndEulerSeries

/-! ### 2. Symmetric Polynomials, Jacobi–Trudi Determinants, and Cauchy–Schur Identity -/

section SymmetricAndCauchySchur

/-- Complete homogeneous symmetric polynomial `h_d(α)` evaluated at `α : Fin n → ℂ`. -/
@[expose]
noncomputable def completeSymm {n : ℕ} (α : Fin n → ℂ) (d : ℕ) : ℂ := aeval α (hsymm (Fin n) ℂ d)

/-- Normalization `h_0(α) = 1`. -/
@[scoped simp]
theorem completeSymm_zero {n : ℕ} (α : Fin n → ℂ) : completeSymm α 0 = 1 := by simp [completeSymm]

/-- Degree-one complete homogeneous evaluation `h_1(α) = ∑_i α_i`. -/
theorem completeSymm_one {n : ℕ} (α : Fin n → ℂ) : completeSymm α 1 = ∑ i : Fin n, α i := by
  simp [completeSymm, hsymm_one]

/-- Generating series identity `∑_{d ≥ 0} h_d(α) X^d = ∏_i geomFactor(α_i)` in `PowerSeries ℂ`. -/
theorem mk_completeSymm_eq_prod {n : ℕ} (α : Fin n → ℂ) :
    PowerSeries.mk (fun d ↦ completeSymm α d) = ∏ i : Fin n, geomFactor (α i) := by
  simpa [completeSymm, geomFactor] using (TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (R := ℂ) α)

/-- Integer-indexed complete homogeneous symmetric evaluation `h_k(α)` (`0` for `k < 0`). -/
@[expose]
noncomputable def completeSymmInt {n : ℕ} (α : Fin n → ℂ) (k : ℤ) : ℂ :=
  aeval α (TauCeti.hsymmInt (Fin n) ℂ k)

/-- Agreement of `completeSymmInt` with `completeSymm` on nonnegative integers. -/
@[scoped simp]
theorem completeSymmInt_natCast {n : ℕ} (α : Fin n → ℂ) (d : ℕ) :
    completeSymmInt α (d : ℤ) = completeSymm α d := by simp [completeSymmInt, completeSymm]

/-- Vanishing of `completeSymmInt α k` at negative integer indices `k < 0`. -/
theorem completeSymmInt_of_neg {n : ℕ} (α : Fin n → ℂ) {k : ℤ} (hk : k < 0) :
    completeSymmInt α k = 0 := by rw [completeSymmInt, TauCeti.hsymmInt_of_neg hk, map_zero]

/-- Elementary symmetric polynomial `e_d(α)` evaluated at `α : Fin n → ℂ`. -/
@[expose]
noncomputable def elemSymm {n : ℕ} (α : Fin n → ℂ) (d : ℕ) : ℂ := aeval α (esymm (Fin n) ℂ d)

/-- Degree-one elementary symmetric evaluation `e_1(α) = ∑_i α_i`. -/
theorem elemSymm_one {n : ℕ} (α : Fin n → ℂ) : elemSymm α 1 = ∑ i : Fin n, α i := by
  simp [elemSymm, esymm_one]

/-- Top-degree elementary symmetric evaluation `e_n(α) = ∏_i α_i`. -/
theorem elemSymm_top {n : ℕ} (α : Fin n → ℂ) : elemSymm α n = ∏ i : Fin n, α i := by
  have hpow : powersetCard n (univ : Finset (Fin n)) = {univ} := by
    simpa using powersetCard_self (univ : Finset (Fin n))
  rw [elemSymm, esymm, hpow, sum_singleton, map_prod]
  simp

/-- Multiplicative complete homogeneous symmetric polynomial `h_μ(α)` for a partition `μ`. -/
@[expose]
noncomputable def completeSymmPart {n d : ℕ} (α : Fin n → ℂ) (μ : d.Partition) : ℂ :=
  aeval α (hsymmPart (Fin n) ℂ μ)

/-- Product expansion `h_μ(α) = (μ.parts.map (completeSymm α)).prod`. -/
theorem completeSymmPart_eq_prod {n d : ℕ} (α : Fin n → ℂ) (μ : d.Partition) :
    completeSymmPart α μ = (μ.parts.map (completeSymm α)).prod := by
  rw [completeSymmPart, hsymmPart, map_multiset_prod, Multiset.map_map]
  rfl

/-- Newton power sum `p_k(α) = ∑_{i : Fin n} α_i^k`. -/
@[expose]
def newtonPowSum {n : ℕ} (α : Fin n → ℂ) (k : ℕ) : ℂ := ∑ i : Fin n, α i ^ k

/-- At degree `1`, `p_1(α) = e_1(α)`. -/
theorem newtonPowSum_one {n : ℕ} (α : Fin n → ℂ) : newtonPowSum α 1 = elemSymm α 1 := by
  simp [newtonPowSum, elemSymm_one]

/-- Agreement of `newtonPowSum α k` with `MvPolynomial.psum` evaluation. -/
theorem newtonPowSum_eq_aeval_psum {n : ℕ} (α : Fin n → ℂ) (k : ℕ) :
    newtonPowSum α k = aeval α (psum (Fin n) ℂ k) := by simp [newtonPowSum, psum]

/-- Complex conjugation equivariance `p_k(conj α) = conj(p_k(α))`. -/
theorem newtonPowSum_star {n : ℕ} (α : Fin n → ℂ) (k : ℕ) :
    newtonPowSum (star α) k = star (newtonPowSum α k) := by simp [newtonPowSum]

/-- Schur polynomial `s_μ(α)` of a Young diagram `μ` evaluated at `α : Fin n → ℂ`. -/
@[expose]
noncomputable def schurDiagram {n : ℕ} (α : Fin n → ℂ) (μ : YoungDiagram) : ℂ :=
  aeval α (TauCeti.diagramSchurPoly n ℂ μ)

/-- Schur polynomial `s_μ(α)` of an integer partition `μ : d.Partition` at `α : Fin n → ℂ`. -/
@[expose]
noncomputable def schurPart {n d : ℕ} (α : Fin n → ℂ) (μ : d.Partition) : ℂ :=
  aeval α (TauCeti.schurPoly (Fin n) ℂ μ)

/-- Compatibility between `schurDiagram` and `schurPart` via `YoungDiagram.ofPartition`. -/
theorem schurDiagram_ofPartition {n d : ℕ} (α : Fin n → ℂ) (μ : d.Partition) :
    schurDiagram α (YoungDiagram.ofPartition μ) = schurPart α μ := by
  rw [schurDiagram, schurPart, TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly]

/-- Single-column specialization `s_{(1^d)}(α) = e_d(α)` on `TauCeti.Nat.Partition.ones d`. -/
theorem schurPart_ones {n d : ℕ} (α : Fin n → ℂ) :
    schurPart α (TauCeti.Nat.Partition.ones d) = elemSymm α d := by
  rw [schurPart, TauCeti.schurPoly_ones, elemSymm]

/-- Normalization `s_⊥(α) = 1` on the empty Young diagram. -/
@[scoped simp]
theorem schurDiagram_bot {n : ℕ} (α : Fin n → ℂ) : schurDiagram α ⊥ = 1 := by simp [schurDiagram]

/-- Row-length vanishing: if `n < μ.colLen 0`, then `s_μ(α) = 0`. -/
theorem schurDiagram_eq_zero_of_lt_colLen {n : ℕ} (α : Fin n → ℂ) {μ : YoungDiagram}
    (hμ : n < μ.colLen 0) : schurDiagram α μ = 0 := by
  rw [schurDiagram, TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen hμ, map_zero]

/-- Part-count vanishing: if `n < μ.parts.card`, then `s_μ(α) = 0`. -/
theorem schurPart_eq_zero_of_lt_card {n d : ℕ} (α : Fin n → ℂ) {μ : d.Partition}
    (hμ : n < μ.parts.card) : schurPart α μ = 0 := by
  rw [← schurDiagram_ofPartition]
  exact schurDiagram_eq_zero_of_lt_colLen α (by rwa [YoungDiagram.colLen_zero_ofPartition])

/-- Jacobi–Trudi matrix `(h_{μ_i - i + j}(α))_{0 ≤ i, j < r}` of size `r × r` over `ℂ`. -/
@[expose]
noncomputable def jacobiTrudiMatrix {n : ℕ} (α : Fin n → ℂ) (μ : YoungDiagram) (r : ℕ) :
    Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j : Fin r ↦ completeSymmInt α ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ))

/-- Jacobi–Trudi determinant formula for `schurDiagram α μ` whenever `μ.colLen 0 ≤ r`. -/
theorem schurDiagram_eq_det_jacobiTrudi {n r : ℕ} (α : Fin n → ℂ) (μ : YoungDiagram)
    (hr : μ.colLen 0 ≤ r) : schurDiagram α μ = (jacobiTrudiMatrix α μ r).det := by
  rw [schurDiagram, TauCeti.diagramSchurPoly_eq_det_hsymmInt n μ hr, AlgHom.map_det]
  rfl

/-- Weyl-group symmetry `s_μ(α ∘ σ) = s_μ(α)` of `schurDiagram`. -/
theorem schurDiagram_perm {n : ℕ} (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (μ : YoungDiagram) :
    schurDiagram (α ∘ σ) μ = schurDiagram α μ := by
  rw [schurDiagram, schurDiagram, ← aeval_rename, TauCeti.isSymmetric_diagramSchurPoly n ℂ μ σ]

/-- Scalar homogeneity `s_μ(c • α) = c^{|μ|} s_μ(α)` of `schurDiagram`. -/
theorem schurDiagram_smul {n : ℕ} (c : ℂ) (α : Fin n → ℂ) (μ : YoungDiagram) :
    schurDiagram (fun i ↦ c * α i) μ = c ^ μ.card * schurDiagram α μ := by
  simpa only [schurDiagram, aeval_def] using
    (TauCeti.isHomogeneous_diagramSchurPoly (N := n) (R := ℂ) (μ := μ)).eval₂_const_mul
      (algebraMap ℂ ℂ) α c

/-- Complex conjugation equivariance `s_μ(conj α) = conj(s_μ(α))` for Young diagrams. -/
theorem schurDiagram_star {n : ℕ} (α : Fin n → ℂ) (μ : YoungDiagram) :
    schurDiagram (star α) μ = star (schurDiagram α μ) := by
  simp only [schurDiagram, aeval_eq_eval, TauCeti.eval_diagramSchurPoly, Pi.star_apply, star_sum,
    star_prod, star_pow]

private theorem schurPart_star {n d : ℕ} (α : Fin n → ℂ) (μ : d.Partition) :
    schurPart (star α) μ = star (schurPart α μ) := by
  rw [← schurDiagram_ofPartition, ← schurDiagram_ofPartition, schurDiagram_star]

/-- Semistandard-tableau triangle inequality `‖s_μ(α)‖ ≤ s_μ(‖α‖)` for any Satake tuple. -/
theorem norm_schurDiagram_le {n : ℕ} (α : Fin n → ℂ) (μ : YoungDiagram) :
    ‖schurDiagram α μ‖ ≤ (schurDiagram (fun i ↦ (‖α i‖ : ℂ)) μ).re := by
  simp only [schurDiagram, aeval_eq_eval, TauCeti.eval_diagramSchurPoly]
  calc
    ‖∑ T : TauCeti.BoundedSSYT n μ, ∏ i : Fin n, α i ^ TauCeti.BoundedSSYT.weight T i‖
      ≤ ∑ T : TauCeti.BoundedSSYT n μ, ‖∏ i : Fin n, α i ^ TauCeti.BoundedSSYT.weight T i‖ :=
        norm_sum_le _ _
    _ = ∑ T : TauCeti.BoundedSSYT n μ, ∏ i : Fin n, ‖α i‖ ^ TauCeti.BoundedSSYT.weight T i := by
        refine sum_congr rfl fun T _ ↦ ?_
        rw [norm_prod]
        exact prod_congr rfl fun i _ ↦ norm_pow _ _
    _ = _ := by
        have hcast :
            (∑ T : TauCeti.BoundedSSYT n μ,
              ∏ i : Fin n, (‖α i‖ : ℂ) ^ TauCeti.BoundedSSYT.weight T i) =
              (((∑ T : TauCeti.BoundedSSYT n μ,
                ∏ i : Fin n, ‖α i‖ ^ TauCeti.BoundedSSYT.weight T i) : ℝ) : ℂ) := by
          push_cast
          rfl
        rw [hcast, Complex.ofReal_re]

private theorem schurDiagram_norm_eq_ofReal_re {n : ℕ} (α : Fin n → ℂ) (μ : YoungDiagram) :
    schurDiagram (fun i ↦ (‖α i‖ : ℂ)) μ =
      (((schurDiagram (fun i ↦ (‖α i‖ : ℂ)) μ).re : ℝ) : ℂ) := by
  have hstar : star (fun i : Fin n ↦ (‖α i‖ : ℂ)) = fun i : Fin n ↦ (‖α i‖ : ℂ) := by
    ext i
    simp
  have him : (schurDiagram (fun i ↦ (‖α i‖ : ℂ)) μ).im = 0 :=
    Complex.conj_eq_iff_im.mp (hstar ▸ schurDiagram_star (fun i ↦ (‖α i‖ : ℂ)) μ).symm
  exact Complex.ext rfl (by simp [him])

/-- Finite set of partitions `μ : d.Partition` of length `ℓ(μ) = μ.parts.card ≤ r`. -/
@[expose]
noncomputable def boundedPartitions (d r : ℕ) : Finset d.Partition :=
  univ.filter fun μ : d.Partition ↦ μ.parts.card ≤ r

/-- Membership characterization for `boundedPartitions d r`. -/
@[scoped simp]
theorem mem_boundedPartitions_iff {d r : ℕ} (μ : d.Partition) :
    μ ∈ boundedPartitions d r ↔ μ.parts.card ≤ r := by simp [boundedPartitions]

/-- Full-partition Cauchy–Schur coefficient identity in degree `d`. -/
theorem coeff_cauchyEulerSeries_eq_sum_part {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (d : ℕ) :
    PowerSeries.coeff d (cauchyEulerSeries α β) =
      ∑ μ : d.Partition, schurPart α μ * schurPart β μ := by
  have hcoeff := congrArg (PowerSeries.coeff d)
    (TauCeti.mk_sum_aeval_schurPoly_mul_aeval_schurPoly (R := ℂ) α β)
  simpa [PowerSeries.coeff_mk, cauchyEulerSeries, geomFactor, schurPart] using hcoeff.symm

/-- Truncated Cauchy–Schur coefficient identity over partitions of length `ℓ(μ) ≤ min n m`. -/
theorem coeff_cauchyEulerSeries_eq_sum_bounded {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (d : ℕ) :
    PowerSeries.coeff d (cauchyEulerSeries α β) =
      ∑ μ ∈ boundedPartitions d (min n m), schurPart α μ * schurPart β μ := by
  rw [coeff_cauchyEulerSeries_eq_sum_part]
  refine (sum_subset (subset_univ _) fun μ _ hnot ↦ ?_).symm
  rw [mem_boundedPartitions_iff, not_le, min_lt_iff] at hnot
  rcases hnot with hn | hm
  · rw [schurPart_eq_zero_of_lt_card α hn, zero_mul]
  · rw [schurPart_eq_zero_of_lt_card β hm, mul_zero]

/-- Formal Cauchy–Schur identity in `PowerSeries ℂ`. -/
theorem cauchyEulerSeries_eq_mk_schur {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) :
    cauchyEulerSeries α β =
      PowerSeries.mk fun d ↦
        ∑ μ ∈ boundedPartitions d (min n m), schurPart α μ * schurPart β μ := by
  ext d
  rw [PowerSeries.coeff_mk, coeff_cauchyEulerSeries_eq_sum_bounded]

/-- Unramified scalar character twist covariance of the formal Rankin–Selberg coefficients. -/
theorem coeff_cauchyEulerSeries_smul {n m : ℕ} (c : ℂ) (α : Fin n → ℂ) (β : Fin m → ℂ) (d : ℕ) :
    PowerSeries.coeff d (cauchyEulerSeries (fun i ↦ c * α i) β) =
      c ^ d * PowerSeries.coeff d (cauchyEulerSeries α β) := by
  rw [coeff_cauchyEulerSeries_eq_sum_part, coeff_cauchyEulerSeries_eq_sum_part, mul_sum]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [← schurDiagram_ofPartition, ← schurDiagram_ofPartition (α := α), schurDiagram_smul,
    YoungDiagram.card_ofPartition, mul_assoc]

/-- Complex rational Rankin–Selberg Euler factor `∏_{i, j} (1 - α_i β_j z)⁻¹`. -/
@[expose]
noncomputable def eulerFactorVal {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (z : ℂ) : ℂ :=
  ∏ i : Fin n, ∏ j : Fin m, (1 - α i * β j * z)⁻¹

/-- On the open polydisk `∀ i j, ‖α_i β_j z‖ < 1`, `eulerFactorVal α β z` is the reciprocal of
`(cauchyEulerPoly α β).eval z`. -/
theorem eval_cauchyEulerPoly_mul_val {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) {z : ℂ}
    (hz : ∀ i : Fin n, ∀ j : Fin m, ‖α i * β j * z‖ < 1) :
    (cauchyEulerPoly α β).eval z * eulerFactorVal α β z = 1 := by
  rw [eval_cauchyEulerPoly, eulerFactorVal, ← prod_mul_distrib]
  refine prod_eq_one fun i _ ↦ ?_
  rw [← prod_mul_distrib]
  refine prod_eq_one fun j _ ↦ mul_inv_cancel₀ fun h0 ↦ lt_irrefl (1 : ℝ) ?_
  have hlt := hz i j
  rwa [(sub_eq_zero.mp h0).symm, norm_one] at hlt

private theorem summable_norm_and_hasSum_prod_geom {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) {z : ℂ} (hz : ∀ k ∈ s, ‖c k * z‖ < 1) :
    (Summable fun d : ℕ ↦ ‖PowerSeries.coeff d (∏ k ∈ s, geomFactor (c k)) * z ^ d‖) ∧
      HasSum (fun d : ℕ ↦ PowerSeries.coeff d (∏ k ∈ s, geomFactor (c k)) * z ^ d)
        (∏ k ∈ s, (1 - c k * z)⁻¹) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 (d : ℕ) : PowerSeries.coeff d (∏ k ∈ (∅ : Finset ι), geomFactor (c k)) * z ^ d =
        if d = 0 then (1 : ℂ) else 0 := by
      rcases d with _ | d
      · simp
      · simp
    have hn0 (d : ℕ) : ‖if d = 0 then (1 : ℂ) else 0‖ = if d = 0 then (1 : ℝ) else 0 := by
      rcases d with _ | d
      · simp
      · simp
    simp_rw [h0, hn0, prod_empty]
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun d hd ↦ ?_, hasSum_ite_eq 0 (1 : ℂ)⟩
    simpa using hd
  | @insert a s ha ih =>
    have hza : ‖c a * z‖ < 1 := hz a (mem_insert_self a s)
    obtain ⟨hns, hsums⟩ := ih fun k hk ↦ hz k (mem_insert_of_mem hk)
    have hna : Summable fun d : ℕ ↦ ‖(c a * z) ^ d‖ := by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hza
    have hsuma : HasSum (fun d : ℕ ↦ (c a * z) ^ d) (1 - c a * z)⁻¹ :=
      hasSum_geometric_of_norm_lt_one hza
    have hconv_eq : ∀ d : ℕ,
        PowerSeries.coeff d (∏ k ∈ insert a s, geomFactor (c k)) * z ^ d =
          ∑ kl ∈ antidiagonal d,
            ((c a * z) ^ kl.1) *
              (PowerSeries.coeff kl.2 (∏ k ∈ s, geomFactor (c k)) * z ^ kl.2) := fun d ↦ by
      rw [prod_insert ha, PowerSeries.coeff_mul, sum_mul]
      refine sum_congr rfl fun kl hkl ↦ ?_
      rw [coeff_geomFactor, mul_pow, ← mem_antidiagonal.mp hkl, pow_add]
      ring
    have hn_ins :
        Summable fun d : ℕ ↦
          ‖PowerSeries.coeff d (∏ k ∈ insert a s, geomFactor (c k)) * z ^ d‖ := by
      simpa only [hconv_eq] using summable_norm_sum_mul_antidiagonal_of_summable_norm hna hns
    have htsum :
        (∑' d : ℕ, PowerSeries.coeff d (∏ k ∈ insert a s, geomFactor (c k)) * z ^ d) =
          ∏ k ∈ insert a s, (1 - c k * z)⁻¹ := by
      simp_rw [hconv_eq]
      rw [prod_insert ha, ← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hna hns,
        hsuma.tsum_eq, hsums.tsum_eq]
    have hgoal := hn_ins.of_norm.hasSum
    rw [htsum] at hgoal
    exact ⟨hn_ins, hgoal⟩

/-- Absolute summability of the complex Cauchy–Schur power series on `∀ i j, ‖α_i β_j z‖ < 1`. -/
theorem summable_norm_cauchySchur {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) {z : ℂ}
    (hz : ∀ i : Fin n, ∀ j : Fin m, ‖α i * β j * z‖ < 1) :
    Summable fun d : ℕ ↦
      ‖(∑ μ ∈ boundedPartitions d (min n m), schurPart α μ * schurPart β μ) * z ^ d‖ := by
  have hprod := (summable_norm_and_hasSum_prod_geom (univ : Finset (Fin n × Fin m))
    (fun p : Fin n × Fin m ↦ α p.1 * β p.2) (fun p _ ↦ hz p.1 p.2)).1
  have heq : (∏ p ∈ (univ : Finset (Fin n × Fin m)), geomFactor (α p.1 * β p.2)) =
      cauchyEulerSeries α β :=
    Fintype.prod_prod_type fun p : Fin n × Fin m ↦ geomFactor (α p.1 * β p.2)
  simpa only [heq, coeff_cauchyEulerSeries_eq_sum_bounded] using hprod

/-- Convergent complex Cauchy–Schur evaluation identity on `∀ i j, ‖α_i β_j z‖ < 1`. -/
theorem hasSum_cauchySchur_eval {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) {z : ℂ}
    (hz : ∀ i : Fin n, ∀ j : Fin m, ‖α i * β j * z‖ < 1) :
    HasSum
      (fun d : ℕ ↦
        (∑ μ ∈ boundedPartitions d (min n m), schurPart α μ * schurPart β μ) * z ^ d)
      (eulerFactorVal α β z) := by
  have hprod := (summable_norm_and_hasSum_prod_geom (univ : Finset (Fin n × Fin m))
    (fun p : Fin n × Fin m ↦ α p.1 * β p.2) (fun p _ ↦ hz p.1 p.2)).2
  have heq1 : (∏ p ∈ (univ : Finset (Fin n × Fin m)), geomFactor (α p.1 * β p.2)) =
      cauchyEulerSeries α β :=
    Fintype.prod_prod_type fun p : Fin n × Fin m ↦ geomFactor (α p.1 * β p.2)
  have heq2 : (∏ p ∈ (univ : Finset (Fin n × Fin m)), (1 - α p.1 * β p.2 * z)⁻¹) =
      eulerFactorVal α β z :=
    Fintype.prod_prod_type fun p : Fin n × Fin m ↦ (1 - α p.1 * β p.2 * z)⁻¹
  simpa only [heq1, heq2, coeff_cauchyEulerSeries_eq_sum_bounded] using hprod

end SymmetricAndCauchySchur

/-! ### 3. Casselman–Shalika Unramified Whittaker Values and Jacquet–Shalika Torus Sum -/

section CasselmanShalika

/-- Dominant torus coweight predicate `λ_0 ≥ λ_1 ≥ ⋯ ≥ λ_{n-1}` on `Fin n → ℕ`. -/
@[expose]
def IsDominantWeight {n : ℕ} (lam : Fin n → ℕ) : Prop := ∀ i j : Fin n, i ≤ j → lam j ≤ lam i

/-- Total degree (coweight valuation sum) `|λ| = ∑_{i : Fin n} λ_i`. -/
@[expose]
def weightDegree {n : ℕ} (lam : Fin n → ℕ) : ℕ := ∑ i : Fin n, lam i

/-- Real Weyl half-sum pairing `⟨ρ, λ⟩ = ∑_{i : Fin n} ((n - 1 - 2i) / 2) λ_i`. -/
@[expose]
noncomputable def weylHalfSumPair {n : ℕ} (lam : Fin n → ℕ) : ℝ :=
  ∑ i : Fin n, (((n : ℝ) - 1 - 2 * (i : ℝ)) / 2) * (lam i : ℝ)

/-- Borel modulus half-power `δ_B^{1/2}(diag(ϖ^λ)) = q^{-⟨ρ, λ⟩}` in `ℂ` via real power. -/
@[expose]
noncomputable def borelHalfModulus {n : ℕ} (lam : Fin n → ℕ) (q : ℕ) : ℂ :=
  (((q : ℝ) ^ (-weylHalfSumPair lam) : ℝ) : ℂ)

/-- Inverse Borel modulus `δ_B^{-1}(diag(ϖ^λ)) = q^{2⟨ρ, λ⟩}` in `ℂ` via real power. -/
@[expose]
noncomputable def invBorelModulus {n : ℕ} (lam : Fin n → ℕ) (q : ℕ) : ℂ :=
  (((q : ℝ) ^ (2 * weylHalfSumPair lam) : ℝ) : ℂ)

/-- Nonnegativity `0 ≤ ⟨ρ, λ⟩` of `weylHalfSumPair` on every dominant coweight `λ`. -/
theorem weylHalfSumPair_nonneg {n : ℕ} {lam : Fin n → ℕ} (hdom : IsDominantWeight lam) :
    0 ≤ weylHalfSumPair lam := by
  let revE : Fin n ≃ Fin n := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  have hrev := (Equiv.sum_comp revE fun i : Fin n ↦
    (((n : ℝ) - 1 - 2 * (i : ℝ)) / 2) * (lam i : ℝ)).symm
  have hrel (i : Fin n) : ((i.rev : ℕ) : ℝ) + (i : ℝ) + 1 = (n : ℝ) := by
    have hv := Fin.val_rev i
    have hlt := i.isLt
    exact_mod_cast (by omega : (i.rev : ℕ) + (i : ℕ) + 1 = n)
  have htwo : 2 * weylHalfSumPair lam =
      ∑ i : Fin n, (((n : ℝ) - 1 - 2 * (i : ℝ)) / 2) * ((lam i : ℝ) - (lam i.rev : ℝ)) := by
    rw [two_mul, weylHalfSumPair]
    nth_rw 2 [hrev]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    have hc : (n : ℝ) - 1 - 2 * ((i.rev : ℕ) : ℝ) = -((n : ℝ) - 1 - 2 * (i : ℝ)) := by
      linarith [hrel i]
    change _ + (((n : ℝ) - 1 - 2 * ((i.rev : ℕ) : ℝ)) / 2) * (lam i.rev : ℝ) = _
    rw [hc]
    ring
  have hnn : 0 ≤ 2 * weylHalfSumPair lam := by
    rw [htwo]
    refine sum_nonneg fun i _ ↦ ?_
    rcases le_total i i.rev with hij | hji
    · have h1 : (i : ℝ) ≤ ((i.rev : ℕ) : ℝ) := by exact_mod_cast hij
      have h2 : (lam i.rev : ℝ) ≤ (lam i : ℝ) := by exact_mod_cast hdom i i.rev hij
      exact mul_nonneg (by linarith [hrel i]) (sub_nonneg.mpr h2)
    · have h1 : ((i.rev : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hji
      have h2 : (lam i : ℝ) ≤ (lam i.rev : ℝ) := by exact_mod_cast hdom i.rev i hji
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hrel i]) (sub_nonpos.mpr h2)
  linarith

/-- Normalization `borelHalfModulus 0 q = 1`. -/
@[scoped simp]
theorem borelHalfModulus_zero (n q : ℕ) : borelHalfModulus (0 : Fin n → ℕ) q = 1 := by
  simp [borelHalfModulus, weylHalfSumPair]

/-- Coordinate product formula for `borelHalfModulus lam q` when `2 ≤ q`. -/
theorem borelHalfModulus_eq_prod {n q : ℕ} (hq : 2 ≤ q) (lam : Fin n → ℕ) :
    borelHalfModulus lam q =
      ∏ i : Fin n, (((q : ℝ) ^ (-(((n : ℝ) - 1 - 2 * (i : ℝ)) / 2) * (lam i : ℝ)) : ℝ) : ℂ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  rw [borelHalfModulus, weylHalfSumPair]
  have hsum : -(∑ i : Fin n, (((n : ℝ) - 1 - 2 * (i : ℝ)) / 2) * (lam i : ℝ)) =
      ∑ i : Fin n, -(((n : ℝ) - 1 - 2 * (i : ℝ)) / 2) * (lam i : ℝ) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, Real.rpow_sum_of_pos hqpos]
  push_cast
  rfl

/-- Exact cancellation `δ_B^{1/2}(λ, q) * δ_B^{1/2}(λ, q) * δ_B^{-1}(λ, q) = 1` for `2 ≤ q`. -/
theorem borelHalfModulus_sq_mul_inv {n q : ℕ} (hq : 2 ≤ q) (lam : Fin n → ℕ) :
    borelHalfModulus lam q * borelHalfModulus lam q * invBorelModulus lam q = 1 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  rw [borelHalfModulus, invBorelModulus]
  norm_cast
  rw [← Real.rpow_add hqpos, ← Real.rpow_add hqpos,
    (by ring : -weylHalfSumPair lam + -weylHalfSumPair lam + 2 * weylHalfSumPair lam = 0),
    Real.rpow_zero]

/-- Dominant-cone Schur evaluation on `Fin n → ℕ`, vanishing off dominant coweights. -/
@[expose]
noncomputable def schurWeight {n : ℕ} (α : Fin n → ℂ) (lam : Fin n → ℕ) : ℂ := by
  classical
  exact if h : Antitone lam then schurDiagram α (YoungDiagram.ofRowLensFin lam h) else 0

/-- Unfolding of `schurWeight` on dominant coweights. -/
theorem schurWeight_of_dominant {n : ℕ} (α : Fin n → ℂ) {lam : Fin n → ℕ}
    (hdom : IsDominantWeight lam) :
    schurWeight α lam = schurDiagram α (YoungDiagram.ofRowLensFin lam hdom) := by
  classical
  have hant : Antitone lam := hdom
  simp [schurWeight, hant]

/-- Off-dominant vanishing of `schurWeight`. -/
theorem schurWeight_of_not_dominant {n : ℕ} (α : Fin n → ℂ) {lam : Fin n → ℕ}
    (hnd : ¬ IsDominantWeight lam) : schurWeight α lam = 0 := by
  classical
  have hna : ¬ Antitone lam := hnd
  simp [schurWeight, hna]

/-- Normalized Casselman–Shalika unramified spherical Whittaker evaluation
`W_v^0(λ, q, α) = δ_B^{1/2}(λ, q) · s_λ(α)` on `λ : Fin n → ℕ`. -/
@[expose]
noncomputable def casselmanWhittaker {n : ℕ} (lam : Fin n → ℕ) (q : ℕ) (α : Fin n → ℂ) : ℂ :=
  borelHalfModulus lam q * schurWeight α lam

/-- Off-dominant vanishing `casselmanWhittaker lam q α = 0` when `¬ IsDominantWeight lam`. -/
theorem casselmanWhittaker_of_not_dominant {n : ℕ} {lam : Fin n → ℕ} (q : ℕ) (α : Fin n → ℂ)
    (hnd : ¬ IsDominantWeight lam) : casselmanWhittaker lam q α = 0 := by
  rw [casselmanWhittaker, schurWeight_of_not_dominant α hnd, mul_zero]

/-- Spherical normalization `W_v^0(0, q, α) = 1`. -/
@[scoped simp]
theorem casselmanWhittaker_zero {n : ℕ} (q : ℕ) (α : Fin n → ℂ) :
    casselmanWhittaker (0 : Fin n → ℕ) q α = 1 := by
  have hant : Antitone (0 : Fin n → ℕ) := fun _ _ _ ↦ le_rfl
  have hbot : YoungDiagram.ofRowLensFin (0 : Fin n → ℕ) hant = ⊥ := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    by_cases hi : i < n
    · simpa using YoungDiagram.rowLen_ofRowLensFin (0 : Fin n → ℕ) hant ⟨i, hi⟩
    · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le (0 : Fin n → ℕ) hant
        (Nat.le_of_not_lt hi), YoungDiagram.rowLen_bot]
  rw [casselmanWhittaker, borelHalfModulus_zero, one_mul, schurWeight_of_dominant α hant,
    hbot, schurDiagram_bot]

/-- The `k`-th fundamental coweight `ϖ_k = (1, …, 1, 0, …, 0)` on `Fin n` (`k` leading ones). -/
@[expose]
def fundWeight (n k : ℕ) : Fin n → ℕ := fun i ↦ if (i : ℕ) < k then 1 else 0

/-- Every fundamental coweight `fundWeight n k` is dominant. -/
theorem isDominantWeight_fundWeight (n k : ℕ) : IsDominantWeight (fundWeight n k) := by
  intro i j hij
  have hij' : (i : ℕ) ≤ (j : ℕ) := hij
  by_cases hjk : (j : ℕ) < k
  · simp [fundWeight, hjk, show (i : ℕ) < k by omega]
  · simp [fundWeight, hjk]

/-- Casselman–Shalika evaluation at `fundWeight n k` (`k ≤ n`) equals `δ_B^{1/2}(ϖ_k, q) e_k(α)`. -/
theorem casselmanWhittaker_fundWeight {n k : ℕ} (hk : k ≤ n) (q : ℕ) (α : Fin n → ℂ) :
    casselmanWhittaker (fundWeight n k) q α =
      borelHalfModulus (fundWeight n k) q * elemSymm α k := by
  have hant : Antitone (fundWeight n k) := isDominantWeight_fundWeight n k
  rw [casselmanWhittaker, schurWeight_of_dominant α hant]
  congr 1
  have hcard : (YoungDiagram.ofRowLensFin (fundWeight n k) hant).card = k := by
    rw [YoungDiagram.card_ofRowLensFin]
    simp only [fundWeight]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < k then 1 else 0) n, ← sum_filter]
    have hsub : (range n).filter (· < k) = range k := by
      ext i
      simp only [mem_filter, mem_range]
      omega
    simp [hsub]
  have hrow0 : (YoungDiagram.ofRowLensFin (fundWeight n k) hant).rowLen 0 ≤ 1 := by
    by_cases hn0 : 0 < n
    · rw [show (0 : ℕ) = (⟨0, hn0⟩ : Fin n) from rfl,
        YoungDiagram.rowLen_ofRowLensFin (fundWeight n k) hant ⟨0, hn0⟩]
      by_cases hk0 : 0 < k
      · simp [fundWeight, hk0]
      · simp [fundWeight, hk0]
    · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le (fundWeight n k) hant (by omega)]
      exact Nat.zero_le 1
  rw [schurDiagram, TauCeti.diagramSchurPoly_eq_esymm_of_rowLen_le_one hrow0, hcard, elemSymm]

/-- First fundamental coweight Hecke eigenvalue `W_v^0(ϖ_1, q, α) = q^{-(n - 1) / 2} e_1(α)`. -/
theorem casselmanWhittaker_first_fund {n : ℕ} (hn : 1 ≤ n) (q : ℕ) (α : Fin n → ℂ) :
    casselmanWhittaker (fundWeight n 1) q α =
      (((q : ℝ) ^ (-(((n : ℝ) - 1) / 2)) : ℝ) : ℂ) * elemSymm α 1 := by
  rw [casselmanWhittaker_fundWeight hn q α]
  congr 1
  rw [borelHalfModulus, weylHalfSumPair, sum_eq_single ⟨0, hn⟩]
  · simp [fundWeight]
  · intro i _ hi0
    have hnot : ¬ (i : ℕ) < 1 := by
      have hne : (i : ℕ) ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      omega
    simp [fundWeight, hnot]
  · exact fun hmem ↦ absurd (mem_univ _) hmem

private theorem sum_range_cast_real (m : ℕ) :
    ∑ k ∈ range m, (k : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-- Top fundamental coweight central-character identity `W_v^0(ϖ_n, q, α) = ∏_i α_i`. -/
theorem casselmanWhittaker_top_fund {n : ℕ} (q : ℕ) (α : Fin n → ℂ) :
    casselmanWhittaker (fundWeight n n) q α = ∏ i : Fin n, α i := by
  rw [casselmanWhittaker_fundWeight le_rfl q α, elemSymm_top]
  have hw0 : weylHalfSumPair (fundWeight n n) = 0 := by
    rw [weylHalfSumPair]
    have hfun : ∀ i : Fin n,
        (((n : ℝ) - 1 - 2 * (i : ℝ)) / 2) * ((fundWeight n n i : ℕ) : ℝ) =
          (((n : ℝ) - 1) / 2) - (i : ℝ) := fun i ↦ by
      simp only [fundWeight, i.isLt, ↓reduceIte, Nat.cast_one, mul_one]
      ring
    simp only [hfun, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k : ℝ)) n, sum_range_cast_real n]
    ring
  simp [borelHalfModulus, hw0]

/-- Finite set of dominant coweights `λ : Fin n → ℕ` of total degree `∑_i λ_i = d`. -/
@[expose]
def dominantWeightsOfDeg (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Finset.piAntidiag univ d).filter fun lam : Fin n → ℕ ↦ ∀ i j : Fin n, i ≤ j → lam j ≤ lam i

/-- Membership characterization for `dominantWeightsOfDeg n d`. -/
theorem mem_dominantWeightsOfDeg_iff {n d : ℕ} (lam : Fin n → ℕ) :
    lam ∈ dominantWeightsOfDeg n d ↔ IsDominantWeight lam ∧ weightDegree lam = d := by
  simp only [dominantWeightsOfDeg, mem_filter, Finset.mem_piAntidiag, mem_univ,
    implies_true, and_true, IsDominantWeight, weightDegree]
  exact and_comm

/-- Bijection between `dominantWeightsOfDeg n d` and `boundedPartitions d n`. -/
theorem sum_dominantWeightsOfDeg_eq {n d : ℕ} {M : Type*} [AddCommMonoid M]
    (F : YoungDiagram → M) :
    ∑ lam ∈ dominantWeightsOfDeg n d,
        F (if h : Antitone lam then YoungDiagram.ofRowLensFin lam h else ⊥) =
      ∑ μ ∈ boundedPartitions d n, F (YoungDiagram.ofPartition μ) := by
  refine Finset.sum_bij'
    (fun lam hlam ↦ by
      have hmem := (mem_dominantWeightsOfDeg_iff lam).mp hlam
      have hant : Antitone lam := hmem.1
      have hcard : (YoungDiagram.ofRowLensFin lam hant).card = d := by
        rw [YoungDiagram.card_ofRowLensFin, ← weightDegree, hmem.2]
      exact (YoungDiagram.ofRowLensFin lam hant).toPartition hcard)
    (fun μ _ ↦ fun i : Fin n ↦ (YoungDiagram.ofPartition μ).rowLen i)
    (fun lam hlam ↦ ?_) (fun μ hμ ↦ ?_) (fun lam hlam ↦ ?_) (fun μ hμ ↦ ?_) (fun lam hlam ↦ ?_)
  · have hant : Antitone lam := ((mem_dominantWeightsOfDeg_iff lam).mp hlam).1
    rw [mem_boundedPartitions_iff, ← YoungDiagram.colLen_zero_ofPartition,
      YoungDiagram.ofPartition_toPartition]
    exact YoungDiagram.colLen_zero_ofRowLensFin_le lam hant
  · rw [mem_boundedPartitions_iff] at hμ
    rw [mem_dominantWeightsOfDeg_iff]
    refine ⟨fun i j hij ↦ (YoungDiagram.ofPartition μ).rowLen_anti i j hij, ?_⟩
    rw [weightDegree, Fin.sum_univ_eq_sum_range (YoungDiagram.ofPartition μ).rowLen n,
      ← YoungDiagram.card_eq_sum_range_rowLen _
        ((YoungDiagram.colLen_zero_ofPartition μ).trans_le hμ),
      YoungDiagram.card_ofPartition]
  · have hant : Antitone lam := ((mem_dominantWeightsOfDeg_iff lam).mp hlam).1
    ext i
    rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.rowLen_ofRowLensFin lam hant i]
  · rw [mem_boundedPartitions_iff] at hμ
    apply YoungDiagram.ofPartition_injective
    rw [YoungDiagram.ofPartition_toPartition]
    exact YoungDiagram.ofRowLensFin_rowLen (YoungDiagram.ofPartition μ)
      ((YoungDiagram.colLen_zero_ofPartition μ).trans_le hμ)
  · have hant : Antitone lam := ((mem_dominantWeightsOfDeg_iff lam).mp hlam).1
    simp only [hant, ↓reduceDIte, YoungDiagram.ofPartition_toPartition]

private theorem whittaker_prod_eq_schurWeight {n q : ℕ} (hq : 2 ≤ q) (α β : Fin n → ℂ)
    (lam : Fin n → ℕ) :
    casselmanWhittaker lam q α * casselmanWhittaker lam q β * invBorelModulus lam q =
      schurWeight α lam * schurWeight β lam := by
  calc
    casselmanWhittaker lam q α * casselmanWhittaker lam q β * invBorelModulus lam q
      = (borelHalfModulus lam q * borelHalfModulus lam q * invBorelModulus lam q) *
          (schurWeight α lam * schurWeight β lam) := by
        simp only [casselmanWhittaker]
        ring
    _ = schurWeight α lam * schurWeight β lam := by rw [borelHalfModulus_sq_mul_inv hq lam, one_mul]

/-- Equality between the degree-`d` dominant Whittaker shell and the Schur sum for `2 ≤ q`. -/
theorem sum_dominantWeights_whittaker_eq {n q d : ℕ} (hq : 2 ≤ q) (α β : Fin n → ℂ) :
    ∑ lam ∈ dominantWeightsOfDeg n d,
        casselmanWhittaker lam q α * casselmanWhittaker lam q β * invBorelModulus lam q =
      ∑ μ ∈ boundedPartitions d n, schurPart α μ * schurPart β μ := by
  let G : YoungDiagram → ℂ := fun D ↦ schurDiagram α D * schurDiagram β D
  have hterm : ∀ lam ∈ dominantWeightsOfDeg n d,
      casselmanWhittaker lam q α * casselmanWhittaker lam q β * invBorelModulus lam q =
        G (if h : Antitone lam then YoungDiagram.ofRowLensFin lam h else ⊥) := fun lam hlam ↦ by
    have hant : Antitone lam := ((mem_dominantWeightsOfDeg_iff lam).mp hlam).1
    simp [G, whittaker_prod_eq_schurWeight hq, schurWeight_of_dominant _ hant, hant]
  rw [sum_congr rfl hterm, sum_dominantWeightsOfDeg_eq G]
  exact sum_congr rfl fun μ _ ↦ by simp only [G, schurDiagram_ofPartition]

private theorem cpow_neg_nat_mul_eq_pow {q : ℕ} (hq : 2 ≤ q) (s : ℂ) (d : ℕ) :
    (q : ℂ) ^ (-(d : ℂ) * s) = ((q : ℂ) ^ (-s)) ^ d := by
  have hqne : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [Complex.cpow_def_of_ne_zero hqne, Complex.cpow_def_of_ne_zero hqne, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- Degree-graded Jacquet–Shalika unramified Whittaker torus-sum identity on `GL_n × GL_n`. -/
theorem hasSum_jacquetShalika_graded {n q : ℕ} (hq : 2 ≤ q) (α β : Fin n → ℂ) {s : ℂ}
    (hs : ∀ i j : Fin n, ‖α i * β j * (q : ℂ) ^ (-s)‖ < 1) :
    HasSum
      (fun d : ℕ ↦
        (∑ lam ∈ dominantWeightsOfDeg n d,
          casselmanWhittaker lam q α * casselmanWhittaker lam q β * invBorelModulus lam q) *
          (q : ℂ) ^ (-(d : ℂ) * s))
      (eulerFactorVal α β ((q : ℂ) ^ (-s))) := by
  have hcs := hasSum_cauchySchur_eval α β hs
  rw [min_self] at hcs
  refine hcs.congr_fun fun d ↦ ?_
  rw [sum_dominantWeights_whittaker_eq hq α β, cpow_neg_nat_mul_eq_pow hq s d]

/-- Unconditional Jacquet–Shalika unramified Whittaker torus-sum identity directly over the full
coweight lattice `lam : Fin n → ℕ` (vanishing off dominant coweights). -/
theorem hasSum_jacquetShalika_torus {n q : ℕ} (hq : 2 ≤ q) (α β : Fin n → ℂ) {s : ℂ}
    (hs : ∀ i j : Fin n, ‖α i * β j * (q : ℂ) ^ (-s)‖ < 1) :
    HasSum
      (fun lam : Fin n → ℕ ↦
        casselmanWhittaker lam q α * casselmanWhittaker lam q β * invBorelModulus lam q *
          (q : ℂ) ^ (-(weightDegree lam : ℂ) * s))
      (eulerFactorVal α β ((q : ℂ) ^ (-s))) := by
  let z : ℂ := (q : ℂ) ^ (-s)
  let F : (Fin n → ℕ) → ℂ := fun lam ↦
    casselmanWhittaker lam q α * casselmanWhittaker lam q β * invBorelModulus lam q *
      (q : ℂ) ^ (-(weightDegree lam : ℂ) * s)
  have hF_dom (lam : Fin n → ℕ) : F lam =
      schurWeight α lam * schurWeight β lam * z ^ weightDegree lam := by
    simp only [F, whittaker_prod_eq_schurWeight hq, cpow_neg_nat_mul_eq_pow hq s, z]
  let αN : Fin n → ℂ := fun i ↦ (‖α i‖ : ℂ)
  let βN : Fin n → ℂ := fun j ↦ (‖β j‖ : ℂ)
  have hzN (i j : Fin n) : ‖αN i * βN j * (‖z‖ : ℂ)‖ < 1 := by simpa [αN, βN] using hs i j
  let e : (Σ d : ℕ, ↑(Finset.piAntidiag (univ : Finset (Fin n)) d)) ≃ (Fin n → ℕ) :=
    { toFun := fun p ↦ p.2.1
      invFun := fun lam ↦ ⟨weightDegree lam, ⟨lam, by simp [Finset.mem_piAntidiag, weightDegree]⟩⟩
      left_inv := fun ⟨d, ⟨lam, hlam⟩⟩ ↦ by
        have hd : weightDegree lam = d := by simpa [Finset.mem_piAntidiag, weightDegree] using hlam
        subst hd
        rfl
      right_inv := fun _ ↦ rfl }
  have hsub (d : ℕ) : dominantWeightsOfDeg n d ⊆ Finset.piAntidiag univ d :=
    fun _ hx ↦ (mem_filter.mp hx).1
  have hvan {d : ℕ} {lam : Fin n → ℕ} (hpi : lam ∈ Finset.piAntidiag univ d)
      (hnot : lam ∉ dominantWeightsOfDeg n d) : F lam = 0 := by
    rw [mem_dominantWeightsOfDeg_iff] at hnot
    have hnd : ¬ IsDominantWeight lam := fun hd ↦ hnot ⟨hd, (Finset.mem_piAntidiag.mp hpi).1⟩
    simp [hF_dom, schurWeight_of_not_dominant α hnd]
  have hfiber_maj (d : ℕ) :
      HasSum (fun x : ↑(Finset.piAntidiag (univ : Finset (Fin n)) d) ↦ ‖F x.1‖)
        (∑ lam ∈ Finset.piAntidiag univ d, ‖F lam‖) := by
    have hf := hasSum_fintype fun x : ↑(Finset.piAntidiag (univ : Finset (Fin n)) d) ↦ ‖F x.1‖
    rwa [Finset.sum_coe_sort (Finset.piAntidiag univ d) (fun lam ↦ ‖F lam‖)] at hf
  have hshell_bound (d : ℕ) :
      ∑ lam ∈ Finset.piAntidiag univ d, ‖F lam‖ ≤
        ‖(∑ μ ∈ boundedPartitions d n, schurPart αN μ * schurPart βN μ) * (‖z‖ : ℂ) ^ d‖ := by
    rw [← sum_subset (hsub d) fun lam hpi hnot ↦ by simp [hvan hpi hnot]]
    let H : YoungDiagram → ℝ := fun D ↦ (schurDiagram αN D).re * (schurDiagram βN D).re * ‖z‖ ^ d
    calc
      ∑ lam ∈ dominantWeightsOfDeg n d, ‖F lam‖
        ≤ ∑ lam ∈ dominantWeightsOfDeg n d,
            H (if h : Antitone lam then YoungDiagram.ofRowLensFin lam h else ⊥) := by
          refine sum_le_sum fun lam hlam ↦ ?_
          have hmem := (mem_dominantWeightsOfDeg_iff lam).mp hlam
          have hant : Antitone lam := hmem.1
          simp only [H, hF_dom, schurWeight_of_dominant _ hant, hant, ↓reduceDIte, hmem.2,
            norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (norm_schurDiagram_le α _) (norm_schurDiagram_le β _)
              (norm_nonneg _) ((norm_nonneg _).trans (norm_schurDiagram_le α _)))
            (pow_nonneg (norm_nonneg z) d)
      _ = (∑ μ ∈ boundedPartitions d n,
            (schurDiagram αN (YoungDiagram.ofPartition μ)).re *
              (schurDiagram βN (YoungDiagram.ofPartition μ)).re) * ‖z‖ ^ d := by
          rw [sum_dominantWeightsOfDeg_eq H, sum_mul]
      _ ≤ _ := by
          have hcast :
              (∑ μ ∈ boundedPartitions d n, schurPart αN μ * schurPart βN μ) * (‖z‖ : ℂ) ^ d =
                (((∑ μ ∈ boundedPartitions d n,
                  (schurDiagram αN (YoungDiagram.ofPartition μ)).re *
                    (schurDiagram βN (YoungDiagram.ofPartition μ)).re) * ‖z‖ ^ d : ℝ) : ℂ) := by
            rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum]
            congr 1
            refine sum_congr rfl fun μ _ ↦ ?_
            rw [← schurDiagram_ofPartition, ← schurDiagram_ofPartition, Complex.ofReal_mul,
              ← schurDiagram_norm_eq_ofReal_re α, ← schurDiagram_norm_eq_ofReal_re β]
          rw [hcast, Complex.norm_real]
          exact le_abs_self _
  have hsum_shells : Summable fun d : ℕ ↦ ∑ lam ∈ Finset.piAntidiag univ d, ‖F lam‖ :=
    Summable.of_nonneg_of_le (fun d ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) hshell_bound
      (by simpa [min_self] using summable_norm_cauchySchur αN βN hzN)
  have htsum_eq :
      (fun d : ℕ ↦ ∑' y : ↑(Finset.piAntidiag (univ : Finset (Fin n)) d), ‖F (e ⟨d, y⟩)‖) =
        fun d : ℕ ↦ ∑ lam ∈ Finset.piAntidiag univ d, ‖F lam‖ :=
    funext fun d ↦ (hfiber_maj d).tsum_eq
  have hsigma_norm : Summable ((fun lam : Fin n → ℕ ↦ ‖F lam‖) ∘ e) :=
    (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun d ↦ (hfiber_maj d).summable, htsum_eq.symm ▸ hsum_shells⟩
  have hF_fiber (d : ℕ) :
      HasSum (fun x : ↑(Finset.piAntidiag (univ : Finset (Fin n)) d) ↦ F x.1)
        ((∑ lam ∈ dominantWeightsOfDeg n d,
          casselmanWhittaker lam q α * casselmanWhittaker lam q β * invBorelModulus lam q) *
          (q : ℂ) ^ (-(d : ℂ) * s)) := by
    have hf := hasSum_fintype fun x : ↑(Finset.piAntidiag (univ : Finset (Fin n)) d) ↦ F x.1
    rw [Finset.sum_coe_sort (Finset.piAntidiag univ d) F] at hf
    convert hf using 1
    rw [← sum_subset (hsub d) fun lam hpi hnot ↦ hvan hpi hnot, sum_mul]
    exact (sum_congr rfl fun lam hlam ↦ by
      simp [F, ((mem_dominantWeightsOfDeg_iff lam).mp hlam).2]).symm
  have hsigma_sum : Summable (F ∘ e) :=
    (Equiv.summable_iff e).mpr ((Equiv.summable_iff e).mp hsigma_norm).of_norm
  have hu := (hsigma_sum.hasSum.sigma hF_fiber).unique (hasSum_jacquetShalika_graded hq α β hs)
  have hh := hsigma_sum.hasSum
  rw [hu] at hh
  exact (Equiv.hasSum_iff e).mp hh

end CasselmanShalika

/-! ### 4. Logarithmic Derivative Multiplicativity and Hermitian Self-Conjugate Positivity -/

section LogDerivAndPositivity

/-- Formal Rankin–Selberg logarithmic-derivative series `∑_{k ≥ 1} p_k(α) p_k(β) X^k`. -/
@[expose]
noncomputable def rankinLogDeriv {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k ↦ if k = 0 then 0 else newtonPowSum α k * newtonPowSum β k

/-- Zero constant term `constantCoeff (rankinLogDeriv α β) = 0`. -/
@[scoped simp]
theorem constantCoeff_rankinLogDeriv {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) :
    PowerSeries.constantCoeff (rankinLogDeriv α β) = 0 := by simp [rankinLogDeriv]

/-- Multiplicative factorization `[X^k] (rankinLogDeriv α β) = p_k(α) p_k(β)` for `1 ≤ k`. -/
theorem coeff_rankinLogDeriv_pos {n m k : ℕ} (hk : 1 ≤ k) (α : Fin n → ℂ) (β : Fin m → ℂ) :
    PowerSeries.coeff k (rankinLogDeriv α β) = newtonPowSum α k * newtonPowSum β k := by
  have hne : k ≠ 0 := by omega
  simp [rankinLogDeriv, hne]

private theorem coeff_logOf_geomFactor_pos {k : ℕ} (hk : 1 ≤ k) (c : ℂ) :
    PowerSeries.coeff k (PowerSeries.logOf (geomFactor c)) = c ^ k / (k : ℂ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hmul := PowerSeries.logOf_mul (f := 1 - PowerSeries.C c * PowerSeries.X)
    (g := geomFactor c) (by simp) (constantCoeff_geomFactor c)
  rw [one_sub_mul_geomFactor, PowerSeries.logOf_one, PowerSeries.logOf_one_sub_C_mul_X] at hmul
  have hm := congrArg (PowerSeries.coeff (m + 1)) hmul
  simp only [map_zero, map_add, PowerSeries.coeff_mk, smul_neg] at hm
  rw [(neg_add_eq_zero.mp hm.symm).symm, Algebra.smul_def, map_inv₀, map_natCast, div_eq_inv_mul,
    mul_comm]

private theorem logOf_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℂ)
    (hf : ∀ i ∈ s, PowerSeries.constantCoeff (f i) = 1) :
    PowerSeries.logOf (∏ i ∈ s, f i) = ∑ i ∈ s, PowerSeries.logOf (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : PowerSeries.constantCoeff (f a) = 1 := hf a (mem_insert_self a s)
    have hfs : ∀ i ∈ s, PowerSeries.constantCoeff (f i) = 1 :=
      fun i hi ↦ hf i (mem_insert_of_mem hi)
    have hprod : PowerSeries.constantCoeff (∏ i ∈ s, f i) = 1 := by
      rw [map_prod]
      exact prod_eq_one hfs
    rw [prod_insert ha, sum_insert ha, PowerSeries.logOf_mul hfa hprod, ih hfs]

/-- Positive-degree coefficients of `PowerSeries.logOf (cauchyEulerSeries α β)` equal
`p_k(α) p_k(β) / k` for `1 ≤ k`. -/
theorem coeff_logOf_cauchyEulerSeries {n m k : ℕ} (hk : 1 ≤ k)
    (α : Fin n → ℂ) (β : Fin m → ℂ) :
    PowerSeries.coeff k (PowerSeries.logOf (cauchyEulerSeries α β)) =
      newtonPowSum α k * newtonPowSum β k / (k : ℂ) := by
  have heq : cauchyEulerSeries α β =
      ∏ p ∈ (univ : Finset (Fin n × Fin m)), geomFactor (α p.1 * β p.2) :=
    (Fintype.prod_prod_type fun p : Fin n × Fin m ↦ geomFactor (α p.1 * β p.2)).symm
  rw [heq, logOf_prod _ _ (fun _ _ ↦ constantCoeff_geomFactor _), map_sum]
  have hterm (p : Fin n × Fin m) :
      PowerSeries.coeff k (PowerSeries.logOf (geomFactor (α p.1 * β p.2))) =
        (α p.1 ^ k * β p.2 ^ k) / (k : ℂ) := by rw [coeff_logOf_geomFactor_pos hk, mul_pow]
  simp only [hterm, Fintype.sum_prod_type, ← sum_div]
  rw [newtonPowSum, newtonPowSum, sum_mul]
  congr 1
  exact sum_congr rfl fun i _ ↦ (mul_sum univ (fun j : Fin m ↦ β j ^ k) (α i ^ k)).symm

/-- Formal logarithmic derivative identity
`X * logDeriv (cauchyEulerSeries α β) = rankinLogDeriv α β`. -/
theorem mul_logDeriv_cauchyEulerSeries {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) :
    PowerSeries.X * PowerSeries.logDeriv (cauchyEulerSeries α β) = rankinLogDeriv α β := by
  ext (_ | k)
  · simp [rankinLogDeriv]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_logDeriv,
      coeff_logOf_cauchyEulerSeries (by omega : 1 ≤ k + 1),
      coeff_rankinLogDeriv_pos (by omega : 1 ≤ k + 1)]
    have hkne : (((k + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    rw [Nat.cast_add, Nat.cast_one] at hkne ⊢
    exact div_mul_cancel₀ _ hkne

/-- Formal differential identity
`X * d/dX (cauchyEulerSeries α β) = rankinLogDeriv α β * cauchyEulerSeries α β`. -/
theorem mul_deriv_cauchyEulerSeries {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) :
    PowerSeries.X * PowerSeries.derivative (R := ℂ) (cauchyEulerSeries α β) =
      rankinLogDeriv α β * cauchyEulerSeries α β := by
  rw [← PowerSeries.logDeriv_mul _ (constantCoeff_cauchyEulerSeries α β), ← mul_assoc,
    mul_logDeriv_cauchyEulerSeries]

/-- Newton–Girard recurrence for the formal Rankin–Selberg coefficients. -/
theorem mul_coeff_cauchyEulerSeries_eq_sum {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (d : ℕ) :
    (d : ℂ) * PowerSeries.coeff d (cauchyEulerSeries α β) =
      ∑ p ∈ (antidiagonal d).filter (fun p ↦ 1 ≤ p.1),
        newtonPowSum α p.1 * newtonPowSum β p.1 *
          PowerSeries.coeff p.2 (cauchyEulerSeries α β) := by
  have hd := congrArg (PowerSeries.coeff d) (mul_deriv_cauchyEulerSeries α β)
  have hlhs : PowerSeries.coeff d
      (PowerSeries.X * PowerSeries.derivative (R := ℂ) (cauchyEulerSeries α β)) =
      (d : ℂ) * PowerSeries.coeff d (cauchyEulerSeries α β) := by
    cases d with
    | zero => simp
    | succ k =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      push_cast
      ring
  rw [hlhs, PowerSeries.coeff_mul] at hd
  have hsub := filter_subset (fun p : ℕ × ℕ ↦ 1 ≤ p.1) (antidiagonal d)
  rw [hd, ← sum_subset hsub fun p hp hnot ↦ ?_]
  · exact sum_congr rfl fun p hp ↦ by rw [coeff_rankinLogDeriv_pos (mem_filter.mp hp).2]
  · rw [mem_filter] at hnot
    have hnot1 : ¬ 1 ≤ p.1 := fun h1 ↦ hnot ⟨hp, h1⟩
    have hp0 : p.1 = 0 := by omega
    rw [hp0, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_rankinLogDeriv, zero_mul]

/-- Convergent complex logarithmic Taylor series on the open polydisk `∀ i j, ‖α_i β_j z‖ < 1`. -/
theorem hasSum_rankinLog_eval {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) {z : ℂ}
    (hz : ∀ i : Fin n, ∀ j : Fin m, ‖α i * β j * z‖ < 1) :
    HasSum
      (fun k : ℕ ↦
        newtonPowSum α (k + 1) * newtonPowSum β (k + 1) * z ^ (k + 1) / ((k + 1 : ℕ) : ℂ))
      (∑ i : Fin n, ∑ j : Fin m, -Complex.log (1 - α i * β j * z)) := by
  have hsum :
      HasSum
        (fun k : ℕ ↦ ∑ i : Fin n, ∑ j : Fin m, (α i * β j * z) ^ (k + 1) / ((k + 1 : ℕ) : ℂ))
        (∑ i : Fin n, ∑ j : Fin m, -Complex.log (1 - α i * β j * z)) :=
    hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦ by
      simpa using Complex.hasSum_taylorSeries_neg_log' (hz i j)
  refine hsum.congr_fun fun k ↦ ?_
  simp only [← sum_div, mul_pow]
  congr 1
  rw [newtonPowSum, newtonPowSum, sum_mul, sum_mul]
  exact sum_congr rfl fun i _ ↦ by rw [mul_sum, sum_mul]

/-- Exponentiating the complex logarithmic sum recovers `eulerFactorVal α β z` on the polydisk. -/
theorem exp_rankinLog_eq_eulerFactorVal {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) {z : ℂ}
    (hz : ∀ i : Fin n, ∀ j : Fin m, ‖α i * β j * z‖ < 1) :
    Complex.exp (∑ i : Fin n, ∑ j : Fin m, -Complex.log (1 - α i * β j * z)) =
      eulerFactorVal α β z := by
  rw [Complex.exp_sum, eulerFactorVal]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [Complex.exp_sum]
  refine prod_congr rfl fun j _ ↦ ?_
  have hne : 1 - α i * β j * z ≠ 0 := fun h0 ↦ lt_irrefl (1 : ℝ) (by
    have hlt := hz i j
    rwa [(sub_eq_zero.mp h0).symm, norm_one] at hlt)
  rw [Complex.exp_neg, Complex.exp_log hne]

/-- Hermitian self-conjugate Newton power-sum identity `p_k(α) p_k(conj α) = ‖p_k(α)‖^2`. -/
theorem selfConj_newtonPowSum_eq_normSq {n : ℕ} (α : Fin n → ℂ) (k : ℕ) :
    newtonPowSum α k * newtonPowSum (star α) k = ((‖newtonPowSum α k‖ ^ 2 : ℝ) : ℂ) := by
  rw [newtonPowSum_star, RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]

/-- Real and imaginary parts of `[X^k] rankinLogDeriv α (star α)` for `1 ≤ k`. -/
theorem selfConj_rankinLogDeriv_re_and_im {n k : ℕ} (hk : 1 ≤ k) (α : Fin n → ℂ) :
    (PowerSeries.coeff k (rankinLogDeriv α (star α))).re = ‖newtonPowSum α k‖ ^ 2 ∧
      (PowerSeries.coeff k (rankinLogDeriv α (star α))).im = 0 := by
  rw [coeff_rankinLogDeriv_pos hk, selfConj_newtonPowSum_eq_normSq]
  exact ⟨Complex.ofReal_re _, Complex.ofReal_im _⟩

/-- Nonnegativity and reality of `[X^k] rankinLogDeriv α (star α)` for all `k : ℕ`. -/
theorem re_selfConj_rankinLogDeriv_nonneg {n : ℕ} (k : ℕ) (α : Fin n → ℂ) :
    0 ≤ (PowerSeries.coeff k (rankinLogDeriv α (star α))).re ∧
      (PowerSeries.coeff k (rankinLogDeriv α (star α))).im = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · obtain ⟨hre, him⟩ := selfConj_rankinLogDeriv_re_and_im hk α
    exact ⟨hre ▸ sq_nonneg _, him⟩

/-- Strict positivity `0 < ([X^k] rankinLogDeriv α (star α)).re` when `1 ≤ k` and `p_k(α) ≠ 0`. -/
theorem re_selfConj_rankinLogDeriv_pos {n k : ℕ} (hk : 1 ≤ k) {α : Fin n → ℂ}
    (hp : newtonPowSum α k ≠ 0) :
    0 < (PowerSeries.coeff k (rankinLogDeriv α (star α))).re := by
  rw [(selfConj_rankinLogDeriv_re_and_im hk α).1]
  exact sq_pos_of_pos (norm_pos_iff.mpr hp)

/-- Diagonal Schur norm-square expansion of `[X^d] cauchyEulerSeries α (star α)`. -/
theorem coeff_selfConj_cauchyEuler_eq_normSq {n : ℕ} (d : ℕ) (α : Fin n → ℂ) :
    PowerSeries.coeff d (cauchyEulerSeries α (star α)) =
      ((∑ μ ∈ boundedPartitions d n, ‖schurPart α μ‖ ^ 2 : ℝ) : ℂ) := by
  rw [coeff_cauchyEulerSeries_eq_sum_bounded, min_self, Complex.ofReal_sum]
  exact sum_congr rfl fun μ _ ↦ by
    rw [schurPart_star, RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]

/-- Nonnegativity and reality of diagonal Schur Rankin–Selberg Euler coefficients. -/
theorem selfConj_cauchyEuler_nonneg_and_real {n : ℕ} (d : ℕ) (α : Fin n → ℂ) :
    0 ≤ (PowerSeries.coeff d (cauchyEulerSeries α (star α))).re ∧
      (PowerSeries.coeff d (cauchyEulerSeries α (star α))).im = 0 := by
  rw [coeff_selfConj_cauchyEuler_eq_normSq, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨sum_nonneg fun _ _ ↦ sq_nonneg _, rfl⟩

end LogDerivAndPositivity

/-! ### 5. Closed Ground Satake Realizations and Sharpness Counterexamples -/

section GroundSatakeAndSharpness

/-- Explicit unitary Ramanujan-bound `SL_2(ℂ)` Satake pair `((3 + 4i)/5, (3 - 4i)/5)`. -/
@[expose]
noncomputable def satakePairPythag : Fin 2 → ℂ :=
  ![(3 + 4 * Complex.I) / 5, (3 - 4 * Complex.I) / 5]

/-- Explicit unitary Ramanujan-bound `SL_3(ℂ)` Satake triple `((3 + 4i)/5, (3 - 4i)/5, 1)`. -/
@[expose]
noncomputable def satakeTriplePythag : Fin 3 → ℂ :=
  ![(3 + 4 * Complex.I) / 5, (3 - 4 * Complex.I) / 5, 1]

private theorem norm_pythag_coords :
    ‖((3 : ℂ) + 4 * Complex.I) / 5‖ = 1 ∧ ‖((3 : ℂ) - 4 * Complex.I) / 5‖ = 1 := by
  have hs : Real.sqrt 25 / 5 = 1 := by
    rw [(by norm_num : (25 : ℝ) = 5 ^ 2), Real.sqrt_sq (by norm_num)]
    norm_num
  simp only [norm_div, Complex.norm_eq_sqrt_sq_add_sq]
  exact ⟨by norm_num [hs], by norm_num [hs]⟩

/-- Every coordinate of `satakePairPythag` lies on the unit circle `‖α_i‖ = 1` with `det = 1`. -/
theorem norm_and_det_satakePair :
    (∀ i : Fin 2, ‖satakePairPythag i‖ = 1) ∧ elemSymm satakePairPythag 2 = 1 := by
  refine ⟨Fin.forall_fin_two.mpr norm_pythag_coords, ?_⟩
  rw [elemSymm_top, Fin.prod_univ_two]
  change ((3 + 4 * Complex.I) / 5) * ((3 - 4 * Complex.I) / 5) = (1 : ℂ)
  ring_nf
  norm_num [Complex.I_sq]

private theorem completeSymm_satakePair_vals :
    completeSymm satakePairPythag 1 = 6 / 5 ∧ completeSymm satakePairPythag 2 = 11 / 25 := by
  have hv0 : satakePairPythag 0 = (3 + 4 * Complex.I) / 5 := rfl
  have hv1 : satakePairPythag 1 = (3 - 4 * Complex.I) / 5 := rfl
  refine ⟨?_, ?_⟩
  · rw [completeSymm_one, Fin.sum_univ_two, hv0, hv1]
    ring
  · rw [completeSymm, aeval_eq_eval, TauCeti.eval_hsymm_fin_two, sum_range_succ, sum_range_succ,
      sum_range_one, hv0, hv1]
    ring_nf
    rw [Complex.I_sq]
    norm_num

/-- Closed Schur evaluations `s_{(2, 0)} = 11 / 25` and `s_{(1, 1)} = 1` on `satakePairPythag`. -/
theorem schurWeight_satakePair_vals :
    schurWeight satakePairPythag ![2, 0] = 11 / 25 ∧
      schurWeight satakePairPythag ![1, 1] = 1 := by
  have hant20 : Antitone (![2, 0] : Fin 2 → ℕ) := by decide
  refine ⟨?_, ?_⟩
  · rw [schurWeight_of_dominant _ hant20,
      schurDiagram_eq_det_jacobiTrudi _ _ (YoungDiagram.colLen_zero_ofRowLensFin_le _ hant20),
      Matrix.det_fin_two]
    have hr0 := YoungDiagram.rowLen_ofRowLensFin (![2, 0] : Fin 2 → ℕ) hant20 0
    have hr1 := YoungDiagram.rowLen_ofRowLensFin (![2, 0] : Fin 2 → ℕ) hant20 1
    have hv0 : (![2, 0] : Fin 2 → ℕ) 0 = 2 := rfl
    have hv1 : (![2, 0] : Fin 2 → ℕ) 1 = 0 := rfl
    have hi_neg : completeSymmInt satakePairPythag (-1) = 0 := completeSymmInt_of_neg _ (by decide)
    have hi0 : completeSymmInt satakePairPythag 0 = 1 := by
      simpa using completeSymmInt_natCast satakePairPythag 0
    have hi2 : completeSymmInt satakePairPythag 2 = 11 / 25 := by
      simpa [completeSymm_satakePair_vals.2] using completeSymmInt_natCast satakePairPythag 2
    simp only [jacobiTrudiMatrix, Matrix.of_apply, Fin.val_zero, Fin.val_one] at hr0 hr1 ⊢
    rw [hr0, hr1, hv0, hv1]
    norm_num [hi_neg, hi0, hi2]
  · have hfeq : (![1, 1] : Fin 2 → ℕ) = fundWeight 2 2 := by decide
    have hcw := casselmanWhittaker_top_fund 2 satakePairPythag
    have hb1 : borelHalfModulus (![1, 1] : Fin 2 → ℕ) 2 = 1 := by
      rw [borelHalfModulus, weylHalfSumPair, Fin.sum_univ_two]
      norm_num
    rw [← hfeq, casselmanWhittaker, hb1, one_mul, ← elemSymm_top, norm_and_det_satakePair.2] at hcw
    exact hcw

/-- Closed Whittaker values of `satakePairPythag` at `λ = (2, 0)` for `q = 2, 3, 5`. -/
theorem whittaker_satakePair_primes :
    casselmanWhittaker ![2, 0] 2 satakePairPythag = 11 / 50 ∧
      casselmanWhittaker ![2, 0] 3 satakePairPythag = 11 / 75 ∧
      casselmanWhittaker ![2, 0] 5 satakePairPythag = 11 / 125 := by
  have hw : weylHalfSumPair (![2, 0] : Fin 2 → ℕ) = 1 := by
    rw [weylHalfSumPair, Fin.sum_univ_two]
    norm_num
  have hq (q : ℕ) : casselmanWhittaker ![2, 0] q satakePairPythag =
      ((q : ℝ)⁻¹ : ℂ) * (11 / 25) := by
    rw [casselmanWhittaker, borelHalfModulus, hw, Real.rpow_neg_one, schurWeight_satakePair_vals.1]
    push_cast
    rfl
  refine ⟨by norm_num [hq 2], by norm_num [hq 3], by norm_num [hq 5]⟩

/-- Strict positivity of Hermitian logarithmic-derivative coefficients for `satakePairPythag`. -/
theorem pos_logDeriv_satakePair :
    (PowerSeries.coeff 1 (rankinLogDeriv satakePairPythag (star satakePairPythag))).re = 36 / 25 ∧
      (PowerSeries.coeff 2 (rankinLogDeriv satakePairPythag (star satakePairPythag))).re =
        196 / 625 := by
  refine ⟨?_, ?_⟩
  · rw [(selfConj_rankinLogDeriv_re_and_im le_rfl satakePairPythag).1, newtonPowSum_one,
      elemSymm_one, ← completeSymm_one, completeSymm_satakePair_vals.1]
    norm_num
  · rw [(selfConj_rankinLogDeriv_re_and_im (by omega : 1 ≤ 2) satakePairPythag).1, newtonPowSum,
      Fin.sum_univ_two]
    have hp2 : satakePairPythag 0 ^ 2 + satakePairPythag 1 ^ 2 = -14 / 25 := by
      change ((3 + 4 * Complex.I) / 5) ^ 2 + ((3 - 4 * Complex.I) / 5) ^ 2 = (-14 / 25 : ℂ)
      ring_nf
      rw [Complex.I_sq]
      norm_num
    rw [hp2]
    norm_num

/-- Every coordinate of `satakeTriplePythag` has norm `1` and determinant `e_3 = 1`. -/
theorem norm_and_det_satakeTriple :
    (∀ i : Fin 3, ‖satakeTriplePythag i‖ = 1) ∧ elemSymm satakeTriplePythag 3 = 1 := by
  have h1 : ‖satakeTriplePythag 2‖ = 1 := by norm_num [satakeTriplePythag]
  refine ⟨Fin.forall_fin_succ.mpr ⟨norm_pythag_coords.1,
      Fin.forall_fin_two.mpr ⟨norm_pythag_coords.2, h1⟩⟩, ?_⟩
  rw [elemSymm_top, Fin.prod_univ_three]
  change ((3 + 4 * Complex.I) / 5) * ((3 - 4 * Complex.I) / 5) * 1 = (1 : ℂ)
  ring_nf
  rw [Complex.I_sq]
  norm_num

private theorem completeSymm_satakeTriple_vals :
    completeSymm satakeTriplePythag 1 = 11 / 5 ∧
      completeSymm satakeTriplePythag 2 = 66 / 25 ∧
      completeSymm satakeTriplePythag 3 = 246 / 125 := by
  have hgen := mk_completeSymm_eq_prod satakeTriplePythag
  have hpair := mk_completeSymm_eq_prod satakePairPythag
  rw [Fin.prod_univ_three] at hgen
  rw [Fin.prod_univ_two] at hpair
  have ht : satakeTriplePythag 0 = satakePairPythag 0 ∧
      satakeTriplePythag 1 = satakePairPythag 1 ∧ satakeTriplePythag 2 = 1 := ⟨rfl, rfl, rfl⟩
  rw [ht.1, ht.2.1, ht.2.2, ← hpair] at hgen
  have hc (d : ℕ) : completeSymm satakeTriplePythag d =
      ∑ kl ∈ antidiagonal d, completeSymm satakePairPythag kl.1 := by
    have hd := congrArg (PowerSeries.coeff d) hgen
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul] at hd
    rw [hd]
    exact sum_congr rfl fun kl _ ↦ by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hc 1, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, sum_range_one,
      completeSymm_zero, completeSymm_satakePair_vals.1]
    norm_num
  · rw [hc 2, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, sum_range_succ,
      sum_range_one, completeSymm_zero, completeSymm_satakePair_vals.1,
      completeSymm_satakePair_vals.2]
    norm_num
  · have hv0 : satakePairPythag 0 = (3 + 4 * Complex.I) / 5 := rfl
    have hv1 : satakePairPythag 1 = (3 - 4 * Complex.I) / 5 := rfl
    have hp3 : completeSymm satakePairPythag 3 = -84 / 125 := by
      rw [completeSymm, aeval_eq_eval, TauCeti.eval_hsymm_fin_two, sum_range_succ, sum_range_succ,
        sum_range_succ, sum_range_one, hv0, hv1]
      ring_nf
      rw [Complex.I_sq]
      norm_num
    rw [hc 3, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, sum_range_succ,
      sum_range_succ, sum_range_one, completeSymm_zero, completeSymm_satakePair_vals.1,
      completeSymm_satakePair_vals.2, hp3]
    norm_num

/-- Closed adjoint-shape Schur evaluation `s_{(2, 1, 0)}(satakeTriplePythag) = 96 / 25`. -/
theorem schurWeight_satakeTriple_val :
    schurWeight satakeTriplePythag ![2, 1, 0] = 96 / 25 := by
  have hant : Antitone (![2, 1, 0] : Fin 3 → ℕ) := by decide
  have hcol2 : (YoungDiagram.ofRowLensFin (![2, 1, 0] : Fin 3 → ℕ) hant).colLen 0 ≤ 2 := by
    by_contra hlt
    have hmem : ((2, 0) : ℕ × ℕ) ∈ YoungDiagram.ofRowLensFin (![2, 1, 0] : Fin 3 → ℕ) hant :=
      YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_le hlt)
    rw [YoungDiagram.mem_iff_lt_rowLen] at hmem
    have hr2 := YoungDiagram.rowLen_ofRowLensFin (![2, 1, 0] : Fin 3 → ℕ) hant 2
    have hv2 : (![2, 1, 0] : Fin 3 → ℕ) 2 = 0 := rfl
    rw [Fin.val_two, hv2] at hr2
    omega
  rw [schurWeight_of_dominant _ hant, schurDiagram_eq_det_jacobiTrudi _ _ hcol2, Matrix.det_fin_two]
  have hr0 := YoungDiagram.rowLen_ofRowLensFin (![2, 1, 0] : Fin 3 → ℕ) hant 0
  have hr1 := YoungDiagram.rowLen_ofRowLensFin (![2, 1, 0] : Fin 3 → ℕ) hant 1
  have hv : (![2, 1, 0] : Fin 3 → ℕ) 0 = 2 ∧ (![2, 1, 0] : Fin 3 → ℕ) 1 = 1 := ⟨rfl, rfl⟩
  have hi0 : completeSymmInt satakeTriplePythag 0 = 1 := by
    simpa using completeSymmInt_natCast satakeTriplePythag 0
  have hi1 : completeSymmInt satakeTriplePythag 1 = 11 / 5 := by
    simpa [completeSymm_satakeTriple_vals.1] using completeSymmInt_natCast satakeTriplePythag 1
  have hi2 : completeSymmInt satakeTriplePythag 2 = 66 / 25 := by
    simpa [completeSymm_satakeTriple_vals.2.1] using completeSymmInt_natCast satakeTriplePythag 2
  have hi3 : completeSymmInt satakeTriplePythag 3 = 246 / 125 := by
    simpa [completeSymm_satakeTriple_vals.2.2] using completeSymmInt_natCast satakeTriplePythag 3
  simp only [jacobiTrudiMatrix, Matrix.of_apply, Fin.val_zero, Fin.val_one] at hr0 hr1 ⊢
  norm_num [hr0, hr1, hv.1, hv.2, hi0, hi1, hi2, hi3]

/-- Closed Whittaker values of `satakeTriplePythag` at `λ = (2, 1, 0)` for `q = 2, 3, 5`. -/
theorem whittaker_satakeTriple_primes :
    casselmanWhittaker ![2, 1, 0] 2 satakeTriplePythag = 24 / 25 ∧
      casselmanWhittaker ![2, 1, 0] 3 satakeTriplePythag = 32 / 75 ∧
      casselmanWhittaker ![2, 1, 0] 5 satakeTriplePythag = 96 / 625 := by
  have hw : weylHalfSumPair (![2, 1, 0] : Fin 3 → ℕ) = 2 := by
    rw [weylHalfSumPair, Fin.sum_univ_three]
    norm_num
  have hq (q : ℕ) : casselmanWhittaker ![2, 1, 0] q satakeTriplePythag =
      (((q : ℝ) ^ 2)⁻¹ : ℂ) * (96 / 25) := by
    rw [casselmanWhittaker, borelHalfModulus, hw, Real.rpow_neg (Nat.cast_nonneg q), Real.rpow_two,
      schurWeight_satakeTriple_val]
    push_cast
    rfl
  refine ⟨by norm_num [hq 2], by norm_num [hq 3], by norm_num [hq 5]⟩

/-- Strict positivity of Hermitian logarithmic-derivative coefficients for `satakeTriplePythag`. -/
theorem pos_logDeriv_satakeTriple :
    (PowerSeries.coeff 1 (rankinLogDeriv satakeTriplePythag (star satakeTriplePythag))).re =
      121 / 25 ∧
    (PowerSeries.coeff 2 (rankinLogDeriv satakeTriplePythag (star satakeTriplePythag))).re =
      121 / 625 := by
  refine ⟨?_, ?_⟩
  · rw [(selfConj_rankinLogDeriv_re_and_im le_rfl satakeTriplePythag).1, newtonPowSum_one,
      elemSymm_one, ← completeSymm_one, completeSymm_satakeTriple_vals.1]
    norm_num
  · rw [(selfConj_rankinLogDeriv_re_and_im (by omega : 1 ≤ 2) satakeTriplePythag).1, newtonPowSum,
      Fin.sum_univ_three]
    have hp2 : satakeTriplePythag 0 ^ 2 + satakeTriplePythag 1 ^ 2 + satakeTriplePythag 2 ^ 2 =
        11 / 25 := by
      change ((3 + 4 * Complex.I) / 5) ^ 2 + ((3 - 4 * Complex.I) / 5) ^ 2 + 1 ^ 2 = (11 / 25 : ℂ)
      ring_nf
      rw [Complex.I_sq]
      norm_num
    norm_num [hp2]

/-- **Sharpness counterexample 1 (non-conjugate sign failure)**: dropping `β = star α` permits
strictly negative real parts in both `rankinLogDeriv` and `cauchyEulerSeries`. -/
theorem re_rankinLogDeriv_neg_nonconj :
    ![(-1 : ℂ), -1] ≠ star ![(1 : ℂ), 1] ∧
      (PowerSeries.coeff 1 (rankinLogDeriv ![(1 : ℂ), 1] ![(-1 : ℂ), -1])).re < 0 ∧
      (PowerSeries.coeff 1 (cauchyEulerSeries ![(1 : ℂ), 1] ![(-1 : ℂ), -1])).re < 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp at h0
    norm_num at h0
  · rw [coeff_rankinLogDeriv_pos le_rfl, newtonPowSum, newtonPowSum, Fin.sum_univ_two,
      Fin.sum_univ_two]
    norm_num
  · have hmul := mul_coeff_cauchyEulerSeries_eq_sum ![(1 : ℂ), 1] ![(-1 : ℂ), -1] 1
    have hfilt : (antidiagonal 1).filter (fun p ↦ 1 ≤ p.1) = {(1, 0)} := by decide
    rw [Nat.cast_one, one_mul, hfilt, sum_singleton, PowerSeries.coeff_zero_eq_constantCoeff,
      constantCoeff_cauchyEulerSeries, mul_one, newtonPowSum, newtonPowSum, Fin.sum_univ_two,
      Fin.sum_univ_two] at hmul
    norm_num [hmul]

/-- **Sharpness counterexample 2 (polydisk boundary divergence)**: at `α = (1, 0)`, `β = (1, 0)`,
and `z = 1`, both the Cauchy–Schur series and the complex logarithmic series fail `Summable`. -/
theorem not_summable_cauchy_boundary :
    (∀ i j : Fin 2, ‖![(1 : ℂ), 0] i * ![(1 : ℂ), 0] j * (1 : ℂ)‖ ≤ 1) ∧
      ‖![(1 : ℂ), 0] 0 * ![(1 : ℂ), 0] 0 * (1 : ℂ)‖ = 1 ∧
      ¬ Summable (fun d : ℕ ↦ (∑ μ ∈ boundedPartitions d 2,
          schurPart ![(1 : ℂ), 0] μ * schurPart ![(1 : ℂ), 0] μ) * (1 : ℂ) ^ d) ∧
      ¬ Summable (fun k : ℕ ↦ newtonPowSum ![(1 : ℂ), 0] (k + 1) *
          newtonPowSum ![(1 : ℂ), 0] (k + 1) * (1 : ℂ) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) := by
  refine ⟨Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩,
      Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩⟩, by norm_num, ?_, ?_⟩
  · have hser : cauchyEulerSeries ![(1 : ℂ), 0] ![(1 : ℂ), 0] = geomFactor 1 := by
      rw [cauchyEulerSeries, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
      simp
    have hconst (d : ℕ) : (∑ μ ∈ boundedPartitions d 2,
        schurPart ![(1 : ℂ), 0] μ * schurPart ![(1 : ℂ), 0] μ) * (1 : ℂ) ^ d = 1 := by
      have hb := coeff_cauchyEulerSeries_eq_sum_bounded ![(1 : ℂ), 0] ![(1 : ℂ), 0] d
      rw [min_self, hser, coeff_geomFactor, one_pow] at hb
      simpa using hb.symm
    simp_rw [hconst]
    exact mt Summable.tendsto_atTop_zero (by simp)
  · have hlog (k : ℕ) :
        newtonPowSum ![(1 : ℂ), 0] (k + 1) * newtonPowSum ![(1 : ℂ), 0] (k + 1) *
          (1 : ℂ) ^ (k + 1) / ((k + 1 : ℕ) : ℂ) = (((((k + 1 : ℕ) : ℝ)⁻¹ : ℝ)) : ℂ) := by
      rw [newtonPowSum, Fin.sum_univ_two]
      push_cast
      simp [div_eq_inv_mul]
    simp_rw [hlog]
    intro hsum
    have hre : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) := Complex.summable_ofReal.mp hsum
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp (by simpa using hre))

/-- **Sharpness counterexample 3 (rank truncation at `ℓ(λ) > min(n, m)`)**: for the column
partition `(1, 1, 1)` of length `3 > 2`, `schurPart` vanishes on rank-`2` `satakePairPythag`,
whereas `completeSymmPart` is `216 / 125 ≠ 0` and rank-`3` `schurPart` is `1 ≠ 0`. -/
theorem rank_truncation_sharpness :
    (TauCeti.Nat.Partition.ones 3).parts.card = 3 ∧
      schurPart satakePairPythag (TauCeti.Nat.Partition.ones 3) = 0 ∧
      completeSymmPart satakePairPythag (TauCeti.Nat.Partition.ones 3) = 216 / 125 ∧
      schurPart satakeTriplePythag (TauCeti.Nat.Partition.ones 3) = 1 := by
  have hcard : (TauCeti.Nat.Partition.ones 3).parts.card = 3 := by
    rw [TauCeti.Nat.Partition.ones_parts]
    simp
  refine ⟨hcard, schurPart_eq_zero_of_lt_card satakePairPythag (by omega), ?_, ?_⟩
  · rw [completeSymmPart_eq_prod, TauCeti.Nat.Partition.ones_parts, Multiset.map_replicate,
      Multiset.prod_replicate, completeSymm_satakePair_vals.1]
    norm_num
  · rw [schurPart_ones, norm_and_det_satakeTriple.2]

/-- **Sharpness counterexample 4 (off-dominant Whittaker vanishing)**: `![0, 2]` on `GL_2` is
non-dominant with `casselmanWhittaker = 0`, while its dominant orbit representative is `11 / 50`. -/
theorem off_dominant_whittaker_sharpness :
    ¬ IsDominantWeight (![0, 2] : Fin 2 → ℕ) ∧
      casselmanWhittaker ![0, 2] 2 satakePairPythag = 0 ∧
      casselmanWhittaker ![2, 0] 2 satakePairPythag = 11 / 50 := by
  have hnd : ¬ IsDominantWeight (![0, 2] : Fin 2 → ℕ) := fun hdom ↦ by
    have h01 := hdom 0 1 (by decide)
    simp at h01
  exact ⟨hnd, casselmanWhittaker_of_not_dominant 2 satakePairPythag hnd,
    whittaker_satakePair_primes.1⟩

end GroundSatakeAndSharpness

end NumberTheory.LFunctions.CauchySchurFactor
end
