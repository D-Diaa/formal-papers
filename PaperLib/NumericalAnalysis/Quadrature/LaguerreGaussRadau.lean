module

public import PaperLib.Algebra.Polynomial.NodalDerivative
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import PaperLib.NumericalAnalysis.Quadrature.DuffyTransform

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Polynomial

/-!
# Laguerre–Gauss–Radau Quadrature and Scaled Laguerre Functions

Develops Laguerre–Gauss–Radau (LGR) quadrature on `[0, ∞)` (fixed left endpoint `0`),
Lagrange–Laguerre cardinal interpolants and differentiation matrices, exact degree-`(2N)`
quadrature with closed-form weights, scaled Laguerre functions (SLFs) `scaledLaguerreFun`,
exponentially weighted SLF Lagrange interpolants `slfLagrangeInterp` with collocation derivatives
and diagonal mass integration, and the boundary-vanishing Laguerre modal filter basis
`laguerreDecayMode`.

## Main declarations

* `Quadrature.laguerreRadauPoly`, `Quadrature.laguerreRadauNode`: the `(N + 1)`-point LGR nodal
  polynomial `X * (L_{N+1})'(X) = -X * L_N^{(1)}(X)` and strictly increasing nodes
  `0 = ξ_0 < ξ_1 < ⋯ < ξ_N`.
* `Quadrature.lagrangeBasis_mul_X_sub_C_laguerreRadau`, `Quadrature.derivMatrix_laguerreRadau_eq`:
  factorized Lagrange–Laguerre cardinal interpolants and exact entries of
  `Lagrange.derivMatrix (laguerreRadauNode N)`, including the diagonal endpoint derivative
  `-N / 2`.
* `Quadrature.laguerreRadauWeight`,
  `Quadrature.integral_poly_mul_exp_neg_eq_sum_laguerreRadauWeight`,
  `Quadrature.laguerreRadauWeight_eq`: standard exponential LGR weights, degree-`2N` exactness,
  closed-form formula `1 / ((N + 1) * L_N(ξ_j)^2)`, positivity, and unit sum.
* `Quadrature.scaledLaguerreFun`, `Quadrature.integral_scaledLaguerreFun_mul`: scaled Laguerre
  functions `e^{-ξ/(2λ)} L_i(ξ/λ)` with exponential decay and `L²(0, ∞)` orthogonality `λ δ_{ij}`.
* `Quadrature.slfLagrangeInterp`, `Quadrature.slfRadauWeight`,
  `Quadrature.deriv_slfLagrangeInterp_node`, `Quadrature.integral_slfLagrangeInterp_mul`:
  Lagrange–SLF cardinal interpolants `e^{-(ξ - ξ_j)/2} h_j(ξ)`, exact collocation derivative matrix
  (`-(N + 1) / 2` at `(0, 0)`, `0` on the remaining diagonal), SLF quadrature weights
  `e^{ξ_j} / ((N + 1) * L_N(ξ_j)^2)`, and exact diagonal `L²(0, ∞)` mass matrix orthogonality.
* `Quadrature.laguerreDecayMode`: boundary-vanishing Laguerre modal filter basis
  `ϕ_0(ξ) = e^{-ξ/2}`, `ϕ_k(ξ) = e^{-ξ/2} (L_k(ξ) - L_{k-1}(ξ))` (`k ≥ 1`).
* `Quadrature.laguerreRadau_witness_zero`, `Quadrature.laguerreRadau_witness_one`,
  `Quadrature.integral_poly_mul_exp_neg_ne_sum_laguerreRadauWeight_sharp`: explicit low-order
  witnesses and degree-`(2N + 1)` quadrature sharpness.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped Polynomial

namespace Quadrature

/-! ### 1. LGR Nodal Polynomial, Nodes, and Laguerre Identities -/

section LGRNodes

/-- The `(N + 1)`-point Laguerre–Gauss–Radau nodal polynomial `X * (L_{N+1})'(X)`. -/
def laguerreRadauPoly (N : ℕ) : ℝ[X] :=
  Polynomial.X * (Polynomial.genLaguerre ℝ 0 (N + 1)).derivative

theorem laguerreRadauPoly_def (N : ℕ) :
    laguerreRadauPoly N = Polynomial.X * (Polynomial.genLaguerre ℝ 0 (N + 1)).derivative :=
  rfl

/-- Associated-Laguerre factorization `laguerreRadauPoly N = -X * L_N^{(1)}`. -/
theorem laguerreRadauPoly_eq_neg_X_mul (N : ℕ) :
    laguerreRadauPoly N = -Polynomial.X * Polynomial.genLaguerre ℝ 1 N := by
  rw [laguerreRadauPoly_def, Polynomial.derivative_genLaguerre_succ ℝ 0 N, zero_add, mul_neg,
    neg_mul]

/-- Laguerre difference representation
`laguerreRadauPoly N = C (N + 1) * (L_{N+1} - L_N)`. -/
theorem laguerreRadauPoly_eq_sub (N : ℕ) :
    laguerreRadauPoly N =
      Polynomial.C ((N : ℝ) + 1) *
        (Polynomial.genLaguerre ℝ 0 (N + 1) - Polynomial.genLaguerre ℝ 0 N) := by
  rw [laguerreRadauPoly_def, Polynomial.X_mul_derivative_genLaguerre_succ ℝ 0 N, add_zero, mul_sub]

/-- Natural degree `(laguerreRadauPoly N).natDegree = N + 1`. -/
@[simp]
theorem natDegree_laguerreRadauPoly (N : ℕ) : (laguerreRadauPoly N).natDegree = N + 1 := by
  rw [laguerreRadauPoly_eq_neg_X_mul, neg_mul, Polynomial.natDegree_neg,
    Polynomial.natDegree_mul Polynomial.X_ne_zero (Polynomial.genLaguerre_ne_zero ℝ 1 N),
    Polynomial.natDegree_X, Polynomial.natDegree_genLaguerre, add_comm]

/-- Leading coefficient `(laguerreRadauPoly N).leadingCoeff = -((-1) ^ N / N!)`. -/
@[simp]
theorem leadingCoeff_laguerreRadauPoly (N : ℕ) :
    (laguerreRadauPoly N).leadingCoeff = -((-1 : ℝ) ^ N / (N.factorial : ℝ)) := by
  rw [laguerreRadauPoly_eq_neg_X_mul, neg_mul, Polynomial.leadingCoeff_neg,
    Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul,
    Polynomial.leadingCoeff_genLaguerre]

/-- `laguerreRadauPoly N` is nonzero for every `N : ℕ`. -/
theorem laguerreRadauPoly_ne_zero (N : ℕ) : laguerreRadauPoly N ≠ 0 := by
  intro h0
  have hlc := leadingCoeff_laguerreRadauPoly N
  rw [h0, Polynomial.leadingCoeff_zero] at hlc
  have hne : -((-1 : ℝ) ^ N / (N.factorial : ℝ)) ≠ 0 :=
    neg_ne_zero.mpr
      (div_ne_zero (pow_ne_zero N (by norm_num)) (Nat.cast_ne_zero.mpr N.factorial_ne_zero))
  exact hne hlc.symm

/-- First-derivative identity from the Laguerre ODE:
`Q'(X) = Q(X) - C (N + 1) * L_{N+1}(X)`. -/
theorem derivative_laguerreRadauPoly (N : ℕ) :
    (laguerreRadauPoly N).derivative =
      laguerreRadauPoly N - Polynomial.C ((N : ℝ) + 1) * Polynomial.genLaguerre ℝ 0 (N + 1) := by
  rw [laguerreRadauPoly_def, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
  have hode := Polynomial.genLaguerre_ode ℝ 0 (N + 1)
  rw [zero_add] at hode
  simp only [map_one] at hode
  push_cast at hode
  linear_combination hode

/-- Second-derivative identity:
`Q''(X) = Q'(X) - C (N + 1) * (L_{N+1})'(X)`. -/
theorem second_derivative_laguerreRadauPoly (N : ℕ) :
    (laguerreRadauPoly N).derivative.derivative =
      (laguerreRadauPoly N).derivative -
        Polynomial.C ((N : ℝ) + 1) * (Polynomial.genLaguerre ℝ 0 (N + 1)).derivative := by
  have hd := congrArg Polynomial.derivative (derivative_laguerreRadauPoly N)
  simpa only [Polynomial.derivative_sub, Polynomial.derivative_C_mul] using hd

/-- The `(N + 1)` Laguerre–Gauss–Radau (LGR) nodes on `[0, ∞)`, consisting of the fixed left
endpoint `0` followed by the `N` zeros `Polynomial.genLaguerreZero 1 N` of `L_N^{(1)}`. -/
def laguerreRadauNode (N : ℕ) : Fin (N + 1) → ℝ :=
  Fin.cons 0 (Polynomial.genLaguerreZero 1 N)

theorem laguerreRadauNode_def (N : ℕ) :
    laguerreRadauNode N = Fin.cons 0 (Polynomial.genLaguerreZero 1 N) :=
  rfl

@[simp, grind =]
theorem laguerreRadauNode_zero (N : ℕ) : laguerreRadauNode N 0 = 0 :=
  rfl

@[simp, grind =]
theorem laguerreRadauNode_succ (N : ℕ) (k : Fin N) :
    laguerreRadauNode N k.succ = Polynomial.genLaguerreZero 1 N k :=
  rfl

/-- Interior LGR nodes `laguerreRadauNode N k.succ` are strictly positive. -/
theorem laguerreRadauNode_succ_pos (N : ℕ) (k : Fin N) : 0 < laguerreRadauNode N k.succ := by
  rw [laguerreRadauNode_succ]
  exact Polynomial.genLaguerreZero_pos (by norm_num) N k

/-- Every LGR node `laguerreRadauNode N j` is nonnegative. -/
theorem laguerreRadauNode_nonneg (N : ℕ) (j : Fin (N + 1)) : 0 ≤ laguerreRadauNode N j :=
  Fin.cases (le_rfl) (fun k ↦ (laguerreRadauNode_succ_pos N k).le) j

/-- The LGR nodes `laguerreRadauNode N` are strictly increasing on `Fin (N + 1)`. -/
theorem strictMono_laguerreRadauNode (N : ℕ) : StrictMono (laguerreRadauNode N) := by
  intro i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · refine Fin.cases (fun hij ↦ absurd hij (lt_irrefl 0)) (fun j' _ ↦ ?_) j
    rw [laguerreRadauNode_zero]
    exact laguerreRadauNode_succ_pos N j'
  · refine Fin.cases (fun hij ↦ absurd hij (not_lt_of_ge (Fin.zero_le _))) (fun j' hij ↦ ?_) j
    rw [laguerreRadauNode_succ, laguerreRadauNode_succ]
    exact Polynomial.strictMono_genLaguerreZero (by norm_num) N (Fin.succ_lt_succ_iff.mp hij)

/-- The LGR nodes `laguerreRadauNode N` are pairwise distinct. -/
theorem injective_laguerreRadauNode (N : ℕ) : Function.Injective (laguerreRadauNode N) :=
  (strictMono_laguerreRadauNode N).injective

/-- Exact real root characterization of `laguerreRadauPoly N`: its zeros are precisely
`laguerreRadauNode N j` (`j : Fin (N + 1)`). -/
theorem eval_laguerreRadauPoly_eq_zero_iff (N : ℕ) (x : ℝ) :
    (laguerreRadauPoly N).eval x = 0 ↔ ∃ j : Fin (N + 1), x = laguerreRadauNode N j := by
  rw [laguerreRadauPoly_eq_neg_X_mul, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_X,
    mul_eq_zero, neg_eq_zero]
  constructor
  · rintro (rfl | hx)
    · exact ⟨0, (laguerreRadauNode_zero N).symm⟩
    · have hmem : x ∈ (Polynomial.genLaguerre ℝ 1 N).roots :=
        (Polynomial.mem_roots (Polynomial.genLaguerre_ne_zero ℝ 1 N)).mpr hx
      obtain ⟨k, hk⟩ := (Polynomial.mem_roots_genLaguerre_iff_exists_genLaguerreZero
        (by norm_num) N).mp hmem
      exact ⟨k.succ, by rw [laguerreRadauNode_succ, hk]⟩
  · rintro ⟨j, rfl⟩
    refine Fin.cases (Or.inl (laguerreRadauNode_zero N)) (fun k ↦ Or.inr ?_) j
    rw [laguerreRadauNode_succ]
    exact Polynomial.eval_genLaguerreZero (by norm_num) N k

/-- `laguerreRadauPoly N` vanishes at every LGR node `laguerreRadauNode N j`. -/
@[simp]
theorem eval_laguerreRadauPoly_node (N : ℕ) (j : Fin (N + 1)) :
    (laguerreRadauPoly N).eval (laguerreRadauNode N j) = 0 :=
  (eval_laguerreRadauPoly_eq_zero_iff N _).mpr ⟨j, rfl⟩

/-- `laguerreRadauPoly N` is a scalar multiple of the nodal polynomial
`Lagrange.nodal Finset.univ (laguerreRadauNode N)`. -/
theorem laguerreRadauPoly_eq_C_mul_nodal (N : ℕ) :
    laguerreRadauPoly N =
      Polynomial.C (-((-1 : ℝ) ^ N / (N.factorial : ℝ))) *
        Lagrange.nodal Finset.univ (laguerreRadauNode N) := by
  set ξ := laguerreRadauNode N
  set ω : ℝ[X] := Lagrange.nodal Finset.univ ξ
  have hξ : Function.Injective ξ := injective_laguerreRadauNode N
  have hω_monic : ω.Monic := Polynomial.monic_prod_X_sub_C ξ Finset.univ
  have hω_deg : ω.natDegree = N + 1 := by simp [ω]
  have hc_ne : -((-1 : ℝ) ^ N / (N.factorial : ℝ)) ≠ 0 :=
    neg_ne_zero.mpr
      (div_ne_zero (pow_ne_zero N (by norm_num)) (Nat.cast_ne_zero.mpr N.factorial_ne_zero))
  have hrhs_ne : Polynomial.C (-((-1 : ℝ) ^ N / (N.factorial : ℝ))) * ω ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hc_ne) hω_monic.ne_zero
  refine Polynomial.eq_of_degree_le_of_eval_index_eq Finset.univ hξ.injOn ?_ ?_ ?_ fun j _ ↦ ?_
  · rw [Polynomial.degree_eq_natDegree (laguerreRadauPoly_ne_zero N), natDegree_laguerreRadauPoly,
      Finset.card_univ, Fintype.card_fin]
  · rw [Polynomial.degree_eq_natDegree (laguerreRadauPoly_ne_zero N),
      Polynomial.degree_eq_natDegree hrhs_ne, natDegree_laguerreRadauPoly,
      Polynomial.natDegree_C_mul hc_ne, hω_deg]
  · rw [leadingCoeff_laguerreRadauPoly,
      Polynomial.leadingCoeff_mul (Polynomial.C _) ω, Polynomial.leadingCoeff_C,
      hω_monic.leadingCoeff, mul_one]
  · rw [eval_laguerreRadauPoly_node, Polynomial.eval_mul,
      Lagrange.eval_nodal_at_node (Finset.mem_univ j), mul_zero]

/-- Derivative of `laguerreRadauPoly N` at any LGR node: `Q'(ξ_j) = -(N + 1) * L_{N+1}(ξ_j)`. -/
theorem eval_derivative_laguerreRadauPoly_node (N : ℕ) (j : Fin (N + 1)) :
    (laguerreRadauPoly N).derivative.eval (laguerreRadauNode N j) =
      -((N : ℝ) + 1) * (Polynomial.genLaguerre ℝ 0 (N + 1)).eval (laguerreRadauNode N j) := by
  have hd := congrArg (Polynomial.eval (laguerreRadauNode N j)) (derivative_laguerreRadauPoly N)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    eval_laguerreRadauPoly_node, zero_sub] at hd
  rw [hd]
  ring

/-- `L_{N+1}(ξ_j) ≠ 0` at every LGR node `ξ_j = laguerreRadauNode N j`. -/
theorem laguerre_eval_laguerreRadauNode_ne_zero (N : ℕ) (j : Fin (N + 1)) :
    (Polynomial.genLaguerre ℝ 0 (N + 1)).eval (laguerreRadauNode N j) ≠ 0 := by
  intro h0
  have hQ'0 : (laguerreRadauPoly N).derivative.eval (laguerreRadauNode N j) = 0 := by
    rw [eval_derivative_laguerreRadauPoly_node, h0, mul_zero]
  have hω' := congrArg (fun p : ℝ[X] ↦ p.derivative.eval (laguerreRadauNode N j))
    (laguerreRadauPoly_eq_C_mul_nodal N)
  rw [hQ'0, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C] at hω'
  have hc_ne : -((-1 : ℝ) ^ N / (N.factorial : ℝ)) ≠ 0 :=
    neg_ne_zero.mpr
      (div_ne_zero (pow_ne_zero N (by norm_num)) (Nat.cast_ne_zero.mpr N.factorial_ne_zero))
  have hnod := Lagrange.eval_derivative_nodal_ne_zero (injective_laguerreRadauNode N).injOn
    (Finset.mem_univ j)
  exact mul_ne_zero hc_ne hnod hω'.symm

/-- At every LGR node `ξ_j`, `L_N(ξ_j) = L_{N+1}(ξ_j)`. -/
theorem laguerre_prev_eval_laguerreRadauNode_eq (N : ℕ) (j : Fin (N + 1)) :
    (Polynomial.genLaguerre ℝ 0 N).eval (laguerreRadauNode N j) =
      (Polynomial.genLaguerre ℝ 0 (N + 1)).eval (laguerreRadauNode N j) := by
  have hev := congrArg (Polynomial.eval (laguerreRadauNode N j)) (laguerreRadauPoly_eq_sub N)
  rw [eval_laguerreRadauPoly_node, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub] at hev
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  linarith [(mul_eq_zero.mp hev.symm).resolve_left hN1]

/-- `L_N(ξ_j) ≠ 0` at every LGR node `ξ_j = laguerreRadauNode N j`. -/
theorem laguerre_prev_eval_laguerreRadauNode_ne_zero (N : ℕ) (j : Fin (N + 1)) :
    (Polynomial.genLaguerre ℝ 0 N).eval (laguerreRadauNode N j) ≠ 0 := by
  rw [laguerre_prev_eval_laguerreRadauNode_eq]
  exact laguerre_eval_laguerreRadauNode_ne_zero N j

end LGRNodes

/-! ### 2. Lagrange–Laguerre Interpolants and Differentiation Matrix -/

section LGRDerivatives

private lemma basis_eq_C_inv_eval_nodal_erase {N : ℕ} (ξ : Fin (N + 1) → ℝ)
    (j : Fin (N + 1)) :
    Lagrange.basis Finset.univ ξ j =
      Polynomial.C ((Lagrange.nodal (Finset.univ.erase j) ξ).eval (ξ j))⁻¹ *
        Lagrange.nodal (Finset.univ.erase j) ξ := by
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (Finset.mem_univ j),
    Lagrange.nodalWeight_eq_eval_nodal_erase_inv,
    ← Lagrange.nodal_erase_eq_nodal_div (Finset.mem_univ j)]

/-- Factorized cardinal Lagrange–Laguerre basis identity:
`h_j^{Lag}(X) * (X - C (ξ_j)) = C (-((N + 1) * L_{N+1}(ξ_j))⁻¹) * Q(X)`. -/
theorem lagrangeBasis_mul_X_sub_C_laguerreRadau (N : ℕ) (j : Fin (N + 1)) :
    Lagrange.basis Finset.univ (laguerreRadauNode N) j *
        (Polynomial.X - Polynomial.C (laguerreRadauNode N j)) =
      Polynomial.C (-(((N : ℝ) + 1) *
          (Polynomial.genLaguerre ℝ 0 (N + 1)).eval (laguerreRadauNode N j)))⁻¹ *
        laguerreRadauPoly N := by
  set ξ := laguerreRadauNode N
  set ω : ℝ[X] := Lagrange.nodal Finset.univ ξ
  set ωj : ℝ[X] := Lagrange.nodal (Finset.univ.erase j) ξ
  have hdenom_ne : -(((N : ℝ) + 1) * (Polynomial.genLaguerre ℝ 0 (N + 1)).eval (ξ j)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (by positivity) (laguerre_eval_laguerreRadauNode_ne_zero N j))
  have hω_split : ω = (Polynomial.X - Polynomial.C (ξ j)) * ωj :=
    Lagrange.nodal_eq_mul_nodal_erase (Finset.mem_univ j)
  have hω_deriv : ω.derivative.eval (ξ j) = ωj.eval (ξ j) := by
    rw [← Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ j)]
  have hQ'_nodal : (-((-1 : ℝ) ^ N / (N.factorial : ℝ))) * ωj.eval (ξ j) =
      -(((N : ℝ) + 1) * (Polynomial.genLaguerre ℝ 0 (N + 1)).eval (ξ j)) := by
    have h1 := congrArg (fun p : ℝ[X] ↦ p.derivative.eval (ξ j))
      (laguerreRadauPoly_eq_C_mul_nodal N)
    rw [eval_derivative_laguerreRadauPoly_node, Polynomial.derivative_C_mul, Polynomial.eval_mul,
      Polynomial.eval_C, hω_deriv] at h1
    linarith [h1]
  have hbasis_eq : Lagrange.basis Finset.univ ξ j = Polynomial.C (ωj.eval (ξ j))⁻¹ * ωj :=
    basis_eq_C_inv_eval_nodal_erase ξ j
  have hrel : (ωj.eval (ξ j))⁻¹ =
      (-(((N : ℝ) + 1) * (Polynomial.genLaguerre ℝ 0 (N + 1)).eval (ξ j)))⁻¹ *
        (-((-1 : ℝ) ^ N / (N.factorial : ℝ))) := by
    refine inv_eq_of_mul_eq_one_right ?_
    calc ωj.eval (ξ j) * ((-(((N : ℝ) + 1) * (Polynomial.genLaguerre ℝ 0 (N + 1)).eval (ξ j)))⁻¹ *
          (-((-1 : ℝ) ^ N / (N.factorial : ℝ))))
        = (-(((N : ℝ) + 1) * (Polynomial.genLaguerre ℝ 0 (N + 1)).eval (ξ j)))⁻¹ *
            ((-((-1 : ℝ) ^ N / (N.factorial : ℝ))) * ωj.eval (ξ j)) := by ring
      _ = 1 := by rw [hQ'_nodal, inv_mul_cancel₀ hdenom_ne]
  calc Lagrange.basis Finset.univ ξ j * (Polynomial.X - Polynomial.C (ξ j))
      = Polynomial.C (ωj.eval (ξ j))⁻¹ * ((Polynomial.X - Polynomial.C (ξ j)) * ωj) := by
          rw [hbasis_eq]; ring
    _ = Polynomial.C (-(((N : ℝ) + 1) *
          (Polynomial.genLaguerre ℝ 0 (N + 1)).eval (ξ j)))⁻¹ * laguerreRadauPoly N := by
          rw [← hω_split, hrel, map_mul, mul_assoc, ← laguerreRadauPoly_eq_C_mul_nodal N]

/-- Pointwise closed form of the Lagrange–Laguerre interpolant away from `ξ_j`:
`h_j^{Lag}(ξ) = -(ξ * L'_{N+1}(ξ)) / ((N + 1) * L_{N+1}(ξ_j) * (ξ - ξ_j))`. -/
theorem eval_lagrangeBasis_laguerreRadau_of_ne_node (N : ℕ) (j : Fin (N + 1)) {ξ : ℝ}
    (hξj : ξ ≠ laguerreRadauNode N j) :
    (Lagrange.basis Finset.univ (laguerreRadauNode N) j).eval ξ =
      -(ξ * (Polynomial.genLaguerre ℝ 0 (N + 1)).derivative.eval ξ) /
        (((N : ℝ) + 1) * (Polynomial.genLaguerre ℝ 0 (N + 1)).eval (laguerreRadauNode N j) *
          (ξ - laguerreRadauNode N j)) := by
  have hev := congrArg (Polynomial.eval ξ) (lagrangeBasis_mul_X_sub_C_laguerreRadau N j)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    laguerreRadauPoly_def] at hev
  have hsub_ne : ξ - laguerreRadauNode N j ≠ 0 := sub_ne_zero.mpr hξj
  have hL_ne : (Polynomial.genLaguerre ℝ 0 (N + 1)).eval (laguerreRadauNode N j) ≠ 0 :=
    laguerre_eval_laguerreRadauNode_ne_zero N j
  have hN1_ne : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero hN1_ne hL_ne) hsub_ne)]
  calc (Lagrange.basis Finset.univ (laguerreRadauNode N) j).eval ξ *
        (((N : ℝ) + 1) * (Polynomial.genLaguerre ℝ 0 (N + 1)).eval (laguerreRadauNode N j) *
          (ξ - laguerreRadauNode N j))
      = ((N : ℝ) + 1) * (Polynomial.genLaguerre ℝ 0 (N + 1)).eval (laguerreRadauNode N j) *
          ((Lagrange.basis Finset.univ (laguerreRadauNode N) j).eval ξ *
            (ξ - laguerreRadauNode N j)) := by ring
    _ = ((N : ℝ) + 1) * (Polynomial.genLaguerre ℝ 0 (N + 1)).eval (laguerreRadauNode N j) *
          ((-(((N : ℝ) + 1) *
            (Polynomial.genLaguerre ℝ 0 (N + 1)).eval (laguerreRadauNode N j)))⁻¹ *
            (ξ * (Polynomial.genLaguerre ℝ 0 (N + 1)).derivative.eval ξ)) := by rw [hev]
    _ = -(ξ * (Polynomial.genLaguerre ℝ 0 (N + 1)).derivative.eval ξ) := by
          field_simp [hN1_ne, hL_ne]

/-- Off-diagonal entry of the LGR differentiation matrix (`i ≠ j`):
`D_{ij} = L_{N+1}(ξ_i) / (L_{N+1}(ξ_j) * (ξ_i - ξ_j))`. -/
theorem derivMatrix_laguerreRadau_of_ne (N : ℕ) {i j : Fin (N + 1)} (hij : i ≠ j) :
    Lagrange.derivMatrix (laguerreRadauNode N) i j =
      (Polynomial.genLaguerre ℝ 0 (N + 1)).eval (laguerreRadauNode N i) /
        ((Polynomial.genLaguerre ℝ 0 (N + 1)).eval (laguerreRadauNode N j) *
          (laguerreRadauNode N i - laguerreRadauNode N j)) := by
  set ξ := laguerreRadauNode N
  set ω : ℝ[X] := Lagrange.nodal Finset.univ ξ
  have hξ : Function.Injective ξ := injective_laguerreRadauNode N
  have hbasis : Lagrange.basis Finset.univ ξ j =
      Polynomial.C ((Lagrange.nodal (Finset.univ.erase j) ξ).eval (ξ j))⁻¹ *
        Lagrange.nodal (Finset.univ.erase j) ξ :=
    basis_eq_C_inv_eval_nodal_erase ξ j
  have hω_deriv : ω.derivative.eval (ξ j) = (Lagrange.nodal (Finset.univ.erase j) ξ).eval (ξ j) :=
    Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ j)
  have hnod_deriv_ne : ω.derivative.eval (ξ j) ≠ 0 :=
    Lagrange.eval_derivative_nodal_ne_zero hξ.injOn (Finset.mem_univ j)
  have hratio : Lagrange.derivMatrix ξ i j =
      ω.derivative.eval (ξ i) / (ω.derivative.eval (ξ j) * (ξ i - ξ j)) := by
    rw [Lagrange.derivMatrix_apply, hbasis, Polynomial.derivative_C_mul, Polynomial.eval_mul,
      Polynomial.eval_C, ← hω_deriv]
    have hnod_ratio := Lagrange.eval_derivative_nodal_erase_div_eval_derivative_nodal_of_ne
      hξ.injOn (Finset.mem_univ j) (Finset.mem_univ i) hij.symm
    have hden_ne : (ω.derivative.eval (ξ i)) ≠ 0 :=
      Lagrange.eval_derivative_nodal_ne_zero hξ.injOn (Finset.mem_univ i)
    have hij_ne : ξ i - ξ j ≠ 0 := sub_ne_zero.mpr (hξ.ne hij)
    calc (ω.derivative.eval (ξ j))⁻¹ *
          (Lagrange.nodal (Finset.univ.erase j) ξ).derivative.eval (ξ i)
        = (ω.derivative.eval (ξ j))⁻¹ *
            (((Lagrange.nodal (Finset.univ.erase j) ξ).derivative.eval (ξ i) /
              ω.derivative.eval (ξ i)) * ω.derivative.eval (ξ i)) := by
            rw [div_mul_cancel₀ _ hden_ne]
      _ = (ω.derivative.eval (ξ j))⁻¹ * ((1 / (ξ i - ξ j)) * ω.derivative.eval (ξ i)) := by
            rw [hnod_ratio]
      _ = ω.derivative.eval (ξ i) / (ω.derivative.eval (ξ j) * (ξ i - ξ j)) := by
            field_simp [hnod_deriv_ne, hij_ne]
  rw [hratio]
  have hc_ne : -((-1 : ℝ) ^ N / (N.factorial : ℝ)) ≠ 0 :=
    neg_ne_zero.mpr
      (div_ne_zero (pow_ne_zero N (by norm_num)) (Nat.cast_ne_zero.mpr N.factorial_ne_zero))
  have hQi : (laguerreRadauPoly N).derivative.eval (ξ i) =
      (-((-1 : ℝ) ^ N / (N.factorial : ℝ))) * ω.derivative.eval (ξ i) := by
    have h := congrArg (fun p : ℝ[X] ↦ p.derivative.eval (ξ i)) (laguerreRadauPoly_eq_C_mul_nodal N)
    simpa [ω] using h
  have hQj : (laguerreRadauPoly N).derivative.eval (ξ j) =
      (-((-1 : ℝ) ^ N / (N.factorial : ℝ))) * ω.derivative.eval (ξ j) := by
    have h := congrArg (fun p : ℝ[X] ↦ p.derivative.eval (ξ j)) (laguerreRadauPoly_eq_C_mul_nodal N)
    simpa [ω] using h
  rw [eval_derivative_laguerreRadauPoly_node] at hQi hQj
  have hj_ne : (Polynomial.genLaguerre ℝ 0 (N + 1)).eval (ξ j) ≠ 0 :=
    laguerre_eval_laguerreRadauNode_ne_zero N j
  have hij_ne : ξ i - ξ j ≠ 0 := sub_ne_zero.mpr (hξ.ne hij)
  have hN1_ne : (N : ℝ) + 1 ≠ 0 := by positivity
  calc ω.derivative.eval (ξ i) / (ω.derivative.eval (ξ j) * (ξ i - ξ j))
      = ((-((-1 : ℝ) ^ N / (N.factorial : ℝ))) * ω.derivative.eval (ξ i)) /
          (((-((-1 : ℝ) ^ N / (N.factorial : ℝ))) * ω.derivative.eval (ξ j)) * (ξ i - ξ j)) := by
          field_simp [hc_ne, hnod_deriv_ne, hij_ne]
    _ = (-((N : ℝ) + 1) * (Polynomial.genLaguerre ℝ 0 (N + 1)).eval (ξ i)) /
          ((-((N : ℝ) + 1) * (Polynomial.genLaguerre ℝ 0 (N + 1)).eval (ξ j)) * (ξ i - ξ j)) := by
          rw [← hQi, ← hQj]
    _ = (Polynomial.genLaguerre ℝ 0 (N + 1)).eval (ξ i) /
          ((Polynomial.genLaguerre ℝ 0 (N + 1)).eval (ξ j) * (ξ i - ξ j)) := by
          field_simp [hN1_ne, hj_ne, hij_ne]

private lemma derivMatrix_laguerreRadau_self_eq_half_ratio (N : ℕ) (j : Fin (N + 1)) :
    Lagrange.derivMatrix (laguerreRadauNode N) j j =
      (1 / 2 : ℝ) *
        ((laguerreRadauPoly N).derivative.derivative.eval (laguerreRadauNode N j) /
          (laguerreRadauPoly N).derivative.eval (laguerreRadauNode N j)) := by
  set ξ := laguerreRadauNode N
  set ω : ℝ[X] := Lagrange.nodal Finset.univ ξ
  have hξ : Function.Injective ξ := injective_laguerreRadauNode N
  have hc_ne : -((-1 : ℝ) ^ N / (N.factorial : ℝ)) ≠ 0 :=
    neg_ne_zero.mpr
      (div_ne_zero (pow_ne_zero N (by norm_num)) (Nat.cast_ne_zero.mpr N.factorial_ne_zero))
  have hω'_ne : ω.derivative.eval (ξ j) ≠ 0 :=
    Lagrange.eval_derivative_nodal_ne_zero hξ.injOn (Finset.mem_univ j)
  have hbasis : Lagrange.basis Finset.univ ξ j =
      Polynomial.C ((Lagrange.nodal (Finset.univ.erase j) ξ).eval (ξ j))⁻¹ *
        Lagrange.nodal (Finset.univ.erase j) ξ :=
    basis_eq_C_inv_eval_nodal_erase ξ j
  have hω_deriv : ω.derivative.eval (ξ j) =
      (Lagrange.nodal (Finset.univ.erase j) ξ).eval (ξ j) :=
    Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ j)
  have hhalf := Lagrange.eval_derivative_nodal_erase_div_eval_derivative_nodal_eq_half
    (r := ξ) (s := Finset.univ) (by norm_num : (2 : ℝ) ≠ 0) (Finset.mem_univ j)
  have hdiag_ω : Lagrange.derivMatrix ξ j j =
      (1 / 2 : ℝ) * ((Polynomial.derivative^[2] ω).eval (ξ j) / ω.derivative.eval (ξ j)) := by
    rw [Lagrange.derivMatrix_apply, hbasis, Polynomial.derivative_C_mul, Polynomial.eval_mul,
      Polynomial.eval_C, ← hω_deriv, ← div_eq_inv_mul, hhalf]
  have hQ' : (laguerreRadauPoly N).derivative.eval (ξ j) =
      (-((-1 : ℝ) ^ N / (N.factorial : ℝ))) * ω.derivative.eval (ξ j) := by
    have h := congrArg (fun p : ℝ[X] ↦ p.derivative.eval (ξ j)) (laguerreRadauPoly_eq_C_mul_nodal N)
    simpa [ω] using h
  have hQ'' : (laguerreRadauPoly N).derivative.derivative.eval (ξ j) =
      (-((-1 : ℝ) ^ N / (N.factorial : ℝ))) * (Polynomial.derivative^[2] ω).eval (ξ j) := by
    have h := congrArg (fun p : ℝ[X] ↦ p.derivative.derivative.eval (ξ j))
      (laguerreRadauPoly_eq_C_mul_nodal N)
    simpa [ω, Function.iterate_succ_apply'] using h
  rw [hdiag_ω, hQ'', hQ']
  field_simp [hc_ne, hω'_ne]

/-- Diagonal entry of the LGR differentiation matrix at any interior node `k.succ`:
`h_{k+1}^{'Lag}(ξ_{k+1}) = 1 / 2`. -/
theorem derivMatrix_laguerreRadau_succ_self (N : ℕ) (k : Fin N) :
    Lagrange.derivMatrix (laguerreRadauNode N) k.succ k.succ = 1 / 2 := by
  rw [derivMatrix_laguerreRadau_self_eq_half_ratio]
  have hQ'' := congrArg (Polynomial.eval (laguerreRadauNode N k.succ))
    (second_derivative_laguerreRadauPoly N)
  have hL'_zero :
      (Polynomial.genLaguerre ℝ 0 (N + 1)).derivative.eval (laguerreRadauNode N k.succ) = 0 := by
    rw [Polynomial.derivative_genLaguerre_succ ℝ 0 N, zero_add, Polynomial.eval_neg,
      laguerreRadauNode_succ, Polynomial.eval_genLaguerreZero (by norm_num) N k, neg_zero]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hL'_zero, mul_zero,
    sub_zero] at hQ''
  have hQ'_ne : (laguerreRadauPoly N).derivative.eval (laguerreRadauNode N k.succ) ≠ 0 := by
    rw [eval_derivative_laguerreRadauPoly_node]
    exact mul_ne_zero (by positivity |> neg_ne_zero.mpr)
      (laguerre_eval_laguerreRadauNode_ne_zero N k.succ)
  rw [hQ'', div_self hQ'_ne, mul_one]

/-- Diagonal entry of the LGR differentiation matrix at `ξ_0 = 0`:
`h_0^{'Lag}(0) = -(N : ℝ) / 2` for every `N : ℕ`. -/
theorem derivMatrix_laguerreRadau_zero_zero (N : ℕ) :
    Lagrange.derivMatrix (laguerreRadauNode N) 0 0 = -(N : ℝ) / 2 := by
  rw [derivMatrix_laguerreRadau_self_eq_half_ratio, laguerreRadauNode_zero]
  have hQ'0 : (laguerreRadauPoly N).derivative.eval 0 = -((N : ℝ) + 1) := by
    have h := eval_derivative_laguerreRadauPoly_node N 0
    rw [laguerreRadauNode_zero, Polynomial.eval_zero_genLaguerre, zero_add,
      Ring.choose_natCast, Nat.choose_self, Nat.cast_one, mul_one] at h
    exact h
  have hL'0 : (Polynomial.genLaguerre ℝ 0 (N + 1)).derivative.eval 0 = -((N : ℝ) + 1) := by
    rw [Polynomial.derivative_genLaguerre_succ ℝ 0 N, zero_add, Polynomial.eval_neg,
      Polynomial.eval_zero_genLaguerre, add_comm (1 : ℝ), ← Nat.cast_succ, Ring.choose_natCast,
      Nat.choose_succ_self_right, Nat.cast_succ]
  have hQ''0 : (laguerreRadauPoly N).derivative.derivative.eval 0 = (N : ℝ) * ((N : ℝ) + 1) := by
    have h := congrArg (Polynomial.eval (0 : ℝ)) (second_derivative_laguerreRadauPoly N)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hQ'0, hL'0] at h
    linarith
  rw [hQ''0, hQ'0]
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hN1]

/-- Complete formula for all entries of the `(N + 1) × (N + 1)` LGR differentiation matrix:
`-N / 2` at `(0, 0)`, `1 / 2` at the interior diagonal entries `(i, i)` (`i ≠ 0`), and
`L_{N+1}(ξ_i) / (L_{N+1}(ξ_j) * (ξ_i - ξ_j))` off the diagonal (`i ≠ j`). -/
theorem derivMatrix_laguerreRadau_eq (N : ℕ) (i j : Fin (N + 1)) :
    Lagrange.derivMatrix (laguerreRadauNode N) i j =
      if i = j then
        if i = 0 then -(N : ℝ) / 2 else 1 / 2
      else
        (Polynomial.genLaguerre ℝ 0 (N + 1)).eval (laguerreRadauNode N i) /
          ((Polynomial.genLaguerre ℝ 0 (N + 1)).eval (laguerreRadauNode N j) *
            (laguerreRadauNode N i - laguerreRadauNode N j)) := by
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · rw [ite_eq_left rfl]
      exact derivMatrix_laguerreRadau_zero_zero N
    · rw [ite_eq_right (Fin.succ_ne_zero k)]
      exact derivMatrix_laguerreRadau_succ_self N k
  · rw [ite_eq_right hij]
    exact derivMatrix_laguerreRadau_of_ne N hij

end LGRDerivatives

/-! ### 3. LGR Quadrature Weights and Exactness -/

section LGRQuadrature

/-- Standard exponential Laguerre–Gauss–Radau quadrature weight at node `j : Fin (N + 1)`. -/
def laguerreRadauWeight (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ),
    (Lagrange.basis Finset.univ (laguerreRadauNode N) j).eval x * Real.exp (-x)

theorem laguerreRadauWeight_def (N : ℕ) (j : Fin (N + 1)) :
    laguerreRadauWeight N j =
      ∫ x in Set.Ioi (0 : ℝ),
        (Lagrange.basis Finset.univ (laguerreRadauNode N) j).eval x * Real.exp (-x) :=
  rfl

private lemma integrableOn_poly_mul_exp_neg (p : ℝ[X]) :
    IntegrableOn (fun x : ℝ ↦ p.eval x * Real.exp (-x)) (Set.Ioi 0) := by
  simpa using Polynomial.integrableOn_poly_mul_laguerreWeight (α := 0) (by norm_num) p

/-- **Exactness of `(N + 1)`-point Laguerre–Gauss–Radau quadrature** up to degree `2 * N`:
for every `p : ℝ[X]` with `p.natDegree ≤ 2 * N`, the `(N + 1)`-point LGR sum of
`p.eval (laguerreRadauNode N j)` equals `∫ x in Ioi 0, p.eval x * exp (-x)`. -/
theorem integral_poly_mul_exp_neg_eq_sum_laguerreRadauWeight (N : ℕ) {p : ℝ[X]}
    (hp : p.natDegree ≤ 2 * N) :
    ∫ x in Set.Ioi (0 : ℝ), p.eval x * Real.exp (-x) =
      ∑ j : Fin (N + 1), laguerreRadauWeight N j * p.eval (laguerreRadauNode N j) := by
  set ξ := laguerreRadauNode N
  set Q := laguerreRadauPoly N
  have hξ : Function.Injective ξ := injective_laguerreRadauNode N
  let q : ℝ[X] := p / Q
  let r : ℝ[X] := p % Q
  have hp_div : Q * q + r = p := EuclideanDomain.div_add_mod p Q
  have hr_deg : r.degree < ((N + 1 : ℕ) : WithBot ℕ) := by
    have h := Polynomial.degree_mod_lt p (laguerreRadauPoly_ne_zero N)
    rwa [Polynomial.degree_eq_natDegree (laguerreRadauPoly_ne_zero N),
      natDegree_laguerreRadauPoly] at h
  have hq_deg : q.natDegree < N ∨ q = 0 := by
    by_cases hq0 : q = 0
    · exact Or.inr hq0
    · left
      have hQ_deg : Q.degree = ((N + 1 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree (laguerreRadauPoly_ne_zero N),
          natDegree_laguerreRadauPoly]
      have hp_deg : p.degree ≤ ((2 * N : ℕ) : WithBot ℕ) :=
        Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hp)
      have hr_nat : r.natDegree ≤ N := by
        by_cases hr0 : r = 0
        · simp [hr0]
        · rw [Polynomial.degree_eq_natDegree hr0] at hr_deg
          exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hr_deg)
      have hr_le : r.degree ≤ ((2 * N : ℕ) : WithBot ℕ) :=
        Polynomial.degree_le_natDegree.trans
          (WithBot.coe_le_coe.mpr (Nat.le_trans hr_nat (Nat.le_mul_of_pos_left N Nat.two_pos)))
      have hQq_le : (Q * q).degree ≤ ((2 * N : ℕ) : WithBot ℕ) :=
        eq_sub_of_add_eq hp_div ▸ (Polynomial.degree_sub_le p r).trans (max_le hp_deg hr_le)
      rw [Polynomial.degree_mul, hQ_deg, Polynomial.degree_eq_natDegree hq0] at hQq_le
      have hnat : (N + 1) + q.natDegree ≤ 2 * N := by exact_mod_cast hQq_le
      omega
  have hQq_int : ∫ x in Set.Ioi (0 : ℝ), (Q * q).eval x * Real.exp (-x) = 0 := by
    rcases hq_deg with hq_lt | hq0
    · have hcongr : (fun x : ℝ ↦ (Q * q).eval x * Real.exp (-x)) =
          fun x : ℝ ↦ -((q.eval x * (Polynomial.genLaguerre ℝ 1 N).eval x) *
            (x ^ (1 : ℝ) * Real.exp (-x))) := by
        ext x
        simp only [Q, laguerreRadauPoly_eq_neg_X_mul, Polynomial.eval_mul, Polynomial.eval_neg,
          Polynomial.eval_X, Real.rpow_one]
        ring
      rw [hcongr, integral_neg, Polynomial.integral_poly_mul_genLaguerre_eq_zero (α := 1)
        (by norm_num) hq_lt, neg_zero]
    · simp [hq0]
  have hr_interp : r = ∑ j : Fin (N + 1), Polynomial.C (p.eval (ξ j)) *
      Lagrange.basis Finset.univ ξ j := by
    have hr_card : r.degree < #(Finset.univ : Finset (Fin (N + 1))) := by simpa using hr_deg
    rw [Lagrange.eq_interpolate_of_eval_eq (fun j ↦ p.eval (ξ j)) hξ.injOn hr_card]
    · rfl
    · intro j _
      have hev := congrArg (Polynomial.eval (ξ j)) hp_div
      simpa [Q, ξ, eval_laguerreRadauPoly_node] using hev
  have hsplit : (fun x : ℝ ↦ p.eval x * Real.exp (-x)) =
      fun x : ℝ ↦ (Q * q).eval x * Real.exp (-x) + r.eval x * Real.exp (-x) := by
    ext x
    rw [← hp_div, Polynomial.eval_add, add_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ congrFun hsplit x),
    integral_add (integrableOn_poly_mul_exp_neg (Q * q)) (integrableOn_poly_mul_exp_neg r),
    hQq_int, zero_add]
  have hr_fun : (fun x : ℝ ↦ r.eval x * Real.exp (-x)) =
      fun x : ℝ ↦ ∑ j : Fin (N + 1),
        p.eval (ξ j) * ((Lagrange.basis Finset.univ ξ j).eval x * Real.exp (-x)) := by
    ext x
    rw [hr_interp, Polynomial.eval_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ congrFun hr_fun x),
    integral_finsetSum _ fun j _ ↦
      (integrableOn_poly_mul_exp_neg (Lagrange.basis Finset.univ ξ j)).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, ← laguerreRadauWeight_def, mul_comm]

/-- Closed-form LGR quadrature weight:
`laguerreRadauWeight N j = 1 / ((N + 1) * L_N(ξ_j)^2)`. -/
theorem laguerreRadauWeight_eq (N : ℕ) (j : Fin (N + 1)) :
    laguerreRadauWeight N j =
      1 / (((N : ℝ) + 1) * ((Polynomial.genLaguerre ℝ 0 N).eval (laguerreRadauNode N j)) ^ 2) := by
  set ξ := laguerreRadauNode N
  set L := Polynomial.genLaguerre ℝ 0 N
  set hj := Lagrange.basis Finset.univ ξ j
  have hξ : Function.Injective ξ := injective_laguerreRadauNode N
  have hLj_ne : L.eval (ξ j) ≠ 0 := laguerre_prev_eval_laguerreRadauNode_ne_zero N j
  have hN1_ne : (N : ℝ) + 1 ≠ 0 := by positivity
  let α : ℝ := (((N : ℝ) + 1) * L.eval (ξ j))⁻¹
  have hα_ne : α ≠ 0 := inv_ne_zero (mul_ne_zero hN1_ne hLj_ne)
  have hj_deg : hj.natDegree = N := by
    simpa [hj] using Lagrange.natDegree_basis hξ.injOn (Finset.mem_univ j)
  have hj_ne : hj ≠ 0 := Lagrange.basis_ne_zero hξ.injOn (Finset.mem_univ j)
  have hQL_lc : (laguerreRadauPoly N).leadingCoeff = -L.leadingCoeff := by
    rw [leadingCoeff_laguerreRadauPoly, Polynomial.leadingCoeff_genLaguerre]
  have hj_lc : hj.leadingCoeff = α * L.leadingCoeff := by
    have hfac := congrArg Polynomial.leadingCoeff (lagrangeBasis_mul_X_sub_C_laguerreRadau N j)
    rw [Polynomial.leadingCoeff_mul, (Polynomial.monic_X_sub_C _).leadingCoeff, mul_one,
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hQL_lc,
      ← laguerre_prev_eval_laguerreRadauNode_eq N j, inv_neg, neg_mul_neg] at hfac
    exact hfac
  let rem : ℝ[X] := hj - Polynomial.C α * L
  have hrem_deg : rem.natDegree < N ∨ rem = 0 := by
    rcases eq_or_ne rem 0 with h0 | hne
    · exact Or.inr h0
    · left
      have hCL_ne : Polynomial.C α * L ≠ 0 :=
        mul_ne_zero (Polynomial.C_ne_zero.mpr hα_ne) (Polynomial.genLaguerre_ne_zero ℝ 0 N)
      have hdeg_eq : hj.degree = (Polynomial.C α * L).degree := by
        rw [Polynomial.degree_eq_natDegree hj_ne, Polynomial.degree_eq_natDegree hCL_ne, hj_deg,
          Polynomial.natDegree_C_mul hα_ne, Polynomial.natDegree_genLaguerre]
      have hd_lt := Polynomial.degree_sub_lt_left hdeg_eq hj_ne
        (by rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hj_lc])
      rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hj_ne, hj_deg] at hd_lt
      exact WithBot.coe_lt_coe.mp hd_lt
  have hrem_int : ∫ x in Set.Ioi (0 : ℝ), (rem * L).eval x * Real.exp (-x) = 0 := by
    rcases hrem_deg with hlt | h0
    · simpa [Polynomial.eval_mul] using
        Polynomial.integral_poly_mul_genLaguerre_eq_zero (α := 0) (by norm_num) hlt
    · simp [h0]
  have hrem_deg_le : (rem * L).natDegree ≤ 2 * N := by
    have hrem_le : rem.natDegree ≤ N := by
      rcases hrem_deg with hlt | h0
      · exact hlt.le
      · simp [h0]
    exact Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_genLaguerre]; omega)
  have hquad_rem := integral_poly_mul_exp_neg_eq_sum_laguerreRadauWeight N hrem_deg_le
  rw [hrem_int] at hquad_rem
  have hL2_deg : (L ^ 2).natDegree ≤ 2 * N :=
    Polynomial.natDegree_pow_le.trans (by rw [Polynomial.natDegree_genLaguerre])
  have hquad_L2 := integral_poly_mul_exp_neg_eq_sum_laguerreRadauWeight N hL2_deg
  have hL2_int : ∫ x in Set.Ioi (0 : ℝ), (L ^ 2).eval x * Real.exp (-x) = 1 := by
    have hnorm := Polynomial.integral_genLaguerre_mul (α := 0) (by norm_num) N N
    simp only [↓reduceIte, zero_add, Real.rpow_zero, one_mul] at hnorm
    have hgam : Real.Gamma ((N : ℝ) + 1) / (N.factorial : ℝ) = 1 := by
      rw [Real.Gamma_nat_eq_factorial]
      exact div_self (Nat.cast_ne_zero.mpr N.factorial_ne_zero)
    rw [hgam] at hnorm
    refine (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_).trans hnorm
    simp [L, sq]
  rw [hL2_int] at hquad_L2
  have hL2_sum : ∑ k : Fin (N + 1), laguerreRadauWeight N k * (L ^ 2).eval (ξ k) = 1 :=
    hquad_L2.symm
  have hsum_rem : ∑ k : Fin (N + 1), laguerreRadauWeight N k * (rem * L).eval (ξ k) =
      laguerreRadauWeight N j * L.eval (ξ j) - α := by
    have hterm : ∀ k : Fin (N + 1),
        laguerreRadauWeight N k * (rem * L).eval (ξ k) =
          (if k = j then laguerreRadauWeight N k * L.eval (ξ k) else 0) -
            α * (laguerreRadauWeight N k * (L ^ 2).eval (ξ k)) := fun k ↦ by
      simp only [rem, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, sq]
      by_cases hkj : k = j
      · subst hkj
        rw [ite_eq_left rfl, Lagrange.eval_basis_self hξ.injOn (Finset.mem_univ k)]
        ring
      · rw [ite_eq_right hkj, Lagrange.eval_basis_of_ne (Ne.symm hkj) (Finset.mem_univ k)]
        ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hL2_sum, mul_one]
    simp
  have hwL : laguerreRadauWeight N j * L.eval (ξ j) = α :=
    sub_eq_zero.mp (hsum_rem ▸ hquad_rem.symm)
  rw [eq_div_iff (mul_ne_zero hN1_ne (pow_ne_zero 2 hLj_ne))]
  calc laguerreRadauWeight N j * (((N : ℝ) + 1) * L.eval (ξ j) ^ 2)
      = (laguerreRadauWeight N j * L.eval (ξ j)) * (((N : ℝ) + 1) * L.eval (ξ j)) := by ring
    _ = α * (((N : ℝ) + 1) * L.eval (ξ j)) := by rw [hwL]
    _ = 1 := inv_mul_cancel₀ (mul_ne_zero hN1_ne hLj_ne)

/-- Closed-form left-endpoint LGR weight: `laguerreRadauWeight N 0 = 1 / (N + 1)`. -/
@[simp]
theorem laguerreRadauWeight_zero (N : ℕ) :
    laguerreRadauWeight N 0 = 1 / ((N : ℝ) + 1) := by
  rw [laguerreRadauWeight_eq, laguerreRadauNode_zero, Polynomial.eval_zero_genLaguerre,
    zero_add, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, one_pow, mul_one]

/-- Strict positivity of every LGR quadrature weight. -/
theorem laguerreRadauWeight_pos (N : ℕ) (j : Fin (N + 1)) : 0 < laguerreRadauWeight N j := by
  rw [laguerreRadauWeight_eq]
  have hsq : 0 < ((Polynomial.genLaguerre ℝ 0 N).eval (laguerreRadauNode N j)) ^ 2 :=
    sq_pos_of_ne_zero (laguerre_prev_eval_laguerreRadauNode_ne_zero N j)
  positivity

/-- The `(N + 1)` standard exponential LGR quadrature weights sum to `1`. -/
theorem sum_laguerreRadauWeight (N : ℕ) :
    ∑ j : Fin (N + 1), laguerreRadauWeight N j = 1 := by
  have h := integral_poly_mul_exp_neg_eq_sum_laguerreRadauWeight N (p := 1) (by simp)
  simp only [Polynomial.eval_one, one_mul, mul_one] at h
  have hint : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) = 1 := by
    simpa [one_mul, Real.rpow_zero] using
      (Polynomial.integral_genLaguerre_mul (α := 0) (by norm_num) 0 0)
  rw [hint] at h
  exact h.symm

end LGRQuadrature

/-! ### 4. Scaled Laguerre Functions and Lagrange–SLF Collocation -/

section ScaledLaguerreFunctions

/-- Scaled Laguerre function (SLF) of order `i` and length scale `lam`:
`L̂_i(ξ) = exp (-ξ / (2 * lam)) * L_i (ξ / lam)`. -/
def scaledLaguerreFun (lam : ℝ) (i : ℕ) (ξ : ℝ) : ℝ :=
  Real.exp (-ξ / (2 * lam)) * (Polynomial.genLaguerre ℝ 0 i).eval (ξ / lam)

theorem scaledLaguerreFun_def (lam : ℝ) (i : ℕ) :
    scaledLaguerreFun lam i =
      fun ξ ↦ Real.exp (-ξ / (2 * lam)) * (Polynomial.genLaguerre ℝ 0 i).eval (ξ / lam) :=
  rfl

@[grind =]
theorem scaledLaguerreFun_apply (lam : ℝ) (i : ℕ) (ξ : ℝ) :
    scaledLaguerreFun lam i ξ =
      Real.exp (-ξ / (2 * lam)) * (Polynomial.genLaguerre ℝ 0 i).eval (ξ / lam) :=
  rfl

/-- At `ξ = 0`, every scaled Laguerre function evaluates to `1`. -/
@[simp, grind =]
theorem scaledLaguerreFun_zero_arg (lam : ℝ) (i : ℕ) : scaledLaguerreFun lam i 0 = 1 := by
  simp [scaledLaguerreFun_apply, Ring.choose_natCast]

/-- Specialization `lam = 1`: `scaledLaguerreFun 1 i ξ = exp (-ξ / 2) * L_i(ξ)`. -/
@[simp, grind =]
theorem scaledLaguerreFun_one_param (i : ℕ) (ξ : ℝ) :
    scaledLaguerreFun 1 i ξ = Real.exp (-ξ / 2) * (Polynomial.genLaguerre ℝ 0 i).eval ξ := by
  simp [scaledLaguerreFun_apply]

/-- Every scaled Laguerre function with positive length scale `0 < lam` decays to `0` as
`ξ → ∞`. -/
theorem tendsto_scaledLaguerreFun_atTop {lam : ℝ} (hlam : 0 < lam) (i : ℕ) :
    Filter.Tendsto (scaledLaguerreFun lam i) Filter.atTop (nhds 0) := by
  set P := Polynomial.genLaguerre ℝ 0 i
  have hsum : Filter.Tendsto (fun ξ : ℝ ↦ ∑ k ∈ range (P.natDegree + 1),
      P.coeff k * ((ξ / lam) ^ (k : ℝ) * Real.exp (-(1 / 2 : ℝ) * (ξ / lam))))
      Filter.atTop (nhds 0) := by
    rw [show (0 : ℝ) = ∑ _k ∈ range (P.natDegree + 1), (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    have hcomp : Filter.Tendsto (fun ξ : ℝ ↦ ξ / lam) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_div_const hlam Filter.tendsto_id
    have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) (1 / 2) (by norm_num)).comp
      hcomp).const_mul (P.coeff k)
    simpa only [Function.comp_def, mul_zero] using hlim
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with ξ hξ
  rw [scaledLaguerreFun_apply, Polynomial.eval_eq_sum_range, mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.rpow_natCast]
  have hexp : Real.exp (-ξ / (2 * lam)) = Real.exp (-(1 / 2 : ℝ) * (ξ / lam)) := by
    congr 1; field_simp [hlam.ne']
  rw [hexp]
  ring

/-- Every pair of scaled Laguerre functions with positive length scale `0 < lam` is integrable
over `(0, ∞)`. -/
theorem integrableOn_scaledLaguerreFun_mul {lam : ℝ} (hlam : 0 < lam) (i j : ℕ) :
    IntegrableOn (fun ξ : ℝ ↦ scaledLaguerreFun lam i ξ * scaledLaguerreFun lam j ξ)
      (Set.Ioi 0) := by
  have hint : IntegrableOn (fun y : ℝ ↦
      ((Polynomial.genLaguerre ℝ 0 i * Polynomial.genLaguerre ℝ 0 j).eval y * Real.exp (-y)))
      (Set.Ioi (lam⁻¹ * 0)) := by
    rw [mul_zero]
    exact integrableOn_poly_mul_exp_neg _
  have hcomp := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
    (fun y : ℝ ↦ (Polynomial.genLaguerre ℝ 0 i * Polynomial.genLaguerre ℝ 0 j).eval y *
      Real.exp (-y))
    (0 : ℝ) (inv_pos.mpr hlam)).mpr hint
  refine hcomp.congr_fun (fun ξ _ ↦ ?_) measurableSet_Ioi
  dsimp only [Function.comp_def]
  rw [scaledLaguerreFun_apply, scaledLaguerreFun_apply, Polynomial.eval_mul]
  have hexp : Real.exp (-ξ / (2 * lam)) * Real.exp (-ξ / (2 * lam)) =
      Real.exp (-(lam⁻¹ * ξ)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hlam.ne']
    ring
  have hdiv : lam⁻¹ * ξ = ξ / lam := by rw [div_eq_inv_mul]
  rw [hdiv, mul_mul_mul_comm, hexp, ← hdiv]
  ring

/-- **Scaled Laguerre Function `L²(0, ∞)` orthogonality**: for `0 < lam`,
`∫ ξ in Ioi 0, scaledLaguerreFun lam i ξ * scaledLaguerreFun lam j ξ = if i = j then lam else 0`. -/
theorem integral_scaledLaguerreFun_mul {lam : ℝ} (hlam : 0 < lam) (i j : ℕ) :
    ∫ ξ in Set.Ioi (0 : ℝ), scaledLaguerreFun lam i ξ * scaledLaguerreFun lam j ξ =
      if i = j then lam else 0 := by
  have hfun : (fun ξ : ℝ ↦ scaledLaguerreFun lam i ξ * scaledLaguerreFun lam j ξ) =
      fun ξ : ℝ ↦ ((Polynomial.genLaguerre ℝ 0 i).eval (lam⁻¹ * ξ) *
        (Polynomial.genLaguerre ℝ 0 j).eval (lam⁻¹ * ξ) * Real.exp (-(lam⁻¹ * ξ))) := by
    ext ξ
    rw [scaledLaguerreFun_apply, scaledLaguerreFun_apply, ← div_eq_inv_mul]
    have hexp : Real.exp (-ξ / (2 * lam)) * Real.exp (-ξ / (2 * lam)) = Real.exp (-(ξ / lam)) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hlam.ne']
      ring
    calc Real.exp (-ξ / (2 * lam)) * (Polynomial.genLaguerre ℝ 0 i).eval (ξ / lam) *
          (Real.exp (-ξ / (2 * lam)) * (Polynomial.genLaguerre ℝ 0 j).eval (ξ / lam))
        = (Polynomial.genLaguerre ℝ 0 i).eval (ξ / lam) *
            (Polynomial.genLaguerre ℝ 0 j).eval (ξ / lam) *
            (Real.exp (-ξ / (2 * lam)) * Real.exp (-ξ / (2 * lam))) := by ring
      _ = _ := by rw [hexp]
  rw [hfun]
  have hscale := MeasureTheory.integral_comp_mul_left_Ioi
    (fun y : ℝ ↦ (Polynomial.genLaguerre ℝ 0 i).eval y * (Polynomial.genLaguerre ℝ 0 j).eval y *
      Real.exp (-y)) 0 (inv_pos.mpr hlam)
  rw [mul_zero, inv_inv] at hscale
  have hortho := Polynomial.integral_genLaguerre_mul (α := 0) (by norm_num) i j
  simp only [zero_add, Real.rpow_zero, one_mul] at hortho
  rw [hscale, hortho]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left rfl, Real.Gamma_nat_eq_factorial,
      div_self (Nat.cast_ne_zero.mpr i.factorial_ne_zero), smul_eq_mul, mul_one]
  · simp [hij]

/-- The `j`-th Lagrange–SLF cardinal interpolant on `(N + 1)` LGR nodes:
`ĥ_j^{Lag}(ξ) = exp (-(ξ - ξ_j) / 2) * h_j^{Lag}(ξ)`. -/
def slfLagrangeInterp (N : ℕ) (j : Fin (N + 1)) (ξ : ℝ) : ℝ :=
  Real.exp (-(ξ - laguerreRadauNode N j) / 2) *
    (Lagrange.basis Finset.univ (laguerreRadauNode N) j).eval ξ

theorem slfLagrangeInterp_def (N : ℕ) (j : Fin (N + 1)) :
    slfLagrangeInterp N j = fun ξ ↦
      Real.exp (-(ξ - laguerreRadauNode N j) / 2) *
        (Lagrange.basis Finset.univ (laguerreRadauNode N) j).eval ξ :=
  rfl

@[grind =]
theorem slfLagrangeInterp_apply (N : ℕ) (j : Fin (N + 1)) (ξ : ℝ) :
    slfLagrangeInterp N j ξ =
      Real.exp (-(ξ - laguerreRadauNode N j) / 2) *
        (Lagrange.basis Finset.univ (laguerreRadauNode N) j).eval ξ :=
  rfl

/-- Ratio form `exp (-ξ / 2) / exp (-ξ_j / 2) * h_j^{Lag}(ξ)`. -/
theorem slfLagrangeInterp_eq_div (N : ℕ) (j : Fin (N + 1)) (ξ : ℝ) :
    slfLagrangeInterp N j ξ =
      Real.exp (-ξ / 2) / Real.exp (-laguerreRadauNode N j / 2) *
        (Lagrange.basis Finset.univ (laguerreRadauNode N) j).eval ξ := by
  rw [slfLagrangeInterp_apply, ← Real.exp_sub]
  congr 2
  ring

/-- Kronecker-delta cardinal property: `ĥ_j^{Lag}(ξ_i) = if j = i then 1 else 0`. -/
@[simp]
theorem slfLagrangeInterp_node (N : ℕ) (j i : Fin (N + 1)) :
    slfLagrangeInterp N j (laguerreRadauNode N i) = if j = i then 1 else 0 := by
  rw [slfLagrangeInterp_apply]
  by_cases hji : j = i
  · subst hji
    simp [Lagrange.eval_basis_self (injective_laguerreRadauNode N).injOn (Finset.mem_univ j)]
  · rw [ite_eq_right hji, Lagrange.eval_basis_of_ne hji (Finset.mem_univ i), mul_zero]

/-- Smooth derivative `HasDerivAt` of `slfLagrangeInterp N j` at every point `ξ : ℝ`. -/
theorem hasDerivAt_slfLagrangeInterp (N : ℕ) (j : Fin (N + 1)) (ξ : ℝ) :
    HasDerivAt (slfLagrangeInterp N j)
      (Real.exp (-(ξ - laguerreRadauNode N j) / 2) *
        ((Lagrange.basis Finset.univ (laguerreRadauNode N) j).derivative.eval ξ -
          (1 / 2 : ℝ) * (Lagrange.basis Finset.univ (laguerreRadauNode N) j).eval ξ)) ξ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -(t - laguerreRadauNode N j) / 2) (-(1 / 2 : ℝ)) ξ :=
    (((hasDerivAt_id ξ).sub_const (laguerreRadauNode N j)).neg.div_const 2).congr_deriv (by ring)
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t - laguerreRadauNode N j) / 2))
      (-(1 / 2 : ℝ) * Real.exp (-(ξ - laguerreRadauNode N j) / 2)) ξ :=
    hlin.exp.congr_deriv (by ring)
  have hpoly := (Lagrange.basis Finset.univ (laguerreRadauNode N) j).hasDerivAt ξ
  refine (hexp.mul hpoly).congr_deriv ?_
  ring

/-- Exact derivative of the Lagrange–SLF interpolant at every LGR collocation node:
- off-diagonal (`i ≠ j`): `L̂_{N+1}(ξ_i) / (L̂_{N+1}(ξ_j) * (ξ_i - ξ_j))`;
- interior diagonal (`i = j ≠ 0`): `0`;
- left boundary (`i = j = 0`): `-(N + 1) / 2`. -/
theorem deriv_slfLagrangeInterp_node (N : ℕ) (j i : Fin (N + 1)) :
    deriv (slfLagrangeInterp N j) (laguerreRadauNode N i) =
      if i = j then
        if i = 0 then -((N : ℝ) + 1) / 2 else 0
      else
        scaledLaguerreFun 1 (N + 1) (laguerreRadauNode N i) /
          (scaledLaguerreFun 1 (N + 1) (laguerreRadauNode N j) *
            (laguerreRadauNode N i - laguerreRadauNode N j)) := by
  rw [(hasDerivAt_slfLagrangeInterp N j (laguerreRadauNode N i)).deriv]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, sub_self, neg_zero, zero_div, Real.exp_zero, one_mul,
      Lagrange.eval_basis_self (injective_laguerreRadauNode N).injOn (Finset.mem_univ i), mul_one]
    change Lagrange.derivMatrix (laguerreRadauNode N) i i - (1 / 2 : ℝ) = _
    rw [derivMatrix_laguerreRadau_eq N i i, ite_eq_left rfl]
    split_ifs <;> ring
  · rw [ite_eq_right hij,
      Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ i), mul_zero, sub_zero]
    change Real.exp (-(laguerreRadauNode N i - laguerreRadauNode N j) / 2) *
        Lagrange.derivMatrix (laguerreRadauNode N) i j = _
    rw [derivMatrix_laguerreRadau_of_ne N hij, scaledLaguerreFun_one_param,
      scaledLaguerreFun_one_param]
    have hexp : Real.exp (-(laguerreRadauNode N i - laguerreRadauNode N j) / 2) =
        Real.exp (-laguerreRadauNode N i / 2) / Real.exp (-laguerreRadauNode N j / 2) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [hexp]
    have hej : Real.exp (-laguerreRadauNode N j / 2) ≠ 0 := (Real.exp_pos _).ne'
    have hLj : (Polynomial.genLaguerre ℝ 0 (N + 1)).eval (laguerreRadauNode N j) ≠ 0 :=
      laguerre_eval_laguerreRadauNode_ne_zero N j
    have hij_ne : laguerreRadauNode N i - laguerreRadauNode N j ≠ 0 :=
      sub_ne_zero.mpr ((injective_laguerreRadauNode N).ne hij)
    field_simp [hej, hLj, hij_ne]

/-- SLF-adapted LGR quadrature weight:
`ω̂(ξ_i) = exp (ξ_i) * laguerreRadauWeight N i = exp (ξ_i) / ((N + 1) * L_N(ξ_i)^2)`. -/
def slfRadauWeight (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  Real.exp (laguerreRadauNode N i) * laguerreRadauWeight N i

theorem slfRadauWeight_def (N : ℕ) (i : Fin (N + 1)) :
    slfRadauWeight N i = Real.exp (laguerreRadauNode N i) * laguerreRadauWeight N i :=
  rfl

/-- Closed-form SLF quadrature weight:
`ω̂(ξ_i) = exp (ξ_i) / ((N + 1) * L_N(ξ_i)^2)`. -/
theorem slfRadauWeight_eq (N : ℕ) (i : Fin (N + 1)) :
    slfRadauWeight N i =
      Real.exp (laguerreRadauNode N i) /
        (((N : ℝ) + 1) * ((Polynomial.genLaguerre ℝ 0 N).eval (laguerreRadauNode N i)) ^ 2) := by
  rw [slfRadauWeight_def, laguerreRadauWeight_eq, mul_one_div]

/-- At `i = 0`, `slfRadauWeight N 0 = 1 / (N + 1)`. -/
@[simp]
theorem slfRadauWeight_zero (N : ℕ) : slfRadauWeight N 0 = 1 / ((N : ℝ) + 1) := by
  rw [slfRadauWeight_def, laguerreRadauNode_zero, Real.exp_zero, one_mul, laguerreRadauWeight_zero]

/-- Strict positivity of every SLF quadrature weight. -/
theorem slfRadauWeight_pos (N : ℕ) (i : Fin (N + 1)) : 0 < slfRadauWeight N i :=
  mul_pos (Real.exp_pos _) (laguerreRadauWeight_pos N i)

/-- **Exact SLF diagonal mass-matrix theorem**: the unweighted `L²(0, ∞)` inner product of
two Lagrange–SLF interpolants is exact via `(N + 1)`-point LGR quadrature and therefore diagonal:
`∫ ξ in Ioi 0, ĥ_j^{Lag}(ξ) * ĥ_k^{Lag}(ξ) = if j = k then slfRadauWeight N j else 0`. -/
theorem integral_slfLagrangeInterp_mul (N : ℕ) (j k : Fin (N + 1)) :
    ∫ ξ in Set.Ioi (0 : ℝ), slfLagrangeInterp N j ξ * slfLagrangeInterp N k ξ =
      if j = k then slfRadauWeight N j else 0 := by
  set ξn := laguerreRadauNode N
  set hj := Lagrange.basis Finset.univ ξn j
  set hk := Lagrange.basis Finset.univ ξn k
  have hξn : Function.Injective ξn := injective_laguerreRadauNode N
  have hfun : (fun ξ : ℝ ↦ slfLagrangeInterp N j ξ * slfLagrangeInterp N k ξ) =
      fun ξ : ℝ ↦ (Polynomial.C (Real.exp ((ξn j + ξn k) / 2)) * (hj * hk)).eval ξ *
        Real.exp (-ξ) := by
    ext ξ
    rw [slfLagrangeInterp_apply, slfLagrangeInterp_apply, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_mul]
    have hexp : Real.exp (-(ξ - ξn j) / 2) * Real.exp (-(ξ - ξn k) / 2) =
        Real.exp ((ξn j + ξn k) / 2) * Real.exp (-ξ) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc Real.exp (-(ξ - ξn j) / 2) * hj.eval ξ * (Real.exp (-(ξ - ξn k) / 2) * hk.eval ξ)
        = (Real.exp (-(ξ - ξn j) / 2) * Real.exp (-(ξ - ξn k) / 2)) * (hj.eval ξ * hk.eval ξ) := by
          ring
      _ = _ := by rw [hexp]; ring
  rw [hfun]
  have hj_deg : hj.natDegree ≤ N := by
    simpa [hj] using (Lagrange.natDegree_basis hξn.injOn (Finset.mem_univ j)).le
  have hk_deg : hk.natDegree ≤ N := by
    simpa [hk] using (Lagrange.natDegree_basis hξn.injOn (Finset.mem_univ k)).le
  have hp_deg : (Polynomial.C (Real.exp ((ξn j + ξn k) / 2)) * (hj * hk)).natDegree ≤ 2 * N :=
    Polynomial.natDegree_C_mul_le _ _ |>.trans (Polynomial.natDegree_mul_le.trans (by omega))
  rw [integral_poly_mul_exp_neg_eq_sum_laguerreRadauWeight N hp_deg]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl, Finset.sum_eq_single j]
    · rw [slfRadauWeight_def]
      dsimp only [ξn, hj, hk]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
        Lagrange.eval_basis_self hξn.injOn (Finset.mem_univ j), one_mul, mul_one]
      have hexp : Real.exp ((laguerreRadauNode N j + laguerreRadauNode N j) / 2) =
          Real.exp (laguerreRadauNode N j) := by
        congr 1; ring
      rw [hexp, mul_comm]
    · intro i _ hij
      dsimp only [ξn, hj, hk]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
        Lagrange.eval_basis_of_ne hij.symm (Finset.mem_univ i), zero_mul, mul_zero, mul_zero]
    · intro hj_abs
      exact absurd (Finset.mem_univ j) hj_abs
  · rw [ite_eq_right hjk]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    dsimp only [ξn, hj, hk]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul]
    by_cases hij : j = i
    · subst hij
      rw [Lagrange.eval_basis_of_ne (Ne.symm hjk) (Finset.mem_univ j), mul_zero, mul_zero, mul_zero]
    · rw [Lagrange.eval_basis_of_ne hij (Finset.mem_univ i), zero_mul, mul_zero, mul_zero]

end ScaledLaguerreFunctions

/-! ### 5. Semi-Infinite Modal Filter Basis (`laguerreDecayMode`) -/

section FilterBasis

/-- Semi-infinite boundary-vanishing Laguerre modal filter basis:
`ϕ_0(ξ) = exp (-ξ / 2)` and `ϕ_k(ξ) = exp (-ξ / 2) * (L_k(ξ) - L_{k-1}(ξ))` for `k ≥ 1`. -/
def laguerreDecayMode : ℕ → ℝ → ℝ
  | 0 => fun ξ ↦ scaledLaguerreFun 1 0 ξ
  | k + 1 => fun ξ ↦ scaledLaguerreFun 1 (k + 1) ξ - scaledLaguerreFun 1 k ξ

theorem laguerreDecayMode_def (k : ℕ) :
    laguerreDecayMode k = match k with
      | 0 => fun ξ ↦ scaledLaguerreFun 1 0 ξ
      | m + 1 => fun ξ ↦ scaledLaguerreFun 1 (m + 1) ξ - scaledLaguerreFun 1 m ξ := by
  cases k <;> rfl

@[simp, grind =]
theorem laguerreDecayMode_zero (ξ : ℝ) : laguerreDecayMode 0 ξ = Real.exp (-ξ / 2) := by
  simp [laguerreDecayMode]

@[simp, grind =]
theorem laguerreDecayMode_succ (k : ℕ) (ξ : ℝ) :
    laguerreDecayMode (k + 1) ξ = scaledLaguerreFun 1 (k + 1) ξ - scaledLaguerreFun 1 k ξ :=
  rfl

/-- Explicit exponential-difference form for `1 ≤ k`:
`laguerreDecayMode k ξ = exp (-ξ / 2) * (L_k(ξ) - L_{k-1}(ξ))`. -/
theorem laguerreDecayMode_eq_exp_mul {k : ℕ} (hk : 1 ≤ k) (ξ : ℝ) :
    laguerreDecayMode k ξ =
      Real.exp (-ξ / 2) *
        ((Polynomial.genLaguerre ℝ 0 k).eval ξ - (Polynomial.genLaguerre ℝ 0 (k - 1)).eval ξ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [laguerreDecayMode_succ, scaledLaguerreFun_one_param, scaledLaguerreFun_one_param,
    Nat.add_sub_cancel]
  ring

/-- Boundary evaluation at `ξ = 0`: `ϕ_k(0) = 1` if `k = 0` and `0` if `k ≥ 1`. -/
@[simp]
theorem laguerreDecayMode_zero_arg (k : ℕ) :
    laguerreDecayMode k 0 = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp
  | succ m => simp [laguerreDecayMode_succ]

/-- Higher Laguerre filter modes vanish at the interface `ξ = 0`. -/
theorem laguerreDecayMode_pos_zero_arg {k : ℕ} (hk : 1 ≤ k) : laguerreDecayMode k 0 = 0 := by
  rw [laguerreDecayMode_zero_arg, ite_eq_right (by omega)]

/-- Every Laguerre filter mode decays to `0` as `ξ → ∞`. -/
theorem tendsto_laguerreDecayMode_atTop (k : ℕ) :
    Filter.Tendsto (laguerreDecayMode k) Filter.atTop (nhds 0) := by
  cases k with
  | zero => exact tendsto_scaledLaguerreFun_atTop zero_lt_one 0
  | succ m =>
    rw [show laguerreDecayMode (m + 1) =
        fun ξ ↦ scaledLaguerreFun 1 (m + 1) ξ - scaledLaguerreFun 1 m ξ from
      funext (laguerreDecayMode_succ m)]
    have h := (tendsto_scaledLaguerreFun_atTop zero_lt_one (m + 1)).sub
      (tendsto_scaledLaguerreFun_atTop zero_lt_one m)
    simpa only [sub_zero] using h

end FilterBasis

/-! ### 6. Low-Order Witnesses and Degree-`(2N + 1)` Sharpness -/

section Witnesses

/-- Concrete `N = 0` (`1`-point) LGR rule witness: node `0`, weight `1`, SLF weight `1`,
`derivMatrix 0 0 = 0`, and `deriv (slfLagrangeInterp 0 0) 0 = -1 / 2`. -/
theorem laguerreRadau_witness_zero :
    laguerreRadauNode 0 0 = 0 ∧
      laguerreRadauWeight 0 0 = 1 ∧
      slfRadauWeight 0 0 = 1 ∧
      Lagrange.derivMatrix (laguerreRadauNode 0) 0 0 = 0 ∧
      deriv (slfLagrangeInterp 0 0) 0 = -1 / 2 := by
  refine ⟨laguerreRadauNode_zero 0, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · rw [derivMatrix_laguerreRadau_zero_zero]
    simp
  · have h := deriv_slfLagrangeInterp_node 0 0 0
    simp only [laguerreRadauNode_zero, ↓reduceIte, Nat.cast_zero, zero_add] at h
    linarith

/-- Concrete `N = 1` (`2`-point) LGR rule witness: nodes `0, 2`, standard weights `1 / 2, 1 / 2`,
SLF weights `1 / 2, exp 2 / 2`, exact `(0, 0)` derivative `-1 / 2`, and SLF derivatives `-1, 0`. -/
theorem laguerreRadau_witness_one :
    laguerreRadauNode 1 0 = 0 ∧
      laguerreRadauNode 1 1 = 2 ∧
      laguerreRadauWeight 1 0 = 1 / 2 ∧
      laguerreRadauWeight 1 1 = 1 / 2 ∧
      slfRadauWeight 1 0 = 1 / 2 ∧
      slfRadauWeight 1 1 = Real.exp 2 / 2 ∧
      Lagrange.derivMatrix (laguerreRadauNode 1) 0 0 = -1 / 2 ∧
      Lagrange.derivMatrix (laguerreRadauNode 1) 1 1 = 1 / 2 ∧
      deriv (slfLagrangeInterp 1 0) 0 = -1 ∧
      deriv (slfLagrangeInterp 1 1) 2 = 0 := by
  have hξ1 : laguerreRadauNode 1 1 = 2 := by
    have hs := Polynomial.genLaguerreSmallestZero_one (α := 1) (by norm_num)
    rw [Polynomial.genLaguerreSmallestZero_def] at hs
    simp only [Nat.zero_lt_one, ↓reduceDIte] at hs
    change laguerreRadauNode 1 (0 : Fin 1).succ = 2
    rw [laguerreRadauNode_succ]
    rw [show (0 : Fin 1) = ⟨0, Nat.zero_lt_one⟩ from rfl, hs]
    norm_num
  have hw0 : laguerreRadauWeight 1 0 = 1 / 2 := by simp; norm_num
  have hw1 : laguerreRadauWeight 1 1 = 1 / 2 := by
    have hsum := sum_laguerreRadauWeight 1
    rw [Fin.sum_univ_two, hw0] at hsum
    linarith
  have hω1 : slfRadauWeight 1 1 = Real.exp 2 / 2 := by
    rw [slfRadauWeight_def, hξ1, hw1]
    ring
  have hd00 : Lagrange.derivMatrix (laguerreRadauNode 1) 0 0 = -1 / 2 := by
    rw [derivMatrix_laguerreRadau_zero_zero]
    norm_num
  have hd11 : Lagrange.derivMatrix (laguerreRadauNode 1) 1 1 = 1 / 2 :=
    derivMatrix_laguerreRadau_succ_self 1 0
  have hslf0 : deriv (slfLagrangeInterp 1 0) 0 = -1 := by
    have h := deriv_slfLagrangeInterp_node 1 0 0
    rw [laguerreRadauNode_zero] at h
    simp only [↓reduceIte, Nat.cast_one] at h
    linarith [h]
  have hslf1 : deriv (slfLagrangeInterp 1 1) 2 = 0 := by
    have h := deriv_slfLagrangeInterp_node 1 1 1
    rw [hξ1] at h
    simpa using h
  exact ⟨laguerreRadauNode_zero 1, hξ1, hw0, hw1, by simp; norm_num, hω1, hd00, hd11, hslf0, hslf1⟩

/-- **Degree-`(2N + 1)` sharpness** of `(N + 1)`-point LGR quadrature for every `N : ℕ`:
the degree-`(2N + 1)` polynomial `Q_N * L_N^{(1)} = -X * (L_N^{(1)})^2` vanishes at every LGR
node while its exponential integral on `(0, ∞)` is `-(N + 1) ≠ 0`. -/
theorem integral_poly_mul_exp_neg_ne_sum_laguerreRadauWeight_sharp (N : ℕ) :
    let p : ℝ[X] := laguerreRadauPoly N * Polynomial.genLaguerre ℝ 1 N
    p.natDegree = 2 * N + 1 ∧
      ∫ x in Set.Ioi (0 : ℝ), p.eval x * Real.exp (-x) = -((N : ℝ) + 1) ∧
      ∫ x in Set.Ioi (0 : ℝ), p.eval x * Real.exp (-x) ≠
        ∑ j : Fin (N + 1), laguerreRadauWeight N j * p.eval (laguerreRadauNode N j) := by
  intro p
  have hdeg : p.natDegree = 2 * N + 1 := by
    dsimp only [p]
    rw [Polynomial.natDegree_mul (laguerreRadauPoly_ne_zero N)
        (Polynomial.genLaguerre_ne_zero ℝ 1 N),
      natDegree_laguerreRadauPoly, Polynomial.natDegree_genLaguerre]
    omega
  have hint : ∫ x in Set.Ioi (0 : ℝ), p.eval x * Real.exp (-x) = -((N : ℝ) + 1) := by
    have hcongr : (fun x : ℝ ↦ p.eval x * Real.exp (-x)) =
        fun x : ℝ ↦ -((Polynomial.genLaguerre ℝ 1 N).eval x *
          (Polynomial.genLaguerre ℝ 1 N).eval x * (x ^ (1 : ℝ) * Real.exp (-x))) := by
      ext x
      dsimp only [p]
      rw [laguerreRadauPoly_eq_neg_X_mul, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_neg, Polynomial.eval_X, Real.rpow_one]
      ring
    have hnorm := Polynomial.integral_genLaguerre_mul (α := 1) (by norm_num) N N
    simp only [↓reduceIte] at hnorm
    have hgam : Real.Gamma ((1 : ℝ) + (N : ℝ) + 1) / (N.factorial : ℝ) = (N : ℝ) + 1 := by
      have harg : (1 : ℝ) + (N : ℝ) + 1 = ((N + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [harg, Real.Gamma_nat_eq_factorial, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
      have hfac : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
      field_simp [hfac]
    rw [hcongr, integral_neg, hnorm, hgam]
  have hsum : ∑ j : Fin (N + 1), laguerreRadauWeight N j * p.eval (laguerreRadauNode N j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      simp only [p, Polynomial.eval_mul, eval_laguerreRadauPoly_node, zero_mul, mul_zero]
  refine ⟨hdeg, hint, ?_⟩
  rw [hint, hsum]
  exact neg_ne_zero.mpr (by positivity)

end Witnesses

end Quadrature
