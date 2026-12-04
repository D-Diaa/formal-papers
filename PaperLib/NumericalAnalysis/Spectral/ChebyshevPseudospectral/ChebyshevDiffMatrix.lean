module

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import PaperLib.NumericalAnalysis.Interpolation.BarycentricChebyshev.BarycentricFormulaWeights

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDeriv
import PaperLib.NumericalAnalysis.FiniteDifference.Stencil
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chebyshev--Gauss--Lobatto Nodes, Endpoint Scale Factors, and Differentiation Matrices

Pseudospectral differentiation calculus on the $(N + 1)$ Chebyshev--Gauss--Lobatto
(Clenshaw--Curtis) nodes `chebyshevGaussLobattoNodes N j = cos (j * π / N)` (`0 ≤ j ≤ N`),
bridging `Polynomial.Chebyshev.clenshawCurtisNode` and
`NumericalAnalysis.BarycentricChebyshev.chebyshevNodeSecond`:

* `NumericalAnalysis.TensorRichardsonSpectral.chebyshevGaussLobattoNodes`: transparent alias of
  `Polynomial.Chebyshev.clenshawCurtisNode`, paired with
  `chebyshevGaussLobattoNodes_eq_chebyshevNodeSecond`.
* `NumericalAnalysis.TensorRichardsonSpectral.chebyshevEndpointScale`: Trefethen's endpoint scale
  factor $c_j = 2$ at $j \in \{0, N\}$ and $c_j = 1$ for $0 < j < N$, reciprocal to
  `NumericalAnalysis.BarycentricChebyshev.chebyshevEndpointWeight`.
* `NumericalAnalysis.TensorRichardsonSpectral.chebyshevNodalPoly_eq_scalar_nodal`: nodal polynomial
  identity $(X^2 - 1) T_N'(X) = N \cdot 2^{N - 1} \prod_{j = 0}^N (X - x_j)$ ($N \ge 1$).
* `NumericalAnalysis.TensorRichardsonSpectral.chebyshevDiffMatrix`: Trefethen's
  $(N + 1) \times (N + 1)$ Chebyshev pseudospectral differentiation matrix $D_N$, together with
  closed-form off-diagonal and diagonal formulas (`_zero`, `_offDiag`, `_row_sum`,
  `_diag_eq_neg_sum`, `_centrosymmetric`, `_diag_interior`, `_diag_zero`, `_diag_last`),
  polynomial exactness (`chebyshevDiffMatrix_exactOnPoly`, `_pow_exactOnPoly`), nilpotency
  (`_pow_eq_zero`, `isNilpotent_chebyshevDiffMatrix`), and explicit $N = 2$ sharpness witnesses.

All results are proved under standard Lean axioms.
-/

open scoped Polynomial Matrix
open Polynomial

public section

namespace NumericalAnalysis.TensorRichardsonSpectral

/-! ### Section 1: Chebyshev--Gauss--Lobatto Nodes and Endpoint Scale Factors -/

/-- The $(N + 1)$ Chebyshev--Gauss--Lobatto nodes $x_j = \cos(j\pi / N) \in [-1, 1]$, realized
transparently via `Polynomial.Chebyshev.clenshawCurtisNode`. -/
noncomputable abbrev chebyshevGaussLobattoNodes : (N : ℕ) → Fin (N + 1) → ℝ :=
  Polynomial.Chebyshev.clenshawCurtisNode

/-- Bridge identifying `chebyshevGaussLobattoNodes` (i.e.,
`Polynomial.Chebyshev.clenshawCurtisNode`) with
`NumericalAnalysis.BarycentricChebyshev.chebyshevNodeSecond`. -/
theorem chebyshevGaussLobattoNodes_eq_chebyshevNodeSecond (N : ℕ) :
    chebyshevGaussLobattoNodes N = BarycentricChebyshev.chebyshevNodeSecond N := by
  funext j
  dsimp only [chebyshevGaussLobattoNodes]
  rw [Polynomial.Chebyshev.clenshawCurtisNode_eq_cos, BarycentricChebyshev.chebyshevNodeSecond_def]

/-- Trefethen's endpoint scale factor $c_j = 2$ for $j \in \{0, N\}$ and $1$ otherwise. -/
def chebyshevEndpointScale (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  if (j : ℕ) = 0 ∨ (j : ℕ) = N then 2 else 1

/-- Definitional unfolding of `chebyshevEndpointScale`. -/
theorem chebyshevEndpointScale_def (N : ℕ) (j : Fin (N + 1)) :
    chebyshevEndpointScale N j = if (j : ℕ) = 0 ∨ (j : ℕ) = N then 2 else 1 := by rfl

/-- `chebyshevEndpointScale` is strictly positive. -/
theorem chebyshevEndpointScale_pos (N : ℕ) (j : Fin (N + 1)) :
    0 < chebyshevEndpointScale N j := by
  rw [chebyshevEndpointScale_def]; split_ifs <;> norm_num

/-- Reciprocity relation $c_j \delta_j = 1$ with `chebyshevEndpointWeight`. -/
theorem chebyshevEndpointScale_mul_chebyshevEndpointWeight (N : ℕ) (j : Fin (N + 1)) :
    chebyshevEndpointScale N j * BarycentricChebyshev.chebyshevEndpointWeight N j = 1 := by
  rw [chebyshevEndpointScale_def, BarycentricChebyshev.chebyshevEndpointWeight_def]
  split_ifs <;> norm_num

/-- Symmetry $c_{N - j} = c_j$ of Trefethen's endpoint scale factor. -/
theorem chebyshevEndpointScale_rev (N : ℕ) (j : Fin (N + 1)) :
    chebyshevEndpointScale N j.rev = chebyshevEndpointScale N j := by
  have hiff : ((j.rev : ℕ) = 0 ∨ (j.rev : ℕ) = N) ↔ ((j : ℕ) = 0 ∨ (j : ℕ) = N) := by
    rw [show (j.rev : ℕ) = N - j.1 by simp [Fin.val_rev]]; omega
  rw [chebyshevEndpointScale_def, chebyshevEndpointScale_def]
  simp only [hiff]

/-! ### Section 2: Chebyshev Nodal Polynomial and Differentiation Matrix $D_N$ -/

private lemma eval_derivative_T_interior {N : ℕ} (hN : 1 ≤ N) {j : Fin (N + 1)}
    (hj0 : 0 < (j : ℕ)) (hjN : (j : ℕ) < N) :
    (Polynomial.Chebyshev.T ℝ N).derivative.eval (chebyshevGaussLobattoNodes N j) = 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hθ0 : 0 < (j : ℝ) * Real.pi / (N : ℝ) := by
    have : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj0; positivity
  have hθpi : (j : ℝ) * Real.pi / (N : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hNpos]
    have : (j : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hjN
    nlinarith [Real.pi_pos]
  have hU := Polynomial.Chebyshev.U_real_cos (n := (N : ℤ) - 1) (θ := (j : ℝ) * Real.pi / (N : ℝ))
  rw [show (((N : ℤ) - 1 : ℤ) + 1 : ℝ) * ((j : ℝ) * Real.pi / (N : ℝ)) = (j : ℕ) * Real.pi by
        push_cast; field_simp [hNpos.ne']; ring, Real.sin_nat_mul_pi] at hU
  have hU0 : (Polynomial.Chebyshev.U ℝ ((N : ℤ) - 1)).eval
      (Real.cos ((j : ℝ) * Real.pi / (N : ℝ))) = 0 :=
    (mul_eq_zero.mp hU).resolve_right (Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi).ne'
  dsimp only [chebyshevGaussLobattoNodes]
  rw [Polynomial.Chebyshev.clenshawCurtisNode_eq_cos, Polynomial.Chebyshev.T_derivative_eq_U,
    Polynomial.eval_mul, Polynomial.eval_intCast, hU0, mul_zero]

/-- Nodal-polynomial identity $(X^2 - 1) T_N'(X) = N \cdot 2^{N - 1} \omega(X)$ on the
Chebyshev--Gauss--Lobatto nodes ($N \ge 1$). -/
theorem chebyshevNodalPoly_eq_scalar_nodal {N : ℕ} (hN : 1 ≤ N) :
    (Polynomial.X ^ 2 - 1) * (Polynomial.Chebyshev.T ℝ N).derivative =
      Polynomial.C ((N : ℝ) * (2 : ℝ) ^ (N - 1)) *
        Lagrange.nodal Finset.univ (chebyshevGaussLobattoNodes N) := by
  set P : ℝ[X] := (Polynomial.X ^ 2 - 1) * (Polynomial.Chebyshev.T ℝ N).derivative
  set ω : ℝ[X] := Lagrange.nodal Finset.univ (chebyshevGaussLobattoNodes N)
  obtain ⟨Q, hQ⟩ : ω ∣ P := Finset.prod_dvd_of_coprime
    (fun a _ b _ hab ↦ Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
      (sub_ne_zero.mpr ((Polynomial.Chebyshev.injective_clenshawCurtisNode N).ne hab))))
    fun j _ ↦ Polynomial.dvd_iff_isRoot.mpr <| by
      rw [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one]
      by_cases hj0 : (j : ℕ) = 0
      · rw [show j = 0 from Fin.ext hj0]
        change (Polynomial.Chebyshev.clenshawCurtisNode N 0 ^ 2 - 1) * _ = 0
        rw [Polynomial.Chebyshev.clenshawCurtisNode_zero]; norm_num
      · by_cases hjN : (j : ℕ) = N
        · rw [show j = Fin.last N from Fin.ext hjN,
            chebyshevGaussLobattoNodes_eq_chebyshevNodeSecond,
            BarycentricChebyshev.chebyshevNodeSecond_last hN]
          norm_num
        · rw [eval_derivative_T_interior hN (Nat.pos_of_ne_zero hj0)
            (lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjN), mul_zero]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcoeff_dT : (Polynomial.Chebyshev.T ℝ N).derivative.coeff (N - 1) =
      (N : ℝ) * (2 : ℝ) ^ (N - 1) := by
    have hcT : (Polynomial.Chebyshev.T ℝ N).coeff N = (2 : ℝ) ^ (N - 1) := by
      simpa [Polynomial.leadingCoeff] using
        (show (Polynomial.Chebyshev.T ℝ N).leadingCoeff = (2 : ℝ) ^ (N - 1) by simp)
    rw [Polynomial.coeff_derivative, show N - 1 + 1 = N by omega, hcT,
      show ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) by rw [Nat.cast_sub hN, Nat.cast_one]; ring, mul_comm]
  have hdegdT : (Polynomial.Chebyshev.T ℝ N).derivative.natDegree = N - 1 :=
    le_antisymm ((Polynomial.natDegree_derivative_le _).trans (by simp))
      (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_dT]; positivity))
  have hlcdT : (Polynomial.Chebyshev.T ℝ N).derivative.leadingCoeff =
      (N : ℝ) * (2 : ℝ) ^ (N - 1) := by rw [Polynomial.leadingCoeff, hdegdT, hcoeff_dT]
  have hdT_ne : (Polynomial.Chebyshev.T ℝ N).derivative ≠ 0 := fun h0 ↦
    (by positivity : (0 : ℝ) < (N : ℝ) * (2 : ℝ) ^ (N - 1)).ne'
      (by simpa [hlcdT] using congrArg Polynomial.leadingCoeff h0)
  have hX2_m : (Polynomial.X ^ 2 - 1 : ℝ[X]).Monic :=
    (Polynomial.monic_X_pow 2).sub_of_left (by simp)
  have hdegP : P.natDegree = N + 1 := by
    rw [Polynomial.natDegree_mul hX2_m.ne_zero hdT_ne,
      show (Polynomial.X ^ 2 - 1 : ℝ[X]).natDegree = 2 by compute_degree!, hdegdT]; omega
  have hlcP : P.leadingCoeff = (N : ℝ) * (2 : ℝ) ^ (N - 1) := by
    rw [Polynomial.leadingCoeff_mul, hX2_m.leadingCoeff, one_mul, hlcdT]
  have hω_m : ω.Monic := Lagrange.nodal_monic
  have hQne : Q ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hQ
    exact (by positivity : (0 : ℝ) < (N : ℝ) * (2 : ℝ) ^ (N - 1)).ne'
      (by simpa [hlcP] using congrArg Polynomial.leadingCoeff hQ)
  have hdegQ : Q.natDegree = 0 := by
    have hmul := congrArg Polynomial.natDegree hQ
    rw [hdegP, Polynomial.natDegree_mul hω_m.ne_zero hQne, Lagrange.natDegree_nodal,
      Finset.card_fin] at hmul; omega
  have hlcQ : Q.leadingCoeff = (N : ℝ) * (2 : ℝ) ^ (N - 1) := by
    simpa [hlcP, hω_m.leadingCoeff] using (congrArg Polynomial.leadingCoeff hQ).symm
  rw [hQ, show Q = Polynomial.C Q.leadingCoeff by
    rw [Polynomial.leadingCoeff, hdegQ]; exact Polynomial.eq_C_of_natDegree_eq_zero hdegQ,
    hlcQ, mul_comm]

private lemma derivative_chebyshevNodalPoly (N : ℕ) :
    ((Polynomial.X ^ 2 - 1) * (Polynomial.Chebyshev.T ℝ N).derivative).derivative =
      Polynomial.X * (Polynomial.Chebyshev.T ℝ N).derivative +
        Polynomial.C ((N : ℝ) ^ 2) * Polynomial.Chebyshev.T ℝ N := by
  have hode := Polynomial.Chebyshev.one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T
    (R := ℝ) (N : ℤ)
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    Int.cast_natCast] at hode
  rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_pow,
    Polynomial.derivative_X, Polynomial.derivative_one, sub_zero, mul_one, Nat.cast_ofNat, pow_one,
    show (Polynomial.X ^ 2 - 1 : ℝ[X]) = -(1 - Polynomial.X ^ 2) by ring, neg_mul, hode,
    show ((N : ℝ[X]) ^ 2) = Polynomial.C ((N : ℝ) ^ 2) by rw [map_pow, Polynomial.C_eq_natCast],
    show (Polynomial.C (2 : ℝ) : ℝ[X]) = 2 from Polynomial.C_ofNat 2]; ring

private lemma second_derivative_chebyshevNodalPoly (N : ℕ) :
    Polynomial.derivative^[2] ((Polynomial.X ^ 2 - 1) * (Polynomial.Chebyshev.T ℝ N).derivative) =
      Polynomial.C ((N : ℝ) ^ 2 + 1) * (Polynomial.Chebyshev.T ℝ N).derivative +
        Polynomial.X * (Polynomial.derivative^[2] (Polynomial.Chebyshev.T ℝ N)) := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  rw [derivative_chebyshevNodalPoly N, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_X, one_mul, Polynomial.derivative_C_mul, map_add, map_one]; ring

/-- Trefethen's $(N + 1) \times (N + 1)$ Chebyshev pseudospectral differentiation matrix $D_N$,
$(D_N)_{ij} = \ell_j'(x_i)$. -/
noncomputable def chebyshevDiffMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦
    (Lagrange.basis Finset.univ (chebyshevGaussLobattoNodes N) j).derivative.eval
      (chebyshevGaussLobattoNodes N i)

/-- Definitional unfolding of `chebyshevDiffMatrix`. -/
theorem chebyshevDiffMatrix_def (N : ℕ) :
    chebyshevDiffMatrix N = Matrix.of fun i j ↦
      (Lagrange.basis Finset.univ (chebyshevGaussLobattoNodes N) j).derivative.eval
        (chebyshevGaussLobattoNodes N i) := by rfl

/-- Entrywise formula for `chebyshevDiffMatrix`. -/
@[simp]
theorem chebyshevDiffMatrix_apply (N : ℕ) (i j : Fin (N + 1)) :
    chebyshevDiffMatrix N i j =
      (Lagrange.basis Finset.univ (chebyshevGaussLobattoNodes N) j).derivative.eval
        (chebyshevGaussLobattoNodes N i) := by rfl

private lemma chebyshevDiffMatrix_eq_fornberg (N : ℕ) :
    chebyshevDiffMatrix N =
      NumericalAnalysis.fornbergDiffMatrix (chebyshevGaussLobattoNodes N) 1 := by
  ext i j; simp [chebyshevDiffMatrix_apply, NumericalAnalysis.fornbergDiffMatrix_apply]

/-- For $N = 0$, the $1 \times 1$ Chebyshev differentiation matrix vanishes identically. -/
theorem chebyshevDiffMatrix_zero : chebyshevDiffMatrix 0 = 0 := by
  rw [chebyshevDiffMatrix_eq_fornberg]
  exact NumericalAnalysis.fornbergDiffMatrix_eq_zero_of_card_le
    (Polynomial.Chebyshev.injective_clenshawCurtisNode 0) (by simp)

private lemma nodal_eq_linear_mul_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (j : ι) :
    Lagrange.nodal Finset.univ x =
      (Polynomial.X - Polynomial.C (x j)) * Lagrange.nodal (Finset.univ.erase j) x :=
  (Finset.mul_prod_erase Finset.univ (fun k ↦ Polynomial.X - Polynomial.C (x k))
    (Finset.mem_univ j)).symm

private lemma basis_eq_C_nodalWeight_mul_nodal_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (j : ι) :
    Lagrange.basis Finset.univ x j =
      Polynomial.C (Lagrange.nodalWeight Finset.univ x j) *
        Lagrange.nodal (Finset.univ.erase j) x := by
  have hm : (Polynomial.X - Polynomial.C (x j) : ℝ[X]).Monic := Polynomial.monic_X_sub_C (x j)
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (Finset.mem_univ j),
    nodal_eq_linear_mul_erase x j, Polynomial.div_def, hm.leadingCoeff, inv_one, map_one,
    one_mul, mul_one, Polynomial.mul_divByMonic_cancel_left _ hm]

private lemma nodalWeight_chebyshevGaussLobattoNodes {N : ℕ} (hN : 1 ≤ N) (j : Fin (N + 1)) :
    Lagrange.nodalWeight Finset.univ (chebyshevGaussLobattoNodes N) j =
      ((2 : ℝ) ^ (N - 1) / (N : ℝ)) * BarycentricChebyshev.chebyshevSecondWeight N j := by
  rw [chebyshevGaussLobattoNodes_eq_chebyshevNodeSecond,
    ← BarycentricChebyshev.barycentricWeight_eq_nodalWeight,
    BarycentricChebyshev.barycentricWeight_chebyshevSecond_salzer hN j]

/-- **Trefethen's explicit off-diagonal formula** ($N \ge 1$, $i \ne j$):
$(D_N)_{ij} = \frac{c_i}{c_j} \frac{(-1)^{i + j}}{x_i - x_j}$. -/
theorem chebyshevDiffMatrix_offDiag {N : ℕ} (hN : 1 ≤ N) {i j : Fin (N + 1)} (hij : i ≠ j) :
    chebyshevDiffMatrix N i j =
      (chebyshevEndpointScale N i / chebyshevEndpointScale N j) *
        ((-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) /
          (chebyshevGaussLobattoNodes N i - chebyshevGaussLobattoNodes N j)) := by
  set x := chebyshevGaussLobattoNodes N
  have hx := Polynomial.Chebyshev.injective_clenshawCurtisNode N
  have hdiff : x i - x j ≠ 0 := sub_ne_zero.mpr (hx.ne hij)
  have hwi := Lagrange.nodalWeight_ne_zero hx.injOn (Finset.mem_univ i)
  have hnodal := congrArg (fun p : ℝ[X] ↦ p.derivative.eval (x i)) (nodal_eq_linear_mul_erase x j)
  have hzero : (Lagrange.nodal (Finset.univ.erase j) x).eval (x i) = 0 := by
    rw [Lagrange.eval_nodal]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) (sub_self _)
  simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hzero, zero_add] at hnodal
  have hnd : (Lagrange.nodal Finset.univ x).derivative.eval (x i) =
      (Lagrange.nodalWeight Finset.univ x i)⁻¹ := by
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ i), inv_inv]
  have hoff : chebyshevDiffMatrix N i j =
      (Lagrange.nodalWeight Finset.univ x j / Lagrange.nodalWeight Finset.univ x i) /
        (x i - x j) := by
    rw [chebyshevDiffMatrix_apply, basis_eq_C_nodalWeight_mul_nodal_erase,
      Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      show (Lagrange.nodal (Finset.univ.erase j) (chebyshevGaussLobattoNodes N)).derivative.eval
        (chebyshevGaussLobattoNodes N i) = (Lagrange.nodalWeight Finset.univ x i)⁻¹ / (x i - x j)
        from eq_div_of_mul_eq hdiff (by linarith)]
    dsimp only [x]; field_simp [hwi, hdiff]
  rw [hoff, nodalWeight_chebyshevGaussLobattoNodes hN j,
    nodalWeight_chebyshevGaussLobattoNodes hN i, BarycentricChebyshev.chebyshevSecondWeight_def,
    BarycentricChebyshev.chebyshevSecondWeight_def]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsign : (-1 : ℝ) ^ (j : ℕ) / (-1 : ℝ) ^ (i : ℕ) = (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) := by
    rw [div_eq_iff (pow_ne_zero _ (by norm_num)), pow_add, mul_assoc, mul_left_comm, ← mul_pow]
    norm_num
  rw [mul_div_mul_left _ _ (by positivity : ((2 : ℝ) ^ (N - 1) / (N : ℝ)) ≠ 0), mul_div_mul_comm,
    hsign, eq_inv_of_mul_eq_one_right (chebyshevEndpointScale_mul_chebyshevEndpointWeight N i),
    eq_inv_of_mul_eq_one_right (chebyshevEndpointScale_mul_chebyshevEndpointWeight N j)]
  field_simp [(chebyshevEndpointScale_pos N i).ne', (chebyshevEndpointScale_pos N j).ne']

/-- **Zero row-sum identity**: $\sum_{j=0}^N (D_N)_{ij} = 0$. -/
theorem chebyshevDiffMatrix_row_sum (N : ℕ) (i : Fin (N + 1)) :
    ∑ j : Fin (N + 1), chebyshevDiffMatrix N i j = 0 := by
  simp_rw [chebyshevDiffMatrix_eq_fornberg]
  exact NumericalAnalysis.fornbergDiffMatrix_row_sum_pos
    (Polynomial.Chebyshev.injective_clenshawCurtisNode N) Nat.zero_lt_one i

/-- **Negative-sum diagonal identity**: $(D_N)_{ii} = -\sum_{j \ne i} (D_N)_{ij}$. -/
theorem chebyshevDiffMatrix_diag_eq_neg_sum (N : ℕ) (i : Fin (N + 1)) :
    chebyshevDiffMatrix N i i = -∑ j ∈ Finset.univ.erase i, chebyshevDiffMatrix N i j := by
  have hsum := chebyshevDiffMatrix_row_sum N i
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hsum; linarith

/-- **Centrosymmetry** of $D_N$ ($N \ge 1$): $(D_N)_{N - i, N - j} = -(D_N)_{ij}$. -/
theorem chebyshevDiffMatrix_centrosymmetric {N : ℕ} (hN : 1 ≤ N) (i j : Fin (N + 1)) :
    chebyshevDiffMatrix N i.rev j.rev = -chebyshevDiffMatrix N i j := by
  have hrev : chebyshevGaussLobattoNodes N ∘ (Fin.revPerm : Fin (N + 1) ≃ Fin (N + 1)) =
      (-1 : ℝ) • chebyshevGaussLobattoNodes N :=
    funext fun k ↦ by
      simp only [Function.comp_apply, Fin.revPerm_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul]
      rw [chebyshevGaussLobattoNodes_eq_chebyshevNodeSecond,
        BarycentricChebyshev.chebyshevNodeSecond_rev hN k]
  have h1 := NumericalAnalysis.fornbergDiffMatrix_comp_equiv
    (chebyshevGaussLobattoNodes N) (Fin.revPerm : Fin (N + 1) ≃ Fin (N + 1)) 1 i j
  rw [hrev, NumericalAnalysis.fornbergDiffMatrix_smul
    (Polynomial.Chebyshev.injective_clenshawCurtisNode N) (by norm_num : (-1 : ℝ) ≠ 0) 1] at h1
  simpa only [chebyshevDiffMatrix_eq_fornberg, Fin.revPerm_apply, Matrix.smul_apply, smul_eq_mul,
    pow_one, inv_neg, inv_one, neg_one_mul] using h1.symm

private lemma chebyshevDiffMatrix_diag_eq_nodalPoly_ratio {N : ℕ} (hN : 1 ≤ N)
    (j : Fin (N + 1)) :
    chebyshevDiffMatrix N j j =
      (Polynomial.derivative^[2]
          ((Polynomial.X ^ 2 - 1) * (Polynomial.Chebyshev.T ℝ N).derivative)).eval
        (chebyshevGaussLobattoNodes N j) /
      (2 * ((Polynomial.X ^ 2 - 1) * (Polynomial.Chebyshev.T ℝ N).derivative).derivative.eval
        (chebyshevGaussLobattoNodes N j)) := by
  set x := chebyshevGaussLobattoNodes N with hx_def
  have h2 := congrArg (fun p : ℝ[X] ↦ p.derivative.derivative.eval (x j))
    (nodal_eq_linear_mul_erase x j)
  simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
    zero_mul, add_zero] at h2
  have hwi := Lagrange.nodalWeight_ne_zero
    (Polynomial.Chebyshev.injective_clenshawCurtisNode N).injOn (Finset.mem_univ j)
  have hnd_ne : (Lagrange.nodal Finset.univ x).derivative.eval (x j) ≠ 0 := fun h0 ↦
    hwi (by
      rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ j)]
      change (Lagrange.nodal Finset.univ (chebyshevGaussLobattoNodes N) |>.derivative.eval
        (chebyshevGaussLobattoNodes N j))⁻¹ = 0
      rw [← hx_def, h0, inv_zero])
  have hdiag : chebyshevDiffMatrix N j j =
      (Polynomial.derivative^[2] (Lagrange.nodal Finset.univ x)).eval (x j) /
        (2 * (Lagrange.nodal Finset.univ x).derivative.eval (x j)) := by
    rw [chebyshevDiffMatrix_apply, ← hx_def, basis_eq_C_nodalWeight_mul_nodal_erase,
      Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ j),
      show (Polynomial.derivative^[2] (Lagrange.nodal Finset.univ x)).eval (x j) =
        2 * (Lagrange.nodal (Finset.univ.erase j) x).derivative.eval (x j) by
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
        linarith]
    field_simp [hnd_ne]
  rw [hdiag, chebyshevNodalPoly_eq_scalar_nodal hN, ← hx_def]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
  field_simp [(by positivity : (N : ℝ) * (2 : ℝ) ^ (N - 1) ≠ 0)]

/-- **Trefethen's explicit interior diagonal formula** ($N \ge 1$, $0 < j < N$):
$(D_N)_{jj} = \frac{-x_j}{2(1 - x_j^2)}$. -/
theorem chebyshevDiffMatrix_diag_interior {N : ℕ} (hN : 1 ≤ N) {j : Fin (N + 1)}
    (hj0 : 0 < (j : ℕ)) (hjN : (j : ℕ) < N) :
    chebyshevDiffMatrix N j j =
      -chebyshevGaussLobattoNodes N j / (2 * (1 - chebyshevGaussLobattoNodes N j ^ 2)) := by
  rw [chebyshevDiffMatrix_diag_eq_nodalPoly_ratio hN j,
    second_derivative_chebyshevNodalPoly N, derivative_chebyshevNodalPoly N]
  set x := chebyshevGaussLobattoNodes N j
  have hdT : (Polynomial.Chebyshev.T ℝ N).derivative.eval x = 0 :=
    eval_derivative_T_interior hN hj0 hjN
  have hT_ne : (Polynomial.Chebyshev.T ℝ N).eval x ≠ 0 := by
    dsimp only [x]
    rw [chebyshevGaussLobattoNodes_eq_chebyshevNodeSecond,
      BarycentricChebyshev.eval_T_chebyshevNodeSecond hN j]
    exact pow_ne_zero _ (by norm_num)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hx1 : x < 1 := Polynomial.Chebyshev.clenshawCurtisNode_zero N ▸
    Polynomial.Chebyshev.strictAnti_clenshawCurtisNode N (show (0 : Fin (N + 1)) < j from hj0)
  have hx2 : -1 < x := by
    rw [← BarycentricChebyshev.chebyshevNodeSecond_last hN,
      ← chebyshevGaussLobattoNodes_eq_chebyshevNodeSecond]
    exact Polynomial.Chebyshev.strictAnti_clenshawCurtisNode N (Fin.lt_def.mpr hjN)
  have h1mx2 : 1 - x ^ 2 ≠ 0 := by nlinarith
  have hode := congrArg (Polynomial.eval x)
    (Polynomial.Chebyshev.one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := ℝ) (N : ℤ))
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_natCast, Int.cast_natCast, hdT, mul_zero, zero_sub] at hode
  have hd2T : (Polynomial.derivative^[2] (Polynomial.Chebyshev.T ℝ N)).eval x =
      -((N : ℝ) ^ 2 * (Polynomial.Chebyshev.T ℝ N).eval x) / (1 - x ^ 2) :=
    eq_div_of_mul_eq h1mx2 (by linarith)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    hdT, mul_zero, zero_add, hd2T]
  field_simp [hNpos.ne', hT_ne, h1mx2]

/-- **Trefethen's explicit top-left corner formula** ($N \ge 1$): $(D_N)_{00} = (2N^2 + 1)/6$. -/
theorem chebyshevDiffMatrix_diag_zero {N : ℕ} (hN : 1 ≤ N) :
    chebyshevDiffMatrix N 0 0 = (2 * (N : ℝ) ^ 2 + 1) / 6 := by
  rw [chebyshevDiffMatrix_diag_eq_nodalPoly_ratio hN 0, second_derivative_chebyshevNodalPoly N,
    derivative_chebyshevNodalPoly N]
  dsimp only [chebyshevGaussLobattoNodes]
  rw [Polynomial.Chebyshev.clenshawCurtisNode_zero]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdT1 : (Polynomial.Chebyshev.T ℝ N).derivative.eval 1 = (N : ℝ) ^ 2 := by
    simpa using Polynomial.Chebyshev.derivative_T_eval_one (R := ℝ) (N : ℤ)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.Chebyshev.T_eval_one, hdT1,
    Polynomial.Chebyshev.iterate_derivative_two_T_eval_one_real N]
  field_simp [hNpos.ne']; ring

/-- **Trefethen's explicit bottom-right corner formula** ($N \ge 1$):
$(D_N)_{NN} = -(2 N^2 + 1) / 6$. -/
theorem chebyshevDiffMatrix_diag_last {N : ℕ} (hN : 1 ≤ N) :
    chebyshevDiffMatrix N (Fin.last N) (Fin.last N) = -(2 * (N : ℝ) ^ 2 + 1) / 6 := by
  rw [← (show (0 : Fin (N + 1)).rev = Fin.last N by ext; simp),
    chebyshevDiffMatrix_centrosymmetric hN 0 0, chebyshevDiffMatrix_diag_zero hN]; ring

/-- **Higher-power exactness of $D_N^k$ on polynomials** of degree $\le N$. -/
theorem chebyshevDiffMatrix_pow_exactOnPoly (N k : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ N)
    (i : Fin (N + 1)) :
    ((chebyshevDiffMatrix N ^ k) *ᵥ fun j ↦ p.eval (chebyshevGaussLobattoNodes N j)) i =
      (Polynomial.derivative^[k] p).eval (chebyshevGaussLobattoNodes N i) := by
  have hdeg : p.degree < Fintype.card (Fin (N + 1)) := by
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr (Nat.lt_succ_of_le hp))
  rw [chebyshevDiffMatrix_eq_fornberg,
    NumericalAnalysis.fornbergDiffMatrix_one_pow
      (Polynomial.Chebyshev.injective_clenshawCurtisNode N) k]
  exact NumericalAnalysis.fornbergDiffMatrix_mulVec_eval
    (Polynomial.Chebyshev.injective_clenshawCurtisNode N) k p hdeg i

/-- **Exactness of $D_N$ on polynomials** of degree $\le N$. -/
theorem chebyshevDiffMatrix_exactOnPoly (N : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ N)
    (i : Fin (N + 1)) :
    (chebyshevDiffMatrix N *ᵥ fun j ↦ p.eval (chebyshevGaussLobattoNodes N j)) i =
      p.derivative.eval (chebyshevGaussLobattoNodes N i) := by
  simpa only [pow_one, Function.iterate_one] using chebyshevDiffMatrix_pow_exactOnPoly N 1 hp i

/-- **Nilpotency of $D_N$**: $D_N^{N + 1} = 0$ for every $N \in \mathbb{N}$. -/
theorem chebyshevDiffMatrix_pow_eq_zero (N : ℕ) : chebyshevDiffMatrix N ^ (N + 1) = 0 := by
  rw [chebyshevDiffMatrix_eq_fornberg,
    NumericalAnalysis.fornbergDiffMatrix_one_pow
      (Polynomial.Chebyshev.injective_clenshawCurtisNode N) (N + 1)]
  exact NumericalAnalysis.fornbergDiffMatrix_eq_zero_of_card_le
    (Polynomial.Chebyshev.injective_clenshawCurtisNode N) (by simp)

/-- The Chebyshev differentiation matrix $D_N$ is nilpotent for every $N \in \mathbb{N}$. -/
theorem isNilpotent_chebyshevDiffMatrix (N : ℕ) : IsNilpotent (chebyshevDiffMatrix N) :=
  ⟨N + 1, chebyshevDiffMatrix_pow_eq_zero N⟩

/-! ### Section 3: Non-Vacuity and Sharpness Witnesses ($N = 2$) -/

/-- Explicit $N = 2$ Chebyshev pseudospectral differentiation matrix $D_2$. -/
theorem chebyshevDiffMatrix_two_eq :
    chebyshevDiffMatrix 2 = Matrix.of fun i j : Fin 3 ↦
      match i.1, j.1 with
      | 0, 0 => (3 / 2 : ℝ)
      | 0, 1 => -2
      | 0, 2 => 1 / 2
      | 1, 0 => 1 / 2
      | 1, 1 => 0
      | 1, 2 => -1 / 2
      | 2, 0 => -1 / 2
      | 2, 1 => 2
      | 2, 2 => -3 / 2
      | _, _ => 0 := by
  have hx0 : chebyshevGaussLobattoNodes 2 0 = 1 := Polynomial.Chebyshev.clenshawCurtisNode_zero 2
  have hx1 : chebyshevGaussLobattoNodes 2 1 = 0 := by
    simp [Polynomial.Chebyshev.clenshawCurtisNode_eq_cos, Real.cos_pi_div_two]
  have hx2 : chebyshevGaussLobattoNodes 2 2 = -1 := by
    rw [chebyshevGaussLobattoNodes_eq_chebyshevNodeSecond]
    exact BarycentricChebyshev.chebyshevNodeSecond_last (n := 2) (by decide)
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp only
  · change chebyshevDiffMatrix 2 0 0 = 3 / 2
    rw [chebyshevDiffMatrix_diag_zero (by omega)]; norm_num
  · change chebyshevDiffMatrix 2 0 1 = -2
    rw [chebyshevDiffMatrix_offDiag (by omega) (by decide), hx0, hx1]
    simp [chebyshevEndpointScale_def]
  · change chebyshevDiffMatrix 2 0 2 = 1 / 2
    rw [chebyshevDiffMatrix_offDiag (by omega) (by decide), hx0, hx2]
    simp [chebyshevEndpointScale_def]; norm_num
  · change chebyshevDiffMatrix 2 1 0 = 1 / 2
    rw [chebyshevDiffMatrix_offDiag (by omega) (by decide), hx1, hx0]
    simp [chebyshevEndpointScale_def]
  · change chebyshevDiffMatrix 2 1 1 = 0
    rw [chebyshevDiffMatrix_diag_interior (by omega) (by decide) (by decide), hx1]; norm_num
  · change chebyshevDiffMatrix 2 1 2 = -1 / 2
    rw [chebyshevDiffMatrix_offDiag (by omega) (by decide), hx1, hx2]
    simp [chebyshevEndpointScale_def]; norm_num
  · change chebyshevDiffMatrix 2 2 0 = -1 / 2
    rw [chebyshevDiffMatrix_offDiag (by omega) (by decide), hx2, hx0]
    simp [chebyshevEndpointScale_def]; norm_num
  · change chebyshevDiffMatrix 2 2 1 = 2
    rw [chebyshevDiffMatrix_offDiag (by omega) (by decide), hx2, hx1]
    simp [chebyshevEndpointScale_def]; norm_num
  · change chebyshevDiffMatrix 2 (Fin.last 2) (Fin.last 2) = -3 / 2
    rw [chebyshevDiffMatrix_diag_last (by omega)]; norm_num

/-- Exact differentiation of $p(X) = X^2$ by $D_2$: $(D_2 (x_j^2)_j)_i = 2 x_i$. -/
theorem chebyshevDiffMatrix_two_exactOnSq (i : Fin 3) :
    (chebyshevDiffMatrix 2 *ᵥ fun j ↦ (chebyshevGaussLobattoNodes 2 j) ^ 2) i =
      2 * chebyshevGaussLobattoNodes 2 i := by
  have h := chebyshevDiffMatrix_exactOnPoly 2 (p := Polynomial.X ^ 2) (by simp) i
  simpa [Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_natCast] using h

/-- **Sharp nilpotency witness at $N = 2$**: $D_2^3 = 0$ whereas $D_2^2 \ne 0$. -/
theorem chebyshevDiffMatrix_two_sharp_nilpotent :
    chebyshevDiffMatrix 2 ^ 3 = 0 ∧ chebyshevDiffMatrix 2 ^ 2 ≠ 0 := by
  refine ⟨chebyshevDiffMatrix_pow_eq_zero 2, fun hsq ↦ ?_⟩
  have h2 := chebyshevDiffMatrix_pow_exactOnPoly 2 2 (p := Polynomial.X ^ 2) (by simp) 0
  rw [hsq, Matrix.zero_mulVec, Pi.zero_apply] at h2
  simp [Function.iterate_succ, Polynomial.derivative_pow, Polynomial.derivative_X] at h2

end NumericalAnalysis.TensorRichardsonSpectral

end
