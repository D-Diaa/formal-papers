module

public import PaperLib.NumericalAnalysis.Spectral.ChebyshevSpectral.MonicChebyshev
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Chebyshev--Gauss--Lobatto Collocation for Higher-Order Boundary Value Problems

Develops the Chebyshev--Gauss--Lobatto collocation grid, affine interval transplantation, monic
Chebyshev spectral trial expansions, collocation differentiation matrices, and consistency,
polynomial exactness, and rescaling equivalence theorems for two-point linear and nonlinear
higher-order ordinary boundary value problems. All results are proved under standard Lean axioms.

1. **Chebyshev--Gauss--Lobatto nodes and affine interval transplantation**:
   the closed-interval Chebyshev--Gauss--Lobatto nodes `chebyshevLobattoNode N j = cos (π j / N)`,
   identification with `Polynomial.Chebyshev.node`, endpoint values at `j = 0` and `j = N`,
   interval containment in `[-1, 1]` and `(-1, 1)`, strict antitonicity, and injectivity;
   affine transplantation maps `affineToUnit` and `unitToAffine` between `[a, b]` and `[-1, 1]`,
   mutual inverse identities, interval preservation, and the `m`-th iterated chain rule
   `iteratedDeriv_comp_unitToAffine`.
2. **Monic Chebyshev spectral expansions and collocation differentiation matrices**:
   degree-`N` trial polynomials `monicChebyshevApprox N A`, pointwise evaluation, membership in
   `Polynomial.degreeLE ℝ N`, `C^m` smoothness, termwise and double-sum `m`-th iterated derivative
   formulas, the `(N + 1) × (N + 1)` differentiation matrices `monicChebyshevDiffMatrix N m` and
   evaluation matrix `monicChebyshevEvalMatrix N`, nodal derivative reproduction
   (`monicChebyshevDiffMatrix_mulVec`), and injectivity of `monicChebyshevEvalMatrix N` on
   `Fin (N + 1) → ℝ`.
3. **Two-point higher-order boundary value problems and spectral collocation**:
   Hermite-type classical solution predicates `LinearHBVP.IsSolution` and
   `NonlinearHBVP.IsSolution` on `[leftEnd, rightEnd]`, canonical-interval `[-1, 1]` full and
   boundary-replaced collocation systems (`CollocationODE`, `CollocationBC`, `CollocationSolves`,
   `BoundaryReplacedColloc`), collocation consistency
   (`LinearHBVP.collocationSolves_of_isSolution`, `NonlinearHBVP.collocationSolves_of_isSolution`),
   polynomial exactness (`LinearHBVP.isSolution_of_collocationSolves_of_poly`), and exact affine
   rescaling equivalence (`LinearHBVP.rescaleToUnit`, `LinearHBVP.isSolution_rescaleToUnit_iff`).
4. **Sharpness results**:
   endpoint indexing sharpness at `N = 0` (`chebyshevLobattoNode_zero_last_ne_neg_one`) and
   degree-bound sharpness (`collocationSolves_not_isSolution_of_degree_gt`).

## Main definitions

* Chebyshev--Gauss--Lobatto grid and affine interval transplantation:
  `PaperLib.SpectralChebyshev.chebyshevLobattoNode`,
  `PaperLib.SpectralChebyshev.affineToUnit`,
  `PaperLib.SpectralChebyshev.unitToAffine`.
* Monic Chebyshev trial expansions and differentiation matrices:
  `PaperLib.SpectralChebyshev.monicChebyshevApprox`,
  `PaperLib.SpectralChebyshev.monicChebyshevDiffMatrix`,
  `PaperLib.SpectralChebyshev.monicChebyshevEvalMatrix`.
* Two-point higher-order boundary value problems and collocation systems:
  `PaperLib.SpectralChebyshev.LinearHBVP`,
  `PaperLib.SpectralChebyshev.LinearHBVP.IsSolution`,
  `PaperLib.SpectralChebyshev.NonlinearHBVP`,
  `PaperLib.SpectralChebyshev.NonlinearHBVP.IsSolution`,
  `PaperLib.SpectralChebyshev.LinearHBVP.CollocationODE`,
  `PaperLib.SpectralChebyshev.LinearHBVP.CollocationBC`,
  `PaperLib.SpectralChebyshev.LinearHBVP.CollocationSolves`,
  `PaperLib.SpectralChebyshev.LinearHBVP.BoundaryReplacedColloc`,
  `PaperLib.SpectralChebyshev.NonlinearHBVP.CollocationODE`,
  `PaperLib.SpectralChebyshev.NonlinearHBVP.CollocationBC`,
  `PaperLib.SpectralChebyshev.NonlinearHBVP.CollocationSolves`,
  `PaperLib.SpectralChebyshev.LinearHBVP.rescaleToUnit`.

## Main results

* Chebyshev--Gauss--Lobatto nodes and affine transplantation:
  `PaperLib.SpectralChebyshev.chebyshevLobattoNode_def`,
  `PaperLib.SpectralChebyshev.chebyshevLobattoNode_eq_node`,
  `PaperLib.SpectralChebyshev.chebyshevLobattoNode_zero`,
  `PaperLib.SpectralChebyshev.chebyshevLobattoNode_last`,
  `PaperLib.SpectralChebyshev.chebyshevLobattoNode_mem_Icc`,
  `PaperLib.SpectralChebyshev.chebyshevLobattoNode_mem_Ioo`,
  `PaperLib.SpectralChebyshev.strictAnti_chebyshevLobattoNode`,
  `PaperLib.SpectralChebyshev.injective_chebyshevLobattoNode`,
  `PaperLib.SpectralChebyshev.affineToUnit_def`,
  `PaperLib.SpectralChebyshev.unitToAffine_def`,
  `PaperLib.SpectralChebyshev.affineToUnit_unitToAffine`,
  `PaperLib.SpectralChebyshev.unitToAffine_affineToUnit`,
  `PaperLib.SpectralChebyshev.unitToAffine_neg_one`,
  `PaperLib.SpectralChebyshev.unitToAffine_one`,
  `PaperLib.SpectralChebyshev.affineToUnit_left`,
  `PaperLib.SpectralChebyshev.affineToUnit_right`,
  `PaperLib.SpectralChebyshev.unitToAffine_mem_Icc`,
  `PaperLib.SpectralChebyshev.affineToUnit_mem_Icc`,
  `PaperLib.SpectralChebyshev.iteratedDeriv_comp_unitToAffine`.
* Monic Chebyshev trial expansions and differentiation matrices:
  `PaperLib.SpectralChebyshev.monicChebyshevApprox_def`,
  `PaperLib.SpectralChebyshev.eval_monicChebyshevApprox`,
  `PaperLib.SpectralChebyshev.monicChebyshevApprox_mem_degreeLE`,
  `PaperLib.SpectralChebyshev.contDiff_eval_monicChebyshevApprox`,
  `PaperLib.SpectralChebyshev.iteratedDeriv_eval_monicChebyshevApprox`,
  `PaperLib.SpectralChebyshev.iteratedDeriv_eval_monicChebyshevApprox_eq_sum_eval`,
  `PaperLib.SpectralChebyshev.iteratedDeriv_eval_monicChebyshevApprox_eq_double_sum`,
  `PaperLib.SpectralChebyshev.monicChebyshevDiffMatrix_def`,
  `PaperLib.SpectralChebyshev.monicChebyshevDiffMatrix_apply`,
  `PaperLib.SpectralChebyshev.monicChebyshevEvalMatrix_def`,
  `PaperLib.SpectralChebyshev.monicChebyshevEvalMatrix_apply`,
  `PaperLib.SpectralChebyshev.monicChebyshevDiffMatrix_mulVec`,
  `PaperLib.SpectralChebyshev.monicChebyshevEvalMatrix_mulVec`,
  `PaperLib.SpectralChebyshev.monicChebyshevEvalMatrix_mulVec_injective`,
  `PaperLib.SpectralChebyshev.monicChebyshevEvalMatrix_mulVec_eq_zero_iff`.
* Higher-order boundary value problems, collocation theorems, and sharpness:
  `PaperLib.SpectralChebyshev.LinearHBVP.isSolution_def`,
  `PaperLib.SpectralChebyshev.NonlinearHBVP.isSolution_def`,
  `PaperLib.SpectralChebyshev.LinearHBVP.collocationSolves_of_isSolution`,
  `PaperLib.SpectralChebyshev.LinearHBVP.boundaryReplacedColloc_of_collocationSolves`,
  `PaperLib.SpectralChebyshev.LinearHBVP.boundaryReplacedColloc_of_isSolution`,
  `PaperLib.SpectralChebyshev.LinearHBVP.isSolution_of_collocationSolves_of_poly`,
  `PaperLib.SpectralChebyshev.LinearHBVP.isSolution_rescaleToUnit_iff`,
  `PaperLib.SpectralChebyshev.LinearHBVP.isSolution_comp_affineToUnit_of_collocationSolves_of_poly`,
  `PaperLib.SpectralChebyshev.NonlinearHBVP.collocationSolves_of_isSolution`,
  `PaperLib.SpectralChebyshev.chebyshevLobattoNode_zero_last_ne_neg_one`,
  `PaperLib.SpectralChebyshev.collocationSolves_not_isSolution_of_degree_gt`.

## References

* L. N. Trefethen, *Spectral Methods in MATLAB*, Society for Industrial and Applied Mathematics
  (SIAM), Philadelphia, PA, 2000, doi:10.1137/1.9780898719598.
* B. Fornberg, *A Practical Guide to Pseudospectral Methods*, Cambridge University Press, 1996,
  doi:10.1017/cbo9780511626357.
* J. Shen, T. Tang, and L.-L. Wang, *Spectral Methods: Algorithms, Analysis and Applications*,
  Springer Series in Computational Mathematics 41, Springer, Berlin, 2011,
  doi:10.1007/978-3-540-71041-7.
-/

public section

noncomputable section

open scoped Matrix Polynomial

namespace PaperLib.SpectralChebyshev

/-! ### Section 1: Chebyshev--Gauss--Lobatto Nodes and Affine Transplantation -/

section NodesAndAffine

/-- The `j`-th Chebyshev--Gauss--Lobatto collocation node on `[-1, 1]` of order `N`:
`chebyshevLobattoNode N j = cos (π * j / N)`, equal to Mathlib's `Polynomial.Chebyshev.node N j`
(see `chebyshevLobattoNode_eq_node`). -/
def chebyshevLobattoNode (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  Real.cos (Real.pi * (j : ℝ) / (N : ℝ))

/-- Definitional unfolding of `chebyshevLobattoNode`. -/
theorem chebyshevLobattoNode_def (N : ℕ) (j : Fin (N + 1)) :
    chebyshevLobattoNode N j = Real.cos (Real.pi * (j : ℝ) / (N : ℝ)) :=
  by rfl

/-- Identification of `chebyshevLobattoNode N j` with `Polynomial.Chebyshev.node N j`. -/
theorem chebyshevLobattoNode_eq_node (N : ℕ) (j : Fin (N + 1)) :
    chebyshevLobattoNode N j = Polynomial.Chebyshev.node N j := by
  rw [chebyshevLobattoNode_def, Polynomial.Chebyshev.node, mul_comm Real.pi (j : ℝ)]

/-- The initial Chebyshev--Gauss--Lobatto node `j = 0` equals `1`. -/
@[simp, grind =]
theorem chebyshevLobattoNode_zero (N : ℕ) :
    chebyshevLobattoNode N 0 = 1 := by
  simp [chebyshevLobattoNode_def]

/-- For `N ≥ 1`, the final Chebyshev--Gauss--Lobatto node `j = N` equals `-1`. -/
@[simp, grind =]
theorem chebyshevLobattoNode_last {N : ℕ} (hN : 1 ≤ N) :
    chebyshevLobattoNode N ⟨N, Nat.lt_succ_self N⟩ = -1 := by
  rw [chebyshevLobattoNode_eq_node]
  exact Polynomial.Chebyshev.node_eq_neg_one (by omega)

/-- Every Chebyshev--Gauss--Lobatto node lies in `[-1, 1]`. -/
theorem chebyshevLobattoNode_mem_Icc (N : ℕ) (j : Fin (N + 1)) :
    chebyshevLobattoNode N j ∈ Set.Icc (-1 : ℝ) 1 :=
  chebyshevLobattoNode_eq_node N j ▸ Polynomial.Chebyshev.node_mem_Icc

/-- The Chebyshev--Gauss--Lobatto nodes `j ↦ chebyshevLobattoNode N j` are strictly decreasing on
`Fin (N + 1)`. -/
theorem strictAnti_chebyshevLobattoNode (N : ℕ) :
    StrictAnti (chebyshevLobattoNode N) := by
  intro i j hij
  rw [chebyshevLobattoNode_eq_node, chebyshevLobattoNode_eq_node]
  exact Polynomial.Chebyshev.node_lt (Nat.lt_succ_iff.mp j.isLt) hij

/-- The Chebyshev--Gauss--Lobatto nodes `j ↦ chebyshevLobattoNode N j` are pairwise distinct on
`Fin (N + 1)`. -/
theorem injective_chebyshevLobattoNode (N : ℕ) :
    Function.Injective (chebyshevLobattoNode N) :=
  (strictAnti_chebyshevLobattoNode N).injective

/-- For `N ≥ 1`, every interior Chebyshev--Gauss--Lobatto node (`0 < j.val < N`) lies in the
open interval `(-1, 1)`. -/
theorem chebyshevLobattoNode_mem_Ioo {N : ℕ} (hN : 1 ≤ N) {j : Fin (N + 1)}
    (hj0 : 0 < j.val) (hjN : j.val < N) :
    chebyshevLobattoNode N j ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hlt1 : chebyshevLobattoNode N ⟨N, Nat.lt_succ_self N⟩ < chebyshevLobattoNode N j :=
    strictAnti_chebyshevLobattoNode N (Fin.mk_lt_mk.mpr hjN)
  have hlt2 : chebyshevLobattoNode N j < chebyshevLobattoNode N 0 :=
    strictAnti_chebyshevLobattoNode N (Fin.mk_lt_mk.mpr hj0)
  rw [chebyshevLobattoNode_last hN] at hlt1
  rw [chebyshevLobattoNode_zero] at hlt2
  exact ⟨hlt1, hlt2⟩

/-- Affine map sending `[a, b]` to `[-1, 1]`:
`affineToUnit a b x = (2 * x - (a + b)) / (b - a)`. -/
def affineToUnit (a b x : ℝ) : ℝ :=
  (2 * x - (a + b)) / (b - a)

/-- Definitional unfolding of `affineToUnit`. -/
theorem affineToUnit_def (a b x : ℝ) :
    affineToUnit a b x = (2 * x - (a + b)) / (b - a) :=
  by rfl

/-- Affine map sending `[-1, 1]` to `[a, b]`:
`unitToAffine a b z = ((b - a) * z + (a + b)) / 2`. -/
def unitToAffine (a b z : ℝ) : ℝ :=
  ((b - a) * z + (a + b)) / 2

/-- Definitional unfolding of `unitToAffine`. -/
theorem unitToAffine_def (a b z : ℝ) :
    unitToAffine a b z = ((b - a) * z + (a + b)) / 2 :=
  by rfl

/-- For `a ≠ b`, `affineToUnit a b` is a left inverse to `unitToAffine a b`. -/
@[simp]
theorem affineToUnit_unitToAffine {a b : ℝ} (hab : a ≠ b) (z : ℝ) :
    affineToUnit a b (unitToAffine a b z) = z := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [affineToUnit_def, unitToAffine_def]
  field_simp [hba]
  ring

/-- For `a ≠ b`, `unitToAffine a b` is a left inverse to `affineToUnit a b`. -/
@[simp]
theorem unitToAffine_affineToUnit {a b : ℝ} (hab : a ≠ b) (x : ℝ) :
    unitToAffine a b (affineToUnit a b x) = x := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [unitToAffine_def, affineToUnit_def]
  field_simp [hba]
  ring

/-- `unitToAffine a b (-1) = a`. -/
@[simp, grind =]
theorem unitToAffine_neg_one (a b : ℝ) :
    unitToAffine a b (-1) = a := by
  rw [unitToAffine_def]
  ring

/-- `unitToAffine a b 1 = b`. -/
@[simp, grind =]
theorem unitToAffine_one (a b : ℝ) :
    unitToAffine a b 1 = b := by
  rw [unitToAffine_def]
  ring

/-- For `a ≠ b`, `affineToUnit a b a = -1`. -/
@[simp]
theorem affineToUnit_left {a b : ℝ} (hab : a ≠ b) :
    affineToUnit a b a = -1 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [affineToUnit_def]
  field_simp [hba]
  ring

/-- For `a ≠ b`, `affineToUnit a b b = 1`. -/
@[simp]
theorem affineToUnit_right {a b : ℝ} (hab : a ≠ b) :
    affineToUnit a b b = 1 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [affineToUnit_def]
  field_simp [hba]
  ring

/-- For `a ≤ b` and `z ∈ [-1, 1]`, `unitToAffine a b z ∈ [a, b]`. -/
theorem unitToAffine_mem_Icc {a b z : ℝ} (hab : a ≤ b) (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    unitToAffine a b z ∈ Set.Icc a b := by
  rw [unitToAffine_def, Set.mem_Icc]
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  constructor <;> nlinarith [hz.1, hz.2]

/-- For `a < b` and `x ∈ [a, b]`, `affineToUnit a b x ∈ [-1, 1]`. -/
theorem affineToUnit_mem_Icc {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    affineToUnit a b x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [affineToUnit_def, Set.mem_Icc]
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [le_div_iff₀ hba, div_le_iff₀ hba]
  constructor <;> linarith [hx.1, hx.2]

/-- Iterated chain rule under affine transplantation from `[-1, 1]` to `[a, b]`:
`iteratedDeriv m (fun t ↦ y (unitToAffine a b t)) z =
((b - a) / 2) ^ m * iteratedDeriv m y (unitToAffine a b z)`. -/
theorem iteratedDeriv_comp_unitToAffine {a b : ℝ} (_hab : a < b) (m : ℕ) {y : ℝ → ℝ}
    (hy : ContDiff ℝ m y) (z : ℝ) :
    iteratedDeriv m (fun t ↦ y (unitToAffine a b t)) z =
      ((b - a) / 2) ^ m * iteratedDeriv m y (unitToAffine a b z) := by
  have hfun : (fun t ↦ y (unitToAffine a b t)) =
      fun t ↦ (fun w ↦ y (w + (a + b) / 2)) (((b - a) / 2) * t) := by
    ext t
    rw [unitToAffine_def]
    ring_nf
  have hg : ContDiff ℝ m (fun w ↦ y (w + (a + b) / 2)) :=
    hy.comp (contDiff_id.add contDiff_const)
  rw [hfun, iteratedDeriv_comp_const_mul hg ((b - a) / 2), iteratedDeriv_comp_add_const]
  simp only [unitToAffine_def]
  ring_nf

end NodesAndAffine

/-! ### Section 2: Monic Chebyshev Spectral Expansion and Differentiation Matrices -/

section ExpansionAndDiffMatrices

/-- Degree-`N` monic Chebyshev spectral trial polynomial
`∑ i : Fin (N + 1), Polynomial.C (A i) * Polynomial.Chebyshev.monicChebyshevT ℝ i`. -/
def monicChebyshevApprox (N : ℕ) (A : Fin (N + 1) → ℝ) : ℝ[X] :=
  ∑ i : Fin (N + 1), Polynomial.C (A i) * Polynomial.Chebyshev.monicChebyshevT ℝ i

/-- Definitional unfolding of `monicChebyshevApprox`. -/
theorem monicChebyshevApprox_def (N : ℕ) (A : Fin (N + 1) → ℝ) :
    monicChebyshevApprox N A =
      ∑ i : Fin (N + 1), Polynomial.C (A i) * Polynomial.Chebyshev.monicChebyshevT ℝ i :=
  by rfl

/-- Pointwise evaluation of `monicChebyshevApprox N A`. -/
@[simp, grind =]
theorem eval_monicChebyshevApprox (N : ℕ) (A : Fin (N + 1) → ℝ) (x : ℝ) :
    (monicChebyshevApprox N A).eval x =
      ∑ i : Fin (N + 1), A i * (Polynomial.Chebyshev.monicChebyshevT ℝ i).eval x := by
  rw [monicChebyshevApprox_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C]

/-- Every trial polynomial `monicChebyshevApprox N A` belongs to `Polynomial.degreeLE ℝ N`. -/
theorem monicChebyshevApprox_mem_degreeLE (N : ℕ) (A : Fin (N + 1) → ℝ) :
    monicChebyshevApprox N A ∈ Polynomial.degreeLE ℝ N := by
  rw [monicChebyshevApprox_def]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [← Polynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ (A i)
    (PaperLib.Polynomial.Chebyshev.monicChebyshevT_mem_degreeLE_of_le ℝ
      (Nat.lt_succ_iff.mp i.isLt))

/-- Every real trial polynomial function `x ↦ (monicChebyshevApprox N A).eval x` is `C^m` for
every smoothness order `m : WithTop ℕ∞`. -/
@[fun_prop]
theorem contDiff_eval_monicChebyshevApprox (N : ℕ) (A : Fin (N + 1) → ℝ)
    (m : WithTop ℕ∞) :
    ContDiff ℝ m (fun x : ℝ ↦ (monicChebyshevApprox N A).eval x) := by
  simpa using (monicChebyshevApprox N A).contDiff_aeval (𝕜 := ℝ) m

/-- Termwise `m`-th analytic derivative of `x ↦ (monicChebyshevApprox N A).eval x`. -/
theorem iteratedDeriv_eval_monicChebyshevApprox (N m : ℕ) (A : Fin (N + 1) → ℝ) (x : ℝ) :
    iteratedDeriv m (fun t : ℝ ↦ (monicChebyshevApprox N A).eval t) x =
      ∑ i : Fin (N + 1),
        A i *
          iteratedDeriv m (fun t : ℝ ↦ (Polynomial.Chebyshev.monicChebyshevT ℝ i).eval t) x := by
  rw [congrFun ((monicChebyshevApprox N A).iteratedDeriv m) x, monicChebyshevApprox_def,
    Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    congrFun ((Polynomial.Chebyshev.monicChebyshevT ℝ i).iteratedDeriv m) x]

/-- Formal-derivative sum expression for the `m`-th analytic derivative of
`x ↦ (monicChebyshevApprox N A).eval x`. -/
theorem iteratedDeriv_eval_monicChebyshevApprox_eq_sum_eval (N m : ℕ) (A : Fin (N + 1) → ℝ)
    (x : ℝ) :
    iteratedDeriv m (fun t : ℝ ↦ (monicChebyshevApprox N A).eval t) x =
      ∑ i : Fin (N + 1),
        A i * (Polynomial.derivative^[m] (Polynomial.Chebyshev.monicChebyshevT ℝ i)).eval x := by
  rw [iteratedDeriv_eval_monicChebyshevApprox]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [congrFun ((Polynomial.Chebyshev.monicChebyshevT ℝ i).iteratedDeriv m) x]

/-- Double-sum power-series expansion of the `m`-th analytic derivative (`m ≥ 1`) of
`x ↦ (monicChebyshevApprox N A).eval x`. -/
theorem iteratedDeriv_eval_monicChebyshevApprox_eq_double_sum (N : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (A : Fin (N + 1) → ℝ) (x : ℝ) :
    iteratedDeriv m (fun t : ℝ ↦ (monicChebyshevApprox N A).eval t) x =
      ∑ i : Fin (N + 1),
        A i * ∑ k ∈ Finset.range (((i : ℕ) + 2 - m) / 2),
          PaperLib.Polynomial.Chebyshev.monicChebyshevPowerCoeff ℝ i k *
            (∏ l ∈ Finset.range m, (((i : ℕ) : ℝ) - 2 * (k : ℝ) - (l : ℝ))) *
            x ^ ((i : ℕ) - 2 * k - m) := by
  rw [iteratedDeriv_eval_monicChebyshevApprox]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hi1
  · have hzero : (fun t : ℝ ↦ (Polynomial.Chebyshev.monicChebyshevT ℝ i).eval t) =
        fun _ : ℝ ↦ (1 : ℝ) := by
      ext t
      simp [hi0]
    rw [hzero, iteratedDeriv_const, ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), hi0]
    simp
  · rw [PaperLib.Polynomial.Chebyshev.iteratedDeriv_eval_monicChebyshevT_eq_sum hi1 hm x]

/-- The `(N + 1) × (N + 1)` monic Chebyshev collocation differentiation matrix of order `m` at the
Chebyshev--Gauss--Lobatto nodes:
`(monicChebyshevDiffMatrix N m) j i = (derivative^[m] (monicChebyshevT ℝ i)).eval (z_j)`. -/
def monicChebyshevDiffMatrix (N m : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun (j i : Fin (N + 1)) ↦
    (Polynomial.derivative^[m] (Polynomial.Chebyshev.monicChebyshevT ℝ i)).eval
      (chebyshevLobattoNode N j)

/-- Definitional unfolding of `monicChebyshevDiffMatrix`. -/
theorem monicChebyshevDiffMatrix_def (N m : ℕ) :
    monicChebyshevDiffMatrix N m =
      Matrix.of fun (j i : Fin (N + 1)) ↦
        (Polynomial.derivative^[m] (Polynomial.Chebyshev.monicChebyshevT ℝ i)).eval
          (chebyshevLobattoNode N j) :=
  by rfl

/-- Entrywise evaluation of `monicChebyshevDiffMatrix`. -/
@[simp, grind =]
theorem monicChebyshevDiffMatrix_apply (N m : ℕ) (j i : Fin (N + 1)) :
    monicChebyshevDiffMatrix N m j i =
      (Polynomial.derivative^[m] (Polynomial.Chebyshev.monicChebyshevT ℝ i)).eval
        (chebyshevLobattoNode N j) :=
  by rfl

/-- The `(N + 1) × (N + 1)` monic Chebyshev collocation evaluation matrix
`monicChebyshevDiffMatrix N 0`. -/
def monicChebyshevEvalMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  monicChebyshevDiffMatrix N 0

/-- Definitional unfolding of `monicChebyshevEvalMatrix`. -/
theorem monicChebyshevEvalMatrix_def (N : ℕ) :
    monicChebyshevEvalMatrix N = monicChebyshevDiffMatrix N 0 :=
  by rfl

/-- Entrywise evaluation of `monicChebyshevEvalMatrix`. -/
@[simp, grind =]
theorem monicChebyshevEvalMatrix_apply (N : ℕ) (j i : Fin (N + 1)) :
    monicChebyshevEvalMatrix N j i =
      (Polynomial.Chebyshev.monicChebyshevT ℝ i).eval (chebyshevLobattoNode N j) :=
  by rfl

/-- Nodal derivative reproduction: multiplying `monicChebyshevDiffMatrix N m` by the spectral
coefficient vector `A` yields the `m`-th derivative of `monicChebyshevApprox N A` at the
Chebyshev--Gauss--Lobatto nodes. -/
theorem monicChebyshevDiffMatrix_mulVec (N m : ℕ) (A : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    (monicChebyshevDiffMatrix N m *ᵥ A) j =
      iteratedDeriv m (fun x : ℝ ↦ (monicChebyshevApprox N A).eval x)
        (chebyshevLobattoNode N j) := by
  rw [Matrix.mulVec, dotProduct, iteratedDeriv_eval_monicChebyshevApprox_eq_sum_eval]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [monicChebyshevDiffMatrix_apply, mul_comm]

/-- Nodal value reproduction for `monicChebyshevEvalMatrix`:
`(monicChebyshevEvalMatrix N *ᵥ A) j =
(monicChebyshevApprox N A).eval (chebyshevLobattoNode N j)`. -/
theorem monicChebyshevEvalMatrix_mulVec (N : ℕ) (A : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    (monicChebyshevEvalMatrix N *ᵥ A) j =
      (monicChebyshevApprox N A).eval (chebyshevLobattoNode N j) := by
  simpa [monicChebyshevEvalMatrix_def] using monicChebyshevDiffMatrix_mulVec N 0 A j

/-- Injectivity of `A ↦ monicChebyshevEvalMatrix N *ᵥ A` on `Fin (N + 1) → ℝ`. -/
theorem monicChebyshevEvalMatrix_mulVec_injective (N : ℕ) :
    Function.Injective (monicChebyshevEvalMatrix N).mulVec := by
  intro A B hAB
  have hsub : monicChebyshevEvalMatrix N *ᵥ (A - B) = 0 := by
    rw [Matrix.mulVec_sub, hAB, sub_self]
  have hroots : ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))),
      (monicChebyshevApprox N (A - B)).eval (chebyshevLobattoNode N j) = 0 := by
    intro j _
    rw [← monicChebyshevEvalMatrix_mulVec N (A - B) j, hsub, Pi.zero_apply]
  have hdeg : (monicChebyshevApprox N (A - B)).degree <
      ((Finset.univ : Finset (Fin (N + 1))).card : WithBot ℕ) := by
    rw [Finset.card_fin]
    exact lt_of_le_of_lt
      (Polynomial.mem_degreeLE.mp (monicChebyshevApprox_mem_degreeLE N (A - B)))
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self N))
  have hpoly : monicChebyshevApprox N (A - B) = 0 :=
    Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ
      (injective_chebyshevLobattoNode N).injOn hdeg hroots
  have hli : LinearIndependent ℝ
      (fun i : Fin (N + 1) ↦ Polynomial.Chebyshev.monicChebyshevT ℝ i) :=
    (PaperLib.Polynomial.Chebyshev.linearIndependent_monicChebyshevT ℝ).comp
      (Fin.val : Fin (N + 1) → ℕ) Fin.val_injective
  have hsum : ∑ i : Fin (N + 1),
      (A - B) i • Polynomial.Chebyshev.monicChebyshevT ℝ i = 0 := by
    simpa [monicChebyshevApprox_def, Polynomial.smul_eq_C_mul] using hpoly
  have hzero := linearIndependent_iff'.mp hli Finset.univ (A - B) hsum
  ext i
  exact sub_eq_zero.mp (hzero i (Finset.mem_univ i))

/-- Kernel characterization of `monicChebyshevEvalMatrix N`:
`monicChebyshevEvalMatrix N *ᵥ A = 0 ↔ A = 0`. -/
@[simp]
theorem monicChebyshevEvalMatrix_mulVec_eq_zero_iff (N : ℕ) (A : Fin (N + 1) → ℝ) :
    monicChebyshevEvalMatrix N *ᵥ A = 0 ↔ A = 0 := by
  simpa only [Matrix.mulVec_zero] using
    (monicChebyshevEvalMatrix_mulVec_injective N).eq_iff (b := 0)

end ExpansionAndDiffMatrices

/-! ### Section 3: Two-Point Higher-Order Boundary Value Problems and Collocation -/

section BoundaryValueProblems

/-- A two-point linear ordinary differential boundary value problem of order `order = leftOrder +
rightOrder` on `[leftEnd, rightEnd]` with Hermite-type boundary conditions prescribing consecutive
derivatives at both endpoints. -/
@[ext]
structure LinearHBVP where
  /-- Differential order of the boundary value problem. -/
  order : ℕ
  /-- Number of boundary conditions imposed at the left endpoint `leftEnd`. -/
  leftOrder : ℕ
  /-- Number of boundary conditions imposed at the right endpoint `rightEnd`. -/
  rightOrder : ℕ
  /-- Partition of total boundary conditions into left and right orders. -/
  order_eq : leftOrder + rightOrder = order
  /-- Left endpoint of the domain interval. -/
  leftEnd : ℝ
  /-- Right endpoint of the domain interval. -/
  rightEnd : ℝ
  /-- Strict ordering `leftEnd < rightEnd`. -/
  lt_ends : leftEnd < rightEnd
  /-- Coefficient functions `coeffs k x` multiplying `y^{(k)}(x)` for `0 ≤ k ≤ order`. -/
  coeffs : Fin (order + 1) → ℝ → ℝ
  /-- Right-hand side forcing function `rhs x`. -/
  rhs : ℝ → ℝ
  /-- Prescribed left endpoint derivative values `y^{(r)}(leftEnd)` for `0 ≤ r < leftOrder`. -/
  leftBC : Fin leftOrder → ℝ
  /-- Prescribed right endpoint derivative values `y^{(s)}(rightEnd)` for `0 ≤ s < rightOrder`. -/
  rightBC : Fin rightOrder → ℝ

/-- Classical solution predicate for `P : LinearHBVP` on `[P.leftEnd, P.rightEnd]`, requiring
global `ContDiff ℝ P.order` regularity on `ℝ`. -/
def LinearHBVP.IsSolution (P : LinearHBVP) (y : ℝ → ℝ) : Prop :=
  ContDiff ℝ P.order y ∧
    (∀ x ∈ Set.Icc P.leftEnd P.rightEnd,
      (∑ k : Fin (P.order + 1), P.coeffs k x * iteratedDeriv k.val y x) = P.rhs x) ∧
    (∀ r : Fin P.leftOrder, iteratedDeriv r.val y P.leftEnd = P.leftBC r) ∧
    (∀ s : Fin P.rightOrder, iteratedDeriv s.val y P.rightEnd = P.rightBC s)

/-- Definitional unfolding of `LinearHBVP.IsSolution`. -/
theorem LinearHBVP.isSolution_def (P : LinearHBVP) (y : ℝ → ℝ) :
    P.IsSolution y ↔
      ContDiff ℝ P.order y ∧
        (∀ x ∈ Set.Icc P.leftEnd P.rightEnd,
          (∑ k : Fin (P.order + 1), P.coeffs k x * iteratedDeriv k.val y x) = P.rhs x) ∧
        (∀ r : Fin P.leftOrder, iteratedDeriv r.val y P.leftEnd = P.leftBC r) ∧
        (∀ s : Fin P.rightOrder, iteratedDeriv s.val y P.rightEnd = P.rightBC s) :=
  by rfl

/-- A two-point nonlinear ordinary differential boundary value problem of order
`order = leftOrder + rightOrder` on `[leftEnd, rightEnd]` with Hermite-type boundary conditions
prescribing consecutive derivatives at both endpoints. -/
@[ext]
structure NonlinearHBVP where
  /-- Differential order of the boundary value problem. -/
  order : ℕ
  /-- Number of boundary conditions imposed at the left endpoint `leftEnd`. -/
  leftOrder : ℕ
  /-- Number of boundary conditions imposed at the right endpoint `rightEnd`. -/
  rightOrder : ℕ
  /-- Partition of total boundary conditions into left and right orders. -/
  order_eq : leftOrder + rightOrder = order
  /-- Left endpoint of the domain interval. -/
  leftEnd : ℝ
  /-- Right endpoint of the domain interval. -/
  rightEnd : ℝ
  /-- Strict ordering `leftEnd < rightEnd`. -/
  lt_ends : leftEnd < rightEnd
  /-- Nonlinear differential relation `relation x (fun k ↦ y^{(k)}(x)) = 0`. -/
  relation : ℝ → (ℕ → ℝ) → ℝ
  /-- Prescribed left endpoint derivative values `y^{(r)}(leftEnd)` for `0 ≤ r < leftOrder`. -/
  leftBC : Fin leftOrder → ℝ
  /-- Prescribed right endpoint derivative values `y^{(s)}(rightEnd)` for `0 ≤ s < rightOrder`. -/
  rightBC : Fin rightOrder → ℝ

/-- Classical solution predicate for `P : NonlinearHBVP` on `[P.leftEnd, P.rightEnd]`, requiring
global `ContDiff ℝ P.order` regularity on `ℝ`. -/
def NonlinearHBVP.IsSolution (P : NonlinearHBVP) (y : ℝ → ℝ) : Prop :=
  ContDiff ℝ P.order y ∧
    (∀ x ∈ Set.Icc P.leftEnd P.rightEnd,
      P.relation x (fun k ↦ iteratedDeriv k y x) = 0) ∧
    (∀ r : Fin P.leftOrder, iteratedDeriv r.val y P.leftEnd = P.leftBC r) ∧
    (∀ s : Fin P.rightOrder, iteratedDeriv s.val y P.rightEnd = P.rightBC s)

/-- Definitional unfolding of `NonlinearHBVP.IsSolution`. -/
theorem NonlinearHBVP.isSolution_def (P : NonlinearHBVP) (y : ℝ → ℝ) :
    P.IsSolution y ↔
      ContDiff ℝ P.order y ∧
        (∀ x ∈ Set.Icc P.leftEnd P.rightEnd,
          P.relation x (fun k ↦ iteratedDeriv k y x) = 0) ∧
        (∀ r : Fin P.leftOrder, iteratedDeriv r.val y P.leftEnd = P.leftBC r) ∧
        (∀ s : Fin P.rightOrder, iteratedDeriv s.val y P.rightEnd = P.rightBC s) :=
  by rfl

/-- Nodal ODE collocation equations for `P : LinearHBVP` evaluated at all `N + 1`
Chebyshev--Gauss--Lobatto nodes on `[-1, 1]`. Intended for problems on `[-1, 1]`
(`P.leftEnd = -1`, `P.rightEnd = 1`), or after rescaling via `P.rescaleToUnit`. -/
def LinearHBVP.CollocationODE (P : LinearHBVP) (N : ℕ) (A : Fin (N + 1) → ℝ) : Prop :=
  ∀ j : Fin (N + 1),
    (∑ k : Fin (P.order + 1),
      P.coeffs k (chebyshevLobattoNode N j) * (monicChebyshevDiffMatrix N k.val *ᵥ A) j) =
      P.rhs (chebyshevLobattoNode N j)

/-- Definitional unfolding of `LinearHBVP.CollocationODE`. -/
theorem LinearHBVP.collocationODE_def (P : LinearHBVP) (N : ℕ) (A : Fin (N + 1) → ℝ) :
    P.CollocationODE N A ↔
      ∀ j : Fin (N + 1),
        (∑ k : Fin (P.order + 1),
          P.coeffs k (chebyshevLobattoNode N j) * (monicChebyshevDiffMatrix N k.val *ᵥ A) j) =
          P.rhs (chebyshevLobattoNode N j) :=
  by rfl

/-- Two-point boundary collocation equations evaluated at `±1` for `P : LinearHBVP`. Intended for
problems on `[-1, 1]` (`P.leftEnd = -1`, `P.rightEnd = 1`), or after rescaling via
`P.rescaleToUnit`. -/
def LinearHBVP.CollocationBC (P : LinearHBVP) (N : ℕ) (A : Fin (N + 1) → ℝ) : Prop :=
  (∀ r : Fin P.leftOrder,
    (∑ i : Fin (N + 1),
      A i * (Polynomial.derivative^[r.val]
        (Polynomial.Chebyshev.monicChebyshevT ℝ i)).eval (-1)) = P.leftBC r) ∧
  (∀ s : Fin P.rightOrder,
    (∑ i : Fin (N + 1),
      A i * (Polynomial.derivative^[s.val]
        (Polynomial.Chebyshev.monicChebyshevT ℝ i)).eval 1) = P.rightBC s)

/-- Definitional unfolding of `LinearHBVP.CollocationBC`. -/
theorem LinearHBVP.collocationBC_def (P : LinearHBVP) (N : ℕ) (A : Fin (N + 1) → ℝ) :
    P.CollocationBC N A ↔
      (∀ r : Fin P.leftOrder,
        (∑ i : Fin (N + 1),
          A i * (Polynomial.derivative^[r.val]
            (Polynomial.Chebyshev.monicChebyshevT ℝ i)).eval (-1)) = P.leftBC r) ∧
      (∀ s : Fin P.rightOrder,
        (∑ i : Fin (N + 1),
          A i * (Polynomial.derivative^[s.val]
            (Polynomial.Chebyshev.monicChebyshevT ℝ i)).eval 1) = P.rightBC s) :=
  by rfl

/-- Full collocation system on `[-1, 1]` (nodal ODE collocation together with two-point boundary
equations at `±1`) for `P : LinearHBVP`. For general `[P.leftEnd, P.rightEnd]`, apply to
`P.rescaleToUnit`. -/
def LinearHBVP.CollocationSolves (P : LinearHBVP) (N : ℕ) (A : Fin (N + 1) → ℝ) : Prop :=
  P.CollocationODE N A ∧ P.CollocationBC N A

/-- Definitional unfolding of `LinearHBVP.CollocationSolves`. -/
theorem LinearHBVP.collocationSolves_def (P : LinearHBVP) (N : ℕ) (A : Fin (N + 1) → ℝ) :
    P.CollocationSolves N A ↔ P.CollocationODE N A ∧ P.CollocationBC N A :=
  by rfl

/-- Boundary-replaced collocation system on `[-1, 1]` for `P : LinearHBVP`, enforcing the nodal
ODE collocation equations on `j ∈ interior` together with `P.CollocationBC N A`. For general
`[P.leftEnd, P.rightEnd]`, apply to `P.rescaleToUnit`. -/
def LinearHBVP.BoundaryReplacedColloc (P : LinearHBVP) (N : ℕ)
    (interior : Finset (Fin (N + 1))) (A : Fin (N + 1) → ℝ) : Prop :=
  (∀ j ∈ interior,
    (∑ k : Fin (P.order + 1),
      P.coeffs k (chebyshevLobattoNode N j) * (monicChebyshevDiffMatrix N k.val *ᵥ A) j) =
      P.rhs (chebyshevLobattoNode N j)) ∧
  P.CollocationBC N A

/-- Definitional unfolding of `LinearHBVP.BoundaryReplacedColloc`. -/
theorem LinearHBVP.boundaryReplacedColloc_def (P : LinearHBVP) (N : ℕ)
    (interior : Finset (Fin (N + 1))) (A : Fin (N + 1) → ℝ) :
    P.BoundaryReplacedColloc N interior A ↔
      (∀ j ∈ interior,
        (∑ k : Fin (P.order + 1),
          P.coeffs k (chebyshevLobattoNode N j) * (monicChebyshevDiffMatrix N k.val *ᵥ A) j) =
          P.rhs (chebyshevLobattoNode N j)) ∧
      P.CollocationBC N A :=
  by rfl

/-- Nodal ODE collocation equations for `P : NonlinearHBVP` evaluated at all `N + 1`
Chebyshev--Gauss--Lobatto nodes on `[-1, 1]`. Intended for problems on `[-1, 1]`
(`P.leftEnd = -1`, `P.rightEnd = 1`). -/
def NonlinearHBVP.CollocationODE (P : NonlinearHBVP) (N : ℕ) (A : Fin (N + 1) → ℝ) : Prop :=
  ∀ j : Fin (N + 1),
    P.relation (chebyshevLobattoNode N j) (fun k ↦ (monicChebyshevDiffMatrix N k *ᵥ A) j) = 0

/-- Definitional unfolding of `NonlinearHBVP.CollocationODE`. -/
theorem NonlinearHBVP.collocationODE_def (P : NonlinearHBVP) (N : ℕ) (A : Fin (N + 1) → ℝ) :
    P.CollocationODE N A ↔
      ∀ j : Fin (N + 1),
        P.relation (chebyshevLobattoNode N j)
          (fun k ↦ (monicChebyshevDiffMatrix N k *ᵥ A) j) = 0 :=
  by rfl

/-- Two-point boundary collocation equations evaluated at `±1` for `P : NonlinearHBVP`. Intended
for problems on `[-1, 1]` (`P.leftEnd = -1`, `P.rightEnd = 1`). -/
def NonlinearHBVP.CollocationBC (P : NonlinearHBVP) (N : ℕ) (A : Fin (N + 1) → ℝ) : Prop :=
  (∀ r : Fin P.leftOrder,
    (∑ i : Fin (N + 1),
      A i * (Polynomial.derivative^[r.val]
        (Polynomial.Chebyshev.monicChebyshevT ℝ i)).eval (-1)) = P.leftBC r) ∧
  (∀ s : Fin P.rightOrder,
    (∑ i : Fin (N + 1),
      A i * (Polynomial.derivative^[s.val]
        (Polynomial.Chebyshev.monicChebyshevT ℝ i)).eval 1) = P.rightBC s)

/-- Definitional unfolding of `NonlinearHBVP.CollocationBC`. -/
theorem NonlinearHBVP.collocationBC_def (P : NonlinearHBVP) (N : ℕ) (A : Fin (N + 1) → ℝ) :
    P.CollocationBC N A ↔
      (∀ r : Fin P.leftOrder,
        (∑ i : Fin (N + 1),
          A i * (Polynomial.derivative^[r.val]
            (Polynomial.Chebyshev.monicChebyshevT ℝ i)).eval (-1)) = P.leftBC r) ∧
      (∀ s : Fin P.rightOrder,
        (∑ i : Fin (N + 1),
          A i * (Polynomial.derivative^[s.val]
            (Polynomial.Chebyshev.monicChebyshevT ℝ i)).eval 1) = P.rightBC s) :=
  by rfl

/-- Full collocation system on `[-1, 1]` for `P : NonlinearHBVP` (intended for problems with
`P.leftEnd = -1`, `P.rightEnd = 1`). -/
def NonlinearHBVP.CollocationSolves (P : NonlinearHBVP) (N : ℕ) (A : Fin (N + 1) → ℝ) : Prop :=
  P.CollocationODE N A ∧ P.CollocationBC N A

/-- Definitional unfolding of `NonlinearHBVP.CollocationSolves`. -/
theorem NonlinearHBVP.collocationSolves_def (P : NonlinearHBVP) (N : ℕ) (A : Fin (N + 1) → ℝ) :
    P.CollocationSolves N A ↔ P.CollocationODE N A ∧ P.CollocationBC N A :=
  by rfl

/-- Consistency of spectral monic Chebyshev collocation for linear boundary value problems on
`[-1, 1]`: if `monicChebyshevApprox N A` solves `P`, then `A` satisfies
`P.CollocationSolves N A`. -/
theorem LinearHBVP.collocationSolves_of_isSolution (P : LinearHBVP)
    (hleft : P.leftEnd = -1) (hright : P.rightEnd = 1)
    (N : ℕ) (A : Fin (N + 1) → ℝ)
    (hsol : P.IsSolution (fun x : ℝ ↦ (monicChebyshevApprox N A).eval x)) :
    P.CollocationSolves N A := by
  rcases hsol with ⟨_, hode, hlbc, hrbc⟩
  refine ⟨fun j ↦ ?_, ⟨fun r ↦ ?_, fun s ↦ ?_⟩⟩
  · have hj : chebyshevLobattoNode N j ∈ Set.Icc P.leftEnd P.rightEnd := by
      rw [hleft, hright]
      exact chebyshevLobattoNode_mem_Icc N j
    simpa [monicChebyshevDiffMatrix_mulVec] using hode (chebyshevLobattoNode N j) hj
  · have h := hlbc r
    rw [hleft, iteratedDeriv_eval_monicChebyshevApprox_eq_sum_eval] at h
    exact h
  · have h := hrbc s
    rw [hright, iteratedDeriv_eval_monicChebyshevApprox_eq_sum_eval] at h
    exact h

/-- Any solution of the full collocation system `P.CollocationSolves N A` automatically satisfies
the boundary-replaced collocation system `P.BoundaryReplacedColloc N interior A` on any subset
`interior` of collocation nodes. -/
theorem LinearHBVP.boundaryReplacedColloc_of_collocationSolves (P : LinearHBVP) (N : ℕ)
    (interior : Finset (Fin (N + 1))) (A : Fin (N + 1) → ℝ)
    (hcol : P.CollocationSolves N A) :
    P.BoundaryReplacedColloc N interior A :=
  ⟨fun j _ ↦ hcol.1 j, hcol.2⟩

/-- Consistency of boundary-replaced collocation for linear boundary value problems on `[-1, 1]`. -/
theorem LinearHBVP.boundaryReplacedColloc_of_isSolution (P : LinearHBVP)
    (hleft : P.leftEnd = -1) (hright : P.rightEnd = 1)
    (N : ℕ) (interior : Finset (Fin (N + 1))) (A : Fin (N + 1) → ℝ)
    (hsol : P.IsSolution (fun x : ℝ ↦ (monicChebyshevApprox N A).eval x)) :
    P.BoundaryReplacedColloc N interior A :=
  P.boundaryReplacedColloc_of_collocationSolves N interior A
    (P.collocationSolves_of_isSolution hleft hright N A hsol)

/-- Polynomial exactness of monic Chebyshev collocation on `[-1, 1]`: if the residual of
`monicChebyshevApprox N A` agrees pointwise with a polynomial `R ∈ Polynomial.degreeLE ℝ N` and
`A` satisfies `P.CollocationSolves N A`, then `monicChebyshevApprox N A` is an exact classical
solution of `P`. -/
theorem LinearHBVP.isSolution_of_collocationSolves_of_poly (P : LinearHBVP)
    (hleft : P.leftEnd = -1) (hright : P.rightEnd = 1)
    (N : ℕ) (A : Fin (N + 1) → ℝ) (R : ℝ[X])
    (hRdeg : R ∈ Polynomial.degreeLE ℝ N)
    (hReval : ∀ x : ℝ, R.eval x =
      (∑ k : Fin (P.order + 1),
        P.coeffs k x * iteratedDeriv k.val
          (fun t : ℝ ↦ (monicChebyshevApprox N A).eval t) x) - P.rhs x)
    (hcol : P.CollocationSolves N A) :
    P.IsSolution (fun x : ℝ ↦ (monicChebyshevApprox N A).eval x) := by
  have hroots : ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))),
      R.eval (chebyshevLobattoNode N j) = 0 := by
    intro j _
    rw [hReval]
    simp_rw [← monicChebyshevDiffMatrix_mulVec N _ A j]
    rw [hcol.1 j, sub_self]
  have hdeg : R.degree < ((Finset.univ : Finset (Fin (N + 1))).card : WithBot ℕ) := by
    rw [Finset.card_fin]
    exact lt_of_le_of_lt (Polynomial.mem_degreeLE.mp hRdeg)
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self N))
  have hR0 : R = 0 :=
    Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ
      (injective_chebyshevLobattoNode N).injOn hdeg hroots
  refine ⟨contDiff_eval_monicChebyshevApprox N A P.order, fun x _ ↦ ?_, fun r ↦ ?_, fun s ↦ ?_⟩
  · have hx0 : R.eval x = 0 := by rw [hR0, Polynomial.eval_zero]
    rw [hReval x, sub_eq_zero] at hx0
    exact hx0
  · rw [hleft, iteratedDeriv_eval_monicChebyshevApprox_eq_sum_eval]
    exact hcol.2.1 r
  · rw [hright, iteratedDeriv_eval_monicChebyshevApprox_eq_sum_eval]
    exact hcol.2.2 s

/-- Rescales a two-point linear boundary value problem `P` on `[P.leftEnd, P.rightEnd]` to the
canonical interval `[-1, 1]` via `unitToAffine P.leftEnd P.rightEnd`. -/
@[expose]
def LinearHBVP.rescaleToUnit (P : LinearHBVP) : LinearHBVP where
  order := P.order
  leftOrder := P.leftOrder
  rightOrder := P.rightOrder
  order_eq := P.order_eq
  leftEnd := -1
  rightEnd := 1
  lt_ends := by norm_num
  coeffs k z :=
    P.coeffs k (unitToAffine P.leftEnd P.rightEnd z) *
      (2 / (P.rightEnd - P.leftEnd)) ^ k.val
  rhs z := P.rhs (unitToAffine P.leftEnd P.rightEnd z)
  leftBC r := ((P.rightEnd - P.leftEnd) / 2) ^ r.val * P.leftBC r
  rightBC s := ((P.rightEnd - P.leftEnd) / 2) ^ s.val * P.rightBC s

@[simp]
theorem LinearHBVP.rescaleToUnit_order (P : LinearHBVP) :
    P.rescaleToUnit.order = P.order := by rfl

@[simp]
theorem LinearHBVP.rescaleToUnit_leftOrder (P : LinearHBVP) :
    P.rescaleToUnit.leftOrder = P.leftOrder := by rfl

@[simp]
theorem LinearHBVP.rescaleToUnit_rightOrder (P : LinearHBVP) :
    P.rescaleToUnit.rightOrder = P.rightOrder := by rfl

@[simp]
theorem LinearHBVP.rescaleToUnit_leftEnd (P : LinearHBVP) :
    P.rescaleToUnit.leftEnd = -1 := by rfl

@[simp]
theorem LinearHBVP.rescaleToUnit_rightEnd (P : LinearHBVP) :
    P.rescaleToUnit.rightEnd = 1 := by rfl

@[simp]
theorem LinearHBVP.rescaleToUnit_coeffs (P : LinearHBVP) (k : Fin (P.order + 1)) (z : ℝ) :
    P.rescaleToUnit.coeffs k z =
      P.coeffs k (unitToAffine P.leftEnd P.rightEnd z) *
        (2 / (P.rightEnd - P.leftEnd)) ^ k.val := by rfl

@[simp]
theorem LinearHBVP.rescaleToUnit_rhs (P : LinearHBVP) (z : ℝ) :
    P.rescaleToUnit.rhs z = P.rhs (unitToAffine P.leftEnd P.rightEnd z) := by rfl

@[simp]
theorem LinearHBVP.rescaleToUnit_leftBC (P : LinearHBVP) (r : Fin P.leftOrder) :
    P.rescaleToUnit.leftBC r = ((P.rightEnd - P.leftEnd) / 2) ^ r.val * P.leftBC r := by rfl

@[simp]
theorem LinearHBVP.rescaleToUnit_rightBC (P : LinearHBVP) (s : Fin P.rightOrder) :
    P.rescaleToUnit.rightBC s = ((P.rightEnd - P.leftEnd) / 2) ^ s.val * P.rightBC s := by rfl

/-- Exact solution equivalence under affine transplantation to `[-1, 1]`: `y` solves `P` on
`[P.leftEnd, P.rightEnd]` if and only if `z ↦ y (unitToAffine P.leftEnd P.rightEnd z)` solves
`P.rescaleToUnit` on `[-1, 1]`. -/
theorem LinearHBVP.isSolution_rescaleToUnit_iff (P : LinearHBVP) (y : ℝ → ℝ) :
    P.IsSolution y ↔
      P.rescaleToUnit.IsSolution (fun z ↦ y (unitToAffine P.leftEnd P.rightEnd z)) := by
  let u : ℝ → ℝ := fun z ↦ y (unitToAffine P.leftEnd P.rightEnd z)
  have hab : P.leftEnd < P.rightEnd := P.lt_ends
  have hba_ne : P.rightEnd - P.leftEnd ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hhalf_ne : (P.rightEnd - P.leftEnd) / 2 ≠ 0 := div_ne_zero hba_ne (by norm_num)
  have hunit_smooth : ContDiff ℝ P.order (fun z : ℝ ↦ unitToAffine P.leftEnd P.rightEnd z) := by
    have hfun : (fun z : ℝ ↦ unitToAffine P.leftEnd P.rightEnd z) =
        fun z ↦ ((P.rightEnd - P.leftEnd) / 2) * z + (P.leftEnd + P.rightEnd) / 2 := by
      ext z
      rw [unitToAffine_def]
      ring
    rw [hfun]
    fun_prop
  have haff_smooth : ContDiff ℝ P.order (fun x : ℝ ↦ affineToUnit P.leftEnd P.rightEnd x) := by
    have hfun : (fun x : ℝ ↦ affineToUnit P.leftEnd P.rightEnd x) =
        fun x ↦ (2 / (P.rightEnd - P.leftEnd)) * x -
          (P.leftEnd + P.rightEnd) / (P.rightEnd - P.leftEnd) := by
      ext x
      rw [affineToUnit_def]
      ring
    rw [hfun]
    fun_prop
  have hcd_iff : ContDiff ℝ P.order y ↔ ContDiff ℝ P.order u := by
    constructor
    · intro hy
      exact hy.comp hunit_smooth
    · intro hu
      have hy_eq : y = fun x ↦ u (affineToUnit P.leftEnd P.rightEnd x) := by
        ext x
        exact (congrArg y (unitToAffine_affineToUnit hab.ne x)).symm
      rw [hy_eq]
      exact hu.comp haff_smooth
  have hcancel : ∀ (m : ℕ) (w : ℝ),
      (2 / (P.rightEnd - P.leftEnd)) ^ m * (((P.rightEnd - P.leftEnd) / 2) ^ m * w) = w := by
    intro m w
    rw [← mul_assoc, ← mul_pow,
      show (2 / (P.rightEnd - P.leftEnd)) * ((P.rightEnd - P.leftEnd) / 2) = 1 by
        field_simp [hba_ne],
      one_pow, one_mul]
  have hderiv_left : ContDiff ℝ P.order y → ∀ r : Fin P.leftOrder,
      iteratedDeriv r.val u (-1) =
        ((P.rightEnd - P.leftEnd) / 2) ^ r.val * iteratedDeriv r.val y P.leftEnd := by
    intro hy r
    have hle : r.val ≤ P.order := by have := r.isLt; have := P.order_eq; omega
    simpa [u, unitToAffine_neg_one] using
      iteratedDeriv_comp_unitToAffine hab r.val (hy.of_le (by exact_mod_cast hle)) (-1)
  have hderiv_right : ContDiff ℝ P.order y → ∀ s : Fin P.rightOrder,
      iteratedDeriv s.val u 1 =
        ((P.rightEnd - P.leftEnd) / 2) ^ s.val * iteratedDeriv s.val y P.rightEnd := by
    intro hy s
    have hle : s.val ≤ P.order := by have := s.isLt; have := P.order_eq; omega
    simpa [u, unitToAffine_one] using
      iteratedDeriv_comp_unitToAffine hab s.val (hy.of_le (by exact_mod_cast hle)) 1
  constructor
  · rintro ⟨hy, hode, hlbc, hrbc⟩
    have hu : ContDiff ℝ P.order u := hcd_iff.mp hy
    refine ⟨hu, fun z hz ↦ ?_, fun (r : Fin P.leftOrder) ↦ ?_, fun (s : Fin P.rightOrder) ↦ ?_⟩
    · have hxmem : unitToAffine P.leftEnd P.rightEnd z ∈ Set.Icc P.leftEnd P.rightEnd :=
        unitToAffine_mem_Icc hab.le hz
      have hsum :
          (∑ k : Fin (P.order + 1),
            P.rescaleToUnit.coeffs k z * iteratedDeriv k.val u z) =
          ∑ k : Fin (P.order + 1),
            P.coeffs k (unitToAffine P.leftEnd P.rightEnd z) *
              iteratedDeriv k.val y (unitToAffine P.leftEnd P.rightEnd z) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hyk : ContDiff ℝ k.val y :=
          hy.of_le (by exact_mod_cast Nat.lt_succ_iff.mp k.isLt)
        rw [P.rescaleToUnit_coeffs, iteratedDeriv_comp_unitToAffine hab k.val hyk z, mul_assoc,
          hcancel k.val _]
      change (∑ k : Fin (P.order + 1),
        P.rescaleToUnit.coeffs k z * iteratedDeriv k.val u z) = P.rescaleToUnit.rhs z
      rw [hsum, P.rescaleToUnit_rhs]
      exact hode (unitToAffine P.leftEnd P.rightEnd z) hxmem
    · rw [P.rescaleToUnit_leftEnd, hderiv_left hy r, hlbc r, P.rescaleToUnit_leftBC]
    · rw [P.rescaleToUnit_rightEnd, hderiv_right hy s, hrbc s, P.rescaleToUnit_rightBC]
  · rintro ⟨hu, hode, hlbc, hrbc⟩
    have hy : ContDiff ℝ P.order y := hcd_iff.mpr hu
    refine ⟨hy, fun x hx ↦ ?_, fun r ↦ ?_, fun s ↦ ?_⟩
    · set z := affineToUnit P.leftEnd P.rightEnd x
      have hzmem : z ∈ Set.Icc (-1 : ℝ) 1 := affineToUnit_mem_Icc hab hx
      have hxz : unitToAffine P.leftEnd P.rightEnd z = x :=
        unitToAffine_affineToUnit hab.ne x
      have hsum :
          (∑ k : Fin (P.order + 1),
            P.coeffs k x * iteratedDeriv k.val y x) =
          ∑ k : Fin (P.order + 1),
            P.rescaleToUnit.coeffs k z * iteratedDeriv k.val u z := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hyk : ContDiff ℝ k.val y :=
          hy.of_le (by exact_mod_cast Nat.lt_succ_iff.mp k.isLt)
        rw [P.rescaleToUnit_coeffs, hxz, iteratedDeriv_comp_unitToAffine hab k.val hyk z, hxz,
          mul_assoc, hcancel k.val _]
      rw [hsum]
      have hode_z := hode z hzmem
      rwa [P.rescaleToUnit_rhs, hxz] at hode_z
    · have hlbc_r := hlbc r
      rw [P.rescaleToUnit_leftEnd, hderiv_left hy r, P.rescaleToUnit_leftBC] at hlbc_r
      exact mul_left_cancel₀ (pow_ne_zero r.val hhalf_ne) hlbc_r
    · have hrbc_s := hrbc s
      rw [P.rescaleToUnit_rightEnd, hderiv_right hy s, P.rescaleToUnit_rightBC] at hrbc_s
      exact mul_left_cancel₀ (pow_ne_zero s.val hhalf_ne) hrbc_s

/-- Transplanted polynomial exactness on `[P.leftEnd, P.rightEnd]`: if `A` solves the rescaled
collocation system `P.rescaleToUnit.CollocationSolves N A` with degree-`N` polynomial residual `R`,
then `x ↦ (monicChebyshevApprox N A).eval (affineToUnit P.leftEnd P.rightEnd x)` solves `P`. -/
theorem LinearHBVP.isSolution_comp_affineToUnit_of_collocationSolves_of_poly
    (P : LinearHBVP) (N : ℕ) (A : Fin (N + 1) → ℝ) (R : ℝ[X])
    (hRdeg : R ∈ Polynomial.degreeLE ℝ N)
    (hReval : ∀ z : ℝ, R.eval z =
      (∑ k : Fin (P.order + 1),
        P.rescaleToUnit.coeffs k z * iteratedDeriv k.val
          (fun t : ℝ ↦ (monicChebyshevApprox N A).eval t) z) - P.rescaleToUnit.rhs z)
    (hcol : P.rescaleToUnit.CollocationSolves N A) :
    P.IsSolution (fun x : ℝ ↦
      (monicChebyshevApprox N A).eval (affineToUnit P.leftEnd P.rightEnd x)) := by
  rw [P.isSolution_rescaleToUnit_iff]
  have hfun : (fun z : ℝ ↦
      (monicChebyshevApprox N A).eval
        (affineToUnit P.leftEnd P.rightEnd (unitToAffine P.leftEnd P.rightEnd z))) =
      fun z : ℝ ↦ (monicChebyshevApprox N A).eval z := by
    ext z
    rw [affineToUnit_unitToAffine P.lt_ends.ne]
  rw [hfun]
  exact P.rescaleToUnit.isSolution_of_collocationSolves_of_poly rfl rfl N A R hRdeg hReval hcol

/-- Consistency of spectral monic Chebyshev collocation for nonlinear boundary value problems on
`[-1, 1]`: if `monicChebyshevApprox N A` solves `P`, then `A` satisfies
`P.CollocationSolves N A`. -/
theorem NonlinearHBVP.collocationSolves_of_isSolution (P : NonlinearHBVP)
    (hleft : P.leftEnd = -1) (hright : P.rightEnd = 1)
    (N : ℕ) (A : Fin (N + 1) → ℝ)
    (hsol : P.IsSolution (fun x : ℝ ↦ (monicChebyshevApprox N A).eval x)) :
    P.CollocationSolves N A := by
  rcases hsol with ⟨_, hode, hlbc, hrbc⟩
  refine ⟨fun j ↦ ?_, ⟨fun r ↦ ?_, fun s ↦ ?_⟩⟩
  · have hj : chebyshevLobattoNode N j ∈ Set.Icc P.leftEnd P.rightEnd := by
      rw [hleft, hright]
      exact chebyshevLobattoNode_mem_Icc N j
    have hfun : (fun k ↦ (monicChebyshevDiffMatrix N k *ᵥ A) j) =
        fun k ↦ iteratedDeriv k (fun x : ℝ ↦ (monicChebyshevApprox N A).eval x)
          (chebyshevLobattoNode N j) := by
      ext k
      exact monicChebyshevDiffMatrix_mulVec N k A j
    rw [hfun]
    exact hode (chebyshevLobattoNode N j) hj
  · have h := hlbc r
    rw [hleft, iteratedDeriv_eval_monicChebyshevApprox_eq_sum_eval] at h
    exact h
  · have h := hrbc s
    rw [hright, iteratedDeriv_eval_monicChebyshevApprox_eq_sum_eval] at h
    exact h

end BoundaryValueProblems

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma eval_witnessApprox (A : Fin 3 → ℝ) (h0 : A 0 = 1 / 2) (h1 : A 1 = 1) (h2 : A 2 = 1)
    (x : ℝ) :
    (monicChebyshevApprox 2 A).eval x = x ^ 2 + x := by
  rw [eval_monicChebyshevApprox, Fin.sum_univ_three, h0, h1, h2]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [Polynomial.Chebyshev.monicChebyshevT_zero, Polynomial.Chebyshev.monicChebyshevT_one,
    PaperLib.Polynomial.Chebyshev.monicChebyshevT_two]
  simp only [Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_C]
  ring

private lemma iteratedDeriv_one_sq_add (x : ℝ) :
    iteratedDeriv 1 (fun t : ℝ ↦ t ^ 2 + t) x = 2 * x + 1 := by
  rw [iteratedDeriv_one]
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + t) (2 * x + 1) x := by
    simpa [Pi.add_def] using (hasDerivAt_pow 2 x).add (hasDerivAt_id x)
  exact h1.deriv

private lemma iteratedDeriv_two_sq_add (x : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2 + t) x = 2 := by
  have h1 : deriv (fun u : ℝ ↦ u ^ 2 + u) = fun t : ℝ ↦ 2 * t + 1 := by
    ext t
    have ht : HasDerivAt (fun u : ℝ ↦ u ^ 2 + u) (2 * t + 1) t := by
      simpa [Pi.add_def] using (hasDerivAt_pow 2 t).add (hasDerivAt_id t)
    exact ht.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t + 1) 2 x := by
    simpa using ((hasDerivAt_id x).const_mul 2).add_const 1
  exact h2.deriv

/-- Non-vacuity witness instantiating `LinearHBVP` on the variable-coefficient second-order BVP
`y''(x) + x y'(x) - 2 y(x) = 2 - x` on `[-1, 1]` with `y(-1) = 0`, `y(1) = 2`, proving both
`IsSolution` and `CollocationSolves` for `y(x) = x^2 + x`. -/
private theorem linearHBVP_secondOrder_witness :
    let P : LinearHBVP := {
      order := 2
      leftOrder := 1
      rightOrder := 1
      order_eq := rfl
      leftEnd := -1
      rightEnd := 1
      lt_ends := by norm_num
      coeffs := fun k x ↦ if k.val = 0 then -2 else if k.val = 1 then x else 1
      rhs := fun x ↦ 2 - x
      leftBC := fun _ ↦ 0
      rightBC := fun _ ↦ 2
    }
    let A : Fin 3 → ℝ := fun i ↦ if i.val = 0 then 1 / 2 else 1
    P.IsSolution (fun x : ℝ ↦ (monicChebyshevApprox 2 A).eval x) ∧
      P.CollocationSolves 2 A := by
  intro P A
  have hfun : (fun x : ℝ ↦ (monicChebyshevApprox 2 A).eval x) = fun x : ℝ ↦ x ^ 2 + x :=
    _root_.funext (eval_witnessApprox A rfl (by simp [A]) (by simp [A]))
  have hsol : P.IsSolution (fun x : ℝ ↦ (monicChebyshevApprox 2 A).eval x) := by
    rw [hfun]
    refine ⟨by fun_prop, fun x _ ↦ ?_, fun r ↦ ?_, fun s ↦ ?_⟩
    · rw [Fin.sum_univ_three]
      simp [P, iteratedDeriv_zero, iteratedDeriv_one_sq_add, iteratedDeriv_two_sq_add]
      ring
    · fin_cases r
      simp [P]
    · fin_cases s
      simp [P]
      norm_num
  exact ⟨hsol, P.collocationSolves_of_isSolution rfl rfl 2 A hsol⟩

/-- Non-vacuity witness for `LinearHBVP.rescaleToUnit` and `LinearHBVP.isSolution_rescaleToUnit_iff`
on a second-order BVP over `[1, 5]`. -/
private theorem linearHBVP_rescale_witness :
    let P : LinearHBVP := {
      order := 2
      leftOrder := 1
      rightOrder := 1
      order_eq := rfl
      leftEnd := 1
      rightEnd := 5
      lt_ends := by norm_num
      coeffs := fun k x ↦
        (if k.val = 0 then -2 else if k.val = 1 then affineToUnit 1 5 x else 1) *
          ((5 - 1) / 2) ^ k.val
      rhs := fun x ↦ 2 - affineToUnit 1 5 x
      leftBC := fun _ ↦ 0
      rightBC := fun _ ↦ 2
    }
    let A : Fin 3 → ℝ := fun i ↦ if i.val = 0 then 1 / 2 else 1
    P.IsSolution (fun x : ℝ ↦ (monicChebyshevApprox 2 A).eval (affineToUnit 1 5 x)) := by
  intro P A
  rw [P.isSolution_rescaleToUnit_iff]
  have hfun : (fun z : ℝ ↦
      (monicChebyshevApprox 2 A).eval (affineToUnit 1 5 (unitToAffine 1 5 z))) =
      fun z : ℝ ↦ z ^ 2 + z := by
    ext z
    rw [affineToUnit_unitToAffine (by norm_num : (1 : ℝ) ≠ 5)]
    exact eval_witnessApprox A rfl (by simp [A]) (by simp [A]) z
  rw [hfun]
  refine ⟨by fun_prop, fun z _ ↦ ?_, fun r ↦ ?_, fun s ↦ ?_⟩
  · change (∑ k : Fin (2 + 1),
      P.rescaleToUnit.coeffs k z * iteratedDeriv k.val (fun t : ℝ ↦ t ^ 2 + t) z) =
      P.rescaleToUnit.rhs z
    rw [Fin.sum_univ_three]
    simp [P, affineToUnit_unitToAffine (by norm_num : (1 : ℝ) ≠ 5), iteratedDeriv_zero,
      iteratedDeriv_one_sq_add, iteratedDeriv_two_sq_add]
    ring
  · fin_cases r
    simp [P, LinearHBVP.rescaleToUnit]
  · fin_cases s
    simp [P, LinearHBVP.rescaleToUnit]
    norm_num

/-- Non-vacuity witness instantiating `NonlinearHBVP` on the second-order nonlinear BVP
`y''(x) - y(x)^2 = 2 - (x^2 + x)^2` on `[-1, 1]` with `y(-1) = 0`, `y(1) = 2`. -/
private theorem nonlinearHBVP_secondOrder_witness :
    let P : NonlinearHBVP := {
      order := 2
      leftOrder := 1
      rightOrder := 1
      order_eq := rfl
      leftEnd := -1
      rightEnd := 1
      lt_ends := by norm_num
      relation := fun x d ↦ d 2 - (d 0) ^ 2 - (2 - (x ^ 2 + x) ^ 2)
      leftBC := fun _ ↦ 0
      rightBC := fun _ ↦ 2
    }
    let A : Fin 3 → ℝ := fun i ↦ if i.val = 0 then 1 / 2 else 1
    P.IsSolution (fun x : ℝ ↦ (monicChebyshevApprox 2 A).eval x) ∧
      P.CollocationSolves 2 A := by
  intro P A
  have hfun : (fun x : ℝ ↦ (monicChebyshevApprox 2 A).eval x) = fun x : ℝ ↦ x ^ 2 + x :=
    _root_.funext (eval_witnessApprox A rfl (by simp [A]) (by simp [A]))
  have hsol : P.IsSolution (fun x : ℝ ↦ (monicChebyshevApprox 2 A).eval x) := by
    rw [hfun]
    refine ⟨by fun_prop, fun x _ ↦ ?_, fun r ↦ ?_, fun s ↦ ?_⟩
    · simp only [P, iteratedDeriv_zero, iteratedDeriv_two_sq_add]
      ring
    · fin_cases r
      simp [P]
    · fin_cases s
      simp [P]
      norm_num
  exact ⟨hsol, P.collocationSolves_of_isSolution rfl rfl 2 A hsol⟩

/-- Sharpness witness at `N = 0` for `chebyshevLobattoNode_last`: when `N = 0`, the sole
Chebyshev--Gauss--Lobatto node is `1 ≠ -1`. -/
theorem chebyshevLobattoNode_zero_last_ne_neg_one :
    chebyshevLobattoNode 0 ⟨0, Nat.lt_succ_self 0⟩ ≠ -1 := by
  rw [chebyshevLobattoNode_def]
  simp only [CharP.cast_eq_zero, mul_zero, zero_div, Real.cos_zero]
  norm_num

/-- Sharpness witness for the degree bound `R ∈ Polynomial.degreeLE ℝ N` in
`LinearHBVP.isSolution_of_collocationSolves_of_poly`: for the first-order problem
`y'(x) = 1 - x^2` on `[-1, 1]` with `y(-1) = 0`, the zero polynomial (`N = 1`, `A = 0`)
satisfies `CollocationSolves 1 0` because `1 - x^2` vanishes at both collocation nodes `±1`, yet
`0` is not a solution on `[-1, 1]` (the residual `X^2 - 1` has degree `2 > 1`). -/
theorem collocationSolves_not_isSolution_of_degree_gt :
    let P : LinearHBVP := {
      order := 1
      leftOrder := 1
      rightOrder := 0
      order_eq := rfl
      leftEnd := -1
      rightEnd := 1
      lt_ends := by norm_num
      coeffs := fun k _ ↦ if k.val = 1 then 1 else 0
      rhs := fun x ↦ 1 - x ^ 2
      leftBC := fun _ ↦ 0
      rightBC := Fin.elim0
    }
    P.CollocationSolves 1 0 ∧
      ¬ P.IsSolution (fun x : ℝ ↦ (monicChebyshevApprox 1 0).eval x) := by
  intro P
  have happrox : (fun x : ℝ ↦ (monicChebyshevApprox 1 0).eval x) = fun _ ↦ 0 := by
    ext x
    simp [eval_monicChebyshevApprox]
  constructor
  · refine ⟨fun j ↦ ?_, ⟨fun r ↦ ?_, fun s ↦ Fin.elim0 s⟩⟩
    · rw [Fin.sum_univ_two]
      simp only [P, Fin.val_zero, Fin.val_one, Matrix.mulVec_zero, Pi.zero_apply, mul_zero,
        add_zero]
      fin_cases j
      · simp
      · have hlast : chebyshevLobattoNode 1 ⟨1, Nat.lt_succ_self 1⟩ = -1 :=
          chebyshevLobattoNode_last (by omega)
        change 0 = 1 - (chebyshevLobattoNode 1 ⟨1, Nat.lt_succ_self 1⟩) ^ 2
        rw [hlast]
        norm_num
    · fin_cases r
      simp [P]
  · intro hsol
    have hode := hsol.2.1 0 (by norm_num)
    rw [happrox] at hode
    simp [P] at hode

end Witnesses

end PaperLib.SpectralChebyshev
