/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.PhiSeries
public import PaperLib.NumericalAnalysis.TimeIntegration.SplitSDC

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Matrix.Normed

/-!
# Exponential Collocation Methods, Radau IIA Substeps, and Fornberg $\varphi$-Weights

Reusable mathematical infrastructure for exponential collocation (exponential Runge–Kutta
collocation) methods on finite-dimensional ODE systems $u'(t) = f(t, u(t))$ via anchor-shifted
Duhamel reformulation, zero-augmented unit-interval Radau IIA substeps built on
`Quadrature.gaussRadauRightUnitNodes`, block-zero hybrid reduction, and Fornberg origin-derivative
$\varphi_k$ expansions. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Zero-Augmented Unit-Interval Radau IIA Grid and Substeps (`Quadrature`)**: zero-augmented grid
   $0 = c_0 < c_1 < \dots < c_{M+1} = 1$ built on `Quadrature.gaussRadauRightUnitNodes`, positive
   substeps $\Delta c_j = c_{j+1} - c_j$, telescoping identities, and concrete `1`- and `2`-node
   evaluations.
2. **Anchor-Shifted ODE and Duhamel Equivalence (`NumericalAnalysis`)**: identity-extracted
   remainder $g_{t, \Lambda}(s, y) = f(s, y) + \Lambda (u(t) - y)$, two-way classical-solution /
   anchor-Duhamel equivalence `forall_hasDerivAt_iff_anchorDuhamel`, unit-interval rescaling,
   and exact subinterval splitting of the Duhamel integral.
3. **Exponential Collocation Matrix and Hybrid Block Reduction**: operator-valued collocation
   coefficients $A_{ij}^{\mathrm{exp}}(Z) = \int_0^{c_i} \ell_j(\sigma) \exp((c_i - \sigma) Z)
   \, d\sigma$, nodal reconstruction integral identity, zero-stiffness reduction to classical
   Runge–Kutta collocation matrices, and block-diagonal zero-block preservation for
   partitioned systems.
4. **Fornberg Origin Weights and $\varphi_k$ Matrix Expansion**: origin-derivative weights
   $w_{k,j} = \ell_j^{(k)}(0)$, exact polynomial derivative reconstruction, finite Taylor expansion
   of cardinal Lagrange polynomials, the exact identity
   $A_{ij}^{\mathrm{exp}}(Z) = \sum_{k=0}^{M-1} c_i^{k+1} w_{k,j} \varphi_{k+1}(c_i Z)$,
   concrete $M = 1, 2$ Radau IIA formulas, and stiffness separation witness.

## Main definitions

* `Quadrature.radauIIANodeZero`: zero-augmented Radau IIA node family `Fin (M + 2) → ℝ`.
* `Quadrature.radauIIASubstep`: consecutive substep differences `c_{j+1} - c_j` on the
  zero-augmented Radau IIA grid.
* `NumericalAnalysis.anchorRemainder`: identity-extracted anchor-shifted remainder
  `f t y + Λ *ᵥ (y₀ - y)`.
* `NumericalAnalysis.erkMatrixCoeff`: entrywise exponential collocation matrix coefficient
  $A_{ij}^{\mathrm{exp}}(Z)$.
* `NumericalAnalysis.fornbergOriginWeight`: Fornberg origin-derivative weight $\ell_j^{(k)}(0)$.

## Main results

* `Quadrature.gaussRadauRightUnitNodes_pos`, `Quadrature.gaussRadauRightUnitNodes_le_one`,
  `Quadrature.gaussRadauRightUnitNodes_zero_zero`, `Quadrature.gaussRadauRightUnitNodes_one`,
  `Quadrature.strictMono_radauIIANodeZero`, `Quadrature.injective_radauIIANodeZero`,
  `Quadrature.radauIIANodeZero_mem_Icc`, `Quadrature.radauIIANodeZero_last`,
  `Quadrature.radauIIASubstep_pos`, `Quadrature.sum_radauIIASubstep_lt_eq_nodeZero`,
  `Quadrature.sum_radauIIASubstep_eq_node`, `Quadrature.sum_radauIIASubstep_eq_one`: Radau IIA
  unit-node bounds, strict monotonicity, substep positivity, and telescoping partitions of `[0, 1]`.
* `NumericalAnalysis.forall_hasDerivAt_iff_anchorDuhamel`,
  `NumericalAnalysis.anchorDuhamel_unitInterval`,
  `NumericalAnalysis.intervalIntegral_exp_subinterval_split`: anchor-shifted Duhamel equivalence,
  unit-interval rescaling, and semigroup-propagated subinterval splitting.
* `NumericalAnalysis.erkMatrixCoeff_mulVec_eq_integral`,
  `NumericalAnalysis.sum_erkMatrixCoeff_mulVec_eq_integral`,
  `NumericalAnalysis.erkMatrixCoeff_zero_eq_collocation`,
  `NumericalAnalysis.erkMatrixCoeff_zero_eq_collocation_smul_one`,
  `NumericalAnalysis.phiSeries_fromBlocks_diagonal`, `NumericalAnalysis.exp_fromBlocks_diagonal`,
  `NumericalAnalysis.exp_fromBlocks_zero_left`, `NumericalAnalysis.phiSeries_fromBlocks_zero_left`,
  `NumericalAnalysis.erkMatrixCoeff_fromBlocks_diagonal`,
  `NumericalAnalysis.erkMatrixCoeff_fromBlocks_zero_left`,
  `NumericalAnalysis.erkMatrixCoeff_fromBlocks_zero_left_eq_collocation`: nodal reconstruction,
  zero-stiffness classical reduction, and hybrid block-diagonal decoupling.
* `NumericalAnalysis.sum_fornbergOriginWeight_mul_eval_eq`,
  `NumericalAnalysis.eval_lagrangeBasis_eq_sum_fornbergOriginWeight`,
  `NumericalAnalysis.erkMatrixCoeff_eq_sum_fornbergOriginWeight_phiSeries`,
  `NumericalAnalysis.sum_erkMatrixCoeff_mulVec_eq_sum_phiSeries`,
  `NumericalAnalysis.erkMatrixCoeff_radauIIA_one`,
  `NumericalAnalysis.fornbergOriginWeight_radauIIA_two`,
  `NumericalAnalysis.exists_erkMatrixCoeff_ne_collocation`: Fornberg origin-derivative
  reconstruction, Maclaurin Lagrange expansion, exact $\varphi_k$ representation of
  `erkMatrixCoeff`, low-stage Radau IIA evaluations, and stiffness separation.

## References

* M. Hochbruck and A. Ostermann, *Exponential integrators*, Acta Numerica (2010),
  `doi:10.1017/s0962492910000048`.
* M. Hochbruck and A. Ostermann, *Exponential Runge–Kutta methods for parabolic problems*, Applied
  Numerical Mathematics (2004), `doi:10.1016/j.apnum.2004.08.005`.
* B. Fornberg, *Generation of Finite Difference Formulas on Arbitrarily Spaced Grids*, Mathematics
  of Computation (1988), `doi:10.1090/s0025-5718-1988-0935077-0`.
* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and
  Differential-Algebraic Problems*, Springer-Verlag, Berlin, 1996,
  `doi:10.1007/978-3-642-05221-7`.
* W. Hundsdorfer and J. G. Verwer, *Numerical Solution of Time-Dependent
  Advection-Diffusion-Reaction Equations*, Springer-Verlag, Berlin, 2003,
  `doi:10.1007/978-3-662-09017-6`.

## Tags

exponential collocation, exponential Runge–Kutta, Radau IIA, Duhamel formula, Fornberg weights
-/

public section

open MeasureTheory NormedSpace
open scoped Matrix Polynomial

namespace Quadrature

/-! ### 1. Zero-Augmented Unit-Interval Radau IIA Grid and Substeps -/

/-- Every `(M + 1)`-point unit-interval Radau IIA node is strictly positive. -/
theorem gaussRadauRightUnitNodes_pos (M : ℕ) (j : Fin (M + 1)) :
    0 < gaussRadauRightUnitNodes M j :=
  (gaussRadauRightUnitNodes_mem_Ioc M j).1

/-- Every `(M + 1)`-point unit-interval Radau IIA node is at most `1`. -/
theorem gaussRadauRightUnitNodes_le_one (M : ℕ) (j : Fin (M + 1)) :
    gaussRadauRightUnitNodes M j ≤ 1 :=
  (gaussRadauRightUnitNodes_mem_Ioc M j).2

/-- Concrete `1`-point (`M = 0`) unit-interval Radau IIA node: `gaussRadauRightUnitNodes 0 0 = 1`.
-/
theorem gaussRadauRightUnitNodes_zero_zero : gaussRadauRightUnitNodes 0 0 = 1 := by
  rw [gaussRadauRightUnitNodes_apply, flgrNode_one_zero]
  norm_num

/-- Concrete `2`-point (`M = 1`) unit-interval Radau IIA nodes:
`gaussRadauRightUnitNodes 1 0 = 1 / 3` and `gaussRadauRightUnitNodes 1 1 = 1`. -/
theorem gaussRadauRightUnitNodes_one :
    gaussRadauRightUnitNodes 1 0 = 1 / 3 ∧ gaussRadauRightUnitNodes 1 1 = 1 := by
  rw [gaussRadauRightUnitNodes_apply, gaussRadauRightUnitNodes_apply, flgrNode_two.1,
    flgrNode_two.2]
  norm_num

/-- The zero-augmented Radau IIA node vector `Fin (M + 2) → ℝ` prepending `0` before the `M + 1`
unit-interval Radau IIA nodes `gaussRadauRightUnitNodes M`. -/
@[expose] noncomputable def radauIIANodeZero (M : ℕ) : Fin (M + 2) → ℝ :=
  Fin.cons 0 (gaussRadauRightUnitNodes M)

/-- Definitional formula for `radauIIANodeZero`. -/
theorem radauIIANodeZero_def (M : ℕ) :
    radauIIANodeZero M = Fin.cons 0 (gaussRadauRightUnitNodes M) := rfl

/-- Pointwise evaluation formula for `radauIIANodeZero`. -/
@[simp, grind =]
theorem radauIIANodeZero_apply (M : ℕ) (j : Fin (M + 2)) :
    radauIIANodeZero M j = Fin.cons (α := fun _ ↦ ℝ) 0 (gaussRadauRightUnitNodes M) j := rfl

/-- The initial augmented node `radauIIANodeZero M 0` equals `0`. -/
theorem radauIIANodeZero_zero (M : ℕ) : radauIIANodeZero M 0 = 0 := rfl

/-- Successor augmented nodes `radauIIANodeZero M j.succ` coincide with
`gaussRadauRightUnitNodes M j`. -/
theorem radauIIANodeZero_succ (M : ℕ) (j : Fin (M + 1)) :
    radauIIANodeZero M j.succ = gaussRadauRightUnitNodes M j := rfl

/-- The zero-augmented Radau IIA nodes `radauIIANodeZero M` are strictly increasing. -/
theorem strictMono_radauIIANodeZero (M : ℕ) : StrictMono (radauIIANodeZero M) := by
  intro i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · refine Fin.cases (fun hij ↦ absurd hij (lt_irrefl 0)) (fun j' _ ↦ ?_) j
    rw [radauIIANodeZero_zero, radauIIANodeZero_succ]
    exact gaussRadauRightUnitNodes_pos M j'
  · refine Fin.cases (fun hij ↦ absurd hij (not_lt_of_ge (Fin.zero_le _))) (fun j' hij ↦ ?_) j
    rw [radauIIANodeZero_succ, radauIIANodeZero_succ]
    exact strictMono_gaussRadauRightUnitNodes M (Fin.succ_lt_succ_iff.mp hij)

/-- The zero-augmented Radau IIA nodes `radauIIANodeZero M` are pairwise distinct. -/
theorem injective_radauIIANodeZero (M : ℕ) : Function.Injective (radauIIANodeZero M) :=
  (strictMono_radauIIANodeZero M).injective

/-- Every zero-augmented Radau IIA node lies in `[0, 1]`. -/
theorem radauIIANodeZero_mem_Icc (M : ℕ) (j : Fin (M + 2)) :
    radauIIANodeZero M j ∈ Set.Icc (0 : ℝ) 1 := by
  refine Fin.cases (by rw [radauIIANodeZero_zero]; exact ⟨le_rfl, zero_le_one⟩) (fun k ↦ ?_) j
  rw [radauIIANodeZero_succ]
  exact gaussRadauRightUnitNodes_mem_Icc M k

/-- The final zero-augmented Radau IIA node equals `1`. -/
theorem radauIIANodeZero_last (M : ℕ) :
    radauIIANodeZero M (Fin.last (M + 1)) = 1 := by
  rw [← Fin.succ_last, radauIIANodeZero_succ, gaussRadauRightUnitNodes_last]

/-- The `j`-th Radau IIA substep `c_{j+1} - c_j` between consecutive zero-augmented nodes. -/
@[expose] noncomputable def radauIIASubstep (M : ℕ) (j : Fin (M + 1)) : ℝ :=
  radauIIANodeZero M j.succ - radauIIANodeZero M j.castSucc

/-- Definitional formula for `radauIIASubstep`. -/
theorem radauIIASubstep_def (M : ℕ) :
    radauIIASubstep M = fun j ↦ radauIIANodeZero M j.succ - radauIIANodeZero M j.castSucc := rfl

/-- Pointwise evaluation formula for `radauIIASubstep`. -/
@[simp, grind =]
theorem radauIIASubstep_apply (M : ℕ) (j : Fin (M + 1)) :
    radauIIASubstep M j = radauIIANodeZero M j.succ - radauIIANodeZero M j.castSucc := rfl

/-- Every Radau IIA substep is strictly positive. -/
theorem radauIIASubstep_pos (M : ℕ) (j : Fin (M + 1)) : 0 < radauIIASubstep M j :=
  sub_pos.mpr (strictMono_radauIIANodeZero M (Fin.castSucc_lt_succ : j.castSucc < j.succ))

private theorem sum_ite_sub_eq_of_le {E : Type*} [AddCommGroup E] (N : ℕ)
    (F : Fin (N + 1) → E) (hF0 : F 0 = 0) :
    ∀ k : ℕ, ∀ hk : k ≤ N,
      (∑ j : Fin N, if (j : ℕ) < k then F j.succ - F j.castSucc else 0) =
        F ⟨k, Nat.lt_succ_of_le hk⟩
  | 0, _ => by
    simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero]
    exact hF0.symm
  | k + 1, hk => by
    have hkN : k < N := Nat.lt_of_succ_le hk
    have ih := sum_ite_sub_eq_of_le N F hF0 k hkN.le
    let j₀ : Fin N := ⟨k, hkN⟩
    have hsplit :
        (∑ j : Fin N, if (j : ℕ) < k + 1 then F j.succ - F j.castSucc else 0) =
          (∑ j : Fin N, if (j : ℕ) < k then F j.succ - F j.castSucc else 0) +
            (F j₀.succ - F j₀.castSucc) := by
      have hterm : ∀ j : Fin N,
          (if (j : ℕ) < k + 1 then F j.succ - F j.castSucc else 0) =
            (if (j : ℕ) < k then F j.succ - F j.castSucc else 0) +
              (if j = j₀ then F j.succ - F j.castSucc else 0) := fun j ↦ by
        by_cases hj : j = j₀
        · subst hj
          simp [j₀]
        · have hne : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
          have hlt : ((j : ℕ) < k + 1) ↔ ((j : ℕ) < k) := by omega
          simp [hj, hlt]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hsplit, ih]
    have hcast : j₀.castSucc = ⟨k, Nat.lt_succ_of_le hkN.le⟩ := Fin.ext rfl
    have hsucc : j₀.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := Fin.ext rfl
    rw [hcast, hsucc, add_sub_cancel]

/-- Partial sum of `radauIIASubstep M` strictly before `i : Fin (M + 2)` equals
`radauIIANodeZero M i`. -/
theorem sum_radauIIASubstep_lt_eq_nodeZero (M : ℕ) (i : Fin (M + 2)) :
    (∑ j : Fin (M + 1), if (j : ℕ) < (i : ℕ) then radauIIASubstep M j else 0) =
      radauIIANodeZero M i := by
  simpa only [radauIIASubstep_apply] using
    sum_ite_sub_eq_of_le (M + 1) (radauIIANodeZero M) (radauIIANodeZero_zero M) (i : ℕ)
      (Nat.lt_succ_iff.mp i.isLt)

/-- Partial sum of the Radau IIA substeps up to `i : Fin (M + 1)` equals the node
`gaussRadauRightUnitNodes M i`. -/
theorem sum_radauIIASubstep_eq_node (M : ℕ) (i : Fin (M + 1)) :
    ∑ j ∈ Finset.Iic i, radauIIASubstep M j = gaussRadauRightUnitNodes M i := by
  have h := sum_radauIIASubstep_lt_eq_nodeZero M i.succ
  rw [radauIIANodeZero_succ] at h
  rw [← h, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val,
    Fin.val_succ, Nat.lt_succ_iff]

/-- The `(M + 1)` Radau IIA substeps form a partition of `[0, 1]` summing to `1`. -/
theorem sum_radauIIASubstep_eq_one (M : ℕ) :
    ∑ j : Fin (M + 1), radauIIASubstep M j = 1 := by
  have h := sum_radauIIASubstep_eq_node M (Fin.last M)
  have hIic : Finset.Iic (Fin.last M) = Finset.univ := by
    ext j
    simp [Fin.le_last j]
  rw [hIic, gaussRadauRightUnitNodes_last] at h
  exact h

end Quadrature

namespace NumericalAnalysis

/-! ### 2. Anchor-Shifted Remainder, Duhamel Equivalence, and Subinterval Splitting -/

section AnchorDuhamel

variable {ι : Type*} [Fintype ι]

/-- Identity-extracted anchor remainder `f t y + Λ *ᵥ (y₀ - y)` associated with an arbitrary
linear splitting matrix `Λ` and anchor state `y₀`. -/
@[expose] def anchorRemainder (Λ : Matrix ι ι ℝ) (y₀ : ι → ℝ) (f : ℝ → (ι → ℝ) → (ι → ℝ))
    (t : ℝ) (y : ι → ℝ) : ι → ℝ :=
  f t y + Λ *ᵥ (y₀ - y)

/-- Definitional formula for `anchorRemainder`. -/
theorem anchorRemainder_def (Λ : Matrix ι ι ℝ) (y₀ : ι → ℝ) (f : ℝ → (ι → ℝ) → (ι → ℝ)) :
    anchorRemainder Λ y₀ f = fun t y ↦ f t y + Λ *ᵥ (y₀ - y) := rfl

/-- Pointwise evaluation formula for `anchorRemainder`. -/
@[simp, grind =]
theorem anchorRemainder_apply (Λ : Matrix ι ι ℝ) (y₀ : ι → ℝ) (f : ℝ → (ι → ℝ) → (ι → ℝ))
    (t : ℝ) (y : ι → ℝ) :
    anchorRemainder Λ y₀ f t y = f t y + Λ *ᵥ (y₀ - y) := rfl

variable [DecidableEq ι]

private theorem continuous_exp_sub_smul (Z : Matrix ι ι ℝ) (a : ℝ) :
    Continuous fun σ : ℝ ↦ NormedSpace.exp ((a - σ) • Z) := by
  open scoped Matrix.Norms.Operator in
  exact (differentiable_exp_smul_const ℝ Z).continuous.comp (continuous_const.sub continuous_id)

private theorem continuous_exp_sub_smul_mulVec (Z : Matrix ι ι ℝ) (a : ℝ)
    {g : ℝ → ι → ℝ} (hg : Continuous g) :
    Continuous fun s : ℝ ↦ NormedSpace.exp ((a - s) • Z) *ᵥ g s :=
  continuous_pi fun i ↦ continuous_finsetSum _ fun l _ ↦
    ((continuous_exp_sub_smul Z a).matrix_elem i l).mul ((continuous_apply l).comp hg)

private def mulVecCLM (A : Matrix ι ι ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) where
  toLinearMap := Matrix.mulVecLin A
  cont := continuous_pi fun _ ↦
    continuous_finsetSum _ fun l _ ↦ continuous_const.mul (continuous_apply l)

private theorem duhamel_sub_anchorDuhamel_const (Λ : Matrix ι ι ℝ) (τ : ℝ) (v : ι → ℝ) :
    NormedSpace.exp (τ • Λ) *ᵥ v -
        ∫ s in (0 : ℝ)..τ, NormedSpace.exp ((τ - s) • Λ) *ᵥ (Λ *ᵥ v) = v := by
  have hint :
      ∫ s in (0 : ℝ)..τ, NormedSpace.exp ((τ - s) • Λ) *ᵥ (Λ *ᵥ v) =
        τ • (phiSeries 1 (τ • Λ) *ᵥ (Λ *ᵥ v)) := by
    simpa using duhamelMonomialIntegral_eq Λ 0 τ (Λ *ᵥ v)
  have hrec := matrix_phiSeries_succ_mul 0 (τ • Λ)
  have hrec_real : phiSeries 1 (τ • Λ) * (τ • Λ) = NormedSpace.exp (τ • Λ) - 1 := by
    simpa [matrix_phiSeries_zero] using hrec
  have hmul : τ • (phiSeries 1 (τ • Λ) *ᵥ (Λ *ᵥ v)) = NormedSpace.exp (τ • Λ) *ᵥ v - v := by
    calc
      τ • (phiSeries 1 (τ • Λ) *ᵥ (Λ *ᵥ v))
          = (τ • phiSeries 1 (τ • Λ)) *ᵥ (Λ *ᵥ v) := by rw [Matrix.smul_mulVec]
      _ = (phiSeries 1 (τ • Λ) * (τ • Λ)) *ᵥ v := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_smul, Matrix.smul_mul]
      _ = (NormedSpace.exp (τ • Λ) - 1) *ᵥ v := by rw [hrec_real]
      _ = NormedSpace.exp (τ • Λ) *ᵥ v - v := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [hint, hmul]
  abel

private theorem anchorDuhamel_eq_semilinearDuhamel (Λ : Matrix ι ι ℝ)
    {f : ℝ → (ι → ℝ) → (ι → ℝ)} {u : ℝ → ι → ℝ} (hf : Continuous fun s ↦ f s (u s))
    (hu : Continuous u) (t τ : ℝ) :
    NormedSpace.exp (τ • Λ) *ᵥ u t +
        ∫ s in (0 : ℝ)..τ,
          NormedSpace.exp ((τ - s) • Λ) *ᵥ (f (t + s) (u (t + s)) - Λ *ᵥ u (t + s)) =
      u t +
        ∫ s in (0 : ℝ)..τ,
          NormedSpace.exp ((τ - s) • Λ) *ᵥ
            anchorRemainder Λ (u t) f (t + s) (u (t + s)) := by
  have hg1_cont : Continuous fun s : ℝ ↦ f (t + s) (u (t + s)) - Λ *ᵥ u (t + s) := by
    have h1 : Continuous fun s : ℝ ↦ f (t + s) (u (t + s)) :=
      hf.comp (continuous_const.add continuous_id)
    have h2 : Continuous fun s : ℝ ↦ Λ *ᵥ u (t + s) :=
      ((mulVecCLM Λ).continuous.comp hu).comp (continuous_const.add continuous_id)
    exact h1.sub h2
  have hi1 : IntervalIntegrable (fun s : ℝ ↦
      NormedSpace.exp ((τ - s) • Λ) *ᵥ (f (t + s) (u (t + s)) - Λ *ᵥ u (t + s)))
      volume 0 τ := (continuous_exp_sub_smul_mulVec Λ τ hg1_cont).intervalIntegrable 0 τ
  have hi2 : IntervalIntegrable (fun s : ℝ ↦
      NormedSpace.exp ((τ - s) • Λ) *ᵥ (Λ *ᵥ u t)) volume 0 τ :=
    (continuous_exp_sub_smul_mulVec Λ τ continuous_const).intervalIntegrable 0 τ
  have hcongr :
      (fun s : ℝ ↦
          NormedSpace.exp ((τ - s) • Λ) *ᵥ
            anchorRemainder Λ (u t) f (t + s) (u (t + s))) =
        fun s : ℝ ↦
          NormedSpace.exp ((τ - s) • Λ) *ᵥ (f (t + s) (u (t + s)) - Λ *ᵥ u (t + s)) +
            NormedSpace.exp ((τ - s) • Λ) *ᵥ (Λ *ᵥ u t) := by
    ext s i
    have hv : anchorRemainder Λ (u t) f (t + s) (u (t + s)) =
        (f (t + s) (u (t + s)) - Λ *ᵥ u (t + s)) + Λ *ᵥ u t := by
      rw [anchorRemainder_apply, Matrix.mulVec_sub]
      abel
    rw [hv, Matrix.mulVec_add, Pi.add_apply]
  rw [hcongr, intervalIntegral.integral_add hi1 hi2]
  have hadd : NormedSpace.exp (τ • Λ) *ᵥ u t =
      u t + ∫ s in (0 : ℝ)..τ, NormedSpace.exp ((τ - s) • Λ) *ᵥ (Λ *ᵥ u t) :=
    eq_add_of_sub_eq (duhamel_sub_anchorDuhamel_const Λ τ (u t))
  rw [hadd, add_assoc,
    add_comm (∫ s in (0 : ℝ)..τ, NormedSpace.exp ((τ - s) • Λ) *ᵥ (Λ *ᵥ u t))]

/-- **Two-way anchor-shifted Duhamel equivalence**: for any matrix splitting `Λ` and continuous
`s ↦ f s (u s)`, `u` solves `u'(t) = f(t, u(t))` everywhere on `ℝ` if and only if `u` is
continuous and satisfies the anchor-shifted Duhamel identity at every `(t, τ)`. -/
theorem forall_hasDerivAt_iff_anchorDuhamel (Λ : Matrix ι ι ℝ)
    {f : ℝ → (ι → ℝ) → (ι → ℝ)} {u : ℝ → ι → ℝ} (hf : Continuous fun s ↦ f s (u s)) :
    (∀ t : ℝ, HasDerivAt u (f t (u t)) t) ↔
      (Continuous u ∧ ∀ t τ : ℝ,
        u (t + τ) = u t + ∫ s in (0 : ℝ)..τ,
          NormedSpace.exp ((τ - s) • Λ) *ᵥ
            anchorRemainder Λ (u t) f (t + s) (u (t + s))) := by
  let N : ℝ → (ι → ℝ) → (ι → ℝ) := fun s y ↦ f s y - Λ *ᵥ y
  have hode : (∀ t : ℝ, HasDerivAt u (f t (u t)) t) ↔ IsSemilinearMatrixODESolution Λ N u := by
    rw [isSemilinearMatrixODESolution_iff]
    simp [N]
  rw [hode]
  constructor
  · intro hu
    have hu_cont : Continuous u := hu.continuous
    have hN : Continuous fun s ↦ N s (u s) :=
      hf.sub ((mulVecCLM Λ).continuous.comp hu_cont)
    have hduh := (isSemilinearMatrixODESolution_iff_duhamel hN).mp hu
    refine ⟨hduh.1, fun t τ ↦ ?_⟩
    rw [hduh.2 t τ]
    exact anchorDuhamel_eq_semilinearDuhamel Λ hf hu_cont t τ
  · rintro ⟨hu_cont, hduh⟩
    have hN : Continuous fun s ↦ N s (u s) :=
      hf.sub ((mulVecCLM Λ).continuous.comp hu_cont)
    refine (isSemilinearMatrixODESolution_iff_duhamel hN).mpr ⟨hu_cont, fun t τ ↦ ?_⟩
    rw [hduh t τ]
    exact (anchorDuhamel_eq_semilinearDuhamel Λ hf hu_cont t τ).symm

/-- **Unit-interval anchor-Duhamel rescaling**: rescaling `s ↦ s * dt` transforms the anchor-Duhamel
integral over `[0, r * dt]` into `dt` times an integral over `[0, r]` with matrix generator
`dt • Λ`. -/
theorem anchorDuhamel_unitInterval {Λ : Matrix ι ι ℝ} {f : ℝ → (ι → ℝ) → (ι → ℝ)}
    {u : ℝ → ι → ℝ} {t₀ dt r : ℝ}
    (hduh : u (t₀ + r * dt) = u t₀ + ∫ s in (0 : ℝ)..(r * dt),
      NormedSpace.exp ((r * dt - s) • Λ) *ᵥ anchorRemainder Λ (u t₀) f (t₀ + s) (u (t₀ + s))) :
    u (t₀ + r * dt) = u t₀ + dt • ∫ s in (0 : ℝ)..r,
      NormedSpace.exp ((r - s) • (dt • Λ)) *ᵥ
        anchorRemainder Λ (u t₀) f (t₀ + s * dt) (u (t₀ + s * dt)) := by
  by_cases hdt : dt = 0
  · subst hdt
    simp only [mul_zero, add_zero, intervalIntegral.integral_same, zero_smul] at hduh ⊢
  · let g : ℝ → ι → ℝ := fun s ↦
      NormedSpace.exp ((r * dt - s) • Λ) *ᵥ anchorRemainder Λ (u t₀) f (t₀ + s) (u (t₀ + s))
    have hcomp := intervalIntegral.integral_comp_mul_right g hdt (a := (0 : ℝ)) (b := r)
    simp only [zero_mul, mul_comm r dt] at hcomp
    have hcongr :
        (∫ s in (0 : ℝ)..r,
            NormedSpace.exp ((r - s) • (dt • Λ)) *ᵥ
              anchorRemainder Λ (u t₀) f (t₀ + s * dt) (u (t₀ + s * dt))) =
          ∫ s in (0 : ℝ)..r, g (s * dt) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [g]
      rw [smul_smul, sub_mul]
    rw [hduh, hcongr, hcomp, smul_inv_smul₀ hdt, mul_comm dt r]

/-- **Subinterval splitting of matrix Duhamel integrals**: for any node sequence
`c : Fin (M + 1) → ℝ` with `c 0 = 0` and any continuous forcing `h : ℝ → ι → ℝ`, the Duhamel
integral over `[0, c i]` decomposes into semigroup-propagated subinterval integrals over
`[c j, c (j + 1)]` for `j < i`. -/
theorem intervalIntegral_exp_subinterval_split {M : ℕ} {c : Fin (M + 1) → ℝ} (hc0 : c 0 = 0)
    (Z : Matrix ι ι ℝ) {h : ℝ → ι → ℝ} (hh : Continuous h) (i : Fin (M + 1)) :
    ∫ s in (0 : ℝ)..c i, NormedSpace.exp ((c i - s) • Z) *ᵥ h s =
      ∑ j : Fin M,
        if (j : ℕ) < (i : ℕ) then
          NormedSpace.exp ((c i - c j.succ) • Z) *ᵥ
            ∫ s in c j.castSucc..c j.succ, NormedSpace.exp ((c j.succ - s) • Z) *ᵥ h s
        else 0 := by
  let g : ℝ → ι → ℝ := fun s ↦ NormedSpace.exp ((c i - s) • Z) *ᵥ h s
  have hg_cont : Continuous g := continuous_exp_sub_smul_mulVec Z (c i) hh
  let F : Fin (M + 1) → ι → ℝ := fun k ↦ ∫ s in (0 : ℝ)..c k, g s
  have hF0 : F 0 = 0 := by simp [F, hc0]
  have hsub : ∀ j : Fin M, ∫ s in c j.castSucc..c j.succ, g s = F j.succ - F j.castSucc := by
    intro j
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (c 0) (c j.castSucc))
      (hg_cont.intervalIntegrable (μ := volume) (c j.castSucc) (c j.succ))
    rw [hc0] at hadj
    exact eq_sub_of_add_eq' hadj
  have hterm : ∀ j : Fin M,
      NormedSpace.exp ((c i - c j.succ) • Z) *ᵥ
          (∫ s in c j.castSucc..c j.succ, NormedSpace.exp ((c j.succ - s) • Z) *ᵥ h s) =
        F j.succ - F j.castSucc := fun j ↦ by
    have hint_j : IntervalIntegrable (fun s : ℝ ↦ NormedSpace.exp ((c j.succ - s) • Z) *ᵥ h s)
        volume (c j.castSucc) (c j.succ) :=
      (continuous_exp_sub_smul_mulVec Z (c j.succ) hh).intervalIntegrable _ _
    let T := mulVecCLM (NormedSpace.exp ((c i - c j.succ) • Z))
    rw [show NormedSpace.exp ((c i - c j.succ) • Z) *ᵥ
          ∫ s in c j.castSucc..c j.succ, NormedSpace.exp ((c j.succ - s) • Z) *ᵥ h s =
        T (∫ s in c j.castSucc..c j.succ, NormedSpace.exp ((c j.succ - s) • Z) *ᵥ h s) from rfl,
      ← T.intervalIntegral_comp_comm hint_j, ← hsub j]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change NormedSpace.exp ((c i - c j.succ) • Z) *ᵥ
        (NormedSpace.exp ((c j.succ - s) • Z) *ᵥ h s) = g s
    have hcomm : Commute ((c i - c j.succ) • Z) ((c j.succ - s) • Z) :=
      ((Commute.refl Z).smul_left _).smul_right _
    rw [Matrix.mulVec_mulVec, ← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
    simp [g, sub_add_sub_cancel]
  have hsum := Quadrature.sum_ite_sub_eq_of_le M F hF0 (i : ℕ) (Nat.lt_succ_iff.mp i.isLt)
  simpa only [Fin.eta, hterm] using hsum.symm

end AnchorDuhamel

/-! ### 3. Exponential Collocation Matrix Coefficients and Hybrid Block Reduction -/

section ExponentialCollocationMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exponential Runge–Kutta collocation matrix coefficient
`A_{ij}^{\mathrm{exp}}(Z) = \int_0^{c_i} \ell_j(\sigma) \exp((c_i - \sigma) Z)\,d\sigma`,
defined entrywise without exposing `Matrix.Norms.Operator` in the public signature. -/
@[expose] noncomputable def erkMatrixCoeff {M : ℕ} (c : Fin M → ℝ) (Z : Matrix ι ι ℝ)
    (i j : Fin M) : Matrix ι ι ℝ :=
  Matrix.of fun r s ↦
    ∫ σ in (0 : ℝ)..c i,
      (Lagrange.basis Finset.univ c j).eval σ * (NormedSpace.exp ((c i - σ) • Z)) r s

/-- Definitional formula for `erkMatrixCoeff`. -/
theorem erkMatrixCoeff_def {M : ℕ} (c : Fin M → ℝ) (Z : Matrix ι ι ℝ) (i j : Fin M) :
    erkMatrixCoeff c Z i j = Matrix.of fun r s ↦
      ∫ σ in (0 : ℝ)..c i,
        (Lagrange.basis Finset.univ c j).eval σ * (NormedSpace.exp ((c i - σ) • Z)) r s := rfl

/-- Entrywise evaluation formula for `erkMatrixCoeff`. -/
@[simp, grind =]
theorem erkMatrixCoeff_apply {M : ℕ} (c : Fin M → ℝ) (Z : Matrix ι ι ℝ) (i j : Fin M) (r s : ι) :
    erkMatrixCoeff c Z i j r s =
      ∫ σ in (0 : ℝ)..c i,
        (Lagrange.basis Finset.univ c j).eval σ * (NormedSpace.exp ((c i - σ) • Z)) r s := rfl

private theorem intervalIntegrable_lagrangeBasis_smul_exp_mulVec {M : ℕ} (c : Fin M → ℝ)
    (Z : Matrix ι ι ℝ) (i j : Fin M) (v : ι → ℝ) :
    IntervalIntegrable
      (fun σ : ℝ ↦
        (Lagrange.basis Finset.univ c j).eval σ • (NormedSpace.exp ((c i - σ) • Z) *ᵥ v))
      volume 0 (c i) :=
  (((Lagrange.basis Finset.univ c j).continuous).smul
    (continuous_exp_sub_smul_mulVec Z (c i) continuous_const)).intervalIntegrable 0 (c i)

/-- Matrix-vector action of `erkMatrixCoeff` as a Bochner integral in `ι → ℝ`. -/
theorem erkMatrixCoeff_mulVec_eq_integral {M : ℕ} (c : Fin M → ℝ) (Z : Matrix ι ι ℝ)
    (i j : Fin M) (v : ι → ℝ) :
    erkMatrixCoeff c Z i j *ᵥ v =
      ∫ σ in (0 : ℝ)..c i,
        (Lagrange.basis Finset.univ c j).eval σ • (NormedSpace.exp ((c i - σ) • Z) *ᵥ v) := by
  have hint := intervalIntegrable_lagrangeBasis_smul_exp_mulVec c Z i j v
  ext r
  let p : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj r
  have hp := p.intervalIntegral_comp_comm hint
  rw [ContinuousLinearMap.proj_apply] at hp
  rw [← hp, Matrix.mulVec]
  simp only [dotProduct, erkMatrixCoeff_apply]
  have hint_s : ∀ s : ι, IntervalIntegrable
      (fun σ : ℝ ↦ (Lagrange.basis Finset.univ c j).eval σ *
        (NormedSpace.exp ((c i - σ) • Z)) r s * v s) volume 0 (c i) := fun s ↦
    ((((Lagrange.basis Finset.univ c j).continuous).mul
      ((continuous_exp_sub_smul Z (c i)).matrix_elem r s)).mul
        continuous_const).intervalIntegrable 0 (c i)
  simp_rw [← intervalIntegral.integral_mul_const]
  rw [← intervalIntegral.integral_finsetSum fun s _ ↦ hint_s s]
  refine intervalIntegral.integral_congr fun σ _ ↦ ?_
  simp [p, Matrix.mulVec, dotProduct, mul_assoc, Finset.mul_sum]

/-- Exponential Duhamel integration of `Lagrange.nodalReconstruct c g` equals the `erkMatrixCoeff`
weighted sum over stages. -/
theorem sum_erkMatrixCoeff_mulVec_eq_integral {m : ℕ} (c : Fin (m + 1) → ℝ) (Z : Matrix ι ι ℝ)
    (i : Fin (m + 1)) (g : Fin (m + 1) → ι → ℝ) :
    (∑ j : Fin (m + 1), erkMatrixCoeff c Z i j *ᵥ g j) =
      ∫ σ in (0 : ℝ)..c i,
        NormedSpace.exp ((c i - σ) • Z) *ᵥ Lagrange.nodalReconstruct c g σ := by
  simp_rw [erkMatrixCoeff_mulVec_eq_integral]
  rw [← intervalIntegral.integral_finsetSum fun j _ ↦
    intervalIntegrable_lagrangeBasis_smul_exp_mulVec c Z i j (g j)]
  refine intervalIntegral.integral_congr fun σ _ ↦ ?_
  rw [Lagrange.nodalReconstruct_apply, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mulVec_smul]

/-- At `Z = 0`, `erkMatrixCoeff c 0 i j` reduces to the scalar collocation integral times the
identity matrix. -/
theorem erkMatrixCoeff_zero_eq_collocation {M : ℕ} (c : Fin M → ℝ) (i j : Fin M) :
    erkMatrixCoeff c (0 : Matrix ι ι ℝ) i j =
      (∫ σ in (0 : ℝ)..c i, (Lagrange.basis Finset.univ c j).eval σ) • (1 : Matrix ι ι ℝ) := by
  ext r s
  by_cases hrs : r = s
  · subst hrs
    simp [erkMatrixCoeff_apply]
  · simp [erkMatrixCoeff_apply, hrs]

/-- For `M = m + 1`, `erkMatrixCoeff c 0 i j` equals
`(ButcherTableau.collocation c).matrix i j • 1`. -/
theorem erkMatrixCoeff_zero_eq_collocation_smul_one {m : ℕ} (c : Fin (m + 1) → ℝ)
    (i j : Fin (m + 1)) :
    erkMatrixCoeff c (0 : Matrix ι ι ℝ) i j =
      (ButcherTableau.collocation c).matrix i j • (1 : Matrix ι ι ℝ) := by
  rw [erkMatrixCoeff_zero_eq_collocation, ButcherTableau.collocation_matrix_apply]

/-- Block-diagonal preservation for `phiSeries`:
`φ_k(diag(Z₁, Z₂)) = diag(φ_k(Z₁), φ_k(Z₂))`. -/
theorem phiSeries_fromBlocks_diagonal {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (k : ℕ) (Z₁ : Matrix ι₁ ι₁ ℝ) (Z₂ : Matrix ι₂ ι₂ ℝ) :
    phiSeries k (Matrix.fromBlocks Z₁ 0 0 Z₂) =
      Matrix.fromBlocks (phiSeries k Z₁) 0 0 (phiSeries k Z₂) := by
  ext r s
  have hsum := matrix_phiSeries_entry_hasSum k (Matrix.fromBlocks Z₁ 0 0 Z₂) r s
  have hpow : ∀ n : ℕ, (Matrix.fromBlocks Z₁ 0 0 Z₂) ^ n =
      Matrix.fromBlocks (Z₁ ^ n) 0 0 (Z₂ ^ n) := fun n ↦
    Matrix.fromBlocks_diagonal_pow Z₁ Z₂ n
  rcases r with r | r <;> rcases s with s | s
  · have h1 := matrix_phiSeries_entry_hasSum k Z₁ r s
    simp_rw [hpow, Matrix.fromBlocks_apply₁₁] at hsum
    exact hsum.unique h1
  · simp_rw [hpow, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, smul_zero] at hsum
    simpa only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply] using hsum.unique hasSum_zero
  · simp_rw [hpow, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, smul_zero] at hsum
    simpa only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply] using hsum.unique hasSum_zero
  · have h2 := matrix_phiSeries_entry_hasSum k Z₂ r s
    simp_rw [hpow, Matrix.fromBlocks_apply₂₂] at hsum
    exact hsum.unique h2

/-- Block-diagonal preservation for the matrix exponential:
`exp(diag(Z₁, Z₂)) = diag(exp(Z₁), exp(Z₂))`. -/
theorem exp_fromBlocks_diagonal {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (Z₁ : Matrix ι₁ ι₁ ℝ) (Z₂ : Matrix ι₂ ι₂ ℝ) :
    NormedSpace.exp (Matrix.fromBlocks Z₁ 0 0 Z₂) =
      Matrix.fromBlocks (NormedSpace.exp Z₁) 0 0 (NormedSpace.exp Z₂) := by
  rw [← matrix_phiSeries_zero, phiSeries_fromBlocks_diagonal, matrix_phiSeries_zero,
    matrix_phiSeries_zero]

/-- Block-zero exponential reduction: `exp(diag(0, Z₂)) = diag(1, exp(Z₂))`. -/
theorem exp_fromBlocks_zero_left {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (Z₂ : Matrix ι₂ ι₂ ℝ) :
    NormedSpace.exp (Matrix.fromBlocks (0 : Matrix ι₁ ι₁ ℝ) 0 0 Z₂) =
      Matrix.fromBlocks (1 : Matrix ι₁ ι₁ ℝ) 0 0 (NormedSpace.exp Z₂) := by
  rw [exp_fromBlocks_diagonal, NormedSpace.exp_zero]

/-- Block-zero $\varphi$-series reduction:
`φ_k(diag(0, Z₂)) = diag((k!)⁻¹ • 1, φ_k(Z₂))`. -/
theorem phiSeries_fromBlocks_zero_left {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (k : ℕ) (Z₂ : Matrix ι₂ ι₂ ℝ) :
    phiSeries k (Matrix.fromBlocks (0 : Matrix ι₁ ι₁ ℝ) 0 0 Z₂) =
      Matrix.fromBlocks (((k.factorial : ℝ)⁻¹) • (1 : Matrix ι₁ ι₁ ℝ)) 0 0 (phiSeries k Z₂) := by
  rw [phiSeries_fromBlocks_diagonal, matrix_phiSeries_apply_zero,
    ← inv_natCast_smul_eq ℝ ℚ k.factorial (1 : Matrix ι₁ ι₁ ℝ)]

/-- Block-diagonal reduction of `erkMatrixCoeff`:
`A_{ij}^{\mathrm{exp}}(diag(Z₁, Z₂)) = diag(A_{ij}^{\mathrm{exp}}(Z₁), A_{ij}^{\mathrm{exp}}(Z₂))`.
-/
theorem erkMatrixCoeff_fromBlocks_diagonal {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {M : ℕ} (c : Fin M → ℝ) (Z₁ : Matrix ι₁ ι₁ ℝ)
    (Z₂ : Matrix ι₂ ι₂ ℝ) (i j : Fin M) :
    erkMatrixCoeff c (Matrix.fromBlocks Z₁ 0 0 Z₂) i j =
      Matrix.fromBlocks (erkMatrixCoeff c Z₁ i j) 0 0 (erkMatrixCoeff c Z₂ i j) := by
  ext r s
  have hexp : ∀ σ : ℝ,
      NormedSpace.exp ((c i - σ) • Matrix.fromBlocks Z₁ 0 0 Z₂) =
        Matrix.fromBlocks (NormedSpace.exp ((c i - σ) • Z₁)) 0 0
          (NormedSpace.exp ((c i - σ) • Z₂)) := fun σ ↦ by
    simp_rw [Matrix.fromBlocks_smul, smul_zero, exp_fromBlocks_diagonal]
  rcases r with r | r <;> rcases s with s | s <;> simp [erkMatrixCoeff_apply, hexp]

/-- Hybrid block-zero reduction of `erkMatrixCoeff`: the non-stiff (`Z₁ = 0`) block reduces to the
classical collocation scalar weight times `1`, while the stiff (`Z₂`) block remains
`erkMatrixCoeff c Z₂ i j`. -/
theorem erkMatrixCoeff_fromBlocks_zero_left {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {M : ℕ} (c : Fin M → ℝ) (Z₂ : Matrix ι₂ ι₂ ℝ)
    (i j : Fin M) :
    erkMatrixCoeff c (Matrix.fromBlocks (0 : Matrix ι₁ ι₁ ℝ) 0 0 Z₂) i j =
      Matrix.fromBlocks
        ((∫ σ in (0 : ℝ)..c i, (Lagrange.basis Finset.univ c j).eval σ) • (1 : Matrix ι₁ ι₁ ℝ))
        0 0 (erkMatrixCoeff c Z₂ i j) := by
  rw [erkMatrixCoeff_fromBlocks_diagonal, erkMatrixCoeff_zero_eq_collocation]

/-- For `M = m + 1`, the hybrid block-zero reduction places
`(ButcherTableau.collocation c).matrix i j • 1` in the upper-left block. -/
theorem erkMatrixCoeff_fromBlocks_zero_left_eq_collocation {ι₁ ι₂ : Type*} [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] {m : ℕ} (c : Fin (m + 1) → ℝ)
    (Z₂ : Matrix ι₂ ι₂ ℝ) (i j : Fin (m + 1)) :
    erkMatrixCoeff c (Matrix.fromBlocks (0 : Matrix ι₁ ι₁ ℝ) 0 0 Z₂) i j =
      Matrix.fromBlocks
        ((ButcherTableau.collocation c).matrix i j • (1 : Matrix ι₁ ι₁ ℝ))
        0 0 (erkMatrixCoeff c Z₂ i j) := by
  rw [erkMatrixCoeff_fromBlocks_zero_left, ButcherTableau.collocation_matrix_apply]

end ExponentialCollocationMatrix

/-! ### 4. Fornberg Origin Weights and $\varphi_k$ Matrix Coefficient Identity -/

section FornbergPhiExpansion

/-- Fornberg finite-difference weight at the origin for the `k`-th derivative on collocation nodes
`c : Fin M → ℝ`, defined as the `k`-th derivative at `0` of the `j`-th cardinal Lagrange
polynomial: `w_{k,j} = \ell_j^{(k)}(0)`. -/
@[expose] noncomputable def fornbergOriginWeight {M : ℕ} (c : Fin M → ℝ) (k : ℕ)
    (j : Fin M) : ℝ :=
  (Polynomial.derivative^[k] (Lagrange.basis Finset.univ c j)).eval 0

/-- Definitional formula for `fornbergOriginWeight`. -/
theorem fornbergOriginWeight_def {M : ℕ} (c : Fin M → ℝ) (k : ℕ) :
    fornbergOriginWeight c k = fun j ↦
      (Polynomial.derivative^[k] (Lagrange.basis Finset.univ c j)).eval 0 := rfl

/-- Pointwise evaluation formula for `fornbergOriginWeight`. -/
@[simp, grind =]
theorem fornbergOriginWeight_apply {M : ℕ} (c : Fin M → ℝ) (k : ℕ) (j : Fin M) :
    fornbergOriginWeight c k j =
      (Polynomial.derivative^[k] (Lagrange.basis Finset.univ c j)).eval 0 := rfl

/-- Exact origin-derivative reconstruction: for pairwise distinct nodes `c : Fin M → ℝ` and every
polynomial `p : ℝ[X]` of degree `< M`, the `k`-th derivative `p^{(k)}(0)` equals the Fornberg
weighted sum `∑ j, fornbergOriginWeight c k j * p.eval (c j)`. -/
theorem sum_fornbergOriginWeight_mul_eval_eq {M : ℕ} {c : Fin M → ℝ}
    (hc : Function.Injective c) {p : ℝ[X]} (hp : p.natDegree < M) (k : ℕ) :
    (Polynomial.derivative^[k] p).eval 0 =
      ∑ j : Fin M, fornbergOriginWeight c k j * p.eval (c j) := by
  have hdeg : p.degree < (Finset.univ : Finset (Fin M)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hp)
  have hinterp :
      ∑ j : Fin M, Polynomial.C (p.eval (c j)) * Lagrange.basis Finset.univ c j = p := by
    simpa only [Lagrange.interpolate_apply] using (Lagrange.eq_interpolate hc.injOn hdeg).symm
  have hderiv := congrArg (Polynomial.derivative^[k]) hinterp
  rw [Polynomial.iterate_derivative_sum] at hderiv
  have heval := congrArg (Polynomial.eval 0) hderiv.symm
  rw [Polynomial.eval_finsetSum] at heval
  refine heval.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Polynomial.iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    fornbergOriginWeight_apply, mul_comm]

/-- Exact finite Taylor expansion of cardinal Lagrange basis polynomials around `0` in terms of
`fornbergOriginWeight`: for injective `c : Fin M → ℝ` and `j : Fin M`,
`\ell_j(s) = \sum_{k=0}^{M-1} \frac{s^k}{k!} w_{k,j}`. -/
theorem eval_lagrangeBasis_eq_sum_fornbergOriginWeight {M : ℕ} {c : Fin M → ℝ}
    (hc : Function.Injective c) (j : Fin M) (s : ℝ) :
    (Lagrange.basis Finset.univ c j).eval s =
      ∑ k : Fin M, (s ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) *
        fornbergOriginWeight c (k : ℕ) j := by
  let L : ℝ[X] := Lagrange.basis Finset.univ c j
  have hLdeg : L.natDegree < M := by
    rw [show L = Lagrange.basis Finset.univ c j from rfl,
      Lagrange.natDegree_basis hc.injOn (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    exact Nat.sub_lt (Fin.pos j) zero_lt_one
  have hsum : L = ∑ k ∈ Finset.range M, Polynomial.monomial k (L.coeff k) :=
    Polynomial.as_sum_range' L M hLdeg
  have hev := congrArg (Polynomial.eval s) hsum
  rw [Polynomial.eval_finsetSum, ← Fin.sum_univ_eq_sum_range] at hev
  refine hev.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hcoeff := Polynomial.coeff_iterate_derivative L 0 (k := (k : ℕ))
  rw [zero_add, Nat.descFactorial_self, nsmul_eq_mul, Polynomial.coeff_zero_eq_eval_zero] at hcoeff
  have hkf : (((k : ℕ).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (k : ℕ).factorial_ne_zero
  have hLcoeff : L.coeff (k : ℕ) =
      fornbergOriginWeight c (k : ℕ) j / ((k : ℕ).factorial : ℝ) := by
    rw [fornbergOriginWeight_apply, hcoeff]
    field_simp
  rw [Polynomial.eval_monomial, hLcoeff]
  ring

open scoped Matrix.Norms.Operator in
private theorem erkMatrixCoeff_eq_sum_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} {c : Fin M → ℝ} (hc : Function.Injective c) (Z : Matrix ι ι ℝ)
    (i j : Fin M) (hci : c i ≠ 0) :
    erkMatrixCoeff c Z i j =
      ∑ k : Fin M, (c i ^ ((k : ℕ) + 1) * fornbergOriginWeight c (k : ℕ) j) •
        phiSeries ((k : ℕ) + 1) (c i • Z) := by
  -- Step 1: Lift the entrywise integral defining `erkMatrixCoeff` to a matrix-valued integral.
  let _ : ENormedAddMonoid (Matrix ι ι ℝ) := NormedAddGroup.toENormedAddMonoid
  have hint_mat : IntervalIntegrable
      (fun σ : ℝ ↦ (Lagrange.basis Finset.univ c j).eval σ • NormedSpace.exp ((c i - σ) • Z))
      volume 0 (c i) :=
    (((Lagrange.basis Finset.univ c j).continuous).smul
      (continuous_exp_sub_smul Z (c i))).intervalIntegrable 0 (c i)
  have hmat : erkMatrixCoeff c Z i j =
      ∫ σ in (0 : ℝ)..c i,
        (Lagrange.basis Finset.univ c j).eval σ • NormedSpace.exp ((c i - σ) • Z) := by
    ext r s
    let e : Matrix ι ι ℝ →L[ℝ] ℝ :=
      { toLinearMap :=
          { toFun := fun A ↦ A r s
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        cont := continuous_id.matrix_elem r s }
    have he := e.intervalIntegral_comp_comm hint_mat
    change ∫ σ in (0 : ℝ)..c i,
        ((Lagrange.basis Finset.univ c j).eval σ • NormedSpace.exp ((c i - σ) • Z)) r s =
      (∫ σ in (0 : ℝ)..c i,
        (Lagrange.basis Finset.univ c j).eval σ • NormedSpace.exp ((c i - σ) • Z)) r s at he
    rw [erkMatrixCoeff_apply, ← he]
    rfl
  -- Step 2: Expand `Lagrange.basis` around `0` and commute finite summation with integration.
  have hfun :
      (fun σ : ℝ ↦
          (Lagrange.basis Finset.univ c j).eval σ • NormedSpace.exp ((c i - σ) • Z)) =
        fun σ : ℝ ↦
          ∑ k : Fin M,
            ((σ ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) * fornbergOriginWeight c (k : ℕ) j) •
              NormedSpace.exp ((c i - σ) • Z) := by
    ext σ r s
    rw [eval_lagrangeBasis_eq_sum_fornbergOriginWeight hc j σ, Finset.sum_smul]
  have hint : ∀ k : Fin M, IntervalIntegrable
      (fun σ : ℝ ↦
        ((σ ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) * fornbergOriginWeight c (k : ℕ) j) •
          NormedSpace.exp ((c i - σ) • Z))
      volume 0 (c i) := fun k ↦
    ((((continuous_pow (k : ℕ)).div_const _).mul continuous_const).smul
      (continuous_exp_sub_smul Z (c i))).intervalIntegrable 0 (c i)
  rw [hmat, hfun, intervalIntegral.integral_finsetSum fun k _ ↦ hint k]
  -- Step 3: Rescale `σ = c i * θ` on `[0, 1]` to match `phiSeries ((k : ℕ) + 1) (c i • Z)`.
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let g : ℝ → Matrix ι ι ℝ := fun σ ↦
    ((σ ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) * fornbergOriginWeight c (k : ℕ) j) •
      NormedSpace.exp ((c i - σ) • Z)
  have hcomp := intervalIntegral.integral_comp_mul_left g (a := (0 : ℝ)) (b := (1 : ℝ)) hci
  simp only [mul_zero, mul_one] at hcomp
  have hsubst :
      ∫ σ in (0 : ℝ)..c i, g σ =
        c i • ∫ θ in (0 : ℝ)..1, g (c i * θ) := by
    rw [hcomp, smul_inv_smul₀ hci]
  have hg_eq : (fun θ : ℝ ↦ g (c i * θ)) = fun θ : ℝ ↦
      (c i ^ (k : ℕ) * fornbergOriginWeight c (k : ℕ) j) •
        (((θ ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) •
          NormedSpace.exp ((1 - θ) • (c i • Z)))) := by
    ext θ r s
    simp only [g, Matrix.smul_apply, smul_eq_mul]
    rw [show (1 - θ) • (c i • Z) = (c i - c i * θ) • Z by rw [smul_smul]; ring_nf]
    rw [mul_pow]
    ring
  have hphi :
      (∫ θ in (0 : ℝ)..1,
          (θ ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) • NormedSpace.exp ((1 - θ) • (c i • Z))) =
        phiSeries ((k : ℕ) + 1) (c i • Z) :=
    (phiSeries_succ_eq_integral (k : ℕ) (c i • Z)).symm
  rw [hsubst, hg_eq, intervalIntegral.integral_smul, hphi, smul_smul,
    show c i * (c i ^ (k : ℕ) * fornbergOriginWeight c (k : ℕ) j) =
      c i ^ ((k : ℕ) + 1) * fornbergOriginWeight c (k : ℕ) j by rw [pow_succ']; ring]

/-- **Exact $\varphi_k$ representation of exponential collocation coefficients**: for pairwise
distinct nodes `c : Fin M → ℝ` and any matrix `Z : Matrix ι ι ℝ`,
`erkMatrixCoeff c Z i j = ∑ k, (c i ^ (k + 1) * fornbergOriginWeight c k j) • φ_{k+1}(c i • Z)`.
-/
theorem erkMatrixCoeff_eq_sum_fornbergOriginWeight_phiSeries {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : ℕ} {c : Fin M → ℝ} (hc : Function.Injective c) (Z : Matrix ι ι ℝ)
    (i j : Fin M) :
    erkMatrixCoeff c Z i j =
      ∑ k : Fin M, (c i ^ ((k : ℕ) + 1) * fornbergOriginWeight c (k : ℕ) j) •
        phiSeries ((k : ℕ) + 1) (c i • Z) := by
  by_cases hci : c i = 0
  · ext r s
    simp [erkMatrixCoeff_apply, hci, zero_pow (Nat.succ_ne_zero _)]
  · exact erkMatrixCoeff_eq_sum_aux hc Z i j hci

/-- Vector-level exponential collocation expansion via Fornberg origin weights and $\varphi_k$
series. -/
theorem sum_erkMatrixCoeff_mulVec_eq_sum_phiSeries {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {c : Fin (m + 1) → ℝ} (hc : Function.Injective c) (Z : Matrix ι ι ℝ)
    (i : Fin (m + 1)) (g : Fin (m + 1) → ι → ℝ) :
    (∑ j : Fin (m + 1), erkMatrixCoeff c Z i j *ᵥ g j) =
      ∑ k : Fin (m + 1),
        (c i ^ ((k : ℕ) + 1)) • (phiSeries ((k : ℕ) + 1) (c i • Z) *ᵥ
          ∑ j : Fin (m + 1), fornbergOriginWeight c (k : ℕ) j • g j) := by
  simp_rw [erkMatrixCoeff_eq_sum_fornbergOriginWeight_phiSeries hc Z i]
  have hterm : ∀ j : Fin (m + 1),
      (∑ k : Fin (m + 1),
          (c i ^ ((k : ℕ) + 1) * fornbergOriginWeight c (k : ℕ) j) •
            phiSeries ((k : ℕ) + 1) (c i • Z)) *ᵥ g j =
        ∑ k : Fin (m + 1),
          (c i ^ ((k : ℕ) + 1)) • (phiSeries ((k : ℕ) + 1) (c i • Z) *ᵥ
            (fornbergOriginWeight c (k : ℕ) j • g j)) := fun j ↦ by
    rw [Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mulVec_sum, Finset.smul_sum]

/-- Concrete `1`-stage Radau IIA exponential collocation coefficient equals `phiSeries 1 Z`. -/
theorem erkMatrixCoeff_radauIIA_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z : Matrix ι ι ℝ) :
    erkMatrixCoeff (Quadrature.gaussRadauRightUnitNodes 0) Z 0 0 = phiSeries 1 Z := by
  rw [erkMatrixCoeff_eq_sum_fornbergOriginWeight_phiSeries
    (Quadrature.injective_gaussRadauRightUnitNodes 0) Z 0 0, Fin.sum_univ_one]
  have hw0 : fornbergOriginWeight (Quadrature.gaussRadauRightUnitNodes 0) 0 0 = 1 := by
    rw [fornbergOriginWeight_apply, Function.iterate_zero, id_eq,
      show (Finset.univ : Finset (Fin 1)) = {0} from rfl, Lagrange.basis_singleton,
      Polynomial.eval_one]
  simp only [Fin.val_zero]
  rw [Quadrature.gaussRadauRightUnitNodes_zero_zero, hw0]
  simp

/-- Concrete `2`-stage Radau IIA Fornberg origin weights at nodes `1 / 3` and `1`:
`w_{0,0} = 3 / 2`, `w_{0,1} = -1 / 2`, `w_{1,0} = -3 / 2`, and `w_{1,1} = 3 / 2`. -/
theorem fornbergOriginWeight_radauIIA_two :
    fornbergOriginWeight (Quadrature.gaussRadauRightUnitNodes 1) 0 0 = 3 / 2 ∧
      fornbergOriginWeight (Quadrature.gaussRadauRightUnitNodes 1) 0 1 = -1 / 2 ∧
      fornbergOriginWeight (Quadrature.gaussRadauRightUnitNodes 1) 1 0 = -3 / 2 ∧
      fornbergOriginWeight (Quadrature.gaussRadauRightUnitNodes 1) 1 1 = 3 / 2 := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hb0 : Lagrange.basis Finset.univ (Quadrature.gaussRadauRightUnitNodes 1) 0 =
      Polynomial.C (-3 / 2 : ℝ) * (Polynomial.X - Polynomial.C (1 : ℝ)) := by
    rw [huniv, Lagrange.basis_pair_left (by decide), Lagrange.basisDivisor,
      Quadrature.gaussRadauRightUnitNodes_one.1, Quadrature.gaussRadauRightUnitNodes_one.2]
    congr 2
    norm_num
  have hb1 : Lagrange.basis Finset.univ (Quadrature.gaussRadauRightUnitNodes 1) 1 =
      Polynomial.C (3 / 2 : ℝ) * (Polynomial.X - Polynomial.C (1 / 3 : ℝ)) := by
    rw [huniv, Lagrange.basis_pair_right (by decide), Lagrange.basisDivisor,
      Quadrature.gaussRadauRightUnitNodes_one.1, Quadrature.gaussRadauRightUnitNodes_one.2]
    congr 2
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fornbergOriginWeight_apply, Function.iterate_zero, id_eq, hb0]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    norm_num
  · rw [fornbergOriginWeight_apply, Function.iterate_zero, id_eq, hb1]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    norm_num
  · rw [fornbergOriginWeight_apply, Function.iterate_one, hb0, Polynomial.derivative_C_mul,
      Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      mul_one, Polynomial.eval_C]
  · rw [fornbergOriginWeight_apply, Function.iterate_one, hb1, Polynomial.derivative_C_mul,
      Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      mul_one, Polynomial.eval_C]

/-- Stiffness separation witness: for any nonempty finite index type `ι`, there exists `Z ≠ 0`
such that the exponential collocation matrix
`erkMatrixCoeff (gaussRadauRightUnitNodes 0) Z 0 0` differs from the classical collocation matrix
`(ButcherTableau.collocation (gaussRadauRightUnitNodes 0)).matrix 0 0 • 1` (which equals
`erkMatrixCoeff (gaussRadauRightUnitNodes 0) 0 0 0`). -/
theorem exists_erkMatrixCoeff_ne_collocation {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] :
    ∃ Z : Matrix ι ι ℝ, Z ≠ 0 ∧
      erkMatrixCoeff (Quadrature.gaussRadauRightUnitNodes 0) Z 0 0 ≠
        (ButcherTableau.collocation (Quadrature.gaussRadauRightUnitNodes 0)).matrix 0 0 •
          (1 : Matrix ι ι ℝ) := by
  refine ⟨(1 : Matrix ι ι ℝ), one_ne_zero, ?_⟩
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have hcol :
      (ButcherTableau.collocation (Quadrature.gaussRadauRightUnitNodes 0)).matrix 0 0 = 1 := by
    rw [ButcherTableau.collocation_matrix_apply, Quadrature.gaussRadauRightUnitNodes_zero_zero,
      show (Finset.univ : Finset (Fin 1)) = {0} from rfl, Lagrange.basis_singleton]
    simp
  have hLHS : erkMatrixCoeff (Quadrature.gaussRadauRightUnitNodes 0) (1 : Matrix ι ι ℝ) 0 0 =
      phiSeries 1 (1 : Matrix ι ι ℝ) := erkMatrixCoeff_radauIIA_one (1 : Matrix ι ι ℝ)
  have hhas := matrix_phiSeries_entry_hasSum 1 (1 : Matrix ι ι ℝ) i₀ i₀
  have hterm : ∀ k : ℕ,
      (((k + 1).factorial : ℚ)⁻¹) • ((1 : Matrix ι ι ℝ) ^ k) i₀ i₀ =
        (((k + 1).factorial : ℝ)⁻¹) := fun k ↦ by
    rw [one_pow, Matrix.one_apply_eq, Rat.smul_def, mul_one, Rat.cast_inv, Rat.cast_natCast]
  simp_rw [hterm] at hhas
  have hge : (3 / 2 : ℝ) ≤ phiSeries 1 (1 : Matrix ι ι ℝ) i₀ i₀ := by
    have hsum_le := hhas.summable.sum_le_tsum (Finset.range 2)
      (fun k _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [hhas.tsum_eq] at hsum_le
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum_le
    exact hsum_le
  intro heq
  have hentry := congrArg (fun M : Matrix ι ι ℝ ↦ M i₀ i₀) heq
  rw [hLHS, hcol, one_smul, Matrix.one_apply_eq] at hentry
  linarith

end FornbergPhiExpansion

end NumericalAnalysis
