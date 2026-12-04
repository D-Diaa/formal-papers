/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Optimization.Control.Riccati.ContinuousAlgebraic
public import PaperLib.Optimization.Control.Riccati.ContinuousExistence
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.ODE.ExistUnique
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Continuous-Time Linear-Quadratic Regulator (LQR) and Differential Riccati Theory

Continuous-time finite-horizon and infinite-horizon linear-quadratic regulator (LQR) setup and
differential Riccati theory over `ℝ` for arbitrary finite index types under standard Lean axioms
(optimality and uniqueness live in `PaperLib.Optimization.Control.FiniteHorizonLQR` and
`PaperLib.Optimization.Control.InfiniteHorizonLQR`):

1. **LQR Problem Structure and Bridges**: `Optimization.LQRProblem`, stage and horizon cost
   functionals (`Optimization.lqrStageCost`, `Optimization.finiteHorizonLQRCost`,
   `Optimization.infiniteHorizonLQRCost`), and bridges to `Matrix.careResidual`,
   `Matrix.careGain`, `Matrix.careClosedLoop`, `Matrix.IsContinuousARE`,
   `Matrix.IsStabilizingCARE`, `Matrix.IsContinuousStabilizable`, `Matrix.IsContinuousDetectable`,
   and `Matrix.IsHurwitzStable`.
2. **Global Finite-Horizon DRE Existence and Non-Blow-Up**: backward Hamiltonian flow
   `exp ((t - T) • H)` solving the linear Hamiltonian Radon system (`hasDerivAt_radonX`,
   `hasDerivAt_radonY`), global invertibility of `X(t)` for all `t ≤ T` via the Hamiltonian energy
   identity, and global symmetric PSD solution `P(t) = Y(t) * (X(t))⁻¹` solving
   `LQRProblem.IsDifferentialRiccatiSolOn` on `Set.Iic T`.
3. **Scalar 1D DRE Exact Non-Blow-Up Witnesses**: concrete `1 × 1` LQR instances with constant
   (`S_T = 1`, `P(t) ≡ 1`) and hyperbolic tangent (`S_T = 0`, `P(t) = tanh (T - t)`) global
   Riccati solutions on `[0, T]`.

## Main declarations

- `Optimization.LQRProblem`, `Optimization.lqrStageCost`, `Optimization.finiteHorizonLQRCost`,
  `Optimization.infiniteHorizonLQRCost`, `Optimization.LQRProblem.careResidual`,
  `Optimization.LQRProblem.gain`, `Optimization.LQRProblem.closedLoop`,
  `Optimization.LQRProblem.IsCARE`, `Optimization.LQRProblem.IsStabilizingCARE`,
  `Optimization.LQRProblem.IsStabilizable`, `Optimization.LQRProblem.IsDetectable`,
  `Optimization.LQRProblem.IsObservable`.
- `Optimization.LQRProblem.IsDifferentialRiccatiSolOn`,
  `Optimization.LQRProblem.hamiltonian`, `Optimization.LQRProblem.radonFlow`,
  `Optimization.LQRProblem.radonX`, `Optimization.LQRProblem.radonY`,
  `Optimization.LQRProblem.hasDerivAt_radonX`, `Optimization.LQRProblem.hasDerivAt_radonY`,
  `Optimization.LQRProblem.hasDerivWithinAt_radonX`,
  `Optimization.LQRProblem.hasDerivWithinAt_radonY`,
  `Optimization.LQRProblem.isUnit_radonX_of_le`, `Optimization.LQRProblem.riccatiSol`,
  `Optimization.LQRProblem.hasDerivAt_riccatiSol_of_le`,
  `Optimization.LQRProblem.isDifferentialRiccatiSolOn_riccatiSol`,
  `Optimization.LQRProblem.posSemidef_riccatiSol_of_le`,
  `Optimization.LQRProblem.eqOn_Icc_riccatiSol_of_isDifferentialRiccatiSolOn`.
- `Optimization.scalarUnitTerminalLQR`, `Optimization.scalarZeroTerminalLQR`,
  `Optimization.riccatiSol_scalarUnitTerminalLQR_eq`,
  `Optimization.riccatiSol_scalarZeroTerminalLQR_eq`.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Optimization

/-! ### Private Matrix Calculus and Linear Factorization Helpers -/

section PrivateHelpers

private lemma posSemidef_quad_nonneg {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) (v : n → ℝ) : 0 ≤ v ⬝ᵥ (M *ᵥ v) := by
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg v

private lemma posDef_quad_eq_zero_iff {m : Type*} [Fintype m] {R : Matrix m m ℝ}
    (hR : R.PosDef) (v : m → ℝ) : v ⬝ᵥ (R *ᵥ v) = 0 ↔ v = 0 :=
  ⟨fun h ↦ hR.mulVec_injective
    (by simpa using hR.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)),
    fun h ↦ by simp [h]⟩

private lemma dotProduct_mulVec_symm {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    (x y : n → ℝ) : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← hM.eq, Matrix.vecMul_transpose, dotProduct_comm, hM.eq]

private lemma transpose_mulVec_dotProduct {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n m ℝ) (x : n → ℝ) (y : m → ℝ) : (Mᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]

private lemma hasDerivAt_dotProduct {n : Type*} [Fintype n] {f g : ℝ → n → ℝ} {df dg : n → ℝ}
    {t : ℝ} (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun τ ↦ f τ ⬝ᵥ g τ) (df ⬝ᵥ g t + f t ⬝ᵥ dg) t := by
  simpa only [dotProduct, Pi.mul_apply, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp hf i).mul (hasDerivAt_pi.mp hg i)

open scoped Matrix.Norms.Operator in
private noncomputable def evalLinftyCLM {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n) :
    Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun (A : Matrix m n ℝ) ↦ A i j,
       map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : Matrix m n ℝ →ₗ[ℝ] ℝ) 1
    (fun A ↦ by
      change |A i j| ≤ 1 * ‖A‖
      rw [one_mul, ← Real.norm_eq_abs]
      exact Matrix.norm_apply_le_linfty_opNorm A i j)

private lemma hasDerivAt_matrix_entry {m n : Type*} [Finite m] [Finite n]
    {X : ℝ → Matrix m n ℝ} {X' : Matrix m n ℝ} {t : ℝ}
    (h : HasDerivAt X X' t) (i : m) (j : n) :
    HasDerivAt (fun s ↦ X s i j) (X' i j) t := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  open scoped Matrix.Norms.Operator in
  exact (evalLinftyCLM i j).hasFDerivAt.comp_hasDerivAt t h

private lemma hasDerivWithinAt_linfty_of_entry {m n : Type*} [Finite m] [Finite n]
    {X : ℝ → Matrix m n ℝ} {X' : Matrix m n ℝ} {S : Set ℝ}
    {t : ℝ} (h : ∀ i j, HasDerivWithinAt (fun s ↦ X s i j) (X' i j) S t) :
    HasDerivWithinAt X X' S t := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  open scoped Matrix.Norms.Operator in
  have hd : HasDerivWithinAt (fun s ↦ ∑ i, ∑ j, X s i j • Matrix.single i j (1 : ℝ))
      (∑ i, ∑ j, X' i j • Matrix.single i j (1 : ℝ)) S t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦
      (h i j).smul_const (Matrix.single i j (1 : ℝ))
  have hsum : ∀ M : Matrix m n ℝ, (∑ i, ∑ j, M i j • Matrix.single i j (1 : ℝ)) = M := fun M ↦ by
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using
      (Matrix.matrix_eq_sum_single M).symm
  simpa only [hsum] using hd

open scoped Matrix.Norms.Operator in
private lemma hasDerivWithinAt_linfty_of_entry' {m n : Type*} [Finite m] [Finite n]
    {X : ℝ → Matrix m n ℝ} {X' : Matrix m n ℝ} {S : Set ℝ}
    {t : ℝ} (h : ∀ i j, HasDerivWithinAt (fun s ↦ X s i j) (X' i j) S t) :
    HasDerivWithinAt X X' S t := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  have hd : HasDerivWithinAt (fun s ↦ ∑ i, ∑ j, X s i j • Matrix.single i j (1 : ℝ))
      (∑ i, ∑ j, X' i j • Matrix.single i j (1 : ℝ)) S t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦
      (h i j).smul_const (Matrix.single i j (1 : ℝ))
  have hsum : ∀ M : Matrix m n ℝ, (∑ i, ∑ j, M i j • Matrix.single i j (1 : ℝ)) = M := fun M ↦ by
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using
      (Matrix.matrix_eq_sum_single M).symm
  simpa only [hsum] using hd

private lemma hasDerivWithinAt_univ_tvs {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousSMul ℝ F] {f : ℝ → F} {f' : F} {t : ℝ} :
    HasDerivWithinAt f f' Set.univ t ↔ HasDerivAt f f' t := by
  simp only [HasDerivWithinAt, HasDerivAt, nhdsWithin_univ]

private lemma hasDerivAt_matrix_of_entry {m n : Type*} [Finite m] [Finite n]
    {X : ℝ → Matrix m n ℝ} {X' : Matrix m n ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun s ↦ X s i j) (X' i j) t) :
    HasDerivAt X X' t := by
  rw [← hasDerivWithinAt_univ_tvs]
  exact hasDerivWithinAt_linfty_of_entry fun i j ↦ (h i j).hasDerivWithinAt

private lemma hasDerivAt_pi_of_linfty {m n : Type*} [Finite m] [Finite n]
    {X : ℝ → Matrix m n ℝ} {X' : Matrix m n ℝ} {t : ℝ}
    (h : HasDerivWithinAt X X' Set.univ t) :
    HasDerivAt X X' t := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  refine hasDerivAt_matrix_of_entry fun i j ↦ ?_
  rw [← hasDerivWithinAt_univ]
  open scoped Matrix.Norms.Operator in
  exact (evalLinftyCLM i j).hasFDerivAt.comp_hasDerivWithinAt t h

open scoped Matrix.Norms.Operator in
private lemma hasDerivWithinAt_matrix_inv {n : Type*} [Fintype n] [DecidableEq n]
    {X : ℝ → Matrix n n ℝ} {X' : Matrix n n ℝ} {I : Set ℝ} {t : ℝ}
    (hX : HasDerivWithinAt X X' I t) (hXu : IsUnit (X t)) :
    HasDerivWithinAt (fun s ↦ (X s)⁻¹) (-(X t)⁻¹ * X' * (X t)⁻¹) I t := by
  rw [show (fun s ↦ (X s)⁻¹) = Ring.inverse ∘ X from
    funext fun s ↦ Matrix.nonsing_inv_eq_ringInverse (X s)]
  obtain ⟨u, hu⟩ := hXu
  have hF : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) (↑u⁻¹) (↑u⁻¹)) (X t) :=
    hu ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hval : ((u⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) = (X t)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  refine (hF.comp_hasDerivWithinAt t hX).congr_deriv ?_
  simp only [FunLike.coe_neg, Pi.neg_apply, ContinuousLinearMap.mulLeftRight_apply, hval, neg_mul]

private lemma hasDerivAt_matrix_mulVec {n m : Type*} [Finite n] [Fintype m]
    {A : ℝ → Matrix n m ℝ} {A' : Matrix n m ℝ} {v : ℝ → m → ℝ} {v' : m → ℝ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ A s *ᵥ v s) (A' *ᵥ v t + A t *ᵥ v') t := by
  let _ := Fintype.ofFinite n
  rw [hasDerivAt_pi]; intro i
  simpa only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.mul_apply, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_matrix_entry hA i j).mul (hasDerivAt_pi.mp hv j)

private lemma hasDerivAt_matrix_const {n m : Type*} [Finite n] [Finite m]
    (C : Matrix n m ℝ) (s : ℝ) : HasDerivAt (fun _ : ℝ ↦ C) 0 s :=
  hasDerivAt_matrix_of_entry fun i j ↦ hasDerivAt_const s (C i j)

private lemma hasDerivAt_matrix_mul {n m p : Type*} [Finite n] [Fintype m] [Finite p]
    {M : ℝ → Matrix n m ℝ} {N : ℝ → Matrix m p ℝ} {M' : Matrix n m ℝ} {N' : Matrix m p ℝ}
    {s : ℝ} (hM : HasDerivAt M M' s) (hN : HasDerivAt N N' s) :
    HasDerivAt (fun t ↦ M t * N t) (M' * N s + M s * N') s := by
  refine hasDerivAt_matrix_of_entry fun i k ↦ ?_
  have hsum : HasDerivAt (fun t ↦ ∑ j, M t i j * N t j k)
      (∑ j, (M' i j * N s j k + M s i j * N' j k)) s :=
    HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_matrix_entry hM i j).mul (hasDerivAt_matrix_entry hN j k)
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using hsum

private lemma hasDerivAt_matrix_transpose {n m : Type*} [Finite n] [Finite m]
    {M : ℝ → Matrix n m ℝ} {M' : Matrix n m ℝ} {s : ℝ} (hM : HasDerivAt M M' s) :
    HasDerivAt (fun t ↦ (M t)ᵀ) M'ᵀ s :=
  hasDerivAt_matrix_of_entry fun j i ↦ hasDerivAt_matrix_entry hM i j

private lemma re_star_dotProduct_transpose_mul_self {n p : Type*} [Fintype n] [Fintype p]
    (C : Matrix p n ℝ) (z : n → ℂ) :
    (star z ⬝ᵥ (((Cᵀ * C).map (algebraMap ℝ ℂ)) *ᵥ z)).re =
      ∑ a : p, Complex.normSq (((C.map (algebraMap ℝ ℂ)) *ᵥ z) a) := by
  let Cℂ : Matrix p n ℂ := C.map (algebraMap ℝ ℂ)
  have hmap : (Cᵀ * C).map (algebraMap ℝ ℂ) = Cℂᴴ * Cℂ := by
    ext i j; simp [Cℂ, Matrix.mul_apply]
  rw [hmap, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
    star_star]
  simp only [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Pi.star_apply, RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]

private lemma mulVec_dotProduct_self {q n : Type*} [Fintype q] [Fintype n]
    (D : Matrix q n ℝ) (x : n → ℝ) :
    (D *ᵥ x) ⬝ᵥ (D *ᵥ x) = x ⬝ᵥ ((Dᵀ * D) *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, dotProduct_comm (D *ᵥ x), ← transpose_mulVec_dotProduct,
    dotProduct_comm]

private lemma exists_matrix_mul_eq_of_transpose_mul_eq {n p₁ p₂ : Type*}
    [Finite n] [Fintype p₁] [Fintype p₂]
    {C₁ : Matrix p₁ n ℝ} {C₂ : Matrix p₂ n ℝ} (h : C₁ᵀ * C₁ = C₂ᵀ * C₂) :
    ∃ U : Matrix p₁ p₂ ℝ, U * C₂ = C₁ := by
  classical
  let _ := Fintype.ofFinite n
  let f₁ : (n → ℝ) →ₗ[ℝ] (p₁ → ℝ) := C₁.mulVecLin
  let f₂ : (n → ℝ) →ₗ[ℝ] (p₂ → ℝ) := C₂.mulVecLin
  have hker : LinearMap.ker f₂ ≤ LinearMap.ker f₁ := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    change C₂ *ᵥ x = 0 at hx
    have hdot : (C₁ *ᵥ x) ⬝ᵥ (C₁ *ᵥ x) = 0 := by
      rw [mulVec_dotProduct_self C₁ x, h, ← mulVec_dotProduct_self C₂ x, hx, zero_dotProduct]
    ext i
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := fun j ↦ (C₁ *ᵥ x) j * (C₁ *ᵥ x) j)
      (fun j _ ↦ mul_self_nonneg ((C₁ *ᵥ x) j))).mp hdot
    exact mul_self_eq_zero.mp (hsum i (Finset.mem_univ i))
  let q := (LinearMap.ker f₂).liftQ f₁ hker
  let u₀ : LinearMap.range f₂ →ₗ[ℝ] (p₁ → ℝ) := q.comp f₂.quotKerEquivRange.symm.toLinearMap
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range f₂)
  let u : (p₂ → ℝ) →ₗ[ℝ] (p₁ → ℝ) := u₀.comp ((LinearMap.range f₂).projectionOnto Q hQ)
  refine ⟨LinearMap.toMatrix' u, ?_⟩
  ext i j
  have hmul : (LinearMap.toMatrix' u * C₂) *ᵥ (Pi.single j 1) = C₁ *ᵥ (Pi.single j 1) := by
    rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    change u (f₂ (Pi.single j 1)) = f₁ (Pi.single j 1)
    have hproj : (LinearMap.range f₂).projectionOnto Q hQ (f₂ (Pi.single j 1)) =
        f₂.rangeRestrict (Pi.single j 1) :=
      Submodule.projectionOnto_apply_left hQ (f₂.rangeRestrict (Pi.single j 1))
    dsimp only [u, LinearMap.comp_apply, u₀, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe]
    rw [hproj]
    change q (f₂.quotKerEquivRange.symm ⟨f₂ (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩) =
      f₁ (Pi.single j 1)
    rw [f₂.quotKerEquivRange_symm_apply_image (Pi.single j 1) ⟨Pi.single j 1, rfl⟩]
    exact Submodule.liftQ_apply (LinearMap.ker f₂) f₁ (Pi.single j 1)
  have h1 := congrFun hmul i
  simpa only [Matrix.mulVec_single, op_smul_eq_smul, one_smul, Matrix.col_apply] using h1

open scoped Matrix.Norms.L2Operator in
private noncomputable def entryL2CLM {k : Type*} [Fintype k] [DecidableEq k] (i j : k) :
    Matrix k k ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun (A : Matrix k k ℝ) ↦ A i j,
       map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : Matrix k k ℝ →ₗ[ℝ] ℝ) 1
    (fun A ↦ by
      change |A i j| ≤ 1 * ‖A‖
      rw [one_mul, ← Real.norm_eq_abs]
      exact Matrix.norm_apply_le_l2_opNorm A i j)

open scoped Matrix.Norms.L2Operator in
private lemma entryL2CLM_apply {k : Type*} [Fintype k] [DecidableEq k] (i j : k)
    (A : Matrix k k ℝ) :
    entryL2CLM i j A = A i j := rfl

open scoped Matrix.Norms.L2Operator in
private lemma hasDerivAt_l2Exp_smul_sub_entry {k : Type*} [Fintype k] [DecidableEq k]
    (H : Matrix k k ℝ) (T t : ℝ) (i j : k) :
    HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp ((s - T) • H)) i j)
      ((H * NormedSpace.exp ((t - T) • H)) i j) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s - T) • H))
      (H * NormedSpace.exp ((t - T) • H)) t := by
    let : NormedAlgebra ℚ (Matrix k k ℝ) := .restrictScalars ℚ ℝ _
    simpa only [Function.comp_def, id_eq, one_smul] using
      (hasDerivAt_exp_smul_const' H (t - T)).scomp t ((hasDerivAt_id t).sub_const T)
  simpa only [Function.comp_def, entryL2CLM_apply] using
    (entryL2CLM i j).hasFDerivAt.comp_hasDerivAt t hexp

private lemma l2Exp_add_neg_cancel {k : Type*} [Fintype k] [DecidableEq k]
    (A : Matrix k k ℝ) (t : ℝ) :
    open scoped Matrix.Norms.L2Operator in
    NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℚ (Matrix k k ℝ) := .restrictScalars ℚ ℝ _
  rw [← NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left t).smul_right (-t)),
    ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

end PrivateHelpers

/-! ### 1. LQR Problem Structure, Cost Functionals, and CARE/Stability Bridges -/

section LQRStructure

/-- Continuous-time finite/infinite-horizon linear-quadratic regulator (LQR) problem data
`(A, B, Q, R, ST)` over `ℝ` with `Q` symmetric PSD, `R` symmetric PD, and `ST` symmetric PSD. -/
@[ext]
structure LQRProblem (n m : Type*) [Fintype n] [Fintype m] where
  /-- State drift matrix `A : Matrix n n ℝ`. -/
  A : Matrix n n ℝ
  /-- Input matrix `B : Matrix n m ℝ`. -/
  B : Matrix n m ℝ
  /-- State cost matrix `Q : Matrix n n ℝ`. -/
  Q : Matrix n n ℝ
  /-- Control cost matrix `R : Matrix m m ℝ`. -/
  R : Matrix m m ℝ
  /-- Terminal state cost matrix `ST : Matrix n n ℝ`. -/
  ST : Matrix n n ℝ
  /-- Positive semidefiniteness (and symmetry) of `Q`. -/
  hQ : Q.PosSemidef
  /-- Positive definiteness (and symmetry) of `R`. -/
  hR : R.PosDef
  /-- Positive semidefiniteness (and symmetry) of `ST`. -/
  hST : ST.PosSemidef

variable {n m : Type*} [Fintype n] [Fintype m]

namespace LQRProblem

theorem isSymm_Q (prob : LQRProblem n m) : prob.Q.IsSymm :=
  prob.hQ.isHermitian.isSymm

theorem isSymm_R (prob : LQRProblem n m) : prob.R.IsSymm :=
  prob.hR.isHermitian.isSymm

theorem isSymm_ST (prob : LQRProblem n m) : prob.ST.IsSymm :=
  prob.hST.isHermitian.isSymm

theorem isUnit_R [DecidableEq m] (prob : LQRProblem n m) : IsUnit prob.R :=
  prob.hR.isUnit

theorem posDef_R_inv [DecidableEq m] (prob : LQRProblem n m) : prob.R⁻¹.PosDef :=
  prob.hR.inv

theorem isSymm_R_inv [DecidableEq m] (prob : LQRProblem n m) : prob.R⁻¹.IsSymm :=
  prob.posDef_R_inv.isHermitian.isSymm

theorem posSemidef_controlGramian [DecidableEq m] (prob : LQRProblem n m) :
    (prob.B * prob.R⁻¹ * prob.Bᵀ).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact prob.posDef_R_inv.posSemidef.mul_mul_conjTranspose_same prob.B

theorem isSymm_controlGramian [DecidableEq m] (prob : LQRProblem n m) :
    (prob.B * prob.R⁻¹ * prob.Bᵀ).IsSymm :=
  prob.posSemidef_controlGramian.isHermitian.isSymm

end LQRProblem

/-- Instantaneous LQR quadratic stage cost `x ⬝ᵥ (prob.Q *ᵥ x) + u ⬝ᵥ (prob.R *ᵥ u)`. -/
@[expose] def lqrStageCost (prob : LQRProblem n m) (x : n → ℝ) (u : m → ℝ) : ℝ :=
  x ⬝ᵥ (prob.Q *ᵥ x) + u ⬝ᵥ (prob.R *ᵥ u)

theorem lqrStageCost_def (prob : LQRProblem n m) (x : n → ℝ) (u : m → ℝ) :
    lqrStageCost prob x u = x ⬝ᵥ (prob.Q *ᵥ x) + u ⬝ᵥ (prob.R *ᵥ u) := rfl

@[simp, grind =]
lemma lqrStageCost_apply (prob : LQRProblem n m) (x : n → ℝ) (u : m → ℝ) :
    lqrStageCost prob x u = x ⬝ᵥ (prob.Q *ᵥ x) + u ⬝ᵥ (prob.R *ᵥ u) := rfl

theorem lqrStageCost_nonneg (prob : LQRProblem n m) (x : n → ℝ) (u : m → ℝ) :
    0 ≤ lqrStageCost prob x u :=
  add_nonneg (posSemidef_quad_nonneg prob.hQ x) (posSemidef_quad_nonneg prob.hR.posSemidef u)

/-- Finite-horizon continuous-time LQR objective functional
`∫ t in 0..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) + x T ⬝ᵥ (ST *ᵥ x T)`. -/
@[expose] noncomputable def finiteHorizonLQRCost (prob : LQRProblem n m) (T : ℝ)
    (x : ℝ → n → ℝ) (u : ℝ → m → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, lqrStageCost prob (x t) (u t)) + x T ⬝ᵥ (prob.ST *ᵥ x T)

theorem finiteHorizonLQRCost_def (prob : LQRProblem n m) (T : ℝ)
    (x : ℝ → n → ℝ) (u : ℝ → m → ℝ) :
    finiteHorizonLQRCost prob T x u =
      (∫ t in (0 : ℝ)..T, lqrStageCost prob (x t) (u t)) + x T ⬝ᵥ (prob.ST *ᵥ x T) := rfl

@[simp, grind =]
lemma finiteHorizonLQRCost_zero (prob : LQRProblem n m) (x : ℝ → n → ℝ) (u : ℝ → m → ℝ) :
    finiteHorizonLQRCost prob 0 x u = x 0 ⬝ᵥ (prob.ST *ᵥ x 0) := by
  simp [finiteHorizonLQRCost_def]

/-- Infinite-horizon continuous-time LQR objective functional
`∫ t in Set.Ici 0, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))`. -/
@[expose] noncomputable def infiniteHorizonLQRCost (prob : LQRProblem n m)
    (x : ℝ → n → ℝ) (u : ℝ → m → ℝ) : ℝ :=
  ∫ t in Set.Ici (0 : ℝ), lqrStageCost prob (x t) (u t)

theorem infiniteHorizonLQRCost_def (prob : LQRProblem n m) (x : ℝ → n → ℝ) (u : ℝ → m → ℝ) :
    infiniteHorizonLQRCost prob x u =
      ∫ t in Set.Ici (0 : ℝ), lqrStageCost prob (x t) (u t) := rfl

theorem infiniteHorizonLQRCost_nonneg (prob : LQRProblem n m) (x : ℝ → n → ℝ) (u : ℝ → m → ℝ) :
    0 ≤ infiniteHorizonLQRCost prob x u :=
  setIntegral_nonneg measurableSet_Ici fun t _ ↦ lqrStageCost_nonneg prob (x t) (u t)

end LQRStructure

section CAREBridges

private lemma isContinuousDetectable_of_transpose_mul_eq
    {n q₁ q₂ : Type*} [Fintype n] [DecidableEq n] [Fintype q₁] [Fintype q₂]
    {A : Matrix n n ℝ} {D₁ : Matrix q₁ n ℝ} {D₂ : Matrix q₂ n ℝ}
    (hD : D₁ᵀ * D₁ = D₂ᵀ * D₂) (hdet : Matrix.IsContinuousDetectable A D₁) :
    Matrix.IsContinuousDetectable A D₂ := by
  obtain ⟨L₁, hL₁⟩ := hdet
  obtain ⟨U, hU⟩ := exists_matrix_mul_eq_of_transpose_mul_eq hD
  refine ⟨L₁ * U, ?_⟩
  simpa only [Matrix.mul_assoc, hU] using hL₁

/-- **Factorization invariance of continuous detectability**: if `C₁ᵀ * C₁ = C₂ᵀ * C₂`, then
`(A, C₁)` is continuously detectable iff `(A, C₂)` is continuously detectable. -/
theorem isContinuousDetectable_iff_of_transpose_mul_eq {n p₁ p₂ : Type*} [Fintype n]
    [DecidableEq n] [Fintype p₁] [Fintype p₂] {A : Matrix n n ℝ}
    {C₁ : Matrix p₁ n ℝ} {C₂ : Matrix p₂ n ℝ} (h : C₁ᵀ * C₁ = C₂ᵀ * C₂) :
    Matrix.IsContinuousDetectable A C₁ ↔ Matrix.IsContinuousDetectable A C₂ :=
  ⟨isContinuousDetectable_of_transpose_mul_eq h,
    isContinuousDetectable_of_transpose_mul_eq h.symm⟩

/-- **Factorization invariance of observability over `ℝ`**: if `C₁ᵀ * C₁ = C₂ᵀ * C₂`, then
`(A, C₁)` is observable iff `(A, C₂)` is observable. -/
theorem isObservable_iff_of_transpose_mul_eq {n p₁ p₂ : Type*} [Fintype n] [DecidableEq n]
    [Fintype p₁] [Fintype p₂] {A : Matrix n n ℝ}
    {C₁ : Matrix p₁ n ℝ} {C₂ : Matrix p₂ n ℝ} (h : C₁ᵀ * C₁ = C₂ᵀ * C₂) :
    Matrix.IsObservable A C₁ ↔ Matrix.IsObservable A C₂ := by
  rw [Matrix.isObservable_real_iff_pbh, Matrix.isObservable_real_iff_pbh]
  have hnorm : ∀ z : n → ℂ,
      (∑ a : p₁, Complex.normSq (((C₁.map (algebraMap ℝ ℂ)) *ᵥ z) a)) =
        ∑ a : p₂, Complex.normSq (((C₂.map (algebraMap ℝ ℂ)) *ᵥ z) a) := fun z ↦ by
    rw [← re_star_dotProduct_transpose_mul_self C₁ z, h,
      re_star_dotProduct_transpose_mul_self C₂ z]
  have hiff₁ : ∀ z : n → ℂ,
      (C₁.map (algebraMap ℝ ℂ)) *ᵥ z = 0 ↔
        ∑ a : p₁, Complex.normSq (((C₁.map (algebraMap ℝ ℂ)) *ᵥ z) a) = 0 := fun z ↦ by
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _]
    simp only [Finset.mem_univ, forall_true_left, Complex.normSq_eq_zero, funext_iff,
      Pi.zero_apply]
  have hiff₂ : ∀ z : n → ℂ,
      (C₂.map (algebraMap ℝ ℂ)) *ᵥ z = 0 ↔
        ∑ a : p₂, Complex.normSq (((C₂.map (algebraMap ℝ ℂ)) *ᵥ z) a) = 0 := fun z ↦ by
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _]
    simp only [Finset.mem_univ, forall_true_left, Complex.normSq_eq_zero, funext_iff,
      Pi.zero_apply]
  have hzero : ∀ z : n → ℂ,
      (C₁.map (algebraMap ℝ ℂ)) *ᵥ z = 0 ↔ (C₂.map (algebraMap ℝ ℂ)) *ᵥ z = 0 := fun z ↦ by
    rw [hiff₁ z, hiff₂ z, hnorm z]
  constructor <;> intro hobs μ z hz hAz heq
  · exact hobs μ z hz hAz ((hzero z).mpr heq)
  · exact hobs μ z hz hAz ((hzero z).mp heq)

namespace LQRProblem

variable {n m : Type*} [Fintype n] [Fintype m]

/-- CARE residual `Matrix.careResidual prob.A prob.B prob.R⁻¹ prob.Q P`. -/
@[expose] noncomputable def careResidual (prob : LQRProblem n m) [DecidableEq m]
    (P : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.careResidual prob.A prob.B prob.R⁻¹ prob.Q P

theorem careResidual_def (prob : LQRProblem n m) [DecidableEq m] (P : Matrix n n ℝ) :
    prob.careResidual P = Matrix.careResidual prob.A prob.B prob.R⁻¹ prob.Q P := rfl

@[simp, grind =]
lemma careResidual_apply (prob : LQRProblem n m) [DecidableEq m]
    (P : Matrix n n ℝ) (i j : n) :
    prob.careResidual P i j =
      (prob.Aᵀ * P + P * prob.A - P * prob.B * prob.R⁻¹ * prob.Bᵀ * P + prob.Q) i j := rfl

/-- LQR state-feedback gain `Matrix.careGain prob.B prob.R P = prob.R⁻¹ * prob.Bᵀ * P`. -/
@[expose] noncomputable def gain (prob : LQRProblem n m) [DecidableEq m]
    (P : Matrix n n ℝ) : Matrix m n ℝ :=
  Matrix.careGain prob.B prob.R P

theorem gain_def (prob : LQRProblem n m) [DecidableEq m] (P : Matrix n n ℝ) :
    prob.gain P = Matrix.careGain prob.B prob.R P := rfl

@[simp, grind =]
lemma gain_apply (prob : LQRProblem n m) [DecidableEq m] (P : Matrix n n ℝ) (i : m) (j : n) :
    prob.gain P i j = (prob.R⁻¹ * prob.Bᵀ * P) i j := rfl

/-- Closed-loop drift matrix `Matrix.careClosedLoop prob.A prob.B prob.R P`. -/
@[expose] noncomputable def closedLoop (prob : LQRProblem n m) [DecidableEq m]
    (P : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.careClosedLoop prob.A prob.B prob.R P

theorem closedLoop_def (prob : LQRProblem n m) [DecidableEq m] (P : Matrix n n ℝ) :
    prob.closedLoop P = Matrix.careClosedLoop prob.A prob.B prob.R P := rfl

@[simp, grind =]
lemma closedLoop_apply (prob : LQRProblem n m) [DecidableEq m] (P : Matrix n n ℝ) (i j : n) :
    prob.closedLoop P i j = (prob.A - prob.B * prob.gain P) i j := rfl

/-- Predicate stating that `P` solves the CARE of `prob`. -/
@[expose] def IsCARE (prob : LQRProblem n m) [DecidableEq m] (P : Matrix n n ℝ) : Prop :=
  Matrix.IsContinuousARE prob.A prob.B prob.R prob.Q P

theorem isCARE_def (prob : LQRProblem n m) [DecidableEq m] (P : Matrix n n ℝ) :
    prob.IsCARE P = Matrix.IsContinuousARE prob.A prob.B prob.R prob.Q P := rfl

@[simp, grind =]
lemma isCARE_iff (prob : LQRProblem n m) [DecidableEq m] (P : Matrix n n ℝ) :
    prob.IsCARE P ↔ P.IsSymm ∧ prob.careResidual P = 0 := by
  rw [isCARE_def, Matrix.isContinuousARE_iff, careResidual_def]

/-- Predicate stating that `P` is a stabilizing CARE solution of `prob`. -/
@[expose] def IsStabilizingCARE (prob : LQRProblem n m) [DecidableEq n] [DecidableEq m]
    (P : Matrix n n ℝ) : Prop :=
  Matrix.IsStabilizingCARE prob.A prob.B prob.R prob.Q P

theorem isStabilizingCARE_def (prob : LQRProblem n m) [DecidableEq n] [DecidableEq m]
    (P : Matrix n n ℝ) :
    prob.IsStabilizingCARE P = Matrix.IsStabilizingCARE prob.A prob.B prob.R prob.Q P := rfl

@[simp, grind =]
lemma isStabilizingCARE_iff (prob : LQRProblem n m) [DecidableEq n] [DecidableEq m]
    (P : Matrix n n ℝ) :
    prob.IsStabilizingCARE P ↔ prob.IsCARE P ∧ (prob.closedLoop P).IsHurwitzStable := by
  rw [isStabilizingCARE_def, Matrix.isStabilizingCARE_iff, isCARE_def, closedLoop_def]

theorem IsStabilizingCARE.isHurwitzStable_closedLoop {prob : LQRProblem n m}
    [DecidableEq n] [DecidableEq m] {P : Matrix n n ℝ} (hP : prob.IsStabilizingCARE P) :
    (prob.closedLoop P).IsHurwitzStable :=
  hP.2

/-- Stabilizability of the LQR pair `(prob.A, prob.B)`. -/
@[expose] def IsStabilizable (prob : LQRProblem n m) [DecidableEq n] : Prop :=
  Matrix.IsContinuousStabilizable prob.A prob.B

theorem isStabilizable_def (prob : LQRProblem n m) [DecidableEq n] :
    prob.IsStabilizable = Matrix.IsContinuousStabilizable prob.A prob.B := rfl

@[simp, grind =]
lemma isStabilizable_iff (prob : LQRProblem n m) [DecidableEq n] :
    prob.IsStabilizable ↔ Matrix.IsContinuousStabilizable prob.A prob.B := Iff.rfl

/-- Detectability of `(prob.A, prob.Q)` defined via output factorizations `Cᵀ * C = prob.Q`. -/
@[expose] def IsDetectable (prob : LQRProblem n m) [DecidableEq n] : Prop :=
  ∃ C : Matrix n n ℝ, Cᵀ * C = prob.Q ∧ Matrix.IsContinuousDetectable prob.A C

theorem isDetectable_def (prob : LQRProblem n m) [DecidableEq n] :
    prob.IsDetectable =
      (∃ C : Matrix n n ℝ, Cᵀ * C = prob.Q ∧ Matrix.IsContinuousDetectable prob.A C) := rfl

/-- Observability of `(prob.A, prob.Q)` defined via output factorizations `Cᵀ * C = prob.Q`. -/
@[expose] def IsObservable (prob : LQRProblem n m) [DecidableEq n] : Prop :=
  ∃ C : Matrix n n ℝ, Cᵀ * C = prob.Q ∧ Matrix.IsObservable prob.A C

theorem isObservable_def (prob : LQRProblem n m) [DecidableEq n] :
    prob.IsObservable =
      (∃ C : Matrix n n ℝ, Cᵀ * C = prob.Q ∧ Matrix.IsObservable prob.A C) := rfl

/-- Bridge characterizing `prob.IsDetectable` via any rectangular factorization `Cᵀ * C = prob.Q`.
-/
theorem isDetectable_iff_of_transpose_mul_eq {p : Type*} [DecidableEq n] [Fintype p]
    (prob : LQRProblem n m) {C : Matrix p n ℝ} (hC : Cᵀ * C = prob.Q) :
    prob.IsDetectable ↔ Matrix.IsContinuousDetectable prob.A C := by
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  have hsqrt : (CFC.sqrt prob.Q)ᵀ * CFC.sqrt prob.Q = prob.Q := by
    have hsymm := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg prob.Q)).isHermitian.isSymm
    simpa only [hsymm.eq] using prob.hQ.sqrt_mul_transpose_sqrt
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  refine ⟨fun ⟨C₀, hC₀, hdet₀⟩ ↦ ?_, fun hdet ↦ ?_⟩
  · exact (Optimization.isContinuousDetectable_iff_of_transpose_mul_eq
      (hC₀.trans hC.symm)).mp hdet₀
  · refine ⟨CFC.sqrt prob.Q, hsqrt, ?_⟩
    exact (Optimization.isContinuousDetectable_iff_of_transpose_mul_eq
      (hsqrt.trans hC.symm)).mpr hdet

/-- Bridge characterizing `prob.IsObservable` via any rectangular factorization `Cᵀ * C = prob.Q`.
-/
theorem isObservable_iff_of_transpose_mul_eq {p : Type*} [DecidableEq n] [Fintype p]
    (prob : LQRProblem n m) {C : Matrix p n ℝ} (hC : Cᵀ * C = prob.Q) :
    prob.IsObservable ↔ Matrix.IsObservable prob.A C := by
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  have hsqrt : (CFC.sqrt prob.Q)ᵀ * CFC.sqrt prob.Q = prob.Q := by
    have hsymm := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg prob.Q)).isHermitian.isSymm
    simpa only [hsymm.eq] using prob.hQ.sqrt_mul_transpose_sqrt
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  refine ⟨fun ⟨C₀, hC₀, hobs₀⟩ ↦ ?_, fun hobs ↦ ?_⟩
  · exact (Optimization.isObservable_iff_of_transpose_mul_eq (hC₀.trans hC.symm)).mp hobs₀
  · refine ⟨CFC.sqrt prob.Q, hsqrt, ?_⟩
    exact (Optimization.isObservable_iff_of_transpose_mul_eq
      (hsqrt.trans hC.symm)).mpr hobs

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem isDetectable_iff_sqrt [DecidableEq n] (prob : LQRProblem n m) :
    prob.IsDetectable ↔ Matrix.IsContinuousDetectable prob.A (CFC.sqrt prob.Q) := by
  have hsqrt : (CFC.sqrt prob.Q)ᵀ * CFC.sqrt prob.Q = prob.Q := by
    have hsymm := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg prob.Q)).isHermitian.isSymm
    simpa only [hsymm.eq] using prob.hQ.sqrt_mul_transpose_sqrt
  exact prob.isDetectable_iff_of_transpose_mul_eq hsqrt

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem isObservable_iff_sqrt [DecidableEq n] (prob : LQRProblem n m) :
    prob.IsObservable ↔ Matrix.IsObservable prob.A (CFC.sqrt prob.Q) := by
  have hsqrt : (CFC.sqrt prob.Q)ᵀ * CFC.sqrt prob.Q = prob.Q := by
    have hsymm := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg prob.Q)).isHermitian.isSymm
    simpa only [hsymm.eq] using prob.hQ.sqrt_mul_transpose_sqrt
  exact prob.isObservable_iff_of_transpose_mul_eq hsqrt

theorem IsObservable.isDetectable [DecidableEq n] {prob : LQRProblem n m}
    (hobs : prob.IsObservable) : prob.IsDetectable := by
  obtain ⟨C, hC, h⟩ := hobs
  exact ⟨C, hC, h.isContinuousDetectable⟩

theorem isObservable_of_posDef_Q [DecidableEq n] {prob : LQRProblem n m}
    (hQ : prob.Q.PosDef) : prob.IsObservable := by
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  rw [prob.isObservable_iff_sqrt, Matrix.isObservable_iff_forall_eq_zero]
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  intro x hx
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  have h0 : CFC.sqrt prob.Q *ᵥ x = 0 := by simpa using hx 0
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  have hsymm : (CFC.sqrt prob.Q).IsSymm :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg prob.Q)).isHermitian.isSymm
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  have hquad : x ⬝ᵥ (prob.Q *ᵥ x) = 0 := by
    have hq0 : prob.Q *ᵥ x = 0 := by
      rw [← prob.hQ.sqrt_mul_transpose_sqrt, ← Matrix.mulVec_mulVec, hsymm.eq, h0,
        Matrix.mulVec_zero]
    rw [hq0, dotProduct_zero]
  exact (posDef_quad_eq_zero_iff hQ x).mp hquad

theorem isDetectable_of_posDef_Q [DecidableEq n] {prob : LQRProblem n m}
    (hQ : prob.Q.PosDef) : prob.IsDetectable :=
  (isObservable_of_posDef_Q hQ).isDetectable

end LQRProblem

end CAREBridges

/-! ### 2. Global Finite-Horizon DRE Existence, Symplectic Non-Blow-Up, and Positivity -/

section FiniteHorizonDRE

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

namespace LQRProblem

/-- Constant-coefficient $2n \times 2n$ LQR Hamiltonian matrix
`fromBlocks A (-B R⁻¹ Bᵀ) (-Q) (-Aᵀ)`. -/
@[expose] noncomputable def hamiltonian (prob : LQRProblem n m) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks prob.A (-(prob.B * prob.R⁻¹ * prob.Bᵀ)) (-prob.Q) (-prob.Aᵀ)

theorem hamiltonian_def (prob : LQRProblem n m) :
    prob.hamiltonian =
      Matrix.fromBlocks prob.A (-(prob.B * prob.R⁻¹ * prob.Bᵀ)) (-prob.Q) (-prob.Aᵀ) := rfl

@[simp] lemma hamiltonian_toBlocks₁₁ (prob : LQRProblem n m) :
    prob.hamiltonian.toBlocks₁₁ = prob.A := rfl

@[simp] lemma hamiltonian_toBlocks₁₂ (prob : LQRProblem n m) :
    prob.hamiltonian.toBlocks₁₂ = -(prob.B * prob.R⁻¹ * prob.Bᵀ) := rfl

@[simp] lemma hamiltonian_toBlocks₂₁ (prob : LQRProblem n m) :
    prob.hamiltonian.toBlocks₂₁ = -prob.Q := rfl

@[simp] lemma hamiltonian_toBlocks₂₂ (prob : LQRProblem n m) :
    prob.hamiltonian.toBlocks₂₂ = -prob.Aᵀ := rfl

section RiccatiSolPredicate

open scoped Matrix.Norms.Operator

/-- Predicate stating that `W : ℝ → Matrix n n ℝ` solves the backward LQR Differential Riccati
Equation `W'(t) = -prob.careResidual (W t)` within `S : Set ℝ`. -/
@[expose] def IsDifferentialRiccatiSolOn (prob : LQRProblem n m)
    (W : ℝ → Matrix n n ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, HasDerivWithinAt W (-prob.careResidual (W t)) S t

theorem isDifferentialRiccatiSolOn_def (prob : LQRProblem n m)
    (W : ℝ → Matrix n n ℝ) (S : Set ℝ) :
    prob.IsDifferentialRiccatiSolOn W S =
      (∀ t ∈ S, HasDerivWithinAt W (-prob.careResidual (W t)) S t) := rfl

@[grind =]
theorem isDifferentialRiccatiSolOn_iff (prob : LQRProblem n m)
    (W : ℝ → Matrix n n ℝ) (S : Set ℝ) :
    prob.IsDifferentialRiccatiSolOn W S ↔
      ∀ t ∈ S, HasDerivWithinAt W (-prob.careResidual (W t)) S t := Iff.rfl

@[simp]
theorem isDifferentialRiccatiSolOn_empty (prob : LQRProblem n m) (W : ℝ → Matrix n n ℝ) :
    prob.IsDifferentialRiccatiSolOn W ∅ := by
  simp [isDifferentialRiccatiSolOn_iff]

theorem IsDifferentialRiccatiSolOn.mono {prob : LQRProblem n m} {W : ℝ → Matrix n n ℝ}
    {S T : Set ℝ} (hW : prob.IsDifferentialRiccatiSolOn W T) (hST : S ⊆ T) :
    prob.IsDifferentialRiccatiSolOn W S :=
  fun t ht ↦ (hW t (hST ht)).mono hST

theorem IsDifferentialRiccatiSolOn.continuousOn {prob : LQRProblem n m} {W : ℝ → Matrix n n ℝ}
    {S : Set ℝ} (hW : prob.IsDifferentialRiccatiSolOn W S) : ContinuousOn W S :=
  fun t ht ↦ (hW t ht).continuousWithinAt

end RiccatiSolPredicate

section WithDecidableN

variable [DecidableEq n]

/-- Backward fundamental Hamiltonian block curve `exp ((t - T) • H) * fromRows 1 ST`. -/
noncomputable def radonFlow (prob : LQRProblem n m) (T t : ℝ) : Matrix (n ⊕ n) n ℝ :=
  open scoped Matrix.Norms.L2Operator in
  NormedSpace.exp ((t - T) • prob.hamiltonian) * Matrix.fromRows 1 prob.ST

theorem radonFlow_def (prob : LQRProblem n m) (T t : ℝ) :
    prob.radonFlow T t =
      (open scoped Matrix.Norms.L2Operator in
        NormedSpace.exp ((t - T) • prob.hamiltonian) * Matrix.fromRows 1 prob.ST) := by
  unfold radonFlow; rfl

@[simp]
theorem radonFlow_terminal (prob : LQRProblem n m) (T : ℝ) :
    prob.radonFlow T T = Matrix.fromRows 1 prob.ST := by
  open scoped Matrix.Norms.L2Operator in
  rw [radonFlow_def, sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]

/-- Upper `n × n` Radon matrix factor `X(t)` of the backward Hamiltonian flow. -/
noncomputable def radonX (prob : LQRProblem n m) (T t : ℝ) : Matrix n n ℝ :=
  (prob.radonFlow T t).toRows₁

/-- Lower `n × n` Radon matrix factor `Y(t)` of the backward Hamiltonian flow. -/
noncomputable def radonY (prob : LQRProblem n m) (T t : ℝ) : Matrix n n ℝ :=
  (prob.radonFlow T t).toRows₂

theorem radonX_def (prob : LQRProblem n m) (T t : ℝ) :
    prob.radonX T t = (prob.radonFlow T t).toRows₁ := by
  unfold radonX; rfl

theorem radonY_def (prob : LQRProblem n m) (T t : ℝ) :
    prob.radonY T t = (prob.radonFlow T t).toRows₂ := by
  unfold radonY; rfl

@[simp]
theorem radonX_terminal (prob : LQRProblem n m) (T : ℝ) : prob.radonX T T = 1 := by
  rw [radonX_def, radonFlow_terminal, Matrix.toRows₁_fromRows]

@[simp]
theorem radonY_terminal (prob : LQRProblem n m) (T : ℝ) : prob.radonY T T = prob.ST := by
  rw [radonY_def, radonFlow_terminal, Matrix.toRows₂_fromRows]

theorem fromRows_radonX_radonY (prob : LQRProblem n m) (T t : ℝ) :
    Matrix.fromRows (prob.radonX T t) (prob.radonY T t) = prob.radonFlow T t := by
  rw [radonX_def, radonY_def, Matrix.fromRows_toRows]

theorem hasDerivAt_radonFlow (prob : LQRProblem n m) (T t : ℝ) :
    HasDerivAt (prob.radonFlow T) (prob.hamiltonian * prob.radonFlow T t) t := by
  have hexp : HasDerivAt
      (fun s : ℝ ↦ open scoped Matrix.Norms.L2Operator in
        NormedSpace.exp ((s - T) • prob.hamiltonian))
      (prob.hamiltonian *
        (open scoped Matrix.Norms.L2Operator in
          NormedSpace.exp ((t - T) • prob.hamiltonian))) t :=
    hasDerivAt_matrix_of_entry fun i j ↦ hasDerivAt_l2Exp_smul_sub_entry prob.hamiltonian T t i j
  have hflow : prob.radonFlow T = fun s ↦
      (open scoped Matrix.Norms.L2Operator in
        NormedSpace.exp ((s - T) • prob.hamiltonian)) * Matrix.fromRows 1 prob.ST := by
    funext s; exact prob.radonFlow_def T s
  rw [hflow]
  have hmul := hasDerivAt_matrix_mul hexp (hasDerivAt_matrix_const (Matrix.fromRows 1 prob.ST) t)
  have hderiv :
      prob.hamiltonian *
          (open scoped Matrix.Norms.L2Operator in
            NormedSpace.exp ((t - T) • prob.hamiltonian)) * Matrix.fromRows 1 prob.ST +
        (open scoped Matrix.Norms.L2Operator in
          NormedSpace.exp ((t - T) • prob.hamiltonian)) * (0 : Matrix (n ⊕ n) n ℝ) =
        prob.hamiltonian * prob.radonFlow T t := by
    rw [Matrix.mul_zero, add_zero, Matrix.mul_assoc, ← prob.radonFlow_def T t]
  exact hderiv ▸ hmul

theorem hasDerivAt_radonX (prob : LQRProblem n m) (T t : ℝ) :
    HasDerivAt (prob.radonX T)
      (prob.A * prob.radonX T t + -(prob.B * prob.R⁻¹ * prob.Bᵀ) * prob.radonY T t) t := by
  have hflow := prob.hasDerivAt_radonFlow T t
  refine hasDerivAt_matrix_of_entry fun i j ↦ ?_
  have hij := hasDerivAt_matrix_entry hflow (Sum.inl i) j
  have hlhs : (fun s ↦ prob.radonX T s i j) = fun s ↦ prob.radonFlow T s (Sum.inl i) j := by
    funext s; rw [prob.radonX_def]; rfl
  have hrhs : (prob.hamiltonian * prob.radonFlow T t) (Sum.inl i) j =
      (prob.A * prob.radonX T t + -(prob.B * prob.R⁻¹ * prob.Bᵀ) * prob.radonY T t) i j := by
    rw [← prob.fromRows_radonX_radonY T t, prob.hamiltonian_def, Matrix.fromBlocks_mul_fromRows]
    rfl
  rw [hlhs, ← hrhs]
  exact hij

theorem hasDerivAt_radonY (prob : LQRProblem n m) (T t : ℝ) :
    HasDerivAt (prob.radonY T) (-prob.Q * prob.radonX T t + -prob.Aᵀ * prob.radonY T t) t := by
  have hflow := prob.hasDerivAt_radonFlow T t
  refine hasDerivAt_matrix_of_entry fun i j ↦ ?_
  have hij := hasDerivAt_matrix_entry hflow (Sum.inr i) j
  have hlhs : (fun s ↦ prob.radonY T s i j) = fun s ↦ prob.radonFlow T s (Sum.inr i) j := by
    funext s; rw [prob.radonY_def]; rfl
  have hrhs : (prob.hamiltonian * prob.radonFlow T t) (Sum.inr i) j =
      (-prob.Q * prob.radonX T t + -prob.Aᵀ * prob.radonY T t) i j := by
    rw [← prob.fromRows_radonX_radonY T t, prob.hamiltonian_def, Matrix.fromBlocks_mul_fromRows]
    rfl
  rw [hlhs, ← hrhs]
  exact hij

open scoped Matrix.Norms.Operator in
/-- `prob.radonX T` satisfies the backward Hamiltonian Radon derivative within any `S : Set ℝ`. -/
theorem hasDerivWithinAt_radonX (prob : LQRProblem n m) (T : ℝ) (S : Set ℝ) (t : ℝ) :
    HasDerivWithinAt (prob.radonX T)
      (prob.A * prob.radonX T t + -(prob.B * prob.R⁻¹ * prob.Bᵀ) * prob.radonY T t) S t :=
  hasDerivWithinAt_linfty_of_entry' fun i j ↦
    (hasDerivAt_matrix_entry (prob.hasDerivAt_radonX T t) i j).hasDerivWithinAt

open scoped Matrix.Norms.Operator in
/-- `prob.radonY T` satisfies the backward Hamiltonian Radon derivative within any `S : Set ℝ`. -/
theorem hasDerivWithinAt_radonY (prob : LQRProblem n m) (T : ℝ) (S : Set ℝ) (t : ℝ) :
    HasDerivWithinAt (prob.radonY T) (-prob.Q * prob.radonX T t + -prob.Aᵀ * prob.radonY T t)
      S t :=
  hasDerivWithinAt_linfty_of_entry' fun i j ↦
    (hasDerivAt_matrix_entry (prob.hasDerivAt_radonY T t) i j).hasDerivWithinAt

private lemma hasDerivAt_radonVec (prob : LQRProblem n m) (T : ℝ) (v : n → ℝ) (s : ℝ) :
    HasDerivAt (fun τ ↦ prob.radonX T τ *ᵥ v)
      (prob.A *ᵥ (prob.radonX T s *ᵥ v) -
        (prob.B * prob.R⁻¹ * prob.Bᵀ) *ᵥ (prob.radonY T s *ᵥ v)) s ∧
    HasDerivAt (fun τ ↦ prob.radonY T τ *ᵥ v)
      (-prob.Q *ᵥ (prob.radonX T s *ᵥ v) - prob.Aᵀ *ᵥ (prob.radonY T s *ᵥ v)) s := by
  have hx := hasDerivAt_matrix_mulVec (prob.hasDerivAt_radonX T s) (hasDerivAt_const s v)
  have hy := hasDerivAt_matrix_mulVec (prob.hasDerivAt_radonY T s) (hasDerivAt_const s v)
  refine ⟨hx.congr_deriv ?_, hy.congr_deriv ?_⟩
  · simp only [Matrix.mulVec_zero, add_zero, Matrix.add_mulVec, Matrix.neg_mul,
      Matrix.neg_mulVec, Matrix.mulVec_mulVec, sub_eq_add_neg]
  · simp only [Matrix.mulVec_zero, add_zero, Matrix.add_mulVec, Matrix.neg_mul,
      Matrix.neg_mulVec, Matrix.mulVec_mulVec, sub_eq_add_neg]

/-- **Hamiltonian energy derivative identity** along `x(s) = X(s) v`, `y(s) = Y(s) v`:
`d/ds (x(s) ⬝ᵥ y(s)) = -(y(s) ⬝ᵥ (B R⁻¹ Bᵀ *ᵥ y(s)) + x(s) ⬝ᵥ (Q *ᵥ x(s)))`. -/
theorem hasDerivAt_hamiltonianPairing (prob : LQRProblem n m) (T : ℝ) (v : n → ℝ) (s : ℝ) :
    HasDerivAt (fun τ ↦ (prob.radonX T τ *ᵥ v) ⬝ᵥ (prob.radonY T τ *ᵥ v))
      (-((prob.radonY T s *ᵥ v) ⬝ᵥ ((prob.B * prob.R⁻¹ * prob.Bᵀ) *ᵥ (prob.radonY T s *ᵥ v)) +
        (prob.radonX T s *ᵥ v) ⬝ᵥ (prob.Q *ᵥ (prob.radonX T s *ᵥ v)))) s := by
  obtain ⟨hx, hy⟩ := prob.hasDerivAt_radonVec T v s
  refine (hasDerivAt_dotProduct hx hy).congr_deriv ?_
  set x := prob.radonX T s *ᵥ v
  set y := prob.radonY T s *ᵥ v
  have hA : (prob.A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (prob.Aᵀ *ᵥ y) := by
    rw [← Matrix.transpose_transpose prob.A, transpose_mulVec_dotProduct,
      Matrix.transpose_transpose]
  rw [sub_dotProduct, dotProduct_sub, Matrix.neg_mulVec, dotProduct_neg, hA,
    dotProduct_comm ((prob.B * prob.R⁻¹ * prob.Bᵀ) *ᵥ y) y]
  ring

/-- **Hamiltonian energy integral identity** on `[t₀, T]`:
`x(t₀) ⬝ᵥ y(t₀) = x(T) ⬝ᵥ (ST *ᵥ x(T)) + ∫ s in t₀..T, (yᵀ B R⁻¹ Bᵀ y + xᵀ Q x)`. -/
theorem integral_hamiltonianEnergy_eq (prob : LQRProblem n m) (T t₀ : ℝ) (v : n → ℝ) :
    (prob.radonX T t₀ *ᵥ v) ⬝ᵥ (prob.radonY T t₀ *ᵥ v) =
      (prob.radonX T T *ᵥ v) ⬝ᵥ (prob.ST *ᵥ (prob.radonX T T *ᵥ v)) +
        ∫ s in t₀..T,
          ((prob.radonY T s *ᵥ v) ⬝ᵥ
              ((prob.B * prob.R⁻¹ * prob.Bᵀ) *ᵥ (prob.radonY T s *ᵥ v)) +
            (prob.radonX T s *ᵥ v) ⬝ᵥ (prob.Q *ᵥ (prob.radonX T s *ᵥ v))) := by
  set E : ℝ → ℝ := fun s ↦
    (prob.radonY T s *ᵥ v) ⬝ᵥ ((prob.B * prob.R⁻¹ * prob.Bᵀ) *ᵥ (prob.radonY T s *ᵥ v)) +
      (prob.radonX T s *ᵥ v) ⬝ᵥ (prob.Q *ᵥ (prob.radonX T s *ᵥ v))
  have hcont : Continuous E := by
    have hx_cont : Continuous (fun s ↦ prob.radonX T s *ᵥ v) :=
      continuous_iff_continuousAt.mpr fun s ↦ (prob.hasDerivAt_radonVec T v s).1.continuousAt
    have hy_cont : Continuous (fun s ↦ prob.radonY T s *ᵥ v) :=
      continuous_iff_continuousAt.mpr fun s ↦ (prob.hasDerivAt_radonVec T v s).2.continuousAt
    exact (hy_cont.dotProduct (continuous_const.matrix_mulVec hy_cont)).add
      (hx_cont.dotProduct (continuous_const.matrix_mulVec hx_cont))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ prob.hasDerivAt_hamiltonianPairing T v s) (hcont.neg.intervalIntegrable t₀ T)
  rw [intervalIntegral.integral_neg, radonY_terminal, radonX_terminal, Matrix.one_mulVec] at hftc
  have hT_eq : (prob.radonX T T *ᵥ v) ⬝ᵥ (prob.ST *ᵥ (prob.radonX T T *ᵥ v)) =
      v ⬝ᵥ (prob.ST *ᵥ v) := by
    rw [radonX_terminal, Matrix.one_mulVec]
  rw [hT_eq]
  linarith

/-- **Global finite-horizon non-blow-up**: `IsUnit (prob.radonX T t)` for all `t ≤ T`. -/
theorem isUnit_radonX_of_le (prob : LQRProblem n m) (T : ℝ) {t : ℝ} (ht : t ≤ T) :
    IsUnit (prob.radonX T t) := by
  refine Matrix.mulVec_injective_iff_isUnit.mp fun v₁ v₂ hv ↦ ?_
  suffices hker : ∀ v : n → ℝ, prob.radonX T t *ᵥ v = 0 → v = 0 by
    exact sub_eq_zero.mp (hker (v₁ - v₂) (by rw [Matrix.mulVec_sub, hv, sub_self]))
  intro v hv0
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simpa using hv0
  let x : ℝ → n → ℝ := fun s ↦ prob.radonX T s *ᵥ v
  let y : ℝ → n → ℝ := fun s ↦ prob.radonY T s *ᵥ v
  let S : Matrix n n ℝ := prob.B * prob.R⁻¹ * prob.Bᵀ
  let E : ℝ → ℝ := fun s ↦ y s ⬝ᵥ (S *ᵥ y s) + x s ⬝ᵥ (prob.Q *ᵥ x s)
  have hS_psd : S.PosSemidef := prob.posSemidef_controlGramian
  have hE_nn : ∀ s, 0 ≤ E s := fun s ↦
    add_nonneg (posSemidef_quad_nonneg hS_psd (y s)) (posSemidef_quad_nonneg prob.hQ (x s))
  have hx_cont : Continuous x :=
    continuous_iff_continuousAt.mpr fun s ↦ (prob.hasDerivAt_radonVec T v s).1.continuousAt
  have hy_cont : Continuous y :=
    continuous_iff_continuousAt.mpr fun s ↦ (prob.hasDerivAt_radonVec T v s).2.continuousAt
  have hE_cont : Continuous E :=
    (hy_cont.dotProduct (continuous_const.matrix_mulVec hy_cont)).add
      (hx_cont.dotProduct (continuous_const.matrix_mulVec hx_cont))
  have henergy := prob.integral_hamiltonianEnergy_eq T t v
  have hxt0 : x t = 0 := hv0
  have hST_nn : 0 ≤ (x T) ⬝ᵥ (prob.ST *ᵥ x T) := posSemidef_quad_nonneg prob.hST (x T)
  have hint_nonpos : ∫ s in t..T, E s ≤ 0 := by
    have h0 : (0 : ℝ) = (x T) ⬝ᵥ (prob.ST *ᵥ x T) + ∫ s in t..T, E s := by
      simpa [x, y, S, E, hxt0] using henergy
    linarith
  have hE_zero : ∀ s ∈ Set.Icc t T, E s = 0 := by
    intro s hs
    by_contra hne
    have hpos : 0 < E s := lt_of_le_of_ne (hE_nn s) (Ne.symm hne)
    have hlt_int := intervalIntegral.integral_pos hlt hE_cont.continuousOn
      (fun τ _ ↦ hE_nn τ) ⟨s, hs, hpos⟩
    linarith
  have hBy_zero : ∀ s ∈ Set.Icc t T, prob.Bᵀ *ᵥ y s = 0 := by
    intro s hs
    have hEs := hE_zero s hs
    have hQx_nn : 0 ≤ x s ⬝ᵥ (prob.Q *ᵥ x s) := posSemidef_quad_nonneg prob.hQ (x s)
    have hSy_nn : 0 ≤ y s ⬝ᵥ (S *ᵥ y s) := posSemidef_quad_nonneg hS_psd (y s)
    have hSy_zero : y s ⬝ᵥ (S *ᵥ y s) = 0 := by dsimp [E] at hEs; linarith
    have hquad : (prob.Bᵀ *ᵥ y s) ⬝ᵥ (prob.R⁻¹ *ᵥ (prob.Bᵀ *ᵥ y s)) = 0 := by
      have heq : (prob.Bᵀ *ᵥ y s) ⬝ᵥ (prob.R⁻¹ *ᵥ (prob.Bᵀ *ᵥ y s)) = y s ⬝ᵥ (S *ᵥ y s) := by
        simp only [S, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose]
      rwa [heq]
    exact (posDef_quad_eq_zero_iff prob.posDef_R_inv _).mp hquad
  have hx_homog : ∀ s ∈ Set.Icc t T, HasDerivAt x (prob.A *ᵥ x s) s := by
    intro s hs
    have hSy0 : S *ᵥ y s = 0 := by
      simp only [S, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hBy_zero s hs, Matrix.mulVec_zero]
    simpa [x, y, S, hSy0] using (prob.hasDerivAt_radonVec T v s).1
  let w : ℝ → n → ℝ := fun s ↦
    (open scoped Matrix.Norms.L2Operator in NormedSpace.exp ((-s) • prob.A)) *ᵥ x s
  have hw_deriv : ∀ s ∈ Set.Icc t T, HasDerivAt w 0 s := by
    intro s hs
    have hexp_d : HasDerivAt
        (fun τ : ℝ ↦ open scoped Matrix.Norms.L2Operator in NormedSpace.exp ((-τ) • prob.A))
        (-(open scoped Matrix.Norms.L2Operator in NormedSpace.exp ((-s) • prob.A)) * prob.A)
        s := by
      refine hasDerivAt_matrix_of_entry fun i j ↦ ?_
      open scoped Matrix.Norms.L2Operator in
      have hd : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp ((-τ) • prob.A))
          (-NormedSpace.exp ((-s) • prob.A) * prob.A) s := by
        let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
        refine ((hasDerivAt_exp_smul_const prob.A (-s)).scomp s (hasDerivAt_id s).neg).congr_deriv
          ?_
        simp only [neg_one_smul, Matrix.neg_mul]
      simpa only [Function.comp_def, entryL2CLM_apply] using
        (entryL2CLM i j).hasFDerivAt.comp_hasDerivAt s hd
    refine (hasDerivAt_matrix_mulVec hexp_d (hx_homog s hs)).congr_deriv ?_
    rw [Matrix.neg_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, neg_add_cancel]
  have hw_eq : w T = w t := by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := w)
      (f' := fun _ ↦ (0 : n → ℝ))
      (fun s hs ↦ hw_deriv s ((Set.uIcc_of_le hlt.le).symm ▸ hs)) intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hint
    exact sub_eq_zero.mp hint.symm
  have hwt0 : w t = 0 := by simp [w, hxt0]
  have hwT0 : w T = 0 := hw_eq.trans hwt0
  have hxT0 : x T = 0 := by
    calc x T = (1 : Matrix n n ℝ) *ᵥ x T := (Matrix.one_mulVec _).symm
      _ = ((open scoped Matrix.Norms.L2Operator in
            NormedSpace.exp (T • prob.A) * NormedSpace.exp ((-T) • prob.A))) *ᵥ x T := by
          rw [l2Exp_add_neg_cancel]
      _ = (open scoped Matrix.Norms.L2Operator in NormedSpace.exp (T • prob.A)) *ᵥ w T := by
          rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hwT0, Matrix.mulVec_zero]
  simpa [x] using hxT0

/-- Determinant nonvanishing `(prob.radonX T t).det ≠ 0` for all `t ≤ T`. -/
theorem det_radonX_ne_zero_of_le (prob : LQRProblem n m) (T : ℝ) {t : ℝ} (ht : t ≤ T) :
    (prob.radonX T t).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (prob.isUnit_radonX_of_le T ht)).ne_zero

theorem transpose_radonX_mul_radonY_eq (prob : LQRProblem n m) (T t : ℝ) :
    (prob.radonX T t)ᵀ * prob.radonY T t = (prob.radonY T t)ᵀ * prob.radonX T t := by
  let Z : ℝ → Matrix n n ℝ := fun s ↦
    (prob.radonX T s)ᵀ * prob.radonY T s - (prob.radonY T s)ᵀ * prob.radonX T s
  have hZ_deriv : ∀ (i j : n) (s : ℝ), HasDerivAt (fun τ ↦ Z τ i j) 0 s := by
    intro i j s
    have h1 := hasDerivAt_matrix_mul (hasDerivAt_matrix_transpose (prob.hasDerivAt_radonX T s))
      (prob.hasDerivAt_radonY T s)
    have h2 := hasDerivAt_matrix_mul (hasDerivAt_matrix_transpose (prob.hasDerivAt_radonY T s))
      (prob.hasDerivAt_radonX T s)
    have h1ij := hasDerivAt_matrix_entry h1 i j
    have h2ij := hasDerivAt_matrix_entry h2 i j
    refine (h1ij.sub h2ij).congr_deriv ?_
    have hRinv : prob.R⁻¹ᵀ = prob.R⁻¹ := prob.isSymm_R_inv.eq
    have hQ : prob.Qᵀ = prob.Q := prob.isSymm_Q.eq
    have hmat :
        ((prob.A * prob.radonX T s + -(prob.B * prob.R⁻¹ * prob.Bᵀ) * prob.radonY T s)ᵀ *
            prob.radonY T s +
          (prob.radonX T s)ᵀ * (-prob.Q * prob.radonX T s + -prob.Aᵀ * prob.radonY T s)) -
        ((-prob.Q * prob.radonX T s + -prob.Aᵀ * prob.radonY T s)ᵀ * prob.radonX T s +
          (prob.radonY T s)ᵀ *
            (prob.A * prob.radonX T s +
              -(prob.B * prob.R⁻¹ * prob.Bᵀ) * prob.radonY T s)) = 0 := by
      simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_neg,
        Matrix.transpose_transpose, hRinv, hQ, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.mul_assoc]
      abel
    exact congrFun (congrFun hmat i) j
  have hZ_const : Z t = Z T := by
    ext i j
    exact is_const_of_deriv_eq_zero
      (fun s ↦ (hZ_deriv i j s).differentiableAt) (fun s ↦ (hZ_deriv i j s).deriv) t T
  have hZT : Z T = 0 := by
    simp only [Z, radonX_terminal, radonY_terminal, Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_one, prob.isSymm_ST.eq, sub_self]
  exact sub_eq_zero.mp (hZ_const.trans hZT)

/-- Global finite-horizon Differential Riccati Equation (DRE) solution
`P(t) = Y(t) * (X(t))⁻¹` backward from `ST` at `T`. -/
noncomputable def riccatiSol (prob : LQRProblem n m) (T t : ℝ) : Matrix n n ℝ :=
  prob.radonY T t * (prob.radonX T t)⁻¹

theorem riccatiSol_def (prob : LQRProblem n m) (T t : ℝ) :
    prob.riccatiSol T t = prob.radonY T t * (prob.radonX T t)⁻¹ := by
  unfold riccatiSol; rfl

@[simp]
theorem riccatiSol_terminal (prob : LQRProblem n m) (T : ℝ) :
    prob.riccatiSol T T = prob.ST := by
  rw [riccatiSol_def, radonX_terminal, radonY_terminal, inv_one, Matrix.mul_one]

/-- Symmetry of `prob.riccatiSol T t` for all `t ≤ T`. -/
theorem isSymm_riccatiSol_of_le (prob : LQRProblem n m) (T : ℝ) {t : ℝ} (ht : t ≤ T) :
    (prob.riccatiSol T t).IsSymm := by
  have hu := prob.isUnit_radonX_of_le T ht
  have hdet : IsUnit (prob.radonX T t).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hdetT : IsUnit (prob.radonX T t)ᵀ.det := by rwa [Matrix.det_transpose]
  rw [riccatiSol_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  calc (prob.radonX T t)ᵀ⁻¹ * (prob.radonY T t)ᵀ
      = (prob.radonX T t)ᵀ⁻¹ * ((prob.radonY T t)ᵀ * prob.radonX T t) * (prob.radonX T t)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = (prob.radonX T t)ᵀ⁻¹ * ((prob.radonX T t)ᵀ * prob.radonY T t) * (prob.radonX T t)⁻¹ := by
          rw [prob.transpose_radonX_mul_radonY_eq T t]
    _ = prob.radonY T t * (prob.radonX T t)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetT, Matrix.one_mul]

/-- Positive semidefiniteness of `prob.riccatiSol T t` for all `t ≤ T`. -/
theorem posSemidef_riccatiSol_of_le (prob : LQRProblem n m) (T : ℝ) {t : ℝ} (ht : t ≤ T) :
    (prob.riccatiSol T t).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (prob.isSymm_riccatiSol_of_le T ht)) fun w ↦ ?_
  simp only [star_trivial]
  have hdet : IsUnit (prob.radonX T t).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (prob.isUnit_radonX_of_le T ht)
  let v : n → ℝ := (prob.radonX T t)⁻¹ *ᵥ w
  have hxv : prob.radonX T t *ᵥ v = w := by
    dsimp [v]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hyv : prob.radonY T t *ᵥ v = prob.riccatiSol T t *ᵥ w := by
    dsimp [v]; rw [Matrix.mulVec_mulVec, prob.riccatiSol_def T t]
  have henergy := prob.integral_hamiltonianEnergy_eq T t v
  rw [hxv, hyv] at henergy
  rw [henergy]
  refine add_nonneg (posSemidef_quad_nonneg prob.hST _) ?_
  refine intervalIntegral.integral_nonneg ht fun s _ ↦ ?_
  exact add_nonneg (posSemidef_quad_nonneg prob.posSemidef_controlGramian _)
    (posSemidef_quad_nonneg prob.hQ _)

/-- Classical derivative `P'(t) = -prob.careResidual (P t)` at every `t ≤ T`. -/
theorem hasDerivAt_riccatiSol_of_le (prob : LQRProblem n m) (T : ℝ) {t : ℝ} (ht : t ≤ T) :
    HasDerivAt (prob.riccatiSol T) (-prob.careResidual (prob.riccatiSol T t)) t := by
  have hX_linfty : HasDerivWithinAt (prob.radonX T)
      (prob.A * prob.radonX T t + -(prob.B * prob.R⁻¹ * prob.Bᵀ) * prob.radonY T t)
      Set.univ t :=
    hasDerivWithinAt_linfty_of_entry' fun i j ↦
      (hasDerivAt_matrix_entry (prob.hasDerivAt_radonX T t) i j).hasDerivWithinAt
  have hY_linfty : HasDerivWithinAt (prob.radonY T)
      (-prob.Q * prob.radonX T t + -prob.Aᵀ * prob.radonY T t) Set.univ t :=
    hasDerivWithinAt_linfty_of_entry' fun i j ↦
      (hasDerivAt_matrix_entry (prob.hasDerivAt_radonY T t) i j).hasDerivWithinAt
  have hd_linfty :
      HasDerivWithinAt (fun s ↦ prob.radonY T s * (prob.radonX T s)⁻¹)
        ((-prob.Q * prob.radonX T t + -prob.Aᵀ * prob.radonY T t) * (prob.radonX T t)⁻¹ +
          prob.radonY T t * (-(prob.radonX T t)⁻¹ *
            (prob.A * prob.radonX T t + -(prob.B * prob.R⁻¹ * prob.Bᵀ) * prob.radonY T t) *
            (prob.radonX T t)⁻¹)) Set.univ t := by
    open scoped Matrix.Norms.Operator in
    exact hY_linfty.mul (hasDerivWithinAt_matrix_inv hX_linfty (prob.isUnit_radonX_of_le T ht))
  have hd_pi := hasDerivAt_pi_of_linfty hd_linfty
  have heq_fun : (fun s ↦ prob.radonY T s * (prob.radonX T s)⁻¹) = prob.riccatiSol T := by
    funext s; exact (prob.riccatiSol_def T s).symm
  rw [heq_fun] at hd_pi
  have hdet : IsUnit (prob.radonX T t).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (prob.isUnit_radonX_of_le T ht)
  have hXX : prob.radonX T t * (prob.radonX T t)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hdet
  have hderiv_eq :
      ((-prob.Q * prob.radonX T t + -prob.Aᵀ * prob.radonY T t) * (prob.radonX T t)⁻¹ +
        prob.radonY T t * (-(prob.radonX T t)⁻¹ *
          (prob.A * prob.radonX T t + -(prob.B * prob.R⁻¹ * prob.Bᵀ) * prob.radonY T t) *
          (prob.radonX T t)⁻¹)) =
        -prob.careResidual (prob.riccatiSol T t) := by
    calc (-prob.Q * prob.radonX T t + -prob.Aᵀ * prob.radonY T t) * (prob.radonX T t)⁻¹ +
          prob.radonY T t * (-(prob.radonX T t)⁻¹ *
            (prob.A * prob.radonX T t + -(prob.B * prob.R⁻¹ * prob.Bᵀ) * prob.radonY T t) *
            (prob.radonX T t)⁻¹)
        = -prob.Q * (prob.radonX T t * (prob.radonX T t)⁻¹) -
            prob.Aᵀ * prob.riccatiSol T t -
            prob.riccatiSol T t * prob.A * (prob.radonX T t * (prob.radonX T t)⁻¹) +
            prob.riccatiSol T t * (prob.B * prob.R⁻¹ * prob.Bᵀ) * prob.riccatiSol T t := by
            simp only [prob.riccatiSol_def T t, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul,
              Matrix.mul_neg, Matrix.mul_assoc]
            abel
      _ = -prob.careResidual (prob.riccatiSol T t) := by
            rw [hXX, Matrix.mul_one, Matrix.mul_one, prob.careResidual_def, Matrix.careResidual_def]
            simp only [Matrix.mul_assoc]
            abel
  exact hderiv_eq ▸ hd_pi

open scoped Matrix.Norms.Operator in
/-- **Global DRE existence on `Set.Iic T`**: `prob.riccatiSol T` satisfies
`prob.IsDifferentialRiccatiSolOn` on `Set.Iic T`. -/
theorem isDifferentialRiccatiSolOn_riccatiSol (prob : LQRProblem n m) (T : ℝ) :
    prob.IsDifferentialRiccatiSolOn (prob.riccatiSol T) (Set.Iic T) :=
  fun _ ht ↦ hasDerivWithinAt_linfty_of_entry' fun i j ↦
    (hasDerivAt_matrix_entry (prob.hasDerivAt_riccatiSol_of_le T ht) i j).hasDerivWithinAt

open scoped Matrix.Norms.Operator NNReal in
/-- Uniqueness of finite-horizon DRE solutions on `[0, T]` with terminal condition `ST`. -/
theorem eqOn_Icc_riccatiSol_of_isDifferentialRiccatiSolOn (prob : LQRProblem n m) {T : ℝ}
    (hT : 0 ≤ T) {W : ℝ → Matrix n n ℝ}
    (hW : prob.IsDifferentialRiccatiSolOn W (Set.Icc 0 T)) (hWT : W T = prob.ST) :
    Set.EqOn W (prob.riccatiSol T) (Set.Icc 0 T) := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · intro t ht
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    exact hWT.trans (prob.riccatiSol_terminal 0).symm
  have hP_linfty : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (prob.riccatiSol T)
        (-prob.careResidual (prob.riccatiSol T t)) (Set.Icc 0 T) t := fun t ht ↦
    hasDerivWithinAt_linfty_of_entry' fun i j ↦
      (hasDerivAt_matrix_entry (prob.hasDerivAt_riccatiSol_of_le T ht.2) i j).hasDerivWithinAt
  have hW_cont : ContinuousOn W (Set.Icc 0 T) := hW.continuousOn
  have hP_cont : ContinuousOn (prob.riccatiSol T) (Set.Icc 0 T) :=
    fun t ht ↦ (hP_linfty t ht).continuousWithinAt
  obtain ⟨RW, hRW⟩ := isCompact_Icc.exists_bound_of_continuousOn hW_cont
  obtain ⟨RP, hRP⟩ := isCompact_Icc.exists_bound_of_continuousOn hP_cont
  let R : ℝ := max (max RW RP) 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  let S : Matrix n n ℝ := prob.B * prob.R⁻¹ * prob.Bᵀ
  let K : ℝ≥0 := ⟨‖prob.Aᵀ‖ + ‖prob.A‖ + 2 * R * ‖S‖, by positivity⟩
  have hLip : ∀ t ∈ Set.Ioc 0 T,
      LipschitzOnWith K (fun Z : Matrix n n ℝ ↦ -prob.careResidual Z)
        (Metric.closedBall 0 R) := fun _ _ ↦
    LipschitzOnWith.of_dist_le_mul fun Z₁ hZ₁ Z₂ hZ₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      have hZ₁_le : ‖Z₁‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hZ₁
      have hZ₂_le : ‖Z₂‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hZ₂
      have hdiff : -prob.careResidual Z₁ - (-prob.careResidual Z₂) =
          prob.Aᵀ * (Z₂ - Z₁) + (Z₂ - Z₁) * prob.A +
            ((Z₁ - Z₂) * S * Z₁ + Z₂ * S * (Z₁ - Z₂)) := by
        simp only [prob.careResidual_def, Matrix.careResidual_def, S]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
        abel
      rw [hdiff]
      have h1 : ‖prob.Aᵀ * (Z₂ - Z₁)‖ ≤ ‖prob.Aᵀ‖ * ‖Z₁ - Z₂‖ := by
        simpa only [norm_sub_rev] using Matrix.linfty_opNorm_mul prob.Aᵀ (Z₂ - Z₁)
      have h2 : ‖(Z₂ - Z₁) * prob.A‖ ≤ ‖prob.A‖ * ‖Z₁ - Z₂‖ := by
        simpa only [norm_sub_rev, mul_comm] using Matrix.linfty_opNorm_mul (Z₂ - Z₁) prob.A
      have h3 : ‖(Z₁ - Z₂) * S * Z₁‖ ≤ R * ‖S‖ * ‖Z₁ - Z₂‖ := by
        calc ‖(Z₁ - Z₂) * S * Z₁‖
            ≤ ‖(Z₁ - Z₂) * S‖ * ‖Z₁‖ := Matrix.linfty_opNorm_mul _ _
          _ ≤ (‖Z₁ - Z₂‖ * ‖S‖) * ‖Z₁‖ := by gcongr; exact Matrix.linfty_opNorm_mul _ _
          _ ≤ (‖Z₁ - Z₂‖ * ‖S‖) * R := by gcongr
          _ = R * ‖S‖ * ‖Z₁ - Z₂‖ := by ring
      have h4 : ‖Z₂ * S * (Z₁ - Z₂)‖ ≤ R * ‖S‖ * ‖Z₁ - Z₂‖ := by
        calc ‖Z₂ * S * (Z₁ - Z₂)‖
            ≤ ‖Z₂ * S‖ * ‖Z₁ - Z₂‖ := Matrix.linfty_opNorm_mul _ _
          _ ≤ (‖Z₂‖ * ‖S‖) * ‖Z₁ - Z₂‖ := by gcongr; exact Matrix.linfty_opNorm_mul _ _
          _ ≤ (R * ‖S‖) * ‖Z₁ - Z₂‖ := by gcongr
          _ = R * ‖S‖ * ‖Z₁ - Z₂‖ := by ring
      calc ‖prob.Aᵀ * (Z₂ - Z₁) + (Z₂ - Z₁) * prob.A +
              ((Z₁ - Z₂) * S * Z₁ + Z₂ * S * (Z₁ - Z₂))‖
          ≤ ‖prob.Aᵀ * (Z₂ - Z₁)‖ + ‖(Z₂ - Z₁) * prob.A‖ +
              (‖(Z₁ - Z₂) * S * Z₁‖ + ‖Z₂ * S * (Z₁ - Z₂)‖) := by
              exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
        _ ≤ (‖prob.Aᵀ‖ + ‖prob.A‖ + 2 * R * ‖S‖) * ‖Z₁ - Z₂‖ := by linarith
  have hIic_nhds : ∀ t ∈ Set.Ioc 0 T, Set.Icc 0 T ∈ 𝓝[Set.Iic t] t := fun t ht ↦
    Filter.mem_of_superset (Ioc_mem_nhdsLE ht.1) fun s hs ↦ ⟨hs.1.le, hs.2.trans ht.2⟩
  exact ODE_solution_unique_of_mem_Icc_left hLip hW_cont
    (fun t ht ↦ (hW t (Set.Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hIic_nhds t ht))
    (fun t ht ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hRW t (Set.Ioc_subset_Icc_self ht)).trans
        ((le_max_left RW RP).trans (le_max_left _ 0)))
    hP_cont
    (fun t ht ↦ (hP_linfty t (Set.Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hIic_nhds t ht))
    (fun t ht ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hRP t (Set.Ioc_subset_Icc_self ht)).trans
        ((le_max_right RW RP).trans (le_max_left _ 0)))
    (hWT.trans (prob.riccatiSol_terminal T).symm)

end WithDecidableN

end LQRProblem

end FiniteHorizonDRE

/-! ### 3. Scalar 1D Differential Riccati Non-Blow-Up Witnesses -/

section ScalarDREWitness

/-- Scalar 1D LQR problem `(A, B, Q, R, ST) = (0, 1, 1, 1, 1)` whose CARE equilibrium `P = 1`
gives a stationary global finite-horizon DRE solution. -/
def scalarUnitTerminalLQR : LQRProblem (Fin 1) (Fin 1) :=
  { A := 0, B := 1, Q := 1, R := 1, ST := 1,
    hQ := Matrix.PosSemidef.one, hR := Matrix.PosDef.one, hST := Matrix.PosSemidef.one }

/-- Scalar 1D LQR problem `(A, B, Q, R, ST) = (0, 1, 1, 1, 0)` whose backward DRE solution is
`P(t) = tanh (T - t)`, avoiding finite-time blow-up globally on `Set.Iic T`. -/
def scalarZeroTerminalLQR : LQRProblem (Fin 1) (Fin 1) :=
  { A := 0, B := 1, Q := 1, R := 1, ST := 0,
    hQ := Matrix.PosSemidef.one, hR := Matrix.PosDef.one, hST := Matrix.PosSemidef.zero }

/-- **Constant 1D DRE witness**: for any `T ≥ 0` and `t ∈ [0, T]`, the finite-horizon DRE
solution for `scalarUnitTerminalLQR` is identically `1`, with invertible `radonX` and PSD
`riccatiSol`. -/
theorem riccatiSol_scalarUnitTerminalLQR_eq {T : ℝ} (hT : 0 ≤ T) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    scalarUnitTerminalLQR.riccatiSol T t = (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      IsUnit (scalarUnitTerminalLQR.radonX T t) ∧
      (scalarUnitTerminalLQR.riccatiSol T t).PosSemidef := by
  let p := scalarUnitTerminalLQR
  let W : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  have hW : p.IsDifferentialRiccatiSolOn W (Set.Icc 0 T) := fun s _ ↦ by
    open scoped Matrix.Norms.Operator in
    have h0 : -p.careResidual (W s) = 0 := by
      simp [p, scalarUnitTerminalLQR, W, LQRProblem.careResidual_def, Matrix.careResidual_def]
    open scoped Matrix.Norms.Operator in
    exact h0 ▸ hasDerivWithinAt_const s (Set.Icc 0 T) (1 : Matrix (Fin 1) (Fin 1) ℝ)
  exact ⟨(p.eqOn_Icc_riccatiSol_of_isDifferentialRiccatiSolOn hT hW rfl ht).symm,
    p.isUnit_radonX_of_le T ht.2, p.posSemidef_riccatiSol_of_le T ht.2⟩

/-- **Hyperbolic-tangent 1D DRE non-blow-up witness**: for `scalarZeroTerminalLQR`, `radonX`,
`riccatiSol`, and classical differentiability hold for all `t ≤ T`, and on `[0, T]` (`0 ≤ T`) the
unique DRE solution equals `tanh (T - t)`. -/
theorem riccatiSol_scalarZeroTerminalLQR_eq {T : ℝ} (hT : 0 ≤ T) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    scalarZeroTerminalLQR.riccatiSol T t = Matrix.of (fun (_ _ : Fin 1) ↦ Real.tanh (T - t)) ∧
      IsUnit (scalarZeroTerminalLQR.radonX T t) ∧
      (scalarZeroTerminalLQR.riccatiSol T t).PosSemidef ∧
      HasDerivAt (scalarZeroTerminalLQR.riccatiSol T)
        (-scalarZeroTerminalLQR.careResidual (scalarZeroTerminalLQR.riccatiSol T t)) t := by
  let p := scalarZeroTerminalLQR
  let W : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun s ↦ Matrix.of (fun _ _ ↦ Real.tanh (T - s))
  have hW : p.IsDifferentialRiccatiSolOn W (Set.Icc 0 T) := fun s _ ↦ by
    have hscalar : HasDerivAt (fun τ ↦ Real.tanh (T - τ)) (Real.tanh (T - s) ^ 2 - 1) s := by
      have hcomp := (Real.hasDerivAt_tanh (T - s)).comp s
        ((hasDerivAt_const s T).sub (hasDerivAt_id s))
      have htrig : 1 / Real.cosh (T - s) ^ 2 * (0 - 1) = Real.tanh (T - s) ^ 2 - 1 := by
        have hcosh : Real.cosh (T - s) ≠ 0 := (Real.cosh_pos (T - s)).ne'
        rw [Real.tanh_eq_sinh_div_cosh]; field_simp; linarith [Real.cosh_sq_sub_sinh_sq (T - s)]
      simpa only [Function.comp_def, htrig] using hcomp
    have hrhs : Matrix.of (fun (_ _ : Fin 1) ↦ Real.tanh (T - s) ^ 2 - 1) =
        -p.careResidual (W s) := by
      ext i j; fin_cases i; fin_cases j
      simp [p, scalarZeroTerminalLQR, W, LQRProblem.careResidual_def, Matrix.careResidual_def,
        Matrix.mul_apply]; ring
    exact hrhs ▸ hasDerivWithinAt_linfty_of_entry' fun _ _ ↦ hscalar.hasDerivWithinAt
  have hWT : W T = p.ST := by
    ext i j; fin_cases i; fin_cases j; simp [W, p, scalarZeroTerminalLQR]
  exact ⟨(p.eqOn_Icc_riccatiSol_of_isDifferentialRiccatiSolOn hT hW hWT ht).symm,
    p.isUnit_radonX_of_le T ht.2, p.posSemidef_riccatiSol_of_le T ht.2,
    p.hasDerivAt_riccatiSol_of_le T ht.2⟩

end ScalarDREWitness

end Optimization
