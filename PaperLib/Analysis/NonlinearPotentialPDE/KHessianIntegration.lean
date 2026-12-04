/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.GardingConeDuality
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Piola Integration by Parts and Weighted Trudinger–Wang Identities

This module establishes the divergence-structure integration-by-parts identities and weighted
integral relations for smooth $k$-admissible functions $u < 0$:

1. Partial derivatives (`pderiv`), coordinate gradients (`gradVec`), squared gradient norms
   (`gradSq`), and positive-semidefinite quadratic Young bounds (`abs_dotProduct_mulVec_le_young`,
   `abs_dotProduct_mulVec_le_young_trace`).
2. Compact-support integration by parts in $\mathbb{R}^N$ (`integral_pderiv_eq_zero`) and the
   Piola divergence identities for Newton matrices (`integral_mul_trace_newtonMatrix_hessian`,
   `two_ibp_trace_newtonMatrix_hessian`, `two_ibp_elemSymmMatrix`).
3. The weighted Trudinger–Wang integrals `twJ`, `twB`, `twCross`, the cross-term absorption bound
   (`abs_twCross_le`), the one-step IBP identity (`one_ibp_elemSymmMatrix`), and the
   Trudinger–Wang identity (`tw_magic_identity`).

## Main declarations

* `TauCeti.PDE.pderiv`, `TauCeti.PDE.gradVec`, `TauCeti.PDE.gradSq`,
  `TauCeti.PDE.abs_dotProduct_mulVec_le_young`,
  `TauCeti.PDE.abs_dotProduct_mulVec_le_young_trace`.
* `TauCeti.PDE.integral_deriv_eq_zero_of_hasCompactSupport`,
  `TauCeti.PDE.integral_pderiv_eq_zero`, `TauCeti.PDE.integral_mul_trace_newtonMatrix_hessian`,
  `TauCeti.PDE.two_ibp_trace_newtonMatrix_hessian`, `TauCeti.PDE.two_ibp_elemSymmMatrix`.
* `TauCeti.PDE.twJ`, `TauCeti.PDE.twB`, `TauCeti.PDE.twCross`, `TauCeti.PDE.abs_twCross_le`,
  `TauCeti.PDE.one_ibp_elemSymmMatrix`, `TauCeti.PDE.tw_magic_identity`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped Matrix

namespace TauCeti.PDE

section Integration

variable {N : ℕ}

/-! ### Partial Derivatives, Gradients, and Quadratic Young Bounds -/

/-- Directional partial derivative $\partial_i f(x) = Df(x)(e_i)$ on $\mathbb{R}^N$. -/
@[expose] public noncomputable def pderiv (i : Fin N) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Coordinate gradient vector $\nabla f(x) = (\partial_1 f(x), \dots, \partial_N f(x))$. -/
@[expose] public noncomputable def gradVec (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : Fin N → ℝ :=
  fun i ↦ pderiv i f x

/-- Squared Euclidean gradient norm $|\nabla f(x)|^2 = \sum_{i=1}^N (\partial_i f(x))^2$. -/
@[expose] public noncomputable def gradSq (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i : Fin N, (pderiv i f x) ^ 2

/-- Definitional expansion of `pderiv i f x` as the directional Fréchet derivative along $e_i$. -/
public theorem pderiv_def (i : Fin N) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    pderiv i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := rfl

/-- Definitional expansion of the $i$-th coordinate of `gradVec f x` as `pderiv i f x`. -/
public theorem gradVec_def (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    gradVec f x i = pderiv i f x := rfl

/-- Definitional expansion of `gradSq f x` as $\sum_{i=1}^N (\partial_i f(x))^2$. -/
public theorem gradSq_def (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    gradSq f x = ∑ i : Fin N, (pderiv i f x) ^ 2 := rfl

/-- The squared Euclidean gradient norm `gradSq f x` is nonnegative. -/
public theorem gradSq_nonneg (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : 0 ≤ gradSq f x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The dot product of `gradVec f x` with itself equals `gradSq f x`. -/
@[simp]
public theorem gradVec_dotProduct_self (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : gradVec f x ⬝ᵥ gradVec f x = gradSq f x := by
  simp [dotProduct, gradVec, gradSq, sq]

/-- Every partial derivative of $f$ vanishes outside the topological support of $f$. -/
public theorem pderiv_eq_zero_of_notMem_tsupport {i : Fin N} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∉ tsupport f) : pderiv i f x = 0 := by
  simp [pderiv, fderiv_of_notMem_tsupport ℝ hx]

/-- The squared gradient norm of $f$ vanishes outside the topological support of $f$. -/
public theorem gradSq_eq_zero_of_notMem_tsupport {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∉ tsupport f) : gradSq f x = 0 := by
  simp [gradSq, pderiv_eq_zero_of_notMem_tsupport hx]

/-- Additivity of `pderiv` for functions differentiable at $x$. -/
public theorem pderiv_add {i : Fin N} {f g : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv i (fun y ↦ f y + g y) x = pderiv i f x + pderiv i g x := by
  have h := (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  change (fderiv ℝ (f + g) x) (EuclideanSpace.single i 1) = _
  rw [h]; rfl

/-- Scalar homogeneity of `pderiv` for a function differentiable at $x$. -/
public theorem pderiv_const_mul {i : Fin N} (c : ℝ) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : DifferentiableAt ℝ f x) :
    pderiv i (fun y ↦ c * f y) x = c * pderiv i f x := by
  simp [pderiv, fderiv_const_mul hf]

/-- Partial derivative of the pointwise negation $-f$. -/
@[simp]
public theorem pderiv_neg {i : Fin N} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} :
    pderiv i (fun y ↦ -f y) x = -pderiv i f x := by
  change (fderiv ℝ (-f) x) (EuclideanSpace.single i 1) = -pderiv i f x
  rw [fderiv_neg]; rfl

/-- Product rule for `pderiv` on functions differentiable at $x$. -/
public theorem pderiv_mul {i : Fin N} {f g : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv i (fun y ↦ f y * g y) x = pderiv i f x * g x + f x * pderiv i g x := by
  have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  change (fderiv ℝ (f * g) x) (EuclideanSpace.single i 1) = _
  rw [h]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, pderiv]
  ring

/-- Natural-number power rule for `pderiv` on a function differentiable at $x$. -/
public theorem pderiv_pow {i : Fin N} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : DifferentiableAt ℝ f x) (m : ℕ) :
    pderiv i (fun y ↦ f y ^ m) x = (m : ℝ) * f x ^ (m - 1) * pderiv i f x := by
  have h := (hf.hasFDerivAt.pow m).fderiv
  simp only [pderiv, h, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Real power rule for `pderiv` on a function differentiable at $x$ with $f(x) \ne 0$. -/
public theorem pderiv_rpow {i : Fin N} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : DifferentiableAt ℝ f x) {β : ℝ} (hfx : f x ≠ 0) :
    pderiv i (fun y ↦ f y ^ β) x = β * f x ^ (β - 1) * pderiv i f x := by
  have h := (hf.hasFDerivAt.rpow_const (p := β) (Or.inl hfx)).fderiv
  simp only [pderiv, h, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- Finite-sum linearity of `pderiv` for summands differentiable at $x$. -/
public theorem pderiv_sum {ι : Type*} (s : Finset ι) {i : Fin N}
    {f : ι → EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    pderiv i (fun y ↦ ∑ a ∈ s, f a y) x = ∑ a ∈ s, pderiv i (f a) x := by
  have h := (HasFDerivAt.fun_sum fun a ha ↦ (hf a ha).hasFDerivAt).fderiv
  simp [pderiv, h]

/-- Iterated partial derivatives `pderiv i (pderiv j f) x` equal the Hessian entry $(i, j)$. -/
public theorem pderiv_pderiv_eq_hessianMatrix (i j : Fin N)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    pderiv i (pderiv j f) x = euclidHessian f x i j := by
  rw [euclidHessian_apply]; rfl

/-- If $f$ is $C^{m+1}$ at $x$, then each partial derivative `pderiv i f` is $C^m$ at $x$. -/
public theorem contDiffAt_pderiv {m : ℕ} {i : Fin N} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f x) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (pderiv i f) x := by
  let ev : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
  have hm : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by norm_cast
  exact ev.contDiff.contDiffAt.comp x (hf.fderiv_right (m := m) (by rw [hm]))

/-- Partial derivative of $|\nabla f|^2$ at a $C^2$ point $x$ in terms of the Hessian of $f$. -/
public theorem pderiv_gradSq {i : Fin N} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ 2 f x) :
    pderiv i (gradSq f) x = 2 * ∑ l : Fin N, pderiv l f x * euclidHessian f x i l := by
  have hdiff : ∀ l : Fin N, DifferentiableAt ℝ (pderiv l f) x := fun l ↦
    (contDiffAt_pderiv (m := 1) hf).differentiableAt one_ne_zero
  change pderiv i (fun y ↦ ∑ l : Fin N, (pderiv l f y) ^ 2) x = _
  rw [pderiv_sum Finset.univ fun l _ ↦ (hdiff l).fun_pow 2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [pderiv_pow (hdiff l) 2, pderiv_pderiv_eq_hessianMatrix]
  norm_num; ring

/-- If $f$ is $C^2$ at $x$, then `gradSq f` is $C^1$ at $x$. -/
public theorem contDiffAt_gradSq {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (gradSq f) x := by
  refine ContDiffAt.sum fun l _ ↦ ?_
  exact (contDiffAt_pderiv (m := 1) hf).pow 2

/-- If $f$ is $C^3$ at $x$, then each entry of `euclidHessian f` is $C^1$ at $x$. -/
public theorem contDiffAt_hessianMatrix_apply {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ 3 f x) (i j : Fin N) :
    ContDiffAt ℝ 1 (fun y ↦ euclidHessian f y i j) x := by
  have heq : (fun y ↦ euclidHessian f y i j) = pderiv i (pderiv j f) :=
    funext fun y ↦ (pderiv_pderiv_eq_hessianMatrix i j f y).symm
  rw [heq]
  exact contDiffAt_pderiv (m := 1) (contDiffAt_pderiv (m := 2) hf)

private lemma contDiffAt_elemSymmMatrix_and_newtonMatrix_hessianMatrix
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hu : ContDiffAt ℝ 3 u x) :
    ∀ m : ℕ,
      ContDiffAt ℝ 1 (fun y ↦ elemSymmMatrix m (euclidHessian u y)) x ∧
      ∀ i j : Fin N, ContDiffAt ℝ 1 (fun y ↦ newtonMatrix m (euclidHessian u y) i j) x := by
  intro m
  induction m with
  | zero =>
    refine ⟨?_, fun i j ↦ ?_⟩
    · simpa [elemSymmMatrix_zero] using (contDiffAt_const (c := (1 : ℝ)))
    · simpa [newtonMatrix_zero] using (contDiffAt_const (c := (1 : Matrix (Fin N) (Fin N) ℝ) i j))
  | succ m ih =>
    have hS : ContDiffAt ℝ 1 (fun y ↦ elemSymmMatrix (m + 1) (euclidHessian u y)) x := by
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have heq : (fun y ↦ elemSymmMatrix (m + 1) (euclidHessian u y)) =
          fun y ↦ (((m + 1 : ℕ) : ℝ)⁻¹) * ∑ a : Fin N, ∑ b : Fin N,
            newtonMatrix m (euclidHessian u y) a b * euclidHessian u y b a := by
        ext y
        have htr := trace_newtonMatrix_mul m (euclidHessian u y)
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply] at htr
        rw [htr, inv_mul_cancel_left₀ hm1]
      rw [heq]
      exact contDiffAt_const.mul (ContDiffAt.sum fun a _ ↦ ContDiffAt.sum fun b _ ↦
        (ih.2 a b).mul (contDiffAt_hessianMatrix_apply hu b a))
    refine ⟨hS, fun i j ↦ ?_⟩
    have heq : (fun y ↦ newtonMatrix (m + 1) (euclidHessian u y) i j) =
        fun y ↦ elemSymmMatrix (m + 1) (euclidHessian u y) *
          (1 : Matrix (Fin N) (Fin N) ℝ) i j -
          ∑ l : Fin N, euclidHessian u y i l * newtonMatrix m (euclidHessian u y) l j := by
      ext y
      simp [newtonMatrix_succ, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    rw [heq]
    exact (hS.mul contDiffAt_const).sub
      (ContDiffAt.sum fun l _ ↦ (contDiffAt_hessianMatrix_apply hu i l).mul (ih.2 l j))

/-- If $u$ is $C^3$ at $x$, then $y \mapsto S_m(D^2 u(y))$ is $C^1$ at $x$. -/
public theorem contDiffAt_elemSymmMatrix_hessianMatrix {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ 3 u x) (m : ℕ) :
    ContDiffAt ℝ 1 (fun y ↦ elemSymmMatrix m (euclidHessian u y)) x :=
  (contDiffAt_elemSymmMatrix_and_newtonMatrix_hessianMatrix hu m).1

/-- If $u$ is $C^3$ at $x$, then each entry of $y \mapsto T_m(D^2 u(y))$ is $C^1$ at $x$. -/
public theorem contDiffAt_newtonMatrix_hessianMatrix {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ 3 u x) (m : ℕ) (i j : Fin N) :
    ContDiffAt ℝ 1 (fun y ↦ newtonMatrix m (euclidHessian u y) i j) x :=
  (contDiffAt_elemSymmMatrix_and_newtonMatrix_hessianMatrix hu m).2 i j

/-- A function that is $C^n$ on an open set $U$ containing its topological support is globally
$C^n$ on $\mathbb{R}^N$. -/
public theorem contDiff_of_contDiffOn_of_tsupport_subset {n : WithTop ℕ∞}
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiffOn ℝ n F U) (hsupp : tsupport F ⊆ U) :
    ContDiff ℝ n F := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport F
  · exact hF.contDiffAt (hU.mem_nhds (hsupp hx))
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hx)

private lemma dotProduct_mulVec_comm_of_posSemidef {T : Matrix (Fin N) (Fin N) ℝ}
    (hT : T.PosSemidef) (x y : Fin N → ℝ) :
    x ⬝ᵥ (T *ᵥ y) = y ⬝ᵥ (T *ᵥ x) := by
  have hTT : Tᵀ = T := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hT.isHermitian
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : T i j = T j i := by
    have := congrFun (congrFun hTT j) i
    simpa [Matrix.transpose_apply] using this
  rw [hij]; ring

/-- Positive-semidefinite quadratic Young inequality without square roots: for $T \ge 0$ and
$\varepsilon > 0$,
$|a \cdot T b| \le \frac{\varepsilon}{2}(a \cdot T a) + \frac{1}{2\varepsilon}(b \cdot T b)$. -/
public theorem abs_dotProduct_mulVec_le_young {T : Matrix (Fin N) (Fin N) ℝ}
    (hT : T.PosSemidef) (a b : Fin N → ℝ) {ε : ℝ} (hε : 0 < ε) :
    |a ⬝ᵥ (T *ᵥ b)| ≤
      (ε / 2) * (a ⬝ᵥ (T *ᵥ a)) + (1 / (2 * ε)) * (b ⬝ᵥ (T *ᵥ b)) := by
  have hquad : ∀ s : ℝ, 0 ≤ ε ^ 2 * (a ⬝ᵥ (T *ᵥ a)) + 2 * ε * s * (a ⬝ᵥ (T *ᵥ b)) +
      s ^ 2 * (b ⬝ᵥ (T *ᵥ b)) := fun s ↦ by
    have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hT).2 (ε • a + s • b)
    have hexp : star (ε • a + s • b) ⬝ᵥ (T *ᵥ (ε • a + s • b)) =
        ε ^ 2 * (a ⬝ᵥ (T *ᵥ a)) + 2 * ε * s * (a ⬝ᵥ (T *ᵥ b)) + s ^ 2 * (b ⬝ᵥ (T *ᵥ b)) := by
      simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
        add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [dotProduct_mulVec_comm_of_posSemidef hT b a]
      ring
    linarith
  have hpos := hquad (-1)
  have hneg := hquad 1
  rw [abs_le]
  have h2ε : 0 < 2 * ε := by positivity
  constructor
  · have h1 : -(2 * ε * (a ⬝ᵥ (T *ᵥ b))) ≤ ε ^ 2 * (a ⬝ᵥ (T *ᵥ a)) + b ⬝ᵥ (T *ᵥ b) := by
      nlinarith
    have h2 : -((ε ^ 2 * (a ⬝ᵥ (T *ᵥ a)) + b ⬝ᵥ (T *ᵥ b)) / (2 * ε)) ≤ a ⬝ᵥ (T *ᵥ b) := by
      rw [neg_le, le_div_iff₀ h2ε]; linarith
    have h3 : (ε ^ 2 * (a ⬝ᵥ (T *ᵥ a)) + b ⬝ᵥ (T *ᵥ b)) / (2 * ε) =
        (ε / 2) * (a ⬝ᵥ (T *ᵥ a)) + (1 / (2 * ε)) * (b ⬝ᵥ (T *ᵥ b)) := by
      field_simp [hε.ne']
    linarith
  · have h1 : 2 * ε * (a ⬝ᵥ (T *ᵥ b)) ≤ ε ^ 2 * (a ⬝ᵥ (T *ᵥ a)) + b ⬝ᵥ (T *ᵥ b) := by
      nlinarith
    have h2 : a ⬝ᵥ (T *ᵥ b) ≤ (ε ^ 2 * (a ⬝ᵥ (T *ᵥ a)) + b ⬝ᵥ (T *ᵥ b)) / (2 * ε) := by
      rw [le_div_iff₀ h2ε]; linarith
    have h3 : (ε ^ 2 * (a ⬝ᵥ (T *ᵥ a)) + b ⬝ᵥ (T *ᵥ b)) / (2 * ε) =
        (ε / 2) * (a ⬝ᵥ (T *ᵥ a)) + (1 / (2 * ε)) * (b ⬝ᵥ (T *ᵥ b)) := by
      field_simp [hε.ne']
    linarith

/-- Positive-semidefinite quadratic Young inequality bounding the $b$-term via $\mathrm{tr}(T)$. -/
public theorem abs_dotProduct_mulVec_le_young_trace {T : Matrix (Fin N) (Fin N) ℝ}
    (hT : T.PosSemidef) (a b : Fin N → ℝ) {ε : ℝ} (hε : 0 < ε) :
    |a ⬝ᵥ (T *ᵥ b)| ≤
      (ε / 2) * (a ⬝ᵥ (T *ᵥ a)) + (T.trace / (2 * ε)) * (b ⬝ᵥ b) := by
  have h1 := abs_dotProduct_mulVec_le_young hT a b hε
  have h2 := dotProduct_mulVec_le_trace_mul_dotProduct_of_posSemidef hT b
  have h3 : (1 / (2 * ε)) * (b ⬝ᵥ (T *ᵥ b)) ≤ (1 / (2 * ε)) * (T.trace * (b ⬝ᵥ b)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : (1 / (2 * ε)) * (T.trace * (b ⬝ᵥ b)) = (T.trace / (2 * ε)) * (b ⬝ᵥ b) := by ring
  linarith

/-! ### Compact-Support Integration by Parts in $\mathbb{R}^N$ -/

private lemma integrable_finset_sum_aux {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin N) → ℝ} (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact hfa.add hfs

private lemma integral_finset_sum_aux {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin N) → ℝ} (hf : ∀ i ∈ s, Integrable (f i) volume) :
    ∫ x, (∑ i ∈ s, f i x) ∂volume = ∑ i ∈ s, ∫ x, f i x ∂volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := integrable_finset_sum_aux s (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    rw [integral_add hfa hfs, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- One-dimensional integration by parts: $\int_{\mathbb{R}} f'(t)\,dt = 0$ for $f \in C_c^1$. -/
public theorem integral_deriv_eq_zero_of_hasCompactSupport {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) :
    ∫ t : ℝ, deriv f t ∂volume = 0 := by
  have hint : Integrable (deriv f) volume :=
    (hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport hsupp.deriv
  rw [← integral_add_compl measurableSet_Iic hint, Set.compl_Iic,
    hsupp.integral_Iic_deriv_eq hf 0, hsupp.integral_Ioi_deriv_eq hf 0, add_neg_cancel]

/-- Multi-dimensional integration by parts: $\int_{\mathbb{R}^N} \partial_i F(x)\,dx = 0$ for
every $F \in C_c^1(\mathbb{R}^N)$. -/
public theorem integral_pderiv_eq_zero {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (hF : ContDiff ℝ 1 F) (hsupp : HasCompactSupport F) (i : Fin N) :
    ∫ x, pderiv i F x ∂volume = 0 := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e₁ : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ (Fin (n + 1) → ℝ) :=
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm
    let e₂ : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i
    let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ ℝ × (Fin n → ℝ) := e₁.trans e₂
    have he_mp : MeasurePreserving e volume (volume.prod volume) :=
      (volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) i).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1)))
    have hsymm_eq : ∀ (t : ℝ) (y : Fin n → ℝ),
        e.symm (t, y) = e.symm (0, y) + t • EuclideanSpace.single i 1 := by
      intro t y
      ext j
      change (Fin.insertNth (α := fun _ ↦ ℝ) i t y) j =
        (Fin.insertNth (α := fun _ ↦ ℝ) i 0 y) j + t * (EuclideanSpace.single i (1 : ℝ)) j
      revert j
      refine i.forall_iff_succAbove.mpr ⟨?_, fun k ↦ ?_⟩
      · simp [EuclideanSpace.single]
      · simp [EuclideanSpace.single, (i.succAbove_ne k)]
    have hpd_cont : Continuous (pderiv i F) := continuous_iff_continuousAt.mpr fun x ↦
      (contDiffAt_pderiv (m := 0) (hF.contDiffAt)).continuousAt
    have hpd_supp : HasCompactSupport (pderiv i F) := by
      refine hsupp.mono' fun x hx ↦ ?_
      rw [Function.mem_support] at hx
      by_contra h0
      exact hx (pderiv_eq_zero_of_notMem_tsupport h0)
    have hpd_int : Integrable (pderiv i F) volume :=
      hpd_cont.integrable_of_hasCompactSupport hpd_supp
    have hcomp_int : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ pderiv i F (e.symm p))
        (volume.prod volume) :=
      (he_mp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hpd_int
    rw [← he_mp.symm.integral_comp' (g := pderiv i F), integral_prod_symm _ hcomp_int]
    obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
    let g : ℝ → ℝ := fun t ↦ F (e.symm (t, y))
    have hg_cd : ContDiff ℝ 1 g := by
      have heq : g = fun t ↦ F (e.symm (0, y) + t • EuclideanSpace.single i 1) :=
        funext fun t ↦ congrArg F (hsymm_eq t y)
      rw [heq]
      exact hF.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hg_supp : HasCompactSupport g := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R)
        fun t ht ↦ ?_
      have hmem : e.symm (t, y) ∈ tsupport F := subset_tsupport F ht
      have hnorm : ‖e.symm (t, y)‖ ≤ R := by
        simpa [mem_closedBall, dist_eq_norm] using hR hmem
      have hcoord : ‖(e.symm (t, y)) i‖ ≤ ‖e.symm (t, y)‖ := PiLp.norm_apply_le _ i
      have hti : (e.symm (t, y)) i = t := by
        change (Fin.insertNth (α := fun _ ↦ ℝ) i t y) i = t
        simp
      rw [hti] at hcoord
      simpa [mem_closedBall, dist_eq_norm] using hcoord.trans hnorm
    have hg_deriv : ∀ t : ℝ, deriv g t = pderiv i F (e.symm (t, y)) := fun t ↦ by
      have hline0 : HasDerivAt (fun s : ℝ ↦ e.symm (0, y) + s • EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) t := by
        simpa using (hasDerivAt_const t (e.symm (0, y))).fun_add
          ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ)))
      have hline : HasDerivAt (fun s : ℝ ↦ e.symm (s, y)) (EuclideanSpace.single i 1) t := by
        convert hline0 using 1
        exact funext fun s ↦ hsymm_eq s y
      have hdg : HasDerivAt g (fderiv ℝ F (e.symm (t, y)) (EuclideanSpace.single i 1)) t :=
        (hF.differentiable one_ne_zero (e.symm (t, y))).hasFDerivAt.comp_hasDerivAt t hline
      exact hdg.deriv
    simp_rw [← hg_deriv]
    exact integral_deriv_eq_zero_of_hasCompactSupport hg_cd hg_supp

/-! ### Piola Integration by Parts and Divergence Identities -/

/-- **Piola Integration by Parts**: for $u \in C^3(U)$, $f \in C^2(U)$, and $\psi \in C_c^1(U)$,
$$
  \int_{\mathrm{tsupport}\,\psi} \psi\, \mathrm{tr}\bigl(T_m(D^2 u) D^2 f\bigr)
  = -\int_{\mathrm{tsupport}\,\psi} \nabla\psi \cdot \bigl(T_m(D^2 u) \nabla f\bigr).
$$ -/
public theorem integral_mul_trace_newtonMatrix_hessian
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {u f ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 3 u U) (hf : ContDiffOn ℝ 2 f U)
    (hψ : ContDiff ℝ 1 ψ) (hψ_supp : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ U) (m : ℕ) :
    ∫ x in tsupport ψ,
      ψ x * (newtonMatrix m (euclidHessian u x) * euclidHessian f x).trace ∂volume =
      -∫ x in tsupport ψ,
        gradVec ψ x ⬝ᵥ (newtonMatrix m (euclidHessian u x) *ᵥ gradVec f x) ∂volume := by
  let F : Fin N → EuclideanSpace ℝ (Fin N) → ℝ := fun i x ↦
    ψ x * ∑ j : Fin N, newtonMatrix m (euclidHessian u x) i j * pderiv j f x
  have hF_supp : ∀ i, HasCompactSupport (F i) := fun i ↦ hψ_supp.mul_right
  have hF_sub : ∀ i, tsupport (F i) ⊆ tsupport ψ := fun i ↦ tsupport_mul_subset_left
  have hF_cd : ∀ i, ContDiff ℝ 1 (F i) := fun i ↦ by
    refine contDiff_of_contDiffOn_of_tsupport_subset hU ?_ ((hF_sub i).trans hψ_sub)
    intro x hx
    have hux : ContDiffAt ℝ 3 u x := hu.contDiffAt (hU.mem_nhds hx)
    have hfx : ContDiffAt ℝ 2 f x := hf.contDiffAt (hU.mem_nhds hx)
    refine (hψ.contDiffAt.mul (ContDiffAt.sum fun j _ ↦ ?_)).contDiffWithinAt
    exact (contDiffAt_newtonMatrix_hessianMatrix hux m i j).mul (contDiffAt_pderiv (m := 1) hfx)
  have hzero : ∑ i : Fin N, ∫ x, pderiv i (F i) x ∂volume = 0 :=
    Finset.sum_eq_zero fun i _ ↦ integral_pderiv_eq_zero (hF_cd i) (hF_supp i) i
  have hF_pd_int : ∀ i, Integrable (pderiv i (F i)) volume := fun i ↦ by
    have hcont : Continuous (pderiv i (F i)) := continuous_iff_continuousAt.mpr fun x ↦
      (contDiffAt_pderiv (m := 0) (hF_cd i).contDiffAt).continuousAt
    have hsupp : HasCompactSupport (pderiv i (F i)) := (hF_supp i).mono' fun x hx ↦ by
      by_contra h0
      exact (Function.mem_support.mp hx) (pderiv_eq_zero_of_notMem_tsupport h0)
    exact hcont.integrable_of_hasCompactSupport hsupp
  rw [← integral_finset_sum_aux Finset.univ fun i _ ↦ hF_pd_int i] at hzero
  have hsum_eq : ∀ x, (∑ i : Fin N, pderiv i (F i) x) =
      (tsupport ψ).indicator (fun x ↦
        gradVec ψ x ⬝ᵥ (newtonMatrix m (euclidHessian u x) *ᵥ gradVec f x) +
          ψ x * (newtonMatrix m (euclidHessian u x) * euclidHessian f x).trace) x := by
    intro x
    by_cases hx : x ∈ tsupport ψ
    · rw [indicator_of_mem hx]
      have hxU : x ∈ U := hψ_sub hx
      have hux : ContDiffAt ℝ 3 u x := hu.contDiffAt (hU.mem_nhds hxU)
      have hfx : ContDiffAt ℝ 2 f x := hf.contDiffAt (hU.mem_nhds hxU)
      have hT_diff : ∀ i j, DifferentiableAt ℝ
          (fun y ↦ newtonMatrix m (euclidHessian u y) i j) x :=
        fun i j ↦ differentiableAt_newtonMatrix_hessianMatrix hux m i j
      have hf_diff : ∀ j, DifferentiableAt ℝ (pderiv j f) x := fun j ↦
        (contDiffAt_pderiv (m := 1) hfx).differentiableAt one_ne_zero
      have hterm : ∀ i, pderiv i (F i) x =
          pderiv i ψ x * (∑ j, newtonMatrix m (euclidHessian u x) i j * pderiv j f x) +
          ψ x * ∑ j, (pderiv i (fun y ↦ newtonMatrix m (euclidHessian u y) i j) x * pderiv j f x +
            newtonMatrix m (euclidHessian u x) i j * euclidHessian f x i j) := fun i ↦ by
        dsimp only [F]
        have hsum_d : DifferentiableAt ℝ
            (fun y ↦ ∑ j : Fin N, newtonMatrix m (euclidHessian u y) i j * pderiv j f y) x :=
          DifferentiableAt.fun_sum fun j _ ↦ (hT_diff i j).fun_mul (hf_diff j)
        rw [pderiv_mul (hψ.differentiable one_ne_zero x) hsum_d]
        congr 2
        rw [pderiv_sum Finset.univ fun j _ ↦ (hT_diff i j).fun_mul (hf_diff j)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pderiv_mul (hT_diff i j) (hf_diff j), pderiv_pderiv_eq_hessianMatrix]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hgrad : (∑ i : Fin N, pderiv i ψ x *
            ∑ j : Fin N, newtonMatrix m (euclidHessian u x) i j * pderiv j f x) =
          gradVec ψ x ⬝ᵥ (newtonMatrix m (euclidHessian u x) *ᵥ gradVec f x) := by
        simp [dotProduct, Matrix.mulVec, gradVec]
      have hpiola : (∑ i : Fin N, ∑ j : Fin N,
            (pderiv i (fun y ↦ newtonMatrix m (euclidHessian u y) i j) x * pderiv j f x +
              newtonMatrix m (euclidHessian u x) i j * euclidHessian f x i j)) =
          (newtonMatrix m (euclidHessian u x) * euclidHessian f x).trace := by
        simp_rw [Finset.sum_add_distrib]
        have hdiv : (∑ i : Fin N, ∑ j : Fin N,
              pderiv i (fun y ↦ newtonMatrix m (euclidHessian u y) i j) x * pderiv j f x) = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [← Finset.sum_mul]
          have h0 := sum_fderiv_newtonMatrix_hessianMatrix_eq_zero hux m j
          simpa [pderiv] using congrArg (· * pderiv j f x) h0
        rw [hdiv, zero_add]
        have hfsym : ∀ i j, euclidHessian f x i j = euclidHessian f x j i := fun i j ↦ by
          have hh := hessianMatrix_isHermitian hfx
          have ht : (euclidHessian f x)ᵀ = euclidHessian f x := by
            simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hh
          exact congrFun (congrFun ht j) i
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hfsym i j]
      rw [hgrad, hpiola]
    · rw [indicator_of_notMem hx]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      exact pderiv_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hF_sub i hmem)
  simp_rw [hsum_eq] at hzero
  rw [integral_indicator (isClosed_tsupport _).measurableSet] at hzero
  have hint_g : IntegrableOn
      (fun x ↦ gradVec ψ x ⬝ᵥ (newtonMatrix m (euclidHessian u x) *ᵥ gradVec f x))
      (tsupport ψ) volume := by
    have hcont : ContinuousOn
        (fun x ↦ gradVec ψ x ⬝ᵥ (newtonMatrix m (euclidHessian u x) *ᵥ gradVec f x))
        (tsupport ψ) := fun x hx ↦ by
      have hux : ContDiffAt ℝ 3 u x := hu.contDiffAt (hU.mem_nhds (hψ_sub hx))
      have hfx : ContDiffAt ℝ 2 f x := hf.contDiffAt (hU.mem_nhds (hψ_sub hx))
      have hcd : ContDiffAt ℝ 0
          (fun y ↦ ∑ i : Fin N, pderiv i ψ y *
            ∑ j : Fin N, newtonMatrix m (euclidHessian u y) i j * pderiv j f y) x :=
        ContDiffAt.sum fun i _ ↦
          (contDiffAt_pderiv (m := 0) hψ.contDiffAt).mul
            (ContDiffAt.sum fun j _ ↦
              ((contDiffAt_newtonMatrix_hessianMatrix hux m i j).of_le (by norm_num)).mul
                ((contDiffAt_pderiv (m := 1) hfx).of_le (by norm_num)))
      simpa [dotProduct, Matrix.mulVec, gradVec] using hcd.continuousAt.continuousWithinAt
    exact hcont.integrableOn_compact hψ_supp
  have hint_t : IntegrableOn
      (fun x ↦ ψ x * (newtonMatrix m (euclidHessian u x) * euclidHessian f x).trace)
      (tsupport ψ) volume := by
    have hcont : ContinuousOn
        (fun x ↦ ψ x * (newtonMatrix m (euclidHessian u x) * euclidHessian f x).trace)
        (tsupport ψ) := fun x hx ↦ by
      have hux : ContDiffAt ℝ 3 u x := hu.contDiffAt (hU.mem_nhds (hψ_sub hx))
      have hfx : ContDiffAt ℝ 2 f x := hf.contDiffAt (hU.mem_nhds (hψ_sub hx))
      have hcd : ContDiffAt ℝ 0
          (fun y ↦ ψ y * ∑ i : Fin N, ∑ j : Fin N,
            newtonMatrix m (euclidHessian u y) i j * euclidHessian f y j i) x :=
        (hψ.contDiffAt.of_le (by norm_num)).mul
          (ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
            ((contDiffAt_newtonMatrix_hessianMatrix hux m i j).of_le (by norm_num)).mul
              ((contDiffAt_pderiv (m := 0) (contDiffAt_pderiv (m := 1) hfx)).congr_of_eventuallyEq
                (Eventually.of_forall fun y ↦ (pderiv_pderiv_eq_hessianMatrix j i f y).symm)))
      simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply] using hcd.continuousAt.continuousWithinAt
    exact hcont.integrableOn_compact hψ_supp
  rw [integral_add hint_g hint_t] at hzero
  linarith

/-- **Symmetric Two-Step Piola IBP**: for $u \in C^3(U)$, $f \in C^2(U)$, and
$\varphi \in C_c^2(U)$,
$$
  \int_{\mathrm{tsupport}\,\varphi} \varphi\, \mathrm{tr}\bigl(T_m(D^2 u) D^2 f\bigr)
  = \int_{\mathrm{tsupport}\,\varphi} f\, \mathrm{tr}\bigl(T_m(D^2 u) D^2 \varphi\bigr).
$$ -/
public theorem two_ibp_trace_newtonMatrix_hessian
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {u f φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 3 u U) (hf : ContDiffOn ℝ 2 f U)
    (hφ : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ U) (m : ℕ) :
    ∫ x in tsupport φ,
      φ x * (newtonMatrix m (euclidHessian u x) * euclidHessian f x).trace ∂volume =
      ∫ x in tsupport φ,
        f x * (newtonMatrix m (euclidHessian u x) * euclidHessian φ x).trace ∂volume := by
  have h1 := integral_mul_trace_newtonMatrix_hessian hU hu hf (hφ.of_le (by norm_num))
    hφ_supp hφ_sub m
  let G : Fin N → EuclideanSpace ℝ (Fin N) → ℝ := fun j x ↦
    f x * ∑ i : Fin N, newtonMatrix m (euclidHessian u x) i j * pderiv i φ x
  have hG_sub : ∀ j, tsupport (G j) ⊆ tsupport φ := fun j ↦ by
    refine closure_minimal ?_ (isClosed_tsupport φ)
    intro x hx
    by_contra hnot
    have h0 : ∀ i, pderiv i φ x = 0 := fun i ↦ pderiv_eq_zero_of_notMem_tsupport hnot
    exact (Function.mem_support.mp hx) (by simp [G, h0])
  have hG_supp : ∀ j, HasCompactSupport (G j) := fun j ↦
    hφ_supp.of_isClosed_subset (isClosed_tsupport (G j)) (hG_sub j)
  have hG_cd : ∀ j, ContDiff ℝ 1 (G j) := fun j ↦ by
    refine contDiff_of_contDiffOn_of_tsupport_subset hU ?_ ((hG_sub j).trans hφ_sub)
    intro x hx
    have hux : ContDiffAt ℝ 3 u x := hu.contDiffAt (hU.mem_nhds hx)
    have hfx : ContDiffAt ℝ 2 f x := hf.contDiffAt (hU.mem_nhds hx)
    refine ((hfx.of_le (by norm_num)).mul (ContDiffAt.sum fun i _ ↦ ?_)).contDiffWithinAt
    exact (contDiffAt_newtonMatrix_hessianMatrix hux m i j).mul
      (contDiffAt_pderiv (m := 1) hφ.contDiffAt)
  have hzero : ∑ j : Fin N, ∫ x, pderiv j (G j) x ∂volume = 0 :=
    Finset.sum_eq_zero fun j _ ↦ integral_pderiv_eq_zero (hG_cd j) (hG_supp j) j
  have hG_pd_int : ∀ j, Integrable (pderiv j (G j)) volume := fun j ↦ by
    have hcont : Continuous (pderiv j (G j)) := continuous_iff_continuousAt.mpr fun x ↦
      (contDiffAt_pderiv (m := 0) (hG_cd j).contDiffAt).continuousAt
    have hsupp : HasCompactSupport (pderiv j (G j)) := (hG_supp j).mono' fun x hx ↦ by
      by_contra h0
      exact (Function.mem_support.mp hx) (pderiv_eq_zero_of_notMem_tsupport h0)
    exact hcont.integrable_of_hasCompactSupport hsupp
  rw [← integral_finset_sum_aux Finset.univ fun j _ ↦ hG_pd_int j] at hzero
  have hsum_eq : ∀ x, (∑ j : Fin N, pderiv j (G j) x) =
      (tsupport φ).indicator (fun x ↦
        gradVec φ x ⬝ᵥ (newtonMatrix m (euclidHessian u x) *ᵥ gradVec f x) +
          f x * (newtonMatrix m (euclidHessian u x) * euclidHessian φ x).trace) x := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · rw [indicator_of_mem hx]
      have hxU : x ∈ U := hφ_sub hx
      have hux : ContDiffAt ℝ 3 u x := hu.contDiffAt (hU.mem_nhds hxU)
      have hfx : ContDiffAt ℝ 2 f x := hf.contDiffAt (hU.mem_nhds hxU)
      have hT_diff : ∀ i j, DifferentiableAt ℝ
          (fun y ↦ newtonMatrix m (euclidHessian u y) i j) x :=
        fun i j ↦ differentiableAt_newtonMatrix_hessianMatrix hux m i j
      have hφ_diff : ∀ i, DifferentiableAt ℝ (pderiv i φ) x := fun i ↦
        (contDiffAt_pderiv (m := 1) hφ.contDiffAt).differentiableAt one_ne_zero
      have hTsym : ∀ y ∈ U, ∀ i j, newtonMatrix m (euclidHessian u y) i j =
          newtonMatrix m (euclidHessian u y) j i := fun y hy i j ↦ by
        have huy : ContDiffAt ℝ 2 u y := (hu.contDiffAt (hU.mem_nhds hy)).of_le (by norm_num)
        have hh := newtonMatrix_isHermitian m (hessianMatrix_isHermitian huy)
        have ht : (newtonMatrix m (euclidHessian u y))ᵀ =
            newtonMatrix m (euclidHessian u y) := by
          simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hh
        exact (congrFun (congrFun ht j) i)
      have hterm : ∀ j, pderiv j (G j) x =
          pderiv j f x * (∑ i, newtonMatrix m (euclidHessian u x) i j * pderiv i φ x) +
          f x * ∑ i, (pderiv j (fun y ↦ newtonMatrix m (euclidHessian u y) i j) x * pderiv i φ x +
            newtonMatrix m (euclidHessian u x) i j * euclidHessian φ x j i) := fun j ↦ by
        dsimp only [G]
        have hsum_d : DifferentiableAt ℝ
            (fun y ↦ ∑ i : Fin N, newtonMatrix m (euclidHessian u y) i j * pderiv i φ y) x :=
          DifferentiableAt.fun_sum fun i _ ↦ (hT_diff i j).fun_mul (hφ_diff i)
        rw [pderiv_mul (hfx.differentiableAt (by norm_num)) hsum_d]
        congr 2
        rw [pderiv_sum Finset.univ fun i _ ↦ (hT_diff i j).fun_mul (hφ_diff i)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pderiv_mul (hT_diff i j) (hφ_diff i), pderiv_pderiv_eq_hessianMatrix]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hgrad : (∑ j : Fin N, pderiv j f x *
            ∑ i : Fin N, newtonMatrix m (euclidHessian u x) i j * pderiv i φ x) =
          gradVec φ x ⬝ᵥ (newtonMatrix m (euclidHessian u x) *ᵥ gradVec f x) := by
        simp only [dotProduct, Matrix.mulVec, gradVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hpiola : (∑ j : Fin N, ∑ i : Fin N,
            (pderiv j (fun y ↦ newtonMatrix m (euclidHessian u y) i j) x * pderiv i φ x +
              newtonMatrix m (euclidHessian u x) i j * euclidHessian φ x j i)) =
          (newtonMatrix m (euclidHessian u x) * euclidHessian φ x).trace := by
        simp_rw [Finset.sum_add_distrib]
        have hdiv : (∑ j : Fin N, ∑ i : Fin N,
              pderiv j (fun y ↦ newtonMatrix m (euclidHessian u y) i j) x * pderiv i φ x) = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [← Finset.sum_mul]
          have hsym_pd : ∀ j, pderiv j (fun y ↦ newtonMatrix m (euclidHessian u y) i j) x =
              pderiv j (fun y ↦ newtonMatrix m (euclidHessian u y) j i) x := fun j ↦ by
            have hev : (fun y ↦ newtonMatrix m (euclidHessian u y) i j) =ᶠ[𝓝 x]
                fun y ↦ newtonMatrix m (euclidHessian u y) j i :=
              Filter.eventually_of_mem (hU.mem_nhds hxU) fun y hy ↦ hTsym y hy i j
            simp [pderiv, hev.fderiv_eq]
          simp_rw [hsym_pd]
          have h0 := sum_fderiv_newtonMatrix_hessianMatrix_eq_zero hux m i
          simpa [pderiv] using congrArg (· * pderiv i φ x) h0
        rw [hdiv, zero_add, Finset.sum_comm]
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [hgrad, hpiola]
    · rw [indicator_of_notMem hx]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      exact pderiv_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hG_sub j hmem)
  simp_rw [hsum_eq] at hzero
  rw [integral_indicator (isClosed_tsupport _).measurableSet] at hzero
  have hint_g : IntegrableOn
      (fun x ↦ gradVec φ x ⬝ᵥ (newtonMatrix m (euclidHessian u x) *ᵥ gradVec f x))
      (tsupport φ) volume := by
    have hcont : ContinuousOn
        (fun x ↦ gradVec φ x ⬝ᵥ (newtonMatrix m (euclidHessian u x) *ᵥ gradVec f x))
        (tsupport φ) := fun x hx ↦ by
      have hux : ContDiffAt ℝ 3 u x := hu.contDiffAt (hU.mem_nhds (hφ_sub hx))
      have hfx : ContDiffAt ℝ 2 f x := hf.contDiffAt (hU.mem_nhds (hφ_sub hx))
      have hcd : ContDiffAt ℝ 0
          (fun y ↦ ∑ i : Fin N, pderiv i φ y *
            ∑ j : Fin N, newtonMatrix m (euclidHessian u y) i j * pderiv j f y) x :=
        ContDiffAt.sum fun i _ ↦
          ((contDiffAt_pderiv (m := 1) hφ.contDiffAt).of_le (by norm_num)).mul
            (ContDiffAt.sum fun j _ ↦
              ((contDiffAt_newtonMatrix_hessianMatrix hux m i j).of_le (by norm_num)).mul
                ((contDiffAt_pderiv (m := 1) hfx).of_le (by norm_num)))
      simpa [dotProduct, Matrix.mulVec, gradVec] using hcd.continuousAt.continuousWithinAt
    exact hcont.integrableOn_compact hφ_supp
  have hint_t : IntegrableOn
      (fun x ↦ f x * (newtonMatrix m (euclidHessian u x) * euclidHessian φ x).trace)
      (tsupport φ) volume := by
    have hcont : ContinuousOn
        (fun x ↦ f x * (newtonMatrix m (euclidHessian u x) * euclidHessian φ x).trace)
        (tsupport φ) := fun x hx ↦ by
      have hux : ContDiffAt ℝ 3 u x := hu.contDiffAt (hU.mem_nhds (hφ_sub hx))
      have hfx : ContDiffAt ℝ 2 f x := hf.contDiffAt (hU.mem_nhds (hφ_sub hx))
      have hcd : ContDiffAt ℝ 0
          (fun y ↦ f y * ∑ i : Fin N, ∑ j : Fin N,
            newtonMatrix m (euclidHessian u y) i j * euclidHessian φ y j i) x :=
        (hfx.of_le (by norm_num)).mul
          (ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
            ((contDiffAt_newtonMatrix_hessianMatrix hux m i j).of_le (by norm_num)).mul
              ((contDiffAt_pderiv (m := 0) (contDiffAt_pderiv (m := 1)
                hφ.contDiffAt)).congr_of_eventuallyEq
                (Eventually.of_forall fun y ↦ (pderiv_pderiv_eq_hessianMatrix j i φ y).symm)))
      simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply] using hcd.continuousAt.continuousWithinAt
    exact hcont.integrableOn_compact hφ_supp
  rw [integral_add hint_g hint_t] at hzero
  linarith

/-- **Two-IBP for $S_{m+1}(D^2 u)$**: for $u \in C^3(U)$ and $\varphi \in C_c^2(U)$,
$$
  (m + 1) \int_{\mathrm{tsupport}\,\varphi} \varphi\, S_{m+1}(D^2 u)
  = \int_{\mathrm{tsupport}\,\varphi} u\, \mathrm{tr}\bigl(T_m(D^2 u) D^2 \varphi\bigr).
$$ -/
public theorem two_ibp_elemSymmMatrix
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {u φ : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 3 u U)
    (hφ : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ U) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) *
        ∫ x in tsupport φ, φ x * elemSymmMatrix (m + 1) (euclidHessian u x) ∂volume =
      ∫ x in tsupport φ,
        u x * (newtonMatrix m (euclidHessian u x) * euclidHessian φ x).trace ∂volume := by
  have h := two_ibp_trace_newtonMatrix_hessian hU hu (hu.of_le (by norm_num)) hφ hφ_supp hφ_sub m
  rw [← h, ← integral_const_mul]
  refine setIntegral_congr_fun (isClosed_tsupport _).measurableSet fun x _ ↦ ?_
  rw [trace_newtonMatrix_mul]; ring

/-! ### Weighted Trudinger–Wang Integrals and Fundamental Identities -/

/-- Weighted $k$-Hessian / gradient energy integral
$$
  J_{r, j}(\delta) = \int_{\mathrm{tsupport}\,\eta} \eta^{2r} (-u)^{\delta - r - j}
    |\nabla u|^{2j} S_{r - j}(D^2 u).
$$ -/
public noncomputable def twJ (η u : EuclideanSpace ℝ (Fin N) → ℝ) (r j : ℕ) (δ : ℝ) : ℝ :=
  ∫ x in tsupport η,
    η x ^ (2 * r) * (-u x) ^ (δ - (r : ℝ) - (j : ℝ)) * gradSq u x ^ j *
      elemSymmMatrix (r - j) (euclidHessian u x) ∂volume

/-- Definitional unfolding of the weighted integral `twJ η u r j δ`. -/
public theorem twJ_def (η u : EuclideanSpace ℝ (Fin N) → ℝ) (r j : ℕ) (δ : ℝ) :
    twJ η u r j δ = ∫ x in tsupport η,
      η x ^ (2 * r) * (-u x) ^ (δ - (r : ℝ) - (j : ℝ)) * gradSq u x ^ j *
        elemSymmMatrix (r - j) (euclidHessian u x) ∂volume := by
  unfold twJ
  rfl

/-- Weighted Newton-matrix quadratic form integral
$$
  B_{r, j}(\delta) = \int_{\mathrm{tsupport}\,\eta} \eta^{2r} (-u)^{\delta - r - j}
    |\nabla u|^{2(j-1)} \bigl(\nabla u \cdot T_{r - j}(D^2 u)\nabla u\bigr).
$$ -/
public noncomputable def twB (η u : EuclideanSpace ℝ (Fin N) → ℝ) (r j : ℕ) (δ : ℝ) : ℝ :=
  ∫ x in tsupport η,
    η x ^ (2 * r) * (-u x) ^ (δ - (r : ℝ) - (j : ℝ)) * gradSq u x ^ (j - 1) *
      (gradVec u x ⬝ᵥ (newtonMatrix (r - j) (euclidHessian u x) *ᵥ gradVec u x)) ∂volume

/-- Cross term appearing in integration by parts:
$$
  \mathrm{cross}_{r, j}(\delta) = \int_{\mathrm{tsupport}\,\eta} \eta^{2r-1} (-u)^{\delta - r - j}
    |\nabla u|^{2j} \bigl(\nabla\eta \cdot T_{r - j - 1}(D^2 u)\nabla u\bigr).
$$ -/
public noncomputable def twCross (η u : EuclideanSpace ℝ (Fin N) → ℝ) (r j : ℕ) (δ : ℝ) : ℝ :=
  ∫ x in tsupport η,
    η x ^ (2 * r - 1) * (-u x) ^ (δ - (r : ℝ) - (j : ℝ)) * gradSq u x ^ j *
      (gradVec η x ⬝ᵥ (newtonMatrix (r - j - 1) (euclidHessian u x) *ᵥ gradVec u x)) ∂volume

/-- Integrability of the `twJ` integrand on `tsupport η` for $u \in C^3(U)$ with $u < 0$ and
$\eta \in C_c^1(U)$. -/
public theorem twJ_integrableOn {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {u η : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 3 u U)
    (hu_neg : ∀ x ∈ U, u x < 0) (hη : ContDiff ℝ 1 η) (hη_supp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ U) (r j : ℕ) (δ : ℝ) :
    IntegrableOn (fun x ↦ η x ^ (2 * r) * (-u x) ^ (δ - (r : ℝ) - (j : ℝ)) * gradSq u x ^ j *
      elemSymmMatrix (r - j) (euclidHessian u x)) (tsupport η) volume := by
  have hcont : ContinuousOn (fun x ↦ η x ^ (2 * r) * (-u x) ^ (δ - (r : ℝ) - (j : ℝ)) *
      gradSq u x ^ j * elemSymmMatrix (r - j) (euclidHessian u x)) (tsupport η) := fun x hx ↦ by
    have hxU : x ∈ U := hη_sub hx
    have hux : ContDiffAt ℝ 3 u x := hu.contDiffAt (hU.mem_nhds hxU)
    have hneg_ne : -u x ≠ 0 := ne_of_gt (neg_pos.mpr (hu_neg x hxU))
    have hcd : ContDiffAt ℝ 0 (fun y ↦ η y ^ (2 * r) * (-u y) ^ (δ - (r : ℝ) - (j : ℝ)) *
        gradSq u y ^ j * elemSymmMatrix (r - j) (euclidHessian u y)) x :=
      ((((hη.contDiffAt.pow (2 * r)).of_le (by norm_num)).mul
        (((hux.neg.rpow_const_of_ne hneg_ne).of_le (by norm_num)))).mul
        (((contDiffAt_gradSq (hux.of_le (by norm_num))).pow j).of_le (by norm_num))).mul
        ((contDiffAt_elemSymmMatrix_hessianMatrix hux (r - j)).of_le (by norm_num))
    exact hcd.continuousAt.continuousWithinAt
  exact hcont.integrableOn_compact hη_supp

/-- Integrability of the `twB` integrand on `tsupport η` for $u \in C^3(U)$ with $u < 0$ and
$\eta \in C_c^1(U)$. -/
public theorem twB_integrableOn {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {u η : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 3 u U)
    (hu_neg : ∀ x ∈ U, u x < 0) (hη : ContDiff ℝ 1 η) (hη_supp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ U) (r j : ℕ) (δ : ℝ) :
    IntegrableOn (fun x ↦ η x ^ (2 * r) * (-u x) ^ (δ - (r : ℝ) - (j : ℝ)) *
      gradSq u x ^ (j - 1) *
      (gradVec u x ⬝ᵥ (newtonMatrix (r - j) (euclidHessian u x) *ᵥ gradVec u x)))
      (tsupport η) volume := by
  have hcont : ContinuousOn (fun x ↦ η x ^ (2 * r) * (-u x) ^ (δ - (r : ℝ) - (j : ℝ)) *
      gradSq u x ^ (j - 1) *
      (gradVec u x ⬝ᵥ (newtonMatrix (r - j) (euclidHessian u x) *ᵥ gradVec u x)))
      (tsupport η) := fun x hx ↦ by
    have hxU : x ∈ U := hη_sub hx
    have hux : ContDiffAt ℝ 3 u x := hu.contDiffAt (hU.mem_nhds hxU)
    have hneg_ne : -u x ≠ 0 := ne_of_gt (neg_pos.mpr (hu_neg x hxU))
    have hquad : ContDiffAt ℝ 0
        (fun y ↦ ∑ a : Fin N, pderiv a u y *
          ∑ b : Fin N, newtonMatrix (r - j) (euclidHessian u y) a b * pderiv b u y) x :=
      ContDiffAt.sum fun a _ ↦
        ((contDiffAt_pderiv (m := 1) (hux.of_le (by norm_num))).of_le (by norm_num)).mul
          (ContDiffAt.sum fun b _ ↦
            ((contDiffAt_newtonMatrix_hessianMatrix hux (r - j) a b).of_le (by norm_num)).mul
              ((contDiffAt_pderiv (m := 1) (hux.of_le (by norm_num))).of_le (by norm_num)))
    have hcd : ContDiffAt ℝ 0 (fun y ↦ η y ^ (2 * r) * (-u y) ^ (δ - (r : ℝ) - (j : ℝ)) *
        gradSq u y ^ (j - 1) *
        (gradVec u y ⬝ᵥ (newtonMatrix (r - j) (euclidHessian u y) *ᵥ gradVec u y))) x := by
      have hq' : ContDiffAt ℝ 0 (fun y ↦ gradVec u y ⬝ᵥ
          (newtonMatrix (r - j) (euclidHessian u y) *ᵥ gradVec u y)) x := by
        simpa [dotProduct, Matrix.mulVec, gradVec] using hquad
      exact ((((hη.contDiffAt.pow (2 * r)).of_le (by norm_num)).mul
        ((hux.neg.rpow_const_of_ne hneg_ne).of_le (by norm_num))).mul
        (((contDiffAt_gradSq (hux.of_le (by norm_num))).pow (j - 1)).of_le (by norm_num))).mul hq'
    exact hcd.continuousAt.continuousWithinAt
  exact hcont.integrableOn_compact hη_supp

/-- Integrability of the `twCross` integrand on `tsupport η` for $u \in C^3(U)$ with $u < 0$ and
$\eta \in C_c^1(U)$. -/
public theorem twCross_integrableOn {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {u η : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 3 u U)
    (hu_neg : ∀ x ∈ U, u x < 0) (hη : ContDiff ℝ 1 η) (hη_supp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ U) (r j : ℕ) (δ : ℝ) :
    IntegrableOn (fun x ↦ η x ^ (2 * r - 1) * (-u x) ^ (δ - (r : ℝ) - (j : ℝ)) * gradSq u x ^ j *
      (gradVec η x ⬝ᵥ (newtonMatrix (r - j - 1) (euclidHessian u x) *ᵥ gradVec u x)))
      (tsupport η) volume := by
  have hcont : ContinuousOn (fun x ↦ η x ^ (2 * r - 1) * (-u x) ^ (δ - (r : ℝ) - (j : ℝ)) *
      gradSq u x ^ j *
      (gradVec η x ⬝ᵥ (newtonMatrix (r - j - 1) (euclidHessian u x) *ᵥ gradVec u x)))
      (tsupport η) := fun x hx ↦ by
    have hxU : x ∈ U := hη_sub hx
    have hux : ContDiffAt ℝ 3 u x := hu.contDiffAt (hU.mem_nhds hxU)
    have hneg_ne : -u x ≠ 0 := ne_of_gt (neg_pos.mpr (hu_neg x hxU))
    have hquad : ContDiffAt ℝ 0
        (fun y ↦ ∑ a : Fin N, pderiv a η y *
          ∑ b : Fin N, newtonMatrix (r - j - 1) (euclidHessian u y) a b * pderiv b u y) x :=
      ContDiffAt.sum fun a _ ↦
        (contDiffAt_pderiv (m := 0) hη.contDiffAt).mul
          (ContDiffAt.sum fun b _ ↦
            ((contDiffAt_newtonMatrix_hessianMatrix hux (r - j - 1) a b).of_le (by norm_num)).mul
              ((contDiffAt_pderiv (m := 1) (hux.of_le (by norm_num))).of_le (by norm_num)))
    have hq' : ContDiffAt ℝ 0 (fun y ↦ gradVec η y ⬝ᵥ
        (newtonMatrix (r - j - 1) (euclidHessian u y) *ᵥ gradVec u y)) x := by
      simpa [dotProduct, Matrix.mulVec, gradVec] using hquad
    have hcd : ContDiffAt ℝ 0 (fun y ↦ η y ^ (2 * r - 1) * (-u y) ^ (δ - (r : ℝ) - (j : ℝ)) *
        gradSq u y ^ j *
        (gradVec η y ⬝ᵥ (newtonMatrix (r - j - 1) (euclidHessian u y) *ᵥ gradVec u y))) x :=
      ((((hη.contDiffAt.pow (2 * r - 1)).of_le (by norm_num)).mul
        ((hux.neg.rpow_const_of_ne hneg_ne).of_le (by norm_num))).mul
        (((contDiffAt_gradSq (hux.of_le (by norm_num))).pow j).of_le (by norm_num))).mul hq'
    exact hcd.continuousAt.continuousWithinAt
  exact hcont.integrableOn_compact hη_supp

/-- Base evaluation $J_{0, 0}(\delta) = \int_{\mathrm{tsupport}\,\eta} (-u)^\delta$. -/
public theorem twJ_zero_zero (η u : EuclideanSpace ℝ (Fin N) → ℝ) (δ : ℝ) :
    twJ η u 0 0 δ = ∫ x in tsupport η, (-u x) ^ δ ∂volume := by
  simp [twJ, elemSymmMatrix_zero]

/-- Diagonal identity $B_{r, r}(\delta) = J_{r, r}(\delta)$ for $r \ge 1$. -/
public theorem twB_diag_eq_twJ {r : ℕ} (hr : 1 ≤ r) (η u : EuclideanSpace ℝ (Fin N) → ℝ) (δ : ℝ) :
    twB η u r r δ = twJ η u r r δ := by
  unfold twB twJ
  refine setIntegral_congr_fun (isClosed_tsupport _).measurableSet fun x _ ↦ ?_
  have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
  rw [Nat.sub_self, newtonMatrix_zero, elemSymmMatrix_zero, Matrix.one_mulVec,
    gradVec_dotProduct_self, mul_one, mul_assoc, ← pow_succ, hr1]

/-- Nonnegativity of `twJ η u r j δ` for $k$-admissible $u < 0$ and $\eta \ge 0$ when
$r - j \le k$. -/
public theorem twJ_nonneg {k r j : ℕ} (hjk : r - j ≤ k)
    {U : Set (EuclideanSpace ℝ (Fin N))} {u η : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_adm : ∀ x ∈ U, IsKAdmissibleMatrix k (euclidHessian u x))
    (hu_neg : ∀ x ∈ U, u x < 0) (hη_nn : ∀ x, 0 ≤ η x) (hη_sub : tsupport η ⊆ U) (δ : ℝ) :
    0 ≤ twJ η u r j δ := by
  refine setIntegral_nonneg (isClosed_tsupport _).measurableSet fun x hx ↦ ?_
  have hS : 0 ≤ elemSymmMatrix (r - j) (euclidHessian u x) := by
    by_cases h0 : r - j = 0
    · simp [h0, elemSymmMatrix_zero]
    · exact ((isKAdmissibleMatrix_iff k _).mp (hu_adm x (hη_sub hx))).2 (r - j) (by omega) hjk
  exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (hη_nn x) _)
    (Real.rpow_nonneg (neg_nonneg.mpr (hu_neg x (hη_sub hx)).le) _))
    (pow_nonneg (gradSq_nonneg u x) _)) hS

/-- Nonnegativity of `twB η u r j δ` for $k$-admissible $u < 0$ and $\eta \ge 0$ when
$r - j < k \le N$. -/
public theorem twB_nonneg {k r j : ℕ} (hrj : r - j < k) (hkN : k ≤ N)
    {U : Set (EuclideanSpace ℝ (Fin N))} {u η : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_adm : ∀ x ∈ U, IsKAdmissibleMatrix k (euclidHessian u x))
    (hu_neg : ∀ x ∈ U, u x < 0) (hη_nn : ∀ x, 0 ≤ η x) (hη_sub : tsupport η ⊆ U) (δ : ℝ) :
    0 ≤ twB η u r j δ := by
  refine setIntegral_nonneg (isClosed_tsupport _).measurableSet fun x hx ↦ ?_
  have hpsd := newtonMatrix_posSemidef hrj hkN (hu_adm x (hη_sub hx))
  have hq : 0 ≤ gradVec u x ⬝ᵥ (newtonMatrix (r - j) (euclidHessian u x) *ᵥ gradVec u x) := by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (gradVec u x)
  exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (hη_nn x) _)
    (Real.rpow_nonneg (neg_nonneg.mpr (hu_neg x (hη_sub hx)).le) _))
    (pow_nonneg (gradSq_nonneg u x) _)) hq

/-- **Cross-Term Absorption Bound**: for $0 \le j < r \le k \le N$, $\varepsilon > 0$, and
$|\nabla\eta|^2 \le L^2$,
$$
  |\mathrm{cross}_{r, j}(\delta)| \le \frac{\varepsilon}{2} B_{r, j+1}(\delta)
    + \frac{N L^2}{2\varepsilon} J_{r - 1, j}(\delta).
$$ -/
public theorem abs_twCross_le {k r j : ℕ} (hj : j < r) (hrk : r ≤ k) (hkN : k ≤ N)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {u η : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 3 u U)
    (hu_adm : ∀ x ∈ U, IsKAdmissibleMatrix k (euclidHessian u x))
    (hu_neg : ∀ x ∈ U, u x < 0) (hη : ContDiff ℝ 1 η) (hη_nn : ∀ x, 0 ≤ η x)
    (hη_supp : HasCompactSupport η) (hη_sub : tsupport η ⊆ U)
    {L ε : ℝ} (hgrad : ∀ x, gradSq η x ≤ L ^ 2) (hε : 0 < ε) (δ : ℝ) :
    |twCross η u r j δ| ≤
      (ε / 2) * twB η u r (j + 1) δ + ((N : ℝ) * L ^ 2 / (2 * ε)) * twJ η u (r - 1) j δ := by
  have hint_c := twCross_integrableOn hU hu hu_neg hη hη_supp hη_sub r j δ
  have hint_b := twB_integrableOn hU hu hu_neg hη hη_supp hη_sub r (j + 1) δ
  have hint_j := twJ_integrableOn hU hu hu_neg hη hη_supp hη_sub (r - 1) j δ
  have hsub_eq : r - (j + 1) = r - j - 1 := by omega
  have hsub_eq' : r - 1 - j = r - j - 1 := by omega
  have hpt : ∀ x ∈ tsupport η,
      |η x ^ (2 * r - 1) * (-u x) ^ (δ - (r : ℝ) - (j : ℝ)) * gradSq u x ^ j *
        (gradVec η x ⬝ᵥ (newtonMatrix (r - j - 1) (euclidHessian u x) *ᵥ gradVec u x))| ≤
      (ε / 2) * (η x ^ (2 * r) * (-u x) ^ (δ - (r : ℝ) - ((j + 1 : ℕ) : ℝ)) *
        gradSq u x ^ (j + 1 - 1) *
        (gradVec u x ⬝ᵥ (newtonMatrix (r - (j + 1)) (euclidHessian u x) *ᵥ gradVec u x))) +
      ((N : ℝ) * L ^ 2 / (2 * ε)) * (η x ^ (2 * (r - 1)) *
        (-u x) ^ (δ - ((r - 1 : ℕ) : ℝ) - (j : ℝ)) * gradSq u x ^ j *
        elemSymmMatrix (r - 1 - j) (euclidHessian u x)) := by
    intro x hx
    have hxU : x ∈ U := hη_sub hx
    have hv_pos : 0 < -u x := neg_pos.mpr (hu_neg x hxU)
    have hηx : 0 ≤ η x := hη_nn x
    have hT_psd : (newtonMatrix (r - j - 1) (euclidHessian u x)).PosSemidef :=
      newtonMatrix_posSemidef (by omega) hkN (hu_adm x hxU)
    set c₁ : ℝ := η x ^ r * (-u x) ^ ((δ - (r : ℝ) - (j : ℝ) - 1) / 2)
    set c₂ : ℝ := η x ^ (r - 1) * (-u x) ^ ((δ - (r : ℝ) - (j : ℝ) + 1) / 2)
    have hc12 : c₁ * c₂ = η x ^ (2 * r - 1) * (-u x) ^ (δ - (r : ℝ) - (j : ℝ)) := by
      have hηpow : η x ^ r * η x ^ (r - 1) = η x ^ (2 * r - 1) := by
        rw [← pow_add]; congr 1; omega
      have hvpow : (-u x) ^ ((δ - (r : ℝ) - (j : ℝ) - 1) / 2) *
          (-u x) ^ ((δ - (r : ℝ) - (j : ℝ) + 1) / 2) = (-u x) ^ (δ - (r : ℝ) - (j : ℝ)) := by
        rw [← Real.rpow_add hv_pos]; congr 1; ring
      dsimp only [c₁, c₂]
      calc (η x ^ r * (-u x) ^ ((δ - ↑r - ↑j - 1) / 2)) *
            (η x ^ (r - 1) * (-u x) ^ ((δ - ↑r - ↑j + 1) / 2))
          = (η x ^ r * η x ^ (r - 1)) *
            ((-u x) ^ ((δ - ↑r - ↑j - 1) / 2) * (-u x) ^ ((δ - ↑r - ↑j + 1) / 2)) := by ring
        _ = η x ^ (2 * r - 1) * (-u x) ^ (δ - ↑r - ↑j) := by rw [hηpow, hvpow]
    have hc1sq : c₁ * c₁ = η x ^ (2 * r) * (-u x) ^ (δ - (r : ℝ) - ((j + 1 : ℕ) : ℝ)) := by
      have hηpow : η x ^ r * η x ^ r = η x ^ (2 * r) := by rw [← pow_add]; congr 1; omega
      have hvpow : (-u x) ^ ((δ - (r : ℝ) - (j : ℝ) - 1) / 2) *
          (-u x) ^ ((δ - (r : ℝ) - (j : ℝ) - 1) / 2) =
          (-u x) ^ (δ - (r : ℝ) - ((j + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hv_pos]; congr 1; push_cast; ring
      dsimp only [c₁]
      calc (η x ^ r * (-u x) ^ ((δ - ↑r - ↑j - 1) / 2)) *
            (η x ^ r * (-u x) ^ ((δ - ↑r - ↑j - 1) / 2))
          = (η x ^ r * η x ^ r) *
            ((-u x) ^ ((δ - ↑r - ↑j - 1) / 2) * (-u x) ^ ((δ - ↑r - ↑j - 1) / 2)) := by ring
        _ = η x ^ (2 * r) * (-u x) ^ (δ - ↑r - ↑(j + 1)) := by rw [hηpow, hvpow]
    have hc2sq : c₂ * c₂ =
        η x ^ (2 * (r - 1)) * (-u x) ^ (δ - ((r - 1 : ℕ) : ℝ) - (j : ℝ)) := by
      have hηpow : η x ^ (r - 1) * η x ^ (r - 1) = η x ^ (2 * (r - 1)) := by
        rw [← pow_add]; congr 1; omega
      have hvpow : (-u x) ^ ((δ - (r : ℝ) - (j : ℝ) + 1) / 2) *
          (-u x) ^ ((δ - (r : ℝ) - (j : ℝ) + 1) / 2) =
          (-u x) ^ (δ - ((r - 1 : ℕ) : ℝ) - (j : ℝ)) := by
        rw [← Real.rpow_add hv_pos]; congr 1
        have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hr1]; ring
      dsimp only [c₂]
      calc (η x ^ (r - 1) * (-u x) ^ ((δ - ↑r - ↑j + 1) / 2)) *
            (η x ^ (r - 1) * (-u x) ^ ((δ - ↑r - ↑j + 1) / 2))
          = (η x ^ (r - 1) * η x ^ (r - 1)) *
            ((-u x) ^ ((δ - ↑r - ↑j + 1) / 2) * (-u x) ^ ((δ - ↑r - ↑j + 1) / 2)) := by ring
        _ = η x ^ (2 * (r - 1)) * (-u x) ^ (δ - ↑(r - 1) - ↑j) := by rw [hηpow, hvpow]
    have hyoung := abs_dotProduct_mulVec_le_young_trace hT_psd (c₁ • gradVec u x)
      (c₂ • gradVec η x) hε
    have hsym_cross : (c₁ • gradVec u x) ⬝ᵥ
        (newtonMatrix (r - j - 1) (euclidHessian u x) *ᵥ (c₂ • gradVec η x)) =
        c₁ * c₂ * (gradVec η x ⬝ᵥ
          (newtonMatrix (r - j - 1) (euclidHessian u x) *ᵥ gradVec u x)) := by
      have hcomm := dotProduct_mulVec_comm_of_posSemidef hT_psd (gradVec u x) (gradVec η x)
      simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hcomm]
      ring
    have hterm_a : (c₁ • gradVec u x) ⬝ᵥ
        (newtonMatrix (r - j - 1) (euclidHessian u x) *ᵥ (c₁ • gradVec u x)) =
        (c₁ * c₁) * (gradVec u x ⬝ᵥ
          (newtonMatrix (r - j - 1) (euclidHessian u x) *ᵥ gradVec u x)) := by
      simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
    have hterm_b : (c₂ • gradVec η x) ⬝ᵥ (c₂ • gradVec η x) = (c₂ * c₂) * gradSq η x := by
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, gradVec_dotProduct_self]; ring
    rw [hsym_cross, hterm_a, hterm_b, hc12, hc1sq, hc2sq] at hyoung
    have htr : (newtonMatrix (r - j - 1) (euclidHessian u x)).trace ≤
        (N : ℝ) * elemSymmMatrix (r - j - 1) (euclidHessian u x) := by
      rw [trace_newtonMatrix (by omega)]
      have hS_nn : 0 ≤ elemSymmMatrix (r - j - 1) (euclidHessian u x) := by
        by_cases h0 : r - j - 1 = 0
        · simp [h0, elemSymmMatrix_zero]
        · exact ((isKAdmissibleMatrix_iff k _).mp (hu_adm x hxU)).2 _ (by omega) (by omega)
      have hle : ((N - (r - j - 1) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N _
      exact mul_le_mul_of_nonneg_right hle hS_nn
    have htr_prod : (newtonMatrix (r - j - 1) (euclidHessian u x)).trace / (2 * ε) *
        (η x ^ (2 * (r - 1)) * (-u x) ^ (δ - ((r - 1 : ℕ) : ℝ) - (j : ℝ)) * gradSq η x) ≤
        ((N : ℝ) * L ^ 2 / (2 * ε)) *
          (η x ^ (2 * (r - 1)) * (-u x) ^ (δ - ((r - 1 : ℕ) : ℝ) - (j : ℝ)) *
            elemSymmMatrix (r - j - 1) (euclidHessian u x)) := by
      have hfac_nn : 0 ≤ η x ^ (2 * (r - 1)) * (-u x) ^ (δ - ((r - 1 : ℕ) : ℝ) - (j : ℝ)) :=
        mul_nonneg (pow_nonneg hηx _) (Real.rpow_nonneg hv_pos.le _)
      have h1 : (newtonMatrix (r - j - 1) (euclidHessian u x)).trace * gradSq η x ≤
          (N : ℝ) * elemSymmMatrix (r - j - 1) (euclidHessian u x) * L ^ 2 :=
        mul_le_mul htr (hgrad x) (gradSq_nonneg η x)
          (mul_nonneg (Nat.cast_nonneg _) (by
            by_cases h0 : r - j - 1 = 0
            · simp [h0, elemSymmMatrix_zero]
            · exact ((isKAdmissibleMatrix_iff k _).mp (hu_adm x hxU)).2 _ (by omega) (by omega)))
      have h2 : (newtonMatrix (r - j - 1) (euclidHessian u x)).trace * gradSq η x / (2 * ε) ≤
          ((N : ℝ) * L ^ 2 / (2 * ε)) * elemSymmMatrix (r - j - 1) (euclidHessian u x) := by
        have hdiv := div_le_div_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 * ε by positivity)
        linarith [show (N : ℝ) * elemSymmMatrix (r - j - 1) (euclidHessian u x) * L ^ 2 / (2 * ε) =
          ((N : ℝ) * L ^ 2 / (2 * ε)) * elemSymmMatrix (r - j - 1) (euclidHessian u x) by ring]
      have h3 := mul_le_mul_of_nonneg_left h2 hfac_nn
      linarith [show η x ^ (2 * (r - 1)) * (-u x) ^ (δ - ↑(r - 1) - ↑j) *
            ((newtonMatrix (r - j - 1) (euclidHessian u x)).trace * gradSq η x / (2 * ε)) =
          (newtonMatrix (r - j - 1) (euclidHessian u x)).trace / (2 * ε) *
            (η x ^ (2 * (r - 1)) * (-u x) ^ (δ - ↑(r - 1) - ↑j) * gradSq η x) by ring,
        show η x ^ (2 * (r - 1)) * (-u x) ^ (δ - ↑(r - 1) - ↑j) *
            ((N : ℝ) * L ^ 2 / (2 * ε) * elemSymmMatrix (r - j - 1) (euclidHessian u x)) =
          (N : ℝ) * L ^ 2 / (2 * ε) *
            (η x ^ (2 * (r - 1)) * (-u x) ^ (δ - ↑(r - 1) - ↑j) *
              elemSymmMatrix (r - j - 1) (euclidHessian u x)) by ring]
    have hcomb := hyoung.trans (add_le_add le_rfl htr_prod)
    have hg_nn : 0 ≤ gradSq u x ^ j := pow_nonneg (gradSq_nonneg u x) j
    have hmul := mul_le_mul_of_nonneg_left hcomb hg_nn
    have hlhs : |η x ^ (2 * r - 1) * (-u x) ^ (δ - (r : ℝ) - (j : ℝ)) * gradSq u x ^ j *
          (gradVec η x ⬝ᵥ (newtonMatrix (r - j - 1) (euclidHessian u x) *ᵥ gradVec u x))| =
        gradSq u x ^ j * |η x ^ (2 * r - 1) * (-u x) ^ (δ - (r : ℝ) - (j : ℝ)) *
          (gradVec η x ⬝ᵥ (newtonMatrix (r - j - 1) (euclidHessian u x) *ᵥ gradVec u x))| := by
      calc |η x ^ (2 * r - 1) * (-u x) ^ (δ - (r : ℝ) - (j : ℝ)) * gradSq u x ^ j *
            (gradVec η x ⬝ᵥ (newtonMatrix (r - j - 1) (euclidHessian u x) *ᵥ gradVec u x))|
          = |gradSq u x ^ j * (η x ^ (2 * r - 1) * (-u x) ^ (δ - (r : ℝ) - (j : ℝ)) *
              (gradVec η x ⬝ᵥ (newtonMatrix (r - j - 1) (euclidHessian u x) *ᵥ gradVec u x)))| := by
            congr 1; ring
        _ = |gradSq u x ^ j| * |η x ^ (2 * r - 1) * (-u x) ^ (δ - (r : ℝ) - (j : ℝ)) *
              (gradVec η x ⬝ᵥ (newtonMatrix (r - j - 1) (euclidHessian u x) *ᵥ gradVec u x))| :=
            abs_mul _ _
        _ = _ := by rw [abs_of_nonneg hg_nn]
    rw [hlhs, hsub_eq, hsub_eq', Nat.add_sub_cancel]
    linarith
  have hint_rhs : IntegrableOn
      (fun x ↦ (ε / 2) * (η x ^ (2 * r) * (-u x) ^ (δ - (r : ℝ) - ((j + 1 : ℕ) : ℝ)) *
        gradSq u x ^ (j + 1 - 1) *
        (gradVec u x ⬝ᵥ (newtonMatrix (r - (j + 1)) (euclidHessian u x) *ᵥ gradVec u x))) +
      ((N : ℝ) * L ^ 2 / (2 * ε)) * (η x ^ (2 * (r - 1)) *
        (-u x) ^ (δ - ((r - 1 : ℕ) : ℝ) - (j : ℝ)) * gradSq u x ^ j *
        elemSymmMatrix (r - 1 - j) (euclidHessian u x))) (tsupport η) volume :=
    (hint_b.const_mul (ε / 2)).add (hint_j.const_mul ((N : ℝ) * L ^ 2 / (2 * ε)))
  calc |twCross η u r j δ|
      ≤ ∫ x in tsupport η,
          |η x ^ (2 * r - 1) * (-u x) ^ (δ - (r : ℝ) - (j : ℝ)) * gradSq u x ^ j *
            (gradVec η x ⬝ᵥ (newtonMatrix (r - j - 1) (euclidHessian u x) *ᵥ gradVec u x))|
          ∂volume := by
        simpa [twCross, Real.norm_eq_abs] using norm_integral_le_integral_norm
          (μ := volume.restrict (tsupport η))
          (fun x ↦ η x ^ (2 * r - 1) * (-u x) ^ (δ - (r : ℝ) - (j : ℝ)) * gradSq u x ^ j *
            (gradVec η x ⬝ᵥ (newtonMatrix (r - j - 1) (euclidHessian u x) *ᵥ gradVec u x)))
    _ ≤ ∫ x in tsupport η,
          ((ε / 2) * (η x ^ (2 * r) * (-u x) ^ (δ - (r : ℝ) - ((j + 1 : ℕ) : ℝ)) *
            gradSq u x ^ (j + 1 - 1) *
            (gradVec u x ⬝ᵥ (newtonMatrix (r - (j + 1)) (euclidHessian u x) *ᵥ gradVec u x))) +
          ((N : ℝ) * L ^ 2 / (2 * ε)) * (η x ^ (2 * (r - 1)) *
            (-u x) ^ (δ - ((r - 1 : ℕ) : ℝ) - (j : ℝ)) * gradSq u x ^ j *
            elemSymmMatrix (r - 1 - j) (euclidHessian u x))) ∂volume :=
        setIntegral_mono_on hint_c.abs hint_rhs (isClosed_tsupport _).measurableSet hpt
    _ = (ε / 2) * twB η u r (j + 1) δ + ((N : ℝ) * L ^ 2 / (2 * ε)) * twJ η u (r - 1) j δ := by
        rw [integral_add (hint_b.const_mul _) (hint_j.const_mul _),
          integral_const_mul, integral_const_mul]
        rfl

/-- **One-Step IBP Identity** for $J_{r, 0}(\delta)$ ($r \ge 1$):
$$
  r\, J_{r, 0}(\delta) + (r - \delta)\, B_{r, 1}(\delta) = -2r\, \mathrm{cross}_{r, 0}(\delta).
$$ -/
public theorem one_ibp_elemSymmMatrix {r : ℕ} (hr : 1 ≤ r)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {u η : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 3 u U)
    (hu_neg : ∀ x ∈ U, u x < 0) (hη : ContDiff ℝ 1 η) (hη_supp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ U) (δ : ℝ) :
    (r : ℝ) * twJ η u r 0 δ + ((r : ℝ) - δ) * twB η u r 1 δ =
      -2 * (r : ℝ) * twCross η u r 0 δ := by
  let ψ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ η x ^ (2 * r) * (-u x) ^ (δ - (r : ℝ))
  have hψ_sub : tsupport ψ ⊆ tsupport η := by
    refine closure_minimal ?_ (isClosed_tsupport η)
    intro x hx
    by_contra hnot
    have h0 : η x = 0 := image_eq_zero_of_notMem_tsupport hnot
    have hpow0 : η x ^ (2 * r) = 0 := by rw [h0, zero_pow (by omega)]
    exact (Function.mem_support.mp hx) (by simp [ψ, hpow0])
  have hψ_supp : HasCompactSupport ψ :=
    hη_supp.of_isClosed_subset (isClosed_tsupport ψ) hψ_sub
  have hψ_cd : ContDiff ℝ 1 ψ := by
    refine contDiff_of_contDiffOn_of_tsupport_subset hU ?_ (hψ_sub.trans hη_sub)
    intro x hx
    have hux : ContDiffAt ℝ 3 u x := hu.contDiffAt (hU.mem_nhds hx)
    have hneg_ne : -u x ≠ 0 := ne_of_gt (neg_pos.mpr (hu_neg x hx))
    exact ((hη.contDiffAt.pow (2 * r)).mul
      ((hux.of_le (by norm_num)).neg.rpow_const_of_ne hneg_ne)).contDiffWithinAt
  have hpiola := integral_mul_trace_newtonMatrix_hessian hU hu (hu.of_le (by norm_num))
    hψ_cd hψ_supp (hψ_sub.trans hη_sub) (r - 1)
  have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
  have hlhs_eq : ∫ x in tsupport ψ,
        ψ x * (newtonMatrix (r - 1) (euclidHessian u x) * euclidHessian u x).trace ∂volume =
      (r : ℝ) * twJ η u r 0 δ := by
    have hsub_int : ∫ x in tsupport ψ,
          ψ x * (newtonMatrix (r - 1) (euclidHessian u x) * euclidHessian u x).trace ∂volume =
        ∫ x in tsupport η,
          ψ x * (newtonMatrix (r - 1) (euclidHessian u x) * euclidHessian u x).trace ∂volume := by
      rw [← integral_indicator (isClosed_tsupport _).measurableSet,
        ← integral_indicator (isClosed_tsupport _).measurableSet]
      congr 1; ext x
      by_cases hx : x ∈ tsupport ψ
      · simp [hx, hψ_sub hx]
      · have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
        by_cases hx' : x ∈ tsupport η <;> simp [hx, hx', h0]
    rw [hsub_int, twJ, ← integral_const_mul]
    refine setIntegral_congr_fun (isClosed_tsupport _).measurableSet fun x _ ↦ ?_
    rw [trace_newtonMatrix_mul, hr1]
    simp only [ψ, Nat.sub_zero, Nat.cast_zero, sub_zero, pow_zero, mul_one]
    ring
  have hrhs_eq : ∫ x in tsupport ψ,
        gradVec ψ x ⬝ᵥ (newtonMatrix (r - 1) (euclidHessian u x) *ᵥ gradVec u x) ∂volume =
      2 * (r : ℝ) * twCross η u r 0 δ - (δ - (r : ℝ)) * twB η u r 1 δ := by
    have hsub_int : ∫ x in tsupport ψ,
          gradVec ψ x ⬝ᵥ (newtonMatrix (r - 1) (euclidHessian u x) *ᵥ gradVec u x) ∂volume =
        ∫ x in tsupport η,
          gradVec ψ x ⬝ᵥ (newtonMatrix (r - 1) (euclidHessian u x) *ᵥ gradVec u x) ∂volume := by
      rw [← integral_indicator (isClosed_tsupport _).measurableSet,
        ← integral_indicator (isClosed_tsupport _).measurableSet]
      congr 1; ext x
      by_cases hx : x ∈ tsupport ψ
      · simp [hx, hψ_sub hx]
      · have h0 : gradVec ψ x = 0 := funext fun i ↦ pderiv_eq_zero_of_notMem_tsupport hx
        by_cases hx' : x ∈ tsupport η <;> simp [hx, hx', h0]
    rw [hsub_int]
    have hpt : ∀ x ∈ tsupport η,
        gradVec ψ x ⬝ᵥ (newtonMatrix (r - 1) (euclidHessian u x) *ᵥ gradVec u x) =
        2 * (r : ℝ) * (η x ^ (2 * r - 1) * (-u x) ^ (δ - (r : ℝ) - (0 : ℕ)) * gradSq u x ^ 0 *
          (gradVec η x ⬝ᵥ (newtonMatrix (r - 0 - 1) (euclidHessian u x) *ᵥ gradVec u x))) -
        (δ - (r : ℝ)) * (η x ^ (2 * r) * (-u x) ^ (δ - (r : ℝ) - (1 : ℕ)) * gradSq u x ^ (1 - 1) *
          (gradVec u x ⬝ᵥ (newtonMatrix (r - 1) (euclidHessian u x) *ᵥ gradVec u x))) := by
      intro x hx
      have hxU : x ∈ U := hη_sub hx
      have hux : ContDiffAt ℝ 3 u x := hu.contDiffAt (hU.mem_nhds hxU)
      have hneg_ne : -u x ≠ 0 := ne_of_gt (neg_pos.mpr (hu_neg x hxU))
      have hgrad_ψ : gradVec ψ x =
          (2 * (r : ℝ) * η x ^ (2 * r - 1) * (-u x) ^ (δ - (r : ℝ))) • gradVec η x -
          ((δ - (r : ℝ)) * η x ^ (2 * r) * (-u x) ^ (δ - (r : ℝ) - 1)) • gradVec u x := by
        ext i
        have hd1 : DifferentiableAt ℝ (fun y ↦ η y ^ (2 * r)) x :=
          (hη.differentiable one_ne_zero x).pow (2 * r)
        have hd2 : DifferentiableAt ℝ (fun y ↦ (-u y) ^ (δ - (r : ℝ))) x :=
          ((hux.of_le (by norm_num)).neg.rpow_const_of_ne hneg_ne).differentiableAt one_ne_zero
        have hd_negu : DifferentiableAt ℝ (fun y ↦ -u y) x :=
          (hux.differentiableAt (by norm_num)).neg
        simp only [gradVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ψ]
        rw [pderiv_mul hd1 hd2, pderiv_pow (hη.differentiable one_ne_zero x) (2 * r),
          pderiv_rpow hd_negu hneg_ne, pderiv_neg]
        push_cast; ring
      rw [hgrad_ψ, sub_dotProduct, smul_dotProduct, smul_dotProduct]
      simp only [smul_eq_mul, Nat.sub_zero, Nat.cast_zero, sub_zero, pow_zero, mul_one,
        Nat.cast_one, Nat.sub_self]
      ring
    rw [setIntegral_congr_fun (isClosed_tsupport _).measurableSet hpt]
    have hc := twCross_integrableOn hU hu hu_neg hη hη_supp hη_sub r 0 δ
    have hb := twB_integrableOn hU hu hu_neg hη hη_supp hη_sub r 1 δ
    rw [integral_sub (hc.const_mul _) (hb.const_mul _), integral_const_mul, integral_const_mul]
    rfl
  rw [hlhs_eq, hrhs_eq] at hpiola
  linarith

/-- **Trudinger–Wang Identity** for $1 \le j < r \le N$:
$$
  (r + j)\, J_{r, j}(\delta) + (r + j - \delta)\, B_{r, j + 1}(\delta)
  = 2j\, B_{r, j}(\delta) - 2r\, \mathrm{cross}_{r, j}(\delta).
$$ -/
public theorem tw_magic_identity {r j : ℕ} (hj1 : 1 ≤ j) (hjr : j < r)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {u η : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 3 u U)
    (hu_neg : ∀ x ∈ U, u x < 0) (hη : ContDiff ℝ 1 η) (hη_supp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ U) (δ : ℝ) :
    ((r + j : ℕ) : ℝ) * twJ η u r j δ + ((r : ℝ) + (j : ℝ) - δ) * twB η u r (j + 1) δ =
      2 * (j : ℝ) * twB η u r j δ - 2 * (r : ℝ) * twCross η u r j δ := by
  set m : ℕ := r - j
  have hm1 : 1 ≤ m := by omega
  have hm_pred : m - 1 + 1 = m := Nat.sub_add_cancel hm1
  let β : ℝ := δ - (r : ℝ) - (j : ℝ)
  let F : Fin N → EuclideanSpace ℝ (Fin N) → ℝ := fun i x ↦
    η x ^ (2 * r) * (-u x) ^ β * gradSq u x ^ j *
      ∑ l : Fin N, newtonMatrix (m - 1) (euclidHessian u x) i l * pderiv l u x
  have hF_sub : ∀ i, tsupport (F i) ⊆ tsupport η := fun i ↦ by
    refine closure_minimal ?_ (isClosed_tsupport η)
    intro x hx
    by_contra hnot
    have h0 : η x = 0 := image_eq_zero_of_notMem_tsupport hnot
    have hpow0 : η x ^ (2 * r) = 0 := by rw [h0, zero_pow (by omega)]
    exact (Function.mem_support.mp hx) (by simp [F, hpow0])
  have hF_supp : ∀ i, HasCompactSupport (F i) := fun i ↦
    hη_supp.of_isClosed_subset (isClosed_tsupport (F i)) (hF_sub i)
  have hF_cd : ∀ i, ContDiff ℝ 1 (F i) := fun i ↦ by
    refine contDiff_of_contDiffOn_of_tsupport_subset hU ?_ ((hF_sub i).trans hη_sub)
    intro x hx
    have hux : ContDiffAt ℝ 3 u x := hu.contDiffAt (hU.mem_nhds hx)
    have hneg_ne : -u x ≠ 0 := ne_of_gt (neg_pos.mpr (hu_neg x hx))
    refine ((((hη.contDiffAt.pow (2 * r)).mul
      ((hux.of_le (by norm_num)).neg.rpow_const_of_ne hneg_ne)).mul
      ((contDiffAt_gradSq (hux.of_le (by norm_num))).pow j)).mul
      (ContDiffAt.sum fun l _ ↦ (contDiffAt_newtonMatrix_hessianMatrix hux (m - 1) i l).mul
        (contDiffAt_pderiv (m := 1) (hux.of_le (by norm_num))))).contDiffWithinAt
  have hzero : ∑ i : Fin N, ∫ x, pderiv i (F i) x ∂volume = 0 :=
    Finset.sum_eq_zero fun i _ ↦ integral_pderiv_eq_zero (hF_cd i) (hF_supp i) i
  have hF_pd_int : ∀ i, Integrable (pderiv i (F i)) volume := fun i ↦ by
    have hcont : Continuous (pderiv i (F i)) := continuous_iff_continuousAt.mpr fun x ↦
      (contDiffAt_pderiv (m := 0) (hF_cd i).contDiffAt).continuousAt
    have hsupp : HasCompactSupport (pderiv i (F i)) := (hF_supp i).mono' fun x hx ↦ by
      by_contra h0
      exact (Function.mem_support.mp hx) (pderiv_eq_zero_of_notMem_tsupport h0)
    exact hcont.integrable_of_hasCompactSupport hsupp
  rw [← integral_finset_sum_aux Finset.univ fun i _ ↦ hF_pd_int i] at hzero
  have hsub_eq : r - (j + 1) = m - 1 := by omega
  have hsub_eq2 : r - j - 1 = m - 1 := by omega
  have hsum_eq : ∀ x, (∑ i : Fin N, pderiv i (F i) x) =
      (tsupport η).indicator (fun x ↦
        2 * (r : ℝ) * (η x ^ (2 * r - 1) * (-u x) ^ (δ - (r : ℝ) - (j : ℝ)) * gradSq u x ^ j *
          (gradVec η x ⬝ᵥ (newtonMatrix (r - j - 1) (euclidHessian u x) *ᵥ gradVec u x))) -
        β * (η x ^ (2 * r) * (-u x) ^ (δ - (r : ℝ) - ((j + 1 : ℕ) : ℝ)) *
          gradSq u x ^ (j + 1 - 1) *
          (gradVec u x ⬝ᵥ (newtonMatrix (r - (j + 1)) (euclidHessian u x) *ᵥ gradVec u x))) +
        ((r + j : ℕ) : ℝ) * (η x ^ (2 * r) * (-u x) ^ (δ - (r : ℝ) - (j : ℝ)) * gradSq u x ^ j *
          elemSymmMatrix (r - j) (euclidHessian u x)) -
        2 * (j : ℝ) * (η x ^ (2 * r) * (-u x) ^ (δ - (r : ℝ) - (j : ℝ)) * gradSq u x ^ (j - 1) *
          (gradVec u x ⬝ᵥ (newtonMatrix (r - j) (euclidHessian u x) *ᵥ gradVec u x)))) x := by
    intro x
    by_cases hx : x ∈ tsupport η
    · rw [indicator_of_mem hx]
      have hxU : x ∈ U := hη_sub hx
      have hux : ContDiffAt ℝ 3 u x := hu.contDiffAt (hU.mem_nhds hxU)
      have hux2 : ContDiffAt ℝ 2 u x := hux.of_le (by norm_num)
      have hneg_ne : -u x ≠ 0 := ne_of_gt (neg_pos.mpr (hu_neg x hxU))
      have hd_η : DifferentiableAt ℝ (fun y ↦ η y ^ (2 * r)) x :=
        (hη.differentiable one_ne_zero x).fun_pow (2 * r)
      have hd_v : DifferentiableAt ℝ (fun y ↦ (-u y) ^ β) x :=
        ((hux.of_le (by norm_num)).neg.rpow_const_of_ne hneg_ne).differentiableAt one_ne_zero
      have hd_negu : DifferentiableAt ℝ (fun y ↦ -u y) x :=
        (hux.differentiableAt (by norm_num)).fun_neg
      have hd_g : DifferentiableAt ℝ (fun y ↦ gradSq u y ^ j) x :=
        ((contDiffAt_gradSq hux2).pow j).differentiableAt one_ne_zero
      have hT_diff : ∀ i l, DifferentiableAt ℝ
          (fun y ↦ newtonMatrix (m - 1) (euclidHessian u y) i l) x :=
        fun i l ↦ differentiableAt_newtonMatrix_hessianMatrix hux (m - 1) i l
      have hu_diff : ∀ l, DifferentiableAt ℝ (pderiv l u) x := fun l ↦
        (contDiffAt_pderiv (m := 1) hux2).differentiableAt one_ne_zero
      let V : Fin N → EuclideanSpace ℝ (Fin N) → ℝ := fun i y ↦
        ∑ l : Fin N, newtonMatrix (m - 1) (euclidHessian u y) i l * pderiv l u y
      have hd_V : ∀ i, DifferentiableAt ℝ (V i) x := fun i ↦
        DifferentiableAt.fun_sum fun l _ ↦ (hT_diff i l).fun_mul (hu_diff l)
      have hexp : ∀ i, pderiv i (F i) x =
          (2 * (r : ℝ) * η x ^ (2 * r - 1) * (-u x) ^ β * gradSq u x ^ j *
            (pderiv i η x * V i x)) +
          (-β * η x ^ (2 * r) * (-u x) ^ (β - 1) * gradSq u x ^ j *
            (pderiv i u x * V i x)) +
          (η x ^ (2 * r) * (-u x) ^ β *
            ((j : ℝ) * gradSq u x ^ (j - 1) * pderiv i (gradSq u) x * V i x)) +
          (η x ^ (2 * r) * (-u x) ^ β * gradSq u x ^ j * pderiv i (V i) x) := fun i ↦ by
        have hF_eq : F i = fun y ↦
            ((η y ^ (2 * r) * (-u y) ^ β) * gradSq u y ^ j) * V i y := rfl
        rw [hF_eq, pderiv_mul ((hd_η.fun_mul hd_v).fun_mul hd_g) (hd_V i),
          pderiv_mul (hd_η.fun_mul hd_v) hd_g, pderiv_mul hd_η hd_v,
          pderiv_pow (hη.differentiable one_ne_zero x) (2 * r),
          pderiv_rpow hd_negu hneg_ne, pderiv_neg,
          pderiv_pow ((contDiffAt_gradSq hux2).differentiableAt one_ne_zero) j]
        push_cast; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hT1 : (∑ i : Fin N, pderiv i η x * V i x) =
          gradVec η x ⬝ᵥ (newtonMatrix (m - 1) (euclidHessian u x) *ᵥ gradVec u x) := by
        simp [V, dotProduct, Matrix.mulVec, gradVec]
      have hT2 : (∑ i : Fin N, pderiv i u x * V i x) =
          gradVec u x ⬝ᵥ (newtonMatrix (m - 1) (euclidHessian u x) *ᵥ gradVec u x) := by
        simp [V, dotProduct, Matrix.mulVec, gradVec]
      have hA_sym : ∀ i q, euclidHessian u x q i = euclidHessian u x i q := fun i q ↦ by
        have hh := hessianMatrix_isHermitian hux2
        have ht : (euclidHessian u x)ᵀ = euclidHessian u x := by
          simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hh
        exact congrFun (congrFun ht i) q
      have hT3 : (∑ i : Fin N, (j : ℝ) * gradSq u x ^ (j - 1) * pderiv i (gradSq u) x * V i x) =
          2 * (j : ℝ) * gradSq u x ^ j * elemSymmMatrix m (euclidHessian u x) -
          2 * (j : ℝ) * gradSq u x ^ (j - 1) *
            (gradVec u x ⬝ᵥ (newtonMatrix m (euclidHessian u x) *ᵥ gradVec u x)) := by
        have hinner : (∑ i : Fin N, pderiv i (gradSq u) x * V i x) =
            2 * (gradSq u x * elemSymmMatrix m (euclidHessian u x) -
              gradVec u x ⬝ᵥ (newtonMatrix m (euclidHessian u x) *ᵥ gradVec u x)) := by
          simp_rw [pderiv_gradSq hux2, V]
          have hAT : euclidHessian u x * newtonMatrix (m - 1) (euclidHessian u x) =
              elemSymmMatrix m (euclidHessian u x) • (1 : Matrix (Fin N) (Fin N) ℝ) -
                newtonMatrix m (euclidHessian u x) := by
            have hrec := newtonMatrix_succ (m - 1) (euclidHessian u x)
            rw [hm_pred] at hrec
            rw [hrec]; abel
          have hmul : (∑ i : Fin N,
                (2 * ∑ q : Fin N, pderiv q u x * euclidHessian u x i q) *
                  ∑ l : Fin N, newtonMatrix (m - 1) (euclidHessian u x) i l * pderiv l u x) =
              2 * (gradVec u x ⬝ᵥ
                ((euclidHessian u x * newtonMatrix (m - 1) (euclidHessian u x)) *ᵥ
                  gradVec u x)) := by
            simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, gradVec, Finset.mul_sum,
              Finset.sum_mul]
            conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hA_sym i q]; ring
          rw [hmul, hAT, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            dotProduct_sub, dotProduct_smul, smul_eq_mul, gradVec_dotProduct_self]
          ring
        have hstep : (∑ i : Fin N, (j : ℝ) * gradSq u x ^ (j - 1) *
              pderiv i (gradSq u) x * V i x) =
            (j : ℝ) * gradSq u x ^ (j - 1) * ∑ i : Fin N, pderiv i (gradSq u) x * V i x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hstep, hinner]
        have hjpow : gradSq u x ^ (j - 1) * gradSq u x = gradSq u x ^ j := by
          rw [← pow_succ, Nat.sub_add_cancel hj1]
        calc (j : ℝ) * gradSq u x ^ (j - 1) *
              (2 * (gradSq u x * elemSymmMatrix m (euclidHessian u x) -
                gradVec u x ⬝ᵥ (newtonMatrix m (euclidHessian u x) *ᵥ gradVec u x)))
            = 2 * (j : ℝ) * (gradSq u x ^ (j - 1) * gradSq u x) *
                elemSymmMatrix m (euclidHessian u x) -
              2 * (j : ℝ) * gradSq u x ^ (j - 1) *
                (gradVec u x ⬝ᵥ (newtonMatrix m (euclidHessian u x) *ᵥ gradVec u x)) := by ring
          _ = _ := by rw [hjpow]
      have hT4 : (∑ i : Fin N, pderiv i (V i) x) =
          (m : ℝ) * elemSymmMatrix m (euclidHessian u x) := by
        have hVi : ∀ i, pderiv i (V i) x =
            ∑ l : Fin N, (pderiv i (fun y ↦ newtonMatrix (m - 1) (euclidHessian u y) i l) x *
              pderiv l u x +
              newtonMatrix (m - 1) (euclidHessian u x) i l * euclidHessian u x i l) := fun i ↦ by
          dsimp only [V]
          rw [pderiv_sum Finset.univ fun l _ ↦ (hT_diff i l).fun_mul (hu_diff l)]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [pderiv_mul (hT_diff i l) (hu_diff l), pderiv_pderiv_eq_hessianMatrix]
        simp_rw [hVi, Finset.sum_add_distrib]
        have hdiv : (∑ i : Fin N, ∑ l : Fin N,
              pderiv i (fun y ↦ newtonMatrix (m - 1) (euclidHessian u y) i l) x * pderiv l u x) =
            0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          rw [← Finset.sum_mul]
          have h0 := sum_fderiv_newtonMatrix_hessianMatrix_eq_zero hux (m - 1) l
          simpa [pderiv] using congrArg (· * pderiv l u x) h0
        rw [hdiv, zero_add]
        have htr_eq : (∑ i : Fin N, ∑ l : Fin N,
              newtonMatrix (m - 1) (euclidHessian u x) i l * euclidHessian u x i l) =
            (newtonMatrix (m - 1) (euclidHessian u x) * euclidHessian u x).trace := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hA_sym i l]
        rw [htr_eq, trace_newtonMatrix_mul, hm_pred]
      rw [hT1, hT2, hT3, hT4, hsub_eq, hsub_eq2, Nat.add_sub_cancel]
      have hβ1 : δ - (r : ℝ) - ((j + 1 : ℕ) : ℝ) = β - 1 := by dsimp only [β]; push_cast; ring
      have hrj_cast : ((r + j : ℕ) : ℝ) = 2 * (j : ℝ) + (m : ℝ) := by
        have hnat : r + j = 2 * j + m := by omega
        exact_mod_cast hnat
      rw [hβ1, hrj_cast]
      dsimp only [m, β]
      ring
    · rw [indicator_of_notMem hx]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      exact pderiv_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hF_sub i hmem)
  simp_rw [hsum_eq] at hzero
  rw [integral_indicator (isClosed_tsupport _).measurableSet] at hzero
  have hc := twCross_integrableOn hU hu hu_neg hη hη_supp hη_sub r j δ
  have hb1 := twB_integrableOn hU hu hu_neg hη hη_supp hη_sub r (j + 1) δ
  have hj_int := twJ_integrableOn hU hu hu_neg hη hη_supp hη_sub r j δ
  have hb0 := twB_integrableOn hU hu hu_neg hη hη_supp hη_sub r j δ
  have h1 : IntegrableOn (fun x ↦
      2 * (r : ℝ) * (η x ^ (2 * r - 1) * (-u x) ^ (δ - (r : ℝ) - (j : ℝ)) * gradSq u x ^ j *
        (gradVec η x ⬝ᵥ (newtonMatrix (r - j - 1) (euclidHessian u x) *ᵥ gradVec u x))))
      (tsupport η) volume := hc.const_mul _
  have h2 : IntegrableOn (fun x ↦
      β * (η x ^ (2 * r) * (-u x) ^ (δ - (r : ℝ) - ((j + 1 : ℕ) : ℝ)) *
        gradSq u x ^ (j + 1 - 1) *
        (gradVec u x ⬝ᵥ (newtonMatrix (r - (j + 1)) (euclidHessian u x) *ᵥ gradVec u x))))
      (tsupport η) volume := hb1.const_mul _
  have h3 : IntegrableOn (fun x ↦
      ((r + j : ℕ) : ℝ) * (η x ^ (2 * r) * (-u x) ^ (δ - (r : ℝ) - (j : ℝ)) * gradSq u x ^ j *
        elemSymmMatrix (r - j) (euclidHessian u x)))
      (tsupport η) volume := hj_int.const_mul _
  have h4 : IntegrableOn (fun x ↦
      2 * (j : ℝ) * (η x ^ (2 * r) * (-u x) ^ (δ - (r : ℝ) - (j : ℝ)) * gradSq u x ^ (j - 1) *
        (gradVec u x ⬝ᵥ (newtonMatrix (r - j) (euclidHessian u x) *ᵥ gradVec u x))))
      (tsupport η) volume := hb0.const_mul _
  have h12 : IntegrableOn (fun x ↦
      2 * (r : ℝ) * (η x ^ (2 * r - 1) * (-u x) ^ (δ - (r : ℝ) - (j : ℝ)) * gradSq u x ^ j *
        (gradVec η x ⬝ᵥ (newtonMatrix (r - j - 1) (euclidHessian u x) *ᵥ gradVec u x))) -
      β * (η x ^ (2 * r) * (-u x) ^ (δ - (r : ℝ) - ((j + 1 : ℕ) : ℝ)) *
        gradSq u x ^ (j + 1 - 1) *
        (gradVec u x ⬝ᵥ (newtonMatrix (r - (j + 1)) (euclidHessian u x) *ᵥ gradVec u x))))
      (tsupport η) volume := h1.sub h2
  have h123 : IntegrableOn (fun x ↦
      2 * (r : ℝ) * (η x ^ (2 * r - 1) * (-u x) ^ (δ - (r : ℝ) - (j : ℝ)) * gradSq u x ^ j *
        (gradVec η x ⬝ᵥ (newtonMatrix (r - j - 1) (euclidHessian u x) *ᵥ gradVec u x))) -
      β * (η x ^ (2 * r) * (-u x) ^ (δ - (r : ℝ) - ((j + 1 : ℕ) : ℝ)) *
        gradSq u x ^ (j + 1 - 1) *
        (gradVec u x ⬝ᵥ (newtonMatrix (r - (j + 1)) (euclidHessian u x) *ᵥ gradVec u x))) +
      ((r + j : ℕ) : ℝ) * (η x ^ (2 * r) * (-u x) ^ (δ - (r : ℝ) - (j : ℝ)) * gradSq u x ^ j *
        elemSymmMatrix (r - j) (euclidHessian u x)))
      (tsupport η) volume := h12.add h3
  rw [integral_sub h123 h4, integral_add h12 h3, integral_sub h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hzero
  change 2 * (r : ℝ) * twCross η u r j δ - β * twB η u r (j + 1) δ +
    ((r + j : ℕ) : ℝ) * twJ η u r j δ - 2 * (j : ℝ) * twB η u r j δ = 0 at hzero
  dsimp only [β] at hzero
  linarith

end Integration

end TauCeti.PDE
