/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.GardingCone

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.FDeriv.Adjugate
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport

/-!
# Divergence-Free Newton Tensors, Integration by Parts, and Smooth Mass Comparison

Analytical integral identities and total mass comparison for smooth $k$-Hessian operators
$S_k(D^2 u)$ on $\mathbb{R}^N$:

1. **Divergence-free Newton tensors & integration by parts**: for $C^3$ functions $u$, every row of
   $T_m(D^2 u)$ is divergence-free ($\sum_j \partial_j (T_m(D^2 u)_{ij}) = 0$), yielding first- and
   second-order integration-by-parts identities against compactly supported test functions.
2. **Smooth Total Mass Comparison**: for $1 \le j \le k \le N$ and $u, v \in C^3(D)$ with
   $D^2 u, D^2 v \in \overline{\Gamma}_k$, if $G = \{x \in D \mid u(x) < v(x)\}$ has
   $\overline{G} \subseteq D$ compact, then $\int_G S_j(D^2 v) \le \int_G S_j(D^2 u)$.

## Main declarations

* `TauCeti.PDE.hessianMatrix_isHermitian_of_contDiffAt`, `TauCeti.PDE.contDiffAt_hessianMatrix`,
  `TauCeti.PDE.contDiffOn_hessianMatrix`, `TauCeti.PDE.sum_fderiv_newtonTensor_eq_zero`,
  `TauCeti.PDE.integral_divergence_euclideanSpace_eq_zero`,
  `TauCeti.PDE.integral_mul_trace_newtonTensor_hessian`,
  `TauCeti.PDE.integral_mul_trace_newtonTensor_hessian_eq_swap`,
  `TauCeti.PDE.mul_integral_mul_kHessianOp_eq_trace_hessian_cutoff`.
* `TauCeti.PDE.integral_kHessianOp_le_of_lt_subset`.

## Source correspondence

* D. A. Labutin (2002), Duke Math. J. 111, 1–49;
  N. C. Phuc & I. E. Verbitsky (2008), Ann. of Math. 168, 859–914.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric Polynomial Set
open scoped ENNReal Matrix Matrix.Norms.Operator NNReal Topology

namespace TauCeti.PDE

/-! ### 1. Symmetry, Divergence-Free Newton Tensors, and Integration by Parts -/

section DivergenceFreeAndIBP

variable {N : ℕ}

private lemma continuous_sum_fin {α : Type*} [TopologicalSpace α]
    {f : Fin N → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : Fin N, f i x) := by
  have h : ∀ t : Finset (Fin N), Continuous (fun x ↦ ∑ i ∈ t, f i x) := fun t ↦ by
    induction t using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s _ ih =>
      have hadd : Continuous (fun x ↦ f a x + ∑ i ∈ s, f i x) := (hf a).add ih
      simpa only [Finset.sum_cons] using hadd
  exact h Finset.univ

private lemma continuousOn_sum_fin {α : Type*} [TopologicalSpace α] {D : Set α}
    {f : Fin N → α → ℝ} (hf : ∀ i, ContinuousOn (f i) D) :
    ContinuousOn (fun x ↦ ∑ i : Fin N, f i x) D := by
  have h : ∀ t : Finset (Fin N), ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) D := fun t ↦ by
    induction t using Finset.cons_induction with
    | empty => simpa using continuousOn_const
    | cons a s _ ih =>
      have hadd : ContinuousOn (fun x ↦ f a x + ∑ i ∈ s, f i x) D := (hf a).add ih
      simpa only [Finset.sum_cons] using hadd
  exact h Finset.univ

private def matrixOfCLM : (Fin N → Fin N → ℝ) →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private def matrixEntryCLM (i j : Fin N) : Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

theorem continuous_trace_matrix :
    Continuous (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M.trace) :=
  continuous_sum_fin fun i ↦ (matrixEntryCLM i i).continuous

/-- Smoothness of the first partial derivative `y ↦ fderiv ℝ u y v`. -/
theorem contDiffAt_fderiv_apply {n : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ (n + 1 : ℕ) u x)
    (v : EuclideanSpace ℝ (Fin N)) :
    ContDiffAt ℝ (n : ℕ) (fun y ↦ fderiv ℝ u y v) x := by
  have h1 : ContDiffAt ℝ (n : ℕ) (fderiv ℝ u) x :=
    hu.fderiv_right (m := (n : ℕ)) (by norm_cast)
  exact h1.clm_apply contDiffAt_const

/-- Smoothness of each entry of `euclidHessian u`. -/
theorem lpv_cda_hessMat_apply {n : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ (n + 2 : ℕ) u x) (i j : Fin N) :
    ContDiffAt ℝ (n : ℕ) (fun y ↦ euclidHessian u y i j) x := by
  have h1 : ContDiffAt ℝ (n + 1 : ℕ) (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x :=
    contDiffAt_fderiv_apply (n := n + 1) hu (EuclideanSpace.single j 1)
  simpa only [euclidHessian_apply] using
    contDiffAt_fderiv_apply (n := n) h1 (EuclideanSpace.single i 1)

/-- Smoothness of `euclidHessian u` at a point. -/
theorem contDiffAt_hessianMatrix {n : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ (n + 2 : ℕ) u x) :
    ContDiffAt ℝ (n : ℕ) (euclidHessian u) x := by
  have hpi : ContDiffAt ℝ (n : ℕ) (fun y (i j : Fin N) ↦ euclidHessian u y i j) x :=
    contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ lpv_cda_hessMat_apply hu i j
  exact (matrixOfCLM.contDiff.contDiffAt).comp x hpi

/-- Smoothness of `euclidHessian u` on an open set. -/
theorem contDiffOn_hessianMatrix {n : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin N))} (hD : IsOpen D)
    (hu : ContDiffOn ℝ (n + 2 : ℕ) u D) :
    ContDiffOn ℝ (n : ℕ) (euclidHessian u) D := fun _ hx ↦
  (contDiffAt_hessianMatrix (hu.contDiffAt (hD.mem_nhds hx))).contDiffWithinAt

/-- The classical Hessian matrix of a $C^2$ function is symmetric (`IsHermitian`). -/
theorem hessianMatrix_isHermitian_of_contDiffAt {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ 2 u x) :
    (euclidHessian u x).IsHermitian := by
  have hsymm : IsSymmSndFDerivAt ℝ u x :=
    hu.isSymmSndFDerivAt (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hclm : ∀ v w : EuclideanSpace ℝ (Fin N),
      fderiv ℝ (fun y ↦ fderiv ℝ u y w) x v = fderiv ℝ (fderiv ℝ u) x v w := fun v w ↦ by
    have h1 := (hdf.hasFDerivAt.clm_apply (hasFDerivAt_const w x)).fderiv
    rw [h1]
    simp
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, euclidHessian_apply]
  rw [hclm, hclm]
  exact hsymm (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

/-- Linearity of `euclidHessian` under addition for $C^2$ functions at a point. -/
theorem hessianMatrix_add_of_contDiffAt {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    euclidHessian (fun y ↦ u y + v y) x = euclidHessian u x + euclidHessian v x := by
  have hu_df : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hv_df : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev : ∀ᶠ y in 𝓝 x, fderiv ℝ (fun z ↦ u z + v z) y = fderiv ℝ u y + fderiv ℝ v y := by
    have hu_ev := hu.eventually (by norm_num)
    have hv_ev := hv.eventually (by norm_num)
    filter_upwards [hu_ev, hv_ev] with y huy hvy
    exact fderiv_fun_add (huy.differentiableAt (by norm_num)) (hvy.differentiableAt (by norm_num))
  ext i j
  rw [Matrix.add_apply, euclidHessian_apply, euclidHessian_apply, euclidHessian_apply]
  have hcongr : (fun y ↦ fderiv ℝ (fun z ↦ u z + v z) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1) +
        fderiv ℝ v y (EuclideanSpace.single j 1) := hev.mono fun y hy ↦ by simp [hy]
  rw [hcongr.fderiv_eq, fderiv_fun_add
    (hu_df.clm_apply (differentiableAt_const (EuclideanSpace.single j 1)))
    (hv_df.clm_apply (differentiableAt_const (EuclideanSpace.single j 1)))]
  rfl

/-- Linearity of `euclidHessian` under scalar multiplication for $C^2$ functions at a point. -/
theorem hessianMatrix_smul_of_contDiffAt {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (c : ℝ) (hu : ContDiffAt ℝ 2 u x) :
    euclidHessian (fun y ↦ c * u y) x = c • euclidHessian u x := by
  have hu_df : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev : ∀ᶠ y in 𝓝 x, fderiv ℝ (fun z ↦ c * u z) y = c • fderiv ℝ u y :=
    (hu.eventually (by norm_num)).mono fun y huy ↦
      fderiv_const_mul (huy.differentiableAt (by norm_num)) c
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, euclidHessian_apply, euclidHessian_apply]
  have hcongr : (fun y ↦ fderiv ℝ (fun z ↦ c * u z) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      fun y ↦ c * fderiv ℝ u y (EuclideanSpace.single j 1) := hev.mono fun y hy ↦ by simp [hy]
  rw [hcongr.fderiv_eq, fderiv_const_mul
    (hu_df.clm_apply (differentiableAt_const (EuclideanSpace.single j 1))) c]
  rfl

/-- Linearity of `euclidHessian` under subtraction for $C^2$ functions at a point. -/
theorem hessianMatrix_sub_of_contDiffAt {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    euclidHessian (fun y ↦ u y - v y) x = euclidHessian u x - euclidHessian v x := by
  have heq : (fun y ↦ u y - v y) = fun y ↦ u y + (-1 : ℝ) * v y := by
    ext y; ring
  rw [heq, hessianMatrix_add_of_contDiffAt hu (contDiffAt_const.mul hv),
    hessianMatrix_smul_of_contDiffAt (-1) hv, neg_one_smul, sub_eq_add_neg]

/-- Commutativity of third partial derivatives of a $C^3$ function. -/
theorem kw_fderiv_hessian_comm {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ 3 u x) (j k l : Fin N) :
    fderiv ℝ (fun y ↦ euclidHessian u y k l) x (EuclideanSpace.single j 1) =
      fderiv ℝ (fun y ↦ euclidHessian u y j l) x (EuclideanSpace.single k 1) := by
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ fderiv ℝ u y (EuclideanSpace.single l 1)
  have hg : ContDiffAt ℝ 2 g x := contDiffAt_fderiv_apply (n := 2) hu (EuclideanSpace.single l 1)
  have hsymm := hessianMatrix_isHermitian_of_contDiffAt hg
  have hjk := congrFun (congrFun hsymm k) j
  simpa [Matrix.conjTranspose_apply, euclidHessian_apply, g] using hjk

/-- **Divergence-free Newton tensor identity**: for a $C^3$ function $u$ at $x$, every row of
$T_m(D^2 u)$ is divergence-free:
$\sum_j \partial_j (T_m(D^2 u)_{i j})(x) = 0$. -/
theorem sum_fderiv_newtonTensor_eq_zero {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ 3 u x) (m : ℕ) (i : Fin N) :
    ∑ j : Fin N, fderiv ℝ (fun y ↦ kwNewtonTensor m (euclidHessian u y) i j) x
      (EuclideanSpace.single j 1) = 0 := by
  by_cases hmN : N ≤ m
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h0 : (fun y ↦ kwNewtonTensor m (euclidHessian u y) i j) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ by rw [kwNewtonTensor_of_ge hmN]; rfl
    rw [h0, fderiv_const_apply]
    simp
  · push Not at hmN
    let c : ℕ → ℝ := fun r ↦ ∑ j : Fin N,
      fderiv ℝ (fun y ↦ kwNewtonTensor r (euclidHessian u y) i j) x (EuclideanSpace.single j 1)
    let p : ℝ[X] := ∑ r ∈ Finset.range N, Polynomial.C (c r) * Polynomial.X ^ r
    have hdiff_H : ∀ k l : Fin N, DifferentiableAt ℝ (fun y ↦ euclidHessian u y k l) x :=
      fun k l ↦ (lpv_cda_hessMat_apply (n := 1) hu k l).differentiableAt (by norm_num)
    have hdiff_T : ∀ (r : ℕ) (j : Fin N),
        DifferentiableAt ℝ (fun y ↦ kwNewtonTensor r (euclidHessian u y) i j) x := fun r j ↦ by
      have h1 : ContDiffAt ℝ 1 (fun y ↦ kwNewtonTensor r (euclidHessian u y)) x :=
        (contDiff_newtonTensor (N := N) (r := (1 : ℕ)) r).contDiffAt.comp x
          (contDiffAt_hessianMatrix (n := 1) hu)
      have h2 : ContDiffAt ℝ 1 (fun y ↦ kwNewtonTensor r (euclidHessian u y) i j) x :=
        ((matrixEntryCLM i j).contDiff.contDiffAt).comp x h1
      exact h2.differentiableAt (by norm_num)
    have hp_zero : ∀ s : ℝ, p.eval s = 0 := fun s ↦ by
      let A : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ :=
        fun y ↦ 1 + s • euclidHessian u y
      have hA_diff : ∀ k l : Fin N, DifferentiableAt ℝ (fun y ↦ A y k l) x := fun k l ↦ by
        change DifferentiableAt ℝ (fun y ↦ (1 : Matrix (Fin N) (Fin N) ℝ) k l +
          s * euclidHessian u y k l) x
        exact (differentiableAt_const _).add ((hdiff_H k l).const_mul s)
      have hA_comm : ∀ j k l : Fin N,
          fderiv ℝ (fun y ↦ A y k l) x (EuclideanSpace.single j 1) =
            fderiv ℝ (fun y ↦ A y j l) x (EuclideanSpace.single k 1) := fun j k l ↦ by
        have hstep : ∀ a b : Fin N,
            fderiv ℝ (fun y ↦ A y a l) x (EuclideanSpace.single b 1) =
              s * fderiv ℝ (fun y ↦ euclidHessian u y a l) x (EuclideanSpace.single b 1) := by
          intro a b
          have h1 : (fun y ↦ A y a l) =
              fun y ↦ (1 : Matrix (Fin N) (Fin N) ℝ) a l + s * euclidHessian u y a l := rfl
          rw [h1, fderiv_const_add, fderiv_const_mul (hdiff_H a l) s]
          simp
        rw [hstep k j, hstep j k, kw_fderiv_hessian_comm hu j k l]
      have hadj0 : ∑ j : Fin N, fderiv ℝ (fun y ↦ (A y).adjugate i j) x
          (EuclideanSpace.single j 1) = 0 :=
        Matrix.sum_fderiv_adjugate_eq_zero_of_comm A (fun j ↦ EuclideanSpace.single j 1) x
          hA_diff hA_comm i
      have heq_fn : ∀ j : Fin N,
          (fun y ↦ (A y).adjugate i j) =
            fun y ↦ ∑ r ∈ Finset.range N, s ^ r * kwNewtonTensor r (euclidHessian u y) i j := by
        intro j; ext y
        rw [show A y = 1 + s • euclidHessian u y from rfl,
          ← sum_smul_newtonTensor_eq_adjugate (euclidHessian u y) s]
        simp [Matrix.sum_apply]
      have hderiv_j : ∀ j : Fin N,
          fderiv ℝ (fun y ↦ (A y).adjugate i j) x (EuclideanSpace.single j 1) =
            ∑ r ∈ Finset.range N,
              s ^ r * fderiv ℝ (fun y ↦ kwNewtonTensor r (euclidHessian u y) i j) x
                (EuclideanSpace.single j 1) := fun j ↦ by
        rw [heq_fn j]
        have hsum := (HasFDerivAt.fun_sum (u := Finset.range N)
          (A := fun r y ↦ s ^ r * kwNewtonTensor r (euclidHessian u y) i j)
          (fun r _ ↦ ((hdiff_T r j).hasFDerivAt).const_mul (s ^ r))).fderiv
        rw [hsum]
        simp
      have heval_p : p.eval s = ∑ r ∈ Finset.range N, c r * s ^ r := by
        change Polynomial.evalRingHom s p = _
        simp only [p, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
          Polynomial.eval_C, Polynomial.eval_X]
      rw [heval_p]
      calc ∑ r ∈ Finset.range N, c r * s ^ r
          = ∑ r ∈ Finset.range N, ∑ j : Fin N,
              s ^ r * fderiv ℝ (fun y ↦ kwNewtonTensor r (euclidHessian u y) i j) x
                (EuclideanSpace.single j 1) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp only [c, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j : Fin N, ∑ r ∈ Finset.range N,
              s ^ r * fderiv ℝ (fun y ↦ kwNewtonTensor r (euclidHessian u y) i j) x
                (EuclideanSpace.single j 1) := Finset.sum_comm
        _ = ∑ j : Fin N, fderiv ℝ (fun y ↦ (A y).adjugate i j) x (EuclideanSpace.single j 1) :=
            Finset.sum_congr rfl fun j _ ↦ (hderiv_j j).symm
        _ = 0 := hadj0
    have hp_eq0 : p = 0 := by
      by_contra hpne
      have hinf : (Set.univ : Set ℝ).Infinite := Set.infinite_univ
      have hsub : (Set.univ : Set ℝ) ⊆ (p.roots.toFinset : Set ℝ) := fun s _ ↦
        Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpne).mpr (hp_zero s)))
      exact hinf ((p.roots.toFinset.finite_toSet).subset hsub)
    have hcoeff : p.coeff m = c m := by
      rw [show p.coeff m = (Polynomial.lcoeff ℝ m) p from rfl, map_sum]
      rw [Finset.sum_eq_single m]
      · simp [Polynomial.lcoeff]
      · intro r _ hrm
        simp [Polynomial.lcoeff, Ne.symm hrm]
      · intro hm_not
        exact absurd (Finset.mem_range.mpr hmN) hm_not
    rw [hp_eq0, Polynomial.coeff_zero] at hcoeff
    exact hcoeff.symm

/-- Divergence theorem on `EuclideanSpace ℝ (Fin N)` for globally $C^1$, compactly supported vector
fields: $\int_{\mathbb{R}^N} \sum_j \partial_j f_j(x)\,dx = 0$. -/
theorem integral_divergence_euclideanSpace_eq_zero
    {f : EuclideanSpace ℝ (Fin N) → Fin N → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Integrable (fun x ↦ ∑ j : Fin N,
      fderiv ℝ (fun y ↦ f y j) x (EuclideanSpace.single j 1)) ∧
    (∫ x, ∑ j : Fin N, fderiv ℝ (fun y ↦ f y j) x (EuclideanSpace.single j 1)) = 0 := by
  cases N with
  | zero =>
    simp
  | succ n =>
    let e : (Fin (n + 1) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
    let g : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := f ∘ e
    have hg_cd : ContDiff ℝ 1 g := hf.comp e.contDiff
    have hg_cs : HasCompactSupport g :=
      hc.comp_homeomorph e.toHomeomorph
    have hdiv_g := MeasureTheory.integral_divergence_eq_zero hg_cd hg_cs
    have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin (n + 1))
    have hsingle : ∀ j : Fin (n + 1), e (Pi.single j (1 : ℝ)) = EuclideanSpace.single j 1 := by
      intro j; ext i
      simp [e, EuclideanSpace.single]
    have hchain : ∀ (z : Fin (n + 1) → ℝ) (j : Fin (n + 1)),
        fderiv ℝ g z (Pi.single j 1) j =
          fderiv ℝ (fun y ↦ f y j) (e z) (EuclideanSpace.single j 1) := fun z j ↦ by
      have hf_diff : DifferentiableAt ℝ f (e z) := hf.differentiable one_ne_zero (e z)
      have h1 : fderiv ℝ g z = (fderiv ℝ f (e z)).comp e.toContinuousLinearMap :=
        (hf_diff.hasFDerivAt.comp z e.hasFDerivAt).fderiv
      have h2 : fderiv ℝ (fun y ↦ f y j) (e z) =
          (ContinuousLinearMap.proj j).comp (fderiv ℝ f (e z)) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) j).hasFDerivAt.comp
          (e z) hf_diff.hasFDerivAt).fderiv
      rw [h1, h2]
      simp [hsingle j]
    let D : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦
      ∑ j : Fin (n + 1), fderiv ℝ (fun y ↦ f y j) x (EuclideanSpace.single j 1)
    have hD_comp : (fun z ↦ ∑ j : Fin (n + 1), fderiv ℝ g z (Pi.single j 1) j) = D ∘ e :=
      funext fun z ↦ Finset.sum_congr rfl fun j _ ↦ hchain z j
    rw [hD_comp] at hdiv_g
    have hD_int : Integrable D :=
      (hmp.integrable_comp_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mp hdiv_g.1
    have hD_eq : ∫ x, D x = ∫ z, (D ∘ e) z := (hmp.integral_comp' (g := D)
      (f := e.toHomeomorph.toMeasurableEquiv)).symm
    exact ⟨hD_int, hD_eq.trans hdiv_g.2⟩

/-- Glue a function `g` that is `C^n` on an open set `D` with `tsupport g ⊆ D` into a globally
`C^n` function on `ℝ^N` vanishing outside `D`. -/
theorem contDiff_indicator_of_tsupport_subset {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set (EuclideanSpace ℝ (Fin N))} (hD : IsOpen D)
    {g : EuclideanSpace ℝ (Fin N) → F} (hg : ContDiffOn ℝ (n : ℕ) g D)
    (hsupp : tsupport g ⊆ D) (_hzero : ∀ x, x ∉ D → g x = 0) :
    ContDiff ℝ (n : ℕ) g := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ D
  · exact hg.contDiffAt (hD.mem_nhds hx)
  · have hnot : x ∉ tsupport g := fun h ↦ hx (hsupp h)
    have hev : g =ᶠ[𝓝 x] fun _ ↦ (0 : F) := by
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- **First-order Newton tensor integration by parts**: for $u, v \in C^3(D)$ on open $D$,
$\eta \in C^1_c(D)$, and $m \in \mathbb{N}$,
$\int_D \eta\,\mathrm{tr}(T_m(D^2 u) D^2 v) = -\int_D \sum_{i,j} (\partial_i \eta) T_m(D^2 u)_{ij}
\partial_j v$. -/
theorem integral_mul_trace_newtonTensor_hessian
    {D : Set (EuclideanSpace ℝ (Fin N))} (hD : IsOpen D)
    {u v η : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 3 u D) (hv : ContDiffOn ℝ 3 v D)
    (hη : ContDiff ℝ 1 η) (hη_cs : HasCompactSupport η) (hη_sub : tsupport η ⊆ D) (m : ℕ) :
    (∫ x in D, η x * (kwNewtonTensor m (euclidHessian u x) * euclidHessian v x).trace) =
      -(∫ x in D, ∑ i : Fin N, ∑ j : Fin N,
        fderiv ℝ η x (EuclideanSpace.single i 1) *
          kwNewtonTensor m (euclidHessian u x) i j *
          fderiv ℝ v x (EuclideanSpace.single j 1)) := by
  classical
  let F : EuclideanSpace ℝ (Fin N) → Fin N → ℝ := fun x i ↦
    if x ∈ D then
      η x * ∑ j : Fin N, kwNewtonTensor m (euclidHessian u x) i j *
        fderiv ℝ v x (EuclideanSpace.single j 1)
    else 0
  have hF_supp : tsupport F ⊆ tsupport η := by
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport η)
    refine subset_closure ?_
    intro hη0
    apply hx
    funext i
    simp only [F, hη0, zero_mul, ite_self, Pi.zero_apply]
  have hF_cs : HasCompactSupport F := hη_cs.of_isClosed_subset (isClosed_tsupport F) hF_supp
  have hF_eq_D : EqOn F (fun x i ↦ η x * ∑ j : Fin N, kwNewtonTensor m (euclidHessian u x) i j *
      fderiv ℝ v x (EuclideanSpace.single j 1)) D := fun x hx ↦ by
    funext i; simp [F, hx]
  have hF_cd_on : ContDiffOn ℝ 1 F D := by
    refine ContDiffOn.congr (f := fun x i ↦ η x * ∑ j : Fin N,
        kwNewtonTensor m (euclidHessian u x) i j *
          fderiv ℝ v x (EuclideanSpace.single j 1)) ?_ hF_eq_D
    refine contDiffOn_pi.mpr fun i ↦ hη.contDiffOn.mul (ContDiffOn.sum fun j _ ↦ ?_)
    have hT : ContDiffOn ℝ 1 (fun x ↦ kwNewtonTensor m (euclidHessian u x) i j) D := fun x hx ↦ by
      have h1 : ContDiffAt ℝ 1 (fun y ↦ kwNewtonTensor m (euclidHessian u y)) x :=
        (contDiff_newtonTensor (N := N) (r := (1 : ℕ)) m).contDiffAt.comp x
          (contDiffAt_hessianMatrix (n := 1) (hu.contDiffAt (hD.mem_nhds hx)))
      exact (((matrixEntryCLM i j).contDiff.contDiffAt).comp x h1).contDiffWithinAt
    have hdv : ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ v x (EuclideanSpace.single j 1)) D := fun x hx ↦
      (contDiffAt_fderiv_apply (n := 1)
        ((hv.contDiffAt (hD.mem_nhds hx)).of_le (by norm_num))
        (EuclideanSpace.single j 1)).contDiffWithinAt
    exact hT.mul hdv
  have hF_cd : ContDiff ℝ 1 F :=
    contDiff_indicator_of_tsupport_subset hD hF_cd_on (hF_supp.trans hη_sub) fun x hx ↦ by
      funext i; simp [F, hx]
  have hdiv0 := (integral_divergence_euclideanSpace_eq_zero hF_cd hF_cs).2
  have hdiv_out : ∀ x, x ∉ D →
      ∑ i : Fin N, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) = 0 := fun x hx ↦ by
    have hnot : x ∉ tsupport F := fun h ↦ hx ((hF_supp.trans hη_sub) h)
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hev : (fun y ↦ F y i) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.mem_of_superset ((isClosed_tsupport F).isOpen_compl.mem_nhds hnot) fun y hy ↦ by
        have hFy : F y = 0 := image_eq_zero_of_notMem_tsupport hy
        exact congrFun hFy i
    rw [hev.fderiv_eq, fderiv_const_apply, zero_apply]
  have hdiv_in : ∀ x ∈ D,
      ∑ i : Fin N, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) =
        (∑ i : Fin N, ∑ j : Fin N,
          fderiv ℝ η x (EuclideanSpace.single i 1) *
            kwNewtonTensor m (euclidHessian u x) i j *
            fderiv ℝ v x (EuclideanSpace.single j 1)) +
        η x * (kwNewtonTensor m (euclidHessian u x) * euclidHessian v x).trace := fun x hx ↦ by
    have hux := hu.contDiffAt (hD.mem_nhds hx)
    have hvx := hv.contDiffAt (hD.mem_nhds hx)
    have hη_diff : DifferentiableAt ℝ η x := hη.differentiable one_ne_zero x
    have hT_diff : ∀ i j : Fin N,
        DifferentiableAt ℝ (fun y ↦ kwNewtonTensor m (euclidHessian u y) i j) x := fun i j ↦ by
      have h1 : ContDiffAt ℝ 1 (fun y ↦ kwNewtonTensor m (euclidHessian u y)) x :=
        (contDiff_newtonTensor (N := N) (r := (1 : ℕ)) m).contDiffAt.comp x
          (contDiffAt_hessianMatrix (n := 1) hux)
      exact (((matrixEntryCLM i j).contDiff.contDiffAt).comp x h1).differentiableAt (by norm_num)
    have hdv_diff : ∀ j : Fin N,
        DifferentiableAt ℝ (fun y ↦ fderiv ℝ v y (EuclideanSpace.single j 1)) x := fun j ↦
      (contDiffAt_fderiv_apply (n := 1) (hvx.of_le (by norm_num))
        (EuclideanSpace.single j 1)).differentiableAt (by norm_num)
    have hterm : ∀ i : Fin N,
        fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) =
          fderiv ℝ η x (EuclideanSpace.single i 1) *
            (∑ j : Fin N, kwNewtonTensor m (euclidHessian u x) i j *
              fderiv ℝ v x (EuclideanSpace.single j 1)) +
          η x * ∑ j : Fin N,
            (fderiv ℝ (fun y ↦ kwNewtonTensor m (euclidHessian u y) i j) x
                (EuclideanSpace.single i 1) * fderiv ℝ v x (EuclideanSpace.single j 1) +
              kwNewtonTensor m (euclidHessian u x) i j * euclidHessian v x i j) := fun i ↦ by
      have hev : (fun y ↦ F y i) =ᶠ[𝓝 x]
          fun y ↦ η y * ∑ j : Fin N, kwNewtonTensor m (euclidHessian u y) i j *
            fderiv ℝ v y (EuclideanSpace.single j 1) :=
        Filter.mem_of_superset (hD.mem_nhds hx) fun y hy ↦ by simp [F, hy]
      rw [hev.fderiv_eq]
      have hS_deriv : HasFDerivAt
          (fun y ↦ ∑ j : Fin N, kwNewtonTensor m (euclidHessian u y) i j *
            fderiv ℝ v y (EuclideanSpace.single j 1))
          (∑ j : Fin N,
            (fderiv ℝ v x (EuclideanSpace.single j 1) •
                fderiv ℝ (fun y ↦ kwNewtonTensor m (euclidHessian u y) i j) x +
              kwNewtonTensor m (euclidHessian u x) i j •
                fderiv ℝ (fun y ↦ fderiv ℝ v y (EuclideanSpace.single j 1)) x)) x :=
        HasFDerivAt.fun_sum fun j _ ↦ by
          simpa [add_comm] using (hT_diff i j).hasFDerivAt.fun_mul (hdv_diff j).hasFDerivAt
      have hmul := (hη_diff.hasFDerivAt.fun_mul hS_deriv).fderiv
      rw [hmul]
      simp only [add_apply, smul_apply, sum_apply, smul_eq_mul, euclidHessian_apply]
      rw [add_comm]
      congr 1
      · exact mul_comm _ _
      · congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ i : Fin N, fderiv ℝ η x (EuclideanSpace.single i 1) *
        ∑ j : Fin N, kwNewtonTensor m (euclidHessian u x) i j *
          fderiv ℝ v x (EuclideanSpace.single j 1)) =
        ∑ i : Fin N, ∑ j : Fin N, fderiv ℝ η x (EuclideanSpace.single i 1) *
          kwNewtonTensor m (euclidHessian u x) i j * fderiv ℝ v x (EuclideanSpace.single j 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hdiv_T0 : ∑ i : Fin N, ∑ j : Fin N,
        fderiv ℝ (fun y ↦ kwNewtonTensor m (euclidHessian u y) i j) x
          (EuclideanSpace.single i 1) * fderiv ℝ v x (EuclideanSpace.single j 1) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← Finset.sum_mul]
      have hsymm_T : ∀ i : Fin N,
          (fun y ↦ kwNewtonTensor m (euclidHessian u y) i j) =ᶠ[𝓝 x]
            fun y ↦ kwNewtonTensor m (euclidHessian u y) j i := fun i ↦
        Filter.mem_of_superset (hD.mem_nhds hx) fun y hy ↦ by
          have hH := kwNewtonTensor_isHermitian m
            (hessianMatrix_isHermitian_of_contDiffAt
              ((hu.contDiffAt (hD.mem_nhds hy)).of_le (by norm_num)))
          have hij := congrFun (congrFun hH j) i
          simpa [Matrix.conjTranspose_apply] using hij
      have hzero_j : ∑ i : Fin N,
          fderiv ℝ (fun y ↦ kwNewtonTensor m (euclidHessian u y) i j) x
            (EuclideanSpace.single i 1) = 0 := by
        calc ∑ i : Fin N, fderiv ℝ (fun y ↦ kwNewtonTensor m (euclidHessian u y) i j) x
              (EuclideanSpace.single i 1)
            = ∑ i : Fin N, fderiv ℝ (fun y ↦ kwNewtonTensor m (euclidHessian u y) j i) x
                (EuclideanSpace.single i 1) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [(hsymm_T i).fderiv_eq]
          _ = 0 := sum_fderiv_newtonTensor_eq_zero hux m j
      rw [hzero_j, zero_mul]
    have htr_eq : ∑ i : Fin N, ∑ j : Fin N,
        kwNewtonTensor m (euclidHessian u x) i j * euclidHessian v x i j =
        (kwNewtonTensor m (euclidHessian u x) * euclidHessian v x).trace := by
      have hHv_symm : (euclidHessian v x).IsHermitian :=
        hessianMatrix_isHermitian_of_contDiffAt (hvx.of_le (by norm_num))
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij := congrFun (congrFun hHv_symm j) i
      simp only [Matrix.conjTranspose_apply, star_trivial] at hij
      rw [hij]
    rw [h1]
    congr 1
    calc ∑ i : Fin N, η x * ∑ j : Fin N,
            (fderiv ℝ (fun y ↦ kwNewtonTensor m (euclidHessian u y) i j) x
                (EuclideanSpace.single i 1) * fderiv ℝ v x (EuclideanSpace.single j 1) +
              kwNewtonTensor m (euclidHessian u x) i j * euclidHessian v x i j)
        = η x * ∑ i : Fin N, ∑ j : Fin N,
            (fderiv ℝ (fun y ↦ kwNewtonTensor m (euclidHessian u y) i j) x
                (EuclideanSpace.single i 1) * fderiv ℝ v x (EuclideanSpace.single j 1) +
              kwNewtonTensor m (euclidHessian u x) i j * euclidHessian v x i j) := by
          rw [← Finset.mul_sum]
      _ = η x * ((∑ i : Fin N, ∑ j : Fin N,
            fderiv ℝ (fun y ↦ kwNewtonTensor m (euclidHessian u y) i j) x
              (EuclideanSpace.single i 1) * fderiv ℝ v x (EuclideanSpace.single j 1)) +
            ∑ i : Fin N, ∑ j : Fin N,
              kwNewtonTensor m (euclidHessian u x) i j * euclidHessian v x i j) := by
          congr 1; simp_rw [Finset.sum_add_distrib]
      _ = η x * (kwNewtonTensor m (euclidHessian u x) * euclidHessian v x).trace := by
          rw [hdiv_T0, zero_add, htr_eq]
  have hint_A : IntegrableOn (fun x ↦ ∑ i : Fin N, ∑ j : Fin N,
      fderiv ℝ η x (EuclideanSpace.single i 1) * kwNewtonTensor m (euclidHessian u x) i j *
        fderiv ℝ v x (EuclideanSpace.single j 1)) D := by
    let A : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
      if x ∈ D then ∑ i : Fin N, ∑ j : Fin N,
        fderiv ℝ η x (EuclideanSpace.single i 1) * kwNewtonTensor m (euclidHessian u x) i j *
          fderiv ℝ v x (EuclideanSpace.single j 1)
      else 0
    have hA_supp : tsupport A ⊆ tsupport η := by
      refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport η)
      by_contra hnot
      apply hx
      simp only [A]
      split_ifs
      · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        rw [fderiv_of_notMem_tsupport ℝ hnot]; simp
      · rfl
    have hA_cont_on : ContinuousOn A D := by
      refine ContinuousOn.congr (f := fun x ↦ ∑ i : Fin N, ∑ j : Fin N,
          fderiv ℝ η x (EuclideanSpace.single i 1) * kwNewtonTensor m (euclidHessian u x) i j *
            fderiv ℝ v x (EuclideanSpace.single j 1)) ?_ (fun x hx ↦ by simp [A, hx])
      refine continuousOn_sum_fin fun i ↦ continuousOn_sum_fin fun j ↦ ?_
      have h1 : ContinuousOn (fun x ↦ fderiv ℝ η x (EuclideanSpace.single i 1)) D :=
        ((hη.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
      have h2 : ContinuousOn (fun x ↦ kwNewtonTensor m (euclidHessian u x) i j) D := by
        have hH := (contDiffOn_hessianMatrix (n := 1) hD hu).continuousOn
        have hT :=
          (contDiff_newtonTensor (N := N) (r := (0 : WithTop ℕ∞)) m).continuous.comp_continuousOn hH
        exact (matrixEntryCLM i j).continuous.comp_continuousOn hT
      have h3 : ContinuousOn (fun x ↦ fderiv ℝ v x (EuclideanSpace.single j 1)) D :=
        fun x hx ↦ ((contDiffAt_fderiv_apply (n := 1)
          ((hv.contDiffAt (hD.mem_nhds hx)).of_le (by norm_num))
          (EuclideanSpace.single j 1)).continuousAt).continuousWithinAt
      exact (h1.mul h2).mul h3
    have hA_cont : Continuous A :=
      (contDiff_indicator_of_tsupport_subset (n := 0) hD (contDiffOn_zero.mpr hA_cont_on)
        (hA_supp.trans hη_sub) (fun x hx ↦ by simp [A, hx])).continuous
    have hA_cs : HasCompactSupport A := hη_cs.of_isClosed_subset (isClosed_tsupport A) hA_supp
    exact (hA_cont.integrable_of_hasCompactSupport hA_cs).integrableOn.congr_fun
      (fun x hx ↦ by simp [A, hx]) hD.measurableSet
  have hint_B : IntegrableOn (fun x ↦
      η x * (kwNewtonTensor m (euclidHessian u x) * euclidHessian v x).trace) D := by
    let B : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
      if x ∈ D then η x * (kwNewtonTensor m (euclidHessian u x) * euclidHessian v x).trace else 0
    have hB_supp : tsupport B ⊆ tsupport η := by
      refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport η)
      refine subset_closure fun h0 ↦ hx ?_
      simp [B, h0]
    have hB_cont_on : ContinuousOn B D := by
      refine ContinuousOn.congr
        (f := fun x ↦ η x * (kwNewtonTensor m (euclidHessian u x) * euclidHessian v x).trace) ?_
        (fun x hx ↦ by simp [B, hx])
      have hHu := (contDiffOn_hessianMatrix (n := 1) hD hu).continuousOn
      have hHv := (contDiffOn_hessianMatrix (n := 1) hD hv).continuousOn
      have hT :=
        (contDiff_newtonTensor (N := N) (r := (0 : WithTop ℕ∞)) m).continuous.comp_continuousOn hHu
      have htr : Continuous fun M : Matrix (Fin N) (Fin N) ℝ ↦ M.trace := continuous_trace_matrix
      exact hη.continuous.continuousOn.mul (htr.comp_continuousOn (hT.mul hHv))
    have hB_cont : Continuous B :=
      (contDiff_indicator_of_tsupport_subset (n := 0) hD (contDiffOn_zero.mpr hB_cont_on)
        (hB_supp.trans hη_sub) (fun x hx ↦ by simp [B, hx])).continuous
    have hB_cs : HasCompactSupport B := hη_cs.of_isClosed_subset (isClosed_tsupport B) hB_supp
    exact (hB_cont.integrable_of_hasCompactSupport hB_cs).integrableOn.congr_fun
      (fun x hx ↦ by simp [B, hx]) hD.measurableSet
  have hset_eq : (∫ x in D, ∑ i : Fin N, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1)) =
      0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hdiv_out, hdiv0]
  rw [setIntegral_congr_fun hD.measurableSet hdiv_in, integral_add hint_A hint_B] at hset_eq
  linarith

/-- **Second-order Newton tensor integration by parts (symmetry swap)**: for $u, v \in C^3(D)$ on
open $D$, $\eta \in C^2_c(D)$, and $m \in \mathbb{N}$,
$\int_D \eta\,\mathrm{tr}(T_m(D^2 u) D^2 v) = \int_D v\,\mathrm{tr}(T_m(D^2 u) D^2 \eta)$. -/
theorem integral_mul_trace_newtonTensor_hessian_eq_swap
    {D : Set (EuclideanSpace ℝ (Fin N))} (hD : IsOpen D)
    {u v η : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 3 u D) (hv : ContDiffOn ℝ 3 v D)
    (hη : ContDiff ℝ 2 η) (hη_cs : HasCompactSupport η) (hη_sub : tsupport η ⊆ D) (m : ℕ) :
    (∫ x in D, η x * (kwNewtonTensor m (euclidHessian u x) * euclidHessian v x).trace) =
      ∫ x in D, v x * (kwNewtonTensor m (euclidHessian u x) * euclidHessian η x).trace := by
  classical
  have hfirst := integral_mul_trace_newtonTensor_hessian hD hu hv
    (hη.of_le (by norm_num)) hη_cs hη_sub m
  let G : EuclideanSpace ℝ (Fin N) → Fin N → ℝ := fun x i ↦
    if x ∈ D then
      v x * ∑ j : Fin N, kwNewtonTensor m (euclidHessian u x) i j *
        fderiv ℝ η x (EuclideanSpace.single j 1)
    else 0
  have hG_supp : tsupport G ⊆ tsupport η := by
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport η)
    by_contra hnot
    apply hx
    funext i
    simp only [G, Pi.zero_apply]
    split_ifs
    · rw [Finset.sum_eq_zero fun j _ ↦ by rw [fderiv_of_notMem_tsupport ℝ hnot]; simp, mul_zero]
    · rfl
  have hG_cs : HasCompactSupport G := hη_cs.of_isClosed_subset (isClosed_tsupport G) hG_supp
  have hG_cd_on : ContDiffOn ℝ 1 G D := by
    refine ContDiffOn.congr (f := fun x i ↦ v x * ∑ j : Fin N,
        kwNewtonTensor m (euclidHessian u x) i j * fderiv ℝ η x (EuclideanSpace.single j 1)) ?_
      (fun x hx ↦ by funext i; simp [G, hx])
    refine contDiffOn_pi.mpr fun i ↦ (hv.of_le (by norm_num)).mul (ContDiffOn.sum fun j _ ↦ ?_)
    have hT : ContDiffOn ℝ 1 (fun x ↦ kwNewtonTensor m (euclidHessian u x) i j) D := fun x hx ↦ by
      have h1 : ContDiffAt ℝ 1 (fun y ↦ kwNewtonTensor m (euclidHessian u y)) x :=
        (contDiff_newtonTensor (N := N) (r := (1 : ℕ)) m).contDiffAt.comp x
          (contDiffAt_hessianMatrix (n := 1) (hu.contDiffAt (hD.mem_nhds hx)))
      exact (((matrixEntryCLM i j).contDiff.contDiffAt).comp x h1).contDiffWithinAt
    have hdη : ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ η x (EuclideanSpace.single j 1)) D := fun x _ ↦
      (contDiffAt_fderiv_apply (n := 1) hη.contDiffAt (EuclideanSpace.single j 1)).contDiffWithinAt
    exact hT.mul hdη
  have hG_cd : ContDiff ℝ 1 G :=
    contDiff_indicator_of_tsupport_subset hD hG_cd_on (hG_supp.trans hη_sub) fun x hx ↦ by
      funext i; simp [G, hx]
  have hdiv0 := (integral_divergence_euclideanSpace_eq_zero hG_cd hG_cs).2
  have hdiv_out : ∀ x, x ∉ D →
      ∑ i : Fin N, fderiv ℝ (fun y ↦ G y i) x (EuclideanSpace.single i 1) = 0 := fun x hx ↦ by
    have hnot : x ∉ tsupport G := fun h ↦ hx ((hG_supp.trans hη_sub) h)
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hev : (fun y ↦ G y i) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.mem_of_superset ((isClosed_tsupport G).isOpen_compl.mem_nhds hnot) fun y hy ↦
        congrFun (image_eq_zero_of_notMem_tsupport hy) i
    rw [hev.fderiv_eq, fderiv_const_apply, zero_apply]
  have hdiv_in : ∀ x ∈ D,
      ∑ i : Fin N, fderiv ℝ (fun y ↦ G y i) x (EuclideanSpace.single i 1) =
        (∑ i : Fin N, ∑ j : Fin N,
          fderiv ℝ η x (EuclideanSpace.single i 1) *
            kwNewtonTensor m (euclidHessian u x) i j *
            fderiv ℝ v x (EuclideanSpace.single j 1)) +
        v x * (kwNewtonTensor m (euclidHessian u x) * euclidHessian η x).trace := fun x hx ↦ by
    have hux := hu.contDiffAt (hD.mem_nhds hx)
    have hvx := hv.contDiffAt (hD.mem_nhds hx)
    have hv_diff : DifferentiableAt ℝ v x := hvx.differentiableAt (by norm_num)
    have hT_diff : ∀ i j : Fin N,
        DifferentiableAt ℝ (fun y ↦ kwNewtonTensor m (euclidHessian u y) i j) x := fun i j ↦ by
      have h1 : ContDiffAt ℝ 1 (fun y ↦ kwNewtonTensor m (euclidHessian u y)) x :=
        (contDiff_newtonTensor (N := N) (r := (1 : ℕ)) m).contDiffAt.comp x
          (contDiffAt_hessianMatrix (n := 1) hux)
      exact (((matrixEntryCLM i j).contDiff.contDiffAt).comp x h1).differentiableAt (by norm_num)
    have hdη_diff : ∀ j : Fin N,
        DifferentiableAt ℝ (fun y ↦ fderiv ℝ η y (EuclideanSpace.single j 1)) x := fun j ↦
      (contDiffAt_fderiv_apply (n := 1) hη.contDiffAt
        (EuclideanSpace.single j 1)).differentiableAt (by norm_num)
    have hterm : ∀ i : Fin N,
        fderiv ℝ (fun y ↦ G y i) x (EuclideanSpace.single i 1) =
          fderiv ℝ v x (EuclideanSpace.single i 1) *
            (∑ j : Fin N, kwNewtonTensor m (euclidHessian u x) i j *
              fderiv ℝ η x (EuclideanSpace.single j 1)) +
          v x * ∑ j : Fin N,
            (fderiv ℝ (fun y ↦ kwNewtonTensor m (euclidHessian u y) i j) x
                (EuclideanSpace.single i 1) * fderiv ℝ η x (EuclideanSpace.single j 1) +
              kwNewtonTensor m (euclidHessian u x) i j * euclidHessian η x i j) := fun i ↦ by
      have hev : (fun y ↦ G y i) =ᶠ[𝓝 x]
          fun y ↦ v y * ∑ j : Fin N, kwNewtonTensor m (euclidHessian u y) i j *
            fderiv ℝ η y (EuclideanSpace.single j 1) :=
        Filter.mem_of_superset (hD.mem_nhds hx) fun y hy ↦ by simp [G, hy]
      rw [hev.fderiv_eq]
      have hS_deriv : HasFDerivAt
          (fun y ↦ ∑ j : Fin N, kwNewtonTensor m (euclidHessian u y) i j *
            fderiv ℝ η y (EuclideanSpace.single j 1))
          (∑ j : Fin N,
            (fderiv ℝ η x (EuclideanSpace.single j 1) •
                fderiv ℝ (fun y ↦ kwNewtonTensor m (euclidHessian u y) i j) x +
              kwNewtonTensor m (euclidHessian u x) i j •
                fderiv ℝ (fun y ↦ fderiv ℝ η y (EuclideanSpace.single j 1)) x)) x :=
        HasFDerivAt.fun_sum fun j _ ↦ by
          simpa [add_comm] using (hT_diff i j).hasFDerivAt.fun_mul (hdη_diff j).hasFDerivAt
      have hmul := (hv_diff.hasFDerivAt.fun_mul hS_deriv).fderiv
      rw [hmul]
      simp only [add_apply, smul_apply, sum_apply, smul_eq_mul, euclidHessian_apply]
      rw [add_comm]
      congr 1
      · exact mul_comm _ _
      · congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    have hT_herm : (kwNewtonTensor m (euclidHessian u x)).IsHermitian :=
      kwNewtonTensor_isHermitian m
        (hessianMatrix_isHermitian_of_contDiffAt (hux.of_le (by norm_num)))
    have h1 : (∑ i : Fin N, fderiv ℝ v x (EuclideanSpace.single i 1) *
        ∑ j : Fin N, kwNewtonTensor m (euclidHessian u x) i j *
          fderiv ℝ η x (EuclideanSpace.single j 1)) =
        ∑ i : Fin N, ∑ j : Fin N, fderiv ℝ η x (EuclideanSpace.single i 1) *
          kwNewtonTensor m (euclidHessian u x) i j * fderiv ℝ v x (EuclideanSpace.single j 1) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij := congrFun (congrFun hT_herm i) j
      simp only [Matrix.conjTranspose_apply, star_trivial] at hij
      rw [hij]; ring
    have hdiv_T0 : ∑ i : Fin N, ∑ j : Fin N,
        fderiv ℝ (fun y ↦ kwNewtonTensor m (euclidHessian u y) i j) x
          (EuclideanSpace.single i 1) * fderiv ℝ η x (EuclideanSpace.single j 1) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← Finset.sum_mul]
      have hsymm_T : ∀ i : Fin N,
          (fun y ↦ kwNewtonTensor m (euclidHessian u y) i j) =ᶠ[𝓝 x]
            fun y ↦ kwNewtonTensor m (euclidHessian u y) j i := fun i ↦
        Filter.mem_of_superset (hD.mem_nhds hx) fun y hy ↦ by
          have hH := kwNewtonTensor_isHermitian m
            (hessianMatrix_isHermitian_of_contDiffAt
              ((hu.contDiffAt (hD.mem_nhds hy)).of_le (by norm_num)))
          have hij := congrFun (congrFun hH j) i
          simpa [Matrix.conjTranspose_apply] using hij
      have hzero_j : ∑ i : Fin N,
          fderiv ℝ (fun y ↦ kwNewtonTensor m (euclidHessian u y) i j) x
            (EuclideanSpace.single i 1) = 0 := by
        calc ∑ i : Fin N, fderiv ℝ (fun y ↦ kwNewtonTensor m (euclidHessian u y) i j) x
              (EuclideanSpace.single i 1)
            = ∑ i : Fin N, fderiv ℝ (fun y ↦ kwNewtonTensor m (euclidHessian u y) j i) x
                (EuclideanSpace.single i 1) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [(hsymm_T i).fderiv_eq]
          _ = 0 := sum_fderiv_newtonTensor_eq_zero hux m j
      rw [hzero_j, zero_mul]
    have htr_eq : ∑ i : Fin N, ∑ j : Fin N,
        kwNewtonTensor m (euclidHessian u x) i j * euclidHessian η x i j =
        (kwNewtonTensor m (euclidHessian u x) * euclidHessian η x).trace := by
      have hHη_symm : (euclidHessian η x).IsHermitian :=
        hessianMatrix_isHermitian_of_contDiffAt hη.contDiffAt
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij := congrFun (congrFun hHη_symm j) i
      simp only [Matrix.conjTranspose_apply, star_trivial] at hij
      rw [hij]
    rw [h1]
    congr 1
    calc ∑ i : Fin N, v x * ∑ j : Fin N,
            (fderiv ℝ (fun y ↦ kwNewtonTensor m (euclidHessian u y) i j) x
                (EuclideanSpace.single i 1) * fderiv ℝ η x (EuclideanSpace.single j 1) +
              kwNewtonTensor m (euclidHessian u x) i j * euclidHessian η x i j)
        = v x * ∑ i : Fin N, ∑ j : Fin N,
            (fderiv ℝ (fun y ↦ kwNewtonTensor m (euclidHessian u y) i j) x
                (EuclideanSpace.single i 1) * fderiv ℝ η x (EuclideanSpace.single j 1) +
              kwNewtonTensor m (euclidHessian u x) i j * euclidHessian η x i j) := by
          rw [← Finset.mul_sum]
      _ = v x * ((∑ i : Fin N, ∑ j : Fin N,
            fderiv ℝ (fun y ↦ kwNewtonTensor m (euclidHessian u y) i j) x
              (EuclideanSpace.single i 1) * fderiv ℝ η x (EuclideanSpace.single j 1)) +
            ∑ i : Fin N, ∑ j : Fin N,
              kwNewtonTensor m (euclidHessian u x) i j * euclidHessian η x i j) := by
          congr 1; simp_rw [Finset.sum_add_distrib]
      _ = v x * (kwNewtonTensor m (euclidHessian u x) * euclidHessian η x).trace := by
          rw [hdiv_T0, zero_add, htr_eq]
  have hint_A : IntegrableOn (fun x ↦ ∑ i : Fin N, ∑ j : Fin N,
      fderiv ℝ η x (EuclideanSpace.single i 1) * kwNewtonTensor m (euclidHessian u x) i j *
        fderiv ℝ v x (EuclideanSpace.single j 1)) D := by
    let A : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
      if x ∈ D then ∑ i : Fin N, ∑ j : Fin N,
        fderiv ℝ η x (EuclideanSpace.single i 1) * kwNewtonTensor m (euclidHessian u x) i j *
          fderiv ℝ v x (EuclideanSpace.single j 1)
      else 0
    have hA_supp : tsupport A ⊆ tsupport η := by
      refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport η)
      by_contra hnot
      apply hx; simp only [A]; split_ifs
      · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        rw [fderiv_of_notMem_tsupport ℝ hnot]; simp
      · rfl
    have hA_cont_on : ContinuousOn A D := by
      refine ContinuousOn.congr (f := fun x ↦ ∑ i : Fin N, ∑ j : Fin N,
          fderiv ℝ η x (EuclideanSpace.single i 1) * kwNewtonTensor m (euclidHessian u x) i j *
            fderiv ℝ v x (EuclideanSpace.single j 1)) ?_ (fun x hx ↦ by simp [A, hx])
      refine continuousOn_sum_fin fun i ↦ continuousOn_sum_fin fun j ↦ ?_
      have h1 : ContinuousOn (fun x ↦ fderiv ℝ η x (EuclideanSpace.single i 1)) D :=
        (((hη.of_le (by norm_num)).continuous_fderiv one_ne_zero).clm_apply
          continuous_const).continuousOn
      have h2 : ContinuousOn (fun x ↦ kwNewtonTensor m (euclidHessian u x) i j) D := by
        have hH := (contDiffOn_hessianMatrix (n := 1) hD hu).continuousOn
        have hT :=
          (contDiff_newtonTensor (N := N) (r := (0 : WithTop ℕ∞)) m).continuous.comp_continuousOn hH
        exact (matrixEntryCLM i j).continuous.comp_continuousOn hT
      have h3 : ContinuousOn (fun x ↦ fderiv ℝ v x (EuclideanSpace.single j 1)) D :=
        fun x hx ↦ ((contDiffAt_fderiv_apply (n := 1)
          ((hv.contDiffAt (hD.mem_nhds hx)).of_le (by norm_num))
          (EuclideanSpace.single j 1)).continuousAt).continuousWithinAt
      exact (h1.mul h2).mul h3
    have hA_cont : Continuous A :=
      (contDiff_indicator_of_tsupport_subset (n := 0) hD (contDiffOn_zero.mpr hA_cont_on)
        (hA_supp.trans hη_sub) (fun x hx ↦ by simp [A, hx])).continuous
    have hA_cs : HasCompactSupport A := hη_cs.of_isClosed_subset (isClosed_tsupport A) hA_supp
    exact (hA_cont.integrable_of_hasCompactSupport hA_cs).integrableOn.congr_fun
      (fun x hx ↦ by simp [A, hx]) hD.measurableSet
  have hint_B : IntegrableOn (fun x ↦
      v x * (kwNewtonTensor m (euclidHessian u x) * euclidHessian η x).trace) D := by
    let B : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
      if x ∈ D then v x * (kwNewtonTensor m (euclidHessian u x) * euclidHessian η x).trace else 0
    have hB_supp : tsupport B ⊆ tsupport η := by
      refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport η)
      by_contra hnot
      apply hx; simp only [B]; split_ifs
      · have hH0 : euclidHessian η x = 0 := by
          ext i j
          have hev : (fun y ↦ fderiv ℝ η y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
              fun _ ↦ (0 : ℝ) :=
            Filter.mem_of_superset ((isClosed_tsupport η).isOpen_compl.mem_nhds hnot) fun y hy ↦ by
              change fderiv ℝ η y (EuclideanSpace.single j 1) = 0
              rw [fderiv_of_notMem_tsupport ℝ hy]; simp
          rw [euclidHessian_apply, hev.fderiv_eq, fderiv_const_apply, zero_apply]
          rfl
        rw [hH0, Matrix.mul_zero, Matrix.trace_zero, mul_zero]
      · rfl
    have hB_cont_on : ContinuousOn B D := by
      refine ContinuousOn.congr
        (f := fun x ↦ v x * (kwNewtonTensor m (euclidHessian u x) * euclidHessian η x).trace) ?_
        (fun x hx ↦ by simp [B, hx])
      have hHu := (contDiffOn_hessianMatrix (n := 1) hD hu).continuousOn
      have hHη := (contDiffOn_hessianMatrix (n := 0) isOpen_univ hη.contDiffOn).continuousOn.mono
        (subset_univ D)
      have hT :=
        (contDiff_newtonTensor (N := N) (r := (0 : WithTop ℕ∞)) m).continuous.comp_continuousOn hHu
      have htr : Continuous fun M : Matrix (Fin N) (Fin N) ℝ ↦ M.trace := continuous_trace_matrix
      exact hv.continuousOn.mul (htr.comp_continuousOn (hT.mul hHη))
    have hB_cont : Continuous B :=
      (contDiff_indicator_of_tsupport_subset (n := 0) hD (contDiffOn_zero.mpr hB_cont_on)
        (hB_supp.trans hη_sub) (fun x hx ↦ by simp [B, hx])).continuous
    have hB_cs : HasCompactSupport B := hη_cs.of_isClosed_subset (isClosed_tsupport B) hB_supp
    exact (hB_cont.integrable_of_hasCompactSupport hB_cs).integrableOn.congr_fun
      (fun x hx ↦ by simp [B, hx]) hD.measurableSet
  have hset_eq : (∫ x in D, ∑ i : Fin N, fderiv ℝ (fun y ↦ G y i) x (EuclideanSpace.single i 1)) =
      0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hdiv_out, hdiv0]
  rw [setIntegral_congr_fun hD.measurableSet hdiv_in, integral_add hint_A hint_B] at hset_eq
  linarith

/-- Second-order IBP for $S_j(D^2 u)$: for $1 \le j$, $u \in C^3(D)$, and $\eta \in C^2_c(D)$,
$j \int_D \eta\, S_j(D^2 u) = \int_D u\,\mathrm{tr}(T_{j-1}(D^2 u)\, D^2 \eta)$. -/
theorem mul_integral_mul_kHessianOp_eq_trace_hessian_cutoff
    {D : Set (EuclideanSpace ℝ (Fin N))} (hD : IsOpen D)
    {u η : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 3 u D)
    (hη : ContDiff ℝ 2 η) (hη_cs : HasCompactSupport η) (hη_sub : tsupport η ⊆ D)
    {j : ℕ} (hj1 : 1 ≤ j) :
    (j : ℝ) * (∫ x in D, η x * kHessianOp j u x) =
      ∫ x in D, u x * (kwNewtonTensor (j - 1) (euclidHessian u x) * euclidHessian η x).trace := by
  have hswap := integral_mul_trace_newtonTensor_hessian_eq_swap hD hu hu hη hη_cs hη_sub (j - 1)
  have heq : (fun x ↦ η x * (kwNewtonTensor (j - 1) (euclidHessian u x) *
      euclidHessian u x).trace) = fun x ↦ (j : ℝ) * (η x * kHessianOp j u x) := by
    ext x
    rw [trace_newtonTensor_mul, Nat.sub_add_cancel hj1, kHessianOp_def]
    ring
  rw [heq, integral_const_mul] at hswap
  exact hswap

end DivergenceFreeAndIBP

/-! ### 2. Smooth Total Mass Comparison -/

section SmoothTotalMassComparison

variable {N : ℕ}

/-- **Smooth Total Mass Comparison for $S_j$ ($1 \le j \le k$)**: if $u, v \in C^3(D)$ satisfy
$D^2 u, D^2 v \in \overline{\Gamma}_k$ on an open set $D$ and the sublevel set
$G = \{x \in D \mid u(x) < v(x)\}$ has compact closure $\overline{G} \subseteq D$, then
$\int_G S_j(D^2 v)\,dx \le \int_G S_j(D^2 u)\,dx$. -/
theorem integral_kHessianOp_le_of_lt_subset {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (hkN : k ≤ N)
    {D : Set (EuclideanSpace ℝ (Fin N))} (hD : IsOpen D)
    {u v : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 3 u D) (hv : ContDiffOn ℝ 3 v D)
    (hu_adm : ∀ x ∈ D, IsKAdmissibleMatrix k (euclidHessian u x))
    (hv_adm : ∀ x ∈ D, IsKAdmissibleMatrix k (euclidHessian v x))
    (hG_comp : IsCompact (closure {x ∈ D | u x < v x}))
    (hG_sub : closure {x ∈ D | u x < v x} ⊆ D) :
    (∫ x in {x ∈ D | u x < v x}, kHessianOp j v x) ≤
      ∫ x in {x ∈ D | u x < v x}, kHessianOp j u x := by
  classical
  set G : Set (EuclideanSpace ℝ (Fin N)) := {x ∈ D | u x < v x}
  have hGo : IsOpen G := by
    rw [Metric.isOpen_iff]
    intro x hx
    have hcont : ContinuousAt (fun y ↦ v y - u y) x :=
      (hv.continuousOn.continuousAt (hD.mem_nhds hx.1)).sub
        (hu.continuousOn.continuousAt (hD.mem_nhds hx.1))
    have hev : ∀ᶠ y in 𝓝 x, y ∈ D ∧ 0 < v y - u y :=
      Filter.inter_mem (hD.mem_nhds hx.1) (hcont.eventually (Ioi_mem_nhds (sub_pos.mpr hx.2)))
    rcases Metric.mem_nhds_iff.mp hev with ⟨r, hr, hball⟩
    exact ⟨r, hr, fun y hy ↦ ⟨(hball hy).1, sub_pos.mp (hball hy).2⟩⟩
  have hstep : ∀ ε : ℝ, 0 < ε →
      (∫ x in G, Real.smoothTransition ((v x - u x) / ε) * kHessianOp j v x) ≤
        ∫ x in G, Real.smoothTransition ((v x - u x) / ε) * kHessianOp j u x := by
    intro ε hε
    let χ : ℝ → ℝ := fun t ↦ Real.smoothTransition (t / ε)
    have hχ_cd : ContDiff ℝ 3 χ :=
      Real.smoothTransition.contDiff.comp (contDiff_id.div_const ε)
    have hχ_mono : Monotone χ := fun a b hab ↦
      Real.smoothTransition.monotone (div_le_div_of_nonneg_right hab hε.le)
    have hχ_deriv_nn : ∀ t : ℝ, 0 ≤ deriv χ t := fun t ↦ hχ_mono.deriv_nonneg
    let η : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ if x ∈ D then χ (v x - u x) else 0
    have hη_supp : tsupport η ⊆ closure G := by
      refine closure_minimal (fun x hx ↦ ?_) isClosed_closure
      refine subset_closure ?_
      by_contra hnotG
      apply hx
      simp only [η]
      split_ifs with hxD
      · have hle : v x - u x ≤ 0 := by
          have : ¬ u x < v x := fun hlt ↦ hnotG ⟨hxD, hlt⟩
          linarith
        exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hle hε.le)
      · rfl
    have hη_cs : HasCompactSupport η := hG_comp.of_isClosed_subset (isClosed_tsupport η) hη_supp
    have hη_cd_on : ContDiffOn ℝ 1 η D := by
      refine ContDiffOn.congr (f := fun x ↦ χ (v x - u x)) ?_ (fun x hx ↦ by simp [η, hx])
      exact (hχ_cd.of_le (by norm_num)).comp_contDiffOn
        ((hv.of_le (by norm_num)).sub (hu.of_le (by norm_num)))
    have hη_cd : ContDiff ℝ 1 η :=
      contDiff_indicator_of_tsupport_subset hD hη_cd_on (hη_supp.trans hG_sub) fun x hx ↦ by
        simp [η, hx]
    have hdiff_nonpos :
        (∫ x in D, η x * (kHessianOp j v x - kHessianOp j u x)) ≤ 0 := by
      let F : ℝ × EuclideanSpace ℝ (Fin N) → ℝ := fun p ↦
        if p.2 ∈ D then
          η p.2 *
            (kwNewtonTensor (j - 1) ((1 - p.1) • euclidHessian u p.2 + p.1 • euclidHessian v p.2) *
              (euclidHessian v p.2 - euclidHessian u p.2)).trace
        else 0
      have hFTC : ∀ x ∈ D, η x * (kHessianOp j v x - kHessianOp j u x) =
          ∫ t in (0 : ℝ)..1, F (t, x) := fun x hx ↦ by
        let g : ℝ → ℝ := fun t ↦
          elemSymmMatrix j (euclidHessian u x + t • (euclidHessian v x - euclidHessian u x))
        have hg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt g ((kwNewtonTensor (j - 1)
                ((1 - t) • euclidHessian u x + t • euclidHessian v x) *
                (euclidHessian v x - euclidHessian u x)).trace) t := fun t _ ↦ by
          have h1 := kw_hasDerivAt_elemSymm_add (j - 1) (euclidHessian u x)
            (euclidHessian v x - euclidHessian u x) t
          rw [Nat.sub_add_cancel hj1] at h1
          have hmat : euclidHessian u x + t • (euclidHessian v x - euclidHessian u x) =
              (1 - t) • euclidHessian u x + t • euclidHessian v x := by
            rw [sub_smul, one_smul, smul_sub]; abel
          rwa [hmat] at h1
        have hcont_d : Continuous fun t : ℝ ↦
            (kwNewtonTensor (j - 1) ((1 - t) • euclidHessian u x + t • euclidHessian v x) *
              (euclidHessian v x - euclidHessian u x)).trace := by
          have htr : Continuous fun M : Matrix (Fin N) (Fin N) ℝ ↦ M.trace :=
            continuous_trace_matrix
          refine htr.comp
            (((contDiff_newtonTensor (N := N) (r := (0 : WithTop ℕ∞)) (j - 1)).continuous.comp
              ?_).mul continuous_const)
          exact ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv
          (hcont_d.intervalIntegrable 0 1)
        have hg0 : g 0 = kHessianOp j u x := by simp [g, kHessianOp_def]
        have hg1 : g 1 = kHessianOp j v x := by simp [g, kHessianOp_def]
        rw [hg0, hg1] at hftc
        have hFeq : (fun t : ℝ ↦ F (t, x)) = fun t ↦ η x *
            (kwNewtonTensor (j - 1) ((1 - t) • euclidHessian u x + t • euclidHessian v x) *
              (euclidHessian v x - euclidHessian u x)).trace :=
          funext fun t ↦ by simp [F, hx]
        rw [hFeq, intervalIntegral.integral_const_mul, hftc]
      have hF_cont_prod : ContinuousOn F (Set.Ioc (0 : ℝ) 1 ×ˢ D) := by
        refine ContinuousOn.congr (f := fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
            η p.2 * (kwNewtonTensor (j - 1) ((1 - p.1) • euclidHessian u p.2 +
              p.1 • euclidHessian v p.2) * (euclidHessian v p.2 - euclidHessian u p.2)).trace) ?_
          (fun p hp ↦ by simp [F, hp.2])
        have hHu := (contDiffOn_hessianMatrix (n := 1) hD hu).continuousOn.comp
          (continuousOn_snd (s := Set.Ioc (0 : ℝ) 1 ×ˢ D)) (fun _ hp ↦ hp.2)
        have hHv := (contDiffOn_hessianMatrix (n := 1) hD hv).continuousOn.comp
          (continuousOn_snd (s := Set.Ioc (0 : ℝ) 1 ×ˢ D)) (fun _ hp ↦ hp.2)
        have hcomb : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
            (1 - p.1) • euclidHessian u p.2 + p.1 • euclidHessian v p.2)
            (Set.Ioc (0 : ℝ) 1 ×ˢ D) :=
          ((continuousOn_const.sub continuousOn_fst).smul hHu).add (continuousOn_fst.smul hHv)
        have hT := (contDiff_newtonTensor (N := N) (r := (0 : WithTop ℕ∞)) (j - 1)).continuous
          |>.comp_continuousOn hcomb
        have htr : Continuous fun M : Matrix (Fin N) (Fin N) ℝ ↦ M.trace :=
          continuous_trace_matrix
        exact (hη_cd.continuous.comp continuous_snd).continuousOn.mul
          (htr.comp_continuousOn (hT.mul (hHv.sub hHu)))
      have hF_int :
          Integrable F ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict D)) := by
        have hK_sub : Set.Icc (0 : ℝ) 1 ×ˢ closure G ⊆ Set.univ ×ˢ D :=
          Set.prod_mono (subset_univ _) hG_sub
        have hF_cont_K : ContinuousOn F (Set.Icc (0 : ℝ) 1 ×ˢ closure G) := by
          refine ContinuousOn.congr (f := fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
              η p.2 * (kwNewtonTensor (j - 1) ((1 - p.1) • euclidHessian u p.2 +
                p.1 • euclidHessian v p.2) * (euclidHessian v p.2 - euclidHessian u p.2)).trace) ?_
            (fun p hp ↦ by simp [F, hG_sub hp.2])
          have hHu := (contDiffOn_hessianMatrix (n := 1) hD hu).continuousOn.comp
            (continuousOn_snd (s := Set.Icc (0 : ℝ) 1 ×ˢ closure G)) (fun _ hp ↦ hG_sub hp.2)
          have hHv := (contDiffOn_hessianMatrix (n := 1) hD hv).continuousOn.comp
            (continuousOn_snd (s := Set.Icc (0 : ℝ) 1 ×ˢ closure G)) (fun _ hp ↦ hG_sub hp.2)
          have hcomb : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
              (1 - p.1) • euclidHessian u p.2 + p.1 • euclidHessian v p.2)
              (Set.Icc (0 : ℝ) 1 ×ˢ closure G) :=
            ((continuousOn_const.sub continuousOn_fst).smul hHu).add (continuousOn_fst.smul hHv)
          have hT := (contDiff_newtonTensor (N := N) (r := (0 : WithTop ℕ∞)) (j - 1)).continuous
          |>.comp_continuousOn hcomb
          have htr : Continuous fun M : Matrix (Fin N) (Fin N) ℝ ↦ M.trace :=
            continuous_trace_matrix
          exact (hη_cd.continuous.comp continuous_snd).continuousOn.mul
            (htr.comp_continuousOn (hT.mul (hHv.sub hHu)))
        have hcomp_K : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ closure G) :=
          isCompact_Icc.prod hG_comp
        obtain ⟨M, hM⟩ := hcomp_K.exists_bound_of_continuousOn hF_cont_K
        have hF_meas : AEStronglyMeasurable F
            ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict D)) := by
          rw [Measure.prod_restrict]
          exact hF_cont_prod.aestronglyMeasurable (measurableSet_Ioc.prod hD.measurableSet)
        refine ⟨hF_meas, ?_⟩
        rw [Measure.prod_restrict]
        have hbound : ∀ p : ℝ × EuclideanSpace ℝ (Fin N),
            p ∈ Set.Ioc (0 : ℝ) 1 ×ˢ D →
              ‖F p‖ₑ ≤ (Set.Icc (0 : ℝ) 1 ×ˢ closure G).indicator
                (fun _ ↦ ENNReal.ofReal (max M 0)) p := fun p hp ↦ by
          by_cases hpK : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ closure G
          · rw [Set.indicator_of_mem hpK, ← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal ((hM p hpK).trans (le_max_left M 0))
          · rw [Set.indicator_of_notMem hpK]
            have hp2_not : p.2 ∉ closure G := fun hcl ↦ hpK ⟨⟨hp.1.1.le, hp.1.2⟩, hcl⟩
            have hη0 : η p.2 = 0 :=
              image_eq_zero_of_notMem_tsupport fun h ↦ hp2_not (hη_supp h)
            simp [F, hη0]
        calc ∫⁻ p in Set.Ioc (0 : ℝ) 1 ×ˢ D, ‖F p‖ₑ
            ≤ ∫⁻ p in Set.Ioc (0 : ℝ) 1 ×ˢ D,
                (Set.Icc (0 : ℝ) 1 ×ˢ closure G).indicator
                  (fun _ ↦ ENNReal.ofReal (max M 0)) p :=
              setLIntegral_mono' (measurableSet_Ioc.prod hD.measurableSet) hbound
          _ ≤ ∫⁻ p, (Set.Icc (0 : ℝ) 1 ×ˢ closure G).indicator
                (fun _ ↦ ENNReal.ofReal (max M 0)) p := setLIntegral_le_lintegral _ _
          _ = ENNReal.ofReal (max M 0) * volume (Set.Icc (0 : ℝ) 1 ×ˢ closure G) := by
              rw [lintegral_indicator hcomp_K.measurableSet, setLIntegral_const]
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hcomp_K.measure_lt_top
      have hslice_nonpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (∫ x in D, F (t, x)) ≤ 0 := fun t ht ↦ by
        let wt : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (1 - t) * u x + t * v x
        have hwt_cd : ContDiffOn ℝ 3 wt D :=
          (contDiffOn_const.mul hu).add (contDiffOn_const.mul hv)
        have hvu_cd : ContDiffOn ℝ 3 (fun x ↦ v x - u x) D := hv.sub hu
        have hwt_hess : ∀ x ∈ D,
            euclidHessian wt x = (1 - t) • euclidHessian u x + t • euclidHessian v x := by
          intro x hx
          have hux : ContDiffAt ℝ 2 u x := (hu.contDiffAt (hD.mem_nhds hx)).of_le (by norm_num)
          have hvx : ContDiffAt ℝ 2 v x := (hv.contDiffAt (hD.mem_nhds hx)).of_le (by norm_num)
          rw [hessianMatrix_add_of_contDiffAt (contDiffAt_const.mul hux)
              (contDiffAt_const.mul hvx),
            hessianMatrix_smul_of_contDiffAt (1 - t) hux,
            hessianMatrix_smul_of_contDiffAt t hvx]
        have hvu_hess : ∀ x ∈ D,
            euclidHessian (fun y ↦ v y - u y) x = euclidHessian v x - euclidHessian u x := by
          intro x hx
          exact hessianMatrix_sub_of_contDiffAt
            ((hv.contDiffAt (hD.mem_nhds hx)).of_le (by norm_num))
            ((hu.contDiffAt (hD.mem_nhds hx)).of_le (by norm_num))
        have hF_eq : Set.EqOn (fun x ↦ F (t, x))
            (fun x ↦ η x * (kwNewtonTensor (j - 1) (euclidHessian wt x) *
              euclidHessian (fun y ↦ v y - u y) x).trace) D := fun x hx ↦ by
          simp only [F, hx, ite_true, hwt_hess x hx, hvu_hess x hx]
        rw [setIntegral_congr_fun hD.measurableSet hF_eq,
          integral_mul_trace_newtonTensor_hessian hD hwt_cd hvu_cd hη_cd hη_cs
            (hη_supp.trans hG_sub) (j - 1)]
        rw [neg_nonpos]
        refine setIntegral_nonneg hD.measurableSet fun x hx ↦ ?_
        have hwt_adm : IsKAdmissibleMatrix k (euclidHessian wt x) := by
          rw [hwt_hess x hx]
          exact isKAdmissibleMatrix_add hkN
            (isKAdmissibleMatrix_smul (by linarith [ht.2]) (hu_adm x hx))
            (isKAdmissibleMatrix_smul ht.1.le (hv_adm x hx))
        have hT_psd : ∀ ξ : Fin N → ℝ,
            0 ≤ ξ ⬝ᵥ (kwNewtonTensor (j - 1) (euclidHessian wt x) *ᵥ ξ) :=
          newtonTensor_posSemidef_of_isKAdmissible hkN hwt_adm (by omega)
        have hdη_eq : ∀ i : Fin N,
            fderiv ℝ η x (EuclideanSpace.single i 1) =
              deriv χ (v x - u x) *
                fderiv ℝ (fun y ↦ v y - u y) x (EuclideanSpace.single i 1) := fun i ↦ by
          have hev : η =ᶠ[𝓝 x] fun y ↦ χ (v y - u y) :=
            Filter.mem_of_superset (hD.mem_nhds hx) fun y hy ↦ by simp [η, hy]
          have hvu_diff : DifferentiableAt ℝ (fun y ↦ v y - u y) x :=
            ((hv.contDiffAt (hD.mem_nhds hx)).sub
              (hu.contDiffAt (hD.mem_nhds hx))).differentiableAt (by norm_num)
          have hχ_diff : HasDerivAt χ (deriv χ (v x - u x)) (v x - u x) :=
            ((hχ_cd.differentiable (by norm_num)) (v x - u x)).hasDerivAt
          have hcomp := (hχ_diff.comp_hasFDerivAt x hvu_diff.hasFDerivAt).fderiv
          rw [hev.fderiv_eq]
          change fderiv ℝ (χ ∘ fun y ↦ v y - u y) x (EuclideanSpace.single i 1) = _
          rw [hcomp]
          simp [smul_eq_mul]
        let ξ : Fin N → ℝ := fun i ↦ fderiv ℝ (fun y ↦ v y - u y) x (EuclideanSpace.single i 1)
        have hquad : ∑ i : Fin N, ∑ l : Fin N,
            fderiv ℝ η x (EuclideanSpace.single i 1) *
              kwNewtonTensor (j - 1) (euclidHessian wt x) i l *
              fderiv ℝ (fun y ↦ v y - u y) x (EuclideanSpace.single l 1) =
            deriv χ (v x - u x) * (ξ ⬝ᵥ (kwNewtonTensor (j - 1) (euclidHessian wt x) *ᵥ ξ)) := by
          simp_rw [hdη_eq, dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by
            dsimp only [ξ]; ring
        rw [hquad]
        exact mul_nonneg (hχ_deriv_nn (v x - u x)) (hT_psd ξ)
      have hfub := MeasureTheory.integral_integral_swap (f := fun t x ↦ F (t, x)) hF_int
      have hconv : (∫ x in D, η x * (kHessianOp j v x - kHessianOp j u x)) =
          ∫ x in D, ∫ t in Set.Ioc (0 : ℝ) 1, F (t, x) := by
        refine setIntegral_congr_fun hD.measurableSet fun x hx ↦ ?_
        rw [hFTC x hx, intervalIntegral.integral_of_le zero_le_one]
      rw [hconv, ← hfub]
      exact setIntegral_nonpos measurableSet_Ioc hslice_nonpos
    have hcont_on : ∀ w : EuclideanSpace ℝ (Fin N) → ℝ, ContDiffOn ℝ 3 w D →
        IntegrableOn (fun x ↦ η x * kHessianOp j w x) D := fun w hw ↦ by
      let B : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ if x ∈ D then η x * kHessianOp j w x else 0
      have hB_supp : tsupport B ⊆ tsupport η := by
        refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport η)
        refine subset_closure fun h0 ↦ hx ?_; simp [B, h0]
      have hB_cont_on : ContinuousOn B D := by
        refine ContinuousOn.congr (f := fun x ↦ η x * kHessianOp j w x) ?_
          (fun x hx ↦ by simp [B, hx])
        have hHw := (contDiffOn_hessianMatrix (n := 1) hD hw).continuousOn
        simp_rw [kHessianOp_def]
        exact hη_cd.continuous.continuousOn.mul
          ((contDiff_elemSymmMatrix (N := N) (r := (0 : WithTop ℕ∞)) j).continuous
            |>.comp_continuousOn hHw)
      have hB_cont : Continuous B :=
        (contDiff_indicator_of_tsupport_subset (n := 0) hD (contDiffOn_zero.mpr hB_cont_on)
          ((hB_supp.trans hη_supp).trans hG_sub) (fun x hx ↦ by simp [B, hx])).continuous
      have hB_cs : HasCompactSupport B := hη_cs.of_isClosed_subset (isClosed_tsupport B) hB_supp
      exact (hB_cont.integrable_of_hasCompactSupport hB_cs).integrableOn.congr_fun
        (fun x hx ↦ by simp [B, hx]) hD.measurableSet
    have hsplit : (∫ x in D, η x * (kHessianOp j v x - kHessianOp j u x)) =
        (∫ x in D, η x * kHessianOp j v x) - (∫ x in D, η x * kHessianOp j u x) := by
      have heq : (fun x ↦ η x * (kHessianOp j v x - kHessianOp j u x)) =
          fun x ↦ η x * kHessianOp j v x - η x * kHessianOp j u x := funext fun x ↦ mul_sub ..
      rw [heq, integral_sub (hcont_on v hv) (hcont_on u hu)]
    have hle_D : (∫ x in D, η x * kHessianOp j v x) ≤ ∫ x in D, η x * kHessianOp j u x := by
      linarith
    have hrestrict : ∀ w : EuclideanSpace ℝ (Fin N) → ℝ,
        (∫ x in D, η x * kHessianOp j w x) =
          ∫ x in G, Real.smoothTransition ((v x - u x) / ε) * kHessianOp j w x := fun w ↦ by
      have hsubGD : G ⊆ D := fun _ hx ↦ hx.1
      have hzero_sdiff : ∀ x ∈ D \ G, η x * kHessianOp j w x = 0 := fun x hx ↦ by
        have hle : v x - u x ≤ 0 := by
          have : ¬ u x < v x := fun hlt ↦ hx.2 ⟨hx.1, hlt⟩
          linarith
        simp [η, hx.1, χ, Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg hle hε.le)]
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hsubGD hzero_sdiff]
      refine setIntegral_congr_fun hGo.measurableSet fun x hx ↦ ?_
      simp [η, hx.1, χ]
    rwa [hrestrict v, hrestrict u] at hle_D
  have hint_w : ∀ w : EuclideanSpace ℝ (Fin N) → ℝ, ContDiffOn ℝ 3 w D →
      IntegrableOn (fun x ↦ kHessianOp j w x) G := fun w hw ↦ by
    have hHw := (contDiffOn_hessianMatrix (n := 1) hD hw).continuousOn
    have hcont : ContinuousOn (fun x ↦ kHessianOp j w x) (closure G) := by
      have heq_k : (fun x ↦ kHessianOp j w x) = fun x ↦ elemSymmMatrix j (euclidHessian w x) :=
        funext fun _ ↦ kHessianOp_def ..
      rw [heq_k]
      exact ((contDiff_elemSymmMatrix (N := N) (r := (0 : WithTop ℕ∞)) j).continuous
        |>.comp_continuousOn hHw).mono hG_sub
    exact (hcont.integrableOn_compact hG_comp).mono_set subset_closure
  have hint_v := hint_w v hv
  have hint_u := hint_w u hu
  have hle_n : ∀ n : ℕ,
      (∫ x in G, Real.smoothTransition ((v x - u x) / ((n : ℝ) + 1)⁻¹) * kHessianOp j v x) ≤
        ∫ x in G, kHessianOp j u x := fun n ↦ by
    have hε : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    calc (∫ x in G, Real.smoothTransition ((v x - u x) / ((n : ℝ) + 1)⁻¹) * kHessianOp j v x)
        ≤ ∫ x in G, Real.smoothTransition ((v x - u x) / ((n : ℝ) + 1)⁻¹) * kHessianOp j u x :=
          hstep _ hε
      _ ≤ ∫ x in G, kHessianOp j u x := by
          refine setIntegral_mono_on ?_ hint_u hGo.measurableSet fun x hx ↦ ?_
          · refine hint_u.bdd_mul (c := 1) ?_ (Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
              exact Real.smoothTransition.le_one _)
            exact (Real.smoothTransition.continuous.comp_continuousOn
              (((hv.continuousOn.sub hu.continuousOn).mono (Set.sep_subset D _)).div_const
                _)).aestronglyMeasurable hGo.measurableSet
          · have hnn : 0 ≤ kHessianOp j u x := by
              rw [kHessianOp_def]
              exact ((isKAdmissibleMatrix_iff k _).mp (hu_adm x hx.1)).2 j hj1 hjk
            nlinarith [Real.smoothTransition.le_one ((v x - u x) / ((n : ℝ) + 1)⁻¹)]
  have htend_v : Tendsto
      (fun n : ℕ ↦
        ∫ x in G, Real.smoothTransition ((v x - u x) / ((n : ℝ) + 1)⁻¹) * kHessianOp j v x)
      atTop (𝓝 (∫ x in G, kHessianOp j v x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |kHessianOp j v x|) ?_
      hint_v.norm ?_ ?_
    · intro n
      refine ((Real.smoothTransition.continuous.comp_continuousOn
        (((hv.continuousOn.sub hu.continuousOn).mono (Set.sep_subset D _)).div_const
          _)).aestronglyMeasurable hGo.measurableSet).mul hint_v.aestronglyMeasurable
    · intro n
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)
    · filter_upwards [ae_restrict_mem hGo.measurableSet] with x hx
      have hpos : 0 < v x - u x := sub_pos.mpr hx.2
      have hev : ∀ᶠ n : ℕ in atTop,
          Real.smoothTransition ((v x - u x) / ((n : ℝ) + 1)⁻¹) * kHessianOp j v x =
            kHessianOp j v x := by
        rcases exists_nat_gt ((v x - u x)⁻¹) with ⟨N₀, hN₀⟩
        filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
        have hge1 : 1 ≤ (v x - u x) / ((n : ℝ) + 1)⁻¹ := by
          rw [div_inv_eq_mul]
          have h1 : (v x - u x)⁻¹ < (n : ℝ) + 1 := by
            have : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            linarith
          have h2 := mul_lt_mul_of_pos_left h1 hpos
          rw [mul_inv_cancel₀ hpos.ne'] at h2
          exact h2.le
        rw [Real.smoothTransition.one_of_one_le hge1, one_mul]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact le_of_tendsto htend_v (Eventually.of_forall hle_n)

end SmoothTotalMassComparison


end TauCeti.PDE
