/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Miranda--Talenti Identity and Flux Energy Bounds in $W^{1,2}$

Localized Miranda--Talenti integration-by-parts identities for $C^2$ and $W^{1,2}$ vector fields
with $L^2$ weak divergence on Euclidean balls, together with the pointwise Frobenius-to-trace
inequality for symmetric Hessians multiplied by radial elliptic Jacobian matrices and the resulting
interior $W^{1,2}$ flux energy bound.

## Main declarations

* `PaperLib.NonlinearPotentialPDE.mirandaTalenti_cutoff_identity_contDiff`: smooth localized
  Miranda--Talenti identity on $B_R(x_0)$.
* `PaperLib.NonlinearPotentialPDE.mirandaTalenti_cutoff_identity_w12`: $W^{1,2}$ localized
  Miranda--Talenti identity via smooth mollification for vector fields with $L^2$ weak divergence.
* `PaperLib.NonlinearPotentialPDE.symmetric_radialDiffMatrix_frobenius_le`: pointwise
  Frobenius-to-trace inequality for $(a I + b \xi \otimes \xi) H$ with $H$ symmetric.
* `PaperLib.NonlinearPotentialPDE.mirandaTalenti_flux_energy_bound`: interior $W^{1,2}(B_{1/2}(0))$
  flux energy bound controlled by $\|V\|_{L^2(B_{3/4}(0))}^2 + \|f\|_{L^2(B_{3/4}(0))}^2$.

## References

* A. Cianchi and V. G. Maz'ya, *Second-order two-sided estimates in nonlinear elliptic problems*,
  Arch. Ration. Mech. Anal. 229 (2018), no. 2, 569--599, Theorem 1.1.
* P. Tolksdorf, *Regularity for a more general class of quasilinear elliptic equations*,
  J. Differential Equations 51 (1984), no. 1, 126--150.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open TauCeti
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace Matrix Topology

namespace PaperLib.NonlinearPotentialPDE

/-! ### 1. Smooth Localized Miranda--Talenti Identity -/

section SmoothIdentity

private lemma contDiffAt_mul_zero_outside {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) {n : WithTop ℕ∞} (hn : n ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
    {η g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hη : ContDiff ℝ ∞ η) (hη_sub : tsupport η ⊆ U) (hg : ContDiffOn ℝ n g U)
    (x : EuclideanSpace ℝ (Fin N)) :
    ContDiffAt ℝ n (fun y ↦ η y * g y) x := by
  by_cases hx : x ∈ U
  · exact (hη.contDiffAt.of_le hn).mul (hg.contDiffAt (hU.mem_nhds hx))
  · have hx_compl : x ∈ (tsupport η)ᶜ := fun h ↦ hx (hη_sub h)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hx_compl] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

private lemma fderiv_mul_smooth_outside {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) {η g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hη : ContDiff ℝ ∞ η) (hη_sub : tsupport η ⊆ U) (hg : ContDiffOn ℝ 1 g U)
    (x v : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (fun y ↦ η y * g y) x v =
      fderiv ℝ η x v * g x + η x * fderiv ℝ g x v := by
  by_cases hx : x ∈ U
  · have hηd : DifferentiableAt ℝ η x := (hη.differentiable (by simp)).differentiableAt
    have hgd : DifferentiableAt ℝ g x :=
      (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
    rw [fderiv_fun_mul hηd hgd]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  · have hx_compl : x ∈ (tsupport η)ᶜ := fun h ↦ hx (hη_sub h)
    have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport hx_compl
    have hfη0 : fderiv ℝ η x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hx_compl (tsupport_fderiv_subset ℝ h)
    have hmul0 : fderiv ℝ (fun y ↦ η y * g y) x = 0 := by
      refine (HasFDerivAt.congr_of_eventuallyEq (hasFDerivAt_const (0 : ℝ) x) ?_).fderiv
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hx_compl] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    simp [hmul0, hη0, hfη0]

private lemma fderiv_coord_partial_contDiffAt {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) {V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hV : ContDiffOn ℝ 2 V U) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ U) (j i : Fin N) :
    ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ V y (EuclideanSpace.single j 1) i) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ V) x :=
    (hV.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)
  let eval : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace.single j 1))
  exact eval.contDiff.contDiffAt.comp x h1

private lemma fderiv_coord_partial_symm {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) {V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hV : ContDiffOn ℝ 2 V U) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ U) (i j : Fin N) :
    fderiv ℝ (fun y ↦ fderiv ℝ V y (EuclideanSpace.single j 1) i) x (EuclideanSpace.single i 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ V y (EuclideanSpace.single i 1) i) x
        (EuclideanSpace.single j 1) := by
  have hV_at : ContDiffAt ℝ 2 V x := hV.contDiffAt (hU.mem_nhds hx)
  have h1 : DifferentiableAt ℝ (fderiv ℝ V) x :=
    (hV_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let eval : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace.single j 1))
  let eval' : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace.single i 1))
  have hL : fderiv ℝ (fun y ↦ fderiv ℝ V y (EuclideanSpace.single j 1) i) x
      (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) i := by
    have hc := eval.hasFDerivAt.comp x h1.hasFDerivAt
    simpa [eval, Function.comp_def] using
      congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) hc.fderiv
  have hR : fderiv ℝ (fun y ↦ fderiv ℝ V y (EuclideanSpace.single i 1) i) x
      (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) i := by
    have hc := eval'.hasFDerivAt.comp x h1.hasFDerivAt
    simpa [eval', Function.comp_def] using
      congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1)) hc.fderiv
  rw [hL, hR, (hV_at.isSymmSndFDerivAt (by simp)).eq]

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa (integrable_finset_sum_real s hfs), ih hfs]

private lemma memLp_finset_sum_real {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (s : Finset ι) {f : ι → α → E} [NormedAddCommGroup E]
    (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ} {l : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Smooth Localized Miranda--Talenti Identity.**
For $x_0 \in \mathbb{R}^N$, $R > 0$, $V \in C^2(B_R(x_0); \mathbb{R}^N)$, and
$\eta \in C_c^\infty(\mathbb{R}^N)$ with $\mathrm{supp}(\eta) \subseteq B_R(x_0)$,
integration by parts twice and Schwarz's symmetry of second derivatives yield
$\int_{B_R(x_0)} \eta^2 \sum_{i,j} \partial_i V_j\,\partial_j V_i\,dx
= \int_{B_R(x_0)} \eta^2 (\sum_i \partial_i V_i)^2\,dx
+ 2 \int_{B_R(x_0)} \eta \sum_{i,j} (\partial_j \eta\,V_j\,\partial_i V_i
- \partial_i \eta\,V_j\,\partial_j V_i)\,dx$. -/
theorem mirandaTalenti_cutoff_identity_contDiff {N : ℕ} {x₀ : EuclideanSpace ℝ (Fin N)}
    {R : ℝ} (hR : 0 < R) {V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hV : ContDiffOn ℝ 2 V (ball x₀ R)) {η : EuclideanSpace ℝ (Fin N) → ℝ}
    (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η) (hη_sub : tsupport η ⊆ ball x₀ R) :
    ∫ x in ball x₀ R, η x ^ 2 *
        ∑ i : Fin N, ∑ j : Fin N,
          fderiv ℝ V x (EuclideanSpace.single i 1) j *
            fderiv ℝ V x (EuclideanSpace.single j 1) i =
      (∫ x in ball x₀ R, η x ^ 2 *
          (∑ i : Fin N, fderiv ℝ V x (EuclideanSpace.single i 1) i) ^ 2) +
        2 * ∫ x in ball x₀ R, η x *
          ∑ i : Fin N, ∑ j : Fin N,
            (fderiv ℝ η x (EuclideanSpace.single j 1) * V x j *
                fderiv ℝ V x (EuclideanSpace.single i 1) i -
              fderiv ℝ η x (EuclideanSpace.single i 1) * V x j *
                fderiv ℝ V x (EuclideanSpace.single j 1) i) := by
  have _ := hR
  let e : Fin N → EuclideanSpace ℝ (Fin N) := fun i ↦ EuclideanSpace.single i 1
  let A : Fin N → EuclideanSpace ℝ (Fin N) → ℝ := fun j x ↦ η x * V x j
  let B : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun j i x ↦ η x * fderiv ℝ V x (e j) i
  have hA_cd : ∀ j, ContDiff ℝ 1 (A j) := fun j ↦
    contDiff_iff_contDiffAt.mpr fun x ↦
      contDiffAt_mul_zero_outside isOpen_ball (by simp) hη hη_sub
        (((EuclideanSpace.proj j).contDiff.contDiffOn.comp hV (mapsTo_univ _ _)).of_le
          (by norm_num)) x
  have hB_cd : ∀ j i, ContDiff ℝ 1 (B j i) := fun j i ↦
    contDiff_iff_contDiffAt.mpr fun x ↦
      contDiffAt_mul_zero_outside isOpen_ball (by simp) hη hη_sub
        (fun y hy ↦ (fderiv_coord_partial_contDiffAt isOpen_ball hV hy j i).contDiffWithinAt) x
  have hA_cpt : ∀ j, HasCompactSupport (A j) := fun j ↦ hη_cpt.mul_right
  have hB_cpt : ∀ j i, HasCompactSupport (B j i) := fun j i ↦ hη_cpt.mul_right
  have hA_sub : ∀ j, tsupport (A j) ⊆ ball x₀ R := fun j ↦
    (tsupport_mul_subset_left (f := η)).trans hη_sub
  have hibp : ∀ (f g : EuclideanSpace ℝ (Fin N) → ℝ),
      ContDiff ℝ 1 f → ContDiff ℝ 1 g → HasCompactSupport f → HasCompactSupport g →
      ∀ v : EuclideanSpace ℝ (Fin N),
        ∫ x, f x * fderiv ℝ g x v = -∫ x, fderiv ℝ f x v * g x := fun f g hf hg hfc hgc v ↦
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        hg.continuous).integrable_of_hasCompactSupport
        (((hfc.fderiv ℝ).comp_left (g := fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦ L v)
          (by simp)).mul_right))
      ((hf.continuous.mul ((hg.continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_of_hasCompactSupport hfc.mul_right)
      ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hfc.mul_right)
      (fun x _ ↦ hf.differentiable one_ne_zero x) (fun x _ ↦ hg.differentiable one_ne_zero x)
  have hint_AB1 : ∀ j k l v, Integrable (fun x ↦ A j x * fderiv ℝ (B k l) x v) volume :=
    fun j k l v ↦ ((hA_cd j).continuous.mul (((hB_cd k l).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport (hA_cpt j).mul_right
  have hint_AB2 : ∀ j k l v, Integrable (fun x ↦ fderiv ℝ (A j) x v * B k l x) volume :=
    fun j k l v ↦ ((((hA_cd j).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      (hB_cd k l).continuous).integrable_of_hasCompactSupport (hB_cpt k l).mul_left
  have hpair : ∀ i j : Fin N,
      ∫ x, (A j x * fderiv ℝ (B j i) x (e i) + fderiv ℝ (A j) x (e i) * B j i x) =
        ∫ x, (A j x * fderiv ℝ (B i i) x (e j) + fderiv ℝ (A j) x (e j) * B i i x) := fun i j ↦ by
    rw [integral_add (hint_AB1 j j i (e i)) (hint_AB2 j j i (e i)),
      integral_add (hint_AB1 j i i (e j)) (hint_AB2 j i i (e j)),
      hibp (A j) (B j i) (hA_cd j) (hB_cd j i) (hA_cpt j) (hB_cpt j i) (e i),
      hibp (A j) (B i i) (hA_cd j) (hB_cd i i) (hA_cpt j) (hB_cpt i i) (e j)]
    simp
  have hpoint : ∀ i j x,
      (A j x * fderiv ℝ (B j i) x (e i) + fderiv ℝ (A j) x (e i) * B j i x) -
      (A j x * fderiv ℝ (B i i) x (e j) + fderiv ℝ (A j) x (e j) * B i i x) =
      η x ^ 2 * (fderiv ℝ V x (e i) j * fderiv ℝ V x (e j) i -
        fderiv ℝ V x (e j) j * fderiv ℝ V x (e i) i) -
      2 * (η x * (fderiv ℝ η x (e j) * V x j * fderiv ℝ V x (e i) i -
        fderiv ℝ η x (e i) * V x j * fderiv ℝ V x (e j) i)) := by
    intro i j x
    by_cases hx : x ∈ ball x₀ R
    · have hV_proj : ContDiffOn ℝ 1 (fun y ↦ V y j) (ball x₀ R) :=
        ((EuclideanSpace.proj j).contDiff.contDiffOn.comp hV (mapsTo_univ _ _)).of_le
          (by norm_num)
      have hV_deriv : fderiv ℝ (fun y ↦ V y j) x (e i) = fderiv ℝ V x (e i) j ∧
          fderiv ℝ (fun y ↦ V y j) x (e j) = fderiv ℝ V x (e j) j := by
        have hVd := (hV.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)
        have hc := (EuclideanSpace.proj j).hasFDerivAt.comp x hVd.hasFDerivAt
        constructor <;> simpa [Function.comp_def] using
          congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦ L _) hc.fderiv
      have hAi := fderiv_mul_smooth_outside isOpen_ball hη hη_sub hV_proj x (e i)
      have hAj := fderiv_mul_smooth_outside isOpen_ball hη hη_sub hV_proj x (e j)
      have hBji := fderiv_mul_smooth_outside isOpen_ball hη hη_sub
        (fun y hy ↦ (fderiv_coord_partial_contDiffAt isOpen_ball hV hy j i).contDiffWithinAt)
        x (e i)
      have hBii := fderiv_mul_smooth_outside isOpen_ball hη hη_sub
        (fun y hy ↦ (fderiv_coord_partial_contDiffAt isOpen_ball hV hy i i).contDiffWithinAt)
        x (e j)
      have hsymm := fderiv_coord_partial_symm isOpen_ball hV hx i j
      dsimp only [A, B] at hAi hAj hBji hBii ⊢
      rw [hAi, hAj, hBji, hBii, hV_deriv.1, hV_deriv.2, hsymm]; ring
    · have hx_compl : x ∈ (tsupport η)ᶜ := fun h ↦ hx (hη_sub h)
      have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport hx_compl
      have hfη0 : fderiv ℝ η x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hx_compl (tsupport_fderiv_subset ℝ h)
      have hfA0 : fderiv ℝ (A j) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hx (hA_sub j (tsupport_fderiv_subset ℝ h))
      simp [A, B, hη0, hfη0, hfA0]
  have hzero_term : ∀ i j : Fin N,
      ∫ x, (η x ^ 2 * (fderiv ℝ V x (e i) j * fderiv ℝ V x (e j) i -
          fderiv ℝ V x (e j) j * fderiv ℝ V x (e i) i) -
        2 * (η x * (fderiv ℝ η x (e j) * V x j * fderiv ℝ V x (e i) i -
          fderiv ℝ η x (e i) * V x j * fderiv ℝ V x (e j) i))) = 0 := fun i j ↦ by
    have heq :
        (fun x ↦ η x ^ 2 * (fderiv ℝ V x (e i) j * fderiv ℝ V x (e j) i -
            fderiv ℝ V x (e j) j * fderiv ℝ V x (e i) i) -
          2 * (η x * (fderiv ℝ η x (e j) * V x j * fderiv ℝ V x (e i) i -
            fderiv ℝ η x (e i) * V x j * fderiv ℝ V x (e j) i))) =
        fun x ↦ (A j x * fderiv ℝ (B j i) x (e i) + fderiv ℝ (A j) x (e i) * B j i x) -
          (A j x * fderiv ℝ (B i i) x (e j) + fderiv ℝ (A j) x (e j) * B i i x) :=
      funext fun x ↦ (hpoint i j x).symm
    have hint_add : ∀ j k l v, Integrable
        (fun x ↦ A j x * fderiv ℝ (B k l) x v + fderiv ℝ (A j) x v * B k l x) volume :=
      fun j k l v ↦ (hint_AB1 j k l v).add (hint_AB2 j k l v)
    rw [heq, integral_sub (hint_add j j i (e i)) (hint_add j i i (e j)), hpair i j, sub_self]
  have hcont_prod : ∀ i j k l : Fin N,
      Integrable (fun x ↦ η x ^ 2 * (fderiv ℝ V x (e i) j * fderiv ℝ V x (e k) l)) volume :=
    fun i j k l ↦ by
      rw [show (fun x ↦ η x ^ 2 * (fderiv ℝ V x (e i) j * fderiv ℝ V x (e k) l)) =
          fun x ↦ B i j x * B k l x from funext fun x ↦ by dsimp [B]; ring]
      exact ((hB_cd i j).continuous.mul (hB_cd k l).continuous).integrable_of_hasCompactSupport
        (hB_cpt i j).mul_right
  have hcont_err : ∀ i j : Fin N,
      Integrable (fun x ↦ η x * (fderiv ℝ η x (e j) * V x j * fderiv ℝ V x (e i) i -
        fderiv ℝ η x (e i) * V x j * fderiv ℝ V x (e j) i)) volume := by
    let Cη : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ :=
      fun j k x ↦ fderiv ℝ η x (e j) * V x k
    have hC_cont : ∀ j k, Continuous (Cη j k) := fun j k ↦
      continuous_iff_continuousAt.mpr fun x ↦ by
        by_cases hx : x ∈ ball x₀ R
        · exact (((hη.continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt).mul
            (((EuclideanSpace.proj k).continuous.continuousAt).comp
              (hV.continuousOn.continuousAt (isOpen_ball.mem_nhds hx)))
        · refine (continuousAt_const :
              ContinuousAt (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℝ)) x).congr ?_
          filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds fun h ↦ hx (hη_sub h)]
            with y hy
          have h0 : fderiv ℝ η y = 0 :=
            image_eq_zero_of_notMem_tsupport fun h ↦ hy (tsupport_fderiv_subset ℝ h)
          simp [Cη, h0]
    intro i j
    rw [show (fun x ↦ η x * (fderiv ℝ η x (e j) * V x j * fderiv ℝ V x (e i) i -
          fderiv ℝ η x (e i) * V x j * fderiv ℝ V x (e j) i)) =
        fun x ↦ Cη j j x * B i i x - Cη i j x * B j i x from
        funext fun x ↦ by dsimp [Cη, B]; ring]
    exact (((hC_cont j j).mul (hB_cd i i).continuous).integrable_of_hasCompactSupport
      (hB_cpt i i).mul_left).sub
      (((hC_cont i j).mul (hB_cd j i).continuous).integrable_of_hasCompactSupport
        (hB_cpt j i).mul_left)
  have hsum_split :
      (∑ i : Fin N, ∑ j : Fin N,
        ∫ x, η x ^ 2 * (fderiv ℝ V x (e i) j * fderiv ℝ V x (e j) i)) -
      (∑ i : Fin N, ∑ j : Fin N,
        ∫ x, η x ^ 2 * (fderiv ℝ V x (e j) j * fderiv ℝ V x (e i) i)) -
      2 * (∑ i : Fin N, ∑ j : Fin N,
        ∫ x, η x * (fderiv ℝ η x (e j) * V x j * fderiv ℝ V x (e i) i -
          fderiv ℝ η x (e i) * V x j * fderiv ℝ V x (e j) i)) = 0 := by
    calc _ = ∑ i : Fin N, ∑ j : Fin N,
            ((∫ x, η x ^ 2 * (fderiv ℝ V x (e i) j * fderiv ℝ V x (e j) i)) -
              (∫ x, η x ^ 2 * (fderiv ℝ V x (e j) j * fderiv ℝ V x (e i) i)) -
              2 * ∫ x, η x * (fderiv ℝ η x (e j) * V x j * fderiv ℝ V x (e i) i -
                fderiv ℝ η x (e i) * V x j * fderiv ℝ V x (e j) i)) := by
            simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ = ∑ i : Fin N, ∑ j : Fin N,
            ∫ x, (η x ^ 2 * (fderiv ℝ V x (e i) j * fderiv ℝ V x (e j) i -
                fderiv ℝ V x (e j) j * fderiv ℝ V x (e i) i) -
              2 * (η x * (fderiv ℝ η x (e j) * V x j * fderiv ℝ V x (e i) i -
                fderiv ℝ η x (e i) * V x j * fderiv ℝ V x (e j) i))) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            have hsub1 := integral_sub (hcont_prod i j j i) (hcont_prod j j i i)
            have hsub2 := integral_sub ((hcont_prod i j j i).sub (hcont_prod j j i i))
              ((hcont_err i j).const_mul 2)
            dsimp only [Pi.sub_apply] at hsub2
            rw [← integral_const_mul 2, ← hsub1, ← hsub2]
            exact integral_congr_ae (.of_forall fun x ↦ by ring)
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ hzero_term i j
  have hball_sum : ∀ {g : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
      (hg : ∀ i j, Integrable (g i j) volume)
      (hg0 : ∀ i j x, x ∉ ball x₀ R → g i j x = 0),
      ∫ x in ball x₀ R, ∑ i : Fin N, ∑ j : Fin N, g i j x =
        ∑ i : Fin N, ∑ j : Fin N, ∫ x, g i j x := fun hg hg0 ↦ by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rw [integral_finset_sum_real Finset.univ fun i _ ↦
        integrable_finset_sum_real Finset.univ fun j _ ↦ hg i j]
      exact Finset.sum_congr rfl fun i _ ↦ integral_finset_sum_real Finset.univ fun j _ ↦ hg i j
    · intro x hx; exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ hg0 i j x hx
  have hL : ∫ x in ball x₀ R, η x ^ 2 *
        ∑ i : Fin N, ∑ j : Fin N, fderiv ℝ V x (e i) j * fderiv ℝ V x (e j) i =
      ∑ i : Fin N, ∑ j : Fin N,
        ∫ x, η x ^ 2 * (fderiv ℝ V x (e i) j * fderiv ℝ V x (e j) i) := by
    simp_rw [Finset.mul_sum]
    exact hball_sum (fun i j ↦ hcont_prod i j j i) fun i j x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hη_sub h)]
  have hR1 : ∫ x in ball x₀ R, η x ^ 2 * (∑ i : Fin N, fderiv ℝ V x (e i) i) ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N,
        ∫ x, η x ^ 2 * (fderiv ℝ V x (e j) j * fderiv ℝ V x (e i) i) := by
    have hsq : (fun x ↦ η x ^ 2 * (∑ i : Fin N, fderiv ℝ V x (e i) i) ^ 2) =
        fun x ↦ ∑ i : Fin N, ∑ j : Fin N,
          η x ^ 2 * (fderiv ℝ V x (e j) j * fderiv ℝ V x (e i) i) := by
      ext x; rw [sq (∑ i : Fin N, fderiv ℝ V x (e i) i), Finset.sum_mul]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    rw [hsq]
    exact hball_sum (fun i j ↦ hcont_prod j j i i) fun i j x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hη_sub h)]
  have hR2 : ∫ x in ball x₀ R, η x *
        ∑ i : Fin N, ∑ j : Fin N,
          (fderiv ℝ η x (e j) * V x j * fderiv ℝ V x (e i) i -
            fderiv ℝ η x (e i) * V x j * fderiv ℝ V x (e j) i) =
      ∑ i : Fin N, ∑ j : Fin N,
        ∫ x, η x * (fderiv ℝ η x (e j) * V x j * fderiv ℝ V x (e i) i -
          fderiv ℝ η x (e i) * V x j * fderiv ℝ V x (e j) i) := by
    simp_rw [Finset.mul_sum]
    exact hball_sum hcont_err fun i j x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hη_sub h)]
  dsimp only [e] at hsum_split hL hR1 hR2
  linarith

end SmoothIdentity

/-! ### 2. $W^{1,2}$ Localized Miranda--Talenti Identity via Mollification -/

section W12Identity

private lemma memLp_bdd_mul_real {N : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    {ψ u : EuclideanSpace ℝ (Fin N) → ℝ} (hψ_meas : AEStronglyMeasurable ψ μ)
    {M : ℝ} (hψ_bd : ∀ x, |ψ x| ≤ M) (hu : MemLp u 2 μ) :
    MemLp (fun x ↦ ψ x * u x) 2 μ :=
  (hu.const_mul M).mono (hψ_meas.mul hu.aestronglyMeasurable) (.of_forall fun x ↦ by
    simp only [Real.norm_eq_abs, abs_mul]
    calc |ψ x| * |u x| ≤ M * |u x| := mul_le_mul_of_nonneg_right (hψ_bd x) (abs_nonneg _)
      _ ≤ |M| * |u x| := mul_le_mul_of_nonneg_right (le_abs_self M) (abs_nonneg _))

private lemma toLp_sub_eq {N : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    {f g : EuclideanSpace ℝ (Fin N) → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (hf.sub hg).toLp (f - g) = hf.toLp f - hg.toLp g := by
  ext1
  filter_upwards [(hf.sub hg).coeFn_toLp, Lp.coeFn_sub (hf.toLp f) (hg.toLp g),
    hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2 h3 h4
  rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4]

private lemma norm_setIntegral_weight_mul_le {N : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin N))} {ψ u v : EuclideanSpace ℝ (Fin N) → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hψ : ∀ x, |ψ x| ≤ M)
    (hu : MemLp u 2 (volume.restrict s)) (hv : MemLp v 2 (volume.restrict s)) :
    ‖∫ x in s, ψ x * (u x * v x)‖ ≤ M * (‖hu.toLp u‖ * ‖hv.toLp v‖) := by
  let μ := volume.restrict s
  have hu_n : MemLp (fun x ↦ |u x|) 2 μ := hu.norm
  have hv_n : MemLp (fun x ↦ |v x|) 2 μ := hv.norm
  have hcs := abs_real_inner_le_norm (hu_n.toLp (fun x ↦ |u x|)) (hv_n.toLp (fun x ↦ |v x|))
  have hnorm_eq : ∀ {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw : MemLp w 2 μ)
      (hwn : MemLp (fun x ↦ |w x|) 2 μ), ‖hwn.toLp (fun x ↦ |w x|)‖ = ‖hw.toLp w‖ := by
    intro w hw hwn
    rw [Lp.norm_toLp, Lp.norm_toLp]
    congr 1; exact eLpNorm_congr_norm_ae hwn.aestronglyMeasurable hw.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by simp)
  have hinn : ⟪hu_n.toLp (fun x ↦ |u x|), hv_n.toLp (fun x ↦ |v x|)⟫_ℝ =
      ∫ x in s, |u x| * |v x| := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu_n.coeFn_toLp, hv_n.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]; simp [mul_comm]
  rw [hnorm_eq hu hu_n, hnorm_eq hv hv_n, hinn] at hcs
  calc ‖∫ x in s, ψ x * (u x * v x)‖
      ≤ ∫ x in s, ‖ψ x * (u x * v x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in s, M * (|u x| * |v x|) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((hu_n.integrable_mul hv_n).const_mul M) (Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (hψ x) le_rfl (by positivity) hM
    _ = M * ∫ x in s, |u x| * |v x| := integral_const_mul _ _
    _ ≤ M * abs (∫ x in s, |u x| * |v x|) := mul_le_mul_of_nonneg_left (le_abs_self _) hM
    _ ≤ M * (‖hu.toLp u‖ * ‖hv.toLp v‖) := mul_le_mul_of_nonneg_left hcs hM

private lemma toLp_sub_norm_tendsto_zero {N : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    {ak : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} {a : EuclideanSpace ℝ (Fin N) → ℝ}
    (hak_mem : ∀ k, MemLp (ak k) 2 μ) (ha_mem : MemLp a 2 μ)
    (hak_lim : Tendsto (fun k ↦ eLpNorm (ak k - a) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖(hak_mem k).toLp (ak k) - ha_mem.toLp a‖) atTop (𝓝 0) := by
  have h0 : Tendsto (fun k ↦ (eLpNorm (ak k - a) 2 μ).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hak_lim
  exact h0.congr fun k ↦ by rw [← toLp_sub_eq (hak_mem k) ha_mem, Lp.norm_toLp]

private lemma tendsto_setIntegral_weight_mul_of_tendsto_eLpNorm {N : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin N))}
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ_meas : AEStronglyMeasurable ψ (volume.restrict s))
    {M : ℝ} (hM : 0 ≤ M) (hψ_bd : ∀ x, |ψ x| ≤ M)
    {ak bk : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} {a b : EuclideanSpace ℝ (Fin N) → ℝ}
    (hak_mem : ∀ k, MemLp (ak k) 2 (volume.restrict s))
    (hbk_mem : ∀ k, MemLp (bk k) 2 (volume.restrict s))
    (ha_mem : MemLp a 2 (volume.restrict s)) (hb_mem : MemLp b 2 (volume.restrict s))
    (hak_lim : Tendsto (fun k ↦ eLpNorm (ak k - a) 2 (volume.restrict s)) atTop (𝓝 0))
    (hbk_lim : Tendsto (fun k ↦ eLpNorm (bk k - b) 2 (volume.restrict s)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x in s, ψ x * (ak k x * bk k x)) atTop
      (𝓝 (∫ x in s, ψ x * (a x * b x))) := by
  have hak_toReal := toLp_sub_norm_tendsto_zero hak_mem ha_mem hak_lim
  have hbk_toReal := toLp_sub_norm_tendsto_zero hbk_mem hb_mem hbk_lim
  have hbk_norm_lim : Tendsto (fun k ↦ ‖(hbk_mem k).toLp (bk k)‖) atTop (𝓝 ‖hb_mem.toLp b‖) :=
    (tendsto_iff_norm_sub_tendsto_zero.mpr hbk_toReal).norm
  have hprod_lim : Tendsto (fun k ↦ M * (‖(hak_mem k).toLp (ak k) - ha_mem.toLp a‖ *
      ‖(hbk_mem k).toLp (bk k)‖ +
      ‖ha_mem.toLp a‖ * ‖(hbk_mem k).toLp (bk k) - hb_mem.toLp b‖)) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero, add_zero] using
      ((hak_toReal.mul hbk_norm_lim).add (tendsto_const_nhds.mul hbk_toReal)).const_mul M
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hprod_lim
  have hint_prod : ∀ {u v : EuclideanSpace ℝ (Fin N) → ℝ},
      MemLp u 2 (volume.restrict s) → MemLp v 2 (volume.restrict s) →
      Integrable (fun x ↦ ψ x * (u x * v x)) (volume.restrict s) := fun hu hv ↦
    ((memLp_bdd_mul_real hψ_meas hψ_bd hu).integrable_mul hv).congr
      (.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring)
  have hsub : (∫ x in s, ψ x * (ak k x * bk k x)) - (∫ x in s, ψ x * (a x * b x)) =
      ∫ x in s, ψ x * (ak k x * bk k x) - ψ x * (a x * b x) :=
    (integral_sub (hint_prod (hak_mem k) (hbk_mem k)) (hint_prod ha_mem hb_mem)).symm
  have hadd : (∫ x in s, ψ x * ((ak k x - a x) * bk k x)) +
      (∫ x in s, ψ x * (a x * (bk k x - b x))) =
      ∫ x in s, ψ x * ((ak k x - a x) * bk k x) + ψ x * (a x * (bk k x - b x)) :=
    (integral_add (hint_prod ((hak_mem k).sub ha_mem) (hbk_mem k))
      (hint_prod ha_mem ((hbk_mem k).sub hb_mem))).symm
  have hdiff_eq : (∫ x in s, ψ x * (ak k x * bk k x)) - (∫ x in s, ψ x * (a x * b x)) =
      (∫ x in s, ψ x * ((ak k x - a x) * bk k x)) +
        (∫ x in s, ψ x * (a x * (bk k x - b x))) := by
    rw [hsub, hadd]; exact integral_congr_ae (.of_forall fun x ↦ by ring)
  have hbd1 := norm_setIntegral_weight_mul_le hM hψ_bd ((hak_mem k).sub ha_mem) (hbk_mem k)
  have hbd2 := norm_setIntegral_weight_mul_le hM hψ_bd ha_mem ((hbk_mem k).sub hb_mem)
  rw [toLp_sub_eq (hak_mem k) ha_mem] at hbd1
  rw [toLp_sub_eq (hbk_mem k) hb_mem] at hbd2
  rw [hdiff_eq]
  calc ‖(∫ x in s, ψ x * ((ak k x - a x) * bk k x)) +
          (∫ x in s, ψ x * (a x * (bk k x - b x)))‖
      ≤ ‖∫ x in s, ψ x * ((ak k x - a x) * bk k x)‖ +
          ‖∫ x in s, ψ x * (a x * (bk k x - b x))‖ := norm_add_le _ _
    _ ≤ M * (‖(hak_mem k).toLp (ak k) - ha_mem.toLp a‖ * ‖(hbk_mem k).toLp (bk k)‖) +
          M * (‖ha_mem.toLp a‖ * ‖(hbk_mem k).toLp (bk k) - hb_mem.toLp b‖) :=
        add_le_add hbd1 hbd2
    _ = M * (‖(hak_mem k).toLp (ak k) - ha_mem.toLp a‖ * ‖(hbk_mem k).toLp (bk k)‖ +
          ‖ha_mem.toLp a‖ * ‖(hbk_mem k).toLp (bk k) - hb_mem.toLp b‖) := by ring

private lemma fderiv_convolution_indicator_coord {N : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin N))}
    {V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hVext_loc : LocallyIntegrable ((U : Set (EuclideanSpace ℝ (Fin N))).indicator V) volume)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) (Φ : 𝓓(U, ℝ))
    (hΦ : ∀ y, (Φ : EuclideanSpace ℝ (Fin N) → ℝ) y = ρ.normed volume (x - y))
    (i j : Fin N) :
    fderiv ℝ (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        ((U : Set (EuclideanSpace ℝ (Fin N))).indicator V)) x (EuclideanSpace.single i 1) j =
      -∫ y in (U : Set (EuclideanSpace ℝ (Fin N))),
        fderiv ℝ (Φ : EuclideanSpace ℝ (Fin N) → ℝ) y (EuclideanSpace.single i 1) * V y j := by
  let L_V := (ContinuousLinearMap.lsmul ℝ ℝ :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
  let Vext := (U : Set (EuclideanSpace ℝ (Fin N))).indicator V
  let e_i := EuclideanSpace.single i (1 : ℝ)
  have hflip : (ρ.normed volume ⋆[L_V, volume] Vext) = Vext ⋆[L_V.flip, volume] ρ.normed volume :=
    (convolution_flip (f := ρ.normed volume) (g := Vext) (L := L_V) (μ := volume)).symm
  have hfd := (ρ.hasCompactSupport_normed (μ := volume)).fderiv_convolution_right_apply
    L_V.flip hVext_loc (ρ.contDiff_normed (n := (1 : ℕ∞))) x e_i
  rw [← hflip] at hfd
  have hint : Integrable (fun t ↦
      (L_V.flip (Vext t)) (fderiv ℝ (ρ.normed volume) (x - t) e_i)) volume := by
    let g' : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ fderiv ℝ (ρ.normed volume) z e_i
    have hg'_cont : Continuous g' :=
      ((ρ.contDiff_normed (n := (1 : ℕ∞))).continuous_fderiv one_ne_zero).clm_apply
        continuous_const
    have hg'_cpt : HasCompactSupport g' :=
      (ρ.hasCompactSupport_normed.fderiv ℝ).comp_left
        (g := fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦ L e_i) (by simp)
    exact (hg'_cpt.convolutionExists_right (L_V.flip : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ →L[ℝ]
      EuclideanSpace ℝ (Fin N)) hVext_loc hg'_cont x).integrable
  have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).integral_comp_comm hint
  dsimp only [Vext] at hcomp
  rw [hfd, convolution_def]
  change (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j) _ = _
  rw [← hcomp]
  have hder : ∀ y, fderiv ℝ (ρ.normed volume) (x - y) e_i =
      -fderiv ℝ (Φ : EuclideanSpace ℝ (Fin N) → ℝ) y e_i := fun y ↦ by
    have hg_inf : ContDiff ℝ ∞ (ρ.normed volume) :=
      contDiff_infty.2 fun m ↦ ρ.contDiff_normed (n := m)
    have hc := (hg_inf.differentiable (by simp) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
    have hfun : (ρ.normed volume ∘ HSub.hSub x) = (Φ : EuclideanSpace ℝ (Fin N) → ℝ) :=
      funext fun z ↦ (hΦ z).symm
    rw [hfun] at hc
    have hev := congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦ L e_i) hc.fderiv
    simp at hev
    linarith
  rw [← integral_neg, ← setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine setIntegral_congr_fun U.isOpen.measurableSet fun y hy ↦ ?_
    dsimp only [L_V, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [hder y]
    dsimp only [e_i]
    simp [hy, mul_comm]
  · intro y hy; simp [L_V, hy]

/-- **$W^{1,2}$ Localized Miranda--Talenti Identity via Mollification.**
For $x_0 \in \mathbb{R}^N$, $R > 0$, $V : \mathbb{R}^N \to \mathbb{R}^N$ with coordinate
components $w_j \in W^{1,2}(B_R(x_0))$, $f \in L^2(B_R(x_0))$ satisfying the weak divergence
equation $\int_{B_R(x_0)} \langle V, \nabla \varphi\rangle = \int_{B_R(x_0)} f\,\varphi$ for
all $\varphi \in C_c^\infty(B_R(x_0))$, and $\eta \in C_c^\infty(\mathbb{R}^N)$ with
$\mathrm{supp}(\eta) \subseteq B_R(x_0)$, writing $\partial_i V_j \coloneqq (\nabla w_j)_i$,
$\int_{B_R(x_0)} \eta^2 \sum_{i,j} \partial_i V_j\,\partial_j V_i\,dx
= \int_{B_R(x_0)} \eta^2 f^2\,dx
+ 2 \int_{B_R(x_0)} \eta \sum_{i,j} (\partial_j \eta\,V_j\,\partial_i V_i
- \partial_i \eta\,V_j\,\partial_j V_i)\,dx$. -/
theorem mirandaTalenti_cutoff_identity_w12 {N : ℕ} {x₀ : EuclideanSpace ℝ (Fin N)} {R : ℝ}
    (hR : 0 < R) {V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {w : Fin N → W1p volume ⟨ball x₀ R, isOpen_ball⟩ 2}
    (hw : ∀ j : Fin N, W1p.value (w j) =ᵐ[volume.restrict (ball x₀ R)] fun x ↦ V x j)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : MemLp f 2 (volume.restrict (ball x₀ R)))
    (hdiv : ∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
      ∫ x in ball x₀ R, ⟪V x, ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
        ∫ x in ball x₀ R, f x * φ x)
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη : ContDiff ℝ ∞ η)
    (hη_cpt : HasCompactSupport η) (hη_sub : tsupport η ⊆ ball x₀ R) :
    ∫ x in ball x₀ R, η x ^ 2 *
        ∑ i : Fin N, ∑ j : Fin N,
          W1p.gradient (w j) x i * W1p.gradient (w i) x j =
      (∫ x in ball x₀ R, η x ^ 2 * f x ^ 2) +
        2 * ∫ x in ball x₀ R, η x *
          ∑ i : Fin N, ∑ j : Fin N,
            (fderiv ℝ η x (EuclideanSpace.single j 1) * V x j * W1p.gradient (w i) x i -
              fderiv ℝ η x (EuclideanSpace.single i 1) * V x j * W1p.gradient (w i) x j) := by
  let B : Opens (EuclideanSpace ℝ (Fin N)) := ⟨ball x₀ R, isOpen_ball⟩
  by_cases hN : N = 0
  · subst hN
    have _ : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isBounded_ball.measure_lt_top⟩
    have hf_loc : LocallyIntegrableOn f (ball x₀ R) volume :=
      IntegrableOn.locallyIntegrableOn (hf.integrable one_le_two)
    have hkey : ∀ φ : EuclideanSpace ℝ (Fin 0) → ℝ,
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball x₀ R →
        ∫ x, φ x • f x = 0 := fun φ hφ hφc hφs ↦ by
      let Φ : 𝓓(B, ℝ) := ⟨φ, hφ, hφc, hφs⟩
      have hzero : ∀ x, ⟪V x, ∇ (Φ : EuclideanSpace ℝ (Fin 0) → ℝ) x⟫_ℝ = 0 := fun x ↦ by
        rw [Subsingleton.elim (V x) 0, inner_zero_left]
      have h0 : ∫ x in ball x₀ R, ⟪V x, ∇ (Φ : EuclideanSpace ℝ (Fin 0) → ℝ) x⟫_ℝ = 0 := by
        simp_rw [hzero]; simp
      have heq := (hdiv Φ).symm.trans h0
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at heq
      · refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans heq
        change φ x * f x = f x * Φ x
        rw [mul_comm]; rfl
      · intro x hx
        have hΦ0 : (Φ : EuclideanSpace ℝ (Fin 0) → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφs h)
        simp [hΦ0]
    have hf0 := isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf_loc hkey
    have hf_int0 : ∫ x in ball x₀ R, η x ^ 2 * f x ^ 2 = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_ball).2 hf0] with x hx
      rw [hx]; simp
    simp [hf_int0]
  have _ := hN
  let e : Fin N → EuclideanSpace ℝ (Fin N) := fun i ↦ EuclideanSpace.single i 1
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hη_cpt.exists_thickening_subset_open isOpen_ball hη_sub
  let ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := fun k ↦
    { rIn := δ / (4 * (k + 2 : ℝ))
      rOut := δ / (2 * (k + 2 : ℝ))
      rIn_pos := by positivity
      rIn_lt_rOut := div_lt_div_of_pos_left hδ_pos (by positivity) (by linarith) }
  have hρ_tendsto : Tendsto (fun k ↦ (ρ k).rOut) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
    simpa [ρ, div_eq_mul_inv, mul_comm, mul_assoc] using hinv.const_mul (δ / 2)
  have hρ_lt : ∀ k : ℕ, (ρ k).rOut < δ := fun k ↦ by
    dsimp only [ρ]
    have h1 : (1 : ℝ) < 2 * (k + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  have hV_coord_mem : ∀ j : Fin N, MemLp (fun x ↦ V x j) 2 (volume.restrict (ball x₀ R)) :=
    fun j ↦ (Lp.memLp (W1p.value (w j))).ae_eq (hw j)
  have hV_mem : MemLp V 2 (volume.restrict (ball x₀ R)) := by
    have hsum : V = fun x ↦ ∑ j : Fin N, V x j • e j := funext fun x ↦ by
      have hr := ((EuclideanSpace.basisFun (Fin N) ℝ).sum_repr (V x)).symm
      simpa [e, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using hr
    rw [hsum]
    exact memLp_finset_sum_real Finset.univ fun j _ ↦
      ((1 : ℝ →L[ℝ] ℝ).smulRight (e j)).comp_memLp' (hV_coord_mem j)
  have hdw_mem : ∀ j i : Fin N,
      MemLp (fun x ↦ W1p.gradient (w j) x i) 2 (volume.restrict (ball x₀ R)) := fun j i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i).comp_memLp' (Lp.memLp (W1p.gradient (w j)))
  let Vext : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := (ball x₀ R).indicator V
  let fext : EuclideanSpace ℝ (Fin N) → ℝ := (ball x₀ R).indicator f
  let Vjext : Fin N → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun j ↦ (ball x₀ R).indicator (fun x ↦ V x j)
  let dwext : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun j i ↦ (ball x₀ R).indicator (fun x ↦ W1p.gradient (w j) x i)
  have hVext_mem : MemLp Vext 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hV_mem
  have hfext_mem : MemLp fext 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hf
  have hVjext_mem : ∀ j, MemLp (Vjext j) 2 volume := fun j ↦
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr (hV_coord_mem j)
  have hdwext_mem : ∀ j i, MemLp (dwext j i) 2 volume := fun j i ↦
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr (hdw_mem j i)
  have hVext_loc : LocallyIntegrable Vext volume := hVext_mem.locallyIntegrable one_le_two
  let L_V := (ContinuousLinearMap.lsmul ℝ ℝ :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
  let L_S := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
  let Vk : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun k ↦
    (ρ k).normed volume ⋆[L_V, volume] Vext
  let fk : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun k ↦
    (ρ k).normed volume ⋆[L_S, volume] fext
  let Vjk : ℕ → Fin N → EuclideanSpace ℝ (Fin N) → ℝ := fun k j ↦
    (ρ k).normed volume ⋆[L_S, volume] Vjext j
  let dwk : ℕ → Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ := fun k j i ↦
    (ρ k).normed volume ⋆[L_S, volume] dwext j i
  have hVk_cd : ∀ k, ContDiff ℝ ∞ (Vk k) := fun k ↦
    (ρ k).hasCompactSupport_normed.contDiff_convolution_left L_V
      (contDiff_infty.2 fun m ↦ (ρ k).contDiff_normed (n := m)) hVext_loc
  have hVk_coord : ∀ k x j, Vk k x j = Vjk k j x := fun k x j ↦ by
    dsimp only [Vk, Vjk, convolution_def]
    have hint : Integrable (fun t ↦ L_V ((ρ k).normed volume t) (Vext (x - t))) volume :=
      ((ρ k).hasCompactSupport_normed.convolutionExists_left L_V
        ((ρ k).contDiff_normed (n := 0)).continuous hVext_loc x).integrable
    have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).integral_comp_comm hint
    refine hcomp.symm.trans (integral_congr_ae (.of_forall fun t ↦ ?_))
    change ((ρ k).normed volume t • Vext (x - t)) j = (ρ k).normed volume t * Vjext j (x - t)
    by_cases hx : x - t ∈ ball x₀ R <;> simp [Vext, Vjext, hx]
  have hVk_tsupp : ∀ k {x : EuclideanSpace ℝ (Fin N)}, x ∈ tsupport η →
      ∃ Φ : 𝓓(B, ℝ),
        (∀ y, (Φ : EuclideanSpace ℝ (Fin N) → ℝ) y = (ρ k).normed volume (x - y)) := by
    intro k x hx
    let φ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (ρ k).normed volume (x - y)
    have hφ_cd : ContDiff ℝ ∞ φ :=
      (contDiff_infty.2 fun m ↦ (ρ k).contDiff_normed (n := m)).comp
        (contDiff_const.sub contDiff_id)
    have hφ_cpt : HasCompactSupport φ :=
      (ρ k).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)
    have hφ_sub : tsupport φ ⊆ ball x₀ R := by
      have hsub1 : Function.support φ ⊆ closedBall x (ρ k).rOut := fun y hy ↦ by
        have hmem : x - y ∈ tsupport ((ρ k).normed volume) := subset_closure hy
        rw [(ρ k).tsupport_normed_eq, mem_closedBall, dist_zero_right, norm_sub_rev] at hmem
        exact mem_closedBall.mpr (by simpa [dist_eq_norm] using hmem)
      exact (closure_minimal hsub1 isClosed_closedBall).trans fun y hy ↦
        hδ_sub (Metric.mem_thickening_iff.mpr ⟨x, hx, (mem_closedBall.mp hy).trans_lt (hρ_lt k)⟩)
    exact ⟨⟨φ, hφ_cd, hφ_cpt, hφ_sub⟩, fun _ ↦ rfl⟩
  have hfderiv_memLp : ∀ (Φ : 𝓓(B, ℝ)) (i : Fin N),
      MemLp (fun y ↦ fderiv ℝ (Φ : EuclideanSpace ℝ (Fin N) → ℝ) y (e i)) 2
        (volume.restrict (ball x₀ R)) := fun Φ i ↦
    MemLp.ae_eq (Filter.Eventually.of_forall fun y ↦ by
      change ((TestFunction.lineDerivCLM ℝ (e i)) Φ) y =
        fderiv ℝ (Φ : EuclideanSpace ℝ (Fin N) → ℝ) y (e i)
      rw [TestFunction.lineDerivCLM_apply_of_le le_top]
      exact ((Φ.contDiff.differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv)
      (memLp_testFunction (mu := volume) 2 (TestFunction.lineDerivCLM ℝ (e i) Φ))
  have hconv_pair : ∀ k {x : EuclideanSpace ℝ (Fin N)} (Φ : 𝓓(B, ℝ)),
      (∀ y, (Φ : EuclideanSpace ℝ (Fin N) → ℝ) y = (ρ k).normed volume (x - y)) →
      ∀ {g : EuclideanSpace ℝ (Fin N) → ℝ},
      ((ρ k).normed volume ⋆[L_S, volume] (ball x₀ R).indicator g) x =
        ∫ y in ball x₀ R, (Φ : EuclideanSpace ℝ (Fin N) → ℝ) y * g y := fun k x Φ hΦ g ↦ by
    have hfl := (convolution_flip (f := (ρ k).normed volume)
      (g := (ball x₀ R).indicator g) (L := L_S) (μ := volume)).symm
    rw [hfl, convolution_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
      dsimp only [L_S, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← hΦ y]; simp [hy, mul_comm]
    · intro y hy; simp [hy]
  have hVk_deriv_eq : ∀ k {x : EuclideanSpace ℝ (Fin N)}, x ∈ tsupport η →
      ∀ i j : Fin N, fderiv ℝ (Vk k) x (e i) j = dwk k j i x := by
    intro k x hx i j
    obtain ⟨Φ, hΦ⟩ := hVk_tsupp k hx
    have hfd_eq := fderiv_convolution_indicator_coord (U := B) hVext_loc (ρ k) x Φ hΦ i j
    have hΦ_diff : ∀ y, DifferentiableAt ℝ (Φ : EuclideanSpace ℝ (Fin N) → ℝ) y :=
      fun y ↦ (Φ.contDiff.differentiable (by simp)).differentiableAt
    have hweak := (mem_w1pSubmodule_iff ((w j : W1p volume B 2) :
      Sobolev1JetLp volume B 2)).1 (w j).2 Φ (e i)
    rw [← W1p.value_coe] at hweak
    have hweak' : ∫ y in ball x₀ R,
        fderiv ℝ (Φ : EuclideanSpace ℝ (Fin N) → ℝ) y (e i) * V y j +
          (Φ : EuclideanSpace ℝ (Fin N) → ℝ) y * W1p.gradient (w j) y i = 0 := by
      refine (integral_congr_ae ?_).trans hweak
      filter_upwards [hw j] with y hwy
      rw [(hΦ_diff y).lineDeriv_eq_fderiv, hwy, Sobolev1JetLp.candidateWeakFDeriv_apply,
        ← W1p.gradient_coe]
      congr 2; rw [real_inner_comm, EuclideanSpace.inner_single_right]; simp
    have hint1 : Integrable (fun y ↦ fderiv ℝ (Φ : EuclideanSpace ℝ (Fin N) → ℝ) y (e i) * V y j)
        (volume.restrict (ball x₀ R)) := (hfderiv_memLp Φ i).integrable_mul (hV_coord_mem j)
    have hint2 : Integrable (fun y ↦ (Φ : EuclideanSpace ℝ (Fin N) → ℝ) y * W1p.gradient (w j) y i)
        (volume.restrict (ball x₀ R)) :=
      (memLp_testFunction (mu := volume) 2 Φ).integrable_mul (hdw_mem j i)
    rw [integral_add hint1 hint2] at hweak'
    have hrhs_eq : dwk k j i x = ∫ y in ball x₀ R,
        (Φ : EuclideanSpace ℝ (Fin N) → ℝ) y * W1p.gradient (w j) y i :=
      hconv_pair k Φ hΦ
    dsimp only [Vk, Vext, e] at hweak' hrhs_eq ⊢
    rw [show (B : Set (EuclideanSpace ℝ (Fin N))) = ball x₀ R from rfl] at hfd_eq
    rw [hfd_eq, hrhs_eq]; linarith
  have hVk_div_eq : ∀ k {x : EuclideanSpace ℝ (Fin N)}, x ∈ tsupport η →
      ∑ i : Fin N, fderiv ℝ (Vk k) x (e i) i = -fk k x := by
    intro k x hx
    obtain ⟨Φ, hΦ⟩ := hVk_tsupp k hx
    have hΦ_diff : ∀ y, DifferentiableAt ℝ (Φ : EuclideanSpace ℝ (Fin N) → ℝ) y :=
      fun y ↦ (Φ.contDiff.differentiable (by simp)).differentiableAt
    have hterm : ∀ i : Fin N, fderiv ℝ (Vk k) x (e i) i =
        -∫ y in ball x₀ R, V y i * fderiv ℝ (Φ : EuclideanSpace ℝ (Fin N) → ℝ) y (e i) :=
      fun i ↦ by
        dsimp only [Vk, Vext, e]
        rw [show ball x₀ R = (B : Set (EuclideanSpace ℝ (Fin N))) from rfl,
          fderiv_convolution_indicator_coord (U := B) hVext_loc (ρ k) x Φ hΦ i i]
        congr 1; exact setIntegral_congr_fun measurableSet_ball fun y _ ↦ mul_comm _ _
    have hint_V : ∀ i : Fin N, Integrable
        (fun y ↦ V y i * fderiv ℝ (Φ : EuclideanSpace ℝ (Fin N) → ℝ) y (e i))
        (volume.restrict (ball x₀ R)) := fun i ↦
      (hV_coord_mem i).integrable_mul (hfderiv_memLp Φ i)
    have hinner : ∀ y, ∑ i : Fin N, V y i * fderiv ℝ (Φ : EuclideanSpace ℝ (Fin N) → ℝ) y (e i) =
        ⟪V y, ∇ (Φ : EuclideanSpace ℝ (Fin N) → ℝ) y⟫_ℝ := fun y ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(hΦ_diff y).hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply,
        EuclideanSpace.inner_single_right]
      simp [mul_comm]
    have hfk_eq : fk k x = ∫ y in ball x₀ R, f y * (Φ : EuclideanSpace ℝ (Fin N) → ℝ) y := by
      rw [show fk k x = _ from hconv_pair k Φ hΦ]
      exact setIntegral_congr_fun measurableSet_ball fun y _ ↦ mul_comm _ _
    simp_rw [hterm, Finset.sum_neg_distrib,
      ← integral_finset_sum_real Finset.univ fun i _ ↦ hint_V i, hinner]
    rw [hdiv Φ, hfk_eq]
  have hVk_id : ∀ k : ℕ,
      ∫ x in ball x₀ R, η x ^ 2 *
          ∑ i : Fin N, ∑ j : Fin N, dwk k j i x * dwk k i j x =
        (∫ x in ball x₀ R, η x ^ 2 * fk k x ^ 2) +
          2 * ∫ x in ball x₀ R, η x *
            ∑ i : Fin N, ∑ j : Fin N,
              (fderiv ℝ η x (e j) * Vjk k j x * dwk k i i x -
                fderiv ℝ η x (e i) * Vjk k j x * dwk k i j x) := fun k ↦ by
    have hsm := mirandaTalenti_cutoff_identity_contDiff hR
      ((hVk_cd k).of_le (by norm_num)).contDiffOn hη hη_cpt hη_sub
    have h1 :
        ∫ x in ball x₀ R, η x ^ 2 *
            ∑ i : Fin N, ∑ j : Fin N, fderiv ℝ (Vk k) x (e i) j * fderiv ℝ (Vk k) x (e j) i =
          ∫ x in ball x₀ R, η x ^ 2 * ∑ i : Fin N, ∑ j : Fin N, dwk k j i x * dwk k i j x :=
      setIntegral_congr_fun measurableSet_ball fun x _ ↦ by
        by_cases hx : x ∈ tsupport η
        · congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [hVk_deriv_eq k hx i j, hVk_deriv_eq k hx j i]
        · simp [image_eq_zero_of_notMem_tsupport hx]
    have h2 : ∫ x in ball x₀ R, η x ^ 2 * (∑ i : Fin N, fderiv ℝ (Vk k) x (e i) i) ^ 2 =
        ∫ x in ball x₀ R, η x ^ 2 * fk k x ^ 2 :=
      setIntegral_congr_fun measurableSet_ball fun x _ ↦ by
        by_cases hx : x ∈ tsupport η
        · rw [hVk_div_eq k hx, neg_sq]
        · simp [image_eq_zero_of_notMem_tsupport hx]
    have h3 :
        ∫ x in ball x₀ R, η x * ∑ i : Fin N, ∑ j : Fin N,
            (fderiv ℝ η x (e j) * Vk k x j * fderiv ℝ (Vk k) x (e i) i -
              fderiv ℝ η x (e i) * Vk k x j * fderiv ℝ (Vk k) x (e j) i) =
          ∫ x in ball x₀ R, η x * ∑ i : Fin N, ∑ j : Fin N,
            (fderiv ℝ η x (e j) * Vjk k j x * dwk k i i x -
              fderiv ℝ η x (e i) * Vjk k j x * dwk k i j x) :=
      setIntegral_congr_fun measurableSet_ball fun x _ ↦ by
        by_cases hx : x ∈ tsupport η
        · congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [hVk_coord k x j, hVk_deriv_eq k hx i i, hVk_deriv_eq k hx j i]
        · simp [image_eq_zero_of_notMem_tsupport hx]
    dsimp only [e] at hsm; rw [← h1, ← h2, ← h3]; exact hsm
  have hconv_mem : ∀ {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : MemLp g 2 volume) (k : ℕ),
      MemLp ((ρ k).normed volume ⋆[L_S, volume] g) 2 (volume.restrict (ball x₀ R)) := fun {g} hg k ↦
    (MemLp.ae_eq (TauCeti.normedBumpLp_ae_eq_convolution (by norm_num) (ρ k) hg)
      (Lp.memLp (TauCeti.normedBumpLp (F := ℝ) (p := 2) (by norm_num) (ρ k) volume
        (hg.toLp g)))).mono_measure Measure.restrict_le_self
  have hconv_lim : ∀ {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : MemLp g 2 volume)
      {g₀ : EuclideanSpace ℝ (Fin N) → ℝ}, g = (ball x₀ R).indicator g₀ →
      Tendsto (fun k ↦ eLpNorm (((ρ k).normed volume ⋆[L_S, volume] g) - g₀) 2
        (volume.restrict (ball x₀ R))) atTop (𝓝 0) := fun {g} hg {g₀} hgg₀ ↦ by
    have h0 := TauCeti.tendsto_eLpNorm_normed_convolution_sub (p := 2) (by norm_num) hρ_tendsto hg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
      fun k ↦ ?_
    have heq : eLpNorm (((ρ k).normed volume ⋆[L_S, volume] g) - g₀) 2
          (volume.restrict (ball x₀ R)) =
        eLpNorm (((ρ k).normed volume ⋆[L_S, volume] g) - g) 2 (volume.restrict (ball x₀ R)) :=
      eLpNorm_congr_ae ((ae_restrict_iff' measurableSet_ball).2 (.of_forall fun x hx ↦ by
        simp [hgg₀, hx]))
    rw [heq]; exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hVjk_lim : ∀ j, Tendsto (fun k ↦
      eLpNorm (Vjk k j - fun x ↦ V x j) 2 (volume.restrict (ball x₀ R))) atTop (𝓝 0) :=
    fun j ↦ hconv_lim (hVjext_mem j) rfl
  have hdwk_lim : ∀ j i, Tendsto (fun k ↦
      eLpNorm (dwk k j i - fun x ↦ W1p.gradient (w j) x i) 2 (volume.restrict (ball x₀ R)))
      atTop (𝓝 0) := fun j i ↦ hconv_lim (hdwext_mem j i) rfl
  have hfk_lim : Tendsto (fun k ↦ eLpNorm (fk k - f) 2 (volume.restrict (ball x₀ R))) atTop (𝓝 0) :=
    hconv_lim hfext_mem rfl
  obtain ⟨Mη, hMη⟩ := hη.continuous.bounded_above_of_compact_support hη_cpt
  let Cη : ℝ := max Mη 0
  have hCη_nn : 0 ≤ Cη := le_max_right _ _
  have hη_bd : ∀ x, |η x| ≤ Cη := fun x ↦ by
    have h : |η x| ≤ Mη := by simpa [Real.norm_eq_abs] using hMη x
    exact h.trans (le_max_left _ _)
  have hη_sq_bd : ∀ x, |η x ^ 2| ≤ Cη ^ 2 := fun x ↦ by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hη_bd x) 2
  have hη_sq_meas : AEStronglyMeasurable (fun x ↦ η x ^ 2) (volume.restrict (ball x₀ R)) :=
    (hη.continuous.pow 2).aestronglyMeasurable
  obtain ⟨Mdη, hMdη⟩ := ((hη.continuous_fderiv (by simp)).norm).bounded_above_of_compact_support
    (hη_cpt.fderiv ℝ).norm
  let Cdη : ℝ := max Mdη 0
  have hCdη_nn : 0 ≤ Cdη := le_max_right _ _
  have hηdη_bd : ∀ i x, |η x * fderiv ℝ η x (e i)| ≤ Cη * Cdη := fun i x ↦ by
    rw [abs_mul]
    have h1 : |fderiv ℝ η x (e i)| ≤ Cdη := by
      rw [← Real.norm_eq_abs]
      have he_norm : ‖e i‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        rw [EuclideanSpace.norm_sq_eq]; simp [e, EuclideanSpace.single]
      have hle := (fderiv ℝ η x).le_opNorm (e i); rw [he_norm, mul_one] at hle
      exact hle.trans ((by simpa using hMdη x : ‖fderiv ℝ η x‖ ≤ Mdη).trans (le_max_left _ _))
    exact mul_le_mul (hη_bd x) h1 (abs_nonneg _) hCη_nn
  have hηdη_meas : ∀ i, AEStronglyMeasurable (fun x ↦ η x * fderiv ℝ η x (e i))
      (volume.restrict (ball x₀ R)) := fun i ↦
    (hη.continuous.mul (((hη.continuous_fderiv (by simp)).clm_apply
      continuous_const))).aestronglyMeasurable
  have hsum_split : ∀ {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
      {g : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ},
      (∀ i j, Integrable (fun x ↦ ψ x * g i j x) (volume.restrict (ball x₀ R))) →
      ∫ x in ball x₀ R, ψ x * ∑ i : Fin N, ∑ j : Fin N, g i j x =
        ∑ i : Fin N, ∑ j : Fin N, ∫ x in ball x₀ R, ψ x * g i j x := fun hg ↦ by
    simp_rw [Finset.mul_sum]
    rw [integral_finset_sum_real Finset.univ fun i _ ↦
      integrable_finset_sum_real Finset.univ fun j _ ↦ hg i j]
    exact Finset.sum_congr rfl fun i _ ↦ integral_finset_sum_real Finset.univ fun j _ ↦ hg i j
  have hL_lim : Tendsto (fun k ↦ ∫ x in ball x₀ R, η x ^ 2 *
        ∑ i : Fin N, ∑ j : Fin N, dwk k j i x * dwk k i j x) atTop
      (𝓝 (∫ x in ball x₀ R, η x ^ 2 *
        ∑ i : Fin N, ∑ j : Fin N, W1p.gradient (w j) x i * W1p.gradient (w i) x j)) := by
    have hL_term : ∀ i j : Fin N, Tendsto (fun k ↦
        ∫ x in ball x₀ R, η x ^ 2 * (dwk k j i x * dwk k i j x)) atTop
        (𝓝 (∫ x in ball x₀ R, η x ^ 2 * (W1p.gradient (w j) x i * W1p.gradient (w i) x j))) :=
      fun i j ↦ tendsto_setIntegral_weight_mul_of_tendsto_eLpNorm hη_sq_meas (sq_nonneg Cη)
        hη_sq_bd (fun k ↦ hconv_mem (hdwext_mem j i) k) (fun k ↦ hconv_mem (hdwext_mem i j) k)
        (hdw_mem j i) (hdw_mem i j) (hdwk_lim j i) (hdwk_lim i j)
    have hsum_k : ∀ k, ∫ x in ball x₀ R, η x ^ 2 *
          ∑ i : Fin N, ∑ j : Fin N, dwk k j i x * dwk k i j x =
        ∑ i : Fin N, ∑ j : Fin N, ∫ x in ball x₀ R, η x ^ 2 * (dwk k j i x * dwk k i j x) :=
      fun k ↦ hsum_split fun i j ↦ ((memLp_bdd_mul_real hη_sq_meas hη_sq_bd
        (hconv_mem (hdwext_mem j i) k)).integrable_mul
        (hconv_mem (hdwext_mem i j) k)).congr (.of_forall fun x ↦ by
        dsimp only [Pi.mul_apply]; ring)
    have hsum_lim : ∫ x in ball x₀ R, η x ^ 2 *
          ∑ i : Fin N, ∑ j : Fin N, W1p.gradient (w j) x i * W1p.gradient (w i) x j =
        ∑ i : Fin N, ∑ j : Fin N,
          ∫ x in ball x₀ R, η x ^ 2 * (W1p.gradient (w j) x i * W1p.gradient (w i) x j) :=
      hsum_split fun i j ↦ ((memLp_bdd_mul_real hη_sq_meas hη_sq_bd (hdw_mem j i)).integrable_mul
        (hdw_mem i j)).congr (.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring)
    simp_rw [hsum_k, hsum_lim]
    exact tendsto_finset_sum_real Finset.univ fun i _ ↦
      tendsto_finset_sum_real Finset.univ fun j _ ↦ hL_term i j
  have hR1_lim : Tendsto (fun k ↦ ∫ x in ball x₀ R, η x ^ 2 * fk k x ^ 2) atTop
      (𝓝 (∫ x in ball x₀ R, η x ^ 2 * f x ^ 2)) := by
    have heq1 : ∀ k, (fun x ↦ η x ^ 2 * fk k x ^ 2) = fun x ↦ η x ^ 2 * (fk k x * fk k x) :=
      fun k ↦ funext fun x ↦ by rw [sq (fk k x)]
    have heq2 : (fun x ↦ η x ^ 2 * f x ^ 2) = fun x ↦ η x ^ 2 * (f x * f x) :=
      funext fun x ↦ by rw [sq (f x)]
    simp_rw [heq1, heq2]
    exact tendsto_setIntegral_weight_mul_of_tendsto_eLpNorm hη_sq_meas (sq_nonneg Cη) hη_sq_bd
      (hconv_mem hfext_mem) (hconv_mem hfext_mem) hf hf hfk_lim hfk_lim
  have hR2_lim : Tendsto (fun k ↦ ∫ x in ball x₀ R, η x *
        ∑ i : Fin N, ∑ j : Fin N,
          (fderiv ℝ η x (e j) * Vjk k j x * dwk k i i x -
            fderiv ℝ η x (e i) * Vjk k j x * dwk k i j x)) atTop
      (𝓝 (∫ x in ball x₀ R, η x *
        ∑ i : Fin N, ∑ j : Fin N,
          (fderiv ℝ η x (e j) * V x j * W1p.gradient (w i) x i -
            fderiv ℝ η x (e i) * V x j * W1p.gradient (w i) x j))) := by
    have hsplit_err : ∀ (V' : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
        (D' : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ),
        (∀ j, MemLp (V' j) 2 (volume.restrict (ball x₀ R))) →
        (∀ i j, MemLp (D' i j) 2 (volume.restrict (ball x₀ R))) →
        ∫ x in ball x₀ R, η x * ∑ i : Fin N, ∑ j : Fin N,
            (fderiv ℝ η x (e j) * V' j x * D' i i x -
              fderiv ℝ η x (e i) * V' j x * D' i j x) =
          ∑ i : Fin N, ∑ j : Fin N,
            ((∫ x in ball x₀ R, (η x * fderiv ℝ η x (e j)) * (V' j x * D' i i x)) -
              (∫ x in ball x₀ R, (η x * fderiv ℝ η x (e i)) * (V' j x * D' i j x))) :=
      fun V' D' hV' hD' ↦ by
        have hint : ∀ k i j m, Integrable
            (fun x ↦ (η x * fderiv ℝ η x (e k)) * (V' j x * D' i m x))
            (volume.restrict (ball x₀ R)) := fun k i j m ↦
          ((memLp_bdd_mul_real (hηdη_meas k) (hηdη_bd k) (hV' j)).integrable_mul
            (hD' i m)).congr (.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring)
        rw [hsum_split fun i j ↦ ((hint j i j i).sub (hint i i j j)).congr
          (.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring)]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← integral_sub (hint j i j i) (hint i i j j)]
        exact integral_congr_ae (.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring)
    have hsum_k := fun k ↦ hsplit_err (Vjk k) (dwk k)
      (fun j ↦ hconv_mem (hVjext_mem j) k) (fun i j ↦ hconv_mem (hdwext_mem i j) k)
    have hsum_0 := hsplit_err (fun j x ↦ V x j) (fun i j x ↦ W1p.gradient (w i) x j)
      hV_coord_mem hdw_mem
    simp_rw [hsum_k, hsum_0]
    refine tendsto_finset_sum_real Finset.univ fun i _ ↦
      tendsto_finset_sum_real Finset.univ fun j _ ↦ ?_
    refine (tendsto_setIntegral_weight_mul_of_tendsto_eLpNorm (hηdη_meas j)
      (mul_nonneg hCη_nn hCdη_nn) (hηdη_bd j) (fun k ↦ hconv_mem (hVjext_mem j) k)
      (fun k ↦ hconv_mem (hdwext_mem i i) k) (hV_coord_mem j) (hdw_mem i i)
      (hVjk_lim j) (hdwk_lim i i)).sub
      (tendsto_setIntegral_weight_mul_of_tendsto_eLpNorm (hηdη_meas i)
      (mul_nonneg hCη_nn hCdη_nn) (hηdη_bd i) (fun k ↦ hconv_mem (hVjext_mem j) k)
      (fun k ↦ hconv_mem (hdwext_mem i j) k) (hV_coord_mem j) (hdw_mem i j)
      (hVjk_lim j) (hdwk_lim i j))
  have hR_lim : Tendsto (fun k ↦ (∫ x in ball x₀ R, η x ^ 2 * fk k x ^ 2) +
        2 * ∫ x in ball x₀ R, η x * ∑ i : Fin N, ∑ j : Fin N,
          (fderiv ℝ η x (e j) * Vjk k j x * dwk k i i x -
            fderiv ℝ η x (e i) * Vjk k j x * dwk k i j x)) atTop
      (𝓝 ((∫ x in ball x₀ R, η x ^ 2 * f x ^ 2) +
        2 * ∫ x in ball x₀ R, η x * ∑ i : Fin N, ∑ j : Fin N,
          (fderiv ℝ η x (e j) * V x j * W1p.gradient (w i) x i -
            fderiv ℝ η x (e i) * V x j * W1p.gradient (w i) x j))) :=
    hR1_lim.add (hR2_lim.const_mul 2)
  exact tendsto_nhds_unique (hL_lim.congr fun k ↦ hVk_id k) hR_lim

end W12Identity

/-! ### 3. Pointwise Frobenius-to-Trace Inequality for Radial Elliptic Jacobians -/

section FrobeniusToTrace

/-- **Pointwise Frobenius-to-Trace Inequality for Radial Elliptic Jacobians.**
For $p \ge 2$, $\xi \in \mathbb{R}^N$, $a \ge 0$, $0 \le b\,\lvert\xi\rvert^2 \le (p - 2)\,a$,
and any symmetric matrix $H \in \mathbb{R}^{N \times N}$, the product $M H$ with
$M_{ij} \coloneqq a\delta_{ij} + b\xi_i\xi_j$ satisfies
$\sum_{i,j} (MH)_{ij}^2 \le (p - 1) \sum_{i,j} (MH)_{ij}(MH)_{ji}$. -/
theorem symmetric_radialDiffMatrix_frobenius_le {N : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {ξ : EuclideanSpace ℝ (Fin N)} {a b : ℝ} (ha : 0 ≤ a) (hb0 : 0 ≤ b * ‖ξ‖ ^ 2)
    (hb_le : b * ‖ξ‖ ^ 2 ≤ (p - 2) * a) {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.IsSymm) :
    let M : Matrix (Fin N) (Fin N) ℝ :=
      Matrix.of fun i j ↦ a * (if i = j then 1 else 0) + b * ξ i * ξ j
    ∑ i : Fin N, ∑ j : Fin N, (M * H) i j ^ 2 ≤
      (p - 1) * ∑ i : Fin N, ∑ j : Fin N, (M * H) i j * (M * H) j i := by
  intro M
  let w : Fin N → ℝ := fun j ↦ ∑ i : Fin N, H i j * ξ i
  have hMH : ∀ i j : Fin N, (M * H) i j = a * H i j + b * ξ i * w j := fun i j ↦ by
    rw [Matrix.mul_apply]
    simp only [M, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · dsimp only [w]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hMH_symm : ∀ i j : Fin N, (M * H) j i = a * H i j + b * ξ j * w i := fun i j ↦ by
    rw [hMH j i, hH.apply j i]
  let SH : ℝ := ∑ i : Fin N, ∑ j : Fin N, H i j ^ 2
  let Sw : ℝ := ∑ j : Fin N, w j ^ 2
  let Sξw : ℝ := ∑ i : Fin N, ξ i * w i
  have hSH_nn : 0 ≤ SH := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSw_nn : 0 ≤ Sw := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hξ_sq : ∑ i : Fin N, ξ i ^ 2 = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hcross_w : ∑ i : Fin N, ∑ j : Fin N, ξ i * (H i j * w j) = Sw := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (∑ i : Fin N, ξ i * (H i j * w j)) = (∑ i : Fin N, H i j * ξ i) * w j by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring, ← sq]
  have hLHS : ∑ i : Fin N, ∑ j : Fin N, (M * H) i j ^ 2 =
      a ^ 2 * SH + 2 * a * b * Sw + b ^ 2 * ‖ξ‖ ^ 2 * Sw := by
    simp_rw [show ∀ i j : Fin N, (M * H) i j ^ 2 =
        a ^ 2 * H i j ^ 2 + 2 * a * b * (ξ i * (H i j * w j)) +
          b ^ 2 * (ξ i ^ 2 * w j ^ 2) from fun i j ↦ by rw [hMH i j]; ring,
      Finset.sum_add_distrib]
    have ha2 : ∑ i : Fin N, ∑ j : Fin N, a ^ 2 * H i j ^ 2 = a ^ 2 * SH := by
      dsimp only [SH]; simp_rw [← Finset.mul_sum]
    have hcross : ∑ i : Fin N, ∑ j : Fin N, 2 * a * b * (ξ i * (H i j * w j)) = 2 * a * b * Sw := by
      rw [← hcross_w]; simp_rw [Finset.mul_sum]
    have hbb : ∑ i : Fin N, ∑ j : Fin N, b ^ 2 * (ξ i ^ 2 * w j ^ 2) = b ^ 2 * ‖ξ‖ ^ 2 * Sw := by
      simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, hξ_sq]; dsimp only [Sw]; ring
    rw [ha2, hcross, hbb]
  have hRHS : ∑ i : Fin N, ∑ j : Fin N, (M * H) i j * (M * H) j i =
      a ^ 2 * SH + 2 * a * b * Sw + b ^ 2 * Sξw ^ 2 := by
    simp_rw [show ∀ i j : Fin N, (M * H) i j * (M * H) j i =
        a ^ 2 * H i j ^ 2 + a * b * (ξ j * (H i j * w i)) +
          a * b * (ξ i * (H i j * w j)) + b ^ 2 * ((ξ i * w i) * (ξ j * w j)) from
        fun i j ↦ by rw [hMH i j, hMH_symm i j]; ring, Finset.sum_add_distrib]
    have ha2 : ∑ i : Fin N, ∑ j : Fin N, a ^ 2 * H i j ^ 2 = a ^ 2 * SH := by
      dsimp only [SH]; simp_rw [← Finset.mul_sum]
    have hcross1 : ∑ i : Fin N, ∑ j : Fin N, a * b * (ξ j * (H i j * w i)) = a * b * Sw := by
      simp_rw [← Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show (∑ j : Fin N, ξ j * (H i j * w i)) = (∑ j : Fin N, H j i * ξ j) * w i by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hH.apply j i]; ring, ← sq]
    have hcross2 : ∑ i : Fin N, ∑ j : Fin N, a * b * (ξ i * (H i j * w j)) = a * b * Sw := by
      rw [← hcross_w]; simp_rw [Finset.mul_sum]
    have hbb : ∑ i : Fin N, ∑ j : Fin N, b ^ 2 * ((ξ i * w i) * (ξ j * w j)) = b ^ 2 * Sξw ^ 2 := by
      simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, ← sq]
    rw [ha2, hcross1, hcross2, hbb]; ring
  rw [hLHS, hRHS]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have hw0 : Sw = 0 := Finset.sum_eq_zero fun j _ ↦ by simp [w]
    have hξw0 : Sξw = 0 := Finset.sum_eq_zero fun i _ ↦ by simp
    rw [norm_zero, zero_pow two_ne_zero, mul_zero, hw0, hξw0]
    nlinarith [mul_nonneg (sq_nonneg a) hSH_nn]
  · have hξ_pos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
    have hcs_w : Sw ≤ SH * ‖ξ‖ ^ 2 := by
      have hcol : ∀ j : Fin N, w j ^ 2 ≤ (∑ i : Fin N, H i j ^ 2) * ‖ξ‖ ^ 2 := fun j ↦ by
        rw [← hξ_sq]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ H i j) ξ
      calc Sw = ∑ j : Fin N, w j ^ 2 := rfl
        _ ≤ ∑ j : Fin N, (∑ i : Fin N, H i j ^ 2) * ‖ξ‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hcol j
        _ = (∑ j : Fin N, ∑ i : Fin N, H i j ^ 2) * ‖ξ‖ ^ 2 := (Finset.sum_mul _ _ _).symm
        _ = SH * ‖ξ‖ ^ 2 := by rw [Finset.sum_comm]
    have h_ab : 0 ≤ (p - 2) * a * (a + b * ‖ξ‖ ^ 2) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hp) ha) (add_nonneg ha hb0)
    have h_bb : 0 ≤ b * ‖ξ‖ ^ 2 * ((p - 2) * a - b * ‖ξ‖ ^ 2) :=
      mul_nonneg hb0 (sub_nonneg.mpr hb_le)
    have h_cs_term : (p - 2) * a ^ 2 * Sw ≤ (p - 2) * a ^ 2 * (SH * ‖ξ‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hcs_w (mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg a))
    have h_nonneg : 0 ≤ ‖ξ‖ ^ 2 *
        ((p - 1) * (a ^ 2 * SH + 2 * a * b * Sw + b ^ 2 * Sξw ^ 2) -
          (a ^ 2 * SH + 2 * a * b * Sw + b ^ 2 * ‖ξ‖ ^ 2 * Sw)) := by
      have hid :
          ‖ξ‖ ^ 2 * ((p - 1) * (a ^ 2 * SH + 2 * a * b * Sw + b ^ 2 * Sξw ^ 2) -
            (a ^ 2 * SH + 2 * a * b * Sw + b ^ 2 * ‖ξ‖ ^ 2 * Sw)) =
          (p - 2) * a ^ 2 * (SH * ‖ξ‖ ^ 2) +
            (2 * (p - 2) * a * (b * ‖ξ‖ ^ 2) - (b * ‖ξ‖ ^ 2) ^ 2) * Sw +
            (p - 1) * (b * ‖ξ‖ ^ 2) * b * Sξw ^ 2 := by ring
      have hterm1 :
          ((p - 2) * a * (a + b * ‖ξ‖ ^ 2) + b * ‖ξ‖ ^ 2 * ((p - 2) * a - b * ‖ξ‖ ^ 2)) * Sw ≤
          (p - 2) * a ^ 2 * (SH * ‖ξ‖ ^ 2) +
            (2 * (p - 2) * a * (b * ‖ξ‖ ^ 2) - (b * ‖ξ‖ ^ 2) ^ 2) * Sw := by
        nlinarith [h_cs_term]
      have hterm2 : 0 ≤ (p - 1) * (b * ‖ξ‖ ^ 2) * b * Sξw ^ 2 := by
        have hb2 : 0 ≤ (b * ‖ξ‖ ^ 2) * b * Sξw ^ 2 := by
          have : (b * ‖ξ‖ ^ 2) * b * Sξw ^ 2 = (b * Sξw) ^ 2 * ‖ξ‖ ^ 2 := by ring
          rw [this]; positivity
        nlinarith [hb2, hp]
      have hterm0 : 0 ≤ ((p - 2) * a * (a + b * ‖ξ‖ ^ 2) +
          b * ‖ξ‖ ^ 2 * ((p - 2) * a - b * ‖ξ‖ ^ 2)) * Sw :=
        mul_nonneg (add_nonneg h_ab h_bb) hSw_nn
      linarith
    nlinarith

end FrobeniusToTrace

/-! ### 4. Miranda--Talenti Energy Estimate for $W^{1,2}$ Flux Fields -/

section FluxEnergyBound

private lemma flux_pointwise_err_bound {N : ℕ} {p Mη : ℝ} (hp : 2 ≤ p) (hMη_pos : 0 < Mη)
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη_nn : ∀ x, 0 ≤ η x)
    (hgrad_η_sq : ∀ x, ∑ i : Fin N, fderiv ℝ η x (EuclideanSpace.single i 1) ^ 2 ≤ Mη ^ 2)
    (V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (g : Fin N → Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    let e := fun i : Fin N ↦ EuclideanSpace.single i (1 : ℝ)
    let D_sq := ∑ i : Fin N, ∑ j : Fin N, g j i ^ 2
    2 * (p - 1) * (η x * ∑ i : Fin N, ∑ j : Fin N,
        (fderiv ℝ η x (e j) * V x j * g i i - fderiv ℝ η x (e i) * V x j * g i j)) ≤
      (1 / 2 : ℝ) * (η x ^ 2 * D_sq) +
        2 * (p - 1) ^ 2 * (Real.sqrt N + 1) ^ 2 * Mη ^ 2 * ‖V x‖ ^ 2 := by
  intro e D_sq
  have hD_sq_nn : 0 ≤ D_sq := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set D := Real.sqrt D_sq
  have hV_sq : ∑ j : Fin N, V x j ^ 2 = ‖V x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hcs1 : |∑ j : Fin N, fderiv ℝ η x (e j) * V x j| ≤ Mη * ‖V x‖ := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j ↦ fderiv ℝ η x (e j)) (fun j ↦ V x j)
    have h2 : (∑ j : Fin N, fderiv ℝ η x (e j) * V x j) ^ 2 ≤ (Mη * ‖V x‖) ^ 2 := by
      calc (∑ j : Fin N, fderiv ℝ η x (e j) * V x j) ^ 2
          ≤ (∑ j : Fin N, fderiv ℝ η x (e j) ^ 2) * (∑ j : Fin N, V x j ^ 2) := h1
        _ ≤ Mη ^ 2 * ‖V x‖ ^ 2 := by
            rw [hV_sq]; exact mul_le_mul_of_nonneg_right (hgrad_η_sq x) (sq_nonneg _)
        _ = (Mη * ‖V x‖) ^ 2 := by ring
    rw [← Real.sqrt_sq (mul_nonneg hMη_pos.le (norm_nonneg _)), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h2
  have hcs2 : |∑ i : Fin N, g i i| ≤ Real.sqrt N * D := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun i ↦ g i i)
    have hdiag : ∑ i : Fin N, g i i ^ 2 ≤ D_sq := Finset.sum_le_sum fun i _ ↦
      Finset.single_le_sum (f := fun j ↦ g j i ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have h2 : (∑ i : Fin N, g i i) ^ 2 ≤ (Real.sqrt N * D) ^ 2 := by
      calc (∑ i : Fin N, g i i) ^ 2 = (∑ i : Fin N, (1 : ℝ) * g i i) ^ 2 := by simp
        _ ≤ (N : ℝ) * ∑ i : Fin N, g i i ^ 2 := by
            simpa [Finset.sum_const, Finset.card_fin] using h1
        _ ≤ (N : ℝ) * D_sq := mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg N)
        _ = (Real.sqrt N * D) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), Real.sq_sqrt hD_sq_nn]
    rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h2
  have hterm1 : |∑ i : Fin N, ∑ j : Fin N, fderiv ℝ η x (e j) * V x j * g i i| ≤
      Real.sqrt N * Mη * ‖V x‖ * D := by
    have hfac : ∑ i : Fin N, ∑ j : Fin N, fderiv ℝ η x (e j) * V x j * g i i =
        (∑ j : Fin N, fderiv ℝ η x (e j) * V x j) * (∑ i : Fin N, g i i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_mul]
    rw [hfac, abs_mul]
    calc |∑ j : Fin N, fderiv ℝ η x (e j) * V x j| * |∑ i : Fin N, g i i|
        ≤ (Mη * ‖V x‖) * (Real.sqrt N * D) :=
          mul_le_mul hcs1 hcs2 (abs_nonneg _) (mul_nonneg hMη_pos.le (norm_nonneg _))
      _ = Real.sqrt N * Mη * ‖V x‖ * D := by ring
  have hterm2 : |∑ i : Fin N, ∑ j : Fin N, fderiv ℝ η x (e i) * V x j * g i j| ≤
      Mη * ‖V x‖ * D := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin N))
      (fun q ↦ fderiv ℝ η x (e q.1) * V x q.2) (fun q ↦ g q.1 q.2)
    have hL : ∑ q : Fin N × Fin N, (fderiv ℝ η x (e q.1) * V x q.2) * g q.1 q.2 =
        ∑ i : Fin N, ∑ j : Fin N, fderiv ℝ η x (e i) * V x j * g i j := by
      rw [Fintype.sum_prod_type]
    have hR1 : ∑ q : Fin N × Fin N, (fderiv ℝ η x (e q.1) * V x q.2) ^ 2 =
        (∑ i : Fin N, fderiv ℝ η x (e i) ^ 2) * (∑ j : Fin N, V x j ^ 2) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hR2 : ∑ q : Fin N × Fin N, g q.1 q.2 ^ 2 = D_sq := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [hL, hR1, hR2, hV_sq] at h1
    have h2 : (∑ i : Fin N, ∑ j : Fin N, fderiv ℝ η x (e i) * V x j * g i j) ^ 2 ≤
        (Mη * ‖V x‖ * D) ^ 2 := by
      calc (∑ i : Fin N, ∑ j : Fin N, fderiv ℝ η x (e i) * V x j * g i j) ^ 2
          ≤ ((∑ i : Fin N, fderiv ℝ η x (e i) ^ 2) * ‖V x‖ ^ 2) * D_sq := h1
        _ ≤ (Mη ^ 2 * ‖V x‖ ^ 2) * D_sq := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hgrad_η_sq x) (sq_nonneg _)) hD_sq_nn
        _ = (Mη * ‖V x‖ * D) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hD_sq_nn]
    rw [← Real.sqrt_sq (mul_nonneg (mul_nonneg hMη_pos.le (norm_nonneg _)) (Real.sqrt_nonneg _)),
      ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h2
  have hsum_abs : |∑ i : Fin N, ∑ j : Fin N,
      (fderiv ℝ η x (e j) * V x j * g i i - fderiv ℝ η x (e i) * V x j * g i j)| ≤
      (Real.sqrt N + 1) * Mη * ‖V x‖ * D := by
    simp_rw [Finset.sum_sub_distrib]
    calc |(∑ i : Fin N, ∑ j : Fin N, fderiv ℝ η x (e j) * V x j * g i i) -
            (∑ i : Fin N, ∑ j : Fin N, fderiv ℝ η x (e i) * V x j * g i j)|
        ≤ |∑ i : Fin N, ∑ j : Fin N, fderiv ℝ η x (e j) * V x j * g i i| +
            |∑ i : Fin N, ∑ j : Fin N, fderiv ℝ η x (e i) * V x j * g i j| := abs_sub _ _
      _ ≤ Real.sqrt N * Mη * ‖V x‖ * D + Mη * ‖V x‖ * D := add_le_add hterm1 hterm2
      _ = (Real.sqrt N + 1) * Mη * ‖V x‖ * D := by ring
  have hηS : η x * ∑ i : Fin N, ∑ j : Fin N,
        (fderiv ℝ η x (e j) * V x j * g i i - fderiv ℝ η x (e i) * V x j * g i j) ≤
      (Real.sqrt N + 1) * Mη * ‖V x‖ * (η x * D) := by
    calc η x * ∑ i : Fin N, ∑ j : Fin N,
          (fderiv ℝ η x (e j) * V x j * g i i - fderiv ℝ η x (e i) * V x j * g i j)
        ≤ η x * |∑ i : Fin N, ∑ j : Fin N,
            (fderiv ℝ η x (e j) * V x j * g i i - fderiv ℝ η x (e i) * V x j * g i j)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (hη_nn x)
      _ ≤ η x * ((Real.sqrt N + 1) * Mη * ‖V x‖ * D) :=
          mul_le_mul_of_nonneg_left hsum_abs (hη_nn x)
      _ = (Real.sqrt N + 1) * Mη * ‖V x‖ * (η x * D) := by ring
  have hsqD : (η x * D) ^ 2 = η x ^ 2 * D_sq := by rw [mul_pow, Real.sq_sqrt hD_sq_nn]
  have hyoung : 2 * (p - 1) * ((Real.sqrt N + 1) * Mη * ‖V x‖ * (η x * D)) ≤
      (1 / 2 : ℝ) * (η x ^ 2 * D_sq) +
        2 * (p - 1) ^ 2 * (Real.sqrt N + 1) ^ 2 * Mη ^ 2 * ‖V x‖ ^ 2 := by
    nlinarith [sq_nonneg (η x * D - 2 * (p - 1) * (Real.sqrt N + 1) * Mη * ‖V x‖), hsqD]
  exact (mul_le_mul_of_nonneg_left hηS (by linarith)).trans hyoung

/-- **Miranda--Talenti Energy Estimate for $W^{1,2}$ Flux Fields.**
There exists a constant $C_{\mathrm{MT}}(N, p) > 0$ depending only on $N$ and $p \ge 2$ such that
for any vector field $V$ with components $w_0, \dots, w_{N-1} \in W^{1,2}(B_{3/4}(0))$, weak
divergence $f \in L^2(B_{3/4}(0))$, and the structural Frobenius-to-trace inequality
$\sum_{i,j} (\partial_i V_j)^2 \le (p - 1) \sum_{i,j} \partial_i V_j\,\partial_j V_i$ a.e.,
one has
$\sum_{j=0}^{N-1} \int_{B_{1/2}(0)} \lvert \nabla w_j \rvert^2\,dx
\le C_{\mathrm{MT}}(N, p) \bigl(\int_{B_{3/4}(0)} \lvert V \rvert^2\,dx
+ \int_{B_{3/4}(0)} f^2\,dx\bigr)$. -/
theorem mirandaTalenti_flux_energy_bound {N : ℕ} {p : ℝ} (hp : 2 ≤ p) :
    ∃ C_MT : ℝ, 0 < C_MT ∧
      ∀ {V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
        {w : Fin N → W1p volume ⟨ball 0 (3 / 4), isOpen_ball⟩ 2},
        (∀ j : Fin N, W1p.value (w j) =ᵐ[volume.restrict (ball 0 (3 / 4))] fun x ↦ V x j) →
        ∀ {f : EuclideanSpace ℝ (Fin N) → ℝ},
          MemLp f 2 (volume.restrict (ball 0 (3 / 4))) →
          (∀ φ : 𝓓(⟨ball 0 (3 / 4), isOpen_ball⟩, ℝ),
            ∫ x in ball 0 (3 / 4),
              ⟪V x, ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
            ∫ x in ball 0 (3 / 4), f x * φ x) →
          (∀ᵐ x ∂volume.restrict (ball 0 (3 / 4)),
            ∑ i : Fin N, ∑ j : Fin N, (W1p.gradient (w j) x i) ^ 2 ≤
              (p - 1) * ∑ i : Fin N, ∑ j : Fin N,
                W1p.gradient (w j) x i * W1p.gradient (w i) x j) →
          ∑ j : Fin N, ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2),
              ‖W1p.gradient (w j) x‖ ^ 2 ≤
            C_MT * ((∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (3 / 4), ‖V x‖ ^ 2) +
              ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (3 / 4), f x ^ 2) := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) :=
    ⟨1 / 2, 5 / 8, by norm_num, by norm_num⟩
  let η : EuclideanSpace ℝ (Fin N) → ℝ := b
  have hη : ContDiff ℝ ∞ η := b.contDiff
  have hη_cpt : HasCompactSupport η := b.hasCompactSupport
  have hη_sub : tsupport η ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) (3 / 4) := by
    rw [show tsupport η = closedBall 0 (5 / 8) from b.tsupport_eq]
    exact closedBall_subset_ball (by norm_num)
  have hη_nn : ∀ x, 0 ≤ η x := fun x ↦ b.nonneg
  have hη_le1 : ∀ x, η x ≤ 1 := fun x ↦ b.le_one
  have hη_one : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2), η x = 1 := fun x hx ↦
    b.one_of_mem_closedBall (ball_subset_closedBall hx)
  obtain ⟨M₀, hM₀⟩ := ((hη.continuous_fderiv (by simp)).norm).bounded_above_of_compact_support
    (hη_cpt.fderiv ℝ).norm
  let Mη : ℝ := max M₀ 1
  have hMη_pos : 0 < Mη := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hMη_bd : ∀ x, ‖fderiv ℝ η x‖ ≤ Mη := fun x ↦
    (by simpa using hM₀ x : ‖fderiv ℝ η x‖ ≤ M₀).trans (le_max_left _ _)
  let C_MT : ℝ := max (2 * (p - 1)) (4 * (p - 1) ^ 2 * (Real.sqrt N + 1) ^ 2 * Mη ^ 2)
  have hC_pos : 0 < C_MT := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨C_MT, hC_pos, fun {V w} hw {f} hf hdiv hstruct ↦ ?_⟩
  let e : Fin N → EuclideanSpace ℝ (Fin N) := fun i ↦ EuclideanSpace.single i 1
  let D_sq : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    ∑ i : Fin N, ∑ j : Fin N, W1p.gradient (w j) x i ^ 2
  have hD_sq_nn : ∀ x, 0 ≤ D_sq x := fun x ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hD_sq_eq_sum_norm : ∀ x, ∑ j : Fin N, ‖W1p.gradient (w j) x‖ ^ 2 = D_sq x := fun x ↦ by
    dsimp only [D_sq]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hdw_mem : ∀ j i : Fin N,
      MemLp (fun x ↦ W1p.gradient (w j) x i) 2 (volume.restrict (ball 0 (3 / 4))) := fun j i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i).comp_memLp' (Lp.memLp (W1p.gradient (w j)))
  have hV_coord_mem : ∀ j : Fin N,
      MemLp (fun x ↦ V x j) 2 (volume.restrict (ball 0 (3 / 4))) := fun j ↦
    (Lp.memLp (W1p.value (w j))).ae_eq (hw j)
  have hV_mem : MemLp V 2 (volume.restrict (ball 0 (3 / 4))) := by
    have hsum : V = fun x ↦ ∑ j : Fin N, V x j • e j := funext fun x ↦ by
      have hr := ((EuclideanSpace.basisFun (Fin N) ℝ).sum_repr (V x)).symm
      simpa [e, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using hr
    rw [hsum]
    exact memLp_finset_sum_real Finset.univ fun j _ ↦
      ((1 : ℝ →L[ℝ] ℝ).smulRight (e j)).comp_memLp' (hV_coord_mem j)
  have hD_sq_int : IntegrableOn D_sq (ball 0 (3 / 4)) volume :=
    integrable_finset_sum_real Finset.univ fun i _ ↦
      integrable_finset_sum_real Finset.univ fun j _ ↦ (hdw_mem j i).integrable_sq
  have hV_sq_int : IntegrableOn (fun x ↦ ‖V x‖ ^ 2) (ball 0 (3 / 4)) volume :=
    hV_mem.norm.integrable_sq
  have hf_sq_int : IntegrableOn (fun x ↦ f x ^ 2) (ball 0 (3 / 4)) volume := hf.integrable_sq
  have hη_sq_D_int : IntegrableOn (fun x ↦ η x ^ 2 * D_sq x) (ball 0 (3 / 4)) volume :=
    hD_sq_int.mono'
      (((hη.continuous.pow 2).aestronglyMeasurable).mul hD_sq_int.aestronglyMeasurable)
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (η x)), abs_of_nonneg (hD_sq_nn x)]
        exact mul_le_of_le_one_left (hD_sq_nn x) (pow_le_one₀ (hη_nn x) (hη_le1 x)))
  have hη_sq_trace_int : IntegrableOn (fun x ↦ η x ^ 2 *
      ∑ i : Fin N, ∑ j : Fin N, W1p.gradient (w j) x i * W1p.gradient (w i) x j)
      (ball 0 (3 / 4)) volume := by
    have hsum_int : IntegrableOn (fun x ↦ ∑ i : Fin N, ∑ j : Fin N,
          η x ^ 2 * (W1p.gradient (w j) x i * W1p.gradient (w i) x j))
        (ball 0 (3 / 4)) volume :=
      integrable_finset_sum_real Finset.univ fun i _ ↦
        integrable_finset_sum_real Finset.univ fun j _ ↦
          ((memLp_bdd_mul_real (ψ := fun x ↦ η x ^ 2) ((hη.continuous.pow 2).aestronglyMeasurable)
            (fun x ↦ by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (hη_nn x) (hη_le1 x))
            (hdw_mem j i)).integrable_mul (hdw_mem i j)).congr
            (.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring)
    exact hsum_int.congr_fun (fun x _ ↦ by simp_rw [Finset.mul_sum]) measurableSet_ball
  have hη_sq_f_int : IntegrableOn (fun x ↦ η x ^ 2 * f x ^ 2) (ball 0 (3 / 4)) volume :=
    hf_sq_int.mono'
      (((hη.continuous.pow 2).aestronglyMeasurable).mul hf_sq_int.aestronglyMeasurable)
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (η x)),
          abs_of_nonneg (sq_nonneg (f x))]
        exact mul_le_of_le_one_left (sq_nonneg (f x)) (pow_le_one₀ (hη_nn x) (hη_le1 x)))
  have hη_err_int : IntegrableOn (fun x ↦ η x * ∑ i : Fin N, ∑ j : Fin N,
      (fderiv ℝ η x (e j) * V x j * W1p.gradient (w i) x i -
        fderiv ℝ η x (e i) * V x j * W1p.gradient (w i) x j)) (ball 0 (3 / 4)) volume := by
    have hbd_fn : ∀ k x, |η x * fderiv ℝ η x (e k)| ≤ Mη := fun k x ↦ by
      rw [abs_mul, abs_of_nonneg (hη_nn x)]
      have hk : |fderiv ℝ η x (e k)| ≤ Mη := by
        rw [← Real.norm_eq_abs]
        have he_norm : ‖e k‖ = 1 := by
          refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
          rw [EuclideanSpace.norm_sq_eq]; simp [e, EuclideanSpace.single]
        have hle := (fderiv ℝ η x).le_opNorm (e k); rw [he_norm, mul_one] at hle
        exact hle.trans (hMη_bd x)
      calc η x * |fderiv ℝ η x (e k)| ≤ 1 * Mη :=
            mul_le_mul (hη_le1 x) hk (abs_nonneg _) zero_le_one
        _ = Mη := one_mul _
    have hmeas_fn : ∀ k, AEStronglyMeasurable (fun x ↦ η x * fderiv ℝ η x (e k))
        (volume.restrict (ball 0 (3 / 4))) := fun k ↦
      (hη.continuous.mul (((hη.continuous_fderiv (by simp)).clm_apply
        continuous_const))).aestronglyMeasurable
    have hsum_int : IntegrableOn (fun x ↦ ∑ i : Fin N, ∑ j : Fin N,
          (η x * fderiv ℝ η x (e j) * V x j * W1p.gradient (w i) x i -
            η x * fderiv ℝ η x (e i) * V x j * W1p.gradient (w i) x j))
        (ball 0 (3 / 4)) volume :=
      integrable_finset_sum_real Finset.univ fun i _ ↦
        integrable_finset_sum_real Finset.univ fun j _ ↦
          ((memLp_bdd_mul_real (hmeas_fn j) (hbd_fn j) (hV_coord_mem j)).integrable_mul
            (hdw_mem i i)).sub
          ((memLp_bdd_mul_real (hmeas_fn i) (hbd_fn i) (hV_coord_mem j)).integrable_mul
            (hdw_mem i j))
    refine hsum_int.congr_fun (fun x _ ↦ ?_) measurableSet_ball
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hmt := mirandaTalenti_cutoff_identity_w12 (by norm_num : (0 : ℝ) < 3 / 4) hw hf hdiv
    hη hη_cpt hη_sub
  have hstruct_int : ∫ x in ball 0 (3 / 4), η x ^ 2 * D_sq x ≤
      (p - 1) * ∫ x in ball 0 (3 / 4), η x ^ 2 *
        ∑ i : Fin N, ∑ j : Fin N, W1p.gradient (w j) x i * W1p.gradient (w i) x j := by
    rw [← integral_const_mul]
    refine integral_mono_ae hη_sq_D_int (hη_sq_trace_int.const_mul (p - 1)) ?_
    filter_upwards [hstruct] with x hx
    calc η x ^ 2 * D_sq x
        ≤ η x ^ 2 * ((p - 1) * ∑ i : Fin N, ∑ j : Fin N,
            W1p.gradient (w j) x i * W1p.gradient (w i) x j) :=
          mul_le_mul_of_nonneg_left hx (sq_nonneg _)
      _ = (p - 1) * (η x ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
            W1p.gradient (w j) x i * W1p.gradient (w i) x j) := by ring
  have hgrad_η_sq : ∀ x, ∑ i : Fin N, fderiv ℝ η x (e i) ^ 2 ≤ Mη ^ 2 := fun x ↦ by
    have hη_diff : DifferentiableAt ℝ η x := (hη.differentiable (by simp)).differentiableAt
    have hcoord : ∀ i : Fin N, fderiv ℝ η x (e i) = ∇ η x i := fun i ↦ by
      rw [hη_diff.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply,
        EuclideanSpace.inner_single_right]; simp
    have hnorm_grad : ‖∇ η x‖ = ‖fderiv ℝ η x‖ := by
      change ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm (fderiv ℝ η x)‖ = _
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.norm_map _
    calc ∑ i : Fin N, fderiv ℝ η x (e i) ^ 2
        = ∑ i : Fin N, ‖∇ η x i‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hcoord i, Real.norm_eq_abs, sq_abs]
      _ = ‖∇ η x‖ ^ 2 := (EuclideanSpace.norm_sq_eq (∇ η x)).symm
      _ = ‖fderiv ℝ η x‖ ^ 2 := by rw [hnorm_grad]
      _ ≤ Mη ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hMη_bd x) 2
  have hpoint_err : ∀ x,
      2 * (p - 1) * (η x * ∑ i : Fin N, ∑ j : Fin N,
          (fderiv ℝ η x (e j) * V x j * W1p.gradient (w i) x i -
            fderiv ℝ η x (e i) * V x j * W1p.gradient (w i) x j)) ≤
        (1 / 2 : ℝ) * (η x ^ 2 * D_sq x) +
          2 * (p - 1) ^ 2 * (Real.sqrt N + 1) ^ 2 * Mη ^ 2 * ‖V x‖ ^ 2 := fun x ↦
    flux_pointwise_err_bound hp hMη_pos hη_nn hgrad_η_sq V (fun i j ↦ W1p.gradient (w i) x j) x
  have hint_err_bd : (p - 1) * (2 * ∫ x in ball 0 (3 / 4), η x * ∑ i : Fin N, ∑ j : Fin N,
        (fderiv ℝ η x (e j) * V x j * W1p.gradient (w i) x i -
          fderiv ℝ η x (e i) * V x j * W1p.gradient (w i) x j)) ≤
      (1 / 2 : ℝ) * (∫ x in ball 0 (3 / 4), η x ^ 2 * D_sq x) +
        2 * (p - 1) ^ 2 * (Real.sqrt N + 1) ^ 2 * Mη ^ 2 *
          ∫ x in ball 0 (3 / 4), ‖V x‖ ^ 2 := by
    have h1 : (p - 1) * (2 * ∫ x in ball 0 (3 / 4), η x * ∑ i : Fin N, ∑ j : Fin N,
          (fderiv ℝ η x (e j) * V x j * W1p.gradient (w i) x i -
            fderiv ℝ η x (e i) * V x j * W1p.gradient (w i) x j)) =
        ∫ x in ball 0 (3 / 4), 2 * (p - 1) * (η x * ∑ i : Fin N, ∑ j : Fin N,
          (fderiv ℝ η x (e j) * V x j * W1p.gradient (w i) x i -
            fderiv ℝ η x (e i) * V x j * W1p.gradient (w i) x j)) := by
      rw [← mul_assoc, ← integral_const_mul]; exact integral_congr_ae (.of_forall fun x ↦ by ring)
    have h2 : (1 / 2 : ℝ) * (∫ x in ball 0 (3 / 4), η x ^ 2 * D_sq x) +
          2 * (p - 1) ^ 2 * (Real.sqrt N + 1) ^ 2 * Mη ^ 2 *
            ∫ x in ball 0 (3 / 4), ‖V x‖ ^ 2 =
        ∫ x in ball 0 (3 / 4), ((1 / 2 : ℝ) * (η x ^ 2 * D_sq x) +
          2 * (p - 1) ^ 2 * (Real.sqrt N + 1) ^ 2 * Mη ^ 2 * ‖V x‖ ^ 2) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hη_sq_D_int.const_mul _) (hV_sq_int.const_mul _)]
    rw [h1, h2]
    exact integral_mono (hη_err_int.const_mul _)
      ((hη_sq_D_int.const_mul _).add (hV_sq_int.const_mul _)) hpoint_err
  have hint_f_bd : (p - 1) * ∫ x in ball 0 (3 / 4), η x ^ 2 * f x ^ 2 ≤
      (p - 1) * ∫ x in ball 0 (3 / 4), f x ^ 2 :=
    mul_le_mul_of_nonneg_left (integral_mono hη_sq_f_int hf_sq_int fun x ↦
      mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hη_nn x) (hη_le1 x))) (by linarith)
  have hcombine : ∫ x in ball 0 (3 / 4), η x ^ 2 * D_sq x ≤
      (2 * (p - 1) * ∫ x in ball 0 (3 / 4), f x ^ 2) +
        4 * (p - 1) ^ 2 * (Real.sqrt N + 1) ^ 2 * Mη ^ 2 *
          ∫ x in ball 0 (3 / 4), ‖V x‖ ^ 2 := by
    dsimp only [e] at hmt
    have hmul : ∫ x in ball 0 (3 / 4), η x ^ 2 * D_sq x ≤
        ((p - 1) * ∫ x in ball 0 (3 / 4), η x ^ 2 * f x ^ 2) +
          (p - 1) * (2 * ∫ x in ball 0 (3 / 4), η x * ∑ i : Fin N, ∑ j : Fin N,
            (fderiv ℝ η x (e j) * V x j * W1p.gradient (w i) x i -
              fderiv ℝ η x (e i) * V x j * W1p.gradient (w i) x j)) := by
      refine hstruct_int.trans_eq ?_; rw [hmt]; ring
    linarith
  have hV_nonneg : 0 ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (3 / 4), ‖V x‖ ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  have hf_nonneg : 0 ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (3 / 4), f x ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  have hC_bd :
      (2 * (p - 1) * ∫ x in ball 0 (3 / 4), f x ^ 2) +
        4 * (p - 1) ^ 2 * (Real.sqrt N + 1) ^ 2 * Mη ^ 2 *
          ∫ x in ball 0 (3 / 4), ‖V x‖ ^ 2 ≤
      C_MT * ((∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (3 / 4), ‖V x‖ ^ 2) +
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (3 / 4), f x ^ 2) := by
    nlinarith [le_max_left (2 * (p - 1)) (4 * (p - 1) ^ 2 * (Real.sqrt N + 1) ^ 2 * Mη ^ 2),
      le_max_right (2 * (p - 1)) (4 * (p - 1) ^ 2 * (Real.sqrt N + 1) ^ 2 * Mη ^ 2)]
  have hsub_ball : ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2) ⊆ ball 0 (3 / 4) :=
    ball_subset_ball (by norm_num)
  have hhalf_eq :
      ∑ j : Fin N, ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2),
          ‖W1p.gradient (w j) x‖ ^ 2 =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2), η x ^ 2 * D_sq x := by
    rw [← integral_finset_sum_real Finset.univ fun j _ ↦
      IntegrableOn.mono_set ((Lp.memLp (W1p.gradient (w j))).norm.integrable_sq) hsub_ball]
    refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
    rw [hD_sq_eq_sum_norm x, hη_one x hx, one_pow, one_mul]
  have hhalf_le :
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2), η x ^ 2 * D_sq x ≤
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (3 / 4), η x ^ 2 * D_sq x :=
    setIntegral_mono_set hη_sq_D_int (.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (hD_sq_nn x))
      hsub_ball.eventuallySubset
  exact hhalf_eq.le.trans (hhalf_le.trans (hcombine.trans hC_bd))

end FluxEnergyBound

end PaperLib.NonlinearPotentialPDE
