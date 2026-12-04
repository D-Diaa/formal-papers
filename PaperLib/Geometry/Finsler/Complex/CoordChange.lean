module

public import PaperLib.Geometry.Finsler.Complex.ChernConnection

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Holomorphic Coordinate Transformation Laws in Complex Finsler Geometry

Transformation formulas under holomorphic coordinate and basis changes for the coordinate squared
norm `G = F^2`, its fiber Wirtinger derivatives, the fundamental metric tensor `G_{i\overline{j}}`
and its inverse `G^{\overline{i}j}`, the Chern–Finsler nonlinear connection `N^i_k`, the
Chern–Finsler linear connection `Γ^i_{j;k}`, and the horizontal torsion `Γ^i_{j;k} - Γ^i_{k;j}`,
together with pointwise single-chart/basis reduction criteria for complex Berwald, strongly Kähler,
Kähler, and weakly Kähler metrics.

## Main declarations

- **Holomorphic chart transitions**: `ComplexFinsler.chartTrans_contDiffAt`,
  `ComplexFinsler.chartTrans_deriv_inv`.
- **Squared norm & metric tensor transformation laws**: `ComplexFinsler.coordSqNorm_change`,
  `ComplexFinsler.coordSqNorm_eventuallyEq_change`, `ComplexFinsler.partialW_coordSqNorm_change`,
  `ComplexFinsler.partialWBar_coordSqNorm_change`, `ComplexFinsler.metricTensor_change`,
  `ComplexFinsler.invMetricTensor_change`, `ComplexFinsler.invMetricTensor_dot_change`.
- **Connection & torsion transformation laws**: `ComplexFinsler.nonlinearConn_change`,
  `ComplexFinsler.chernConnCoeff_change`, `ComplexFinsler.chernConnCoeff_sub_change`.
- **Pointwise chart/basis reduction criteria**: `ComplexFinsler.isComplexBerwald_of_at_each_point`,
  `ComplexFinsler.isStronglyKahler_of_at_each_point`, `ComplexFinsler.isKahler_of_at_each_point`,
  `ComplexFinsler.isWeaklyKahler_of_at_each_point`.

## Source correspondence

- M. Abate and G. Patrizio, *Finsler Metrics — A Global Approach*, Lecture Notes in Math. 1591,
  Springer, 1994, Chapter 2 (Sections 2.3–2.5).
-/

public section

open Complex ComplexConjugate Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace ComplexFinsler

/-! ### 1. Algebraic and Wirtinger Linearity Helpers -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem sum_conj_ortho_prod {n₁ n₂ : ℕ}
    (A : Fin n₂ → Fin n₁ → ℂ) (B : Fin n₁ → Fin n₂ → ℂ)
    (hAB : ∀ α γ, ∑ b : Fin n₁, A α b * B b γ = if α = γ then 1 else 0)
    (X Y : Fin n₂ → ℂ) :
    (∑ b : Fin n₁, (∑ β : Fin n₂, conj (A β b) * X β) * (∑ α : Fin n₂, conj (B b α) * Y α)) =
      ∑ α : Fin n₂, X α * Y α := by
  calc ∑ b : Fin n₁, (∑ β : Fin n₂, conj (A β b) * X β) * (∑ α : Fin n₂, conj (B b α) * Y α)
    _ = ∑ β : Fin n₂, ∑ α : Fin n₂,
          (∑ b : Fin n₁, conj (A β b * B b α)) * (X β * Y α) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [map_mul]; ring
    _ = ∑ α : Fin n₂, X α * Y α := by
        have hc (β α : Fin n₂) :
            (∑ b : Fin n₁, conj (A β b * B b α)) = if β = α then 1 else 0 := by
          rw [← map_sum, hAB β α, apply_ite conj, map_one, map_zero]
        simp_rw [hc, ite_mul, one_mul, zero_mul]; simp

private theorem sum_repr_fderiv_apply {n₁ n₂ : ℕ}
    (b₁ : Module.Basis (Fin n₁) ℂ E) (b₂ : Module.Basis (Fin n₂) ℂ E)
    (T : E →L[ℂ] E) (u : E) (γ : Fin n₂) :
    ∑ c : Fin n₁, b₂.repr (T (b₁ c)) γ * b₁.repr u c = b₂.repr (T u) γ := by
  have hT : (∑ c : Fin n₁, b₁.repr u c • T (b₁ c)) = T u := by
    simp_rw [← map_smul, ← map_sum, b₁.sum_repr]
  have hr := congrArg (fun v ↦ b₂.repr v γ) hT
  simpa [map_sum, map_smul, mul_comm] using hr

private theorem wirtingerDeriv_const_mul {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (c : ℂ) {g : V → ℂ} {x : V}
    (hg : DifferentiableAt ℝ g x) (v : V) :
    TauCeti.wirtingerDeriv (fun y ↦ c * g y) x v = c * TauCeti.wirtingerDeriv g x v := by
  simpa [smul_eq_mul] using TauCeti.wirtingerDeriv_smul_apply (differentiableAt_const c) hg v

private theorem conjWirtingerDeriv_const_mul {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (c : ℂ) {g : V → ℂ} {x : V}
    (hg : DifferentiableAt ℝ g x) (v : V) :
    TauCeti.conjWirtingerDeriv (fun y ↦ c * g y) x v = c * TauCeti.conjWirtingerDeriv g x v := by
  simpa [smul_eq_mul] using TauCeti.conjWirtingerDeriv_smul_apply (differentiableAt_const c) hg v

private theorem conjWirtingerDeriv_holo_mul {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {f g : V → ℂ} {x : V}
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℝ g x) (v : V) :
    TauCeti.conjWirtingerDeriv (fun y ↦ f y * g y) x v =
      f x * TauCeti.conjWirtingerDeriv g x v := by
  have h := TauCeti.conjWirtingerDeriv_smul_apply (hf.restrictScalars ℝ) hg v
  rw [hf.conjWirtingerDeriv_eq_zero] at h
  simp only [smul_eq_mul, zero_apply, zero_mul, add_zero] at h
  exact h

private theorem wirtingerDeriv_clm_apply {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (ℓ : V →L[ℂ] ℂ) (x v : V) :
    TauCeti.wirtingerDeriv ℓ x v = ℓ v := by
  have hR : fderiv ℝ ℓ x = ℓ.restrictScalars ℝ := (ℓ.restrictScalars ℝ).fderiv
  rw [TauCeti.wirtingerDeriv_apply, hR]
  simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]
  calc (2 : ℂ)⁻¹ * (ℓ v - I * (I * ℓ v))
    _ = (2 : ℂ)⁻¹ * (ℓ v - (I * I) * ℓ v) := by ring
    _ = ℓ v := by rw [I_mul_I]; ring

private theorem wirtingerDeriv_add_apply {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {f g : V → ℂ} {x : V}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : V) :
    TauCeti.wirtingerDeriv (fun y ↦ f y + g y) x v =
      TauCeti.wirtingerDeriv f x v + TauCeti.wirtingerDeriv g x v := by
  rw [TauCeti.wirtingerDeriv_apply, show (fun y ↦ f y + g y) = f + g from rfl,
    fderiv_add hf hg]
  simp only [add_apply, TauCeti.wirtingerDeriv_apply, smul_eq_mul]
  ring

private theorem wirtingerDeriv_finset_sum {ι V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (s : Finset ι) {f : ι → V → ℂ} {x : V}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (v : V) :
    TauCeti.wirtingerDeriv (fun y ↦ ∑ i ∈ s, f i y) x v =
      ∑ i ∈ s, TauCeti.wirtingerDeriv (f i) x v := by
  rw [TauCeti.wirtingerDeriv_apply, fderiv_fun_sum hf]
  simp only [sum_apply, Finset.smul_sum, ← Finset.sum_sub_distrib, TauCeti.wirtingerDeriv_apply]

private theorem conjWirtingerDeriv_add_apply {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {f g : V → ℂ} {x : V}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : V) :
    TauCeti.conjWirtingerDeriv (fun y ↦ f y + g y) x v =
      TauCeti.conjWirtingerDeriv f x v + TauCeti.conjWirtingerDeriv g x v := by
  rw [TauCeti.conjWirtingerDeriv_apply, show (fun y ↦ f y + g y) = f + g from rfl,
    fderiv_add hf hg]
  simp only [add_apply, TauCeti.conjWirtingerDeriv_apply, smul_eq_mul]
  ring

private theorem conjWirtingerDeriv_finset_sum {ι V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (s : Finset ι) {f : ι → V → ℂ} {x : V}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (v : V) :
    TauCeti.conjWirtingerDeriv (fun y ↦ ∑ i ∈ s, f i y) x v =
      ∑ i ∈ s, TauCeti.conjWirtingerDeriv (f i) x v := by
  rw [TauCeti.conjWirtingerDeriv_apply, fderiv_fun_sum hf]
  simp only [sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib,
    TauCeti.conjWirtingerDeriv_apply]

private theorem partialZ_const_comp_diff {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (γ : Fin n)
    {f : E → E → ℂ} {z₀ : E} {L : V →L[ℂ] E} {w : V}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (z₀, L w)) :
    DifferentiableAt ℝ (fun w' ↦ partialZ b γ f z₀ (L w')) w := by
  have hd := (contDiffAt_partialZ b γ (m := 1) hf (by norm_num)).differentiableAt (by norm_num)
  exact hd.comp w ((differentiableAt_const z₀).prodMk (L.differentiableAt.restrictScalars ℝ))

private theorem partialW_const_comp_diff {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (γ : Fin n)
    {f : E → E → ℂ} {z₀ : E} {L : V →L[ℂ] E} {w : V}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (z₀, L w)) :
    DifferentiableAt ℝ (fun w' ↦ partialW b γ f z₀ (L w')) w := by
  have hd := (contDiffAt_partialW b γ (m := 1) hf (by norm_num)).differentiableAt (by norm_num)
  exact hd.comp w ((differentiableAt_const z₀).prodMk (L.differentiableAt.restrictScalars ℝ))

private theorem partialWBar_const_comp_diff {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (γ : Fin n)
    {f : E → E → ℂ} {z₀ : E} {L : V →L[ℂ] E} {w : V}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (z₀, L w)) :
    DifferentiableAt ℝ (fun w' ↦ partialWBar b γ f z₀ (L w')) w := by
  have hd := (contDiffAt_partialWBar b γ (m := 1) hf (by norm_num)).differentiableAt (by norm_num)
  exact hd.comp w ((differentiableAt_const z₀).prodMk (L.differentiableAt.restrictScalars ℝ))

end Helpers

/-! ### 2. Holomorphic Chart Transitions and Squared Norm Invariance -/

section ChartTransitionsAndSquaredNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- Holomorphic smoothness (`C^∞` over `ℂ`) of the transition map `e₂ ∘ e₁.symm` between two charts
in the holomorphic maximal atlas of `M`. -/
theorem chartTrans_contDiffAt
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {z₁ : E} (hz₁ : z₁ ∈ e₁.target) (hz₂ : e₁.symm z₁ ∈ e₂.source) :
    ContDiffAt ℂ ∞ (e₂ ∘ e₁.symm) z₁ := by
  let U : Set E := e₁.target ∩ e₁.symm ⁻¹' e₂.source
  have hU : IsOpen U := e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target e₂.open_source
  have hmd : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (e₂ ∘ e₁.symm) U :=
    (contMDiffOn_of_mem_maximalAtlas he₂).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas he₁).mono inter_subset_left) inter_subset_right
  exact contMDiffAt_iff_contDiffAt.mp (hmd.contMDiffAt (hU.mem_nhds ⟨hz₁, hz₂⟩))

/-- The complex Fréchet derivatives of `e₂ ∘ e₁.symm` at `z₁` and `e₁ ∘ e₂.symm` at
`e₂ (e₁.symm z₁)` are mutually inverse continuous `ℂ`-linear maps. -/
theorem chartTrans_deriv_inv
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {z₁ : E} (hz₁ : z₁ ∈ e₁.target) (hz₂ : e₁.symm z₁ ∈ e₂.source) :
    ((fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁))).comp (fderiv ℂ (e₂ ∘ e₁.symm) z₁) =
      ContinuousLinearMap.id ℂ E) ∧
    ((fderiv ℂ (e₂ ∘ e₁.symm) z₁).comp (fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁))) =
      ContinuousLinearMap.id ℂ E) := by
  let U₁ : Set E := e₁.target ∩ e₁.symm ⁻¹' e₂.source
  let U₂ : Set E := e₂.target ∩ e₂.symm ⁻¹' e₁.source
  have hU₁ : IsOpen U₁ := e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target e₂.open_source
  have hU₂ : IsOpen U₂ := e₂.continuousOn_symm.isOpen_inter_preimage e₂.open_target e₁.open_source
  have hz₂U : e₂ (e₁.symm z₁) ∈ U₂ :=
    ⟨e₂.map_source hz₂, by simp only [mem_preimage, e₂.left_inv hz₂]; exact e₁.map_target hz₁⟩
  have hev₁ : (e₁ ∘ e₂.symm) ∘ (e₂ ∘ e₁.symm) =ᶠ[𝓝 z₁] id :=
    Filter.eventuallyEq_of_mem (hU₁.mem_nhds ⟨hz₁, hz₂⟩)
      fun x hx ↦ by simp only [Function.comp_apply, id_eq, e₂.left_inv hx.2, e₁.right_inv hx.1]
  have hev₂ : (e₂ ∘ e₁.symm) ∘ (e₁ ∘ e₂.symm) =ᶠ[𝓝 (e₂ (e₁.symm z₁))] id :=
    Filter.eventuallyEq_of_mem (hU₂.mem_nhds hz₂U)
      fun y hy ↦ by simp only [Function.comp_apply, id_eq, e₁.left_inv hy.2, e₂.right_inv hy.1]
  have hd₁ := (chartTrans_contDiffAt e₁ he₁ e₂ he₂ hz₁ hz₂).differentiableAt (by simp)
  have hd₂ := (chartTrans_contDiffAt e₂ he₂ e₁ he₁ hz₂U.1 hz₂U.2).differentiableAt (by simp)
  have hz_eq : (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁)) = z₁ := by
    simp [e₂.left_inv hz₂, e₁.right_inv hz₁]
  refine ⟨?_, ?_⟩
  · have hc := fderiv_comp z₁ hd₂ hd₁
    rw [Function.comp_apply, hev₁.fderiv_eq, fderiv_id] at hc
    exact hc.symm
  · have hc := fderiv_comp (e₂ (e₁.symm z₁)) (hz_eq.symm ▸ hd₁) hd₂
    rw [hz_eq, hev₂.fderiv_eq, fderiv_id] at hc
    exact hc.symm

private theorem chartTrans_fderiv_ne_zero
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {z₁ w₁ : E} (hz₁ : z₁ ∈ e₁.target) (hw₁ : w₁ ≠ 0) (hz₂ : e₁.symm z₁ ∈ e₂.source) :
    fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁ ≠ 0 := fun h0 ↦ hw₁ <| by
  have h := DFunLike.congr_fun (chartTrans_deriv_inv e₁ he₁ e₂ he₂ hz₁ hz₂).1 w₁
  rw [ContinuousLinearMap.comp_apply, h0, map_zero, ContinuousLinearMap.id_apply] at h
  exact h.symm

private theorem chartTrans_sum_mul_inv
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₁ : ℕ} (b₁ : Module.Basis (Fin n₁) ℂ E)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₂ : ℕ} (b₂ : Module.Basis (Fin n₂) ℂ E)
    {z₁ : E} (hz₁ : z₁ ∈ e₁.target) (hz₂ : e₁.symm z₁ ∈ e₂.source) (α γ : Fin n₂) :
    ∑ b : Fin n₁, b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ b)) α *
        b₁.repr (fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁)) (b₂ γ)) b =
      if α = γ then 1 else 0 := by
  have hinv := (chartTrans_deriv_inv e₁ he₁ e₂ he₂ hz₁ hz₂).2
  have hL : (∑ b : Fin n₁, b₁.repr (fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁)) (b₂ γ)) b •
      fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ b)) = b₂ γ := by
    simp_rw [← map_smul, ← map_sum, b₁.sum_repr]
    exact DFunLike.congr_fun hinv (b₂ γ)
  have hr := congrArg (fun u ↦ b₂.repr u α) hL
  simp only [map_sum, map_smul, Basis.repr_self, Finsupp.single_apply, eq_comm] at hr
  simpa [mul_comm] using hr.symm

private theorem chartTrans_sum_inv_mul
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₁ : ℕ} (b₁ : Module.Basis (Fin n₁) ℂ E)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₂ : ℕ} (b₂ : Module.Basis (Fin n₂) ℂ E)
    {z₁ : E} (hz₁ : z₁ ∈ e₁.target) (hz₂ : e₁.symm z₁ ∈ e₂.source) (a d : Fin n₁) :
    ∑ α : Fin n₂, b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ a)) α *
        b₁.repr (fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁)) (b₂ α)) d =
      if a = d then 1 else 0 := by
  have hinv := (chartTrans_deriv_inv e₁ he₁ e₂ he₂ hz₁ hz₂).1
  have hL : (∑ α : Fin n₂, b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ a)) α •
      fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁)) (b₂ α)) = b₁ a := by
    simp_rw [← map_smul, ← map_sum, b₂.sum_repr]
    exact DFunLike.congr_fun hinv (b₁ a)
  have hr := congrArg (fun u ↦ b₁.repr u d) hL
  simp only [map_sum, map_smul, Basis.repr_self, Finsupp.single_apply, eq_comm] at hr
  simpa [mul_comm] using hr.symm

variable [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Coordinate transformation law for the squared Finsler norm `coordSqNorm` between holomorphic
charts. -/
theorem coordSqNorm_change (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {z₁ : E} (hz₁ : z₁ ∈ e₁.target) (w₁ : E) (hz₂ : e₁.symm z₁ ∈ e₂.source) :
    coordSqNorm F e₁ he₁ z₁ w₁ =
      coordSqNorm F e₂ he₂ (e₂ (e₁.symm z₁)) (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) := by
  have he₁s_d : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) e₁.symm z₁ :=
    ((contMDiffOn_symm_of_mem_maximalAtlas he₁).contMDiffAt
      (e₁.open_target.mem_nhds hz₁)).mdifferentiableAt (by simp)
  have he₂_d : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) e₂ (e₁.symm z₁) :=
    ((contMDiffOn_of_mem_maximalAtlas he₂).contMDiffAt
      (e₂.open_source.mem_nhds hz₂)).mdifferentiableAt (by simp)
  have hmf : fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁ =
      mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e₂ (e₁.symm z₁) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e₁.symm z₁ w₁) :=
    DFunLike.congr_fun
      ((mfderiv_eq_fderiv (𝕜 := ℂ) (f := e₂ ∘ e₁.symm) (x := z₁)).symm.trans
        (mfderiv_comp z₁ he₂_d he₁s_d)) (w₁ : TangentSpace 𝓘(ℂ, E) z₁)
  let p : TangentBundle 𝓘(ℂ, E) M := (tangentHolomorphicChart e₁ he₁).symm (z₁, w₁)
  have hp₂ : p ∈ (tangentHolomorphicChart e₂ he₂).source := by
    simpa [p, tangentHolomorphicChart_source, tangentHolomorphicChart_symm_apply] using hz₂
  have hleft := (tangentHolomorphicChart e₂ he₂).left_inv hp₂
  have hp_apply : tangentHolomorphicChart e₂ he₂ p =
      (e₂ (e₁.symm z₁), fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) := by
    simp only [p, tangentHolomorphicChart_apply, tangentHolomorphicChart_symm_apply, hmf]; rfl
  rw [hp_apply] at hleft
  rw [coordSqNorm_apply, coordSqNorm_apply, hleft]

/-- Local neighborhood form of `coordSqNorm_change` on `E × E`. -/
theorem coordSqNorm_eventuallyEq_change (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {z₁ : E} (hz₁ : z₁ ∈ e₁.target) (w₁ : E) (hz₂ : e₁.symm z₁ ∈ e₂.source) :
    (fun q : E × E ↦ coordSqNorm F e₁ he₁ q.1 q.2) =ᶠ[𝓝 (z₁, w₁)]
      fun q : E × E ↦
        coordSqNorm F e₂ he₂ (e₂ (e₁.symm q.1)) (fderiv ℂ (e₂ ∘ e₁.symm) q.1 q.2) := by
  let U : Set E := e₁.target ∩ e₁.symm ⁻¹' e₂.source
  have hU : IsOpen U := e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target e₂.open_source
  exact Filter.eventuallyEq_of_mem ((hU.prod isOpen_univ).mem_nhds ⟨⟨hz₁, hz₂⟩, mem_univ w₁⟩)
    fun r hr ↦ coordSqNorm_change F e₁ he₁ e₂ he₂ hr.1.1 r.2 hr.1.2

/-- Transformation law for the holomorphic fiber Wirtinger derivative `∂G / ∂w^i` under a
holomorphic chart and basis change. -/
theorem partialW_coordSqNorm_change {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₁ : ℕ} (b₁ : Module.Basis (Fin n₁) ℂ E)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₂ : ℕ} (b₂ : Module.Basis (Fin n₂) ℂ E)
    {z₁ w₁ : E} (hz₁ : z₁ ∈ e₁.target) (hw₁ : w₁ ≠ 0) (hz₂ : e₁.symm z₁ ∈ e₂.source)
    (i : Fin n₁) :
    partialW b₁ i (coordSqNorm F e₁ he₁) z₁ w₁ =
      ∑ β : Fin n₂, b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ i)) β *
        partialW b₂ β (coordSqNorm F e₂ he₂) (e₂ (e₁.symm z₁))
          (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) := by
  have hLw₁ := chartTrans_fderiv_ne_zero e₁ he₁ e₂ he₂ hz₁ hw₁ hz₂
  have hdG₂ : DifferentiableAt ℝ (coordSqNorm F e₂ he₂ (e₂ (e₁.symm z₁)))
      (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) :=
    (contDiffAt_coordSqNorm hF e₂ he₂ (e₂.map_source hz₂) hLw₁).differentiableAt (by simp) |>.comp _
      (differentiableAt_const _ |>.prodMk differentiableAt_id)
  have hG_w : (fun w' ↦ coordSqNorm F e₁ he₁ z₁ w') =
      fun w' ↦ coordSqNorm F e₂ he₂ (e₂ (e₁.symm z₁)) (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w') :=
    funext fun w' ↦ coordSqNorm_change F e₁ he₁ e₂ he₂ hz₁ w' hz₂
  rw [partialW_apply, hG_w, ← partialW_apply b₁ i
    (fun _ w' ↦ coordSqNorm F e₂ he₂ (e₂ (e₁.symm z₁)) (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w')) z₁ w₁]
  exact partialW_comp_holomorphic b₂ b₁ i (fun _ ↦ e₂ (e₁.symm z₁))
    (fun _ ↦ fderiv ℂ (e₂ ∘ e₁.symm) z₁) (coordSqNorm F e₂ he₂) z₁ w₁ hdG₂

/-- Transformation law for the antiholomorphic fiber Wirtinger derivative `∂G / ∂\bar w^i` under a
holomorphic chart and basis change. -/
theorem partialWBar_coordSqNorm_change {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₁ : ℕ} (b₁ : Module.Basis (Fin n₁) ℂ E)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₂ : ℕ} (b₂ : Module.Basis (Fin n₂) ℂ E)
    {z₁ w₁ : E} (hz₁ : z₁ ∈ e₁.target) (hw₁ : w₁ ≠ 0) (hz₂ : e₁.symm z₁ ∈ e₂.source)
    (i : Fin n₁) :
    partialWBar b₁ i (coordSqNorm F e₁ he₁) z₁ w₁ =
      ∑ β : Fin n₂, conj (b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ i)) β) *
        partialWBar b₂ β (coordSqNorm F e₂ he₂) (e₂ (e₁.symm z₁))
          (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) := by
  have hLw₁ := chartTrans_fderiv_ne_zero e₁ he₁ e₂ he₂ hz₁ hw₁ hz₂
  have hdG₂ : DifferentiableAt ℝ (coordSqNorm F e₂ he₂ (e₂ (e₁.symm z₁)))
      (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) :=
    (contDiffAt_coordSqNorm hF e₂ he₂ (e₂.map_source hz₂) hLw₁).differentiableAt (by simp) |>.comp _
      (differentiableAt_const _ |>.prodMk differentiableAt_id)
  have hG_w : (fun w' ↦ coordSqNorm F e₁ he₁ z₁ w') =
      fun w' ↦ coordSqNorm F e₂ he₂ (e₂ (e₁.symm z₁)) (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w') :=
    funext fun w' ↦ coordSqNorm_change F e₁ he₁ e₂ he₂ hz₁ w' hz₂
  rw [partialWBar_apply, hG_w, ← partialWBar_apply b₁ i
    (fun _ w' ↦ coordSqNorm F e₂ he₂ (e₂ (e₁.symm z₁)) (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w')) z₁ w₁]
  exact partialWBar_comp_holomorphic b₂ b₁ i (fun _ ↦ e₂ (e₁.symm z₁))
    (fun _ ↦ fderiv ℂ (e₂ ∘ e₁.symm) z₁) (coordSqNorm F e₂ he₂) z₁ w₁ hdG₂

end ChartTransitionsAndSquaredNorm

/-! ### 3. Transformation Laws for the Fundamental Metric Tensor and its Inverse -/

section MetricTensorChange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Transformation law for the fundamental metric tensor `G_{a\overline{b}}` under a holomorphic
chart and basis change. -/
theorem metricTensor_change {F : TangentBundle 𝓘(ℂ, E) M → ℝ} (hF : IsComplexFinslerMetric F)
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₁ : ℕ} (b₁ : Module.Basis (Fin n₁) ℂ E)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₂ : ℕ} (b₂ : Module.Basis (Fin n₂) ℂ E)
    {z₁ w₁ : E} (hz₁ : z₁ ∈ e₁.target) (hw₁ : w₁ ≠ 0) (hz₂ : e₁.symm z₁ ∈ e₂.source)
    (a b : Fin n₁) :
    metricTensor F e₁ he₁ b₁ z₁ w₁ a b =
      ∑ γ : Fin n₂, ∑ δ : Fin n₂,
        b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ a)) γ *
          conj (b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ b)) δ) *
          metricTensor F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) γ δ := by
  let φ := e₂ ∘ e₁.symm
  let L := fderiv ℂ φ
  let A : Fin n₂ → Fin n₁ → ℂ := fun γ k ↦ b₂.repr (L z₁ (b₁ k)) γ
  have hLw₁ := chartTrans_fderiv_ne_zero e₁ he₁ e₂ he₂ hz₁ hw₁ hz₂
  have hz₂T : e₂ (e₁.symm z₁) ∈ e₂.target := e₂.map_source hz₂
  have hwb_ev : (fun w' ↦ partialWBar b₁ b (coordSqNorm F e₁ he₁) z₁ w') =ᶠ[𝓝 w₁]
      fun w' ↦ ∑ δ : Fin n₂, conj (A δ b) *
        partialWBar b₂ δ (coordSqNorm F e₂ he₂) (e₂ (e₁.symm z₁)) (L z₁ w') := by
    filter_upwards [isOpen_ne.mem_nhds hw₁] with w' hw'
    exact partialWBar_coordSqNorm_change hF e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hw' hz₂ b
  rw [metricTensor_apply, partialW_apply, hwb_ev.wirtingerDeriv_eq]
  have hdp_fn (δ : Fin n₂) :=
    partialWBar_const_comp_diff b₂ δ (L := L z₁)
      ((contDiffAt_coordSqNorm hF e₂ he₂ hz₂T hLw₁).of_le (by simp))
  rw [wirtingerDeriv_finset_sum Finset.univ fun δ _ ↦ (hdp_fn δ).const_mul (conj (A δ b))]
  have hterm (δ : Fin n₂) :
      TauCeti.wirtingerDeriv
        (fun w' ↦ conj (A δ b) *
          partialWBar b₂ δ (coordSqNorm F e₂ he₂) (e₂ (e₁.symm z₁)) (L z₁ w')) w₁ (b₁ a) =
      conj (A δ b) * ∑ γ : Fin n₂, A γ a *
        metricTensor F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (L z₁ w₁) γ δ := by
    rw [wirtingerDeriv_const_mul _ (hdp_fn δ)]; congr 1
    have hdp2 : DifferentiableAt ℝ (partialWBar b₂ δ (coordSqNorm F e₂ he₂) (e₂ (e₁.symm z₁)))
        (L z₁ w₁) :=
      (contDiffAt_partialWBar b₂ δ (m := ∞) (contDiffAt_coordSqNorm hF e₂ he₂ hz₂T hLw₁)
        (by simp)).differentiableAt (by simp) |>.comp (L z₁ w₁)
        (differentiableAt_const _ |>.prodMk differentiableAt_id)
    simpa [partialW_apply, metricTensor_apply, A, L, φ] using
      partialW_comp_holomorphic b₂ b₁ a (fun _ ↦ e₂ (e₁.symm z₁)) (fun _ ↦ L z₁)
        (partialWBar b₂ δ (coordSqNorm F e₂ he₂)) z₁ w₁ hdp2
  simp_rw [hterm, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ by dsimp [A, L, φ]; ring

/-- Entrywise transformation law for the inverse fundamental metric tensor `G^{\overline{b}d}` under
a holomorphic chart and basis change. -/
theorem invMetricTensor_change {F : TangentBundle 𝓘(ℂ, E) M → ℝ} (hF : IsComplexFinslerMetric F)
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₁ : ℕ} (b₁ : Module.Basis (Fin n₁) ℂ E)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₂ : ℕ} (b₂ : Module.Basis (Fin n₂) ℂ E)
    {z₁ w₁ : E} (hz₁ : z₁ ∈ e₁.target) (hw₁ : w₁ ≠ 0) (hz₂ : e₁.symm z₁ ∈ e₂.source)
    (b d : Fin n₁) :
    invMetricTensor F e₁ he₁ b₁ z₁ w₁ b d =
      ∑ γ : Fin n₂, ∑ δ : Fin n₂,
        conj (b₁.repr (fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁)) (b₂ γ)) b) *
          b₁.repr (fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁)) (b₂ δ)) d *
          invMetricTensor F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) γ δ := by
  let φ := e₂ ∘ e₁.symm
  let L := fderiv ℂ φ
  let Linv := fderiv ℂ (e₁ ∘ e₂.symm)
  let A : Fin n₂ → Fin n₁ → ℂ := fun α a ↦ b₂.repr (L z₁ (b₁ a)) α
  let B : Fin n₁ → Fin n₂ → ℂ := fun a α ↦ b₁.repr (Linv (e₂ (e₁.symm z₁)) (b₂ α)) a
  have hAB := chartTrans_sum_mul_inv e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hz₂
  have hBA := chartTrans_sum_inv_mul e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hz₂
  have hLw₁ := chartTrans_fderiv_ne_zero e₁ he₁ e₂ he₂ hz₁ hw₁ hz₂
  have hz₂T : e₂ (e₁.symm z₁) ∈ e₂.target := e₂.map_source hz₂
  let M₁ := metricTensor F e₁ he₁ b₁ z₁ w₁
  let M₂ := metricTensor F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (L z₁ w₁)
  let I₂ := invMetricTensor F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (L z₁ w₁)
  let Q : Matrix (Fin n₁) (Fin n₁) ℂ := Matrix.of fun b' d' ↦
    ∑ γ : Fin n₂, ∑ δ : Fin n₂, conj (B b' γ) * B d' δ * I₂ γ δ
  have hMQ : M₁ * Q = 1 := by
    ext a d'
    simp only [Matrix.mul_apply, Q, Matrix.of_apply, Matrix.one_apply]
    have hMI : M₂ * I₂ = 1 := metricTensor_mul_invMetricTensor hF e₂ he₂ b₂ hz₂T hLw₁
    have h1 (k : Fin n₁) :
        M₁ a k * (∑ γ : Fin n₂, ∑ δ : Fin n₂, conj (B k γ) * B d' δ * I₂ γ δ) =
        (∑ β : Fin n₂, conj (A β k) * (∑ α : Fin n₂, A α a * M₂ α β)) *
        (∑ γ : Fin n₂, conj (B k γ) * (∑ δ : Fin n₂, B d' δ * I₂ γ δ)) := by
      change metricTensor F e₁ he₁ b₁ z₁ w₁ a k * _ = _
      rw [metricTensor_change hF e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hw₁ hz₂ a k]
      congr 1
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
        dsimp only [A, M₂, L, φ]; ring
      · refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun δ _ ↦ ?_
        dsimp only [B, I₂, Linv]; ring
    simp_rw [h1, sum_conj_ortho_prod A B hAB]
    have hMI_e (α δ : Fin n₂) : (∑ γ : Fin n₂, M₂ α γ * I₂ γ δ) = if α = δ then 1 else 0 :=
      congrArg (fun X : Matrix (Fin n₂) (Fin n₂) ℂ ↦ X α δ) hMI
    have h2 : (∑ γ : Fin n₂, (∑ α : Fin n₂, A α a * M₂ α γ) * (∑ δ : Fin n₂, B d' δ * I₂ γ δ)) =
        ∑ α : Fin n₂, A α a * (∑ δ : Fin n₂, (if α = δ then 1 else 0) * B d' δ) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun δ _ ↦ ?_
      have h3 (γ : Fin n₂) : A α a * M₂ α γ * (B d' δ * I₂ γ δ) =
          A α a * (M₂ α γ * I₂ γ δ) * B d' δ := by ring
      simp_rw [h3]
      rw [← Finset.sum_mul, ← Finset.mul_sum, hMI_e α δ, mul_assoc]
    rw [h2]; simp_rw [ite_mul, one_mul, zero_mul]
    simpa [A, B, L, Linv, φ] using hBA a d'
  have hIQ : invMetricTensor F e₁ he₁ b₁ z₁ w₁ = Q := by
    calc invMetricTensor F e₁ he₁ b₁ z₁ w₁
      _ = invMetricTensor F e₁ he₁ b₁ z₁ w₁ * 1 := (Matrix.mul_one _).symm
      _ = invMetricTensor F e₁ he₁ b₁ z₁ w₁ * (M₁ * Q) := by rw [hMQ]
      _ = (invMetricTensor F e₁ he₁ b₁ z₁ w₁ * M₁) * Q := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * Q := by rw [invMetricTensor_mul_metricTensor hF e₁ he₁ b₁ hz₁ hw₁]
      _ = Q := Matrix.one_mul Q
  exact congrArg (fun X : Matrix (Fin n₁) (Fin n₁) ℂ ↦ X b d) hIQ

/-- Contraction of the inverse fundamental metric tensor against an antiholomorphic covector
transforming by `X₁ b = ∑ δ, conj (A δ b) * X₂ δ`. -/
theorem invMetricTensor_dot_change {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₁ : ℕ} (b₁ : Module.Basis (Fin n₁) ℂ E)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₂ : ℕ} (b₂ : Module.Basis (Fin n₂) ℂ E)
    {z₁ w₁ : E} (hz₁ : z₁ ∈ e₁.target) (hw₁ : w₁ ≠ 0) (hz₂ : e₁.symm z₁ ∈ e₂.source)
    (X₁ : Fin n₁ → ℂ) (X₂ : Fin n₂ → ℂ)
    (hX : ∀ b : Fin n₁, X₁ b =
      ∑ δ : Fin n₂, conj (b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ b)) δ) * X₂ δ)
    (d : Fin n₁) :
    ∑ b : Fin n₁, invMetricTensor F e₁ he₁ b₁ z₁ w₁ b d * X₁ b =
      ∑ β : Fin n₂, b₁.repr (fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁)) (b₂ β)) d *
        ∑ α : Fin n₂,
          invMetricTensor F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) α β *
            X₂ α := by
  let A : Fin n₂ → Fin n₁ → ℂ := fun α a ↦ b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ a)) α
  let B : Fin n₁ → Fin n₂ → ℂ :=
    fun a α ↦ b₁.repr (fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁)) (b₂ α)) a
  let I₂ := invMetricTensor F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁)
  have hAB := chartTrans_sum_mul_inv e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hz₂
  have hterm (b : Fin n₁) :
      invMetricTensor F e₁ he₁ b₁ z₁ w₁ b d * X₁ b =
      ∑ β : Fin n₂, B d β *
        ((∑ δ : Fin n₂, conj (A δ b) * X₂ δ) * (∑ α : Fin n₂, conj (B b α) * I₂ α β)) := by
    have hrhs (β : Fin n₂) :
        B d β * ((∑ δ : Fin n₂, conj (A δ b) * X₂ δ) * (∑ α : Fin n₂, conj (B b α) * I₂ α β)) =
        ∑ α : Fin n₂, ∑ δ : Fin n₂,
          B d β * (conj (A δ b) * X₂ δ) * (conj (B b α) * I₂ α β) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun δ _ ↦ by ring
    simp_rw [hrhs]
    rw [Finset.sum_comm, invMetricTensor_change hF e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hw₁ hz₂ b d, hX b,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun δ _ ↦ ?_
    dsimp [A, B, I₂]; ring
  simp_rw [hterm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [← Finset.mul_sum]; congr 1
  rw [sum_conj_ortho_prod A B hAB X₂ (fun α ↦ I₂ α β)]
  exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _

end MetricTensorChange

/-! ### 4. Transformation Laws for the Chern–Finsler Connections and Horizontal Torsion -/

section ConnectionChange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Transformation law for the Chern–Finsler nonlinear connection `N^d_c` under a holomorphic chart
and basis change. -/
theorem nonlinearConn_change {F : TangentBundle 𝓘(ℂ, E) M → ℝ} (hF : IsComplexFinslerMetric F)
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₁ : ℕ} (b₁ : Module.Basis (Fin n₁) ℂ E)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₂ : ℕ} (b₂ : Module.Basis (Fin n₂) ℂ E)
    {z₁ w₁ : E} (hz₁ : z₁ ∈ e₁.target) (hw₁ : w₁ ≠ 0) (hz₂ : e₁.symm z₁ ∈ e₂.source)
    (d c : Fin n₁) :
    nonlinearConn F e₁ he₁ b₁ z₁ w₁ d c =
      ∑ β : Fin n₂, ∑ γ : Fin n₂,
        b₁.repr (fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁)) (b₂ β)) d *
          b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ c)) γ *
          nonlinearConn F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) β γ +
      ∑ β : Fin n₂,
        b₁.repr (fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁)) (b₂ β)) d *
          b₂.repr (fderiv ℂ (fderiv ℂ (e₂ ∘ e₁.symm)) z₁ (b₁ c) w₁) β := by
  let φ := e₂ ∘ e₁.symm
  let L := fderiv ℂ φ
  let Linv := fderiv ℂ (e₁ ∘ e₂.symm)
  have : FiniteDimensional ℂ E := b₁.finiteDimensional_of_finite
  have hφ_cd := chartTrans_contDiffAt e₁ he₁ e₂ he₂ hz₁ hz₂
  have hL_diff : DifferentiableAt ℂ L z₁ :=
    (hφ_cd.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hφ_diff : DifferentiableAt ℂ φ z₁ := hφ_cd.differentiableAt (by simp)
  let A : Fin n₂ → Fin n₁ → ℂ := fun α a ↦ b₂.repr (L z₁ (b₁ a)) α
  let B : Fin n₁ → Fin n₂ → ℂ := fun a α ↦ b₁.repr (Linv (e₂ (e₁.symm z₁)) (b₂ α)) a
  have hLw₁ := chartTrans_fderiv_ne_zero e₁ he₁ e₂ he₂ hz₁ hw₁ hz₂
  have hz₂T : e₂ (e₁.symm z₁) ∈ e₂.target := e₂.map_source hz₂
  have hz_ev : (fun w' ↦ partialZ b₁ c (coordSqNorm F e₁ he₁) z₁ w') =ᶠ[𝓝 w₁]
      fun w' ↦ ∑ γ : Fin n₂, A γ c * partialZ b₂ γ (coordSqNorm F e₂ he₂) (φ z₁) (L z₁ w') +
        ∑ γ : Fin n₂, b₂.repr (fderiv ℂ L z₁ (b₁ c) w') γ *
          partialW b₂ γ (coordSqNorm F e₂ he₂) (φ z₁) (L z₁ w') := by
    filter_upwards [isOpen_ne.mem_nhds hw₁] with w' hw'
    have hq_ev_z : (fun z' ↦ coordSqNorm F e₁ he₁ z' w') =ᶠ[𝓝 z₁]
        fun z' ↦ coordSqNorm F e₂ he₂ (φ z') (L z' w') :=
      (continuousAt_id.prodMk continuousAt_const).eventually
        (coordSqNorm_eventuallyEq_change F e₁ he₁ e₂ he₂ hz₁ w' hz₂)
    have hLw' := chartTrans_fderiv_ne_zero e₁ he₁ e₂ he₂ hz₁ hw' hz₂
    have hdG₂ := (contDiffAt_coordSqNorm hF e₂ he₂ hz₂T hLw').differentiableAt (by simp)
    rw [partialZ_apply, hq_ev_z.wirtingerDeriv_eq,
      ← partialZ_apply b₁ c (fun z' w'' ↦ coordSqNorm F e₂ he₂ (φ z') (L z' w'')) z₁ w']
    exact partialZ_comp_holomorphic b₂ b₁ c φ L (coordSqNorm F e₂ he₂) z₁ w' hdG₂ hφ_diff hL_diff
  have hwb_z (b : Fin n₁) :
      partialWBar b₁ b (partialZ b₁ c (coordSqNorm F e₁ he₁)) z₁ w₁ =
        ∑ δ : Fin n₂, conj (A δ b) *
          (∑ γ : Fin n₂, A γ c *
            partialWBar b₂ δ (partialZ b₂ γ (coordSqNorm F e₂ he₂)) (φ z₁) (L z₁ w₁) +
          ∑ γ : Fin n₂, b₂.repr (fderiv ℂ L z₁ (b₁ c) w₁) γ *
            metricTensor F e₂ he₂ b₂ (φ z₁) (L z₁ w₁) γ δ) := by
    rw [partialWBar_apply, hz_ev.conjWirtingerDeriv_eq]
    have hG2_cd : ContDiffAt ℝ 2 (Function.uncurry (coordSqNorm F e₂ he₂)) (φ z₁, L z₁ w₁) :=
      (contDiffAt_coordSqNorm hF e₂ he₂ hz₂T hLw₁).of_le (by norm_num)
    have hdpZ (γ : Fin n₂) := partialZ_const_comp_diff b₂ γ (L := L z₁) hG2_cd
    have hdpW (γ : Fin n₂) := partialW_const_comp_diff b₂ γ (L := L z₁) hG2_cd
    have hlinC (γ : Fin n₂) : DifferentiableAt ℂ
        (fun w' ↦ b₂.repr (fderiv ℂ L z₁ (b₁ c) w') γ) w₁ :=
      ContinuousLinearMap.differentiableAt
        ((b₂.coord γ).comp (fderiv ℂ L z₁ (b₁ c)).toLinearMap).toContinuousLinearMap
    have hd1 (γ : Fin n₂) := (hdpZ γ).const_mul (A γ c)
    have hd2 (γ : Fin n₂) := (hlinC γ).restrictScalars ℝ |>.fun_mul (hdpW γ)
    rw [conjWirtingerDeriv_add_apply (DifferentiableAt.fun_sum fun γ _ ↦ hd1 γ)
        (DifferentiableAt.fun_sum fun γ _ ↦ hd2 γ),
      conjWirtingerDeriv_finset_sum Finset.univ fun γ _ ↦ hd1 γ,
      conjWirtingerDeriv_finset_sum Finset.univ fun γ _ ↦ hd2 γ]
    have hterm1 (γ : Fin n₂) :
        TauCeti.conjWirtingerDeriv
          (fun w' ↦ A γ c * partialZ b₂ γ (coordSqNorm F e₂ he₂) (φ z₁) (L z₁ w')) w₁ (b₁ b) =
        ∑ δ : Fin n₂, conj (A δ b) * (A γ c *
          partialWBar b₂ δ (partialZ b₂ γ (coordSqNorm F e₂ he₂)) (φ z₁) (L z₁ w₁)) := by
      have hdp2 : DifferentiableAt ℝ (partialZ b₂ γ (coordSqNorm F e₂ he₂) (φ z₁)) (L z₁ w₁) :=
        (contDiffAt_partialZ b₂ γ (m := ∞) (contDiffAt_coordSqNorm hF e₂ he₂ hz₂T hLw₁)
          (by simp)).differentiableAt (by simp) |>.comp (L z₁ w₁)
          (differentiableAt_const (φ z₁) |>.prodMk differentiableAt_id)
      have hpc := partialWBar_comp_holomorphic b₂ b₁ b (fun _ ↦ φ z₁) (fun _ ↦ L z₁)
        (partialZ b₂ γ (coordSqNorm F e₂ he₂)) z₁ w₁ hdp2
      rw [conjWirtingerDeriv_const_mul _ (hdpZ γ)]
      change A γ c * partialWBar b₁ b
        (fun _ w' ↦ partialZ b₂ γ (coordSqNorm F e₂ he₂) (φ z₁) (L z₁ w')) z₁ w₁ = _
      rw [hpc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun δ _ ↦ by dsimp [A]; ring
    have hterm2 (γ : Fin n₂) :
        TauCeti.conjWirtingerDeriv
          (fun w' ↦ b₂.repr (fderiv ℂ L z₁ (b₁ c) w') γ *
            partialW b₂ γ (coordSqNorm F e₂ he₂) (φ z₁) (L z₁ w')) w₁ (b₁ b) =
        ∑ δ : Fin n₂, conj (A δ b) * (b₂.repr (fderiv ℂ L z₁ (b₁ c) w₁) γ *
          metricTensor F e₂ he₂ b₂ (φ z₁) (L z₁ w₁) γ δ) := by
      have hdp2 : DifferentiableAt ℝ (partialW b₂ γ (coordSqNorm F e₂ he₂) (φ z₁)) (L z₁ w₁) :=
        (contDiffAt_partialW b₂ γ (m := ∞) (contDiffAt_coordSqNorm hF e₂ he₂ hz₂T hLw₁)
          (by simp)).differentiableAt (by simp) |>.comp (L z₁ w₁)
          (differentiableAt_const (φ z₁) |>.prodMk differentiableAt_id)
      have hpc := partialWBar_comp_holomorphic b₂ b₁ b (fun _ ↦ φ z₁) (fun _ ↦ L z₁)
        (partialW b₂ γ (coordSqNorm F e₂ he₂)) z₁ w₁ hdp2
      rw [conjWirtingerDeriv_holo_mul (hlinC γ) (hdpW γ)]
      change b₂.repr (fderiv ℂ L z₁ (b₁ c) w₁) γ *
        partialWBar b₁ b (fun _ w' ↦ partialW b₂ γ (coordSqNorm F e₂ he₂) (φ z₁) (L z₁ w'))
          z₁ w₁ = _
      rw [hpc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      rw [← partialW_partialWBar_comm b₂ γ δ hG2_cd, ← metricTensor_apply]
      dsimp [A]; ring
    simp_rw [hterm1, hterm2, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    simp_rw [← mul_add, ← Finset.mul_sum]
  let I₂ := invMetricTensor F e₂ he₂ b₂ (φ z₁) (L z₁ w₁)
  let M₂ := metricTensor F e₂ he₂ b₂ (φ z₁) (L z₁ w₁)
  have hM₂I₂ : M₂ * I₂ = 1 := metricTensor_mul_invMetricTensor hF e₂ he₂ b₂ hz₂T hLw₁
  have hMI_e (γ β : Fin n₂) : (∑ α : Fin n₂, M₂ γ α * I₂ α β) = if γ = β then 1 else 0 :=
    congrArg (fun X : Matrix (Fin n₂) (Fin n₂) ℂ ↦ X γ β) hM₂I₂
  rw [nonlinearConn_apply,
    invMetricTensor_dot_change hF e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hw₁ hz₂ _ _ hwb_z d]
  conv_lhs => simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [nonlinearConn_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by dsimp [B, A, I₂, φ, L, Linv]; ring
  · refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.sum_comm]
    have h1 (γ : Fin n₂) :
        (∑ α : Fin n₂, B d β * (I₂ α β * (b₂.repr (fderiv ℂ L z₁ (b₁ c) w₁) γ * M₂ γ α))) =
        B d β * b₂.repr (fderiv ℂ L z₁ (b₁ c) w₁) γ * (if γ = β then 1 else 0) := by
      have hl :
          (∑ α : Fin n₂, B d β * (I₂ α β * (b₂.repr (fderiv ℂ L z₁ (b₁ c) w₁) γ * M₂ γ α))) =
          B d β * b₂.repr (fderiv ℂ L z₁ (b₁ c) w₁) γ * (∑ α : Fin n₂, M₂ γ α * I₂ α β) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ ↦ by dsimp [B, I₂, M₂]; ring
      rw [hl, hMI_e γ β]
    change (∑ γ : Fin n₂, ∑ α : Fin n₂,
        B d β * (I₂ α β * (b₂.repr (fderiv ℂ L z₁ (b₁ c) w₁) γ * M₂ γ α))) = _
    simp_rw [h1, mul_ite, mul_one, mul_zero]
    simp [B, Linv, L, φ]

/-- Transformation law for the Chern–Finsler linear connection coefficients `Γ^d_{j;c}` under a
holomorphic chart and basis change. -/
theorem chernConnCoeff_change {F : TangentBundle 𝓘(ℂ, E) M → ℝ} (hF : IsComplexFinslerMetric F)
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₁ : ℕ} (b₁ : Module.Basis (Fin n₁) ℂ E)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₂ : ℕ} (b₂ : Module.Basis (Fin n₂) ℂ E)
    {z₁ w₁ : E} (hz₁ : z₁ ∈ e₁.target) (hw₁ : w₁ ≠ 0) (hz₂ : e₁.symm z₁ ∈ e₂.source)
    (d j c : Fin n₁) :
    chernConnCoeff F e₁ he₁ b₁ z₁ w₁ d j c =
      ∑ β : Fin n₂, ∑ α : Fin n₂, ∑ γ : Fin n₂,
        b₁.repr (fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁)) (b₂ β)) d *
          b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ j)) α *
          b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ c)) γ *
          chernConnCoeff F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) β α γ +
      ∑ β : Fin n₂,
        b₁.repr (fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁)) (b₂ β)) d *
          b₂.repr (fderiv ℂ (fderiv ℂ (e₂ ∘ e₁.symm)) z₁ (b₁ c) (b₁ j)) β := by
  let φ := e₂ ∘ e₁.symm
  let L := fderiv ℂ φ
  let Linv := fderiv ℂ (e₁ ∘ e₂.symm)
  have : FiniteDimensional ℂ E := b₁.finiteDimensional_of_finite
  let A : Fin n₂ → Fin n₁ → ℂ := fun α a ↦ b₂.repr (L z₁ (b₁ a)) α
  let B : Fin n₁ → Fin n₂ → ℂ := fun a α ↦ b₁.repr (Linv (e₂ (e₁.symm z₁)) (b₂ α)) a
  have hLw₁ := chartTrans_fderiv_ne_zero e₁ he₁ e₂ he₂ hz₁ hw₁ hz₂
  have hz₂T : e₂ (e₁.symm z₁) ∈ e₂.target := e₂.map_source hz₂
  have hN_ev : (fun w' ↦ nonlinearConn F e₁ he₁ b₁ z₁ w' d c) =ᶠ[𝓝 w₁]
      fun w' ↦ (∑ β : Fin n₂, ∑ γ : Fin n₂, B d β * A γ c *
        nonlinearConn F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (L z₁ w') β γ) +
        ∑ β : Fin n₂, B d β * b₂.repr (fderiv ℂ L z₁ (b₁ c) w') β := by
    filter_upwards [isOpen_ne.mem_nhds hw₁] with w' hw'
    exact nonlinearConn_change hF e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hw' hz₂ d c
  rw [chernConnCoeff_apply, partialW_apply, hN_ev.wirtingerDeriv_eq]
  have hN₂_diff (β γ : Fin n₂) : DifferentiableAt ℝ
      (fun w'' ↦ nonlinearConn F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) w'' β γ) (L z₁ w₁) :=
    (contDiffAt_nonlinearConn_entry hF e₂ he₂ b₂ hz₂T hLw₁ β γ).differentiableAt (by simp) |>.comp
      (L z₁ w₁) (differentiableAt_const _ |>.prodMk differentiableAt_id)
  have hN₂_c (β γ : Fin n₂) : DifferentiableAt ℝ
      (fun w' ↦ nonlinearConn F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (L z₁ w') β γ) w₁ :=
    (hN₂_diff β γ).comp w₁ ((L z₁).differentiableAt.restrictScalars ℝ)
  have hN₂_comp_diff (β γ : Fin n₂) : DifferentiableAt ℝ
      (fun w' ↦ B d β * A γ c *
        nonlinearConn F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (L z₁ w') β γ) w₁ :=
    (hN₂_c β γ).const_mul _
  let ℓ : E →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    (∑ β : Fin n₂, B d β • (b₂.coord β).comp (fderiv ℂ L z₁ (b₁ c)).toLinearMap)
  have hℓ_eq (w' : E) : (∑ β : Fin n₂, B d β * b₂.repr (fderiv ℂ L z₁ (b₁ c) w') β) = ℓ w' := by
    simp [ℓ, Basis.coord_apply, smul_eq_mul]
  simp_rw [hℓ_eq]
  rw [wirtingerDeriv_add_apply
      (DifferentiableAt.fun_sum fun β _ ↦ DifferentiableAt.fun_sum fun γ _ ↦ hN₂_comp_diff β γ)
      (ℓ.differentiableAt.restrictScalars ℝ),
    wirtingerDeriv_clm_apply]
  congr 1
  · rw [wirtingerDeriv_finset_sum Finset.univ
      fun β _ ↦ DifferentiableAt.fun_sum fun γ _ ↦ hN₂_comp_diff β γ]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [wirtingerDeriv_finset_sum Finset.univ fun γ _ ↦ hN₂_comp_diff β γ]
    have hterm (γ : Fin n₂) :
        TauCeti.wirtingerDeriv
          (fun w' ↦ B d β * A γ c *
            nonlinearConn F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (L z₁ w') β γ) w₁ (b₁ j) =
        ∑ α : Fin n₂, B d β * A α j * A γ c *
          chernConnCoeff F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (L z₁ w₁) β α γ := by
      rw [wirtingerDeriv_const_mul _ (hN₂_c β γ)]
      have hpc := partialW_comp_holomorphic b₂ b₁ j (fun _ ↦ e₂ (e₁.symm z₁)) (fun _ ↦ L z₁)
        (fun z' w' ↦ nonlinearConn F e₂ he₂ b₂ z' w' β γ) z₁ w₁ (hN₂_diff β γ)
      rw [← partialW_apply b₁ j
        (fun _ w' ↦ nonlinearConn F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (L z₁ w') β γ) z₁ w₁,
        hpc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [← chernConnCoeff_apply]; dsimp [A, B, L, Linv, φ]; ring
    simp_rw [hterm]
    exact Finset.sum_comm
  · simp [ℓ, Basis.coord_apply, smul_eq_mul, B, Linv, L, φ]

/-- Tensorial transformation law for the horizontal torsion `Γ^d_{j;c} - Γ^d_{c;j}`: the
second-derivative inhomogeneous terms cancel by Schwarz symmetry of `fderiv ℂ (e₂ ∘ e₁.symm)`. -/
theorem chernConnCoeff_sub_change {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₁ : ℕ} (b₁ : Module.Basis (Fin n₁) ℂ E)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₂ : ℕ} (b₂ : Module.Basis (Fin n₂) ℂ E)
    {z₁ w₁ : E} (hz₁ : z₁ ∈ e₁.target) (hw₁ : w₁ ≠ 0) (hz₂ : e₁.symm z₁ ∈ e₂.source)
    (d j c : Fin n₁) :
    chernConnCoeff F e₁ he₁ b₁ z₁ w₁ d j c - chernConnCoeff F e₁ he₁ b₁ z₁ w₁ d c j =
      ∑ β : Fin n₂, ∑ α : Fin n₂, ∑ γ : Fin n₂,
        b₁.repr (fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁)) (b₂ β)) d *
          b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ j)) α *
          b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ c)) γ *
          (chernConnCoeff F e₂ he₂ b₂ (e₂ (e₁.symm z₁))
              (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) β α γ -
            chernConnCoeff F e₂ he₂ b₂ (e₂ (e₁.symm z₁))
              (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) β γ α) := by
  have hsymm : fderiv ℂ (fderiv ℂ (e₂ ∘ e₁.symm)) z₁ (b₁ c) (b₁ j) =
      fderiv ℂ (fderiv ℂ (e₂ ∘ e₁.symm)) z₁ (b₁ j) (b₁ c) :=
    ((chartTrans_contDiffAt e₁ he₁ e₂ he₂ hz₁ hz₂).of_le
      (m := 2) (by simp)).isSymmSndFDerivAt (by simp) (b₁ c) (b₁ j)
  rw [chernConnCoeff_change hF e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hw₁ hz₂ d j c,
    chernConnCoeff_change hF e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hw₁ hz₂ d c j, hsymm,
    add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  nth_rw 2 [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun γ _ ↦ by ring

end ConnectionChange

/-! ### 5. Pointwise Chart and Basis Reduction Criteria for Special Finsler Classes -/

section PointwiseCriteria

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- **Pointwise single-chart/basis criterion for complex Berwald metrics.**
If at every point `x : M` there exist a holomorphic chart `(eₓ, heₓ)` around `x` and a basis `bₓ`
in which `Γ^i_{j;k}(eₓ x, w)` is independent of `w ≠ 0`, then `F` is globally complex Berwald across
all holomorphic charts and bases. -/
theorem isComplexBerwald_of_at_each_point {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (hpt : ∀ x : M, ∃ (eₓ : OpenPartialHomeomorph M E)
      (heₓ : eₓ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (_ : x ∈ eₓ.source)
      (nₓ : ℕ) (bₓ : Module.Basis (Fin nₓ) ℂ E),
      ∀ {w₁ w₂ : E}, w₁ ≠ 0 → w₂ ≠ 0 → ∀ i j k : Fin nₓ,
        chernConnCoeff F eₓ heₓ bₓ (eₓ x) w₁ i j k =
          chernConnCoeff F eₓ heₓ bₓ (eₓ x) w₂ i j k) :
    IsComplexBerwald F := by
  rw [isComplexBerwald_iff]
  intro e he n b z w₁ w₂ hz hw₁ hw₂ d j c
  obtain ⟨eₓ, heₓ, hx, nₓ, bₓ, h₀⟩ := hpt (e.symm z)
  have hLw₁ := chartTrans_fderiv_ne_zero e he eₓ heₓ hz hw₁ hx
  have hLw₂ := chartTrans_fderiv_ne_zero e he eₓ heₓ hz hw₂ hx
  rw [chernConnCoeff_change hF e he b eₓ heₓ bₓ hz hw₁ hx d j c,
    chernConnCoeff_change hF e he b eₓ heₓ bₓ hz hw₂ hx d j c]
  congr 1
  refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦
    Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [h₀ hLw₁ hLw₂ β α γ]

/-- **Pointwise single-chart/basis criterion for strongly Kähler metrics.**
If at every point `x : M` there exist a holomorphic chart `(eₓ, heₓ)` around `x` and a basis `bₓ`
in which `Γ^i_{j;k}(eₓ x, w) - Γ^i_{k;j}(eₓ x, w) = 0` for all `w ≠ 0`, then `F` is globally
strongly Kähler across all holomorphic charts and bases. -/
theorem isStronglyKahler_of_at_each_point {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (hpt : ∀ x : M, ∃ (eₓ : OpenPartialHomeomorph M E)
      (heₓ : eₓ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (_ : x ∈ eₓ.source)
      (nₓ : ℕ) (bₓ : Module.Basis (Fin nₓ) ℂ E),
      ∀ {w : E}, w ≠ 0 → ∀ i j k : Fin nₓ,
        chernConnCoeff F eₓ heₓ bₓ (eₓ x) w i j k -
          chernConnCoeff F eₓ heₓ bₓ (eₓ x) w i k j = 0) :
    IsStronglyKahler F := by
  rw [isStronglyKahler_iff]
  intro e he n b z w hz hw d j c
  obtain ⟨eₓ, heₓ, hx, nₓ, bₓ, h₀⟩ := hpt (e.symm z)
  have hLw := chartTrans_fderiv_ne_zero e he eₓ heₓ hz hw hx
  rw [chernConnCoeff_sub_change hF e he b eₓ heₓ bₓ hz hw hx d j c]
  refine Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun α _ ↦
    Finset.sum_eq_zero fun γ _ ↦ ?_
  rw [h₀ hLw β α γ, mul_zero]

private theorem sum_repr_mul_chernConnCoeff_sub_change {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₁ : ℕ} (b₁ : Module.Basis (Fin n₁) ℂ E)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₂ : ℕ} (b₂ : Module.Basis (Fin n₂) ℂ E)
    {z₁ w₁ : E} (hz₁ : z₁ ∈ e₁.target) (hw₁ : w₁ ≠ 0) (hz₂ : e₁.symm z₁ ∈ e₂.source)
    (i j : Fin n₁) :
    ∑ k : Fin n₁, b₁.repr w₁ k *
        (chernConnCoeff F e₁ he₁ b₁ z₁ w₁ i j k - chernConnCoeff F e₁ he₁ b₁ z₁ w₁ i k j) =
      ∑ β : Fin n₂, ∑ α : Fin n₂,
        b₁.repr (fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁)) (b₂ β)) i *
          b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ j)) α *
          ∑ γ : Fin n₂, b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) γ *
            (chernConnCoeff F e₂ he₂ b₂ (e₂ (e₁.symm z₁))
                (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) β α γ -
              chernConnCoeff F e₂ he₂ b₂ (e₂ (e₁.symm z₁))
                (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) β γ α) := by
  let L₁ := fderiv ℂ (e₂ ∘ e₁.symm) z₁
  have hw₂ (γ : Fin n₂) : ∑ k : Fin n₁, b₂.repr (L₁ (b₁ k)) γ * b₁.repr w₁ k =
      b₂.repr (L₁ w₁) γ := sum_repr_fderiv_apply b₁ b₂ L₁ w₁ γ
  simp_rw [chernConnCoeff_sub_change hF e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hw₁ hz₂ i j _, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [← hw₂ γ, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp [L₁]; ring

/-- **Pointwise single-chart/basis criterion for Kähler Finsler metrics.**
If at every point `x : M` there exist a holomorphic chart `(eₓ, heₓ)` around `x` and a basis `bₓ`
in which `∑ k, w^k (Γ^i_{j;k}(eₓ x, w) - Γ^i_{k;j}(eₓ x, w)) = 0` for all `w ≠ 0`, then `F` is
globally Kähler across all holomorphic charts and bases. -/
theorem isKahler_of_at_each_point {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (hpt : ∀ x : M, ∃ (eₓ : OpenPartialHomeomorph M E)
      (heₓ : eₓ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (_ : x ∈ eₓ.source)
      (nₓ : ℕ) (bₓ : Module.Basis (Fin nₓ) ℂ E),
      ∀ {w : E}, w ≠ 0 → ∀ i j : Fin nₓ,
        ∑ k : Fin nₓ, bₓ.repr w k *
          (chernConnCoeff F eₓ heₓ bₓ (eₓ x) w i j k -
            chernConnCoeff F eₓ heₓ bₓ (eₓ x) w i k j) = 0) :
    IsKahler F := by
  rw [isKahler_iff]
  intro e he n b z w hz hw i j
  obtain ⟨eₓ, heₓ, hx, nₓ, bₓ, h₀⟩ := hpt (e.symm z)
  have hLw := chartTrans_fderiv_ne_zero e he eₓ heₓ hz hw hx
  rw [sum_repr_mul_chernConnCoeff_sub_change hF e he b eₓ heₓ bₓ hz hw hx i j]
  refine Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
  rw [h₀ hLw β α, mul_zero]

/-- **Pointwise single-chart/basis criterion for weakly Kähler Finsler metrics.**
If at every point `x : M` there exist a holomorphic chart `(eₓ, heₓ)` around `x` and a basis `bₓ`
in which `∑ i k, w^k (Γ^i_{j;k}(eₓ x, w) - Γ^i_{k;j}(eₓ x, w)) (∂G / ∂w^i)(eₓ x, w) = 0` for all
`w ≠ 0`, then `F` is globally weakly Kähler across all holomorphic charts and bases. -/
theorem isWeaklyKahler_of_at_each_point {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (hpt : ∀ x : M, ∃ (eₓ : OpenPartialHomeomorph M E)
      (heₓ : eₓ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (_ : x ∈ eₓ.source)
      (nₓ : ℕ) (bₓ : Module.Basis (Fin nₓ) ℂ E),
      ∀ {w : E}, w ≠ 0 → ∀ j : Fin nₓ,
        ∑ i : Fin nₓ, ∑ k : Fin nₓ, bₓ.repr w k *
          (chernConnCoeff F eₓ heₓ bₓ (eₓ x) w i j k -
            chernConnCoeff F eₓ heₓ bₓ (eₓ x) w i k j) *
          partialW bₓ i (coordSqNorm F eₓ heₓ) (eₓ x) w = 0) :
    IsWeaklyKahler F := by
  rw [isWeaklyKahler_iff]
  intro e he n b z w hz hw j
  obtain ⟨eₓ, heₓ, hx, nₓ, bₓ, h₀⟩ := hpt (e.symm z)
  have hLw := chartTrans_fderiv_ne_zero e he eₓ heₓ hz hw hx
  have hAB := chartTrans_sum_mul_inv e he b eₓ heₓ bₓ hz hx
  let A : Fin nₓ → Fin n → ℂ := fun α a ↦ bₓ.repr (fderiv ℂ (eₓ ∘ e.symm) z (b a)) α
  let B : Fin n → Fin nₓ → ℂ := fun a α ↦ b.repr (fderiv ℂ (e ∘ eₓ.symm) (eₓ (e.symm z)) (bₓ α)) a
  let S : Fin nₓ → Fin nₓ → ℂ := fun β α ↦
    ∑ γ : Fin nₓ, bₓ.repr (fderiv ℂ (eₓ ∘ e.symm) z w) γ *
      (chernConnCoeff F eₓ heₓ bₓ (eₓ (e.symm z)) (fderiv ℂ (eₓ ∘ e.symm) z w) β α γ -
        chernConnCoeff F eₓ heₓ bₓ (eₓ (e.symm z)) (fderiv ℂ (eₓ ∘ e.symm) z w) β γ α)
  let Gw₂ : Fin nₓ → ℂ := fun δ ↦
    partialW bₓ δ (coordSqNorm F eₓ heₓ) (eₓ (e.symm z)) (fderiv ℂ (eₓ ∘ e.symm) z w)
  have hstep (i : Fin n) :
      (∑ k : Fin n, b.repr w k *
        (chernConnCoeff F e he b z w i j k - chernConnCoeff F e he b z w i k j) *
        partialW b i (coordSqNorm F e he) z w) =
      ∑ α : Fin nₓ, A α j *
        ((∑ β : Fin nₓ, B i β * S β α) * ∑ δ : Fin nₓ, A δ i * Gw₂ δ) := by
    rw [← Finset.sum_mul,
      sum_repr_mul_chernConnCoeff_sub_change hF e he b eₓ heₓ bₓ hz hw hx i j,
      partialW_coordSqNorm_change hF e he b eₓ heₓ bₓ hz hw hx i]
    have hin : (∑ β : Fin nₓ, ∑ α : Fin nₓ, B i β * A α j * S β α) =
        ∑ α : Fin nₓ, A α j * ∑ β : Fin nₓ, B i β * S β α := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ ↦ by ring
    rw [hin, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  rw [← Finset.mul_sum]
  have hinner :
      (∑ i : Fin n, (∑ β : Fin nₓ, B i β * S β α) * ∑ δ : Fin nₓ, A δ i * Gw₂ δ) =
      ∑ β : Fin nₓ, S β α * Gw₂ β := by
    calc ∑ i : Fin n, (∑ β : Fin nₓ, B i β * S β α) * ∑ δ : Fin nₓ, A δ i * Gw₂ δ
      _ = ∑ i : Fin n, ∑ β : Fin nₓ, ∑ δ : Fin nₓ,
            (B i β * S β α) * (A δ i * Gw₂ δ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun β _ ↦ Finset.mul_sum _ _ _
      _ = ∑ β : Fin nₓ, ∑ δ : Fin nₓ,
            (∑ i : Fin n, A δ i * B i β) * (S β α * Gw₂ δ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun δ _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ β : Fin nₓ, S β α * Gw₂ β := by
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          simp_rw [show ∀ δ : Fin nₓ, (∑ i : Fin n, A δ i * B i β) =
            if δ = β then 1 else 0 from fun δ ↦ hAB δ β, ite_mul, one_mul, zero_mul]
          simp
  have h₀' : ∑ β : Fin nₓ, S β α * Gw₂ β = 0 := by
    simpa only [S, Gw₂, Finset.sum_mul] using h₀ hLw α
  rw [hinner, h₀', mul_zero]

end PointwiseCriteria

end ComplexFinsler
