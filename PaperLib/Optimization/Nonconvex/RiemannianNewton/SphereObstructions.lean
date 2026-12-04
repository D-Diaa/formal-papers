/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Nonconvex.RiemannianNewton.Basic
public import PaperLib.Optimization.Nonconvex.RiemannianNewton.SphereCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Sphere.Connected

/-!
# Dimensional Rank Bounds and Topological Hessian Obstructions on $S^n$

Global rank bounds, topological obstructions, and boundary sharpness witnesses for Riemannian
Hessians on the round unit $n$-sphere $S^n \subset E$ ($\dim E = n + 1$):

1. **Global rank bounds (`PaperLib.Optimization`)**: any lifted extrinsic spherical Hessian operator
   `(sphereTangentProj p).comp H` has rank at most `n < n + 1`
   (`PaperLib.Optimization.rank_extrinsicSphereHessian_le`,
   `PaperLib.Optimization.rank_extrinsicSphereHessian_lt_euclideanSpace`) and is never bijective on
   `E` (`PaperLib.Optimization.not_bijective_extrinsicSphereHessian`); similarly, the intrinsic
   Riemannian Hessian operator `mhessianOp (𝓡 n) f p` has rank at most `n`
   (`PaperLib.Optimization.rank_mhessianOp_sphere_le`).
2. **Topological obstructions on connected spheres ($n \ge 1$) (`PaperLib.Optimization`)**:
   - `PaperLib.Optimization.not_forall_bijective_mhessianOp_sphere`: no `C²` function on `S^n`
     (`NeZero n`) can have a bijective Riemannian Hessian operator at every point (proved via
     openness and closedness of the positive-definite Hessian locus in chart-local frames,
     compactness extremum sign separation, and connectedness of `S^n`).
   - `PaperLib.Optimization.eq_const_of_hessian_nonneg_sphere` and
     `PaperLib.Optimization.eq_const_of_hessian_nonpos_sphere`: any `C²` function on `S^n`
     (`NeZero n`) whose Riemannian Hessian is globally positive or negative semidefinite is
     constant (proved via `2π`-periodicity along great-circle geodesics).
   - `PaperLib.Optimization.not_forall_uniform_definite_hessian_sphere`: no `C²` function on
     `S^n` (`NeZero n`) can have a globally positive-semidefinite Hessian with a strict positive
     point or a globally negative-semidefinite Hessian with a strict negative point.

## Main declarations

- `PaperLib.Optimization.rank_extrinsicSphereHessian_le`
- `PaperLib.Optimization.rank_extrinsicSphereHessian_lt_euclideanSpace`
- `PaperLib.Optimization.not_bijective_extrinsicSphereHessian`
- `PaperLib.Optimization.rank_mhessianOp_sphere_le`
- `PaperLib.Optimization.not_forall_bijective_mhessianOp_sphere`
- `PaperLib.Optimization.eq_const_of_hessian_nonneg_sphere`
- `PaperLib.Optimization.eq_const_of_hessian_nonpos_sphere`
- `PaperLib.Optimization.not_forall_uniform_definite_hessian_sphere`
-/

public section

open Bundle CovariantDerivative Filter Manifold Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff Gradient InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

noncomputable section

namespace PaperLib.Optimization

/-! ### 1. Global Rank Bounds for Extrinsic and Intrinsic Spherical Hessians -/

section RankBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

/-- **Global rank bound for lifted extrinsic spherical Hessians**:
for any `p : Metric.sphere (0 : E) 1` and any `H : E →L[ℝ] E`,
`Module.finrank ℝ (LinearMap.range ((sphereTangentProj (p : E)).comp H).toLinearMap) ≤ n`. -/
theorem rank_extrinsicSphereHessian_le (p : Metric.sphere (0 : E) 1) (H : E →L[ℝ] E) :
    Module.finrank ℝ (LinearMap.range ((sphereTangentProj (p : E)).comp H).toLinearMap) ≤ n := by
  have hdim_pos : 0 < Module.finrank ℝ E := by
    rw [(Fact.out : Module.finrank ℝ E = n + 1)]; exact Nat.succ_pos n
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos hdim_pos
  have hp_norm : ‖(p : E)‖ = 1 := norm_eq_of_mem_sphere p
  have hle_proj :
      LinearMap.range ((sphereTangentProj (p : E)).comp H).toLinearMap ≤
        LinearMap.range (sphereTangentProj (p : E)).toLinearMap :=
    LinearMap.range_comp_le_range H.toLinearMap (sphereTangentProj (p : E)).toLinearMap
  have hle_orth :
      LinearMap.range (sphereTangentProj (p : E)).toLinearMap ≤ (ℝ ∙ (p : E))ᗮ := by
    rintro _ ⟨v, rfl⟩; exact sphereTangentProj_mem_orthogonal hp_norm v
  have horth_dim : Module.finrank ℝ (ℝ ∙ (p : E))ᗮ = n :=
    Submodule.finrank_orthogonal_span_singleton (n := n) (ne_zero_of_mem_sphere one_ne_zero p)
  exact (Submodule.finrank_mono (hle_proj.trans hle_orth)).trans_eq horth_dim

/-- On `EuclideanSpace ℝ (Fin (n + 1))`, any operator `(sphereTangentProj p).comp H` has rank
strictly less than `n + 1`. -/
theorem rank_extrinsicSphereHessian_lt_euclideanSpace
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (H : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    Module.finrank ℝ (LinearMap.range
      ((sphereTangentProj (p : EuclideanSpace ℝ (Fin (n + 1)))).comp H).toLinearMap) < n + 1 := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact Nat.lt_succ_of_le (rank_extrinsicSphereHessian_le p H)

/-- Global rank bound for the intrinsic Riemannian Hessian operator `mhessianOp (𝓡 n) f p` on
`S^n`. -/
theorem rank_mhessianOp_sphere_le (f : Metric.sphere (0 : E) 1 → ℝ)
    (p : Metric.sphere (0 : E) 1) :
    Module.finrank ℝ
      (LinearMap.range (PaperLib.Optimization.RiemannianNewton.mhessianOp (𝓡 n) f p).toLinearMap) ≤
        n := by
  have hdim_pos : 0 < Module.finrank ℝ E := by
    rw [(Fact.out : Module.finrank ℝ E = n + 1)]; exact Nat.succ_pos n
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos hdim_pos
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) p) :=
    (TauCeti.sphereTangentEquiv (n := n) p).symm.toLinearEquiv.finiteDimensional
  exact (Submodule.finrank_le _).trans_eq (PaperLib.Optimization.finrank_tangentSpace_sphere p)

end RankBounds

section ExtrinsicNonBijective

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- No lifted extrinsic spherical operator `(sphereTangentProj (p : E)).comp H` is bijective on
a real inner product space `E`. -/
theorem not_bijective_extrinsicSphereHessian (p : Metric.sphere (0 : E) 1) (H : E →L[ℝ] E) :
    ¬ Function.Bijective ((sphereTangentProj (p : E)).comp H) := by
  intro hbij
  have hp_norm : ‖(p : E)‖ = 1 := norm_eq_of_mem_sphere p
  obtain ⟨v, hv⟩ := hbij.surjective (p : E)
  have h0 : inner ℝ (p : E) (sphereTangentProj (p : E) (H v)) = 0 :=
    inner_self_sphereTangentProj hp_norm (H v)
  rw [ContinuousLinearMap.comp_apply] at hv
  rw [hv, real_inner_self_eq_norm_sq, hp_norm, one_pow] at h0
  exact one_ne_zero h0

end ExtrinsicNonBijective

/-! ### 2. Topological Obstructions on Connected Spheres ($n \ge 1$) -/

private lemma exists_neg_inner_of_isSymmetric_injective_not_pos
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {T : V →L[ℝ] V} (hT : T.toLinearMap.IsSymmetric) (hinj : Function.Injective T)
    (hnot : ¬ ∀ v : V, v ≠ 0 → 0 < inner ℝ (T v) v) :
    ∃ w : V, inner ℝ (T w) w < 0 := by
  by_contra hall
  push Not at hall hnot
  obtain ⟨v, hv0, hv_le⟩ := hnot
  have hv_eq : inner ℝ (T v) v = 0 := le_antisymm hv_le (hall v)
  have hTv0 : T v ≠ 0 := fun h ↦ hv0 (hinj (h.trans (map_zero T).symm))
  have hTv4_pos : 0 < ‖T v‖ ^ 4 := pow_pos (norm_pos_iff.mpr hTv0) 4
  have hden_pos : 0 < inner ℝ (T (T v)) (T v) + 1 := by linarith [hall (T v)]
  let t : ℝ := -(‖T v‖ ^ 2) / (inner ℝ (T (T v)) (T v) + 1)
  have hquad : 0 ≤ inner ℝ (T (v + t • T v)) (v + t • T v) := hall (v + t • T v)
  have hexp : inner ℝ (T (v + t • T v)) (v + t • T v) =
      inner ℝ (T v) v + 2 * t * ‖T v‖ ^ 2 + t ^ 2 * inner ℝ (T (T v)) (T v) := by
    have hsym : inner ℝ (T (T v)) v = inner ℝ (T v) (T v) := hT (T v) v
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, hsym, real_inner_self_eq_norm_sq]
    ring
  rw [hexp, hv_eq, zero_add] at hquad
  have hneg : 2 * t * ‖T v‖ ^ 2 + t ^ 2 * inner ℝ (T (T v)) (T v) < 0 := by
    have hcalc : 2 * t * ‖T v‖ ^ 2 + t ^ 2 * inner ℝ (T (T v)) (T v) =
        -(‖T v‖ ^ 4 * (inner ℝ (T (T v)) (T v) + 2)) /
          (inner ℝ (T (T v)) (T v) + 1) ^ 2 := by
      dsimp [t]; field_simp [hden_pos.ne']; ring
    rw [hcalc, div_neg_iff]
    refine Or.inr ⟨neg_neg_of_pos (mul_pos hTv4_pos (by linarith [hall (T v)])),
      sq_pos_of_pos hden_pos⟩
  linarith

private lemma sphereGreatCircle_periodic
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p q : Metric.sphere (0 : E) 1) (hpq : inner ℝ (p : E) (q : E) = 0) :
    Function.Periodic (TauCeti.sphereGreatCircle (E := E) p q hpq) (2 * Real.pi) := by
  intro t
  exact Subtype.ext (by simp [Real.cos_add_two_pi, Real.sin_add_two_pi])

section TopologicalObstructions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

private lemma hessian_sum_smul
    (f : Metric.sphere (0 : E) 1 → ℝ) (y : Metric.sphere (0 : E) 1)
    (c : Fin n → ℝ) (v : Fin n → TangentSpace (𝓡 n) y) :
    TauCeti.Manifold.hessian (𝓡 n) f y (∑ i : Fin n, c i • v i) (∑ i : Fin n, c i • v i) =
      ∑ i : Fin n, ∑ j : Fin n,
        c i * c j * TauCeti.Manifold.hessian (𝓡 n) f y (v i) (v j) := by
  rw [← PaperLib.Optimization.RiemannianNewton.inner_mhessianOp, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, real_inner_smul_left, real_inner_smul_right,
    PaperLib.Optimization.RiemannianNewton.inner_mhessianOp]
  ring

private lemma continuousOn_hessian_chartLocalFrame
    {f : Metric.sphere (0 : E) 1 → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f)
    (p₀ : Metric.sphere (0 : E) 1) (i j : Fin n) :
    ContinuousOn
      (fun y : Metric.sphere (0 : E) 1 ↦
        TauCeti.Manifold.hessian (𝓡 n) f y
          (Riemannian.Tensor.chartLocalFrame (I := 𝓡 n) p₀ ⟨i.1, by simp⟩ y)
          (Riemannian.Tensor.chartLocalFrame (I := 𝓡 n) p₀ ⟨j.1, by simp⟩ y))
      (chartAt (EuclideanSpace ℝ (Fin n)) p₀).source := by
  let _ : IsManifold (𝓡 n) ((1 : ℕ∞ω) + 1) (Metric.sphere (0 : E) 1) := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold (𝓡 n) 2 _)
  let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (fun x : Metric.sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.of_le (le_top : (1 : ℕ∞ω) ≤ ω)
  have hG : ContMDiff (𝓡 n) (𝓡 n).tangent 1
      (fun y : Metric.sphere (0 : E) 1 ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y
        (mgradient (𝓡 n) f y)) :=
    TauCeti.Manifold.contMDiff_mgradient (by simpa only [one_add_one_eq_two] using hf)
  have hcov : ContMDiffCovariantDerivativeOn (EuclideanSpace ℝ (Fin n)) 0
      (leviCivitaConnection (𝓡 n) (Metric.sphere (0 : E) 1)).toFun Set.univ :=
    CovariantDerivative.contMDiffCovariantDerivativeOn_leviCivitaConnection (m := ω) (k := ω)
      isOpen_univ le_top le_top
  have hhom := (hcov.contMDiff (hG.of_le (by simp)).contMDiffOn).mono
    (Set.subset_univ (chartAt (EuclideanSpace ℝ (Fin n)) p₀).source)
  let i' : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨i.1, by simp⟩
  let j' : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨j.1, by simp⟩
  have hfi : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 0
      (fun y : Metric.sphere (0 : E) 1 ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y
        (Riemannian.Tensor.chartLocalFrame (I := 𝓡 n) p₀ i' y))
      (chartAt (EuclideanSpace ℝ (Fin n)) p₀).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using
      (Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := 𝓡 n) (n := 0) p₀ i')
  have hfj : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 0
      (fun y : Metric.sphere (0 : E) 1 ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y
        (Riemannian.Tensor.chartLocalFrame (I := 𝓡 n) p₀ j' y))
      (chartAt (EuclideanSpace ℝ (Fin n)) p₀).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using
      (Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := 𝓡 n) (n := 0) p₀ j')
  have hinner := ContMDiffOn.inner_bundle (IB := 𝓡 n) (F := EuclideanSpace ℝ (Fin n))
    (E := fun y : Metric.sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) y)
    (b := id) (hhom.clm_bundle_apply hfi) hfj
  simpa only [TauCeti.Manifold.hessian_def] using hinner.continuousOn

private lemma sum_chartLocalFrame_repr (p₀ y : Metric.sphere (0 : E) 1)
    (hy_src : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p₀).source) (v : TangentSpace (𝓡 n) y) :
    (∑ i : Fin n,
        ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) p₀).basisAt
          (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))
          (by simpa only [TangentBundle.trivializationAt_baseSet] using hy_src)).repr v
          ⟨i.1, by simp⟩ •
        Riemannian.Tensor.chartLocalFrame (I := 𝓡 n) p₀ ⟨i.1, by simp⟩ y) = v := by
  let b := (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) p₀).basisAt
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hy_src)
  refine (Finset.sum_bij (fun i _ ↦ (⟨i.1, by simp⟩ :
        Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i _ ↦ ⟨⟨i.1, by simpa using i.2⟩, Finset.mem_univ _, by ext; rfl⟩)
      fun i _ ↦ ?_).trans (b.sum_repr v)
  rw [Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source p₀ hy_src]

/-- **No globally invertible Riemannian Hessian on $S^n$ ($n \ge 1$)**:
on a connected unit sphere (`NeZero n`), no `C²` function `f : Metric.sphere (0 : E) 1 → ℝ` can
have a bijective Riemannian Hessian operator `mhessianOp (𝓡 n) f p` at every point `p`. -/
theorem not_forall_bijective_mhessianOp_sphere [NeZero n]
    (f : Metric.sphere (0 : E) 1 → ℝ) (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) :
    ¬ ∀ p : Metric.sphere (0 : E) 1,
      Function.Bijective (PaperLib.Optimization.RiemannianNewton.mhessianOp (𝓡 n) f p) := by
  intro hbij
  have hdim_pos : 0 < Module.finrank ℝ E := by
    rw [(Fact.out : Module.finrank ℝ E = n + 1)]; exact Nat.succ_pos n
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos hdim_pos
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hdim_pos
  have : CompactSpace (Metric.sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have : Nonempty (Metric.sphere (0 : E) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  let U : Set (Metric.sphere (0 : E) 1) :=
    {p | ∀ v : TangentSpace (𝓡 n) p, v ≠ 0 → 0 < TauCeti.Manifold.hessian (𝓡 n) f p v v}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]; intro p₀ hp₀
    let e : Fin n → ∀ y : Metric.sphere (0 : E) 1, TangentSpace (𝓡 n) y := fun i y ↦
      Riemannian.Tensor.chartLocalFrame (I := 𝓡 n) p₀ ⟨i.1, by simp⟩ y
    let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
    let Φ : Metric.sphere (0 : E) 1 → EuclideanSpace ℝ (Fin n) → ℝ := fun y c ↦
      TauCeti.Manifold.hessian (𝓡 n) f y (∑ i : Fin n, c i • e i y) (∑ i : Fin n, c i • e i y)
    have hΦ_exp : ∀ y (c : EuclideanSpace ℝ (Fin n)),
        Φ y c = ∑ i : Fin n, ∑ j : Fin n,
          c i * c j * TauCeti.Manifold.hessian (𝓡 n) f y (e i y) (e j y) :=
      fun y c ↦ hessian_sum_smul f y (fun i ↦ c i) (fun i ↦ e i y)
    have hΦ0_cont : Continuous (Φ p₀) := by rw [funext (hΦ_exp p₀)]; fun_prop
    obtain ⟨c₀, hc₀S, hc₀_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.2 zero_le_one) hΦ0_cont.continuousOn
    let b₀ := (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) p₀).basisAt
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))
      (by simpa only [TangentBundle.trivializationAt_baseSet] using
        mem_chart_source (EuclideanSpace ℝ (Fin n)) p₀)
    have he₀ : ∀ i : Fin n, e i p₀ = b₀ ⟨i.1, by simp⟩ := fun i ↦
      Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source p₀
        (mem_chart_source (EuclideanSpace ℝ (Fin n)) p₀) _
    have hm₀_pos : 0 < Φ p₀ c₀ := by
      refine hp₀ _ fun hsum0 ↦ ?_
      have hc₀_ne : c₀ ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hc₀S]; exact one_ne_zero)
      obtain ⟨k, hk⟩ : ∃ k : Fin n, c₀ k ≠ 0 := by
        by_contra h; push Not at h
        exact hc₀_ne (WithLp.equiv 2 (Fin n → ℝ) |>.injective (funext h))
      let k' : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨k.1, by simp⟩
      have hcoord : b₀.repr (∑ i : Fin n, c₀ i • e i p₀) k' = c₀ k := by
        change Finsupp.lapply (R := ℝ) k' (b₀.repr (∑ i : Fin n, c₀ i • e i p₀)) = c₀ k
        rw [map_sum, map_sum]
        simp_rw [Finsupp.lapply_apply, he₀, map_smul, Basis.repr_self, Finsupp.smul_single,
          smul_eq_mul, mul_one, Finsupp.single_apply]
        rw [Finset.sum_eq_single k]
        · simp [k']
        · intro i _ hik
          have hne : (⟨i.1, by simp⟩ :
              Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) ≠ k' :=
            fun h ↦ hik (Fin.ext (Fin.mk.inj h))
          simp [hne]
        · intro hk_mem; exact absurd (Finset.mem_univ k) hk_mem
      rw [hsum0, map_zero, Finsupp.zero_apply] at hcoord; exact hk hcoord.symm
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    let ε : ℝ := Φ p₀ c₀ / (2 * (n : ℝ) ^ 2)
    have hε_pos : 0 < ε := div_pos hm₀_pos (mul_pos zero_lt_two (sq_pos_of_ne_zero hn_ne))
    have hfin : ∀ᶠ y in 𝓝 p₀, ∀ i j : Fin n,
        |TauCeti.Manifold.hessian (𝓡 n) f y (e i y) (e j y) -
          TauCeti.Manifold.hessian (𝓡 n) f p₀ (e i p₀) (e j p₀)| < ε :=
      Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦
        (Metric.tendsto_nhds.mp ((continuousOn_hessian_chartLocalFrame hf p₀ i j).continuousAt
          ((chartAt (EuclideanSpace ℝ (Fin n)) p₀).open_source.mem_nhds
            (mem_chart_source (EuclideanSpace ℝ (Fin n)) p₀))).tendsto) ε hε_pos
    filter_upwards [(chartAt (EuclideanSpace ℝ (Fin n)) p₀).open_source.mem_nhds
      (mem_chart_source (EuclideanSpace ℝ (Fin n)) p₀), hfin] with y hy_src hy_bound v hv0
    let by_basis := (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) p₀).basisAt
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hy_src)
    let a : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i : Fin n ↦
      by_basis.repr v ⟨i.1, by simp⟩
    have hv_exp : v = ∑ i : Fin n, a i • e i y := (sum_chartLocalFrame_repr p₀ y hy_src v).symm
    have ha_norm_pos : 0 < ‖a‖ :=
      norm_pos_iff.mpr fun ha0 ↦ hv0 (by rw [hv_exp, ha0]; simp)
    let c : EuclideanSpace ℝ (Fin n) := ‖a‖⁻¹ • a
    have hcS : c ∈ S := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ ha_norm_pos.ne']
    have hc_coord : ∀ i : Fin n, |c i| ≤ 1 := fun i ↦
      (PiLp.norm_apply_le c i).trans_eq (mem_sphere_zero_iff_norm.mp hcS)
    have hdiff : |Φ y c - Φ p₀ c| ≤ Φ p₀ c₀ / 2 := by
      rw [hΦ_exp y c, hΦ_exp p₀ c, ← Finset.sum_sub_distrib]
      calc |∑ i : Fin n, (∑ j : Fin n,
              c i * c j * TauCeti.Manifold.hessian (𝓡 n) f y (e i y) (e j y) -
            ∑ j : Fin n,
              c i * c j * TauCeti.Manifold.hessian (𝓡 n) f p₀ (e i p₀) (e j p₀))|
          ≤ ∑ i : Fin n, ∑ j : Fin n,
              |c i * c j * (TauCeti.Manifold.hessian (𝓡 n) f y (e i y) (e j y) -
                TauCeti.Manifold.hessian (𝓡 n) f p₀ (e i p₀) (e j p₀))| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
            rw [← Finset.sum_sub_distrib]
            refine (le_of_eq (congrArg abs (Finset.sum_congr rfl fun j _ ↦ by ring))).trans
              (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ε := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul]
            calc |c i| * |c j| *
                  |TauCeti.Manifold.hessian (𝓡 n) f y (e i y) (e j y) -
                    TauCeti.Manifold.hessian (𝓡 n) f p₀ (e i p₀) (e j p₀)|
                ≤ 1 * 1 * ε := by gcongr; exacts [hc_coord i, hc_coord j, (hy_bound i j).le]
              _ = ε := by ring
        _ = Φ p₀ c₀ / 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ε]
            field_simp [hn_ne]
    have hΦyc_pos : 0 < Φ y c := by
      have hmin : Φ p₀ c₀ ≤ Φ p₀ c := hc₀_min hcS
      linarith [(abs_sub_le_iff.mp hdiff).2]
    have hv_scale : v = ‖a‖ • ∑ i : Fin n, c i • e i y := by
      rw [hv_exp, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [c, PiLp.smul_apply, smul_eq_mul, smul_smul]
      rw [← mul_assoc, mul_inv_cancel₀ ha_norm_pos.ne', one_mul]
    rw [hv_scale, ← PaperLib.Optimization.RiemannianNewton.inner_mhessianOp, map_smul,
      real_inner_smul_left, real_inner_smul_right,
      PaperLib.Optimization.RiemannianNewton.inner_mhessianOp]
    exact mul_pos ha_norm_pos (mul_pos ha_norm_pos hΦyc_pos)
  have hU_closed : IsClosed U := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro p₀ hp₀
    have hp₀' : ¬ ∀ v : TangentSpace (𝓡 n) p₀, v ≠ 0 →
        0 < inner ℝ (PaperLib.Optimization.RiemannianNewton.mhessianOp (𝓡 n) f p₀ v) v := by
      simpa only [U, Set.mem_compl_iff, Set.mem_ofPred_eq,
        PaperLib.Optimization.RiemannianNewton.inner_mhessianOp] using hp₀
    obtain ⟨w₀, hw₀_neg⟩ := exists_neg_inner_of_isSymmetric_injective_not_pos
      (PaperLib.Optimization.RiemannianNewton.isSymmetric_mhessianOp hf.contMDiffAt)
      (hbij p₀).injective hp₀'
    rw [PaperLib.Optimization.RiemannianNewton.inner_mhessianOp] at hw₀_neg
    have hp₀_src : p₀ ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p₀).source :=
      mem_chart_source (EuclideanSpace ℝ (Fin n)) p₀
    let b₀ := (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) p₀).basisAt
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hp₀_src)
    let e : Fin n → ∀ y : Metric.sphere (0 : E) 1, TangentSpace (𝓡 n) y := fun i y ↦
      Riemannian.Tensor.chartLocalFrame (I := 𝓡 n) p₀ ⟨i.1, by simp⟩ y
    let c : Fin n → ℝ := fun i ↦ b₀.repr w₀ ⟨i.1, by simp⟩
    let W : ∀ y : Metric.sphere (0 : E) 1, TangentSpace (𝓡 n) y :=
      fun y ↦ ∑ i : Fin n, c i • e i y
    have hWp₀ : W p₀ = w₀ := sum_chartLocalFrame_repr p₀ p₀ hp₀_src w₀
    have hcont_ij : ∀ i j : Fin n, ContinuousAt
        (fun y : Metric.sphere (0 : E) 1 ↦ TauCeti.Manifold.hessian (𝓡 n) f y (e i y) (e j y))
        p₀ := fun i j ↦
      (continuousOn_hessian_chartLocalFrame hf p₀ i j).continuousAt
        ((chartAt (EuclideanSpace ℝ (Fin n)) p₀).open_source.mem_nhds hp₀_src)
    have hcont : ContinuousAt
        (fun y : Metric.sphere (0 : E) 1 ↦ TauCeti.Manifold.hessian (𝓡 n) f y (W y) (W y)) p₀ := by
      have hexp : (fun y : Metric.sphere (0 : E) 1 ↦
          TauCeti.Manifold.hessian (𝓡 n) f y (W y) (W y)) =
          fun y ↦ ∑ i : Fin n, ∑ j : Fin n,
            c i * c j * TauCeti.Manifold.hessian (𝓡 n) f y (e i y) (e j y) :=
        funext fun y ↦ hessian_sum_smul f y c (fun i ↦ e i y)
      rw [hexp]; fun_prop
    have hlt0 : (fun y ↦ TauCeti.Manifold.hessian (𝓡 n) f y (W y) (W y)) p₀ < 0 := by
      simpa only [hWp₀] using hw₀_neg
    filter_upwards [hcont.eventually (gt_mem_nhds hlt0)] with y hy hyU
    by_cases hWy : W y = 0
    · rw [hWy, ← PaperLib.Optimization.RiemannianNewton.inner_mhessianOp, map_zero,
        inner_zero_left] at hy
      exact lt_irrefl 0 hy
    · exact lt_asymm (hyU (W y) hWy) hy
  let _ : IsManifold (𝓡 n) ∞ (Metric.sphere (0 : E) 1) :=
    IsManifold.of_le (le_top : (∞ : ℕ∞ω) ≤ ω)
  let _ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : Metric.sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.of_le (le_top : (∞ : ℕ∞ω) ≤ ω)
  obtain ⟨p_min, -, hp_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    hf.continuous.continuousOn
  have hp_min_mem : p_min ∈ U := by
    by_contra hp_min_not
    have hp_min_not' : ¬ ∀ v : TangentSpace (𝓡 n) p_min, v ≠ 0 →
        0 < inner ℝ (PaperLib.Optimization.RiemannianNewton.mhessianOp (𝓡 n) f p_min v) v := by
      simpa only [U, Set.mem_ofPred_eq, PaperLib.Optimization.RiemannianNewton.inner_mhessianOp]
        using hp_min_not
    obtain ⟨w, hw⟩ := exists_neg_inner_of_isSymmetric_injective_not_pos
      (PaperLib.Optimization.RiemannianNewton.isSymmetric_mhessianOp hf.contMDiffAt)
      (hbij p_min).injective hp_min_not'
    rw [PaperLib.Optimization.RiemannianNewton.inner_mhessianOp] at hw
    linarith [PaperLib.Optimization.hessian_nonneg_of_isLocalMin hf.contMDiffAt
      (hp_min.isLocalMin Filter.univ_mem) w]
  obtain ⟨p_max, -, hp_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    hf.continuous.continuousOn
  have hp_max_not_mem : p_max ∉ U := by
    intro hp_max_mem
    have htan_pos : 0 < Module.finrank ℝ (TangentSpace (𝓡 n) p_max) := by
      rw [PaperLib.Optimization.finrank_tangentSpace_sphere]; exact Nat.pos_of_ne_zero (NeZero.ne n)
    have : Nontrivial (TangentSpace (𝓡 n) p_max) := Module.nontrivial_of_finrank_pos htan_pos
    obtain ⟨v, hv0⟩ := exists_ne (0 : TangentSpace (𝓡 n) p_max)
    linarith [hp_max_mem v hv0, PaperLib.Optimization.hessian_nonpos_of_isLocalMax hf.contMDiffAt
      (hp_max.isLocalMax Filter.univ_mem) v]
  have : ConnectedSpace (Metric.sphere (0 : E) 1) := TauCeti.connectedSpace_sphere n
  rcases isClopen_iff.mp ⟨hU_closed, hU_open⟩ with hU_empty | hU_univ
  · exact absurd hp_min_mem (hU_empty ▸ Set.notMem_empty p_min)
  · exact hp_max_not_mem (hU_univ ▸ Set.mem_univ p_max)

private lemma eq_on_greatCircle_of_hessian_nonneg
    {f : Metric.sphere (0 : E) 1 → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f)
    (hnn : ∀ (p : Metric.sphere (0 : E) 1) (v : TangentSpace (𝓡 n) p),
      0 ≤ TauCeti.Manifold.hessian (𝓡 n) f p v v)
    (p q : Metric.sphere (0 : E) 1) (hpq : inner ℝ (p : E) (q : E) = 0) (t : ℝ) :
    f (TauCeti.sphereGreatCircle (E := E) p q hpq t) = f p := by
  have hdim_pos : 0 < Module.finrank ℝ E := by
    rw [(Fact.out : Module.finrank ℝ E = n + 1)]; exact Nat.succ_pos n
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos hdim_pos
  let γ := TauCeti.sphereGreatCircle (E := E) p q hpq
  let g : ℝ → ℝ := f ∘ γ
  have hγ_geo : IsGeodesicCurve (𝓡 n) γ := TauCeti.isGeodesicCurve_sphereGreatCircle p q hpq
  have hg_d2 : ∀ s : ℝ, 0 ≤ deriv (deriv g) s := by
    intro s
    rw [PaperLib.Optimization.RiemannianNewton.deriv_deriv_comp_of_isGeodesicCurveOn isOpen_univ
      (Set.mem_univ s) (isGeodesicCurveOn_univ.mpr hγ_geo) hf.contMDiffAt]
    exact hnn (γ s) (curveVelocity (𝓡 n) γ s)
  have hg_cont : ContDiff ℝ 2 g :=
    (hf.comp ((TauCeti.contMDiff_sphereGreatCircle p q hpq).of_le (by simp))).contDiff
  have hg'_mono : Monotone (deriv g) :=
    monotone_of_deriv_nonneg hg_cont.differentiable_deriv_two hg_d2
  have hg_per : Function.Periodic g (2 * Real.pi) :=
    fun s ↦ congrArg f (sphereGreatCircle_periodic p q hpq s)
  have hg'_per : Function.Periodic (deriv g) (2 * Real.pi) := fun s ↦ by
    have h := congrFun (congrArg deriv (funext hg_per)) s
    rwa [deriv_comp_add_const] at h
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hg'_const : ∀ s : ℝ, deriv g s = deriv g 0 := fun s ↦ by
    rcases le_total 0 s with hs | hs
    · obtain ⟨k, hk_div⟩ := exists_nat_gt (s / (2 * Real.pi))
      have hk : s < (k : ℝ) * (2 * Real.pi) := (div_lt_iff₀ h2pi_pos).mp hk_div
      have h2 : deriv g s ≤ deriv g (0 + k • (2 * Real.pi)) :=
        hg'_mono (by simpa [nsmul_eq_mul, zero_add] using hk.le)
      rw [hg'_per.nsmul k 0] at h2; exact le_antisymm h2 (hg'_mono hs)
    · obtain ⟨k, hk_div⟩ := exists_nat_gt ((-s) / (2 * Real.pi))
      have hk : -s < (k : ℝ) * (2 * Real.pi) := (div_lt_iff₀ h2pi_pos).mp hk_div
      have h2 : deriv g 0 ≤ deriv g (s + k • (2 * Real.pi)) :=
        hg'_mono (by simp only [nsmul_eq_mul]; linarith)
      rw [hg'_per.nsmul k s] at h2; exact le_antisymm (hg'_mono hs) h2
  have hg_diff : Differentiable ℝ g := (hg_cont.of_le one_le_two).differentiable one_ne_zero
  have hlin : ∀ s : ℝ, g s = g 0 + deriv g 0 * s := fun s ↦ by
    have hd : ∀ r : ℝ, HasDerivAt (fun x ↦ g x - deriv g 0 * x) 0 r := fun r ↦ by
      have hsub := (hg_diff r).hasDerivAt.sub ((hasDerivAt_id r).const_mul (deriv g 0))
      rwa [hg'_const r, mul_one, sub_self] at hsub
    have hconst := is_const_of_deriv_eq_zero
      (fun r ↦ (hd r).differentiableAt) (fun r ↦ (hd r).deriv) s 0
    simp only [mul_zero, sub_zero] at hconst; linarith
  have hc0 : deriv g 0 = 0 := by
    have h2pi := hlin (2 * Real.pi)
    rw [show g (2 * Real.pi) = g 0 by simpa using hg_per 0] at h2pi
    exact (mul_eq_zero.mp (by linarith : deriv g 0 * (2 * Real.pi) = 0)).resolve_right h2pi_pos.ne'
  have hgt : g t = g 0 := by rw [hlin t, hc0, zero_mul, add_zero]
  simpa [g, γ, TauCeti.sphereGreatCircle_zero] using hgt

/-- **No nontrivial globally positive-semidefinite Riemannian Hessian on $S^n$ ($n \ge 1$)**:
any `C²` function on `Metric.sphere (0 : E) 1` with `0 ≤ hessian (𝓡 n) f p v v` everywhere is
constant. -/
theorem eq_const_of_hessian_nonneg_sphere [NeZero n]
    (f : Metric.sphere (0 : E) 1 → ℝ) (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f)
    (hnn : ∀ (p : Metric.sphere (0 : E) 1) (v : TangentSpace (𝓡 n) p),
      0 ≤ TauCeti.Manifold.hessian (𝓡 n) f p v v) :
    ∀ x y : Metric.sphere (0 : E) 1, f x = f y := by
  have hdim_pos : 0 < Module.finrank ℝ E := by
    rw [(Fact.out : Module.finrank ℝ E = n + 1)]; exact Nat.succ_pos n
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos hdim_pos
  intro x y; symm
  rcases eq_or_ne y x with rfl | hyx
  · rfl
  rcases eq_or_ne y (-x) with rfl | hynx
  · have horth_dim : 0 < Module.finrank ℝ (ℝ ∙ (x : E))ᗮ := by
      rw [Submodule.finrank_orthogonal_span_singleton (n := n)
        (ne_zero_of_mem_sphere one_ne_zero x)]
      exact Nat.pos_of_ne_zero (NeZero.ne n)
    have : Nontrivial (ℝ ∙ (x : E))ᗮ := Module.nontrivial_of_finrank_pos horth_dim
    obtain ⟨w, hw0⟩ := exists_ne (0 : (ℝ ∙ (x : E))ᗮ)
    have hw_ne : (w : E) ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
    let q : Metric.sphere (0 : E) 1 :=
      ⟨‖(w : E)‖⁻¹ • (w : E), mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hw_ne)⟩
    have hxq : inner ℝ (x : E) (q : E) = 0 := by
      rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2,
        mul_zero]
    rw [← (Subtype.ext (by simp) : TauCeti.sphereGreatCircle (E := E) x q hxq Real.pi = -x)]
    exact eq_on_greatCircle_of_hessian_nonneg hf hnn x q hxq Real.pi
  · let w : E := (y : E) - inner ℝ (x : E) (y : E) • (x : E)
    have hx_norm : ‖(x : E)‖ = 1 := norm_eq_of_mem_sphere x
    have hy_norm : ‖(y : E)‖ = 1 := norm_eq_of_mem_sphere y
    have hxx : inner ℝ (x : E) (x : E) = 1 := by rw [real_inner_self_eq_norm_sq, hx_norm, one_pow]
    have hyy : inner ℝ (y : E) (y : E) = 1 := by rw [real_inner_self_eq_norm_sq, hy_norm, one_pow]
    have hxw : inner ℝ (x : E) w = 0 := by
      rw [inner_sub_right, real_inner_smul_right, hxx, mul_one, sub_self]
    have hw_ne : w ≠ 0 := fun hw0 ↦ by
      have hy_eq : (y : E) = inner ℝ (x : E) (y : E) • (x : E) := sub_eq_zero.mp hw0
      have habs : |inner ℝ (x : E) (y : E)| = 1 := by
        have h1 : ‖(y : E)‖ = |inner ℝ (x : E) (y : E)| * ‖(x : E)‖ := by
          conv_lhs => rw [hy_eq]
          rw [norm_smul, Real.norm_eq_abs]
        rwa [hx_norm, hy_norm, mul_one, eq_comm] at h1
      rcases (abs_eq (zero_le_one' ℝ)).mp habs with hc1 | hcn1
      · exact hyx (Subtype.ext (by rw [hy_eq, hc1, one_smul]))
      · exact hynx (Subtype.ext (by rw [hy_eq, hcn1, neg_one_smul]; rfl))
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    let q : Metric.sphere (0 : E) 1 :=
      ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hw_ne)⟩
    have hxq : inner ℝ (x : E) (q : E) = 0 := by rw [real_inner_smul_right, hxw, mul_zero]
    let a : ℝ := inner ℝ (x : E) (y : E)
    have ha_mem : a ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp <|
      (abs_real_inner_le_norm (x : E) (y : E)).trans_eq (by rw [hx_norm, hy_norm, mul_one])
    have hw_sq : a ^ 2 + ‖w‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [w, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, hxx, hyy, real_inner_comm (y : E) (x : E), a]
      ring
    have hw_eq_sqrt : ‖w‖ = Real.sqrt (1 - a ^ 2) := by
      rw [← Real.sqrt_sq hw_pos.le]; congr 1; linarith
    have hy_gc : TauCeti.sphereGreatCircle (E := E) x q hxq (Real.arccos a) = y := by
      refine Subtype.ext ?_
      simp only [TauCeti.coe_sphereGreatCircle, Real.cos_arccos ha_mem.1 ha_mem.2,
        Real.sin_arccos, ← hw_eq_sqrt, q, smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul, a, w]
      abel
    rw [← hy_gc]; exact eq_on_greatCircle_of_hessian_nonneg hf hnn x q hxq (Real.arccos a)

/-- **No nontrivial globally negative-semidefinite Riemannian Hessian on $S^n$ ($n \ge 1$)**:
any `C²` function on `Metric.sphere (0 : E) 1` with `hessian (𝓡 n) f p v v ≤ 0` everywhere is
constant. -/
theorem eq_const_of_hessian_nonpos_sphere [NeZero n]
    (f : Metric.sphere (0 : E) 1 → ℝ) (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f)
    (hnp : ∀ (p : Metric.sphere (0 : E) 1) (v : TangentSpace (𝓡 n) p),
      TauCeti.Manifold.hessian (𝓡 n) f p v v ≤ 0) :
    ∀ x y : Metric.sphere (0 : E) 1, f x = f y := by
  have hneg := eq_const_of_hessian_nonneg_sphere (-f) hf.neg fun p v ↦ by
    have hcomp := TauCeti.Manifold.hessian_comp (h := fun t : ℝ ↦ -t)
      contDiff_neg.contDiffAt hf.contMDiffAt v v
    rw [show deriv (fun t : ℝ ↦ -t) (f p) = -1 by simp,
      show deriv (deriv (fun t : ℝ ↦ -t)) (f p) = 0 by simp] at hcomp
    change 0 ≤ TauCeti.Manifold.hessian (𝓡 n) ((fun t : ℝ ↦ -t) ∘ f) p v v
    rw [hcomp]; linarith [hnp p v]
  exact fun x y ↦ neg_inj.mp (hneg x y)

private lemma hessian_eq_zero_of_forall_eq {f : Metric.sphere (0 : E) 1 → ℝ}
    (hconst : ∀ x y : Metric.sphere (0 : E) 1, f x = f y)
    (p : Metric.sphere (0 : E) 1) (v w : TangentSpace (𝓡 n) p) :
    TauCeti.Manifold.hessian (𝓡 n) f p v w = 0 := by
  rw [show f = fun _ ↦ f p from funext fun y ↦ hconst y p, TauCeti.Manifold.hessian_const]

/-- **No nontrivial globally definite or semidefinite Riemannian Hessian on $S^n$ ($n \ge 1$)**:
no `C²` function on `Metric.sphere (0 : E) 1` can be globally positive-semidefinite with a strict
positive point, nor globally negative-semidefinite with a strict negative point. -/
theorem not_forall_uniform_definite_hessian_sphere [NeZero n]
    (f : Metric.sphere (0 : E) 1 → ℝ) (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) :
    ¬ ((∀ (p : Metric.sphere (0 : E) 1) (v : TangentSpace (𝓡 n) p),
          0 ≤ TauCeti.Manifold.hessian (𝓡 n) f p v v) ∧
        (∃ (p : Metric.sphere (0 : E) 1) (v : TangentSpace (𝓡 n) p),
          0 < TauCeti.Manifold.hessian (𝓡 n) f p v v)) ∧
    ¬ ((∀ (p : Metric.sphere (0 : E) 1) (v : TangentSpace (𝓡 n) p),
          TauCeti.Manifold.hessian (𝓡 n) f p v v ≤ 0) ∧
        (∃ (p : Metric.sphere (0 : E) 1) (v : TangentSpace (𝓡 n) p),
          TauCeti.Manifold.hessian (𝓡 n) f p v v < 0)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hnn, p, v, hpos⟩
    linarith [hessian_eq_zero_of_forall_eq (eq_const_of_hessian_nonneg_sphere f hf hnn) p v v]
  · rintro ⟨hnp, p, v, hneg⟩
    linarith [hessian_eq_zero_of_forall_eq (eq_const_of_hessian_nonpos_sphere f hf hnp) p v v]

end TopologicalObstructions

/-! ### 3. Zero-Dimensional Boundary Sharpness and Planar Rank-Attainment Witnesses -/

section Witnesses

/-- **Zero-dimensional boundary sharpness witness on $S^0 \subset \mathbb{R}^1$ ($n = 0$)**:
for the linear coordinate function `F x = x 0` restricted to
`S^0 = Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1`, `f := F ∘ Subtype.val` is `C²` and
nonconstant (`f e₀ = 1` and `f (-e₀) = -1`), yet every tangent space `TangentSpace (𝓡 0) p` has
dimension `0`, `mhessianOp (𝓡 0) f p` is bijective at every `p`, and
`0 ≤ hessian (𝓡 0) f p v v` holds everywhere — showing `[NeZero n]` is sharp in
`not_forall_bijective_mhessianOp_sphere` and `eq_const_of_hessian_nonneg_sphere`. -/
private theorem sphereObstructions_fin1_boundary_witness :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 0 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
      ⟨EuclideanSpace.single 0 (1 : ℝ), mem_sphere_zero_iff_norm.mpr
        ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0)⟩
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → ℝ := F ∘ Subtype.val
    ContMDiff (𝓡 0) 𝓘(ℝ) 2 f ∧
      f e₀ = 1 ∧
      f (-e₀) = -1 ∧
      (∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        Module.finrank ℝ (TangentSpace (𝓡 0) p) = 0) ∧
      (∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        Function.Bijective (PaperLib.Optimization.RiemannianNewton.mhessianOp (𝓡 0) f p)) ∧
      (∀ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) (v : TangentSpace (𝓡 0) p),
        0 ≤ TauCeti.Manifold.hessian (𝓡 0) f p v v) := by
  intro _ e₀ F f
  have hF_eq : F = ⇑(innerSL ℝ (e₀ : EuclideanSpace ℝ (Fin 1))) := by
    ext x; simp [F, e₀, EuclideanSpace.inner_single_left]
  have hf_cd : ContMDiff (𝓡 0) 𝓘(ℝ) 2 f := by
    change ContMDiff (𝓡 0) 𝓘(ℝ) 2 (F ∘ Subtype.val)
    rw [hF_eq]
    exact (((innerSL ℝ (e₀ : EuclideanSpace ℝ (Fin 1))).contDiff.contMDiff.comp
      contMDiff_coe_sphere).of_le le_top)
  have hsub : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
      Subsingleton (TangentSpace (𝓡 0) p) := fun p ↦ by
    have heq := (trivializationAt (EuclideanSpace ℝ (Fin 0)) (TangentSpace (𝓡 0)) p)
      |>.continuousLinearEquivAt ℝ p
      (by simpa only [TangentBundle.trivializationAt_baseSet] using
        mem_chart_source (EuclideanSpace ℝ (Fin 0)) p)
    exact heq.toEquiv.subsingleton
  refine ⟨hf_cd, by simp [f, F, e₀], by simp [f, F, e₀],
    fun p ↦ PaperLib.Optimization.finrank_tangentSpace_sphere p, fun p ↦ ?_, fun p v ↦ ?_⟩
  · have := hsub p
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · have := hsub p
    rw [← PaperLib.Optimization.RiemannianNewton.inner_mhessianOp, Subsingleton.elim v 0, map_zero,
      inner_zero_left]

/-- **Planar rank-attainment and equatorial singularity witness on $S^1 \subset \mathbb{R}^2$
($n = 1$)**: for the smooth height function `F x = -x 0` restricted to
`S^1 = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`, `f := F ∘ Subtype.val` has a
nondegenerate critical point at `p₀ = e₀` where `mhessianOp (𝓡 1) f p₀` is bijective and both the
intrinsic Hessian operator and the lifted extrinsic projector attain the maximal rank `1`, while at
the equatorial point `p₁ = e₁` the Riemannian Hessian operator vanishes (`rank = 0 < 1`). -/
private theorem sphereObstructions_fin2_rank_witness :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single 0 (1 : ℝ), mem_sphere_zero_iff_norm.mpr
        ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0)⟩
    let p₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single 1 (1 : ℝ), mem_sphere_zero_iff_norm.mpr
        ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1)⟩
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -x 0
    let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ := F ∘ Subtype.val
    ContMDiff (𝓡 1) 𝓘(ℝ) 2 f ∧
      mgradient (𝓡 1) f p₀ = 0 ∧
      Function.Bijective (PaperLib.Optimization.RiemannianNewton.mhessianOp (𝓡 1) f p₀) ∧
      Module.finrank ℝ
        (LinearMap.range
          (PaperLib.Optimization.RiemannianNewton.mhessianOp (𝓡 1) f p₀).toLinearMap) = 1 ∧
      Module.finrank ℝ (LinearMap.range
        ((sphereTangentProj (p₀ : EuclideanSpace ℝ (Fin 2))).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))).toLinearMap) = 1 ∧
      PaperLib.Optimization.RiemannianNewton.mhessianOp (𝓡 1) f p₁ = 0 := by
  intro _ p₀ p₁ F f
  let g₀ : EuclideanSpace ℝ (Fin 2) := -(p₀ : EuclideanSpace ℝ (Fin 2))
  have hF_eq : F = ⇑(innerSL ℝ g₀) := by ext x; simp [F, g₀, p₀, EuclideanSpace.inner_single_left]
  have hF_cd : ContDiff ℝ ∞ F := by rw [hF_eq]; exact (innerSL ℝ g₀).contDiff
  have hf_cd : ContMDiff (𝓡 1) 𝓘(ℝ) 2 f :=
    (hF_cd.contMDiff.comp contMDiff_coe_sphere).of_le (by simp)
  have hgrad_F : ∀ x : EuclideanSpace ℝ (Fin 2), gradient F x = g₀ := fun x ↦ by
    have hfd : HasFDerivAt F (innerSL ℝ g₀) x := by rw [hF_eq]; exact (innerSL ℝ g₀).hasFDerivAt
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hhess_F : ∀ x : EuclideanSpace ℝ (Fin 2), Optimization.gradHessian F x = 0 := fun x ↦ by
    rw [Optimization.gradHessian_def, funext hgrad_F]; exact fderiv_const_apply g₀
  have hp₀_norm : ‖(p₀ : EuclideanSpace ℝ (Fin 2))‖ = 1 := norm_eq_of_mem_sphere p₀
  have hgp₀ : inner ℝ g₀ (p₀ : EuclideanSpace ℝ (Fin 2)) = -1 := by
    simp only [g₀, inner_neg_left, real_inner_self_eq_norm_sq, hp₀_norm, one_pow]
  have hcrit : mgradient (𝓡 1) f p₀ = 0 := by
    rw [Optimization.mgradient_sphere_eq_zero_iff
      ((hF_cd.contDiffAt.of_le (by simp)).differentiableAt one_ne_zero), hgrad_F p₀, hgp₀,
      neg_one_smul]
  have hpos : ∀ u : TangentSpace (𝓡 1) p₀, u ≠ 0 →
      0 < TauCeti.Manifold.hessian (𝓡 1) f p₀ u u := by
    intro u hu0
    have hquad := Optimization.hessian_sphere_eq_extrinsic
      (hF_cd.contDiffAt.of_le (by simp)) u u
    rw [hhess_F p₀, hgrad_F p₀, hgp₀] at hquad
    simp only [zero_apply, inner_zero_right, mul_neg, mul_one, zero_sub, neg_neg] at hquad
    rw [hquad, real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu0)
  have hinj : Function.Injective (PaperLib.Optimization.RiemannianNewton.mhessianOp (𝓡 1) f p₀) :=
    PaperLib.Optimization.RiemannianNewton.injective_mhessianOp_of_pos_hessian hpos
  have : FiniteDimensional ℝ (TangentSpace (𝓡 1) p₀) :=
    (TauCeti.sphereTangentEquiv (n := 1) p₀).symm.toLinearEquiv.finiteDimensional
  have hbij : Function.Bijective (PaperLib.Optimization.RiemannianNewton.mhessianOp (𝓡 1) f p₀) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp
      (show Function.Injective
        (PaperLib.Optimization.RiemannianNewton.mhessianOp (𝓡 1) f p₀).toLinearMap from hinj)⟩
  have hrank_int : Module.finrank ℝ
      (LinearMap.range
        (PaperLib.Optimization.RiemannianNewton.mhessianOp (𝓡 1) f p₀).toLinearMap) = 1 := by
    rw [LinearMap.range_eq_top.mpr hbij.surjective, finrank_top]
    exact PaperLib.Optimization.finrank_tangentSpace_sphere p₀
  have hrank_ext : Module.finrank ℝ (LinearMap.range
      ((sphereTangentProj (p₀ : EuclideanSpace ℝ (Fin 2))).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))).toLinearMap) = 1 := by
    have hrange_eq : LinearMap.range
        ((sphereTangentProj (p₀ : EuclideanSpace ℝ (Fin 2))).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))).toLinearMap =
        (ℝ ∙ (p₀ : EuclideanSpace ℝ (Fin 2)))ᗮ := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨v, rfl⟩; exact sphereTangentProj_mem_orthogonal hp₀_norm v
      · intro v hv
        exact ⟨v, (sphereTangentProj_eq_self_iff hp₀_norm v).mpr
          (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv)⟩
    rw [hrange_eq, Submodule.finrank_orthogonal_span_singleton (n := 1)
      (ne_zero_of_mem_sphere one_ne_zero p₀)]
  have hop_p₁ : PaperLib.Optimization.RiemannianNewton.mhessianOp (𝓡 1) f p₁ = 0 := by
    have hgp₁ : inner ℝ g₀ (p₁ : EuclideanSpace ℝ (Fin 2)) = 0 := by
      have horth : inner ℝ (p₀ : EuclideanSpace ℝ (Fin 2)) (p₁ : EuclideanSpace ℝ (Fin 2)) = 0 := by
        simpa [p₀, p₁] using
          (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).2 (by decide : (0 : Fin 2) ≠ 1)
      simp only [g₀, inner_neg_left, horth, neg_zero]
    ext u
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [PaperLib.Optimization.RiemannianNewton.inner_mhessianOp, zero_apply, inner_zero_left,
      Optimization.hessian_sphere_eq_extrinsic (hF_cd.contDiffAt.of_le (by simp)) u v,
      hhess_F p₁, hgrad_F p₁, hgp₁, zero_apply, inner_zero_right, mul_zero, sub_self]
  exact ⟨hf_cd, hcrit, hbij, hrank_int, hrank_ext, hop_p₁⟩

end Witnesses

end PaperLib.Optimization

end
