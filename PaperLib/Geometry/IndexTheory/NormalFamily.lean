/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.GetzlerRescaling
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.ODE.SmoothParameter
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Translate
import TauCeti.Topology.VectorBundle.Radius

/-!
# Smooth Normal Coordinate Families and Uniform Radial Parallel Frames

On a smooth oriented `n`-dimensional Riemannian manifold modelled on `𝓘(ℝ, E)`, every point
admits a smooth normal coordinate patch (`NormalFramePatch`) carrying a positively oriented smooth
local orthonormal frame `frame`, a uniform normal radius `radius > 0`, a jointly `C^∞`
variable-base logarithm map `logMap`, and a jointly `C^∞` radial parallel-transport transition
matrix `radialMat` constructed via the autonomous Picard smooth-parameter theorem.

## Main declarations

- `PaperLib.exists_pos_orthonormal_frame`: local smooth positively oriented orthonormal frame.
- `PaperLib.NormalFramePatch`, `PaperLib.exists_normalFramePatch`: smooth normal frame patch with
  jointly smooth logarithm and radial parallel transition matrix.
- `PaperLib.NormalFramePatch.isLocalFrameOn_radialParallelFrame`: uniform-radius smoothness of the
  radial parallel frame across all basepoints in `P.baseSet`.
-/

public section

noncomputable section

open Bundle Finset Filter Module Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix

namespace PaperLib

/-! ### 1. Helper lemmas and local positively oriented orthonormal frames -/

section Helpers

/-- Uniqueness for skew-adjoint linear ODEs on `[0, b]` in an inner product space. -/
private theorem eq_zero_of_hasDerivAt_skew_inner {P : Type*} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] {b : ℝ} {y : ℝ → P} {A : ℝ → P →L[ℝ] P}
    (hy_cont : ContinuousOn y (Set.Icc 0 b))
    (hA_skew : ∀ t ∈ Set.Ioo 0 b, ∀ x : P, ⟪x, A t x⟫_ℝ = 0)
    (hy_deriv : ∀ t ∈ Set.Ioo 0 b, HasDerivAt y (A t (y t)) t)
    (hy0 : y 0 = 0) : ∀ t ∈ Set.Icc 0 b, y t = 0 := by
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0; exact hy0
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have hnorm_cont : ContinuousOn (fun s ↦ ‖y s‖ ^ 2) (Set.Icc 0 t) :=
    ((hy_cont.mono (Set.Icc_subset_Icc_right ht.2)).norm).pow 2
  have hnorm_deriv :
      ∀ s ∈ Set.Ioo 0 t, HasDerivAt (fun r ↦ ‖y r‖ ^ 2) 0 s := fun s hs ↦ by
    have hs' : s ∈ Set.Ioo 0 b := ⟨hs.1, hs.2.trans_le ht.2⟩
    have h1 : HasDerivAt (fun r ↦ ⟪y r, y r⟫_ℝ) 0 s :=
      ((hy_deriv s hs').inner ℝ (hy_deriv s hs')).congr_deriv (by
        linarith [real_inner_comm (A s (y s)) (y s), hA_skew s hs' (y s)])
    exact h1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ (real_inner_self_eq_norm_sq (y r)).symm)
  obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun r ↦ ‖y r‖ ^ 2) (fun _ ↦ 0)
    ht_pos hnorm_cont hnorm_deriv
  have hsub : ‖y t‖ ^ 2 - ‖y 0‖ ^ 2 = 0 :=
    (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr ht_pos.ne')
  have hy0_norm : ‖y 0‖ ^ 2 = 0 := by simp [hy0]
  have h0 : ‖y t‖ ^ 2 = 0 := by linarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)

end Helpers

section LocalPosFrame

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- Every point of a positive-dimensional (`1 ≤ n`) oriented smooth Riemannian manifold modelled
on `𝓘(ℝ, E)` admits an open neighbourhood `W ⊆ (chartAt E y₀).source` carrying a smooth
positively oriented orthonormal frame. -/
theorem exists_pos_orthonormal_frame {n : ℕ} (hn : 1 ≤ n) (hdim : Module.finrank ℝ E = n)
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin n)) (y₀ : M) :
    ∃ (W : Set M) (e : Fin n → (x : M) → TangentSpace 𝓘(ℝ, E) x),
      IsOpen W ∧ y₀ ∈ W ∧ W ⊆ (chartAt E y₀).source ∧
      IsLocalFrameOn 𝓘(ℝ, E) E ∞ e W ∧
      (∀ x ∈ W, Orthonormal ℝ (fun a ↦ e a x)) ∧
      (∀ x ∈ W, riemannianVolumeForm o x (fun a ↦ e a x) = 1) := by
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨U, hUopen, hy₀U, u₀, hu₀_frame, hu₀_orth⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := 𝓘(ℝ, E)) (n := ∞) (F := E)
      (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) y₀
  let eqv : Fin n ≃ Fin (Module.finrank ℝ E) := (finCongr hdim).symm
  let u : Fin n → (x : M) → TangentSpace 𝓘(ℝ, E) x := fun a x ↦ u₀ (eqv a) x
  have hu_frame : IsLocalFrameOn 𝓘(ℝ, E) E ∞ u U := by
    refine ⟨fun hx ↦ (hu₀_frame.linearIndependent hx).comp eqv eqv.injective,
      fun {x} hx ↦ ?_, fun a ↦ hu₀_frame.contMDiffOn (eqv a)⟩
    have hrg : Set.range (fun a ↦ u a x) = Set.range (fun i ↦ u₀ i x) := by
      ext v; constructor
      · rintro ⟨a, rfl⟩; exact ⟨eqv a, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨eqv.symm i, by simp [u]⟩
    rw [hrg]; exact hu₀_frame.generating hx
  have hu_orth : ∀ x ∈ U, Orthonormal ℝ (fun a ↦ u a x) := fun x hx ↦
    (hu₀_orth x hx).comp eqv eqv.injective
  let i₀ : Fin n := ⟨0, by omega⟩
  let sgn : ℝ := riemannianVolumeForm o y₀ (fun a ↦ u a y₀)
  have hsgn_abs : |sgn| = 1 := by
    let hb := frameOrthonormalBasis hu_frame hu_orth hy₀U
    have h1 := abs_riemannianVolumeForm_apply_orthonormal o y₀ hb
    have hcoe : (⇑hb : Fin n → TangentSpace 𝓘(ℝ, E) y₀) = fun a ↦ u a y₀ :=
      funext (frameOrthonormalBasis_apply hu_frame hu_orth hy₀U)
    rwa [hcoe] at h1
  let e : Fin n → (x : M) → TangentSpace 𝓘(ℝ, E) x :=
    fun a x ↦ if a = i₀ then sgn • u a x else u a x
  have he_frame : IsLocalFrameOn 𝓘(ℝ, E) E ∞ e U := by
    have hsgn_ne : sgn ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hsgn_abs; norm_num at hsgn_abs
    refine ⟨fun {x} hx ↦ ?_, fun {x} hx ↦ ?_, fun a ↦ ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg' : ∑ a : Fin n, (if a = i₀ then g a * sgn else g a) • u a x = 0 := by
        rw [← hg]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases h : a = i₀
        · simp [e, h, mul_smul]
        · simp [e, h]
      have hcoef := Fintype.linearIndependent_iff.mp (hu_frame.linearIndependent hx) _ hg'
      intro a
      by_cases h : a = i₀
      · subst h; have h0 := hcoef i₀; simp at h0; exact h0.resolve_right hsgn_ne
      · have h0 := hcoef a; simpa [h] using h0
    · intro v _
      have hv := hu_frame.generating hx (Submodule.mem_top : v ∈ ⊤)
      refine (Submodule.span_le.mpr ?_) hv
      rintro w ⟨a, rfl⟩
      by_cases h : a = i₀
      · have hw_eq : u a x = sgn⁻¹ • e a x := by
          simp [e, h, smul_smul, inv_mul_cancel₀ hsgn_ne]
        change u a x ∈ Submodule.span ℝ (Set.range (fun b ↦ e b x))
        rw [hw_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
      · have hw_eq : u a x = e a x := by simp [e, h]
        change u a x ∈ Submodule.span ℝ (Set.range (fun b ↦ e b x))
        rw [hw_eq]
        exact Submodule.subset_span ⟨a, rfl⟩
    · by_cases h : a = i₀
      · simpa only [e, h, ↓reduceIte] using
          (contMDiffOn_const (c := sgn)).smul_totalSpace (hu_frame.contMDiffOn a)
      · simpa only [e, h, ↓reduceIte] using hu_frame.contMDiffOn a
  have he_orth : ∀ x ∈ U, Orthonormal ℝ (fun a ↦ e a x) := fun x hx ↦ by
    rw [orthonormal_iff_ite]
    intro a b
    have hsgn_sq : sgn * sgn = 1 := by
      rcases eq_or_eq_neg_of_abs_eq hsgn_abs with h1 | h1 <;> rw [h1] <;> norm_num
    have huab := orthonormal_iff_ite.mp (hu_orth x hx) a b
    by_cases ha : a = i₀ <;> by_cases hb : b = i₀
    · subst ha; subst hb
      simp only [↓reduceIte] at huab ⊢
      simp only [e, ↓reduceIte, real_inner_smul_left, real_inner_smul_right,
        huab, mul_one, hsgn_sq]
    · subst ha
      have hab : i₀ ≠ b := fun h ↦ hb h.symm
      simp only [hab, ↓reduceIte] at huab ⊢
      simp only [e, ↓reduceIte, hb, real_inner_smul_left, huab, mul_zero]
    · subst hb
      simp only [ha, ↓reduceIte] at huab ⊢
      simp only [e, ha, ↓reduceIte, real_inner_smul_right, huab, mul_zero]
    · simp only [e, ha, hb, ↓reduceIte]; exact huab
  have he_y₀ : riemannianVolumeForm o y₀ (fun a ↦ e a y₀) = 1 := by
    have hupd :
        (fun a ↦ e a y₀) = Function.update (fun a ↦ u a y₀) i₀ (sgn • u i₀ y₀) := by
      ext a; by_cases h : a = i₀ <;> simp [e, h]
    rw [hupd, ContinuousAlternatingMap.map_update_smul, Function.update_eq_self]
    change sgn * sgn = 1
    rcases eq_or_eq_neg_of_abs_eq hsgn_abs with h1 | h1 <;> rw [h1] <;> norm_num
  let W' : Set M := U ∩ (chartAt E y₀).source
  have hW'open : IsOpen W' := hUopen.inter (chartAt E y₀).open_source
  have hy₀W' : y₀ ∈ W' := ⟨hy₀U, mem_chart_source E y₀⟩
  let φ : M → ℝ := fun y ↦ riemannianVolumeForm o y (fun a ↦ e a y)
  have hφ_cont : ContinuousOn φ W' := by
    have hvol' :
        ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] ℝ)) 1
          (fun y ↦ TotalSpace.mk' (E [⋀^Fin n]→L[ℝ] ℝ)
            (E := fun x ↦
              TangentSpace 𝓘(ℝ, E) x [⋀^Fin n]→L[ℝ] (Bundle.Trivial M ℝ x))
            y (riemannianVolumeForm o y)) W' :=
      ((isSmoothForm_riemannianVolumeForm (n := ∞) o).contMDiff.of_le (by simp)).contMDiffOn
    have happ := ContMDiffOn.continuousAlternatingMap_bundle_apply
      (b := id) (v := fun i y ↦ e i y) hvol'
      (fun i ↦ ((he_frame.contMDiffOn i).mono inter_subset_left).of_le (by simp))
    have hmd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) 1 φ W' :=
      fun y hy ↦ (contMDiffWithinAt_totalSpace_iff.1 (happ y hy)).2
    exact hmd.continuousOn
  let W : Set M := W' ∩ φ ⁻¹' Ioi 0
  have hWopen : IsOpen W := hφ_cont.isOpen_inter_preimage hW'open isOpen_Ioi
  have hφy₀ : 0 < φ y₀ := by rw [show φ y₀ = 1 from he_y₀]; exact zero_lt_one
  refine ⟨W, e, hWopen, ⟨hy₀W', hφy₀⟩,
    inter_subset_left.trans inter_subset_right,
    he_frame.mono (inter_subset_left.trans inter_subset_left),
    fun x hx ↦ he_orth x hx.1.1, fun x hx ↦ ?_⟩
  let hb := frameOrthonormalBasis (he_frame.mono (inter_subset_left.trans inter_subset_left))
    (fun z hz ↦ he_orth z hz.1.1) hx
  have habs := abs_riemannianVolumeForm_apply_orthonormal o x hb
  have hcoe : (⇑hb : Fin n → TangentSpace 𝓘(ℝ, E) x) = fun a ↦ e a x :=
    funext (frameOrthonormalBasis_apply _ _ hx)
  rw [hcoe] at habs
  have hpos : 0 < φ x := hx.2
  rcases eq_or_eq_neg_of_abs_eq habs with h1 | h1
  · exact h1
  · linarith [show φ x = -1 from h1]

/-- A tangent ball at `q` is a normal domain when `(x, v) ↦ (x, exp_x v)` is injective, a local
diffeomorphism, and defined on an ambient open set `O` containing the ball. -/
private theorem isNormalDomain_ball_of_injOn [T2Space M] {O : Set (TangentBundle 𝓘(ℝ, E) M)}
    (hinj : InjOn (fun z : TangentBundle 𝓘(ℝ, E) M ↦
      (z.proj, riemannianExp 𝓘(ℝ, E) M z.proj z.2)) O)
    (hO : ∀ z ∈ O,
      IsLocalDiffeomorphAt 𝓘(ℝ, E).tangent (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
        (fun z : TangentBundle 𝓘(ℝ, E) M ↦
          (z.proj, riemannianExp 𝓘(ℝ, E) M z.proj z.2)) z ∧
      z.2 ∈ expDomain 𝓘(ℝ, E) M z.proj)
    {q : M} {r : ℝ} (hr : 0 < r)
    (hball : ∀ v : TangentSpace 𝓘(ℝ, E) q, ‖v‖ < r → TotalSpace.mk' E q v ∈ O) :
    IsNormalDomain 𝓘(ℝ, E) M q (Metric.ball 0 r) := by
  have hmem (v : TangentSpace 𝓘(ℝ, E) q) (hv : v ∈ Metric.ball 0 r) :=
    hO _ (hball v (mem_ball_zero_iff.1 hv))
  refine ⟨Metric.isOpen_ball, Metric.mem_ball_self hr,
    (convex_ball 0 r).starConvex (Metric.mem_ball_self hr), fun v hv ↦ (hmem v hv).2,
    fun v hv w hw hvw ↦ TotalSpace.mk_inj.1 (hinj (hball v (mem_ball_zero_iff.1 hv))
      (hball w (mem_ball_zero_iff.1 hw)) (by simp only [hvw])),
    fun v ↦ isLocalDiffeomorphAt_riemannianExp_of_prodMk (hmem v v.2).2 (hmem v v.2).1⟩

end LocalPosFrame

/-! ### 2. Smooth normal coordinate patches -/

section PatchStructure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- A smooth normal coordinate patch around a point `center : M` of an `n`-dimensional oriented
Riemannian manifold modelled on `𝓘(ℝ, E)`, carrying a positively oriented smooth local
orthonormal frame, a uniform normal radius, a jointly smooth variable-base logarithm map, and a
jointly smooth radial parallel-transport transition matrix. -/
structure NormalFramePatch {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin n)) where
  /-- Center point of the normal coordinate patch. -/
  center : M
  /-- Linear homeomorphism identifying the model space `E` with `ℝ^n`. -/
  toV : E ≃L[ℝ] EuclideanSpace ℝ (Fin n)
  /-- Open neighborhood of `center` on which the smooth orthonormal frame is defined. -/
  frameSet : Set M
  isOpen_frameSet : IsOpen frameSet
  frameSet_subset_chart : frameSet ⊆ (chartAt E center).source
  /-- Smooth positively oriented local orthonormal frame on `frameSet`. -/
  frame : Fin n → (x : M) → TangentSpace 𝓘(ℝ, E) x
  isLocalFrame : IsLocalFrameOn 𝓘(ℝ, E) E ∞ frame frameSet
  orthonormal : ∀ x ∈ frameSet, Orthonormal ℝ (fun a ↦ frame a x)
  posOriented : ∀ x ∈ frameSet, riemannianVolumeForm o x (fun a ↦ frame a x) = 1
  /-- Open neighborhood of `center` of allowed normal-coordinate basepoints. -/
  baseSet : Set M
  isOpen_baseSet : IsOpen baseSet
  center_mem_baseSet : center ∈ baseSet
  baseSet_subset_frameSet : baseSet ⊆ frameSet
  /-- Uniform normal radius valid at every basepoint in `baseSet`. -/
  radius : ℝ
  radius_pos : 0 < radius
  normalDomain : ∀ y ∈ baseSet, IsNormalDomain 𝓘(ℝ, E) M y (Metric.ball 0 radius)
  exp_mapsTo : ∀ y ∈ baseSet, ∀ v ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) radius,
    riemannianExp 𝓘(ℝ, E) M y v ∈ frameSet
  /-- Open neighborhood of the diagonal over `baseSet` where `logMap` is defined. -/
  dom : Set (M × M)
  isOpen_dom : IsOpen dom
  mem_dom_iff : ∀ p : M × M, p ∈ dom ↔
    p.1 ∈ baseSet ∧ p.2 ∈ riemannianExp 𝓘(ℝ, E) M p.1 '' Metric.ball 0 radius
  /-- Smooth variable-base Riemannian logarithm expressed in the frame at `p.1`. -/
  logMap : M × M → EuclideanSpace ℝ (Fin n)
  contMDiffOn_logMap : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E))
    𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ logMap dom
  logMap_eq : ∀ y (hy : y ∈ baseSet) (v : TangentSpace 𝓘(ℝ, E) y),
    v ∈ Metric.ball 0 radius →
    logMap (y, riemannianExp 𝓘(ℝ, E) M y v) =
      (frameOrthonormalBasis isLocalFrame orthonormal (baseSet_subset_frameSet hy)).repr v
  /-- Smooth matrix expressing the radial parallel frame in terms of `frame`. -/
  radialMat : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
    Fin n → Fin n → ℝ
  contDiffOn_radialMat : ContDiffOn ℝ ∞ radialMat
    ((toV '' (chartAt E center '' baseSet)) ×ˢ Metric.ball 0 radius)
  radialMat_eq : ∀ y (hy : y ∈ baseSet) (ξ : EuclideanSpace ℝ (Fin n)),
    ξ ∈ Metric.ball 0 radius → ∀ b a : Fin n,
    let h := normalDomain y hy
    let e_y := frameOrthonormalBasis isLocalFrame orthonormal (baseSet_subset_frameSet hy)
    let x := riemannianExp 𝓘(ℝ, E) M y (e_y.repr.symm ξ)
    radialMat (toV (chartAt E center y), ξ) b a =
      ⟪frame b x, radialParallelFrame h e_y a x⟫_ℝ

namespace NormalFramePatch

variable {n : ℕ} {hdim : Module.finrank ℝ E = n}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin n)}
  (P : NormalFramePatch hdim o)

/-- Euclidean chart map `M → EuclideanSpace ℝ (Fin n)` on `P.frameSet`. -/
@[expose] def chartToV (x : M) : EuclideanSpace ℝ (Fin n) :=
  P.toV (chartAt E P.center x)

/-- Inverse Euclidean chart map `EuclideanSpace ℝ (Fin n) → M`. -/
@[expose] def chartFromV (u : EuclideanSpace ℝ (Fin n)) : M :=
  (chartAt E P.center).symm (P.toV.symm u)

/-- Image of `P.baseSet` in Euclidean chart coordinates. -/
@[expose] def baseCoord : Set (EuclideanSpace ℝ (Fin n)) :=
  P.toV '' (chartAt E P.center '' P.baseSet)

/-- Joint normal-coordinate domain `P.baseCoord ×ˢ Metric.ball 0 P.radius`. -/
@[expose] def paramDom : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  P.baseCoord ×ˢ Metric.ball 0 P.radius

/-- Pointwise orthonormal basis of `T_x M` given by `P.frame` at `x ∈ P.frameSet`. -/
def frameBasisAt {x : M} (hx : x ∈ P.frameSet) :
    OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
  frameOrthonormalBasis P.isLocalFrame P.orthonormal hx

/-- Variable-base exponential map in Euclidean coordinates
`(u, ξ) ↦ exp_{y(u)} (∑ ξ_a e_a)`. -/
def expMap (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : M :=
  let y := P.chartFromV p.1
  riemannianExp 𝓘(ℝ, E) M y (∑ a : Fin n, p.2 a • P.frame a y)

@[simp]
theorem chartFromV_chartToV {x : M} (hx : x ∈ P.frameSet) :
    P.chartFromV (P.chartToV x) = x := by
  simp only [chartFromV, chartToV, ContinuousLinearEquiv.symm_apply_apply]
  exact (chartAt E P.center).left_inv (P.frameSet_subset_chart hx)

@[simp]
theorem chartToV_chartFromV {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ P.baseCoord) : P.chartToV (P.chartFromV u) = u := by
  rcases hu with ⟨z, ⟨y, hy, rfl⟩, rfl⟩
  simp only [chartToV, chartFromV, ContinuousLinearEquiv.symm_apply_apply]
  rw [(chartAt E P.center).left_inv (P.frameSet_subset_chart (P.baseSet_subset_frameSet hy))]

theorem chartFromV_mem_baseSet {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ P.baseCoord) : P.chartFromV u ∈ P.baseSet := by
  rcases hu with ⟨z, ⟨y, hy, rfl⟩, rfl⟩
  simpa only [chartFromV, ContinuousLinearEquiv.symm_apply_apply,
    (chartAt E P.center).left_inv (P.frameSet_subset_chart (P.baseSet_subset_frameSet hy))] using hy

theorem chartToV_mem_baseCoord {y : M} (hy : y ∈ P.baseSet) : P.chartToV y ∈ P.baseCoord :=
  ⟨chartAt E P.center y, ⟨y, hy, rfl⟩, rfl⟩

theorem isOpen_baseCoord : IsOpen P.baseCoord := by
  have h1 : IsOpen (chartAt E P.center '' P.baseSet) :=
    (chartAt E P.center).isOpen_image_of_subset_source P.isOpen_baseSet
      (P.baseSet_subset_frameSet.trans P.frameSet_subset_chart)
  exact P.toV.toHomeomorph.isOpenMap _ h1

theorem isOpen_paramDom : IsOpen P.paramDom :=
  P.isOpen_baseCoord.prod Metric.isOpen_ball

theorem contMDiffOn_chartFromV :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞
      P.chartFromV P.baseCoord := by
  have hmaps : MapsTo P.toV.symm P.baseCoord (chartAt E P.center).target := by
    rintro u ⟨z, ⟨y, hy, rfl⟩, rfl⟩
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (chartAt E P.center).map_source (P.frameSet_subset_chart (P.baseSet_subset_frameSet hy))
  exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := P.center)).comp
    P.toV.symm.contDiff.contMDiff.contMDiffOn hmaps

theorem contMDiffOn_chartToV :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      P.chartToV P.frameSet :=
  P.toV.contDiff.contMDiff.comp_contMDiffOn
    ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (x := P.center)).mono P.frameSet_subset_chart)

theorem frameBasisAt_apply {x : M} (hx : x ∈ P.frameSet) (a : Fin n) :
    P.frameBasisAt hx a = P.frame a x :=
  frameOrthonormalBasis_apply P.isLocalFrame P.orthonormal hx a

theorem repr_symm_eq_sum {x : M} (hx : x ∈ P.frameSet)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (P.frameBasisAt hx).repr.symm ξ = ∑ a : Fin n, ξ a • P.frame a x := by
  rw [← (P.frameBasisAt hx).sum_repr' ((P.frameBasisAt hx).repr.symm ξ)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← OrthonormalBasis.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply,
    P.frameBasisAt_apply hx a]

theorem expMap_eq_riemannianExp {y : M} (hy : y ∈ P.baseSet)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    P.expMap (P.chartToV y, ξ) =
      riemannianExp 𝓘(ℝ, E) M y
        ((P.frameBasisAt (P.baseSet_subset_frameSet hy)).repr.symm ξ) := by
  rw [expMap, P.chartFromV_chartToV (P.baseSet_subset_frameSet hy),
    P.repr_symm_eq_sum (P.baseSet_subset_frameSet hy)]

theorem expMap_mem_frameSet
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ P.paramDom) : P.expMap p ∈ P.frameSet := by
  have hy : P.chartFromV p.1 ∈ P.baseSet := P.chartFromV_mem_baseSet hp.1
  have hnorm : ‖(P.frameBasisAt (P.baseSet_subset_frameSet hy)).repr.symm p.2‖ < P.radius := by
    rw [LinearIsometryEquiv.norm_map]
    simpa [Metric.mem_ball, dist_zero_right] using hp.2
  rw [expMap, ← P.repr_symm_eq_sum (P.baseSet_subset_frameSet hy)]
  exact P.exp_mapsTo _ hy _ (mem_ball_zero_iff.mpr hnorm)

theorem pair_expMap_mem_dom
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ P.paramDom) : (P.chartFromV p.1, P.expMap p) ∈ P.dom := by
  have hy : P.chartFromV p.1 ∈ P.baseSet := P.chartFromV_mem_baseSet hp.1
  rw [P.mem_dom_iff]
  refine ⟨hy, (P.frameBasisAt (P.baseSet_subset_frameSet hy)).repr.symm p.2, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
    simpa [Metric.mem_ball, dist_zero_right] using hp.2
  · rw [expMap, ← P.repr_symm_eq_sum (P.baseSet_subset_frameSet hy)]

theorem contMDiffOn_expMap :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, E) ∞ P.expMap P.paramDom := by
  let V := EuclideanSpace ℝ (Fin n)
  have hb : ContMDiffOn 𝓘(ℝ, V × V) 𝓘(ℝ, E) ∞
      (fun p : V × V ↦ P.chartFromV p.1) P.paramDom :=
    P.contMDiffOn_chartFromV.comp contDiff_fst.contMDiff.contMDiffOn (fun _ hp ↦ hp.1)
  have hlift : ContMDiffOn 𝓘(ℝ, V × V) 𝓘(ℝ, E).tangent ∞
      (fun p : V × V ↦ TotalSpace.mk' E (P.chartFromV p.1)
        (∑ a : Fin n, p.2 a • P.frame a (P.chartFromV p.1))) P.paramDom := by
    refine ContMDiffOn.sum_sectionAlong (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
      (Finset.univ : Finset (Fin n))
      (fun a p ↦ p.2 a • P.frame a (P.chartFromV p.1)) hb fun a _ ↦ ?_
    have hsc : ContMDiffOn 𝓘(ℝ, V × V) 𝓘(ℝ) ∞ (fun p : V × V ↦ p.2 a) P.paramDom :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) a).contDiff.comp
        contDiff_snd).contMDiff.contMDiffOn
    have hsec : ContMDiffOn 𝓘(ℝ, V × V) 𝓘(ℝ, E).tangent ∞
        (fun p : V × V ↦ TotalSpace.mk' E (P.chartFromV p.1) (P.frame a (P.chartFromV p.1)))
        P.paramDom :=
      (P.isLocalFrame.contMDiffOn a).comp hb
        (fun _ hp ↦ P.baseSet_subset_frameSet (P.chartFromV_mem_baseSet hp.1))
    exact hsc.smul_totalSpace hsec
  refine contMDiffOn_riemannianExp_tangentBundle.comp hlift fun p hp ↦ ?_
  have hy : P.chartFromV p.1 ∈ P.baseSet := P.chartFromV_mem_baseSet hp.1
  have hv : ∑ a : Fin n, p.2 a • P.frame a (P.chartFromV p.1) ∈
      Metric.ball (0 : TangentSpace 𝓘(ℝ, E) (P.chartFromV p.1)) P.radius := by
    rw [← P.repr_symm_eq_sum (P.baseSet_subset_frameSet hy), Metric.mem_ball, dist_zero_right,
      LinearIsometryEquiv.norm_map]
    simpa [Metric.mem_ball, dist_zero_right] using hp.2
  exact (P.normalDomain _ hy).subset_expDomain hv

/-- Expansion of `radialParallelFrame` in the background frame `P.frame`. -/
theorem radialParallelFrame_eq_sum {y : M} (hy : y ∈ P.baseSet)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ Metric.ball 0 P.radius)
    (a : Fin n) :
    let h := P.normalDomain y hy
    let e_y := P.frameBasisAt (P.baseSet_subset_frameSet hy)
    let x := riemannianExp 𝓘(ℝ, E) M y (e_y.repr.symm ξ)
    radialParallelFrame h e_y a x =
      ∑ b : Fin n, P.radialMat (P.chartToV y, ξ) b a • P.frame b x := by
  intro h e_y x
  have hx : x ∈ P.frameSet := by
    have hv : e_y.repr.symm ξ ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) P.radius := by
      rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
      simpa [Metric.mem_ball, dist_zero_right] using hξ
    exact P.exp_mapsTo y hy _ hv
  have hsum := (P.frameBasisAt hx).sum_repr' (radialParallelFrame h e_y a x)
  rw [← hsum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [P.frameBasisAt_apply hx b]
  exact congrArg (· • P.frame b x) (P.radialMat_eq y hy ξ hξ b a).symm

/-- On `exp_y '' Metric.ball 0 P.radius`, `radialParallelFrame` is a `C^∞` local frame for every
`y ∈ P.baseSet` with the uniform radius `P.radius`. -/
theorem isLocalFrameOn_radialParallelFrame {y : M} (hy : y ∈ P.baseSet) :
    IsLocalFrameOn 𝓘(ℝ, E) E ∞
      (radialParallelFrame (P.normalDomain y hy)
        (P.frameBasisAt (P.baseSet_subset_frameSet hy)))
      (riemannianExp 𝓘(ℝ, E) M y '' Metric.ball 0 P.radius) := by
  let h := P.normalDomain y hy
  let e_y := P.frameBasisAt (P.baseSet_subset_frameSet hy)
  let V_y := riemannianExp 𝓘(ℝ, E) M y '' Metric.ball 0 P.radius
  refine ⟨fun hx ↦ (orthonormal_radialParallelFrame h e_y hx).linearIndependent,
    fun {x} hx ↦ ?_, fun a ↦ ?_⟩
  · have hli := (orthonormal_radialParallelFrame h e_y hx).linearIndependent
    apply (hli.span_eq_top_of_card_eq_finrank' ?_).ge
    rw [← Module.finrank_eq_card_basis e_y.toBasis]
    exact (TauCeti.finrank_tangentSpace (I := 𝓘(ℝ, E)) y).trans
      (TauCeti.finrank_tangentSpace (I := 𝓘(ℝ, E)) x).symm
  · have hVsub : V_y ⊆ P.frameSet := by
      rintro _ ⟨v, hv, rfl⟩; exact P.exp_mapsTo y hy v hv
    have hlog_cd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        (fun x ↦ P.logMap (y, x)) V_y :=
      P.contMDiffOn_logMap.comp
        ((contMDiff_const (c := y)).prodMk contMDiff_id).contMDiffOn
        (fun x hx ↦ (P.mem_dom_iff (y, x)).mpr ⟨hy, hx⟩)
    have hlog_maps : MapsTo (fun x ↦ (P.chartToV y, P.logMap (y, x))) V_y P.paramDom := by
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨P.chartToV_mem_baseCoord hy, ?_⟩
      change P.logMap (y, riemannianExp 𝓘(ℝ, E) M y v) ∈ Metric.ball 0 P.radius
      rw [P.logMap_eq y hy v hv, Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
      simpa [Metric.mem_ball, dist_zero_right] using hv
    have hsum_cd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (fun x ↦ TotalSpace.mk' E x
          (∑ b : Fin n, P.radialMat (P.chartToV y, P.logMap (y, x)) b a • P.frame b x))
        V_y := by
      refine ContMDiffOn.sum_sectionAlong (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
        (Finset.univ : Finset (Fin n))
        (fun b x ↦ P.radialMat (P.chartToV y, P.logMap (y, x)) b a • P.frame b x)
        contMDiffOn_id fun b _ ↦ ?_
      have hsc_cd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞
          (fun x ↦ P.radialMat (P.chartToV y, P.logMap (y, x)) b a) V_y := by
        have hentry : ContDiffOn ℝ ∞ (fun p ↦ P.radialMat p b a) P.paramDom :=
          contDiffOn_pi.mp (contDiffOn_pi.mp P.contDiffOn_radialMat b) a
        exact (contMDiffOn_iff_contDiffOn.mpr hentry).comp
          ((contMDiffOn_const (c := P.chartToV y)).prodMk_space hlog_cd) hlog_maps
      exact hsc_cd.smul_totalSpace ((P.isLocalFrame.contMDiffOn b).mono hVsub)
    refine hsum_cd.congr fun x hx ↦ ?_
    obtain ⟨v, hv, rfl⟩ := hx
    have hξ : e_y.repr v ∈ Metric.ball 0 P.radius := by
      rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
      simpa [Metric.mem_ball, dist_zero_right] using hv
    have heq := P.radialParallelFrame_eq_sum hy hξ a
    dsimp only at heq
    change radialParallelFrame h e_y a
        (riemannianExp 𝓘(ℝ, E) M y (e_y.repr.symm (e_y.repr v))) =
      ∑ b : Fin n, P.radialMat (P.chartToV y, e_y.repr v) b a •
        P.frame b (riemannianExp 𝓘(ℝ, E) M y (e_y.repr.symm (e_y.repr v))) at heq
    rw [LinearIsometryEquiv.symm_apply_apply] at heq
    rw [P.logMap_eq y hy v hv]
    exact congrArg (TotalSpace.mk' E _) heq

/-- For every `y ∈ P.frameSet`, `P.frameBasisAt` is positively oriented. -/
theorem posOriented_frameBasisAt {y : M} (hy : y ∈ P.frameSet) :
    riemannianVolumeForm o y (P.frameBasisAt hy) = 1 := by
  have hcoe : (⇑(P.frameBasisAt hy) : Fin n → TangentSpace 𝓘(ℝ, E) y) =
      fun a ↦ P.frame a y := funext (P.frameBasisAt_apply hy)
  rw [hcoe]
  exact P.posOriented y hy

@[simp]
theorem logMap_self {y : M} (hy : y ∈ P.baseSet) : P.logMap (y, y) = 0 := by
  have h := P.logMap_eq y hy 0 (Metric.mem_ball_self P.radius_pos)
  simpa only [riemannianExp_zero, map_zero] using h

end NormalFramePatch

/-- Pointwise identification of the Picard ODE solution with the radial parallel frame transition
matrix along a radial geodesic. -/
private theorem radialMat_picard_eq {n : ℕ}
    {W : Set M} {e : Fin n → (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hWopen : IsOpen W) (he_frame : IsLocalFrameOn 𝓘(ℝ, E) E ∞ e W)
    (he_orth : ∀ x ∈ W, Orthonormal ℝ (fun a ↦ e a x))
    {U_A : Set (EuclideanSpace ℝ (Fin n))} (hU_A_open : IsOpen U_A)
    {r₀ r₁ : ℝ} (hr₁_pos : 0 < r₁) (hr₁_r₀ : 2 * r₁ ≤ r₀)
    {expM : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → M}
    (hexpM_mem :
      ∀ p ∈ U_A ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₀, expM p ∈ W)
    (hexpM_cd : ContMDiffOn
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, E) ∞ expM (U_A ×ˢ Metric.ball 0 r₀))
    {Aop : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hAop_apply : ∀ p ξ z r,
      (Aop p ξ z) r = -(∑ d : Fin n, ∑ a : Fin n, ∑ q : Fin n,
        ξ a * ⟪e d (expM p), mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) expM p
            (0, EuclideanSpace.single a (1 : ℝ))⟫_ℝ * frameConn e d r q (expM p) * z q))
    (hAop_skew : ∀ p ∈ U_A ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₀,
      ∀ ξ z, ⟪z, Aop p ξ z⟫_ℝ = 0)
    {y : M} (hyW : y ∈ W) {u : EuclideanSpace ℝ (Fin n)} (huU : u ∈ U_A)
    (h₀ : IsNormalDomain 𝓘(ℝ, E) M y (Metric.ball 0 r₀))
    (hexpM_u : ∀ w : EuclideanSpace ℝ (Fin n),
      expM (u, w) = riemannianExp 𝓘(ℝ, E) M y
        ((frameOrthonormalBasis he_frame he_orth hyW).repr.symm w))
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ Metric.ball 0 r₁)
    {γ : C(Set.Icc (0 : ℝ) 1,
      EuclideanSpace ℝ (Fin n) ×
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))}
    (hγ0 : γ ⟨0, le_rfl, zero_le_one⟩ = (0, 1))
    (hfst : ∀ t : Set.Icc (0 : ℝ) 1, (γ t).1 = (t : ℝ) • ((2 : ℝ) • ξ))
    (hγ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ γ (projIcc 0 1 zero_le_one s))
        ((2 : ℝ) • ξ, (Aop (u, (γ (projIcc 0 1 zero_le_one t)).1) ((2 : ℝ) • ξ)).comp
          (γ (projIcc 0 1 zero_le_one t)).2) t)
    (b a : Fin n) :
    let h₁ := h₀.ball (Metric.ball_subset_ball (by linarith)) hr₁_pos
    let e_y := frameOrthonormalBasis he_frame he_orth hyW
    let x := riemannianExp 𝓘(ℝ, E) M y (e_y.repr.symm ξ)
    ((γ ⟨1 / 2, by norm_num, by norm_num⟩).2 (EuclideanSpace.single a (1 : ℝ))) b =
      ⟪e b x, radialParallelFrame h₁ e_y a x⟫_ℝ := by
  intro h₁ e_y x
  let V := EuclideanSpace ℝ (Fin n)
  let eStd : Fin n → V := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let ξ₂ : V := (2 : ℝ) • ξ
  have hξ₂_r₀ : ξ₂ ∈ Metric.ball (0 : V) r₀ := by
    rw [Metric.mem_ball, dist_zero_right] at hξ ⊢
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  let v : TangentSpace 𝓘(ℝ, E) y := e_y.repr.symm ξ
  let v₂ : TangentSpace 𝓘(ℝ, E) y := e_y.repr.symm ξ₂
  have hv₂_eq : v₂ = (2 : ℝ) • v := by simp [v, v₂, ξ₂]
  have hv₂_r₀ : v₂ ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) r₀ := by
    rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
    simpa [Metric.mem_ball, dist_zero_right] using hξ₂_r₀
  have hseg₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t • v₂ ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) r₀ :=
    fun t ht ↦ h₀.smul_mem hv₂_r₀ ht.1 ht.2
  let curve : ℝ → M := fun t ↦ riemannianExp 𝓘(ℝ, E) M y (t • v₂)
  have hcurve_eq : ∀ t : ℝ, expM (u, t • ξ₂) = curve t := fun t ↦ by
    rw [hexpM_u (t • ξ₂), map_smul]
  let P_par : ∀ t : ℝ, TangentSpace 𝓘(ℝ, E) (curve t) := fun t ↦
    e_y.normalFrameExpansion (U := Metric.ball 0 r₀) (curve t)
      (h₀.radialParallelCoefficients e_y v₂ zero_le_one hseg₀ t (e_y a))
  let Y : ℝ → V := fun t ↦ (γ (projIcc 0 1 zero_le_one t)).2 (eStd a)
  let Z : ℝ → V := fun t ↦ WithLp.toLp 2 (fun r ↦ ⟪e r (curve t), P_par t⟫_ℝ)
  have hY0 : Y 0 = eStd a := by
    change (γ (projIcc 0 1 zero_le_one 0)).2 (eStd a) = eStd a
    rw [projIcc_left zero_le_one, hγ0]; rfl
  have hZ0 : Z 0 = eStd a := by
    ext r
    have hP0_ey : P_par 0 = e_y a := by
      have h1 := h₀.radialParallelLinearMap_apply_zero e_y v₂ zero_le_one hseg₀ (e_y a)
      rwa [IsNormalDomain.radialParallelLinearMap_apply] at h1
    have hP0 : P_par 0 = e a y := by
      rw [hP0_ey, frameOrthonormalBasis_apply he_frame he_orth hyW a]
    change ⟪e r (curve 0), P_par 0⟫_ℝ = (eStd a).ofLp r
    have hc0 : curve 0 = y := by simp [curve]
    rw [hP0, hc0]
    simp only [eStd, PiLp.single_apply, orthonormal_iff_ite.mp (he_orth y hyW) r a, eq_comm]
  have hYcont : ContinuousOn Y (Set.Icc 0 1) :=
    ((ContinuousLinearMap.apply ℝ V (eStd a)).continuous.comp
      (continuous_snd.comp (γ.continuous.comp continuous_projIcc))).continuousOn
  have hcurve_md :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) curve t :=
    fun t ht ↦ ((contMDiffAt_riemannianExp (h₀.subset_expDomain (hseg₀ t ht))).comp t
      ((contDiff_id.smul contDiff_const).contMDiff.contMDiffAt)).mdifferentiableAt (by simp)
  have hcurve_W : ∀ t ∈ Set.Icc (0 : ℝ) 1, curve t ∈ W := fun t ht ↦ by
    rw [← hcurve_eq t]
    refine hexpM_mem (u, t • ξ₂) ⟨huU, ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hξ₂_r₀ ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hξ₂_r₀
  have hP_coord : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (sectionCoord ℝ (F := E) curve P_par (curve t)) t := fun t ht ↦
    h₀.differentiableAt_sectionCoord_normalFrameExpansion e_y v₂
      (h₀.hasDerivAt_radialParallelCoefficients_apply e_y v₂ zero_le_one hseg₀
        (e_y a) ht).differentiableAt (hseg₀ t ht)
  have he_coord : ∀ (r : Fin n) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      DifferentiableAt ℝ (sectionCoord ℝ (F := E) curve (fun s ↦ e r (curve s)) (curve t)) t :=
    fun r t ht ↦ differentiableAt_sectionCoord curve (fun s ↦ e r (curve s))
      ((((he_frame.contMDiffOn r).contMDiffAt
        (hWopen.mem_nhds (hcurve_W t ht))).mdifferentiableAt (by simp)).comp t (hcurve_md t ht))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) (curve t))
  have hvel_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      curveVelocity 𝓘(ℝ, E) curve t =
        ∑ a' : Fin n, ξ₂ a' •
          mfderiv 𝓘(ℝ, V × V) 𝓘(ℝ, E) expM (u, t • ξ₂) (0, eStd a') := by
    intro t ht
    have hline := (hasFDerivAt_const u t).prodMk ((hasDerivAt_id' t).smul_const ξ₂).hasFDerivAt
    have ht_mem : (u, t • ξ₂) ∈ U_A ×ˢ Metric.ball (0 : V) r₀ := by
      refine ⟨huU, ?_⟩
      rw [Metric.mem_ball, dist_zero_right] at hξ₂_r₀ ⊢
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hξ₂_r₀
    have hexp_md : MDifferentiableAt 𝓘(ℝ, V × V) 𝓘(ℝ, E) expM (u, t • ξ₂) :=
      (hexpM_cd.contMDiffAt ((hU_A_open.prod Metric.isOpen_ball).mem_nhds ht_mem)).mdifferentiableAt
        (by simp)
    have hcomp := mfderiv_comp_apply t hexp_md hline.differentiableAt.mdifferentiableAt (1 : ℝ)
    have hfun : (expM ∘ fun s : ℝ ↦ (u, s • ξ₂)) = curve := funext hcurve_eq
    rw [hfun] at hcomp
    rw [curveVelocity_apply, hcomp]
    have hline_mf :
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V × V) (fun s : ℝ ↦ (u, s • ξ₂)) t (1 : ℝ) =
          (0, ξ₂) := by
      rw [mfderiv_eq_fderiv, hline.fderiv]
      change ((0 : ℝ →L[ℝ] V).prod
        (ContinuousLinearMap.toSpanSingleton ℝ ((1 : ℝ) • ξ₂))) 1 = (0, ξ₂)
      simp
    change mfderiv 𝓘(ℝ, V × V) 𝓘(ℝ, E) expM (u, t • ξ₂)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V × V) (fun s : ℝ ↦ (u, s • ξ₂)) t (1 : ℝ)) = _
    rw [hline_mf]
    have hξ₂_sum : ((0 : V), ξ₂) = ∑ a' : Fin n, ξ₂ a' • ((0 : V), eStd a') := by
      refine Prod.ext (by simp [Prod.fst_sum]) ?_
      rw [Prod.snd_sum]
      ext c'
      change ξ₂.ofLp c' = (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) c')
        (∑ a' : Fin n, ξ₂ a' • eStd a')
      simp [map_sum, map_smul, PiLp.proj_apply, eStd, PiLp.single_apply]
    rw [hξ₂_sum]
    exact (map_sum (mfderiv 𝓘(ℝ, V × V) 𝓘(ℝ, E) expM (u, t • ξ₂)) _ _).trans
      (Finset.sum_congr rfl fun a' _ ↦ map_smul _ _ _)
  have hZd_coord : ∀ (r : Fin n) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivAt (fun s ↦ ⟪e r (curve s), P_par s⟫_ℝ)
        ((Aop (u, t • ξ₂) ξ₂ (Z t)) r) t := fun r t ht ↦ by
    have hmc := CovariantDerivative.isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E) (M := M)
    have hd := hmc.hasDerivAt_inner_alongCurve (hcurve_md t ht) (he_coord r t ht) (hP_coord t ht)
    have hP_zero :
        CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M)
          curve P_par t = 0 :=
      h₀.alongCurve_radialParallel_eq_zero e_y v₂ zero_le_one hseg₀ (e_y a) ht
    have he_along :
        CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M)
          curve (fun s ↦ e r (curve s)) t =
          CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M (e r) (curve t)
            (curveVelocity 𝓘(ℝ, E) curve t) :=
      CovariantDerivative.alongCurve_pullback
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M)
        curve (e r) (hasMFDerivAt_curveVelocity (hcurve_md t ht))
        (((he_frame.contMDiffOn r).contMDiffAt (hWopen.mem_nhds (hcurve_W t ht))).mdifferentiableAt
          (by simp))
    refine hd.congr_deriv ?_
    rw [hP_zero, inner_zero_right, add_zero, he_along, hAop_apply]
    let e_ct := frameOrthonormalBasis he_frame he_orth (hcurve_W t ht)
    have hP_exp : P_par t = ∑ q : Fin n, (Z t) q • e q (curve t) := by
      rw [← e_ct.sum_repr' (P_par t)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [frameOrthonormalBasis_apply he_frame he_orth (hcurve_W t ht) q]
    have hvel_exp : curveVelocity 𝓘(ℝ, E) curve t =
        ∑ d : Fin n, (∑ a' : Fin n, ξ₂ a' *
          ⟪e d (expM (u, t • ξ₂)),
            mfderiv 𝓘(ℝ, V × V) 𝓘(ℝ, E) expM (u, t • ξ₂) (0, eStd a')⟫_ℝ) •
          e d (curve t) := by
      rw [← e_ct.sum_repr' (curveVelocity 𝓘(ℝ, E) curve t)]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [frameOrthonormalBasis_apply he_frame he_orth (hcurve_W t ht) d, hvel_eq t ht]
      congr 1
      refine (inner_sum Finset.univ _ _).trans <| Finset.sum_congr rfl fun a' _ ↦ ?_
      exact (real_inner_smul_right _ _ _).trans
        (congrArg (fun z ↦ ξ₂ a' * ⟪e d z,
          mfderiv 𝓘(ℝ, V × V) 𝓘(ℝ, E) expM (u, t • ξ₂) (0, eStd a')⟫_ℝ)
          (hcurve_eq t).symm)
    rw [hvel_exp, map_sum, hP_exp, sum_inner]
    simp_rw [map_smul, real_inner_smul_left, inner_sum, real_inner_smul_right,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ ↦
      Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have hfc : ⟪CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M (e r) (curve t)
        (e d (curve t)), e q (curve t)⟫_ℝ = -frameConn e d r q (expM (u, t • ξ₂)) := by
      rw [hcurve_eq t, ← frameConn_def,
        frameConn_skew hWopen he_frame he_orth (hcurve_W t ht) d q r]
    rw [hfc]; ring
  have hZd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt Z (Aop (u, t • ξ₂) ξ₂ (Z t)) t := by
    intro t ht
    have hpi : HasDerivAt (fun s (r : Fin n) ↦ ⟪e r (curve s), P_par s⟫_ℝ)
        (fun r ↦ (Aop (u, t • ξ₂) ξ₂ (Z t)) r) t :=
      hasDerivAt_pi.mpr fun r ↦ hZd_coord r t ht
    let eqv := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearEquiv
    have heq := eqv.hasFDerivAt.comp_hasDerivAt t hpi
    exact heq.congr_deriv (by ext r; rfl)
  have hZcont : ContinuousOn Z (Set.Icc 0 1) :=
    fun t ht ↦ (hZd t ht).continuousAt.continuousWithinAt
  have hYd : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt Y (Aop (u, t • ξ₂) ξ₂ (Y t)) t := by
    intro t ht
    have hclm := ((ContinuousLinearMap.apply ℝ V (eStd a)).comp
      (ContinuousLinearMap.snd ℝ V (V →L[ℝ] V))).hasFDerivAt.comp_hasDerivAt t
        (hγ_deriv t ht)
    have hpt : (γ (projIcc 0 1 zero_le_one t)).1 = t • ξ₂ := by
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
      simpa only [projIcc_of_mem zero_le_one ht'] using hfst ⟨t, ht'⟩
    refine hclm.congr_deriv ?_
    change ((Aop (u, (γ (projIcc 0 1 zero_le_one t)).1) ξ₂).comp
      (γ (projIcc 0 1 zero_le_one t)).2) (eStd a) = _
    rw [hpt, ContinuousLinearMap.comp_apply]
  have hYZ_zero := eq_zero_of_hasDerivAt_skew_inner (b := 1)
    (y := fun t ↦ Y t - Z t) (A := fun t ↦ Aop (u, t • ξ₂) ξ₂)
    (hYcont.sub hZcont)
    (fun t ht z ↦ by
      refine hAop_skew (u, t • ξ₂) ⟨huU, ?_⟩ ξ₂ z
      rw [Metric.mem_ball, dist_zero_right] at hξ₂_r₀ ⊢
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans_lt hξ₂_r₀)
    (fun t ht ↦ ((hYd t ht).sub (hZd t ⟨ht.1.le, ht.2.le⟩)).congr_deriv (map_sub _ _ _).symm)
    (by simp [hY0, hZ0])
    (1 / 2) ⟨by norm_num, by norm_num⟩
  have hYZ : Y (1 / 2) = Z (1 / 2) := sub_eq_zero.mp hYZ_zero
  have hhalf_pt : (1 / 2 : ℝ) • v₂ = v := by rw [hv₂_eq, smul_smul]; norm_num
  have hhalf_par :
      P_par (1 / 2) = radialParallelFrame h₁ e_y a (riemannianExp 𝓘(ℝ, E) M y v) := by
    have h1 :
        radialParallelFrame h₀ e_y a (riemannianExp 𝓘(ℝ, E) M y v) = P_par (1 / 2) := by
      have hraw := radialParallelFrame_riemannianExp_smul h₀ e_y hv₂_r₀
        (s := 1 / 2) ⟨by norm_num, by norm_num⟩ a
      rw [IsNormalDomain.radialParallelLinearMap_apply] at hraw
      rw [← hhalf_pt]
      exact hraw
    have hball_eq : radialParallelFrame h₁ e_y a (riemannianExp 𝓘(ℝ, E) M y v) =
        radialParallelFrame h₀ e_y a (riemannianExp 𝓘(ℝ, E) M y v) := by
      have hv_r₁ : v ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) r₁ := by
        rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
        simpa [Metric.mem_ball, dist_zero_right] using hξ
      have hv_r₀ : v ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) r₀ :=
        Metric.ball_subset_ball (by linarith) hv_r₁
      have hs1 :=
        radialParallelFrame_riemannianExp_smul h₁ e_y hv_r₁ ⟨zero_le_one, le_rfl⟩ a
      have hs0 :=
        radialParallelFrame_riemannianExp_smul h₀ e_y hv_r₀ ⟨zero_le_one, le_rfl⟩ a
      rw [IsNormalDomain.radialParallelLinearMap_apply] at hs1 hs0
      let γv : ℝ → M := fun s ↦ riemannianExp 𝓘(ℝ, E) M y (s • v)
      have hγv_md :
          ∀ s ∈ Set.Icc (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γv s :=
        fun s hs ↦ ((contMDiffAt_riemannianExp
          (h₁.subset_expDomain (h₁.smul_mem hv_r₁ hs.1 hs.2))).comp s
            ((contDiff_id.smul contDiff_const).contMDiff.contMDiffAt)).mdifferentiableAt (by simp)
      let seg₁ : ∀ s ∈ Set.Icc (0 : ℝ) 1, s • v ∈ Metric.ball 0 r₁ :=
        fun s ht ↦ h₁.smul_mem hv_r₁ ht.1 ht.2
      let seg₀ : ∀ s ∈ Set.Icc (0 : ℝ) 1, s • v ∈ Metric.ball 0 r₀ :=
        fun s ht ↦ h₀.smul_mem hv_r₀ ht.1 ht.2
      have heq_γ1 :=
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection
          𝓘(ℝ, E)).eq_of_alongCurve_eq_zero
        (s := Set.Icc (0 : ℝ) 1) isPreconnected_Icc hγv_md
        (V := fun s ↦ e_y.normalFrameExpansion (U := Metric.ball 0 r₁) (γv s)
          (h₁.radialParallelCoefficients e_y v zero_le_one seg₁ s (e_y a)))
        (W := fun s ↦ e_y.normalFrameExpansion (U := Metric.ball 0 r₀) (γv s)
          (h₀.radialParallelCoefficients e_y v zero_le_one seg₀ s (e_y a)))
        (fun s hs ↦ h₁.differentiableAt_sectionCoord_normalFrameExpansion e_y v
          (h₁.hasDerivAt_radialParallelCoefficients_apply e_y v zero_le_one seg₁ (e_y a)
            hs).differentiableAt (seg₁ s hs))
        (fun s hs ↦ h₀.differentiableAt_sectionCoord_normalFrameExpansion e_y v
          (h₀.hasDerivAt_radialParallelCoefficients_apply e_y v zero_le_one seg₀ (e_y a)
            hs).differentiableAt (seg₀ s hs))
        (fun s hs ↦ h₁.alongCurve_radialParallel_eq_zero e_y v zero_le_one seg₁ (e_y a) hs)
        (fun s hs ↦ h₀.alongCurve_radialParallel_eq_zero e_y v zero_le_one seg₀ (e_y a) hs)
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (by
          rw [← IsNormalDomain.radialParallelLinearMap_apply,
            ← IsNormalDomain.radialParallelLinearMap_apply,
            IsNormalDomain.radialParallelLinearMap_apply_zero,
            IsNormalDomain.radialParallelLinearMap_apply_zero])
      have hpar_eq : ∀ q : M, q = γv 1 →
          radialParallelFrame h₁ e_y a q = radialParallelFrame h₀ e_y a q := by
        rintro _ rfl; exact hs1.trans (heq_γ1.trans hs0.symm)
      exact hpar_eq _ (by simp [γv])
    rw [hball_eq, h1]
  have hYb := congrArg (fun z : V ↦ z b) hYZ
  have hY_val : Y (1 / 2) b = ((γ ⟨1 / 2, by norm_num, by norm_num⟩).2 (eStd a)) b := by
    change ((γ (projIcc 0 1 zero_le_one (1 / 2))).2 (eStd a)).ofLp b = _
    rw [projIcc_of_mem zero_le_one (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc 0 1)]
  have hZ_val : Z (1 / 2) b = ⟪e b x, radialParallelFrame h₁ e_y a x⟫_ℝ := by
    change ⟪e b (curve (1 / 2)), P_par (1 / 2)⟫_ℝ = _
    rw [hhalf_par]
    change ⟪e b (riemannianExp 𝓘(ℝ, E) M y ((1 / 2 : ℝ) • v₂)),
      radialParallelFrame h₁ e_y a x⟫_ℝ = _
    rw [hhalf_pt]
  exact hY_val.symm.trans (hYb.trans hZ_val)

/-- **Existence of smooth normal coordinate patches**: every point `y₀ : M` of a
positive-dimensional (`1 ≤ n`) oriented smooth Riemannian manifold modelled on `𝓘(ℝ, E)` lies in a
`NormalFramePatch`. -/
theorem exists_normalFramePatch {n : ℕ} (hn : 1 ≤ n) (hdim : Module.finrank ℝ E = n)
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin n)) (y₀ : M) :
    ∃ P : NormalFramePatch hdim o, P.center = y₀ := by
  let V := EuclideanSpace ℝ (Fin n)
  let toV : E ≃L[ℝ] V :=
    (LinearEquiv.ofFinrankEq E V
      (hdim.trans (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).toContinuousLinearEquiv
  obtain ⟨W, e, hWopen, hy₀W, hWchart, he_frame, he_orth, he_pos⟩ :=
    exists_pos_orthonormal_frame hn hdim o y₀
  -- Step 1: variable-base local diffeomorphism and uniform normal ball staying in `W`.
  set F : TangentBundle 𝓘(ℝ, E) M → M × M :=
    fun z ↦ (z.proj, riemannianExp 𝓘(ℝ, E) M z.proj z.2)
  have hloc :=
    isLocalDiffeomorphAt_prodMk_proj_riemannianExp_zeroSection (I := 𝓘(ℝ, E)) (M := M) y₀
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  let expDomSet : Set (TangentBundle 𝓘(ℝ, E) M) :=
    {z | z.2 ∈ expDomain 𝓘(ℝ, E) M z.proj}
  let expTB : TangentBundle 𝓘(ℝ, E) M → M :=
    fun z ↦ riemannianExp 𝓘(ℝ, E) M z.proj z.2
  have hF_cont : ContinuousOn F expDomSet :=
    (FiberBundle.continuous_proj E _).continuousOn.prodMk
      contMDiffOn_riemannianExp_tangentBundle.continuousOn
  set O : Set (TangentBundle 𝓘(ℝ, E) M) := hloc.localInverse.target ∩
    ({z | IsLocalDiffeomorphAt 𝓘(ℝ, E).tangent (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ F z} ∩
      (expDomSet ∩ (expTB ⁻¹' W ∩ F ⁻¹' hloc.localInverse.source)))
  have hOopen : IsOpen O := by
    have hexpW : IsOpen (expDomSet ∩ expTB ⁻¹' W) :=
      contMDiffOn_riemannianExp_tangentBundle.continuousOn.isOpen_inter_preimage
        isOpen_setOfPred_mem_expDomain hWopen
    have hexpSrc : IsOpen (expDomSet ∩ F ⁻¹' hloc.localInverse.source) :=
      hF_cont.isOpen_inter_preimage isOpen_setOfPred_mem_expDomain hloc.localInverse_open_source
    have hboth : IsOpen (expDomSet ∩ (expTB ⁻¹' W ∩ F ⁻¹' hloc.localInverse.source)) := by
      have heq : (expDomSet ∩ (expTB ⁻¹' W ∩ F ⁻¹' hloc.localInverse.source)) =
          (expDomSet ∩ expTB ⁻¹' W) ∩ (expDomSet ∩ F ⁻¹' hloc.localInverse.source) := by
        ext z; simp only [Set.mem_inter_iff]; tauto
      rw [heq]; exact hexpW.inter hexpSrc
    exact hloc.localInverse.open_target.inter
      ((isOpen_iff_mem_nhds.2 fun _ (hz : IsLocalDiffeomorphAt 𝓘(ℝ, E).tangent
        (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ F _) ↦ hz.eventually).inter hboth)
  have hy₀O : zeroSection E (TangentSpace 𝓘(ℝ, E)) y₀ ∈ O :=
    ⟨hloc.localInverse_mem_target, hloc, zero_mem_expDomain y₀,
      by simpa [expTB, zeroSection, riemannianExp_zero] using hy₀W,
      hloc.localInverse_mem_source⟩
  obtain ⟨r₀, hr₀, hball_ev⟩ := hOopen.exists_pos_forall_norm_le_subset_bundle hy₀O
  obtain ⟨A₀, hA₀ball, hA₀open, hy₀A₀⟩ := eventually_nhds_iff.1 hball_ev
  let A : Set M := A₀ ∩ W
  have hAopen : IsOpen A := hA₀open.inter hWopen
  have hy₀A : y₀ ∈ A := ⟨hy₀A₀, hy₀W⟩
  have hAball : ∀ q ∈ A, ∀ v : TangentSpace 𝓘(ℝ, E) q, ‖v‖ ≤ r₀ →
      TotalSpace.mk' E q v ∈ O := fun q hq v hv ↦ hA₀ball q hq.1 v hv
  have hA_norm : ∀ q ∈ A, IsNormalDomain 𝓘(ℝ, E) M q (Metric.ball 0 r₀) := fun q hq ↦
    isNormalDomain_ball_of_injOn
      (fun z (hz : z ∈ O) z' (hz' : z' ∈ O) h ↦ (hloc.localInverse_left_inv hz.1).symm.trans
        ((congrArg hloc.localInverse h).trans (hloc.localInverse_left_inv hz'.1)))
      (fun z (hz : z ∈ O) ↦ ⟨hz.2.1, hz.2.2.1⟩) hr₀ (fun v hv ↦ hAball q hq v hv.le)
  -- Step 2: coordinate exponential map and autonomous ODE for radial parallel transport.
  let c := chartAt E y₀
  let cFromV : V → M := fun u ↦ c.symm (toV.symm u)
  let cToV : M → V := fun x ↦ toV (c x)
  let U_A : Set V := toV '' (c '' A)
  have hU_A_open : IsOpen U_A :=
    toV.toHomeomorph.isOpenMap _ (c.isOpen_image_of_subset_source hAopen
      (inter_subset_right.trans hWchart))
  have hcFromV_mem : ∀ u ∈ U_A, cFromV u ∈ A := by
    rintro u ⟨z, ⟨y, hy, rfl⟩, rfl⟩
    simpa only [cFromV, ContinuousLinearEquiv.symm_apply_apply,
      c.left_inv (hWchart hy.2)] using hy
  have hcFromV_cd : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ cFromV U_A := by
    have hmaps : MapsTo toV.symm U_A c.target := by
      rintro u ⟨z, ⟨y, hy, rfl⟩, rfl⟩
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact c.map_source (hWchart hy.2)
    exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := y₀)).comp
      toV.symm.contDiff.contMDiff.contMDiffOn hmaps
  have hrepr_sum : ∀ {q : M} (hq : q ∈ W) (w : V),
      ∑ a : Fin n, w a • e a q =
        (frameOrthonormalBasis he_frame he_orth hq).repr.symm w := fun hq w ↦ by
    let e_q := frameOrthonormalBasis he_frame he_orth hq
    rw [← e_q.sum_repr' (e_q.repr.symm w)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← OrthonormalBasis.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply,
      frameOrthonormalBasis_apply he_frame he_orth hq a]
  let expM : V × V → M := fun p ↦
    riemannianExp 𝓘(ℝ, E) M (cFromV p.1) (∑ a : Fin n, p.2 a • e a (cFromV p.1))
  have hexpM_mem : ∀ p ∈ U_A ×ˢ Metric.ball (0 : V) r₀, expM p ∈ W := by
    rintro ⟨u, w⟩ ⟨hu, hw⟩
    have hyA : cFromV u ∈ A := hcFromV_mem u hu
    let e_y := frameOrthonormalBasis he_frame he_orth hyA.2
    have hnorm : ‖e_y.repr.symm w‖ < r₀ := by
      rw [LinearIsometryEquiv.norm_map]; simpa [Metric.mem_ball, dist_zero_right] using hw
    have hOmem := hAball (cFromV u) hyA (e_y.repr.symm w) hnorm.le
    change riemannianExp 𝓘(ℝ, E) M (cFromV u)
      (∑ a : Fin n, w a • e a (cFromV u)) ∈ W
    rw [hrepr_sum hyA.2 w]
    exact hOmem.2.2.2.1
  have hexpM_cd :
      ContMDiffOn 𝓘(ℝ, V × V) 𝓘(ℝ, E) ∞ expM (U_A ×ˢ Metric.ball (0 : V) r₀) := by
    have hb : ContMDiffOn 𝓘(ℝ, V × V) 𝓘(ℝ, E) ∞ (fun p : V × V ↦ cFromV p.1)
        (U_A ×ˢ Metric.ball (0 : V) r₀) :=
      hcFromV_cd.comp contDiff_fst.contMDiff.contMDiffOn (fun _ hp ↦ hp.1)
    have hlift : ContMDiffOn 𝓘(ℝ, V × V) 𝓘(ℝ, E).tangent ∞
        (fun p : V × V ↦ TotalSpace.mk' E (cFromV p.1)
          (∑ a : Fin n, p.2 a • e a (cFromV p.1)))
        (U_A ×ˢ Metric.ball (0 : V) r₀) := by
      refine ContMDiffOn.sum_sectionAlong (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
        Finset.univ (fun a p ↦ p.2 a • e a (cFromV p.1)) hb fun a _ ↦ ?_
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) a).contDiff.comp
        contDiff_snd).contMDiff.contMDiffOn.smul_totalSpace
        ((he_frame.contMDiffOn a).comp hb (fun _ hp ↦ (hcFromV_mem _ hp.1).2))
    refine contMDiffOn_riemannianExp_tangentBundle.comp hlift fun p hp ↦ ?_
    have hyA : cFromV p.1 ∈ A := hcFromV_mem p.1 hp.1
    let e_y := frameOrthonormalBasis he_frame he_orth hyA.2
    have hnorm : ‖e_y.repr.symm p.2‖ < r₀ := by
      rw [LinearIsometryEquiv.norm_map]; simpa [Metric.mem_ball, dist_zero_right] using hp.2
    change (∑ a : Fin n, p.2 a • e a (cFromV p.1)) ∈
      expDomain 𝓘(ℝ, E) M (cFromV p.1)
    rw [hrepr_sum hyA.2 p.2]
    exact (hAball _ hyA _ hnorm.le).2.2.1
  let eStd : Fin n → V := fun a ↦ EuclideanSpace.single a (1 : ℝ)
  let velBasis : Fin n → Fin n → V × V → ℝ := fun d a p ↦
    ⟪e d (expM p), mfderiv 𝓘(ℝ, V × V) 𝓘(ℝ, E) expM p (0, eStd a)⟫_ℝ
  have hvelBasis_cd : ∀ d a : Fin n,
      ContDiffOn ℝ ∞ (velBasis d a) (U_A ×ˢ Metric.ball (0 : V) r₀) := fun d a ↦ by
    rw [← contMDiffOn_iff_contDiffOn]
    exact ContMDiffOn.inner_bundle (IB := 𝓘(ℝ, E)) (F := E)
      (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) (b := expM)
      ((he_frame.contMDiffOn d).comp hexpM_cd hexpM_mem)
      (hexpM_cd.contMDiffOn_totalSpaceMk_mfderiv_apply (m := ∞) (by simp)
        (hU_A_open.prod Metric.isOpen_ball) (0, eStd a))
  let rankOneV : Fin n → Fin n → (V →L[ℝ] V) := fun p q ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) q).smulRight (eStd p)
  let Aop : V × V → V → (V →L[ℝ] V) := fun p ξ ↦
    ∑ d : Fin n, ∑ a : Fin n, ∑ q : Fin n, ∑ r : Fin n,
      (-(ξ a * velBasis d a p * frameConn e d r q (expM p))) • rankOneV r q
  have hAop_apply : ∀ p ξ z r,
      (Aop p ξ z) r = -(∑ d : Fin n, ∑ a : Fin n, ∑ q : Fin n,
        ξ a * velBasis d a p * frameConn e d r q (expM p) * z q) := by
    intro p ξ z r
    change (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) r) (Aop p ξ z) = _
    simp only [Aop, sum_apply, smul_apply, rankOneV, ContinuousLinearMap.smulRight_apply,
      map_sum, map_smul, PiLp.proj_apply, eStd, PiLp.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      neg_mul, Finset.sum_neg_distrib]
    rfl
  have hAop_skew : ∀ p ∈ U_A ×ˢ Metric.ball (0 : V) r₀, ∀ ξ z : V,
      ⟪z, Aop p ξ z⟫_ℝ = 0 := by
    intro p hp ξ z
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, hAop_apply]
    let g : Fin n → Fin n → Fin n → Fin n → ℝ := fun r d a q ↦
      (ξ a * velBasis d a p * frameConn e d r q (expM p) * z q) * z r
    have hswap : ∑ r : Fin n, ∑ d : Fin n, ∑ a : Fin n, ∑ q : Fin n,
          g r d a q =
        -(∑ r : Fin n, ∑ d : Fin n, ∑ a : Fin n, ∑ q : Fin n,
          g r d a q) := by
      have hcomm :
          ∑ r, ∑ d, ∑ a, ∑ q, g r d a q = ∑ q, ∑ d, ∑ a, ∑ r, g r d a q := by
        calc ∑ r, ∑ d, ∑ a, ∑ q, g r d a q
            = ∑ d, ∑ r, ∑ a, ∑ q, g r d a q := Finset.sum_comm
          _ = ∑ d, ∑ a, ∑ r, ∑ q, g r d a q :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ d, ∑ a, ∑ q, ∑ r, g r d a q :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ d, ∑ q, ∑ a, ∑ r, g r d a q :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ q, ∑ d, ∑ a, ∑ r, g r d a q := Finset.sum_comm
      nth_rw 1 [hcomm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [g]
      rw [frameConn_skew hWopen he_frame he_orth (hexpM_mem p hp) d r q]
      ring
    have hmul : ∑ r : Fin n,
          (-(∑ d : Fin n, ∑ a : Fin n, ∑ q : Fin n,
            ξ a * velBasis d a p * frameConn e d r q (expM p) * z q)) * z r =
        -(∑ r : Fin n, ∑ d : Fin n, ∑ a : Fin n, ∑ q : Fin n,
          g r d a q) := by
      simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, g]
    rw [hmul]
    linarith
  let Param := V × V
  let State := V × (V →L[ℝ] V)
  let s : Set (Param × State) := (U_A ×ˢ Set.univ) ×ˢ (Metric.ball (0 : V) r₀ ×ˢ Set.univ)
  let f : Param × State → State := fun x ↦ (x.1.2, (Aop (x.1.1, x.2.1) x.1.2).comp x.2.2)
  have hs : IsOpen s :=
    (hU_A_open.prod isOpen_univ).prod (Metric.isOpen_ball.prod isOpen_univ)
  have hbase : ((cToV y₀, (0 : V)), ((0 : V), (1 : V →L[ℝ] V))) ∈ s :=
    ⟨⟨⟨c y₀, ⟨y₀, hy₀A, rfl⟩, rfl⟩, trivial⟩,
      Metric.mem_ball_self hr₀, trivial⟩
  have hf : ContDiffOn ℝ ((⊤ : ℕ∞) + 1) f s := by
    have hproj : MapsTo (fun x : Param × State ↦ (x.1.1, x.2.1)) s
        (U_A ×ˢ Metric.ball (0 : V) r₀) := fun x hx ↦ ⟨hx.1.1, hx.2.1⟩
    have hproj_cd : ContDiffOn ℝ ∞ (fun x : Param × State ↦ (x.1.1, x.2.1)) s :=
      ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
    have hA_cd : ContDiffOn ℝ ∞ (fun x : Param × State ↦ Aop (x.1.1, x.2.1) x.1.2) s := by
      refine ContDiffOn.sum fun d _ ↦ ContDiffOn.sum fun a _ ↦
        ContDiffOn.sum fun q _ ↦ ContDiffOn.sum fun r _ ↦ ?_
      have hξ : ContDiffOn ℝ ∞ (fun x : Param × State ↦ x.1.2 a) s :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) a).contDiff.comp
          (contDiff_snd.comp contDiff_fst)).contDiffOn
      have hvb : ContDiffOn ℝ ∞ (fun x : Param × State ↦ velBasis d a (x.1.1, x.2.1)) s :=
        (hvelBasis_cd d a).comp hproj_cd hproj
      have hfc : ContDiffOn ℝ ∞
          (fun x : Param × State ↦ frameConn e d r q (expM (x.1.1, x.2.1))) s := by
        have h1 : ContDiffOn ℝ ∞ (fun p : V × V ↦ frameConn e d r q (expM p))
            (U_A ×ˢ Metric.ball (0 : V) r₀) := by
          rw [← contMDiffOn_iff_contDiffOn]
          exact (contMDiffOn_frameConn hWopen he_frame d r q).comp hexpM_cd hexpM_mem
        exact h1.comp hproj_cd hproj
      exact ((hξ.mul hvb).mul hfc).neg.smul contDiffOn_const
    have hf_inf : ContDiffOn ℝ ∞ f s :=
      (contDiff_snd.comp contDiff_fst).contDiffOn.prodMk
        (hA_cd.clm_comp (contDiff_snd.comp contDiff_snd).contDiffOn)
    exact hf_inf.of_le (by simp)
  have hzero : ∀ᶠ y in 𝓝 ((0 : V), (1 : V →L[ℝ] V)), f ((cToV y₀, 0), y) = 0 :=
    Filter.Eventually.of_forall fun y ↦ Prod.ext rfl (by
      ext z r
      simp [f, Aop])
  obtain ⟨γ_ode, Ω_param, hΩopen, hbaseΩ, hγ_cd, _, hprop⟩ :=
    ODE.exists_contDiffOn_picard_solution (n := (⊤ : ℕ∞)) f (cToV y₀, (0 : V))
      ((0 : V), (1 : V →L[ℝ] V)) hs hbase hf hzero
  obtain ⟨U₀, hU₀_mem, B₀, hB₀_mem, hU₀B₀⟩ :=
    mem_nhds_prod_iff.1 (hΩopen.mem_nhds hbaseΩ)
  obtain ⟨U₁, hU₁sub, hU₁open, hy₀U₁⟩ := mem_nhds_iff.1 hU₀_mem
  obtain ⟨r₂, hr₂, hr₂sub⟩ := Metric.mem_nhds_iff.1 hB₀_mem
  let U_base : Set V := U₁ ∩ U_A
  have hU_base_open : IsOpen U_base := hU₁open.inter hU_A_open
  have hy₀U_base : cToV y₀ ∈ U_base :=
    ⟨hy₀U₁, ⟨c y₀, ⟨y₀, hy₀A, rfl⟩, rfl⟩⟩
  let r₁ : ℝ := min (r₀ / 2) (r₂ / 2)
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hr₀) (half_pos hr₂)
  have hr₁_lt_r₀ : 2 * r₁ ≤ r₀ := by
    have : r₁ ≤ r₀ / 2 := min_le_left _ _
    linarith
  have h2r₁_le_r₂ : 2 * r₁ ≤ r₂ := by
    have : r₁ ≤ r₂ / 2 := min_le_right _ _
    linarith
  let W₀ : Set M := A ∩ cToV ⁻¹' U_base
  have hW₀open : IsOpen W₀ := by
    have hcToV_cont : ContinuousOn cToV A :=
      (toV.continuous.comp_continuousOn ((c.continuousOn).mono (inter_subset_right.trans hWchart)))
    exact hcToV_cont.isOpen_inter_preimage hAopen hU_base_open
  have hy₀W₀ : y₀ ∈ W₀ := ⟨hy₀A, hy₀U_base⟩
  have hW₀_coord : toV '' (c '' W₀) = U_base := by
    ext u; constructor
    · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩; exact hy.2
    · intro hu
      have hyA : cFromV u ∈ A := hcFromV_mem u hu.2
      have hct : cToV (cFromV u) = u := by
        rcases hu.2 with ⟨z, ⟨y, hy, rfl⟩, rfl⟩
        simp only [cToV, cFromV, ContinuousLinearEquiv.symm_apply_apply]
        rw [c.left_inv (hWchart hy.2)]
      refine ⟨c (cFromV u), ⟨cFromV u, ⟨hyA, ?_⟩, rfl⟩, hct⟩
      change cToV (cFromV u) ∈ U_base
      rwa [hct]
  -- Step 3: construct `dom` and `logMap`.
  have hnorm_cont : Continuous fun z : TangentBundle 𝓘(ℝ, E) M ↦ ‖z.2‖ :=
    TauCeti.continuous_norm_bundle E (TangentSpace 𝓘(ℝ, E))
  set S₁ : Set (TangentBundle 𝓘(ℝ, E) M) :=
    O ∩ (TotalSpace.proj ⁻¹' W₀ ∩ {z | ‖z.2‖ < r₁})
  have hS₁open : IsOpen S₁ := hOopen.inter
    ((hW₀open.preimage (FiberBundle.continuous_proj E _)).inter
      (isOpen_lt hnorm_cont continuous_const))
  let dom : Set (M × M) := F '' S₁
  have hdom_open : IsOpen dom := by
    have hlocS :
        IsLocalDiffeomorphOn 𝓘(ℝ, E).tangent (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ F S₁ :=
      fun z ↦ z.2.1.2.1
    exact hlocS.isLocalHomeomorphOn.isOpen_image hS₁open
  have hdom_mem_iff : ∀ p : M × M, p ∈ dom ↔
      p.1 ∈ W₀ ∧ p.2 ∈ riemannianExp 𝓘(ℝ, E) M p.1 '' Metric.ball 0 r₁ := by
    rintro ⟨y, x⟩; constructor
    · rintro ⟨⟨q, v⟩, ⟨-, hqW₀, hvr₁⟩, hFq⟩
      simp only [F, Prod.mk.injEq] at hFq
      obtain ⟨rfl, rfl⟩ := hFq
      exact ⟨hqW₀, v, mem_ball_zero_iff.2 hvr₁, rfl⟩
    · rintro ⟨hyW₀, v, hv, hx⟩
      dsimp only at hyW₀ hx
      have hvr₁ : ‖v‖ < r₁ := mem_ball_zero_iff.1 hv
      have hvr₀ : ‖v‖ ≤ r₀ := by linarith
      exact ⟨TotalSpace.mk' E y v, ⟨hAball y hyW₀.1 v hvr₀, hyW₀, hvr₁⟩,
        Prod.ext rfl hx⟩
  have hdom_sub_src : dom ⊆ hloc.localInverse.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact hz.1.2.2.2.2
  let logMap : M × M → V := fun p ↦
    WithLp.toLp 2 (fun a ↦ ⟪e a (hloc.localInverse p).proj, (hloc.localInverse p).2⟫_ℝ)
  have hlogMap_cd : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, V) ∞ logMap dom := by
    have hinv_cd : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent ∞
        hloc.localInverse dom := hloc.contMDiffOn_localInverse.mono hdom_sub_src
    have hproj_cd : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (fun p ↦ (hloc.localInverse p).proj) dom :=
      (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, E))).comp_contMDiffOn hinv_cd
    have hproj_maps : MapsTo (fun p ↦ (hloc.localInverse p).proj) dom W := by
      rintro _ ⟨z, hz, rfl⟩
      change (hloc.localInverse (F z)).proj ∈ W
      rw [hloc.localInverse_left_inv hz.1.1]
      exact hz.2.1.1.2
    have hcomp_cd : ∀ a : Fin n,
        ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
          (fun p ↦ ⟪e a (hloc.localInverse p).proj, (hloc.localInverse p).2⟫_ℝ) dom :=
      fun a ↦
        ContMDiffOn.inner_bundle (IB := 𝓘(ℝ, E)) (F := E)
          (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
          (b := fun p ↦ (hloc.localInverse p).proj)
          ((he_frame.contMDiffOn a).comp hproj_cd hproj_maps) hinv_cd
    have hsum : logMap = fun p ↦ ∑ a : Fin n,
        ⟪e a (hloc.localInverse p).proj, (hloc.localInverse p).2⟫_ℝ • eStd a := by
      funext p; ext a
      change ⟪e a (hloc.localInverse p).proj, (hloc.localInverse p).2⟫_ℝ =
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) a)
          (∑ b : Fin n,
            ⟪e b (hloc.localInverse p).proj, (hloc.localInverse p).2⟫_ℝ • eStd b)
      simp [map_sum, map_smul, PiLp.proj_apply, eStd, PiLp.single_apply]
    rw [hsum]
    have hfn : ∀ s' : Finset (Fin n),
        ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, V) ∞
          (fun p ↦ ∑ a ∈ s',
            ⟪e a (hloc.localInverse p).proj, (hloc.localInverse p).2⟫_ℝ • eStd a) dom := by
      intro s'; classical
      induction s' using Finset.induction_on with
      | empty => simpa using contMDiffOn_const (c := (0 : V))
      | insert a s' ha ih =>
        have : (fun p ↦ ∑ b ∈ insert a s',
              ⟪e b (hloc.localInverse p).proj, (hloc.localInverse p).2⟫_ℝ • eStd b) =
            fun p ↦ ⟪e a (hloc.localInverse p).proj, (hloc.localInverse p).2⟫_ℝ • eStd a +
              ∑ b ∈ s',
                ⟪e b (hloc.localInverse p).proj, (hloc.localInverse p).2⟫_ℝ • eStd b := by
          funext p; exact Finset.sum_insert ha
        rw [this]
        exact ((hcomp_cd a).smul contMDiffOn_const).add ih
    exact hfn Finset.univ
  have hlogMap_eq : ∀ y (hy : y ∈ W₀) (v : TangentSpace 𝓘(ℝ, E) y),
      v ∈ Metric.ball 0 r₁ →
      logMap (y, riemannianExp 𝓘(ℝ, E) M y v) =
        (frameOrthonormalBasis he_frame he_orth hy.1.2).repr v := by
    intro y hy v hv
    have hvO : TotalSpace.mk' E y v ∈ O :=
      hAball y hy.1 v (by have := mem_ball_zero_iff.1 hv; linarith)
    have hli : hloc.localInverse (y, riemannianExp 𝓘(ℝ, E) M y v) = TotalSpace.mk' E y v :=
      hloc.localInverse_left_inv hvO.1
    ext a
    change ⟪e a (hloc.localInverse (y, riemannianExp 𝓘(ℝ, E) M y v)).proj,
        (hloc.localInverse (y, riemannianExp 𝓘(ℝ, E) M y v)).2⟫_ℝ =
      ((frameOrthonormalBasis he_frame he_orth hy.1.2).repr v).ofLp a
    rw [hli, OrthonormalBasis.repr_apply_apply,
      frameOrthonormalBasis_apply he_frame he_orth hy.1.2 a]
  -- Step 4: extract the smooth radial transition matrix and apply `radialMat_picard_eq`.
  let evalHalf : C(Set.Icc (0 : ℝ) 1, State) →L[ℝ] (V →L[ℝ] V) :=
    (ContinuousLinearMap.snd ℝ V (V →L[ℝ] V)).comp
      (ContinuousMap.evalCLM ℝ
        (⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1))
  let radialMat : V × V → Fin n → Fin n → ℝ := fun p b a ↦
    (evalHalf (γ_ode (p.1, (2 : ℝ) • p.2)) (eStd a)) b
  have hradialMat_cd : ContDiffOn ℝ ∞ radialMat (U_base ×ˢ Metric.ball (0 : V) r₁) := by
    have hmaps : MapsTo (fun p : V × V ↦ (p.1, (2 : ℝ) • p.2))
        (U_base ×ˢ Metric.ball (0 : V) r₁) Ω_param := by
      rintro ⟨u, ξ⟩ ⟨hu, hξ⟩
      refine hU₀B₀ ⟨hU₁sub hu.1, hr₂sub ?_⟩
      rw [Metric.mem_ball, dist_zero_right] at hξ ⊢
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    have hγ_inf : ContDiffOn ℝ ∞ γ_ode Ω_param := hγ_cd.of_le (by simp)
    have hscale_cd : ContDiffOn ℝ ∞ (fun p : V × V ↦ (p.1, (2 : ℝ) • p.2))
        (U_base ×ˢ Metric.ball (0 : V) r₁) :=
      (contDiff_fst.prodMk (contDiff_const (c := (2 : ℝ)).smul contDiff_snd)).contDiffOn
    have hM_cd : ContDiffOn ℝ ∞ (fun p : V × V ↦ evalHalf (γ_ode (p.1, (2 : ℝ) • p.2)))
        (U_base ×ˢ Metric.ball (0 : V) r₁) :=
      evalHalf.contDiff.comp_contDiffOn (hγ_inf.comp hscale_cd hmaps)
    rw [contDiffOn_pi]
    intro b
    rw [contDiffOn_pi]
    intro a
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) b).contDiff.comp
      (ContinuousLinearMap.apply ℝ V (eStd a)).contDiff).comp_contDiffOn hM_cd
  have hradialMat_eq :
      ∀ y (hy : y ∈ W₀) (ξ : V), ξ ∈ Metric.ball 0 r₁ → ∀ b a : Fin n,
      let h := (hA_norm y hy.1).ball (Metric.ball_subset_ball (by linarith)) hr₁_pos
      let e_y := frameOrthonormalBasis he_frame he_orth hy.1.2
      let x := riemannianExp 𝓘(ℝ, E) M y (e_y.repr.symm ξ)
      radialMat (cToV y, ξ) b a = ⟪e b x, radialParallelFrame h e_y a x⟫_ℝ := by
    intro y hy ξ hξ b a
    have hξ₂_r₂ : (2 : ℝ) • ξ ∈ Metric.ball (0 : V) r₂ := by
      rw [Metric.mem_ball, dist_zero_right] at hξ ⊢
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    have hparam_mem : (cToV y, (2 : ℝ) • ξ) ∈ Ω_param :=
      hU₀B₀ ⟨hU₁sub hy.2.1, hr₂sub hξ₂_r₂⟩
    have hp := hprop (cToV y, (2 : ℝ) • ξ) hparam_mem
    have hγ0 : γ_ode (cToV y, (2 : ℝ) • ξ) ⟨0, le_rfl, zero_le_one⟩ = (0, 1) := by
      simpa only [intervalIntegral.integral_same, add_zero] using
        hp.2.1 ⟨0, le_rfl, zero_le_one⟩
    have hfst : ∀ t : Set.Icc (0 : ℝ) 1, (γ_ode (cToV y, (2 : ℝ) • ξ) t).1 =
        (t : ℝ) • ((2 : ℝ) • ξ) := fun t ↦ by
      have hpic := congrArg Prod.fst (hp.2.1 t)
      have hfst_int :
          (∫ r in (0 : ℝ)..t, f ((cToV y, (2 : ℝ) • ξ),
            γ_ode (cToV y, (2 : ℝ) • ξ) (projIcc 0 1 zero_le_one r))).1 =
          ∫ r in (0 : ℝ)..t, (2 : ℝ) • ξ := by
        have hint : IntervalIntegrable
            (fun r : ℝ ↦ f ((cToV y, (2 : ℝ) • ξ), γ_ode (cToV y, (2 : ℝ) • ξ)
              (projIcc 0 1 zero_le_one r)))
            MeasureTheory.volume (0 : ℝ) t :=
          (hf.continuousOn.comp_continuous (by fun_prop) (fun r ↦ hp.1 _)).intervalIntegrable _ _
        exact ((ContinuousLinearMap.fst ℝ V (V →L[ℝ] V)).intervalIntegral_comp_comm hint).symm
      rw [Prod.fst_add, hfst_int, intervalIntegral.integral_const, sub_zero, zero_add] at hpic
      exact hpic
    have hexpM_u : ∀ w : V, expM (cToV y, w) =
        riemannianExp 𝓘(ℝ, E) M y
          ((frameOrthonormalBasis he_frame he_orth hy.1.2).repr.symm w) :=
      fun w ↦ by
        have hcFrom_u : cFromV (cToV y) = y := by
          simp only [cFromV, cToV, ContinuousLinearEquiv.symm_apply_apply]
          exact c.left_inv (hWchart hy.1.2)
        change riemannianExp 𝓘(ℝ, E) M (cFromV (cToV y))
            (∑ c' : Fin n, w c' • e c' (cFromV (cToV y))) = _
        rw [hcFrom_u, hrepr_sum hy.1.2 w]
    exact radialMat_picard_eq hWopen he_frame he_orth hU_A_open hr₁_pos hr₁_lt_r₀
      hexpM_mem hexpM_cd hAop_apply hAop_skew hy.1.2 hy.2.2 (hA_norm y hy.1) hexpM_u
      hξ hγ0 hfst hp.2.2.1 b a
  -- Step 5: assemble the `NormalFramePatch`.
  refine ⟨{
    center := y₀
    toV := toV
    frameSet := W
    isOpen_frameSet := hWopen
    frameSet_subset_chart := hWchart
    frame := e
    isLocalFrame := he_frame
    orthonormal := he_orth
    posOriented := he_pos
    baseSet := W₀
    isOpen_baseSet := hW₀open
    center_mem_baseSet := hy₀W₀
    baseSet_subset_frameSet := inter_subset_left.trans inter_subset_right
    radius := r₁
    radius_pos := hr₁_pos
    normalDomain := fun y hy ↦
      (hA_norm y hy.1).ball (Metric.ball_subset_ball (by linarith)) hr₁_pos
    exp_mapsTo := fun y hy v hv ↦ by
      have hvr₀ : ‖v‖ ≤ r₀ := by have := mem_ball_zero_iff.1 hv; linarith
      exact (hAball y hy.1 v hvr₀).2.2.2.1
    dom := dom
    isOpen_dom := hdom_open
    mem_dom_iff := hdom_mem_iff
    logMap := logMap
    contMDiffOn_logMap := hlogMap_cd
    logMap_eq := hlogMap_eq
    radialMat := radialMat
    contDiffOn_radialMat := by rw [hW₀_coord]; exact hradialMat_cd
    radialMat_eq := hradialMat_eq
  }, rfl⟩

end PatchStructure

end PaperLib

end
