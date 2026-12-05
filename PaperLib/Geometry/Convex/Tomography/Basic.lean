module

public import PaperLib.Geometry.Convex.Polar
public import PaperLib.Geometry.Convex.SmoothBody
public import PaperLib.Geometry.Convex.StarBody
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Convex Tomography Foundations: Bodies, Rotations, Sections, Projections, and Polarity

Foundational definitions and duality results for geometric tomography on real normed and inner
product spaces:
- **Bodies & central symmetry**: `PaperLib.Convex.IsBody` (`PaperLib.ConvexBody.isBody`,
  `PaperLib.Convex.IsStarBody.isBody`) and `PaperLib.Convex.IsCentrallySymmetric` (translation,
  isometry, `PaperLib.ConvexBody.IsOriginSymmetric.isCentrallySymmetric`).
- **Rotations & subspace rotations**: `PaperLib.LinearIsometryEquiv.IsRotation` ($\det = 1$ in
  finite-dimensional real normed spaces), `PaperLib.LinearIsometryEquiv.IsSubspaceRotation`,
  `(ℝ ∙ ξ)ᗮ.starProjection` commutation, reflection non-example, and
  `PaperLib.LinearIsometryEquiv.planarHalfTurn3D`.
- **Hyperplane sections, projections & polarity**: `PaperLib.Convex.hyperplaneSection`,
  `PaperLib.Convex.hyperplaneProj`, `PaperLib.ConvexBody.hyperplaneProj`,
  `PaperLib.Convex.subspacePolar`, polar radial–support duality, continuous-linear equivariance,
  inclusion/equality characterizations, and section–projection polarity.
- **Continual Rubik's Cube property**: `PaperLib.Convex.HasContinualRubikProperty` and
  `PaperLib.ConvexBody.HasContinualRubikProperty` on `EuclideanSpace ℝ (Fin 3)`, with closed-ball
  and punctured-ball witnesses.
-/

open Filter Metric Set
open scoped Pointwise RealInnerProductSpace Topology

/-! ### Private analytic helpers -/

private lemma starProjection_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U V : Submodule ℝ E} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (h : U = V) (x : E) : U.starProjection x = V.starProjection x := by subst h; rfl

private lemma starProjection_orthogonal_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ξ x : E) :
    (ℝ ∙ (-ξ))ᗮ.starProjection x = (ℝ ∙ ξ)ᗮ.starProjection x :=
  starProjection_congr (by ext y; simp [Submodule.mem_orthogonal_singleton_iff_inner_right]) x

private lemma inner_starProjection_eq_of_mem_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ξ x u : E} (hu : u ∈ (ℝ ∙ ξ)ᗮ) :
    inner ℝ ((ℝ ∙ ξ)ᗮ.starProjection x) u = inner ℝ x u := by
  have h : inner ℝ (x - (ℝ ∙ ξ)ᗮ.starProjection x) u = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp ((ℝ ∙ ξ)ᗮ.sub_starProjection_mem_orthogonal x) u hu
  rw [inner_sub_left] at h; linarith

private lemma subset_image_iff_symm_image_subset {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : E ≃ₗᵢ[ℝ] E) (A B : Set E) : B ⊆ φ '' A ↔ φ.symm '' B ⊆ A :=
  ⟨fun h _ ⟨y, hy, hyeq⟩ ↦ let ⟨z, hz, hzy⟩ := h hy; by rwa [← hyeq, ← hzy, φ.symm_apply_apply],
   fun h y hy ↦ ⟨φ.symm y, h ⟨y, hy, rfl⟩, φ.apply_symm_apply y⟩⟩

private lemma exists_unit_orthogonal_finThree (u : EuclideanSpace ℝ (Fin 3)) :
    ∃ ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, u ∈ (ℝ ∙ ξ)ᗮ := by
  have hspan : Module.finrank ℝ (ℝ ∙ u) ≤ 1 := by
    by_cases hu : u = 0
    · rw [show (ℝ ∙ u) = ⊥ by ext x; simp [hu], finrank_bot]; exact zero_le_one
    · rw [finrank_span_singleton hu]
  have hdim : 2 ≤ Module.finrank ℝ (ℝ ∙ u)ᗮ := by
    have := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    have : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
    omega
  obtain ⟨w, hw, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show (ℝ ∙ u)ᗮ ≠ ⊥ from fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega)
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  refine ⟨‖w‖⁻¹ • w, by rw [mem_sphere_zero_iff_norm, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne'], ?_⟩
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_smul_left, real_inner_comm,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw, mul_zero]

namespace PaperLib

/-! ### Topological bodies (`PaperLib.Convex.IsBody`) -/

namespace Convex

section IsBody
variable {E : Type*} [TopologicalSpace E]
/-- A subset $K \subseteq E$ is a *body* if it is compact, has nonempty interior, and equals the
closure of its interior. -/
public def IsBody (K : Set E) : Prop :=
  IsCompact K ∧ (interior K).Nonempty ∧ closure (interior K) = K

public theorem isBody_iff {K : Set E} :
    IsBody K ↔ IsCompact K ∧ (interior K).Nonempty ∧ closure (interior K) = K := Iff.rfl

public theorem IsBody.isCompact {K : Set E} (hK : IsBody K) : IsCompact K := hK.1

public theorem IsBody.nonempty_interior {K : Set E} (hK : IsBody K) :
    (interior K).Nonempty := hK.2.1

public theorem IsBody.closure_interior_eq {K : Set E} (hK : IsBody K) :
    closure (interior K) = K := hK.2.2

public theorem IsBody.isClosed {K : Set E} (hK : IsBody K) : IsClosed K :=
  hK.2.2 ▸ isClosed_closure

public theorem IsBody.nonempty {K : Set E} (hK : IsBody K) : K.Nonempty :=
  hK.2.1.mono interior_subset

public theorem IsBody.image_homeomorph {F : Type*} [TopologicalSpace F] {K : Set E} (hK : IsBody K)
    (e : E ≃ₜ F) : IsBody (e '' K) :=
  ⟨hK.1.image e.continuous, by rw [← e.image_interior]; exact hK.2.1.image e,
    by rw [← e.image_interior, ← e.image_closure, hK.2.2]⟩
end IsBody

section IsBodyBridges
/-- Every star body in a real normed space is a `PaperLib.Convex.IsBody`. -/
public theorem IsStarBody.isBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Set E} (hL : _root_.Convex.IsStarBody L) : IsBody L := by
  refine ⟨hL.isCompact, ⟨0, hL.zero_mem_interior⟩, Subset.antisymm
    (closure_minimal interior_subset hL.isClosed) fun x hx ↦ ?_⟩
  by_cases hx0 : x = 0
  · exact hx0 ▸ subset_closure hL.zero_mem_interior
  · have hrc : ContinuousOn (fun y : E ↦ _root_.Convex.radialFun L (‖y‖⁻¹ • y))
        ({0}ᶜ : Set E) :=
      hL.continuousOn_radialFun.comp
        ((continuous_norm.continuousOn.inv₀ fun _ hy ↦ norm_ne_zero_iff.mpr hy).smul
          continuousOn_id)
        fun y hy ↦ smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hy)) hy
    rw [Metric.mem_closure_iff]; intro ε hε
    have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let δ : ℝ := min (1 / 2) (ε / (2 * ‖x‖))
    have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
    let t : ℝ := 1 - δ
    have ht : 0 < t := sub_pos.mpr ((min_le_left _ _).trans_lt (by norm_num))
    have htx_ne : t • x ≠ 0 := smul_ne_zero ht.ne' hx0
    have hlt : ‖t • x‖ < _root_.Convex.radialFun L (‖t • x‖⁻¹ • (t • x)) := by
      rw [show ‖t • x‖⁻¹ • (t • x) = ‖x‖⁻¹ • x by
        rw [norm_smul, Real.norm_of_nonneg ht.le, mul_inv, smul_smul,
          mul_comm t⁻¹ ‖x‖⁻¹, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one],
        norm_smul, Real.norm_of_nonneg ht.le]
      exact (mul_lt_of_lt_one_left hxnorm (sub_lt_self 1 hδ)).trans_le
        ((_root_.Convex.mem_iff_norm_le_radialFun hL.isCompact hL.starConvex hx0).mp hx)
    refine ⟨t • x, mem_interior_iff_mem_nhds.mpr ?_, ?_⟩
    · filter_upwards [isOpen_ne.mem_nhds htx_ne,
        continuous_norm.continuousAt.eventually_lt (hrc.continuousAt (isOpen_ne.mem_nhds htx_ne))
          hlt] with z hz0 hzlt
      exact (_root_.Convex.mem_iff_norm_le_radialFun hL.isCompact hL.starConvex hz0).mpr hzlt.le
    · rw [dist_eq_norm, show x - t • x = δ • x by rw [show t = 1 - δ from rfl, sub_smul,
        one_smul, sub_sub_cancel], norm_smul, Real.norm_of_nonneg hδ.le]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hxnorm.le).trans_lt
        (by rw [show ε / (2 * ‖x‖) * ‖x‖ = ε / 2 by field_simp [hxnorm.ne']]; exact half_lt_self hε)

/-- In a proper real normed space, every positive-radius closed ball is a
`PaperLib.Convex.IsBody`. -/
public theorem isBody_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (c : E) {r : ℝ} (hr : 0 < r) : IsBody (Metric.closedBall c r) := by
  have hc : c ∈ interior (Metric.closedBall c r) :=
    mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds c hr)
  exact ⟨isCompact_closedBall c r, ⟨c, hc⟩,
    ((convex_closedBall c r).closure_interior_eq_closure_of_nonempty_interior ⟨c, hc⟩).trans
      isClosed_closedBall.closure_eq⟩

/-- Positive witness: `[-1, 1] ⊆ ℝ` is a `PaperLib.Convex.IsBody`. -/
public theorem isBody_closedBall_real : IsBody (Metric.closedBall (0 : ℝ) 1) :=
  isBody_closedBall (0 : ℝ) zero_lt_one

/-- Negative witness: `{0} ⊆ ℝ` is not a `PaperLib.Convex.IsBody` (empty interior). -/
public theorem not_isBody_singleton_real : ¬ IsBody ({0} : Set ℝ) := by
  rintro ⟨_, ⟨x, hx⟩, _⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hmem : x + ε / 2 ∈ ({0} : Set ℝ) := interior_subset (hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    exact half_lt_self hε))
  simp [show x = 0 from interior_subset hx] at hmem; linarith
end IsBodyBridges

/-! ### Central symmetry (`PaperLib.Convex.IsCentrallySymmetric`) -/

section IsCentrallySymmetric
variable {E : Type*} [AddCommGroup E]
/-- A subset $K \subseteq E$ is *centrally symmetric* if some $c \in E$ has
$(x \mapsto 2 c - x) '' K = K$. -/
public def IsCentrallySymmetric (K : Set E) : Prop :=
  ∃ c : E, (fun x : E ↦ 2 • c - x) '' K = K

public theorem isCentrallySymmetric_iff {K : Set E} :
    IsCentrallySymmetric K ↔ ∃ c : E, (fun x : E ↦ 2 • c - x) '' K = K := Iff.rfl

/-- Elementwise characterization via the involution $x \mapsto 2 c - x$. -/
public theorem isCentrallySymmetric_iff_forall {K : Set E} :
    IsCentrallySymmetric K ↔ ∃ c : E, ∀ x : E, x ∈ K → 2 • c - x ∈ K :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun x hx ↦ hc ▸ ⟨x, hx, rfl⟩⟩, fun ⟨c, hc⟩ ↦ ⟨c, by
    ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hc x hx, fun hy ↦ ⟨2 • c - y, hc y hy, by abel_nf⟩⟩⟩⟩

/-- Central symmetry is invariant under translation `a +ᵥ K`. -/
public theorem isCentrallySymmetric_vadd_iff (a : E) (K : Set E) :
    IsCentrallySymmetric (a +ᵥ K) ↔ IsCentrallySymmetric K := by
  simp only [isCentrallySymmetric_iff_forall]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c - a, fun x hx ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ⟨a + c, fun _ ⟨x, hx, hxy⟩ ↦ ?_⟩⟩
  · obtain ⟨y, hy, hy_eq⟩ := hc (a + x) (vadd_mem_vadd_set hx)
    change a + y = 2 • c - (a + x) at hy_eq
    rwa [← show y = 2 • (c - a) - x by
      rw [smul_sub, two_smul, two_smul, ← add_sub_cancel_left a y, hy_eq, two_smul]; abel]
  · refine ⟨2 • c - x, hc x hx, ?_⟩
    rw [← hxy]; change a + (2 • c - x) = 2 • (a + c) - (a + x); rw [smul_add, two_smul, two_smul]
    abel

/-- Additive homomorphisms preserve central symmetry. -/
public theorem IsCentrallySymmetric.image_addMonoidHom {F : Type*} [AddCommGroup F] (f : E →+ F)
    {K : Set E} (hK : IsCentrallySymmetric K) : IsCentrallySymmetric (f '' K) := by
  obtain ⟨c, hc⟩ := isCentrallySymmetric_iff_forall.mp hK
  exact isCentrallySymmetric_iff_forall.mpr ⟨f c, fun _ ⟨x, hx, hxy⟩ ↦
    ⟨2 • c - x, hc x hx, by rw [← hxy, map_sub, map_nsmul]⟩⟩
end IsCentrallySymmetric

section IsCentrallySymmetricBridges
/-- Linear isometric equivalences preserve central symmetry in both directions. -/
public theorem isCentrallySymmetric_image_linearIsometryEquiv_iff {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : E ≃ₗᵢ[ℝ] F) (K : Set E) : IsCentrallySymmetric (φ '' K) ↔ IsCentrallySymmetric K :=
  ⟨fun h ↦ (show φ.symm '' (φ '' K) = K by rw [← image_comp]; simp) ▸
      h.image_addMonoidHom φ.symm.toLinearEquiv.toAddMonoidHom,
   fun h ↦ h.image_addMonoidHom φ.toLinearEquiv.toAddMonoidHom⟩

/-- Every closed ball `Metric.closedBall c r` in a seminormed group is centrally symmetric. -/
public theorem isCentrallySymmetric_closedBall {E : Type*} [SeminormedAddCommGroup E]
    (c : E) (r : ℝ) : IsCentrallySymmetric (Metric.closedBall c r) :=
  isCentrallySymmetric_iff_forall.mpr ⟨c, fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
    rwa [show (2 • c - x) - c = -(x - c) by rw [two_smul]; abel, norm_neg]⟩

/-- Positive witness: `[-1, 1] ⊆ ℝ` is centrally symmetric. -/
public theorem isCentrallySymmetric_closedBall_real :
    IsCentrallySymmetric (Metric.closedBall (0 : ℝ) 1) := isCentrallySymmetric_closedBall (0 : ℝ) 1

/-- Negative witness: the 3-point set `{0, 1, 3} ⊆ ℝ` is not centrally symmetric. -/
public theorem not_isCentrallySymmetric_threePoints_real :
    ¬ IsCentrallySymmetric ({0, 1, 3} : Set ℝ) := by
  rw [isCentrallySymmetric_iff_forall]; rintro ⟨c, hc⟩
  have h0 := hc 0 (by simp); have h1 := hc 1 (by simp); have h3 := hc 3 (by simp)
  simp only [mem_insert_iff, mem_singleton_iff, two_smul, sub_zero] at h0 h1 h3
  rcases h0 with h0 | h0 | h0 <;> rcases h3 with h3 | h3 | h3 <;>
    rcases h1 with h1 | h1 | h1 <;> linarith
end IsCentrallySymmetricBridges

end Convex

namespace ConvexBody
/-- Every convex body with nonempty interior in a Hausdorff real TVS is a
`PaperLib.Convex.IsBody`. -/
public theorem isBody {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] {K : _root_.ConvexBody V}
    (hK : (interior (K : Set V)).Nonempty) : Convex.IsBody (K : Set V) :=
  ⟨K.isCompact, hK,
    (K.convex.closure_interior_eq_closure_of_nonempty_interior hK).trans K.isClosed.closure_eq⟩

/-- Every origin-symmetric convex body is centrally symmetric (with center `0`). -/
public theorem IsOriginSymmetric.isCentrallySymmetric {V : Type*}
    [TopologicalSpace V] [AddCommGroup V] [Module ℝ V] {K : _root_.ConvexBody V}
    (hK : K.IsOriginSymmetric) : Convex.IsCentrallySymmetric (K : Set V) :=
  Convex.isCentrallySymmetric_iff_forall.mpr ⟨0, fun x hx ↦ by simpa using hK.neg_mem hx⟩
end ConvexBody

/-! ### Rotations and subspace rotations (`PaperLib.LinearIsometryEquiv`) -/

namespace LinearIsometryEquiv

/-- A linear isometric equivalence $\varphi : E \simeq_{\mathrm{li}} E$ on a finite-dimensional
real normed space is a *rotation* ($\varphi \in SO(E)$) if its determinant equals $1$. -/
public noncomputable def IsRotation {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (φ : E ≃ₗᵢ[ℝ] E) : Prop :=
  (LinearMap.toMatrix (Module.finBasis ℝ E) (Module.finBasis ℝ E) φ.toLinearMap).det = 1

section IsRotation
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
public theorem isRotation_iff {φ : E ≃ₗᵢ[ℝ] E} :
    IsRotation φ ↔ LinearMap.det φ.toLinearMap = 1 := by
  rw [IsRotation, LinearMap.det_toMatrix]

public theorem isRotation_refl : IsRotation (_root_.LinearIsometryEquiv.refl ℝ E) :=
  isRotation_iff.mpr LinearMap.det_id

public theorem IsRotation.symm {φ : E ≃ₗᵢ[ℝ] E} (hφ : IsRotation φ) : IsRotation φ.symm := by
  rw [isRotation_iff] at hφ ⊢
  have h : LinearMap.det φ.symm.toLinearMap * LinearMap.det φ.toLinearMap = 1 := by
    rw [← LinearMap.det_comp, show φ.symm.toLinearMap.comp φ.toLinearMap = LinearMap.id by
      ext x; simp, LinearMap.det_id]
  simpa [hφ] using h

public theorem IsRotation.trans {φ ψ : E ≃ₗᵢ[ℝ] E} (hφ : IsRotation φ) (hψ : IsRotation ψ) :
    IsRotation (φ.trans ψ) := by
  rw [isRotation_iff] at hφ hψ ⊢
  change LinearMap.det (ψ.toLinearMap.comp φ.toLinearMap) = 1
  rw [LinearMap.det_comp, hψ, hφ, mul_one]

/-- Conjugation by any linear isometry equivalence preserves the rotation property. -/
public theorem isRotation_conj (ψ φ : E ≃ₗᵢ[ℝ] E) :
    IsRotation (ψ.symm.trans (φ.trans ψ)) ↔ IsRotation φ := by
  rw [isRotation_iff, isRotation_iff]
  have hmul : LinearMap.det ψ.toLinearMap * LinearMap.det ψ.symm.toLinearMap = 1 := by
    rw [← LinearMap.det_comp, show ψ.toLinearMap.comp ψ.symm.toLinearMap = LinearMap.id by
      ext x; simp, LinearMap.det_id]
  rw [show LinearMap.det (ψ.symm.trans (φ.trans ψ)).toLinearMap = LinearMap.det φ.toLinearMap by
    change LinearMap.det (ψ.toLinearMap.comp (φ.toLinearMap.comp ψ.symm.toLinearMap)) = _
    rw [LinearMap.det_comp, LinearMap.det_comp]
    linear_combination LinearMap.det φ.toLinearMap * hmul]
end IsRotation

section ReflectionNonExample
/-- Reflection across `(ℝ ∙ v)ᗮ` (`v ≠ 0`) has determinant `-1` and is not a rotation. -/
public theorem not_isRotation_reflection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {v : E} (hv : v ≠ 0) :
    ¬ IsRotation (Submodule.reflection (ℝ ∙ v)ᗮ) := by
  rw [isRotation_iff, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton hv, pow_one]; norm_num

/-- Concrete negative witness on `EuclideanSpace ℝ (Fin 3)`: reflection across `(ℝ ∙ e₀)ᗮ`. -/
public theorem not_isRotation_reflection_finThree :
    ¬ IsRotation (Submodule.reflection (ℝ ∙ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))ᗮ) :=
  not_isRotation_reflection (by simp)
end ReflectionNonExample

/-- A linear isometric equivalence $\varphi : E \simeq_{\mathrm{li}} E$ on a finite-dimensional
real inner product space is a *subspace rotation* around $\xi \in E$
($\varphi \in SO(n - 1, \xi^\perp)$) if $\varphi$ is a rotation fixing $\xi$. -/
public def IsSubspaceRotation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (ξ : E) (φ : E ≃ₗᵢ[ℝ] E) : Prop :=
  IsRotation φ ∧ φ ξ = ξ

section IsSubspaceRotation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
public theorem isSubspaceRotation_iff {ξ : E} {φ : E ≃ₗᵢ[ℝ] E} :
    IsSubspaceRotation ξ φ ↔ IsRotation φ ∧ φ ξ = ξ := Iff.rfl

public theorem IsSubspaceRotation.isRotation {ξ : E} {φ : E ≃ₗᵢ[ℝ] E}
    (hφ : IsSubspaceRotation ξ φ) : IsRotation φ := hφ.1

public theorem IsSubspaceRotation.map_axis {ξ : E} {φ : E ≃ₗᵢ[ℝ] E}
    (hφ : IsSubspaceRotation ξ φ) : φ ξ = ξ := hφ.2

public theorem isSubspaceRotation_refl (ξ : E) :
    IsSubspaceRotation ξ (_root_.LinearIsometryEquiv.refl ℝ E) := ⟨isRotation_refl, rfl⟩

public theorem IsSubspaceRotation.symm {ξ : E} {φ : E ≃ₗᵢ[ℝ] E} (hφ : IsSubspaceRotation ξ φ) :
    IsSubspaceRotation ξ φ.symm := ⟨hφ.1.symm, (φ.symm_apply_eq).mpr hφ.2.symm⟩

public theorem IsSubspaceRotation.trans {ξ : E} {φ ψ : E ≃ₗᵢ[ℝ] E}
    (hφ : IsSubspaceRotation ξ φ) (hψ : IsSubspaceRotation ξ ψ) :
    IsSubspaceRotation ξ (φ.trans ψ) := ⟨hφ.1.trans hψ.1, by simp [hφ.2, hψ.2]⟩

public theorem isSubspaceRotation_neg_iff {ξ : E} {φ : E ≃ₗᵢ[ℝ] E} :
    IsSubspaceRotation (-ξ) φ ↔ IsSubspaceRotation ξ φ := by
  simp [isSubspaceRotation_iff, map_neg]

/-- Conjugating a subspace rotation around `ξ` by `ψ` yields a subspace rotation around `ψ ξ`. -/
public theorem isSubspaceRotation_conj (ψ φ : E ≃ₗᵢ[ℝ] E) (ξ : E) :
    IsSubspaceRotation (ψ ξ) (ψ.symm.trans (φ.trans ψ)) ↔ IsSubspaceRotation ξ φ := by
  rw [isSubspaceRotation_iff, isSubspaceRotation_iff, isRotation_conj]
  exact and_congr_right fun _ ↦ by
    simp only [_root_.LinearIsometryEquiv.trans_apply, _root_.LinearIsometryEquiv.symm_apply_apply]
    exact ⟨fun h ↦ ψ.injective h, congrArg ψ⟩

omit [FiniteDimensional ℝ E] in
/-- Any linear isometry fixing `ξ` preserves membership in `(ℝ ∙ ξ)ᗮ`. -/
public theorem mem_orthogonal_iff_of_map_eq {ξ : E} {φ : E ≃ₗᵢ[ℝ] E} (hξ : φ ξ = ξ) (x : E) :
    φ x ∈ (ℝ ∙ ξ)ᗮ ↔ x ∈ (ℝ ∙ ξ)ᗮ := by
  simp only [Submodule.mem_orthogonal_singleton_iff_inner_right]
  conv_lhs => rw [← hξ]
  rw [φ.inner_map_map]

omit [FiniteDimensional ℝ E] in
/-- Any linear isometry fixing `ξ` commutes with orthogonal projection onto `(ℝ ∙ ξ)ᗮ`. -/
public theorem map_starProjection_of_map_eq {ξ : E} {φ : E ≃ₗᵢ[ℝ] E} (hξ : φ ξ = ξ) (x : E) :
    φ ((ℝ ∙ ξ)ᗮ.starProjection x) = (ℝ ∙ ξ)ᗮ.starProjection (φ x) := by
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
    (Submodule.orthogonal_orthogonal (ℝ ∙ ξ) ▸ (ℝ ∙ ξ)ᗮ.sub_starProjection_mem_orthogonal x)
  have hx : x = (ℝ ∙ ξ)ᗮ.starProjection x + t • ξ := by rw [ht]; abel
  have hp := (mem_orthogonal_iff_of_map_eq hξ _).mpr (Submodule.starProjection_apply_mem _ x)
  symm
  calc (ℝ ∙ ξ)ᗮ.starProjection (φ x)
      = (ℝ ∙ ξ)ᗮ.starProjection (φ ((ℝ ∙ ξ)ᗮ.starProjection x) + t • ξ) := by
          conv_lhs => rw [hx]; rw [map_add, map_smul, hξ]
    _ = (ℝ ∙ ξ)ᗮ.starProjection (φ ((ℝ ∙ ξ)ᗮ.starProjection x)) := by
          rw [(ℝ ∙ ξ)ᗮ.starProjection.map_add, (ℝ ∙ ξ)ᗮ.starProjection.map_smul,
            Submodule.starProjection_orthogonalComplement_singleton_eq_zero, smul_zero, add_zero]
    _ = φ ((ℝ ∙ ξ)ᗮ.starProjection x) := Submodule.starProjection_eq_self_iff.mpr hp

/-- A subspace rotation around `ξ` commutes with orthogonal projection onto `(ℝ ∙ ξ)ᗮ`. -/
public theorem IsSubspaceRotation.map_starProjection {ξ : E} {φ : E ≃ₗᵢ[ℝ] E}
    (hφ : IsSubspaceRotation ξ φ) (x : E) :
    φ ((ℝ ∙ ξ)ᗮ.starProjection x) = (ℝ ∙ ξ)ᗮ.starProjection (φ x) :=
  map_starProjection_of_map_eq hφ.2 x
end IsSubspaceRotation

section PlanarHalfTurn3D
/-- The planar half-turn `(x₀, x₁, x₂) ↦ (-x₀, -x₁, x₂)` in `EuclideanSpace ℝ (Fin 3)`, a
nontrivial rotation by `π` about the `e₂`-axis. -/
public def planarHalfTurn3D : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 ![-(x 0), -(x 1), x 2]
  invFun x := WithLp.toLp 2 ![-(x 0), -(x 1), x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    change ‖(WithLp.toLp 2 ![-(x 0), -(x 1), x 2] : EuclideanSpace ℝ (Fin 3))‖ = ‖x‖
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]

@[simp, grind =] public theorem planarHalfTurn3D_apply_zero (x : EuclideanSpace ℝ (Fin 3)) :
    planarHalfTurn3D x 0 = -(x 0) := (rfl)

@[simp, grind =] public theorem planarHalfTurn3D_apply_one (x : EuclideanSpace ℝ (Fin 3)) :
    planarHalfTurn3D x 1 = -(x 1) := (rfl)

@[simp, grind =] public theorem planarHalfTurn3D_apply_two (x : EuclideanSpace ℝ (Fin 3)) :
    planarHalfTurn3D x 2 = x 2 := (rfl)

@[simp, grind =] public theorem planarHalfTurn3D_symm : planarHalfTurn3D.symm = planarHalfTurn3D :=
  (rfl)

@[simp, grind =] public theorem planarHalfTurn3D_planarHalfTurn3D (x : EuclideanSpace ℝ (Fin 3)) :
    planarHalfTurn3D (planarHalfTurn3D x) = x := by ext i; fin_cases i <;> simp

/-- Positive witness: `planarHalfTurn3D` is a rotation (`det = (-1) * (-1) * 1 = 1`). -/
public theorem isRotation_planarHalfTurn3D : IsRotation planarHalfTurn3D := by
  rw [isRotation_iff]
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis, show LinearMap.toMatrix b.toBasis b.toBasis
      planarHalfTurn3D.toLinearMap = Matrix.diagonal ![-1, -1, (1 : ℝ)] by
    ext i j; fin_cases i <;> fin_cases j <;> simp [b, LinearMap.toMatrix_apply, Matrix.diagonal],
    Matrix.det_diagonal]
  norm_num [Fin.prod_univ_three]

/-- Positive witness: `planarHalfTurn3D` is a subspace rotation around `e₂`. -/
public theorem isSubspaceRotation_planarHalfTurn3D :
    IsSubspaceRotation (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) planarHalfTurn3D :=
  ⟨isRotation_planarHalfTurn3D, by ext i; fin_cases i <;> simp⟩

/-- Negative witness: `planarHalfTurn3D` is not a subspace rotation around `e₀`. -/
public theorem not_isSubspaceRotation_planarHalfTurn3D_e0 :
    ¬ IsSubspaceRotation (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) planarHalfTurn3D := fun h ↦ by
  have h0 := congrFun (congrArg WithLp.ofLp h.2) 0; simp at h0; norm_num at h0
end PlanarHalfTurn3D

end LinearIsometryEquiv

private lemma mem_orthogonal_symm_of_map_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ξ : E} {φ : E ≃ₗᵢ[ℝ] E} (hξ : φ ξ = ξ) {u : E}
    (hu : u ∈ (ℝ ∙ ξ)ᗮ) : φ.symm u ∈ (ℝ ∙ ξ)ᗮ := by
  have h := (LinearIsometryEquiv.mem_orthogonal_iff_of_map_eq hξ (φ.symm u)).mp
  rw [φ.apply_symm_apply] at h; exact h hu

/-! ### Hyperplane sections, projections, and subspace polarity -/

namespace Convex
section HyperplaneOps
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The central hyperplane section $K \cap \xi^\perp$ of a subset $K \subseteq E$. -/
public noncomputable def hyperplaneSection (ξ : E) (K : Set E) : Set E := K ∩ (ℝ ∙ ξ)ᗮ

public theorem hyperplaneSection_def (ξ : E) (K : Set E) :
    hyperplaneSection ξ K = K ∩ (ℝ ∙ ξ)ᗮ := (rfl)

public theorem mem_hyperplaneSection_iff {ξ : E} {K : Set E} {x : E} :
    x ∈ hyperplaneSection ξ K ↔ x ∈ K ∧ x ∈ (ℝ ∙ ξ)ᗮ := Iff.rfl

@[simp, grind =] public theorem hyperplaneSection_neg (ξ : E) (K : Set E) :
    hyperplaneSection (-ξ) K = hyperplaneSection ξ K := by
  ext x; simp [mem_hyperplaneSection_iff, Submodule.mem_orthogonal_singleton_iff_inner_right]

public theorem hyperplaneSection_mono (ξ : E) {K L : Set E} (hKL : K ⊆ L) :
    hyperplaneSection ξ K ⊆ hyperplaneSection ξ L := inter_subset_inter_left _ hKL

/-- Any linear isometry fixing `ξ` commutes with `PaperLib.Convex.hyperplaneSection ξ`. -/
public theorem image_hyperplaneSection_of_map_eq {ξ : E} {φ : E ≃ₗᵢ[ℝ] E} (hξ : φ ξ = ξ)
    (K : Set E) : φ '' hyperplaneSection ξ K = hyperplaneSection ξ (φ '' K) := by
  ext y; exact ⟨fun ⟨x, ⟨hxK, hxO⟩, hy⟩ ↦ hy ▸ ⟨⟨x, hxK, rfl⟩,
      (LinearIsometryEquiv.mem_orthogonal_iff_of_map_eq hξ x).mpr hxO⟩,
    fun ⟨⟨x, hxK, hy⟩, hyO⟩ ↦ ⟨x, ⟨hxK,
      (LinearIsometryEquiv.mem_orthogonal_iff_of_map_eq hξ x).mp (hy.symm ▸ hyO)⟩, hy⟩⟩

/-- The orthogonal projection $K \mid \xi^\perp = P_{\xi^\perp}(K)$ of $K \subseteq E$. -/
public noncomputable def hyperplaneProj (ξ : E) (K : Set E) : Set E :=
  (ℝ ∙ ξ)ᗮ.starProjection '' K

public theorem hyperplaneProj_def (ξ : E) (K : Set E) :
    hyperplaneProj ξ K = (ℝ ∙ ξ)ᗮ.starProjection '' K := (rfl)

public theorem mem_hyperplaneProj_iff {ξ : E} {K : Set E} {y : E} :
    y ∈ hyperplaneProj ξ K ↔ ∃ x ∈ K, (ℝ ∙ ξ)ᗮ.starProjection x = y := Iff.rfl

public theorem hyperplaneProj_subset_orthogonal (ξ : E) (K : Set E) :
    hyperplaneProj ξ K ⊆ (ℝ ∙ ξ)ᗮ := fun _ ⟨x, _, hx⟩ ↦
  hx ▸ Submodule.starProjection_apply_mem _ x

@[simp, grind =] public theorem hyperplaneProj_neg (ξ : E) (K : Set E) :
    hyperplaneProj (-ξ) K = hyperplaneProj ξ K := by
  ext y; simp only [mem_hyperplaneProj_iff]
  exact exists_congr fun x ↦ and_congr_right fun _ ↦ by rw [starProjection_orthogonal_neg]

public theorem hyperplaneProj_mono (ξ : E) {K L : Set E} (hKL : K ⊆ L) :
    hyperplaneProj ξ K ⊆ hyperplaneProj ξ L := image_mono hKL

/-- Any linear isometry fixing `ξ` commutes with `PaperLib.Convex.hyperplaneProj ξ`. -/
public theorem image_hyperplaneProj_of_map_eq {ξ : E} {φ : E ≃ₗᵢ[ℝ] E} (hξ : φ ξ = ξ)
    (K : Set E) : φ '' hyperplaneProj ξ K = hyperplaneProj ξ (φ '' K) := by
  ext y; exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ hy ▸ ⟨φ x, ⟨x, hx, rfl⟩,
      (LinearIsometryEquiv.map_starProjection_of_map_eq hξ x).symm⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ hy ▸ ⟨(ℝ ∙ ξ)ᗮ.starProjection x, ⟨x, hx, rfl⟩,
      LinearIsometryEquiv.map_starProjection_of_map_eq hξ x⟩⟩

/-- The subspace one-sided polar $S^{\circ, \xi^\perp} = S^\circ \cap \xi^\perp$. -/
public noncomputable def subspacePolar (ξ : E) (S : Set E) : Set E :=
  _root_.InnerProductSpace.oneSidedPolar S ∩ (ℝ ∙ ξ)ᗮ

public theorem subspacePolar_def (ξ : E) (S : Set E) :
    subspacePolar ξ S = _root_.InnerProductSpace.oneSidedPolar S ∩ (ℝ ∙ ξ)ᗮ := (rfl)

public theorem mem_subspacePolar_iff {ξ : E} {S : Set E} {y : E} :
    y ∈ subspacePolar ξ S ↔ (∀ x ∈ S, inner ℝ x y ≤ 1) ∧ y ∈ (ℝ ∙ ξ)ᗮ := by
  rw [subspacePolar_def, mem_inter_iff, _root_.InnerProductSpace.mem_oneSidedPolar, SetLike.mem_coe]

/-- Set-level section–projection polarity:
$S^\circ \cap \xi^\perp = (S \mid \xi^\perp)^{\circ, \xi^\perp}$. -/
public theorem hyperplaneSection_oneSidedPolar_eq_subspacePolar_hyperplaneProj (ξ : E)
    (S : Set E) :
    hyperplaneSection ξ (_root_.InnerProductSpace.oneSidedPolar S) =
      subspacePolar ξ (hyperplaneProj ξ S) := by
  ext y; simp only [mem_hyperplaneSection_iff, _root_.InnerProductSpace.mem_oneSidedPolar,
    mem_subspacePolar_iff, mem_hyperplaneProj_iff]
  exact and_congr_left fun hy ↦ ⟨fun h _ ⟨x, hx, hxy⟩ ↦
      hxy ▸ (inner_starProjection_eq_of_mem_orthogonal hy).symm ▸ h x hx,
    fun h x hx ↦ inner_starProjection_eq_of_mem_orthogonal hy ▸ h _ ⟨x, hx, rfl⟩⟩

/-- The radial function of $L \cap \xi^\perp$ agrees with $\rho_L$ on $\xi^\perp$. -/
public theorem radialFun_hyperplaneSection (ξ : E) (L : Set E) {u : E} (hu : u ∈ (ℝ ∙ ξ)ᗮ) :
    _root_.Convex.radialFun (hyperplaneSection ξ L) u = _root_.Convex.radialFun L u := by
  rw [_root_.Convex.radialFun_def, _root_.Convex.radialFun_def]; congr 1; ext c
  simp only [mem_ofPred_eq, mem_hyperplaneSection_iff]
  exact and_congr_right fun _ ↦ and_iff_left ((ℝ ∙ ξ)ᗮ.smul_mem c hu)

/-- Radial function equivariance: $\rho_{T(L)}(u) = \rho_L(T^{-1} u)$. -/
public theorem radialFun_image_continuousLinearEquiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : Set E) (T : E ≃L[ℝ] F) (u : F) :
    _root_.Convex.radialFun (T '' L) u = _root_.Convex.radialFun L (T.symm u) := by
  rw [_root_.Convex.radialFun_def, _root_.Convex.radialFun_def]; congr 1; ext c
  simp only [mem_ofPred_eq]
  exact and_congr_right fun _ ↦ ⟨fun ⟨x, hx, hTx⟩ ↦
      by rwa [show x = c • T.symm u by rw [← T.symm_apply_apply x, hTx, map_smul]] at hx,
    fun hmem ↦ ⟨c • T.symm u, hmem, by rw [map_smul, T.apply_symm_apply]⟩⟩

/-- Inclusion of a rotated hyperplane section $\varphi(K \cap \xi^\perp) \subseteq L \cap \xi^\perp$
is equivalent to $\rho_K(\varphi^{-1} u) \le \rho_L(u)$ for all nonzero $u \in \xi^\perp$. -/
public theorem image_hyperplaneSection_subset_iff_radialFun_le {ξ : E} {K L : Set E}
    (hK_cpt : IsCompact K) (hK_star : StarConvex ℝ (0 : E) K) (hK0 : (0 : E) ∈ K)
    (hL_cpt : IsCompact L) (hL_star : StarConvex ℝ (0 : E) L) (hL0 : (0 : E) ∈ L)
    {φ : E ≃ₗᵢ[ℝ] E} (hξ : φ ξ = ξ) :
    φ '' hyperplaneSection ξ K ⊆ hyperplaneSection ξ L ↔
      ∀ u ∈ (ℝ ∙ ξ)ᗮ, u ≠ 0 → _root_.Convex.radialFun K (φ.symm u) ≤
        _root_.Convex.radialFun L u := by
  have hLsec_cpt : IsCompact (hyperplaneSection ξ L) :=
    hL_cpt.inter_right (Submodule.isClosed_orthogonal (ℝ ∙ ξ))
  have hLsec_star : StarConvex ℝ (0 : E) (hyperplaneSection ξ L) :=
    hL_star.inter ((ℝ ∙ ξ)ᗮ.convex.starConvex (ℝ ∙ ξ)ᗮ.zero_mem)
  have hLsec0 : (0 : E) ∈ hyperplaneSection ξ L := ⟨hL0, (ℝ ∙ ξ)ᗮ.zero_mem⟩
  constructor
  · intro hsub u hu_orth hu_ne
    have hmap : _root_.Convex.radialFun K (φ.symm u) • u ∈ hyperplaneSection ξ L := by
      have hmem := hsub ⟨_, ⟨_root_.Convex.radialFun_smul_mem hK_cpt hK0 (by simpa using hu_ne),
        (ℝ ∙ ξ)ᗮ.smul_mem _ (mem_orthogonal_symm_of_map_eq hξ hu_orth)⟩, rfl⟩
      rwa [map_smul, φ.apply_symm_apply] at hmem
    rw [← radialFun_hyperplaneSection ξ L hu_orth]
    exact (_root_.Convex.smul_mem_iff_le_radialFun hLsec_cpt hLsec_star hLsec0 hu_ne
      (_root_.Convex.radialFun_nonneg K (φ.symm u))).mp hmap
  · rintro hle _ ⟨x, hx, rfl⟩
    by_cases hx0 : x = 0
    · simpa [hx0] using hLsec0
    · have hφx_ne : φ x ≠ 0 := by simpa using hx0
      let u : E := ‖φ x‖⁻¹ • φ x
      have hu_orth : u ∈ (ℝ ∙ ξ)ᗮ :=
        (ℝ ∙ ξ)ᗮ.smul_mem _ ((LinearIsometryEquiv.mem_orthogonal_iff_of_map_eq hξ x).mpr hx.2)
      refine (_root_.Convex.mem_iff_norm_le_radialFun hLsec_cpt hLsec_star hφx_ne).mpr ?_
      rw [radialFun_hyperplaneSection ξ L hu_orth, φ.norm_map]
      exact ((show ‖x‖ ≤ _root_.Convex.radialFun K (φ.symm u) by
        rw [show φ.symm u = ‖x‖⁻¹ • x by simp [u, map_smul, φ.norm_map]]
        exact (_root_.Convex.mem_iff_norm_le_radialFun hK_cpt hK_star hx0).mp hx.1)).trans
        (hle u hu_orth (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hφx_ne)) hφx_ne))
end HyperplaneOps

/-- Under $T : E \simeq_L F$ between complete real inner product spaces,
$(T(S))^\circ = (T^{-1})^* (S^\circ)$. -/
public theorem oneSidedPolar_image_continuousLinearEquiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (T : E ≃L[ℝ] F) (S : Set E) :
    _root_.InnerProductSpace.oneSidedPolar (T '' S) =
      (T.symm.toContinuousLinearMap.adjoint) '' _root_.InnerProductSpace.oneSidedPolar S := by
  ext y; rw [_root_.InnerProductSpace.mem_oneSidedPolar]
  have hcompL : T.symm.toContinuousLinearMap.adjoint.comp T.toContinuousLinearMap.adjoint =
      ContinuousLinearMap.id ℝ F := by
    rw [← ContinuousLinearMap.adjoint_comp, show T.toContinuousLinearMap.comp
      T.symm.toContinuousLinearMap = ContinuousLinearMap.id ℝ F by ext v; simp,
      ContinuousLinearMap.adjoint_id]
  have hcompR : T.toContinuousLinearMap.adjoint.comp T.symm.toContinuousLinearMap.adjoint =
      ContinuousLinearMap.id ℝ E := by
    rw [← ContinuousLinearMap.adjoint_comp, show T.symm.toContinuousLinearMap.comp
      T.toContinuousLinearMap = ContinuousLinearMap.id ℝ E by ext v; simp,
      ContinuousLinearMap.adjoint_id]
  refine ⟨fun hy ↦ ⟨T.toContinuousLinearMap.adjoint y,
      _root_.InnerProductSpace.mem_oneSidedPolar.mpr fun x hx ↦
        by rw [ContinuousLinearMap.adjoint_inner_right]; exact hy (T x) ⟨x, hx, rfl⟩,
    by simpa using congrArg (fun f : F →L[ℝ] F ↦ f y) hcompL⟩, fun ⟨z, hz, hy⟩ _ ⟨x, hx, hxy⟩ ↦ ?_⟩
  rw [← hy, ← hxy]
  change inner ℝ (T.toContinuousLinearMap x) (T.symm.toContinuousLinearMap.adjoint z) ≤ 1
  rw [← ContinuousLinearMap.adjoint_inner_right,
    show T.toContinuousLinearMap.adjoint (T.symm.toContinuousLinearMap.adjoint z) = z by
      simpa using congrArg (fun f : E →L[ℝ] E ↦ f z) hcompR]
  exact _root_.InnerProductSpace.mem_oneSidedPolar.mp hz x hx

end Convex

/-! ### Polar duality, linear equivariance, and projections for `ConvexBody` -/

namespace ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `0 ∈ interior K`, then `K.innerSupportFun u > 0` for every nonzero `u`. -/
public theorem innerSupportFun_pos_of_zero_mem_interior {K : _root_.ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) {u : E} (hu : u ≠ 0) : 0 < K.innerSupportFun u := by
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hK)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hinner : inner ℝ ((r / ‖u‖) • u) u = r * ‖u‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hu_pos.ne']
  exact (mul_pos hr_pos hu_pos).trans_le (hinner ▸ K.inner_le_innerSupportFun u (hr_sub (by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le hu_pos.le),
      div_mul_cancel₀ _ hu_pos.ne'])))

/-- **Radial–Support Polarity Identity**: for $0 \in \mathrm{int}(K)$ and $u \neq 0$,
$\rho_{K^\circ}(u) = h_K(u)^{-1}$. -/
public theorem radialFun_polarBody (K : _root_.ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E))
    {u : E} (hu : u ≠ 0) :
    _root_.Convex.radialFun (K.polarBody hK : Set E) u = (K.innerSupportFun u)⁻¹ := by
  have hpos : 0 < K.innerSupportFun u := innerSupportFun_pos_of_zero_mem_interior hK hu
  have hset : {c : ℝ | 0 ≤ c ∧ c • u ∈ (K.polarBody hK : Set E)} =
      Icc 0 (K.innerSupportFun u)⁻¹ := by
    ext c; simp only [mem_ofPred_eq, mem_Icc]; refine and_congr_right fun hc ↦ ?_
    change c • u ∈ K.polarBody hK ↔ c ≤ (K.innerSupportFun u)⁻¹
    rw [_root_.ConvexBody.mem_polarBody]
    rcases hc.eq_or_lt with rfl | hc_pos
    · simp [inv_nonneg.mpr hpos.le]
    · rw [show (∀ x ∈ K, inner ℝ x (c • u) ≤ 1) ↔ ∀ x ∈ K, inner ℝ x u ≤ c⁻¹ from
        forall₂_congr fun x _ ↦ by rw [real_inner_smul_right, ← one_div, le_div_iff₀' hc_pos],
        ← K.innerSupportFun_le_iff, le_inv_comm₀ hpos hc_pos]
  rw [_root_.Convex.radialFun_def, hset, csSup_Icc (inv_nonneg.mpr hpos.le)]

/-- **Support–Radial Polarity Identity**: for $0 \in \mathrm{int}(K)$ and $u \neq 0$,
$h_{K^\circ}(u) = \rho_K(u)^{-1}$. -/
public theorem innerSupportFun_polarBody (K : _root_.ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) {u : E} (hu : u ≠ 0) :
    (K.polarBody hK).innerSupportFun u = (_root_.Convex.radialFun (K : Set E) u)⁻¹ := by
  have h := radialFun_polarBody (K.polarBody hK) (K.zero_mem_interior_polarBody hK) hu
  rw [K.polarBody_polarBody hK] at h; rw [h, inv_inv]

/-- Equivariance of `innerSupportFun` under a continuous linear equivalence:
$H_{T(K)}(u) = H_K(T^* u)$. -/
public theorem innerSupportFun_map_continuousLinearEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (T : E ≃L[ℝ] F) (K : _root_.ConvexBody E) (u : F) :
    (K.map T.toContinuousLinearMap).innerSupportFun u =
      K.innerSupportFun (T.toContinuousLinearMap.adjoint u) := by
  rw [_root_.ConvexBody.innerSupportFun_def, _root_.ConvexBody.innerSupportFun_def,
    _root_.ConvexBody.coe_map]
  congr 1; ext r; simp only [mem_image]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, by rwa [ContinuousLinearMap.adjoint_inner_right]⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨T.toContinuousLinearMap x, ⟨x, hx, rfl⟩,
      by rwa [← ContinuousLinearMap.adjoint_inner_right]⟩⟩

/-- Equivariance of `innerSupportFun` under a linear isometry equivalence:
$H_{U(K)}(u) = H_K(U^{-1} u)$. -/
@[simp, grind =] public theorem innerSupportFun_map_linearIsometryEquiv {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (U : E ≃ₗᵢ[ℝ] F) (K : _root_.ConvexBody E)
    (u : F) :
    (K.map U.toContinuousLinearEquiv.toContinuousLinearMap).innerSupportFun u =
      K.innerSupportFun (U.symm u) := by
  rw [_root_.ConvexBody.innerSupportFun_def, _root_.ConvexBody.innerSupportFun_def,
    _root_.ConvexBody.coe_map]
  congr 1; ext r; simp only [mem_image]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, by
      have h' : inner ℝ (U x) (U (U.symm u)) = r := by simpa using h
      rwa [U.inner_map_map] at h'⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨U x, ⟨x, hx, rfl⟩, by rw [← U.apply_symm_apply u, U.inner_map_map, h]⟩⟩

/-- Continuous linear equivalences preserve `0 ∈ interior K`. -/
public theorem zero_mem_interior_map_continuousLinearEquiv (T : E ≃L[ℝ] E) {K : _root_.ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) :
    (0 : E) ∈ interior (K.map T.toContinuousLinearMap : Set E) := by
  rw [_root_.ConvexBody.coe_map]; change (0 : E) ∈ interior (T.toHomeomorph '' (K : Set E))
  rw [← T.toHomeomorph.image_interior]; exact ⟨0, hK, map_zero T⟩

/-- Equivariance of `ConvexBody.polarBody`: $(T(K))^\circ = (T^{-1})^* (K^\circ)$. -/
public theorem polarBody_map_continuousLinearEquiv [CompleteSpace E] (T : E ≃L[ℝ] E)
    (K : _root_.ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    (K.map T.toContinuousLinearMap).polarBody
        (zero_mem_interior_map_continuousLinearEquiv T hK) =
      (K.polarBody hK).map T.symm.toContinuousLinearMap.adjoint := by
  apply _root_.ConvexBody.ext
  rw [_root_.ConvexBody.coe_polarBody, _root_.ConvexBody.coe_map, _root_.ConvexBody.coe_map,
    _root_.ConvexBody.coe_polarBody]
  exact Convex.oneSidedPolar_image_continuousLinearEquiv T (K : Set E)

/-! ### Bundled hyperplane projections and section–projection polarity -/

/-- Orthogonal projection $K \mid \xi^\perp$ bundled as a `ConvexBody E`. -/
public noncomputable def hyperplaneProj (ξ : E) (K : _root_.ConvexBody E) : _root_.ConvexBody E :=
  K.map (ℝ ∙ ξ)ᗮ.starProjection

public theorem hyperplaneProj_def (ξ : E) (K : _root_.ConvexBody E) :
    hyperplaneProj ξ K = K.map (ℝ ∙ ξ)ᗮ.starProjection := (rfl)

@[simp, grind =] public theorem coe_hyperplaneProj (ξ : E) (K : _root_.ConvexBody E) :
    (hyperplaneProj ξ K : Set E) = Convex.hyperplaneProj ξ (K : Set E) := by
  rw [hyperplaneProj_def, _root_.ConvexBody.coe_map, Convex.hyperplaneProj_def]

public theorem mem_hyperplaneProj_iff {ξ : E} {K : _root_.ConvexBody E} {y : E} :
    y ∈ hyperplaneProj ξ K ↔ ∃ x ∈ K, (ℝ ∙ ξ)ᗮ.starProjection x = y := by
  rw [hyperplaneProj_def, _root_.ConvexBody.mem_map]

@[simp, grind =] public theorem hyperplaneProj_neg (ξ : E) (K : _root_.ConvexBody E) :
    hyperplaneProj (-ξ) K = hyperplaneProj ξ K := by
  apply _root_.ConvexBody.ext
  rw [coe_hyperplaneProj, coe_hyperplaneProj, Convex.hyperplaneProj_neg]

/-- The inner support function of $K \mid \xi^\perp$ agrees with $H_K$ on $\xi^\perp$. -/
public theorem innerSupportFun_hyperplaneProj (ξ : E) (K : _root_.ConvexBody E) {u : E}
    (hu : u ∈ (ℝ ∙ ξ)ᗮ) :
    (hyperplaneProj ξ K).innerSupportFun u = K.innerSupportFun u := by
  rw [_root_.ConvexBody.innerSupportFun_def, _root_.ConvexBody.innerSupportFun_def,
    coe_hyperplaneProj, Convex.hyperplaneProj_def]
  congr 1; ext r; simp only [mem_image]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, by
      rwa [inner_starProjection_eq_of_mem_orthogonal hu] at h⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨(ℝ ∙ ξ)ᗮ.starProjection x, ⟨x, hx, rfl⟩,
      by rwa [inner_starProjection_eq_of_mem_orthogonal hu]⟩⟩

/-- Inclusion of convex bodies is characterized by pointwise comparison of `innerSupportFun`. -/
public theorem le_iff_forall_innerSupportFun_le [CompleteSpace E] {K L : _root_.ConvexBody E} :
    K ≤ L ↔ ∀ u : E, K.innerSupportFun u ≤ L.innerSupportFun u := by
  rw [_root_.ConvexBody.le_iff_forall_supportFun_le]
  refine ⟨fun h u ↦ by
      rw [_root_.ConvexBody.innerSupportFun_eq_supportFun_toDual,
        _root_.ConvexBody.innerSupportFun_eq_supportFun_toDual]; exact h _,
    fun h f ↦ ?_⟩
  rw [← (_root_.InnerProductSpace.toDual ℝ E).apply_symm_apply f,
    ← _root_.ConvexBody.innerSupportFun_eq_supportFun_toDual,
    ← _root_.ConvexBody.innerSupportFun_eq_supportFun_toDual]
  exact h ((_root_.InnerProductSpace.toDual ℝ E).symm f)

private lemma innerSupportFun_eq_starProjection {ξ : E} {A : _root_.ConvexBody E}
    (hA : (A : Set E) ⊆ (ℝ ∙ ξ)ᗮ) (v : E) :
    A.innerSupportFun v = A.innerSupportFun ((ℝ ∙ ξ)ᗮ.starProjection v) := by
  rw [_root_.ConvexBody.innerSupportFun_def, _root_.ConvexBody.innerSupportFun_def]
  congr 1; ext r; simp only [mem_image]
  have hinner : ∀ x ∈ A, inner ℝ x ((ℝ ∙ ξ)ᗮ.starProjection v) = inner ℝ x v := fun x hx ↦ by
    rw [real_inner_comm, inner_starProjection_eq_of_mem_orthogonal (hA hx), real_inner_comm]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by rwa [hinner x hx]⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by rwa [← hinner x hx]⟩⟩

/-- Inclusion of a rotated hyperplane projection
$\varphi(K \mid \xi^\perp) \subseteq L \mid \xi^\perp$ is equivalent to
$H_K(\varphi^{-1} u) \le H_L(u)$ for all $u \in \xi^\perp$. -/
public theorem image_hyperplaneProj_subset_iff_innerSupportFun_le [CompleteSpace E]
    (ξ : E) (K L : _root_.ConvexBody E) {φ : E ≃ₗᵢ[ℝ] E} (hξ : φ ξ = ξ) :
    φ '' Convex.hyperplaneProj ξ (K : Set E) ⊆ Convex.hyperplaneProj ξ (L : Set E) ↔
      ∀ u ∈ (ℝ ∙ ξ)ᗮ, K.innerSupportFun (φ.symm u) ≤ L.innerSupportFun u := by
  let A : _root_.ConvexBody E :=
    (hyperplaneProj ξ K).map φ.toContinuousLinearEquiv.toContinuousLinearMap
  have hA_coe : (A : Set E) = φ '' Convex.hyperplaneProj ξ (K : Set E) := by
    rw [_root_.ConvexBody.coe_map, coe_hyperplaneProj]; rfl
  have hA_sub : (A : Set E) ⊆ (ℝ ∙ ξ)ᗮ := fun _ h ↦ by
    rw [hA_coe] at h; rcases h with ⟨y, hy, rfl⟩
    exact (LinearIsometryEquiv.mem_orthogonal_iff_of_map_eq hξ y).mpr
      (Convex.hyperplaneProj_subset_orthogonal ξ (K : Set E) hy)
  have hL_sub : (hyperplaneProj ξ L : Set E) ⊆ (ℝ ∙ ξ)ᗮ :=
    coe_hyperplaneProj ξ L ▸ Convex.hyperplaneProj_subset_orthogonal ξ (L : Set E)
  rw [← hA_coe, ← coe_hyperplaneProj ξ L, SetLike.coe_subset_coe, le_iff_forall_innerSupportFun_le]
  have hAu : ∀ {u : E}, u ∈ (ℝ ∙ ξ)ᗮ → A.innerSupportFun u = K.innerSupportFun (φ.symm u) :=
    fun hu ↦ by rw [innerSupportFun_map_linearIsometryEquiv φ (hyperplaneProj ξ K),
      innerSupportFun_hyperplaneProj ξ K (mem_orthogonal_symm_of_map_eq hξ hu)]
  exact ⟨fun h u hu ↦ by rw [← hAu hu, ← innerSupportFun_hyperplaneProj ξ L hu]; exact h u,
    fun h v ↦ by
      rw [innerSupportFun_eq_starProjection hA_sub v, innerSupportFun_eq_starProjection hL_sub v]
      have hu := Submodule.starProjection_apply_mem (ℝ ∙ ξ)ᗮ v
      rw [hAu hu, innerSupportFun_hyperplaneProj ξ L hu]; exact h _ hu⟩

/-- Equality of a rotated hyperplane projection $\varphi(K \mid \xi^\perp) = L \mid \xi^\perp$
is equivalent to $H_K(\varphi^{-1} u) = H_L(u)$ for all $u \in \xi^\perp$. -/
public theorem image_hyperplaneProj_eq_iff_innerSupportFun_eq [CompleteSpace E]
    (ξ : E) (K L : _root_.ConvexBody E) {φ : E ≃ₗᵢ[ℝ] E} (hξ : φ ξ = ξ) :
    φ '' Convex.hyperplaneProj ξ (K : Set E) = Convex.hyperplaneProj ξ (L : Set E) ↔
      ∀ u ∈ (ℝ ∙ ξ)ᗮ, K.innerSupportFun (φ.symm u) = L.innerSupportFun u := by
  rw [Subset.antisymm_iff, subset_image_iff_symm_image_subset,
    image_hyperplaneProj_subset_iff_innerSupportFun_le ξ K L hξ,
    image_hyperplaneProj_subset_iff_innerSupportFun_le ξ L K ((φ.symm_apply_eq).mpr hξ.symm)]
  exact ⟨fun ⟨h1, h2⟩ u hu ↦ le_antisymm (h1 u hu)
      (by simpa using h2 (φ.symm u) (mem_orthogonal_symm_of_map_eq hξ hu)),
    fun heq ↦ ⟨fun u hu ↦ (heq u hu).le, fun u hu ↦ by
      simpa using (heq (φ u) ((LinearIsometryEquiv.mem_orthogonal_iff_of_map_eq hξ u).mpr hu)).ge⟩⟩

/-- **Polarity Identity**: $K^\circ \cap \xi^\perp = (K \mid \xi^\perp)^{\circ, \xi^\perp}$. -/
public theorem hyperplaneSection_polarBody_eq_subspacePolar_hyperplaneProj (ξ : E)
    (K : _root_.ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    Convex.hyperplaneSection ξ (K.polarBody hK : Set E) =
      Convex.subspacePolar ξ (Convex.hyperplaneProj ξ (K : Set E)) :=
  _root_.ConvexBody.coe_polarBody K hK ▸
    Convex.hyperplaneSection_oneSidedPolar_eq_subspacePolar_hyperplaneProj ξ _

/-- Polar duality bridge for a fixed isometry fixing `ξ`:
$\varphi(K^\circ \mid \xi^\perp) \subseteq L^\circ \mid \xi^\perp \iff
\varphi^{-1}(L \cap \xi^\perp) \subseteq K \cap \xi^\perp$. -/
public theorem image_hyperplaneProj_polarBody_subset_iff (ξ : E) {K L : _root_.ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (hL : (0 : E) ∈ interior (L : Set E))
    {φ : E ≃ₗᵢ[ℝ] E} (hξ : φ ξ = ξ) :
    φ '' Convex.hyperplaneProj ξ (K.polarBody hK : Set E) ⊆
        Convex.hyperplaneProj ξ (L.polarBody hL : Set E) ↔
      φ.symm '' Convex.hyperplaneSection ξ (L : Set E) ⊆
        Convex.hyperplaneSection ξ (K : Set E) := by
  have := K.finiteDimensional_of_zero_mem_interior hK
  rw [image_hyperplaneProj_subset_iff_innerSupportFun_le ξ (K.polarBody hK) (L.polarBody hL) hξ,
    Convex.image_hyperplaneSection_subset_iff_radialFun_le
      L.isCompact (L.convex.starConvex (interior_subset hL)) (interior_subset hL)
      K.isCompact (K.convex.starConvex (interior_subset hK)) (interior_subset hK)
      ((φ.symm_apply_eq).mpr hξ.symm)]
  refine ⟨fun h u hu_orth hu_ne ↦ ?_, fun h u hu_orth ↦ ?_⟩
  · have hφu : φ u ≠ 0 := by simpa using hu_ne
    have h1 := h (φ u) ((LinearIsometryEquiv.mem_orthogonal_iff_of_map_eq hξ u).mpr hu_orth)
    rw [φ.symm_apply_apply, innerSupportFun_polarBody K hK hu_ne,
      innerSupportFun_polarBody L hL hφu] at h1
    simpa [_root_.LinearIsometryEquiv.symm_symm] using
      (inv_le_inv₀ (_root_.Convex.radialFun_pos_of_zero_mem_interior K.isCompact hK hu_ne)
        (_root_.Convex.radialFun_pos_of_zero_mem_interior L.isCompact hL hφu)).mp h1
  · by_cases hu0 : u = 0
    · subst hu0; simp
    · have hinv : φ.symm u ≠ 0 := by simpa using hu0
      rw [innerSupportFun_polarBody K hK hinv, innerSupportFun_polarBody L hL hu0]
      have hle := h (φ.symm u) (mem_orthogonal_symm_of_map_eq hξ hu_orth) hinv
      simp only [_root_.LinearIsometryEquiv.symm_symm, φ.apply_symm_apply] at hle
      exact (inv_le_inv₀ (_root_.Convex.radialFun_pos_of_zero_mem_interior K.isCompact hK hinv)
        (_root_.Convex.radialFun_pos_of_zero_mem_interior L.isCompact hL hu0)).mpr hle

/-- **Section–Projection Polarity Equivalence**: a subspace rotation fits
$K^\circ \mid \xi^\perp$ inside $L^\circ \mid \xi^\perp$ iff one fits $L \cap \xi^\perp$ inside
$K \cap \xi^\perp$. -/
public theorem exists_isSubspaceRotation_hyperplaneProj_polarBody_iff [FiniteDimensional ℝ E]
    (ξ : E) {K L : _root_.ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (hL : (0 : E) ∈ interior (L : Set E)) :
    (∃ φ : E ≃ₗᵢ[ℝ] E, LinearIsometryEquiv.IsSubspaceRotation ξ φ ∧
        φ '' Convex.hyperplaneProj ξ (K.polarBody hK : Set E) ⊆
          Convex.hyperplaneProj ξ (L.polarBody hL : Set E)) ↔
      ∃ ψ : E ≃ₗᵢ[ℝ] E, LinearIsometryEquiv.IsSubspaceRotation ξ ψ ∧
        ψ '' Convex.hyperplaneSection ξ (L : Set E) ⊆
          Convex.hyperplaneSection ξ (K : Set E) :=
  ⟨fun ⟨φ, hφ, hsub⟩ ↦ ⟨φ.symm, hφ.symm,
      (image_hyperplaneProj_polarBody_subset_iff ξ hK hL hφ.2).mp hsub⟩,
   fun ⟨ψ, hψ, hsub⟩ ↦ ⟨ψ.symm, hψ.symm,
      (image_hyperplaneProj_polarBody_subset_iff ξ hK hL hψ.symm.2).mpr (by simpa using hsub)⟩⟩

/-- Equality form of section–projection polarity equivalence. -/
public theorem exists_isSubspaceRotation_hyperplaneProj_polarBody_eq_iff [FiniteDimensional ℝ E]
    (ξ : E) {K L : _root_.ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (hL : (0 : E) ∈ interior (L : Set E)) :
    (∃ φ : E ≃ₗᵢ[ℝ] E, LinearIsometryEquiv.IsSubspaceRotation ξ φ ∧
        φ '' Convex.hyperplaneProj ξ (K.polarBody hK : Set E) =
          Convex.hyperplaneProj ξ (L.polarBody hL : Set E)) ↔
      ∃ ψ : E ≃ₗᵢ[ℝ] E, LinearIsometryEquiv.IsSubspaceRotation ξ ψ ∧
        ψ '' Convex.hyperplaneSection ξ (L : Set E) =
          Convex.hyperplaneSection ξ (K : Set E) := by
  have heq : ∀ (φ : E ≃ₗᵢ[ℝ] E), LinearIsometryEquiv.IsSubspaceRotation ξ φ →
      (φ '' Convex.hyperplaneProj ξ (K.polarBody hK : Set E) =
          Convex.hyperplaneProj ξ (L.polarBody hL : Set E) ↔
        φ.symm '' Convex.hyperplaneSection ξ (L : Set E) =
          Convex.hyperplaneSection ξ (K : Set E)) := fun φ hφ ↦ by
    rw [Subset.antisymm_iff, Subset.antisymm_iff,
      subset_image_iff_symm_image_subset φ, subset_image_iff_symm_image_subset φ.symm]
    simpa only [_root_.LinearIsometryEquiv.symm_symm] using
      and_congr (image_hyperplaneProj_polarBody_subset_iff ξ hK hL hφ.2)
        (image_hyperplaneProj_polarBody_subset_iff ξ hL hK hφ.symm.2)
  exact ⟨fun ⟨φ, hφ, h⟩ ↦ ⟨φ.symm, hφ.symm, (heq φ hφ).mp h⟩,
    fun ⟨ψ, hψ, h⟩ ↦ ⟨ψ.symm, hψ.symm, (heq ψ.symm hψ.symm).mpr (by simpa using h)⟩⟩

/-- Global rotation duality: a rotation maps $K^\circ$ into $L^\circ$ iff one maps $L$ into $K$. -/
public theorem exists_isRotation_polarBody_subset_iff [FiniteDimensional ℝ E]
    {K L : _root_.ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (hL : (0 : E) ∈ interior (L : Set E)) :
    (∃ φ : E ≃ₗᵢ[ℝ] E, LinearIsometryEquiv.IsRotation φ ∧
        φ '' (K.polarBody hK : Set E) ⊆ (L.polarBody hL : Set E)) ↔
      ∃ ψ : E ≃ₗᵢ[ℝ] E, LinearIsometryEquiv.IsRotation ψ ∧
        ψ '' (L : Set E) ⊆ (K : Set E) := by
  have hstep : ∀ (φ : E ≃ₗᵢ[ℝ] E), φ '' (K.polarBody hK : Set E) ⊆ (L.polarBody hL : Set E) ↔
      φ.symm '' (L : Set E) ⊆ (K : Set E) := fun φ ↦ by
    have h1 : φ '' (K.polarBody hK : Set E) ⊆ (L.polarBody hL : Set E) ↔
        (K.map φ.toContinuousLinearEquiv.toContinuousLinearMap).polarBody
          (_root_.ConvexBody.zero_mem_interior_map_linearIsometryEquiv φ hK) ≤ L.polarBody hL := by
      rw [_root_.ConvexBody.polarBody_map_linearIsometryEquiv φ K hK]
      conv_rhs => rw [← SetLike.coe_subset_coe, _root_.ConvexBody.coe_map]
      rfl
    rw [h1, _root_.ConvexBody.polarBody_le_polarBody_iff, ← SetLike.coe_subset_coe,
      _root_.ConvexBody.coe_map]
    exact subset_image_iff_symm_image_subset φ (K : Set E) (L : Set E)
  exact ⟨fun ⟨φ, hφ, hsub⟩ ↦ ⟨φ.symm, hφ.symm, (hstep φ).mp hsub⟩,
    fun ⟨ψ, hψ, hsub⟩ ↦ ⟨ψ.symm, hψ.symm, (hstep ψ.symm).mpr (by simpa using hsub)⟩⟩

end ConvexBody

/-! ### Continual Rubik's Cube property (`HasContinualRubikProperty`) -/

namespace Convex

/-- Set-level continual Rubik's Cube property in $\mathbb{R}^3$: sets $K, L$ with nonempty
interiors whose projections onto every $\xi^\perp$ ($\xi \in S^2$) match up to a rotation in
$SO(2, \xi^\perp)$ satisfy $K = L$ or $K = -L$. -/
public def HasContinualRubikProperty (K L : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  (interior K).Nonempty → (interior L).Nonempty →
    (∀ ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∃ φ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
        LinearIsometryEquiv.IsSubspaceRotation ξ φ ∧
          φ '' hyperplaneProj ξ K = hyperplaneProj ξ L) →
    K = L ∨ K = Neg.neg '' L

public theorem hasContinualRubikProperty_iff {K L : Set (EuclideanSpace ℝ (Fin 3))} :
    HasContinualRubikProperty K L ↔ ((interior K).Nonempty → (interior L).Nonempty →
      (∀ ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∃ φ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
          LinearIsometryEquiv.IsSubspaceRotation ξ φ ∧
            φ '' hyperplaneProj ξ K = hyperplaneProj ξ L) →
      K = L ∨ K = Neg.neg '' L) := Iff.rfl

/-- Sharpness witness: $\overline{B}(0, 1) \setminus \{0\}$ and $\overline{B}(0, 1)$ in
$\mathbb{R}^3$ have nonempty interiors and identical hyperplane projections for every
$\xi \in S^2$, yet are neither equal nor antipodal. -/
public theorem not_hasContinualRubikProperty_puncturedClosedBall :
    ¬ HasContinualRubikProperty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {0})
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  set B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 1
  set P : Set (EuclideanSpace ℝ (Fin 3)) := B \ {0}
  intro hrubik
  have hP_int : (interior P).Nonempty := by
    let p : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
    refine ⟨p, interior_maximal (sdiff_subset_sdiff_left Metric.ball_subset_closedBall)
      (Metric.isOpen_ball.sdiff isClosed_singleton) ⟨?_, fun h0 ↦ by
        have h := congrFun (congrArg WithLp.ofLp h0) 0; simp [p] at h⟩⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
    simp [PiLp.norm_single]; norm_num
  have hproj : ∀ ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∃ φ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
        LinearIsometryEquiv.IsSubspaceRotation ξ φ ∧
          φ '' hyperplaneProj ξ P = hyperplaneProj ξ B := fun ξ hξ ↦ by
    refine ⟨_root_.LinearIsometryEquiv.refl ℝ _,
      LinearIsometryEquiv.isSubspaceRotation_refl ξ, ?_⟩
    rw [show (_root_.LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) ''
        hyperplaneProj ξ P = hyperplaneProj ξ P by ext; simp]
    refine Subset.antisymm (hyperplaneProj_mono ξ sdiff_subset) fun y ⟨x, hxB, hxy⟩ ↦ ?_
    by_cases hx0 : x = 0
    · subst hx0; have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
      exact ⟨ξ, ⟨by rw [mem_closedBall_zero_iff, hξn],
        fun h0 ↦ by rw [h0, norm_zero] at hξn; norm_num at hξn⟩,
        by rw [Submodule.starProjection_orthogonalComplement_singleton_eq_zero, ← hxy, map_zero]⟩
    · exact ⟨x, ⟨hxB, hx0⟩, hxy⟩
  rcases hrubik hP_int
      ⟨0, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 zero_lt_one)⟩ hproj with
      hEq | hNeg
  · exact (hEq.symm ▸ (Metric.mem_closedBall_self zero_le_one : (0 : _) ∈ B) : _ ∈ P).2 rfl
  · exact (hNeg.symm ▸ (⟨0, Metric.mem_closedBall_self zero_le_one, neg_zero⟩ :
      (0 : _) ∈ Neg.neg '' B) : _ ∈ P).2 rfl

end Convex

namespace ConvexBody

/-- **Continual Rubik's Cube Property** for convex bodies in $\mathbb{R}^3$: if $K, L$ have
nonempty interiors and every projection $K \mid \xi^\perp$ ($\xi \in S^2$) matches
$L \mid \xi^\perp$ up to a subspace rotation in $SO(2, \xi^\perp)$, then $K = L$ or $K = -L$. -/
public def HasContinualRubikProperty (K L : _root_.ConvexBody (EuclideanSpace ℝ (Fin 3))) : Prop :=
  (interior (K : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty →
    (interior (L : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty →
    (∀ ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∃ φ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
        LinearIsometryEquiv.IsSubspaceRotation ξ φ ∧
          φ '' Convex.hyperplaneProj ξ (K : Set (EuclideanSpace ℝ (Fin 3))) =
            Convex.hyperplaneProj ξ (L : Set (EuclideanSpace ℝ (Fin 3)))) →
    (K : Set (EuclideanSpace ℝ (Fin 3))) = (L : Set (EuclideanSpace ℝ (Fin 3))) ∨
      (K : Set (EuclideanSpace ℝ (Fin 3))) = Neg.neg '' (L : Set (EuclideanSpace ℝ (Fin 3)))

public theorem hasContinualRubikProperty_iff
    {K L : _root_.ConvexBody (EuclideanSpace ℝ (Fin 3))} :
    HasContinualRubikProperty K L ↔
      Convex.HasContinualRubikProperty (K : Set (EuclideanSpace ℝ (Fin 3)))
        (L : Set (EuclideanSpace ℝ (Fin 3))) := Iff.rfl

/-- Nontrivial positive theorem: for any radius $r \ge 0$ and any convex body $L$ in $\mathbb{R}^3$,
$(\overline{B}(0, r), L)$ satisfies `HasContinualRubikProperty`. -/
public theorem hasContinualRubikProperty_closedBall_left {r : ℝ} (hr : 0 ≤ r)
    (L : _root_.ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    HasContinualRubikProperty (_root_.ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 3)) _ hr)
      L := by
  let B := _root_.ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 3)) _ hr
  intro _ _ hproj; left
  have hfun : ∀ u : EuclideanSpace ℝ (Fin 3), B.innerSupportFun u = L.innerSupportFun u := by
    intro u
    obtain ⟨ξ, hξ_sph, hu_orth⟩ := exists_unit_orthogonal_finThree u
    obtain ⟨φ, hφ_rot, hφ_eq⟩ := hproj ξ hξ_sph
    have hB_map : B.map φ.toContinuousLinearEquiv.toContinuousLinearMap = B := by
      apply _root_.ConvexBody.ext; rw [_root_.ConvexBody.coe_map, _root_.ConvexBody.coe_closedBall]
      ext y; simp only [mem_image, mem_closedBall_zero_iff]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa using hx,
        fun hy ↦ ⟨φ.symm y, by simpa using hy, φ.apply_symm_apply y⟩⟩
    rw [← show B.innerSupportFun (φ.symm u) = B.innerSupportFun u by
      rw [← innerSupportFun_map_linearIsometryEquiv φ B u, hB_map]]
    exact (image_hyperplaneProj_eq_iff_innerSupportFun_eq ξ B L hφ_rot.2).mp hφ_eq u hu_orth
  have hEq : B = L := by
    rw [le_antisymm_iff, le_iff_forall_innerSupportFun_le, le_iff_forall_innerSupportFun_le]
    exact ⟨fun u ↦ (hfun u).le, fun u ↦ (hfun u).ge⟩
  exact congrArg (fun C : _root_.ConvexBody (EuclideanSpace ℝ (Fin 3)) ↦
    (C : Set (EuclideanSpace ℝ (Fin 3)))) hEq

/-- Positive witness on $\overline{B}(0, 1) \subseteq \mathbb{R}^3$ showing all hypotheses hold. -/
public theorem hasContinualRubikProperty_unitBall_self :
    let B := _root_.ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 zero_le_one
    HasContinualRubikProperty B B ∧ (interior (B : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty ∧
      ∀ ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∃ φ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
          LinearIsometryEquiv.IsSubspaceRotation ξ φ ∧
            φ '' Convex.hyperplaneProj ξ (B : Set (EuclideanSpace ℝ (Fin 3))) =
              Convex.hyperplaneProj ξ (B : Set (EuclideanSpace ℝ (Fin 3))) :=
  ⟨hasContinualRubikProperty_closedBall_left zero_le_one _,
    ⟨0, _root_.ConvexBody.zero_mem_interior_closedBall zero_lt_one⟩,
    fun ξ _ ↦ ⟨_root_.LinearIsometryEquiv.refl ℝ _,
      LinearIsometryEquiv.isSubspaceRotation_refl ξ, by ext; simp⟩⟩

end ConvexBody

end PaperLib
