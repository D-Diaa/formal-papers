module

public import PaperLib.Geometry.SmoothBoundary.TangentialOperators
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Geometry.Manifold.Diffeomorph

import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Function.AreaFormula.Integral

/-!
# Nanson's Surface Jacobian and Diffeomorphic Surface Integration on Smooth Boundaries

This module develops Nanson's linear-algebra Jacobian identity, Nanson's surface-area Jacobian,
and diffeomorphic transport of boundaries, outward unit normals, Hausdorff surface measure, and
Bochner surface integrals on compact smooth-boundary Euclidean domains `Ω ⊆ ℝⁿ` (`n ≥ 2`):

1. **Nanson linear-algebra identity (`LinearMap.normDet_comp_of_orthogonal_unit`)**: relates
   `(e ∘ₗ T).normDet` to `|det e| * ‖(e⁻¹)* ν‖ * T.normDet` for any unit normal `ν ⊥ range T`.
2. **Surface Jacobian (`SmoothBoundary.surfaceJacobian`)**: defines
   `|(fderiv ℝ Φ x).det| * ‖(Ring.inverse (fderiv ℝ Φ x)).adjoint (boundaryOutwardUnitNormal Ω x)‖`
   along with `_def`, `_apply`, `_interior`, `_nonneg`, and `_id` APIs.
3. **Diffeomorphic domain and normal pushforward
   (`SmoothBoundary.isCompactSmoothDomain_diffeomorph_image`,
   `SmoothBoundary.boundaryOutwardUnitNormal_diffeomorph_image`)**: preservation of
   `IsSmoothBoundedDomain` and `IsCompactSmoothDomain` under `C^∞` diffeomorphisms, frontier
   commutation, nonvanishing of the cofactor normal, and the exact unit-normal pushforward law.
4. **Diffeomorphic surface-measure and integral pushforward
   (`SmoothBoundary.map_surfaceMeasure_withDensity_surfaceJacobian`,
   `SmoothBoundary.integrable_surfaceMeasure_diffeomorph_image_iff`,
   `SmoothBoundary.integral_surfaceMeasure_diffeomorph_image`)**: pushforward of Hausdorff surface
   measure `surfaceMeasure Ω` weighted by `surfaceJacobian D Ω` to `surfaceMeasure (D '' Ω)` via
   smooth graph charts and the area formula, yielding Bochner change of variables for `C¹`
   diffeomorphisms.

## Main declarations

* `LinearMap.normDet_comp_of_orthogonal_unit`
* `SmoothBoundary.surfaceJacobian`, `SmoothBoundary.surfaceJacobian_def`,
  `SmoothBoundary.surfaceJacobian_apply`, `SmoothBoundary.surfaceJacobian_interior`,
  `SmoothBoundary.surfaceJacobian_nonneg`, `SmoothBoundary.surfaceJacobian_id`
* `SmoothBoundary.interior_diffeomorph_image`, `SmoothBoundary.frontier_diffeomorph_image`
* `SmoothBoundary.isSmoothBoundedDomain_diffeomorph_image`,
  `SmoothBoundary.isCompactSmoothDomain_diffeomorph_image`,
  `SmoothBoundary.isCompactSmoothDomain_diffeomorph_image_iff`
* `SmoothBoundary.norm_adjoint_ringInverse_fderiv_pos`,
  `SmoothBoundary.boundaryOutwardUnitNormal_diffeomorph_image`
* `SmoothBoundary.map_surfaceMeasure_withDensity_surfaceJacobian`,
  `SmoothBoundary.integrable_surfaceMeasure_diffeomorph_image_iff`,
  `SmoothBoundary.integral_surfaceMeasure_diffeomorph_image`
-/

public section

noncomputable section

/-! ### Nanson's Linear-Algebra Identity -/

namespace LinearMap

open Module
open scoped InnerProductSpace RealInnerProductSpace

/-- **Nanson's linear-algebra identity**: if `U` and `V` are finite-dimensional real inner product
spaces with `finrank ℝ U + 1 = finrank ℝ V`, `e : V ≃ₗ[ℝ] V`, and `T : U →ₗ[ℝ] V` has range
orthogonal to a unit vector `ν : V`, then
`(e.toLinearMap ∘ₗ T).normDet = |e.toLinearMap.det| * ‖e.symm.toLinearMap.adjoint ν‖ *
T.normDet`. -/
theorem normDet_comp_of_orthogonal_unit {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ U + 1 = Module.finrank ℝ V) (e : V ≃ₗ[ℝ] V)
    (T : U →ₗ[ℝ] V) {ν : V} (hν : ‖ν‖ = 1) (hT : ∀ u, ⟪ν, T u⟫_ℝ = 0) :
    (e.toLinearMap ∘ₗ T).normDet =
      |e.toLinearMap.det| * ‖e.symm.toLinearMap.adjoint ν‖ * T.normDet := by
  classical
  by_cases hker : T.ker = ⊥
  · let w : V := e.symm.toLinearMap.adjoint ν
    have hw_eν : ⟪w, e ν⟫_ℝ = 1 := by dsimp only [w]; rw [adjoint_inner_left]; simp [hν]
    have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, inner_zero_left] at hw_eν; norm_num at hw_eν
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hw_orth : ∀ u, ⟪w, (e.toLinearMap ∘ₗ T) u⟫_ℝ = 0 := fun u ↦ by
      dsimp only [w]; rw [comp_apply, LinearEquiv.coe_coe, adjoint_inner_left]
      simp [e.symm_apply_apply, hT u]
    let w₀ : V := ‖w‖⁻¹ • w
    have hw₀_norm : ‖w₀‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
    have hw₀_orth : ∀ u, ⟪w₀, (e.toLinearMap ∘ₗ T) u⟫_ℝ = 0 := fun u ↦ by
      rw [real_inner_smul_left, hw_orth u, mul_zero]
    let Q := WithLp.linearEquiv 2 ℝ (ℝ × U); let P := Q.toLinearMap
    let B₁ : WithLp 2 (ℝ × U) →ₗ[ℝ] V := (toSpanSingleton ℝ V ν).coprod T ∘ₗ P
    let B₂ : WithLp 2 (ℝ × U) →ₗ[ℝ] V :=
      (toSpanSingleton ℝ V w₀).coprod (e.toLinearMap ∘ₗ T) ∘ₗ P
    have hdim_prod : Module.finrank ℝ (WithLp 2 (ℝ × U)) = Module.finrank ℝ V := by
      rw [Q.finrank_eq, Module.finrank_prod, Module.finrank_self, add_comm, hdim]
    have hB₂_ker : B₂.ker = ⊥ := by
      rw [eq_bot_iff]; intro z hz; rw [mem_ker] at hz
      have hB₂_val : z.fst • w₀ + (e.toLinearMap ∘ₗ T) z.snd = 0 := by simpa [B₂, P, Q] using hz
      have hfst : z.fst = 0 := by
        have hinn := congrArg (fun v ↦ ⟪w₀, v⟫_ℝ) hB₂_val
        rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hw₀_norm,
          hw₀_orth, inner_zero_right] at hinn; simpa using hinn
      have hsnd : z.snd = 0 := by
        rw [← Submodule.mem_bot ℝ, ← hker, mem_ker]
        exact e.injective (by simpa [hfst] using hB₂_val)
      rw [Submodule.mem_bot]; exact WithLp.ofLp_injective 2 (Prod.ext hfst hsnd)
    obtain ⟨z₀, hz₀⟩ :=
      (range_eq_top.mp ((ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank hdim_prod).mp hB₂_ker))
        (e ν)
    have hz₀_eq : z₀.fst • w₀ + (e.toLinearMap ∘ₗ T) z₀.snd = e ν := by simpa [B₂, P, Q] using hz₀
    have hz₀_fst : z₀.fst = ‖w‖⁻¹ := by
      have hinn := congrArg (fun v ↦ ⟪w, v⟫_ℝ) hz₀_eq
      rw [inner_add_right, real_inner_smul_right, hw_orth, add_zero, hw_eν] at hinn
      have hww₀ : ⟪w, w₀⟫_ℝ = ‖w‖ := by
        dsimp only [w₀]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hw_pos.ne', one_mul]
      rw [hww₀] at hinn; exact eq_inv_of_mul_eq_one_left hinn
    have heν_eq : e ν = ‖w‖⁻¹ • w₀ + (e.toLinearMap ∘ₗ T) z₀.snd := by rw [← hz₀_eq, hz₀_fst]
    let S' : ℝ × U →ₗ[ℝ] ℝ × U :=
      { toFun := fun p ↦ (‖w‖⁻¹ * p.1, p.1 • z₀.snd + p.2)
        map_add' := fun _ _ ↦ Prod.ext (by simp; ring) (by simp [add_smul]; module)
        map_smul' := fun _ _ ↦ Prod.ext (by simp; ring) (by simp [smul_add, smul_smul]) }
    let S : WithLp 2 (ℝ × U) →ₗ[ℝ] WithLp 2 (ℝ × U) := Q.symm.conj S'
    have hcomp_eq : e.toLinearMap ∘ₗ B₁ = B₂ ∘ₗ S := by
      ext z; simp [B₁, B₂, P, S, S', Q, heν_eq, smul_add, smul_smul, mul_comm, add_assoc]
    have hS_det : S.det = ‖w‖⁻¹ := by
      let b := (OrthonormalBasis.singleton Unit ℝ).toBasis.prod (stdOrthonormalBasis ℝ U).toBasis
      have hmat : S'.toMatrix b b = Matrix.fromBlocks
          (Matrix.diagonal fun _ : Unit ↦ ‖w‖⁻¹) 0
          (Matrix.of fun k _ ↦ ((stdOrthonormalBasis ℝ U).repr z₀.snd) k) 1 := by
        ext i j; rcases i with i | i <;> rcases j with j | j <;>
          simp [S', b, toMatrix_apply, Matrix.one_apply]
      rw [show S.det = S'.det by dsimp only [S]; rw [LinearEquiv.conj_apply, comp_assoc, det_conj],
        ← det_toMatrix b, hmat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal,
        Matrix.det_one, mul_one, Fintype.prod_unique]
    have hmul := normDet_comp_of_finrank_eq B₁ e.toLinearMap hdim_prod
    have hmul' := normDet_comp_of_finrank_eq S B₂ rfl
    rw [hcomp_eq, hmul', normDet_toSpanSingleton_coprod hw₀_norm hw₀_orth, normDet_eq_abs_det,
      hS_det, abs_of_pos (inv_pos.mpr hw_pos), normDet_eq_abs_det,
      normDet_toSpanSingleton_coprod hν hT] at hmul
    calc (e.toLinearMap ∘ₗ T).normDet
        = ((e.toLinearMap ∘ₗ T).normDet * ‖w‖⁻¹) * ‖w‖ := by
            rw [mul_assoc, inv_mul_cancel₀ hw_pos.ne', mul_one]
      _ = (|e.toLinearMap.det| * T.normDet) * ‖w‖ := by rw [hmul]
      _ = |e.toLinearMap.det| * ‖w‖ * T.normDet := by ring
  · have hker' : (e.toLinearMap ∘ₗ T).ker ≠ ⊥ := fun hbot ↦ hker <| by
      rw [eq_bot_iff]; intro u hu; rw [mem_ker] at hu
      have hu' : u ∈ (e.toLinearMap ∘ₗ T).ker := by rw [mem_ker, comp_apply, hu, map_zero]
      rwa [hbot] at hu'
    rw [normDet_eq_zero_iff_ker_ne_bot.mpr hker, normDet_eq_zero_iff_ker_ne_bot.mpr hker', mul_zero]

end LinearMap

/-! ### Nanson's Surface Jacobian and Diffeomorphic Surface Integration -/

namespace SmoothBoundary

open Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open TauCeti (normalCylinder normalGraphEmbedding isOpen_normalCylinder zero_mem_normalCylinder
  injective_normalGraphEmbedding mem_normalCylinder)
open TauCeti.PDE
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold Matrix RealInnerProductSpace

section SurfaceJacobian

variable {n : ℕ}

local notation "Eucl" => EuclideanSpace ℝ (Fin n)

/-- **Nanson's surface-area Jacobian** for a map `Φ : ℝⁿ → ℝⁿ` along the boundary of `Ω ⊆ ℝⁿ` at
`x`:
`|(fderiv ℝ Φ x).det| * ‖(Ring.inverse (fderiv ℝ Φ x)).adjoint (boundaryOutwardUnitNormal Ω x)‖`. -/
def surfaceJacobian (Φ : Eucl → Eucl) (Ω : Set Eucl) (x : Eucl) : ℝ :=
  |(fderiv ℝ Φ x).det| * ‖(Ring.inverse (fderiv ℝ Φ x)).adjoint (boundaryOutwardUnitNormal Ω x)‖

theorem surfaceJacobian_def (Φ : Eucl → Eucl) (Ω : Set Eucl) (x : Eucl) :
    surfaceJacobian Φ Ω x =
      |(fderiv ℝ Φ x).det| *
        ‖(Ring.inverse (fderiv ℝ Φ x)).adjoint (boundaryOutwardUnitNormal Ω x)‖ := by
  rw [surfaceJacobian]

@[grind =]
theorem surfaceJacobian_apply (Φ : Eucl → Eucl) (Ω : Set Eucl) (x : Eucl) :
    surfaceJacobian Φ Ω x =
      |(fderiv ℝ Φ x).det| *
        ‖(Ring.inverse (fderiv ℝ Φ x)).adjoint (boundaryOutwardUnitNormal Ω x)‖ :=
  surfaceJacobian_def Φ Ω x

@[simp]
theorem surfaceJacobian_interior (Φ : Eucl → Eucl) (Ω : Set Eucl) (x : Eucl) :
    surfaceJacobian Φ (interior Ω) x = surfaceJacobian Φ Ω x := by
  simp [surfaceJacobian_apply]

theorem surfaceJacobian_nonneg (Φ : Eucl → Eucl) (Ω : Set Eucl) (x : Eucl) :
    0 ≤ surfaceJacobian Φ Ω x := mul_nonneg (abs_nonneg _) (norm_nonneg _)

@[simp]
theorem surfaceJacobian_id (hn : 2 ≤ n) (Ω : Set Eucl)
    (hΩ : IsSmoothBoundedDomain (interior Ω)) {x : Eucl} (hx : x ∈ frontier (interior Ω)) :
    surfaceJacobian id Ω x = 1 := by
  rw [surfaceJacobian_apply, fderiv_id]
  have hid1 : ContinuousLinearMap.id ℝ Eucl = 1 := rfl
  have hdet1 : (1 : Eucl →L[ℝ] Eucl).det = 1 := LinearMap.det_id
  rw [hid1, hdet1, abs_one, one_mul, Ring.inverse_one, ContinuousLinearMap.adjoint_one]
  simp [norm_boundaryOutwardUnitNormal hn hΩ hx]

end SurfaceJacobian

section DiffeomorphAndSurfaceMeasure

variable {n : ℕ}

local notation "Eucl" => EuclideanSpace ℝ (Fin n)
local notation "EuclDiff(" k ")" => Eucl ≃ₘ^k⟮𝓘(ℝ, Eucl), 𝓘(ℝ, Eucl)⟯ Eucl
local notation "EuclDiff∞" => Eucl ≃ₘ^(WithTop.some (⊤ : ℕ∞))⟮𝓘(ℝ, Eucl), 𝓘(ℝ, Eucl)⟯ Eucl

/-- A diffeomorphism maps the interior of `Ω` to the interior of `D '' Ω`. -/
theorem interior_diffeomorph_image {k : ℕ∞ω} (D : EuclDiff(k)) (Ω : Set Eucl) :
    interior (D '' Ω) = D '' interior Ω := (D.toHomeomorph.image_interior Ω).symm

/-- A diffeomorphism maps the topological frontier of `Ω` to the frontier of `D '' Ω`. -/
theorem frontier_diffeomorph_image {k : ℕ∞ω} (D : EuclDiff(k)) (Ω : Set Eucl) :
    frontier (D '' Ω) = D '' frontier Ω := (D.toHomeomorph.image_frontier Ω).symm

/-- Smooth (`C^∞`) diffeomorphisms preserve `IsSmoothBoundedDomain`. -/
theorem isSmoothBoundedDomain_diffeomorph_image {U : Set Eucl}
    (hU : IsSmoothBoundedDomain U) (D : EuclDiff∞) : IsSmoothBoundedDomain (D '' U) := by
  obtain ⟨hopen, _, hcharts⟩ := isSmoothBoundedDomain_iff.mp hU
  have hD_cd : ContDiff ℝ ∞ (D : Eucl → Eucl) := contMDiff_iff_contDiff.mp D.contMDiff_toFun
  have hDs_cd : ContDiff ℝ ∞ (D.symm : Eucl → Eucl) := contMDiff_iff_contDiff.mp D.contMDiff_invFun
  rw [isSmoothBoundedDomain_iff]
  refine ⟨D.toHomeomorph.isOpenMap U hopen,
    (hU.isCompact_closure.image D.continuous).isBounded.subset (image_mono subset_closure),
    fun y hy ↦ ?_⟩
  rw [frontier_diffeomorph_image] at hy; rcases hy with ⟨x, hx, rfl⟩
  obtain ⟨V, φ, hV, hxV, hφ, hφ0, hgrad, hchart⟩ := hcharts x hx
  refine ⟨D '' V, φ ∘ D.symm, D.toHomeomorph.isOpenMap V hV, ⟨x, hxV, rfl⟩, hφ.comp hDs_cd,
    by simp [hφ0], fun hgrad0 ↦ hgrad ?_, ?_⟩
  · have hfd_zero : fderiv ℝ (φ ∘ D.symm) (D x) = 0 := by
      change ∇ (φ ∘ ⇑D.symm) (D x) = 0 at hgrad0
      rw [(hasGradientAt_iff_hasFDerivAt.mp
        (((hφ.comp hDs_cd).differentiable (by simp) (D x)).hasGradientAt)).fderiv, hgrad0, map_zero]
    have hcomp := (((hφ.comp hDs_cd).differentiable (by simp) (D x)).hasFDerivAt.comp x
      (hD_cd.differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ ((φ ∘ D.symm) ∘ D) x = _ at hcomp
    rw [← (by ext z; simp : φ = (φ ∘ D.symm) ∘ D), hfd_zero, ContinuousLinearMap.zero_comp] at hcomp
    have h0 := DFunLike.congr_fun ((hasGradientAt_iff_hasFDerivAt.mp
      ((hφ.differentiable (by simp) x).hasGradientAt)).fderiv.symm.trans hcomp) (gradient φ x)
    simp only [InnerProductSpace.toDual_apply_apply, zero_apply, real_inner_self_eq_norm_sq] at h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · ext z; simp only [mem_inter_iff, mem_image, Function.comp_apply, mem_ofPred_eq]
    exact ⟨fun ⟨⟨w₁, hw₁, hw₁z⟩, ⟨w₂, hw₂, hw₂z⟩⟩ ↦ ⟨⟨w₁, hw₁, hw₁z⟩, by
        rw [D.injective (hw₂z.trans hw₁z.symm)] at hw₂
        simpa [← hw₁z] using (Set.ext_iff.mp hchart w₁ |>.mp ⟨hw₁, hw₂⟩).2⟩,
      fun ⟨⟨w, hwV, hwz⟩, hlt⟩ ↦ ⟨⟨w, hwV, hwz⟩,
        ⟨w, (Set.ext_iff.mp hchart w |>.mpr ⟨hwV, by simpa [← hwz] using hlt⟩).2, hwz⟩⟩⟩

/-- Smooth (`C^∞`) diffeomorphisms preserve `IsCompactSmoothDomain`. -/
theorem isCompactSmoothDomain_diffeomorph_image {Ω : Set Eucl}
    (hΩ : IsCompactSmoothDomain Ω) (D : EuclDiff∞) : IsCompactSmoothDomain (D '' Ω) := by
  have hint := interior_diffeomorph_image D Ω
  refine isCompactSmoothDomain_iff.mpr ⟨hint ▸ isSmoothBoundedDomain_diffeomorph_image
    hΩ.isSmoothBoundedDomain_interior D, ?_⟩
  rw [hint, show (D '' interior Ω) = D.toHomeomorph '' interior Ω from rfl,
    ← D.toHomeomorph.image_closure, hΩ.closure_interior]; rfl

@[simp]
theorem isCompactSmoothDomain_diffeomorph_image_iff {Ω : Set Eucl} (D : EuclDiff∞) :
    IsCompactSmoothDomain (D '' Ω) ↔ IsCompactSmoothDomain Ω :=
  ⟨fun h ↦ by simpa [D.symm_image_image] using isCompactSmoothDomain_diffeomorph_image h D.symm,
    fun h ↦ isCompactSmoothDomain_diffeomorph_image h D⟩

private theorem fderiv_diffeomorph_comp {k : ℕ∞ω} (hk : 1 ≤ k) (D₁ D₂ : EuclDiff(k)) (x : Eucl) :
    fderiv ℝ (D₁.trans D₂) x = (fderiv ℝ D₂ (D₁ x)).comp (fderiv ℝ D₁ x) := by
  have hk_ne : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
  have h₂ := ((contMDiff_iff_contDiff.mp D₂.contMDiff_toFun).differentiable hk_ne) (D₁ x)
  have h₁ := ((contMDiff_iff_contDiff.mp D₁.contMDiff_toFun).differentiable hk_ne) x
  exact (h₂.hasFDerivAt.comp x h₁.hasFDerivAt).fderiv

private theorem fderiv_diffeomorph_comp_symm {k : ℕ∞ω} (hk : 1 ≤ k) (D : EuclDiff(k)) (x : Eucl) :
    (fderiv ℝ D x).comp (fderiv ℝ D.symm (D x)) = ContinuousLinearMap.id ℝ _ ∧
      (fderiv ℝ D.symm (D x)).comp (fderiv ℝ D x) = ContinuousLinearMap.id ℝ _ := by
  have hk_ne : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
  have hD := ((contMDiff_iff_contDiff.mp D.contMDiff_toFun).differentiable hk_ne) x
  have hDs := ((contMDiff_iff_contDiff.mp D.contMDiff_invFun).differentiable hk_ne) (D x)
  have h1 : HasFDerivAt (fun y ↦ D (D.symm y))
      ((fderiv ℝ D x).comp (fderiv ℝ D.symm (D x))) (D x) :=
    (by simpa [D.symm_apply_apply] using hD.hasFDerivAt : HasFDerivAt (D : _ → _) _ _).comp
      (D x) hDs.hasFDerivAt
  have h2 : HasFDerivAt (fun y ↦ D.symm (D y)) ((fderiv ℝ D.symm (D x)).comp (fderiv ℝ D x)) x :=
    hDs.hasFDerivAt.comp x hD.hasFDerivAt
  rw [show (fun y ↦ D (D.symm y)) = id from funext D.apply_symm_apply] at h1
  rw [show (fun y ↦ D.symm (D y)) = id from funext D.symm_apply_apply] at h2
  exact ⟨h1.unique (hasFDerivAt_id (D x)), h2.unique (hasFDerivAt_id x)⟩

private theorem ringInverse_fderiv_diffeomorph {k : ℕ∞ω} (hk : 1 ≤ k) (D : EuclDiff(k)) (x : Eucl) :
    Ring.inverse (fderiv ℝ D x) = fderiv ℝ D.symm (D x) :=
  let ⟨h1, h2⟩ := fderiv_diffeomorph_comp_symm hk D x
  Ring.inverse_unit (⟨fderiv ℝ D x, fderiv ℝ D.symm (D x), h1, h2⟩ : (Eucl →L[ℝ] Eucl)ˣ)

private theorem isUnit_fderiv_diffeomorph {k : ℕ∞ω} (hk : 1 ≤ k) (D : EuclDiff(k)) (x : Eucl) :
    IsUnit (fderiv ℝ D x) :=
  let ⟨h1, h2⟩ := fderiv_diffeomorph_comp_symm hk D x
  ⟨⟨fderiv ℝ D x, fderiv ℝ D.symm (D x), h1, h2⟩, rfl⟩

/-- Positivity of `‖(Ring.inverse (fderiv ℝ D x)).adjoint (boundaryOutwardUnitNormal Ω x)‖`
at boundary points for any `C¹` diffeomorphism. -/
theorem norm_adjoint_ringInverse_fderiv_pos (hn : 2 ≤ n)
    {Ω : Set Eucl} (hΩ : IsSmoothBoundedDomain (interior Ω))
    {k : ℕ∞ω} (hk : 1 ≤ k) (D : EuclDiff(k)) {x : Eucl} (hx : x ∈ frontier (interior Ω)) :
    0 < ‖(Ring.inverse (fderiv ℝ D x)).adjoint (boundaryOutwardUnitNormal Ω x)‖ := by
  rw [norm_pos_iff]; intro h0; rw [ringInverse_fderiv_diffeomorph hk D x] at h0
  have hcomp_app : ((fderiv ℝ D x).adjoint.comp (fderiv ℝ D.symm (D x)).adjoint)
      (boundaryOutwardUnitNormal Ω x) = 0 := by
    have := congrArg (fderiv ℝ D x).adjoint h0; rwa [map_zero] at this
  rw [← ContinuousLinearMap.adjoint_comp, (fderiv_diffeomorph_comp_symm hk D x).2,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] at hcomp_app
  have hnorm1 := norm_boundaryOutwardUnitNormal hn hΩ hx
  rw [hcomp_app, norm_zero] at hnorm1; norm_num at hnorm1

/-- **Pushforward of outward unit normal under a `C¹` diffeomorphism**: for `n ≥ 2` and any
domain `Ω` with smooth bounded interior, `boundaryOutwardUnitNormal (D '' Ω) (D x)` is the
normalized image of `boundaryOutwardUnitNormal Ω x` under
`(Ring.inverse (fderiv ℝ D x)).adjoint`. -/
theorem boundaryOutwardUnitNormal_diffeomorph_image (hn : 2 ≤ n)
    {Ω : Set Eucl} (hΩ : IsSmoothBoundedDomain (interior Ω))
    {k : ℕ∞ω} (hk : 1 ≤ k) (D : EuclDiff(k)) (x : Eucl) :
    boundaryOutwardUnitNormal (D '' Ω) (D x) =
      ‖(Ring.inverse (fderiv ℝ D x)).adjoint (boundaryOutwardUnitNormal Ω x)‖⁻¹ •
        (Ring.inverse (fderiv ℝ D x)).adjoint (boundaryOutwardUnitNormal Ω x) := by
  classical
  by_cases hx : x ∈ frontier (interior Ω)
  · have hk_ne : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
    have hD_diff := ((contMDiff_iff_contDiff.mp D.contMDiff_toFun).differentiable hk_ne) x
    have hDs_cd : ContDiff ℝ k (D.symm : _ → _) := contMDiff_iff_contDiff.mp D.contMDiff_invFun
    obtain ⟨ρ, hρ_cd, hρ_pos, hρ_zero, hρ_neg, hρ_grad⟩ := exists_globalSmoothDefiningFunction hn hΩ
    let ψ : Eucl → ℝ := ρ ∘ D.symm
    have hψ_diff : ∀ y, DifferentiableAt ℝ ψ y := fun y ↦
      ((hρ_cd.differentiable (by simp)) (D.symm y)).comp y ((hDs_cd.differentiable hk_ne) y)
    have hDx_fr : D x ∈ frontier (interior (D '' Ω)) := by
      rw [interior_diffeomorph_image, frontier_diffeomorph_image]; exact ⟨x, hx, rfl⟩
    have hψ_pos : ∀ y ∈ interior (D '' Ω), 0 < ψ y := fun y hy ↦ by
      rw [interior_diffeomorph_image] at hy; rcases hy with ⟨z, hz, rfl⟩
      simpa [ψ, D.symm_apply_apply] using hρ_pos z hz
    have hψ_zero : ∀ y ∈ frontier (interior (D '' Ω)), ψ y = 0 := fun y hy ↦ by
      rw [interior_diffeomorph_image, frontier_diffeomorph_image] at hy; rcases hy with ⟨z, hz, rfl⟩
      simpa [ψ, D.symm_apply_apply] using hρ_zero z hz
    have hgrad_ψ : gradient ψ (D x) =
        -(Ring.inverse (fderiv ℝ D x)).adjoint (boundaryOutwardUnitNormal Ω x) := by
      have hρ_at : HasFDerivAt ρ (InnerProductSpace.toDual ℝ _ (gradient ρ x)) (D.symm (D x)) := by
        simpa [D.symm_apply_apply] using
          hasGradientAt_iff_hasFDerivAt.mp ((hρ_cd.differentiable (by simp)) x).hasGradientAt
      have hcomp := hρ_at.comp (D x) ((hDs_cd.differentiable hk_ne) (D x)).hasFDerivAt
      have hgrad_eq : gradient ρ x = -boundaryOutwardUnitNormal Ω x := by
        rw [neg_boundaryOutwardUnitNormal]
        exact (hasInwardUnitNormalAt_iff_eq_boundaryInwardUnitNormal hn hΩ hx).mp
          (((hρ_grad x hx).2 (gradient ρ x)).mpr rfl)
      refine ext_inner_right ℝ fun v ↦ ?_
      have hv := DFunLike.congr_fun
        ((hasGradientAt_iff_hasFDerivAt.mp (hψ_diff (D x)).hasGradientAt).unique hcomp) v
      rw [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
        InnerProductSpace.toDual_apply_apply, hgrad_eq, inner_neg_left,
        ← ContinuousLinearMap.adjoint_inner_left] at hv
      rw [hv, ringInverse_fderiv_diffeomorph hk D x, inner_neg_left]
    have hline_deriv : ∀ v : Eucl,
        HasDerivAt (fun r : ℝ ↦ ψ (D x + r • v)) ⟪gradient ψ (D x), v⟫_ℝ 0 := fun v ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ D x + r • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (D x)
      have hψ_at : HasFDerivAt ψ (InnerProductSpace.toDual ℝ _ (gradient ψ (D x)))
          (D x + (0 : ℝ) • v) := by
        simpa using hasGradientAt_iff_hasFDerivAt.mp (hψ_diff (D x)).hasGradientAt
      exact (hψ_at.comp_hasDerivAt 0 hlin).congr_deriv
        (by rw [InnerProductSpace.toDual_apply_apply])
    set w : Eucl := (Ring.inverse (fderiv ℝ D x)).adjoint (boundaryOutwardUnitNormal Ω x)
    have hw_pos : 0 < ‖w‖ := norm_adjoint_ringInverse_fderiv_pos hn hΩ hk D hx
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp hw_pos.ne'
    let ν_in : Eucl := -(‖w‖⁻¹ • w)
    have hν_in_norm : ‖ν_in‖ = 1 := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos),
        inv_mul_cancel₀ hw_pos.ne']
    have hin_exists : HasInwardUnitNormalAt (interior (D '' Ω)) ν_in (D x) := by
      refine hasInwardUnitNormalAt_iff.mpr ⟨hDx_fr, hν_in_norm, ?_, ?_⟩
      · have hval : ⟪gradient ψ (D x), ν_in⟫_ℝ = ‖w‖ := by
          dsimp only [ν_in]; rw [hgrad_ψ, inner_neg_left, inner_neg_right, neg_neg,
            real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
            inv_mul_cancel₀ hw_pos.ne', one_mul]
        obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhdsWithin_iff.mp
          (((hval ▸ hline_deriv ν_in).tendsto_slope_zero_right).eventually (Ioi_mem_nhds hw_pos))
        refine ⟨ε, hε, fun r hr ↦ ?_⟩
        have hr_pos := hε_sub ⟨by simpa [mem_ball, Real.dist_eq, abs_of_pos hr.1] using hr.2, hr.1⟩
        simp only [zero_add, zero_smul, add_zero, smul_eq_mul, hψ_zero (D x) hDx_fr, sub_zero]
          at hr_pos
        have hψ_r_pos : 0 < ρ (D.symm (D x + r • ν_in)) := by
          have hmul := mul_pos hr.1 hr_pos
          rwa [← mul_assoc, mul_inv_cancel₀ hr.1.ne', one_mul] at hmul
        have hmem_int : D.symm (D x + r • ν_in) ∈ interior Ω := by
          by_contra hnot; by_cases hcl : D.symm (D x + r • ν_in) ∈ closure (interior Ω)
          · linarith [hρ_zero _ ⟨hcl, by rwa [interior_interior]⟩]
          · linarith [hρ_neg _ hcl]
        rw [interior_diffeomorph_image]
        exact ⟨D.symm (D x + r • ν_in), hmem_int, D.apply_symm_apply _⟩
      · intro τ' hτ'; let τ : Eucl := fderiv ℝ D.symm (D x) τ'
        have hτ_orth : ⟪τ, boundaryInwardUnitNormal Ω x⟫_ℝ = 0 := by
          have hw_orth : ⟪w, τ'⟫_ℝ = 0 := by
            rw [show ν_in = -(‖w‖⁻¹ • w) from rfl, inner_neg_right, real_inner_smul_right,
              real_inner_comm] at hτ'
            exact (mul_eq_zero.mp (neg_eq_zero.mp hτ')).resolve_left (inv_ne_zero hw_pos.ne')
          dsimp only [w, τ] at hw_orth ⊢
          rw [ringInverse_fderiv_diffeomorph hk D x, ContinuousLinearMap.adjoint_inner_left,
            ← neg_boundaryInwardUnitNormal, inner_neg_left, neg_eq_zero] at hw_orth
          rwa [real_inner_comm]
        obtain ⟨γ, hγ0, hγ_deriv, hγ_fr⟩ :=
          (hasInwardUnitNormalAt_iff.mp
            (hasInwardUnitNormalAt_boundaryInwardUnitNormal hn hΩ hx)).2.2.2 τ hτ_orth
        refine ⟨D ∘ γ, by simp [hγ0], ?_, ?_⟩
        · have hvec : fderiv ℝ (D : Eucl → Eucl) (γ 0) τ = τ' := by
            rw [hγ0]; exact DFunLike.congr_fun (fderiv_diffeomorph_comp_symm hk D x).1 τ'
          exact ((hγ0.symm ▸ hD_diff.hasFDerivAt).comp_hasDerivAt 0 hγ_deriv).congr_deriv hvec
        · filter_upwards [hγ_fr] with r hr
          rw [interior_diffeomorph_image, frontier_diffeomorph_image]; exact ⟨γ r, hr, rfl⟩
    have hin_unique : ∀ ν, HasInwardUnitNormalAt (interior (D '' Ω)) ν (D x) → ν = ν_in := by
      intro ν hν; obtain ⟨-, hν_norm, ⟨ε, hε, hray⟩, htan⟩ := hasInwardUnitNormalAt_iff.mp hν
      have horth : ∀ τ : Eucl, ⟪τ, ν⟫_ℝ = 0 → ⟪gradient ψ (D x), τ⟫_ℝ = 0 := fun τ hτ ↦ by
        obtain ⟨γ, hγ0, hγ_deriv, hγ_fr⟩ := htan τ hτ
        have hψγ : (fun r ↦ ψ (γ r)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
          filter_upwards [hγ_fr] with r hr; exact hψ_zero (γ r) hr
        have hderiv0 : deriv (fun r ↦ ψ (γ r)) 0 = 0 := by rw [hψγ.deriv_eq]; simp
        have hψ_at : HasFDerivAt ψ (InnerProductSpace.toDual ℝ _ (gradient ψ (D x))) (γ 0) := by
          rw [hγ0]; exact hasGradientAt_iff_hasFDerivAt.mp (hψ_diff (D x)).hasGradientAt
        have hcomp := hψ_at.comp_hasDerivAt 0 hγ_deriv
        rw [show deriv (fun r ↦ ψ (γ r)) 0 = ⟪gradient ψ (D x), τ⟫_ℝ from by
          change deriv (ψ ∘ γ) 0 = _; rw [hcomp.deriv, InnerProductSpace.toDual_apply_apply]]
          at hderiv0; exact hderiv0
      set c : ℝ := ⟪gradient ψ (D x), ν⟫_ℝ
      have hcol : gradient ψ (D x) = c • ν := by
        have hw0 : ⟪gradient ψ (D x) - c • ν, ν⟫_ℝ = 0 := by
          rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm]; simp [c]
        have h0 := horth (gradient ψ (D x) - c • ν) hw0
        exact sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℝ).mp (by
          rw [inner_sub_right, real_inner_smul_right, hw0, mul_zero, sub_zero,
            real_inner_comm, h0]))
      have hc_nn : 0 ≤ c := by
        refine ge_of_tendsto (hline_deriv ν).tendsto_slope_zero_right ?_
        filter_upwards [Ioo_mem_nhdsGT hε, self_mem_nhdsWithin] with r hr hrpos
        simp only [zero_add, zero_smul, add_zero, smul_eq_mul, hψ_zero (D x) hDx_fr, sub_zero]
        exact mul_nonneg (inv_pos.mpr hrpos).le (hψ_pos _ (hray r hr)).le
      have hc_pos : 0 < c := lt_of_le_of_ne hc_nn fun hc0 ↦ by
        rw [← hc0, zero_smul, hgrad_ψ, neg_eq_zero] at hcol; exact hw_ne hcol
      have hc_norm : ‖w‖ = c := by
        have := congrArg norm hcol
        rwa [hgrad_ψ, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, hν_norm, mul_one]
          at this
      rw [show ν = c⁻¹ • gradient ψ (D x) by
        rw [hcol, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul], hgrad_ψ, ← hc_norm, smul_neg]
    have hchoose : boundaryInwardUnitNormal (D '' Ω) (D x) = ν_in := by
      rw [boundaryInwardUnitNormal_def]; split_ifs with h_ex
      · exact hin_unique _ (Classical.choose_spec h_ex)
      · exact (h_ex ⟨ν_in, hin_exists⟩).elim
    rw [boundaryOutwardUnitNormal_def, hchoose]; dsimp only [ν_in]; rw [neg_neg]
  · have hx' : D x ∉ frontier (interior (D '' Ω)) := by
      rw [interior_diffeomorph_image, frontier_diffeomorph_image]
      rintro ⟨z, hz, hze⟩; exact hx (D.injective hze ▸ hz)
    rw [boundaryOutwardUnitNormal_of_notMem_frontier hx',
      boundaryOutwardUnitNormal_of_notMem_frontier hx, map_zero, smul_zero]

private def adjCLM : (Eucl →L[ℝ] Eucl) →L[ℝ] (Eucl →L[ℝ] Eucl) :=
  { toFun := ContinuousLinearMap.adjoint
    map_add' := fun A B ↦ map_add ContinuousLinearMap.adjoint A B
    map_smul' := fun _ _ ↦ by simp
    cont := ContinuousLinearMap.adjoint.continuous }

private theorem affineIsometryEquiv_hasFDerivAt' {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : P ≃ᵃⁱ[ℝ] Q) (x : P) :
    HasFDerivAt e e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap x := by
  rw [show (e : P → Q) = fun y ↦
      e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap y + e 0 from
    funext fun y ↦ by simpa [vadd_eq_add] using e.map_vadd 0 y]
  exact
    (e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).add_const
      (e 0)

private theorem continuous_normalGraphEmbedding' {V : Type*} [NormedAddCommGroup V]
    {g : V → ℝ} (hg : Continuous g) : Continuous (normalGraphEmbedding g) := by
  rw [show normalGraphEmbedding g = fun z ↦ WithLp.toLp 2 (g z, z) from
    funext fun z ↦ WithLp.ofLp_injective 2
      (Prod.ext (TauCeti.normalGraphEmbedding_fst g z) (TauCeti.normalGraphEmbedding_snd g z))]
  exact (WithLp.homeomorphProd 2 ℝ V).symm.continuous.comp (hg.prodMk continuous_id)

private theorem inner_outwardNormal_fderiv_graph_eq_zero {Ω : Set Eucl}
    {e : Eucl ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))}
    {g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {a b : ℝ} (hg_cd : ContDiff ℝ ∞ g)
    (hmem_fr : ∀ z ∈ normalCylinder a b,
      (e.symm z ∈ frontier (interior Ω) ↔ (WithLp.ofLp z).1 = g (WithLp.ofLp z).2))
    {ρ : Eucl → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_zero : ∀ x ∈ frontier (interior Ω), ρ x = 0)
    (hρ_grad : ∀ x ∈ frontier (interior Ω), gradient ρ x = boundaryInwardUnitNormal Ω x)
    {y : EuclideanSpace ℝ (Fin (n - 1))} (hy : normalGraphEmbedding g y ∈ normalCylinder a b)
    (u : EuclideanSpace ℝ (Fin (n - 1))) :
    ⟪boundaryOutwardUnitNormal Ω (e.symm (normalGraphEmbedding g y)),
      fderiv ℝ (fun z ↦ e.symm (normalGraphEmbedding g z)) y u⟫_ℝ = 0 := by
  let φ : EuclideanSpace ℝ (Fin (n - 1)) → Eucl := fun z ↦ e.symm (normalGraphEmbedding g z)
  have hφ_diff : DifferentiableAt ℝ φ y :=
    ((affineIsometryEquiv_hasFDerivAt' e.symm (normalGraphEmbedding g y)).comp y
      (hg_cd.differentiable (by simp) y).hasFDerivAt.normalGraphEmbedding).differentiableAt
  have hev : (fun z ↦ ρ (φ z)) =ᶠ[𝓝 y] 0 := by
    filter_upwards [(isOpen_normalCylinder a b).preimage
      (continuous_normalGraphEmbedding' hg_cd.continuous) |>.mem_nhds hy] with z hz
    exact hρ_zero _ ((hmem_fr _ hz).mpr (by simp))
  have hρ_at : HasFDerivAt ρ (InnerProductSpace.toDual ℝ Eucl (gradient ρ (φ y))) (φ y) :=
    hasGradientAt_iff_hasFDerivAt.mp ((hρ_cd.differentiable (by simp)) (φ y)).hasGradientAt
  have hu := DFunLike.congr_fun ((hρ_at.comp y hφ_diff.hasFDerivAt).unique
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).congr_of_eventuallyEq hev)) u
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, zero_apply] at hu
  rwa [hρ_grad (φ y) ((hmem_fr _ hy).mpr (by simp)), ← neg_boundaryOutwardUnitNormal,
    inner_neg_left, neg_eq_zero] at hu

/-- **Measure-level Nanson pushforward**: for `2 ≤ n`, `hΩ : IsCompactSmoothDomain Ω`, and a
`C¹` diffeomorphism `D`, pushing forward `surfaceMeasure Ω` weighted by `surfaceJacobian D Ω`
along `D` yields `surfaceMeasure (D '' Ω)`. -/
theorem map_surfaceMeasure_withDensity_surfaceJacobian (hn : 2 ≤ n)
    {Ω : Set Eucl} (hΩ : IsCompactSmoothDomain Ω) {k : ℕ∞ω} (hk : 1 ≤ k) (D : EuclDiff(k)) :
    Measure.map D ((surfaceMeasure Ω).withDensity
      fun x ↦ ENNReal.ofReal (surfaceJacobian D Ω x)) = surfaceMeasure (D '' Ω) := by
  classical
  let E := EuclideanSpace ℝ (Fin (n - 1))
  have hfinE : Module.finrank ℝ E = n - 1 := finrank_euclideanSpace_fin
  have hdim : Module.finrank ℝ E + 1 = Module.finrank ℝ Eucl := by
    rw [hfinE, finrank_euclideanSpace_fin]; omega
  obtain ⟨ρ, hρ_cd, _, hρ_zero, _, hρ_grad⟩ :=
    exists_globalSmoothDefiningFunction hn hΩ.isSmoothBoundedDomain_interior
  have hρ_grad' : ∀ x ∈ frontier (interior Ω), gradient ρ x = boundaryInwardUnitNormal Ω x :=
    fun x hx ↦ (hasInwardUnitNormalAt_iff_eq_boundaryInwardUnitNormal hn
      hΩ.isSmoothBoundedDomain_interior hx).mp (((hρ_grad x hx).2 _).mpr rfl)
  have hchart_at : ∀ x₀ ∈ frontier (interior Ω),
      ∃ (e : Eucl ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (g : E → ℝ) (a b : ℝ),
        x₀ ∈ e.symm '' normalCylinder a b ∧ ContDiff ℝ ∞ g ∧
        (∀ z ∈ normalCylinder a b,
          (e.symm z ∈ frontier (interior Ω) ↔ (WithLp.ofLp z).1 = g (WithLp.ofLp z).2)) := by
    intro x₀ hx₀
    obtain ⟨V, φ, hV, hx₀V, hφ, hφ0, hgrad, hchart⟩ :=
      (isSmoothBoundedDomain_iff.mp hΩ.isSmoothBoundedDomain_interior).2.2 x₀ hx₀
    obtain ⟨e, g, a, b, hex, -, ha, hb, hg_cd, -, -, -, -, -, -, hmem_fr, -⟩ :=
      exists_smoothGraphChart_of_definingFunction hn isOpen_interior hV hx₀V hφ hφ0 hgrad hchart
    exact ⟨e, g, a, b, ⟨0, zero_mem_normalCylinder ha hb, by rw [← hex, e.symm_apply_apply]⟩,
      hg_cd, hmem_fr⟩
  choose e g a b hx_cyl hg_cd hmem_fr using hchart_at
  have hfr_cpt : IsCompact (frontier (interior Ω)) :=
    hΩ.isCompact.of_isClosed_subset isClosed_frontier
      (hΩ.frontier_interior.symm ▸ hΩ.frontier_subset)
  obtain ⟨t, ht⟩ := hfr_cpt.elim_finite_subcover
    (fun x : frontier (interior Ω) ↦ (e x.1 x.2).symm '' normalCylinder (a x.1 x.2) (b x.1 x.2))
    (fun x ↦ (e x.1 x.2).symm.toHomeomorph.isOpenMap _ (isOpen_normalCylinder _ _))
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hx_cyl x hx⟩)
  let m := t.card; let idx := (t.equivFin).symm
  let eᵢ := fun i : Fin m ↦ e (idx i).1.1 (idx i).1.2
  let gᵢ := fun i : Fin m ↦ g (idx i).1.1 (idx i).1.2
  let aᵢ := fun i : Fin m ↦ a (idx i).1.1 (idx i).1.2
  let bᵢ := fun i : Fin m ↦ b (idx i).1.1 (idx i).1.2
  let U : Fin m → Set Eucl := fun i ↦ (eᵢ i).symm '' normalCylinder (aᵢ i) (bᵢ i)
  have hU_open : ∀ i : Fin m, IsOpen (U i) := fun i ↦
    (eᵢ i).symm.toHomeomorph.isOpenMap _ (isOpen_normalCylinder _ _)
  have hU_cov : frontier Ω ⊆ ⋃ i : Fin m, U i := fun x hx ↦ by
    obtain ⟨y, hyt, hyx⟩ := mem_iUnion₂.mp (ht (hΩ.frontier_interior.symm ▸ hx))
    exact mem_iUnion.mpr ⟨t.equivFin ⟨y, hyt⟩, by simpa [U, eᵢ, aᵢ, bᵢ, idx] using hyx⟩
  let W : Fin m → Set Eucl := fun i ↦ U i \ ⋃ j : Fin m, ⋃ (_ : j < i), U j
  have hW_meas : ∀ i : Fin m, MeasurableSet (W i) := fun i ↦
    (hU_open i).measurableSet.diff (MeasurableSet.iUnion fun j ↦
      MeasurableSet.iUnion fun _ ↦ (hU_open j).measurableSet)
  have hW_disj : Pairwise (Function.onFun Disjoint W) := fun i j hij ↦ by
    dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hxj.2 (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hlt, hxi.1⟩⟩)
    · exact hxi.2 (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hgt, hxj.1⟩⟩)
  have hW_cov : ⋃ i : Fin m, W i = ⋃ i : Fin m, U i := by
    refine Subset.antisymm (iUnion_subset fun i ↦ sdiff_subset.trans (subset_iUnion U i)) ?_
    intro x hx
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp hx
    let S_x := Finset.univ.filter fun i : Fin m ↦ x ∈ U i
    have hne : S_x.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    refine mem_iUnion.mpr ⟨S_x.min' hne, (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2, ?_⟩
    intro hprev; simp only [mem_iUnion] at hprev; obtain ⟨j, hlt, hj⟩ := hprev
    have hle := Finset.min'_le S_x j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    exact (lt_of_lt_of_le hlt hle).false
  let φ : Fin m → E → Eucl := fun i y ↦ (eᵢ i).symm (normalGraphEmbedding (gᵢ i) y)
  let A : Fin m → Set E := fun i ↦ φ i ⁻¹' (frontier Ω ∩ W i)
  have hA_meas : ∀ i : Fin m, MeasurableSet (A i) := fun i ↦
    (isClosed_frontier.measurableSet.inter (hW_meas i)).preimage
      ((eᵢ i).symm.continuous.comp
        (continuous_normalGraphEmbedding' (hg_cd _ _).continuous)).measurable
  have hφ_inj : ∀ i : Fin m, Function.Injective (φ i) := fun i ↦
    (eᵢ i).symm.injective.comp (injective_normalGraphEmbedding _)
  have hφ_img : ∀ i : Fin m, φ i '' A i = frontier Ω ∩ W i := fun i ↦ by
    refine Subset.antisymm (image_preimage_subset _ _) (fun x ⟨hxfr, hxW⟩ ↦ ?_)
    obtain ⟨z, hz, rfl⟩ := hxW.1
    have hfst : (WithLp.ofLp z).1 = gᵢ i (WithLp.ofLp z).2 :=
      (hmem_fr _ _ z hz).mp (hΩ.frontier_interior.symm.subset hxfr)
    have hng : normalGraphEmbedding (gᵢ i) (WithLp.ofLp z).2 = z :=
      WithLp.ofLp_injective 2 (Prod.ext
        ((TauCeti.normalGraphEmbedding_fst _ _).trans hfst.symm)
        (TauCeti.normalGraphEmbedding_snd _ _))
    refine ⟨(WithLp.ofLp z).2, ?_, by dsimp only [φ]; rw [hng]⟩
    change φ i (WithLp.ofLp z).2 ∈ frontier Ω ∩ W i
    rw [show φ i (WithLp.ofLp z).2 = (eᵢ i).symm z by dsimp only [φ]; rw [hng]]
    exact ⟨hxfr, hxW⟩
  have hfr_eq : frontier Ω = ⋃ i : Fin m, φ i '' A i := by
    simp_rw [hφ_img, ← inter_iUnion, hW_cov]; exact (inter_eq_self_of_subset_left hU_cov).symm
  have hfr_disj : Pairwise (Function.onFun Disjoint fun i : Fin m ↦ φ i '' A i) := fun i j hij ↦ by
    dsimp only [Function.onFun]; rw [hφ_img i, hφ_img j]
    exact (hW_disj hij).mono inter_subset_right inter_subset_right
  have hk_ne : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
  have hD_cd : ContDiff ℝ k (D : _ → _) := contMDiff_iff_contDiff.mp D.contMDiff_toFun
  have hφ_fd : ∀ (i : Fin m) (y : E), HasFDerivAt (φ i)
      ((eᵢ i).symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (gᵢ i) y).normalGraphL) y := fun i y ↦
    (affineIsometryEquiv_hasFDerivAt' (eᵢ i).symm (normalGraphEmbedding (gᵢ i) y)).comp y
      ((hg_cd _ _).differentiable (by simp) y).hasFDerivAt.normalGraphEmbedding
  have hφ_fderiv_inj : ∀ i : Fin m, ∀ y : E, Function.Injective (fderiv ℝ (φ i) y) := fun i y ↦ by
    rw [(hφ_fd i y).fderiv]; refine (eᵢ i).symm.linearIsometryEquiv.injective.comp ?_
    change Function.Injective ⇑(fderiv ℝ (gᵢ i) y).normalGraphL
    rw [ContinuousLinearMap.coe_normalGraphL]; exact injective_normalGraphEmbedding _
  have hjac_eq : ∀ i : Fin m, ∀ y ∈ A i,
      (fderiv ℝ (D ∘ φ i) y).normDet =
        surfaceJacobian D Ω (φ i y) * (fderiv ℝ (φ i) y).normDet := fun i y hyA ↦ by
    have hx_cyl_mem : normalGraphEmbedding (gᵢ i) y ∈ normalCylinder (aᵢ i) (bᵢ i) := by
      rcases (hyA.2).1 with ⟨z, hz, hz_eq⟩; rwa [(eᵢ i).symm.injective hz_eq.symm]
    have hxfr : φ i y ∈ frontier (interior Ω) := hΩ.frontier_interior.symm ▸ hyA.1
    have hcomp := ((hD_cd.differentiable hk_ne (φ i y)).hasFDerivAt.comp y (hφ_fd i y)).fderiv
    let eL : Eucl ≃ₗ[ℝ] Eucl :=
      { toLinearMap := (fderiv ℝ D (φ i y)).toLinearMap
        invFun := (fderiv ℝ D.symm (D (φ i y))).toLinearMap
        left_inv := fun v ↦ DFunLike.congr_fun (fderiv_diffeomorph_comp_symm hk D (φ i y)).2 v
        right_inv := fun v ↦ DFunLike.congr_fun (fderiv_diffeomorph_comp_symm hk D (φ i y)).1 v }
    have hadj_eq : ‖eL.symm.toLinearMap.adjoint (boundaryOutwardUnitNormal Ω (φ i y))‖ =
        ‖(Ring.inverse (fderiv ℝ D (φ i y))).adjoint (boundaryOutwardUnitNormal Ω (φ i y))‖ := by
      congr 1; refine ext_inner_right ℝ fun v ↦ ?_
      rw [LinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
      simp [eL, ringInverse_fderiv_diffeomorph hk D (φ i y)]
    change (fderiv ℝ (D ∘ φ i) y).toLinearMap.normDet = _
    have hlin_eq : (fderiv ℝ (D ∘ φ i) y).toLinearMap =
        eL.toLinearMap ∘ₗ (fderiv ℝ (φ i) y).toLinearMap := by
      refine LinearMap.ext fun u ↦ ?_
      change fderiv ℝ (D ∘ φ i) y u = fderiv ℝ D (φ i y) (fderiv ℝ (φ i) y u)
      rw [hcomp, (hφ_fd i y).fderiv]; rfl
    rw [hlin_eq, LinearMap.normDet_comp_of_orthogonal_unit hdim eL (fderiv ℝ (φ i) y).toLinearMap
        (norm_boundaryOutwardUnitNormal hn hΩ.isSmoothBoundedDomain_interior hxfr)
        (inner_outwardNormal_fderiv_graph_eq_zero (hg_cd _ _) (hmem_fr _ _) hρ_cd hρ_zero
          hρ_grad' hx_cyl_mem),
      hadj_eq, surfaceJacobian_apply]
  ext s hs
  rw [show (D : Eucl → Eucl) = D.toHomeomorph from rfl,
    Measure.map_apply D.toHomeomorph.measurable hs,
    withDensity_apply _ (D.toHomeomorph.measurable hs), surfaceMeasure_def, surfaceMeasure_def,
    show frontier (D.toHomeomorph '' Ω) = frontier (D '' Ω) from rfl,
    frontier_diffeomorph_image, hfr_eq, image_iUnion,
    show (⋃ i : Fin m, (D : Eucl → Eucl) '' (φ i '' A i)) =
      (⋃ i : Fin m, D.toHomeomorph '' (φ i '' A i)) from rfl,
    Measure.restrict_iUnion (fun i j hij ↦ by
      dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro z hz₁ hz₂
      rcases hz₁ with ⟨x₁, hx₁, rfl⟩; rcases hz₂ with ⟨x₂, hx₂, hxeq⟩
      exact Set.disjoint_left.mp (hfr_disj hij) hx₁ (D.injective hxeq ▸ hx₂))
      (fun i ↦ D.toHomeomorph.measurableEmbedding.measurableSet_image.mpr
        (by rw [hφ_img i]; exact isClosed_frontier.measurableSet.inter (hW_meas i))),
    Measure.sum_apply _ hs, tsum_fintype]
  have hLHS_i : ∀ i : Fin m, μHE[n - 1].restrict (D.toHomeomorph '' (φ i '' A i)) s =
      ∫⁻ y in A i, ENNReal.ofReal (fderiv ℝ (φ i) y).normDet *
        (D.toHomeomorph ⁻¹' s).indicator
          (fun x ↦ ENNReal.ofReal (surfaceJacobian D Ω x)) (φ i y) := fun i ↦ by
    rw [← setLIntegral_one, ← lintegral_indicator hs,
      show ∫⁻ z in D.toHomeomorph '' (φ i '' A i), s.indicator (fun _ ↦ 1) z ∂μHE[n - 1] =
        ∫⁻ y in A i, ENNReal.ofReal (fderiv ℝ (D ∘ φ i) y).normDet *
          s.indicator (fun _ ↦ 1) ((D ∘ φ i) y) from by
        rw [show (D.toHomeomorph : Eucl → Eucl) '' (φ i '' A i) =
          (D : Eucl → Eucl) '' (φ i '' A i) from rfl, image_image]
        have h := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul (f := D ∘ φ i)
          (hA_meas i)
          (fun y _ ↦ (hD_cd.differentiable hk_ne (φ i y)).comp y (hφ_fd i y).differentiableAt)
          (fun y _ ↦ by
            rw [((hD_cd.differentiable hk_ne (φ i y)).hasFDerivAt.comp y
              (hφ_fd i y).differentiableAt.hasFDerivAt).fderiv]
            intro a b hab; have h1 := congrArg (fderiv ℝ D.symm (D (φ i y))) hab
            change ((fderiv ℝ D.symm (D (φ i y))).comp (fderiv ℝ D (φ i y)))
                (fderiv ℝ (φ i) y a) =
              ((fderiv ℝ D.symm (D (φ i y))).comp (fderiv ℝ D (φ i y)))
                (fderiv ℝ (φ i) y b) at h1
            rw [(fderiv_diffeomorph_comp_symm hk D (φ i y)).2] at h1; exact hφ_fderiv_inj i y h1)
          (D.injective.comp (hφ_inj i)).injOn (s.indicator (fun _ ↦ 1))
        rwa [hfinE] at h]
    refine setLIntegral_congr_fun (hA_meas i) fun y hyA ↦ ?_
    rw [hjac_eq i y hyA, ENNReal.ofReal_mul (surfaceJacobian_nonneg D Ω (φ i y))]
    by_cases hys : D (φ i y) ∈ s
    · rw [Function.comp_apply, Set.indicator_of_mem hys,
        Set.indicator_of_mem (show φ i y ∈ D.toHomeomorph ⁻¹' s from hys), mul_one, mul_comm]
    · rw [Function.comp_apply, Set.indicator_of_notMem hys,
        Set.indicator_of_notMem (show φ i y ∉ D.toHomeomorph ⁻¹' s from hys), mul_zero, mul_zero]
  simp_rw [hLHS_i]
  rw [← lintegral_indicator (D.toHomeomorph.measurable hs),
    lintegral_iUnion (fun i ↦ by
      rw [hφ_img i]; exact isClosed_frontier.measurableSet.inter (hW_meas i))
      hfr_disj, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul (f := φ i)
    (hA_meas i) (fun y _ ↦ (hφ_fd i y).differentiableAt) (fun y _ ↦ hφ_fderiv_inj i y)
    (hφ_inj i).injOn
    ((D.toHomeomorph ⁻¹' s).indicator fun x ↦ ENNReal.ofReal (surfaceJacobian D Ω x))
  rwa [hfinE] at h

private theorem aemeasurable_ofReal_surfaceJacobian (hn : 2 ≤ n)
    {Ω : Set Eucl} (hΩ : IsCompactSmoothDomain Ω) {k : ℕ∞ω} (hk : 1 ≤ k) (D : EuclDiff(k)) :
    AEMeasurable (fun x ↦ ENNReal.ofReal (surfaceJacobian D Ω x)) (surfaceMeasure Ω) := by
  obtain ⟨N, hN_cd, _, _, hN_eq⟩ :=
    exists_smoothOutwardNormalExtension hn hΩ.isSmoothBoundedDomain_interior
  have hD_cd : ContDiff ℝ 1 (D : _ → _) := (contMDiff_iff_contDiff.mp D.contMDiff_toFun).of_le hk
  have hDs_cd : ContDiff ℝ 1 (D.symm : _ → _) :=
    (contMDiff_iff_contDiff.mp D.contMDiff_invFun).of_le hk
  have hae : AEStronglyMeasurable (fun x ↦ surfaceJacobian D Ω x) (surfaceMeasure Ω) := by
    refine AEStronglyMeasurable.congr
      ((((ContinuousLinearMap.contDiff_det (𝕜 := ℝ) (E := Eucl) (r := 0)).continuous.comp
        (hD_cd.continuous_fderiv one_ne_zero)).abs).mul
        (((adjCLM.continuous.comp ((hDs_cd.continuous_fderiv one_ne_zero).comp D.continuous)
          ).clm_apply hN_cd.continuous).norm)).aestronglyMeasurable ?_
    filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
    rw [Pi.mul_apply, surfaceJacobian_apply, ringInverse_fderiv_diffeomorph hk D x,
      ← hN_eq x (hΩ.frontier_interior.symm ▸ hx)]; rfl
  exact ENNReal.measurable_ofReal.aemeasurable.comp_aemeasurable hae.aemeasurable

/-- Integrability equivalence for surface integrals under a `C¹` diffeomorphism. -/
theorem integrable_surfaceMeasure_diffeomorph_image_iff {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hn : 2 ≤ n) {Ω : Set Eucl}
    (hΩ : IsCompactSmoothDomain Ω) {k : ℕ∞ω} (hk : 1 ≤ k) (D : EuclDiff(k)) (f : Eucl → F) :
    Integrable f (surfaceMeasure (D '' Ω)) ↔
      Integrable (fun x ↦ surfaceJacobian D Ω x • f (D x)) (surfaceMeasure Ω) := by
  rw [← map_surfaceMeasure_withDensity_surfaceJacobian hn hΩ hk D,
    show Measure.map (D : Eucl → Eucl) _ = Measure.map D.toHomeomorph _ from rfl,
    D.toHomeomorph.measurableEmbedding.integrable_map_iff,
    integrable_withDensity_iff_integrable_smul₀'
      (aemeasurable_ofReal_surfaceJacobian hn hΩ hk D)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (surfaceJacobian_nonneg D Ω _), Function.comp_apply]; rfl

/-- **Diffeomorphic change of variables for boundary surface integrals**: for `2 ≤ n`, any compact
smooth-boundary domain `Ω`, any `C¹` diffeomorphism `D`, and any `f : ℝⁿ → F`,
`∫ y, f y ∂surfaceMeasure (D '' Ω) = ∫ x, surfaceJacobian D Ω x • f (D x) ∂surfaceMeasure Ω`. -/
theorem integral_surfaceMeasure_diffeomorph_image {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hn : 2 ≤ n) {Ω : Set Eucl}
    (hΩ : IsCompactSmoothDomain Ω) {k : ℕ∞ω} (hk : 1 ≤ k) (D : EuclDiff(k)) (f : Eucl → F) :
    ∫ y, f y ∂surfaceMeasure (D '' Ω) =
      ∫ x, surfaceJacobian D Ω x • f (D x) ∂surfaceMeasure Ω := by
  rw [← map_surfaceMeasure_withDensity_surfaceJacobian hn hΩ hk D,
    show Measure.map (D : Eucl → Eucl) _ = Measure.map D.toHomeomorph _ from rfl,
    D.toHomeomorph.measurableEmbedding.integral_map, integral_withDensity_eq_integral_toReal_smul₀
      (aemeasurable_ofReal_surfaceJacobian hn hΩ hk D)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (surfaceJacobian_nonneg D Ω _)]; rfl

end DiffeomorphAndSurfaceMeasure

end SmoothBoundary

end
