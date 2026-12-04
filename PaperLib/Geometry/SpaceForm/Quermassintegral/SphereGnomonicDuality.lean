module

public import PaperLib.Geometry.SpaceForm.LambdaBall
public import PaperLib.Geometry.SpaceForm.Quermassintegral.BoundaryChart

import PaperLib.Geometry.Convex.RadialArea
import PaperLib.Geometry.SpaceForm.RadialArea.Sphere
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Geometry.Sphere.Connected

/-!
# Space-Form Quermassintegrals: Spherical Isometry Invariance & Projective Contraction

Proofs under standard Lean axioms of:
1. Orthogonal isometry invariance (`EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] _`) for `sphereDual`,
   `IsSphereBoundaryChart`, `spherePrincipalCurvatures`, `IsSphereStrictConvex`, `sphereVol`,
   `sphereArea`, and `sphereCurvIntegral`.
2. Connectedness of `frontier (sphereDual K)` for any compact domain `K ⊂ 𝕊^{n+1}` ($n \ge 1$)
   with nonempty interior satisfying `K ⊆ sphereOpenHemisphere z` and
   `sphereDual K ⊆ sphereOpenHemisphere (-z)`, via northern gnomonic projection and
   `Convex.range_radialBoundaryMap_of_isStarBody`.
3. Projective linear lift `sphereGnomonicContractLin s y₀` on $\mathbb{R}^{n+2}$ realizing the
   gnomonic affine contraction $y \mapsto s y + (1 - s) y_0$ ($s > 0$) on the open northern
   hemisphere of $\mathbb{S}^{n+1}$, together with its inverse and transpose inverse.

## Main declarations

* `SpaceForm.exists_sphereLinearIsometryEquiv_northPole`: orthogonal transformation mapping
  `northPole` to any `z : SphereAmbient n`.
* `SpaceForm.sphereDual_image_linearIsometry`,
  `SpaceForm.isSphereStrictConvex_image_linearIsometry`,
  `SpaceForm.sphereCurvIntegral_image_linearIsometry` (invariance of spherical volume, boundary
  area, and all curvature integrals).
* `SpaceForm.isConnected_frontier_sphereDual_of_hemisphere`: connectedness of
  `frontier (sphereDual K)` for hemisphere-contained spherical domains ($n \ge 1$).
* `SpaceForm.sphereGnomonicContractLin`, `SpaceForm.sphereGnomonicContractLin_inv`,
  `SpaceForm.sphereGnomonicContractLinAdjInv`: projective linear contraction operators on
  $\mathbb{R}^{n+2}$.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Metric Module Set TauCeti
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace SpaceForm

/-! ### 1. Orthogonal Isometry Invariance on `SphereAmbient n` -/

/-- Orthogonal projection from $\mathbb{R}^{n+2}$ onto the first $n + 1$ coordinates
$\mathbb{R}^{n+1}$. -/
def projFirstS {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + 2))) : EuclideanAmbient n :=
  WithLp.toLp 2 (fun i : Fin (n + 1) ↦ v i.castSucc)

@[simp] theorem projFirstS_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + 2)))
    (i : Fin (n + 1)) : projFirstS v i = v i.castSucc := rfl

private lemma projFirstS_lift {n : ℕ} (y : EuclideanAmbient n) :
    projFirstS (sphereEquatorialLift y) = y := by
  ext i; simp [sphereEquatorialLift_def]

private lemma projFirstS_single_last (n : ℕ) :
    projFirstS (EuclideanSpace.single (Fin.last (n + 1)) (1 : ℝ)) = 0 := by
  ext i; simp [projFirstS]

private lemma vec_decomp_lastS {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + 2))) :
    v = sphereEquatorialLift (projFirstS v) +
      v (Fin.last (n + 1)) • EuclideanSpace.single (Fin.last (n + 1)) 1 := by
  ext i; refine Fin.lastCases ?_ ?_ i <;> simp [sphereEquatorialLift_def, projFirstS]

private lemma inner_lastS {n : ℕ} (u v : EuclideanSpace ℝ (Fin (n + 2))) :
    ⟪u, v⟫ = ⟪projFirstS u, projFirstS v⟫ + u (Fin.last (n + 1)) * v (Fin.last (n + 1)) := by
  conv_lhs => rw [vec_decomp_lastS u, vec_decomp_lastS v]
  have h1 : ⟪sphereEquatorialLift (projFirstS u),
      EuclideanSpace.single (Fin.last (n + 1)) (1 : ℝ)⟫ = 0 := by
    simpa [SphereSpace.coe_val_northPole] using
      inner_sphereEquatorialLift_northPole (c := 1) (projFirstS u)
  have h2 : ⟪EuclideanSpace.single (Fin.last (n + 1)) (1 : ℝ),
      sphereEquatorialLift (projFirstS v)⟫ = 0 := by
    rw [real_inner_comm]; simpa [SphereSpace.coe_val_northPole] using
      inner_sphereEquatorialLift_northPole (c := 1) (projFirstS v)
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_sphereEquatorialLift, h1, h2, real_inner_self_eq_norm_sq, PiLp.norm_single, norm_one]
  ring

/-- Existence of a linear isometry equivalence `U : ℝ^{n+2} ≃ₗᵢ[ℝ] ℝ^{n+2}` mapping
`northPole` to any given `z : SphereAmbient n`. -/
theorem exists_sphereLinearIsometryEquiv_northPole {n : ℕ} (z : SphereAmbient n) :
    ∃ U : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)),
      U ((SphereSpace.northPole : SphereAmbient n).val : EuclideanSpace ℝ (Fin (n + 2))) =
        (z.val : EuclideanSpace ℝ (Fin (n + 2))) := by
  let E := EuclideanSpace ℝ (Fin (n + 2))
  let pN : E := ((SphereSpace.northPole : SphereAmbient n).val : E)
  have hpN : ‖pN‖ = 1 := (SphereSpace.northPole : SphereAmbient n).norm_val
  have hz : ‖(z.val : E)‖ = 1 := z.norm_val
  have hdim1 : Module.finrank ℝ (ℝ ∙ pN)ᗮ = n + 1 := by
    have h := (ℝ ∙ pN).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (SphereSpace.val_ne_zero _), finrank_euclideanSpace_fin] at h
    omega
  have hdim2 : Module.finrank ℝ (ℝ ∙ (z.val : E))ᗮ = n + 1 := by
    have h := (ℝ ∙ (z.val : E)).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (SphereSpace.val_ne_zero z), finrank_euclideanSpace_fin] at h
    omega
  let b1 := stdOrthonormalBasis ℝ (ℝ ∙ pN)ᗮ
  let b2 := stdOrthonormalBasis ℝ (ℝ ∙ (z.val : E))ᗮ
  let eIdx : Fin (Module.finrank ℝ (ℝ ∙ pN)ᗮ) ≃ Fin (Module.finrank ℝ (ℝ ∙ (z.val : E))ᗮ) :=
    finCongr (hdim1.trans hdim2.symm)
  let gOrth : (ℝ ∙ pN)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ (z.val : E))ᗮ :=
    b1.repr.trans ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eIdx).trans b2.repr.symm)
  let proj1 (v : E) : (ℝ ∙ pN)ᗮ := ⟨v - ⟪v, pN⟫ • pN, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hpN, one_pow, mul_one, sub_self]⟩
  let proj2 (v : E) : (ℝ ∙ (z.val : E))ᗮ := ⟨v - ⟪v, (z.val : E)⟫ • (z.val : E), by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hz, one_pow, mul_one, sub_self]⟩
  have hproj1_orth : ∀ v : E, ⟪pN, (proj1 v : E)⟫ = 0 := fun v ↦
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (proj1 v).2
  have hproj2_orth : ∀ w : (ℝ ∙ (z.val : E))ᗮ, ⟪(z.val : E), (w : E)⟫ = 0 := fun w ↦
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
  have hproj1_orth' : ∀ w : (ℝ ∙ pN)ᗮ, ⟪pN, (w : E)⟫ = 0 := fun w ↦
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
  let T : E →ₗ[ℝ] E :=
    { toFun := fun v ↦ ⟪v, pN⟫ • (z.val : E) + (gOrth (proj1 v) : E)
      map_add' := fun u v ↦ by
        have hpa : proj1 (u + v) = proj1 u + proj1 v := Subtype.ext (by
          simp [proj1, inner_add_left, add_smul]; abel)
        rw [hpa, map_add, Submodule.coe_add, inner_add_left, add_smul]; abel
      map_smul' := fun c v ↦ by
        have hps : proj1 (c • v) = c • proj1 v := Subtype.ext (by
          simp [proj1, real_inner_smul_left, smul_sub, smul_smul])
        simp only [RingHom.id_apply, hps, map_smul, SetLike.val_smul, real_inner_smul_left,
          smul_add, smul_smul] }
  let S : E →ₗ[ℝ] E :=
    { toFun := fun v ↦ ⟪v, (z.val : E)⟫ • pN + (gOrth.symm (proj2 v) : E)
      map_add' := fun u v ↦ by
        have hpa : proj2 (u + v) = proj2 u + proj2 v := Subtype.ext (by
          simp [proj2, inner_add_left, add_smul]; abel)
        rw [hpa, map_add, Submodule.coe_add, inner_add_left, add_smul]; abel
      map_smul' := fun c v ↦ by
        have hps : proj2 (c • v) = c • proj2 v := Subtype.ext (by
          simp [proj2, real_inner_smul_left, smul_sub, smul_smul])
        simp only [RingHom.id_apply, hps, map_smul, SetLike.val_smul, real_inner_smul_left,
          smul_add, smul_smul] }
  have hTnorm : ∀ v : E, ‖T v‖ = ‖v‖ := fun v ↦ by
    have hv_dec : v = ⟪v, pN⟫ • pN + (proj1 v : E) := by simp [proj1]
    have horth1 : ⟪⟪v, pN⟫ • pN, (proj1 v : E)⟫ = 0 := by
      rw [real_inner_smul_left, hproj1_orth v, mul_zero]
    have horth2 : ⟪⟪v, pN⟫ • (z.val : E), (gOrth (proj1 v) : E)⟫ = 0 := by
      rw [real_inner_smul_left, hproj2_orth (gOrth (proj1 v)), mul_zero]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖⟪v, pN⟫ • (z.val : E) + (gOrth (proj1 v) : E)‖ ^ 2 = ‖v‖ ^ 2
    conv_rhs => rw [hv_dec]
    rw [@norm_add_sq_real, @norm_add_sq_real, horth1, horth2, norm_smul, norm_smul, hz, hpN]
    have hgn : ‖(gOrth (proj1 v) : E)‖ = ‖(proj1 v : E)‖ := by
      change ‖gOrth (proj1 v)‖ = ‖proj1 v‖; exact gOrth.norm_map _
    rw [hgn]
  have hST : S.comp T = LinearMap.id := LinearMap.ext fun v ↦ by
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    change ⟪⟪v, pN⟫ • (z.val : E) + (gOrth (proj1 v) : E), (z.val : E)⟫ • pN +
        (gOrth.symm (proj2 (⟪v, pN⟫ • (z.val : E) + (gOrth (proj1 v) : E))) : E) = v
    have h1 : ⟪⟪v, pN⟫ • (z.val : E) + (gOrth (proj1 v) : E), (z.val : E)⟫ = ⟪v, pN⟫ := by
      have ho := hproj2_orth (gOrth (proj1 v))
      rw [real_inner_comm] at ho
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hz, one_pow, mul_one,
        ho, add_zero]
    have h2 : proj2 (⟪v, pN⟫ • (z.val : E) + (gOrth (proj1 v) : E)) = gOrth (proj1 v) :=
      Subtype.ext (by simp [proj2, h1])
    rw [h1, h2, gOrth.symm_apply_apply]; simp [proj1]
  have hTS : T.comp S = LinearMap.id := LinearMap.ext fun v ↦ by
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    change ⟪⟪v, (z.val : E)⟫ • pN + (gOrth.symm (proj2 v) : E), pN⟫ • (z.val : E) +
        (gOrth (proj1 (⟪v, (z.val : E)⟫ • pN + (gOrth.symm (proj2 v) : E))) : E) = v
    have h1 : ⟪⟪v, (z.val : E)⟫ • pN + (gOrth.symm (proj2 v) : E), pN⟫ = ⟪v, (z.val : E)⟫ := by
      have ho := hproj1_orth' (gOrth.symm (proj2 v))
      rw [real_inner_comm] at ho
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hpN, one_pow, mul_one,
        ho, add_zero]
    have h2 : proj1 (⟪v, (z.val : E)⟫ • pN + (gOrth.symm (proj2 v) : E)) = gOrth.symm (proj2 v) :=
      Subtype.ext (by simp [proj1, h1])
    rw [h1, h2, gOrth.apply_symm_apply]; simp [proj2]
  refine ⟨LinearIsometryEquiv.ofLinearIsometry ⟨T, hTnorm⟩ S hTS hST, ?_⟩
  change ⟪pN, pN⟫ • (z.val : E) + (gOrth (proj1 pN) : E) = z.val
  have hproj0 : proj1 pN = 0 := Subtype.ext (by simp [proj1, hpN])
  rw [real_inner_self_eq_norm_sq, hpN, one_pow, one_smul, hproj0, map_zero, Submodule.coe_zero,
    add_zero]

/-- Spherical polar duality commutes with orthogonal isometries. -/
theorem sphereDual_image_linearIsometry {n : ℕ}
    (U : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    (K : Set (SphereAmbient n)) :
    sphereDual ((SphereSpace.ofLinearIsometryEquiv U) '' K) =
      (SphereSpace.ofLinearIsometryEquiv U) '' sphereDual K := by
  let f : SphereAmbient n ≃ᵢ SphereAmbient n := SphereSpace.ofLinearIsometryEquiv U
  ext y; constructor
  · intro hy
    refine ⟨f.symm y, fun x hxK ↦ ?_, f.apply_symm_apply y⟩
    have hfx : f x ∈ f '' K := ⟨x, hxK, rfl⟩
    have h1 := hy (f x) hfx
    rw [SphereSpace.coe_val_ofLinearIsometryEquiv] at h1
    have h2 : (y.val : EuclideanSpace ℝ (Fin (n + 2))) =
        U ((f.symm y).val : EuclideanSpace ℝ (Fin (n + 2))) := by
      rw [← SphereSpace.coe_val_ofLinearIsometryEquiv U (f.symm y), f.apply_symm_apply]
    rw [h2, U.inner_map_map] at h1
    exact h1
  · rintro ⟨w, hw, rfl⟩ z ⟨x, hxK, rfl⟩
    rw [SphereSpace.coe_val_ofLinearIsometryEquiv, SphereSpace.coe_val_ofLinearIsometryEquiv,
      U.inner_map_map]
    exact hw x hxK

/-- Pushing forward a spherical boundary chart by an orthogonal linear isometry `U`. -/
theorem isSphereBoundaryChart_image_linearIsometry {n : ℕ}
    (U : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    {K : Set (SphereAmbient n)} {p : SphereAmbient n}
    {φ ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))}
    (hc : IsSphereBoundaryChart K p φ ν) :
    IsSphereBoundaryChart ((SphereSpace.ofLinearIsometryEquiv U) '' K)
      ((SphereSpace.ofLinearIsometryEquiv U) p) (U ∘ φ) (U ∘ ν) := by
  let f : SphereAmbient n ≃ᵢ SphereAmbient n := SphereSpace.ofLinearIsometryEquiv U
  rcases hc with ⟨r, hr, δ, hδ, V, hVopen, hpV, hφ0, hφd, hνd, hunit, hIso, huniq, hmem⟩
  refine ⟨r, hr, δ, hδ, f '' V, f.toHomeomorph.isOpenMap V hVopen, ⟨p, hpV, rfl⟩, ?_,
    U.toContinuousLinearEquiv.contDiff.contDiffOn.comp hφd (mapsTo_univ _ _),
    U.toContinuousLinearEquiv.contDiff.contDiffOn.comp hνd (mapsTo_univ _ _),
    fun y hy ↦ ?_, fun v w ↦ ?_, fun x hx ↦ ?_, fun y hy s hs x hx ↦ ?_⟩
  · simp [SphereSpace.coe_val_ofLinearIsometryEquiv, hφ0]
  · obtain ⟨h1, h2, h3, h4⟩ := hunit y hy
    refine ⟨by simp [h1], by simp [h2], by simp [U.inner_map_map, h3], fun v ↦ ?_⟩
    have hd : DifferentiableAt ℝ φ y :=
      (hφd.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
    have hcomp : fderiv ℝ (U ∘ φ) y = U.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ φ y) :=
      (U.toContinuousLinearEquiv.hasFDerivAt.comp y hd.hasFDerivAt).fderiv
    rw [hcomp, ContinuousLinearMap.comp_apply]
    change ⟪U ((fderiv ℝ φ y) v), U (ν y)⟫ = 0
    rw [U.inner_map_map]; exact h4 v
  · have hd : DifferentiableAt ℝ φ 0 :=
      (hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)).differentiableAt (by simp)
    have hcomp : fderiv ℝ (U ∘ φ) 0 = U.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ φ 0) :=
      (U.toContinuousLinearEquiv.hasFDerivAt.comp 0 hd.hasFDerivAt).fderiv
    rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change ⟪U (fderiv ℝ φ 0 v), U (fderiv ℝ φ 0 w)⟫ = ⟪v, w⟫
    rw [U.inner_map_map]; exact hIso v w
  · rcases hx with ⟨x₀, hx₀, rfl⟩
    obtain ⟨q, hq, hq_uniq⟩ := huniq x₀ hx₀
    refine ⟨q, ⟨hq.1, ?_⟩, ?_⟩
    · rw [SphereSpace.coe_val_ofLinearIsometryEquiv, hq.2]; simp [map_add, map_smul]
    · rintro q' ⟨hq'1, hq'2⟩
      apply hq_uniq q' ⟨hq'1, ?_⟩
      rw [SphereSpace.coe_val_ofLinearIsometryEquiv] at hq'2
      exact U.injective (by simpa [map_add, map_smul] using hq'2)
  · have hfx : ((f.symm x).val : EuclideanSpace ℝ (Fin (n + 2))) =
        Real.cos s • φ y + Real.sin s • ν y := by
      have h1 : U ((f.symm x).val : EuclideanSpace ℝ (Fin (n + 2))) =
          (x.val : EuclideanSpace ℝ (Fin (n + 2))) := by
        rw [← SphereSpace.coe_val_ofLinearIsometryEquiv U (f.symm x), f.apply_symm_apply]
      apply U.injective; rw [h1, hx]; simp [map_add, map_smul]
    obtain ⟨h1, h2⟩ := hmem y hy s hs (f.symm x) hfx
    refine ⟨⟨f.symm x, h1, f.apply_symm_apply x⟩, ?_⟩
    rw [← h2]; constructor
    · rintro ⟨w, hw, hw_eq⟩
      have hwx : w = f.symm x := by rw [← hw_eq]; exact (f.symm_apply_apply w).symm
      rwa [← hwx]
    · intro hxK; exact ⟨f.symm x, hxK, f.apply_symm_apply x⟩

private lemma fderiv_snd_clm_comp_s {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : V → E}
    (hφ : ContDiffAt ℝ 2 φ 0) (ℓ : E →L[ℝ] ℝ) (v w : V) :
    fderiv ℝ (fderiv ℝ (ℓ ∘ φ)) 0 v w = ℓ (fderiv ℝ (fderiv ℝ φ) 0 v w) := by
  have h1 : fderiv ℝ (ℓ ∘ φ) =ᶠ[𝓝 (0 : V)] fun y ↦ ℓ.comp (fderiv ℝ φ y) :=
    (hφ.eventually (by simp)).mono fun y hy ↦
      (ℓ.hasFDerivAt.comp y (hy.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) 0 :=
    ((hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      (by simp)).hasFDerivAt.differentiableAt
  have hcomp := ((ContinuousLinearMap.compL ℝ V E ℝ ℓ).hasFDerivAt.comp 0 hd.hasFDerivAt).fderiv
  have hfun : (fun y ↦ ℓ.comp (fderiv ℝ φ y)) =
      (ContinuousLinearMap.compL ℝ V E ℝ ℓ) ∘ fderiv ℝ φ := rfl
  rw [h1.fderiv_eq, hfun, hcomp, ContinuousLinearMap.comp_apply]; rfl

private lemma fderiv_comp_snd_of_fderiv_zero_s {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ContDiffAt ℝ 2 g 0) (hψ : ContDiffAt ℝ 2 ψ 0)
    (hψ0 : ψ 0 = 0) (hg0 : fderiv ℝ g 0 = 0) (v w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (g ∘ ψ)) 0 v w =
      fderiv ℝ (fderiv ℝ g) 0 (fderiv ℝ ψ 0 v) (fderiv ℝ ψ 0 w) := by
  have hψ_cont : ContinuousAt ψ 0 := hψ.continuousAt
  have h1 : fderiv ℝ (g ∘ ψ) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))]
      fun y ↦ (fderiv ℝ g (ψ y)).comp (fderiv ℝ ψ y) := by
    have hg_ev : ∀ᶠ z in 𝓝 (ψ 0), DifferentiableAt ℝ g z := by
      rw [hψ0]; exact (hg.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by simp)
    have hψ_ev : ∀ᶠ y in 𝓝 0, DifferentiableAt ℝ ψ y :=
      (hψ.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
    filter_upwards [hψ_cont.eventually hg_ev, hψ_ev] with y hgy hψy
    exact (hgy.hasFDerivAt.comp y hψy.hasFDerivAt).fderiv
  have hg' : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) 0) (ψ 0) := by
    rw [hψ0]
    exact ((hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      (by simp)).hasFDerivAt
  have hψ' : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) 0) 0 :=
    ((hψ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      (by simp)).hasFDerivAt
  have hψd : HasFDerivAt ψ (fderiv ℝ ψ 0) 0 := (hψ.differentiableAt (by simp)).hasFDerivAt
  have hg'_comp : HasFDerivAt (fun y ↦ fderiv ℝ g (ψ y))
      ((fderiv ℝ (fderiv ℝ g) 0).comp (fderiv ℝ ψ 0)) 0 := hg'.comp 0 hψd
  have hcomp := hg'_comp.clm_comp hψ'
  have hEq : fderiv ℝ (fderiv ℝ (g ∘ ψ)) 0 =
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ
          (fderiv ℝ g (ψ 0))).comp (fderiv ℝ (fderiv ℝ ψ) 0) +
        ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ).flip
          (fderiv ℝ ψ 0)).comp ((fderiv ℝ (fderiv ℝ g) 0).comp (fderiv ℝ ψ 0)) := by
    rw [h1.fderiv_eq, hcomp.fderiv]
  have hv := congrArg
    (fun F : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ F v w) hEq
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, hψ0, hg0, zero_apply, zero_add] at hv
  exact hv

private lemma sphereBoundaryChart_transition {n : ℕ} {K : Set (SphereAmbient n)}
    {p : SphereAmbient n} {φ₀ ν₀ φ ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))}
    (hc₀ : IsSphereBoundaryChart K p φ₀ ν₀) (hc : IsSphereBoundaryChart K p φ ν) :
    ν₀ 0 = ν 0 ∧ ∃ ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiffAt ℝ ⊤ ψ 0 ∧ ψ 0 = 0 ∧ φ₀ =ᶠ[𝓝 0] φ ∘ ψ ∧
      fderiv ℝ φ₀ 0 = (fderiv ℝ φ 0).comp (fderiv ℝ ψ 0) ∧
      ∀ v w, ⟪fderiv ℝ ψ 0 v, fderiv ℝ ψ 0 w⟫ = ⟪v, w⟫ := by
  let V := EuclideanSpace ℝ (Fin n)
  let E := EuclideanSpace ℝ (Fin (n + 2))
  rcases hc₀ with ⟨r₀, hr₀, δ₀, hδ₀, _, _, _, hφ₀0, hφ₀d, hν₀d, hprop₀, hIso₀, _, hmem₀⟩
  rcases hc with ⟨r, hr, δ, hδ, _, _, _, hφ0, hφd, hνd, hprop, hIso, _, hmem⟩
  let Dom := (V × ℝ) × ℝ
  let Φ : Dom → E := fun q ↦ q.2 • (Real.cos q.1.2 • φ q.1.1 + Real.sin q.1.2 • ν q.1.1)
  let a₀ : Dom := ((0, 0), 1)
  have hφ_cd : ContDiffAt ℝ ⊤ φ 0 := hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)
  have hν_cd : ContDiffAt ℝ ⊤ ν 0 := hνd.contDiffAt (Metric.ball_mem_nhds 0 hr)
  have hΦ_cd : ContDiffAt ℝ ⊤ Φ a₀ := by
    have hc1 : ContDiffAt ℝ ⊤ (fun q : Dom ↦ q.2) a₀ := contDiffAt_snd
    have hc2 : ContDiffAt ℝ ⊤ (fun q : Dom ↦ Real.cos q.1.2) a₀ :=
      Real.contDiff_cos.contDiffAt.comp a₀ (contDiffAt_snd.comp a₀ contDiffAt_fst)
    have hc3 : ContDiffAt ℝ ⊤ (fun q : Dom ↦ φ q.1.1) a₀ :=
      hφ_cd.comp a₀ (contDiffAt_fst.comp a₀ contDiffAt_fst)
    have hc4 : ContDiffAt ℝ ⊤ (fun q : Dom ↦ Real.sin q.1.2) a₀ :=
      Real.contDiff_sin.contDiffAt.comp a₀ (contDiffAt_snd.comp a₀ contDiffAt_fst)
    have hc5 : ContDiffAt ℝ ⊤ (fun q : Dom ↦ ν q.1.1) a₀ :=
      hν_cd.comp a₀ (contDiffAt_fst.comp a₀ contDiffAt_fst)
    exact hc1.smul ((hc2.smul hc3).add (hc4.smul hc5))
  let π11 : Dom →L[ℝ] V :=
    (ContinuousLinearMap.fst ℝ V ℝ).comp (ContinuousLinearMap.fst ℝ (V × ℝ) ℝ)
  let π12 : Dom →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ V ℝ).comp (ContinuousLinearMap.fst ℝ (V × ℝ) ℝ)
  let π2 : Dom →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (V × ℝ) ℝ
  let DΦ_lin : Dom →L[ℝ] E :=
    (fderiv ℝ φ 0).comp π11 + π12.smulRight (ν 0) + π2.smulRight (φ 0)
  have hΦ_deriv : HasFDerivAt Φ DΦ_lin a₀ := by
    have hq2 : HasFDerivAt (fun q : Dom ↦ q.2) π2 a₀ := π2.hasFDerivAt
    have hq11 : HasFDerivAt (fun q : Dom ↦ q.1.1) π11 a₀ := π11.hasFDerivAt
    have hq12 : HasFDerivAt (fun q : Dom ↦ q.1.2) π12 a₀ := π12.hasFDerivAt
    have hcos : HasFDerivAt (fun q : Dom ↦ Real.cos q.1.2) (0 : Dom →L[ℝ] ℝ) a₀ := by
      have h := (Real.hasDerivAt_cos (0 : ℝ)).comp_hasFDerivAt a₀ hq12
      rw [Real.sin_zero, neg_zero, zero_smul] at h; exact h
    have hsin : HasFDerivAt (fun q : Dom ↦ Real.sin q.1.2) π12 a₀ := by
      have h := (Real.hasDerivAt_sin (0 : ℝ)).comp_hasFDerivAt a₀ hq12
      rw [Real.cos_zero, one_smul] at h; exact h
    have hφ_d : HasFDerivAt (fun q : Dom ↦ φ q.1.1) ((fderiv ℝ φ 0).comp π11) a₀ :=
      HasFDerivAt.comp (g := φ) (f := fun q : Dom ↦ q.1.1) a₀
        ((hφ_cd.differentiableAt (by simp)).hasFDerivAt) hq11
    have hν_d : HasFDerivAt (fun q : Dom ↦ ν q.1.1) ((fderiv ℝ ν 0).comp π11) a₀ :=
      HasFDerivAt.comp (g := ν) (f := fun q : Dom ↦ q.1.1) a₀
        ((hν_cd.differentiableAt (by simp)).hasFDerivAt) hq11
    have htot := hq2.smul ((hcos.smul hφ_d).add (hsin.smul hν_d))
    refine htot.congr_fderiv (ContinuousLinearMap.ext fun dq ↦ ?_)
    simp [DΦ_lin, π11, π12, π2, a₀, Real.cos_zero, Real.sin_zero]
  have hpr0 := hprop 0 (Metric.mem_ball_self hr)
  have hφ0_orth : ∀ v, ⟪φ 0, fderiv ℝ φ 0 v⟫ = 0 := fun v ↦ by
    have hconst : (fun y ↦ ‖φ y‖ ^ 2) =ᶠ[𝓝 (0 : V)] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) fun y hy ↦ by
        dsimp only; rw [(hprop y hy).1, one_pow]
    have h0 : fderiv ℝ (fun y ↦ ‖φ y‖ ^ 2) 0 = 0 := by rw [hconst.fderiv_eq]; simp
    have hns := (hφ_cd.differentiableAt (by simp)).hasFDerivAt.norm_sq.fderiv
    have hv := congrArg (fun F : V →L[ℝ] ℝ ↦ F v) (h0.symm.trans hns)
    simp only [zero_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat] at hv
    linarith
  have hDΦ_inj : Injective DΦ_lin := by
    intro q₁ q₂ hq
    have hsub : DΦ_lin (q₁ - q₂) = 0 := by rw [map_sub, hq, sub_self]
    set dq := q₁ - q₂
    have hdq_eq : fderiv ℝ φ 0 dq.1.1 + dq.1.2 • ν 0 + dq.2 • φ 0 = 0 := hsub
    have h1 : dq.2 = 0 := by
      have h := congrArg (inner ℝ (φ 0)) hdq_eq
      simp only [inner_add_right, inner_zero_right, real_inner_smul_right, hφ0_orth,
        hpr0.2.2.1, real_inner_self_eq_norm_sq, hpr0.1, one_pow, mul_zero, mul_one,
        zero_add] at h
      exact h
    have h2 : dq.1.2 = 0 := by
      have h := congrArg (fun w ↦ ⟪w, ν 0⟫) hdq_eq
      simp only [inner_add_left, inner_smul_left, inner_zero_left, hpr0.2.2.2, hpr0.2.1,
        real_inner_self_eq_norm_sq, one_pow, hpr0.2.2.1, starRingEnd_apply, star_trivial,
        mul_zero, mul_one, zero_add, add_zero] at h
      exact h
    have h3 : dq.1.1 = 0 := by
      rw [h1, h2, zero_smul, zero_smul, add_zero, add_zero] at hdq_eq
      have h0 : ⟪dq.1.1, dq.1.1⟫ = 0 := by rw [← hIso, hdq_eq, inner_zero_left]
      exact inner_self_eq_zero.mp h0
    exact sub_eq_zero.mp (Prod.ext (Prod.ext h3 h2) h1)
  have hdim_eq : Module.finrank ℝ Dom = Module.finrank ℝ E := by
    simp only [Dom, V, E, Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  let DΦ_equiv : Dom ≃L[ℝ] E :=
    (LinearEquiv.ofBijective DΦ_lin.toLinearMap
      ⟨hDΦ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp
        hDΦ_inj⟩).toContinuousLinearEquiv
  have hΦ_deriv' : HasFDerivAt Φ (DΦ_equiv : Dom →L[ℝ] E) a₀ := hΦ_deriv
  let Ψ : E → Dom := ContDiffAt.localInverse hΦ_cd hΦ_deriv' (by simp)
  have hΨ_cd : ContDiffAt ℝ ⊤ Ψ (Φ a₀) := ContDiffAt.to_localInverse hΦ_cd hΦ_deriv' (by simp)
  have hΦa0 : Φ a₀ = (p.val : E) := by simp [Φ, a₀, Real.cos_zero, Real.sin_zero, hφ0]
  have hΨ_left : ∀ᶠ q in 𝓝 a₀, Ψ (Φ q) = q :=
    (hΦ_cd.hasStrictFDerivAt hΦ_deriv' (by simp)).eventually_left_inverse
  have hΨ_p : Ψ (p.val : E) = a₀ := by rw [← hΦa0]; exact hΨ_left.self_of_nhds
  have hφ₀_cd : ContDiffAt ℝ ⊤ φ₀ 0 := hφ₀d.contDiffAt (Metric.ball_mem_nhds 0 hr₀)
  let ψ : V → V := fun y ↦ (Ψ (φ₀ y)).1.1
  let σ : V → ℝ := fun y ↦ (Ψ (φ₀ y)).1.2
  let τ : V → ℝ := fun y ↦ (Ψ (φ₀ y)).2
  have hΨ_cd_p : ContDiffAt ℝ ⊤ Ψ (φ₀ 0) := by rwa [hφ₀0, ← hΦa0]
  have hcomp_cd : ContDiffAt ℝ ⊤ (fun y ↦ Ψ (φ₀ y)) 0 := hΨ_cd_p.comp 0 hφ₀_cd
  have hψ_cd : ContDiffAt ℝ ⊤ ψ 0 := contDiffAt_fst.comp 0 (contDiffAt_fst.comp 0 hcomp_cd)
  have hσ_cont : ContinuousAt σ 0 :=
    (contDiffAt_snd.comp 0 (contDiffAt_fst.comp 0 hcomp_cd)).continuousAt
  have hτ_cont : ContinuousAt τ 0 := (contDiffAt_snd.comp 0 hcomp_cd).continuousAt
  have hψ0 : ψ 0 = 0 := by simp [ψ, hφ₀0, hΨ_p, a₀]
  have hσ0 : σ 0 = 0 := by simp [σ, hφ₀0, hΨ_p, a₀]
  have hτ0 : τ 0 = 1 := by simp [τ, hφ₀0, hΨ_p, a₀]
  have hright_m : ∀ᶠ m in 𝓝 (φ₀ 0), Φ (Ψ m) = m := by
    rw [hφ₀0, ← hΦa0]; exact (hΦ_cd.hasStrictFDerivAt hΦ_deriv' (by simp)).eventually_right_inverse
  have hright_y : ∀ᶠ y in 𝓝 (0 : V), Φ (Ψ (φ₀ y)) = φ₀ y :=
    hφ₀_cd.continuousAt.eventually hright_m
  have hball_y : ∀ᶠ y in 𝓝 (0 : V),
      y ∈ Metric.ball 0 r₀ ∧ ψ y ∈ Metric.ball 0 r ∧ σ y ∈ Ioo (-δ) δ ∧ 0 < τ y :=
    Filter.Eventually.and (Metric.ball_mem_nhds (0 : V) hr₀)
      ((hψ_cd.continuousAt.eventually (by rw [hψ0]; exact Metric.ball_mem_nhds 0 hr)).and
        ((hσ_cont.eventually (by rw [hσ0]; exact Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ)).and
          (hτ_cont.eventually (by rw [hτ0]; exact lt_mem_nhds zero_lt_one))))
  have hopen_y : ∀ᶠ y in 𝓝 (0 : V),
      ContinuousAt Ψ (φ₀ y) ∧ (∀ᶠ m' in 𝓝 (φ₀ y), Φ (Ψ m') = m') :=
    hφ₀_cd.continuousAt.eventually
      (((hΨ_cd_p.eventually (by simp)).mono fun m hm ↦ hm.continuousAt).and
        hright_m.eventually_nhds)
  have hnorm_cs : ∀ {u w : E}, ‖u‖ = 1 → ‖w‖ = 1 → ⟪u, w⟫ = 0 → ∀ s : ℝ,
      ‖Real.cos s • u + Real.sin s • w‖ = 1 := fun {u w} hu hw huw s ↦
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [one_pow, @norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, huw,
        mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul, hu, hw, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      exact Real.cos_sq_add_sin_sq s)
  have hτ_eq_one : ∀ {m : E}, ‖m‖ = 1 → Φ (Ψ m) = m → (Ψ m).1.1 ∈ Metric.ball 0 r →
      0 < (Ψ m).2 → (Ψ m).2 = 1 := fun {m} hm hΦm hy2 hpos ↦ by
    have hprm := hprop (Ψ m).1.1 hy2
    have hnc := hnorm_cs hprm.1 hprm.2.1 hprm.2.2.1 (Ψ m).1.2
    have h1 : ‖Φ (Ψ m)‖ = 1 := by rw [hΦm, hm]
    dsimp only [Φ] at h1
    rw [norm_smul, Real.norm_of_nonneg hpos.le, hnc, mul_one] at h1
    exact h1
  have hτ1 : ∀ᶠ y in 𝓝 (0 : V), τ y = 1 := by
    filter_upwards [hright_y, hball_y] with y hry ⟨hy1, hψ2, _, hτpos⟩
    exact hτ_eq_one (hprop₀ y hy1).1 hry hψ2 hτpos
  have hσ_zero : ∀ᶠ y in 𝓝 (0 : V), σ y = 0 := by
    filter_upwards [hright_y, hball_y, hτ1, hopen_y] with y hry ⟨hy1, hψ2, hσ2, _⟩ hτeq
      ⟨hΨc, hrm'⟩
    have hφ₀_eq : φ₀ y = Real.cos (σ y) • φ (ψ y) + Real.sin (σ y) • ν (ψ y) := by
      have h := hry.symm; dsimp only [Φ] at h
      rw [show (Ψ (φ₀ y)).2 = τ y from rfl, hτeq, one_smul] at h; exact h
    set xy : SphereAmbient n := ⟨⟨φ₀ y, mem_sphere_zero_iff_norm.mpr (hprop₀ y hy1).1⟩⟩
    have hxy_in : xy ∈ K :=
      ((hmem₀ y hy1 0 ⟨neg_lt_zero.mpr hδ₀, hδ₀⟩ xy (by simp [xy])).2).mpr le_rfl
    have hσ_le : σ y ≤ 0 := ((hmem (ψ y) hψ2 (σ y) hσ2 xy hφ₀_eq).2).mp hxy_in
    refine le_antisymm hσ_le ?_
    by_contra hlt; push Not at hlt
    let γ : ℝ → E := fun s ↦ Real.cos s • φ₀ y + Real.sin s • ν₀ y
    have hγ0 : γ 0 = φ₀ y := by simp [γ]
    have hγ_cont : ContinuousAt γ 0 := by
      have hc : Continuous γ := by fun_prop
      exact hc.continuousAt
    have hΨγ_cont : ContinuousAt (fun s ↦ Ψ (γ s)) 0 := by
      rw [← hγ0] at hΨc; exact hΨc.comp hγ_cont
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) (min δ₀ (Real.pi / 2)) :=
      Ioo_mem_nhdsGT (lt_min hδ₀ Real.pi_div_two_pos)
    have hrm0 : ∀ᶠ m in 𝓝 (γ 0), Φ (Ψ m) = m := by rw [hγ0]; exact hrm'
    have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), Φ (Ψ (γ s)) = γ s :=
      nhdsWithin_le_nhds (hγ_cont.eventually hrm0)
    have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        (Ψ (γ s)).1.1 ∈ Metric.ball 0 r ∧ (Ψ (γ s)).1.2 ∈ Ioo (-δ) 0 ∧ 0 < (Ψ (γ s)).2 := by
      have ha := hΨγ_cont.eventually (by
        have hopen : IsOpen {q : Dom | q.1.1 ∈ Metric.ball 0 r} :=
          isOpen_ball.preimage (continuous_fst.comp continuous_fst)
        exact hopen.mem_nhds (by dsimp only; rw [hγ0]; exact hψ2))
      have hb := hΨγ_cont.eventually (by
        have hopen : IsOpen {q : Dom | q.1.2 ∈ Ioo (-δ) 0} :=
          isOpen_Ioo.preimage (continuous_snd.comp continuous_fst)
        exact hopen.mem_nhds (by dsimp only; rw [hγ0]; exact ⟨hσ2.1, hlt⟩))
      have hc := hΨγ_cont.eventually (by
        have hopen : IsOpen {q : Dom | 0 < q.2} := isOpen_Ioi.preimage continuous_snd
        exact hopen.mem_nhds (by
          change 0 < (Ψ (γ 0)).2
          rw [hγ0, show (Ψ (φ₀ y)).2 = τ y from rfl, hτeq]; exact zero_lt_one))
      exact nhdsWithin_le_nhds (ha.and (hb.and hc))
    obtain ⟨s, hsIoo, hΦs, hy2s, hs2s, hτs_pos⟩ := (h1.and (h2.and h3)).exists
    have hpr0y := hprop₀ y hy1
    have hγs_norm : ‖γ s‖ = 1 := hnorm_cs hpr0y.1 hpr0y.2.1 hpr0y.2.2.1 s
    set xs : SphereAmbient n := ⟨⟨γ s, mem_sphere_zero_iff_norm.mpr hγs_norm⟩⟩
    have hout : xs ∉ K := by
      have hs_lt0 : s < δ₀ := lt_of_lt_of_le hsIoo.2 (min_le_left _ _)
      have := (hmem₀ y hy1 s ⟨by linarith [hsIoo.1], hs_lt0⟩ xs rfl).2
      rw [this]; linarith [hsIoo.1]
    have hτs_eq : (Ψ (γ s)).2 = 1 := hτ_eq_one hγs_norm hΦs hy2s hτs_pos
    have hxs_eq : (xs.val : E) =
        Real.cos (Ψ (γ s)).1.2 • φ (Ψ (γ s)).1.1 +
          Real.sin (Ψ (γ s)).1.2 • ν (Ψ (γ s)).1.1 := by
      have hΦs' : (Ψ (γ s)).2 •
          (Real.cos (Ψ (γ s)).1.2 • φ (Ψ (γ s)).1.1 +
            Real.sin (Ψ (γ s)).1.2 • ν (Ψ (γ s)).1.1) = γ s := hΦs
      rw [hτs_eq, one_smul] at hΦs'; exact hΦs'.symm
    have hin : xs ∈ K :=
      ((hmem (Ψ (γ s)).1.1 hy2s (Ψ (γ s)).1.2 ⟨hs2s.1, hs2s.2.trans hδ⟩ xs hxs_eq).2).mpr
        hs2s.2.le
    exact hout hin
  have hφ_comp : φ₀ =ᶠ[𝓝 (0 : V)] φ ∘ ψ := by
    filter_upwards [hright_y, hτ1, hσ_zero] with y hry hτeq hσeq
    have h := hry.symm; dsimp only [Φ] at h
    change φ₀ y = τ y • (Real.cos (σ y) • φ (ψ y) + Real.sin (σ y) • ν (ψ y)) at h
    simpa [hτeq, hσeq, Real.cos_zero, Real.sin_zero] using h
  have hfderiv_comp : fderiv ℝ φ₀ 0 = (fderiv ℝ φ 0).comp (fderiv ℝ ψ 0) := by
    rw [hφ_comp.fderiv_eq]
    have h1 : HasFDerivAt φ (fderiv ℝ φ 0) (ψ 0) := by
      rw [hψ0]; exact (hφ_cd.differentiableAt (by simp)).hasFDerivAt
    exact (h1.comp 0 (hψ_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hψ_iso : ∀ v w, ⟪fderiv ℝ ψ 0 v, fderiv ℝ ψ 0 w⟫ = ⟪v, w⟫ := fun v w ↦ by
    have hv : fderiv ℝ φ 0 (fderiv ℝ ψ 0 v) = fderiv ℝ φ₀ 0 v := by rw [hfderiv_comp]; rfl
    have hw : fderiv ℝ φ 0 (fderiv ℝ ψ 0 w) = fderiv ℝ φ₀ 0 w := by rw [hfderiv_comp]; rfl
    rw [← hIso (fderiv ℝ ψ 0 v) (fderiv ℝ ψ 0 w), hv, hw, hIso₀ v w]
  have hdim_V : Module.finrank ℝ V = Module.finrank ℝ V := rfl
  have hA_inj : Injective (fderiv ℝ ψ 0) := fun u v huv ↦ by
    have h0 : ⟪u - v, u - v⟫ = 0 := by
      rw [← hψ_iso (u - v) (u - v), map_sub, huv, sub_self, inner_zero_left]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  have hA_surj : Surjective (fderiv ℝ ψ 0) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_V).mp hA_inj
  have hν_eq : ν₀ 0 = ν 0 := by
    have hpr₀0 := hprop₀ 0 (Metric.mem_ball_self hr₀)
    have hφ_eq0 : φ₀ 0 = φ 0 := hφ₀0.trans hφ0.symm
    let b : Fin n → V := fun j ↦ EuclideanSpace.single j 1
    let vec : Fin (n + 2) → E :=
      Fin.cases (φ 0) (Fin.cases (ν 0) (fun j : Fin n ↦ fderiv ℝ φ 0 (b j)))
    have hvec0 : vec 0 = φ 0 := rfl
    have hvec1 : vec (Fin.succ (0 : Fin (n + 1))) = ν 0 := rfl
    have hvec_succ : ∀ j : Fin n, vec j.succ.succ = fderiv ℝ φ 0 (b j) := fun _ ↦ rfl
    have horth_basis : Orthonormal ℝ vec := by
      rw [orthonormal_iff_ite]
      intro i k
      refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun j ↦ ?_) i') i <;>
        refine Fin.cases ?_ (fun k' ↦ Fin.cases ?_ (fun l ↦ ?_) k') k <;>
        simp only [vec, Fin.cases_zero, Fin.cases_succ, ↓reduceIte]
      · rw [real_inner_self_eq_norm_sq, hpr0.1, one_pow]
      · rw [hpr0.2.2.1]; simp
      · rw [hφ0_orth]; simp [Fin.ext_iff]
      · rw [real_inner_comm, hpr0.2.2.1]; simp
      · rw [real_inner_self_eq_norm_sq, hpr0.2.1, one_pow]
      · rw [real_inner_comm, hpr0.2.2.2]; simp [Fin.ext_iff]
      · rw [real_inner_comm, hφ0_orth]; simp [Fin.ext_iff]
      · rw [hpr0.2.2.2]; simp [Fin.ext_iff]
      · rw [hIso]
        simp [b, EuclideanSpace.inner_single_right, PiLp.single_apply, Fin.ext_iff, eq_comm]
    let bas := basisOfLinearIndependentOfCardEqFinrank horth_basis.linearIndependent
      (by simp [E])
    let obE := bas.toOrthonormalBasis (by
      convert horth_basis
      exact coe_basisOfLinearIndependentOfCardEqFinrank _ _)
    let d : E := ν₀ 0 - ν 0
    have hd_all : ∀ i : Fin (n + 2), ⟪obE i, d⟫ = 0 := by
      intro i
      have hob : ∀ m, (obE m : E) = vec m := fun m ↦ by
        simp [obE, bas, coe_basisOfLinearIndependentOfCardEqFinrank]
      rw [hob]
      refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun j ↦ ?_) i') i
      · rw [hvec0]; dsimp only [d]
        rw [inner_sub_right, ← hφ_eq0, hpr₀0.2.2.1, hφ_eq0, hpr0.2.2.1, sub_self]
      · rw [hvec1]
        have h2 : ∀ j : Fin n, ⟪fderiv ℝ φ 0 (b j), ν₀ 0⟫ = 0 := fun j ↦ by
          obtain ⟨u, hu⟩ := hA_surj (b j)
          have hfu : fderiv ℝ φ 0 (b j) = fderiv ℝ φ₀ 0 u := by rw [← hu, hfderiv_comp]; rfl
          rw [hfu]; exact hpr₀0.2.2.2 u
        have hν₀_in_span : ν₀ 0 = ⟪ν₀ 0, ν 0⟫ • ν 0 := by
          have hexp := obE.sum_repr (ν₀ 0)
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hexp
          simp only [hob, obE.repr_apply_apply] at hexp
          rw [hvec0, hvec1] at hexp
          have h0 : ⟪φ 0, ν₀ 0⟫ = 0 := by rw [← hφ_eq0]; exact hpr₀0.2.2.1
          have hsum0 : ∑ j : Fin n, ⟪vec j.succ.succ, ν₀ 0⟫ • vec j.succ.succ = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by rw [hvec_succ j, h2 j, zero_smul]
          rw [h0, zero_smul, zero_add, hsum0, add_zero, real_inner_comm] at hexp
          exact hexp.symm
        have hc_sq : ⟪ν₀ 0, ν 0⟫ ^ 2 = 1 := by
          have hn := hpr₀0.2.1
          rw [hν₀_in_span, norm_smul, Real.norm_eq_abs, hpr0.2.1, mul_one] at hn
          nlinarith [sq_abs ⟪ν₀ 0, ν 0⟫]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hc_sq.trans (one_pow 2).symm) with hc1 | hc1
        · dsimp only [d]; rw [hν₀_in_span, hc1, one_smul, sub_self, inner_zero_right]
        · exfalso
          let s := min (δ₀ / 2) (min (δ / 2) (Real.pi / 4))
          have hs_pos : 0 < s := lt_min (half_pos hδ₀) (lt_min (half_pos hδ) (by positivity))
          have hnorm_s := hnorm_cs hpr₀0.1 hpr₀0.2.1 hpr₀0.2.2.1 s
          set xs : SphereAmbient n :=
            ⟨⟨Real.cos s • φ₀ 0 + Real.sin s • ν₀ 0, mem_sphere_zero_iff_norm.mpr hnorm_s⟩⟩
          have hout : xs ∉ K := by
            have hs_le0 : s ≤ δ₀ / 2 := min_le_left _ _
            have hs_lt0 : s < δ₀ := by linarith
            have := (hmem₀ 0 (Metric.mem_ball_self hr₀) s ⟨by linarith, hs_lt0⟩ xs rfl).2
            rw [this]; linarith
          have hxs2 : (xs.val : E) = Real.cos (-s) • φ 0 + Real.sin (-s) • ν 0 := by
            change Real.cos s • φ₀ 0 + Real.sin s • ν₀ 0 = _
            rw [hφ_eq0, hν₀_in_span, hc1, neg_one_smul, Real.cos_neg, Real.sin_neg, smul_neg,
              neg_smul]
          have hin : xs ∈ K := by
            have hs_le1 : s ≤ min (δ / 2) (Real.pi / 4) := min_le_right _ _
            have hs_le2 : min (δ / 2) (Real.pi / 4) ≤ δ / 2 := min_le_left _ _
            have hs_lt : s < δ := by linarith
            exact ((hmem 0 (Metric.mem_ball_self hr) (-s) ⟨by linarith, by linarith⟩ xs hxs2).2).mpr
              (by linarith)
          exact hout hin
      · rw [hvec_succ j]; dsimp only [d]; rw [inner_sub_right]
        obtain ⟨u, hu⟩ := hA_surj (b j)
        have hfu : fderiv ℝ φ 0 (b j) = fderiv ℝ φ₀ 0 u := by rw [← hu, hfderiv_comp]; rfl
        rw [hpr0.2.2.2 (b j), hfu, hpr₀0.2.2.2 u, sub_self]
    exact sub_eq_zero.mp (obE.repr.injective (by
      ext i; simp only [obE.repr_apply_apply, map_zero, PiLp.zero_apply]; exact hd_all i))
  exact ⟨hν_eq, ψ, hψ_cd, hψ0, hφ_comp, hfderiv_comp, hψ_iso⟩

/-- Chart-independence of the outward unit normal: for any `IsSphereBoundaryChart K p φ ν`,
`sphereUnitNormal K p = ν 0`. -/
theorem sphereUnitNormal_eq_of_isSphereBoundaryChart {n : ℕ} {K : Set (SphereAmbient n)}
    {p : SphereAmbient n} {φ ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))}
    (hc : IsSphereBoundaryChart K p φ ν) :
    sphereUnitNormal K p = ν 0 := by
  classical
  have hex : ∃ φ' ν', IsSphereBoundaryChart K p φ' ν' := ⟨φ, ν, hc⟩
  have hunit_eq : sphereUnitNormal K p = hex.choose_spec.choose 0 := by
    change (if h : ∃ φ' ν', IsSphereBoundaryChart K p φ' ν' then h.choose_spec.choose 0 else 0) = _
    exact dite_eq_left hex
  rw [hunit_eq]
  exact (sphereBoundaryChart_transition hex.choose_spec.choose_spec hc).1

/-- Chart-independence of spherical principal curvatures: for any `IsSphereBoundaryChart K p φ ν`,
the sorted eigenvalues of `TauCeti.shapeOperator φ 0 (-ν 0)` equal
`spherePrincipalCurvatures K p`. -/
theorem spherePrincipalCurvatures_eq_of_isSphereBoundaryChart {n : ℕ} {K : Set (SphereAmbient n)}
    {p : SphereAmbient n} {φ ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))}
    (hc : IsSphereBoundaryChart K p φ ν)
    (hSymm : (TauCeti.shapeOperator φ 0 (-ν 0)).IsSymmetric) :
    spherePrincipalCurvatures K p =
      hSymm.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) := by
  let V := EuclideanSpace ℝ (Fin n)
  let E := EuclideanSpace ℝ (Fin (n + 2))
  obtain ⟨φ₀, ν₀, hc₀, hSymm₀, hspec⟩ := spherePrincipalCurvatures_spec K p ⟨φ, ν, hc⟩
  rw [hspec]
  obtain ⟨hν_eq, ψ, hψ_cd, hψ0, hφ_comp, _, hψ_iso⟩ := sphereBoundaryChart_transition hc₀ hc
  rcases hc₀ with ⟨r₀, hr₀, _, _, _, _, _, _, hφ₀d, _, hprop₀, hIso₀, _, _⟩
  rcases hc with ⟨r, hr, _, _, _, _, _, _, hφd, _, hprop, hIso, _, _⟩
  have hpr0 := hprop 0 (Metric.mem_ball_self hr)
  have hφ₀2 : ContDiffAt ℝ 2 φ₀ 0 := (hφ₀d.contDiffAt (Metric.ball_mem_nhds 0 hr₀)).of_le (by simp)
  have hφ2 : ContDiffAt ℝ 2 φ 0 := (hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)).of_le (by simp)
  have hψ2 : ContDiffAt ℝ 2 ψ 0 := hψ_cd.of_le (by simp)
  let ℓ : E →L[ℝ] ℝ := innerSL ℝ (-ν 0)
  have hg2 : ContDiffAt ℝ 2 (ℓ ∘ φ) 0 := ℓ.contDiff.contDiffAt.comp 0 hφ2
  have hg0 : fderiv ℝ (ℓ ∘ φ) 0 = 0 := by
    have hd := (ℓ.hasFDerivAt.comp 0 (hφ2.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hd]; ext v
    simp only [ContinuousLinearMap.comp_apply, zero_apply, ℓ, innerSL_apply_apply,
      inner_neg_left]
    rw [real_inner_comm, hpr0.2.2.2 v, neg_zero]
  let A : V →L[ℝ] V := fderiv ℝ ψ 0
  have hA_inj : Injective A := fun u v huv ↦ by
    have h0 : ⟪u - v, u - v⟫ = 0 := by
      rw [← hψ_iso (u - v) (u - v), map_sub (fderiv ℝ ψ 0), huv, sub_self, inner_zero_left]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  have hA_surj : Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hA_inj
  let e : V ≃ₗ[ℝ] V := LinearEquiv.ofBijective A.toLinearMap ⟨hA_inj, hA_surj⟩
  have hinj_φ₀ : Injective (fderiv ℝ φ₀ 0) := fun u v huv ↦ by
    have h0 : ⟪u - v, u - v⟫ = 0 := by
      rw [← hIso₀ (u - v) (u - v), map_sub, huv, sub_self, inner_zero_left]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  have hinj_φ : Injective (fderiv ℝ φ 0) := fun u v huv ↦ by
    have h0 : ⟪u - v, u - v⟫ = 0 := by
      rw [← hIso (u - v) (u - v), map_sub, huv, sub_self, inner_zero_left]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  have hW_conj : TauCeti.shapeOperator φ₀ 0 (-ν₀ 0) =
      e.symm.conj (TauCeti.shapeOperator φ 0 (-ν 0)) := by
    refine LinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
    have hν₀_orth : -ν₀ 0 ∈ (fderiv ℝ φ₀ 0).rangeᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨u, rfl⟩
      rw [inner_neg_right]
      exact neg_eq_zero.mpr ((hprop₀ 0 (Metric.mem_ball_self hr₀)).2.2.2 u)
    have hν_orth : -ν 0 ∈ (fderiv ℝ φ 0).rangeᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨u, rfl⟩
      rw [inner_neg_right]
      exact neg_eq_zero.mpr (hpr0.2.2.2 u)
    have hinner1 : ⟪TauCeti.shapeOperator φ₀ 0 (-ν₀ 0) v, w⟫ =
        fderiv ℝ (fderiv ℝ (ℓ ∘ φ₀)) 0 v w := by
      rw [← hIso₀, TauCeti.inner_fderiv_shapeOperator_apply hinj_φ₀,
        TauCeti.inner_secondFundamentalForm_apply_of_mem_orthogonal hν₀_orth, hν_eq]
      exact (fderiv_snd_clm_comp_s hφ₀2 ℓ v w).symm
    have hcomp_ev : (ℓ ∘ φ₀) =ᶠ[𝓝 (0 : V)] (ℓ ∘ φ) ∘ ψ :=
      hφ_comp.mono fun y hy ↦ by simp only [comp_apply, hy]
    have hcomp_d2 : fderiv ℝ (fderiv ℝ (ℓ ∘ φ₀)) 0 v w =
        fderiv ℝ (fderiv ℝ ((ℓ ∘ φ) ∘ ψ)) 0 v w := by
      have h1 : fderiv ℝ (ℓ ∘ φ₀) =ᶠ[𝓝 (0 : V)] fderiv ℝ ((ℓ ∘ φ) ∘ ψ) :=
        hcomp_ev.eventuallyEq_nhds.mono fun y hy ↦ hy.fderiv_eq
      rw [h1.fderiv_eq]
    have hinner2 : ⟪TauCeti.shapeOperator φ₀ 0 (-ν₀ 0) v, w⟫ =
        ⟪TauCeti.shapeOperator φ 0 (-ν 0) (A v), A w⟫ := by
      rw [hinner1, hcomp_d2, fderiv_comp_snd_of_fderiv_zero_s hg2 hψ2 hψ0 hg0 v w,
        fderiv_snd_clm_comp_s hφ2 ℓ (A v) (A w)]
      simp only [ℓ, innerSL_apply_apply]
      rw [← TauCeti.inner_secondFundamentalForm_apply_of_mem_orthogonal hν_orth,
        ← TauCeti.inner_fderiv_shapeOperator_apply hinj_φ, hIso]
    have hinner3 : ⟪e.symm.conj (TauCeti.shapeOperator φ 0 (-ν 0)) v, w⟫ =
        ⟪TauCeti.shapeOperator φ 0 (-ν 0) (A v), A w⟫ := by
      have he : ∀ u, e u = fderiv ℝ ψ 0 u := fun _ ↦ rfl
      change ⟪e.symm (TauCeti.shapeOperator φ 0 (-ν 0) (e v)), w⟫ = _
      rw [← hψ_iso (e.symm (TauCeti.shapeOperator φ 0 (-ν 0) (e v))) w,
        ← he (e.symm (TauCeti.shapeOperator φ 0 (-ν 0) (e v))), ← he w, e.apply_symm_apply]
      rfl
    exact hinner2.trans hinner3.symm
  rw [LinearMap.IsSymmetric.eigenvalues_eq_eigenvalues_iff, hW_conj, LinearEquiv.charpoly_conj]

/-- Principal curvatures are invariant under orthogonal linear isometries. -/
theorem spherePrincipalCurvatures_image_linearIsometry {n : ℕ}
    (U : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    {K : Set (SphereAmbient n)} {p : SphereAmbient n}
    (hc : ∃ φ ν, IsSphereBoundaryChart K p φ ν) :
    spherePrincipalCurvatures ((SphereSpace.ofLinearIsometryEquiv U) '' K)
      ((SphereSpace.ofLinearIsometryEquiv U) p) = spherePrincipalCurvatures K p := by
  obtain ⟨φ₁, ν₁, hc₁, hSymm₁, hspec₁⟩ := spherePrincipalCurvatures_spec K p hc
  have hc₂ := isSphereBoundaryChart_image_linearIsometry U hc₁
  rcases hc₁ with ⟨r, hr, _, _, _, _, _, _, hφ₁d, _, hprop₁, hIso₁, _⟩
  have hcd : ContDiffAt ℝ 2 φ₁ 0 :=
    (hφ₁d.contDiffAt (Metric.ball_mem_nhds 0 hr)).of_le (by simp)
  have h1 : fderiv ℝ (U ∘ φ₁) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))]
      fun y ↦ U.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ φ₁ y) := by
    filter_upwards [Metric.ball_mem_nhds 0 hr] with y hy
    have hdy : DifferentiableAt ℝ φ₁ y :=
      (hφ₁d.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
    exact (U.toContinuousLinearEquiv.hasFDerivAt.comp y hdy.hasFDerivAt).fderiv
  have hinj₁ : Injective (fderiv ℝ φ₁ 0) := fun u v huv ↦ by
    have h0 : ⟪u - v, u - v⟫ = 0 := by
      rw [← hIso₁ (u - v) (u - v), map_sub, huv, sub_self, inner_zero_left]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  have hfU0 : fderiv ℝ (U ∘ φ₁) 0 =
      U.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ φ₁ 0) :=
    h1.self_of_nhds
  have hinj₂ : Injective (fderiv ℝ (U ∘ φ₁) 0) := by
    rw [hfU0]; exact U.toContinuousLinearEquiv.injective.comp hinj₁
  have hν₁_orth : -ν₁ 0 ∈ (fderiv ℝ φ₁ 0).rangeᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨u, rfl⟩
    rw [inner_neg_right]
    exact neg_eq_zero.mpr ((hprop₁ 0 (Metric.mem_ball_self hr)).2.2.2 u)
  have hν₂_orth : -((U ∘ ν₁) 0) ∈ (fderiv ℝ (U ∘ φ₁) 0).rangeᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨u, rfl⟩
    rw [hfU0]
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_coe,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      Function.comp_apply, inner_neg_right, U.inner_map_map]
    exact neg_eq_zero.mpr ((hprop₁ 0 (Metric.mem_ball_self hr)).2.2.2 u)
  have heq : TauCeti.shapeOperator (U ∘ φ₁) 0 (-(U ∘ ν₁) 0) =
      TauCeti.shapeOperator φ₁ 0 (-ν₁ 0) := by
    refine ((TauCeti.eq_shapeOperator_iff hinj₂).2 fun v w ↦ ?_).symm
    have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ φ₁) 0 :=
      (hcd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by simp)
    have hcomp := ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin (n + 2))) (EuclideanSpace ℝ (Fin (n + 2)))
        U.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt.comp 0
        hd_fderiv.hasFDerivAt).fderiv
    have h2 : fderiv ℝ (fderiv ℝ (U ∘ φ₁)) 0 v w = U (fderiv ℝ (fderiv ℝ φ₁) 0 v w) := by
      rw [h1.fderiv_eq]
      change ((fderiv ℝ ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin (n + 2))) (EuclideanSpace ℝ (Fin (n + 2)))
        U.toContinuousLinearEquiv.toContinuousLinearMap) ∘ fderiv ℝ φ₁) 0) v) w = _
      rw [hcomp, ContinuousLinearMap.comp_apply]; rfl
    rw [hfU0, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      U.inner_map_map, TauCeti.inner_fderiv_shapeOperator_apply hinj₁,
      TauCeti.inner_secondFundamentalForm_apply_of_mem_orthogonal hν₁_orth,
      TauCeti.inner_secondFundamentalForm_apply_of_mem_orthogonal hν₂_orth,
      h2, Function.comp_apply, ← map_neg, U.inner_map_map]
  have hSymm₂ : (TauCeti.shapeOperator (U ∘ φ₁) 0 (-(U ∘ ν₁) 0)).IsSymmetric := by
    rw [heq]; exact hSymm₁
  rw [spherePrincipalCurvatures_eq_of_isSphereBoundaryChart hc₂ hSymm₂, hspec₁]
  generalize hT : TauCeti.shapeOperator φ₁ 0 (-ν₁ 0) = T at heq hSymm₁ hSymm₂ ⊢
  subst heq; rfl

/-- `IsSphereStrictConvex` is invariant under orthogonal linear isometries. -/
theorem isSphereStrictConvex_image_linearIsometry {n : ℕ}
    (U : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    {K : Set (SphereAmbient n)} (hK : IsSphereStrictConvex K) :
    IsSphereStrictConvex ((SphereSpace.ofLinearIsometryEquiv U) '' K) := by
  let f : SphereAmbient n ≃ᵢ SphereAmbient n := SphereSpace.ofLinearIsometryEquiv U
  have hfr : frontier (f '' K) = f '' frontier K :=
    (f.toHomeomorph.image_frontier K).symm
  refine ⟨⟨hK.1.1.image f.continuous, ?_, ?_⟩, ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hK.1.2.1
    refine ⟨f x₀, ?_⟩
    rw [show f '' K = f.toHomeomorph '' K from rfl, ← f.toHomeomorph.image_interior K]
    exact ⟨x₀, hx₀, rfl⟩
  · intro q hq; rw [hfr] at hq; rcases hq with ⟨p, hp, rfl⟩
    obtain ⟨φ, ν, hc⟩ := hK.1.2.2 p hp
    exact ⟨U ∘ φ, U ∘ ν, isSphereBoundaryChart_image_linearIsometry U hc⟩
  · intro q hq i; rw [hfr] at hq; rcases hq with ⟨p, hp, rfl⟩
    rw [spherePrincipalCurvatures_image_linearIsometry U (hK.1.2.2 p hp)]
    exact hK.2 p hp i

/-- `sphereVol`, `sphereArea`, and `sphereCurvIntegral` are invariant under orthogonal linear
isometries. -/
theorem sphereCurvIntegral_image_linearIsometry {n : ℕ}
    (U : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    {K : Set (SphereAmbient n)} (hK : IsSmoothSphereDomain K) :
    let f : SphereAmbient n ≃ᵢ SphereAmbient n := SphereSpace.ofLinearIsometryEquiv U
    sphereVol (f '' K) = sphereVol K ∧
      sphereArea (f '' K) = sphereArea K ∧
      ∀ k : ℕ, sphereCurvIntegral k (f '' K) = sphereCurvIntegral k K := by
  intro f
  have hfr : frontier (f '' K) = f '' frontier K :=
    (f.toHomeomorph.image_frontier K).symm
  have hmp : MeasurePreserving f μHE[n] μHE[n] :=
    ⟨f.continuous.measurable, by
      rw [f.isometry.map_euclideanHausdorffMeasure, f.range_eq_univ, Measure.restrict_univ]⟩
  refine ⟨?_, ?_, fun k ↦ ?_⟩
  · rw [sphereVol_def, sphereVol_def, f.isometry.euclideanHausdorffMeasure_image]
  · rw [sphereArea_def, sphereArea_def, hfr, f.isometry.euclideanHausdorffMeasure_image]
  · rw [sphereCurvIntegral_def, sphereCurvIntegral_def, hfr,
      ← hmp.setIntegral_preimage_emb f.isometry.isClosedEmbedding.measurableEmbedding,
      f.injective.preimage_image]
    refine setIntegral_congr_fun measurableSet_frontier fun p hp ↦ ?_
    rw [spherePrincipalCurvatures_image_linearIsometry U (hK.2.2 p hp)]

/-! ### 2. Connectedness of `frontier (sphereDual K)` -/

/-- For $n \ge 1$ and any compact domain $K \subset \mathbb{S}^{n+1}$ with nonempty interior
such that $K \subseteq \mathcal{H}(z)$ and $K^* \subseteq \mathcal{H}(-z)$, the boundary
$\partial(K^*)$ is connected. -/
theorem isConnected_frontier_sphereDual_of_hemisphere {n : ℕ} (hn : 1 ≤ n)
    {K : Set (SphereAmbient n)} (hK_cpt : IsCompact K) (hK_int : (interior K).Nonempty)
    {z : SphereAmbient n} (hK_hemi : K ⊆ sphereOpenHemisphere z)
    (hDual_hemi : sphereDual K ⊆ sphereOpenHemisphere (-z)) :
    IsConnected (frontier (sphereDual K)) := by
  obtain ⟨U, hU⟩ := exists_sphereLinearIsometryEquiv_northPole (-z)
  let f : SphereAmbient n ≃ᵢ SphereAmbient n := SphereSpace.ofLinearIsometryEquiv U.symm
  have hf_neg_z : f (-z) = SphereSpace.northPole := by
    apply SphereSpace.ext; apply Subtype.ext
    rw [SphereSpace.coe_val_ofLinearIsometryEquiv, ← hU, U.symm_apply_apply]
  have hf_z : f z = -SphereSpace.northPole := by
    apply SphereSpace.ext; apply Subtype.ext
    have h1 : ((f (-z)).val : EuclideanSpace ℝ (Fin (n + 2))) =
        -((f z).val : EuclideanSpace ℝ (Fin (n + 2))) := by
      simp [f, SphereSpace.coe_val_ofLinearIsometryEquiv, map_neg]
    rw [hf_neg_z, SphereSpace.coe_val_northPole] at h1
    rw [SphereSpace.coe_val_neg, SphereSpace.coe_val_northPole]
    exact neg_inj.mp (by simpa using h1.symm)
  let K₁ : Set (SphereAmbient n) := f '' K
  let L : Set (SphereAmbient n) := sphereDual K₁
  have hL_eq : L = f '' sphereDual K := sphereDual_image_linearIsometry U.symm K
  have hfr_L : frontier L = f '' frontier (sphereDual K) := by
    rw [hL_eq]; exact (f.toHomeomorph.image_frontier (sphereDual K)).symm
  suffices hconnL : IsConnected (frontier L) by
    rw [hfr_L] at hconnL
    have hpre : frontier (sphereDual K) = f.symm '' (f '' frontier (sphereDual K)) := by
      ext x; simp
    rw [hpre]
    exact hconnL.image f.symm f.symm.continuous.continuousOn
  have hL_hemi : ∀ y ∈ L,
      0 < ⟪(y.val : EuclideanSpace ℝ (Fin (n + 2))),
        ((SphereSpace.northPole : SphereAmbient n).val : EuclideanSpace ℝ (Fin (n + 2)))⟫ := by
    intro y hy; rw [hL_eq] at hy; rcases hy with ⟨w, hw, rfl⟩
    have h1 := hDual_hemi hw
    rw [sphereOpenHemisphere_def, mem_ofPred_eq] at h1
    rw [SphereSpace.coe_val_ofLinearIsometryEquiv, ← hf_neg_z,
      SphereSpace.coe_val_ofLinearIsometryEquiv, U.symm.inner_map_map]
    exact h1
  have hK₁_cpt : IsCompact K₁ := hK_cpt.image f.continuous
  have hK₁_ne : K₁.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hK_int
    exact ⟨f x₀, x₀, interior_subset hx₀, rfl⟩
  have hK₁_neg : ∀ x ∈ K₁,
      (x.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) < 0 := by
    rintro _ ⟨x, hx, rfl⟩
    have h1 := hK_hemi hx
    rw [sphereOpenHemisphere_def, mem_ofPred_eq] at h1
    have h2 : ⟪(x.val : EuclideanSpace ℝ (Fin (n + 2))),
        (z.val : EuclideanSpace ℝ (Fin (n + 2)))⟫ =
        ⟪((f x).val : EuclideanSpace ℝ (Fin (n + 2))),
          ((f z).val : EuclideanSpace ℝ (Fin (n + 2)))⟫ := by
      simp only [f, SphereSpace.coe_val_ofLinearIsometryEquiv, U.symm.inner_map_map]
    rw [h2, hf_z] at h1
    have h3 : ((-SphereSpace.northPole : SphereAmbient n).val :
        EuclideanSpace ℝ (Fin (n + 2))) = -EuclideanSpace.single (Fin.last (n + 1)) 1 := by
      simp [SphereSpace.coe_val_northPole]
    rw [h3, inner_neg_right, EuclideanSpace.inner_single_right] at h1
    simp at h1; linarith
  obtain ⟨xmax, hxmax_mem, hxmax_max⟩ := hK₁_cpt.exists_isMaxOn hK₁_ne
    ((PiLp.continuous_apply 2 _ (Fin.last (n + 1))).comp
      (continuous_sphereSpace_val (n + 1) 1)).continuousOn
  set m : ℝ := (xmax.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1))
  have hm_neg : m < 0 := hK₁_neg xmax hxmax_mem
  have hL_int : (SphereSpace.northPole : SphereAmbient n) ∈ interior L := by
    let V : Set (SphereAmbient n) :=
      {y | 0 < (y.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) ∧
        ‖sphereGnomonicNorth y‖ < -m}
    have hcont_last : Continuous (fun y : SphereAmbient n ↦
        (y.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1))) :=
      (PiLp.continuous_apply 2 _ (Fin.last (n + 1))).comp (continuous_sphereSpace_val (n + 1) 1)
    have hV_open : IsOpen V := by
      refine isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_
      have h1 : ∀ᶠ z in 𝓝 y,
          0 < (z.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) :=
        hcont_last.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hy.1)
      have hgn_cont : ContinuousAt (sphereGnomonicNorth (n := n + 1) (c := 1)) y := by
        rw [show (sphereGnomonicNorth (n := n + 1) (c := 1)) = fun z ↦
            ((z.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)))⁻¹ • projFirstS z.val from
          funext fun z ↦ sphereGnomonicNorth_def z]
        exact (hcont_last.continuousAt.inv₀ hy.1.ne').smul
          ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i : Fin (n + 1) ↦
            (PiLp.continuous_apply 2 _ i.castSucc).comp
              (continuous_sphereSpace_val (n + 1) 1))).continuousAt
      have h2 : ∀ᶠ z in 𝓝 y, ‖sphereGnomonicNorth z‖ < -m :=
        (continuous_norm.continuousAt.comp hgn_cont).preimage_mem_nhds (isOpen_Iio.mem_nhds hy.2)
      filter_upwards [h1, h2] with z hz1 hz2
      exact ⟨hz1, hz2⟩
    have hV_sub : V ⊆ L := by
      intro y hy x hxK₁
      have hy_pos : 0 < ⟪(y.val : EuclideanSpace ℝ (Fin (n + 2))),
          ((SphereSpace.northPole : SphereAmbient n).val :
            EuclideanSpace ℝ (Fin (n + 2)))⟫ := by
        rw [SphereSpace.coe_val_northPole, EuclideanSpace.inner_single_right]; simp [hy.1]
      have hy_eq := sphereGnomonicNorthInv_gnomonic hy_pos
      rw [← hy_eq, coe_sphereGnomonicNorthInv, inner_smul_right, inner_add_right]
      have h1 : ⟪(x.val : EuclideanSpace ℝ (Fin (n + 2))),
          sphereEquatorialLift (sphereGnomonicNorth y)⟫ =
          ⟪projFirstS x.val, sphereGnomonicNorth y⟫ := by
        rw [inner_lastS (x.val : EuclideanSpace ℝ (Fin (n + 2)))
          (sphereEquatorialLift (sphereGnomonicNorth y)), projFirstS_lift]
        simp [sphereEquatorialLift_def, Fin.snoc_last]
      have h2 : ⟪(x.val : EuclideanSpace ℝ (Fin (n + 2))),
          EuclideanSpace.single (Fin.last (n + 1)) (1 : ℝ)⟫ =
          (x.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) := by
        rw [EuclideanSpace.inner_single_right]; simp
      rw [h1, h2]
      refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Real.sqrt_nonneg _)) ?_
      have hpx_le : ‖projFirstS (x.val : EuclideanSpace ℝ (Fin (n + 2)))‖ ≤ 1 := by
        have hpyth := inner_lastS (x.val : EuclideanSpace ℝ (Fin (n + 2)))
          (x.val : EuclideanSpace ℝ (Fin (n + 2)))
        rw [real_inner_self_eq_norm_sq, x.norm_val, one_pow, real_inner_self_eq_norm_sq] at hpyth
        nlinarith [sq_nonneg ((x.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1))),
          norm_nonneg (projFirstS (x.val : EuclideanSpace ℝ (Fin (n + 2))))]
      have hcs : ⟪projFirstS x.val, sphereGnomonicNorth y⟫ ≤ -m := by
        calc ⟪projFirstS x.val, sphereGnomonicNorth y⟫
            ≤ ‖projFirstS (x.val : EuclideanSpace ℝ (Fin (n + 2)))‖ *
                ‖sphereGnomonicNorth y‖ := real_inner_le_norm _ _
          _ ≤ 1 * (-m) := mul_le_mul hpx_le hy.2.le (norm_nonneg _) zero_le_one
          _ = -m := one_mul _
      have hxm : (x.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) ≤ m := hxmax_max hxK₁
      linarith
    exact interior_maximal hV_sub hV_open ⟨by simp [SphereSpace.coe_val_northPole],
      by simp [sphereGnomonicNorth_northPole, hm_neg]⟩
  have hL_closed : IsClosed L := by
    have heq : L = ⋂ x ∈ K₁, {y : SphereAmbient n |
        ⟪(x.val : EuclideanSpace ℝ (Fin (n + 2))),
          (y.val : EuclideanSpace ℝ (Fin (n + 2)))⟫ ≤ 0} := by
      ext y; simp [L, mem_sphereDual_iff]
    rw [heq]
    refine isClosed_biInter fun x _ ↦ isClosed_le ?_ continuous_const
    exact continuous_const.inner (continuous_sphereSpace_val (n + 1) 1)
  have hL_conv : IsSphereConvex L := by
    rw [isSphereConvex_iff_convex_gnomonic hL_hemi]
    have hgn_eq : sphereGnomonic (SphereSpace.northPole : SphereAmbient n) '' L =
        {w : EuclideanSpace ℝ (Fin (n + 2)) |
          ⟪w, ((SphereSpace.northPole : SphereAmbient n).val :
            EuclideanSpace ℝ (Fin (n + 2)))⟫ = 1} ∩
        ⋂ x ∈ K₁, {w : EuclideanSpace ℝ (Fin (n + 2)) |
          ⟪(x.val : EuclideanSpace ℝ (Fin (n + 2))), w⟫ ≤ 0} := by
      ext w; simp only [mem_image, mem_inter_iff, mem_ofPred_eq, mem_iInter,
        sphereGnomonic_def, L, mem_sphereDual_iff]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hy_pos := hL_hemi y hy
        refine ⟨?_, fun x hx ↦ ?_⟩
        · rw [real_inner_smul_left, inv_mul_cancel₀ hy_pos.ne']
        · rw [real_inner_smul_right]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hy_pos.le) (hy x hx)
      · rintro ⟨hw1, hw_le⟩
        have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw1
        have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
        let y : SphereAmbient n := ⟨⟨‖w‖⁻¹ • w, by
          rw [mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne']⟩⟩
        have hy_pos : ⟪(y.val : EuclideanSpace ℝ (Fin (n + 2))),
            ((SphereSpace.northPole : SphereAmbient n).val :
              EuclideanSpace ℝ (Fin (n + 2)))⟫ = ‖w‖⁻¹ := by
          change ⟪‖w‖⁻¹ • w, _⟫ = ‖w‖⁻¹
          rw [real_inner_smul_left, hw1, mul_one]
        refine ⟨y, fun x hx ↦ ?_, ?_⟩
        · change ⟪(x.val : EuclideanSpace ℝ (Fin (n + 2))), ‖w‖⁻¹ • w⟫ ≤ 0
          rw [real_inner_smul_right]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hwn.le) (hw_le x hx)
        · rw [hy_pos, inv_inv]
          change ‖w‖ • (‖w‖⁻¹ • w) = w
          rw [smul_smul, mul_inv_cancel₀ hwn.ne', one_smul]
    rw [hgn_eq]
    refine Convex.inter ?_ (convex_iInter fun x ↦ convex_iInter fun _ ↦ ?_)
    · intro w₁ hw₁ w₂ hw₂ a b ha hb hab
      rw [mem_ofPred_eq] at hw₁ hw₂ ⊢
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hw₁, hw₂]; linarith
    · intro w₁ hw₁ w₂ hw₂ a b ha hb hab
      rw [mem_ofPred_eq] at hw₁ hw₂ ⊢
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      nlinarith
  have hL_body : IsSphereConvexBody L :=
    isSphereConvexBody_iff.mpr ⟨hL_closed.isCompact, hL_conv,
      ⟨SphereSpace.northPole, hL_int⟩, ⟨SphereSpace.northPole, hL_hemi⟩⟩
  obtain ⟨hΩ_cpt, hΩ_conv, h0Ω⟩ :=
    isCompact_convex_zero_mem_interior_sphereGnomonicNorth hL_body hL_int hL_hemi
  have hΩ_star := Convex.isStarBody_of_isCompact_convex hΩ_cpt hΩ_conv h0Ω
  obtain ⟨C, hC⟩ := Convex.lipschitzWith_radialBoundaryMap hΩ_cpt hΩ_conv h0Ω
  have : Fact (Module.finrank ℝ (EuclideanAmbient n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hsph_conn : IsConnected (Metric.sphere (0 : EuclideanAmbient n) 1) :=
    TauCeti.isConnected_sphere_of_one_le (n := n) hn
  have hfrΩ_conn : IsConnected (frontier (sphereGnomonicNorth '' L)) := by
    rw [← Convex.range_radialBoundaryMap_of_isStarBody hΩ_star]
    have := isConnected_iff_connectedSpace.mp hsph_conn
    exact isConnected_range hC.continuous
  have hcont_inv : Continuous (sphereGnomonicNorthInv (n := n + 1) (c := 1)) := by
    refine ((SphereSpace.toSphereHomeomorph (n + 1) 1).symm.continuous.comp
      (Continuous.subtype_mk
        (p := fun v : EuclideanSpace ℝ (Fin (n + 2)) ↦ v ∈ Metric.sphere 0 1)
        ?_ fun u ↦ (sphereGnomonicNorthInv (c := 1) u).val.2)).congr fun u ↦ by
      apply SphereSpace.ext; apply Subtype.ext; simp [SphereSpace.toSphereHomeomorph_symm_apply]
    have h1 : Continuous fun u : EuclideanAmbient n ↦ (Real.sqrt (1 + ‖u‖ ^ 2))⁻¹ :=
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))).inv₀
        fun u ↦ (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + ‖u‖ ^ 2)).ne'
    have h2 : Continuous fun u : EuclideanAmbient n ↦
        sphereEquatorialLift u + EuclideanSpace.single (Fin.last (n + 1)) (1 : ℝ) := by
      refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)).add continuous_const
      refine Fin.lastCases ?_ ?_ i
      · simp only [sphereEquatorialLift_def, PiLp.toLp_apply, Fin.snoc_last]; exact continuous_const
      · intro j
        simp only [sphereEquatorialLift_def, PiLp.toLp_apply, Fin.snoc_castSucc]
        exact PiLp.continuous_apply 2 _ j
    exact (h1.smul h2).congr fun u ↦ (coe_sphereGnomonicNorthInv u).symm
  have hfrL_eq : frontier L =
      sphereGnomonicNorthInv (c := 1) '' frontier (sphereGnomonicNorth '' L) := by
    have hL_eq_inv : L = sphereGnomonicNorthInv (c := 1) '' (sphereGnomonicNorth '' L) := by
      ext y; constructor
      · intro hy; exact ⟨sphereGnomonicNorth y, ⟨y, hy, rfl⟩,
          sphereGnomonicNorthInv_gnomonic (hL_hemi y hy)⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; rwa [sphereGnomonicNorthInv_gnomonic (hL_hemi x hx)]
    have hcl_Ω : closure (sphereGnomonicNorth '' L) = sphereGnomonicNorth '' L :=
      hΩ_cpt.isClosed.closure_eq
    have hcl_L : closure L = L := hL_closed.closure_eq
    ext y; constructor
    · intro hy
      have hyL : y ∈ L := hcl_L ▸ hy.1
      refine ⟨sphereGnomonicNorth y, ⟨?_, ?_⟩, sphereGnomonicNorthInv_gnomonic (hL_hemi y hyL)⟩
      · rw [hcl_Ω]; exact ⟨y, hyL, rfl⟩
      · intro hy_int
        apply hy.2
        have hopen_inv : IsOpen (sphereGnomonicNorthInv (c := 1) ''
            interior (sphereGnomonicNorth '' L)) := by
          have heq_set : sphereGnomonicNorthInv (c := 1) ''
              interior (sphereGnomonicNorth '' L) =
              {z : SphereAmbient n | 0 < ⟪(z.val : EuclideanSpace ℝ (Fin (n + 2))),
                ((SphereSpace.northPole : SphereAmbient n).val :
                  EuclideanSpace ℝ (Fin (n + 2)))⟫} ∩
              sphereGnomonicNorth ⁻¹' interior (sphereGnomonicNorth '' L) := by
            ext z; constructor
            · rintro ⟨w, hw, rfl⟩
              refine ⟨?_, by simpa [sphereGnomonicNorth_inv] using hw⟩
              rw [mem_ofPred_eq, SphereSpace.coe_val_northPole, coe_sphereGnomonicNorthInv,
                real_inner_smul_left, inner_add_left, EuclideanSpace.inner_single_right,
                EuclideanSpace.inner_single_right]
              simp only [conj_trivial, one_mul, PiLp.single_eq_same, mul_one]
              rw [show (sphereEquatorialLift w).ofLp (Fin.last (n + 1)) = 0 by
                simp [sphereEquatorialLift_def], zero_add, mul_one]
              exact inv_pos.mpr
                (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)))
            · rintro ⟨hz_pos, hz_mem⟩
              exact ⟨sphereGnomonicNorth z, hz_mem, sphereGnomonicNorthInv_gnomonic hz_pos⟩
          rw [heq_set]
          refine isOpen_iff_mem_nhds.mpr fun z ⟨hz_pos, hz_mem⟩ ↦ ?_
          have hpos' : (z.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) ≠ 0 := by
            rw [mem_ofPred_eq, SphereSpace.coe_val_northPole,
              EuclideanSpace.inner_single_right] at hz_pos
            simp at hz_pos; exact hz_pos.ne'
          have hcont_l : Continuous (fun w : SphereAmbient n ↦
              (w.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1))) :=
            (PiLp.continuous_apply 2 _ (Fin.last (n + 1))).comp
              (continuous_sphereSpace_val (n + 1) 1)
          have hgn_ca : ContinuousAt (sphereGnomonicNorth (n := n + 1) (c := 1)) z := by
            rw [show (sphereGnomonicNorth (n := n + 1) (c := 1)) = fun w ↦
                ((w.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)))⁻¹ •
                  projFirstS w.val from funext fun w ↦ sphereGnomonicNorth_def w]
            exact (hcont_l.continuousAt.inv₀ hpos').smul
              ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i : Fin (n + 1) ↦
                (PiLp.continuous_apply 2 _ i.castSucc).comp
                  (continuous_sphereSpace_val (n + 1) 1))).continuousAt
          have h1 : ∀ᶠ w in 𝓝 z, 0 < ⟪(w.val : EuclideanSpace ℝ (Fin (n + 2))),
              ((SphereSpace.northPole : SphereAmbient n).val :
                EuclideanSpace ℝ (Fin (n + 2)))⟫ :=
            ((continuous_sphereSpace_val (n + 1) 1).inner
              continuous_const).continuousAt.preimage_mem_nhds
              (isOpen_Ioi.mem_nhds hz_pos)
          have h2 : ∀ᶠ w in 𝓝 z, sphereGnomonicNorth w ∈ interior (sphereGnomonicNorth '' L) :=
            hgn_ca.preimage_mem_nhds (isOpen_interior.mem_nhds hz_mem)
          filter_upwards [h1, h2] with w hw1 hw2
          exact ⟨hw1, hw2⟩
        have hsub_L : sphereGnomonicNorthInv (c := 1) ''
            interior (sphereGnomonicNorth '' L) ⊆ L := by
          rintro _ ⟨w, hw, rfl⟩
          have hw_mem : w ∈ sphereGnomonicNorth '' L := interior_subset hw
          rcases hw_mem with ⟨x, hxL, rfl⟩
          rwa [sphereGnomonicNorthInv_gnomonic (hL_hemi x hxL)]
        exact interior_maximal hsub_L hopen_inv
          ⟨sphereGnomonicNorth y, hy_int, sphereGnomonicNorthInv_gnomonic (hL_hemi y hyL)⟩
    · rintro ⟨w, hw, rfl⟩
      have hwΩ : w ∈ sphereGnomonicNorth '' L := hcl_Ω ▸ hw.1
      rcases hwΩ with ⟨y, hyL, rfl⟩
      rw [sphereGnomonicNorthInv_gnomonic (hL_hemi y hyL)]
      refine ⟨hcl_L.symm ▸ hyL, fun hy_int ↦ hw.2 ?_⟩
      have hopen_Ω : IsOpen (sphereGnomonicNorth '' interior L) := by
        have heq_set : sphereGnomonicNorth '' interior L =
            sphereGnomonicNorthInv (c := 1) ⁻¹' interior L := by
          ext u; constructor
          · rintro ⟨x, hx, rfl⟩
            rw [mem_preimage, sphereGnomonicNorthInv_gnomonic (hL_hemi x (interior_subset hx))]
            exact hx
          · intro hu; exact ⟨sphereGnomonicNorthInv u, hu, sphereGnomonicNorth_inv u⟩
        rw [heq_set]
        exact isOpen_interior.preimage hcont_inv
      have hsub_Ω : sphereGnomonicNorth '' interior L ⊆ sphereGnomonicNorth '' L :=
        image_mono interior_subset
      exact interior_maximal hsub_Ω hopen_Ω ⟨y, hy_int, rfl⟩
  rw [hfrL_eq]
  exact hfrΩ_conn.image _ hcont_inv.continuousOn

/-! ### 3. Projective Linear Lift of Gnomonic Contraction -/

/-- Projective linear transformation on $\mathbb{R}^{n+2}$ lifting the gnomonic affine map
$y \mapsto s y + (1 - s) y_0$:
$L_{s, y_0}(x', x_{n+1}) = (s x' + (1 - s) x_{n+1} y_0, x_{n+1})$. -/
def sphereGnomonicContractLin {n : ℕ} (s : ℝ) (y₀ : EuclideanAmbient n) :
    EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        sphereEquatorialLift (s • projFirstS v + ((1 - s) * v (Fin.last (n + 1))) • y₀) +
          v (Fin.last (n + 1)) • EuclideanSpace.single (Fin.last (n + 1)) 1
      map_add' := fun u v ↦ by
        ext i; refine Fin.lastCases ?_ ?_ i
        · simp [sphereEquatorialLift_def, Fin.snoc_last]
        · intro j
          simp [sphereEquatorialLift_def, projFirstS, Fin.snoc_castSucc, add_mul, mul_add]
          ring
      map_smul' := fun c v ↦ by
        ext i; refine Fin.lastCases ?_ ?_ i
        · simp [sphereEquatorialLift_def, Fin.snoc_last]
        · intro j
          simp [sphereEquatorialLift_def, projFirstS, Fin.snoc_castSucc, mul_add]; ring }

theorem sphereGnomonicContractLin_apply {n : ℕ} (s : ℝ) (y₀ : EuclideanAmbient n)
    (v : EuclideanSpace ℝ (Fin (n + 2))) :
    sphereGnomonicContractLin s y₀ v =
      sphereEquatorialLift (s • projFirstS v + ((1 - s) * v (Fin.last (n + 1))) • y₀) +
        v (Fin.last (n + 1)) • EuclideanSpace.single (Fin.last (n + 1)) 1 := rfl

@[simp] theorem projFirstS_sphereGnomonicContractLin {n : ℕ} (s : ℝ) (y₀ : EuclideanAmbient n)
    (v : EuclideanSpace ℝ (Fin (n + 2))) :
    projFirstS (sphereGnomonicContractLin s y₀ v) =
      s • projFirstS v + ((1 - s) * v (Fin.last (n + 1))) • y₀ := by
  ext i
  simp [sphereGnomonicContractLin_apply, sphereEquatorialLift_def, Fin.snoc_castSucc]

@[simp] theorem sphereGnomonicContractLin_last {n : ℕ} (s : ℝ) (y₀ : EuclideanAmbient n)
    (v : EuclideanSpace ℝ (Fin (n + 2))) :
    (sphereGnomonicContractLin s y₀ v) (Fin.last (n + 1)) = v (Fin.last (n + 1)) := by
  simp [sphereGnomonicContractLin_apply, sphereEquatorialLift_def, Fin.snoc_last]

/-- Left and right inverse of `sphereGnomonicContractLin s y₀` for `s ≠ 0`. -/
theorem sphereGnomonicContractLin_inv {n : ℕ} {s : ℝ} (hs : s ≠ 0) (y₀ : EuclideanAmbient n)
    (v : EuclideanSpace ℝ (Fin (n + 2))) :
    sphereGnomonicContractLin s⁻¹ y₀ (sphereGnomonicContractLin s y₀ v) = v := by
  ext i; refine Fin.lastCases ?_ ?_ i
  · simp [sphereGnomonicContractLin_apply, sphereEquatorialLift_def, Fin.snoc_last]
  · intro j
    simp only [sphereGnomonicContractLin_apply, sphereEquatorialLift_def, projFirstS_apply,
      Fin.snoc_castSucc, Fin.snoc_last, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, Fin.castSucc_ne_last, ↓reduceIte, mul_zero, add_zero]
    field_simp [hs]; ring

/-- Transpose of `sphereGnomonicContractLin s y₀`:
$L_{s, y_0}^\top(w', w_{n+1}) = (s w', (1 - s)\langle y_0, w'\rangle + w_{n+1})$. -/
def sphereGnomonicContractLinAdj {n : ℕ} (s : ℝ) (y₀ : EuclideanAmbient n) :
    EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦
        sphereEquatorialLift (s • projFirstS w) +
          ((1 - s) * ⟪y₀, projFirstS w⟫ + w (Fin.last (n + 1))) •
            EuclideanSpace.single (Fin.last (n + 1)) 1
      map_add' := fun u v ↦ by
        have hp : projFirstS (u + v) = projFirstS u + projFirstS v := by ext i; rfl
        ext i; refine Fin.lastCases ?_ ?_ i
        · simp [sphereEquatorialLift_def, hp, inner_add_right, Fin.snoc_last]; ring
        · intro j; simp [sphereEquatorialLift_def, hp, Fin.snoc_castSucc]
      map_smul' := fun c w ↦ by
        have hp : projFirstS (c • w) = c • projFirstS w := by ext i; rfl
        ext i; refine Fin.lastCases ?_ ?_ i
        · simp [sphereEquatorialLift_def, hp, real_inner_smul_right, Fin.snoc_last]; ring
        · intro j; simp [sphereEquatorialLift_def, hp, Fin.snoc_castSucc]; ring }

theorem sphereGnomonicContractLinAdj_apply {n : ℕ} (s : ℝ) (y₀ : EuclideanAmbient n)
    (w : EuclideanSpace ℝ (Fin (n + 2))) :
    sphereGnomonicContractLinAdj s y₀ w =
      sphereEquatorialLift (s • projFirstS w) +
        ((1 - s) * ⟪y₀, projFirstS w⟫ + w (Fin.last (n + 1))) •
          EuclideanSpace.single (Fin.last (n + 1)) 1 := rfl

@[simp] theorem projFirstS_sphereGnomonicContractLinAdj {n : ℕ} (s : ℝ) (y₀ : EuclideanAmbient n)
    (w : EuclideanSpace ℝ (Fin (n + 2))) :
    projFirstS (sphereGnomonicContractLinAdj s y₀ w) = s • projFirstS w := by
  ext i
  simp [sphereGnomonicContractLinAdj_apply, sphereEquatorialLift_def, Fin.snoc_castSucc]

@[simp] theorem sphereGnomonicContractLinAdj_last {n : ℕ} (s : ℝ) (y₀ : EuclideanAmbient n)
    (w : EuclideanSpace ℝ (Fin (n + 2))) :
    (sphereGnomonicContractLinAdj s y₀ w) (Fin.last (n + 1)) =
      (1 - s) * ⟪y₀, projFirstS w⟫ + w (Fin.last (n + 1)) := by
  simp [sphereGnomonicContractLinAdj_apply, sphereEquatorialLift_def, Fin.snoc_last]

theorem inner_sphereGnomonicContractLin {n : ℕ} (s : ℝ) (y₀ : EuclideanAmbient n)
    (v w : EuclideanSpace ℝ (Fin (n + 2))) :
    ⟪sphereGnomonicContractLin s y₀ v, w⟫ = ⟪v, sphereGnomonicContractLinAdj s y₀ w⟫ := by
  rw [inner_lastS, inner_lastS]
  simp only [projFirstS_sphereGnomonicContractLin, sphereGnomonicContractLin_last,
    projFirstS_sphereGnomonicContractLinAdj, sphereGnomonicContractLinAdj_last]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Inverse transpose `(L_{s, y₀}ᵀ)⁻¹` for `s ≠ 0`. -/
def sphereGnomonicContractLinAdjInv {n : ℕ} (s : ℝ) (y₀ : EuclideanAmbient n) :
    EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦
        sphereEquatorialLift (s⁻¹ • projFirstS w) +
          (w (Fin.last (n + 1)) - ((1 - s) / s) * ⟪y₀, projFirstS w⟫) •
            EuclideanSpace.single (Fin.last (n + 1)) 1
      map_add' := fun u v ↦ by
        have hp : projFirstS (u + v) = projFirstS u + projFirstS v := by ext i; rfl
        ext i; refine Fin.lastCases ?_ ?_ i
        · simp [sphereEquatorialLift_def, hp, inner_add_right, Fin.snoc_last]; ring
        · intro j; simp [sphereEquatorialLift_def, hp, Fin.snoc_castSucc]
      map_smul' := fun c w ↦ by
        have hp : projFirstS (c • w) = c • projFirstS w := by ext i; rfl
        ext i; refine Fin.lastCases ?_ ?_ i
        · simp [sphereEquatorialLift_def, hp, real_inner_smul_right, Fin.snoc_last]; ring
        · intro j; simp [sphereEquatorialLift_def, hp, Fin.snoc_castSucc]; ring }

theorem sphereGnomonicContractLinAdjInv_apply {n : ℕ} (s : ℝ) (y₀ : EuclideanAmbient n)
    (w : EuclideanSpace ℝ (Fin (n + 2))) :
    sphereGnomonicContractLinAdjInv s y₀ w =
      sphereEquatorialLift (s⁻¹ • projFirstS w) +
        (w (Fin.last (n + 1)) - ((1 - s) / s) * ⟪y₀, projFirstS w⟫) •
          EuclideanSpace.single (Fin.last (n + 1)) 1 := rfl

@[simp] theorem projFirstS_sphereGnomonicContractLinAdjInv {n : ℕ} (s : ℝ)
    (y₀ : EuclideanAmbient n) (w : EuclideanSpace ℝ (Fin (n + 2))) :
    projFirstS (sphereGnomonicContractLinAdjInv s y₀ w) = s⁻¹ • projFirstS w := by
  ext i
  simp [sphereGnomonicContractLinAdjInv_apply, sphereEquatorialLift_def, Fin.snoc_castSucc]

@[simp] theorem sphereGnomonicContractLinAdjInv_last {n : ℕ} (s : ℝ) (y₀ : EuclideanAmbient n)
    (w : EuclideanSpace ℝ (Fin (n + 2))) :
    (sphereGnomonicContractLinAdjInv s y₀ w) (Fin.last (n + 1)) =
      w (Fin.last (n + 1)) - ((1 - s) / s) * ⟪y₀, projFirstS w⟫ := by
  simp [sphereGnomonicContractLinAdjInv_apply, sphereEquatorialLift_def, Fin.snoc_last]

theorem sphereGnomonicContractLinAdj_apply_adjInv {n : ℕ} {s : ℝ} (hs : s ≠ 0)
    (y₀ : EuclideanAmbient n) (w : EuclideanSpace ℝ (Fin (n + 2))) :
    sphereGnomonicContractLinAdj s y₀ (sphereGnomonicContractLinAdjInv s y₀ w) = w := by
  ext i; refine Fin.lastCases ?_ ?_ i
  · simp only [sphereGnomonicContractLinAdj_last, projFirstS_sphereGnomonicContractLinAdjInv,
      sphereGnomonicContractLinAdjInv_last, real_inner_smul_right]
    field_simp [hs]; ring
  · intro j
    simp only [← projFirstS_apply, projFirstS_sphereGnomonicContractLinAdj,
      projFirstS_sphereGnomonicContractLinAdjInv]
    simp [hs]

theorem inner_sphereGnomonicContractLin_adjInv {n : ℕ} {s : ℝ} (hs : s ≠ 0)
    (y₀ : EuclideanAmbient n) (v w : EuclideanSpace ℝ (Fin (n + 2))) :
    ⟪sphereGnomonicContractLin s y₀ v, sphereGnomonicContractLinAdjInv s y₀ w⟫ = ⟪v, w⟫ := by
  rw [inner_sphereGnomonicContractLin, sphereGnomonicContractLinAdj_apply_adjInv hs]

end SpaceForm
