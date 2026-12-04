module

public import PaperLib.AlgebraicGeometry.HodgeStructure.CompactDual
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Covering.Basic

/-!
# Kato–Usui Fans, Nilpotent Orbit Spaces, Rank-One Torsors, and Degree-One Coverings

This module develops Kato–Usui fans of nilpotent cones, arithmetic compatibility and strong
compatibility, nilpotent orbit spaces `D_Ξ` and their arithmetic quotients `Γ \ D_Ξ`, the
rank-one `ℂ`-torsor model `E_σ` along a nilpotent ray, and a pure-topological compact-Hausdorff
degree-one criterion for `IsCoveringMapOn`.

## Main declarations

- **Fans & compatibility**: `TauCeti.Hodge.adRealEnd`, `TauCeti.Hodge.adCone`,
  `TauCeti.Hodge.PointedCone.IsFaceOf.adCone`, `TauCeti.Hodge.IsNilpotentCone.adCone`,
  `TauCeti.Hodge.IsNilpotentFan`, `TauCeti.Hodge.IsCompatibleWithFan`, `TauCeti.Hodge.coneLogSet`,
  `TauCeti.Hodge.IsStronglyCompatibleWithFan`, `TauCeti.Hodge.rayFan`, `TauCeti.Hodge.orbitRayFan`,
  `TauCeti.Hodge.isNilpotentFan_rayFan`, `TauCeti.Hodge.isNilpotentFan_orbitRayFan`,
  `TauCeti.Hodge.isCompatibleWithFan_orbitRayFan`,
  `TauCeti.Hodge.isStronglyCompatibleWithFan_orbitRayFan`.
- **Kato–Usui spaces & rank-one torsors**: `TauCeti.Hodge.katoUsuiSpace`,
  `TauCeti.Hodge.IsNilpotentOrbit.smul`, `TauCeti.Hodge.katoUsuiMulAction`,
  `TauCeti.Hodge.katoUsuiQuotient`, `TauCeti.Hodge.katoUsuiQuotientMk`,
  `TauCeti.Hodge.katoUsuiQuotientMk_eq_iff`, `TauCeti.Hodge.expComplexRay`,
  `TauCeti.Hodge.katoUsuiTorsor`, `TauCeti.Hodge.katoUsuiTorsorAction`,
  `TauCeti.Hodge.katoUsuiTorsorProj`, `TauCeti.Hodge.katoUsuiTorsorProj_action`,
  `TauCeti.Hodge.katoUsuiTorsorProj_eq_iff`,
  `TauCeti.Hodge.katoUsuiTorsorAction_eq_self_iff_of_ne_zero`,
  `TauCeti.Hodge.injOn_katoUsuiTorsorProj_of_transverse`.
- **Degree-one coverings**: `IsCoveringMapOn.exists_isOpen_unique_fiber_of_singleton_fiber`,
  `IsCoveringMapOn.existsUnique_of_isPreconnected`,
  `IsCoveringMapOn.existsUnique_of_singleton_fiber`,
  `IsCoveringMapOn.injOn_preimage_of_singleton_fiber`,
  `IsCoveringMapOn.bijOn_preimage_of_singleton_fiber`,
  `IsCoveringMapOn.homeomorphOfForallExistsUnique`,
  `IsCoveringMapOn.homeomorphOfSingletonFiber`.
- **Witnesses**: `TauCeti.Hodge.standardShearNilpotent`,
  `TauCeti.Hodge.isNilpotentFan_rayFan_standardShear`,
  `TauCeti.Hodge.isStronglyCompatibleWithFan_standardShear`,
  `TauCeti.Hodge.not_isNilpotentFan_singleton_standardShear`,
  `TauCeti.Hodge.standardWeightOne_mem_katoUsuiTorsor`,
  `IsCoveringMapOn.unitInterval_homeomorph_witness`,
  `IsCoveringMapOn.not_forall_existsUnique_doubleCover`.
-/

public section

open IsBaseChange
open LinearMap (BilinForm)
open scoped Matrix TensorProduct

namespace TauCeti.Hodge

/-! ### 1. Adjoint Actions, Nilpotent Fans, and Arithmetic Compatibility -/

section ConjugationHelpers
variable {K W : Type*} [CommRing K] [AddCommGroup W] [Module K W]

private lemma conj_pow (e : W ≃ₗ[K] W) (N : Module.End K W) (m : ℕ) :
    (e.conj N) ^ m = e.conj (N ^ m) := by
  induction m with
  | zero => exact LinearMap.ext fun _ ↦ by simp [LinearEquiv.conj_apply]
  | succ m ih => simp only [pow_succ, ih, Module.End.mul_eq_comp, LinearEquiv.conj_comp]

private lemma conj_isNilpotent (e : W ≃ₗ[K] W) {N : Module.End K W} (hN : IsNilpotent N) :
    IsNilpotent (e.conj N) := let ⟨k, hk⟩ := hN; ⟨k, by rw [conj_pow, hk, map_zero]⟩

private lemma conj_skewAdjoint {B : BilinForm K W} (g : B.isometryGroup) {N : Module.End K W}
    (hskew : ∀ u v, B (N u) v + B u (N v) = 0) (u v : W) :
    B (((g : W ≃ₗ[K] W).conj N) u) v + B u (((g : W ≃ₗ[K] W).conj N) v) = 0 := by
  have hiso := BilinForm.mem_isometryGroup_iff.mp g.2
  have h1 : B (((g : W ≃ₗ[K] W).conj N) u) v =
      B (N ((g : W ≃ₗ[K] W).symm u)) ((g : W ≃ₗ[K] W).symm v) := by
    conv_lhs => rw [← (g : W ≃ₗ[K] W).apply_symm_apply v, LinearEquiv.conj_apply]
    exact hiso _ _
  have h2 : B u (((g : W ≃ₗ[K] W).conj N) v) =
      B ((g : W ≃ₗ[K] W).symm u) (N ((g : W ≃ₗ[K] W).symm v)) := by
    conv_lhs => rw [← (g : W ≃ₗ[K] W).apply_symm_apply u, LinearEquiv.conj_apply]
    exact hiso _ _
  rw [h1, h2]; exact hskew _ _

private lemma expIsometry_conj_gen [Algebra ℚ K] {B : BilinForm K W} (g : B.isometryGroup)
    {N : Module.End K W} (hN : IsNilpotent N) (hskew : ∀ u v, B (N u) v + B u (N v) = 0)
    (hN' : IsNilpotent ((g : W ≃ₗ[K] W).conj N) := conj_isNilpotent _ hN)
    (hskew' : ∀ u v, B (((g : W ≃ₗ[K] W).conj N) u) v + B u (((g : W ≃ₗ[K] W).conj N) v) = 0 :=
      conj_skewAdjoint g hskew) :
    expIsometry hN' hskew' = g * expIsometry hN hskew * g⁻¹ := by
  have ⟨k, hk⟩ := hN
  have hk' : ((g : W ≃ₗ[K] W).conj N) ^ k = 0 := by rw [conj_pow, hk, map_zero]
  ext1; refine LinearEquiv.toLinearMap_injective (LinearMap.ext fun u ↦ ?_)
  change (expIsometry hN' hskew' : W ≃ₗ[K] W) u =
    (g : W ≃ₗ[K] W) ((expIsometry hN hskew : W ≃ₗ[K] W) ((g : W ≃ₗ[K] W).symm u))
  rw [expIsometry_apply_eq_sum hN' hskew' hk', expIsometry_apply_eq_sum hN hskew hk, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [LinearEquiv.map_smul, conj_pow, LinearEquiv.conj_apply]; rfl
end ConjugationHelpers

section AdjointAndFans
universe u v
variable {V : Type u} {Vℂ : Type v} [AddCommGroup V] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℂ : V →ₗ[ℤ] Vℂ} {Qint : BilinForm ℤ V}

/-- The adjoint (conjugation) action of `g ∈ Aut(V, Qint)` on `End_ℝ(Realification V)`. -/
noncomputable def adRealEnd (g : Qint.isometryGroup) :
    (Realification V →ₗ[ℝ] Realification V) ≃ₗ[ℝ] (Realification V →ₗ[ℝ] Realification V) :=
  ((BilinForm.isometryGroupBaseChange ℝ Qint g : Realification V ≃ₗ[ℝ] Realification V)).conj

theorem adRealEnd_def (g : Qint.isometryGroup) :
    adRealEnd g = ((BilinForm.isometryGroupBaseChange ℝ Qint g :
      Realification V ≃ₗ[ℝ] Realification V)).conj := by rfl

@[simp] theorem adRealEnd_one (N : Realification V →ₗ[ℝ] Realification V) :
    adRealEnd (1 : Qint.isometryGroup) N = N :=
  LinearMap.ext fun _ ↦ by rw [adRealEnd_def, map_one]; rfl

theorem adRealEnd_mul (g₁ g₂ : Qint.isometryGroup) (N : Realification V →ₗ[ℝ] Realification V) :
    adRealEnd (g₁ * g₂) N = adRealEnd g₁ (adRealEnd g₂ N) :=
  LinearMap.ext fun _ ↦ by rw [adRealEnd_def, adRealEnd_def, adRealEnd_def, map_mul]; rfl

@[simp] theorem adRealEnd_symm (g : Qint.isometryGroup) : (adRealEnd g).symm = adRealEnd g⁻¹ :=
  LinearEquiv.ext fun _ ↦ LinearMap.ext fun _ ↦ by rw [adRealEnd_def, adRealEnd_def, map_inv]; rfl

private lemma adRealEnd_inv_cancel (g : Qint.isometryGroup)
    (N : Realification V →ₗ[ℝ] Realification V) : adRealEnd g (adRealEnd g⁻¹ N) = N := by
  rw [← adRealEnd_mul, mul_inv_cancel, adRealEnd_one]

private lemma isometryGroupBaseChange_symm_tmul {R : Type*} [CommRing R]
    (g : Qint.isometryGroup) (r : R) (v : V) :
    (BilinForm.isometryGroupBaseChange R Qint g : (R ⊗[ℤ] V) ≃ₗ[R] (R ⊗[ℤ] V)).symm (r ⊗ₜ[ℤ] v) =
      r ⊗ₜ[ℤ] ((g : V ≃ₗ[ℤ] V).symm v) :=
  (BilinForm.isometryGroupBaseChange R Qint g : (R ⊗[ℤ] V) ≃ₗ[R] (R ⊗[ℤ] V)).injective (by
    rw [LinearEquiv.apply_symm_apply]
    simp [BilinForm.coe_isometryGroupBaseChange, LinearEquiv.baseChange_tmul])

private lemma adRealEnd_realificationRatEnd (g : Qint.isometryGroup)
    {Nℚ : (ℚ ⊗[ℤ] V) →ₗ[ℚ] (ℚ ⊗[ℤ] V)} (hNℚ : Nℚ ∈ (Qint.baseChange ℚ).skewAdjointSubmodule) :
    ∃ Mℚ ∈ (Qint.baseChange ℚ).skewAdjointSubmodule,
      realificationRatEnd V Mℚ = adRealEnd g (realificationRatEnd V Nℚ) := by
  let gℚ := BilinForm.isometryGroupBaseChange ℚ Qint g
  let gℝ := BilinForm.isometryGroupBaseChange ℝ Qint g
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℝ ℝ V
  refine ⟨(gℚ : (ℚ ⊗[ℤ] V) ≃ₗ[ℚ] (ℚ ⊗[ℤ] V)).conj Nℚ,
    (LinearMap.mem_skewAdjointSubmodule _).mpr fun x y ↦ by
      rw [Pi.neg_apply, map_neg]
      exact eq_neg_of_add_eq_zero_left (conj_skewAdjoint gℚ (fun u v ↦ add_eq_zero_iff_eq_neg.mpr
        (by simpa using (LinearMap.mem_skewAdjointSubmodule Nℚ).mp hNℚ u v)) x y),
    LinearMap.ext fun z ↦ ?_⟩
  have hg_comm : ∀ w : ℝ ⊗[ℚ] (ℚ ⊗[ℤ] V),
      e (LinearEquiv.baseChange ℚ ℝ (ℚ ⊗[ℤ] V) (ℚ ⊗[ℤ] V)
          (gℚ : (ℚ ⊗[ℤ] V) ≃ₗ[ℚ] (ℚ ⊗[ℤ] V)) w) =
        (gℝ : Realification V ≃ₗ[ℝ] Realification V) (e w) := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | add _ _ ha hb => simp only [map_add, ha, hb]
    | tmul r u => induction u using TensorProduct.inductionOn with
      | add _ _ ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
      | tmul q v => simp [e, gℚ, gℝ, BilinForm.coe_isometryGroupBaseChange,
          LinearEquiv.baseChange_tmul, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
  induction z using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | tmul r v =>
    rw [realificationRatEnd_apply_tmul, adRealEnd_def, LinearEquiv.conj_apply]
    change e (r ⊗ₜ[ℚ] ((gℚ : (ℚ ⊗[ℤ] V) ≃ₗ[ℚ] (ℚ ⊗[ℤ] V))
        (Nℚ ((gℚ : (ℚ ⊗[ℤ] V) ≃ₗ[ℚ] (ℚ ⊗[ℤ] V)).symm (1 ⊗ₜ[ℤ] v))))) =
      (gℝ : Realification V ≃ₗ[ℝ] Realification V)
        (realificationRatEnd V Nℚ ((gℝ : Realification V ≃ₗ[ℝ] Realification V).symm (r ⊗ₜ[ℤ] v)))
    rw [isometryGroupBaseChange_symm_tmul, isometryGroupBaseChange_symm_tmul,
      realificationRatEnd_apply_tmul, ← LinearEquiv.baseChange_tmul (R := ℚ) (A := ℝ), hg_comm]

/-- Adjoint conjugation intertwines `complexificationEnd` with conjugation by
`integralIsometryToComplex`. -/
theorem complexificationEnd_adRealEnd (hℂ : IsBaseChange ℂ ιℂ) (g : Qint.isometryGroup)
    (N : Realification V →ₗ[ℝ] Realification V) :
    complexificationEnd hℂ (adRealEnd g N) =
      ((integralIsometryToComplex hℂ Qint g : Vℂ ≃ₗ[ℂ] Vℂ)).conj (complexificationEnd hℂ N) := by
  let gℝ := BilinForm.isometryGroupBaseChange ℝ Qint g
  let gℂ := integralIsometryToComplex hℂ Qint g
  have hrel : ∀ x : Realification V, (gℂ : Vℂ ≃ₗ[ℂ] Vℂ) (realificationComplexEquiv hℂ (1 ⊗ₜ[ℝ] x)) =
      realificationComplexEquiv hℂ (1 ⊗ₜ[ℝ] (gℝ : Realification V ≃ₗ[ℝ] Realification V) x) :=
    fun x ↦ by rw [show gℂ = realIsometryToComplex hℂ Qint gℝ from
      (realIsometryToComplex_isometryGroupBaseChange hℂ Qint g).symm,
      realIsometryToComplex_apply_one_tmul]
  have hrel_symm : ∀ x : Realification V,
      (gℂ : Vℂ ≃ₗ[ℂ] Vℂ).symm (realificationComplexEquiv hℂ (1 ⊗ₜ[ℝ] x)) =
        realificationComplexEquiv hℂ
          (1 ⊗ₜ[ℝ] (gℝ : Realification V ≃ₗ[ℝ] Realification V).symm x) := fun x ↦
    (gℂ : Vℂ ≃ₗ[ℂ] Vℂ).injective
      (by rw [LinearEquiv.apply_symm_apply, hrel, LinearEquiv.apply_symm_apply])
  refine LinearMap.ext fun u ↦ ?_
  suffices ∀ w : ℂ ⊗[ℝ] Realification V,
      complexificationEnd hℂ (adRealEnd g N) (realificationComplexEquiv hℂ w) =
        ((gℂ : Vℂ ≃ₗ[ℂ] Vℂ).conj (complexificationEnd hℂ N)) (realificationComplexEquiv hℂ w) by
    simpa only [LinearEquiv.apply_symm_apply] using this ((realificationComplexEquiv hℂ).symm u)
  intro w; induction w using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | tmul z y =>
    rw [show realificationComplexEquiv hℂ (z ⊗ₜ[ℝ] y) =
        z • realificationComplexEquiv hℂ (1 ⊗ₜ[ℝ] y) by
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, map_smul]; congr 1
    rw [complexificationEnd_apply_one_tmul, adRealEnd_def, LinearEquiv.conj_apply,
      LinearEquiv.conj_apply]
    change realificationComplexEquiv hℂ (1 ⊗ₜ[ℝ] (gℝ : Realification V ≃ₗ[ℝ] Realification V)
        (N ((gℝ : Realification V ≃ₗ[ℝ] Realification V).symm y))) =
      (gℂ : Vℂ ≃ₗ[ℂ] Vℂ) (complexificationEnd hℂ N
        ((gℂ : Vℂ ≃ₗ[ℂ] Vℂ).symm (realificationComplexEquiv hℂ (1 ⊗ₜ[ℝ] y))))
    rw [hrel_symm, complexificationEnd_apply_one_tmul, hrel]

/-- Conjugation action of `g ∈ Aut(V, Qint)` on pointed cones of real endomorphisms. -/
noncomputable def adCone (g : Qint.isometryGroup)
    (σ : PointedCone ℝ (Realification V →ₗ[ℝ] Realification V)) :
    PointedCone ℝ (Realification V →ₗ[ℝ] Realification V) :=
  σ.map (adRealEnd g : (Realification V →ₗ[ℝ] Realification V) →ₗ[ℝ] _)

theorem adCone_def (g : Qint.isometryGroup)
    (σ : PointedCone ℝ (Realification V →ₗ[ℝ] Realification V)) :
    adCone g σ = σ.map (adRealEnd g : (Realification V →ₗ[ℝ] Realification V) →ₗ[ℝ] _) := by rfl

@[simp, grind =] theorem mem_adCone_iff (g : Qint.isometryGroup)
    (σ : PointedCone ℝ (Realification V →ₗ[ℝ] Realification V))
    (N : Realification V →ₗ[ℝ] Realification V) : N ∈ adCone g σ ↔ adRealEnd g⁻¹ N ∈ σ := by
  rw [adCone_def, PointedCone.mem_map]
  exact ⟨fun ⟨M, hM, hEq⟩ ↦ hEq ▸ by simpa [← adRealEnd_mul] using hM,
    fun hmem ↦ ⟨adRealEnd g⁻¹ N, hmem, adRealEnd_inv_cancel g N⟩⟩

@[simp] theorem adCone_one (σ : PointedCone ℝ (Realification V →ₗ[ℝ] Realification V)) :
    adCone (1 : Qint.isometryGroup) σ = σ := by ext N; simp

theorem adCone_mul (g₁ g₂ : Qint.isometryGroup)
    (σ : PointedCone ℝ (Realification V →ₗ[ℝ] Realification V)) :
    adCone (g₁ * g₂) σ = adCone g₁ (adCone g₂ σ) := by
  ext N; simp only [mem_adCone_iff, mul_inv_rev, adRealEnd_mul]

@[simp] theorem adCone_bot (g : Qint.isometryGroup) :
    adCone g (⊥ : PointedCone ℝ (Realification V →ₗ[ℝ] Realification V)) = ⊥ := by
  ext N; simp only [mem_adCone_iff, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff]

private lemma adCone_hull (g : Qint.isometryGroup)
    (s : Set (Realification V →ₗ[ℝ] Realification V)) :
    adCone g (PointedCone.hull ℝ s) = PointedCone.hull ℝ (adRealEnd g '' s) := by
  rw [adCone_def, PointedCone.map, Submodule.map_span]; rfl

@[simp] theorem adCone_hull_singleton (g : Qint.isometryGroup)
    (N : Realification V →ₗ[ℝ] Realification V) : adCone g (ℝ ∙₊ N) = ℝ ∙₊ (adRealEnd g N) := by
  rw [adCone_hull, Set.image_singleton]

/-- Conjugation by an integral isometry preserves the face relation on pointed cones. -/
theorem PointedCone.IsFaceOf.adCone (g : Qint.isometryGroup)
    {τ σ : PointedCone ℝ (Realification V →ₗ[ℝ] Realification V)} (hτ : τ.IsFaceOf σ) :
    (TauCeti.Hodge.adCone g τ).IsFaceOf (TauCeti.Hodge.adCone g σ) := hτ.map_equiv (adRealEnd g)

/-- Conjugation by an integral isometry preserves nilpotent cones. -/
theorem IsNilpotentCone.adCone (g : Qint.isometryGroup)
    {σ : PointedCone ℝ (Realification V →ₗ[ℝ] Realification V)} (hσ : IsNilpotentCone Qint σ) :
    IsNilpotentCone Qint (TauCeti.Hodge.adCone g σ) := by
  classical
  have hmul : ∀ N₁ N₂, adRealEnd g (N₁ * N₂) = adRealEnd g N₁ * adRealEnd g N₂ := fun _ _ ↦ by
    simp only [adRealEnd_def, Module.End.mul_eq_comp, LinearEquiv.conj_comp]
  obtain ⟨s, hs_rat, hσ_eq⟩ := hσ.fg_rat
  refine
    { fg_rat := ⟨s.image (adRealEnd g), fun M hM ↦ ?_, by rw [hσ_eq, adCone_hull, Finset.coe_image]⟩
      nilpotent := fun M hM ↦
        adRealEnd_inv_cancel g M ▸ conj_isNilpotent _ (hσ.nilpotent _ ((mem_adCone_iff ..).mp hM))
      skewAdjoint := fun M hM ↦ adRealEnd_inv_cancel g M ▸
        (LinearMap.mem_skewAdjointSubmodule _).mpr fun x y ↦ by
          rw [Pi.neg_apply, map_neg]
          have hsk : ∀ u v, (Qint.baseChange ℝ) ((adRealEnd g⁻¹ M) u) v +
              (Qint.baseChange ℝ) u ((adRealEnd g⁻¹ M) v) = 0 := fun u v ↦
            add_eq_zero_iff_eq_neg.mpr (by
              simpa using (LinearMap.mem_skewAdjointSubmodule _).mp
                (hσ.skewAdjoint _ ((mem_adCone_iff ..).mp hM)) u v)
          exact eq_neg_of_add_eq_zero_left
            (conj_skewAdjoint (BilinForm.isometryGroupBaseChange ℝ Qint g) hsk x y)
      commute := fun M₁ hM₁ M₂ hM₂ ↦ by
        have hc := hσ.commute _ ((mem_adCone_iff ..).mp hM₁) _ ((mem_adCone_iff ..).mp hM₂)
        change M₁ * M₂ = M₂ * M₁
        calc M₁ * M₂ = adRealEnd g (adRealEnd g⁻¹ M₁ * adRealEnd g⁻¹ M₂) := by
              rw [hmul, adRealEnd_inv_cancel, adRealEnd_inv_cancel]
          _ = adRealEnd g (adRealEnd g⁻¹ M₂ * adRealEnd g⁻¹ M₁) := congrArg (adRealEnd g) hc.eq
          _ = M₂ * M₁ := by rw [hmul, adRealEnd_inv_cancel, adRealEnd_inv_cancel] }
  obtain ⟨N, hNs, rfl⟩ := Finset.mem_image.mp hM
  obtain ⟨Nℚ, hNℚ, rfl⟩ := hs_rat N hNs
  exact adRealEnd_realificationRatEnd g hNℚ

private lemma isNilpotentCone_bot (Qint : BilinForm ℤ V) :
    IsNilpotentCone Qint (⊥ : PointedCone ℝ (Realification V →ₗ[ℝ] Realification V)) := by
  have hbot : (⊥ : PointedCone ℝ (Realification V →ₗ[ℝ] Realification V)) =
      PointedCone.hull ℝ ((∅ : Finset (Realification V →ₗ[ℝ] Realification V)) : Set _) := by simp
  rw [hbot]; exact isNilpotentCone_of_generators ∅ (by simp) (by simp) (by simp)

private lemma isNilpotentCone_hull_singleton {N : Realification V →ₗ[ℝ] Realification V}
    (hN_rat : ∃ Nℚ ∈ (Qint.baseChange ℚ).skewAdjointSubmodule, realificationRatEnd V Nℚ = N)
    (hN_nil : IsNilpotent N) : IsNilpotentCone Qint (ℝ ∙₊ N) := by
  rw [show (ℝ ∙₊ N) = PointedCone.hull ℝ (({N} : Finset _) : Set _) by simp]
  exact isNilpotentCone_of_generators {N}
    (fun _ hM ↦ by simpa [Finset.mem_singleton.mp hM] using hN_rat)
    (fun _ hM ↦ by simpa [Finset.mem_singleton.mp hM] using hN_nil)
    (fun _ hM _ hM' ↦ by rw [Finset.mem_singleton.mp hM, Finset.mem_singleton.mp hM'])

/-- A **fan of nilpotent cones** in `𝔤_ℝ`: a collection `Ξ` of nilpotent cones closed under faces
such that the intersection of any two cones in `Ξ` is a face of both. -/
@[mk_iff] structure IsNilpotentFan (Qint : BilinForm ℤ V)
    (Ξ : Set (PointedCone ℝ (Realification V →ₗ[ℝ] Realification V))) : Prop where
  /-- Every cone in the fan is a nilpotent cone. -/
  isNilpotentCone : ∀ σ ∈ Ξ, IsNilpotentCone Qint σ
  /-- The fan is closed under taking faces. -/
  face_mem : ∀ σ ∈ Ξ, ∀ τ, τ.IsFaceOf σ → τ ∈ Ξ
  /-- The intersection of any two cones in the fan is a face of both. -/
  inf_isFaceOf : ∀ σ₁ ∈ Ξ, ∀ σ₂ ∈ Ξ, (σ₁ ⊓ σ₂).IsFaceOf σ₁ ∧ (σ₁ ⊓ σ₂).IsFaceOf σ₂

/-- An arithmetic subgroup `Γ ≤ Aut(V, Qint)` is **compatible** with `Ξ` if `Ξ` is stable under
the adjoint action of `Γ`. -/
def IsCompatibleWithFan (Qint : BilinForm ℤ V) (Γ : Subgroup Qint.isometryGroup)
    (Ξ : Set (PointedCone ℝ (Realification V →ₗ[ℝ] Realification V))) : Prop :=
  ∀ γ ∈ Γ, ∀ σ ∈ Ξ, adCone γ σ ∈ Ξ

theorem isCompatibleWithFan_iff (Qint : BilinForm ℤ V) (Γ : Subgroup Qint.isometryGroup)
    (Ξ : Set (PointedCone ℝ (Realification V →ₗ[ℝ] Realification V))) :
    IsCompatibleWithFan Qint Γ Ξ ↔ ∀ γ ∈ Γ, ∀ σ ∈ Ξ, adCone γ σ ∈ Ξ := by rfl

/-- Logarithms in a cone `σ` whose exponentials lie in `Γ`. -/
def coneLogSet (Qint : BilinForm ℤ V) (Γ : Subgroup Qint.isometryGroup)
    (σ : PointedCone ℝ (Realification V →ₗ[ℝ] Realification V)) :
    Set (Realification V →ₗ[ℝ] Realification V) :=
  {N ∈ σ | ∃ (hN : IsNilpotent N)
    (hskew : ∀ u v, (Qint.baseChange ℝ) (N u) v + (Qint.baseChange ℝ) u (N v) = 0)
    (γ : Qint.isometryGroup),
      γ ∈ Γ ∧ expIsometry hN hskew = BilinForm.isometryGroupBaseChange ℝ Qint γ}

/-- An arithmetic subgroup `Γ` is **strongly compatible** with `Ξ` if it is compatible with `Ξ`
and every `σ ∈ Ξ` is generated as a pointed cone by logarithms of elements in `Γ(σ)`. -/
@[mk_iff] structure IsStronglyCompatibleWithFan (Qint : BilinForm ℤ V)
    (Γ : Subgroup Qint.isometryGroup)
    (Ξ : Set (PointedCone ℝ (Realification V →ₗ[ℝ] Realification V))) : Prop where
  /-- Adjoint compatibility with `Ξ`. -/
  compatible : IsCompatibleWithFan Qint Γ Ξ
  /-- Every cone in `Ξ` is generated by logarithms of elements in `Γ(σ)`. -/
  generated_by_log : ∀ σ ∈ Ξ, σ = PointedCone.hull ℝ (coneLogSet Qint Γ σ)

private lemma hull_singleton_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : E} {C : PointedCone ℝ E} (h : M ∈ C) : ℝ ∙₊ M ≤ C :=
  Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h)

private lemma bot_isFaceOf_hull_singleton {E : Type*} [AddCommGroup E] [Module ℝ E] (M : E) :
    (⊥ : PointedCone ℝ E).IsFaceOf (ℝ ∙₊ M) :=
  ⟨bot_le, fun {x y a} hx hy ha hxy ↦ by
    rw [Submodule.mem_bot] at hxy ⊢
    obtain ⟨r, hr, rfl⟩ := PointedCone.mem_hull_singleton.mp hx
    obtain ⟨s, hs, rfl⟩ := PointedCone.mem_hull_singleton.mp hy
    by_cases hM : M = 0
    · simp [hM]
    · have hz := (smul_eq_zero.mp (by rwa [smul_smul, ← add_smul] at hxy)).resolve_right hM
      simp [show r = 0 by nlinarith]⟩

private lemma exists_ne_zero_of_ne_bot {E : Type*} [AddCommGroup E] [Module ℝ E]
    {τ : PointedCone ℝ E} (hbot : τ ≠ ⊥) : ∃ x ∈ τ, x ≠ 0 := by
  by_contra h; push Not at h
  exact hbot (le_antisymm (fun x hx ↦ (Submodule.mem_bot _).mpr (h x hx)) bot_le)

private lemma isFaceOf_hull_singleton_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : E) (τ : PointedCone ℝ E) : τ.IsFaceOf (ℝ ∙₊ M) ↔ τ = ⊥ ∨ τ = ℝ ∙₊ M := by
  refine ⟨fun hτ ↦ by_cases Or.inl fun hbot ↦ Or.inr (le_antisymm hτ.le ?_),
    fun h ↦ h.elim (· ▸ bot_isFaceOf_hull_singleton M) (· ▸ PointedCone.IsFaceOf.refl _)⟩
  obtain ⟨x, hxτ, hxne⟩ := exists_ne_zero_of_ne_bot hbot
  obtain ⟨r, hr, rfl⟩ := PointedCone.mem_hull_singleton.mp (hτ.le hxτ)
  have hpos : 0 < r := lt_of_le_of_ne hr fun h0 ↦ hxne (by simp [← h0])
  exact hull_singleton_le <| by
    simpa [smul_smul, inv_mul_cancel₀ hpos.ne'] using τ.smul_mem (inv_nonneg.mpr hpos.le) hxτ

private lemma inf_hull_singleton {E : Type*} [AddCommGroup E] [Module ℝ E] (M₁ M₂ : E) :
    (ℝ ∙₊ M₁) ⊓ (ℝ ∙₊ M₂) = ⊥ ∨ ℝ ∙₊ M₁ = ℝ ∙₊ M₂ := by
  by_cases hbot : (ℝ ∙₊ M₁) ⊓ (ℝ ∙₊ M₂) = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨x, ⟨hx₁, hx₂⟩, hxne⟩ := exists_ne_zero_of_ne_bot hbot
    obtain ⟨r₁, hr₁, rfl⟩ := PointedCone.mem_hull_singleton.mp hx₁
    obtain ⟨r₂, hr₂, hr₂eq⟩ := PointedCone.mem_hull_singleton.mp hx₂
    have h1 : 0 < r₁ := lt_of_le_of_ne hr₁ fun h0 ↦ hxne (by simp [← h0])
    have h2 : 0 < r₂ := lt_of_le_of_ne hr₂ fun h0 ↦ hxne (by simp [← h0] at hr₂eq; exact hr₂eq.symm)
    exact le_antisymm
      (hull_singleton_le (PointedCone.mem_hull_singleton.mpr ⟨r₁⁻¹ * r₂,
        mul_nonneg (inv_nonneg.mpr h1.le) hr₂, by rw [mul_smul, hr₂eq, inv_smul_smul₀ h1.ne']⟩))
      (hull_singleton_le (PointedCone.mem_hull_singleton.mpr ⟨r₂⁻¹ * r₁,
        mul_nonneg (inv_nonneg.mpr h2.le) hr₁, by rw [mul_smul, ← hr₂eq, inv_smul_smul₀ h2.ne']⟩))

/-- The two-element fan `{⊥, ℝ ∙₊ N}` of faces of a single ray. -/
def rayFan (N : Realification V →ₗ[ℝ] Realification V) :
    Set (PointedCone ℝ (Realification V →ₗ[ℝ] Realification V)) := {⊥, ℝ ∙₊ N}

theorem mem_rayFan_iff (N : Realification V →ₗ[ℝ] Realification V)
    (σ : PointedCone ℝ (Realification V →ₗ[ℝ] Realification V)) :
    σ ∈ rayFan N ↔ σ = ⊥ ∨ σ = ℝ ∙₊ N := by rfl

/-- The one-dimensional fan formed by `⊥` and all `Γ`-conjugates of a family of rays `ℝ ∙₊ N i`. -/
def orbitRayFan (Γ : Subgroup Qint.isometryGroup) {ι : Type*}
    (N : ι → Realification V →ₗ[ℝ] Realification V) :
    Set (PointedCone ℝ (Realification V →ₗ[ℝ] Realification V)) :=
  {⊥} ∪ {σ | ∃ γ ∈ Γ, ∃ i : ι, σ = adCone γ (ℝ ∙₊ N i)}

theorem mem_orbitRayFan_iff (Γ : Subgroup Qint.isometryGroup) {ι : Type*}
    (N : ι → Realification V →ₗ[ℝ] Realification V)
    (σ : PointedCone ℝ (Realification V →ₗ[ℝ] Realification V)) :
    σ ∈ orbitRayFan Γ N ↔ σ = ⊥ ∨ ∃ γ ∈ Γ, ∃ i : ι, σ = adCone γ (ℝ ∙₊ N i) := by rfl

/-- Any `Γ`-orbit union of rational nilpotent rays together with `⊥` is a nilpotent fan. -/
theorem isNilpotentFan_orbitRayFan (Γ : Subgroup Qint.isometryGroup) {ι : Type*}
    {N : ι → Realification V →ₗ[ℝ] Realification V}
    (hN_rat : ∀ i, ∃ Nℚ ∈ (Qint.baseChange ℚ).skewAdjointSubmodule, realificationRatEnd V Nℚ = N i)
    (hN_nil : ∀ i, IsNilpotent (N i)) : IsNilpotentFan Qint (orbitRayFan Γ N) where
  isNilpotentCone σ hσ := ((mem_orbitRayFan_iff Γ N σ).mp hσ).elim (· ▸ isNilpotentCone_bot Qint)
    fun ⟨γ, _, i, h⟩ ↦ h ▸ (isNilpotentCone_hull_singleton (hN_rat i) (hN_nil i)).adCone γ
  face_mem σ hσ τ hτ := by
    rcases (mem_orbitRayFan_iff Γ N σ).mp hσ with rfl | ⟨γ, hγ, i, rfl⟩
    · exact Or.inl (le_bot_iff.mp hτ.le)
    · rw [adCone_hull_singleton] at hτ
      exact ((isFaceOf_hull_singleton_iff _ τ).mp hτ).elim Or.inl
        fun h ↦ Or.inr ⟨γ, hγ, i, h.trans (adCone_hull_singleton γ (N i)).symm⟩
  inf_isFaceOf σ₁ hσ₁ σ₂ hσ₂ := by
    rcases (mem_orbitRayFan_iff Γ N σ₁).mp hσ₁ with rfl | ⟨γ₁, _, i₁, rfl⟩ <;>
      rcases (mem_orbitRayFan_iff Γ N σ₂).mp hσ₂ with rfl | ⟨γ₂, _, i₂, rfl⟩
    · exact ⟨by simp, by simp⟩
    · rw [adCone_hull_singleton]; exact ⟨by simp, by simpa using bot_isFaceOf_hull_singleton _⟩
    · rw [adCone_hull_singleton]; exact ⟨by simpa using bot_isFaceOf_hull_singleton _, by simp⟩
    · rw [adCone_hull_singleton, adCone_hull_singleton]
      rcases inf_hull_singleton (adRealEnd γ₁ (N i₁)) (adRealEnd γ₂ (N i₂)) with hbot | heq
      · rw [hbot]; exact ⟨bot_isFaceOf_hull_singleton _, bot_isFaceOf_hull_singleton _⟩
      · rw [heq]; exact ⟨by simp, by simp⟩

/-- The fan `{⊥, ℝ ∙₊ N}` of a rational nilpotent infinitesimal isometry is a nilpotent fan. -/
theorem isNilpotentFan_rayFan {N : Realification V →ₗ[ℝ] Realification V}
    (hN_rat : ∃ Nℚ ∈ (Qint.baseChange ℚ).skewAdjointSubmodule, realificationRatEnd V Nℚ = N)
    (hN_nil : IsNilpotent N) : IsNilpotentFan Qint (rayFan N) := by
  rw [show rayFan N = orbitRayFan (⊥ : Subgroup Qint.isometryGroup) (fun _ : Unit ↦ N) by
    ext σ; simp [mem_rayFan_iff, mem_orbitRayFan_iff]]
  exact isNilpotentFan_orbitRayFan ⊥ (fun _ ↦ hN_rat) (fun _ ↦ hN_nil)

/-- The `Γ`-orbit ray fan `orbitRayFan Γ N` is always compatible with `Γ`. -/
theorem isCompatibleWithFan_orbitRayFan (Γ : Subgroup Qint.isometryGroup) {ι : Type*}
    (N : ι → Realification V →ₗ[ℝ] Realification V) :
    IsCompatibleWithFan Qint Γ (orbitRayFan Γ N) := fun γ hγ σ hσ ↦
  ((mem_orbitRayFan_iff Γ N σ).mp hσ).elim (fun h ↦ Or.inl (h ▸ adCone_bot γ))
    (fun ⟨γ', hγ', i, h⟩ ↦ Or.inr ⟨γ * γ', Γ.mul_mem hγ hγ', i, h ▸ (adCone_mul γ γ' _).symm⟩)

private lemma bot_eq_hull_coneLogSet (Γ : Subgroup Qint.isometryGroup) :
    (⊥ : PointedCone ℝ (Realification V →ₗ[ℝ] Realification V)) =
      PointedCone.hull ℝ (coneLogSet Qint Γ ⊥) :=
  le_antisymm bot_le (Submodule.span_le.mpr fun _ hN ↦ hN.1)

/-- If each generator `N i` has `exp(N i) ∈ Γ`, then `Γ` is strongly compatible with
`orbitRayFan Γ N`. -/
theorem isStronglyCompatibleWithFan_orbitRayFan (Γ : Subgroup Qint.isometryGroup) {ι : Type*}
    {N : ι → Realification V →ₗ[ℝ] Realification V} (hN_nil : ∀ i, IsNilpotent (N i))
    (hN_skew : ∀ i u v, (Qint.baseChange ℝ) (N i u) v + (Qint.baseChange ℝ) u (N i v) = 0)
    (hN_exp : ∀ i, ∃ γ ∈ Γ,
      expIsometry (hN_nil i) (hN_skew i) = BilinForm.isometryGroupBaseChange ℝ Qint γ) :
    IsStronglyCompatibleWithFan Qint Γ (orbitRayFan Γ N) where
  compatible := isCompatibleWithFan_orbitRayFan Γ N
  generated_by_log σ hσ := by
    rcases (mem_orbitRayFan_iff Γ N σ).mp hσ with rfl | ⟨g, hg, i, rfl⟩
    · exact bot_eq_hull_coneLogSet Γ
    · rw [adCone_hull_singleton]
      refine le_antisymm ?_ (Submodule.span_le.mpr fun _ hM ↦ hM.1)
      obtain ⟨γ, hγ, hγ_eq⟩ := hN_exp i
      refine hull_singleton_le (PointedCone.subset_hull
        ⟨PointedCone.subset_hull rfl, conj_isNilpotent _ (hN_nil i),
          conj_skewAdjoint (BilinForm.isometryGroupBaseChange ℝ Qint g) (hN_skew i),
          g * γ * g⁻¹, Γ.mul_mem (Γ.mul_mem hg hγ) (Γ.inv_mem hg), ?_⟩)
      exact ((expIsometry_congr _ (conj_isNilpotent _ (hN_nil i)) _
        (conj_skewAdjoint (BilinForm.isometryGroupBaseChange ℝ Qint g) (hN_skew i)) rfl)
        |>.trans (expIsometry_conj_gen (BilinForm.isometryGroupBaseChange ℝ Qint g)
          (hN_nil i) (hN_skew i))).trans (by rw [hγ_eq, map_mul, map_mul, map_inv])
end AdjointAndFans

/-! ### 2. Kato–Usui Spaces, Arithmetic Quotients, and Rank-One `ℂ`-Torsors -/

section KatoUsuiSpaces
universe u v
variable {V : Type u} {Vℂ : Type v} [AddCommGroup V] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℂ : V →ₗ[ℤ] Vℂ} {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} {Qint : BilinForm ℤ V}
variable {htype : HodgeType}

private lemma expConeElem_eq_expIsometry
    {σ : PointedCone ℝ (Realification V →ₗ[ℝ] Realification V)} (hσ : IsNilpotentCone Qint σ)
    {X : Vℂ →ₗ[ℂ] Vℂ} (hX : X ∈ complexConeSpan hℂ σ) :
    expConeElem hℂ hσ hX = expIsometry (hσ.isNilpotent_of_mem_complexConeSpan hX)
      (hσ.isSkewAdjoint_of_mem_complexConeSpan hX) := expConeElem_def hℂ hσ hX

private lemma complexConeSpan_adCone (hℂ : IsBaseChange ℂ ιℂ) (g : Qint.isometryGroup)
    (σ : PointedCone ℝ (Realification V →ₗ[ℝ] Realification V)) :
    complexConeSpan hℂ (adCone g σ) = (complexConeSpan hℂ σ).map
      (((integralIsometryToComplex hℂ Qint g : Vℂ ≃ₗ[ℂ] Vℂ)).conj :
        (Vℂ →ₗ[ℂ] Vℂ) →ₗ[ℂ] (Vℂ →ₗ[ℂ] Vℂ)) := by
  rw [complexConeSpan_def, complexConeSpan_def, Submodule.map_span]
  congr 1; ext X; simp only [Set.mem_image, SetLike.mem_coe, mem_adCone_iff]
  refine ⟨fun ⟨N, hN, hEq⟩ ↦ ⟨complexificationEnd hℂ (adRealEnd g⁻¹ N), ⟨_, hN, rfl⟩, ?_⟩,
    fun ⟨_, ⟨M, hM, rfl⟩, hEq⟩ ↦ ⟨adRealEnd g M,
      by rwa [← adRealEnd_mul, inv_mul_cancel, adRealEnd_one],
      by rw [complexificationEnd_adRealEnd]; exact hEq⟩⟩
  change ((integralIsometryToComplex hℂ Qint g : Vℂ ≃ₗ[ℂ] Vℂ).conj)
    (complexificationEnd hℂ (adRealEnd g⁻¹ N)) = X
  rw [← complexificationEnd_adRealEnd, adRealEnd_inv_cancel, hEq]

private lemma expConeOrbit_adCone (hℂ : IsBaseChange ℂ ιℂ) (g : Qint.isometryGroup)
    {σ : PointedCone ℝ (Realification V →ₗ[ℝ] Realification V)} (hσ : IsNilpotentCone Qint σ)
    (F : CompactDual.Point hℂ n Qint htype) :
    expConeOrbit hℂ (adCone g σ) (integralIsometryToComplex hℂ Qint g • F) =
      (integralIsometryToComplex hℂ Qint g • ·) '' expConeOrbit hℂ σ F := by
  let gℂ := integralIsometryToComplex hℂ Qint g
  ext P; simp only [mem_expConeOrbit_iff_of_isNilpotentCone (hσ.adCone g), Set.mem_image,
    mem_expConeOrbit_iff_of_isNilpotentCone hσ]
  have hconj : ∀ {X} (hX : X ∈ complexConeSpan hℂ σ)
      (hY : (gℂ : Vℂ ≃ₗ[ℂ] Vℂ).conj X ∈ complexConeSpan hℂ (adCone g σ)),
      expConeElem hℂ (hσ.adCone g) hY • (gℂ • F) = gℂ • (expConeElem hℂ hσ hX • F) :=
    fun hX hY ↦ by
      rw [← mul_smul, ← mul_smul, expConeElem_eq_expIsometry, expConeElem_eq_expIsometry,
        expIsometry_conj_gen gℂ (hσ.isNilpotent_of_mem_complexConeSpan hX)
          (hσ.isSkewAdjoint_of_mem_complexConeSpan hX), mul_assoc, inv_mul_cancel, mul_one]
  refine ⟨fun ⟨Y, hY, hP⟩ ↦ ?_, fun ⟨_, ⟨X, hX, rfl⟩, hP⟩ ↦ ?_⟩
  · rw [complexConeSpan_adCone, Submodule.mem_map] at hY; obtain ⟨X, hX, rfl⟩ := hY
    exact ⟨expConeElem hℂ hσ hX • F, ⟨X, hX, rfl⟩,
      (hconj hX (by rw [complexConeSpan_adCone]; exact Submodule.mem_map_of_mem hX)).symm.trans
        hP.symm⟩
  · have hY : (gℂ : Vℂ ≃ₗ[ℂ] Vℂ).conj X ∈ complexConeSpan hℂ (adCone g σ) := by
      rw [complexConeSpan_adCone]; exact Submodule.mem_map_of_mem hX
    exact ⟨_, hY, hP.symm.trans (hconj hX hY).symm⟩

section WithLatticeFinite
variable [Module.Free ℤ V] [Module.Finite ℤ V]

/-- The arithmetic isometry action preserves nilpotent orbits. -/
theorem IsNilpotentOrbit.smul {σ : PointedCone ℝ (Realification V →ₗ[ℝ] Realification V)}
    {Z : Set (CompactDual.Point hℂ n Qint htype)} (horb : IsNilpotentOrbit hℂ n Qint htype σ Z)
    (g : Qint.isometryGroup) :
    IsNilpotentOrbit hℂ n Qint htype (adCone g σ)
      ((integralIsometryToComplex hℂ Qint g • ·) '' Z) where
  isNilpotentCone := horb.isNilpotentCone.adCone g
  eq_expConeOrbit := let ⟨F, hZ⟩ := horb.eq_expConeOrbit
    ⟨integralIsometryToComplex hℂ Qint g • F,
      hZ ▸ (expConeOrbit_adCone hℂ g horb.isNilpotentCone F).symm⟩
  griffiths N hN F' hF' p := by
    obtain ⟨F, hFZ, rfl⟩ := hF'
    have hcomp : complexificationEnd hℂ N ∘ₗ
        ((integralIsometryToComplex hℂ Qint g : Vℂ ≃ₗ[ℂ] Vℂ).toLinearMap) =
        ((integralIsometryToComplex hℂ Qint g : Vℂ ≃ₗ[ℂ] Vℂ).toLinearMap) ∘ₗ
          complexificationEnd hℂ (adRealEnd g⁻¹ N) := by
      conv_lhs => rw [← adRealEnd_inv_cancel g N, complexificationEnd_adRealEnd]
      ext u; simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.conj_apply,
        LinearEquiv.symm_apply_apply]
    rw [CompactDual.Point.smul_F, CompactDual.Point.smul_F, ← Submodule.map_comp, hcomp,
      Submodule.map_comp]
    exact Submodule.map_mono (horb.griffiths _ ((mem_adCone_iff g σ N).mp hN) F hFZ p)
  asymptotic_positivity := by
    obtain ⟨F, hFZ, m, N, hNσ, hNrat, hNhull, Y, hY⟩ := horb.asymptotic_positivity
    refine ⟨integralIsometryToComplex hℂ Qint g • F, Set.mem_image_of_mem _ hFZ, m,
      fun j ↦ adRealEnd g (N j),
      fun j ↦ by rw [mem_adCone_iff, ← adRealEnd_mul, inv_mul_cancel, adRealEnd_one]; exact hNσ j,
      fun j ↦ by obtain ⟨Nℚ, hNℚ, hEq⟩ := hNrat j; dsimp only; rw [← hEq]
                 exact adRealEnd_realificationRatEnd g hNℚ,
      by rw [← hNhull, adCone_hull, ← Set.range_comp]; rfl, Y, fun y hy ↦ ?_⟩
    obtain ⟨hmem, D, hD⟩ := hY y hy
    let gℂ := integralIsometryToComplex hℂ Qint g
    have hsum_eq : (∑ j : Fin m, (Complex.I * (y j : ℂ)) •
        complexificationEnd hℂ (adRealEnd g (N j))) = (gℂ : Vℂ ≃ₗ[ℂ] Vℂ).conj
          (∑ j : Fin m, (Complex.I * (y j : ℂ)) • complexificationEnd hℂ (N j)) := by
      simp_rw [map_sum, map_smul, complexificationEnd_adRealEnd]; rfl
    have hmem' : (∑ j : Fin m, (Complex.I * (y j : ℂ)) •
        complexificationEnd hℂ (adRealEnd g (N j))) ∈ complexConeSpan hℂ (adCone g σ) := by
      rw [hsum_eq, complexConeSpan_adCone]; exact Submodule.mem_map_of_mem hmem
    refine ⟨hmem', g • D, ?_⟩
    rw [PeriodDomain.Point.toCompactDual_smul, hD, ← mul_smul]
    have hEq : expConeElem hℂ (horb.isNilpotentCone.adCone g) hmem' =
        gℂ * expConeElem hℂ horb.isNilpotentCone hmem * gℂ⁻¹ := by
      rw [expConeElem_eq_expIsometry, expConeElem_eq_expIsometry]
      exact (expIsometry_congr _ _ _ _ hsum_eq).trans (expIsometry_conj_gen gℂ
        (horb.isNilpotentCone.isNilpotent_of_mem_complexConeSpan hmem)
        (horb.isNilpotentCone.isSkewAdjoint_of_mem_complexConeSpan hmem))
    rw [hEq, mul_smul, mul_smul, inv_smul_smul, ← mul_smul]

/-- The **Kato–Usui space** `D_Ξ` of nilpotent orbits associated to a fan `Ξ`. -/
def katoUsuiSpace (hℂ : IsBaseChange ℂ ιℂ) (n : ℤ) (Qint : BilinForm ℤ V) (htype : HodgeType)
    (Ξ : Set (PointedCone ℝ (Realification V →ₗ[ℝ] Realification V))) :
    Set (PointedCone ℝ (Realification V →ₗ[ℝ] Realification V) ×
      Set (CompactDual.Point hℂ n Qint htype)) :=
  {p | p.1 ∈ Ξ ∧ IsNilpotentOrbit hℂ n Qint htype p.1 p.2}

@[simp, grind =]
theorem mem_katoUsuiSpace_iff {Ξ : Set (PointedCone ℝ (Realification V →ₗ[ℝ] Realification V))}
    {p : PointedCone ℝ (Realification V →ₗ[ℝ] Realification V) ×
      Set (CompactDual.Point hℂ n Qint htype)} :
    p ∈ katoUsuiSpace hℂ n Qint htype Ξ ↔ p.1 ∈ Ξ ∧ IsNilpotentOrbit hℂ n Qint htype p.1 p.2 :=
  by rfl

private lemma isNilpotentOrbit_bot_singleton (D : PeriodDomain.Point hℂ n Qint htype) :
    IsNilpotentOrbit hℂ n Qint htype ⊥ ({D.toCompactDual} : Set _) where
  isNilpotentCone := isNilpotentCone_bot Qint
  eq_expConeOrbit := by
    refine ⟨D.toCompactDual, ?_⟩; ext P
    rw [Set.mem_singleton_iff, mem_expConeOrbit_iff_of_isNilpotentCone (isNilpotentCone_bot Qint)]
    have hspan : complexConeSpan hℂ (⊥ : PointedCone ℝ _) = ⊥ := by
      rw [complexConeSpan_def, ← le_bot_iff]; refine Submodule.span_le.mpr ?_
      rintro _ ⟨N, hN, rfl⟩; rw [(Submodule.mem_bot (Nonneg ℝ)).mp hN, map_zero]; exact zero_mem _
    have h0 : ∀ u v, bilinForm hℂ Qint ((0 : Vℂ →ₗ[ℂ] Vℂ) u) v +
        bilinForm hℂ Qint u ((0 : Vℂ →ₗ[ℂ] Vℂ) v) = 0 := fun _ _ ↦ by simp
    refine ⟨fun hP ↦ ⟨0, zero_mem _, by
        subst hP; rw [expConeElem_eq_expIsometry, expIsometry_congr _ IsNilpotent.zero _ h0 rfl,
          expIsometry_zero, one_smul]⟩,
      fun ⟨X, hX, hP⟩ ↦ by
        rw [hP, expConeElem_eq_expIsometry,
          expIsometry_congr _ IsNilpotent.zero _ h0 ((Submodule.mem_bot ℂ).mp (hspan ▸ hX)),
          expIsometry_zero, one_smul]⟩
  griffiths N hN _ _ _ := by
    rw [(Submodule.mem_bot (Nonneg ℝ)).mp hN, map_zero, Submodule.map_zero]; exact bot_le
  asymptotic_positivity := by
    refine ⟨D.toCompactDual, Set.mem_singleton _, 0, Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0,
      by simp, 0, fun y _ ↦ ?_⟩
    have hsum0 : (∑ j : Fin 0, (Complex.I * (y j : ℂ)) • complexificationEnd hℂ (Fin.elim0 j)) =
        0 := Finset.sum_empty
    have h0 : ∀ u v, bilinForm hℂ Qint ((0 : Vℂ →ₗ[ℂ] Vℂ) u) v +
        bilinForm hℂ Qint u ((0 : Vℂ →ₗ[ℂ] Vℂ) v) = 0 := fun _ _ ↦ by simp
    refine ⟨hsum0 ▸ zero_mem _, D, ?_⟩
    rw [expConeElem_eq_expIsometry, expIsometry_congr _ IsNilpotent.zero _ h0 hsum0,
      expIsometry_zero, one_smul]

section ArithmeticQuotient
variable {Γ : Subgroup Qint.isometryGroup}
variable {Ξ : Set (PointedCone ℝ (Realification V →ₗ[ℝ] Realification V))}

/-- Left action of a `Ξ`-compatible arithmetic subgroup `Γ` on `katoUsuiSpace hℂ n Qint htype Ξ`. -/
@[instance_reducible]
noncomputable def katoUsuiMulAction (hcompat : IsCompatibleWithFan Qint Γ Ξ) :
    MulAction Γ (katoUsuiSpace hℂ n Qint htype Ξ) where
  smul γ p := ⟨(adCone γ.1 p.1.1, (integralIsometryToComplex hℂ Qint γ.1 • ·) '' p.1.2),
    ⟨hcompat γ.1 γ.2 p.1.1 p.2.1, p.2.2.smul γ.1⟩⟩
  one_smul p := Subtype.ext (Prod.ext (adCone_one p.1.1) (by
    change (integralIsometryToComplex hℂ Qint 1 • ·) '' p.1.2 = p.1.2; simp))
  mul_smul γ₁ γ₂ p := Subtype.ext (Prod.ext (adCone_mul γ₁.1 γ₂.1 p.1.1) (by
    change (integralIsometryToComplex hℂ Qint (γ₁.1 * γ₂.1) • ·) '' p.1.2 =
      (integralIsometryToComplex hℂ Qint γ₁.1 • ·) ''
        ((integralIsometryToComplex hℂ Qint γ₂.1 • ·) '' p.1.2)
    rw [← Set.image_comp]; congr 1; ext P; simp [map_mul, mul_smul]))

/-- The arithmetic quotient `Γ \ D_Ξ` of a Kato–Usui space by a compatible subgroup `Γ`. -/
abbrev katoUsuiQuotient (hℂ : IsBaseChange ℂ ιℂ) (n : ℤ) (Qint : BilinForm ℤ V) (htype : HodgeType)
    (Γ : Subgroup Qint.isometryGroup)
    (Ξ : Set (PointedCone ℝ (Realification V →ₗ[ℝ] Realification V)))
    (hcompat : IsCompatibleWithFan Qint Γ Ξ) : Type (max u v) :=
  @MulAction.orbitRel.Quotient Γ (katoUsuiSpace hℂ n Qint htype Ξ) _ (katoUsuiMulAction hcompat)

/-- Canonical quotient map `D_Ξ → Γ \ D_Ξ`. -/
noncomputable def katoUsuiQuotientMk (hcompat : IsCompatibleWithFan Qint Γ Ξ)
    (p : katoUsuiSpace hℂ n Qint htype Ξ) : katoUsuiQuotient hℂ n Qint htype Γ Ξ hcompat :=
  @Quotient.mk' _ (@MulAction.orbitRel Γ (katoUsuiSpace hℂ n Qint htype Ξ) _
    (katoUsuiMulAction hcompat)) p

/-- Two points of `D_Ξ` have the same image in `Γ \ D_Ξ` iff they lie in the same `Γ`-orbit. -/
theorem katoUsuiQuotientMk_eq_iff (hcompat : IsCompatibleWithFan Qint Γ Ξ)
    (p₁ p₂ : katoUsuiSpace hℂ n Qint htype Ξ) :
    katoUsuiQuotientMk hcompat p₁ = katoUsuiQuotientMk hcompat p₂ ↔
      ∃ γ ∈ Γ, adCone γ p₁.1.1 = p₂.1.1 ∧
        (integralIsometryToComplex hℂ Qint γ • ·) '' p₁.1.2 = p₂.1.2 := by
  let _ : MulAction Γ (katoUsuiSpace hℂ n Qint htype Ξ) := katoUsuiMulAction hcompat
  rw [katoUsuiQuotientMk, katoUsuiQuotientMk, Quotient.eq']
  change (∃ γ : Γ, γ • p₂ = p₁) ↔ _
  refine ⟨fun ⟨γ, hγ⟩ ↦ ?_, fun ⟨γ, hγ, hcone, horb⟩ ↦ ?_⟩
  · have h1 : adCone γ.1 p₂.1.1 = p₁.1.1 := congrArg (fun q ↦ q.1.1) hγ
    have h2 : (integralIsometryToComplex hℂ Qint γ.1 • ·) '' p₂.1.2 = p₁.1.2 :=
      congrArg (fun q ↦ q.1.2) hγ
    refine ⟨γ.1⁻¹, Γ.inv_mem γ.2, by rw [← h1, ← adCone_mul, inv_mul_cancel, adCone_one], ?_⟩
    rw [← h2, ← Set.image_comp]; convert Set.image_id p₂.1.2 using 2; ext P; simp [← mul_smul]
  · refine ⟨⟨γ⁻¹, Γ.inv_mem hγ⟩, Subtype.ext (Prod.ext
      (by change adCone γ⁻¹ p₂.1.1 = p₁.1.1; rw [← hcone, ← adCone_mul, inv_mul_cancel, adCone_one])
      (by change (integralIsometryToComplex hℂ Qint γ⁻¹ • ·) '' p₂.1.2 = p₁.1.2
          rw [← horb, ← Set.image_comp]; convert Set.image_id p₁.1.2 using 2
          ext P; simp [← mul_smul]))⟩
end ArithmeticQuotient
end WithLatticeFinite

/-! #### Rank-One `ℂ`-Torsor `E_σ` -/

section RankOneTorsor
variable {N : Realification V →ₗ[ℝ] Realification V}

/-- One-parameter complex exponential subgroup `z ↦ exp(z N_ℂ)` in `Aut(Vℂ, Q_ℂ)`. -/
noncomputable def expComplexRay (hℂ : IsBaseChange ℂ ιℂ) (hN_nil : IsNilpotent N)
    (hN_skew : ∀ u v, (Qint.baseChange ℝ) (N u) v + (Qint.baseChange ℝ) u (N v) = 0) (z : ℂ) :
    (bilinForm hℂ Qint).isometryGroup :=
  expIsometry ((complexificationEnd_isNilpotent hℂ hN_nil).smul z) (fun u v ↦ by
    have hmem : N ∈ (Qint.baseChange ℝ).skewAdjointSubmodule :=
      (LinearMap.mem_skewAdjointSubmodule N).mpr fun a b ↦ by
        simpa using eq_neg_of_add_eq_zero_left (hN_skew a b)
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, ← mul_add,
      complexificationEnd_skewAdjoint hℂ hmem u v, mul_zero])

variable {hN_nil : IsNilpotent N}
variable {hN_skew : ∀ u v, (Qint.baseChange ℝ) (N u) v + (Qint.baseChange ℝ) u (N v) = 0}
variable {γ : Qint.isometryGroup}

/-- Underlying linear endomorphism of `expComplexRay` equals `IsNilpotent.exp (z • N_ℂ)`. -/
theorem expComplexRay_eq_exp [Module ℚ (Module.End ℂ Vℂ)] (z : ℂ) :
    ((expComplexRay hℂ hN_nil hN_skew z : Vℂ ≃ₗ[ℂ] Vℂ) : Module.End ℂ Vℂ) =
      IsNilpotent.exp (z • complexificationEnd hℂ N) := by
  rw [expComplexRay, expIsometry_eq_exp]

/-- Finite power-series expansion of `expComplexRay` without an ambient `Module ℚ` instance. -/
theorem expComplexRay_eq_sum (z : ℂ) {k : ℕ}
    (hk : (z • complexificationEnd hℂ N) ^ k = 0) :
    ((expComplexRay hℂ hN_nil hN_skew z : Vℂ ≃ₗ[ℂ] Vℂ) : Module.End ℂ Vℂ) =
      ∑ i ∈ Finset.range k,
        (algebraMap ℚ ℂ (Nat.factorial i : ℚ)⁻¹) • ((z • complexificationEnd hℂ N) ^ i) := by
  rw [expComplexRay, expIsometry_eq_sum _ _ hk]

@[simp] theorem expComplexRay_zero : expComplexRay hℂ hN_nil hN_skew 0 = 1 :=
  (expIsometry_congr _ IsNilpotent.zero _ _ (zero_smul ℂ _)).trans (expIsometry_zero _)

theorem expComplexRay_add (z₁ z₂ : ℂ) :
    expComplexRay hℂ hN_nil hN_skew (z₁ + z₂) =
      expComplexRay hℂ hN_nil hN_skew z₁ * expComplexRay hℂ hN_nil hN_skew z₂ := by
  rw [expComplexRay, expComplexRay, expComplexRay,
    ← expIsometry_add (((Commute.refl _).smul_left z₁).smul_right z₂)]
  exact expIsometry_congr _ _ _ _ (add_smul z₁ z₂ _)

theorem expComplexRay_neg (z : ℂ) :
    expComplexRay hℂ hN_nil hN_skew (-z) = (expComplexRay hℂ hN_nil hN_skew z)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← expComplexRay_add, neg_add_cancel, expComplexRay_zero]

private lemma expComplexRay_intCast (k : ℤ) :
    expComplexRay hℂ hN_nil hN_skew (k : ℂ) = (expComplexRay hℂ hN_nil hN_skew 1) ^ k := by
  have hnat : ∀ m : ℕ, expComplexRay hℂ hN_nil hN_skew (m : ℂ) =
      (expComplexRay hℂ hN_nil hN_skew 1) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, expComplexRay_add, ih, pow_succ]
  rcases k with m | m
  · simpa using hnat m
  · rw [Int.cast_negSucc, zpow_negSucc, expComplexRay_neg, hnat]

private lemma integralIsometryToComplex_zpow
    (hγ : expIsometry hN_nil hN_skew = BilinForm.isometryGroupBaseChange ℝ Qint γ) (k : ℤ) :
    integralIsometryToComplex hℂ Qint (γ ^ k) = expComplexRay hℂ hN_nil hN_skew (k : ℂ) := by
  rw [map_zpow, expComplexRay_intCast]; congr 1
  have ⟨m, hm⟩ := hN_nil
  have hmℂ : ((1 : ℂ) • complexificationEnd hℂ N) ^ m = 0 := by
    rw [one_smul, ← complexificationEnd_pow, hm, map_zero]
  rw [← realIsometryToComplex_isometryGroupBaseChange, ← hγ]
  ext1; refine LinearEquiv.toLinearMap_injective (LinearMap.ext fun u ↦ ?_)
  suffices ∀ w : ℂ ⊗[ℝ] Realification V,
      (realIsometryToComplex hℂ Qint (expIsometry hN_nil hN_skew) : Vℂ ≃ₗ[ℂ] Vℂ)
          (realificationComplexEquiv hℂ w) =
        (expComplexRay hℂ hN_nil hN_skew 1 : Vℂ ≃ₗ[ℂ] Vℂ) (realificationComplexEquiv hℂ w) by
    change (realIsometryToComplex hℂ Qint (expIsometry hN_nil hN_skew) : Vℂ ≃ₗ[ℂ] Vℂ) u =
      (expComplexRay hℂ hN_nil hN_skew 1 : Vℂ ≃ₗ[ℂ] Vℂ) u
    simpa only [LinearEquiv.apply_symm_apply] using this ((realificationComplexEquiv hℂ).symm u)
  intro w; induction w using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | tmul z y =>
    rw [show realificationComplexEquiv hℂ (z ⊗ₜ[ℝ] y) =
        z • realificationComplexEquiv hℂ (1 ⊗ₜ[ℝ] y) by
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      LinearEquiv.map_smul, LinearEquiv.map_smul]; congr 1
    rw [realIsometryToComplex_apply_one_tmul, expIsometry_apply_eq_sum hN_nil hN_skew hm,
      expComplexRay, expIsometry_apply_eq_sum _ _ hmℂ, TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_smul, ← complexificationEnd_pow, complexificationEnd_apply_one_tmul,
      TensorProduct.tmul_smul, ← LinearEquiv.coe_toLinearMap, LinearMap.map_smul_of_tower]
    change ((algebraMap ℚ ℝ (i.factorial : ℚ)⁻¹ : ℝ) : ℂ) •
        realificationComplexEquiv hℂ (1 ⊗ₜ[ℝ] (N ^ i) y) =
      (algebraMap ℚ ℂ (i.factorial : ℚ)⁻¹) • realificationComplexEquiv hℂ (1 ⊗ₜ[ℝ] (N ^ i) y)
    simp

/-- The cyclic subgroup `⟨γ⟩` generated by `γ = exp(N)` is compatible with `rayFan N`. -/
theorem isCompatibleWithFan_zpowers_rayFan
    (hγ : expIsometry hN_nil hN_skew = BilinForm.isometryGroupBaseChange ℝ Qint γ) :
    IsCompatibleWithFan Qint (Subgroup.zpowers γ) (rayFan N) := by
  have hfix1 : adRealEnd γ N = N := by
    have ⟨k, hk⟩ := hN_nil
    let gℝ := BilinForm.isometryGroupBaseChange ℝ Qint γ
    have hcomm : ∀ x : Realification V, (gℝ : Realification V ≃ₗ[ℝ] Realification V) (N x) =
        N ((gℝ : Realification V ≃ₗ[ℝ] Realification V) x) := fun x ↦ by
      rw [show (gℝ : Realification V ≃ₗ[ℝ] Realification V) =
          (expIsometry hN_nil hN_skew : Realification V ≃ₗ[ℝ] Realification V) from
            congrArg Subtype.val hγ.symm,
        expIsometry_apply_eq_sum hN_nil hN_skew hk,
        expIsometry_apply_eq_sum hN_nil hN_skew hk, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul]; congr 1; change (N ^ i * N) x = (N * N ^ i) x; rw [Commute.pow_self N i]
    refine LinearMap.ext fun x ↦ ?_
    rw [adRealEnd_def, LinearEquiv.conj_apply]
    change (gℝ : Realification V ≃ₗ[ℝ] _) (N ((gℝ : Realification V ≃ₗ[ℝ] _).symm x)) = N x
    rw [hcomm, LinearEquiv.apply_symm_apply]
  have hfix_inv : adRealEnd γ⁻¹ N = N := by
    conv_lhs => rw [← hfix1]
    rw [← adRealEnd_mul, inv_mul_cancel, adRealEnd_one]
  have hpow : ∀ (a : Qint.isometryGroup), adRealEnd a N = N → ∀ m : ℕ, adRealEnd (a ^ m) N = N :=
    fun a ha m ↦ by induction m with
      | zero => rw [pow_zero]; exact adRealEnd_one N
      | succ m ih => rw [pow_succ', adRealEnd_mul, ih, ha]
  intro g hg σ hσ; obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  have hfix : adRealEnd (γ ^ k) N = N := by
    rcases k with m | m
    · simpa using hpow γ hfix1 m
    · rw [zpow_negSucc, ← inv_pow]; exact hpow γ⁻¹ hfix_inv (m + 1)
  rcases (mem_rayFan_iff N σ).mp hσ with rfl | rfl
  · exact Or.inl (adCone_bot _)
  · exact Or.inr (by rw [adCone_hull_singleton, hfix]; rfl)

/-- The cyclic subgroup `⟨γ⟩` generated by `γ = exp(N)` is strongly compatible with `rayFan N`. -/
theorem isStronglyCompatibleWithFan_zpowers_rayFan
    (hγ : expIsometry hN_nil hN_skew = BilinForm.isometryGroupBaseChange ℝ Qint γ) :
    IsStronglyCompatibleWithFan Qint (Subgroup.zpowers γ) (rayFan N) where
  compatible := isCompatibleWithFan_zpowers_rayFan hγ
  generated_by_log σ hσ := by
    rcases (mem_rayFan_iff N σ).mp hσ with rfl | rfl
    · exact bot_eq_hull_coneLogSet _
    · exact le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (PointedCone.subset_hull ⟨PointedCone.subset_hull rfl, hN_nil, hN_skew, γ,
          Subgroup.mem_zpowers γ, hγ⟩))) (Submodule.span_le.mpr fun _ hM ↦ hM.1)

/-- Additive `ℂ`-action `z · (s, F) = (exp(2πi z) s, exp(-z N_ℂ) • F)` on `ℂ × \check{D}`. -/
noncomputable def katoUsuiTorsorAction (hN_nil : IsNilpotent N)
    (hN_skew : ∀ u v, (Qint.baseChange ℝ) (N u) v + (Qint.baseChange ℝ) u (N v) = 0)
    (z : ℂ) (p : ℂ × CompactDual.Point hℂ n Qint htype) :
    ℂ × CompactDual.Point hℂ n Qint htype :=
  (Complex.exp (2 * Real.pi * Complex.I * z) * p.1, expComplexRay hℂ hN_nil hN_skew (-z) • p.2)

@[simp, grind =]
theorem katoUsuiTorsorAction_fst (z : ℂ) (p : ℂ × CompactDual.Point hℂ n Qint htype) :
    (katoUsuiTorsorAction hN_nil hN_skew z p).1 =
      Complex.exp (2 * Real.pi * Complex.I * z) * p.1 := by rfl

@[simp, grind =]
theorem katoUsuiTorsorAction_snd (z : ℂ) (p : ℂ × CompactDual.Point hℂ n Qint htype) :
    (katoUsuiTorsorAction hN_nil hN_skew z p).2 =
      expComplexRay hℂ hN_nil hN_skew (-z) • p.2 := by rfl

@[simp] theorem katoUsuiTorsorAction_zero (p : ℂ × CompactDual.Point hℂ n Qint htype) :
    katoUsuiTorsorAction hN_nil hN_skew 0 p = p := by ext <;> simp

theorem katoUsuiTorsorAction_add (z₁ z₂ : ℂ) (p : ℂ × CompactDual.Point hℂ n Qint htype) :
    katoUsuiTorsorAction hN_nil hN_skew (z₁ + z₂) p =
      katoUsuiTorsorAction hN_nil hN_skew z₁ (katoUsuiTorsorAction hN_nil hN_skew z₂ p) :=
  Prod.ext (by simp only [katoUsuiTorsorAction_fst, mul_add, Complex.exp_add, mul_assoc])
    (by simp only [katoUsuiTorsorAction_snd, neg_add, expComplexRay_add, mul_smul])

private lemma twoPiI_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

private lemma mem_complexConeSpan_ray_iff (hℂ : IsBaseChange ℂ ιℂ)
    (N : Realification V →ₗ[ℝ] Realification V) (X : Vℂ →ₗ[ℂ] Vℂ) :
    X ∈ complexConeSpan hℂ (ℝ ∙₊ N) ↔ ∃ c : ℂ, c • complexificationEnd hℂ N = X := by
  have hle : complexConeSpan hℂ (ℝ ∙₊ N) = Submodule.span ℂ {complexificationEnd hℂ N} := by
    rw [complexConeSpan_def]
    refine le_antisymm (Submodule.span_le.mpr ?_)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.subset_span ⟨N, PointedCone.subset_hull rfl, rfl⟩)))
    rintro _ ⟨M, hM, rfl⟩; obtain ⟨r, _, rfl⟩ := PointedCone.mem_hull_singleton.mp hM
    exact Submodule.mem_span_singleton.mpr ⟨(r : ℂ), by simp [map_smul, Complex.coe_smul]⟩
  rw [hle, Submodule.mem_span_singleton]

private lemma expConeElem_ray_eq_expComplexRay (hN_nil : IsNilpotent N)
    (hN_skew : ∀ u v, (Qint.baseChange ℝ) (N u) v + (Qint.baseChange ℝ) u (N v) = 0)
    (hcone : IsNilpotentCone Qint (ℝ ∙₊ N)) (z : ℂ)
    (hmem : z • complexificationEnd hℂ N ∈ complexConeSpan hℂ (ℝ ∙₊ N)) :
    expConeElem hℂ hcone hmem = expComplexRay hℂ hN_nil hN_skew z := by
  rw [expConeElem_eq_expIsometry, expComplexRay]

private lemma expComplexRay_mem_expConeOrbit (hN_nil : IsNilpotent N)
    (hN_skew : ∀ u v, (Qint.baseChange ℝ) (N u) v + (Qint.baseChange ℝ) u (N v) = 0)
    (hcone : IsNilpotentCone Qint (ℝ ∙₊ N)) (z : ℂ) (F : CompactDual.Point hℂ n Qint htype) :
    expComplexRay hℂ hN_nil hN_skew z • F ∈ expConeOrbit hℂ (ℝ ∙₊ N) F := by
  have hmem := (mem_complexConeSpan_ray_iff hℂ N _).mpr ⟨z, rfl⟩
  rw [mem_expConeOrbit_iff_of_isNilpotentCone hcone]
  exact ⟨_, hmem, by rw [expConeElem_ray_eq_expComplexRay hN_nil hN_skew hcone z hmem]⟩

/-- Exact stabilizer characterization of `katoUsuiTorsorAction` at `(s, F)` with `s ≠ 0`. -/
theorem katoUsuiTorsorAction_eq_self_iff_of_ne_zero
    (hγ : expIsometry hN_nil hN_skew = BilinForm.isometryGroupBaseChange ℝ Qint γ)
    {z s : ℂ} (hs : s ≠ 0) (F : CompactDual.Point hℂ n Qint htype) :
    katoUsuiTorsorAction hN_nil hN_skew z (s, F) = (s, F) ↔
      ∃ k : ℤ, z = (k : ℂ) ∧ integralIsometryToComplex hℂ Qint (γ ^ k) • F = F := by
  refine ⟨fun heq ↦ ?_, fun ⟨k, hzk, hfix⟩ ↦ ?_⟩
  · have h1 : Complex.exp (2 * Real.pi * Complex.I * z) = 1 :=
      mul_right_cancel₀ hs (by simpa [katoUsuiTorsorAction_fst] using congrArg Prod.fst heq)
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
    have hz : z = (k : ℂ) := mul_left_cancel₀ twoPiI_ne_zero (by linear_combination hk)
    refine ⟨k, hz, ?_⟩
    have h2 : expComplexRay hℂ hN_nil hN_skew (-z) • F = F := congrArg Prod.snd heq
    rw [hz, expComplexRay_neg, ← integralIsometryToComplex_zpow hγ k] at h2
    have h3 := (congrArg (fun Q ↦ integralIsometryToComplex hℂ Qint (γ ^ k) • Q) h2).symm
    simpa [← mul_smul] using h3
  · subst hzk
    refine Prod.ext (by rw [katoUsuiTorsorAction_fst, mul_comm (2 * (Real.pi : ℂ) * Complex.I),
      Complex.exp_int_mul_two_pi_mul_I, one_mul]) ?_
    rw [katoUsuiTorsorAction_snd, expComplexRay_neg, ← integralIsometryToComplex_zpow hγ k]
    simpa [← mul_smul] using
      (congrArg (fun Q ↦ (integralIsometryToComplex hℂ Qint (γ ^ k))⁻¹ • Q) hfix).symm

section TorsorModel
variable [Module.Free ℤ V] [Module.Finite ℤ V]

/-- The rank-one Kato–Usui `ℂ`-torsor model `E_σ ⊆ ℂ × \check{D}` for a nilpotent ray
`σ = ℝ ∙₊ N`. -/
def katoUsuiTorsor (hℂ : IsBaseChange ℂ ιℂ) (n : ℤ) (Qint : BilinForm ℤ V) (htype : HodgeType)
    (hN_nil : IsNilpotent N)
    (hN_skew : ∀ u v, (Qint.baseChange ℝ) (N u) v + (Qint.baseChange ℝ) u (N v) = 0) :
    Set (ℂ × CompactDual.Point hℂ n Qint htype) :=
  {p | (p.1 ≠ 0 →
      expComplexRay hℂ hN_nil hN_skew (Complex.log p.1 / (2 * Real.pi * Complex.I)) • p.2 ∈
        Set.range (PeriodDomain.Point.toCompactDual (hℂ := hℂ) (n := n) (Qint := Qint)
          (htype := htype))) ∧
    (p.1 = 0 → IsNilpotentOrbit hℂ n Qint htype (ℝ ∙₊ N) (expConeOrbit hℂ (ℝ ∙₊ N) p.2))}

@[simp, grind =]
theorem mem_katoUsuiTorsor_iff (p : ℂ × CompactDual.Point hℂ n Qint htype) :
    p ∈ katoUsuiTorsor hℂ n Qint htype hN_nil hN_skew ↔
      (p.1 ≠ 0 →
        expComplexRay hℂ hN_nil hN_skew (Complex.log p.1 / (2 * Real.pi * Complex.I)) • p.2 ∈
          Set.range (PeriodDomain.Point.toCompactDual (hℂ := hℂ) (n := n) (Qint := Qint)
            (htype := htype))) ∧
      (p.1 = 0 → IsNilpotentOrbit hℂ n Qint htype (ℝ ∙₊ N) (expConeOrbit hℂ (ℝ ∙₊ N) p.2)) := by rfl

private lemma log_exp_twoPiI_mul_exists_int {s : ℂ} (hs : s ≠ 0) (z : ℂ) :
    ∃ k : ℤ, Complex.log (Complex.exp (2 * Real.pi * Complex.I * z) * s) /
        (2 * Real.pi * Complex.I) = z + Complex.log s / (2 * Real.pi * Complex.I) + (k : ℂ) := by
  have hs' := mul_ne_zero (Complex.exp_ne_zero (2 * Real.pi * Complex.I * z)) hs
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (show Complex.exp (Complex.log (Complex.exp (2 * Real.pi * Complex.I * z) * s)) =
      Complex.exp (2 * Real.pi * Complex.I * z + Complex.log s) by
      rw [Complex.exp_log hs', Complex.exp_add, Complex.exp_log hs])
  have hpi := twoPiI_ne_zero; exact ⟨k, by rw [hk]; field_simp⟩

/-- The additive `ℂ`-action preserves `katoUsuiTorsor` whenever `exp(N)` is an integral isometry. -/
theorem katoUsuiTorsorAction_mem
    (hγ : expIsometry hN_nil hN_skew = BilinForm.isometryGroupBaseChange ℝ Qint γ) (z : ℂ)
    {p : ℂ × CompactDual.Point hℂ n Qint htype}
    (hp : p ∈ katoUsuiTorsor hℂ n Qint htype hN_nil hN_skew) :
    katoUsuiTorsorAction hN_nil hN_skew z p ∈ katoUsuiTorsor hℂ n Qint htype hN_nil hN_skew := by
  refine ⟨fun hs' ↦ ?_, fun hs0 ↦ ?_⟩
  · have hs : p.1 ≠ 0 := fun h0 ↦ hs' (by simp [h0])
    obtain ⟨D, hD⟩ := hp.1 hs; obtain ⟨k, hk⟩ := log_exp_twoPiI_mul_exists_int hs z
    refine ⟨γ ^ k • D, ?_⟩
    rw [PeriodDomain.Point.toCompactDual_smul, hD, integralIsometryToComplex_zpow hγ k,
      katoUsuiTorsorAction_fst, katoUsuiTorsorAction_snd, hk, ← mul_smul, ← mul_smul,
      ← expComplexRay_add, ← expComplexRay_add]
    congr 2; ring
  · have horb := hp.2 ((mul_eq_zero.mp hs0).resolve_left (Complex.exp_ne_zero _))
    simpa [katoUsuiTorsorAction_snd, expConeOrbit_eq_of_mem horb.isNilpotentCone
      (expComplexRay_mem_expConeOrbit hN_nil hN_skew horb.isNilpotentCone (-z) p.2)] using horb

/-- Canonical projection `E_σ → Γ(σ)^gp \ D_σ` from the rank-one `ℂ`-torsor onto the arithmetic
quotient of `D_σ` by `⟨exp(N)⟩`. -/
noncomputable def katoUsuiTorsorProj
    (hγ : expIsometry hN_nil hN_skew = BilinForm.isometryGroupBaseChange ℝ Qint γ)
    (p : katoUsuiTorsor hℂ n Qint htype hN_nil hN_skew) :
    katoUsuiQuotient hℂ n Qint htype (Subgroup.zpowers γ) (rayFan N)
      (isCompatibleWithFan_zpowers_rayFan hγ) := by
  classical
  exact if hs : p.1.1 = 0 then
    katoUsuiQuotientMk (isCompatibleWithFan_zpowers_rayFan hγ)
      ⟨(ℝ ∙₊ N, expConeOrbit hℂ (ℝ ∙₊ N) p.1.2), Or.inr rfl, p.2.2 hs⟩
  else
    katoUsuiQuotientMk (isCompatibleWithFan_zpowers_rayFan hγ)
      ⟨(⊥, Set.singleton (expComplexRay hℂ hN_nil hN_skew
          (Complex.log p.1.1 / (2 * Real.pi * Complex.I)) • p.1.2)),
        Or.inl rfl, let ⟨D, hD⟩ := p.2.1 hs; hD ▸ isNilpotentOrbit_bot_singleton D⟩

/-- The torsor projection `katoUsuiTorsorProj` is invariant under `katoUsuiTorsorAction`. -/
theorem katoUsuiTorsorProj_action
    (hγ : expIsometry hN_nil hN_skew = BilinForm.isometryGroupBaseChange ℝ Qint γ) (z : ℂ)
    (p : katoUsuiTorsor hℂ n Qint htype hN_nil hN_skew) :
    katoUsuiTorsorProj hγ ⟨katoUsuiTorsorAction hN_nil hN_skew z p.1,
      katoUsuiTorsorAction_mem hγ z p.2⟩ = katoUsuiTorsorProj hγ p := by
  classical
  by_cases hs : p.1.1 = 0
  · have hs' : (katoUsuiTorsorAction hN_nil hN_skew z p.1).1 = 0 := by simp [hs]
    simp only [katoUsuiTorsorProj, dite_eq_left hs', dite_eq_left hs]
    rw [katoUsuiQuotientMk_eq_iff]; refine ⟨1, Subgroup.one_mem _, adCone_one _, ?_⟩
    simpa [katoUsuiTorsorAction_snd] using expConeOrbit_eq_of_mem (p.2.2 hs).isNilpotentCone
      (expComplexRay_mem_expConeOrbit hN_nil hN_skew (p.2.2 hs).isNilpotentCone (-z) p.1.2)
  · have hs' : (katoUsuiTorsorAction hN_nil hN_skew z p.1).1 ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) hs
    simp only [katoUsuiTorsorProj, dite_eq_right hs', dite_eq_right hs]
    rw [katoUsuiQuotientMk_eq_iff]; obtain ⟨k, hk⟩ := log_exp_twoPiI_mul_exists_int hs z
    refine ⟨γ ^ (-k), Subgroup.zpow_mem _ (Subgroup.mem_zpowers γ) (-k), adCone_bot _, ?_⟩
    change (integralIsometryToComplex hℂ Qint (γ ^ (-k)) • ·) ''
        {expComplexRay hℂ hN_nil hN_skew _ • _} = {_}
    rw [Set.image_singleton, Set.singleton_eq_singleton_iff, integralIsometryToComplex_zpow hγ,
      katoUsuiTorsorAction_fst, katoUsuiTorsorAction_snd, hk, ← mul_smul, ← mul_smul,
      ← expComplexRay_add, ← expComplexRay_add]
    congr 2; push_cast; ring

/-- **Exact fibers of the rank-one torsor projection**: for `N ≠ 0`, two points of `E_σ` have the
same image in `Γ(σ)^gp \ D_σ` if and only if they lie in the same `ℂ`-orbit. -/
theorem katoUsuiTorsorProj_eq_iff (hN_ne : N ≠ 0)
    (hγ : expIsometry hN_nil hN_skew = BilinForm.isometryGroupBaseChange ℝ Qint γ)
    (p₁ p₂ : katoUsuiTorsor hℂ n Qint htype hN_nil hN_skew) :
    katoUsuiTorsorProj hγ p₁ = katoUsuiTorsorProj hγ p₂ ↔
      ∃ z : ℂ, katoUsuiTorsorAction hN_nil hN_skew z p₁.1 = p₂.1 := by
  classical
  refine ⟨fun hproj ↦ ?_, fun ⟨z, hz⟩ ↦ (katoUsuiTorsorProj_action hγ z p₁).symm.trans
    (congrArg (katoUsuiTorsorProj hγ) (Subtype.ext hz :
      (⟨katoUsuiTorsorAction hN_nil hN_skew z p₁.1, katoUsuiTorsorAction_mem hγ z p₁.2⟩ :
        katoUsuiTorsor hℂ n Qint htype hN_nil hN_skew) = p₂))⟩
  have hray_ne : (ℝ ∙₊ N) ≠ ⊥ := fun h0 ↦ hN_ne ((Submodule.mem_bot _).mp
    (h0 ▸ PointedCone.subset_hull (Set.mem_singleton N)))
  by_cases hs₁ : p₁.1.1 = 0 <;> by_cases hs₂ : p₂.1.1 = 0
  · simp only [katoUsuiTorsorProj, dite_eq_left hs₁, dite_eq_left hs₂] at hproj
    obtain ⟨g, hg, _, horb⟩ := (katoUsuiQuotientMk_eq_iff ..).mp hproj
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg; dsimp only at horb
    obtain ⟨X, hX, hXeq⟩ := (mem_expConeOrbit_iff_of_isNilpotentCone
      (p₂.2.2 hs₂).isNilpotentCone).mp
      (horb ▸ Set.mem_image_of_mem _ (self_mem_expConeOrbit hℂ (ℝ ∙₊ N) p₁.1.2))
    obtain ⟨c, rfl⟩ := (mem_complexConeSpan_ray_iff hℂ N X).mp hX
    refine ⟨c - (k : ℂ), Prod.ext (by simp [hs₁, hs₂]) ?_⟩
    rw [expConeElem_ray_eq_expComplexRay hN_nil hN_skew,
      integralIsometryToComplex_zpow hγ k] at hXeq
    have hinv := congrArg (fun Q ↦ expComplexRay hℂ hN_nil hN_skew (-c) • Q) hXeq
    rw [← mul_smul, ← mul_smul, ← expComplexRay_add, ← expComplexRay_add, neg_add_cancel,
      expComplexRay_zero, one_smul] at hinv
    simpa [katoUsuiTorsorAction_snd, neg_sub, sub_eq_neg_add] using hinv
  · simp only [katoUsuiTorsorProj, dite_eq_left hs₁, dite_eq_right hs₂] at hproj
    obtain ⟨g, _, hcone, _⟩ := (katoUsuiQuotientMk_eq_iff ..).mp hproj; dsimp only at hcone
    exact (hray_ne (by rw [← adCone_one (ℝ ∙₊ N), ← inv_mul_cancel g, adCone_mul, hcone,
      adCone_bot])).elim
  · simp only [katoUsuiTorsorProj, dite_eq_right hs₁, dite_eq_left hs₂] at hproj
    obtain ⟨g, _, hcone, _⟩ := (katoUsuiQuotientMk_eq_iff ..).mp hproj
    dsimp only at hcone; rw [adCone_bot] at hcone; exact (hray_ne hcone.symm).elim
  · simp only [katoUsuiTorsorProj, dite_eq_right hs₁, dite_eq_right hs₂] at hproj
    obtain ⟨g, hg, _, horb⟩ := (katoUsuiQuotientMk_eq_iff ..).mp hproj
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg; dsimp only at horb
    change (integralIsometryToComplex hℂ Qint (γ ^ k) • ·) '' {_} = {_} at horb
    rw [Set.image_singleton, Set.singleton_eq_singleton_iff,
      integralIsometryToComplex_zpow hγ k] at horb
    let z : ℂ := (Complex.log p₂.1.1 - Complex.log p₁.1.1) / (2 * Real.pi * Complex.I) - (k : ℂ)
    refine ⟨z, Prod.ext ?_ ?_⟩
    · have hpi := twoPiI_ne_zero
      have harg : 2 * Real.pi * Complex.I * z =
          Complex.log p₂.1.1 - Complex.log p₁.1.1 + (-k : ℤ) * (2 * Real.pi * Complex.I) := by
        dsimp only [z]; push_cast; field_simp; ring
      rw [katoUsuiTorsorAction_fst, harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
        mul_one, Complex.exp_sub, Complex.exp_log hs₂, Complex.exp_log hs₁, div_mul_cancel₀ _ hs₁]
    · have hinv := congrArg (fun Q ↦
        expComplexRay hℂ hN_nil hN_skew (-(Complex.log p₂.1.1 / (2 * Real.pi * Complex.I))) • Q)
          horb
      rw [← mul_smul, ← mul_smul, ← mul_smul, ← expComplexRay_add, ← expComplexRay_add,
        ← expComplexRay_add, neg_add_cancel, expComplexRay_zero, one_smul] at hinv
      rw [katoUsuiTorsorAction_snd, ← hinv]; congr 2; dsimp only [z]; ring

/-- **Local section injectivity criterion**: if `u ↦ (s u, ψ u)` into `E_σ` is injective on `U`
and its `ℂ`-orbits meet its image on `U` only at `z = 0`, then the induced map into
`Γ(σ)^gp \ D_σ` is injective on `U`. -/
theorem injOn_katoUsuiTorsorProj_of_transverse (hN_ne : N ≠ 0)
    (hγ : expIsometry hN_nil hN_skew = BilinForm.isometryGroupBaseChange ℝ Qint γ)
    {α : Type*} {U : Set α} (s : α → ℂ) (ψ : α → CompactDual.Point hℂ n Qint htype)
    (hmem : ∀ u, (s u, ψ u) ∈ katoUsuiTorsor hℂ n Qint htype hN_nil hN_skew)
    (hinj : Set.InjOn (fun u ↦ (s u, ψ u)) U)
    (htrans : ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ z : ℂ,
      katoUsuiTorsorAction hN_nil hN_skew z (s u₁, ψ u₁) = (s u₂, ψ u₂) → z = 0) :
    Set.InjOn (fun u ↦ katoUsuiTorsorProj hγ ⟨(s u, ψ u), hmem u⟩) U := fun u₁ hu₁ u₂ hu₂ hproj ↦ by
  obtain ⟨z, hz⟩ := (katoUsuiTorsorProj_eq_iff hN_ne hγ
    ⟨(s u₁, ψ u₁), hmem u₁⟩ ⟨(s u₂, ψ u₂), hmem u₂⟩).mp hproj
  rw [htrans u₁ hu₁ u₂ hu₂ z hz, katoUsuiTorsorAction_zero] at hz
  exact hinj hu₁ hu₂ hz

end TorsorModel
end RankOneTorsor
end KatoUsuiSpaces
end TauCeti.Hodge

/-! ### 3. Pure-Topological Compact-Hausdorff Degree-One Covering Criterion -/

namespace IsCoveringMapOn
section CoveringDegreeOne
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Singleton-fiber local openness**: if `f : X → Y` is continuous from compact `X` to Hausdorff
`Y`, and injective on an open neighborhood `U ∋ p` with `f ⁻¹' {f p} = {p}`, then
`W := (f '' Uᶜ)ᶜ` is an open neighborhood of `f p` over which every point of `Set.range f` has a
unique preimage. -/
theorem exists_isOpen_unique_fiber_of_singleton_fiber [CompactSpace X] [T2Space Y]
    {f : X → Y} (hf : Continuous f) {p : X} {U : Set X} (hU : IsOpen U) (hpU : p ∈ U)
    (hfiber : f ⁻¹' {f p} = {p}) (hinj : Set.InjOn f U) :
    ∃ W : Set Y, IsOpen W ∧ f p ∈ W ∧ ∀ y ∈ W ∩ Set.range f, ∃! x : X, f x = y := by
  refine ⟨(f '' Uᶜ)ᶜ, (hf.isClosedMap _ hU.isClosed_compl).isOpen_compl,
    fun ⟨x, hxUc, hfx⟩ ↦ by
      have hxmem : x ∈ f ⁻¹' {f p} := hfx
      rw [hfiber, Set.mem_singleton_iff] at hxmem; exact hxUc (hxmem ▸ hpU), ?_⟩
  rintro y ⟨hyNot, ⟨x, rfl⟩⟩
  have hxU : x ∈ U := by_contra fun hxNot ↦ hyNot ⟨x, hxNot, rfl⟩
  exact ⟨x, rfl, fun x' hx' ↦ hinj (by_contra fun hx'Not ↦ hyNot ⟨x', hx'Not, hx'⟩) hxU hx'⟩

private lemma existsUnique_iff_of_isEvenlyCovered {f : X → Y} {y : Y}
    (heven : IsEvenlyCovered f y (f ⁻¹' {y})) :
    ∃ O : Set Y, IsOpen O ∧ y ∈ O ∧ ∀ z ∈ O, (∃! x : X, f x = z) ↔ (∃! x : X, f x = y) := by
  obtain ⟨_, O, hyO, hO, _, H, hH⟩ := heven
  refine ⟨O, hO, hyO, fun z hzO ↦ ?_⟩
  have hxO : ∀ x : f ⁻¹' {z}, f x.1 ∈ O := fun x ↦ by have hfx : f x.1 = z := x.2; rwa [hfx]
  let e : (f ⁻¹' {z}) ≃ (f ⁻¹' {y}) :=
    { toFun := fun x ↦ (H ⟨x.1, hxO x⟩).2
      invFun := fun i ↦ ⟨(H.symm (⟨z, hzO⟩, i)).1, by simp [← hH]⟩
      left_inv := fun x ↦ Subtype.ext <| by
        have hEq : H (H.symm (⟨z, hzO⟩, (H ⟨x.1, hxO x⟩).2)) = H ⟨x.1, hxO x⟩ := by
          rw [Homeomorph.apply_symm_apply]
          exact Prod.ext (Subtype.ext (by have hfx : f x.1 = z := x.2; simpa [hH] using hfx.symm))
            rfl
        exact congrArg (fun t : f ⁻¹' O ↦ t.1) (H.injective hEq)
      right_inv := fun i ↦ by simp }
  have hiff : ∀ w : Y, (∃! x : X, f x = w) ↔ Nonempty (f ⁻¹' {w}) ∧ Subsingleton (f ⁻¹' {w}) :=
    fun w ↦ ⟨fun ⟨x, hx, hu⟩ ↦ ⟨⟨⟨x, hx⟩⟩,
        ⟨fun a b ↦ Subtype.ext ((hu a.1 a.2).trans (hu b.1 b.2).symm)⟩⟩,
      fun ⟨⟨⟨x, hx⟩⟩, hs⟩ ↦ ⟨x, hx, fun x' hx' ↦ congrArg Subtype.val (hs.elim ⟨x', hx'⟩ ⟨x, hx⟩)⟩⟩
  rw [hiff z, hiff y]
  exact ⟨fun ⟨hne, _⟩ ↦ ⟨hne.map e, e.symm.injective.subsingleton⟩,
    fun ⟨hne, _⟩ ↦ ⟨hne.map e.symm, e.injective.subsingleton⟩⟩

/-- If `f : X → Y` is a covering map on preconnected `Y₀` with a unique preimage over some
`y₀ ∈ Y₀`, then `f` has a unique preimage over every point of `Y₀`. -/
theorem existsUnique_of_isPreconnected {f : X → Y} {Y₀ : Set Y}
    (hcov : IsCoveringMapOn f Y₀) (hconn : IsPreconnected Y₀)
    {y₀ : Y} (hy₀ : y₀ ∈ Y₀) (huniq : ∃! x : X, f x = y₀) : ∀ y ∈ Y₀, ∃! x : X, f x = y := by
  classical
  choose O hO_open hyO hO_iff using fun y : Y₀ ↦ existsUnique_iff_of_isEvenlyCovered (hcov y.1 y.2)
  let U₁ : Set Y := ⋃ (y : Y₀) (_ : ∃! x : X, f x = y.1), O y
  let U₂ : Set Y := ⋃ (y : Y₀) (_ : ¬ ∃! x : X, f x = y.1), O y
  have hsub : Y₀ ⊆ U₁ ∪ U₂ := fun y hy ↦ by_cases
    (fun h ↦ Or.inl (Set.mem_iUnion₂.mpr ⟨⟨y, hy⟩, h, hyO ⟨y, hy⟩⟩))
    (fun h ↦ Or.inr (Set.mem_iUnion₂.mpr ⟨⟨y, hy⟩, h, hyO ⟨y, hy⟩⟩))
  intro y hy; by_contra hnot
  obtain ⟨z, _, hz₁, hz₂⟩ := hconn U₁ U₂
    (isOpen_iUnion fun y ↦ isOpen_iUnion fun _ ↦ hO_open y)
    (isOpen_iUnion fun y ↦ isOpen_iUnion fun _ ↦ hO_open y) hsub
    ⟨y₀, hy₀, Set.mem_iUnion₂.mpr ⟨⟨y₀, hy₀⟩, huniq, hyO ⟨y₀, hy₀⟩⟩⟩
    ⟨y, hy, Set.mem_iUnion₂.mpr ⟨⟨y, hy⟩, hnot, hyO ⟨y, hy⟩⟩⟩
  obtain ⟨y₁, hy₁, hzO₁⟩ := Set.mem_iUnion₂.mp hz₁
  obtain ⟨y₂, hy₂, hzO₂⟩ := Set.mem_iUnion₂.mp hz₂
  exact hy₂ ((hO_iff y₂ z hzO₂).mp ((hO_iff y₁ z hzO₁).mpr hy₁))

/-- A covering map `f` over `Y₀` whose fibers over `Y₀` are all singletons induces a canonical
homeomorphism `(f ⁻¹' Y₀) ≃ₜ Y₀`. -/
noncomputable def homeomorphOfForallExistsUnique {f : X → Y} {Y₀ : Set Y}
    (hcov : IsCoveringMapOn f Y₀) (hall : ∀ y ∈ Y₀, ∃! x : X, f x = y) : (f ⁻¹' Y₀) ≃ₜ Y₀ := by
  have hcov_r : IsCoveringMap (Y₀.restrictPreimage f) := hcov.isCoveringMap_restrictPreimage
  let e : (f ⁻¹' Y₀) ≃ Y₀ := Equiv.ofBijective (Y₀.restrictPreimage f)
    ⟨fun x₁ x₂ h ↦ let ⟨_, _, hu⟩ := hall (f x₁.1) x₁.2
        Subtype.ext ((hu x₁.1 rfl).trans (hu x₂.1 (congrArg Subtype.val h).symm).symm),
      fun y ↦ let ⟨x, hx, _⟩ := hall y.1 y.2
        ⟨⟨x, show f x ∈ Y₀ from hx.symm ▸ y.2⟩, Subtype.ext hx⟩⟩
  exact ⟨e, hcov_r.continuous, continuous_def.mpr fun s hs ↦ by
    have hpre : e.symm ⁻¹' s = Y₀.restrictPreimage f '' s := by
      ext y; simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩,
        fun ⟨x, hx, hEq⟩ ↦ hEq ▸ (e.symm_apply_apply x).symm ▸ hx⟩
    change IsOpen (e.symm ⁻¹' s); rw [hpre]; exact hcov_r.isOpenMap s hs⟩

@[simp, grind =]
theorem homeomorphOfForallExistsUnique_apply {f : X → Y} {Y₀ : Set Y}
    (hcov : IsCoveringMapOn f Y₀) (hall : ∀ y ∈ Y₀, ∃! x : X, f x = y) (x : f ⁻¹' Y₀) :
    (homeomorphOfForallExistsUnique hcov hall x : Y) = f x.1 := by rfl

section SingletonFiber
variable [CompactSpace X] [T2Space Y] {f : X → Y} {p : X} {U : Set X} {Y₀ : Set Y}
variable (hf : Continuous f) (hU : IsOpen U) (hpU : p ∈ U) (hfiber : f ⁻¹' {f p} = {p})
variable (hinj : Set.InjOn f U)
variable (hY₀_sub : Y₀ ⊆ Set.range f) (hY₀_conn : IsPreconnected Y₀)
variable (hp_clos : f p ∈ closure Y₀) (hcov : IsCoveringMapOn f Y₀)
include hf hU hpU hfiber hinj hY₀_sub hY₀_conn hp_clos hcov

/-- **Compact-Hausdorff degree-one covering theorem**: if `f : X → Y` is continuous from compact
`X` to Hausdorff `Y`, locally injective on an open neighborhood `U` of a singleton-fiber point `p`,
and a covering map on preconnected `Y₀ ⊆ Set.range f` with `f p ∈ closure Y₀`, then every point of
`Y₀` has a unique preimage under `f`. -/
theorem existsUnique_of_singleton_fiber : ∀ y ∈ Y₀, ∃! x : X, f x = y := by
  obtain ⟨W, hW_open, hfpW, hW_uniq⟩ :=
    exists_isOpen_unique_fiber_of_singleton_fiber hf hU hpU hfiber hinj
  obtain ⟨y₀, hy₀W, hy₀Y₀⟩ := mem_closure_iff.mp hp_clos W hW_open hfpW
  exact existsUnique_of_isPreconnected hcov hY₀_conn hy₀Y₀ (hW_uniq y₀ ⟨hy₀W, hY₀_sub hy₀Y₀⟩)

/-- Injectivity of `f` on `f ⁻¹' Y₀` under the compact-Hausdorff degree-one covering criterion. -/
theorem injOn_preimage_of_singleton_fiber : Set.InjOn f (f ⁻¹' Y₀) := fun x₁ hx₁ x₂ _ hfx ↦ by
  obtain ⟨_, _, hu⟩ := existsUnique_of_singleton_fiber hf hU hpU hfiber hinj
    hY₀_sub hY₀_conn hp_clos hcov (f x₁) hx₁
  exact (hu x₁ rfl).trans (hu x₂ hfx.symm).symm

/-- Bijectivity of `f` from `f ⁻¹' Y₀` onto `Y₀` under the degree-one covering criterion. -/
theorem bijOn_preimage_of_singleton_fiber : Set.BijOn f (f ⁻¹' Y₀) Y₀ :=
  ⟨Set.mapsTo_preimage f Y₀,
    injOn_preimage_of_singleton_fiber hf hU hpU hfiber hinj hY₀_sub hY₀_conn hp_clos hcov,
    fun y hy ↦ by
      obtain ⟨x, hx, _⟩ := existsUnique_of_singleton_fiber hf hU hpU hfiber hinj
        hY₀_sub hY₀_conn hp_clos hcov y hy
      exact ⟨x, show f x ∈ Y₀ from hx.symm ▸ hy, hx⟩⟩

/-- Canonical homeomorphism `(f ⁻¹' Y₀) ≃ₜ Y₀` from the compact-Hausdorff degree-one covering
criterion. -/
noncomputable def homeomorphOfSingletonFiber : (f ⁻¹' Y₀) ≃ₜ Y₀ :=
  homeomorphOfForallExistsUnique hcov
    (existsUnique_of_singleton_fiber hf hU hpU hfiber hinj hY₀_sub hY₀_conn hp_clos hcov)

@[simp, grind =]
theorem homeomorphOfSingletonFiber_apply (x : f ⁻¹' Y₀) :
    (homeomorphOfSingletonFiber hf hU hpU hfiber hinj hY₀_sub hY₀_conn hp_clos hcov x :
      Y) = f x.1 := by rfl

end SingletonFiber
end CoveringDegreeOne
end IsCoveringMapOn

/-! ### 4. Nontrivial Witnesses -/

namespace TauCeti.Hodge
section StandardKatoUsuiWitnesses

/-- Integral nilpotent shear `[[0, 0], [1, 0]]` on `StandardWeightOne.Lattice (Fin 1)`. -/
def standardShearIntEnd :
    StandardWeightOne.Lattice (Fin 1) →ₗ[ℤ] StandardWeightOne.Lattice (Fin 1) :=
  Matrix.toLin' (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℤ) 0 1 0)

private lemma standardShearIntEnd_sq : standardShearIntEnd ^ 2 = 0 := by
  rw [sq, Module.End.mul_eq_comp, standardShearIntEnd, ← Matrix.toLin'_mul,
    Matrix.fromBlocks_multiply]; simp

private lemma standardShearIntEnd_forms (x y : StandardWeightOne.Lattice (Fin 1)) :
    StandardWeightOne.riemannForm (Fin 1) (standardShearIntEnd x) y +
      StandardWeightOne.riemannForm (Fin 1) x (standardShearIntEnd y) = 0 ∧
    StandardWeightOne.riemannForm (Fin 1) (standardShearIntEnd x) (standardShearIntEnd y) = 0 := by
  simp only [standardShearIntEnd, Matrix.toLin'_apply, StandardWeightOne.riemannForm_apply,
    Fin.sum_univ_one, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec,
    add_zero, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Function.comp_apply]
  exact ⟨by ring, by ring⟩

/-- Unipotent integral shear `1 + N` on `StandardWeightOne.Lattice (Fin 1)`. -/
noncomputable def standardShearUnipotent : (StandardWeightOne.riemannForm (Fin 1)).isometryGroup :=
  ⟨LinearEquiv.ofLinearMap (1 + standardShearIntEnd) (1 - standardShearIntEnd)
      (by rw [← Module.End.mul_eq_comp, show (1 + standardShearIntEnd) * (1 - standardShearIntEnd)
            = 1 - standardShearIntEnd ^ 2 by noncomm_ring, standardShearIntEnd_sq, sub_zero]; rfl)
      (by rw [← Module.End.mul_eq_comp, show (1 - standardShearIntEnd) * (1 + standardShearIntEnd)
            = 1 - standardShearIntEnd ^ 2 by noncomm_ring, standardShearIntEnd_sq, sub_zero]; rfl),
    BilinForm.mem_isometryGroup_iff.mpr fun x y ↦ by
      simp only [LinearEquiv.coe_ofLinearMap, LinearMap.add_apply, one_apply_eq_self, map_add]
      linear_combination (standardShearIntEnd_forms x y).1 + (standardShearIntEnd_forms x y).2⟩

/-- Real nilpotent shear `N = [[0, 0], [1, 0]]` on
`Realification (StandardWeightOne.Lattice (Fin 1))`. -/
noncomputable def standardShearNilpotent :
    Realification (StandardWeightOne.Lattice (Fin 1)) →ₗ[ℝ]
      Realification (StandardWeightOne.Lattice (Fin 1)) :=
  realificationRatEnd (StandardWeightOne.Lattice (Fin 1)) (standardShearIntEnd.baseChange ℚ)

private lemma standardShearNilpotent_eq_baseChange :
    standardShearNilpotent = standardShearIntEnd.baseChange ℝ := LinearMap.ext fun z ↦ by
  induction z using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | tmul r v =>
    rw [standardShearNilpotent, realificationRatEnd_apply_tmul, LinearMap.baseChange_tmul,
      LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]

private lemma standardShearNilpotent_sq : standardShearNilpotent ^ 2 = 0 := by
  rw [standardShearNilpotent_eq_baseChange, sq, Module.End.mul_eq_comp,
    ← LinearMap.baseChange_comp, ← Module.End.mul_eq_comp, ← sq, standardShearIntEnd_sq,
    LinearMap.baseChange_zero]

private lemma standardShearNilpotent_nil : IsNilpotent standardShearNilpotent :=
  ⟨2, standardShearNilpotent_sq⟩

private lemma standardShearNilpotent_rat :
    ∃ Nℚ ∈ ((StandardWeightOne.riemannForm (Fin 1)).baseChange ℚ).skewAdjointSubmodule,
      realificationRatEnd (StandardWeightOne.Lattice (Fin 1)) Nℚ = standardShearNilpotent := by
  refine ⟨standardShearIntEnd.baseChange ℚ, (LinearMap.mem_skewAdjointSubmodule _).mpr fun x y ↦ ?_,
    rfl⟩
  induction x using TensorProduct.inductionOn generalizing y with
  | add _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, Pi.neg_apply]
  | tmul q₁ v₁ => induction y using TensorProduct.inductionOn with
    | add _ _ ha hb => simp only [map_add, ha, hb, Pi.neg_apply, neg_add]
    | tmul q₂ v₂ =>
      simp only [LinearMap.baseChange_tmul, BilinForm.baseChange_tmul, Pi.neg_apply, map_neg]
      have h0 : (StandardWeightOne.riemannForm (Fin 1) (standardShearIntEnd v₁) v₂ : ℚ) =
          -(StandardWeightOne.riemannForm (Fin 1) v₁ (standardShearIntEnd v₂) : ℚ) := by
        exact_mod_cast eq_neg_of_add_eq_zero_left (standardShearIntEnd_forms v₁ v₂).1
      simp only [zsmul_eq_mul, h0]; ring

private lemma standardShearNilpotent_skewAdjoint
    (u v : Realification (StandardWeightOne.Lattice (Fin 1))) :
    ((StandardWeightOne.riemannForm (Fin 1)).baseChange ℝ) (standardShearNilpotent u) v +
      ((StandardWeightOne.riemannForm (Fin 1)).baseChange ℝ) u (standardShearNilpotent v) = 0 := by
  obtain ⟨_, hNℚ, hEq⟩ := standardShearNilpotent_rat
  have hmem := (LinearMap.mem_skewAdjointSubmodule _).mp
    (hEq ▸ realificationRatEnd_mem_skewAdjoint hNℚ)
  exact add_eq_zero_iff_eq_neg.mpr (by simpa using hmem u v)

/-- Positive fan witness on `StandardWeightOne (Fin 1)`. -/
theorem isNilpotentFan_rayFan_standardShear :
    IsNilpotentFan (StandardWeightOne.riemannForm (Fin 1)) (rayFan standardShearNilpotent) :=
  isNilpotentFan_rayFan standardShearNilpotent_rat standardShearNilpotent_nil

/-- Positive strong-compatibility witness on `StandardWeightOne (Fin 1)`. -/
theorem isStronglyCompatibleWithFan_standardShear :
    IsStronglyCompatibleWithFan (StandardWeightOne.riemannForm (Fin 1))
      (Subgroup.zpowers standardShearUnipotent) (rayFan standardShearNilpotent) := by
  refine isStronglyCompatibleWithFan_zpowers_rayFan
    (hN_nil := standardShearNilpotent_nil) (hN_skew := standardShearNilpotent_skewAdjoint) ?_
  ext1; refine LinearEquiv.toLinearMap_injective (LinearMap.ext fun z ↦ ?_)
  induction z using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | tmul r v =>
    rw [LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
      expIsometry_apply_eq_sum _ _ standardShearNilpotent_sq, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, pow_zero, one_smul,
      one_apply_eq_self, Nat.factorial_one, pow_one, standardShearNilpotent_eq_baseChange,
      BilinForm.coe_isometryGroupBaseChange, LinearEquiv.baseChange_tmul]
    change (r ⊗ₜ[ℤ] v) + (r ⊗ₜ[ℤ] standardShearIntEnd v) = r ⊗ₜ[ℤ] (v + standardShearIntEnd v)
    rw [TensorProduct.tmul_add]

/-- Negative fan witness on `StandardWeightOne (Fin 1)`: `{ℝ ∙₊ N}` fails `IsNilpotentFan`. -/
theorem not_isNilpotentFan_singleton_standardShear :
    ¬ IsNilpotentFan (StandardWeightOne.riemannForm (Fin 1)) {ℝ ∙₊ standardShearNilpotent} := by
  intro hfan
  have hmem : (⊥ : PointedCone ℝ _) ∈ ({ℝ ∙₊ standardShearNilpotent} : Set _) :=
    hfan.face_mem (ℝ ∙₊ standardShearNilpotent) rfl ⊥
      (bot_isFaceOf_hull_singleton standardShearNilpotent)
  have h0 : standardShearNilpotent = 0 := (Submodule.mem_bot _).mp
    ((Set.mem_singleton_iff.mp hmem) ▸ PointedCone.subset_hull (Set.mem_singleton _))
  let hℂ := StandardWeightOne.isBaseChange_latticeToComplex (Fin 1)
  have h1 := congrArg (fun f ↦ complexificationEnd hℂ f
    (realificationComplexEquiv hℂ (1 ⊗ₜ[ℝ] realificationMap (Pi.single (.inl 0) 1))) (.inr 0)) h0
  rw [complexificationEnd_apply_one_tmul, realificationMap_apply,
    standardShearNilpotent_eq_baseChange, LinearMap.baseChange_tmul, ← realificationMap_apply,
    realificationComplexEquiv_one_tmul_realificationMap] at h1
  simp [standardShearIntEnd] at h1

/-- Positive Kato–Usui space and rank-one torsor witness on `StandardWeightOne (Fin 1)`. -/
theorem standardWeightOne_mem_katoUsuiTorsor :
    ∃ (hN_nil : IsNilpotent standardShearNilpotent)
      (hN_skew : ∀ u v, ((StandardWeightOne.riemannForm (Fin 1)).baseChange ℝ)
          (standardShearNilpotent u) v +
        ((StandardWeightOne.riemannForm (Fin 1)).baseChange ℝ) u
          (standardShearNilpotent v) = 0),
      ((1 : ℂ), (StandardWeightOne.point (Fin 1)).toCompactDual) ∈
        katoUsuiTorsor (StandardWeightOne.isBaseChange_latticeToComplex (Fin 1)) 1
          (StandardWeightOne.riemannForm (Fin 1))
          (StandardWeightOne.hodgeStructure (Fin 1)).hodgeType hN_nil hN_skew :=
  ⟨standardShearNilpotent_nil, standardShearNilpotent_skewAdjoint,
    fun _ ↦ ⟨StandardWeightOne.point (Fin 1), by simp [Complex.log_one, expComplexRay_zero]⟩,
    fun h10 ↦ absurd h10 one_ne_zero⟩

end StandardKatoUsuiWitnesses
end TauCeti.Hodge

namespace IsCoveringMapOn
section CoveringWitnesses

/-- Positive witness for `homeomorphOfSingletonFiber` on `Set.Icc (0 : ℝ) 1`. -/
theorem unitInterval_homeomorph_witness :
    let I := Set.Icc (0 : ℝ) 1
    let Y₀ : Set I := {y : I | (0 : ℝ) < y.1}
    Nonempty ((id ⁻¹' Y₀) ≃ₜ Y₀) := by
  let I := Set.Icc (0 : ℝ) 1; let Y₀ : Set I := {y : I | (0 : ℝ) < y.1}
  let p : I := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  have hp_clos : p ∈ closure Y₀ := mem_closure_iff.mpr fun W hW hpW ↦ by
    obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hW
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 hpW
    let t : ℝ := min (ε / 2) 1
    have ht0 : 0 < t := lt_min (half_pos hε) zero_lt_one
    refine ⟨⟨t, ⟨ht0.le, min_le_right _ _⟩⟩, hball ?_, ht0⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hY₀_conn : IsPreconnected Y₀ := by
    have hpre : (Subtype.val : I → ℝ) '' Y₀ = Set.Ioc (0 : ℝ) 1 := by
      ext r; simp only [Set.mem_image, Set.mem_Ioc]
      exact ⟨fun ⟨y, hy, hr⟩ ↦ hr ▸ ⟨hy, y.2.2⟩, fun hr ↦ ⟨⟨r, ⟨hr.1.le, hr.2⟩⟩, hr.1, rfl⟩⟩
    exact (Topology.IsInducing.subtypeVal.isPreconnected_image (s := Y₀)).mp
      (hpre ▸ isPreconnected_Ioc)
  have hcov : IsCoveringMapOn (id : I → I) Y₀ := fun y _ ↦
    IsEvenlyCovered.to_isEvenlyCovered_preimage (f := (id : I → I)) (x := y) (I := Unit)
      ⟨inferInstance, Set.univ, Set.mem_univ y, isOpen_univ, isOpen_univ,
        (Homeomorph.prodPUnit _).symm, fun _ ↦ rfl⟩
  exact ⟨homeomorphOfSingletonFiber continuous_id isOpen_univ (Set.mem_univ p)
    (by ext x; simp) (Set.injOn_id _) (by simp) hY₀_conn hp_clos hcov⟩

/-- Negative sharpness witness: the 2-to-1 covering `Bool × Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1`
fails unique fibers everywhere. -/
theorem not_forall_existsUnique_doubleCover :
    let I := Set.Icc (0 : ℝ) 1
    IsCoveringMapOn (Prod.snd : Bool × I → I) Set.univ ∧
      ¬ ∀ y ∈ (Set.univ : Set I), ∃! x : Bool × I, x.2 = y := by
  let I := Set.Icc (0 : ℝ) 1
  refine ⟨fun y _ ↦ IsEvenlyCovered.to_isEvenlyCovered_preimage (f := (Prod.snd : Bool × I → I))
      (x := y) (I := Bool) ⟨inferInstance, Set.univ, Set.mem_univ y, isOpen_univ, isOpen_univ,
        ((Homeomorph.Set.univ _).trans (Homeomorph.prodComm _ _)).trans
          ((Homeomorph.Set.univ _).symm.prodCongr (.refl Bool)), fun _ ↦ rfl⟩,
    fun hall ↦ ?_⟩
  let p : I := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨_, _, huniq⟩ := hall p (Set.mem_univ _)
  exact Bool.false_ne_true (congrArg Prod.fst
    ((huniq (false, p) rfl).trans (huniq (true, p) rfl).symm))

end CoveringWitnesses
end IsCoveringMapOn
