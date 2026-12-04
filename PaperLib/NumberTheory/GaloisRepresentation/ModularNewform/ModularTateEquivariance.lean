module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularTateSections
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FieldPoints
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.Points
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.NaiveExactOrder.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Neg
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Points
import TauCeti.AlgebraicGeometry.ModularCurve.YOne
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Complete Étale Splitting of `Y₁(L)` over `S_L` and `ZMod L` Shear Equivariance

Building on `ModularTateSections`, this module establishes:

1. **Exhaustiveness over `AlgebraicClosure Λ`** (`tateSectionSL_exhaustive_algClosure`): every
   `S_L`-algebra map `S_L ⊗[R[X]] Y1CoordRing R L →ₐ[S_L] AlgebraicClosure Λ` factors through
   `tateSectionSL` for some `p : TateIndex L`.
2. **Complete étale splitting** (`exists_y1CoordRing_tensor_tateLaurent_equiv`):
   `S_L ⊗[R[X]] Y1CoordRing R L ≃ₐ[S_L] (TateIndex L → S_L)`.
3. **`Multiplicative (ZMod L)` Galois-shear equivariance** (`tateGaloisActSL_tateY1RingHom`):
   rescaling `X ↦ ζ ^ g * X` on `S_L` permutes the Tate sections by `(a, b) ↦ (a + g * b, b)`
   modulo `{±1}`.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  Polynomial PowerSeries TensorProduct
open scoped MonObj
open TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveReduction
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveCover
open PaperLib.GaloisRepresentation.ModularNewform.ModularRigidifier
open PaperLib.GaloisRepresentation.ModularNewform.ModularJLine
open PaperLib.GaloisRepresentation.ModularNewform.ModularTateCusp
open PaperLib.GaloisRepresentation.ModularNewform.ModularTateSplitting
open PaperLib.GaloisRepresentation.ModularNewform.ModularTateSections

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularTateEquivariance

universe u

section TateCompleteSplitting

variable {R : Type u} [CommRing R] [IsDomain R] {L : ℕ} [NeZero L]

/-- Every `TateJBase R L`-algebra homomorphism from `TateJBase R L ⊗[R[X]] Y1CoordRing R L` to
`AlgebraicClosure Λ` factors through `tateSectionSL` for some `p : TateIndex L`. -/
theorem tateSectionSL_exhaustive_algClosure (ζ : R) (h4 : 4 ≤ L) (hLR : IsUnit (L : R))
    (hζ : IsPrimitiveRoot ζ L)
    [Algebra R[X] (Y1CoordRing R L)]
    (hY1 : algebraMap R[X] (Y1CoordRing R L) = (y1JAlgHom R L h4).toRingHom)
    [Algebra (TateJBase R L) (AlgebraicClosure (WithAbs (laurentAbs (FractionRing R))))]
    (hΩ : algebraMap (TateJBase R L)
        (AlgebraicClosure (WithAbs (laurentAbs (FractionRing R)))) =
      ((algebraMap (WithAbs (laurentAbs (FractionRing R)))
        (AlgebraicClosure (WithAbs (laurentAbs (FractionRing R))))).comp
          (tateLaurentToAbs R)).comp (tateJBaseEquiv R L).toRingHom)
    (τ : (TateJBase R L ⊗[R[X]] Y1CoordRing R L) →ₐ[TateJBase R L]
      AlgebraicClosure (WithAbs (laurentAbs (FractionRing R)))) :
    ∃ p : TateIndex L,
      τ = (Algebra.ofId (TateJBase R L) _).comp (tateSectionSL ζ h4 hLR hζ hY1 p) := by
  classical
  let Λ := WithAbs (laurentAbs (FractionRing R))
  let Ω := AlgebraicClosure Λ
  let qΛ := tateParamAbs R L
  let hq := norm_tateParamAbs_lt_one R L
  let WΛ := TauCeti.tateCurveAt qΛ hq
  let WΩ := WΛ.map (algebraMap Λ Ω)
  have : WΩ.IsElliptic := inferInstance
  let ιSLΩ : TateLaurentRing R →+* Ω := (algebraMap Λ Ω).comp (tateLaurentToAbs R)
  have hΩ_apply : ∀ s : TateJBase R L,
      algebraMap (TateJBase R L) Ω s = ιSLΩ (tateJBaseEquiv R L s) := fun s ↦ by
    simpa [ιSLΩ] using RingHom.congr_fun hΩ s
  let φ : Y1CoordRing R L →+* Ω :=
    τ.toRingHom.comp (Algebra.TensorProduct.includeRight (R := R[X])).toRingHom
  have hφ_poly : ∀ f : R[X],
      φ (y1JAlgHom R L h4 f) = ιSLΩ (Polynomial.aeval (tateCurveSL R L).j f) := by
    intro f
    have htmul : (1 : TateJBase R L) ⊗ₜ[R[X]] y1JAlgHom R L h4 f =
        (algebraMap R[X] (TateJBase R L) f) ⊗ₜ[R[X]] (1 : Y1CoordRing R L) := by
      have hfY : y1JAlgHom R L h4 f = f • (1 : Y1CoordRing R L) := by
        rw [Algebra.smul_def, mul_one]; exact (RingHom.congr_fun hY1 f).symm
      have hfS : algebraMap R[X] (TateJBase R L) f = f • (1 : TateJBase R L) := by
        rw [Algebra.smul_def, mul_one]
      rw [hfY, hfS, TensorProduct.smul_tmul]
    change τ ((1 : TateJBase R L) ⊗ₜ[R[X]] y1JAlgHom R L h4 f) = _
    rw [htmul]
    have hcomm := τ.commutes (algebraMap R[X] (TateJBase R L) f)
    change τ ((algebraMap R[X] (TateJBase R L) f) ⊗ₜ[R[X]] (1 : Y1CoordRing R L)) =
      algebraMap (TateJBase R L) Ω (algebraMap R[X] (TateJBase R L) f) at hcomm
    rw [hcomm, hΩ_apply, algebraMap_tateJBase]
  have hφ_R : ∀ r : R, φ (algebraMap R (Y1CoordRing R L) r) =
      ιSLΩ (algebraMap R (TateLaurentRing R) r) := by
    intro r
    have h1 := hφ_poly (Polynomial.C r)
    simpa [y1JAlgHom_C] using h1
  have hφ_j : φ (y1JInvariant R L) = WΩ.j := by
    have h1 := hφ_poly Polynomial.X
    rw [y1JAlgHom_X, Polynomial.aeval_X] at h1
    rw [h1]
    change algebraMap Λ Ω (tateLaurentToAbs R (tateCurveSL R L).j) =
      (WΛ.map (algebraMap Λ Ω)).j
    have hj : tateLaurentToAbs R (tateCurveSL R L).j = WΛ.j := by
      have hjeq : ∀ (W₁ W₂ : WeierstrassCurve Λ) [W₁.IsElliptic] [W₂.IsElliptic],
          W₁ = W₂ → W₁.j = W₂.j := by rintro W₁ _ _ _ rfl; rfl
      have h := hjeq _ WΛ (tateCurveSL_map_tateLaurentToAbs R L)
      rwa [WeierstrassCurve.map_j] at h
    rw [WeierstrassCurve.map_j, hj]
  let Y := EllObj.yOne (Spec (.of R)) L
  have : IsAffine Y.base := isAffine_yOne_of_isUnit R L hLR
  let fΩ : Spec (.of Ω) ⟶ Y.base := Spec.map (CommRingCat.ofHom φ) ≫ Y.base.isoSpec.inv
  have hfΩ_app : (fΩ.appTop).hom = (Scheme.ΓSpecIso (.of Ω)).inv.hom.comp φ := by
    have h1 : fΩ.appTop = Y.base.isoSpec.inv.appTop ≫ (Spec.map (CommRingCat.ofHom φ)).appTop :=
      rfl
    have h2 : Y.base.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(Y.base, ⊤)).inv := by
      have h : Y.base.isoSpec.hom.appTop ≫ Y.base.isoSpec.inv.appTop = 𝟙 _ := by
        rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
      have hhom : Y.base.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(Y.base, ⊤)).hom :=
        Scheme.toSpecΓ_appTop Y.base
      rw [hhom] at h
      exact (cancel_epi (Scheme.ΓSpecIso Γ(Y.base, ⊤)).hom).mp (h.trans (Iso.hom_inv_id _).symm)
    have h3 : (Scheme.ΓSpecIso Γ(Y.base, ⊤)).inv ≫ (Spec.map (CommRingCat.ofHom φ)).appTop =
        CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of Ω)).inv := by
      rw [← cancel_mono (Scheme.ΓSpecIso (.of Ω)).hom, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, Scheme.ΓSpecIso_naturality]
      change (Scheme.ΓSpecIso (.of (Y1CoordRing R L))).inv ≫
          (Scheme.ΓSpecIso (.of (Y1CoordRing R L))).hom ≫ CommRingCat.ofHom φ = CommRingCat.ofHom φ
      rw [Iso.inv_hom_id_assoc]
    have h4' : fΩ.appTop = CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of Ω)).inv := by
      rw [h1, h2, h3]
    exact congrArg CommRingCat.Hom.hom h4'
  let EΩ := Y.curve.baseChange fΩ
  let gΩ : EΩ.carrier ⟶ Y.curve.carrier :=
    (Y.curve.baseChangeIso fΩ).hom ≫ pullback.fst Y.curve.structureMap fΩ
  have hgΩ : IsPullback gΩ EΩ.structureMap Y.curve.structureMap fΩ :=
    Y.curve.isPullback_baseChange fΩ
  have h0Ω : EΩ.zero ≫ gΩ = fΩ ≫ Y.curve.zero := by simp [EΩ, gΩ]
  let PΩ := EllipticCurveGeom.pointsPullback hgΩ h0Ω (EllObj.yOnePoint (B := Spec (.of R)) (N := L))
  have hPΩ_ord : EΩ.IsOfNaiveExactOrder PΩ L :=
    (EllObj.isOfNaiveExactOrder_yOnePoint (B := Spec (.of R)) (N := L)).pointsPullback hgΩ h0Ω
  obtain ⟨W', _, e', he', h0'⟩ := EΩ.exists_iso_toEllipticCurveGeom
  have hW'_j : W'.j = WΩ.j := by
    have hj1 : W'.toEllipticCurveGeom.j = EΩ.j := by
      have hsq : IsPullback e'.hom W'.toEllipticCurveGeom.structureMap EΩ.structureMap (𝟙 _) :=
        IsPullback.of_horiz_isIso ⟨by simp [he']⟩
      have h := EllipticCurveGeom.appTop_j_of_isPullback hsq (by simp [h0'])
      simpa using h.symm
    have hj2 : EΩ.j = fΩ.appTop Y.curve.j :=
      (EllipticCurveGeom.appTop_j_of_isPullback hgΩ h0Ω).symm
    have hj3 : (Scheme.ΓSpecIso (.of Ω)).inv.hom W'.j = (Scheme.ΓSpecIso (.of Ω)).inv.hom WΩ.j := by
      have hW' := WeierstrassCurve.j_toEllipticCurveGeom W'
      change (Scheme.ΓSpecIso (.of Ω)).inv W'.j = (Scheme.ΓSpecIso (.of Ω)).inv WΩ.j
      rw [← hW', hj1, hj2]
      have hYj : Y.curve.j = y1JInvariant R L := (y1JInvariant_eq_curve_j R L).symm
      rw [hYj]
      change (fΩ.appTop).hom (y1JInvariant R L) = (Scheme.ΓSpecIso (.of Ω)).inv.hom WΩ.j
      rw [hfΩ_app, RingHom.comp_apply, hφ_j]
    have hinv := (Scheme.ΓSpecIso (.of Ω)).inv_hom_id
    have ha := congrArg (fun f : CommRingCat.of Ω ⟶ _ ↦ f.hom W'.j) hinv
    have hb := congrArg (fun f : CommRingCat.of Ω ⟶ _ ↦ f.hom WΩ.j) hinv
    exact ha.symm.trans ((congrArg (Scheme.ΓSpecIso (.of Ω)).hom.hom hj3).trans hb)
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq W' WΩ hW'_j
  let eΩ : WΩ.toEllipticCurveGeom.carrier ≅ EΩ.carrier :=
    WΩ.toEllipticCurveGeomIso.trans
      ((eqToIso (congrArg WeierstrassCurve.projModel hC.symm)).trans
        ((W'.projModelVariableChangeIso C).trans (W'.toEllipticCurveGeomIso.symm.trans e')))
  have heΩ_str : eΩ.hom ≫ EΩ.structureMap = WΩ.toEllipticCurveGeom.structureMap := by
    simp only [eΩ, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc, he']
    rw [← WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc,
      WeierstrassCurve.projModelVariableChangeIso_hom_projModelOver]
    have htr : eqToHom (congrArg WeierstrassCurve.projModel hC.symm) ≫ (C • W').projModelOver =
        WΩ.projModelOver := WeierstrassCurve.eqToHom_projModelOver hC.symm
    rw [htr, WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver]
  have heΩ_zero : WΩ.toEllipticCurveGeom.zero ≫ eΩ.hom = EΩ.zero := by
    simp only [eΩ, Iso.trans_hom, Iso.symm_hom, eqToIso.hom,
      WeierstrassCurve.zero_toEllipticCurveGeomIso_hom_assoc]
    have htr : WΩ.projModelZero ≫ eqToHom (congrArg WeierstrassCurve.projModel hC.symm) =
        (C • W').projModelZero := by
      have h := eqToHom_naturality (fun W : WeierstrassCurve _ ↦ W.projModelZero) hC.symm
      simpa only [eqToHom_refl, Category.id_comp] using h
    rw [reassoc_of% htr, WeierstrassCurve.projModelZero_projModelVariableChangeIso_hom_assoc,
      ← WeierstrassCurve.zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id_assoc, h0']
  have hsqΩ : IsPullback eΩ.hom WΩ.toEllipticCurveGeom.structureMap EΩ.structureMap (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simp [heΩ_str]⟩
  have h0_sqΩ : WΩ.toEllipticCurveGeom.zero ≫ eΩ.hom = 𝟙 _ ≫ EΩ.zero := by simp [heΩ_zero]
  let Q := EllipticCurveGeom.pointsPullback hsqΩ h0_sqΩ PΩ
  have hQ_ord : WΩ.toEllipticCurveGeom.IsOfNaiveExactOrder Q L := hPΩ_ord.pointsPullback hsqΩ h0_sqΩ
  -- Identify all `L^2` `L`-torsion points of `WΩ` via the Tate uniformization over `Λ`.
  let ιSpec : Spec (.of Ω) ⟶ Spec (.of Λ) := Spec.map (CommRingCat.ofHom (algebraMap Λ Ω))
  let gΛΩ : WΩ.toEllipticCurveGeom.carrier ⟶ WΛ.toEllipticCurveGeom.carrier :=
    (WΩ.toEllipticCurveGeomIso).hom ≫
      WΛ.projModelBaseChange (algebraMap Λ Ω) ≫
      (WΛ.toEllipticCurveGeomIso).inv
  have hgΛΩ : IsPullback gΛΩ WΩ.toEllipticCurveGeom.structureMap
      WΛ.toEllipticCurveGeom.structureMap ιSpec := by
    have hpb := WΛ.isPullback_projModelBaseChange (algebraMap Λ Ω)
    refine hpb.of_iso WΩ.toEllipticCurveGeomIso.symm WΛ.toEllipticCurveGeomIso.symm
      (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp [gΛΩ]
    · simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
      rw [← WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc]
    · simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
      rw [← WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc]
    · change Spec.map (CommRingCat.ofHom (algebraMap Λ Ω)) ≫ 𝟙 _ = 𝟙 _ ≫ ιSpec
      simp [ιSpec]
  have h0ΛΩ : WΩ.toEllipticCurveGeom.zero ≫ gΛΩ = ιSpec ≫ WΛ.toEllipticCurveGeom.zero := by
    simp only [gΛΩ, WeierstrassCurve.zero_toEllipticCurveGeomIso_hom_assoc]
    rw [WeierstrassCurve.projModelZero_projModelBaseChange_assoc,
      ← WeierstrassCurve.zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  let ψ : Multiplicative (ZMod L × ZMod L) →*
      (𝟙_ (Over (Spec (.of Ω))) ⟶ Over.mk WΩ.toEllipticCurveGeom.structureMap) :=
    (EllipticCurveGeom.pointsPullback hgΛΩ h0ΛΩ).comp
      (WΛ.toEllipticCurveGeomPointsMulEquiv.symm.toMonoidHom.comp
        ((TauCeti.tateUniformizationHom qΛ hq).toMultiplicative.comp
          (tateParamQuotHom ζ hζ)))
  have hψ_inj : Function.Injective ψ := by
    have hpb_inj : Function.Injective (EllipticCurveGeom.pointsPullback hgΛΩ h0ΛΩ) := by
      rw [injective_iff_map_eq_one]
      intro x hx
      have hs : Nonempty (Spec (.of Ω)) := inferInstance
      obtain ⟨s⟩ := hs
      rw [EllipticCurveGeom.eq_one_iff_left_apply_eq_zero _ _ (ιSpec s)]
      have hx' := (EllipticCurveGeom.eq_one_iff_left_apply_eq_zero _ _ s).mp hx
      exact (EllipticCurveGeom.pointsPullback_left_apply_eq_zero_iff hgΛΩ h0ΛΩ x s).mp hx'
    refine hpb_inj.comp (WΛ.toEllipticCurveGeomPointsMulEquiv.symm.injective.comp ?_)
    intro a b hab
    exact tateParamQuotHom_injective ζ hζ
      (Additive.ofMul.injective (TauCeti.tateUniformizationHom_injective qΛ hq
        (Multiplicative.ofAdd.injective hab)))
  have hψ_tors : ∀ ab : Multiplicative (ZMod L × ZMod L),
      ψ ab ≫ WΩ.toEllipticCurveGeom.mulBy (L : ℤ) = 1 := by
    intro ab
    rw [EllipticCurveGeom.comp_mulBy, zpow_natCast, ← map_pow]
    have hpow : ab ^ L = 1 := by
      rw [← toAdd_eq_zero, toAdd_pow]
      ext <;> simp
    rw [hpow, map_one]
  let TΩ := {x : 𝟙_ (Over (Spec (.of Ω))) ⟶ Over.mk WΩ.toEllipticCurveGeom.structureMap //
    x ≫ WΩ.toEllipticCurveGeom.mulBy (L : ℤ) = 1}
  have hLΩ : ((L : ℤ) : Ω) ≠ 0 := by
    have hLR' : IsUnit (L : Ω) := by
      simpa [map_natCast] using hLR.map (ιSLΩ.comp (algebraMap R (TateLaurentRing R)))
    exact_mod_cast hLR'.ne_zero
  have : Finite TΩ :=
    WΩ.toEllipticCurveGeom.finite_comp_mulBy_eq_one (by exact_mod_cast NeZero.ne L)
  have hcard_TΩ : Nat.card TΩ = L ^ 2 := by
    have h := WΩ.natCard_comp_mulBy_eq_one hLΩ
    have heq : Nat.card TΩ = Nat.card {x : 𝟙_ (Over (Spec (.of Ω))) ⟶
        Over.mk WΩ.toEllipticCurveGeom.structureMap // x ^ L = 1} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by
        rw [EllipticCurveGeom.comp_mulBy, zpow_natCast])
    simpa [heq] using h
  let ψT : Multiplicative (ZMod L × ZMod L) → TΩ := fun ab ↦ ⟨ψ ab, hψ_tors ab⟩
  have hψT_inj : Function.Injective ψT := fun a b h ↦ hψ_inj (congrArg Subtype.val h)
  have hcard_dom : Nat.card (Multiplicative (ZMod L × ZMod L)) = Nat.card TΩ := by
    rw [hcard_TΩ, Nat.card_eq_fintype_card]
    simp [sq]
  have hψT_surj : Function.Surjective ψT := by
    let : Fintype TΩ := Fintype.ofFinite TΩ
    have hcard_fin : Fintype.card (Multiplicative (ZMod L × ZMod L)) = Fintype.card TΩ := by
      simpa [Nat.card_eq_fintype_card] using hcard_dom
    exact (Fintype.bijective_iff_injective_and_card ψT).mpr ⟨hψT_inj, hcard_fin⟩ |>.2
  obtain ⟨ab, hab⟩ := hψT_surj ⟨Q, hQ_ord.comp_mulBy_eq_one⟩
  have hQ_eq : ψ ab = Q := congrArg Subtype.val hab
  have hab_ord : addOrderOf ab.toAdd = L := by
    have hordQ : orderOf Q = L :=
      EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq.mp hQ_ord
    rw [← orderOf_ofAdd_eq_addOrderOf, ofAdd_toAdd]
    rw [← hQ_eq, orderOf_injective ψ hψ_inj] at hordQ
    exact hordQ
  let p := tateRep h4 ab.toAdd hab_ord
  refine ⟨p, ?_⟩
  -- Build the composite `EllObj` morphism `WΩ/Spec Ω ⟶ tateEllObj R L`.
  let φSpec := tateAbsSpecMap R L
  let gSL := tatePullbackAbsMap R L
  have hgSL := isPullback_tatePullbackAbsMap R L
  have h0SL := zero_tatePullbackAbsMap R L
  let XΩ : EllObj (Spec (.of R)) :=
    { base := Spec (.of Ω)
      structureMap := Spec.map (CommRingCat.ofHom
        (ιSLΩ.comp (algebraMap R (TateLaurentRing R))))
      curve := WΩ.toEllipticCurveGeom }
  have hbase_XΩ : ιSpec ≫ φSpec ≫ (tateEllObj R L).structureMap = XΩ.structureMap := by
    dsimp only [ιSpec, φSpec, XΩ]
    rw [tateAbsSpecMap_def, tateEllObj_structureMap]
    change Spec.map (CommRingCat.ofHom (algebraMap Λ Ω)) ≫
        Spec.map (CommRingCat.ofHom (tateLaurentToAbs R)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (TateLaurentRing R))) =
      Spec.map (CommRingCat.ofHom (ιSLΩ.comp (algebraMap R (TateLaurentRing R))))
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
  let uSL : XΩ ⟶ tateEllObj R L :=
    { base := ιSpec ≫ φSpec
      base_structureMap := hbase_XΩ
      total := gΛΩ ≫ gSL
      isPullback := hgΛΩ.paste_horiz hgSL
      zero_total := by rw [reassoc_of% h0ΛΩ, h0SL, Category.assoc] }
  -- `uSL ≫ tateY1EllHom p` pulls `universalTatePoint` back to `ψ (.ofAdd p.1)`.
  have hP_p : ψ (Multiplicative.ofAdd p.1) =
      EllipticCurveGeom.pointsPullback uSL.isPullback uSL.zero_total
        (tatePointSL ζ hLR hζ p) := by
    rw [EllipticCurveGeom.pointsPullback_comp hgSL h0SL hgΛΩ h0ΛΩ]
    change EllipticCurveGeom.pointsPullback hgΛΩ h0ΛΩ
        (WΛ.toEllipticCurveGeomPointsMulEquiv.symm
          (Multiplicative.ofAdd (TauCeti.tateUniformizationHom qΛ hq
            (Additive.ofMul (tateParamQuotHom ζ hζ (Multiplicative.ofAdd p.1)))))) = _
    congr 1
    apply WΛ.toEllipticCurveGeomPointsMulEquiv.injective
    rw [MulEquiv.apply_symm_apply]
    exact Multiplicative.toAdd.injective (tatePointSL_pullback_abs ζ hLR hζ p).symm
  -- Build a second arrow `vΩ : XΩ ⟶ Y` with `vΩ.base = fΩ` pulling `universalTatePoint` back to
  -- `ψ (.ofAdd p.1)` (inserting `WΩ.toEllipticCurveGeom.neg` if `ab.toAdd = -p.1`).
  have hfΩ_str : fΩ ≫ Y.structureMap = XΩ.structureMap := by
    apply (cancel_mono (Spec (.of R)).toSpecΓ).mp
    rw [Scheme.toSpecΓ_naturality, Scheme.toSpecΓ_naturality]
    congr 1
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    have hcomp1 : ((fΩ ≫ Y.structureMap).appTop).hom =
        (Scheme.ΓSpecIso (.of Ω)).inv.hom.comp
          (φ.comp (Y.structureMap.appTop).hom) := by
      change (fΩ.appTop).hom.comp (Y.structureMap.appTop).hom = _
      rw [hfΩ_app, RingHom.comp_assoc]
    have hcomp2 : (XΩ.structureMap.appTop).hom =
        (Scheme.ΓSpecIso (.of Ω)).inv.hom.comp
          ((ιSLΩ.comp (algebraMap R (TateLaurentRing R))).comp
            (Scheme.ΓSpecIso (.of R)).hom.hom) := by
      have hnat := Scheme.ΓSpecIso_naturality
        (CommRingCat.ofHom (ιSLΩ.comp (algebraMap R (TateLaurentRing R))))
      have hspec : XΩ.structureMap.appTop =
          (Scheme.ΓSpecIso (.of R)).hom ≫
            CommRingCat.ofHom (ιSLΩ.comp (algebraMap R (TateLaurentRing R))) ≫
            (Scheme.ΓSpecIso (.of Ω)).inv := by
        rw [← cancel_mono (Scheme.ΓSpecIso (.of Ω)).hom, Category.assoc, Category.assoc,
          Iso.inv_hom_id, Category.comp_id, ← hnat]
      exact congrArg CommRingCat.Hom.hom hspec
    rw [hcomp1, hcomp2]
    ext a
    simp only [RingHom.comp_apply]
    congr 1
    have ha : (Y.structureMap.appTop).hom a =
        algebraMap R (Y1CoordRing R L) ((Scheme.ΓSpecIso (.of R)).hom.hom a) := by
      have h1 : (Y.structureMap.appTop).hom ((Scheme.ΓSpecIso (.of R)).inv.hom
            ((Scheme.ΓSpecIso (.of R)).hom.hom a)) =
          algebraMap R (Y1CoordRing R L) ((Scheme.ΓSpecIso (.of R)).hom.hom a) := rfl
      have hinv := congrArg (fun f : Γ(Spec (.of R), ⊤) ⟶ _ ↦ f.hom a)
        (Scheme.ΓSpecIso (.of R)).hom_inv_id
      simpa [hinv] using h1
    rw [ha, hφ_R]
  have hyP : EllipticCurveGeom.pointsPullback (EllObj.yOneι (Spec (.of R)) L).isPullback
      (EllObj.yOneι (Spec (.of R)) L).zero_total
      (EllObj.universalTatePoint (Spec (.of R))) = EllObj.yOnePoint := by
    have h1 := ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv
      (B := Spec (.of R)) h4 (𝟙 (EllObj.yOne (Spec (.of R)) L))
    have h2 := ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv_id
      (B := Spec (.of R)) h4
    simpa using h1.symm.trans h2
  have hbase_final : fΩ = ιSpec ≫ φSpec ≫ (tateY1EllHom ζ h4 hLR hζ p).base := by
    have hord_p : WΩ.toEllipticCurveGeom.IsOfNaiveExactOrder (ψ (Multiplicative.ofAdd p.1)) L := by
      rw [hP_p]
      exact (isOfNaiveExactOrder_tatePointSL ζ hLR hζ p).pointsPullback
        uSL.isPullback uSL.zero_total
    have hu_spec : EllipticCurveGeom.pointsPullback
        ((uSL ≫ tateY1EllHom ζ h4 hLR hζ p) ≫ EllObj.yOneι (Spec (.of R)) L).isPullback
        ((uSL ≫ tateY1EllHom ζ h4 hLR hζ p) ≫ EllObj.yOneι (Spec (.of R)) L).zero_total
        (EllObj.universalTatePoint (Spec (.of R))) = ψ (Multiplicative.ofAdd p.1) := by
      rw [hP_p, Category.assoc]
      have := EllipticCurveGeom.pointsPullback_comp
        ((tateY1EllHom ζ h4 hLR hζ p) ≫ EllObj.yOneι (Spec (.of R)) L).isPullback
        ((tateY1EllHom ζ h4 hLR hζ p) ≫ EllObj.yOneι (Spec (.of R)) L).zero_total
        uSL.isPullback uSL.zero_total
        (EllObj.universalTatePoint (Spec (.of R)))
      rw [tateY1EllHom_spec ζ h4 hLR hζ p] at this
      exact this
    rcases tateRep_val_eq_or_neg h4 ab.toAdd hab_ord with hpos | hneg
    · let vΩ : XΩ ⟶ Y :=
        { base := fΩ
          base_structureMap := hfΩ_str
          total := eΩ.hom ≫ gΩ
          isPullback := by simpa using hsqΩ.paste_horiz hgΩ
          zero_total := by rw [reassoc_of% heΩ_zero, h0Ω] }
      have hv_spec : EllipticCurveGeom.pointsPullback
          (vΩ ≫ EllObj.yOneι (Spec (.of R)) L).isPullback
          (vΩ ≫ EllObj.yOneι (Spec (.of R)) L).zero_total
          (EllObj.universalTatePoint (Spec (.of R))) = ψ (Multiplicative.ofAdd p.1) := by
        have h1 : ψ (Multiplicative.ofAdd p.1) = Q := by
          rw [← hQ_eq, show Multiplicative.ofAdd p.1 = ab from Multiplicative.toAdd.injective hpos]
        rw [h1]
        have hcomp := EllipticCurveGeom.pointsPullback_comp
          (EllObj.yOneι (Spec (.of R)) L).isPullback (EllObj.yOneι (Spec (.of R)) L).zero_total
          vΩ.isPullback vΩ.zero_total
          (EllObj.universalTatePoint (Spec (.of R)))
        rw [hyP] at hcomp
        have hcomp2 := EllipticCurveGeom.pointsPullback_comp hgΩ h0Ω hsqΩ h0_sqΩ EllObj.yOnePoint
        exact hcomp.trans (by simpa [vΩ, Q, PΩ] using hcomp2)
      have heq_hom : vΩ = uSL ≫ tateY1EllHom ζ h4 hLR hζ p :=
        (EllObj.existsUnique_hom_yOne h4 hord_p).unique hv_spec hu_spec
      simpa [vΩ, uSL, Category.assoc] using congrArg EllObj.Hom.base heq_hom
    · have hneg_pb : IsPullback WΩ.toEllipticCurveGeom.neg WΩ.toEllipticCurveGeom.structureMap
          WΩ.toEllipticCurveGeom.structureMap (𝟙 _) :=
        IsPullback.of_horiz_isIso ⟨by simp⟩
      have hneg_0 : WΩ.toEllipticCurveGeom.zero ≫ WΩ.toEllipticCurveGeom.neg =
          𝟙 _ ≫ WΩ.toEllipticCurveGeom.zero := by simp
      let vΩ : XΩ ⟶ Y :=
        { base := fΩ
          base_structureMap := hfΩ_str
          total := WΩ.toEllipticCurveGeom.neg ≫ eΩ.hom ≫ gΩ
          isPullback := by simpa using hneg_pb.paste_horiz (hsqΩ.paste_horiz hgΩ)
          zero_total := by
            rw [EllipticCurveGeom.zero_neg_assoc, reassoc_of% heΩ_zero, h0Ω] }
      have hv_spec : EllipticCurveGeom.pointsPullback
          (vΩ ≫ EllObj.yOneι (Spec (.of R)) L).isPullback
          (vΩ ≫ EllObj.yOneι (Spec (.of R)) L).zero_total
          (EllObj.universalTatePoint (Spec (.of R))) = ψ (Multiplicative.ofAdd p.1) := by
        have h1 : ψ (Multiplicative.ofAdd p.1) = Q⁻¹ := by
          have habp : Multiplicative.ofAdd p.1 = ab⁻¹ :=
            Multiplicative.toAdd.injective (by rw [toAdd_ofAdd, toAdd_inv]; exact hneg)
          rw [← hQ_eq, ← map_inv, habp]
        rw [h1]
        have hcomp := EllipticCurveGeom.pointsPullback_comp
          (EllObj.yOneι (Spec (.of R)) L).isPullback (EllObj.yOneι (Spec (.of R)) L).zero_total
          vΩ.isPullback vΩ.zero_total
          (EllObj.universalTatePoint (Spec (.of R)))
        rw [hyP] at hcomp
        rw [hcomp]
        have hstep1 := EllipticCurveGeom.pointsPullback_comp
          (by simpa using hsqΩ.paste_horiz hgΩ) (by rw [reassoc_of% heΩ_zero, h0Ω])
          hneg_pb hneg_0 EllObj.yOnePoint
        have hstep2 := EllipticCurveGeom.pointsPullback_comp hgΩ h0Ω hsqΩ h0_sqΩ EllObj.yOnePoint
        have hQinv : EllipticCurveGeom.pointsPullback hneg_pb hneg_0 Q = Q⁻¹ := by
          rw [eq_comm, EllipticCurveGeom.eq_pointsPullback_iff]
          have hinv : (Q⁻¹).left = Q.left ≫ WΩ.toEllipticCurveGeom.neg := by
            rw [← zpow_neg_one, ← EllipticCurveGeom.comp_mulBy, Over.comp_left,
              EllipticCurveGeom.mulBy_neg_one_left]
          rw [hinv, Category.assoc, EllipticCurveGeom.neg_neg]
          simp
        rw [← hQinv]
        simpa [vΩ, Q, PΩ] using (hstep1.trans (congrArg _ hstep2))
      have heq_hom : vΩ = uSL ≫ tateY1EllHom ζ h4 hLR hζ p :=
        (EllObj.existsUnique_hom_yOne h4 hord_p).unique hv_spec hu_spec
      simpa [vΩ, uSL, Category.assoc] using congrArg EllObj.Hom.base heq_hom
  -- Translate `hbase_final` back to `AlgHom` equality `τ = ofId.comp (tateSectionSL p)`.
  have hφ_eq : ∀ y : Y1CoordRing R L, φ y = ιSLΩ (tateY1RingHom ζ h4 hLR hζ p y) := by
    intro y
    have happ := congrArg (fun f : Spec (.of Ω) ⟶ Y.base ↦ (f.appTop).hom y) hbase_final
    rw [hfΩ_app, RingHom.comp_apply] at happ
    have hnat : ((ιSpec ≫ φSpec).appTop).hom =
        (Scheme.ΓSpecIso (.of Ω)).inv.hom.comp
          (ιSLΩ.comp (Scheme.ΓSpecIso (.of (TateLaurentRing R))).hom.hom) := by
      have hspec : (ιSpec ≫ φSpec).appTop =
          (Scheme.ΓSpecIso (.of (TateLaurentRing R))).hom ≫
            CommRingCat.ofHom ιSLΩ ≫
            (Scheme.ΓSpecIso (.of Ω)).inv := by
        dsimp only [ιSpec, φSpec]
        rw [tateAbsSpecMap_def]
        change (Spec.map (CommRingCat.ofHom (algebraMap Λ Ω)) ≫
            Spec.map (CommRingCat.ofHom (tateLaurentToAbs R))).appTop = _
        rw [← Spec.map_comp, ← cancel_mono (Scheme.ΓSpecIso (.of Ω)).hom, Category.assoc,
          Category.assoc, Iso.inv_hom_id, Category.comp_id]
        exact Scheme.ΓSpecIso_naturality (CommRingCat.ofHom ιSLΩ)
      exact congrArg CommRingCat.Hom.hom hspec
    have hrhs : (((ιSpec ≫ φSpec ≫ (tateY1EllHom ζ h4 hLR hζ p).base).appTop).hom) y =
        (Scheme.ΓSpecIso (.of Ω)).inv.hom
          (ιSLΩ (tateY1RingHom ζ h4 hLR hζ p y)) := by
      rw [← Category.assoc]
      change ((ιSpec ≫ φSpec).appTop).hom (((tateY1EllHom ζ h4 hLR hζ p).base.appTop).hom y) = _
      rw [hnat, tateY1RingHom_apply]
      rfl
    rw [hrhs] at happ
    have hinv := (Scheme.ΓSpecIso (.of Ω)).inv_hom_id
    have ha := congrArg (fun f : CommRingCat.of Ω ⟶ _ ↦ f.hom (φ y)) hinv
    have hb := congrArg (fun f : CommRingCat.of Ω ⟶ _ ↦
      f.hom (ιSLΩ (tateY1RingHom ζ h4 hLR hζ p y))) hinv
    exact ha.symm.trans ((congrArg (Scheme.ΓSpecIso (.of Ω)).hom.hom happ).trans hb)
  ext x
  refine TensorProduct.inductionOn x (fun s y ↦ ?_)
    (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb])
  have h1 : s ⊗ₜ[R[X]] y = s • ((1 : TateJBase R L) ⊗ₜ[R[X]] y) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h1, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def]
  congr 1
  simp only [AlgHom.comp_apply, Algebra.ofId_apply, tateSectionSL_tmul, one_mul]
  change φ y = algebraMap (TateJBase R L) Ω
    ((tateJBaseEquiv R L).symm (tateY1RingHom ζ h4 hLR hζ p y))
  rw [hΩ_apply, RingEquiv.apply_symm_apply]
  exact hφ_eq y

/-- **Complete étale splitting of `Y₁(L)` over `TateJBase R L` (`S_L = R⟦q^{1/L}⟧[q^{-1/L}]`)**:
over any integral domain `R` containing a primitive `L`-th root of unity `ζ` with `4 ≤ L` and
`IsUnit (L : R)`, `TateJBase R L ⊗[R[X]] Y1CoordRing R L ≃ₐ[TateJBase R L]
(TateIndex L → TateJBase R L)` via `tateSectionSL`. -/
theorem exists_y1CoordRing_tensor_tateLaurent_equiv (ζ : R) (h4 : 4 ≤ L) (hLR : IsUnit (L : R))
    (hζ : IsPrimitiveRoot ζ L)
    [Algebra R[X] (Y1CoordRing R L)]
    (hY1 : algebraMap R[X] (Y1CoordRing R L) = (y1JAlgHom R L h4).toRingHom) :
    Function.Bijective (AlgHom.pi (tateSectionSL ζ h4 hLR hζ hY1)) := by
  classical
  let S := TateJBase R L
  let B := S ⊗[R[X]] Y1CoordRing R L
  have hfin_Y : Module.Finite R[X] (Y1CoordRing R L) :=
    RingHom.finite_algebraMap.mp (by rw [hY1]; exact finite_y1JAlgHom R L h4 hLR)
  have : Module.Finite S B := inferInstance
  -- Deduce `Algebra.Etale S B` by base-changing `etale_y1JAlgHom_away` along
  -- `Localization.Away (X * (X - 1728)) →+* S`.
  have : Algebra.Etale S B := by
    let d : R[X] := Polynomial.X * (Polynomial.X - 1728)
    let Ad := Localization.Away d
    let Yd := Localization.Away (y1JAlgHom R L h4 d)
    have hd_unit : IsUnit (algebraMap R[X] S d) := by
      have h1 : tateJBaseEquiv R L (algebraMap R[X] S d) =
          (tateCurveSL R L).j * ((tateCurveSL R L).j - 1728) := by
        rw [algebraMap_tateJBase]
        simp [d, map_mul, map_sub, map_ofNat]
      have hu : IsUnit (tateJBaseEquiv R L (algebraMap R[X] S d)) := by
        rw [h1]; exact isUnit_tateCurveSL_j_mul_sub R L
      simpa using hu.map (tateJBaseEquiv R L).symm.toRingHom
    let φAd : Ad →+* S := IsLocalization.Away.lift d hd_unit
    let : Algebra Ad S := φAd.toAlgebra
    have : IsScalarTower R[X] Ad S := IsScalarTower.of_algebraMap_eq fun p ↦ by
      change algebraMap R[X] S p = φAd (algebraMap R[X] Ad p)
      exact (IsLocalization.Away.lift_eq d hd_unit p).symm
    let ψAdYd : Ad →+* Yd :=
      IsLocalization.map (M := Submonoid.powers d) (T := Submonoid.powers (y1JAlgHom R L h4 d)) Yd
        (y1JAlgHom R L h4).toRingHom
        (Submonoid.powers_le.mpr (by
          change (y1JAlgHom R L h4) d ∈ Submonoid.powers (y1JAlgHom R L h4 d)
          exact Submonoid.mem_powers _))
    let : Algebra Ad Yd := ψAdYd.toAlgebra
    have : Algebra.Etale Ad Yd := by
      rw [← RingHom.etale_algebraMap]
      exact etale_y1JAlgHom_away R L h4 hLR
    have : Algebra.Etale S (S ⊗[Ad] Yd) := inferInstance
    have h1d_unit : IsUnit ((1 : S) ⊗ₜ[R[X]] y1JAlgHom R L h4 d : B) := by
      have htmul : (1 : S) ⊗ₜ[R[X]] y1JAlgHom R L h4 d =
          algebraMap R[X] S d ⊗ₜ[R[X]] (1 : Y1CoordRing R L) := by
        have hdY : y1JAlgHom R L h4 d = d • (1 : Y1CoordRing R L) := by
          rw [Algebra.smul_def, mul_one]; exact (RingHom.congr_fun hY1 d).symm
        have hdS : algebraMap R[X] S d = d • (1 : S) := by
          rw [Algebra.smul_def, mul_one]
        rw [hdY, hdS, TensorProduct.smul_tmul]
      rw [htmul]
      exact hd_unit.map (Algebra.TensorProduct.includeLeft (R := R[X]) (S := R[X]) (A := S)
        (B := Y1CoordRing R L)).toRingHom
    let fwd : B →ₐ[S] S ⊗[Ad] Yd :=
      Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
        { toRingHom :=
            (Algebra.TensorProduct.includeRight (R := Ad) (A := S) (B := Yd)).toRingHom.comp
              (algebraMap (Y1CoordRing R L) Yd)
          commutes' := fun p ↦ by
            change (1 : S) ⊗ₜ[Ad] algebraMap (Y1CoordRing R L) Yd
                (algebraMap R[X] (Y1CoordRing R L) p) =
              algebraMap R[X] S p ⊗ₜ[Ad] (1 : Yd)
            have hmap : algebraMap (Y1CoordRing R L) Yd (algebraMap R[X] (Y1CoordRing R L) p) =
                algebraMap Ad Yd (algebraMap R[X] Ad p) := by
              rw [hY1]
              exact (IsLocalization.map_eq _ p).symm
            rw [hmap, ← mul_one (algebraMap Ad Yd _), ← Algebra.smul_def,
              ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
              ← IsScalarTower.algebraMap_apply R[X] Ad S] }
        (fun _ _ ↦ Commute.all _ _)
    let bwdY : Yd →+* B :=
      IsLocalization.Away.lift (y1JAlgHom R L h4 d)
        (g := (Algebra.TensorProduct.includeRight (R := R[X]) (A := S)
          (B := Y1CoordRing R L)).toRingHom)
        h1d_unit
    have hbwdY_img : ∀ w : Y1CoordRing R L,
        bwdY (algebraMap (Y1CoordRing R L) Yd w) = (1 : S) ⊗ₜ[R[X]] w := fun w ↦
      IsLocalization.Away.lift_eq (y1JAlgHom R L h4 d)
        (g := (Algebra.TensorProduct.includeRight (R := R[X]) (A := S)
          (B := Y1CoordRing R L)).toRingHom)
        h1d_unit w
    have hbwdY_poly : ∀ q : R[X],
        bwdY (algebraMap Ad Yd (algebraMap R[X] Ad q)) =
          algebraMap S B (algebraMap R[X] S q) := fun q ↦ by
      have hmap : algebraMap Ad Yd (algebraMap R[X] Ad q) =
          algebraMap (Y1CoordRing R L) Yd (y1JAlgHom R L h4 q) := IsLocalization.map_eq _ q
      rw [hmap, hbwdY_img]
      have hqY : y1JAlgHom R L h4 q = q • (1 : Y1CoordRing R L) := by
        rw [Algebra.smul_def, mul_one]; exact (RingHom.congr_fun hY1 q).symm
      change (1 : S) ⊗ₜ[R[X]] y1JAlgHom R L h4 q =
        (algebraMap R[X] S q) ⊗ₜ[R[X]] (1 : Y1CoordRing R L)
      rw [hqY, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    have hAdB : ∀ x : Ad, algebraMap Ad B x = algebraMap S B (algebraMap Ad S x) := fun _ ↦ rfl
    let bwd : S ⊗[Ad] Yd →ₐ[S] B :=
      Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
        { toRingHom := bwdY
          commutes' := fun a ↦ by
            refine Localization.induction_on a fun ⟨p, s⟩ ↦ ?_
            obtain ⟨k, hk⟩ := s.2
            have hs_eq : (s : R[X]) = d ^ k := hk.symm
            have hunit : IsUnit (algebraMap Ad S (algebraMap R[X] Ad s.1)) := by
              rw [← IsScalarTower.algebraMap_apply R[X] Ad S, hs_eq, map_pow]
              exact hd_unit.pow k
            have hunitB : IsUnit (algebraMap Ad B (algebraMap R[X] Ad s.1)) := by
              rw [hAdB]; exact hunit.map (algebraMap S B)
            apply hunitB.mul_right_cancel
            have h1 : bwdY (algebraMap Ad Yd (algebraMap R[X] Ad s.1)) =
                algebraMap Ad B (algebraMap R[X] Ad s.1) := by
              rw [hbwdY_poly s.1, hAdB, ← IsScalarTower.algebraMap_apply R[X] Ad S]
            have hspec : (Localization.mk p s : Ad) * algebraMap R[X] Ad s.1 =
                algebraMap R[X] Ad p := by
              rw [Localization.mk_eq_mk', mul_comm]
              exact IsLocalization.mk'_spec' Ad p s
            calc bwdY (algebraMap Ad Yd (Localization.mk p s)) *
                  algebraMap Ad B (algebraMap R[X] Ad s.1)
                = bwdY (algebraMap Ad Yd (Localization.mk p s)) *
                  bwdY (algebraMap Ad Yd (algebraMap R[X] Ad s.1)) := by rw [← h1]
              _ = bwdY (algebraMap Ad Yd ((Localization.mk p s : Ad) *
                  algebraMap R[X] Ad s.1)) := by rw [← map_mul, ← map_mul]
              _ = bwdY (algebraMap Ad Yd (algebraMap R[X] Ad p)) := by rw [hspec]
              _ = algebraMap Ad B (algebraMap R[X] Ad p) := by
                  rw [hbwdY_poly p, hAdB, ← IsScalarTower.algebraMap_apply R[X] Ad S]
              _ = algebraMap Ad B ((Localization.mk p s : Ad) *
                  algebraMap R[X] Ad s.1) := by rw [hspec]
              _ = algebraMap Ad B (Localization.mk p s) *
                  algebraMap Ad B (algebraMap R[X] Ad s.1) := map_mul _ _ _ }
        (fun _ _ ↦ Commute.all _ _)
    have hfwd_tmul : ∀ w : Y1CoordRing R L,
        fwd ((1 : S) ⊗ₜ[R[X]] w) = (1 : S) ⊗ₜ[Ad] algebraMap (Y1CoordRing R L) Yd w := fun w ↦ by
      change ((1 : S) ⊗ₜ[Ad] (1 : Yd)) * ((1 : S) ⊗ₜ[Ad] algebraMap (Y1CoordRing R L) Yd w) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul]
    have hbwd_tmul : ∀ z : Yd, bwd ((1 : S) ⊗ₜ[Ad] z) = bwdY z := fun z ↦ by
      change ((1 : S) ⊗ₜ[R[X]] (1 : Y1CoordRing R L)) * bwdY z = bwdY z
      rw [← Algebra.TensorProduct.one_def, one_mul]
    let eB : (S ⊗[Ad] Yd) ≃ₐ[S] B :=
      AlgEquiv.ofAlgHom bwd fwd
        (by
          apply Algebra.TensorProduct.ext
          · ext
          · ext y
            change bwd (fwd ((1 : S) ⊗ₜ[R[X]] y)) = (1 : S) ⊗ₜ[R[X]] y
            rw [hfwd_tmul, hbwd_tmul, hbwdY_img])
        (by
          apply Algebra.TensorProduct.ext
          · ext
          · ext z
            refine Localization.induction_on z fun ⟨y, s⟩ ↦ ?_
            obtain ⟨k, hk⟩ := s.2
            have hs_eq : (s : Y1CoordRing R L) = y1JAlgHom R L h4 d ^ k := hk.symm
            have hunit : IsUnit ((1 : S) ⊗ₜ[Ad] algebraMap (Y1CoordRing R L) Yd s.1 :
                S ⊗[Ad] Yd) := by
              have h1 : algebraMap (Y1CoordRing R L) Yd s.1 =
                  algebraMap Ad Yd (algebraMap R[X] Ad d ^ k) := by
                rw [hs_eq, ← map_pow, ← map_pow]
                exact (IsLocalization.map_eq _ (d ^ k)).symm
              rw [h1, ← mul_one (algebraMap Ad Yd _), ← Algebra.smul_def,
                ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, map_pow,
                ← IsScalarTower.algebraMap_apply R[X] Ad S]
              exact (hd_unit.pow k).map (Algebra.TensorProduct.includeLeft (R := Ad) (S := Ad)
                (A := S) (B := Yd)).toRingHom
            apply hunit.mul_right_cancel
            have hfb_img : ∀ w : Y1CoordRing R L,
                (fwd.comp bwd) ((1 : S) ⊗ₜ[Ad] algebraMap (Y1CoordRing R L) Yd w) =
                  (1 : S) ⊗ₜ[Ad] algebraMap (Y1CoordRing R L) Yd w := fun w ↦ by
              change fwd (bwd ((1 : S) ⊗ₜ[Ad] algebraMap (Y1CoordRing R L) Yd w)) = _
              rw [hbwd_tmul, hbwdY_img, hfwd_tmul]
            have hspec : (Localization.mk y s : Yd) * algebraMap (Y1CoordRing R L) Yd s.1 =
                algebraMap (Y1CoordRing R L) Yd y := by
              rw [Localization.mk_eq_mk', mul_comm]
              exact IsLocalization.mk'_spec' Yd y s
            change (fwd.comp bwd) ((1 : S) ⊗ₜ[Ad] Localization.mk y s) *
                ((1 : S) ⊗ₜ[Ad] algebraMap (Y1CoordRing R L) Yd s.1) =
              ((1 : S) ⊗ₜ[Ad] Localization.mk y s) *
                ((1 : S) ⊗ₜ[Ad] algebraMap (Y1CoordRing R L) Yd s.1)
            calc (fwd.comp bwd) ((1 : S) ⊗ₜ[Ad] Localization.mk y s) *
                  ((1 : S) ⊗ₜ[Ad] algebraMap (Y1CoordRing R L) Yd s.1)
                = (fwd.comp bwd) ((1 : S) ⊗ₜ[Ad] Localization.mk y s) *
                  (fwd.comp bwd) ((1 : S) ⊗ₜ[Ad] algebraMap (Y1CoordRing R L) Yd s.1) := by
                    rw [hfb_img s.1]
              _ = (fwd.comp bwd) (((1 : S) ⊗ₜ[Ad] Localization.mk y s) *
                  ((1 : S) ⊗ₜ[Ad] algebraMap (Y1CoordRing R L) Yd s.1)) := (map_mul _ _ _).symm
              _ = (fwd.comp bwd) ((1 : S) ⊗ₜ[Ad] algebraMap (Y1CoordRing R L) Yd y) := by
                    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hspec]
              _ = (1 : S) ⊗ₜ[Ad] algebraMap (Y1CoordRing R L) Yd y := hfb_img y
              _ = ((1 : S) ⊗ₜ[Ad] Localization.mk y s) *
                  ((1 : S) ⊗ₜ[Ad] algebraMap (Y1CoordRing R L) Yd s.1) := by
                    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hspec])
    exact Algebra.Etale.of_equiv eB
  let Λ := WithAbs (laurentAbs (FractionRing R))
  let Ω := AlgebraicClosure Λ
  let : Algebra S Ω :=
    (((algebraMap Λ Ω).comp (tateLaurentToAbs R)).comp (tateJBaseEquiv R L).toRingHom).toAlgebra
  have hSΩ : Function.Injective (algebraMap S Ω) :=
    ((algebraMap Λ Ω).injective.comp (tateLaurentToAbs_injective R)).comp
      (tateJBaseEquiv R L).injective
  exact bijective_pi_of_finiteEtale_sections hSΩ (tateSectionSL ζ h4 hLR hζ hY1)
    (tateSectionSL_injective ζ h4 hLR hζ hY1)
    (fun τ ↦ tateSectionSL_exhaustive_algClosure ζ h4 hLR hζ hY1 rfl τ)

end TateCompleteSplitting

/-! ### 3. `Multiplicative (ZMod L)` Galois-Shear Action and Equivariance -/

section TateGaloisEquivariance

variable {R : Type u} [CommRing R] [IsDomain R] {L : ℕ} [NeZero L]

omit [IsDomain R] in
/-- Rescaling automorphism of `R⟦X⟧` sending `X ↦ ζ ^ g.toAdd.val * X`. -/
noncomputable def tateGaloisActPS (ζ : R) (hζ : IsPrimitiveRoot ζ L)
    (g : Multiplicative (ZMod L)) : R⟦X⟧ ≃+* R⟦X⟧ :=
  RingEquiv.ofRingHom
    (PowerSeries.rescale (ζ ^ g.toAdd.val))
    (PowerSeries.rescale (ζ ^ (-g.toAdd).val))
    (by
      ext f n
      simp only [RingHom.comp_apply, RingHom.id_apply, PowerSeries.coeff_rescale]
      rw [← mul_assoc, ← mul_pow, zeta_pow_val_add_neg_val hζ g.toAdd, one_pow, one_mul])
    (by
      ext f n
      simp only [RingHom.comp_apply, RingHom.id_apply, PowerSeries.coeff_rescale]
      rw [← mul_assoc, ← mul_pow, mul_comm (ζ ^ (-g.toAdd).val),
        zeta_pow_val_add_neg_val hζ g.toAdd, one_pow, one_mul])

omit [IsDomain R] in
theorem tateGaloisActPS_apply (ζ : R) (hζ : IsPrimitiveRoot ζ L)
    (g : Multiplicative (ZMod L)) (f : R⟦X⟧) :
    tateGaloisActPS ζ hζ g f = PowerSeries.rescale (ζ ^ g.toAdd.val) f := by rfl

omit [IsDomain R] in
theorem tateGaloisActPS_comp_tateQMap (ζ : R) (hζ : IsPrimitiveRoot ζ L)
    (g : Multiplicative (ZMod L)) (f : ℤ⟦X⟧) :
    tateGaloisActPS ζ hζ g (tateQMap R L f) = tateQMap R L f := by
  have hpow : (ζ ^ g.toAdd.val) ^ L = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  ext n
  rw [tateGaloisActPS_apply, PowerSeries.coeff_rescale]
  by_cases hdvd : L ∣ n
  · obtain ⟨m, rfl⟩ := hdvd
    rw [pow_mul, hpow, one_pow, one_mul]
  · have hzero : PowerSeries.coeff n (tateQMap R L f) = 0 := by
      have h0 : PowerSeries.constantCoeff ((PowerSeries.X : R⟦X⟧) ^ L) = 0 := by
        simp [NeZero.ne L]
      have hs := PowerSeries.HasSubst.of_constantCoeff_zero h0
      rw [tateQMap_apply, PowerSeries.coeff_subst' hs]
      refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
      rw [← pow_mul, PowerSeries.coeff_X_pow]
      have hne : n ≠ L * k := fun h ↦ hdvd ⟨k, h⟩
      rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, smul_zero]
    rw [hzero, mul_zero]

omit [IsDomain R] in
/-- Induced automorphism of `TateLaurentRing R = R⟦X⟧[X⁻¹]` sending `X ↦ ζ ^ g.toAdd.val * X`. -/
noncomputable def tateGaloisActSL (ζ : R) (hζ : IsPrimitiveRoot ζ L)
    (g : Multiplicative (ZMod L)) : TateLaurentRing R ≃+* TateLaurentRing R :=
  let hX (a : ZMod L) : IsUnit (algebraMap R⟦X⟧ (TateLaurentRing R)
      (PowerSeries.rescale (ζ ^ a.val) PowerSeries.X)) := by
    rw [PowerSeries.rescale_X, map_mul]
    have hζu : IsUnit (ζ ^ a.val) :=
      IsUnit.of_mul_eq_one (ζ ^ (-a).val) (zeta_pow_val_add_neg_val hζ a)
    exact (hζu.map ((algebraMap R⟦X⟧ (TateLaurentRing R)).comp PowerSeries.C)).mul
      (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧))
  let fwd : TateLaurentRing R →+* TateLaurentRing R :=
    IsLocalization.Away.lift (PowerSeries.X : R⟦X⟧)
      (g := (algebraMap R⟦X⟧ (TateLaurentRing R)).comp (tateGaloisActPS ζ hζ g).toRingHom)
      (by simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        tateGaloisActPS_apply] using hX g.toAdd)
  let bwd : TateLaurentRing R →+* TateLaurentRing R :=
    IsLocalization.Away.lift (PowerSeries.X : R⟦X⟧)
      (g := (algebraMap R⟦X⟧ (TateLaurentRing R)).comp (tateGaloisActPS ζ hζ g⁻¹).toRingHom)
      (by simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        tateGaloisActPS_apply, toAdd_inv] using hX (-g.toAdd))
  RingEquiv.ofRingHom fwd bwd
    (by
      apply IsLocalization.ringHom_ext (Submonoid.powers (PowerSeries.X : R⟦X⟧))
      ext f
      simp only [RingHom.comp_apply, RingHom.id_apply, fwd, bwd, IsLocalization.Away.lift_eq]
      change algebraMap R⟦X⟧ (TateLaurentRing R)
        (PowerSeries.rescale (ζ ^ g.toAdd.val) (PowerSeries.rescale (ζ ^ (-g.toAdd).val) f)) = _
      have hcomp : PowerSeries.rescale (ζ ^ g.toAdd.val)
          (PowerSeries.rescale (ζ ^ (-g.toAdd).val) f) = f := by
        ext n
        rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, ← mul_assoc, ← mul_pow,
          zeta_pow_val_add_neg_val hζ g.toAdd, one_pow, one_mul]
      rw [hcomp])
    (by
      apply IsLocalization.ringHom_ext (Submonoid.powers (PowerSeries.X : R⟦X⟧))
      ext f
      simp only [RingHom.comp_apply, RingHom.id_apply, fwd, bwd, IsLocalization.Away.lift_eq]
      change algebraMap R⟦X⟧ (TateLaurentRing R)
        (PowerSeries.rescale (ζ ^ (-g.toAdd).val) (PowerSeries.rescale (ζ ^ g.toAdd.val) f)) = _
      have hcomp : PowerSeries.rescale (ζ ^ (-g.toAdd).val)
          (PowerSeries.rescale (ζ ^ g.toAdd.val) f) = f := by
        ext n
        rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, ← mul_assoc, ← mul_pow,
          mul_comm (ζ ^ (-g.toAdd).val), zeta_pow_val_add_neg_val hζ g.toAdd, one_pow, one_mul]
      rw [hcomp])

omit [IsDomain R] in
theorem tateGaloisActSL_algebraMap (ζ : R) (hζ : IsPrimitiveRoot ζ L)
    (g : Multiplicative (ZMod L)) (f : R⟦X⟧) :
    tateGaloisActSL ζ hζ g (algebraMap R⟦X⟧ (TateLaurentRing R) f) =
      algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.rescale (ζ ^ g.toAdd.val) f) := by
  simp only [tateGaloisActSL, RingEquiv.ofRingHom_apply, IsLocalization.Away.lift_eq]
  rfl

omit [IsDomain R] in
@[simp]
theorem tateGaloisActSL_algebraMap_R (ζ : R) (hζ : IsPrimitiveRoot ζ L)
    (g : Multiplicative (ZMod L)) (r : R) :
    tateGaloisActSL ζ hζ g (algebraMap R (TateLaurentRing R) r) =
      algebraMap R (TateLaurentRing R) r := by
  change tateGaloisActSL ζ hζ g (algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.C r)) =
    algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.C r)
  rw [tateGaloisActSL_algebraMap, rescale_C_eq]

omit [IsDomain R] in
theorem tateCurveSL_map_tateGaloisActSL (ζ : R) (hζ : IsPrimitiveRoot ζ L)
    (g : Multiplicative (ZMod L)) :
    (tateCurveSL R L).map (tateGaloisActSL ζ hζ g).toRingHom = tateCurveSL R L := by
  have hPS : (tateCurvePS R L).map (tateGaloisActPS ζ hζ g).toRingHom = tateCurvePS R L :=
    tateCurvePS_map_eq_self _ (tateGaloisActPS_comp_tateQMap ζ hζ g)
  have hcomp : (tateGaloisActSL ζ hζ g).toRingHom.comp (algebraMap R⟦X⟧ (TateLaurentRing R)) =
      (algebraMap R⟦X⟧ (TateLaurentRing R)).comp (tateGaloisActPS ζ hζ g).toRingHom := by
    ext f
    simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      tateGaloisActPS_apply] using tateGaloisActSL_algebraMap ζ hζ g f
  exact tateCurveSL_map_eq_self _ _ hPS hcomp

/-- The shear action of `Multiplicative (ZMod L)` on `TateIndex L`, induced by
`(a, b) ↦ (a + g.toAdd * b, b)` modulo `{±1}`. -/
noncomputable def tateShear (h4 : 4 ≤ L) (g : Multiplicative (ZMod L)) (p : TateIndex L) :
    TateIndex L :=
  tateRep h4 (p.1.1 + g.toAdd * p.1.2, p.1.2) (by
    let e : (ZMod L × ZMod L) ≃+ (ZMod L × ZMod L) :=
      { toFun := fun x ↦ (x.1 + g.toAdd * x.2, x.2)
        invFun := fun x ↦ (x.1 - g.toAdd * x.2, x.2)
        left_inv := fun ⟨a, b⟩ ↦ by ext <;> simp
        right_inv := fun ⟨a, b⟩ ↦ by ext <;> simp
        map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by ext <;> [simp; rfl]; ring }
    simpa [e] using (e.addOrderOf_eq p.1).trans p.order_eq)

@[simp]
theorem tateShear_one (h4 : 4 ≤ L) (p : TateIndex L) : tateShear h4 1 p = p := by
  apply TateIndex.ext
  have hsimp : (p.1.1 + (1 : Multiplicative (ZMod L)).toAdd * p.1.2, p.1.2) = p.1 := by
    ext <;> simp
  have h := tateRep_val_eq_or_neg h4 (p.1.1 + (1 : Multiplicative (ZMod L)).toAdd * p.1.2, p.1.2)
    (by simpa [hsimp] using p.order_eq)
  change (tateShear h4 1 p).1 = p.1
  have hval : (tateShear h4 1 p).1 = p.1 ∨ (tateShear h4 1 p).1 = -p.1 := by
    simpa [tateShear, hsimp] using h
  rcases hval with heq | hneg
  · exact heq
  · exfalso
    have h1 : tateLexLt p.1 (-p.1) := p.lex_lt
    have h2 : tateLexLt (-p.1) p.1 := by
      have hlt := (tateShear h4 1 p).lex_lt
      rw [hneg, neg_neg] at hlt
      exact hlt
    rcases h1 with a | ⟨aeq, alt⟩ <;> rcases h2 with b | ⟨beq, blt⟩
    · exact lt_asymm a b
    · exact a.ne beq.symm
    · exact b.ne aeq.symm
    · exact lt_asymm alt blt

theorem tateShear_mul (h4 : 4 ≤ L) (g₁ g₂ : Multiplicative (ZMod L)) (p : TateIndex L) :
    tateShear h4 (g₁ * g₂) p = tateShear h4 g₁ (tateShear h4 g₂ p) := by
  rw [tateShear, tateShear, tateRep_eq_iff]
  have h2 := tateRep_val_eq_or_neg h4 (p.1.1 + g₂.toAdd * p.1.2, p.1.2) (by
    let e : (ZMod L × ZMod L) ≃+ (ZMod L × ZMod L) :=
      { toFun := fun x ↦ (x.1 + g₂.toAdd * x.2, x.2)
        invFun := fun x ↦ (x.1 - g₂.toAdd * x.2, x.2)
        left_inv := fun ⟨a, b⟩ ↦ by ext <;> simp
        right_inv := fun ⟨a, b⟩ ↦ by ext <;> simp
        map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by ext <;> [simp; rfl]; ring }
    simpa [e] using (e.addOrderOf_eq p.1).trans p.order_eq)
  have h2' : (tateShear h4 g₂ p).1 = (p.1.1 + g₂.toAdd * p.1.2, p.1.2) ∨
      (tateShear h4 g₂ p).1 = -(p.1.1 + g₂.toAdd * p.1.2, p.1.2) := h2
  rcases h2' with hpos | hneg
  · left
    rw [hpos, toAdd_mul]
    ext <;> [ring; rfl]
  · right
    rw [hneg, toAdd_mul]
    ext <;> [simp; simp]; ring

/-- **Galois-shear equivariance**: the `Multiplicative (ZMod L)` rescaling action `X ↦ ζ^g * X`
on `S_L = TateLaurentRing R` acts on the Tate sections `tateY1RingHom` via `tateShear`. -/
theorem tateGaloisActSL_tateY1RingHom (ζ : R) (h4 : 4 ≤ L) (hLR : IsUnit (L : R))
    (hζ : IsPrimitiveRoot ζ L) (g : Multiplicative (ZMod L)) (p : TateIndex L)
    (y : Y1CoordRing R L) :
    tateGaloisActSL ζ hζ g (tateY1RingHom ζ h4 hLR hζ p y) =
      tateY1RingHom ζ h4 hLR hζ (tateShear h4 g p) y := by
  classical
  let φg := (tateGaloisActSL ζ hζ g).toRingHom
  have heqC : (tateCurveSL R L).map φg = tateCurveSL R L := tateCurveSL_map_tateGaloisActSL ζ hζ g
  let αBase : (tateEllObj R L).base ⟶ (tateEllObj R L).base :=
    Spec.map (CommRingCat.ofHom φg)
  let αTot : (tateEllObj R L).curve.carrier ⟶ (tateEllObj R L).curve.carrier :=
    ((tateCurveSL R L).toEllipticCurveGeomIso).hom ≫
      eqToHom (congrArg WeierstrassCurve.projModel heqC.symm) ≫
      (tateCurveSL R L).projModelBaseChange φg ≫
      ((tateCurveSL R L).toEllipticCurveGeomIso).inv
  have hαPB : IsPullback αTot (tateEllObj R L).curve.structureMap
      (tateEllObj R L).curve.structureMap αBase := by
    have hpb := (tateCurveSL R L).isPullback_projModelBaseChange φg
    refine hpb.of_iso
      ((((tateCurveSL R L).toEllipticCurveGeomIso).trans
        (eqToIso (congrArg WeierstrassCurve.projModel heqC.symm))).symm)
      ((tateCurveSL R L).toEllipticCurveGeomIso).symm (Iso.refl _) (Iso.refl _)
      ?_ ?_ ?_ ?_
    · dsimp only [αTot]
      simp only [Iso.symm_hom, Iso.trans_inv, eqToIso.inv]
      change (tateCurveSL R L).projModelBaseChange φg ≫
          (tateCurveSL R L).toEllipticCurveGeomIso.inv =
        (eqToHom (congrArg WeierstrassCurve.projModel heqC) ≫
          (tateCurveSL R L).toEllipticCurveGeomIso.inv) ≫
          (tateCurveSL R L).toEllipticCurveGeomIso.hom ≫
            eqToHom (congrArg WeierstrassCurve.projModel heqC.symm) ≫
              (tateCurveSL R L).projModelBaseChange φg ≫
                (tateCurveSL R L).toEllipticCurveGeomIso.inv
      rw [Category.assoc, Iso.inv_hom_id_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · simp only [Iso.symm_hom, Iso.trans_inv, eqToIso.inv, Iso.refl_hom]
      change ((tateCurveSL R L).map φg).projModelOver ≫ 𝟙 _ =
        (eqToHom (congrArg WeierstrassCurve.projModel heqC) ≫
          (tateCurveSL R L).toEllipticCurveGeomIso.inv) ≫
          (tateCurveSL R L).toEllipticCurveGeom.structureMap
      rw [Category.comp_id, Category.assoc,
        ← WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc]
      exact (WeierstrassCurve.eqToHom_projModelOver heqC).symm
    · simp only [Iso.symm_hom, Iso.refl_hom]
      change (tateCurveSL R L).projModelOver =
        (tateCurveSL R L).toEllipticCurveGeomIso.inv ≫
          (tateCurveSL R L).toEllipticCurveGeom.structureMap
      rw [← WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc]
    · change Spec.map (CommRingCat.ofHom φg) ≫ 𝟙 _ = 𝟙 _ ≫ Spec.map (CommRingCat.ofHom φg)
      simp
  have hα0 : (tateEllObj R L).curve.zero ≫ αTot = αBase ≫ (tateEllObj R L).curve.zero := by
    change (tateCurveSL R L).toEllipticCurveGeom.zero ≫
        ((tateCurveSL R L).toEllipticCurveGeomIso).hom ≫
        eqToHom (congrArg WeierstrassCurve.projModel heqC.symm) ≫
        (tateCurveSL R L).projModelBaseChange φg ≫
        ((tateCurveSL R L).toEllipticCurveGeomIso).inv =
      Spec.map (CommRingCat.ofHom φg) ≫ (tateCurveSL R L).toEllipticCurveGeom.zero
    rw [WeierstrassCurve.zero_toEllipticCurveGeomIso_hom_assoc]
    have hzeq : (tateCurveSL R L).projModelZero ≫
        eqToHom (congrArg WeierstrassCurve.projModel heqC.symm) =
        ((tateCurveSL R L).map φg).projModelZero := by
      have h := eqToHom_naturality (fun W' : WeierstrassCurve _ ↦ W'.projModelZero) heqC.symm
      simpa only [eqToHom_refl, Category.id_comp] using h
    rw [reassoc_of% hzeq, WeierstrassCurve.projModelZero_projModelBaseChange_assoc,
      ← WeierstrassCurve.zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  let α : tateEllObj R L ⟶ tateEllObj R L :=
    { base := αBase
      base_structureMap := by
        change Spec.map (CommRingCat.ofHom φg) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R (TateLaurentRing R))) =
          Spec.map (CommRingCat.ofHom (algebraMap R (TateLaurentRing R)))
        rw [← Spec.map_comp]
        congr 1; apply CommRingCat.hom_ext; ext r
        exact tateGaloisActSL_algebraMap_R ζ hζ g r
      total := αTot
      isPullback := hαPB
      zero_total := hα0 }
  -- Compute the pulled-back point `P' := pointsPullback hαPB hα0 (tatePointSL p)` by comparing
  -- with `tatePointSL (tateShear h4 g p)` (up to sign) via dominance of `Spec Λ ⟶ Spec S_L`.
  let q := tateShear h4 g p
  let P' := EllipticCurveGeom.pointsPullback hαPB hα0 (tatePointSL ζ hLR hζ p)
  have hP'_eq : P' = tatePointSL ζ hLR hζ q ∨ P' = (tatePointSL ζ hLR hζ q)⁻¹ := by
    let Λ := WithAbs (laurentAbs (FractionRing R))
    let qΛ := tateParamAbs R L
    let hq := norm_tateParamAbs_lt_one R L
    let WΛ := TauCeti.tateCurveAt qΛ hq
    let φSpec := tateAbsSpecMap R L
    have hdom : IsSchemeTheoreticallyDominant φSpec := by
      rw [show φSpec = Spec.map (CommRingCat.ofHom (tateLaurentToAbs R)) from
        tateAbsSpecMap_def R L]
      exact (AlgebraicGeometry.isSchemeTheoreticallyDominant_SpecMap_iff _).mpr
        (tateLaurentToAbs_injective R)
    have heqW := tateCurveSL_map_tateLaurentToAbs R L
    let gSL := tatePullbackAbsMap R L
    have hgSL := isPullback_tatePullbackAbsMap R L
    have h0SL := zero_tatePullbackAbsMap R L
    -- Compute coordinates of `P'` in `R⟦X⟧`: rescaling `tatePointX p`, `tatePointY p` by `ζ^g`.
    let rX : R⟦X⟧ := PowerSeries.rescale (ζ ^ g.toAdd.val) (tatePointX ζ hLR hζ p)
    let rY : R⟦X⟧ := PowerSeries.rescale (ζ ^ g.toAdd.val) (tatePointY ζ hLR hζ p)
    have hreq : (tateCurvePS R L).toAffine.Equation rX rY := by
      have h := (equation_tatePoint ζ hLR hζ p).map (tateGaloisActPS ζ hζ g).toRingHom
      have hPS : (tateCurvePS R L).map (tateGaloisActPS ζ hζ g).toRingHom = tateCurvePS R L :=
        tateCurvePS_map_eq_self _ (tateGaloisActPS_comp_tateQMap ζ hζ g)
      dsimp only [WeierstrassCurve.Affine.map] at h
      rw [hPS] at h
      exact h
    have hP'_aff : P' = Over.homMk
        ((tateCurveSL R L).projModelAffinePoint (hreq.map (algebraMap R⟦X⟧ (TateLaurentRing R))) ≫
          ((tateCurveSL R L).toEllipticCurveGeomIso).inv)
        (by
          change ((tateCurveSL R L).projModelAffinePoint _ ≫
            ((tateCurveSL R L).toEllipticCurveGeomIso).inv) ≫
            (tateCurveSL R L).toEllipticCurveGeom.structureMap = 𝟙 _
          rw [Category.assoc, ← WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver,
            Iso.inv_hom_id_assoc]
          exact WeierstrassCurve.projModelAffinePoint_projModelOver _) := by
      rw [eq_comm, EllipticCurveGeom.eq_pointsPullback_iff]
      simp only [Over.homMk_left, tatePointSL_left]
      change ((tateCurveSL R L).projModelAffinePoint
            (hreq.map (algebraMap R⟦X⟧ (TateLaurentRing R))) ≫
            (tateCurveSL R L).toEllipticCurveGeomIso.inv) ≫
          (tateCurveSL R L).toEllipticCurveGeomIso.hom ≫
            eqToHom (congrArg WeierstrassCurve.projModel heqC.symm) ≫
              (tateCurveSL R L).projModelBaseChange φg ≫
                (tateCurveSL R L).toEllipticCurveGeomIso.inv =
        Spec.map (CommRingCat.ofHom φg) ≫
          (tateCurveSL R L).projModelAffinePoint
            ((equation_tatePoint ζ hLR hζ p).map (algebraMap R⟦X⟧ (TateLaurentRing R))) ≫
            (tateCurveSL R L).toEllipticCurveGeomIso.inv
      rw [Category.assoc, Iso.inv_hom_id_assoc]
      have htr : (tateCurveSL R L).projModelAffinePoint
            (hreq.map (algebraMap R⟦X⟧ (TateLaurentRing R))) ≫
            eqToHom (congrArg WeierstrassCurve.projModel heqC.symm) =
          ((tateCurveSL R L).map φg).projModelAffinePoint
            (((equation_tatePoint ζ hLR hζ p).map
              (algebraMap R⟦X⟧ (TateLaurentRing R))).map φg) := by
        have hnat : ∀ (W₁ W₂ : WeierstrassCurve (TateLaurentRing R)) (hW : W₁ = W₂)
            {x₁ y₁ x₂ y₂ : TateLaurentRing R} (he1 : W₁.toAffine.Equation x₁ y₁)
            (he2 : W₂.toAffine.Equation x₂ y₂), x₁ = x₂ → y₁ = y₂ →
            W₂.projModelAffinePoint he2 ≫ eqToHom (congrArg WeierstrassCurve.projModel hW.symm) =
              W₁.projModelAffinePoint he1 := by
          rintro W₁ _ rfl x₁ y₁ _ _ he1 he2 rfl rfl; simp
        exact hnat _ _ heqC _ _ (tateGaloisActSL_algebraMap ζ hζ g _)
          (tateGaloisActSL_algebraMap ζ hζ g _)
      have hbase := WeierstrassCurve.projModelAffinePoint_projModelBaseChange
        (W := tateCurveSL R L) φg
        ((equation_tatePoint ζ hLR hζ p).map (algebraMap R⟦X⟧ (TateLaurentRing R)))
      rw [reassoc_of% htr, reassoc_of% hbase]
    -- Check `rX`, `rY` under `powerSeriesToLaurentAbs φ`: they match `(p.1.1 + g*p.1.2, p.1.2)`.
    let p' : ZMod L × ZMod L := (p.1.1 + g.toAdd * p.1.2, p.1.2)
    have hP'_abs : (WΛ.toEllipticCurveGeomPointsMulEquiv
        (EllipticCurveGeom.pointsPullback hgSL h0SL P')).toAdd =
        TauCeti.tateUniformizationHom qΛ hq
          (Additive.ofMul (tateParamQuotHom ζ hζ (Multiplicative.ofAdd p'))) := by
      have hrXY := tatePoint_rescale_toAbs ζ hLR hζ g p
      let _ : CommGroup (Λˣ ⧸ Subgroup.zpowers qΛ) := instCommGroupTateParamQuot
      have hu_ne : QuotientGroup.mk (tateParamOfPair ζ hζ p') ≠
          (1 : Λˣ ⧸ Subgroup.zpowers qΛ) := by
        intro hmk1
        have hp'0 : p' = 0 := Multiplicative.ofAdd.injective
          (tateParamQuotHom_injective ζ hζ
            ((tateParamQuotHom_apply ζ hζ (Multiplicative.ofAdd p')).trans
              (hmk1.trans (map_one _).symm)))
        have hord : addOrderOf p' = L := by
          let e : (ZMod L × ZMod L) ≃+ (ZMod L × ZMod L) :=
            { toFun := fun x ↦ (x.1 + g.toAdd * x.2, x.2)
              invFun := fun x ↦ (x.1 - g.toAdd * x.2, x.2)
              left_inv := fun ⟨a, b⟩ ↦ by ext <;> simp
              right_inv := fun ⟨a, b⟩ ↦ by ext <;> simp
              map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by ext <;> [simp; rfl]; ring }
          simpa [e, p'] using (e.addOrderOf_eq p.1).trans p.order_eq
        rw [hp'0, addOrderOf_zero] at hord
        omega
      have hx_eq : tateLaurentToAbs R (algebraMap R⟦X⟧ (TateLaurentRing R) rX) =
          TauCeti.tateUniformizationX qΛ (tateParamOfPair ζ hζ p') := by
        rw [tateLaurentToAbs_algebraMap]; exact hrXY.1
      have hy_eq : tateLaurentToAbs R (algebraMap R⟦X⟧ (TateLaurentRing R) rY) =
          TauCeti.tateUniformizationY qΛ (tateParamOfPair ζ hζ p') := by
        rw [tateLaurentToAbs_algebraMap]; exact hrXY.2
      have haff : WΛ.toAffine.Equation
          (TauCeti.tateUniformizationX qΛ (tateParamOfPair ζ hζ p'))
          (TauCeti.tateUniformizationY qΛ (tateParamOfPair ζ hζ p')) := by
        have h := (hreq.map (algebraMap R⟦X⟧ (TateLaurentRing R))).map (tateLaurentToAbs R)
        dsimp only [WeierstrassCurve.Affine.map] at h
        dsimp only [WΛ]
        rw [← hx_eq, ← hy_eq, ← heqW]; exact h
      have hpt_eq : EllipticCurveGeom.pointsPullback hgSL h0SL P' =
          Over.homMk (WΛ.projModelAffinePoint haff ≫ (WΛ.toEllipticCurveGeomIso).inv)
            (by
              change (WΛ.projModelAffinePoint haff ≫ (WΛ.toEllipticCurveGeomIso).inv) ≫
                WΛ.toEllipticCurveGeom.structureMap = 𝟙 _
              rw [Category.assoc, ← WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver,
                Iso.inv_hom_id_assoc]
              exact WeierstrassCurve.projModelAffinePoint_projModelOver _) := by
        rw [eq_comm, EllipticCurveGeom.eq_pointsPullback_iff]
        simp only [Over.homMk_left, hP'_aff]
        rw [tatePullbackAbsMap_def, tateAbsSpecMap_def]
        change (WΛ.projModelAffinePoint haff ≫ WΛ.toEllipticCurveGeomIso.inv) ≫
            WΛ.toEllipticCurveGeomIso.hom ≫
              eqToHom (congrArg WeierstrassCurve.projModel heqW.symm) ≫
                (tateCurveSL R L).projModelBaseChange (tateLaurentToAbs R) ≫
                  (tateCurveSL R L).toEllipticCurveGeomIso.inv =
          Spec.map (CommRingCat.ofHom (tateLaurentToAbs R)) ≫
            (tateCurveSL R L).projModelAffinePoint
              (hreq.map (algebraMap R⟦X⟧ (TateLaurentRing R))) ≫
              (tateCurveSL R L).toEllipticCurveGeomIso.inv
        rw [Category.assoc, Iso.inv_hom_id_assoc]
        have htr : WΛ.projModelAffinePoint haff ≫
            eqToHom (congrArg WeierstrassCurve.projModel heqW.symm) =
            ((tateCurveSL R L).map (tateLaurentToAbs R)).projModelAffinePoint
              ((hreq.map (algebraMap R⟦X⟧ (TateLaurentRing R))).map (tateLaurentToAbs R)) := by
          have hnat : ∀ (W₁ W₂ : WeierstrassCurve Λ) (hW : W₁ = W₂) {x₁ y₁ x₂ y₂ : Λ}
              (he1 : W₁.toAffine.Equation x₁ y₁) (he2 : W₂.toAffine.Equation x₂ y₂),
              x₁ = x₂ → y₁ = y₂ →
              W₂.projModelAffinePoint he2 ≫ eqToHom (congrArg WeierstrassCurve.projModel hW.symm) =
                W₁.projModelAffinePoint he1 := by
            rintro W₁ _ rfl x₁ y₁ _ _ he1 he2 rfl rfl; simp
          exact hnat _ _ heqW _ _ hx_eq hy_eq
        have hbase := WeierstrassCurve.projModelAffinePoint_projModelBaseChange
          (W := tateCurveSL R L) (tateLaurentToAbs R)
          (hreq.map (algebraMap R⟦X⟧ (TateLaurentRing R)))
        rw [reassoc_of% htr, reassoc_of% hbase]
      rw [hpt_eq, WeierstrassCurve.toAdd_toEllipticCurveGeomPointsMulEquiv]
      simp only [Over.homMk_left, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [projModelPointsEquiv_projModelAffinePoint WΛ haff, TauCeti.tateUniformizationHom_apply,
        toMul_ofMul, tateParamQuotHom_apply, toAdd_ofAdd]
      rw [TauCeti.tateUniformization_of_ne_one qΛ hq hu_ne, WeierstrassCurve.Affine.Point.mk]
      simp only [TauCeti.tateQuotientCoordinates_mk]
    have hp'_ord : addOrderOf p' = L := by
      let e : (ZMod L × ZMod L) ≃+ (ZMod L × ZMod L) :=
        { toFun := fun x ↦ (x.1 + g.toAdd * x.2, x.2)
          invFun := fun x ↦ (x.1 - g.toAdd * x.2, x.2)
          left_inv := fun ⟨a, b⟩ ↦ by ext <;> simp
          right_inv := fun ⟨a, b⟩ ↦ by ext <;> simp
          map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by ext <;> [simp; rfl]; ring }
      simpa [e, p'] using (e.addOrderOf_eq p.1).trans p.order_eq
    rcases tateRep_val_eq_or_neg h4 p' hp'_ord with hpos | hneg
    · left
      apply Over.OverMorphism.ext
      refine TauCeti.ext_of_isSchemeTheoreticallyDominant φSpec (tateEllObj R L).curve.structureMap
        (by simp) ?_
      have hΛ : EllipticCurveGeom.pointsPullback hgSL h0SL P' =
          EllipticCurveGeom.pointsPullback hgSL h0SL (tatePointSL ζ hLR hζ q) := by
        apply WΛ.toEllipticCurveGeomPointsMulEquiv.injective
        apply Multiplicative.toAdd.injective
        rw [hP'_abs, tatePointSL_pullback_abs ζ hLR hζ q]
        congr 3; exact congrArg Multiplicative.ofAdd hpos.symm
      have h3 := congrArg (fun x ↦ x.left ≫ gSL) hΛ
      rw [EllipticCurveGeom.pointsPullback_left_comp, EllipticCurveGeom.pointsPullback_left_comp]
        at h3
      exact h3
    · right
      apply Over.OverMorphism.ext
      refine TauCeti.ext_of_isSchemeTheoreticallyDominant φSpec (tateEllObj R L).curve.structureMap
        (by simp) ?_
      have hΛ : EllipticCurveGeom.pointsPullback hgSL h0SL P' =
          EllipticCurveGeom.pointsPullback hgSL h0SL (tatePointSL ζ hLR hζ q)⁻¹ := by
        apply WΛ.toEllipticCurveGeomPointsMulEquiv.injective
        apply Multiplicative.toAdd.injective
        rw [map_inv, map_inv, toAdd_inv, hP'_abs, tatePointSL_pullback_abs ζ hLR hζ q, ← map_neg,
          ← ofMul_inv, ← map_inv, ← ofAdd_neg]
        have hp'q : p' = -q.1 := by rw [show q.1 = -p' from hneg, neg_neg]
        rw [hp'q]
      have h3 := congrArg (fun x ↦ x.left ≫ gSL) hΛ
      rw [EllipticCurveGeom.pointsPullback_left_comp, EllipticCurveGeom.pointsPullback_left_comp]
        at h3
      exact h3
  -- Conclude `αBase ≫ (tateY1EllHom p).base = (tateY1EllHom q).base`.
  have hbase_eq : αBase ≫ (tateY1EllHom ζ h4 hLR hζ p).base =
      (tateY1EllHom ζ h4 hLR hζ q).base := by
    have hspec_q := tateY1EllHom_spec ζ h4 hLR hζ q
    rcases hP'_eq with hpos | hneg
    · have hspec_α : EllipticCurveGeom.pointsPullback
          ((α ≫ tateY1EllHom ζ h4 hLR hζ p) ≫ EllObj.yOneι (Spec (.of R)) L).isPullback
          ((α ≫ tateY1EllHom ζ h4 hLR hζ p) ≫ EllObj.yOneι (Spec (.of R)) L).zero_total
          (EllObj.universalTatePoint (Spec (.of R))) = tatePointSL ζ hLR hζ q := by
        rw [Category.assoc]
        have hcomp := EllipticCurveGeom.pointsPullback_comp
          ((tateY1EllHom ζ h4 hLR hζ p) ≫ EllObj.yOneι (Spec (.of R)) L).isPullback
          ((tateY1EllHom ζ h4 hLR hζ p) ≫ EllObj.yOneι (Spec (.of R)) L).zero_total
          hαPB hα0
          (EllObj.universalTatePoint (Spec (.of R)))
        rw [tateY1EllHom_spec ζ h4 hLR hζ p] at hcomp
        exact hcomp.trans hpos
      have heq := (EllObj.existsUnique_hom_yOne h4
        (isOfNaiveExactOrder_tatePointSL ζ hLR hζ q)).unique hspec_α hspec_q
      exact congrArg EllObj.Hom.base heq
    · have hneg_pb : IsPullback (tateEllObj R L).curve.neg (tateEllObj R L).curve.structureMap
          (tateEllObj R L).curve.structureMap (𝟙 _) :=
        IsPullback.of_horiz_isIso ⟨by simp⟩
      have hneg_0 : (tateEllObj R L).curve.zero ≫ (tateEllObj R L).curve.neg =
          𝟙 _ ≫ (tateEllObj R L).curve.zero := by simp
      let ν : tateEllObj R L ⟶ tateEllObj R L :=
        { base := 𝟙 _
          base_structureMap := Category.id_comp _
          total := (tateEllObj R L).curve.neg
          isPullback := hneg_pb
          zero_total := hneg_0 }
      have hspec_να : EllipticCurveGeom.pointsPullback
          ((ν ≫ α ≫ tateY1EllHom ζ h4 hLR hζ p) ≫ EllObj.yOneι (Spec (.of R)) L).isPullback
          ((ν ≫ α ≫ tateY1EllHom ζ h4 hLR hζ p) ≫ EllObj.yOneι (Spec (.of R)) L).zero_total
          (EllObj.universalTatePoint (Spec (.of R))) = tatePointSL ζ hLR hζ q := by
        rw [Category.assoc, Category.assoc]
        have h1 := EllipticCurveGeom.pointsPullback_comp
          (hαPB.paste_horiz
            ((tateY1EllHom ζ h4 hLR hζ p) ≫ EllObj.yOneι (Spec (.of R)) L).isPullback)
          (by
            rw [reassoc_of% hα0,
              ((tateY1EllHom ζ h4 hLR hζ p) ≫ EllObj.yOneι (Spec (.of R)) L).zero_total,
              Category.assoc])
          hneg_pb hneg_0
          (EllObj.universalTatePoint (Spec (.of R)))
        have h2 := EllipticCurveGeom.pointsPullback_comp
          ((tateY1EllHom ζ h4 hLR hζ p) ≫ EllObj.yOneι (Spec (.of R)) L).isPullback
          ((tateY1EllHom ζ h4 hLR hζ p) ≫ EllObj.yOneι (Spec (.of R)) L).zero_total
          hαPB hα0
          (EllObj.universalTatePoint (Spec (.of R)))
        rw [tateY1EllHom_spec ζ h4 hLR hζ p] at h2
        rw [h1, h2]
        change EllipticCurveGeom.pointsPullback hneg_pb hneg_0 P' = tatePointSL ζ hLR hζ q
        rw [hneg, eq_comm, EllipticCurveGeom.eq_pointsPullback_iff]
        have hinv : ((tatePointSL ζ hLR hζ q)⁻¹).left =
            (tatePointSL ζ hLR hζ q).left ≫ (tateEllObj R L).curve.neg := by
          rw [← zpow_neg_one, ← EllipticCurveGeom.comp_mulBy, Over.comp_left,
            EllipticCurveGeom.mulBy_neg_one_left]
        rw [hinv, Category.id_comp]
      have heq := (EllObj.existsUnique_hom_yOne h4
        (isOfNaiveExactOrder_tatePointSL ζ hLR hζ q)).unique hspec_να hspec_q
      simpa [ν, α] using congrArg EllObj.Hom.base heq
  -- Evaluate `appTop` on `hbase_eq`!
  have happ := congrArg (fun f : Spec (.of (TateLaurentRing R)) ⟶ _ ↦
    (Scheme.ΓSpecIso (.of (TateLaurentRing R))).hom.hom ((f.appTop).hom y)) hbase_eq
  have hnat : (Scheme.ΓSpecIso (.of (TateLaurentRing R))).hom.hom
      ((αBase.appTop).hom (((tateY1EllHom ζ h4 hLR hζ p).base.appTop).hom y)) =
      φg ((Scheme.ΓSpecIso (.of (TateLaurentRing R))).hom.hom
        (((tateY1EllHom ζ h4 hLR hζ p).base.appTop).hom y)) := by
    have hspec : αBase.appTop ≫ (Scheme.ΓSpecIso (.of (TateLaurentRing R))).hom =
        (Scheme.ΓSpecIso (.of (TateLaurentRing R))).hom ≫ CommRingCat.ofHom φg :=
      Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φg)
    exact congrArg (fun f : _ ⟶ CommRingCat.of (TateLaurentRing R) ↦
      f.hom (((tateY1EllHom ζ h4 hLR hζ p).base.appTop).hom y)) hspec
  rw [tateY1RingHom_apply, tateY1RingHom_apply]
  exact hnat.symm.trans happ

end TateGaloisEquivariance

end PaperLib.GaloisRepresentation.ModularNewform.ModularTateEquivariance
