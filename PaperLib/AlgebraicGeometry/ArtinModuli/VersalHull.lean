module

public import PaperLib.AlgebraicGeometry.ArtinModuli.SmallExtension

/-!
# Formally Smooth Transformations, Miniversal Hulls, Hull Rigidity, and Schlessinger's `(H4)`

For covariant functors `F, G : ArtinLocalAlg Λ k ⥤ Type w` over a commutative ring `Λ` and
residue field `k`, Schlessinger's hull theory studies formally smooth (versal) transformations
`η : F ⟶ G`, `k`-linear differentials `dη : t_F →ₗ[k] t_G`, and miniversal hulls. Using
small-extension factorizations and shearing from
`PaperLib.AlgebraicGeometry.ArtinModuli.SmallExtension`, this module establishes relative
lifting maps, formal smoothness and formal étaleness, small-extension reduction, objectwise
surjectivity, transfer of `(H1)` and `(H3)`, hull rigidity, and Schlessinger's `(H4)` isomorphism
theorem.

## Main declarations

- `TauCeti.Deformation.relativeLiftingMap`, `IsFormallySmoothNatTrans`, `IsFormallyEtaleNatTrans`,
  `schlessingerDifferential`, `schlessingerDifferentialEquiv`, `IsMiniversalHull`.
- `TauCeti.Deformation.isFormallySmoothNatTrans_iff_forall_isSmallExtension`,
  `isFormallyEtaleNatTrans_iff_forall_isSmallExtension`,
  `surjective_app_of_isFormallySmoothNatTrans`, `isFormallyEtaleNatTrans_iff_isIso`,
  `hasSchlessingerH1_of_isFormallySmoothNatTrans`, `miniversalHullTangentEquiv`,
  `hasSchlessingerH3_iff_of_isMiniversalHull`.
- `TauCeti.Deformation.PreservesSchlessingerPullbacks`, `dualNumbersPullbackEquiv`,
  `smallExtensionSelfPullbackEquiv`,
  `isIso_iff_isFormallySmoothNatTrans_and_injective_differential`,
  `isIso_iff_isMiniversalHull`,
  `isIso_of_isFormallySmoothNatTrans_comp_miniversalHull`,
  `isIso_iff_hasSchlessingerH4_of_isMiniversalHull`.
-/

@[expose] public section

open CategoryTheory Limits IsLocalRing Polynomial DualNumber TrivSqZeroExt

universe u v w

namespace TauCeti.Deformation

open ArtinLocalAlg

section RelativeLiftingAndHulls
variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]

/-- The *relative lifting map* `Φ_{η, p} : F(A') → F(A) ×_{G(A)} G(A')` attached to
`η : F ⟶ G` and `p : A' ⟶ A` in `ArtinLocalAlg Λ k`. -/
def relativeLiftingMap {F G : ArtinLocalAlg Λ k ⥤ Type w} (η : F ⟶ G)
    {A' A : ArtinLocalAlg Λ k} (p : A' ⟶ A) :
    F.obj A' → {q : F.obj A × G.obj A' // η.app A q.1 = G.map p q.2} :=
  fun x' ↦ ⟨(F.map p x', η.app A' x'), NatTrans.naturality_apply η p x'⟩

/-- Explicit tuple formula for `relativeLiftingMap η p x'`. -/
theorem relativeLiftingMap_def {F G : ArtinLocalAlg Λ k ⥤ Type w} (η : F ⟶ G)
    {A' A : ArtinLocalAlg Λ k} (p : A' ⟶ A) (x' : F.obj A') :
    relativeLiftingMap η p x' =
      ⟨(F.map p x', η.app A' x'), NatTrans.naturality_apply η p x'⟩ := rfl

/-- First coordinate of `relativeLiftingMap η p x'`. -/
@[simp, grind =] theorem relativeLiftingMap_apply_fst {F G : ArtinLocalAlg Λ k ⥤ Type w}
    (η : F ⟶ G) {A' A : ArtinLocalAlg Λ k} (p : A' ⟶ A) (x' : F.obj A') :
    (relativeLiftingMap η p x').1.1 = F.map p x' := rfl

/-- Second coordinate of `relativeLiftingMap η p x'`. -/
@[simp, grind =] theorem relativeLiftingMap_apply_snd {F G : ArtinLocalAlg Λ k ⥤ Type w}
    (η : F ⟶ G) {A' A : ArtinLocalAlg Λ k} (p : A' ⟶ A) (x' : F.obj A') :
    (relativeLiftingMap η p x').1.2 = η.app A' x' := rfl

/-- `η : F ⟶ G` is *formally smooth* (*versal*) if `relativeLiftingMap η p` is surjective along
every surjective morphism `p : A' ⟶ A`. -/
class IsFormallySmoothNatTrans {F G : ArtinLocalAlg Λ k ⥤ Type w} (η : F ⟶ G) : Prop where
  /-- Surjectivity of `relativeLiftingMap η p` along every surjective `p : A' ⟶ A`. -/
  surjective_relativeLiftingMap : ∀ {A' A : ArtinLocalAlg Λ k} (p : A' ⟶ A),
    Function.Surjective p.hom.left.hom → Function.Surjective (relativeLiftingMap η p)

/-- Characterization of `IsFormallySmoothNatTrans η` via relative lifting maps. -/
@[grind =] theorem isFormallySmoothNatTrans_iff {F G : ArtinLocalAlg Λ k ⥤ Type w}
    (η : F ⟶ G) : IsFormallySmoothNatTrans η ↔ ∀ {A' A : ArtinLocalAlg Λ k} (p : A' ⟶ A),
      Function.Surjective p.hom.left.hom → Function.Surjective (relativeLiftingMap η p) :=
  ⟨fun h ↦ h.surjective_relativeLiftingMap, fun h ↦ ⟨h⟩⟩

/-- `η : F ⟶ G` is *formally étale* if `relativeLiftingMap η p` is bijective along every
surjective morphism `p : A' ⟶ A`. -/
class IsFormallyEtaleNatTrans {F G : ArtinLocalAlg Λ k ⥤ Type w} (η : F ⟶ G) : Prop where
  /-- Bijectivity of `relativeLiftingMap η p` along every surjective `p : A' ⟶ A`. -/
  bijective_relativeLiftingMap : ∀ {A' A : ArtinLocalAlg Λ k} (p : A' ⟶ A),
    Function.Surjective p.hom.left.hom → Function.Bijective (relativeLiftingMap η p)

/-- Characterization of `IsFormallyEtaleNatTrans η` via relative lifting maps. -/
@[grind =] theorem isFormallyEtaleNatTrans_iff {F G : ArtinLocalAlg Λ k ⥤ Type w}
    (η : F ⟶ G) : IsFormallyEtaleNatTrans η ↔ ∀ {A' A : ArtinLocalAlg Λ k} (p : A' ⟶ A),
      Function.Surjective p.hom.left.hom → Function.Bijective (relativeLiftingMap η p) :=
  ⟨fun h ↦ h.bijective_relativeLiftingMap, fun h ↦ ⟨h⟩⟩

namespace IsFormallyEtaleNatTrans

/-- Every formally étale natural transformation is formally smooth. -/
instance toIsFormallySmoothNatTrans {F G : ArtinLocalAlg Λ k ⥤ Type w}
    (η : F ⟶ G) [h : IsFormallyEtaleNatTrans η] : IsFormallySmoothNatTrans η where
  surjective_relativeLiftingMap p hp := (h.bijective_relativeLiftingMap p hp).2

end IsFormallyEtaleNatTrans

/-- Induced `k`-linear differential `dη : TangentSpace F →ₗ[k] TangentSpace G` of
`η : F ⟶ G` under `(H0)` and `(H2)`. -/
noncomputable def schlessingerDifferential {F G : ArtinLocalAlg Λ k ⥤ Type w}
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] [HasSchlessingerH0 G] [HasSchlessingerH2 G]
    (η : F ⟶ G) : TangentSpace F →ₗ[k] TangentSpace G where
  toFun x := ⟨η.app (dualNumbers Λ k) x.val⟩
  map_add' x y := by
    let z := (TangentSpace.pullbackEquiv F).symm (x, y)
    have hz := (TangentSpace.pullbackEquiv F).apply_symm_apply (x, y)
    have h₁ : F.map (pullbackFst _ _ _) z = x.val := congrArg (fun p ↦ p.1.val) hz
    have h₂ : F.map (pullbackSnd _ _ _) z = y.val := congrArg (fun p ↦ p.2.val) hz
    have haddF : (x + y).val = F.map (addDualNumbers Λ k) z :=
      TangentSpace.add_val_of_map F h₁ h₂
    have haddG : (⟨η.app (dualNumbers Λ k) x.val⟩ + ⟨η.app (dualNumbers Λ k) y.val⟩ :
        TangentSpace G).val = G.map (addDualNumbers Λ k) (η.app _ z) :=
      TangentSpace.add_val_of_map G
        (by rw [← NatTrans.naturality_apply, h₁]) (by rw [← NatTrans.naturality_apply, h₂])
    exact TangentSpace.ext <| by rw [haddF, NatTrans.naturality_apply, haddG]
  map_smul' c x := TangentSpace.ext <| by
    change η.app (dualNumbers Λ k) (c • x).val =
      (c • (⟨η.app _ x.val⟩ : TangentSpace G)).val
    rw [TangentSpace.smul_val, TangentSpace.smul_val, NatTrans.naturality_apply]

/-- Explicit evaluation formula for `schlessingerDifferential η`. -/
theorem schlessingerDifferential_def {F G : ArtinLocalAlg Λ k ⥤ Type w}
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] [HasSchlessingerH0 G] [HasSchlessingerH2 G]
    (η : F ⟶ G) (x : TangentSpace F) :
    schlessingerDifferential η x = ⟨η.app (dualNumbers Λ k) x.val⟩ := rfl

/-- Underlying dual-number value of `schlessingerDifferential η x`. -/
@[simp, grind =] theorem schlessingerDifferential_apply_val {F G : ArtinLocalAlg Λ k ⥤ Type w}
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] [HasSchlessingerH0 G] [HasSchlessingerH2 G]
    (η : F ⟶ G) (x : TangentSpace F) :
    (schlessingerDifferential η x).val = η.app (dualNumbers Λ k) x.val := rfl

/-- The differential of the identity natural transformation is `LinearMap.id`. -/
@[simp, grind =] theorem schlessingerDifferential_id (F : ArtinLocalAlg Λ k ⥤ Type w)
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] :
    schlessingerDifferential (𝟙 F) = LinearMap.id := by ext; rfl

/-- Functoriality of `schlessingerDifferential` under vertical composition. -/
@[simp, grind =] theorem schlessingerDifferential_comp {F G K : ArtinLocalAlg Λ k ⥤ Type w}
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] [HasSchlessingerH0 G] [HasSchlessingerH2 G]
    [HasSchlessingerH0 K] [HasSchlessingerH2 K] (η : F ⟶ G) (θ : G ⟶ K) :
    schlessingerDifferential (η ≫ θ) =
      (schlessingerDifferential θ).comp (schlessingerDifferential η) := by ext; rfl

/-- `k`-linear tangent isomorphism `TangentSpace F ≃ₗ[k] TangentSpace G` attached to
`e : F ≅ G`. -/
noncomputable def schlessingerDifferentialEquiv {F G : ArtinLocalAlg Λ k ⥤ Type w}
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] [HasSchlessingerH0 G] [HasSchlessingerH2 G]
    (e : F ≅ G) : TangentSpace F ≃ₗ[k] TangentSpace G :=
  LinearEquiv.ofLinearMap (schlessingerDifferential e.hom) (schlessingerDifferential e.inv)
    (by rw [← schlessingerDifferential_comp, e.inv_hom_id, schlessingerDifferential_id])
    (by rw [← schlessingerDifferential_comp, e.hom_inv_id, schlessingerDifferential_id])

/-- Underlying linear map of `schlessingerDifferentialEquiv e`. -/
theorem schlessingerDifferentialEquiv_def {F G : ArtinLocalAlg Λ k ⥤ Type w}
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] [HasSchlessingerH0 G] [HasSchlessingerH2 G]
    (e : F ≅ G) :
    (schlessingerDifferentialEquiv e).toLinearMap = schlessingerDifferential e.hom := rfl

/-- Evaluation of `schlessingerDifferentialEquiv e` on a tangent vector. -/
@[simp, grind =] theorem schlessingerDifferentialEquiv_apply {F G : ArtinLocalAlg Λ k ⥤ Type w}
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] [HasSchlessingerH0 G] [HasSchlessingerH2 G]
    (e : F ≅ G) (x : TangentSpace F) :
    schlessingerDifferentialEquiv e x = schlessingerDifferential e.hom x := rfl

/-- Evaluation of `(schlessingerDifferentialEquiv e).symm` on a tangent vector. -/
@[simp, grind =] theorem schlessingerDifferentialEquiv_symm_apply
    {F G : ArtinLocalAlg Λ k ⥤ Type w} [HasSchlessingerH0 F] [HasSchlessingerH2 F]
    [HasSchlessingerH0 G] [HasSchlessingerH2 G] (e : F ≅ G) (y : TangentSpace G) :
    (schlessingerDifferentialEquiv e).symm y = schlessingerDifferential e.inv y := rfl

/-- `η : F ⟶ G` is a *miniversal hull* (*hull*) if `η` is formally smooth and
`schlessingerDifferential η` is bijective. -/
class IsMiniversalHull {F G : ArtinLocalAlg Λ k ⥤ Type w} [HasSchlessingerH0 F]
    [HasSchlessingerH2 F] [HasSchlessingerH0 G] [HasSchlessingerH2 G] (η : F ⟶ G) : Prop
    extends IsFormallySmoothNatTrans η where
  /-- Bijectivity of the tangent differential `dη : t_F →ₗ[k] t_G`. -/
  bijective_differential : Function.Bijective (schlessingerDifferential η)

/-- Characterization of `IsMiniversalHull η` as formal smoothness plus bijective differential. -/
@[grind =] theorem isMiniversalHull_iff {F G : ArtinLocalAlg Λ k ⥤ Type w}
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] [HasSchlessingerH0 G] [HasSchlessingerH2 G]
    (η : F ⟶ G) : IsMiniversalHull η ↔
      IsFormallySmoothNatTrans η ∧ Function.Bijective (schlessingerDifferential η) :=
  ⟨fun h ↦ ⟨h.toIsFormallySmoothNatTrans, h.bijective_differential⟩,
   fun ⟨h₁, h₂⟩ ↦
     { toIsFormallySmoothNatTrans := h₁, bijective_differential := h₂ }⟩

end RelativeLiftingAndHulls

section ReductionPermanenceAndTransfer
variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]

private theorem bijective_relativeLiftingMap_of_isIso_mor {F G : ArtinLocalAlg Λ k ⥤ Type w}
    (η : F ⟶ G) {A' A : ArtinLocalAlg Λ k} (e : A' ⟶ A) [IsIso e] :
    Function.Bijective (relativeLiftingMap η e) := by
  refine ⟨fun x₁ x₂ h ↦ ?_, fun ⟨⟨x, y'⟩, hxy⟩ ↦ ?_⟩
  · simpa [← Functor.map_comp_apply] using
      congrArg (F.map (inv e)) (congrArg (fun u ↦ u.1.1) h)
  · refine ⟨F.map (inv e) x, Subtype.ext <| Prod.ext
      (by rw [relativeLiftingMap_apply_fst, ← Functor.map_comp_apply, IsIso.inv_hom_id,
            Functor.map_id_apply]) ?_⟩
    rw [relativeLiftingMap_apply_snd, NatTrans.naturality_apply]
    change G.map (inv e) (η.app A x) = y'
    rw [hxy, ← Functor.map_comp_apply, IsIso.hom_inv_id, Functor.map_id_apply]

private theorem surjective_relativeLiftingMap_comp_mor {F G : ArtinLocalAlg Λ k ⥤ Type w}
    (η : F ⟶ G) {A'' A' A : ArtinLocalAlg Λ k} {r : A'' ⟶ A'} {q : A' ⟶ A}
    (hr : Function.Surjective (relativeLiftingMap η r))
    (hq : Function.Surjective (relativeLiftingMap η q)) :
    Function.Surjective (relativeLiftingMap η (r ≫ q)) := by
  rintro ⟨⟨x, y''⟩, hxy⟩
  obtain ⟨x', hx'⟩ := hq
    ⟨(x, G.map r y''), by change η.app A x = _; rw [hxy, Functor.map_comp_apply]⟩
  obtain ⟨x'', hx''⟩ := hr ⟨(x', y''), congrArg (fun u ↦ u.1.2) hx'⟩
  refine ⟨x'', Subtype.ext <| Prod.ext ?_ (congrArg (fun u ↦ u.1.2) hx'')⟩
  have h1 : F.map r x'' = x' := congrArg (fun u ↦ u.1.1) hx''
  have h2 : F.map q x' = x := congrArg (fun u ↦ u.1.1) hx'
  change F.map (r ≫ q) x'' = x; rw [Functor.map_comp_apply, h1, h2]

private theorem bijective_relativeLiftingMap_comp_mor {F G : ArtinLocalAlg Λ k ⥤ Type w}
    (η : F ⟶ G) {A'' A' A : ArtinLocalAlg Λ k} {r : A'' ⟶ A'} {q : A' ⟶ A}
    (hr : Function.Bijective (relativeLiftingMap η r))
    (hq : Function.Bijective (relativeLiftingMap η q)) :
    Function.Bijective (relativeLiftingMap η (r ≫ q)) := by
  refine ⟨fun x₁ x₂ h ↦ ?_, surjective_relativeLiftingMap_comp_mor η hr.2 hq.2⟩
  have h1 : F.map (r ≫ q) x₁ = F.map (r ≫ q) x₂ := congrArg (fun u ↦ u.1.1) h
  have h2 : η.app A'' x₁ = η.app A'' x₂ := congrArg (fun u ↦ u.1.2) h
  have hq_eq : relativeLiftingMap η q (F.map r x₁) = relativeLiftingMap η q (F.map r x₂) := by
    refine Subtype.ext (Prod.ext (by simpa [Functor.map_comp_apply] using h1) ?_)
    rw [relativeLiftingMap_apply_snd, relativeLiftingMap_apply_snd,
      NatTrans.naturality_apply, NatTrans.naturality_apply, h2]
  exact hr.1 (Subtype.ext (Prod.ext (hq.1 hq_eq) h2))

/-- A natural transformation `η : F ⟶ G` on `ArtinLocalAlg Λ k` is formally smooth iff
`relativeLiftingMap η p` is surjective along every small extension `p`. -/
theorem isFormallySmoothNatTrans_iff_forall_isSmallExtension {F G : ArtinLocalAlg Λ k ⥤ Type w}
    (η : F ⟶ G) : IsFormallySmoothNatTrans η ↔ ∀ {A' A : ArtinLocalAlg Λ k} (p : A' ⟶ A),
      IsSmallExtension p → Function.Surjective (relativeLiftingMap η p) :=
  ⟨fun h _ _ p hp ↦ h.surjective_relativeLiftingMap p hp.surjective,
   fun hSmall ↦ ⟨fun _ hp ↦ of_surjective_of_isIso_of_isSmallExtension
     (fun q ↦ Function.Surjective (relativeLiftingMap η q))
     (fun e _ ↦ (bijective_relativeLiftingMap_of_isIso_mor η e).2) (fun hq ↦ hSmall _ hq)
     (fun hf₁ hf₂ ↦ surjective_relativeLiftingMap_comp_mor η hf₁ hf₂) hp⟩⟩

/-- A natural transformation `η : F ⟶ G` on `ArtinLocalAlg Λ k` is formally étale iff
`relativeLiftingMap η p` is bijective along every small extension `p`. -/
theorem isFormallyEtaleNatTrans_iff_forall_isSmallExtension {F G : ArtinLocalAlg Λ k ⥤ Type w}
    (η : F ⟶ G) : IsFormallyEtaleNatTrans η ↔ ∀ {A' A : ArtinLocalAlg Λ k} (p : A' ⟶ A),
      IsSmallExtension p → Function.Bijective (relativeLiftingMap η p) :=
  ⟨fun h _ _ p hp ↦ h.bijective_relativeLiftingMap p hp.surjective,
   fun hSmall ↦ ⟨fun _ hp ↦ of_surjective_of_isIso_of_isSmallExtension
     (fun q ↦ Function.Bijective (relativeLiftingMap η q))
     (fun e _ ↦ bijective_relativeLiftingMap_of_isIso_mor η e) (fun hq ↦ hSmall _ hq)
     (fun hf₁ hf₂ ↦ bijective_relativeLiftingMap_comp_mor η hf₁ hf₂) hp⟩⟩

/-- Every natural isomorphism is formally étale. -/
theorem isFormallyEtaleNatTrans_of_isIso {F G : ArtinLocalAlg Λ k ⥤ Type w} (η : F ⟶ G)
    [IsIso η] : IsFormallyEtaleNatTrans η where
  bijective_relativeLiftingMap {A' _} p _ := by
    refine ⟨fun x₁ x₂ h ↦ ?_, fun ⟨⟨x, y'⟩, hxy⟩ ↦ ?_⟩
    · simpa [← NatTrans.comp_app_apply] using
        congrArg ((inv η).app A') (congrArg (fun u ↦ u.1.2) h)
    · refine ⟨(inv η).app A' y', Subtype.ext <| Prod.ext ?_ ?_⟩
      · rw [relativeLiftingMap_apply_fst, ← NatTrans.naturality_apply]
        change (inv η).app _ (G.map p y') = x
        rw [← hxy, ← NatTrans.comp_app_apply, IsIso.hom_inv_id, NatTrans.id_app]; rfl
      · rw [relativeLiftingMap_apply_snd, ← NatTrans.comp_app_apply, IsIso.inv_hom_id,
          NatTrans.id_app]; rfl

/-- Every natural isomorphism is formally smooth. -/
theorem isFormallySmoothNatTrans_of_isIso {F G : ArtinLocalAlg Λ k ⥤ Type w} (η : F ⟶ G)
    [IsIso η] : IsFormallySmoothNatTrans η :=
  have := isFormallyEtaleNatTrans_of_isIso η; inferInstance

/-- The identity natural transformation `𝟙 F` is formally étale. -/
instance instIsFormallyEtaleNatTransId (F : ArtinLocalAlg Λ k ⥤ Type w) :
    IsFormallyEtaleNatTrans (𝟙 F) := isFormallyEtaleNatTrans_of_isIso (𝟙 F)

/-- Formal smoothness is closed under vertical composition. -/
instance isFormallySmoothNatTrans_comp {F G K : ArtinLocalAlg Λ k ⥤ Type w} (η : F ⟶ G)
    (θ : G ⟶ K) [hη : IsFormallySmoothNatTrans η] [hθ : IsFormallySmoothNatTrans θ] :
    IsFormallySmoothNatTrans (η ≫ θ) where
  surjective_relativeLiftingMap {A' A} p hp := by
    rintro ⟨⟨x, z'⟩, hxz⟩
    obtain ⟨y', hy'⟩ := hθ.surjective_relativeLiftingMap p hp ⟨(η.app A x, z'), hxz⟩
    obtain ⟨x', hx'⟩ := hη.surjective_relativeLiftingMap p hp
      ⟨(x, y'), (congrArg (fun u ↦ u.1.1) hy').symm⟩
    refine ⟨x', Subtype.ext <| Prod.ext (congrArg (fun u ↦ u.1.1) hx') ?_⟩
    have hx'2 : η.app A' x' = y' := congrArg (fun u ↦ u.1.2) hx'
    have hy'2 : θ.app A' y' = z' := congrArg (fun u ↦ u.1.2) hy'
    change θ.app A' (η.app A' x') = z'; rw [hx'2, hy'2]

/-- Formal étaleness is closed under vertical composition. -/
instance isFormallyEtaleNatTrans_comp {F G K : ArtinLocalAlg Λ k ⥤ Type w} (η : F ⟶ G)
    (θ : G ⟶ K) [hη : IsFormallyEtaleNatTrans η] [hθ : IsFormallyEtaleNatTrans θ] :
    IsFormallyEtaleNatTrans (η ≫ θ) where
  bijective_relativeLiftingMap {A' _} p hp := by
    refine ⟨fun x₁ x₂ h ↦ ?_,
      (isFormallySmoothNatTrans_comp η θ).surjective_relativeLiftingMap p hp⟩
    have h1 : F.map p x₁ = F.map p x₂ := congrArg (fun u ↦ u.1.1) h
    have hy : η.app A' x₁ = η.app A' x₂ :=
      (hθ.bijective_relativeLiftingMap p hp).1 <| Subtype.ext <| Prod.ext
        (by rw [relativeLiftingMap_apply_fst, relativeLiftingMap_apply_fst,
              ← NatTrans.naturality_apply, ← NatTrans.naturality_apply, h1])
        (congrArg (fun u ↦ u.1.2) h)
    exact (hη.bijective_relativeLiftingMap p hp).1 (Subtype.ext (Prod.ext h1 hy))

/-- When `G` satisfies `(H0)` and `F(residue Λ k)` is nonempty, every formally smooth
`η : F ⟶ G` is objectwise surjective. -/
theorem surjective_app_of_isFormallySmoothNatTrans {F G : ArtinLocalAlg Λ k ⥤ Type w}
    [HasSchlessingerH0 G] (η : F ⟶ G) [hη : IsFormallySmoothNatTrans η]
    (hne : Nonempty (F.obj (residue Λ k))) (A : ArtinLocalAlg Λ k) :
    Function.Surjective (η.app A) := fun y ↦ by
  obtain ⟨x₀⟩ := hne
  have := (HasSchlessingerH0.nonempty_unique_residue (F := G)).some
  obtain ⟨x, hx⟩ := hη.surjective_relativeLiftingMap (toResidue A) (toResidue_surjective A)
    ⟨(x₀, y), Subsingleton.elim _ _⟩
  exact ⟨x, congrArg (fun u ↦ u.1.2) hx⟩

/-- Between functors satisfying `(H0)` and `(H2)`, any formally smooth `η : F ⟶ G` induces a
surjective differential `schlessingerDifferential η`. -/
theorem surjective_schlessingerDifferential_of_isFormallySmoothNatTrans
    {F G : ArtinLocalAlg Λ k ⥤ Type w} [HasSchlessingerH0 F] [HasSchlessingerH2 F]
    [HasSchlessingerH0 G] [HasSchlessingerH2 G] (η : F ⟶ G) [IsFormallySmoothNatTrans η] :
    Function.Surjective (schlessingerDifferential η) := fun y ↦ by
  obtain ⟨x, hx⟩ := surjective_app_of_isFormallySmoothNatTrans η
    ⟨(HasSchlessingerH0.nonempty_unique_residue (F := F)).some.default⟩ (dualNumbers Λ k) y.val
  exact ⟨⟨x⟩, TangentSpace.ext hx⟩

/-- When both `F` and `G` satisfy `(H0)`, `η : F ⟶ G` is formally étale iff `η` is a natural
isomorphism. -/
theorem isFormallyEtaleNatTrans_iff_isIso {F G : ArtinLocalAlg Λ k ⥤ Type w}
    [HasSchlessingerH0 F] [HasSchlessingerH0 G] (η : F ⟶ G) :
    IsFormallyEtaleNatTrans η ↔ IsIso η := by
  refine ⟨fun hη ↦ ?_, fun _ ↦ isFormallyEtaleNatTrans_of_isIso η⟩
  rw [NatTrans.isIso_iff_isIso_app]; intro A; rw [isIso_iff_bijective]
  have uF := (HasSchlessingerH0.nonempty_unique_residue (F := F)).some
  exact ⟨fun x₁ x₂ h ↦
      (hη.bijective_relativeLiftingMap (toResidue A) (toResidue_surjective A)).1
        (Subtype.ext (Prod.ext (Subsingleton.elim _ _) h)),
    surjective_app_of_isFormallySmoothNatTrans η ⟨uF.default⟩ A⟩

/-- If `H` and `F` satisfy `(H0)`, `H` satisfies `(H1)`, and `η : H ⟶ F` is formally smooth, then
`F` satisfies Schlessinger's condition `(H1)`. -/
theorem hasSchlessingerH1_of_isFormallySmoothNatTrans {H F : ArtinLocalAlg Λ k ⥤ Type w}
    [HasSchlessingerH0 H] [HasSchlessingerH0 F] [hH : HasSchlessingerH1 H]
    (η : H ⟶ F) [hη : IsFormallySmoothNatTrans η] : HasSchlessingerH1 F where
  surjective_pullback_of_isSmallExtension {A' A'' A} f g hg := by
    rintro ⟨⟨x', x''⟩, hfg⟩
    have uH := (HasSchlessingerH0.nonempty_unique_residue (F := H)).some
    obtain ⟨h', hh'⟩ := surjective_app_of_isFormallySmoothNatTrans η ⟨uH.default⟩ A' x'
    obtain ⟨h'', hh''⟩ := hη.surjective_relativeLiftingMap g hg.surjective
      ⟨(H.map f h', x''),
        (NatTrans.naturality_apply η f h').trans ((congrArg (F.map f) hh').trans hfg)⟩
    obtain ⟨z, hz⟩ := hH.surjective_pullback_of_isSmallExtension f g hg
      ⟨(h', h''), (congrArg (fun u ↦ u.1.1) hh'').symm⟩
    refine ⟨η.app _ z, Subtype.ext <| Prod.ext ?_ ?_⟩
    · rw [schlessingerPullbackMap_apply_fst, ← NatTrans.naturality_apply,
        show H.map (pullbackFst f g hg.surjective) z = h' from congrArg (fun u ↦ u.1.1) hz, hh']
    · rw [schlessingerPullbackMap_apply_snd, ← NatTrans.naturality_apply,
        show H.map (pullbackSnd f g hg.surjective) z = h'' from congrArg (fun u ↦ u.1.2) hz]
      exact congrArg (fun u ↦ u.1.2) hh''

/-- `k`-linear equivalence `TangentSpace H ≃ₗ[k] TangentSpace F` induced by a miniversal hull
`η : H ⟶ F`. -/
noncomputable def miniversalHullTangentEquiv {H F : ArtinLocalAlg Λ k ⥤ Type w}
    [HasSchlessingerH0 H] [HasSchlessingerH2 H] [HasSchlessingerH0 F] [HasSchlessingerH2 F]
    (η : H ⟶ F) [hη : IsMiniversalHull η] : TangentSpace H ≃ₗ[k] TangentSpace F :=
  LinearEquiv.ofBijective (schlessingerDifferential η) hη.bijective_differential

/-- Evaluation of `miniversalHullTangentEquiv η` on a tangent vector. -/
@[simp, grind =] theorem miniversalHullTangentEquiv_apply {H F : ArtinLocalAlg Λ k ⥤ Type w}
    [HasSchlessingerH0 H] [HasSchlessingerH2 H] [HasSchlessingerH0 F] [HasSchlessingerH2 F]
    (η : H ⟶ F) [IsMiniversalHull η] (v : TangentSpace H) :
    miniversalHullTangentEquiv η v = schlessingerDifferential η v := rfl

/-- Invariance of Schlessinger's condition `(H3)` along a miniversal hull `η : H ⟶ F`. -/
theorem hasSchlessingerH3_iff_of_isMiniversalHull {H F : ArtinLocalAlg Λ k ⥤ Type w}
    [HasSchlessingerH0 H] [HasSchlessingerH2 H] [HasSchlessingerH0 F] [HasSchlessingerH2 F]
    (η : H ⟶ F) [IsMiniversalHull η] : HasSchlessingerH3 H ↔ HasSchlessingerH3 F :=
  ⟨fun h ↦ have := h.finite_tangentSpace
    { finite_tangentSpace := Module.Finite.equiv (miniversalHullTangentEquiv η) },
   fun h ↦ have := h.finite_tangentSpace
    { finite_tangentSpace := Module.Finite.equiv (miniversalHullTangentEquiv η).symm }⟩

end ReductionPermanenceAndTransfer

section HullRigidityAndH4
variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]

/-- `H` *preserves pullbacks along surjective morphisms* if `schlessingerPullbackMap H f g hg` is
bijective for all `f : A' ⟶ A` and surjective `g : A'' ⟶ A`. -/
class PreservesSchlessingerPullbacks (H : ArtinLocalAlg Λ k ⥤ Type w) : Prop where
  /-- Bijectivity of `schlessingerPullbackMap H f g hg` along every surjective `g`. -/
  bijective_pullback : ∀ {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom),
    Function.Bijective (schlessingerPullbackMap H f g hg)

/-- Characterization of `PreservesSchlessingerPullbacks H` via Schlessinger pullback maps. -/
@[grind =] theorem preservesSchlessingerPullbacks_iff (H : ArtinLocalAlg Λ k ⥤ Type w) :
    PreservesSchlessingerPullbacks H ↔ ∀ {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A)
      (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom),
      Function.Bijective (schlessingerPullbackMap H f g hg) :=
  ⟨fun h ↦ h.bijective_pullback, fun h ↦ ⟨h⟩⟩

namespace PreservesSchlessingerPullbacks

/-- Any functor preserving pullbacks along surjective morphisms satisfies `(H1)`. -/
instance toHasSchlessingerH1 (H : ArtinLocalAlg Λ k ⥤ Type w)
    [h : PreservesSchlessingerPullbacks H] : HasSchlessingerH1 H where
  surjective_pullback_of_isSmallExtension f g hg := (h.bijective_pullback f g hg.surjective).2

/-- Any functor preserving pullbacks along surjective morphisms satisfies `(H2)`. -/
instance toHasSchlessingerH2 (H : ArtinLocalAlg Λ k ⥤ Type w)
    [h : PreservesSchlessingerPullbacks H] : HasSchlessingerH2 H where
  bijective_pullback_dualNumbers A' := h.bijective_pullback (toResidue A')
    (toResidue (dualNumbers Λ k)) (toResidue_surjective (dualNumbers Λ k))

/-- Any functor preserving pullbacks along surjective morphisms satisfies `(H4)`. -/
instance toHasSchlessingerH4 (H : ArtinLocalAlg Λ k ⥤ Type w)
    [h : PreservesSchlessingerPullbacks H] : HasSchlessingerH4 H where
  bijective_pullback_self_of_isSmallExtension f hf := h.bijective_pullback f f hf.surjective

end PreservesSchlessingerPullbacks

/-- Canonical bijection `E(A') × t_E ≃ E(A' ×_k k[ε])` for `E` satisfying `(H0)` and `(H2)`. -/
noncomputable def dualNumbersPullbackEquiv (E : ArtinLocalAlg Λ k ⥤ Type w)
    [HasSchlessingerH0 E] [HasSchlessingerH2 E] (A' : ArtinLocalAlg Λ k) :
    E.obj A' × TangentSpace E ≃
      E.obj (ArtinLocalAlg.pullback (toResidue A') (toResidue (dualNumbers Λ k))
        (toResidue_surjective (dualNumbers Λ k))) :=
  have := (HasSchlessingerH0.nonempty_unique_residue (F := E)).some
  ({ toFun := fun p ↦ ⟨(p.1, p.2.val), Subsingleton.elim _ _⟩
     invFun := fun q ↦ (q.1.1, ⟨q.1.2⟩)
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ Subtype.ext rfl } :
    E.obj A' × TangentSpace E ≃
      {x : E.obj A' × E.obj (dualNumbers Λ k) //
        E.map (toResidue A') x.1 = E.map (toResidue (dualNumbers Λ k)) x.2}).trans
    (Equiv.ofBijective _ (HasSchlessingerH2.bijective_pullback_dualNumbers (F := E) A')).symm

/-- Projection specification for `dualNumbersPullbackEquiv E A'`. -/
theorem dualNumbersPullbackEquiv_spec (E : ArtinLocalAlg Λ k ⥤ Type w)
    [HasSchlessingerH0 E] [HasSchlessingerH2 E] (A' : ArtinLocalAlg Λ k)
    (x' : E.obj A') (v : TangentSpace E) :
    E.map (pullbackFst (toResidue A') (toResidue (dualNumbers Λ k)) _)
        (dualNumbersPullbackEquiv E A' (x', v)) = x' ∧
      E.map (pullbackSnd (toResidue A') (toResidue (dualNumbers Λ k)) _)
        (dualNumbersPullbackEquiv E A' (x', v)) = v.val := by
  have := (HasSchlessingerH0.nonempty_unique_residue (F := E)).some
  have h := (Equiv.ofBijective _
    (HasSchlessingerH2.bijective_pullback_dualNumbers (F := E) A')).apply_symm_apply
    ⟨(x', v.val), Subsingleton.elim _ _⟩
  exact ⟨congrArg (·.1.1) h, congrArg (·.1.2) h⟩

/-- On `(x', 0)`, `dualNumbersPullbackEquiv E A'` agrees with the dual-number zero section. -/
theorem dualNumbersPullbackEquiv_zero (E : ArtinLocalAlg Λ k ⥤ Type w)
    [HasSchlessingerH0 E] [HasSchlessingerH2 E] (A' : ArtinLocalAlg Λ k) (x' : E.obj A') :
    dualNumbersPullbackEquiv E A' (x', 0) =
      E.map ((ArtinLocalAlg.isPullback (toResidue A') (toResidue (dualNumbers Λ k))
        (toResidue_surjective (dualNumbers Λ k))).lift (𝟙 A')
          (toResidue A' ≫ fromResidueDualNumbers Λ k)
          (by rw [Category.id_comp, Category.assoc,
                fromResidueDualNumbers_comp_toResidue, Category.comp_id])) x' := by
  let P_dual := ArtinLocalAlg.isPullback (toResidue A') (toResidue (dualNumbers Λ k))
    (toResidue_surjective (dualNumbers Λ k))
  obtain ⟨hfst, hsnd⟩ := dualNumbersPullbackEquiv_spec E A' x' 0
  have := (HasSchlessingerH0.nonempty_unique_residue (F := E)).some
  refine (HasSchlessingerH2.bijective_pullback_dualNumbers (F := E) A').1 <|
    Subtype.ext <| Prod.ext ?_ ?_
  · rw [schlessingerPullbackMap_apply_fst, hfst, schlessingerPullbackMap_apply_fst,
      ← Functor.map_comp_apply, P_dual.lift_fst, Functor.map_id_apply]
  · rw [schlessingerPullbackMap_apply_snd, hsnd, schlessingerPullbackMap_apply_snd,
      ← Functor.map_comp_apply, P_dual.lift_snd, Functor.map_comp_apply]
    exact congrArg (E.map (fromResidueDualNumbers Λ k))
      (Subsingleton.elim _ (E.map (toResidue A') x'))

/-- Canonical shearing bijection `E(A') × t_E ≃ E(A' ×_A A')` along a small extension
`f : A' ⟶ A` with chosen kernel generator `t`, for any functor `E` satisfying `(H0)` and `(H2)`.
-/
noncomputable def smallExtensionSelfPullbackEquiv (E : ArtinLocalAlg Λ k ⥤ Type w)
    [HasSchlessingerH0 E] [HasSchlessingerH2 E] {A' A : ArtinLocalAlg Λ k}
    (f : A' ⟶ A) (hf : IsSmallExtension f) {t : A'.obj.left} (ht0 : t ≠ 0)
    (htker : RingHom.ker f.hom.left.hom = Ideal.span {t})
    (htmul : ∀ x ∈ maximalIdeal A'.obj.left, x * t = 0) :
    E.obj A' × TangentSpace E ≃ E.obj (ArtinLocalAlg.pullback f f hf.surjective) :=
  (dualNumbersPullbackEquiv E A').trans
    (E.mapIso (smallExtensionShearIso f hf ht0 htker htmul)).toEquiv

/-- Explicit formula for `smallExtensionSelfPullbackEquiv` via `smallExtensionShearIso`. -/
theorem smallExtensionSelfPullbackEquiv_def (E : ArtinLocalAlg Λ k ⥤ Type w)
    [HasSchlessingerH0 E] [HasSchlessingerH2 E] {A' A : ArtinLocalAlg Λ k}
    (f : A' ⟶ A) (hf : IsSmallExtension f) {t : A'.obj.left} (ht0 : t ≠ 0)
    (htker : RingHom.ker f.hom.left.hom = Ideal.span {t})
    (htmul : ∀ x ∈ maximalIdeal A'.obj.left, x * t = 0) (p : E.obj A' × TangentSpace E) :
    smallExtensionSelfPullbackEquiv E f hf ht0 htker htmul p =
      E.map (smallExtensionShearIso f hf ht0 htker htmul).hom
        (dualNumbersPullbackEquiv E A' p) := rfl

/-- First projection of `smallExtensionSelfPullbackEquiv` recovers the base deformation `x'`. -/
@[simp, grind =] theorem smallExtensionSelfPullbackEquiv_fst (E : ArtinLocalAlg Λ k ⥤ Type w)
    [HasSchlessingerH0 E] [HasSchlessingerH2 E] {A' A : ArtinLocalAlg Λ k}
    (f : A' ⟶ A) (hf : IsSmallExtension f) {t : A'.obj.left} (ht0 : t ≠ 0)
    (htker : RingHom.ker f.hom.left.hom = Ideal.span {t})
    (htmul : ∀ x ∈ maximalIdeal A'.obj.left, x * t = 0) (x' : E.obj A') (v : TangentSpace E) :
    E.map (pullbackFst f f hf.surjective)
      (smallExtensionSelfPullbackEquiv E f hf ht0 htker htmul (x', v)) = x' := by
  rw [smallExtensionSelfPullbackEquiv_def, ← Functor.map_comp_apply,
    smallExtensionShearIso_hom_comp_fst]
  exact (dualNumbersPullbackEquiv_spec E A' x' v).1

/-- Zero-section diagonal identity: `smallExtensionSelfPullbackEquiv` sends `(x', 0)` to
`E(Δ)(x')`. -/
theorem smallExtensionSelfPullbackEquiv_zero (E : ArtinLocalAlg Λ k ⥤ Type w)
    [HasSchlessingerH0 E] [HasSchlessingerH2 E] {A' A : ArtinLocalAlg Λ k}
    (f : A' ⟶ A) (hf : IsSmallExtension f) {t : A'.obj.left} (ht0 : t ≠ 0)
    (htker : RingHom.ker f.hom.left.hom = Ideal.span {t})
    (htmul : ∀ x ∈ maximalIdeal A'.obj.left, x * t = 0) (x' : E.obj A') :
    smallExtensionSelfPullbackEquiv E f hf ht0 htker htmul (x', 0) =
      E.map ((ArtinLocalAlg.isPullback f f hf.surjective).lift (𝟙 A') (𝟙 A') rfl) x' := by
  rw [smallExtensionSelfPullbackEquiv_def, dualNumbersPullbackEquiv_zero,
    ← Functor.map_comp_apply, smallExtensionShearIso_zeroSection_comp_hom]

/-- Naturality of `smallExtensionSelfPullbackEquiv` along `η : E₁ ⟶ E₂`. -/
theorem smallExtensionSelfPullbackEquiv_naturality {E₁ E₂ : ArtinLocalAlg Λ k ⥤ Type w}
    [HasSchlessingerH0 E₁] [HasSchlessingerH2 E₁] [HasSchlessingerH0 E₂]
    [HasSchlessingerH2 E₂] (η : E₁ ⟶ E₂) {A' A : ArtinLocalAlg Λ k} (f : A' ⟶ A)
    (hf : IsSmallExtension f) {t : A'.obj.left} (ht0 : t ≠ 0)
    (htker : RingHom.ker f.hom.left.hom = Ideal.span {t})
    (htmul : ∀ x ∈ maximalIdeal A'.obj.left, x * t = 0)
    (x' : E₁.obj A') (v : TangentSpace E₁) :
    η.app _ (smallExtensionSelfPullbackEquiv E₁ f hf ht0 htker htmul (x', v)) =
      smallExtensionSelfPullbackEquiv E₂ f hf ht0 htker htmul
        (η.app A' x', schlessingerDifferential η v) := by
  rw [smallExtensionSelfPullbackEquiv_def, smallExtensionSelfPullbackEquiv_def,
    NatTrans.naturality_apply]; congr 1
  obtain ⟨h1, h2⟩ := dualNumbersPullbackEquiv_spec E₁ A' x' v
  obtain ⟨g1, g2⟩ :=
    dualNumbersPullbackEquiv_spec E₂ A' (η.app A' x') (schlessingerDifferential η v)
  refine (HasSchlessingerH2.bijective_pullback_dualNumbers (F := E₂) A').1 <|
    Subtype.ext <| Prod.ext ?_ ?_
  · rw [schlessingerPullbackMap_apply_fst, schlessingerPullbackMap_apply_fst,
      ← NatTrans.naturality_apply, h1, g1]
  · rw [schlessingerPullbackMap_apply_snd, schlessingerPullbackMap_apply_snd,
      ← NatTrans.naturality_apply, h2, g2, schlessingerDifferential_apply_val]

private theorem formallyEtale_of_smooth_of_injective_diff_of_h4
    {H F : ArtinLocalAlg Λ k ⥤ Type w} [HasSchlessingerH0 H] [HasSchlessingerH2 H]
    [hH4_H : HasSchlessingerH4 H] [HasSchlessingerH0 F] [HasSchlessingerH2 F]
    [hH4_F : HasSchlessingerH4 F] (η : H ⟶ F) [hη : IsFormallySmoothNatTrans η]
    (hinj : Function.Injective (schlessingerDifferential η)) : IsFormallyEtaleNatTrans η := by
  rw [isFormallyEtaleNatTrans_iff_forall_isSmallExtension]; intro A' A p hp
  refine ⟨fun u₁ u₂ hu ↦ ?_, hη.surjective_relativeLiftingMap p hp.surjective⟩
  have hu1 : H.map p u₁ = H.map p u₂ := congrArg (fun x ↦ x.1.1) hu
  have hu2 : η.app A' u₁ = η.app A' u₂ := congrArg (fun x ↦ x.1.2) hu
  obtain ⟨_, t, ht0, htker, htmul⟩ := (isSmallExtension_iff p).mp hp
  obtain ⟨z, hz⟩ :=
    (hH4_H.bijective_pullback_self_of_isSmallExtension p hp).2 ⟨(u₁, u₂), hu1⟩
  have hz1 : H.map (pullbackFst p p hp.surjective) z = u₁ := congrArg (fun x ↦ x.1.1) hz
  have hz2 : H.map (pullbackSnd p p hp.surjective) z = u₂ := congrArg (fun x ↦ x.1.2) hz
  let q := (smallExtensionSelfPullbackEquiv H p hp ht0 htker htmul).symm z
  have hzq : smallExtensionSelfPullbackEquiv H p hp ht0 htker htmul q = z :=
    (smallExtensionSelfPullbackEquiv H p hp ht0 htker htmul).apply_symm_apply z
  have hq1 : q.1 = u₁ := by
    have h := smallExtensionSelfPullbackEquiv_fst H p hp ht0 htker htmul q.1 q.2
    rw [Prod.mk.eta, hzq] at h; exact h.symm.trans hz1
  let P_self := ArtinLocalAlg.isPullback p p hp.surjective
  let Δ := P_self.lift (𝟙 A') (𝟙 A') rfl
  have hηz_eq : η.app _ z = F.map Δ (η.app A' u₁) := by
    refine (hH4_F.bijective_pullback_self_of_isSmallExtension p hp).1 <|
      Subtype.ext <| Prod.ext ?_ ?_
    · rw [schlessingerPullbackMap_apply_fst, schlessingerPullbackMap_apply_fst,
        ← NatTrans.naturality_apply, hz1, ← Functor.map_comp_apply, P_self.lift_fst,
        Functor.map_id_apply]
    · rw [schlessingerPullbackMap_apply_snd, schlessingerPullbackMap_apply_snd,
        ← NatTrans.naturality_apply, hz2, hu2, ← Functor.map_comp_apply, P_self.lift_snd,
        Functor.map_id_apply]
  have hsheared : smallExtensionSelfPullbackEquiv F p hp ht0 htker htmul
      (η.app A' u₁, schlessingerDifferential η q.2) =
      smallExtensionSelfPullbackEquiv F p hp ht0 htker htmul (η.app A' u₁, 0) := by
    rw [← hq1, ← smallExtensionSelfPullbackEquiv_naturality η p hp ht0 htker htmul q.1 q.2,
      Prod.mk.eta, hzq, hq1, hηz_eq, smallExtensionSelfPullbackEquiv_zero]
  have hq2_zero : q.2 = 0 := hinj <| (congrArg Prod.snd
    ((smallExtensionSelfPullbackEquiv F p hp ht0 htker htmul).injective hsheared)).trans
    (map_zero (schlessingerDifferential η)).symm
  have hz_diag : z = H.map Δ u₁ := by
    have hq_eq : q = (u₁, 0) := Prod.ext hq1 hq2_zero
    rw [← hzq, hq_eq, smallExtensionSelfPullbackEquiv_zero]
  calc u₁ = H.map (Δ ≫ pullbackSnd p p hp.surjective) u₁ := by
        rw [P_self.lift_snd, Functor.map_id_apply]
    _ = H.map (pullbackSnd p p hp.surjective) z := by rw [Functor.map_comp_apply, hz_diag]
    _ = u₂ := hz2

/-- Hull rigidity: between functors satisfying `(H0)` and `PreservesSchlessingerPullbacks`,
`φ : H₁ ⟶ H₂` is a natural isomorphism iff `φ` is formally smooth and
`schlessingerDifferential φ` is injective. -/
theorem isIso_iff_isFormallySmoothNatTrans_and_injective_differential
    {H₁ H₂ : ArtinLocalAlg Λ k ⥤ Type w} [HasSchlessingerH0 H₁]
    [PreservesSchlessingerPullbacks H₁] [HasSchlessingerH0 H₂]
    [PreservesSchlessingerPullbacks H₂] (φ : H₁ ⟶ H₂) :
    IsIso φ ↔
      IsFormallySmoothNatTrans φ ∧ Function.Injective (schlessingerDifferential φ) := by
  refine ⟨fun _ ↦ ⟨isFormallySmoothNatTrans_of_isIso φ,
      (schlessingerDifferentialEquiv (asIso φ)).injective⟩, fun ⟨_, hinj⟩ ↦ ?_⟩
  have := formallyEtale_of_smooth_of_injective_diff_of_h4 φ hinj
  exact (isFormallyEtaleNatTrans_iff_isIso φ).mp inferInstance

/-- Between functors satisfying `(H0)` and `PreservesSchlessingerPullbacks`, `φ : H₁ ⟶ H₂` is
a natural isomorphism iff `φ` is a miniversal hull. -/
theorem isIso_iff_isMiniversalHull {H₁ H₂ : ArtinLocalAlg Λ k ⥤ Type w}
    [HasSchlessingerH0 H₁] [PreservesSchlessingerPullbacks H₁]
    [HasSchlessingerH0 H₂] [PreservesSchlessingerPullbacks H₂] (φ : H₁ ⟶ H₂) :
    IsIso φ ↔ IsMiniversalHull φ := by
  rw [isIso_iff_isFormallySmoothNatTrans_and_injective_differential, isMiniversalHull_iff]
  exact ⟨fun ⟨hsm, hinj⟩ ↦ ⟨hsm, hinj,
      surjective_schlessingerDifferential_of_isFormallySmoothNatTrans φ⟩,
    fun ⟨hsm, hbij⟩ ↦ ⟨hsm, hbij.1⟩⟩

/-- Rigidity of miniversal hulls: for any miniversal hull `η₁ : H₁ ⟶ F` and natural
transformation `η₂ : H₂ ⟶ F` (in particular any miniversal hull), every formally smooth
morphism `φ : H₁ ⟶ H₂` satisfying `φ ≫ η₂ = η₁` is a natural isomorphism. -/
theorem isIso_of_isFormallySmoothNatTrans_comp_miniversalHull
    {H₁ H₂ F : ArtinLocalAlg Λ k ⥤ Type w} [HasSchlessingerH0 H₁]
    [PreservesSchlessingerPullbacks H₁] [HasSchlessingerH0 H₂]
    [PreservesSchlessingerPullbacks H₂] [HasSchlessingerH0 F] [HasSchlessingerH2 F]
    {η₁ : H₁ ⟶ F} {η₂ : H₂ ⟶ F} [h₁ : IsMiniversalHull η₁]
    (φ : H₁ ⟶ H₂) [hφ : IsFormallySmoothNatTrans φ] (hcomp : φ ≫ η₂ = η₁) :
    IsIso φ := by
  rw [isIso_iff_isFormallySmoothNatTrans_and_injective_differential]
  refine ⟨hφ, fun _ _ hv ↦ h₁.bijective_differential.1 ?_⟩
  rw [← hcomp, schlessingerDifferential_comp, LinearMap.comp_apply, LinearMap.comp_apply, hv]

/-- Schlessinger's `(H4)` isomorphism criterion: for a miniversal hull `η : H ⟶ F` with
`[PreservesSchlessingerPullbacks H]`, `IsIso η ↔ HasSchlessingerH4 F`. -/
theorem isIso_iff_hasSchlessingerH4_of_isMiniversalHull
    {H F : ArtinLocalAlg Λ k ⥤ Type w} [HasSchlessingerH0 H] [PreservesSchlessingerPullbacks H]
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] (η : H ⟶ F) [hη : IsMiniversalHull η] :
    IsIso η ↔ HasSchlessingerH4 F := by
  refine ⟨fun _ ↦ ⟨fun f hf ↦
      bijective_schlessingerPullbackMap_of_iso (asIso η) f f hf.surjective
        (HasSchlessingerH4.bijective_pullback_self_of_isSmallExtension f hf)⟩, fun _ ↦ ?_⟩
  have := formallyEtale_of_smooth_of_injective_diff_of_h4 η hη.bijective_differential.1
  exact (isFormallyEtaleNatTrans_iff_isIso η).mp inferInstance

end HullRigidityAndH4

section Witnesses
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

/-- Every scheme point-deformation functor `pointDeformationFunctor p x₀` preserves
Schlessinger pullbacks along surjective morphisms. -/
theorem preservesSchlessingerPullbacks_pointDeformationFunctor {W : Type u} [CommRing W]
    {k : Type u} [Field k] [Algebra W k] {X : Scheme.{u}} (p : X ⟶ Spec (.of W))
    (x₀ : Spec (.of k) ⟶ X) :
    PreservesSchlessingerPullbacks (pointDeformationFunctor p x₀) :=
  ⟨fun f g hg ↦ bijective_schlessingerPullbackMap_pointDeformationFunctor p x₀ f g hg⟩

/-- The constant singleton functor `(Functor.const _).obj PUnit` satisfies `(H0)`. -/
scoped instance instHasSchlessingerH0ConstPUnit {Λ : Type u} [CommRing Λ] {k : Type v} [Field k]
    [Algebra Λ k] :
    HasSchlessingerH0 ((Functor.const (ArtinLocalAlg Λ k)).obj PUnit.{w + 1}) :=
  ⟨⟨(inferInstance : Unique PUnit.{w + 1})⟩⟩

/-- The constant singleton functor `(Functor.const _).obj PUnit` preserves Schlessinger
pullbacks along surjective morphisms. -/
scoped instance instPreservesSchlessingerPullbacksConstPUnit {Λ : Type u} [CommRing Λ]
    {k : Type v} [Field k] [Algebra Λ k] :
    PreservesSchlessingerPullbacks ((Functor.const (ArtinLocalAlg Λ k)).obj PUnit.{w + 1}) :=
  ⟨fun _ _ _ ↦
    ⟨fun _ _ _ ↦ rfl, fun _ ↦ ⟨PUnit.unit, Subtype.ext (Prod.ext rfl rfl)⟩⟩⟩

/-- The point-deformation functor of `𝔸¹_Λ` at the origin has a nontrivial tangent space. -/
theorem nontrivial_tangentSpace_affineLinePointDeformation (Λ k : Type u) [CommRing Λ]
    [Field k] [Algebra Λ k] :
    Nontrivial (TangentSpace
      (pointDeformationFunctor (affineLineProj Λ) (affineLineOriginSection Λ k))) := by
  refine ⟨⟨(affineLineDualNumbersPointDeformationEquiv Λ k).symm 0⟩,
    ⟨(affineLineDualNumbersPointDeformationEquiv Λ k).symm 1⟩,
    fun h ↦ zero_ne_one (α := k) ?_⟩
  exact (affineLineDualNumbersPointDeformationEquiv Λ k).symm.injective
    (congrArg TangentSpace.val h)

/-- Positive non-vacuity witness on a nontrivial deformation functor: the identity on the
origin deformation functor of `𝔸¹_Λ` is formally étale, formally smooth, and a miniversal
hull, and its carrier preserves Schlessinger pullbacks. -/
theorem affineLinePointDeformation_positive_witness (Λ k : Type u) [CommRing Λ] [Field k]
    [Algebra Λ k] :
    let F := pointDeformationFunctor (affineLineProj Λ) (affineLineOriginSection Λ k)
    Nontrivial (TangentSpace F) ∧ PreservesSchlessingerPullbacks F ∧
      IsFormallyEtaleNatTrans (𝟙 F) ∧ IsFormallySmoothNatTrans (𝟙 F) ∧
      IsMiniversalHull (𝟙 F) := by
  intro F
  have hP : PreservesSchlessingerPullbacks F :=
    preservesSchlessingerPullbacks_pointDeformationFunctor _ _
  refine ⟨nontrivial_tangentSpace_affineLinePointDeformation Λ k, hP, inferInstance,
    inferInstance, (isIso_iff_isMiniversalHull (𝟙 F)).mp inferInstance⟩

/-- Constant-origin natural transformation from the singleton deformation functor to the
origin point-deformation functor of `𝔸¹_Λ`. -/
noncomputable def constOriginToAffineLineNatTrans (Λ k : Type u) [CommRing Λ] [Field k]
    [Algebra Λ k] :
    (Functor.const (ArtinLocalAlg Λ k)).obj PUnit.{u + 1} ⟶
      pointDeformationFunctor (affineLineProj Λ) (affineLineOriginSection Λ k) where
  app A := TypeCat.ofHom fun _ ↦ (affineLinePointDeformationEquiv A).symm 0
  naturality _ _ ψ := ConcreteCategory.hom_ext _ _ fun _ ↦ PointDeformation.ext <| by
    change Spec.map _ = specMap ψ ≫ Spec.map _
    rw [specMap_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ))
      (Polynomial.ringHom_ext' (by ext w; simp) (by simp))

/-- Evaluation of `constOriginToAffineLineNatTrans` at an Artinian local algebra `A`. -/
@[grind =]
theorem constOriginToAffineLineNatTrans_app (Λ k : Type u) [CommRing Λ] [Field k] [Algebra Λ k]
    (A : ArtinLocalAlg Λ k) (u : PUnit.{u + 1}) :
    (constOriginToAffineLineNatTrans Λ k).app A u = (affineLinePointDeformationEquiv A).symm 0 :=
  rfl

/-- Negative non-vacuity witness: `constOriginToAffineLineNatTrans Λ k` is not formally smooth
because it fails objectwise surjectivity on `dualNumbers Λ k`. -/
theorem not_isFormallySmoothNatTrans_constOriginToAffineLineNatTrans (Λ k : Type u)
    [CommRing Λ] [Field k] [Algebra Λ k] :
    ¬ IsFormallySmoothNatTrans (constOriginToAffineLineNatTrans Λ k) := by
  intro hsm
  have hsurj := surjective_app_of_isFormallySmoothNatTrans
    (constOriginToAffineLineNatTrans Λ k) ⟨PUnit.unit⟩ (dualNumbers Λ k)
  obtain ⟨u₀, hu₀⟩ := hsurj ((affineLineDualNumbersPointDeformationEquiv Λ k).symm 0)
  obtain ⟨u₁, hu₁⟩ := hsurj ((affineLineDualNumbersPointDeformationEquiv Λ k).symm 1)
  have heq : (affineLineDualNumbersPointDeformationEquiv Λ k).symm 0 =
      (affineLineDualNumbersPointDeformationEquiv Λ k).symm 1 := by
    rw [← hu₀, ← hu₁, Subsingleton.elim (α := PUnit) u₀ u₁]
  exact zero_ne_one ((affineLineDualNumbersPointDeformationEquiv Λ k).symm.injective heq)

/-- Negative non-vacuity witness: `constOriginToAffineLineNatTrans Λ k` is not a miniversal
hull. -/
theorem not_isMiniversalHull_constOriginToAffineLineNatTrans (Λ k : Type u) [CommRing Λ]
    [Field k] [Algebra Λ k] :
    ¬ IsMiniversalHull (constOriginToAffineLineNatTrans Λ k) :=
  fun h ↦ not_isFormallySmoothNatTrans_constOriginToAffineLineNatTrans Λ k
    h.toIsFormallySmoothNatTrans

end Witnesses

end TauCeti.Deformation
