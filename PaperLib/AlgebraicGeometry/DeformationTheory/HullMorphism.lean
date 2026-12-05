module

public import PaperLib.AlgebraicGeometry.DeformationTheory.SmallExtension

/-!
# Functorial Differentials, Small-Extension Fiber Actions, Formal Smoothness, and Hulls

Building on `PaperLib.AlgebraicGeometry.DeformationTheory.SmallExtension`, this module develops
`k`-linear differentials of natural transformations (`TangentSpace.mapLinear`), the additive and
torsor action of `TangentSpace F` on small-extension fibers (`smallExtAct`), propagation of formal
smoothness from small extensions to arbitrary surjections (`IsSmallExtSmoothNatTrans` and
`IsUnobstructedFunctor`), Schlessinger's `(H4)` hull-to-isomorphism criterion (`IsHullMorphism` and
`isIso_of_isHullMorphism`), and the `(1 + 𝔪_A)`-orbit sharpness witness (`unitOrbitDefFunctor`).

## Main declarations

- `TauCeti.Deformation.TangentSpace.mapLinear`,
  `TauCeti.Deformation.TangentSpace.mapLinearEquiv`,
  `TauCeti.Deformation.TangentSpace.objPullbackEquiv`.
- `TauCeti.Deformation.smallExtAct`,
  `TauCeti.Deformation.exists_smallExtAct_eq_of_map_eq`,
  `TauCeti.Deformation.bijective_smallExtAct_pair_of_hasSchlessingerH4`,
  `TauCeti.Deformation.existsUnique_smallExtAct_eq_of_map_eq`.
- `TauCeti.Deformation.relPullbackMap`,
  `TauCeti.Deformation.IsSmallExtSmoothNatTrans`,
  `TauCeti.Deformation.IsUnobstructedFunctor`,
  `TauCeti.Deformation.IsHullMorphism`,
  `TauCeti.Deformation.surjective_relPullbackMap_of_surjective`,
  `TauCeti.Deformation.isFormallySmoothNatTrans_iff_forall_surjective`,
  `TauCeti.Deformation.surjective_app_of_isSmallExtSmoothNatTrans`,
  `TauCeti.Deformation.isUnobstructedFunctor_iff_forall_surjective`,
  `TauCeti.Deformation.surjective_mapLinear_of_isFormallySmoothNatTrans`,
  `TauCeti.Deformation.isUnobstructedFunctor_of_isFormallySmoothNatTrans`,
  `TauCeti.Deformation.isIso_of_isHullMorphism`.
- `TauCeti.Deformation.maxIdealDefFunctor`,
  `TauCeti.Deformation.maxIdealTangentLinearEquiv`,
  `TauCeti.Deformation.unitOrbitSetoid`,
  `TauCeti.Deformation.unitOrbitDefFunctor`,
  `TauCeti.Deformation.toUnitOrbitNatTrans`,
  `TauCeti.Deformation.not_isIso_toUnitOrbitNatTrans`,
  `TauCeti.Deformation.not_hasSchlessingerH4_unitOrbitDefFunctor`,
  `TauCeti.Deformation.not_isHullMorphism_toTerminal_maxIdealDefFunctor`.
-/

@[expose] public section
open CategoryTheory Limits IsLocalRing AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Polynomial DualNumber
universe u v w

namespace TauCeti.Deformation
open ArtinLocalAlg
section Differentials
variable {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]

/-- The `k`-linear differential `dη : TangentSpace F →ₗ[k] TangentSpace G` of `η : F ⟶ G`. -/
noncomputable def TangentSpace.mapLinear {F G : ArtinLocalAlg W k ⥤ Type w} [HasSchlessingerH0 F]
    [HasSchlessingerH2 F] [HasSchlessingerH0 G] [HasSchlessingerH2 G] (η : F ⟶ G) : TangentSpace F
    →ₗ[k] TangentSpace G where
  toFun x := ⟨η.app (dualNumbers W k) x.val⟩
  map_add' x y := by
    let P := ArtinLocalAlg.pullback (toResidue (dualNumbers W k)) (toResidue (dualNumbers W k))
      (toResidue_surjective (dualNumbers W k))
    let z : F.obj P := (TangentSpace.pullbackEquiv F).symm (x, y)
    have hspec := (TangentSpace.pullbackEquiv F).apply_symm_apply (x, y)
    have hx : F.map (pullbackFst _ _ _) z = x.val := congrArg (fun p ↦ p.1.val) hspec
    have hy : F.map (pullbackSnd _ _ _) z = y.val := congrArg (fun p ↦ p.2.val) hspec
    apply TangentSpace.ext
    change η.app _ (x + y).val = ((⟨η.app _ x.val⟩ : TangentSpace G) + ⟨η.app _ y.val⟩).val
    rw [TangentSpace.add_val_of_map F hx hy, NatTrans.naturality_apply,
      TangentSpace.add_val_of_map G ((NatTrans.naturality_apply η _ z).symm.trans (congrArg _ hx))
        ((NatTrans.naturality_apply η _ z).symm.trans (congrArg _ hy))]
  map_smul' c x := TangentSpace.ext <| by
    change η.app (dualNumbers W k) (c • x).val = (c • (⟨η.app _ x.val⟩ : TangentSpace G)).val
    rw [TangentSpace.smul_val, TangentSpace.smul_val, NatTrans.naturality_apply]

/-- Definitional evaluation of `TangentSpace.mapLinear η` on a tangent vector `x`. -/
theorem TangentSpace.mapLinear_def {F G : ArtinLocalAlg W k ⥤ Type w} [HasSchlessingerH0 F]
    [HasSchlessingerH2 F] [HasSchlessingerH0 G] [HasSchlessingerH2 G] (η : F ⟶ G) (x : TangentSpace
    F) : TangentSpace.mapLinear η x = ⟨η.app (dualNumbers W k) x.val⟩ := rfl

/-- Underlying dual-number value of `TangentSpace.mapLinear η x`. -/
@[simp, grind =] theorem TangentSpace.mapLinear_apply_val {F G : ArtinLocalAlg W k ⥤ Type w}
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] [HasSchlessingerH0 G] [HasSchlessingerH2 G] (η : F
    ⟶ G) (x : TangentSpace F) : (TangentSpace.mapLinear η x).val = η.app (dualNumbers W k) x.val :=
    rfl

/-- The differential of `𝟙 F` is `LinearMap.id`. -/
@[simp, grind =] theorem TangentSpace.mapLinear_id (F : ArtinLocalAlg W k ⥤ Type w)
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] :
    TangentSpace.mapLinear (𝟙 F) = LinearMap.id := LinearMap.ext fun _ ↦ rfl

/-- Functoriality of `TangentSpace.mapLinear` under composition of natural transformations. -/
@[simp, grind =] theorem TangentSpace.mapLinear_comp {F G H : ArtinLocalAlg W k ⥤ Type w}
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] [HasSchlessingerH0 G] [HasSchlessingerH2 G]
    [HasSchlessingerH0 H] [HasSchlessingerH2 H] (η : F ⟶ G) (θ : G ⟶ H) : TangentSpace.mapLinear (η
    ≫ θ) = (TangentSpace.mapLinear θ).comp (TangentSpace.mapLinear η) := by ext; rfl

/-- Any natural isomorphism `e : F ≅ G` induces a `k`-linear isomorphism of tangent spaces. -/
noncomputable def TangentSpace.mapLinearEquiv {F G : ArtinLocalAlg W k ⥤ Type w} [HasSchlessingerH0
    F] [HasSchlessingerH2 F] [HasSchlessingerH0 G] [HasSchlessingerH2 G] (e : F ≅ G) : TangentSpace
    F ≃ₗ[k] TangentSpace G :=
  LinearEquiv.ofLinearMap (TangentSpace.mapLinear e.hom) (TangentSpace.mapLinear e.inv)
    (by rw [← TangentSpace.mapLinear_comp, e.inv_hom_id, TangentSpace.mapLinear_id])
    (by rw [← TangentSpace.mapLinear_comp, e.hom_inv_id, TangentSpace.mapLinear_id])

/-- Underlying linear map of `TangentSpace.mapLinearEquiv e` equals `TangentSpace.mapLinear e.hom`.
-/
theorem TangentSpace.mapLinearEquiv_def {F G : ArtinLocalAlg W k ⥤ Type w} [HasSchlessingerH0 F]
    [HasSchlessingerH2 F] [HasSchlessingerH0 G] [HasSchlessingerH2 G] (e : F ≅ G) :
    (TangentSpace.mapLinearEquiv e).toLinearMap = TangentSpace.mapLinear e.hom := rfl

/-- Underlying dual-number value of `TangentSpace.mapLinearEquiv e x`. -/
@[simp, grind =] theorem TangentSpace.mapLinearEquiv_apply_val {F G : ArtinLocalAlg W k ⥤ Type w}
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] [HasSchlessingerH0 G] [HasSchlessingerH2 G] (e : F
    ≅ G) (x : TangentSpace F) : (TangentSpace.mapLinearEquiv e x).val = e.hom.app (dualNumbers W k)
    x.val := rfl

/-- Underlying dual-number value of `(TangentSpace.mapLinearEquiv e).symm y`. -/
@[simp, grind =] theorem TangentSpace.mapLinearEquiv_symm_apply_val {F G : ArtinLocalAlg W k ⥤ Type
    w} [HasSchlessingerH0 F] [HasSchlessingerH2 F] [HasSchlessingerH0 G] [HasSchlessingerH2 G] (e :
    F ≅ G) (y : TangentSpace G) : ((TangentSpace.mapLinearEquiv e).symm y).val = e.inv.app
    (dualNumbers W k) y.val := rfl

end Differentials
section SmallExtAct
variable {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]

/-- Canonical `(H0) + (H2)` bijection `F(A' ×_k k[ε]) ≃ F(A') × TangentSpace F`. -/
noncomputable def TangentSpace.objPullbackEquiv (F : ArtinLocalAlg W k ⥤ Type w) [HasSchlessingerH0
    F] [HasSchlessingerH2 F] (A' : ArtinLocalAlg W k) : F.obj (ArtinLocalAlg.pullback (toResidue
    A') (toResidue (dualNumbers W k)) (toResidue_surjective (dualNumbers W k))) ≃ F.obj A' ×
    TangentSpace F :=
  have := (HasSchlessingerH0.nonempty_unique_residue (F := F)).some
  (Equiv.ofBijective _ (HasSchlessingerH2.bijective_pullback_dualNumbers (F := F) A')).trans
    ⟨fun x ↦ (x.1.1, ⟨x.1.2⟩), fun p ↦ ⟨(p.1, p.2.val), Subsingleton.elim _ _⟩,
     fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩

/-- Definitional evaluation of `TangentSpace.objPullbackEquiv F A'` via pullback projections. -/
theorem TangentSpace.objPullbackEquiv_def (F : ArtinLocalAlg W k ⥤ Type w) [HasSchlessingerH0 F]
    [HasSchlessingerH2 F] (A' : ArtinLocalAlg W k) (z : F.obj (ArtinLocalAlg.pullback (toResidue
    A') (toResidue (dualNumbers W k)) (toResidue_surjective (dualNumbers W k)))) :
    TangentSpace.objPullbackEquiv F A' z = (F.map (pullbackFst _ _ _) z, ⟨F.map (pullbackSnd _ _ _)
    z⟩) := rfl

/-- First component of `TangentSpace.objPullbackEquiv F A' z`. -/
@[simp, grind =] theorem TangentSpace.objPullbackEquiv_apply_fst (F : ArtinLocalAlg W k ⥤ Type w)
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] (A' : ArtinLocalAlg W k) (z : F.obj
    (ArtinLocalAlg.pullback (toResidue A') (toResidue (dualNumbers W k)) (toResidue_surjective
    (dualNumbers W k)))) : (TangentSpace.objPullbackEquiv F A' z).1 = F.map (pullbackFst _ _ _) z
    := rfl

/-- Underlying dual-number value of the second component of `TangentSpace.objPullbackEquiv F A' z`.
-/
@[simp, grind =] theorem TangentSpace.objPullbackEquiv_apply_snd_val (F : ArtinLocalAlg W k ⥤ Type
    w) [HasSchlessingerH0 F] [HasSchlessingerH2 F] (A' : ArtinLocalAlg W k) (z : F.obj
    (ArtinLocalAlg.pullback (toResidue A') (toResidue (dualNumbers W k)) (toResidue_surjective
    (dualNumbers W k)))) : (TangentSpace.objPullbackEquiv F A' z).2.val = F.map (pullbackSnd _ _ _)
    z := rfl

private theorem objPullbackEquiv_eq_symm {F : ArtinLocalAlg W k ⥤ Type w} [HasSchlessingerH0 F]
    [HasSchlessingerH2 F] {A' : ArtinLocalAlg W k} {z : F.obj (ArtinLocalAlg.pullback (toResidue
    A') (toResidue (dualNumbers W k)) (toResidue_surjective (dualNumbers W k)))} {x' : F.obj A'} {v
    : TangentSpace F} (hx : F.map (pullbackFst _ _ _) z = x') (hv : F.map (pullbackSnd _ _ _) z =
    v.val) : z = (TangentSpace.objPullbackEquiv F A').symm (x', v) :=
  (TangentSpace.objPullbackEquiv F A').injective <|
    ((TangentSpace.objPullbackEquiv F A').apply_symm_apply (x', v)).symm ▸
      Prod.ext hx (TangentSpace.ext hv)

/-- Additive group action of `TangentSpace F` on `F.obj A'` along `[IsAnnihilatedHom p]`. -/
noncomputable def smallExtAct {F : ArtinLocalAlg W k ⥤ Type w} [HasSchlessingerH0 F]
    [HasSchlessingerH2 F] {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) [hp : IsAnnihilatedHom p] (t :
    AnnihilatedKer p) (v : TangentSpace F) (x' : F.obj A') : F.obj A' :=
  F.map (smallExtShearHom p t ≫ pullbackSnd p p hp.surjective)
    ((TangentSpace.objPullbackEquiv F A').symm (x', v))

/-- Characterization of `smallExtAct p t v x'` via any lift `z` in `F(A' ×_k k[ε])` with
projections `x'` and `v.val`. -/
theorem smallExtAct_def {F : ArtinLocalAlg W k ⥤ Type w} [HasSchlessingerH0 F] [HasSchlessingerH2
    F] {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) [hp : IsAnnihilatedHom p] (t : AnnihilatedKer p) (v
    : TangentSpace F) (x' : F.obj A') {z : F.obj (ArtinLocalAlg.pullback (toResidue A') (toResidue
    (dualNumbers W k)) (toResidue_surjective (dualNumbers W k)))} (hx : F.map (pullbackFst _ _ _) z
    = x') (hv : F.map (pullbackSnd _ _ _) z = v.val) : smallExtAct p t v x' = F.map
    (smallExtShearHom p t ≫ pullbackSnd p p hp.surjective) z :=
  congrArg (F.map _) (objPullbackEquiv_eq_symm hx hv).symm

private theorem lift_pullback_fst_apply {A' A'' A B : ArtinLocalAlg W k} {f : A' ⟶ A} {g : A'' ⟶ A}
    (hg : Function.Surjective g.hom.left.hom) (φ : B ⟶ A') (ψ : B ⟶ A'') (h : φ ≫ f = ψ ≫ g) (b :
    B.obj.left) : (((ArtinLocalAlg.isPullback f g hg).lift φ ψ h).hom.left.hom b).1.1 =
    φ.hom.left.hom b := by
  have hf := congrArg (fun θ ↦ θ.hom.left.hom b) ((ArtinLocalAlg.isPullback f g hg).lift_fst φ ψ h)
  rwa [comp_hom_left_hom_apply, pullbackFst_hom_left_hom_apply] at hf

private theorem lift_pullback_snd_apply {A' A'' A B : ArtinLocalAlg W k} {f : A' ⟶ A} {g : A'' ⟶ A}
    (hg : Function.Surjective g.hom.left.hom) (φ : B ⟶ A') (ψ : B ⟶ A'') (h : φ ≫ f = ψ ≫ g) (b :
    B.obj.left) : (((ArtinLocalAlg.isPullback f g hg).lift φ ψ h).hom.left.hom b).1.2 =
    ψ.hom.left.hom b := by
  have hs := congrArg (fun θ ↦ θ.hom.left.hom b) ((ArtinLocalAlg.isPullback f g hg).lift_snd φ ψ h)
  rwa [comp_hom_left_hom_apply, pullbackSnd_hom_left_hom_apply] at hs

/-- The zero tangent vector acts trivially under `smallExtAct`. -/
@[simp, grind =] theorem smallExtAct_zero {F : ArtinLocalAlg W k ⥤ Type w} [HasSchlessingerH0 F]
    [HasSchlessingerH2 F] {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) [hp : IsAnnihilatedHom p] (t :
    AnnihilatedKer p) (x' : F.obj A') : smallExtAct p t (0 : TangentSpace F) x' = x' := by
  let ip := ArtinLocalAlg.isPullback (toResidue A') (toResidue (dualNumbers W k))
    (toResidue_surjective _)
  let hcond : 𝟙 A' ≫ toResidue A' = (toResidue A' ≫ fromResidueDualNumbers W k) ≫
    toResidue (dualNumbers W k) := (eq_toResidue _).trans (eq_toResidue _).symm
  let zeroSec := ip.lift (𝟙 A') (toResidue A' ≫ fromResidueDualNumbers W k) hcond
  have hzero_val : (0 : TangentSpace F).val = F.map (toResidue A' ≫ fromResidueDualNumbers W k)
      x' := by
    rw [Functor.map_comp_apply,
      (HasSchlessingerH0.nonempty_unique_residue (F := F)).some.uniq (F.map (toResidue A') x')]; rfl
  rw [smallExtAct_def p t 0 x' (z := F.map zeroSec x')
    (by rw [← Functor.map_comp_apply, ip.lift_fst, Functor.map_id_apply])
    (by rw [← Functor.map_comp_apply, ip.lift_snd, hzero_val]), ← Functor.map_comp_apply]
  suffices hcomp : zeroSec ≫ smallExtShearHom p t ≫ pullbackSnd p p hp.surjective = 𝟙 A' by
    rw [hcomp, Functor.map_id_apply]
  ext a'; rw [comp_hom_left_hom_apply, smallExtShearHom_snd_apply,
    lift_pullback_fst_apply _ _ _ hcond a', lift_pullback_snd_apply _ _ _ hcond a']
  have hsnd0 : TrivSqZeroExt.snd (R := k) (M := k) ((toResidue A' ≫ fromResidueDualNumbers W
    k).hom.left.hom a') = 0 := by
    rw [comp_hom_left_hom_apply, fromResidueDualNumbers_hom_left_hom_apply]; rfl
  rw [hsnd0, zero_smul, AnnihilatedKer.zero_val, add_zero]

/-- Additivity `smallExtAct p t (u + v) x' = smallExtAct p t u (smallExtAct p t v x')`. -/
@[simp, grind =] theorem smallExtAct_add {F : ArtinLocalAlg W k ⥤ Type w} [HasSchlessingerH0 F]
    [HasSchlessingerH2 F] {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) [hp : IsAnnihilatedHom p] (t :
    AnnihilatedKer p) (u v : TangentSpace F) (x' : F.obj A') : smallExtAct p t (u + v) x' =
    smallExtAct p t u (smallExtAct p t v x') := by
  let D := dualNumbers W k
  let ipA := ArtinLocalAlg.isPullback (toResidue A') (toResidue D) (toResidue_surjective D)
  let ipD := ArtinLocalAlg.isPullback (toResidue D) (toResidue D) (toResidue_surjective D)
  let P₁ := ArtinLocalAlg.pullback (toResidue A') (toResidue D) (toResidue_surjective D)
  let Q := ArtinLocalAlg.pullback (toResidue P₁) (toResidue D) (toResidue_surjective D)
  let z_xv : F.obj P₁ := (TangentSpace.objPullbackEquiv F A').symm (x', v)
  have hspec_xv := (TangentSpace.objPullbackEquiv F A').apply_symm_apply (x', v)
  let w : F.obj Q := (TangentSpace.objPullbackEquiv F P₁).symm (z_xv, u)
  have hspec_w := (TangentSpace.objPullbackEquiv F P₁).apply_symm_apply (z_xv, u)
  have hw_1 : F.map (pullbackFst _ _ _) w = z_xv := congrArg Prod.fst hspec_w
  have hw_2 : F.map (pullbackSnd _ _ _) w = u.val := congrArg (fun q ↦ q.2.val) hspec_w
  let pairDD := ipD.lift (pullbackSnd (toResidue P₁) (toResidue D) (toResidue_surjective D))
    (pullbackFst _ _ _ ≫ pullbackSnd _ _ _) ((eq_toResidue _).trans (eq_toResidue _).symm)
  have huv_val : (u + v).val = F.map (pairDD ≫ addDualNumbers W k) w := by
    rw [Functor.map_comp_apply]
    exact TangentSpace.add_val_of_map F (by rw [← Functor.map_comp_apply, ipD.lift_fst, hw_2])
      (by rw [← Functor.map_comp_apply, ipD.lift_snd, Functor.map_comp_apply, hw_1]
          exact congrArg (fun q ↦ q.2.val) hspec_xv)
  let shSnd := smallExtShearHom p t ≫ pullbackSnd p p hp.surjective
  let mapL := ipA.lift (pullbackFst (toResidue P₁) (toResidue D) (toResidue_surjective D) ≫
    pullbackFst _ _ _) (pairDD ≫ addDualNumbers W k) ((eq_toResidue _).trans (eq_toResidue _).symm)
  let mapR := ipA.lift (pullbackFst (toResidue P₁) (toResidue D) (toResidue_surjective D) ≫ shSnd)
    (pullbackSnd _ _ _) ((eq_toResidue _).trans (eq_toResidue _).symm)
  rw [smallExtAct_def p t (u + v) x' (z := F.map mapL w)
      (by rw [← Functor.map_comp_apply, ipA.lift_fst, Functor.map_comp_apply, hw_1]
          exact congrArg Prod.fst hspec_xv)
      (by rw [← Functor.map_comp_apply, ipA.lift_snd, huv_val]),
    smallExtAct_def p t u (smallExtAct p t v x') (z := F.map mapR w)
      (by rw [← Functor.map_comp_apply, ipA.lift_fst, Functor.map_comp_apply, hw_1]; rfl)
      (by rw [← Functor.map_comp_apply, ipA.lift_snd, hw_2]),
    ← Functor.map_comp_apply, ← Functor.map_comp_apply]
  suffices hmor : mapL ≫ shSnd = mapR ≫ shSnd by rw [hmor]
  ext q
  change (smallExtShearHom p t ≫ pullbackSnd p p hp.surjective).hom.left.hom (mapL.hom.left.hom q)
    = (smallExtShearHom p t ≫ pullbackSnd p p hp.surjective).hom.left.hom (mapR.hom.left.hom q)
  rw [smallExtShearHom_snd_apply, smallExtShearHom_snd_apply]
  let pF := pullbackFst (toResidue P₁) (toResidue D) (toResidue_surjective D)
  let pS := pullbackSnd (toResidue P₁) (toResidue D) (toResidue_surjective D)
  have hEq : ∀ {X Y : ArtinLocalAlg W k} (u : Q ⟶ X) (v : Q ⟶ Y),
      u ≫ toResidue X = v ≫ toResidue Y := fun _ _ ↦ (eq_toResidue _).trans (eq_toResidue _).symm
  have hL1 : (mapL.hom.left.hom q).1.1 = q.1.1.1.1 := by
    have hf := lift_pullback_fst_apply (toResidue_surjective D) (pF ≫ pullbackFst _ _ _)
      (pairDD ≫ addDualNumbers W k) (hEq _ _) q
    rwa [comp_hom_left_hom_apply, pullbackFst_hom_left_hom_apply,
      pullbackFst_hom_left_hom_apply] at hf
  have hL2 : ((mapL.hom.left.hom q).1.2 : k[ε]) =
      (addDualNumbers W k).hom.left.hom (pairDD.hom.left.hom q) := by
    have hs := lift_pullback_snd_apply (toResidue_surjective D) (pF ≫ pullbackFst _ _ _)
      (pairDD ≫ addDualNumbers W k) (hEq _ _) q
    rwa [comp_hom_left_hom_apply] at hs
  have hpair1 : ((pairDD.hom.left.hom q).1.1 : k[ε]) = q.1.2 := by
    have hf := lift_pullback_fst_apply (toResidue_surjective D) pS (pF ≫ pullbackSnd _ _ _)
      (hEq _ _) q
    rwa [pullbackSnd_hom_left_hom_apply] at hf
  have hpair2 : ((pairDD.hom.left.hom q).1.2 : k[ε]) = q.1.1.1.2 := by
    have hs := lift_pullback_snd_apply (toResidue_surjective D) pS (pF ≫ pullbackSnd _ _ _)
      (hEq _ _) q
    rwa [comp_hom_left_hom_apply, pullbackFst_hom_left_hom_apply,
      pullbackSnd_hom_left_hom_apply] at hs
  have hR1 : (mapR.hom.left.hom q).1.1 =
      q.1.1.1.1 + (TrivSqZeroExt.snd (R := k) (M := k) q.1.1.1.2 • t).val := by
    have hf := lift_pullback_fst_apply (toResidue_surjective D) (pF ≫ shSnd) pS (hEq _ _) q
    rw [comp_hom_left_hom_apply, pullbackFst_hom_left_hom_apply] at hf
    exact hf.trans (smallExtShearHom_snd_apply p t q.1.1)
  have hR2 : ((mapR.hom.left.hom q).1.2 : k[ε]) = q.1.2 := by
    have hs := lift_pullback_snd_apply (toResidue_surjective D) (pF ≫ shSnd) pS (hEq _ _) q
    rwa [pullbackSnd_hom_left_hom_apply] at hs
  have hL2_snd : TrivSqZeroExt.snd (R := k) (M := k) (mapL.hom.left.hom q).1.2 = TrivSqZeroExt.snd
    (R := k) (M := k) q.1.2 + TrivSqZeroExt.snd (R := k) (M := k) q.1.1.1.2 := by
    have hl := congrArg (TrivSqZeroExt.snd (R := k) (M := k)) (hL2.trans
      (addDualNumbers_hom_left_hom_apply W k (pairDD.hom.left.hom q)))
    rw [hpair1, hpair2] at hl; exact hl.trans (zero_add _)
  rw [hL1, hL2_snd, hR1, hR2, add_smul, AnnihilatedKer.add_val]; abel

/-- `smallExtAct p t v` preserves fibers of `F.map p`. -/
@[simp, grind =] theorem smallExtAct_map {F : ArtinLocalAlg W k ⥤ Type w} [HasSchlessingerH0 F]
    [HasSchlessingerH2 F] {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) [hp : IsAnnihilatedHom p] (t :
    AnnihilatedKer p) (v : TangentSpace F) (x' : F.obj A') : F.map p (smallExtAct p t v x') = F.map
    p x' := by
  dsimp [smallExtAct]
  rw [← Functor.map_comp_apply, Category.assoc, ← pullback_condition p p hp.surjective, ←
    Category.assoc, smallExtShearHom_fst, Functor.map_comp_apply]
  exact congrArg (F.map p) (congrArg Prod.fst
    ((TangentSpace.objPullbackEquiv F A').apply_symm_apply (x', v)))

/-- Equivariance of `smallExtAct` with respect to natural transformations `η : F ⟶ G`. -/
@[simp, grind =] theorem app_smallExtAct {F G : ArtinLocalAlg W k ⥤ Type w} [HasSchlessingerH0 F]
    [HasSchlessingerH2 F] [HasSchlessingerH0 G] [HasSchlessingerH2 G] (η : F ⟶ G) {A' A :
    ArtinLocalAlg W k} (p : A' ⟶ A) [hp : IsAnnihilatedHom p] (t : AnnihilatedKer p) (v :
    TangentSpace F) (x' : F.obj A') : η.app A' (smallExtAct p t v x') = smallExtAct p t
    (TangentSpace.mapLinear η v) (η.app A' x') := by
  let z := (TangentSpace.objPullbackEquiv F A').symm (x', v)
  have hspec := (TangentSpace.objPullbackEquiv F A').apply_symm_apply (x', v)
  have hx : F.map (pullbackFst _ _ _) z = x' := congrArg Prod.fst hspec
  have hv : F.map (pullbackSnd _ _ _) z = v.val := congrArg (fun q ↦ q.2.val) hspec
  have hgx : G.map (pullbackFst _ _ _) (η.app _ z) = η.app A' x' :=
    (NatTrans.naturality_apply η _ z).symm.trans (congrArg (η.app A') hx)
  have hgv : G.map (pullbackSnd _ _ _) (η.app _ z) = (TangentSpace.mapLinear η v).val :=
    (NatTrans.naturality_apply η _ z).symm.trans (congrArg (η.app _) hv)
  exact (NatTrans.naturality_apply η _ z).trans
    (smallExtAct_def p t (TangentSpace.mapLinear η v) (η.app A' x') hgx hgv).symm

private theorem schlessingerPullbackMap_comp_smallExtShearHom {F : ArtinLocalAlg W k ⥤ Type w}
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) [hp :
    IsAnnihilatedHom p] (t : AnnihilatedKer p) (x' : F.obj A') (v : TangentSpace F) :
    (schlessingerPullbackMap F p p hp.surjective (F.map (smallExtShearHom p t)
    ((TangentSpace.objPullbackEquiv F A').symm (x', v)))).1 = (x', smallExtAct p t v x') := by
  let z := (TangentSpace.objPullbackEquiv F A').symm (x', v)
  have hx : F.map (pullbackFst _ _ _) z = x' := congrArg Prod.fst ((TangentSpace.objPullbackEquiv F
    A').apply_symm_apply (x', v))
  refine Prod.ext ?_ (by rw [schlessingerPullbackMap_apply_snd, ← Functor.map_comp_apply]; rfl)
  rw [schlessingerPullbackMap_apply_fst, ← Functor.map_comp_apply, smallExtShearHom_fst, hx]

/-- Under `(H1)`, `smallExtAct` acts transitively on every fiber of `F.map p`. -/
theorem exists_smallExtAct_eq_of_map_eq {F : ArtinLocalAlg W k ⥤ Type w} [HasSchlessingerH0 F]
    [HasSchlessingerH1 F] [HasSchlessingerH2 F] {A' A : ArtinLocalAlg W k} {p : A' ⟶ A} (hp :
    IsSmallExtension p) [IsAnnihilatedHom p] {t : A'.obj.left} (ht0 : t ≠ 0) (hker : RingHom.ker
    p.hom.left.hom = Ideal.span {t}) {x'₁ x'₂ : F.obj A'} (hmap : F.map p x'₁ = F.map p x'₂) : ∃ v
    : TangentSpace F, smallExtAct p ⟨t, hker.symm ▸ Ideal.mem_span_singleton_self t⟩ v x'₁ = x'₂ :=
    by
  obtain ⟨w, hw⟩ := HasSchlessingerH1.surjective_pullback_of_isSmallExtension p p hp ⟨(x'₁, x'₂),
    hmap⟩
  let iso := smallExtShearIso p ht0 hker
  let z := F.map iso.inv w; let pair := TangentSpace.objPullbackEquiv F A' z
  have hw_eq : F.map (smallExtShearHom p ⟨t, hker.symm ▸ Ideal.mem_span_singleton_self t⟩)
    ((TangentSpace.objPullbackEquiv F A').symm (pair.1, pair.2)) = w := by
    rw [(TangentSpace.objPullbackEquiv F A').symm_apply_apply z, ← smallExtShearIso_hom p ht0 hker,
      ← Functor.map_comp_apply, iso.inv_hom_id, Functor.map_id_apply]
  have hpair := schlessingerPullbackMap_comp_smallExtShearHom p ⟨t, hker.symm ▸
    Ideal.mem_span_singleton_self t⟩ pair.1 pair.2
  rw [hw_eq, hw] at hpair; obtain ⟨hx1, hact⟩ := Prod.mk.inj hpair.symm; exact ⟨pair.2, hx1 ▸ hact⟩

/-- Under `(H4)`, `(x', v) ↦ (x', smallExtAct p t v x')` is bijective onto the self-fiber product
of `F.obj A'` over `F.obj A`. -/
theorem bijective_smallExtAct_pair_of_hasSchlessingerH4 {F : ArtinLocalAlg W k ⥤ Type w}
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] [HasSchlessingerH4 F]
    {A' A : ArtinLocalAlg W k} {p : A' ⟶ A} (hp : IsSmallExtension p)
    [hpA : IsAnnihilatedHom p] {t : A'.obj.left} (ht0 : t ≠ 0)
    (hker : RingHom.ker p.hom.left.hom = Ideal.span {t}) :
    Function.Bijective (fun q : F.obj A' × TangentSpace F ↦
      let tKer : AnnihilatedKer p := ⟨t, hker.symm ▸ Ideal.mem_span_singleton_self t⟩
      (⟨(q.1, smallExtAct p tKer q.2 q.1), (smallExtAct_map p tKer q.2 q.1).symm⟩ :
        {r : F.obj A' × F.obj A' // F.map p r.1 = F.map p r.2})) := by
  let tKer : AnnihilatedKer p := ⟨t, hker.symm ▸ Ideal.mem_span_singleton_self t⟩
  let eShear := (F.mapIso (smallExtShearIso p ht0 hker)).toEquiv
  have hcomp : (fun q : F.obj A' × TangentSpace F ↦ (⟨(q.1, smallExtAct p tKer q.2 q.1),
    (smallExtAct_map p tKer q.2 q.1).symm⟩ :
        {r : F.obj A' × F.obj A' // F.map p r.1 = F.map p r.2})) =
      schlessingerPullbackMap F p p hpA.surjective ∘ eShear ∘
        (TangentSpace.objPullbackEquiv F A').symm := by
    funext ⟨x', v⟩; apply Subtype.ext
    change _ = (schlessingerPullbackMap F p p hpA.surjective (F.map (smallExtShearIso p ht0
      hker).hom ((TangentSpace.objPullbackEquiv F A').symm (x', v)))).1
    rw [smallExtShearIso_hom]
    exact (schlessingerPullbackMap_comp_smallExtShearHom p tKer x' v).symm
  rw [hcomp]; exact (HasSchlessingerH4.bijective_pullback_self_of_isSmallExtension p hp).comp
    (eShear.bijective.comp (TangentSpace.objPullbackEquiv F A').symm.bijective)

/-- Under `(H4)`, `smallExtAct` is free and transitive on every nonempty fiber of `F.map p`. -/
theorem existsUnique_smallExtAct_eq_of_map_eq {F : ArtinLocalAlg W k ⥤ Type w} [HasSchlessingerH0
    F] [HasSchlessingerH2 F] [HasSchlessingerH4 F] {A' A : ArtinLocalAlg W k} {p : A' ⟶ A} (hp :
    IsSmallExtension p) [IsAnnihilatedHom p] {t : A'.obj.left} (ht0 : t ≠ 0) (hker : RingHom.ker
    p.hom.left.hom = Ideal.span {t}) {x'₁ x'₂ : F.obj A'} (hmap : F.map p x'₁ = F.map p x'₂) : ∃! v
    : TangentSpace F, smallExtAct p ⟨t, hker.symm ▸ Ideal.mem_span_singleton_self t⟩ v x'₁ = x'₂ :=
    by
  have hbij := bijective_smallExtAct_pair_of_hasSchlessingerH4 (F := F) hp ht0 hker
  obtain ⟨⟨x'₀, v⟩, hv⟩ := hbij.2 ⟨(x'₁, x'₂), hmap⟩
  obtain ⟨hx₀, hv_eq⟩ := Prod.mk.inj (congrArg Subtype.val hv); subst hx₀
  exact ⟨v, hv_eq, fun u hu ↦ (Prod.mk.inj (hbij.1 (a₁ := (x'₀, u)) (a₂ := (x'₀, v)) (Subtype.ext
    (Prod.ext rfl (hu.trans hv_eq.symm))))).2⟩

end SmallExtAct
section SmoothAndHull
variable {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]

/-- Relative comparison map `F(A') → F(A) ×_{G(A)} G(A')`. -/
def relPullbackMap {F G : ArtinLocalAlg W k ⥤ Type w} (η : F ⟶ G) {A' A : ArtinLocalAlg W k} (p :
    A' ⟶ A) (x' : F.obj A') : {q : F.obj A × G.obj A' // G.map p q.2 = η.app A q.1} :=
  ⟨(F.map p x', η.app A' x'), (NatTrans.naturality_apply η p x').symm⟩

/-- Definitional formula for `relPullbackMap η p x'`. -/
theorem relPullbackMap_def {F G : ArtinLocalAlg W k ⥤ Type w} (η : F ⟶ G) {A' A : ArtinLocalAlg W
    k} (p : A' ⟶ A) (x' : F.obj A') : relPullbackMap η p x' = ⟨(F.map p x', η.app A' x'),
    (NatTrans.naturality_apply η p x').symm⟩ := rfl

/-- First component of `relPullbackMap η p x'` equals `F.map p x'`. -/
@[simp, grind =] theorem relPullbackMap_apply_fst {F G : ArtinLocalAlg W k ⥤ Type w} (η : F ⟶ G)
    {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) (x' : F.obj A') : (relPullbackMap η p x').1.1 = F.map p
    x' := rfl

/-- Second component of `relPullbackMap η p x'` equals `η.app A' x'`. -/
@[simp, grind =] theorem relPullbackMap_apply_snd {F G : ArtinLocalAlg W k ⥤ Type w} (η : F ⟶ G)
    {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) (x' : F.obj A') : (relPullbackMap η p x').1.2 = η.app
    A' x' := rfl

/-- Formal smoothness of `η : F ⟶ G` on small extensions in `ArtinLocalAlg W k`. -/
class IsSmallExtSmoothNatTrans {F G : ArtinLocalAlg W k ⥤ Type w} (η : F ⟶ G) : Prop where
  /-- Surjectivity of `relPullbackMap η p` along every small extension `p`. -/
  surjective_relPullbackMap_of_isSmallExtension : ∀ {A' A : ArtinLocalAlg W k} (p : A' ⟶ A),
    IsSmallExtension p → Function.Surjective (relPullbackMap η p)

/-- Characterization of `IsSmallExtSmoothNatTrans η` via surjectivity of `relPullbackMap η` along
every small extension. -/
@[grind =] theorem isSmallExtSmoothNatTrans_iff {F G : ArtinLocalAlg W k ⥤ Type w} (η : F ⟶
    G) : IsSmallExtSmoothNatTrans η ↔ ∀ {A' A : ArtinLocalAlg W k} (p : A' ⟶ A), IsSmallExtension p
    → Function.Surjective (relPullbackMap η p) :=
  ⟨fun h ↦ h.surjective_relPullbackMap_of_isSmallExtension, fun h ↦ ⟨h⟩⟩

/-- Unobstructedness of `F : ArtinLocalAlg W k ⥤ Type w` along all small extensions. -/
class IsUnobstructedFunctor (F : ArtinLocalAlg W k ⥤ Type w) : Prop where
  /-- Surjectivity of `F.map p` along every small extension `p`. -/
  surjective_map_of_isSmallExtension {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) :
    IsSmallExtension p → Function.Surjective (F.map p)

/-- Characterization of `IsUnobstructedFunctor F` via surjectivity of `F.map` along every small
extension. -/
@[grind =] theorem isUnobstructedFunctor_iff (F : ArtinLocalAlg W k ⥤ Type w) :
    IsUnobstructedFunctor F ↔ ∀ {A' A : ArtinLocalAlg W k} (p : A' ⟶ A), IsSmallExtension p →
    Function.Surjective (F.map p) := ⟨fun h ↦ h.surjective_map_of_isSmallExtension, fun h ↦ ⟨h⟩⟩

/-- Hull (minimally versal) morphism: formally smooth with bijective differential. -/
class IsHullMorphism {F G : ArtinLocalAlg W k ⥤ Type w} [HasSchlessingerH0 F] [HasSchlessingerH2 F]
    [HasSchlessingerH0 G] [HasSchlessingerH2 G] (η : F ⟶ G) : Prop extends IsSmallExtSmoothNatTrans
    η where
  /-- Bijectivity of `TangentSpace.mapLinear η`. -/
  bijective_mapLinear : Function.Bijective (TangentSpace.mapLinear η)

/-- Characterization of `IsHullMorphism η` as formal smoothness together with bijectivity of
`TangentSpace.mapLinear η`. -/
@[grind =] theorem isHullMorphism_iff {F G : ArtinLocalAlg W k ⥤ Type w} [HasSchlessingerH0
    F] [HasSchlessingerH2 F] [HasSchlessingerH0 G] [HasSchlessingerH2 G] (η : F ⟶ G) :
    IsHullMorphism η ↔ IsSmallExtSmoothNatTrans η ∧ Function.Bijective (TangentSpace.mapLinear η)
    :=
  ⟨fun h ↦ ⟨h.toIsSmallExtSmoothNatTrans, h.bijective_mapLinear⟩,
   fun ⟨h₁, h₂⟩ ↦ { toIsSmallExtSmoothNatTrans := h₁, bijective_mapLinear := h₂ }⟩

private theorem surjective_relPullbackMap_of_isIso {F G : ArtinLocalAlg W k ⥤ Type w} (η : F ⟶ G)
    {A' A : ArtinLocalAlg W k} (e : A' ⟶ A) [IsIso e] : Function.Surjective (relPullbackMap η e) :=
    fun ⟨⟨x, _⟩, hxy⟩ ↦
  ⟨F.map (inv e) x, Subtype.ext (Prod.ext
    (by rw [relPullbackMap_apply_fst, ← Functor.map_comp_apply, IsIso.inv_hom_id,
          Functor.map_id_apply])
    (by rw [relPullbackMap_apply_snd, NatTrans.naturality_apply, ← hxy, ← Functor.map_comp_apply,
          IsIso.hom_inv_id, Functor.map_id_apply]))⟩

private theorem surjective_relPullbackMap_comp {F G : ArtinLocalAlg W k ⥤ Type w} (η : F ⟶ G) {A''
    A' A : ArtinLocalAlg W k} {p : A'' ⟶ A'} {q : A' ⟶ A} (hp : Function.Surjective (relPullbackMap
    η p)) (hq : Function.Surjective (relPullbackMap η q)) : Function.Surjective (relPullbackMap η
    (p ≫ q)) := fun ⟨⟨x, z''⟩, hxz⟩ ↦ by
  obtain ⟨x', hx'⟩ := hq ⟨(x, G.map p z''), by rw [← Functor.map_comp_apply, hxz]⟩
  obtain ⟨x'', hx''⟩ := hp ⟨(x', z''), (congrArg (fun r ↦ r.1.2) hx').symm⟩
  refine ⟨x'', Subtype.ext (Prod.ext ?_ (congrArg (fun r ↦ r.1.2) hx''))⟩
  exact (Functor.map_comp_apply F p q x'').trans
    ((congrArg (F.map q) (congrArg (fun r ↦ r.1.1) hx'')).trans (congrArg (fun r ↦ r.1.1) hx'))

/-- Formal smoothness on small extensions propagates to every surjection in `ArtinLocalAlg W k`. -/
theorem surjective_relPullbackMap_of_surjective {F G : ArtinLocalAlg W k ⥤ Type w} (η : F ⟶ G) [hη
    : IsSmallExtSmoothNatTrans η] {B' B : ArtinLocalAlg W k} {q : B' ⟶ B} (hq : Function.Surjective
    q.hom.left.hom) : Function.Surjective (relPullbackMap η q) := by
  suffices hchain : ∀ {C' C : ArtinLocalAlg W k} (r : C' ⟶ C),
      IsSmallExtensionChain r → Function.Surjective (relPullbackMap η r) from
    hchain q (isSmallExtensionChain_of_surjective hq)
  intro C' C r hr; induction hr with
  | of_isIso e => exact surjective_relPullbackMap_of_isIso η e
  | of_isSmallExtension hp => exact hη.surjective_relPullbackMap_of_isSmallExtension _ hp
  | comp _ _ ihf ihg => exact surjective_relPullbackMap_comp η ihf ihg

/-- Formal smoothness is equivalent to surjectivity of `relPullbackMap` on all surjections. -/
theorem isFormallySmoothNatTrans_iff_forall_surjective {F G : ArtinLocalAlg W k ⥤ Type w} (η : F ⟶
    G) : IsSmallExtSmoothNatTrans η ↔ ∀ {B' B : ArtinLocalAlg W k} (q : B' ⟶ B),
    Function.Surjective q.hom.left.hom → Function.Surjective (relPullbackMap η q) :=
  ⟨fun h _ _ _ hq ↦ @surjective_relPullbackMap_of_surjective _ _ _ _ _ _ _ η h _ _ _ hq,
   fun h ↦ ⟨fun p hp ↦ h p hp.surjective⟩⟩

/-- Under `(H0)` on `F` and `G`, every formally smooth `η : F ⟶ G` is componentwise surjective. -/
theorem surjective_app_of_isSmallExtSmoothNatTrans {F G : ArtinLocalAlg W k ⥤ Type w}
    [HasSchlessingerH0 F] [HasSchlessingerH0 G] (η : F ⟶ G) [IsSmallExtSmoothNatTrans η] (A :
    ArtinLocalAlg W k) : Function.Surjective (η.app A) := fun y ↦ by
  have := (HasSchlessingerH0.nonempty_unique_residue (F := F)).some
  have := (HasSchlessingerH0.nonempty_unique_residue (F := G)).some
  obtain ⟨x, hx⟩ := surjective_relPullbackMap_of_surjective η A.toResidue_surjective
    ⟨(default, y), Subsingleton.elim _ _⟩; exact ⟨x, congrArg (fun r ↦ r.1.2) hx⟩

/-- A functor `F` is unobstructed iff `F.map q` is surjective for every surjective morphism `q`. -/
theorem isUnobstructedFunctor_iff_forall_surjective (F : ArtinLocalAlg W k ⥤ Type w) :
    IsUnobstructedFunctor F ↔ ∀ {B' B : ArtinLocalAlg W k} (q : B' ⟶ B), Function.Surjective
    q.hom.left.hom → Function.Surjective (F.map q) := by
  let τ : F ⟶ (Functor.const _).obj PUnit := { app := fun _ ↦ TypeCat.ofHom fun _ ↦ PUnit.unit }
  have hiff : ∀ {B' B : ArtinLocalAlg W k} (q : B' ⟶ B), Function.Surjective (F.map q) ↔
    Function.Surjective (relPullbackMap τ q) := fun q ↦
    ⟨fun h ⟨⟨x, _⟩, _⟩ ↦ let ⟨x', hx'⟩ := h x; ⟨x', Subtype.ext (Prod.ext hx' rfl)⟩,
     fun h x ↦ let ⟨x', hx'⟩ := h ⟨(x, PUnit.unit), rfl⟩; ⟨x', congrArg (fun r ↦ r.1.1) hx'⟩⟩
  refine ⟨fun h B' B q hq ↦ ?_, fun h ↦ ⟨fun p hp ↦ h p hp.surjective⟩⟩
  have : IsSmallExtSmoothNatTrans τ := ⟨fun p hp ↦ (hiff p).mp
    (h.surjective_map_of_isSmallExtension p hp)⟩
  exact (hiff q).mpr (surjective_relPullbackMap_of_surjective τ hq)

/-- Formal smoothness of `η : F ⟶ G` implies surjectivity of `TangentSpace.mapLinear η`. -/
theorem surjective_mapLinear_of_isFormallySmoothNatTrans {F G : ArtinLocalAlg W k ⥤ Type w}
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] [HasSchlessingerH0 G] [HasSchlessingerH2 G]
    (η : F ⟶ G) [IsSmallExtSmoothNatTrans η] : Function.Surjective (TangentSpace.mapLinear η) :=
  fun y ↦ let ⟨x, hx⟩ := surjective_app_of_isSmallExtSmoothNatTrans η (dualNumbers W k) y.val
    ⟨⟨x⟩, TangentSpace.ext hx⟩

/-- Formal smoothness transfers unobstructedness from `F` to `G` under `(H0)`. -/
theorem isUnobstructedFunctor_of_isFormallySmoothNatTrans {F G : ArtinLocalAlg W k ⥤ Type w}
    [HasSchlessingerH0 F] [HasSchlessingerH0 G] (η : F ⟶ G) [IsSmallExtSmoothNatTrans η]
    [hF : IsUnobstructedFunctor F] : IsUnobstructedFunctor G :=
  ⟨fun p hp y ↦ let ⟨x, hx⟩ := surjective_app_of_isSmallExtSmoothNatTrans η _ y
    let ⟨x', hx'⟩ := hF.surjective_map_of_isSmallExtension p hp x
    ⟨η.app _ x', ((NatTrans.naturality_apply η p x').symm.trans (congrArg _ hx')).trans hx⟩⟩

private theorem injective_app_step_of_isHullMorphism {F G : ArtinLocalAlg W k ⥤ Type w}
    [HasSchlessingerH0 F] [HasSchlessingerH1 F] [HasSchlessingerH2 F] [HasSchlessingerH0 G]
    [HasSchlessingerH2 G] [HasSchlessingerH4 G] (η : F ⟶ G) [hη : IsHullMorphism η] {A' A :
    ArtinLocalAlg W k} {p : A' ⟶ A} (hp : IsSmallExtension p) (hinjA : Function.Injective (η.app
    A)) : Function.Injective (η.app A') := fun x'₁ x'₂ h12 ↦ by
  have hmapG : G.map p (η.app A' x'₁) = G.map p (η.app A' x'₂) := congrArg (G.map p) h12
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply] at hmapG
  let _ : IsAnnihilatedHom p := hp.isAnnihilatedHom
  obtain ⟨_, t, ht0, hker, _⟩ := (isSmallExtension_iff p).mp hp
  let tKer : AnnihilatedKer p := ⟨t, hker.symm ▸ Ideal.mem_span_singleton_self t⟩
  obtain ⟨v, rfl⟩ := exists_smallExtAct_eq_of_map_eq hp ht0 hker (hinjA hmapG)
  have hactG : smallExtAct p tKer (TangentSpace.mapLinear η v) (η.app A' x'₁) = η.app A' x'₁ :=
    (app_smallExtAct η p tKer v x'₁).symm.trans h12.symm
  obtain ⟨_, _, hw_uniq⟩ := existsUnique_smallExtAct_eq_of_map_eq (F := G) hp ht0 hker (x'₁ :=
    η.app A' x'₁) (x'₂ := η.app A' x'₁) rfl
  have hdv0 : TangentSpace.mapLinear η v = 0 := (hw_uniq (TangentSpace.mapLinear η v) hactG).trans
    (hw_uniq 0 (smallExtAct_zero p tKer _)).symm
  rw [hη.bijective_mapLinear.1 (hdv0.trans (map_zero (TangentSpace.mapLinear η)).symm),
    smallExtAct_zero]

/-- **Schlessinger's Hull-to-Isomorphism Criterion**: if `η : F ⟶ G` is a hull morphism, `F`
satisfies `(H1)`, and `G` satisfies `(H4)`, then `η` is a natural isomorphism. -/
theorem isIso_of_isHullMorphism {F G : ArtinLocalAlg W k ⥤ Type w} [HasSchlessingerH0 F]
    [HasSchlessingerH1 F] [HasSchlessingerH2 F] [HasSchlessingerH0 G] [HasSchlessingerH2 G]
    [HasSchlessingerH4 G] (η : F ⟶ G) [IsHullMorphism η] : IsIso η := by
  rw [NatTrans.isIso_iff_isIso_app]; intro A; rw [isIso_iff_bijective]
  refine ⟨?_, surjective_app_of_isSmallExtSmoothNatTrans η A⟩
  suffices hchain : ∀ {B' B : ArtinLocalAlg W k} (q : B' ⟶ B),
      IsSmallExtensionChain q → Function.Injective (η.app B) → Function.Injective (η.app B') by
    have := (HasSchlessingerH0.nonempty_unique_residue (F := F)).some
    exact hchain (toResidue A) (isSmallExtensionChain_toResidue A) fun _ _ _ ↦ Subsingleton.elim _ _
  intro B' B q hq; induction hq with
  | @of_isIso C' C e _ =>
    intro hinjC x₁ x₂ hx
    have hmap : η.app C (F.map e x₁) = η.app C (F.map e x₂) := by
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hx]
    have hinv := congrArg (F.map (inv e)) (hinjC hmap)
    rwa [← Functor.map_comp_apply, ← Functor.map_comp_apply, IsIso.hom_inv_id,
      Functor.map_id_apply, Functor.map_id_apply] at hinv
  | of_isSmallExtension hp => exact injective_app_step_of_isHullMorphism η hp
  | comp _ _ ihf ihg => exact fun hinj ↦ ihf (ihg hinj)

end SmoothAndHull
section Witnesses

/-- Maximal-ideal deformation functor `A ↦ maximalIdeal A.obj.left` on `ArtinLocalAlg W k`. -/
def maxIdealDefFunctor (W : Type u) [CommRing W] (k : Type v) [Field k] [Algebra W k] :
    ArtinLocalAlg W k ⥤ Type v where
  obj A := maximalIdeal A.obj.left
  map φ := TypeCat.ofHom fun x ↦ ⟨φ.hom.left.hom x.1, augmentation_eq_zero_iff.mp
    ((augmentation_hom_apply φ x.1).trans (augmentation_eq_zero_iff.mpr x.2))⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl

/-- Definitional object action of `maxIdealDefFunctor W k` on `A : ArtinLocalAlg W k`. -/
theorem maxIdealDefFunctor_def (W : Type u) [CommRing W] (k : Type v) [Field k] [Algebra W k] (A :
    ArtinLocalAlg W k) : (maxIdealDefFunctor W k).obj A = maximalIdeal A.obj.left := rfl

/-- Underlying ring element of `(maxIdealDefFunctor W k).map φ x`. -/
@[simp, grind =] theorem maxIdealDefFunctor_map_coe {W : Type u} [CommRing W] {k : Type v} [Field
    k] [Algebra W k] {A B : ArtinLocalAlg W k} (φ : A ⟶ B) (x : (maxIdealDefFunctor W k).obj A) :
    Subtype.val (p := (· ∈ maximalIdeal B.obj.left)) ((maxIdealDefFunctor W k).map φ x) =
    φ.hom.left.hom (Subtype.val (p := (· ∈ maximalIdeal A.obj.left)) x) := rfl

private theorem bijective_pullback_maxIdealDefFunctor {W : Type u} [CommRing W] {k : Type v} [Field
    k] [Algebra W k] {A' A'' A : ArtinLocalAlg W k} (f : A' ⟶ A) (g : A'' ⟶ A) (hg :
    Function.Surjective g.hom.left.hom) : Function.Bijective (schlessingerPullbackMap
    (maxIdealDefFunctor W k) f g hg) := by
  refine ⟨fun x y h ↦ ?_, fun ⟨⟨m₁, m₂⟩, hq⟩ ↦ ?_⟩
  · have h₁ : (x : maximalIdeal _).1.1.1 = (y : maximalIdeal _).1.1.1 := by
      have hf := congrArg (fun r ↦ Subtype.val (p := (· ∈ maximalIdeal A'.obj.left)) r.1.1) h
      rwa [schlessingerPullbackMap_apply_fst, schlessingerPullbackMap_apply_fst,
        maxIdealDefFunctor_map_coe, maxIdealDefFunctor_map_coe, pullbackFst_hom_left_hom_apply,
        pullbackFst_hom_left_hom_apply] at hf
    have h₂ : (x : maximalIdeal _).1.1.2 = (y : maximalIdeal _).1.1.2 := by
      have hs := congrArg (fun r ↦ Subtype.val (p := (· ∈ maximalIdeal A''.obj.left)) r.1.2) h
      rwa [schlessingerPullbackMap_apply_snd, schlessingerPullbackMap_apply_snd,
        maxIdealDefFunctor_map_coe, maxIdealDefFunctor_map_coe, pullbackSnd_hom_left_hom_apply,
        pullbackSnd_hom_left_hom_apply] at hs
    exact Subtype.ext (Subtype.ext (Prod.ext h₁ h₂))
  · let zP : (ArtinLocalAlg.pullback f g hg).obj.left :=
      ⟨(m₁.1, m₂.1), congrArg (fun r : maximalIdeal A.obj.left ↦ (r : A.obj.left)) hq⟩
    have hzP : zP ∈ maximalIdeal (ArtinLocalAlg.pullback f g hg).obj.left :=
      augmentation_eq_zero_iff.mp <| ((DFunLike.congr_fun (augmentation_pullback f g hg) zP).trans
      (pullbackAugmentation_apply f g zP)).trans (augmentation_eq_zero_iff.mpr m₁.2)
    exact ⟨(⟨zP, hzP⟩ : maximalIdeal (ArtinLocalAlg.pullback f g hg).obj.left), Subtype.ext
      (Prod.ext (Subtype.ext (pullbackFst_hom_left_hom_apply f g hg zP)) (Subtype.ext
      (pullbackSnd_hom_left_hom_apply f g hg zP)))⟩

/-- `maxIdealDefFunctor W k` satisfies `(H0)`. -/
instance instHasSchlessingerH0MaxIdealDefFunctor (W : Type u) [CommRing W] (k : Type v) [Field k]
    [Algebra W k] : HasSchlessingerH0 (maxIdealDefFunctor W k) :=
  ⟨⟨⟨⟨(0 : maximalIdeal (residue W k).obj.left)⟩, fun x : maximalIdeal _ ↦ Subtype.ext <|
    (DFunLike.congr_fun augmentation_residue x.1).symm.trans (augmentation_eq_zero_iff.mpr x.2)⟩⟩⟩

/-- `maxIdealDefFunctor W k` satisfies `(H1)`. -/
instance instHasSchlessingerH1MaxIdealDefFunctor (W : Type u) [CommRing W] (k : Type v) [Field k]
    [Algebra W k] : HasSchlessingerH1 (maxIdealDefFunctor W k) :=
  ⟨fun f g hg ↦ (bijective_pullback_maxIdealDefFunctor f g hg.surjective).2⟩

/-- `maxIdealDefFunctor W k` satisfies `(H2)`. -/
instance instHasSchlessingerH2MaxIdealDefFunctor (W : Type u) [CommRing W] (k : Type v) [Field k]
    [Algebra W k] : HasSchlessingerH2 (maxIdealDefFunctor W k) :=
  ⟨fun A' ↦ bijective_pullback_maxIdealDefFunctor (toResidue A') (toResidue (dualNumbers W k)) _⟩

/-- `maxIdealDefFunctor W k` satisfies `(H4)`. -/
instance instHasSchlessingerH4MaxIdealDefFunctor (W : Type u) [CommRing W] (k : Type v) [Field k]
    [Algebra W k] : HasSchlessingerH4 (maxIdealDefFunctor W k) :=
  ⟨fun f hf ↦ bijective_pullback_maxIdealDefFunctor f f hf.surjective⟩

/-- Canonical `k`-linear isomorphism `TangentSpace (maxIdealDefFunctor W k) ≃ₗ[k] k`. -/
noncomputable def maxIdealTangentLinearEquiv (W : Type u) [CommRing W] (k : Type v) [Field k]
    [Algebra W k] : TangentSpace (maxIdealDefFunctor W k) ≃ₗ[k] k :=
  LinearEquiv.ofBijective
    { toFun := fun v ↦ maximalIdealDualNumbersEquiv W k v.val
      map_add' := fun u v ↦ by
        let z := (TangentSpace.pullbackEquiv (maxIdealDefFunctor W k)).symm (u, v)
        have hspec := (TangentSpace.pullbackEquiv (maxIdealDefFunctor W k)).apply_symm_apply (u, v)
        have hu : (maxIdealDefFunctor W k).map (pullbackFst _ _ _) z = u.val := congrArg (fun p ↦
          p.1.val) hspec
        have hv : (maxIdealDefFunctor W k).map (pullbackSnd _ _ _) z = v.val := congrArg (fun p ↦
          p.2.val) hspec
        let zm : maximalIdeal _ := z; let um : maximalIdeal (dualNumbers W k).obj.left := u.val
        let vm : maximalIdeal (dualNumbers W k).obj.left := v.val
        have hu1 : (zm.1.1.1 : k[ε]) = (um.1 : k[ε]) := by
          have h := congrArg (fun m ↦ (Subtype.val (p := (· ∈ maximalIdeal (dualNumbers W
            k).obj.left)) m : k[ε])) hu
          rwa [maxIdealDefFunctor_map_coe, pullbackFst_hom_left_hom_apply] at h
        have hv1 : (zm.1.1.2 : k[ε]) = (vm.1 : k[ε]) := by
          have h := congrArg (fun m ↦ (Subtype.val (p := (· ∈ maximalIdeal (dualNumbers W
            k).obj.left)) m : k[ε])) hv
          rwa [maxIdealDefFunctor_map_coe, pullbackSnd_hom_left_hom_apply] at h
        change TrivSqZeroExt.snd (R := k) (M := k) (Subtype.val (p := (· ∈ maximalIdeal _)) (u +
          v).val : k[ε]) = TrivSqZeroExt.snd (um.1 : k[ε]) + TrivSqZeroExt.snd (vm.1 : k[ε])
        rw [TangentSpace.add_val_of_map (maxIdealDefFunctor W k) hu hv, maxIdealDefFunctor_map_coe]
        change TrivSqZeroExt.snd ((addDualNumbers W k).hom.left.hom zm.1 : k[ε]) = _
        rw [addDualNumbers_hom_left_hom_apply W k zm.1, hu1, hv1]; exact zero_add _
      map_smul' := fun c v ↦ by
        let vm : maximalIdeal (dualNumbers W k).obj.left := v.val
        have hsc := scaleDualNumbers_hom_left_hom_apply W c vm.1
        change TrivSqZeroExt.snd (R := k) (M := k) (Subtype.val (p := (· ∈ maximalIdeal _))
          ((maxIdealDefFunctor W k).map (scaleDualNumbers W c) v.val) : k[ε]) = c •
          TrivSqZeroExt.snd (vm.1 : k[ε])
        rw [maxIdealDefFunctor_map_coe]
        exact (congrArg (TrivSqZeroExt.snd (R := k) (M := k)) hsc).trans (TrivSqZeroExt.snd_map _
          _) }
    ⟨fun _ _ h ↦ TangentSpace.ext ((maximalIdealDualNumbersEquiv W k).injective h),
     fun c ↦ ⟨⟨(maximalIdealDualNumbersEquiv W k).symm c⟩,
       (maximalIdealDualNumbersEquiv W k).apply_symm_apply c⟩⟩

/-- `maxIdealDefFunctor W k` satisfies `(H3)`. -/
instance instHasSchlessingerH3MaxIdealDefFunctor (W : Type u) [CommRing W] (k : Type v) [Field k]
    [Algebra W k] : HasSchlessingerH3 (maxIdealDefFunctor W k) :=
  { finite_tangentSpace := Module.Finite.equiv (maxIdealTangentLinearEquiv W k).symm }

/-- `maxIdealDefFunctor W k` is unobstructed. -/
instance instIsUnobstructedFunctorMaxIdealDefFunctor (W : Type u) [CommRing W] (k : Type v) [Field
    k] [Algebra W k] : IsUnobstructedFunctor (maxIdealDefFunctor W k) where
  surjective_map_of_isSmallExtension {A' A} p hp y := by
    let ym : maximalIdeal A.obj.left := y; obtain ⟨a', ha'⟩ := hp.surjective ym.1
    refine ⟨(⟨a', ?_⟩ : maximalIdeal A'.obj.left), Subtype.ext ha'⟩
    rw [← augmentation_eq_zero_iff, ← augmentation_hom_apply p, ha']
    exact augmentation_eq_zero_iff.mpr ym.2

private theorem exists_one_add_inv_mem_maximalIdeal {W : Type u} [CommRing W] {k : Type v} [Field
    k] [Algebra W k] {A : ArtinLocalAlg W k} {m : A.obj.left} (hm : m ∈ maximalIdeal A.obj.left) :
    ∃ n ∈ maximalIdeal A.obj.left, (1 + n) * (1 + m) = 1 := by
  have hu : IsUnit (1 + m : A.obj.left) := by
    rw [isUnit_iff_augmentation_ne_zero, map_add, map_one, augmentation_eq_zero_iff.mpr hm,
      add_zero]
    exact one_ne_zero
  obtain ⟨u, hu_eq⟩ := hu
  have h1 : A.augmentation (↑u * ↑u⁻¹ : A.obj.left) = 1 := by rw [Units.mul_inv, map_one]
  rw [map_mul, hu_eq, map_add, map_one, augmentation_eq_zero_iff.mpr hm, add_zero, one_mul] at h1
  exact ⟨↑u⁻¹ - 1, by rw [← augmentation_eq_zero_iff, map_sub, h1, map_one, sub_self],
    by rw [add_sub_cancel, ← hu_eq, Units.inv_mul]⟩

/-- Equivalence relation `x ~ (1 + m) * x` (`m ∈ 𝔪_A`) on `maximalIdeal A.obj.left`. -/
def unitOrbitSetoid {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k] (A :
    ArtinLocalAlg W k) : Setoid (maximalIdeal A.obj.left) where
  r x y := ∃ m ∈ maximalIdeal A.obj.left, y.1 = (1 + m) * x.1
  iseqv :=
    { refl := fun _ ↦ ⟨0, Submodule.zero_mem _, by simp⟩
      symm := fun {_ _} ⟨m, hm, hy⟩ ↦ by
        obtain ⟨n, hn, hmul⟩ := exists_one_add_inv_mem_maximalIdeal hm
        exact ⟨n, hn, by rw [hy, ← mul_assoc, hmul, one_mul]⟩
      trans := fun {_ _ _} ⟨m₁, hm₁, h₁⟩ ⟨m₂, hm₂, h₂⟩ ↦
        ⟨m₁ + m₂ + m₂ * m₁, Submodule.add_mem _ (Submodule.add_mem _ hm₁ hm₂)
          (Ideal.mul_mem_left _ m₂ hm₁), by rw [h₂, h₁]; ring⟩ }

/-- Characterization of the `(1 + 𝔪_A)`-orbit equivalence relation on `maximalIdeal A.obj.left`. -/
@[grind =] theorem unitOrbitSetoid_rel_iff {W : Type u} [CommRing W] {k : Type v} [Field k]
    [Algebra W k] {A : ArtinLocalAlg W k} (x y : maximalIdeal A.obj.left) : (unitOrbitSetoid A).r x
    y ↔ ∃ m ∈ maximalIdeal A.obj.left, y.1 = (1 + m) * x.1 := Iff.rfl

/-- Quotient deformation functor `A ↦ 𝔪_A / (1 + 𝔪_A)` on `ArtinLocalAlg k k`. -/
def unitOrbitDefFunctor (k : Type u) [Field k] : ArtinLocalAlg k k ⥤ Type u where
  obj A := Quotient (unitOrbitSetoid A)
  map φ := TypeCat.ofHom <| Quotient.map
    (fun x ↦ ⟨φ.hom.left.hom x.1, augmentation_eq_zero_iff.mp
      ((augmentation_hom_apply φ x.1).trans (augmentation_eq_zero_iff.mpr x.2))⟩)
    (fun x y ⟨m, hm, hy⟩ ↦ ⟨φ.hom.left.hom m, augmentation_eq_zero_iff.mp
      ((augmentation_hom_apply φ m).trans (augmentation_eq_zero_iff.mpr hm)), by
        change φ.hom.left.hom y.1 = (1 + φ.hom.left.hom m) * φ.hom.left.hom x.1
        rw [hy, map_mul, map_add, map_one]⟩)
  map_id _ := ConcreteCategory.hom_ext _ _ <| Quot.ind fun _ ↦ rfl
  map_comp _ _ := ConcreteCategory.hom_ext _ _ <| Quot.ind fun _ ↦ rfl

/-- Definitional object action of `unitOrbitDefFunctor k` on `A : ArtinLocalAlg k k`. -/
theorem unitOrbitDefFunctor_def (k : Type u) [Field k] (A : ArtinLocalAlg k k) :
    (unitOrbitDefFunctor k).obj A = Quotient (unitOrbitSetoid A) := rfl

/-- Action of `(unitOrbitDefFunctor k).map φ` on a quotient class `Quotient.mk`. -/
@[simp, grind =] theorem unitOrbitDefFunctor_map_mk {k : Type u} [Field k] {A B : ArtinLocalAlg k
    k} (φ : A ⟶ B) (x : maximalIdeal A.obj.left) : (unitOrbitDefFunctor k).map φ (Quotient.mk
    (unitOrbitSetoid A) x) = Quotient.mk (unitOrbitSetoid B) ⟨φ.hom.left.hom x.1,
    augmentation_eq_zero_iff.mp ((augmentation_hom_apply φ x.1).trans (augmentation_eq_zero_iff.mpr
    x.2))⟩ := rfl

/-- Quotient projection natural transformation `maxIdealDefFunctor k k ⟶ unitOrbitDefFunctor k`. -/
def toUnitOrbitNatTrans (k : Type u) [Field k] : maxIdealDefFunctor k k ⟶ unitOrbitDefFunctor k
    where
  app A := TypeCat.ofHom (Quotient.mk (unitOrbitSetoid A))
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- Definitional component formula for `toUnitOrbitNatTrans k`. -/
theorem toUnitOrbitNatTrans_def (k : Type u) [Field k] (A : ArtinLocalAlg k k) (x :
    (maxIdealDefFunctor k k).obj A) : (toUnitOrbitNatTrans k).app A x = Quotient.mk
    (unitOrbitSetoid A) x := rfl

/-- Evaluating `(toUnitOrbitNatTrans k).app A` on `x` yields `Quotient.mk (unitOrbitSetoid A) x`. -/
@[simp, grind =] theorem toUnitOrbitNatTrans_app_apply {k : Type u} [Field k] {A : ArtinLocalAlg k
    k} (x : (maxIdealDefFunctor k k).obj A) : (toUnitOrbitNatTrans k).app A x = Quotient.mk
    (unitOrbitSetoid A) x := rfl

/-- `unitOrbitDefFunctor k` satisfies `(H0)`. -/
instance instHasSchlessingerH0UnitOrbitDefFunctor (k : Type u) [Field k] :
    HasSchlessingerH0 (unitOrbitDefFunctor k) :=
  ⟨⟨⟨⟨Quotient.mk (unitOrbitSetoid (residue k k)) 0⟩,
    Quot.ind fun x : maximalIdeal (residue k k).obj.left ↦
      congrArg (Quotient.mk (unitOrbitSetoid (residue k k))) <| Subtype.ext <|
        (DFunLike.congr_fun augmentation_residue x.1).symm.trans
          (augmentation_eq_zero_iff.mpr x.2)⟩⟩⟩

private theorem surjective_pullback_unitOrbitDefFunctor {k : Type u} [Field k] {A' A'' A :
    ArtinLocalAlg k k} (f : A' ⟶ A) (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom) :
    Function.Surjective (schlessingerPullbackMap (unitOrbitDefFunctor k) f g hg) := by
  rintro ⟨⟨q₁, q₂⟩, hq⟩
  obtain ⟨x₁, rfl⟩ := Quotient.mk_surjective q₁; obtain ⟨x₂, rfl⟩ := Quotient.mk_surjective q₂
  obtain ⟨m, hm, hm_eq⟩ := Quotient.exact (s := unitOrbitSetoid A) hq
  have hm_eq' : g.hom.left.hom x₂.1 = (1 + m) * f.hom.left.hom x₁.1 := hm_eq
  obtain ⟨a'', ha''⟩ := hg m
  have ha''_max : a'' ∈ maximalIdeal A''.obj.left := by
    rw [← augmentation_eq_zero_iff, ← augmentation_hom_apply g, ha'']
    exact augmentation_eq_zero_iff.mpr hm
  obtain ⟨n'', hn'', hmul⟩ := exists_one_add_inv_mem_maximalIdeal ha''_max
  let y₂ : maximalIdeal A''.obj.left := ⟨(1 + n'') * x₂.1, Ideal.mul_mem_left _ _ x₂.2⟩
  have hy₂_g : f.hom.left.hom x₁.1 = g.hom.left.hom y₂.1 := by
    have hgmul := congrArg g.hom.left.hom hmul
    rw [map_mul, map_one, map_add g.hom.left.hom 1 a'', map_one, ha''] at hgmul
    change f.hom.left.hom x₁.1 = g.hom.left.hom ((1 + n'') * x₂.1)
    rw [map_mul, hm_eq', ← mul_assoc, hgmul, one_mul]
  let zP : (ArtinLocalAlg.pullback f g hg).obj.left := ⟨(x₁.1, y₂.1), hy₂_g⟩
  have hzP_max : zP ∈ maximalIdeal _ := augmentation_eq_zero_iff.mp <| ((DFunLike.congr_fun
    (augmentation_pullback f g hg) zP).trans (pullbackAugmentation_apply f g zP)).trans
    (augmentation_eq_zero_iff.mpr x₁.2)
  refine ⟨Quotient.mk (unitOrbitSetoid _) ⟨zP, hzP_max⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change (unitOrbitDefFunctor k).map (pullbackFst f g hg) _ = _; rw [unitOrbitDefFunctor_map_mk]
    exact congrArg (Quotient.mk _) (Subtype.ext (pullbackFst_hom_left_hom_apply f g hg zP))
  · change (unitOrbitDefFunctor k).map (pullbackSnd f g hg) _ = _; rw [unitOrbitDefFunctor_map_mk]
    obtain ⟨k'', hk'', hk_eq⟩ := (unitOrbitSetoid A'').symm ⟨n'', hn'', (rfl : y₂.1 = _)⟩
    exact Quotient.sound ⟨k'', hk'', hk_eq.trans (congrArg ((1 + k'') * ·)
      (pullbackSnd_hom_left_hom_apply f g hg zP).symm)⟩

/-- `unitOrbitDefFunctor k` satisfies `(H1)`. -/
instance instHasSchlessingerH1UnitOrbitDefFunctor (k : Type u) [Field k] :
    HasSchlessingerH1 (unitOrbitDefFunctor k) :=
  ⟨fun f g hg ↦ surjective_pullback_unitOrbitDefFunctor f g hg.surjective⟩

private theorem bijective_toUnitOrbitNatTrans_dualNumbers (k : Type u) [Field k] :
    Function.Bijective ((toUnitOrbitNatTrans k).app (dualNumbers k k)) := by
  refine ⟨fun x y h ↦ Subtype.ext ?_, Quotient.mk_surjective⟩
  let xm : maximalIdeal _ := x; let ym : maximalIdeal _ := y
  obtain ⟨m, hm, hy⟩ := Quotient.exact (s := unitOrbitSetoid (dualNumbers k k)) h
  have hmul0 : (m : k[ε]) * (xm.1 : k[ε]) = 0 := by
    have hm_aug : TrivSqZeroExt.fst (R := k) (M := k) (m : k[ε]) = 0 := (DFunLike.congr_fun
      augmentation_dualNumbers m).symm.trans (augmentation_eq_zero_iff.mpr hm)
    have hx_aug : TrivSqZeroExt.fst (R := k) (M := k) (xm.1 : k[ε]) = 0 := (DFunLike.congr_fun
      augmentation_dualNumbers xm.1).symm.trans (augmentation_eq_zero_iff.mpr xm.2)
    exact TrivSqZeroExt.ext
      (by change TrivSqZeroExt.fst (m : k[ε]) * _ = 0; rw [hm_aug, zero_mul])
      (by change TrivSqZeroExt.fst (m : k[ε]) * _ + _ * TrivSqZeroExt.fst (xm.1 : k[ε]) = 0
          rw [hm_aug, hx_aug, zero_mul, mul_zero, add_zero])
  have hy' : (ym.1 : k[ε]) = (1 + (m : k[ε])) * (xm.1 : k[ε]) := hy
  rw [add_mul, one_mul, hmul0, add_zero] at hy'; exact hy'.symm

/-- `unitOrbitDefFunctor k` satisfies `(H2)`. -/
instance instHasSchlessingerH2UnitOrbitDefFunctor (k : Type u) [Field k] : HasSchlessingerH2
    (unitOrbitDefFunctor k) where
  bijective_pullback_dualNumbers A' := by
    refine ⟨fun q₁ q₂ hq ↦ ?_, surjective_pullback_unitOrbitDefFunctor (toResidue A') (toResidue
      (dualNumbers k k)) (toResidue_surjective (dualNumbers k k))⟩
    obtain ⟨z₁, rfl⟩ := Quotient.mk_surjective q₁; obtain ⟨z₂, rfl⟩ := Quotient.mk_surjective q₂
    obtain ⟨m', hm', hm'_eq⟩ := Quotient.exact (s := unitOrbitSetoid A') (congrArg (·.1.1) hq)
    have hm'_val : z₂.1.1.1 = (1 + m') * z₁.1.1.1 :=
      ((pullbackFst_hom_left_hom_apply _ _ _ z₂.1).symm.trans hm'_eq).trans
        (congrArg ((1 + m') * ·) (pullbackFst_hom_left_hom_apply _ _ _ z₁.1))
    have hd_eq : z₂.1.1.2 = z₁.1.1.2 :=
      (pullbackSnd_hom_left_hom_apply _ _ _ z₂.1).symm.trans <|
        (congrArg Subtype.val ((bijective_toUnitOrbitNatTrans_dualNumbers k).1
          (congrArg (·.1.2) hq))).symm.trans (pullbackSnd_hom_left_hom_apply _ _ _ z₁.1)
    let d0 : (dualNumbers k k).obj.left := 0
    have hmP_cond : (toResidue A').hom.left.hom m' = (toResidue (dualNumbers k k)).hom.left.hom d0
      := by
      rw [toResidue_hom_left_hom, toResidue_hom_left_hom]
      exact (augmentation_eq_zero_iff.mpr hm').trans (map_zero (dualNumbers k k).augmentation).symm
    let mP : (ArtinLocalAlg.pullback (toResidue A') (toResidue (dualNumbers k k))
      (toResidue_surjective (dualNumbers k k))).obj.left := ⟨(m', d0), hmP_cond⟩
    have hmP_max : mP ∈ maximalIdeal _ := augmentation_eq_zero_iff.mp <| ((DFunLike.congr_fun
      (augmentation_pullback _ _ _) mP).trans (pullbackAugmentation_apply _ _ mP)).trans
      (augmentation_eq_zero_iff.mpr hm')
    refine Quotient.sound ⟨mP, hmP_max, Subtype.ext (Prod.ext hm'_val ?_)⟩
    change z₂.1.1.2 = (1 + d0) * z₁.1.1.2
    have hd0 : d0 = 0 := rfl; rw [hd0, add_zero, one_mul, hd_eq]

/-- The quotient projection `toUnitOrbitNatTrans k` is formally smooth on small extensions. -/
instance instIsFormallySmoothNatTransToUnitOrbitNatTrans (k : Type u) [Field k] :
    IsSmallExtSmoothNatTrans (toUnitOrbitNatTrans k) where
  surjective_relPullbackMap_of_isSmallExtension {A' A} p hp := by
    rintro ⟨⟨x, q'⟩, hxq⟩
    let xm : maximalIdeal A.obj.left := x; obtain ⟨y', rfl⟩ := Quotient.mk_surjective q'
    obtain ⟨m, hm, hm_eq⟩ := Quotient.exact (s := unitOrbitSetoid A) hxq
    have hm_eq' : xm.1 = (1 + m) * p.hom.left.hom y'.1 := hm_eq
    obtain ⟨a', ha'⟩ := hp.surjective m
    have ha'_max : a' ∈ maximalIdeal A'.obj.left := by
      rw [← augmentation_eq_zero_iff, ← augmentation_hom_apply p, ha']
      exact augmentation_eq_zero_iff.mpr hm
    refine ⟨(⟨(1 + a') * y'.1, Ideal.mul_mem_left _ _ y'.2⟩ : maximalIdeal A'.obj.left),
      Subtype.ext (Prod.ext (Subtype.ext ?_) (Quotient.sound ((unitOrbitSetoid A').symm ⟨a',
      ha'_max, rfl⟩)))⟩
    change p.hom.left.hom ((1 + a') * y'.1) = xm.1; rw [map_mul, map_add, map_one, ha', hm_eq']

/-- The quotient projection `toUnitOrbitNatTrans k` is a hull morphism. -/
instance instIsHullMorphismToUnitOrbitNatTrans (k : Type u) [Field k] :
    IsHullMorphism (toUnitOrbitNatTrans k) :=
  { bijective_mapLinear := ⟨fun _ _ h ↦ TangentSpace.ext <|
      (bijective_toUnitOrbitNatTrans_dualNumbers k).1 (congrArg TangentSpace.val h),
      fun y ↦ let ⟨x, hx⟩ := (bijective_toUnitOrbitNatTrans_dualNumbers k).2 y.val
        ⟨⟨x⟩, TangentSpace.ext hx⟩⟩ }

/-- `unitOrbitDefFunctor k` satisfies `(H3)`. -/
instance instHasSchlessingerH3UnitOrbitDefFunctor (k : Type u) [Field k] :
    HasSchlessingerH3 (unitOrbitDefFunctor k) :=
  have : Module.Finite k (TangentSpace (maxIdealDefFunctor k k)) :=
    HasSchlessingerH3.finite_tangentSpace
  { finite_tangentSpace := Module.Finite.equiv <| LinearEquiv.ofBijective
      (TangentSpace.mapLinear (toUnitOrbitNatTrans k)) IsHullMorphism.bijective_mapLinear }

/-- Sharpness witness: `toUnitOrbitNatTrans k` is not a natural isomorphism over `cubeAlg k k`. -/
theorem not_isIso_toUnitOrbitNatTrans (k : Type u) [Field k] :
    ¬ IsIso (toUnitOrbitNatTrans k) := fun hIso ↦ by
  have hbij := (isIso_iff_bijective ((toUnitOrbitNatTrans k).app (cubeAlg k k))).mp
    ((NatTrans.isIso_iff_isIso_app _).mp hIso (cubeAlg k k))
  let r : (cubeAlg k k).obj.left := AdjoinRoot.root ((Polynomial.X : k[X]) ^ 3)
  have hr : r ∈ maximalIdeal _ := augmentation_eq_zero_iff.mp (augmentation_cubeAlg_root k k)
  have heq : r = (1 + r) * r := congrArg (fun u : maximalIdeal _ ↦ u.1)
    (hbij.1 (Quotient.sound (a := ⟨r, hr⟩) (b := ⟨(1 + r) * r, Ideal.mul_mem_left _ _ hr⟩)
      ⟨r, hr, rfl⟩))
  have hsq0 : r * r = 0 := by linear_combination -heq
  exact cubeAlg_root_mul_self_ne_zero k hsq0

/-- Sharpness witness: `unitOrbitDefFunctor k` satisfies `(H0)`–`(H3)` but fails `(H4)`. -/
theorem not_hasSchlessingerH4_unitOrbitDefFunctor (k : Type u) [Field k] :
    ¬ HasSchlessingerH4 (unitOrbitDefFunctor k) := fun h4 ↦
  let _ := h4; not_isIso_toUnitOrbitNatTrans k (isIso_of_isHullMorphism (toUnitOrbitNatTrans k))

/-- Smooth non-hull witness: there exists a functor `G` satisfying `(H0)` and `(H2)` and a
small-extension smooth natural transformation `τ : maxIdealDefFunctor W k ⟶ G` that is not a hull
morphism, since `TangentSpace (maxIdealDefFunctor W k) ≃ₗ[k] k` is nontrivial. -/
theorem not_isHullMorphism_toTerminal_maxIdealDefFunctor (W : Type u) [CommRing W] (k : Type v)
    [Field k] [Algebra W k] :
    ∃ (G : ArtinLocalAlg W k ⥤ Type v) (_ : HasSchlessingerH0 G) (_ : HasSchlessingerH2 G)
      (τ : maxIdealDefFunctor W k ⟶ G), IsSmallExtSmoothNatTrans τ ∧ ¬ IsHullMorphism τ := by
  let G : ArtinLocalAlg W k ⥤ Type v := (Functor.const _).obj PUnit
  let h0 : HasSchlessingerH0 G := ⟨⟨⟨⟨PUnit.unit⟩, fun _ ↦ rfl⟩⟩⟩
  let h2 : HasSchlessingerH2 G :=
    ⟨fun _ ↦ ⟨fun _ _ _ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ ⟨PUnit.unit, Subtype.ext rfl⟩⟩⟩
  let τ : maxIdealDefFunctor W k ⟶ G := { app := fun _ ↦ TypeCat.ofHom fun _ ↦ PUnit.unit }
  refine ⟨G, h0, h2, τ, ⟨fun p hp ⟨⟨x, _⟩, _⟩ ↦ ?_⟩, fun hhull ↦ ?_⟩
  · obtain ⟨x', hx'⟩ := IsUnobstructedFunctor.surjective_map_of_isSmallExtension p hp x
    exact ⟨x', Subtype.ext (Prod.ext hx' rfl)⟩
  · have h01 : (maxIdealTangentLinearEquiv W k).symm (0 : k) =
        (maxIdealTangentLinearEquiv W k).symm (1 : k) :=
      hhull.bijective_mapLinear.1 (TangentSpace.ext rfl)
    exact zero_ne_one ((maxIdealTangentLinearEquiv W k).symm.injective h01)

end Witnesses
end TauCeti.Deformation
