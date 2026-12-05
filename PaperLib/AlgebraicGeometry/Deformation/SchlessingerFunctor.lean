module

public import PaperLib.AlgebraicGeometry.Deformation.ArtinianThickening
public import PaperLib.NumberTheory.GaloisDeformation.Schlessinger

/-!
# Schlessinger Conditions, Tangent Vector Spaces, and Point-Deformation Functors

This module develops Schlessinger's axiomatic deformation framework on
`TauCeti.Deformation.ArtinLocalAlg W k`, establishes the intrinsic `k`-vector space structure on
first-order deformations over the dual numbers, constructs the coordinate-axes union counterexample
to `(H2)`, and proves nilpotent open-immersion lifting and global Rim–Schlessinger pullback
bijectivity for scheme-theoretic point-deformation functors.

## Main declarations

- `TauCeti.Deformation.ArtinLocalAlg.maximalIdealDualNumbersEquiv`.
- `TauCeti.Deformation.schlessingerPullbackMap`, `bijective_schlessingerPullbackMap_of_iso`,
  `HasSchlessingerH0`–`HasSchlessingerH4`, `TangentSpace.equiv`, `TangentSpace.instAddCommGroup`,
  `TangentSpace.instModule`, `axesUnionFunctor`, `not_hasSchlessingerH2_axesUnionFunctor`.
- `AlgebraicGeometry.existsUnique_lift_of_isOpenImmersion_of_isThickening`,
  `not_exists_lift_id_spec_localization_away_two`, `Scheme.PointDeformation`,
  `Scheme.pointDeformationFunctor`, `Scheme.openImmersionPointDeformationEquiv`,
  `Scheme.openImmersionPointDeformationNatIso`,
  `Scheme.bijective_schlessingerPullbackMap_pointDeformationFunctor`,
  `Scheme.hasSchlessingerH1_pointDeformationFunctor`,
  `Scheme.hasSchlessingerH2_pointDeformationFunctor`,
  `Scheme.hasSchlessingerH4_pointDeformationFunctor`, `Scheme.affineLinePointDeformationEquiv`,
  `Scheme.hasSchlessingerH3_pointDeformationFunctor_affineLine`.
-/

@[expose] public section

open CategoryTheory Limits IsLocalRing AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Polynomial DualNumber

universe u v w

namespace TauCeti.Deformation.ArtinLocalAlg

section DualNumbersBase
variable (W : Type u) [CommRing W] (k : Type v) [Field k] [Algebra W k]

private theorem aug_dual_apply (x : (dualNumbers W k).obj.left) : (dualNumbers W k).augmentation x =
    TrivSqZeroExt.fst (R := k) (M := k) x :=
  DFunLike.congr_fun augmentation_dualNumbers x

/-- Every `TrivSqZeroExt.inr c` lies in the maximal ideal of `dualNumbers W k`. -/
theorem inr_mem_maximalIdeal_dualNumbers (c : k) : (TrivSqZeroExt.inr c : (dualNumbers W
    k).obj.left) ∈ maximalIdeal (dualNumbers W k).obj.left :=
  augmentation_eq_zero_iff.mp ((DFunLike.congr_fun augmentation_dualNumbers _).trans
    (TrivSqZeroExt.fst_inr k c))

/-- Canonical additive isomorphism identifying the maximal ideal of `dualNumbers W k` with `k`. -/
def maximalIdealDualNumbersEquiv : maximalIdeal (dualNumbers W k).obj.left ≃+ k where
  toFun x := TrivSqZeroExt.snd (R := k) (M := k) x.1
  map_add' _ _ := rfl
  invFun c := ⟨TrivSqZeroExt.inr c, inr_mem_maximalIdeal_dualNumbers W k c⟩
  left_inv x := Subtype.ext <| by
    let y : k[ε] := x.1; have hy := (aug_dual_apply W k x.1).symm.trans
      (augmentation_eq_zero_iff.mpr x.2); change (TrivSqZeroExt.inr y.snd : k[ε]) = y
    calc (TrivSqZeroExt.inr y.snd : k[ε]) = TrivSqZeroExt.inl 0 + TrivSqZeroExt.inr y.snd := by simp
      _ = TrivSqZeroExt.inl y.fst + TrivSqZeroExt.inr y.snd := by rw [hy]
      _ = y := TrivSqZeroExt.inl_fst_add_inr_snd_eq y
  right_inv c := TrivSqZeroExt.snd_inr k c

/-- Explicit formula for `maximalIdealDualNumbersEquiv`. -/
theorem maximalIdealDualNumbersEquiv_def : ⇑(maximalIdealDualNumbersEquiv W k) = fun x ↦
    TrivSqZeroExt.snd (R := k) (M := k) x.1 := rfl

/-- Evaluation of `maximalIdealDualNumbersEquiv W k` extracts the `TrivSqZeroExt.snd` part. -/
@[simp, grind =] theorem maximalIdealDualNumbersEquiv_apply
    (x : maximalIdeal (dualNumbers W k).obj.left) :
    maximalIdealDualNumbersEquiv W k x = TrivSqZeroExt.snd (R := k) (M := k) x.1 := rfl

/-- Underlying element of `(maximalIdealDualNumbersEquiv W k).symm c`. -/
@[simp, grind =] theorem maximalIdealDualNumbersEquiv_symm_coe (c : k) :
    ((maximalIdealDualNumbersEquiv W k).symm c : (dualNumbers W k).obj.left) =
      TrivSqZeroExt.inr c := rfl

end DualNumbersBase

end TauCeti.Deformation.ArtinLocalAlg

namespace TauCeti.Deformation

open ArtinLocalAlg

section SchlessingerMap
variable {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]
variable (F : ArtinLocalAlg W k ⥤ Type w) {A' A'' A : ArtinLocalAlg W k} (f : A' ⟶ A) (g : A'' ⟶ A)
  (hg : Function.Surjective g.hom.left.hom)

/-- Canonical comparison map `F(A' ×_A A'') → F(A') ×_{F(A)} F(A'')` along a surjection `g`. -/
def schlessingerPullbackMap : F.obj (ArtinLocalAlg.pullback f g hg) →
    {x : F.obj A' × F.obj A'' // F.map f x.1 = F.map g x.2} :=
  fun z ↦ ⟨(F.map (pullbackFst f g hg) z, F.map (pullbackSnd f g hg) z), by
    rw [← Functor.map_comp_apply, pullback_condition, Functor.map_comp_apply]⟩

/-- Explicit formula for `schlessingerPullbackMap`. -/
theorem schlessingerPullbackMap_def (z : F.obj (ArtinLocalAlg.pullback f g hg)) :
    schlessingerPullbackMap F f g hg z = ⟨(F.map (pullbackFst f g hg) z,
      F.map (pullbackSnd f g hg) z), by
        rw [← Functor.map_comp_apply, pullback_condition, Functor.map_comp_apply]⟩ := rfl

/-- First component of `schlessingerPullbackMap F f g hg z`. -/
@[simp, grind =] theorem schlessingerPullbackMap_apply_fst (z : F.obj (ArtinLocalAlg.pullback f g
    hg)) : (schlessingerPullbackMap F f g hg z).1.1 = F.map (pullbackFst f g hg) z := rfl

/-- Second component of `schlessingerPullbackMap F f g hg z`. -/
@[simp, grind =] theorem schlessingerPullbackMap_apply_snd (z : F.obj (ArtinLocalAlg.pullback f g
    hg)) : (schlessingerPullbackMap F f g hg z).1.2 = F.map (pullbackSnd f g hg) z := rfl

end SchlessingerMap

section SchlessingerConditions
variable {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]

/-- Natural isomorphisms of functors preserve bijectivity of `schlessingerPullbackMap`. -/
theorem bijective_schlessingerPullbackMap_of_iso {F G : ArtinLocalAlg W k ⥤ Type w} (e : F ≅ G)
    {A' A'' A : ArtinLocalAlg W k} (f : A' ⟶ A) (g : A'' ⟶ A) (hg : Function.Surjective
    g.hom.left.hom) (hF : Function.Bijective (schlessingerPullbackMap F f g hg)) :
    Function.Bijective (schlessingerPullbackMap G f g hg) := by
  let eP := (e.app (ArtinLocalAlg.pullback f g hg)).toEquiv
  let eFib : {x : F.obj A' × F.obj A'' // F.map f x.1 = F.map g x.2} ≃
      {y : G.obj A' × G.obj A'' // G.map f y.1 = G.map g y.2} :=
    ⟨fun x ↦ ⟨(e.hom.app A' x.1.1, e.hom.app A'' x.1.2), by
        rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, x.2]⟩,
      fun y ↦ ⟨(e.inv.app A' y.1.1, e.inv.app A'' y.1.2), by
        rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, y.2]⟩,
      fun x ↦ Subtype.ext (Prod.ext (Iso.hom_inv_id_app_apply e A' x.1.1)
        (Iso.hom_inv_id_app_apply e A'' x.1.2)),
      fun y ↦ Subtype.ext (Prod.ext (Iso.inv_hom_id_app_apply e A' y.1.1)
        (Iso.inv_hom_id_app_apply e A'' y.1.2))⟩
  have hcomm : schlessingerPullbackMap G f g hg =
      eFib ∘ schlessingerPullbackMap F f g hg ∘ eP.symm := by
    funext z; refine Subtype.ext (Prod.ext ?_ ?_)
    · exact ((NatTrans.naturality_apply e.hom (pullbackFst f g hg) (eP.symm z)).trans (congrArg
        (G.map _) (eP.apply_symm_apply z))).symm
    · exact ((NatTrans.naturality_apply e.hom (pullbackSnd f g hg) (eP.symm z)).trans (congrArg
        (G.map _) (eP.apply_symm_apply z))).symm
  rw [hcomm]; exact eFib.bijective.comp (hF.comp eP.symm.bijective)

/-- Schlessinger's connectedness condition `(H0)`: `F(residue W k)` is a singleton. -/
class HasSchlessingerH0 (F : ArtinLocalAlg W k ⥤ Type w) : Prop where
  /-- The value of `F` at the residue field `residue W k` has a unique inhabitant. -/
  nonempty_unique_residue : Nonempty (Unique (F.obj (residue W k)))

/-- Characterization of `HasSchlessingerH0 F` as uniqueness of `F.obj (residue W k)`. -/
@[simp, grind =] theorem hasSchlessingerH0_iff (F : ArtinLocalAlg W k ⥤ Type w) : HasSchlessingerH0
    F ↔ Nonempty (Unique (F.obj (residue W k))) :=
  ⟨fun h ↦ h.nonempty_unique_residue, fun h ↦ ⟨h⟩⟩

/-- Schlessinger's condition `(H1)`: pullback surjectivity along every small extension `g`. -/
class HasSchlessingerH1 (F : ArtinLocalAlg W k ⥤ Type w) : Prop where
  /-- Surjectivity of the pullback comparison map along every small extension `g`. -/
  surjective_pullback_of_isSmallExtension : ∀ {A' A'' A : ArtinLocalAlg W k} (f : A' ⟶ A) (g : A'' ⟶
    A) (hg : IsSmallExtension g), Function.Surjective (schlessingerPullbackMap F f g hg.surjective)

/-- Characterization of `HasSchlessingerH1 F` by pullback surjectivity along small extensions. -/
@[grind =] theorem hasSchlessingerH1_iff (F : ArtinLocalAlg W k ⥤ Type w) : HasSchlessingerH1
    F ↔ ∀ {A' A'' A : ArtinLocalAlg W k} (f : A' ⟶ A) (g : A'' ⟶ A) (hg : IsSmallExtension g),
        Function.Surjective (schlessingerPullbackMap F f g hg.surjective) :=
  ⟨fun h ↦ h.surjective_pullback_of_isSmallExtension, fun h ↦ ⟨h⟩⟩

/-- Schlessinger's condition `(H2)`: pullback bijectivity when `A = k` and `A'' = k[ε]`. -/
class HasSchlessingerH2 (F : ArtinLocalAlg W k ⥤ Type w) : Prop where
  /-- Bijectivity of `F(A' ×_k k[ε]) → F(A') ×_{F(k)} F(k[ε])` for every `A'`. -/
  bijective_pullback_dualNumbers : ∀ A' : ArtinLocalAlg W k, Function.Bijective
    (schlessingerPullbackMap F (toResidue A') (toResidue (dualNumbers W k)) (toResidue_surjective
      (dualNumbers W k)))

/-- Characterization of `HasSchlessingerH2 F` by pullback bijectivity against dual numbers. -/
@[grind =] theorem hasSchlessingerH2_iff (F : ArtinLocalAlg W k ⥤ Type w) : HasSchlessingerH2
    F ↔ ∀ A' : ArtinLocalAlg W k, Function.Bijective (schlessingerPullbackMap F (toResidue A')
      (toResidue (dualNumbers W k)) (toResidue_surjective (dualNumbers W k))) :=
  ⟨fun h ↦ h.bijective_pullback_dualNumbers, fun h ↦ ⟨h⟩⟩

/-- Schlessinger's condition `(H4)`: self-pullback bijectivity along every small extension `f`. -/
class HasSchlessingerH4 (F : ArtinLocalAlg W k ⥤ Type w) : Prop where
  /-- Bijectivity of the self-pullback map along every small extension `f : A' ⟶ A`. -/
  bijective_pullback_self_of_isSmallExtension : ∀ {A' A : ArtinLocalAlg W k} (f : A' ⟶ A) (hf :
    IsSmallExtension f), Function.Bijective (schlessingerPullbackMap F f f hf.surjective)

/-- Characterization of `HasSchlessingerH4 F` by self-pullback bijectivity along small
extensions. -/
@[grind =] theorem hasSchlessingerH4_iff (F : ArtinLocalAlg W k ⥤ Type w) : HasSchlessingerH4
    F ↔ ∀ {A' A : ArtinLocalAlg W k} (f : A' ⟶ A) (hf : IsSmallExtension f), Function.Bijective
      (schlessingerPullbackMap F f f hf.surjective) :=
  ⟨fun h ↦ h.bijective_pullback_self_of_isSmallExtension, fun h ↦ ⟨h⟩⟩

namespace TangentSpace

/-- Canonical bijection between `TangentSpace F` and `F.obj (dualNumbers W k)`. -/
def equiv (F : ArtinLocalAlg W k ⥤ Type w) :
    TangentSpace F ≃ F.obj (dualNumbers W k) :=
  ⟨TangentSpace.val, TangentSpace.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Explicit formula for `TangentSpace.equiv`. -/
theorem equiv_def (F : ArtinLocalAlg W k ⥤ Type w) : TangentSpace.equiv F =
    ⟨TangentSpace.val, TangentSpace.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Evaluation of `TangentSpace.equiv F` returns the underlying value `x.val`. -/
@[simp, grind =] theorem equiv_apply (F : ArtinLocalAlg W k ⥤ Type w) (x : TangentSpace
    F) : TangentSpace.equiv F x = x.val := rfl

/-- Underlying value of `(TangentSpace.equiv F).symm v`. -/
@[simp, grind =] theorem equiv_symm_apply_val (F : ArtinLocalAlg W k ⥤ Type w) (v :
    F.obj (dualNumbers W k)) : ((TangentSpace.equiv F).symm v).val = v := rfl

/-- Zero element of `TangentSpace F` induced by `fromResidueDualNumbers W k` under `(H0)`. -/
noncomputable instance instZero (F : ArtinLocalAlg W k ⥤ Type w)
    [HasSchlessingerH0 F] : Zero (TangentSpace F) where
  zero := ⟨F.map (fromResidueDualNumbers W k)
    (HasSchlessingerH0.nonempty_unique_residue (F := F)).some.default⟩

end TangentSpace

private theorem zero_val_eq (F : ArtinLocalAlg W k ⥤ Type w) [HasSchlessingerH0 F] (u : F.obj
    (residue W k)) : (0 : TangentSpace F).val = F.map (fromResidueDualNumbers W k) u :=
  congrArg (F.map _) ((HasSchlessingerH0.nonempty_unique_residue (F := F)).some.uniq u).symm

section TangentModule

variable (W k) in
private abbrev dualPullback :=
  ArtinLocalAlg.pullback (toResidue (dualNumbers W k)) (toResidue (dualNumbers W k))
    (toResidue_surjective (dualNumbers W k))

variable (W k) in
private abbrev eDual := toResidue (dualNumbers W k) ≫ fromResidueDualNumbers W k

private noncomputable def dualLift {A : ArtinLocalAlg W k} (u v : A ⟶ dualNumbers W k) : A ⟶
    dualPullback W k :=
  (ArtinLocalAlg.isPullback (toResidue (dualNumbers W k)) (toResidue (dualNumbers W k))
    (toResidue_surjective _)).lift u v ((eq_toResidue _).trans (eq_toResidue _).symm)

private theorem dualLift_fst {A : ArtinLocalAlg W k} (u v : A ⟶ dualNumbers W k) : dualLift u v ≫
    pullbackFst _ _ _ = u := (ArtinLocalAlg.isPullback _ _ _).lift_fst u v _

private theorem dualLift_snd {A : ArtinLocalAlg W k} (u v : A ⟶ dualNumbers W k) : dualLift u v ≫
    pullbackSnd _ _ _ = v := (ArtinLocalAlg.isPullback _ _ _).lift_snd u v _

private theorem dualLift_comp_add_apply {A : ArtinLocalAlg W k} (u v : A ⟶ dualNumbers W k) (t :
    A.obj.left) : (dualLift u v ≫ addDualNumbers W k).hom.left.hom t =
      u.hom.left.hom t + v.hom.left.hom t - (eDual W k).hom.left.hom (u.hom.left.hom t) := by
  have h1 := congrArg (fun φ ↦ φ.hom.left.hom t) (dualLift_fst u v)
  have h2 := congrArg (fun φ ↦ φ.hom.left.hom t) (dualLift_snd u v)
  rw [comp_hom_left_hom_apply] at h1 h2 ⊢; rw [pullbackFst_hom_left_hom_apply] at h1
  rw [pullbackSnd_hom_left_hom_apply] at h2; rw [addDualNumbers_def, h1, h2]

private theorem eDual_snd_eq_fst (x : (dualPullback W k).obj.left) :
    (eDual W k).hom.left.hom x.1.2 = (eDual W k).hom.left.hom x.1.1 := by
  have h := congrArg (fun φ ↦ φ.hom.left.hom x) (pullback_condition (toResidue (dualNumbers W k))
    (toResidue (dualNumbers W k)) (toResidue_surjective _))
  rw [comp_hom_left_hom_apply, comp_hom_left_hom_apply, pullbackFst_hom_left_hom_apply,
    pullbackSnd_hom_left_hom_apply] at h; rw [comp_hom_left_hom_apply, comp_hom_left_hom_apply, ← h]

private theorem eDual_idem_apply (z : (dualNumbers W k).obj.left) : (eDual W k).hom.left.hom ((eDual
    W k).hom.left.hom z) = (eDual W k).hom.left.hom z :=
  congrArg (fun φ ↦ (φ ≫ fromResidueDualNumbers W k).hom.left.hom z) (eq_toResidue (eDual W k ≫
    toResidue _))

private theorem eDual_scale_apply (c : k) (t : (dualNumbers W k).obj.left) : (eDual W
    k).hom.left.hom ((scaleDualNumbers W c).hom.left.hom t) = (eDual W k).hom.left.hom t :=
  congrArg (fun φ ↦ (φ ≫ fromResidueDualNumbers W k).hom.left.hom t)
    (eq_toResidue (scaleDualNumbers W c ≫ toResidue (dualNumbers W k)))

private theorem scaleDualNumbers_add_sub_apply (a b : k) (t : (dualNumbers W k).obj.left) :
    (scaleDualNumbers W a).hom.left.hom t +
      (scaleDualNumbers W b).hom.left.hom t -
      (eDual W k).hom.left.hom t =
      (scaleDualNumbers W (a + b)).hom.left.hom t := by
  rw [scaleDualNumbers_apply_inl_add_inr, scaleDualNumbers_apply_inl_add_inr,
    scaleDualNumbers_apply_inl_add_inr, comp_hom_left_hom_apply,
    fromResidueDualNumbers_hom_left_hom_apply, toResidue_dualNumbers_apply]
  let u : k[ε] := t
  change (TrivSqZeroExt.inl u.fst + TrivSqZeroExt.inr (a * u.snd) : k[ε]) +
      (TrivSqZeroExt.inl u.fst + TrivSqZeroExt.inr (b * u.snd) : k[ε]) -
      (TrivSqZeroExt.inl u.fst : k[ε]) =
    (TrivSqZeroExt.inl u.fst + TrivSqZeroExt.inr ((a + b) * u.snd) : k[ε])
  exact TrivSqZeroExt.ext (by simp) (by simp [add_mul])

variable (F : ArtinLocalAlg W k ⥤ Type w) [HasSchlessingerH0 F] [HasSchlessingerH2 F]

/-- Canonical bijection `F(k[ε] ×_k k[ε]) ≃ TangentSpace F × TangentSpace F`. -/
noncomputable def TangentSpace.pullbackEquiv : F.obj (ArtinLocalAlg.pullback (toResidue (dualNumbers
    W k)) (toResidue (dualNumbers W k)) (toResidue_surjective (dualNumbers W k))) ≃ TangentSpace F ×
      TangentSpace F :=
  have := (HasSchlessingerH0.nonempty_unique_residue (F := F)).some
  (Equiv.ofBijective _ (HasSchlessingerH2.bijective_pullback_dualNumbers (F := F) (dualNumbers W
    k))).trans ⟨fun x ↦ (⟨x.1.1⟩, ⟨x.1.2⟩), fun p ↦ ⟨(p.1.val, p.2.val), Subsingleton.elim _ _⟩, fun
      _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩

private theorem pullbackEquiv_symm_spec (x y : TangentSpace F) : F.map (pullbackFst _ _ _)
    ((TangentSpace.pullbackEquiv F).symm (x, y)) = x.val ∧
      F.map (pullbackSnd _ _ _) ((TangentSpace.pullbackEquiv F).symm (x, y)) = y.val := by
  have h := (TangentSpace.pullbackEquiv F).apply_symm_apply (x, y)
  exact ⟨congrArg (fun p ↦ p.1.val) h, congrArg (fun p ↦ p.2.val) h⟩

private theorem pullbackEquiv_eq_symm {z : F.obj (dualPullback W k)} {x y : TangentSpace F} (h1 :
    F.map (pullbackFst _ _ _) z = x.val) (h2 : F.map (pullbackSnd _ _ _) z = y.val) : z =
    (TangentSpace.pullbackEquiv F).symm (x, y) :=
  (TangentSpace.pullbackEquiv F).injective <| ((TangentSpace.pullbackEquiv F).apply_symm_apply (x,
    y)).symm ▸ Prod.ext (TangentSpace.ext h1) (TangentSpace.ext h2)

namespace TangentSpace

/-- Addition on `TangentSpace F` induced by `(H2)` and `addDualNumbers W k`. -/
noncomputable instance instAdd : Add (TangentSpace F) where
  add x y := ⟨F.map (addDualNumbers W k) ((TangentSpace.pullbackEquiv F).symm (x, y))⟩

/-- If `z ∈ F(k[ε] ×_k k[ε])` projects to `x.val` and `y.val`, then `(x + y).val = F(μ)(z)`. -/
theorem add_val_of_map
    {z : F.obj (ArtinLocalAlg.pullback (toResidue (dualNumbers W k)) (toResidue (dualNumbers W k))
      (toResidue_surjective _))} {x y : TangentSpace F}
    (h₁ : F.map (pullbackFst _ _ _) z = x.val) (h₂ : F.map (pullbackSnd _ _ _) z = y.val) : (x +
    y).val = F.map (addDualNumbers W k) z :=
  congrArg (F.map (addDualNumbers W k)) (pullbackEquiv_eq_symm F h₁ h₂).symm

end TangentSpace

private theorem add_eq_of_lift_comp {A : ArtinLocalAlg W k} (u v q : A ⟶ dualNumbers W k) (w : F.obj
    A) {x y r : TangentSpace F} (hu : F.map u w = x.val) (hv : F.map v w = y.val) (hr : F.map q w =
    r.val) (hc : dualLift u v ≫ addDualNumbers W k = q) : x + y = r :=
  TangentSpace.ext <| (TangentSpace.add_val_of_map F (z := F.map (dualLift u v) w) (by
    rw [← Functor.map_comp_apply, dualLift_fst, hu])
    (by rw [← Functor.map_comp_apply, dualLift_snd, hv])).trans <| by
      rw [← Functor.map_comp_apply, hc, hr]

namespace TangentSpace

/-- Under `(H0)` and `(H2)`, `TangentSpace F` is an additive commutative group. -/
noncomputable instance instAddCommGroup : AddCommGroup (TangentSpace F) where
  add_assoc x y z := by
    let P₂ := dualPullback W k; have := (HasSchlessingerH0.nonempty_unique_residue (F := F)).some
    let P₃ := ArtinLocalAlg.pullback (toResidue P₂) (toResidue (dualNumbers W k))
      (toResidue_surjective _)
    let e₃ := Equiv.ofBijective _ (HasSchlessingerH2.bijective_pullback_dualNumbers (F := F) P₂)
    let wxy := (TangentSpace.pullbackEquiv F).symm (x, y)
    obtain ⟨hx, hy⟩ := pullbackEquiv_symm_spec F x y
    let w₃ : F.obj P₃ := e₃.symm ⟨(wxy, z.val), Subsingleton.elim _ _⟩
    have hw₃ := e₃.apply_symm_apply ⟨(wxy, z.val), Subsingleton.elim _ _⟩
    have hw₁ : F.map (pullbackFst _ _ _) w₃ = wxy := congrArg (·.1.1) hw₃
    have hw₂ : F.map (pullbackSnd _ _ _) w₃ = z.val := congrArg (·.1.2) hw₃
    let mapYZ : P₃ ⟶ P₂ := dualLift (pullbackFst _ _ _ ≫ pullbackSnd _ _ _) (pullbackSnd _ _ _)
    have hYZ := pullbackEquiv_eq_symm F (z := F.map mapYZ w₃)
      (by rw [← Functor.map_comp_apply, dualLift_fst, Functor.map_comp_apply, hw₁, hy])
      (by rw [← Functor.map_comp_apply, dualLift_snd, hw₂])
    let mapR : P₃ ⟶ P₂ :=
      dualLift (pullbackFst _ _ _ ≫ pullbackFst _ _ _) (mapYZ ≫ addDualNumbers W k)
    have hR_eq := pullbackEquiv_eq_symm F (z := F.map mapR w₃) (y := y + z)
      (by rw [← Functor.map_comp_apply, dualLift_fst, Functor.map_comp_apply, hw₁, hx])
      (by rw [← Functor.map_comp_apply, dualLift_snd, Functor.map_comp_apply, hYZ]; rfl)
    refine add_eq_of_lift_comp F (pullbackFst _ _ _ ≫ addDualNumbers W k) (pullbackSnd _ _ _)
      (mapR ≫ addDualNumbers W k) w₃ (by rw [Functor.map_comp_apply, hw₁]; rfl) hw₂
      (by rw [Functor.map_comp_apply, hR_eq]; rfl) ?_
    ext t; rw [dualLift_comp_add_apply, dualLift_comp_add_apply, dualLift_comp_add_apply,
      comp_hom_left_hom_apply (pullbackFst _ _ _) (addDualNumbers W k), comp_hom_left_hom_apply
      (pullbackFst _ _ _) (pullbackFst _ _ _), comp_hom_left_hom_apply (pullbackFst _ _ _)
      (pullbackSnd _ _ _), addDualNumbers_def, pullbackFst_hom_left_hom_apply,
      pullbackSnd_hom_left_hom_apply, pullbackFst_hom_left_hom_apply,
      pullbackSnd_hom_left_hom_apply, map_sub, map_add, eDual_snd_eq_fst t.1.1, eDual_idem_apply]
    abel
  zero_add x := by
    refine add_eq_of_lift_comp F (eDual W k) (𝟙 _) (𝟙 _) x.val (by
      rw [Functor.map_comp_apply, ← zero_val_eq F]) (Functor.map_id_apply F _ _)
      (Functor.map_id_apply F _ _) ?_
    ext t; rw [dualLift_comp_add_apply, eDual_idem_apply]; exact add_sub_cancel_left _ t
  add_comm x y := by
    obtain ⟨hy, hx⟩ := pullbackEquiv_symm_spec F y x
    refine add_eq_of_lift_comp F (pullbackSnd _ _ _) (pullbackFst _ _ _) (addDualNumbers W k)
      ((TangentSpace.pullbackEquiv F).symm (y, x)) hx hy rfl ?_
    ext t; rw [dualLift_comp_add_apply, addDualNumbers_def, pullbackFst_hom_left_hom_apply,
      pullbackSnd_hom_left_hom_apply, eDual_snd_eq_fst]; abel
  add_zero x := by
    refine add_eq_of_lift_comp F (𝟙 _) (eDual W k) (𝟙 _) x.val (Functor.map_id_apply F _ _) (by
      rw [Functor.map_comp_apply, ← zero_val_eq F]) (Functor.map_id_apply F _ _) ?_
    ext t; rw [dualLift_comp_add_apply]; exact add_sub_cancel_right t _
  neg_add_cancel x := by
    refine add_eq_of_lift_comp F (scaleDualNumbers W (-1 : k)) (𝟙 _) (eDual W k) x.val rfl
      (Functor.map_id_apply F _ _) (by rw [Functor.map_comp_apply, ← zero_val_eq F]) ?_
    ext t; rw [dualLift_comp_add_apply, ← scaleDualNumbers_one (Λ := W) (k := k), eDual_scale_apply,
      scaleDualNumbers_add_sub_apply, neg_add_cancel, scaleDualNumbers_zero (Λ := W) (k := k)]
  nsmul := nsmulRec; zsmul := zsmulRec

/-- Under `(H0)` and `(H2)`, `TangentSpace F` carries a canonical `k`-vector space structure. -/
noncomputable instance instModule : Module k (TangentSpace F) where
  one_smul x := TangentSpace.ext <| by
    rw [TangentSpace.smul_val, scaleDualNumbers_one, Functor.map_id_apply]
  mul_smul a b x := TangentSpace.ext <| by
    rw [TangentSpace.smul_val, scaleDualNumbers_mul, Functor.map_comp_apply]; rfl
  smul_zero a := TangentSpace.ext <| by
    change F.map _ (F.map _ _) = F.map _ _
    rw [← Functor.map_comp_apply, fromResidueDualNumbers_comp_scaleDualNumbers]
  smul_add a x y := by
    obtain ⟨hx, hy⟩ := pullbackEquiv_symm_spec F x y; symm
    refine add_eq_of_lift_comp F (pullbackFst _ _ _ ≫ scaleDualNumbers W a)
      (pullbackSnd _ _ _ ≫ scaleDualNumbers W a)
      (addDualNumbers W k ≫ scaleDualNumbers W a)
      ((TangentSpace.pullbackEquiv F).symm (x, y)) (by rw [Functor.map_comp_apply, hx]; rfl) (by
      rw [Functor.map_comp_apply, hy]; rfl) (by rw [Functor.map_comp_apply]; rfl) ?_
    ext t; rw [dualLift_comp_add_apply, comp_hom_left_hom_apply (pullbackFst _ _ _)
      (scaleDualNumbers W a), comp_hom_left_hom_apply (pullbackSnd _ _ _)
      (scaleDualNumbers W a), pullbackFst_hom_left_hom_apply, pullbackSnd_hom_left_hom_apply,
      comp_hom_left_hom_apply (addDualNumbers W k) (scaleDualNumbers W a),
      addDualNumbers_def, map_sub, map_add]
    have hmor : scaleDualNumbers W a ≫ eDual W k =
        eDual W k ≫ scaleDualNumbers W a := by
      rw [← Category.assoc, eq_toResidue (scaleDualNumbers W a ≫ toResidue _),
        Category.assoc, fromResidueDualNumbers_comp_scaleDualNumbers]
    exact congrArg ((scaleDualNumbers W a).hom.left.hom t.1.1 +
      (scaleDualNumbers W a).hom.left.hom t.1.2 - ·)
      (congrArg (fun φ ↦ φ.hom.left.hom t.1.1) hmor)
  add_smul a b x := by
    symm; refine add_eq_of_lift_comp F (scaleDualNumbers W a) (scaleDualNumbers W b)
      (scaleDualNumbers W (a + b)) x.val rfl rfl rfl ?_
    ext t; rw [dualLift_comp_add_apply, eDual_scale_apply, scaleDualNumbers_add_sub_apply]
  zero_smul x := TangentSpace.ext <| by
    rw [TangentSpace.smul_val, scaleDualNumbers_zero, Functor.map_comp_apply, ← zero_val_eq F]

end TangentSpace

end TangentModule

/-- Schlessinger's condition `(H3)`: `F` satisfies `(H0)`, `(H2)`, and `dim_k(t_F) < ∞`. -/
class HasSchlessingerH3 (F : ArtinLocalAlg W k ⥤ Type w) : Prop extends HasSchlessingerH0 F,
    HasSchlessingerH2 F where
  /-- Finite-dimensionality of the tangent `k`-vector space `TangentSpace F`. -/
  finite_tangentSpace : Module.Finite k (TangentSpace F)

/-- Characterization of `HasSchlessingerH3 F` by `(H0)`, `(H2)`, and finite-dimensionality of
`TangentSpace F`. -/
@[grind =] theorem hasSchlessingerH3_iff (F : ArtinLocalAlg W k ⥤ Type w) : HasSchlessingerH3
    F ↔ ∃ (h₀ : HasSchlessingerH0 F) (h₂ : HasSchlessingerH2 F), @Module.Finite k (TangentSpace F) _
      _ (@TangentSpace.instModule W _ k _ _ F h₀ h₂) :=
  ⟨fun h ↦ ⟨h.toHasSchlessingerH0, h.toHasSchlessingerH2, h.finite_tangentSpace⟩, fun ⟨h₀, h₂, h₃⟩ ↦
    have := h₀; have := h₂; { finite_tangentSpace := h₃ }⟩

variable (W k) in
/-- Coordinate-axes union functor `A ↦ {(m₁, m₂) ∈ 𝔪_A × 𝔪_A | m₁ = 0 ∨ m₂ = 0}`. -/
def axesUnionFunctor : ArtinLocalAlg W k ⥤ Type v where
  obj A := {p : maximalIdeal A.obj.left × maximalIdeal A.obj.left // p.1 = 0 ∨ p.2 = 0}
  map φ := TypeCat.ofHom fun p ↦ ⟨(⟨φ.hom.left.hom p.1.1.1, augmentation_eq_zero_iff.mp
        ((augmentation_hom_apply φ p.1.1.1).trans (augmentation_eq_zero_iff.mpr p.1.1.2))⟩,
      ⟨φ.hom.left.hom p.1.2.1, augmentation_eq_zero_iff.mp ((augmentation_hom_apply φ p.1.2.1).trans
        (augmentation_eq_zero_iff.mpr p.1.2.2))⟩),
      p.2.imp (fun h ↦ Subtype.ext ((congrArg φ.hom.left.hom (Subtype.ext_iff.mp h)).trans
          (map_zero _))) (fun h ↦ Subtype.ext ((congrArg φ.hom.left.hom
          (Subtype.ext_iff.mp h)).trans (map_zero _)))⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (Prod.ext (Subtype.ext rfl)
    (Subtype.ext rfl))
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (Prod.ext (Subtype.ext rfl)
    (Subtype.ext rfl))

variable (W k) in
/-- Explicit object formula for `axesUnionFunctor`. -/
theorem axesUnionFunctor_def (A : ArtinLocalAlg W k) : (axesUnionFunctor W k).obj A =
    {p : maximalIdeal A.obj.left × maximalIdeal A.obj.left // p.1 = 0 ∨ p.2 = 0} := rfl

/-- First coordinate action of `(axesUnionFunctor W k).map φ`. -/
@[simp, grind =] theorem axesUnionFunctor_map_apply_fst_coe {A B : ArtinLocalAlg W k} (φ : A ⟶ B) (p
    : (axesUnionFunctor W k).obj A) : (((axesUnionFunctor W k).map φ p).1.1 : B.obj.left) =
    φ.hom.left.hom p.1.1.1 := rfl

/-- Second coordinate action of `(axesUnionFunctor W k).map φ`. -/
@[simp, grind =] theorem axesUnionFunctor_map_apply_snd_coe {A B : ArtinLocalAlg W k} (φ : A ⟶ B) (p
    : (axesUnionFunctor W k).obj A) : (((axesUnionFunctor W k).map φ p).1.2 : B.obj.left) =
    φ.hom.left.hom p.1.2.1 := rfl

/-- `axesUnionFunctor W k` satisfies connectedness `(H0)`. -/
instance instHasSchlessingerH0AxesUnionFunctor : HasSchlessingerH0 (axesUnionFunctor W k) where
  nonempty_unique_residue := ⟨⟨⟨(0, 0), Or.inl rfl⟩, fun p ↦ Subtype.ext <| Prod.ext (Subtype.ext <|
    (DFunLike.congr_fun augmentation_residue p.1.1.1).symm.trans (augmentation_eq_zero_iff.mpr
      p.1.1.2))
    (Subtype.ext <| (DFunLike.congr_fun augmentation_residue p.1.2.1).symm.trans
      (augmentation_eq_zero_iff.mpr p.1.2.2))⟩⟩

/-- The tangent set of `axesUnionFunctor W k` over `dualNumbers W k` is `[Nontrivial]`. -/
instance instNontrivialAxesUnionDualNumbers : Nontrivial ((axesUnionFunctor W k).obj (dualNumbers W
    k)) :=
  let mε : maximalIdeal (dualNumbers W k).obj.left := ⟨DualNumber.eps,
    inr_mem_maximalIdeal_dualNumbers W k 1⟩
  ⟨⟨⟨(0, 0), Or.inl rfl⟩, ⟨(mε, 0), Or.inr rfl⟩, fun h ↦ DualNumber.eps_ne_zero (congrArg (fun p ↦
    (p.1.1.1 : k[ε])) h).symm⟩⟩

/-- Negative `[Nontrivial]` witness for `HasSchlessingerH2` via `axesUnionFunctor W k`. -/
theorem not_hasSchlessingerH2_axesUnionFunctor : ¬ HasSchlessingerH2 (axesUnionFunctor W k) := by
  intro h; let mε : maximalIdeal (dualNumbers W k).obj.left := ⟨DualNumber.eps,
    inr_mem_maximalIdeal_dualNumbers W k 1⟩
  let x₁ : (axesUnionFunctor W k).obj (dualNumbers W k) := ⟨(mε, 0), Or.inr rfl⟩
  let x₂ : (axesUnionFunctor W k).obj (dualNumbers W k) := ⟨(0, mε), Or.inl rfl⟩
  have := (instHasSchlessingerH0AxesUnionFunctor (W := W) (k := k)).nonempty_unique_residue.some
  obtain ⟨z, hz⟩ := (h.bijective_pullback_dualNumbers (dualNumbers W k)).2 ⟨(x₁, x₂),
    Subsingleton.elim _ _⟩
  rcases z.2 with hz1 | hz2
  · have h₁ : (((axesUnionFunctor W k).map (pullbackFst _ _ _) z).1.1 :
        (dualNumbers W k).obj.left) = x₁.1.1.1 := congrArg (fun q ↦ q.1.1.1.1.1) hz
    rw [axesUnionFunctor_map_apply_fst_coe, pullbackFst_hom_left_hom_apply, Subtype.ext_iff.mp hz1,
      ZeroMemClass.coe_zero] at h₁
    exact DualNumber.eps_ne_zero (congrArg (fun u : (dualNumbers W k).obj.left ↦ (u : k[ε]))
      h₁).symm
  · have h₂ : (((axesUnionFunctor W k).map (pullbackSnd _ _ _) z).1.2 :
        (dualNumbers W k).obj.left) = x₂.1.2.1 := congrArg (fun q ↦ q.1.2.1.2.1) hz
    rw [axesUnionFunctor_map_apply_snd_coe, pullbackSnd_hom_left_hom_apply, Subtype.ext_iff.mp hz2,
      ZeroMemClass.coe_zero] at h₂
    exact DualNumber.eps_ne_zero (congrArg (fun u : (dualNumbers W k).obj.left ↦ (u : k[ε]))
      h₂).symm

end SchlessingerConditions

end TauCeti.Deformation

namespace AlgebraicGeometry

open TauCeti.Deformation TauCeti.Deformation.ArtinLocalAlg

/-- Unique diagonal lifting of scheme morphisms along thickenings into open subschemes. -/
theorem existsUnique_lift_of_isOpenImmersion_of_isThickening {Z₀ Z U X : Scheme.{u}} (i : Z₀ ⟶ Z)
    [IsThickening i] (j : U ⟶ X) [IsOpenImmersion j]
    (f₀ : Z₀ ⟶ U) (f : Z ⟶ X) (hcomm : i ≫ f = f₀ ≫ j) : ∃! g : Z ⟶ U, i ≫ g = f₀ ∧ g ≫ j = f := by
  have hsurj : Function.Surjective i := (surjective_iff i).mp inferInstance
  have hsub : Set.range f ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩; obtain ⟨z₀, rfl⟩ := hsurj z
    exact ⟨f₀ z₀, ((Scheme.Hom.comp_apply f₀ j z₀).symm.trans (hcomm ▸ rfl)).trans
      (Scheme.Hom.comp_apply i f z₀)⟩
  refine ⟨IsOpenImmersion.lift j f hsub, ⟨(cancel_mono j).mp ?_, IsOpenImmersion.lift_fac j f hsub⟩,
    fun g ⟨_, hgj⟩ ↦ IsOpenImmersion.lift_uniq j f hsub g hgj⟩
  rw [Category.assoc, IsOpenImmersion.lift_fac, hcomm]

/-- Without topological surjectivity, `Spec ℤ[1/2] ⟶ Spec ℤ` admits no section of `𝟙 (Spec ℤ)`. -/
theorem not_exists_lift_id_spec_localization_away_two : ¬ ∃ g : Spec (CommRingCat.of ℤ) ⟶ Spec
    (CommRingCat.of (Localization.Away (2 : ℤ))), g ≫ Spec.map (CommRingCat.ofHom (algebraMap ℤ
      (Localization.Away (2 : ℤ)))) = 𝟙 (Spec (CommRingCat.of ℤ)) := by
  let φ := CommRingCat.ofHom (algebraMap ℤ (Localization.Away (2 : ℤ))); rintro ⟨g, hg⟩
  have : IsIso (Scheme.Spec.map φ.op) := isIso_of_isOpenImmersion_of_opensRange_eq_top (Spec.map φ)
    <| TopologicalSpace.Opens.ext <| Set.eq_univ_iff_forall.mpr fun x ↦
      ⟨g x, by rw [← Scheme.Hom.comp_apply, hg]; rfl⟩
  have : IsIso φ.op := isIso_of_fully_faithful Scheme.Spec φ.op; have : IsIso φ := isIso_of_op φ
  have hbij := ConcreteCategory.bijective_of_isIso φ
  obtain ⟨a, ha⟩ := hbij.2 (IsLocalization.Away.invSelf (2 : ℤ))
  have hmul : algebraMap ℤ (Localization.Away (2 : ℤ)) (2 * a) = 1 := by
    rw [map_mul, show algebraMap ℤ _ a = _ from ha]; exact IsLocalization.Away.mul_invSelf (2 : ℤ)
  rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one a (hbij.1 (hmul.trans (map_one _).symm))) with h2 |
    h2 <;> omega

namespace Scheme

section PointDeformation
variable {W k : Type u} [CommRing W] [Field k] [Algebra W k]

section GeneralScheme
variable {X : Scheme.{u}} (p : X ⟶ Spec (.of W)) (x₀ : Spec (.of k) ⟶ X)

/-- Infinitesimal deformation of `x₀ : Spec k ⟶ X` of `p : X ⟶ Spec W` over `A`. -/
@[ext] structure PointDeformation (A : ArtinLocalAlg W k) where
  /-- Underlying scheme morphism `Spec A ⟶ X` deforming `x₀`. -/
  hom : Spec (.of A.obj.left) ⟶ X
  /-- Restriction along `A.specAug : Spec k ⟶ Spec A` recovers `x₀`. -/
  specAug_comp : A.specAug ≫ hom = x₀
  /-- Structural compatibility with `p : X ⟶ Spec W`. -/
  comp_proj : hom ≫ p = A.specStruct

/-- Covariant functor `ArtinLocalAlg W k ⥤ Type u` of `W`-scheme deformations of `x₀`. -/
noncomputable def pointDeformationFunctor : ArtinLocalAlg W k ⥤ Type u where
  obj := PointDeformation p x₀
  map φ := TypeCat.ofHom fun d ↦
    ⟨specMap φ ≫ d.hom, by rw [← Category.assoc, specAug_comp_specMap, d.specAug_comp],
      by rw [Category.assoc, d.comp_proj, specMap_comp_specStruct]⟩
  map_id A := ConcreteCategory.hom_ext _ _ fun d ↦ PointDeformation.ext <| by
    change specMap (𝟙 A) ≫ d.hom = d.hom; rw [specMap_id, Category.id_comp]
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun d ↦ PointDeformation.ext <| by
    change specMap (φ ≫ ψ) ≫ d.hom = specMap ψ ≫ specMap φ ≫ d.hom
    rw [specMap_comp, Category.assoc]

/-- Evaluating `pointDeformationFunctor p x₀` on `A` recovers `PointDeformation p x₀ A`. -/
theorem pointDeformationFunctor_obj (A : ArtinLocalAlg W k) :
    (pointDeformationFunctor p x₀).obj A = PointDeformation p x₀ A := rfl

/-- Explicit map formula for `pointDeformationFunctor`. -/
@[simp, grind =] theorem pointDeformationFunctor_map_hom {A B : ArtinLocalAlg W k} (φ : A ⟶ B)
    (d : PointDeformation p x₀ A) :
    ((pointDeformationFunctor p x₀).map φ d).hom = specMap φ ≫ d.hom := rfl

/-- At `ArtinLocalAlg.residue W k`, `PointDeformation p x₀` is always a subsingleton. -/
instance instSubsingletonPointDeformationResidue : Subsingleton (PointDeformation p x₀
    (ArtinLocalAlg.residue W k)) :=
  ⟨fun d₁ d₂ ↦ PointDeformation.ext <| by
    let f : Spec (.of k) ⟶ Spec (.of k) := (ArtinLocalAlg.residue W k).specAug
    have hf : f = 𝟙 (Spec (.of k)) := specAug_residue W k
    let g₁ : Spec (.of k) ⟶ X := d₁.hom; let g₂ : Spec (.of k) ⟶ X := d₂.hom
    have h₁ : f ≫ g₁ = x₀ := d₁.specAug_comp; have h₂ : f ≫ g₂ = x₀ := d₂.specAug_comp
    rw [hf, Category.id_comp] at h₁ h₂; exact h₁.trans h₂.symm⟩

/-- Connectedness `(H0)` witness when `x₀ : Spec k ⟶ X` commutes over `Spec W`. -/
@[instance_reducible] noncomputable def uniquePointDeformationResidue (hx₀ : x₀ ≫ p = Spec.map
    (CommRingCat.ofHom (algebraMap W k))) : Unique (PointDeformation p x₀ (ArtinLocalAlg.residue W
    k)) where
  default := ⟨x₀, by
    let f : Spec (.of k) ⟶ Spec (.of k) := (ArtinLocalAlg.residue W k).specAug
    have hf : f = 𝟙 (Spec (.of k)) := specAug_residue W k
    change f ≫ x₀ = x₀; rw [hf, Category.id_comp], hx₀⟩
  uniq _ := Subsingleton.elim _ _

/-- Explicit default morphism of `uniquePointDeformationResidue`. -/
@[simp, grind =] theorem uniquePointDeformationResidue_default_hom (hx₀ : x₀ ≫ p = Spec.map
    (CommRingCat.ofHom (algebraMap W k))) : (uniquePointDeformationResidue p x₀ hx₀).default.hom =
    x₀ := rfl

/-- Any residue point `x₀` commuting over `Spec W` gives `HasSchlessingerH0`. -/
theorem hasSchlessingerH0_pointDeformationFunctor (hx₀ : x₀ ≫ p = Spec.map (CommRingCat.ofHom
    (algebraMap W k))) : HasSchlessingerH0 (pointDeformationFunctor p x₀) :=
    ⟨⟨uniquePointDeformationResidue p x₀ hx₀⟩⟩

end GeneralScheme

section OpenImmersion
variable {U X : Scheme.{u}} (p : X ⟶ Spec (.of W)) (j : U ⟶ X) [IsOpenImmersion j] (x₀ : Spec (.of
  k) ⟶ U)

/-- Canonical bijection identifying deformations of `x₀` in an open subscheme `j : U ⟶ X` with
deformations of `x₀ ≫ j` in `X`. -/
noncomputable def openImmersionPointDeformationEquiv (A : ArtinLocalAlg W k) : PointDeformation (j ≫
    p) x₀ A ≃ PointDeformation p (x₀ ≫ j) A where
  toFun d := ⟨d.hom ≫ j, (Category.assoc _ d.hom j).symm.trans (congrArg (· ≫ j) d.specAug_comp),
    (Category.assoc d.hom j p).trans d.comp_proj⟩
  invFun d :=
    let h := existsUnique_lift_of_isOpenImmersion_of_isThickening A.specAug j x₀ d.hom
      d.specAug_comp
    ⟨h.choose, h.choose_spec.1.1, (Category.assoc _ j p).symm.trans ((congrArg (· ≫ p)
      h.choose_spec.1.2).trans d.comp_proj)⟩
  left_inv d := PointDeformation.ext ((existsUnique_lift_of_isOpenImmersion_of_isThickening
    A.specAug j x₀ (d.hom ≫ j) ((Category.assoc _ d.hom j).symm.trans (congrArg (· ≫ j)
      d.specAug_comp))).choose_spec.2 d.hom ⟨d.specAug_comp, rfl⟩).symm
  right_inv d := PointDeformation.ext (existsUnique_lift_of_isOpenImmersion_of_isThickening
    A.specAug j x₀ d.hom d.specAug_comp).choose_spec.1.2

/-- Explicit forward formula for `openImmersionPointDeformationEquiv`. -/
@[simp, grind =] theorem openImmersionPointDeformationEquiv_apply_hom (A : ArtinLocalAlg W k) (d :
    PointDeformation (j ≫ p) x₀ A) : (openImmersionPointDeformationEquiv p j x₀ A d).hom = d.hom ≫ j
    := rfl

/-- Postcomposing the inverse lift of `openImmersionPointDeformationEquiv` with `j` recovers
`d.hom`. -/
@[simp, grind =] theorem openImmersionPointDeformationEquiv_symm_apply_hom_comp (A : ArtinLocalAlg W
    k) (d : PointDeformation p (x₀ ≫ j) A) : ((openImmersionPointDeformationEquiv p j x₀ A).symm
    d).hom ≫ j = d.hom :=
  congrArg PointDeformation.hom ((openImmersionPointDeformationEquiv p j x₀ A).apply_symm_apply d)

/-- Natural isomorphism of point-deformation functors along an open immersion `j : U ⟶ X`. -/
noncomputable def openImmersionPointDeformationNatIso : pointDeformationFunctor (j ≫ p) x₀ ≅
    pointDeformationFunctor p (x₀ ≫ j) :=
  NatIso.ofComponents (fun A ↦ Equiv.toIso (openImmersionPointDeformationEquiv p j x₀ A)) (fun {A _}
    φ ↦ ConcreteCategory.hom_ext _ _ fun (d : PointDeformation (j ≫ p) x₀ A) ↦ PointDeformation.ext
      (Category.assoc (specMap φ) d.hom j).symm)

/-- Explicit formula for `openImmersionPointDeformationNatIso`. -/
theorem openImmersionPointDeformationNatIso_def : openImmersionPointDeformationNatIso p j x₀ =
    NatIso.ofComponents (fun A ↦ Equiv.toIso (openImmersionPointDeformationEquiv p j x₀ A)) (fun {A
      _} φ ↦ ConcreteCategory.hom_ext _ _ fun (d : PointDeformation (j ≫ p) x₀ A) ↦
        PointDeformation.ext (Category.assoc (specMap φ) d.hom j).symm) := rfl

/-- Forward component evaluation of `openImmersionPointDeformationNatIso`. -/
@[simp, grind =] theorem openImmersionPointDeformationNatIso_hom_app (A : ArtinLocalAlg W k) (d :
    PointDeformation (j ≫ p) x₀ A) : (openImmersionPointDeformationNatIso p j x₀).hom.app A d =
      openImmersionPointDeformationEquiv p j x₀ A d := rfl

/-- Inverse component evaluation of `openImmersionPointDeformationNatIso`. -/
@[simp, grind =] theorem openImmersionPointDeformationNatIso_inv_app (A : ArtinLocalAlg W k) (d :
    PointDeformation p (x₀ ≫ j) A) : (openImmersionPointDeformationNatIso p j x₀).inv.app A d =
      (openImmersionPointDeformationEquiv p j x₀ A).symm d := rfl

end OpenImmersion

/-- Homogeneous Rim–Schlessinger pullback bijectivity for any affine `W`-scheme `X = Spec R`. -/
theorem bijective_schlessingerPullbackMap_pointDeformationFunctor_spec {R : Type u} [CommRing R] (p
    : Spec (.of R) ⟶ Spec (.of W)) (x₀ : Spec (.of k) ⟶ Spec (.of R))
    {A' A'' A : ArtinLocalAlg W k} (f : A' ⟶ A) (g : A'' ⟶ A) (hg : Function.Surjective
    g.hom.left.hom) :
    Function.Bijective (schlessingerPullbackMap (pointDeformationFunctor p x₀) f g hg) := by
  set P := ArtinLocalAlg.pullback f g hg
  refine ⟨fun d₁ d₂ hd ↦ ?_, fun ⟨⟨d₁, d₂⟩, hy⟩ ↦ ?_⟩
  · have hφ₁ := congrArg Spec.preimage (congrArg PointDeformation.hom (congrArg (·.1.1) hd))
    have hφ₂ := congrArg Spec.preimage (congrArg PointDeformation.hom (congrArg (·.1.2) hd))
    change Spec.preimage (specMap (pullbackFst f g hg) ≫ d₁.hom) = Spec.preimage (specMap
      (pullbackFst f g hg) ≫ d₂.hom) at hφ₁
    change Spec.preimage (specMap (pullbackSnd f g hg) ≫ d₁.hom) = Spec.preimage (specMap
      (pullbackSnd f g hg) ≫ d₂.hom) at hφ₂
    rw [Spec.preimage_comp, Spec.preimage_comp, specMap_def, Spec.preimage_map] at hφ₁ hφ₂
    refine PointDeformation.ext (Spec.preimage_injective ?_); ext r
    have hr₁ : (pullbackFst f g hg).hom.left.hom ((Spec.preimage d₁.hom).hom r) = (pullbackFst f g
        hg).hom.left.hom ((Spec.preimage d₂.hom).hom r) := congr(($hφ₁).hom r)
    have hr₂ : (pullbackSnd f g hg).hom.left.hom ((Spec.preimage d₁.hom).hom r) = (pullbackSnd f g
        hg).hom.left.hom ((Spec.preimage d₂.hom).hom r) := congr(($hφ₂).hom r)
    rw [pullbackFst_hom_left_hom_apply, pullbackFst_hom_left_hom_apply] at hr₁
    rw [pullbackSnd_hom_left_hom_apply, pullbackSnd_hom_left_hom_apply] at hr₂
    exact Subtype.ext (Prod.ext hr₁ hr₂)
  · let φ₁ : R →+* A'.obj.left := (Spec.preimage d₁.hom).hom
    let φ₂ : R →+* A''.obj.left := (Spec.preimage d₂.hom).hom
    have hfg : ∀ r : R, f.hom.left.hom (φ₁ r) = g.hom.left.hom (φ₂ r) := fun r ↦ by
      have heq := congrArg Spec.preimage (congrArg PointDeformation.hom hy)
      change Spec.preimage (specMap f ≫ d₁.hom) = Spec.preimage (specMap g ≫ d₂.hom) at heq
      rw [Spec.preimage_comp, Spec.preimage_comp, specMap_def, specMap_def, Spec.preimage_map,
        Spec.preimage_map] at heq; exact congr(($heq).hom r)
    let φ : R →+* P.obj.left := ⟨⟨⟨fun r ↦ ⟨(φ₁ r, φ₂ r), hfg r⟩, Subtype.ext (Prod.ext (map_one φ₁)
      (map_one φ₂))⟩, fun r s ↦ Subtype.ext (Prod.ext (map_mul φ₁ r s) (map_mul φ₂ r s))⟩,
        Subtype.ext (Prod.ext (map_zero φ₁) (map_zero φ₂)), fun r s ↦ Subtype.ext (Prod.ext (map_add
        φ₁ r s) (map_add φ₂ r s))⟩
    have haug₁ := (congrArg Spec.preimage d₁.specAug_comp).symm
    have hproj₁ := congrArg Spec.preimage d₁.comp_proj
    have hproj₂ := congrArg Spec.preimage d₂.comp_proj
    rw [Spec.preimage_comp, specAug_def, Spec.preimage_map] at haug₁
    rw [Spec.preimage_comp, specStruct_def, Spec.preimage_map] at hproj₁ hproj₂
    refine ⟨⟨Spec.map (CommRingCat.ofHom φ), Spec.preimage_injective ?_,
        Spec.preimage_injective ?_⟩, Subtype.ext (Prod.ext (PointDeformation.ext
        (Spec.preimage_injective ?_)) (PointDeformation.ext (Spec.preimage_injective ?_)))⟩
    · rw [Spec.preimage_comp, specAug_def, Spec.preimage_map, Spec.preimage_map, haug₁]
      ext r; change P.augmentation (φ r) = A'.augmentation (φ₁ r)
      rw [← augmentation_hom_apply (pullbackFst f g hg) (φ r), pullbackFst_hom_left_hom_apply]; rfl
    · rw [Spec.preimage_comp, specStruct_def, Spec.preimage_map, Spec.preimage_map]; ext w
      exact Subtype.ext (Prod.ext (congr(($hproj₁).hom w)) (congr(($hproj₂).hom w)))
    · change Spec.preimage (specMap (pullbackFst f g hg) ≫ Spec.map (CommRingCat.ofHom φ)) = _
      rw [Spec.preimage_comp, specMap_def, Spec.preimage_map, Spec.preimage_map]
      ext r; exact pullbackFst_hom_left_hom_apply f g hg (φ r)
    · change Spec.preimage (specMap (pullbackSnd f g hg) ≫ Spec.map (CommRingCat.ofHom φ)) = _
      rw [Spec.preimage_comp, specMap_def, Spec.preimage_map, Spec.preimage_map]
      ext r; exact pullbackSnd_hom_left_hom_apply f g hg (φ r)

section GlobalPullbacks
variable {X : Scheme.{u}} (p : X ⟶ Spec (.of W)) (x₀ : Spec (.of k) ⟶ X)

/-- Global Rim–Schlessinger pullback bijectivity for an arbitrary `W`-scheme `X`. -/
theorem bijective_schlessingerPullbackMap_pointDeformationFunctor
    {A' A'' A : ArtinLocalAlg W k} (f : A' ⟶ A) (g : A'' ⟶ A) (hg : Function.Surjective
    g.hom.left.hom) :
    Function.Bijective (schlessingerPullbackMap (pointDeformationFunctor p x₀) f g hg) := by
  let pt₀ : Spec (.of k) := ⟨⊥, inferInstance⟩
  obtain ⟨R, j, hj, hmem, -⟩ := Scheme.exists_affine_mem_range_and_range_subset (X := X) (U := ⊤)
    (Set.mem_univ (x₀ pt₀))
  have hsub : Set.range x₀ ⊆ Set.range j := by
    rintro _ ⟨q, rfl⟩; have := q.isPrime
    rwa [show q = pt₀ from PrimeSpectrum.ext q.asIdeal.eq_bot_of_prime]
  rw [← IsOpenImmersion.lift_fac j x₀ hsub]
  exact bijective_schlessingerPullbackMap_of_iso (openImmersionPointDeformationNatIso p j
    (IsOpenImmersion.lift j x₀ hsub)) f g hg
    (bijective_schlessingerPullbackMap_pointDeformationFunctor_spec (R := R) (j ≫ p) _ f g hg)

/-- For any `W`-scheme `X`, `pointDeformationFunctor p x₀` satisfies `HasSchlessingerH1`. -/
theorem hasSchlessingerH1_pointDeformationFunctor : HasSchlessingerH1 (pointDeformationFunctor p x₀)
    := ⟨fun f g hg ↦ (bijective_schlessingerPullbackMap_pointDeformationFunctor p x₀ f g
    hg.surjective).2⟩

/-- For any `W`-scheme `X`, `pointDeformationFunctor p x₀` satisfies `HasSchlessingerH2`. -/
theorem hasSchlessingerH2_pointDeformationFunctor :
    HasSchlessingerH2 (pointDeformationFunctor p x₀) :=
  ⟨fun _ ↦ bijective_schlessingerPullbackMap_pointDeformationFunctor p x₀ _ _ _⟩

/-- Global `HasSchlessingerH2` instance on `pointDeformationFunctor p x₀`. -/
instance instHasSchlessingerH2PointDeformationFunctor :
    HasSchlessingerH2 (pointDeformationFunctor p x₀) :=
  hasSchlessingerH2_pointDeformationFunctor p x₀

/-- For any `W`-scheme `X`, `pointDeformationFunctor p x₀` satisfies `HasSchlessingerH4`. -/
theorem hasSchlessingerH4_pointDeformationFunctor :
    HasSchlessingerH4 (pointDeformationFunctor p x₀) :=
  ⟨fun f hf ↦ bijective_schlessingerPullbackMap_pointDeformationFunctor p x₀ f f hf.surjective⟩

end GlobalPullbacks

variable (W) in
/-- Structural projection `𝔸¹_W = Spec W[X] ⟶ Spec W` induced by `Polynomial.C`. -/
noncomputable def affineLineProj : Spec (.of W[X]) ⟶ Spec (.of W) := Spec.map (CommRingCat.ofHom
  Polynomial.C)

variable (W) in
/-- Explicit formula for `affineLineProj`. -/
theorem affineLineProj_def : affineLineProj W = Spec.map (CommRingCat.ofHom Polynomial.C) := rfl

variable (W k) in
/-- Origin section `Spec k ⟶ Spec W[X]` of `𝔸¹_W` sending `X ↦ 0`. -/
noncomputable def affineLineOriginSection : Spec (.of k) ⟶ Spec (.of W[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : k)).toRingHom)

variable (W k) in
/-- Explicit formula for `affineLineOriginSection`. -/
theorem affineLineOriginSection_def : affineLineOriginSection W k = Spec.map (CommRingCat.ofHom
    (Polynomial.aeval (0 : k)).toRingHom) := rfl

/-- The origin section of `𝔸¹_W` commutes with `affineLineProj W` over `Spec W`. -/
@[simp, grind =] theorem affineLineOriginSection_comp_affineLineProj :
    affineLineOriginSection W k ≫ affineLineProj W =
      Spec.map (CommRingCat.ofHom (algebraMap W k)) := by
  rw [affineLineOriginSection_def, affineLineProj_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun ψ ↦ Spec.map (CommRingCat.ofHom ψ)) (by ext w; simp)

/-- Connectedness `(H0)` instance for `pointDeformationFunctor` at the origin of `𝔸¹_W`. -/
instance instHasSchlessingerH0PointDeformationFunctorAffineLine : HasSchlessingerH0
    (pointDeformationFunctor (affineLineProj W) (affineLineOriginSection W k)) :=
  hasSchlessingerH0_pointDeformationFunctor _ _ affineLineOriginSection_comp_affineLineProj

/-- Canonical bijection
`PointDeformation (affineLineProj W) (affineLineOriginSection W k) A ≃ 𝔪_A`. -/
noncomputable def affineLinePointDeformationEquiv (A : ArtinLocalAlg W k) : PointDeformation
    (affineLineProj W) (affineLineOriginSection W k) A ≃ maximalIdeal A.obj.left where
  toFun d := ⟨(Spec.preimage d.hom).hom Polynomial.X, by
    rw [← augmentation_eq_zero_iff]; have h1 := congrArg Spec.preimage d.specAug_comp
    have h0 : Spec.preimage (affineLineOriginSection W k) =
        CommRingCat.ofHom (Polynomial.aeval (0 : k)).toRingHom := by
      rw [affineLineOriginSection_def, Spec.preimage_map]
    rw [Spec.preimage_comp, specAug_def, Spec.preimage_map, h0] at h1
    simpa using congr(($h1).hom Polynomial.X)⟩
  invFun a := ⟨Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := W) a.1).toRingHom), by
      rw [specAug_def, affineLineOriginSection_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ)) (Polynomial.ringHom_ext'
        (by ext w; simp) (by simp [augmentation_eq_zero_iff.mpr a.2])), by
      rw [specStruct_def, affineLineProj_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ))
        (RingHom.ext (Polynomial.aeval (R := W) a.1).commutes)⟩
  left_inv d := PointDeformation.ext <| Spec.preimage_injective <| by
    have hf := congrArg Spec.preimage d.comp_proj
    have hp : Spec.preimage (affineLineProj W) = CommRingCat.ofHom Polynomial.C := by
      rw [affineLineProj_def, Spec.preimage_map]
    rw [Spec.preimage_comp, hp, specStruct_def, Spec.preimage_map] at hf; rw [Spec.preimage_map]
    exact CommRingCat.hom_ext (Polynomial.ringHom_ext' (by
      ext w; simpa using (congr(($hf).hom w)).symm) (by simp))
  right_inv a := Subtype.ext <| by simp

/-- Explicit forward formula for `affineLinePointDeformationEquiv`. -/
theorem affineLinePointDeformationEquiv_def (A : ArtinLocalAlg W k) (d : PointDeformation
    (affineLineProj W) (affineLineOriginSection W k) A) : (affineLinePointDeformationEquiv A d).1 =
    (Spec.preimage d.hom).hom Polynomial.X := rfl

/-- Underlying element of `affineLinePointDeformationEquiv A d` in `A.obj.left`. -/
@[simp, grind =] theorem affineLinePointDeformationEquiv_apply_coe (A : ArtinLocalAlg W k)
    (d : PointDeformation (affineLineProj W) (affineLineOriginSection W k) A) :
    ((affineLinePointDeformationEquiv A d) : A.obj.left) =
      (Spec.preimage d.hom).hom Polynomial.X := rfl

/-- Underlying scheme morphism of `(affineLinePointDeformationEquiv A).symm a`. -/
@[simp, grind =] theorem affineLinePointDeformationEquiv_symm_apply_hom (A : ArtinLocalAlg W k) (a :
    maximalIdeal A.obj.left) : ((affineLinePointDeformationEquiv A).symm a).hom = Spec.map
      (CommRingCat.ofHom (Polynomial.aeval (R := W) a.1).toRingHom) := rfl

private theorem map_affineLine_symm {A B : ArtinLocalAlg W k} (ψ : A ⟶ B) (m : maximalIdeal
    A.obj.left) : (pointDeformationFunctor (affineLineProj W) (affineLineOriginSection W k)).map ψ
      ((affineLinePointDeformationEquiv A).symm m) = (affineLinePointDeformationEquiv B).symm
      ⟨ψ.hom.left.hom m.1, augmentation_eq_zero_iff.mp ((augmentation_hom_apply ψ m.1).trans
        (augmentation_eq_zero_iff.mpr m.2))⟩ :=
  PointDeformation.ext <| by
    change specMap ψ ≫ Spec.map _ = Spec.map _
    rw [specMap_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun η ↦ Spec.map (CommRingCat.ofHom η)) (Polynomial.ringHom_ext' (by
      ext w; simp) (by simp))

variable (W k) in
/-- First-order tangent bijection for `𝔸¹_W` at the origin over `dualNumbers W k`. -/
noncomputable def affineLineDualNumbersPointDeformationEquiv : PointDeformation (affineLineProj W)
    (affineLineOriginSection W k) (dualNumbers W k) ≃ k :=
  (affineLinePointDeformationEquiv (dualNumbers W k)).trans (maximalIdealDualNumbersEquiv W
    k).toEquiv

variable (W k) in
/-- Explicit formula for `affineLineDualNumbersPointDeformationEquiv`. -/
theorem affineLineDualNumbersPointDeformationEquiv_def : affineLineDualNumbersPointDeformationEquiv
    W k = (affineLinePointDeformationEquiv (dualNumbers W k)).trans (maximalIdealDualNumbersEquiv W
        k).toEquiv := rfl

/-- Evaluation formula for `affineLineDualNumbersPointDeformationEquiv W k`. -/
@[simp, grind =] theorem affineLineDualNumbersPointDeformationEquiv_apply (d : PointDeformation
    (affineLineProj W) (affineLineOriginSection W k) (dualNumbers W k)) :
    affineLineDualNumbersPointDeformationEquiv W k d = TrivSqZeroExt.snd (R := k) (M := k)
      ((Spec.preimage d.hom).hom Polynomial.X) := rfl

/-- Underlying scheme morphism of `(affineLineDualNumbersPointDeformationEquiv W k).symm c`. -/
@[simp, grind =] theorem affineLineDualNumbersPointDeformationEquiv_symm_apply_hom (c : k) :
    ((affineLineDualNumbersPointDeformationEquiv W k).symm c).hom = Spec.map (CommRingCat.ofHom
        (Polynomial.aeval (R := W) ((maximalIdealDualNumbersEquiv W k).symm c).1).toRingHom) := rfl

/-- The point-deformation functor of `𝔸¹_W` at the origin satisfies `HasSchlessingerH3`. -/
theorem hasSchlessingerH3_pointDeformationFunctor_affineLine :
    HasSchlessingerH3 (pointDeformationFunctor (affineLineProj W) (affineLineOriginSection W k)) :=
  by
  let F := pointDeformationFunctor (affineLineProj W) (affineLineOriginSection W k)
  let φ : k →ₗ[k] TangentSpace F :=
    { toFun := fun c ↦ ⟨(affineLineDualNumbersPointDeformationEquiv W k).symm c⟩
      map_add' := fun a b ↦ by
        let D := dualNumbers W k; let ma := (maximalIdealDualNumbersEquiv W k).symm a
        let mb := (maximalIdealDualNumbersEquiv W k).symm b
        have hzero : ∀ u : D.obj.left, u ∈ maximalIdeal D.obj.left → (toResidue D).hom.left.hom u =
            0 := fun u hu ↦
          let r : k := (toResidue D).hom.left.hom u
          (DFunLike.congr_fun (augmentation_residue (Λ := W) (k := k)) r).symm.trans
            ((augmentation_hom_apply (toResidue D) u).trans (augmentation_eq_zero_iff.mpr hu))
        let pElem : (ArtinLocalAlg.pullback (toResidue D) (toResidue D) (toResidue_surjective
            D)).obj.left :=
          ⟨(ma.1, mb.1), (show (toResidue D).hom.left.hom ma.1 = 0 from hzero ma.1 ma.2).trans
            (hzero mb.1 mb.2).symm⟩
        let m : maximalIdeal _ := ⟨pElem, augmentation_eq_zero_iff.mp ((augmentation_hom_apply
          (pullbackFst _ _ _) pElem).symm.trans ((congrArg D.augmentation
            (pullbackFst_hom_left_hom_apply _ _ _ pElem)).trans (augmentation_eq_zero_iff.mpr
              ma.2)))⟩
        have hz₁ : F.map (pullbackFst _ _ _) ((affineLinePointDeformationEquiv _).symm m) =
            (affineLineDualNumbersPointDeformationEquiv W k).symm a :=
          (map_affineLine_symm (pullbackFst _ _ _) m).trans (congrArg _ (Subtype.ext
            (pullbackFst_hom_left_hom_apply _ _ _ pElem)))
        have hz₂ : F.map (pullbackSnd _ _ _) ((affineLinePointDeformationEquiv _).symm m) =
            (affineLineDualNumbersPointDeformationEquiv W k).symm b :=
          (map_affineLine_symm (pullbackSnd _ _ _) m).trans (congrArg _ (Subtype.ext
            (pullbackSnd_hom_left_hom_apply _ _ _ pElem)))
        apply TangentSpace.ext; rw [TangentSpace.add_val_of_map _ hz₁ hz₂, map_affineLine_symm]
        refine congrArg (affineLinePointDeformationEquiv D).symm (Subtype.ext ?_)
        change ((maximalIdealDualNumbersEquiv W k).symm (a + b)).1 = (addDualNumbers W
          k).hom.left.hom pElem
        rw [addDualNumbers_def, comp_hom_left_hom_apply]
        change _ = ma.1 + mb.1 - (fromResidueDualNumbers W k).hom.left.hom ((toResidue
          D).hom.left.hom ma.1)
        rw [hzero ma.1 ma.2, map_zero, sub_zero, map_add, Submodule.coe_add]
      map_smul' := fun c a ↦ TangentSpace.ext <| by
        rw [RingHom.id_apply, TangentSpace.smul_val]
        refine (congrArg _ (Subtype.ext ?_)).trans
          (map_affineLine_symm (scaleDualNumbers W c)
            ((maximalIdealDualNumbersEquiv W k).symm a)).symm
        have hs := scaleDualNumbers_apply_inl_add_inr (Λ := W) c (TrivSqZeroExt.inr a : k[ε])
        exact (TrivSqZeroExt.ext (by simp) (by simp)).trans hs.symm }
  exact ⟨Module.Finite.of_surjective φ ((TangentSpace.equiv F).symm.bijective.comp
    (affineLineDualNumbersPointDeformationEquiv W k).symm.bijective).2⟩

end PointDeformation

end Scheme

end AlgebraicGeometry
