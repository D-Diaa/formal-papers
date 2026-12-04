module

public import PaperLib.AlgebraicGeometry.LogGeometry.KatoFan
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Pi

import Mathlib.Algebra.Category.MonCat.Limits
import Mathlib.Topology.Sheaves.Forget
import Mathlib.Topology.Sheaves.PUnit
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Logarithmic Schemes, Strict Morphisms, and Logarithmic and Tropical Algebraic Tori

Kato logarithmic structures on schemes (`Scheme.LogStructure`), the category `LogScheme` with its
forgetful functor, fully faithful trivial embedding, and strict morphisms, and the contravariant
logarithmic and tropical torus functors `gmAddFunctor`, `gLogFunctor`, `gTropFunctor`, `cocharGLog`,
and `cocharGTrop`.

## Main declarations
- `Algebra.GrothendieckAddGroup.map`, `HollowLogMonoid.characteristicEquiv`,
  `HollowLogMonoid.characteristicGrothendieckEquiv`, `Scheme.structureMonoidPresheaf`,
  `Scheme.LogStructure`, `Scheme.LogStructure.trivial`, `Scheme.LogStructure.directImage`,
  `Scheme.LogStructure.compactifying`, `Scheme.LogStructure.hollowSpec`.
- `AlgebraicGeometry.LogScheme`, `LogScheme.trivial`, `LogScheme.divisorial`,
  `LogScheme.hollowSpec`, `LogScheme.forget`, `LogScheme.trivialFunctor`, `LogScheme.Hom.IsStrict`,
  `LogScheme.Hom.not_isStrict_hollowSpec_toTrivial`, `LogScheme.IsIntegral`,
  `LogScheme.logGroupQuotientUnitsEquiv`, `LogScheme.gmAddFunctor`, `LogScheme.gLogFunctor`,
  `LogScheme.gTropFunctor`, `LogScheme.gmToGLog`, `LogScheme.gLogToGTrop`,
  `LogScheme.gLogQuotientEquivGTrop`, `LogScheme.cocharGLog`, `LogScheme.cocharGTrop`,
  `LogScheme.cocharGLogToGTrop`, `LogScheme.gTropHollowSpecEquiv`,
  `LogScheme.cocharGTropHollowSpecEquiv`.
-/
@[expose] public section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TensorProduct

private theorem addLocalization_mk_eq_of_sub_of {P : Type*} [AddCommMonoid P] (a b : P) :
    (AddLocalization.mk a ⟨b, AddSubmonoid.mem_top b⟩ : Algebra.GrothendieckAddGroup P) =
      Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b := by
  rw [eq_sub_iff_add_eq]; change AddLocalization.mk a ⟨b, AddSubmonoid.mem_top b⟩ +
    AddLocalization.mk b 0 = AddLocalization.mk a 0
  rw [AddLocalization.mk_add, AddLocalization.mk_eq_mk_iff, AddLocalization.r_iff_exists]
  exact ⟨0, by simp [add_comm]⟩

namespace Algebra.GrothendieckAddGroup
/-- Functorial action of `Algebra.GrothendieckAddGroup` on additive monoid homomorphisms. -/
noncomputable def map {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q] (f : P →+ Q) :
    GrothendieckAddGroup P →+ GrothendieckAddGroup Q := lift ((of (M := Q)).comp f)
@[grind =] theorem map_of {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q] (f : P →+ Q) (p : P) :
    map f (of p) = of (f p) := DFunLike.congr_fun (lift.symm_apply_apply _) p
@[simp] theorem map_id (P : Type*) [AddCommMonoid P] :
    map (AddMonoidHom.id P) = AddMonoidHom.id (GrothendieckAddGroup P) :=
  lift.symm.injective (AddMonoidHom.ext fun p : P ↦ map_of (AddMonoidHom.id P) p)
theorem map_comp {P Q R : Type*} [AddCommMonoid P] [AddCommMonoid Q] [AddCommMonoid R]
    (g : Q →+ R) (f : P →+ Q) : map (g.comp f) = (map g).comp (map f) :=
  lift.symm.injective (AddMonoidHom.ext fun p : P ↦ by
    change map (g.comp f) (of p) = map g (map f (of p)); rw [map_of, map_of, map_of]; rfl)
/-- Additive equivalence on `Algebra.GrothendieckAddGroup` induced by `e : P ≃+ Q`. -/
noncomputable def congr {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q] (e : P ≃+ Q) :
    GrothendieckAddGroup P ≃+ GrothendieckAddGroup Q where
  toFun := map e.toAddMonoidHom; invFun := map e.symm.toAddMonoidHom; map_add' := map_add _
  left_inv z := DFunLike.congr_fun (show (map e.symm.toAddMonoidHom).comp (map e.toAddMonoidHom) =
    AddMonoidHom.id _ by rw [← map_comp]; ext p; simp) z
  right_inv z := DFunLike.congr_fun (show (map e.toAddMonoidHom).comp (map e.symm.toAddMonoidHom) =
    AddMonoidHom.id _ by rw [← map_comp]; ext q; simp) z
@[grind =] theorem congr_of {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q] (e : P ≃+ Q) (p : P) :
    congr e (of p) = of (e p) := by change map e.toAddMonoidHom (of p) = of (e p); rw [map_of]; rfl
end Algebra.GrothendieckAddGroup

namespace HollowLogMonoid
/-- Cancellative multiplication on `HollowLogMonoid R r` from `(Fin r → ℕ)` and `Rˣ`. -/
instance instIsCancelMul (R : Type*) [CommSemiring R] (r : ℕ) :
    IsCancelMul (HollowLogMonoid R r) where
  mul_left_cancel _ _ _ h :=
    HollowLogMonoid.ext (add_left_cancel (congrArg exp h)) (mul_left_cancel (congrArg unit h))
  mul_right_cancel _ _ _ h :=
    HollowLogMonoid.ext (add_right_cancel (congrArg exp h)) (mul_right_cancel (congrArg unit h))
/-- The exponent projection `Additive (HollowLogMonoid R r) →+ (Fin r → ℕ)`. -/
def expAddHom (R : Type*) [CommSemiring R] (r : ℕ) :
    Additive (HollowLogMonoid R r) →+ (Fin r → ℕ) :=
  { toFun := fun x ↦ (Additive.toMul x).exp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
/-- Characteristic sharpening of `Additive (HollowLogMonoid R r)` is `Fin r → ℕ`. -/
def characteristicEquiv (R : Type*) [CommSemiring R] (r : ℕ) :
    AddCommMonoid.CharacteristicMonoid (Additive (HollowLogMonoid R r)) ≃+ (Fin r → ℕ) where
  toFun := AddCommMonoid.CharacteristicMonoid.liftEquiv.symm (expAddHom R r)
  invFun n := AddCommMonoid.toCharacteristic _ (Additive.ofMul ⟨n, 1⟩)
  right_inv _ := rfl; map_add' := map_add _
  left_inv q := by
    obtain ⟨x, rfl⟩ := AddCommMonoid.toCharacteristic_surjective q
    rw [AddCommMonoid.CharacteristicMonoid.liftEquiv_symm_apply_toCharacteristic,
      AddCommMonoid.toCharacteristic_eq_iff]
    refine ⟨⟨Additive.ofMul (ofUnit (Additive.toMul x).unit),
      Additive.ofMul (ofUnit (Additive.toMul x).unit⁻¹), ?_, ?_⟩, ?_⟩
    · change Additive.ofMul (ofUnit _ * ofUnit _) = 0
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
    · change Additive.ofMul (ofUnit _ * ofUnit _) = 0
      rw [← map_mul, inv_mul_cancel, map_one]; rfl
    · change Additive.ofMul (⟨(Additive.toMul x).exp, 1⟩ * ofUnit (Additive.toMul x).unit) = x
      rw [show (⟨(Additive.toMul x).exp, 1⟩ : HollowLogMonoid R r) *
        ofUnit (Additive.toMul x).unit = Additive.toMul x from
        HollowLogMonoid.ext (add_zero _) (one_mul _), ofMul_toMul]
@[simp, grind =] theorem characteristicEquiv_toCharacteristic (R : Type*) [CommSemiring R] (r : ℕ)
    (x : HollowLogMonoid R r) :
    characteristicEquiv R r (AddCommMonoid.toCharacteristic _ (Additive.ofMul x)) = x.exp := rfl
/-- Coordinatewise cast `(Fin r → ℕ) →+ (Fin r → ℤ)`. -/
def finNatToIntHom (r : ℕ) : (Fin r → ℕ) →+ (Fin r → ℤ) :=
  { toFun := fun f i ↦ (f i : ℤ), map_zero' := rfl
    map_add' := fun f g ↦ funext fun i ↦ Nat.cast_add (f i) (g i) }
/-- Canonical isomorphism `GrothendieckAddGroup (Fin r → ℕ) ≃+ (Fin r → ℤ)`. -/
noncomputable def grothendieckFinNatEquiv (r : ℕ) :
    Algebra.GrothendieckAddGroup (Fin r → ℕ) ≃+ (Fin r → ℤ) :=
  let toF := Algebra.GrothendieckAddGroup.lift (finNatToIntHom r)
  let invF : (Fin r → ℤ) → Algebra.GrothendieckAddGroup (Fin r → ℕ) := fun z ↦
    Algebra.GrothendieckAddGroup.of (fun i ↦ (z i).toNat) -
      Algebra.GrothendieckAddGroup.of (fun i ↦ (-z i).toNat)
  have hof : ∀ f : Fin r → ℕ, toF (Algebra.GrothendieckAddGroup.of f) = finNatToIntHom r f :=
    fun f ↦ DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply _) f
  { toFun := toF, invFun := invF, map_add' := toF.map_add'
    left_inv := fun x ↦ by
      induction x using AddLocalization.ind with | _ p =>
      rcases p with ⟨a, b, -⟩
      rw [addLocalization_mk_eq_of_sub_of, map_sub, hof, hof]; dsimp only [invF]
      rw [sub_eq_sub_iff_add_eq_add, ← map_add, ← map_add]; congr 1; ext i
      change ((a i : ℤ) - (b i : ℤ)).toNat + b i =
        a i + (-((a i : ℤ) - (b i : ℤ))).toNat; omega
    right_inv := fun z ↦ by
      dsimp only [invF]; rw [map_sub, hof, hof]; ext i
      change ((z i).toNat : ℤ) - ((-z i).toNat : ℤ) = z i; omega }
/-- Characteristic Grothendieck group of `HollowLogMonoid R r` is `Fin r → ℤ`. -/
noncomputable def characteristicGrothendieckEquiv (R : Type*) [CommSemiring R] (r : ℕ) :
    Algebra.GrothendieckAddGroup
      (AddCommMonoid.CharacteristicMonoid (Additive (HollowLogMonoid R r))) ≃+ (Fin r → ℤ) :=
  (Algebra.GrothendieckAddGroup.congr (characteristicEquiv R r)).trans (grothendieckFinNatEquiv r)
@[grind =] theorem characteristicGrothendieckEquiv_of_toCharacteristic
    (R : Type*) [CommSemiring R] (r : ℕ) (x : HollowLogMonoid R r) :
    characteristicGrothendieckEquiv R r
      (Algebra.GrothendieckAddGroup.of (AddCommMonoid.toCharacteristic _ (Additive.ofMul x))) =
      fun i ↦ (x.exp i : ℤ) := by
  change grothendieckFinNatEquiv r (Algebra.GrothendieckAddGroup.congr (characteristicEquiv R r)
    (Algebra.GrothendieckAddGroup.of (AddCommMonoid.toCharacteristic _ (Additive.ofMul x)))) = _
  rw [Algebra.GrothendieckAddGroup.congr_of, characteristicEquiv_toCharacteristic]
  exact DFunLike.congr_fun
    (Algebra.GrothendieckAddGroup.lift.symm_apply_apply (finNatToIntHom r)) x.exp
end HollowLogMonoid

namespace AlgebraicGeometry
universe u

private theorem eq_of_isGluing_eq {Y : TopCat.{u}} {F : TopCat.Presheaf CommMonCat.{u} Y}
    (hF : F.IsSheaf) {ι : Type u} (U : ι → TopologicalSpace.Opens Y) {s t : F.obj (op (iSup U))}
    (h : ∀ i, F.map (Opens.leSupr U i).op s = F.map (Opens.leSupr U i).op t) : s = t := by
  have hc : TopCat.Presheaf.IsCompatible F U (fun i ↦ F.map (Opens.leSupr U i).op s) :=
    fun i j ↦ by
      change (F.map (Opens.leSupr U i).op ≫ F.map ((U i).infLELeft (U j)).op) s =
        (F.map (Opens.leSupr U j).op ≫ F.map ((U i).infLERight (U j)).op) s
      rw [← F.map_comp, ← F.map_comp]; rfl
  obtain ⟨_, _, huniq⟩ := hF.isSheafUniqueGluing U _ hc
  exact (huniq s fun _ ↦ rfl).trans (huniq t fun i ↦ (h i).symm).symm

namespace Scheme
/-- Multiplicative structure presheaf `(𝒪_X, *, 1)` of commutative monoids on `X`. -/
noncomputable def structureMonoidPresheaf (X : Scheme.{u}) :
    TopCat.Presheaf CommMonCat.{u} X.toTopCat := X.presheaf ⋙ forget₂ CommRingCat CommMonCat
/-- Definitional unfolding of `Scheme.structureMonoidPresheaf`. -/
theorem structureMonoidPresheaf_def (X : Scheme.{u}) :
    X.structureMonoidPresheaf = X.presheaf ⋙ forget₂ CommRingCat CommMonCat := rfl
/-- The multiplicative structure presheaf of any scheme `X` is a sheaf of commutative monoids. -/
theorem isSheaf_structureMonoidPresheaf (X : Scheme.{u}) : X.structureMonoidPresheaf.IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp (CategoryTheory.forget CommMonCat)]
  exact (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (CategoryTheory.forget CommRingCat)
    X.presheaf).mp X.sheaf.property
/-- Multiplicative structure sheaf `𝒪_X` of commutative monoids on `X`. -/
noncomputable def structureMonoidSheaf (X : Scheme.{u}) : TopCat.Sheaf CommMonCat.{u} X.toTopCat :=
  ⟨X.structureMonoidPresheaf, X.isSheaf_structureMonoidPresheaf⟩
/-- Definitional unfolding of `Scheme.structureMonoidSheaf`. -/
theorem structureMonoidSheaf_def (X : Scheme.{u}) :
    X.structureMonoidSheaf =
      ⟨X.structureMonoidPresheaf, X.isSheaf_structureMonoidPresheaf⟩ := rfl
@[simp] theorem structureMonoidSheaf_obj (X : Scheme.{u}) :
    X.structureMonoidSheaf.obj = X.structureMonoidPresheaf := rfl
/-- Pushforward morphism `𝒪_Y ⟶ f_* 𝒪_X` of multiplicative structure presheaves. -/
noncomputable def structureMonoidMap {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Y.structureMonoidPresheaf ⟶
      (TopCat.Presheaf.pushforward CommMonCat.{u} f.base).obj X.structureMonoidPresheaf :=
  Functor.whiskerRight f.c (forget₂ CommRingCat CommMonCat)
/-- Definitional unfolding of `Scheme.structureMonoidMap`. -/
theorem structureMonoidMap_def {X Y : Scheme.{u}} (f : X ⟶ Y) :
    structureMonoidMap f = Functor.whiskerRight f.c (forget₂ CommRingCat CommMonCat) := rfl
@[simp] theorem structureMonoidMap_id (X : Scheme.{u}) :
    structureMonoidMap (𝟙 X) = 𝟙 X.structureMonoidPresheaf :=
  NatTrans.ext (funext fun U ↦ (forget₂ CommRingCat CommMonCat).map_id (X.presheaf.obj U))
theorem structureMonoidMap_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    structureMonoidMap (f ≫ g) = structureMonoidMap g ≫
      (TopCat.Presheaf.pushforward CommMonCat.{u} g.base).map (structureMonoidMap f) :=
  NatTrans.ext (funext fun U ↦ (forget₂ CommRingCat CommMonCat).map_comp
    (g.c.app U) (f.c.app (op ((Opens.map g.base).obj U.unop))))

/-- A *Kato logarithmic structure* on `X`: a sheaf of commutative monoids `monoidSheaf` with
`hom : monoidSheaf.obj ⟶ X.structureMonoidPresheaf` satisfying `IsLogStructure` on opens. -/
structure LogStructure (X : Scheme.{u}) where
  /-- The underlying sheaf of commutative monoids `ℳ_X`. -/
  monoidSheaf : TopCat.Sheaf CommMonCat.{u} X.toTopCat
  /-- The multiplicative structure morphism `α : ℳ_X ⟶ 𝒪_X`. -/
  hom : monoidSheaf.obj ⟶ X.structureMonoidPresheaf
  /-- On every open subset `U ⊆ X`, `(hom.app U).hom` is a Kato logarithmic structure. -/
  isLogStructure : ∀ U : X.Opensᵒᵖ, ((hom.app U).hom).IsLogStructure

namespace LogStructure
variable {X : Scheme.{u}}
/-- Extensionality for Kato logarithmic structures on `X`. -/
@[ext (iff := false)]
theorem ext {L₁ L₂ : X.LogStructure} (hM : L₁.monoidSheaf = L₂.monoidSheaf)
    (hhom : ∀ U : X.Opensᵒᵖ, eqToHom (by rw [hM]) ≫ L₂.hom.app U = L₁.hom.app U) :
    L₁ = L₂ := by
  rcases L₁ with ⟨M₁, α₁, _⟩; rcases L₂ with ⟨M₂, α₂, _⟩
  dsimp at hM; subst hM
  have hα : α₁ = α₂ := NatTrans.ext (funext fun U ↦ by simpa using (hhom U).symm)
  subst hα; rfl
/-- Sections of a logarithmic structure reflect and preserve units. -/
theorem isUnit_iff (L : X.LogStructure) (U : X.Opensᵒᵖ) (s : L.monoidSheaf.obj.obj U) :
    IsUnit ((L.hom.app U).hom s) ↔ IsUnit s := (L.isLogStructure U).isUnit_iff s
/-- Canonical multiplicative equivalence `ℳ_X(U)ˣ ≃* 𝒪_X(U)ˣ` on open sections. -/
noncomputable def unitsEquiv (L : X.LogStructure) (U : X.Opensᵒᵖ) :
    (L.monoidSheaf.obj.obj U)ˣ ≃* (X.structureMonoidPresheaf.obj U)ˣ :=
  (L.isLogStructure U).unitsEquiv
@[simp] theorem map_unitsEquiv_symm (L : X.LogStructure) (U : X.Opensᵒᵖ)
    (v : (X.structureMonoidPresheaf.obj U)ˣ) :
    (L.hom.app U).hom ((L.unitsEquiv U).symm v : L.monoidSheaf.obj.obj U) = v :=
  (L.isLogStructure U).map_unitsEquiv_symm v
/-- Uniqueness of unit preimages: `(L.hom.app U).hom m = v` forces `m = (L.unitsEquiv U).symm v`. -/
theorem eq_unitsEquiv_symm_of_hom_eq (L : X.LogStructure) (U : X.Opensᵒᵖ)
    {m : L.monoidSheaf.obj.obj U} {v : (X.structureMonoidPresheaf.obj U)ˣ}
    (hm : (L.hom.app U).hom m = v.1) :
    m = ((L.unitsEquiv U).symm v : L.monoidSheaf.obj.obj U) :=
  (L.isLogStructure U).injOn_isUnit (hm ▸ v.isUnit)
    (by rw [L.map_unitsEquiv_symm]; exact v.isUnit) (by rw [L.map_unitsEquiv_symm]; exact hm)

/-- Presheaf of invertible regular functions `U ↦ 𝒪_X(U)ˣ` on `X`. -/
noncomputable abbrev unitsPresheaf (X : Scheme.{u}) :
    TopCat.Presheaf CommMonCat.{u} X.toTopCat where
  obj U := CommMonCat.of (X.structureMonoidPresheaf.obj U)ˣ
  map f := CommMonCat.ofHom (Units.map (X.structureMonoidPresheaf.map f).hom)
  map_id U := by ext v; exact ConcreteCategory.congr_hom (X.structureMonoidPresheaf.map_id U) v.1
  map_comp f g := by
    ext v; exact ConcreteCategory.congr_hom (X.structureMonoidPresheaf.map_comp f g) v.1

/-- The presheaf of units `𝒪_Xˣ` on `X` is a sheaf of commutative monoids. -/
theorem isSheaf_unitsPresheaf (X : Scheme.{u}) : (unitsPresheaf X).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]; intro ι U sf hsf
  let u : ∀ i, (X.structureMonoidPresheaf.obj (op (U i)))ˣ := sf
  have hinv : TopCat.Presheaf.IsCompatible X.structureMonoidPresheaf U (fun i ↦ ((u i)⁻¹).1) :=
    fun i j ↦ (congrArg Units.val (map_inv (Units.map (X.structureMonoidPresheaf.map
      ((U i).infLELeft (U j)).op).hom) (u i)).symm).trans ((congrArg
        (fun v : (X.structureMonoidPresheaf.obj (op (U i ⊓ U j)))ˣ ↦ (v⁻¹).1)
        (hsf i j)).trans (congrArg Units.val (map_inv (Units.map (X.structureMonoidPresheaf.map
          ((U i).infLERight (U j)).op).hom) (u j))))
  obtain ⟨s, hs_glue, hs_uniq⟩ := X.isSheaf_structureMonoidPresheaf.isSheafUniqueGluing U _
    fun i j ↦ congrArg Units.val (hsf i j)
  obtain ⟨t, ht_glue, _⟩ := X.isSheaf_structureMonoidPresheaf.isSheafUniqueGluing U _ hinv
  have hst : s * t = 1 := eq_of_isGluing_eq X.isSheaf_structureMonoidPresheaf U fun i ↦ by
    change (X.structureMonoidPresheaf.map (Opens.leSupr U i).op).hom (s * t) =
      (X.structureMonoidPresheaf.map (Opens.leSupr U i).op).hom 1
    rw [map_mul, map_one, hs_glue i, ht_glue i]; exact Units.mul_inv (u i)
  exact ⟨(⟨s, t, hst, mul_comm s t ▸ hst⟩ :
      (X.structureMonoidPresheaf.obj (op (iSup U)))ˣ),
    fun i ↦ Units.ext (hs_glue i), fun y hy ↦ Units.ext
      (hs_uniq (y : (X.structureMonoidPresheaf.obj (op (iSup U)))ˣ).1
        fun i ↦ congrArg Units.val (hy i))⟩

/-- The *trivial logarithmic structure* `𝒪_Xˣ ↪ 𝒪_X` on `X`. -/
noncomputable abbrev trivial (X : Scheme.{u}) : X.LogStructure where
  monoidSheaf := ⟨unitsPresheaf X, isSheaf_unitsPresheaf X⟩
  hom := { app := fun U ↦ CommMonCat.ofHom (Units.coeHom (X.structureMonoidPresheaf.obj U))
           naturality := fun _ _ _ ↦ by ext; rfl }
  isLogStructure := fun U ↦ MonoidHom.isLogStructure_unitsCoeHom (X.structureMonoidPresheaf.obj U)
/-- Definitional unfolding of `Scheme.LogStructure.trivial`. -/
theorem trivial_def (X : Scheme.{u}) :
    (trivial X).monoidSheaf = ⟨unitsPresheaf X, isSheaf_unitsPresheaf X⟩ := rfl
/-- Sections of `Scheme.LogStructure.trivial X` over `U` identify with `(X.presheaf.obj U)ˣ`. -/
def trivialSectionsEquivUnits (X : Scheme.{u}) (U : X.Opensᵒᵖ) :
    (trivial X).monoidSheaf.obj.obj U ≃* (X.presheaf.obj U)ˣ :=
  MulEquiv.refl (X.presheaf.obj U)ˣ
@[simp] theorem trivialSectionsEquivUnits_apply (X : Scheme.{u}) (U : X.Opensᵒᵖ)
    (v : (trivial X).monoidSheaf.obj.obj U) : trivialSectionsEquivUnits X U v = v := rfl
/-- The *full logarithmic structure* `𝟙 : 𝒪_X ⟶ 𝒪_X` on `X`. -/
noncomputable abbrev full (X : Scheme.{u}) : X.LogStructure where
  monoidSheaf := X.structureMonoidSheaf; hom := 𝟙 X.structureMonoidPresheaf
  isLogStructure := fun _ ↦ ⟨fun u ↦ ⟨u.1, rfl⟩, fun _ _ _ _ h ↦ h⟩

/-- Fiber-product submonoid `{(m, a) ∈ L(j⁻¹(V)) × 𝒪_X(V) | α(m) = j.c(a)}`. -/
noncomputable def directImageSubmonoid {U X : Scheme.{u}} (j : U ⟶ X)
    (L : U.LogStructure) (V : X.Opensᵒᵖ) :
    Submonoid (L.monoidSheaf.obj.obj (op ((Opens.map j.base).obj V.unop)) ×
      X.structureMonoidPresheaf.obj V) where
  carrier := {p | (L.hom.app (op ((Opens.map j.base).obj V.unop))).hom p.1 =
    ((structureMonoidMap j).app V).hom p.2}
  one_mem' := by simp
  mul_mem' {p q} hp hq := by
    change (L.hom.app _).hom (p.1 * q.1) = ((structureMonoidMap j).app V).hom (p.2 * q.2)
    rw [map_mul, map_mul, hp, hq]

/-- Direct-image presheaf `V ↦ L(j⁻¹(V)) ×_{𝒪_U(j⁻¹(V))} 𝒪_X(V)`. -/
noncomputable def directImagePresheaf {U X : Scheme.{u}} (j : U ⟶ X) (L : U.LogStructure) :
    TopCat.Presheaf CommMonCat.{u} X.toTopCat where
  obj V := CommMonCat.of (directImageSubmonoid j L V)
  map f := CommMonCat.ofHom
    { toFun := fun p ↦ ⟨(L.monoidSheaf.obj.map ((Opens.map j.base).map f.unop).op p.1.1,
        X.structureMonoidPresheaf.map f p.1.2),
        (ConcreteCategory.congr_hom (L.hom.naturality ((Opens.map j.base).map f.unop).op)
          p.1.1).trans ((congrArg _ p.2).trans
            (ConcreteCategory.congr_hom ((structureMonoidMap j).naturality f) p.1.2).symm)⟩
      map_one' := Subtype.ext (Prod.ext (map_one _) (map_one _))
      map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext (map_mul _ _ _) (map_mul _ _ _)) }
  map_id _ := by
    ext p
    · exact ConcreteCategory.congr_hom (L.monoidSheaf.obj.map_id _) p.1.1
    · exact ConcreteCategory.congr_hom (X.structureMonoidPresheaf.map_id _) p.1.2
  map_comp _ _ := by
    ext p
    · exact ConcreteCategory.congr_hom (L.monoidSheaf.obj.map_comp _ _) p.1.1
    · exact ConcreteCategory.congr_hom (X.structureMonoidPresheaf.map_comp _ _) p.1.2

private theorem map_eqToHom_cancel {Y : TopCat.{u}} (F : TopCat.Presheaf CommMonCat.{u} Y)
    {A B : TopologicalSpace.Opens Y} (h : A = B) {x y : F.obj (op A)}
    (heq : F.map (eqToHom h.symm).op x = F.map (eqToHom h.symm).op y) : x = y := by
  subst h; simpa using heq

/-- The direct-image presheaf `j_* L ×_{j_* 𝒪_U} 𝒪_X` is a sheaf of commutative monoids. -/
theorem isSheaf_directImagePresheaf {U X : Scheme.{u}} (j : U ⟶ X) (L : U.LogStructure) :
    (directImagePresheaf j L).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]; intro ι V sf hsf
  let p : ∀ i, directImageSubmonoid j L (op (V i)) := sf
  let W : ι → U.Opens := fun i ↦ (Opens.map j.base).obj (V i)
  have hsup : (Opens.map j.base).obj (iSup V) = iSup W := by ext; simp [W]
  have hL : TopCat.Presheaf.IsSheaf L.monoidSheaf.obj := L.monoidSheaf.property
  obtain ⟨m₀, hm₀_glue, hm₀_uniq⟩ := hL.isSheafUniqueGluing W (fun i ↦ (p i).1.1)
    fun i k ↦ congrArg (fun q : directImageSubmonoid j L (op (V i ⊓ V k)) ↦ q.1.1) (hsf i k)
  obtain ⟨a, ha_glue, ha_uniq⟩ := X.isSheaf_structureMonoidPresheaf.isSheafUniqueGluing V
    (fun i ↦ (p i).1.2)
    fun i k ↦ congrArg (fun q : directImageSubmonoid j L (op (V i ⊓ V k)) ↦ q.1.2) (hsf i k)
  let m := L.monoidSheaf.obj.map (eqToHom hsup).op m₀
  have hm_glue : ∀ i, L.monoidSheaf.obj.map ((Opens.map j.base).map (Opens.leSupr V i)).op m =
      (p i).1.1 := fun i ↦ by
    change (L.monoidSheaf.obj.map (eqToHom hsup).op ≫
      L.monoidSheaf.obj.map ((Opens.map j.base).map (Opens.leSupr V i)).op) m₀ = (p i).1.1
    rw [← L.monoidSheaf.obj.map_comp]; exact hm₀_glue i
  have hcomm : (L.hom.app (op ((Opens.map j.base).obj (iSup V)))).hom m =
      ((structureMonoidMap j).app (op (iSup V))).hom a :=
    map_eqToHom_cancel U.structureMonoidPresheaf hsup <|
      eq_of_isGluing_eq U.isSheaf_structureMonoidPresheaf W fun i ↦ by
        have hcomp : ∀ x : U.structureMonoidPresheaf.obj (op ((Opens.map j.base).obj (iSup V))),
            U.structureMonoidPresheaf.map (Opens.leSupr W i).op
              (U.structureMonoidPresheaf.map (eqToHom hsup.symm).op x) =
            U.structureMonoidPresheaf.map ((Opens.map j.base).map (Opens.leSupr V i)).op x :=
          fun x ↦ by
            change (U.structureMonoidPresheaf.map (eqToHom hsup.symm).op ≫
              U.structureMonoidPresheaf.map (Opens.leSupr W i).op) x = _
            rw [← U.structureMonoidPresheaf.map_comp]; rfl
        rw [hcomp, hcomp]
        exact (ConcreteCategory.congr_hom
          (L.hom.naturality ((Opens.map j.base).map (Opens.leSupr V i)).op) m).symm.trans
          ((congrArg (L.hom.app (op (W i))).hom (hm_glue i)).trans ((p i).2.trans
            ((congrArg ((structureMonoidMap j).app (op (V i))).hom (ha_glue i).symm).trans
              (ConcreteCategory.congr_hom
                ((structureMonoidMap j).naturality (Opens.leSupr V i).op) a))))
  refine ⟨(⟨(m, a), hcomm⟩ : directImageSubmonoid j L (op (iSup V))),
    fun i ↦ Subtype.ext (Prod.ext (hm_glue i) (ha_glue i)), fun y hy ↦ ?_⟩
  let q : directImageSubmonoid j L (op (iSup V)) := y
  refine Subtype.ext (Prod.ext (map_eqToHom_cancel L.monoidSheaf.obj hsup ?_)
    (ha_uniq q.1.2 fun i ↦
      congrArg (fun r : directImageSubmonoid j L (op (V i)) ↦ r.1.2) (hy i)))
  have hm' : L.monoidSheaf.obj.map (eqToHom hsup.symm).op m = m₀ := by
    change (L.monoidSheaf.obj.map (eqToHom hsup).op ≫
      L.monoidSheaf.obj.map (eqToHom hsup.symm).op) m₀ = m₀
    rw [← L.monoidSheaf.obj.map_comp]
    exact ConcreteCategory.congr_hom (L.monoidSheaf.obj.map_id _) m₀
  rw [hm']; refine hm₀_uniq _ fun i ↦ ?_
  change (L.monoidSheaf.obj.map (eqToHom hsup.symm).op ≫
    L.monoidSheaf.obj.map (Opens.leSupr W i).op) q.1.1 = (p i).1.1
  rw [← L.monoidSheaf.obj.map_comp]
  exact congrArg (fun r : directImageSubmonoid j L (op (V i)) ↦ r.1.1) (hy i)

/-- The *direct-image logarithmic structure* `j_*^{\log} L` on `X` along `j : U ⟶ X`. -/
noncomputable def directImage {U X : Scheme.{u}} (j : U ⟶ X) (L : U.LogStructure) :
    X.LogStructure where
  monoidSheaf := ⟨directImagePresheaf j L, isSheaf_directImagePresheaf j L⟩
  hom := { app := fun V ↦ CommMonCat.ofHom
             { toFun := fun (p : directImageSubmonoid j L V) ↦ p.1.2
               map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
           naturality := fun _ _ _ ↦ by ext; rfl }
  isLogStructure := fun V ↦
    ⟨fun u ↦ let hu := u.isUnit.map ((structureMonoidMap j).app V).hom
      let ⟨m, hm⟩ := (L.isLogStructure _).exists_eq_unit hu.unit
      ⟨⟨(m, u.1), hm.trans hu.unit_spec⟩, rfl⟩,
     fun p₁ p₂ hp₁ hp₂ heq ↦ Subtype.ext (Prod.ext
      ((L.isLogStructure _).injOn_isUnit
        (p₁.2.symm ▸ hp₁.map ((structureMonoidMap j).app V).hom)
        (p₂.2.symm ▸ hp₂.map ((structureMonoidMap j).app V).hom)
        (p₁.2.trans ((congrArg _ heq).trans p₂.2.symm))) heq)⟩

/-- Compactifying submonoid presheaf `V ↦ {f ∈ 𝒪_X(V) | IsUnit (j.c.app V f)}` on `X`. -/
noncomputable def compactifyingPresheaf {U X : Scheme.{u}} (j : U ⟶ X) :
    TopCat.Presheaf CommMonCat.{u} X.toTopCat where
  obj V := CommMonCat.of ((j.c.app V).hom).canonicalLogSubmonoid
  map {V W} f := CommMonCat.ofHom
    { toFun := fun s ↦ ⟨X.structureMonoidPresheaf.map f s.1, by
        have hnat := ConcreteCategory.congr_hom (j.c.naturality f) s.1
        change IsUnit ((j.c.app W).hom ((X.presheaf.map f).hom s.1))
        change (j.c.app W).hom ((X.presheaf.map f).hom s.1) =
          (U.presheaf.map ((Opens.map j.base).map f.unop).op).hom ((j.c.app V).hom s.1) at hnat
        rw [hnat]; exact s.2.map (U.presheaf.map ((Opens.map j.base).map f.unop).op).hom⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }
  map_id V := by
    ext (s : ((j.c.app V).hom).canonicalLogSubmonoid)
    exact ConcreteCategory.congr_hom (X.structureMonoidPresheaf.map_id V) s.1
  map_comp f g := by
    ext (s : ((j.c.app _).hom).canonicalLogSubmonoid)
    exact ConcreteCategory.congr_hom (X.structureMonoidPresheaf.map_comp f g) s.1

private noncomputable def compactifyingIsoDirectImageTrivial {U X : Scheme.{u}} (j : U ⟶ X) :
    compactifyingPresheaf j ≅ directImagePresheaf j (trivial U) where
  hom :=
    { app := fun V ↦ CommMonCat.ofHom
        { toFun := fun (s : ((j.c.app V).hom).canonicalLogSubmonoid) ↦
            ⟨(s.2.unit, s.1), s.2.unit_spec⟩
          map_one' := Subtype.ext (Prod.ext (Units.ext (
            ((1 : ((j.c.app V).hom).canonicalLogSubmonoid).2.unit_spec).trans (map_one _))) rfl)
          map_mul' := fun a b ↦ Subtype.ext (Prod.ext (Units.ext (
            ((a * b).2.unit_spec).trans ((map_mul _ a.1 b.1).trans
              ((congrArg₂ (· * ·) a.2.unit_spec.symm b.2.unit_spec.symm).trans
                (Units.val_mul a.2.unit b.2.unit).symm)))) rfl) }
      naturality := fun V W f ↦ CommMonCat.hom_ext (MonoidHom.ext fun
        (s : ((j.c.app V).hom).canonicalLogSubmonoid) ↦ Subtype.ext (Prod.ext (Units.ext (
          (((compactifyingPresheaf j).map f s).2.unit_spec).trans
            ((ConcreteCategory.congr_hom (j.c.naturality f) s.1).trans
              (congrArg (U.structureMonoidPresheaf.map ((Opens.map j.base).map f.unop).op).hom
                s.2.unit_spec).symm))) rfl)) }
  inv :=
    { app := fun V ↦ CommMonCat.ofHom
        { toFun := fun (p : directImageSubmonoid j (trivial U) V) ↦ ⟨p.1.2, by
            let u : (U.structureMonoidPresheaf.obj (op ((Opens.map j.base).obj V.unop)))ˣ := p.1.1
            have hp : u.1 = (j.c.app V).hom p.1.2 := p.2
            change IsUnit ((j.c.app V).hom p.1.2); rw [← hp]; exact u.isUnit⟩
          map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
      naturality := fun _ _ _ ↦ by ext; rfl }
  hom_inv_id := by ext; rfl
  inv_hom_id := NatTrans.ext (funext fun _ ↦ CommMonCat.hom_ext (MonoidHom.ext fun
    (p : directImageSubmonoid j (trivial U) _) ↦
      Subtype.ext (Prod.ext (Units.ext ((IsUnit.unit_spec _).trans p.2.symm)) rfl)))

/-- The compactifying presheaf `j_* 𝒪_Uˣ ∩ 𝒪_X` is a sheaf of commutative monoids. -/
theorem isSheaf_compactifyingPresheaf {U X : Scheme.{u}} (j : U ⟶ X) :
    (compactifyingPresheaf j).IsSheaf :=
  TopCat.Presheaf.isSheaf_of_iso (compactifyingIsoDirectImageTrivial j).symm
    (isSheaf_directImagePresheaf j (trivial U))

/-- The *compactifying logarithmic structure* `j_* 𝒪_Uˣ ∩ 𝒪_X` along `j : U ⟶ X`. -/
noncomputable def compactifying {U X : Scheme.{u}} (j : U ⟶ X) : X.LogStructure where
  monoidSheaf := ⟨compactifyingPresheaf j, isSheaf_compactifyingPresheaf j⟩
  hom := { app := fun V ↦ CommMonCat.ofHom ((j.c.app V).hom).canonicalLogHom
           naturality := fun _ _ _ ↦ by ext; rfl }
  isLogStructure := fun V ↦ ((j.c.app V).hom).isLogStructure_canonicalLogHom
/-- Definitional unfolding of `Scheme.LogStructure.compactifying`. -/
theorem compactifying_def {U X : Scheme.{u}} (j : U ⟶ X) :
    (compactifying j).monoidSheaf =
      ⟨compactifyingPresheaf j, isSheaf_compactifyingPresheaf j⟩ := rfl

/-- The *trivial locus* of `L`: points admitting an open neighborhood where `L` maps to units. -/
def trivialLocus (L : X.LogStructure) : Set X :=
  {x | ∃ V : X.Opens, x ∈ V ∧
    ∀ s : L.monoidSheaf.obj.obj (op V), IsUnit ((L.hom.app (op V)).hom s)}
@[simp, grind =] theorem mem_trivialLocus_iff (L : X.LogStructure) (x : X) :
    x ∈ L.trivialLocus ↔ ∃ V : X.Opens, x ∈ V ∧
      ∀ s : L.monoidSheaf.obj.obj (op V), IsUnit ((L.hom.app (op V)).hom s) := Iff.rfl
/-- The trivial locus of any logarithmic structure on a scheme is open. -/
theorem isOpen_trivialLocus (L : X.LogStructure) : IsOpen L.trivialLocus :=
  isOpen_iff_forall_mem_open.mpr fun _ ⟨V, hxV, hV⟩ ↦
    ⟨V, fun _ hyV ↦ ⟨V, hyV, hV⟩, V.isOpen, hxV⟩
/-- The trivial locus of `Scheme.LogStructure.trivial X` is `Set.univ`. -/
@[simp] theorem trivialLocus_trivial (X : Scheme.{u}) :
    (trivial X).trivialLocus = (Set.univ : Set X) :=
  Set.eq_univ_of_forall fun x ↦
    ⟨⊤, Opens.mem_top x, fun (s : (X.structureMonoidPresheaf.obj (op ⊤))ˣ) ↦ s.isUnit⟩
/-- Along an open immersion `j : U ⟶ X`, `Set.range j ⊆ (compactifying j).trivialLocus`. -/
theorem range_subset_trivialLocus_compactifying {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] : Set.range j ⊆ (compactifying j).trivialLocus := by
  rintro _ ⟨u, rfl⟩; refine ⟨j.opensRange, ⟨u, rfl⟩, fun s ↦ ?_⟩
  have hiso : IsIso (j.app j.opensRange) := j.isIso_app j.opensRange le_rfl
  let e := asIso (j.app j.opensRange); have hback := s.2.map e.inv.hom.toMonoidHom
  have hid : e.inv.hom (e.hom.hom s.1) = s.1 := by
    change (e.hom ≫ e.inv).hom s.1 = s.1; rw [e.hom_inv_id]; rfl
  change IsUnit (e.inv.hom (e.hom.hom s.1)) at hback; rwa [hid] at hback

/-- Presheaf on `Spec (.of K)` (`[Field K]`) sending `U ↦ (↥U → HollowLogMonoid K r)`. -/
abbrev hollowSpecPresheaf (K : Type u) [Field K] (r : ℕ) :
    TopCat.Presheaf CommMonCat.{u} (Spec (.of K)).toTopCat where
  obj U := CommMonCat.of (↥U.unop → HollowLogMonoid K r)
  map f := CommMonCat.ofHom
    { toFun := fun s x ↦ s ⟨x.1, f.unop.le x.2⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl }

/-- Sheaf property of `Scheme.LogStructure.hollowSpecPresheaf K r` on `Spec (.of K)`. -/
theorem isSheaf_hollowSpecPresheaf (K : Type u) [Field K] (r : ℕ) :
    (hollowSpecPresheaf K r).IsSheaf := by
  have hind : ((Spec (.of K)).toTopCat).str = ⊤ := by
    ext s; rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp [isOpen_empty]
    · have huniv : s = Set.univ := Set.eq_univ_of_forall fun y ↦
        @Subsingleton.elim (PrimeSpectrum K) inferInstance x y ▸ hx
      rw [huniv]; simp [isOpen_univ]
  refine TopCat.Presheaf.isSheaf_of_isTerminal_of_indiscrete hind _
    (@IsTerminal.ofUnique _ _ _ fun _ ↦ ⟨⟨CommMonCat.ofHom 1⟩, fun _ ↦ ?_⟩)
  apply CommMonCat.ext; intro _; funext ⟨_, hx⟩; exact False.elim hx

/-- Component morphism `(↥U → HollowLogMonoid K r) →* Γ(Spec (.of K), U)` on `Spec K`. -/
noncomputable def hollowSpecAppHom (K : Type u) [Field K] (r : ℕ)
    (U : (Spec (.of K)).Opensᵒᵖ) :
    (↥U.unop → HollowLogMonoid K r) →* Γ(Spec (.of K), U.unop) where
  toFun s := by
    classical
    exact if h : ((default : PrimeSpectrum K) : Spec (.of K)) ∈ U.unop then
      ((Spec (.of K)).presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op).hom
        ((Scheme.ΓSpecIso (.of K)).inv.hom (HollowLogMonoid.hollowLogHom K r (s ⟨_, h⟩)))
    else 1
  map_one' := by classical split_ifs <;> simp
  map_mul' _ _ := by classical split_ifs <;> simp

private theorem hollowSpecAppHom_of_mem (K : Type u) [Field K] (r : ℕ)
    {U : (Spec (.of K)).Opensᵒᵖ} (hU : ((default : PrimeSpectrum K) : Spec (.of K)) ∈ U.unop)
    (s : ↥U.unop → HollowLogMonoid K r) :
    hollowSpecAppHom K r U s =
      ((Spec (.of K)).presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op).hom
        ((Scheme.ΓSpecIso (.of K)).inv.hom (HollowLogMonoid.hollowLogHom K r
          (s ⟨((default : PrimeSpectrum K) : Spec (.of K)), hU⟩))) := by
  dsimp only [hollowSpecAppHom, MonoidHom.coe_mk, OneHom.coe_mk]; classical exact dite_eq_left hU

private theorem spec_field_eq_bot_of_notMem {K : Type u} [Field K] {V : (Spec (.of K)).Opens}
    (hV : ((default : PrimeSpectrum K) : Spec (.of K)) ∉ V) : V = ⊥ :=
  TopologicalSpace.Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    hV (@Subsingleton.elim (PrimeSpectrum K) inferInstance x default ▸ hx))

/-- The *hollow logarithmic structure* of virtual rank `r` on `Spec (.of K)` over any field `K`. -/
noncomputable abbrev hollowSpec (K : Type u) [Field K] (r : ℕ) : (Spec (.of K)).LogStructure where
  monoidSheaf := ⟨hollowSpecPresheaf K r, isSheaf_hollowSpecPresheaf K r⟩
  hom :=
    { app := fun U ↦ CommMonCat.ofHom (hollowSpecAppHom K r U)
      naturality := fun U V f ↦ CommMonCat.hom_ext (MonoidHom.ext fun
        (s : ↥U.unop → HollowLogMonoid K r) ↦ by
        change hollowSpecAppHom K r V (fun x ↦ s ⟨x.1, f.unop.le x.2⟩) =
          ((Spec (.of K)).presheaf.map f).hom (hollowSpecAppHom K r U s)
        by_cases hV : ((default : PrimeSpectrum K) : Spec (.of K)) ∈ V.unop
        · rw [hollowSpecAppHom_of_mem K r hV (fun x ↦ s ⟨x.1, f.unop.le x.2⟩),
            hollowSpecAppHom_of_mem K r (f.unop.le hV) s]
          change ((Spec (.of K)).presheaf.map (homOfLE le_top).op).hom _ =
            ((Spec (.of K)).presheaf.map (homOfLE le_top).op ≫
              (Spec (.of K)).presheaf.map f).hom _
          rw [← (Spec (.of K)).presheaf.map_comp]; rfl
        · have : Subsingleton Γ(Spec (.of K), V.unop) := by
            rw [spec_field_eq_bot_of_notMem hV]
            exact CommRingCat.subsingleton_of_isTerminal (Spec (.of K)).sheaf.isTerminalOfEmpty
          exact Subsingleton.elim _ _) }
  isLogStructure := fun U ↦ by
    by_cases hU : ((default : PrimeSpectrum K) : Spec (.of K)) ∈ U.unop
    · have htop : U.unop = ⊤ := TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun x ↦
        @Subsingleton.elim (PrimeSpectrum K) inferInstance default x ▸ hU)
      let eRing : K ≃+* Γ(Spec (.of K), U.unop) := ((Scheme.ΓSpecIso (.of K)).symm ≪≫
        ((Spec (.of K)).presheaf.mapIso
          (eqToIso (congrArg op htop.symm)))).commRingCatIsoToRingEquiv
      let eDom : (↥U.unop → HollowLogMonoid K r) ≃* HollowLogMonoid K r :=
        { toFun := fun s ↦ s ⟨((default : PrimeSpectrum K) : Spec (.of K)), hU⟩
          invFun := fun m _ ↦ m
          left_inv := fun s ↦ funext fun ⟨x, _⟩ ↦ congrArg s
            (Subtype.ext (@Subsingleton.elim (PrimeSpectrum K) inferInstance default x))
          right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
      have hhom : hollowSpecAppHom K r U =
          eRing.toMonoidHom.comp ((HollowLogMonoid.hollowLogHom K r).comp eDom.toMonoidHom) :=
        MonoidHom.ext fun s ↦ (hollowSpecAppHom_of_mem K r hU s).trans (by
          rw [show (homOfLE (le_top : U.unop ≤ ⊤)).op =
            (eqToIso (congrArg op htop.symm)).hom from Subsingleton.elim _ _]; rfl)
      change (hollowSpecAppHom K r U).IsLogStructure; rw [hhom]
      have h0 := (HollowLogMonoid.isLogStructure_hollowLogHom K r).comp_mulEquiv eDom
      exact ⟨fun u ↦ let ⟨m, hm⟩ := h0.exists_eq_unit (Units.map eRing.symm.toMonoidHom u)
        ⟨m, by simpa [MonoidHom.comp_apply] using congrArg eRing hm⟩,
        fun _ _ hm₁ hm₂ heq ↦ h0.injOn_isUnit
          (by simpa using hm₁.map eRing.symm.toMonoidHom)
          (by simpa using hm₂.map eRing.symm.toMonoidHom) (eRing.injective heq)⟩
    · have hbot := spec_field_eq_bot_of_notMem hU
      have hsubDom : Subsingleton (↥U.unop → HollowLogMonoid K r) :=
        ⟨fun _ _ ↦ funext fun ⟨_, hx⟩ ↦ False.elim (by rw [hbot] at hx; exact hx)⟩
      have hsubCod : Subsingleton Γ(Spec (.of K), U.unop) := by
        rw [hbot]
        exact CommRingCat.subsingleton_of_isTerminal (Spec (.of K)).sheaf.isTerminalOfEmpty
      exact ⟨fun _ ↦ ⟨1, @Subsingleton.elim _ hsubCod _ _⟩,
        fun _ _ _ _ _ ↦ @Subsingleton.elim _ hsubDom _ _⟩

/-- Global sections of `Scheme.LogStructure.hollowSpec K r` over `⊤` identify with
`HollowLogMonoid K r`. -/
noncomputable def hollowSpecTopSectionsEquiv (K : Type u) [Field K] (r : ℕ) :
    (hollowSpec K r).monoidSheaf.obj.obj (op ⊤) ≃* HollowLogMonoid K r :=
  { toFun := fun (s : ↥(⊤ : (Spec (.of K)).Opens) → HollowLogMonoid K r) ↦
      s ⟨((default : PrimeSpectrum K) : Spec (.of K)), _root_.trivial⟩
    invFun := fun m (_ : ↥(⊤ : (Spec (.of K)).Opens)) ↦ m
    left_inv := fun s ↦ funext fun ⟨x, _⟩ ↦ congrArg s
      (Subtype.ext (@Subsingleton.elim (PrimeSpectrum K) inferInstance default x))
    right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
end LogStructure
end Scheme

/-- A *logarithmic scheme* `(X, ℳ_X)`: a scheme `base` with a Kato `logStructure`. -/
structure LogScheme where
  /-- The underlying scheme `X`. -/
  base : Scheme.{u}
  /-- The Kato logarithmic structure `ℳ_X` on `base`. -/
  logStructure : base.LogStructure

namespace LogScheme
private theorem presheafHom_ext {Y : TopCat.{u}} {F G : TopCat.Presheaf CommMonCat.{u} Y}
    {φ ψ : F ⟶ G} (h : ∀ U (s : F.obj U), φ.app U s = ψ.app U s) : φ = ψ :=
  NatTrans.ext (funext fun U ↦ CommMonCat.hom_ext (MonoidHom.ext (h U)))

/-- Underlying presheaf of commutative monoids `ℳ_S` of `S`. -/
abbrev monoidPresheaf (S : LogScheme.{u}) : TopCat.Presheaf CommMonCat.{u} S.base.toTopCat :=
  S.logStructure.monoidSheaf.obj
/-- Equip a scheme `X` with its trivial logarithmic structure `𝒪_Xˣ ↪ 𝒪_X`. -/
noncomputable abbrev trivial (X : Scheme.{u}) : LogScheme.{u} :=
  ⟨X, Scheme.LogStructure.trivial X⟩
/-- Definitional unfolding of `LogScheme.trivial`. -/
theorem trivial_def (X : Scheme.{u}) : trivial X = ⟨X, Scheme.LogStructure.trivial X⟩ := rfl
@[simp] theorem trivial_base (X : Scheme.{u}) : (trivial X).base = X := rfl
/-- Equip a scheme `X` with its full logarithmic structure `𝒪_X ⟶ 𝒪_X`. -/
noncomputable abbrev full (X : Scheme.{u}) : LogScheme.{u} := ⟨X, Scheme.LogStructure.full X⟩
/-- Definitional unfolding of `LogScheme.full`. -/
theorem full_def (X : Scheme.{u}) : full X = ⟨X, Scheme.LogStructure.full X⟩ := rfl
@[simp] theorem full_base (X : Scheme.{u}) : (full X).base = X := rfl
/-- The *divisorial (compactifying) logarithmic scheme* `(X, j_* 𝒪_Uˣ ∩ 𝒪_X)`. -/
noncomputable def divisorial {U X : Scheme.{u}} (j : U ⟶ X) : LogScheme.{u} :=
  ⟨X, Scheme.LogStructure.compactifying j⟩
/-- Definitional unfolding of `LogScheme.divisorial`. -/
theorem divisorial_def {U X : Scheme.{u}} (j : U ⟶ X) :
    divisorial j = ⟨X, Scheme.LogStructure.compactifying j⟩ := rfl
@[simp] theorem divisorial_base {U X : Scheme.{u}} (j : U ⟶ X) : (divisorial j).base = X := rfl
/-- The *hollow logarithmic point* `(Spec K, HollowLogMonoid K r)` of virtual rank `r`. -/
noncomputable abbrev hollowSpec (K : Type u) [Field K] (r : ℕ) : LogScheme.{u} :=
  ⟨Spec (.of K), Scheme.LogStructure.hollowSpec K r⟩
/-- Definitional unfolding of `LogScheme.hollowSpec`. -/
theorem hollowSpec_def (K : Type u) [Field K] (r : ℕ) :
    hollowSpec K r = ⟨Spec (.of K), Scheme.LogStructure.hollowSpec K r⟩ := rfl
@[simp] theorem hollowSpec_base (K : Type u) [Field K] (r : ℕ) :
    (hollowSpec K r).base = Spec (.of K) := rfl

/-- A morphism `S ⟶ T` of logarithmic schemes: `baseHom : S.base ⟶ T.base` with `logMap`. -/
structure Hom (S T : LogScheme.{u}) where
  /-- The underlying morphism of schemes. -/
  baseHom : S.base ⟶ T.base
  /-- The contravariant morphism of logarithmic monoid sheaves `ℳ_T ⟶ baseHom_* ℳ_S`. -/
  logMap : T.monoidPresheaf ⟶
    (TopCat.Presheaf.pushforward CommMonCat.{u} baseHom.base).obj S.monoidPresheaf
  /-- Compatibility of `logMap` with the structure morphisms `hom` and `baseHom.c`. -/
  comm : logMap ≫
      (TopCat.Presheaf.pushforward CommMonCat.{u} baseHom.base).map S.logStructure.hom =
    T.logStructure.hom ≫ Scheme.structureMonoidMap baseHom

/-- Extensionality for `LogScheme.Hom`. -/
@[ext (iff := false)]
theorem Hom.ext {S T : LogScheme.{u}} {f g : Hom S T} (hb : f.baseHom = g.baseHom)
    (hl : ∀ U : T.base.Opensᵒᵖ,
      f.logMap.app U ≫ S.monoidPresheaf.map (eqToHom (by rw [hb])).op = g.logMap.app U) :
    f = g := by
  rcases f with ⟨fb, fl, _⟩; rcases g with ⟨gb, gl, _⟩; dsimp at hb; subst hb
  have hfl : fl = gl := NatTrans.ext (funext fun U ↦ by
    have hU := hl U
    have hmap : S.monoidPresheaf.map (eqToHom (rfl :
        (Opens.map fb.base).obj U.unop = (Opens.map fb.base).obj U.unop)).op =
        𝟙 (((TopCat.Presheaf.pushforward CommMonCat.{u} fb.base).obj S.monoidPresheaf).obj U) :=
      S.monoidPresheaf.map_id _
    change fl.app U ≫ S.monoidPresheaf.map _ = gl.app U at hU; rwa [hmap, Category.comp_id] at hU)
  subst hfl; rfl

/-- The identity morphism on a logarithmic scheme `S`. -/
def Hom.id (S : LogScheme.{u}) : Hom S S where
  baseHom := 𝟙 S.base; logMap := 𝟙 S.monoidPresheaf
  comm := NatTrans.ext (funext fun U ↦ CommMonCat.hom_ext (MonoidHom.ext fun s ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Scheme.structureMonoidMap_id S.base) U)
      ((S.logStructure.hom.app U).hom s)).symm))

/-- Composition of morphisms of logarithmic schemes. -/
def Hom.comp {R S T : LogScheme.{u}} (f : Hom R S) (g : Hom S T) : Hom R T where
  baseHom := f.baseHom ≫ g.baseHom
  logMap := g.logMap ≫ (TopCat.Presheaf.pushforward CommMonCat.{u} g.baseHom.base).map f.logMap
  comm := NatTrans.ext (funext fun U ↦ CommMonCat.hom_ext (MonoidHom.ext fun s ↦ by
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app g.comm U) s
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app f.comm
      (op ((Opens.map g.baseHom.base).obj U.unop))) (g.logMap.app U s)
    have h3 := ConcreteCategory.congr_hom (NatTrans.congr_app
      (Scheme.structureMonoidMap_comp f.baseHom g.baseHom) U) ((T.logStructure.hom.app U).hom s)
    change ((TopCat.Presheaf.pushforward CommMonCat.{u} f.baseHom.base).map R.logStructure.hom
      |>.app (op ((Opens.map g.baseHom.base).obj U.unop))) (f.logMap.app _ (g.logMap.app U s)) =
      ((Scheme.structureMonoidMap f.baseHom).app _) ((S.logStructure.hom.app _).hom
        (g.logMap.app U s)) at h2
    exact h2.trans
      ((congrArg ((Scheme.structureMonoidMap f.baseHom).app _).hom h1).trans h3.symm)))

/-- Category instance on `LogScheme.{u}`. -/
instance instCategory : Category LogScheme.{u} where
  Hom := Hom; id := Hom.id; comp := Hom.comp
  id_comp {X _} f := Hom.ext (Category.id_comp f.baseHom) fun U ↦ by
    have h1 : ∀ {A B : X.base.Opens} (hp : A = B) {C : CommMonCat.{u}}
        (φ : C ⟶ X.monoidPresheaf.obj (op B)) (ψ : C ⟶ X.monoidPresheaf.obj (op A)),
        HEq φ ψ → φ ≫ X.monoidPresheaf.map (eqToHom hp).op = ψ := by
      rintro A B rfl C φ ψ h'
      rw [eq_of_heq h', eqToHom_refl, op_id, X.monoidPresheaf.map_id, Category.comp_id]
    exact h1 _ _ _ (by
      change HEq (f.logMap.app U ≫ 𝟙 _) _; exact heq_of_eq (Category.comp_id _))
  comp_id {X _} f := Hom.ext (Category.comp_id f.baseHom) fun U ↦ by
    have h1 : ∀ {A B : X.base.Opens} (hp : A = B) {C : CommMonCat.{u}}
        (φ : C ⟶ X.monoidPresheaf.obj (op B)) (ψ : C ⟶ X.monoidPresheaf.obj (op A)),
        HEq φ ψ → φ ≫ X.monoidPresheaf.map (eqToHom hp).op = ψ := by
      rintro A B rfl C φ ψ h'
      rw [eq_of_heq h', eqToHom_refl, op_id, X.monoidPresheaf.map_id, Category.comp_id]
    exact h1 _ _ _ (by
      change HEq (𝟙 _ ≫ f.logMap.app U) _; exact heq_of_eq (Category.id_comp _))
  assoc {W _ _ _} f g h := Hom.ext (Category.assoc f.baseHom g.baseHom h.baseHom) fun U ↦ by
    have h1 : ∀ {A B : W.base.Opens} (hp : A = B) {C : CommMonCat.{u}}
        (φ : C ⟶ W.monoidPresheaf.obj (op B)) (ψ : C ⟶ W.monoidPresheaf.obj (op A)),
        HEq φ ψ → φ ≫ W.monoidPresheaf.map (eqToHom hp).op = ψ := by
      rintro A B rfl C φ ψ h'
      rw [eq_of_heq h', eqToHom_refl, op_id, W.monoidPresheaf.map_id, Category.comp_id]
    exact h1 _ _ _ (by
      change HEq (h.logMap.app U ≫ (g.logMap.app _ ≫ f.logMap.app _))
        ((h.logMap.app U ≫ g.logMap.app _) ≫ f.logMap.app _)
      exact heq_of_eq (Category.assoc _ _ _).symm)

/-- Categorical extensionality for morphisms `f g : S ⟶ T` in `LogScheme`. -/
@[ext (iff := false)]
theorem Hom.ext' {S T : LogScheme.{u}} {f g : S ⟶ T} (hb : f.baseHom = g.baseHom)
    (hl : ∀ U : T.base.Opensᵒᵖ,
      f.logMap.app U ≫ S.monoidPresheaf.map (eqToHom (by rw [hb])).op = g.logMap.app U) :
    f = g := Hom.ext hb hl
@[simp] theorem id_baseHom (S : LogScheme.{u}) : (𝟙 S : S ⟶ S).baseHom = 𝟙 S.base := rfl
@[simp] theorem id_logMap (S : LogScheme.{u}) :
    (𝟙 S : S ⟶ S).logMap = 𝟙 S.monoidPresheaf := rfl
@[simp] theorem comp_baseHom {R S T : LogScheme.{u}} (f : R ⟶ S) (g : S ⟶ T) :
    (f ≫ g).baseHom = f.baseHom ≫ g.baseHom := rfl

/-- Forgetful functor `LogScheme ⥤ Scheme` forgetting the logarithmic structure. -/
def forget : LogScheme.{u} ⥤ Scheme.{u} where obj S := S.base; map f := f.baseHom
@[simp] theorem forget_obj (S : LogScheme.{u}) : forget.obj S = S.base := rfl
@[simp] theorem forget_map {S T : LogScheme.{u}} (f : S ⟶ T) : forget.map f = f.baseHom := rfl

/-- Lift a scheme morphism `f : S.base ⟶ Y` to `S ⟶ trivial Y` via unit-group inversion. -/
noncomputable abbrev homToTrivialOfBase (S : LogScheme.{u}) {Y : Scheme.{u}} (f : S.base ⟶ Y) :
    S ⟶ trivial Y where
  baseHom := f
  logMap :=
    { app := fun U ↦ CommMonCat.ofHom
        { toFun := fun (v : (Y.structureMonoidPresheaf.obj U)ˣ) ↦
            ((S.logStructure.unitsEquiv (op ((Opens.map f.base).obj U.unop))).symm
              (Units.map ((Scheme.structureMonoidMap f).app U).hom v) :
                S.monoidPresheaf.obj (op ((Opens.map f.base).obj U.unop)))
          map_one' := by
            have h1 : Units.map ((Scheme.structureMonoidMap f).app U).hom
                (1 : (Y.structureMonoidPresheaf.obj U)ˣ) = 1 := map_one _
            rw [h1, map_one, Units.val_one]
          map_mul' := fun a b ↦ by
            have hmul : Units.map ((Scheme.structureMonoidMap f).app U).hom (a * b) =
                Units.map ((Scheme.structureMonoidMap f).app U).hom a *
                  Units.map ((Scheme.structureMonoidMap f).app U).hom b := map_mul _ _ _
            rw [hmul, map_mul, Units.val_mul] }
      naturality := fun U V i ↦ CommMonCat.hom_ext (MonoidHom.ext fun
          (v : (Y.structureMonoidPresheaf.obj U)ˣ) ↦ by
        let U' := op ((Opens.map f.base).obj U.unop)
        let V' := op ((Opens.map f.base).obj V.unop)
        let i' := ((Opens.map f.base).map i.unop).op
        let wU := Units.map ((Scheme.structureMonoidMap f).app U).hom v
        symm; apply S.logStructure.eq_unitsEquiv_symm_of_hom_eq V'
        exact (ConcreteCategory.congr_hom (S.logStructure.hom.naturality i') _).trans
          ((congrArg (S.base.structureMonoidPresheaf.map i').hom
            (S.logStructure.map_unitsEquiv_symm U' wU)).trans
            (ConcreteCategory.congr_hom ((Scheme.structureMonoidMap f).naturality i) v.1).symm)) }
  comm := NatTrans.ext (funext fun U ↦ CommMonCat.hom_ext (MonoidHom.ext fun
    (v : (Y.structureMonoidPresheaf.obj U)ˣ) ↦
      S.logStructure.map_unitsEquiv_symm (op ((Opens.map f.base).obj U.unop))
        (Units.map ((Scheme.structureMonoidMap f).app U).hom v)))

/-- Every morphism `g : S ⟶ trivial Y` is determined by its underlying `g.baseHom`. -/
theorem homToTrivialOfBase_baseHom_eq {S : LogScheme.{u}} {Y : Scheme.{u}}
    (g : S ⟶ trivial Y) : homToTrivialOfBase S g.baseHom = g :=
  Hom.ext' rfl fun U ↦ CommMonCat.hom_ext (MonoidHom.ext fun (v :
      (Y.structureMonoidPresheaf.obj U)ˣ) ↦ by
    have hid := ConcreteCategory.congr_hom
      (S.monoidPresheaf.map_id (op ((Opens.map g.baseHom.base).obj U.unop)))
      ((homToTrivialOfBase S g.baseHom).logMap.app U v)
    exact hid.trans (S.logStructure.eq_unitsEquiv_symm_of_hom_eq _
      (ConcreteCategory.congr_hom (NatTrans.congr_app g.comm U) v)).symm)

/-- Universal bijection `(S ⟶ trivial Y) ≃ (S.base ⟶ Y)` via unit-group inversion. -/
noncomputable abbrev forgetTrivialHomEquiv (S : LogScheme.{u}) (Y : Scheme.{u}) :
    (S ⟶ trivial Y) ≃ (S.base ⟶ Y) where
  toFun g := g.baseHom; invFun f := homToTrivialOfBase S f
  left_inv := homToTrivialOfBase_baseHom_eq; right_inv _ := rfl
@[simp] theorem forgetTrivialHomEquiv_apply (S : LogScheme.{u}) (Y : Scheme.{u})
    (g : S ⟶ trivial Y) : forgetTrivialHomEquiv S Y g = g.baseHom := rfl
@[simp] theorem forgetTrivialHomEquiv_symm_baseHom (S : LogScheme.{u}) (Y : Scheme.{u})
    (f : S.base ⟶ Y) : ((forgetTrivialHomEquiv S Y).symm f).baseHom = f := rfl

/-- Canonical morphism `S ⟶ trivial S.base` over `𝟙 S.base`. -/
noncomputable abbrev toTrivial (S : LogScheme.{u}) : S ⟶ trivial S.base :=
  (forgetTrivialHomEquiv S S.base).symm (𝟙 S.base)
@[simp] theorem toTrivial_baseHom (S : LogScheme.{u}) : (toTrivial S).baseHom = 𝟙 S.base := rfl

/-- Functor `Scheme ⥤ LogScheme` equipping each scheme with its trivial logarithmic structure. -/
noncomputable abbrev trivialFunctor : Scheme.{u} ⥤ LogScheme.{u} where
  obj := trivial; map {X Y} f := (forgetTrivialHomEquiv (trivial X) Y).symm f
  map_id X := (forgetTrivialHomEquiv (trivial X) X).injective rfl
  map_comp {X _ Z} _ _ := (forgetTrivialHomEquiv (trivial X) Z).injective rfl
@[simp] theorem trivialFunctor_obj (X : Scheme.{u}) : trivialFunctor.obj X = trivial X := rfl
@[simp] theorem trivialFunctor_map_baseHom {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (trivialFunctor.map f).baseHom = f := rfl

/-- `LogScheme.trivialFunctor` is fully faithful. -/
noncomputable def fullyFaithfulTrivialFunctor : trivialFunctor.{u}.FullyFaithful where
  preimage g := g.baseHom; preimage_map _ := rfl
  map_preimage g := (forgetTrivialHomEquiv (trivial _) _).symm_apply_apply g
instance instFullTrivialFunctor : trivialFunctor.{u}.Full := fullyFaithfulTrivialFunctor.full
instance instFaithfulTrivialFunctor : trivialFunctor.{u}.Faithful :=
  fullyFaithfulTrivialFunctor.faithful

/-- A morphism `f : S ⟶ T` is *strict* if `S.logStructure` is the pullback of `T.logStructure`. -/
def Hom.IsStrict {S T : LogScheme.{u}} (f : S ⟶ T) : Prop :=
  ∀ (N : S.base.LogStructure) (ψ : T.monoidPresheaf ⟶
      (TopCat.Presheaf.pushforward CommMonCat.{u} f.baseHom.base).obj N.monoidSheaf.obj),
    ψ ≫ (TopCat.Presheaf.pushforward CommMonCat.{u} f.baseHom.base).map N.hom =
      T.logStructure.hom ≫ Scheme.structureMonoidMap f.baseHom →
    ∃! h : S.monoidPresheaf ⟶ N.monoidSheaf.obj, h ≫ N.hom = S.logStructure.hom ∧
      f.logMap ≫ (TopCat.Presheaf.pushforward CommMonCat.{u} f.baseHom.base).map h = ψ
/-- Definitional unfolding of `LogScheme.Hom.IsStrict`. -/
theorem Hom.isStrict_def {S T : LogScheme.{u}} (f : S ⟶ T) :
    f.IsStrict = ∀ (N : S.base.LogStructure) (ψ : T.monoidPresheaf ⟶
        (TopCat.Presheaf.pushforward CommMonCat.{u} f.baseHom.base).obj N.monoidSheaf.obj),
      ψ ≫ (TopCat.Presheaf.pushforward CommMonCat.{u} f.baseHom.base).map N.hom =
        T.logStructure.hom ≫ Scheme.structureMonoidMap f.baseHom →
      ∃! h : S.monoidPresheaf ⟶ N.monoidSheaf.obj, h ≫ N.hom = S.logStructure.hom ∧
        f.logMap ≫ (TopCat.Presheaf.pushforward CommMonCat.{u} f.baseHom.base).map h = ψ := rfl
@[grind =] theorem Hom.isStrict_iff {S T : LogScheme.{u}} (f : S ⟶ T) :
    f.IsStrict ↔ ∀ (N : S.base.LogStructure) (ψ : T.monoidPresheaf ⟶
        (TopCat.Presheaf.pushforward CommMonCat.{u} f.baseHom.base).obj N.monoidSheaf.obj),
      ψ ≫ (TopCat.Presheaf.pushforward CommMonCat.{u} f.baseHom.base).map N.hom =
        T.logStructure.hom ≫ Scheme.structureMonoidMap f.baseHom →
      ∃! h : S.monoidPresheaf ⟶ N.monoidSheaf.obj, h ≫ N.hom = S.logStructure.hom ∧
        f.logMap ≫ (TopCat.Presheaf.pushforward CommMonCat.{u} f.baseHom.base).map h = ψ :=
  Iff.rfl

/-- Every identity morphism of a logarithmic scheme is strict. -/
theorem Hom.isStrict_id (S : LogScheme.{u}) : (𝟙 S : S ⟶ S).IsStrict := fun _ ψ hψ ↦
  ⟨ψ, ⟨presheafHom_ext fun U s ↦
      (ConcreteCategory.congr_hom (NatTrans.congr_app hψ U) s).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (Scheme.structureMonoidMap_id S.base) U)
          ((S.logStructure.hom.app U).hom s)), by ext; rfl⟩,
    fun _ ⟨_, hh'⟩ ↦ presheafHom_ext fun U s ↦
      ConcreteCategory.congr_hom (NatTrans.congr_app hh' U) s⟩

/-- Compositions of strict morphisms of logarithmic schemes are strict. -/
theorem Hom.IsStrict.comp {R S T : LogScheme.{u}} {f : R ⟶ S} {g : S ⟶ T}
    (hf : f.IsStrict) (hg : g.IsStrict) : (f ≫ g).IsStrict := by
  intro N ψ hψ; let fN : S.base.LogStructure := Scheme.LogStructure.directImage f.baseHom N
  let ψ' : T.monoidPresheaf ⟶
      (TopCat.Presheaf.pushforward CommMonCat.{u} g.baseHom.base).obj fN.monoidSheaf.obj :=
    { app := fun U ↦ CommMonCat.ofHom
        { toFun := fun s ↦ ⟨((ψ.app U s : N.monoidSheaf.obj.obj _),
            (Scheme.structureMonoidMap g.baseHom).app U ((T.logStructure.hom.app U).hom s)),
            (ConcreteCategory.congr_hom (NatTrans.congr_app hψ U) s).trans
              (ConcreteCategory.congr_hom (NatTrans.congr_app
                (Scheme.structureMonoidMap_comp f.baseHom g.baseHom) U)
                ((T.logStructure.hom.app U).hom s))⟩
          map_one' := Subtype.ext (Prod.ext (map_one _) (by dsimp; rw [map_one, map_one]))
          map_mul' := fun _ _ ↦
            Subtype.ext (Prod.ext (map_mul _ _ _) (by dsimp; rw [map_mul, map_mul])) }
      naturality := fun U V e ↦ CommMonCat.hom_ext (MonoidHom.ext fun s ↦ Subtype.ext (Prod.ext
        (ConcreteCategory.congr_hom (ψ.naturality e) s)
        ((congrArg ((Scheme.structureMonoidMap g.baseHom).app V).hom
          (ConcreteCategory.congr_hom (T.logStructure.hom.naturality e) s)).trans
          (ConcreteCategory.congr_hom ((Scheme.structureMonoidMap g.baseHom).naturality e) _)))) }
  obtain ⟨k, ⟨hkα, hkg⟩, hk_uniq⟩ := hg fN ψ' (by ext; rfl)
  let k₁ : S.monoidPresheaf ⟶
      (TopCat.Presheaf.pushforward CommMonCat.{u} f.baseHom.base).obj N.monoidSheaf.obj :=
    { app := fun V ↦ CommMonCat.ofHom
        { toFun := fun s ↦ (k.app V s).1.1
          map_one' := congrArg (fun p ↦ p.1.1) (map_one (k.app V).hom)
          map_mul' := fun a b ↦ congrArg (fun p ↦ p.1.1) (map_mul (k.app V).hom a b) }
      naturality := fun _ _ e ↦ CommMonCat.hom_ext (MonoidHom.ext fun s ↦
        congrArg (fun p ↦ p.1.1) (ConcreteCategory.congr_hom (k.naturality e) s)) }
  obtain ⟨h, ⟨hhα, hhf⟩, hh_uniq⟩ := hf N k₁
    (presheafHom_ext fun V s ↦ (k.app V s).2.trans
      (congrArg ((Scheme.structureMonoidMap f.baseHom).app V).hom
        (ConcreteCategory.congr_hom (NatTrans.congr_app hkα V) s)))
  refine ⟨h, ⟨hhα, presheafHom_ext fun U s ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app hhf
      (op ((Opens.map g.baseHom.base).obj U.unop))) (g.logMap.app U s)).trans
      (congrArg (fun p ↦ p.1.1) (ConcreteCategory.congr_hom (NatTrans.congr_app hkg U) s))⟩,
    fun h' ⟨hh'α, hh'fg⟩ ↦ ?_⟩
  let k' : S.monoidPresheaf ⟶ fN.monoidSheaf.obj :=
    { app := fun V ↦ CommMonCat.ofHom
        { toFun := fun s ↦ ⟨((f.logMap ≫
            (TopCat.Presheaf.pushforward CommMonCat.{u} f.baseHom.base).map h').app V s,
            (S.logStructure.hom.app V).hom s),
            (ConcreteCategory.congr_hom (NatTrans.congr_app hh'α
              (op ((Opens.map f.baseHom.base).obj V.unop))) (f.logMap.app V s)).trans
              (ConcreteCategory.congr_hom (NatTrans.congr_app f.comm V) s)⟩
          map_one' := Subtype.ext (Prod.ext (map_one _) (map_one _))
          map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext (map_mul _ _ _) (map_mul _ _ _)) }
      naturality := fun _ _ e ↦ CommMonCat.hom_ext (MonoidHom.ext fun s ↦ Subtype.ext (Prod.ext
        (ConcreteCategory.congr_hom ((f.logMap ≫
          (TopCat.Presheaf.pushforward CommMonCat.{u} f.baseHom.base).map h').naturality e) s)
        (ConcreteCategory.congr_hom (S.logStructure.hom.naturality e) s))) }
  have hk'eq : k' = k := hk_uniq k' ⟨by ext; rfl,
    presheafHom_ext fun U s ↦ Subtype.ext (Prod.ext
      (ConcreteCategory.congr_hom (NatTrans.congr_app hh'fg U) s)
      (ConcreteCategory.congr_hom (NatTrans.congr_app g.comm U) s))⟩
  exact hh_uniq h' ⟨hh'α, presheafHom_ext fun V s ↦
    congrArg (fun p ↦ p.1.1) (ConcreteCategory.congr_hom (NatTrans.congr_app hk'eq V) s)⟩

private theorem iso_opens_cancel {S T : LogScheme.{u}} (e : S ≅ T) (U : S.base.Opens) :
    U = (Opens.map e.hom.baseHom.base).obj ((Opens.map e.inv.baseHom.base).obj U) := by
  have htop : e.inv.baseHom.base ∘ e.hom.baseHom.base = _root_.id :=
    congrArg (fun k : S.base.toTopCat ⟶ S.base.toTopCat ↦ ⇑k)
      (congrArg (fun k : S.base ⟶ S.base ↦ k.base) (congrArg Hom.baseHom e.hom_inv_id))
  ext x; exact iff_of_eq (congrArg (· ∈ U) (congrFun htop x)).symm

private theorem iso_logMap_cancel {S T : LogScheme.{u}} (e : S ≅ T) (U : S.base.Opensᵒᵖ)
    (s : S.monoidPresheaf.obj U) :
    S.monoidPresheaf.map (eqToHom (iso_opens_cancel e U.unop)).op
      (e.hom.logMap.app (op ((Opens.map e.inv.baseHom.base).obj U.unop))
        (e.inv.logMap.app U s)) = s := by
  have haux : ∀ {a : S ⟶ S} (ha : a = 𝟙 S)
      (hU : U.unop = (Opens.map a.baseHom.base).obj U.unop),
      S.monoidPresheaf.map (eqToHom hU).op (a.logMap.app U s) = s := fun {a} ha hU ↦ by
    subst ha; rw [show (eqToHom hU).op = 𝟙 U from rfl]
    exact ConcreteCategory.congr_hom (S.monoidPresheaf.map_id U) s
  exact haux e.hom_inv_id (iso_opens_cancel e U.unop)

/-- Every isomorphism in `LogScheme` is strict. -/
theorem Hom.IsStrict.of_isIso {S T : LogScheme.{u}} (f : S ⟶ T) [IsIso f] : f.IsStrict := by
  intro N ψ hψ; let e : S ≅ T := asIso f; let g : T ⟶ S := e.inv
  have hsm_fg : ∀ (U : S.base.Opensᵒᵖ) (s : S.base.structureMonoidPresheaf.obj U),
      S.base.structureMonoidPresheaf.map (eqToHom (iso_opens_cancel e U.unop)).op
        (((Scheme.structureMonoidMap f.baseHom).app (op ((Opens.map g.baseHom.base).obj U.unop)))
          (((Scheme.structureMonoidMap g.baseHom).app U) s)) = s := fun U s ↦ by
    have haux : ∀ {a : S.base ⟶ S.base} (ha : a = 𝟙 S.base)
        (hU : U.unop = (Opens.map a.base).obj U.unop),
        S.base.structureMonoidPresheaf.map (eqToHom hU).op
          ((Scheme.structureMonoidMap a).app U s) = s := fun {a} ha hU ↦ by
      subst ha; rw [show (eqToHom hU).op = 𝟙 U from rfl]
      change (S.base.structureMonoidPresheaf.map (𝟙 U))
        ((Scheme.structureMonoidMap (𝟙 S.base)).app U s) = s
      rw [Scheme.structureMonoidMap_id]
      exact ConcreteCategory.congr_hom (S.base.structureMonoidPresheaf.map_id U) s
    exact (congrArg (S.base.structureMonoidPresheaf.map (eqToHom (iso_opens_cancel e U.unop)).op)
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (Scheme.structureMonoidMap_comp f.baseHom g.baseHom) U) s).symm).trans
      (haux (congrArg Hom.baseHom e.hom_inv_id) (iso_opens_cancel e U.unop))
  let h : S.monoidPresheaf ⟶ N.monoidSheaf.obj :=
    { app := fun U ↦ g.logMap.app U ≫ ψ.app (op ((Opens.map g.baseHom.base).obj U.unop)) ≫
        N.monoidSheaf.obj.map (eqToHom (iso_opens_cancel e U.unop)).op
      naturality := fun U V i ↦ by
        rw [Category.assoc, Category.assoc, ← Category.assoc (S.monoidPresheaf.map i),
          g.logMap.naturality i, Category.assoc]; congr 1; rw [← Category.assoc]
        have hnatψ : ((TopCat.Presheaf.pushforward CommMonCat.{u} g.baseHom.base).obj
              T.monoidPresheaf).map i ≫ ψ.app (op ((Opens.map g.baseHom.base).obj V.unop)) =
            ψ.app (op ((Opens.map g.baseHom.base).obj U.unop)) ≫ N.monoidSheaf.obj.map
              ((Opens.map f.baseHom.base).map ((Opens.map g.baseHom.base).map i.unop)).op :=
          ψ.naturality ((Opens.map g.baseHom.base).map i.unop).op
        rw [hnatψ, Category.assoc]; congr 1
        rw [← N.monoidSheaf.obj.map_comp, ← N.monoidSheaf.obj.map_comp]
        exact congrArg N.monoidSheaf.obj.map (Subsingleton.elim _ _) }
  refine ⟨h, ⟨presheafHom_ext fun U s ↦ ?_, presheafHom_ext fun V s ↦ ?_⟩,
    fun h' ⟨_, hh'f⟩ ↦ presheafHom_ext fun U s ↦ ?_⟩
  · exact (ConcreteCategory.congr_hom (N.hom.naturality (eqToHom (iso_opens_cancel e U.unop)).op)
      (ψ.app (op ((Opens.map g.baseHom.base).obj U.unop)) (g.logMap.app U s))).trans
      ((congrArg (S.base.structureMonoidPresheaf.map (eqToHom (iso_opens_cancel e U.unop)).op)
        ((ConcreteCategory.congr_hom (NatTrans.congr_app hψ _) (g.logMap.app U s)).trans
          (congrArg ((Scheme.structureMonoidMap f.baseHom).app _).hom
            (ConcreteCategory.congr_hom (NatTrans.congr_app g.comm U) s)))).trans
        (hsm_fg U ((S.logStructure.hom.app U).hom s)))
  · exact (congrArg (fun k ↦ N.monoidSheaf.obj.map k _) (Subsingleton.elim _ _)).trans
      ((ConcreteCategory.congr_hom (ψ.naturality (eqToHom (iso_opens_cancel e.symm V.unop)).op)
        (g.logMap.app (op ((Opens.map f.baseHom.base).obj V.unop)) (f.logMap.app V s))).symm.trans
        (congrArg (ψ.app V) (iso_logMap_cancel e.symm V s)))
  · exact (congrArg (h'.app U) (iso_logMap_cancel e U s).symm).trans
      ((ConcreteCategory.congr_hom (h'.naturality (eqToHom (iso_opens_cancel e U.unop)).op)
        (f.logMap.app _ (g.logMap.app U s))).trans
        (congrArg (N.monoidSheaf.obj.map (eqToHom (iso_opens_cancel e U.unop)).op)
          (ConcreteCategory.congr_hom (NatTrans.congr_app hh'f _) (g.logMap.app U s))))

/-- Every morphism between trivial logarithmic schemes is strict. -/
theorem Hom.isStrict_trivialFunctor_map {X Y : Scheme.{u}} (f₀ : X ⟶ Y) :
    (trivialFunctor.map f₀).IsStrict := by
  intro N ψ hψ
  let h : (trivial X).monoidPresheaf ⟶ N.monoidSheaf.obj := (toTrivial ⟨X, N⟩).logMap
  refine ⟨h, ⟨presheafHom_ext fun U (v : (X.structureMonoidPresheaf.obj U)ˣ) ↦
      N.map_unitsEquiv_symm U v,
    presheafHom_ext fun V (v : (Y.structureMonoidPresheaf.obj V)ˣ) ↦ ?_⟩,
    fun h' ⟨hh'α, _⟩ ↦
      presheafHom_ext fun U (v : (X.structureMonoidPresheaf.obj U)ˣ) ↦ ?_⟩
  · let V' := op ((Opens.map f₀.base).obj V.unop)
    let w := Units.map ((Scheme.structureMonoidMap f₀).app V).hom v
    have hlhs : (((trivialFunctor.map f₀).logMap ≫
        (TopCat.Presheaf.pushforward CommMonCat.{u} f₀.base).map h).app V).hom v =
        ((N.unitsEquiv V').symm w : N.monoidSheaf.obj.obj V') :=
      N.eq_unitsEquiv_symm_of_hom_eq V'
        ((ConcreteCategory.congr_hom (NatTrans.congr_app (toTrivial ⟨X, N⟩).comm V')
          (((trivialFunctor.map f₀).logMap.app V).hom v)).trans
          ((ConcreteCategory.congr_hom (NatTrans.congr_app (Scheme.structureMonoidMap_id X) V')
            (((Scheme.LogStructure.trivial X).hom.app V').hom
              (((trivialFunctor.map f₀).logMap.app V).hom v))).trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (trivialFunctor.map f₀).comm V) v)))
    exact hlhs.trans (N.eq_unitsEquiv_symm_of_hom_eq V'
      (ConcreteCategory.congr_hom (NatTrans.congr_app hψ V) v)).symm
  · have hrhs : (h.app U).hom v = ((N.unitsEquiv U).symm v : N.monoidSheaf.obj.obj U) :=
      N.eq_unitsEquiv_symm_of_hom_eq U
        ((ConcreteCategory.congr_hom (NatTrans.congr_app (toTrivial ⟨X, N⟩).comm U) v).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (Scheme.structureMonoidMap_id X) U) v.1))
    exact (N.eq_unitsEquiv_symm_of_hom_eq U
      (ConcreteCategory.congr_hom (NatTrans.congr_app hh'α U) v)).trans hrhs.symm

/-- **Non-strictness witness**: over any field `K` and `0 < r` (in particular `r = 1`),
`toTrivial (hollowSpec K r) : hollowSpec K r ⟶ trivial (Spec (.of K))` is **not** strict. -/
theorem Hom.not_isStrict_hollowSpec_toTrivial (K : Type u) [Field K] {r : ℕ} (hr : 0 < r) :
    ¬ (toTrivial (hollowSpec K r)).IsStrict := by
  intro hstrict; let T := trivial (Spec (.of K))
  obtain ⟨h, ⟨hhα, _⟩, _⟩ := hstrict T.logStructure (𝟙 T.monoidPresheaf)
    (presheafHom_ext fun U (s : ((Spec (.of K)).structureMonoidPresheaf.obj U)ˣ) ↦
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (Scheme.structureMonoidMap_id (Spec (.of K))) U) s.1).symm)
  let z : ↥(op (⊤ : (Spec (.of K)).Opens)).unop → HollowLogMonoid K r :=
    fun _ ↦ HollowLogMonoid.stdGen ⟨0, hr⟩
  have hz0 : Scheme.LogStructure.hollowSpecAppHom K r (op ⊤) z = 0 :=
    (Scheme.LogStructure.hollowSpecAppHom_of_mem K r (Opens.mem_top _) z).trans (by
      rw [HollowLogMonoid.hollowLogHom_stdGen, map_zero, map_zero]; rfl)
  have hunit : IsUnit (Scheme.LogStructure.hollowSpecAppHom K r (op ⊤) z) := by
    change IsUnit (((hollowSpec K r).logStructure.hom.app (op ⊤)).hom z)
    rw [← ConcreteCategory.congr_hom (NatTrans.congr_app hhα (op ⊤)) z]
    exact ((h.app (op ⊤) z : ((Spec (.of K)).structureMonoidPresheaf.obj (op ⊤))ˣ)).isUnit
  rw [hz0] at hunit
  have : Nontrivial Γ(Spec (.of K), (⊤ : (Spec (.of K)).Opens)) :=
    (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv.injective.nontrivial
  exact not_isUnit_zero hunit

/-- Equivalence `Additive Mˣ ≃+ AddUnits (Additive M)` for any monoid `M`. -/
def additiveUnitsEquivAddUnits (M : Type u) [Monoid M] :
    Additive Mˣ ≃+ AddUnits (Additive M) where
  toFun u := ⟨Additive.ofMul u.toMul.val, Additive.ofMul u.toMul.inv,
    congrArg Additive.ofMul u.toMul.val_inv, congrArg Additive.ofMul u.toMul.inv_val⟩
  invFun v := Additive.ofMul ⟨v.val.toMul, v.neg.toMul,
    congrArg Additive.toMul v.val_neg, congrArg Additive.toMul v.neg_val⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl

private theorem surjective_grothendieck_toCharacteristic (P : Type u) [AddCommMonoid P] :
    Function.Surjective (Algebra.GrothendieckAddGroup.map (AddCommMonoid.toCharacteristic P)) :=
  fun y ↦ by
    induction y using AddLocalization.ind with | _ q =>
    rcases q with ⟨q₁, q₂, -⟩
    obtain ⟨p₁, rfl⟩ := AddCommMonoid.toCharacteristic_surjective q₁
    obtain ⟨p₂, rfl⟩ := AddCommMonoid.toCharacteristic_surjective q₂
    refine ⟨Algebra.GrothendieckAddGroup.of p₁ - Algebra.GrothendieckAddGroup.of p₂, ?_⟩
    rw [addLocalization_mk_eq_of_sub_of, map_sub, Algebra.GrothendieckAddGroup.map_of,
      Algebra.GrothendieckAddGroup.map_of]

private theorem exact_addUnits_grothendieck_toCharacteristic (P : Type u) [AddCommMonoid P] :
    Function.Exact ((Algebra.GrothendieckAddGroup.of (M := P)).comp (AddUnits.coeHom P))
      (Algebra.GrothendieckAddGroup.map (AddCommMonoid.toCharacteristic P)) := by
  have hker : ∀ x : Algebra.GrothendieckAddGroup P,
      Algebra.GrothendieckAddGroup.map (AddCommMonoid.toCharacteristic P) x = 0 →
      x ∈ Set.range ((Algebra.GrothendieckAddGroup.of (M := P)).comp (AddUnits.coeHom P)) :=
    @AddLocalization.ind P _ ⊤ (fun x ↦
      Algebra.GrothendieckAddGroup.map (AddCommMonoid.toCharacteristic P) x = 0 →
      x ∈ Set.range ((Algebra.GrothendieckAddGroup.of (M := P)).comp (AddUnits.coeHom P)))
      fun p hmap0 ↦ by
        rcases p with ⟨p₁, p₂, _⟩; have hmk := addLocalization_mk_eq_of_sub_of p₁ p₂
        rw [hmk, map_sub, Algebra.GrothendieckAddGroup.map_of,
          Algebra.GrothendieckAddGroup.map_of, sub_eq_zero] at hmap0
        obtain ⟨⟨q, _⟩, hq⟩ := (AddLocalization.addMonoidOf
          (⊤ : AddSubmonoid (AddCommMonoid.CharacteristicMonoid P))).eq_iff_exists.mp hmap0
        obtain ⟨c, rfl⟩ := AddCommMonoid.toCharacteristic_surjective q
        change AddCommMonoid.toCharacteristic P c + AddCommMonoid.toCharacteristic P p₁ =
          AddCommMonoid.toCharacteristic P c + AddCommMonoid.toCharacteristic P p₂ at hq
        rw [← map_add, ← map_add, AddCommMonoid.toCharacteristic_eq_iff] at hq
        obtain ⟨u, hu⟩ := hq; refine ⟨-u, ?_⟩; rw [hmk]
        have hp : Algebra.GrothendieckAddGroup.of p₁ + Algebra.GrothendieckAddGroup.of (u : P) =
            Algebra.GrothendieckAddGroup.of p₂ :=
          add_left_cancel (a := Algebra.GrothendieckAddGroup.of c)
            (by rw [← add_assoc, ← map_add, ← map_add, hu, map_add])
        have hneg : Algebra.GrothendieckAddGroup.of ((-u : AddUnits P) : P) +
            Algebra.GrothendieckAddGroup.of (u : P) = 0 := by
          rw [← map_add, AddUnits.neg_add, map_zero]
        exact (eq_neg_of_add_eq_zero_left hneg).trans (by rw [← hp, sub_add_cancel_left])
  intro x; refine ⟨hker x, fun ⟨u, hu⟩ ↦ ?_⟩; rw [← hu]
  change Algebra.GrothendieckAddGroup.map (AddCommMonoid.toCharacteristic P)
    (Algebra.GrothendieckAddGroup.of (u : P)) = 0
  rw [Algebra.GrothendieckAddGroup.map_of, AddCommMonoid.toCharacteristic_addUnit, map_zero]

/-- A logarithmic scheme `S` is *integral* if `ℳ_S(U)` is cancellative on every open `U`. -/
def IsIntegral (S : LogScheme.{u}) : Prop :=
  ∀ U : S.base.Opensᵒᵖ, IsCancelMul (S.monoidPresheaf.obj U)
/-- Definitional unfolding of `LogScheme.IsIntegral`. -/
theorem isIntegral_def (S : LogScheme.{u}) :
    S.IsIntegral = ∀ U : S.base.Opensᵒᵖ, IsCancelMul (S.monoidPresheaf.obj U) := rfl
@[grind =] theorem isIntegral_iff (S : LogScheme.{u}) :
    S.IsIntegral ↔ ∀ U : S.base.Opensᵒᵖ, IsCancelMul (S.monoidPresheaf.obj U) := Iff.rfl
/-- Every trivial logarithmic scheme `LogScheme.trivial X` is integral. -/
theorem isIntegral_trivial (X : Scheme.{u}) : (trivial X).IsIntegral :=
  fun U ↦ inferInstanceAs (IsCancelMul (X.structureMonoidPresheaf.obj U)ˣ)
/-- Every hollow logarithmic point `LogScheme.hollowSpec K r` is integral. -/
theorem isIntegral_hollowSpec (K : Type u) [Field K] (r : ℕ) : (hollowSpec K r).IsIntegral :=
  fun U ↦ by change IsCancelMul (↥U.unop → HollowLogMonoid K r); infer_instance
/-- **Negative integrality witness**: `LogScheme.full (Spec (.of K))` is **not** integral. -/
theorem not_isIntegral_full_spec (K : Type u) [Field K] : ¬ (full (Spec (.of K))).IsIntegral := by
  intro h; have hc : IsCancelMul Γ(Spec (.of K), (⊤ : (Spec (.of K)).Opens)) := h (op ⊤)
  have : Nontrivial Γ(Spec (.of K), (⊤ : (Spec (.of K)).Opens)) :=
    (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv.injective.nontrivial
  exact one_ne_zero (@IsLeftCancelMul.mul_left_cancel _ _ hc.toIsLeftCancelMul 0 1 0 (by simp))

/-- Grothendieck group `(ℳ_S(U))^{\mathrm{gp}}` of additive logarithmic sections over `U`. -/
abbrev logGroup (S : LogScheme.{u}) (U : S.base.Opensᵒᵖ) : Type u :=
  Algebra.GrothendieckAddGroup (Additive (S.monoidPresheaf.obj U))
/-- Sharp characteristic monoid `M̅_S(U) = ℳ_S(U) ⧸ ℳ_S(U)ˣ` over `U`. -/
abbrev characteristicMonoid (S : LogScheme.{u}) (U : S.base.Opensᵒᵖ) : Type u :=
  AddCommMonoid.CharacteristicMonoid (Additive (S.monoidPresheaf.obj U))
/-- Characteristic Grothendieck group `(M̅_S(U))^{\mathrm{gp}}` over `U`. -/
abbrev characteristicGroup (S : LogScheme.{u}) (U : S.base.Opensᵒᵖ) : Type u :=
  Algebra.GrothendieckAddGroup (S.characteristicMonoid U)
/-- Canonical homomorphism `Additive (𝒪_S(U)ˣ) →+ (ℳ_S(U))^{\mathrm{gp}}`. -/
noncomputable def unitsToLogGroup (S : LogScheme.{u}) (U : S.base.Opensᵒᵖ) :
    Additive (S.base.presheaf.obj U)ˣ →+ S.logGroup U :=
  ((Algebra.GrothendieckAddGroup.of (M := Additive (S.monoidPresheaf.obj U))).comp
    (AddUnits.coeHom _)).comp
    ((additiveUnitsEquivAddUnits (S.monoidPresheaf.obj U)).toAddMonoidHom.comp
      (MulEquiv.toAdditive (S.logStructure.unitsEquiv U).symm).toAddMonoidHom)
/-- Canonical quotient homomorphism `(ℳ_S(U))^{\mathrm{gp}} →+ (M̅_S(U))^{\mathrm{gp}}`. -/
noncomputable def logGroupToCharacteristicGroup (S : LogScheme.{u}) (U : S.base.Opensᵒᵖ) :
    S.logGroup U →+ S.characteristicGroup U :=
  Algebra.GrothendieckAddGroup.map (AddCommMonoid.toCharacteristic _)

@[simp] theorem logGroupToCharacteristicGroup_comp_unitsToLogGroup (S : LogScheme.{u})
    (U : S.base.Opensᵒᵖ) : (S.logGroupToCharacteristicGroup U).comp (S.unitsToLogGroup U) = 0 :=
  AddMonoidHom.ext fun _ ↦ (exact_addUnits_grothendieck_toCharacteristic
    (Additive (S.monoidPresheaf.obj U)) _).mpr ⟨_, rfl⟩
/-- `LogScheme.logGroupToCharacteristicGroup S U` is unconditionally surjective. -/
theorem surjective_logGroupToCharacteristicGroup (S : LogScheme.{u}) (U : S.base.Opensᵒᵖ) :
    Function.Surjective (S.logGroupToCharacteristicGroup U) :=
  surjective_grothendieck_toCharacteristic (Additive (S.monoidPresheaf.obj U))
/-- Unconditional exactness of `unitsToLogGroup` and `logGroupToCharacteristicGroup`. -/
theorem exact_unitsToLogGroup_logGroupToCharacteristicGroup (S : LogScheme.{u})
    (U : S.base.Opensᵒᵖ) :
    Function.Exact (S.unitsToLogGroup U) (S.logGroupToCharacteristicGroup U) := by
  let P := Additive (S.monoidPresheaf.obj U)
  let e : Additive (S.base.presheaf.obj U)ˣ ≃+ AddUnits P :=
    (MulEquiv.toAdditive (S.logStructure.unitsEquiv U).symm).trans
      (additiveUnitsEquivAddUnits (S.monoidPresheaf.obj U))
  intro x; have hex := exact_addUnits_grothendieck_toCharacteristic P x
  exact ⟨fun hx ↦ let ⟨u, hu⟩ := hex.mp hx; ⟨e.symm u, by
    change Algebra.GrothendieckAddGroup.of ((e (e.symm u) : AddUnits P) : P) = x
    rw [e.apply_symm_apply]; exact hu⟩, fun ⟨v, hv⟩ ↦ hex.mpr ⟨e v, hv⟩⟩
/-- Quotient isomorphism `S.logGroup U ⧸ range(unitsToLogGroup) ≃+ S.characteristicGroup U`. -/
noncomputable def logGroupQuotientUnitsEquiv (S : LogScheme.{u}) (U : S.base.Opensᵒᵖ) :
    S.logGroup U ⧸ (S.unitsToLogGroup U).range ≃+ S.characteristicGroup U :=
  have hker : (S.unitsToLogGroup U).range = (S.logGroupToCharacteristicGroup U).ker := by
    ext x; exact (S.exact_unitsToLogGroup_logGroupToCharacteristicGroup U x).symm
  (QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (S.logGroupToCharacteristicGroup U)
      (S.surjective_logGroupToCharacteristicGroup U))
/-- When `S.monoidPresheaf.obj U` is cancellative, `S.unitsToLogGroup U` is injective. -/
theorem injective_unitsToLogGroup_of_isCancelMul (S : LogScheme.{u}) (U : S.base.Opensᵒᵖ)
    [IsCancelMul (S.monoidPresheaf.obj U)] : Function.Injective (S.unitsToLogGroup U) := by
  intro a b h; have : IsCancelAdd (Additive (S.monoidPresheaf.obj U)) := inferInstance
  exact (MulEquiv.toAdditive (S.logStructure.unitsEquiv U).symm).injective
    ((additiveUnitsEquivAddUnits _).injective
      (AddUnits.ext (Algebra.GrothendieckAddGroup.of_injective h)))
/-- On any integral logarithmic scheme `S`, `S.unitsToLogGroup U` is injective on every open `U`. -/
theorem IsIntegral.injective_unitsToLogGroup {S : LogScheme.{u}} (hS : S.IsIntegral)
    (U : S.base.Opensᵒᵖ) : Function.Injective (S.unitsToLogGroup U) :=
  have := hS U; S.injective_unitsToLogGroup_of_isCancelMul U

/-- Contravariant additive multiplicative-group functor `S ↦ Additive (Γ(S.base, ⊤)ˣ)`. -/
noncomputable abbrev gmAddFunctor : LogScheme.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj S := AddCommGrpCat.of (Additive (Γ(S.unop.base, ⊤))ˣ)
  map f := AddCommGrpCat.ofHom
    (MonoidHom.toAdditive (Units.map f.unop.baseHom.appTop.hom.toMonoidHom))
  map_id S := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun v ↦ by
    have hid : (𝟙 S.unop.base : S.unop.base ⟶ S.unop.base).appTop =
      𝟙 Γ(S.unop.base, ⊤) := rfl
    change Additive.ofMul (Units.map
      (𝟙 S.unop.base : S.unop.base ⟶ S.unop.base).appTop.hom.toMonoidHom v.toMul) = v
    rw [hid]; exact congrArg Additive.ofMul (Units.ext rfl))
  map_comp f g := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun v ↦ by
    have hcomp : (g.unop.baseHom ≫ f.unop.baseHom).appTop =
      f.unop.baseHom.appTop ≫ g.unop.baseHom.appTop := rfl
    change Additive.ofMul (Units.map
      (g.unop.baseHom ≫ f.unop.baseHom).appTop.hom.toMonoidHom v.toMul) = _
    rw [hcomp]; exact congrArg Additive.ofMul (Units.ext rfl))

/-- Additive global-section homomorphism induced by `g : S ⟶ T`. -/
noncomputable def logMapTopAdd {S T : LogScheme.{u}} (g : S ⟶ T) :
    Additive (T.monoidPresheaf.obj (op ⊤)) →+ Additive (S.monoidPresheaf.obj (op ⊤)) :=
  MonoidHom.toAdditive (g.logMap.app (op ⊤)).hom
@[simp] theorem logMapTopAdd_id (S : LogScheme.{u}) :
    logMapTopAdd (𝟙 S) = AddMonoidHom.id (Additive (S.monoidPresheaf.obj (op ⊤))) :=
  AddMonoidHom.ext fun _ ↦ rfl
theorem logMapTopAdd_comp {R S T : LogScheme.{u}} (f : R ⟶ S) (g : S ⟶ T) :
    logMapTopAdd (f ≫ g) = (logMapTopAdd f).comp (logMapTopAdd g) :=
  AddMonoidHom.ext fun _ ↦ rfl

/-- Contravariant *logarithmic algebraic torus* functor `S ↦ (ℳ_S(⊤))^{\mathrm{gp}}`. -/
noncomputable abbrev gLogFunctor : LogScheme.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj S := AddCommGrpCat.of (S.unop.logGroup (op ⊤))
  map f := AddCommGrpCat.ofHom (Algebra.GrothendieckAddGroup.map (logMapTopAdd f.unop))
  map_id S := AddCommGrpCat.hom_ext (by
    rw [AddCommGrpCat.hom_ofHom, AddCommGrpCat.hom_id, show (𝟙 S).unop = 𝟙 S.unop from rfl,
      logMapTopAdd_id, Algebra.GrothendieckAddGroup.map_id])
  map_comp f g := AddCommGrpCat.hom_ext (by
    rw [AddCommGrpCat.hom_ofHom, AddCommGrpCat.hom_comp, AddCommGrpCat.hom_ofHom,
      AddCommGrpCat.hom_ofHom, show logMapTopAdd (f ≫ g).unop =
        (logMapTopAdd g.unop).comp (logMapTopAdd f.unop) from logMapTopAdd_comp g.unop f.unop,
      Algebra.GrothendieckAddGroup.map_comp])

/-- Contravariant *tropical algebraic torus* functor `S ↦ (M̅_S(⊤))^{\mathrm{gp}}`. -/
noncomputable abbrev gTropFunctor : LogScheme.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj S := AddCommGrpCat.of (S.unop.characteristicGroup (op ⊤))
  map f := AddCommGrpCat.ofHom (Algebra.GrothendieckAddGroup.map
    (AddCommMonoid.CharacteristicMonoid.map (logMapTopAdd f.unop)))
  map_id S := AddCommGrpCat.hom_ext (by
    rw [AddCommGrpCat.hom_ofHom, AddCommGrpCat.hom_id, show (𝟙 S).unop = 𝟙 S.unop from rfl,
      logMapTopAdd_id, AddCommMonoid.CharacteristicMonoid.map_id,
      Algebra.GrothendieckAddGroup.map_id])
  map_comp f g := AddCommGrpCat.hom_ext (by
    rw [AddCommGrpCat.hom_ofHom, AddCommGrpCat.hom_comp, AddCommGrpCat.hom_ofHom,
      AddCommGrpCat.hom_ofHom, show logMapTopAdd (f ≫ g).unop =
        (logMapTopAdd g.unop).comp (logMapTopAdd f.unop) from logMapTopAdd_comp g.unop f.unop,
      AddCommMonoid.CharacteristicMonoid.map_comp, Algebra.GrothendieckAddGroup.map_comp])

/-- Canonical natural transformation `gmToGLog : gmAddFunctor ⟶ gLogFunctor`. -/
noncomputable abbrev gmToGLog : gmAddFunctor.{u} ⟶ gLogFunctor.{u} where
  app S := AddCommGrpCat.ofHom (S.unop.unitsToLogGroup (op ⊤))
  naturality {S T} f := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun v ↦ by
    let g := f.unop; let uS : (S.unop.base.structureMonoidPresheaf.obj (op ⊤))ˣ := v.toMul
    let uT : (T.unop.base.structureMonoidPresheaf.obj (op ⊤))ˣ :=
      Units.map ((Scheme.structureMonoidMap g.baseHom).app (op ⊤)).hom uS
    change (T.unop.unitsToLogGroup (op ⊤)) (Additive.ofMul uT) =
      Algebra.GrothendieckAddGroup.map (logMapTopAdd g) (Algebra.GrothendieckAddGroup.of
        (Additive.ofMul ((S.unop.logStructure.unitsEquiv (op ⊤)).symm uS :
          S.unop.monoidPresheaf.obj (op ⊤))))
    rw [Algebra.GrothendieckAddGroup.map_of]
    change Algebra.GrothendieckAddGroup.of
        (Additive.ofMul ((T.unop.logStructure.unitsEquiv (op ⊤)).symm uT :
          T.unop.monoidPresheaf.obj (op ⊤))) =
      Algebra.GrothendieckAddGroup.of (Additive.ofMul ((g.logMap.app (op ⊤)).hom
        ((S.unop.logStructure.unitsEquiv (op ⊤)).symm uS : S.unop.monoidPresheaf.obj (op ⊤))))
    congr 1; apply congrArg Additive.ofMul; symm
    exact T.unop.logStructure.eq_unitsEquiv_symm_of_hom_eq (op ⊤)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app g.comm (op ⊤)) _).trans
        (congrArg ((Scheme.structureMonoidMap g.baseHom).app (op ⊤)).hom
          (S.unop.logStructure.map_unitsEquiv_symm (op ⊤) uS))))

/-- Canonical natural transformation `gLogToGTrop : gLogFunctor ⟶ gTropFunctor`. -/
noncomputable abbrev gLogToGTrop : gLogFunctor.{u} ⟶ gTropFunctor.{u} where
  app S := AddCommGrpCat.ofHom (S.unop.logGroupToCharacteristicGroup (op ⊤))
  naturality {S T} f := AddCommGrpCat.hom_ext (by
    rw [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_comp]
    exact Algebra.GrothendieckAddGroup.lift.symm.injective (AddMonoidHom.ext fun p ↦ by
      change Algebra.GrothendieckAddGroup.map _ (Algebra.GrothendieckAddGroup.map _
          (Algebra.GrothendieckAddGroup.of p)) =
        Algebra.GrothendieckAddGroup.map _ (Algebra.GrothendieckAddGroup.map _
          (Algebra.GrothendieckAddGroup.of p))
      rw [Algebra.GrothendieckAddGroup.map_of, Algebra.GrothendieckAddGroup.map_of,
        Algebra.GrothendieckAddGroup.map_of, Algebra.GrothendieckAddGroup.map_of,
        AddCommMonoid.CharacteristicMonoid.map_toCharacteristic]))

@[simp] theorem gmToGLog_comp_gLogToGTrop : gmToGLog.{u} ≫ gLogToGTrop.{u} = 0 :=
  NatTrans.ext (funext fun S ↦ AddCommGrpCat.hom_ext
    (S.unop.logGroupToCharacteristicGroup_comp_unitsToLogGroup (op ⊤)))
/-- `(gLogToGTrop.app S).hom` is surjective for every `S : LogSchemeᵒᵖ`. -/
theorem surjective_gLogToGTrop_app (S : LogScheme.{u}ᵒᵖ) :
    Function.Surjective (gLogToGTrop.app S).hom :=
  S.unop.surjective_logGroupToCharacteristicGroup (op ⊤)
/-- Exactness of `gmAddFunctor(S) → gLogFunctor(S) → gTropFunctor(S)` at `gLogFunctor(S)`. -/
theorem exact_gmToGLog_gLogToGTrop_app (S : LogScheme.{u}ᵒᵖ) :
    Function.Exact (gmToGLog.app S).hom (gLogToGTrop.app S).hom :=
  S.unop.exact_unitsToLogGroup_logGroupToCharacteristicGroup (op ⊤)
/-- Unconditional isomorphism `𝔾_log(S) ⧸ im(𝔾_m(S) → 𝔾_log(S)) ≃+ 𝔾_trop(S)`. -/
noncomputable def gLogQuotientEquivGTrop (S : LogScheme.{u}) :
    (gLogFunctor.obj (op S)) ⧸ (gmToGLog.app (op S)).hom.range ≃+ gTropFunctor.obj (op S) :=
  S.logGroupQuotientUnitsEquiv (op ⊤)
/-- On any integral logarithmic scheme `S`, `(gmToGLog.app (op S)).hom` is injective. -/
theorem IsIntegral.injective_gmToGLog_app {S : LogScheme.{u}} (hS : S.IsIntegral) :
    Function.Injective (gmToGLog.app (op S)).hom := hS.injective_unitsToLogGroup (op ⊤)

/-- **Sharpness witness for integrality**: on `LogScheme.full (Spec (.of ℚ))`, `gmToGLog.app` is
**not** injective because `-1 ≠ 1` in `ℚˣ` collapse to `0` in `(ℚ, *)^{\mathrm{gp}}`. -/
theorem not_injective_gmToGLog_full_spec_rat :
    ¬ Function.Injective (gmToGLog.app (op (full (Spec (.of ℚ))))).hom := by
  intro hinj; let R := Γ(Spec (.of ℚ), (⊤ : (Spec (.of ℚ)).Opens))
  let e : ℚ ≃+* R := (Scheme.ΓSpecIso (.of ℚ)).symm.commRingCatIsoToRingEquiv
  let uNeg : Rˣ := Units.map e.toRingHom.toMonoidHom (-1 : ℚˣ)
  have hne : (Additive.ofMul uNeg : Additive Rˣ) ≠ 0 := fun h ↦ by
    have hval : (uNeg : R) = ((1 : Rˣ) : R) := congrArg Units.val (Additive.ofMul.injective h)
    have hq : (-1 : ℚ) = 1 := e.injective (hval.trans (map_one e).symm); norm_num at hq
  have hSub : Subsingleton ((full (Spec (.of ℚ))).logGroup (op ⊤)) :=
    Subsingleton.intro fun a b ↦ by
      induction a using AddLocalization.ind with | _ pa =>
      induction b using AddLocalization.ind with | _ pb =>
      rw [AddLocalization.mk_eq_mk_iff, AddLocalization.r_iff_exists]
      let z0 : (full (Spec (.of ℚ))).monoidPresheaf.obj (op ⊤) := (0 : R)
      refine ⟨⟨Additive.ofMul z0, AddSubmonoid.mem_top _⟩, Additive.toMul.injective ?_⟩
      change (0 : R) * (Additive.toMul (pb.2.1 + pa.1) : R) =
        (0 : R) * (Additive.toMul (pa.2.1 + pb.1) : R); rw [zero_mul, zero_mul]
  exact hne (@hinj (Additive.ofMul uNeg) 0 (@Subsingleton.elim _ hSub _ _))

/-- Cocharacter-tensored logarithmic torus functor `S ↦ 𝔾_log(S) ⊗_ℤ N`. -/
noncomputable abbrev cocharGLog (N : Type u) [AddCommGroup N] :
    LogScheme.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj S := AddCommGrpCat.of ((gLogFunctor.obj S) ⊗[ℤ] N)
  map f := AddCommGrpCat.ofHom
    (LinearMap.rTensor N (gLogFunctor.map f).hom.toIntLinearMap).toAddMonoidHom
  map_id S := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦ by
    rw [gLogFunctor.map_id]
    exact DFunLike.congr_fun (LinearMap.rTensor_id (R := ℤ) (M := N) (N := gLogFunctor.obj S)) z)
  map_comp f g := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦ by
    rw [gLogFunctor.map_comp]
    exact DFunLike.congr_fun (LinearMap.rTensor_comp N
      (gLogFunctor.map g).hom.toIntLinearMap (gLogFunctor.map f).hom.toIntLinearMap) z)

/-- Cocharacter-tensored tropical torus functor `S ↦ 𝔾_trop(S) ⊗_ℤ N`. -/
noncomputable abbrev cocharGTrop (N : Type u) [AddCommGroup N] :
    LogScheme.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj S := AddCommGrpCat.of ((gTropFunctor.obj S) ⊗[ℤ] N)
  map f := AddCommGrpCat.ofHom
    (LinearMap.rTensor N (gTropFunctor.map f).hom.toIntLinearMap).toAddMonoidHom
  map_id S := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦ by
    rw [gTropFunctor.map_id]
    exact DFunLike.congr_fun (LinearMap.rTensor_id (R := ℤ) (M := N) (N := gTropFunctor.obj S)) z)
  map_comp f g := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦ by
    rw [gTropFunctor.map_comp]
    exact DFunLike.congr_fun (LinearMap.rTensor_comp N
      (gTropFunctor.map g).hom.toIntLinearMap (gTropFunctor.map f).hom.toIntLinearMap) z)

/-- Natural transformation `cocharGLog N ⟶ cocharGTrop N` induced by `gLogToGTrop ⊗ id_N`. -/
noncomputable abbrev cocharGLogToGTrop (N : Type u) [AddCommGroup N] :
    cocharGLog N ⟶ cocharGTrop N where
  app S := AddCommGrpCat.ofHom
    (LinearMap.rTensor N (gLogToGTrop.app S).hom.toIntLinearMap).toAddMonoidHom
  naturality _ _ f := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦ by
    have hnat : ((gTropFunctor.map f).hom.toIntLinearMap).comp
        (gLogToGTrop.app _).hom.toIntLinearMap =
        ((gLogToGTrop.app _).hom.toIntLinearMap).comp (gLogFunctor.map f).hom.toIntLinearMap :=
      LinearMap.ext fun x ↦
        DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (gLogToGTrop.naturality f)).symm x
    exact (DFunLike.congr_fun (LinearMap.rTensor_comp N _ _) z).symm.trans
      ((DFunLike.congr_fun (congrArg (LinearMap.rTensor N) hnat.symm) z).trans
        (DFunLike.congr_fun (LinearMap.rTensor_comp N _ _) z)))

/-- `((cocharGLogToGTrop N).app S).hom` is surjective for every `N` and `S`. -/
theorem surjective_cocharGLogToGTrop_app (N : Type u) [AddCommGroup N] (S : LogScheme.{u}ᵒᵖ) :
    Function.Surjective ((cocharGLogToGTrop N).app S).hom := fun z ↦
  TensorProduct.inductionOn z
    (fun b n ↦ let ⟨a, ha⟩ := surjective_gLogToGTrop_app S b
      ⟨a ⊗ₜ[ℤ] n, by
        change (gLogToGTrop.app S).hom a ⊗ₜ[ℤ] n = b ⊗ₜ[ℤ] n; rw [ha]⟩)
    (fun _ _ ⟨x, hx⟩ ⟨y, hy⟩ ↦ ⟨x + y,
      (map_add ((cocharGLogToGTrop N).app S).hom x y).trans (congrArg₂ (· + ·) hx hy)⟩)

/-- On any trivial logarithmic scheme `LogScheme.trivial X`, `𝔾_trop(trivial X)` is subsingleton.
-/
instance instSubsingletonGTropTrivial (X : Scheme.{u}) :
    Subsingleton (gTropFunctor.obj (op (trivial X))) := by
  have : Subsingleton ((trivial X).characteristicMonoid (op ⊤)) :=
    inferInstanceAs (Subsingleton (AddCommMonoid.CharacteristicMonoid
      (Additive (X.structureMonoidPresheaf.obj (op ⊤))ˣ)))
  refine Subsingleton.intro fun a b ↦ ?_
  induction a using AddLocalization.ind with | _ pa =>
  induction b using AddLocalization.ind with | _ pb =>
  rw [AddLocalization.mk_eq_mk_iff, AddLocalization.r_iff_exists]
  exact ⟨0, Subsingleton.elim _ _⟩

/-- On `LogScheme.trivial X`, `(cocharGTrop N).obj (op (trivial X))` is a subsingleton. -/
instance instSubsingletonCocharGTropTrivial (X : Scheme.{u}) (N : Type u) [AddCommGroup N] :
    Subsingleton ((cocharGTrop N).obj (op (trivial X))) := by
  have hzero : ∀ z : (gTropFunctor.obj (op (trivial X))) ⊗[ℤ] N, z = 0 := fun z ↦
    TensorProduct.inductionOn z (fun m _ ↦ by rw [Subsingleton.elim m 0, zero_tmul])
      (fun _ _ hx hy ↦ by rw [hx, hy, add_zero])
  exact ⟨fun a b ↦ (hzero a).trans (hzero b).symm⟩

/-- Global characteristic monoid of `LogScheme.hollowSpec K r` is isomorphic to `Fin r → ℕ`. -/
noncomputable def hollowSpecCharacteristicEquiv (K : Type u) [Field K] (r : ℕ) :
    (hollowSpec K r).characteristicMonoid (op ⊤) ≃+ (Fin r → ℕ) :=
  let e := MulEquiv.toAdditive (Scheme.LogStructure.hollowSpecTopSectionsEquiv K r)
  ({ toFun := AddCommMonoid.CharacteristicMonoid.map e.toAddMonoidHom
     invFun := AddCommMonoid.CharacteristicMonoid.map e.symm.toAddMonoidHom
     left_inv := fun q ↦ by
       obtain ⟨x, rfl⟩ := AddCommMonoid.toCharacteristic_surjective q; simp [e.symm_apply_apply]
     right_inv := fun q ↦ by
       obtain ⟨x, rfl⟩ := AddCommMonoid.toCharacteristic_surjective q; simp [e.apply_symm_apply]
     map_add' := map_add _ } : _ ≃+ _).trans (HollowLogMonoid.characteristicEquiv K r)

/-- Multiplicative global characteristic monoid of `LogScheme.hollowSpec K r` is canonically
isomorphic to `Multiplicative (Fin r → ℕ)`. -/
noncomputable def hollowSpecMulCharacteristicEquiv (K : Type u) [Field K] (r : ℕ) :
    Multiplicative ((hollowSpec K r).characteristicMonoid (op ⊤)) ≃*
      Multiplicative (Fin r → ℕ) :=
  AddEquiv.toMultiplicative (hollowSpecCharacteristicEquiv K r)

/-- Evaluation of `𝔾_trop` on `LogScheme.hollowSpec K r` is canonically `Fin r → ℤ`. -/
noncomputable def gTropHollowSpecEquiv (K : Type u) [Field K] (r : ℕ) :
    gTropFunctor.obj (op (hollowSpec K r)) ≃+ (Fin r → ℤ) :=
  (Algebra.GrothendieckAddGroup.congr (hollowSpecCharacteristicEquiv K r)).trans
    (HollowLogMonoid.grothendieckFinNatEquiv r)

/-- Whenever `0 < r`, `gTropFunctor.obj (op (hollowSpec K r))` is nontrivial. -/
theorem nontrivial_gTropFunctor_hollowSpec (K : Type u) [Field K] {r : ℕ} (hr : 0 < r) :
    Nontrivial (gTropFunctor.obj (op (hollowSpec K r))) :=
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  (gTropHollowSpecEquiv K r).symm.injective.nontrivial

/-- Evaluation of `cocharGTrop N` on `LogScheme.hollowSpec K r` is canonically `Fin r → N`. -/
noncomputable def cocharGTropHollowSpecEquiv (K : Type u) [Field K] (r : ℕ)
    (N : Type u) [AddCommGroup N] :
    (cocharGTrop N).obj (op (hollowSpec K r)) ≃+ (Fin r → N) :=
  (TensorProduct.comm ℤ (gTropFunctor.obj (op (hollowSpec K r))) N ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl ℤ N)
      (gTropHollowSpecEquiv K r).toIntLinearEquiv ≪≫ₗ
    TensorProduct.piScalarRight ℤ ℤ N (Fin r)).toAddEquiv
end LogScheme
end AlgebraicGeometry
