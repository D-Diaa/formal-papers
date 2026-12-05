module

public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.InductiveSystem
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.BaseChange
import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.HopfFlatness
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Rank
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Fiber

/-!
# Cartier Duality and Serre Duals of Barsotti-Tate Groups

This module develops Cartier duality for short exact sequences of finite locally free commutative
group schemes over an arbitrary commutative ring `R`, and constructs the inductive Serre dual `G^∨`,
its functoriality, biduality `G ≅ (G^∨)^∨`, and compatibility with base change for Barsotti-Tate
groups.

## Main definitions

- `PaperLib.BarsottiTate.cartierDualObj`, `PaperLib.BarsottiTate.cartierDualMap`: Cartier dual
  objects and morphisms on finite locally free commutative group schemes.
- `PaperLib.BarsottiTate.baseChangeCartierDualIso`: natural compatibility of Cartier duality with
  arbitrary base change `φ : R →+* S`.
- `PaperLib.BarsottiTate.serreDual`, `PaperLib.BarsottiTate.serreDualMap`,
  `PaperLib.BarsottiTate.serreDualLinearMap`, `PaperLib.BarsottiTate.serreDualEquiv`: the Serre
  dual Barsotti-Tate group `G^∨` of height `h` and its `ℤ_[p]`-linear contravariant equivalence.
- `PaperLib.BarsottiTate.serreDualDualIso`, `PaperLib.BarsottiTate.baseChangeSerreDualIso`:
  canonical biduality `G ≅ (G^∨)^∨` and base-change compatibility `(G_S)^∨ ≅ (G^∨)_S`.

## Main results

- `PaperLib.BarsottiTate.IsShortExact.cartierDual`: exactness of Cartier duality on short exact
  sequences over any commutative ring `R`.

## References

- J. Tate (1967), *p-divisible groups*, in Proc. Conf. Local Fields (Driebergen, 1966),
  Springer, 158-183.
- M. Demazure (1972), *Lectures on p-Divisible Groups*, Lecture Notes in Math. 302, Springer.
- W. Messing (1972), *The Crystals Associated to Barsotti-Tate Groups*, LNM 264, Springer, Ch. I.

All declarations in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open TauCeti TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat
open TauCeti.AlgebraicGeometry

universe u

public section

namespace PaperLib.BarsottiTate

section CartierDualAPI

variable {R : Type u} [CommRing R]

/-- Cartier dual `G^D` of a finite locally free commutative group scheme `G` over `Spec R`. -/
noncomputable abbrev cartierDualObj (G : FiniteGroupScheme R) : FiniteGroupScheme R :=
  cartierDual R G

/-- Cartier dual morphism `f^D : H^D ⟶ G^D` induced by `f : G ⟶ H`. -/
noncomputable abbrev cartierDualMap {G H : FiniteGroupScheme R} (f : G ⟶ H) :
    cartierDualObj H ⟶ cartierDualObj G :=
  (cartierDualFunctor R).map f.op

/-- Cartier duality sends the identity morphism to the identity morphism. -/
theorem cartierDualMap_id (G : FiniteGroupScheme R) :
    cartierDualMap (𝟙 G) = 𝟙 (cartierDualObj G) := by
  simp [cartierDualMap]

/-- Cartier duality reverses composition of morphisms. -/
theorem cartierDualMap_comp {G H K : FiniteGroupScheme R} (f : G ⟶ H) (g : H ⟶ K) :
    cartierDualMap (f ≫ g) = cartierDualMap g ≫ cartierDualMap f := by
  simp [cartierDualMap]

/-- The Cartier dual `G^D` has the same fiberwise rank as `G`. -/
theorem cartierDualObj_finrank (G : FiniteGroupScheme R) (x : Spec (CommRingCat.of R)) :
    (cartierDualObj G).obj.obj.X.hom.finrank x = G.obj.obj.X.hom.finrank x :=
  congrFun (finrank_cartierDual R G) x

/-- Cartier duality maps `eqToHom` to `eqToHom`. -/
theorem cartierDualMap_eqToHom {G H : FiniteGroupScheme R} (h : G = H) :
    cartierDualMap (eqToHom h) = eqToHom (congrArg cartierDualObj h.symm) := by
  cases h; exact cartierDualMap_id G

/-- `cartierDualMap` is injective on morphisms. -/
theorem cartierDualMap_injective {G H : FiniteGroupScheme R} :
    Function.Injective (cartierDualMap (G := G) (H := H)) := by
  intro f g hfg
  have h1 : (cartierDualFunctor R).map f.op = (cartierDualFunctor R).map g.op := hfg
  have h2 := (cartierDuality R).functor.map_injective h1
  exact Quiver.Hom.op_inj h2

/-- The Cartier dual of the trivial group scheme is zero. -/
theorem isZero_cartierDualObj_trivial : IsZero (cartierDualObj (trivialObj R)) :=
  isZero_of_finrank_eq_one _ fun x ↦ by
    rw [cartierDualObj_finrank]
    exact congrFun (Scheme.Hom.finrank_eq_one_of_isIso (𝟙 (Spec (CommRingCat.of R)))) x

/-- Cartier duality sends the zero morphism to the zero morphism. -/
theorem cartierDualMap_zeroHom (G H : FiniteGroupScheme R) :
    cartierDualMap (zeroHom G H) = zeroHom (cartierDualObj H) (cartierDualObj G) := by
  have hfac : zeroHom G H = (isZero_trivialObj R).from_ G ≫ (isZero_trivialObj R).to_ H := by
    have h1 : (isZero_trivialObj R).from_ G = zeroHom G (trivialObj R) :=
      (isZero_trivialObj R).eq_of_tgt _ _
    rw [h1, zeroHom_comp]
  rw [hfac, cartierDualMap_comp]
  have h2 : cartierDualMap ((isZero_trivialObj R).from_ G) =
      zeroHom (cartierDualObj (trivialObj R)) (cartierDualObj G) :=
    isZero_cartierDualObj_trivial.eq_of_src _ _
  rw [h2, comp_zeroHom]

private noncomputable def biproductInl (G H : FiniteGroupScheme R)
    : G ⟶ prodFiniteGroupScheme G H :=
  prodLift (𝟙 G) (zeroHom G H)

private noncomputable def biproductInr (G H : FiniteGroupScheme R)
    : H ⟶ prodFiniteGroupScheme G H :=
  prodLift (zeroHom H G) (𝟙 H)

private noncomputable def biproductDesc {G H W : FiniteGroupScheme R} (f : G ⟶ W) (g : H ⟶ W) :
    prodFiniteGroupScheme G H ⟶ W := addHom (prodFst G H ≫ f) (prodSnd G H ≫ g)

private lemma biproductInl_desc {G H W : FiniteGroupScheme R} (f : G ⟶ W) (g : H ⟶ W) :
    biproductInl G H ≫ biproductDesc f g = f := by
  rw [biproductDesc, comp_addHom, ← Category.assoc, ← Category.assoc, biproductInl,
    prodLift_fst, prodLift_snd, Category.id_comp, zeroHom_comp, addHom_zeroHom]

private lemma biproductInr_desc {G H W : FiniteGroupScheme R} (f : G ⟶ W) (g : H ⟶ W) :
    biproductInr G H ≫ biproductDesc f g = g := by
  rw [biproductDesc, comp_addHom, ← Category.assoc, ← Category.assoc, biproductInr,
    prodLift_fst, prodLift_snd, zeroHom_comp, Category.id_comp, zeroHom_addHom]

private lemma biproduct_id_eq (G H : FiniteGroupScheme R) :
    addHom (prodFst G H ≫ biproductInl G H) (prodSnd G H ≫ biproductInr G H) =
      𝟙 (prodFiniteGroupScheme G H) := by
  apply prod_hom_ext
  · rw [addHom_comp, Category.assoc, Category.assoc, biproductInl, biproductInr,
      prodLift_fst, prodLift_fst, Category.comp_id, comp_zeroHom, addHom_zeroHom, Category.id_comp]
  · rw [addHom_comp, Category.assoc, Category.assoc, biproductInl, biproductInr,
      prodLift_snd, prodLift_snd, comp_zeroHom, Category.comp_id, zeroHom_addHom, Category.id_comp]

private lemma biproduct_hom_ext {G H W : FiniteGroupScheme R}
    {u v : prodFiniteGroupScheme G H ⟶ W}
    (hl : biproductInl G H ≫ u = biproductInl G H ≫ v)
    (hr : biproductInr G H ≫ u = biproductInr G H ≫ v) : u = v := by
  have heq : ∀ w : prodFiniteGroupScheme G H ⟶ W, w =
      addHom (prodFst G H ≫ (biproductInl G H ≫ w)) (prodSnd G H ≫ (biproductInr G H ≫ w)) :=
    fun w ↦ by rw [← Category.assoc, ← Category.assoc, ← addHom_comp, biproduct_id_eq,
      Category.id_comp]
  rw [heq u, heq v, hl, hr]

private lemma prodLift_comp_biproductDesc {W G H K : FiniteGroupScheme R}
    (u : W ⟶ G) (v : W ⟶ H) (f : G ⟶ K) (g : H ⟶ K) :
    prodLift u v ≫ biproductDesc f g = addHom (u ≫ f) (v ≫ g) := by
  rw [biproductDesc, comp_addHom, ← Category.assoc, ← Category.assoc, prodLift_fst, prodLift_snd]

/-- Cartier duality is additive on morphisms of finite locally free commutative group schemes. -/
theorem cartierDualMap_addHom {G H : FiniteGroupScheme R} (f g : G ⟶ H) :
    cartierDualMap (addHom f g) = addHom (cartierDualMap f) (cartierDualMap g) := by
  let P := cartierDualObj (prodFiniteGroupScheme G G)
  let Q := prodFiniteGroupScheme (cartierDualObj G) (cartierDualObj G)
  let eHom : P ⟶ Q :=
    prodLift (cartierDualMap (biproductInl G G)) (cartierDualMap (biproductInr G G))
  let eInv : Q ⟶ P :=
    biproductDesc (cartierDualMap (prodFst G G)) (cartierDualMap (prodSnd G G))
  have heHomInv : eHom ≫ eInv = 𝟙 P := by
    have hinv_id : eInv ≫ eHom = 𝟙 Q := by
      apply prod_hom_ext
      · apply biproduct_hom_ext
        · rw [Category.assoc, Category.id_comp, ← Category.assoc, biproductInl_desc,
            prodLift_fst, ← cartierDualMap_comp, biproductInl, prodLift_fst, cartierDualMap_id,
            biproductInl, prodLift_fst]
        · rw [Category.assoc, Category.id_comp, ← Category.assoc, biproductInr_desc,
            prodLift_fst, ← cartierDualMap_comp, biproductInl, prodLift_snd, cartierDualMap_zeroHom,
            biproductInr, prodLift_fst]
      · apply biproduct_hom_ext
        · rw [Category.assoc, Category.id_comp, ← Category.assoc, biproductInl_desc,
            prodLift_snd, ← cartierDualMap_comp, biproductInr, prodLift_fst, cartierDualMap_zeroHom,
            biproductInl, prodLift_snd]
        · rw [Category.assoc, Category.id_comp, ← Category.assoc, biproductInr_desc,
            prodLift_snd, ← cartierDualMap_comp, biproductInr, prodLift_snd, cartierDualMap_id,
            biproductInr, prodLift_snd]
    have hmono : Mono eHom := ⟨fun u v huv ↦ by
      have h1 : u ≫ cartierDualMap (biproductInl G G) = v ≫ cartierDualMap (biproductInl G G) := by
        simpa [eHom, Category.assoc] using congrArg (· ≫ prodFst _ _) huv
      have h2 : u ≫ cartierDualMap (biproductInr G G) = v ≫ cartierDualMap (biproductInr G G) := by
        simpa [eHom, Category.assoc] using congrArg (· ≫ prodSnd _ _) huv
      apply cartierDualMap_injective
      apply (cancel_epi (cartierDualDualIso R (prodFiniteGroupScheme G G)).hom).mp
      apply biproduct_hom_ext
      · rw [← Category.assoc, ← Category.assoc,
          cartierDualDualIso_hom_naturality R (biproductInl G G), Category.assoc, Category.assoc]
        exact congrArg ((cartierDualDualIso R G).hom ≫ ·) ((cartierDualMap_comp _ _).symm.trans
          ((congrArg cartierDualMap h1).trans (cartierDualMap_comp _ _)))
      · rw [← Category.assoc, ← Category.assoc,
          cartierDualDualIso_hom_naturality R (biproductInr G G), Category.assoc, Category.assoc]
        exact congrArg ((cartierDualDualIso R G).hom ≫ ·) ((cartierDualMap_comp _ _).symm.trans
          ((congrArg cartierDualMap h2).trans (cartierDualMap_comp _ _)))⟩
    exact (cancel_mono eHom).mp (by rw [Category.assoc, hinv_id, Category.comp_id,
      Category.id_comp])
  have hdesc : cartierDualMap (biproductDesc f g) ≫ eHom =
      prodLift (cartierDualMap f) (cartierDualMap g) := prod_hom_ext
    (by rw [Category.assoc, prodLift_fst, ← cartierDualMap_comp, biproductInl_desc, prodLift_fst])
    (by rw [Category.assoc, prodLift_snd, ← cartierDualMap_comp, biproductInr_desc, prodLift_snd])
  have hdiag : eInv ≫ cartierDualMap (prodLift (𝟙 G) (𝟙 G)) =
      biproductDesc (𝟙 (cartierDualObj G)) (𝟙 (cartierDualObj G)) := biproduct_hom_ext
    (by rw [← Category.assoc, biproductInl_desc, ← cartierDualMap_comp, prodLift_fst,
      cartierDualMap_id, biproductInl_desc])
    (by rw [← Category.assoc, biproductInr_desc, ← cartierDualMap_comp, prodLift_snd,
      cartierDualMap_id, biproductInr_desc])
  rw [show addHom f g = prodLift (𝟙 G) (𝟙 G) ≫ biproductDesc f g by
      rw [prodLift_comp_biproductDesc, Category.id_comp, Category.id_comp],
    cartierDualMap_comp, ← Category.id_comp (cartierDualMap (prodLift (𝟙 G) (𝟙 G))),
    ← heHomInv, Category.assoc, ← Category.assoc (cartierDualMap (biproductDesc f g)), hdesc,
    hdiag, prodLift_comp_biproductDesc, Category.comp_id, Category.comp_id]

/-- Cartier duality preserves negation of morphisms. -/
theorem cartierDualMap_negHom {G H : FiniteGroupScheme R} (f : G ⟶ H) :
    cartierDualMap (negHom f) = negHom (cartierDualMap f) := by
  have h0 := congrArg (toCommGrp R).map
    (show addHom (cartierDualMap (negHom f)) (cartierDualMap f) =
      zeroHom (cartierDualObj H) (cartierDualObj G) by
      rw [← cartierDualMap_addHom, negHom_addHom, cartierDualMap_zeroHom])
  rw [toCommGrp_map_addHom, toCommGrp_map_zeroHom] at h0
  exact toCommGrp_map_injective (by rw [toCommGrp_map_negHom]; exact eq_neg_of_add_eq_zero_left h0)

/-- Cartier duality preserves natural-number scalar multiplication of morphisms. -/
theorem cartierDualMap_nsmulHom {G H : FiniteGroupScheme R} (n : ℕ) (f : G ⟶ H) :
    cartierDualMap (nsmulHom n f) = nsmulHom n (cartierDualMap f) := by
  induction n with
  | zero => simp [cartierDualMap_zeroHom]
  | succ n ih => rw [nsmulHom_succ, nsmulHom_succ, cartierDualMap_addHom, ih]

/-- Cartier duality commutes with multiplication by `n`. -/
theorem cartierDualMap_mulBy (G : FiniteGroupScheme R) (n : ℕ) :
    cartierDualMap (mulBy G n) = mulBy (cartierDualObj G) n := by
  have h1 : mulBy G n = nsmulHom n (𝟙 G) := toCommGrp_map_injective (by simp)
  have h2 : mulBy (cartierDualObj G) n = nsmulHom n (𝟙 (cartierDualObj G)) :=
    toCommGrp_map_injective (by simp)
  rw [h1, h2, cartierDualMap_nsmulHom, cartierDualMap_id]

/-- Canonical natural isomorphism between `baseChangeFiniteGroupScheme (algebraMap R S)` and
`TauCeti`'s `FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S`. -/
noncomputable def baseChangeFiniteGroupSchemeIso (S : Type u) [CommRing S] [Algebra R S] :
    baseChangeFiniteGroupScheme (algebraMap R S) ≅
      FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S := by
  have hff : (forgetToGrp S).FullyFaithful := .ofFullyFaithful _
  let α₁ := baseChangeForgetToGrpIso (algebraMap R S)
  let α₂ : FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S ⋙ forgetToGrp S ≅
      forgetToGrp R ⋙ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).mapGrp :=
    (Functor.isoWhiskerRight
      (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso (R := R) (S := S))
      (affineGroupSchemeProperty (CommRingCat.of S)).ι) ≪≫
    NatIso.ofComponents (fun G ↦ Iso.refl _) (fun {G H} f ↦ by
      simp only [Functor.comp_obj, Functor.comp_map, Iso.refl_hom,
        AffineGroupSchemeCat.baseChangeFunctor_map]
      rfl)
  exact NatIso.ofComponents
    (fun G ↦ hff.preimageIso (α₁.app G ≪≫ (α₂.app G).symm))
    (fun {G H} f ↦ hff.map_injective <| by
      rw [Functor.map_comp, Functor.map_comp]
      change (forgetToGrp S).map ((baseChangeFiniteGroupScheme (algebraMap R S)).map f) ≫
          (forgetToGrp S).map (hff.preimage (α₁.app H ≪≫ (α₂.app H).symm).hom) =
        (forgetToGrp S).map (hff.preimage (α₁.app G ≪≫ (α₂.app G).symm).hom) ≫
          (forgetToGrp S).map
            ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S).map f)
      rw [hff.map_preimage, hff.map_preimage]
      simp only [Iso.trans_hom, Iso.symm_hom]
      have h1 := α₁.hom.naturality f
      have h2 := α₂.inv.naturality f
      dsimp at h1 h2 ⊢
      rw [← Category.assoc, h1, Category.assoc, h2, ← Category.assoc])

/-- Natural isomorphism identifying base change of Cartier dual with Cartier dual of base change:
`(G_S)^D ≅ (G^D)_S` along any ring homomorphism `φ : R →+* S`. -/
noncomputable def baseChangeCartierDualIso {S : Type u} [CommRing S] (φ : R →+* S)
    (G : FiniteGroupScheme R) :
    cartierDualObj ((baseChangeFiniteGroupScheme φ).obj G) ≅
      (baseChangeFiniteGroupScheme φ).obj (cartierDualObj G) :=
  let : Algebra R S := φ.toAlgebra
  (cartierDualFunctor S).mapIso ((baseChangeFiniteGroupSchemeIso S).app G).op.symm ≪≫
    (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualBaseChangeIso S G) ≪≫
    ((baseChangeFiniteGroupSchemeIso S).app (cartierDualObj G)).symm

private lemma whisker_dual_nat_iso {C D : Type*} [Category C] [Category D]
    {F₁ F₂ : C ⥤ D} {DC : Cᵒᵖ ⥤ C} {DD : Dᵒᵖ ⥤ D}
    (β : F₁ ≅ F₂) (γ : F₂.op ⋙ DD ≅ DC ⋙ F₂) {G H : C} (f : G ⟶ H) :
    DD.map (F₁.map f).op ≫ (DD.mapIso (β.app G).op.symm ≪≫ γ.app (Opposite.op G) ≪≫
        (β.app (DC.obj (Opposite.op G))).symm).hom =
      (DD.mapIso (β.app H).op.symm ≪≫ γ.app (Opposite.op H) ≪≫
        (β.app (DC.obj (Opposite.op H))).symm).hom ≫ F₁.map (DC.map f.op) := by
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.op_inv, Iso.app_inv,
    Iso.app_hom, Category.assoc]
  have h1 : DD.map (F₁.map f).op ≫ DD.map (β.inv.app G).op =
      DD.map (β.inv.app H).op ≫ DD.map (F₂.map f).op := by
    rw [← DD.map_comp, ← DD.map_comp, ← op_comp, ← op_comp]
    exact congrArg (fun m ↦ DD.map m.op) (β.inv.naturality f).symm
  rw [← Category.assoc (DD.map (F₁.map f).op), h1, Category.assoc,
    ← Category.assoc (DD.map (F₂.map f).op),
    show DD.map (F₂.map f).op ≫ γ.hom.app (Opposite.op G) =
      γ.hom.app (Opposite.op H) ≫ F₂.map (DC.map f.op) from γ.hom.naturality f.op,
    Category.assoc, β.inv.naturality (DC.map f.op)]

theorem baseChangeCartierDualIso_hom_naturality {S : Type u} [CommRing S] (φ : R →+* S)
    {G H : FiniteGroupScheme R} (f : G ⟶ H) :
    cartierDualMap ((baseChangeFiniteGroupScheme φ).map f) ≫ (baseChangeCartierDualIso φ G).hom =
      (baseChangeCartierDualIso φ H).hom ≫
        (baseChangeFiniteGroupScheme φ).map (cartierDualMap f) := by
  let : Algebra R S := φ.toAlgebra
  exact whisker_dual_nat_iso (baseChangeFiniteGroupSchemeIso (R := R) S)
    (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualBaseChangeNatIso (R := R) (S := S)) f

end CartierDualAPI

section CartierExactness

open scoped TensorProduct

private lemma morphismProperty_of_iso_square (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {X₁ Y₁ X₂ Y₂ : Scheme.{u}} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    {eX : X₁ ⟶ X₂} {eY : Y₁ ⟶ Y₂} [IsIso eX] [IsIso eY]
    (hsq : f₁ ≫ eY = eX ≫ f₂) : P f₁ ↔ P f₂ := by
  have h1 : P (f₁ ≫ eY) ↔ P f₁ := P.cancel_right_of_respectsIso f₁ eY
  have h2 : P (eX ≫ f₂) ↔ P f₂ := P.cancel_left_of_respectsIso eX f₂
  rw [← h1, hsq, h2]

private noncomputable def coordHopfMap {R : Type u} [CommRing R] {G H : FiniteGroupScheme R}
    (f : G ⟶ H) : coordinateHopfAlgebra R H ⟶ coordinateHopfAlgebra R G :=
  (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
    R).rightOp.inverse.map f.op

open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat in
private lemma morphismProperty_hopfSpec_map_left_iff {R : Type u} [CommRing R]
    (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {H K : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R} (φ : H ⟶ K) :
    P (((forgetToGrp R).map
      ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).functor.map φ.op)).hom.hom.left) ↔
      P (Spec.map (CommRingCat.ofHom
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom φ).toAlgHom.toRingHom)) := by
  let E :=
    finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R
  let α := functorCompιIso R
  let eH : ((forgetToGrp R).obj (E.functor.obj (Opposite.op H))).X.left ⟶
      Spec (CommRingCat.of H.obj) := (α.hom.app (Opposite.op H)).hom.hom.left
  let eK : ((forgetToGrp R).obj (E.functor.obj (Opposite.op K))).X.left ⟶
      Spec (CommRingCat.of K.obj) := (α.hom.app (Opposite.op K)).hom.hom.left
  have hleft :
      ((forgetToGrp R).map (E.functor.map φ.op)).hom.hom.left ≫ eH =
        eK ≫ Spec.map (CommRingCat.ofHom
            (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom φ).toAlgHom.toRingHom) :=
    congrArg (fun m ↦ m.hom.hom.left) (α.hom.naturality φ.op)
  have hH : IsIso eH :=
    Functor.map_isIso (Grp.forget _ ⋙ Over.forget _) (α.hom.app (Opposite.op H))
  have hK : IsIso eK :=
    Functor.map_isIso (Grp.forget _ ⋙ Over.forget _) (α.hom.app (Opposite.op K))
  exact morphismProperty_of_iso_square P hleft

private lemma morphismProperty_forgetToGrp_left_iff {R : Type u} [CommRing R]
    (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {G H : FiniteGroupScheme R} (f : G ⟶ H) :
    P (((forgetToGrp R).map f).hom.hom.left) ↔
      P (Spec.map (CommRingCat.ofHom
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
          (coordHopfMap f)).toAlgHom.toRingHom)) := by
  let E :=
    finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R
  have hleft : ((forgetToGrp R).map (E.functor.map (coordHopfMap f).op)).hom.hom.left ≫
      ((forgetToGrp R).map (E.counitIso.hom.app H)).hom.hom.left =
      ((forgetToGrp R).map (E.counitIso.hom.app G)).hom.hom.left ≫
        ((forgetToGrp R).map f).hom.hom.left :=
    congrArg (fun m ↦ ((forgetToGrp R).map m).hom.hom.left) (E.counitIso.hom.naturality f)
  have : IsIso ((forgetToGrp R).map (E.counitIso.hom.app H)).hom.hom.left :=
    Functor.map_isIso (forgetToGrp R ⋙ Grp.forget _ ⋙ Over.forget _) (E.counitIso.hom.app H)
  have : IsIso ((forgetToGrp R).map (E.counitIso.hom.app G)).hom.hom.left :=
    Functor.map_isIso (forgetToGrp R ⋙ Grp.forget _ ⋙ Over.forget _) (E.counitIso.hom.app G)
  exact (morphismProperty_of_iso_square P hleft).symm.trans
    (morphismProperty_hopfSpec_map_left_iff P (coordHopfMap f))

private lemma morphismProperty_cartierDualMap_left_iff {R : Type u} [CommRing R]
    (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {G H : FiniteGroupScheme R} (f : G ⟶ H) :
    P (((forgetToGrp R).map (cartierDualMap f)).hom.hom.left) ↔
      P (Spec.map (CommRingCat.ofHom
        (ConvolutionDual.map R
          (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
            (coordHopfMap f))).toAlgHom.toRingHom)) := by
  have h1 := morphismProperty_hopfSpec_map_left_iff P
    (FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap (coordHopfMap f))
  rw [FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_dualMap] at h1
  exact h1

private lemma surjective_specMap_iff {A B : Type u} [CommRing A] [CommRing B] (ψ : A →+* B) :
    Surjective (Spec.map (CommRingCat.ofHom ψ)) ↔ Function.Surjective (PrimeSpectrum.comap ψ) := by
  rw [AlgebraicGeometry.surjective_iff]
  have h : ∀ x, Spec.map (CommRingCat.ofHom ψ) x = PrimeSpectrum.comap ψ x := fun x ↦ by
    rw [Spec.map_base]; rfl
  exact ⟨fun hs p ↦ by obtain ⟨q, hq⟩ := hs p; exact ⟨q, (h q).symm.trans hq⟩,
    fun hs p ↦ by obtain ⟨q, hq⟩ := hs p; exact ⟨q, (h q).trans hq⟩⟩

private lemma isClosedImmersion_iff_surjective_coordHopfMap {R : Type u} [CommRing R]
    {G H : FiniteGroupScheme R} (f : G ⟶ H) :
    IsClosedImmersion ((forgetToGrp R).map f).hom.hom.left ↔
      Function.Surjective (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap f)) :=
  (morphismProperty_forgetToGrp_left_iff (@IsClosedImmersion) f).trans
    (IsClosedImmersion.hasAffineProperty.SpecMap_iff_of_affineAnd RingHom.surjective_respectsIso _)

private lemma flat_iff_flat_coordHopfMap {R : Type u} [CommRing R]
    {G H : FiniteGroupScheme R} (f : G ⟶ H) :
    Flat ((forgetToGrp R).map f).hom.hom.left ↔
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
        (coordHopfMap f)).toAlgHom.toRingHom.Flat :=
  (morphismProperty_forgetToGrp_left_iff (@Flat) f).trans Flat.SpecMap_iff

private lemma surjective_iff_surjective_comap_coordHopfMap {R : Type u} [CommRing R]
    {G H : FiniteGroupScheme R} (f : G ⟶ H) :
    Surjective ((forgetToGrp R).map f).hom.hom.left ↔
      Function.Surjective (PrimeSpectrum.comap
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
          (coordHopfMap f)).toAlgHom.toRingHom) :=
  (morphismProperty_forgetToGrp_left_iff (@Surjective) f).trans (surjective_specMap_iff _)

private lemma isClosedImmersion_cartierDualMap_iff {R : Type u} [CommRing R]
    {G H : FiniteGroupScheme R} (f : G ⟶ H) :
    IsClosedImmersion ((forgetToGrp R).map (cartierDualMap f)).hom.hom.left ↔
      Function.Surjective (ConvolutionDual.map R
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap f))) :=
  (morphismProperty_cartierDualMap_left_iff (@IsClosedImmersion) f).trans
    (IsClosedImmersion.hasAffineProperty.SpecMap_iff_of_affineAnd RingHom.surjective_respectsIso _)

private lemma flat_cartierDualMap_iff {R : Type u} [CommRing R]
    {G H : FiniteGroupScheme R} (f : G ⟶ H) :
    Flat ((forgetToGrp R).map (cartierDualMap f)).hom.hom.left ↔
      (ConvolutionDual.map R
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
          (coordHopfMap f))).toAlgHom.toRingHom.Flat :=
  (morphismProperty_cartierDualMap_left_iff (@Flat) f).trans Flat.SpecMap_iff

private lemma surjective_cartierDualMap_iff {R : Type u} [CommRing R]
    {G H : FiniteGroupScheme R} (f : G ⟶ H) :
    Surjective ((forgetToGrp R).map (cartierDualMap f)).hom.hom.left ↔
      Function.Surjective (PrimeSpectrum.comap (ConvolutionDual.map R
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
          (coordHopfMap f))).toAlgHom.toRingHom) :=
  (morphismProperty_cartierDualMap_left_iff (@Surjective) f).trans (surjective_specMap_iff _)

private lemma isClosedImmersion_cartierDualMap_field {k : Type u} [Field k]
    {G Q : FiniteGroupScheme k} (π : G ⟶ Q)
    (hflat : Flat ((forgetToGrp k).map π).hom.hom.left)
    (hsurj : Surjective ((forgetToGrp k).map π).hom.hom.left) :
    IsClosedImmersion ((forgetToGrp k).map (cartierDualMap π)).hom.hom.left := by
  rw [isClosedImmersion_cartierDualMap_iff]
  have hf : (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
      (coordHopfMap π)).toAlgHom.toRingHom.Flat :=
    (flat_iff_flat_coordHopfMap π).mp hflat
  have hs : Function.Surjective (PrimeSpectrum.comap
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
        (coordHopfMap π)).toAlgHom.toRingHom) :=
    (surjective_iff_surjective_comap_coordHopfMap π).mp hsurj
  have hinj : Function.Injective
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap π)).toLinearMap :=
    injective_of_flat_of_surjective_comap _ hf hs
  have hdual := LinearMap.dualMap_surjective_iff.mpr hinj
  intro y
  obtain ⟨x, hx⟩ := hdual y.ofConv
  refine ⟨WithConv.toConv x, ?_⟩
  apply WithConv.ofConv_injective
  ext a
  rw [ConvolutionDual.map_apply_apply]
  exact congrArg (fun f ↦ f a) hx

private noncomputable def baseChangeDualCoordIso {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (X : FiniteGroupScheme R) :
    FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange S (coordinateHopfAlgebra R X).dual ≅
      (coordinateHopfAlgebra S
        ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S).obj X)).dual :=
  (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso S (coordinateHopfAlgebra R X)) ≪≫
    FiniteLocallyFreeBicommutativeHopfAlgCat.dualFunctor.mapIso
      ((FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebraBaseChangeNatIso
        (R := R) (S := S)).app (Opposite.op X)).op

private lemma baseChangeDualCoordIso_naturality {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] {G H : FiniteGroupScheme R} (f : G ⟶ H) :
    FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeMap S
        (FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap (coordHopfMap f)) ≫
      (baseChangeDualCoordIso (S := S) H).hom =
    (baseChangeDualCoordIso (S := S) G).hom ≫
      FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap
        (coordHopfMap
          ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S).map f)) := by
  let γ := FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebraBaseChangeNatIso
    (R := R) (S := S)
  let γH : coordinateHopfAlgebra S
        ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S).obj H) ≅
      FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange S (coordinateHopfAlgebra R H) :=
    γ.app (Opposite.op H)
  let γG : coordinateHopfAlgebra S
        ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S).obj G) ≅
      FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange S (coordinateHopfAlgebra R G) :=
    γ.app (Opposite.op G)
  have hnat_γ : coordHopfMap
        ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S).map f) ≫ γG.hom =
      γH.hom ≫ FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeMap S (coordHopfMap f) :=
    γ.hom.naturality f.op
  have hnat_dual_γ : FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap
        (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeMap S (coordHopfMap f)) ≫
      FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap γH.hom =
      FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap γG.hom ≫
        FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap (coordHopfMap
          ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S).map f)) := by
    have h1 := congrArg (fun m ↦ FiniteLocallyFreeBicommutativeHopfAlgCat.dualFunctor.map m.op)
      hnat_γ.symm
    rw [op_comp, Functor.map_comp, op_comp, Functor.map_comp] at h1; exact h1
  have hnat_δ := FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso_hom_naturality
    (R := R) (S := S) (coordHopfMap f)
  change FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeMap S
      (FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap (coordHopfMap f)) ≫
    ((FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso S
        (coordinateHopfAlgebra R H)).hom ≫
      FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap γH.hom) =
    ((FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso S
        (coordinateHopfAlgebra R G)).hom ≫
      FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap γG.hom) ≫
    FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap (coordHopfMap
      ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S).map f))
  rw [← Category.assoc, hnat_δ, Category.assoc, hnat_dual_γ, ← Category.assoc]

private lemma surjective_baseChange_dualMap_of_surjective {R k : Type u} [CommRing R] [Field k]
    [Algebra R k] {G Q : FiniteGroupScheme R} (π : G ⟶ Q)
    (hsurj_dual_k : Function.Surjective
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
        (FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap
          (coordHopfMap
            ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R k).map π))))) :
    Function.Surjective
      ((ConvolutionDual.map R
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
          (coordHopfMap π))).toLinearMap.baseChange k) := by
  let π_k := (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R k).map π
  let eQ := baseChangeDualCoordIso (S := k) Q
  let eG := baseChangeDualCoordIso (S := k) G
  have hcomp_eq := baseChangeDualCoordIso_naturality (S := k) π
  have : IsIso eQ.hom := Iso.isIso_hom eQ
  have : IsIso eG.hom := Iso.isIso_hom eG
  have hbij_right := ConcreteCategory.bijective_of_isIso eQ.hom
  have hbij_left := ConcreteCategory.bijective_of_isIso eG.hom
  have hsurj_bc : Function.Surjective
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
        (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeMap k
          (FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap (coordHopfMap π)))) := by
    have hsurj_rhs : Function.Surjective
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
          (eG.hom ≫ FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap (coordHopfMap π_k))) := by
      rw [FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp]
      exact hsurj_dual_k.comp hbij_left.2
    rw [← hcomp_eq, FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp] at hsurj_rhs
    intro y
    obtain ⟨x, hx⟩ := hsurj_rhs (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom eQ.hom y)
    exact ⟨x, hbij_right.1 hx⟩
  intro y
  obtain ⟨x, hx⟩ := hsurj_bc y
  refine ⟨x, ?_⟩
  have h1 : (ConvolutionDual.map R (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
        (coordHopfMap π))).toLinearMap.baseChange k x =
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
        (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeMap k
          (FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap (coordHopfMap π)))) x := by
    rw [FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_baseChangeMap,
      FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_dualMap]
    refine TensorProduct.inductionOn x (fun r a ↦ ?_)
      (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb])
    rw [LinearMap.baseChange_tmul]
    rfl
  rw [h1, hx]

private lemma surjective_baseChange_dualMap_field {R k : Type u} [CommRing R] [Field k]
    [Algebra R k] {K G Q : FiniteGroupScheme R} {i : K ⟶ G} {π : G ⟶ Q}
    (h : IsShortExact i π) :
    Function.Surjective
      ((ConvolutionDual.map R
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
          (coordHopfMap π))).toLinearMap.baseChange k) := by
  let π_k := (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R k).map π
  have hbcIso := baseChangeFiniteGroupSchemeIso (R := R) k
  have hbc_ex := h.baseChange (algebraMap R k)
  have hleft_bc :
      ((forgetToGrp k).map ((baseChangeFiniteGroupScheme (algebraMap R k)).map π)).hom.hom.left ≫
      ((forgetToGrp k).map (hbcIso.hom.app Q)).hom.hom.left =
      ((forgetToGrp k).map (hbcIso.hom.app G)).hom.hom.left ≫
        ((forgetToGrp k).map π_k).hom.hom.left :=
    congrArg (fun m ↦ ((forgetToGrp k).map m).hom.hom.left) (hbcIso.hom.naturality π)
  have : IsIso ((forgetToGrp k).map (hbcIso.hom.app G)).hom.hom.left :=
    Functor.map_isIso (forgetToGrp k ⋙ Grp.forget _ ⋙ Over.forget _) (hbcIso.hom.app G)
  have : IsIso ((forgetToGrp k).map (hbcIso.hom.app Q)).hom.hom.left :=
    Functor.map_isIso (forgetToGrp k ⋙ Grp.forget _ ⋙ Over.forget _) (hbcIso.hom.app Q)
  have hflat_k : Flat ((forgetToGrp k).map π_k).hom.hom.left :=
    (morphismProperty_of_iso_square (@Flat) hleft_bc).mp hbc_ex.flat_right
  have hsurj_k : Surjective ((forgetToGrp k).map π_k).hom.hom.left :=
    (morphismProperty_of_iso_square (@Surjective) hleft_bc).mp hbc_ex.surjective_right
  have hcl_k : IsClosedImmersion ((forgetToGrp k).map (cartierDualMap π_k)).hom.hom.left :=
    isClosedImmersion_cartierDualMap_field π_k hflat_k hsurj_k
  have hsurj_dual_k : Function.Surjective
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
        (FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap (coordHopfMap π_k))) := by
    rw [FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_dualMap]
    exact (isClosedImmersion_cartierDualMap_iff π_k).mp hcl_k
  exact surjective_baseChange_dualMap_of_surjective π hsurj_dual_k

private lemma isClosedImmersion_cartierDualMap_of_shortExact {R : Type u} [CommRing R]
    {K G Q : FiniteGroupScheme R} {i : K ⟶ G} {π : G ⟶ Q}
    (h : IsShortExact i π) :
    IsClosedImmersion ((forgetToGrp R).map (cartierDualMap π)).hom.hom.left := by
  rw [isClosedImmersion_cartierDualMap_iff]
  let ψ := FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap π)
  change Function.Surjective (ConvolutionDual.map R ψ).toLinearMap
  apply surjective_of_surjective_quotient_maximal (ConvolutionDual.map R ψ).toLinearMap
  intro 𝔪 h𝔪
  let : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  exact surjective_baseChange_dualMap_field (k := R ⧸ 𝔪) h

private lemma isKernel_cartierDual {R : Type u} [CommRing R]
    {K G Q : FiniteGroupScheme R} {i : K ⟶ G} {π : G ⟶ Q}
    (h : IsShortExact i π) {W : FiniteGroupScheme R} (u : W ⟶ cartierDualObj G)
    (hu : u ≫ cartierDualMap i = zeroHom W (cartierDualObj K)) :
    ∃! l : W ⟶ cartierDualObj Q, l ≫ cartierDualMap π = u := by
  let hF := (cartierDuality R).fullyFaithfulFunctor
  let u' : G ⟶ cartierDualObj W := (hF.preimage ((cartierDualDualIso R W).inv ≫ u)).unop
  have hu'_map : cartierDualMap u' = (cartierDualDualIso R W).inv ≫ u := hF.map_preimage _
  have hu' : i ≫ u' = zeroHom K (cartierDualObj W) := by
    apply cartierDualMap_injective
    rw [cartierDualMap_comp, hu'_map, Category.assoc, hu, comp_zeroHom, cartierDualMap_zeroHom]
  obtain ⟨l', hl', hl'_uniq⟩ := h.isCokernel u' hu'
  refine ⟨(cartierDualDualIso R W).hom ≫ cartierDualMap l', ?_, ?_⟩
  · dsimp only
    rw [Category.assoc, ← cartierDualMap_comp, hl', hu'_map, ← Category.assoc,
      Iso.hom_inv_id, Category.id_comp]
  · intro l hl
    let l₁' : Q ⟶ cartierDualObj W := (hF.preimage ((cartierDualDualIso R W).inv ≫ l)).unop
    have hl₁'_map : cartierDualMap l₁' = (cartierDualDualIso R W).inv ≫ l := hF.map_preimage _
    have hl₁' : π ≫ l₁' = u' := by
      apply cartierDualMap_injective
      rw [cartierDualMap_comp, hl₁'_map, Category.assoc, hl, hu'_map]
    have heq : l₁' = l' := hl'_uniq l₁' hl₁'
    have hinv : (cartierDualDualIso R W).inv ≫ l = cartierDualMap l' := by
      rw [← hl₁'_map, heq]
    calc l = (cartierDualDualIso R W).hom ≫ (cartierDualDualIso R W).inv ≫ l := by
          rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      _ = (cartierDualDualIso R W).hom ≫ cartierDualMap l' := by rw [hinv]

open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat in
private lemma isZero_functor_of_unit (L : Type u) [Field L] :
    IsZero
      ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        L).functor.obj (Opposite.op (FiniteLocallyFreeBicommutativeHopfAlgCat.of L L))) := by
  apply isZero_of_finrank_eq_one
  intro s
  let G0 :=
    (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
      L).functor.obj (Opposite.op (FiniteLocallyFreeBicommutativeHopfAlgCat.of L L))
  have h_iso := functorObjIso L (Opposite.op (FiniteLocallyFreeBicommutativeHopfAlgCat.of L L))
  have hIso : IsIso ((forgetToGrp L).map h_iso.inv).hom.hom.left :=
    Functor.map_isIso (forgetToGrp L ⋙ Grp.forget _ ⋙ Over.forget _) h_iso.inv
  have hfr :
      ((hopfSpec (CommRingCat.of L)).obj
        (Opposite.op (_root_.CommHopfAlgCat.of L L))).X.hom.finrank s =
      G0.obj.obj.X.hom.finrank s := by
    have hw : ((forgetToGrp L).map h_iso.inv).hom.hom.left ≫ G0.obj.obj.X.hom =
        ((hopfSpec (CommRingCat.of L)).obj
          (Opposite.op (_root_.CommHopfAlgCat.of L L))).X.hom :=
      Over.w ((forgetToGrp L).map h_iso.inv).hom.hom
    rw [← hw]
    exact congrFun (@Scheme.Hom.finrank_comp_left_of_isIso _ _ _
      ((forgetToGrp L).map h_iso.inv).hom.hom.left G0.obj.obj.X.hom hIso inferInstance
      inferInstance) s
  have h1 : ((hopfSpec (CommRingCat.of L)).obj
      (Opposite.op (_root_.CommHopfAlgCat.of L L))).X.hom.finrank s = 1 := by
    rw [TauCeti.finrank_hopfSpec L (_root_.CommHopfAlgCat.of L L) s,
      Module.rankAtStalk_eq_finrank_of_free]
    exact Module.finrank_self L
  exact hfr.symm.trans h1

private def linearEquivOfHopfIso {L : Type u} [Field L]
    {X Y : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} L} (e : X ≅ Y) :
    X ≃ₗ[L] Y where
  toLinearMap := (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom e.hom).toLinearMap
  invFun := FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom e.inv
  left_inv x := by
    have h := congrArg (fun m ↦ FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom m x)
      e.hom_inv_id
    rw [FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp,
      FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_id, BialgHom.comp_apply,
      BialgHom.id_apply] at h
    exact h
  right_inv y := by
    have h := congrArg (fun m ↦ FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom m y)
      e.inv_hom_id
    rw [FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp,
      FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_id, BialgHom.comp_apply,
      BialgHom.id_apply] at h
    exact h

private lemma finrank_dual_eq_scheme_finrank {L : Type u} [Field L]
    (X : FiniteGroupScheme L) (x0 : Spec (CommRingCat.of L)) :
    Module.finrank L (FiniteLocallyFreeBicommutativeHopfAlgCat.dual
        (coordinateHopfAlgebra L X)) = X.obj.obj.X.hom.finrank x0 := by
  rw [← cartierDualObj_finrank X x0,
    finrank_eq_rankAtStalk_coordinateHopfAlgebra L (cartierDualObj X) x0]
  have hlin := linearEquivOfHopfIso (coordinateHopfAlgebraCartierDualIso L X)
  rw [← hlin.finrank_eq, Module.rankAtStalk_eq_finrank_of_free]
  rfl

private lemma finrank_quotient_kernelHopfIdeal_eq {L : Type u} [Field L]
    {K G Q : FiniteGroupScheme L} {i : K ⟶ G} {π : G ⟶ Q}
    (h : IsShortExact i π) :
    let B := FiniteLocallyFreeBicommutativeHopfAlgCat.dual (coordinateHopfAlgebra L K)
    let A := FiniteLocallyFreeBicommutativeHopfAlgCat.dual (coordinateHopfAlgebra L G)
    let C := FiniteLocallyFreeBicommutativeHopfAlgCat.dual (coordinateHopfAlgebra L Q)
    let f : B ⟶ A := FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap (coordHopfMap i)
    Module.finrank L (A ⧸ Ideal.map
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom f).toAlgHom.toRingHom
      (RingHom.ker (Bialgebra.counitAlgHom L B).toRingHom)) = Module.finrank L C := by
  intro B A C f
  let g : A ⟶ C := FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap (coordHopfMap π)
  let J := CommHopfAlgCat.kernelHopfIdeal f.hom
  let W_alg : _root_.CommHopfAlgCat.{u} L := CommHopfAlgCat.quotient A.obj J
  have hW_fin : Module.Finite L W_alg :=
    Module.Finite.of_surjective
      (CommHopfAlgCat.mkQuotient A.obj J).hom.toLinearMap
      (CommHopfAlgCat.mkQuotient_surjective A.obj J)
  have hW_proj : Module.Projective L W_alg := inferInstance
  have hW_cocomm : Coalgebra.IsCocomm L W_alg := ⟨by
    ext y
    obtain ⟨x, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective A.obj J y
    have hm : TensorProduct.map (CommHopfAlgCat.mkQuotient A.obj J).hom.toLinearMap
        (CommHopfAlgCat.mkQuotient A.obj J).hom.toLinearMap (Coalgebra.comul (R := L) x) =
        Coalgebra.comul (R := L) ((CommHopfAlgCat.mkQuotient A.obj J).hom x) :=
      LinearMap.congr_fun
        (CoalgHom.map_comp_comul (CommHopfAlgCat.mkQuotient A.obj J).hom.toCoalgHom) x
    change TensorProduct.comm L W_alg W_alg (Coalgebra.comul (R := L)
      ((CommHopfAlgCat.mkQuotient A.obj J).hom x)) = _
    rw [← hm]
    have hcomm_map : ∀ t : A ⊗[L] A,
        TensorProduct.comm L W_alg W_alg
          (TensorProduct.map (CommHopfAlgCat.mkQuotient A.obj J).hom.toLinearMap
            (CommHopfAlgCat.mkQuotient A.obj J).hom.toLinearMap t) =
        TensorProduct.map (CommHopfAlgCat.mkQuotient A.obj J).hom.toLinearMap
          (CommHopfAlgCat.mkQuotient A.obj J).hom.toLinearMap (TensorProduct.comm L A A t) :=
      fun t ↦ TensorProduct.inductionOn t (fun a b ↦ by simp)
        (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
    rw [hcomm_map, Coalgebra.comm_comul L x]⟩
  let W_hopf : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} L :=
    ⟨W_alg, (TauCeti.finiteLocallyFreeBicommutativeHopfAlgProperty_iff L W_alg).mpr
      ⟨hW_fin, hW_proj, hW_cocomm⟩⟩
  let q_hopf : A ⟶ W_hopf := ObjectProperty.homMk (CommHopfAlgCat.mkQuotient A.obj J)
  let E :=
    finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat L
  let u_grp : E.functor.obj (Opposite.op W_hopf) ⟶ cartierDualObj G := E.functor.map q_hopf.op
  have htriv := isZero_functor_of_unit L
  have hunit_zero : ∀ {X : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} L},
      E.functor.map (ObjectProperty.homMk (_root_.CommHopfAlgCat.ofHom
          ((Bialgebra.unitBialgHom L X.obj).comp (Bialgebra.counitBialgHom L B.obj))) :
        B ⟶ X).op =
      zeroHom (E.functor.obj (Opposite.op X)) (E.functor.obj (Opposite.op B)) := fun {X} ↦ by
    have hfac : (ObjectProperty.homMk (_root_.CommHopfAlgCat.ofHom
          ((Bialgebra.unitBialgHom L X.obj).comp (Bialgebra.counitBialgHom L B.obj))) : B ⟶ X) =
        (ObjectProperty.homMk (_root_.CommHopfAlgCat.ofHom
          (Bialgebra.counitBialgHom L B.obj)) : B ⟶
            FiniteLocallyFreeBicommutativeHopfAlgCat.of L L) ≫
        (ObjectProperty.homMk (_root_.CommHopfAlgCat.ofHom
          (Bialgebra.unitBialgHom L X.obj)) :
            FiniteLocallyFreeBicommutativeHopfAlgCat.of L L ⟶ X) := rfl
    rw [hfac, op_comp, Functor.map_comp,
      show E.functor.map (ObjectProperty.homMk (_root_.CommHopfAlgCat.ofHom
          (Bialgebra.counitBialgHom L B.obj)) : B ⟶
            FiniteLocallyFreeBicommutativeHopfAlgCat.of L L).op =
        zeroHom _ (E.functor.obj (Opposite.op B)) from htriv.eq_of_src _ _, comp_zeroHom]
  have hu_comp : u_grp ≫ cartierDualMap i = zeroHom _ (cartierDualObj K) := by
    have hf_q : f ≫ q_hopf = ObjectProperty.homMk (_root_.CommHopfAlgCat.ofHom
        ((Bialgebra.unitBialgHom L W_alg).comp (Bialgebra.counitBialgHom L B.obj))) :=
      ObjectProperty.hom_ext _ (CommHopfAlgCat.comp_mkQuotient_kernelHopfIdeal f.hom)
    rw [show u_grp ≫ cartierDualMap i = E.functor.map (f ≫ q_hopf).op from by
      change E.functor.map q_hopf.op ≫ E.functor.map f.op = _; rw [← Functor.map_comp, ← op_comp],
      hf_q]
    exact hunit_zero (X := W_hopf)
  obtain ⟨l_grp, hl_grp, _⟩ := isKernel_cartierDual h u_grp hu_comp
  have hfg_zero : f.hom ≫ g.hom = _root_.CommHopfAlgCat.ofHom
      ((Bialgebra.unitBialgHom L C.obj).comp (Bialgebra.counitBialgHom L B.obj)) := by
    have h0' : E.functor.map (f ≫ g).op =
        E.functor.map ((ObjectProperty.homMk (_root_.CommHopfAlgCat.ofHom
          ((Bialgebra.unitBialgHom L C.obj).comp (Bialgebra.counitBialgHom L B.obj))) :
            B ⟶ C)).op := by
      rw [show E.functor.map (f ≫ g).op = cartierDualMap π ≫ cartierDualMap i from by
        rw [op_comp, Functor.map_comp]; rfl, ← cartierDualMap_comp, h.comp_eq_zero,
        cartierDualMap_zeroHom]
      exact (hunit_zero (X := C)).symm
    exact congrArg (fun m ↦ m.hom) (Quiver.Hom.op_inj (E.functor.map_injective h0'))
  have hJ_le : J.toIdeal ≤ RingHom.ker g.hom.hom.toAlgHom.toRingHom :=
    (CommHopfAlgCat.comp_eq_unit_comp_counit_iff f.hom g.hom).mp hfg_zero
  let r_hopf : W_hopf ⟶ C := ObjectProperty.homMk (CommHopfAlgCat.liftQuotient J g.hom hJ_le)
  have hqr : q_hopf ≫ r_hopf = g :=
    ObjectProperty.hom_ext _ (CommHopfAlgCat.mkQuotient_comp_liftQuotient J g.hom hJ_le)
  let l_grp' : E.functor.obj (Opposite.op W_hopf) ⟶ E.functor.obj (Opposite.op C) := l_grp
  let l_hopf : C ⟶ W_hopf := (E.fullyFaithfulFunctor.preimage l_grp').unop
  have hl_hopf : E.functor.map l_hopf.op = l_grp' := E.fullyFaithfulFunctor.map_preimage l_grp'
  have hgl : g ≫ l_hopf = q_hopf := by
    apply Quiver.Hom.op_inj; apply E.functor.map_injective
    rw [op_comp, Functor.map_comp, hl_hopf]; exact hl_grp
  have hrl : r_hopf ≫ l_hopf = 𝟙 W_hopf := by
    apply ObjectProperty.hom_ext _; apply CommHopfAlgCat.mkQuotient_hom_ext
    have h1 : (q_hopf ≫ (r_hopf ≫ l_hopf)) = q_hopf := by rw [← Category.assoc, hqr, hgl]
    exact (congrArg (fun m ↦ m.hom) h1).trans (Category.comp_id _).symm
  have hlr : l_hopf ≫ r_hopf = 𝟙 C := by
    have hsurj_g : Function.Surjective (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom g) := by
      have hcl := isClosedImmersion_cartierDualMap_field π h.flat_right h.surjective_right
      rw [isClosedImmersion_cartierDualMap_iff] at hcl
      simpa only [g, FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_dualMap] using hcl
    apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext; apply BialgHom.ext; intro y
    obtain ⟨x, rfl⟩ := hsurj_g y
    have h2 := congrArg (fun m ↦ FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom m x)
      (show g ≫ l_hopf ≫ r_hopf = g by rw [← Category.assoc, hgl, hqr])
    rw [FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp] at h2; exact h2
  have hJeq : J.toIdeal = Ideal.map
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom f).toAlgHom.toRingHom
      (RingHom.ker (Bialgebra.counitAlgHom L B).toRingHom) := by
    rw [CommHopfAlgCat.kernelHopfIdeal_toIdeal f.hom, HopfIdeal.augmentation_toIdeal L B.obj]; rfl
  rw [← hJeq]
  exact (linearEquivOfHopfIso (⟨r_hopf, l_hopf, hrl, hlr⟩ : W_hopf ≅ C)).finrank_eq

private lemma flat_cartierDualMap_algClosed {L : Type u} [Field L] [IsAlgClosed L]
    {K G Q : FiniteGroupScheme L} {i : K ⟶ G} {π : G ⟶ Q}
    (h : IsShortExact i π) :
    (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
      (FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap
        (coordHopfMap i))).toAlgHom.toRingHom.Flat := by
  let B := FiniteLocallyFreeBicommutativeHopfAlgCat.dual (coordinateHopfAlgebra L K)
  let A := FiniteLocallyFreeBicommutativeHopfAlgCat.dual (coordinateHopfAlgebra L G)
  let f : B ⟶ A := FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap (coordHopfMap i)
  have hsurj_i : Function.Surjective
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap i)) :=
    (isClosedImmersion_iff_surjective_coordHopfMap i).mp h.isClosedImmersion_left
  have hinj_f : Function.Injective (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom f) := by
    rw [FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_dualMap]
    intro x y hxy
    apply WithConv.ofConv_injective
    ext a
    obtain ⟨b, rfl⟩ := hsurj_i a
    have hxy' := congrArg (fun z ↦ z.ofConv b) hxy
    rw [ConvolutionDual.map_apply_apply, ConvolutionDual.map_apply_apply] at hxy'
    exact hxy'
  have hdim_mul : Module.finrank L A = Module.finrank L B *
      Module.finrank L (A ⧸ Ideal.map
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom f).toAlgHom.toRingHom
        (RingHom.ker (Bialgebra.counitAlgHom L B).toRingHom)) := by
    rw [finrank_quotient_kernelHopfIdeal_eq h]
    let x0 : Spec (CommRingCat.of L) := IsLocalRing.closedPoint L
    rw [finrank_dual_eq_scheme_finrank G x0, finrank_dual_eq_scheme_finrank K x0,
      finrank_dual_eq_scheme_finrank Q x0, h.finrank_eq_mul x0]
  exact flat_of_hopf_inj_algClosed
    (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom f) hinj_f hdim_mul

private lemma flat_of_baseChange_field_extension {k L B A : Type u} [Field k] [Field L]
    [Algebra k L] [CommRing B] [CommRing A] [Algebra k B] [Algebra k A]
    (φ : B →ₐ[k] A)
    (hflat : (Algebra.TensorProduct.map (AlgHom.id k L) φ).toRingHom.Flat) :
    φ.toRingHom.Flat := by
  let : Algebra B A := φ.toRingHom.toAlgebra
  have : IsScalarTower k B A :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  have : Module.FaithfullyFlat k L :=
    Module.FaithfullyFlat.of_comap_surjective fun _ ↦
      ⟨⟨⊥, Ideal.isPrime_bot⟩, Subsingleton.elim _ _⟩
  let eCommB : (B ⊗[k] L) ≃ₐ[k] (L ⊗[k] B) := Algebra.TensorProduct.comm k B L
  let eCommA : (A ⊗[k] L) ≃ₐ[k] (L ⊗[k] A) := Algebra.TensorProduct.comm k A L
  let ψ_BL : (B ⊗[k] L) →+* (A ⊗[k] L) :=
    (Algebra.TensorProduct.map φ (AlgHom.id k L)).toRingHom
  have hflat_BL : ψ_BL.Flat := by
    have hcomp : ψ_BL = eCommA.symm.toRingHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id k L) φ).toRingHom.comp eCommB.toRingHom) := by
      apply RingHom.ext
      intro x
      refine TensorProduct.inductionOn x (fun b l ↦ ?_)
        (fun x₁ x₂ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂])
      change φ b ⊗ₜ[k] l = eCommA.symm
        ((Algebra.TensorProduct.map (AlgHom.id k L) φ) (eCommB (b ⊗ₜ[k] l)))
      rw [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Algebra.TensorProduct.comm_symm, Algebra.TensorProduct.comm_tmul]
    rw [hcomp]
    exact RingHom.Flat.comp
      (RingHom.Flat.comp (RingHom.Flat.of_bijective eCommB.bijective) hflat)
      (RingHom.Flat.of_bijective eCommA.symm.bijective)
  let : Algebra (B ⊗[k] L) (A ⊗[k] L) := ψ_BL.toAlgebra
  have : Module.Flat (B ⊗[k] L) (A ⊗[k] L) := hflat_BL
  let e0 : ((B ⊗[k] L) ⊗[B] A) ≃ₗ[B] (A ⊗[k] L) :=
    (TensorProduct.comm B (B ⊗[k] L) A).trans
      (Algebra.TensorProduct.cancelBaseChange k B B A L).toLinearEquiv
  have he0_tmul : ∀ (b : B) (l : L) (a : A), e0 ((b ⊗ₜ[k] l) ⊗ₜ[B] a) = (b • a) ⊗ₜ[k] l := by
    intro b l a; rfl
  let eCancel : ((B ⊗[k] L) ⊗[B] A) ≃ₗ[B ⊗[k] L] (A ⊗[k] L) :=
    { toFun := e0
      invFun := e0.symm
      left_inv := e0.left_inv
      right_inv := e0.right_inv
      map_add' := e0.map_add
      map_smul' := fun r x ↦ by
        refine TensorProduct.inductionOn r ?_ ?_
        · intro b l
          refine TensorProduct.inductionOn x ?_ ?_
          · intro t a
            refine TensorProduct.inductionOn t ?_ ?_
            · intro b' l'
              rw [TensorProduct.smul_tmul', smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul,
                RingHom.id_apply, Algebra.smul_def, he0_tmul, he0_tmul]
              change ((b * b') • a) ⊗ₜ[k] (l * l') = ψ_BL (b ⊗ₜ[k] l) * ((b' • a) ⊗ₜ[k] l')
              simp only [ψ_BL, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
                Algebra.TensorProduct.tmul_mul_tmul, Algebra.smul_def]
              rw [map_mul, mul_assoc]; rfl
            · intro t₁ t₂ h₁ h₂
              rw [TensorProduct.add_tmul, smul_add, map_add, map_add, smul_add, h₁, h₂]
          · intro x₁ x₂ h₁ h₂
            rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
        · intro r₁ r₂ h₁ h₂
          rw [add_smul, map_add, h₁, h₂, RingHom.id_apply, RingHom.id_apply, RingHom.id_apply,
            ← add_smul] }
  have : Module.Flat (B ⊗[k] L) ((B ⊗[k] L) ⊗[B] A) :=
    Module.Flat.of_linearEquiv eCancel
  exact Module.Flat.of_flat_tensorProduct B A (B ⊗[k] L)

private lemma flat_and_surjective_cartierDualMap_field {k : Type u} [Field k]
    {K G Q : FiniteGroupScheme k} {i : K ⟶ G} {π : G ⟶ Q}
    (h : IsShortExact i π) :
    Flat ((forgetToGrp k).map (cartierDualMap i)).hom.hom.left ∧
      Surjective ((forgetToGrp k).map (cartierDualMap i)).hom.hom.left := by
  have hsurj_i : Function.Surjective
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap i)) :=
    (isClosedImmersion_iff_surjective_coordHopfMap i).mp h.isClosedImmersion_left
  let B_k := FiniteLocallyFreeBicommutativeHopfAlgCat.dual (coordinateHopfAlgebra k K)
  let A_k := FiniteLocallyFreeBicommutativeHopfAlgCat.dual (coordinateHopfAlgebra k G)
  let f_k : B_k ⟶ A_k := FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap (coordHopfMap i)
  let φ := ConvolutionDual.map k
    (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap i))
  have hinj_φ : Function.Injective φ := by
    intro x y hxy
    apply WithConv.ofConv_injective
    ext a
    obtain ⟨b, rfl⟩ := hsurj_i a
    have hxy' := congrArg (fun z ↦ z.ofConv b) hxy
    rw [ConvolutionDual.map_apply_apply, ConvolutionDual.map_apply_apply] at hxy'
    exact hxy'
  have hsurj_comap : Function.Surjective (PrimeSpectrum.comap φ.toAlgHom.toRingHom) := by
    let : Algebra B_k A_k := φ.toAlgHom.toRingHom.toAlgebra
    have : IsScalarTower k B_k A_k :=
      IsScalarTower.of_algebraMap_eq fun r ↦ (φ.toAlgHom.commutes r).symm
    have hfin : Module.Finite B_k A_k := Module.Finite.of_restrictScalars_finite k B_k A_k
    have hint : Algebra.IsIntegral B_k A_k := Algebra.IsIntegral.of_finite B_k A_k
    intro P
    have hbot : (⊥ : Ideal A_k).under B_k ≤ P.asIdeal := by
      intro b hb
      rw [hinj_φ ((Ideal.mem_bot.mp hb).trans (map_zero φ).symm)]
      exact P.asIdeal.zero_mem
    obtain ⟨P', _, hP'prime, hP'under⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral P.asIdeal (⊥ : Ideal A_k) hbot
    exact ⟨⟨P', hP'prime⟩, PrimeSpectrum.ext hP'under⟩
  refine ⟨?_, (surjective_cartierDualMap_iff i).mpr hsurj_comap⟩
  rw [flat_cartierDualMap_iff]
  let L := AlgebraicClosure k
  let β := baseChangeFiniteGroupSchemeIso (R := k) L
  have hL : IsShortExact
      ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor k L).map i)
      ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor k L).map π) :=
    (h.baseChange (algebraMap k L)).of_iso (β.app K) (β.app G) (β.app Q)
      (β.hom.naturality i).symm (β.hom.naturality π).symm
  let i_L := (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor k L).map i
  let f_L := FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap (coordHopfMap i_L)
  have hflat_fL :
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom f_L).toAlgHom.toRingHom.Flat :=
    flat_cartierDualMap_algClosed hL
  let eK := baseChangeDualCoordIso (S := L) K
  let eG := baseChangeDualCoordIso (S := L) G
  have hsq := baseChangeDualCoordIso_naturality (S := L) i
  have hflat_bc : (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
      (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeMap L f_k)).toAlgHom.toRingHom.Flat := by
    let rK := RingEquiv.ofBijective
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom eK.hom).toAlgHom.toRingHom
      (linearEquivOfHopfIso eK).bijective
    let rG := RingEquiv.ofBijective
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom eG.hom).toAlgHom.toRingHom
      (linearEquivOfHopfIso eG).bijective
    have hr : (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
        (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeMap L f_k)).toAlgHom.toRingHom =
        rG.symm.toRingHom.comp
          ((FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom f_L).toAlgHom.toRingHom.comp
            rK.toRingHom) := by
      apply RingHom.ext
      intro x
      apply rG.injective
      rw [RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
      have hsq_x := congrArg (fun m ↦ FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom m x) hsq
      rw [FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp,
        FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp] at hsq_x
      exact hsq_x
    rw [hr]
    exact RingHom.Flat.comp (RingHom.Flat.comp (RingHom.Flat.of_bijective rK.bijective) hflat_fL)
      (RingHom.Flat.of_bijective rG.symm.bijective)
  have hflat_map : (Algebra.TensorProduct.map (AlgHom.id k L) φ.toAlgHom).toRingHom.Flat := by
    have heq : (Algebra.TensorProduct.map (AlgHom.id k L) φ.toAlgHom).toRingHom =
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
          (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeMap L f_k)).toAlgHom.toRingHom := by
      apply RingHom.ext
      intro x
      refine TensorProduct.inductionOn x (fun c b ↦ ?_)
        (fun x₁ x₂ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂])
      rw [FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_baseChangeMap,
        FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_dualMap]
      rfl
    rw [heq]
    exact hflat_bc
  exact flat_of_baseChange_field_extension φ.toAlgHom hflat_map

private lemma morphismProperty_overPullback_cartierDual {R : Type u} [CommRing R]
    {K G : FiniteGroupScheme R} {i : K ⟶ G}
    (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {κ : Type u} [Field κ] (φ : R →+* κ)
    (hP : P ((forgetToGrp κ).map
      (cartierDualMap ((baseChangeFiniteGroupScheme φ).map i))).hom.hom.left) :
    P (((Over.pullback (Spec.map (CommRingCat.ofHom φ))).mapGrp.map
      ((forgetToGrp R).map (cartierDualMap i))).hom.hom.left) := by
  have hleft_cd : ((forgetToGrp κ).map
        (cartierDualMap ((baseChangeFiniteGroupScheme φ).map i))).hom.hom.left ≫
      ((forgetToGrp κ).map (baseChangeCartierDualIso φ K).hom).hom.hom.left =
      ((forgetToGrp κ).map (baseChangeCartierDualIso φ G).hom).hom.hom.left ≫
        ((forgetToGrp κ).map
          ((baseChangeFiniteGroupScheme φ).map (cartierDualMap i))).hom.hom.left :=
    congrArg (fun m ↦ ((forgetToGrp κ).map m).hom.hom.left)
      (baseChangeCartierDualIso_hom_naturality φ i)
  have : IsIso ((forgetToGrp κ).map (baseChangeCartierDualIso φ K).hom).hom.hom.left :=
    Functor.map_isIso (forgetToGrp κ ⋙ Grp.forget _ ⋙ Over.forget _)
      (baseChangeCartierDualIso φ K).hom
  have : IsIso ((forgetToGrp κ).map (baseChangeCartierDualIso φ G).hom).hom.hom.left :=
    Functor.map_isIso (forgetToGrp κ ⋙ Grp.forget _ ⋙ Over.forget _)
      (baseChangeCartierDualIso φ G).hom
  have hP_bc : P ((forgetToGrp κ).map
      ((baseChangeFiniteGroupScheme φ).map (cartierDualMap i))).hom.hom.left :=
    (morphismProperty_of_iso_square P hleft_cd).mp hP
  let α := baseChangeForgetToGrpIso φ
  have hleft_α : ((forgetToGrp κ).map ((baseChangeFiniteGroupScheme φ).map
        (cartierDualMap i))).hom.hom.left ≫
      (α.hom.app (cartierDualObj K)).hom.hom.left =
      (α.hom.app (cartierDualObj G)).hom.hom.left ≫
        (((Over.pullback (Spec.map (CommRingCat.ofHom φ))).mapGrp.map
          ((forgetToGrp R).map (cartierDualMap i))).hom.hom.left) :=
    congrArg (fun m ↦ m.hom.hom.left) (α.hom.naturality (cartierDualMap i))
  have : IsIso (α.hom.app (cartierDualObj G)).hom.hom.left :=
    Functor.map_isIso (Grp.forget _ ⋙ Over.forget _) (α.hom.app (cartierDualObj G))
  have : IsIso (α.hom.app (cartierDualObj K)).hom.hom.left :=
    Functor.map_isIso (Grp.forget _ ⋙ Over.forget _) (α.hom.app (cartierDualObj K))
  exact (morphismProperty_of_iso_square P hleft_α).mp hP_bc

private lemma flat_pullback_fiberι_of_spec_iso {R : Type u} [CommRing R]
    {X Y : FiniteGroupScheme R} (m : X ⟶ Y) (s : Spec (CommRingCat.of R))
    {κ : Type u} [Field κ] (φ : R →+* κ)
    (eRes : Spec ((Spec (CommRingCat.of R)).residueField s) ≅ Spec (CommRingCat.of κ))
    (hspec : eRes.hom ≫ Spec.map (CommRingCat.ofHom φ) =
      (Spec (CommRingCat.of R)).fromSpecResidueField s)
    (hfl_pb : Flat (((Over.pullback (Spec.map (CommRingCat.ofHom φ))).mapGrp.map
      ((forgetToGrp R).map m)).hom.hom.left)) :
    Flat (pullback.snd ((forgetToGrp R).map m).hom.hom.left (Y.obj.obj.X.hom.fiberι s)) := by
  let f := ((forgetToGrp R).map m).hom.hom.left
  let g := Y.obj.obj.X.hom
  have hfg : f ≫ g = X.obj.obj.X.hom := Over.w ((forgetToGrp R).map m).hom.hom
  have hpb_bot0 : IsPullback (g.fiberι s) (g.fiberToSpecResidueField s) g
      ((Spec (CommRingCat.of R)).fromSpecResidueField s) :=
    IsPullback.of_hasPullback g ((Spec (CommRingCat.of R)).fromSpecResidueField s)
  have hpb_bot : IsPullback (g.fiberι s) (g.fiberToSpecResidueField s ≫ eRes.hom) g
      (Spec.map (CommRingCat.ofHom φ)) :=
    hpb_bot0.of_iso (Iso.refl _) (Iso.refl _) eRes (Iso.refl _)
      (by simp) (by simp) (by simp) (by simpa using hspec.symm)
  have hpb_top : IsPullback (pullback.fst f (g.fiberι s)) (pullback.snd f (g.fiberι s))
      f (g.fiberι s) :=
    IsPullback.of_hasPullback f (g.fiberι s)
  have hpb_tot : IsPullback (pullback.fst f (g.fiberι s))
      (pullback.snd f (g.fiberι s) ≫ g.fiberToSpecResidueField s ≫ eRes.hom)
      X.obj.obj.X.hom (Spec.map (CommRingCat.ofHom φ)) := by
    rw [← hfg]; exact hpb_top.paste_vert hpb_bot
  let eTop : pullback f (g.fiberι s) ≅
      pullback X.obj.obj.X.hom (Spec.map (CommRingCat.ofHom φ)) :=
    hpb_tot.isoPullback
  let eBot : g.fiber s ≅ pullback g (Spec.map (CommRingCat.ofHom φ)) :=
    hpb_bot.isoPullback
  let pbMap : pullback X.obj.obj.X.hom (Spec.map (CommRingCat.ofHom φ)) ⟶
      pullback g (Spec.map (CommRingCat.ofHom φ)) :=
    ((Over.pullback (Spec.map (CommRingCat.ofHom φ))).mapGrp.map
      ((forgetToGrp R).map m)).hom.hom.left
  have hcomm : pullback.snd f (g.fiberι s) ≫ eBot.hom = eTop.hom ≫ pbMap := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc,
        show pbMap ≫ pullback.fst g (Spec.map (CommRingCat.ofHom φ)) =
          pullback.fst X.obj.obj.X.hom (Spec.map (CommRingCat.ofHom φ)) ≫ f from
          pullback.lift_fst _ _ _]
      dsimp only [eTop, eBot]
      rw [← Category.assoc hpb_tot.isoPullback.hom, hpb_tot.isoPullback_hom_fst,
        hpb_bot.isoPullback_hom_fst, pullback.condition]
    · rw [Category.assoc, Category.assoc,
        show pbMap ≫ pullback.snd g (Spec.map (CommRingCat.ofHom φ)) =
          pullback.snd X.obj.obj.X.hom (Spec.map (CommRingCat.ofHom φ)) from
          pullback.lift_snd _ _ _]
      dsimp only [eTop, eBot]
      rw [hpb_tot.isoPullback_hom_snd, hpb_bot.isoPullback_hom_snd]
  exact (morphismProperty_of_iso_square (@Flat) hcomm).mpr hfl_pb

private lemma exists_preimage_of_surjective_spec_iso {R : Type u} [CommRing R]
    {X Y : FiniteGroupScheme R} (m : X ⟶ Y) (y : Y.obj.obj.X.left)
    {κ : Type u} [Field κ] (φ : R →+* κ)
    (eRes : Spec ((Spec (CommRingCat.of R)).residueField (Y.obj.obj.X.hom y)) ≅
      Spec (CommRingCat.of κ))
    (hspec : eRes.hom ≫ Spec.map (CommRingCat.ofHom φ) =
      (Spec (CommRingCat.of R)).fromSpecResidueField (Y.obj.obj.X.hom y))
    (hsurj_pb : Surjective (((Over.pullback (Spec.map (CommRingCat.ofHom φ))).mapGrp.map
      ((forgetToGrp R).map m)).hom.hom.left)) :
    ∃ x : X.obj.obj.X.left, ((forgetToGrp R).map m).hom.hom.left x = y := by
  let f : X.obj.obj.X.left ⟶ Y.obj.obj.X.left := ((forgetToGrp R).map m).hom.hom.left
  let g := Y.obj.obj.X.hom
  let s := g y
  have hpb_bot0 : IsPullback (g.fiberι s) (g.fiberToSpecResidueField s) g
      ((Spec (CommRingCat.of R)).fromSpecResidueField s) :=
    IsPullback.of_hasPullback g ((Spec (CommRingCat.of R)).fromSpecResidueField s)
  have hpb_bot : IsPullback (g.fiberι s) (g.fiberToSpecResidueField s ≫ eRes.hom) g
      (Spec.map (CommRingCat.ofHom φ)) :=
    hpb_bot0.of_iso (Iso.refl _) (Iso.refl _) eRes (Iso.refl _) (by simp) (by simp) (by simp)
      (by simpa using hspec.symm)
  let pbMap : pullback X.obj.obj.X.hom (Spec.map (CommRingCat.ofHom φ)) ⟶
      pullback g (Spec.map (CommRingCat.ofHom φ)) :=
    ((Over.pullback (Spec.map (CommRingCat.ofHom φ))).mapGrp.map
      ((forgetToGrp R).map m)).hom.hom.left
  let yfib := hpb_bot.isoPullback.hom (g.asFiber y)
  obtain ⟨xfib, hxfib⟩ := (show Surjective pbMap from hsurj_pb).surj yfib
  refine ⟨pullback.fst X.obj.obj.X.hom (Spec.map (CommRingCat.ofHom φ)) xfib, ?_⟩
  have h2 := congrArg (fun k ↦ k xfib)
    (show pbMap ≫ pullback.fst g (Spec.map (CommRingCat.ofHom φ)) =
      pullback.fst X.obj.obj.X.hom (Spec.map (CommRingCat.ofHom φ)) ≫ f from
      pullback.lift_fst _ _ _)
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h2
  have h3 := congrArg (fun k ↦ k (g.asFiber y)) hpb_bot.isoPullback_hom_fst
  rw [Scheme.Hom.comp_apply] at h3
  rw [← h2, hxfib, h3, g.fiberι_asFiber y]

/-- Cartier duality sends every short exact sequence `0 → K →[i] G →[π] Q → 0` of finite locally
free commutative group schemes over any commutative ring `R` to a short exact sequence
`0 → Q^D →[π^D] G^D →[i^D] K^D → 0`. -/
theorem IsShortExact.cartierDual {R : Type u} [CommRing R]
    {K G Q : FiniteGroupScheme R} {i : K ⟶ G} {π : G ⟶ Q}
    (h : IsShortExact i π) :
    IsShortExact (cartierDualMap π) (cartierDualMap i) where
  comp_eq_zero := by rw [← cartierDualMap_comp, h.comp_eq_zero, cartierDualMap_zeroHom]
  isClosedImmersion_left := isClosedImmersion_cartierDualMap_of_shortExact h
  flat_right := by
    let f := ((forgetToGrp R).map (cartierDualMap i)).hom.hom.left
    let g := (cartierDualObj K).obj.obj.X.hom
    have : IsFinite f := isFinite_forgetToGrp_map (cartierDualMap i)
    have : LocallyOfFinitePresentation f :=
      locallyOfFinitePresentation_forgetToGrp_map (cartierDualMap i)
    have hfg : f ≫ g = (cartierDualObj G).obj.obj.X.hom :=
      ((forgetToGrp R).map (cartierDualMap i)).hom.hom.w
    have : Flat (f ≫ g) := by rw [hfg]; infer_instance
    change Flat f
    refine AlgebraicGeometry.Scheme.Hom.flat_of_flat_pullback_fiberι f g fun s ↦ ?_
    have : s.asIdeal.IsPrime := s.isPrime
    let φ : R →+* s.asIdeal.ResidueField := algebraMap R _
    exact flat_pullback_fiberι_of_spec_iso (cartierDualMap i) s φ
      (Scheme.Spec.mapIso (Scheme.Spec.residueFieldIso (CommRingCat.of R) s).op).symm
      (Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (R := CommRingCat.of R) (x := s))
      (morphismProperty_overPullback_cartierDual (@Flat) φ
        (flat_and_surjective_cartierDualMap_field (h.baseChange φ)).1)
  surjective_right := ⟨fun y ↦ by
    let s := (cartierDualObj K).obj.obj.X.hom y
    have : s.asIdeal.IsPrime := s.isPrime
    let φ : R →+* s.asIdeal.ResidueField := algebraMap R _
    exact exists_preimage_of_surjective_spec_iso (cartierDualMap i) y φ
      (Scheme.Spec.mapIso (Scheme.Spec.residueFieldIso (CommRingCat.of R) s).op).symm
      (Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (R := CommRingCat.of R) (x := s))
      (morphismProperty_overPullback_cartierDual (@Surjective) φ
        (flat_and_surjective_cartierDualMap_field (h.baseChange φ)).2)⟩
  isKernel := fun u hu ↦ isKernel_cartierDual h u hu

end CartierExactness

section SerreDual

variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] {h h₁ h₂ h₃ : ℕ}

private lemma eqToHom_incl (G : BarsottiTateGroup R p h) {a b : ℕ} (hab : a = b) :
    eqToHom (congrArg G.level hab) ≫ G.incl b =
      G.incl a ≫ eqToHom (congrArg G.level (congrArg (· + 1) hab)) := by subst hab; simp

private lemma proj_eqToHom (G : BarsottiTateGroup R p h) (k : ℕ) {a b : ℕ} (hab : a = b) :
    G.proj k a ≫ eqToHom (congrArg G.level hab) =
      eqToHom (congrArg G.level (congrArg (k + ·) hab)) ≫ G.proj k b := by subst hab; simp

private lemma hom_app_eqToHom {G : BarsottiTateGroup R p h₁} {H : BarsottiTateGroup R p h₂}
    (f : BarsottiTateHom G H) {a b : ℕ} (hab : a = b) :
    f.app a ≫ eqToHom (congrArg H.level hab) =
      eqToHom (congrArg G.level hab) ≫ f.app b := by subst hab; simp

private lemma BarsottiTateGroup.proj_succ_eq (G : BarsottiTateGroup R p h) (m n : ℕ) :
    eqToHom (congrArg G.level (by omega : m + 1 + n = 1 + (m + n))) ≫
      G.proj 1 (m + n) ≫ G.proj m n = G.proj (m + 1) n := by
  apply G.proj_unique (m + 1) n
  have h1 : G.proj m n ≫ G.inclAdd n m =
      mulBy (G.level (m + n)) (p ^ m) ≫ eqToHom (congrArg G.level (Nat.add_comm m n)) := by
    have := congrArg (· ≫ eqToHom (congrArg G.level (Nat.add_comm m n))) (G.proj_comp_inclAdd m n)
    simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using this
  have h2 := eqToHom_incl G (Nat.add_comm m n)
  have h3 : G.proj 1 (m + n) ≫ G.incl (m + n) ≫
      eqToHom (congrArg G.level (Nat.add_comm (m + n) 1)) =
      mulBy (G.level (1 + (m + n))) (p ^ 1) := by
    simpa only [inclAdd_one] using G.proj_comp_inclAdd 1 (m + n)
  have hpow : p ^ 1 * p ^ m = p ^ (m + 1) := by rw [pow_one, pow_succ']
  simp only [inclAdd_succ, Category.assoc]
  rw [← Category.assoc (G.proj m n), h1, Category.assoc,
    ← Category.assoc (eqToHom (congrArg G.level (Nat.add_comm m n))), h2,
    Category.assoc, eqToHom_trans,
    show eqToHom (congrArg G.level (by omega : m + n + 1 = m + 1 + n)) =
      eqToHom (congrArg G.level (Nat.add_comm (m + n) 1)) ≫
        eqToHom (congrArg G.level (by omega : 1 + (m + n) = m + 1 + n)) from
      (eqToHom_trans _ _).symm,
    ← Category.assoc (mulBy _ (p ^ m)), ← mulBy_naturality (G.incl (m + n)) (p ^ m),
    Category.assoc, ← Category.assoc (mulBy _ (p ^ m)),
    ← mulBy_naturality (eqToHom (congrArg G.level (Nat.add_comm (m + n) 1))) (p ^ m),
    Category.assoc, ← Category.assoc (G.proj 1 (m + n)),
    ← Category.assoc (G.proj 1 (m + n) ≫ G.incl (m + n)), Category.assoc (G.proj 1 (m + n)), h3,
    ← Category.assoc (mulBy _ (p ^ 1)), ← mulBy_mul, hpow,
    ← mulBy_naturality (eqToHom (congrArg G.level (by omega : 1 + (m + n) = m + 1 + n))) _,
    ← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp]

private lemma serreDual_inclAdd (G : BarsottiTateGroup R p h) (n : ℕ) :
    ∀ m : ℕ, inclAdd (fun k ↦ cartierDualMap
      (eqToHom (congrArg G.level (Nat.add_comm k 1)) ≫ G.proj 1 k)) n m =
      cartierDualMap (eqToHom (congrArg G.level (Nat.add_comm n m)) ≫ G.proj m n)
  | 0 => by
      rw [inclAdd_zero, G.proj_zero_left n, eqToHom_trans, eqToHom_refl, cartierDualMap_id]; rfl
  | m + 1 => by
      rw [inclAdd_succ, serreDual_inclAdd G n m, ← cartierDualMap_comp]
      congr 1
      rw [Category.assoc, ← Category.assoc (G.proj 1 (n + m)),
        proj_eqToHom G 1 (Nat.add_comm n m), ← Category.assoc (eqToHom _),
        ← Category.assoc (eqToHom _), eqToHom_trans,
        show eqToHom (congrArg G.level (by omega : n + (m + 1) = 1 + (m + n))) =
          eqToHom (congrArg G.level (Nat.add_comm n (m + 1))) ≫
            eqToHom (congrArg G.level (by omega : m + 1 + n = 1 + (m + n))) from
          (eqToHom_trans _ _).symm,
        Category.assoc, Category.assoc, G.proj_succ_eq m n]

/-- The **Serre dual** (Cartier dual) `G^D` of a Barsotti-Tate group `G` of height `h` over `R`:
at level `n` it is `(G[p^n])^D`, with transitions dual to the projections `G[p^{n+1}] ↠ G[p^n]`
and projections dual to the inclusions `G[p^m] ↪ G[p^{n+m}]`. -/
@[expose] noncomputable def serreDual (G : BarsottiTateGroup R p h) :
    BarsottiTateGroup R p h where
  level n := cartierDualObj (G.level n)
  incl n := cartierDualMap (eqToHom (congrArg G.level (Nat.add_comm n 1)) ≫ G.proj 1 n)
  proj n m := cartierDualMap (G.inclAdd m n ≫ eqToHom (congrArg G.level (Nat.add_comm m n)))
  order_eq n x := by rw [cartierDualObj_finrank, G.order_eq n x]
  proj_comp_inclAdd n m := by
    rw [serreDual_inclAdd G m n, ← cartierDualMap_eqToHom (congrArg G.level (Nat.add_comm n m)),
      ← cartierDualMap_comp, ← cartierDualMap_comp, Category.assoc, Category.assoc,
      ← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp,
      G.proj_comp_inclAdd n m, cartierDualMap_mulBy]
  exact_seq n m := by
    rw [serreDual_inclAdd G n m]
    refine (G.exact_seq m n).cartierDual.of_iso (Iso.refl _)
      (eqToIso (congrArg (fun k ↦ cartierDualObj (G.level k)) (Nat.add_comm m n))) (Iso.refl _)
      ?_ ?_
    · rw [Iso.refl_hom, Category.id_comp, eqToIso.hom,
        ← cartierDualMap_eqToHom (congrArg G.level (Nat.add_comm n m)), ← cartierDualMap_comp]
    · rw [Iso.refl_hom, Category.comp_id, eqToIso.hom,
        ← cartierDualMap_eqToHom (congrArg G.level (Nat.add_comm n m)), ← cartierDualMap_comp,
        Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Contravariant action of Serre duality on homomorphisms of Barsotti-Tate groups. -/
@[expose] noncomputable def serreDualMap {G : BarsottiTateGroup R p h₁}
    {H : BarsottiTateGroup R p h₂} (f : BarsottiTateHom G H) :
    BarsottiTateHom (serreDual H) (serreDual G) where
  app n := cartierDualMap (f.app n)
  comm_incl n := by
    change cartierDualMap (f.app n) ≫ cartierDualMap (eqToHom _ ≫ G.proj 1 n) =
      cartierDualMap (eqToHom _ ≫ H.proj 1 n) ≫ cartierDualMap (f.app (n + 1))
    rw [← cartierDualMap_comp, ← cartierDualMap_comp, Category.assoc, ← f.comm_proj 1 n,
      ← Category.assoc, ← hom_app_eqToHom f (Nat.add_comm n 1), Category.assoc]

/-- Level-`n` action of `serreDualMap f`. -/
theorem serreDualMap_app {G : BarsottiTateGroup R p h₁} {H : BarsottiTateGroup R p h₂}
    (f : BarsottiTateHom G H) (n : ℕ) : (serreDualMap f).app n = cartierDualMap (f.app n) := rfl

@[simp] theorem serreDualMap_id (G : BarsottiTateGroup R p h) :
    serreDualMap (BarsottiTateHom.id G) = BarsottiTateHom.id (serreDual G) :=
  BarsottiTateHom.ext fun n ↦ cartierDualMap_id (G.level n)

@[simp] theorem serreDualMap_comp {G : BarsottiTateGroup R p h₁} {H : BarsottiTateGroup R p h₂}
    {K : BarsottiTateGroup R p h₃} (f : BarsottiTateHom G H) (g : BarsottiTateHom H K) :
    serreDualMap (f.comp g) = (serreDualMap g).comp (serreDualMap f) :=
  BarsottiTateHom.ext fun n ↦ cartierDualMap_comp (f.app n) (g.app n)

@[simp] theorem serreDualMap_add {G : BarsottiTateGroup R p h₁} {H : BarsottiTateGroup R p h₂}
    (f g : BarsottiTateHom G H) :
    serreDualMap (f + g) = serreDualMap f + serreDualMap g :=
  BarsottiTateHom.ext fun n ↦ cartierDualMap_addHom (f.app n) (g.app n)

@[simp] theorem serreDualMap_padicInt_smul {G : BarsottiTateGroup R p h₁}
    {H : BarsottiTateGroup R p h₂} (a : ℤ_[p]) (f : BarsottiTateHom G H) :
    serreDualMap (a • f) = a • serreDualMap f :=
  BarsottiTateHom.ext fun n ↦ by
    rw [serreDualMap_app, BarsottiTateHom.padicInt_smul_app, BarsottiTateHom.padicInt_smul_app,
      cartierDualMap_nsmulHom, serreDualMap_app]; rfl

/-- `ℤ_[p]`-linear map induced by Serre duality on `Hom(G, H) → Hom(H^D, G^D)`. -/
noncomputable def serreDualLinearMap (G : BarsottiTateGroup R p h₁)
    (H : BarsottiTateGroup R p h₂) :
    BarsottiTateHom G H →ₗ[ℤ_[p]] BarsottiTateHom (serreDual H) (serreDual G) where
  toFun := serreDualMap
  map_add' := serreDualMap_add
  map_smul' := serreDualMap_padicInt_smul

/-- Serre duality is a `ℤ_[p]`-linear equivalence `Hom(G, H) ≃ₗ[ℤ_[p]] Hom(H^D, G^D)`. -/
noncomputable def serreDualEquiv (G : BarsottiTateGroup R p h₁)
    (H : BarsottiTateGroup R p h₂) :
    BarsottiTateHom G H ≃ₗ[ℤ_[p]] BarsottiTateHom (serreDual H) (serreDual G) :=
  LinearEquiv.ofBijective (serreDualLinearMap G H) ⟨fun _ _ hfg ↦
      BarsottiTateHom.ext fun n ↦ cartierDualMap_injective (congrArg (fun m ↦ m.app n) hfg),
    fun u ↦ by
      let fapp : ∀ n, G.level n ⟶ H.level n := fun n ↦
        ((cartierDuality R).fullyFaithfulFunctor.preimage (u.app n)).unop
      have hfapp : ∀ n, cartierDualMap (fapp n) = u.app n := fun n ↦
        (cartierDuality R).fullyFaithfulFunctor.map_preimage (u.app n)
      refine ⟨⟨fapp, fun n ↦ ?_⟩, BarsottiTateHom.ext fun n ↦ hfapp n⟩
      apply cartierDualMap_injective
      rw [cartierDualMap_comp, cartierDualMap_comp, hfapp n, hfapp (n + 1)]
      let u0 : cartierDualObj (H.level n) ⟶ cartierDualObj (G.level n) := u.app n
      let u1 : cartierDualObj (H.level (1 + n)) ⟶ cartierDualObj (G.level (1 + n)) := u.app (1 + n)
      let u2 : cartierDualObj (H.level (n + 1)) ⟶ cartierDualObj (G.level (n + 1)) := u.app (n + 1)
      have hcomm : u1 ≫ cartierDualMap (G.incl n ≫ eqToHom (congrArg G.level (Nat.add_comm n 1))) =
          cartierDualMap (H.incl n ≫ eqToHom (congrArg H.level (Nat.add_comm n 1))) ≫ u0 := by
        have h0 := u.comm_proj 1 n
        change u1 ≫ cartierDualMap
            (inclAdd G.incl n 1 ≫ eqToHom (congrArg G.level (Nat.add_comm n 1))) =
          cartierDualMap
            (inclAdd H.incl n 1 ≫ eqToHom (congrArg H.level (Nat.add_comm n 1))) ≫ u0 at h0
        simpa only [inclAdd_one] using h0
      rw [cartierDualMap_comp, cartierDualMap_comp, cartierDualMap_eqToHom,
        cartierDualMap_eqToHom] at hcomm
      have heq : u1 ≫ eqToHom (congrArg (fun k ↦ cartierDualObj (G.level k)) (Nat.add_comm 1 n)) =
          eqToHom (congrArg (fun k ↦ cartierDualObj (H.level k)) (Nat.add_comm 1 n)) ≫ u2 :=
        hom_app_eqToHom u (Nat.add_comm 1 n)
      rw [← Category.assoc, heq, Category.assoc, Category.assoc] at hcomm
      exact ((cancel_epi (eqToHom (congrArg (fun k ↦ cartierDualObj (H.level k))
        (Nat.add_comm 1 n)))).mp hcomm).symm⟩

private lemma serreDual_serreDual_incl (G : BarsottiTateGroup R p h) (n : ℕ) :
    (serreDual (serreDual G)).incl n = cartierDualMap (cartierDualMap (G.incl n)) := by
  change cartierDualMap (eqToHom (congrArg (fun k ↦ cartierDualObj (G.level k))
      (Nat.add_comm n 1)) ≫ cartierDualMap (inclAdd G.incl n 1 ≫
        eqToHom (congrArg G.level (Nat.add_comm n 1)))) = _
  rw [← cartierDualMap_eqToHom (congrArg G.level (Nat.add_comm 1 n)), ← cartierDualMap_comp,
    Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, inclAdd_one]

/-- Canonical biduality isomorphism `G ≅ (G^D)^D` for any Barsotti-Tate group `G`. -/
noncomputable def serreDualDualIso (G : BarsottiTateGroup R p h) :
    BarsottiTateIso G (serreDual (serreDual G)) where
  hom := ⟨fun n ↦ (cartierDualDualIso R (G.level n)).hom, fun n ↦ by
    rw [serreDual_serreDual_incl]
    exact (cartierDualDualIso_hom_naturality R (G.incl n)).symm⟩
  inv := ⟨fun n ↦ (cartierDualDualIso R (G.level n)).inv, fun n ↦ by
    rw [serreDual_serreDual_incl]
    change (cartierDualDualIso R (G.level n)).inv ≫ G.incl n =
      cartierDualMap (cartierDualMap (G.incl n)) ≫ (cartierDualDualIso R (G.level (n + 1))).inv
    apply (cancel_epi (cartierDualDualIso R (G.level n)).hom).mp
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, ← Category.assoc,
      ← cartierDualDualIso_hom_naturality R (G.incl n), Category.assoc, Iso.hom_inv_id,
      Category.comp_id]⟩
  hom_inv_id := BarsottiTateHom.ext fun n ↦ (cartierDualDualIso R (G.level n)).hom_inv_id
  inv_hom_id := BarsottiTateHom.ext fun n ↦ (cartierDualDualIso R (G.level n)).inv_hom_id

private lemma serreDual_baseChange_incl {S : Type u} [CommRing S] (φ : R →+* S)
    (G : BarsottiTateGroup R p h) (n : ℕ) :
    (serreDual (G.baseChange φ)).incl n =
      cartierDualMap ((baseChangeFiniteGroupScheme φ).map
        (eqToHom (congrArg G.level (Nat.add_comm n 1)) ≫ G.proj 1 n)) := by
  change cartierDualMap (eqToHom (congrArg (fun k ↦ (baseChangeFiniteGroupScheme φ).obj (G.level k))
      (Nat.add_comm n 1)) ≫ (baseChangeFiniteGroupScheme φ).map (G.proj 1 n)) = _
  rw [Functor.map_comp, eqToHom_map]

/-- Compatibility of Serre duality with arbitrary base change `φ : R →+* S`:
`(G_S)^D ≅ (G^D)_S`. -/
noncomputable def baseChangeSerreDualIso {S : Type u} [CommRing S] (φ : R →+* S)
    (G : BarsottiTateGroup R p h) :
    BarsottiTateIso (serreDual (G.baseChange φ)) ((serreDual G).baseChange φ) where
  hom := ⟨fun n ↦ (baseChangeCartierDualIso φ (G.level n)).hom, fun n ↦ by
    rw [serreDual_baseChange_incl]
    exact (baseChangeCartierDualIso_hom_naturality φ
      (eqToHom (congrArg G.level (Nat.add_comm n 1)) ≫ G.proj 1 n)).symm⟩
  inv := ⟨fun n ↦ (baseChangeCartierDualIso φ (G.level n)).inv, fun n ↦ by
    rw [serreDual_baseChange_incl]
    change (baseChangeCartierDualIso φ (G.level n)).inv ≫
        cartierDualMap ((baseChangeFiniteGroupScheme φ).map
          (eqToHom (congrArg G.level (Nat.add_comm n 1)) ≫ G.proj 1 n)) =
      (baseChangeFiniteGroupScheme φ).map (cartierDualMap
          (eqToHom (congrArg G.level (Nat.add_comm n 1)) ≫ G.proj 1 n)) ≫
        (baseChangeCartierDualIso φ (G.level (n + 1))).inv
    apply (cancel_epi (baseChangeCartierDualIso φ (G.level n)).hom).mp
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, ← Category.assoc,
      ← baseChangeCartierDualIso_hom_naturality φ
        (eqToHom (congrArg G.level (Nat.add_comm n 1)) ≫ G.proj 1 n),
      Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
  hom_inv_id := BarsottiTateHom.ext fun n ↦ (baseChangeCartierDualIso φ (G.level n)).hom_inv_id
  inv_hom_id := BarsottiTateHom.ext fun n ↦ (baseChangeCartierDualIso φ (G.level n)).inv_hom_id

end SerreDual

end PaperLib.BarsottiTate
