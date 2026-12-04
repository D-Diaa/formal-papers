module

public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.CartierDuality
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.StandardGroups
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Module.Projective
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SchemePoints
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.AlgebraicGeometry.Frobenius.Etale
import TauCeti.AlgebraicGeometry.Frobenius.Twist

/-!
# Frobenius and Verschiebung on Finite Locally Free Group Schemes and Standard Serre Duals

This module establishes:
1. Canonical Serre duality isomorphisms `(μ_{p^∞}^d)^D ≅ (ℚ_p / ℤ_p)^d` and
   `((ℚ_p / ℤ_p)^r)^D ≅ μ_{p^∞}^r` over any commutative ring `R`.
2. Frobenius twists `H^{(p)}`, `H^{(p^n)}` and relative Frobenius morphisms `F_H`, `F_H^n` in
   characteristic `p`, together with Cartier-dual Verschiebung morphisms `V_H`, `V_H^n`.
3. Exact `F`/`V` transposition under Cartier duality, the composition identities
   `V_H ∘ F_H = [p]_H`, `F_H ∘ V_H = [p]_{H^{(p)}}`, `V_H^n ∘ F_H^n = [p^n]_H`, and
   `F_H^n ∘ V_H^n = [p^n]_{H^{(p^n)}}`, and étale/multiplicative isomorphism criteria.

## References
- J. Tate (1967), *p-divisible groups*, Proc. Conf. Local Fields (Driebergen, 1966), 158-183.
- M. Demazure (1972), *Lectures on p-Divisible Groups*, LNM 302, Springer.
- W. Messing (1972), *The Crystals Associated to Barsotti-Tate Groups*, LNM 264, Springer.

All declarations are proved unconditionally under standard Lean axioms.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open Opposite TauCeti TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat
open TauCeti.AlgebraicGeometry

universe u

public section

namespace PaperLib.BarsottiTate

private noncomputable abbrev hopfEquiv (R : Type u) [CommRing R] :=
  finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R

section StandardSerreDuality

private lemma eqToHom_comp_iso_hom {C : Type*} [Category C] {ι : Type*}
    {F G : ι → C} (e : ∀ i, F i ≅ G i) {i j : ι} (h : i = j) :
    eqToHom (congrArg F h) ≫ (e j).hom = (e i).hom ≫ eqToHom (congrArg G h) := by
  cases h; simp

private noncomputable def barsottiTateIsoOfLevelIso {R : Type u} [CommRing R] {p h₁ h₂ : ℕ}
    [Fact p.Prime] {G : BarsottiTateGroup R p h₁} {H : BarsottiTateGroup R p h₂}
    (e : ∀ n, G.level n ≅ H.level n)
    (hcomm : ∀ n, (e n).hom ≫ H.incl n = G.incl n ≫ (e (n + 1)).hom) : BarsottiTateIso G H where
  hom := { app := fun n ↦ (e n).hom, comm_incl := hcomm }
  inv :=
    { app := fun n ↦ (e n).inv
      comm_incl := fun n ↦ by
        apply (cancel_epi (e n).hom).mp
        rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, ← Category.assoc, hcomm n,
          Category.assoc, Iso.hom_inv_id, Category.comp_id] }
  hom_inv_id := BarsottiTateHom.ext fun n ↦ (e n).hom_inv_id
  inv_hom_id := BarsottiTateHom.ext fun n ↦ (e n).inv_hom_id

private lemma serreDual_comm_incl_of_proj {R : Type u} [CommRing R] {p h₁ h₂ : ℕ} [Fact p.Prime]
    {G : BarsottiTateGroup R p h₁} {H : BarsottiTateGroup R p h₂}
    (e : ∀ n, cartierDualObj (G.level n) ≅ H.level n)
    (hproj : ∀ n, cartierDualMap (G.proj 1 n) ≫ (e (1 + n)).hom =
      (e n).hom ≫ H.inclAdd n 1 ≫ eqToHom (congrArg H.level (Nat.add_comm n 1))) (n : ℕ) :
    (e n).hom ≫ H.incl n =
      cartierDualMap (eqToHom (congrArg G.level (Nat.add_comm n 1)) ≫ G.proj 1 n) ≫
        (e (n + 1)).hom := by
  rw [cartierDualMap_comp, cartierDualMap_eqToHom, Category.assoc,
    eqToHom_comp_iso_hom e (Nat.add_comm 1 n), ← Category.assoc, hproj n, Category.assoc,
    Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact congrArg ((e n).hom ≫ ·) (inclAdd_one H.incl n).symm

/-- Canonical Serre duality isomorphism `(μ_{p^∞}^d)^D ≅ (ℚ_p / ℤ_p)^d` over `R`. -/
noncomputable def multiplicativeSerreDualIso (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime]
    (d : ℕ) : BarsottiTateIso (serreDual (multiplicativeBT R p d)) (constantEtaleBT R p d) :=
  barsottiTateIsoOfLevelIso (multiplicativeLevelCartierDualIso R p d) fun n ↦
    serreDual_comm_incl_of_proj (multiplicativeLevelCartierDualIso R p d)
      (fun k ↦ multiplicativeLevelCartierDualIso_naturality_proj R p d 1 k) n

/-- Canonical Serre duality isomorphism `((ℚ_p / ℤ_p)^r)^D ≅ μ_{p^∞}^r` over `R`. -/
noncomputable def constantEtaleSerreDualIso (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime]
    (r : ℕ) : BarsottiTateIso (serreDual (constantEtaleBT R p r)) (multiplicativeBT R p r) :=
  barsottiTateIsoOfLevelIso (constantEtaleLevelCartierDualIso R p r) fun n ↦
    serreDual_comm_incl_of_proj (constantEtaleLevelCartierDualIso R p r)
      (fun k ↦ constantEtaleLevelCartierDualIso_naturality_proj R p r 1 k) n

end StandardSerreDuality

section FrobeniusTwistAndRelativeFrobenius

variable {R : Type u} [CommRing R]

private lemma iterateFrobenius_one_eq (p : ℕ) [Fact p.Prime] [CharP R p] :
    iterateFrobenius R p 1 = frobenius R p := by ext x; simp [frobenius_def]

/-- The Frobenius twist `H^{(p)}` obtained by base change along `frobenius R p`. -/
noncomputable abbrev frobeniusTwist (p : ℕ) [Fact p.Prime] [CharP R p]
    (H : FiniteGroupScheme R) : FiniteGroupScheme R :=
  (baseChangeFiniteGroupScheme (frobenius R p)).obj H
/-- Functorial action of the Frobenius twist on morphisms. -/
noncomputable abbrev frobeniusTwistMap (p : ℕ) [Fact p.Prime] [CharP R p]
    {H₁ H₂ : FiniteGroupScheme R} (f : H₁ ⟶ H₂) : frobeniusTwist p H₁ ⟶ frobeniusTwist p H₂ :=
  (baseChangeFiniteGroupScheme (frobenius R p)).map f
theorem frobeniusTwistMap_id (p : ℕ) [Fact p.Prime] [CharP R p]
    (H : FiniteGroupScheme R) : frobeniusTwistMap p (𝟙 H) = 𝟙 (frobeniusTwist p H) :=
  (baseChangeFiniteGroupScheme (frobenius R p)).map_id H
theorem frobeniusTwistMap_comp (p : ℕ) [Fact p.Prime] [CharP R p]
    {H₁ H₂ H₃ : FiniteGroupScheme R} (f : H₁ ⟶ H₂) (g : H₂ ⟶ H₃) :
    frobeniusTwistMap p (f ≫ g) = frobeniusTwistMap p f ≫ frobeniusTwistMap p g :=
  (baseChangeFiniteGroupScheme (frobenius R p)).map_comp f g
theorem frobeniusTwistMap_mulBy (p : ℕ) [Fact p.Prime] [CharP R p] (H : FiniteGroupScheme R)
    (n : ℕ) : frobeniusTwistMap p (mulBy H n) = mulBy (frobeniusTwist p H) n :=
  baseChangeFiniteGroupScheme_map_mulBy (frobenius R p) H n

/-- The `n`-fold iterated Frobenius twist `H^{(p^n)}` along `iterateFrobenius R p n`. -/
noncomputable abbrev frobeniusTwistIter (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ)
    (H : FiniteGroupScheme R) : FiniteGroupScheme R :=
  (baseChangeFiniteGroupScheme (iterateFrobenius R p n)).obj H
/-- Functorial action of the `n`-fold iterated Frobenius twist on morphisms. -/
noncomputable abbrev frobeniusTwistIterMap (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ)
    {H₁ H₂ : FiniteGroupScheme R} (f : H₁ ⟶ H₂) :
    frobeniusTwistIter p n H₁ ⟶ frobeniusTwistIter p n H₂ :=
  (baseChangeFiniteGroupScheme (iterateFrobenius R p n)).map f
theorem frobeniusTwistIterMap_id (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ)
    (H : FiniteGroupScheme R) : frobeniusTwistIterMap p n (𝟙 H) = 𝟙 (frobeniusTwistIter p n H) :=
  (baseChangeFiniteGroupScheme (iterateFrobenius R p n)).map_id H
theorem frobeniusTwistIterMap_comp (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ)
    {H₁ H₂ H₃ : FiniteGroupScheme R} (f : H₁ ⟶ H₂) (g : H₂ ⟶ H₃) :
    frobeniusTwistIterMap p n (f ≫ g) = frobeniusTwistIterMap p n f ≫ frobeniusTwistIterMap p n g :=
  (baseChangeFiniteGroupScheme (iterateFrobenius R p n)).map_comp f g
theorem frobeniusTwistIterMap_mulBy (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ)
    (H : FiniteGroupScheme R) (m : ℕ) :
    frobeniusTwistIterMap p n (mulBy H m) = mulBy (frobeniusTwistIter p n H) m :=
  baseChangeFiniteGroupScheme_map_mulBy (iterateFrobenius R p n) H m

private lemma frobeniusTwist_eq_iter_one (p : ℕ) [Fact p.Prime] [CharP R p]
    (G : FiniteGroupScheme R) : frobeniusTwist p G = frobeniusTwistIter p 1 G :=
  congrArg (fun f ↦ (baseChangeFiniteGroupScheme f).obj G) (iterateFrobenius_one_eq p).symm

private noncomputable def frobeniusTwistIterForgetIso (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ)
    (H : FiniteGroupScheme R) :
    (forgetToGrp R).obj (frobeniusTwistIter p n H) ≅
      (Over.pullback ((Spec (CommRingCat.of R)).iterateFrobenius p
        (Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of R)) n)).mapGrp.obj
        ((forgetToGrp R).obj H) :=
  ((baseChangeForgetToGrpIso (iterateFrobenius R p n)).app H) ≪≫
    eqToIso (by dsimp [Functor.comp]; rw [Scheme.Spec_map_iterateFrobenius R n])

/-- The `n`-fold iterated relative Frobenius morphism `F_H^n : H ⟶ H^{(p^n)}`. -/
noncomputable def iterRelativeFrobenius (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ)
    (H : FiniteGroupScheme R) : H ⟶ frobeniusTwistIter p n H :=
  (Functor.FullyFaithful.ofFullyFaithful (forgetToGrp R)).preimage
    (Scheme.iterateRelativeFrobeniusGrpHom (Spec (CommRingCat.of R)) p
      (Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of R)) n ((forgetToGrp R).obj H) ≫
      (frobeniusTwistIterForgetIso p n H).inv)

/-- The relative Frobenius morphism `F_H : H ⟶ H^{(p)}` of a finite locally free commutative
group scheme `H` over a commutative ring `R` of characteristic `p`. -/
noncomputable def relativeFrobenius (p : ℕ) [Fact p.Prime] [CharP R p]
    (H : FiniteGroupScheme R) : H ⟶ frobeniusTwist p H :=
  iterRelativeFrobenius p 1 H ≫ (eqToIso (frobeniusTwist_eq_iter_one p H)).inv

private lemma forgetToGrp_map_iterRelativeFrobenius (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ)
    (H : FiniteGroupScheme R) :
    (forgetToGrp R).map (iterRelativeFrobenius p n H) =
      Scheme.iterateRelativeFrobeniusGrpHom (Spec (CommRingCat.of R)) p
        (Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of R)) n ((forgetToGrp R).obj H) ≫
        (frobeniusTwistIterForgetIso p n H).inv :=
  (Functor.FullyFaithful.ofFullyFaithful (forgetToGrp R)).map_preimage _

private lemma iterateRelativeFrobeniusGrpHom_naturality {S : Scheme.{u}} (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ) {G H : Grp (Over S)} (u : G ⟶ H) :
    u ≫ Scheme.iterateRelativeFrobeniusGrpHom S p hS n H =
      Scheme.iterateRelativeFrobeniusGrpHom S p hS n G ≫
        (Over.pullback (S.iterateFrobenius p hS n)).mapGrp.map u := by
  apply Grp.hom_ext; apply Over.OverMorphism.ext
  have h := congrArg Over.Hom.left
    ((Scheme.iterateRelativeFrobeniusNatTrans S p hS n).naturality u.hom.hom)
  simp only [Functor.id_map, Over.comp_left, Scheme.iterateRelativeFrobeniusNatTrans_app_left] at h
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom, Over.comp_left, Over.comp_left,
    Scheme.iterateRelativeFrobeniusGrpHom_hom_hom_left,
    Scheme.iterateRelativeFrobeniusGrpHom_hom_hom_left, Functor.mapGrp_map_hom_hom]
  exact h

/-- Naturality of the iterated relative Frobenius morphism. -/
theorem iterRelativeFrobenius_naturality (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ)
    {H₁ H₂ : FiniteGroupScheme R} (f : H₁ ⟶ H₂) :
    f ≫ iterRelativeFrobenius p n H₂ =
      iterRelativeFrobenius p n H₁ ≫ frobeniusTwistIterMap p n f := by
  apply (Functor.FullyFaithful.ofFullyFaithful (forgetToGrp R)).map_injective
  rw [Functor.map_comp, Functor.map_comp, forgetToGrp_map_iterRelativeFrobenius,
    forgetToGrp_map_iterRelativeFrobenius]
  apply (cancel_mono (frobeniusTwistIterForgetIso p n H₂).hom).mp
  have h1 := (baseChangeForgetToGrpIso (iterateFrobenius R p n)).hom.naturality f
  change (forgetToGrp R).map (frobeniusTwistIterMap p n f) ≫
      ((baseChangeForgetToGrpIso (iterateFrobenius R p n)).app H₂).hom =
    ((baseChangeForgetToGrpIso (iterateFrobenius R p n)).app H₁).hom ≫
      (Over.pullback (Spec.map (CommRingCat.ofHom (iterateFrobenius R p n)))).mapGrp.map
        ((forgetToGrp R).map f) at h1
  have h2 : ∀ {s₁ s₂ : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of R)} (h : s₁ = s₂),
      (Over.pullback s₁).mapGrp.map ((forgetToGrp R).map f) ≫ (eqToIso (by rw [h])).hom =
      (eqToIso (by rw [h])).hom ≫ (Over.pullback s₂).mapGrp.map ((forgetToGrp R).map f) := by
    rintro s₁ _ rfl; simp
  have hnat : (forgetToGrp R).map (frobeniusTwistIterMap p n f) ≫
        (frobeniusTwistIterForgetIso p n H₂).hom =
      (frobeniusTwistIterForgetIso p n H₁).hom ≫
        (Over.pullback ((Spec (CommRingCat.of R)).iterateFrobenius p
          (Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of R)) n)).mapGrp.map
          ((forgetToGrp R).map f) := by
    dsimp only [frobeniusTwistIterForgetIso, Iso.trans_hom]
    rw [← Category.assoc, h1, Category.assoc, h2 (Scheme.Spec_map_iterateFrobenius R n),
      ← Category.assoc]
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hnat,
    Category.assoc, Iso.inv_hom_id_assoc]
  exact iterateRelativeFrobeniusGrpHom_naturality p _ n _

/-- Naturality of the relative Frobenius morphism. -/
theorem relativeFrobenius_naturality (p : ℕ) [Fact p.Prime] [CharP R p]
    {H₁ H₂ : FiniteGroupScheme R} (f : H₁ ⟶ H₂) :
    f ≫ relativeFrobenius p H₂ = relativeFrobenius p H₁ ≫ frobeniusTwistMap p f := by
  have hbc : ∀ {φ₁ φ₂ : R →+* R} (h : φ₁ = φ₂),
      (eqToIso (congrArg (fun g ↦ (baseChangeFiniteGroupScheme g).obj H₁) h)).inv ≫
        (baseChangeFiniteGroupScheme φ₁).map f =
      (baseChangeFiniteGroupScheme φ₂).map f ≫
        (eqToIso (congrArg (fun g ↦ (baseChangeFiniteGroupScheme g).obj H₂) h)).inv := by
    rintro φ₁ _ rfl; simp
  dsimp only [relativeFrobenius]
  rw [← Category.assoc, iterRelativeFrobenius_naturality, Category.assoc,
    ← hbc (iterateFrobenius_one_eq p).symm, Category.assoc]

private lemma isIso_of_isIso_grp_left {S : Scheme.{u}} {G H : Grp (Over S)} (f : G ⟶ H)
    (hf : IsIso f.hom.hom.left) : IsIso f := by
  have : IsIso ((Over.forget S).map f.hom.hom) := hf
  have : IsIso f.hom.hom := isIso_of_reflects_iso f.hom.hom (Over.forget S)
  let e : G ≅ H := Grp.mkIso (asIso f.hom.hom)
    (by simp [asIso, IsMonHom.one_hom]) (by simp [asIso, IsMonHom.mul_hom])
  rw [show f = e.hom from Grp.hom_ext f e.hom rfl]; infer_instance

/-- If `H` is finite étale over `Spec R`, then `F_H^n : H ⟶ H^{(p^n)}` is an isomorphism. -/
theorem isIso_iterRelativeFrobenius_of_etale (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ)
    (H : FiniteGroupScheme R) [Etale H.obj.obj.X.hom] :
    IsIso (iterRelativeFrobenius p n H) := by
  suffices IsIso ((forgetToGrp R).map (iterRelativeFrobenius p n H)) from
    isIso_of_fully_faithful (forgetToGrp R) (iterRelativeFrobenius p n H)
  rw [forgetToGrp_map_iterRelativeFrobenius]
  have : IsIso (Scheme.iterateRelativeFrobeniusGrpHom (Spec (CommRingCat.of R)) p
      (Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of R)) n ((forgetToGrp R).obj H)) := by
    apply isIso_of_isIso_grp_left; rw [Scheme.iterateRelativeFrobeniusGrpHom_hom_hom_left]
    exact (Scheme.Hom.isIso_iterateRelativeFrobenius_iff_isPullback H.obj.obj.X.hom p _ n).mpr
      (Scheme.Hom.isPullback_iterateFrobenius_of_etale H.obj.obj.X.hom p _ n)
  infer_instance

/-- If `H` is finite étale over `Spec R`, then `F_H : H ⟶ H^{(p)}` is an isomorphism. -/
theorem isIso_relativeFrobenius_of_etale (p : ℕ) [Fact p.Prime] [CharP R p]
    (H : FiniteGroupScheme R) [Etale H.obj.obj.X.hom] : IsIso (relativeFrobenius p H) := by
  have := isIso_iterRelativeFrobenius_of_etale p 1 H
  dsimp only [relativeFrobenius]; infer_instance
/-- Relative Frobenius on every level of `(ℚ_p / ℤ_p)^r` is an isomorphism. -/
theorem isIso_relativeFrobenius_constantEtaleBT_level (p : ℕ) [Fact p.Prime] [CharP R p]
    (r n : ℕ) : IsIso (relativeFrobenius p ((constantEtaleBT R p r).level n)) :=
  have := etale_constantEtaleBT_level R p r n
  isIso_relativeFrobenius_of_etale p ((constantEtaleBT R p r).level n)
/-- Iterated relative Frobenius on every level of `(ℚ_p / ℤ_p)^r` is an isomorphism. -/
theorem isIso_iterRelativeFrobenius_constantEtaleBT_level (p : ℕ) [Fact p.Prime] [CharP R p]
    (r k n : ℕ) : IsIso (iterRelativeFrobenius p k ((constantEtaleBT R p r).level n)) :=
  have := etale_constantEtaleBT_level R p r n
  isIso_iterRelativeFrobenius_of_etale p k ((constantEtaleBT R p r).level n)

end FrobeniusTwistAndRelativeFrobenius

section VerschiebungAndCartierDuality

open scoped TensorProduct
open FiniteLocallyFreeBicommutativeHopfAlgCat
open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat

variable {R : Type u} [CommRing R]

private lemma trans_unit_eq_counit_op {A G : Type*} [Category A] [Category G]
    (E : Aᵒᵖ ≌ G) (F : Aᵒᵖ ⥤ A) (ev : 𝟭 A ≅ F.rightOp ⋙ F) (htri : F.IsInvolutiveDual ev)
    (X : G) : let D := Functor.dualityEquivalence F ev htri
    (E.rightOp.symm.trans (D.rightOp.trans E)).unitIso.hom.app (op X) =
      ((E.rightOp.symm.trans (D.rightOp.trans E)).counitIso.hom.app X).op := by
  intro D; simp [D, Equivalence.trans_unitIso, Equivalence.trans_counitIso, Equivalence.rightOp,
    Equivalence.op, opOpEquivalence]; rfl

private lemma trans_counit_app_functor {A G : Type*} [Category A] [Category G]
    (E : Aᵒᵖ ≌ G) (F : Aᵒᵖ ⥤ A) (ev : 𝟭 A ≅ F.rightOp ⋙ F) (htri : F.IsInvolutiveDual ev)
    (X : A) : let D := Functor.dualityEquivalence F ev htri
    let C := E.rightOp.symm.trans (D.rightOp.trans E)
    C.functor.map (E.functor.map (F.map (E.unitIso.hom.app (op X))).op).op ≫
        C.counitIso.hom.app (E.functor.obj (op X)) =
      E.functor.map (F.map (E.unitIso.hom.app (op (F.obj (op X))))).op ≫
        E.functor.map (ev.hom.app X).op := by
  intro D C
  have hnat' : E.unitIso.hom.app (op (F.obj (E.inverse.obj (E.functor.obj (op X))))) ≫
      E.inverse.map (E.functor.map (F.map (E.unitIso.hom.app (op X))).op) =
      (F.map (E.unitIso.hom.app (op X))).op ≫ E.unitIso.hom.app (op (F.obj (op X))) :=
    (E.unitIso.hom.naturality (F.map (E.unitIso.hom.app (op X))).op).symm
  have htriX : E.counitIso.hom.app (E.functor.obj (op X)) =
      E.functor.map (E.unitIso.inv.app (op X)) := by
    apply (cancel_epi (E.functor.map (E.unitIso.hom.app (op X)))).mp
    rw [E.functor_unitIso_comp (op X), ← E.functor.map_comp, Iso.hom_inv_id_app,
      E.functor.map_id]; rfl
  simp only [C, D, Equivalence.trans_counitIso, Equivalence.trans_functor, Equivalence.rightOp,
    Equivalence.op, opOpEquivalence, Functor.dualityEquivalence, Equivalence.trans_unitIso,
    Equivalence.trans_inverse, Equivalence.symm_functor, Equivalence.symm_inverse,
    Equivalence.symm_unitIso, Equivalence.symm_counitIso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, NatIso.op_hom, NatIso.op_inv, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_hom, Functor.isoWhiskerRight_inv,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_obj,
    Functor.comp_map, Functor.rightOp_obj, Functor.op_obj, Functor.op_map, Functor.id_obj,
    opOp_obj, unopUnop_obj, opOp_map, unopUnop_map, NatIso.ofComponents_hom_app,
    NatIso.ofComponents_inv_app, Iso.refl_hom, Iso.refl_inv, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.rightUnitor_hom_app, unop_op, op_unop,
    Quiver.Hom.unop_op, NatTrans.op_app, op_id, unop_id, F.map_id, Category.id_comp,
    Category.comp_id]
  rw [htriX, ← E.functor.map_comp, ← E.functor.map_comp, ← E.functor.map_comp,
    ← E.functor.map_comp]; congr 1
  have hev := ev.hom.naturality (E.unitIso.inv.app (op X)).unop
  simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
    Functor.rightOp_map, unop_op, Quiver.Hom.op_unop] at hev
  have h1 : (E.unitIso.inv.app (op X)).unop ≫
      ev.hom.app (unop (E.inverse.obj (E.functor.obj (op X)))) ≫
      F.map (E.unitIso.hom.app (op (F.obj (E.inverse.obj (E.functor.obj (op X)))))) ≫
      F.map (E.inverse.map (E.functor.map (F.map (E.unitIso.hom.app (op X))).op)) =
      ev.hom.app X ≫ F.map (E.unitIso.hom.app (op (F.obj (op X)))) := by
    rw [← Category.assoc, ← Category.assoc, hev]; simp only [Category.assoc]
    rw [← F.map_comp, hnat', ← Category.assoc, Category.assoc (ev.hom.app X), ← F.map_comp,
      ← Category.assoc, ← op_comp, ← F.map_comp, Iso.hom_inv_id_app, F.map_id, op_id]
    exact congrArg (ev.hom.app X ≫ F.map ·) (Category.id_comp _)
  simpa only [op_comp, Category.assoc, Quiver.Hom.op_unop] using congrArg Quiver.Hom.op h1

private lemma cartierDualMap_cartierDualDualIso_inv (G : FiniteGroupScheme R) :
    cartierDualMap (cartierDualDualIso R G).inv =
      (cartierDualDualIso R (cartierDualObj G)).hom := by
  have htri := (cartierDuality R).functor_unitIso_comp (op G)
  have hunit : (cartierDuality R).unitIso.hom.app (op G) =
      ((cartierDuality R).counitIso.hom.app G).op :=
    trans_unit_eq_counit_op (hopfEquiv R) dualFunctor evalNatIso isInvolutiveDual_dualFunctor G
  rw [hunit, ← cartierDualDualNatIso_inv_app R G,
    ← cartierDualDualNatIso_inv_app R (cartierDualObj G)] at htri
  change cartierDualMap (cartierDualDualIso R G).inv ≫
      (cartierDualDualIso R (cartierDualObj G)).inv = 𝟙 (cartierDualObj G) at htri
  apply (cancel_mono (cartierDualDualIso R (cartierDualObj G)).inv).mp
  rw [htri, Iso.hom_inv_id]

private lemma cartierDualMap_cartierDualDualIso_hom (G : FiniteGroupScheme R) :
    cartierDualMap (cartierDualDualIso R G).hom =
      (cartierDualDualIso R (cartierDualObj G)).inv := by
  apply (cancel_epi (cartierDualDualIso R (cartierDualObj G)).hom).mp
  rw [Iso.hom_inv_id, ← cartierDualMap_cartierDualDualIso_inv G, ← cartierDualMap_comp,
    Iso.hom_inv_id, cartierDualMap_id]

private lemma cartierDualMap_conjugate_dualIso {G H : FiniteGroupScheme R}
    (g : cartierDualObj H ⟶ cartierDualObj G) :
    cartierDualMap ((cartierDualDualIso R G).hom ≫ cartierDualMap g ≫
      (cartierDualDualIso R H).inv) = g := by
  rw [cartierDualMap_comp, cartierDualMap_comp, cartierDualMap_cartierDualDualIso_inv,
    cartierDualMap_cartierDualDualIso_hom, ← cartierDualDualIso_hom_naturality R g,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

private lemma cartierDualDualIso_hopfSpec_inv
    (A : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    (cartierDualDualIso R ((hopfEquiv R).functor.obj (op A))).inv =
      cartierDualMap (cartierDualHopfSpecIso R A).inv ≫
        (cartierDualHopfSpecIso R (dual A)).hom ≫
        (hopfEquiv R).functor.map (evalIso A).hom.op := by
  apply (cancel_epi (cartierDualMap (cartierDualHopfSpecIso R A).hom)).mp
  rw [← Category.assoc, ← cartierDualMap_comp, Iso.inv_hom_id, cartierDualMap_id, Category.id_comp,
    cartierDualHopfSpecIso_hom R A, cartierDualHopfSpecIso_hom R (dual A),
    show (cartierDualDualIso R ((hopfEquiv R).functor.obj (op A))).inv =
      (cartierDuality R).counitIso.hom.app ((hopfEquiv R).functor.obj (op A)) from
      cartierDualDualNatIso_inv_app R _, ← evalNatIso_hom_app A]
  exact trans_counit_app_functor (hopfEquiv R) dualFunctor evalNatIso
    isInvolutiveDual_dualFunctor A

private lemma baseChangeDualIso_evalIso {S : Type u} [CommRing S] [Algebra R S]
    (A : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    baseChangeMap S (evalIso A).hom ≫ (baseChangeDualIso S (dual A)).hom =
      (evalIso (baseChange S A)).hom ≫ dualMap (baseChangeDualIso S A).hom := by
  apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext
  rw [toBialgHom_comp, toBialgHom_comp, toBialgHom_baseChangeMap, toBialgHom_dualMap]
  apply BialgHom.ext; intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul s a =>
    simp only [BialgHom.comp_apply, Bialgebra.TensorProduct.map_tmul, BialgHom.id_apply]
    apply WithConv.ext; apply LinearMap.ext; intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul t ψ =>
      rw [ConvolutionDual.map_apply_apply]
      change ((baseChangeDualIso S (dual A)).hom (s ⊗ₜ[R] (evalIso A).hom a)).ofConv (t ⊗ₜ[R] ψ) =
        ((evalIso (baseChange S A)).hom (s ⊗ₜ[R] a)).ofConv
          ((baseChangeDualIso S A).hom (t ⊗ₜ[R] ψ))
      rw [baseChangeDualIso_hom_apply_tmul_apply_tmul, evalIso_hom_apply_apply,
        evalIso_hom_apply_apply, baseChangeDualIso_hom_apply_tmul_apply_tmul]
      ring

private lemma cartierDualHopfSpecIso_naturality
    {A₁ A₂ : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R} (f : A₁ ⟶ A₂) :
    cartierDualMap ((hopfEquiv R).functor.map f.op) ≫ (cartierDualHopfSpecIso R A₂).hom =
      (cartierDualHopfSpecIso R A₁).hom ≫ (hopfEquiv R).functor.map (dualMap f).op := by
  rw [cartierDualHopfSpecIso_hom R A₁, cartierDualHopfSpecIso_hom R A₂]
  simp only [Functor.mapIso_hom, Iso.op_hom, dualFunctor_map]
  change (hopfEquiv R).functor.map
      (dualMap ((hopfEquiv R).inverse.map ((hopfEquiv R).functor.map f.op)).unop).op ≫
    (hopfEquiv R).functor.map (dualMap ((hopfEquiv R).unitIso.hom.app (op A₂)).unop).op =
    (hopfEquiv R).functor.map (dualMap ((hopfEquiv R).unitIso.hom.app (op A₁)).unop).op ≫
    (hopfEquiv R).functor.map (dualMap f).op
  rw [← (hopfEquiv R).functor.map_comp, ← (hopfEquiv R).functor.map_comp, ← op_comp, ← op_comp]
  have hnat := congrArg Quiver.Hom.unop ((hopfEquiv R).unitIso.hom.naturality f.op)
  change ((hopfEquiv R).unitIso.hom.app (op A₁)).unop ≫ f =
    ((hopfEquiv R).inverse.map ((hopfEquiv R).functor.map f.op)).unop ≫
      ((hopfEquiv R).unitIso.hom.app (op A₂)).unop at hnat
  have hcomp : ∀ {X Y Z : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R}
      (a : X ⟶ Y) (b : Y ⟶ Z), dualMap (a ≫ b) = dualMap b ≫ dualMap a := fun a b ↦
    dualFunctor.map_comp b.op a.op
  congr 1; exact congrArg Quiver.Hom.op (by rw [← hcomp, ← hcomp, hnat])

private noncomputable def hopfSpecBaseChangeIso' {S : Type u} [CommRing S] (φ : R →+* S)
    (A : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    let _ : Algebra R S := φ.toAlgebra
    (baseChangeFiniteGroupScheme φ).obj ((hopfEquiv R).functor.obj (op A)) ≅
      (hopfEquiv S).functor.obj (op (baseChange S A)) := by
  let : Algebra R S := φ.toAlgebra
  refine (Functor.FullyFaithful.ofFullyFaithful (forgetToGrp S)).preimageIso ?_
  exact ((baseChangeForgetToGrpIso φ).app ((hopfEquiv R).functor.obj (op A))) ≪≫
    (Over.pullback (Spec.map (CommRingCat.ofHom φ))).mapGrp.mapIso
      ((functorCompιIso R).app (op A)) ≪≫
    AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (R := R) (S := S) A.obj ≪≫
    ((functorCompιIso S).app (op (baseChange S A))).symm

private lemma iso_inv_comp_eq {C : Type*} [Category C] {W X Y Z : C}
    (e₁ : W ≅ X) (e₂ : Y ≅ Z) {f : W ⟶ Y} {g : X ⟶ Z} (h : f ≫ e₂.hom = e₁.hom ≫ g) :
    e₁.inv ≫ f = g ≫ e₂.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private lemma map_op_inv_hom {C D : Type*} [Category C] [Category D] (F : Cᵒᵖ ⥤ D)
    {X Y : C} (e : X ≅ Y) : F.map e.hom.op ≫ F.map e.inv.op = 𝟙 _ := by
  rw [← F.map_comp, ← op_comp, Iso.inv_hom_id, op_id, F.map_id]

private lemma forgetToGrp_map_hopfSpecBaseChangeIso' {S : Type u} [CommRing S] (φ : R →+* S)
    (A : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    let _ : Algebra R S := φ.toAlgebra
    (forgetToGrp S).map (hopfSpecBaseChangeIso' φ A).hom =
      ((baseChangeForgetToGrpIso φ).app ((hopfEquiv R).functor.obj (op A))).hom ≫
      (Over.pullback (Spec.map (CommRingCat.ofHom φ))).mapGrp.map
        ((functorCompιIso R).hom.app (op A)) ≫
      (AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (R := R) (S := S) A.obj).hom ≫
      (functorCompιIso S).inv.app (op (baseChange S A)) := by
  let : Algebra R S := φ.toAlgebra
  dsimp only [hopfSpecBaseChangeIso']
  rw [Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]; rfl

private lemma hopfSpecBaseChangeIso'_naturality {S : Type u} [CommRing S] (φ : R →+* S)
    {A₁ A₂ : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R} (f : A₁ ⟶ A₂) :
    let _ : Algebra R S := φ.toAlgebra
    (baseChangeFiniteGroupScheme φ).map ((hopfEquiv R).functor.map f.op) ≫
        (hopfSpecBaseChangeIso' φ A₁).hom =
      (hopfSpecBaseChangeIso' φ A₂).hom ≫ (hopfEquiv S).functor.map (baseChangeMap S f).op := by
  let : Algebra R S := φ.toAlgebra; let ιR := functorCompιIso R; let ιS := functorCompιIso S
  apply (Functor.FullyFaithful.ofFullyFaithful (forgetToGrp S)).map_injective
  rw [Functor.map_comp, Functor.map_comp, forgetToGrp_map_hopfSpecBaseChangeIso',
    forgetToGrp_map_hopfSpecBaseChangeIso']
  have h1 := (baseChangeForgetToGrpIso φ).hom.naturality ((hopfEquiv R).functor.map f.op)
  change (forgetToGrp S).map
      ((baseChangeFiniteGroupScheme φ).map ((hopfEquiv R).functor.map f.op)) ≫
      ((baseChangeForgetToGrpIso φ).app _).hom = ((baseChangeForgetToGrpIso φ).app _).hom ≫
      (Over.pullback (Spec.map (CommRingCat.ofHom φ))).mapGrp.map
        ((forgetToGrp R).map ((hopfEquiv R).functor.map f.op)) at h1
  have h2 := ιR.hom.naturality f.op
  change (forgetToGrp R).map ((hopfEquiv R).functor.map f.op) ≫ ιR.hom.app (op A₁) =
    ιR.hom.app (op A₂) ≫ (hopfSpec (CommRingCat.of R)).map f.hom.op at h2
  have h2' := congrArg (Over.pullback (Spec.map (CommRingCat.ofHom φ))).mapGrp.map h2
  simp only [Functor.map_comp] at h2'
  have h3' := congrArg (· ≫ ιS.inv.app (op (baseChange S A₁)))
    (AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso_hom_naturality (R := R) (S := S) f.hom)
  simp only [Category.assoc] at h3'
  have h4 := ιS.inv.naturality (baseChangeMap S f).op
  change (hopfSpec (CommRingCat.of S)).map (CommHopfAlgCat.baseChangeMap (K := S) f.hom).op ≫
      ιS.inv.app (op (baseChange S A₁)) = ιS.inv.app (op (baseChange S A₂)) ≫
      (forgetToGrp S).map ((hopfEquiv S).functor.map (baseChangeMap S f).op) at h4
  rw [← Category.assoc, h1, Category.assoc, ← Category.assoc ((Over.pullback _).mapGrp.map _),
    h2', Category.assoc, h3', h4]
  simp only [Category.assoc]; rfl

private noncomputable def hopfSpecDualBaseChangeIso {S : Type u} [CommRing S] (φ : R →+* S)
    (A : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    cartierDualObj ((baseChangeFiniteGroupScheme φ).obj ((hopfEquiv R).functor.obj (op A))) ≅
      (baseChangeFiniteGroupScheme φ).obj (cartierDualObj ((hopfEquiv R).functor.obj (op A))) := by
  let : Algebra R S := φ.toAlgebra
  exact (cartierDualFunctor S).mapIso (hopfSpecBaseChangeIso' φ A).op.symm ≪≫
    cartierDualHopfSpecIso S (baseChange S A) ≪≫
    (hopfEquiv S).functor.mapIso (baseChangeDualIso S A).op ≪≫
    (hopfSpecBaseChangeIso' φ (dual A)).symm ≪≫
    (baseChangeFiniteGroupScheme φ).mapIso (cartierDualHopfSpecIso R A).symm

private lemma hopfSpecDualBaseChangeIso_naturality {S : Type u} [CommRing S] (φ : R →+* S)
    {A₁ A₂ : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R} (f : A₁ ⟶ A₂) :
    cartierDualMap ((baseChangeFiniteGroupScheme φ).map ((hopfEquiv R).functor.map f.op)) ≫
        (hopfSpecDualBaseChangeIso φ A₂).hom =
      (hopfSpecDualBaseChangeIso φ A₁).hom ≫
        (baseChangeFiniteGroupScheme φ).map (cartierDualMap ((hopfEquiv R).functor.map f.op)) := by
  let : Algebra R S := φ.toAlgebra
  let ER := hopfEquiv R; let ES := hopfEquiv S; let B := baseChangeFiniteGroupScheme φ
  simp only [hopfSpecDualBaseChangeIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Iso.op_inv, Iso.op_hom]
  have h1 : cartierDualMap (B.map (ER.functor.map f.op)) ≫
        cartierDualMap (hopfSpecBaseChangeIso' φ A₂).inv =
      cartierDualMap (hopfSpecBaseChangeIso' φ A₁).inv ≫
        cartierDualMap (ES.functor.map (baseChangeMap S f).op) := by
    rw [← cartierDualMap_comp, ← cartierDualMap_comp]
    exact congrArg cartierDualMap (iso_inv_comp_eq _ _ (hopfSpecBaseChangeIso'_naturality φ f))
  have h3 : ES.functor.map (dualMap (baseChangeMap S f)).op ≫
        ES.functor.map (baseChangeDualIso S A₂).hom.op =
      ES.functor.map (baseChangeDualIso S A₁).hom.op ≫
        ES.functor.map (baseChangeMap S (dualMap f)).op := by
    rw [← ES.functor.map_comp, ← ES.functor.map_comp, ← op_comp, ← op_comp]
    exact congrArg (fun m ↦ ES.functor.map m.op) (baseChangeDualIso_hom_naturality S f).symm
  have h4 := (iso_inv_comp_eq (hopfSpecBaseChangeIso' φ (dual A₁))
    (hopfSpecBaseChangeIso' φ (dual A₂)) (hopfSpecBaseChangeIso'_naturality φ (dualMap f))).symm
  have h5 : B.map (ER.functor.map (dualMap f).op) ≫ B.map (cartierDualHopfSpecIso R A₂).inv =
      B.map (cartierDualHopfSpecIso R A₁).inv ≫ B.map (cartierDualMap (ER.functor.map f.op)) := by
    rw [← B.map_comp, ← B.map_comp]
    exact congrArg B.map (iso_inv_comp_eq (cartierDualHopfSpecIso R A₁)
      (cartierDualHopfSpecIso R A₂) (cartierDualHopfSpecIso_naturality (R := R) f)).symm
  simp only [Category.assoc]
  rw [← Category.assoc (cartierDualMap (B.map _)), h1, Category.assoc,
    ← Category.assoc (cartierDualMap (ES.functor.map _)),
    cartierDualHopfSpecIso_naturality (R := S) (baseChangeMap S f), Category.assoc,
    ← Category.assoc (ES.functor.map _), h3, Category.assoc,
    ← Category.assoc (ES.functor.map (baseChangeMap S _).op), h4, Category.assoc, h5]

private noncomputable def explicitBaseChangeCartierDualIso {S : Type u} [CommRing S]
    (φ : R →+* S) (H : FiniteGroupScheme R) :
    cartierDualObj ((baseChangeFiniteGroupScheme φ).obj H) ≅
      (baseChangeFiniteGroupScheme φ).obj (cartierDualObj H) :=
  let e := (hopfEquiv R).counitIso.app H
  (cartierDualFunctor S).mapIso ((baseChangeFiniteGroupScheme φ).mapIso e).op ≪≫
    hopfSpecDualBaseChangeIso φ (coordinateHopfAlgebra R H) ≪≫
    (baseChangeFiniteGroupScheme φ).mapIso ((cartierDualFunctor R).mapIso e.op.symm)

private lemma explicitBaseChangeCartierDualIso_naturality {S : Type u} [CommRing S]
    (φ : R →+* S) {H₁ H₂ : FiniteGroupScheme R} (u : H₁ ⟶ H₂) :
    cartierDualMap ((baseChangeFiniteGroupScheme φ).map u) ≫
        (explicitBaseChangeCartierDualIso φ H₁).hom =
      (explicitBaseChangeCartierDualIso φ H₂).hom ≫
        (baseChangeFiniteGroupScheme φ).map (cartierDualMap u) := by
  let ER := hopfEquiv R; let B := baseChangeFiniteGroupScheme φ
  let e₁ : ER.functor.obj (op (coordinateHopfAlgebra R H₁)) ≅ H₁ := ER.counitIso.app H₁
  let e₂ : ER.functor.obj (op (coordinateHopfAlgebra R H₂)) ≅ H₂ := ER.counitIso.app H₂
  let f : coordinateHopfAlgebra R H₂ ⟶ coordinateHopfAlgebra R H₁ := (ER.inverse.map u).unop
  have hu : ER.functor.map f.op ≫ e₂.hom = e₁.hom ≫ u := ER.counitIso.hom.naturality u
  have h1 : cartierDualMap (B.map u) ≫ cartierDualMap (B.map e₁.hom) =
      cartierDualMap (B.map e₂.hom) ≫ cartierDualMap (B.map (ER.functor.map f.op)) := by
    rw [← cartierDualMap_comp, ← cartierDualMap_comp, ← B.map_comp, ← B.map_comp, hu]
  have h3 : B.map (cartierDualMap (ER.functor.map f.op)) ≫ B.map (cartierDualMap e₁.inv) =
      B.map (cartierDualMap e₂.inv) ≫ B.map (cartierDualMap u) := by
    rw [← B.map_comp, ← B.map_comp, ← cartierDualMap_comp, ← cartierDualMap_comp]
    exact congrArg (fun m ↦ B.map (cartierDualMap m)) (iso_inv_comp_eq e₁ e₂ hu)
  let D₁ := (hopfSpecDualBaseChangeIso φ (coordinateHopfAlgebra R H₁)).hom
  let D₂ := (hopfSpecDualBaseChangeIso φ (coordinateHopfAlgebra R H₂)).hom
  change cartierDualMap (B.map u) ≫ cartierDualMap (B.map e₁.hom) ≫ D₁ ≫
      B.map (cartierDualMap e₁.inv) =
    (cartierDualMap (B.map e₂.hom) ≫ D₂ ≫ B.map (cartierDualMap e₂.inv)) ≫
      B.map (cartierDualMap u)
  rw [← Category.assoc (cartierDualMap (B.map u)), h1, Category.assoc,
    ← Category.assoc (cartierDualMap (B.map (ER.functor.map f.op))),
    hopfSpecDualBaseChangeIso_naturality φ f, Category.assoc, h3, Category.assoc, Category.assoc]

private lemma explicitBaseChangeCartierDualIso_hopfSpec {S : Type u} [CommRing S] (φ : R →+* S)
    (A : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    (explicitBaseChangeCartierDualIso φ ((hopfEquiv R).functor.obj (op A))).hom =
      (hopfSpecDualBaseChangeIso φ A).hom := by
  let ER := hopfEquiv R; let B := baseChangeFiniteGroupScheme φ
  let e := ER.counitIso.app (ER.functor.obj (op A))
  have he : e.hom = ER.functor.map (ER.unitIso.inv.app (op A)) := by
    apply (cancel_epi (ER.functor.map (ER.unitIso.hom.app (op A)))).mp
    change ER.functor.map (ER.unitIso.hom.app (op A)) ≫
        ER.counitIso.hom.app (ER.functor.obj (op A)) = _
    rw [ER.functor_unitIso_comp (op A), ← ER.functor.map_comp, Iso.hom_inv_id_app,
      ER.functor.map_id]; rfl
  have hnat := hopfSpecDualBaseChangeIso_naturality φ (ER.unitIso.inv.app (op A)).unop
  change cartierDualMap (B.map (ER.functor.map (ER.unitIso.inv.app (op A)))) ≫
      (hopfSpecDualBaseChangeIso φ _).hom = (hopfSpecDualBaseChangeIso φ A).hom ≫
      B.map (cartierDualMap (ER.functor.map (ER.unitIso.inv.app (op A)))) at hnat
  change cartierDualMap (B.map e.hom) ≫ (hopfSpecDualBaseChangeIso φ _).hom ≫
      B.map (cartierDualMap e.inv) = (hopfSpecDualBaseChangeIso φ A).hom
  rw [he, ← Category.assoc, hnat, Category.assoc, ← B.map_comp, ← cartierDualMap_comp, ← he,
    Iso.inv_hom_id, cartierDualMap_id]
  change (hopfSpecDualBaseChangeIso φ A).hom ≫ B.map (𝟙 _) = _
  rw [B.map_id, Category.comp_id]

private lemma explicitBaseChangeCartierDualIso_cartierDualDualIso {S : Type u} [CommRing S]
    (φ : R →+* S) (H : FiniteGroupScheme R) :
    let B := baseChangeFiniteGroupScheme φ
    (cartierDualDualIso S (B.obj H)).hom ≫
        cartierDualMap (explicitBaseChangeCartierDualIso φ H).inv =
      B.map (cartierDualDualIso R H).hom ≫
        (explicitBaseChangeCartierDualIso φ (cartierDualObj H)).inv := by
  intro B; let : Algebra R S := φ.toAlgebra; let ER := hopfEquiv R; let ES := hopfEquiv S
  suffices hspec : ∀ (A : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R),
      let G := ER.functor.obj (op A)
      (cartierDualDualIso S (B.obj G)).hom ≫
          cartierDualMap (explicitBaseChangeCartierDualIso φ G).inv =
        B.map (cartierDualDualIso R G).hom ≫
          (explicitBaseChangeCartierDualIso φ (cartierDualObj G)).inv by
    let e : ER.functor.obj (op (coordinateHopfAlgebra R H)) ≅ H := ER.counitIso.app H
    have hnat2inv := iso_inv_comp_eq (explicitBaseChangeCartierDualIso φ H)
      (explicitBaseChangeCartierDualIso φ _) (explicitBaseChangeCartierDualIso_naturality φ e.hom)
    have hnat3 := iso_inv_comp_eq (explicitBaseChangeCartierDualIso φ (cartierDualObj _))
      (explicitBaseChangeCartierDualIso φ (cartierDualObj H))
      (explicitBaseChangeCartierDualIso_naturality φ (cartierDualMap e.hom))
    apply (cancel_epi (B.map e.hom)).mp
    rw [← Category.assoc, cartierDualDualIso_hom_naturality S (B.map e.hom), Category.assoc,
      ← cartierDualMap_comp, hnat2inv, cartierDualMap_comp, ← Category.assoc,
      hspec (coordinateHopfAlgebra R H), Category.assoc, hnat3, ← Category.assoc, ← B.map_comp,
      ← cartierDualDualIso_hom_naturality R e.hom, B.map_comp, Category.assoc]
  intro A G
  apply (cancel_epi (cartierDualDualIso S (B.obj G)).inv).mp
  apply (cancel_mono (explicitBaseChangeCartierDualIso φ (cartierDualObj G)).hom).mp
  rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  let hA := hopfSpecBaseChangeIso' φ A; let hDA := hopfSpecBaseChangeIso' φ (dual A)
  let hDDA := hopfSpecBaseChangeIso' φ (dual (dual A))
  have hstep : ∀ (X : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R),
      cartierDualMap (hopfSpecBaseChangeIso' φ X).hom ≫
        (explicitBaseChangeCartierDualIso φ (ER.functor.obj (op X))).hom =
      (cartierDualHopfSpecIso S (baseChange S X)).hom ≫
        ES.functor.map (baseChangeDualIso S X).hom.op ≫
        (hopfSpecBaseChangeIso' φ (dual X)).inv ≫ B.map (cartierDualHopfSpecIso R X).inv := by
    intro X; rw [explicitBaseChangeCartierDualIso_hopfSpec φ X]
    simp only [hopfSpecDualBaseChangeIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      Iso.op_inv, Iso.op_hom]
    change cartierDualMap (hopfSpecBaseChangeIso' φ X).hom ≫
      cartierDualMap (hopfSpecBaseChangeIso' φ X).inv ≫ _ = _
    rw [← Category.assoc, ← cartierDualMap_comp, Iso.inv_hom_id, cartierDualMap_id,
      Category.id_comp]
  have hev := congrArg (fun f ↦ ES.functor.map f.op) (baseChangeDualIso_evalIso (S := S) A)
  simp only [op_comp, Functor.map_comp] at hev
  apply (cancel_mono (B.map (cartierDualDualIso R G).inv)).mp
  rw [Category.assoc, Category.assoc, ← B.map_comp (cartierDualDualIso R G).hom, Iso.hom_inv_id,
    B.map_id, Category.comp_id]
  apply (cancel_mono hA.hom).mp
  have hRHS := iso_inv_comp_eq (cartierDualDualIso S (B.obj G))
    (cartierDualDualIso S (ES.functor.obj (op (baseChange S A))))
    (cartierDualDualIso_hom_naturality S hA.hom)
  rw [hRHS, cartierDualDualIso_hopfSpec_inv (baseChange S A), cartierDualDualIso_hopfSpec_inv A,
    B.map_comp, B.map_comp]
  have hnat_hA : cartierDualMap (explicitBaseChangeCartierDualIso φ G).inv ≫
        cartierDualMap (B.map (cartierDualHopfSpecIso R A).inv) =
      cartierDualMap (cartierDualMap hA.hom) ≫
        cartierDualMap (cartierDualHopfSpecIso S (baseChange S A)).inv ≫
        cartierDualMap (ES.functor.map (baseChangeDualIso S A).inv.op) ≫
        cartierDualMap hDA.hom := by
    apply (cancel_epi (cartierDualMap (explicitBaseChangeCartierDualIso φ G).hom)).mp
    rw [← Category.assoc, ← cartierDualMap_comp, Iso.inv_hom_id, cartierDualMap_id,
      Category.id_comp]
    apply (cancel_mono (cartierDualMap hDA.inv)).mp
    apply (cancel_mono (cartierDualMap (ES.functor.map (baseChangeDualIso S A).hom.op))).mp
    apply (cancel_mono (cartierDualMap (cartierDualHopfSpecIso S (baseChange S A)).hom)).mp
    simp only [Category.assoc, ← cartierDualMap_comp]; congr 1
    rw [← hstep A, Iso.inv_hom_id_assoc, ← Category.assoc (ES.functor.map _),
      map_op_inv_hom ES.functor (baseChangeDualIso S A), Category.id_comp, Iso.hom_inv_id_assoc]
  simp only [Category.assoc]
  rw [← Category.assoc (explicitBaseChangeCartierDualIso φ (cartierDualObj G)).hom,
    ← explicitBaseChangeCartierDualIso_naturality φ (cartierDualHopfSpecIso R A).inv]
  simp only [Category.assoc]
  rw [← Category.assoc (cartierDualMap (explicitBaseChangeCartierDualIso φ G).inv), hnat_hA]
  simp only [Category.assoc]
  rw [← Category.assoc (cartierDualMap hDA.hom), hstep (dual A)]
  simp only [Category.assoc]
  rw [← Category.assoc (B.map (cartierDualHopfSpecIso R (dual A)).inv), ← B.map_comp,
    Iso.inv_hom_id, B.map_id, Category.id_comp, hopfSpecBaseChangeIso'_naturality φ (evalIso A).hom,
    ← Category.assoc hDDA.inv, Iso.inv_hom_id, Category.id_comp, hev,
    ← Category.assoc (cartierDualMap (ES.functor.map _)),
    cartierDualHopfSpecIso_naturality (R := S) (baseChangeDualIso S A).inv, Category.assoc,
    ← ES.functor.map_comp, ← op_comp, ← ES.functor.map_comp, ← op_comp]
  congr 3; apply Quiver.Hom.op_inj
  rw [Category.assoc, show dualMap (baseChangeDualIso S A).hom ≫
    dualMap (baseChangeDualIso S A).inv = 𝟙 _ from
      map_op_inv_hom dualFunctor (baseChangeDualIso S A), Category.comp_id]

/-- Canonical isomorphism `(H^{(p)})^D ≅ (H^D)^{(p)}`. -/
noncomputable def frobeniusTwistCartierDualIso (p : ℕ) [Fact p.Prime] [CharP R p]
    (H : FiniteGroupScheme R) :
    cartierDualObj (frobeniusTwist p H) ≅ frobeniusTwist p (cartierDualObj H) :=
  explicitBaseChangeCartierDualIso (frobenius R p) H
/-- Canonical isomorphism `(H^{(p^n)})^D ≅ (H^D)^{(p^n)}`. -/
noncomputable def frobeniusTwistIterCartierDualIso (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ)
    (H : FiniteGroupScheme R) :
    cartierDualObj (frobeniusTwistIter p n H) ≅ frobeniusTwistIter p n (cartierDualObj H) :=
  explicitBaseChangeCartierDualIso (iterateFrobenius R p n) H
/-- Naturality of `frobeniusTwistCartierDualIso`. -/
theorem frobeniusTwistCartierDualIso_hom_naturality (p : ℕ) [Fact p.Prime] [CharP R p]
    {H₁ H₂ : FiniteGroupScheme R} (f : H₁ ⟶ H₂) :
    cartierDualMap (frobeniusTwistMap p f) ≫ (frobeniusTwistCartierDualIso p H₁).hom =
      (frobeniusTwistCartierDualIso p H₂).hom ≫ frobeniusTwistMap p (cartierDualMap f) :=
  explicitBaseChangeCartierDualIso_naturality (frobenius R p) f
/-- Naturality of `frobeniusTwistIterCartierDualIso`. -/
theorem frobeniusTwistIterCartierDualIso_hom_naturality (p : ℕ) [Fact p.Prime] [CharP R p]
    (n : ℕ) {H₁ H₂ : FiniteGroupScheme R} (f : H₁ ⟶ H₂) :
    cartierDualMap (frobeniusTwistIterMap p n f) ≫ (frobeniusTwistIterCartierDualIso p n H₁).hom =
      (frobeniusTwistIterCartierDualIso p n H₂).hom ≫
        frobeniusTwistIterMap p n (cartierDualMap f) :=
  explicitBaseChangeCartierDualIso_naturality (iterateFrobenius R p n) f

/-- The `n`-fold iterated Verschiebung `V_H^n : H^{(p^n)} ⟶ H`, Cartier dual to `F_{H^D}^n`. -/
noncomputable def iterVerschiebung (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ)
    (H : FiniteGroupScheme R) : frobeniusTwistIter p n H ⟶ H :=
  (cartierDualDualIso R (frobeniusTwistIter p n H)).hom ≫
    cartierDualMap (iterRelativeFrobenius p n (cartierDualObj H) ≫
      (frobeniusTwistIterCartierDualIso p n H).inv) ≫ (cartierDualDualIso R H).inv
/-- The Verschiebung morphism `V_H : H^{(p)} ⟶ H`, Cartier dual to `F_{H^D}`. -/
noncomputable def verschiebung (p : ℕ) [Fact p.Prime] [CharP R p] (H : FiniteGroupScheme R) :
    frobeniusTwist p H ⟶ H :=
  (eqToIso (frobeniusTwist_eq_iter_one p H)).hom ≫ iterVerschiebung p 1 H

/-- Cartier duality sends `V_H^n` to `F_{H^D}^n` composed with the base-change isomorphism. -/
theorem cartierDualMap_iterVerschiebung (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ)
    (H : FiniteGroupScheme R) :
    cartierDualMap (iterVerschiebung p n H) =
      iterRelativeFrobenius p n (cartierDualObj H) ≫ (frobeniusTwistIterCartierDualIso p n H).inv :=
  cartierDualMap_conjugate_dualIso _

/-- Cartier duality sends `V_H` to `F_{H^D}` composed with the base-change isomorphism. -/
theorem cartierDualMap_verschiebung (p : ℕ) [Fact p.Prime] [CharP R p]
    (H : FiniteGroupScheme R) :
    cartierDualMap (verschiebung p H) =
      relativeFrobenius p (cartierDualObj H) ≫ (frobeniusTwistCartierDualIso p H).inv := by
  have hec : ∀ {φ₁ φ₂ : R →+* R} (h : φ₁ = φ₂),
      (explicitBaseChangeCartierDualIso φ₂ H).inv ≫
        cartierDualMap (eqToIso (congrArg (fun f ↦ (baseChangeFiniteGroupScheme f).obj H) h)).hom =
      (eqToIso (congrArg (fun f ↦
          (baseChangeFiniteGroupScheme f).obj (cartierDualObj H)) h)).inv ≫
        (explicitBaseChangeCartierDualIso φ₁ H).inv := by
    rintro φ₁ _ rfl; simp [cartierDualMap_id]
  dsimp only [verschiebung, relativeFrobenius]
  rw [cartierDualMap_comp, cartierDualMap_iterVerschiebung, Category.assoc, Category.assoc]
  exact congrArg (iterRelativeFrobenius p 1 (cartierDualObj H) ≫ ·)
    (hec (iterateFrobenius_one_eq p).symm)

/-- Cartier duality sends `F_H^n` to `V_{H^D}^n` conjugated by the base-change isomorphism. -/
theorem cartierDualMap_iterRelativeFrobenius (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ)
    (H : FiniteGroupScheme R) :
    cartierDualMap (iterRelativeFrobenius p n H) =
      (frobeniusTwistIterCartierDualIso p n H).hom ≫ iterVerschiebung p n (cartierDualObj H) := by
  apply cartierDualMap_injective; rw [cartierDualMap_comp, cartierDualMap_iterVerschiebung]
  apply (cancel_epi (cartierDualDualIso R H).hom).mp
  dsimp only [frobeniusTwistIterCartierDualIso]
  rw [← cartierDualDualIso_hom_naturality R (iterRelativeFrobenius p n H), ← Category.assoc,
    ← Category.assoc, iterRelativeFrobenius_naturality p n (cartierDualDualIso R H).hom,
    Category.assoc, Category.assoc,
    ← Category.assoc ((baseChangeFiniteGroupScheme (iterateFrobenius R p n)).map _),
    ← explicitBaseChangeCartierDualIso_cartierDualDualIso (iterateFrobenius R p n) H]
  simp only [Category.assoc, ← cartierDualMap_comp, Iso.hom_inv_id, cartierDualMap_id,
    Category.comp_id]

/-- Cartier duality sends `F_H` to `V_{H^D}` conjugated by the base-change isomorphism. -/
theorem cartierDualMap_relativeFrobenius (p : ℕ) [Fact p.Prime] [CharP R p]
    (H : FiniteGroupScheme R) :
    cartierDualMap (relativeFrobenius p H) =
      (frobeniusTwistCartierDualIso p H).hom ≫ verschiebung p (cartierDualObj H) := by
  have hec : ∀ {φ₁ φ₂ : R →+* R} (h : φ₁ = φ₂),
      cartierDualMap (eqToIso (congrArg (fun f ↦ (baseChangeFiniteGroupScheme f).obj H) h)).inv ≫
        (explicitBaseChangeCartierDualIso φ₂ H).hom =
      (explicitBaseChangeCartierDualIso φ₁ H).hom ≫
        (eqToIso (congrArg (fun f ↦
          (baseChangeFiniteGroupScheme f).obj (cartierDualObj H)) h)).hom := by
    rintro φ₁ _ rfl; simp [cartierDualMap_id]
  dsimp only [relativeFrobenius, verschiebung]
  rw [cartierDualMap_comp, cartierDualMap_iterRelativeFrobenius, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ iterVerschiebung p 1 (cartierDualObj H))
    (hec (iterateFrobenius_one_eq p).symm)

/-- Naturality of the iterated Verschiebung morphism. -/
theorem iterVerschiebung_naturality (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ)
    {H₁ H₂ : FiniteGroupScheme R} (f : H₁ ⟶ H₂) :
    frobeniusTwistIterMap p n f ≫ iterVerschiebung p n H₂ = iterVerschiebung p n H₁ ≫ f := by
  apply cartierDualMap_injective
  rw [cartierDualMap_comp, cartierDualMap_comp, cartierDualMap_iterVerschiebung,
    cartierDualMap_iterVerschiebung, ← Category.assoc, iterRelativeFrobenius_naturality,
    Category.assoc, Category.assoc]
  exact congrArg (iterRelativeFrobenius p n (cartierDualObj H₂) ≫ ·)
    (iso_inv_comp_eq _ _ (frobeniusTwistIterCartierDualIso_hom_naturality p n f))

/-- Naturality of the Verschiebung morphism. -/
theorem verschiebung_naturality (p : ℕ) [Fact p.Prime] [CharP R p]
    {H₁ H₂ : FiniteGroupScheme R} (f : H₁ ⟶ H₂) :
    frobeniusTwistMap p f ≫ verschiebung p H₂ = verschiebung p H₁ ≫ f := by
  have hbc : ∀ {φ₁ φ₂ : R →+* R} (h : φ₁ = φ₂),
      (baseChangeFiniteGroupScheme φ₁).map f ≫
        (eqToIso (congrArg (fun g ↦ (baseChangeFiniteGroupScheme g).obj H₂) h)).hom =
      (eqToIso (congrArg (fun g ↦ (baseChangeFiniteGroupScheme g).obj H₁) h)).hom ≫
        (baseChangeFiniteGroupScheme φ₂).map f := by
    rintro φ₁ _ rfl; simp
  dsimp only [verschiebung]
  rw [← Category.assoc, hbc (iterateFrobenius_one_eq p).symm, Category.assoc,
    iterVerschiebung_naturality, Category.assoc]

end VerschiebungAndCartierDuality

section FrobeniusVerschiebungComposition

open scoped TensorProduct
open FiniteLocallyFreeBicommutativeHopfAlgCat
open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat

variable {R : Type u} [CommRing R]

private lemma convPow_id_eq_sum_dualBasis {A : Type u} [CommRing A] [Bialgebra R A]
    [Coalgebra.IsCocomm R A] {ι : Type*} [Fintype ι] (b : Module.Basis ι R A)
    (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ) (a : A) :
    ((WithConv.toConv (AlgHom.id R A)) ^ (p ^ n)).ofConv a =
      ∑ i : ι, (((WithConv.toConv (b.coord i) : ConvolutionDual R A) ^ (p ^ n)).ofConv a) •
        (b i) ^ (p ^ n) := by
  have hlin := congrArg (fun f : WithConv (A →ₗ[R] A) ↦ f.ofConv a)
    (AlgHom.toLinearMap_convPow (WithConv.toConv (AlgHom.id R A)) (p ^ n))
  change ((WithConv.toConv (AlgHom.id R A)) ^ (p ^ n)).ofConv a =
    ((WithConv.toConv (LinearMap.id : A →ₗ[R] A)) ^ (p ^ n)).ofConv a at hlin
  rw [hlin]
  let rankOne : ConvolutionDual R A → A → WithConv (A →ₗ[R] A) :=
    fun φ x ↦ WithConv.toConv (φ.ofConv.smulRight x)
  have hsum : ∀ (s : Finset ι) (f : ι → WithConv (A →ₗ[R] A)),
      (∑ i ∈ s, f i).ofConv = ∑ i ∈ s, (f i).ofConv := fun s f ↦ by
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons j s hj ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg ((f j).ofConv + ·) ih
  have hr1 : rankOne 1 1 = 1 := by
    apply WithConv.ext; ext c
    simp [rankOne, LinearMap.convOne_apply, LinearMap.ofConv_one_eq_counit,
      Algebra.algebraMap_eq_smul_one]
  have hrmul : ∀ (φ ψ : ConvolutionDual R A) (x y : A),
      rankOne φ x * rankOne ψ y = rankOne (φ * ψ) (x * y) := fun φ ψ x y ↦ by
    apply WithConv.ext; ext c
    rw [LinearMap.convMul_apply]; simp only [rankOne, LinearMap.smulRight_apply]
    rw [ConvolutionDual.mul_apply_eq_rTensor]
    have hf : LinearMap.mul' R A ∘ₗ
          TensorProduct.map (φ.ofConv.smulRight x) (ψ.ofConv.smulRight y) =
        (ψ.ofConv ∘ₗ (TensorProduct.lid R A).toLinearMap ∘ₗ φ.ofConv.rTensor A).smulRight
          (x * y) := by
      apply TensorProduct.ext'; intro u v
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.smulRight_apply,
        LinearMap.mul'_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
        map_smul, smul_eq_mul, smul_mul_smul_comm]
    exact LinearMap.congr_fun hf (Coalgebra.comul c)
  have hrpow : ∀ (φ : ConvolutionDual R A) (x : A) (m : ℕ),
      rankOne φ x ^ m = rankOne (φ ^ m) (x ^ m) := fun φ x m ↦ by
    induction m with | zero => simp [hr1] | succ m ih => rw [pow_succ, pow_succ, pow_succ, ih,
      hrmul]
  have hid : WithConv.toConv (LinearMap.id : A →ₗ[R] A) =
      ∑ i : ι, rankOne (WithConv.toConv (b.coord i)) (b i) := by
    apply WithConv.ext; ext c; rw [hsum, LinearMap.sum_apply]
    simp only [LinearMap.id_apply, rankOne, LinearMap.smulRight_apply]; exact (b.sum_repr c).symm
  have hpow : (WithConv.toConv (LinearMap.id : A →ₗ[R] A)) ^ (p ^ n) =
      ∑ i : ι, rankOne ((WithConv.toConv (b.coord i)) ^ (p ^ n)) ((b i) ^ (p ^ n)) := by
    rw [hid]
    by_cases hnt : Nontrivial (WithConv (A →ₗ[R] A))
    · have : CharP (WithConv (A →ₗ[R] A)) p :=
        (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
          (by rw [← map_natCast (algebraMap R _), CharP.cast_eq_zero R p, map_zero])
      rw [sum_pow_char_pow]; exact Finset.sum_congr rfl fun i _ ↦ hrpow _ _ _
    · rw [not_nontrivial_iff_subsingleton] at hnt; exact Subsingleton.elim _ _
  rw [hpow, hsum, LinearMap.sum_apply]; rfl

private lemma baseChange_repr_tmul {S : Type u} [CommRing S] [Algebra R S]
    (A : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι R A) (x : baseChange S A) :
    x = ∑ i : ι, (((baseChangeDualIso S A).hom
      (Algebra.TensorProduct.includeRight (R := R) (A := S)
        (WithConv.toConv (b.coord i) : ConvolutionDual R A))).ofConv x) ⊗ₜ[R] b i := by
  classical
  let b' := b.baseChange S
  have hrepr : x = ∑ i : ι, (b'.repr x i) ⊗ₜ[R] b i := by
    conv_lhs => rw [← b'.sum_repr x]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [b', Module.Basis.baseChange_apply, TensorProduct.smul_tmul']
  have hcoeff : ∀ j : ι, ((baseChangeDualIso S A).hom
      (Algebra.TensorProduct.includeRight (R := R) (A := S)
        (WithConv.toConv (b.coord j) : ConvolutionDual R A))).ofConv x = b'.repr x j := fun j ↦ by
    conv_lhs => rw [hrepr]
    rw [map_sum]
    have hterm : ∀ i : ι, ((baseChangeDualIso S A).hom
        ((1 : S) ⊗ₜ[R] (WithConv.toConv (b.coord j) : ConvolutionDual R A))).ofConv
        ((b'.repr x i) ⊗ₜ[R] b i) = if i = j then b'.repr x i else 0 := fun i ↦ by
      rw [baseChangeDualIso_hom_apply_tmul_apply_tmul]
      simp only [b.coord_apply, b.repr_self, one_mul]
      split_ifs with hij
      · subst hij; simp
      · simp [Finsupp.single_eq_of_ne (Ne.symm hij)]
    change ∑ i : ι, ((baseChangeDualIso S A).hom
        ((1 : S) ⊗ₜ[R] (WithConv.toConv (b.coord j) : ConvolutionDual R A))).ofConv
        ((b'.repr x i) ⊗ₜ[R] b i) = b'.repr x j
    simp_rw [hterm]; simp
  conv_lhs => rw [hrepr]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hcoeff i]

private lemma map_baseChange_eq_sum {S : Type u} [CommRing S] [Algebra R S]
    (A : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι R A) (f : baseChange S A →+* A) (g : S →+* A) (h : A →+* A)
    (hfL : ∀ s : S, f (Algebra.TensorProduct.includeLeftRingHom s) = g s)
    (hfR : ∀ a : A, f (Algebra.TensorProduct.includeRight (R := R) (A := S) a) = h a)
    (x : baseChange S A) :
    f x = ∑ i : ι, g (((baseChangeDualIso S A).hom
      (Algebra.TensorProduct.includeRight (R := R) (A := S)
        (WithConv.toConv (b.coord i) : ConvolutionDual R A))).ofConv x) * h (b i) := by
  conv_lhs => rw [baseChange_repr_tmul A b x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show ∀ (s : S) (a : A), s ⊗ₜ[R] a = Algebra.TensorProduct.includeLeftRingHom s *
      Algebra.TensorProduct.includeRight (R := R) (A := S) a from fun s a ↦ by
        change s ⊗ₜ[R] a = (s ⊗ₜ[R] (1 : A)) * ((1 : S) ⊗ₜ[R] a)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul], map_mul, hfL, hfR]

private lemma hopfSpec_map_left {H K : CommHopfAlgCat.{u} R} (f : H ⟶ K) :
    ((hopfSpec (CommRingCat.of R)).map f.op).hom.hom.left =
      Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom f.hom)) :=
  algSpec_map_left_ofAlgHom R f.hom.toAlgHom

private lemma dualMap_apply_apply {H K : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R}
    (f : H ⟶ K) (η : dual K) (x : H) : (dualMap f η).ofConv x = η.ofConv (f x) := by
  change (toBialgHom (dualMap f) η).ofConv x = _
  rw [toBialgHom_dualMap]; exact ConvolutionDual.map_apply_apply _ _ _ x

private lemma hopfSpec_mulBy_eq (A : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R)
    (f : A ⟶ A) (m : ℕ)
    (hf : ∀ a : A, f a = ((WithConv.toConv (AlgHom.id R A)) ^ m).ofConv a) :
    (hopfEquiv R).functor.map f.op = mulBy ((hopfEquiv R).functor.obj (op A)) m := by
  let G := (hopfEquiv R).functor.obj (op A)
  let e : (forgetToGrp R).obj G ≅ (hopfSpec (CommRingCat.of R)).obj (op A.obj) :=
    (functorCompιIso R).app (op A)
  apply (Functor.FullyFaithful.ofFullyFaithful (forgetToGrp R)).map_injective
  apply (cancel_epi e.inv).mp; apply (cancel_mono e.hom).mp
  have hnat := (functorCompιIso R).hom.naturality f.op
  change (forgetToGrp R).map ((hopfEquiv R).functor.map f.op) ≫ e.hom =
    e.hom ≫ (hopfSpec (CommRingCat.of R)).map f.hom.op at hnat
  rw [Category.assoc, Category.assoc, hnat, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  apply Grp.hom_ext
  let : Monoid (((forgetToGrp R).obj G).X ⟶ ((forgetToGrp R).obj G).X) := Hom.monoid
  let : Monoid (((hopfSpec (CommRingCat.of R)).obj (op A.obj)).X ⟶
      ((hopfSpec (CommRingCat.of R)).obj (op A.obj)).X) := Hom.monoid
  let : Monoid ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R))) := Hom.monoid
  have hmul : ((forgetToGrp R).map (mulBy G m)).hom.hom = (𝟙 ((forgetToGrp R).obj G).X) ^ m := by
    rw [← toCommGrp_map_hom_hom_hom, toCommGrp_map_mulBy, CommGrp.nsmul_hom_hom_hom]; rfl
  have hR : (e.inv ≫ (forgetToGrp R).map (mulBy G m) ≫ e.hom).hom.hom =
      (𝟙 ((hopfSpec (CommRingCat.of R)).obj (op A.obj)).X) ^ m := by
    rw [Grp.comp_hom_hom, Grp.comp_hom_hom, hmul, ← Category.assoc, MonObj.comp_pow,
      MonObj.pow_comp, Category.assoc,
      show e.inv.hom.hom ≫ 𝟙 ((forgetToGrp R).obj G).X ≫ e.hom.hom.hom =
        𝟙 ((hopfSpec (CommRingCat.of R)).obj (op A.obj)).X by
          rw [Category.id_comp, ← Grp.comp_hom_hom, Iso.inv_hom_id]; rfl]
  have hid_eq : Spec.mapMulEquiv (R := R) (S := A) (T := A)
      (WithConv.toConv (AlgHom.id R A)) = 𝟙 ((Spec (CommRingCat.of A)).asOver _) := by
    apply Over.OverMorphism.ext; rw [CommHopfAlgCat.mapMulEquiv_left]; exact Spec.map_id _
  rw [hR, show (𝟙 ((hopfSpec (CommRingCat.of R)).obj (op A.obj)).X) ^ m =
      Spec.mapMulEquiv (R := R) (S := A) (T := A) ((WithConv.toConv (AlgHom.id R A)) ^ m) by
        rw [map_pow, hid_eq]; rfl]
  apply Over.OverMorphism.ext
  rw [CommHopfAlgCat.mapMulEquiv_left, hopfSpec_map_left]; congr 1; ext a; exact hf a

private lemma eqToIso_over_pullback_inv_eq_congrHom_inv {S : Scheme.{u}}
    {s₁ s₂ : S ⟶ S} (hs : s₁ = s₂) (G : Grp (Over S)) :
    (eqToIso (by rw [hs] : (Over.pullback s₁).mapGrp.obj G =
        (Over.pullback s₂).mapGrp.obj G)).inv.hom.hom.left = (pullback.congrHom rfl hs).inv := by
  subst hs; simp [pullback.congrHom]; rfl

private lemma pullback_congrHom_inv_fst_snd {C : Type*} [Category C] {X Y Z : C}
    {f : X ⟶ Z} {g₁ g₂ : Y ⟶ Z} [HasPullback f g₁] [HasPullback f g₂] (h : g₁ = g₂) :
    ((pullback.congrHom rfl h).inv ≫ pullback.snd f g₁ = pullback.snd f g₂) ∧
    ((pullback.congrHom rfl h).inv ≫ pullback.fst f g₁ = pullback.fst f g₂) := by
  subst h; simp [pullback.congrHom]

private lemma pullback_symm_specIso_fst_snd {S A : Type u} [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] :
    (((pullbackSymmetry (Spec ↧A ↘ Spec ↧R) (Spec ↧S ↘ Spec ↧R)).hom ≫
        (pullbackSpecIso' R S A).hom) ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
        (R := R) (A := S) (B := A))) = pullback.snd _ _) ∧
    (((pullbackSymmetry (Spec ↧A ↘ Spec ↧R) (Spec ↧S ↘ Spec ↧R)).hom ≫
        (pullbackSpecIso' R S A).hom) ≫
      Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
        (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := A)))) = pullback.fst _ _) := by
  refine ⟨?_, ?_⟩
  · rw [Category.assoc, ← pullbackSpecIso_inv_fst R S A]
    change (pullbackSymmetry _ _).hom ≫ (pullbackSpecIso R S A).hom ≫
      (pullbackSpecIso R S A).inv ≫ pullback.fst _ _ = _
    rw [Iso.hom_inv_id_assoc, pullbackSymmetry_hom_comp_fst]; rfl
  · rw [Category.assoc, ← pullbackSpecIso_inv_snd R S A]
    change (pullbackSymmetry _ _).hom ≫ (pullbackSpecIso R S A).hom ≫
      (pullbackSpecIso R S A).inv ≫ pullback.snd _ _ = _
    rw [Iso.hom_inv_id_assoc, pullbackSymmetry_hom_comp_snd]; rfl

private lemma iterRelativeFrobenius_hopfSpec_grp (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ)
    (A : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    let _ : Algebra R R := (iterateFrobenius R p n).toAlgebra
    let G := (hopfEquiv R).functor.obj (op A)
    let frobA : baseChange R A ⟶ A :=
      ((hopfEquiv R).fullyFaithfulFunctor.preimage
        (iterRelativeFrobenius p n G ≫
          (hopfSpecBaseChangeIso' (iterateFrobenius R p n) A).hom)).unop
    (hopfSpec (CommRingCat.of R)).map frobA.hom.op =
      Scheme.iterateRelativeFrobeniusGrpHom (Spec (CommRingCat.of R)) p
          (Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of R)) n
          ((hopfSpec (CommRingCat.of R)).obj (op A.obj)) ≫
        (eqToIso (by rw [Scheme.Spec_map_iterateFrobenius R n])).inv ≫
        (AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (R := R) (S := R) A.obj).hom := by
  intro _ G frobA; let φ := iterateFrobenius R p n
  let hA := hopfSpecBaseChangeIso' φ A; let ιR := functorCompιIso R
  let e : (forgetToGrp R).obj G ≅ (hopfSpec (CommRingCat.of R)).obj (op A.obj) := ιR.app (op A)
  have hgrp : (hopfSpec (CommRingCat.of R)).map frobA.hom.op =
      e.inv ≫ (forgetToGrp R).map (iterRelativeFrobenius p n G ≫ hA.hom) ≫
        (ιR.app (op (baseChange R A))).hom := by
    have hnat := ιR.hom.naturality frobA.op
    change (forgetToGrp R).map ((hopfEquiv R).functor.map frobA.op) ≫
        (ιR.app (op (baseChange R A))).hom =
      e.hom ≫ (hopfSpec (CommRingCat.of R)).map frobA.hom.op at hnat
    have hfrob : (hopfEquiv R).functor.map frobA.op = iterRelativeFrobenius p n G ≫ hA.hom :=
      (hopfEquiv R).fullyFaithfulFunctor.map_preimage _
    rw [← hfrob, hnat, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hfg : (forgetToGrp R).map (iterRelativeFrobenius p n G ≫ hA.hom) ≫
        (ιR.app (op (baseChange R A))).hom =
      Scheme.iterateRelativeFrobeniusGrpHom (Spec (CommRingCat.of R)) p
          (Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of R)) n ((forgetToGrp R).obj G) ≫
        (eqToIso (by rw [Scheme.Spec_map_iterateFrobenius R n])).inv ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom φ))).mapGrp.map e.hom ≫
        (AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (R := R) (S := R) A.obj).hom := by
    rw [Functor.map_comp, forgetToGrp_map_iterRelativeFrobenius,
      forgetToGrp_map_hopfSpecBaseChangeIso']
    dsimp only [frobeniusTwistIterForgetIso, Iso.trans_inv]; simp only [Category.assoc]
    have hι : (AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (R := R) (S := R) A.obj).hom ≫
        (functorCompιIso R).inv.app (op (baseChange R A)) ≫
        (ιR.app (op (baseChange R A))).hom =
        (AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (R := R) (S := R) A.obj).hom := by
      rw [show (functorCompιIso R).inv.app (op (baseChange R A)) ≫
          (ιR.app (op (baseChange R A))).hom =
            𝟙 _ from Iso.inv_hom_id (ιR.app _)]; exact Category.comp_id _
    rw [hι]; refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    rw [← Category.assoc, show ((baseChangeForgetToGrpIso (iterateFrobenius R p n)).app G).inv ≫
        ((baseChangeForgetToGrpIso φ).app ((hopfEquiv R).functor.obj (op A))).hom = 𝟙 _ from
      Iso.inv_hom_id ((baseChangeForgetToGrpIso φ).app G), Category.id_comp]; rfl
  have hpull_comm : ∀ {s₁ s₂ : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of R)} (hs : s₁ = s₂)
      {Z : Grp (Over (Spec (CommRingCat.of R)))}
      (f : (Over.pullback s₁).mapGrp.obj ((hopfSpec (CommRingCat.of R)).obj (op A.obj)) ⟶ Z),
      (Over.pullback s₂).mapGrp.map e.inv ≫
        (eqToIso (by rw [hs])).inv ≫ (Over.pullback s₁).mapGrp.map e.hom ≫ f =
      (eqToIso (by rw [hs])).inv ≫ f := by
    rintro s₁ _ rfl Z f
    simp only [eqToIso_refl, Iso.refl_inv, Category.id_comp, ← Category.assoc, ← Functor.map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  rw [hgrp, hfg, ← Category.assoc, iterateRelativeFrobeniusGrpHom_naturality p _ n e.inv,
    Category.assoc]
  exact congrArg (_ ≫ ·) (hpull_comm (Scheme.Spec_map_iterateFrobenius R n)
    (AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (R := R) (S := R) A.obj).hom)

private lemma iterRelativeFrobenius_hopfSpec_spec (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ)
    (A : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    let _ : Algebra R R := (iterateFrobenius R p n).toAlgebra
    let G := (hopfEquiv R).functor.obj (op A)
    let frobA : baseChange R A ⟶ A :=
      ((hopfEquiv R).fullyFaithfulFunctor.preimage
        (iterRelativeFrobenius p n G ≫
          (hopfSpecBaseChangeIso' (iterateFrobenius R p n) A).hom)).unop
    (∀ r : R, frobA (Algebra.TensorProduct.includeLeftRingHom r) = algebraMap R A r) ∧
    (∀ a : A, frobA (Algebra.TensorProduct.includeRight (R := R) (A := R) a) = a ^ (p ^ n)) := by
  intro _ G frobA; let φ := iterateFrobenius R p n
  by_cases hnt : Nontrivial A
  swap
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
  have hsch : Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom frobA.hom.hom)) =
      (Spec ↧A ↘ Spec ↧R).iterateRelativeFrobenius p
          (Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of R)) n ≫
        (pullback.congrHom rfl (show (Spec ↧R ↘ Spec ↧R) =
          (Spec (CommRingCat.of R)).iterateFrobenius p
            (Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of R)) n from
          Scheme.Spec_map_iterateFrobenius R n)).inv ≫
        (pullbackSymmetry (Spec ↧A ↘ Spec ↧R) (Spec ↧R ↘ Spec ↧R)).hom ≫
        (pullbackSpecIso' R R A).hom := by
    have hleft := congrArg (fun u ↦ u.hom.hom.left) (iterRelativeFrobenius_hopfSpec_grp p n A)
    rw [hopfSpec_map_left] at hleft; rw [hleft]
    simp only [Grp.comp_hom_hom, Over.comp_left, Scheme.iterateRelativeFrobeniusGrpHom_hom_hom_left]
    rw [@AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso_hom_hom_hom_left R R _ _ φ.toAlgebra A.obj,
      Iso.trans_hom,
        eqToIso_over_pullback_inv_eq_congrHom_inv (Scheme.Spec_map_iterateFrobenius R n)
        ((hopfSpec (CommRingCat.of R)).obj (op A.obj))]; rfl
  have hpbs := @pullback_symm_specIso_fst_snd R _ R A _ _ φ.toAlgebra _
  refine ⟨fun r ↦ ?_, fun a ↦ ?_⟩
  · have hfst := congrArg (· ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := R) (B := A)))) hsch
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, Category.assoc, Category.assoc, hpbs.1,
      (pullback_congrHom_inv_fst_snd _).1, Scheme.Hom.iterateRelativeFrobenius_snd] at hfst
    exact congrArg (fun g : R →+* A ↦ g r) (CommRingCat.hom_ext_iff.mp (Spec.map_injective hfst))
  · have hsnd := congrArg (· ≫ Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
        (Algebra.TensorProduct.includeRight (R := R) (A := R) (B := A))))) hsch
    have : CharP A p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
      (by rw [← map_natCast (algebraMap R A), CharP.cast_eq_zero R p, map_zero])
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, Category.assoc, Category.assoc, hpbs.2,
      (pullback_congrHom_inv_fst_snd _).2, Scheme.Hom.iterateRelativeFrobenius_fst,
      ← Scheme.Spec_map_iterateFrobenius A n] at hsnd
    exact (congrArg (fun g : A →+* A ↦ g a)
      (CommRingCat.hom_ext_iff.mp (Spec.map_injective hsnd))).trans (iterateFrobenius_def p n a)

private lemma iterVerschiebung_hopfSpec_eval (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ)
    (A : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) (ψ : ConvolutionDual R A) (a : A) :
    let rhs : R := (ψ ^ (p ^ n)).ofConv a
    let _ : Algebra R R := (iterateFrobenius R p n).toAlgebra
    let G := (hopfEquiv R).functor.obj (op A)
    let verschA : A ⟶ baseChange R A :=
      ((hopfEquiv R).fullyFaithfulFunctor.preimage
        ((hopfSpecBaseChangeIso' (iterateFrobenius R p n) A).inv ≫ iterVerschiebung p n G)).unop
    ((baseChangeDualIso R A).hom
      (Algebra.TensorProduct.includeRight (R := R) (A := R) ψ)).ofConv (verschA a) = rhs := by
  intro rhs _ G verschA
  let φ := iterateFrobenius R p n; let ER := hopfEquiv R
  let hA := hopfSpecBaseChangeIso' φ A; let hDA := hopfSpecBaseChangeIso' φ (dual A)
  have hcd : cartierDualMap (ER.functor.map verschA.op) =
      (iterRelativeFrobenius p n (cartierDualObj G) ≫
        (explicitBaseChangeCartierDualIso φ G).inv) ≫ cartierDualMap hA.inv := by
    have h := congrArg cartierDualMap (ER.fullyFaithfulFunctor.map_preimage
      (hA.inv ≫ iterVerschiebung p n G))
    rw [cartierDualMap_comp, cartierDualMap_iterVerschiebung] at h; exact h
  have hbc : (explicitBaseChangeCartierDualIso φ G).inv ≫ cartierDualMap hA.inv =
      (baseChangeFiniteGroupScheme φ).map (cartierDualHopfSpecIso R A).hom ≫ hDA.hom ≫
      ER.functor.map (baseChangeDualIso R A).inv.op ≫
      (cartierDualHopfSpecIso R (baseChange R A)).inv := by
    apply (cancel_epi (explicitBaseChangeCartierDualIso φ G).hom).mp
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp,
      explicitBaseChangeCartierDualIso_hopfSpec]
    simp only [hopfSpecDualBaseChangeIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      Iso.op_inv, Iso.op_hom, Category.assoc]
    symm; change cartierDualMap hA.inv ≫ _ = cartierDualMap hA.inv
    rw [← Category.assoc ((baseChangeFiniteGroupScheme φ).map (cartierDualHopfSpecIso R A).inv),
      ← (baseChangeFiniteGroupScheme φ).map_comp, Iso.inv_hom_id,
      (baseChangeFiniteGroupScheme φ).map_id, Category.id_comp, ← Category.assoc hDA.inv,
      Iso.inv_hom_id, Category.id_comp, ← Category.assoc (ER.functor.map _),
      map_op_inv_hom ER.functor (baseChangeDualIso R A), Category.id_comp, Iso.hom_inv_id,
      Category.comp_id]
  have hstep : iterRelativeFrobenius p n (ER.functor.obj (op (dual A))) ≫ hDA.hom =
      ER.functor.map ((baseChangeDualIso R A).hom ≫ dualMap verschA).op := by
    rw [op_comp, ER.functor.map_comp]
    apply (cancel_epi (cartierDualHopfSpecIso R A).hom).mp
    rw [← Category.assoc, iterRelativeFrobenius_naturality, Category.assoc]
    apply (cancel_mono (ER.functor.map (baseChangeDualIso R A).inv.op)).mp
    apply (cancel_mono (cartierDualHopfSpecIso R (baseChange R A)).inv).mp
    simp only [Category.assoc]
    rw [← hbc, ← Category.assoc (iterRelativeFrobenius p n (cartierDualObj G)), ← hcd,
      ← Category.assoc (ER.functor.map (baseChangeDualIso R A).hom.op),
      map_op_inv_hom ER.functor (baseChangeDualIso R A), Category.id_comp]
    apply (cancel_mono (cartierDualHopfSpecIso R (baseChange R A)).hom).mp
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact cartierDualHopfSpecIso_naturality verschA
  have hdual_eq : (baseChangeDualIso R A).hom ≫ dualMap verschA =
      (ER.fullyFaithfulFunctor.preimage
        (iterRelativeFrobenius p n (ER.functor.obj (op (dual A))) ≫ hDA.hom)).unop := by
    apply Quiver.Hom.op_inj; apply ER.fullyFaithfulFunctor.map_injective
    rw [Quiver.Hom.op_unop, ER.fullyFaithfulFunctor.map_preimage]; exact hstep.symm
  have happ := congrArg (fun g : baseChange R (dual A) ⟶ dual A ↦
      (g (Algebra.TensorProduct.includeRight (R := R) (A := R) ψ)).ofConv a) hdual_eq
  change ((dualMap verschA) ((baseChangeDualIso R A).hom
      (Algebra.TensorProduct.includeRight (R := R) (A := R) ψ))).ofConv a = _ at happ
  rw [dualMap_apply_apply verschA _ a] at happ
  rw [happ, (iterRelativeFrobenius_hopfSpec_spec p n (dual A)).2 ψ]

private lemma baseChange_frob_comp_versch_eq {S : Type u} [CommRing S] [Algebra R S]
    (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ)
    (e : S ≃+* R) (he : ∀ r : R, e (algebraMap R S r) = r ^ (p ^ n))
    (A : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) {ι : Type*} [Finite ι]
    (b : Module.Basis ι R A) (f : baseChange S A →+* A) (v : A →+* baseChange S A)
    (vf : A ⟶ A) (hvf : ∀ a : A, vf a = f (v a))
    (hfL : ∀ s : S, f (Algebra.TensorProduct.includeLeftRingHom s) = algebraMap R A (e s))
    (hfR : ∀ a : A, f (Algebra.TensorProduct.includeRight (R := R) (A := S) a) = a ^ (p ^ n))
    (hvL : ∀ s : S, v (algebraMap R A (e s)) = Algebra.TensorProduct.includeLeftRingHom s)
    (x : baseChange S A) : v (f x) = (baseChangeMap S vf) x := by
  have : Fintype ι := Fintype.ofFinite ι
  have he_inv : ∀ s : S, s ^ (p ^ n) = algebraMap R S (e s) := fun s ↦ by
    apply e.injective; rw [map_pow, he]
  induction x using TensorProduct.inductionOn with
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
  | tmul s a =>
    have htmul : ∀ (t : S) (c : A), t ⊗ₜ[R] c = Algebra.TensorProduct.includeLeftRingHom t *
        Algebra.TensorProduct.includeRight (R := R) (A := S) c := fun t c ↦ by
      change t ⊗ₜ[R] c = (t ⊗ₜ[R] (1 : A)) * ((1 : S) ⊗ₜ[R] c)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hR_side : (baseChangeMap S vf) (s ⊗ₜ[R] a) = s ⊗ₜ[R] f (v a) := by
      change (toBialgHom (baseChangeMap S vf)) (s ⊗ₜ[R] a) = _
      rw [toBialgHom_baseChangeMap, Bialgebra.TensorProduct.map_tmul, BialgHom.id_apply]
      exact congrArg (s ⊗ₜ[R] ·) (hvf a)
    have hpow_va : (v a) ^ (p ^ n) = (1 : S) ⊗ₜ[R] f (v a) := by
      have hrepr := baseChange_repr_tmul A b (v a)
      by_cases hnt : Nontrivial (baseChange S A)
      · have : CharP (baseChange S A) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
          (by rw [← map_natCast (algebraMap S _), ← map_natCast (algebraMap R S),
            CharP.cast_eq_zero R p, map_zero, map_zero])
        conv_lhs => rw [hrepr]
        rw [sum_pow_char_pow]
        have hterm : ∀ (t : S) (c : A),
            (t ⊗ₜ[R] c : baseChange S A) ^ (p ^ n) = (1 : S) ⊗ₜ[R] f (t ⊗ₜ[R] c) := fun t c ↦ by
          rw [htmul t c, mul_pow, map_mul, hfL, hfR]
          change (t ⊗ₜ[R] (1 : A)) ^ (p ^ n) * ((1 : S) ⊗ₜ[R] c) ^ (p ^ n) = _
          rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, one_pow,
            he_inv, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
            ← Algebra.smul_def (e t) (c ^ (p ^ n)), ← TensorProduct.smul_tmul,
            Algebra.smul_def, mul_one]
        simp_rw [hterm]; rw [← TensorProduct.tmul_sum, ← map_sum, ← hrepr]
      · rw [not_nontrivial_iff_subsingleton] at hnt; exact Subsingleton.elim _ _
    rw [hR_side, htmul s a, map_mul, hfL, hfR, map_mul, map_pow, hvL, hpow_va]
    change (s ⊗ₜ[R] (1 : A)) * ((1 : S) ⊗ₜ[R] f (v a)) = s ⊗ₜ[R] f (v a)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private lemma hopfAlg_hom_ext {A B : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R}
    {f g : A ⟶ B} (h : ∀ x : A, f x = g x) : f = g :=
  FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext (BialgHom.ext h)

private lemma hopfAlg_commutes {A B : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R}
    (f : A ⟶ B) (r : R) : f (algebraMap R A r) = algebraMap R B r := f.hom.hom.toAlgHom.commutes r

private lemma iterFrob_iterVersch_hopfSpec (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ)
    (A : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) [Module.Free R A] :
    let G := (hopfEquiv R).functor.obj (op A)
    (iterRelativeFrobenius p n G ≫ iterVerschiebung p n G = mulBy G (p ^ n)) ∧
    (iterVerschiebung p n G ≫ iterRelativeFrobenius p n G =
      mulBy (frobeniusTwistIter p n G) (p ^ n)) := by
  classical
  intro G; let φ := iterateFrobenius R p n; let : Algebra R R := φ.toAlgebra
  let ER := hopfEquiv R; let hA := hopfSpecBaseChangeIso' φ A
  let frobA : baseChange R A ⟶ A :=
    (ER.fullyFaithfulFunctor.preimage (iterRelativeFrobenius p n G ≫ hA.hom)).unop
  let verschA : A ⟶ baseChange R A :=
    (ER.fullyFaithfulFunctor.preimage (hA.inv ≫ iterVerschiebung p n G)).unop
  let b := Module.Free.chooseBasis R A
  let _ : Finite (Module.Free.ChooseBasisIndex R A) := inferInstance
  let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex R A)
  have hfspec := iterRelativeFrobenius_hopfSpec_spec p n A
  have hVF_comp : iterRelativeFrobenius p n G ≫ iterVerschiebung p n G =
      ER.functor.map (verschA ≫ frobA).op := by
    rw [op_comp, ER.functor.map_comp]; dsimp only [frobA, verschA]
    rw [Quiver.Hom.op_unop, Quiver.Hom.op_unop, ER.fullyFaithfulFunctor.map_preimage,
      ER.fullyFaithfulFunctor.map_preimage, Category.assoc, Iso.hom_inv_id_assoc]
  have hVF : iterRelativeFrobenius p n G ≫ iterVerschiebung p n G = mulBy G (p ^ n) := by
    rw [hVF_comp]; apply hopfSpec_mulBy_eq; intro a
    have hsum := @map_baseChange_eq_sum R _ R _ φ.toAlgebra A _ _ b
      (RingHomClass.toRingHom frobA.hom.hom) (algebraMap R A)
      { toFun := (· ^ (p ^ n)), map_one' := one_pow _, map_mul' := fun x y ↦ mul_pow x y _
        map_zero' := zero_pow (pow_pos (Fact.out : p.Prime).pos n).ne'
        map_add' := fun x y ↦ by
          by_cases hnt : Nontrivial A
          · have : CharP A p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
              (by rw [← map_natCast (algebraMap R A), CharP.cast_eq_zero R p, map_zero])
            exact add_pow_char_pow x y p n
          · rw [not_nontrivial_iff_subsingleton] at hnt; exact Subsingleton.elim _ _ }
      hfspec.1 hfspec.2 (verschA a)
    change (RingHomClass.toRingHom frobA.hom.hom) (verschA a) = _
    rw [hsum, convPow_id_eq_sum_dualBasis b p n a]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iterVerschiebung_hopfSpec_eval p n A (WithConv.toConv (b.coord i)) a, Algebra.smul_def]; rfl
  refine ⟨hVF, ?_⟩
  apply (cancel_epi hA.inv).mp; apply (cancel_mono hA.hom).mp
  have hL : hA.inv ≫ iterVerschiebung p n G ≫ iterRelativeFrobenius p n G ≫ hA.hom =
      ER.functor.map (frobA ≫ verschA).op := by
    rw [op_comp, ER.functor.map_comp]; dsimp only [frobA, verschA]
    rw [Quiver.Hom.op_unop, Quiver.Hom.op_unop, ER.fullyFaithfulFunctor.map_preimage,
      ER.fullyFaithfulFunctor.map_preimage, Category.assoc]
  have hR : hA.inv ≫ mulBy (frobeniusTwistIter p n G) (p ^ n) ≫ hA.hom =
      ER.functor.map (baseChangeMap R (verschA ≫ frobA)).op := by
    rw [← frobeniusTwistIterMap_mulBy, ← hVF, hVF_comp]
    have hnat := hopfSpecBaseChangeIso'_naturality φ (verschA ≫ frobA)
    change (frobeniusTwistIterMap p n (ER.functor.map (verschA ≫ frobA).op)) ≫ hA.hom =
      hA.hom ≫ ER.functor.map (baseChangeMap R (verschA ≫ frobA)).op at hnat
    rw [hnat, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [Category.assoc, Category.assoc, Category.assoc, hL, hR]
  congr 1; apply congrArg Quiver.Hom.op; apply hopfAlg_hom_ext; intro x
  exact @baseChange_frob_comp_versch_eq R _ R _ φ.toAlgebra p _ _ n (RingEquiv.refl R)
    (fun r ↦ iterateFrobenius_def p n r) A _ _ b
    (RingHomClass.toRingHom frobA.hom.hom) (RingHomClass.toRingHom verschA.hom.hom)
    (verschA ≫ frobA) (fun _ ↦ rfl) hfspec.1 hfspec.2 (fun r ↦ hopfAlg_commutes verschA r) x

/-- Over `R` of characteristic `p` with `O(H)` free, `V_H^n ∘ F_H^n = [p^n]_H`. -/
@[simp] theorem iterRelativeFrobenius_comp_iterVerschiebung (p : ℕ) [Fact p.Prime] [CharP R p]
    (n : ℕ) (H : FiniteGroupScheme R) [Module.Free R (coordinateHopfAlgebra R H)] :
    iterRelativeFrobenius p n H ≫ iterVerschiebung p n H = mulBy H (p ^ n) := by
  let e : (hopfEquiv R).functor.obj (op (coordinateHopfAlgebra R H)) ≅ H :=
    (hopfEquiv R).counitIso.app H
  apply (cancel_epi e.hom).mp
  rw [← Category.assoc, iterRelativeFrobenius_naturality, Category.assoc,
    iterVerschiebung_naturality, ← Category.assoc,
    (iterFrob_iterVersch_hopfSpec p n (coordinateHopfAlgebra R H)).1, mulBy_naturality]

/-- Over `R` of characteristic `p` with `O(H)` free, `F_H^n ∘ V_H^n = [p^n]_{H^{(p^n)}}`. -/
@[simp] theorem iterVerschiebung_comp_iterRelativeFrobenius (p : ℕ) [Fact p.Prime] [CharP R p]
    (n : ℕ) (H : FiniteGroupScheme R) [Module.Free R (coordinateHopfAlgebra R H)] :
    iterVerschiebung p n H ≫ iterRelativeFrobenius p n H =
      mulBy (frobeniusTwistIter p n H) (p ^ n) := by
  let e : (hopfEquiv R).functor.obj (op (coordinateHopfAlgebra R H)) ≅ H :=
    (hopfEquiv R).counitIso.app H
  apply (cancel_epi (frobeniusTwistIterMap p n e.hom)).mp
  rw [← Category.assoc, iterVerschiebung_naturality, Category.assoc,
    iterRelativeFrobenius_naturality, ← Category.assoc,
    (iterFrob_iterVersch_hopfSpec p n (coordinateHopfAlgebra R H)).2, mulBy_naturality]

/-- Over `R` of characteristic `p` with `O(H)` free, `V_H ∘ F_H = [p]_H`. -/
@[simp] theorem relativeFrobenius_comp_verschiebung (p : ℕ) [Fact p.Prime] [CharP R p]
    (H : FiniteGroupScheme R) [Module.Free R (coordinateHopfAlgebra R H)] :
    relativeFrobenius p H ≫ verschiebung p H = mulBy H p := by
  dsimp only [relativeFrobenius, verschiebung]
  rw [Category.assoc, Iso.inv_hom_id_assoc, iterRelativeFrobenius_comp_iterVerschiebung, pow_one]

/-- Over `R` of characteristic `p` with `O(H)` free, `F_H ∘ V_H = [p]_{H^{(p)}}`. -/
@[simp] theorem verschiebung_comp_relativeFrobenius (p : ℕ) [Fact p.Prime] [CharP R p]
    (H : FiniteGroupScheme R) [Module.Free R (coordinateHopfAlgebra R H)] :
    verschiebung p H ≫ relativeFrobenius p H = mulBy (frobeniusTwist p H) p := by
  dsimp only [relativeFrobenius, verschiebung]
  rw [Category.assoc, ← Category.assoc (iterVerschiebung p 1 H),
    iterVerschiebung_comp_iterRelativeFrobenius, pow_one, ← mulBy_naturality, Iso.hom_inv_id_assoc]

/-- Over a local ring of characteristic `p`, `V_H ∘ F_H = [p]_H`. -/
theorem relativeFrobenius_comp_verschiebung_of_isLocalRing [IsLocalRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (H : FiniteGroupScheme R) : relativeFrobenius p H ≫ verschiebung p H = mulBy H p :=
  have := Module.free_of_flat_of_isLocalRing (R := R) (P := coordinateHopfAlgebra R H)
  relativeFrobenius_comp_verschiebung p H
/-- Over a local ring of characteristic `p`, `F_H ∘ V_H = [p]_{H^{(p)}}`. -/
theorem verschiebung_comp_relativeFrobenius_of_isLocalRing [IsLocalRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (H : FiniteGroupScheme R) :
    verschiebung p H ≫ relativeFrobenius p H = mulBy (frobeniusTwist p H) p :=
  have := Module.free_of_flat_of_isLocalRing (R := R) (P := coordinateHopfAlgebra R H)
  verschiebung_comp_relativeFrobenius p H
/-- Over a local ring of characteristic `p`, `V_H^n ∘ F_H^n = [p^n]_H`. -/
theorem iterRelativeFrobenius_comp_iterVerschiebung_of_isLocalRing [IsLocalRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (n : ℕ) (H : FiniteGroupScheme R) :
    iterRelativeFrobenius p n H ≫ iterVerschiebung p n H = mulBy H (p ^ n) :=
  have := Module.free_of_flat_of_isLocalRing (R := R) (P := coordinateHopfAlgebra R H)
  iterRelativeFrobenius_comp_iterVerschiebung p n H
/-- Over a local ring of characteristic `p`, `F_H^n ∘ V_H^n = [p^n]_{H^{(p^n)}}`. -/
theorem iterVerschiebung_comp_iterRelativeFrobenius_of_isLocalRing [IsLocalRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (n : ℕ) (H : FiniteGroupScheme R) :
    iterVerschiebung p n H ≫ iterRelativeFrobenius p n H =
      mulBy (frobeniusTwistIter p n H) (p ^ n) :=
  have := Module.free_of_flat_of_isLocalRing (R := R) (P := coordinateHopfAlgebra R H)
  iterVerschiebung_comp_iterRelativeFrobenius p n H

/-- Over a field of characteristic `p`, `V_H ∘ F_H = [p]_H`. -/
theorem relativeFrobenius_comp_verschiebung_of_field {k : Type u} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (H : FiniteGroupScheme k) : relativeFrobenius p H ≫ verschiebung p H = mulBy H p :=
  relativeFrobenius_comp_verschiebung_of_isLocalRing p H
/-- Over a field of characteristic `p`, `F_H ∘ V_H = [p]_{H^{(p)}}`. -/
theorem verschiebung_comp_relativeFrobenius_of_field {k : Type u} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (H : FiniteGroupScheme k) :
    verschiebung p H ≫ relativeFrobenius p H = mulBy (frobeniusTwist p H) p :=
  verschiebung_comp_relativeFrobenius_of_isLocalRing p H
/-- Over a field of characteristic `p`, `V_H^n ∘ F_H^n = [p^n]_H`. -/
theorem iterRelativeFrobenius_comp_iterVerschiebung_of_field {k : Type u} [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (n : ℕ) (H : FiniteGroupScheme k) :
    iterRelativeFrobenius p n H ≫ iterVerschiebung p n H = mulBy H (p ^ n) :=
  iterRelativeFrobenius_comp_iterVerschiebung_of_isLocalRing p n H
/-- Over a field of characteristic `p`, `F_H^n ∘ V_H^n = [p^n]_{H^{(p^n)}}`. -/
theorem iterVerschiebung_comp_iterRelativeFrobenius_of_field {k : Type u} [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (n : ℕ) (H : FiniteGroupScheme k) :
    iterVerschiebung p n H ≫ iterRelativeFrobenius p n H =
      mulBy (frobeniusTwistIter p n H) (p ^ n) :=
  iterVerschiebung_comp_iterRelativeFrobenius_of_isLocalRing p n H

/-- If `H^D` is étale over `Spec R`, then `V_H^n : H^{(p^n)} ⟶ H` is an isomorphism. -/
theorem isIso_iterVerschiebung_of_cartierDual_etale (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ)
    (H : FiniteGroupScheme R) [Etale (cartierDualObj H).obj.obj.X.hom] :
    IsIso (iterVerschiebung p n H) := by
  have := isIso_iterRelativeFrobenius_of_etale p n (cartierDualObj H)
  have : IsIso (cartierDualMap (iterRelativeFrobenius p n (cartierDualObj H) ≫
      (frobeniusTwistIterCartierDualIso p n H).inv)) := by
    change IsIso ((cartierDualFunctor R).map _); infer_instance
  dsimp only [iterVerschiebung]; infer_instance
/-- If `H^D` is étale over `Spec R`, then `V_H : H^{(p)} ⟶ H` is an isomorphism. -/
theorem isIso_verschiebung_of_cartierDual_etale (p : ℕ) [Fact p.Prime] [CharP R p]
    (H : FiniteGroupScheme R) [Etale (cartierDualObj H).obj.obj.X.hom] :
    IsIso (verschiebung p H) := by
  have := isIso_iterVerschiebung_of_cartierDual_etale p 1 H
  dsimp only [verschiebung]; infer_instance

private lemma etale_cartierDual_multiplicativeBT_level (p : ℕ) [Fact p.Prime] (d n : ℕ) :
    Etale (cartierDualObj ((multiplicativeBT R p d).level n)).obj.obj.X.hom := by
  let f := ((forgetToGrp R).map (multiplicativeLevelCartierDualIso R p d n).hom).hom.hom
  have : IsIso f.left := (inferInstance : IsIso ((Over.forget _).map ((Grp.forget _).map
    ((forgetToGrp R).map (multiplicativeLevelCartierDualIso R p d n).hom))))
  have := etale_constantEtaleBT_level R p d n
  have hcomp : Etale (f.left ≫ ((constantEtaleBT R p d).level n).obj.obj.X.hom) := inferInstance
  rwa [show f.left ≫ ((constantEtaleBT R p d).level n).obj.obj.X.hom =
      (cartierDualObj ((multiplicativeBT R p d).level n)).obj.obj.X.hom from Over.w f] at hcomp
/-- Verschiebung on every finite level of `μ_{p^∞}^d` is an isomorphism. -/
theorem isIso_verschiebung_multiplicativeBT_level (p : ℕ) [Fact p.Prime] [CharP R p] (d n : ℕ) :
    IsIso (verschiebung p ((multiplicativeBT R p d).level n)) :=
  have := etale_cartierDual_multiplicativeBT_level (R := R) p d n
  isIso_verschiebung_of_cartierDual_etale p ((multiplicativeBT R p d).level n)
/-- Iterated Verschiebung on every finite level of `μ_{p^∞}^d` is an isomorphism. -/
theorem isIso_iterVerschiebung_multiplicativeBT_level (p : ℕ) [Fact p.Prime] [CharP R p]
    (d k n : ℕ) : IsIso (iterVerschiebung p k ((multiplicativeBT R p d).level n)) :=
  have := etale_cartierDual_multiplicativeBT_level (R := R) p d n
  isIso_iterVerschiebung_of_cartierDual_etale p k ((multiplicativeBT R p d).level n)

/-- If `[p^n]_H = 0`, `H^D` is étale, and `O(H)` is free, then `F_H^n = 0`. -/
theorem iterRelativeFrobenius_eq_zero_of_cartierDual_etale (p : ℕ) [Fact p.Prime] [CharP R p]
    (n : ℕ) (H : FiniteGroupScheme R) [Module.Free R (coordinateHopfAlgebra R H)]
    [Etale (cartierDualObj H).obj.obj.X.hom] (hkill : mulBy H (p ^ n) = zeroHom H H) :
    iterRelativeFrobenius p n H = zeroHom H (frobeniusTwistIter p n H) := by
  have := isIso_iterVerschiebung_of_cartierDual_etale p n H
  apply (cancel_mono (iterVerschiebung p n H)).mp
  rw [iterRelativeFrobenius_comp_iterVerschiebung, hkill, zeroHom_comp]
/-- Over a local ring of char `p`, if `[p^n]_H = 0` and `H^D` is étale, then `F_H^n = 0`. -/
theorem iterRelativeFrobenius_eq_zero_of_cartierDual_etale_of_isLocalRing [IsLocalRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ) (H : FiniteGroupScheme R)
    [Etale (cartierDualObj H).obj.obj.X.hom] (hkill : mulBy H (p ^ n) = zeroHom H H) :
    iterRelativeFrobenius p n H = zeroHom H (frobeniusTwistIter p n H) :=
  have := Module.free_of_flat_of_isLocalRing (R := R) (P := coordinateHopfAlgebra R H)
  iterRelativeFrobenius_eq_zero_of_cartierDual_etale p n H hkill

/-- Coordinate Hopf algebra formula for `iterRelativeFrobenius p n H`: `r ⊗ a ↦ r · a^{p^n}`. -/
theorem exists_coordHopfBaseChange_iterRelativeFrobenius (p : ℕ) [Fact p.Prime] [CharP R p]
    (n : ℕ) (H : FiniteGroupScheme R) :
    let _ : Algebra R R := (iterateFrobenius R p n).toAlgebra
    ∃ e : FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange R (coordinateHopfAlgebra R H) ≅
        coordinateHopfAlgebra R (frobeniusTwistIter p n H),
      let frobA := e.hom ≫
        ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          R).rightOp.inverse.map (iterRelativeFrobenius p n H).op)
      (∀ r : R, frobA (Algebra.TensorProduct.includeLeftRingHom r) =
        algebraMap R (coordinateHopfAlgebra R H) r) ∧
      (∀ a : coordinateHopfAlgebra R H,
        frobA (Algebra.TensorProduct.includeRight (R := R) (A := R) a) = a ^ (p ^ n)) := by
  intro _; let E := hopfEquiv R; let A := coordinateHopfAlgebra R H
  let G := E.functor.obj (op A); let eH : G ≅ H := E.counitIso.app H
  let hA := hopfSpecBaseChangeIso' (iterateFrobenius R p n) A
  let frobA : FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange R A ⟶ A :=
    (E.fullyFaithfulFunctor.preimage (iterRelativeFrobenius p n G ≫ hA.hom)).unop
  let isoG := hA.symm ≪≫ (baseChangeFiniteGroupScheme (iterateFrobenius R p n)).mapIso eH
  let e := E.rightOp.unitIso.app (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange R A) ≪≫
    (E.rightOp.inverse.mapIso isoG.op).symm
  refine ⟨e, ?_⟩
  have heq : e.hom ≫ E.rightOp.inverse.map (iterRelativeFrobenius p n H).op = frobA := by
    have hF : E.functor.map frobA.op = iterRelativeFrobenius p n G ≫ hA.hom :=
      E.fullyFaithfulFunctor.map_preimage _
    have hrel : iterRelativeFrobenius p n H = eH.inv ≫ E.functor.map frobA.op ≫ isoG.hom := by
      dsimp only [isoG, Iso.trans_hom, Iso.symm_hom]; rw [hF, Category.assoc, Iso.hom_inv_id_assoc]
      change iterRelativeFrobenius p n H =
        eH.inv ≫ iterRelativeFrobenius p n G ≫ frobeniusTwistIterMap p n eH.hom
      rw [← iterRelativeFrobenius_naturality p n eH.hom, Iso.inv_hom_id_assoc]
    rw [hrel, op_comp, op_comp, E.rightOp.inverse.map_comp, E.rightOp.inverse.map_comp]
    dsimp only [e, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv]
    rw [Iso.op_inv, Category.assoc, ← Category.assoc (E.rightOp.inverse.map isoG.inv.op),
      ← Category.assoc (E.rightOp.inverse.map isoG.inv.op), ← E.rightOp.inverse.map_comp,
      ← op_comp, Iso.hom_inv_id, op_id, E.rightOp.inverse.map_id, Category.id_comp]
    have hun := (E.rightOp.unitIso.hom.naturality frobA).symm
    change (E.rightOp.unitIso.app _).hom ≫ E.rightOp.inverse.map (E.functor.map frobA.op).op =
      frobA ≫ (E.rightOp.unitIso.app A).hom at hun
    rw [← Category.assoc, hun, Category.assoc,
      show (E.rightOp.unitIso.app A).hom ≫ E.rightOp.inverse.map eH.inv.op = 𝟙 A from by
        simpa [eH, A] using E.rightOp.unit_inverse_comp (op H), Category.comp_id]
  have hspec := iterRelativeFrobenius_hopfSpec_spec p n A
  exact ⟨fun r ↦ by rw [heq]; exact hspec.1 r, fun a ↦ by rw [heq]; exact hspec.2 a⟩

/-- Coordinate Hopf algebra formula for `relativeFrobenius p H`: `r ⊗ a ↦ r · a^p`. -/
theorem exists_coordHopfBaseChange_relativeFrobenius (p : ℕ) [Fact p.Prime] [CharP R p]
    (H : FiniteGroupScheme R) : let _ : Algebra R R := (frobenius R p).toAlgebra
    ∃ e : FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange R (coordinateHopfAlgebra R H) ≅
        coordinateHopfAlgebra R (frobeniusTwist p H), let frobA := e.hom ≫
        ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          R).rightOp.inverse.map (relativeFrobenius p H).op)
      (∀ r : R, frobA (Algebra.TensorProduct.includeLeftRingHom r) =
        algebraMap R (coordinateHopfAlgebra R H) r) ∧
      (∀ a : coordinateHopfAlgebra R H,
        frobA (Algebra.TensorProduct.includeRight (R := R) (A := R) a) = a ^ p) := by
  have htr : ∀ (inst : Algebra R R) (_ : (iterateFrobenius R p 1).toAlgebra = inst)
      (K : FiniteGroupScheme R) (hK : K = frobeniusTwistIter p 1 H), let _ := inst
      ∃ e : FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange R (coordinateHopfAlgebra R H) ≅
          coordinateHopfAlgebra R K, let f := e.hom ≫ ((hopfEquiv R).rightOp.inverse.map
          (iterRelativeFrobenius p 1 H ≫ (eqToIso hK).inv).op)
        (∀ r, f (Algebra.TensorProduct.includeLeftRingHom r) =
          algebraMap R (coordinateHopfAlgebra R H) r) ∧ (∀ a : coordinateHopfAlgebra R H,
          f (Algebra.TensorProduct.includeRight (R := R) (A := R) a) = a ^ p) := by
    rintro _ rfl _ rfl; simpa only [eqToIso_refl, Iso.refl_inv, Category.comp_id, pow_one] using
      exists_coordHopfBaseChange_iterRelativeFrobenius p 1 H
  exact htr _ (congrArg RingHom.toAlgebra (iterateFrobenius_one_eq p)) _
    (frobeniusTwist_eq_iter_one p H)
end FrobeniusVerschiebungComposition
end PaperLib.BarsottiTate
