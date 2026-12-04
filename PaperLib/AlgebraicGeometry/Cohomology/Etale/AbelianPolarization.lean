/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.CubeTheorem
public import PaperLib.AlgebraicGeometry.AbelianVariety.Torsion
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.AbelianCurveCover
public import TauCeti.AlgebraicGeometry.LineBundle.Ample

import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.CurveSeesaw
import PaperLib.AlgebraicGeometry.AbelianVariety.MultiplicationDegree
import PaperLib.AlgebraicGeometry.Variety.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
import TauCeti.AlgebraicGeometry.AbelianVariety.MorphismGroup
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Mumford Polarizations, Kernel Finiteness, and Full Picard Tate-Module Identification

For an abelian variety `A` over a field `K` (and in particular over an algebraically closed
field `Ω`), this module constructs Mumford's polarization homomorphism
`φ_M : A(K) →+ PrimitiveLineBundle A`, proves kernel finiteness and rational Tate-module
injectivity unconditionally, and identifies the `ℓ`-adic Tate module of `Pic(A)` with that of
`PrimitiveLineBundle A` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Translations & polarizations**: defines `translationHom` and `polarizationHom` from the
  universal cube identity (`SatisfiesCubeIdentity`) and proves `isAmple_pullback_of_isAffine`.
* **Unconditional kernel finiteness & rational Tate injectivity**: using generating smooth curve
  covers (`exists_generating_smooth_curve_family`) and curve-product seesaw (`seesaw_curve_prod`),
  proves `finite_ker_polarization` and `pointRationalTate_polarization_injective`.
* **Picard Tate-module identification**: proves `tateModulePrimitiveEquivPic`, showing that every
  `ℓ`-divisible system in `Pic(A)` lies automatically in `PrimitiveLineBundle A` (`T_ℓ(Pic⁰(A)) ≃
  T_ℓ(Pic(A))`), enabling unconditional Kummer transport into étale `H¹`.

## References
* A. Weil, *Variétés abéliennes et courbes algébriques*, Hermann, Paris (1948).
* S. Lang, *Abelian Varieties*, Interscience, New York (1959), Ch. III–IV.
* D. Mumford, *Abelian Varieties*, Oxford Univ. Press (1970), Ch. II §6, Ch. IV §19.
* J. S. Milne, *Abelian Varieties*, *Arithmetic Geometry*, Springer (1986), Ch. V, §15.
-/

public section
noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety PaperLib
open PaperLib.AlgebraicGeometry.AbelianVariety
open scoped BigOperators TensorProduct CategoryTheory.MonObj
open scoped TauCeti.AlgebraicGeometry.AbelianVariety
open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

universe u

section Polarization

variable {K : Type u} [Field K]

private abbrev RatPt (A : AbelianVariety K) := PointGroup A (𝟙_ (Over (Spec (.of K))))

private def constOver {A : AbelianVariety K} (g : RatPt A) : A.toOver ⟶ A.toOver :=
  toUnit A.toOver ≫ PointGroup.toPoint g

private def transOver {A : AbelianVariety K} (g : RatPt A) : A.toOver ⟶ A.toOver :=
  𝟙 A.toOver * constOver g

/-- Translation scheme morphism `T_g : A ⟶ A` by a `K`-rational point `g : A(K)`. -/
def translationHom {A : AbelianVariety K} (g : PointGroup A (𝟙_ (Over (Spec (.of K))))) :
    A.toScheme ⟶ A.toScheme :=
  (transOver g).left

private lemma constOver_mul {A : AbelianVariety K} (g₁ g₂ : RatPt A) :
    constOver g₁ * constOver g₂ = constOver (g₁ + g₂) := by
  dsimp only [constOver]; rw [← MonObj.comp_mul, PointGroup.toPoint_add]

private lemma constOver_zero (A : AbelianVariety K) : constOver (0 : RatPt A) = 1 := by
  dsimp only [constOver]; rw [PointGroup.toPoint_zero]; rfl

private lemma transOver_zero (A : AbelianVariety K) : transOver (0 : RatPt A) = 𝟙 A.toOver := by
  dsimp only [transOver]; rw [constOver_zero, _root_.mul_one]

/-- Translation by the zero point `0 ∈ A(K)` is the identity morphism on `A`. -/
@[simp] theorem translationHom_zero (A : AbelianVariety K) :
    translationHom (0 : PointGroup A (𝟙_ (Over (Spec (.of K))))) = 𝟙 A.toScheme := by
  dsimp only [translationHom]; rw [transOver_zero]; rfl

/-- Compatibility of any abelian-variety homomorphism `f : A ⟶ B` with translations:
`f ∘ T_g = T_{f(g)} ∘ f`. -/
theorem translationHom_comp_hom {A B : AbelianVariety K} (f : A ⟶ B)
    (g : PointGroup A (𝟙_ (Over (Spec (.of K))))) :
    translationHom g ≫ Hom.toSchemeHom f =
      Hom.toSchemeHom f ≫ translationHom (PointGroup.map f _ g) := by
  have h : transOver g ≫ Hom.toOverHom f =
      Hom.toOverHom f ≫ transOver (PointGroup.map f _ g) := by
    have ht : Hom.toOverHom f ≫ toUnit B.toOver = toUnit A.toOver := Subsingleton.elim _ _
    dsimp only [transOver, constOver]
    rw [MonObj.mul_comp, MonObj.comp_mul, Category.id_comp, Category.comp_id,
      PointGroup.toPoint_map, ← ht, Category.assoc, Category.assoc]
  exact congrArg Over.Hom.left h

private lemma pullback_constOver_left {A : AbelianVariety K} (g : RatPt A)
    (M : LineBundleClass A.toScheme) :
    LineBundleClass.pullback (constOver g).left M = 1 := by
  change LineBundleClass.pullback ((toUnit A.toOver).left ≫ (PointGroup.toPoint g).left) M = 1
  rw [← LineBundleClass.pullback_comp]
  have _ : Subsingleton (LineBundleClass (𝟙_ (Over (Spec (.of K)))).left) :=
    LineBundleClass.subsingleton_spec_of_isLocalRing K
  rw [Subsingleton.elim (LineBundleClass.pullback (PointGroup.toPoint g).left M) 1,
    LineBundleClass.pullback_one]

private lemma scheme_commutator_mul_left {A : AbelianVariety K} {M : LineBundleClass A.toScheme}
    (hcube : SatisfiesCubeIdentity A M) {Z : Over (Spec (.of K))} (u v w : Z ⟶ A.toOver) :
    LineBundleClass.pullback ((u * v) * w).left M *
        (LineBundleClass.pullback (u * v).left M)⁻¹ *
        (LineBundleClass.pullback w.left M)⁻¹ =
      (LineBundleClass.pullback (u * w).left M *
          (LineBundleClass.pullback u.left M)⁻¹ *
          (LineBundleClass.pullback w.left M)⁻¹) *
        (LineBundleClass.pullback (v * w).left M *
          (LineBundleClass.pullback v.left M)⁻¹ *
          (LineBundleClass.pullback w.left M)⁻¹) := by
  let p12 : Z ⟶ (A.prod A).toOver :=
    CartesianMonoidalCategory.lift u v ≫ eqToHom (prod_toOver A A).symm
  let ψ : Z ⟶ ((A.prod A).prod A).toOver :=
    CartesianMonoidalCategory.lift p12 w ≫ eqToHom (prod_toOver (A.prod A) A).symm
  have hψ1 : ψ ≫ Hom.toOverHom (cubeProj₁ A) = u := by
    rw [cubeProj₁_def, Hom.toOverHom_comp, AbelianVariety.prod.toOverHom_fst,
      AbelianVariety.prod.toOverHom_fst]
    dsimp only [ψ, p12]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      lift_fst_assoc, lift_fst]
  have hψ2 : ψ ≫ Hom.toOverHom (cubeProj₂ A) = v := by
    rw [cubeProj₂_def, Hom.toOverHom_comp, AbelianVariety.prod.toOverHom_fst,
      AbelianVariety.prod.toOverHom_snd]
    dsimp only [ψ, p12]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      lift_fst_assoc, lift_snd]
  have hψ3 : ψ ≫ Hom.toOverHom (cubeProj₃ A) = w := by
    rw [cubeProj₃_def, AbelianVariety.prod.toOverHom_snd]; dsimp only [ψ]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, lift_snd]
  have hψ12 : ψ ≫ Hom.toOverHom (cubeProj₁ A * cubeProj₂ A) = u * v := by
    rw [Hom.toOverHom_mul, MonObj.comp_mul, hψ1, hψ2]
  have hψ13 : ψ ≫ Hom.toOverHom (cubeProj₁ A * cubeProj₃ A) = u * w := by
    rw [Hom.toOverHom_mul, MonObj.comp_mul, hψ1, hψ3]
  have hψ23 : ψ ≫ Hom.toOverHom (cubeProj₂ A * cubeProj₃ A) = v * w := by
    rw [Hom.toOverHom_mul, MonObj.comp_mul, hψ2, hψ3]
  have hψ123 : ψ ≫ Hom.toOverHom (cubeProj₁ A * cubeProj₂ A * cubeProj₃ A) = (u * v) * w := by
    rw [Hom.toOverHom_mul, MonObj.comp_mul, hψ12, hψ3]
  have h1 : LineBundleClass.pullback ψ.left (cubeDefect A M) = 1 := by
    rw [satisfiesCubeIdentity_iff.mp hcube, LineBundleClass.pullback_one]
  rw [cubeDefect_def] at h1
  simp only [LineBundleClass.pullback_mul, LineBundleClass.pullback_inv,
    LineBundleClass.pullback_comp] at h1
  change LineBundleClass.pullback
        (ψ ≫ Hom.toOverHom (cubeProj₁ A * cubeProj₂ A * cubeProj₃ A)).left M *
      (LineBundleClass.pullback (ψ ≫ Hom.toOverHom (cubeProj₁ A * cubeProj₂ A)).left M)⁻¹ *
      (LineBundleClass.pullback (ψ ≫ Hom.toOverHom (cubeProj₁ A * cubeProj₃ A)).left M)⁻¹ *
      (LineBundleClass.pullback (ψ ≫ Hom.toOverHom (cubeProj₂ A * cubeProj₃ A)).left M)⁻¹ *
      LineBundleClass.pullback (ψ ≫ Hom.toOverHom (cubeProj₁ A)).left M *
      LineBundleClass.pullback (ψ ≫ Hom.toOverHom (cubeProj₂ A)).left M *
      LineBundleClass.pullback (ψ ≫ Hom.toOverHom (cubeProj₃ A)).left M = 1 at h1
  rw [hψ123, hψ12, hψ13, hψ23, hψ1, hψ2, hψ3] at h1
  apply Additive.ofMul.injective
  have h1' := congrArg Additive.ofMul h1
  simp only [ofMul_mul, ofMul_inv, ofMul_one] at h1' ⊢
  calc Additive.ofMul (LineBundleClass.pullback ((u * v) * w).left M) +
          -Additive.ofMul (LineBundleClass.pullback (u * v).left M) +
          -Additive.ofMul (LineBundleClass.pullback w.left M)
      = (Additive.ofMul (LineBundleClass.pullback ((u * v) * w).left M) +
          -Additive.ofMul (LineBundleClass.pullback (u * v).left M) +
          -Additive.ofMul (LineBundleClass.pullback (u * w).left M) +
          -Additive.ofMul (LineBundleClass.pullback (v * w).left M) +
          Additive.ofMul (LineBundleClass.pullback u.left M) +
          Additive.ofMul (LineBundleClass.pullback v.left M) +
          Additive.ofMul (LineBundleClass.pullback w.left M)) +
        (Additive.ofMul (LineBundleClass.pullback (u * w).left M) +
          -Additive.ofMul (LineBundleClass.pullback u.left M) +
          -Additive.ofMul (LineBundleClass.pullback w.left M) +
          (Additive.ofMul (LineBundleClass.pullback (v * w).left M) +
          -Additive.ofMul (LineBundleClass.pullback v.left M) +
          -Additive.ofMul (LineBundleClass.pullback w.left M))) := by abel
    _ = _ := by rw [h1', zero_add]

/-- Pulling back an ample line-bundle class along an affine morphism into a quasi-compact scheme
yields an ample line-bundle class. -/
theorem isAmple_pullback_of_isAffine {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]
    [CompactSpace X] {a : LineBundleClass Y} (ha : a.IsAmple) :
    (LineBundleClass.pullback f a).IsAmple :=
  ⟨inferInstance, fun x ↦ by
    obtain ⟨n, hn, L, hL, s, hfx, hs_aff⟩ := ha.exists_isAffineOpen_nonvanishingLocus (f x)
    refine ⟨n, hn, (InvertibleSheaf.pullback f).obj L, ?_,
      InvertibleSheaf.pullbackGlobalSection f L s, ?_, ?_⟩
    · rw [← LineBundleClass.pullback_mk, hL, ← LineBundleClass.pullbackHom_apply, map_pow,
        LineBundleClass.pullbackHom_apply]
    · rw [InvertibleSheaf.nonvanishingLocus_pullbackGlobalSection]; exact hfx
    · rw [InvertibleSheaf.nonvanishingLocus_pullbackGlobalSection]; exact hs_aff.preimage f⟩

/-- If `M` satisfies the cube identity, then `T_g^* M * M⁻¹` is a primitive line-bundle class for
every `g : A(K)`. -/
theorem isPrimitiveLineBundle_pullback_translationHom_mul_inv {A : AbelianVariety K}
    {M : LineBundleClass A.toScheme} (hcube : SatisfiesCubeIdentity A M)
    (g : PointGroup A (𝟙_ (Over (Spec (.of K))))) :
    IsPrimitiveLineBundle A (LineBundleClass.pullback (translationHom g) M * M⁻¹) := by
  rw [isPrimitiveLineBundle_iff]
  let p₁ : (A.prod A).toOver ⟶ A.toOver := Hom.toOverHom (AbelianVariety.prod.fst A A)
  let p₂ : (A.prod A).toOver ⟶ A.toOver := Hom.toOverHom (AbelianVariety.prod.snd A A)
  let cg : (A.prod A).toOver ⟶ A.toOver := toUnit (A.prod A).toOver ≫ PointGroup.toPoint g
  have hcg_triv : LineBundleClass.pullback cg.left M = 1 := by
    change LineBundleClass.pullback ((toUnit (A.prod A).toOver).left ≫
      (PointGroup.toPoint g).left) M = 1
    rw [← LineBundleClass.pullback_comp]
    have _ : Subsingleton (LineBundleClass (𝟙_ (Over (Spec (.of K)))).left) :=
      LineBundleClass.subsingleton_spec_of_isLocalRing K
    rw [Subsingleton.elim (LineBundleClass.pullback (PointGroup.toPoint g).left M) 1,
      LineBundleClass.pullback_one]
  have hcomp_tr (q : (A.prod A).toOver ⟶ A.toOver) : q ≫ transOver g = q * cg := by
    dsimp only [transOver, constOver, cg]
    rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc,
      CartesianMonoidalCategory.toUnit_unique (q ≫ toUnit A.toOver) (toUnit (A.prod A).toOver)]
  have hbi := scheme_commutator_mul_left hcube p₁ p₂ cg
  rw [hcg_triv, inv_one, mul_one, mul_one, mul_one] at hbi
  have hm_eq : (p₁ * p₂).left = Hom.toSchemeHom A.mulHom :=
    congrArg Over.Hom.left (by rw [mulHom_def, Hom.toOverHom_mul])
  have h1 : ((p₁ * p₂) * cg).left = Hom.toSchemeHom A.mulHom ≫ translationHom g := by
    rw [← hcomp_tr (p₁ * p₂)]; exact congrArg (· ≫ translationHom g) hm_eq
  have h2 : (p₁ * cg).left =
      Hom.toSchemeHom (AbelianVariety.prod.fst A A) ≫ translationHom g := by
    rw [← hcomp_tr p₁]; rfl
  have h3 : (p₂ * cg).left =
      Hom.toSchemeHom (AbelianVariety.prod.snd A A) ≫ translationHom g := by
    rw [← hcomp_tr p₂]; rfl
  rw [h1, h2, h3, hm_eq] at hbi
  simp only [LineBundleClass.pullback_mul, LineBundleClass.pullback_inv]
  simpa only [LineBundleClass.pullback_comp] using hbi

/-- **Mumford Polarization Homomorphism `φ_M : A(K) →+ PrimitiveLineBundle A`**:
`g ↦ T_g^* M * M⁻¹` (Theorem of the Square from `SatisfiesCubeIdentity`). -/
def polarizationHom (A : AbelianVariety K) (M : LineBundleClass A.toScheme)
    (hcube : SatisfiesCubeIdentity A M) :
    PointGroup A (𝟙_ (Over (Spec (.of K)))) →+ PrimitiveLineBundle A where
  toFun g := Additive.ofMul ⟨LineBundleClass.pullback (translationHom g) M * M⁻¹,
    isPrimitiveLineBundle_pullback_translationHom_mul_inv hcube g⟩
  map_zero' := by
    change Additive.ofMul _ = Additive.ofMul 1; congr 1; apply Subtype.ext
    change LineBundleClass.pullback (translationHom (0 : RatPt A)) M * M⁻¹ = 1
    rw [translationHom_zero, LineBundleClass.pullback_id, mul_inv_cancel]
  map_add' a b := by
    change Additive.ofMul _ = Additive.ofMul _; congr 1; apply Subtype.ext
    change LineBundleClass.pullback (translationHom (a + b)) M * M⁻¹ =
      (LineBundleClass.pullback (translationHom a) M * M⁻¹) *
        (LineBundleClass.pullback (translationHom b) M * M⁻¹)
    have hbi := scheme_commutator_mul_left hcube (constOver a) (constOver b) (𝟙 A.toOver)
    rw [constOver_mul a b, mul_comm (constOver (a + b)) (𝟙 A.toOver),
      mul_comm (constOver a) (𝟙 A.toOver), mul_comm (constOver b) (𝟙 A.toOver)] at hbi
    change LineBundleClass.pullback (transOver (a + b)).left M *
        (LineBundleClass.pullback (constOver (a + b)).left M)⁻¹ *
        (LineBundleClass.pullback (𝟙 A.toScheme) M)⁻¹ =
      (LineBundleClass.pullback (transOver a).left M *
        (LineBundleClass.pullback (constOver a).left M)⁻¹ *
        (LineBundleClass.pullback (𝟙 A.toScheme) M)⁻¹) *
      (LineBundleClass.pullback (transOver b).left M *
        (LineBundleClass.pullback (constOver b).left M)⁻¹ *
        (LineBundleClass.pullback (𝟙 A.toScheme) M)⁻¹) at hbi
    rw [pullback_constOver_left, pullback_constOver_left, pullback_constOver_left, inv_one,
      mul_one, mul_one, mul_one, LineBundleClass.pullback_id] at hbi
    exact hbi

/-- Explicit underlying line-bundle class of `polarizationHom A M hcube g`. -/
@[simp] theorem coe_polarizationHom_apply (A : AbelianVariety K) (M : LineBundleClass A.toScheme)
    (hcube : SatisfiesCubeIdentity A M) (g : PointGroup A (𝟙_ (Over (Spec (.of K))))) :
    (Additive.toMul (polarizationHom A M hcube g)).1 =
      LineBundleClass.pullback (translationHom g) M * M⁻¹ := by rfl

private lemma exists_minimal_closed_of_union_prop {X : Type*} [TopologicalSpace X]
    [NoetherianSpace X] (P : Closeds X → Prop) (hTop : P ⊤) (hNe : ∀ Z, P Z → (Z : Set X).Nonempty)
    (hSplit : ∀ Z, P Z → ∀ (F₁ F₂ : Set X) (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂),
      (Z : Set X) ⊆ F₁ ∪ F₂ →
      P ⟨(Z : Set X) ∩ F₁, Z.isClosed.inter hF₁⟩ ∨ P ⟨(Z : Set X) ∩ F₂, Z.isClosed.inter hF₂⟩) :
    ∃ Z : Closeds X, IsIrreducible (Z : Set X) ∧ P Z ∧ ∀ Z' : Closeds X, Z' < Z → ¬ P Z' := by
  obtain ⟨Z, hZP, hZmin⟩ := (wellFounded_lt (α := Closeds X)).has_min {C | P C} ⟨⊤, hTop⟩
  refine ⟨Z, ⟨hNe Z hZP, isPreirreducible_iff_isClosed_union_isClosed.mpr fun F₁ F₂ hF₁ hF₂ hsub ↦
    let Z₁ : Closeds X := ⟨(Z : Set X) ∩ F₁, Z.isClosed.inter hF₁⟩
    let Z₂ : Closeds X := ⟨(Z : Set X) ∩ F₂, Z.isClosed.inter hF₂⟩
    (hSplit Z hZP F₁ F₂ hF₁ hF₂ hsub).imp
      (fun h1 x hx ↦ ((congrArg (fun C : Closeds X ↦ (C : Set X))
        (eq_of_le_of_not_lt (Set.inter_subset_left : Z₁ ≤ Z) (hZmin Z₁ h1))).symm.subset hx).2)
      (fun h2 x hx ↦ ((congrArg (fun C : Closeds X ↦ (C : Set X))
        (eq_of_le_of_not_lt (Set.inter_subset_left : Z₂ ≤ Z) (hZmin Z₂ h2))).symm.subset hx).2)⟩,
    hZP, fun Z' hlt hP' ↦ hZmin Z' hP' hlt⟩

private lemma exists_section_of_isAlgClosed {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (X : Scheme.{u}) [X.Over (Spec (.of Ω))] [IsProper (X ↘ Spec (.of Ω))] [Nonempty X] :
    ∃ σ : Spec (.of Ω) ⟶ X, σ ≫ (X ↘ Spec (.of Ω)) = 𝟙 (Spec (.of Ω)) := by
  obtain ⟨σ, hσ, -⟩ := isClosed_univ.isLocallyClosed.exists_rationalPoint_mem (X ↘ Spec (.of Ω))
    Set.univ_nonempty
  exact ⟨σ, hσ⟩

private lemma subsingleton_of_ample_sq_pullback_triv {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {W Z : Scheme.{u}} [Scheme.Over Z (Spec (.of Ω))]
    [IsIntegral Z] [IsProper (Z ↘ Spec (.of Ω))] [AlgebraicGeometry.IsNoetherian W]
    (pZ : W ⟶ Z) [IsProper pZ] (hpZ_surj : Function.Surjective pZ)
    (MZ : LineBundleClass Z) (hMZ_ample : MZ.IsAmple)
    (hpZ_pull : LineBundleClass.pullback pZ (MZ ^ 2) = 1) : Subsingleton Z := by
  have _ : NoetherianSpace W := inferInstance
  obtain ⟨W₁cl, hW₁_irred, hW₁_im, -⟩ := exists_minimal_closed_of_union_prop
    (fun C : Closeds W ↦ pZ '' (C : Set W) = Set.univ)
    (by simpa using Set.image_univ.trans hpZ_surj.range_eq)
    (fun C hC ↦ let ⟨z⟩ := (inferInstance : Nonempty Z)
                let ⟨w, hw, _⟩ := hC.symm ▸ Set.mem_univ z; ⟨w, hw⟩)
    (fun C hC F₁ F₂ hF₁ hF₂ hsub ↦ by
      have hunion : (Set.univ : Set Z) = pZ '' ((C : Set W) ∩ F₁) ∪ pZ '' ((C : Set W) ∩ F₂) := by
        rw [← Set.image_union, ← Set.inter_union_distrib_left, Set.inter_eq_left.mpr hsub, hC]
      exact ((isPreirreducible_iff_isClosed_union_isClosed.mp
        (PreirreducibleSpace.isPreirreducible_univ (X := Z))) _ _ (pZ.isClosedMap _
          (C.isClosed.inter hF₁)) (pZ.isClosedMap _ (C.isClosed.inter hF₂)) hunion.le).imp
        Set.univ_subset_iff.mp Set.univ_subset_iff.mp)
  let IW₁ := Scheme.IdealSheafData.vanishingIdeal W₁cl; let W₁ := IW₁.subscheme
  let jW := IW₁.subschemeι; let π : W₁ ⟶ Z := jW ≫ pZ
  let _ : W₁.Over (Spec (.of Ω)) := ⟨π ≫ (Z ↘ Spec (.of Ω))⟩
  have _ : IsIntegral W₁ := Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal hW₁_irred
  have _ : IsProper (W₁ ↘ Spec (.of Ω)) := by
    change IsProper ((jW ≫ pZ) ≫ (Z ↘ Spec (.of Ω))); infer_instance
  have hπ_surj : Function.Surjective π := fun z ↦ by
    obtain ⟨w, hw, rfl⟩ := hW₁_im.symm ▸ Set.mem_univ z
    obtain ⟨w₁, rfl⟩ : w ∈ Set.range jW := by
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
      exact hw
    exact ⟨w₁, rfl⟩
  have hπ_pull : LineBundleClass.pullback π (MZ ^ 2) = 1 := by
    dsimp only [π]; rw [← LineBundleClass.pullback_comp, hpZ_pull, LineBundleClass.pullback_one]
  obtain ⟨z₀⟩ : Nonempty Z := inferInstance
  obtain ⟨n, _, L, hL_mk, s, hz₀, hs_aff⟩ := hMZ_ample.exists_isAffineOpen_nonvanishingLocus z₀
  let L₂ : InvertibleSheaf Z := InvertibleSheaf.tensorProduct L L
  let s₂ : Γ(L₂.obj, ⊤) := InvertibleSheaf.tmulSection L L ⊤ s s
  have hs₂_loc : L₂.obj.nonvanishingLocus s₂ = L.obj.nonvanishingLocus s := by
    rw [InvertibleSheaf.nonvanishingLocus_tmulSection, inf_idem]
  let Lπ : InvertibleSheaf W₁ := (InvertibleSheaf.pullback π).obj L₂
  let sπ : Γ(Lπ.obj, ⊤) := InvertibleSheaf.pullbackGlobalSection π L₂ s₂
  have hsπ_loc : Lπ.obj.nonvanishingLocus sπ = π ⁻¹ᵁ (L.obj.nonvanishingLocus s) := by
    rw [InvertibleSheaf.nonvanishingLocus_pullbackGlobalSection, hs₂_loc]
  have hLπ_triv : LineBundleClass.mk Lπ = 1 := by
    rw [← LineBundleClass.pullback_mk, LineBundleClass.mk_tensorProduct, hL_mk, ← pow_add,
      ← two_mul, pow_mul, ← LineBundleClass.pullbackHom_apply, map_pow,
      LineBundleClass.pullbackHom_apply, hπ_pull, one_pow]
  let O : InvertibleSheaf W₁ := ⟨SheafOfModules.unit W₁.ringCatSheaf, inferInstance⟩
  obtain ⟨eO⟩ := LineBundleClass.mk_eq_mk_iff.mp
    (hLπ_triv.trans (LineBundleClass.mk_eq_one_iff.mpr ⟨Iso.refl _⟩ :
      LineBundleClass.mk O = 1).symm)
  obtain ⟨r, hr⟩ : Lπ.obj.nonvanishingLocus sπ ∈ Set.range (W₁.basicOpen (U := ⊤)) := by
    have hrange : Set.range (Lπ.obj.nonvanishingLocus (U := ⊤)) =
        Set.range (W₁.basicOpen (U := ⊤)) := by
      rw [Scheme.Modules.range_nonvanishingLocus_eq_of_iso eO ⊤]
      exact congrArg Set.range (funext Scheme.Modules.nonvanishingLocus_unit)
    exact hrange ▸ ⟨sπ, rfl⟩
  obtain ⟨σW₁, hσW₁⟩ := exists_section_of_isAlgClosed (Ω := Ω) W₁
  let eW₁ : Ω ≃+* Γ(W₁, ⊤) := (Scheme.ΓSpecIso (.of Ω)).symm.commRingCatIsoToRingEquiv.trans
    (RingEquiv.ofBijective _ (TauCeti.AlgebraicGeometry.appTop_bijective_of_section hσW₁))
  have hr_ne : r ≠ 0 := fun hr0 ↦ by
    obtain ⟨w₀, hw₀⟩ := hπ_surj z₀
    have hw₀_mem : w₀ ∈ W₁.basicOpen r := by
      rw [hr, hsπ_loc]; change π w₀ ∈ (L.obj.nonvanishingLocus s : Set Z); rwa [hw₀]
    rw [hr0, Scheme.basicOpen_zero] at hw₀_mem; exact hw₀_mem
  have hr_unit : IsUnit r := by
    have h1 : eW₁.symm r ≠ 0 := fun h0 ↦ hr_ne (eW₁.symm.injective (h0.trans (map_zero _).symm))
    simpa [eW₁.apply_symm_apply] using (IsUnit.mk0 (eW₁.symm r) h1).map eW₁.toRingHom
  have htop_Z : L.obj.nonvanishingLocus s = ⊤ := by
    ext z; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩; obtain ⟨w, rfl⟩ := hπ_surj z
    change w ∈ π ⁻¹ᵁ (L.obj.nonvanishingLocus s); rw [← hsπ_loc, ← hr, Scheme.mem_basicOpen_top]
    exact hr_unit.map (W₁.presheaf.germ ⊤ w trivial).hom
  have _ : IsAffine Z :=
    have _ : IsAffine (⊤ : Z.Opens).toScheme := htop_Z ▸ hs_aff
    IsAffine.of_isIso (Scheme.topIso Z).inv
  obtain ⟨σZ, hσZ⟩ := exists_section_of_isAlgClosed (Ω := Ω) Z
  let eZ : Ω ≃+* Γ(Z, ⊤) := (Scheme.ΓSpecIso (.of Ω)).symm.commRingCatIsoToRingEquiv.trans
    (RingEquiv.ofBijective _ (TauCeti.AlgebraicGeometry.appTop_bijective_of_section hσZ))
  let isoZ : Z ≅ Spec (.of Ω) := Z.isoSpec ≪≫ Scheme.Spec.mapIso eZ.toCommRingCatIso.op
  exact isoZ.schemeIsoToHomeo.injective.subsingleton

private lemma curve_prod_commutator_eq_one {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (A : AbelianVariety Ω) (M : LineBundleClass A.toScheme)
    (hcube : SatisfiesCubeIdentity A M)
    {C Z : Scheme.{u}} [Scheme.Over C (Spec (.of Ω))] [Scheme.Over Z (Spec (.of Ω))]
    [IsProper (C ↘ Spec (.of Ω))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω))]
    [GeometricallyIntegral (C ↘ Spec (.of Ω))]
    [IsLocallyNoetherian Z] [IsReduced Z] [IsProper (Z ↘ Spec (.of Ω))]
    (f : C ⟶ A.toScheme) (hf : f.IsOver (Spec (.of Ω)))
    (c₀ : Spec (.of Ω) ⟶ C) (hc₀_sec : c₀ ≫ (C ↘ Spec (.of Ω)) = 𝟙 (Spec (.of Ω)))
    (hc₀_zero : c₀ ≫ f = A.zeroSection)
    (iZ : Z ⟶ A.toScheme) [IsClosedImmersion iZ] (hiZ : iZ.IsOver (Spec (.of Ω)))
    (DZ : Set Z) (hDZ_dense : Dense DZ)
    (hDZ_ker : ∀ z ∈ DZ, ∃ a : (polarizationHom A M hcube).ker,
      iZ z = (PointGroup.toPoint a.1).left (IsLocalRing.closedPoint Ω)) :
    let CZ := pullback (C ↘ Spec (.of Ω)) (Z ↘ Spec (.of Ω))
    let _ : CZ.Over (Spec (.of Ω)) := ⟨pullback.snd _ _ ≫ (Z ↘ Spec (.of Ω))⟩
    let u : Over.mk (CZ ↘ Spec (.of Ω)) ⟶ A.toOver := Over.homMk (pullback.fst _ _ ≫ f) (by
      have hf' : f ≫ A.toOver.hom = C ↘ Spec (.of Ω) := hf.comp_over
      rw [Category.assoc, hf', pullback.condition]; rfl)
    let v : Over.mk (CZ ↘ Spec (.of Ω)) ⟶ A.toOver := Over.homMk (pullback.snd _ _ ≫ iZ) (by
      have hiZ' : iZ ≫ A.toOver.hom = Z ↘ Spec (.of Ω) := hiZ.comp_over
      rw [Category.assoc, hiZ']; rfl)
    LineBundleClass.pullback (u * v).left M * (LineBundleClass.pullback u.left M)⁻¹ *
      (LineBundleClass.pullback v.left M)⁻¹ = 1 := by
  intro CZ _ u v
  have _ : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton (C ↘ Spec (.of Ω))
  have _ : Smooth (C ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of Ω))
  have _ : C.IsCurveOver Ω := Scheme.IsCurveOver.of_smooth Ω C
  have _ : IsRegular C := IsRegular.of_smooth (C ↘ Spec (.of Ω))
  have _ : ∀ x : C, IsRegularLocalRing (C.presheaf.stalk x) := fun _ ↦ inferInstance
  have _ : IsProper (A.toScheme ↘ Spec (.of Ω)) := A.isProper
  have _ : LocallyOfFiniteType (A.toScheme ↘ Spec (.of Ω)) := inferInstance
  refine seesaw_curve_prod hc₀_sec _ hDZ_dense (fun z hz ↦ ?_) ?_
  · obtain ⟨⟨a, ha_ker⟩, hza⟩ := hDZ_ker z hz
    have htriv_a : LineBundleClass.pullback (translationHom a) M * M⁻¹ = 1 :=
      congrArg (Subtype.val ∘ Additive.toMul) (show polarizationHom A M hcube a = 0 from ha_ker)
    have ha_over : (PointGroup.toPoint a).left ≫ (A.toScheme ↘ Spec (.of Ω)) = 𝟙 (Spec (.of Ω)) :=
      Over.w (PointGroup.toPoint a)
    have hcl_z : IsClosed ({z} : Set Z) := by
      have hcl_pt := (AlgebraicGeometry.pointEquivClosedPoint (A.toScheme ↘ Spec (.of Ω))
        ⟨(PointGroup.toPoint a).left, ha_over⟩).2
      have hpre : ({z} : Set Z) =
          iZ ⁻¹' {(PointGroup.toPoint a).left (IsLocalRing.closedPoint Ω)} := by
        ext z'; exact ⟨fun h ↦ h ▸ hza, fun h ↦ iZ.isClosedEmbedding.injective (h.trans hza.symm)⟩
      rw [hpre]; exact hcl_pt.preimage iZ.continuous
    let eRes := AlgebraicGeometry.residueFieldIsoBase (Z ↘ Spec (.of Ω)) z hcl_z
    let zpt := AlgebraicGeometry.pointOfClosedPoint (Z ↘ Spec (.of Ω)) z hcl_z
    have hzpt_over : zpt ≫ (Z ↘ Spec (.of Ω)) = 𝟙 (Spec (.of Ω)) :=
      AlgebraicGeometry.pointOfClosedPoint_comp (Z ↘ Spec (.of Ω)) z hcl_z
    have hzpt_iZ : zpt ≫ iZ = (PointGroup.toPoint a).left := by
      have h1 : (zpt ≫ iZ) ≫ (A.toScheme ↘ Spec (.of Ω)) = 𝟙 (Spec (.of Ω)) := by
        rw [Category.assoc, hiZ.comp_over, hzpt_over]
      exact congrArg Subtype.val ((AlgebraicGeometry.pointEquivClosedPoint
        (A.toScheme ↘ Spec (.of Ω))).injective (Subtype.ext (by
          change iZ (zpt _) = _
          exact (congrArg iZ
            (AlgebraicGeometry.pointOfClosedPoint_apply (Z ↘ Spec (.of Ω)) z hcl_z _)).trans hza) :
        AlgebraicGeometry.pointEquivClosedPoint _ ⟨zpt ≫ iZ, h1⟩ =
        AlgebraicGeometry.pointEquivClosedPoint _ ⟨(PointGroup.toPoint a).left, ha_over⟩))
    let p2 := pullback.snd (C ↘ Spec (.of Ω)) (Z ↘ Spec (.of Ω))
    let gCZ : C ⟶ CZ := pullback.lift (𝟙 C) ((C ↘ Spec (.of Ω)) ≫ zpt)
      (by rw [Category.id_comp, Category.assoc, hzpt_over, Category.comp_id])
    have hgCZ_fst : gCZ ≫ pullback.fst _ _ = 𝟙 C := pullback.lift_fst _ _ _
    have hgCZ_snd : gCZ ≫ p2 = (C ↘ Spec (.of Ω)) ≫ zpt := pullback.lift_snd _ _ _
    let fib_map : C ⟶ pullback p2 (Z.fromSpecResidueField z) :=
      pullback.lift gCZ ((C ↘ Spec (.of Ω)) ≫ Spec.map eRes.hom)
        (by rw [hgCZ_snd, Category.assoc]; rfl)
    have hfib_fst : fib_map ≫ pullback.fst p2 (Z.fromSpecResidueField z) = gCZ :=
      pullback.lift_fst _ _ _
    have hfib_snd : fib_map ≫ pullback.snd p2 (Z.fromSpecResidueField z) =
        (C ↘ Spec (.of Ω)) ≫ Spec.map eRes.hom := pullback.lift_snd _ _ _
    let inv_map : pullback p2 (Z.fromSpecResidueField z) ⟶ C :=
      pullback.fst p2 (Z.fromSpecResidueField z) ≫
        pullback.fst (C ↘ Spec (.of Ω)) (Z ↘ Spec (.of Ω))
    let eFib : C ≅ pullback p2 (Z.fromSpecResidueField z) := by
      have h2 : (Z.fromSpecResidueField z ≫ (Z ↘ Spec (.of Ω))) ≫ Spec.map eRes.hom =
          𝟙 (Spec (Z.residueField z)) := by
        rw [← AlgebraicGeometry.SpecMap_residueFieldIsoBase_inv (Z ↘ Spec (.of Ω)) z hcl_z,
          ← Spec.map_comp, eRes.hom_inv_id, Spec.map_id]
      have hcond := pullback.condition (f := p2) (g := Z.fromSpecResidueField z)
      have h1 : inv_map ≫ (C ↘ Spec (.of Ω)) =
          pullback.snd p2 (Z.fromSpecResidueField z) ≫ Z.fromSpecResidueField z ≫
            (Z ↘ Spec (.of Ω)) := by
        dsimp only [inv_map]
        rw [Category.assoc, pullback.condition, ← Category.assoc, hcond, Category.assoc]
      exact ⟨fib_map, inv_map, by dsimp only [inv_map]; rw [← Category.assoc, hfib_fst, hgCZ_fst],
        pullback.hom_ext (by
          rw [Category.assoc, hfib_fst, Category.id_comp]
          refine pullback.hom_ext (by rw [Category.assoc, hgCZ_fst, Category.comp_id]) ?_
          change inv_map ≫ gCZ ≫ p2 = pullback.fst p2 (Z.fromSpecResidueField z) ≫ p2
          rw [hgCZ_snd, ← Category.assoc, h1, Category.assoc]
          dsimp only [zpt, AlgebraicGeometry.pointOfClosedPoint]
          rw [← Category.assoc _ (Spec.map eRes.hom), h2, Category.id_comp]; exact hcond.symm)
        (by rw [Category.assoc, hfib_snd, ← Category.assoc, h1, Category.assoc, h2,
            Category.comp_id, Category.id_comp])⟩
    change LineBundleClass.pullback (pullback.fst p2 (Z.fromSpecResidueField z)) _ = 1
    suffices hpull : LineBundleClass.pullback
        (eFib.hom ≫ pullback.fst p2 (Z.fromSpecResidueField z))
        (LineBundleClass.pullback (u * v).left M * (LineBundleClass.pullback u.left M)⁻¹ *
          (LineBundleClass.pullback v.left M)⁻¹) = 1 by
      have hinv := congrArg (LineBundleClass.pullback eFib.inv) hpull
      rwa [LineBundleClass.pullback_comp, ← Category.assoc, eFib.inv_hom_id, Category.id_comp,
        LineBundleClass.pullback_one] at hinv
    have hfib_fst' : eFib.hom ≫ pullback.fst p2 (Z.fromSpecResidueField z) = gCZ := hfib_fst
    let j_ov : Over.mk (C ↘ Spec (.of Ω)) ⟶ Over.mk (CZ ↘ Spec (.of Ω)) :=
      Over.homMk (eFib.hom ≫ pullback.fst p2 (Z.fromSpecResidueField z)) (by
        change (eFib.hom ≫ pullback.fst p2 (Z.fromSpecResidueField z)) ≫
          p2 ≫ (Z ↘ Spec (.of Ω)) = C ↘ Spec (.of Ω)
        rw [hfib_fst', ← Category.assoc, hgCZ_snd, Category.assoc, hzpt_over, Category.comp_id])
    let f_ov : Over.mk (C ↘ Spec (.of Ω)) ⟶ A.toOver := Over.homMk f hf.comp_over
    have hju : j_ov ≫ u = f_ov := by
      ext; change (eFib.hom ≫ pullback.fst p2 (Z.fromSpecResidueField z)) ≫
        pullback.fst _ _ ≫ f = f
      rw [hfib_fst', ← Category.assoc, hgCZ_fst, Category.id_comp]
    have hjv : j_ov ≫ v = toUnit (Over.mk (C ↘ Spec (.of Ω))) ≫ PointGroup.toPoint a := by
      ext; change (eFib.hom ≫ pullback.fst p2 (Z.fromSpecResidueField z)) ≫ p2 ≫ iZ =
        (C ↘ Spec (.of Ω)) ≫ (PointGroup.toPoint a).left
      rw [hfib_fst', ← Category.assoc, hgCZ_snd, Category.assoc, hzpt_iZ]
    have hjuv_ov : j_ov ≫ (u * v) = f_ov ≫ transOver a := by
      rw [MonObj.comp_mul, hju, hjv]; dsimp only [transOver, constOver]
      rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc,
        CartesianMonoidalCategory.toUnit_unique (f_ov ≫ toUnit A.toOver) _]
    have hjuv : (j_ov ≫ (u * v)).left = f ≫ translationHom a := congrArg Over.Hom.left hjuv_ov
    rw [LineBundleClass.pullback_mul, LineBundleClass.pullback_mul, LineBundleClass.pullback_inv,
      LineBundleClass.pullback_inv, LineBundleClass.pullback_comp, LineBundleClass.pullback_comp,
      LineBundleClass.pullback_comp]
    change LineBundleClass.pullback (j_ov ≫ (u * v)).left M *
        (LineBundleClass.pullback (j_ov ≫ u).left M)⁻¹ *
        (LineBundleClass.pullback (j_ov ≫ v).left M)⁻¹ = 1
    rw [hjuv, congrArg Over.Hom.left hju, congrArg Over.Hom.left hjv]
    have hconst1 :
        LineBundleClass.pullback ((C ↘ Spec (.of Ω)) ≫ (PointGroup.toPoint a).left) M = 1 := by
      rw [← LineBundleClass.pullback_comp]
      have _ : Subsingleton (LineBundleClass (𝟙_ (Over (Spec (.of Ω)))).left) :=
        LineBundleClass.subsingleton_spec_of_isLocalRing Ω
      rw [Subsingleton.elim (LineBundleClass.pullback (PointGroup.toPoint a).left M) 1,
        LineBundleClass.pullback_one]
    change LineBundleClass.pullback (f ≫ translationHom a) M * (LineBundleClass.pullback f M)⁻¹ *
      (LineBundleClass.pullback ((C ↘ Spec (.of Ω)) ≫ (PointGroup.toPoint a).left) M)⁻¹ = 1
    rw [hconst1, inv_one, mul_one, ← LineBundleClass.pullback_comp, ← LineBundleClass.pullback_inv,
      ← LineBundleClass.pullback_mul, htriv_a, LineBundleClass.pullback_one]
  · let s_ov : Over.mk (Z ↘ Spec (.of Ω)) ⟶ Over.mk (CZ ↘ Spec (.of Ω)) :=
      Over.homMk (pullback.lift ((Z ↘ Spec (.of Ω)) ≫ c₀) (𝟙 Z) (by simp [hc₀_sec])) (by
        change pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ (Z ↘ Spec (.of Ω)) = Z ↘ Spec (.of Ω)
        rw [← Category.assoc, pullback.lift_snd, Category.id_comp])
    have hsu : s_ov ≫ u = 1 := by
      ext; change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ f = (Z ↘ Spec (.of Ω)) ≫ A.zeroSection
      rw [pullback.lift_fst_assoc, Category.assoc, hc₀_zero]
    rw [LineBundleClass.pullback_mul, LineBundleClass.pullback_mul, LineBundleClass.pullback_inv,
      LineBundleClass.pullback_inv, LineBundleClass.pullback_comp, LineBundleClass.pullback_comp,
      LineBundleClass.pullback_comp]
    change LineBundleClass.pullback (s_ov ≫ (u * v)).left M *
        (LineBundleClass.pullback (s_ov ≫ u).left M)⁻¹ *
        (LineBundleClass.pullback (s_ov ≫ v).left M)⁻¹ = 1
    have h1_left : (1 : Over.mk (Z ↘ Spec (.of Ω)) ⟶ A.toOver).left =
        (Z ↘ Spec (.of Ω)) ≫ A.zeroSection := by
      rw [CategoryTheory.Hom.one_def, Over.comp_left, Over.toUnit_left]; rfl
    rw [MonObj.comp_mul, hsu, _root_.one_mul, h1_left,
      pullback_comp_zeroSection (Z ↘ Spec (.of Ω)) A M, inv_one, mul_one, mul_inv_cancel]

private lemma iterSumOver_prod_commutator_eq_one {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (A : AbelianVariety Ω) (M : LineBundleClass A.toScheme)
    (hcube : SatisfiesCubeIdentity A M)
    {Z : Scheme.{u}} [Z.Over (Spec (.of Ω))] [IsLocallyNoetherian Z] [IsReduced Z]
    [IsProper (Z ↘ Spec (.of Ω))] (iZ : Z ⟶ A.toScheme) [IsClosedImmersion iZ]
    (hiZ : iZ.IsOver (Spec (.of Ω))) (DZ : Set Z) (hDZ_dense : Dense DZ)
    (hDZ_ker : ∀ z ∈ DZ, ∃ a : (polarizationHom A M hcube).ker,
      iZ z = (PointGroup.toPoint a.1).left (IsLocalRing.closedPoint Ω)) :
    ∀ {r : ℕ} (C : Fin r → Scheme.{u}) [∀ i, (C i).Over (Spec (.of Ω))]
      (_ : ∀ i, IsProper (C i ↘ Spec (.of Ω)))
      (_ : ∀ i, SmoothOfRelativeDimension 1 (C i ↘ Spec (.of Ω)))
      (_ : ∀ i, GeometricallyIntegral (C i ↘ Spec (.of Ω)))
      (f : ∀ i, C i ⟶ A.toScheme) (hf : ∀ i, (f i).IsOver (Spec (.of Ω)))
      (c₀ : ∀ i, Spec (.of Ω) ⟶ C i) (_ : ∀ i, c₀ i ≫ (C i ↘ Spec (.of Ω)) = 𝟙 _)
      (_ : ∀ i, c₀ i ≫ f i = A.zeroSection),
      let P := iterProd Ω r C
      let PZ := pullback (P ↘ Spec (.of Ω)) (Z ↘ Spec (.of Ω))
      let _ : PZ.Over (Spec (.of Ω)) := ⟨pullback.snd _ _ ≫ (Z ↘ Spec (.of Ω))⟩
      let u : Over.mk (PZ ↘ Spec (.of Ω)) ⟶ A.toOver :=
        Over.homMk (pullback.fst _ _ ≫ iterSumOver A f hf) (by
          have hσ' : iterSumOver A f hf ≫ A.toOver.hom = P ↘ Spec (.of Ω) :=
            (iterSumOver_isOver A f hf).comp_over
          rw [Category.assoc, hσ', pullback.condition]; rfl)
      let v : Over.mk (PZ ↘ Spec (.of Ω)) ⟶ A.toOver :=
        Over.homMk (pullback.snd _ _ ≫ iZ) (by
          have hiZ' : iZ ≫ A.toOver.hom = Z ↘ Spec (.of Ω) := hiZ.comp_over
          rw [Category.assoc, hiZ']; rfl)
      LineBundleClass.pullback (u * v).left M * (LineBundleClass.pullback u.left M)⁻¹ *
        (LineBundleClass.pullback v.left M)⁻¹ = 1
  | 0, C, _, _, _, _, f, hf, _, _, _ => by
    intro P PZ _ u v
    have hu : u = 1 := by
      ext; change pullback.fst _ _ ≫ iterSumOver A f hf = (PZ ↘ Spec (.of Ω)) ≫ A.zeroSection
      rw [iterSumOver_zero, ← Category.assoc, pullback.condition]; rfl
    have h1_left : (1 : Over.mk (PZ ↘ Spec (.of Ω)) ⟶ A.toOver).left =
        (PZ ↘ Spec (.of Ω)) ≫ A.zeroSection := by
      rw [CategoryTheory.Hom.one_def, Over.comp_left, Over.toUnit_left]; rfl
    rw [hu, _root_.one_mul, h1_left, pullback_comp_zeroSection (PZ ↘ Spec (.of Ω)) A M, inv_one,
      mul_one, mul_inv_cancel]
  | r + 1, C, _, hp, hsm1, hgi, f, hf, c₀, hc₀_sec, hc₀_zero => by
    intro P PZ _ u v
    let Ctail : Fin r → Scheme.{u} := fun i ↦ C i.succ
    let Ptail := iterProd Ω r Ctail
    let pC0 : P ⟶ C 0 := iterProdProj Ω (r + 1) C 0
    let pTail : P ⟶ Ptail := (C 0).prodOverFieldSnd Ω Ptail
    have hpC0_ov : pC0 ≫ (C 0 ↘ Spec (.of Ω)) = P ↘ Spec (.of Ω) := rfl
    have hpTail_ov : pTail ≫ (Ptail ↘ Spec (.of Ω)) = P ↘ Spec (.of Ω) :=
      ((C 0).isPullback_prodOverField Ω Ptail).w.symm
    let π₁ : PZ ⟶ pullback (C 0 ↘ Spec (.of Ω)) (Z ↘ Spec (.of Ω)) :=
      pullback.lift (pullback.fst _ _ ≫ pC0) (pullback.snd _ _)
        (by rw [Category.assoc, hpC0_ov, pullback.condition])
    let π₂ : PZ ⟶ pullback (Ptail ↘ Spec (.of Ω)) (Z ↘ Spec (.of Ω)) :=
      pullback.lift (pullback.fst _ _ ≫ pTail) (pullback.snd _ _)
        (by rw [Category.assoc, hpTail_ov, pullback.condition])
    let _ : (pullback (C 0 ↘ Spec (.of Ω)) (Z ↘ Spec (.of Ω))).Over (Spec (.of Ω)) :=
      ⟨pullback.snd _ _ ≫ (Z ↘ Spec (.of Ω))⟩
    let _ : (pullback (Ptail ↘ Spec (.of Ω)) (Z ↘ Spec (.of Ω))).Over (Spec (.of Ω)) :=
      ⟨pullback.snd _ _ ≫ (Z ↘ Spec (.of Ω))⟩
    let π₁_ov : Over.mk (PZ ↘ Spec (.of Ω)) ⟶
        Over.mk (pullback (C 0 ↘ Spec (.of Ω)) (Z ↘ Spec (.of Ω)) ↘ Spec (.of Ω)) :=
      Over.homMk π₁ (by change π₁ ≫ pullback.snd _ _ ≫ (Z ↘ Spec (.of Ω)) = _
                        rw [← Category.assoc, pullback.lift_snd]; rfl)
    let π₂_ov : Over.mk (PZ ↘ Spec (.of Ω)) ⟶
        Over.mk (pullback (Ptail ↘ Spec (.of Ω)) (Z ↘ Spec (.of Ω)) ↘ Spec (.of Ω)) :=
      Over.homMk π₂ (by change π₂ ≫ pullback.snd _ _ ≫ (Z ↘ Spec (.of Ω)) = _
                        rw [← Category.assoc, pullback.lift_snd]; rfl)
    let u₀ : Over.mk (pullback (C 0 ↘ Spec (.of Ω)) (Z ↘ Spec (.of Ω)) ↘ Spec (.of Ω)) ⟶ A.toOver :=
      Over.homMk (pullback.fst _ _ ≫ f 0) (by
        have hf0 : f 0 ≫ A.toOver.hom = C 0 ↘ Spec (.of Ω) := (hf 0).comp_over
        rw [Category.assoc, hf0, pullback.condition]; rfl)
    let v₀ : Over.mk (pullback (C 0 ↘ Spec (.of Ω)) (Z ↘ Spec (.of Ω)) ↘ Spec (.of Ω)) ⟶ A.toOver :=
      Over.homMk (pullback.snd _ _ ≫ iZ) (by
        have hiZ' : iZ ≫ A.toOver.hom = Z ↘ Spec (.of Ω) := hiZ.comp_over
        rw [Category.assoc, hiZ']; rfl)
    let u_t : Over.mk (pullback (Ptail ↘ Spec (.of Ω)) (Z ↘ Spec (.of Ω)) ↘ Spec (.of Ω)) ⟶
        A.toOver :=
      Over.homMk (pullback.fst _ _ ≫ iterSumOver A (fun i ↦ f i.succ) (fun i ↦ hf i.succ)) (by
        have hst : iterSumOver A (fun i ↦ f i.succ) (fun i ↦ hf i.succ) ≫ A.toOver.hom =
            Ptail ↘ Spec (.of Ω) := (iterSumOver_isOver A _ _).comp_over
        rw [Category.assoc, hst, pullback.condition]; rfl)
    let v_t : Over.mk (pullback (Ptail ↘ Spec (.of Ω)) (Z ↘ Spec (.of Ω)) ↘ Spec (.of Ω)) ⟶
        A.toOver :=
      Over.homMk (pullback.snd _ _ ≫ iZ) (by
        have hiZ' : iZ ≫ A.toOver.hom = Z ↘ Spec (.of Ω) := hiZ.comp_over
        rw [Category.assoc, hiZ']; rfl)
    have hv1 : π₁_ov ≫ v₀ = v := by
      ext; change π₁ ≫ pullback.snd _ _ ≫ iZ = _; rw [pullback.lift_snd_assoc]; rfl
    have hv2 : π₂_ov ≫ v_t = v := by
      ext; change π₂ ≫ pullback.snd _ _ ≫ iZ = _; rw [pullback.lift_snd_assoc]; rfl
    have hu_fac : u = (π₁_ov ≫ u₀) * (π₂_ov ≫ u_t) := by
      let p1_ov : Over.mk (PZ ↘ Spec (.of Ω)) ⟶ Over.mk (P ↘ Spec (.of Ω)) :=
        Over.homMk (pullback.fst _ _) (by change pullback.fst _ _ ≫ (P ↘ Spec (.of Ω)) = _
                                          exact pullback.condition)
      have hu_eq : u = p1_ov ≫
          Over.homMk (iterSumOver A f hf) (iterSumOver_isOver A f hf).comp_over := by ext; rfl
      rw [hu_eq, iterSumOver_succ_over, MonObj.comp_mul]; congr 1
      · ext; change pullback.fst _ _ ≫ pC0 ≫ f 0 = π₁ ≫ pullback.fst _ _ ≫ f 0
        rw [pullback.lift_fst_assoc, Category.assoc]
      · ext; change pullback.fst _ _ ≫ pTail ≫ iterSumOver A _ _ = π₂ ≫ pullback.fst _ _ ≫ _
        rw [pullback.lift_fst_assoc, Category.assoc]
    rw [hu_fac, scheme_commutator_mul_left hcube]
    have hpart1 : LineBundleClass.pullback ((π₁_ov ≫ u₀) * v).left M *
        (LineBundleClass.pullback (π₁_ov ≫ u₀).left M)⁻¹ *
        (LineBundleClass.pullback v.left M)⁻¹ = 1 := by
      have _ := hp 0; have _ := hsm1 0; have _ := hgi 0
      have h0 := congrArg (LineBundleClass.pullback π₁)
        (curve_prod_commutator_eq_one A M hcube (f 0) (hf 0) (c₀ 0) (hc₀_sec 0) (hc₀_zero 0)
          iZ hiZ DZ hDZ_dense hDZ_ker)
      rw [LineBundleClass.pullback_one, LineBundleClass.pullback_mul, LineBundleClass.pullback_mul,
        LineBundleClass.pullback_inv, LineBundleClass.pullback_inv, LineBundleClass.pullback_comp,
        LineBundleClass.pullback_comp, LineBundleClass.pullback_comp] at h0
      change LineBundleClass.pullback (π₁_ov ≫ (u₀ * v₀)).left M *
        (LineBundleClass.pullback (π₁_ov ≫ u₀).left M)⁻¹ *
        (LineBundleClass.pullback (π₁_ov ≫ v₀).left M)⁻¹ = 1 at h0
      rwa [MonObj.comp_mul, hv1] at h0
    have hpart2 : LineBundleClass.pullback ((π₂_ov ≫ u_t) * v).left M *
        (LineBundleClass.pullback (π₂_ov ≫ u_t).left M)⁻¹ *
        (LineBundleClass.pullback v.left M)⁻¹ = 1 := by
      have ht := congrArg (LineBundleClass.pullback π₂)
        (iterSumOver_prod_commutator_eq_one A M hcube iZ hiZ DZ hDZ_dense hDZ_ker Ctail
          (fun i ↦ hp i.succ) (fun i ↦ hsm1 i.succ) (fun i ↦ hgi i.succ)
          (fun i ↦ f i.succ) (fun i ↦ hf i.succ) (fun i ↦ c₀ i.succ)
          (fun i ↦ hc₀_sec i.succ) (fun i ↦ hc₀_zero i.succ))
      rw [LineBundleClass.pullback_one, LineBundleClass.pullback_mul, LineBundleClass.pullback_mul,
        LineBundleClass.pullback_inv, LineBundleClass.pullback_inv, LineBundleClass.pullback_comp,
        LineBundleClass.pullback_comp, LineBundleClass.pullback_comp] at ht
      change LineBundleClass.pullback (π₂_ov ≫ (u_t * v_t)).left M *
        (LineBundleClass.pullback (π₂_ov ≫ u_t).left M)⁻¹ *
        (LineBundleClass.pullback (π₂_ov ≫ v_t).left M)⁻¹ = 1 at ht
      rwa [MonObj.comp_mul, hv2] at ht
    rw [hpart1, hpart2, mul_one]

/-- **Unconditional Finiteness of Polarization Kernel (`K(M)`)**: for any abelian variety `A` over
an algebraically closed field `Ω` and any ample symmetric line-bundle class `M` on `A`, the
kernel of `polarizationHom A M` on `A(Ω)` is finite. -/
theorem finite_ker_polarization {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (A : AbelianVariety Ω) (M : LineBundleClass A.toScheme)
    (hM_ample : M.IsAmple) (hM_sym : IsSymmetricLineBundle A M) :
    Finite (polarizationHom A M (forall_satisfiesCubeIdentity_of_isAlgClosed A M)).ker := by
  have hcube := forall_satisfiesCubeIdentity_of_isAlgClosed A M
  have _ : IsIntegral A.toScheme := A.isIntegral
  have _ : IsProper (A.toScheme ↘ Spec (.of Ω)) := A.isProper
  have _ : LocallyOfFiniteType (A.toScheme ↘ Spec (.of Ω)) := inferInstance
  have _ : AlgebraicGeometry.IsNoetherian A.toScheme := isNoetherian_of_finiteType A.toOver.hom
  have _ : NoetherianSpace A.toScheme := inferInstance
  let pt : RatPt A → A.toScheme := fun a ↦ (PointGroup.toPoint a).left (IsLocalRing.closedPoint Ω)
  have hpt_inj : Function.Injective pt := fun a b hab ↦ by
    have h1 : (PointGroup.toPoint a).left ≫ (A.toScheme ↘ Spec (.of Ω)) = 𝟙 _ := Over.w _
    have h2 : (PointGroup.toPoint b).left ≫ (A.toScheme ↘ Spec (.of Ω)) = 𝟙 _ := Over.w _
    have heq := (AlgebraicGeometry.pointEquivClosedPoint (A.toScheme ↘ Spec (.of Ω))).injective
      (Subtype.ext hab : AlgebraicGeometry.pointEquivClosedPoint _ ⟨_, h1⟩ =
        AlgebraicGeometry.pointEquivClosedPoint _ ⟨_, h2⟩)
    rw [← PointGroup.ofPoint_toPoint a, ← PointGroup.ofPoint_toPoint b]
    congr 1; ext; exact congrArg Subtype.val heq
  by_cases hg0 : A.dim = 0
  · have _ : IsIso A.toOver.hom := (isIso_toOver_hom_iff A).mpr hg0
    have _ : Subsingleton A.toScheme :=
      (asIso A.toOver.hom).schemeIsoToHomeo.injective.subsingleton
    exact Finite.of_injective (pt ∘ Subtype.val) (hpt_inj.comp Subtype.val_injective)
  · have hg : 1 ≤ A.toScheme.varietyDim Ω := by
      have h1 : (A.toScheme.varietyDim Ω : WithBot ℕ∞) = A.dim := by
        rw [← A.toScheme.topologicalKrullDim_eq_varietyDim Ω, ← AbelianVariety.dim_def]
      by_contra hlt; push Not at hlt; rw [Nat.lt_one_iff.mp hlt] at h1; exact hg0 h1.symm
    obtain ⟨r, C, _, hp, hsm1, hgi, f, hf, c₀, hc₀_sec, hc₀_zero, hsurj⟩ :=
      exists_generating_smooth_curve_family A hg
    let P := iterProd Ω r C; let σ := iterSumOver A f hf
    have _ : IsProper (P ↘ Spec (.of Ω)) := isProper_iterProd Ω C hp
    have _ : IsProper σ := iterSumOver_isProper A C hp f hf
    by_contra hinf
    have _ : Infinite (polarizationHom A M hcube).ker := not_finite_iff_infinite.mp hinf
    let S : Set A.toScheme := Set.range (fun a : (polarizationHom A M hcube).ker ↦ pt a.1)
    have hS_inf : S.Infinite := Set.infinite_range_of_injective (hpt_inj.comp Subtype.val_injective)
    obtain ⟨Zcl, hZ_irred, hZS_inf, hZ_min⟩ := exists_minimal_closed_of_union_prop
      (fun Z : Closeds A.toScheme ↦ ((Z : Set A.toScheme) ∩ S).Infinite) (by simpa using hS_inf)
      (fun Z hZ ↦ hZ.nonempty.mono Set.inter_subset_left)
      (fun Z hZ F₁ F₂ hF₁ hF₂ hsub ↦ by
        by_contra h; push Not at h
        have hunion : (Z : Set A.toScheme) ∩ S ⊆ ((Z : Set A.toScheme) ∩ F₁) ∩ S ∪
            ((Z : Set A.toScheme) ∩ F₂) ∩ S := fun x ⟨hxZ, hxS⟩ ↦
          (hsub hxZ).elim (fun h1 ↦ Or.inl ⟨⟨hxZ, h1⟩, hxS⟩) (fun h2 ↦ Or.inr ⟨⟨hxZ, h2⟩, hxS⟩)
        exact hZ ((h.1.union h.2).subset hunion))
    let Zcl' : Closeds A.toScheme := ⟨closure ((Zcl : Set A.toScheme) ∩ S), isClosed_closure⟩
    have hZS_cl : closure ((Zcl : Set A.toScheme) ∩ S) = (Zcl : Set A.toScheme) :=
      congrArg (fun C : Closeds A.toScheme ↦ (C : Set A.toScheme)) (eq_of_le_of_not_lt
        (Zcl.isClosed.closure_subset_iff.mpr Set.inter_subset_left : Zcl' ≤ Zcl)
        (fun hlt ↦ hZ_min Zcl' hlt (hZS_inf.mono (Set.subset_inter subset_closure
          Set.inter_subset_right))))
    let IZ := Scheme.IdealSheafData.vanishingIdeal Zcl
    let Z := IZ.subscheme; let iZ := IZ.subschemeι
    let _ : Z.Over (Spec (.of Ω)) := ⟨iZ ≫ (A.toScheme ↘ Spec (.of Ω))⟩
    have hiZ_over : iZ.IsOver (Spec (.of Ω)) := ⟨rfl⟩
    have _ : IsIntegral Z := Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal hZ_irred
    have _ : IsProper (Z ↘ Spec (.of Ω)) := by change IsProper (iZ ≫ _); infer_instance
    have _ : AlgebraicGeometry.IsNoetherian Z := isNoetherian_of_finiteType (Z ↘ Spec (.of Ω))
    have hiZ_range : Set.range iZ = (Zcl : Set A.toScheme) := by
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    let DZ : Set Z := iZ ⁻¹' S
    have hDZ_inf : DZ.Infinite := fun hfin ↦ hZS_inf <| by
      have himg : iZ '' DZ = (Zcl : Set A.toScheme) ∩ S := Set.ext fun x ↦
        ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ ⟨hiZ_range.symm ▸ ⟨z, rfl⟩, hz⟩,
         fun ⟨hxZ, hxS⟩ ↦ let ⟨z, hzx⟩ : x ∈ Set.range iZ := hiZ_range.symm ▸ hxZ
                          ⟨z, by change iZ z ∈ S; rwa [hzx], hzx⟩⟩
      exact himg ▸ hfin.image iZ
    have hDZ_dense : Dense DZ := dense_iff_closure_eq.mpr <| Set.eq_univ_of_forall fun z ↦ by
      have hcl_im : iZ '' closure DZ = (Zcl : Set A.toScheme) := Set.Subset.antisymm
        (fun _ ⟨z', _, h⟩ ↦ h ▸ hiZ_range ▸ ⟨z', rfl⟩)
        (hZS_cl ▸ (iZ.isClosedMap _ isClosed_closure).closure_subset_iff.mpr fun x ⟨hxZ, hxS⟩ ↦
          let ⟨z', hzx⟩ : x ∈ Set.range iZ := hiZ_range.symm ▸ hxZ
          ⟨z', subset_closure (by change iZ z' ∈ S; rwa [hzx]), hzx⟩)
      obtain ⟨z', hz', hzz'⟩ : iZ z ∈ iZ '' closure DZ := hcl_im ▸ hiZ_range ▸ ⟨z, rfl⟩
      exact (iZ.isClosedEmbedding.injective hzz') ▸ hz'
    have hPZ_triv := iterSumOver_prod_commutator_eq_one A M hcube iZ hiZ_over DZ hDZ_dense
      (fun z ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩) C hp hsm1 hgi f hf c₀ hc₀_sec hc₀_zero
    let PZ := pullback (P ↘ Spec (.of Ω)) (Z ↘ Spec (.of Ω))
    let _ : PZ.Over (Spec (.of Ω)) := ⟨pullback.snd _ _ ≫ (Z ↘ Spec (.of Ω))⟩
    let W := pullback σ iZ; let pP := pullback.fst σ iZ; let pZ := pullback.snd σ iZ
    let _ : W.Over (Spec (.of Ω)) := ⟨pZ ≫ (Z ↘ Spec (.of Ω))⟩
    let hW_map : W ⟶ PZ := pullback.lift pP pZ (by
      rw [← (iterSumOver_isOver A f hf).comp_over, ← Category.assoc, pullback.condition,
        Category.assoc]; rfl)
    have hpZ_pull : LineBundleClass.pullback pZ ((LineBundleClass.pullback iZ M) ^ 2) = 1 := by
      have h1 := congrArg (LineBundleClass.pullback hW_map) hPZ_triv
      rw [LineBundleClass.pullback_one] at h1
      let w_ov : Over.mk (W ↘ Spec (.of Ω)) ⟶ Over.mk (PZ ↘ Spec (.of Ω)) :=
        Over.homMk hW_map (by change hW_map ≫ pullback.snd _ _ ≫ (Z ↘ Spec (.of Ω)) = _
                              rw [← Category.assoc, pullback.lift_snd]; rfl)
      let pZiZ_ov : Over.mk (W ↘ Spec (.of Ω)) ⟶ A.toOver :=
        Over.homMk (pZ ≫ iZ) (by
          have hiZ' : iZ ≫ A.toOver.hom = Z ↘ Spec (.of Ω) := hiZ_over.comp_over
          rw [Category.assoc, hiZ']; rfl)
      have h2m : pZiZ_ov * pZiZ_ov = pZiZ_ov ≫ Hom.toOverHom (mulBy A 2) := by
        rw [show mulBy A 2 = 𝟙 A * 𝟙 A from by
          rw [show (2 : ℤ) = 1 + 1 from rfl, mulBy_add, mulBy_one],
          Hom.toOverHom_mul, MonObj.comp_mul, Hom.toOverHom_id, Category.comp_id]
      have hmul2 : LineBundleClass.pullback (Hom.toSchemeHom (mulBy A 2)) M = M ^ 4 := by
        have h := hcube.pullback_mulBy_of_isSymmetricLineBundle hM_sym 2; norm_num at h; exact h
      have hwu : w_ov ≫ Over.homMk (pullback.fst _ _ ≫ σ) (by
          have hσ' : σ ≫ A.toOver.hom = P ↘ Spec (.of Ω) := (iterSumOver_isOver A f hf).comp_over
          rw [Category.assoc, hσ', pullback.condition]; rfl) = pZiZ_ov := by
        ext; change hW_map ≫ pullback.fst _ _ ≫ σ = pZ ≫ iZ
        rw [pullback.lift_fst_assoc]; exact pullback.condition
      have hwv : w_ov ≫ Over.homMk (pullback.snd _ _ ≫ iZ) (by
          have hiZ' : iZ ≫ A.toOver.hom = Z ↘ Spec (.of Ω) := hiZ_over.comp_over
          rw [Category.assoc, hiZ']; rfl) = pZiZ_ov := by
        ext; change hW_map ≫ pullback.snd _ _ ≫ iZ = pZ ≫ iZ; rw [pullback.lift_snd_assoc]
      rw [LineBundleClass.pullback_mul, LineBundleClass.pullback_mul, LineBundleClass.pullback_inv,
        LineBundleClass.pullback_inv, LineBundleClass.pullback_comp, LineBundleClass.pullback_comp,
        LineBundleClass.pullback_comp] at h1
      change LineBundleClass.pullback (w_ov ≫ (_ * _)).left M *
          (LineBundleClass.pullback (w_ov ≫ _).left M)⁻¹ *
          (LineBundleClass.pullback (w_ov ≫ _).left M)⁻¹ = 1 at h1
      rw [MonObj.comp_mul, hwu, hwv, h2m] at h1
      change LineBundleClass.pullback ((pZ ≫ iZ) ≫ Hom.toSchemeHom (mulBy A 2)) M *
          (LineBundleClass.pullback (pZ ≫ iZ) M)⁻¹ *
          (LineBundleClass.pullback (pZ ≫ iZ) M)⁻¹ = 1 at h1
      rw [← LineBundleClass.pullback_comp (pZ ≫ iZ), hmul2, ← LineBundleClass.pullbackHom_apply,
        map_pow, LineBundleClass.pullbackHom_apply] at h1
      rw [← LineBundleClass.pullbackHom_apply, map_pow, LineBundleClass.pullbackHom_apply,
        LineBundleClass.pullback_comp]
      exact (show (LineBundleClass.pullback (pZ ≫ iZ) M) ^ 4 *
          (LineBundleClass.pullback (pZ ≫ iZ) M)⁻¹ *
          (LineBundleClass.pullback (pZ ≫ iZ) M)⁻¹ =
          (LineBundleClass.pullback (pZ ≫ iZ) M) ^ 2 by group).symm.trans h1
    have _ : IsProper pZ := MorphismProperty.of_isPullback (P := @IsProper)
      (IsPullback.of_hasPullback σ iZ) inferInstance
    have _ : Surjective σ := ⟨hsurj⟩
    have hpZ_surj : Function.Surjective pZ :=
      (MorphismProperty.of_isPullback (P := @Surjective) (IsPullback.of_hasPullback σ iZ)
        inferInstance).surj
    have _ : AlgebraicGeometry.IsNoetherian W :=
      isNoetherian_of_finiteType (pZ ≫ (Z ↘ Spec (.of Ω)))
    have _ : CompactSpace Z := compactSpace_of_universallyClosed (Z ↘ Spec (.of Ω))
    have _ : Subsingleton Z := subsingleton_of_ample_sq_pullback_triv (Ω := Ω) pZ hpZ_surj
      (LineBundleClass.pullback iZ M) (isAmple_pullback_of_isAffine iZ hM_ample) hpZ_pull
    exact hDZ_inf (Set.toFinite DZ)

/-- **Unconditional Rational Tate-Module Injectivity of Polarizations**: for any abelian variety
`A` over an algebraically closed field `Ω` and any ample symmetric line-bundle class `M` on `A`,
the induced map `V_ℓ(φ_M) : V_ℓ(A(Ω)) →ₗ[ℚ_[ℓ]] V_ℓ(PrimitiveLineBundle A)` is injective. -/
theorem pointRationalTate_polarization_injective {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (A : AbelianVariety Ω) (M : LineBundleClass A.toScheme)
    (hM_ample : M.IsAmple) (hM_sym : IsSymmetricLineBundle A M) (ℓ : ℕ) [Fact ℓ.Prime] :
    Function.Injective ((TateModule.mapLinearMap (p := ℓ) (polarizationHom A M
      (forall_satisfiesCubeIdentity_of_isAlgClosed A M))).baseChange ℚ_[ℓ]) := by
  let φ := polarizationHom A M (forall_satisfiesCubeIdentity_of_isAlgClosed A M)
  have _ : Finite φ.ker := finite_ker_polarization A M hM_ample hM_sym
  let N : ℕ := Nat.card φ.ker; have hN_pos : 0 < N := Nat.card_pos
  have hN_ker : ∀ a : RatPt A, φ a = 0 → N • a = 0 := fun a ha ↦ by
    have h1 : N • (⟨a, ha⟩ : φ.ker) = 0 := by
      let _ := Fintype.ofFinite φ.ker; simp [N, Nat.card_eq_fintype_card]
    exact congrArg Subtype.val h1
  let ψ : TateModule ℓ (RatPt A) →ₗ[ℤ_[ℓ]] TateModule ℓ (PrimitiveLineBundle A) :=
    TateModule.mapLinearMap (p := ℓ) φ
  have hψ_inj : Function.Injective ψ :=
    (injective_iff_map_eq_zero (G := TateModule ℓ (RatPt A)) ψ).mpr fun t ht ↦
      tateModule_eq_zero_of_nsmul_eq_zero N hN_pos t <| TateModule.ext fun n ↦ Subtype.ext <| by
        have h1 := congrArg (fun x ↦ (TateModule.proj n x).1) ht
        simp only [ψ, TateModule.mapLinearMap_apply, TateModule.proj_map,
          TateModule.levelMap_apply, map_zero, ZeroMemClass.coe_zero] at h1
        rw [map_nsmul, map_zero, AddSubgroupClass.coe_nsmul, ZeroMemClass.coe_zero]
        exact hN_ker _ h1
  exact Module.Flat.lTensor_preserves_injective_linearMap ψ hψ_inj

private lemma isGI_iterProd_local (Ω : Type u) [Field Ω] : ∀ {r : ℕ} (Z : Fin r → Scheme.{u})
    [∀ i, (Z i).Over (Spec (.of Ω))], (∀ i, (Z i).IsGeometricallyIntegralVarietyOver Ω) →
    (iterProd Ω r Z).IsGeometricallyIntegralVarietyOver Ω
  | 0, _, _, _ => Scheme.instIsGeometricallyIntegralVarietyOverSpecSelf Ω
  | r + 1, Z, _, hgi =>
    let _ := isGI_iterProd_local Ω (fun i : Fin r ↦ Z i.succ) (fun i ↦ hgi i.succ)
    let _ := hgi 0; Scheme.instIsGeometricallyIntegralVarietyOverProdOverField Ω (Z 0) _

private lemma exists_section_iterProd {Ω : Type u} [Field Ω] :
    ∀ {r : ℕ} (C : Fin r → Scheme.{u}) [∀ i, (C i).Over (Spec (.of Ω))]
      (c₀ : ∀ i, Spec (.of Ω) ⟶ C i) (_ : ∀ i, c₀ i ≫ (C i ↘ Spec (.of Ω)) = 𝟙 (Spec (.of Ω))),
      ∃ p₀ : Spec (.of Ω) ⟶ iterProd Ω r C,
        p₀ ≫ (iterProd Ω r C ↘ Spec (.of Ω)) = 𝟙 (Spec (.of Ω))
  | 0, _, _, _, _ => ⟨𝟙 (Spec (.of Ω)), by
      change 𝟙 _ ≫ (Spec (.of Ω) ↘ Spec (.of Ω)) = _
      rw [Category.id_comp, specOverSpec_over]; simp⟩
  | n + 1, C, _, c₀, hc₀ =>
    have hspec : Spec (.of Ω) ↘ Spec (.of Ω) = 𝟙 (Spec (.of Ω)) := by rw [specOverSpec_over]; simp
    let hco : ∀ i, (c₀ i).IsOver (Spec (.of Ω)) := fun i ↦ ⟨(hc₀ i).trans hspec.symm⟩
    ⟨iterProdLift Ω C c₀ hco, by
      change iterProdLift Ω C c₀ hco ≫ iterProdProj Ω (n + 1) C 0 ≫ (C 0 ↘ Spec (.of Ω)) = 𝟙 _
      rw [← Category.assoc, iterProdLift_proj, hc₀ 0]⟩

private lemma tateModule_proj_isPrimitive_of_dim_ne_zero {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (A : AbelianVariety Ω) (ℓ : ℕ) [hp : Fact ℓ.Prime] (hg0 : A.dim ≠ 0)
    (t : TateModule ℓ (Additive (LineBundleClass A.toScheme))) :
    ∀ k : ℕ, IsPrimitiveLineBundle A (TateModule.proj k t).1.toMul := by
  have _ : IsIntegral A.toScheme := A.isIntegral
  have _ : IsProper (A.toScheme ↘ Spec (.of Ω)) := A.isProper
  have _ : LocallyOfFiniteType (A.toScheme ↘ Spec (.of Ω)) := inferInstance
  have _ : AlgebraicGeometry.IsNoetherian A.toScheme := isNoetherian_of_finiteType A.toOver.hom
  have hg : 1 ≤ A.toScheme.varietyDim Ω := by
    have h1 : (A.toScheme.varietyDim Ω : WithBot ℕ∞) = A.dim := by
      rw [← A.toScheme.topologicalKrullDim_eq_varietyDim Ω, ← AbelianVariety.dim_def]
    by_contra hlt; push Not at hlt; rw [Nat.lt_one_iff.mp hlt] at h1; exact hg0 h1.symm
  obtain ⟨r, C, _, hpC, hsm1, hgi, f, hf, c₀, hc₀_sec, hc₀_zero, hsurj⟩ :=
    exists_generating_smooth_curve_family A hg
  let P := iterProd Ω r C; let σ := iterSumOver A f hf
  have _ : IsProper (P ↘ Spec (.of Ω)) := isProper_iterProd Ω C hpC
  have _ : P.IsGeometricallyIntegralVarietyOver Ω := isGI_iterProd_local Ω C fun i ↦
    have _ := hpC i; have _ := hsm1 i; have _ := hgi i
    have _ : IsIntegral (C i) :=
      GeometricallyIntegral.isIntegral_of_subsingleton (C i ↘ Spec (.of Ω))
    have _ : (C i).IsVarietyOver Ω := ⟨inferInstance⟩; ⟨⟩
  have _ : A.toScheme.IsVarietyOver Ω := ⟨A.isIntegral⟩
  have _ : A.toScheme.IsGeometricallyIntegralVarietyOver Ω :=
    Scheme.IsVarietyOver.isGeometricallyIntegralVarietyOver_of_isAlgClosed Ω A.toScheme
  let PA := pullback (P ↘ Spec (.of Ω)) (A.toScheme ↘ Spec (.of Ω))
  let _ : PA.Over (Spec (.of Ω)) := ⟨pullback.snd _ _ ≫ (A.toScheme ↘ Spec (.of Ω))⟩
  have _ : IsIntegral PA :=
    (Scheme.instIsGeometricallyIntegralVarietyOverProdOverField Ω P A.toScheme).toIsIntegral
  have _ : IsProper (PA ↘ Spec (.of Ω)) := by
    have _ : IsProper (pullback.snd (P ↘ Spec (.of Ω)) (A.toScheme ↘ Spec (.of Ω))) :=
      MorphismProperty.of_isPullback
        (IsPullback.of_hasPullback (P ↘ Spec (.of Ω)) (A.toScheme ↘ Spec (.of Ω))) inferInstance
    change IsProper (pullback.snd _ _ ≫ (A.toScheme ↘ Spec (.of Ω)))
    exact MorphismProperty.comp_mem @IsProper _ _ inferInstance inferInstance
  have hσ_ov : (P ↘ Spec (.of Ω)) ≫ 𝟙 (Spec (.of Ω)) = σ ≫ A.toOver.hom :=
    (Category.comp_id _).trans (iterSumOver_isOver A f hf).comp_over.symm
  let σMap : PA ⟶ pullback A.toOver.hom A.toOver.hom :=
    pullback.map (P ↘ Spec (.of Ω)) (A.toScheme ↘ Spec (.of Ω)) A.toOver.hom A.toOver.hom
      σ (𝟙 A.toScheme) (𝟙 (Spec (.of Ω))) hσ_ov (by simp)
  let σA : PA ⟶ (A.prod A).toScheme := σMap ≫ (eqToIso (prod_toScheme A A)).inv
  have hσA_fst : σA ≫ Hom.toSchemeHom (AbelianVariety.prod.fst A A) = pullback.fst _ _ ≫ σ := by
    have h1 : Hom.toSchemeHom (AbelianVariety.prod.fst A A) = (eqToIso (prod_toScheme A A)).hom ≫
        pullback.fst A.toOver.hom A.toOver.hom := by simp [Hom.toSchemeHom, Over.fst_left]
    rw [h1]; dsimp only [σA]; rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact pullback.lift_fst _ _ _
  have hσA_snd : σA ≫ Hom.toSchemeHom (AbelianVariety.prod.snd A A) = pullback.snd _ _ := by
    have h2 : Hom.toSchemeHom (AbelianVariety.prod.snd A A) = (eqToIso (prod_toScheme A A)).hom ≫
        pullback.snd A.toOver.hom A.toOver.hom := by simp [Hom.toSchemeHom, Over.snd_left]
    rw [h2]; dsimp only [σA]; rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have _ : σA.IsOver (Spec (.of Ω)) := ⟨by
    have h1 : (A.prod A).toScheme ↘ Spec (.of Ω) =
        Hom.toSchemeHom (AbelianVariety.prod.snd A A) ≫ (A.toScheme ↘ Spec (.of Ω)) :=
      (Hom.toOverHom (AbelianVariety.prod.snd A A)).w.symm
    rw [h1, ← Category.assoc, hσA_snd]; rfl⟩
  have _ : Surjective σ := ⟨hsurj⟩
  have _ : Surjective σA := by
    have hmap_surj : Surjective σMap := by
      have hpb : IsPullback σMap
          (pullback.fst (P ↘ Spec (.of Ω)) (A.toScheme ↘ Spec (.of Ω)))
          (pullback.fst A.toOver.hom A.toOver.hom) σ := by
        have hbig : IsPullback (σMap ≫ pullback.snd A.toOver.hom A.toOver.hom)
            (pullback.fst (P ↘ Spec (.of Ω)) (A.toScheme ↘ Spec (.of Ω)))
            A.toOver.hom (σ ≫ A.toOver.hom) := by
          have hsnd : σMap ≫ pullback.snd A.toOver.hom A.toOver.hom =
              pullback.snd (P ↘ Spec (.of Ω)) (A.toScheme ↘ Spec (.of Ω)) :=
            (pullback.lift_snd _ _ _).trans (Category.comp_id _)
          have hσp : σ ≫ A.toOver.hom = P ↘ Spec (.of Ω) := (iterSumOver_isOver A f hf).comp_over
          rw [hsnd, hσp]
          exact (IsPullback.of_hasPullback (P ↘ Spec (.of Ω)) (A.toScheme ↘ Spec (.of Ω))).flip
        have hbot := (IsPullback.of_hasPullback A.toOver.hom A.toOver.hom).flip
        exact hbig.of_right (pullback.lift_fst _ _ _) hbot
      exact MorphismProperty.of_isPullback hpb.flip inferInstance
    exact ⟨(inferInstance : Surjective (eqToIso (prod_toScheme A A)).inv).surj.comp
      hmap_surj.surj⟩
  have _ : IsDominant σA := ⟨‹Surjective σA›.surj.denseRange⟩
  obtain ⟨p₀, hp₀⟩ := exists_section_iterProd C c₀ hc₀_sec
  let pA₀ : Spec (.of Ω) ⟶ PA := pullback.lift p₀ A.zeroSection
    (hp₀.trans A.zeroSection_comp_toOver_hom.symm)
  have hpA₀ : pA₀ ≫ (PA ↘ Spec (.of Ω)) = 𝟙 (Spec (.of Ω)) := by
    change pA₀ ≫ pullback.snd _ _ ≫ (A.toScheme ↘ Spec (.of Ω)) = 𝟙 (Spec (.of Ω))
    rw [← Category.assoc, pullback.lift_snd]; exact A.zeroSection_comp_toOver_hom
  obtain ⟨d, hd_pos, hker_d⟩ := pow_eq_one_of_pullback_eq_one_of_dominant (A.prod A) pA₀ hpA₀ σA
  let Λ : Additive (LineBundleClass A.toScheme) →+
      Additive (LineBundleClass (A.prod A).toScheme) :=
    { toFun := fun L ↦ Additive.ofMul
        (LineBundleClass.pullback (Hom.toSchemeHom A.mulHom) L.toMul *
        (LineBundleClass.pullback (Hom.toSchemeHom (AbelianVariety.prod.fst A A)) L.toMul)⁻¹ *
        (LineBundleClass.pullback (Hom.toSchemeHom (AbelianVariety.prod.snd A A)) L.toMul)⁻¹),
      map_zero' := by
        change Additive.ofMul _ = Additive.ofMul 1; congr 1
        simp only [toMul_zero, LineBundleClass.pullback_one, inv_one, mul_one],
      map_add' := fun x y ↦ by
        apply Additive.toMul.injective
        simp only [toMul_add, toMul_ofMul, LineBundleClass.pullback_mul, mul_inv]; ac_rfl }
  let t' := TateModule.mapLinearMap (p := ℓ) Λ t
  have hDA_dense : Dense (Set.range fun a : RatPt A ↦
      (PointGroup.toPoint a).left (IsLocalRing.closedPoint Ω)) := by
    rw [dense_iff_inter_open]; intro U hU hUne
    obtain ⟨q, hq_sec, hqU⟩ := hU.isLocallyClosed.exists_rationalPoint_mem A.toOver.hom hUne
    exact ⟨q (IsLocalRing.closedPoint Ω), hqU,
      ⟨PointGroup.ofPoint (Over.homMk q hq_sec), by
        dsimp only; rw [PointGroup.toPoint_ofPoint]; rfl⟩⟩
  have hd_kill : d • t' = 0 := TateModule.ext fun k ↦ Subtype.ext <| Additive.toMul.injective <| by
    let L := (TateModule.proj k t).1.toMul
    have hL_tor : L ^ (ℓ ^ k) = 1 := by
      have ht := congrArg (Additive.toMul ∘ Subtype.val)
        (AddSubgroup.torsionBy.nsmul (TateModule.proj k t))
      simpa [toMul_nsmul] using ht
    have hΛ_tor : (Λ (TateModule.proj k t).1).toMul ^ (ℓ ^ k) = 1 := by
      have h1 := congrArg (Additive.toMul ∘ Λ ∘ Subtype.val)
        (AddSubgroup.torsionBy.nsmul (TateModule.proj k t))
      simpa [map_nsmul, toMul_nsmul] using h1
    have hisog : AbelianVariety.IsIsogeny (mulBy A (ℓ ^ k : ℤ)) :=
      (isIsogeny_and_degree_mulBy A (n := (ℓ ^ k : ℤ))
        (by exact_mod_cast pow_ne_zero k hp.out.ne_zero)).1
    have hcubeL := forall_satisfiesCubeIdentity_of_isAlgClosed A L
    have hker_all : ∀ a : RatPt A, polarizationHom A L hcubeL a = 0 := fun a ↦ by
      have _ : Surjective (Hom.toSchemeHom (mulBy A (ℓ ^ k : ℤ))) := hisog.surjective
      have _ : IsFinite (Hom.toSchemeHom (mulBy A (ℓ ^ k : ℤ))) := hisog.isFinite
      have _ : LocallyOfFiniteType (Hom.toSchemeHom (mulBy A (ℓ ^ k : ℤ))) := inferInstance
      have hF_surj : Surjective (pullback.snd (Hom.toSchemeHom (mulBy A (ℓ ^ k : ℤ)))
          (PointGroup.toPoint a).left) :=
        MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) inferInstance
      have _ : LocallyOfFiniteType (pullback.snd (Hom.toSchemeHom (mulBy A (ℓ ^ k : ℤ)))
          (PointGroup.toPoint a).left) :=
        MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) inferInstance
      obtain ⟨q, hq_sec, -⟩ := isClosed_univ.isLocallyClosed.exists_rationalPoint_mem
        (pullback.snd _ _) ⟨(hF_surj.surj (IsLocalRing.closedPoint Ω)).choose, trivial⟩
      let g : RatPt A := PointGroup.ofPoint (Over.homMk (q ≫ pullback.fst _ _) (by
        have hm : Hom.toSchemeHom (mulBy A (ℓ ^ k : ℤ)) ≫ A.toOver.hom = A.toOver.hom :=
          (Hom.toOverHom (mulBy A (ℓ ^ k : ℤ))).w
        rw [Category.assoc, ← hm, pullback.condition_assoc, ← Category.assoc, hq_sec]
        exact (Category.id_comp _).trans (Over.w (PointGroup.toPoint a))))
      have hga : (ℓ ^ k) • g = a := by
        have h1 : PointGroup.map (mulBy A (ℓ ^ k : ℤ)) _ g = a := PointGroup.ext <| by
          rw [PointGroup.toPoint_map, PointGroup.toPoint_ofPoint]
          ext; change (q ≫ pullback.fst _ _) ≫ Hom.toSchemeHom (mulBy A (ℓ ^ k : ℤ)) = _
          rw [Category.assoc, pullback.condition, ← Category.assoc, hq_sec, Category.id_comp]
        rw [PointGroup.map_mulBy] at h1
        change ((ℓ ^ k : ℤ) • g) = a at h1
        rwa [← Nat.cast_pow, natCast_zsmul] at h1
      rw [← hga, map_nsmul]; apply Additive.toMul.injective; apply Subtype.ext
      change (LineBundleClass.pullback (translationHom g) L * L⁻¹) ^ (ℓ ^ k) = 1
      rw [mul_pow, inv_pow, ← LineBundleClass.pullbackHom_apply, ← map_pow,
        LineBundleClass.pullbackHom_apply, hL_tor, LineBundleClass.pullback_one, inv_one, mul_one]
    have hcomm_triv := iterSumOver_prod_commutator_eq_one A L hcubeL (𝟙 A.toScheme) ⟨by simp⟩
      (Set.range fun a : RatPt A ↦ (PointGroup.toPoint a).left (IsLocalRing.closedPoint Ω))
      hDA_dense (fun z ⟨a, ha⟩ ↦ ⟨⟨a, hker_all a⟩, ha.symm⟩) C hpC hsm1 hgi f hf c₀ hc₀_sec
      hc₀_zero
    have hpull_σA : LineBundleClass.pullback σA (Λ (TateModule.proj k t).1).toMul = 1 := by
      let σA_ov : Over.mk (PA ↘ Spec (.of Ω)) ⟶ (A.prod A).toOver :=
        Over.homMk σA ‹σA.IsOver (Spec (.of Ω))›.comp_over
      let uPA : Over.mk (PA ↘ Spec (.of Ω)) ⟶ A.toOver :=
        Over.homMk (pullback.fst _ _ ≫ σ) (by
          have hσ' : σ ≫ A.toOver.hom = P ↘ Spec (.of Ω) := (iterSumOver_isOver A f hf).comp_over
          rw [Category.assoc, hσ', pullback.condition]; rfl)
      let vPA : Over.mk (PA ↘ Spec (.of Ω)) ⟶ A.toOver :=
        Over.homMk (pullback.snd _ _ ≫ 𝟙 A.toScheme) (by simp; rfl)
      have hu_eq : σA ≫ Hom.toSchemeHom A.mulHom = (uPA * vPA).left := by
        have h1 : σA_ov ≫ Hom.toOverHom A.mulHom =
            (σA_ov ≫ Hom.toOverHom (AbelianVariety.prod.fst A A)) *
              (σA_ov ≫ Hom.toOverHom (AbelianVariety.prod.snd A A)) := by
          rw [mulHom_def, Hom.toOverHom_mul, MonObj.comp_mul]
        have hf1 : σA_ov ≫ Hom.toOverHom (AbelianVariety.prod.fst A A) = uPA :=
          Over.OverMorphism.ext hσA_fst
        have hf2 : σA_ov ≫ Hom.toOverHom (AbelianVariety.prod.snd A A) = vPA :=
          Over.OverMorphism.ext (hσA_snd.trans (Category.comp_id _).symm)
        rw [hf1, hf2] at h1; exact congrArg Over.Hom.left h1
      change LineBundleClass.pullback σA
        (LineBundleClass.pullback (Hom.toSchemeHom A.mulHom) L *
        (LineBundleClass.pullback (Hom.toSchemeHom (AbelianVariety.prod.fst A A)) L)⁻¹ *
        (LineBundleClass.pullback (Hom.toSchemeHom (AbelianVariety.prod.snd A A)) L)⁻¹) = 1
      rw [LineBundleClass.pullback_mul, LineBundleClass.pullback_mul, LineBundleClass.pullback_inv,
        LineBundleClass.pullback_inv, LineBundleClass.pullback_comp, LineBundleClass.pullback_comp,
        LineBundleClass.pullback_comp, hu_eq, hσA_fst, hσA_snd]
      simpa only [uPA, vPA, Over.homMk_left, Category.comp_id] using hcomm_triv
    rw [map_nsmul, map_zero, AddSubgroupClass.coe_nsmul, ZeroMemClass.coe_zero, toMul_nsmul,
      toMul_zero]
    dsimp only [t']
    rw [TateModule.mapLinearMap_apply, TateModule.proj_map, TateModule.levelMap_apply]
    exact hker_d _ (Nat.one_le_pow k ℓ hp.out.pos) hΛ_tor hpull_σA
  have ht'_zero : t' = 0 := tateModule_eq_zero_of_nsmul_eq_zero d hd_pos t' hd_kill
  intro k; rw [isPrimitiveLineBundle_iff]
  have h0 := congrArg (fun x ↦ (TateModule.proj k x).1.toMul) ht'_zero
  simp only [t', TateModule.mapLinearMap_apply, TateModule.proj_map, TateModule.levelMap_apply,
    map_zero, ZeroMemClass.coe_zero, toMul_zero] at h0
  change LineBundleClass.pullback (Hom.toSchemeHom A.mulHom) _ *
      (LineBundleClass.pullback (Hom.toSchemeHom (AbelianVariety.prod.fst A A)) _)⁻¹ *
      (LineBundleClass.pullback (Hom.toSchemeHom (AbelianVariety.prod.snd A A)) _)⁻¹ = 1 at h0
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul, mul_comm] at h0; exact h0

private lemma tateModulePrimitive_bijective {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (A : AbelianVariety Ω) (ℓ : ℕ) [Fact ℓ.Prime] :
    Function.Bijective
      (TateModule.mapLinearMap (p := ℓ) (primitiveLineBundleSubgroup A).subtype.toAdditive) :=
  ⟨fun x y hxy ↦ TateModule.ext fun n ↦ Subtype.ext <| Additive.toMul.injective <| Subtype.ext <| by
      have h1 := congrArg (fun t ↦ (TateModule.proj n t).1.toMul) hxy
      simp only [TateModule.mapLinearMap_apply, TateModule.proj_map,
        TateModule.levelMap_apply] at h1
      exact h1,
   fun t ↦ by
    have hprim : ∀ k : ℕ, IsPrimitiveLineBundle A (TateModule.proj k t).1.toMul := by
      by_cases hg0 : A.dim = 0
      · intro k; have _ : IsIso A.toOver.hom := (isIso_toOver_hom_iff A).mpr hg0
        have h1 : (TateModule.proj k t).1.toMul = 1 := by
          have hpull : LineBundleClass.pullback (asIso A.toOver.hom).inv
              (TateModule.proj k t).1.toMul = 1 :=
            @Subsingleton.elim _ (LineBundleClass.subsingleton_spec_of_isLocalRing Ω) _ _
          have h2 := congrArg (LineBundleClass.pullback (asIso A.toOver.hom).hom) hpull
          rwa [LineBundleClass.pullback_comp, Iso.hom_inv_id, LineBundleClass.pullback_id,
            LineBundleClass.pullback_one] at h2
        rw [h1, isPrimitiveLineBundle_iff]; simp only [LineBundleClass.pullback_one, mul_one]
      · exact tateModule_proj_isPrimitive_of_dim_ne_zero A ℓ hg0 t
    refine ⟨TateModule.mk (fun k ↦ ⟨Additive.ofMul ⟨(TateModule.proj k t).1.toMul, hprim k⟩, by
      apply AddSubgroup.torsionBy.nsmul_iff.mpr; apply Additive.toMul.injective; apply Subtype.ext
      have ht := congrArg (Additive.toMul ∘ Subtype.val)
        (AddSubgroup.torsionBy.nsmul (TateModule.proj k t))
      change Additive.toMul ((ℓ ^ k) • (TateModule.proj k t).1) = 1 at ht
      rw [toMul_nsmul] at ht; simpa [toMul_nsmul] using ht⟩) (fun k ↦ by
      apply Subtype.ext; apply Additive.toMul.injective; apply Subtype.ext
      have hc := congrArg (fun x ↦ Additive.toMul x.1) (TateModule.proj_succ t k)
      rw [tateModuleTransition_apply, toMul_nsmul] at hc
      rw [tateModuleTransition_apply, toMul_nsmul, SubmonoidClass.coe_pow]; exact hc),
      TateModule.ext fun n ↦ Subtype.ext <| by
        simp only [TateModule.mapLinearMap_apply, TateModule.proj_map,
          TateModule.levelMap_apply, TateModule.proj_mk]; rfl⟩⟩

/-- **Picard Tate-Module Identification (`T_ℓ(Pic⁰(A)) ≃ T_ℓ(Pic(A))`)**: over an algebraically
closed field `Ω`, every `ℓ`-divisible system in `Pic(A)` lies in `PrimitiveLineBundle A`, so the
inclusion `T_ℓ(PrimitiveLineBundle A) →ₗ[ℤ_[ℓ]] T_ℓ(Additive (LineBundleClass A))` is a
`ℤ_[ℓ]`-linear isomorphism. -/
def tateModulePrimitiveEquivPic {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (A : AbelianVariety Ω) (ℓ : ℕ) [Fact ℓ.Prime] :
    TateModule ℓ (PrimitiveLineBundle A) ≃ₗ[ℤ_[ℓ]]
      TateModule ℓ (Additive (LineBundleClass A.toScheme)) :=
  LinearEquiv.ofBijective
    (TateModule.mapLinearMap (p := ℓ) (primitiveLineBundleSubgroup A).subtype.toAdditive)
    (tateModulePrimitive_bijective A ℓ)

/-- Evaluation of `tateModulePrimitiveEquivPic` at level `n` forgets the primitivity proof. -/
@[simp] theorem coe_tateModulePrimitiveEquivPic_proj {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (A : AbelianVariety Ω) (ℓ : ℕ) [Fact ℓ.Prime]
    (t : TateModule ℓ (PrimitiveLineBundle A)) (n : ℕ) :
    (TateModule.proj n (tateModulePrimitiveEquivPic A ℓ t)).1.toMul =
      (TateModule.proj n t).1.toMul.1 := by
  rw [tateModulePrimitiveEquivPic, LinearEquiv.ofBijective_apply, TateModule.mapLinearMap_apply,
    TateModule.proj_map, TateModule.levelMap_apply]; rfl

end Polarization

end PaperLib.AlgebraicGeometry.Cohomology.Etale
