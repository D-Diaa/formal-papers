module

public import PaperLib.Algebra.CentralSimple.ReducedCharpoly
public import PaperLib.AlgebraicGeometry.AbelianVariety.IsogenyDegree
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.Algebra.CentralSimple.Index
public import TauCeti.Algebra.CentralSimple.Splitting
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ordinary
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Torsion
public import TauCeti.RingTheory.IntegralOrder.Maximal

import PaperLib.AlgebraicGeometry.Curves.FiniteMorphism
import PaperLib.AlgebraicGeometry.EllipticCurve.DeuringCore.DeuringMassFormula
import PaperLib.AlgebraicGeometry.EllipticCurve.DeuringCore.QuaternionMaximalOrder
import PaperLib.AlgebraicGeometry.EllipticCurve.DeuringCore.SupersingularOrdersCore
import Mathlib.Algebra.Module.PID
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.ComputeDegree
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Rigidity
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.ProjModel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Point
import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic

/-!
# Deuring's Supersingular Endomorphism Correspondence

This module establishes the scheme-theoretic bridge between morphisms of elliptic Weierstrass
curves and homomorphisms of their associated one-dimensional abelian varieties, develops the
arithmetic of rational endomorphism algebras, integral orders, ordinary commutativity sharpness,
and finite-level torsion representations, and proves Deuring's supersingular correspondence
(`PaperLib.WeierstrassCurve.deuring_supersingular_ratEnd_maximalOrder`,
`PaperLib.WeierstrassCurve.deuring_supersingular_surjective`, and
`PaperLib.WeierstrassCurve.deuring_supersingular_isogenous`) together with its structural
corollaries under standard Lean axioms.

## Main definitions

* `PaperLib.WeierstrassCurve.toAbelianVarietyHom`,
  `PaperLib.WeierstrassCurve.toAbelianVarietyHomMulEquiv`,
  `PaperLib.WeierstrassCurve.toAbelianVarietyHomAddEquiv`,
  `PaperLib.WeierstrassCurve.toAbelianVarietyEndRingEquiv`: functorial equivalence between
  elliptic-curve morphisms and abelian-variety homomorphisms.
* `PaperLib.WeierstrassCurve.ratEnd`, `PaperLib.WeierstrassCurve.intEndOrder`,
  `PaperLib.WeierstrassCurve.homRingEquivIntEndOrder`: rational endomorphism algebra and integral
  endomorphism order.
* `PaperLib.WeierstrassCurve.IsDefiniteQuaternionAtPrime`: definite rational quaternion algebras
  ramified exclusively at `p` and `∞`.

## Main results

* `PaperLib.WeierstrassCurve.isIsogeny_or_eq_one`, `PaperLib.WeierstrassCurve.isIsogeny_iff_ne_one`,
  `PaperLib.WeierstrassCurve.isIsogeny_iff_toAbelianVarietyHomAddEquiv_ne_zero`,
  `PaperLib.WeierstrassCurve.degree_eq_hom_degree`: isogeny dichotomy and degree compatibility.
* `PaperLib.WeierstrassCurve.reducedNorm_tmul_eq_degree`,
  `PaperLib.WeierstrassCurve.not_isCentral_ratEnd_of_isOrdinary`: reduced norm degree formula and
  ordinary commutativity sharpness.
* `PaperLib.WeierstrassCurve.exists_hom_zsmul_eq_of_torsionLinearMap_eq_zero`,
  `PaperLib.WeierstrassCurve.torsionRepresentation_surjective_of_free_finrank_four`,
  `PaperLib.WeierstrassCurve.exists_torsionLinearMap_map_eq_of_finrank_eq_one_of_free_finrank_four`:
  torsion divisibility and surjectivity of finite-level torsion representations.
* `PaperLib.WeierstrassCurve.deuring_supersingular_ratEnd_maximalOrder`,
  `PaperLib.WeierstrassCurve.deuring_supersingular_surjective`,
  `PaperLib.WeierstrassCurve.deuring_supersingular_isogenous`, and their structural corollaries for
  supersingular elliptic curves.

## References

* M. Deuring, *Die Typen der Multiplikatorenringe elliptischer Funktionenkörper*,
  Abh. Math. Sem. Univ. Hamburg **14** (1941), 197–272.
* W. C. Waterhouse, *Abelian varieties over finite fields*,
  Ann. Sci. École Norm. Sup. (4) **2** (1969), 521–560.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed.,
  Graduate Texts in Mathematics, vol. 106, Springer, 2009.
* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics, vol. 288, Springer, 2021.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*,
  Princeton University Press, 1985.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.WeierstrassCurve
open scoped TensorProduct

namespace PaperLib.WeierstrassCurve

open PaperLib.WeierstrassCurve
open scoped PaperLib.AlgebraicGeometry.Curves

universe u v

noncomputable section

/-! ### Section 1: Scheme-level elliptic curve ↔ abelian variety morphism & degree bridge -/

section AbelianVarietyBridge

open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped AbelianVariety.Hom
open scoped PaperLib.AlgebraicGeometry.AbelianVariety.Hom

variable {K : Type u} [Field K]

private def toProjModelCurveHom {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (u : W₁.toAbelianVariety ⟶ W₂.toAbelianVariety)
    [IsDominant (AbelianVariety.Hom.toSchemeHom u)] :
    W₁.projModelCurve ⟶ W₂.projModelCurve :=
  have hover : (eqToHom W₁.toAbelianVariety_toScheme.symm ≫ AbelianVariety.Hom.toSchemeHom u ≫
      eqToHom W₂.toAbelianVariety_toScheme).IsOver (Spec (.of K)) := ⟨by
    simp only [over_projModel, Category.assoc]
    have h1 : eqToHom W₁.toAbelianVariety_toScheme.symm ≫ W₁.toAbelianVariety.toOver.hom =
        W₁.projModelOver := by simpa using (eqToHom W₁.toAbelianVariety_toOver.symm).w
    have h2 : eqToHom W₂.toAbelianVariety_toScheme ≫ W₂.projModelOver =
        W₂.toAbelianVariety.toOver.hom := by simpa using (eqToHom W₂.toAbelianVariety_toOver).w
    rw [h2]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg _ (AbelianVariety.Hom.toOverHom u).w).trans h1)⟩
  ⟨eqToHom W₁.toAbelianVariety_toScheme.symm ≫ AbelianVariety.Hom.toSchemeHom u ≫
    eqToHom W₂.toAbelianVariety_toScheme⟩

private theorem functionFieldMap_congr {X Y : Scheme.{u}} [IrreducibleSpace X] [IrreducibleSpace Y]
    {u v : X ⟶ Y} [IsDominant u] [IsDominant v] (h : u = v) :
    u.functionFieldMap = v.functionFieldMap := by subst h; rfl

/-- Every homomorphism between the abelian varieties of two elliptic curves over `K` is either an
isogeny or the trivial homomorphism `1`. -/
theorem isIsogeny_or_eq_one {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (f : W₁.toAbelianVariety ⟶ W₂.toAbelianVariety) :
    AbelianVariety.IsIsogeny f ∨ f = 1 := by
  let f_sch := AbelianVariety.Hom.toSchemeHom f
  by_cases hsurj : Function.Surjective f_sch
  · left
    have : Surjective f_sch := ⟨hsurj⟩
    have : IsDominant f_sch := inferInstance
    let g := toProjModelCurveHom f
    have : IsFinite g.hom := PaperLib.AlgebraicGeometry.Curves.Hom.isFinite_hom g
    have hf_eq : f_sch = eqToHom W₁.toAbelianVariety_toScheme ≫ g.hom ≫
        eqToHom W₂.toAbelianVariety_toScheme.symm := by
      dsimp [f_sch, g, toProjModelCurveHom]; simp [Category.assoc]
    have hfin : IsFinite f_sch := by rw [hf_eq]; infer_instance
    exact (PaperLib.AlgebraicGeometry.AbelianVariety.isIsogeny_iff_isFinite_and_dim_eq f).mpr
      ⟨hfin, by rw [W₁.dim_toAbelianVariety, W₂.dim_toAbelianVariety]⟩
  · right
    have hne_univ : Set.range f_sch ≠ Set.univ := fun h ↦ hsurj (Set.range_eq_univ.mp h)
    have hsurj_im : Function.Surjective f_sch.toImage :=
      f_sch.toImage_surjective_of_isClosed_range f_sch.isClosedMap.isClosed_range
    have hirr : IsIrreducible (Set.univ : Set f_sch.image) := by
      rw [← hsurj_im.range_eq, ← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ _).image f_sch.toImage
        f_sch.toImage.continuous.continuousOn
    have : IrreducibleSpace f_sch.image :=
      { isPreirreducible_univ := hirr.isPreirreducible
        toNonempty := ⟨f_sch.toImage W₁.toAbelianVariety.zeroPoint⟩ }
    have hrange_eq : Set.range f_sch = Set.range f_sch.imageι := by
      have hc : (f_sch : _ → _) = f_sch.imageι ∘ f_sch.toImage := by
        rw [← TopCat.coe_comp, ← Scheme.Hom.comp_base, f_sch.toImage_imageι]
      rw [hc, hsurj_im.range_comp]
    have huniv : topologicalKrullDim (Set.univ : Set W₂.toAbelianVariety.toScheme) = 1 :=
      (Homeomorph.Set.univ _).isHomeomorph.topologicalKrullDim_eq.trans W₂.dim_toAbelianVariety
    have hlt : topologicalKrullDim f_sch.image < 1 := by
      rw [← TauCeti.AlgebraicGeometry.topologicalKrullDim_range_of_isPreimmersion f_sch.imageι,
        ← hrange_eq]
      exact huniv ▸ (IrreducibleSpace.isIrreducible_univ _).topologicalKrullDim_lt
        f_sch.isClosedMap.isClosed_range (ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, hne_univ⟩)
        (by rw [huniv]; intro h; injection h with h; exact ENat.one_ne_top h)
    have hdim0 : topologicalKrullDim f_sch.image = 0 := by
      have : Nonempty (TopologicalSpace.IrreducibleCloseds f_sch.image) :=
        ⟨⟨Set.univ, hirr, isClosed_univ⟩⟩
      have hge : (0 : WithBot ℕ∞) ≤ topologicalKrullDim f_sch.image := Order.krullDim_nonneg
      rcases hd : topologicalKrullDim f_sch.image with _ | (_ | n)
      · exact absurd (hd ▸ hge) (WithBot.not_coe_le_bot 0)
      · exact absurd (hd ▸ hlt) not_top_lt
      · rw [hd] at hlt
        change (n : WithBot ℕ∞) < 1 at hlt
        norm_cast at hlt
        obtain rfl : n = 0 := Nat.lt_one_iff.mp hlt; rfl
    have : Subsingleton f_sch.image :=
      TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mp hdim0
    let s_im : Spec (.of K) ⟶ f_sch.image := W₁.toAbelianVariety.zeroSection ≫ f_sch.toImage
    have hs_sec : s_im ≫ (f_sch.imageι ≫ W₂.toAbelianVariety.toOver.hom) = 𝟙 _ := by
      rw [Category.assoc, ← Category.assoc f_sch.toImage, f_sch.toImage_imageι,
        (AbelianVariety.Hom.toOverHom f).w, W₁.toAbelianVariety.zeroSection_comp_toOver_hom]
    have : IsClosedImmersion s_im := s_im.isClosedImmersion_of_comp_eq_id hs_sec
    have : Surjective s_im := ⟨fun _ ↦ ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
    have : IsIso s_im := isIso_of_isClosedImmersion_of_surjective s_im
    have : IsIso (f_sch.imageι ≫ W₂.toAbelianVariety.toOver.hom) := by
      rw [show f_sch.imageι ≫ W₂.toAbelianVariety.toOver.hom = inv s_im by
        rw [← Category.comp_id (inv s_im), ← hs_sec, ← Category.assoc, IsIso.inv_hom_id,
          Category.id_comp]]
      infer_instance
    have hto_eq : f_sch.toImage = W₁.toAbelianVariety.toOver.hom ≫ s_im := by
      rw [← cancel_mono (f_sch.imageι ≫ W₂.toAbelianVariety.toOver.hom)]
      simp only [Category.assoc, hs_sec, Category.comp_id, ← Category.assoc f_sch.toImage,
        f_sch.toImage_imageι]
      exact (AbelianVariety.Hom.toOverHom f).w
    apply AbelianVariety.Hom.ext
    change f_sch = _
    rw [AbelianVariety.Hom.toSchemeHom_one, ← f_sch.toImage_imageι, hto_eq, Category.assoc]
    congr 1
    change (W₁.toAbelianVariety.zeroSection ≫ f_sch.toImage) ≫ f_sch.imageι = _
    rw [Category.assoc, f_sch.toImage_imageι]
    exact congrArg Over.Hom.left (AbelianVariety.Hom.one_hom f)

/-- The trivial homomorphism `1 : W₁.toAbelianVariety ⟶ W₂.toAbelianVariety` is not an isogeny. -/
theorem not_isIsogeny_one (W₁ W₂ : WeierstrassCurve K) [W₁.IsElliptic] [W₂.IsElliptic] :
    ¬ AbelianVariety.IsIsogeny (1 : W₁.toAbelianVariety ⟶ W₂.toAbelianVariety) := fun hf ↦ by
  have hsurj := hf.surjective
  rw [AbelianVariety.Hom.toSchemeHom_one] at hsurj
  have : Surjective W₂.toAbelianVariety.zeroSection :=
    Surjective.of_comp W₁.toAbelianVariety.toOver.hom W₂.toAbelianVariety.zeroSection
  exact one_ne_zero (W₂.dim_toAbelianVariety.symm.trans
    ((AbelianVariety.surjective_zeroSection_iff W₂.toAbelianVariety).mp inferInstance))

/-- A homomorphism `f : W₁.toAbelianVariety ⟶ W₂.toAbelianVariety` is an isogeny iff `f ≠ 1`. -/
@[grind =]
theorem isIsogeny_iff_ne_one {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (f : W₁.toAbelianVariety ⟶ W₂.toAbelianVariety) :
    AbelianVariety.IsIsogeny f ↔ f ≠ 1 :=
  ⟨fun hf h ↦ not_isIsogeny_one W₁ W₂ (h ▸ hf), (isIsogeny_or_eq_one f).resolve_right⟩

private def toAbelianVarietyHomOfIsogeny {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic]
    [W₂.IsElliptic] (φ : TauCeti.Isogeny W₁.toAffine W₂.toAffine) :
    W₁.toAbelianVariety ⟶ W₂.toAbelianVariety :=
  let φ_over : Over.mk W₁.projModelOver ⟶ Over.mk W₂.projModelOver :=
    Over.homMk φ.toProjModelHom.hom
      (by simpa [over_projModel] using φ.toProjModelHom.isOver.comp_over)
  (AbelianVariety.Hom.equivPointed W₁.toAbelianVariety W₂.toAbelianVariety).symm
    ⟨eqToHom W₁.toAbelianVariety_toOver ≫ φ_over ≫ eqToHom W₂.toAbelianVariety_toOver.symm, by
      rw [← Category.assoc, W₁.toAbelianVariety_one]
      apply Over.OverMorphism.ext
      simp only [φ_over, Over.comp_left, one_projModelOver_left, Over.homMk_left,
        ← Category.assoc, φ.projModelZero_comp_toProjModelHom]
      have h2 := congrArg Over.Hom.left W₂.toAbelianVariety_one.symm
      rw [Over.comp_left, one_projModelOver_left] at h2
      rw [h2, Category.assoc]; simp⟩

private theorem toSchemeHom_toAbelianVarietyHomOfIsogeny {W₁ W₂ : WeierstrassCurve K}
    [W₁.IsElliptic] [W₂.IsElliptic] (φ : TauCeti.Isogeny W₁.toAffine W₂.toAffine) :
    AbelianVariety.Hom.toSchemeHom (toAbelianVarietyHomOfIsogeny φ) =
      eqToHom W₁.toAbelianVariety_toScheme ≫ φ.toProjModelHom.hom ≫
        eqToHom W₂.toAbelianVariety_toScheme.symm := by
  simp [toAbelianVarietyHomOfIsogeny, AbelianVariety.Hom.toSchemeHom]

private theorem isIsogeny_toAbelianVarietyHomOfIsogeny {W₁ W₂ : WeierstrassCurve K}
    [W₁.IsElliptic] [W₂.IsElliptic] (φ : TauCeti.Isogeny W₁.toAffine W₂.toAffine) :
    AbelianVariety.IsIsogeny (toAbelianVarietyHomOfIsogeny φ) := by
  rw [PaperLib.AlgebraicGeometry.AbelianVariety.isIsogeny_iff_isFinite_and_dim_eq,
    toSchemeHom_toAbelianVarietyHomOfIsogeny, W₁.dim_toAbelianVariety, W₂.dim_toAbelianVariety]
  have : IsFinite φ.toProjModelHom.hom :=
    PaperLib.AlgebraicGeometry.Curves.Hom.isFinite_hom φ.toProjModelHom
  exact ⟨inferInstance, rfl⟩

private theorem degree_toAbelianVarietyHomOfIsogeny {W₁ W₂ : WeierstrassCurve K}
    [W₁.IsElliptic] [W₂.IsElliptic] (φ : TauCeti.Isogeny W₁.toAffine W₂.toAffine) :
    PaperLib.AlgebraicGeometry.AbelianVariety.degree (toAbelianVarietyHomOfIsogeny φ) =
      φ.degree := by
  have hf := isIsogeny_toAbelianVarietyHomOfIsogeny φ
  rw [PaperLib.AlgebraicGeometry.AbelianVariety.IsIsogeny.degree_eq_finrank_functionField hf,
    TauCeti.Isogeny.degree_def]
  let g := AbelianVariety.Hom.toSchemeHom (toAbelianVarietyHomOfIsogeny φ)
  have : IsDominant g := PaperLib.AlgebraicGeometry.AbelianVariety.IsIsogeny.isDominant hf
  let isoFF (W : WeierstrassCurve K) [W.IsElliptic] :
      W.toAbelianVariety.toScheme.functionField ≅ W.projModel.functionField :=
    ⟨Scheme.Hom.functionFieldMap (eqToHom W.toAbelianVariety_toScheme.symm),
      Scheme.Hom.functionFieldMap (eqToHom W.toAbelianVariety_toScheme),
      by rw [← Scheme.Hom.functionFieldMap_comp]; simp,
      by rw [← Scheme.Hom.functionFieldMap_comp]; simp⟩
  let e₁ := (isoFF W₁).commRingCatIsoToRingEquiv.trans W₁.projModelFunctionFieldEquiv
  let e₂ := (isoFF W₂).commRingCatIsoToRingEquiv.trans W₂.projModelFunctionFieldEquiv
  have he₁_comp : ∀ x : W₂.toAffine.FunctionField,
      e₁ (g.functionFieldMap.hom (e₂.symm x)) = φ.fieldPullback x := fun x ↦ by
    have hφ : φ.toProjModelHom.hom = eqToHom W₁.toAbelianVariety_toScheme.symm ≫ g ≫
        eqToHom W₂.toAbelianVariety_toScheme := by
      simp [g, toSchemeHom_toAbelianVarietyHomOfIsogeny, Category.assoc]
    have hff := functionFieldMap_congr hφ
    rw [Scheme.Hom.functionFieldMap_comp, Scheme.Hom.functionFieldMap_comp] at hff
    exact (congrArg W₁.projModelFunctionFieldEquiv
      congr(($hff).hom (W₂.projModelFunctionFieldEquiv.symm x)).symm).trans
      (TauCeti.Isogeny.projModelFunctionFieldEquiv_functionFieldMap_toProjModelHom φ x)
  let eSub : g.functionFieldMap.hom.fieldRange ≃+* φ.fieldPullback.fieldRange :=
    { toFun := fun y ↦ ⟨e₁ y.1, let ⟨z, hz⟩ := y.2; ⟨e₂ z, by simp [← hz, ← he₁_comp]⟩⟩
      invFun := fun w ↦ ⟨e₁.symm w.1, let ⟨x, hx⟩ := w.2
        ⟨e₂.symm x, e₁.injective (by rw [he₁_comp, RingEquiv.apply_symm_apply]; exact hx)⟩⟩
      left_inv := fun y ↦ Subtype.ext (e₁.symm_apply_apply y.1)
      right_inv := fun w ↦ Subtype.ext (e₁.apply_symm_apply w.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul e₁ x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add e₁ x.1 y.1) }
  exact Algebra.finrank_eq_of_equiv_equiv eSub e₁ (by ext; rfl)

/-- Map sending `0` to `1` and `ofIsogeny φ` to its induced abelian-variety homomorphism. -/
def toAbelianVarietyHom {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (h : TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine) :
    W₁.toAbelianVariety ⟶ W₂.toAbelianVariety := by
  classical
  exact if hh : h = 0 then 1 else toAbelianVarietyHomOfIsogeny (TauCeti.Isogeny.Hom.toIsogeny hh)

@[simp]
theorem toAbelianVarietyHom_zero (W₁ W₂ : WeierstrassCurve K) [W₁.IsElliptic] [W₂.IsElliptic] :
    toAbelianVarietyHom (0 : TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine) = 1 := by
  simp [toAbelianVarietyHom]

private theorem toAbelianVarietyHom_ofIsogeny {W₁ W₂ : WeierstrassCurve K}
    [W₁.IsElliptic] [W₂.IsElliptic] (φ : TauCeti.Isogeny W₁.toAffine W₂.toAffine) :
    toAbelianVarietyHom (TauCeti.Isogeny.Hom.ofIsogeny φ) = toAbelianVarietyHomOfIsogeny φ := by
  simp [toAbelianVarietyHom]

@[simp]
theorem toAbelianVarietyHom_id (W : WeierstrassCurve K) [W.IsElliptic] :
    toAbelianVarietyHom (TauCeti.Isogeny.Hom.id W.toAffine) = 𝟙 W.toAbelianVariety := by
  rw [TauCeti.Isogeny.Hom.id_def, toAbelianVarietyHom_ofIsogeny]
  apply AbelianVariety.Hom.ext; simp [toSchemeHom_toAbelianVarietyHomOfIsogeny]

@[simp]
theorem toAbelianVarietyHom_comp {W₁ W₂ W₃ : WeierstrassCurve K}
    [W₁.IsElliptic] [W₂.IsElliptic] [W₃.IsElliptic]
    (g : TauCeti.Isogeny.Hom W₂.toAffine W₃.toAffine)
    (f : TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine) :
    toAbelianVarietyHom (g.comp f) = toAbelianVarietyHom f ≫ toAbelianVarietyHom g := by
  rcases TauCeti.Isogeny.Hom.eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · simp
  rcases TauCeti.Isogeny.Hom.eq_zero_or_exists_ofIsogeny g with rfl | ⟨ψ, rfl⟩
  · simp
  rw [TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny, toAbelianVarietyHom_ofIsogeny,
    toAbelianVarietyHom_ofIsogeny, toAbelianVarietyHom_ofIsogeny]
  apply AbelianVariety.Hom.ext
  simp [toSchemeHom_toAbelianVarietyHomOfIsogeny, AbelianVariety.Hom.toSchemeHom_comp,
    Category.assoc]

/-- `toAbelianVarietyHom` is a bijection onto `W₁.toAbelianVariety ⟶ W₂.toAbelianVariety`. -/
theorem toAbelianVarietyHom_bijective (W₁ W₂ : WeierstrassCurve K)
    [W₁.IsElliptic] [W₂.IsElliptic] :
    Function.Bijective (toAbelianVarietyHom (W₁ := W₁) (W₂ := W₂)) := by
  constructor
  · intro f₁ f₂ h
    rcases TauCeti.Isogeny.Hom.eq_zero_or_exists_ofIsogeny f₁ with rfl | ⟨φ₁, rfl⟩
    · rcases TauCeti.Isogeny.Hom.eq_zero_or_exists_ofIsogeny f₂ with rfl | ⟨φ₂, rfl⟩
      · rfl
      · rw [toAbelianVarietyHom_zero, toAbelianVarietyHom_ofIsogeny] at h
        exact absurd (h ▸ isIsogeny_toAbelianVarietyHomOfIsogeny φ₂) (not_isIsogeny_one W₁ W₂)
    · rcases TauCeti.Isogeny.Hom.eq_zero_or_exists_ofIsogeny f₂ with rfl | ⟨φ₂, rfl⟩
      · rw [toAbelianVarietyHom_ofIsogeny, toAbelianVarietyHom_zero] at h
        exact absurd (h ▸ isIsogeny_toAbelianVarietyHomOfIsogeny φ₁) (not_isIsogeny_one W₁ W₂)
      · rw [toAbelianVarietyHom_ofIsogeny, toAbelianVarietyHom_ofIsogeny] at h
        have hsch := congrArg AbelianVariety.Hom.toSchemeHom h
        rw [toSchemeHom_toAbelianVarietyHomOfIsogeny,
          toSchemeHom_toAbelianVarietyHomOfIsogeny] at hsch
        have hproj : φ₁.toProjModelHom.hom = φ₂.toProjModelHom.hom := by
          simpa [Category.assoc] using congrArg (fun u ↦ eqToHom W₁.toAbelianVariety_toScheme.symm ≫
            u ≫ eqToHom W₂.toAbelianVariety_toScheme) hsch
        exact congrArg TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.equivProjModelHom.injective
          (Subtype.ext (RegularProperCurveCat.Hom.ext (by simpa using hproj))))
  · intro u
    rcases isIsogeny_or_eq_one u with hu | rfl
    · have : IsDominant (AbelianVariety.Hom.toSchemeHom u) :=
        PaperLib.AlgebraicGeometry.AbelianVariety.IsIsogeny.isDominant hu
      let g_curve := toProjModelCurveHom u
      have hzero : W₁.projModelZero ≫ g_curve.hom = W₂.projModelZero := by
        have h1 := congrArg Over.Hom.left (AbelianVariety.Hom.one_hom u)
        have hz1 := congrArg Over.Hom.left W₁.toAbelianVariety_one.symm
        have hz2 := congrArg Over.Hom.left W₂.toAbelianVariety_one.symm
        simp only [Over.comp_left, one_projModelOver_left] at h1 hz1 hz2
        have hz1' : W₁.projModelZero ≫ eqToHom W₁.toAbelianVariety_toScheme.symm =
            η[W₁.toAbelianVariety.toOver].left := by rw [hz1, Category.assoc]; simp
        dsimp [g_curve, toProjModelCurveHom, AbelianVariety.Hom.toSchemeHom]
        rw [← Category.assoc, ← Category.assoc, hz1', h1, hz2]; simp
      let φ := TauCeti.Isogeny.equivProjModelHom.symm ⟨g_curve, hzero⟩
      refine ⟨TauCeti.Isogeny.Hom.ofIsogeny φ, ?_⟩
      rw [toAbelianVarietyHom_ofIsogeny]
      apply AbelianVariety.Hom.ext
      have hφ : φ.toProjModelHom = g_curve :=
        (TauCeti.Isogeny.coe_equivProjModelHom_apply φ).symm.trans (congrArg Subtype.val
          (TauCeti.Isogeny.equivProjModelHom.apply_symm_apply ⟨g_curve, hzero⟩))
      rw [toSchemeHom_toAbelianVarietyHomOfIsogeny, hφ]
      dsimp [g_curve, toProjModelCurveHom]; simp [Category.assoc]
    · exact ⟨0, toAbelianVarietyHom_zero W₁ W₂⟩

/-- `toAbelianVarietyHom f = 1` if and only if `f = 0`. -/
theorem toAbelianVarietyHom_eq_one_iff {W₁ W₂ : WeierstrassCurve K}
    [W₁.IsElliptic] [W₂.IsElliptic] (f : TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine) :
    toAbelianVarietyHom f = 1 ↔ f = 0 :=
  ⟨fun h ↦ (toAbelianVarietyHom_bijective W₁ W₂).injective
      (h.trans (toAbelianVarietyHom_zero W₁ W₂).symm),
    fun h ↦ h ▸ toAbelianVarietyHom_zero W₁ W₂⟩

/-- `toAbelianVarietyHom` carries addition of elliptic-curve morphisms to the pointwise group law
on abelian-variety homomorphisms. -/
theorem toAbelianVarietyHom_add {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (f g : TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine) :
    toAbelianVarietyHom (f + g) = toAbelianVarietyHom f * toAbelianVarietyHom g := by
  classical
  let L := W₁.toAffine.FunctionField
  let ιK := algebraMap K L
  let η₁ : Spec (.of L) ⟶ W₁.projModel :=
    Spec.map (CommRingCat.ofHom (W₁.projModelFunctionFieldEquiv :
        W₁.projModel.functionField →+* L)) ≫
      W₁.projModel.fromSpecStalk (genericPoint W₁.projModel)
  have hη₁_over : η₁ ≫ W₁.projModelOver = Spec.map (CommRingCat.ofHom ιK) := by
    rw [show η₁ = _ from W₁.SpecMap_projModelFunctionFieldEquiv_fromSpecStalk,
      W₁.projModelPoint_projModelOver]
  let T_L : Over (Spec (.of L)) := 𝟙_ (Over (Spec (.of L)))
  let T_K : Over (Spec (.of K)) := (Over.map (Spec.map (CommRingCat.ofHom ιK))).obj T_L
  let p₁ : T_K ⟶ W₁.toAbelianVariety.toOver :=
    Over.homMk (T_L.hom ≫ η₁ ≫ eqToHom W₁.toAbelianVariety_toScheme.symm) (by
      have h1 : eqToHom W₁.toAbelianVariety_toScheme.symm ≫ W₁.toAbelianVariety.toOver.hom =
          W₁.projModelOver := by simpa using (eqToHom W₁.toAbelianVariety_toOver.symm).w
      dsimp [T_K]; rw [Category.assoc, Category.assoc, h1, hη₁_over])
  let evalHom : (W₁.toAbelianVariety ⟶ W₂.toAbelianVariety) →*
      Multiplicative ((W₂.map ιK).toAffine.Point) :=
    { toFun := fun u ↦ (W₂.map ιK).projModelPointsMulEquiv
        (((AbelianVariety.baseChangePointMulEquiv W₂.toAbelianVariety L T_L).symm
            (p₁ ≫ AbelianVariety.Hom.toOverHom u)) ≫
          AbelianVariety.Hom.toOverHom (W₂.toAbelianVarietyBaseChangeIso L).inv ≫
          eqToHom (W₂.map ιK).toAbelianVariety_toOver)
      map_one' := by
        simp only [AbelianVariety.Hom.toOverHom_one, MonObj.comp_one, map_one, MonObj.one_comp]
      map_mul' := fun u v ↦ by
        simp only [AbelianVariety.Hom.toOverHom_mul, MonObj.comp_mul, map_mul, MonObj.mul_comp] }
  have heval_inj : Function.Injective evalHom := fun u v huv ↦ by
    have hpt := (W₂.map ιK).projModelPointsMulEquiv.injective huv
    have : IsIso (AbelianVariety.Hom.toOverHom (W₂.toAbelianVarietyBaseChangeIso L).inv) := by
      rw [← AbelianVariety.isoToOver_inv]; infer_instance
    have hover_eq :=
      (AbelianVariety.baseChangePointMulEquiv W₂.toAbelianVariety L T_L).symm.injective
        ((cancel_mono _).mp hpt)
    have hleft := congrArg Over.Hom.left hover_eq
    simp only [Over.comp_left, p₁, Over.homMk_left, Category.assoc] at hleft
    have : IsIso (Spec.map (CommRingCat.ofHom (W₁.projModelFunctionFieldEquiv :
        W₁.projModel.functionField →+* L))) :=
      inferInstanceAs (IsIso (Spec.map W₁.projModelFunctionFieldEquiv.toCommRingCatIso.hom))
    have : IsIso T_L.hom := by dsimp [T_L]; infer_instance
    have : IsDominant η₁ := by dsimp [η₁]; infer_instance
    exact AbelianVariety.Hom.ext (ext_of_isDominant_of_isSeparated
      W₂.toAbelianVariety.toOver.hom
      ((AbelianVariety.Hom.toOverHom u).w.trans (AbelianVariety.Hom.toOverHom v).w.symm)
      (T_L.hom ≫ η₁ ≫ eqToHom W₁.toAbelianVariety_toScheme.symm) hleft)
  have heval_hom : ∀ h : TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine,
      evalHom (toAbelianVarietyHom h) =
        Multiplicative.ofAdd (h.tautologicalPoint : (W₂.map ιK).toAffine.Point) := fun h ↦ by
    rcases TauCeti.Isogeny.Hom.eq_zero_or_exists_ofIsogeny h with rfl | ⟨φ, rfl⟩
    · rw [toAbelianVarietyHom_zero, map_one, TauCeti.Isogeny.Hom.tautologicalPoint_zero]; rfl
    · rw [toAbelianVarietyHom_ofIsogeny, TauCeti.Isogeny.Hom.tautologicalPoint_ofIsogeny]
      let P_φ : Fin 3 → L :=
        ![φ.fieldPullback (Affine.genericX W₂.toAffine),
          φ.fieldPullback (Affine.genericY W₂.toAffine), 1]
      have hgen : (W₂.toProjective.map (algebraMap K W₂.toAffine.FunctionField)).Equation
          ![Affine.genericX W₂.toAffine, Affine.genericY W₂.toAffine, 1] :=
        (Projective.equation_some _ _).mpr (Affine.equation_genericX_genericY W₂.toAffine)
      have hP_φ : ((W₂.map ιK).toProjective.map (RingHom.id L)).Equation P_φ := by
        rw [show (W₂.map ιK).toProjective.map (RingHom.id L) =
          (W₂.toProjective.map (algebraMap K W₂.toAffine.FunctionField)).map
            φ.fieldPullback.toRingHom by
          ext <;> (simp [ιK]; rfl)]
        convert hgen.map φ.fieldPullback.toRingHom using 1
        ext j; fin_cases j <;> simp [P_φ]
      have hi_φ : IsUnit (P_φ 2) := by simp [P_φ]
      let sec_φ : Spec (.of L) ⟶ (W₂.map ιK).projModel :=
        (W₂.map ιK).projModelPoint (RingHom.id L) hP_φ hi_φ
      have hsec_bc : sec_φ ≫ W₂.projModelBaseChange ιK = η₁ ≫ φ.toProjModelHom.hom := by
        have hff : Spec.map (CommRingCat.ofHom (W₁.projModelFunctionFieldEquiv :
              W₁.projModel.functionField →+* L)) ≫
            Spec.map φ.toProjModelHom.hom.functionFieldMap =
            Spec.map (CommRingCat.ofHom φ.fieldPullback.toRingHom) ≫
              Spec.map (CommRingCat.ofHom (W₂.projModelFunctionFieldEquiv :
                W₂.projModel.functionField →+* _)) := by
          rw [← Spec.map_comp, ← Spec.map_comp]; congr 1; ext z
          simpa using TauCeti.Isogeny.projModelFunctionFieldEquiv_functionFieldMap_toProjModelHom
            φ (W₂.projModelFunctionFieldEquiv z)
        calc sec_φ ≫ W₂.projModelBaseChange ιK
            = W₂.projModelPoint ((RingHom.id L).comp ιK)
                (by simpa only [← _root_.WeierstrassCurve.map_map] using hP_φ) hi_φ :=
              W₂.projModelPoint_projModelBaseChange ιK hi_φ
          _ = Spec.map (CommRingCat.ofHom φ.fieldPullback.toRingHom) ≫
                W₂.projModelPoint (algebraMap K W₂.toAffine.FunctionField) hgen
                  (i := 2) (show IsUnit (![Affine.genericX W₂.toAffine,
                    Affine.genericY W₂.toAffine, 1] 2) by simp) := by
              have hi_gen : IsUnit (![Affine.genericX W₂.toAffine,
                  Affine.genericY W₂.toAffine, 1] 2) := by simp
              conv_rhs => rw [W₂.SpecMap_projModelPoint φ.fieldPullback.toRingHom hi_gen]
              exact (W₂.projModelPoint_eq_projModelPoint_iff_of_apply_eq (i := 2)
                (by simp [P_φ])).mpr ⟨by ext r; exact (φ.fieldPullback.commutes r).symm,
                  by ext j; fin_cases j <;> simp [P_φ]⟩
          _ = η₁ ≫ φ.toProjModelHom.hom := by
              rw [← W₂.SpecMap_projModelFunctionFieldEquiv_fromSpecStalk, ← Category.assoc,
                ← hff, Category.assoc, Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk,
                ← Category.assoc]
      let pt_L : T_L ⟶ Over.mk (W₂.map ιK).projModelOver :=
        ((AbelianVariety.baseChangePointMulEquiv W₂.toAbelianVariety L T_L).symm
          (p₁ ≫ AbelianVariety.Hom.toOverHom (toAbelianVarietyHomOfIsogeny φ))) ≫
          AbelianVariety.Hom.toOverHom (W₂.toAbelianVarietyBaseChangeIso L).inv ≫
          eqToHom (W₂.map ιK).toAbelianVariety_toOver
      have hpt_L : pt_L.left = T_L.hom ≫ sec_φ := by
        refine (W₂.isPullback_projModelBaseChange ιK).hom_ext ?_ (pt_L.w.trans
          (by rw [Category.assoc, (W₂.map ιK).projModelPoint_projModelOver, CommRingCat.ofHom_id,
            Spec.map_id, Category.comp_id]))
        have hiso := congrArg (fun e ↦ e.inv.left) (W₂.isoToOver_toAbelianVarietyBaseChangeIso L)
        simp only [AbelianVariety.isoToOver_inv, Iso.trans_inv, Functor.mapIso_inv,
          eqToIso.inv, Over.comp_left, Category.assoc] at hiso
        have hbc_inv : (W₂.projModelOverBaseChangeIso ιK).inv.left ≫ W₂.projModelBaseChange ιK =
            pullback.fst W₂.projModelOver (Spec.map (CommRingCat.ofHom ιK)) := by
          rw [← W₂.projModelOverBaseChangeIso_hom_left_fst ιK, ← Category.assoc,
            ← Over.comp_left, (W₂.projModelOverBaseChangeIso ιK).inv_hom_id, Over.id_left,
            Category.id_comp]
        have hinv_bc :
            (AbelianVariety.Hom.toOverHom (W₂.toAbelianVarietyBaseChangeIso L).inv ≫
              eqToHom (W₂.map ιK).toAbelianVariety_toOver).left ≫ W₂.projModelBaseChange ιK =
            (eqToHom (AbelianVariety.baseChange_toOver W₂.toAbelianVariety L)).left ≫
              pullback.fst W₂.toAbelianVariety.toOver.hom (Spec.map (CommRingCat.ofHom ιK)) ≫
              eqToHom W₂.toAbelianVariety_toScheme := by
          rw [Over.comp_left, Category.assoc, hiso]
          dsimp [ιK] at hbc_inv ⊢
          simp [Over.eqToHom_left, Over.pullback_map_left, Category.assoc, hbc_inv]
        have hsymm := AbelianVariety.baseChangePointMulEquiv_apply_left W₂.toAbelianVariety L T_L
          ((AbelianVariety.baseChangePointMulEquiv W₂.toAbelianVariety L T_L).symm
            (p₁ ≫ AbelianVariety.Hom.toOverHom (toAbelianVarietyHomOfIsogeny φ)))
        rw [MulEquiv.apply_symm_apply] at hsymm
        change (((AbelianVariety.baseChangePointMulEquiv W₂.toAbelianVariety L T_L).symm
            (p₁ ≫ AbelianVariety.Hom.toOverHom (toAbelianVarietyHomOfIsogeny φ))) ≫
            (AbelianVariety.Hom.toOverHom (W₂.toAbelianVarietyBaseChangeIso L).inv ≫
              eqToHom (W₂.map ιK).toAbelianVariety_toOver)).left ≫
            W₂.projModelBaseChange ιK = _
        rw [Over.comp_left, Category.assoc, hinv_bc, ← Category.assoc,
          ← Over.comp_left, ← Category.assoc, ← hsymm]
        have hto := toSchemeHom_toAbelianVarietyHomOfIsogeny φ
        dsimp [AbelianVariety.Hom.toSchemeHom] at hto
        simp [p₁, hto, Category.assoc, hsec_bc]
      apply Multiplicative.toAdd.injective
      change ((W₂.map ιK).projModelPointsMulEquiv pt_L).toAdd =
        (φ.pullback.tautologicalPoint : (W₂.map ιK).toAffine.Point)
      rw [(W₂.map ιK).toAdd_projModelPointsMulEquiv pt_L]
      have hpt_sub : (⟨pt_L.left, pt_L.w⟩ :
          {s : Spec (.of L) ⟶ (W₂.map ιK).projModel // s ≫ (W₂.map ιK).projModelOver = 𝟙 _}) =
          ⟨sec_φ, by simp [sec_φ]⟩ :=
        Subtype.ext (by simpa [show T_L.hom = 𝟙 _ from rfl] using hpt_L)
      rw [hpt_sub, (W₂.map ιK).projModelPointsEquiv_projModelPoint hP_φ hi_φ]
      have hP_eq : P_φ = ![P_φ 0, P_φ 1, 1] := by ext j; fin_cases j <;> simp [P_φ]
      have hns_proj : (W₂.map ιK).toProjective.NonsingularLift ⟦![P_φ 0, P_φ 1, 1]⟧ :=
        hP_eq ▸ Projective.unimodularLift_iff_nonsingularLift.mp
          ((Projective.unimodularLift_iff P_φ).mpr
            ⟨by simpa only [_root_.WeierstrassCurve.map_id] using hP_φ, hi_φ.isUnimodular_pi⟩)
      have hns : (W₂.map ιK).toAffine.Nonsingular (P_φ 0) (P_φ 1) :=
        (Projective.nonsingular_some (W' := (W₂.map ιK).toProjective) (P_φ 0) (P_φ 1)).mp hns_proj
      rw [show Projective.Point.toAffine (W₂.map ιK).toProjective P_φ =
        Affine.Point.some (P_φ 0) (P_φ 1) hns by
          conv_lhs => rw [hP_eq]
          exact Projective.Point.toAffine_some hns_proj]
      change Affine.Point.some (P_φ 0) (P_φ 1)
          (show (W₂.toAffine.baseChange L).toAffine.Nonsingular (P_φ 0) (P_φ 1) from hns) =
        φ.pullback.tautologicalPoint
      rw [TauCeti.Isogeny.tautologicalPoint_eq_map_genericPoint,
        Affine.genericPoint_eq_some, Affine.Point.map_some]
      rfl
  exact heval_inj (by rw [map_mul, heval_hom, heval_hom, heval_hom,
    TauCeti.Isogeny.Hom.tautologicalPoint_add]; rfl)

/-- Canonical multiplicative isomorphism between `Multiplicative (Hom W₁.toAffine W₂.toAffine)`
and `W₁.toAbelianVariety ⟶ W₂.toAbelianVariety`. -/
def toAbelianVarietyHomMulEquiv (W₁ W₂ : WeierstrassCurve K) [W₁.IsElliptic] [W₂.IsElliptic] :
    Multiplicative (TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine) ≃*
      (W₁.toAbelianVariety ⟶ W₂.toAbelianVariety) :=
  { Equiv.ofBijective (fun f : Multiplicative (TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine) ↦
      toAbelianVarietyHom f.toAdd)
      ((toAbelianVarietyHom_bijective W₁ W₂).comp Multiplicative.toAdd.bijective) with
    map_mul' := fun f g ↦ toAbelianVarietyHom_add f.toAdd g.toAdd }

@[simp]
theorem toAbelianVarietyHomMulEquiv_apply (W₁ W₂ : WeierstrassCurve K)
    [W₁.IsElliptic] [W₂.IsElliptic]
    (f : Multiplicative (TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine)) :
    toAbelianVarietyHomMulEquiv W₁ W₂ f = toAbelianVarietyHom f.toAdd := (rfl)

@[simp]
theorem toAbelianVarietyHom_toAdd_toAbelianVarietyHomMulEquiv_symm (W₁ W₂ : WeierstrassCurve K)
    [W₁.IsElliptic] [W₂.IsElliptic] (u : W₁.toAbelianVariety ⟶ W₂.toAbelianVariety) :
    toAbelianVarietyHom ((toAbelianVarietyHomMulEquiv W₁ W₂).symm u).toAdd = u :=
  (toAbelianVarietyHomMulEquiv W₁ W₂).apply_symm_apply u

/-- Canonical additive group isomorphism between
`Additive (W₁.toAbelianVariety ⟶ W₂.toAbelianVariety)` and `Hom W₁.toAffine W₂.toAffine`. -/
def toAbelianVarietyHomAddEquiv (W₁ W₂ : WeierstrassCurve K) [W₁.IsElliptic] [W₂.IsElliptic] :
    Additive (W₁.toAbelianVariety ⟶ W₂.toAbelianVariety) ≃+
      TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine :=
  (toAbelianVarietyHomMulEquiv W₁ W₂).symm.toAdditive

/-- Evaluation formula for `toAbelianVarietyHomAddEquiv`. -/
theorem toAbelianVarietyHomAddEquiv_apply (W₁ W₂ : WeierstrassCurve K)
    [W₁.IsElliptic] [W₂.IsElliptic]
    (u : Additive (W₁.toAbelianVariety ⟶ W₂.toAbelianVariety)) :
    toAbelianVarietyHomAddEquiv W₁ W₂ u =
      ((toAbelianVarietyHomMulEquiv W₁ W₂).symm (Additive.toMul u)).toAdd := (rfl)

@[simp]
theorem toAbelianVarietyHomAddEquiv_symm_apply (W₁ W₂ : WeierstrassCurve K)
    [W₁.IsElliptic] [W₂.IsElliptic] (f : TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine) :
    (toAbelianVarietyHomAddEquiv W₁ W₂).symm f = Additive.ofMul (toAbelianVarietyHom f) := (rfl)

@[simp]
theorem toAbelianVarietyHom_toAbelianVarietyHomAddEquiv (W₁ W₂ : WeierstrassCurve K)
    [W₁.IsElliptic] [W₂.IsElliptic]
    (u : Additive (W₁.toAbelianVariety ⟶ W₂.toAbelianVariety)) :
    toAbelianVarietyHom (toAbelianVarietyHomAddEquiv W₁ W₂ u) = Additive.toMul u :=
  (toAbelianVarietyHomMulEquiv W₁ W₂).apply_symm_apply (Additive.toMul u)

@[simp]
theorem toAbelianVarietyHomAddEquiv_ofMul_toAbelianVarietyHom (W₁ W₂ : WeierstrassCurve K)
    [W₁.IsElliptic] [W₂.IsElliptic] (f : TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine) :
    toAbelianVarietyHomAddEquiv W₁ W₂ (Additive.ofMul (toAbelianVarietyHom f)) = f :=
  (toAbelianVarietyHomAddEquiv W₁ W₂).apply_symm_apply f

/-- Canonical ring isomorphism between `AbelianVariety.End W.toAbelianVariety` and
`TauCeti.Isogeny.Hom W.toAffine W.toAffine`. -/
def toAbelianVarietyEndRingEquiv (W : WeierstrassCurve K) [W.IsElliptic] :
    AbelianVariety.End W.toAbelianVariety ≃+* TauCeti.Isogeny.Hom W.toAffine W.toAffine :=
  RingEquiv.symm
    { toFun := fun f ↦ AbelianVariety.End.ofHom (toAbelianVarietyHom f)
      invFun := fun x ↦ toAbelianVarietyHomAddEquiv W W (Additive.ofMul x.toHom)
      left_inv := fun f ↦ by simp
      right_inv := fun x ↦ by ext; simp
      map_mul' := fun f g ↦ by ext; simp [TauCeti.Isogeny.Hom.mul_def]
      map_add' := fun f g ↦ by ext; simp [toAbelianVarietyHom_add] }

/-- Evaluation formula for `toAbelianVarietyEndRingEquiv`. -/
theorem toAbelianVarietyEndRingEquiv_apply (W : WeierstrassCurve K) [W.IsElliptic]
    (x : AbelianVariety.End W.toAbelianVariety) :
    toAbelianVarietyEndRingEquiv W x =
      toAbelianVarietyHomAddEquiv W W (Additive.ofMul x.toHom) := (rfl)

@[simp]
theorem toAbelianVarietyEndRingEquiv_symm_apply (W : WeierstrassCurve K) [W.IsElliptic]
    (f : TauCeti.Isogeny.Hom W.toAffine W.toAffine) :
    (toAbelianVarietyEndRingEquiv W).symm f = AbelianVariety.End.ofHom (toAbelianVarietyHom f) :=
  (rfl)

@[simp]
theorem toAbelianVarietyEndRingEquiv_ofHom (W : WeierstrassCurve K) [W.IsElliptic]
    (u : W.toAbelianVariety ⟶ W.toAbelianVariety) :
    toAbelianVarietyEndRingEquiv W (AbelianVariety.End.ofHom u) =
      toAbelianVarietyHomAddEquiv W W (Additive.ofMul u) := by
  simp [toAbelianVarietyEndRingEquiv]

/-- `f : W₁.toAbelianVariety ⟶ W₂.toAbelianVariety` is an isogeny iff its corresponding curve
morphism is nonzero. -/
theorem isIsogeny_iff_toAbelianVarietyHomAddEquiv_ne_zero {W₁ W₂ : WeierstrassCurve K}
    [W₁.IsElliptic] [W₂.IsElliptic] (f : W₁.toAbelianVariety ⟶ W₂.toAbelianVariety) :
    AbelianVariety.IsIsogeny f ↔
      toAbelianVarietyHomAddEquiv W₁ W₂ (Additive.ofMul f) ≠ 0 := by
  rw [isIsogeny_iff_ne_one]
  refine not_congr ⟨fun h ↦ h ▸ (toAbelianVarietyHomAddEquiv W₁ W₂).map_zero, fun h ↦ ?_⟩
  simpa using congrArg (toAbelianVarietyHom (W₁ := W₁) (W₂ := W₂)) h

/-- For every isogeny `f : W₁.toAbelianVariety ⟶ W₂.toAbelianVariety`, its abelian-variety degree
agrees with the elliptic-curve morphism degree of its image under `toAbelianVarietyHomAddEquiv`. -/
theorem degree_eq_hom_degree {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    {f : W₁.toAbelianVariety ⟶ W₂.toAbelianVariety} (hf : AbelianVariety.IsIsogeny f) :
    PaperLib.AlgebraicGeometry.AbelianVariety.degree f =
      (toAbelianVarietyHomAddEquiv W₁ W₂ (Additive.ofMul f)).degree := by
  set h := toAbelianVarietyHomAddEquiv W₁ W₂ (Additive.ofMul f)
  obtain ⟨φ, hφ⟩ := (TauCeti.Isogeny.Hom.eq_zero_or_exists_ofIsogeny h).resolve_left
    ((isIsogeny_iff_toAbelianVarietyHomAddEquiv_ne_zero f).mp hf)
  have hf_eq : toAbelianVarietyHom h = f :=
    toAbelianVarietyHom_toAbelianVarietyHomAddEquiv W₁ W₂ (Additive.ofMul f)
  rw [← hf_eq, hφ, toAbelianVarietyHom_ofIsogeny, TauCeti.Isogeny.Hom.degree_ofIsogeny,
    degree_toAbelianVarietyHomOfIsogeny]

end AbelianVarietyBridge

/-! ### Section 2: Rational endomorphism algebras, torsion divisibility & ordinary sharpness -/

section BaseCasesAndSharpness

/-- The rational endomorphism algebra `ℚ ⊗[ℤ] End(W)` of an elliptic curve `W`. -/
abbrev ratEnd {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] : Type u :=
  ℚ ⊗[ℤ] TauCeti.Isogeny.Hom W.toAffine W.toAffine

/-- The integral endomorphism subalgebra inside `ratEnd W` spanned by `1 ⊗ₜ φ`. -/
def intEndOrder {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] :
    Subalgebra ℤ (ratEnd W) :=
  (Algebra.TensorProduct.includeRight :
    TauCeti.Isogeny.Hom W.toAffine W.toAffine →ₐ[ℤ] ratEnd W).range

/-- Unfolding equation for the integral endomorphism subalgebra `intEndOrder W`. -/
theorem intEndOrder_def {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] :
    intEndOrder W = (Algebra.TensorProduct.includeRight :
      TauCeti.Isogeny.Hom W.toAffine W.toAffine →ₐ[ℤ] ratEnd W).range := (rfl)

/-- Membership characterization for `intEndOrder W` as the image of `φ ↦ (1 : ℚ) ⊗ₜ[ℤ] φ`. -/
@[grind =]
theorem mem_intEndOrder_iff {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]
    (x : ratEnd W) :
    x ∈ intEndOrder W ↔
      ∃ φ : TauCeti.Isogeny.Hom W.toAffine W.toAffine, (1 : ℚ) ⊗ₜ[ℤ] φ = x := (Iff.rfl)

/-- Morphism groups `Hom W₁.toAffine W₂.toAffine` into an elliptic curve are `ℤ`-torsion-free. -/
theorem isTorsionFree_hom {K : Type u} [Field K] (W₁ W₂ : WeierstrassCurve K)
    [W₂.IsElliptic] :
    Module.IsTorsionFree ℤ (TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine) := by
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro n f hnf
  by_cases hn : n = 0
  · exact Or.inl hn
  · right
    have hdeg := congrArg TauCeti.Isogeny.Hom.degree hnf
    rw [TauCeti.Isogeny.Hom.degree_zsmul, TauCeti.Isogeny.Hom.degree_zero, mul_eq_zero,
      sq_eq_zero_iff, Int.natAbs_eq_zero] at hdeg
    exact (TauCeti.Isogeny.Hom.degree_eq_zero_iff f).mp (hdeg.resolve_left hn)

/-- The canonical map `φ ↦ (1 : ℚ) ⊗ₜ[ℤ] φ` on `Hom W₁.toAffine W₂.toAffine` is injective. -/
theorem tmul_one_hom_injective {K : Type u} [Field K] (W₁ W₂ : WeierstrassCurve K)
    [W₂.IsElliptic] :
    Function.Injective (fun φ : TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine ↦
      ((1 : ℚ) ⊗ₜ[ℤ] φ : ℚ ⊗[ℤ] TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine)) := by
  let _ := isTorsionFree_hom W₁ W₂
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap
    (M := TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine) (Algebra.linearMap ℤ ℚ)
    (RingHom.injective_int (algebraMap ℤ ℚ))
  exact fun f g h ↦ (TensorProduct.lid ℤ _).symm.injective (hinj (by simpa using h))

/-- Canonical ring isomorphism between `Hom W.toAffine W.toAffine` and `intEndOrder W`. -/
def homRingEquivIntEndOrder {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] :
    TauCeti.Isogeny.Hom W.toAffine W.toAffine ≃+* intEndOrder W where
  toEquiv := Equiv.ofBijective
    (fun φ : TauCeti.Isogeny.Hom W.toAffine W.toAffine ↦
      (⟨(1 : ℚ) ⊗ₜ[ℤ] φ, ⟨φ, rfl⟩⟩ : intEndOrder W))
    ⟨fun φ ψ h ↦ tmul_one_hom_injective W W (congrArg Subtype.val h),
      fun ⟨_, φ, hφ⟩ ↦ ⟨φ, Subtype.ext hφ⟩⟩
  map_mul' φ ψ := Subtype.ext (by
    change (1 : ℚ) ⊗ₜ[ℤ] (φ * ψ) = ((1 : ℚ) ⊗ₜ[ℤ] φ) * ((1 : ℚ) ⊗ₜ[ℤ] ψ)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one])
  map_add' φ ψ := Subtype.ext (by
    change (1 : ℚ) ⊗ₜ[ℤ] (φ + ψ) = (1 : ℚ) ⊗ₜ[ℤ] φ + (1 : ℚ) ⊗ₜ[ℤ] ψ
    rw [TensorProduct.tmul_add])

@[simp]
theorem homRingEquivIntEndOrder_apply {K : Type u} [Field K] (W : WeierstrassCurve K)
    [W.IsElliptic] (φ : TauCeti.Isogeny.Hom W.toAffine W.toAffine) :
    ((homRingEquivIntEndOrder W φ : intEndOrder W) : ratEnd W) = (1 : ℚ) ⊗ₜ[ℤ] φ := by
  dsimp [homRingEquivIntEndOrder]
  rfl

/-- Whenever `ratEnd W` is a central simple `ℚ`-algebra of degree `2`, the reduced norm of
`1 ⊗ₜ φ` equals `(φ.degree : ℚ)` for every endomorphism `φ` of `W`. -/
theorem reducedNorm_tmul_eq_degree {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]
    [Algebra.IsCentral ℚ (ratEnd W)] [IsSimpleRing (ratEnd W)] [FiniteDimensional ℚ (ratEnd W)]
    (hdeg : TauCeti.Algebra.deg ℚ (ratEnd W) = 2)
    (φ : TauCeti.Isogeny.Hom W.toAffine W.toAffine) :
    TauCeti.Algebra.reducedNorm ℚ (ratEnd W) ((1 : ℚ) ⊗ₜ[ℤ] φ) = (φ.degree : ℚ) := by
  let ιR : TauCeti.Isogeny.Hom W.toAffine W.toAffine →ₐ[ℤ] ratEnd W :=
    Algebra.TensorProduct.includeRight
  set x : ratEnd W := (1 : ℚ) ⊗ₜ[ℤ] φ
  by_cases hx : x ∈ Set.range (algebraMap ℚ (ratEnd W))
  · obtain ⟨q, hq⟩ := hx
    rw [← hq, TauCeti.Algebra.reducedNorm_algebraMap, hdeg]
    have hden2 : (q.den : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_pos.mpr q.pos).ne'
    have hq_eq : (q.den : ℚ) * q = q.num := Rat.den_mul_eq_num q
    have hsmul : (q.den : ℤ) • φ = q.num • (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine) := by
      apply tmul_one_hom_injective W W
      calc (1 : ℚ) ⊗ₜ[ℤ] ((q.den : ℤ) • φ)
          = (q.den : ℤ) • x := by
            rw [show x = (1 : ℚ) ⊗ₜ[ℤ] φ from rfl, TensorProduct.tmul_smul]
        _ = algebraMap ℚ (ratEnd W) ((q.den : ℚ) * q) := by
            rw [← hq, zsmul_eq_mul, ← map_intCast (algebraMap ℚ (ratEnd W)) (q.den : ℤ),
              ← map_mul, Int.cast_natCast]
        _ = (1 : ℚ) ⊗ₜ[ℤ] (q.num • (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine)) := by
            rw [hq_eq, map_intCast, ← mul_one ((q.num : ℤ) : ratEnd W), ← zsmul_eq_mul,
              Algebra.TensorProduct.one_def, TensorProduct.tmul_smul]
    have hdeg_eq := congrArg TauCeti.Isogeny.Hom.degree hsmul
    rw [TauCeti.Isogeny.Hom.degree_zsmul, TauCeti.Isogeny.Hom.degree_zsmul,
      TauCeti.Isogeny.Hom.one_def, TauCeti.Isogeny.Hom.degree_id, mul_one,
      Int.natAbs_natCast] at hdeg_eq
    have hcast : (q.den : ℚ) ^ 2 * (φ.degree : ℚ) = (q.num : ℚ) ^ 2 := by
      simpa [Nat.cast_mul, Nat.cast_pow, sq_abs] using congrArg (Nat.cast (R := ℚ)) hdeg_eq
    calc q ^ 2 = ((q.den : ℚ) * q) ^ 2 / (q.den : ℚ) ^ 2 := by
          rw [mul_pow, mul_div_cancel_left₀ _ hden2]
      _ = (φ.degree : ℚ) := by rw [hq_eq, ← hcast, mul_div_cancel_left₀ _ hden2]
  · set t : ℤ := QuadraticMap.polar (fun h : TauCeti.Isogeny.Hom W.toAffine W.toAffine ↦
      (h.degree : ℤ)) φ 1
    let P : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C (t : ℚ) * Polynomial.X +
      Polynomial.C (φ.degree : ℚ)
    have hP_monic : P.Monic := by dsimp [P]; monicity!
    have hP_deg : P.natDegree = 2 := by dsimp [P]; compute_degree!
    have hP_aeval : Polynomial.aeval x P = 0 := by
      have hsq := congrArg ιR (TauCeti.Isogeny.Hom.mul_self_eq_polar_smul_sub_degree φ)
      simp only [map_mul, map_sub, map_zsmul, map_one, ιR,
        Algebra.TensorProduct.includeRight_apply] at hsq
      change x * x = t • x - (φ.degree : ℤ) • (1 : ratEnd W) at hsq
      have hx2 : x ^ 2 = algebraMap ℚ (ratEnd W) (t : ℚ) * x -
          algebraMap ℚ (ratEnd W) (φ.degree : ℚ) := by
        rw [sq, hsq, zsmul_eq_mul, zsmul_eq_mul, mul_one,
          ← map_intCast (algebraMap ℚ (ratEnd W)) t,
          ← map_intCast (algebraMap ℚ (ratEnd W)) (φ.degree : ℤ), Int.cast_natCast]
      dsimp [P]
      rw [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        Polynomial.aeval_C, hx2]
      abel
    have hint : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
    have hdvd_min : minpoly ℚ x ∣ P := minpoly.dvd ℚ x hP_aeval
    have hmin_monic : (minpoly ℚ x).Monic := minpoly.monic hint
    have hmin_le : (minpoly ℚ x).natDegree ≤ 2 :=
      hP_deg ▸ Polynomial.natDegree_le_of_dvd hdvd_min hP_monic.ne_zero
    have hmin_pos : 0 < (minpoly ℚ x).natDegree := minpoly.natDegree_pos hint
    have hmin_ne_one : (minpoly ℚ x).natDegree ≠ 1 := fun h1 ↦ by
      have heq := Polynomial.eq_X_add_C_of_natDegree_le_one h1.le
      rw [show (minpoly ℚ x).coeff 1 = 1 from h1 ▸ hmin_monic.leadingCoeff, map_one, one_mul] at heq
      have h0 : Polynomial.aeval x (minpoly ℚ x) = 0 := minpoly.aeval ℚ x
      rw [heq, map_add, Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg,
        ← map_neg] at h0
      exact hx ⟨_, h0.symm⟩
    have hmin_deg : (minpoly ℚ x).natDegree = 2 := by omega
    have hmin_eq : minpoly ℚ x = P :=
      (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmin_monic hP_monic hdvd_min
        (hP_deg.trans hmin_deg.symm).le).symm
    have hred_eq : TauCeti.Algebra.reducedCharpoly ℚ x = P :=
      Polynomial.eq_of_monic_of_dvd_of_natDegree_le hP_monic
        (TauCeti.Algebra.monic_reducedCharpoly ℚ x)
        (hmin_eq ▸ TauCeti.Algebra.minpoly_dvd_reducedCharpoly ℚ x)
        (by rw [TauCeti.Algebra.natDegree_reducedCharpoly, hdeg, hP_deg])
    rw [TauCeti.Algebra.reducedNorm_def, hdeg, hred_eq]
    dsimp [P]; norm_num

/-- For an ordinary elliptic curve `W` in characteristic `p`, `ratEnd W` is commutative. -/
theorem mul_comm_ratEnd_of_isOrdinary {K : Type u} [Field K] {p : ℕ} [ExpChar K p]
    {W : WeierstrassCurve K} [W.IsElliptic] (hW : W.IsOrdinary p) (x y : ratEnd W) :
    x * y = y * x :=
  TensorProduct.inductionOn x
    (fun q f ↦ TensorProduct.inductionOn y
      (fun r g ↦ by
        simp [Algebra.TensorProduct.tmul_mul_tmul, mul_comm q r,
          _root_.WeierstrassCurve.mul_comm_of_isOrdinary hW f g])
      fun y₁ y₂ hy₁ hy₂ ↦ by rw [mul_add, add_mul, hy₁, hy₂])
    fun x₁ x₂ hx₁ hx₂ ↦ by rw [add_mul, mul_add, hx₁, hx₂]

/-- **Hypothesis-sharpness counterexample (standard Lean axioms):** if `W` is an ordinary elliptic
curve in characteristic `p`, then `ratEnd W` cannot be a central `ℚ`-algebra of degree `2`. -/
theorem not_isCentral_ratEnd_of_isOrdinary {K : Type u} [Field K] {p : ℕ} [ExpChar K p]
    {W : WeierstrassCurve K} [W.IsElliptic] (hW : W.IsOrdinary p) :
    ¬ (Algebra.IsCentral ℚ (ratEnd W) ∧ TauCeti.Algebra.deg ℚ (ratEnd W) = 2) := by
  rintro ⟨hCent, hdeg⟩
  have hsurj : Function.Surjective (algebraMap ℚ (ratEnd W)) := fun x ↦
    Algebra.mem_bot.mp (hCent.out (Subalgebra.mem_center_iff.mpr
      fun y ↦ mul_comm_ratEnd_of_isOrdinary hW y x))
  have : Nontrivial (ratEnd W) :=
    ⟨⟨0, (1 : ℚ) ⊗ₜ[ℤ] (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine), fun h ↦
      zero_ne_one (tmul_one_hom_injective W W (by simpa using h))⟩⟩
  let eAlg : ℚ ≃ₐ[ℚ] ratEnd W :=
    AlgEquiv.ofBijective (Algebra.ofId ℚ (ratEnd W)) ⟨RingHom.injective _, hsurj⟩
  have hfin1 : Module.finrank ℚ (ratEnd W) = 1 ^ 2 := by
    rw [← eAlg.toLinearEquiv.finrank_eq, Module.finrank_self, one_pow]
  exact absurd ((TauCeti.Algebra.deg_eq_of_finrank_eq_sq hfin1).symm.trans hdeg) (by decide)

/-- **Base-case torsion divisibility (standard Lean axioms):** over an algebraically closed field
`Ω`, if `(N : Ω) ≠ 0` and `f : Hom W₁.toAffine W₂.toAffine` vanishes on `W₁[N]`, then
`f = (N : ℤ) • g` for some `g`. -/
theorem exists_hom_zsmul_eq_of_torsionLinearMap_eq_zero {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    [DecidableEq Ω] {W₁ W₂ : WeierstrassCurve Ω} [W₁.IsElliptic] [W₂.IsElliptic]
    {N : ℕ} (hN : (N : Ω) ≠ 0) {f : TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine}
    (hf : f.torsionLinearMap N = 0) :
    ∃ g : TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine, f = (N : ℤ) • g := by
  rcases TauCeti.Isogeny.Hom.eq_zero_or_exists_ofIsogeny f with rfl | ⟨ψ, rfl⟩
  · exact ⟨0, (smul_zero _).symm⟩
  let p := ringExpChar Ω
  have : ExpChar Ω p := ringExpChar.expChar Ω
  obtain ⟨r, χ, _, rfl⟩ :=
    TauCeti.Isogeny.exists_isSeparable_comp_iterateRelativeFrobeniusIsogeny_eq p ψ
  let σ := iterateFrobenius Ω p r
  let W₁' : WeierstrassCurve Ω := W₁.map σ
  let Fr := TauCeti.Isogeny.iterateRelativeFrobeniusIsogeny p W₁.toAffine r
  have hN_int : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 ↦ hN (by simp [h0])
  let mulN := TauCeti.Isogeny.mulByIntIsogenyOfNeZero W₁'.toAffine hN_int
  have hcard : Nat.card mulN.ker = mulN.degree := by
    rw [TauCeti.Isogeny.ker_mulByIntIsogeny_eq_torsionBy,
      TauCeti.Isogeny.degree_mulByIntIsogenyOfNeZero W₁' hN_int]
    simpa using Affine.natCard_torsionBy W₁'.toAffine (n := (N : ℤ)) (by simpa using hN)
  have hker_le : mulN.ker ≤ χ.ker := fun Q hQ ↦ by
    rw [TauCeti.Isogeny.mem_ker_mulByIntIsogenyOfNeZero_iff] at hQ
    rw [← (Affine.Point.equivBaseChangeSelf W₁'.toAffine).apply_symm_apply Q,
      χ.mem_ker_iff_toPointHom_eq_zero]
    let Q' : AddSubgroup.torsionBy W₁'.toAffine.Point (N : ℤ) :=
      ⟨(Affine.Point.equivBaseChangeSelf W₁'.toAffine).symm Q,
        (Submodule.mem_torsionBy_iff (N : ℤ) _).mpr
          (by simpa [map_zsmul] using
            congrArg (Affine.Point.equivBaseChangeSelf W₁'.toAffine).symm hQ)⟩
    obtain ⟨P, hP⟩ := (W₁.torsionMapAlong_bijective (f := σ) (N := (N : ℤ))
      (by simpa using hN)).surjective Q'
    have hfP : ((TauCeti.Isogeny.Hom.ofIsogeny (χ.comp Fr)).torsionLinearMap N P :
        W₂.toAffine.Point) = 0 := by rw [hf]; rfl
    rw [TauCeti.Isogeny.Hom.torsionLinearMap_apply, ← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny,
      TauCeti.Isogeny.Hom.comp_pointMap, TauCeti.Isogeny.pointMap_iterateRelativeFrobeniusIsogeny,
      TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom,
      show (P : W₁.toAffine.Point).mapAlong σ σ.injective = Q'.1 by
        simpa [_root_.WeierstrassCurve.coe_torsionMapAlong_apply] using
          congrArg Subtype.val hP] at hfP
    simpa [Q'] using hfP
  obtain ⟨lam, hlam, -⟩ := (TauCeti.Isogeny.existsUnique_comp_eq_iff_ker_le hcard χ).mpr hker_le
  refine ⟨TauCeti.Isogeny.Hom.ofIsogeny (lam.comp Fr), ?_⟩
  change TauCeti.Isogeny.Hom.ofIsogeny (χ.comp Fr) = _
  rw [← hlam, TauCeti.Isogeny.comp_assoc, ← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny,
    ← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny]
  dsimp [mulN, TauCeti.Isogeny.mulByIntIsogenyOfNeZero]
  rw [TauCeti.Isogeny.ofIsogeny_mulByIntIsogeny, TauCeti.Isogeny.Hom.zsmul_comp,
    TauCeti.Isogeny.Hom.id_comp, TauCeti.Isogeny.Hom.comp_zsmul,
    TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny]

/-- **Base-case surjectivity on `ℓ`-torsion (standard Lean axioms):** over an algebraically closed
field `Ω`, if `Hom W.toAffine W.toAffine` is free of rank `4` over `ℤ`, then for every prime `ℓ`
invertible in `Ω`, `torsionRepresentation W.toAffine ℓ` surjects onto `End_{ℤ/ℓℤ}(W[ℓ])`. -/
theorem torsionRepresentation_surjective_of_free_finrank_four {Ω : Type u} [Field Ω]
    [IsAlgClosed Ω] [DecidableEq Ω] (W : WeierstrassCurve Ω) [W.IsElliptic]
    [Module.Free ℤ (TauCeti.Isogeny.Hom W.toAffine W.toAffine)]
    (hrank : Module.finrank ℤ (TauCeti.Isogeny.Hom W.toAffine W.toAffine) = 4)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : Ω) ≠ 0) :
    Function.Surjective (TauCeti.Isogeny.Hom.torsionRepresentation W.toAffine ℓ) := by
  let R := TauCeti.Isogeny.Hom W.toAffine W.toAffine
  let T := AddSubgroup.torsionBy W.toAffine.Point (ℓ : ℤ)
  let ρ := TauCeti.Isogeny.Hom.torsionRepresentation W.toAffine ℓ
  have : Module.Finite ℤ R := Module.finite_of_finrank_pos (by dsimp [R]; rw [hrank]; decide)
  let bR : Module.Basis (Fin 4) ℤ R := (Module.finBasis ℤ R).reindex (finCongr hrank)
  let qMap : R →+ (Fin 4 → ZMod ℓ) :=
    { toFun := fun x i ↦ (bR.repr x i : ZMod ℓ)
      map_zero' := by ext i; simp
      map_add' := fun x y ↦ by ext i; simp }
  have hq_surj : Function.Surjective qMap := fun v ↦
    ⟨bR.repr.symm (Finsupp.equivFunOnFinite.symm fun i ↦ (v i).val), by ext i; simp [qMap]⟩
  have hq_ker : qMap.ker = (RingHom.ker ρ).toAddSubgroup := by
    ext x
    simp only [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, RingHom.mem_ker]
    constructor
    · intro hx
      choose c hc using fun i : Fin 4 ↦
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp (congr_fun hx i)
      have hmul : x = (ℓ : R) * bR.repr.symm (Finsupp.equivFunOnFinite.symm c) :=
        bR.repr.injective (Finsupp.ext fun i ↦ by
          rw [show (ℓ : R) * _ = (ℓ : ℤ) • _ by rw [natCast_zsmul, nsmul_eq_mul], map_smul, hc i]
          simp)
      rw [hmul, map_mul, map_natCast]
      ext v; simp
    · intro hx
      rw [show ρ x = x.torsionLinearMap ℓ from
        TauCeti.Isogeny.Hom.torsionRepresentation_apply W.toAffine ℓ x] at hx
      obtain ⟨g, rfl⟩ := exists_hom_zsmul_eq_of_torsionLinearMap_eq_zero hℓ hx
      ext i; dsimp [qMap]; rw [map_smul]; simp
  let eQuot : R ⧸ RingHom.ker ρ ≃+ (Fin 4 → ZMod ℓ) :=
    (QuotientAddGroup.quotientAddEquivOfEq hq_ker).symm.trans
      (QuotientAddGroup.quotientKerEquivOfSurjective qMap hq_surj)
  have hcard_quot : Nat.card (R ⧸ RingHom.ker ρ) = ℓ ^ 4 := by
    rw [Nat.card_congr eQuot.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  obtain ⟨bT⟩ := W.nonempty_basis_torsionBy ℓ hℓ
  have hcard_end : Nat.card (Module.End (ZMod ℓ) T) = ℓ ^ 4 := by
    rw [Nat.card_congr ((LinearMap.toMatrix bT bT).toEquiv.trans Matrix.of.symm),
      Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin]; ring
  have : Finite (R ⧸ RingHom.ker ρ) := Nat.finite_of_card_ne_zero
    (by rw [hcard_quot]; exact pow_ne_zero 4 (Fact.out : ℓ.Prime).ne_zero)
  have : Finite (Module.End (ZMod ℓ) T) := Nat.finite_of_card_ne_zero
    (by rw [hcard_end]; exact pow_ne_zero 4 (Fact.out : ℓ.Prime).ne_zero)
  let _ := Fintype.ofFinite (R ⧸ RingHom.ker ρ)
  let _ := Fintype.ofFinite (Module.End (ZMod ℓ) T)
  have hbij : Function.Bijective (RingHom.kerLift ρ) :=
    (Fintype.bijective_iff_injective_and_card (RingHom.kerLift ρ)).mpr
      ⟨RingHom.kerLift_injective ρ, by
        simpa [Nat.card_eq_fintype_card] using hcard_quot.trans hcard_end.symm⟩
  intro u
  obtain ⟨q, rfl⟩ := hbij.surjective u
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨f, rfl⟩

/-- When `Hom W.toAffine W.toAffine` is free of rank `4` over `ℤ`, it acts transitively on nonzero
vectors of `W[ℓ]` for every prime `ℓ` invertible in `Ω`. -/
theorem exists_torsionLinearMap_eq_of_ne_zero_of_free_finrank_four {Ω : Type u} [Field Ω]
    [IsAlgClosed Ω] [DecidableEq Ω] (W : WeierstrassCurve Ω) [W.IsElliptic]
    [Module.Free ℤ (TauCeti.Isogeny.Hom W.toAffine W.toAffine)]
    (hrank : Module.finrank ℤ (TauCeti.Isogeny.Hom W.toAffine W.toAffine) = 4)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : Ω) ≠ 0)
    {v w : AddSubgroup.torsionBy W.toAffine.Point (ℓ : ℤ)} (hv : v ≠ 0) :
    ∃ φ : TauCeti.Isogeny.Hom W.toAffine W.toAffine, φ.torsionLinearMap ℓ v = w := by
  obtain ⟨bT⟩ := W.nonempty_basis_torsionBy ℓ hℓ
  obtain ⟨i, hi⟩ : ∃ i, bT.repr v i ≠ 0 := by
    contrapose! hv
    exact bT.repr.injective (Finsupp.ext fun i ↦ by simp [hv i])
  let u : Module.End (ZMod ℓ) (AddSubgroup.torsionBy W.toAffine.Point (ℓ : ℤ)) :=
    ((Finsupp.lapply i).comp bT.repr.toLinearMap).smulRight ((bT.repr v i)⁻¹ • w)
  obtain ⟨φ, hφ⟩ := torsionRepresentation_surjective_of_free_finrank_four W hrank ℓ hℓ u
  rw [TauCeti.Isogeny.Hom.torsionRepresentation_apply] at hφ
  exact ⟨φ, (DFunLike.congr_fun hφ v).trans (by simp [u, smul_smul, mul_inv_cancel₀ hi])⟩

/-- **Base-case transitivity on `1`-dimensional subspaces of `W[ℓ]` (standard Lean axioms):**
when `Hom W.toAffine W.toAffine` is free of rank `4` over `ℤ` and `ℓ` is a prime invertible in `Ω`,
`End(W)` acts transitively on `1`-dimensional `ZMod ℓ`-subspaces of `W[ℓ]`. -/
theorem exists_torsionLinearMap_map_eq_of_finrank_eq_one_of_free_finrank_four {Ω : Type u}
    [Field Ω] [IsAlgClosed Ω] [DecidableEq Ω] (W : WeierstrassCurve Ω) [W.IsElliptic]
    [Module.Free ℤ (TauCeti.Isogeny.Hom W.toAffine W.toAffine)]
    (hrank : Module.finrank ℤ (TauCeti.Isogeny.Hom W.toAffine W.toAffine) = 4)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : Ω) ≠ 0)
    {L₁ L₂ : Submodule (ZMod ℓ) (AddSubgroup.torsionBy W.toAffine.Point (ℓ : ℤ))}
    (hL₁ : Module.finrank (ZMod ℓ) L₁ = 1) (hL₂ : Module.finrank (ZMod ℓ) L₂ = 1) :
    ∃ φ : TauCeti.Isogeny.Hom W.toAffine W.toAffine, L₁.map (φ.torsionLinearMap ℓ) = L₂ := by
  have hspan : ∀ {L : Submodule (ZMod ℓ) (AddSubgroup.torsionBy W.toAffine.Point (ℓ : ℤ))},
      Module.finrank (ZMod ℓ) L = 1 → ∃ v : AddSubgroup.torsionBy W.toAffine.Point (ℓ : ℤ),
        v ≠ 0 ∧ L = Submodule.span (ZMod ℓ) {v} := fun {L} hL ↦ by
    obtain ⟨v, hv0, hvs⟩ := finrank_eq_one_iff'.mp hL
    refine ⟨v.1, fun h ↦ hv0 (Subtype.ext h), ?_⟩
    ext x; exact ⟨fun hx ↦ let ⟨c, hc⟩ := hvs ⟨x, hx⟩
        Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩,
      fun hx ↦ let ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx; hc ▸ L.smul_mem c v.2⟩
  obtain ⟨v₁, hv₁, rfl⟩ := hspan hL₁
  obtain ⟨v₂, _, rfl⟩ := hspan hL₂
  obtain ⟨φ, hφ⟩ := exists_torsionLinearMap_eq_of_ne_zero_of_free_finrank_four W hrank ℓ hℓ
    hv₁ (w := v₂)
  exact ⟨φ, by rw [Submodule.map_span, Set.image_singleton, hφ]⟩

end BaseCasesAndSharpness

/-! ### Section 3: Definite quaternion algebras & Deuring's supersingular correspondence -/

section DeuringCorrespondence

/-- A `ℚ`-algebra `B` is a **definite quaternion algebra ramified exclusively at `p` and `∞`**
if `B` is a finite-dimensional central simple `ℚ`-algebra of degree `2` that is not split over
`ℚ_[p]` or over `w.Completion` for any infinite place `w` of `ℚ`, and is split over `ℚ_[q]` for
every prime `q ≠ p`. -/
def IsDefiniteQuaternionAtPrime (p : ℕ) [Fact p.Prime] (B : Type v) [Ring B] [Algebra ℚ B] :
    Prop :=
  Algebra.IsCentral ℚ B ∧ IsSimpleRing B ∧ FiniteDimensional ℚ B ∧
    TauCeti.Algebra.deg ℚ B = 2 ∧
    ¬ TauCeti.Algebra.IsSplittingField ℚ B ℚ_[p] ∧
    (∀ w : NumberField.InfinitePlace ℚ, ¬ TauCeti.Algebra.IsSplittingField ℚ B w.Completion) ∧
    (∀ (q : ℕ) [Fact q.Prime], q ≠ p → TauCeti.Algebra.IsSplittingField ℚ B ℚ_[q])

/-- Unfolding characterization of `IsDefiniteQuaternionAtPrime p B`. -/
@[grind =]
theorem isDefiniteQuaternionAtPrime_iff (p : ℕ) [Fact p.Prime] (B : Type v) [Ring B] [Algebra ℚ B] :
    IsDefiniteQuaternionAtPrime p B ↔
      Algebra.IsCentral ℚ B ∧ IsSimpleRing B ∧ FiniteDimensional ℚ B ∧
        TauCeti.Algebra.deg ℚ B = 2 ∧
        ¬ TauCeti.Algebra.IsSplittingField ℚ B ℚ_[p] ∧
        (∀ w : NumberField.InfinitePlace ℚ, ¬ TauCeti.Algebra.IsSplittingField ℚ B w.Completion) ∧
        (∀ (q : ℕ) [Fact q.Prime], q ≠ p → TauCeti.Algebra.IsSplittingField ℚ B ℚ_[q]) :=
  (Iff.rfl)

private lemma isDefiniteQuaternionAtPrime_iff_core (p : ℕ) [Fact p.Prime] (B : Type v)
    [Ring B] [Algebra ℚ B] :
    IsDefiniteQuaternionAtPrime p B ↔ IsQuaternionDefiniteAtPrime p B := by
  rw [isDefiniteQuaternionAtPrime_iff, isQuaternionDefiniteAtPrime_iff]

private lemma intEndOrder_eq_endOrder {K : Type u} [Field K] (W : WeierstrassCurve K)
    [W.IsElliptic] : intEndOrder W = endOrder W := by
  rw [intEndOrder_def, endOrder_def]

namespace IsDefiniteQuaternionAtPrime

variable {p : ℕ} [Fact p.Prime] {B : Type v} [Ring B] [Algebra ℚ B]

/-- Every definite quaternion algebra over `ℚ` has `ℚ`-dimension `4`. -/
theorem finrank_eq_four (hB : IsDefiniteQuaternionAtPrime p B) : Module.finrank ℚ B = 4 := by
  obtain ⟨_, _, _, hdeg, -⟩ := (isDefiniteQuaternionAtPrime_iff p B).mp hB
  rw [← TauCeti.Algebra.deg_sq ℚ B, hdeg]; norm_num

/-- Every definite quaternion algebra ramified at `p` has Schur index `2`. -/
theorem index_eq_two (hB : IsDefiniteQuaternionAtPrime p B) :
    have := ((isDefiniteQuaternionAtPrime_iff p B).mp hB).1
    have := ((isDefiniteQuaternionAtPrime_iff p B).mp hB).2.1
    have := ((isDefiniteQuaternionAtPrime_iff p B).mp hB).2.2.1
    TauCeti.Algebra.index ℚ B = 2 := by
  obtain ⟨_, _, _, hdeg, hnp, -⟩ := (isDefiniteQuaternionAtPrime_iff p B).mp hB
  have hdvd : TauCeti.Algebra.index ℚ B ∣ 2 := hdeg ▸ TauCeti.Algebra.index_dvd_deg ℚ B
  rcases Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two _ hdvd with h1 | h2
  · have hsp := (TauCeti.Algebra.isSplittingField_self_iff_index_eq_one ℚ B).mpr h1
    exact (hnp (hsp.of_isScalarTower ℚ B ℚ ℚ_[p])).elim
  · exact h2

/-- A definite quaternion algebra ramified at `∞` is not split over `ℝ`. -/
theorem not_isSplittingField_real (hB : IsDefiniteQuaternionAtPrime p B) :
    ¬ TauCeti.Algebra.IsSplittingField ℚ B ℝ := fun hR ↦ by
  obtain ⟨_, _, _, _, _, hninf, -⟩ := (isDefiniteQuaternionAtPrime_iff p B).mp hB
  obtain ⟨n, ⟨eR⟩⟩ := (TauCeti.Algebra.isSplittingField_iff ℚ B ℝ).mp hR
  set L := Rat.infinitePlace.Completion
  let eC : L ≃ₐ[ℚ] ℝ :=
    AlgEquiv.ofRingEquiv
      (f := NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace)
      (fun q ↦ by simp)
  let eTensor : L ⊗[ℚ] B ≃ₐ[L] Matrix (Fin n) (Fin n) L :=
    AlgEquiv.ofRingEquiv
      (f := (Algebra.TensorProduct.congr eC (AlgEquiv.refl : B ≃ₐ[ℚ] B)).toRingEquiv.trans
        (eR.toRingEquiv.trans (eC.symm.toRingEquiv.mapMatrix)))
      (fun c ↦ by
        change eC.symm.toRingEquiv.mapMatrix
          (eR ((Algebra.TensorProduct.congr eC (AlgEquiv.refl : B ≃ₐ[ℚ] B))
            (algebraMap L (L ⊗[ℚ] B) c))) = algebraMap L (Matrix (Fin n) (Fin n) L) c
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.congr_apply,
          Algebra.TensorProduct.map_tmul]
        change eC.symm.toRingEquiv.mapMatrix (eR (eC c ⊗ₜ[ℚ] 1)) = _
        have htmul : (eC c : ℝ) ⊗ₜ[ℚ] (1 : B) = algebraMap ℝ (ℝ ⊗[ℚ] B) (eC c) := rfl
        rw [htmul, eR.commutes]
        ext i j; by_cases hij : i = j <;> simp [Matrix.algebraMap_matrix_apply, hij])
  exact hninf Rat.infinitePlace ((TauCeti.Algebra.isSplittingField_iff _ _ _).mpr ⟨n, ⟨eTensor⟩⟩)

end IsDefiniteQuaternionAtPrime

/-- **Deuring's Supersingular Endomorphism Order Theorem** (Deuring 1941,
*Abh. Math. Sem. Univ. Hamburg* 14, 197–272; Waterhouse 1969, *Ann. Sci. École Norm. Supér.* (4) 2,
521–560, Theorem 4.2; Voight 2021, *Quaternion Algebras*, Graduate Texts in Mathematics 288,
Springer, Theorem 42.1.9): over an algebraically closed field `Ω` of prime characteristic `p`, for
every supersingular elliptic curve `E / Ω`, `ratEnd E` is a definite quaternion algebra over `ℚ`
ramified exclusively at `p` and `∞`, and `intEndOrder E` is a maximal `ℤ`-order in `ratEnd E`. -/
theorem deuring_supersingular_ratEnd_maximalOrder
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (E : WeierstrassCurve Ω) [E.IsElliptic] (hE : E.IsSupersingular p) :
    IsDefiniteQuaternionAtPrime p (ratEnd E) ∧
      TauCeti.IntegralOrder.IsMaximalOrder ℚ (intEndOrder E) := by
  obtain ⟨h1, h2⟩ := deuring_ratEnd_maximalOrder_of_isSupersingular E hE
  exact ⟨(isDefiniteQuaternionAtPrime_iff_core p (ratEnd E)).mpr h1,
    intEndOrder_eq_endOrder E ▸ h2⟩

/-- **Deuring's Supersingular Realization Theorem** (Deuring 1941,
*Abh. Math. Sem. Univ. Hamburg* 14, 197–272; Waterhouse 1969, *Ann. Sci. École Norm. Supér.* (4) 2,
521–560, Theorem 4.2; Voight 2021, *Quaternion Algebras*, Graduate Texts in Mathematics 288,
Springer, Theorem 42.1.9 & Corollary 42.2.21): over an algebraically closed field `Ω` of prime
characteristic `p`, every maximal `ℤ`-order `O` in any definite quaternion algebra `B` over `ℚ`
ramified exclusively at `p` and `∞` is realized via an isomorphism `e : B ≃ₐ[ℚ] ratEnd E` by a
supersingular elliptic curve `E / Ω`. -/
theorem deuring_supersingular_surjective
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (B : Type v) [Ring B] [Algebra ℚ B] (hB : IsDefiniteQuaternionAtPrime p B)
    (O : Subalgebra ℤ B) (hO : TauCeti.IntegralOrder.IsMaximalOrder ℚ O) :
    ∃ (E : WeierstrassCurve Ω) (_ : E.IsElliptic) (e : B ≃ₐ[ℚ] ratEnd E),
      E.IsSupersingular p ∧
      O.map (e.toAlgHom.restrictScalars ℤ) = intEndOrder E := by
  obtain ⟨E, hEll, e, hEss, heq⟩ := deuring_supersingular_surjective_core Ω p B
    ((isDefiniteQuaternionAtPrime_iff_core p B).mp hB) O hO
  exact ⟨E, hEll, e, hEss, heq.trans (intEndOrder_eq_endOrder E).symm⟩

/-- **Deuring's Supersingular Isogeny Connectedness Theorem** (Deuring 1941,
*Abh. Math. Sem. Univ. Hamburg* 14, 197–272; Waterhouse 1969, *Ann. Sci. École Norm. Supér.* (4) 2,
521–560, Theorem 4.2; Voight 2021, *Quaternion Algebras*, Graduate Texts in Mathematics 288,
Springer, Corollary 42.2.21): over an algebraically closed field `Ω` of prime characteristic `p`,
any two supersingular elliptic curves `E, F` over `Ω` admit an isogeny `E → F`. -/
theorem deuring_supersingular_isogenous
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (E F : WeierstrassCurve Ω) [E.IsElliptic] [F.IsElliptic]
    (hE : E.IsSupersingular p) (hF : F.IsSupersingular p) :
    Nonempty (TauCeti.Isogeny E.toAffine F.toAffine) :=
  deuring_supersingular_isogenous_core Ω p E F hE hF

section SupersingularCorollaries

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p]

/-- For supersingular `E / Ω`, `ratEnd E` is a definite quaternion algebra at `p` and `∞`. -/
theorem isDefiniteQuaternionAtPrime_ratEnd_of_isSupersingular
    {E : WeierstrassCurve Ω} [E.IsElliptic] (hE : E.IsSupersingular p) :
    IsDefiniteQuaternionAtPrime p (ratEnd E) :=
  (deuring_supersingular_ratEnd_maximalOrder.{u} Ω p E hE).1

/-- For supersingular `E / Ω`, `intEndOrder E` is a maximal `ℤ`-order in `ratEnd E`. -/
theorem isMaximalOrder_intEndOrder_of_isSupersingular
    {E : WeierstrassCurve Ω} [E.IsElliptic] (hE : E.IsSupersingular p) :
    TauCeti.IntegralOrder.IsMaximalOrder ℚ (intEndOrder E) :=
  (deuring_supersingular_ratEnd_maximalOrder.{u} Ω p E hE).2

/-- Every maximal `ℤ`-order `O` in a definite quaternion algebra `B` ramified exclusively at `p`
and `∞` is realized as `intEndOrder E` for some supersingular elliptic curve `E / Ω`. -/
theorem exists_isSupersingular_of_isMaximalOrder
    {B : Type v} [Ring B] [Algebra ℚ B] (hB : IsDefiniteQuaternionAtPrime p B)
    (O : Subalgebra ℤ B) (hO : TauCeti.IntegralOrder.IsMaximalOrder ℚ O) :
    ∃ (E : WeierstrassCurve Ω) (_ : E.IsElliptic) (e : B ≃ₐ[ℚ] ratEnd E),
      E.IsSupersingular p ∧ O.map (e.toAlgHom.restrictScalars ℤ) = intEndOrder E :=
  deuring_supersingular_surjective.{u, v} Ω p B hB O hO

/-- Central simple structure, dimension `4`, degree `2`, index `2`, and reduced-norm degree formula
for `ratEnd E` of a supersingular curve `E / Ω`. -/
theorem ratEnd_csa_and_reducedNorm_of_isSupersingular
    {E : WeierstrassCurve Ω} [E.IsElliptic] (hE : E.IsSupersingular p) :
    ∃ (_ : Algebra.IsCentral ℚ (ratEnd E)) (_ : IsSimpleRing (ratEnd E))
      (_ : FiniteDimensional ℚ (ratEnd E)),
      Module.finrank ℚ (ratEnd E) = 4 ∧
        TauCeti.Algebra.deg ℚ (ratEnd E) = 2 ∧
        TauCeti.Algebra.index ℚ (ratEnd E) = 2 ∧
        ∀ φ : TauCeti.Isogeny.Hom E.toAffine E.toAffine,
          TauCeti.Algebra.reducedNorm ℚ (ratEnd E) ((1 : ℚ) ⊗ₜ[ℤ] φ) = (φ.degree : ℚ) := by
  have hB := isDefiniteQuaternionAtPrime_ratEnd_of_isSupersingular hE
  obtain ⟨hC, hS, hF, hdeg, -⟩ := (isDefiniteQuaternionAtPrime_iff p (ratEnd E)).mp hB
  exact ⟨hC, hS, hF, hB.finrank_eq_four, hdeg, hB.index_eq_two,
    fun φ ↦ reducedNorm_tmul_eq_degree E hdeg φ⟩

/-- Any two supersingular elliptic curves over `Ω` are isogenous. -/
theorem nonempty_isogeny_of_isSupersingular
    {E F : WeierstrassCurve Ω} [E.IsElliptic] [F.IsElliptic]
    (hE : E.IsSupersingular p) (hF : F.IsSupersingular p) :
    Nonempty (TauCeti.Isogeny E.toAffine F.toAffine) :=
  deuring_supersingular_isogenous.{u} Ω p E F hE hF

/-- For supersingular `E / Ω`, `Hom E.toAffine E.toAffine` is a free `ℤ`-module of rank `4`. -/
theorem free_and_finrank_hom_self_of_isSupersingular
    {E : WeierstrassCurve Ω} [E.IsElliptic] (hE : E.IsSupersingular p) :
    Module.Finite ℤ (TauCeti.Isogeny.Hom E.toAffine E.toAffine) ∧
      Module.Free ℤ (TauCeti.Isogeny.Hom E.toAffine E.toAffine) ∧
      Module.finrank ℤ (TauCeti.Isogeny.Hom E.toAffine E.toAffine) = 4 := by
  let _ := isTorsionFree_hom E E
  have : Module.Finite ℤ (intEndOrder E) :=
    (isMaximalOrder_intEndOrder_of_isSupersingular hE).isOrder.finite
  let eLin : TauCeti.Isogeny.Hom E.toAffine E.toAffine ≃ₗ[ℤ] intEndOrder E :=
    { (homRingEquivIntEndOrder E).toAddEquiv with
      map_smul' := fun n f ↦ Subtype.ext (by
        change ((homRingEquivIntEndOrder E (n • f) : intEndOrder E) : ratEnd E) =
          ((n • homRingEquivIntEndOrder E f : intEndOrder E) : ratEnd E)
        rw [homRingEquivIntEndOrder_apply, SetLike.val_smul, homRingEquivIntEndOrder_apply,
          TensorProduct.tmul_smul]) }
  have hfin : Module.Finite ℤ (TauCeti.Isogeny.Hom E.toAffine E.toAffine) :=
    Module.Finite.equiv eLin.symm
  have hfree : Module.Free ℤ (TauCeti.Isogeny.Hom E.toAffine E.toAffine) :=
    Module.free_of_finite_type_torsion_free'
  have hrk : Module.finrank ℤ (TauCeti.Isogeny.Hom E.toAffine E.toAffine) = 4 := by
    rw [← Module.finrank_baseChange (R := ℚ) (S := ℤ)
      (M' := TauCeti.Isogeny.Hom E.toAffine E.toAffine)]
    exact (isDefiniteQuaternionAtPrime_ratEnd_of_isSupersingular hE).finrank_eq_four
  exact ⟨hfin, hfree, hrk⟩

/-- For any two supersingular curves `E, F` over `Ω`, `Hom F.toAffine E.toAffine` is finitely
generated, torsion-free, and free of rank `4` over `ℤ`, and `ℚ ⊗[ℤ] Hom F.toAffine E.toAffine` has
`ℚ`-dimension `4`. -/
theorem free_and_finrank_hom_of_isSupersingular
    {E F : WeierstrassCurve Ω} [E.IsElliptic] [F.IsElliptic]
    (hE : E.IsSupersingular p) (hF : F.IsSupersingular p) :
    Module.Finite ℤ (TauCeti.Isogeny.Hom F.toAffine E.toAffine) ∧
      Module.IsTorsionFree ℤ (TauCeti.Isogeny.Hom F.toAffine E.toAffine) ∧
      Module.Free ℤ (TauCeti.Isogeny.Hom F.toAffine E.toAffine) ∧
      Module.finrank ℤ (TauCeti.Isogeny.Hom F.toAffine E.toAffine) = 4 ∧
      Module.finrank ℚ (ℚ ⊗[ℤ] TauCeti.Isogeny.Hom F.toAffine E.toAffine) = 4 := by
  let _ := isTorsionFree_hom F E
  obtain ⟨α⟩ := nonempty_isogeny_of_isSupersingular hE hF
  obtain ⟨hfinE, _, _⟩ := free_and_finrank_hom_self_of_isSupersingular hE
  let preα : TauCeti.Isogeny.Hom F.toAffine E.toAffine →ₗ[ℤ]
      TauCeti.Isogeny.Hom E.toAffine E.toAffine :=
    { toFun := fun g ↦ g.comp (TauCeti.Isogeny.Hom.ofIsogeny α)
      map_add' := fun g₁ g₂ ↦ TauCeti.Isogeny.Hom.add_comp g₁ g₂ _
      map_smul' := fun n g ↦ TauCeti.Isogeny.Hom.zsmul_comp n g _ }
  let preDual : TauCeti.Isogeny.Hom E.toAffine E.toAffine →ₗ[ℤ]
      TauCeti.Isogeny.Hom F.toAffine E.toAffine :=
    { toFun := fun h ↦ h.comp (TauCeti.Isogeny.Hom.ofIsogeny α.dual)
      map_add' := fun h₁ h₂ ↦ TauCeti.Isogeny.Hom.add_comp h₁ h₂ _
      map_smul' := fun n h ↦ TauCeti.Isogeny.Hom.zsmul_comp n h _ }
  have hd_ne : (α.degree : ℤ) ≠ 0 := mod_cast α.degree_ne_zero
  have hcomp₁ : ∀ g, preDual (preα g) = (α.degree : ℤ) • g := fun g ↦ by
    dsimp [preDual, preα]
    rw [TauCeti.Isogeny.Hom.comp_assoc, TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny,
      α.comp_dual, TauCeti.Isogeny.mulByIntIsogenyOfNeZero,
      TauCeti.Isogeny.ofIsogeny_mulByIntIsogeny, TauCeti.Isogeny.Hom.comp_zsmul,
      TauCeti.Isogeny.Hom.comp_id]
  have hcomp₂ : ∀ h, preα (preDual h) = (α.degree : ℤ) • h := fun h ↦ by
    dsimp [preDual, preα]
    rw [TauCeti.Isogeny.Hom.comp_assoc, TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny,
      α.dual_comp, TauCeti.Isogeny.mulByIntIsogenyOfNeZero,
      TauCeti.Isogeny.ofIsogeny_mulByIntIsogeny, TauCeti.Isogeny.Hom.comp_zsmul,
      TauCeti.Isogeny.Hom.comp_id]
  have hpreα_inj : Function.Injective preα := fun g₁ g₂ hg ↦
    smul_right_injective _ hd_ne (by simpa [hcomp₁] using congrArg preDual hg)
  have : IsNoetherian ℤ (TauCeti.Isogeny.Hom E.toAffine E.toAffine) :=
    isNoetherian_of_isNoetherianRing_of_finite ℤ _
  have hfinFE : Module.Finite ℤ (TauCeti.Isogeny.Hom F.toAffine E.toAffine) :=
    Module.Finite.of_injective preα hpreα_inj
  have hfreeFE : Module.Free ℤ (TauCeti.Isogeny.Hom F.toAffine E.toAffine) :=
    Module.free_of_finite_type_torsion_free'
  have hd_rat : (α.degree : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr α.degree_ne_zero
  let eQ : (ℚ ⊗[ℤ] TauCeti.Isogeny.Hom F.toAffine E.toAffine) ≃ₗ[ℚ] ratEnd E :=
    LinearEquiv.ofLinearMap (preα.baseChange ℚ) ((α.degree : ℚ)⁻¹ • preDual.baseChange ℚ)
      (LinearMap.ext fun x ↦ TensorProduct.inductionOn x
        (fun q h ↦ by
          simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
            LinearMap.baseChange_tmul, LinearMap.id_apply, map_smul, hcomp₂]
          rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', zsmul_eq_mul, Int.cast_natCast,
            smul_eq_mul, inv_mul_cancel_left₀ hd_rat])
        fun x y hx hy ↦ by simp only [map_add, LinearMap.id_apply] at hx hy ⊢; rw [hx, hy])
      (LinearMap.ext fun x ↦ TensorProduct.inductionOn x
        (fun q g ↦ by
          simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
            LinearMap.baseChange_tmul, LinearMap.id_apply, hcomp₁]
          rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', zsmul_eq_mul, Int.cast_natCast,
            smul_eq_mul, inv_mul_cancel_left₀ hd_rat])
        fun x y hx hy ↦ by simp only [map_add, LinearMap.id_apply] at hx hy ⊢; rw [hx, hy])
  have hrkQ : Module.finrank ℚ (ℚ ⊗[ℤ] TauCeti.Isogeny.Hom F.toAffine E.toAffine) = 4 :=
    eQ.finrank_eq.trans (isDefiniteQuaternionAtPrime_ratEnd_of_isSupersingular hE).finrank_eq_four
  have hrkZ : Module.finrank ℤ (TauCeti.Isogeny.Hom F.toAffine E.toAffine) = 4 := by
    rw [← Module.finrank_baseChange (R := ℚ) (S := ℤ)
      (M' := TauCeti.Isogeny.Hom F.toAffine E.toAffine)]
    exact hrkQ
  exact ⟨hfinFE, isTorsionFree_hom F E, hfreeFE, hrkZ, hrkQ⟩

open scoped AbelianVariety.Hom in
/-- Transported to abelian-variety homomorphisms: for supersingular `E, F` over `Ω`,
`Additive (F.toAbelianVariety ⟶ E.toAbelianVariety)` is a free `ℤ`-module of rank `4`. -/
theorem free_and_finrank_abelianVarietyHom_of_isSupersingular
    {E F : WeierstrassCurve Ω} [E.IsElliptic] [F.IsElliptic]
    (hE : E.IsSupersingular p) (hF : F.IsSupersingular p) :
    Module.Finite ℤ (Additive (F.toAbelianVariety ⟶ E.toAbelianVariety)) ∧
      Module.IsTorsionFree ℤ (Additive (F.toAbelianVariety ⟶ E.toAbelianVariety)) ∧
      Module.Free ℤ (Additive (F.toAbelianVariety ⟶ E.toAbelianVariety)) ∧
      Module.finrank ℤ (Additive (F.toAbelianVariety ⟶ E.toAbelianVariety)) = 4 := by
  obtain ⟨hfin, htors, hfree, hrk, -⟩ := free_and_finrank_hom_of_isSupersingular hE hF
  let e : Additive (F.toAbelianVariety ⟶ E.toAbelianVariety) ≃ₗ[ℤ]
      TauCeti.Isogeny.Hom F.toAffine E.toAffine :=
    { toAbelianVarietyHomAddEquiv F E with map_smul' := fun n x ↦ by simp [map_zsmul] }
  exact ⟨Module.Finite.equiv e.symm,
    Module.isTorsionFree_iff_smul_eq_zero.mpr fun n x hnx ↦ by
      have := congrArg e hnx; rw [map_smul, map_zero] at this
      exact (Module.isTorsionFree_iff_smul_eq_zero.mp htors n (e x) this).imp_right
        fun h0 ↦ e.injective (h0.trans (map_zero e).symm),
    Module.Free.of_equiv e.symm, e.finrank_eq.trans hrk⟩

/-- For supersingular `E / Ω` and prime `ℓ ≠ p`, `torsionRepresentation E.toAffine ℓ` is
surjective. -/
theorem torsionRepresentation_surjective_of_isSupersingular [DecidableEq Ω]
    {E : WeierstrassCurve Ω} [E.IsElliptic] (hE : E.IsSupersingular p)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓp : ℓ ≠ p) :
    Function.Surjective (TauCeti.Isogeny.Hom.torsionRepresentation E.toAffine ℓ) := by
  obtain ⟨_, hfree, hrk⟩ := free_and_finrank_hom_self_of_isSupersingular hE
  have hℓ : (ℓ : Ω) ≠ 0 := fun h0 ↦ hℓp
    (((Fact.out : ℓ.Prime).dvd_iff_eq (Fact.out : p.Prime).ne_one).mp
      ((CharP.cast_eq_zero_iff Ω p ℓ).mp h0))
  exact torsionRepresentation_surjective_of_free_finrank_four E hrk ℓ hℓ

/-- For supersingular `E / Ω` and prime `ℓ ≠ p`, `End(E)` acts transitively on one-dimensional
`ZMod ℓ`-subspaces of `E[ℓ]`. -/
theorem exists_torsionLinearMap_map_eq_of_isSupersingular [DecidableEq Ω]
    {E : WeierstrassCurve Ω} [E.IsElliptic] (hE : E.IsSupersingular p)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓp : ℓ ≠ p)
    {L₁ L₂ : Submodule (ZMod ℓ) (AddSubgroup.torsionBy E.toAffine.Point (ℓ : ℤ))}
    (hL₁ : Module.finrank (ZMod ℓ) L₁ = 1) (hL₂ : Module.finrank (ZMod ℓ) L₂ = 1) :
    ∃ φ : TauCeti.Isogeny.Hom E.toAffine E.toAffine, L₁.map (φ.torsionLinearMap ℓ) = L₂ := by
  obtain ⟨_, hfree, hrk⟩ := free_and_finrank_hom_self_of_isSupersingular hE
  have hℓ : (ℓ : Ω) ≠ 0 := fun h0 ↦ hℓp
    (((Fact.out : ℓ.Prime).dvd_iff_eq (Fact.out : p.Prime).ne_one).mp
      ((CharP.cast_eq_zero_iff Ω p ℓ).mp h0))
  exact exists_torsionLinearMap_map_eq_of_finrank_eq_one_of_free_finrank_four E hrk ℓ hℓ hL₁ hL₂

end SupersingularCorollaries

end DeuringCorrespondence

end

end PaperLib.WeierstrassCurve
