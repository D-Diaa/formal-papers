module

public import TauCeti.CategoryTheory.GrothendieckGroup.Product.Basic
public import PaperLib.Algebra.KTheory.QuillenQ.Core
public import PaperLib.Algebra.KTheory.QuillenQ.ConflationTheory
public import PaperLib.Algebra.KTheory.QuillenQ.FunctorNerve
public import PaperLib.Algebra.KTheory.QuillenQ.FundamentalGroup
public import PaperLib.Algebra.KTheory.QuillenQ.ExactFunctors
public import PaperLib.Algebra.KTheory.QuillenQ.SharpnessExamples
public import PaperLib.Algebra.KTheory.QuillenQ.SimplicialHomotopy

/-!
# Exact Categories, the Quillen `Q`-Construction, Additivity, and `π₁(BQ(E)) ≃ K₀(E)`

This headline synthesis module unites the seven-part development of Quillen's `Q`-construction on
exact categories (`QuillenQ/{Core,ConflationTheory,FunctorNerve,FundamentalGroup,ExactFunctors,
SharpnessExamples,SimplicialHomotopy}`) and proves the cross-cutting bridge theorems connecting
covariant functoriality, product nerves, Quillen's additivity theorem, and the fundamental group
isomorphism `π₁(BQ(E), 0) ≃ K₀(E)`:

1. **Classifying Simplicial Nerve and Functoriality (`\label{def:exact-category-q-synthesis}`)**:
   `classifyingNerve` and `classifyingNerveMap` for conflation-exact additive functors.
2. **Naturality of `π₁(BQ(E), 0) ≃ K₀(E)` (`\label{thm:exact-category-q-main}`)**:
   `quillenQPi1Map_fundamentalLoop`, `additivePi1EquivExactK0_quillenQPi1Map`, and
   `pi1MulEquiv_quillenQPi1Map`, showing that `π₁(BQ(F))` preserves fundamental loops and
   intertwines Quillen's fundamental group isomorphism with `ExactK0.map F`.
3. **Simplicial Nerve Product Decomposition (`\label{thm:exact-category-q-nerve-product}`)**:
   `quillenQNerveProdMiddleIso`, `quillenQNerveProdIso : BQ(E₁ × E₂) ≅ BQ(E₁) ⨯ BQ(E₂)`, and
   `quillenQPi1ProdMulEquiv : π₁(BQ(E₁ × E₂), 0) ≃* π₁(BQ(E₁), 0) × π₁(BQ(E₂), 0)`.
4. **Quillen's Additivity Theorem on `π₁(BQ(E), 0)` & Split Nerve Homotopy
   (`\label{thm:exact-category-q-additivity-pi1}`)**:
   `quillenQPi1Map_biprodFunctor`, `quillenQPi1Map_middle_eq_mul`,
   `quillenQPi1Map_middle_eq_biprodFunctor`, and `splitFunctorSeqNerveHomotopy`.
5. **Local-Ring Fundamental Group and Exact-Structure Sharpness
   (`\label{cor:exact-category-q-local-and-sharpness}`)**:
   `additivePi1LocalRingEquivInt` and `exact_category_q_sharpness_summary`.

## References

* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Math. **341**, Springer (1973),
  §§1–3.
* V. Srinivas, *Algebraic K-Theory*, 2nd ed., Progress in Math. **90**, Birkhäuser (1996),
  Chapters 2–3.
* C. A. Weibel, *The K-Book: An Introduction to Algebraic K-Theory*, Graduate Studies in Math.
  **145**, AMS (2013), Chapter IV, §6.
-/

public section

noncomputable section

namespace PaperLib.Algebra.KTheory.ExactCategoryQ

open CategoryTheory CategoryTheory.Limits ZeroObject
open Algebra.KTheory
open Algebra.KTheory.ConflationTheory
open Algebra.KTheory.FunctorNerve
open Algebra.KTheory.FundamentalGroup
open Algebra.KTheory.ExactFunctors
open Algebra.KTheory.SharpnessExamples
open Algebra.KTheory.SimplicialHomotopy

universe w w' u v u₁ v₁ u₂ v₂

/-! ### 1. Classifying Simplicial Nerve and Induced Maps -/

section ClassifyingNerve

variable {C D : Type u}
variable [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
variable [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]

/-- Classifying simplicial set `BQ(E) := nerve (QuillenQ E)` of a Quillen exact category `(C, E)`
(`\label{def:exact-category-q-synthesis}`). -/
abbrev classifyingNerve (E : TauCeti.ExactStructure C) : SSet.{max u v} :=
  QuillenQ.nerve E

/-- Simplicial map `BQ(F) : classifyingNerve E ⟶ classifyingNerve E'` induced by a conflation-exact
additive functor `F : (C, E) → (D, E')` (`\label{def:exact-category-q-synthesis}`). -/
abbrev classifyingNerveMap {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F) :
    classifyingNerve E ⟶ classifyingNerve E' :=
  quillenQNerveMap hF

end ClassifyingNerve

/-! ### 2. Naturality of Quillen's Fundamental Group Isomorphism `π₁(BQ(E), 0) ≃ K₀(E)` -/

section FundamentalGroupNaturality

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]

/-- Every conflation-exact additive functor `F : (C, E) → (D, E')` maps the fundamental loop
`fundamentalLoop E X` of `X` in `QuillenQ.Pi1 E` to `fundamentalLoop E' (F.obj X)` in
`QuillenQ.Pi1 E'` (`\label{thm:exact-category-q-main}`). -/
theorem quillenQPi1Map_fundamentalLoop
    {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F) (X : C) :
    quillenQPi1Map hF (fundamentalLoop E X) = fundamentalLoop E' (F.obj X) := by
  let M := FreeGroupoid.map (quillenQMap hF)
  let b : M.obj (QuillenQ.basepoint E) ⟶ QuillenQ.basepoint E' :=
    quillenQBasepointHom hF
  let d : QuillenQ.basepoint E' ⟶ M.obj (FreeGroupoid.mk (QuillenQ.mkObj E X)) :=
    zeroDeflationPath E' (F.obj X)
  let i : QuillenQ.basepoint E' ⟶ M.obj (FreeGroupoid.mk (QuillenQ.mkObj E X)) :=
    zeroInflationPath E' (F.obj X)
  have hd : M.map (zeroDeflationPath E X) = b ≫ d := by
    have hQ :
        (quillenQMap hF).map (QuillenQ.zeroDeflationHom E X) =
          QuillenQ.inflationHom F.mapZeroObject.hom (E'.inflations.of_isIso F.mapZeroObject.hom) ≫
            QuillenQ.zeroDeflationHom E' (F.obj X) := by
      rw [Algebra.KTheory.FunctorNerve.inflationHom_iso_hom_eq_deflationHom_iso_inv F.mapZeroObject,
        QuillenQ.zeroDeflationHom_def, QuillenQ.zeroDeflationHom_def, quillenQMap_deflationHom,
        ← QuillenQ.deflationHom_comp]
      congr 1
      simp
    exact (congrArg FreeGroupoid.homMk hQ).trans ((FreeGroupoid.of (QuillenQ E')).map_comp _ _)
  have hi : M.map (zeroInflationPath E X) = b ≫ i := by
    have hQ :
        (quillenQMap hF).map (QuillenQ.zeroInflationHom E X) =
          QuillenQ.inflationHom F.mapZeroObject.hom (E'.inflations.of_isIso F.mapZeroObject.hom) ≫
            QuillenQ.zeroInflationHom E' (F.obj X) := by
      rw [QuillenQ.zeroInflationHom_def, QuillenQ.zeroInflationHom_def, quillenQMap_inflationHom,
        ← QuillenQ.inflationHom_comp]
      congr 1
      simp
    exact (congrArg FreeGroupoid.homMk hQ).trans ((FreeGroupoid.of (QuillenQ E')).map_comp _ _)
  have hmap1 :
      M.map (fundamentalLoop E X) =
        M.map (zeroDeflationPath E X) ≫ M.map (Groupoid.inv (zeroInflationPath E X)) :=
    M.map_comp (zeroDeflationPath E X) (Groupoid.inv (zeroInflationPath E X))
  have hmap2 :
      M.map (Groupoid.inv (zeroInflationPath E X)) =
        Groupoid.inv (M.map (zeroInflationPath E X)) := by
    rw [Groupoid.inv_eq_inv, M.map_inv, ← Groupoid.inv_eq_inv]
  have hmap : M.map (fundamentalLoop E X) = (b ≫ d) ≫ Groupoid.inv (b ≫ i) := by
    rw [hmap1, hmap2, hd, hi]
  change Groupoid.inv b ≫ M.map (fundamentalLoop E X) ≫ b = d ≫ Groupoid.inv i
  rw [hmap]
  simp only [Groupoid.inv_eq_inv, IsIso.inv_comp, Category.assoc,
    IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, Category.comp_id]

/-- **Naturality of Quillen's Fundamental Group Isomorphism (additive form,
`\label{thm:exact-category-q-main}`)**: for every conflation-exact additive functor
`F : (C, E) → (D, E')` between essentially small exact categories, `additivePi1EquivExactK0`
intertwines `quillenQPi1Map hF` with `TauCeti.ExactK0.map F hF`. -/
theorem additivePi1EquivExactK0_quillenQPi1Map
    [EssentiallySmall.{w} C] [EssentiallySmall.{w'} D]
    {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    (a : Additive (QuillenQ.Pi1 E)) :
    additivePi1EquivExactK0.{w'} E'
        (Additive.ofMul (quillenQPi1Map hF (Additive.toMul a))) =
      TauCeti.ExactK0.map F hF (additivePi1EquivExactK0.{w} E a) := by
  let lhs : TauCeti.ExactK0.{w} E →+ TauCeti.ExactK0.{w'} E' :=
    (additivePi1EquivExactK0.{w'} E').toAddMonoidHom.comp
      ((MonoidHom.toAdditive (quillenQPi1Map hF)).comp
        (additivePi1EquivExactK0.{w} E).symm.toAddMonoidHom)
  have hlhs : lhs = TauCeti.ExactK0.map F hF := by
    refine TauCeti.ExactK0.hom_ext fun X ↦ ?_
    change additivePi1EquivExactK0.{w'} E'
      (Additive.ofMul (quillenQPi1Map hF
        (Additive.toMul ((additivePi1EquivExactK0.{w} E).symm (TauCeti.ExactK0.of X))))) = _
    rw [additivePi1EquivExactK0_symm_of, toMul_ofMul, quillenQPi1Map_fundamentalLoop,
      additivePi1EquivExactK0_ofMul_fundamentalLoop, TauCeti.ExactK0.map_of]
  simpa [lhs] using DFunLike.congr_fun hlhs (additivePi1EquivExactK0.{w} E a)

/-- **Naturality of Quillen's Fundamental Group Isomorphism (multiplicative form,
`\label{thm:exact-category-q-main}`)**: `pi1MulEquivMultiplicativeExactK0` intertwines
`quillenQPi1Map hF` with `AddMonoidHom.toMultiplicative (TauCeti.ExactK0.map F hF)`. -/
theorem pi1MulEquiv_quillenQPi1Map
    [EssentiallySmall.{w} C] [EssentiallySmall.{w'} D]
    {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    (γ : QuillenQ.Pi1 E) :
    pi1MulEquivMultiplicativeExactK0.{w'} E' (quillenQPi1Map hF γ) =
      AddMonoidHom.toMultiplicative (TauCeti.ExactK0.map F hF)
        (pi1MulEquivMultiplicativeExactK0.{w} E γ) := by
  apply Multiplicative.toAdd.injective
  exact additivePi1EquivExactK0_quillenQPi1Map.{w, w'} hF (Additive.ofMul γ)

end FundamentalGroupNaturality

/-! ### 3. Simplicial Nerve Product Decomposition `BQ(E₁ × E₂) ≅ BQ(E₁) ⨯ BQ(E₂)` -/

section SimplicialNerveProduct

/-- Simplicial isomorphism `nerve (QuillenQ (E₁.prod E₂)) ≅ nerve (QuillenQ E₁ × QuillenQ E₂)`
induced by `quillenQProdFunctor` and `quillenQProdInverse`
(`\label{thm:exact-category-q-nerve-product}`). -/
def quillenQNerveProdMiddleIso
    {C₁ C₂ : Type u} [Category.{v} C₁] [Category.{v} C₂]
    [Preadditive C₁] [HasZeroObject C₁] [HasBinaryBiproducts C₁]
    [Preadditive C₂] [HasZeroObject C₂] [HasBinaryBiproducts C₂]
    (E₁ : TauCeti.ExactStructure C₁) (E₂ : TauCeti.ExactStructure C₂) :
    QuillenQ.nerve (E₁.prod E₂) ≅ CategoryTheory.nerve (QuillenQ E₁ × QuillenQ E₂) :=
  let eCat : Cat.of (QuillenQ (E₁.prod E₂)) ≅ Cat.of (QuillenQ E₁ × QuillenQ E₂) :=
    { hom := Cat.Hom.ofFunctor (quillenQProdFunctor E₁ E₂)
      inv := Cat.Hom.ofFunctor (quillenQProdInverse E₁ E₂)
      hom_inv_id := Cat.Hom.ext (quillenQProdFunctor_comp_inverse E₁ E₂)
      inv_hom_id := Cat.Hom.ext (quillenQProdInverse_comp_functor E₁ E₂) }
  CategoryTheory.nerveFunctor.mapIso eCat

/-- **Classifying Simplicial Nerve Product Isomorphism
(`\label{thm:exact-category-q-nerve-product}`)**: for Quillen exact categories `(C₁, E₁)` and
`(C₂, E₂)` in a common universe, `BQ(E₁ × E₂) ≅ BQ(E₁) ⨯ BQ(E₂)` in `SSet`. -/
def quillenQNerveProdIso
    {C₁ C₂ : Type u} [Category.{v} C₁] [Category.{v} C₂]
    [Preadditive C₁] [HasZeroObject C₁] [HasBinaryBiproducts C₁]
    [Preadditive C₂] [HasZeroObject C₂] [HasBinaryBiproducts C₂]
    (E₁ : TauCeti.ExactStructure C₁) (E₂ : TauCeti.ExactStructure C₂) :
    QuillenQ.nerve (E₁.prod E₂) ≅ QuillenQ.nerve E₁ ⨯ QuillenQ.nerve E₂ :=
  (quillenQNerveProdMiddleIso E₁ E₂).trans (nerveProdIso (QuillenQ E₁) (QuillenQ E₂))

/-- Fundamental group product decomposition `π₁(BQ(E₁ × E₂), 0) ≃* π₁(BQ(E₁), 0) × π₁(BQ(E₂), 0)`
induced by componentwise projections (`\label{thm:exact-category-q-nerve-product}`). -/
def quillenQPi1ProdMulEquiv
    {C₁ : Type u₁} [Category.{v₁} C₁] [Preadditive C₁] [HasZeroObject C₁] [HasBinaryBiproducts C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂] [Preadditive C₂] [HasZeroObject C₂] [HasBinaryBiproducts C₂]
    [EssentiallySmall.{w} C₁] [EssentiallySmall.{w'} C₂]
    (E₁ : TauCeti.ExactStructure C₁) (E₂ : TauCeti.ExactStructure C₂) :
    QuillenQ.Pi1 (E₁.prod E₂) ≃* QuillenQ.Pi1 E₁ × QuillenQ.Pi1 E₂ :=
  let eAdd : Additive (QuillenQ.Pi1 (E₁.prod E₂)) ≃+
      Additive (QuillenQ.Pi1 E₁) × Additive (QuillenQ.Pi1 E₂) :=
    (additivePi1EquivExactK0.{max w w'} (E₁.prod E₂)).trans
      ((TauCeti.ExactK0.prodEquiv E₁ E₂).trans
        ((additivePi1EquivExactK0.{w} E₁).symm.prodCongr
          (additivePi1EquivExactK0.{w'} E₂).symm))
  { toFun := fun γ ↦
      (Additive.toMul (eAdd (Additive.ofMul γ)).1,
       Additive.toMul (eAdd (Additive.ofMul γ)).2)
    invFun := fun p ↦
      Additive.toMul (eAdd.symm (Additive.ofMul p.1, Additive.ofMul p.2))
    left_inv := fun γ ↦ by simp
    right_inv := fun p ↦ by
      rcases p with ⟨γ₁, γ₂⟩
      simp
    map_mul' := fun γ δ ↦ by
      have h := eAdd.map_add (Additive.ofMul γ) (Additive.ofMul δ)
      ext
      · change Additive.toMul (eAdd (Additive.ofMul γ + Additive.ofMul δ)).1 = _
        rw [h]
        rfl
      · change Additive.toMul (eAdd (Additive.ofMul γ + Additive.ofMul δ)).2 = _
        rw [h]
        rfl }

end SimplicialNerveProduct

/-! ### 4. Quillen's Additivity Theorem on `π₁(BQ(E), 0)` and Split Nerve Homotopy -/

section AdditivityOnPi1

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]

/-- **Quillen's Additivity Theorem on `QuillenQ.Pi1`
(`\label{thm:exact-category-q-additivity-pi1}`)**:
for any short exact sequence `0 → F₁ →[ι] F₂ →[π] F₃ → 0` of conflation-exact additive functors
`(C, E) → (D, E')`, `quillenQPi1Map hseq.exact₂ γ = quillenQPi1Map hseq.exact₁ γ *
quillenQPi1Map hseq.exact₃ γ` for every loop `γ ∈ QuillenQ.Pi1 E` (without any smallness
hypothesis). -/
theorem quillenQPi1Map_middle_eq_mul
    {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive]
    {ι : F₁ ⟶ F₂} {π : F₂ ⟶ F₃}
    (hseq : ShortExactFunctorSeq E E' F₁ F₂ F₃ ι π)
    (γ : QuillenQ.Pi1 E) :
    quillenQPi1Map hseq.exact₂ γ =
      quillenQPi1Map hseq.exact₁ γ * quillenQPi1Map hseq.exact₃ γ := by
  let rhs : QuillenQ.Pi1 E →* QuillenQ.Pi1 E' :=
    { toFun := fun τ ↦ quillenQPi1Map hseq.exact₁ τ * quillenQPi1Map hseq.exact₃ τ
      map_one' := by rw [map_one, map_one, mul_one]
      map_mul' := fun α β ↦ by
        rw [map_mul, map_mul, mul_assoc, mul_assoc]
        congr 1
        rw [← mul_assoc,
          pi1_mul_comm E' (quillenQPi1Map hseq.exact₁ β) (quillenQPi1Map hseq.exact₃ α),
          mul_assoc] }
  have hle : (⊤ : Subgroup (QuillenQ.Pi1 E)) ≤ (quillenQPi1Map hseq.exact₂).eqLocus rhs := by
    rw [← closure_range_fundamentalLoop E, Subgroup.closure_le]
    rintro _ ⟨X, rfl⟩
    change quillenQPi1Map hseq.exact₂ (fundamentalLoop E X) =
      quillenQPi1Map hseq.exact₁ (fundamentalLoop E X) *
        quillenQPi1Map hseq.exact₃ (fundamentalLoop E X)
    rw [quillenQPi1Map_fundamentalLoop, quillenQPi1Map_fundamentalLoop,
      quillenQPi1Map_fundamentalLoop]
    exact fundamentalLoop_conflation E' (hseq.conflation_app X)
  exact hle (Subgroup.mem_top γ)

/-- Pointwise binary biproduct of conflation-exact functors multiplies the induced maps on
`QuillenQ.Pi1` (`\label{thm:exact-category-q-additivity-pi1}`). -/
theorem quillenQPi1Map_biprodFunctor
    {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F₁ F₃ : C ⥤ D} [F₁.Additive] [F₃.Additive]
    (h₁ : E.IsConflationExact E' F₁) (h₃ : E.IsConflationExact E' F₃)
    (γ : QuillenQ.Pi1 E) :
    quillenQPi1Map (Algebra.KTheory.ExactFunctors.isConflationExact_biprodFunctor h₁ h₃) γ =
      quillenQPi1Map h₁ γ * quillenQPi1Map h₃ γ :=
  quillenQPi1Map_middle_eq_mul (ShortExactFunctorSeq.ofBiprod h₁ h₃) γ

/-- **Quillen's Additivity Theorem on `QuillenQ.Pi1` (biproduct comparison form,
`\label{thm:exact-category-q-additivity-pi1}`)**: for any short exact sequence `F₁ ⟶ F₂ ⟶ F₃` of
conflation-exact additive functors, `F₂` and `biprodFunctor F₁ F₃` induce equal group homomorphisms
on `QuillenQ.Pi1`. -/
theorem quillenQPi1Map_middle_eq_biprodFunctor
    {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive]
    {ι : F₁ ⟶ F₂} {π : F₂ ⟶ F₃}
    (hseq : ShortExactFunctorSeq E E' F₁ F₂ F₃ ι π) :
    quillenQPi1Map hseq.exact₂ =
      quillenQPi1Map
        (Algebra.KTheory.ExactFunctors.isConflationExact_biprodFunctor
          hseq.exact₁ hseq.exact₃) := by
  ext γ
  rw [quillenQPi1Map_middle_eq_mul hseq γ, quillenQPi1Map_biprodFunctor]

/-- **Split Additivity Nerve Homotopy (`\label{thm:exact-category-q-additivity-pi1}`)**: whenever a
short exact sequence of conflation-exact functors `F₁ ⟶[ι] F₂ ⟶[π] F₃` admits a natural section
`σ : F₃ ⟶ F₂` (`σ ≫ π = 𝟙 F₃`), the classifying nerve maps `quillenQNerveMap hseq.exact₂` and
`quillenQNerveMap (isConflationExact_biprodFunctor hseq.exact₁ hseq.exact₃)` are connected by an
explicit `SimplicialNerveHomotopy`. -/
def splitFunctorSeqNerveHomotopy
    {C₁ C₂ : Type u} [Category.{v} C₁] [Category.{v} C₂]
    [Preadditive C₁] [HasZeroObject C₁] [HasBinaryBiproducts C₁]
    [Preadditive C₂] [HasZeroObject C₂] [HasBinaryBiproducts C₂]
    {E₁ : TauCeti.ExactStructure C₁} {E₂ : TauCeti.ExactStructure C₂}
    {F₁ F₂ F₃ : C₁ ⥤ C₂} [F₁.Additive] [F₂.Additive] [F₃.Additive]
    {ι : F₁ ⟶ F₂} {π : F₂ ⟶ F₃}
    (hseq : ShortExactFunctorSeq E₁ E₂ F₁ F₂ F₃ ι π)
    {σ : F₃ ⟶ F₂} (hσ : σ ≫ π = 𝟙 F₃) :
    SimplicialNerveHomotopy
      (quillenQNerveMap hseq.exact₂)
      (quillenQNerveMap
        (Algebra.KTheory.ExactFunctors.isConflationExact_biprodFunctor
          hseq.exact₁ hseq.exact₃)) :=
  SimplicialNerveHomotopy.ofNatTrans
    (quillenQMapNatIso
      hseq.exact₂
      (Algebra.KTheory.ExactFunctors.isConflationExact_biprodFunctor
        hseq.exact₁ hseq.exact₃)
      (hseq.isoBiprodFunctorOfSection hσ)).hom

end AdditivityOnPi1

/-! ### 5. Local-Ring Fundamental Group and Exact-Structure Sharpness -/

section LocalRingAndSharpness

/-- Over any local commutative ring `S`, the additive fundamental group
`Additive (QuillenQ.Pi1 (finiteProjectiveModulesExactStructure S))` is canonically isomorphic to `ℤ`
(`\label{cor:exact-category-q-local-and-sharpness}`). -/
def additivePi1LocalRingEquivInt (S : Type u) [CommRing S] [IsLocalRing S] :
    Additive (QuillenQ.Pi1 (TauCeti.finiteProjectiveModulesExactStructure S)) ≃+ ℤ :=
  (additivePi1EquivExactK0.{u}
      (TauCeti.finiteProjectiveModulesExactStructure S)).trans
    (TauCeti.projectiveFinrankEquivOfLocalRing S)

/-- Evaluating `additivePi1LocalRingEquivInt S` on a fundamental loop recovers `Module.finrank`
(`\label{cor:exact-category-q-local-and-sharpness}`). -/
@[simp]
theorem additivePi1LocalRingEquivInt_ofMul_fundamentalLoop
    (S : Type u) [CommRing S] [IsLocalRing S]
    (P : (TauCeti.finiteProjectiveModules S).FullSubcategory) :
    additivePi1LocalRingEquivInt S
        (Additive.ofMul
          (fundamentalLoop (TauCeti.finiteProjectiveModulesExactStructure S) P)) =
      (Module.finrank S P.obj : ℤ) := by
  simp [additivePi1LocalRingEquivInt]

/-- Combined arithmetic sharpness witness for exact structures, roof exactness, and functor
extensions over `ℤ` (`\label{cor:exact-category-q-local-and-sharpness}`). -/
theorem exact_category_q_sharpness_summary :
    TauCeti.ExactStructure.split (FGModuleCat.{0} ℤ) ≠
        TauCeti.finiteModulesExactStructure ℤ ∧
      ¬ (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)).IsConflationExact
          (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)) twoTorsionFunctor ∧
      ¬ ∃ σ : projIntModTwoFunctor ⟶ projIntInclusion,
          σ ≫ projIntModTwoQuotNat = 𝟙 projIntModTwoFunctor :=
  ⟨split_ne_finiteModulesExactStructure_int,
   not_isConflationExact_abelian_twoTorsionFunctor,
   not_exists_natSection_projIntModTwo⟩

end LocalRingAndSharpness

end PaperLib.Algebra.KTheory.ExactCategoryQ
