module

public import PaperLib.CategoryTheory.CategoricalLogic.CoherentMakkaiKripkeJoyal.CoherentModelsFunctors
public import Mathlib.CategoryTheory.Equivalence

import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Images
import Mathlib.CategoryTheory.Subobject.FactorThru
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Equivalence Between Coherent Functors and Internal Theory Interpretations

For any first-order language `L`, coherent theory `T`, and coherent category `ℰ`, this module
establishes the exact categorical equivalence
`syntacticCoherentCatModelsEquivFunctors : CoherentFunctor T ℰ ≌ CoherentTheoryInterp T ℰ`
between coherent functors out of the syntactic coherent category `SyntacticCoherentCat T` and
internal `T`-interpretations in `ℰ` (Johnstone, *Sketches of an Elephant*, Theorem D1.4.7;
Mac Lane and Moerdijk, *Sheaves in Geometry and Logic*, Ch. VI). Proved under standard Lean axioms.

## Main definitions

* `PaperLib.Logic.KripkeJoyalGentzenBuchi.CoherentTheoryInterp.toCoherentFunctor`:
  the coherent functor `SyntacticCoherentCat T ⥤ ℰ` induced by an internal `T`-interpretation `M`.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.syntacticCoherentCatModelsEquivFunctors`:
  the categorical equivalence `CoherentFunctor T ℰ ≌ CoherentTheoryInterp T ℰ`.

## Main results

* `PaperLib.Logic.KripkeJoyalGentzenBuchi.evalTheoryInterp_faithful`:
  `evalTheoryInterp T ℰ` is faithful.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.evalTheoryInterp_full`:
  `evalTheoryInterp T ℰ` is full.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.evalTheoryInterp_essSurj`:
  `evalTheoryInterp T ℰ` is essentially surjective.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.syntacticCoherentCat_modelsEquivFunctors`:
  categorical equivalence between coherent functors `SyntacticCoherentCat T ⥤ ℰ` and internal
  `T`-models in `ℰ`.

## References

* P. T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*, Vol. 2, Part D, Ch. D1.4,
  Oxford Logic Guides 44, Oxford University Press (2002).
* S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos
  Theory*, Universitext, Springer (1992).
-/

public section

namespace PaperLib.Logic.KripkeJoyalGentzenBuchi

open FirstOrder FirstOrder.Language _root_.CategoryTheory _root_.CategoryTheory.Limits

universe w' w v u

section GraphSemantics

variable {L : FirstOrder.Language.{u, v}} {T : CoherentTheory L}
variable {ℰ : Type w} [Category.{w'} ℰ] [Regular ℰ] [HasFiniteCoproducts ℰ]
  [InitialMonoClass ℰ] [IsCoherentCategory ℰ]

omit [HasFiniteCoproducts ℰ] [InitialMonoClass ℰ] [IsCoherentCategory ℰ] in
private lemma castAddProj_eq_relabelPow (X : ℰ) (m n : ℕ) :
    castAddProj X m n = relabelPow X (Fin.castAdd n : Fin m → Fin (m + n)) := by
  apply Pi.hom_ext; intro i; simp

omit [HasFiniteCoproducts ℰ] [InitialMonoClass ℰ] [IsCoherentCategory ℰ] in
private lemma natAddProj_eq_relabelPow (X : ℰ) (m n : ℕ) :
    natAddProj X m n = relabelPow X (Fin.natAdd m : Fin n → Fin (m + n)) := by
  apply Pi.hom_ext; intro j; simp

omit [Regular ℰ] [HasFiniteCoproducts ℰ] [InitialMonoClass ℰ] [IsCoherentCategory ℰ] in
private lemma subobject_le_of_map_le {X Y : ℰ} (f : X ⟶ Y) [Mono f] {A B : Subobject X}
    (h : (Subobject.map f).obj A ≤ (Subobject.map f).obj B) : A ≤ B := by
  have hA : (Subobject.map f).obj A = Subobject.mk (A.arrow ≫ f) := by
    conv_lhs => rw [← Subobject.mk_arrow A]
    exact Subobject.map_mk _ _
  have hB : (Subobject.map f).obj B = Subobject.mk (B.arrow ≫ f) := by
    conv_lhs => rw [← Subobject.mk_arrow B]
    exact Subobject.map_mk _ _
  rw [hA, hB] at h
  have hfac : (Subobject.mk (B.arrow ≫ f)).Factors (A.arrow ≫ f) :=
    Subobject.factors_of_le _ h (Subobject.mk_factors_self _)
  obtain ⟨u, hu⟩ : ∃ u : (A : ℰ) ⟶ (B : ℰ), u ≫ (B.arrow ≫ f) = A.arrow ≫ f :=
    (Subobject.mk_factors_iff (B.arrow ≫ f) (A.arrow ≫ f)).mp hfac
  have hu' : u ≫ B.arrow = A.arrow :=
    (cancel_mono f).mp (by simpa [Category.assoc] using hu)
  refine Subobject.le_of_factors ?_
  rw [← hu']
  exact Subobject.factors_comp_arrow u

omit [Regular ℰ] [HasFiniteCoproducts ℰ] [InitialMonoClass ℰ] [IsCoherentCategory ℰ] in
private lemma subobject_map_top_eq_mk {X Y : ℰ} (f : X ⟶ Y) [Mono f] :
    (Subobject.map f).obj ⊤ = Subobject.mk f := by
  have h1 : (⊤ : Subobject X) = Subobject.mk (𝟙 X) := (Subobject.mk_eq_top_of_isIso (𝟙 X)).symm
  rw [h1, Subobject.map_mk]
  exact le_antisymm (Subobject.mk_le_mk_of_comm (𝟙 X) (by simp))
    (Subobject.mk_le_mk_of_comm (𝟙 X) (by simp))

omit [HasFiniteCoproducts ℰ] [InitialMonoClass ℰ] [IsCoherentCategory ℰ] in
private lemma subobject_map_imageSubobject {X Y Z : ℰ} (f : X ⟶ Y) (m : Y ⟶ Z) [Mono m] :
    (Subobject.map m).obj (imageSubobject f) = imageSubobject (f ≫ m) := by
  have hfac := Regular.strongEpiMonoFactorisation f
  have him : imageSubobject f = Subobject.mk hfac.m :=
    (Subobject.mk_eq_imageSubobject_of_mono hfac.e hfac.m hfac.fac).symm
  rw [him, Subobject.map_mk]
  exact Subobject.mk_eq_imageSubobject_of_mono hfac.e (hfac.m ≫ m)
    (by rw [← Category.assoc, hfac.fac])

omit [HasFiniteCoproducts ℰ] [InitialMonoClass ℰ] [IsCoherentCategory ℰ] in
private lemma factors_inf_intro {W X : ℰ} {P Q : Subobject X} {g : W ⟶ X}
    (hP : P.Factors g) (hQ : Q.Factors g) : (P ⊓ Q).Factors g := by
  have hfac := Regular.strongEpiMonoFactorisation g
  have hleP : Subobject.mk hfac.m ≤ P := by
    have : imageSubobject g ≤ P :=
      imageSubobject_le g (P.factorThru g hP) (P.factorThru_arrow g hP)
    rwa [← Subobject.mk_eq_imageSubobject_of_mono hfac.e hfac.m hfac.fac] at this
  have hleQ : Subobject.mk hfac.m ≤ Q := by
    have : imageSubobject g ≤ Q :=
      imageSubobject_le g (Q.factorThru g hQ) (Q.factorThru_arrow g hQ)
    rwa [← Subobject.mk_eq_imageSubobject_of_mono hfac.e hfac.m hfac.fac] at this
  have hm : (P ⊓ Q).Factors hfac.m :=
    Subobject.factors_of_le _ (le_inf hleP hleQ) (Subobject.mk_factors_self hfac.m)
  rw [← hfac.fac]
  exact Subobject.factors_of_factors_right hfac.e hm

private lemma eqVec_factors_iff (M : InternalStructure L ℰ) {r k : ℕ}
    (σ₁ σ₂ : Fin k → L.Term (Fin r)) {W : ℰ} (f : W ⟶ powObj M.carrier r) :
    (M.interpFormula (eqVec σ₁ σ₂)).Factors f ↔
      ∀ i : Fin k, f ≫ M.interpTerm (σ₁ i) = f ≫ M.interpTerm (σ₂ i) := by
  have hle : ∀ P : Subobject (powObj M.carrier r),
      P ≤ M.interpFormula (eqVec σ₁ σ₂) ↔
        ∀ i : Fin k, P.arrow ≫ M.interpTerm (σ₁ i) = P.arrow ≫ M.interpTerm (σ₂ i) := by
    intro P
    rw [eqVec_eq_bigAnd, M.le_interpFormula_bigAnd]
    constructor
    · intro h i
      have hi : P ≤ equalizerSubobject (M.interpTerm (σ₁ i)) (M.interpTerm (σ₂ i)) := by
        simpa [InternalStructure.interpFormula_eq] using h i
      exact (equalizerSubobject_factors_iff _ _ _).mp
        (Subobject.factors_of_le _ hi (Subobject.factors_self P))
    · intro h i
      rw [InternalStructure.interpFormula_eq]
      exact Subobject.le_of_factors ((equalizerSubobject_factors_iff _ _ _).mpr (h i))
  constructor
  · intro hf i
    have hsub := (hle (M.interpFormula (eqVec σ₁ σ₂))).mp le_rfl i
    rw [← Subobject.factorThru_arrow _ _ hf, Category.assoc, Category.assoc, hsub]
  · intro h
    have hfac := Regular.strongEpiMonoFactorisation f
    have hle' : Subobject.mk hfac.m ≤ M.interpFormula (eqVec σ₁ σ₂) := by
      refine (hle (Subobject.mk hfac.m)).mpr fun i ↦ ?_
      rw [← cancel_epi (Subobject.underlyingIso hfac.m).inv, ← Category.assoc, ← Category.assoc,
        Subobject.underlyingIso_arrow, ← cancel_epi hfac.e, ← Category.assoc, ← Category.assoc,
        hfac.fac]
      exact h i
    have hm : (M.interpFormula (eqVec σ₁ σ₂)).Factors hfac.m :=
      Subobject.factors_of_le _ hle' (Subobject.mk_factors_self hfac.m)
    rw [← hfac.fac]
    exact Subobject.factors_of_factors_right hfac.e hm

/-- For any functional formula `θ : A ⟶ B`, the first graph projection
`⟦θ⟧_M ⟶ ⟦A.formula⟧_M` inside `ℰ`. -/
noncomputable def interpGraphProj₁ (M : CoherentTheoryInterp T ℰ)
    {A B : SyntacticCoherentCat T} {θ : CoherentFormula L (A.arity + B.arity)}
    (h : IsFunctional T A.formula B.formula θ) :
    (M.interpFormula θ : ℰ) ⟶ (M.interpFormula A.formula : ℰ) :=
  Subobject.factorThru (M.interpFormula A.formula)
    ((M.interpFormula θ).arrow ≫ castAddProj M.carrier A.arity B.arity) (by
      have hdom := M.sound (.trans h.dom_cod (.and_elim_left _ _))
      rw [InternalStructure.interpFormula_relabel, ← castAddProj_eq_relabelPow] at hdom
      exact (pullback_factors_iff _ _ _).mp
        (Subobject.factors_of_le _ hdom (Subobject.factors_self _)))

/-- For any functional formula `θ : A ⟶ B`, the second graph projection
`⟦θ⟧_M ⟶ ⟦B.formula⟧_M` inside `ℰ`. -/
noncomputable def interpGraphProj₂ (M : CoherentTheoryInterp T ℰ)
    {A B : SyntacticCoherentCat T} {θ : CoherentFormula L (A.arity + B.arity)}
    (h : IsFunctional T A.formula B.formula θ) :
    (M.interpFormula θ : ℰ) ⟶ (M.interpFormula B.formula : ℰ) :=
  Subobject.factorThru (M.interpFormula B.formula)
    ((M.interpFormula θ).arrow ≫ natAddProj M.carrier A.arity B.arity) (by
      have hcod := M.sound (.trans h.dom_cod (.and_elim_right _ _))
      rw [InternalStructure.interpFormula_relabel, ← natAddProj_eq_relabelPow] at hcod
      exact (pullback_factors_iff _ _ _).mp
        (Subobject.factors_of_le _ hcod (Subobject.factors_self _)))

@[simp]
lemma interpGraphProj₁_comp_arrow (M : CoherentTheoryInterp T ℰ)
    {A B : SyntacticCoherentCat T} {θ : CoherentFormula L (A.arity + B.arity)}
    (h : IsFunctional T A.formula B.formula θ) :
    interpGraphProj₁ M h ≫ (M.interpFormula A.formula).arrow =
      (M.interpFormula θ).arrow ≫ castAddProj M.carrier A.arity B.arity :=
  Subobject.factorThru_arrow _ _ _

@[simp]
lemma interpGraphProj₂_comp_arrow (M : CoherentTheoryInterp T ℰ)
    {A B : SyntacticCoherentCat T} {θ : CoherentFormula L (A.arity + B.arity)}
    (h : IsFunctional T A.formula B.formula θ) :
    interpGraphProj₂ M h ≫ (M.interpFormula B.formula).arrow =
      (M.interpFormula θ).arrow ≫ natAddProj M.carrier A.arity B.arity :=
  Subobject.factorThru_arrow _ _ _

private lemma mono_interpGraphProj₁ (M : CoherentTheoryInterp T ℰ)
    {A B : SyntacticCoherentCat T} {θ : CoherentFormula L (A.arity + B.arity)}
    (h : IsFunctional T A.formula B.formula θ) :
    Mono (interpGraphProj₁ M h) := by
  refine ⟨fun {W} u v huv ↦ ?_⟩
  have hcast : u ≫ (M.interpFormula θ).arrow ≫ castAddProj M.carrier A.arity B.arity =
      v ≫ (M.interpFormula θ).arrow ≫ castAddProj M.carrier A.arity B.arity := by
    rw [← interpGraphProj₁_comp_arrow, ← Category.assoc, huv, Category.assoc]
  let g : W ⟶ powObj M.carrier ((A.arity + B.arity) + B.arity) :=
    Pi.lift (Fin.addCases
      (fun idx ↦ u ≫ (M.interpFormula θ).arrow ≫ Pi.π (fun _ ↦ M.carrier) idx)
      (fun j ↦ v ≫ (M.interpFormula θ).arrow ≫
        Pi.π (fun _ ↦ M.carrier) (Fin.natAdd A.arity j)))
  have hg₁ : g ≫ relabelPow M.carrier (Fin.castAdd B.arity) = u ≫ (M.interpFormula θ).arrow := by
    apply Pi.hom_ext; intro idx
    simp [g, Category.assoc]
  have hg₂ : g ≫ relabelPow M.carrier (CoherentFormula.joinVec
      (Fin.castAdd B.arity ∘ Fin.castAdd B.arity) (Fin.natAdd (A.arity + B.arity))) =
      v ≫ (M.interpFormula θ).arrow := by
    apply Pi.hom_ext; intro idx
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · simp only [Category.assoc, relabelPow_comp_π, CoherentFormula.joinVec_castAdd,
        Function.comp_apply, g, limit.lift_π, Fan.mk_π_app, Fin.addCases_left]
      have hi := congrArg (· ≫ Pi.π (fun _ : Fin A.arity ↦ M.carrier) i) hcast
      simpa [Category.assoc] using hi
    · simp [g, Category.assoc, CoherentFormula.joinVec_natAdd]
  have hfac₁ : (M.interpFormula (θ.relabel (Fin.castAdd B.arity))).Factors g := by
    rw [InternalStructure.interpFormula_relabel, pullback_factors_iff, hg₁]
    exact Subobject.factors_comp_arrow u
  have hfac₂ : (M.interpFormula (θ.relabel (CoherentFormula.joinVec
      (Fin.castAdd B.arity ∘ Fin.castAdd B.arity)
      (Fin.natAdd (A.arity + B.arity))))).Factors g := by
    rw [InternalStructure.interpFormula_relabel, pullback_factors_iff, hg₂]
    exact Subobject.factors_comp_arrow v
  have hfac_and : (M.interpFormula (.and (θ.relabel (Fin.castAdd B.arity))
      (θ.relabel (CoherentFormula.joinVec (Fin.castAdd B.arity ∘ Fin.castAdd B.arity)
        (Fin.natAdd (A.arity + B.arity)))))).Factors g := by
    rw [InternalStructure.interpFormula_and]
    exact factors_inf_intro hfac₁ hfac₂
  have hfac_eq := Subobject.factors_of_le _ (M.sound h.single_valued) hfac_and
  have heq := (eqVec_factors_iff M.toInternalStructure _ _ g).mp hfac_eq
  have hnat : u ≫ (M.interpFormula θ).arrow = v ≫ (M.interpFormula θ).arrow := by
    apply Pi.hom_ext; intro idx
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · have hi := congrArg (· ≫ Pi.π (fun _ : Fin A.arity ↦ M.carrier) i) hcast
      simpa [Category.assoc] using hi
    · have hj := heq j
      simpa [InternalStructure.interpTerm_var, g, Category.assoc] using hj
  exact (cancel_mono (M.interpFormula θ).arrow).mp hnat

private lemma strongEpi_interpGraphProj₁ (M : CoherentTheoryInterp T ℰ)
    {A B : SyntacticCoherentCat T} {θ : CoherentFormula L (A.arity + B.arity)}
    (h : IsFunctional T A.formula B.formula θ) :
    StrongEpi (interpGraphProj₁ M h) := by
  have htot := M.sound h.total
  rw [InternalStructure.interpFormula_exMany] at htot
  have hfac := Regular.strongEpiMonoFactorisation (interpGraphProj₁ M h)
  have hsub : M.interpFormula A.formula ≤
      Subobject.mk (hfac.m ≫ (M.interpFormula A.formula).arrow) := by
    have hcomp : hfac.e ≫ (hfac.m ≫ (M.interpFormula A.formula).arrow) =
        (M.interpFormula θ).arrow ≫ castAddProj M.carrier A.arity B.arity := by
      rw [← Category.assoc, hfac.fac, interpGraphProj₁_comp_arrow]
    have him : (Subobject.exists (castAddProj M.carrier A.arity B.arity)).obj
        (M.interpFormula θ) = Subobject.mk (hfac.m ≫ (M.interpFormula A.formula).arrow) := by
      rw [Subobject.exists_eq_imageSubobject]
      exact (Subobject.mk_eq_imageSubobject_of_mono hfac.e
        (hfac.m ≫ (M.interpFormula A.formula).arrow) hcomp).symm
    rwa [← him]
  have hm_top : Subobject.mk hfac.m = ⊤ := by
    refine le_antisymm le_top ?_
    refine subobject_le_of_map_le (M.interpFormula A.formula).arrow ?_
    rw [subobject_map_top_eq_mk, Subobject.mk_arrow, Subobject.map_mk]
    exact hsub
  have : IsIso hfac.m := (Subobject.isIso_iff_mk_eq_top hfac.m).mpr hm_top
  rw [← hfac.fac]
  exact strongEpi_comp hfac.e hfac.m

/-- The first graph projection `⟦θ⟧_M ⟶ ⟦A.formula⟧_M` is an isomorphism in `ℰ`. -/
instance isIso_interpGraphProj₁ (M : CoherentTheoryInterp T ℰ)
    {A B : SyntacticCoherentCat T} {θ : CoherentFormula L (A.arity + B.arity)}
    (h : IsFunctional T A.formula B.formula θ) :
    IsIso (interpGraphProj₁ M h) :=
  have := mono_interpGraphProj₁ M h
  have := strongEpi_interpGraphProj₁ M h
  isIso_of_mono_of_strongEpi (interpGraphProj₁ M h)

/-- Canonical morphism `⟦A.formula⟧_M ⟶ ⟦B.formula⟧_M` interpreting a functional formula `θ`. -/
noncomputable def interpFunctionalMap (M : CoherentTheoryInterp T ℰ)
    {A B : SyntacticCoherentCat T} {θ : CoherentFormula L (A.arity + B.arity)}
    (h : IsFunctional T A.formula B.formula θ) :
    (M.interpFormula A.formula : ℰ) ⟶ (M.interpFormula B.formula : ℰ) :=
  inv (interpGraphProj₁ M h) ≫ interpGraphProj₂ M h

lemma interpGraphProj₁_comp_interpFunctionalMap (M : CoherentTheoryInterp T ℰ)
    {A B : SyntacticCoherentCat T} {θ : CoherentFormula L (A.arity + B.arity)}
    (h : IsFunctional T A.formula B.formula θ) :
    interpGraphProj₁ M h ≫ interpFunctionalMap M h = interpGraphProj₂ M h := by
  simp [interpFunctionalMap]

lemma interpFunctionalMap_eq_of_provable (M : CoherentTheoryInterp T ℰ)
    {A B : SyntacticCoherentCat T}
    {θ₁ θ₂ : CoherentFormula L (A.arity + B.arity)}
    (h₁ : IsFunctional T A.formula B.formula θ₁)
    (h₂ : IsFunctional T A.formula B.formula θ₂)
    (hle : CoherentProvable T θ₁ θ₂) :
    interpFunctionalMap M h₁ = interpFunctionalMap M h₂ := by
  have hsub : M.interpFormula θ₁ ≤ M.interpFormula θ₂ := M.sound hle
  let inc : (M.interpFormula θ₁ : ℰ) ⟶ (M.interpFormula θ₂ : ℰ) := Subobject.ofLE _ _ hsub
  have h1 : inc ≫ interpGraphProj₁ M h₂ = interpGraphProj₁ M h₁ := by
    apply (cancel_mono (M.interpFormula A.formula).arrow).mp
    simp [inc, Category.assoc]
  have h2 : inc ≫ interpGraphProj₂ M h₂ = interpGraphProj₂ M h₁ := by
    apply (cancel_mono (M.interpFormula B.formula).arrow).mp
    simp [inc, Category.assoc]
  rw [← cancel_epi (interpGraphProj₁ M h₁), interpGraphProj₁_comp_interpFunctionalMap,
    ← h1, Category.assoc, interpGraphProj₁_comp_interpFunctionalMap, h2]

private lemma interpFunctionalMap_termTuple (M : CoherentTheoryInterp T ℰ)
    {m n : ℕ} {φ : CoherentFormula L m} {ψ : CoherentFormula L n}
    (ts : Fin n → L.Term (Fin m)) (hp : CoherentProvable T φ (ψ.subst ts)) :
    interpFunctionalMap M (A := ⟨m, φ⟩) (B := ⟨n, ψ⟩)
        (SyntacticCoherentCat.isFunctional_termTupleFormula ts hp) ≫
      (M.interpFormula ψ).arrow =
      (M.interpFormula φ).arrow ≫ M.interpSubst ts := by
  let h : IsFunctional T (⟨m, φ⟩ : SyntacticCoherentCat T).formula
      (⟨n, ψ⟩ : SyntacticCoherentCat T).formula (SyntacticCoherentCat.termTupleFormula φ ts) :=
    SyntacticCoherentCat.isFunctional_termTupleFormula (T := T) ts hp
  rw [← cancel_epi (interpGraphProj₁ M h), ← Category.assoc,
    interpGraphProj₁_comp_interpFunctionalMap, interpGraphProj₂_comp_arrow,
    ← Category.assoc, interpGraphProj₁_comp_arrow, Category.assoc]
  have hfac_eq : (M.interpFormula (eqVec (fun j ↦ (ts j).relabel (Fin.castAdd n))
      (fun j ↦ .var (Fin.natAdd m j)))).Factors
        (M.interpFormula (SyntacticCoherentCat.termTupleFormula φ ts)).arrow := by
    have hle : M.interpFormula (SyntacticCoherentCat.termTupleFormula φ ts) ≤
        M.interpFormula (eqVec (fun j ↦ (ts j).relabel (Fin.castAdd n))
          (fun j ↦ .var (Fin.natAdd m j))) := by
      rw [SyntacticCoherentCat.termTupleFormula_def, InternalStructure.interpFormula_and]
      exact inf_le_right
    exact Subobject.factors_of_le _ hle (Subobject.factors_self _)
  have heq := (eqVec_factors_iff M.toInternalStructure _ _ _).mp hfac_eq
  apply Pi.hom_ext; intro j
  have hj := heq j
  simp only [InternalStructure.interpTerm_relabel, ← castAddProj_eq_relabelPow,
    InternalStructure.interpTerm_var, Category.assoc, natAddProj_comp_π,
    InternalStructure.interpSubst_comp_π] at hj ⊢
  exact hj.symm

private lemma interpFunctionalMap_comp (M : CoherentTheoryInterp T ℰ)
    {A B C : SyntacticCoherentCat T}
    {θ₁ : CoherentFormula L (A.arity + B.arity)}
    {θ₂ : CoherentFormula L (B.arity + C.arity)}
    (h₁ : IsFunctional T A.formula B.formula θ₁)
    (h₂ : IsFunctional T B.formula C.formula θ₂) :
    interpFunctionalMap M (SyntacticCoherentCat.isFunctional_compFormula h₁ h₂) =
      interpFunctionalMap M h₁ ≫ interpFunctionalMap M h₂ := by
  let h₁₂ := SyntacticCoherentCat.isFunctional_compFormula h₁ h₂
  let φ₁₂ := CoherentFormula.and
    (θ₁.relabel (CoherentFormula.joinVec (Fin.castAdd B.arity ∘ Fin.castAdd C.arity)
      (Fin.natAdd (A.arity + C.arity))))
    (θ₂.relabel (CoherentFormula.joinVec (Fin.natAdd (A.arity + C.arity))
      (Fin.castAdd B.arity ∘ Fin.natAdd A.arity)))
  have hcomp_eq : SyntacticCoherentCat.compFormula θ₁ θ₂ =
      CoherentFormula.exMany B.arity φ₁₂ := by
    simp [SyntacticCoherentCat.compFormula_def, φ₁₂]
  let g : (M.interpFormula θ₁ : ℰ) ⟶ powObj M.carrier ((A.arity + C.arity) + B.arity) :=
    Pi.lift (Fin.addCases
      (Fin.addCases
        (fun i ↦ (M.interpFormula θ₁).arrow ≫ Pi.π (fun _ ↦ M.carrier) (Fin.castAdd B.arity i))
        (fun k ↦ interpGraphProj₂ M h₁ ≫ interpFunctionalMap M h₂ ≫
          (M.interpFormula C.formula).arrow ≫ Pi.π (fun _ ↦ M.carrier) k))
      (fun j ↦ (M.interpFormula θ₁).arrow ≫ Pi.π (fun _ ↦ M.carrier) (Fin.natAdd A.arity j)))
  have hg_θ₁ : g ≫ relabelPow M.carrier (CoherentFormula.joinVec
      (Fin.castAdd B.arity ∘ Fin.castAdd C.arity) (Fin.natAdd (A.arity + C.arity))) =
      (M.interpFormula θ₁).arrow := by
    apply Pi.hom_ext; intro idx
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · simp [g, Category.assoc, CoherentFormula.joinVec_castAdd]
    · simp [g, Category.assoc, CoherentFormula.joinVec_natAdd]
  have hg_θ₂ : g ≫ relabelPow M.carrier (CoherentFormula.joinVec
      (Fin.natAdd (A.arity + C.arity)) (Fin.castAdd B.arity ∘ Fin.natAdd A.arity)) =
      interpGraphProj₂ M h₁ ≫ inv (interpGraphProj₁ M h₂) ≫ (M.interpFormula θ₂).arrow := by
    apply Pi.hom_ext; intro idx
    refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) idx
    · simp only [Category.assoc, relabelPow_comp_π, CoherentFormula.joinVec_castAdd, g,
        limit.lift_π, Fan.mk_π_app, Fin.addCases_right]
      have hcast := congrArg (· ≫ Pi.π (fun _ : Fin B.arity ↦ M.carrier) j)
        (interpGraphProj₁_comp_arrow M h₂)
      simp only [Category.assoc, castAddProj_comp_π] at hcast
      have hinv : inv (interpGraphProj₁ M h₂) ≫ (M.interpFormula θ₂).arrow ≫
          Pi.π (fun _ ↦ M.carrier) (Fin.castAdd C.arity j) =
          (M.interpFormula B.formula).arrow ≫ Pi.π (fun _ ↦ M.carrier) j := by
        rw [← hcast, IsIso.inv_hom_id_assoc]
      rw [hinv, ← Category.assoc, interpGraphProj₂_comp_arrow, Category.assoc, natAddProj_comp_π]
    · simp only [Category.assoc, relabelPow_comp_π, CoherentFormula.joinVec_natAdd,
        Function.comp_apply, g, limit.lift_π, Fan.mk_π_app, Fin.addCases_left, Fin.addCases_right]
      have hnat := congrArg (· ≫ Pi.π (fun _ : Fin C.arity ↦ M.carrier) k)
        (interpGraphProj₂_comp_arrow M h₂)
      simp only [Category.assoc, natAddProj_comp_π] at hnat
      rw [← hnat, interpFunctionalMap, Category.assoc]
  have hfac_φ₁₂ : (M.interpFormula φ₁₂).Factors g := by
    simp only [φ₁₂, InternalStructure.interpFormula_and]
    refine factors_inf_intro ?_ ?_
    · rw [InternalStructure.interpFormula_relabel, pullback_factors_iff, hg_θ₁]
      exact Subobject.factors_self _
    · rw [InternalStructure.interpFormula_relabel, pullback_factors_iff, hg_θ₂, ← Category.assoc]
      exact Subobject.factors_comp_arrow _
  have hfac_comp : (M.interpFormula (SyntacticCoherentCat.compFormula θ₁ θ₂)).Factors
      (g ≫ castAddProj M.carrier (A.arity + C.arity) B.arity) := by
    rw [hcomp_eq, InternalStructure.interpFormula_exMany]
    have hle := Subobject.le_pullback_exists (castAddProj M.carrier (A.arity + C.arity) B.arity)
      (M.interpFormula φ₁₂)
    exact (pullback_factors_iff _ _ _).mp (Subobject.factors_of_le _ hle hfac_φ₁₂)
  let lift : (M.interpFormula θ₁ : ℰ) ⟶
      (M.interpFormula (SyntacticCoherentCat.compFormula θ₁ θ₂) : ℰ) :=
    Subobject.factorThru _ _ hfac_comp
  have hlift₁ : lift ≫ interpGraphProj₁ M h₁₂ = interpGraphProj₁ M h₁ := by
    apply (cancel_mono (M.interpFormula A.formula).arrow).mp
    rw [Category.assoc, interpGraphProj₁_comp_arrow, ← Category.assoc,
      Subobject.factorThru_arrow, interpGraphProj₁_comp_arrow]
    apply Pi.hom_ext; intro i
    simp [g, Category.assoc]
  have hlift₂ : lift ≫ interpGraphProj₂ M h₁₂ =
      interpGraphProj₂ M h₁ ≫ interpFunctionalMap M h₂ := by
    apply (cancel_mono (M.interpFormula C.formula).arrow).mp
    rw [Category.assoc, interpGraphProj₂_comp_arrow, ← Category.assoc,
      Subobject.factorThru_arrow]
    apply Pi.hom_ext; intro k
    simp [g, Category.assoc]
  rw [← cancel_epi (interpGraphProj₁ M h₁), ← Category.assoc,
    interpGraphProj₁_comp_interpFunctionalMap, ← hlift₁, Category.assoc,
    interpGraphProj₁_comp_interpFunctionalMap, hlift₂]

namespace CoherentTheoryInterp

/-- The underlying functor `SyntacticCoherentCat T ⥤ ℰ` induced by an internal `T`-interpretation
`M` in `ℰ`. -/
noncomputable abbrev toFunctor (M : CoherentTheoryInterp T ℰ) :
    SyntacticCoherentCat T ⥤ ℰ where
  obj A := (M.interpFormula A.formula : ℰ)
  map {A B} f := Quotient.liftOn f (fun r ↦ interpFunctionalMap M r.2) fun r₁ r₂ h ↦
    interpFunctionalMap_eq_of_provable M r₁.2 r₂.2 h.1
  map_id A := by
    have hid : (𝟙 A : A ⟶ A) = SyntacticCoherentCat.inclHom (.refl A.formula) :=
      (SyntacticCoherentCat.inclHom_id A.formula).symm
    rw [hid, SyntacticCoherentCat.inclHom_def, SyntacticCoherentCat.termTupleHom_def]
    change interpFunctionalMap M (A := A) (B := A)
      (SyntacticCoherentCat.isFunctional_termTupleFormula Term.var
        (by rw [CoherentFormula.subst_var]; exact .refl _)) = 𝟙 _
    apply (cancel_mono (M.interpFormula A.formula).arrow).mp
    simpa [InternalStructure.interpSubst_var] using
      interpFunctionalMap_termTuple M (φ := A.formula) (ψ := A.formula) Term.var
        (by rw [CoherentFormula.subst_var]; exact .refl _)
  map_comp {A B C} f g := by
    induction f using Quotient.inductionOn with
    | h r₁ =>
      induction g using Quotient.inductionOn with
      | h r₂ => exact interpFunctionalMap_comp M r₁.2 r₂.2

lemma toFunctor_map_mkHom (M : CoherentTheoryInterp T ℰ) {A B : SyntacticCoherentCat T}
    (θ : CoherentFormula L (A.arity + B.arity)) (h : IsFunctional T A.formula B.formula θ) :
    M.toFunctor.map (SyntacticCoherentCat.mkHom θ h) = interpFunctionalMap M h := rfl

lemma toFunctor_map_termTupleHom (M : CoherentTheoryInterp T ℰ)
    {m n : ℕ} {φ : CoherentFormula L m} {ψ : CoherentFormula L n}
    (ts : Fin n → L.Term (Fin m)) (hp : CoherentProvable T φ (ψ.subst ts)) :
    M.toFunctor.map (SyntacticCoherentCat.termTupleHom (T := T) ts hp) ≫
      (M.interpFormula ψ).arrow = (M.interpFormula φ).arrow ≫ M.interpSubst ts :=
  interpFunctionalMap_termTuple M ts hp

lemma toFunctor_map_inclHom (M : CoherentTheoryInterp T ℰ) {n : ℕ}
    {φ ψ : CoherentFormula L n} (hp : CoherentProvable T φ ψ) :
    M.toFunctor.map (SyntacticCoherentCat.inclHom (T := T) hp) ≫ (M.interpFormula ψ).arrow =
      (M.interpFormula φ).arrow := by
  simpa [SyntacticCoherentCat.inclHom_def, InternalStructure.interpSubst_var] using
    toFunctor_map_termTupleHom M Term.var (by rwa [CoherentFormula.subst_var])

private noncomputable def isTerminalToFunctorPow0 (M : CoherentTheoryInterp T ℰ) :
    IsTerminal (M.toFunctor.obj (SyntacticCoherentCat.powCtx (T := T) 0)) := by
  have : IsIso (M.interpFormula (.top : CoherentFormula L 0)).arrow := by
    rw [InternalStructure.interpFormula_top]; infer_instance
  have hiso₁ : (M.interpFormula (.top : CoherentFormula L 0) : ℰ) ≅ powObj M.carrier 0 :=
    asIso (M.interpFormula (.top : CoherentFormula L 0)).arrow
  have hterm : IsTerminal (powObj M.carrier 0) :=
    IsTerminal.ofUniqueHom (fun Y ↦ Pi.lift fun i : Fin 0 ↦ i.elim0)
      (fun Y m ↦ by apply Pi.hom_ext; intro i; exact i.elim0)
  exact hterm.ofIso hiso₁.symm

private noncomputable def isLimitToFunctorBinProd (M : CoherentTheoryInterp T ℰ)
    (A B : SyntacticCoherentCat T) :
    IsLimit (BinaryFan.mk (M.toFunctor.map (SyntacticCoherentCat.binProdFst A B))
      (M.toFunctor.map (SyntacticCoherentCat.binProdSnd A B))) := by
  have hfst : M.toFunctor.map (SyntacticCoherentCat.binProdFst A B) ≫
      (M.interpFormula A.formula).arrow =
      (M.interpFormula (SyntacticCoherentCat.binProdObj A B).formula).arrow ≫
        castAddProj M.carrier A.arity B.arity := by
    rw [SyntacticCoherentCat.binProdFst_def, toFunctor_map_termTupleHom,
      InternalStructure.interpSubst_var_comp, ← castAddProj_eq_relabelPow]
  have hsnd : M.toFunctor.map (SyntacticCoherentCat.binProdSnd A B) ≫
      (M.interpFormula B.formula).arrow =
      (M.interpFormula (SyntacticCoherentCat.binProdObj A B).formula).arrow ≫
        natAddProj M.carrier A.arity B.arity := by
    rw [SyntacticCoherentCat.binProdSnd_def, toFunctor_map_termTupleHom,
      InternalStructure.interpSubst_var_comp, ← natAddProj_eq_relabelPow]
  have hlift_fac : ∀ s : BinaryFan (M.toFunctor.obj A) (M.toFunctor.obj B),
      (M.interpFormula (SyntacticCoherentCat.binProdObj A B).formula).Factors
        (Pi.lift (Fin.addCases (motive := fun _ ↦ s.pt ⟶ M.carrier)
          (fun i ↦ s.fst ≫ (M.interpFormula A.formula).arrow ≫ Pi.π (fun _ ↦ M.carrier) i)
          (fun j ↦ s.snd ≫ (M.interpFormula B.formula).arrow ≫ Pi.π (fun _ ↦ M.carrier) j))) := by
    intro s
    let g : s.pt ⟶ powObj M.carrier (A.arity + B.arity) :=
      Pi.lift (Fin.addCases (motive := fun _ ↦ s.pt ⟶ M.carrier)
        (fun i ↦ s.fst ≫ (M.interpFormula A.formula).arrow ≫ Pi.π (fun _ ↦ M.carrier) i)
        (fun j ↦ s.snd ≫ (M.interpFormula B.formula).arrow ≫ Pi.π (fun _ ↦ M.carrier) j))
    have hg₁ : g ≫ castAddProj M.carrier A.arity B.arity =
        s.fst ≫ (M.interpFormula A.formula).arrow := by
      apply Pi.hom_ext; intro i; simp [g, Category.assoc]
    have hg₂ : g ≫ natAddProj M.carrier A.arity B.arity =
        s.snd ≫ (M.interpFormula B.formula).arrow := by
      apply Pi.hom_ext; intro j; simp [g, Category.assoc]
    simp only [InternalStructure.interpFormula_and, InternalStructure.interpFormula_relabel,
      ← castAddProj_eq_relabelPow, ← natAddProj_eq_relabelPow]
    refine factors_inf_intro ?_ ?_
    · rw [pullback_factors_iff, hg₁]; exact Subobject.factors_comp_arrow s.fst
    · rw [pullback_factors_iff, hg₂]; exact Subobject.factors_comp_arrow s.snd
  refine BinaryFan.IsLimit.mk _
    (fun {Z} f g ↦ Subobject.factorThru _ _ (hlift_fac (BinaryFan.mk f g)))
    (fun {Z} f g ↦ by
      apply (cancel_mono (M.interpFormula A.formula).arrow).mp
      simp only [BinaryFan.mk_fst]
      rw [Category.assoc, hfst, ← Category.assoc, Subobject.factorThru_arrow]
      apply Pi.hom_ext; intro i; simp [Category.assoc])
    (fun {Z} f g ↦ by
      apply (cancel_mono (M.interpFormula B.formula).arrow).mp
      simp only [BinaryFan.mk_snd]
      rw [Category.assoc, hsnd, ← Category.assoc, Subobject.factorThru_arrow]
      apply Pi.hom_ext; intro j; simp [Category.assoc])
    fun {Z} f g m hm₁ hm₂ ↦ by
      simp only [BinaryFan.mk_fst, BinaryFan.mk_snd] at hm₁ hm₂
      apply (cancel_mono (M.interpFormula (SyntacticCoherentCat.binProdObj A B).formula).arrow).mp
      rw [Subobject.factorThru_arrow]
      apply Pi.hom_ext; intro idx
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
      · have hi := congrArg (· ≫ Pi.π (fun _ : Fin A.arity ↦ M.carrier) i)
          (show m ≫ (M.interpFormula (SyntacticCoherentCat.binProdObj A B).formula).arrow ≫
              castAddProj M.carrier A.arity B.arity = f ≫ (M.interpFormula A.formula).arrow by
            rw [← hfst, ← Category.assoc, hm₁])
        simpa [Category.assoc] using hi
      · have hj := congrArg (· ≫ Pi.π (fun _ : Fin B.arity ↦ M.carrier) j)
          (show m ≫ (M.interpFormula (SyntacticCoherentCat.binProdObj A B).formula).arrow ≫
              natAddProj M.carrier A.arity B.arity = g ≫ (M.interpFormula B.formula).arrow by
            rw [← hsnd, ← Category.assoc, hm₂])
        simpa [Category.assoc] using hj

private noncomputable def isLimitToFunctorEqHom (M : CoherentTheoryInterp T ℰ)
    {A B : SyntacticCoherentCat T} (f g : A ⟶ B) :
    IsLimit (Fork.ofι (f := M.toFunctor.map f) (g := M.toFunctor.map g)
      (M.toFunctor.map (SyntacticCoherentCat.eqHomFork f g).ι) (by
        rw [← M.toFunctor.map_comp, ← M.toFunctor.map_comp, Fork.condition])) := by
  let r₁ := Quot.out f
  let r₂ := Quot.out g
  have h1out : SyntacticCoherentCat.mkHom r₁.1 r₁.2 = f := Quotient.out_eq f
  have h2out : SyntacticCoherentCat.mkHom r₂.1 r₂.2 = g := Quotient.out_eq g
  have hι : M.toFunctor.map (SyntacticCoherentCat.eqHomFork f g).ι ≫
      (M.interpFormula A.formula).arrow =
      (M.interpFormula (SyntacticCoherentCat.eqHomFormula r₁.1 r₂.1)).arrow :=
    toFunctor_map_inclHom M (SyntacticCoherentCat.eqHomFormula_le_dom r₁.2)
  have hlift_fac : ∀ s : Fork (M.toFunctor.map f) (M.toFunctor.map g),
      (M.interpFormula (SyntacticCoherentCat.eqHomFormula r₁.1 r₂.1)).Factors
        (s.ι ≫ (M.interpFormula A.formula).arrow) := by
    intro s
    have hfg : s.ι ≫ interpFunctionalMap M r₁.2 = s.ι ≫ interpFunctionalMap M r₂.2 := by
      have h1 : M.toFunctor.map f = interpFunctionalMap M r₁.2 := by
        rw [← h1out, toFunctor_map_mkHom]
      have h2 : M.toFunctor.map g = interpFunctionalMap M r₂.2 := by
        rw [← h2out, toFunctor_map_mkHom]
      rw [← h1, ← h2]
      exact s.condition
    let u₁ : s.pt ⟶ (M.interpFormula r₁.1 : ℰ) := s.ι ≫ inv (interpGraphProj₁ M r₁.2)
    let u₂ : s.pt ⟶ (M.interpFormula r₂.1 : ℰ) := s.ι ≫ inv (interpGraphProj₁ M r₂.2)
    have hu : u₁ ≫ (M.interpFormula r₁.1).arrow = u₂ ≫ (M.interpFormula r₂.1).arrow := by
      apply Pi.hom_ext; intro idx
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
      · have h1 := congrArg (· ≫ Pi.π (fun _ : Fin A.arity ↦ M.carrier) i)
          (show u₁ ≫ (M.interpFormula r₁.1).arrow ≫ castAddProj M.carrier A.arity B.arity =
              s.ι ≫ (M.interpFormula A.formula).arrow by
            rw [← interpGraphProj₁_comp_arrow M r₁.2, ← Category.assoc,
              Category.assoc s.ι, IsIso.inv_hom_id, Category.comp_id])
        have h2 := congrArg (· ≫ Pi.π (fun _ : Fin A.arity ↦ M.carrier) i)
          (show u₂ ≫ (M.interpFormula r₂.1).arrow ≫ castAddProj M.carrier A.arity B.arity =
              s.ι ≫ (M.interpFormula A.formula).arrow by
            rw [← interpGraphProj₁_comp_arrow M r₂.2, ← Category.assoc,
              Category.assoc s.ι, IsIso.inv_hom_id, Category.comp_id])
        simpa [Category.assoc] using h1.trans h2.symm
      · have h1 := congrArg (· ≫ Pi.π (fun _ : Fin B.arity ↦ M.carrier) j)
          (show u₁ ≫ (M.interpFormula r₁.1).arrow ≫ natAddProj M.carrier A.arity B.arity =
              s.ι ≫ interpFunctionalMap M r₁.2 ≫ (M.interpFormula B.formula).arrow by
            rw [← interpGraphProj₂_comp_arrow M r₁.2, ← Category.assoc, interpFunctionalMap,
              Category.assoc s.ι, Category.assoc])
        have h2 := congrArg (· ≫ Pi.π (fun _ : Fin B.arity ↦ M.carrier) j)
          (show u₂ ≫ (M.interpFormula r₂.1).arrow ≫ natAddProj M.carrier A.arity B.arity =
              s.ι ≫ interpFunctionalMap M r₂.2 ≫ (M.interpFormula B.formula).arrow by
            rw [← interpGraphProj₂_comp_arrow M r₂.2, ← Category.assoc, interpFunctionalMap,
              Category.assoc s.ι, Category.assoc])
        have h12 : s.ι ≫ interpFunctionalMap M r₁.2 ≫ (M.interpFormula B.formula).arrow =
            s.ι ≫ interpFunctionalMap M r₂.2 ≫ (M.interpFormula B.formula).arrow := by
          rw [← Category.assoc, hfg, Category.assoc]
        simpa [Category.assoc] using h1.trans (congrArg (· ≫ _) h12 |>.trans h2.symm)
    have hfac_and : (M.interpFormula (.and r₁.1 r₂.1)).Factors
        (u₁ ≫ (M.interpFormula r₁.1).arrow) := by
      rw [InternalStructure.interpFormula_and]
      exact factors_inf_intro
        (Subobject.factors_comp_arrow u₁) (by rw [hu]; exact Subobject.factors_comp_arrow u₂)
    have hcast : (u₁ ≫ (M.interpFormula r₁.1).arrow) ≫ castAddProj M.carrier A.arity B.arity =
        s.ι ≫ (M.interpFormula A.formula).arrow := by
      rw [Category.assoc, ← interpGraphProj₁_comp_arrow M r₁.2, ← Category.assoc,
        Category.assoc s.ι, IsIso.inv_hom_id, Category.comp_id]
    rw [SyntacticCoherentCat.eqHomFormula_def, InternalStructure.interpFormula_exMany, ← hcast]
    have hle := Subobject.le_pullback_exists (castAddProj M.carrier A.arity B.arity)
      (M.interpFormula (.and r₁.1 r₂.1))
    exact (pullback_factors_iff _ _ _).mp (Subobject.factors_of_le _ hle hfac_and)
  refine Fork.IsLimit.mk _
    (fun s ↦ Subobject.factorThru
      (M.interpFormula (SyntacticCoherentCat.eqHomFormula r₁.1 r₂.1)) _ (hlift_fac s))
    (fun s ↦ by
      apply (cancel_mono (M.interpFormula A.formula).arrow).mp
      change (Subobject.factorThru _ _ _ ≫ M.toFunctor.map (SyntacticCoherentCat.eqHomFork f g).ι) ≫
        (M.interpFormula A.formula).arrow = _
      rw [Category.assoc, hι]
      exact Subobject.factorThru_arrow _ _ _)
    fun s m hm ↦ by
      change m ≫ M.toFunctor.map (SyntacticCoherentCat.eqHomFork f g).ι = s.ι at hm
      apply (cancel_mono (M.interpFormula (SyntacticCoherentCat.eqHomFormula r₁.1 r₂.1)).arrow).mp
      rw [Subobject.factorThru_arrow, ← hι]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hm)

private lemma preservesFiniteLimits_toFunctor (M : CoherentTheoryInterp T ℰ) :
    PreservesFiniteLimits M.toFunctor := by
  have : PreservesLimitsOfShape (Discrete PEmpty.{1}) M.toFunctor := by
    have : PreservesLimit (Functor.empty (SyntacticCoherentCat T)) M.toFunctor :=
      preservesLimit_of_preserves_limit_cone
        (SyntacticCoherentCat.isTerminalPow0 (T := T))
        ((isLimitMapConeEmptyConeEquiv M.toFunctor _).symm (isTerminalToFunctorPow0 M))
    exact preservesLimitsOfShape_pempty_of_preservesTerminal M.toFunctor
  have : PreservesLimitsOfShape (Discrete WalkingPair) M.toFunctor := by
    refine ⟨fun {K} ↦ ?_⟩
    let A := K.obj ⟨WalkingPair.left⟩
    let B := K.obj ⟨WalkingPair.right⟩
    have : PreservesLimit (pair A B) M.toFunctor :=
      preservesLimit_of_preserves_limit_cone (SyntacticCoherentCat.isLimitBinProdFan A B)
        ((isLimitMapConeBinaryFanEquiv M.toFunctor _ _).symm (isLimitToFunctorBinProd M A B))
    exact preservesLimit_of_iso_diagram M.toFunctor (diagramIsoPair K).symm
  have : PreservesFiniteProducts M.toFunctor :=
    PreservesFiniteProducts.of_preserves_binary_and_terminal M.toFunctor
  have : PreservesLimitsOfShape WalkingParallelPair M.toFunctor := by
    refine ⟨fun {K} ↦ ?_⟩
    let f : K.obj WalkingParallelPair.zero ⟶ K.obj WalkingParallelPair.one :=
      K.map WalkingParallelPairHom.left
    let g : K.obj WalkingParallelPair.zero ⟶ K.obj WalkingParallelPair.one :=
      K.map WalkingParallelPairHom.right
    have : PreservesLimit (parallelPair f g) M.toFunctor :=
      preservesLimit_of_preserves_limit_cone (SyntacticCoherentCat.isLimitEqHomFork f g)
        ((isLimitMapConeForkEquiv M.toFunctor (SyntacticCoherentCat.eqHomFork f g).condition).symm
          (isLimitToFunctorEqHom M f g))
    exact preservesLimit_of_iso_diagram M.toFunctor (diagramIsoParallelPair K).symm
  exact preservesFiniteLimits_of_preservesEqualizers_and_finiteProducts M.toFunctor

/-- The coherent functor `SyntacticCoherentCat T ⥤ ℰ` induced by an internal `T`-interpretation
`M` in `ℰ`. -/
noncomputable def toCoherentFunctor (M : CoherentTheoryInterp T ℰ) :
    CoherentFunctor T ℰ where
  toFunctor := M.toFunctor
  preservesFiniteLimits := preservesFiniteLimits_toFunctor M
  preserves_exProj {n} φ := by
    have hcomm : M.toFunctor.map (SyntacticCoherentCat.exProjHom (T := T) φ) ≫
        (M.interpFormula (.ex φ)).arrow =
        (M.interpFormula φ).arrow ≫ dropLastProj M.carrier n := by
      have h := toFunctor_map_termTupleHom M (φ := φ) (ψ := .ex φ)
        (Term.var ∘ (Fin.castSucc : Fin n → Fin (n + 1))) (CoherentProvable.ex_weaken φ)
      rw [InternalStructure.interpSubst_var_comp] at h
      have hrd : relabelPow M.carrier (Fin.castSucc : Fin n → Fin (n + 1)) =
          dropLastProj M.carrier n := by apply Pi.hom_ext; intro i; simp
      rwa [hrd] at h
    have him : (Subobject.map (M.interpFormula (.ex φ)).arrow).obj
        (imageSubobject (M.toFunctor.map (SyntacticCoherentCat.exProjHom (T := T) φ))) =
        M.interpFormula (.ex φ) := by
      rw [subobject_map_imageSubobject, hcomm, InternalStructure.interpFormula_ex,
        Subobject.exists_eq_imageSubobject]
    refine le_antisymm le_top ?_
    refine subobject_le_of_map_le (M.interpFormula (.ex φ)).arrow ?_
    rw [subobject_map_top_eq_mk, Subobject.mk_arrow, him]
  preserves_bot n := by
    have hinc : M.toFunctor.map
          (SyntacticCoherentCat.subIncl (T := T) (.bot : CoherentFormula L n)) ≫
        (M.interpFormula (.top : CoherentFormula L n)).arrow =
        (M.interpFormula (.bot : CoherentFormula L n)).arrow :=
      toFunctor_map_inclHom M _
    have hbot : (Subobject.map (M.interpFormula (.top : CoherentFormula L n)).arrow).obj
        (imageSubobject (M.toFunctor.map (SyntacticCoherentCat.subIncl (T := T)
          (.bot : CoherentFormula L n)))) = ⊥ := by
      rw [subobject_map_imageSubobject, hinc, imageSubobject_mono, Subobject.mk_arrow,
        InternalStructure.interpFormula_bot]
    refine le_antisymm ?_ bot_le
    refine subobject_le_of_map_le (M.interpFormula (.top : CoherentFormula L n)).arrow ?_
    rw [hbot, Subobject.map_bot]
  preserves_or {n} φ ψ := by
    have hmono : ∀ χ : CoherentFormula L n,
        (Subobject.map (M.interpFormula (.top : CoherentFormula L n)).arrow).obj
          (imageSubobject (M.toFunctor.map (SyntacticCoherentCat.subIncl (T := T) χ))) =
          M.interpFormula χ := fun χ ↦ by
      rw [subobject_map_imageSubobject, toFunctor_map_inclHom, imageSubobject_mono,
        Subobject.mk_arrow]
    have : IsIso (M.interpFormula (.top : CoherentFormula L n)).arrow := by
      rw [InternalStructure.interpFormula_top]; infer_instance
    have hsup : (Subobject.map (M.interpFormula (.top : CoherentFormula L n)).arrow).obj
        (imageSubobject (M.toFunctor.map (SyntacticCoherentCat.subIncl (T := T) φ)) ⊔
          imageSubobject (M.toFunctor.map (SyntacticCoherentCat.subIncl (T := T) ψ))) =
        M.interpFormula φ ⊔ M.interpFormula ψ := by
      let e := asIso (M.interpFormula (.top : CoherentFormula L n)).arrow
      have hinv : ∀ P, (Subobject.map e.inv).obj ((Subobject.map e.hom).obj P) = P :=
        fun P ↦ le_antisymm ((Subobject.mapIso e).unitInv.app P).le
          ((Subobject.mapIso e).unit.app P).le
      have hinv' : ∀ Q, (Subobject.map e.hom).obj ((Subobject.map e.inv).obj Q) = Q :=
        fun Q ↦ le_antisymm ((Subobject.mapIso e).counit.app Q).le
          ((Subobject.mapIso e).counitInv.app Q).le
      refine le_antisymm ?_ (sup_le
        (by rw [← hmono φ]; exact (Subobject.map _).monotone le_sup_left)
        (by rw [← hmono ψ]; exact (Subobject.map _).monotone le_sup_right))
      have h1 : imageSubobject (M.toFunctor.map (SyntacticCoherentCat.subIncl (T := T) φ)) ⊔
            imageSubobject (M.toFunctor.map (SyntacticCoherentCat.subIncl (T := T) ψ)) ≤
          (Subobject.map e.inv).obj (M.interpFormula φ ⊔ M.interpFormula ψ) := by
        refine sup_le ?_ ?_
        · refine (hinv _).symm.le.trans ?_
          dsimp only [e, asIso_hom]
          rw [hmono φ]
          exact (Subobject.map _).monotone le_sup_left
        · refine (hinv _).symm.le.trans ?_
          dsimp only [e, asIso_hom]
          rw [hmono ψ]
          exact (Subobject.map _).monotone le_sup_right
      exact ((Subobject.map e.hom).monotone h1).trans (hinv' _).le
    refine le_antisymm
      (subobject_le_of_map_le (M.interpFormula (.top : CoherentFormula L n)).arrow (by
        rw [hmono (.or φ ψ), hsup, InternalStructure.interpFormula_or]))
      (subobject_le_of_map_le (M.interpFormula (.top : CoherentFormula L n)).arrow (by
        rw [hmono (.or φ ψ), hsup, InternalStructure.interpFormula_or]))

@[simp]
theorem toCoherentFunctor_toFunctor (M : CoherentTheoryInterp T ℰ) :
    M.toCoherentFunctor.toFunctor = M.toFunctor := by rfl

private lemma toFunctor_map_projHom (M : CoherentTheoryInterp T ℰ) {n : ℕ} (i : Fin n) :
    M.toFunctor.map (SyntacticCoherentCat.projHom (T := T) i) ≫
      (M.interpFormula (.top : CoherentFormula L 1)).arrow =
    (M.interpFormula (.top : CoherentFormula L n)).arrow ≫
      M.interpSubst (fun _ : Fin 1 ↦ Term.var i) := by
  have h := toFunctor_map_termTupleHom M (φ := .top) (ψ := .top)
    (fun _ : Fin 1 ↦ Term.var i) (by rw [CoherentFormula.subst_top]; exact .top_intro _)
  exact h

private lemma toFunctor_map_termHom (M : CoherentTheoryInterp T ℰ) {n : ℕ}
    (t : L.Term (Fin n)) :
    M.toFunctor.map (SyntacticCoherentCat.termHom (T := T) t) ≫
      (M.interpFormula (.top : CoherentFormula L 1)).arrow =
    (M.interpFormula (.top : CoherentFormula L n)).arrow ≫
      M.interpSubst (fun _ : Fin 1 ↦ t) := by
  have h := toFunctor_map_termTupleHom M (φ := .top) (ψ := .top)
    (fun _ : Fin 1 ↦ t) (by rw [CoherentFormula.subst_top]; exact .top_intro _)
  exact h

/-- Canonical isomorphism `evalTheoryInterp(M.toCoherentFunctor) ≅ M`. -/
noncomputable def toCoherentFunctorEvalIso (M : CoherentTheoryInterp T ℰ) :
    (evalTheoryInterp T ℰ).obj M.toCoherentFunctor ≅ M := by
  have hiso : IsIso (M.interpFormula (.top : CoherentFormula L 1)).arrow := by
    rw [InternalStructure.interpFormula_top]; infer_instance
  let e1 : (M.toCoherentFunctor.toFunctor.obj SyntacticCoherentCat.sortObj) ≅ M.carrier :=
    @asIso _ _ _ _ _ hiso ≪≫
      { hom := Pi.π (fun _ : Fin 1 ↦ M.carrier) 0
        inv := Pi.lift (fun _ : Fin 1 ↦ 𝟙 M.carrier)
        hom_inv_id := by apply Pi.hom_ext; intro i; fin_cases i; simp
        inv_hom_id := by simp }
  have hePow_hom : ∀ n : ℕ, (CoherentFunctor.ePow M.toCoherentFunctor n).hom ≫
      powMap e1.hom n = (M.interpFormula (.top : CoherentFormula L n)).arrow := by
    intro n
    apply Pi.hom_ext; intro i
    rw [Category.assoc, powMap_comp_π, ← Category.assoc, CoherentFunctor.ePow_hom_comp_π]
    dsimp only [e1, Iso.trans_hom, asIso_hom]
    rw [← Category.assoc]
    change (M.toFunctor.map (SyntacticCoherentCat.projHom (T := T) i) ≫
      (M.interpFormula (.top : CoherentFormula L 1)).arrow) ≫
      Pi.π (fun _ : Fin 1 ↦ M.carrier) 0 = _
    rw [toFunctor_map_projHom, Category.assoc, InternalStructure.interpSubst_comp_π,
      InternalStructure.interpTerm_var]
    rfl
  have hfunc : ∀ {n : ℕ} (f : L.Functions n),
      powMap e1.hom n ≫ M.interpFunc f =
      (CoherentFunctor.ePow M.toCoherentFunctor n).inv ≫
        M.toCoherentFunctor.toFunctor.map (SyntacticCoherentCat.termHom (.func f Term.var)) ≫
        e1.hom := fun {n} f ↦ by
    rw [← cancel_epi (CoherentFunctor.ePow M.toCoherentFunctor n).hom, ← Category.assoc,
      hePow_hom, Iso.hom_inv_id_assoc]
    dsimp only [e1, Iso.trans_hom, asIso_hom]
    rw [← Category.assoc]
    change _ = (M.toFunctor.map (SyntacticCoherentCat.termHom (T := T) (.func f Term.var)) ≫
      (M.interpFormula (.top : CoherentFormula L 1)).arrow) ≫
      Pi.π (fun _ : Fin 1 ↦ M.carrier) 0
    rw [toFunctor_map_termHom, Category.assoc, InternalStructure.interpSubst_comp_π,
      InternalStructure.interpTerm_func]
    have hid : Pi.lift (fun i : Fin n ↦ M.interpTerm (.var i)) = 𝟙 (powObj M.carrier n) := by
      apply Pi.hom_ext; intro i; simp
    rw [hid, Category.id_comp]
    rfl
  have hiso_pow : ∀ n : ℕ, IsIso (powMap e1.hom n) := fun n ↦
    ⟨powMap e1.inv n,
      by rw [← powMap_comp, Iso.hom_inv_id, powMap_id],
      by rw [← powMap_comp, Iso.inv_hom_id, powMap_id]⟩
  refine
    { hom :=
        { toHom := e1.hom
          map_func := fun {n} f ↦ by
            change powMap e1.hom n ≫ M.interpFunc f =
              ((M.toCoherentFunctor.ePow n).inv ≫
                M.toCoherentFunctor.toFunctor.map (SyntacticCoherentCat.termHom (.func f Term.var)))
                ≫ e1.hom
            rw [Category.assoc]
            exact hfunc f
          map_rel := fun {n} r ↦ by
            have hfac : ((Subobject.pullback (powMap e1.hom n)).obj (M.interpRel r)).Factors
                (M.toCoherentFunctor.toFunctor.map
                  (SyntacticCoherentCat.subIncl (T := T) (.rel r Term.var)) ≫
                  (CoherentFunctor.ePow M.toCoherentFunctor n).hom) := by
              rw [pullback_factors_iff, Category.assoc, hePow_hom]
              change (M.interpRel r).Factors
                (M.toFunctor.map (SyntacticCoherentCat.subIncl (T := T) (.rel r Term.var)) ≫
                  (M.interpFormula (.top : CoherentFormula L n)).arrow)
              rw [toFunctor_map_inclHom]
              have hr : M.interpFormula (.rel r Term.var) = M.interpRel r := by
                rw [InternalStructure.interpFormula_rel, InternalStructure.interpSubst_var,
                  Subobject.pullback_id]
              exact Subobject.factors_of_le _ hr.le (Subobject.factors_self _)
            exact Subobject.mk_le_of_comm (Subobject.factorThru _ _ hfac)
              (Subobject.factorThru_arrow _ _ _) }
      inv :=
        { toHom := e1.inv
          map_func := fun {n} f ↦ by
            have := hiso_pow n
            change powMap e1.inv n ≫
              ((M.toCoherentFunctor.ePow n).inv ≫
                M.toCoherentFunctor.toFunctor.map (SyntacticCoherentCat.termHom (.func f Term.var)))
              = M.interpFunc f ≫ e1.inv
            rw [← cancel_mono e1.hom, Category.assoc, Category.assoc, Category.assoc,
              Iso.inv_hom_id, Category.comp_id, ← cancel_epi (powMap e1.hom n), ← Category.assoc,
              ← powMap_comp, Iso.hom_inv_id, powMap_id, Category.id_comp]
            exact (hfunc f).symm
          map_rel := fun {n} r ↦ by
            have hr : M.interpFormula (.rel r Term.var) = M.interpRel r := by
              rw [InternalStructure.interpFormula_rel, InternalStructure.interpSubst_var,
                Subobject.pullback_id]
            have hfac : (Subobject.mk (M.toCoherentFunctor.toFunctor.map
                (SyntacticCoherentCat.subIncl (T := T) (.rel r Term.var)) ≫
                (CoherentFunctor.ePow M.toCoherentFunctor n).hom)).Factors
                ((M.interpRel r).arrow ≫ powMap e1.inv n) := by
              refine (Subobject.mk_factors_iff _ _).mpr
                ⟨(Subobject.isoOfEq _ _ hr).inv, ?_⟩
              dsimp only [MonoOver.mk_arrow]
              have := hiso_pow n
              apply (cancel_mono (powMap e1.hom n)).mp
              calc
                ((Subobject.isoOfEq _ _ hr).inv ≫
                    (M.toCoherentFunctor.toFunctor.map
                      (SyntacticCoherentCat.subIncl (T := T) (.rel r Term.var)) ≫
                      (CoherentFunctor.ePow M.toCoherentFunctor n).hom)) ≫
                    powMap e1.hom n
                    = (Subobject.isoOfEq _ _ hr).inv ≫
                        (M.toCoherentFunctor.toFunctor.map
                          (SyntacticCoherentCat.subIncl (T := T) (.rel r Term.var)) ≫
                          ((CoherentFunctor.ePow M.toCoherentFunctor n).hom ≫
                            powMap e1.hom n)) :=
                      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
                _ = (Subobject.isoOfEq _ _ hr).inv ≫
                        (M.toFunctor.map
                          (SyntacticCoherentCat.subIncl (T := T) (.rel r Term.var)) ≫
                          (M.interpFormula (.top : CoherentFormula L n)).arrow) := by
                      rw [hePow_hom]; rfl
                _ = (M.interpRel r).arrow := by
                      rw [toFunctor_map_inclHom]; exact Subobject.ofLE_arrow _
                _ = ((M.interpRel r).arrow ≫ powMap e1.inv n) ≫ powMap e1.hom n := by
                      rw [Category.assoc, ← powMap_comp, Iso.inv_hom_id, powMap_id,
                        Category.comp_id]
            exact Subobject.le_of_factors ((pullback_factors_iff _ _ _).mpr hfac) }
      hom_inv_id := by apply CoherentTheoryInterp.Hom.ext; exact e1.hom_inv_id
      inv_hom_id := by apply CoherentTheoryInterp.Hom.ext; exact e1.inv_hom_id }

end CoherentTheoryInterp

end GraphSemantics

/-! ### Fullness, Faithfulness, Essential Surjectivity, and Categorical Equivalence -/

section Equivalence

variable {L : FirstOrder.Language.{u, v}} (T : CoherentTheory L)
variable (ℰ : Type w) [Category.{w'} ℰ] [Regular ℰ] [HasFiniteCoproducts ℰ]
  [InitialMonoClass ℰ] [IsCoherentCategory ℰ]

/-- `evalTheoryInterp T ℰ` is faithful. -/
instance evalTheoryInterp_faithful : (evalTheoryInterp T ℰ).Faithful where
  map_injective {F G} α β h := by
    have hsort : α.toNatTrans.app SyntacticCoherentCat.sortObj =
        β.toNatTrans.app SyntacticCoherentCat.sortObj :=
      congrArg CoherentTheoryInterp.Hom.toHom h
    have hpow : ∀ n : ℕ, α.toNatTrans.app (SyntacticCoherentCat.powCtx n) =
        β.toNatTrans.app (SyntacticCoherentCat.powCtx n) := fun n ↦ by
      apply (cancel_mono (CoherentFunctor.ePow G n).hom).mp
      rw [CoherentFunctor.ePow_natural, CoherentFunctor.ePow_natural, hsort]
    apply CoherentFunctor.Hom.ext
    ext A
    apply (cancel_mono (G.toFunctor.map (SyntacticCoherentCat.subIncl A.formula))).mp
    rw [← α.toNatTrans.naturality, ← β.toNatTrans.naturality, hpow A.arity]

private lemma graphProj₁_comp_subIncl {T : CoherentTheory L} {A B : SyntacticCoherentCat T}
    {θ : CoherentFormula L (A.arity + B.arity)}
    (h : IsFunctional T A.formula B.formula θ) :
    SyntacticCoherentCat.graphProj₁ h ≫ SyntacticCoherentCat.subIncl A.formula =
      SyntacticCoherentCat.subIncl θ ≫
        SyntacticCoherentCat.substHom
          (Term.var ∘ (Fin.castAdd B.arity : Fin A.arity → Fin (A.arity + B.arity))) := by
  let σ : Fin A.arity → L.Term (Fin (A.arity + B.arity)) :=
    Term.var ∘ (Fin.castAdd B.arity : Fin A.arity → Fin (A.arity + B.arity))
  have hL : SyntacticCoherentCat.graphProj₁ h ≫ SyntacticCoherentCat.subIncl A.formula =
      SyntacticCoherentCat.termTupleHom (T := T) (φ := θ) (ψ := .top) σ (.top_intro _) := by
    rw [SyntacticCoherentCat.graphProj₁_eq_termTupleHom, SyntacticCoherentCat.subIncl_def,
      SyntacticCoherentCat.inclHom_def, SyntacticCoherentCat.termTupleHom_comp]
    rfl
  have hsub : SyntacticCoherentCat.substHom (T := T) σ =
      SyntacticCoherentCat.termTupleHom (T := T) (φ := .top) (ψ := .top) σ
        (by rw [CoherentFormula.subst_top]; exact .top_intro _) := rfl
  have hR : SyntacticCoherentCat.subIncl θ ≫ SyntacticCoherentCat.substHom (T := T) σ =
      SyntacticCoherentCat.termTupleHom (T := T) (φ := θ) (ψ := .top) σ (.top_intro _) := by
    rw [SyntacticCoherentCat.subIncl_def, SyntacticCoherentCat.inclHom_def, hsub,
      SyntacticCoherentCat.termTupleHom_comp]
    rfl
  exact hL.trans hR.symm

private lemma graphProj₂_comp_subIncl {T : CoherentTheory L} {A B : SyntacticCoherentCat T}
    {θ : CoherentFormula L (A.arity + B.arity)}
    (h : IsFunctional T A.formula B.formula θ) :
    SyntacticCoherentCat.graphProj₂ h ≫ SyntacticCoherentCat.subIncl B.formula =
      SyntacticCoherentCat.subIncl θ ≫
        SyntacticCoherentCat.substHom
          (Term.var ∘ (Fin.natAdd A.arity : Fin B.arity → Fin (A.arity + B.arity))) := by
  let σ : Fin B.arity → L.Term (Fin (A.arity + B.arity)) :=
    Term.var ∘ (Fin.natAdd A.arity : Fin B.arity → Fin (A.arity + B.arity))
  have hL : SyntacticCoherentCat.graphProj₂ h ≫ SyntacticCoherentCat.subIncl B.formula =
      SyntacticCoherentCat.termTupleHom (T := T) (φ := θ) (ψ := .top) σ (.top_intro _) := by
    rw [SyntacticCoherentCat.graphProj₂_eq_termTupleHom, SyntacticCoherentCat.subIncl_def,
      SyntacticCoherentCat.inclHom_def, SyntacticCoherentCat.termTupleHom_comp]
    rfl
  have hsub : SyntacticCoherentCat.substHom (T := T) σ =
      SyntacticCoherentCat.termTupleHom (T := T) (φ := .top) (ψ := .top) σ
        (by rw [CoherentFormula.subst_top]; exact .top_intro _) := rfl
  have hR : SyntacticCoherentCat.subIncl θ ≫ SyntacticCoherentCat.substHom (T := T) σ =
      SyntacticCoherentCat.termTupleHom (T := T) (φ := θ) (ψ := .top) σ (.top_intro _) := by
    rw [SyntacticCoherentCat.subIncl_def, SyntacticCoherentCat.inclHom_def, hsub,
      SyntacticCoherentCat.termTupleHom_comp]
    rfl
  exact hL.trans hR.symm

private lemma isIso_map_graphProj₁ {T : CoherentTheory L}
    (F : CoherentFunctor T ℰ) {A B : SyntacticCoherentCat T}
    {θ : CoherentFormula L (A.arity + B.arity)}
    (h : IsFunctional T A.formula B.formula θ) :
    IsIso (F.toFunctor.map (SyntacticCoherentCat.graphProj₁ h)) := by
  have hθ := F.toInternalStructure_interpFormula θ
  have hA := F.toInternalStructure_interpFormula A.formula
  let eθ : F.toFunctor.obj ⟨A.arity + B.arity, θ⟩ ≅
      (F.toCoherentTheoryInterp.interpFormula θ : ℰ) :=
    (Subobject.underlyingIso (F.toFunctor.map (SyntacticCoherentCat.subIncl θ) ≫
      (CoherentFunctor.ePow F (A.arity + B.arity)).hom)).symm ≪≫
      Subobject.isoOfEq _ _ hθ.symm
  let eA : F.toFunctor.obj A ≅ (F.toCoherentTheoryInterp.interpFormula A.formula : ℰ) :=
    (Subobject.underlyingIso (F.toFunctor.map (SyntacticCoherentCat.subIncl A.formula) ≫
      (CoherentFunctor.ePow F A.arity).hom)).symm ≪≫
      Subobject.isoOfEq _ _ hA.symm
  have hsq : F.toFunctor.map (SyntacticCoherentCat.graphProj₁ h) ≫ eA.hom =
      eθ.hom ≫ interpGraphProj₁ F.toCoherentTheoryInterp h := by
    apply (cancel_mono (F.toCoherentTheoryInterp.interpFormula A.formula).arrow).mp
    rw [Category.assoc, Category.assoc, interpGraphProj₁_comp_arrow]
    have heA : eA.hom ≫ (F.toCoherentTheoryInterp.interpFormula A.formula).arrow =
        F.toFunctor.map (SyntacticCoherentCat.subIncl A.formula) ≫
          (CoherentFunctor.ePow F A.arity).hom := by
      dsimp only [eA, Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc, Subobject.isoOfEq_hom, Subobject.ofLE_arrow,
        Subobject.underlyingIso_arrow]
    have heθ : eθ.hom ≫ (F.toCoherentTheoryInterp.interpFormula θ).arrow =
        F.toFunctor.map (SyntacticCoherentCat.subIncl θ) ≫
          (CoherentFunctor.ePow F (A.arity + B.arity)).hom := by
      dsimp only [eθ, Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc, Subobject.isoOfEq_hom, Subobject.ofLE_arrow,
        Subobject.underlyingIso_arrow]
    rw [heA, ← Category.assoc, ← Category.assoc eθ.hom, heθ, Category.assoc]
    have hcast : (CoherentFunctor.ePow F (A.arity + B.arity)).hom ≫
        castAddProj (F.toFunctor.obj SyntacticCoherentCat.sortObj) A.arity B.arity =
        F.toFunctor.map (SyntacticCoherentCat.substHom (T := T)
          (Term.var ∘ (Fin.castAdd B.arity : Fin A.arity → Fin (A.arity + B.arity)))) ≫
          (CoherentFunctor.ePow F A.arity).hom := by
      have hs := F.toInternalStructure_interpSubst
        (Term.var ∘ (Fin.castAdd B.arity : Fin A.arity → Fin (A.arity + B.arity)))
      rw [InternalStructure.interpSubst_var_comp, ← castAddProj_eq_relabelPow] at hs
      exact hs
    rw [Category.assoc (F.toFunctor.map (SyntacticCoherentCat.subIncl θ)), hcast,
      ← Category.assoc, ← Category.assoc (F.toFunctor.map (SyntacticCoherentCat.subIncl θ)),
      ← Functor.map_comp, ← Functor.map_comp, graphProj₁_comp_subIncl]
  have hcomp_eq : F.toFunctor.map (SyntacticCoherentCat.graphProj₁ h) =
      eθ.hom ≫ interpGraphProj₁ F.toCoherentTheoryInterp h ≫ eA.inv := by
    rw [← Category.assoc, ← hsq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hcomp_eq]
  infer_instance

/-- `evalTheoryInterp T ℰ` is full. -/
noncomputable instance evalTheoryInterp_full : (evalTheoryInterp T ℰ).Full where
  map_surjective {F G} h := by
    change F.toCoherentTheoryInterp ⟶ G.toCoherentTheoryInterp at h
    have hcomp_fac : ∀ A : SyntacticCoherentCat T,
        ∃ u : F.toFunctor.obj A ⟶ G.toFunctor.obj A,
          u ≫ G.toFunctor.map (SyntacticCoherentCat.subIncl A.formula) ≫
            (CoherentFunctor.ePow G A.arity).hom =
          F.toFunctor.map (SyntacticCoherentCat.subIncl A.formula) ≫
            (CoherentFunctor.ePow F A.arity).hom ≫ powMap h.toHom A.arity := fun A ↦ by
      have hf := CoherentTheoryInterp.Hom.map_formula h A.formula
      rw [F.toInternalStructure_interpFormula, G.toInternalStructure_interpFormula] at hf
      have hfac := (pullback_factors_iff _ _ _).mp
        (Subobject.factors_of_le _ hf (Subobject.mk_factors_self _))
      obtain ⟨u, hu⟩ : ∃ u : F.toFunctor.obj A ⟶ G.toFunctor.obj A,
          u ≫ (G.toFunctor.map (SyntacticCoherentCat.subIncl A.formula) ≫
            (CoherentFunctor.ePow G A.arity).hom) =
          (F.toFunctor.map (SyntacticCoherentCat.subIncl A.formula) ≫
            (CoherentFunctor.ePow F A.arity).hom) ≫ powMap h.toHom A.arity :=
        (Subobject.mk_factors_iff _ _).mp hfac
      exact ⟨u, by simpa [Category.assoc] using hu⟩
    choose app happ using hcomp_fac
    have hnat_proj : ∀ {A B : SyntacticCoherentCat T}
        {θ : CoherentFormula L (A.arity + B.arity)}
        (hθ : IsFunctional T A.formula B.formula θ),
        (F.toFunctor.map (SyntacticCoherentCat.graphProj₁ hθ) ≫ app A =
          app ⟨A.arity + B.arity, θ⟩ ≫ G.toFunctor.map (SyntacticCoherentCat.graphProj₁ hθ)) ∧
        (F.toFunctor.map (SyntacticCoherentCat.graphProj₂ hθ) ≫ app B =
          app ⟨A.arity + B.arity, θ⟩ ≫ G.toFunctor.map (SyntacticCoherentCat.graphProj₂ hθ)) := by
      intro A B θ hθ
      have hsub₁ : ∀ (K : CoherentFunctor T ℰ),
          K.toFunctor.map (SyntacticCoherentCat.graphProj₁ hθ) ≫
            K.toFunctor.map (SyntacticCoherentCat.subIncl A.formula) ≫
            (CoherentFunctor.ePow K A.arity).hom =
          K.toFunctor.map (SyntacticCoherentCat.subIncl θ) ≫
            (CoherentFunctor.ePow K (A.arity + B.arity)).hom ≫
            castAddProj (K.toFunctor.obj SyntacticCoherentCat.sortObj) A.arity B.arity := by
        intro K
        have hcast := K.toInternalStructure_interpSubst
          (Term.var ∘ (Fin.castAdd B.arity : Fin A.arity → Fin (A.arity + B.arity)))
        rw [InternalStructure.interpSubst_var_comp, ← castAddProj_eq_relabelPow] at hcast
        rw [hcast, ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
          graphProj₁_comp_subIncl]
      have hsub₂ : ∀ (K : CoherentFunctor T ℰ),
          K.toFunctor.map (SyntacticCoherentCat.graphProj₂ hθ) ≫
            K.toFunctor.map (SyntacticCoherentCat.subIncl B.formula) ≫
            (CoherentFunctor.ePow K B.arity).hom =
          K.toFunctor.map (SyntacticCoherentCat.subIncl θ) ≫
            (CoherentFunctor.ePow K (A.arity + B.arity)).hom ≫
            natAddProj (K.toFunctor.obj SyntacticCoherentCat.sortObj) A.arity B.arity := by
        intro K
        have hnat := K.toInternalStructure_interpSubst
          (Term.var ∘ (Fin.natAdd A.arity : Fin B.arity → Fin (A.arity + B.arity)))
        rw [InternalStructure.interpSubst_var_comp, ← natAddProj_eq_relabelPow] at hnat
        rw [hnat, ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
          graphProj₂_comp_subIncl]
      refine ⟨?_, ?_⟩
      · apply (cancel_mono (G.toFunctor.map (SyntacticCoherentCat.subIncl A.formula) ≫
            (CoherentFunctor.ePow G A.arity).hom)).mp
        calc
          (F.toFunctor.map (SyntacticCoherentCat.graphProj₁ hθ) ≫ app A) ≫
              G.toFunctor.map (SyntacticCoherentCat.subIncl A.formula) ≫
              (CoherentFunctor.ePow G A.arity).hom
              = F.toFunctor.map (SyntacticCoherentCat.graphProj₁ hθ) ≫
                  F.toFunctor.map (SyntacticCoherentCat.subIncl A.formula) ≫
                  (CoherentFunctor.ePow F A.arity).hom ≫ powMap h.toHom A.arity := by
                rw [Category.assoc, happ A]
          _ = (F.toFunctor.map (SyntacticCoherentCat.graphProj₁ hθ) ≫
                  F.toFunctor.map (SyntacticCoherentCat.subIncl A.formula) ≫
                  (CoherentFunctor.ePow F A.arity).hom) ≫ powMap h.toHom A.arity := by
                simp only [Category.assoc]
          _ = F.toFunctor.map (SyntacticCoherentCat.subIncl θ) ≫
                  (CoherentFunctor.ePow F (A.arity + B.arity)).hom ≫
                  (castAddProj (F.toFunctor.obj SyntacticCoherentCat.sortObj) A.arity B.arity ≫
                    powMap h.toHom A.arity) := by
                rw [hsub₁ F]; simp only [Category.assoc]
          _ = F.toFunctor.map (SyntacticCoherentCat.subIncl θ) ≫
                  (CoherentFunctor.ePow F (A.arity + B.arity)).hom ≫
                  (powMap h.toHom (A.arity + B.arity) ≫
                    castAddProj (G.toFunctor.obj SyntacticCoherentCat.sortObj)
                      A.arity B.arity) := by
                rw [castAddProj_eq_relabelPow, castAddProj_eq_relabelPow,
                  ← powMap_comp_relabelPow h.toHom (Fin.castAdd B.arity)]
          _ = (app ⟨A.arity + B.arity, θ⟩ ≫ G.toFunctor.map (SyntacticCoherentCat.subIncl θ) ≫
                  (CoherentFunctor.ePow G (A.arity + B.arity)).hom) ≫
                  castAddProj (G.toFunctor.obj SyntacticCoherentCat.sortObj) A.arity B.arity := by
                rw [happ ⟨A.arity + B.arity, θ⟩]; simp only [Category.assoc]
          _ = (app ⟨A.arity + B.arity, θ⟩ ≫
                  G.toFunctor.map (SyntacticCoherentCat.graphProj₁ hθ)) ≫
                  G.toFunctor.map (SyntacticCoherentCat.subIncl A.formula) ≫
                  (CoherentFunctor.ePow G A.arity).hom := by
                rw [Category.assoc, Category.assoc, ← hsub₁ G]; simp only [Category.assoc]
      · apply (cancel_mono (G.toFunctor.map (SyntacticCoherentCat.subIncl B.formula) ≫
            (CoherentFunctor.ePow G B.arity).hom)).mp
        calc
          (F.toFunctor.map (SyntacticCoherentCat.graphProj₂ hθ) ≫ app B) ≫
              G.toFunctor.map (SyntacticCoherentCat.subIncl B.formula) ≫
              (CoherentFunctor.ePow G B.arity).hom
              = F.toFunctor.map (SyntacticCoherentCat.graphProj₂ hθ) ≫
                  F.toFunctor.map (SyntacticCoherentCat.subIncl B.formula) ≫
                  (CoherentFunctor.ePow F B.arity).hom ≫ powMap h.toHom B.arity := by
                rw [Category.assoc, happ B]
          _ = (F.toFunctor.map (SyntacticCoherentCat.graphProj₂ hθ) ≫
                  F.toFunctor.map (SyntacticCoherentCat.subIncl B.formula) ≫
                  (CoherentFunctor.ePow F B.arity).hom) ≫ powMap h.toHom B.arity := by
                simp only [Category.assoc]
          _ = F.toFunctor.map (SyntacticCoherentCat.subIncl θ) ≫
                  (CoherentFunctor.ePow F (A.arity + B.arity)).hom ≫
                  (natAddProj (F.toFunctor.obj SyntacticCoherentCat.sortObj) A.arity B.arity ≫
                    powMap h.toHom B.arity) := by
                rw [hsub₂ F]; simp only [Category.assoc]
          _ = F.toFunctor.map (SyntacticCoherentCat.subIncl θ) ≫
                  (CoherentFunctor.ePow F (A.arity + B.arity)).hom ≫
                  (powMap h.toHom (A.arity + B.arity) ≫
                    natAddProj (G.toFunctor.obj SyntacticCoherentCat.sortObj) A.arity B.arity) := by
                rw [natAddProj_eq_relabelPow, natAddProj_eq_relabelPow,
                  ← powMap_comp_relabelPow h.toHom (Fin.natAdd A.arity)]
          _ = (app ⟨A.arity + B.arity, θ⟩ ≫ G.toFunctor.map (SyntacticCoherentCat.subIncl θ) ≫
                  (CoherentFunctor.ePow G (A.arity + B.arity)).hom) ≫
                  natAddProj (G.toFunctor.obj SyntacticCoherentCat.sortObj) A.arity B.arity := by
                rw [happ ⟨A.arity + B.arity, θ⟩]; simp only [Category.assoc]
          _ = (app ⟨A.arity + B.arity, θ⟩ ≫
                  G.toFunctor.map (SyntacticCoherentCat.graphProj₂ hθ)) ≫
                  G.toFunctor.map (SyntacticCoherentCat.subIncl B.formula) ≫
                  (CoherentFunctor.ePow G B.arity).hom := by
                rw [Category.assoc, Category.assoc, ← hsub₂ G]; simp only [Category.assoc]
    refine ⟨⟨{ app := app, naturality := fun {A B} f ↦ ?_ }⟩, ?_⟩
    · induction f using Quotient.inductionOn with
      | h r =>
        change F.toFunctor.map (SyntacticCoherentCat.mkHom r.1 r.2) ≫ app B =
          app A ≫ G.toFunctor.map (SyntacticCoherentCat.mkHom r.1 r.2)
        have := isIso_map_graphProj₁ ℰ F r.2
        apply (cancel_epi (F.toFunctor.map (SyntacticCoherentCat.graphProj₁ r.2))).mp
        rw [← Category.assoc, ← Functor.map_comp, SyntacticCoherentCat.graphProj₁_comp_mkHom,
          (hnat_proj r.2).2, ← Category.assoc, (hnat_proj r.2).1, Category.assoc,
          ← Functor.map_comp, SyntacticCoherentCat.graphProj₁_comp_mkHom]
    · apply CoherentTheoryInterp.Hom.ext
      have hs := happ SyntacticCoherentCat.sortObj
      have htop : SyntacticCoherentCat.subIncl (T := T) (.top : CoherentFormula L 1) = 𝟙 _ :=
        SyntacticCoherentCat.inclHom_id _
      rw [htop, F.toFunctor.map_id, G.toFunctor.map_id, Category.id_comp, Category.id_comp] at hs
      have h1 := congrArg
        (· ≫ Pi.π (fun _ : Fin 1 ↦ G.toFunctor.obj SyntacticCoherentCat.sortObj) 0) hs
      rw [Category.assoc, CoherentFunctor.ePow_hom_comp_π, Category.assoc, powMap_comp_π,
        ← Category.assoc, CoherentFunctor.ePow_hom_comp_π] at h1
      have hp0 : SyntacticCoherentCat.projHom (T := T) (0 : Fin 1) =
          𝟙 SyntacticCoherentCat.sortObj := by
        rw [SyntacticCoherentCat.projHom_def,
          ← SyntacticCoherentCat.inclHom_id (.top : CoherentFormula L 1),
          SyntacticCoherentCat.inclHom_def]
        congr 1; funext i; fin_cases i; rfl
      simpa [hp0, F.toFunctor.map_id, G.toFunctor.map_id] using h1

/-- `evalTheoryInterp T ℰ` is essentially surjective. -/
instance evalTheoryInterp_essSurj : (evalTheoryInterp T ℰ).EssSurj where
  mem_essImage M := ⟨M.toCoherentFunctor, ⟨M.toCoherentFunctorEvalIso⟩⟩

/-- **Categorical Equivalence Between Coherent Functors and Internal Models**:
for any first-order coherent theory `T` and coherent category `ℰ`, evaluation at the generic sort
yields an equivalence of categories `CoherentFunctor T ℰ ≌ CoherentTheoryInterp T ℰ`. -/
noncomputable def syntacticCoherentCatModelsEquivFunctors :
    CoherentFunctor T ℰ ≌ CoherentTheoryInterp T ℰ :=
  have : (evalTheoryInterp T ℰ).IsEquivalence := {}
  (evalTheoryInterp T ℰ).asEquivalence

/-- Evaluation at the generic sort object is an equivalence of categories between coherent functors
`SyntacticCoherentCat T ⥤ ℰ` and internal `T`-models in `ℰ`. -/
theorem syntacticCoherentCat_modelsEquivFunctors :
    (evalTheoryInterp T ℰ).IsEquivalence :=
  {}

end Equivalence

end PaperLib.Logic.KripkeJoyalGentzenBuchi
