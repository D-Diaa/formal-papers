module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Condensed.AB
public import Mathlib.Condensed.Light.InternallyProjective

import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Sites.Subcanonical
import Mathlib.Condensed.Discrete.Module
import Mathlib.Condensed.Epi
import Mathlib.Condensed.Functors
import Mathlib.Condensed.Light.Sequence
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Grothendieck AB Axioms, Stonean Projective Generators, and Null-Sequence Free Modules

This module develops four foundational pillars of condensed and light condensed abelian groups
and modules under standard Lean axioms:

1. **Grothendieck AB Axioms (`AB3`, `AB3*`, `AB4`, `AB4*`, `AB5`) on `CondensedAb` and
   `CondensedMod R`**: we establish small coproducts and products, exactness of evaluation
   functors at extremally disconnected (`Stonean`) test objects, explicit preservation of
   epimorphisms by arbitrary small products via `Stonean` evaluations, preservation of
   monomorphisms by arbitrary small coproducts, and the unified package
   `condensedAb_ab5_exact_product` proving exactness of products and filtered colimits on short
   exact sequences.
2. **Projective Generators `ℤ[S]` for `S : Stonean`**: we characterize the free condensed
   `R`-module and free condensed abelian group on an extremally disconnected space via natural
   additive Yoneda equivalences, prove that each `ℤ[S]` is projective, show that the family
   `{ℤ[S]}` is separating, and construct an explicit epimorphism from a coproduct of copies of
   `ℤ[S]` onto any condensed abelian group (yielding `EnoughProjectives`).
3. **Internal-Hom Adjunction on `LightCondMod R`**: we package the symmetric monoidal closed
   adjunction `(A ⊗ B ⟶ C) ≃+ (A ⟶ (B ⟶[LightCondMod R] C))` as a natural additive equivalence
   in all three variables, prove the explicit `S`-sections characterization
   `(B ⟶[LightCondMod R] C)(S) ≃+ (B ⊗ R[S] ⟶ C)` with naturality, and establish the
   free-tensor compatibility isomorphism `R[S] ⊗ R[T] ≅ R[S × T]`.
4. **Convergent-Sequence Probes `ℕ ∪ {∞}` and Null-Sequence Free Generators
   `P = R[ℕ ∪ {∞}] / R[∞]`**: we construct the point-at-infinity inclusion and augmentation on
   `R[ℕ ∪ {∞}]`, define the quotient null-sequence free module
   `nullSequenceFreeModule R = cokernel (R[*] ⟶ R[ℕ ∪ {∞}])`, construct the canonical split
   short exact sequence, retract, kernel identification, and biproduct splitting
   `R[ℕ ∪ {∞}] ≅ R[*] ⊞ P`, prove `nullSequenceFreeModule_internallyProjective`, characterize
   morphisms out of `P` as null sequences in `M(ℕ ∪ {∞})`, and exhibit a non-zero null-sequence
   probe into discrete `ℤ` showing `nullSequenceFreeAb` is non-zero.
-/

public section

universe u

open CategoryTheory Category Limits Opposite MonoidalCategory
open LightProfinite OnePoint

namespace PaperLib.Condensed.PyknoticSixFunctors

/-!
## 1. Grothendieck AB Axioms and Stonean Evaluation Exactness
-/

section GrothendieckAB

variable (R : Type (u + 1)) [Ring R]

/-- The category `CondensedMod.{u} R` has all small coproducts (Grothendieck axiom AB3). -/
theorem condensedMod_hasCoproducts : HasCoproducts.{u + 1} (CondensedMod.{u} R) :=
  inferInstance

/-- The category `CondensedMod.{u} R` has all small products (Grothendieck axiom AB3*). -/
theorem condensedMod_hasProducts : HasProducts.{u + 1} (CondensedMod.{u} R) :=
  inferInstance

/-- The category `CondensedAb.{u}` has all small coproducts (Grothendieck axiom AB3). -/
theorem condensedAb_hasCoproducts : HasCoproducts.{u + 1} (CondensedAb.{u}) :=
  condensedMod_hasCoproducts (ULift ℤ)

/-- The category `CondensedAb.{u}` has all small products (Grothendieck axiom AB3*). -/
theorem condensedAb_hasProducts : HasProducts.{u + 1} (CondensedAb.{u}) :=
  condensedMod_hasProducts (ULift ℤ)

/-- `CondensedMod.{u} R` satisfies Grothendieck axiom AB4 (exact small coproducts). -/
theorem condensedMod_ab4 : AB4 (CondensedMod.{u} R) :=
  inferInstance

/-- `CondensedMod.{u} R` satisfies Grothendieck axiom AB4* (exact small products). -/
theorem condensedMod_ab4Star : AB4Star (CondensedMod.{u} R) :=
  inferInstance

/-- `CondensedMod.{u} R` satisfies Grothendieck axiom AB5 (exact small filtered colimits). -/
theorem condensedMod_ab5 : AB5 (CondensedMod.{u} R) :=
  inferInstance

/-- `CondensedAb.{u}` satisfies Grothendieck axiom AB4 (exact small coproducts). -/
theorem condensedAb_ab4 : AB4 (CondensedAb.{u}) :=
  condensedMod_ab4 (ULift ℤ)

/-- `CondensedAb.{u}` satisfies Grothendieck axiom AB4* (exact small products). -/
theorem condensedAb_ab4Star : AB4Star (CondensedAb.{u}) :=
  condensedMod_ab4Star (ULift ℤ)

/-- `CondensedAb.{u}` satisfies Grothendieck axiom AB5 (exact small filtered colimits). -/
theorem condensedAb_ab5 : AB5 (CondensedAb.{u}) :=
  condensedMod_ab5 (ULift ℤ)

/-- Evaluation of a condensed `R`-module at an extremally disconnected space `S : Stonean.{u}`. -/
noncomputable abbrev condensedModStoneanEval (S : Stonean.{u}) :
    CondensedMod.{u} R ⥤ ModuleCat.{u + 1} R :=
  sheafToPresheaf (coherentTopology CompHaus.{u}) (ModuleCat.{u + 1} R) ⋙
    (evaluation CompHaus.{u}ᵒᵖ (ModuleCat.{u + 1} R)).obj ⟨S.compHaus⟩

/-- Evaluation of a condensed abelian group at an extremally disconnected space
`S : Stonean.{u}`. -/
noncomputable abbrev condensedAbStoneanEval (S : Stonean.{u}) :
    CondensedAb.{u} ⥤ ModuleCat.{u + 1} (ULift ℤ) :=
  condensedModStoneanEval (ULift ℤ) S

/-- Action on objects of the `Stonean` evaluation functor for `CondensedMod.{u} R`. -/
@[simp]
theorem condensedModStoneanEval_obj (S : Stonean.{u}) (M : CondensedMod.{u} R) :
    (condensedModStoneanEval R S).obj M = M.obj.obj ⟨S.compHaus⟩ :=
  rfl

/-- Action on morphisms of the `Stonean` evaluation functor for `CondensedMod.{u} R`. -/
@[simp]
theorem condensedModStoneanEval_map (S : Stonean.{u}) {M N : CondensedMod.{u} R} (f : M ⟶ N) :
    (condensedModStoneanEval R S).map f = f.hom.app ⟨S.compHaus⟩ :=
  rfl

/-- Action on objects of the `Stonean` evaluation functor for `CondensedAb.{u}`. -/
@[simp]
theorem condensedAbStoneanEval_obj (S : Stonean.{u}) (M : CondensedAb.{u}) :
    (condensedAbStoneanEval S).obj M = M.obj.obj ⟨S.compHaus⟩ :=
  rfl

/-- Action on morphisms of the `Stonean` evaluation functor for `CondensedAb.{u}`. -/
@[simp]
theorem condensedAbStoneanEval_map (S : Stonean.{u}) {M N : CondensedAb.{u}} (f : M ⟶ N) :
    (condensedAbStoneanEval S).map f = f.hom.app ⟨S.compHaus⟩ :=
  rfl

/-- Evaluation at a Stonean space `S` preserves all small limits in `CondensedMod.{u} R`. -/
theorem condensedModStoneanEval_preservesLimits (S : Stonean.{u}) :
    PreservesLimits (condensedModStoneanEval R S) := by
  dsimp only [condensedModStoneanEval]
  infer_instance

/-- Evaluation at a Stonean space `S` preserves finite limits in `CondensedMod.{u} R`. -/
theorem condensedModStoneanEval_preservesFiniteLimits (S : Stonean.{u}) :
    PreservesFiniteLimits (condensedModStoneanEval R S) := by
  dsimp only [condensedModStoneanEval]
  infer_instance

/-- Evaluation at a Stonean space `S` preserves epimorphisms in `CondensedMod.{u} R`. -/
theorem condensedModStoneanEval_preservesEpimorphisms (S : Stonean.{u}) :
    (condensedModStoneanEval R S).PreservesEpimorphisms := by
  constructor
  intro X Y f hf
  have hsurj : Function.Surjective (f.hom.app ⟨S.compHaus⟩) :=
    (CondensedMod.epi_iff_surjective_on_stonean R f).mp hf S
  rw [condensedModStoneanEval_map]
  exact ConcreteCategory.epi_of_surjective _ hsurj

/-- Evaluation at a Stonean space `S` is additive on `CondensedMod.{u} R`. -/
theorem condensedModStoneanEval_additive (S : Stonean.{u}) :
    (condensedModStoneanEval R S).Additive :=
  ⟨fun {_ _} _ _ ↦ rfl⟩

/-- Evaluation at a Stonean space `S` preserves zero morphisms on `CondensedMod.{u} R`. -/
theorem condensedModStoneanEval_preservesZeroMorphisms (S : Stonean.{u}) :
    (condensedModStoneanEval R S).PreservesZeroMorphisms :=
  have := condensedModStoneanEval_additive R S
  inferInstance

/-- Evaluation at a Stonean space `S` preserves short exact sequences in `CondensedMod.{u} R`. -/
theorem condensedModStoneanEval_map_shortExact (S : Stonean.{u})
    {T : ShortComplex (CondensedMod.{u} R)} (hT : T.ShortExact) :
    (T.map (condensedModStoneanEval R S)).ShortExact := by
  have : (condensedModStoneanEval R S).Additive := condensedModStoneanEval_additive R S
  have : PreservesFiniteLimits (condensedModStoneanEval R S) :=
    condensedModStoneanEval_preservesFiniteLimits R S
  have : (condensedModStoneanEval R S).PreservesEpimorphisms :=
    condensedModStoneanEval_preservesEpimorphisms R S
  have : Epi T.g := hT.epi_g
  have : Mono T.f := hT.mono_f
  have hfK : IsLimit (KernelFork.ofι (T.map (condensedModStoneanEval R S)).f
      (T.map (condensedModStoneanEval R S)).zero) := by
    have hk := isLimitForkMapOfIsLimit (condensedModStoneanEval R S)
      (T.zero.trans Limits.comp_zero.symm) hT.fIsKernel
    exact IsLimit.ofIsoLimit hk (Fork.ext (Iso.refl _) (by simp [ShortComplex.map]))
  have hgEpi : Epi (T.map (condensedModStoneanEval R S)).g :=
    (condensedModStoneanEval R S).map_epi T.g
  have hfMono : Mono (T.map (condensedModStoneanEval R S)).f :=
    (condensedModStoneanEval R S).map_mono T.f
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ hfK) hfMono hgEpi

/-- Evaluation at a Stonean space `S` preserves short exact sequences in `CondensedAb.{u}`. -/
theorem condensedAbStoneanEval_map_shortExact (S : Stonean.{u})
    {T : ShortComplex (CondensedAb.{u})} (hT : T.ShortExact) :
    (T.map (condensedAbStoneanEval S)).ShortExact :=
  condensedModStoneanEval_map_shortExact (ULift ℤ) S hT

/-- Explicit verification via `Stonean` evaluations that arbitrary small products of epimorphisms
in `CondensedMod.{u} R` are epimorphisms. -/
theorem condensedMod_epi_pi_map_of_epi {ι : Type (u + 1)}
    {X Y : ι → CondensedMod.{u} R} (f : ∀ i, X i ⟶ Y i) [∀ i, Epi (f i)] :
    Epi (Limits.Pi.map f) := by
  rw [CondensedMod.epi_iff_surjective_on_stonean]
  intro S
  let F := condensedModStoneanEval R S
  have : PreservesLimits F := condensedModStoneanEval_preservesLimits R S
  have hsurj : ∀ i, Function.Surjective (F.map (f i)) := fun i ↦
    (CondensedMod.epi_iff_surjective_on_stonean R (f i)).mp inferInstance S
  let eX : F.obj (∏ᶜ X) ≅ ∏ᶜ (fun i ↦ F.obj (X i)) := PreservesProduct.iso F X
  let eY : F.obj (∏ᶜ Y) ≅ ∏ᶜ (fun i ↦ F.obj (Y i)) := PreservesProduct.iso F Y
  let mX : (∏ᶜ fun i ↦ F.obj (X i)) ≅ ModuleCat.of R (∀ i, F.obj (X i)) :=
    ModuleCat.piIsoPi.{u + 1, u + 1, u + 1} (fun i ↦ F.obj (X i))
  let mY : (∏ᶜ fun i ↦ F.obj (Y i)) ≅ ModuleCat.of R (∀ i, F.obj (Y i)) :=
    ModuleCat.piIsoPi.{u + 1, u + 1, u + 1} (fun i ↦ F.obj (Y i))
  have hnat : F.map (Limits.Pi.map f) ≫ eY.hom =
      eX.hom ≫ Limits.Pi.map (fun i ↦ F.map (f i)) := by
    apply Limits.Pi.hom_ext
    intro i
    rw [Category.assoc, Category.assoc, PreservesProduct.iso_hom, piComparison_comp_π,
      Limits.Pi.map_π, ← Category.assoc, PreservesProduct.iso_hom, piComparison_comp_π,
      ← F.map_comp, Limits.Pi.map_π, F.map_comp]
  intro y
  let y' : ∀ i, F.obj (Y i) := mY.hom (eY.hom y)
  choose x hx using fun i ↦ hsurj i (y' i)
  refine ⟨eX.inv (mX.inv x), ?_⟩
  have hcomp : mY.hom (eY.hom (F.map (Limits.Pi.map f) (eX.inv (mX.inv x)))) = y' := by
    have h1 : eY.hom (F.map (Limits.Pi.map f) (eX.inv (mX.inv x))) =
        (Limits.Pi.map (fun i ↦ F.map (f i))) (mX.inv x) := by
      have := ConcreteCategory.congr_hom hnat (eX.inv (mX.inv x))
      simpa using this
    rw [h1]
    funext i
    have hproj : (mY.hom ((Limits.Pi.map (fun j ↦ F.map (f j))) (mX.inv x))) i =
        (Limits.Pi.π (fun j ↦ F.obj (Y j)) i)
          ((Limits.Pi.map (fun j ↦ F.map (f j))) (mX.inv x)) := rfl
    rw [hproj]
    have hπ : (Limits.Pi.π (fun j ↦ F.obj (Y j)) i)
        ((Limits.Pi.map (fun j ↦ F.map (f j))) (mX.inv x)) =
        F.map (f i) ((Limits.Pi.π (fun j ↦ F.obj (X j)) i) (mX.inv x)) :=
      ConcreteCategory.congr_hom (Limits.Pi.map_π (fun j ↦ F.map (f j)) i) (mX.inv x)
    rw [hπ]
    have hmx : (Limits.Pi.π (fun j ↦ F.obj (X j)) i) (mX.inv x) = x i := by
      have := ConcreteCategory.congr_hom mX.inv_hom_id x
      exact congr_fun this i
    rw [hmx, hx i]
  have h2 : eY.hom (F.map (Limits.Pi.map f) (eX.inv (mX.inv x))) = eY.hom y := by
    apply (ConcreteCategory.bijective_of_isIso mY.hom).1
    exact hcomp
  exact (ConcreteCategory.bijective_of_isIso eY.hom).1 h2

/-- Explicit verification via `Stonean` evaluations that arbitrary small products of epimorphisms
in `CondensedAb.{u}` are epimorphisms. -/
theorem condensedAb_epi_pi_map_of_epi {ι : Type (u + 1)}
    {X Y : ι → CondensedAb.{u}} (f : ∀ i, X i ⟶ Y i) [∀ i, Epi (f i)] :
    Epi (Limits.Pi.map f) :=
  condensedMod_epi_pi_map_of_epi (ULift ℤ) f

/-- Arbitrary small coproducts of monomorphisms in `CondensedMod.{u} R` are monomorphisms. -/
theorem condensedMod_mono_sigma_map_of_mono {ι : Type (u + 1)}
    {X Y : ι → CondensedMod.{u} R} (f : ∀ i, X i ⟶ Y i) [∀ i, Mono (f i)] :
    Mono (Limits.Sigma.map f) := by
  have : HasExactColimitsOfShape (Discrete ι) (CondensedMod.{u} R) :=
    AB4OfSize.ofShape ι
  let φ : Discrete.functor X ⟶ Discrete.functor Y := Discrete.natTrans (fun i ↦ f i.as)
  have : ∀ j, Mono (φ.app j) := fun j ↦ by
    dsimp [φ]
    infer_instance
  have : Mono φ := NatTrans.mono_of_mono_app φ
  exact Limits.colim.map_mono' φ (coproductIsCoproduct X) (coproductIsCoproduct Y)
    (Limits.Sigma.map f) (fun j ↦ by simp [φ])

/-- Arbitrary small coproducts of monomorphisms in `CondensedAb.{u}` are monomorphisms. -/
theorem condensedAb_mono_sigma_map_of_mono {ι : Type (u + 1)}
    {X Y : ι → CondensedAb.{u}} (f : ∀ i, X i ⟶ Y i) [∀ i, Mono (f i)] :
    Mono (Limits.Sigma.map f) :=
  condensedMod_mono_sigma_map_of_mono (ULift ℤ) f

/-- Arbitrary small products preserve short exact sequences in `CondensedMod.{u} R`. -/
theorem condensedMod_shortExact_pi {ι : Type (u + 1)}
    (S : ShortComplex (Discrete ι ⥤ CondensedMod.{u} R)) (hS : S.ShortExact) :
    (S.map Limits.lim).ShortExact := by
  have : HasExactLimitsOfShape (Discrete ι) (CondensedMod.{u} R) :=
    AB4StarOfSize.ofShape ι
  exact hS.map_of_exact Limits.lim

/-- Small filtered colimits preserve short exact sequences in `CondensedMod.{u} R`. -/
theorem condensedMod_shortExact_filteredColim {J : Type (u + 1)} [SmallCategory J] [IsFiltered J]
    (S : ShortComplex (J ⥤ CondensedMod.{u} R)) (hS : S.ShortExact) :
    (S.map Limits.colim).ShortExact := by
  have : HasExactColimitsOfShape J (CondensedMod.{u} R) :=
    AB5OfSize.ofShape J
  exact hS.map_of_exact Limits.colim

/-- Comprehensive Grothendieck AB axiom package for `CondensedAb.{u}`: `CondensedAb.{u}`
satisfies AB3, AB3*, AB4, AB4*, and AB5, and both arbitrary small products and small filtered
colimits preserve short exact sequences. -/
theorem condensedAb_ab5_exact_product :
    HasCoproducts.{u + 1} (CondensedAb.{u}) ∧
    HasProducts.{u + 1} (CondensedAb.{u}) ∧
    AB4 (CondensedAb.{u}) ∧
    AB4Star (CondensedAb.{u}) ∧
    AB5 (CondensedAb.{u}) ∧
    (∀ (ι : Type (u + 1)) (S : ShortComplex (Discrete ι ⥤ CondensedAb.{u})),
      S.ShortExact → (S.map Limits.lim).ShortExact) ∧
    (∀ (J : Type (u + 1)) [SmallCategory J] [IsFiltered J]
      (S : ShortComplex (J ⥤ CondensedAb.{u})),
      S.ShortExact → (S.map Limits.colim).ShortExact) :=
  ⟨condensedAb_hasCoproducts,
   condensedAb_hasProducts,
   condensedAb_ab4,
   condensedAb_ab4Star,
   condensedAb_ab5,
   fun _ S hS ↦ condensedMod_shortExact_pi (ULift ℤ) S hS,
   fun _ _ _ S hS ↦ condensedMod_shortExact_filteredColim (ULift ℤ) S hS⟩

end GrothendieckAB

/-!
## 2. Stonean Projective Generators `R[S]` and `ℤ[S]`
-/

section StoneanProjectiveGenerators

variable (R : Type (u + 1)) [Ring R]

/-- The free condensed `R`-module `R[S]` on an extremally disconnected space `S : Stonean.{u}`. -/
noncomputable def freeModStonean (S : Stonean.{u}) : CondensedMod.{u} R :=
  (Condensed.free R).obj S.toCondensed

/-- The free condensed abelian group `ℤ[S]` on an extremally disconnected space
`S : Stonean.{u}`. -/
noncomputable def freeAbStonean (S : Stonean.{u}) : CondensedAb.{u} :=
  freeModStonean (ULift ℤ) S

/-- Functoriality map `R[S'] ⟶ R[S]` induced by a morphism `φ : S' ⟶ S` in `Stonean.{u}`. -/
noncomputable def freeModStoneanMap {S' S : Stonean.{u}} (φ : S' ⟶ S) :
    freeModStonean R S' ⟶ freeModStonean R S :=
  (Condensed.free R).map (stoneanToCondensed.map φ)

/-- Functoriality map `ℤ[S'] ⟶ ℤ[S]` induced by a morphism `φ : S' ⟶ S` in `Stonean.{u}`. -/
noncomputable def freeAbStoneanMap {S' S : Stonean.{u}} (φ : S' ⟶ S) :
    freeAbStonean S' ⟶ freeAbStonean S :=
  freeModStoneanMap (ULift ℤ) φ

private noncomputable def freeModStoneanHomEquivRaw (S : Stonean.{u}) (M : CondensedMod.{u} R) :
    (freeModStonean R S ⟶ M) ≃ M.obj.obj ⟨S.compHaus⟩ :=
  ((Condensed.freeForgetAdjunction R).homEquiv S.toCondensed M).trans
    (coherentTopology CompHaus.{u}).uliftYonedaEquiv

private lemma freeModStoneanHomEquivRaw_comp (S : Stonean.{u}) {M N : CondensedMod.{u} R}
    (f : freeModStonean R S ⟶ M) (g : M ⟶ N) :
    freeModStoneanHomEquivRaw R S N (f ≫ g) =
      g.hom.app ⟨S.compHaus⟩ (freeModStoneanHomEquivRaw R S M f) := by
  dsimp only [freeModStonean] at f ⊢
  change (coherentTopology CompHaus.{u}).uliftYonedaEquiv
      (((Condensed.freeForgetAdjunction R).homEquiv S.toCondensed N) (f ≫ g)) =
    g.hom.app ⟨S.compHaus⟩ ((coherentTopology CompHaus.{u}).uliftYonedaEquiv
      (((Condensed.freeForgetAdjunction R).homEquiv S.toCondensed M) f))
  rw [Adjunction.homEquiv_naturality_right]
  exact GrothendieckTopology.uliftYonedaEquiv_comp _ _ _

private lemma freeModStoneanHomEquivRaw_precomp {S' S : Stonean.{u}} (φ : S' ⟶ S)
    {M : CondensedMod.{u} R} (f : freeModStonean R S ⟶ M) :
    freeModStoneanHomEquivRaw R S' M (freeModStoneanMap R φ ≫ f) =
      M.obj.map (Quiver.Hom.op (Stonean.toCompHaus.map φ)) (freeModStoneanHomEquivRaw R S M f) := by
  dsimp only [freeModStonean, freeModStoneanMap] at f ⊢
  change (coherentTopology CompHaus.{u}).uliftYonedaEquiv
      (((Condensed.freeForgetAdjunction R).homEquiv S'.toCondensed M)
        ((Condensed.free R).map (stoneanToCondensed.map φ) ≫ f)) =
    M.obj.map (Quiver.Hom.op (Stonean.toCompHaus.map φ))
      ((coherentTopology CompHaus.{u}).uliftYonedaEquiv
        (((Condensed.freeForgetAdjunction R).homEquiv S.toCondensed M) f))
  rw [Adjunction.homEquiv_naturality_left]
  exact (GrothendieckTopology.uliftYonedaEquiv_naturality _ _ _).symm

/-- Natural additive equivalence `(R[S] ⟶ M) ≃+ M(S)` for extremally disconnected
`S : Stonean.{u}` and `M : CondensedMod.{u} R`. -/
noncomputable def freeModStoneanHomEquiv (S : Stonean.{u}) (M : CondensedMod.{u} R) :
    (freeModStonean R S ⟶ M) ≃+ M.obj.obj ⟨S.compHaus⟩ :=
  { freeModStoneanHomEquivRaw R S M with
    map_add' := fun f g ↦ by
      have h : ∀ k : freeModStonean R S ⟶ M,
          freeModStoneanHomEquivRaw R S M k =
            k.hom.app ⟨S.compHaus⟩ (freeModStoneanHomEquivRaw R S (freeModStonean R S) (𝟙 _)) := by
        intro k
        simpa using freeModStoneanHomEquivRaw_comp R S (𝟙 (freeModStonean R S)) k
      change freeModStoneanHomEquivRaw R S M (f + g) =
        freeModStoneanHomEquivRaw R S M f + freeModStoneanHomEquivRaw R S M g
      rw [h (f + g), h f, h g]
      rfl }

/-- Natural additive equivalence `(ℤ[S] ⟶ M) ≃+ M(S)` for extremally disconnected
`S : Stonean.{u}` and `M : CondensedAb.{u}`. -/
noncomputable def freeAbStoneanHomEquiv (S : Stonean.{u}) (M : CondensedAb.{u}) :
    (freeAbStonean S ⟶ M) ≃+ M.obj.obj ⟨S.compHaus⟩ :=
  freeModStoneanHomEquiv (ULift ℤ) S M

/-- Naturality in the codomain `M` of `freeModStoneanHomEquiv`. -/
@[simp]
theorem freeModStoneanHomEquiv_comp (S : Stonean.{u}) {M N : CondensedMod.{u} R}
    (f : freeModStonean R S ⟶ M) (g : M ⟶ N) :
    freeModStoneanHomEquiv R S N (f ≫ g) =
      g.hom.app ⟨S.compHaus⟩ (freeModStoneanHomEquiv R S M f) :=
  freeModStoneanHomEquivRaw_comp R S f g

/-- Naturality in the codomain `M` of `(freeModStoneanHomEquiv R S M).symm`. -/
@[simp]
theorem freeModStoneanHomEquiv_symm_comp (S : Stonean.{u}) {M N : CondensedMod.{u} R}
    (x : M.obj.obj ⟨S.compHaus⟩) (g : M ⟶ N) :
    (freeModStoneanHomEquiv R S M).symm x ≫ g =
      (freeModStoneanHomEquiv R S N).symm (g.hom.app ⟨S.compHaus⟩ x) := by
  apply (freeModStoneanHomEquiv R S N).injective
  simp

/-- Naturality in the Stonean space `S` of `freeModStoneanHomEquiv`. -/
theorem freeModStoneanHomEquiv_precomp {S' S : Stonean.{u}} (φ : S' ⟶ S)
    {M : CondensedMod.{u} R} (f : freeModStonean R S ⟶ M) :
    freeModStoneanHomEquiv R S' M (freeModStoneanMap R φ ≫ f) =
      M.obj.map (Quiver.Hom.op (Stonean.toCompHaus.map φ)) (freeModStoneanHomEquiv R S M f) :=
  freeModStoneanHomEquivRaw_precomp R φ f

/-- Naturality in the codomain `M` of `freeAbStoneanHomEquiv`. -/
@[simp]
theorem freeAbStoneanHomEquiv_comp (S : Stonean.{u}) {M N : CondensedAb.{u}}
    (f : freeAbStonean S ⟶ M) (g : M ⟶ N) :
    freeAbStoneanHomEquiv S N (f ≫ g) =
      g.hom.app ⟨S.compHaus⟩ (freeAbStoneanHomEquiv S M f) :=
  freeModStoneanHomEquiv_comp (ULift ℤ) S f g

/-- Naturality in the codomain `M` of `(freeAbStoneanHomEquiv S M).symm`. -/
@[simp]
theorem freeAbStoneanHomEquiv_symm_comp (S : Stonean.{u}) {M N : CondensedAb.{u}}
    (x : M.obj.obj ⟨S.compHaus⟩) (g : M ⟶ N) :
    (freeAbStoneanHomEquiv S M).symm x ≫ g =
      (freeAbStoneanHomEquiv S N).symm (g.hom.app ⟨S.compHaus⟩ x) :=
  freeModStoneanHomEquiv_symm_comp (ULift ℤ) S x g

/-- Naturality in the Stonean space `S` of `freeAbStoneanHomEquiv`. -/
theorem freeAbStoneanHomEquiv_precomp {S' S : Stonean.{u}} (φ : S' ⟶ S)
    {M : CondensedAb.{u}} (f : freeAbStonean S ⟶ M) :
    freeAbStoneanHomEquiv S' M (freeAbStoneanMap φ ≫ f) =
      M.obj.map (Quiver.Hom.op (Stonean.toCompHaus.map φ)) (freeAbStoneanHomEquiv S M f) :=
  freeModStoneanHomEquiv_precomp (ULift ℤ) φ f

/-- Every free condensed `R`-module `R[S]` on an extremally disconnected space `S : Stonean.{u}`
is projective in `CondensedMod.{u} R`. -/
theorem freeModStonean_projective (S : Stonean.{u}) : Projective (freeModStonean R S) where
  factors {E X} f e he := by
    obtain ⟨y, hy⟩ :=
      (CondensedMod.epi_iff_surjective_on_stonean R e).mp he S (freeModStoneanHomEquiv R S X f)
    refine ⟨(freeModStoneanHomEquiv R S E).symm y, ?_⟩
    apply (freeModStoneanHomEquiv R S X).injective
    simp [hy]

/-- Every free condensed abelian group `ℤ[S]` on an extremally disconnected space `S : Stonean.{u}`
is projective in `CondensedAb.{u}`. -/
theorem freeAbStonean_projective (S : Stonean.{u}) : Projective (freeAbStonean S) :=
  freeModStonean_projective (ULift ℤ) S

/-- The family `{R[S] | S : Stonean.{u}}` is separating in `CondensedMod.{u} R`. -/
theorem freeModStonean_isSeparating {M N : CondensedMod.{u} R} (f g : M ⟶ N)
    (h : ∀ (S : Stonean.{u}) (u : freeModStonean R S ⟶ M), u ≫ f = u ≫ g) : f = g := by
  have : HasLimitsOfSize.{u, u + 1} (ModuleCat.{u + 1} R) :=
    hasLimitsOfSizeShrink.{u, u + 1, u + 1, u + 1} _
  have hinv : (Condensed.StoneanCompHaus.equivalence (ModuleCat.{u + 1} R)).inverse.map f =
      (Condensed.StoneanCompHaus.equivalence (ModuleCat.{u + 1} R)).inverse.map g := by
    apply Sheaf.hom_ext
    ext ⟨S⟩ x
    let x' : M.obj.obj ⟨S.compHaus⟩ := x
    have hu := h S ((freeModStoneanHomEquiv R S M).symm x')
    have hval := congrArg (freeModStoneanHomEquiv R S N) hu
    rw [freeModStoneanHomEquiv_comp, freeModStoneanHomEquiv_comp,
      AddEquiv.apply_symm_apply] at hval
    exact hval
  exact (Condensed.StoneanCompHaus.equivalence (ModuleCat.{u + 1} R)).inverse.map_injective hinv

/-- The family `{ℤ[S] | S : Stonean.{u}}` is separating in `CondensedAb.{u}`. -/
theorem freeAbStonean_isSeparating {M N : CondensedAb.{u}} (f g : M ⟶ N)
    (h : ∀ (S : Stonean.{u}) (u : freeAbStonean S ⟶ M), u ≫ f = u ≫ g) : f = g :=
  freeModStonean_isSeparating (ULift ℤ) f g h

/-- Every condensed `R`-module admits an epimorphism from a small coproduct of free condensed
`R`-modules on extremally disconnected spaces. -/
theorem condensedMod_exists_epi_from_coprod_freeStonean (M : CondensedMod.{u} R) :
    ∃ (ι : Type (u + 1)) (S : ι → Stonean.{u})
      (π : (∐ fun i ↦ freeModStonean R (S i)) ⟶ M), Epi π := by
  let ι : Type (u + 1) := Σ S : Stonean.{u}, M.obj.obj ⟨S.compHaus⟩
  let S : ι → Stonean.{u} := Sigma.fst
  let π : (∐ fun i ↦ freeModStonean R (S i)) ⟶ M :=
    Limits.Sigma.desc fun i ↦ (freeModStoneanHomEquiv R i.1 M).symm i.2
  refine ⟨ι, S, π, ?_⟩
  rw [CondensedMod.epi_iff_surjective_on_stonean]
  intro T x
  let i₀ : ι := ⟨T, x⟩
  refine ⟨freeModStoneanHomEquiv R T (∐ fun i ↦ freeModStonean R (S i))
    (Limits.Sigma.ι (fun i ↦ freeModStonean R (S i)) i₀), ?_⟩
  have hfac : Limits.Sigma.ι (fun i ↦ freeModStonean R (S i)) i₀ ≫ π =
      (freeModStoneanHomEquiv R T M).symm x := by
    simp [π, i₀]
  have happ := congrArg (freeModStoneanHomEquiv R T M) hfac
  simpa using happ

/-- Every condensed abelian group admits an epimorphism from a small coproduct of projective
generators `ℤ[S]` (`S : Stonean.{u}`). -/
theorem condensedAb_exists_epi_from_coprod_freeStonean (M : CondensedAb.{u}) :
    ∃ (ι : Type (u + 1)) (S : ι → Stonean.{u})
      (π : (∐ fun i ↦ freeAbStonean (S i)) ⟶ M), Epi π :=
  condensedMod_exists_epi_from_coprod_freeStonean (ULift ℤ) M

private lemma projective_coproduct_of_projective {C : Type*} [Category* C] {ι : Type*}
    (P : ι → C) [HasCoproduct P] (hP : ∀ i, Projective (P i)) : Projective (∐ P) where
  factors {E X} f e he := by
    have : ∀ i, Projective (P i) := hP
    refine ⟨Limits.Sigma.desc (fun i ↦ Projective.factorThru (Limits.Sigma.ι P i ≫ f) e), ?_⟩
    apply Limits.Sigma.hom_ext
    intro i
    simp

/-- `CondensedMod.{u} R` has enough projectives (generated by `{R[S] | S : Stonean.{u}}`). -/
theorem condensedMod_enoughProjectives : EnoughProjectives (CondensedMod.{u} R) where
  presentation M := by
    obtain ⟨ι, S, π, hπ⟩ := condensedMod_exists_epi_from_coprod_freeStonean R M
    have hP : Projective (∐ fun i ↦ freeModStonean R (S i)) :=
      projective_coproduct_of_projective _ (fun i ↦ freeModStonean_projective R (S i))
    exact ⟨{ p := ∐ fun i ↦ freeModStonean R (S i), projective := hP, f := π, epi := hπ }⟩

/-- `CondensedAb.{u}` has enough projectives (generated by `{ℤ[S] | S : Stonean.{u}}`). -/
theorem condensedAb_enoughProjectives : EnoughProjectives (CondensedAb.{u}) :=
  condensedMod_enoughProjectives (ULift ℤ)

end StoneanProjectiveGenerators

/-!
## 3. Internal-Hom Adjunction on Light Condensed Modules
-/

section InternalHomAdjunction

variable (R : Type u) [CommRing R]

/-- The symmetric monoidal closed adjunction `(A ⊗ B ⟶ C) ≃ (A ⟶ (B ⟶[LightCondMod R] C))`
in `LightCondMod.{u} R`. -/
noncomputable def internalHomAdjunctionEquiv (A B C : LightCondMod.{u} R) :
    (A ⊗ B ⟶ C) ≃ (A ⟶ (ihom B).obj C) where
  toFun f := MonoidalClosed.curry ((β_ B A).hom ≫ f)
  invFun g := (β_ A B).hom ≫ MonoidalClosed.uncurry g
  left_inv f := by
    simp
  right_inv g := by
    simp

/-- Explicit formula for the forward direction of `internalHomAdjunctionEquiv`. -/
theorem internalHomAdjunctionEquiv_apply (A B C : LightCondMod.{u} R) (f : A ⊗ B ⟶ C) :
    internalHomAdjunctionEquiv R A B C f = MonoidalClosed.curry ((β_ B A).hom ≫ f) := by
  rfl

/-- Explicit formula for the inverse direction of `internalHomAdjunctionEquiv`. -/
@[simp]
theorem internalHomAdjunctionEquiv_symm_apply (A B C : LightCondMod.{u} R)
    (g : A ⟶ (ihom B).obj C) :
    (internalHomAdjunctionEquiv R A B C).symm g = (β_ A B).hom ≫ MonoidalClosed.uncurry g := by
  rfl

private lemma tensorLeft_additive (B : LightCondMod.{u} R) :
    (tensorLeft B).Additive := by
  have : (tensorLeft B).IsLeftAdjoint := (ihom.adjunction B).isLeftAdjoint
  have : PreservesBinaryBiproducts (tensorLeft B) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts (tensorLeft B)
  exact Functor.additive_of_preservesBinaryBiproducts (tensorLeft B)

/-- Additive equivalence `(A ⊗ B ⟶ C) ≃+ (A ⟶ (B ⟶[LightCondMod R] C))` witnessing bilinearity
of the internal-hom adjunction in `LightCondMod.{u} R`. -/
noncomputable def internalHomAdjunctionAddEquiv (A B C : LightCondMod.{u} R) :
    (A ⊗ B ⟶ C) ≃+ (A ⟶ (ihom B).obj C) :=
  let e := internalHomAdjunctionEquiv R A B C
  have hsymm_add : ∀ g₁ g₂ : A ⟶ (ihom B).obj C,
      e.symm (g₁ + g₂) = e.symm g₁ + e.symm g₂ := by
    intro g₁ g₂
    have : (tensorLeft B).Additive := tensorLeft_additive R B
    change (β_ A B).hom ≫ MonoidalClosed.uncurry (g₁ + g₂) =
      (β_ A B).hom ≫ MonoidalClosed.uncurry g₁ + (β_ A B).hom ≫ MonoidalClosed.uncurry g₂
    rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq,
      show B ◁ (g₁ + g₂) = (tensorLeft B).map (g₁ + g₂) from rfl,
      Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
    rfl
  { e with
    map_add' := fun f₁ f₂ ↦ by
      change e (f₁ + f₂) = e f₁ + e f₂
      apply e.symm.injective
      rw [hsymm_add, e.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply] }

/-- The forward map of `internalHomAdjunctionAddEquiv` agrees with
`internalHomAdjunctionEquiv`. -/
@[simp]
theorem internalHomAdjunctionAddEquiv_apply (A B C : LightCondMod.{u} R) (f : A ⊗ B ⟶ C) :
    internalHomAdjunctionAddEquiv R A B C f = internalHomAdjunctionEquiv R A B C f := by
  rfl

/-- The inverse map of `internalHomAdjunctionAddEquiv` agrees with
`(internalHomAdjunctionEquiv R A B C).symm`. -/
@[simp]
theorem internalHomAdjunctionAddEquiv_symm_apply (A B C : LightCondMod.{u} R)
    (g : A ⟶ (ihom B).obj C) :
    (internalHomAdjunctionAddEquiv R A B C).symm g =
      (internalHomAdjunctionEquiv R A B C).symm g := by
  rfl

/-- Naturality of `internalHomAdjunctionEquiv` in the first variable `A`. -/
theorem internalHomAdjunctionEquiv_natural_left {A' A : LightCondMod.{u} R}
    (B C : LightCondMod.{u} R) (a : A' ⟶ A) (f : A ⊗ B ⟶ C) :
    internalHomAdjunctionEquiv R A' B C ((a ▷ B) ≫ f) =
      a ≫ internalHomAdjunctionEquiv R A B C f := by
  simp only [internalHomAdjunctionEquiv_apply, ← MonoidalClosed.curry_natural_left]
  congr 1
  rw [← Category.assoc, ← BraidedCategory.braiding_naturality_right, Category.assoc]

/-- Naturality of `internalHomAdjunctionEquiv` in the third variable `C`. -/
@[simp]
theorem internalHomAdjunctionEquiv_natural_right (A B : LightCondMod.{u} R)
    {C C' : LightCondMod.{u} R} (f : A ⊗ B ⟶ C) (c : C ⟶ C') :
    internalHomAdjunctionEquiv R A B C' (f ≫ c) =
      internalHomAdjunctionEquiv R A B C f ≫ (ihom B).map c := by
  simp [internalHomAdjunctionEquiv_apply, MonoidalClosed.curry_natural_right]

/-- Naturality of `internalHomAdjunctionEquiv` in the middle variable `B`. -/
theorem internalHomAdjunctionEquiv_natural_middle (A : LightCondMod.{u} R)
    {B' B : LightCondMod.{u} R} (C : LightCondMod.{u} R) (b : B' ⟶ B) (f : A ⊗ B ⟶ C) :
    internalHomAdjunctionEquiv R A B' C ((A ◁ b) ≫ f) =
      internalHomAdjunctionEquiv R A B C f ≫ (MonoidalClosed.pre b).app C := by
  apply (ihom.adjunction B').homEquiv _ _ |>.symm.injective
  dsimp [internalHomAdjunctionEquiv]
  change MonoidalClosed.uncurry (MonoidalClosed.curry ((β_ B' A).hom ≫ (A ◁ b) ≫ f)) =
    MonoidalClosed.uncurry (MonoidalClosed.curry ((β_ B A).hom ≫ f) ≫ (MonoidalClosed.pre b).app C)
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_pre]
  rw [← Category.assoc (B' ◁ _), whisker_exchange, Category.assoc,
    show (B ◁ MonoidalClosed.curry ((β_ B A).hom ≫ f)) ≫ (ihom.ev B).app C =
      MonoidalClosed.uncurry (MonoidalClosed.curry ((β_ B A).hom ≫ f)) from rfl,
    MonoidalClosed.uncurry_curry, ← Category.assoc (b ▷ A),
    BraidedCategory.braiding_naturality_left, Category.assoc]

/-- Explicit `S`-sections characterization of internal hom in `LightCondMod.{u} R`:
`(B ⟶[LightCondMod R] C)(S) ≃ (B ⊗ R[S] ⟶ C)`. -/
noncomputable def internalHomSectionsEquiv (B C : LightCondMod.{u} R) (S : LightProfinite.{u}) :
    ((ihom B).obj C).obj.obj ⟨S⟩ ≃
      (B ⊗ (LightCondensed.free R).obj S.toCondensed ⟶ C) :=
  LightCondensed.ihomPoints R B C S

/-- Naturality of `internalHomSectionsEquiv` in the codomain `C`. -/
@[simp]
theorem internalHomSectionsEquiv_natural_right (B : LightCondMod.{u} R)
    {C C' : LightCondMod.{u} R} (S : LightProfinite.{u}) (e : C ⟶ C')
    (x : ((ihom B).obj C).obj.obj ⟨S⟩) :
    internalHomSectionsEquiv R B C' S ((((ihom B).map e).hom.app ⟨S⟩) x) =
      internalHomSectionsEquiv R B C S x ≫ e := by
  dsimp [internalHomSectionsEquiv]
  rw [LightCondensed.ihom_map_val_app, Equiv.apply_symm_apply]

/-- Naturality of `internalHomSectionsEquiv` in the test space `S : LightProfinite.{u}`. -/
@[simp]
theorem internalHomSectionsEquiv_natural_left (B C : LightCondMod.{u} R)
    {S S' : LightProfinite.{u}} (π : S ⟶ S')
    (f : B ⊗ (LightCondensed.free R).obj S'.toCondensed ⟶ C) :
    (internalHomSectionsEquiv R B C S).symm
        (B ◁ (LightCondensed.free R).map (lightProfiniteToLightCondSet.map π) ≫ f) =
      (((ihom B).obj C).obj.map π.op)
        ((internalHomSectionsEquiv R B C S').symm f) :=
  LightCondensed.ihomPoints_symm_comp R C B S S' π f

/-- Free-tensor compatibility isomorphism `R[S] ⊗ R[T] ≅ R[S × T]` for light profinite sets
`S, T : LightProfinite.{u}`. -/
noncomputable def freeLightCondModTensorIso (S T : LightProfinite.{u}) :
    (LightCondensed.free R).obj S.toCondensed ⊗ (LightCondensed.free R).obj T.toCondensed ≅
      (LightCondensed.free R).obj (S ⊗ T).toCondensed :=
  Functor.Monoidal.μIso (LightCondensed.free R) S.toCondensed T.toCondensed ≪≫
    (LightCondensed.free R).mapIso (Functor.Monoidal.μIso lightProfiniteToLightCondSet S T)

/-- Naturality of `freeLightCondModTensorIso` in both variables `S` and `T`. -/
theorem freeLightCondModTensorIso_natural {S₁ S₂ T₁ T₂ : LightProfinite.{u}}
    (f : S₁ ⟶ S₂) (g : T₁ ⟶ T₂) :
    ((LightCondensed.free R).map (lightProfiniteToLightCondSet.map f) ⊗ₘ
        (LightCondensed.free R).map (lightProfiniteToLightCondSet.map g)) ≫
      (freeLightCondModTensorIso R S₂ T₂).hom =
      (freeLightCondModTensorIso R S₁ T₁).hom ≫
        (LightCondensed.free R).map (lightProfiniteToLightCondSet.map (f ⊗ₘ g)) := by
  dsimp [freeLightCondModTensorIso]
  rw [← Category.assoc, Functor.LaxMonoidal.μ_natural, Category.assoc,
    ← Functor.map_comp, Functor.LaxMonoidal.μ_natural, Functor.map_comp, Category.assoc]

private noncomputable def freeLightCondModHomEquivRaw (S : LightProfinite.{u})
    (M : LightCondMod.{u} R) :
    ((LightCondensed.free R).obj S.toCondensed ⟶ M) ≃ M.obj.obj ⟨S⟩ :=
  ((LightCondensed.freeForgetAdjunction R).homEquiv S.toCondensed M).trans
    (coherentTopology LightProfinite.{u}).yonedaEquiv

private lemma freeLightCondModHomEquivRaw_comp (S : LightProfinite.{u})
    {M N : LightCondMod.{u} R}
    (f : (LightCondensed.free R).obj S.toCondensed ⟶ M) (g : M ⟶ N) :
    freeLightCondModHomEquivRaw R S N (f ≫ g) =
      g.hom.app ⟨S⟩ (freeLightCondModHomEquivRaw R S M f) := by
  change (coherentTopology LightProfinite.{u}).yonedaEquiv
      (((LightCondensed.freeForgetAdjunction R).homEquiv S.toCondensed N) (f ≫ g)) =
    g.hom.app ⟨S⟩ ((coherentTopology LightProfinite.{u}).yonedaEquiv
      (((LightCondensed.freeForgetAdjunction R).homEquiv S.toCondensed M) f))
  rw [Adjunction.homEquiv_naturality_right]
  exact GrothendieckTopology.yonedaEquiv_comp _ _ _

private lemma freeLightCondModHomEquivRaw_precomp {S' S : LightProfinite.{u}} (π : S' ⟶ S)
    (M : LightCondMod.{u} R) (f : (LightCondensed.free R).obj S.toCondensed ⟶ M) :
    freeLightCondModHomEquivRaw R S' M
        ((LightCondensed.free R).map (lightProfiniteToLightCondSet.map π) ≫ f) =
      M.obj.map (Quiver.Hom.op π) (freeLightCondModHomEquivRaw R S M f) := by
  change (coherentTopology LightProfinite.{u}).yonedaEquiv
      (((LightCondensed.freeForgetAdjunction R).homEquiv S'.toCondensed M)
        ((LightCondensed.free R).map (lightProfiniteToLightCondSet.map π) ≫ f)) =
    M.obj.map (Quiver.Hom.op π) ((coherentTopology LightProfinite.{u}).yonedaEquiv
      (((LightCondensed.freeForgetAdjunction R).homEquiv S.toCondensed M) f))
  rw [Adjunction.homEquiv_naturality_left]
  exact (GrothendieckTopology.yonedaEquiv_naturality _ _ _).symm

/-- Natural additive equivalence `(R[S] ⟶ M) ≃+ M(S)` for a light profinite set `S` and
`M : LightCondMod.{u} R`. -/
noncomputable def freeLightCondModHomEquiv (S : LightProfinite.{u}) (M : LightCondMod.{u} R) :
    ((LightCondensed.free R).obj S.toCondensed ⟶ M) ≃+ M.obj.obj ⟨S⟩ :=
  { freeLightCondModHomEquivRaw R S M with
    map_add' := fun f g ↦ by
      have h : ∀ k : (LightCondensed.free R).obj S.toCondensed ⟶ M,
          freeLightCondModHomEquivRaw R S M k =
            k.hom.app ⟨S⟩ (freeLightCondModHomEquivRaw R S _ (𝟙 _)) := by
        intro k
        simpa using freeLightCondModHomEquivRaw_comp R S (𝟙 _) k
      change freeLightCondModHomEquivRaw R S M (f + g) =
        freeLightCondModHomEquivRaw R S M f + freeLightCondModHomEquivRaw R S M g
      rw [h (f + g), h f, h g]
      rfl }

/-- Naturality in the codomain `M` of `freeLightCondModHomEquiv`. -/
@[simp]
theorem freeLightCondModHomEquiv_comp (S : LightProfinite.{u}) {M N : LightCondMod.{u} R}
    (f : (LightCondensed.free R).obj S.toCondensed ⟶ M) (g : M ⟶ N) :
    freeLightCondModHomEquiv R S N (f ≫ g) =
      g.hom.app ⟨S⟩ (freeLightCondModHomEquiv R S M f) :=
  freeLightCondModHomEquivRaw_comp R S f g

/-- Naturality in the light profinite set `S` of `freeLightCondModHomEquiv`. -/
theorem freeLightCondModHomEquiv_precomp {S' S : LightProfinite.{u}} (π : S' ⟶ S)
    (M : LightCondMod.{u} R) (f : (LightCondensed.free R).obj S.toCondensed ⟶ M) :
    freeLightCondModHomEquiv R S' M
        ((LightCondensed.free R).map (lightProfiniteToLightCondSet.map π) ≫ f) =
      M.obj.map (Quiver.Hom.op π) (freeLightCondModHomEquiv R S M f) :=
  freeLightCondModHomEquivRaw_precomp R π M f

/-- Additive upgrade of `internalHomSectionsEquiv`:
`(B ⟶[LightCondMod R] C)(S) ≃+ (B ⊗ R[S] ⟶ C)`. -/
noncomputable def internalHomSectionsAddEquiv (B C : LightCondMod.{u} R)
    (S : LightProfinite.{u}) :
    ((ihom B).obj C).obj.obj ⟨S⟩ ≃+
      (B ⊗ (LightCondensed.free R).obj S.toCondensed ⟶ C) :=
  let e := internalHomSectionsEquiv R B C S
  have hsymm_add : ∀ f₁ f₂ : B ⊗ (LightCondensed.free R).obj S.toCondensed ⟶ C,
      e.symm (f₁ + f₂) = e.symm f₁ + e.symm f₂ := by
    intro f₁ f₂
    have hcurry_add : MonoidalClosed.curry (f₁ + f₂) =
        MonoidalClosed.curry f₁ + MonoidalClosed.curry f₂ := by
      have : (tensorLeft B).Additive := tensorLeft_additive R B
      apply (ihom.adjunction B).homEquiv _ _ |>.symm.injective
      change MonoidalClosed.uncurry (MonoidalClosed.curry (f₁ + f₂)) =
        MonoidalClosed.uncurry (MonoidalClosed.curry f₁ + MonoidalClosed.curry f₂)
      rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_eq,
        show B ◁ (MonoidalClosed.curry f₁ + MonoidalClosed.curry f₂) =
          (tensorLeft B).map (MonoidalClosed.curry f₁ + MonoidalClosed.curry f₂) from rfl,
        Functor.map_add, Preadditive.add_comp]
      change f₁ + f₂ = MonoidalClosed.uncurry (MonoidalClosed.curry f₁) +
        MonoidalClosed.uncurry (MonoidalClosed.curry f₂)
      rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    change freeLightCondModHomEquiv R S ((ihom B).obj C)
        (MonoidalClosed.curry (f₁ + f₂)) =
      freeLightCondModHomEquiv R S ((ihom B).obj C) (MonoidalClosed.curry f₁) +
      freeLightCondModHomEquiv R S ((ihom B).obj C) (MonoidalClosed.curry f₂)
    rw [hcurry_add, map_add]
  { e with
    map_add' := fun x₁ x₂ ↦ by
      change e (x₁ + x₂) = e x₁ + e x₂
      apply e.symm.injective
      rw [hsymm_add, e.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply] }

end InternalHomAdjunction

/-!
## 4. Convergent-Sequence Probes `ℕ ∪ {∞}` and Null-Sequence Free Generators
-/

section ConvergentSequenceAndNullSequences

/-- The continuous inclusion `* ⟶ ℕ∪{∞}` picking out the point at infinity `∞`. -/
def convergentSeqPointInfty : LightProfinite.of PUnit ⟶ ℕ∪{∞} :=
  ConcreteCategory.ofHom ⟨fun _ ↦ (∞ : OnePoint ℕ), continuous_const⟩

/-- The unique terminal morphism `ℕ∪{∞} ⟶ *` in `LightProfinite`. -/
def convergentSeqTerminal : ℕ∪{∞} ⟶ LightProfinite.of PUnit :=
  ConcreteCategory.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩

/-- Evaluation of `convergentSeqPointInfty` sends the unique point to `∞`. -/
@[simp]
theorem convergentSeqPointInfty_apply (x : LightProfinite.of PUnit) :
    convergentSeqPointInfty x = (∞ : OnePoint ℕ) := by
  rfl

/-- Evaluation of `convergentSeqTerminal` sends every point to `PUnit.unit`. -/
@[simp]
theorem convergentSeqTerminal_apply (x : ℕ∪{∞}) :
    convergentSeqTerminal x = PUnit.unit := by
  rfl

/-- The point-at-infinity inclusion is a section of the terminal map `ℕ∪{∞} ⟶ *`. -/
@[simp]
theorem convergentSeqPointInfty_comp_terminal :
    convergentSeqPointInfty ≫ convergentSeqTerminal = 𝟙 (LightProfinite.of PUnit) := by
  ext ⟨⟩

variable (R : Type) [CommRing R]

/-- The point-at-infinity inclusion `R[*] ⟶ R[ℕ∪{∞}]` in `LightCondMod R`. -/
noncomputable def convergentSeqInftyIncl :
    (LightCondensed.free R).obj (LightProfinite.of PUnit).toCondensed ⟶
      (LightCondensed.free R).obj (ℕ∪{∞}).toCondensed :=
  (LightCondensed.free R).map (lightProfiniteToLightCondSet.map convergentSeqPointInfty)

/-- The augmentation morphism `R[ℕ∪{∞}] ⟶ R[*]` induced by collapsing `ℕ∪{∞}` to a point. -/
noncomputable def convergentSeqAugmentation :
    (LightCondensed.free R).obj (ℕ∪{∞}).toCondensed ⟶
      (LightCondensed.free R).obj (LightProfinite.of PUnit).toCondensed :=
  (LightCondensed.free R).map (lightProfiniteToLightCondSet.map convergentSeqTerminal)

/-- The augmentation splits the point-at-infinity inclusion `R[*] ⟶ R[ℕ∪{∞}]`. -/
@[simp]
theorem convergentSeqInftyIncl_comp_augmentation :
    convergentSeqInftyIncl R ≫ convergentSeqAugmentation R =
      𝟙 ((LightCondensed.free R).obj (LightProfinite.of PUnit).toCondensed) := by
  dsimp [convergentSeqInftyIncl, convergentSeqAugmentation]
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    convergentSeqPointInfty_comp_terminal, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id]

/-- The point-at-infinity inclusion `R[*] ⟶ R[ℕ∪{∞}]` is a split monomorphism. -/
theorem convergentSeqInftyIncl_isSplitMono : IsSplitMono (convergentSeqInftyIncl R) :=
  ⟨⟨{ retraction := convergentSeqAugmentation R
      id := convergentSeqInftyIncl_comp_augmentation R }⟩⟩

/-- The augmentation `R[ℕ∪{∞}] ⟶ R[*]` is a split epimorphism. -/
theorem convergentSeqAugmentation_isSplitEpi : IsSplitEpi (convergentSeqAugmentation R) :=
  ⟨⟨{ section_ := convergentSeqInftyIncl R
      id := convergentSeqInftyIncl_comp_augmentation R }⟩⟩

/-- The quotient null-sequence free module `P = R[ℕ∪{∞}] / R[∞]`, defined as the cokernel of the
point-at-infinity inclusion `R[*] ⟶ R[ℕ∪{∞}]`. -/
noncomputable def nullSequenceFreeModule : LightCondMod R :=
  cokernel (convergentSeqInftyIncl R)

/-- The null-sequence free light condensed abelian group `ℤ[ℕ∪{∞}] / ℤ[∞]`. -/
noncomputable def nullSequenceFreeAb : LightCondAb :=
  nullSequenceFreeModule ℤ

/-- The canonical quotient epimorphism `R[ℕ∪{∞}] ⟶ R[ℕ∪{∞}] / R[∞]`. -/
noncomputable def nullSequenceQuotientπ :
    (LightCondensed.free R).obj (ℕ∪{∞}).toCondensed ⟶ nullSequenceFreeModule R :=
  cokernel.π (convergentSeqInftyIncl R)

/-- The point-at-infinity inclusion vanishes upon composition with the quotient projection. -/
@[simp]
theorem convergentSeqInftyIncl_comp_quotientπ :
    convergentSeqInftyIncl R ≫ nullSequenceQuotientπ R = 0 :=
  cokernel.condition (convergentSeqInftyIncl R)

/-- The quotient projection `R[ℕ∪{∞}] ⟶ R[ℕ∪{∞}] / R[∞]` is an epimorphism. -/
theorem nullSequenceQuotientπ_epi : Epi (nullSequenceQuotientπ R) :=
  coequalizer.π_epi

/-- The canonical section `P = R[ℕ∪{∞}] / R[∞] ⟶ R[ℕ∪{∞}]` induced by `1 - aug ≫ incl`. -/
noncomputable def nullSequenceSection :
    nullSequenceFreeModule R ⟶ (LightCondensed.free R).obj (ℕ∪{∞}).toCondensed :=
  cokernel.desc (convergentSeqInftyIncl R)
    (𝟙 _ - convergentSeqAugmentation R ≫ convergentSeqInftyIncl R) <| by
      rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
        convergentSeqInftyIncl_comp_augmentation, Category.id_comp, sub_self]

/-- The projection followed by the canonical section equals the complementary idempotent
`1 - aug ≫ incl`. -/
@[simp]
theorem nullSequenceQuotientπ_comp_section :
    nullSequenceQuotientπ R ≫ nullSequenceSection R =
      𝟙 _ - convergentSeqAugmentation R ≫ convergentSeqInftyIncl R :=
  cokernel.π_desc _ _ _

/-- `nullSequenceSection R` is a right inverse to `nullSequenceQuotientπ R`. -/
@[simp]
theorem nullSequenceSection_comp_quotientπ :
    nullSequenceSection R ≫ nullSequenceQuotientπ R = 𝟙 (nullSequenceFreeModule R) := by
  have : Epi (nullSequenceQuotientπ R) := nullSequenceQuotientπ_epi R
  rw [← cancel_epi (nullSequenceQuotientπ R), ← Category.assoc,
    nullSequenceQuotientπ_comp_section, Preadditive.sub_comp, Category.id_comp, Category.assoc,
    convergentSeqInftyIncl_comp_quotientπ, Limits.comp_zero, sub_zero, Category.comp_id]

/-- The canonical section lands in the kernel of the augmentation `R[ℕ∪{∞}] ⟶ R[*]`. -/
@[simp]
theorem nullSequenceSection_comp_augmentation :
    nullSequenceSection R ≫ convergentSeqAugmentation R = 0 := by
  have : Epi (nullSequenceQuotientπ R) := nullSequenceQuotientπ_epi R
  rw [← cancel_epi (nullSequenceQuotientπ R), ← Category.assoc,
    nullSequenceQuotientπ_comp_section, Preadditive.sub_comp, Category.id_comp, Category.assoc,
    convergentSeqInftyIncl_comp_augmentation, Category.comp_id, sub_self, Limits.comp_zero]

/-- Orthogonal idempotent decomposition of the identity on `R[ℕ∪{∞}]`. -/
theorem nullSequence_id_eq_sum :
    convergentSeqAugmentation R ≫ convergentSeqInftyIncl R +
      nullSequenceQuotientπ R ≫ nullSequenceSection R =
      𝟙 ((LightCondensed.free R).obj (ℕ∪{∞}).toCondensed) := by
  rw [nullSequenceQuotientπ_comp_section, add_sub_cancel]

/-- The canonical short complex `0 ⟶ R[*] ⟶ R[ℕ∪{∞}] ⟶ R[ℕ∪{∞}] / R[∞] ⟶ 0`. -/
noncomputable def nullSequenceShortComplex : ShortComplex (LightCondMod R) :=
  ShortComplex.mk (convergentSeqInftyIncl R) (nullSequenceQuotientπ R)
    (convergentSeqInftyIncl_comp_quotientπ R)

/-- Explicit splitting of `0 ⟶ R[*] ⟶ R[ℕ∪{∞}] ⟶ R[ℕ∪{∞}] / R[∞] ⟶ 0`. -/
noncomputable def nullSequenceShortComplexSplitting :
    (nullSequenceShortComplex R).Splitting where
  r := convergentSeqAugmentation R
  s := nullSequenceSection R
  f_r := convergentSeqInftyIncl_comp_augmentation R
  s_g := nullSequenceSection_comp_quotientπ R
  id := nullSequence_id_eq_sum R

/-- The sequence `0 ⟶ R[*] ⟶ R[ℕ∪{∞}] ⟶ R[ℕ∪{∞}] / R[∞] ⟶ 0` is short exact. -/
theorem nullSequenceShortComplex_shortExact :
    (nullSequenceShortComplex R).ShortExact :=
  (nullSequenceShortComplexSplitting R).shortExact

/-- `nullSequenceFreeModule R` is a direct-summand retract of `R[ℕ∪{∞}]`. -/
noncomputable def nullSequenceFreeModuleRetract :
    Retract (nullSequenceFreeModule R) ((LightCondensed.free R).obj (ℕ∪{∞}).toCondensed) where
  i := nullSequenceSection R
  r := nullSequenceQuotientπ R
  retract := nullSequenceSection_comp_quotientπ R

/-- Canonical isomorphism identifying `P = R[ℕ∪{∞}] / R[∞]` with the kernel of the augmentation
`R[ℕ∪{∞}] ⟶ R[*]`. -/
noncomputable def nullSequenceFreeModuleIsoKernelAugmentation :
    nullSequenceFreeModule R ≅ kernel (convergentSeqAugmentation R) where
  hom := kernel.lift (convergentSeqAugmentation R) (nullSequenceSection R)
    (nullSequenceSection_comp_augmentation R)
  inv := kernel.ι (convergentSeqAugmentation R) ≫ nullSequenceQuotientπ R
  hom_inv_id := by
    rw [← Category.assoc, kernel.lift_ι, nullSequenceSection_comp_quotientπ]
  inv_hom_id := by
    apply equalizer.hom_ext
    rw [Category.assoc, kernel.lift_ι, Category.id_comp, Category.assoc,
      nullSequenceQuotientπ_comp_section, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc, kernel.condition, Limits.zero_comp, sub_zero]

/-- Direct-sum splitting isomorphism `R[ℕ∪{∞}] ≅ R[*] ⊞ (R[ℕ∪{∞}] / R[∞])`. -/
noncomputable def freeNatUnionInftyIsoBiprodNullSequence :
    (LightCondensed.free R).obj (ℕ∪{∞}).toCondensed ≅
      (LightCondensed.free R).obj (LightProfinite.of PUnit).toCondensed ⊞
        nullSequenceFreeModule R :=
  (nullSequenceShortComplexSplitting R).isoBinaryBiproduct

/-- The null-sequence free module `P = R[ℕ∪{∞}] / R[∞]` is internally projective in
`LightCondMod R`. -/
theorem nullSequenceFreeModule_internallyProjective :
    InternallyProjective (nullSequenceFreeModule R) := by
  have : InternallyProjective ((LightCondensed.free R).obj (ℕ∪{∞}).toCondensed) :=
    LightCondensed.internallyProjective_free_natUnionInfty R
  exact InternallyProjective.ofRetract (nullSequenceFreeModuleRetract R)

/-- The null-sequence free light condensed abelian group `ℤ[ℕ∪{∞}] / ℤ[∞]` is internally
projective in `LightCondAb`. -/
theorem nullSequenceFreeAb_internallyProjective :
    InternallyProjective nullSequenceFreeAb :=
  nullSequenceFreeModule_internallyProjective ℤ

/-- Morphisms out of `P = R[ℕ∪{∞}] / R[∞]` into a light condensed `R`-module `M` classify
precisely null sequences in `M`, i.e. convergent sequences `s ∈ M(ℕ∪{∞})` whose evaluation at
`∞` vanishes. -/
noncomputable def nullSequenceFreeModuleHomEquiv (M : LightCondMod R) :
    (nullSequenceFreeModule R ⟶ M) ≃
      { s : M.obj.obj ⟨ℕ∪{∞}⟩ // M.obj.map (Quiver.Hom.op convergentSeqPointInfty) s = 0 } where
  toFun f :=
    ⟨freeLightCondModHomEquiv R (ℕ∪{∞}) M (nullSequenceQuotientπ R ≫ f), by
      have h1 := (freeLightCondModHomEquiv_precomp R convergentSeqPointInfty M
        (nullSequenceQuotientπ R ≫ f)).symm
      rw [h1]
      change freeLightCondModHomEquiv R (LightProfinite.of PUnit) M
        (convergentSeqInftyIncl R ≫ nullSequenceQuotientπ R ≫ f) = 0
      rw [← Category.assoc, convergentSeqInftyIncl_comp_quotientπ, Limits.zero_comp, map_zero]⟩
  invFun s :=
    cokernel.desc (convergentSeqInftyIncl R)
      ((freeLightCondModHomEquiv R (ℕ∪{∞}) M).symm s.1) <| by
        apply (freeLightCondModHomEquiv R (LightProfinite.of PUnit) M).injective
        rw [map_zero]
        change freeLightCondModHomEquiv R (LightProfinite.of PUnit) M
          ((LightCondensed.free R).map (lightProfiniteToLightCondSet.map convergentSeqPointInfty) ≫
            (freeLightCondModHomEquiv R (ℕ∪{∞}) M).symm s.1) = 0
        rw [freeLightCondModHomEquiv_precomp, AddEquiv.apply_symm_apply, s.2]
  left_inv f := by
    dsimp only
    have : Epi (nullSequenceQuotientπ R) := nullSequenceQuotientπ_epi R
    apply (cancel_epi (nullSequenceQuotientπ R)).mp
    have hdesc : nullSequenceQuotientπ R ≫
        cokernel.desc (convergentSeqInftyIncl R)
          ((freeLightCondModHomEquiv R (ℕ∪{∞}) M).symm
            (freeLightCondModHomEquiv R (ℕ∪{∞}) M (nullSequenceQuotientπ R ≫ f)))
          (by
            apply (freeLightCondModHomEquiv R (LightProfinite.of PUnit) M).injective
            rw [map_zero]
            change freeLightCondModHomEquiv R (LightProfinite.of PUnit) M
              ((LightCondensed.free R).map
                (lightProfiniteToLightCondSet.map convergentSeqPointInfty) ≫
                (freeLightCondModHomEquiv R (ℕ∪{∞}) M).symm
                  (freeLightCondModHomEquiv R (ℕ∪{∞}) M (nullSequenceQuotientπ R ≫ f))) = 0
            rw [freeLightCondModHomEquiv_precomp, AddEquiv.apply_symm_apply,
              ← freeLightCondModHomEquiv_precomp]
            change freeLightCondModHomEquiv R (LightProfinite.of PUnit) M
              (convergentSeqInftyIncl R ≫ nullSequenceQuotientπ R ≫ f) = 0
            rw [← Category.assoc, convergentSeqInftyIncl_comp_quotientπ,
              Limits.zero_comp, map_zero]) =
        (freeLightCondModHomEquiv R (ℕ∪{∞}) M).symm
          (freeLightCondModHomEquiv R (ℕ∪{∞}) M (nullSequenceQuotientπ R ≫ f)) :=
      cokernel.π_desc _ _ _
    rw [hdesc, AddEquiv.symm_apply_apply]
  right_inv s := by
    dsimp only
    apply Subtype.ext
    change freeLightCondModHomEquiv R (ℕ∪{∞}) M
      (cokernel.π (convergentSeqInftyIncl R) ≫ cokernel.desc _ _ _) = s.1
    rw [cokernel.π_desc, AddEquiv.apply_symm_apply]

/-- Explicit formula for the underlying section of `nullSequenceFreeModuleHomEquiv`. -/
theorem nullSequenceFreeModuleHomEquiv_apply (M : LightCondMod R)
    (f : nullSequenceFreeModule R ⟶ M) :
    (nullSequenceFreeModuleHomEquiv R M f).1 =
      freeLightCondModHomEquiv R (ℕ∪{∞}) M (nullSequenceQuotientπ R ≫ f) := by
  rfl

/-- Naturality of the null-sequence probe equivalence `nullSequenceFreeModuleHomEquiv` in `M`. -/
@[simp]
theorem nullSequenceFreeModuleHomEquiv_natural {M N : LightCondMod R}
    (f : nullSequenceFreeModule R ⟶ M) (g : M ⟶ N) :
    (nullSequenceFreeModuleHomEquiv R N (f ≫ g)).1 =
      g.hom.app ⟨ℕ∪{∞}⟩ (nullSequenceFreeModuleHomEquiv R M f).1 := by
  rw [nullSequenceFreeModuleHomEquiv_apply, nullSequenceFreeModuleHomEquiv_apply,
    ← Category.assoc, freeLightCondModHomEquiv_comp]

/-- The discrete light condensed abelian group associated to `ℤ`. -/
def discreteIntLightCondAb : LightCondAb :=
  (LightCondMod.LocallyConstant.functor ℤ).obj (ModuleCat.of ℤ ℤ)

private noncomputable def nullSeqDeltaZeroFun (x : OnePoint ℕ) : ℤ := by
  classical
  exact if x = OnePoint.some 0 then 1 else 0

private noncomputable def nullSeqDeltaZero : LocallyConstant (ℕ∪{∞}) ℤ where
  toFun := nullSeqDeltaZeroFun
  isLocallyConstant := by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro y
    by_cases h1 : y = 1
    · subst h1
      have hset : nullSeqDeltaZeroFun ⁻¹' {1} = OnePoint.some '' ({0} : Set ℕ) := by
        ext x
        simp [nullSeqDeltaZeroFun]
      rw [hset]
      exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_discrete _)
    · by_cases h0 : y = 0
      · subst h0
        have hset : nullSeqDeltaZeroFun ⁻¹' {0} =
            ({OnePoint.some 0} : Set (OnePoint ℕ))ᶜ := by
          ext x
          simp [nullSeqDeltaZeroFun]
        rw [hset]
        exact isClosed_singleton.isOpen_compl
      · have hset : nullSeqDeltaZeroFun ⁻¹' {y} = ∅ := by
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
            nullSeqDeltaZeroFun]
          split_ifs
          · exact Ne.symm h1
          · exact Ne.symm h0
        rw [hset]
        exact isOpen_empty

/-- Explicit non-zero null-sequence probe morphism `ℤ[ℕ∪{∞}] / ℤ[∞] ⟶ ℤ_disc` witnessing that
null sequences into discrete `ℤ` are non-trivial. -/
theorem nullSequenceFreeAb_exists_nonzero_discreteInt_probe :
    ∃ φ : nullSequenceFreeAb ⟶ discreteIntLightCondAb, φ ≠ 0 := by
  let s₀ : discreteIntLightCondAb.obj.obj ⟨ℕ∪{∞}⟩ := nullSeqDeltaZero
  have hvanish :
      discreteIntLightCondAb.obj.map (Quiver.Hom.op convergentSeqPointInfty) s₀ = 0 := by
    apply LocallyConstant.ext
    intro ⟨⟩
    change nullSeqDeltaZeroFun (∞ : OnePoint ℕ) = 0
    simp [nullSeqDeltaZeroFun]
  refine ⟨(nullSequenceFreeModuleHomEquiv ℤ discreteIntLightCondAb).symm
    ⟨s₀, hvanish⟩, ?_⟩
  intro hzero
  change (nullSequenceFreeModuleHomEquiv ℤ discreteIntLightCondAb).symm ⟨s₀, hvanish⟩ =
    (0 : nullSequenceFreeModule ℤ ⟶ discreteIntLightCondAb) at hzero
  have hval := congrArg (fun ψ ↦ (nullSequenceFreeModuleHomEquiv ℤ discreteIntLightCondAb ψ).1)
    hzero
  rw [Equiv.apply_symm_apply, nullSequenceFreeModuleHomEquiv_apply,
    Limits.comp_zero, map_zero] at hval
  have hev := congrArg (fun f : LocallyConstant (ℕ∪{∞}) ℤ ↦ f (OnePoint.some 0)) hval
  change nullSeqDeltaZeroFun (OnePoint.some 0) = (0 : ℤ) at hev
  simp [nullSeqDeltaZeroFun] at hev

/-- The null-sequence free light condensed abelian group `ℤ[ℕ∪{∞}] / ℤ[∞]` is non-zero. -/
theorem nullSequenceFreeAb_not_isZero : ¬ IsZero nullSequenceFreeAb := by
  intro hz
  obtain ⟨φ, hφ⟩ := nullSequenceFreeAb_exists_nonzero_discreteInt_probe
  exact hφ (hz.eq_of_src φ 0)

end ConvergentSequenceAndNullSequences

end PaperLib.Condensed.PyknoticSixFunctors
