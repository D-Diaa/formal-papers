module
public import PaperLib.CategoryTheory.Bicategory.Monad
public import PaperLib.CategoryTheory.Bicategory.MoritaDuality
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Module.Pi
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
/-!
# Condensation Completion and Douglas–Reutter Semisimple and Fusion `2`-Categories

Following Christopher L. Douglas and David J. Reutter (*Fusion 2-categories and a state-sum
invariant for 4-manifolds*, Mem. Amer. Math. Soc., 2018), Davide Gaiotto and Theo Johnson-Freyd
(*Condensations in higher categories*, 2019), and Thibault D. Décoppet (*Weak fusion 2-categories*,
Cah. Topol. Géom. Différ. Catég. 63, 2022, 3–24), this module develops under standard Lean axioms:

1. **Gaiotto–Johnson-Freyd `2`-Condensations and Condensation Monads**: `TwoCondensation`,
   `CondensationMonad`, horizontal composition of condensations, canonical Frobenius/separable
   structures induced on `e = f ≫ g`, unital separable Frobenius algebras forgetting `(η, ε)` to
   condensation monads, and matrix-unit Morita condensations `M_{n+1}(k) ⇀⇁ k`.
2. **Semisimple and Fusion `2`-Categories**: a streamlined `SemisimpleTwoCategory k`
   axiomatization, `IsSimpleObj`, the `2`-Schur scalar endomorphism algebra isomorphism
   `k ≃ₐ[k] End(𝟙 X)`, the connected-component relation `connectedComponentRel` proved equivalent
   to existence of a `2`-condensation and shown to be an equivalence relation
   (`simple_connectedComponents_equivalence`), simple-generator `2`-faithfulness,
   `1`-conservativity, and `π₀` classification (`finiteSemisimple_equiv_modMultifusion`), and
   `FusionTwoCategory k` with coherent pentagonators and two-sided duals.
3. **Twisted `G`-Graded `2`-Vector Spaces `2Vect_G^π` and Braided Module Fusion `2`-Categories**:
   normalized group `4`-cocycles `GroupFourCocycle G A` (with Stasheff `K_5` `6`-term cocycle law,
   `3`-cochain coboundaries `d₄ ∘ d₃ = 1`, and nontrivial `ℤ/2ℤ` witness), the explicit `k`-linear
   bicategory of `BasisTree`-indexed `G`-graded `2`-vector spaces, `twoVectTwisted k G π` proved to
   be a fusion `2`-category with `π₀(2Vect_G^π) ≃ G` and duals `V_g^∨ = V_{g⁻¹}`
   (`twoVectTwisted_isFusionTwoCat`), and connected module fusion `2`-categories attached to braided
   fusion `1`-categories (`modBraidedFusion_isConnectedFusionTwoCat`).

## Main declarations

* `FusionTwoCat.TwoCondensation`, `FusionTwoCat.CondensationMonad`,
  `FusionTwoCat.SemisimpleTwoCategory`, `FusionTwoCat.IsSimpleObj`,
  `FusionTwoCat.connectedComponentRel`, `FusionTwoCat.FusionTwoCategory`,
  `FusionTwoCat.GroupFourCocycle`, `FusionTwoCat.twoVectTwisted`,
  `FusionTwoCat.condensationCompletion_isSemisimple`,
  `FusionTwoCat.simple_connectedComponents_equivalence`,
  `FusionTwoCat.finiteSemisimple_equiv_modMultifusion`,
  `FusionTwoCat.twoVectTwisted_isFusionTwoCat`,
  `FusionTwoCat.modBraidedFusion_isConnectedFusionTwoCat`.
-/
@[expose] public section
universe w₁ v₁ u₁ u v
open CategoryTheory CategoryTheory.Bicategory
open scoped BigOperators
namespace FusionTwoCat
/-! ### 1. Gaiotto–Johnson-Freyd `2`-Condensations and Condensation Monads -/
/-- A Gaiotto–Johnson-Freyd *`2`-condensation* `X ⇀⇁ Y` in a bicategory `B` consists of
`1`-morphisms `f : X ⟶ Y` and `g : Y ⟶ X` together with `2`-morphisms `phi : g ≫ f ⟶ 𝟙 Y` and
`gamma : 𝟙 Y ⟶ g ≫ f` satisfying `gamma ≫ phi = 𝟙 (𝟙 Y)`. -/
structure TwoCondensation {B : Type u₁} [Bicategory.{w₁, v₁} B] (X Y : B) where
  /-- Forward `1`-morphism `f : X ⟶ Y`. -/
  f : X ⟶ Y
  /-- Backward `1`-morphism `g : Y ⟶ X`. -/
  g : Y ⟶ X
  /-- Retraction `2`-morphism `phi : g ≫ f ⟶ 𝟙 Y`. -/
  phi : g ≫ f ⟶ 𝟙 Y
  /-- Section `2`-morphism `gamma : 𝟙 Y ⟶ g ≫ f`. -/
  gamma : 𝟙 Y ⟶ g ≫ f
  /-- Section-retraction law `gamma ≫ phi = 𝟙 (𝟙 Y)`. -/
  section_id : gamma ≫ phi = 𝟙 (𝟙 Y)
/-- Identity `2`-condensation `X ⇀⇁ X` on any object `X` of a bicategory `B`. -/
@[simps]
def TwoCondensation.refl {B : Type u₁} [Bicategory.{w₁, v₁} B] (X : B) : TwoCondensation X X where
  f := 𝟙 X
  g := 𝟙 X
  phi := (λ_ (𝟙 X)).hom
  gamma := (λ_ (𝟙 X)).inv
  section_id := (λ_ (𝟙 X)).inv_hom_id
/-- Horizontal composition of `2`-condensations `X ⇀⇁ Y` and `Y ⇀⇁ Z` in a bicategory `B`. -/
@[simps]
def TwoCondensation.trans {B : Type u₁} [Bicategory.{w₁, v₁} B] {X Y Z : B}
    (c₁ : TwoCondensation X Y) (c₂ : TwoCondensation Y Z) : TwoCondensation X Z where
  f := c₁.f ≫ c₂.f
  g := c₂.g ≫ c₁.g
  phi := (α_ c₂.g c₁.g (c₁.f ≫ c₂.f)).hom ≫
    c₂.g ◁ ((α_ c₁.g c₁.f c₂.f).inv ≫ (c₁.phi ▷ c₂.f) ≫ (λ_ c₂.f).hom) ≫ c₂.phi
  gamma := c₂.gamma ≫
    c₂.g ◁ ((λ_ c₂.f).inv ≫ (c₁.gamma ▷ c₂.f) ≫ (α_ c₁.g c₁.f c₂.f).hom) ≫
    (α_ c₂.g c₁.g (c₁.f ≫ c₂.f)).inv
  section_id := by
    have hmid : (c₁.gamma ▷ c₂.f) ≫ (c₁.phi ▷ c₂.f) = 𝟙 (𝟙 Y ≫ c₂.f) := by
      rw [← comp_whiskerRight, c₁.section_id, id_whiskerRight]
    calc
      _ = c₂.gamma ≫ (𝟙 (c₂.g ≫ c₂.f) ⊗≫
            c₂.g ◁ ((c₁.gamma ▷ c₂.f) ≫ (c₁.phi ▷ c₂.f)) ⊗≫ 𝟙 (c₂.g ≫ c₂.f)) ≫ c₂.phi := by
          bicategory
      _ = c₂.gamma ≫ (𝟙 (c₂.g ≫ c₂.f) ⊗≫
            c₂.g ◁ 𝟙 (𝟙 Y ≫ c₂.f) ⊗≫ 𝟙 (c₂.g ≫ c₂.f)) ≫ c₂.phi := by rw [hmid]
      _ = c₂.gamma ≫ 𝟙 (c₂.g ≫ c₂.f) ≫ c₂.phi := by
          congr 1; congr 1; bicategory
      _ = 𝟙 (𝟙 Z) := by rw [Category.id_comp, c₂.section_id]
/-- A *condensation monad* (non-unital separable Frobenius algebra) on an object `X` of a bicategory
`B` consists of an endomorphism `e : X ⟶ X`, multiplication `mu : e ≫ e ⟶ e`, and comultiplication
`delta : e ⟶ e ≫ e` satisfying associativity, coassociativity, the left and right Frobenius laws,
and separability `delta ≫ mu = 𝟙 e`. -/
structure CondensationMonad {B : Type u₁} [Bicategory.{w₁, v₁} B] (X : B) where
  /-- Underlying `1`-endomorphism `e : X ⟶ X`. -/
  e : X ⟶ X
  /-- Multiplication `2`-morphism `mu : e ≫ e ⟶ e`. -/
  mu : e ≫ e ⟶ e
  /-- Comultiplication `2`-morphism `delta : e ⟶ e ≫ e`. -/
  delta : e ⟶ e ≫ e
  /-- Associativity of `mu`. -/
  mul_assoc : (α_ e e e).hom ≫ (e ◁ mu) ≫ mu = (mu ▷ e) ≫ mu
  /-- Coassociativity of `delta`. -/
  comul_coassoc : delta ≫ (delta ▷ e) ≫ (α_ e e e).hom = delta ≫ (e ◁ delta)
  /-- Left Frobenius law `(delta ▷ e) ≫ α ≫ (e ◁ mu) = mu ≫ delta`. -/
  frobenius_left : (delta ▷ e) ≫ (α_ e e e).hom ≫ (e ◁ mu) = mu ≫ delta
  /-- Right Frobenius law `(e ◁ delta) ≫ α⁻¹ ≫ (mu ▷ e) = mu ≫ delta`. -/
  frobenius_right : (e ◁ delta) ≫ (α_ e e e).inv ≫ (mu ▷ e) = mu ≫ delta
  /-- Separability (specialness) identity `delta ≫ mu = 𝟙 e`. -/
  separable : delta ≫ mu = 𝟙 e
private lemma whisker_id_mid_exchange_left {B : Type u₁} [Bicategory.{w₁, v₁} B] {Y : B}
    {u : Y ⟶ Y} (φ : u ⟶ 𝟙 Y) (γ : 𝟙 Y ⟶ u) :
    (𝟙 Y ◁ φ) ≫ (γ ▷ 𝟙 Y) = (λ_ u).hom ≫ (φ ≫ γ) ≫ (ρ_ u).inv := by
  have hlr : (λ_ (𝟙 Y)).inv ≫ (ρ_ (𝟙 Y)).hom = 𝟙 (𝟙 Y) := by
    rw [← unitors_equal]; exact (λ_ (𝟙 Y)).inv_hom_id
  rw [id_whiskerLeft φ, whiskerRight_id γ]; simp only [Category.assoc]; congr 2
  rw [← Category.assoc (λ_ (𝟙 Y)).inv, hlr, Category.id_comp]
private lemma whisker_id_mid_exchange_right {B : Type u₁} [Bicategory.{w₁, v₁} B] {Y : B}
    {u : Y ⟶ Y} (φ : u ⟶ 𝟙 Y) (γ : 𝟙 Y ⟶ u) :
    (φ ▷ 𝟙 Y) ≫ (𝟙 Y ◁ γ) = (ρ_ u).hom ≫ (φ ≫ γ) ≫ (λ_ u).inv := by
  have hrl : (ρ_ (𝟙 Y)).inv ≫ (λ_ (𝟙 Y)).hom = 𝟙 (𝟙 Y) := by
    rw [unitors_equal]; exact (ρ_ (𝟙 Y)).inv_hom_id
  rw [whiskerRight_id φ, id_whiskerLeft γ]; simp only [Category.assoc]; congr 2
  rw [← Category.assoc (ρ_ (𝟙 Y)).inv, hrl, Category.id_comp]
/-- Every `2`-condensation `c : TwoCondensation X Y` canonically induces a `CondensationMonad X` on
`e = c.f ≫ c.g` via `mu = c.f ◁ c.phi ▷ c.g` and `delta = c.f ◁ c.gamma ▷ c.g` (up to coherence). -/
@[simps]
def TwoCondensation.toCondensationMonad {B : Type u₁} [Bicategory.{w₁, v₁} B] {X Y : B}
    (c : TwoCondensation X Y) : CondensationMonad X where
  e := c.f ≫ c.g
  mu := (α_ c.f c.g (c.f ≫ c.g)).hom ≫ c.f ◁ ((α_ c.g c.f c.g).inv ≫ (c.phi ▷ c.g) ≫ (λ_ c.g).hom)
  delta :=
    c.f ◁ ((λ_ c.g).inv ≫ (c.gamma ▷ c.g) ≫ (α_ c.g c.f c.g).hom) ≫ (α_ c.f c.g (c.f ≫ c.g)).inv
  mul_assoc := by
    symm
    calc
      _ = 𝟙 _ ⊗≫ c.f ◁ ((c.phi ▷ (c.g ≫ c.f)) ≫ (𝟙 Y ◁ c.phi)) ▷ c.g ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ c.f ◁ (((c.g ≫ c.f) ◁ c.phi) ≫ (c.phi ▷ 𝟙 Y)) ▷ c.g ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = _ := by bicategory
  comul_coassoc := by
    symm
    calc
      _ = 𝟙 _ ⊗≫ c.f ◁ ((c.gamma ▷ 𝟙 Y) ≫ ((c.g ≫ c.f) ◁ c.gamma)) ▷ c.g ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ c.f ◁ ((𝟙 Y ◁ c.gamma) ≫ (c.gamma ▷ (c.g ≫ c.f))) ▷ c.g ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
      _ = _ := by bicategory
  frobenius_left := by
    have hex : ((c.gamma ▷ (c.g ≫ c.f)) ≫ ((c.g ≫ c.f) ◁ c.phi)) ▷ c.g =
        ((λ_ (c.g ≫ c.f)).hom ▷ c.g) ≫ ((c.phi ▷ c.g) ≫ (c.gamma ▷ c.g)) ≫
          ((ρ_ (c.g ≫ c.f)).inv ▷ c.g) := by
      rw [← whisker_exchange, whisker_id_mid_exchange_left, comp_whiskerRight, comp_whiskerRight,
        comp_whiskerRight]
    calc
      _ = 𝟙 _ ⊗≫ c.f ◁ (((c.gamma ▷ (c.g ≫ c.f)) ≫ ((c.g ≫ c.f) ◁ c.phi)) ▷ c.g) ⊗≫ 𝟙 _ := by
        bicategory
      _ = 𝟙 _ ⊗≫ c.f ◁ (((λ_ (c.g ≫ c.f)).hom ▷ c.g) ≫ ((c.phi ▷ c.g) ≫ (c.gamma ▷ c.g)) ≫
            ((ρ_ (c.g ≫ c.f)).inv ▷ c.g)) ⊗≫ 𝟙 _ := by rw [hex]
      _ = _ := by bicategory
  frobenius_right := by
    have hex : (((c.g ≫ c.f) ◁ c.gamma) ≫ (c.phi ▷ (c.g ≫ c.f))) ▷ c.g =
        ((ρ_ (c.g ≫ c.f)).hom ▷ c.g) ≫ ((c.phi ▷ c.g) ≫ (c.gamma ▷ c.g)) ≫
          ((λ_ (c.g ≫ c.f)).inv ▷ c.g) := by
      rw [whisker_exchange, whisker_id_mid_exchange_right, comp_whiskerRight, comp_whiskerRight,
        comp_whiskerRight]
    calc
      _ = 𝟙 _ ⊗≫ c.f ◁ ((((c.g ≫ c.f) ◁ c.gamma) ≫ (c.phi ▷ (c.g ≫ c.f))) ▷ c.g) ⊗≫ 𝟙 _ := by
        bicategory
      _ = 𝟙 _ ⊗≫ c.f ◁ (((ρ_ (c.g ≫ c.f)).hom ▷ c.g) ≫ ((c.phi ▷ c.g) ≫ (c.gamma ▷ c.g)) ≫
            ((λ_ (c.g ≫ c.f)).inv ▷ c.g)) ⊗≫ 𝟙 _ := by rw [hex]
      _ = _ := by bicategory
  separable := by
    have hsec : (c.gamma ▷ c.g) ≫ (c.phi ▷ c.g) = 𝟙 ((𝟙 Y) ≫ c.g) := by
      rw [← comp_whiskerRight, c.section_id, id_whiskerRight]
    calc
      _ = 𝟙 _ ⊗≫ c.f ◁ ((c.gamma ▷ c.g) ≫ (c.phi ▷ c.g)) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ c.f ◁ 𝟙 ((𝟙 Y) ≫ c.g) ⊗≫ 𝟙 _ := by rw [hsec]
      _ = 𝟙 (c.f ≫ c.g) := by bicategory
/-- In any `CondensationMonad`, `mu ≫ delta : e ≫ e ⟶ e ≫ e` is a `2`-idempotent. -/
theorem CondensationMonad.mu_delta_idempotent {B : Type u₁} [Bicategory.{w₁, v₁} B] {X : B}
    (M : CondensationMonad X) : (M.mu ≫ M.delta) ≫ (M.mu ≫ M.delta) = M.mu ≫ M.delta := by
  rw [Category.assoc, ← Category.assoc M.delta, M.separable, Category.id_comp]
/-- A *unital separable Frobenius algebra* on `X` in `B`; forgetting `(eta, eps)` gives a
`CondensationMonad X` via `.toCondensationMonad`. -/
structure UnitalSeparableFrobeniusAlgebra {B : Type u₁} [Bicategory.{w₁, v₁} B] (X : B) extends
    CondensationMonad X where
  /-- Unit `2`-morphism `eta : 𝟙 X ⟶ e`. -/
  eta : 𝟙 X ⟶ e
  /-- Counit `2`-morphism `eps : e ⟶ 𝟙 X`. -/
  eps : e ⟶ 𝟙 X
  /-- Left unitality `(eta ▷ e) ≫ mu = (λ_ e).hom`. -/
  left_unit : (eta ▷ e) ≫ mu = (λ_ e).hom
  /-- Right unitality `(e ◁ eta) ≫ mu = (ρ_ e).hom`. -/
  right_unit : (e ◁ eta) ≫ mu = (ρ_ e).hom
  /-- Left counitality `delta ≫ (eps ▷ e) = (λ_ e).inv`. -/
  left_counit : delta ≫ (eps ▷ e) = (λ_ e).inv
  /-- Right counitality `delta ≫ (e ◁ eps) = (ρ_ e).inv`. -/
  right_counit : delta ≫ (e ◁ eps) = (ρ_ e).inv
/-! ### 2. Douglas–Reutter Semisimple `2`-Categories, `2`-Schur Lemma, and Connected Components -/
/-- A streamlined axiomatization of a finite semisimple `2`-category over a field `k`, capturing
the axioms from Douglas–Reutter (2018, Def. 1.4.2) needed for `2`-Schur, `2`-condensation, and
connected-component results: a `k`-linear bicategory with `k`-bilinear horizontal whiskering, a
zero object, an object-level binary sum operation `biprodObj`, left and right `1`-morphism
adjoints, splitting of nonzero `2`-morphisms into simple identity `1`-morphisms, and a finite
family `{simpleRep i}_{i ∈ SimpleIdx}` of simple objects through which every `𝟙 (𝟙 X)` factors as
a finite sum. Note that full local semisimplicity, finite-dimensionality of `2`-hom spaces,
condensation-monad splitting, biproduct axioms for `biprodObj`, and orthogonality/idempotence of
`decomposeSimple` are not bundled in this structure. -/
structure SemisimpleTwoCategory (k : Type u) [Field k] where
  /-- Carrier type of objects of the `2`-category. -/
  Obj : Type u
  /-- Underlying bicategory structure on `Obj`. -/
  [instBicategory : Bicategory.{u, u} Obj]
  /-- Preadditive hom-category structure on `X ⟶ Y`. -/
  [instPreadditive : ∀ X Y : Obj, Preadditive (X ⟶ Y)]
  /-- `k`-linear hom-category structure on `X ⟶ Y`. -/
  [instLinear : ∀ X Y : Obj, Linear k (X ⟶ Y)]
  /-- Left whiskering commutes with addition of `2`-morphisms. -/
  whiskerLeft_add : ∀ {X Y Z : Obj} (f : X ⟶ Y) {g h : Y ⟶ Z} (α β : g ⟶ h),
    f ◁ (α + β) = (f ◁ α) + (f ◁ β)
  /-- Right whiskering commutes with addition of `2`-morphisms. -/
  whiskerRight_add : ∀ {X Y Z : Obj} {f g : X ⟶ Y} (α β : f ⟶ g) (h : Y ⟶ Z),
    (α + β) ▷ h = (α ▷ h) + (β ▷ h)
  /-- Left whiskering commutes with scalar multiplication. -/
  whiskerLeft_smul : ∀ {X Y Z : Obj} (f : X ⟶ Y) {g h : Y ⟶ Z} (c : k) (α : g ⟶ h),
    f ◁ (c • α) = c • (f ◁ α)
  /-- Right whiskering commutes with scalar multiplication. -/
  whiskerRight_smul : ∀ {X Y Z : Obj} {f g : X ⟶ Y} (c : k) (α : f ⟶ g) (h : Y ⟶ Z),
    (c • α) ▷ h = c • (α ▷ h)
  /-- Zero object `0` of the `2`-category. -/
  zeroObj : Obj
  /-- Identity `2`-morphism on `𝟙 zeroObj` vanishes. -/
  id_zeroObj : (𝟙 (𝟙 zeroObj : zeroObj ⟶ zeroObj) : (𝟙 zeroObj : zeroObj ⟶ zeroObj) ⟶ 𝟙 zeroObj) = 0
  /-- Object-level binary sum operation `X ⊞ Y` (biproduct axioms are not bundled here). -/
  biprodObj : Obj → Obj → Obj
  /-- Right `1`-morphism adjoint `f ⊣ f^R` for every `1`-morphism `f : X ⟶ Y`. -/
  hasRightAdjoint : ∀ {X Y : Obj} (f : X ⟶ Y), Σ (fR : Y ⟶ X), f ⊣ fR
  /-- Left `1`-morphism adjoint `f^L ⊣ f` for every `1`-morphism `f : X ⟶ Y`. -/
  hasLeftAdjoint : ∀ {X Y : Obj} (f : X ⟶ Y), Σ (fL : Y ⟶ X), fL ⊣ f
  /-- Splitting at simple identity `1`-morphisms: any nonzero `2`-morphism `φ : u ⟶ 𝟙 Y` into a
  `1`-dimensional nonzero `𝟙 Y` admits a section `γ : 𝟙 Y ⟶ u` with `γ ≫ φ = 𝟙 (𝟙 Y)`. -/
  split_epi_of_simple_id : ∀ {Y : Obj} {u : Y ⟶ Y},
    (𝟙 (𝟙 Y : Y ⟶ Y) : (𝟙 Y : Y ⟶ Y) ⟶ 𝟙 Y) ≠ 0 →
    (∀ α : (𝟙 Y : Y ⟶ Y) ⟶ 𝟙 Y, ∃ c : k, α = c • 𝟙 (𝟙 Y)) →
    ∀ φ : u ⟶ 𝟙 Y, φ ≠ 0 → ∃ γ : 𝟙 Y ⟶ u, γ ≫ φ = 𝟙 (𝟙 Y)
  /-- Finite index type of representative simple objects. -/
  SimpleIdx : Type u
  /-- Finiteness of `SimpleIdx`. -/
  [instFintypeSimpleIdx : Fintype SimpleIdx]
  /-- Representative simple object `simpleRep i` for each `i : SimpleIdx`. -/
  simpleRep : SimpleIdx → Obj
  /-- Non-vanishing of `𝟙 (𝟙 (simpleRep i))`. -/
  simpleRep_ne_zero : ∀ i : SimpleIdx,
    (𝟙 (𝟙 (simpleRep i) : simpleRep i ⟶ simpleRep i) :
      (𝟙 (simpleRep i) : simpleRep i ⟶ simpleRep i) ⟶ 𝟙 (simpleRep i)) ≠ 0
  /-- Scalar `2`-endomorphism law `End(𝟙 (simpleRep i)) = k · 𝟙`. -/
  simpleRep_scalar : ∀ (i : SimpleIdx)
    (α : (𝟙 (simpleRep i) : simpleRep i ⟶ simpleRep i) ⟶ 𝟙 (simpleRep i)),
    ∃ c : k, α = c • 𝟙 (𝟙 (simpleRep i))
  /-- Finite decomposition of `𝟙 (𝟙 X)` as a sum of `2`-endomorphisms factoring through
  `{simpleRep (idx m)}_{m : Fin r}` (orthogonality and idempotence are not bundled). -/
  decomposeSimple : ∀ X : Obj,
    Σ (r : ℕ) (idx : Fin r → SimpleIdx) (π : ∀ m : Fin r, X ⟶ simpleRep (idx m))
      (ι : ∀ m : Fin r, simpleRep (idx m) ⟶ X) (q : ∀ m : Fin r, 𝟙 X ⟶ π m ≫ ι m)
      (p : ∀ m : Fin r, π m ≫ ι m ⟶ 𝟙 X),
      PLift (∑ m : Fin r, (q m ≫ p m) = 𝟙 (𝟙 X))
attribute [instance] SemisimpleTwoCategory.instBicategory SemisimpleTwoCategory.instPreadditive
  SemisimpleTwoCategory.instLinear SemisimpleTwoCategory.instFintypeSimpleIdx
/-- An object `X` of `C : SemisimpleTwoCategory k` is *simple* (Douglas–Reutter 2018, Def. 1.2.8) if
`𝟙 (𝟙 X) ≠ 0` and every `2`-endomorphism of `𝟙 X` is a `k`-scalar multiple of `𝟙 (𝟙 X)`. -/
def IsSimpleObj {k : Type u} [Field k] (C : SemisimpleTwoCategory k) (X : C.Obj) : Prop :=
  (𝟙 (𝟙 X : X ⟶ X) : (𝟙 X : X ⟶ X) ⟶ 𝟙 X) ≠ 0 ∧
    ∀ α : (𝟙 X : X ⟶ X) ⟶ 𝟙 X, ∃ c : k, α = c • 𝟙 (𝟙 X)
/-- Connected-component relation `X ~ Y` (`Hom_C(X, Y) ≠ 0`) on objects of `C`. -/
def connectedComponentRel {k : Type u} [Field k] (C : SemisimpleTwoCategory k) (X Y : C.Obj) :
    Prop :=
  ∃ f : X ⟶ Y, (𝟙 f : f ⟶ f) ≠ 0
private lemma SemisimpleTwoCategory.whiskerLeft_zero {k : Type u} [Field k]
    (C : SemisimpleTwoCategory k) {X Y Z : C.Obj} (f : X ⟶ Y) (g h : Y ⟶ Z) :
    f ◁ (0 : g ⟶ h) = 0 := by
  simpa using C.whiskerLeft_smul f (0 : k) (0 : g ⟶ h)
private lemma SemisimpleTwoCategory.whiskerRight_zero {k : Type u} [Field k]
    (C : SemisimpleTwoCategory k) {X Y Z : C.Obj} (f g : X ⟶ Y) (h : Y ⟶ Z) :
    (0 : f ⟶ g) ▷ h = 0 := by
  simpa using C.whiskerRight_smul (0 : k) (0 : f ⟶ g) h
private lemma SemisimpleTwoCategory.whiskerLeft_sub {k : Type u} [Field k]
    (C : SemisimpleTwoCategory k) {X Y Z : C.Obj} (f : X ⟶ Y) {g h : Y ⟶ Z} (α β : g ⟶ h) :
    f ◁ (α - β) = (f ◁ α) - (f ◁ β) := by
  have hneg : f ◁ (-β) = -(f ◁ β) := by
    simpa using C.whiskerLeft_smul f (-1 : k) β
  rw [sub_eq_add_neg, C.whiskerLeft_add, hneg, ← sub_eq_add_neg]
private lemma SemisimpleTwoCategory.sum_whiskerRight {k : Type u} [Field k]
    (C : SemisimpleTwoCategory k) {X Y Z : C.Obj} {f g : X ⟶ Y} {ι : Type*} (s : Finset ι)
    (α : ι → (f ⟶ g)) (h : Y ⟶ Z) :
    (∑ m ∈ s, α m) ▷ h = ∑ m ∈ s, (α m ▷ h) := by
  induction s using Finset.cons_induction with
  | empty => simpa using C.whiskerRight_zero f g h
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, C.whiskerRight_add, ih]
/-- **Douglas–Reutter Lemma 1.2.15**: for any nonzero `1`-morphism `f : X ⟶ Y` and right adjoint
`adj : f ⊣ g`, the counit `adj.counit : g ≫ f ⟶ 𝟙 Y` is nonzero. -/
theorem SemisimpleTwoCategory.counit_ne_zero_of_id_ne_zero {k : Type u} [Field k]
    (C : SemisimpleTwoCategory k) {X Y : C.Obj} {f : X ⟶ Y} {g : Y ⟶ X} (adj : f ⊣ g)
    (hf : (𝟙 f : f ⟶ f) ≠ 0) : adj.counit ≠ 0 := by
  intro hc
  have hz : leftZigzag adj.unit adj.counit = 0 := by
    dsimp only [leftZigzag, bicategoricalComp]
    rw [hc, C.whiskerLeft_zero, Limits.comp_zero, Limits.comp_zero]
  have hlr : (λ_ f).hom ≫ (ρ_ f).inv = 0 := adj.left_triangle ▸ hz
  apply hf
  calc
    𝟙 f = (λ_ f).inv ≫ ((λ_ f).hom ≫ (ρ_ f).inv) ≫ (ρ_ f).hom := by simp
    _ = 0 := by rw [hlr, Limits.zero_comp, Limits.comp_zero]
/-- **`2`-Schur Scalar Algebra Equivalence**: for any simple object `X` of `C`, scalar multiples of
`𝟙 (𝟙 X)` establish a `k`-algebra isomorphism `k ≃ₐ[k] End(𝟙 X)`. -/
noncomputable def IsSimpleObj.scalarAlgEquiv {k : Type u} [Field k] {C : SemisimpleTwoCategory k}
    {X : C.Obj} (hX : IsSimpleObj C X) : k ≃ₐ[k] End (𝟙 X : X ⟶ X) :=
  AlgEquiv.ofBijective (Algebra.ofId k (End (𝟙 X : X ⟶ X)))
    ⟨fun a b hab ↦ by
       by_contra hne
       have hd0 : Algebra.ofId k (End (𝟙 X : X ⟶ X)) (a - b) = 0 := by
         rw [map_sub, hab, sub_self]
       have h1 : (1 : End (𝟙 X : X ⟶ X)) = 0 := by
         rw [← map_one (Algebra.ofId k (End (𝟙 X : X ⟶ X))),
           ← mul_inv_cancel₀ (sub_ne_zero.2 hne), map_mul, hd0, zero_mul]
       exact hX.1 (congrArg End.asHom h1),
     fun α ↦
       let ⟨c, hc⟩ := hX.2 α.asHom
       ⟨c, End.ext (by
         rw [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
         exact hc.symm)⟩⟩
/-- **Douglas–Reutter Simple Connected-Component & Condensation Equivalence Theorem**
(Prop. 1.2.15, Prop. 1.2.19, Thm. 1.4.8(i)): on simple objects of `C`, `connectedComponentRel C`
coincides with existence of a `2`-condensation `TwoCondensation X Y` and defines an equivalence
relation (`refl`, `symm`, `trans`), while every representative `C.simpleRep i` is simple. -/
theorem simple_connectedComponents_equivalence {k : Type u} [Field k]
    (C : SemisimpleTwoCategory k) :
    (∀ i : C.SimpleIdx, IsSimpleObj C (C.simpleRep i)) ∧
    (∀ {X Y : C.Obj}, IsSimpleObj C Y →
      (connectedComponentRel C X Y ↔ Nonempty (TwoCondensation X Y))) ∧
    (∀ {X : C.Obj}, IsSimpleObj C X → connectedComponentRel C X X) ∧
    (∀ {X Y : C.Obj}, IsSimpleObj C X → IsSimpleObj C Y →
      connectedComponentRel C X Y → connectedComponentRel C Y X) ∧
    (∀ {X Y Z : C.Obj}, IsSimpleObj C Y → IsSimpleObj C Z →
      connectedComponentRel C X Y → connectedComponentRel C Y Z →
      connectedComponentRel C X Z) := by
  have hRep (i : C.SimpleIdx) : IsSimpleObj C (C.simpleRep i) :=
    ⟨C.simpleRep_ne_zero i, C.simpleRep_scalar i⟩
  have hCond {X Y : C.Obj} (hY : IsSimpleObj C Y) :
      connectedComponentRel C X Y ↔ Nonempty (TwoCondensation X Y) := by
    constructor
    · rintro ⟨f, hf⟩
      let adj := (C.hasRightAdjoint f).2
      have hne := C.counit_ne_zero_of_id_ne_zero adj hf
      obtain ⟨γ, hγ⟩ := C.split_epi_of_simple_id hY.1 hY.2 adj.counit hne
      exact ⟨⟨f, (C.hasRightAdjoint f).1, adj.counit, γ, hγ⟩⟩
    · rintro ⟨c⟩
      refine ⟨c.f, fun hf0 ↦ hY.1 ?_⟩
      have hgf0 : (𝟙 (c.g ≫ c.f) : c.g ≫ c.f ⟶ c.g ≫ c.f) = 0 := by
        rw [← Bicategory.whiskerLeft_id c.g c.f, hf0, C.whiskerLeft_zero]
      rw [← c.section_id, ← Category.id_comp c.phi, hgf0, Limits.zero_comp,
        Limits.comp_zero]
  refine ⟨hRep, fun hY ↦ hCond hY, fun hX ↦ ⟨𝟙 _, hX.1⟩, fun _ hY hXY ↦ ?_,
    fun hY hZ hXY hYZ ↦ (hCond hZ).2 ⟨((hCond hY).1 hXY).some.trans ((hCond hZ).1 hYZ).some⟩⟩
  obtain ⟨c⟩ := (hCond hY).1 hXY
  refine ⟨c.g, fun hg0 ↦ hY.1 ?_⟩
  have hgf0 : (𝟙 (c.g ≫ c.f) : c.g ≫ c.f ⟶ c.g ≫ c.f) = 0 := by
    rw [← Bicategory.id_whiskerRight c.g c.f, hg0, C.whiskerRight_zero]
  rw [← c.section_id, ← Category.id_comp c.phi, hgf0, Limits.zero_comp, Limits.comp_zero]
/-- Setoid of connected components `π₀(C)` on `C.SimpleIdx`. -/
def simpleComponentSetoid {k : Type u} [Field k] (C : SemisimpleTwoCategory k) :
    Setoid C.SimpleIdx where
  r i j := connectedComponentRel C (C.simpleRep i) (C.simpleRep j)
  iseqv :=
    let H := simple_connectedComponents_equivalence C
    ⟨fun i ↦ H.2.2.1 (H.1 i), fun {i j} h ↦ H.2.2.2.1 (H.1 i) (H.1 j) h,
     fun {_ j l} h₁ h₂ ↦ H.2.2.2.2 (H.1 j) (H.1 l) h₁ h₂⟩
/-- **Simple-Generator Faithfulness, Conservativity, and Component Classification**
(cf. Douglas–Reutter 2018, Thm. 1.4.8(i)): in any `C : SemisimpleTwoCategory k`, testing along
all `1`-morphisms `u : C.simpleRep i ⟶ W` from the simple generators is `2`-faithful
(`θ₁ = θ₂` iff `u ◁ θ₁ = u ◁ θ₂` for all `i, u`) and `1`-conservative (`𝟙 h = 0` iff
`𝟙 (u ≫ h) = 0` for all `i, u`), every nonzero object is connected to some `C.simpleRep i`, and
all simple representatives are mutually connected iff `Quotient (simpleComponentSetoid C)` has a
unique element (`|π₀(C)| = 1`). Note: this states the quantifier-level faithfulness,
conservativity, and `π₀` characterizations without constructing a generator direct sum `G`,
endomorphism multifusion category, or module-category equivalence. -/
theorem finiteSemisimple_equiv_modMultifusion {k : Type u} [Field k]
    (C : SemisimpleTwoCategory k) :
    (∀ {W Z : C.Obj} {h h' : W ⟶ Z} (θ₁ θ₂ : h ⟶ h'),
      θ₁ = θ₂ ↔ ∀ (i : C.SimpleIdx) (u : C.simpleRep i ⟶ W), u ◁ θ₁ = u ◁ θ₂) ∧
    (∀ {W Z : C.Obj} (h : W ⟶ Z),
      (𝟙 h : h ⟶ h) = 0 ↔ ∀ (i : C.SimpleIdx) (u : C.simpleRep i ⟶ W), 𝟙 (u ≫ h) = 0) ∧
    (∀ X : C.Obj, (𝟙 (𝟙 X : X ⟶ X) : (𝟙 X : X ⟶ X) ⟶ 𝟙 X) ≠ 0 ↔
      ∃ i : C.SimpleIdx, connectedComponentRel C X (C.simpleRep i)) ∧
    ((Nonempty C.SimpleIdx ∧
      ∀ i j : C.SimpleIdx, connectedComponentRel C (C.simpleRep i) (C.simpleRep j)) ↔
      Nonempty (Unique (Quotient (simpleComponentSetoid C)))) := by
  have hZero {W Z : C.Obj} {h h' : W ⟶ Z} (θ : h ⟶ h') :
      θ = 0 ↔ ∀ (i : C.SimpleIdx) (u : C.simpleRep i ⟶ W), u ◁ θ = 0 := by
    refine ⟨fun h0 _ u ↦ h0 ▸ C.whiskerLeft_zero u h h', fun hu ↦ ?_⟩
    obtain ⟨r, idx, π, ι, q, p, ⟨hsum⟩⟩ := C.decomposeSimple W
    have hθ : θ = (λ_ h).inv ≫ ((𝟙 (𝟙 W)) ▷ h) ≫ (𝟙 W ◁ θ) ≫ (λ_ h').hom := by
      rw [id_whiskerRight, Category.id_comp, leftUnitor_naturality, Iso.inv_hom_id_assoc]
    have hsumW : ((𝟙 (𝟙 W)) ▷ h) ≫ (𝟙 W ◁ θ) = 0 := by
      rw [← hsum, C.sum_whiskerRight, Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [comp_whiskerRight, Category.assoc, ← whisker_exchange (p m) θ]
      have hpi : (π m ≫ ι m) ◁ θ = 0 := by
        rw [comp_whiskerLeft, hu (idx m) (ι m), C.whiskerLeft_zero, Limits.zero_comp,
          Limits.comp_zero]
      rw [hpi, Limits.zero_comp, Limits.comp_zero]
    rw [hθ, ← Category.assoc ((𝟙 (𝟙 W)) ▷ h), hsumW, Limits.zero_comp, Limits.comp_zero]
  refine ⟨fun θ₁ θ₂ ↦ ?_, fun h ↦ ?_, fun X ↦ ?_, ?_⟩
  · rw [← sub_eq_zero, hZero (θ₁ - θ₂)]
    simp only [C.whiskerLeft_sub, sub_eq_zero]
  · simpa [Bicategory.whiskerLeft_id] using hZero (𝟙 h)
  · constructor
    · intro hX
      obtain ⟨r, idx, π, ι, q, p, ⟨hsum⟩⟩ := C.decomposeSimple X
      by_contra hall
      apply hX; rw [← hsum]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hπ0 : (𝟙 (π m) : π m ⟶ π m) = 0 :=
        by_contra fun hne ↦ hall ⟨idx m, π m, hne⟩
      have h0 : 𝟙 (π m ≫ ι m) = (0 : π m ≫ ι m ⟶ π m ≫ ι m) := by
        rw [← Bicategory.id_whiskerRight (π m) (ι m), hπ0, C.whiskerRight_zero]
      rw [← Category.id_comp (p m), h0, Limits.zero_comp, Limits.comp_zero]
    · rintro ⟨i, f, hf⟩ hX0
      apply hf
      have : 𝟙 f = (λ_ f).inv ≫ (𝟙 (𝟙 X) ▷ f) ≫ (λ_ f).hom := by simp
      rw [this, hX0, C.whiskerRight_zero, Limits.zero_comp, Limits.comp_zero]
  · constructor
    · rintro ⟨⟨i₀⟩, hall⟩
      exact ⟨{ default := Quotient.mk _ i₀
               uniq := Quotient.ind fun j ↦ Quotient.sound (hall j i₀) }⟩
    · rintro ⟨hU⟩
      let q₀ : Quotient (simpleComponentSetoid C) := hU.default
      obtain ⟨i₀, hi₀⟩ := Quotient.exists_rep q₀
      exact ⟨⟨i₀⟩, fun i j ↦ Quotient.exact (hU.uniq (Quotient.mk _ i) ▸
        (hU.uniq (Quotient.mk _ j)).symm)⟩
/-! ### 3. `BasisTree` Graded `2`-Vector Bicategory and Condensation Completion -/
/-- Small inductive code in `Type 0` for finite object-summand index types. -/
inductive ObjTree : Type
  | empty : ObjTree
  | unit : ObjTree
  | sum : ObjTree → ObjTree → ObjTree
  | prod : ObjTree → ObjTree → ObjTree
/-- Finite object-summand index type in `Type 0` decoded from an `ObjTree` code. -/
abbrev ObjTree.Idx : ObjTree → Type
  | .empty => PEmpty
  | .unit => PUnit
  | .sum A B => A.Idx ⊕ B.Idx
  | .prod A B => A.Idx × B.Idx
/-- Cardinality of `B.Idx` computed structurally on `B : ObjTree`. -/
def ObjTree.card : ObjTree → ℕ
  | .empty => 0
  | .unit => 1
  | .sum A B => A.card + B.card
  | .prod A B => A.card * B.card
/-- Computable bijection `B.Idx ≃ Fin B.card` for any `B : ObjTree`. -/
def ObjTree.equivFin : (B : ObjTree) → B.Idx ≃ Fin B.card
  | .empty => ⟨PEmpty.elim, Fin.elim0, fun x ↦ x.elim, fun y ↦ y.elim0⟩
  | .unit =>
      ⟨fun _ ↦ ⟨0, Nat.zero_lt_one⟩, fun _ ↦ (), fun ⟨⟩ ↦ rfl,
        fun ⟨_, hy⟩ ↦ Fin.ext (Nat.lt_one_iff.1 hy).symm⟩
  | .sum A B => (Equiv.sumCongr A.equivFin B.equivFin).trans finSumFinEquiv
  | .prod A B => (Equiv.prodCongr A.equivFin B.equivFin).trans finProdFinEquiv
instance instFintypeObjTreeIdx : (B : ObjTree) → Fintype B.Idx
  | .empty => inferInstanceAs (Fintype PEmpty)
  | .unit => inferInstanceAs (Fintype PUnit)
  | .sum A B => @instFintypeSum A.Idx B.Idx (instFintypeObjTreeIdx A) (instFintypeObjTreeIdx B)
  | .prod A B => @instFintypeProd A.Idx B.Idx (instFintypeObjTreeIdx A) (instFintypeObjTreeIdx B)
instance instDecidableEqObjTreeIdx : (B : ObjTree) → DecidableEq B.Idx
  | .empty => inferInstanceAs (DecidableEq PEmpty)
  | .unit => inferInstanceAs (DecidableEq PUnit)
  | .sum A B =>
      @instDecidableEqSum A.Idx B.Idx (instDecidableEqObjTreeIdx A) (instDecidableEqObjTreeIdx B)
  | .prod A B =>
      @instDecidableEqProd A.Idx B.Idx (instDecidableEqObjTreeIdx A) (instDecidableEqObjTreeIdx B)
/-- Small inductive code in `Type 0` for finite `1`-morphism matrix entry basis types. -/
inductive BasisTree : Type
  | empty : BasisTree
  | unit : BasisTree
  | eqObj : (B : ObjTree) → B.Idx → B.Idx → BasisTree
  | sum : BasisTree → BasisTree → BasisTree
  | prod : BasisTree → BasisTree → BasisTree
  | sigma : (B : ObjTree) → (B.Idx → BasisTree) → BasisTree
/-- Finite carrier type in `Type 0` decoded from a `BasisTree` code. -/
abbrev BasisTree.Idx : BasisTree → Type
  | .empty => PEmpty
  | .unit => PUnit
  | .eqObj _ i j => PLift (i = j)
  | .sum A B => A.Idx ⊕ B.Idx
  | .prod A B => A.Idx × B.Idx
  | .sigma B F => Σ b : B.Idx, (F b).Idx
instance instFintypeBasisTreeIdx : (B : BasisTree) → Fintype B.Idx
  | .empty => inferInstanceAs (Fintype PEmpty)
  | .unit => inferInstanceAs (Fintype PUnit)
  | .eqObj B i j =>
      let _ : DecidableEq B.Idx := instDecidableEqObjTreeIdx B
      inferInstanceAs (Fintype (PLift (i = j)))
  | .sum A B => @instFintypeSum A.Idx B.Idx (instFintypeBasisTreeIdx A) (instFintypeBasisTreeIdx B)
  | .prod A B =>
      @instFintypeProd A.Idx B.Idx (instFintypeBasisTreeIdx A) (instFintypeBasisTreeIdx B)
  | .sigma B F =>
      @Sigma.instFintype B.Idx (fun b ↦ (F b).Idx)
        (fun b ↦ instFintypeBasisTreeIdx (F b)) (instFintypeObjTreeIdx B)
instance instDecidableEqBasisTreeIdx : (B : BasisTree) → DecidableEq B.Idx
  | .empty => inferInstanceAs (DecidableEq PEmpty)
  | .unit => inferInstanceAs (DecidableEq PUnit)
  | .eqObj _ i j => inferInstanceAs (DecidableEq (PLift (i = j)))
  | .sum A B =>
      @instDecidableEqSum A.Idx B.Idx (instDecidableEqBasisTreeIdx A)
        (instDecidableEqBasisTreeIdx B)
  | .prod A B =>
      @instDecidableEqProd A.Idx B.Idx (instDecidableEqBasisTreeIdx A)
        (instDecidableEqBasisTreeIdx B)
  | .sigma B F =>
      @instDecidableEqSigma B.Idx (fun b ↦ (F b).Idx) (instDecidableEqObjTreeIdx B)
        (fun b ↦ instDecidableEqBasisTreeIdx (F b))
/-- An `I`-graded finite `2`-vector object over `k`, specified by a finite basis tree `basis` and
component grading `grade : basis.Idx → I`. -/
structure GradedObj (k : Type u) (I : Type u) : Type u where
  /-- Finite index code of simple summands. -/
  basis : ObjTree
  /-- Grade label of each summand in `I`. -/
  grade : basis.Idx → I
/-- Grade-preserving `1`-morphism (matrix of finite-dimensional vector spaces) `X ⟶ Y`. -/
structure GradedHom {k I : Type u} (X Y : GradedObj k I) : Type u where
  /-- Matrix entry basis code `entry i j` at `(i, j)`. -/
  entry : X.basis.Idx → Y.basis.Idx → BasisTree
  /-- Off-grade vanishing: `entry i j` has empty basis whenever `X.grade i ≠ Y.grade j`. -/
  grade_zero : ∀ i j, X.grade i ≠ Y.grade j → IsEmpty (entry i j).Idx
  /-- Universe witness keeping `GradedHom X Y` in `Type u`. -/
  uTag : PUnit.{u + 1} := ⟨⟩
@[instance_reducible]
instance instCategoryStructGradedObj (k I : Type u) : CategoryStruct.{u} (GradedObj k I) where
  Hom := GradedHom
  id X :=
    { entry := fun i j ↦ .eqObj X.basis i j
      grade_zero := fun _ _ hne ↦ ⟨fun ⟨h⟩ ↦ hne (congrArg X.grade h)⟩ }
  comp {X Y _} M N :=
    { entry := fun i l ↦ .sigma Y.basis fun j ↦ .prod (M.entry i j) (N.entry j l)
      grade_zero := fun i l hne ↦ ⟨fun ⟨j, m, n⟩ ↦ by
        by_cases hij : X.grade i = Y.grade j
        · exact (N.grade_zero j l (fun hjl ↦ hne (hij.trans hjl))).false n
        · exact (M.grade_zero i j hij).false m⟩ }
/-- `k`-linear `2`-morphism between `GradedHom` matrices `M, N : X ⟶ Y`. -/
@[ext]
structure GradedTwoHom {k I : Type u} [Field k] {X Y : GradedObj k I} (M N : X ⟶ Y) :
    Type u where
  /-- Component `k`-linear map on each `(i, j)` matrix block. -/
  app : ∀ (i : X.basis.Idx) (j : Y.basis.Idx),
    ((M.entry i j).Idx → k) →ₗ[k] ((N.entry i j).Idx → k)
@[instance_reducible]
instance instCategoryGradedHom {k I : Type u} [Field k] (X Y : GradedObj k I) :
    Category.{u} (X ⟶ Y) where
  Hom := GradedTwoHom
  id _ := ⟨fun _ _ ↦ LinearMap.id⟩
  comp α β := ⟨fun i j ↦ (β.app i j).comp (α.app i j)⟩
/-- Pointwise extensionality for `2`-morphisms in `X ⟶ Y`. -/
@[ext]
lemma gradedHom_hom_ext {k I : Type u} [Field k] {X Y : GradedObj k I}
    {M N : X ⟶ Y} {α β : M ⟶ N} (h : ∀ i j, α.app i j = β.app i j) : α = β :=
  GradedTwoHom.ext (funext fun i ↦ funext fun j ↦ h i j)
instance instPreadditiveGradedHom {k I : Type u} [Field k] (X Y : GradedObj k I) :
    Preadditive (X ⟶ Y) where
  homGroup _ _ :=
    { add := fun α β ↦ ⟨fun i j ↦ α.app i j + β.app i j⟩
      zero := ⟨fun _ _ ↦ 0⟩
      neg := fun α ↦ ⟨fun i j ↦ -α.app i j⟩
      sub := fun α β ↦ ⟨fun i j ↦ α.app i j - β.app i j⟩
      nsmul := fun n α ↦ ⟨fun i j ↦ n • α.app i j⟩
      zsmul := fun z α ↦ ⟨fun i j ↦ z • α.app i j⟩
      add_assoc := fun _ _ _ ↦ gradedHom_hom_ext fun _ _ ↦ add_assoc _ _ _
      zero_add := fun _ ↦ gradedHom_hom_ext fun _ _ ↦ zero_add _
      add_zero := fun _ ↦ gradedHom_hom_ext fun _ _ ↦ add_zero _
      neg_add_cancel := fun _ ↦ gradedHom_hom_ext fun _ _ ↦ neg_add_cancel _
      add_comm := fun _ _ ↦ gradedHom_hom_ext fun _ _ ↦ add_comm _ _
      sub_eq_add_neg := fun _ _ ↦ gradedHom_hom_ext fun _ _ ↦ sub_eq_add_neg _ _
      nsmul_zero := fun _ ↦ gradedHom_hom_ext fun _ _ ↦ zero_smul _ _
      nsmul_succ := fun n _ ↦ gradedHom_hom_ext fun _ _ ↦ succ_nsmul _ n
      zsmul_zero' := fun _ ↦ gradedHom_hom_ext fun _ _ ↦ zero_smul _ _
      zsmul_succ' := fun n _ ↦ gradedHom_hom_ext fun _ _ ↦ SubNegMonoid.zsmul_succ' n _
      zsmul_neg' := fun n _ ↦ gradedHom_hom_ext fun _ _ ↦ SubNegMonoid.zsmul_neg' n _ }
  add_comp _ _ _ _ _ _ := gradedHom_hom_ext fun _ _ ↦ LinearMap.comp_add _ _ _
  comp_add _ _ _ _ _ _ := gradedHom_hom_ext fun _ _ ↦ LinearMap.add_comp _ _ _
instance instLinearGradedHom {k I : Type u} [Field k] (X Y : GradedObj k I) :
    Linear k (X ⟶ Y) where
  homModule _ _ :=
    { smul := fun c α ↦ ⟨fun i j ↦ c • α.app i j⟩
      one_smul := fun _ ↦ gradedHom_hom_ext fun _ _ ↦ one_smul k _
      mul_smul := fun c d _ ↦ gradedHom_hom_ext fun _ _ ↦ mul_smul c d _
      smul_zero := fun c ↦ gradedHom_hom_ext fun _ _ ↦ smul_zero c
      smul_add := fun c _ _ ↦ gradedHom_hom_ext fun _ _ ↦ smul_add c _ _
      add_smul := fun c d _ ↦ gradedHom_hom_ext fun _ _ ↦ add_smul c d _
      zero_smul := fun _ ↦ gradedHom_hom_ext fun _ _ ↦ zero_smul k _ }
  smul_comp _ _ _ c _ _ := gradedHom_hom_ext fun _ _ ↦ LinearMap.comp_smul _ c _
  comp_smul _ _ _ _ c _ := gradedHom_hom_ext fun _ _ ↦ LinearMap.smul_comp c _ _
/-- Pullback `k`-linear map along an equivalence. -/
def reindexLin (k : Type u) [Field k] {A B : Type} (e : A ≃ B) : (A → k) →ₗ[k] (B → k) where
  toFun v b := v (e.symm b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma reindexLin_symm_comp (k : Type u) [Field k] {A B : Type} (e : A ≃ B) :
    (reindexLin k e.symm).comp (reindexLin k e) = LinearMap.id := by
  ext v a; simp [reindexLin]
lemma reindexLin_comp_symm (k : Type u) [Field k] {A B : Type} (e : A ≃ B) :
    (reindexLin k e).comp (reindexLin k e.symm) = LinearMap.id := by
  ext v b; simp [reindexLin]
private lemma linearMap_comm_eval {k : Type u} [Field k] {A A' B B' : Type}
    [Finite A] (f : (A → k) →ₗ[k] (A' → k)) (g : (B → k) →ₗ[k] (B' → k))
    (w : A → B → k) (a' : A') (b' : B') :
    g (fun b ↦ f (fun a ↦ w a b) a') b' = f (fun a ↦ g (fun b ↦ w a b) b') a' := by
  classical
  cases nonempty_fintype A
  have hw (b : B) : (fun a ↦ w a b) = ∑ a : A, w a b • Pi.single a (1 : k) := by
    ext a₀; rw [Finset.sum_apply]; simp [Pi.single_apply]
  have hw2 : (fun a ↦ g (fun b ↦ w a b) b') =
      ∑ a : A, g (fun b ↦ w a b) b' • Pi.single a (1 : k) := by
    ext a₀; rw [Finset.sum_apply]; simp [Pi.single_apply]
  have hg_fn : (fun b ↦ f (fun a ↦ w a b) a') =
      ∑ a : A, f (Pi.single a (1 : k)) a' • (fun b ↦ w a b) := by
    ext b; rw [hw b, map_sum, Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [mul_comm]
  rw [hg_fn, map_sum, Finset.sum_apply, hw2, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun a _ ↦ by simp [mul_comm]
/-- Associator index equivalence for `GradedObj`. -/
def assocEquiv {J K : Type} {A : J → Type} {B : J → K → Type} {C : K → Type} :
    (Σ k : K, (Σ j : J, A j × B j k) × C k) ≃ (Σ j : J, A j × (Σ k : K, B j k × C k)) where
  toFun | ⟨k, ⟨j, a, b⟩, c⟩ => ⟨j, a, ⟨k, b, c⟩⟩
  invFun | ⟨j, a, ⟨k, b, c⟩⟩ => ⟨k, ⟨j, a, b⟩, c⟩
  left_inv | ⟨_, ⟨_, _, _⟩, _⟩ => rfl
  right_inv | ⟨_, _, ⟨_, _, _⟩⟩ => rfl
/-- Left unitor index equivalence for `GradedObj`. -/
def leftUnitEquiv {J : Type} (i : J) (M : J → Type) :
    (Σ j : J, PLift (i = j) × M j) ≃ M i where
  toFun | ⟨_, ⟨rfl⟩, m⟩ => m
  invFun m := ⟨i, ⟨rfl⟩, m⟩
  left_inv | ⟨_, ⟨rfl⟩, _⟩ => rfl
  right_inv _ := rfl
/-- Right unitor index equivalence for `GradedObj`. -/
def rightUnitEquiv {J : Type} (l : J) (M : J → Type) :
    (Σ j : J, M j × PLift (j = l)) ≃ M l where
  toFun | ⟨_, m, ⟨rfl⟩⟩ => m
  invFun m := ⟨l, m, ⟨rfl⟩⟩
  left_inv | ⟨_, _, ⟨rfl⟩⟩ => rfl
  right_inv _ := rfl
@[instance_reducible]
instance instBicategoryGradedObj (k I : Type u) [Field k] :
    Bicategory.{u, u} (GradedObj k I) where
  homCategory X Y := instCategoryGradedHom X Y
  whiskerLeft M _ _ β :=
    GradedTwoHom.mk fun i l ↦
      { toFun := fun v ⟨j, m, n'⟩ ↦ β.app j l (fun n ↦ v ⟨j, m, n⟩) n'
        map_add' := fun v₁ v₂ ↦ funext fun ⟨j, m, n'⟩ ↦ by
          change β.app j l ((fun n ↦ v₁ ⟨j, m, n⟩) + (fun n ↦ v₂ ⟨j, m, n⟩)) n' = _
          rw [map_add]; rfl
        map_smul' := fun c v ↦ funext fun ⟨j, m, n'⟩ ↦ by
          change β.app j l (c • fun n ↦ v ⟨j, m, n⟩) n' = _
          rw [map_smul]; rfl }
  whiskerRight α N :=
    GradedTwoHom.mk fun i l ↦
      { toFun := fun v ⟨j, m', n⟩ ↦ α.app i j (fun m ↦ v ⟨j, m, n⟩) m'
        map_add' := fun v₁ v₂ ↦ funext fun ⟨j, m', n⟩ ↦ by
          change α.app i j ((fun m ↦ v₁ ⟨j, m, n⟩) + (fun m ↦ v₂ ⟨j, m, n⟩)) m' = _
          rw [map_add]; rfl
        map_smul' := fun c v ↦ funext fun ⟨j, m', n⟩ ↦ by
          change α.app i j (c • fun m ↦ v ⟨j, m, n⟩) m' = _
          rw [map_smul]; rfl }
  associator _ _ _ :=
    { hom := GradedTwoHom.mk fun _ _ ↦ reindexLin k assocEquiv
      inv := GradedTwoHom.mk fun _ _ ↦ reindexLin k assocEquiv.symm
      hom_inv_id := gradedHom_hom_ext fun _ _ ↦ reindexLin_symm_comp k assocEquiv
      inv_hom_id := gradedHom_hom_ext fun _ _ ↦ reindexLin_comp_symm k assocEquiv }
  leftUnitor M :=
    { hom := GradedTwoHom.mk fun i l ↦ reindexLin k (leftUnitEquiv i fun j ↦ (M.entry j l).Idx)
      inv := GradedTwoHom.mk fun i l ↦
        reindexLin k (leftUnitEquiv i fun j ↦ (M.entry j l).Idx).symm
      hom_inv_id := gradedHom_hom_ext fun i l ↦
        reindexLin_symm_comp k (leftUnitEquiv i fun j ↦ (M.entry j l).Idx)
      inv_hom_id := gradedHom_hom_ext fun i l ↦
        reindexLin_comp_symm k (leftUnitEquiv i fun j ↦ (M.entry j l).Idx) }
  rightUnitor M :=
    { hom := GradedTwoHom.mk fun i l ↦ reindexLin k (rightUnitEquiv l fun j ↦ (M.entry i j).Idx)
      inv := GradedTwoHom.mk fun i l ↦
        reindexLin k (rightUnitEquiv l fun j ↦ (M.entry i j).Idx).symm
      hom_inv_id := gradedHom_hom_ext fun i l ↦
        reindexLin_symm_comp k (rightUnitEquiv l fun j ↦ (M.entry i j).Idx)
      inv_hom_id := gradedHom_hom_ext fun i l ↦
        reindexLin_comp_symm k (rightUnitEquiv l fun j ↦ (M.entry i j).Idx) }
  whiskerLeft_id := by
    intros; refine gradedHom_hom_ext fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun x ↦ ?_
    rcases x with ⟨_, _, _⟩; rfl
  whiskerLeft_comp := by
    intros; refine gradedHom_hom_ext fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun x ↦ ?_
    rcases x with ⟨_, _, _⟩; rfl
  id_whiskerLeft := by
    intros; refine gradedHom_hom_ext fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun x ↦ ?_
    rcases x with ⟨_, ⟨rfl⟩, _⟩; rfl
  comp_whiskerLeft := by
    intros; refine gradedHom_hom_ext fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun x ↦ ?_
    rcases x with ⟨_, ⟨_, _, _⟩, _⟩; rfl
  id_whiskerRight := by
    intros; refine gradedHom_hom_ext fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun x ↦ ?_
    rcases x with ⟨_, _, _⟩; rfl
  comp_whiskerRight := by
    intros; refine gradedHom_hom_ext fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun x ↦ ?_
    rcases x with ⟨_, _, _⟩; rfl
  whiskerRight_id := by
    intros; refine gradedHom_hom_ext fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun x ↦ ?_
    rcases x with ⟨_, _, ⟨rfl⟩⟩; rfl
  whiskerRight_comp := by
    intros; refine gradedHom_hom_ext fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun x ↦ ?_
    rcases x with ⟨_, _, _, _, _⟩; rfl
  whisker_assoc := by
    intros; refine gradedHom_hom_ext fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun x ↦ ?_
    rcases x with ⟨_, ⟨_, _, _⟩, _⟩; rfl
  whisker_exchange := by
    intro _ _ _ _ _ _ _ α β
    refine gradedHom_hom_ext fun i l ↦ LinearMap.ext fun v ↦ funext fun x ↦ ?_
    rcases x with ⟨j, m', n'⟩
    exact (linearMap_comm_eval (α.app i j) (β.app j l) (fun m n ↦ v ⟨j, m, n⟩) m' n').symm
  pentagon := by
    intros; refine gradedHom_hom_ext fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun x ↦ ?_
    rcases x with ⟨_, _, _, _, _, _, _⟩; rfl
  triangle := by
    intros; refine gradedHom_hom_ext fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun x ↦ ?_
    rcases x with ⟨_, _, _⟩; rfl
/-- Transpose (`1`-morphism dual) `Mᵀ : Y ⟶ X` of `M : X ⟶ Y` in `GradedObj k I`. -/
abbrev GradedHom.transpose {k I : Type u} {X Y : GradedObj k I} (M : X ⟶ Y) : Y ⟶ X where
  entry j i := M.entry i j
  grade_zero j i hne := M.grade_zero i j hne.symm
/-- Canonical `1`-morphism adjunction `M ⊣ Mᵀ` in `GradedObj k I` over any field `k`. -/
def GradedHom.adjTranspose {k I : Type u} [Field k] {X Y : GradedObj k I} (M : X ⟶ Y) :
    Bicategory.Adjunction M (GradedHom.transpose M) where
  unit :=
    GradedTwoHom.mk fun i i' ↦
      { toFun := fun v p ↦
          if h : i = i' then
            if p.2.1 = cast (congrArg (fun a ↦ (M.entry a p.1).Idx) h.symm) p.2.2 then
              v ⟨h⟩
            else 0
          else 0
        map_add' := fun v₁ v₂ ↦ funext fun p ↦ by
          dsimp; split_ifs
          · exact Pi.add_apply v₁ v₂ _
          · exact (add_zero 0).symm
          · exact (add_zero 0).symm
        map_smul' := fun c v ↦ funext fun p ↦ by
          dsimp; split_ifs
          · exact Pi.smul_apply c v _
          · exact (mul_zero c).symm
          · exact (mul_zero c).symm }
  counit :=
    GradedTwoHom.mk fun j j' ↦
      { toFun := fun w u ↦
          ∑ i : X.basis.Idx, ∑ m : (M.entry i j).Idx,
            w ⟨i, m, cast (congrArg (fun b ↦ (M.entry i b).Idx) u.down) m⟩
        map_add' := fun w₁ w₂ ↦ funext fun u ↦ by
          change (∑ i, ∑ m, (w₁ _ + w₂ _)) = _
          simp_rw [Finset.sum_add_distrib]; rfl
        map_smul' := fun c w ↦ funext fun u ↦ by
          change (∑ i, ∑ m, c * w _) = c * ∑ i, ∑ m, w _
          simp_rw [← Finset.mul_sum] }
  left_triangle := by
    have hcoh : ∀ (u0 : 𝟙 X ⟶ M ≫ GradedHom.transpose M)
        (c0 : GradedHom.transpose M ≫ M ⟶ 𝟙 Y),
        leftZigzag u0 c0 =
          (u0 ▷ M) ≫ (α_ M (GradedHom.transpose M) M).hom ≫ (M ◁ c0) := by
      intros; bicategory
    rw [hcoh]
    refine gradedHom_hom_ext fun i l ↦ LinearMap.ext fun v ↦ funext fun x ↦ ?_
    rcases x with ⟨j, m₀, ⟨hjl⟩⟩; subst hjl
    dsimp [CategoryStruct.comp, Bicategory.whiskerRight, Bicategory.whiskerLeft,
      Bicategory.associator, Bicategory.leftUnitor, Bicategory.rightUnitor,
      reindexLin, assocEquiv, leftUnitEquiv, rightUnitEquiv, GradedHom.transpose]
    have hs1 (i' : X.basis.Idx) :
        (∑ m₁ : (M.entry i' j).Idx,
          if h : i = i' then
            if m₀ = cast (congrArg (fun a ↦ (M.entry a j).Idx) h.symm) m₁ then
              v ⟨i', ⟨h⟩, m₁⟩
            else 0
          else 0) =
        if i = i' then v ⟨i, ⟨rfl⟩, m₀⟩ else 0 := by
      by_cases h : i = i'
      · subst h; simp
      · simp [h]
    simp_rw [hs1]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  right_triangle := by
    have hcoh : ∀ (u0 : 𝟙 X ⟶ M ≫ GradedHom.transpose M)
        (c0 : GradedHom.transpose M ≫ M ⟶ 𝟙 Y),
        rightZigzag u0 c0 =
          (GradedHom.transpose M ◁ u0) ≫
            (α_ (GradedHom.transpose M) M (GradedHom.transpose M)).inv ≫
            (c0 ▷ GradedHom.transpose M) := by
      intros; bicategory
    rw [hcoh]
    refine gradedHom_hom_ext fun j i ↦ LinearMap.ext fun v ↦ funext fun x ↦ ?_
    rcases x with ⟨j', ⟨hjj'⟩, m₀⟩; subst hjj'
    dsimp [CategoryStruct.comp, Bicategory.whiskerRight, Bicategory.whiskerLeft,
      Bicategory.associator, Bicategory.leftUnitor, Bicategory.rightUnitor,
      reindexLin, assocEquiv, leftUnitEquiv, rightUnitEquiv, GradedHom.transpose]
    have hstep (x : X.basis.Idx) :
        (∑ m : (M.entry x j).Idx,
          if h : x = i then
            if m = cast (congrArg (fun a ↦ (M.entry a j).Idx) h.symm) m₀ then
              v ⟨x, m, ⟨h⟩⟩
            else 0
          else 0) = if x = i then v ⟨i, m₀, ⟨rfl⟩⟩ else 0 := by
      by_cases hx : x = i
      · subst hx; simp
      · simp [hx]
    simp_rw [hstep]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
/-- Simple `I`-graded `2`-vector space `V_i` concentrated in a single basis element of grade `i`. -/
abbrev simpleGradedObj (k : Type u) {I : Type u} (i : I) : GradedObj k I :=
  ⟨.unit, fun _ ↦ i⟩
/-- Canonical `SemisimpleTwoCategory k` structure on `GradedObj k I` for any finite `I`. -/
abbrev gradedSemisimpleTwoCat (k : Type u) [Field k] (I : Type u) [Fintype I] :
    SemisimpleTwoCategory k where
  Obj := GradedObj k I
  instBicategory := instBicategoryGradedObj k I
  instPreadditive := instPreadditiveGradedHom
  instLinear := instLinearGradedHom
  whiskerLeft_add := by
    intros; exact gradedHom_hom_ext fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ rfl
  whiskerRight_add := by
    intros; exact gradedHom_hom_ext fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ rfl
  whiskerLeft_smul := by
    intros; exact gradedHom_hom_ext fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ rfl
  whiskerRight_smul := by
    intros; exact gradedHom_hom_ext fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ rfl
  zeroObj := ⟨.empty, PEmpty.elim⟩
  id_zeroObj := gradedHom_hom_ext fun i _ ↦ False.elim (PEmpty.elim i)
  biprodObj X Y := ⟨.sum X.basis Y.basis, Sum.elim X.grade Y.grade⟩
  hasRightAdjoint M := ⟨GradedHom.transpose M, GradedHom.adjTranspose M⟩
  hasLeftAdjoint M := ⟨GradedHom.transpose M, GradedHom.adjTranspose (GradedHom.transpose M)⟩
  split_epi_of_simple_id {Y u} hIdNe hScalar φ hφ := by
    have hNonempty : Nonempty Y.basis.Idx := by
      by_contra hempty; rw [not_nonempty_iff] at hempty
      exact hIdNe (gradedHom_hom_ext fun b _ ↦ False.elim (hempty.false b))
    obtain ⟨b₀⟩ := hNonempty
    have hSub : ∀ b : Y.basis.Idx, b = b₀ := fun b ↦ by
      by_contra hne
      have hne' : b ≠ b₀ := hne
      let δb : (𝟙 Y : Y ⟶ Y) ⟶ 𝟙 Y :=
        GradedTwoHom.mk fun i j ↦ if i = b ∧ j = b then LinearMap.id else 0
      obtain ⟨c, hc⟩ := hScalar δb
      have h1 : c = 1 := by
        have := congrFun (LinearMap.congr_fun (congrArg (fun α ↦ α.app b b) hc) (fun _ ↦ 1))
          (⟨rfl⟩ : PLift (b = b))
        change (if b = b ∧ b = b then (LinearMap.id : (PLift (b = b) → k) →ₗ[k] _) else 0)
          (fun _ ↦ 1) ⟨rfl⟩ = c * 1 at this
        simpa using this.symm
      have h0 : c = 0 := by
        have := congrFun (LinearMap.congr_fun (congrArg (fun α ↦ α.app b₀ b₀) hc) (fun _ ↦ 1))
          (⟨rfl⟩ : PLift (b₀ = b₀))
        change (if b₀ = b ∧ b₀ = b then (LinearMap.id : (PLift (b₀ = b₀) → k) →ₗ[k] _) else 0)
          (fun _ ↦ 1) ⟨rfl⟩ = c * 1 at this
        simpa [hne'.symm] using this.symm
      exact one_ne_zero (h1.symm.trans h0)
    have hφ0 : φ.app b₀ b₀ ≠ 0 := fun h0 ↦ hφ <| gradedHom_hom_ext fun i j ↦ by
      obtain rfl := (hSub i).symm; obtain rfl := (hSub j).symm; exact h0
    obtain ⟨v₀, hv₀⟩ : ∃ v : (u.entry b₀ b₀).Idx → k,
        φ.app b₀ b₀ v (⟨rfl⟩ : PLift (b₀ = b₀)) ≠ 0 := by
      by_contra hall; apply hφ0
      refine LinearMap.ext fun v ↦ funext fun x ↦ ?_
      rcases x with ⟨_⟩
      exact by_contra fun hv ↦ hall ⟨v, hv⟩
    let s := φ.app b₀ b₀ v₀ (⟨rfl⟩ : PLift (b₀ = b₀))
    refine ⟨GradedTwoHom.mk fun i j ↦
      { toFun := fun f m ↦
          if h : i = b₀ ∧ j = b₀ then
            (f ⟨h.1.trans h.2.symm⟩ * s⁻¹) • v₀ (cast (by rw [h.1, h.2]) m)
          else 0
        map_add' := fun f₁ f₂ ↦ funext fun m ↦ by
          dsimp; split_ifs <;> simp [add_mul]
        map_smul' := fun c f ↦ funext fun m ↦ by
          dsimp; split_ifs <;> simp [mul_assoc] }, ?_⟩
    refine gradedHom_hom_ext fun i j ↦ LinearMap.ext fun f ↦ funext fun x ↦ ?_
    obtain rfl := (hSub i).symm; obtain rfl := (hSub j).symm; rcases x with ⟨_⟩
    dsimp [CategoryStruct.comp, CategoryStruct.id]
    have harg : (fun m ↦ if h : b₀ = b₀ ∧ b₀ = b₀ then
        f ⟨h.1.trans h.2.symm⟩ * s⁻¹ * v₀ m else 0) =
        (f ⟨rfl⟩ * s⁻¹) • v₀ := by
      funext m; simp [smul_eq_mul]
    rw [harg, map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv₀, mul_one]
  SimpleIdx := I
  simpleRep := simpleGradedObj k
  simpleRep_ne_zero _ h0 := by
    have := congrFun (LinearMap.congr_fun (congrArg (fun α ↦ α.app () ()) h0) (fun _ ↦ 1))
      (⟨rfl⟩ : PLift (() = ()))
    exact one_ne_zero this
  simpleRep_scalar i α :=
    ⟨α.app () () (fun _ ↦ 1) (⟨rfl⟩ : PLift (() = ())),
      gradedHom_hom_ext fun x₁ x₂ ↦ LinearMap.ext fun f ↦ funext fun u ↦ by
        cases x₁; cases x₂; rcases u with ⟨_⟩
        have hf : f = f (⟨rfl⟩ : PLift (() = ())) • (fun _ : PLift (() = ()) ↦ (1 : k)) :=
          funext fun ⟨_⟩ ↦ (mul_one _).symm
        have lhs_eq : α.app () () f ⟨rfl⟩ =
            f ⟨rfl⟩ * α.app () () (fun _ ↦ 1) ⟨rfl⟩ := by
          conv_lhs => rw [hf]
          rw [map_smul]; rfl
        rw [lhs_eq, mul_comm]; rfl⟩
  decomposeSimple X :=
    let e := X.basis.equivFin
    let r := X.basis.card
    let b (m : Fin r) : X.basis.Idx := e.symm m
    let π (m : Fin r) : X ⟶ simpleGradedObj k (X.grade (b m)) :=
      { entry := fun x _ ↦ .eqObj X.basis x (b m)
        grade_zero := fun _ _ hne ↦ ⟨fun ⟨h⟩ ↦ hne (congrArg X.grade h)⟩ }
    let ι (m : Fin r) : simpleGradedObj k (X.grade (b m)) ⟶ X := GradedHom.transpose (π m)
    let q (m : Fin r) : (𝟙 X : X ⟶ X) ⟶ π m ≫ ι m :=
      GradedTwoHom.mk fun _ _ ↦
        { toFun := fun f u ↦ f ⟨u.2.1.down.trans u.2.2.down.symm⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    let p (m : Fin r) : π m ≫ ι m ⟶ 𝟙 X :=
      GradedTwoHom.mk fun x₁ _ ↦
        { toFun := fun w u ↦ if hb : x₁ = b m then w ⟨(), ⟨hb⟩, ⟨u.down.symm.trans hb⟩⟩ else 0
          map_add' := fun _ _ ↦ funext fun _ ↦ by dsimp; split_ifs <;> simp
          map_smul' := fun _ _ ↦ funext fun _ ↦ by dsimp; split_ifs <;> simp }
    ⟨r, fun m ↦ X.grade (b m), π, ι, q, p, PLift.up <| by
      refine gradedHom_hom_ext fun x₁ x₂ ↦ LinearMap.ext fun f ↦ funext fun ⟨hx⟩ ↦ ?_
      subst hx
      have hsum_eval : (∑ m : Fin r, q m ≫ p m).app x₁ x₁ f ⟨rfl⟩ =
          ∑ m : Fin r, (q m ≫ p m).app x₁ x₁ f ⟨rfl⟩ := by
        induction (Finset.univ : Finset (Fin r)) using Finset.cons_induction with
        | empty => rfl
        | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl
      rw [hsum_eval]
      have hterm (m : Fin r) :
          (q m ≫ p m).app x₁ x₁ f (⟨rfl⟩ : PLift (x₁ = x₁)) =
            if e x₁ = m then f (⟨rfl⟩ : PLift (x₁ = x₁)) else 0 := by
        dsimp [CategoryStruct.comp, p, q]
        split_ifs with hb hm hm
        · rfl
        · exact absurd (by dsimp [b] at hb; rw [hb, e.apply_symm_apply]) hm
        · exact absurd (by dsimp [b]; rw [← hm, e.symm_apply_apply]) hb
        · rfl
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; rfl⟩
/-- Inductive `n`-element `BasisTree` sum of units. -/
def finBasisTree : ℕ → BasisTree
  | 0 => .empty
  | n + 1 => .sum .unit (finBasisTree n)
private lemma card_finBasisTree (n : ℕ) : Fintype.card (finBasisTree n).Idx = n := by
  induction n with
  | zero => exact @Fintype.card_eq_zero PEmpty _ inferInstance
  | succ m ih =>
    change Fintype.card (PUnit ⊕ (finBasisTree m).Idx) = m + 1
    rw [Fintype.card_sum, Fintype.card_punit, ih, Nat.add_comm]
/-- Indicator of the first basis summand in `finBasisTree (n + 1)`. -/
def isFinBasisZero (n : ℕ) : (finBasisTree (n + 1)).Idx → Bool
  | Sum.inl _ => true
  | Sum.inr _ => false
/-- Matrix-unit Morita `2`-condensation `M_{n+1}(k) ⇀⇁ k` on `simpleGradedObj k i` in arbitrary
characteristic, splitting the `(n + 1)^2`-dimensional matrix condensation monad via `E_{00}`. -/
def matrixMoritaCondensation (k : Type u) [Field k] {I : Type u} (i : I) (n : ℕ) :
    TwoCondensation (simpleGradedObj k i) (simpleGradedObj k i) :=
  let V : simpleGradedObj k i ⟶ simpleGradedObj k i :=
    { entry := fun _ _ ↦ finBasisTree (n + 1)
      grade_zero := fun _ _ hne ↦ absurd rfl hne }
  let e0 : (finBasisTree (n + 1)).Idx := Sum.inl ()
  { f := V
    g := GradedHom.transpose V
    phi := GradedTwoHom.mk fun _ _ ↦
      { toFun := fun w _ ↦ w ⟨(), e0, e0⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    gamma := GradedTwoHom.mk fun _ _ ↦
      { toFun := fun f p ↦
          if isFinBasisZero n p.2.1 && isFinBasisZero n p.2.2 then f ⟨rfl⟩ else 0
        map_add' := fun _ _ ↦ funext fun _ ↦ by dsimp; split_ifs <;> simp
        map_smul' := fun _ _ ↦ funext fun _ ↦ by dsimp; split_ifs <;> simp }
    section_id := gradedHom_hom_ext fun x₁ x₂ ↦ LinearMap.ext fun _ ↦ funext fun u ↦ by
      cases x₁; cases x₂; cases u; rfl }
/-- **Condensation Completion & Matrix Morita Semisimplicity**: `gradedSemisimpleTwoCat k I` has
simple generators `V_i` (`k ≃ₐ[k] End(𝟙 V_i)`) and rank-`(n+1)^2` matrix condensations. -/
theorem condensationCompletion_isSemisimple (k : Type u) [Field k] (I : Type u) [Fintype I] :
    (∀ i : I, IsSimpleObj (gradedSemisimpleTwoCat k I) (simpleGradedObj k i)) ∧
    (∀ i : I, Nonempty (k ≃ₐ[k] End (𝟙 (simpleGradedObj k i)))) ∧
    (∀ (i : I) (n : ℕ),
      Fintype.card (((matrixMoritaCondensation k i n).toCondensationMonad.e.entry () ()).Idx) =
        (n + 1) ^ 2) := by
  have hS := (simple_connectedComponents_equivalence (gradedSemisimpleTwoCat k I)).1
  refine ⟨hS, fun i ↦ ⟨(hS i).scalarAlgEquiv⟩, fun i n ↦ ?_⟩
  change Fintype.card (Σ _ : PUnit, (finBasisTree (n + 1)).Idx × (finBasisTree (n + 1)).Idx) =
    (n + 1) ^ 2
  simp [Fintype.card_sigma, Fintype.card_prod, card_finBasisTree, sq]
/-! ### 4. Group `4`-Cocycles, Twisted `2Vect_G^π`, and Braided Module Fusion `2`-Categories -/
/-- A normalized group `4`-cocycle `π ∈ Z^4(G; A)` with values in a commutative group `A`
(written multiplicatively), satisfying the `6`-term Stasheff `K_5` pentagonator cocycle equation
and strict normalization `π = 1` whenever any of its four arguments equals `1`. -/
@[ext]
structure GroupFourCocycle (G : Type*) [Group G] (A : Type*) [CommGroup A] where
  /-- Underlying `4`-cochain `G → G → G → G → A`. -/
  val : G → G → G → G → A
  /-- Stasheff `K_5` `4`-cocycle equation `d₄ π(g₁, g₂, g₃, g₄, g₅) = 1`. -/
  cocycle : ∀ g₁ g₂ g₃ g₄ g₅ : G,
    val g₂ g₃ g₄ g₅ * val g₁ (g₂ * g₃) g₄ g₅ * val g₁ g₂ g₃ (g₄ * g₅) =
      val (g₁ * g₂) g₃ g₄ g₅ * val g₁ g₂ (g₃ * g₄) g₅ * val g₁ g₂ g₃ g₄
  /-- Normalization in slot 1. -/
  norm₁ : ∀ g₂ g₃ g₄ : G, val 1 g₂ g₃ g₄ = 1
  /-- Normalization in slot 2. -/
  norm₂ : ∀ g₁ g₃ g₄ : G, val g₁ 1 g₃ g₄ = 1
  /-- Normalization in slot 3. -/
  norm₃ : ∀ g₁ g₂ g₄ : G, val g₁ g₂ 1 g₄ = 1
  /-- Normalization in slot 4. -/
  norm₄ : ∀ g₁ g₂ g₃ : G, val g₁ g₂ g₃ 1 = 1
instance instCommGroupGroupFourCocycle (G : Type*) [Group G] (A : Type*) [CommGroup A] :
    CommGroup (GroupFourCocycle G A) where
  mul π₁ π₂ :=
    { val := fun a b c d ↦ π₁.val a b c d * π₂.val a b c d
      cocycle := fun g₁ g₂ g₃ g₄ g₅ ↦ by
        have h₁ := π₁.cocycle g₁ g₂ g₃ g₄ g₅
        have h₂ := π₂.cocycle g₁ g₂ g₃ g₄ g₅
        apply Additive.ofMul.injective
        have ha₁ := congrArg Additive.ofMul h₁
        have ha₂ := congrArg Additive.ofMul h₂
        simp only [ofMul_mul] at ha₁ ha₂ ⊢
        calc
          _ = (Additive.ofMul (π₁.val g₂ g₃ g₄ g₅) +
                Additive.ofMul (π₁.val g₁ (g₂ * g₃) g₄ g₅) +
                Additive.ofMul (π₁.val g₁ g₂ g₃ (g₄ * g₅))) +
              (Additive.ofMul (π₂.val g₂ g₃ g₄ g₅) +
                Additive.ofMul (π₂.val g₁ (g₂ * g₃) g₄ g₅) +
                Additive.ofMul (π₂.val g₁ g₂ g₃ (g₄ * g₅))) := by abel
          _ = _ := by rw [ha₁, ha₂]; abel
      norm₁ := fun b c d ↦ by rw [π₁.norm₁, π₂.norm₁, mul_one]
      norm₂ := fun a c d ↦ by rw [π₁.norm₂, π₂.norm₂, mul_one]
      norm₃ := fun a b d ↦ by rw [π₁.norm₃, π₂.norm₃, mul_one]
      norm₄ := fun a b c ↦ by rw [π₁.norm₄, π₂.norm₄, mul_one] }
  one := ⟨fun _ _ _ _ ↦ 1, fun _ _ _ _ _ ↦ by simp, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  inv π :=
    { val := fun a b c d ↦ (π.val a b c d)⁻¹
      cocycle := fun g₁ g₂ g₃ g₄ g₅ ↦ by
        have ha := congrArg Additive.ofMul (π.cocycle g₁ g₂ g₃ g₄ g₅)
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv] at ha ⊢
        calc
          _ = -((Additive.ofMul (π.val g₂ g₃ g₄ g₅) +
                Additive.ofMul (π.val g₁ (g₂ * g₃) g₄ g₅) +
                Additive.ofMul (π.val g₁ g₂ g₃ (g₄ * g₅)))) := by abel
          _ = _ := by rw [ha]; abel
      norm₁ := fun b c d ↦ by rw [π.norm₁, inv_one]
      norm₂ := fun a c d ↦ by rw [π.norm₂, inv_one]
      norm₃ := fun a b d ↦ by rw [π.norm₃, inv_one]
      norm₄ := fun a b c ↦ by rw [π.norm₄, inv_one] }
  mul_assoc _ _ _ := by ext; exact mul_assoc _ _ _
  one_mul _ := by ext; exact one_mul _
  mul_one _ := by ext; exact mul_one _
  inv_mul_cancel _ := by ext; exact inv_mul_cancel _
  mul_comm _ _ := by ext; exact mul_comm _ _
/-- A normalized group `3`-cochain `η ∈ C^3(G; A)` whose differential `d₃ η` is a coboundary
`GroupFourCocycle G A`. -/
structure NormalizedThreeCochain (G : Type*) [Group G] (A : Type*) [CommGroup A] where
  /-- Underlying `3`-cochain `G → G → G → A`. -/
  val : G → G → G → A
  /-- Normalization in slot 1. -/
  norm₁ : ∀ b c : G, val 1 b c = 1
  /-- Normalization in slot 2. -/
  norm₂ : ∀ a c : G, val a 1 c = 1
  /-- Normalization in slot 3. -/
  norm₃ : ∀ a b : G, val a b 1 = 1
/-- Differential `d₃ η ∈ Z^4(G; A)` of a normalized `3`-cochain `η`, satisfying `d₄ (d₃ η) = 1`. -/
def NormalizedThreeCochain.coboundary {G : Type*} [Group G] {A : Type*} [CommGroup A]
    (η : NormalizedThreeCochain G A) : GroupFourCocycle G A where
  val g₁ g₂ g₃ g₄ :=
    η.val g₂ g₃ g₄ * (η.val (g₁ * g₂) g₃ g₄)⁻¹ * η.val g₁ (g₂ * g₃) g₄ *
      (η.val g₁ g₂ (g₃ * g₄))⁻¹ * η.val g₁ g₂ g₃
  cocycle g₁ g₂ g₃ g₄ g₅ := by
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ← mul_assoc]
    abel
  norm₁ _ _ _ := by simp [one_mul, η.norm₁]
  norm₂ _ _ _ := by simp [mul_one, one_mul, η.norm₁, η.norm₂]
  norm₃ _ _ _ := by simp [mul_one, one_mul, η.norm₂, η.norm₃]
  norm₄ _ _ _ := by simp [mul_one, η.norm₃]
/-- Boolean indicator `(a, b, c, d) = (1, 1, 1, 1)` on `(ZMod 2)^4`. -/
def zmodTwoAllOne (a b c d : ZMod 2) : Bool :=
  decide (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1)
/-- Explicit nontrivial generator `ω₄(a, b, c, d) = (-1)^{abcd}` of `H^4(ℤ/2ℤ; ℚˣ)`. -/
def zmodTwoNontrivialFourCocycle : GroupFourCocycle (Multiplicative (ZMod 2)) ℚˣ where
  val a b c d :=
    if zmodTwoAllOne (Multiplicative.toAdd a) (Multiplicative.toAdd b)
        (Multiplicative.toAdd c) (Multiplicative.toAdd d) then
      (-1 : ℚˣ)
    else 1
  cocycle g₁ g₂ g₃ g₄ g₅ := by
    obtain ⟨a₁, rfl⟩ := Multiplicative.ofAdd.surjective g₁
    obtain ⟨a₂, rfl⟩ := Multiplicative.ofAdd.surjective g₂
    obtain ⟨a₃, rfl⟩ := Multiplicative.ofAdd.surjective g₃
    obtain ⟨a₄, rfl⟩ := Multiplicative.ofAdd.surjective g₄
    obtain ⟨a₅, rfl⟩ := Multiplicative.ofAdd.surjective g₅
    have hval (a b c d : ZMod 2) :
        ((if zmodTwoAllOne a b c d then (-1 : ℚˣ) else 1 : ℚˣ) : ℚ) =
          ((if zmodTwoAllOne a b c d then (-1 : ℤ) else 1 : ℤ) : ℚ) := by
      split_ifs <;> rfl
    apply Units.ext
    simp only [← ofAdd_add, toAdd_ofAdd, Units.val_mul, hval, ← Int.cast_mul]
    exact congrArg (Int.cast : ℤ → ℚ) (by
      fin_cases a₁ <;> fin_cases a₂ <;> fin_cases a₃ <;> fin_cases a₄ <;> fin_cases a₅ <;>
        decide)
  norm₁ _ _ _ := by simp [zmodTwoAllOne]
  norm₂ _ _ _ := by simp [zmodTwoAllOne]
  norm₃ _ _ _ := by simp [zmodTwoAllOne]
  norm₄ _ _ _ := by simp [zmodTwoAllOne]
/-- Douglas–Reutter *fusion `2`-category* over `k` (Def. 2.1.1): finite semisimple `2`-category
with monoidal product, simple unit, associators/unitors/pentagonator, and two-sided duals. -/
structure FusionTwoCategory (k : Type u) [Field k] extends SemisimpleTwoCategory k where
  /-- Monoidal product `X □ Y` on objects. -/
  tensorObj : Obj → Obj → Obj
  /-- Monoidal unit `I` on objects. -/
  tensorUnit : Obj
  /-- Simplicity of the monoidal unit `I`. -/
  unit_isSimple : (𝟙 (𝟙 tensorUnit : tensorUnit ⟶ tensorUnit) :
      (𝟙 tensorUnit : tensorUnit ⟶ tensorUnit) ⟶ 𝟙 tensorUnit) ≠ 0 ∧
    ∀ α : (𝟙 tensorUnit : tensorUnit ⟶ tensorUnit) ⟶ 𝟙 tensorUnit,
      ∃ c : k, α = c • 𝟙 (𝟙 tensorUnit)
  /-- Left tensoring of an object `X` with a `1`-morphism `f : Y ⟶ Z`. -/
  whiskerTensorLeft : ∀ (X : Obj) {Y Z : Obj}, (Y ⟶ Z) → (tensorObj X Y ⟶ tensorObj X Z)
  /-- Right tensoring of a `1`-morphism `f : X ⟶ Y` with an object `Z`. -/
  whiskerTensorRight : ∀ {X Y : Obj}, (X ⟶ Y) → (Z : Obj) → (tensorObj X Z ⟶ tensorObj Y Z)
  /-- Associator `1`-morphism `(X □ Y) □ Z ⟶ X □ (Y □ Z)`. -/
  assocHom : ∀ X Y Z : Obj, tensorObj (tensorObj X Y) Z ⟶ tensorObj X (tensorObj Y Z)
  /-- Inverse associator `1`-morphism `X □ (Y □ Z) ⟶ (X □ Y) □ Z`. -/
  assocInv : ∀ X Y Z : Obj, tensorObj X (tensorObj Y Z) ⟶ tensorObj (tensorObj X Y) Z
  /-- Associator `hom ≫ inv ≅ 𝟙 _`. -/
  assocHomInv : ∀ X Y Z : Obj,
    assocHom X Y Z ≫ assocInv X Y Z ≅ 𝟙 (tensorObj (tensorObj X Y) Z)
  /-- Associator `inv ≫ hom ≅ 𝟙 _`. -/
  assocInvHom : ∀ X Y Z : Obj,
    assocInv X Y Z ≫ assocHom X Y Z ≅ 𝟙 (tensorObj X (tensorObj Y Z))
  /-- Pentagonator `2`-isomorphism on `(W □ X), Y, Z` vs `W, X, Y, Z`. -/
  pentagonator : ∀ W X Y Z : Obj,
    assocHom (tensorObj W X) Y Z ≫ assocHom W X (tensorObj Y Z) ≅
      whiskerTensorRight (assocHom W X Y) Z ≫
        (assocHom W (tensorObj X Y) Z ≫ whiskerTensorLeft W (assocHom X Y Z))
  /-- Left unitor `I □ X ⟶ X`. -/
  leftUnitorHom : ∀ X : Obj, tensorObj tensorUnit X ⟶ X
  /-- Inverse left unitor `X ⟶ I □ X`. -/
  leftUnitorInv : ∀ X : Obj, X ⟶ tensorObj tensorUnit X
  /-- Left unitor `inv ≫ hom ≅ 𝟙 X`. -/
  leftUnitorInvHom : ∀ X : Obj, leftUnitorInv X ≫ leftUnitorHom X ≅ 𝟙 X
  /-- Right unitor `X □ I ⟶ X`. -/
  rightUnitorHom : ∀ X : Obj, tensorObj X tensorUnit ⟶ X
  /-- Inverse right unitor `X ⟶ X □ I`. -/
  rightUnitorInv : ∀ X : Obj, X ⟶ tensorObj X tensorUnit
  /-- Right unitor `inv ≫ hom ≅ 𝟙 X`. -/
  rightUnitorInvHom : ∀ X : Obj, rightUnitorInv X ≫ rightUnitorHom X ≅ 𝟙 X
  /-- Right dual `X^∨` of every object `X`. -/
  rightDual : Obj → Obj
  /-- Left dual `^∨ X` of every object `X`. -/
  leftDual : Obj → Obj
  /-- Right coevaluation `I ⟶ X □ X^∨`. -/
  coevRight : ∀ X : Obj, tensorUnit ⟶ tensorObj X (rightDual X)
  /-- Right evaluation `X^∨ □ X ⟶ I`. -/
  evRight : ∀ X : Obj, tensorObj (rightDual X) X ⟶ tensorUnit
  /-- Left coevaluation `I ⟶ ^∨ X □ X`. -/
  coevLeft : ∀ X : Obj, tensorUnit ⟶ tensorObj (leftDual X) X
  /-- Left evaluation `X □ ^∨ X ⟶ I`. -/
  evLeft : ∀ X : Obj, tensorObj X (leftDual X) ⟶ tensorUnit
  /-- Non-vanishing of `coevRight` on every simple generator `simpleRep i`. -/
  coevRight_ne_zero : ∀ i : SimpleIdx, (𝟙 (coevRight (simpleRep i))) ≠ 0
  /-- Non-vanishing of `evRight` on every simple generator `simpleRep i`. -/
  evRight_ne_zero : ∀ i : SimpleIdx, (𝟙 (evRight (simpleRep i))) ≠ 0
  /-- Non-vanishing of `coevLeft` on every simple generator `simpleRep i`. -/
  coevLeft_ne_zero : ∀ i : SimpleIdx, (𝟙 (coevLeft (simpleRep i))) ≠ 0
  /-- Non-vanishing of `evLeft` on every simple generator `simpleRep i`. -/
  evLeft_ne_zero : ∀ i : SimpleIdx, (𝟙 (evLeft (simpleRep i))) ≠ 0
/-- Permutation `1`-morphism in `GradedObj k G`. -/
def gradedReindexHom {k G : Type u} {X Y : GradedObj k G}
    (e : X.basis.Idx ≃ Y.basis.Idx) (he : ∀ i, X.grade i = Y.grade (e i)) : X ⟶ Y where
  entry i j := .eqObj Y.basis (e i) j
  grade_zero i _ hne := ⟨fun ⟨h⟩ ↦ hne ((he i).trans (congrArg Y.grade h))⟩
/-- Inverse-composition `2`-isomorphism for `gradedReindexHom`. -/
def gradedReindexCompIdIso {k G : Type u} [Field k] {X Y : GradedObj k G}
    (e : X.basis.Idx ≃ Y.basis.Idx) (h₁ : ∀ i, X.grade i = Y.grade (e i))
    (h₂ : ∀ j, Y.grade j = X.grade (e.symm j)) :
    (gradedReindexHom e h₁ ≫ gradedReindexHom e.symm h₂ : X ⟶ X) ≅ 𝟙 X :=
  let eqv (i l : X.basis.Idx) :
      (Σ j : Y.basis.Idx, PLift (e i = j) × PLift (e.symm j = l)) ≃ PLift (i = l) :=
    { toFun := fun p ↦ ⟨(e.symm_apply_apply i).symm.trans
        ((congrArg e.symm p.2.1.down).trans p.2.2.down)⟩
      invFun := fun h ↦ ⟨e i, ⟨rfl⟩, ⟨(e.symm_apply_apply i).trans h.down⟩⟩
      left_inv := fun p ↦ by rcases p with ⟨_, ⟨hj⟩, ⟨_⟩⟩; subst hj; rfl
      right_inv := fun _ ↦ rfl }
  { hom := GradedTwoHom.mk fun i l ↦ reindexLin k (eqv i l)
    inv := GradedTwoHom.mk fun i l ↦ reindexLin k (eqv i l).symm
    hom_inv_id := gradedHom_hom_ext fun i l ↦ reindexLin_symm_comp k (eqv i l)
    inv_hom_id := gradedHom_hom_ext fun i l ↦ reindexLin_comp_symm k (eqv i l) }
/-- Day-convolution graded tensor product on `GradedObj k G`. -/
def gradedTensorObj {k G : Type u} [Group G] (X Y : GradedObj k G) : GradedObj k G :=
  ⟨.prod X.basis Y.basis, fun p ↦ X.grade p.1 * Y.grade p.2⟩
/-- Associativity bijection `(A × B) × C ≃ A × (B × C)`. -/
def prodAssocEquiv (A B C : Type) : (A × B) × C ≃ A × (B × C) where
  toFun | ⟨⟨a, b⟩, c⟩ => ⟨a, ⟨b, c⟩⟩
  invFun | ⟨a, ⟨b, c⟩⟩ => ⟨⟨a, b⟩, c⟩
  left_inv | ⟨⟨_, _⟩, _⟩ => rfl
  right_inv | ⟨_, ⟨_, _⟩⟩ => rfl
/-- Twisted `G`-graded `2`-vector spaces `2Vect_G^π` as a `FusionTwoCategory k`. -/
abbrev twoVectTwisted (k : Type u) [Field k]
    (G : Type u) [Group G] [Fintype G] (π : GroupFourCocycle G kˣ) : FusionTwoCategory k :=
  let wL (X : GradedObj k G) {Y Z : GradedObj k G} (M : Y ⟶ Z) :
      gradedTensorObj X Y ⟶ gradedTensorObj X Z :=
    { entry := fun p q ↦ .prod (.eqObj X.basis p.1 q.1) (M.entry p.2 q.2)
      grade_zero := fun p q hne ↦ ⟨fun ⟨⟨hx⟩, m⟩ ↦ (M.grade_zero p.2 q.2
        (fun hy ↦ hne (by dsimp [gradedTensorObj]; rw [hx, hy]))).false m⟩ }
  let wR {X Y : GradedObj k G} (M : X ⟶ Y) (Z : GradedObj k G) :
      gradedTensorObj X Z ⟶ gradedTensorObj Y Z :=
    { entry := fun p q ↦ .prod (M.entry p.1 q.1) (.eqObj Z.basis p.2 q.2)
      grade_zero := fun p q hne ↦ ⟨fun ⟨m, ⟨hz⟩⟩ ↦ (M.grade_zero p.1 q.1
        (fun hx ↦ hne (by dsimp [gradedTensorObj]; rw [hx, hz]))).false m⟩ }
  let aHom (X Y Z : GradedObj k G) :
      gradedTensorObj (gradedTensorObj X Y) Z ⟶ gradedTensorObj X (gradedTensorObj Y Z) :=
    gradedReindexHom (prodAssocEquiv _ _ _) (fun ⟨⟨_, _⟩, _⟩ ↦ mul_assoc _ _ _)
  let aInv (X Y Z : GradedObj k G) :
      gradedTensorObj X (gradedTensorObj Y Z) ⟶ gradedTensorObj (gradedTensorObj X Y) Z :=
    gradedReindexHom (prodAssocEquiv _ _ _).symm (fun ⟨_, ⟨_, _⟩⟩ ↦ (mul_assoc _ _ _).symm)
  let pentEqv (W X Y Z : GradedObj k G)
      (p : (gradedTensorObj (gradedTensorObj (gradedTensorObj W X) Y) Z).basis.Idx)
      (q : (gradedTensorObj W (gradedTensorObj X (gradedTensorObj Y Z))).basis.Idx) :
      (((aHom (gradedTensorObj W X) Y Z ≫ aHom W X (gradedTensorObj Y Z) : _ ⟶ _).entry
        p q).Idx) ≃
      (((wR (aHom W X Y) Z ≫
        (aHom W (gradedTensorObj X Y) Z ≫ wL W (aHom X Y Z)) : _ ⟶ _).entry p q).Idx) :=
    let target := PLift ((⟨p.1.1.1, p.1.1.2, p.1.2, p.2⟩ :
      (gradedTensorObj W (gradedTensorObj X (gradedTensorObj Y Z))).basis.Idx) = q)
    have eL : (((aHom (gradedTensorObj W X) Y Z ≫
        aHom W X (gradedTensorObj Y Z) : _ ⟶ _).entry p q).Idx) ≃ target :=
      { toFun := fun x ↦
          ⟨(congrArg (prodAssocEquiv W.basis.Idx X.basis.Idx (Y.basis.Idx × Z.basis.Idx))
            x.2.1.down).trans x.2.2.down⟩
        invFun := fun h ↦ ⟨⟨p.1.1, p.1.2, p.2⟩, ⟨rfl⟩, ⟨h.down⟩⟩
        left_inv := fun x ↦ by rcases x with ⟨_, ⟨h₁⟩, ⟨_⟩⟩; subst h₁; rfl
        right_inv := fun _ ↦ rfl }
    have eR : (((wR (aHom W X Y) Z ≫
        (aHom W (gradedTensorObj X Y) Z ≫ wL W (aHom X Y Z)) : _ ⟶ _).entry p q).Idx) ≃ target :=
      { toFun := fun ⟨r₁, ⟨⟨h₁⟩, ⟨h₂⟩⟩, ⟨r₂, ⟨h₃⟩, ⟨h₄⟩, ⟨h₅⟩⟩⟩ ↦ by
          cases r₁; dsimp [prodAssocEquiv] at h₁ h₂; subst h₁ h₂
          cases r₂; dsimp [prodAssocEquiv] at h₃; injection h₃ with hw hxyz; subst hw hxyz
          cases q; dsimp [prodAssocEquiv] at h₄ h₅; subst h₄ h₅; exact ⟨rfl⟩
        invFun := fun ⟨hq⟩ ↦ by
          subst hq
          exact ⟨⟨⟨p.1.1.1, p.1.1.2, p.1.2⟩, p.2⟩, ⟨⟨rfl⟩, ⟨rfl⟩⟩,
            ⟨⟨p.1.1.1, ⟨p.1.1.2, p.1.2⟩, p.2⟩, ⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩⟩⟩
        left_inv := fun ⟨r₁, ⟨⟨h₁⟩, ⟨h₂⟩⟩, ⟨r₂, ⟨h₃⟩, ⟨h₄⟩, ⟨h₅⟩⟩⟩ ↦ by
          cases r₁; dsimp [prodAssocEquiv] at h₁ h₂; subst h₁ h₂
          cases r₂; dsimp [prodAssocEquiv] at h₃; injection h₃ with hw hxyz; subst hw hxyz
          cases q; dsimp [prodAssocEquiv] at h₄ h₅; subst h₄ h₅; rfl
        right_inv := fun ⟨hq⟩ ↦ by subst hq; rfl }
    eL.trans eR.symm
  FusionTwoCategory.mk (gradedSemisimpleTwoCat k G) gradedTensorObj (simpleGradedObj k (1 : G))
    ⟨(gradedSemisimpleTwoCat k G).simpleRep_ne_zero 1,
      (gradedSemisimpleTwoCat k G).simpleRep_scalar 1⟩
    wL wR aHom aInv
    (fun (X Y Z : GradedObj k G) ↦
      gradedReindexCompIdIso (X := gradedTensorObj (gradedTensorObj X Y) Z)
        (Y := gradedTensorObj X (gradedTensorObj Y Z))
        (prodAssocEquiv X.basis.Idx Y.basis.Idx Z.basis.Idx) _ _)
    (fun (X Y Z : GradedObj k G) ↦
      gradedReindexCompIdIso (X := gradedTensorObj X (gradedTensorObj Y Z))
        (Y := gradedTensorObj (gradedTensorObj X Y) Z)
        (prodAssocEquiv X.basis.Idx Y.basis.Idx Z.basis.Idx).symm _ _)
    (fun (W X Y Z : GradedObj k G) ↦
      { hom := GradedTwoHom.mk fun p q ↦
          ((π.val (W.grade p.1.1.1) (X.grade p.1.1.2) (Y.grade p.1.2) (Z.grade p.2)).1) •
            reindexLin k (pentEqv W X Y Z p q)
        inv := GradedTwoHom.mk fun p q ↦
          (((π.val (W.grade p.1.1.1) (X.grade p.1.1.2) (Y.grade p.1.2) (Z.grade p.2))⁻¹).1) •
            reindexLin k (pentEqv W X Y Z p q).symm
        hom_inv_id := gradedHom_hom_ext fun p q ↦ LinearMap.ext fun v ↦ funext fun idx ↦ by
          simp only [CategoryStruct.comp, CategoryStruct.id, LinearMap.comp_apply,
            LinearMap.id_apply, LinearMap.smul_apply, reindexLin, LinearMap.coe_mk,
            AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
          rw [← mul_assoc, Units.inv_mul, one_mul]; simp
        inv_hom_id := gradedHom_hom_ext fun p q ↦ LinearMap.ext fun v ↦ funext fun idx ↦ by
          simp only [CategoryStruct.comp, CategoryStruct.id, LinearMap.comp_apply,
            LinearMap.id_apply, LinearMap.smul_apply, reindexLin, LinearMap.coe_mk,
            AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
          rw [← mul_assoc, Units.mul_inv, one_mul]; simp })
    (fun (X : GradedObj k G) ↦
      gradedReindexHom (Equiv.punitProd X.basis.Idx) (fun ⟨(), x⟩ ↦ one_mul (X.grade x)))
    (fun (X : GradedObj k G) ↦
      gradedReindexHom (Equiv.punitProd X.basis.Idx).symm (fun x ↦ (one_mul (X.grade x)).symm))
    (fun (X : GradedObj k G) ↦
      gradedReindexCompIdIso (X := X) (Y := gradedTensorObj (simpleGradedObj k (1 : G)) X)
        (Equiv.punitProd X.basis.Idx).symm _ _)
    (fun (X : GradedObj k G) ↦
      gradedReindexHom (Equiv.prodPUnit X.basis.Idx) (fun ⟨x, ()⟩ ↦ mul_one (X.grade x)))
    (fun (X : GradedObj k G) ↦
      gradedReindexHom (Equiv.prodPUnit X.basis.Idx).symm (fun x ↦ (mul_one (X.grade x)).symm))
    (fun (X : GradedObj k G) ↦
      gradedReindexCompIdIso (X := X) (Y := gradedTensorObj X (simpleGradedObj k (1 : G)))
        (Equiv.prodPUnit X.basis.Idx).symm _ _)
    (fun X ↦ ⟨X.basis, fun i ↦ (X.grade i)⁻¹⟩) (fun X ↦ ⟨X.basis, fun i ↦ (X.grade i)⁻¹⟩)
    (fun (X : GradedObj k G) ↦
      { entry := fun _ p ↦ .eqObj X.basis p.1 p.2
        grade_zero := fun _ p hne ↦ ⟨fun ⟨h⟩ ↦
          hne (by dsimp [gradedTensorObj]; rw [h, mul_inv_cancel])⟩ })
    (fun (X : GradedObj k G) ↦
      { entry := fun p _ ↦ .eqObj X.basis p.1 p.2
        grade_zero := fun p _ hne ↦ ⟨fun ⟨h⟩ ↦
          hne (by dsimp [gradedTensorObj]; rw [h, inv_mul_cancel])⟩ })
    (fun (X : GradedObj k G) ↦
      { entry := fun _ p ↦ .eqObj X.basis p.1 p.2
        grade_zero := fun _ p hne ↦ ⟨fun ⟨h⟩ ↦
          hne (by dsimp [gradedTensorObj]; rw [h, inv_mul_cancel])⟩ })
    (fun (X : GradedObj k G) ↦
      { entry := fun p _ ↦ .eqObj X.basis p.1 p.2
        grade_zero := fun p _ hne ↦ ⟨fun ⟨h⟩ ↦
          hne (by dsimp [gradedTensorObj]; rw [h, mul_inv_cancel])⟩ })
    (fun _ h0 ↦ one_ne_zero
      (congrFun (LinearMap.congr_fun (congrArg (fun α ↦ α.app () ((), ())) h0) (fun _ ↦ 1)) ⟨rfl⟩))
    (fun _ h0 ↦ one_ne_zero
      (congrFun (LinearMap.congr_fun (congrArg (fun α ↦ α.app ((), ()) ()) h0) (fun _ ↦ 1)) ⟨rfl⟩))
    (fun _ h0 ↦ one_ne_zero
      (congrFun (LinearMap.congr_fun (congrArg (fun α ↦ α.app () ((), ())) h0) (fun _ ↦ 1)) ⟨rfl⟩))
    (fun _ h0 ↦ one_ne_zero
      (congrFun (LinearMap.congr_fun (congrArg (fun α ↦ α.app ((), ()) ()) h0) (fun _ ↦ 1)) ⟨rfl⟩))
/-- **Twisted `2Vect_G^π` Structure Theorem** (Douglas–Reutter 2018, Constr. 2.1.16): simple
components `π₀ ≃ G`, duals `V_g^∨ = V_{g⁻¹}`, coboundary cocycle law, and nontrivial `ω₄ ≠ 1`. -/
theorem twoVectTwisted_isFusionTwoCat (k : Type u) [Field k]
    (G : Type u) [Group G] [Fintype G] (π : GroupFourCocycle G kˣ) :
    (∀ g h : G,
      connectedComponentRel (twoVectTwisted k G π).toSemisimpleTwoCategory
        (simpleGradedObj k g) (simpleGradedObj k h) ↔ g = h) ∧
    Nonempty (Quotient (simpleComponentSetoid (twoVectTwisted k G π).toSemisimpleTwoCategory) ≃
      G) ∧
    (∀ g : G, (twoVectTwisted k G π).rightDual (simpleGradedObj k g) =
      simpleGradedObj k g⁻¹) ∧
    (∀ η : NormalizedThreeCochain G kˣ, ∀ g₁ g₂ g₃ g₄ g₅ : G,
      (π * η.coboundary).val g₂ g₃ g₄ g₅ * (π * η.coboundary).val g₁ (g₂ * g₃) g₄ g₅ *
        (π * η.coboundary).val g₁ g₂ g₃ (g₄ * g₅) =
      (π * η.coboundary).val (g₁ * g₂) g₃ g₄ g₅ * (π * η.coboundary).val g₁ g₂ (g₃ * g₄) g₅ *
        (π * η.coboundary).val g₁ g₂ g₃ g₄) ∧
    zmodTwoNontrivialFourCocycle ≠ 1 := by
  have hConn (g h : G) :
      connectedComponentRel (twoVectTwisted k G π).toSemisimpleTwoCategory
        (simpleGradedObj k g) (simpleGradedObj k h) ↔ g = h := by
    constructor
    · rintro ⟨f, hf⟩
      by_contra hne
      have hempty : IsEmpty (f.entry () ()).Idx := f.grade_zero () () hne
      exact hf (gradedHom_hom_ext fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun idx ↦
        False.elim (hempty.false idx))
    · rintro rfl
      exact (simple_connectedComponents_equivalence
        (twoVectTwisted k G π).toSemisimpleTwoCategory).2.2.1
        ((simple_connectedComponents_equivalence
          (twoVectTwisted k G π).toSemisimpleTwoCategory).1 g)
  refine ⟨hConn, ⟨{
    toFun := Quotient.lift id fun a b hab ↦ (hConn a b).1 hab
    invFun := Quotient.mk _
    left_inv := Quotient.ind fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }⟩, fun _ ↦ rfl, fun η ↦ (π * η.coboundary).cocycle, ?_⟩
  intro h1
  have hv := congrArg (fun c ↦ Units.val (c.val (Multiplicative.ofAdd 1)
    (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1))) h1
  have hz : zmodTwoAllOne 1 1 1 1 = true := by decide
  change ((if zmodTwoAllOne 1 1 1 1 = true then (-1 : ℚˣ) else 1) : ℚ) = (1 : ℚ) at hv
  rw [hz] at hv
  exact absurd hv (by decide)
/-- **Douglas–Reutter Braided Module `2`-Category Theorem** (Constr. 2.1.19): every `k`-linear
braided monoidal `1`-category `B` with simple unit `End_B(𝟙_ B) ≃ₐ[k] k` determines a connected
fusion `2`-category `M` (`|π₀(M)| = 1`) in which every pair of simple objects is linked by a
`2`-condensation, `End_M(𝟙 I) ≃ₐ[k] End_B(𝟙_ B)`, and braided unit coherence holds on `B`. -/
theorem modBraidedFusion_isConnectedFusionTwoCat (k : Type u) [Field k]
    (B : Type u) [Category.{u} B] [MonoidalCategory B] [BraidedCategory B]
    [Preadditive B] [Linear k B]
    (eUnit : End (MonoidalCategory.tensorUnit B) ≃ₐ[k] k) :
    ∃ M : FusionTwoCategory k,
      Nonempty (Unique (Quotient (simpleComponentSetoid M.toSemisimpleTwoCategory))) ∧
      (∀ X Y : M.Obj,
        IsSimpleObj M.toSemisimpleTwoCategory X →
        IsSimpleObj M.toSemisimpleTwoCategory Y →
        Nonempty (TwoCondensation X Y)) ∧
      Nonempty (End (𝟙 M.tensorUnit) ≃ₐ[k] End (MonoidalCategory.tensorUnit B)) ∧
      (∀ X : B, (β_ (MonoidalCategory.tensorUnit B) X).hom =
        (MonoidalCategory.leftUnitor X).hom ≫ (MonoidalCategory.rightUnitor X).inv) := by
  let M : FusionTwoCategory k := twoVectTwisted k PUnit 1
  have hConnSimp : ∀ i j : M.SimpleIdx,
      connectedComponentRel M.toSemisimpleTwoCategory (M.simpleRep i) (M.simpleRep j) := by
    intro i j; cases i; cases j
    exact (simple_connectedComponents_equivalence M.toSemisimpleTwoCategory).2.2.1
      ((simple_connectedComponents_equivalence M.toSemisimpleTwoCategory).1 PUnit.unit)
  have hU : Nonempty (Unique (Quotient (simpleComponentSetoid M.toSemisimpleTwoCategory))) :=
    (finiteSemisimple_equiv_modMultifusion M.toSemisimpleTwoCategory).2.2.2.1
      ⟨⟨PUnit.unit⟩, hConnSimp⟩
  refine ⟨M, hU, fun X Y hX hY ↦ ?_, ?_, fun X ↦ CategoryTheory.braiding_tensorUnit_left X⟩
  · obtain ⟨iX, hXi⟩ :=
      (finiteSemisimple_equiv_modMultifusion M.toSemisimpleTwoCategory).2.2.1 X |>.1 hX.1
    obtain ⟨iY, hYi⟩ :=
      (finiteSemisimple_equiv_modMultifusion M.toSemisimpleTwoCategory).2.2.1 Y |>.1 hY.1
    cases iX; cases iY
    have hEqv := simple_connectedComponents_equivalence M.toSemisimpleTwoCategory
    have hiY := hEqv.2.2.2.1 hY (hEqv.1 PUnit.unit) hYi
    have hXY := hEqv.2.2.2.2 (hEqv.1 PUnit.unit) hY hXi hiY
    exact (hEqv.2.1 hY).1 hXY
  · have hUnitSimple : IsSimpleObj M.toSemisimpleTwoCategory M.tensorUnit := M.unit_isSimple
    exact ⟨hUnitSimple.scalarAlgEquiv.symm.trans eUnit.symm⟩
end FusionTwoCat
end
