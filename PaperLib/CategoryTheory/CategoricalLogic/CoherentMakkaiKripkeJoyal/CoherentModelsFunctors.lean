module

public import PaperLib.CategoryTheory.CategoricalLogic.CoherentMakkaiKripkeJoyal.CoherentDeligneCompleteness
public import PaperLib.CategoryTheory.CategoricalLogic.CoherentMakkaiKripkeJoyal.SyntacticCoherentCategory
public import PaperLib.CategoryTheory.CategoricalLogic.CoherentMakkaiKripkeJoyal.SyntacticFiniteLimits
public import PaperLib.CategoryTheory.Logic.CoherentHeyting

import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Images
import Mathlib.CategoryTheory.Subobject.FactorThru
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Coherent Functors and Internal Theory Interpretations

For any first-order language `L`, coherent theory `T`, and coherent category `ℰ`, this module
defines internal `L`-structures `InternalStructure L ℰ`, internal `T`-interpretations
`CoherentTheoryInterp T ℰ`, and coherent functors `CoherentFunctor T ℰ`, proves soundness of
`CoherentProvable T` in any internal `T`-interpretation, and constructs the evaluation functor
`evalTheoryInterp : CoherentFunctor T ℰ ⥤ CoherentTheoryInterp T ℰ`. Proved under standard Lean
axioms.

## Main definitions

* `PaperLib.Logic.KripkeJoyalGentzenBuchi.InternalStructure`:
  internal `L`-structures in any coherent category `ℰ`.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.CoherentTheoryInterp`:
  internal `T`-interpretations in `ℰ`, forming a category with homomorphisms preserving functions
  and relations.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.CoherentFunctor`:
  coherent functors `SyntacticCoherentCat T ⥤ ℰ` preserving finite limits, existential images,
  falsity, and binary disjunctions.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.evalTheoryInterp`:
  the evaluation functor `CoherentFunctor T ℰ ⥤ CoherentTheoryInterp T ℰ`.

## Main results

* `PaperLib.Logic.KripkeJoyalGentzenBuchi.CoherentTheoryInterp.sound`:
  soundness of `CoherentProvable T` in any internal `T`-interpretation in a coherent category `ℰ`.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.CoherentFunctor.toInternalStructure_interpFormula`:
  evaluating `F.toInternalStructure` on any coherent formula `φ` recovers
  `F(⟨n, φ⟩) ↪ F(sortObj)^n`.

## References

* P. T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*, Vol. 2, Section D1.4,
  Oxford University Press, 2002.
* S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, Ch. VI, Springer, 1992.
-/

public section

namespace PaperLib.Logic.KripkeJoyalGentzenBuchi

open FirstOrder FirstOrder.Language _root_.CategoryTheory _root_.CategoryTheory.Limits

universe w' w v u

/-! ### 1. Finite Powers and Internal Interpretations in a Coherent Category -/

section PowHelpers

variable {ℰ : Type w} [Category.{w'} ℰ] [Regular ℰ]

/-- The `n`-th Cartesian power `Xⁿ = ∏_{i : Fin n} X` in `ℰ`. -/
noncomputable abbrev powObj (X : ℰ) (n : ℕ) : ℰ :=
  ∏ᶜ fun _ : Fin n ↦ X

/-- Projection `X^{n+1} ⟶ X^n` dropping the last coordinate. -/
noncomputable def dropLastProj (X : ℰ) (n : ℕ) : powObj X (n + 1) ⟶ powObj X n :=
  Pi.lift fun i : Fin n ↦ Pi.π (fun _ : Fin (n + 1) ↦ X) i.castSucc

/-- Projection `X^{m+n} ⟶ X^m` onto the first `m` coordinates. -/
noncomputable def castAddProj (X : ℰ) (m n : ℕ) : powObj X (m + n) ⟶ powObj X m :=
  Pi.lift fun i : Fin m ↦ Pi.π (fun _ : Fin (m + n) ↦ X) (Fin.castAdd n i)

/-- Projection `X^{m+n} ⟶ X^n` onto the last `n` coordinates. -/
noncomputable def natAddProj (X : ℰ) (m n : ℕ) : powObj X (m + n) ⟶ powObj X n :=
  Pi.lift fun j : Fin n ↦ Pi.π (fun _ : Fin (m + n) ↦ X) (Fin.natAdd m j)

/-- Reindexing morphism `X^n ⟶ X^m` induced by `ρ : Fin m → Fin n`. -/
noncomputable def relabelPow (X : ℰ) {m n : ℕ} (ρ : Fin m → Fin n) :
    powObj X n ⟶ powObj X m :=
  Pi.lift fun i : Fin m ↦ Pi.π (fun _ : Fin n ↦ X) (ρ i)

/-- Functorial `n`-th power map `X^n ⟶ Y^n` induced by `h : X ⟶ Y`. -/
noncomputable def powMap {X Y : ℰ} (h : X ⟶ Y) (n : ℕ) : powObj X n ⟶ powObj Y n :=
  Limits.Pi.map fun _ : Fin n ↦ h

/-- Lifting a morphism `σ : X^n ⟶ X^m` by the identity on the last coordinate
`X^{n+1} ⟶ X^{m+1}`. -/
noncomputable def liftPow {X : ℰ} {m n : ℕ} (σ : powObj X n ⟶ powObj X m) :
    powObj X (n + 1) ⟶ powObj X (m + 1) :=
  Pi.lift (Fin.lastCases (Pi.π (fun _ : Fin (n + 1) ↦ X) (Fin.last n))
    (fun i ↦ dropLastProj X n ≫ σ ≫ Pi.π (fun _ : Fin m ↦ X) i))

@[simp]
lemma dropLastProj_comp_π (X : ℰ) (n : ℕ) (i : Fin n) :
    dropLastProj X n ≫ Pi.π (fun _ : Fin n ↦ X) i =
      Pi.π (fun _ : Fin (n + 1) ↦ X) i.castSucc := by
  simp [dropLastProj]

@[simp]
lemma castAddProj_comp_π (X : ℰ) (m n : ℕ) (i : Fin m) :
    castAddProj X m n ≫ Pi.π (fun _ : Fin m ↦ X) i =
      Pi.π (fun _ : Fin (m + n) ↦ X) (Fin.castAdd n i) := by
  simp [castAddProj]

@[simp]
lemma natAddProj_comp_π (X : ℰ) (m n : ℕ) (j : Fin n) :
    natAddProj X m n ≫ Pi.π (fun _ : Fin n ↦ X) j =
      Pi.π (fun _ : Fin (m + n) ↦ X) (Fin.natAdd m j) := by
  simp [natAddProj]

@[simp]
lemma relabelPow_comp_π (X : ℰ) {m n : ℕ} (ρ : Fin m → Fin n) (i : Fin m) :
    relabelPow X ρ ≫ Pi.π (fun _ : Fin m ↦ X) i = Pi.π (fun _ : Fin n ↦ X) (ρ i) := by
  simp [relabelPow]

@[simp]
lemma powMap_comp_π {X Y : ℰ} (h : X ⟶ Y) (n : ℕ) (i : Fin n) :
    powMap h n ≫ Pi.π (fun _ : Fin n ↦ Y) i = Pi.π (fun _ : Fin n ↦ X) i ≫ h := by
  simp [powMap]

lemma relabelPow_comp (X : ℰ) {m n k : ℕ} (ρ : Fin m → Fin n) (τ : Fin n → Fin k) :
    relabelPow X τ ≫ relabelPow X ρ = relabelPow X (τ ∘ ρ) := by
  apply Pi.hom_ext; intro i
  simp [Category.assoc]

lemma powMap_id (X : ℰ) (n : ℕ) : powMap (𝟙 X) n = 𝟙 (powObj X n) := by
  apply Pi.hom_ext; intro i; simp

lemma powMap_comp {X Y Z : ℰ} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    powMap (f ≫ g) n = powMap f n ≫ powMap g n := by
  apply Pi.hom_ext; intro i
  rw [powMap_comp_π, Category.assoc, powMap_comp_π, ← Category.assoc (powMap f n),
    powMap_comp_π, Category.assoc]

lemma powMap_comp_dropLastProj {X Y : ℰ} (h : X ⟶ Y) (n : ℕ) :
    powMap h (n + 1) ≫ dropLastProj Y n = dropLastProj X n ≫ powMap h n := by
  apply Pi.hom_ext; intro i
  simp only [Category.assoc, dropLastProj_comp_π, powMap_comp_π]
  rw [← Category.assoc, dropLastProj_comp_π]

lemma powMap_comp_relabelPow {X Y : ℰ} (h : X ⟶ Y) {m n : ℕ} (ρ : Fin m → Fin n) :
    powMap h n ≫ relabelPow Y ρ = relabelPow X ρ ≫ powMap h m := by
  apply Pi.hom_ext; intro i
  simp only [Category.assoc, relabelPow_comp_π, powMap_comp_π]
  rw [← Category.assoc, relabelPow_comp_π]

lemma isPullback_liftPow {X : ℰ} {m n : ℕ} (σ : powObj X n ⟶ powObj X m) :
    IsPullback (liftPow σ) (dropLastProj X n) (dropLastProj X m) σ := by
  refine IsPullback.of_isLimit (c := PullbackCone.mk (liftPow σ) (dropLastProj X n) ?_) ?_
  · apply Pi.hom_ext; intro i
    simp [liftPow, Category.assoc]
  · refine PullbackCone.IsLimit.mk _
      (fun s ↦ Pi.lift (Fin.lastCases (s.fst ≫ Pi.π (fun _ : Fin (m + 1) ↦ X) (Fin.last m))
        (fun i ↦ s.snd ≫ Pi.π (fun _ : Fin n ↦ X) i)))
      (fun s ↦ ?_) (fun s ↦ ?_) (fun s k hk₁ hk₂ ↦ ?_)
    · apply Pi.hom_ext; intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [liftPow]
      · simp only [Category.assoc, liftPow, limit.lift_π, Fan.mk_π_app, Fin.lastCases_castSucc]
        have hdrop : Pi.lift (Fin.lastCases (s.fst ≫ Pi.π (fun _ : Fin (m + 1) ↦ X) (Fin.last m))
            (fun i ↦ s.snd ≫ Pi.π (fun _ : Fin n ↦ X) i)) ≫ dropLastProj X n = s.snd := by
          apply Pi.hom_ext; intro r; simp [Category.assoc]
        rw [← Category.assoc, hdrop, ← Category.assoc, ← s.condition, Category.assoc,
          dropLastProj_comp_π]
    · apply Pi.hom_ext; intro i; simp [Category.assoc]
    · apply Pi.hom_ext; intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have := congrArg (· ≫ Pi.π (fun _ : Fin (m + 1) ↦ X) (Fin.last m)) hk₁
        simpa [liftPow, Category.assoc] using this
      · have := congrArg (· ≫ Pi.π (fun _ : Fin n ↦ X) j) hk₂
        simpa [Category.assoc] using this

end PowHelpers

/-- An internal `L`-structure in a coherent category `ℰ`. -/
structure InternalStructure (L : FirstOrder.Language.{u, v}) (ℰ : Type w) [Category.{w'} ℰ]
    [Regular ℰ] [HasFiniteCoproducts ℰ] [InitialMonoClass ℰ] [IsCoherentCategory ℰ] where
  /-- The underlying carrier object `M` of the internal structure. -/
  carrier : ℰ
  /-- Interpretation of `n`-ary function symbols as morphisms `Mⁿ ⟶ M`. -/
  interpFunc : ∀ {n : ℕ}, L.Functions n → (powObj carrier n ⟶ carrier)
  /-- Interpretation of `n`-ary relation symbols as subobjects of `Mⁿ`. -/
  interpRel : ∀ {n : ℕ}, L.Relations n → Subobject (powObj carrier n)

namespace InternalStructure

variable {L : FirstOrder.Language.{u, v}}
variable {ℰ : Type w} [Category.{w'} ℰ] [Regular ℰ] [HasFiniteCoproducts ℰ]
  [InitialMonoClass ℰ] [IsCoherentCategory ℰ]
variable (M : InternalStructure L ℰ)

/-- Internal interpretation `⟦t⟧_M : M^n ⟶ M` of a first-order term `t` in `n` variables. -/
noncomputable def interpTerm {n : ℕ} : L.Term (Fin n) → (powObj M.carrier n ⟶ M.carrier)
  | .var i => Pi.π (fun _ : Fin n ↦ M.carrier) i
  | .func f ts => Pi.lift (fun i ↦ interpTerm (ts i)) ≫ M.interpFunc f

@[simp] lemma interpTerm_var {n : ℕ} (i : Fin n) :
    M.interpTerm (.var i) = Pi.π (fun _ : Fin n ↦ M.carrier) i := by rfl

@[simp] lemma interpTerm_func {n l : ℕ} (f : L.Functions l) (ts : Fin l → L.Term (Fin n)) :
    M.interpTerm (.func f ts) = Pi.lift (fun i ↦ M.interpTerm (ts i)) ≫ M.interpFunc f := by rfl

/-- Internal interpretation `⟦σ⟧_M : M^n ⟶ M^m` of a term substitution
`σ : Fin m → L.Term (Fin n)`. -/
noncomputable def interpSubst {m n : ℕ} (σ : Fin m → L.Term (Fin n)) :
    powObj M.carrier n ⟶ powObj M.carrier m :=
  Pi.lift fun i ↦ M.interpTerm (σ i)

@[simp]
lemma interpSubst_comp_π {m n : ℕ} (σ : Fin m → L.Term (Fin n)) (i : Fin m) :
    M.interpSubst σ ≫ Pi.π (fun _ : Fin m ↦ M.carrier) i = M.interpTerm (σ i) := by
  simp [interpSubst]

lemma interpSubst_var (n : ℕ) : M.interpSubst (Term.var : Fin n → L.Term (Fin n)) = 𝟙 _ := by
  apply Pi.hom_ext; intro i; simp

lemma interpSubst_var_comp {m n : ℕ} (ρ : Fin m → Fin n) :
    M.interpSubst (Term.var ∘ ρ) = relabelPow M.carrier ρ := by
  apply Pi.hom_ext; intro i; simp

lemma interpTerm_subst {m n : ℕ} (σ : Fin m → L.Term (Fin n)) (t : L.Term (Fin m)) :
    M.interpTerm (t.subst σ) = M.interpSubst σ ≫ M.interpTerm t := by
  induction t with
  | var i => simp
  | func f ts ih =>
    simp only [Term.subst, interpTerm, ← Category.assoc]
    congr 1
    apply Pi.hom_ext; intro i
    simp [ih i]

lemma interpTerm_relabel {m n : ℕ} (ρ : Fin m → Fin n) (t : L.Term (Fin m)) :
    M.interpTerm (t.relabel ρ) = relabelPow M.carrier ρ ≫ M.interpTerm t := by
  rw [term_relabel_eq_subst', interpTerm_subst, interpSubst_var_comp]

lemma interpSubst_comp {m n k : ℕ} (σ : Fin m → L.Term (Fin n)) (τ : Fin n → L.Term (Fin k)) :
    M.interpSubst (fun i ↦ (σ i).subst τ) = M.interpSubst τ ≫ M.interpSubst σ := by
  apply Pi.hom_ext; intro i
  simp [Category.assoc, interpTerm_subst]

lemma interpSubst_liftSubst {m n : ℕ} (σ : Fin m → L.Term (Fin n)) :
    M.interpSubst (CoherentFormula.liftSubst σ) = liftPow (M.interpSubst σ) := by
  apply Pi.hom_ext; intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [liftPow]
  · simp only [interpSubst_comp_π, CoherentFormula.liftSubst_castSucc, interpTerm_relabel,
      liftPow, limit.lift_π, Fan.mk_π_app, Fin.lastCases_castSucc]
    have hdrop : relabelPow M.carrier Fin.castSucc = dropLastProj M.carrier n := by
      apply Pi.hom_ext; intro r; simp
    rw [hdrop]

/-- Internal interpretation `⟦φ⟧_M ∈ Subobject (M^n)` of a coherent formula `φ` in `n` variables. -/
noncomputable def interpFormula : ∀ {n : ℕ}, CoherentFormula L n → Subobject (powObj M.carrier n)
  | _, .top => ⊤
  | _, .bot => ⊥
  | _, .eq t₁ t₂ => equalizerSubobject (M.interpTerm t₁) (M.interpTerm t₂)
  | _, .rel r ts => (Subobject.pullback (M.interpSubst ts)).obj (M.interpRel r)
  | _, .and φ ψ => interpFormula φ ⊓ interpFormula ψ
  | _, .or φ ψ => interpFormula φ ⊔ interpFormula ψ
  | n, .ex φ => (Subobject.exists (dropLastProj M.carrier n)).obj (interpFormula φ)

@[simp] lemma interpFormula_top (n : ℕ) :
    M.interpFormula (.top : CoherentFormula L n) = ⊤ := by rfl

@[simp] lemma interpFormula_bot (n : ℕ) :
    M.interpFormula (.bot : CoherentFormula L n) = ⊥ := by rfl

@[simp] lemma interpFormula_eq {n : ℕ} (t₁ t₂ : L.Term (Fin n)) :
    M.interpFormula (.eq t₁ t₂) = equalizerSubobject (M.interpTerm t₁) (M.interpTerm t₂) := by rfl

@[simp] lemma interpFormula_rel {n l : ℕ} (r : L.Relations l) (ts : Fin l → L.Term (Fin n)) :
    M.interpFormula (.rel r ts) =
      (Subobject.pullback (M.interpSubst ts)).obj (M.interpRel r) := by rfl

@[simp] lemma interpFormula_and {n : ℕ} (φ ψ : CoherentFormula L n) :
    M.interpFormula (.and φ ψ) = M.interpFormula φ ⊓ M.interpFormula ψ := by rfl

@[simp] lemma interpFormula_or {n : ℕ} (φ ψ : CoherentFormula L n) :
    M.interpFormula (.or φ ψ) = M.interpFormula φ ⊔ M.interpFormula ψ := by rfl

@[simp] lemma interpFormula_ex {n : ℕ} (φ : CoherentFormula L (n + 1)) :
    M.interpFormula (.ex φ) =
      (Subobject.exists (dropLastProj M.carrier n)).obj (M.interpFormula φ) := by rfl

/-- Semantic substitution lemma: `⟦φ[σ]⟧_M = ⟦σ⟧_M^* ⟦φ⟧_M`. -/
theorem interpFormula_subst {m n : ℕ} (σ : Fin m → L.Term (Fin n)) (φ : CoherentFormula L m) :
    M.interpFormula (φ.subst σ) =
      (Subobject.pullback (M.interpSubst σ)).obj (M.interpFormula φ) := by
  induction φ generalizing n with
  | top =>
    simp [interpFormula, Subobject.pullback_top]
  | bot => simp [interpFormula]
  | eq t₁ t₂ =>
    simp only [CoherentFormula.subst_eq, interpFormula, interpTerm_subst]
    exact (pullback_equalizer (M.interpTerm t₁) (M.interpTerm t₂) (M.interpSubst σ)).symm
  | rel r ts =>
    simp only [CoherentFormula.subst_rel, interpFormula, ← Subobject.pullback_comp]
    rw [M.interpSubst_comp ts σ]
  | and φ ψ ih₁ ih₂ =>
    simp only [CoherentFormula.subst_and, interpFormula, Subobject.inf_pullback, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ =>
    simp only [CoherentFormula.subst_or, interpFormula, Subobject.pullback_sup, ih₁, ih₂]
  | ex φ ih =>
    simp only [CoherentFormula.subst_ex, interpFormula]
    rw [ih (CoherentFormula.liftSubst σ), interpSubst_liftSubst]
    exact ((isPullback_liftPow (M.interpSubst σ)).subobject_pullback_exists
      (M.interpFormula φ)).symm

theorem interpFormula_relabel {m n : ℕ} (ρ : Fin m → Fin n) (φ : CoherentFormula L m) :
    M.interpFormula (φ.relabel ρ) =
      (Subobject.pullback (relabelPow M.carrier ρ)).obj (M.interpFormula φ) := by
  rw [CoherentFormula.relabel_def, interpFormula_subst, interpSubst_var_comp]

theorem interpFormula_exMany {m k : ℕ} (φ : CoherentFormula L (m + k)) :
    M.interpFormula (CoherentFormula.exMany k φ) =
      (Subobject.exists (castAddProj M.carrier m k)).obj (M.interpFormula φ) := by
  induction k with
  | zero =>
    have hcast : castAddProj M.carrier m 0 = 𝟙 (powObj M.carrier m) := by
      apply Pi.hom_ext; intro i; simp
    simp [CoherentFormula.exMany_zero, hcast, Subobject.exists_iso_map, Subobject.map_id]
  | succ k ih =>
    simp only [CoherentFormula.exMany_succ, ih, interpFormula]
    have hcomp : dropLastProj M.carrier (m + k) ≫ castAddProj M.carrier m k =
        castAddProj M.carrier m (k + 1) := by
      apply Pi.hom_ext; intro i
      simp only [Category.assoc, castAddProj_comp_π, dropLastProj_comp_π]
      congr 1
    rw [← hcomp, Subobject.exists_comp]

theorem le_interpFormula_bigAnd {n k : ℕ} (P : Subobject (powObj M.carrier n))
    (fs : Fin k → CoherentFormula L n) :
    P ≤ M.interpFormula (CoherentFormula.bigAnd fs) ↔ ∀ i, P ≤ M.interpFormula (fs i) := by
  induction k with
  | zero =>
    simp [CoherentFormula.bigAnd_zero]
  | succ k ih =>
    simp only [CoherentFormula.bigAnd_succ, interpFormula, le_inf_iff, ih]
    exact ⟨fun ⟨h1, h2⟩ i ↦ Fin.lastCases h2 h1 i,
      fun h ↦ ⟨fun i ↦ h i.castSucc, h (Fin.last k)⟩⟩

end InternalStructure

/-- An internal interpretation (model) of a coherent theory `T` in a coherent category `ℰ`. -/
structure CoherentTheoryInterp {L : FirstOrder.Language.{u, v}} (T : CoherentTheory L)
    (ℰ : Type w) [Category.{w'} ℰ] [Regular ℰ] [HasFiniteCoproducts ℰ]
    [InitialMonoClass ℰ] [IsCoherentCategory ℰ]
    extends InternalStructure L ℰ where
  /-- Every axiom sequent `s ∈ T` holds in the subobject lattice of `M^{s.arity}`. -/
  models : ∀ {s : CoherentSequent L}, s ∈ T →
    toInternalStructure.interpFormula s.antecedent ≤ toInternalStructure.interpFormula s.consequent

namespace CoherentTheoryInterp

variable {L : FirstOrder.Language.{u, v}}
variable {ℰ : Type w} [Category.{w'} ℰ] [Regular ℰ] [HasFiniteCoproducts ℰ]
  [InitialMonoClass ℰ] [IsCoherentCategory ℰ]

/-- Soundness of coherent derivability in any internal `T`-interpretation in `ℰ`. -/
theorem sound {T : CoherentTheory L} (M : CoherentTheoryInterp T ℰ)
    {n : ℕ} {φ ψ : CoherentFormula L n} (h : CoherentProvable T φ ψ) :
    M.interpFormula φ ≤ M.interpFormula ψ := by
  induction h with
  | refl _ => exact le_rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | subst σ _ ih =>
    rw [InternalStructure.interpFormula_subst, InternalStructure.interpFormula_subst]
    exact (Subobject.pullback (M.interpSubst σ)).monotone ih
  | axiom_mem hax => exact M.models hax
  | top_intro _ => exact le_top
  | bot_elim _ => exact bot_le
  | and_intro _ _ ih₁ ih₂ => exact le_inf ih₁ ih₂
  | and_elim_left _ _ => exact inf_le_left
  | and_elim_right _ _ => exact inf_le_right
  | or_intro_left _ _ => exact le_sup_left
  | or_intro_right _ _ => exact le_sup_right
  | or_elim _ _ ih₁ ih₂ => exact sup_le ih₁ ih₂
  | distrib φ ψ χ =>
    exact le_of_eq (inf_sup_left (M.interpFormula φ) (M.interpFormula ψ) (M.interpFormula χ))
  | ex_intro φ t =>
    rw [InternalStructure.interpFormula_subst]
    have hsec : M.interpSubst (Fin.snoc Term.var t) ≫ dropLastProj M.carrier _ = 𝟙 _ := by
      apply Pi.hom_ext; intro i
      simp [Category.assoc]
    calc
      (Subobject.pullback (M.interpSubst (Fin.snoc Term.var t))).obj (M.interpFormula φ)
          ≤ (Subobject.pullback (M.interpSubst (Fin.snoc Term.var t))).obj
              ((Subobject.pullback (dropLastProj M.carrier _)).obj
                ((Subobject.exists (dropLastProj M.carrier _)).obj (M.interpFormula φ))) :=
            (Subobject.pullback _).monotone (Subobject.le_pullback_exists _ _)
      _ = (Subobject.pullback (M.interpSubst (Fin.snoc Term.var t) ≫
            dropLastProj M.carrier _)).obj (M.interpFormula (.ex φ)) := by
            rw [Subobject.pullback_comp]; rfl
      _ = M.interpFormula (.ex φ) := by rw [hsec, Subobject.pullback_id]
  | @ex_elim n φ ψ _ ih =>
    rw [CoherentFormula.weaken_def, InternalStructure.interpFormula_relabel] at ih
    have hdrop : relabelPow M.carrier Fin.castSucc = dropLastProj M.carrier n := by
      apply Pi.hom_ext; intro i; simp
    rw [hdrop] at ih
    exact ((Subobject.existsPullbackAdj (dropLastProj M.carrier n)).homEquiv _ _).symm ih.hom |>.le
  | @frobenius n φ ψ =>
    simp only [InternalStructure.interpFormula, CoherentFormula.weaken_def,
      InternalStructure.interpFormula_relabel]
    have hdrop : relabelPow M.carrier Fin.castSucc = dropLastProj M.carrier n := by
      apply Pi.hom_ext; intro i; simp
    rw [hdrop]
    exact le_of_eq (Regular.exists_inf_pullback_eq_exists_inf (dropLastProj M.carrier n)
      (M.interpFormula φ) (M.interpFormula ψ)).symm
  | eq_refl t =>
    simp [InternalStructure.interpFormula, equalizerSubobject_of_self]
  | eq_subst t₁ t₂ φ =>
    simp only [InternalStructure.interpFormula, InternalStructure.interpFormula_subst]
    let E := equalizerSubobject (M.interpTerm t₁) (M.interpTerm t₂)
    have hsub : E.arrow ≫ M.interpSubst (Fin.snoc Term.var t₁) =
        E.arrow ≫ M.interpSubst (Fin.snoc Term.var t₂) := by
      apply Pi.hom_ext; intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Category.assoc, InternalStructure.interpSubst_comp_π, Fin.snoc_last]
        exact equalizerSubobject_arrow_comp (M.interpTerm t₁) (M.interpTerm t₂)
      · simp [Category.assoc]
    have hpb : (Subobject.pullback E.arrow).obj
          ((Subobject.pullback (M.interpSubst (Fin.snoc Term.var t₁))).obj
            (M.interpFormula φ)) =
        (Subobject.pullback E.arrow).obj
          ((Subobject.pullback (M.interpSubst (Fin.snoc Term.var t₂))).obj
            (M.interpFormula φ)) := by
      rw [← Subobject.pullback_comp, ← Subobject.pullback_comp, hsub]
    have hinf : E ⊓ (Subobject.pullback (M.interpSubst (Fin.snoc Term.var t₁))).obj
          (M.interpFormula φ) =
        E ⊓ (Subobject.pullback (M.interpSubst (Fin.snoc Term.var t₂))).obj
          (M.interpFormula φ) := by
      rw [← Subobject.exists_arrow_pullback_eq_inf E, ← Subobject.exists_arrow_pullback_eq_inf E,
        hpb]
    exact hinf.le.trans inf_le_right

/-- Morphism of internal `T`-interpretations in `ℰ`: a morphism of carriers preserving all
function and relation interpretations. -/
@[ext]
structure Hom {T : CoherentTheory L} (M N : CoherentTheoryInterp T ℰ) where
  /-- Underlying carrier morphism `M.carrier ⟶ N.carrier`. -/
  toHom : M.carrier ⟶ N.carrier
  /-- Preservation of function symbol interpretations. -/
  map_func : ∀ {n : ℕ} (f : L.Functions n),
    powMap toHom n ≫ N.interpFunc f = M.interpFunc f ≫ toHom
  /-- Preservation of relation symbol interpretations. -/
  map_rel : ∀ {n : ℕ} (r : L.Relations n),
    M.interpRel r ≤ (Subobject.pullback (powMap toHom n)).obj (N.interpRel r)

instance instCategory {T : CoherentTheory L} : Category.{w'} (CoherentTheoryInterp T ℰ) where
  Hom M N := Hom M N
  id M :=
    { toHom := 𝟙 M.carrier
      map_func := fun f ↦ by simp [powMap_id]
      map_rel := fun r ↦ by simp [powMap_id, Subobject.pullback_id] }
  comp α β :=
    { toHom := α.toHom ≫ β.toHom
      map_func := fun f ↦ by
        rw [powMap_comp, Category.assoc, β.map_func, ← Category.assoc, α.map_func, Category.assoc]
      map_rel := fun r ↦ by
        rw [powMap_comp, Subobject.pullback_comp]
        exact (α.map_rel r).trans ((Subobject.pullback _).monotone (β.map_rel r)) }
  id_comp _ := by ext; simp
  comp_id _ := by ext; simp
  assoc _ _ _ := by ext; simp

@[simp]
lemma id_toHom {T : CoherentTheory L} (M : CoherentTheoryInterp T ℰ) :
    (𝟙 M : M ⟶ M).toHom = 𝟙 M.carrier := rfl

@[simp]
lemma comp_toHom {T : CoherentTheory L} {M N K : CoherentTheoryInterp T ℰ}
    (α : M ⟶ N) (β : N ⟶ K) : (α ≫ β).toHom = α.toHom ≫ β.toHom := rfl

lemma Hom.map_term {T : CoherentTheory L} {M N : CoherentTheoryInterp T ℰ} (α : M ⟶ N)
    {n : ℕ} (t : L.Term (Fin n)) :
    powMap α.toHom n ≫ N.interpTerm t = M.interpTerm t ≫ α.toHom := by
  induction t with
  | var i => simp [InternalStructure.interpTerm]
  | func f ts ih =>
    simp only [InternalStructure.interpTerm, ← Category.assoc]
    have hlift : powMap α.toHom n ≫ Pi.lift (fun i ↦ N.interpTerm (ts i)) =
        Pi.lift (fun i ↦ M.interpTerm (ts i)) ≫ powMap α.toHom _ := by
      apply Pi.hom_ext; intro i
      simp [ih i]
    rw [hlift, Category.assoc, α.map_func, ← Category.assoc]

lemma Hom.map_subst {T : CoherentTheory L} {M N : CoherentTheoryInterp T ℰ} (α : M ⟶ N)
    {m n : ℕ} (σ : Fin m → L.Term (Fin n)) :
    powMap α.toHom n ≫ N.interpSubst σ = M.interpSubst σ ≫ powMap α.toHom m := by
  apply Pi.hom_ext; intro i
  simp only [Category.assoc, InternalStructure.interpSubst_comp_π, powMap_comp_π, α.map_term]
  rw [← Category.assoc, InternalStructure.interpSubst_comp_π]

/-- Every internal interpretation homomorphism preserves all coherent formulas. -/
theorem Hom.map_formula {T : CoherentTheory L} {M N : CoherentTheoryInterp T ℰ} (α : M ⟶ N)
    {n : ℕ} (φ : CoherentFormula L n) :
    M.interpFormula φ ≤ (Subobject.pullback (powMap α.toHom n)).obj (N.interpFormula φ) := by
  induction φ with
  | top => simp [InternalStructure.interpFormula, Subobject.pullback_top]
  | bot => exact bot_le
  | eq t₁ t₂ =>
    simp only [InternalStructure.interpFormula]
    rw [pullback_equalizer]
    exact Subobject.le_of_factors ((equalizerSubobject_factors_iff _ _ _).mpr (by
      rw [α.map_term t₁, α.map_term t₂, ← Category.assoc, ← Category.assoc,
        equalizerSubobject_arrow_comp]))
  | rel r ts =>
    simp only [InternalStructure.interpFormula]
    rw [← Subobject.pullback_comp, α.map_subst, Subobject.pullback_comp]
    exact (Subobject.pullback (M.interpSubst ts)).monotone (α.map_rel r)
  | and φ ψ ih₁ ih₂ =>
    simp only [InternalStructure.interpFormula, Subobject.inf_pullback]
    exact le_inf (inf_le_left.trans ih₁) (inf_le_right.trans ih₂)
  | or φ ψ ih₁ ih₂ =>
    simp only [InternalStructure.interpFormula, Subobject.pullback_sup]
    exact sup_le (ih₁.trans le_sup_left) (ih₂.trans le_sup_right)
  | @ex n φ ih =>
    simp only [InternalStructure.interpFormula]
    have hsq : CommSq (powMap α.toHom (n + 1)) (dropLastProj M.carrier n)
        (dropLastProj N.carrier n) (powMap α.toHom n) :=
      ⟨powMap_comp_dropLastProj α.toHom n⟩
    exact ((Subobject.exists _).monotone ih).trans (hsq.subobject_exists_pullback_le _)

end CoherentTheoryInterp

/-! ### 2. Coherent Functors and Evaluation at the Generic Sort -/

/-- A coherent functor `F : SyntacticCoherentCat T ⥤ ℰ` into a coherent category `ℰ`: a functor
preserving finite limits, existential covers `exProjHom φ`, the falsity subobject, and binary
disjunctions. -/
structure CoherentFunctor {L : FirstOrder.Language.{u, v}} (T : CoherentTheory L)
    (ℰ : Type w) [Category.{w'} ℰ] [Regular ℰ] [HasFiniteCoproducts ℰ]
    [InitialMonoClass ℰ] [IsCoherentCategory ℰ] where
  /-- The underlying functor `SyntacticCoherentCat T ⥤ ℰ`. -/
  toFunctor : SyntacticCoherentCat T ⥤ ℰ
  /-- Preservation of all finite limits. -/
  preservesFiniteLimits : PreservesFiniteLimits toFunctor
  /-- Preservation of existential images (regular epimorphisms `exProjHom φ`). -/
  preserves_exProj : ∀ {n : ℕ} (φ : CoherentFormula L (n + 1)),
    imageSubobject (toFunctor.map (SyntacticCoherentCat.exProjHom (T := T) φ)) = ⊤
  /-- Preservation of the empty subobject `⟨n, ⊥⟩ ↪ powCtx n`. -/
  preserves_bot : ∀ (n : ℕ),
    imageSubobject (toFunctor.map (SyntacticCoherentCat.subIncl (T := T)
      (.bot : CoherentFormula L n))) = ⊥
  /-- Preservation of binary disjunctions `⟨n, φ ∨ ψ⟩ ↪ powCtx n`. -/
  preserves_or : ∀ {n : ℕ} (φ ψ : CoherentFormula L n),
    imageSubobject (toFunctor.map (SyntacticCoherentCat.subIncl (T := T) (.or φ ψ))) =
      imageSubobject (toFunctor.map (SyntacticCoherentCat.subIncl (T := T) φ)) ⊔
        imageSubobject (toFunctor.map (SyntacticCoherentCat.subIncl (T := T) ψ))

namespace CoherentFunctor

variable {L : FirstOrder.Language.{u, v}}
variable {ℰ : Type w} [Category.{w'} ℰ] [Regular ℰ] [HasFiniteCoproducts ℰ]
  [InitialMonoClass ℰ] [IsCoherentCategory ℰ]

/-- Morphisms of coherent functors are natural transformations of underlying functors. -/
@[ext]
structure Hom {T : CoherentTheory L} (F G : CoherentFunctor T ℰ) where
  /-- The underlying natural transformation. -/
  toNatTrans : F.toFunctor ⟶ G.toFunctor

instance instCategory {T : CoherentTheory L} :
    Category.{max u v w'} (CoherentFunctor T ℰ) where
  Hom F G := Hom F G
  id F := ⟨𝟙 F.toFunctor⟩
  comp α β := ⟨α.toNatTrans ≫ β.toNatTrans⟩
  id_comp _ := by ext; simp
  comp_id _ := by ext; simp
  assoc _ _ _ := by ext; simp

@[simp]
lemma id_toNatTrans {T : CoherentTheory L} (F : CoherentFunctor T ℰ) :
    (𝟙 F : F ⟶ F).toNatTrans = 𝟙 F.toFunctor := rfl

@[simp]
lemma comp_toNatTrans {T : CoherentTheory L} {F G H : CoherentFunctor T ℰ}
    (α : F ⟶ G) (β : G ⟶ H) : (α ≫ β).toNatTrans = α.toNatTrans ≫ β.toNatTrans := rfl

attribute [local instance] CoherentFunctor.preservesFiniteLimits

/-- A coherent functor preserves monomorphisms since it preserves finite limits. -/
instance mono_map_of_mono {T : CoherentTheory L} (F : CoherentFunctor T ℰ)
    {A B : SyntacticCoherentCat T} (f : A ⟶ B) [Mono f] : Mono (F.toFunctor.map f) :=
  let _ := F.preservesFiniteLimits
  F.toFunctor.map_mono f

/-- Canonical comparison isomorphism `F(powCtx n) ≅ F(sortObj)^n` from preservation of finite
products. -/
noncomputable def ePow {T : CoherentTheory L} (F : CoherentFunctor T ℰ) (n : ℕ) :
    F.toFunctor.obj (SyntacticCoherentCat.powCtx (T := T) n) ≅
      powObj (F.toFunctor.obj SyntacticCoherentCat.sortObj) n :=
  let _ := F.preservesFiniteLimits
  let limMap : IsLimit (Fan.mk (F.toFunctor.obj (SyntacticCoherentCat.powCtx (T := T) n))
      (fun i : Fin n ↦ F.toFunctor.map (SyntacticCoherentCat.projHom (T := T) i))) :=
    isLimitFanMkObjOfIsLimit F.toFunctor
      (fun _ : Fin n ↦ SyntacticCoherentCat.sortObj (T := T))
      (fun i : Fin n ↦ SyntacticCoherentCat.projHom (T := T) i)
      (SyntacticCoherentCat.isLimitPowCtxFan T n)
  limMap.conePointUniqueUpToIso (productIsProduct _)

@[simp]
lemma ePow_hom_comp_π {T : CoherentTheory L} (F : CoherentFunctor T ℰ) (n : ℕ) (i : Fin n) :
    (ePow F n).hom ≫ Pi.π (fun _ : Fin n ↦ F.toFunctor.obj SyntacticCoherentCat.sortObj) i =
      F.toFunctor.map (SyntacticCoherentCat.projHom (T := T) i) := by
  let _ := F.preservesFiniteLimits
  dsimp [ePow]
  have h := IsLimit.conePointUniqueUpToIso_hom_comp
    (isLimitFanMkObjOfIsLimit F.toFunctor
      (fun _ : Fin n ↦ SyntacticCoherentCat.sortObj (T := T))
      (fun j : Fin n ↦ SyntacticCoherentCat.projHom (T := T) j)
      (SyntacticCoherentCat.isLimitPowCtxFan T n))
    (productIsProduct (fun _ : Fin n ↦ F.toFunctor.obj SyntacticCoherentCat.sortObj)) ⟨i⟩
  simpa using h

lemma ePow_natural {T : CoherentTheory L} {F G : CoherentFunctor T ℰ}
    (α : F ⟶ G) (n : ℕ) :
    α.toNatTrans.app (SyntacticCoherentCat.powCtx n) ≫ (ePow G n).hom =
      (ePow F n).hom ≫ powMap (α.toNatTrans.app SyntacticCoherentCat.sortObj) n := by
  apply Pi.hom_ext; intro i
  simp only [Category.assoc, ePow_hom_comp_π, powMap_comp_π]
  rw [← Category.assoc, ePow_hom_comp_π]
  exact (α.toNatTrans.naturality (SyntacticCoherentCat.projHom i)).symm

/-- The internal `L`-structure obtained by evaluating a coherent functor `F` at `sortObj`. -/
noncomputable abbrev toInternalStructure {T : CoherentTheory L} (F : CoherentFunctor T ℰ) :
    InternalStructure L ℰ where
  carrier := F.toFunctor.obj SyntacticCoherentCat.sortObj
  interpFunc f := (ePow F _).inv ≫
    F.toFunctor.map (SyntacticCoherentCat.termHom (T := T) (.func f Term.var))
  interpRel r := Subobject.mk
    (F.toFunctor.map (SyntacticCoherentCat.subIncl (T := T) (.rel r Term.var)) ≫ (ePow F _).hom)

omit [InitialMonoClass ℰ] [IsCoherentCategory ℰ] in
private lemma subobject_map_sup_of_iso {X Y : ℰ} (e : X ≅ Y) (A B : Subobject X) :
    (Subobject.map e.hom).obj (A ⊔ B) =
      (Subobject.map e.hom).obj A ⊔ (Subobject.map e.hom).obj B := by
  refine le_antisymm ?_ (sup_le ((Subobject.map e.hom).monotone le_sup_left)
    ((Subobject.map e.hom).monotone le_sup_right))
  have hinv : ∀ P : Subobject X, (Subobject.map e.inv).obj ((Subobject.map e.hom).obj P) = P :=
    fun P ↦ le_antisymm ((Subobject.mapIso e).unitInv.app P).le ((Subobject.mapIso e).unit.app P).le
  have hinv' : ∀ Q : Subobject Y, (Subobject.map e.hom).obj ((Subobject.map e.inv).obj Q) = Q :=
    fun Q ↦ le_antisymm ((Subobject.mapIso e).counit.app Q).le
      ((Subobject.mapIso e).counitInv.app Q).le
  have hle : A ⊔ B ≤ (Subobject.map e.inv).obj
      ((Subobject.map e.hom).obj A ⊔ (Subobject.map e.hom).obj B) := by
    refine sup_le ?_ ?_
    · exact (hinv A).symm.le.trans ((Subobject.map e.inv).monotone le_sup_left)
    · exact (hinv B).symm.le.trans ((Subobject.map e.inv).monotone le_sup_right)
  calc (Subobject.map e.hom).obj (A ⊔ B)
      ≤ (Subobject.map e.hom).obj ((Subobject.map e.inv).obj
          ((Subobject.map e.hom).obj A ⊔ (Subobject.map e.hom).obj B)) :=
        (Subobject.map e.hom).monotone hle
    _ = (Subobject.map e.hom).obj A ⊔ (Subobject.map e.hom).obj B := hinv' _

lemma toInternalStructure_interpTerm {T : CoherentTheory L} (F : CoherentFunctor T ℰ)
    {n : ℕ} (t : L.Term (Fin n)) :
    (ePow F n).hom ≫ F.toInternalStructure.interpTerm t =
      F.toFunctor.map (SyntacticCoherentCat.termHom (T := T) t) := by
  induction t with
  | var i =>
    simp [InternalStructure.interpTerm, SyntacticCoherentCat.termHom_var]
  | func f ts ih =>
    simp only [InternalStructure.interpTerm, ← Category.assoc]
    have hcomp : (ePow F n).hom ≫ Pi.lift (fun i ↦ F.toInternalStructure.interpTerm (ts i)) =
        F.toFunctor.map (SyntacticCoherentCat.substHom (T := T) ts) ≫ (ePow F _).hom := by
      apply Pi.hom_ext; intro i
      simp only [Category.assoc, limit.lift_π, Fan.mk_π_app]
      rw [ih i, ePow_hom_comp_π, ← Functor.map_comp, SyntacticCoherentCat.substHom_comp_projHom]
    rw [hcomp, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp,
      SyntacticCoherentCat.substHom_comp_termHom]
    rfl

lemma toInternalStructure_interpSubst {T : CoherentTheory L} (F : CoherentFunctor T ℰ)
    {m n : ℕ} (σ : Fin m → L.Term (Fin n)) :
    (ePow F n).hom ≫ F.toInternalStructure.interpSubst σ =
      F.toFunctor.map (SyntacticCoherentCat.substHom (T := T) σ) ≫ (ePow F m).hom := by
  apply Pi.hom_ext; intro i
  rw [Category.assoc, InternalStructure.interpSubst_comp_π, toInternalStructure_interpTerm,
    Category.assoc, ePow_hom_comp_π, ← Functor.map_comp, SyntacticCoherentCat.substHom_comp_projHom]

/-- Evaluating `F.toInternalStructure` on any coherent formula `φ` recovers the subobject
`F(⟨n, φ⟩) ↪ F(powCtx n) ≅ F(sortObj)^n`. -/
theorem toInternalStructure_interpFormula {T : CoherentTheory L} (F : CoherentFunctor T ℰ)
    {n : ℕ} (φ : CoherentFormula L n) :
    F.toInternalStructure.interpFormula φ =
      Subobject.mk (F.toFunctor.map (SyntacticCoherentCat.subIncl (T := T) φ) ≫
        (ePow F n).hom) := by
  let _ := F.preservesFiniteLimits
  induction φ with
  | @top n =>
    have htop : SyntacticCoherentCat.subIncl (T := T) (.top : CoherentFormula L n) = 𝟙 _ :=
      SyntacticCoherentCat.inclHom_id _
    have hiso : IsIso (F.toFunctor.map (SyntacticCoherentCat.subIncl (T := T)
        (.top : CoherentFormula L n)) ≫ (ePow F n).hom) := by
      rw [htop, F.toFunctor.map_id, Category.id_comp]; infer_instance
    rw [InternalStructure.interpFormula, Subobject.mk_eq_top_of_isIso]
  | @bot n =>
    have hmono : Mono (F.toFunctor.map (SyntacticCoherentCat.subIncl (T := T)
        (.bot : CoherentFormula L n))) := inferInstance
    have hbot : Subobject.mk (F.toFunctor.map (SyntacticCoherentCat.subIncl (T := T)
        (.bot : CoherentFormula L n))) = ⊥ := by
      rw [← imageSubobject_mono, F.preserves_bot]
    rw [InternalStructure.interpFormula, ← Subobject.map_mk, hbot, Subobject.map_bot]
  | @eq n t₁ t₂ =>
    simp only [InternalStructure.interpFormula]
    have hlim : IsLimit (Fork.ofι (F.toFunctor.map (SyntacticCoherentCat.subIncl (T := T)
        (.eq t₁ t₂))) (by
          rw [← Functor.map_comp, ← Functor.map_comp,
            SyntacticCoherentCat.subIncl_eq_comp_termHom T t₁ t₂]) :
        Fork (F.toFunctor.map (SyntacticCoherentCat.termHom (T := T) t₁))
          (F.toFunctor.map (SyntacticCoherentCat.termHom (T := T) t₂))) :=
      isLimitForkMapOfIsLimit F.toFunctor (SyntacticCoherentCat.subIncl_eq_comp_termHom T t₁ t₂)
        (SyntacticCoherentCat.isLimitEqFork T t₁ t₂)
    have heq_fac : (F.toFunctor.map (SyntacticCoherentCat.subIncl (T := T) (.eq t₁ t₂)) ≫
        (ePow F n).hom) ≫ F.toInternalStructure.interpTerm t₁ =
        (F.toFunctor.map (SyntacticCoherentCat.subIncl (T := T) (.eq t₁ t₂)) ≫
        (ePow F n).hom) ≫ F.toInternalStructure.interpTerm t₂ := by
      rw [Category.assoc, Category.assoc, toInternalStructure_interpTerm,
        toInternalStructure_interpTerm, ← Functor.map_comp, ← Functor.map_comp,
        SyntacticCoherentCat.subIncl_eq_comp_termHom T t₁ t₂]
    refine le_antisymm ?_ ?_
    · have hcomm : ((equalizerSubobject (F.toInternalStructure.interpTerm t₁)
          (F.toInternalStructure.interpTerm t₂)).arrow ≫ (ePow F n).inv) ≫
            F.toFunctor.map (SyntacticCoherentCat.termHom (T := T) t₁) =
          ((equalizerSubobject (F.toInternalStructure.interpTerm t₁)
            (F.toInternalStructure.interpTerm t₂)).arrow ≫ (ePow F n).inv) ≫
            F.toFunctor.map (SyntacticCoherentCat.termHom (T := T) t₂) := by
        rw [Category.assoc, Category.assoc, ← toInternalStructure_interpTerm,
          ← toInternalStructure_interpTerm, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
        exact equalizerSubobject_arrow_comp _ _
      refine Subobject.le_mk_of_comm
        (Fork.IsLimit.lift hlim ((equalizerSubobject _ _).arrow ≫ (ePow F n).inv) hcomm) ?_
      have hι : Fork.IsLimit.lift hlim ((equalizerSubobject _ _).arrow ≫ (ePow F n).inv) hcomm ≫
          F.toFunctor.map (SyntacticCoherentCat.subIncl (T := T) (.eq t₁ t₂)) =
          (equalizerSubobject _ _).arrow ≫ (ePow F n).inv :=
        Fork.IsLimit.lift_ι' hlim _ hcomm
      rw [← Category.assoc, hι, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · exact Subobject.mk_le_of_comm
        (Subobject.factorThru _ _ ((equalizerSubobject_factors_iff _ _ _).mpr heq_fac))
        (Subobject.factorThru_arrow _ _ _)
  | @rel n l r ts =>
    simp only [InternalStructure.interpFormula]
    have hpb := isLimitPullbackConeMapOfIsLimit F.toFunctor
      (SyntacticCoherentCat.isPullback_subst T (.rel r Term.var) ts).w
      (SyntacticCoherentCat.isPullback_subst T (.rel r Term.var) ts).isLimit
    have hpb' : IsPullback
        (F.toFunctor.map (SyntacticCoherentCat.termTupleHom (T := T) ts (.refl _)))
        (F.toFunctor.map (SyntacticCoherentCat.subIncl (T := T)
          (CoherentFormula.subst ts (.rel r Term.var))) ≫ (ePow F n).hom)
        (F.toFunctor.map (SyntacticCoherentCat.subIncl (T := T) (.rel r Term.var)) ≫
          (ePow F l).hom)
        (F.toInternalStructure.interpSubst ts) := by
      have hcomm : F.toFunctor.map (SyntacticCoherentCat.termTupleHom (T := T) ts (.refl _)) ≫
            (F.toFunctor.map (SyntacticCoherentCat.subIncl (T := T) (.rel r Term.var)) ≫
              (ePow F l).hom) =
          (F.toFunctor.map (SyntacticCoherentCat.subIncl (T := T)
            (CoherentFormula.subst ts (.rel r Term.var))) ≫
            (ePow F n).hom) ≫ F.toInternalStructure.interpSubst ts := by
        rw [Category.assoc, toInternalStructure_interpSubst, ← Category.assoc, ← Functor.map_comp,
          ← Category.assoc, ← Functor.map_comp]
        congr 2
        exact (SyntacticCoherentCat.isPullback_subst T (.rel r Term.var) ts).w
      refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ hcomm) ?_
      have hcone : ∀ s : PullbackCone
          (F.toFunctor.map (SyntacticCoherentCat.subIncl (T := T) (.rel r Term.var)) ≫
            (ePow F l).hom)
          (F.toInternalStructure.interpSubst ts),
          s.fst ≫ F.toFunctor.map (SyntacticCoherentCat.subIncl (T := T) (.rel r Term.var)) =
            (s.snd ≫ (ePow F n).inv) ≫
              F.toFunctor.map (SyntacticCoherentCat.substHom (T := T) ts) := fun s ↦ by
        rw [← cancel_mono (ePow F l).hom, Category.assoc, Category.assoc, Category.assoc,
          ← toInternalStructure_interpSubst, Iso.inv_hom_id_assoc, s.condition]
      refine PullbackCone.IsLimit.mk _
        (fun s ↦ hpb.lift (PullbackCone.mk s.fst (s.snd ≫ (ePow F n).inv) (hcone s)))
        (fun s ↦ by
          have h1 := hpb.fac (PullbackCone.mk s.fst (s.snd ≫ (ePow F n).inv) (hcone s))
            WalkingCospan.left
          simpa only [PullbackCone.mk_π_app_left] using h1)
        (fun s ↦ by
          have h2 := hpb.fac (PullbackCone.mk s.fst (s.snd ≫ (ePow F n).inv) (hcone s))
            WalkingCospan.right
          simp only [PullbackCone.mk_π_app_right] at h2
          rw [← Category.assoc, h2, Category.assoc, Iso.inv_hom_id, Category.comp_id])
        (fun s m hm₁ hm₂ ↦ by
          refine PullbackCone.IsLimit.hom_ext hpb ?_ ?_
          · simp only [PullbackCone.mk_fst]
            have h1 := hpb.fac (PullbackCone.mk s.fst (s.snd ≫ (ePow F n).inv) (hcone s))
              WalkingCospan.left
            simp only [PullbackCone.mk_π_app_left] at h1
            exact hm₁.trans h1.symm
          · simp only [PullbackCone.mk_snd]
            rw [← cancel_mono (ePow F n).hom, Category.assoc, hm₂]
            have h2 := hpb.fac (PullbackCone.mk s.fst (s.snd ≫ (ePow F n).inv) (hcone s))
              WalkingCospan.right
            simp only [PullbackCone.mk_π_app_right] at h2
            rw [Category.assoc, ← Category.assoc (hpb.lift _), h2, Category.assoc,
              Iso.inv_hom_id, Category.comp_id])
    have hsub := Subobject.pullback_obj_mk hpb'
    have hrel : CoherentFormula.subst ts (.rel r Term.var) = .rel r ts := by
      simp [CoherentFormula.subst_rel]
    simpa [hrel] using hsub
  | @and n φ ψ ih₁ ih₂ =>
    simp only [InternalStructure.interpFormula, ih₁, ih₂]
    have hpb := isLimitPullbackConeMapOfIsLimit F.toFunctor
      (SyntacticCoherentCat.isPullback_and T φ ψ).w
      (SyntacticCoherentCat.isPullback_and T φ ψ).isLimit
    refine le_antisymm ?_ ?_
    · have hf₁ := Subobject.inf_arrow_factors_left
        (Subobject.mk (F.toFunctor.map (SyntacticCoherentCat.subIncl (T := T) φ) ≫ (ePow F n).hom))
        (Subobject.mk (F.toFunctor.map (SyntacticCoherentCat.subIncl (T := T) ψ) ≫ (ePow F n).hom))
      have hf₂ := Subobject.inf_arrow_factors_right
        (Subobject.mk (F.toFunctor.map (SyntacticCoherentCat.subIncl (T := T) φ) ≫ (ePow F n).hom))
        (Subobject.mk (F.toFunctor.map (SyntacticCoherentCat.subIncl (T := T) ψ) ≫ (ePow F n).hom))
      obtain ⟨u₁, hu₁⟩ : ∃ u₁ : _ ⟶ F.toFunctor.obj ⟨n, φ⟩,
          u₁ ≫ (F.toFunctor.map (SyntacticCoherentCat.subIncl (T := T) φ) ≫ (ePow F n).hom) = _ :=
        (Subobject.mk_factors_iff _ _).mp hf₁
      obtain ⟨u₂, hu₂⟩ : ∃ u₂ : _ ⟶ F.toFunctor.obj ⟨n, ψ⟩,
          u₂ ≫ (F.toFunctor.map (SyntacticCoherentCat.subIncl (T := T) ψ) ≫ (ePow F n).hom) = _ :=
        (Subobject.mk_factors_iff _ _).mp hf₂
      have hu : u₁ ≫ F.toFunctor.map (SyntacticCoherentCat.subIncl (T := T) φ) =
          u₂ ≫ F.toFunctor.map (SyntacticCoherentCat.subIncl (T := T) ψ) := by
        rw [← cancel_mono (ePow F n).hom, Category.assoc, Category.assoc, hu₁, hu₂]
      let l := hpb.lift (PullbackCone.mk u₁ u₂ hu)
      refine Subobject.le_mk_of_comm l ?_
      have hl₁ : l ≫ F.toFunctor.map (SyntacticCoherentCat.inclHom
          (CoherentProvable.and_elim_left φ ψ)) = u₁ :=
        hpb.fac (PullbackCone.mk u₁ u₂ hu) WalkingCospan.left
      have hinc : SyntacticCoherentCat.inclHom (T := T) (CoherentProvable.and_elim_left φ ψ) ≫
          SyntacticCoherentCat.subIncl φ = SyntacticCoherentCat.subIncl (.and φ ψ) :=
        SyntacticCoherentCat.inclHom_comp _ _
      rw [← hinc, Functor.map_comp, ← Category.assoc, ← Category.assoc, hl₁, Category.assoc, hu₁]
    · refine le_inf ?_ ?_
      · refine Subobject.mk_le_mk_of_comm
          (F.toFunctor.map (SyntacticCoherentCat.inclHom (CoherentProvable.and_elim_left φ ψ))) ?_
        rw [← Category.assoc, ← Functor.map_comp, SyntacticCoherentCat.inclHom_comp]
      · refine Subobject.mk_le_mk_of_comm
          (F.toFunctor.map (SyntacticCoherentCat.inclHom (CoherentProvable.and_elim_right φ ψ))) ?_
        rw [← Category.assoc, ← Functor.map_comp, SyntacticCoherentCat.inclHom_comp]
  | or φ ψ ih₁ ih₂ =>
    simp only [InternalStructure.interpFormula, ih₁, ih₂]
    rw [← Subobject.map_mk, ← Subobject.map_mk, ← Subobject.map_mk,
      ← subobject_map_sup_of_iso (ePow F _)]
    congr 1
    rw [← imageSubobject_mono, ← imageSubobject_mono, ← imageSubobject_mono]
    exact (F.preserves_or φ ψ).symm
  | @ex n φ ih =>
    simp only [InternalStructure.interpFormula, ih]
    rw [Subobject.exists_mk_eq_imageSubobject]
    have hdrop : (ePow F (n + 1)).hom ≫
        dropLastProj (F.toFunctor.obj SyntacticCoherentCat.sortObj) n =
        F.toFunctor.map (SyntacticCoherentCat.substHom (T := T)
          (Term.var ∘ (Fin.castSucc : Fin n → Fin (n + 1)))) ≫
          (ePow F n).hom := by
      have h := toInternalStructure_interpSubst F
        (Term.var ∘ (Fin.castSucc : Fin n → Fin (n + 1)))
      rw [InternalStructure.interpSubst_var_comp] at h
      have hrd : relabelPow (F.toFunctor.obj SyntacticCoherentCat.sortObj)
          (Fin.castSucc : Fin n → Fin (n + 1)) =
          dropLastProj (F.toFunctor.obj SyntacticCoherentCat.sortObj) n := by
        apply Pi.hom_ext; intro i; simp
      rwa [hrd] at h
    rw [Category.assoc, hdrop, ← Category.assoc, ← Functor.map_comp,
      SyntacticCoherentCat.subIncl_comp_substHom_castSucc, Functor.map_comp, Category.assoc]
    have hepi : StrongEpi (F.toFunctor.map (SyntacticCoherentCat.exProjHom (T := T) φ)) := by
      have him := F.preserves_exProj φ
      have hfac := Regular.strongEpiMonoFactorisation
        (F.toFunctor.map (SyntacticCoherentCat.exProjHom (T := T) φ))
      have hm : Subobject.mk hfac.m = ⊤ := by
        rwa [Subobject.mk_eq_imageSubobject_of_mono hfac.e hfac.m hfac.fac]
      have : IsIso hfac.m := (Subobject.isIso_iff_mk_eq_top hfac.m).mpr hm
      rw [← hfac.fac]
      exact strongEpi_comp hfac.e hfac.m
    rw [imageSubobject_comp_of_strongEpi, imageSubobject_mono]

/-- Evaluate a coherent functor `F` to obtain an internal `T`-interpretation in `ℰ`. -/
noncomputable abbrev toCoherentTheoryInterp {T : CoherentTheory L}
    (F : CoherentFunctor T ℰ) : CoherentTheoryInterp T ℰ where
  toInternalStructure := F.toInternalStructure
  models hax := by
    rw [F.toInternalStructure_interpFormula, F.toInternalStructure_interpFormula]
    refine Subobject.mk_le_mk_of_comm
      (F.toFunctor.map (SyntacticCoherentCat.inclHom (CoherentProvable.axiom_mem hax))) ?_
    rw [← Category.assoc, ← Functor.map_comp, SyntacticCoherentCat.inclHom_comp]

end CoherentFunctor

/-- The evaluation functor `CoherentFunctor T ℰ ⥤ CoherentTheoryInterp T ℰ`. -/
@[expose] noncomputable def evalTheoryInterp {L : FirstOrder.Language.{u, v}} (T : CoherentTheory L)
    (ℰ : Type w) [Category.{w'} ℰ] [Regular ℰ] [HasFiniteCoproducts ℰ]
    [InitialMonoClass ℰ] [IsCoherentCategory ℰ] :
    CoherentFunctor T ℰ ⥤ CoherentTheoryInterp T ℰ where
  obj F := F.toCoherentTheoryInterp
  map {F G} α :=
    { toHom := α.toNatTrans.app SyntacticCoherentCat.sortObj
      map_func := fun {n} f ↦ by
        dsimp [CoherentFunctor.toCoherentTheoryInterp, CoherentFunctor.toInternalStructure]
        have hnat : (CoherentFunctor.ePow F n).hom ≫
            powMap (α.toNatTrans.app SyntacticCoherentCat.sortObj) n ≫
            (CoherentFunctor.ePow G n).inv =
            α.toNatTrans.app (SyntacticCoherentCat.powCtx n) := by
          rw [← Category.assoc, ← CoherentFunctor.ePow_natural, Category.assoc, Iso.hom_inv_id,
            Category.comp_id]
        rw [← cancel_epi (CoherentFunctor.ePow F n).hom, ← Category.assoc, ← Category.assoc,
          Category.assoc (CoherentFunctor.ePow F n).hom, hnat, ← Category.assoc,
          Iso.hom_inv_id_assoc]
        exact (α.toNatTrans.naturality _).symm
      map_rel := fun {n} r ↦ by
        dsimp [CoherentFunctor.toCoherentTheoryInterp, CoherentFunctor.toInternalStructure]
        let fF := F.toFunctor.map (SyntacticCoherentCat.subIncl (T := T) (.rel r Term.var)) ≫
          (CoherentFunctor.ePow F n).hom
        let fG := G.toFunctor.map (SyntacticCoherentCat.subIncl (T := T) (.rel r Term.var)) ≫
          (CoherentFunctor.ePow G n).hom
        refine Subobject.le_pullback_of_comm _
          ((Subobject.underlyingIso fF).hom ≫ α.toNatTrans.app ⟨n, .rel r Term.var⟩ ≫
            (Subobject.underlyingIso fG).inv) ?_
        rw [Category.assoc, Category.assoc, Subobject.underlyingIso_arrow]
        dsimp only [fG]
        rw [← Category.assoc (α.toNatTrans.app _), ← α.toNatTrans.naturality, Category.assoc,
          CoherentFunctor.ePow_natural, ← Category.assoc, ← Category.assoc,
          Category.assoc (Subobject.underlyingIso fF).hom,
          Subobject.underlyingIso_hom_comp_eq_mk] }
  map_id F := by apply CoherentTheoryInterp.Hom.ext; rfl
  map_comp α β := by apply CoherentTheoryInterp.Hom.ext; rfl

@[simp]
lemma evalTheoryInterp_obj {L : FirstOrder.Language.{u, v}} (T : CoherentTheory L)
    (ℰ : Type w) [Category.{w'} ℰ] [Regular ℰ] [HasFiniteCoproducts ℰ]
    [InitialMonoClass ℰ] [IsCoherentCategory ℰ] (F : CoherentFunctor T ℰ) :
    (evalTheoryInterp T ℰ).obj F = F.toCoherentTheoryInterp := rfl

@[simp]
lemma evalTheoryInterp_map_toHom {L : FirstOrder.Language.{u, v}} (T : CoherentTheory L)
    (ℰ : Type w) [Category.{w'} ℰ] [Regular ℰ] [HasFiniteCoproducts ℰ]
    [InitialMonoClass ℰ] [IsCoherentCategory ℰ] {F G : CoherentFunctor T ℰ} (α : F ⟶ G) :
    ((evalTheoryInterp T ℰ).map α).toHom = α.toNatTrans.app SyntacticCoherentCat.sortObj := rfl

end PaperLib.Logic.KripkeJoyalGentzenBuchi
