module

public import PaperLib.CategoryTheory.CategoricalLogic.CoherentMakkaiKripkeJoyal.CoherentDeligneCompleteness
public import PaperLib.CategoryTheory.CategoricalLogic.CoherentMakkaiKripkeJoyal.SyntacticCoherentCategory
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts

import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.Tactic.FinCases

/-!
# Finite Limits in the Syntactic Coherent Category

For any first-order language `L` and coherent theory `T`, this module constructs explicit binary
products, equalizers of arbitrary parallel pairs, and term equalizers in the syntactic coherent
category `SyntacticCoherentCat T`, proving that `SyntacticCoherentCat T` has all finite limits
(`instHasFiniteLimits`), together with the general entailment-to-equivalence lemma
`IsFunctional.equiv_of_provable` for `T`-provably functional relations. Proved under standard Lean
axioms.

## Main definitions

* `PaperLib.Logic.KripkeJoyalGentzenBuchi.SyntacticCoherentCat.binProdObj`,
  `PaperLib.Logic.KripkeJoyalGentzenBuchi.SyntacticCoherentCat.binProdFan`,
  `PaperLib.Logic.KripkeJoyalGentzenBuchi.SyntacticCoherentCat.isLimitBinProdFan`:
  canonical binary products in `SyntacticCoherentCat T`.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.SyntacticCoherentCat.eqHomFormula`,
  `PaperLib.Logic.KripkeJoyalGentzenBuchi.SyntacticCoherentCat.eqHomFork`,
  `PaperLib.Logic.KripkeJoyalGentzenBuchi.SyntacticCoherentCat.isLimitEqHomFork`:
  canonical equalizers of arbitrary parallel pairs in `SyntacticCoherentCat T`.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.SyntacticCoherentCat.eqFork`,
  `PaperLib.Logic.KripkeJoyalGentzenBuchi.SyntacticCoherentCat.isLimitEqFork`:
  canonical term equalizers `(n, t₁ = t₂) ↪ (n, ⊤)` of `termHom t₁` and `termHom t₂`.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.SyntacticCoherentCat.instHasFiniteLimits`:
  `HasFiniteLimits (SyntacticCoherentCat T)`.

## Main results

* `PaperLib.Logic.KripkeJoyalGentzenBuchi.IsFunctional.equiv_of_provable`:
  any provable entailment between two `T`-provably functional formulas with the same domain and
  codomain is a `T`-provable bi-entailment.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.SyntacticCoherentCat.subIncl_eq_comp_termHom`:
  `subIncl (.eq t₁ t₂)` equalizes `termHom t₁` and `termHom t₂`.

## References

* P. T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*, Vol. 2, Section D1.4,
  Oxford University Press, 2002.
* M. Makkai and G. E. Reyes, *First Order Categorical Logic*, Lecture Notes in Mathematics 611,
  Springer, 1977.
-/

public section

namespace PaperLib.Logic.KripkeJoyalGentzenBuchi

open FirstOrder FirstOrder.Language CategoryTheory CategoryTheory.Limits

universe v u

/-! ### 1. Finite Limits in `SyntacticCoherentCat T` -/

section SyntacticFiniteLimits

variable {L : FirstOrder.Language.{u, v}} {T : CoherentTheory L}

/-- Any provable entailment between two `T`-provably functional formulas with the same domain and
codomain is automatically a `T`-provable bi-entailment. -/
theorem IsFunctional.equiv_of_provable {m n : ℕ} {φ : CoherentFormula L m}
    {ψ : CoherentFormula L n} {θ₁ θ₂ : CoherentFormula L (m + n)}
    (h₁ : IsFunctional T φ ψ θ₁) (h₂ : IsFunctional T φ ψ θ₂)
    (h : CoherentProvable T θ₁ θ₂) : CoherentEquiv T θ₁ θ₂ := by
  refine ⟨h, ?_⟩
  have htot : CoherentProvable T θ₂ (CoherentFormula.exMany n
      (θ₁.relabel (CoherentFormula.joinVec (Fin.castAdd n ∘ Fin.castAdd n)
        (Fin.natAdd (m + n))))) := by
    have ht := CoherentProvable.relabel (Fin.castAdd n) h₁.total
    rw [relabel_exMany] at ht
    exact .trans (.trans h₂.dom_cod (.and_elim_left _ _)) ht
  refine .trans (.and_intro (.refl θ₂) htot)
    (.trans (CoherentProvable.exMany_frobenius_right θ₂ _) (CoherentProvable.exMany_elim ?_))
  have hsv : CoherentProvable T
      (.and (θ₂.relabel (Fin.castAdd n))
        (θ₁.relabel (CoherentFormula.joinVec (Fin.castAdd n ∘ Fin.castAdd n)
          (Fin.natAdd (m + n)))))
      (eqVec (fun j : Fin n ↦ .var (Fin.natAdd (m + n) j))
        (fun j : Fin n ↦ .var (Fin.castAdd n (Fin.natAdd m j)))) :=
    .trans (.and_mono (.refl _) (.relabel _ h)) (.trans h₂.single_valued (eqVec_symm _ _))
  refine .trans (.and_intro ?_ (.and_elim_right _ _))
    (eqVec_relabel_congr
      (CoherentFormula.joinVec (Fin.castAdd n ∘ Fin.castAdd n) (Fin.natAdd (m + n)))
      (Fin.castAdd n) θ₁)
  refine CoherentProvable.bigAnd_intro fun idx ↦ Fin.addCases (fun a ↦ ?_) (fun j ↦ ?_) idx
  · simp only [CoherentFormula.joinVec_castAdd, Function.comp_apply]
    exact CoherentProvable.eq_refl' _ _
  · simp only [CoherentFormula.joinVec_natAdd]
    exact .trans hsv (CoherentProvable.bigAnd_elim _ j)

namespace SyntacticCoherentCat

private lemma single_valued_relabel' {m n k : ℕ} {φ : CoherentFormula L m}
    {ψ : CoherentFormula L n} {θ : CoherentFormula L (m + n)} (h : IsFunctional T φ ψ θ)
    (ρx : Fin m → Fin k) (ρy₁ ρy₂ : Fin n → Fin k) :
    CoherentProvable T
      (.and (θ.relabel (CoherentFormula.joinVec ρx ρy₁))
        (θ.relabel (CoherentFormula.joinVec ρx ρy₂)))
      (eqVec (fun j ↦ .var (ρy₁ j)) (fun j ↦ .var (ρy₂ j))) := by
  let ρ : Fin ((m + n) + n) → Fin k :=
    CoherentFormula.joinVec (CoherentFormula.joinVec ρx ρy₁) ρy₂
  have h1 := CoherentProvable.relabel ρ h.single_valued
  simp only [relabel_and, CoherentFormula.relabel_relabel, relabel_eqVec, Term.relabel] at h1
  have hl : ρ ∘ Fin.castAdd n = CoherentFormula.joinVec ρx ρy₁ :=
    CoherentFormula.joinVec_ext (fun _ ↦ by simp [ρ]) (fun _ ↦ by simp [ρ])
  have hr : ρ ∘ CoherentFormula.joinVec (Fin.castAdd n ∘ Fin.castAdd n) (Fin.natAdd (m + n)) =
      CoherentFormula.joinVec ρx ρy₂ :=
    CoherentFormula.joinVec_ext (fun _ ↦ by simp [ρ]) (fun _ ↦ by simp [ρ])
  have heq : eqVec (fun j : Fin n ↦ (.var (ρ (Fin.castAdd n (Fin.natAdd m j))) : L.Term (Fin k)))
      (fun j : Fin n ↦ .var (ρ (Fin.natAdd (m + n) j))) =
      eqVec (fun j ↦ .var (ρy₁ j)) (fun j ↦ .var (ρy₂ j)) := by
    congr 1 <;> funext j <;> simp [ρ]
  rwa [hl, hr, heq] at h1

/-- Canonical binary product object `A × B` in `SyntacticCoherentCat T`. -/
abbrev binProdObj (A B : SyntacticCoherentCat T) : SyntacticCoherentCat T :=
  ⟨A.arity + B.arity,
    .and (A.formula.relabel (Fin.castAdd B.arity)) (B.formula.relabel (Fin.natAdd A.arity))⟩

/-- First projection `binProdObj A B ⟶ A`. -/
@[expose] def binProdFst (A B : SyntacticCoherentCat T) : binProdObj A B ⟶ A :=
  termTupleHom (Term.var ∘ Fin.castAdd B.arity)
    (by rw [← CoherentFormula.relabel_def]; exact .and_elim_left _ _)

/-- Second projection `binProdObj A B ⟶ B`. -/
@[expose] def binProdSnd (A B : SyntacticCoherentCat T) : binProdObj A B ⟶ B :=
  termTupleHom (Term.var ∘ Fin.natAdd A.arity)
    (by rw [← CoherentFormula.relabel_def]; exact .and_elim_right _ _)

/-- Canonical binary product fan for `A` and `B` in `SyntacticCoherentCat T`. -/
abbrev binProdFan (A B : SyntacticCoherentCat T) : BinaryFan A B :=
  BinaryFan.mk (binProdFst A B) (binProdSnd A B)

@[simp] lemma binProdObj_arity (A B : SyntacticCoherentCat T) :
    (binProdObj A B).arity = A.arity + B.arity := rfl

@[simp] lemma binProdObj_formula (A B : SyntacticCoherentCat T) :
    (binProdObj A B).formula =
      .and (A.formula.relabel (Fin.castAdd B.arity)) (B.formula.relabel (Fin.natAdd A.arity)) := rfl

lemma binProdFst_def (A B : SyntacticCoherentCat T) :
    binProdFst A B = termTupleHom (Term.var ∘ Fin.castAdd B.arity)
      (by rw [← CoherentFormula.relabel_def]; exact .and_elim_left _ _) := rfl

lemma binProdSnd_def (A B : SyntacticCoherentCat T) :
    binProdSnd A B = termTupleHom (Term.var ∘ Fin.natAdd A.arity)
      (by rw [← CoherentFormula.relabel_def]; exact .and_elim_right _ _) := rfl

private noncomputable def repOf {A B : SyntacticCoherentCat T} (f : A ⟶ B) :
    FunctionalRep T A B := Quot.out f

private lemma mkHom_repOf {A B : SyntacticCoherentCat T} (f : A ⟶ B) :
    mkHom (repOf f).1 (repOf f).2 = f := Quotient.out_eq f

/-- `binProdFan A B` is a limiting binary product fan in `SyntacticCoherentCat T`. -/
noncomputable def isLimitBinProdFan (A B : SyntacticCoherentCat T) :
    IsLimit (binProdFan A B) := by
  let liftRep : ∀ s : BinaryFan A B, FunctionalRep T s.pt (binProdObj A B) := fun s ↦ by
    let r₁ : FunctionalRep T s.pt A := repOf s.fst
    let r₂ : FunctionalRep T s.pt B := repOf s.snd
    let ρ₁ : Fin (s.pt.arity + A.arity) → Fin (s.pt.arity + (A.arity + B.arity)) :=
      CoherentFormula.joinVec (Fin.castAdd (A.arity + B.arity))
        (Fin.natAdd s.pt.arity ∘ Fin.castAdd B.arity)
    let ρ₂ : Fin (s.pt.arity + B.arity) → Fin (s.pt.arity + (A.arity + B.arity)) :=
      CoherentFormula.joinVec (Fin.castAdd (A.arity + B.arity))
        (Fin.natAdd s.pt.arity ∘ Fin.natAdd A.arity)
    let θ : CoherentFormula L (s.pt.arity + (A.arity + B.arity)) :=
      .and (r₁.1.relabel ρ₁) (r₂.1.relabel ρ₂)
    have hθ : IsFunctional T s.pt.formula (binProdObj A B).formula θ := by
      refine ⟨?_, ?_, ?_⟩
      · have h1 := CoherentProvable.relabel ρ₁ r₁.2.dom_cod
        have h2 := CoherentProvable.relabel ρ₂ r₂.2.dom_cod
        simp only [relabel_and, CoherentFormula.relabel_relabel] at h1 h2
        have h1l : ρ₁ ∘ Fin.castAdd A.arity = Fin.castAdd (A.arity + B.arity) :=
          funext fun _ ↦ by simp [ρ₁]
        have h1r : ρ₁ ∘ Fin.natAdd s.pt.arity = Fin.natAdd s.pt.arity ∘ Fin.castAdd B.arity :=
          funext fun _ ↦ by simp [ρ₁]
        have h2r : ρ₂ ∘ Fin.natAdd s.pt.arity = Fin.natAdd s.pt.arity ∘ Fin.natAdd A.arity :=
          funext fun _ ↦ by simp [ρ₂]
        rw [h1l, h1r] at h1; rw [h2r] at h2
        dsimp [binProdObj]
        simp only [CoherentFormula.relabel_relabel]
        exact .and_intro (.trans (.and_elim_left _ _) (.trans h1 (.and_elim_left _ _)))
          (.and_intro (.trans (.and_elim_left _ _) (.trans h1 (.and_elim_right _ _)))
            (.trans (.and_elim_right _ _) (.trans h2 (.and_elim_right _ _))))
      · have ht1 := r₁.2.total
        have ht2 := CoherentProvable.relabel (Fin.castAdd A.arity) r₂.2.total
        rw [relabel_exMany] at ht2
        have hstep : CoherentProvable T s.pt.formula
            (CoherentFormula.exMany A.arity (CoherentFormula.exMany B.arity
              (.and (r₁.1.relabel (Fin.castAdd B.arity))
                (r₂.1.relabel (CoherentFormula.joinVec (Fin.castAdd B.arity ∘ Fin.castAdd A.arity)
                  (Fin.natAdd (s.pt.arity + A.arity))))))) := by
          refine .trans ht1 (CoherentProvable.exMany_mono ?_)
          refine .trans (.and_intro (.refl _) (.trans (.trans r₁.2.dom_cod (.and_elim_left _ _))
            ht2)) (.trans (CoherentProvable.exMany_frobenius_right _ _)
              (CoherentProvable.exMany_mono ?_))
          exact .refl _
        have hcast : ∀ (k : ℕ) (φ : CoherentFormula L (s.pt.arity + (A.arity + k)))
            (ψ : CoherentFormula L ((s.pt.arity + A.arity) + k)),
            (∀ ρ : Fin (s.pt.arity + (A.arity + k)) → Fin ((s.pt.arity + A.arity) + k),
              (∀ i, (ρ i).1 = i.1) → φ.relabel ρ = ψ) →
            CoherentProvable T (CoherentFormula.exMany A.arity (CoherentFormula.exMany k ψ))
              (CoherentFormula.exMany (A.arity + k) φ) := by
          intro k
          induction k with
          | zero =>
            intro φ ψ hψ
            have h0 : φ = ψ := by
              have := hψ id (fun _ ↦ rfl)
              simpa [CoherentFormula.relabel_id] using this
            subst h0; exact .refl _
          | succ k ih =>
            intro φ ψ hψ
            simp only [CoherentFormula.exMany_succ]
            exact ih (.ex φ) (.ex ψ) fun ρ hρ ↦ by
              rw [CoherentFormula.relabel_ex]
              congr 1
              refine hψ _ fun i ↦ ?_
              refine Fin.lastCases ?_ (fun j ↦ ?_) i
              · simp [Fin.snoc_last]; omega
              · simp [Fin.snoc_castSucc, hρ j]
        refine .trans hstep (hcast B.arity θ _ fun ρ hρ ↦ ?_)
        simp only [θ, relabel_and, CoherentFormula.relabel_relabel]
        congr 1
        · congr 1; funext i; apply Fin.ext
          refine Fin.addCases (fun a ↦ by simp [hρ, ρ₁]) (fun b ↦ by simp [hρ, ρ₁]) i
        · congr 1; funext i; apply Fin.ext
          refine Fin.addCases (fun a ↦ by simp [hρ, ρ₂])
            (fun b ↦ by simp [hρ, ρ₂]; omega) i
      · dsimp only [binProdObj]
        refine CoherentProvable.bigAnd_intro fun idx ↦ Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
        · have hs := single_valued_relabel' r₁.2
            (Fin.castAdd (A.arity + B.arity) ∘ Fin.castAdd (A.arity + B.arity))
            (fun i ↦ Fin.castAdd (A.arity + B.arity)
              (Fin.natAdd s.pt.arity (Fin.castAdd B.arity i)))
            (fun i ↦ Fin.natAdd (s.pt.arity + (A.arity + B.arity)) (Fin.castAdd B.arity i))
          refine .trans (.and_intro ?_ ?_) (.trans hs (CoherentProvable.bigAnd_elim _ a))
          · refine .trans (.and_elim_left _ _) ?_
            simp only [θ, relabel_and, CoherentFormula.relabel_relabel]
            refine .trans (.and_elim_left _ _) ?_
            convert CoherentProvable.refl _ using 2
            exact CoherentFormula.joinVec_ext (fun _ ↦ by simp [ρ₁]) (fun _ ↦ by simp [ρ₁])
          · refine .trans (.and_elim_right _ _) ?_
            simp only [θ, relabel_and, CoherentFormula.relabel_relabel]
            refine .trans (.and_elim_left _ _) ?_
            convert CoherentProvable.refl _ using 2
            exact CoherentFormula.joinVec_ext (fun _ ↦ by simp [ρ₁]) (fun _ ↦ by simp [ρ₁])
        · have hs := single_valued_relabel' r₂.2
            (Fin.castAdd (A.arity + B.arity) ∘ Fin.castAdd (A.arity + B.arity))
            (fun i ↦ Fin.castAdd (A.arity + B.arity)
              (Fin.natAdd s.pt.arity (Fin.natAdd A.arity i)))
            (fun i ↦ Fin.natAdd (s.pt.arity + (A.arity + B.arity)) (Fin.natAdd A.arity i))
          refine .trans (.and_intro ?_ ?_) (.trans hs (CoherentProvable.bigAnd_elim _ b))
          · refine .trans (.and_elim_left _ _) ?_
            simp only [θ, relabel_and, CoherentFormula.relabel_relabel]
            refine .trans (.and_elim_right _ _) ?_
            convert CoherentProvable.refl _ using 2
            exact CoherentFormula.joinVec_ext (fun _ ↦ by simp [ρ₂]) (fun _ ↦ by simp [ρ₂])
          · refine .trans (.and_elim_right _ _) ?_
            simp only [θ, relabel_and, CoherentFormula.relabel_relabel]
            refine .trans (.and_elim_right _ _) ?_
            convert CoherentProvable.refl _ using 2
            exact CoherentFormula.joinVec_ext (fun _ ↦ by simp [ρ₂]) (fun _ ↦ by simp [ρ₂])
    exact ⟨θ, hθ⟩
  let lift : ∀ s : BinaryFan A B, s.pt ⟶ binProdObj A B := fun s ↦
    mkHom (liftRep s).1 (liftRep s).2
  have hfst : ∀ s : BinaryFan A B, lift s ≫ binProdFst A B = s.fst := fun s ↦ by
    rw [← mkHom_repOf s.fst]
    dsimp [lift]
    rw [binProdFst_def, termTupleHom_def, mkHom_comp, mkHom_eq_iff]
    refine IsFunctional.equiv_of_provable
      (isFunctional_compFormula (liftRep s).2
        (isFunctional_termTupleFormula _ (.and_elim_left _ _)))
      (repOf s.fst).2 ?_
    dsimp only [liftRep]
    refine CoherentProvable.exMany_elim ?_
    simp only [relabel_and, CoherentFormula.relabel_relabel]
    refine .trans (.and_intro ?_ (.trans (.and_elim_left _ _) (.and_elim_left _ _)))
      (eqVec_relabel_congr _ (Fin.castAdd (A.arity + B.arity)) (repOf s.fst).1)
    refine CoherentProvable.bigAnd_intro fun idx ↦ Fin.addCases (fun z ↦ ?_) (fun a ↦ ?_) idx
    · simp only [Function.comp_apply, CoherentFormula.joinVec_castAdd]
      exact CoherentProvable.eq_refl' _ _
    · simp only [Function.comp_apply, CoherentFormula.joinVec_natAdd]
      refine .trans (.and_elim_right _ _) ?_
      simp only [termTupleFormula_def, relabel_and, relabel_eqVec, Term.relabel]
      refine .trans (.and_elim_right _ _) ?_
      simpa [eqVec_def, CoherentFormula.joinVec_castAdd, CoherentFormula.joinVec_natAdd] using
        CoherentProvable.bigAnd_elim (T := T)
          (fun a' : Fin A.arity ↦ CoherentFormula.eq
            (.var (Fin.natAdd (s.pt.arity + A.arity) (Fin.castAdd B.arity a')))
            (.var (Fin.castAdd (A.arity + B.arity) (Fin.natAdd s.pt.arity a')))) a
  have hsnd : ∀ s : BinaryFan A B, lift s ≫ binProdSnd A B = s.snd := fun s ↦ by
    rw [← mkHom_repOf s.snd]
    dsimp [lift]
    rw [binProdSnd_def, termTupleHom_def, mkHom_comp, mkHom_eq_iff]
    refine IsFunctional.equiv_of_provable
      (isFunctional_compFormula (liftRep s).2
        (isFunctional_termTupleFormula _ (.and_elim_right _ _)))
      (repOf s.snd).2 ?_
    dsimp only [liftRep]
    refine CoherentProvable.exMany_elim ?_
    simp only [relabel_and, CoherentFormula.relabel_relabel]
    refine .trans (.and_intro ?_ (.trans (.and_elim_left _ _) (.and_elim_right _ _)))
      (eqVec_relabel_congr _ (Fin.castAdd (A.arity + B.arity)) (repOf s.snd).1)
    refine CoherentProvable.bigAnd_intro fun idx ↦ Fin.addCases (fun z ↦ ?_) (fun b ↦ ?_) idx
    · simp only [Function.comp_apply, CoherentFormula.joinVec_castAdd]
      exact CoherentProvable.eq_refl' _ _
    · simp only [Function.comp_apply, CoherentFormula.joinVec_natAdd]
      refine .trans (.and_elim_right _ _) ?_
      simp only [termTupleFormula_def, relabel_and, relabel_eqVec, Term.relabel]
      refine .trans (.and_elim_right _ _) ?_
      simpa [eqVec_def, CoherentFormula.joinVec_castAdd, CoherentFormula.joinVec_natAdd] using
        CoherentProvable.bigAnd_elim (T := T)
          (fun b' : Fin B.arity ↦ CoherentFormula.eq
            (.var (Fin.natAdd (s.pt.arity + B.arity) (Fin.natAdd A.arity b')))
            (.var (Fin.castAdd (A.arity + B.arity) (Fin.natAdd s.pt.arity b')))) b
  refine BinaryFan.IsLimit.mk (binProdFan A B)
    (fun {Z} f g ↦ lift (BinaryFan.mk f g))
    (fun {Z} f g ↦ hfst (BinaryFan.mk f g))
    (fun {Z} f g ↦ hsnd (BinaryFan.mk f g))
    fun {Z} f g m hm₁ hm₂ ↦ ?_
  let s : BinaryFan A B := BinaryFan.mk f g
  induction m using Quotient.inductionOn with
  | h rm =>
    change mkHom rm.1 rm.2 = lift s
    dsimp [lift]
    rw [mkHom_eq_iff]
    refine IsFunctional.equiv_of_provable rm.2 (liftRep s).2 ?_
    dsimp only [liftRep]
    have hm₁' : mkHom rm.1 rm.2 ≫ binProdFst A B = mkHom (repOf s.fst).1 (repOf s.fst).2 := by
      rw [mkHom_repOf]; exact hm₁
    have hm₂' : mkHom rm.1 rm.2 ≫ binProdSnd A B = mkHom (repOf s.snd).1 (repOf s.snd).2 := by
      rw [mkHom_repOf]; exact hm₂
    rw [binProdFst_def, termTupleHom_def, mkHom_comp, mkHom_eq_iff] at hm₁'
    rw [binProdSnd_def, termTupleHom_def, mkHom_comp, mkHom_eq_iff] at hm₂'
    refine .and_intro ?_ ?_
    · have h1 := CoherentProvable.relabel
        (CoherentFormula.joinVec (Fin.castAdd (A.arity + B.arity))
          (Fin.natAdd Z.arity ∘ Fin.castAdd B.arity)) hm₁'.1
      refine .trans ?_ h1
      rw [compFormula_def, relabel_exMany]
      refine .trans ?_ (exMany_intro_relabel (T := T) (Fin.natAdd Z.arity) _)
      simp only [termTupleFormula_def, relabel_and, CoherentFormula.relabel_relabel, relabel_eqVec,
        Term.relabel]
      have hid : CoherentFormula.joinVec id (Fin.natAdd Z.arity) ∘
            CoherentFormula.joinVec
              (Fin.castAdd (A.arity + B.arity) ∘
                CoherentFormula.joinVec (Fin.castAdd (A.arity + B.arity))
                  (Fin.natAdd Z.arity ∘ Fin.castAdd B.arity))
              (Fin.natAdd (Z.arity + (A.arity + B.arity))) ∘
            CoherentFormula.joinVec (Fin.castAdd (A.arity + B.arity) ∘ Fin.castAdd A.arity)
              (Fin.natAdd (Z.arity + A.arity)) = id :=
        CoherentFormula.joinVec_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
      dsimp only [binProdFan, BinaryFan.mk_pt, binProdObj_arity]
      rw [hid, CoherentFormula.relabel_id]
      refine .and_intro (.refl _) (.and_intro ?_ (CoherentProvable.bigAnd_intro fun a ↦ ?_))
      · have hdc := rm.2.dom_cod
        dsimp only [binProdFan, BinaryFan.mk, binProdObj] at hdc
        simp only [relabel_and, CoherentFormula.relabel_relabel] at hdc
        refine .trans hdc (.trans (.and_elim_right _ _) (.and_mono ?_ ?_))
        · convert CoherentProvable.refl _ using 2
          exact funext fun _ ↦ by simp
        · convert CoherentProvable.refl _ using 2
          exact funext fun _ ↦ by simp
      · simp only [Function.comp_apply, Term.relabel, CoherentFormula.joinVec_castAdd,
          CoherentFormula.joinVec_natAdd, id_eq]
        exact CoherentProvable.eq_refl' _ _
    · have h2 := CoherentProvable.relabel
        (CoherentFormula.joinVec (Fin.castAdd (A.arity + B.arity))
          (Fin.natAdd Z.arity ∘ Fin.natAdd A.arity)) hm₂'.1
      refine .trans ?_ h2
      rw [compFormula_def, relabel_exMany]
      refine .trans ?_ (exMany_intro_relabel (T := T) (Fin.natAdd Z.arity) _)
      simp only [termTupleFormula_def, relabel_and, CoherentFormula.relabel_relabel, relabel_eqVec,
        Term.relabel]
      have hid : CoherentFormula.joinVec id (Fin.natAdd Z.arity) ∘
            CoherentFormula.joinVec
              (Fin.castAdd (A.arity + B.arity) ∘
                CoherentFormula.joinVec (Fin.castAdd (A.arity + B.arity))
                  (Fin.natAdd Z.arity ∘ Fin.natAdd A.arity))
              (Fin.natAdd (Z.arity + (A.arity + B.arity))) ∘
            CoherentFormula.joinVec (Fin.castAdd (A.arity + B.arity) ∘ Fin.castAdd B.arity)
              (Fin.natAdd (Z.arity + B.arity)) = id :=
        CoherentFormula.joinVec_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
      dsimp only [binProdFan, BinaryFan.mk_pt, binProdObj_arity]
      rw [hid, CoherentFormula.relabel_id]
      refine .and_intro (.refl _) (.and_intro ?_ (CoherentProvable.bigAnd_intro fun b ↦ ?_))
      · have hdc := rm.2.dom_cod
        dsimp only [binProdFan, BinaryFan.mk, binProdObj] at hdc
        simp only [relabel_and, CoherentFormula.relabel_relabel] at hdc
        refine .trans hdc (.trans (.and_elim_right _ _) (.and_mono ?_ ?_))
        · convert CoherentProvable.refl _ using 2
          exact funext fun _ ↦ by simp
        · convert CoherentProvable.refl _ using 2
          exact funext fun _ ↦ by simp
      · simp only [Function.comp_apply, Term.relabel, CoherentFormula.joinVec_castAdd,
          CoherentFormula.joinVec_natAdd, id_eq]
        exact CoherentProvable.eq_refl' _ _

instance instHasBinaryProducts : HasBinaryProducts (SyntacticCoherentCat T) :=
  have : ∀ A B : SyntacticCoherentCat T, HasLimit (pair A B) := fun A B ↦
    ⟨⟨⟨binProdFan A B, isLimitBinProdFan A B⟩⟩⟩
  hasBinaryProducts_of_hasLimit_pair _

/-- Canonical equalizer formula `∃ y, θ₁(x, y) ∧ θ₂(x, y)` for two morphisms `A ⟶ B`. -/
@[expose] def eqHomFormula {A B : SyntacticCoherentCat T}
    (θ₁ θ₂ : CoherentFormula L (A.arity + B.arity)) : CoherentFormula L A.arity :=
  CoherentFormula.exMany B.arity (.and θ₁ θ₂)

lemma eqHomFormula_def {A B : SyntacticCoherentCat T}
    (θ₁ θ₂ : CoherentFormula L (A.arity + B.arity)) :
    eqHomFormula θ₁ θ₂ = CoherentFormula.exMany B.arity (.and θ₁ θ₂) := rfl

lemma eqHomFormula_le_dom {A B : SyntacticCoherentCat T}
    {θ₁ θ₂ : CoherentFormula L (A.arity + B.arity)}
    (h₁ : IsFunctional T A.formula B.formula θ₁) :
    CoherentProvable T (eqHomFormula θ₁ θ₂) A.formula :=
  CoherentProvable.exMany_elim
    (.trans (.and_elim_left _ _) (.trans h₁.dom_cod (.and_elim_left _ _)))

/-- Canonical equalizer fork for any parallel pair `f g : A ⟶ B` in `SyntacticCoherentCat T`. -/
@[expose] noncomputable def eqHomFork {A B : SyntacticCoherentCat T} (f g : A ⟶ B) : Fork f g :=
  let r₁ : FunctionalRep T A B := Quot.out f
  let r₂ : FunctionalRep T A B := Quot.out g
  Fork.ofι (inclHom (T := T) (eqHomFormula_le_dom (θ₂ := r₂.1) r₁.2)) (by
    have h1out : mkHom r₁.1 r₁.2 = f := Quotient.out_eq f
    have h2out : mkHom r₂.1 r₂.2 = g := Quotient.out_eq g
    rw [← h1out, ← h2out, inclHom_def, termTupleHom_def, mkHom_comp, mkHom_comp, mkHom_eq_iff]
    have hL := compFormula_termTuple_left (T := T) (φ := eqHomFormula r₁.1 r₂.1) Term.var r₁.1
    have hR := compFormula_termTuple_left (T := T) (φ := eqHomFormula r₁.1 r₂.1) Term.var r₂.1
    have hvar : CoherentFormula.joinVec
        (fun i : Fin A.arity ↦ (Term.var i : L.Term (Fin A.arity)).relabel (Fin.castAdd B.arity))
        (fun j : Fin B.arity ↦ .var (Fin.natAdd A.arity j)) = Term.var :=
      CoherentFormula.joinVec_ext (fun _ ↦ by simp [Term.relabel]) (fun _ ↦ by simp)
    rw [hvar, CoherentFormula.subst_var] at hL hR
    refine ⟨.trans hL.1 (.trans ?_ hR.2), .trans hR.1 (.trans ?_ hL.2)⟩
    · refine .and_intro (.and_elim_left _ _) ?_
      rw [eqHomFormula_def, relabel_exMany]
      refine .trans (CoherentProvable.exMany_frobenius _ _) (CoherentProvable.exMany_elim ?_)
      have hsv := single_valued_relabel' r₁.2
        (Fin.castAdd B.arity ∘ Fin.castAdd B.arity)
        (Fin.natAdd (A.arity + B.arity))
        (Fin.castAdd B.arity ∘ Fin.natAdd A.arity)
      have heq : CoherentProvable T
          (.and (.and (r₁.1.relabel (CoherentFormula.joinVec
              (Fin.castAdd B.arity ∘ Fin.castAdd B.arity) (Fin.natAdd (A.arity + B.arity))))
            (r₂.1.relabel (CoherentFormula.joinVec
              (Fin.castAdd B.arity ∘ Fin.castAdd B.arity) (Fin.natAdd (A.arity + B.arity)))))
            (r₁.1.relabel (Fin.castAdd B.arity)))
          (eqVec (fun j ↦ .var (Fin.natAdd (A.arity + B.arity) j))
            (fun j ↦ .var (Fin.castAdd B.arity (Fin.natAdd A.arity j)))) := by
        refine .trans (.and_intro (.trans (.and_elim_left _ _) (.and_elim_left _ _)) ?_) hsv
        refine .trans (.and_elim_right _ _) ?_
        convert CoherentProvable.refl _ using 2
        exact CoherentFormula.joinVec_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
      refine .trans (.and_intro ?_ (.trans (.and_elim_left _ _) (.and_elim_right _ _)))
        (eqVec_relabel_congr
          (CoherentFormula.joinVec (Fin.castAdd B.arity ∘ Fin.castAdd B.arity)
            (Fin.natAdd (A.arity + B.arity)))
          (Fin.castAdd B.arity) r₂.1)
      refine CoherentProvable.bigAnd_intro fun idx ↦ Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
      · simp only [Function.comp_apply, CoherentFormula.joinVec_castAdd]
        exact CoherentProvable.eq_refl' _ _
      · simp only [CoherentFormula.joinVec_natAdd]
        exact .trans heq (CoherentProvable.bigAnd_elim _ b)
    · refine .and_intro (.and_elim_left _ _) ?_
      rw [eqHomFormula_def, relabel_exMany]
      refine .trans (CoherentProvable.exMany_frobenius _ _) (CoherentProvable.exMany_elim ?_)
      have hsv := single_valued_relabel' r₂.2
        (Fin.castAdd B.arity ∘ Fin.castAdd B.arity)
        (Fin.natAdd (A.arity + B.arity))
        (Fin.castAdd B.arity ∘ Fin.natAdd A.arity)
      have heq : CoherentProvable T
          (.and (.and (r₁.1.relabel (CoherentFormula.joinVec
              (Fin.castAdd B.arity ∘ Fin.castAdd B.arity) (Fin.natAdd (A.arity + B.arity))))
            (r₂.1.relabel (CoherentFormula.joinVec
              (Fin.castAdd B.arity ∘ Fin.castAdd B.arity) (Fin.natAdd (A.arity + B.arity)))))
            (r₂.1.relabel (Fin.castAdd B.arity)))
          (eqVec (fun j ↦ .var (Fin.natAdd (A.arity + B.arity) j))
            (fun j ↦ .var (Fin.castAdd B.arity (Fin.natAdd A.arity j)))) := by
        refine .trans (.and_intro (.trans (.and_elim_left _ _) (.and_elim_right _ _)) ?_) hsv
        refine .trans (.and_elim_right _ _) ?_
        convert CoherentProvable.refl _ using 2
        exact CoherentFormula.joinVec_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
      refine .trans (.and_intro ?_ (.trans (.and_elim_left _ _) (.and_elim_left _ _)))
        (eqVec_relabel_congr
          (CoherentFormula.joinVec (Fin.castAdd B.arity ∘ Fin.castAdd B.arity)
            (Fin.natAdd (A.arity + B.arity)))
          (Fin.castAdd B.arity) r₁.1)
      refine CoherentProvable.bigAnd_intro fun idx ↦ Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
      · simp only [Function.comp_apply, CoherentFormula.joinVec_castAdd]
        exact CoherentProvable.eq_refl' _ _
      · simp only [CoherentFormula.joinVec_natAdd]
        exact .trans heq (CoherentProvable.bigAnd_elim _ b))

/-- `eqHomFork f g` is a limiting equalizer fork in `SyntacticCoherentCat T`. -/
noncomputable def isLimitEqHomFork {A B : SyntacticCoherentCat T} (f g : A ⟶ B) :
    IsLimit (eqHomFork f g) := by
  let r₁ : FunctionalRep T A B := Quot.out f
  let r₂ : FunctionalRep T A B := Quot.out g
  have h1out : mkHom r₁.1 r₁.2 = f := Quotient.out_eq f
  have h2out : mkHom r₂.1 r₂.2 = g := Quotient.out_eq g
  have hfac : ∀ s : Fork f g,
      CoherentProvable T (Quot.out s.ι).1
        ((eqHomFormula r₁.1 r₂.1).relabel (Fin.natAdd s.pt.arity)) := fun s ↦ by
    let r : FunctionalRep T s.pt A := Quot.out s.ι
    have hrout : mkHom r.1 r.2 = s.ι := Quotient.out_eq s.ι
    have hs : mkHom r.1 r.2 ≫ mkHom r₁.1 r₁.2 = mkHom r.1 r.2 ≫ mkHom r₂.1 r₂.2 := by
      rw [hrout, h1out, h2out]; exact s.condition
    rw [mkHom_comp, mkHom_comp, mkHom_eq_iff] at hs
    have htot := CoherentProvable.relabel (Fin.natAdd s.pt.arity) r₁.2.total
    rw [relabel_exMany] at htot
    rw [eqHomFormula_def, relabel_exMany]
    refine .trans (.and_intro (.refl r.1) (.trans (.trans r.2.dom_cod (.and_elim_right _ _)) htot))
      (.trans (CoherentProvable.exMany_frobenius_right r.1 _) (CoherentProvable.exMany_mono ?_))
    refine .and_intro (.and_elim_right _ _) ?_
    have hcomp1 : CoherentProvable T
        (.and (r.1.relabel (Fin.castAdd B.arity))
          (r₁.1.relabel (CoherentFormula.joinVec (Fin.castAdd B.arity ∘ Fin.natAdd s.pt.arity)
            (Fin.natAdd (s.pt.arity + A.arity)))))
        ((compFormula r.1 r₁.1).relabel (CoherentFormula.joinVec
          (Fin.castAdd B.arity ∘ Fin.castAdd A.arity) (Fin.natAdd (s.pt.arity + A.arity)))) := by
      rw [compFormula_def, relabel_exMany]
      refine .trans ?_ (exMany_intro_relabel (T := T)
        (Fin.castAdd B.arity ∘ Fin.natAdd s.pt.arity) _)
      simp only [relabel_and, CoherentFormula.relabel_relabel]
      refine .and_mono ?_ ?_
      · convert CoherentProvable.refl _ using 2
        exact CoherentFormula.joinVec_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
      · convert CoherentProvable.refl _ using 2
        exact CoherentFormula.joinVec_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
    have hcomp2 := CoherentProvable.relabel
      (CoherentFormula.joinVec (Fin.castAdd B.arity ∘ Fin.castAdd A.arity)
        (Fin.natAdd (s.pt.arity + A.arity))) hs.1
    refine .trans (.and_intro (.and_elim_left _ _) (.trans hcomp1 hcomp2)) ?_
    rw [compFormula_def, relabel_exMany]
    refine .trans (CoherentProvable.exMany_frobenius_right _ _) (CoherentProvable.exMany_elim ?_)
    simp only [relabel_and, CoherentFormula.relabel_relabel]
    have hρL : CoherentFormula.joinVec
          (Fin.castAdd A.arity ∘
            CoherentFormula.joinVec (Fin.castAdd B.arity ∘ Fin.castAdd A.arity)
              (Fin.natAdd (s.pt.arity + A.arity)))
          (Fin.natAdd (s.pt.arity + A.arity + B.arity)) ∘
        CoherentFormula.joinVec (Fin.castAdd A.arity ∘ Fin.castAdd B.arity)
          (Fin.natAdd (s.pt.arity + B.arity)) =
        CoherentFormula.joinVec
          (Fin.castAdd A.arity ∘ Fin.castAdd B.arity ∘ Fin.castAdd A.arity)
          (Fin.natAdd (s.pt.arity + A.arity + B.arity)) :=
      CoherentFormula.joinVec_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
    have hρR : CoherentFormula.joinVec
          (Fin.castAdd A.arity ∘
            CoherentFormula.joinVec (Fin.castAdd B.arity ∘ Fin.castAdd A.arity)
              (Fin.natAdd (s.pt.arity + A.arity)))
          (Fin.natAdd (s.pt.arity + A.arity + B.arity)) ∘
        CoherentFormula.joinVec (Fin.natAdd (s.pt.arity + B.arity))
          (Fin.castAdd A.arity ∘ Fin.natAdd s.pt.arity) =
        CoherentFormula.joinVec (Fin.natAdd (s.pt.arity + A.arity + B.arity))
          (Fin.castAdd A.arity ∘ Fin.natAdd (s.pt.arity + A.arity)) :=
      CoherentFormula.joinVec_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
    rw [hρL, hρR]
    have hsv := single_valued_relabel' r.2
      (Fin.castAdd A.arity ∘ Fin.castAdd B.arity ∘ Fin.castAdd A.arity)
      (Fin.natAdd ((s.pt.arity + A.arity) + B.arity))
      (Fin.castAdd A.arity ∘ Fin.castAdd B.arity ∘ Fin.natAdd s.pt.arity)
    have heq : CoherentProvable T
        (.and (r.1.relabel (Fin.castAdd A.arity ∘ Fin.castAdd B.arity))
          (.and (r.1.relabel (CoherentFormula.joinVec
              (Fin.castAdd A.arity ∘ Fin.castAdd B.arity ∘ Fin.castAdd A.arity)
              (Fin.natAdd (s.pt.arity + A.arity + B.arity))))
            (r₂.1.relabel (CoherentFormula.joinVec
              (Fin.natAdd (s.pt.arity + A.arity + B.arity))
              (Fin.castAdd A.arity ∘ Fin.natAdd (s.pt.arity + A.arity))))))
        (eqVec (fun a ↦ .var (Fin.natAdd (s.pt.arity + A.arity + B.arity) a))
          (fun a ↦ .var (Fin.castAdd A.arity
            (Fin.castAdd B.arity (Fin.natAdd s.pt.arity a))))) := by
      refine .trans (.and_intro (.trans (.and_elim_right _ _) (.and_elim_left _ _)) ?_) hsv
      refine .trans (.and_elim_left _ _) ?_
      convert CoherentProvable.refl _ using 2
      exact CoherentFormula.joinVec_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
    rw [← CoherentFormula.relabel_def, CoherentFormula.relabel_relabel]
    refine .trans (.and_intro ?_ (.trans (.and_elim_right _ _) (.and_elim_right _ _)))
      (eqVec_relabel_congr
        (CoherentFormula.joinVec (Fin.natAdd (s.pt.arity + A.arity + B.arity))
          (Fin.castAdd A.arity ∘ Fin.natAdd (s.pt.arity + A.arity)))
        (Fin.castAdd A.arity ∘ CoherentFormula.joinVec
          (Fin.castAdd B.arity ∘ Fin.natAdd s.pt.arity) (Fin.natAdd (s.pt.arity + A.arity))) r₂.1)
    refine CoherentProvable.bigAnd_intro fun idx ↦ Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
    · simp only [Function.comp_apply, CoherentFormula.joinVec_castAdd]
      exact .trans heq (CoherentProvable.bigAnd_elim _ a)
    · simp only [Function.comp_apply, CoherentFormula.joinVec_natAdd]
      exact CoherentProvable.eq_refl' _ _
  let lift : ∀ s : Fork f g, s.pt ⟶ (eqHomFork f g).pt := fun s ↦
    mkHom (Quot.out s.ι).1
      ⟨.and_intro (.trans (Quot.out s.ι).2.dom_cod (.and_elim_left _ _)) (hfac s),
        (Quot.out s.ι).2.total, (Quot.out s.ι).2.single_valued⟩
  have hlift : ∀ s : Fork f g, lift s ≫ (eqHomFork f g).ι = s.ι := fun s ↦ by
    exact (comp_inclHom (T := T) (θ := (Quot.out s.ι).1)
      (h := eqHomFormula_le_dom (θ₂ := r₂.1) r₁.2) _).trans (Quotient.out_eq s.ι)
  have : Mono (eqHomFork f g).ι := by
    have hι : (eqHomFork f g).ι = inclHom (T := T) (eqHomFormula_le_dom (θ₂ := r₂.1) r₁.2) := rfl
    rw [hι]
    exact mono_inclHom _
  refine Fork.IsLimit.mk (eqHomFork f g) lift hlift fun s m hm ↦ ?_
  apply (cancel_mono (eqHomFork f g).ι).mp
  exact hm.trans (hlift s).symm

instance instHasEqualizers : HasEqualizers (SyntacticCoherentCat T) :=
  have : ∀ {A B : SyntacticCoherentCat T} (f g : A ⟶ B), HasLimit (parallelPair f g) := fun f g ↦
    ⟨⟨⟨eqHomFork f g, isLimitEqHomFork f g⟩⟩⟩
  hasEqualizers_of_hasLimit_parallelPair _

instance instHasFiniteProducts : HasFiniteProducts (SyntacticCoherentCat T) :=
  hasFiniteProducts_of_has_binary_and_terminal

instance instHasFiniteLimits : HasFiniteLimits (SyntacticCoherentCat T) :=
  hasFiniteLimits_of_hasEqualizers_and_finite_products

theorem subIncl_eq_comp_termHom (T : CoherentTheory L) {n : ℕ} (t₁ t₂ : L.Term (Fin n)) :
    subIncl (T := T) (.eq t₁ t₂) ≫ termHom t₁ = subIncl (T := T) (.eq t₁ t₂) ≫ termHom t₂ := by
  have h1 := termTupleHom_comp (T := T) (φ := .eq t₁ t₂) (ψ := .top) (χ := .top)
    Term.var (fun _ : Fin 1 ↦ t₁) (.top_intro _) (.top_intro _)
  have h2 := termTupleHom_comp (T := T) (φ := .eq t₁ t₂) (ψ := .top) (χ := .top)
    Term.var (fun _ : Fin 1 ↦ t₂) (.top_intro _) (.top_intro _)
  change termTupleHom Term.var _ ≫ termTupleHom (fun _ ↦ t₁) _ =
    termTupleHom Term.var _ ≫ termTupleHom (fun _ ↦ t₂) _
  rw [h1, h2]
  have ht1 : (fun _ : Fin 1 ↦ t₁.subst Term.var) = fun _ ↦ t₁ := funext fun _ ↦ term_subst_var' t₁
  have ht2 : (fun _ : Fin 1 ↦ t₂.subst Term.var) = fun _ ↦ t₂ := funext fun _ ↦ term_subst_var' t₂
  change mkHom (A := ⟨n, .eq t₁ t₂⟩) (B := sortObj)
      (termTupleFormula (.eq t₁ t₂) (fun _ : Fin 1 ↦ t₁.subst Term.var)) _ =
    mkHom (A := ⟨n, .eq t₁ t₂⟩) (B := sortObj)
      (termTupleFormula (.eq t₁ t₂) (fun _ : Fin 1 ↦ t₂.subst Term.var)) _
  rw [mkHom_eq_iff, ht1, ht2]
  constructor
  · refine .and_intro (.and_elim_left _ _) (CoherentProvable.bigAnd_intro fun b ↦ ?_)
    fin_cases b
    refine .trans (.and_intro ?_ (.trans (.and_elim_right _ _)
      (CoherentProvable.bigAnd_elim _ (0 : Fin 1)))) (.eq_trans _ _ _)
    refine .trans (.and_elim_left _ _) ?_
    have heq := CoherentProvable.relabel (Fin.castAdd 1) (CoherentProvable.eq_symm (T := T) t₁ t₂)
    simpa [CoherentFormula.relabel_eq] using heq
  · refine .and_intro (.and_elim_left _ _) (CoherentProvable.bigAnd_intro fun b ↦ ?_)
    fin_cases b
    refine .trans (.and_intro ?_ (.trans (.and_elim_right _ _)
      (CoherentProvable.bigAnd_elim _ (0 : Fin 1)))) (.eq_trans _ _ _)
    refine .trans (.and_elim_left _ _) ?_
    have heq := CoherentProvable.relabel (Fin.castAdd 1)
      (CoherentProvable.refl (T := T) (.eq t₁ t₂))
    simpa [CoherentFormula.relabel_eq] using heq

/-- Canonical equalizer fork witnessing `⟨n, t₁ = t₂⟩` as the equalizer of `termHom t₁` and
`termHom t₂`. -/
abbrev eqFork (T : CoherentTheory L) {n : ℕ} (t₁ t₂ : L.Term (Fin n)) :
    Fork (termHom (T := T) t₁) (termHom (T := T) t₂) :=
  Fork.ofι (subIncl (.eq t₁ t₂)) (subIncl_eq_comp_termHom T t₁ t₂)

private lemma eqFork_factors (T : CoherentTheory L) {n : ℕ} (t₁ t₂ : L.Term (Fin n))
    (s : Fork (termHom (T := T) t₁) (termHom (T := T) t₂)) :
    CoherentProvable T (Quot.out s.ι).1
      ((CoherentFormula.eq t₁ t₂).relabel (Fin.natAdd s.pt.arity)) := by
  let r : FunctionalRep T s.pt (powCtx n) := Quot.out s.ι
  change CoherentProvable T r.1 ((CoherentFormula.eq t₁ t₂).relabel (Fin.natAdd s.pt.arity))
  have hs := s.condition
  have h1out : mkHom r.1 r.2 = s.ι := Quotient.out_eq s.ι
  rw [← h1out] at hs
  change mkHom r.1 r.2 ≫ mkHom (termTupleFormula .top (fun _ ↦ t₁)) _ =
    mkHom r.1 r.2 ≫ mkHom (termTupleFormula .top (fun _ ↦ t₂)) _ at hs
  rw [mkHom_comp, mkHom_comp, mkHom_eq_iff] at hs
  let τ : Fin (s.pt.arity + 1) → L.Term (Fin (s.pt.arity + n)) :=
    CoherentFormula.joinVec (fun a ↦ .var (Fin.castAdd n a))
      (fun _ : Fin 1 ↦ t₁.relabel (Fin.natAdd s.pt.arity))
  have h1s := CoherentProvable.subst τ hs.1
  have hleft : CoherentProvable T r.1
      ((compFormula r.1 (termTupleFormula .top (fun _ : Fin 1 ↦ t₁))).subst τ) := by
    rw [compFormula_def, subst_exMany]
    refine .trans ?_ (CoherentProvable.exMany_intro (T := T)
      (fun j : Fin n ↦ .var (Fin.natAdd s.pt.arity j)) _)
    simp only [termTupleFormula_def, CoherentFormula.subst_and, CoherentFormula.subst_top,
      CoherentFormula.relabel_def, CoherentFormula.subst_subst, subst_eqVec]
    refine .and_intro ?_ (.and_intro (.top_intro _) ?_)
    · have hid : (fun idx : Fin (s.pt.arity + n) ↦
          (((Term.var ∘ CoherentFormula.joinVec (Fin.castAdd n ∘ Fin.castAdd 1)
            (Fin.natAdd (s.pt.arity + 1))) idx).subst
            (CoherentFormula.joinVec (fun a ↦ (τ a).relabel (Fin.castAdd n))
              (fun j ↦ .var (Fin.natAdd (s.pt.arity + n) j)))).subst
            (CoherentFormula.joinVec Term.var fun j ↦ .var (Fin.natAdd s.pt.arity j))) =
          Term.var :=
        CoherentFormula.joinVec_ext (fun _ ↦ by simp [τ, Term.subst])
          (fun _ ↦ by simp [τ, Term.subst])
      rw [hid, CoherentFormula.subst_var]; exact .refl _
    · refine CoherentProvable.bigAnd_intro fun b ↦ ?_
      fin_cases b
      simp only [Term.subst, Function.comp_apply, CoherentFormula.joinVec_castAdd,
        CoherentFormula.joinVec_natAdd, τ]
      have ht1 : (((t₁.relabel (Fin.castAdd 1)).subst
            (Term.var ∘ CoherentFormula.joinVec (Fin.natAdd (s.pt.arity + 1))
              (Fin.castAdd n ∘ Fin.natAdd s.pt.arity))).subst
            (CoherentFormula.joinVec (fun a ↦ (τ a).relabel (Fin.castAdd n))
              (fun j ↦ .var (Fin.natAdd (s.pt.arity + n) j)))).subst
            (CoherentFormula.joinVec Term.var fun j ↦ .var (Fin.natAdd s.pt.arity j)) =
          t₁.relabel (Fin.natAdd s.pt.arity) := by
        rw [term_subst_relabel', term_subst_subst', term_subst_subst']
        simpa [Term.subst, Function.comp_def] using
          (term_relabel_eq_subst' (Fin.natAdd s.pt.arity) t₁).symm
      have ht2 : ((t₁.relabel (Fin.natAdd s.pt.arity)).relabel (Fin.castAdd n)).subst
            (CoherentFormula.joinVec Term.var fun j ↦ .var (Fin.natAdd s.pt.arity j)) =
          t₁.relabel (Fin.natAdd s.pt.arity) := by
        rw [term_subst_relabel']
        have hv : (CoherentFormula.joinVec (Term.var : Fin (s.pt.arity + n) → L.Term _)
            fun j ↦ .var (Fin.natAdd s.pt.arity j)) ∘ Fin.castAdd n = Term.var :=
          funext fun _ ↦ by simp
        rw [hv, term_subst_var']
      rw [ht1, ht2]; exact CoherentProvable.eq_refl' _ _
  refine .trans (.and_intro (.refl r.1) (.trans hleft h1s)) ?_
  rw [compFormula_def, subst_exMany]
  refine .trans (CoherentProvable.exMany_frobenius_right r.1 _) (CoherentProvable.exMany_elim ?_)
  have ht2_eq : CoherentProvable T
      (eqVec (fun j ↦ (.var (Fin.natAdd (s.pt.arity + n) j) : L.Term _))
        (fun j ↦ .var (Fin.castAdd n (Fin.natAdd s.pt.arity j))))
      (CoherentFormula.eq (t₂.relabel (Fin.natAdd (s.pt.arity + n)))
        (t₂.relabel (Fin.castAdd n ∘ Fin.natAdd s.pt.arity))) := by
    have hsc := CoherentProvable.subst_congr (T := T)
      (χ := eqVec (fun j ↦ (.var (Fin.natAdd (s.pt.arity + n) j) : L.Term _))
        (fun j ↦ .var (Fin.castAdd n (Fin.natAdd s.pt.arity j))))
      (CoherentFormula.joinVec (fun j ↦ .var (Fin.natAdd (s.pt.arity + n) j))
        (fun j ↦ .var (Fin.natAdd (s.pt.arity + n) j)))
      (CoherentFormula.joinVec (fun j ↦ .var (Fin.natAdd (s.pt.arity + n) j))
        (fun j ↦ .var (Fin.castAdd n (Fin.natAdd s.pt.arity j))))
      (fun idx ↦ Fin.addCases (fun _ ↦ by
          simp only [CoherentFormula.joinVec_castAdd]; exact CoherentProvable.eq_refl' _ _)
        (fun j ↦ by
          simp only [CoherentFormula.joinVec_natAdd]
          exact CoherentProvable.bigAnd_elim _ j) idx)
      (CoherentFormula.eq (t₂.relabel (Fin.castAdd n)) (t₂.relabel (Fin.natAdd n)))
    have h2 : (CoherentFormula.eq (t₂.relabel (Fin.castAdd n)) (t₂.relabel (Fin.natAdd n))).subst
        (CoherentFormula.joinVec (fun j ↦ .var (Fin.natAdd (s.pt.arity + n) j))
          (fun j ↦ .var (Fin.castAdd n (Fin.natAdd s.pt.arity j)))) =
        CoherentFormula.eq (t₂.relabel (Fin.natAdd (s.pt.arity + n)))
          (t₂.relabel (Fin.castAdd n ∘ Fin.natAdd s.pt.arity)) := by
      simp only [CoherentFormula.subst_eq, term_subst_relabel']
      congr 1
      · simpa [Function.comp_def] using
          (term_relabel_eq_subst' (Fin.natAdd (s.pt.arity + n)) t₂).symm
      · rw [show (CoherentFormula.joinVec (fun j ↦ (Term.var (Fin.natAdd (s.pt.arity + n) j) :
            L.Term _)) (fun j ↦ .var (Fin.castAdd n (Fin.natAdd s.pt.arity j)))) ∘ Fin.natAdd n =
            Term.var ∘ (Fin.castAdd n ∘ Fin.natAdd s.pt.arity) from
            funext fun j ↦ CoherentFormula.joinVec_natAdd _ _ j, ← term_relabel_eq_subst']
    rw [h2] at hsc
    refine .trans (.and_intro (.refl _) ?_) hsc
    simp only [CoherentFormula.subst_eq, term_subst_relabel']
    rw [show (CoherentFormula.joinVec (fun j ↦ (Term.var (Fin.natAdd (s.pt.arity + n) j) :
        L.Term _)) (fun j ↦ .var (Fin.natAdd (s.pt.arity + n) j))) ∘ Fin.castAdd n =
        Term.var ∘ Fin.natAdd (s.pt.arity + n) from
        funext fun j ↦ CoherentFormula.joinVec_castAdd _ _ j,
      show (CoherentFormula.joinVec (fun j ↦ (Term.var (Fin.natAdd (s.pt.arity + n) j) :
        L.Term _)) (fun j ↦ .var (Fin.natAdd (s.pt.arity + n) j))) ∘ Fin.natAdd n =
        Term.var ∘ Fin.natAdd (s.pt.arity + n) from
        funext fun j ↦ CoherentFormula.joinVec_natAdd _ _ j, ← term_relabel_eq_subst']
    exact CoherentProvable.eq_refl' (T := T) _ (t₂.relabel (Fin.natAdd (s.pt.arity + n)))
  have hgoal_eq : (CoherentFormula.relabel (Fin.castAdd (powCtx (T := T) n).arity)
      (CoherentFormula.relabel (Fin.natAdd s.pt.arity) (CoherentFormula.eq t₁ t₂))) =
      CoherentFormula.eq (t₁.relabel (Fin.castAdd n ∘ Fin.natAdd s.pt.arity))
        (t₂.relabel (Fin.castAdd n ∘ Fin.natAdd s.pt.arity)) := by
    rw [CoherentFormula.relabel_relabel, CoherentFormula.relabel_eq]
  rw [hgoal_eq]
  refine .trans (.and_intro ?_ ?_) (.eq_trans _ (t₂.relabel (Fin.natAdd (s.pt.arity + n))) _)
  · refine .trans ?_ (.eq_symm _ _)
    refine .trans (.and_elim_right _ _) ?_
    simp only [termTupleFormula_def, CoherentFormula.subst_and, CoherentFormula.subst_top,
      CoherentFormula.relabel_def, CoherentFormula.subst_subst, subst_eqVec]
    refine .trans (.and_elim_right _ _) (.trans (.and_elim_right _ _) ?_)
    have hbi := CoherentProvable.bigAnd_elim (T := T)
      (fun _ : Fin 1 ↦ CoherentFormula.eq
        ((t₂.relabel (Fin.castAdd 1)).subst
          (Term.var ∘ CoherentFormula.joinVec (Fin.natAdd (s.pt.arity + 1))
            (Fin.castAdd n ∘ Fin.natAdd s.pt.arity)) |>.subst
          (CoherentFormula.joinVec (fun a ↦ (τ a).relabel (Fin.castAdd n))
            (fun j ↦ .var (Fin.natAdd (s.pt.arity + n) j))))
        (((Term.var (Fin.natAdd n 0)).subst
          (Term.var ∘ CoherentFormula.joinVec (Fin.natAdd (s.pt.arity + 1))
            (Fin.castAdd n ∘ Fin.natAdd s.pt.arity))).subst
          (CoherentFormula.joinVec (fun a ↦ (τ a).relabel (Fin.castAdd n))
            (fun j ↦ .var (Fin.natAdd (s.pt.arity + n) j))))) (0 : Fin 1)
    refine .trans hbi ?_
    rw [term_subst_relabel', term_subst_subst']
    simp only [Term.subst, Function.comp_apply, CoherentFormula.joinVec_natAdd,
      CoherentFormula.joinVec_castAdd, Term.relabel_relabel, τ]
    have hl : t₂.subst (fun i ↦ .var (Fin.natAdd (s.pt.arity + n) i)) =
        t₂.relabel (Fin.natAdd (s.pt.arity + n)) :=
      (term_relabel_eq_subst' (Fin.natAdd (s.pt.arity + n)) t₂).symm
    rw [hl]; exact .refl _
  · refine .trans (.trans (.trans (.and_intro ?_ ?_) (single_valued_relabel' r.2
      (Fin.castAdd n ∘ Fin.castAdd n) (Fin.castAdd n ∘ Fin.natAdd s.pt.arity)
      (Fin.natAdd (s.pt.arity + n)))) (eqVec_symm _ _)) ht2_eq
    · refine .trans (.and_elim_left _ _) ?_
      have hrl : Fin.castAdd n = CoherentFormula.joinVec (Fin.castAdd n ∘ Fin.castAdd n)
          (Fin.castAdd n ∘ Fin.natAdd s.pt.arity) :=
        CoherentFormula.joinVec_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
      rw [← hrl]; exact .refl _
    · refine .trans (.and_elim_right _ _) ?_
      simp only [CoherentFormula.subst_and, CoherentFormula.relabel_def,
        CoherentFormula.subst_subst]
      refine .trans (.and_elim_left _ _) ?_
      have hrr : (fun i ↦ ((Term.var ∘ CoherentFormula.joinVec (Fin.castAdd n ∘ Fin.castAdd 1)
            (Fin.natAdd (s.pt.arity + 1))) i).subst
          (CoherentFormula.joinVec (fun a ↦ (τ a).relabel (Fin.castAdd n))
            (fun j ↦ .var (Fin.natAdd (s.pt.arity + n) j)))) =
          Term.var ∘ CoherentFormula.joinVec (Fin.castAdd n ∘ Fin.castAdd n)
            (Fin.natAdd (s.pt.arity + n)) :=
        CoherentFormula.joinVec_ext (fun _ ↦ by simp [τ, Term.subst])
          (fun _ ↦ by simp [τ, Term.subst])
      rw [hrr]; exact .refl _

/-- `eqFork T t₁ t₂` is a limiting equalizer fork in `SyntacticCoherentCat T`. -/
noncomputable def isLimitEqFork (T : CoherentTheory L) {n : ℕ} (t₁ t₂ : L.Term (Fin n)) :
    IsLimit (eqFork T t₁ t₂) :=
  let lift : ∀ s : Fork (termHom (T := T) t₁) (termHom (T := T) t₂),
      s.pt ⟶ ⟨n, .eq t₁ t₂⟩ := fun s ↦
    mkHom (B := ⟨n, .eq t₁ t₂⟩) (Quot.out s.ι).1
      ⟨.and_intro (.trans (Quot.out s.ι).2.dom_cod (.and_elim_left _ _))
        (eqFork_factors T t₁ t₂ s), (Quot.out s.ι).2.total, (Quot.out s.ι).2.single_valued⟩
  have hfac : ∀ s, lift s ≫ subIncl (.eq t₁ t₂) = s.ι := fun s ↦ by
    dsimp [lift]; rw [comp_inclHom]; exact Quotient.out_eq s.ι
  Fork.IsLimit.mk (eqFork T t₁ t₂) lift hfac fun s m hm ↦ by
    apply (cancel_mono (subIncl (.eq t₁ t₂))).mp
    exact hm.trans (hfac s).symm

end SyntacticCoherentCat

end SyntacticFiniteLimits

end PaperLib.Logic.KripkeJoyalGentzenBuchi
