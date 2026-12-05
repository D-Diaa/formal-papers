/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.FiniteModelTheory.GaifmanLocality.NormalForm

import Mathlib.Tactic.FinCases

/-!
# Semantic Gaifman Locality and Separation Witnesses

This module proves the in-structure semantic locality corollary of Gaifman's locality theorem
together with concrete non-vacuity and separation witnesses showing that basic local sentences are
essential in Gaifman normal form:

1. `realize_eq_of_gaifmanBallSubstructure_equiv`: if `φ` is an `L`-formula of quantifier rank at
   most `ν` over a finite relational language `L`, `r := gaifmanRadius ν = (7^ν - 1)/2`, and two
   `k`-tuples `a, b : Fin k → M` admit an `L`-isomorphism between their `r`-neighborhood
   substructures `gaifmanBallSubstructure L M a r ≃[L] gaifmanBallSubstructure L M b r` sending
   `a i ↦ b i`, then `Formula.Realize φ a ↔ Formula.Realize φ b`.
2. `not_exists_localBoolComb_equiv_unaryWitnessFormula`: over a single unary predicate signature
   `unaryLanguage`, `∃ y, P y` witnesses non-vacuity of Gaifman normal form on a `2`-element
   structure (`unaryWitness_true_on_structOne`) and separates it from every Boolean combination
   of `r`-local formulas around `x₀` alone (`unaryStructOne_iff_unaryStructTwo_local`).

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.FirstOrder.Language.realize_eq_of_gaifmanBallSubstructure_equiv`.
* `PaperLib.FirstOrder.Language.UnarySymbol`, `PaperLib.FirstOrder.Language.unaryLanguage`,
  `PaperLib.FirstOrder.Language.unaryRels`, `PaperLib.FirstOrder.Language.unaryWitnessFormula`,
  `PaperLib.FirstOrder.Language.unaryStructOne`, `PaperLib.FirstOrder.Language.unaryStructTwo`,
  `PaperLib.FirstOrder.Language.unaryWitness_true_on_structOne`,
  `PaperLib.FirstOrder.Language.unaryStructOne_iff_unaryStructTwo_local`,
  `PaperLib.FirstOrder.Language.not_exists_localBoolComb_equiv_unaryWitnessFormula`.

## References

* H. Gaifman (1982), *On local and non-local properties*, in
  *Proceedings of the Herbrand Symposium*, Studies in Logic and the Foundations of Mathematics
  **107**, North-Holland, pp. 105–135, `doi:10.1016/s0049-237x(08)71879-2`.
* L. Libkin (2004), *Elements of Finite Model Theory*, Springer-Verlag, Berlin,
  `doi:10.1007/978-3-662-07003-1`, Chapter 4 (Theorem 4.22).
-/

public section

universe u v w

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language

/-! ### In-Structure Semantic Locality -/

section SemanticLocality

private def ballIsoOfCenterEq {L : Language.{u, v}} {M : Type w} [L.Structure M] [L.IsRelational]
    {k s : ℕ} {a b : Fin k → M} (hab : a = b) :
    gaifmanBallSubstructure L M a s ≃[L] gaifmanBallSubstructure L M b s where
  toFun x := ⟨x.1, hab ▸ x.2⟩
  invFun y := ⟨y.1, hab ▸ y.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_fun' {_} f _ := isEmptyElim f
  map_rel' {_} _ _ := Iff.rfl

private def restrictBallIso {L : Language.{u, v}} {M : Type w} [L.Structure M] [L.IsRelational]
    {k r s : ℕ} (hs : s ≤ r) {a b : Fin k → M}
    (e : gaifmanBallSubstructure L M a r ≃[L] gaifmanBallSubstructure L M b r)
    (he : ∀ i : Fin k, (e ⟨a i, apply_mem_gaifmanBallSubstructure L M a r i⟩).1 = b i) :
    gaifmanBallSubstructure L M a s ≃[L] gaifmanBallSubstructure L M b s :=
  let a' : Fin k → gaifmanBallSubstructure L M a r :=
    fun i ↦ ⟨a i, apply_mem_gaifmanBallSubstructure L M a r i⟩
  let b' : Fin k → gaifmanBallSubstructure L M b r :=
    fun i ↦ ⟨b i, apply_mem_gaifmanBallSubstructure L M b r i⟩
  have hcomp : e ∘ a' = b' := by
    ext i
    exact he i
  (((gaifmanBallSubstructureNestedIso L b r s hs).comp (ballIsoOfCenterEq hcomp)).comp
    (Equiv.gaifmanBallSubstructureIso e a' s)).comp
    (gaifmanBallSubstructureNestedIso L a r s hs).symm

private theorem restrictBallIso_apply_center {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [L.IsRelational] {k r s : ℕ} (hs : s ≤ r) {a b : Fin k → M}
    (e : gaifmanBallSubstructure L M a r ≃[L] gaifmanBallSubstructure L M b r)
    (he : ∀ i : Fin k, (e ⟨a i, apply_mem_gaifmanBallSubstructure L M a r i⟩).1 = b i)
    (i : Fin k) :
    (restrictBallIso hs e he ⟨a i, apply_mem_gaifmanBallSubstructure L M a s i⟩).1 = b i := by
  dsimp only [restrictBallIso, Equiv.comp_apply]
  exact he i

/-- **Gaifman Semantic Locality (In-Structure Form)**: over a finite relational language `L`, if
`φ : L.Formula (Fin k)` has quantifier rank at most `ν`, `r = gaifmanRadius ν`, and
`e : B_r(a) ≃[L] B_r(b)` maps `a i ↦ b i` for every `i : Fin k`, then `φ` agrees at `a` and `b`
in `M`. -/
theorem realize_eq_of_gaifmanBallSubstructure_equiv {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [L.IsRelational] [Finite (Σ n, L.Relations n)]
    {k ν : ℕ} (φ : L.Formula (Fin k)) (hν : φ.quantifierRank ≤ ν) (a b : Fin k → M)
    (e : gaifmanBallSubstructure L M a (gaifmanRadius ν) ≃[L]
      gaifmanBallSubstructure L M b (gaifmanRadius ν))
    (he : ∀ i : Fin k,
      (e ⟨a i, apply_mem_gaifmanBallSubstructure L M a (gaifmanRadius ν) i⟩).1 = b i) :
    Formula.Realize φ a ↔ Formula.Realize φ b := by
  have hfin : Fintype (Σ n, L.Relations n) := Fintype.ofFinite _
  let rels : List (Σ n, L.Relations n) := (@Finset.univ _ hfin).toList
  have hrels : ∀ {n : ℕ} (R : L.Relations n), ⟨n, R⟩ ∈ rels :=
    fun R ↦ Finset.mem_toList.mpr (Finset.mem_univ _)
  rw [← realize_gaifmanNormalForm_iff rels hrels φ a,
    ← realize_gaifmanNormalForm_iff rels hrels φ b]
  have hcomb := isBoolComb_gaifmanNormalForm rels φ hν
  generalize gaifmanNormalForm rels φ = χ at hcomb ⊢
  induction hcomb with
  | @atom ψ hatom =>
    rcases hatom with ⟨s, hs, ⟨ψ₀, rfl⟩⟩ | ⟨s, q, σ, _, _, _, _, rfl⟩
    · rw [realize_ballRelativize_formula_iff rels hrels s,
        realize_ballRelativize_formula_iff rels hrels s]
      let es := restrictBallIso hs e he
      let ta : Fin k → gaifmanBallSubstructure L M a s :=
        fun i ↦ ⟨a i, apply_mem_gaifmanBallSubstructure L M a s i⟩
      let tb : Fin k → gaifmanBallSubstructure L M b s :=
        fun i ↦ ⟨b i, apply_mem_gaifmanBallSubstructure L M b s i⟩
      have htb : (⇑es ∘ ta) = tb := by
        ext i
        exact restrictBallIso_apply_center hs e he i
      have hiso := StrongHomClass.realize_boundedFormula es ψ₀ (v := ta) (xs := default)
      simpa [Formula.Realize, htb, Subsingleton.elim (⇑es ∘ (default : Fin 0 → _)) default] using
        hiso.symm
    · simp only [Formula.Realize, BoundedFormula.realize_relabel]
      rw [Subsingleton.elim (Sum.elim a ((default : Fin 0 → M) ∘ Fin.castAdd 0) ∘ Empty.elim)
          (Empty.elim : Empty → M),
        Subsingleton.elim (Sum.elim b ((default : Fin 0 → M) ∘ Fin.castAdd 0) ∘ Empty.elim)
          (Empty.elim : Empty → M)]
  | falsum => simp [Formula.Realize]
  | imp _ _ ih₁ ih₂ =>
    simp only [Formula.Realize, BoundedFormula.realize_imp]
    exact imp_congr ih₁ ih₂

end SemanticLocality

/-! ### Non-Vacuity and Necessity of Basic Local Sentences -/

section Witnesses

/-- Single unary relation symbol used in the non-vacuity and separation witness. -/
inductive UnarySymbol : Type
  | P
  deriving DecidableEq

/-- Finite relational language consisting of a single unary relation symbol `UnarySymbol.P`. -/
@[expose] def unaryLanguage : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 1 => UnarySymbol
    | _ => Empty

instance : unaryLanguage.IsRelational := fun _ ↦ ⟨Empty.elim⟩

/-- Complete enumeration of the relation symbols of `unaryLanguage`. -/
@[expose] def unaryRels : List (Σ n, unaryLanguage.Relations n) :=
  [⟨1, UnarySymbol.P⟩]

/-- Coverage lemma showing `unaryRels` enumerates every relation symbol of `unaryLanguage`. -/
@[simp] theorem mem_unaryRels {n : ℕ} (R : unaryLanguage.Relations n) :
    ⟨n, R⟩ ∈ unaryRels := by
  cases n with
  | zero => exact Empty.elim R
  | succ m =>
    cases m with
    | zero =>
      cases R
      simp [unaryRels]
    | succ _ => exact Empty.elim R

/-- The witness formula `φ(x₀) := ∃ y, P(y)` over `unaryLanguage`. -/
@[expose] def unaryWitnessFormula : unaryLanguage.Formula (Fin 1) :=
  ∃' (BoundedFormula.rel (L := unaryLanguage) (n := 1) (l := 1) UnarySymbol.P
    ![Term.var (Sum.inr 0)])

/-- `unaryWitnessFormula` has quantifier rank `1`. -/
@[simp] theorem quantifierRank_unaryWitnessFormula : unaryWitnessFormula.quantifierRank = 1 := by
  change (BoundedFormula.ex
    (BoundedFormula.rel (L := unaryLanguage) (n := 1) (l := 1) UnarySymbol.P
      ![Term.var (Sum.inr 0)])).quantifierRank = 1
  rw [BoundedFormula.quantifierRank_ex]
  rfl

/-- Two-element structure `M₁ = {0, 1}` over `unaryLanguage` with `P^{M₁} = {1}`. -/
@[expose, instance_reducible] def unaryStructOne : unaryLanguage.Structure (Fin 2) where
  funMap {_} f := Empty.elim f
  RelMap := fun {n} R x ↦
    match n, R with
    | 1, _ => x 0 = 1
    | 0, R => Empty.elim R
    | _ + 2, R => Empty.elim R

/-- One-element structure `M₂ = {0}` over `unaryLanguage` with `P^{M₂} = ∅`. -/
@[expose, instance_reducible] def unaryStructTwo : unaryLanguage.Structure (Fin 1) where
  funMap {_} f := Empty.elim f
  RelMap := fun {_} _ _ ↦ False

private theorem gaifmanGraph_unary_eq_bot {M : Type*} [unaryLanguage.Structure M] :
    gaifmanGraph unaryLanguage M = ⊥ := by
  ext u v
  simp only [SimpleGraph.bot_adj, gaifmanGraph_adj, iff_false]
  rintro ⟨hne, n, R, x, _, ⟨i, hi⟩, ⟨j, hj⟩⟩
  cases n with
  | zero => exact Empty.elim R
  | succ m =>
    cases m with
    | zero =>
      have hij : i = j := Fin.ext (by omega)
      exact hne (hi.symm.trans (hij ▸ hj))
    | succ _ => exact Empty.elim R

private theorem eq_zero_of_mem_gaifmanBallSubstructure_unary {M : Type*}
    [unaryLanguage.Structure M] {x₀ : M} {r : ℕ}
    (u : gaifmanBallSubstructure unaryLanguage M ![x₀] r) : u.1 = x₀ := by
  obtain ⟨i, hi⟩ := mem_gaifmanBallSubstructure_iff.mp u.2
  have hi' : (⊥ : SimpleGraph M).edist x₀ u.1 ≤ r := by
    simpa [gaifmanGraph_unary_eq_bot, Fin.eq_zero i] using hi
  have hreach : (⊥ : SimpleGraph M).Reachable x₀ u.1 :=
    SimpleGraph.edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (WithTop.coe_ne_top) hi')
  suffices h : ∀ y : M, (⊥ : SimpleGraph M).Reachable x₀ y → y = x₀ from h u.1 hreach
  rintro y ⟨p⟩
  cases p with
  | nil => rfl
  | cons hadj _ => exact False.elim hadj

/-- Non-vacuity witness: on `M₁` at `x₀ = 0`, `unaryWitnessFormula`, its Gaifman normal form,
and the radius-`1`, threshold-`1` basic local sentence `∃ z₁, P^{z₁, 1}(z₁)` all hold. -/
theorem unaryWitness_true_on_structOne :
    @Formula.Realize unaryLanguage (Fin 2) unaryStructOne (Fin 1) unaryWitnessFormula ![0] ∧
    @Formula.Realize unaryLanguage (Fin 2) unaryStructOne (Fin 1)
      (gaifmanNormalForm unaryRels unaryWitnessFormula) ![0] ∧
    @Sentence.Realize unaryLanguage (Fin 2) unaryStructOne
      (basicLocalSentence unaryRels 1 1
        (BoundedFormula.rel (L := unaryLanguage) (n := 0) (l := 1) UnarySymbol.P
          ![Term.var (Sum.inl 0)])) := by
  let _ : unaryLanguage.Structure (Fin 2) := unaryStructOne
  have h1 : @Formula.Realize unaryLanguage (Fin 2) unaryStructOne (Fin 1)
      unaryWitnessFormula ![(0 : Fin 2)] := by
    simp only [unaryWitnessFormula, Formula.Realize, BoundedFormula.realize_ex]
    refine ⟨1, ?_⟩
    dsimp only [BoundedFormula.Realize]
    change (Fin.snoc (α := fun _ ↦ Fin 2) (n := 0) default (1 : Fin 2) 0) = 1
    rfl
  refine ⟨h1,
    (@realize_gaifmanNormalForm_iff unaryLanguage (Fin 2) unaryStructOne _ unaryRels
      mem_unaryRels 1 unaryWitnessFormula ![(0 : Fin 2)]).mpr h1, ?_⟩
  rw [@realize_basicLocalSentence_iff unaryLanguage (Fin 2) unaryStructOne unaryRels
    mem_unaryRels 1 1 _]
  refine ⟨fun _ ↦ 1, fun i j hij ↦ absurd hij (by omega), fun i ↦ ?_⟩
  rw [@realize_ballRelativize_formula_iff unaryLanguage (Fin 2) unaryStructOne _ unaryRels
    mem_unaryRels 1 1 _ ![1] ]
  dsimp only [Formula.Realize, BoundedFormula.Realize]
  change (⟨(1 : Fin 2), _⟩ :
    gaifmanBallSubstructure unaryLanguage (Fin 2) ![(1 : Fin 2)] 1).1 = 1
  rfl

/-- Every `r`-local formula in `1` free variable around `0` has the same truth value in `M₁`
(`unaryStructOne`) and in `M₂` (`unaryStructTwo`). -/
theorem unaryStructOne_iff_unaryStructTwo_local (r : ℕ) (ψ : unaryLanguage.Formula (Fin 1)) :
    @Formula.Realize unaryLanguage (Fin 2) unaryStructOne (Fin 1)
        (ballRelativize unaryRels r ψ) ![0] ↔
      @Formula.Realize unaryLanguage (Fin 1) unaryStructTwo (Fin 1)
        (ballRelativize unaryRels r ψ) ![0] := by
  let S1 := unaryStructOne
  let S2 := unaryStructTwo
  rw [@realize_ballRelativize_formula_iff unaryLanguage (Fin 2) S1 _ unaryRels mem_unaryRels
      1 r ψ ![(0 : Fin 2)],
    @realize_ballRelativize_formula_iff unaryLanguage (Fin 1) S2 _ unaryRels mem_unaryRels
      1 r ψ ![(0 : Fin 1)] ]
  let B1 := @gaifmanBallSubstructure unaryLanguage (Fin 2) S1 _ 1 ![(0 : Fin 2)] r
  let B2 := @gaifmanBallSubstructure unaryLanguage (Fin 1) S2 _ 1 ![(0 : Fin 1)] r
  let b1 : B1 :=
    ⟨0, @apply_mem_gaifmanBallSubstructure unaryLanguage (Fin 2) S1 _ 1 ![(0 : Fin 2)] r 0⟩
  let b2 : B2 :=
    ⟨0, @apply_mem_gaifmanBallSubstructure unaryLanguage (Fin 1) S2 _ 1 ![(0 : Fin 1)] r 0⟩
  have hB1 : ∀ u : B1, u = b1 := fun u ↦
    Subtype.ext (@eq_zero_of_mem_gaifmanBallSubstructure_unary (Fin 2) S1 0 r u)
  have hB2 : ∀ v : B2, v = b2 := fun v ↦
    Subtype.ext (@eq_zero_of_mem_gaifmanBallSubstructure_unary (Fin 1) S2 0 r v)
  let e : B1 ≃[unaryLanguage] B2 :=
    { toFun := fun _ ↦ b2
      invFun := fun _ ↦ b1
      left_inv := fun u ↦ (hB1 u).symm
      right_inv := fun v ↦ (hB2 v).symm
      map_fun' := fun {_} f _ ↦ Empty.elim f
      map_rel' := fun {n} R xs ↦ by
        cases n with
        | zero => exact Empty.elim R
        | succ m =>
          cases m with
          | zero =>
            have h01 : (xs 0).1 = 0 :=
              @eq_zero_of_mem_gaifmanBallSubstructure_unary (Fin 2) S1 0 r (xs 0)
            change Structure.RelMap (L := unaryLanguage) (M := B2) R _ ↔
              Structure.RelMap (L := unaryLanguage) (M := B1) R _
            simp only [Structure.RelMap, S1, S2, h01]
            decide
          | succ _ => exact Empty.elim R }
  have htb : (⇑e ∘ fun _ : Fin 1 ↦ b1) = fun _ : Fin 1 ↦ b2 := rfl
  have hiso := StrongHomClass.realize_boundedFormula e ψ (v := fun _ : Fin 1 ↦ b1) (xs := default)
  have hlhs : (fun i : Fin 1 ↦
      ⟨(![(0 : Fin 2)] : Fin 1 → Fin 2) i,
        @apply_mem_gaifmanBallSubstructure unaryLanguage (Fin 2) S1 _ 1 ![(0 : Fin 2)] r i⟩) =
      fun _ ↦ b1 := by
    ext i
    rw [Fin.eq_zero i]
    rfl
  have hrhs : (fun i : Fin 1 ↦
      ⟨(![(0 : Fin 1)] : Fin 1 → Fin 1) i,
        @apply_mem_gaifmanBallSubstructure unaryLanguage (Fin 1) S2 _ 1 ![(0 : Fin 1)] r i⟩) =
      fun _ ↦ b2 := by
    ext i
    rw [Fin.eq_zero i]
    rfl
  rw [hlhs, hrhs]
  simpa [Formula.Realize, htb, Subsingleton.elim (⇑e ∘ (default : Fin 0 → _)) default] using
    hiso.symm

/-- Separation witness: no Boolean combination of `r`-local formulas around `x₀` alone (without
basic local sentences) can be logically equivalent to `unaryWitnessFormula = ∃ y, P y`. -/
theorem not_exists_localBoolComb_equiv_unaryWitnessFormula :
    ¬ ∃ (r : ℕ) (χ : unaryLanguage.Formula (Fin 1)),
        IsBoolComb (IsLocalFormula unaryRels 1 r) χ ∧
        (∀ (M : Type) [unaryLanguage.Structure M] (a : Fin 1 → M),
          Formula.Realize χ a ↔ Formula.Realize unaryWitnessFormula a) := by
  rintro ⟨r, χ, hcomb, hequiv⟩
  have hagree : ∀ φ : unaryLanguage.Formula (Fin 1),
      IsBoolComb (IsLocalFormula unaryRels 1 r) φ →
      (@Formula.Realize unaryLanguage (Fin 2) unaryStructOne (Fin 1) φ ![0] ↔
        @Formula.Realize unaryLanguage (Fin 1) unaryStructTwo (Fin 1) φ ![0]) := by
    intro φ hφ
    induction hφ with
    | atom hp =>
      rcases hp with ⟨ψ, rfl⟩
      exact unaryStructOne_iff_unaryStructTwo_local r ψ
    | falsum => simp [Formula.Realize]
    | imp _ _ ih₁ ih₂ =>
      simp only [Formula.Realize, BoundedFormula.realize_imp]
      exact imp_congr ih₁ ih₂
  have hM1 :
      @Formula.Realize unaryLanguage (Fin 2) unaryStructOne (Fin 1) unaryWitnessFormula ![0] :=
    unaryWitness_true_on_structOne.1
  have hχ1 := (@hequiv (Fin 2) unaryStructOne ![0]).mpr hM1
  have hχ2 := (hagree χ hcomb).mp hχ1
  have hM2 := (@hequiv (Fin 1) unaryStructTwo ![0]).mp hχ2
  let _ : unaryLanguage.Structure (Fin 1) := unaryStructTwo
  simp only [unaryWitnessFormula, Formula.Realize, BoundedFormula.realize_ex] at hM2
  obtain ⟨x, hx⟩ := hM2
  dsimp only [BoundedFormula.Realize] at hx
  exact hx

end Witnesses

end PaperLib.FirstOrder.Language
