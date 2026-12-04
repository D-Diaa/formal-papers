/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.ContextFree.Basic
public import Mathlib.Computability.DFA
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.PresentedGroup

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Group Languages and Anisimov's Inclusion Theorem

This module develops group languages over monoids and symmetric generating alphabets, regularity of
finite-group languages, the connection to decidable word problems, and A. V. Anisimov's
characterization theorem reducing the inclusion `g.language ≤ Language.groupLanguage val` for a
reduced context-free grammar `g` to membership on a finite-height bounded test language
`g.anisimovW1 inv p q`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `Language.groupLanguage`, `Language.wordInv`, `Language.IsSymmVal`: the kernel language of
  words evaluating to `1`, word reversal paired with an alphabet involution `inv`, and symmetric
  group valuations (`val a * val (inv a) = 1`).
- `PresentedGroup.symmRels`: symmetric inverse generator relations on `X ⊕ X`.
- `Language.decidablePredGroupLanguage`, `Language.decidableEqOfSurjectiveGroupLanguage`,
  `Language.groupLanguageDFA`: decidable membership, induced decidable equality, and the
  deterministic finite automaton on state space `G` recognizing `Language.groupLanguage val`.
- `ContextFreeGrammar.anisimovOmega1`, `ContextFreeGrammar.anisimovOmega2`,
  `ContextFreeGrammar.anisimovW1`: bounded-length and pump-conjugate test languages for Anisimov's
  inclusion criterion.
- `Language.parityVal`, `Language.evenBoolVal`, `Language.evenPairGrammar`,
  `Language.freeGroupFin2Val`: concrete valuations and context-free grammars on
  `Multiplicative (ZMod 2)` and `FreeGroup (Fin 2)`.

## Main results

- `Language.nil_mem_groupLanguage`, `Language.append_mem_groupLanguage`,
  `Language.wordInv_wordInv`, `Language.IsSymmVal.val_inv`, `Language.IsSymmVal.inv_mul_val`,
  `Language.IsSymmVal.prod_wordInv`, `Language.IsSymmVal.wordInv_mem_groupLanguage`,
  `PresentedGroup.isSymmVal_of`: closure and anti-homomorphic inversion laws for group languages
  and symmetric presentations.
- `Language.accepts_groupLanguageDFA`, `Language.isRegular_groupLanguage`: exact acceptance of
  `Language.groupLanguageDFA val` and regularity of `Language.groupLanguage val` for finite `G`.
- `ContextFreeGrammar.derives_pump_word`, `ContextFreeGrammar.subset_groupLanguage_iff_anisimovW1`:
  Anisimov's characterization of `g.language ≤ Language.groupLanguage val` via bounded derivations
  and pump-conjugates.
- `Language.witness_finiteGroup_sampleCNFGrammar`,
  `Language.witness_evenPairGrammar_subset_groupLanguage`, `Language.witness_freeGroup_fin2_notMem`:
  positive and negative witnesses on `Multiplicative (ZMod 2)` (with `sampleCNFGrammar` and
  `evenPairGrammar`) and `FreeGroup (Fin 2)`.

## References

* [D. F. Holt, S. Rees, and C. E. Röver, *Groups, languages and automata*][HoltReesRover2017]
  (2017), London Mathematical Society Student Texts 88, doi:10.1017/9781316588246, ISBN
  978-1-107-15235-9.
* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory* (1977), Springer-Verlag, Ch. I & Ch.
  IV, ISBN 3-540-07642-5.
* A. V. Anisimov, *Group languages*, *Kibernetika* (1971), no. 4 (English transl., *Cybernetics*
  (1971)).

## Tags

group language, Anisimov theorem, context-free grammar, regular language, presented group
-/

public section

/-! ### Group languages and symmetric valuations -/

namespace Language

section GroupLanguage

variable {A G : Type*} [Monoid G] (val : A → G)

/-- The group language of words over `A` whose evaluation under `val : A → G` equals `1 : G`. -/
@[expose] def groupLanguage : Language A := { w : List A | (w.map val).prod = 1 }

/-- Unfolded definition of `Language.groupLanguage`. -/
theorem groupLanguage_def : groupLanguage val = { w : List A | (w.map val).prod = 1 } := rfl

/-- Membership characterization for `Language.groupLanguage`. -/
@[simp, grind =]
theorem mem_groupLanguage (w : List A) : w ∈ groupLanguage val ↔ (w.map val).prod = 1 := Iff.rfl

/-- The empty word belongs to `Language.groupLanguage val`. -/
theorem nil_mem_groupLanguage : ([] : List A) ∈ groupLanguage val := by simp [mem_groupLanguage]

/-- `Language.groupLanguage val` is closed under word concatenation. -/
theorem append_mem_groupLanguage {u v : List A}
    (hu : u ∈ groupLanguage val) (hv : v ∈ groupLanguage val) : u ++ v ∈ groupLanguage val := by
  simp only [mem_groupLanguage, List.map_append, List.prod_append] at hu hv ⊢
  rw [hu, hv, one_mul]

end GroupLanguage

section WordInv

variable {A : Type*} (inv : A → A)

/-- Reverses a word `w` and replaces every symbol `a` with `inv a`. -/
@[expose] def wordInv (w : List A) : List A := w.reverse.map inv

/-- Unfolded definition of `Language.wordInv`. -/
theorem wordInv_def (w : List A) : wordInv inv w = w.reverse.map inv := rfl

/-- `Language.wordInv` sends the empty word to the empty word. -/
@[simp] theorem wordInv_nil : wordInv inv [] = [] := rfl

/-- `Language.wordInv` on a singleton word `[a]` equals `[inv a]`. -/
@[simp] theorem wordInv_singleton (a : A) : wordInv inv [a] = [inv a] := rfl

/-- `Language.wordInv` reverses order on word concatenation. -/
@[simp]
theorem wordInv_append (u v : List A) :
    wordInv inv (u ++ v) = wordInv inv v ++ wordInv inv u := by
  simp [wordInv, List.reverse_append, List.map_append]

/-- Applying `Language.wordInv` twice recovers `w` whenever `inv` is an involution. -/
theorem wordInv_wordInv (hinv : Function.Involutive inv) (w : List A) :
    wordInv inv (wordInv inv w) = w := by
  simp [wordInv, List.map_reverse, List.reverse_reverse, List.map_map, hinv.comp_self]

end WordInv

section SymmVal

variable {A G : Type*} [Group G]

/-- A valuation `val : A → G` is symmetric with respect to `inv : A → A` when
`val a * val (inv a) = 1` for every symbol `a : A`. -/
@[expose] def IsSymmVal (val : A → G) (inv : A → A) : Prop :=
  ∀ a : A, val a * val (inv a) = 1

/-- Unfolded definition of `Language.IsSymmVal`. -/
theorem isSymmVal_def (val : A → G) (inv : A → A) :
    IsSymmVal val inv = ∀ a : A, val a * val (inv a) = 1 := rfl

namespace IsSymmVal

variable {val : A → G} {inv : A → A}

/-- In a symmetric valuation, `val (inv a)` equals `(val a)⁻¹`. -/
theorem val_inv (hval : IsSymmVal val inv) (a : A) : val (inv a) = (val a)⁻¹ :=
  eq_inv_of_mul_eq_one_right (hval a)

/-- In a symmetric valuation, `val (inv a) * val a = 1`. -/
theorem inv_mul_val (hval : IsSymmVal val inv) (a : A) : val (inv a) * val a = 1 := by
  rw [hval.val_inv a, inv_mul_cancel]

/-- Word evaluation reverses and inverts under `Language.wordInv` for a symmetric valuation. -/
theorem prod_wordInv (hval : IsSymmVal val inv) (w : List A) :
    ((wordInv inv w).map val).prod = (w.map val).prod⁻¹ := by
  rw [wordInv_def, List.map_map]
  have hfun : (val ∘ inv) = (fun a ↦ (val a)⁻¹) := funext hval.val_inv
  rw [hfun]
  have hmap : (List.map (fun a ↦ (val a)⁻¹) w.reverse) =
      ((w.map val).map fun x ↦ x⁻¹).reverse := by
    rw [List.map_reverse, List.map_map]
    rfl
  rw [hmap, ← List.prod_inv_reverse (w.map val)]

/-- `Language.groupLanguage val` is closed under `Language.wordInv` when `val` is symmetric. -/
theorem wordInv_mem_groupLanguage (hval : IsSymmVal val inv) {w : List A}
    (hw : w ∈ groupLanguage val) : wordInv inv w ∈ groupLanguage val := by
  rw [mem_groupLanguage] at hw ⊢
  rw [hval.prod_wordInv, hw, inv_one]

end IsSymmVal

end SymmVal

end Language

/-! ### Presented groups over symmetric generating alphabets -/

namespace PresentedGroup

/-- Symmetric inverse relations `{ FreeGroup.of (.inl x) * FreeGroup.of (.inr x) | x : X }` on
`X ⊕ X`. -/
@[expose] def symmRels (X : Type*) : Set (FreeGroup (X ⊕ X)) :=
  { r | ∃ x : X, r = FreeGroup.of (.inl x) * FreeGroup.of (.inr x) }

/-- Unfolded definition of `PresentedGroup.symmRels`. -/
theorem symmRels_def (X : Type*) :
    symmRels X = { r | ∃ x : X, r = FreeGroup.of (.inl x) * FreeGroup.of (.inr x) } := rfl

/-- Canonical generator embedding `PresentedGroup.of : X ⊕ X → PresentedGroup rels` is symmetric
with respect to `Sum.swap` whenever `PresentedGroup.symmRels X ⊆ rels`. -/
theorem isSymmVal_of {X : Type*} {rels : Set (FreeGroup (X ⊕ X))}
    (hrels : symmRels X ⊆ rels) :
    Language.IsSymmVal (PresentedGroup.of : X ⊕ X → PresentedGroup rels) Sum.swap := by
  intro a
  have hmul (x : X) :
      (PresentedGroup.of (.inl x) : PresentedGroup rels) * PresentedGroup.of (.inr x) = 1 := by
    simpa [PresentedGroup.of, map_mul] using PresentedGroup.one_of_mem (hrels ⟨x, rfl⟩)
  rcases a with x | x
  · exact hmul x
  · exact mul_eq_one_iff_inv_eq.mpr (eq_inv_of_mul_eq_one_left (hmul x)).symm

end PresentedGroup

/-! ### Word problem decidability and DFA regularity -/

namespace Language

section DecidableAndDFA

/-- Decidable equality on a monoid `G` makes membership in `Language.groupLanguage val`
decidable. -/
@[expose, instance_reducible]
def decidablePredGroupLanguage {A G : Type*} [Monoid G] [DecidableEq G] (val : A → G) :
    DecidablePred (· ∈ groupLanguage val) :=
  fun w ↦ decidable_of_iff ((w.map val).prod = 1) (mem_groupLanguage val w).symm

/-- Decidable membership in `Language.groupLanguage val` for a surjective symmetric valuation
yields decidable equality on `G`. -/
@[expose] noncomputable def decidableEqOfSurjectiveGroupLanguage {A G : Type*} [Group G]
    (val : A → G) (inv : A → A) (hval : IsSymmVal val inv)
    (hsurj : Function.Surjective val) (hdec : ∀ w : List A, Decidable (w ∈ groupLanguage val)) :
    DecidableEq G := by
  intro g₁ g₂
  let a₁ : A := Function.surjInv hsurj g₁
  let a₂ : A := Function.surjInv hsurj g₂
  have ha₁ : val a₁ = g₁ := Function.surjInv_eq hsurj g₁
  have ha₂ : val a₂ = g₂ := Function.surjInv_eq hsurj g₂
  have hiff : [a₁] ++ wordInv inv [a₂] ∈ groupLanguage val ↔ g₁ = g₂ := by
    rw [mem_groupLanguage, List.map_append, List.prod_append, hval.prod_wordInv,
      List.map_singleton, List.prod_singleton, List.map_singleton, List.prod_singleton,
      ha₁, ha₂, mul_inv_eq_one]
  exact @decidable_of_iff _ _ hiff (hdec ([a₁] ++ wordInv inv [a₂]))

/-- Deterministic finite automaton on state type `G` recognizing `Language.groupLanguage val`. -/
@[expose] def groupLanguageDFA {A G : Type*} [Group G] (val : A → G) : DFA A G where
  step s a := s * val a
  start := 1
  accept := {1}

@[simp]
private lemma evalFrom_groupLanguageDFA {A G : Type*} [Group G] (val : A → G)
    (s : G) (w : List A) :
    (groupLanguageDFA val).evalFrom s w = s * (w.map val).prod := by
  induction w generalizing s with
  | nil => simp [groupLanguageDFA]
  | cons a w ih =>
    rw [DFA.evalFrom_cons, ih (groupLanguageDFA val |>.step s a), List.map_cons, List.prod_cons,
      ← mul_assoc]
    rfl

/-- The automaton `Language.groupLanguageDFA val` accepts exactly `Language.groupLanguage val`. -/
@[simp]
theorem accepts_groupLanguageDFA {A G : Type*} [Group G] (val : A → G) :
    (groupLanguageDFA val).accepts = groupLanguage val := by
  ext w
  rw [DFA.mem_accepts, DFA.eval, evalFrom_groupLanguageDFA]
  change (1 : G) * (w.map val).prod ∈ ({1} : Set G) ↔ w ∈ groupLanguage val
  rw [one_mul, Set.mem_singleton_iff, mem_groupLanguage]

/-- For every finite group `G`, `Language.groupLanguage val` is a regular language. -/
theorem isRegular_groupLanguage {A G : Type*} [Group G] [Finite G] (val : A → G) :
    (groupLanguage val).IsRegular :=
  isRegular_iff.mpr ⟨G, Fintype.ofFinite G, groupLanguageDFA val, accepts_groupLanguageDFA val⟩

end DecidableAndDFA

end Language

/-! ### Anisimov's characterization theorem -/

namespace ContextFreeGrammar

section Anisimov

variable {A : Type*}

/-- First finite-test language $\Omega_1(g, p)$ of words in `g.language` of length at most `p`. -/
@[expose] def anisimovOmega1 (g : ContextFreeGrammar A) (p : ℕ) : Language A :=
  { w ∈ g.language | w.length ≤ p }

/-- Unfolded definition of `ContextFreeGrammar.anisimovOmega1`. -/
theorem anisimovOmega1_def (g : ContextFreeGrammar A) (p : ℕ) :
    g.anisimovOmega1 p = { w ∈ g.language | w.length ≤ p } :=
  rfl

/-- Membership characterization for `ContextFreeGrammar.anisimovOmega1`. -/
@[simp, grind =]
theorem mem_anisimovOmega1 (g : ContextFreeGrammar A) (p : ℕ) (w : List A) :
    w ∈ g.anisimovOmega1 p ↔ w ∈ g.language ∧ w.length ≤ p :=
  Iff.rfl

/-- Second finite-test language $\Omega_2(g, \mathrm{inv}, q)$ of pump-conjugates
`u ++ w ++ v ++ wordInv inv w` arising from bounded self-embedding derivations. -/
@[expose] def anisimovOmega2 (g : ContextFreeGrammar A) (inv : A → A) (q : ℕ) : Language A :=
  { z | ∃ (X : g.NT) (u w v : List A),
      z = u ++ w ++ v ++ Language.wordInv inv w ∧
      (u ++ w ++ v).length ≤ q ∧
      u ++ v ≠ [] ∧
      g.Derives [.nonterminal X] (u.map .terminal ++ [.nonterminal X] ++ v.map .terminal) ∧
      w ∈ g.languageAt X }

/-- Unfolded definition of `ContextFreeGrammar.anisimovOmega2`. -/
theorem anisimovOmega2_def (g : ContextFreeGrammar A) (inv : A → A) (q : ℕ) :
    g.anisimovOmega2 inv q =
      { z | ∃ (X : g.NT) (u w v : List A),
          z = u ++ w ++ v ++ Language.wordInv inv w ∧
          (u ++ w ++ v).length ≤ q ∧
          u ++ v ≠ [] ∧
          g.Derives [.nonterminal X] (u.map .terminal ++ [.nonterminal X] ++ v.map .terminal) ∧
          w ∈ g.languageAt X } :=
  rfl

/-- Membership characterization for `ContextFreeGrammar.anisimovOmega2`. -/
@[simp, grind =]
theorem mem_anisimovOmega2 (g : ContextFreeGrammar A) (inv : A → A) (q : ℕ) (z : List A) :
    z ∈ g.anisimovOmega2 inv q ↔
      ∃ (X : g.NT) (u w v : List A),
        z = u ++ w ++ v ++ Language.wordInv inv w ∧
        (u ++ w ++ v).length ≤ q ∧
        u ++ v ≠ [] ∧
        g.Derives [.nonterminal X] (u.map .terminal ++ [.nonterminal X] ++ v.map .terminal) ∧
        w ∈ g.languageAt X :=
  Iff.rfl

/-- Combined finite test set `anisimovW1 = anisimovOmega1 + anisimovOmega2` (union of languages)
for Anisimov's inclusion criterion. -/
@[expose] def anisimovW1 (g : ContextFreeGrammar A) (inv : A → A) (p q : ℕ) : Language A :=
  g.anisimovOmega1 p + g.anisimovOmega2 inv q

/-- Unfolded definition of `ContextFreeGrammar.anisimovW1`. -/
theorem anisimovW1_def (g : ContextFreeGrammar A) (inv : A → A) (p q : ℕ) :
    g.anisimovW1 inv p q = g.anisimovOmega1 p + g.anisimovOmega2 inv q :=
  rfl

/-- Membership characterization for `ContextFreeGrammar.anisimovW1`. -/
@[simp, grind =]
theorem mem_anisimovW1 (g : ContextFreeGrammar A) (inv : A → A) (p q : ℕ) (z : List A) :
    z ∈ g.anisimovW1 inv p q ↔ z ∈ g.anisimovOmega1 p ∨ z ∈ g.anisimovOmega2 inv q :=
  Language.mem_add (g.anisimovOmega1 p) (g.anisimovOmega2 inv q) z

private lemma derives_plug_terminal {g : ContextFreeGrammar A} {X : g.NT} {x y s : List A}
    (houter : g.Derives [.nonterminal g.initial]
      (x.map .terminal ++ [.nonterminal X] ++ y.map .terminal))
    (hs : g.Derives [.nonterminal X] (s.map .terminal)) :
    x ++ s ++ y ∈ g.language := by
  rw [mem_language_iff]
  refine houter.trans ?_
  simpa [List.map_append, List.append_assoc] using
    (hs.append_left (x.map .terminal)).append_right (y.map .terminal)

/-- Combining an outer context derivation around `X`, a self-embedding loop `X ⇒* u X v`, and a
base derivation `X ⇒* w` yields both `x ++ w ++ y ∈ g.language` and
`x ++ u ++ w ++ v ++ y ∈ g.language`. -/
theorem derives_pump_word {g : ContextFreeGrammar A} {X : g.NT} {x u w v y : List A}
    (houter : g.Derives [.nonterminal g.initial]
      (x.map .terminal ++ [.nonterminal X] ++ y.map .terminal))
    (hloop : g.Derives [.nonterminal X] (u.map .terminal ++ [.nonterminal X] ++ v.map .terminal))
    (hw : w ∈ g.languageAt X) :
    x ++ w ++ y ∈ g.language ∧ x ++ u ++ w ++ v ++ y ∈ g.language := by
  have hw' : g.Derives [.nonterminal X] (w.map .terminal) := (mem_languageAt_iff g X w).mp hw
  have hmid : g.Derives [.nonterminal X] ((u ++ w ++ v).map .terminal) := by
    refine hloop.trans ?_
    simpa [List.map_append, List.append_assoc] using
      (hw'.append_left (u.map .terminal)).append_right (v.map .terminal)
  refine ⟨derives_plug_terminal houter hw', ?_⟩
  simpa [List.append_assoc] using derives_plug_terminal houter hmid

/-- **Anisimov's characterization theorem**: for any reduced context-free grammar `g` and
symmetric group valuation `val : A → G`, `g.language ≤ Language.groupLanguage val` holds if and
only if the bounded test language `g.anisimovW1 inv p q` is contained in
`Language.groupLanguage val`, where `p = b ^ N` and `q = b ^ (N + 1)` with
`b = max 2 (g.rules.sup (·.output.length))` and `N = (g.rules.image ContextFreeRule.input).card`. -/
theorem subset_groupLanguage_iff_anisimovW1 {G : Type*} [Group G]
    (g : ContextFreeGrammar A) [DecidableEq g.NT] (hg : g.IsReduced)
    (val : A → G) (inv : A → A) (hval : Language.IsSymmVal val inv) :
    g.language ≤ Language.groupLanguage val ↔
      g.anisimovW1 inv
        ((max 2 (g.rules.sup (·.output.length))) ^
          (g.rules.image ContextFreeRule.input).card)
        ((max 2 (g.rules.sup (·.output.length))) ^
          ((g.rules.image ContextFreeRule.input).card + 1)) ≤
        Language.groupLanguage val := by
  constructor
  · intro hsub z hz
    -- Step 1: Words in `Ω₁` belong directly to `g.language`.
    rcases (mem_anisimovW1 g inv _ _ z).mp hz with hz1 | hz2
    · exact hsub ((mem_anisimovOmega1 g _ z).mp hz1).1
    · -- Step 2: Embed each loop-conjugate in `Ω₂` into `g.language` via reducedness and cancel.
      obtain ⟨X, u, w, v, rfl, _, _, hloop, hw⟩ := (mem_anisimovOmega2 g inv _ z).mp hz2
      obtain ⟨x, y, houter⟩ := hg.exists_context_derives X
      obtain ⟨hxwy, hxuwvy⟩ := derives_pump_word houter hloop hw
      have h1 : ((x ++ w ++ y).map val).prod = 1 :=
        (Language.mem_groupLanguage val _).mp (hsub hxwy)
      have h2 : ((x ++ u ++ w ++ v ++ y).map val).prod = 1 :=
        (Language.mem_groupLanguage val _).mp (hsub hxuwvy)
      simp only [List.map_append, List.prod_append, mul_assoc] at h1 h2
      have hux :
          (u.map val).prod * (w.map val).prod * (v.map val).prod * (y.map val).prod =
            (x.map val).prod⁻¹ :=
        eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using h2)
      have hwx : (w.map val).prod * (y.map val).prod = (x.map val).prod⁻¹ :=
        eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using h1)
      have huwv_eq :
          (u.map val).prod * (w.map val).prod * (v.map val).prod * (y.map val).prod =
            (w.map val).prod * (y.map val).prod :=
        hux.trans hwx.symm
      have huwv : (u.map val).prod * (w.map val).prod * (v.map val).prod = (w.map val).prod :=
        mul_right_cancel huwv_eq
      change u ++ w ++ v ++ Language.wordInv inv w ∈ Language.groupLanguage val
      rw [Language.mem_groupLanguage]
      simp only [List.map_append, List.prod_append, hval.prod_wordInv]
      rw [huwv, mul_inv_cancel]
  · -- Step 3: Induct on word length via minimal pumping decomposition into `Ω₁` or `Ω₂`.
    intro htest z hz
    induction hlen : z.length using Nat.strong_induction_on generalizing z with
    | _ n ih =>
      subst hlen
      rcases g.exists_minimal_pumping_decomp
          (fun z' ↦ z' ∈ Language.groupLanguage val) hz
          (fun z' hz' hlt ↦ ih z'.length hlt hz' rfl) with
        hle | ⟨X, x, u, w, v, y, _, rfl, huv, hlen', hloop, hw, _, _, hxwy⟩
      · exact htest ((mem_anisimovW1 g inv _ _ z).mpr
          (Or.inl ((mem_anisimovOmega1 g _ z).mpr ⟨hz, hle⟩)))
      · have hconj : u ++ w ++ v ++ Language.wordInv inv w ∈ Language.groupLanguage val :=
          htest ((mem_anisimovW1 g inv _ _ _).mpr
            (Or.inr ((mem_anisimovOmega2 g inv _ _).mpr
              ⟨X, u, w, v, rfl, hlen', huv, hloop, hw⟩)))
        change u ++ w ++ v ++ Language.wordInv inv w ∈ Language.groupLanguage val at hconj
        change x ++ w ++ y ∈ Language.groupLanguage val at hxwy
        change x ++ u ++ w ++ v ++ y ∈ Language.groupLanguage val
        rw [Language.mem_groupLanguage] at hconj hxwy ⊢
        simp only [List.map_append, List.prod_append, hval.prod_wordInv] at hconj hxwy ⊢
        have huwv : (u.map val).prod * (w.map val).prod * (v.map val).prod = (w.map val).prod :=
          eq_of_mul_inv_eq_one hconj
        calc
          (x.map val).prod * (u.map val).prod * (w.map val).prod * (v.map val).prod *
              (y.map val).prod
              = (x.map val).prod * ((u.map val).prod * (w.map val).prod * (v.map val).prod) *
                  (y.map val).prod := by simp only [mul_assoc]
          _ = (x.map val).prod * (w.map val).prod * (y.map val).prod := by rw [huwv]
          _ = 1 := hxwy

end Anisimov

end ContextFreeGrammar

/-! ### Concrete finite-group and infinite-group witnesses -/

namespace Language

section Witnesses

/-- Valuation `Bool → Multiplicative (ZMod 2)` sending both truth values to `ofAdd 1`. -/
@[expose] def parityVal : Bool → Multiplicative (ZMod 2) :=
  fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)

private lemma parityVal_symm : IsSymmVal parityVal Bool.not := by
  intro _
  simp only [parityVal, ← ofAdd_add]
  exact ofAdd_eq_one.mpr (by decide)

/-- Witness on `Multiplicative (ZMod 2)` and `sampleCNFGrammar`: `groupLanguage parityVal` is
regular, and `sampleCNFGrammar.language ≰ groupLanguage parityVal` via Anisimov's test set. -/
theorem witness_finiteGroup_sampleCNFGrammar :
    (groupLanguage parityVal).IsRegular ∧
    (ContextFreeGrammar.sampleCNFGrammar.anisimovW1 Bool.not
        ((max 2 (ContextFreeGrammar.sampleCNFGrammar.rules.sup (·.output.length))) ^
          (ContextFreeGrammar.sampleCNFGrammar.rules.image ContextFreeRule.input).card)
        ((max 2 (ContextFreeGrammar.sampleCNFGrammar.rules.sup (·.output.length))) ^
          ((ContextFreeGrammar.sampleCNFGrammar.rules.image ContextFreeRule.input).card + 1)) ≤
      groupLanguage parityVal ↔ False) ∧
    ¬ ContextFreeGrammar.sampleCNFGrammar.language ≤ groupLanguage parityVal := by
  have hfalse_mem : [false] ∈ ContextFreeGrammar.sampleCNFGrammar.language := by
    rw [ContextFreeGrammar.language_eq_languageAt_initial]
    exact ContextFreeGrammar.mem_languageAt_of_terminal_rule
      (g := ContextFreeGrammar.sampleCNFGrammar) (A := (0 : Fin 2))
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hnot_mem : [false] ∉ groupLanguage parityVal := by
    rw [mem_groupLanguage]
    simp only [List.map_singleton, List.prod_singleton, parityVal]
    intro heq
    exact absurd (Multiplicative.ofAdd.injective (heq.trans ofAdd_zero.symm)) (by decide)
  have hnot_sub :
      ¬ ContextFreeGrammar.sampleCNFGrammar.language ≤ groupLanguage parityVal :=
    fun hsub ↦ hnot_mem (hsub hfalse_mem)
  have hiff :
      (ContextFreeGrammar.sampleCNFGrammar.anisimovW1 Bool.not
          ((max 2 (ContextFreeGrammar.sampleCNFGrammar.rules.sup (·.output.length))) ^
            (ContextFreeGrammar.sampleCNFGrammar.rules.image ContextFreeRule.input).card)
          ((max 2 (ContextFreeGrammar.sampleCNFGrammar.rules.sup (·.output.length))) ^
            ((ContextFreeGrammar.sampleCNFGrammar.rules.image ContextFreeRule.input).card + 1)) ≤
        groupLanguage parityVal ↔ False) := by
    rw [← ContextFreeGrammar.subset_groupLanguage_iff_anisimovW1
      ContextFreeGrammar.sampleCNFGrammar ContextFreeGrammar.sampleCNFGrammar_isReduced
      parityVal Bool.not parityVal_symm]
    exact iff_false_intro hnot_sub
  exact ⟨isRegular_groupLanguage parityVal, hiff, hnot_sub⟩

/-- Symmetric valuation `Bool → Multiplicative (ZMod 2)` sending `false ↦ 1`, `true ↦ ofAdd 1`. -/
@[expose] def evenBoolVal (b : Bool) : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd (if b then (1 : ZMod 2) else 0)

private lemma evenBoolVal_symm : IsSymmVal evenBoolVal id := by
  intro b
  cases b
  · simp [evenBoolVal]
  · simp only [evenBoolVal, id_eq, ↓reduceIte, ← ofAdd_add]
    exact ofAdd_eq_one.mpr (by decide)

/-- Reduced context-free grammar generating `(false | (true true))*` over `Bool`. -/
@[expose, reducible] def evenPairGrammar : ContextFreeGrammar Bool where
  NT := Fin 1
  initial := 0
  rules :=
    { ⟨0, []⟩,
      ⟨0, [.terminal false, .nonterminal 0]⟩,
      ⟨0, [.terminal true, .terminal true, .nonterminal 0]⟩ }

private lemma evenPairGrammar_isReduced : evenPairGrammar.IsReduced := by
  refine ⟨fun A ↦ ?_, fun A ↦ ?_⟩
  · rcases A with ⟨_ | k, hk⟩
    · exact ⟨[], ContextFreeGrammar.nil_mem_languageAt_of_rule
        (g := evenPairGrammar) (A := (0 : Fin 1)) (by simp [evenPairGrammar])⟩
    · omega
  · rcases A with ⟨_ | k, hk⟩
    · exact ContextFreeGrammar.isReachable_initial evenPairGrammar
    · omega

private lemma evenPairGrammar_derives_mem_groupLanguage :
    ∀ s : List (Symbol Bool (Fin 1)),
      evenPairGrammar.Derives [.nonterminal 0] s →
      (s.map (fun x ↦ match x with
        | .terminal b => evenBoolVal b
        | .nonterminal _ => 1)).prod = 1 := by
  intro s hs
  induction hs with
  | refl => simp
  | @tail b c _ hbc ih =>
    rcases hbc with ⟨r, hr, hrew⟩
    obtain ⟨p, q, hpq, rfl⟩ := hrew.exists_parts
    rw [hpq] at ih
    simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton] at ih ⊢
    dsimp only [evenPairGrammar] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · simpa using ih
    · simpa [evenBoolVal] using ih
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        evenBoolVal, ↓reduceIte]
      have h2 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
        rw [← ofAdd_add]
        exact ofAdd_eq_one.mpr (by decide)
      rw [h2]
      simpa [evenBoolVal] using ih

/-- Positive finite-group witness: `evenPairGrammar.language ≤ groupLanguage evenBoolVal`
together with regularity and Anisimov's bounded-test equivalence on `Multiplicative (ZMod 2)`. -/
theorem witness_evenPairGrammar_subset_groupLanguage :
    (groupLanguage evenBoolVal).IsRegular ∧
    evenPairGrammar.language ≤ groupLanguage evenBoolVal ∧
    evenPairGrammar.anisimovW1 id
      ((max 2 (evenPairGrammar.rules.sup (·.output.length))) ^
        (evenPairGrammar.rules.image ContextFreeRule.input).card)
      ((max 2 (evenPairGrammar.rules.sup (·.output.length))) ^
        ((evenPairGrammar.rules.image ContextFreeRule.input).card + 1)) ≤
      groupLanguage evenBoolVal := by
  have hsub : evenPairGrammar.language ≤ groupLanguage evenBoolVal := by
    intro w hw
    change w ∈ evenPairGrammar.language at hw
    rw [ContextFreeGrammar.mem_language_iff] at hw
    have hprod := evenPairGrammar_derives_mem_groupLanguage (w.map .terminal) hw
    change w ∈ groupLanguage evenBoolVal
    rw [mem_groupLanguage]
    have hcomp :
        ((fun x : Symbol Bool (Fin 1) ↦ match x with
            | .terminal b => evenBoolVal b
            | .nonterminal _ => 1) ∘ Symbol.terminal) = evenBoolVal := rfl
    simpa [List.map_map, hcomp] using hprod
  exact ⟨isRegular_groupLanguage evenBoolVal, hsub,
    (ContextFreeGrammar.subset_groupLanguage_iff_anisimovW1
      evenPairGrammar evenPairGrammar_isReduced evenBoolVal id evenBoolVal_symm).mp hsub⟩

/-- Symmetric generator valuation `Fin 2 ⊕ Fin 2 → FreeGroup (Fin 2)`. -/
@[expose] def freeGroupFin2Val : Fin 2 ⊕ Fin 2 → FreeGroup (Fin 2)
  | .inl i => FreeGroup.of i
  | .inr i => (FreeGroup.of i)⁻¹

/-- Negative infinite-group witness: over `FreeGroup (Fin 2)` with symmetric generator valuation
`freeGroupFin2Val`, the singleton word `[.inl 0]` does not belong to `groupLanguage`. -/
theorem witness_freeGroup_fin2_notMem :
    IsSymmVal freeGroupFin2Val Sum.swap ∧
    ([.inl (0 : Fin 2)] : List (Fin 2 ⊕ Fin 2)) ∉ groupLanguage freeGroupFin2Val := by
  refine ⟨fun a ↦ ?_, fun hmem ↦ ?_⟩
  · rcases a with i | i <;> simp [freeGroupFin2Val]
  · rw [mem_groupLanguage] at hmem
    simp only [List.map_singleton, List.prod_singleton, freeGroupFin2Val] at hmem
    exact FreeGroup.of_ne_one (0 : Fin 2) hmem

end Witnesses

end Language

end
