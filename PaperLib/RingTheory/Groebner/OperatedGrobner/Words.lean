module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.PNat.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Commutative $\Omega$-Words and Combinatorial Invariants

This module constructs free commutative semigroups with multiple multi-ary operators
`PaperLib.CommOmega.CommOmegaWord X Ω` ($\mathcal{Q}(X)$) and their indecomposable prime
factors `PaperLib.CommOmega.CommOmegaPrime X Ω` ($X \cup \Omega(\mathcal{Q}(X))$) under
standard Lean axioms.

## Main definitions

- `PaperLib.CommOmega.CommOmegaPrime`, `PaperLib.CommOmega.CommOmegaWord`: prime factors
  and commutative $\Omega$-words over `X` and `Ω : ℕ+ → Type v`.
- `PaperLib.CommOmega.CommOmegaWord.var`, `PaperLib.CommOmega.CommOmegaWord.op`,
  `PaperLib.CommOmega.CommOmegaWord.ofPrime`: canonical constructors and prime embedding.
- `PaperLib.CommOmega.CommOmegaWord.factors`, `PaperLib.CommOmega.CommOmegaWord.factorsEquiv`,
  `PaperLib.CommOmega.CommOmegaPrime.equiv`: multiset prime factorization and decomposition.
- `PaperLib.CommOmega.CommOmegaWord.foldWord`: universal fold into any `CommSemigroup`.
- `PaperLib.CommOmega.CommOmegaWord.bre`, `PaperLib.CommOmega.CommOmegaWord.dep`,
  `PaperLib.CommOmega.CommOmegaWord.deg`, `PaperLib.CommOmega.CommOmegaWord.degOp`,
  `PaperLib.CommOmega.CommOmegaWord.degP`, `PaperLib.CommOmega.CommOmegaWord.pIncomp`,
  `PaperLib.CommOmega.CommOmegaPrime.outerD`, `PaperLib.CommOmega.CommOmegaWord.wordOuterD`,
  `PaperLib.CommOmega.CommOmegaWord.wordLevel`: invariants and level filtration $\mathcal{Q}_n$.

## Main results

- `PaperLib.CommOmega.CommOmegaWord.instCommSemigroup`,
  `PaperLib.CommOmega.CommOmegaWord.instIsCancelMul`: cancellative commutative semigroup laws.
- `PaperLib.CommOmega.CommOmegaWord.factors_ofFactors`,
  `PaperLib.CommOmega.CommOmegaWord.ofFactors_factors`,
  `PaperLib.CommOmega.CommOmegaWord.induction_on`,
  `PaperLib.CommOmega.CommOmegaWord.prime_induction_on`: unique factorization and induction.
- `PaperLib.CommOmega.CommOmegaWord.foldWord_unique`: uniqueness of `foldWord`.
- `PaperLib.CommOmega.CommOmegaWord.mem_wordLevel_iff_dep_le`,
  `PaperLib.CommOmega.CommOmegaWord.iUnion_wordLevel_eq_univ`,
  `PaperLib.CommOmega.CommOmegaWord.bre_le_deg`: filtration characterization and bounds.

## References

- Jianjun Qiu, *Gröbner–Shirshov bases for commutative algebras with multiple operators and
  free commutative Rota–Baxter algebras*, Asian-European Journal of Mathematics (2014),
  DOI `10.1142/S1793557114500338`.
- L. A. Bokut, Yuqun Chen, and Jianjun Qiu, *Gröbner–Shirshov bases for associative algebras
  with multiple operators and free Rota–Baxter algebras*, Journal of Pure and Applied Algebra
  (2009), DOI `10.1016/j.jpaa.2009.05.005`.
- Li Guo, *Operated semigroups, Motzkin paths and rooted trees*, Journal of Algebraic
  Combinatorics (2008), DOI `10.1007/s10801-007-0119-7`.
-/

public section

open scoped BigOperators

universe u v w

namespace PaperLib.CommOmega

/-! ### 1. Raw syntax trees and commutative quotient -/

/-- Raw syntax tree for a prime commutative $\Omega$-factor (variable or operator node). -/
inductive RawPrime (X : Type u) (Ω : ℕ+ → Type v) : Type (max u v)
  | var : X → RawPrime X Ω
  | op : {t : ℕ+} → Ω t → (Fin t → RawPrime X Ω × List (RawPrime X Ω)) → RawPrime X Ω

/-- Raw syntax tree for a non-empty product of prime commutative $\Omega$-factors. -/
abbrev RawWord (X : Type u) (Ω : ℕ+ → Type v) : Type (max u v) :=
  RawPrime X Ω × List (RawPrime X Ω)

section RawHelpers

variable {X : Type u} {Ω : ℕ+ → Type v}

private lemma forall₂_perm_of_perm_forall₂ {α : Type*} {r : α → α → Prop}
    {l₁ l₂ l₃ : List α} (hp : l₁.Perm l₂) (hf : List.Forall₂ r l₂ l₃) :
    ∃ l', List.Forall₂ r l₁ l' ∧ l'.Perm l₃ := by
  induction hp generalizing l₃ with
  | nil => exact ⟨l₃, hf, .refl _⟩
  | cons x _ ih =>
    cases hf with
    | cons hxy hrest =>
      obtain ⟨l', hf', hp'⟩ := ih hrest
      exact ⟨_, .cons hxy hf', .cons _ hp'⟩
  | swap x y l =>
    cases hf with
    | cons hx hrest =>
      cases hrest with
      | cons hy hrest' =>
        exact ⟨_, .cons hy (.cons hx hrest'), .swap _ _ _⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨m, hf₂, hp₂⟩ := ih₂ hf
    obtain ⟨l', hf₁, hp₁⟩ := ih₁ hf₂
    exact ⟨l', hf₁, hp₁.trans hp₂⟩

private lemma list_forall₂_symm {α : Type*} {r : α → α → Prop}
    {l₁ l₂ : List α} (hsym : ∀ x y, x ∈ l₁ → r x y → r y x)
    (h : List.Forall₂ r l₁ l₂) : List.Forall₂ r l₂ l₁ := by
  induction h with
  | nil => exact .nil
  | @cons a b m₁ m₂ hab _ ih =>
    exact .cons (hsym a b List.mem_cons_self hab)
      (ih fun x y hx ↦ hsym x y (List.mem_cons_of_mem a hx))

private lemma list_forall₂_perm_symm {α : Type*} {r : α → α → Prop}
    {l₁ l₂ : List α} (hsym : ∀ x y, x ∈ l₁ → r x y → r y x)
    (h : ∃ l', List.Forall₂ r l₁ l' ∧ l'.Perm l₂) :
    ∃ l', List.Forall₂ r l₂ l' ∧ l'.Perm l₁ := by
  rcases h with ⟨l', hfa, hperm⟩
  exact forall₂_perm_of_perm_forall₂ hperm.symm (list_forall₂_symm hsym hfa)

private lemma list_forall₂_trans {α : Type*} {r : α → α → Prop}
    {l₁ l₂ l₃ : List α} (htrans : ∀ x y z, x ∈ l₁ → r x y → r y z → r x z)
    (h₁₂ : List.Forall₂ r l₁ l₂) (h₂₃ : List.Forall₂ r l₂ l₃) :
    List.Forall₂ r l₁ l₃ := by
  induction h₁₂ generalizing l₃ with
  | nil => cases h₂₃; exact .nil
  | @cons a b m₁ m₂ hab _ ih =>
    cases h₂₃ with
    | cons hbc hrest =>
      exact .cons (htrans a b _ List.mem_cons_self hab hbc)
        (ih (fun x y z hx ↦ htrans x y z (List.mem_cons_of_mem a hx)) hrest)

private lemma list_forall₂_perm_trans {α : Type*} {r : α → α → Prop}
    {l₁ l₂ l₃ : List α} (htrans : ∀ x y z, x ∈ l₁ → r x y → r y z → r x z)
    (h₁₂ : ∃ l', List.Forall₂ r l₁ l' ∧ l'.Perm l₂)
    (h₂₃ : ∃ l', List.Forall₂ r l₂ l' ∧ l'.Perm l₃) :
    ∃ l', List.Forall₂ r l₁ l' ∧ l'.Perm l₃ := by
  rcases h₁₂ with ⟨m₁, hf₁, hp₁⟩
  rcases h₂₃ with ⟨m₂, hf₂, hp₂⟩
  obtain ⟨m, hf', hp'⟩ := forall₂_perm_of_perm_forall₂ hp₁ hf₂
  exact ⟨m, list_forall₂_trans htrans hf₁ hf', hp'.trans hp₂⟩

/-- Equivalence of raw prime factors modulo commutativity and associativity of `*`. -/
def PrimeRel : RawPrime X Ω → RawPrime X Ω → Prop :=
  RawPrime.rec
    (motive_1 := fun _ ↦ RawPrime X Ω → Prop)
    (motive_2 := fun _ ↦ RawWord X Ω → Prop)
    (motive_3 := fun _ ↦ List (RawPrime X Ω) → Prop)
    (fun x q ↦ match q with | .var y => x = y | .op _ _ => False)
    (fun {t₁} θ₁ _ ih q ↦ match q with
      | .var _ => False
      | .op (t := t₂) θ₂ f₂ => ∃ h : t₁ = t₂, h ▸ θ₁ = θ₂ ∧ ∀ i : Fin t₁,
          ih i (f₂ (Fin.cast (congrArg PNat.val h) i)))
    (fun _ _ r₁ r₂ v ↦ ∃ l',
      (∃ b bs, l' = b :: bs ∧ r₁ b ∧ r₂ bs) ∧ l'.Perm (v.1 :: v.2))
    (fun l ↦ l = [])
    (fun _ _ r₁ r₂ l ↦ ∃ b bs, l = b :: bs ∧ r₁ b ∧ r₂ bs)

private lemma primeRel_list_iff (l₁ : List (RawPrime X Ω)) :
    ∀ l₂ : List (RawPrime X Ω),
      @RawPrime.rec_2 X Ω
        (fun _ ↦ RawPrime X Ω → Prop)
        (fun _ ↦ RawWord X Ω → Prop)
        (fun _ ↦ List (RawPrime X Ω) → Prop)
        (fun x q ↦ match q with | .var y => x = y | .op _ _ => False)
        (fun {t₁} θ₁ _ ih q ↦ match q with
          | .var _ => False
          | .op (t := t₂) θ₂ f₂ => ∃ h : t₁ = t₂, h ▸ θ₁ = θ₂ ∧ ∀ i : Fin t₁,
              ih i (f₂ (Fin.cast (congrArg PNat.val h) i)))
        (fun _ _ r₁ r₂ v ↦ ∃ l',
          (∃ b bs, l' = b :: bs ∧ r₁ b ∧ r₂ bs) ∧ l'.Perm (v.1 :: v.2))
        (fun l ↦ l = [])
        (fun _ _ r₁ r₂ l ↦ ∃ b bs, l = b :: bs ∧ r₁ b ∧ r₂ bs)
        l₁ l₂ ↔ List.Forall₂ PrimeRel l₁ l₂ := by
  induction l₁ with
  | nil =>
    intro l₂
    cases l₂ with
    | nil => simp
    | cons b bs => simp
  | cons a as ih =>
    intro l₂
    cases l₂ with
    | nil =>
      constructor
      · rintro ⟨b, bs, h, _⟩; cases h
      · intro h; cases h
    | cons b bs =>
      constructor
      · rintro ⟨b', bs', h, ha, has⟩
        cases h
        exact List.Forall₂.cons ha ((ih bs).mp has)
      · intro h
        cases h with
        | cons ha has => exact ⟨b, bs, rfl, ha, (ih bs).mpr has⟩

/-- Equivalence of raw words modulo permutation and equivalence of prime factors. -/
def WordRel (u v : RawWord X Ω) : Prop :=
  ∃ l', List.Forall₂ PrimeRel (u.1 :: u.2) l' ∧ l'.Perm (v.1 :: v.2)

@[simp] lemma primeRel_var_var (x y : X) :
    PrimeRel (RawPrime.var (Ω := Ω) x) (RawPrime.var y) ↔ x = y := Iff.rfl

@[simp] lemma not_primeRel_var_op (x : X) {t : ℕ+} (θ : Ω t) (f : Fin t → RawWord X Ω) :
    ¬ PrimeRel (RawPrime.var x) (RawPrime.op θ f) := False.elim

@[simp] lemma not_primeRel_op_var {t : ℕ+} (θ : Ω t) (f : Fin t → RawWord X Ω) (x : X) :
    ¬ PrimeRel (RawPrime.op θ f) (RawPrime.var x) := False.elim

lemma primeRel_op_op {t₁ t₂ : ℕ+} (θ₁ : Ω t₁) (θ₂ : Ω t₂)
    (f₁ : Fin t₁ → RawWord X Ω) (f₂ : Fin t₂ → RawWord X Ω) :
    PrimeRel (RawPrime.op θ₁ f₁) (RawPrime.op θ₂ f₂) ↔
      ∃ h : t₁ = t₂, h ▸ θ₁ = θ₂ ∧
        ∀ i : Fin t₁, WordRel (f₁ i) (f₂ (Fin.cast (congrArg PNat.val h) i)) := by
  change (∃ h : t₁ = t₂, h ▸ θ₁ = θ₂ ∧ ∀ i : Fin t₁,
    ∃ l', (∃ b bs, l' = b :: bs ∧ PrimeRel (f₁ i).1 b ∧ _) ∧
      l'.Perm ((f₂ (Fin.cast (congrArg PNat.val h) i)).1 ::
        (f₂ (Fin.cast (congrArg PNat.val h) i)).2)) ↔ _
  refine exists_congr fun h ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  refine exists_congr fun l' ↦ and_congr_left fun _ ↦ ?_
  rw [← primeRel_list_iff]
  cases l' with
  | nil => simp
  | cons b bs => exact Iff.rfl

lemma primeRel_refl : ∀ p : RawPrime X Ω, PrimeRel p p := by
  intro p
  refine RawPrime.rec
    (motive_1 := fun q ↦ PrimeRel q q)
    (motive_2 := fun w ↦ ∀ q ∈ w.1 :: w.2, PrimeRel q q)
    (motive_3 := fun l ↦ ∀ q ∈ l, PrimeRel q q)
    (fun _ ↦ rfl)
    (fun {t} θ f ih ↦ (primeRel_op_op θ θ f f).mpr ⟨rfl, rfl, fun i ↦
      ⟨(f i).1 :: (f i).2, List.forall₂_same.mpr (ih i), List.Perm.refl _⟩⟩)
    (fun {fst snd} h₁ h₂ q hq ↦ by
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h₁
      · exact h₂ q hq)
    (fun _ hq ↦ by simp at hq)
    (fun {head tail} h₁ h₂ q hq ↦ by
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h₁
      · exact h₂ q hq)
    p

private lemma mem_cons_rel_step {α : Type*} {r P : α → α → Prop}
    {fst : α} {snd : List α}
    (h₁ : ∀ b, r fst b → P fst b)
    (h₂ : ∀ a ∈ snd, ∀ b, r a b → P a b) :
    ∀ a ∈ fst :: snd, ∀ b, r a b → P a b := by
  intro a ha b hab
  rcases List.mem_cons.mp ha with rfl | ha
  · exact h₁ b hab
  · exact h₂ a ha b hab

lemma primeRel_symm : ∀ {p q : RawPrime X Ω}, PrimeRel p q → PrimeRel q p := by
  intro p q
  refine RawPrime.rec
    (motive_1 := fun a ↦ ∀ b, PrimeRel a b → PrimeRel b a)
    (motive_2 := fun w ↦ ∀ a ∈ w.1 :: w.2, ∀ b, PrimeRel a b → PrimeRel b a)
    (motive_3 := fun l ↦ ∀ a ∈ l, ∀ b, PrimeRel a b → PrimeRel b a)
    (fun x b h ↦ by cases b with | var y => exact h.symm | op _ _ => exact False.elim h)
    (fun {t₁} θ₁ f₁ ih b h ↦ by
      cases b with
      | var _ => exact False.elim h
      | op θ₂ f₂ =>
        rw [primeRel_op_op] at h ⊢
        rcases h with ⟨ht, hθ, hf⟩
        cases ht
        cases hθ
        have hcast : ∀ (h : t₁.val = t₁.val) (i : Fin t₁), Fin.cast h i = i :=
          fun _ _ ↦ Fin.ext rfl
        exact ⟨rfl, rfl, fun i ↦ list_forall₂_perm_symm (fun x y hx ↦ ih i x hx y)
          (by simpa [WordRel, hcast] using hf i)⟩)
    (fun {_ _} h₁ h₂ ↦ mem_cons_rel_step h₁ h₂)
    (fun a ha ↦ by simp at ha)
    (fun {_ _} h₁ h₂ ↦ mem_cons_rel_step h₁ h₂)
    p q

lemma primeRel_trans : ∀ {p q r : RawPrime X Ω}, PrimeRel p q → PrimeRel q r → PrimeRel p r := by
  intro p q r
  refine RawPrime.rec
    (motive_1 := fun a ↦ ∀ b c, PrimeRel a b → PrimeRel b c → PrimeRel a c)
    (motive_2 := fun w ↦ ∀ a ∈ w.1 :: w.2, ∀ b c, PrimeRel a b → PrimeRel b c → PrimeRel a c)
    (motive_3 := fun l ↦ ∀ a ∈ l, ∀ b c, PrimeRel a b → PrimeRel b c → PrimeRel a c)
    (fun x b c h₁ h₂ ↦ by
      cases b with
      | op _ _ => exact False.elim h₁
      | var y => cases c with | var z => exact h₁.trans h₂ | op _ _ => exact False.elim h₂)
    (fun {t₁} θ₁ f₁ ih b c h₁ h₂ ↦ by
      cases b with
      | var _ => exact False.elim h₁
      | op θ₂ f₂ =>
        cases c with
        | var _ => exact False.elim h₂
        | op θ₃ f₃ =>
          rw [primeRel_op_op] at h₁ h₂ ⊢
          rcases h₁ with ⟨ht₁, hθ₁, hf₁⟩
          rcases h₂ with ⟨ht₂, hθ₂, hf₂⟩
          cases ht₁
          cases hθ₁
          cases ht₂
          cases hθ₂
          have hcast : ∀ (h : t₁.val = t₁.val) (i : Fin t₁), Fin.cast h i = i :=
            fun _ _ ↦ Fin.ext rfl
          exact ⟨rfl, rfl, fun i ↦ list_forall₂_perm_trans (fun x y z hx ↦ ih i x hx y z)
            (by simpa [WordRel, hcast] using hf₁ i) (by simpa [WordRel, hcast] using hf₂ i)⟩)
    (fun {fst snd} h₁ h₂ a ha b c hab hbc ↦ by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h₁ b c hab hbc
      · exact h₂ a ha b c hab hbc)
    (fun a ha ↦ by simp at ha)
    (fun {head tail} h₁ h₂ a ha b c hab hbc ↦ by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h₁ b c hab hbc
      · exact h₂ a ha b c hab hbc)
    p q r

lemma primeRel_equivalence : Equivalence (PrimeRel (X := X) (Ω := Ω)) where
  refl := primeRel_refl
  symm := primeRel_symm
  trans := primeRel_trans

lemma wordRel_equivalence : Equivalence (WordRel (X := X) (Ω := Ω)) where
  refl u := ⟨u.1 :: u.2, List.forall₂_same.mpr fun p _ ↦ primeRel_refl p, List.Perm.refl _⟩
  symm h := list_forall₂_perm_symm (fun _ _ _ ↦ primeRel_symm) h
  trans h₁ h₂ := list_forall₂_perm_trans (fun _ _ _ _ ↦ primeRel_trans) h₁ h₂

end RawHelpers

variable (X : Type u) (Ω : ℕ+ → Type v)

/-- Setoid on `RawPrime X Ω` identifying equivalent prime commutative $\Omega$-factors. -/
def primeSetoid : Setoid (RawPrime X Ω) :=
  ⟨PrimeRel, primeRel_equivalence⟩

/-- Setoid on `RawWord X Ω` identifying equivalent commutative $\Omega$-words. -/
def wordSetoid : Setoid (RawWord X Ω) :=
  ⟨WordRel, wordRel_equivalence⟩

/-- Indecomposable commutative $\Omega$-factors: variables $x \in X$ and operator
applications $\theta(u_1, \dots, u_t)$ for $\theta \in \Omega_t$ and $u_i \in \mathcal{Q}(X)$. -/
def CommOmegaPrime : Type (max u v) :=
  Quotient (primeSetoid X Ω)

/-- Free commutative semigroup with multiple operators $\mathcal{Q}(X)$ on generators `X`
and positive-arity operators `Ω : ℕ+ → Type v`. -/
def CommOmegaWord : Type (max u v) :=
  Quotient (wordSetoid X Ω)

/-- Canonical projection from `RawPrime X Ω` to `CommOmegaPrime X Ω`. -/
def mkPrime (p : RawPrime X Ω) : CommOmegaPrime X Ω :=
  Quotient.mk (primeSetoid X Ω) p

/-- Canonical projection from `RawWord X Ω` to `CommOmegaWord X Ω`. -/
def mkWord (u : RawWord X Ω) : CommOmegaWord X Ω :=
  Quotient.mk (wordSetoid X Ω) u

namespace CommOmegaPrime

variable {X Ω}

/-- Variable factor $x \in X$. -/
def var (x : X) : CommOmegaPrime X Ω :=
  mkPrime X Ω (.var x)

/-- Operator application factor $\theta(u_1, \dots, u_t)$. -/
noncomputable def op {t : ℕ+} (θ : Ω t) (args : Fin t → CommOmegaWord X Ω) :
    CommOmegaPrime X Ω :=
  mkPrime X Ω (.op θ fun i ↦ @Quotient.out (RawWord X Ω) (wordSetoid X Ω) (args i))

lemma op_eq_mk {t : ℕ+} (θ : Ω t) (args : Fin t → RawWord X Ω) :
    op θ (fun i ↦ mkWord X Ω (args i)) = mkPrime X Ω (.op θ args) := by
  apply Quotient.sound
  change PrimeRel _ _
  rw [primeRel_op_op]
  refine ⟨rfl, rfl, fun i ↦ ?_⟩
  exact @Quotient.mk_out (RawWord X Ω) (wordSetoid X Ω) (args i)

@[simp] lemma var_injective : Function.Injective (var : X → CommOmegaPrime X Ω) :=
  fun _ _ h ↦ Quotient.exact h

lemma op_inj_iff {t₁ t₂ : ℕ+} {θ₁ : Ω t₁} {θ₂ : Ω t₂}
    {f₁ : Fin t₁ → CommOmegaWord X Ω} {f₂ : Fin t₂ → CommOmegaWord X Ω} :
    op θ₁ f₁ = op θ₂ f₂ ↔
      ∃ h : t₁ = t₂, h ▸ θ₁ = θ₂ ∧
        ∀ i : Fin t₁, f₁ i = f₂ (Fin.cast (congrArg PNat.val h) i) := by
  constructor
  · intro h
    have hrel : PrimeRel _ _ := Quotient.exact h
    rw [primeRel_op_op] at hrel
    rcases hrel with ⟨ht, hθ, hf⟩
    refine ⟨ht, hθ, fun i ↦ ?_⟩
    rw [← @Quotient.out_eq (RawWord X Ω) (wordSetoid X Ω) (f₁ i),
      ← @Quotient.out_eq (RawWord X Ω) (wordSetoid X Ω)
        (f₂ (Fin.cast (congrArg PNat.val ht) i))]
    exact Quotient.sound (hf i)
  · rintro ⟨ht, hθ, hf⟩
    cases ht
    cases hθ
    have hfun : f₁ = f₂ := funext hf
    cases hfun
    rfl

@[simp] lemma op_inj {t : ℕ+} {θ₁ θ₂ : Ω t} {f₁ f₂ : Fin t → CommOmegaWord X Ω} :
    op θ₁ f₁ = op θ₂ f₂ ↔ θ₁ = θ₂ ∧ f₁ = f₂ := by
  rw [op_inj_iff]
  constructor
  · rintro ⟨ht, hθ, hf⟩
    have h_eq : ht = rfl := rfl
    rw [h_eq] at hθ hf
    exact ⟨hθ, funext hf⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, fun _ ↦ rfl⟩

@[simp] lemma var_ne_op (x : X) {t : ℕ+} (θ : Ω t) (f : Fin t → CommOmegaWord X Ω) :
    var x ≠ op θ f :=
  fun h ↦ Quotient.exact h

@[simp] lemma op_ne_var {t : ℕ+} (θ : Ω t) (f : Fin t → CommOmegaWord X Ω) (x : X) :
    op θ f ≠ var x :=
  (var_ne_op x θ f).symm

/-- Canonical equivalence decomposing `CommOmegaPrime X Ω` into variables and operator nodes. -/
noncomputable def equiv :
    CommOmegaPrime X Ω ≃ X ⊕ (t : ℕ+) × Ω t × (Fin t → CommOmegaWord X Ω) where
  toFun := Quotient.lift
    (fun p ↦ match p with
      | .var x => Sum.inl x
      | .op (t := t) θ f => Sum.inr ⟨t, θ, fun i ↦ mkWord X Ω (f i)⟩)
    (fun p q h ↦ by
      cases p with
      | var x =>
        cases q with
        | var y => cases h; rfl
        | op _ _ => exact False.elim h
      | op θ₁ f₁ =>
        cases q with
        | var _ => exact False.elim h
        | op θ₂ f₂ =>
          change PrimeRel _ _ at h
          rw [primeRel_op_op] at h
          rcases h with ⟨ht, hθ, hf⟩
          cases ht
          cases hθ
          exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Prod.ext rfl
            (funext fun i ↦ Quotient.sound (hf i))))))
  invFun
    | .inl x => var x
    | .inr ⟨_, θ, f⟩ => op θ f
  left_inv := Quotient.ind fun p ↦ by
    cases p with
    | var x => rfl
    | op θ f => exact op_eq_mk θ f
  right_inv
    | .inl _ => rfl
    | .inr ⟨_, _, f⟩ =>
      congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Prod.ext rfl
        (funext fun i ↦ @Quotient.out_eq (RawWord X Ω) (wordSetoid X Ω) (f i)))))

@[simp] lemma equiv_var (x : X) : equiv (var (Ω := Ω) x) = Sum.inl x := by rfl

@[simp] lemma equiv_op {t : ℕ+} (θ : Ω t) (f : Fin t → CommOmegaWord X Ω) :
    equiv (op θ f) = Sum.inr ⟨t, θ, f⟩ :=
  congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Prod.ext rfl
    (funext fun i ↦ @Quotient.out_eq (RawWord X Ω) (wordSetoid X Ω) (f i)))))

end CommOmegaPrime

namespace CommOmegaWord

variable {X Ω}

/-- Embed a prime factor into `CommOmegaWord X Ω`. -/
def ofPrime (p : CommOmegaPrime X Ω) : CommOmegaWord X Ω :=
  Quotient.lift (fun r ↦ mkWord X Ω (r, []))
    (fun _ p₂ h ↦ Quotient.sound ⟨[p₂], List.Forall₂.cons h .nil, List.Perm.refl _⟩) p

@[simp] lemma ofPrime_mk (p : RawPrime X Ω) :
    ofPrime (mkPrime X Ω p) = mkWord X Ω (p, []) := by rfl

/-- Embed a generator $x \in X$ into `CommOmegaWord X Ω`. -/
def var (x : X) : CommOmegaWord X Ω :=
  ofPrime (CommOmegaPrime.var x)

/-- Apply an operator $\theta \in \Omega_t$ to $t$ words in `CommOmegaWord X Ω`. -/
noncomputable def op {t : ℕ+} (θ : Ω t) (args : Fin t → CommOmegaWord X Ω) :
    CommOmegaWord X Ω :=
  ofPrime (CommOmegaPrime.op θ args)

lemma op_def {t : ℕ+} (θ : Ω t) (args : Fin t → CommOmegaWord X Ω) :
    op θ args = ofPrime (CommOmegaPrime.op θ args) := by rfl

private lemma list_forall₂_append {α β : Type*} {r : α → β → Prop}
    {l₁ l₂ : List α} {m₁ m₂ : List β}
    (h₁ : List.Forall₂ r l₁ m₁) (h₂ : List.Forall₂ r l₂ m₂) :
    List.Forall₂ r (l₁ ++ l₂) (m₁ ++ m₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons ha _ ih => exact .cons ha ih

/-- Multiplication of commutative $\Omega$-words in $\mathcal{Q}(X)$. -/
def mul (a b : CommOmegaWord X Ω) : CommOmegaWord X Ω :=
  Quotient.lift₂
    (fun u v : RawWord X Ω ↦ mkWord X Ω (u.1, u.2 ++ v.1 :: v.2))
    (fun _ _ _ _ (h₁ : WordRel _ _) (h₂ : WordRel _ _) ↦ by
      rcases h₁ with ⟨l₁, hf₁, hp₁⟩
      rcases h₂ with ⟨l₂, hf₂, hp₂⟩
      exact Quotient.sound ⟨l₁ ++ l₂, list_forall₂_append hf₁ hf₂, hp₁.append hp₂⟩) a b

/-- Multiplication in the commutative $\Omega$-semigroup $\mathcal{Q}(X)$. -/
instance instMul : Mul (CommOmegaWord X Ω) := ⟨mul⟩

@[simp] lemma mk_mul_mk (u v : RawWord X Ω) :
    mkWord X Ω u * mkWord X Ω v = mkWord X Ω (u.1, u.2 ++ v.1 :: v.2) := by rfl

/-- `CommOmegaWord X Ω` forms a commutative semigroup under multiplication. -/
instance instCommSemigroup : CommSemigroup (CommOmegaWord X Ω) where
  mul_assoc a b c := by
    induction a using Quotient.ind with
    | _ u =>
      induction b using Quotient.ind with
      | _ v =>
        induction c using Quotient.ind with
        | _ w =>
          apply Quotient.sound
          exact ⟨((u.1 :: u.2) ++ (v.1 :: v.2)) ++ (w.1 :: w.2),
            List.forall₂_same.mpr fun p _ ↦ primeRel_refl p,
            by simp [List.Perm.refl]⟩
  mul_comm a b := by
    induction a using Quotient.ind with
    | _ u =>
      induction b using Quotient.ind with
      | _ v =>
        apply Quotient.sound
        exact ⟨(u.1 :: u.2) ++ (v.1 :: v.2),
          List.forall₂_same.mpr fun p _ ↦ primeRel_refl p,
          List.perm_append_comm⟩

/-- Inhabited instance for `CommOmegaWord X Ω` given `[Inhabited X]`. -/
instance instInhabited [Inhabited X] : Inhabited (CommOmegaWord X Ω) :=
  ⟨var default⟩

/-- Internal raw multiset of prime factors for a raw word. -/
def rawFactors (u : RawWord X Ω) : Multiset (CommOmegaPrime X Ω) :=
  Multiset.ofList ((u.1 :: u.2).map (mkPrime X Ω))

lemma rawFactors_congr {u v : RawWord X Ω} (h : WordRel u v) :
    rawFactors u = rawFactors v := by
  rcases h with ⟨l', hfa, hperm⟩
  obtain ⟨lu, hu, hfa'⟩ : ∃ lu, u.1 :: u.2 = lu ∧ List.Forall₂ PrimeRel lu l' :=
    ⟨_, rfl, hfa⟩
  have h1 : lu.map (mkPrime X Ω) = l'.map (mkPrime X Ω) := by
    clear hfa hperm hu
    induction hfa' with
    | nil => rfl
    | cons hab _ ih =>
      simp only [List.map_cons]
      exact congrArg₂ List.cons (Quotient.sound hab) ih
  have h2 : Multiset.ofList (l'.map (mkPrime X Ω)) =
      Multiset.ofList ((v.1 :: v.2).map (mkPrime X Ω)) :=
    Multiset.coe_eq_coe.mpr (hperm.map _)
  dsimp [rawFactors]
  rw [hu]
  exact (congrArg Multiset.ofList h1).trans h2

/-- Unique multiset of prime factors of a commutative $\Omega$-word. -/
def factors (u : CommOmegaWord X Ω) : Multiset (CommOmegaPrime X Ω) :=
  Quotient.lift rawFactors (fun _ _ h ↦ rawFactors_congr h) u

@[simp] lemma factors_ofPrime (p : CommOmegaPrime X Ω) :
    (ofPrime p).factors = {p} := by
  induction p using Quotient.ind with
  | _ r => rfl

@[simp] lemma factors_var (x : X) :
    (var (Ω := Ω) x).factors = {CommOmegaPrime.var x} :=
  factors_ofPrime _

@[simp] lemma factors_op {t : ℕ+} (θ : Ω t) (args : Fin t → CommOmegaWord X Ω) :
    (op θ args).factors = {CommOmegaPrime.op θ args} :=
  factors_ofPrime _

@[simp] lemma factors_mul (u v : CommOmegaWord X Ω) :
    (u * v).factors = u.factors + v.factors := by
  induction u using Quotient.ind with
  | _ u =>
    induction v using Quotient.ind with
    | _ v =>
      change Multiset.ofList ((u.1 :: (u.2 ++ v.1 :: v.2)).map (mkPrime X Ω)) =
        Multiset.ofList ((u.1 :: u.2).map (mkPrime X Ω)) +
          Multiset.ofList ((v.1 :: v.2).map (mkPrime X Ω))
      rw [← List.cons_append, List.map_append, Multiset.coe_add]

lemma factors_ne_zero (u : CommOmegaWord X Ω) : u.factors ≠ 0 := by
  induction u using Quotient.ind with
  | _ r =>
    change Multiset.ofList ((r.1 :: r.2).map (mkPrime X Ω)) ≠ 0
    simp

private lemma forall₂_eq_of_perm_map {α β : Type*} (f : α → β) :
    ∀ {l₁ l₂ : List α}, (l₁.map f).Perm (l₂.map f) →
      ∃ l', l'.Perm l₂ ∧ List.Forall₂ (fun x y ↦ f x = f y) l₁ l'
  | [], l₂, hp => by
    have hnil : l₂.map f = [] := hp.symm.eq_nil
    obtain rfl : l₂ = [] := List.map_eq_nil_iff.mp hnil
    exact ⟨[], .refl _, .nil⟩
  | a :: as, l₂, hp => by
    have hmem : f a ∈ l₂.map f := hp.subset List.mem_cons_self
    rcases List.mem_map.mp hmem with ⟨b, hb, hfab⟩
    rcases List.append_of_mem hb with ⟨r₁, r₂, rfl⟩
    have hp' : (f a :: as.map f).Perm (f a :: (r₁ ++ r₂).map f) := by
      refine hp.trans ?_
      rw [List.map_append, List.map_cons, hfab, List.map_append]
      exact List.perm_middle
    obtain ⟨l', hperm, hfa⟩ := forall₂_eq_of_perm_map f ((List.perm_cons (f a)).mp hp')
    exact ⟨b :: l', (hperm.cons b).trans List.perm_middle.symm, .cons hfab.symm hfa⟩

lemma factors_injective : Function.Injective (factors : CommOmegaWord X Ω → _) := by
  refine Quotient.ind₂ fun u v h ↦ Quotient.sound ?_
  change Multiset.ofList ((u.1 :: u.2).map (mkPrime X Ω)) =
    Multiset.ofList ((v.1 :: v.2).map (mkPrime X Ω)) at h
  have hperm : ((u.1 :: u.2).map (mkPrime X Ω)).Perm ((v.1 :: v.2).map (mkPrime X Ω)) :=
    Multiset.coe_eq_coe.mp h
  obtain ⟨l', hpl', hfa⟩ := forall₂_eq_of_perm_map (mkPrime X Ω) hperm
  obtain ⟨lu, hu, hfa'⟩ :
      ∃ lu, u.1 :: u.2 = lu ∧ List.Forall₂ (fun x y ↦ mkPrime X Ω x = mkPrime X Ω y) lu l' :=
    ⟨_, rfl, hfa⟩
  have hrel : List.Forall₂ PrimeRel lu l' := by
    clear h hperm hpl' hfa hu
    induction hfa' with
    | nil => exact .nil
    | cons ha _ ih => exact .cons (Quotient.exact ha) ih
  exact ⟨l', hu ▸ hrel, hpl'⟩

@[simp] lemma factors_inj {u v : CommOmegaWord X Ω} : u.factors = v.factors ↔ u = v :=
  factors_injective.eq_iff

@[simp] lemma ofPrime_injective : Function.Injective (ofPrime : CommOmegaPrime X Ω → _) := by
  intro p q h
  have hpq : ({p} : Multiset (CommOmegaPrime X Ω)) = {q} := by
    simpa [← factors_ofPrime] using congrArg factors h
  exact Multiset.singleton_inj.mp hpq

@[simp] lemma ofPrime_inj {p q : CommOmegaPrime X Ω} : ofPrime p = ofPrime q ↔ p = q :=
  ofPrime_injective.eq_iff

@[simp] lemma var_injective : Function.Injective (var : X → CommOmegaWord X Ω) :=
  ofPrime_injective.comp CommOmegaPrime.var_injective

@[simp] lemma var_inj {x y : X} : var (Ω := Ω) x = var y ↔ x = y :=
  var_injective.eq_iff

@[simp] lemma op_inj {t : ℕ+} {θ₁ θ₂ : Ω t} {f₁ f₂ : Fin t → CommOmegaWord X Ω} :
    op θ₁ f₁ = op θ₂ f₂ ↔ θ₁ = θ₂ ∧ f₁ = f₂ := by
  rw [op, op, ofPrime_inj, CommOmegaPrime.op_inj]

@[simp] lemma var_ne_op (x : X) {t : ℕ+} (θ : Ω t) (f : Fin t → CommOmegaWord X Ω) :
    var x ≠ op θ f :=
  fun h ↦ CommOmegaPrime.var_ne_op x θ f (ofPrime_injective h)

@[simp] lemma op_ne_var {t : ℕ+} (θ : Ω t) (f : Fin t → CommOmegaWord X Ω) (x : X) :
    op θ f ≠ var x :=
  (var_ne_op x θ f).symm

@[simp] lemma ofPrime_ne_mul (p : CommOmegaPrime X Ω) (u v : CommOmegaWord X Ω) :
    ofPrime p ≠ u * v := by
  intro h
  have hcard := congrArg Multiset.card (congrArg factors h)
  simp only [factors_ofPrime, Multiset.card_singleton, factors_mul, Multiset.card_add] at hcard
  have hu := Multiset.card_pos.mpr (factors_ne_zero u)
  have hv := Multiset.card_pos.mpr (factors_ne_zero v)
  omega

/-- `CommOmegaWord X Ω` is cancellative under multiplication. -/
instance instIsCancelMul : IsCancelMul (CommOmegaWord X Ω) where
  mul_left_cancel a b c h := by
    apply factors_injective
    have h' := congrArg factors h
    simp only [factors_mul] at h'
    exact add_left_cancel h'
  mul_right_cancel a b c h := by
    apply factors_injective
    have h' := congrArg factors h
    simp only [factors_mul] at h'
    exact add_right_cancel h'

/-- Internal helper converting a non-empty list of raw primes into a raw word. -/
def rawWordOfList : (l : List (RawPrime X Ω)) → l ≠ [] → RawWord X Ω
  | p :: ps, _ => (p, ps)

@[simp] private lemma rawWordOfList_cons_eq (l : List (RawPrime X Ω)) (hl : l ≠ []) :
    (rawWordOfList l hl).1 :: (rawWordOfList l hl).2 = l := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons p ps => rfl

/-- Internal helper reconstructing a word from a non-empty list of prime factors. -/
noncomputable def ofFactorsList (l : List (CommOmegaPrime X Ω)) (hl : l ≠ []) :
    CommOmegaWord X Ω :=
  mkWord X Ω
    (rawWordOfList (l.map (@Quotient.out _ (primeSetoid X Ω)))
      (mt List.map_eq_nil_iff.mp hl))

lemma ofFactorsList_congr {l₁ l₂ : List (CommOmegaPrime X Ω)} (hp : l₁.Perm l₂)
    (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ []) :
    ofFactorsList l₁ hl₁ = ofFactorsList l₂ hl₂ := by
  apply Quotient.sound
  refine ⟨l₁.map (@Quotient.out _ (primeSetoid X Ω)), ?_, ?_⟩
  · rw [rawWordOfList_cons_eq]
    exact List.forall₂_same.mpr fun p _ ↦ primeRel_refl p
  · rw [rawWordOfList_cons_eq]
    exact hp.map _

/-- Internal optional reconstruction from a list of prime factors. -/
noncomputable def ofFactorsOptList : List (CommOmegaPrime X Ω) → Option (CommOmegaWord X Ω)
  | [] => none
  | p :: ps => some (ofFactorsList (p :: ps) (List.cons_ne_nil p ps))

lemma ofFactorsOptList_congr {l₁ l₂ : List (CommOmegaPrime X Ω)} (hp : l₁.Perm l₂) :
    ofFactorsOptList l₁ = ofFactorsOptList l₂ := by
  cases l₁ with
  | nil =>
    obtain rfl : l₂ = [] := hp.symm.eq_nil
    rfl
  | cons a as =>
    cases l₂ with
    | nil => exact absurd hp.eq_nil (List.cons_ne_nil a as)
    | cons b bs => exact congrArg some (ofFactorsList_congr hp _ _)

/-- Reconstruct a word from a non-empty multiset of prime factors. -/
noncomputable def ofFactors (m : Multiset (CommOmegaPrime X Ω)) (hm : m ≠ 0) :
    CommOmegaWord X Ω :=
  (Quotient.lift ofFactorsOptList (fun _ _ hp ↦ ofFactorsOptList_congr hp) m).get
    (by
      induction m using Quotient.inductionOn with
      | _ l =>
        cases l with
        | nil => exact (hm rfl).elim
        | cons a as => rfl)

private lemma map_mkPrime_out (l : List (CommOmegaPrime X Ω)) :
    (l.map (@Quotient.out _ (primeSetoid X Ω))).map (mkPrime X Ω) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => exact congrArg₂ List.cons (@Quotient.out_eq _ (primeSetoid X Ω) x) ih

@[simp] lemma factors_ofFactors (m : Multiset (CommOmegaPrime X Ω)) (hm : m ≠ 0) :
    (ofFactors m hm).factors = m := by
  induction m using Quotient.inductionOn with
  | _ l =>
    cases l with
    | nil => exact (hm rfl).elim
    | cons a as =>
      change rawFactors
        (rawWordOfList ((a :: as).map (@Quotient.out _ (primeSetoid X Ω)))
          (mt List.map_eq_nil_iff.mp (List.cons_ne_nil a as))) =
        Multiset.ofList (a :: as)
      dsimp [rawFactors]
      rw [rawWordOfList_cons_eq, map_mkPrime_out]

@[simp] lemma ofFactors_factors (u : CommOmegaWord X Ω) :
    ofFactors u.factors (factors_ne_zero u) = u :=
  factors_injective (factors_ofFactors u.factors (factors_ne_zero u))

/-- Canonical equivalence between `CommOmegaWord X Ω` and non-empty finite multisets of
prime factors `CommOmegaPrime X Ω`. -/
noncomputable def factorsEquiv :
    CommOmegaWord X Ω ≃ {m : Multiset (CommOmegaPrime X Ω) // m ≠ 0} where
  toFun u := ⟨u.factors, factors_ne_zero u⟩
  invFun m := ofFactors m.1 m.2
  left_inv u := ofFactors_factors u
  right_inv m := Subtype.ext (factors_ofFactors m.1 m.2)

/-- Structural induction principle for `CommOmegaWord X Ω`. -/
@[elab_as_elim]
theorem induction_on {motive : CommOmegaWord X Ω → Prop} (u : CommOmegaWord X Ω)
    (hvar : ∀ x : X, motive (var x))
    (hop : ∀ {t : ℕ+} (θ : Ω t) (args : Fin t → CommOmegaWord X Ω),
      (∀ i, motive (args i)) → motive (op θ args))
    (hmul : ∀ u v, motive u → motive v → motive (u * v)) : motive u := by
  induction u using Quotient.ind with
  | _ r =>
    refine @RawPrime.rec_1 X Ω
      (fun p ↦ motive (ofPrime (mkPrime X Ω p)))
      (fun w ↦ motive (mkWord X Ω w))
      (fun l ↦ ∀ hl : l ≠ [], motive (mkWord X Ω (rawWordOfList l hl)))
      (fun x ↦ hvar x)
      (fun {t} θ args ih ↦ ?_)
      (fun {fst snd} h₁ h₂ ↦ ?_)
      (fun h0 ↦ (h0 rfl).elim)
      (fun {head tail} h₁ h₂ hl ↦ ?_)
      r
    · rw [← CommOmegaPrime.op_eq_mk]
      exact hop θ (fun i ↦ mkWord X Ω (args i)) ih
    · cases snd with
      | nil => exact h₁
      | cons b bs =>
        have hmul_eq : mkWord X Ω (fst, b :: bs) =
            ofPrime (mkPrime X Ω fst) * mkWord X Ω (b, bs) := rfl
        rw [hmul_eq]
        exact hmul _ _ h₁ (h₂ (List.cons_ne_nil b bs))
    · cases tail with
      | nil => exact h₁
      | cons b bs =>
        have hmul_eq : mkWord X Ω (rawWordOfList (head :: b :: bs) hl) =
            ofPrime (mkPrime X Ω head) * mkWord X Ω (b, bs) := rfl
        rw [hmul_eq]
        exact hmul _ _ h₁ (h₂ (List.cons_ne_nil b bs))

/-- Structural induction principle for `CommOmegaPrime X Ω`. -/
@[elab_as_elim]
theorem prime_induction_on {motive : CommOmegaPrime X Ω → Prop} (p : CommOmegaPrime X Ω)
    (hvar : ∀ x : X, motive (CommOmegaPrime.var x))
    (hop : ∀ {t : ℕ+} (θ : Ω t) (args : Fin t → CommOmegaWord X Ω),
      (∀ i, ∀ q ∈ (args i).factors, motive q) → motive (CommOmegaPrime.op θ args)) :
    motive p := by
  induction p using Quotient.ind with
  | _ r =>
    refine RawPrime.rec
      (motive_1 := fun q ↦ motive (mkPrime X Ω q))
      (motive_2 := fun w ↦ ∀ q ∈ (mkWord X Ω w).factors, motive q)
      (motive_3 := fun l ↦ ∀ q ∈ l.map (mkPrime X Ω), motive q)
      (fun x ↦ hvar x)
      (fun {t} θ args ih ↦ ?_)
      (fun {fst snd} h₁ h₂ q hq ↦ ?_)
      (fun q hq ↦ by simp at hq)
      (fun {head tail} h₁ h₂ q hq ↦ ?_)
      r
    · rw [← CommOmegaPrime.op_eq_mk]
      exact hop θ (fun i ↦ mkWord X Ω (args i)) ih
    · change q ∈ Multiset.ofList ((fst :: snd).map (mkPrime X Ω)) at hq
      rw [Multiset.mem_coe, List.map_cons, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact h₁
      · exact h₂ q hq
    · simp only [List.map_cons, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact h₁
      · exact h₂ q hq

/-! ### 2. Generalized structural recursion (`foldWord`) -/

private lemma list_perm_foldl_withOne {α : Type*} {M : Type*} [CommSemigroup M]
    (g : α → WithOne M) {l₁ l₂ : List α} (hp : l₁.Perm l₂) (s : WithOne M) :
    l₁.foldl (fun acc x ↦ acc * g x) s = l₂.foldl (fun acc x ↦ acc * g x) s := by
  induction hp generalizing s with
  | nil => rfl
  | cons x _ ih => simp only [List.foldl_cons]; exact ih (s * g x)
  | swap x y l => simp only [List.foldl_cons, mul_assoc, mul_comm (g y) (g x)]
  | trans _ _ ih₁ ih₂ => exact (ih₁ s).trans (ih₂ s)

private lemma coe_foldl_eq_foldl_withOne {α : Type*} {M : Type*} [CommSemigroup M]
    (f : α → M) (a : α) (l : List α) :
    WithOne.coe (l.foldl (fun acc x ↦ acc * f x) (f a)) =
      (a :: l).foldl (fun acc x ↦ acc * WithOne.coe (f x)) 1 := by
  rw [List.foldl_cons, one_mul]
  generalize f a = s
  induction l generalizing s with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rw [← WithOne.coe_mul, ih]

/-- Internal raw prime fold helper. -/
noncomputable def rawPrimeFold {M : Type w} [CommSemigroup M]
    (fVar : X → M) (fOp : {t : ℕ+} → Ω t → (Fin t → M) → M) :
    RawPrime X Ω → M :=
  RawPrime.rec
    (motive_1 := fun _ ↦ M) (motive_2 := fun _ ↦ M) (motive_3 := fun _ ↦ M → M)
    fVar (fun θ _ ih ↦ fOp θ ih) (fun _ _ m₁ m₂ ↦ m₂ m₁) (fun acc ↦ acc)
    (fun _ _ m₁ m₂ acc ↦ m₂ (acc * m₁))

/-- Internal raw word fold helper. -/
noncomputable def rawWordFold {M : Type w} [CommSemigroup M]
    (fVar : X → M) (fOp : {t : ℕ+} → Ω t → (Fin t → M) → M)
    (u : RawWord X Ω) : M :=
  u.2.foldl (fun acc q ↦ acc * rawPrimeFold fVar fOp q) (rawPrimeFold fVar fOp u.1)

private lemma rawPrimeFold_rec1_eq {M : Type w} [CommSemigroup M]
    (fVar : X → M) (fOp : {t : ℕ+} → Ω t → (Fin t → M) → M)
    (w : RawWord X Ω) :
    @RawPrime.rec_1 X Ω (fun _ ↦ M) (fun _ ↦ M) (fun _ ↦ M → M)
      fVar (fun θ _ ih ↦ fOp θ ih) (fun _ _ m₁ m₂ ↦ m₂ m₁) (fun acc ↦ acc)
      (fun _ _ m₁ m₂ acc ↦ m₂ (acc * m₁)) w =
      rawWordFold fVar fOp w := by
  refine @RawPrime.rec_1 X Ω
    (fun _ ↦ True)
    (fun w' ↦ @RawPrime.rec_1 X Ω (fun _ ↦ M) (fun _ ↦ M) (fun _ ↦ M → M)
      fVar (fun θ _ ih ↦ fOp θ ih) (fun _ _ m₁ m₂ ↦ m₂ m₁) (fun acc ↦ acc)
      (fun _ _ m₁ m₂ acc ↦ m₂ (acc * m₁)) w' = rawWordFold fVar fOp w')
    (fun l ↦ ∀ s : M, @RawPrime.rec_2 X Ω (fun _ ↦ M) (fun _ ↦ M) (fun _ ↦ M → M)
      fVar (fun θ _ ih ↦ fOp θ ih) (fun _ _ m₁ m₂ ↦ m₂ m₁) (fun acc ↦ acc)
      (fun _ _ m₁ m₂ acc ↦ m₂ (acc * m₁)) l s =
      l.foldl (fun acc q ↦ acc * rawPrimeFold fVar fOp q) s)
    (fun _ ↦ trivial) (fun _ _ _ ↦ trivial)
    (fun {fst _} _ h₂ ↦ h₂ (rawPrimeFold fVar fOp fst))
    (fun _ ↦ rfl) (fun {head _} _ h₂ s ↦ h₂ (s * rawPrimeFold fVar fOp head)) w

private lemma rawPrimeFold_op_eq {M : Type w} [CommSemigroup M]
    (fVar : X → M) (fOp : {t : ℕ+} → Ω t → (Fin t → M) → M)
    {t : ℕ+} (θ : Ω t) (args : Fin t → RawWord X Ω) :
    rawPrimeFold fVar fOp (.op θ args) =
      fOp θ (fun i ↦ rawWordFold fVar fOp (args i)) :=
  congrArg (fOp θ) (funext fun i ↦ rawPrimeFold_rec1_eq fVar fOp (args i))

private lemma foldl_withOne_congr {α : Type*} {M : Type*} [CommSemigroup M]
    (g : α → M) {r : α → α → Prop} :
    ∀ {l₁ l₂ : List α}, (∀ a ∈ l₁, ∀ b, r a b → g a = g b) → List.Forall₂ r l₁ l₂ →
      ∀ s : WithOne M,
        l₁.foldl (fun acc x ↦ acc * WithOne.coe (g x)) s =
          l₂.foldl (fun acc x ↦ acc * WithOne.coe (g x)) s
  | _, _, _, .nil, _ => rfl
  | _, _, hg, .cons hab hrest, s => by
    simp only [List.foldl_cons, hg _ List.mem_cons_self _ hab]
    exact foldl_withOne_congr g (fun a ha ↦ hg a (List.mem_cons_of_mem _ ha)) hrest _

private lemma rawPrimeFold_eq {M : Type w} [CommSemigroup M]
    (fVar : X → M) (fOp : {t : ℕ+} → Ω t → (Fin t → M) → M) :
    ∀ {p q : RawPrime X Ω}, PrimeRel p q →
      rawPrimeFold fVar fOp p = rawPrimeFold fVar fOp q := by
  intro p q h
  exact (RawPrime.rec
    (motive_1 := fun a ↦ ∀ b, PrimeRel a b →
      rawPrimeFold fVar fOp a = rawPrimeFold fVar fOp b)
    (motive_2 := fun w ↦ ∀ a ∈ w.1 :: w.2, ∀ b, PrimeRel a b →
      rawPrimeFold fVar fOp a = rawPrimeFold fVar fOp b)
    (motive_3 := fun l ↦ ∀ a ∈ l, ∀ b, PrimeRel a b →
      rawPrimeFold fVar fOp a = rawPrimeFold fVar fOp b)
    (fun x b h ↦ by cases b with | var y => exact congrArg fVar h | op _ _ => exact False.elim h)
    (fun {t₁} θ₁ f₁ ih b h ↦ by
      cases b with
      | var _ => exact False.elim h
      | op θ₂ f₂ =>
        change PrimeRel _ _ at h
        rw [primeRel_op_op] at h
        rcases h with ⟨ht, hθ, hf⟩
        cases ht
        cases hθ
        rw [rawPrimeFold_op_eq, rawPrimeFold_op_eq]
        congr 1
        ext i
        rcases hf i with ⟨l', hfa, hperm⟩
        apply WithOne.coe_inj.mp
        dsimp only [rawWordFold]
        rw [coe_foldl_eq_foldl_withOne (rawPrimeFold fVar fOp),
          coe_foldl_eq_foldl_withOne (rawPrimeFold fVar fOp)]
        exact (foldl_withOne_congr (rawPrimeFold fVar fOp) (ih i) hfa 1).trans
          (list_perm_foldl_withOne (fun x ↦ WithOne.coe (rawPrimeFold fVar fOp x)) hperm 1))
    (fun {_ _} h₁ h₂ ↦ mem_cons_rel_step h₁ h₂)
    (fun a ha ↦ by simp at ha)
    (fun {_ _} h₁ h₂ ↦ mem_cons_rel_step h₁ h₂)
    p) q h

lemma rawWordFold_congr {M : Type w} [CommSemigroup M]
    (fVar : X → M) (fOp : {t : ℕ+} → Ω t → (Fin t → M) → M) :
    ∀ {u v : RawWord X Ω}, WordRel u v → rawWordFold fVar fOp u = rawWordFold fVar fOp v := by
  rintro ⟨p₁, ps₁⟩ ⟨p₂, ps₂⟩ ⟨l', hfa, hperm⟩
  apply WithOne.coe_inj.mp
  dsimp only [rawWordFold]
  rw [coe_foldl_eq_foldl_withOne (rawPrimeFold fVar fOp),
    coe_foldl_eq_foldl_withOne (rawPrimeFold fVar fOp)]
  exact (foldl_withOne_congr (rawPrimeFold fVar fOp)
    (fun _ _ _ h ↦ rawPrimeFold_eq fVar fOp h) hfa 1).trans
    (list_perm_foldl_withOne (fun x ↦ WithOne.coe (rawPrimeFold fVar fOp x)) hperm 1)

/-- Generalized structural recursion on `CommOmegaWord X Ω` into any commutative semigroup `M`
equipped with $t$-ary operations. -/
noncomputable def foldWord {M : Type w} [CommSemigroup M]
    (fVar : X → M) (fOp : {t : ℕ+} → Ω t → (Fin t → M) → M)
    (u : CommOmegaWord X Ω) : M :=
  Quotient.lift (rawWordFold fVar fOp) (fun _ _ h ↦ rawWordFold_congr fVar fOp h) u

@[simp] lemma foldWord_var {M : Type w} [CommSemigroup M]
    (fVar : X → M) (fOp : {t : ℕ+} → Ω t → (Fin t → M) → M) (x : X) :
    foldWord fVar fOp (var x) = fVar x := by rfl

@[simp] lemma foldWord_op {M : Type w} [CommSemigroup M]
    (fVar : X → M) (fOp : {t : ℕ+} → Ω t → (Fin t → M) → M)
    {t : ℕ+} (θ : Ω t) (args : Fin t → CommOmegaWord X Ω) :
    foldWord fVar fOp (op θ args) = fOp θ (fun i ↦ foldWord fVar fOp (args i)) := by
  change rawPrimeFold fVar fOp
    (.op θ fun i ↦ @Quotient.out (RawWord X Ω) (wordSetoid X Ω) (args i)) = _
  rw [rawPrimeFold_op_eq]
  congr 1
  ext i
  exact congrArg (foldWord fVar fOp) (@Quotient.out_eq (RawWord X Ω) (wordSetoid X Ω) (args i))

@[simp] lemma foldWord_mul {M : Type w} [CommSemigroup M]
    (fVar : X → M) (fOp : {t : ℕ+} → Ω t → (Fin t → M) → M)
    (u v : CommOmegaWord X Ω) :
    foldWord fVar fOp (u * v) = foldWord fVar fOp u * foldWord fVar fOp v := by
  induction u using Quotient.ind with
  | _ u =>
    induction v using Quotient.ind with
    | _ v =>
      rcases u with ⟨p₁, ps₁⟩
      rcases v with ⟨p₂, ps₂⟩
      change (ps₁ ++ p₂ :: ps₂).foldl (fun acc q ↦ acc * rawPrimeFold fVar fOp q)
          (rawPrimeFold fVar fOp p₁) =
        ps₁.foldl (fun acc q ↦ acc * rawPrimeFold fVar fOp q)
          (rawPrimeFold fVar fOp p₁) *
        ps₂.foldl (fun acc q ↦ acc * rawPrimeFold fVar fOp q)
          (rawPrimeFold fVar fOp p₂)
      rw [List.foldl_append, List.foldl_cons]
      generalize ps₁.foldl (fun acc q ↦ acc * rawPrimeFold fVar fOp q)
          (rawPrimeFold fVar fOp p₁) = s
      generalize rawPrimeFold fVar fOp p₂ = t
      induction ps₂ generalizing t with
      | nil => rfl
      | cons c cs ih =>
        simp only [List.foldl_cons, mul_assoc]
        exact ih (t * rawPrimeFold fVar fOp c)

lemma foldWord_unique {M : Type w} [CommSemigroup M]
    (fVar : X → M) (fOp : {t : ℕ+} → Ω t → (Fin t → M) → M)
    (g : CommOmegaWord X Ω → M)
    (hvar : ∀ x, g (var x) = fVar x)
    (hop : ∀ {t : ℕ+} (θ : Ω t) (args : Fin t → CommOmegaWord X Ω),
      g (op θ args) = fOp θ (fun i ↦ g (args i)))
    (hmul : ∀ u v, g (u * v) = g u * g v)
    (u : CommOmegaWord X Ω) :
    g u = foldWord fVar fOp u := by
  induction u using induction_on with
  | hvar x => simp [hvar]
  | hop θ args ih => simp [hop, ih]
  | hmul u v ihu ihv => simp [hmul, ihu, ihv]

/-! ### 3. Breadth, depth, degrees, and inductive level filtration -/

/-- Breadth `bre(u)` of a commutative $\Omega$-word: the number of prime factors in
$X \cup \Omega(\mathcal{Q}(X))$. -/
def bre (u : CommOmegaWord X Ω) : ℕ :=
  u.factors.card

lemma bre_def (u : CommOmegaWord X Ω) : u.bre = u.factors.card := by rfl

lemma bre_pos (u : CommOmegaWord X Ω) : 0 < u.bre :=
  Multiset.card_pos.mpr (factors_ne_zero u)

@[simp] lemma bre_ofPrime (p : CommOmegaPrime X Ω) : (ofPrime p).bre = 1 := by
  simp [bre]

@[simp] lemma bre_var (x : X) : (var (Ω := Ω) x).bre = 1 :=
  bre_ofPrime _

@[simp] lemma bre_op {t : ℕ+} (θ : Ω t) (args : Fin t → CommOmegaWord X Ω) :
    (op θ args).bre = 1 :=
  bre_ofPrime _

@[simp] lemma bre_mul (u v : CommOmegaWord X Ω) : (u * v).bre = u.bre + v.bre := by
  simp [bre]

lemma eq_ofPrime_of_bre_eq_one {u : CommOmegaWord X Ω} (hu : u.bre = 1) :
    ∃ p : CommOmegaPrime X Ω, u = ofPrime p := by
  rw [bre, Multiset.card_eq_one] at hu
  rcases hu with ⟨p, hp⟩
  exact ⟨p, factors_injective (by simpa using hp)⟩

/-- Internal `max`-semigroup carrier for computing word depth. -/
structure MaxNatSemigroup where
  /-- Underlying natural number value. -/
  val : ℕ

/-- `MaxNatSemigroup` forms a commutative semigroup under `max`. -/
instance instCommSemigroupMaxNat : CommSemigroup MaxNatSemigroup where
  mul a b := ⟨max a.val b.val⟩
  mul_assoc a b c := congrArg MaxNatSemigroup.mk (max_assoc a.val b.val c.val)
  mul_comm a b := congrArg MaxNatSemigroup.mk (max_comm a.val b.val)

/-- Depth `dep(u)` of a commutative $\Omega$-word: $0$ on variables,
$1 + \max_i \mathrm{dep}(u_i)$ on operator applications, and
$\max(\mathrm{dep}(u), \mathrm{dep}(v))$ on products. -/
noncomputable def dep (u : CommOmegaWord X Ω) : ℕ :=
  (foldWord (M := MaxNatSemigroup) (fun _ ↦ ⟨0⟩)
    (fun _ args ↦ ⟨1 + Finset.univ.sup fun i ↦ (args i).val⟩) u).val

@[simp] lemma dep_var (x : X) : (var (Ω := Ω) x).dep = 0 := by
  simp only [dep, foldWord_var]

@[simp] lemma dep_op {t : ℕ+} (θ : Ω t) (args : Fin t → CommOmegaWord X Ω) :
    (op θ args).dep = 1 + Finset.univ.sup (fun i : Fin t ↦ (args i).dep) := by
  simp [dep]

@[simp] lemma dep_mul (u v : CommOmegaWord X Ω) :
    (u * v).dep = max u.dep v.dep := by
  simp [dep]
  rfl

/-- Level-$n$ prime set $\Gamma_n$:
$\Gamma_0 = X$ and $\Gamma_{n+1} = X \cup \Omega(\mathcal{Q}_n)$. -/
def primeLevel (X : Type u) (Ω : ℕ+ → Type v) : ℕ → Set (CommOmegaPrime X Ω)
  | 0 => Set.range CommOmegaPrime.var
  | n + 1 => Set.range CommOmegaPrime.var ∪
      {p | ∃ (t : ℕ+) (θ : Ω t) (args : Fin t → CommOmegaWord X Ω),
        p = CommOmegaPrime.op θ args ∧
          ∀ i, ∀ q ∈ (args i).factors, q ∈ primeLevel X Ω n}

/-- Level-$n$ word set $\mathcal{Q}_n = CS(\Gamma_n)$. -/
def wordLevel (X : Type u) (Ω : ℕ+ → Type v) (n : ℕ) : Set (CommOmegaWord X Ω) :=
  {u | ∀ p ∈ u.factors, p ∈ primeLevel X Ω n}

lemma mem_wordLevel_iff (X : Type u) (Ω : ℕ+ → Type v) (n : ℕ)
    (u : CommOmegaWord X Ω) :
    u ∈ wordLevel X Ω n ↔ ∀ p ∈ u.factors, p ∈ primeLevel X Ω n := by rfl

@[simp] lemma mem_primeLevel_zero (X : Type u) (Ω : ℕ+ → Type v) (p : CommOmegaPrime X Ω) :
    p ∈ primeLevel X Ω 0 ↔ p ∈ Set.range CommOmegaPrime.var := by rfl

lemma mem_primeLevel_succ (X : Type u) (Ω : ℕ+ → Type v) (n : ℕ)
    (p : CommOmegaPrime X Ω) :
    p ∈ primeLevel X Ω (n + 1) ↔ p ∈ Set.range CommOmegaPrime.var ∨
      ∃ (t : ℕ+) (θ : Ω t) (args : Fin t → CommOmegaWord X Ω),
        p = CommOmegaPrime.op θ args ∧ ∀ i, args i ∈ wordLevel X Ω n := by rfl

lemma mem_wordLevel_iff_dep_le {u : CommOmegaWord X Ω} {n : ℕ} :
    u ∈ wordLevel X Ω n ↔ u.dep ≤ n := by
  induction u using induction_on generalizing n with
  | hvar x =>
    cases n <;> simp [mem_wordLevel_iff, mem_primeLevel_zero, mem_primeLevel_succ]
  | @hop t θ args ih =>
    cases n with
    | zero =>
      simp [mem_wordLevel_iff]
    | succ m =>
      simp only [mem_wordLevel_iff, factors_op, Multiset.mem_singleton, forall_eq,
        mem_primeLevel_succ, Set.mem_range, CommOmegaPrime.var_ne_op, exists_false, false_or,
        dep_op]
      constructor
      · rintro ⟨t', θ', args', hEq, hargs⟩
        rw [CommOmegaPrime.op_inj_iff] at hEq
        rcases hEq with ⟨ht, hθ, hfun⟩
        cases ht
        cases hθ
        have hfun' : args = args' := funext hfun
        cases hfun'
        have hsup : (Finset.univ.sup fun i : Fin t ↦ (args i).dep) ≤ m :=
          Finset.sup_le fun i _ ↦ (ih i).mp (hargs i)
        omega
      · intro hle
        refine ⟨t, θ, args, rfl, fun i ↦ (ih i).mpr ?_⟩
        have hi : (args i).dep ≤ Finset.univ.sup (fun j : Fin t ↦ (args j).dep) :=
          Finset.le_sup (f := fun j : Fin t ↦ (args j).dep) (Finset.mem_univ i)
        omega
  | hmul u v ihu ihv =>
    simp only [mem_wordLevel_iff, factors_mul, Multiset.mem_add, dep_mul, Nat.max_le]
    constructor
    · intro h
      exact ⟨ihu.mp fun p hp ↦ h p (Or.inl hp), ihv.mp fun p hp ↦ h p (Or.inr hp)⟩
    · rintro ⟨hu, hv⟩ p (hp | hp)
      · exact ihu.mpr hu p hp
      · exact ihv.mpr hv p hp

lemma iUnion_wordLevel_eq_univ (X : Type u) (Ω : ℕ+ → Type v) :
    (⋃ n : ℕ, wordLevel X Ω n) = Set.univ := by
  ext u
  simp only [Set.mem_iUnion, mem_wordLevel_iff_dep_le, Set.mem_univ, iff_true]
  exact ⟨u.dep, le_rfl⟩

/-- Variable degree `deg(u)` of a commutative $\Omega$-word: number of generator occurrences
from `X` in `u`. -/
noncomputable def deg (u : CommOmegaWord X Ω) : ℕ :=
  Multiplicative.toAdd (foldWord (fun _ ↦ Multiplicative.ofAdd 1)
    (fun _ args ↦ Multiplicative.ofAdd (∑ i, Multiplicative.toAdd (args i))) u)

@[simp] lemma deg_var (x : X) : (var (Ω := Ω) x).deg = 1 := by
  simp only [deg, foldWord_var, toAdd_ofAdd]

@[simp] lemma deg_op {t : ℕ+} (θ : Ω t) (args : Fin t → CommOmegaWord X Ω) :
    (op θ args).deg = ∑ i, (args i).deg := by
  simp [deg]

@[simp] lemma deg_mul (u v : CommOmegaWord X Ω) : (u * v).deg = u.deg + v.deg := by
  simp [deg]

lemma deg_pos (u : CommOmegaWord X Ω) : 0 < u.deg := by
  induction u using induction_on with
  | hvar _ => simp
  | hop θ args ih =>
    rw [deg_op]
    exact Finset.sum_pos (fun i _ ↦ ih i) Finset.univ_nonempty
  | hmul u v ihu _ =>
    rw [deg_mul]
    exact Nat.add_pos_left ihu _

lemma bre_le_deg (u : CommOmegaWord X Ω) : u.bre ≤ u.deg := by
  induction u using induction_on with
  | hvar _ => simp
  | hop θ args _ =>
    rw [bre_op]
    exact deg_pos (op θ args)
  | hmul u v ihu ihv =>
    rw [bre_mul, deg_mul]
    exact Nat.add_le_add ihu ihv

/-- Total number of operator nodes `degOp(u)` in a commutative $\Omega$-word `u`. -/
noncomputable def degOp (u : CommOmegaWord X Ω) : ℕ :=
  Multiplicative.toAdd (foldWord (fun _ ↦ Multiplicative.ofAdd 0)
    (fun _ args ↦ Multiplicative.ofAdd (1 + ∑ i, Multiplicative.toAdd (args i))) u)

@[simp] lemma degOp_var (x : X) : (var (Ω := Ω) x).degOp = 0 := by
  simp only [degOp, foldWord_var, toAdd_ofAdd]

@[simp] lemma degOp_op {t : ℕ+} (θ : Ω t) (args : Fin t → CommOmegaWord X Ω) :
    (op θ args).degOp = 1 + ∑ i, (args i).degOp := by
  simp [degOp]

@[simp] lemma degOp_mul (u v : CommOmegaWord X Ω) :
    (u * v).degOp = u.degOp + v.degOp := by
  simp [degOp]

lemma degOp_lt_op {t : ℕ+} (θ : Ω t) (args : Fin t → CommOmegaWord X Ω) (i : Fin t) :
    (args i).degOp < (op θ args).degOp := by
  rw [degOp_op]
  have hle : (args i).degOp ≤ ∑ j : Fin t, (args j).degOp :=
    Finset.single_le_sum (f := fun j : Fin t ↦ (args j).degOp)
      (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Number of $P$-type operator nodes `degP(u)` selected by a predicate `isP`. -/
noncomputable def degP (isP : {t : ℕ+} → Ω t → Bool) (u : CommOmegaWord X Ω) : ℕ :=
  Multiplicative.toAdd (foldWord (fun _ ↦ Multiplicative.ofAdd 0)
    (fun θ args ↦ Multiplicative.ofAdd
      ((if isP θ then 1 else 0) + ∑ i, Multiplicative.toAdd (args i))) u)

@[simp] lemma degP_var (isP : {t : ℕ+} → Ω t → Bool) (x : X) :
    (var (Ω := Ω) x).degP isP = 0 := by
  simp only [degP, foldWord_var, toAdd_ofAdd]

@[simp] lemma degP_op (isP : {t : ℕ+} → Ω t → Bool) {t : ℕ+} (θ : Ω t)
    (args : Fin t → CommOmegaWord X Ω) :
    (op θ args).degP isP = (if isP θ then 1 else 0) + ∑ i, (args i).degP isP := by
  simp [degP]

@[simp] lemma degP_mul (isP : {t : ℕ+} → Ω t → Bool) (u v : CommOmegaWord X Ω) :
    (u * v).degP isP = u.degP isP + v.degP isP := by
  simp [degP]

lemma degP_eq_zero_of_forall_false {isP : {t : ℕ+} → Ω t → Bool}
    (hisP : ∀ {t : ℕ+} (θ : Ω t), isP θ = false) (u : CommOmegaWord X Ω) :
    u.degP isP = 0 := by
  induction u using induction_on with
  | hvar _ => simp
  | hop θ args ih => simp [hisP θ, ih]
  | hmul u v ihu ihv => simp [ihu, ihv]

/-- Internal accumulator tracking $P$-operator count and incomparable $P$-pair count. -/
@[ext] structure PIncompAccum where
  /-- Total number of $P$-operator nodes. -/
  degPVal : ℕ
  /-- Total number of incomparable pairs of $P$-operator nodes. -/
  incompVal : ℕ

/-- `PIncompAccum` forms a commutative semigroup under parallel composition. -/
instance instCommSemigroupPIncompAccum : CommSemigroup PIncompAccum where
  mul a b := ⟨a.degPVal + b.degPVal, a.incompVal + b.incompVal + a.degPVal * b.degPVal⟩
  mul_assoc a b c := PIncompAccum.ext (Nat.add_assoc _ _ _)
    (show (a.incompVal + b.incompVal + a.degPVal * b.degPVal) + c.incompVal +
      (a.degPVal + b.degPVal) * c.degPVal =
      a.incompVal + (b.incompVal + c.incompVal + b.degPVal * c.degPVal) +
      a.degPVal * (b.degPVal + c.degPVal) by ring)
  mul_comm a b := PIncompAccum.ext (Nat.add_comm _ _)
    (show a.incompVal + b.incompVal + a.degPVal * b.degPVal =
      b.incompVal + a.incompVal + b.degPVal * a.degPVal by ring)

/-- Internal accumulator step for `pIncomp`. -/
def pIncompStep (isP : {t : ℕ+} → Ω t → Bool) {t : ℕ+} (θ : Ω t)
    (args : Fin t → PIncompAccum) : PIncompAccum :=
  ⟨(if isP θ then 1 else 0) + ∑ i, (args i).degPVal,
   ∑ i, (args i).incompVal +
     ∑ ij ∈ Finset.univ.filter (fun ij : Fin t × Fin t ↦ ij.1 < ij.2),
       (args ij.1).degPVal * (args ij.2).degPVal⟩

private lemma foldWord_pIncomp_fst (isP : {t : ℕ+} → Ω t → Bool) (u : CommOmegaWord X Ω) :
    (foldWord (M := PIncompAccum) (fun _ ↦ ⟨0, 0⟩) (pIncompStep isP) u).degPVal =
      u.degP isP := by
  induction u using induction_on with
  | hvar _ => simp
  | hop θ args ih =>
    simp only [foldWord_op, pIncompStep, degP_op]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ ih i
  | hmul u v ihu ihv =>
    simp only [foldWord_mul, degP_mul, ← ihu, ← ihv]
    rfl

/-- Number of incomparable $P$-node pairs `pIncomp(u)` in a commutative $\Omega$-word `u`. -/
noncomputable def pIncomp (isP : {t : ℕ+} → Ω t → Bool) (u : CommOmegaWord X Ω) : ℕ :=
  (foldWord (M := PIncompAccum) (fun _ ↦ ⟨0, 0⟩) (pIncompStep isP) u).incompVal

@[simp] lemma pIncomp_var (isP : {t : ℕ+} → Ω t → Bool) (x : X) :
    (var (Ω := Ω) x).pIncomp isP = 0 := by
  simp only [pIncomp, foldWord_var]

@[simp] lemma pIncomp_op (isP : {t : ℕ+} → Ω t → Bool) {t : ℕ+} (θ : Ω t)
    (args : Fin t → CommOmegaWord X Ω) :
    (op θ args).pIncomp isP = ∑ i, (args i).pIncomp isP +
      ∑ ij ∈ Finset.univ.filter (fun ij : Fin t × Fin t ↦ ij.1 < ij.2),
        (args ij.1).degP isP * (args ij.2).degP isP := by
  simp only [pIncomp, foldWord_op, pIncompStep]
  congr 1
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [foldWord_pIncomp_fst, foldWord_pIncomp_fst]

@[simp] lemma pIncomp_mul (isP : {t : ℕ+} → Ω t → Bool) (u v : CommOmegaWord X Ω) :
    (u * v).pIncomp isP =
      u.pIncomp isP + v.pIncomp isP + u.degP isP * v.degP isP := by
  simp only [pIncomp, foldWord_mul]
  change _ + _ +
    (foldWord (M := PIncompAccum) (fun _ ↦ ⟨0, 0⟩) (pIncompStep isP) u).degPVal *
    (foldWord (M := PIncompAccum) (fun _ ↦ ⟨0, 0⟩) (pIncompStep isP) v).degPVal = _
  rw [foldWord_pIncomp_fst, foldWord_pIncomp_fst]

lemma pIncomp_eq_zero_of_forall_false {isP : {t : ℕ+} → Ω t → Bool}
    (hisP : ∀ {t : ℕ+} (θ : Ω t), isP θ = false) (u : CommOmegaWord X Ω) :
    u.pIncomp isP = 0 := by
  induction u using induction_on with
  | hvar _ => simp
  | hop θ args ih => simp [ih, degP_eq_zero_of_forall_false hisP]
  | hmul u v ihu ihv => simp [ihu, ihv, degP_eq_zero_of_forall_false hisP]

end CommOmegaWord

/-- Internal leading unary non-$P$ operator chain length on raw prime factors. -/
noncomputable def rawOuterD (X : Type u) (Ω : ℕ+ → Type v)
    (isP : {t : ℕ+} → Ω t → Bool) : RawPrime X Ω → ℕ :=
  RawPrime.rec
    (motive_1 := fun _ ↦ ℕ) (motive_2 := fun _ ↦ ℕ) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ 0)
    (fun {t} θ _ ih ↦
      if h : t = 1 ∧ isP θ = false then ih ⟨0, h.1 ▸ Nat.zero_lt_one⟩ else 0)
    (fun _ _ m₁ b₂ ↦ if b₂ then 1 + m₁ else 1) true (fun _ _ _ _ ↦ false)

lemma rawOuterD_congr (X : Type u) (Ω : ℕ+ → Type v) (isP : {t : ℕ+} → Ω t → Bool) :
    ∀ {p q : RawPrime X Ω}, PrimeRel p q → rawOuterD X Ω isP p = rawOuterD X Ω isP q := by
  intro p q
  refine RawPrime.rec
    (motive_1 := fun a ↦ ∀ b, PrimeRel a b → rawOuterD X Ω isP a = rawOuterD X Ω isP b)
    (motive_2 := fun w ↦ ∀ a ∈ w.1 :: w.2, ∀ b, PrimeRel a b →
      rawOuterD X Ω isP a = rawOuterD X Ω isP b)
    (motive_3 := fun l ↦ ∀ a ∈ l, ∀ b, PrimeRel a b →
      rawOuterD X Ω isP a = rawOuterD X Ω isP b)
    (fun x b h ↦ by cases b with | var _ => rfl | op _ _ => exact False.elim h)
    (fun {t₁} θ₁ f₁ ih b h ↦ by
      cases b with
      | var _ => exact False.elim h
      | op θ₂ f₂ =>
        change PrimeRel _ _ at h
        rw [primeRel_op_op] at h
        rcases h with ⟨ht, hθ, hf⟩
        cases ht
        cases hθ
        change (if h : t₁ = 1 ∧ isP θ₁ = false then _ else 0) =
          (if h : t₁ = 1 ∧ isP θ₁ = false then _ else 0)
        split_ifs with hcond
        · let i₀ : Fin t₁ := ⟨0, hcond.1 ▸ Nat.zero_lt_one⟩
          have hf0 := hf i₀
          unfold WordRel at hf0
          rcases hf0 with ⟨l', hfa, hperm⟩
          have hcast : ∀ (h : t₁.val = t₁.val) (i : Fin t₁), Fin.cast h i = i :=
            fun _ _ ↦ Fin.ext rfl
          rw [hcast] at hperm
          have hlen : ((f₁ i₀).1 :: (f₁ i₀).2).length = ((f₂ i₀).1 :: (f₂ i₀).2).length :=
            hfa.length_eq.trans hperm.length_eq
          rcases f₁₀ : f₁ i₀ with ⟨a₀, as₀⟩
          rcases f₂₀ : f₂ i₀ with ⟨b₀, bs₀⟩
          cases as₀ with
          | nil =>
            cases bs₀ with
            | nil =>
              have ha₀ : a₀ ∈ (f₁ i₀).1 :: (f₁ i₀).2 := by rw [f₁₀]; exact List.mem_cons_self
              have hfa' : List.Forall₂ PrimeRel [a₀] l' := by simpa [f₁₀] using hfa
              have hperm' : l'.Perm [b₀] := by simpa [f₂₀] using hperm
              cases hfa' with
              | cons hab hnil =>
                cases hnil
                simp only [List.perm_singleton, List.singleton_inj] at hperm'
                subst hperm'
                dsimp only
                rw [f₁₀, f₂₀]
                exact congrArg (1 + ·) (ih i₀ a₀ ha₀ _ hab)
            | cons _ _ => simp [f₁₀, f₂₀] at hlen
          | cons c cs =>
            cases bs₀ with
            | nil => simp [f₁₀, f₂₀] at hlen
            | cons d ds =>
              dsimp only
              change (if RawPrime.rec_2 _ _ _ _ _ (f₁ i₀).2 = true then _ else _) =
                (if RawPrime.rec_2 _ _ _ _ _ (f₂ i₀).2 = true then _ else _)
              rw [f₁₀, f₂₀]
              rfl
        · rfl)
    (fun {_ _} h₁ h₂ ↦ mem_cons_rel_step h₁ h₂)
    (fun a ha ↦ by simp at ha)
    (fun {_ _} h₁ h₂ ↦ mem_cons_rel_step h₁ h₂)
    p q

namespace CommOmegaPrime

variable {X Ω}

/-- Leading unary non-$P$ operator chain length `outerD(p)` of a prime factor `p`. -/
noncomputable def outerD (isP : {t : ℕ+} → Ω t → Bool) (p : CommOmegaPrime X Ω) : ℕ :=
  Quotient.lift (rawOuterD X Ω isP) (fun _ _ h ↦ rawOuterD_congr X Ω isP h) p

@[simp] lemma outerD_var (isP : {t : ℕ+} → Ω t → Bool) (x : X) :
    (var (Ω := Ω) x).outerD isP = 0 := by rfl

lemma outerD_op_of_ne_one (isP : {t : ℕ+} → Ω t → Bool) {t : ℕ+} (ht : t ≠ 1)
    (θ : Ω t) (args : Fin t → CommOmegaWord X Ω) : (op θ args).outerD isP = 0 := by
  dsimp only [outerD, op, mkPrime]
  change (if h : t = 1 ∧ isP θ = false then _ else 0) = 0
  simp [ht]

lemma outerD_op_of_isP (isP : {t : ℕ+} → Ω t → Bool) {t : ℕ+} (θ : Ω t)
    (hθ : isP θ = true) (args : Fin t → CommOmegaWord X Ω) : (op θ args).outerD isP = 0 := by
  dsimp only [outerD, op, mkPrime]
  change (if h : t = 1 ∧ isP θ = false then _ else 0) = 0
  simp [hθ]

end CommOmegaPrime

/-- Internal leading unary non-$P$ operator chain length on raw words. -/
noncomputable def rawWordOuterD (X : Type u) (Ω : ℕ+ → Type v)
    (isP : {t : ℕ+} → Ω t → Bool) : RawWord X Ω → ℕ
  | (p, []) => rawOuterD X Ω isP p
  | (_, _ :: _) => 0

lemma rawWordOuterD_congr (X : Type u) (Ω : ℕ+ → Type v) (isP : {t : ℕ+} → Ω t → Bool) :
    ∀ {u v : RawWord X Ω}, WordRel u v →
      rawWordOuterD X Ω isP u = rawWordOuterD X Ω isP v := by
  rintro ⟨p₁, ps₁⟩ ⟨p₂, ps₂⟩ h
  unfold WordRel at h
  rcases h with ⟨l', hfa, hperm⟩
  have hlen : (p₁ :: ps₁).length = (p₂ :: ps₂).length := hfa.length_eq.trans hperm.length_eq
  rcases ps₁ with _ | ⟨a₁, as₁⟩ <;> rcases ps₂ with _ | ⟨a₂, as₂⟩
  · cases hfa with
    | cons hab hnil =>
      cases hnil
      simp only [List.perm_singleton, List.singleton_inj] at hperm
      subst hperm
      exact rawOuterD_congr X Ω isP hab
  · simp at hlen
  · simp at hlen
  · rfl

namespace CommOmegaWord

variable {X Ω}

/-- Leading unary non-$P$ operator chain length `wordOuterD(u)` of a word `u` (equals
`p.outerD isP` when `u = ofPrime p` and `0` for proper products `u * v`). -/
noncomputable def wordOuterD (isP : {t : ℕ+} → Ω t → Bool) (u : CommOmegaWord X Ω) : ℕ :=
  Quotient.lift (rawWordOuterD X Ω isP) (fun _ _ h ↦ rawWordOuterD_congr X Ω isP h) u

@[simp] lemma wordOuterD_ofPrime (isP : {t : ℕ+} → Ω t → Bool) (p : CommOmegaPrime X Ω) :
    (ofPrime p).wordOuterD isP = p.outerD isP := by
  induction p using Quotient.ind with | _ r => rfl

@[simp] lemma wordOuterD_var (isP : {t : ℕ+} → Ω t → Bool) (x : X) :
    (var (Ω := Ω) x).wordOuterD isP = 0 := by
  rw [var, wordOuterD_ofPrime, CommOmegaPrime.outerD_var]

@[simp] lemma wordOuterD_mul (isP : {t : ℕ+} → Ω t → Bool) (u v : CommOmegaWord X Ω) :
    (u * v).wordOuterD isP = 0 := by
  induction u using Quotient.ind with | _ u =>
    induction v using Quotient.ind with | _ v =>
      rcases u with ⟨p₁, ps₁⟩; rcases v with ⟨p₂, ps₂⟩
      change rawWordOuterD X Ω isP (p₁, ps₁ ++ p₂ :: ps₂) = 0
      cases ps₁ <;> rfl

lemma outerD_op_unary (isP : {t : ℕ+} → Ω t → Bool) (θ : Ω 1)
    (hθ : isP θ = false) (u : CommOmegaWord X Ω) :
    (CommOmegaPrime.op (Ω := Ω) θ (fun _ : Fin 1 ↦ u)).outerD isP = 1 + u.wordOuterD isP := by
  induction u using Quotient.ind with | _ r =>
    have hop : CommOmegaPrime.op (Ω := Ω) θ (fun _ : Fin 1 ↦ mkWord X Ω r) =
        mkPrime X Ω (.op θ (fun _ : Fin 1 ↦ r)) := CommOmegaPrime.op_eq_mk θ (fun _ ↦ r)
    change CommOmegaPrime.outerD isP
      (CommOmegaPrime.op (Ω := Ω) θ (fun _ : Fin 1 ↦ mkWord X Ω r)) =
      1 + rawWordOuterD X Ω isP r
    rw [hop]
    change rawOuterD X Ω isP (.op θ fun _ ↦ r) = 1 + rawWordOuterD X Ω isP r
    rcases r with ⟨p, ps⟩
    cases ps <;>
      (change (if h : (1 : ℕ+) = 1 ∧ isP θ = false then _ else 0) = _
       simp only [hθ, and_self, ↓reduceDIte]
       rfl)

end CommOmegaWord

end PaperLib.CommOmega
