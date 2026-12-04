/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Computability.Approximation.Modulus
public import TauCeti.Computability.Jump.Basic
import TauCeti.Computability.Approximation.Jump
import TauCeti.Computability.Approximation.Limit
import TauCeti.Computability.RecursiveIn

/-!
# Relativized and Iterated Shoenfield Limit Lemmas on `Primcodable` Types

This module extends the relativized Limit Lemma of `TauCeti.Computability.Approximation.Jump` in
two directions, proved unconditionally under standard Lean axioms:

1. **Polymorphic relativized Limit Lemma** (`PaperLib.Approximation.computableIn_jump_iff`): a
   total map `g : α → β` between arbitrary `Primcodable` types is computable relative to the
   Turing jump `Z'` if and only if it is the pointwise discrete limit of a sequence `f : ℕ → α → β`
   computable relative to `Z` uniformly in the stage and input.
2. **Iterated pointwise limits and the iterated Limit Lemma**
   (`PaperLib.Approximation.StageTuple`, `PaperLib.Approximation.IteratedConverges`,
   `PaperLib.Approximation.computableIn_iterate_jump_iff`,
   `PaperLib.Approximation.turingReducible_iterate_jump_iff_exists_iteratedConverges`): for every
   recursion depth `n : ℕ` and base oracle `Z : Set ℕ`, a total map `g : α → β` is computable
   relative to the `n`-th Turing jump `Set.jump^[n] Z` if and only if it arises from an `n`-fold
   nested pointwise limit of a uniformly `Z`-computable stage family indexed by `StageTuple n`. In
   particular, a set `A : Set ℕ` is Turing reducible to `Set.jump^[n] Z` if and only if its
   characteristic function `A.indicator 1` is an `n`-fold iterated limit of a uniformly
   `Z`-computable approximation.

## Main definitions

* `PaperLib.Approximation.StageTuple`: the `n`-fold stage index type `ℕ × ⋯ × ℕ × Unit` for nested
  discrete approximations.
* `PaperLib.Approximation.IteratedConverges`: `n`-fold nested pointwise stabilization of a
  stage-indexed family `f : StageTuple n → α → β` to a limit map `g : α → β`.

## Main results

* `PaperLib.Approximation.computableIn_jump_iff`: polymorphic relativized Shoenfield Limit Lemma
  for `g : α → β` between `Primcodable` types.
* `PaperLib.Approximation.IteratedConverges.unique`: uniqueness of `n`-fold iterated limits.
* `PaperLib.Approximation.iteratedConverges_uncurry_iff`: commutation of `n`-fold iterated limits
  with currying of an auxiliary parameter.
* `PaperLib.Approximation.computableIn_iterate_jump_iff`: `n`-fold iterated relativized Limit
  Lemma characterizing `ComputableIn {(Set.jump^[n] Z).oracle} g`.
* `PaperLib.Approximation.turingReducible_iterate_jump_iff_exists_iteratedConverges`: set-oracle
  form characterizing `TuringReducible A.oracle (Set.jump^[n] Z).oracle`.

## References

* J. R. Shoenfield, *On degrees of unsolvability*, Annals of Mathematics (2) **69** (1959), no. 3,
  644–653, doi:10.2307/1970028.
* H. Putnam, *Trial and error predicates and the solution to a problem of Mostowski*, The Journal
  of Symbolic Logic **30** (1965), no. 1, 49–57, doi:10.2307/2270581.
* R. I. Soare, *Turing Computability: Theory and Applications*, Springer, 2016, Chapter 3,
  ISBN 978-3-642-31932-7.

## Tags

computability, Turing jump, limit lemma, iterated jump, oracle computation
-/

public section

open Encodable Filter TauCeti.Approximation

namespace PaperLib

namespace Approximation

section PolymorphicLimitLemma

variable {α β : Type*} [Primcodable α] [Primcodable β] {Z : Set ℕ}

private theorem computableIn_encode_decode {O : Set (ℕ →. ℕ)} {g : α → β}
    (hg : ComputableIn O g) :
    ComputableIn O (fun n : ℕ ↦
      bif (decode (α := α) n).isSome then
        ((decode (α := α) n).map fun a ↦ encode (g a)).getD 0
      else 0) := by
  have hguard : ComputableIn O (fun n : ℕ ↦ (decode (α := α) n).isSome) :=
    (Primrec.option_isSome.comp Primrec.decode).computableIn
  have hrec : Nat.RecursiveIn O (fun n : ℕ ↦ Part.bind (decode (α := α) n) fun a ↦
      (Part.some (g a)).map encode) := hg
  refine RecursiveIn.iff_nat.mpr <|
    (Nat.RecursiveIn.cond hguard hrec Nat.RecursiveIn.zero).of_eq fun n ↦ ?_
  cases h : decode (α := α) n
  · simp [h]
    rfl
  · simp [h]

private theorem computableIn_of_encode_decode {O : Set (ℕ →. ℕ)} {g : α → β} {gNat : ℕ → ℕ}
    (hgNat : ComputableIn O gNat) (b₀ : β)
    (heq : ∀ a : α, gNat (encode a) = encode (g a)) :
    ComputableIn O g := by
  have hdec : Primrec (fun m : ℕ ↦ (decode (α := β) m).getD b₀) :=
    Primrec.option_getD.comp Primrec.decode (Primrec.const b₀)
  have hcomp : ComputableIn O (fun a : α ↦ (decode (α := β) (gNat (encode a))).getD b₀) :=
    hdec.computableIn.comp (hgNat.comp Primrec.encode.computableIn)
  exact RecursiveIn.of_eq hcomp fun a ↦ by simp [heq a]

/-- **Polymorphic relativized Limit Lemma (forward direction).** If `f : ℕ → α → β` is computable
relative to `Z` uniformly in stage and input and converges pointwise to `g : α → β`, then `g` is
computable relative to `Z'`. -/
theorem computableIn_jump_of_converges {f : ℕ → α → β} {g : α → β}
    (h : Converges f g) (hf : ComputableIn₂ {Z.oracle} f) :
    ComputableIn {Z.jump.oracle} g := by
  by_cases hα : Nonempty α
  · obtain ⟨a₀⟩ := hα
    let b₀ : β := g a₀
    let gNat : ℕ → ℕ := fun n ↦
      bif (decode (α := α) n).isSome then
        ((decode (α := α) n).map fun a ↦ encode (g a)).getD 0
      else 0
    let fNat : ℕ → ℕ → ℕ := fun s n ↦
      bif (decode (α := α) n).isSome then
        encode (f s ((decode (α := α) n).getD a₀))
      else 0
    have hfNat : ComputableIn₂ {Z.oracle} fNat := by
      have hguard : Primrec (fun p : ℕ × ℕ ↦ (decode (α := α) p.2).isSome) :=
        Primrec.option_isSome.comp (Primrec.decode.comp Primrec.snd)
      have harg : Primrec (fun p : ℕ × ℕ ↦ (p.1, (decode (α := α) p.2).getD a₀)) :=
        Primrec.fst.pair
          ((Primrec.option_getD.comp (Primrec.decode.comp Primrec.snd) (Primrec.const a₀)))
      have hbranch : ComputableIn {Z.oracle}
          (fun p : ℕ × ℕ ↦ encode (f p.1 ((decode (α := α) p.2).getD a₀))) :=
        Primrec.encode.computableIn.comp (hf.comp harg.computableIn)
      have hcond : Primrec (fun q : Bool × ℕ ↦ bif q.1 then q.2 else 0) :=
        Primrec.cond Primrec.fst Primrec.snd (Primrec.const 0)
      exact hcond.computableIn.comp (hguard.computableIn.pair hbranch)
    have hconv : Converges fNat gNat := by
      rw [converges_iff_eventually]
      intro n
      cases hdec : decode (α := α) n with
      | none =>
        exact Eventually.of_forall fun s ↦ by simp [fNat, gNat, hdec]
      | some a =>
        exact (converges_iff_eventually.mp h a).mono fun s hs ↦ by simp [fNat, gNat, hdec, hs]
    have hgNat : ComputableIn {Z.jump.oracle} gNat := hconv.computableIn_jump hfNat
    exact computableIn_of_encode_decode hgNat b₀ fun a ↦ by simp [gNat]
  · have hEmpty : IsEmpty α := not_nonempty_iff.mp hα
    refine RecursiveIn.of_eq (f := fun _ : α ↦ (Part.none : Part β))
      Partrec.none.recursiveIn fun a ↦ hEmpty.elim a

/-- **Polymorphic relativized Limit Lemma (converse direction).** Every total map `g : α → β`
computable relative to `Z'` is the pointwise discrete limit of a uniformly `Z`-computable stage
sequence `f : ℕ → α → β`. -/
theorem exists_computableIn_converges_of_computableIn_jump {g : α → β}
    (hg : ComputableIn {Z.jump.oracle} g) :
    ∃ f : ℕ → α → β, ComputableIn₂ {Z.oracle} f ∧ Converges f g := by
  by_cases hα : Nonempty α
  · obtain ⟨a₀⟩ := hα
    let b₀ : β := g a₀
    let gNat : ℕ → ℕ := fun n ↦
      bif (decode (α := α) n).isSome then
        ((decode (α := α) n).map fun a ↦ encode (g a)).getD 0
      else 0
    have hgNat : ComputableIn {Z.jump.oracle} gNat := computableIn_encode_decode hg
    obtain ⟨fNat, hfNat, hconv⟩ :=
      TauCeti.Approximation.exists_computableIn_converges_of_computableIn_jump hgNat
    let f : ℕ → α → β := fun s a ↦ (decode (α := β) (fNat s (encode a))).getD b₀
    refine ⟨f, ?_, ?_⟩
    · have hdec : Primrec (fun m : ℕ ↦ (decode (α := β) m).getD b₀) :=
        Primrec.option_getD.comp Primrec.decode (Primrec.const b₀)
      have harg : Primrec (fun p : ℕ × α ↦ (p.1, encode p.2)) :=
        Primrec.fst.pair (Primrec.encode.comp Primrec.snd)
      exact hdec.computableIn.comp (hfNat.comp harg.computableIn)
    · rw [converges_iff_eventually]
      intro a
      exact (converges_iff_eventually.mp hconv (encode a)).mono fun s hs ↦ by
        simp [f, gNat, hs]
  · have hEmpty : IsEmpty α := not_nonempty_iff.mp hα
    refine ⟨fun _ a ↦ hEmpty.elim a, ?_, converges_iff_eventually.mpr fun a ↦ hEmpty.elim a⟩
    exact RecursiveIn.of_eq (f := fun _ : ℕ × α ↦ (Part.none : Part β))
      Partrec.none.recursiveIn fun p ↦ hEmpty.elim p.2

/-- **Polymorphic relativized Limit Lemma.** For arbitrary `Primcodable` types `α` and `β`, a total
function `g : α → β` is computable relative to the Turing jump `Z'` if and only if it has a
uniformly `Z`-computable pointwise eventually constant approximation. -/
theorem computableIn_jump_iff {g : α → β} :
    ComputableIn {Z.jump.oracle} g ↔
      ∃ f : ℕ → α → β, ComputableIn₂ {Z.oracle} f ∧ Converges f g :=
  ⟨exists_computableIn_converges_of_computableIn_jump,
    fun ⟨_, hf, h⟩ ↦ computableIn_jump_of_converges h hf⟩

end PolymorphicLimitLemma

section IteratedLimit

/-- The `n`-fold stage tuple `ℕ × ⋯ × ℕ × Unit` indexing an `n`-level nested discrete
approximation, ordered from outermost stage parameter to innermost stage parameter. -/
@[expose]
def StageTuple : ℕ → Type
  | 0 => Unit
  | n + 1 => ℕ × StageTuple n

instance instInhabitedStageTuple : (n : ℕ) → Inhabited (StageTuple n)
  | 0 => inferInstanceAs (Inhabited Unit)
  | n + 1 => @instInhabitedProd ℕ (StageTuple n) _ (instInhabitedStageTuple n)

instance instPrimcodableStageTuple : (n : ℕ) → Primcodable (StageTuple n)
  | 0 => inferInstanceAs (Primcodable Unit)
  | n + 1 => @Primcodable.prod ℕ (StageTuple n) _ (instPrimcodableStageTuple n)

/-- `n`-fold nested pointwise stabilization of a stage family `f : StageTuple n → α → β` to a
limit map `g : α → β`. At depth `0`, `f ()` agrees with `g`; at depth `n + 1`, for each outer
stage `s : ℕ` the inner `n`-stage slice stabilizes to an intermediate stage map `h s : α → β`, and
`h` stabilizes to `g` as `s → ∞`. -/
def IteratedConverges {α β : Type*} :
    (n : ℕ) → (StageTuple n → α → β) → (α → β) → Prop
  | 0, f, g => ∀ x, f () x = g x
  | n + 1, f, g =>
    ∃ h : ℕ → α → β,
      (∀ s, IteratedConverges n (fun t x ↦ f (s, t) x) (h s)) ∧
      Converges h g

/-- Depth-`0` iterated convergence is pointwise equality with the single stage `()`. -/
theorem iteratedConverges_zero_iff {α β : Type*} {f : StageTuple 0 → α → β} {g : α → β} :
    IteratedConverges 0 f g ↔ ∀ x, f () x = g x :=
  Iff.rfl

/-- Depth-`(n + 1)` iterated convergence unfolds into inner `n`-fold convergence at every outer
stage `s` followed by outer `atTop` convergence. -/
theorem iteratedConverges_succ_iff {α β : Type*} {n : ℕ}
    {f : StageTuple (n + 1) → α → β} {g : α → β} :
    IteratedConverges (n + 1) f g ↔
      ∃ h : ℕ → α → β,
        (∀ s, IteratedConverges n (fun t x ↦ f (s, t) x) (h s)) ∧
        Converges h g :=
  Iff.rfl

/-- Depth-`1` iterated convergence coincides with ordinary pointwise `Converges`. -/
theorem iteratedConverges_one_iff {α β : Type*} {f : StageTuple 1 → α → β} {g : α → β} :
    IteratedConverges 1 f g ↔ Converges (fun s x ↦ f (s, ()) x) g := by
  rw [iteratedConverges_succ_iff]
  refine ⟨fun ⟨h, hinner, houter⟩ ↦ ?_, fun hconv ↦ ⟨fun s x ↦ f (s, ()) x, fun _ _ ↦ rfl, hconv⟩⟩
  have heq : h = fun s x ↦ f (s, ()) x := funext fun s ↦ funext fun x ↦ (hinner s x).symm
  exact heq ▸ houter

/-- Depth-`2` iterated convergence coincides with two-level nested pointwise stabilization: inner
stabilization along `t → ∞` for each `(s, x)`, followed by outer stabilization along `s → ∞`. -/
theorem iteratedConverges_two_iff {α β : Type*} {f : StageTuple 2 → α → β} {g : α → β} :
    IteratedConverges 2 f g ↔
      ∃ h : ℕ → α → β,
        (∀ s, Converges (fun t x ↦ f (s, t, ()) x) (h s)) ∧
        Converges h g := by
  rw [iteratedConverges_succ_iff]
  simp only [iteratedConverges_one_iff]

/-- Constant stage families stabilize at every depth `n`. -/
@[simp]
theorem iteratedConverges_const {α β : Type*} (n : ℕ) (g : α → β) :
    IteratedConverges n (fun _ ↦ g) g := by
  induction n with
  | zero => exact fun _ ↦ rfl
  | succ n ih => exact ⟨fun _ ↦ g, fun _ ↦ ih, converges_const g⟩

/-- **Uniqueness of `n`-fold iterated limits.** -/
theorem IteratedConverges.unique {α β : Type*} {n : ℕ} {f : StageTuple n → α → β}
    {g₁ g₂ : α → β} (h₁ : IteratedConverges n f g₁) (h₂ : IteratedConverges n f g₂) :
    g₁ = g₂ := by
  induction n generalizing g₁ g₂ with
  | zero => exact funext fun x ↦ (h₁ x).symm.trans (h₂ x)
  | succ n ih =>
    obtain ⟨k₁, hk₁, hc₁⟩ := h₁
    obtain ⟨k₂, hk₂, hc₂⟩ := h₂
    have hk : k₁ = k₂ := funext fun s ↦ ih (hk₁ s) (hk₂ s)
    exact hc₁.unique (hk ▸ hc₂)

/-- `n`-fold iterated convergence to `Function.uncurry h` on `γ × α` is equivalent to uniform
fiberwise `n`-fold iterated convergence to `h c` for every `c : γ`. -/
theorem iteratedConverges_uncurry_iff {γ α β : Type*} {n : ℕ}
    {f : StageTuple n → γ × α → β} {h : γ → α → β} :
    IteratedConverges n f (Function.uncurry h) ↔
      ∀ c : γ, IteratedConverges n (fun t x ↦ f t (c, x)) (h c) := by
  induction n generalizing γ α with
  | zero =>
    simp only [iteratedConverges_zero_iff, Prod.forall, Function.uncurry_apply_pair]
  | succ n ih =>
    simp only [iteratedConverges_succ_iff]
    constructor
    · rintro ⟨k, hk_inner, hk_outer⟩ c
      refine ⟨fun s x ↦ k s (c, x), fun s ↦ ?_,
        converges_iff_eventually.mpr fun x ↦ converges_iff_eventually.mp hk_outer (c, x)⟩
      exact (ih (h := fun c' x ↦ k s (c', x))).mp (hk_inner s) c
    · intro hc
      classical
      choose kc hkc_inner hkc_outer using hc
      refine ⟨fun s p ↦ kc p.1 s p.2, fun s ↦ ?_,
        converges_iff_eventually.mpr fun p ↦ converges_iff_eventually.mp (hkc_outer p.1) p.2⟩
      exact (ih (h := fun c x ↦ kc c s x)).mpr fun c ↦ hkc_inner c s

/-- **Iterated relativized Limit Lemma.** For every recursion depth `n : ℕ`, base oracle
`Z : Set ℕ`, and `Primcodable` types `α` and `β`, a total function `g : α → β` is computable
relative to the `n`-th Turing jump `Set.jump^[n] Z` if and only if it is the `n`-fold iterated
pointwise limit of a stage family `f : StageTuple n → α → β` computable relative to `Z` uniformly
in the stage tuple and input. -/
theorem computableIn_iterate_jump_iff {α β : Type*} [Primcodable α] [Primcodable β]
    {Z : Set ℕ} {n : ℕ} {g : α → β} :
    ComputableIn {(Set.jump^[n] Z).oracle} g ↔
      ∃ f : StageTuple n → α → β, ComputableIn₂ {Z.oracle} f ∧ IteratedConverges n f g := by
  induction n generalizing α with
  | zero =>
    simp only [Function.iterate_zero, id_eq, iteratedConverges_zero_iff]
    refine ⟨fun hg ↦ ⟨fun _ ↦ g, hg.comp ComputableIn.snd, fun _ ↦ rfl⟩, ?_⟩
    rintro ⟨f, hf, hfg⟩
    have hcomp : ComputableIn {Z.oracle} (fun x : α ↦ f () x) :=
      hf.comp ((ComputableIn.const ()).pair ComputableIn.id)
    exact RecursiveIn.of_eq hcomp fun x ↦ congrArg Part.some (hfg x)
  | succ n ih =>
    rw [Function.iterate_succ_apply', computableIn_jump_iff]
    constructor
    · rintro ⟨h, hh_comp, hh_conv⟩
      have hh_uncurry : ComputableIn {(Set.jump^[n] Z).oracle} (Function.uncurry h) := hh_comp
      obtain ⟨f', hf'_comp, hf'_conv⟩ := ih.mp hh_uncurry
      let f : StageTuple (n + 1) → α → β := fun st x ↦ f' st.2 (st.1, x)
      refine ⟨f, ?_, h, ?_, hh_conv⟩
      · have hreassoc : Primrec (fun p : StageTuple (n + 1) × α ↦ (p.1.2, (p.1.1, p.2))) :=
          (Primrec.snd.comp Primrec.fst).pair ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
        exact hf'_comp.comp hreassoc.computableIn
      · exact fun s ↦ (iteratedConverges_uncurry_iff.mp hf'_conv) s
    · rintro ⟨f, hf_comp, h, hh_inner, hh_outer⟩
      refine ⟨h, ?_, hh_outer⟩
      let f' : StageTuple n → ℕ × α → β := fun t p ↦ f (p.1, t) p.2
      have hf'_comp : ComputableIn₂ {Z.oracle} f' := by
        have hreassoc : Primrec (fun q : StageTuple n × (ℕ × α) ↦ ((q.2.1, q.1), q.2.2)) :=
          ((Primrec.fst.comp Primrec.snd).pair Primrec.fst).pair (Primrec.snd.comp Primrec.snd)
        exact hf_comp.comp hreassoc.computableIn
      have hh_uncurry : ComputableIn {(Set.jump^[n] Z).oracle} (Function.uncurry h) :=
        ih.mpr ⟨f', hf'_comp, iteratedConverges_uncurry_iff.mpr hh_inner⟩
      exact hh_uncurry

/-- **Iterated relativized Limit Lemma for sets.** For every recursion depth `n : ℕ` and sets
`Z, A : Set ℕ`, `A` is Turing reducible to the `n`-th jump `Set.jump^[n] Z` if and only if the
characteristic function `A.indicator 1` is an `n`-fold iterated pointwise limit of a uniformly
`Z`-computable approximation. -/
theorem turingReducible_iterate_jump_iff_exists_iteratedConverges
    {Z A : Set ℕ} {n : ℕ} :
    TuringReducible A.oracle (Set.jump^[n] Z).oracle ↔
      ∃ f : StageTuple n → ℕ → ℕ,
        ComputableIn₂ {Z.oracle} f ∧ IteratedConverges n f (A.indicator 1) := by
  rw [A.turingReducible_iff_computableIn_indicator, computableIn_iterate_jump_iff]

end IteratedLimit

-- Non-vacuity and sharpness sanity check: `(∅ : Set ℕ).jump` at `n = 1` and its jump at `n = 2`
-- are genuinely inhabited by `IteratedConverges` approximations over `∅` without collapsing to `∅`.
example : ∃ f : StageTuple 2 → ℕ → ℕ,
    ComputableIn₂ {(∅ : Set ℕ).oracle} f ∧
    IteratedConverges 2 f ((Set.jump^[2] (∅ : Set ℕ)).indicator 1) ∧
    ¬TuringReducible (Set.jump^[2] (∅ : Set ℕ)).oracle (Set.jump^[1] (∅ : Set ℕ)).oracle :=
  let ⟨f, hf, hconv⟩ :=
    (turingReducible_iterate_jump_iff_exists_iteratedConverges
      (Z := ∅) (A := Set.jump^[2] (∅ : Set ℕ)) (n := 2)).mp .rfl
  ⟨f, hf, hconv, Set.not_jump_turingReducible _⟩

end Approximation

end PaperLib
