module

public import Mathlib.GroupTheory.Perm.Fin

/-!
# Lexicographic Linear Order on Permutations

This module develops the lexicographic value-tuple order on permutation groups `Equiv.Perm α`:
`Equiv.Perm.toLex`, the weak and strict lexicographic relations `Equiv.Perm.LexLE` and
`Equiv.Perm.LexLT`, strict total order under `WellFoundedLT`, well-foundedness on finite types,
the explicit computable `Equiv.Perm.lexLinearOrder` instance with unique minimum `1`, and the
minimum selector `Equiv.Perm.minLex` on nonempty finite sets of permutations.

## Main declarations

- `Equiv.Perm.toLex`, `Equiv.Perm.LexLE`, `Equiv.Perm.LexLT`,
  `Equiv.Perm.lexLT_iff_piLex`, `Equiv.Perm.lexLT_iff_exists`: value-tuple embedding and
  lexicographic order relations on `Equiv.Perm α`.
- `Equiv.Perm.instIsStrictOrderLexLT`, `Equiv.Perm.instTrichotomousLexLT`,
  `Equiv.Perm.instIsStrictTotalOrderLexLT`, `Equiv.Perm.wellFounded_lexLT`: strict total order
  and well-foundedness properties.
- `Equiv.Perm.one_lexLT_of_ne_one`, `Equiv.Perm.one_lexLE`, `Equiv.Perm.lexLE_one_iff`,
  `Equiv.Perm.lexLinearOrder`, `Equiv.Perm.minLex`, `Equiv.Perm.existsUnique_minLex`: unique
  lexicographic minimum `1`, computable `LinearOrder`, and nonempty finset minimum selector.
- `Equiv.Perm.lexLT_one_finRotate_four`, `Equiv.Perm.not_lexLE_finRotate_four_one`: positive and
  negative witnesses on `Perm (Fin 4)`.
-/

@[expose] public section

namespace Equiv.Perm

section PermLexOrder

/-- Maps a permutation $\sigma \in \mathrm{Perm}(\alpha)$ to its underlying function in the
lexicographically ordered product `Lex (α → α)`. -/
def toLex {α : Type*} (σ : Perm α) : Lex (α → α) :=
  _root_.toLex ⇑σ

/-- Definitional unfolding of `Equiv.Perm.toLex`. -/
theorem toLex_def {α : Type*} (σ : Perm α) :
    σ.toLex = _root_.toLex ⇑σ :=
  rfl

/-- Evaluating `Equiv.Perm.toLex` on $\sigma$ at $a \in \alpha$ coincides with applying $\sigma$
to $a$. -/
@[simp, grind =]
theorem toLex_apply {α : Type*} (σ : Perm α) (a : α) :
    σ.toLex a = σ a :=
  rfl

/-- Unwrapping `ofLex` on `Equiv.Perm.toLex` of $\sigma$ recovers the underlying function of
$\sigma$. -/
@[simp, grind =]
theorem ofLex_toLex {α : Type*} (σ : Perm α) :
    ofLex σ.toLex = ⇑σ :=
  rfl

/-- The value-function embedding `Equiv.Perm.toLex` is injective. -/
theorem toLex_injective (α : Type*) : Function.Injective (@toLex α) :=
  fun _ _ h ↦ DFunLike.coe_injective (ofLex_inj.mp h)

/-- Lexicographic weak order $\sigma_1 \preceq \sigma_2$ on `Equiv.Perm α`, pulled back from
`Lex (α → α)`. -/
def LexLE {α : Type*} [LinearOrder α] (σ₁ σ₂ : Perm α) : Prop :=
  σ₁.toLex ≤ σ₂.toLex

/-- Definitional unfolding of `Equiv.Perm.LexLE`. -/
theorem lexLE_def {α : Type*} [LinearOrder α] (σ₁ σ₂ : Perm α) :
    LexLE σ₁ σ₂ = (σ₁.toLex ≤ σ₂.toLex) :=
  rfl

/-- Lexicographic strict order $\sigma_1 \prec \sigma_2$ on `Equiv.Perm α`, pulled back from
`Lex (α → α)`. -/
def LexLT {α : Type*} [LT α] (σ₁ σ₂ : Perm α) : Prop :=
  σ₁.toLex < σ₂.toLex

/-- Definitional unfolding of `Equiv.Perm.LexLT`. -/
theorem lexLT_def {α : Type*} [LT α] (σ₁ σ₂ : Perm α) :
    LexLT σ₁ σ₂ = (σ₁.toLex < σ₂.toLex) :=
  rfl

/-- Simp characterization of `Equiv.Perm.LexLE` in terms of `Equiv.Perm.toLex`. -/
@[simp, grind =]
theorem lexLE_iff {α : Type*} [LinearOrder α] {σ₁ σ₂ : Perm α} :
    LexLE σ₁ σ₂ ↔ σ₁.toLex ≤ σ₂.toLex :=
  Iff.rfl

/-- Simp characterization of `Equiv.Perm.LexLT` in terms of `Equiv.Perm.toLex`. -/
@[simp, grind =]
theorem lexLT_iff {α : Type*} [LT α] {σ₁ σ₂ : Perm α} :
    LexLT σ₁ σ₂ ↔ σ₁.toLex < σ₂.toLex :=
  Iff.rfl

/-- Bridge characterization equating `Equiv.Perm.LexLT` with Mathlib's `Pi.Lex` relation on the
underlying functions of two permutations. -/
theorem lexLT_iff_piLex {α : Type*} [LT α] {σ₁ σ₂ : Perm α} :
    LexLT σ₁ σ₂ ↔ Pi.Lex (· < ·) (· < ·) ⇑σ₁ ⇑σ₂ :=
  Iff.rfl

/-- Explicit first-disagreement characterization of the strict lexicographic order on
`Equiv.Perm α`: $\sigma_1 \prec \sigma_2$ if and only if there exists $i \in \alpha$ such that
$\sigma_1(j) = \sigma_2(j)$ for all $j < i$ and $\sigma_1(i) < \sigma_2(i)$. -/
theorem lexLT_iff_exists {α : Type*} [LT α] {σ₁ σ₂ : Perm α} :
    LexLT σ₁ σ₂ ↔
      ∃ i : α, (∀ j : α, j < i → σ₁ j = σ₂ j) ∧ σ₁ i < σ₂ i :=
  Iff.rfl

/-- On any linearly ordered type $\alpha$, `Equiv.Perm.LexLE` holds if and only if either
`Equiv.Perm.LexLT` holds or the two permutations are equal. -/
theorem lexLE_iff_lexLT_or_eq {α : Type*} [LinearOrder α] {σ₁ σ₂ : Perm α} :
    LexLE σ₁ σ₂ ↔ LexLT σ₁ σ₂ ∨ σ₁ = σ₂ :=
  or_comm.trans (or_congr_right (toLex_injective α).eq_iff)

/-- On any linearly ordered type $\alpha$, `Equiv.Perm.LexLT` is a strict order on
`Equiv.Perm α`. -/
instance instIsStrictOrderLexLT (α : Type*) [LinearOrder α] :
    IsStrictOrder (Perm α) LexLT where
  irrefl σ := irrefl σ.toLex
  trans _ _ _ := lt_trans

/-- When $\alpha$ is a well-founded linear order, `Equiv.Perm.LexLT` is trichotomous on
`Equiv.Perm α`. -/
instance instTrichotomousLexLT (α : Type*) [LinearOrder α] [WellFoundedLT α] :
    Std.Trichotomous (α := Perm α) LexLT where
  trichotomous σ₁ σ₂ hlt hgt := by
    rcases lt_trichotomy σ₁.toLex σ₂.toLex with h | h | h
    · exact (hlt h).elim
    · exact toLex_injective α h
    · exact (hgt h).elim

/-- When $\alpha$ is a well-founded linear order, `Equiv.Perm.LexLT` is a strict total order on
`Equiv.Perm α`. -/
instance instIsStrictTotalOrderLexLT (α : Type*) [LinearOrder α] [WellFoundedLT α] :
    IsStrictTotalOrder (Perm α) LexLT where

/-- When $\alpha$ is a finite linearly ordered type, the strict lexicographic relation
`Equiv.Perm.LexLT` on `Equiv.Perm α` is well-founded. -/
theorem wellFounded_lexLT (α : Type*) [Finite α] [LinearOrder α] :
    WellFounded (@LexLT α _) := by
  cases nonempty_fintype α
  exact Finite.wellFounded_of_trans_of_irrefl LexLT

/-- On a well-founded linear order $\alpha$, the identity permutation $1$ is strictly
lexicographically smaller than every non-identity permutation $\sigma \neq 1$. -/
theorem one_lexLT_of_ne_one {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {σ : Perm α} (hσ : σ ≠ 1) : LexLT 1 σ := by
  have hne : ∃ a : α, σ a ≠ a := by
    by_contra! hall
    exact hσ (Equiv.ext hall)
  let s : Set α := {a : α | σ a ≠ a}
  have hs : s.Nonempty := hne
  let i := WellFounded.min (wellFounded_lt (α := α)) s hs
  have hi_mem : i ∈ s := WellFounded.min_mem (wellFounded_lt (α := α)) s hs
  have hi_min : ∀ j < i, σ j = j := by
    intro j hj
    by_contra hj_ne
    exact WellFounded.not_lt_min (wellFounded_lt (α := α)) s hj_ne hj
  rw [lexLT_iff_exists]
  refine ⟨i, fun j hj ↦ (one_apply j).trans (hi_min j hj).symm, ?_⟩
  rw [one_apply]
  rcases lt_trichotomy i (σ i) with hlt | heq | hgt
  · exact hlt
  · exact (hi_mem heq.symm).elim
  · exfalso
    have hfix := hi_min (σ i) hgt
    exact hi_mem (σ.injective hfix)

/-- On a well-founded linear order $\alpha$, the identity permutation $1$ is the unique
lexicographic minimum: $1 \preceq \sigma$ for all $\sigma \in \mathrm{Perm}(\alpha)$. -/
theorem one_lexLE {α : Type*} [LinearOrder α] [WellFoundedLT α] (σ : Perm α) :
    LexLE 1 σ := by
  rw [lexLE_iff_lexLT_or_eq]
  rcases eq_or_ne σ 1 with rfl | hne
  · exact Or.inr rfl
  · exact Or.inl (one_lexLT_of_ne_one hne)

/-- On a well-founded linear order $\alpha$, $\sigma \preceq 1$ holds if and only if
$\sigma = 1$. -/
@[grind =]
theorem lexLE_one_iff {α : Type*} [LinearOrder α] [WellFoundedLT α] {σ : Perm α} :
    LexLE σ 1 ↔ σ = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ le_refl _⟩
  exact toLex_injective α (le_antisymm h (one_lexLE σ))

/-- Simp-normal form of `Equiv.Perm.lexLE_one_iff`: on a well-founded linear order $\alpha$,
`σ.toLex ≤ (1 : Perm α).toLex` holds if and only if $\sigma = 1$. -/
@[simp]
theorem toLex_le_one_iff {α : Type*} [LinearOrder α] [WellFoundedLT α] {σ : Perm α} :
    σ.toLex ≤ (1 : Perm α).toLex ↔ σ = 1 :=
  lexLE_one_iff

/-- On a finite linearly ordered type $\alpha$, `Equiv.Perm.LexLT` is decidable. -/
instance instDecidableRelLexLT (α : Type*) [Fintype α] [LinearOrder α] :
    DecidableRel (@LexLT α _) :=
  fun σ₁ σ₂ ↦ decidable_of_iff
    (∃ i : α, (∀ j : α, j < i → σ₁ j = σ₂ j) ∧ σ₁ i < σ₂ i) lexLT_iff_exists.symm

/-- On a finite linearly ordered type $\alpha$, `Equiv.Perm.LexLE` is decidable. -/
instance instDecidableRelLexLE (α : Type*) [Fintype α] [LinearOrder α] :
    DecidableRel (@LexLE α _) :=
  fun σ₁ σ₂ ↦ decidable_of_iff (LexLT σ₁ σ₂ ∨ σ₁ = σ₂) lexLE_iff_lexLT_or_eq.symm

/-- The computable decidable lexicographic linear order on `Equiv.Perm α` for a finite linearly
ordered type $\alpha$, constructed explicitly via term-mode `where`. -/
@[instance_reducible]
def lexLinearOrder (α : Type*) [Fintype α] [LinearOrder α] : LinearOrder (Perm α) where
  le := LexLE
  lt := LexLT
  le_refl σ := le_refl σ.toLex
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := toLex_injective α (le_antisymm h₁ h₂)
  le_total σ₁ σ₂ := by
    have : WellFoundedLT α := Finite.to_wellFoundedLT
    exact le_total σ₁.toLex σ₂.toLex
  toDecidableLE := instDecidableRelLexLE α
  toDecidableEq := inferInstance
  toDecidableLT := instDecidableRelLexLT α

/-- The lexicographically smallest permutation in a nonempty finite set $S$ of permutations on a
finite linearly ordered type $\alpha$. -/
def minLex {α : Type*} [Fintype α] [LinearOrder α] (S : Finset (Perm α))
    (hS : S.Nonempty) : Perm α :=
  @Finset.min' (Perm α) (lexLinearOrder α) S hS

/-- Definitional unfolding of `Equiv.Perm.minLex`. -/
theorem minLex_def {α : Type*} [Fintype α] [LinearOrder α] (S : Finset (Perm α))
    (hS : S.Nonempty) :
    minLex S hS = @Finset.min' (Perm α) (lexLinearOrder α) S hS :=
  rfl

/-- For any nonempty finite set $S$ of permutations, `Equiv.Perm.minLex` belongs to $S$. -/
theorem minLex_mem {α : Type*} [Fintype α] [LinearOrder α] (S : Finset (Perm α))
    (hS : S.Nonempty) :
    minLex S hS ∈ S := by
  let _ : LinearOrder (Perm α) := lexLinearOrder α
  exact Finset.min'_mem S hS

/-- For any nonempty finite set $S$ of permutations and any $\sigma \in S$,
`Equiv.Perm.LexLE (minLex S hS) σ` holds. -/
theorem lexLE_minLex {α : Type*} [Fintype α] [LinearOrder α] (S : Finset (Perm α))
    (hS : S.Nonempty) {σ : Perm α} (hσ : σ ∈ S) :
    LexLE (minLex S hS) σ := by
  let _ : LinearOrder (Perm α) := lexLinearOrder α
  exact Finset.min'_le S σ hσ

/-- Any permutation $\sigma \in S$ that is lexicographically at most every element of $S$ equals
`Equiv.Perm.minLex S hS`. -/
theorem eq_minLex_of_lexLE {α : Type*} [Fintype α] [LinearOrder α] (S : Finset (Perm α))
    (hS : S.Nonempty) {σ : Perm α} (hσ : σ ∈ S) (hle : ∀ σ' ∈ S, LexLE σ σ') :
    σ = minLex S hS := by
  let _ : LinearOrder (Perm α) := lexLinearOrder α
  exact le_antisymm (hle (minLex S hS) (minLex_mem S hS)) (lexLE_minLex S hS hσ)

/-- Every nonempty finite set $S$ of permutations on a finite linearly ordered type $\alpha$ has a
unique lexicographically smallest element. -/
theorem existsUnique_minLex {α : Type*} [Finite α] [LinearOrder α] (S : Finset (Perm α))
    (hS : S.Nonempty) :
    ∃! σ : Perm α, σ ∈ S ∧ ∀ σ' ∈ S, LexLE σ σ' := by
  cases nonempty_fintype α
  refine ⟨minLex S hS, ⟨minLex_mem S hS, fun _ hσ' ↦ lexLE_minLex S hS hσ'⟩, ?_⟩
  rintro σ ⟨hσ, hle⟩
  exact eq_minLex_of_lexLE S hS hσ hle

end PermLexOrder

section FinFourWitnesses

/-- Positive witness for `Equiv.Perm.LexLT` and `Equiv.Perm.LexLE` on `Perm (Fin 4)`: the identity
permutation is strictly lexicographically smaller than `finRotate 4`. -/
theorem lexLT_one_finRotate_four :
    LexLT (1 : Perm (Fin 4)) (finRotate 4) := by
  decide

/-- Negative witness for `Equiv.Perm.LexLE` on `Perm (Fin 4)`: `finRotate 4` is not
lexicographically at most `1`. -/
theorem not_lexLE_finRotate_four_one :
    ¬ LexLE (finRotate 4) (1 : Perm (Fin 4)) := by
  decide

end FinFourWitnesses

end Equiv.Perm
