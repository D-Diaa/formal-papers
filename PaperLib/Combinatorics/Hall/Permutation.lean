module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Combinatorics.Hall.Finite

/-!
# Hall's Marriage Theorem for Permutations and Pinned Matchings

When the index type and target type coincide as a single finite type `α` (`[Finite α]`), every
injective transversal `f : α → α` of a family `t : α → Finset α` is automatically bijective and
therefore defines a permutation `σ : Equiv.Perm α`. (Finiteness of `α` is essential: on an infinite
type such as `ℕ`, the shift `t n = {n + 1}` satisfies Hall's expansion bound yet admits no
surjective transversal.)

This module establishes the permutation form of Hall's marriage theorem together with its pinned
and basepoint-fixing refinements: requiring `σ a₀ = b₀` (or `σ a₀ = a₀`) is equivalent to
`b₀ ∈ t a₀` together with the reduced Hall expansion condition `#S ≤ #((S.biUnion t).erase b₀)`
for every subset `S : Finset α` avoiding `a₀`. Dropping the condition at `a₀` gives the
off-basepoint fixed-point criterion `(∀ S : Finset α, a₀ ∉ S → ...) ↔ ∃ σ, σ a₀ = a₀ ∧ ∀ a ≠ a₀,
σ a ∈ t a`, together with relational counterparts formulated via `Finset.univ.filter` for binary
relations `P : α → α → Prop`, and concrete non-vacuity and sharpness witnesses on the nontrivial
finite type `Fin 3`.

## Main declarations

- `Equiv.Perm.all_card_le_biUnion_card_iff_exists`: Hall's marriage theorem for permutations of a
  finite type `α`.
- `Equiv.Perm.exists_apply_eq_of_hall_iff`: pinned Hall permutation criterion requiring `σ a₀ = b₀`.
- `Equiv.Perm.exists_fixing_of_hall_iff`: basepoint-fixing Hall permutation criterion requiring
  `σ a₀ = a₀` and `σ a ∈ t a` for all `a`.
- `Equiv.Perm.exists_fixing_of_hall_ne_iff`: off-basepoint fixed-point Hall permutation criterion
  requiring `σ a₀ = a₀` and `σ a ∈ t a` for all `a ≠ a₀`.
- `Equiv.Perm.all_card_le_filter_card_iff_exists`: relational Hall permutation theorem via
  `Finset.univ.filter`.
- `Equiv.Perm.exists_fixing_of_hall_ne_rel_iff`, `Equiv.Perm.exists_fixing_of_hall_ne_rel`:
  relational off-basepoint fixed-point Hall permutation equivalence and direct implication.
- `Equiv.Perm.exists_fixing_zero_witness_fin3`,
  `Equiv.Perm.not_exists_fixing_zero_witness_fin3`: positive non-vacuity witness and sharpness
  counterexample on `Fin 3`.
-/

@[expose] public section

namespace Equiv.Perm

section SetFamily

variable {α : Type*} [Finite α] [DecidableEq α]

/-- Hall's marriage theorem for permutations: for a finite type $\alpha$ and a family
$t : \alpha \to \mathrm{Finset}\,\alpha$, a permutation $\sigma : \mathrm{Equiv.Perm}\,\alpha$
satisfying $\sigma(a) \in t(a)$ for all $a : \alpha$ exists if and only if
$|S| \le |\bigcup_{a \in S} t(a)|$ for every finite subset $S \subseteq \alpha$. -/
theorem all_card_le_biUnion_card_iff_exists (t : α → Finset α) :
    (∀ S : Finset α, S.card ≤ (S.biUnion t).card) ↔
      ∃ σ : Equiv.Perm α, ∀ a, σ a ∈ t a := by
  cases nonempty_fintype α
  refine (Finset.all_card_le_biUnion_card_iff_existsInjective' t).trans ⟨?_, ?_⟩
  · rintro ⟨f, hfinj, hft⟩
    have hfbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩
    exact ⟨Equiv.ofBijective f hfbij, hft⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, σ.injective, hσ⟩

/-- Pinned Hall marriage theorem for permutations: for a finite type $\alpha$, a family
$t : \alpha \to \mathrm{Finset}\,\alpha$, and elements $a_0, b_0 : \alpha$, there exists a
permutation $\sigma : \mathrm{Equiv.Perm}\,\alpha$ satisfying $\sigma(a_0) = b_0$ and
$\sigma(a) \in t(a)$ for all $a : \alpha$ if and only if $b_0 \in t(a_0)$ and every subset
$S \subseteq \alpha$ with $a_0 \notin S$ satisfies
$|S| \le |(\bigcup_{a \in S} t(a)) \setminus \{b_0\}|$. -/
theorem exists_apply_eq_of_hall_iff (t : α → Finset α) (a₀ b₀ : α) :
    (b₀ ∈ t a₀ ∧ ∀ S : Finset α, a₀ ∉ S → S.card ≤ ((S.biUnion t).erase b₀).card) ↔
      ∃ σ : Equiv.Perm α, σ a₀ = b₀ ∧ ∀ a, σ a ∈ t a := by
  constructor
  · rintro ⟨hb₀, hhall⟩
    let t' : α → Finset α := fun a ↦ if a = a₀ then {b₀} else (t a).erase b₀
    have ht'_erase : ∀ S : Finset α, a₀ ∉ S → S.biUnion t' = (S.biUnion t).erase b₀ := by
      intro S ha₀
      rw [Finset.erase_biUnion]
      exact Finset.biUnion_congr rfl fun a ha ↦ by
        simp only [t', ne_of_mem_of_not_mem ha ha₀, ↓reduceIte]
    have hhall' : ∀ S : Finset α, S.card ≤ (S.biUnion t').card := by
      intro S
      by_cases ha₀ : a₀ ∈ S
      · have hsub := hhall (S.erase a₀) (Finset.notMem_erase a₀ S)
        have hcardS : S.card = (S.erase a₀).card + 1 := (Finset.card_erase_add_one ha₀).symm
        have hunion : S.biUnion t' = insert b₀ (((S.erase a₀).biUnion t).erase b₀) := by
          calc
            S.biUnion t' = (insert a₀ (S.erase a₀)).biUnion t' := by rw [Finset.insert_erase ha₀]
            _ = t' a₀ ∪ (S.erase a₀).biUnion t' := Finset.biUnion_insert
            _ = insert b₀ (((S.erase a₀).biUnion t).erase b₀) := by
              rw [ht'_erase (S.erase a₀) (Finset.notMem_erase a₀ S)]
              simp only [t', ↓reduceIte, Finset.singleton_union]
        rw [hcardS, hunion, Finset.card_insert_of_notMem (Finset.notMem_erase b₀ _)]
        exact Nat.add_le_add_right hsub 1
      · rw [ht'_erase S ha₀]
        exact hhall S ha₀
    obtain ⟨σ, hσ⟩ := (all_card_le_biUnion_card_iff_exists t').mp hhall'
    have hσ₀ : σ a₀ = b₀ := by
      simpa only [t', ↓reduceIte, Finset.mem_singleton] using hσ a₀
    refine ⟨σ, hσ₀, fun a ↦ ?_⟩
    by_cases ha : a = a₀
    · rw [ha, hσ₀]
      exact hb₀
    · have hmem := hσ a
      simp only [t', ha, ↓reduceIte] at hmem
      exact Finset.mem_of_mem_erase hmem
  · rintro ⟨σ, hσ₀, hσt⟩
    refine ⟨hσ₀ ▸ hσt a₀, fun S ha₀ ↦ ?_⟩
    rw [← Finset.card_image_of_injective S σ.injective]
    refine Finset.card_le_card fun b hb ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_erase.mpr
      ⟨hσ₀ ▸ σ.injective.ne (ne_of_mem_of_not_mem ha ha₀), Finset.mem_biUnion.mpr ⟨a, ha, hσt a⟩⟩

/-- Basepoint-fixing Hall marriage theorem for permutations: for a finite type $\alpha$, a family
$t : \alpha \to \mathrm{Finset}\,\alpha$, and a basepoint $a_0 : \alpha$, there exists a
permutation $\sigma : \mathrm{Equiv.Perm}\,\alpha$ satisfying $\sigma(a_0) = a_0$ and
$\sigma(a) \in t(a)$ for all $a : \alpha$ if and only if $a_0 \in t(a_0)$ and every subset
$S \subseteq \alpha$ with $a_0 \notin S$ satisfies
$|S| \le |(\bigcup_{a \in S} t(a)) \setminus \{a_0\}|$. -/
theorem exists_fixing_of_hall_iff (t : α → Finset α) (a₀ : α) :
    (a₀ ∈ t a₀ ∧ ∀ S : Finset α, a₀ ∉ S → S.card ≤ ((S.biUnion t).erase a₀).card) ↔
      ∃ σ : Equiv.Perm α, σ a₀ = a₀ ∧ ∀ a, σ a ∈ t a :=
  exists_apply_eq_of_hall_iff t a₀ a₀

/-- Off-basepoint fixed-point Hall marriage theorem for permutations: for a finite type $\alpha$,
a family $t : \alpha \to \mathrm{Finset}\,\alpha$, and a basepoint $a_0 : \alpha$, there exists
a permutation $\sigma : \mathrm{Equiv.Perm}\,\alpha$ fixing $a_0$ ($\sigma(a_0) = a_0$) and
satisfying $\sigma(a) \in t(a)$ for every $a \ne a_0$ if and only if every subset
$S \subseteq \alpha$ with $a_0 \notin S$ satisfies
$|S| \le |(\bigcup_{a \in S} t(a)) \setminus \{a_0\}|$. -/
theorem exists_fixing_of_hall_ne_iff (t : α → Finset α) (a₀ : α) :
    (∀ S : Finset α, a₀ ∉ S → S.card ≤ ((S.biUnion t).erase a₀).card) ↔
      ∃ σ : Equiv.Perm α, σ a₀ = a₀ ∧ ∀ a, a ≠ a₀ → σ a ∈ t a := by
  let t' : α → Finset α := fun a ↦ if a = a₀ then {a₀} else t a
  have hcond : ∀ S : Finset α, a₀ ∉ S → S.biUnion t' = S.biUnion t := fun S ha₀ ↦
    Finset.biUnion_congr rfl fun a ha ↦ by
      simp only [t', ne_of_mem_of_not_mem ha ha₀, ↓reduceIte]
  have hiff1 :
      (∀ S : Finset α, a₀ ∉ S → S.card ≤ ((S.biUnion t).erase a₀).card) ↔
        a₀ ∈ t' a₀ ∧ ∀ S : Finset α, a₀ ∉ S → S.card ≤ ((S.biUnion t').erase a₀).card := by
    refine ⟨fun h ↦ ⟨?_, fun S ha₀ ↦ ?_⟩, fun h S ha₀ ↦ ?_⟩
    · simp only [t', ↓reduceIte, Finset.mem_singleton]
    · rw [hcond S ha₀]
      exact h S ha₀
    · rw [← hcond S ha₀]
      exact h.2 S ha₀
  refine hiff1.trans ((exists_fixing_of_hall_iff t' a₀).trans ⟨?_, ?_⟩)
  · rintro ⟨σ, hσ₀, hσt'⟩
    refine ⟨σ, hσ₀, fun a ha ↦ ?_⟩
    have hmem := hσt' a
    simp only [t', ha, ↓reduceIte] at hmem
    exact hmem
  · rintro ⟨σ, hσ₀, hσt⟩
    refine ⟨σ, hσ₀, fun a ↦ ?_⟩
    by_cases ha : a = a₀
    · simp only [t', ha, ↓reduceIte, Finset.mem_singleton, hσ₀]
    · simp only [t', ha, ↓reduceIte, hσt a ha]

end SetFamily

section Relational

/-- Relational Hall marriage theorem for permutations: for a finite type $\alpha$ and a decidable
relation $P : \alpha \to \alpha \to \mathrm{Prop}$, there exists a permutation
$\sigma : \mathrm{Equiv.Perm}\,\alpha$ satisfying $P(a, \sigma(a))$ for all $a : \alpha$ if and
only if $|S| \le |\{b : \alpha \mid \exists a \in S,\, P(a, b)\}|$ for every subset
$S \subseteq \alpha$. -/
theorem all_card_le_filter_card_iff_exists {α : Type*} [Fintype α]
    (P : α → α → Prop) [DecidableRel P] :
    (∀ S : Finset α, S.card ≤ (Finset.univ.filter fun b ↦ ∃ a ∈ S, P a b).card) ↔
      ∃ σ : Equiv.Perm α, ∀ a, P a (σ a) := by
  classical
  let t : α → Finset α := fun a ↦ Finset.univ.filter (P a)
  have hunion : ∀ S : Finset α,
      (Finset.univ.filter fun b ↦ ∃ a ∈ S, P a b) = S.biUnion t := by
    intro S
    ext b
    simp [t]
  have hmem : ∀ (σ : Equiv.Perm α) (a : α), P a (σ a) ↔ σ a ∈ t a := by
    intro σ a
    simp [t]
  simp only [hunion, hmem]
  exact all_card_le_biUnion_card_iff_exists t

/-- Relational off-basepoint fixed-point Hall marriage theorem for permutations: for a finite type
$\alpha$ with decidable equality, a decidable relation $P : \alpha \to \alpha \to \mathrm{Prop}$,
and a basepoint $a_0 : \alpha$, there exists a permutation $\sigma : \mathrm{Equiv.Perm}\,\alpha$
satisfying $\sigma(a_0) = a_0$ and $P(a, \sigma(a))$ for all $a \ne a_0$ if and only if every subset
$S \subseteq \alpha$ with $a_0 \notin S$ satisfies
$|S| \le |\{b : \alpha \mid b \ne a_0 \land \exists a \in S,\, P(a, b)\}|$. -/
theorem exists_fixing_of_hall_ne_rel_iff {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → α → Prop) [DecidableRel P] (a₀ : α) :
    (∀ S : Finset α, a₀ ∉ S →
      S.card ≤ (Finset.univ.filter fun b ↦ b ≠ a₀ ∧ ∃ a ∈ S, P a b).card) ↔
      ∃ σ : Equiv.Perm α, σ a₀ = a₀ ∧ ∀ a, a ≠ a₀ → P a (σ a) := by
  let t : α → Finset α := fun a ↦ Finset.univ.filter (P a)
  have hunion : ∀ S : Finset α,
      (Finset.univ.filter fun b ↦ b ≠ a₀ ∧ ∃ a ∈ S, P a b) = (S.biUnion t).erase a₀ := by
    intro S
    ext b
    simp [t, Finset.mem_erase]
  have hmem : ∀ (σ : Equiv.Perm α) (a : α), P a (σ a) ↔ σ a ∈ t a := by
    intro σ a
    simp [t]
  simp only [hunion, hmem]
  exact exists_fixing_of_hall_ne_iff t a₀

/-- Direct implication form of `Equiv.Perm.exists_fixing_of_hall_ne_rel_iff`: if every subset
$S \subseteq \alpha$ avoiding $a_0$ satisfies
$|S| \le |\{b : \alpha \mid b \ne a_0 \land \exists a \in S,\, P(a, b)\}|$, then there exists a
permutation $\sigma : \mathrm{Equiv.Perm}\,\alpha$ with $\sigma(a_0) = a_0$ and
$P(a, \sigma(a))$ for all $a \ne a_0$. -/
theorem exists_fixing_of_hall_ne_rel {α : Type*} [Fintype α] [DecidableEq α]
    {P : α → α → Prop} [DecidableRel P] {a₀ : α}
    (h : ∀ S : Finset α, a₀ ∉ S →
      S.card ≤ (Finset.univ.filter fun b ↦ b ≠ a₀ ∧ ∃ a ∈ S, P a b).card) :
    ∃ σ : Equiv.Perm α, σ a₀ = a₀ ∧ ∀ a, a ≠ a₀ → P a (σ a) :=
  (exists_fixing_of_hall_ne_rel_iff P a₀).mp h

end Relational

section Witnesses

/-- Positive non-vacuity witness on the nontrivial type `Fin 3`: the family
$(\emptyset, \{1, 2\}, \{1\})$ omits $0$ from $t(0)$ yet satisfies the off-basepoint Hall
condition at $a_0 = 0$ and admits a permutation $\sigma$ fixing $0$ with
$\sigma(a) \in t(a)$ for all $a \ne 0$. -/
theorem exists_fixing_zero_witness_fin3 :
    ∃ σ : Equiv.Perm (Fin 3), σ 0 = 0 ∧
      ∀ a, a ≠ 0 → σ a ∈ (![∅, {1, 2}, {1}] : Fin 3 → Finset (Fin 3)) a := by
  refine (exists_fixing_of_hall_ne_iff (![∅, {1, 2}, {1}] : Fin 3 → Finset (Fin 3)) 0).mp ?_
  decide

/-- Negative sharpness witness on `Fin 3`: the family $(\emptyset, \{2\}, \{2\})$ fails the
off-basepoint Hall condition at $S = \{1, 2\}$
($|S| = 2 > 1 = |(\bigcup_{a \in S} t(a)) \setminus \{0\}|$) and therefore admits no permutation
$\sigma$ fixing $0$ with $\sigma(a) \in t(a)$ for all $a \ne 0$. -/
theorem not_exists_fixing_zero_witness_fin3 :
    ¬ ∃ σ : Equiv.Perm (Fin 3), σ 0 = 0 ∧
      ∀ a, a ≠ 0 → σ a ∈ (![∅, {2}, {2}] : Fin 3 → Finset (Fin 3)) a := by
  rw [← exists_fixing_of_hall_ne_iff (![∅, {2}, {2}] : Fin 3 → Finset (Fin 3)) 0]
  push Not
  exact ⟨{1, 2}, by decide, by decide⟩

end Witnesses

end Equiv.Perm
