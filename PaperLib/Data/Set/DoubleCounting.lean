module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Set.Card

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Fiber Decompositions, Bipartite Double Counting, and Level-Set Sums

This module develops domain-agnostic fiber cardinality decompositions, uniform fiber bounds with
equality rigidity, bipartite incidence double-counting identities and degree inequalities, and
level-set cardinality and `AddCommMonoid`-weighted sum decompositions for finite sets via
`Set.ncard`, `Finset.sum`, and `finsum` (`∑ᶠ`).

## Main results

- `PaperLib.Set.ncard_eq_sum_ncard_fiber`, `PaperLib.Set.ncard_eq_finsum_ncard_fiber`,
  `PaperLib.Set.ncard_eq_mul_of_ncard_fiber_eq`, `PaperLib.Set.mul_le_ncard_of_le_ncard_fiber`,
  `PaperLib.Set.ncard_eq_mul_iff_ncard_fiber_eq_of_ge`,
  `PaperLib.Set.ncard_le_mul_of_ncard_fiber_le`,
  `PaperLib.Set.ncard_eq_mul_iff_ncard_fiber_eq_of_le`: fiber-sum decompositions of `Set.ncard`,
  uniform lower and upper fiber bounds, and equality characterizations.
- `PaperLib.Set.finsum_finsum_rel_eq`, `PaperLib.Set.sum_ncard_rel_eq_sum_ncard_rel`,
  `PaperLib.Set.finsum_ncard_rel_eq_finsum_ncard_rel`,
  `PaperLib.Set.ncard_mul_le_ncard_mul_of_rel`,
  `PaperLib.Set.ncard_mul_lt_ncard_mul_of_lt_of_le_rel`,
  `PaperLib.Set.ncard_mul_eq_ncard_mul_of_rel`, `PaperLib.Set.ncard_mul_not_lt_of_empty_rel`:
  weighted and unweighted bipartite double counting, degree bounds, and sharpness.
- `PaperLib.Set.sum_fiber_eq_ncard_nsmul`, `PaperLib.Set.sum_fiber_eq_ncard_mul`,
  `PaperLib.Set.sum_eq_sum_ncard_fiber_nsmul`, `PaperLib.Set.sum_eq_sum_ncard_fiber_mul`,
  `PaperLib.Set.ncard_add_ncard_of_dichotomy`,
  `PaperLib.Set.sum_eq_nsmul_add_nsmul_of_dichotomy`, `PaperLib.Set.sum_eq_of_dichotomy`,
  `PaperLib.Set.ncard_add_ncard_add_ncard_of_trichotomy`,
  `PaperLib.Set.sum_eq_nsmul_add_nsmul_add_nsmul_of_trichotomy`,
  `PaperLib.Set.sum_eq_of_trichotomy`: level-set cardinality and weighted-sum decompositions,
  including dichotomy and trichotomy specializations.

## References

* M. Aigner and G. M. Ziegler, *Proofs from THE BOOK*, Springer, Berlin, 1998
  (ISBN 3-540-63698-6).
* S. Jukna, *Extremal Combinatorics: With Applications in Computer Science*, 2nd ed., Springer,
  Heidelberg, 2011 (doi:10.1007/978-3-642-17364-6).
* M. Aigner, *Combinatorial theory*, Classics in Mathematics, Springer-Verlag, Berlin, 1997
  (doi:10.1007/978-3-642-59101-3).
-/

public section

namespace PaperLib.Set

open _root_.Set

section DoubleCounting

variable {α β : Type*}

private lemma finsum_mem_sep_eq_finsum_ite {γ M : Type*} [AddCommMonoid M]
    {s : Set γ} (P : γ → Prop) [DecidablePred P] (g : γ → M) :
    (∑ᶠ z ∈ {z ∈ s | P z}, g z) = ∑ᶠ z ∈ s, if P z then g z else 0 := by
  rw [finsum_mem_def, finsum_mem_def]
  congr 1 with z
  by_cases hz : z ∈ s <;> by_cases hP : P z <;>
    simp only [mem_sep_iff, hz, hP, and_self, and_false, false_and, not_false_eq_true,
      indicator_of_mem, indicator_of_notMem, ↓reduceIte]

private lemma finsum_mem_triple {γ M : Type*} [AddCommMonoid M] (f : γ → M) {a b c : γ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∑ᶠ y ∈ ({a, b, c} : Set γ), f y) = f a + f b + f c := by
  have ha : a ∉ ({b, c} : Set γ) := by
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨hab, hac⟩
  rw [finsum_mem_insert f ha ((finite_singleton c).insert b), finsum_mem_pair hbc, add_assoc]

/-! ### Fiber decomposition, uniform bounds, and equality rigidity -/

/-- If `f` maps a finite set `S` into a finite set `T`, then `S.ncard` equals the sum over
`hT.toFinset` of the fiber cardinalities `{x ∈ S | f x = y}.ncard`. -/
theorem ncard_eq_sum_ncard_fiber {S : Set α} {T : Set β} (hS : S.Finite) (hT : T.Finite)
    {f : α → β} (hf : MapsTo f S T) :
    S.ncard = ∑ y ∈ hT.toFinset, {x ∈ S | f x = y}.ncard := by
  have hU : ⋃ y ∈ T, {x ∈ S | f x = y} = S := by
    ext x
    simp only [mem_iUnion, mem_sep_iff, exists_prop]
    exact ⟨fun ⟨_, _, hx, _⟩ ↦ hx, fun hx ↦ ⟨f x, hf hx, hx, rfl⟩⟩
  have hdisj : T.PairwiseDisjoint fun y ↦ {x ∈ S | f x = y} :=
    fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (hx₁.2.symm.trans hx₂.2)
  nth_rw 1 [← hU]
  rw [hT.ncard_biUnion (fun _ _ ↦ hS.subset (sep_subset _ _)) hdisj,
    finsum_mem_eq_finite_toFinset_sum _ hT]

/-- If `f` maps a finite set `S` into a finite set `T`, then `S.ncard` equals the `finsum` over
`y ∈ T` of the fiber cardinalities `{x ∈ S | f x = y}.ncard`. -/
theorem ncard_eq_finsum_ncard_fiber {S : Set α} {T : Set β} (hS : S.Finite) (hT : T.Finite)
    {f : α → β} (hf : MapsTo f S T) :
    S.ncard = ∑ᶠ y ∈ T, {x ∈ S | f x = y}.ncard := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hT, ncard_eq_sum_ncard_fiber hS hT hf]

/-- If `f` maps a finite set `S` into a finite set `T` and every fiber over `y ∈ T` has
cardinality `c`, then `S.ncard = T.ncard * c`. -/
theorem ncard_eq_mul_of_ncard_fiber_eq {S : Set α} {T : Set β} (hS : S.Finite) (hT : T.Finite)
    {f : α → β} (hf : MapsTo f S T) {c : ℕ}
    (hfib : ∀ y ∈ T, {x ∈ S | f x = y}.ncard = c) :
    S.ncard = T.ncard * c := by
  rw [ncard_eq_sum_ncard_fiber hS hT hf,
    Finset.sum_congr rfl fun y hy ↦ hfib y (hT.mem_toFinset.mp hy),
    Finset.sum_const, smul_eq_mul, ncard_eq_toFinset_card T hT]

/-- If `f` maps a finite set `S` into a finite set `T` and every fiber over `y ∈ T` has
cardinality at least `c`, then `T.ncard * c ≤ S.ncard`. -/
theorem mul_le_ncard_of_le_ncard_fiber {S : Set α} {T : Set β} (hS : S.Finite) (hT : T.Finite)
    {f : α → β} (hf : MapsTo f S T) {c : ℕ}
    (hfib : ∀ y ∈ T, c ≤ {x ∈ S | f x = y}.ncard) :
    T.ncard * c ≤ S.ncard := by
  rw [ncard_eq_sum_ncard_fiber hS hT hf, ncard_eq_toFinset_card T hT, ← smul_eq_mul]
  exact Finset.card_nsmul_le_sum _ _ _ fun y hy ↦ hfib y (hT.mem_toFinset.mp hy)

/-- If `f` maps a finite set `S` into a finite set `T` and every fiber over `y ∈ T` has
cardinality at least `c`, then `S.ncard = T.ncard * c` if and only if every fiber over `y ∈ T`
has cardinality `c`. -/
theorem ncard_eq_mul_iff_ncard_fiber_eq_of_ge {S : Set α} {T : Set β}
    (hS : S.Finite) (hT : T.Finite) {f : α → β} (hf : MapsTo f S T) {c : ℕ}
    (hfib : ∀ y ∈ T, c ≤ {x ∈ S | f x = y}.ncard) :
    S.ncard = T.ncard * c ↔ ∀ y ∈ T, {x ∈ S | f x = y}.ncard = c := by
  have hconst : T.ncard * c = ∑ _ ∈ hT.toFinset, c := by
    rw [Finset.sum_const, smul_eq_mul, ncard_eq_toFinset_card T hT]
  rw [ncard_eq_sum_ncard_fiber hS hT hf, hconst, eq_comm,
    Finset.sum_eq_sum_iff_of_le fun y hy ↦ hfib y (hT.mem_toFinset.mp hy)]
  exact ⟨fun h y hy ↦ (h y (hT.mem_toFinset.mpr hy)).symm,
    fun h y hy ↦ (h y (hT.mem_toFinset.mp hy)).symm⟩

/-- If `f` maps a finite set `S` into a finite set `T` and every fiber over `y ∈ T` has
cardinality at most `c`, then `S.ncard ≤ T.ncard * c`. -/
theorem ncard_le_mul_of_ncard_fiber_le {S : Set α} {T : Set β} (hS : S.Finite) (hT : T.Finite)
    {f : α → β} (hf : MapsTo f S T) {c : ℕ}
    (hfib : ∀ y ∈ T, {x ∈ S | f x = y}.ncard ≤ c) :
    S.ncard ≤ T.ncard * c := by
  rw [ncard_eq_sum_ncard_fiber hS hT hf, ncard_eq_toFinset_card T hT, ← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun y hy ↦ hfib y (hT.mem_toFinset.mp hy)

/-- If `f` maps a finite set `S` into a finite set `T` and every fiber over `y ∈ T` has
cardinality at most `c`, then `S.ncard = T.ncard * c` if and only if every fiber over `y ∈ T`
has cardinality `c`. -/
theorem ncard_eq_mul_iff_ncard_fiber_eq_of_le {S : Set α} {T : Set β}
    (hS : S.Finite) (hT : T.Finite) {f : α → β} (hf : MapsTo f S T) {c : ℕ}
    (hfib : ∀ y ∈ T, {x ∈ S | f x = y}.ncard ≤ c) :
    S.ncard = T.ncard * c ↔ ∀ y ∈ T, {x ∈ S | f x = y}.ncard = c := by
  have hconst : T.ncard * c = ∑ _ ∈ hT.toFinset, c := by
    rw [Finset.sum_const, smul_eq_mul, ncard_eq_toFinset_card T hT]
  rw [ncard_eq_sum_ncard_fiber hS hT hf, hconst,
    Finset.sum_eq_sum_iff_of_le fun y hy ↦ hfib y (hT.mem_toFinset.mp hy)]
  exact ⟨fun h y hy ↦ h y (hT.mem_toFinset.mpr hy),
    fun h y hy ↦ h y (hT.mem_toFinset.mp hy)⟩

/-! ### Bipartite incidence double counting and degree bounds -/

/-- Weighted bipartite double counting over finite sets `A` and `B` for a binary relation `R` and
weights `w` valued in an additive commutative monoid `M`. -/
theorem finsum_finsum_rel_eq {M : Type*} [AddCommMonoid M] {A : Set α} {B : Set β}
    (hA : A.Finite) (hB : B.Finite) (R : α → β → Prop) (w : α → β → M) :
    (∑ᶠ x ∈ A, ∑ᶠ y ∈ {y ∈ B | R x y}, w x y) =
      ∑ᶠ y ∈ B, ∑ᶠ x ∈ {x ∈ A | R x y}, w x y := by
  classical
  simp_rw [finsum_mem_sep_eq_finsum_ite]
  exact finsum_mem_comm (fun x y ↦ if R x y then w x y else 0) hA hB

/-- Bipartite incidence double counting over finite sets `A` and `B` via `Finset.sum`: the sum of
left `R`-degrees over `hA.toFinset` equals the sum of right `R`-degrees over `hB.toFinset`. -/
theorem sum_ncard_rel_eq_sum_ncard_rel {A : Set α} {B : Set β}
    (hA : A.Finite) (hB : B.Finite) (R : α → β → Prop) :
    ∑ x ∈ hA.toFinset, {y ∈ B | R x y}.ncard =
      ∑ y ∈ hB.toFinset, {x ∈ A | R x y}.ncard := by
  simpa only [finsum_mem_eq_finite_toFinset_sum _ hA, finsum_mem_eq_finite_toFinset_sum _ hB,
    finsum_one] using finsum_finsum_rel_eq hA hB R (fun _ _ ↦ (1 : ℕ))

/-- Bipartite incidence double counting over finite sets `A` and `B` via `finsum`: the sum of
left `R`-degrees over `x ∈ A` equals the sum of right `R`-degrees over `y ∈ B`. -/
theorem finsum_ncard_rel_eq_finsum_ncard_rel {A : Set α} {B : Set β}
    (hA : A.Finite) (hB : B.Finite) (R : α → β → Prop) :
    (∑ᶠ x ∈ A, {y ∈ B | R x y}.ncard) = ∑ᶠ y ∈ B, {x ∈ A | R x y}.ncard := by
  simpa only [finsum_one] using finsum_finsum_rel_eq hA hB R (fun _ _ ↦ (1 : ℕ))

/-- Bipartite degree inequality: for finite sets `A` and `B`, if every `x ∈ A` has at least `a`
`R`-neighbors in `B` and every `y ∈ B` has at most `b` `R`-neighbors in `A`, then
`A.ncard * a ≤ B.ncard * b`. -/
theorem ncard_mul_le_ncard_mul_of_rel {A : Set α} {B : Set β}
    (hA : A.Finite) (hB : B.Finite) (R : α → β → Prop) {a b : ℕ}
    (hA_deg : ∀ x ∈ A, a ≤ {y ∈ B | R x y}.ncard)
    (hB_deg : ∀ y ∈ B, {x ∈ A | R x y}.ncard ≤ b) :
    A.ncard * a ≤ B.ncard * b :=
  calc A.ncard * a
    _ = hA.toFinset.card • a := by rw [ncard_eq_toFinset_card A hA, smul_eq_mul]
    _ ≤ ∑ x ∈ hA.toFinset, {y ∈ B | R x y}.ncard :=
      Finset.card_nsmul_le_sum _ _ _ fun x hx ↦ hA_deg x (hA.mem_toFinset.mp hx)
    _ = ∑ y ∈ hB.toFinset, {x ∈ A | R x y}.ncard :=
      sum_ncard_rel_eq_sum_ncard_rel hA hB R
    _ ≤ hB.toFinset.card • b :=
      Finset.sum_le_card_nsmul _ _ _ fun y hy ↦ hB_deg y (hB.mem_toFinset.mp hy)
    _ = B.ncard * b := by rw [ncard_eq_toFinset_card B hB, smul_eq_mul]

/-- Strict bipartite degree inequality: for a finite nonempty set `A` and a finite set `B`, if
every `x ∈ A` has strictly more than `a` `R`-neighbors in `B` and every `y ∈ B` has at most `b`
`R`-neighbors in `A`, then `A.ncard * a < B.ncard * b`. -/
theorem ncard_mul_lt_ncard_mul_of_lt_of_le_rel {A : Set α} {B : Set β}
    (hA : A.Finite) (hB : B.Finite) (hA_ne : A.Nonempty) (R : α → β → Prop) {a b : ℕ}
    (hA_deg : ∀ x ∈ A, a < {y ∈ B | R x y}.ncard)
    (hB_deg : ∀ y ∈ B, {x ∈ A | R x y}.ncard ≤ b) :
    A.ncard * a < B.ncard * b :=
  calc A.ncard * a
    _ = ∑ _ ∈ hA.toFinset, a := by
      rw [Finset.sum_const, smul_eq_mul, ncard_eq_toFinset_card A hA]
    _ < ∑ x ∈ hA.toFinset, {y ∈ B | R x y}.ncard :=
      Finset.sum_lt_sum_of_nonempty (hA.toFinset_nonempty.mpr hA_ne) fun x hx ↦
        hA_deg x (hA.mem_toFinset.mp hx)
    _ = ∑ y ∈ hB.toFinset, {x ∈ A | R x y}.ncard :=
      sum_ncard_rel_eq_sum_ncard_rel hA hB R
    _ ≤ hB.toFinset.card • b :=
      Finset.sum_le_card_nsmul _ _ _ fun y hy ↦ hB_deg y (hB.mem_toFinset.mp hy)
    _ = B.ncard * b := by rw [ncard_eq_toFinset_card B hB, smul_eq_mul]

/-- Regular bipartite double counting: for finite sets `A` and `B`, if every `x ∈ A` has `a`
`R`-neighbors in `B` and every `y ∈ B` has `b` `R`-neighbors in `A`, then
`A.ncard * a = B.ncard * b`. -/
theorem ncard_mul_eq_ncard_mul_of_rel {A : Set α} {B : Set β}
    (hA : A.Finite) (hB : B.Finite) (R : α → β → Prop) {a b : ℕ}
    (hA_deg : ∀ x ∈ A, {y ∈ B | R x y}.ncard = a)
    (hB_deg : ∀ y ∈ B, {x ∈ A | R x y}.ncard = b) :
    A.ncard * a = B.ncard * b :=
  le_antisymm
    (ncard_mul_le_ncard_mul_of_rel hA hB R
      (fun x hx ↦ (hA_deg x hx).ge) (fun y hy ↦ (hB_deg y hy).le))
    (ncard_mul_le_ncard_mul_of_rel hB hA (Function.swap R)
      (fun y hy ↦ (hB_deg y hy).ge) (fun x hx ↦ (hA_deg x hx).le))

/-- Sharpness witness showing that `A.Nonempty` cannot be omitted in
`PaperLib.Set.ncard_mul_lt_ncard_mul_of_lt_of_le_rel`: for `A = ∅` and `B = ∅`, both universal
degree hypotheses hold vacuously yet `A.ncard * a = B.ncard * b`. -/
theorem ncard_mul_not_lt_of_empty_rel (R : α → β → Prop) (a b : ℕ) :
    (∀ x ∈ (∅ : Set α), a < {y ∈ (∅ : Set β) | R x y}.ncard) ∧
    (∀ y ∈ (∅ : Set β), {x ∈ (∅ : Set α) | R x y}.ncard ≤ b) ∧
    ¬ ((∅ : Set α).ncard * a < (∅ : Set β).ncard * b) := by
  simp

example :
    let A : Set ℕ := {0, 1}
    let B : Set ℕ := {0, 1, 2}
    A.ncard = 2 ∧
    B.ncard = 3 ∧
    (∀ x ∈ A, 1 < {y ∈ B | x ≤ y}.ncard) ∧
    (∀ y ∈ B, {x ∈ A | x ≤ y}.ncard ≤ 2) ∧
    A.ncard * 1 < B.ncard * 2 := by
  dsimp only
  have hAfin : ({0, 1} : Set ℕ).Finite := (finite_singleton 1).insert 0
  have hBfin : ({0, 1, 2} : Set ℕ).Finite := ((finite_singleton 2).insert 1).insert 0
  have hAcard : ({0, 1} : Set ℕ).ncard = 2 := ncard_pair (by omega)
  have h12card : ({1, 2} : Set ℕ).ncard = 2 := ncard_pair (by omega)
  have hBcard : ({0, 1, 2} : Set ℕ).ncard = 3 := by
    rw [ncard_insert_of_notMem (by simp) ((finite_singleton 2).insert 1), h12card]
  have hAdeg : ∀ x ∈ ({0, 1} : Set ℕ), 1 < {y ∈ ({0, 1, 2} : Set ℕ) | x ≤ y}.ncard := by
    rintro x (rfl | rfl)
    · have hEq : {y ∈ ({0, 1, 2} : Set ℕ) | 0 ≤ y} = {0, 1, 2} := by
        ext y
        simp
      rw [hEq, hBcard]
      omega
    · have hEq : {y ∈ ({0, 1, 2} : Set ℕ) | 1 ≤ y} = {1, 2} := by
        ext y
        simp only [mem_ofPred, mem_insert_iff, mem_singleton_iff]
        omega
      rw [hEq, h12card]
      omega
  have hBdeg : ∀ y ∈ ({0, 1, 2} : Set ℕ), {x ∈ ({0, 1} : Set ℕ) | x ≤ y}.ncard ≤ 2 := fun y _ ↦
    (ncard_le_ncard (sep_subset _ _) hAfin).trans_eq hAcard
  exact ⟨hAcard, hBcard, hAdeg, hBdeg,
    ncard_mul_lt_ncard_mul_of_lt_of_le_rel hAfin hBfin ⟨0, Or.inl rfl⟩ (· ≤ ·) hAdeg hBdeg⟩

/-! ### Level-set cardinality and weighted-sum decompositions -/

/-- Summing an `AddCommMonoid`-valued function `g` over `hSub.toFinset` for a finite level set
`{x ∈ A | g x = c}` yields `{x ∈ A | g x = c}.ncard • c`. -/
theorem sum_fiber_eq_ncard_nsmul {M : Type*} [AddCommMonoid M] {A : Set α}
    (g : α → M) (c : M) (hSub : {x ∈ A | g x = c}.Finite) :
    ∑ x ∈ hSub.toFinset, g x = {x ∈ A | g x = c}.ncard • c :=
  calc ∑ x ∈ hSub.toFinset, g x
    _ = ∑ _ ∈ hSub.toFinset, c :=
      Finset.sum_congr rfl fun x hx ↦ (hSub.mem_toFinset.mp hx).2
    _ = {x ∈ A | g x = c}.ncard • c := by
      rw [Finset.sum_const, ncard_eq_toFinset_card _ hSub]

/-- Summing a natural-number-valued function `g` over `hSub.toFinset` for a finite level set
`{x ∈ A | g x = c}` yields `{x ∈ A | g x = c}.ncard * c`. -/
theorem sum_fiber_eq_ncard_mul {A : Set α} (g : α → ℕ) (c : ℕ)
    (hSub : {x ∈ A | g x = c}.Finite) :
    ∑ x ∈ hSub.toFinset, g x = {x ∈ A | g x = c}.ncard * c := by
  rw [sum_fiber_eq_ncard_nsmul g c hSub, smul_eq_mul]

/-- Level-set sum decomposition: if `g : α → M` into an additive commutative monoid `M` maps a
finite set `A` into a finite set `V`, then summing `g` over `hA.toFinset` equals summing
`{x ∈ A | g x = v}.ncard • v` over `v ∈ hV.toFinset`. -/
theorem sum_eq_sum_ncard_fiber_nsmul {M : Type*} [AddCommMonoid M] {A : Set α} {V : Set M}
    (hA : A.Finite) (hV : V.Finite) {g : α → M} (hg : MapsTo g A V) :
    ∑ x ∈ hA.toFinset, g x = ∑ v ∈ hV.toFinset, {x ∈ A | g x = v}.ncard • v := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun x hx ↦ hV.mem_toFinset.mpr (hg (hA.mem_toFinset.mp hx)))]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hfib : {x ∈ A | g x = v}.Finite := hA.subset (sep_subset _ _)
  have hfin : {x ∈ hA.toFinset | g x = v} = hfib.toFinset := by
    ext x
    simp only [Finset.mem_filter, Finite.mem_toFinset, mem_sep_iff]
  rw [hfin, sum_fiber_eq_ncard_nsmul g v hfib]

/-- Level-set sum decomposition in `ℕ`: if `g : α → ℕ` maps a finite set `A` into a finite set
`V`, then summing `g` over `hA.toFinset` equals summing `{x ∈ A | g x = v}.ncard * v` over
`v ∈ hV.toFinset`. -/
theorem sum_eq_sum_ncard_fiber_mul {A : Set α} {V : Set ℕ}
    (hA : A.Finite) (hV : V.Finite) {g : α → ℕ} (hg : MapsTo g A V) :
    ∑ x ∈ hA.toFinset, g x = ∑ v ∈ hV.toFinset, {x ∈ A | g x = v}.ncard * v := by
  simpa only [smul_eq_mul] using sum_eq_sum_ncard_fiber_nsmul hA hV hg

/-- Dichotomy cardinality decomposition: if `g : α → β` takes only two distinct values `a ≠ b` on
a finite set `A`, then the cardinalities of the two level sets sum to `A.ncard`. -/
theorem ncard_add_ncard_of_dichotomy {A : Set α} (hA : A.Finite) (g : α → β) {a b : β}
    (hab : a ≠ b) (hg : ∀ x ∈ A, g x = a ∨ g x = b) :
    {x ∈ A | g x = a}.ncard + {x ∈ A | g x = b}.ncard = A.ncard := by
  have hmaps : MapsTo g A {a, b} := fun x hx ↦ by
    simpa only [mem_insert_iff, mem_singleton_iff] using hg x hx
  rw [ncard_eq_finsum_ncard_fiber hA ((finite_singleton b).insert a) hmaps, finsum_mem_pair hab]

/-- Dichotomy weighted-sum decomposition in an additive commutative monoid `M`: if `g : α → M`
takes only two distinct values `a ≠ b` on a finite set `A`, then the sum of `g` over
`hA.toFinset` equals `{x ∈ A | g x = a}.ncard • a + {x ∈ A | g x = b}.ncard • b`. -/
theorem sum_eq_nsmul_add_nsmul_of_dichotomy {M : Type*} [AddCommMonoid M] {A : Set α}
    (hA : A.Finite) (g : α → M) {a b : M} (hab : a ≠ b) (hg : ∀ x ∈ A, g x = a ∨ g x = b) :
    ∑ x ∈ hA.toFinset, g x = {x ∈ A | g x = a}.ncard • a + {x ∈ A | g x = b}.ncard • b := by
  have hV : ({a, b} : Set M).Finite := (finite_singleton b).insert a
  have hmaps : MapsTo g A {a, b} := fun x hx ↦ by
    simpa only [mem_insert_iff, mem_singleton_iff] using hg x hx
  rw [sum_eq_sum_ncard_fiber_nsmul hA hV hmaps, ← finsum_mem_eq_finite_toFinset_sum _ hV,
    finsum_mem_pair hab]

/-- Dichotomy sum decomposition in `ℕ`: if `g : α → ℕ` takes only two distinct values `a ≠ b` on
a finite set `A`, then the sum of `g` over `hA.toFinset` equals
`{x ∈ A | g x = a}.ncard * a + {x ∈ A | g x = b}.ncard * b`. -/
theorem sum_eq_of_dichotomy {A : Set α} (hA : A.Finite) (g : α → ℕ) {a b : ℕ}
    (hab : a ≠ b) (hg : ∀ x ∈ A, g x = a ∨ g x = b) :
    ∑ x ∈ hA.toFinset, g x = {x ∈ A | g x = a}.ncard * a + {x ∈ A | g x = b}.ncard * b := by
  simpa only [smul_eq_mul] using sum_eq_nsmul_add_nsmul_of_dichotomy hA g hab hg

/-- Trichotomy cardinality decomposition: if `g : α → β` takes only three pairwise distinct values
`a`, `b`, `c` on a finite set `A`, then the cardinalities of the three level sets sum to
`A.ncard`. -/
theorem ncard_add_ncard_add_ncard_of_trichotomy {A : Set α} (hA : A.Finite) (g : α → β)
    {a b c : β} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hg : ∀ x ∈ A, g x = a ∨ g x = b ∨ g x = c) :
    {x ∈ A | g x = a}.ncard + {x ∈ A | g x = b}.ncard + {x ∈ A | g x = c}.ncard = A.ncard := by
  have hV : ({a, b, c} : Set β).Finite := ((finite_singleton c).insert b).insert a
  have hmaps : MapsTo g A {a, b, c} := fun x hx ↦ by
    simpa only [mem_insert_iff, mem_singleton_iff] using hg x hx
  rw [ncard_eq_finsum_ncard_fiber hA hV hmaps, finsum_mem_triple _ hab hac hbc]

/-- Trichotomy weighted-sum decomposition in an additive commutative monoid `M`: if `g : α → M`
takes only three pairwise distinct values `a`, `b`, `c` on a finite set `A`, then the sum of `g`
over `hA.toFinset` decomposes into the sum of `ncard • value` over the three level sets. -/
theorem sum_eq_nsmul_add_nsmul_add_nsmul_of_trichotomy {M : Type*} [AddCommMonoid M] {A : Set α}
    (hA : A.Finite) (g : α → M) {a b c : M} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hg : ∀ x ∈ A, g x = a ∨ g x = b ∨ g x = c) :
    ∑ x ∈ hA.toFinset, g x =
      {x ∈ A | g x = a}.ncard • a + {x ∈ A | g x = b}.ncard • b +
        {x ∈ A | g x = c}.ncard • c := by
  have hV : ({a, b, c} : Set M).Finite := ((finite_singleton c).insert b).insert a
  have hmaps : MapsTo g A {a, b, c} := fun x hx ↦ by
    simpa only [mem_insert_iff, mem_singleton_iff] using hg x hx
  rw [sum_eq_sum_ncard_fiber_nsmul hA hV hmaps, ← finsum_mem_eq_finite_toFinset_sum _ hV,
    finsum_mem_triple _ hab hac hbc]

/-- Trichotomy sum decomposition in `ℕ`: if `g : α → ℕ` takes only three pairwise distinct values
`a`, `b`, `c` on a finite set `A`, then the sum of `g` over `hA.toFinset` decomposes into the sum
of `ncard * value` over the three level sets. -/
theorem sum_eq_of_trichotomy {A : Set α} (hA : A.Finite) (g : α → ℕ)
    {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hg : ∀ x ∈ A, g x = a ∨ g x = b ∨ g x = c) :
    ∑ x ∈ hA.toFinset, g x =
      {x ∈ A | g x = a}.ncard * a + {x ∈ A | g x = b}.ncard * b +
        {x ∈ A | g x = c}.ncard * c := by
  simpa only [smul_eq_mul] using
    sum_eq_nsmul_add_nsmul_add_nsmul_of_trichotomy hA g hab hac hbc hg

end DoubleCounting

end PaperLib.Set
