/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases

/-!
# Multi-Sorted Polymorphisms, Certificates, $\Phi$-Triviality, and Impossibility Domains

Foundational definitions and structural lemmas for multi-sorted polymorphisms of predicates
$P \subseteq \prod_{i \in \iota} A_i$, partial-assignment certificates, $\Phi$-triviality,
unanimity, supportiveness, and impossibility domains:

1. **Predicates and non-degeneracy**: `PaperLib.Polymorphism.IsNonDegenerate` requiring
   surjectivity of every coordinate projection and coordinate dependence at every index, together
   with nonemptiness, properness, and non-singleton index cardinality bounds.
2. **Multi-sorted polymorphisms**: `PaperLib.Polymorphism.IsPolymorphism`, projection polymorphisms,
   unary composition, iteration, finite-alphabet inversion of bijective polymorphisms, diagonal
   restriction, argument swapping, and fixing the first or last coordinate at a tuple in $P$.
3. **Certificates and $\Phi$-triviality**: partial-assignment certificates
   (`PaperLib.Polymorphism.IsCertificate`, `PaperLib.Polymorphism.ConformsTo`,
   `PaperLib.Polymorphism.IsCertificateType`), $\Phi$-dictatorial tuples
   (`PaperLib.Polymorphism.IsDictatorialType`), arity-$n$ and global $\Phi$-triviality
   (`PaperLib.Polymorphism.IsPhiTrivialAt`, `PaperLib.Polymorphism.IsPhiTrivial`), $0$-ary
   certificate triviality, and the $2 \implies 1$ arity reduction.
4. **Unanimity, supportiveness, and impossibility domains**: `PaperLib.Polymorphism.IsUnanimous`,
   `PaperLib.Polymorphism.IsSupportive`, `PaperLib.Polymorphism.IsUnanimousImpossibilityDomain`, and
   `PaperLib.Polymorphism.IsSupportiveImpossibilityDomain`.
5. **Non-vacuity and separation witnesses**: `PaperLib.Polymorphism.notAllEqual`
   ($P_{\mathrm{3NAE}}$) and `PaperLib.Polymorphism.evenParityFinThree` ($P_{\mathrm{even}}$) on
   $\mathrm{Fin}\,3 \to \mathrm{Bool}$.

## Main declarations

- `PaperLib.Polymorphism.IsNonDegenerate`, `PaperLib.Polymorphism.isNonDegenerate_def`,
  `PaperLib.Polymorphism.isNonDegenerate_iff`,
  `PaperLib.Polymorphism.IsNonDegenerate.exists_apply_eq`,
  `PaperLib.Polymorphism.IsNonDegenerate.exists_update_not_mem`,
  `PaperLib.Polymorphism.IsNonDegenerate.nonempty`,
  `PaperLib.Polymorphism.IsNonDegenerate.ne_univ`,
  `PaperLib.Polymorphism.IsNonDegenerate.two_le_card`:
  non-degenerate predicates and their basic structural consequences.
- `PaperLib.Polymorphism.IsPolymorphism`, `PaperLib.Polymorphism.isPolymorphism_def`,
  `PaperLib.Polymorphism.isPolymorphism_iff`, `PaperLib.Polymorphism.isPolymorphism_proj`,
  `PaperLib.Polymorphism.isPolymorphism_id`, `PaperLib.Polymorphism.IsPolymorphism.comp_unary`,
  `PaperLib.Polymorphism.IsPolymorphism.iterate_unary`,
  `PaperLib.Polymorphism.IsPolymorphism.inv_of_bijective`,
  `PaperLib.Polymorphism.IsPolymorphism.diag`, `PaperLib.Polymorphism.IsPolymorphism.restrictLast`,
  `PaperLib.Polymorphism.IsPolymorphism.restrictFirst`,
  `PaperLib.Polymorphism.IsPolymorphism.swapTwo`,
  `PaperLib.Polymorphism.IsPolymorphism.extendLeft`:
  multi-sorted polymorphisms and closure operations.
- `PaperLib.Polymorphism.IsCertificate`, `PaperLib.Polymorphism.isCertificate_def`,
  `PaperLib.Polymorphism.isCertificate_iff`, `PaperLib.Polymorphism.not_isCertificate_none`,
  `PaperLib.Polymorphism.IsCertificate.preimage_of_bijective`,
  `PaperLib.Polymorphism.ConformsTo`, `PaperLib.Polymorphism.conformsTo_def`,
  `PaperLib.Polymorphism.conformsTo_iff`, `PaperLib.Polymorphism.IsCertificateType`,
  `PaperLib.Polymorphism.isCertificateType_def`, `PaperLib.Polymorphism.isCertificateType_iff`,
  `PaperLib.Polymorphism.IsCertificateType.of_zero`,
  `PaperLib.Polymorphism.IsCertificateType.of_extendLeft`,
  `PaperLib.Polymorphism.IsCertificateType.of_const_on_cert`,
  `PaperLib.Polymorphism.IsDictatorialType`, `PaperLib.Polymorphism.isDictatorialType_def`,
  `PaperLib.Polymorphism.isDictatorialType_iff`, `PaperLib.Polymorphism.IsPhiTrivialAt`,
  `PaperLib.Polymorphism.isPhiTrivialAt_def`, `PaperLib.Polymorphism.isPhiTrivialAt_iff`,
  `PaperLib.Polymorphism.IsPhiTrivial`, `PaperLib.Polymorphism.isPhiTrivial_def`,
  `PaperLib.Polymorphism.isPhiTrivial_iff`, `PaperLib.Polymorphism.IsPhiTrivial.at`,
  `PaperLib.Polymorphism.isPhiTrivialAt_zero`, `PaperLib.Polymorphism.IsPhiTrivialAt.one_of_two`,
  `PaperLib.Polymorphism.id_mem_of_isPhiTrivialAt_one`:
  certificates, $\Phi$-dictatoriality, and $\Phi$-triviality.
- `PaperLib.Polymorphism.IsUnanimous`, `PaperLib.Polymorphism.isUnanimous_def`,
  `PaperLib.Polymorphism.isUnanimous_iff`, `PaperLib.Polymorphism.IsSupportive`,
  `PaperLib.Polymorphism.isSupportive_def`, `PaperLib.Polymorphism.isSupportive_iff`,
  `PaperLib.Polymorphism.IsSupportive.isUnanimous`,
  `PaperLib.Polymorphism.IsUnanimousImpossibilityDomain`,
  `PaperLib.Polymorphism.isUnanimousImpossibilityDomain_def`,
  `PaperLib.Polymorphism.isUnanimousImpossibilityDomain_iff`,
  `PaperLib.Polymorphism.IsSupportiveImpossibilityDomain`,
  `PaperLib.Polymorphism.isSupportiveImpossibilityDomain_def`,
  `PaperLib.Polymorphism.isSupportiveImpossibilityDomain_iff`,
  `PaperLib.Polymorphism.IsUnanimousImpossibilityDomain.isSupportiveImpossibilityDomain`:
  unanimity, supportiveness, and impossibility domains.
- `PaperLib.Polymorphism.notAllEqual`, `PaperLib.Polymorphism.isNonDegenerate_notAllEqual`,
  `PaperLib.Polymorphism.evenParityFinThree`,
  `PaperLib.Polymorphism.isNonDegenerate_evenParityFinThree`,
  `PaperLib.Polymorphism.not_isUnanimousImpossibilityDomain_evenParityFinThree`,
  `PaperLib.Polymorphism.not_isPhiTrivialAt_two_evenParityFinThree`:
  concrete ternary Boolean witnesses.
-/

public section

namespace PaperLib.Polymorphism

/-! ### Predicates and Non-Degeneracy -/

section NonDegenerate

variable {ι : Type*} {A : ι → Type*}

/-- A predicate `P : Set (∀ i, A i)` is non-degenerate if every coordinate projection is
surjective and `P` depends on every coordinate `i`. -/
@[expose] def IsNonDegenerate (P : Set (∀ i, A i)) : Prop :=
  (∀ i (σ : A i), ∃ y ∈ P, y i = σ) ∧
    ∀ i, ∃ y ∈ P, ∃ σ : A i, ∃ z ∉ P, z i = σ ∧ ∀ j, j ≠ i → z j = y j

/-- Definitional unfolding of `PaperLib.Polymorphism.IsNonDegenerate`. -/
lemma isNonDegenerate_def (P : Set (∀ i, A i)) :
    IsNonDegenerate P =
      ((∀ i (σ : A i), ∃ y ∈ P, y i = σ) ∧
        ∀ i, ∃ y ∈ P, ∃ σ : A i, ∃ z ∉ P, z i = σ ∧ ∀ j, j ≠ i → z j = y j) := rfl

/-- Logical characterization of `PaperLib.Polymorphism.IsNonDegenerate`. -/
@[grind =]
lemma isNonDegenerate_iff {P : Set (∀ i, A i)} :
    IsNonDegenerate P ↔
      (∀ i (σ : A i), ∃ y ∈ P, y i = σ) ∧
        ∀ i, ∃ y ∈ P, ∃ σ : A i, ∃ z ∉ P, z i = σ ∧ ∀ j, j ≠ i → z j = y j := Iff.rfl

/-- Surjectivity of coordinate projection for a non-degenerate predicate. -/
theorem IsNonDegenerate.exists_apply_eq {P : Set (∀ i, A i)} (hP : IsNonDegenerate P)
    (i : ι) (σ : A i) : ∃ y ∈ P, y i = σ :=
  hP.1 i σ

/-- Dependence on coordinate `i` for a non-degenerate predicate. -/
theorem IsNonDegenerate.exists_diff_not_mem {P : Set (∀ i, A i)} (hP : IsNonDegenerate P)
    (i : ι) : ∃ y ∈ P, ∃ z ∉ P, ∀ j, j ≠ i → z j = y j := by
  obtain ⟨y, hy, _, z, hz, _, hdiff⟩ := hP.2 i
  exact ⟨y, hy, z, hz, hdiff⟩

/-- Dependence on coordinate `i` using `Function.update` when `[DecidableEq ι]` is available. -/
theorem IsNonDegenerate.exists_update_not_mem [DecidableEq ι] {P : Set (∀ i, A i)}
    (hP : IsNonDegenerate P) (i : ι) :
    ∃ y ∈ P, ∃ σ : A i, Function.update y i σ ∉ P := by
  obtain ⟨y, hy, σ, z, hz, hzi, hdiff⟩ := hP.2 i
  have hzu : z = Function.update y i σ := by
    ext j
    by_cases hj : j = i
    · subst hj; simpa using hzi
    · simpa [hj] using hdiff j hj
  exact ⟨y, hy, σ, hzu ▸ hz⟩

/-- A non-degenerate predicate over a nonempty index set is nonempty. -/
theorem IsNonDegenerate.nonempty [Nonempty ι]
    {P : Set (∀ i, A i)} (hP : IsNonDegenerate P) : P.Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨y, hy, _⟩ := hP.2 i
  exact ⟨y, hy⟩

/-- A non-degenerate predicate over a nonempty index set is a proper subset of the product. -/
theorem IsNonDegenerate.ne_univ [Nonempty ι] {P : Set (∀ i, A i)} (hP : IsNonDegenerate P) :
    P ≠ Set.univ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨_, _, _, z, hnot, _, _⟩ := hP.2 i
  intro huniv
  exact hnot (huniv ▸ Set.mem_univ _)

/-- A non-degenerate predicate over a finite nonempty index set has at least two coordinates. -/
theorem IsNonDegenerate.two_le_card [Fintype ι] [Nonempty ι] {P : Set (∀ i, A i)}
    (hP : IsNonDegenerate P) : 2 ≤ Fintype.card ι := by
  by_contra hlt
  have hle : Fintype.card ι ≤ 1 := by omega
  have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hle
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨_, _, σ, z, hnot, hzi, _⟩ := hP.2 i
  obtain ⟨w, hwP, hwi⟩ := hP.1 i σ
  have hwz : w = z := by
    ext j
    rw [Subsingleton.elim j i, hwi, hzi]
  exact hnot (hwz ▸ hwP)

end NonDegenerate

/-! ### Multi-Sorted Polymorphisms -/

section PolymorphismDefs

variable {ι : Type*} {A : ι → Type*}

/-- A family of `n`-ary coordinatewise operations `f : ∀ i, (Fin n → A i) → A i` is a
polymorphism of `P` if applying `f` row-wise to any `n`-column matrix whose columns lie in `P`
produces an element of `P`. -/
@[expose] def IsPolymorphism (P : Set (∀ i, A i)) {n : ℕ} (f : ∀ i, (Fin n → A i) → A i) : Prop :=
  ∀ x : ∀ i, Fin n → A i, (∀ j : Fin n, (fun i ↦ x i j) ∈ P) → (fun i ↦ f i (x i)) ∈ P

/-- Definitional unfolding of `PaperLib.Polymorphism.IsPolymorphism`. -/
lemma isPolymorphism_def (P : Set (∀ i, A i)) {n : ℕ} (f : ∀ i, (Fin n → A i) → A i) :
    IsPolymorphism P f =
      ∀ x : ∀ i, Fin n → A i, (∀ j : Fin n, (fun i ↦ x i j) ∈ P) → (fun i ↦ f i (x i)) ∈ P :=
  rfl

/-- Logical characterization of `PaperLib.Polymorphism.IsPolymorphism`. -/
@[grind =]
lemma isPolymorphism_iff {P : Set (∀ i, A i)} {n : ℕ} {f : ∀ i, (Fin n → A i) → A i} :
    IsPolymorphism P f ↔
      ∀ x : ∀ i, Fin n → A i, (∀ j : Fin n, (fun i ↦ x i j) ∈ P) → (fun i ↦ f i (x i)) ∈ P :=
  Iff.rfl

/-- Coordinate projection `x ↦ x j` is a polymorphism of every predicate `P`. -/
theorem isPolymorphism_proj (P : Set (∀ i, A i)) {n : ℕ} (j : Fin n) :
    IsPolymorphism P (fun _ (x : Fin n → _) ↦ x j) :=
  fun _ hx ↦ hx j

/-- The unary identity tuple is a polymorphism of every predicate `P`. -/
theorem isPolymorphism_id (P : Set (∀ i, A i)) :
    IsPolymorphism P (fun i (x : Fin 1 → A i) ↦ x 0) :=
  isPolymorphism_proj P 0

/-- Composition of a unary polymorphism with an `n`-ary polymorphism is an `n`-ary polymorphism. -/
theorem IsPolymorphism.comp_unary {P : Set (∀ i, A i)} {g : ∀ i, (Fin 1 → A i) → A i}
    (hg : IsPolymorphism P g) {n : ℕ} {f : ∀ i, (Fin n → A i) → A i}
    (hf : IsPolymorphism P f) :
    IsPolymorphism P (fun i x ↦ g i (fun _ ↦ f i x)) := by
  intro x hx
  exact hg (fun i _ ↦ f i (x i)) (fun _ ↦ hf x hx)

/-- Any iterate of a unary polymorphism is a unary polymorphism. -/
theorem IsPolymorphism.iterate_unary {P : Set (∀ i, A i)} {φ : ∀ i, A i → A i}
    (hφ : IsPolymorphism P (fun i (x : Fin 1 → A i) ↦ φ i (x 0))) (r : ℕ) :
    IsPolymorphism P (fun i (x : Fin 1 → A i) ↦ (φ i)^[r] (x 0)) := by
  induction r with
  | zero => exact isPolymorphism_id P
  | succ r ih =>
    intro x hx
    simpa [Function.iterate_succ_apply'] using hφ (fun i _ ↦ (φ i)^[r] (x i 0)) (fun _ ↦ ih x hx)

/-- Over finite index sets and finite alphabets, the coordinatewise inverse of a bijective unary
polymorphism is again a unary polymorphism. -/
theorem IsPolymorphism.inv_of_bijective [Finite ι] [∀ i, Finite (A i)]
    {P : Set (∀ i, A i)} {φ : ∀ i, Equiv.Perm (A i)}
    (hφ : IsPolymorphism P (fun i (x : Fin 1 → A i) ↦ φ i (x 0))) :
    IsPolymorphism P (fun i (x : Fin 1 → A i) ↦ (φ i).symm (x 0)) := by
  classical
  let N : ℕ := orderOf (fun i ↦ φ i : ∀ i, Equiv.Perm (A i))
  have hNpos : 0 < N := orderOf_pos _
  have hpow : (fun i ↦ φ i : ∀ i, Equiv.Perm (A i)) ^ N = 1 := pow_orderOf_eq_one _
  have hinv_eq : ∀ i σ, (φ i).symm σ = (φ i)^[N - 1] σ := by
    intro i σ
    have hi : (φ i) ^ N = 1 := congr_fun hpow i
    have hmul : (φ i) * (φ i) ^ (N - 1) = 1 := by
      calc (φ i) * (φ i) ^ (N - 1)
          = (φ i) ^ 1 * (φ i) ^ (N - 1) := by rw [pow_one]
        _ = (φ i) ^ (1 + (N - 1)) := (pow_add (φ i) 1 (N - 1)).symm
        _ = (φ i) ^ N := by rw [Nat.add_sub_cancel' hNpos]
        _ = 1 := hi
    have hperm : (φ i).symm = (φ i) ^ (N - 1) := inv_eq_of_mul_eq_one_right hmul
    rw [hperm]
    rfl
  intro x hx
  have hiter := IsPolymorphism.iterate_unary hφ (N - 1) x hx
  simpa [hinv_eq] using hiter

/-- The diagonal unary operation `σ ↦ f i (fun _ ↦ σ)` of an `n`-ary polymorphism is a unary
polymorphism. -/
theorem IsPolymorphism.diag {P : Set (∀ i, A i)} {n : ℕ} {f : ∀ i, (Fin n → A i) → A i}
    (hf : IsPolymorphism P f) :
    IsPolymorphism P (fun i (x : Fin 1 → A i) ↦ f i (fun _ ↦ x 0)) :=
  fun x hx ↦ hf (fun i _ ↦ x i 0) (fun _ ↦ hx 0)

/-- Fixing the last coordinate of an `(n + 1)`-ary polymorphism at `y ∈ P` produces an `n`-ary
polymorphism. -/
theorem IsPolymorphism.restrictLast {P : Set (∀ i, A i)} {n : ℕ}
    {f : ∀ i, (Fin (n + 1) → A i) → A i} (hf : IsPolymorphism P f)
    {y : ∀ i, A i} (hy : y ∈ P) :
    IsPolymorphism P (fun i (x : Fin n → A i) ↦ f i (Fin.snoc x (y i))) := by
  intro x hx
  refine hf (fun i ↦ Fin.snoc (x i) (y i)) (fun j ↦ ?_)
  refine Fin.lastCases ?_ ?_ j
  · simpa using hy
  · intro k
    simpa using hx k

/-- Fixing the first coordinate of an `(n + 1)`-ary polymorphism at `y ∈ P` produces an `n`-ary
polymorphism. -/
theorem IsPolymorphism.restrictFirst {P : Set (∀ i, A i)} {n : ℕ}
    {f : ∀ i, (Fin (n + 1) → A i) → A i} (hf : IsPolymorphism P f)
    {y : ∀ i, A i} (hy : y ∈ P) :
    IsPolymorphism P (fun i (x : Fin n → A i) ↦ f i (Fin.cons (y i) x)) := by
  intro x hx
  refine hf (fun i ↦ Fin.cons (y i) (x i)) (fun j ↦ ?_)
  refine Fin.cases ?_ ?_ j
  · simpa using hy
  · intro k
    simpa using hx k

/-- Swapping the two arguments of a binary polymorphism produces a binary polymorphism. -/
theorem IsPolymorphism.swapTwo {P : Set (∀ i, A i)} {f : ∀ i, (Fin 2 → A i) → A i}
    (hf : IsPolymorphism P f) :
    IsPolymorphism P (fun i (x : Fin 2 → A i) ↦ f i ![x 1, x 0]) := by
  intro x hx
  refine hf (fun i ↦ ![x i 1, x i 0]) (fun j ↦ ?_)
  fin_cases j
  · simpa using hx 1
  · simpa using hx 0

/-- Extending a unary polymorphism by a dummy second argument yields a binary polymorphism. -/
theorem IsPolymorphism.extendLeft {P : Set (∀ i, A i)} {f : ∀ i, (Fin 1 → A i) → A i}
    (hf : IsPolymorphism P f) :
    IsPolymorphism P (fun i (x : Fin 2 → A i) ↦ f i (fun _ ↦ x 0)) :=
  fun x hx ↦ hf (fun i _ ↦ x i 0) (fun _ ↦ hx 0)

end PolymorphismDefs

/-! ### Certificates and $\Phi$-Triviality -/

section CertificatesAndTriviality

variable {ι : Type*} {A : ι → Type*}

/-- A partial assignment `ρ : ∀ i, Option (A i)` is a certificate for `P` if every full tuple
agreeing with `ρ` on its domain belongs to `P`. -/
@[expose] def IsCertificate (P : Set (∀ i, A i)) (ρ : ∀ i, Option (A i)) : Prop :=
  ∀ y : ∀ i, A i, (∀ i (σ : A i), ρ i = some σ → y i = σ) → y ∈ P

/-- Definitional unfolding of `PaperLib.Polymorphism.IsCertificate`. -/
lemma isCertificate_def (P : Set (∀ i, A i)) (ρ : ∀ i, Option (A i)) :
    IsCertificate P ρ =
      ∀ y : ∀ i, A i, (∀ i (σ : A i), ρ i = some σ → y i = σ) → y ∈ P := rfl

/-- Logical characterization of `PaperLib.Polymorphism.IsCertificate`. -/
@[grind =]
lemma isCertificate_iff {P : Set (∀ i, A i)} {ρ : ∀ i, Option (A i)} :
    IsCertificate P ρ ↔
      ∀ y : ∀ i, A i, (∀ i (σ : A i), ρ i = some σ → y i = σ) → y ∈ P := Iff.rfl

/-- For a non-degenerate predicate over a nonempty index set, the empty partial assignment is not
a certificate. -/
theorem not_isCertificate_none [Nonempty ι] {P : Set (∀ i, A i)} (hP : IsNonDegenerate P) :
    ¬ IsCertificate P (fun _ ↦ none) := by
  intro hcert
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨_, _, _, z, hnot, _, _⟩ := hP.2 i
  exact hnot (hcert z (fun _ _ h ↦ nomatch h))

/-- Pulling back a certificate along a tuple of bijections whose inverse is a unary polymorphism
yields a certificate. -/
theorem IsCertificate.preimage_of_bijective {P : Set (∀ i, A i)} {φ : ∀ i, Equiv.Perm (A i)}
    (hinv : IsPolymorphism P (fun i (x : Fin 1 → A i) ↦ (φ i).symm (x 0)))
    {ρ : ∀ i, Option (A i)} (hρ : IsCertificate P ρ) :
    IsCertificate P (fun i ↦ (ρ i).map (fun σ ↦ (φ i).symm σ)) := by
  intro y hy
  have hmem : (fun i ↦ φ i (y i)) ∈ P := by
    refine hρ (fun i ↦ φ i (y i)) (fun i σ hσ ↦ ?_)
    have hyi := hy i ((φ i).symm σ) (by simp [hσ])
    rw [hyi, (φ i).apply_symm_apply]
  simpa using hinv (fun i _ ↦ φ i (y i)) (fun _ ↦ hmem)

/-- An `n`-ary tuple `f` conforms to a partial assignment `ρ` if every coordinate `i` in the
domain of `ρ` is the constant function with value `ρ i`. -/
@[expose] def ConformsTo {n : ℕ} (f : ∀ i, (Fin n → A i) → A i) (ρ : ∀ i, Option (A i)) : Prop :=
  ∀ i (σ : A i), ρ i = some σ → ∀ x : Fin n → A i, f i x = σ

/-- Definitional unfolding of `PaperLib.Polymorphism.ConformsTo`. -/
lemma conformsTo_def {n : ℕ} (f : ∀ i, (Fin n → A i) → A i) (ρ : ∀ i, Option (A i)) :
    ConformsTo f ρ =
      ∀ i (σ : A i), ρ i = some σ → ∀ x : Fin n → A i, f i x = σ := rfl

/-- Logical characterization of `PaperLib.Polymorphism.ConformsTo`. -/
@[grind =]
lemma conformsTo_iff {n : ℕ} {f : ∀ i, (Fin n → A i) → A i} {ρ : ∀ i, Option (A i)} :
    ConformsTo f ρ ↔
      ∀ i (σ : A i), ρ i = some σ → ∀ x : Fin n → A i, f i x = σ := Iff.rfl

/-- An `n`-ary tuple `f` is of certificate type for `P` if it conforms to some certificate for
`P`. -/
@[expose]
def IsCertificateType (P : Set (∀ i, A i)) {n : ℕ} (f : ∀ i, (Fin n → A i) → A i) : Prop :=
  ∃ ρ : ∀ i, Option (A i), IsCertificate P ρ ∧ ConformsTo f ρ

/-- Definitional unfolding of `PaperLib.Polymorphism.IsCertificateType`. -/
lemma isCertificateType_def (P : Set (∀ i, A i)) {n : ℕ} (f : ∀ i, (Fin n → A i) → A i) :
    IsCertificateType P f =
      ∃ ρ : ∀ i, Option (A i), IsCertificate P ρ ∧ ConformsTo f ρ := rfl

/-- Logical characterization of `PaperLib.Polymorphism.IsCertificateType`. -/
@[grind =]
lemma isCertificateType_iff {P : Set (∀ i, A i)} {n : ℕ} {f : ∀ i, (Fin n → A i) → A i} :
    IsCertificateType P f ↔
      ∃ ρ : ∀ i, Option (A i), IsCertificate P ρ ∧ ConformsTo f ρ := Iff.rfl

/-- Every `0`-ary polymorphism of `P` is of certificate type. -/
theorem IsCertificateType.of_zero {P : Set (∀ i, A i)} {f : ∀ i, (Fin 0 → A i) → A i}
    (hf : IsPolymorphism P f) : IsCertificateType P f := by
  refine ⟨fun i ↦ some (f i Fin.elim0), ?_, ?_⟩
  · intro y hy
    have hmem : (fun i ↦ f i Fin.elim0) ∈ P := hf (fun _ ↦ Fin.elim0) (fun j ↦ j.elim0)
    have hy_eq : y = fun i ↦ f i Fin.elim0 := funext fun i ↦ hy i (f i Fin.elim0) rfl
    simpa [hy_eq] using hmem
  · intro i σ hσ x
    have hσ' : f i Fin.elim0 = σ := Option.some.inj hσ
    have hx : x = Fin.elim0 := funext fun j ↦ j.elim0
    rw [hx, hσ']

/-- If `x ↦ f i (fun _ ↦ x 0)` is of certificate type, then `f` is of certificate type. -/
theorem IsCertificateType.of_extendLeft {P : Set (∀ i, A i)} {f : ∀ i, (Fin 1 → A i) → A i}
    (h : IsCertificateType P (fun i (x : Fin 2 → A i) ↦ f i (fun _ ↦ x 0))) :
    IsCertificateType P f := by
  obtain ⟨ρ, hρ, hconf⟩ := h
  refine ⟨ρ, hρ, fun i σ hσ x ↦ ?_⟩
  have hx : x = (fun _ ↦ x 0) := funext fun j ↦ by rw [Fin.eq_zero j]
  rw [hx]
  exact hconf i σ hσ (fun _ ↦ x 0)

/-- If `f` is constant with value `ρ i` on `dom ρ` and `ρ` is a certificate, then `f` is of
certificate type. -/
theorem IsCertificateType.of_const_on_cert {P : Set (∀ i, A i)} {n : ℕ}
    {f : ∀ i, (Fin n → A i) → A i} {ρ : ∀ i, Option (A i)}
    (hρ : IsCertificate P ρ) (hconst : ConformsTo f ρ) :
    IsCertificateType P f :=
  ⟨ρ, hρ, hconst⟩

/-- An `n`-ary tuple `f` is of `Φ`-dictatorial type if there exist a coordinate `j : Fin n` and a
tuple `φ ∈ Φ` such that `f i x = φ i (x j)` for all `i` and `x`. -/
@[expose] def IsDictatorialType (Φ : Set (∀ i, A i → A i)) {n : ℕ}
    (f : ∀ i, (Fin n → A i) → A i) : Prop :=
  ∃ j : Fin n, ∃ φ ∈ Φ, ∀ i x, f i x = φ i (x j)

/-- Definitional unfolding of `PaperLib.Polymorphism.IsDictatorialType`. -/
lemma isDictatorialType_def (Φ : Set (∀ i, A i → A i)) {n : ℕ}
    (f : ∀ i, (Fin n → A i) → A i) :
    IsDictatorialType Φ f =
      ∃ j : Fin n, ∃ φ ∈ Φ, ∀ i x, f i x = φ i (x j) := rfl

/-- Logical characterization of `PaperLib.Polymorphism.IsDictatorialType`. -/
@[grind =]
lemma isDictatorialType_iff {Φ : Set (∀ i, A i → A i)} {n : ℕ}
    {f : ∀ i, (Fin n → A i) → A i} :
    IsDictatorialType Φ f ↔ ∃ j : Fin n, ∃ φ ∈ Φ, ∀ i x, f i x = φ i (x j) := Iff.rfl

/-- A predicate `P` is `Φ`-trivial at arity `n` if every `n`-ary polymorphism of `P` is either of
`Φ`-dictatorial type or of certificate type. -/
@[expose] def IsPhiTrivialAt (P : Set (∀ i, A i)) (Φ : Set (∀ i, A i → A i)) (n : ℕ) : Prop :=
  ∀ f : ∀ i, (Fin n → A i) → A i, IsPolymorphism P f →
    IsDictatorialType Φ f ∨ IsCertificateType P f

/-- Definitional unfolding of `PaperLib.Polymorphism.IsPhiTrivialAt`. -/
lemma isPhiTrivialAt_def (P : Set (∀ i, A i)) (Φ : Set (∀ i, A i → A i)) (n : ℕ) :
    IsPhiTrivialAt P Φ n =
      ∀ f : ∀ i, (Fin n → A i) → A i, IsPolymorphism P f →
        IsDictatorialType Φ f ∨ IsCertificateType P f := rfl

/-- Logical characterization of `PaperLib.Polymorphism.IsPhiTrivialAt`. -/
@[grind =]
lemma isPhiTrivialAt_iff {P : Set (∀ i, A i)} {Φ : Set (∀ i, A i → A i)} {n : ℕ} :
    IsPhiTrivialAt P Φ n ↔
      ∀ f : ∀ i, (Fin n → A i) → A i, IsPolymorphism P f →
        IsDictatorialType Φ f ∨ IsCertificateType P f := Iff.rfl

/-- A predicate `P` is `Φ`-trivial if it is `Φ`-trivial at every arity `n`. -/
@[expose] def IsPhiTrivial (P : Set (∀ i, A i)) (Φ : Set (∀ i, A i → A i)) : Prop :=
  ∀ n : ℕ, IsPhiTrivialAt P Φ n

/-- Definitional unfolding of `PaperLib.Polymorphism.IsPhiTrivial`. -/
lemma isPhiTrivial_def (P : Set (∀ i, A i)) (Φ : Set (∀ i, A i → A i)) :
    IsPhiTrivial P Φ = ∀ n : ℕ, IsPhiTrivialAt P Φ n := rfl

/-- Logical characterization of `PaperLib.Polymorphism.IsPhiTrivial`. -/
@[grind =]
lemma isPhiTrivial_iff {P : Set (∀ i, A i)} {Φ : Set (∀ i, A i → A i)} :
    IsPhiTrivial P Φ ↔ ∀ n : ℕ, IsPhiTrivialAt P Φ n := Iff.rfl

/-- Accessing `Φ`-triviality at a specific arity `n`. -/
theorem IsPhiTrivial.at {P : Set (∀ i, A i)} {Φ : Set (∀ i, A i → A i)}
    (h : IsPhiTrivial P Φ) (n : ℕ) : IsPhiTrivialAt P Φ n := h n

/-- Every predicate is `Φ`-trivial at arity `0`. -/
theorem isPhiTrivialAt_zero (P : Set (∀ i, A i)) (Φ : Set (∀ i, A i → A i)) :
    IsPhiTrivialAt P Φ 0 :=
  fun _ hf ↦ Or.inr (IsCertificateType.of_zero hf)

/-- If a nonempty predicate `P` is `Φ`-trivial at arity `2`, then `P` is `Φ`-trivial at arity
`1`. -/
theorem IsPhiTrivialAt.one_of_two {P : Set (∀ i, A i)} {Φ : Set (∀ i, A i → A i)}
    (hne : P.Nonempty) (h2 : IsPhiTrivialAt P Φ 2) : IsPhiTrivialAt P Φ 1 := by
  intro f hf
  rcases h2 (fun i (x : Fin 2 → A i) ↦ f i (fun _ ↦ x 0)) hf.extendLeft with hdict | hcert
  · obtain ⟨j, φ, hφ, heq⟩ := hdict
    fin_cases j
    · refine Or.inl ⟨0, φ, hφ, fun i x ↦ ?_⟩
      have hx : x = (fun _ ↦ x 0) := funext fun k ↦ by rw [Fin.eq_zero k]
      rw [hx]
      exact heq i (fun _ ↦ x 0)
    · obtain ⟨y₀, hy₀⟩ := hne
      have hc : ∀ i (σ : A i), f i (fun _ ↦ σ) = f i (fun _ ↦ y₀ i) := by
        intro i σ
        have h1 := heq i ![σ, y₀ i]
        have h2' := heq i ![y₀ i, y₀ i]
        dsimp only at h1 h2'
        have hv1 : (fun (_ : Fin 1) ↦ ![σ, y₀ i] 0) = fun _ ↦ σ := rfl
        have hv2 : (fun (_ : Fin 1) ↦ ![y₀ i, y₀ i] 0) = fun _ ↦ y₀ i := rfl
        simpa [hv1, hv2, Matrix.cons_val_one] using h1.trans h2'.symm
      let c : ∀ i, A i := fun i ↦ f i (fun _ ↦ y₀ i)
      have hcP : c ∈ P := hf (fun i _ ↦ y₀ i) (fun _ ↦ hy₀)
      refine Or.inr ⟨fun i ↦ some (c i), ?_, ?_⟩
      · intro y hy
        have hy_eq : y = c := funext fun i ↦ hy i (c i) rfl
        simpa [hy_eq] using hcP
      · intro i σ hσ x
        have hσ' : c i = σ := Option.some.inj hσ
        have hx : x = (fun _ ↦ x 0) := funext fun k ↦ by rw [Fin.eq_zero k]
        rw [hx, hc i (x 0), ← hσ']
  · exact Or.inr (IsCertificateType.of_extendLeft hcert)

/-- If a non-degenerate predicate over a nonempty index set of alphabets of size at least `2` is
`Φ`-trivial at arity `1`, then the identity tuple belongs to `Φ`. -/
theorem id_mem_of_isPhiTrivialAt_one [Nonempty ι] [∀ i, Nontrivial (A i)]
    {P : Set (∀ i, A i)} (hP : IsNonDegenerate P) {Φ : Set (∀ i, A i → A i)}
    (h1 : IsPhiTrivialAt P Φ 1) : (fun _ σ ↦ σ) ∈ Φ := by
  rcases h1 (fun i (x : Fin 1 → A i) ↦ x 0) (isPolymorphism_id P) with hdict | hcert
  · obtain ⟨_, φ, hφ, heq⟩ := hdict
    have hφ_eq : φ = fun _ σ ↦ σ := by
      ext i σ
      exact (heq i (fun _ ↦ σ)).symm
    simpa [hφ_eq] using hφ
  · obtain ⟨ρ, hρ, hconf⟩ := hcert
    have hnone : ρ = fun _ ↦ none := by
      ext i
      cases hri : ρ i with
      | none => rfl
      | some σ =>
        obtain ⟨τ, hτ⟩ := exists_ne σ
        have h1' : σ = σ := (hconf i σ hri (fun _ ↦ σ) : σ = σ)
        have h2' : τ = σ := (hconf i σ hri (fun _ ↦ τ) : τ = σ)
        exact absurd h2' hτ
    exact False.elim (not_isCertificate_none hP (hnone ▸ hρ))

end CertificatesAndTriviality

/-! ### Unanimity, Supportiveness, and Impossibility Domains -/

section UnanimityAndSupportiveness

variable {ι : Type*} {A : ι → Type*}

/-- A function `f : (Fin n → α) → α` is unanimous if `f (fun _ ↦ σ) = σ` for all `σ`. -/
@[expose] def IsUnanimous {α : Type*} {n : ℕ} (f : (Fin n → α) → α) : Prop :=
  ∀ σ : α, f (fun _ ↦ σ) = σ

/-- Definitional unfolding of `PaperLib.Polymorphism.IsUnanimous`. -/
lemma isUnanimous_def {α : Type*} {n : ℕ} (f : (Fin n → α) → α) :
    IsUnanimous f = ∀ σ : α, f (fun _ ↦ σ) = σ := rfl

/-- Logical characterization of `PaperLib.Polymorphism.IsUnanimous`. -/
@[grind =]
lemma isUnanimous_iff {α : Type*} {n : ℕ} {f : (Fin n → α) → α} :
    IsUnanimous f ↔ ∀ σ : α, f (fun _ ↦ σ) = σ := Iff.rfl

/-- A function `f : (Fin n → α) → α` is supportive if `f x` always lies in the range of `x`. -/
@[expose] def IsSupportive {α : Type*} {n : ℕ} (f : (Fin n → α) → α) : Prop :=
  ∀ x : Fin n → α, ∃ j : Fin n, f x = x j

/-- Definitional unfolding of `PaperLib.Polymorphism.IsSupportive`. -/
lemma isSupportive_def {α : Type*} {n : ℕ} (f : (Fin n → α) → α) :
    IsSupportive f = ∀ x : Fin n → α, ∃ j : Fin n, f x = x j := rfl

/-- Logical characterization of `PaperLib.Polymorphism.IsSupportive`. -/
@[grind =]
lemma isSupportive_iff {α : Type*} {n : ℕ} {f : (Fin n → α) → α} :
    IsSupportive f ↔ ∀ x : Fin n → α, ∃ j : Fin n, f x = x j := Iff.rfl

/-- Every supportive operation is unanimous. -/
theorem IsSupportive.isUnanimous {α : Type*} {n : ℕ} {f : (Fin n → α) → α}
    (hf : IsSupportive f) : IsUnanimous f := fun σ ↦ by
  obtain ⟨_, hj⟩ := hf (fun _ ↦ σ)
  exact hj

/-- A predicate `P` is an impossibility domain with respect to unanimity if every unanimous
polymorphism of `P` is a single-coordinate projection `(x ↦ x j)_{i ∈ ι}`. -/
@[expose] def IsUnanimousImpossibilityDomain (P : Set (∀ i, A i)) : Prop :=
  ∀ (n : ℕ) (f : ∀ i, (Fin n → A i) → A i),
    IsPolymorphism P f → (∀ i, IsUnanimous (f i)) →
      ∃ j : Fin n, ∀ i x, f i x = x j

/-- Definitional unfolding of `PaperLib.Polymorphism.IsUnanimousImpossibilityDomain`. -/
lemma isUnanimousImpossibilityDomain_def (P : Set (∀ i, A i)) :
    IsUnanimousImpossibilityDomain P =
      ∀ (n : ℕ) (f : ∀ i, (Fin n → A i) → A i),
        IsPolymorphism P f → (∀ i, IsUnanimous (f i)) →
          ∃ j : Fin n, ∀ i x, f i x = x j := rfl

/-- Logical characterization of `PaperLib.Polymorphism.IsUnanimousImpossibilityDomain`. -/
@[grind =]
lemma isUnanimousImpossibilityDomain_iff {P : Set (∀ i, A i)} :
    IsUnanimousImpossibilityDomain P ↔
      ∀ (n : ℕ) (f : ∀ i, (Fin n → A i) → A i),
        IsPolymorphism P f → (∀ i, IsUnanimous (f i)) →
          ∃ j : Fin n, ∀ i x, f i x = x j := Iff.rfl

/-- A predicate `P` is an impossibility domain with respect to supportiveness if every supportive
polymorphism of `P` is a single-coordinate projection `(x ↦ x j)_{i ∈ ι}`. -/
@[expose] def IsSupportiveImpossibilityDomain (P : Set (∀ i, A i)) : Prop :=
  ∀ (n : ℕ) (f : ∀ i, (Fin n → A i) → A i),
    IsPolymorphism P f → (∀ i, IsSupportive (f i)) →
      ∃ j : Fin n, ∀ i x, f i x = x j

/-- Definitional unfolding of `PaperLib.Polymorphism.IsSupportiveImpossibilityDomain`. -/
lemma isSupportiveImpossibilityDomain_def (P : Set (∀ i, A i)) :
    IsSupportiveImpossibilityDomain P =
      ∀ (n : ℕ) (f : ∀ i, (Fin n → A i) → A i),
        IsPolymorphism P f → (∀ i, IsSupportive (f i)) →
          ∃ j : Fin n, ∀ i x, f i x = x j := rfl

/-- Logical characterization of `PaperLib.Polymorphism.IsSupportiveImpossibilityDomain`. -/
@[grind =]
lemma isSupportiveImpossibilityDomain_iff {P : Set (∀ i, A i)} :
    IsSupportiveImpossibilityDomain P ↔
      ∀ (n : ℕ) (f : ∀ i, (Fin n → A i) → A i),
        IsPolymorphism P f → (∀ i, IsSupportive (f i)) →
          ∃ j : Fin n, ∀ i x, f i x = x j := Iff.rfl

/-- Every impossibility domain with respect to unanimity is also an impossibility domain with
respect to supportiveness. -/
theorem IsUnanimousImpossibilityDomain.isSupportiveImpossibilityDomain {P : Set (∀ i, A i)}
    (hP : IsUnanimousImpossibilityDomain P) : IsSupportiveImpossibilityDomain P :=
  fun n f hf hsupp ↦ hP n f hf (fun i ↦ (hsupp i).isUnanimous)

end UnanimityAndSupportiveness

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- The ternary not-all-equal predicate `P_3NAE` on `Fin 3 → Bool`. -/
@[expose] def notAllEqual : Set (Fin 3 → Bool) :=
  {y | ¬ (y 0 = y 1 ∧ y 1 = y 2)}

/-- Definitional unfolding of `PaperLib.Polymorphism.notAllEqual`. -/
lemma notAllEqual_def : notAllEqual = {y : Fin 3 → Bool | ¬ (y 0 = y 1 ∧ y 1 = y 2)} := rfl

/-- Membership characterization for `PaperLib.Polymorphism.notAllEqual`. -/
@[simp, grind =]
lemma mem_notAllEqual_iff {y : Fin 3 → Bool} :
    y ∈ notAllEqual ↔ ¬ (y 0 = y 1 ∧ y 1 = y 2) := Iff.rfl

/-- The ternary not-all-equal predicate `P_3NAE` is non-degenerate. -/
theorem isNonDegenerate_notAllEqual : IsNonDegenerate notAllEqual := by
  refine ⟨fun i σ ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> cases σ
    · exact ⟨![false, true, true], by simp, rfl⟩
    · exact ⟨![true, false, false], by simp, rfl⟩
    · exact ⟨![true, false, true], by simp, rfl⟩
    · exact ⟨![false, true, false], by simp, rfl⟩
    · exact ⟨![true, true, false], by simp, rfl⟩
    · exact ⟨![false, false, true], by simp, rfl⟩
  · fin_cases i
    · exact ⟨![true, false, false], by simp, false, ![false, false, false], by simp,
        rfl, fun j hj ↦ by fin_cases j <;> simp_all⟩
    · exact ⟨![false, true, false], by simp, false, ![false, false, false], by simp,
        rfl, fun j hj ↦ by fin_cases j <;> simp_all⟩
    · exact ⟨![false, false, true], by simp, false, ![false, false, false], by simp,
        rfl, fun j hj ↦ by fin_cases j <;> simp_all⟩

/-- The ternary even-parity predicate `P_even` on `Fin 3 → Bool`. -/
@[expose] def evenParityFinThree : Set (Fin 3 → Bool) :=
  {y | xor (xor (y 0) (y 1)) (y 2) = false}

/-- Definitional unfolding of `PaperLib.Polymorphism.evenParityFinThree`. -/
lemma evenParityFinThree_def :
    evenParityFinThree = {y : Fin 3 → Bool | xor (xor (y 0) (y 1)) (y 2) = false} := rfl

/-- Membership characterization for `PaperLib.Polymorphism.evenParityFinThree`. -/
@[simp, grind =]
lemma mem_evenParityFinThree_iff {y : Fin 3 → Bool} :
    y ∈ evenParityFinThree ↔ xor (xor (y 0) (y 1)) (y 2) = false := Iff.rfl

/-- The ternary even-parity predicate on `Fin 3 → Bool` is non-degenerate. -/
theorem isNonDegenerate_evenParityFinThree : IsNonDegenerate evenParityFinThree := by
  refine ⟨fun i σ ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> cases σ
    · exact ⟨![false, false, false], by simp, rfl⟩
    · exact ⟨![true, true, false], by simp, rfl⟩
    · exact ⟨![false, false, false], by simp, rfl⟩
    · exact ⟨![true, true, false], by simp, rfl⟩
    · exact ⟨![false, false, false], by simp, rfl⟩
    · exact ⟨![true, false, true], by simp, rfl⟩
  · fin_cases i
    · exact ⟨![false, false, false], by simp, true, ![true, false, false], by simp,
        rfl, fun j hj ↦ by fin_cases j <;> simp_all⟩
    · exact ⟨![false, false, false], by simp, true, ![false, true, false], by simp,
        rfl, fun j hj ↦ by fin_cases j <;> simp_all⟩
    · exact ⟨![false, false, false], by simp, true, ![false, false, true], by simp,
        rfl, fun j hj ↦ by fin_cases j <;> simp_all⟩

private lemma xor_bool_three_assoc (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : Bool)
    (h₀ : xor (xor a₀ b₀) c₀ = false)
    (h₁ : xor (xor a₁ b₁) c₁ = false)
    (h₂ : xor (xor a₂ b₂) c₂ = false) :
    xor (xor (xor (xor a₀ a₁) a₂) (xor (xor b₀ b₁) b₂)) (xor (xor c₀ c₁) c₂) = false := by
  cases a₀ <;> cases a₁ <;> cases a₂ <;>
  cases b₀ <;> cases b₁ <;> cases b₂ <;>
  cases c₀ <;> cases c₁ <;> cases c₂ <;> simp_all

private lemma xor_bool_two_assoc (a₀ a₁ b₀ b₁ c₀ c₁ : Bool)
    (h₀ : xor (xor a₀ b₀) c₀ = false)
    (h₁ : xor (xor a₁ b₁) c₁ = false) :
    xor (xor (xor a₀ a₁) (xor b₀ b₁)) (xor c₀ c₁) = false := by
  cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;> cases c₀ <;> cases c₁ <;> simp_all

/-- The ternary even-parity predicate is not an impossibility domain with respect to unanimity,
witnessed by coordinatewise ternary XOR. -/
theorem not_isUnanimousImpossibilityDomain_evenParityFinThree :
    ¬ IsUnanimousImpossibilityDomain evenParityFinThree := by
  intro himp
  let f : Fin 3 → (Fin 3 → Bool) → Bool := fun _ x ↦ xor (xor (x 0) (x 1)) (x 2)
  have hf : IsPolymorphism evenParityFinThree f := by
    intro x hx
    rw [mem_evenParityFinThree_iff]
    exact xor_bool_three_assoc _ _ _ _ _ _ _ _ _
      (mem_evenParityFinThree_iff.mp (hx 0))
      (mem_evenParityFinThree_iff.mp (hx 1))
      (mem_evenParityFinThree_iff.mp (hx 2))
  have hunan : ∀ i, IsUnanimous (f i) := fun _ σ ↦ by cases σ <;> decide
  obtain ⟨j, hj⟩ := himp 3 f hf hunan
  fin_cases j
  · have h := hj 0 ![true, false, true]
    dsimp [f] at h
    exact absurd h (by decide)
  · have h := hj 0 ![false, true, true]
    dsimp [f] at h
    exact absurd h (by decide)
  · have h := hj 0 ![true, false, true]
    dsimp [f] at h
    exact absurd h (by decide)

/-- The ternary even-parity predicate is not `Φ_id`-trivial at arity `2`, witnessed by binary
XOR. -/
theorem not_isPhiTrivialAt_two_evenParityFinThree :
    ¬ IsPhiTrivialAt evenParityFinThree {fun _ σ ↦ σ} 2 := by
  intro htriv
  let f : Fin 3 → (Fin 2 → Bool) → Bool := fun _ x ↦ xor (x 0) (x 1)
  have hf : IsPolymorphism evenParityFinThree f := by
    intro x hx
    rw [mem_evenParityFinThree_iff]
    exact xor_bool_two_assoc _ _ _ _ _ _
      (mem_evenParityFinThree_iff.mp (hx 0))
      (mem_evenParityFinThree_iff.mp (hx 1))
  rcases htriv f hf with hdict | hcert
  · obtain ⟨j, φ, hφ, heq⟩ := hdict
    have hφ' : φ = fun _ σ ↦ σ := hφ
    subst hφ'
    fin_cases j
    · have h := heq 0 ![false, true]
      dsimp [f] at h
      exact absurd h (by decide)
    · have h := heq 0 ![true, false]
      dsimp [f] at h
      exact absurd h (by decide)
  · obtain ⟨ρ, hρ, hconf⟩ := hcert
    have hnone : ρ = fun _ ↦ none := by
      ext i
      cases hri : ρ i with
      | none => rfl
      | some σ =>
        have h1 : false = σ := by simpa [f] using hconf i σ hri ![false, false]
        have h2 : true = σ := by simpa [f] using hconf i σ hri ![false, true]
        exact absurd (h1.trans h2.symm) (by decide)
    exact not_isCertificate_none isNonDegenerate_evenParityFinThree (hnone ▸ hρ)

end Witnesses

end PaperLib.Polymorphism
