module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Data.Set.Countable
public import TauCeti.Combinatorics.SimpleGraph.ExtensionProperty

import Mathlib.Basic.Countable.Defs
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-!
# Countable Closures, Lawvere–Cantor Diagonalization, and the Countable Rado Graph

This module develops three foundational pillars of countable combinatorics and set theory under
standard Lean axioms:

1. **Explicit Gödel prime-power coding and countable closures**:
   - `primeSeqEncode` maps any finite list `[a₀, ..., a_{m-1}]` of natural numbers to the
     prime-power product `∏_{i < m} p_i ^ (a_i + 1)` and is proved injective via unique prime
     factorization (`Nat.factorization`) and strict monotonicity of `Nat.nth Nat.Prime`.
   - `countableFiniteSeq_injectivePrimeCoding` constructs an explicit prime-power injection
     `List α → ℕ` for any countable type `α`, yielding `Countable (List α)`, `Countable (Finset α)`,
     closure under countable unions, and countability of well-founded finitary inductive closures
     `FinitaryClosure B ops = ⋃ n, finitaryStage B ops n`.
   - Schroeder–Cantor–Bernstein yields an explicit bijection `α ≃ ℕ` for every countable infinite
     type `α`.

2. **Lawvere's fixed-point theorem and Cantor diagonal uncountability**:
   - `lawvere_fixedPoint` proves the universe-polymorphic diagonal fixed-point principle:
     any surjection `φ : A → (A → B)` forces every endomap `g : B → B` to have a fixed point.
   - Specializing to `Bool.not` yields `cantor_not_surjective_bool`, the explicit diagonal witness
     `cantorDiagSeq`, `cantorDiagonal_uncountableBinaryStream : ¬ Countable (ℕ → Bool)`, and
     uncountability of infinite branches in the full binary Cantor tree `List Bool`.

3. **Countable Ackermann–Rado universal homogeneous graph**:
   - Extending the canonical upstream `SimpleGraph.HasExtensionProperty` and `TauCeti.radoGraph`,
     we formalize finite partial graph isomorphisms (`PartialGraphIso`), one-step left and right
     extensions, ultrahomogeneity (`countableRadoGraph_extend_partialIso`), back-and-forth
     uniqueness up to graph isomorphism (`countableRadoGraph_extensionUniqueIso` and
     `countableRadoGraph_iso_radoGraph`), and universality
     (`countableRadoGraph_universal_embedding`) for all countable simple graphs.

## Main definitions

* `PaperLib.Data.Countable.primeSeqEncode`: Gödel prime-power coding of finite `ℕ`-lists.
* `PaperLib.Data.Countable.FinitaryClosureMem`, `PaperLib.Data.Countable.FinitaryClosure`,
  `PaperLib.Data.Countable.finitaryStage`: finitary inductive closures and stagewise union.
* `PaperLib.Data.Countable.cantorDiagSeq`, `PaperLib.Data.Countable.IsCantorTreeBranch`,
  `PaperLib.Data.Countable.cantorTreeBranchEquivStream`: Cantor diagonal stream and binary-tree
  branch equivalence.
* `PaperLib.Data.Countable.PartialGraphIso`: finite partial graph isomorphisms with extension
  order and reversal.

## Main results

* `PaperLib.Data.Countable.primeSeqEncode_injective`,
  `PaperLib.Data.Countable.countableFiniteSeq_injectivePrimeCoding`,
  `PaperLib.Data.Countable.countable_finitaryClosure`,
  `PaperLib.Data.Countable.schroederBernstein_nonempty_equiv`: prime-power injectivity,
  countability of lists, finsets, and finitary closures, and countable-infinite bijection with `ℕ`.
* `PaperLib.Data.Countable.lawvere_fixedPoint`,
  `PaperLib.Data.Countable.cantorDiagonal_uncountableBinaryStream`,
  `PaperLib.Data.Countable.cantorTree_uncountableBranches`: Lawvere's fixed-point theorem and
  uncountability of binary streams and infinite Cantor tree branches.
* `PaperLib.Data.Countable.countableRadoGraph_extend_partialIso`,
  `PaperLib.Data.Countable.countableRadoGraph_extensionUniqueIso`,
  `PaperLib.Data.Countable.countableRadoGraph_iso_radoGraph`,
  `PaperLib.Data.Countable.countableRadoGraph_universal_embedding`: ultrahomogeneity,
  back-and-forth uniqueness, and universality of the countable Ackermann–Rado graph.

## References

* F. W. Lawvere, *Diagonal arguments and cartesian closed categories*, in *Category Theory,
  Homology Theory and their Applications II*, Springer, 1969, DOI `10.1007/bfb0080769`.
* R. Rado, *Universal graphs and universal functions*, Acta Arithmetica **9** (1964), no. 4,
  331–340, DOI `10.4064/aa-9-4-331-340`.
* R. Diestel, *Graph Theory*, 6th ed., Springer, 2025, DOI `10.1007/978-3-662-70107-2`.
* H. B. Enderton, *Elements of Set Theory*, Academic Press, 1977, ISBN `978-0-12-238440-0`.
-/

public section

namespace PaperLib.Data.Countable

universe u v

/-! ## Section 1: Explicit Gödel Prime-Power Coding and Closure of `Countable` -/

private theorem infinite_setOf_prime : (Set.ofPred Nat.Prime).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun n ↦ ?_
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (n + 1)
  exact ⟨p, hp_prime, by omega⟩

private theorem nthPrime_prime (k : ℕ) : (Nat.nth Nat.Prime k).Prime :=
  Nat.nth_mem_of_infinite infinite_setOf_prime k

private theorem nthPrime_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono infinite_setOf_prime

private theorem nthPrime_injective : Function.Injective (Nat.nth Nat.Prime) :=
  Nat.nth_injective infinite_setOf_prime

private noncomputable def primeSeqEncodeAux (k : ℕ) : List ℕ → ℕ
  | [] => 1
  | a :: as => Nat.nth Nat.Prime k ^ (a + 1) * primeSeqEncodeAux (k + 1) as

private theorem primeSeqEncodeAux_pos (k : ℕ) : ∀ l : List ℕ, 0 < primeSeqEncodeAux k l
  | [] => Nat.one_pos
  | _ :: as =>
    Nat.mul_pos (Nat.pow_pos (nthPrime_prime k).pos) (primeSeqEncodeAux_pos (k + 1) as)

private theorem primeSeqEncodeAux_ne_zero (k : ℕ) (l : List ℕ) :
    primeSeqEncodeAux k l ≠ 0 :=
  Nat.ne_of_gt (primeSeqEncodeAux_pos k l)

private theorem primeSeqEncodeAux_factorization :
    ∀ (l : List ℕ) (k j : ℕ),
      (primeSeqEncodeAux k l).factorization (Nat.nth Nat.Prime j) =
        if h : k ≤ j ∧ j - k < l.length then l[j - k]'(h.2) + 1 else 0
  | [], k, j => by
    simp [primeSeqEncodeAux]
  | a :: as, k, j => by
    have hp : (Nat.nth Nat.Prime k).Prime := nthPrime_prime k
    have hpow_ne : Nat.nth Nat.Prime k ^ (a + 1) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos hp.pos)
    have htail_ne : primeSeqEncodeAux (k + 1) as ≠ 0 := primeSeqEncodeAux_ne_zero (k + 1) as
    simp only [primeSeqEncodeAux]
    rw [Nat.factorization_mul hpow_ne htail_ne, Finsupp.add_apply, hp.factorization_pow,
      Finsupp.single_apply, primeSeqEncodeAux_factorization as (k + 1) j]
    by_cases hkj : k = j
    · subst hkj
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
      simp
    · have hne : Nat.nth Nat.Prime k ≠ Nat.nth Nat.Prime j :=
        fun h ↦ hkj (nthPrime_injective h)
      rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), Nat.zero_add]
      by_cases h1 : k + 1 ≤ j ∧ j - (k + 1) < as.length
      · have h2 : k ≤ j ∧ j - k < (a :: as).length := ⟨by omega, by simp; omega⟩
        have hsub : j - k = (j - (k + 1)) + 1 := by omega
        simp only [h1, h2]
        simp [hsub]
      · have h2 : ¬ (k ≤ j ∧ j - k < (a :: as).length) := by
          intro h
          apply h1
          have hlen : j - k < as.length + 1 := by simpa using h.2
          exact ⟨by omega, by omega⟩
        simp only [h1, h2, dite_false]

private theorem primeSeqEncodeAux_eq_listProd (k : ℕ) :
    ∀ l : List ℕ,
      primeSeqEncodeAux k l = (l.mapIdx fun i a ↦ Nat.nth Nat.Prime (k + i) ^ (a + 1)).prod
  | [] => rfl
  | a :: as => by
    simp only [primeSeqEncodeAux, List.mapIdx_cons, Nat.add_zero, List.prod_cons,
      primeSeqEncodeAux_eq_listProd (k + 1) as]
    congr 1
    congr 1
    rw [List.mapIdx_eq_mapIdx_iff]
    intro i _
    congr 2
    omega

/-- Explicit Gödel prime-power encoding of a finite list of natural numbers, mapping
`[a₀, a₁, ..., a_{m-1}]` to `∏_{i < m} p_i ^ (a_i + 1)` where `p_i` is the `i`-th prime. -/
noncomputable def primeSeqEncode (l : List ℕ) : ℕ :=
  primeSeqEncodeAux 0 l

/-- Explicit list-product formula for `primeSeqEncode`:
`primeSeqEncode l = (l.mapIdx fun i a ↦ Nat.nth Nat.Prime i ^ (a + 1)).prod`. -/
theorem primeSeqEncode_eq_listProd (l : List ℕ) :
    primeSeqEncode l = (l.mapIdx fun i a ↦ Nat.nth Nat.Prime i ^ (a + 1)).prod := by
  simpa [primeSeqEncode] using primeSeqEncodeAux_eq_listProd 0 l

/-- The empty list has Gödel prime-power code `1`. -/
@[simp]
theorem primeSeqEncode_nil : primeSeqEncode [] = 1 := by
  rfl

/-- Every Gödel prime-power code is strictly positive. -/
theorem primeSeqEncode_pos (l : List ℕ) : 0 < primeSeqEncode l :=
  primeSeqEncodeAux_pos 0 l

/-- The Gödel prime-power code of a singleton `[a]` is `2 ^ (a + 1)`. -/
@[simp]
theorem primeSeqEncode_singleton (a : ℕ) : primeSeqEncode [a] = 2 ^ (a + 1) := by
  change Nat.nth Nat.Prime 0 ^ (a + 1) * 1 = 2 ^ (a + 1)
  rw [Nat.nth_prime_zero_eq_two, Nat.mul_one]

/-- Every Gödel prime-power code is nonzero. -/
theorem primeSeqEncode_ne_zero (l : List ℕ) : primeSeqEncode l ≠ 0 :=
  Nat.ne_of_gt (primeSeqEncode_pos l)

/-- The Gödel prime-power encoding `primeSeqEncode` is injective on finite lists of natural
numbers. -/
theorem primeSeqEncode_injective : Function.Injective primeSeqEncode := by
  intro l₁ l₂ h
  have hfac : ∀ j : ℕ,
      (if hj : j < l₁.length then l₁[j]'hj + 1 else 0) =
        (if hj : j < l₂.length then l₂[j]'hj + 1 else 0) := by
    intro j
    have h1 := primeSeqEncodeAux_factorization l₁ 0 j
    have h2 := primeSeqEncodeAux_factorization l₂ 0 j
    have heq : (primeSeqEncode l₁).factorization (Nat.nth Nat.Prime j) =
        (primeSeqEncode l₂).factorization (Nat.nth Nat.Prime j) := by
      rw [h]
    simp only [primeSeqEncode, Nat.zero_le, true_and, Nat.sub_zero] at h1 h2 heq
    rw [← h1, ← h2, heq]
  have hlen : l₁.length = l₂.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h0 := hfac l₁.length
      simp only [Nat.lt_irrefl, ↓reduceDIte, hlt] at h0
      omega
    · have h0 := hfac l₂.length
      simp only [Nat.lt_irrefl, ↓reduceDIte, hgt] at h0
      omega
  refine List.ext_getElem hlen fun j hj₁ hj₂ ↦ ?_
  have h0 := hfac j
  simp only [hj₁, ↓reduceDIte, hj₂] at h0
  omega

/-- Concrete witness for the Gödel prime-power code:
`primeSeqEncode [1, 0, 2] = 2 ^ 2 * 3 ^ 1 * 5 ^ 3 = 1500`. -/
private theorem primeSeqEncode_witness : primeSeqEncode [1, 0, 2] = 1500 := by
  change Nat.nth Nat.Prime 0 ^ 2 * (Nat.nth Nat.Prime 1 ^ 1 * (Nat.nth Nat.Prime 2 ^ 3 * 1)) = 1500
  rw [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
  decide

/-- Composing `primeSeqEncode` with `List.map g` yields an injective map `List α → ℕ` whenever
`g : α → ℕ` is injective. -/
theorem primeSeqEncode_map_injective {α : Type u} {g : α → ℕ} (hg : Function.Injective g) :
    Function.Injective (fun l : List α ↦ primeSeqEncode (l.map g)) := by
  intro l₁ l₂ h
  exact List.map_injective_iff.mpr hg (primeSeqEncode_injective h)

/-- Every countable type `α` admits an explicit injective Gödel prime-power coding
`List α → ℕ` factored through `primeSeqEncode ∘ List.map g`. -/
theorem countableFiniteSeq_injectivePrimeCoding {α : Type u} [Countable α] :
    ∃ g : α → ℕ, Function.Injective g ∧
      Function.Injective (fun l : List α ↦ primeSeqEncode (l.map g)) := by
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat α
  exact ⟨g, hg, primeSeqEncode_map_injective hg⟩

/-- Finite lists over a countable type form a countable type, witnessed directly via Gödel
prime-power coding. -/
theorem countable_list_of_primeCoding {α : Type u} [Countable α] : Countable (List α) := by
  obtain ⟨g, _, hcode⟩ := countableFiniteSeq_injectivePrimeCoding (α := α)
  exact Function.Injective.countable hcode

/-- Finite subsets of a countable type admit an explicit injection into `ℕ` via `Finset.toList`
and Gödel prime-power coding. -/
theorem countableFinset_injectivePrimeCoding {α : Type u} [Countable α] :
    ∃ f : Finset α → ℕ, Function.Injective f := by
  obtain ⟨g, _, hcode⟩ := countableFiniteSeq_injectivePrimeCoding (α := α)
  refine ⟨fun s ↦ primeSeqEncode (s.toList.map g), ?_⟩
  intro s₁ s₂ h
  have hlist : s₁.toList = s₂.toList := hcode h
  ext x
  rw [← Finset.mem_toList, ← Finset.mem_toList, hlist]

/-- Finite subsets of a countable type form a countable type. -/
theorem countable_finset_of_primeCoding {α : Type u} [Countable α] : Countable (Finset α) := by
  obtain ⟨f, hf⟩ := countableFinset_injectivePrimeCoding (α := α)
  exact Function.Injective.countable hf

/-- Countable unions of countable sets are countable, witnessed directly via two-coordinate
Gödel prime-power coding `primeSeqEncode [gι i, g_i x]`. -/
theorem countable_iUnion_of_countable {α : Type u} {ι : Type v} [Countable ι]
    {s : ι → Set α} (hs : ∀ i, (s i).Countable) :
    (⋃ i : ι, s i).Countable := by
  obtain ⟨gι, hgι⟩ := Countable.exists_injective_nat ι
  have hcode : ∀ i : ι, ∃ g : s i → ℕ, Function.Injective g := fun i ↦ by
    have : Countable (s i) := (hs i).to_subtype
    exact Countable.exists_injective_nat (s i)
  let gs : ∀ i : ι, s i → ℕ := fun i ↦ Classical.choose (hcode i)
  have hgs : ∀ i : ι, Function.Injective (gs i) := fun i ↦ Classical.choose_spec (hcode i)
  let pick : (⋃ i : ι, s i) → ι := fun x ↦ Classical.choose (Set.mem_iUnion.mp x.2)
  have hpick : ∀ x : (⋃ i : ι, s i), x.1 ∈ s (pick x) :=
    fun x ↦ Classical.choose_spec (Set.mem_iUnion.mp x.2)
  let enc : (⋃ i : ι, s i) → ℕ :=
    fun x ↦ primeSeqEncode [gι (pick x), gs (pick x) ⟨x.1, hpick x⟩]
  have henc : Function.Injective enc := by
    intro x y hxy
    have hlist : [gι (pick x), gs (pick x) ⟨x.1, hpick x⟩] =
        [gι (pick y), gs (pick y) ⟨y.1, hpick y⟩] := primeSeqEncode_injective hxy
    simp only [List.cons.injEq, and_true] at hlist
    have hi : pick x = pick y := hgι hlist.1
    have hval : ∀ {i₁ i₂ : ι} (_ : i₁ = i₂) {a : s i₁} {b : s i₂},
        gs i₁ a = gs i₂ b → a.1 = b.1 := by
      rintro i _ rfl a b h
      exact congrArg Subtype.val (hgs i h)
    exact Subtype.ext (hval hi hlist.2)
  exact Set.countable_iff_exists_injective.mpr ⟨enc, henc⟩

/-- Inductive membership predicate for the finitary closure of a base set `B` under a family
`ops` of partial finitary operations. -/
inductive FinitaryClosureMem {α : Type u} {ι : Type v}
    (B : Set α) (ops : ι → List α → Option α) : α → Prop
  /-- Every element of the base set belongs to the finitary closure. -/
  | base {a : α} (ha : a ∈ B) : FinitaryClosureMem B ops a
  /-- Closure under any partial operation `ops i` applied to already generated arguments. -/
  | step (i : ι) (l : List α) {a : α}
      (hl : ∀ x ∈ l, FinitaryClosureMem B ops x) (hop : ops i l = some a) :
      FinitaryClosureMem B ops a

/-- The finitary inductive closure of a base set `B : Set α` under an indexed family
`ops : ι → List α → Option α` of partial finitary operations. -/
def FinitaryClosure {α : Type u} {ι : Type v}
    (B : Set α) (ops : ι → List α → Option α) : Set α :=
  {a | FinitaryClosureMem B ops a}

/-- Unfolding lemma for `FinitaryClosure`. -/
theorem finitaryClosure_def {α : Type u} {ι : Type v}
    (B : Set α) (ops : ι → List α → Option α) :
    FinitaryClosure B ops = {a | FinitaryClosureMem B ops a} := by
  rfl

/-- Membership in `FinitaryClosure B ops` coincides with `FinitaryClosureMem B ops`. -/
@[simp]
theorem mem_finitaryClosure_iff {α : Type u} {ι : Type v}
    {B : Set α} {ops : ι → List α → Option α} {a : α} :
    a ∈ FinitaryClosure B ops ↔ FinitaryClosureMem B ops a :=
  Iff.rfl

/-- The base set `B` is contained in its finitary closure `FinitaryClosure B ops`. -/
theorem subset_finitaryClosure {α : Type u} {ι : Type v}
    (B : Set α) (ops : ι → List α → Option α) :
    B ⊆ FinitaryClosure B ops :=
  fun _ ha ↦ FinitaryClosureMem.base ha

/-- `FinitaryClosure B ops` is closed under applying any operation `ops i` to lists of elements
in `FinitaryClosure B ops`. -/
theorem finitaryClosure_step {α : Type u} {ι : Type v}
    {B : Set α} {ops : ι → List α → Option α} {i : ι} {l : List α} {a : α}
    (hl : ∀ x ∈ l, x ∈ FinitaryClosure B ops) (hop : ops i l = some a) :
    a ∈ FinitaryClosure B ops :=
  FinitaryClosureMem.step i l hl hop

/-- Monotonicity of `FinitaryClosure` with respect to the base set. -/
theorem finitaryClosure_mono {α : Type u} {ι : Type v}
    {B₁ B₂ : Set α} (ops : ι → List α → Option α) (hB : B₁ ⊆ B₂) :
    FinitaryClosure B₁ ops ⊆ FinitaryClosure B₂ ops := by
  intro a ha
  induction ha with
  | base ha => exact FinitaryClosureMem.base (hB ha)
  | step i l _ hop ih => exact FinitaryClosureMem.step i l ih hop

/-- Minimality of `FinitaryClosure B ops`: any set containing `B` and closed under `ops` contains
`FinitaryClosure B ops`. -/
theorem finitaryClosure_subset_of_closed {α : Type u} {ι : Type v}
    {B S : Set α} {ops : ι → List α → Option α}
    (hB : B ⊆ S)
    (hclosed : ∀ (i : ι) (l : List α) (a : α),
      (∀ x ∈ l, x ∈ S) → ops i l = some a → a ∈ S) :
    FinitaryClosure B ops ⊆ S := by
  intro a ha
  induction ha with
  | base ha => exact hB ha
  | step i l _ hop ih => exact hclosed i l _ ih hop

/-- `FinitaryClosure` is idempotent under taking the closure of a closure. -/
@[simp]
theorem finitaryClosure_idem {α : Type u} {ι : Type v}
    (B : Set α) (ops : ι → List α → Option α) :
    FinitaryClosure (FinitaryClosure B ops) ops = FinitaryClosure B ops := by
  refine Set.Subset.antisymm ?_ (subset_finitaryClosure _ _)
  exact finitaryClosure_subset_of_closed Set.Subset.rfl
    (fun _ _ _ hl hop ↦ finitaryClosure_step hl hop)

/-- Cumulative `n`-th stage of the finitary closure of `B` under `ops`. -/
def finitaryStage {α : Type u} {ι : Type v}
    (B : Set α) (ops : ι → List α → Option α) : ℕ → Set α
  | 0 => B
  | n + 1 =>
    finitaryStage B ops n ∪
      {a | ∃ (i : ι) (l : List α), (∀ x ∈ l, x ∈ finitaryStage B ops n) ∧ ops i l = some a}

/-- Stage `0` of the finitary closure is the base set `B`. -/
@[simp]
theorem finitaryStage_zero {α : Type u} {ι : Type v}
    (B : Set α) (ops : ι → List α → Option α) :
    finitaryStage B ops 0 = B := by
  rfl

/-- Stage `n + 1` adjoins all single-step outputs of `ops` applied to lists from stage `n`. -/
@[simp]
theorem finitaryStage_succ {α : Type u} {ι : Type v}
    (B : Set α) (ops : ι → List α → Option α) (n : ℕ) :
    finitaryStage B ops (n + 1) =
      finitaryStage B ops n ∪
        {a | ∃ (i : ι) (l : List α), (∀ x ∈ l, x ∈ finitaryStage B ops n) ∧ ops i l = some a} := by
  rfl

/-- The cumulative stages `finitaryStage B ops` form a monotone ascending chain of sets. -/
theorem finitaryStage_mono {α : Type u} {ι : Type v}
    (B : Set α) (ops : ι → List α → Option α) :
    Monotone (finitaryStage B ops) := by
  refine monotone_nat_of_le_succ fun n x hx ↦ ?_
  exact Or.inl hx

private theorem exists_stage_of_list {α : Type u} {ι : Type v}
    {B : Set α} {ops : ι → List α → Option α} :
    ∀ l : List α, (∀ x ∈ l, ∃ n : ℕ, x ∈ finitaryStage B ops n) →
      ∃ N : ℕ, ∀ x ∈ l, x ∈ finitaryStage B ops N
  | [], _ => ⟨0, by simp⟩
  | x :: xs, h => by
    obtain ⟨n₁, hx⟩ := h x List.mem_cons_self
    obtain ⟨n₂, hxs⟩ := exists_stage_of_list xs (fun y hy ↦ h y (List.mem_cons_of_mem x hy))
    refine ⟨max n₁ n₂, fun y hy ↦ ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact finitaryStage_mono B ops (Nat.le_max_left n₁ n₂) hx
    · exact finitaryStage_mono B ops (Nat.le_max_right n₁ n₂) (hxs y hy')

/-- The finitary inductive closure equals the countable union of its cumulative stages. -/
theorem finitaryClosure_eq_iUnion_stages {α : Type u} {ι : Type v}
    (B : Set α) (ops : ι → List α → Option α) :
    FinitaryClosure B ops = ⋃ n : ℕ, finitaryStage B ops n := by
  ext a
  constructor
  · intro ha
    induction ha with
    | base hb => exact Set.mem_iUnion.mpr ⟨0, hb⟩
    | step i l _ hop ih =>
      have hl' : ∀ x ∈ l, ∃ n : ℕ, x ∈ finitaryStage B ops n :=
        fun x hx ↦ Set.mem_iUnion.mp (ih x hx)
      obtain ⟨N, hN⟩ := exists_stage_of_list l hl'
      exact Set.mem_iUnion.mpr ⟨N + 1, Or.inr ⟨i, l, hN, hop⟩⟩
  · intro ha
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
    clear ha
    induction n generalizing a with
    | zero => exact FinitaryClosureMem.base hn
    | succ n ih =>
      rcases hn with hprev | ⟨i, l, hl, hop⟩
      · exact ih a hprev
      · exact FinitaryClosureMem.step i l (fun x hx ↦ ih x (hl x hx)) hop

/-- Every cumulative stage is contained in the full finitary closure. -/
theorem finitaryStage_subset_finitaryClosure {α : Type u} {ι : Type v}
    (B : Set α) (ops : ι → List α → Option α) (n : ℕ) :
    finitaryStage B ops n ⊆ FinitaryClosure B ops := by
  rw [finitaryClosure_eq_iUnion_stages]
  exact Set.subset_iUnion (finitaryStage B ops) n

/-- Each finite stage of a finitary closure starting from a countable base under a countable
family of operations is countable. -/
theorem countable_finitaryStage {α : Type u} {ι : Type v} [Countable ι]
    {B : Set α} {ops : ι → List α → Option α} (hB : B.Countable) :
    ∀ n : ℕ, (finitaryStage B ops n).Countable
  | 0 => hB
  | n + 1 => by
    have hprev : (finitaryStage B ops n).Countable := countable_finitaryStage hB n
    have : Countable (finitaryStage B ops n) := hprev.to_subtype
    have : Countable (List (finitaryStage B ops n)) := countable_list_of_primeCoding
    refine hprev.union ?_
    have hsub :
        {a : α | ∃ (i : ι) (l : List α),
            (∀ x ∈ l, x ∈ finitaryStage B ops n) ∧ ops i l = some a} ⊆
          ⋃ p : ι × List (finitaryStage B ops n),
            {a : α | ops p.1 (p.2.map Subtype.val) = some a} := by
      intro a ⟨i, l, hl, hop⟩
      refine Set.mem_iUnion.mpr ⟨(i, l.attach.map (fun x ↦ ⟨x.1, hl x.1 x.2⟩)), ?_⟩
      change ops i ((l.attach.map (fun x ↦ ⟨x.1, hl x.1 x.2⟩)).map Subtype.val) = some a
      have hmap :
          (l.attach.map (fun x : {x // x ∈ l} ↦
            (⟨x.1, hl x.1 x.2⟩ : finitaryStage B ops n))).map Subtype.val = l := by
        rw [List.map_map]
        simp [Function.comp_def]
      rwa [hmap]
    refine Set.Countable.mono hsub (Set.countable_iUnion fun p ↦ ?_)
    refine Set.Subsingleton.countable ?_
    intro a₁ ha₁ a₂ ha₂
    exact Option.some.inj (ha₁.symm.trans ha₂)

/-- The finitary inductive closure of a countable base set under a countable family of partial
finitary operations is countable. -/
theorem countable_finitaryClosure {α : Type u} {ι : Type v} [Countable ι]
    {B : Set α} {ops : ι → List α → Option α} (hB : B.Countable) :
    (FinitaryClosure B ops).Countable := by
  rw [finitaryClosure_eq_iUnion_stages]
  exact countable_iUnion_of_countable (countable_finitaryStage hB)

/-- Unary `+ 2` step operation on `ℕ` used as a non-vacuity witness for `FinitaryClosure`. -/
def evenStepOp : Unit → List ℕ → Option ℕ
  | (), [n] => some (n + 2)
  | (), _ => none

/-- Definitional unfolding of `evenStepOp`. -/
theorem evenStepOp_def (u : Unit) (l : List ℕ) :
    evenStepOp u l = match l with
      | [n] => some (n + 2)
      | _ => none := by
  cases u
  cases l with
  | nil => rfl
  | cons n ms =>
    cases ms <;> rfl

/-- Applying `evenStepOp` to a singleton `[n]` returns `some (n + 2)`. -/
@[simp]
theorem evenStepOp_singleton (n : ℕ) : evenStepOp () [n] = some (n + 2) := by
  rfl

/-- Concrete witness: the finitary closure of `{0}` under `evenStepOp` is precisely the set of
even natural numbers. -/
private theorem finitaryClosure_even_witness :
    FinitaryClosure ({0} : Set ℕ) evenStepOp = {n : ℕ | Even n} := by
  ext n
  constructor
  · intro hn
    induction hn with
    | base ha =>
      have h0 : _ = 0 := ha
      rw [h0]
      exact ⟨0, rfl⟩
    | step i l _ hop ih =>
      cases i
      cases l with
      | nil => simp [evenStepOp] at hop
      | cons m ms =>
        cases ms with
        | nil =>
          simp only [evenStepOp, Option.some.injEq] at hop
          obtain ⟨k, hk⟩ := ih m List.mem_cons_self
          exact ⟨k + 1, by omega⟩
        | cons _ _ => simp [evenStepOp] at hop
  · intro ⟨k, hk⟩
    subst hk
    induction k with
    | zero => exact FinitaryClosureMem.base rfl
    | succ k ih =>
      have hstep := FinitaryClosureMem.step (B := ({0} : Set ℕ)) (ops := evenStepOp) () [k + k]
        (fun x hx ↦ by
          have : x = k + k := List.mem_singleton.mp hx
          rwa [this])
        rfl
      have heq : k + k + 2 = k + 1 + (k + 1) := by omega
      rwa [heq] at hstep

/-- Schroeder–Cantor–Bernstein bijection: mutual injections between `α` and `β` yield a
bijection `α ≃ β`. -/
theorem schroederBernstein_nonempty_equiv {α : Type u} {β : Type v}
    {f : α → β} {g : β → α} (hf : Function.Injective f) (hg : Function.Injective g) :
    Nonempty (α ≃ β) := by
  obtain ⟨h, hh⟩ := Function.Embedding.schroeder_bernstein hf hg
  exact ⟨Equiv.ofBijective h hh⟩

/-- Every countable infinite type is in bijection with `ℕ`. -/
theorem countableInfinite_nonempty_equiv_nat {α : Type u} [Countable α] [Infinite α] :
    Nonempty (α ≃ ℕ) := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat α
  exact schroederBernstein_nonempty_equiv hf (Infinite.natEmbedding α).injective

/-- Every countable infinite type admits an exhaustive bijection `ℕ → α`. -/
theorem countableInfinite_exists_bijection_nat {α : Type u} [Countable α] [Infinite α] :
    ∃ e : ℕ → α, Function.Bijective e := by
  obtain ⟨e⟩ := countableInfinite_nonempty_equiv_nat (α := α)
  exact ⟨e.symm, e.symm.bijective⟩

/-! ## Section 2: Lawvere's Fixed-Point Theorem and Cantor Diagonal Uncountability -/

/-- Lawvere's fixed-point theorem: if `φ : A → (A → B)` is surjective, then every endomap
`g : B → B` possesses a fixed point. -/
theorem lawvere_fixedPoint {A : Type u} {B : Type v} {φ : A → (A → B)}
    (hφ : Function.Surjective φ) (g : B → B) :
    ∃ b : B, g b = b := by
  obtain ⟨a, ha⟩ := hφ (fun x ↦ g (φ x x))
  refine ⟨φ a a, ?_⟩
  have h := congrFun ha a
  exact h.symm

/-- Contrapositive of Lawvere's fixed-point theorem: if `B` admits a fixed-point-free endomap,
then no map `A → (A → B)` can be surjective. -/
theorem not_surjective_of_exists_no_fixedPoint {A : Type u} {B : Type v}
    (hg : ∃ g : B → B, ∀ b : B, g b ≠ b) (φ : A → (A → B)) :
    ¬ Function.Surjective φ := by
  intro hφ
  obtain ⟨g, hfix⟩ := hg
  obtain ⟨b, hb⟩ := lawvere_fixedPoint hφ g
  exact hfix b hb

/-- Cantor's theorem for Boolean-valued functions: no map `α → (α → Bool)` is surjective. -/
theorem cantor_not_surjective_bool {α : Type u} (φ : α → (α → Bool)) :
    ¬ Function.Surjective φ :=
  not_surjective_of_exists_no_fixedPoint
    ⟨Bool.not, fun b ↦ by cases b <;> decide⟩ φ

/-- Explicit Cantor diagonal binary sequence against a countable family `f : ℕ → ℕ → Bool`. -/
def cantorDiagSeq (f : ℕ → ℕ → Bool) : ℕ → Bool :=
  fun n ↦ !(f n n)

/-- Unfolding lemma for `cantorDiagSeq`. -/
theorem cantorDiagSeq_def (f : ℕ → ℕ → Bool) :
    cantorDiagSeq f = fun n ↦ !(f n n) := by
  rfl

/-- Evaluation of the Cantor diagonal sequence at index `n`. -/
@[simp]
theorem cantorDiagSeq_apply (f : ℕ → ℕ → Bool) (n : ℕ) :
    cantorDiagSeq f n = !(f n n) := by
  rfl

/-- The explicit Cantor diagonal sequence `cantorDiagSeq f` lies outside the range of `f`. -/
theorem cantorDiagSeq_not_mem_range (f : ℕ → ℕ → Bool) :
    cantorDiagSeq f ∉ Set.range f := by
  rintro ⟨n, hn⟩
  have h := congrFun hn n
  simp only [cantorDiagSeq_apply] at h
  cases hval : f n n <;> simp [hval] at h

/-- The space of infinite binary streams `ℕ → Bool` is uncountable. -/
theorem cantorDiagonal_uncountableBinaryStream : ¬ Countable (ℕ → Bool) := by
  intro h
  have : Nonempty (ℕ → Bool) := ⟨fun _ ↦ false⟩
  obtain ⟨φ, hφ⟩ := exists_surjective_nat (ℕ → Bool)
  exact cantor_not_surjective_bool φ hφ

/-- An infinite branch in the full binary Cantor tree `List Bool` is a coherent sequence of finite
binary words of lengths `0, 1, 2, ...` ordered by prefix. -/
def IsCantorTreeBranch (b : ℕ → List Bool) : Prop :=
  (∀ n : ℕ, (b n).length = n) ∧ ∀ n : ℕ, b n <+: b (n + 1)

/-- Characterization of `IsCantorTreeBranch`. -/
theorem isCantorTreeBranch_iff (b : ℕ → List Bool) :
    IsCantorTreeBranch b ↔ (∀ n : ℕ, (b n).length = n) ∧ ∀ n : ℕ, b n <+: b (n + 1) :=
  Iff.rfl

/-- Level `n` of a Cantor tree branch has length `n`. -/
theorem IsCantorTreeBranch.length_eq {b : ℕ → List Bool} (hb : IsCantorTreeBranch b) (n : ℕ) :
    (b n).length = n :=
  hb.1 n

/-- Level `0` of any Cantor tree branch is the empty word `[]`. -/
theorem IsCantorTreeBranch.zero_eq_nil {b : ℕ → List Bool} (hb : IsCantorTreeBranch b) :
    b 0 = [] :=
  List.length_eq_zero_iff.mp (hb.1 0)

/-- Each level of a Cantor tree branch is a prefix of the next level. -/
theorem IsCantorTreeBranch.prefix_succ {b : ℕ → List Bool} (hb : IsCantorTreeBranch b) (n : ℕ) :
    b n <+: b (n + 1) :=
  hb.2 n

/-- Prefix monotonicity along any infinite branch of the binary Cantor tree. -/
theorem IsCantorTreeBranch.prefix_of_le {b : ℕ → List Bool}
    (hb : IsCantorTreeBranch b) {m n : ℕ} (hmn : m ≤ n) :
    b m <+: b n := by
  induction hmn with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (hb.2 _)

/-- Concrete witness: the constant-`false` binary words form an infinite branch of the full
binary Cantor tree. -/
theorem isCantorTreeBranch_const_false :
    IsCantorTreeBranch (fun n ↦ List.replicate n false) := by
  refine ⟨fun n ↦ List.length_replicate, fun n ↦ ?_⟩
  refine ⟨[false], ?_⟩
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- The canonical infinite Cantor tree branch associated to a binary stream `s : ℕ → Bool`. -/
def cantorTreeBranchOfStream (s : ℕ → Bool) : ℕ → List Bool :=
  fun n ↦ List.ofFn (fun i : Fin n ↦ s i.1)

/-- Unfolding lemma for `cantorTreeBranchOfStream`. -/
theorem cantorTreeBranchOfStream_def (s : ℕ → Bool) :
    cantorTreeBranchOfStream s = fun n ↦ List.ofFn (fun i : Fin n ↦ s i.1) := by
  rfl

/-- The `0`-th prefix of `cantorTreeBranchOfStream s` is `[]`. -/
@[simp]
theorem cantorTreeBranchOfStream_zero (s : ℕ → Bool) :
    cantorTreeBranchOfStream s 0 = [] := by
  simp [cantorTreeBranchOfStream]

/-- The `n`-th prefix of `cantorTreeBranchOfStream s` has length `n`. -/
@[simp]
theorem cantorTreeBranchOfStream_length (s : ℕ → Bool) (n : ℕ) :
    (cantorTreeBranchOfStream s n).length = n := by
  simp only [cantorTreeBranchOfStream, List.length_ofFn]

/-- Indexing into the `n`-th prefix of `cantorTreeBranchOfStream s` recovers `s i`. -/
theorem cantorTreeBranchOfStream_getElem (s : ℕ → Bool) (n i : ℕ)
    (hi : i < (cantorTreeBranchOfStream s n).length) :
    (cantorTreeBranchOfStream s n)[i]'hi = s i := by
  simp only [cantorTreeBranchOfStream, List.getElem_ofFn]

/-- The finite prefixes of any binary stream form an infinite branch of the full binary Cantor
tree. -/
theorem isCantorTreeBranch_ofStream (s : ℕ → Bool) :
    IsCantorTreeBranch (cantorTreeBranchOfStream s) := by
  refine ⟨cantorTreeBranchOfStream_length s, fun n ↦ ?_⟩
  refine ⟨[s n], ?_⟩
  refine List.ext_getElem (by simp only [List.length_append, cantorTreeBranchOfStream_length,
    List.length_singleton]) fun i hi₁ hi₂ ↦ ?_
  by_cases hlt : i < n
  · have hlen : i < (cantorTreeBranchOfStream s n).length := by
      simpa only [cantorTreeBranchOfStream_length] using hlt
    rw [List.getElem_append_left hlen]
    simp only [cantorTreeBranchOfStream, List.getElem_ofFn]
  · have hi_eq : i = n := by
      simp only [cantorTreeBranchOfStream_length] at hi₂
      omega
    subst hi_eq
    have hlen : (cantorTreeBranchOfStream s i).length = i := cantorTreeBranchOfStream_length s i
    rw [List.getElem_append_right (by omega)]
    simp only [List.getElem_singleton, cantorTreeBranchOfStream, List.getElem_ofFn]

/-- Canonical bijection between infinite branches of the full binary Cantor tree `List Bool` and
infinite binary streams `ℕ → Bool`. -/
def cantorTreeBranchEquivStream :
    {b : ℕ → List Bool // IsCantorTreeBranch b} ≃ (ℕ → Bool) where
  toFun b n := (b.1 (n + 1))[n]'(by rw [b.2.1]; omega)
  invFun s := ⟨cantorTreeBranchOfStream s, isCantorTreeBranch_ofStream s⟩
  left_inv b := by
    apply Subtype.ext
    funext n
    refine List.ext_getElem
      (by simp only [cantorTreeBranchOfStream_length, b.2.1]) fun i hi₁ hi₂ ↦ ?_
    have hlt : i < n := by
      have hlen : (b.1 n).length = n := b.2.1 n
      omega
    have hpref : b.1 (i + 1) <+: b.1 n := b.2.prefix_of_le hlt
    simp only [cantorTreeBranchOfStream, List.getElem_ofFn]
    have hget := List.IsPrefix.getElem hpref (i := i) (by rw [b.2.1]; omega)
    exact hget
  right_inv s := by
    funext n
    simp only [cantorTreeBranchOfStream, List.getElem_ofFn]

/-- Evaluating `cantorTreeBranchEquivStream` extracts the `n`-th bit from level `n + 1`. -/
theorem cantorTreeBranchEquivStream_apply
    (b : {b : ℕ → List Bool // IsCantorTreeBranch b}) (n : ℕ) :
    cantorTreeBranchEquivStream b n = (b.1 (n + 1))[n]'(by rw [b.2.1]; omega) := by
  rfl

/-- The inverse of `cantorTreeBranchEquivStream` maps a stream `s` to
`cantorTreeBranchOfStream s`. -/
@[simp]
theorem cantorTreeBranchEquivStream_symm_apply (s : ℕ → Bool) :
    (cantorTreeBranchEquivStream.symm s).1 = cantorTreeBranchOfStream s := by
  rfl

/-- The set of infinite branches of the full binary Cantor tree `List Bool` is uncountable. -/
theorem cantorTree_uncountableBranches :
    ¬ Countable {b : ℕ → List Bool // IsCantorTreeBranch b} := by
  intro h
  exact cantorDiagonal_uncountableBinaryStream
    (Function.Injective.countable cantorTreeBranchEquivStream.symm.injective)

/-! ## Section 3: Countable Ackermann–Rado Universal Homogeneous Graph -/

/-- A finite partial isomorphism between simple graphs `G` and `H`, represented by a list of
matched vertex pairs with duplicate-free domain and codomain preserving and reflecting
adjacency. -/
@[ext]
structure PartialGraphIso {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W) where
  /-- The finite list of matched vertex pairs `(v, w)`. -/
  pairs : List (V × W)
  /-- Matched domain vertices are pairwise distinct. -/
  nodup_dom : (pairs.map Prod.fst).Nodup
  /-- Matched codomain vertices are pairwise distinct. -/
  nodup_cod : (pairs.map Prod.snd).Nodup
  /-- Adjacency is preserved and reflected on all matched pairs. -/
  adj_iff : ∀ p ∈ pairs, ∀ q ∈ pairs, G.Adj p.1 q.1 ↔ H.Adj p.2 q.2

/-- The empty partial isomorphism between two simple graphs. -/
def PartialGraphIso.empty {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W) : PartialGraphIso G H where
  pairs := []
  nodup_dom := List.nodup_nil
  nodup_cod := List.nodup_nil
  adj_iff _ hp := by simp at hp

/-- The matched domain vertices of a partial graph isomorphism. -/
def PartialGraphIso.dom {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (P : PartialGraphIso G H) : List V :=
  P.pairs.map Prod.fst

/-- The matched codomain vertices of a partial graph isomorphism. -/
def PartialGraphIso.cod {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (P : PartialGraphIso G H) : List W :=
  P.pairs.map Prod.snd

/-- Membership of a matched vertex pair in a partial graph isomorphism. -/
def PartialGraphIso.Mem {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (p : V × W) (P : PartialGraphIso G H) : Prop :=
  p ∈ P.pairs

/-- Extension order on partial graph isomorphisms: `P.Sub Q` means every pair matched by `P` is
also matched by `Q`. -/
def PartialGraphIso.Sub {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (P Q : PartialGraphIso G H) : Prop :=
  ∀ p, P.Mem p → Q.Mem p

/-- Pairs of the empty partial graph isomorphism. -/
@[simp]
theorem PartialGraphIso.empty_pairs {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (PartialGraphIso.empty G H).pairs = [] := by
  rfl

/-- Unfolding lemma for the domain of a partial graph isomorphism. -/
theorem PartialGraphIso.dom_def {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (P : PartialGraphIso G H) :
    P.dom = P.pairs.map Prod.fst := by
  rfl

/-- Unfolding lemma for the codomain of a partial graph isomorphism. -/
theorem PartialGraphIso.cod_def {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (P : PartialGraphIso G H) :
    P.cod = P.pairs.map Prod.snd := by
  rfl

/-- The domain of the empty partial graph isomorphism is empty. -/
@[simp]
theorem PartialGraphIso.empty_dom {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (PartialGraphIso.empty G H).dom = [] := by
  rfl

/-- The codomain of the empty partial graph isomorphism is empty. -/
@[simp]
theorem PartialGraphIso.empty_cod {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (PartialGraphIso.empty G H).cod = [] := by
  rfl

/-- Membership in the domain `P.dom` holds iff `v` appears in some matched pair of `P`. -/
theorem PartialGraphIso.mem_dom_iff {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} {P : PartialGraphIso G H} {v : V} :
    v ∈ P.dom ↔ ∃ w : W, (v, w) ∈ P.pairs := by
  simp [PartialGraphIso.dom_def]

/-- Membership in the codomain `P.cod` holds iff `w` appears in some matched pair of `P`. -/
theorem PartialGraphIso.mem_cod_iff {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} {P : PartialGraphIso G H} {w : W} :
    w ∈ P.cod ↔ ∃ v : V, (v, w) ∈ P.pairs := by
  simp [PartialGraphIso.cod_def]

/-- Membership in a partial graph isomorphism unfolds to membership in `P.pairs`. -/
@[simp]
theorem PartialGraphIso.mem_iff {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} {p : V × W} {P : PartialGraphIso G H} :
    P.Mem p ↔ p ∈ P.pairs := by
  rfl

/-- Unfolding characterization of the extension order `P.Sub Q`. -/
theorem PartialGraphIso.sub_def {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} {P Q : PartialGraphIso G H} :
    P.Sub Q ↔ ∀ p, P.Mem p → Q.Mem p :=
  Iff.rfl

/-- Extension order `P.Sub Q` expressed directly in terms of pair lists. -/
theorem PartialGraphIso.sub_iff_pairs {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} {P Q : PartialGraphIso G H} :
    P.Sub Q ↔ ∀ p ∈ P.pairs, p ∈ Q.pairs :=
  Iff.rfl

/-- The empty partial graph isomorphism extends to every partial graph isomorphism. -/
@[simp]
theorem PartialGraphIso.empty_sub {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W) (P : PartialGraphIso G H) :
    (PartialGraphIso.empty G H).Sub P := by
  intro p hp
  simp at hp

/-- Reflexivity of the partial isomorphism extension order. -/
theorem PartialGraphIso.Sub.refl {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (P : PartialGraphIso G H) :
    P.Sub P :=
  fun _ hp ↦ hp

/-- Transitivity of the partial isomorphism extension order. -/
theorem PartialGraphIso.Sub.trans {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} {P Q R : PartialGraphIso G H}
    (hPQ : P.Sub Q) (hQR : Q.Sub R) : P.Sub R :=
  fun p hp ↦ hQR p (hPQ p hp)

/-- Domain monotonicity for the partial isomorphism extension order. -/
theorem PartialGraphIso.Sub.dom_subset {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} {P Q : PartialGraphIso G H}
    (hPQ : P.Sub Q) : P.dom ⊆ Q.dom := by
  intro v hv
  obtain ⟨w, hw⟩ := PartialGraphIso.mem_dom_iff.mp hv
  exact PartialGraphIso.mem_dom_iff.mpr ⟨w, hPQ (v, w) hw⟩

/-- Codomain monotonicity for the partial isomorphism extension order. -/
theorem PartialGraphIso.Sub.cod_subset {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} {P Q : PartialGraphIso G H}
    (hPQ : P.Sub Q) : P.cod ⊆ Q.cod := by
  intro w hw
  obtain ⟨v, hv⟩ := PartialGraphIso.mem_cod_iff.mp hw
  exact PartialGraphIso.mem_cod_iff.mpr ⟨v, hPQ (v, w) hv⟩

/-- Reversing all vertex pairs turns a partial isomorphism `G ⇝ H` into one `H ⇝ G`. -/
def PartialGraphIso.symm {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (P : PartialGraphIso G H) :
    PartialGraphIso H G where
  pairs := P.pairs.map Prod.swap
  nodup_dom := by
    simpa [List.map_map, Function.comp_def] using P.nodup_cod
  nodup_cod := by
    simpa [List.map_map, Function.comp_def] using P.nodup_dom
  adj_iff p hp q hq := by
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    exact (P.adj_iff p' hp' q' hq').symm

/-- Pairs of the reversed partial graph isomorphism `P.symm`. -/
@[simp]
theorem PartialGraphIso.symm_pairs {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (P : PartialGraphIso G H) :
    P.symm.pairs = P.pairs.map Prod.swap := by
  rfl

/-- Reversing the empty partial graph isomorphism yields the opposite empty isomorphism. -/
@[simp]
theorem PartialGraphIso.symm_empty {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (PartialGraphIso.empty G H).symm = PartialGraphIso.empty H G := by
  ext
  simp

/-- Reversing a partial graph isomorphism twice recovers the original partial isomorphism. -/
@[simp]
theorem PartialGraphIso.symm_symm {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (P : PartialGraphIso G H) :
    P.symm.symm = P := by
  ext
  simp [PartialGraphIso.symm, List.map_map, Function.comp_def]

/-- The domain of `P.symm` is the codomain of `P`. -/
@[simp]
theorem PartialGraphIso.dom_symm {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (P : PartialGraphIso G H) :
    P.symm.dom = P.cod := by
  simp [PartialGraphIso.dom_def, PartialGraphIso.cod_def, PartialGraphIso.symm,
    List.map_map, Function.comp_def]

/-- The codomain of `P.symm` is the domain of `P`. -/
@[simp]
theorem PartialGraphIso.cod_symm {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (P : PartialGraphIso G H) :
    P.symm.cod = P.dom := by
  simp [PartialGraphIso.dom_def, PartialGraphIso.cod_def, PartialGraphIso.symm,
    List.map_map, Function.comp_def]

/-- Membership in `P.symm` is equivalent to membership of the swapped pair in `P`. -/
theorem PartialGraphIso.mem_symm_iff {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} {P : PartialGraphIso G H} {p : W × V} :
    P.symm.Mem p ↔ P.Mem p.swap := by
  simp only [PartialGraphIso.mem_iff, PartialGraphIso.symm_pairs, List.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa using hq
  · intro hp
    exact ⟨p.swap, hp, Prod.swap_swap p⟩

/-- Reversing partial graph isomorphisms preserves the extension order. -/
theorem PartialGraphIso.Sub.symm {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} {P Q : PartialGraphIso G H}
    (hPQ : P.Sub Q) : P.symm.Sub Q.symm := by
  intro p hp
  exact PartialGraphIso.mem_symm_iff.mpr (hPQ p.swap (PartialGraphIso.mem_symm_iff.mp hp))

private theorem eq_right_of_nodup_fst {V : Type u} {W : Type v} :
    ∀ {l : List (V × W)}, (l.map Prod.fst).Nodup →
      ∀ {v : V} {w₁ w₂ : W}, (v, w₁) ∈ l → (v, w₂) ∈ l → w₁ = w₂
  | [], _, _, _, _, h₁, _ => by simp at h₁
  | (v₀, w₀) :: rest, hnd, v, w₁, w₂, h₁, h₂ => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h₁ with h1eq | h1mem <;>
      rcases List.mem_cons.mp h₂ with h2eq | h2mem
    · cases h1eq; cases h2eq; rfl
    · cases h1eq
      exact (hnd.1 (List.mem_map.mpr ⟨(v₀, w₂), h2mem, rfl⟩)).elim
    · cases h2eq
      exact (hnd.1 (List.mem_map.mpr ⟨(v₀, w₁), h1mem, rfl⟩)).elim
    · exact eq_right_of_nodup_fst hnd.2 h1mem h2mem

/-- Functionality of a partial graph isomorphism: each domain vertex has at most one image. -/
theorem PartialGraphIso.eq_right_of_mem {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} {P : PartialGraphIso G H}
    {v : V} {w₁ w₂ : W} (h₁ : (v, w₁) ∈ P.pairs) (h₂ : (v, w₂) ∈ P.pairs) :
    w₁ = w₂ :=
  eq_right_of_nodup_fst P.nodup_dom h₁ h₂

/-- Injectivity of a partial graph isomorphism: each codomain vertex has at most one preimage. -/
theorem PartialGraphIso.eq_left_of_mem {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} {P : PartialGraphIso G H}
    {v₁ v₂ : V} {w : W} (h₁ : (v₁, w) ∈ P.pairs) (h₂ : (v₂, w) ∈ P.pairs) :
    v₁ = v₂ :=
  P.symm.eq_right_of_mem
    (List.mem_map.mpr ⟨(v₁, w), h₁, rfl⟩)
    (List.mem_map.mpr ⟨(v₂, w), h₂, rfl⟩)

/-- One-step forth extension: if `H` satisfies the extension property, any finite partial
isomorphism `P : PartialGraphIso G H` extends to include a given vertex `v : V` in its domain. -/
theorem PartialGraphIso.extendLeft {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : H.HasExtensionProperty) (P : PartialGraphIso G H) (v : V) :
    ∃ Q : PartialGraphIso G H, P.Sub Q ∧ v ∈ Q.dom := by
  by_cases hv : v ∈ P.dom
  · exact ⟨P, PartialGraphIso.Sub.refl P, hv⟩
  · let a : Fin P.pairs.length → W := fun i ↦ (P.pairs[i.1]'i.2).2
    let p : Fin P.pairs.length → Prop := fun i ↦ G.Adj v (P.pairs[i.1]'i.2).1
    have hp : ∀ i j : Fin P.pairs.length, a i = a j → (p i ↔ p j) := by
      intro i j hij
      have hidx : i = j := by
        apply Fin.ext
        have hcod : (P.pairs.map Prod.snd)[i.1]'(by simp) =
            (P.pairs.map Prod.snd)[j.1]'(by simp) := by
          simpa [a] using hij
        exact (List.Nodup.getElem_inj_iff P.nodup_cod).mp hcod
      rw [hidx]
    obtain ⟨w, hw_ne, hw_adj⟩ := hH.exists_adj_iff a p hp
    have hw_not_cod : w ∉ P.cod := by
      intro hmem
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
      exact hw_ne ⟨i, hi⟩ rfl
    have hw_adj_mem : ∀ q ∈ P.pairs, H.Adj w q.2 ↔ G.Adj v q.1 := by
      intro q hq
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
      exact hw_adj ⟨i, hi⟩
    refine ⟨{
      pairs := (v, w) :: P.pairs
      nodup_dom := by
        rw [List.map_cons, List.nodup_cons]
        exact ⟨hv, P.nodup_dom⟩
      nodup_cod := by
        rw [List.map_cons, List.nodup_cons]
        exact ⟨hw_not_cod, P.nodup_cod⟩
      adj_iff := by
        intro q₁ hq₁ q₂ hq₂
        rcases List.mem_cons.mp hq₁ with rfl | hq₁' <;>
          rcases List.mem_cons.mp hq₂ with rfl | hq₂'
        · simp
        · exact (hw_adj_mem q₂ hq₂').symm
        · rw [G.adj_comm, H.adj_comm]
          exact (hw_adj_mem q₁ hq₁').symm
        · exact P.adj_iff q₁ hq₁' q₂ hq₂'
    }, fun r hr ↦ List.mem_cons_of_mem (v, w) hr, List.mem_cons_self⟩

/-- One-step back extension: if `G` satisfies the extension property, any finite partial
isomorphism `P : PartialGraphIso G H` extends to include a given vertex `w : W` in its codomain. -/
theorem PartialGraphIso.extendRight {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.HasExtensionProperty) (P : PartialGraphIso G H) (w : W) :
    ∃ Q : PartialGraphIso G H, P.Sub Q ∧ w ∈ Q.cod := by
  obtain ⟨Q, hsub, hw⟩ := P.symm.extendLeft hG w
  refine ⟨Q.symm, fun p hp ↦ ?_, ?_⟩
  · have hmem : p.swap ∈ Q.pairs :=
      hsub p.swap (List.mem_map.mpr ⟨p, hp, rfl⟩)
    exact List.mem_map.mpr ⟨p.swap, hmem, Prod.swap_swap p⟩
  · rw [PartialGraphIso.cod_symm]
    exact hw

private noncomputable def backForthStep {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.HasExtensionProperty) (hH : H.HasExtensionProperty)
    (P : PartialGraphIso G H) (v : V) (w : W) : PartialGraphIso G H :=
  let Q₁ := Classical.choose (P.extendLeft hH v)
  Classical.choose (Q₁.extendRight hG w)

private theorem backForthStep_sub {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.HasExtensionProperty) (hH : H.HasExtensionProperty)
    (P : PartialGraphIso G H) (v : V) (w : W) :
    P.Sub (backForthStep hG hH P v w) := by
  have h1 := (Classical.choose_spec (P.extendLeft hH v)).1
  have h2 := (Classical.choose_spec ((Classical.choose (P.extendLeft hH v)).extendRight hG w)).1
  exact h1.trans h2

private theorem backForthStep_mem_dom {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.HasExtensionProperty) (hH : H.HasExtensionProperty)
    (P : PartialGraphIso G H) (v : V) (w : W) :
    v ∈ (backForthStep hG hH P v w).dom := by
  have hv : v ∈ (Classical.choose (P.extendLeft hH v)).dom :=
    (Classical.choose_spec (P.extendLeft hH v)).2
  have h2 := (Classical.choose_spec ((Classical.choose (P.extendLeft hH v)).extendRight hG w)).1
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
  exact List.mem_map.mpr ⟨p, h2 p hp, rfl⟩

private theorem backForthStep_mem_cod {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.HasExtensionProperty) (hH : H.HasExtensionProperty)
    (P : PartialGraphIso G H) (v : V) (w : W) :
    w ∈ (backForthStep hG hH P v w).cod :=
  (Classical.choose_spec ((Classical.choose (P.extendLeft hH v)).extendRight hG w)).2

private noncomputable def backForthChain {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.HasExtensionProperty) (hH : H.HasExtensionProperty)
    (enumV : ℕ → V) (enumW : ℕ → W) (P₀ : PartialGraphIso G H) :
    ℕ → PartialGraphIso G H
  | 0 => P₀
  | n + 1 => backForthStep hG hH (backForthChain hG hH enumV enumW P₀ n) (enumV n) (enumW n)

private theorem backForthChain_mono {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.HasExtensionProperty) (hH : H.HasExtensionProperty)
    (enumV : ℕ → V) (enumW : ℕ → W) (P₀ : PartialGraphIso G H)
    {m n : ℕ} (hmn : m ≤ n) :
    (backForthChain hG hH enumV enumW P₀ m).Sub (backForthChain hG hH enumV enumW P₀ n) := by
  induction hmn with
  | refl => exact PartialGraphIso.Sub.refl _
  | step _ ih => exact ih.trans (backForthStep_sub hG hH _ _ _)

/-- Ultrahomogeneity / back-and-forth extension theorem: any finite partial isomorphism between
countable simple graphs with the extension property extends to a full graph isomorphism. -/
theorem countableRadoGraph_extend_partialIso
    {V : Type u} {W : Type v} [Countable V] [Countable W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.HasExtensionProperty) (hH : H.HasExtensionProperty)
    (P₀ : PartialGraphIso G H) :
    ∃ φ : G ≃g H, ∀ p ∈ P₀.pairs, φ p.1 = p.2 := by
  have : Nonempty V := by
    obtain ⟨v, _⟩ := SimpleGraph.hasExtensionProperty_def.mp hG ∅ ∅ (by simp)
    exact ⟨v⟩
  have : Nonempty W := by
    obtain ⟨w, _⟩ := SimpleGraph.hasExtensionProperty_def.mp hH ∅ ∅ (by simp)
    exact ⟨w⟩
  obtain ⟨enumV, henumV⟩ := exists_surjective_nat V
  obtain ⟨enumW, henumW⟩ := exists_surjective_nat W
  let C := backForthChain hG hH enumV enumW P₀
  have hmono : ∀ {m n : ℕ}, m ≤ n → (C m).Sub (C n) :=
    fun hmn ↦ backForthChain_mono hG hH enumV enumW P₀ hmn
  have hcovV : ∀ v : V, ∃ w : W, ∃ n : ℕ, (v, w) ∈ (C n).pairs := by
    intro v
    obtain ⟨n, rfl⟩ := henumV v
    have hdom : enumV n ∈ (C (n + 1)).dom := backForthStep_mem_dom hG hH (C n) (enumV n) (enumW n)
    obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hdom
    refine ⟨p.2, n + 1, ?_⟩
    cases p
    simpa using hpeq ▸ hp
  have hcovW : ∀ w : W, ∃ v : V, ∃ n : ℕ, (v, w) ∈ (C n).pairs := by
    intro w
    obtain ⟨n, rfl⟩ := henumW w
    have hcod : enumW n ∈ (C (n + 1)).cod := backForthStep_mem_cod hG hH (C n) (enumV n) (enumW n)
    obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hcod
    refine ⟨p.1, n + 1, ?_⟩
    cases p
    simpa using hpeq ▸ hp
  have huniqR : ∀ {v : V} {w₁ w₂ : W} {m n : ℕ},
      (v, w₁) ∈ (C m).pairs → (v, w₂) ∈ (C n).pairs → w₁ = w₂ := by
    intro v w₁ w₂ m n h₁ h₂
    exact (C (max m n)).eq_right_of_mem
      (hmono (Nat.le_max_left m n) _ h₁)
      (hmono (Nat.le_max_right m n) _ h₂)
  have huniqL : ∀ {v₁ v₂ : V} {w : W} {m n : ℕ},
      (v₁, w) ∈ (C m).pairs → (v₂, w) ∈ (C n).pairs → v₁ = v₂ := by
    intro v₁ v₂ w m n h₁ h₂
    exact (C (max m n)).eq_left_of_mem
      (hmono (Nat.le_max_left m n) _ h₁)
      (hmono (Nat.le_max_right m n) _ h₂)
  let toFun : V → W := fun v ↦ Classical.choose (hcovV v)
  let invFun : W → V := fun w ↦ Classical.choose (hcovW w)
  have htoFun : ∀ v : V, ∃ n : ℕ, (v, toFun v) ∈ (C n).pairs :=
    fun v ↦ Classical.choose_spec (hcovV v)
  have hinvFun : ∀ w : W, ∃ n : ℕ, (invFun w, w) ∈ (C n).pairs :=
    fun w ↦ Classical.choose_spec (hcovW w)
  let e : V ≃ W := {
    toFun := toFun
    invFun := invFun
    left_inv := fun v ↦ by
      obtain ⟨m, hm⟩ := htoFun v
      obtain ⟨n, hn⟩ := hinvFun (toFun v)
      exact huniqL hn hm
    right_inv := fun w ↦ by
      obtain ⟨m, hm⟩ := hinvFun w
      obtain ⟨n, hn⟩ := htoFun (invFun w)
      exact huniqR hn hm
  }
  let φ : G ≃g H := {
    toEquiv := e
    map_rel_iff' := by
      intro v₁ v₂
      obtain ⟨m, hm⟩ := htoFun v₁
      obtain ⟨n, hn⟩ := htoFun v₂
      exact ((C (max m n)).adj_iff (v₁, toFun v₁)
        (hmono (Nat.le_max_left m n) _ hm)
        (v₂, toFun v₂)
        (hmono (Nat.le_max_right m n) _ hn)).symm
  }
  refine ⟨φ, fun p hp ↦ ?_⟩
  obtain ⟨n, hn⟩ := htoFun p.1
  have hp0 : (p.1, p.2) ∈ (C 0).pairs := by simpa [C, backForthChain] using hp
  exact huniqR hn hp0

/-- Uniqueness of the countable Rado graph: any two countable simple graphs satisfying
the extension property are isomorphic. -/
theorem countableRadoGraph_extensionUniqueIso
    {V : Type u} {W : Type v} [Countable V] [Countable W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.HasExtensionProperty) (hH : H.HasExtensionProperty) :
    Nonempty (G ≃g H) := by
  obtain ⟨φ, _⟩ := countableRadoGraph_extend_partialIso hG hH (PartialGraphIso.empty G H)
  exact ⟨φ⟩

/-- Every countable simple graph with the extension property is isomorphic to the
canonical Ackermann–Rado graph `TauCeti.radoGraph`. -/
theorem countableRadoGraph_iso_radoGraph
    {V : Type u} [Countable V] {G : SimpleGraph V}
    (hG : G.HasExtensionProperty) :
    Nonempty (G ≃g TauCeti.radoGraph) :=
  countableRadoGraph_extensionUniqueIso hG TauCeti.hasExtensionProperty_radoGraph

private noncomputable def forthChain {V : Type u} {W : Type v}
    (G : SimpleGraph V) {H : SimpleGraph W}
    (hH : H.HasExtensionProperty) (enumV : ℕ → V) :
    ℕ → PartialGraphIso G H
  | 0 => PartialGraphIso.empty G H
  | n + 1 => Classical.choose ((forthChain G hH enumV n).extendLeft hH (enumV n))

private theorem forthChain_mono {V : Type u} {W : Type v}
    (G : SimpleGraph V) {H : SimpleGraph W}
    (hH : H.HasExtensionProperty) (enumV : ℕ → V) {m n : ℕ} (hmn : m ≤ n) :
    (forthChain G hH enumV m).Sub (forthChain G hH enumV n) := by
  induction hmn with
  | refl => exact PartialGraphIso.Sub.refl _
  | step _ ih =>
    exact ih.trans (Classical.choose_spec ((forthChain G hH enumV _).extendLeft hH (enumV _))).1

/-- Universality of graphs with the extension property: every countable simple graph embeds as an
induced subgraph into any simple graph satisfying `HasExtensionProperty`. -/
theorem countableRadoGraph_universal_embedding
    {V : Type u} [Countable V] (G : SimpleGraph V)
    {W : Type v} {H : SimpleGraph W} (hH : H.HasExtensionProperty) :
    Nonempty (G ↪g H) := by
  by_cases hV : Nonempty V
  · obtain ⟨enumV, henumV⟩ := exists_surjective_nat V
    let C := forthChain G hH enumV
    have hmono : ∀ {m n : ℕ}, m ≤ n → (C m).Sub (C n) :=
      fun hmn ↦ forthChain_mono G hH enumV hmn
    have hcovV : ∀ v : V, ∃ w : W, ∃ n : ℕ, (v, w) ∈ (C n).pairs := by
      intro v
      obtain ⟨n, rfl⟩ := henumV v
      have hdom : enumV n ∈ (C (n + 1)).dom :=
        (Classical.choose_spec ((C n).extendLeft hH (enumV n))).2
      obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hdom
      refine ⟨p.2, n + 1, ?_⟩
      cases p
      simpa using hpeq ▸ hp
    let f : V → W := fun v ↦ Classical.choose (hcovV v)
    have hf : ∀ v : V, ∃ n : ℕ, (v, f v) ∈ (C n).pairs :=
      fun v ↦ Classical.choose_spec (hcovV v)
    have hinj : Function.Injective f := by
      intro v₁ v₂ heq
      obtain ⟨m, hm⟩ := hf v₁
      obtain ⟨n, hn⟩ := hf v₂
      rw [heq] at hm
      exact (C (max m n)).eq_left_of_mem
        (hmono (Nat.le_max_left m n) _ hm)
        (hmono (Nat.le_max_right m n) _ hn)
    refine ⟨{
      toEmbedding := ⟨f, hinj⟩
      map_rel_iff' := by
        intro v₁ v₂
        obtain ⟨m, hm⟩ := hf v₁
        obtain ⟨n, hn⟩ := hf v₂
        exact ((C (max m n)).adj_iff (v₁, f v₁)
          (hmono (Nat.le_max_left m n) _ hm)
          (v₂, f v₂)
          (hmono (Nat.le_max_right m n) _ hn)).symm
    }⟩
  · refine ⟨{
      toEmbedding := ⟨fun v ↦ (hV ⟨v⟩).elim, fun v ↦ (hV ⟨v⟩).elim⟩
      map_rel_iff' := fun {v} ↦ (hV ⟨v⟩).elim
    }⟩

/-- Every countable simple graph embeds as an induced subgraph into `TauCeti.radoGraph`. -/
theorem countableRadoGraph_universal_embedding_radoGraph
    {V : Type u} [Countable V] (G : SimpleGraph V) :
    Nonempty (G ↪g TauCeti.radoGraph) :=
  countableRadoGraph_universal_embedding G TauCeti.hasExtensionProperty_radoGraph

/-! ## Section 4: Non-Vacuity and Sharpness Witnesses -/

/-- Vertices `0` and `1` are adjacent in `TauCeti.radoGraph`. -/
theorem radoGraph_adj_zero_one : TauCeti.radoGraph.Adj 0 1 := by
  rw [TauCeti.radoGraph_adj]
  decide

/-- Vertices `0` and `2` are not adjacent in `TauCeti.radoGraph`. -/
theorem radoGraph_not_adj_zero_two : ¬ TauCeti.radoGraph.Adj 0 2 := by
  rw [TauCeti.radoGraph_adj]
  decide

/-- Concrete ultrahomogeneity witness: `TauCeti.radoGraph` admits an automorphism swapping
vertices `0` and `1`. -/
theorem radoGraph_exists_aut_swap_zero_one :
    ∃ φ : TauCeti.radoGraph ≃g TauCeti.radoGraph, φ 0 = 1 ∧ φ 1 = 0 := by
  let P₀ : PartialGraphIso TauCeti.radoGraph TauCeti.radoGraph := {
    pairs := [(0, 1), (1, 0)]
    nodup_dom := by decide
    nodup_cod := by decide
    adj_iff := by
      intro p hp q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · simp
      · exact ⟨fun _ ↦ radoGraph_adj_zero_one.symm, fun _ ↦ radoGraph_adj_zero_one⟩
      · exact ⟨fun _ ↦ radoGraph_adj_zero_one, fun _ ↦ radoGraph_adj_zero_one.symm⟩
      · simp
  }
  obtain ⟨φ, hφ⟩ := countableRadoGraph_extend_partialIso
    TauCeti.hasExtensionProperty_radoGraph TauCeti.hasExtensionProperty_radoGraph P₀
  exact ⟨φ, hφ (0, 1) (by simp [P₀]), hφ (1, 0) (by simp [P₀])⟩

/-- Sharpness witness: the empty graph `⊥` on `ℕ` fails the extension property. -/
theorem not_hasExtensionProperty_bot : ¬ (⊥ : SimpleGraph ℕ).HasExtensionProperty := by
  rw [SimpleGraph.hasExtensionProperty_def]
  intro h
  obtain ⟨z, _, hadj, _⟩ := h {0} ∅ (by simp)
  have h0 : (⊥ : SimpleGraph ℕ).Adj z 0 := hadj 0 (by simp)
  exact h0

/-- Sharpness witness: the complete graph `⊤` on `ℕ` fails the extension property. -/
theorem not_hasExtensionProperty_top : ¬ (⊤ : SimpleGraph ℕ).HasExtensionProperty := by
  rw [SimpleGraph.hasExtensionProperty_def]
  intro h
  obtain ⟨z, hz, _, hnotadj⟩ := h ∅ {0} (by simp)
  have hne : z ≠ 0 := by simpa using hz
  exact hnotadj 0 (by simp) hne

/-- Sharpness witness: no simple graph on a finite vertex type satisfies the extension property. -/
theorem not_hasExtensionProperty_of_finite {V : Type u} [Finite V] (G : SimpleGraph V) :
    ¬ G.HasExtensionProperty := by
  have : Fintype V := Fintype.ofFinite V
  rw [SimpleGraph.hasExtensionProperty_def]
  intro h
  obtain ⟨z, hz, _, _⟩ := h ∅ Finset.univ (by simp)
  exact hz (Finset.mem_univ z)

/-- Every simple graph satisfying the extension property has an infinite vertex type. -/
theorem infinite_of_hasExtensionProperty {V : Type u} {G : SimpleGraph V}
    (hG : G.HasExtensionProperty) : Infinite V := by
  rw [← not_finite_iff_infinite]
  intro hfin
  exact not_hasExtensionProperty_of_finite G hG

end PaperLib.Data.Countable

end
