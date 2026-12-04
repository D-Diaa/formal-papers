module

public import Mathlib.Data.Set.FiniteExhaustion
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Sequences

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Countable Cofinal Exhaustions, Uniform Diagonal Extraction, and Rosenberg--Strong Pairing

This module develops four interrelated combinatorial and analytic foundations for countable spaces:

1. **Monotone finite-`Finset` cofinal exhaustions (`FinsetExhaustion`)**:
   An explicit monotone sequence of finite subsets `F 0 ⊆ F 1 ⊆ ⋯` of a type `α` covering
   `α` (`∀ a, ∃ n, a ∈ F n`), equipped with `FunLike`, `OrderHomClass`, `@[ext]`, `@[simp]`/`_def`
   evaluation API, bidirectional equivalences/conversions `toSetExhaustion` and `ofSetExhaustion`
   with `Set.FiniteExhaustion (Set.univ : Set α)`, canonical construction
   `canonicalFinsetExhaustion α [Countable α]`, binary product `FinsetExhaustion.prod`, and
   finite dependent product `FinsetExhaustion.pi`.

2. **Uniform Tychonoff--Cantor diagonal subsequence extraction**:
   `countableCofinalExhaustion_diag` proves that for any `[Countable α]`, cofinal exhaustion
   `E : FinsetExhaustion α`, and predicate `P : α → (ℕ → ℕ) → Prop` that is hereditary under
   strictly monotone reparametrization, invariant under finite prefix shifts, and sequentially
   extractable per `a : α`, there exists a single strictly monotone subsequence `φ : ℕ → ℕ`
   satisfying `∀ a : α, P a φ`. Corollaries cover countable families of predicates
   (`countable_pred_diagonal_eventuallyConst`), finite-valued sequences
   (`countable_finite_diagonal_eventuallyConst`), pointwise bounded real sequences
   (`countable_bounded_real_diagonal_tendsto`), and Tychonoff sequentially compact products
   (`countable_seqCompact_product_diagonal`).

3. **Rosenberg--Strong max-shell square pairing**:
   Defines `rosenbergPair (x y : ℕ) : ℕ := if x ≤ y then y * y + x else x * x + x + (x - y)`,
   proves the unified identity `rosenbergPair x y = (max x y) ^ 2 + max x y + x - y`, constructs
   its explicit inverse `rosenbergUnpair` and equivalence `rosenbergEquiv : ℕ × ℕ ≃ ℕ`,
   establishes `Nat.sqrt (rosenbergPair x y) = max x y`, the shell threshold
   `rosenbergPair x y < (n + 1) ^ 2 ↔ max x y ≤ n`, the box bijection
   `image_rosenbergPair_squareBox` from `[0..n] × [0..n]` onto `[0..(n+1)^2 - 1]`, max-shell
   monotonicity, `max(x, y)`-displacement optimality (any injection from
   `Fin ((n + 1) ^ 2 + 1)` into `ℕ × ℕ` must exit the box `max x y ≤ n`), and unit Chebyshev
   steps within shells.

4. **Countable-box decomposition and monotone finite-exhaustion convergence**:
   Defines the incremental shell
   `boxShell E₁ E₂ n := (E₁ (n + 1) ×ˢ E₂ (n + 1)) \ (E₁ n ×ˢ E₂ n)`,
   establishes pairwise disjointness and full box decomposition, and proves finite-exhaustion
   summation limits (`tendsto_finsetSum_of_summable`, `summable_iff_bddAbove_finsetSum_of_nonneg`,
   `tendsto_prod_boxSum_of_summable`, `summable_prod_iff_bddAbove_boxSum_of_nonneg`,
   `tsum_prod_eq_iSup_boxSum_ennreal`).

## Main definitions

* `PaperLib.Data.Countable.FinsetExhaustion`: monotone cofinal `Finset` exhaustion of `α`.
* `PaperLib.Data.Countable.rosenbergPair`: Rosenberg--Strong max-shell square pairing
  `ℕ × ℕ → ℕ`.
* `PaperLib.Data.Countable.rosenbergUnpair`: explicit inverse decoding `ℕ → ℕ × ℕ`.
* `PaperLib.Data.Countable.rosenbergEquiv`: Rosenberg--Strong square pairing `ℕ × ℕ ≃ ℕ`.
* `PaperLib.Data.Countable.boxShell`: disjoint incremental product-box shells.
* `PaperLib.Data.Countable.natRangeExhaustion`: standard initial-segment exhaustion of `ℕ`.

## Main results

* `PaperLib.Data.Countable.countableCofinalExhaustion_diag`: uniform diagonal extraction.
* `PaperLib.Data.Countable.countable_seqCompact_product_diagonal`: Tychonoff sequential
  compactness along a `FinsetExhaustion`.
* `PaperLib.Data.Countable.rosenbergPair_lt_sq_iff`: shell threshold characterization.
* `PaperLib.Data.Countable.image_rosenbergPair_squareBox`: square-box bijection.
* `PaperLib.Data.Countable.exists_max_gt_of_injective_fin_sq_succ`: pigeonhole lower bound for
  `max(x, y)`-displacement optimality.
* `PaperLib.Data.Countable.tendsto_prod_boxSum_of_summable`: convergence along product
  exhaustions for summable families.
* `PaperLib.Data.Countable.tsum_prod_eq_iSup_boxSum_ennreal`: extended-nonnegative supremum
  identity for product box sums.

## References

* H. B. Enderton, *Elements of Set Theory*, Academic Press, 1977 (ISBN 978-0-12-238440-0).
* T. Jech, *Set Theory*, 3rd Millennium edition, Springer Monographs in Mathematics,
  Springer-Verlag, Berlin, 2003 (DOI 10.1007/3-540-44761-x, ISBN 978-3-540-44085-7).
* W. Rudin, *Real and Complex Analysis*, 3rd edition, McGraw-Hill, 1987
  (ISBN 0-07-100276-6).
-/

public section

namespace PaperLib.Data.Countable

open Filter Function Set
open scoped Topology ENNReal

section FinsetExhaustion

/-- A monotone cofinal exhaustion of `α` by finite subsets (`Finset α`), i.e., a sequence
`toFun : ℕ → Finset α` with `toFun n ⊆ toFun (n + 1)` and `⋃ n, toFun n = Set.univ`. -/
@[ext]
structure FinsetExhaustion (α : Type*) where
  /-- Underlying monotone sequence of finite subsets. -/
  toFun : ℕ → Finset α
  /-- Stepwise monotonicity `toFun n ⊆ toFun (n + 1)`. -/
  subset_succ' : ∀ n : ℕ, toFun n ⊆ toFun (n + 1)
  /-- Cofinality: every element of `α` lies in `toFun n` for some `n`. -/
  exists_mem' : ∀ a : α, ∃ n : ℕ, a ∈ toFun n

namespace FinsetExhaustion

variable {α β : Type*}

instance : FunLike (FinsetExhaustion α) ℕ (Finset α) where
  coe := toFun
  coe_injective
    | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

instance : OrderHomClass (FinsetExhaustion α) ℕ (Finset α) where
  map_rel E _ _ h := monotone_nat_of_le_succ E.subset_succ' h

/-- Definitional unfolding of the coercion of a `FinsetExhaustion`. -/
theorem coe_def (E : FinsetExhaustion α) : (E : ℕ → Finset α) = E.toFun :=
  rfl

/-- Evaluation of `E.toFun` agrees with function coercion. -/
@[simp]
theorem toFun_eq_coe (E : FinsetExhaustion α) : E.toFun = E :=
  rfl

/-- Stepwise monotonicity of a `FinsetExhaustion`. -/
theorem subset_succ (E : FinsetExhaustion α) (n : ℕ) : E n ⊆ E (n + 1) :=
  E.subset_succ' n

/-- Monotonicity of a `FinsetExhaustion`. -/
@[gcongr]
protected theorem mono (E : FinsetExhaustion α) {m n : ℕ} (h : m ≤ n) : E m ⊆ E n :=
  OrderHomClass.mono E h

/-- Every element of `α` belongs to `E n` for some `n`. -/
theorem exists_mem (E : FinsetExhaustion α) (a : α) : ∃ n : ℕ, a ∈ E n :=
  E.exists_mem' a

/-- Any finite subset `s : Finset α` is contained in `E n` for some `n`. -/
theorem exists_subset (E : FinsetExhaustion α) (s : Finset α) : ∃ n : ℕ, s ⊆ E n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Finset.empty_subset _⟩
  | @insert a s _ ih =>
    obtain ⟨n₁, hn₁⟩ := E.exists_mem a
    obtain ⟨n₂, hn₂⟩ := ih
    refine ⟨max n₁ n₂, Finset.insert_subset_iff.mpr ⟨?_, ?_⟩⟩
    · exact E.mono (le_max_left n₁ n₂) hn₁
    · exact Finset.Subset.trans hn₂ (E.mono (le_max_right n₁ n₂))

/-- Monotonicity of `E` yields `Tendsto E atTop atTop` in `Filter (Finset α)`. -/
theorem tendsto_atTop (E : FinsetExhaustion α) : Tendsto E atTop atTop :=
  Filter.tendsto_atTop_finset_of_monotone (fun _ _ h => E.mono h) E.exists_mem

/-- The union of the coerced finsets `(E n : Set α)` equals `Set.univ`. -/
@[simp]
theorem iUnion_coe_eq_univ (E : FinsetExhaustion α) :
    (⋃ n : ℕ, (E n : Set α)) = Set.univ := by
  ext a
  simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
  exact E.exists_mem a

/-- Convert a `FinsetExhaustion α` to a `Set.FiniteExhaustion (Set.univ : Set α)`. -/
@[expose]
def toSetExhaustion (E : FinsetExhaustion α) : Set.FiniteExhaustion (Set.univ : Set α) where
  toFun n := (E n : Set α)
  finite' n := (E n).finite_toSet
  subset_succ' n := Finset.coe_subset.mpr (E.subset_succ n)
  iUnion_eq' := E.iUnion_coe_eq_univ

/-- Evaluation of `E.toSetExhaustion` at index `n`. -/
@[simp]
theorem toSetExhaustion_apply (E : FinsetExhaustion α) (n : ℕ) :
    E.toSetExhaustion n = (E n : Set α) :=
  rfl

/-- Convert a `Set.FiniteExhaustion (Set.univ : Set α)` to a `FinsetExhaustion α`. -/
@[expose]
noncomputable def ofSetExhaustion (K : Set.FiniteExhaustion (Set.univ : Set α)) :
    FinsetExhaustion α where
  toFun n := (K.finite n).toFinset
  subset_succ' n a ha := by
    rw [Set.Finite.mem_toFinset] at ha ⊢
    exact K.subset_succ n ha
  exists_mem' a := by
    have ha : a ∈ ⋃ n : ℕ, K n := by
      rw [K.iUnion_eq]
      exact Set.mem_univ a
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
    exact ⟨n, (K.finite n).mem_toFinset.mpr hn⟩

/-- Evaluation of `ofSetExhaustion K` at index `n`. -/
@[simp]
theorem coe_ofSetExhaustion (K : Set.FiniteExhaustion (Set.univ : Set α)) (n : ℕ) :
    ((ofSetExhaustion K n : Finset α) : Set α) = K n := by
  ext a
  exact (K.finite n).mem_toFinset

/-- Round-trip identity `ofSetExhaustion (toSetExhaustion E) = E`. -/
@[simp]
theorem ofSetExhaustion_toSetExhaustion (E : FinsetExhaustion α) :
    ofSetExhaustion E.toSetExhaustion = E := by
  ext n a
  exact (E.toSetExhaustion.finite n).mem_toFinset

/-- Round-trip identity `toSetExhaustion (ofSetExhaustion K) = K`. -/
@[simp]
theorem toSetExhaustion_ofSetExhaustion (K : Set.FiniteExhaustion (Set.univ : Set α)) :
    (ofSetExhaustion K).toSetExhaustion = K := by
  have hfun : (fun n => ((ofSetExhaustion K n : Finset α) : Set α)) = K.toFun := by
    funext n
    exact coe_ofSetExhaustion K n
  cases K
  dsimp only [toSetExhaustion]
  congr 1

/-- Equivalence between `FinsetExhaustion α` and `Set.FiniteExhaustion (Set.univ : Set α)`. -/
@[expose]
noncomputable def equivSetExhaustion (α : Type*) :
    FinsetExhaustion α ≃ Set.FiniteExhaustion (Set.univ : Set α) where
  toFun := toSetExhaustion
  invFun := ofSetExhaustion
  left_inv := ofSetExhaustion_toSetExhaustion
  right_inv := toSetExhaustion_ofSetExhaustion

/-- Evaluation of `equivSetExhaustion` in the forward direction. -/
@[simp]
theorem equivSetExhaustion_apply (E : FinsetExhaustion α) :
    equivSetExhaustion α E = E.toSetExhaustion :=
  rfl

/-- Evaluation of `equivSetExhaustion` in the inverse direction. -/
@[simp]
theorem equivSetExhaustion_symm_apply (K : Set.FiniteExhaustion (Set.univ : Set α)) :
    (equivSetExhaustion α).symm K = ofSetExhaustion K :=
  rfl

/-- Canonical `FinsetExhaustion α` for any countable type `α`, built from
`Set.countable_univ.finiteExhaustion`. -/
@[expose]
noncomputable def canonicalFinsetExhaustion (α : Type*) [Countable α] :
    FinsetExhaustion α :=
  ofSetExhaustion Set.countable_univ.finiteExhaustion

/-- Definitional unfolding of `canonicalFinsetExhaustion`. -/
theorem canonicalFinsetExhaustion_def (α : Type*) [Countable α] :
    canonicalFinsetExhaustion α = ofSetExhaustion Set.countable_univ.finiteExhaustion :=
  rfl

/-- `FinsetExhaustion α` is inhabited whenever `α` is countable. -/
instance instNonemptyOfCountable (α : Type*) [Countable α] :
    Nonempty (FinsetExhaustion α) :=
  ⟨canonicalFinsetExhaustion α⟩

/-- Every type admitting a `FinsetExhaustion` is `Countable`. -/
theorem countable_of_nonempty (h : Nonempty (FinsetExhaustion α)) : Countable α := by
  obtain ⟨E⟩ := h
  rw [← Set.countable_univ_iff, ← Set.nonempty_finiteExhaustion_iff]
  exact ⟨E.toSetExhaustion⟩

/-- Product of two `FinsetExhaustion`s via pointwise `Finset.product`. -/
@[expose]
protected def prod (E₁ : FinsetExhaustion α) (E₂ : FinsetExhaustion β) :
    FinsetExhaustion (α × β) where
  toFun n := E₁ n ×ˢ E₂ n
  subset_succ' n := Finset.product_subset_product (E₁.subset_succ n) (E₂.subset_succ n)
  exists_mem' p := by
    obtain ⟨n₁, hn₁⟩ := E₁.exists_mem p.1
    obtain ⟨n₂, hn₂⟩ := E₂.exists_mem p.2
    exact ⟨max n₁ n₂, Finset.mem_product.mpr
      ⟨E₁.mono (le_max_left n₁ n₂) hn₁, E₂.mono (le_max_right n₁ n₂) hn₂⟩⟩

/-- Evaluation of `E₁.prod E₂` at index `n`. -/
@[simp]
theorem prod_apply (E₁ : FinsetExhaustion α) (E₂ : FinsetExhaustion β) (n : ℕ) :
    (E₁.prod E₂) n = E₁ n ×ˢ E₂ n :=
  rfl

/-- Finite dependent product of a family of `FinsetExhaustion`s over a `Fintype` index set. -/
@[expose]
protected def pi {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    (E : ∀ i, FinsetExhaustion (X i)) : FinsetExhaustion (∀ i, X i) where
  toFun n := Fintype.piFinset (fun i => E i n)
  subset_succ' n := Fintype.piFinset_subset _ _ (fun i => (E i).subset_succ n)
  exists_mem' f := by
    have hmem : ∀ i : ι, ∃ n : ℕ, f i ∈ E i n := fun i => (E i).exists_mem (f i)
    choose idx hidx using hmem
    let N : ℕ := Finset.univ.sup idx
    refine ⟨N, Fintype.mem_piFinset.mpr fun i => ?_⟩
    exact (E i).mono (Finset.le_sup (Finset.mem_univ i)) (hidx i)

/-- Evaluation of `FinsetExhaustion.pi E` at index `n`. -/
@[simp]
theorem pi_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    (E : ∀ i, FinsetExhaustion (X i)) (n : ℕ) :
    FinsetExhaustion.pi E n = Fintype.piFinset (fun i => E i n) :=
  rfl

end FinsetExhaustion

end FinsetExhaustion

section DiagonalExtraction

private theorem strictMono_eventually_mem_range_antitone {S : ℕ → Set ℕ} (hanti : Antitone S)
    (hinf : ∀ m, (S m).Infinite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, ∀ᶠ k in atTop, φ k ∈ S m := by
  classical
  have hstep : ∀ k n : ℕ, ∃ n' : ℕ, n < n' ∧ n' ∈ S k := fun k n => by
    obtain ⟨n', hn'S, hn'le⟩ := ((hinf k).sdiff (Set.finite_le_nat n)).nonempty
    exact ⟨n', Nat.lt_of_not_ge hn'le, hn'S⟩
  let φ : ℕ → ℕ := Nat.rec (hinf 0).nonempty.some fun k prev => (hstep (k + 1) prev).choose
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k => (hstep (k + 1) (φ k)).choose_spec.1
  have hφ_mem : ∀ k, φ k ∈ S k := fun k => by
    cases k with
    | zero => exact (hinf 0).nonempty.some_mem
    | succ k => exact (hstep (k + 1) (φ k)).choose_spec.2
  exact ⟨φ, hφ_mono, fun m => eventually_atTop.mpr ⟨m, fun k hk => hanti hk (hφ_mem k)⟩⟩

private theorem strictMono_tail_factor {ψ φ : ℕ → ℕ} (hψ : StrictMono ψ) (hφ : StrictMono φ)
    (hevent : ∀ᶠ k in atTop, φ k ∈ range ψ) :
    ∃ N : ℕ, ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∀ k : ℕ, φ (N + k) = ψ (ρ k) := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  have hmem : ∀ k : ℕ, ∃ m : ℕ, ψ m = φ (N + k) := fun k => hN (N + k) (Nat.le_add_right N k)
  choose ρ hρ using hmem
  have hρ_mono : StrictMono ρ := by
    intro a b hab
    by_contra! hle
    have h1 : φ (N + a) < φ (N + b) := hφ (Nat.add_lt_add_left hab N)
    have h2 : ψ (ρ b) ≤ ψ (ρ a) := hψ.monotone hle
    rw [hρ a, hρ b] at h2
    exact (not_le_of_gt h1) h2
  exact ⟨N, ρ, hρ_mono, fun k => (hρ k).symm⟩

private theorem exists_antitone_strictMono_tower {α : Type*}
    (E : FinsetExhaustion α) (P : α → (ℕ → ℕ) → Prop)
    (hhered : ∀ a : α, ∀ ψ ρ : ℕ → ℕ, StrictMono ψ → StrictMono ρ → P a ψ → P a (ψ ∘ ρ))
    (hstep : ∀ a : α, ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P a (ψ ∘ ρ)) :
    ∃ tower : ℕ → {ψ : ℕ → ℕ // StrictMono ψ},
      (∀ n, range (tower (n + 1)).1 ⊆ range (tower n).1) ∧
      (∀ n (a : α), a ∈ E n → P a (tower n).1) := by
  classical
  have hfin : ∀ s : Finset α, ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∀ a ∈ s, P a (ψ ∘ ρ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro ψ _
      exact ⟨id, strictMono_id, fun a ha => (Finset.notMem_empty a ha).elim⟩
    | @insert a s _ ih =>
      intro ψ hψ
      obtain ⟨ρ₁, hρ₁, hP₁⟩ := hstep a ψ hψ
      obtain ⟨ρ₂, hρ₂, hPs⟩ := ih (ψ ∘ ρ₁) (hψ.comp hρ₁)
      refine ⟨ρ₁ ∘ ρ₂, hρ₁.comp hρ₂, fun b hb => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact hhered b (ψ ∘ ρ₁) ρ₂ (hψ.comp hρ₁) hρ₂ hP₁
      · exact hPs b hbs
  have hsucc : ∀ (n : ℕ) (p : {ψ : ℕ → ℕ // StrictMono ψ}),
      ∃ q : {ψ : ℕ → ℕ // StrictMono ψ},
        range q.1 ⊆ range p.1 ∧ ∀ a ∈ E (n + 1), P a q.1 := by
    intro n p
    obtain ⟨ρ, hρ, hP⟩ := hfin (E (n + 1)) p.1 p.2
    exact ⟨⟨p.1 ∘ ρ, p.2.comp hρ⟩, Set.range_comp_subset_range ρ p.1, hP⟩
  obtain ⟨ρ₀, hρ₀, hP₀⟩ := hfin (E 0) id strictMono_id
  let tower : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec ⟨ρ₀, hρ₀⟩ (fun n p => (hsucc n p).choose)
  refine ⟨tower, fun n => (hsucc n (tower n)).choose_spec.1, fun n a ha => ?_⟩
  cases n with
  | zero => exact hP₀ a ha
  | succ k => exact (hsucc k (tower k)).choose_spec.2 a ha

/-- Uniform Tychonoff--Cantor diagonal subsequence extraction along a `FinsetExhaustion α`:
given a type `α`, an exhaustion `E : FinsetExhaustion α`, and a property
`P : α → (ℕ → ℕ) → Prop` that is hereditary under strictly monotone reparametrization,
invariant under finite prefix shifts, and sequentially extractable per `a : α`, there exists
a single strictly monotone subsequence `φ : ℕ → ℕ` such that `P a φ` holds for all `a : α`. -/
theorem countableCofinalExhaustion_diag {α : Type*}
    (E : FinsetExhaustion α) (P : α → (ℕ → ℕ) → Prop)
    (hhered : ∀ a : α, ∀ ψ ρ : ℕ → ℕ, StrictMono ψ → StrictMono ρ → P a ψ → P a (ψ ∘ ρ))
    (hshift : ∀ a : α, ∀ ψ : ℕ → ℕ, ∀ N : ℕ,
      StrictMono ψ → P a (fun k => ψ (N + k)) → P a ψ)
    (hstep : ∀ a : α, ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P a (ψ ∘ ρ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ a : α, P a φ := by
  obtain ⟨tower, hsub, hmem⟩ := exists_antitone_strictMono_tower E P hhered hstep
  obtain ⟨φ, hφ, hev⟩ := strictMono_eventually_mem_range_antitone
    (antitone_nat_of_succ_le hsub) (fun m => Set.infinite_range_of_injective (tower m).2.injective)
  refine ⟨φ, hφ, fun a => ?_⟩
  obtain ⟨n, hn⟩ := E.exists_mem a
  obtain ⟨N, ρ, hρ, hfac⟩ := strictMono_tail_factor (tower n).2 hφ (hev n)
  have hPtail : P a ((tower n).1 ∘ ρ) :=
    hhered a (tower n).1 ρ (tower n).2 hρ (hmem n a hn)
  have hPshift : P a (fun k => φ (N + k)) := by
    have hfun : (fun k => φ (N + k)) = (tower n).1 ∘ ρ := funext hfac
    rwa [hfun]
  exact hshift a φ N hφ hPshift

private theorem eventually_of_eventually_add_left {R : ℕ → Prop} (N : ℕ)
    (h : ∀ᶠ m in atTop, R (N + m)) : ∀ᶠ k in atTop, R k := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨N + M, fun k hk => ?_⟩
  have hle : M ≤ k - N := Nat.le_sub_of_add_le' hk
  have hadd : N + (k - N) = k := Nat.add_sub_of_le (le_trans (Nat.le_add_right N M) hk)
  simpa only [hadd] using hM (k - N) hle

/-- Uniform diagonal stabilization for a countable family of predicates on `ℕ`:
there exists a strictly monotone subsequence `φ` along which every `Q a (φ k)` is eventually
constant (either eventually true or eventually false). -/
theorem countable_pred_diagonal_eventuallyConst {α : Type*}
    (E : FinsetExhaustion α) (Q : α → ℕ → Prop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ a : α, (∀ᶠ k in atTop, Q a (φ k)) ∨ (∀ᶠ k in atTop, ¬ Q a (φ k)) := by
  classical
  let P : α → (ℕ → ℕ) → Prop := fun a ψ =>
    (∀ᶠ k in atTop, Q a (ψ k)) ∨ (∀ᶠ k in atTop, ¬ Q a (ψ k))
  refine countableCofinalExhaustion_diag E P ?_ ?_ ?_
  · intro a ψ ρ _ hρ hP
    rcases hP with hT | hF
    · exact Or.inl (hρ.tendsto_atTop.eventually hT)
    · exact Or.inr (hρ.tendsto_atTop.eventually hF)
  · intro a ψ N _ hP
    rcases hP with hT | hF
    · exact Or.inl (eventually_of_eventually_add_left N hT)
    · exact Or.inr (eventually_of_eventually_add_left N hF)
  · intro a ψ _
    by_cases hfreq : ∃ᶠ k in atTop, Q a (ψ k)
    · obtain ⟨ρ, hρ, hQ⟩ := Filter.extraction_of_frequently_atTop hfreq
      exact ⟨ρ, hρ, Or.inl (Eventually.of_forall hQ)⟩
    · rw [Filter.not_frequently] at hfreq
      exact ⟨id, strictMono_id, Or.inr hfreq⟩

/-- Uniform diagonal stabilization for countable families of sequences taking values in finite
types: there exists a strictly monotone subsequence `φ` along which every coordinate sequence
`f a ∘ φ` is eventually constant. -/
theorem countable_finite_diagonal_eventuallyConst {α : Type*}
    {β : α → Type*} [∀ a, Finite (β a)] (E : FinsetExhaustion α)
    (f : ∀ a, ℕ → β a) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ a : α, ∃ b : β a, ∀ᶠ k in atTop, f a (φ k) = b := by
  classical
  let P : α → (ℕ → ℕ) → Prop := fun a ψ => ∃ b : β a, ∀ᶠ k in atTop, f a (ψ k) = b
  refine countableCofinalExhaustion_diag E P ?_ ?_ ?_
  · intro a ψ ρ _ hρ ⟨b, hb⟩
    exact ⟨b, hρ.tendsto_atTop.eventually hb⟩
  · intro a ψ N _ ⟨b, hb⟩
    exact ⟨b, eventually_of_eventually_add_left N hb⟩
  · intro a ψ _
    obtain ⟨b, hfreq⟩ := Finite.exists_infinite_fiber (fun k : ℕ => f a (ψ k))
    have hinf : ((fun k : ℕ => f a (ψ k)) ⁻¹' {b}).Infinite := Set.infinite_coe_iff.mp hfreq
    have hfreq' : ∃ᶠ k in atTop, f a (ψ k) = b :=
      Filter.frequently_atTop.mpr fun N => by
        obtain ⟨k, hkmem, hkgt⟩ := (hinf.sdiff (Set.finite_le_nat N)).nonempty
        exact ⟨k, le_of_lt (Nat.lt_of_not_ge hkgt), hkmem⟩
    obtain ⟨ρ, hρ, hconst⟩ := Filter.extraction_of_frequently_atTop hfreq'
    exact ⟨ρ, hρ, ⟨b, Eventually.of_forall hconst⟩⟩

/-- Uniform diagonal Bolzano--Weierstrass theorem for pointwise bounded real sequences indexed by a
countable type: there exists a single strictly monotone subsequence `φ` such that `f a ∘ φ`
converges for every `a : α`. -/
theorem countable_bounded_real_diagonal_tendsto {α : Type*}
    (E : FinsetExhaustion α) (f : α → ℕ → ℝ)
    (hbdd : ∀ a : α, Bornology.IsBounded (Set.range (f a))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ a : α, ∃ l : ℝ, Tendsto (fun k => f a (φ k)) atTop (𝓝 l) := by
  let P : α → (ℕ → ℕ) → Prop := fun a ψ =>
    ∃ l : ℝ, Tendsto (fun k => f a (ψ k)) atTop (𝓝 l)
  refine countableCofinalExhaustion_diag E P ?_ ?_ ?_
  · intro a ψ ρ _ hρ ⟨l, hl⟩
    exact ⟨l, hl.comp hρ.tendsto_atTop⟩
  · intro a ψ N _ ⟨l, hl⟩
    have hl' : Tendsto (fun k => f a (ψ (k + N))) atTop (𝓝 l) := by
      simpa only [Nat.add_comm] using hl
    exact ⟨l, (tendsto_add_atTop_iff_nat N).mp hl'⟩
  · intro a ψ _
    have hsub : ∀ k : ℕ, f a (ψ k) ∈ Set.range (f a) := fun k => Set.mem_range_self (ψ k)
    obtain ⟨l, _, ρ, hρ, hlim⟩ := tendsto_subseq_of_bounded (hbdd a) hsub
    exact ⟨ρ, hρ, ⟨l, hlim⟩⟩

/-- Tychonoff sequential compactness along a `FinsetExhaustion α` for countable products of
sequentially compact spaces: every sequence `u : ℕ → ∀ a, X a` has a subsequence converging in
the product topology. -/
theorem countable_seqCompact_product_diagonal {α : Type*}
    {X : α → Type*} [∀ a, TopologicalSpace (X a)] [∀ a, SeqCompactSpace (X a)]
    (E : FinsetExhaustion α) (u : ℕ → ∀ a, X a) :
    ∃ x : ∀ a, X a, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) := by
  let P : α → (ℕ → ℕ) → Prop := fun a ψ =>
    ∃ y : X a, Tendsto (fun k => u (ψ k) a) atTop (𝓝 y)
  obtain ⟨φ, hφ, hlim⟩ := countableCofinalExhaustion_diag E P
    (fun a ψ ρ _ hρ ⟨y, hy⟩ => ⟨y, hy.comp hρ.tendsto_atTop⟩)
    (fun a ψ N _ ⟨y, hy⟩ => by
      have hy' : Tendsto (fun k => u (ψ (k + N)) a) atTop (𝓝 y) := by
        simpa only [Nat.add_comm] using hy
      exact ⟨y, (tendsto_add_atTop_iff_nat N).mp hy'⟩)
    (fun a ψ _ => by
      obtain ⟨y, ρ, hρ, hy⟩ := SeqCompactSpace.tendsto_subseq (fun k => u (ψ k) a)
      exact ⟨ρ, hρ, ⟨y, hy⟩⟩)
  choose x hx using hlim
  exact ⟨x, φ, hφ, tendsto_pi_nhds.mpr hx⟩

end DiagonalExtraction

section RosenbergPairing

/-- The Rosenberg--Strong max-shell square pairing function `ℕ × ℕ → ℕ`, enumerating `ℕ × ℕ` by
increasing `max x y` shells: on shell `m = max x y`, pairs `(0, m), …, (m, m)` receive codes
`m^2, …, m^2 + m`, followed by `(m, m - 1), …, (m, 0)` receiving `m^2 + m + 1, …, m^2 + 2m`. -/
@[expose]
def rosenbergPair (x y : ℕ) : ℕ :=
  if x ≤ y then y * y + x else x * x + x + (x - y)

/-- Definitional unfolding of `rosenbergPair`. -/
theorem rosenbergPair_def (x y : ℕ) :
    rosenbergPair x y = if x ≤ y then y * y + x else x * x + x + (x - y) :=
  rfl

/-- Formula for `rosenbergPair x y` on the upper-left half `x ≤ y`. -/
theorem rosenbergPair_of_le {x y : ℕ} (h : x ≤ y) : rosenbergPair x y = y * y + x :=
  ite_eq_left h

/-- Formula for `rosenbergPair x y` on the strict lower-right half `y < x`. -/
theorem rosenbergPair_of_gt {x y : ℕ} (h : y < x) :
    rosenbergPair x y = x * x + x + (x - y) :=
  ite_eq_right (not_le_of_gt h)

/-- Value of `rosenbergPair` at the origin `(0, 0)`. -/
@[simp]
theorem rosenbergPair_zero_zero : rosenbergPair 0 0 = 0 :=
  rfl

/-- Value of `rosenbergPair` along the diagonal `(m, m)`. -/
@[simp]
theorem rosenbergPair_diag (m : ℕ) : rosenbergPair m m = m * m + m :=
  rosenbergPair_of_le (le_refl m)

/-- Unified algebraic identity `rosenbergPair x y = (max x y) ^ 2 + max x y + x - y`. -/
theorem rosenbergPair_eq_max_sq (x y : ℕ) :
    rosenbergPair x y = (max x y) ^ 2 + max x y + x - y := by
  by_cases h : x ≤ y
  · rw [rosenbergPair_of_le h, max_eq_right h, sq]
    omega
  · have hlt : y < x := Nat.lt_of_not_ge h
    rw [rosenbergPair_of_gt hlt, max_eq_left (le_of_lt hlt), sq]
    omega

/-- Lower shell bound `(max x y) ^ 2 ≤ rosenbergPair x y`. -/
theorem max_sq_le_rosenbergPair (x y : ℕ) : (max x y) ^ 2 ≤ rosenbergPair x y := by
  by_cases h : x ≤ y
  · rw [rosenbergPair_of_le h, max_eq_right h, sq]
    omega
  · have hlt : y < x := Nat.lt_of_not_ge h
    rw [rosenbergPair_of_gt hlt, max_eq_left (le_of_lt hlt), sq]
    omega

/-- Upper shell bound `rosenbergPair x y < (max x y + 1) ^ 2`. -/
theorem rosenbergPair_lt_succ_max_sq (x y : ℕ) : rosenbergPair x y < (max x y + 1) ^ 2 := by
  have hsq : ∀ m : ℕ, (m + 1) ^ 2 = m * m + 2 * m + 1 := fun m => by ring
  by_cases h : x ≤ y
  · rw [rosenbergPair_of_le h, max_eq_right h, hsq]
    omega
  · have hlt : y < x := Nat.lt_of_not_ge h
    rw [rosenbergPair_of_gt hlt, max_eq_left (le_of_lt hlt), hsq]
    omega

/-- The integer square root of `rosenbergPair x y` recovers the max-shell index `max x y`. -/
@[simp]
theorem sqrt_rosenbergPair (x y : ℕ) : Nat.sqrt (rosenbergPair x y) = max x y := by
  apply le_antisymm
  · have hlt : rosenbergPair x y < (max x y).succ ^ 2 := by
      simpa only [Nat.succ_eq_add_one] using rosenbergPair_lt_succ_max_sq x y
    exact Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr hlt)
  · apply Nat.le_sqrt.mpr
    simpa only [sq] using max_sq_le_rosenbergPair x y

/-- Explicit inverse of `rosenbergPair`, decoding `n : ℕ` via `m = Nat.sqrt n` and
`r = n - m * m`. -/
@[expose]
def rosenbergUnpair (n : ℕ) : ℕ × ℕ :=
  let m := Nat.sqrt n
  let r := n - m * m
  if r < m then (r, m) else (m, 2 * m - r)

/-- Definitional unfolding of `rosenbergUnpair`. -/
theorem rosenbergUnpair_def (n : ℕ) :
    rosenbergUnpair n =
      let m := Nat.sqrt n
      let r := n - m * m
      if r < m then (r, m) else (m, 2 * m - r) :=
  rfl

/-- Value of `rosenbergUnpair` at `0`. -/
@[simp]
theorem rosenbergUnpair_zero : rosenbergUnpair 0 = (0, 0) :=
  rfl

/-- Left-inverse identity `rosenbergUnpair (rosenbergPair x y) = (x, y)`. -/
@[simp]
theorem rosenbergUnpair_rosenbergPair (x y : ℕ) :
    rosenbergUnpair (rosenbergPair x y) = (x, y) := by
  rw [rosenbergUnpair_def, sqrt_rosenbergPair]
  by_cases h : x ≤ y
  · rw [rosenbergPair_of_le h, max_eq_right h]
    dsimp only
    have hsub : y * y + x - y * y = x := by omega
    rw [hsub]
    split_ifs with hlt
    · rfl
    · have hxy : x = y := by omega
      subst hxy
      exact Prod.ext rfl (by omega)
  · have hlt : y < x := Nat.lt_of_not_ge h
    rw [rosenbergPair_of_gt hlt, max_eq_left (le_of_lt hlt)]
    dsimp only
    have hsub : x * x + x + (x - y) - x * x = x + (x - y) := by omega
    rw [hsub]
    split_ifs with hlt'
    · omega
    · exact Prod.ext rfl (by omega)

/-- Right-inverse identity `rosenbergPair (rosenbergUnpair n).1 (rosenbergUnpair n).2 = n`. -/
@[simp]
theorem rosenbergPair_rosenbergUnpair (n : ℕ) :
    rosenbergPair (rosenbergUnpair n).1 (rosenbergUnpair n).2 = n := by
  rw [rosenbergUnpair_def]
  set m := Nat.sqrt n
  have hm1 : m * m ≤ n := Nat.sqrt_le n
  have hm2 : n < (m + 1) * (m + 1) := Nat.lt_succ_sqrt n
  have hsq : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
  have hr : n - m * m ≤ 2 * m := by omega
  dsimp only
  split_ifs with hlt
  · dsimp only
    rw [rosenbergPair_of_le (le_of_lt hlt)]
    omega
  · dsimp only
    by_cases heq : n - m * m = m
    · have h2m : 2 * m - (n - m * m) = m := by omega
      rw [h2m, rosenbergPair_diag]
      omega
    · have hgt : 2 * m - (n - m * m) < m := by omega
      rw [rosenbergPair_of_gt hgt]
      omega

/-- The max-coordinate of `rosenbergUnpair n` equals `Nat.sqrt n`. -/
@[simp]
theorem max_rosenbergUnpair (n : ℕ) :
    max (rosenbergUnpair n).1 (rosenbergUnpair n).2 = Nat.sqrt n := by
  rw [← sqrt_rosenbergPair (rosenbergUnpair n).1 (rosenbergUnpair n).2,
    rosenbergPair_rosenbergUnpair]

/-- The Rosenberg--Strong max-shell square pairing equivalence `ℕ × ℕ ≃ ℕ`. -/
@[expose]
def rosenbergEquiv : ℕ × ℕ ≃ ℕ where
  toFun p := rosenbergPair p.1 p.2
  invFun := rosenbergUnpair
  left_inv p := rosenbergUnpair_rosenbergPair p.1 p.2
  right_inv := rosenbergPair_rosenbergUnpair

/-- Evaluation of `rosenbergEquiv` in the forward direction. -/
@[simp]
theorem rosenbergEquiv_apply (p : ℕ × ℕ) : rosenbergEquiv p = rosenbergPair p.1 p.2 :=
  rfl

/-- Evaluation of `rosenbergEquiv` in the inverse direction. -/
@[simp]
theorem rosenbergEquiv_symm_apply (n : ℕ) : rosenbergEquiv.symm n = rosenbergUnpair n :=
  rfl

/-- Injectivity of `rosenbergPair` viewed as a map `ℕ × ℕ → ℕ`. -/
theorem rosenbergPair_injective : Function.Injective (fun p : ℕ × ℕ => rosenbergPair p.1 p.2) :=
  rosenbergEquiv.injective

/-- Shell threshold characterization: `rosenbergPair x y < (n + 1) ^ 2` if and only if
`max x y ≤ n`. -/
theorem rosenbergPair_lt_sq_iff (x y n : ℕ) :
    rosenbergPair x y < (n + 1) ^ 2 ↔ max x y ≤ n := by
  constructor
  · intro h
    have hle : (max x y) ^ 2 < (n + 1) ^ 2 := lt_of_le_of_lt (max_sq_le_rosenbergPair x y) h
    have hlt : max x y < n + 1 := by
      by_contra! hge
      exact not_lt_of_ge (Nat.pow_le_pow_left hge 2) hle
    exact Nat.lt_succ_iff.mp hlt
  · intro h
    have hpow : (max x y + 1) ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (Nat.succ_le_succ h) 2
    exact lt_of_lt_of_le (rosenbergPair_lt_succ_max_sq x y) hpow

/-- Inverse shell threshold characterization for `rosenbergUnpair`. -/
theorem max_rosenbergUnpair_le_iff (k n : ℕ) :
    max (rosenbergUnpair k).1 (rosenbergUnpair k).2 ≤ n ↔ k < (n + 1) ^ 2 := by
  rw [← rosenbergPair_lt_sq_iff, rosenbergPair_rosenbergUnpair]

/-- Box bijection: `rosenbergPair` maps the square box `range (n + 1) ×ˢ range (n + 1)`
bijectively onto `range ((n + 1) ^ 2)`. -/
theorem image_rosenbergPair_squareBox (n : ℕ) :
    (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).image (fun p => rosenbergPair p.1 p.2) =
      Finset.range ((n + 1) ^ 2) := by
  ext k
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
    exact (rosenbergPair_lt_sq_iff x y n).mpr (max_le (Nat.lt_succ_iff.mp hx)
      (Nat.lt_succ_iff.mp hy))
  · intro hk
    refine ⟨(rosenbergUnpair k).1, (rosenbergUnpair k).2, ?_, rosenbergPair_rosenbergUnpair k⟩
    have hmax : max (rosenbergUnpair k).1 (rosenbergUnpair k).2 ≤ n :=
      (max_rosenbergUnpair_le_iff k n).mpr hk
    exact ⟨Nat.lt_succ_iff.mpr (le_trans (le_max_left _ _) hmax),
      Nat.lt_succ_iff.mpr (le_trans (le_max_right _ _) hmax)⟩

/-- Inverse box bijection: `rosenbergUnpair` maps `range ((n + 1) ^ 2)` onto the square box
`range (n + 1) ×ˢ range (n + 1)`. -/
theorem image_rosenbergUnpair_range_sq (n : ℕ) :
    (Finset.range ((n + 1) ^ 2)).image rosenbergUnpair =
      Finset.range (n + 1) ×ˢ Finset.range (n + 1) := by
  ext ⟨x, y⟩
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, hEq⟩
    have hmax : max (rosenbergUnpair k).1 (rosenbergUnpair k).2 ≤ n :=
      (max_rosenbergUnpair_le_iff k n).mpr hk
    rw [hEq] at hmax
    exact ⟨Nat.lt_succ_iff.mpr (le_trans (le_max_left _ _) hmax),
      Nat.lt_succ_iff.mpr (le_trans (le_max_right _ _) hmax)⟩
  · rintro ⟨hx, hy⟩
    refine ⟨rosenbergPair x y, ?_, rosenbergUnpair_rosenbergPair x y⟩
    exact (rosenbergPair_lt_sq_iff x y n).mpr
      (max_le (Nat.lt_succ_iff.mp hx) (Nat.lt_succ_iff.mp hy))

/-- Strict max-shell monotonicity: any pair in a strictly smaller max-shell receives a strictly
smaller Rosenberg--Strong code. -/
theorem rosenbergPair_lt_of_max_lt {x₁ y₁ x₂ y₂ : ℕ} (h : max x₁ y₁ < max x₂ y₂) :
    rosenbergPair x₁ y₁ < rosenbergPair x₂ y₂ :=
  calc
    rosenbergPair x₁ y₁ < (max x₁ y₁ + 1) ^ 2 := rosenbergPair_lt_succ_max_sq x₁ y₁
    _ ≤ (max x₂ y₂) ^ 2 := Nat.pow_le_pow_left h 2
    _ ≤ rosenbergPair x₂ y₂ := max_sq_le_rosenbergPair x₂ y₂

/-- Order reflection of max-shells along `rosenbergPair`. -/
theorem max_le_of_rosenbergPair_le {x₁ y₁ x₂ y₂ : ℕ}
    (h : rosenbergPair x₁ y₁ ≤ rosenbergPair x₂ y₂) :
    max x₁ y₁ ≤ max x₂ y₂ := by
  by_contra! hlt
  exact not_lt_of_ge h (rosenbergPair_lt_of_max_lt hlt)

/-- Attainment half of `max(x, y)`-displacement optimality: `rosenbergUnpair` maps the entire
initial segment `Fin ((n + 1) ^ 2)` into the square box `max x y ≤ n`. -/
theorem rosenbergUnpair_box_optimal (n : ℕ) (k : Fin ((n + 1) ^ 2)) :
    max (rosenbergUnpair k.1).1 (rosenbergUnpair k.1).2 ≤ n :=
  (max_rosenbergUnpair_le_iff k.1 n).mpr k.2

/-- Pigeonhole lower bound for `max(x, y)`-displacement optimality: every injection
`g : Fin ((n + 1) ^ 2 + 1) → ℕ × ℕ` must exit the box `max x y ≤ n`. -/
theorem exists_max_gt_of_injective_fin_sq_succ (n : ℕ)
    (g : Fin ((n + 1) ^ 2 + 1) → ℕ × ℕ) (hg : Function.Injective g) :
    ∃ i : Fin ((n + 1) ^ 2 + 1), n < max (g i).1 (g i).2 := by
  by_contra h
  push Not at h
  have hsub : Finset.univ.image g ⊆ Finset.range (n + 1) ×ˢ Finset.range (n + 1) := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    have hi := h i
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin,
    Finset.card_product, Finset.card_range, ← sq] at hcard
  omega

/-- Sequence form of `max(x, y)`-displacement optimality: every injection `g : ℕ → ℕ × ℕ`
exits the box `max x y ≤ n` at some index `k ≤ (n + 1) ^ 2`. -/
theorem exists_max_gt_of_injective_nat (n : ℕ) (g : ℕ → ℕ × ℕ) (hg : Function.Injective g) :
    ∃ k ≤ (n + 1) ^ 2, n < max (g k).1 (g k).2 := by
  have hfin : Function.Injective (fun i : Fin ((n + 1) ^ 2 + 1) => g i.1) :=
    fun _ _ h => Fin.ext (hg h)
  obtain ⟨i, hi⟩ := exists_max_gt_of_injective_fin_sq_succ n (fun i => g i.1) hfin
  exact ⟨i.1, Nat.lt_succ_iff.mp i.2, hi⟩

/-- Unit `ℓ¹` (Manhattan) step within each shell: consecutive codes `n` and `n + 1` sharing the
same square-root shell `Nat.sqrt n = Nat.sqrt (n + 1)` differ by exactly `1` in `ℓ¹` distance. -/
theorem rosenbergUnpair_shell_l1_step {n : ℕ} (h : Nat.sqrt n = Nat.sqrt (n + 1)) :
    (((rosenbergUnpair n).1 : ℤ) - (rosenbergUnpair (n + 1)).1).natAbs +
      (((rosenbergUnpair n).2 : ℤ) - (rosenbergUnpair (n + 1)).2).natAbs = 1 := by
  set m := Nat.sqrt n
  have hm_eq : Nat.sqrt (n + 1) = m := h.symm
  have hm1 : m * m ≤ n := Nat.sqrt_le n
  have hm2 : n + 1 < (m + 1) * (m + 1) := by
    have hlt := Nat.lt_succ_sqrt (n + 1)
    rwa [hm_eq] at hlt
  have hsq : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
  set r := n - m * m
  have hr_succ : n + 1 - m * m = r + 1 := by omega
  have hr_bound : r + 1 ≤ 2 * m := by omega
  rw [rosenbergUnpair_def n, rosenbergUnpair_def (n + 1)]
  dsimp only
  rw [hm_eq]
  change (((if r < m then (r, m) else (m, 2 * m - r)).1 : ℤ) -
        (if n + 1 - m * m < m then (n + 1 - m * m, m)
          else (m, 2 * m - (n + 1 - m * m))).1).natAbs +
      (((if r < m then (r, m) else (m, 2 * m - r)).2 : ℤ) -
        (if n + 1 - m * m < m then (n + 1 - m * m, m)
          else (m, 2 * m - (n + 1 - m * m))).2).natAbs = 1
  rw [hr_succ]
  split_ifs with h1 h2 h3 <;> dsimp only <;> omega

/-- Unit Chebyshev (`ℓ^∞`) step within each shell: consecutive codes `n` and `n + 1` in the same
shell `Nat.sqrt n = Nat.sqrt (n + 1)` have Chebyshev distance `1`. -/
theorem rosenbergUnpair_shell_chebyshev_step {n : ℕ} (h : Nat.sqrt n = Nat.sqrt (n + 1)) :
    max (((rosenbergUnpair n).1 : ℤ) - (rosenbergUnpair (n + 1)).1).natAbs
      (((rosenbergUnpair n).2 : ℤ) - (rosenbergUnpair (n + 1)).2).natAbs = 1 := by
  have hl1 := rosenbergUnpair_shell_l1_step h
  omega

end RosenbergPairing

section BoxDecompositionAndConvergence

/-- The `n`-th incremental shell of the product exhaustion `E₁.prod E₂`, consisting of all pairs
added when passing from the `n`-th box `E₁ n ×ˢ E₂ n` to the `(n + 1)`-th box
`E₁ (n + 1) ×ˢ E₂ (n + 1)`. -/
@[expose]
def boxShell {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E₁ : FinsetExhaustion α) (E₂ : FinsetExhaustion β) (n : ℕ) : Finset (α × β) :=
  (E₁ (n + 1) ×ˢ E₂ (n + 1)) \ (E₁ n ×ˢ E₂ n)

/-- Definitional unfolding of `boxShell`. -/
theorem boxShell_def {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E₁ : FinsetExhaustion α) (E₂ : FinsetExhaustion β) (n : ℕ) :
    boxShell E₁ E₂ n = (E₁ (n + 1) ×ˢ E₂ (n + 1)) \ (E₁ n ×ˢ E₂ n) :=
  rfl

/-- Membership characterization for `boxShell E₁ E₂ n`. -/
@[simp]
theorem mem_boxShell_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E₁ : FinsetExhaustion α) (E₂ : FinsetExhaustion β) (n : ℕ) (p : α × β) :
    p ∈ boxShell E₁ E₂ n ↔
      (p.1 ∈ E₁ (n + 1) ∧ p.2 ∈ E₂ (n + 1)) ∧ ¬ (p.1 ∈ E₁ n ∧ p.2 ∈ E₂ n) := by
  simp only [boxShell_def, Finset.mem_sdiff, Finset.mem_product]

/-- Every shell `boxShell E₁ E₂ n` is contained in the `(n + 1)`-th product box. -/
theorem boxShell_subset_prod_succ {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E₁ : FinsetExhaustion α) (E₂ : FinsetExhaustion β) (n : ℕ) :
    boxShell E₁ E₂ n ⊆ E₁ (n + 1) ×ˢ E₂ (n + 1) :=
  Finset.sdiff_subset

/-- Every box `E₁ m ×ˢ E₂ m` with `m ≤ n` is disjoint from `boxShell E₁ E₂ n`. -/
theorem disjoint_prod_boxShell_of_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E₁ : FinsetExhaustion α) (E₂ : FinsetExhaustion β) {m n : ℕ} (h : m ≤ n) :
    Disjoint (E₁ m ×ˢ E₂ m) (boxShell E₁ E₂ n) := by
  rw [Finset.disjoint_left]
  intro p hp hshell
  have hmn : p ∈ E₁ n ×ˢ E₂ n :=
    Finset.product_subset_product (E₁.mono h) (E₂.mono h) hp
  exact (Finset.mem_sdiff.mp hshell).2 hmn

/-- The base box `E₁ 0 ×ˢ E₂ 0` is disjoint from every incremental shell `boxShell E₁ E₂ n`. -/
theorem disjoint_base_boxShell {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E₁ : FinsetExhaustion α) (E₂ : FinsetExhaustion β) (n : ℕ) :
    Disjoint (E₁ 0 ×ˢ E₂ 0) (boxShell E₁ E₂ n) :=
  disjoint_prod_boxShell_of_le E₁ E₂ (Nat.zero_le n)

/-- Distinct incremental box shells `boxShell E₁ E₂ i` and `boxShell E₁ E₂ j` are disjoint. -/
theorem pairwise_disjoint_boxShell {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E₁ : FinsetExhaustion α) (E₂ : FinsetExhaustion β) :
    Pairwise (Disjoint on boxShell E₁ E₂) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hij.symm)).symm
  exact Disjoint.mono_left (boxShell_subset_prod_succ E₁ E₂ i)
    (disjoint_prod_boxShell_of_le E₁ E₂ (Nat.succ_le_of_lt hlt))

/-- Full product-box decomposition into the base box `E₁ 0 ×ˢ E₂ 0` and the disjoint union of
the first `n` incremental shells `boxShell E₁ E₂ k` (`k < n`). -/
theorem prod_eq_base_union_biUnion_boxShell {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E₁ : FinsetExhaustion α) (E₂ : FinsetExhaustion β) (n : ℕ) :
    E₁ n ×ˢ E₂ n = (E₁ 0 ×ˢ E₂ 0) ∪ (Finset.range n).biUnion (boxShell E₁ E₂) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.biUnion_empty, Finset.union_empty]
  | succ n ih =>
    have hsub : E₁ n ×ˢ E₂ n ⊆ E₁ (n + 1) ×ˢ E₂ (n + 1) :=
      Finset.product_subset_product (E₁.subset_succ n) (E₂.subset_succ n)
    rw [← Finset.union_sdiff_of_subset hsub, ← boxShell_def, ih, Finset.range_add_one,
      Finset.biUnion_insert, Finset.union_assoc, Finset.union_comm (boxShell E₁ E₂ n)]

/-- Additive splitting of a sum over `E₁ n ×ˢ E₂ n` into the base-box sum plus the sum over the
first `n` incremental shells. -/
theorem sum_prod_eq_base_add_sum_boxShell {α β M : Type*} [DecidableEq α] [DecidableEq β]
    [AddCommMonoid M] (E₁ : FinsetExhaustion α) (E₂ : FinsetExhaustion β)
    (f : α × β → M) (n : ℕ) :
    ∑ p ∈ E₁ n ×ˢ E₂ n, f p =
      (∑ p ∈ E₁ 0 ×ˢ E₂ 0, f p) + ∑ k ∈ Finset.range n, ∑ p ∈ boxShell E₁ E₂ k, f p := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
  | succ n ih =>
    have hsub : E₁ n ×ˢ E₂ n ⊆ E₁ (n + 1) ×ˢ E₂ (n + 1) :=
      Finset.product_subset_product (E₁.subset_succ n) (E₂.subset_succ n)
    have hdisj : Disjoint (E₁ n ×ˢ E₂ n) (boxShell E₁ E₂ n) :=
      disjoint_prod_boxShell_of_le E₁ E₂ (le_refl n)
    have hunion : E₁ (n + 1) ×ˢ E₂ (n + 1) = (E₁ n ×ˢ E₂ n) ∪ boxShell E₁ E₂ n :=
      (Finset.union_sdiff_of_subset hsub).symm
    rw [hunion, Finset.sum_union hdisj, ih, Finset.sum_range_succ, add_assoc]

/-- Every element of `α × β` lies either in the base box `E₁ 0 ×ˢ E₂ 0` or in some incremental
shell `boxShell E₁ E₂ n`. -/
theorem exists_mem_base_or_boxShell {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E₁ : FinsetExhaustion α) (E₂ : FinsetExhaustion β) (p : α × β) :
    p ∈ E₁ 0 ×ˢ E₂ 0 ∨ ∃ n : ℕ, p ∈ boxShell E₁ E₂ n := by
  classical
  have hex : ∃ m : ℕ, p ∈ E₁ m ×ˢ E₂ m := (E₁.prod E₂).exists_mem p
  set m := Nat.find hex
  have hm : p ∈ E₁ m ×ˢ E₂ m := Nat.find_spec hex
  cases hm_eq : m with
  | zero =>
    left
    rwa [hm_eq] at hm
  | succ k =>
    right
    refine ⟨k, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
    · rwa [hm_eq] at hm
    · have hlt : k < Nat.find hex := by
        change k < m
        rw [hm_eq]
        exact Nat.lt_succ_self k
      exact Nat.find_min hex hlt

/-- Monotone finite-exhaustion convergence: for any summable family `f : α → G` into a
topological additive commutative monoid, partial sums over `E n` converge to `∑' a, f a`. -/
theorem tendsto_finsetSum_of_summable {α G : Type*} [AddCommMonoid G] [TopologicalSpace G]
    (E : FinsetExhaustion α) {f : α → G} (hf : Summable f) :
    Tendsto (fun n => ∑ a ∈ E n, f a) atTop (𝓝 (∑' a, f a)) :=
  hf.hasSum.comp E.tendsto_atTop

/-- Nonnegative real summability characterization along a `FinsetExhaustion`: a nonnegative real
family `f : α → ℝ` is summable if and only if its exhaustion partial sums are bounded above. -/
theorem summable_iff_bddAbove_finsetSum_of_nonneg {α : Type*}
    (E : FinsetExhaustion α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    Summable f ↔ BddAbove (Set.range fun n => ∑ a ∈ E n, f a) := by
  constructor
  · intro hsum
    refine ⟨∑' a, f a, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hsum.sum_le_tsum (E n) (fun a _ => hf a)
  · rintro ⟨C, hC⟩
    refine summable_of_sum_le (c := C) hf fun u => ?_
    obtain ⟨n, hn⟩ := E.exists_subset u
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hn (fun a _ _ => hf a))
      (hC ⟨n, rfl⟩)

/-- Extended-nonnegative supremum identity along a `FinsetExhaustion`: for any `f : α → ℝ≥0∞`,
`∑' a, f a = ⨆ n, ∑ a ∈ E n, f a`. -/
theorem tsum_eq_iSup_finsetSum_ennreal {α : Type*} (E : FinsetExhaustion α) (f : α → ℝ≥0∞) :
    ∑' a, f a = ⨆ n : ℕ, ∑ a ∈ E n, f a :=
  tsum_eq_iSup_sum' E E.exists_subset

/-- Product-box convergence for summable families `f : α × β → G` along `E₁ n ×ˢ E₂ n`. -/
theorem tendsto_prod_boxSum_of_summable {α β G : Type*} [AddCommMonoid G] [TopologicalSpace G]
    (E₁ : FinsetExhaustion α) (E₂ : FinsetExhaustion β) {f : α × β → G} (hf : Summable f) :
    Tendsto (fun n => ∑ p ∈ E₁ n ×ˢ E₂ n, f p) atTop (𝓝 (∑' p, f p)) :=
  tendsto_finsetSum_of_summable (E₁.prod E₂) hf

/-- Incremental-shell convergence for summable families `f : α × β → G`. -/
theorem tendsto_prod_base_add_boxShellSum_of_summable {α β G : Type*}
    [DecidableEq α] [DecidableEq β] [AddCommMonoid G] [TopologicalSpace G]
    (E₁ : FinsetExhaustion α) (E₂ : FinsetExhaustion β) {f : α × β → G} (hf : Summable f) :
    Tendsto
      (fun n => (∑ p ∈ E₁ 0 ×ˢ E₂ 0, f p) + ∑ k ∈ Finset.range n, ∑ p ∈ boxShell E₁ E₂ k, f p)
      atTop (𝓝 (∑' p, f p)) := by
  simpa only [← sum_prod_eq_base_add_sum_boxShell] using
    tendsto_prod_boxSum_of_summable E₁ E₂ hf

/-- Nonnegative real product summability characterization via boundedness of box partial sums. -/
theorem summable_prod_iff_bddAbove_boxSum_of_nonneg {α β : Type*}
    (E₁ : FinsetExhaustion α) (E₂ : FinsetExhaustion β) {f : α × β → ℝ}
    (hf : ∀ p, 0 ≤ f p) :
    Summable f ↔ BddAbove (Set.range fun n => ∑ p ∈ E₁ n ×ˢ E₂ n, f p) :=
  summable_iff_bddAbove_finsetSum_of_nonneg (E₁.prod E₂) hf

/-- Extended-nonnegative supremum identity for product box sums:
`∑' p, f p = ⨆ n, ∑ p ∈ E₁ n ×ˢ E₂ n, f p`. -/
theorem tsum_prod_eq_iSup_boxSum_ennreal {α β : Type*}
    (E₁ : FinsetExhaustion α) (E₂ : FinsetExhaustion β) (f : α × β → ℝ≥0∞) :
    ∑' p, f p = ⨆ n : ℕ, ∑ p ∈ E₁ n ×ˢ E₂ n, f p :=
  tsum_eq_iSup_finsetSum_ennreal (E₁.prod E₂) f

end BoxDecompositionAndConvergence

section Witnesses

/-- Concrete `FinsetExhaustion ℕ` given by initial segments `n ↦ Finset.range (n + 1)`. -/
@[expose]
def natRangeExhaustion : FinsetExhaustion ℕ where
  toFun n := Finset.range (n + 1)
  subset_succ' n := Finset.range_mono (Nat.le_succ (n + 1))
  exists_mem' k := ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k)⟩

/-- Evaluation of `natRangeExhaustion` at index `n`. -/
@[simp]
theorem natRangeExhaustion_apply (n : ℕ) : natRangeExhaustion n = Finset.range (n + 1) :=
  rfl

/-- Exact shell cardinality `(boxShell natRangeExhaustion natRangeExhaustion n).card = 2 * n + 3`
for the standard square boxes on `ℕ × ℕ`. -/
theorem card_boxShell_natRange (n : ℕ) :
    (boxShell natRangeExhaustion natRangeExhaustion n).card = 2 * n + 3 := by
  have hsub : natRangeExhaustion n ×ˢ natRangeExhaustion n ⊆
      natRangeExhaustion (n + 1) ×ˢ natRangeExhaustion (n + 1) :=
    Finset.product_subset_product (natRangeExhaustion.subset_succ n)
      (natRangeExhaustion.subset_succ n)
  rw [boxShell_def, Finset.card_sdiff_of_subset hsub, Finset.card_product, Finset.card_product,
    natRangeExhaustion_apply, natRangeExhaustion_apply, Finset.card_range, Finset.card_range]
  have h : (n + 1 + 1) * (n + 1 + 1) = (n + 1) * (n + 1) + (2 * n + 3) := by ring
  omega

/-- Concrete non-vacuity witness: explicit Rosenberg--Strong pairing and unpairing table on
shells `0, 1, 2` (codes `0..8`). -/
private theorem witness_rosenbergPair_table :
    rosenbergPair 0 0 = 0 ∧ rosenbergPair 0 1 = 1 ∧ rosenbergPair 1 1 = 2 ∧
      rosenbergPair 1 0 = 3 ∧ rosenbergPair 0 2 = 4 ∧ rosenbergPair 1 2 = 5 ∧
      rosenbergPair 2 2 = 6 ∧ rosenbergPair 2 1 = 7 ∧ rosenbergPair 2 0 = 8 ∧
      rosenbergUnpair 0 = (0, 0) ∧ rosenbergUnpair 3 = (1, 0) ∧
      rosenbergUnpair 6 = (2, 2) ∧ rosenbergUnpair 8 = (2, 0) := by
  have h00 : rosenbergPair 0 0 = 0 := by decide
  have h01 : rosenbergPair 0 1 = 1 := by decide
  have h11 : rosenbergPair 1 1 = 2 := by decide
  have h10 : rosenbergPair 1 0 = 3 := by decide
  have h02 : rosenbergPair 0 2 = 4 := by decide
  have h12 : rosenbergPair 1 2 = 5 := by decide
  have h22 : rosenbergPair 2 2 = 6 := by decide
  have h21 : rosenbergPair 2 1 = 7 := by decide
  have h20 : rosenbergPair 2 0 = 8 := by decide
  refine ⟨h00, h01, h11, h10, h02, h12, h22, h21, h20, rosenbergUnpair_zero, ?_, ?_, ?_⟩
  · rw [← h10, rosenbergUnpair_rosenbergPair]
  · rw [← h22, rosenbergUnpair_rosenbergPair]
  · rw [← h20, rosenbergUnpair_rosenbergPair]

/-- Concrete non-vacuity witness for diagonal predicate extraction on `ℕ` using
`natRangeExhaustion`. -/
private theorem witness_diagonal_parity_extraction :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ a : ℕ, (∀ᶠ k in atTop, (a + φ k) % 2 = 0) ∨ (∀ᶠ k in atTop, ¬ (a + φ k) % 2 = 0) :=
  countable_pred_diagonal_eventuallyConst natRangeExhaustion (fun a k => (a + k) % 2 = 0)

/-- Concrete non-vacuity witness for product-box summation: the geometric kernel
`f (i, j) = (1 / 2) ^ i * (1 / 2) ^ j` on `ℕ × ℕ` is summable with `∑' p, f p = 4` and its
square-box partial sums converge to `4`. -/
private theorem witness_prod_boxSum_geometric :
    let f : ℕ × ℕ → ℝ := fun p => (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2
    Summable f ∧ (∑' p, f p) = 4 ∧
      Tendsto (fun n => ∑ p ∈ natRangeExhaustion n ×ˢ natRangeExhaustion n, f p) atTop (𝓝 4) := by
  intro f
  have hzero_le : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hlt_one : (1 / 2 : ℝ) < 1 := by norm_num
  have hgeom : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ i) :=
    summable_geometric_of_lt_one hzero_le hlt_one
  have htsum_geom : (∑' i : ℕ, (1 / 2 : ℝ) ^ i) = 2 := by
    rw [tsum_geometric_of_lt_one hzero_le hlt_one]
    norm_num
  have hsum_box : ∀ n : ℕ,
      ∑ p ∈ natRangeExhaustion n ×ˢ natRangeExhaustion n, f p =
        (∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ i) *
          (∑ j ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ j) := by
    intro n
    simp only [natRangeExhaustion_apply, f, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
  have hlim_one : Tendsto (fun n => ∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ i) atTop (𝓝 2) := by
    have h0 := hgeom.hasSum.tendsto_sum_nat
    rw [htsum_geom] at h0
    exact h0.comp (tendsto_add_atTop_nat 1)
  have hlim_box :
      Tendsto (fun n => ∑ p ∈ natRangeExhaustion n ×ˢ natRangeExhaustion n, f p) atTop (𝓝 4) := by
    have hmul : Tendsto (fun n => (∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ i) *
        (∑ j ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ j)) atTop (𝓝 (2 * 2)) :=
      hlim_one.mul hlim_one
    norm_num at hmul
    simpa only [← hsum_box] using hmul
  have hnonneg : ∀ p : ℕ × ℕ, 0 ≤ f p := fun p => by positivity
  have hbdd : BddAbove (Set.range fun n => ∑ p ∈ natRangeExhaustion n ×ˢ natRangeExhaustion n,
    f p) := by
    refine ⟨4, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [hsum_box n]
    have hle : ∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ i ≤ 2 :=
      (hgeom.sum_le_tsum (Finset.range (n + 1)) (fun i _ => by positivity)).trans_eq htsum_geom
    have hnn : 0 ≤ ∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ i :=
      Finset.sum_nonneg (fun i _ => by positivity)
    nlinarith
  have hsumm : Summable f :=
    (summable_prod_iff_bddAbove_boxSum_of_nonneg natRangeExhaustion natRangeExhaustion hnonneg).mpr
      hbdd
  have hlim_tsum := tendsto_prod_boxSum_of_summable natRangeExhaustion natRangeExhaustion hsumm
  have htsum_eq : (∑' p, f p) = 4 := tendsto_nhds_unique hlim_tsum hlim_box
  exact ⟨hsumm, htsum_eq, hlim_box⟩

/-- Sharpness witness: dropping cofinality destroys partial-sum convergence to `∑'`. The monotone
non-cofinal family `F n = Finset.range (n + 1) \ {0}` misses `0`, so for `f = 1_{0}` we have
`∑' n, f n = 1` while every partial sum `∑ a ∈ F n, f a` equals `0`. -/
private theorem witness_sharpness_nonCofinal_misses_tsum :
    let F : ℕ → Finset ℕ := fun n => Finset.range (n + 1) \ {0}
    let f : ℕ → ℝ := fun n => if n = 0 then 1 else 0
    (∀ n, F n ⊆ F (n + 1)) ∧ Summable f ∧ (∑' n, f n) = 1 ∧
      (∀ n, ∑ a ∈ F n, f a = 0) ∧
      ¬ Tendsto (fun n => ∑ a ∈ F n, f a) atTop (𝓝 (∑' n, f n)) := by
  intro F f
  have hmono : ∀ n, F n ⊆ F (n + 1) := fun n =>
    Finset.sdiff_subset_sdiff (Finset.range_mono (Nat.le_succ (n + 1))) (subset_refl _)
  have hsumm : Summable f := summable_of_ne_finset_zero (s := {0}) fun n hn => by
    have hne : n ≠ 0 := by simpa only [Finset.mem_singleton] using hn
    exact ite_eq_right hne
  have htsum : (∑' n, f n) = 1 := by
    rw [tsum_eq_single 0]
    · simp only [f, ↓reduceIte]
    · intro b hb
      exact ite_eq_right hb
  have hzero : ∀ n, ∑ a ∈ F n, f a = 0 := fun n => by
    apply Finset.sum_eq_zero
    intro a ha
    have hne : a ≠ 0 := by
      have hnot : a ∉ ({0} : Finset ℕ) := (Finset.mem_sdiff.mp ha).2
      simpa only [Finset.mem_singleton] using hnot
    exact ite_eq_right hne
  refine ⟨hmono, hsumm, htsum, hzero, ?_⟩
  intro hlim
  rw [htsum] at hlim
  have hlim0 : Tendsto (fun n => ∑ a ∈ F n, f a) atTop (𝓝 (0 : ℝ)) := by
    simpa only [hzero] using tendsto_const_nhds
  have hEq : (1 : ℝ) = 0 := tendsto_nhds_unique hlim hlim0
  norm_num at hEq

end Witnesses

end PaperLib.Data.Countable
