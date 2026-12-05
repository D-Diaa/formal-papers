module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import Mathlib.Data.Finsupp.Encodable
import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# Block Sequences, Prefixes, Spans, Tail Order, and Polish Topology

This module develops the foundational linear-algebraic, order-theoretic, and descriptive
set-theoretic infrastructure for block sequences over an arbitrary field `F` and an `F`-vector space
`E` equipped with an `ℕ`-indexed basis `e : Module.Basis ℕ F E`:

1. **Supports (`supp`, `suppMin`, `suppMax`)**: coordinate support `supp e v` in `Finset ℕ`,
   nonemptiness for nonzero vectors, nonzero-scalar invariance, and guarded minimum/maximum support
   indices `suppMin e v hv` and `suppMax e v hv`.
2. **Infinite block sequences (`IsBlockSeq`, `BlockSeq`, `basisSeq`)**: sequences `X : ℕ → E` of
   nonzero vectors with strictly increasing supports (`max (supp (X n)) < min (supp (X (n + 1)))`),
   bundled as `@[ext] structure BlockSeq e` ($E^{[\infty]}$) with `FunLike`, pairwise disjoint
   supports, linear independence (`IsBlockSeq.linearIndependent`), and `basisSeq e`.
3. **Finite block prefixes (`IsBlockList`, `BlockPrefix`)**: finite lists of nonzero vectors with
   strictly increasing supports, bundled as `BlockPrefix e` ($E^{[<\infty]}$) with `empty`,
   `singleton`, `take`, prefix inclusion `IsPrefixOf`, and countability when `[Countable F]`.
4. **Spans and infinite-dimensional extraction (`BlockSeq.submodule`, `BlockSeq.span`,
   `Submodule.exists_blockSeq_span_subset`)**: the nonzero span `X.span = (X.submodule : Set E) \
   {0}`, non-finiteness of `X.submodule`, unique nonempty linear-combination representations
   (`BlockSeq.mem_span_iff_existsUnique`), exact support union (`BlockSeq.supp_sum_eq_biUnion`),
   and extraction of a block sequence inside every non-finitely-generated submodule
   (`Submodule.exists_blockSeq_span_subset`).
5. **Tails and span preorders (`BlockSeq.tailAfter`, `BlockSeq.tailAfterPrefix`, `Preorder`,
   `BlockSeq.leStar`, `BlockPrefix.leSeq`)**: tail sub-sequences $X / n$ and $X / \vec{x}$ with
   `BlockSeq.mem_span_tailAfter_iff`, the span-inclusion preorder $X \le Y$, almost-inclusion
   $X \preceq^* Y$, and finite prefix subordination (`BlockPrefix.leSeq`).
6. **Canonical Polish topology and Borel structure**: the subspace topology on `BlockSeq e` induced
   by `X ↦ (fun n ↦ e.repr (X n))` into `ℕ → (ℕ →₀ F)` with the discrete topology on `ℕ →₀ F`,
   yielding `T2Space`, `BorelSpace`, clopen cylinders (`BlockPrefix.isClopen_cylinder`), cylinder
   neighborhood bases (`BlockSeq.mem_nhds_iff_cylinder`), and under `[Countable F]` countability of
   `E` and `BlockPrefix e`, `SecondCountableTopology`, `PolishSpace`, and `StandardBorelSpace`.
7. **Concrete witnesses**: domain-authentic positive and negative witnesses on `ℕ →₀ ℚ` and
   `ℕ →₀ ZMod 3` via `Finsupp.basisSingleOne`.

## Main declarations

- `LinearAlgebra.supp`, `LinearAlgebra.suppMin`, `LinearAlgebra.suppMax`,
  `LinearAlgebra.supp_nonempty_iff`, `LinearAlgebra.supp_smul`
- `LinearAlgebra.IsBlockSeq`, `LinearAlgebra.IsBlockSeq.lt_of_lt`,
  `LinearAlgebra.IsBlockSeq.pairwise_disjoint_supp`, `LinearAlgebra.IsBlockSeq.le_min_supp`,
  `LinearAlgebra.IsBlockSeq.linearIndependent`
- `LinearAlgebra.BlockSeq`, `LinearAlgebra.BlockSeq.basisSeq`
- `LinearAlgebra.IsBlockList`, `LinearAlgebra.BlockPrefix`, `LinearAlgebra.BlockPrefix.empty`,
  `LinearAlgebra.BlockPrefix.singleton`, `LinearAlgebra.BlockPrefix.take`,
  `LinearAlgebra.BlockSeq.take`, `LinearAlgebra.BlockPrefix.IsPrefixOf`,
  `LinearAlgebra.BlockPrefix.instCountable`
- `LinearAlgebra.BlockSeq.submodule`, `LinearAlgebra.BlockSeq.span`,
  `LinearAlgebra.BlockSeq.not_finite_submodule`,
  `LinearAlgebra.BlockSeq.mem_span_iff_existsUnique`,
  `LinearAlgebra.BlockSeq.supp_sum_eq_biUnion`, `Submodule.exists_blockSeq_span_subset`
- `LinearAlgebra.BlockSeq.tailAfter`, `LinearAlgebra.BlockSeq.tailAfterPrefix`,
  `LinearAlgebra.BlockSeq.mem_span_tailAfter_iff`, `LinearAlgebra.BlockSeq.instPreorder`,
  `LinearAlgebra.BlockSeq.le_iff_forall_mem_span`, `LinearAlgebra.BlockSeq.leStar`,
  `LinearAlgebra.BlockPrefix.leSeq`
- `LinearAlgebra.BlockSeq.instTopologicalSpace`, `LinearAlgebra.BlockSeq.instT2Space`,
  `LinearAlgebra.BlockSeq.instMeasurableSpace`, `LinearAlgebra.BlockSeq.instBorelSpace`,
  `LinearAlgebra.BlockPrefix.cylinder`, `LinearAlgebra.BlockPrefix.isClopen_cylinder`,
  `LinearAlgebra.BlockSeq.mem_nhds_iff_cylinder`, `LinearAlgebra.countable_of_basis`,
  `LinearAlgebra.BlockSeq.instSecondCountableTopology`, `LinearAlgebra.BlockSeq.instPolishSpace`,
  `LinearAlgebra.BlockSeq.instStandardBorelSpace`,
  `LinearAlgebra.BlockSeq.borel_eq_generateFrom_cylinder`
- `LinearAlgebra.exists_blockSeq_rat_witness`,
  `LinearAlgebra.exists_blockSeq_even_submodule_rat_witness`,
  `LinearAlgebra.not_antisymm_le_rat_witness`, `LinearAlgebra.exists_blockSeq_zmod3_witness`,
  `LinearAlgebra.not_isBlockSeq_overlap_zmod3`
-/

@[expose] public section

namespace LinearAlgebra

/-! ### 1. Supports with respect to an `ℕ`-indexed basis -/

section Support

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- The coordinate support of `v : E` with respect to an `ℕ`-indexed basis `e`. -/
def supp (e : Module.Basis ℕ F E) (v : E) : Finset ℕ := (e.repr v).support

lemma supp_def (e : Module.Basis ℕ F E) (v : E) : supp e v = (e.repr v).support := rfl

@[simp, grind =] lemma mem_supp_iff {e : Module.Basis ℕ F E} {v : E} {i : ℕ} :
    i ∈ supp e v ↔ e.repr v i ≠ 0 := Finsupp.mem_support_iff

@[simp, grind =] lemma supp_zero (e : Module.Basis ℕ F E) : supp e 0 = ∅ := by simp [supp]

lemma basis_ne_zero (e : Module.Basis ℕ F E) (n : ℕ) : e n ≠ 0 := fun h ↦ by
  have h1 : (e.repr (e n)) n = 0 := by simp [h]
  simp at h1

@[simp, grind =] lemma supp_basis (e : Module.Basis ℕ F E) (n : ℕ) : supp e (e n) = {n} := by
  simp [supp]

/-- A vector `v : E` has nonempty coordinate support if and only if `v ≠ 0`. -/
@[simp, grind =] lemma supp_nonempty_iff {e : Module.Basis ℕ F E} {v : E} :
    (supp e v).Nonempty ↔ v ≠ 0 := by
  rw [supp, Finsupp.support_nonempty_iff, ne_eq, e.repr.map_eq_zero_iff]

@[simp, grind =] lemma supp_eq_empty_iff {e : Module.Basis ℕ F E} {v : E} :
    supp e v = ∅ ↔ v = 0 := by
  rw [← Finset.not_nonempty_iff_eq_empty, supp_nonempty_iff, not_not]

/-- Scaling by a nonzero scalar preserves the coordinate support `supp e v`. -/
@[simp, grind =] lemma supp_smul (e : Module.Basis ℕ F E) {c : F} (hc : c ≠ 0) (v : E) :
    supp e (c • v) = supp e v := by
  rw [supp, map_smul, Finsupp.support_smul_eq hc, supp]

@[simp, grind =] lemma supp_neg (e : Module.Basis ℕ F E) (v : E) : supp e (-v) = supp e v := by
  rw [← neg_one_smul F v, supp_smul e (neg_ne_zero.mpr one_ne_zero)]

lemma supp_add_subset (e : Module.Basis ℕ F E) (u v : E) :
    supp e (u + v) ⊆ supp e u ∪ supp e v := by
  simpa [supp, map_add] using Finsupp.support_add

lemma supp_sum_subset (e : Module.Basis ℕ F E) {ι : Type*} (s : Finset ι) (f : ι → E) :
    supp e (∑ i ∈ s, f i) ⊆ s.biUnion (fun i ↦ supp e (f i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.biUnion_insert]
    exact (supp_add_subset e (f i) _).trans
      (Finset.union_subset Finset.subset_union_left (ih.trans Finset.subset_union_right))

/-- Minimum coordinate index in the support of a nonzero vector `v : E`. -/
def suppMin (e : Module.Basis ℕ F E) (v : E) (hv : v ≠ 0) : ℕ :=
  (supp e v).min' (supp_nonempty_iff.mpr hv)

lemma suppMin_def (e : Module.Basis ℕ F E) (v : E) (hv : v ≠ 0) :
    suppMin e v hv = (supp e v).min' (supp_nonempty_iff.mpr hv) := rfl

@[grind .] lemma suppMin_mem (e : Module.Basis ℕ F E) {v : E} (hv : v ≠ 0) :
    suppMin e v hv ∈ supp e v := Finset.min'_mem _ _

lemma suppMin_le (e : Module.Basis ℕ F E) {v : E} (hv : v ≠ 0) {i : ℕ} (hi : i ∈ supp e v) :
    suppMin e v hv ≤ i := Finset.min'_le _ _ hi

lemma lt_suppMin_iff (e : Module.Basis ℕ F E) {v : E} (hv : v ≠ 0) {n : ℕ} :
    n < suppMin e v hv ↔ ∀ i ∈ supp e v, n < i := Finset.lt_min'_iff _ _

@[simp, grind =] lemma suppMin_smul (e : Module.Basis ℕ F E) {c : F} (hc : c ≠ 0) {v : E}
    (hv : v ≠ 0) (hcv : c • v ≠ 0 := smul_ne_zero hc hv) :
    suppMin e (c • v) hcv = suppMin e v hv := by simp only [suppMin, supp_smul e hc]

@[simp, grind =] lemma suppMin_basis (e : Module.Basis ℕ F E) (n : ℕ) :
    suppMin e (e n) (basis_ne_zero e n) = n := by simp [suppMin]

/-- Maximum coordinate index in the support of a nonzero vector `v : E`. -/
def suppMax (e : Module.Basis ℕ F E) (v : E) (hv : v ≠ 0) : ℕ :=
  (supp e v).max' (supp_nonempty_iff.mpr hv)

lemma suppMax_def (e : Module.Basis ℕ F E) (v : E) (hv : v ≠ 0) :
    suppMax e v hv = (supp e v).max' (supp_nonempty_iff.mpr hv) := rfl

@[grind .] lemma suppMax_mem (e : Module.Basis ℕ F E) {v : E} (hv : v ≠ 0) :
    suppMax e v hv ∈ supp e v := Finset.max'_mem _ _

lemma le_suppMax (e : Module.Basis ℕ F E) {v : E} (hv : v ≠ 0) {i : ℕ} (hi : i ∈ supp e v) :
    i ≤ suppMax e v hv := Finset.le_max' _ _ hi

lemma suppMax_lt_iff (e : Module.Basis ℕ F E) {v : E} (hv : v ≠ 0) {n : ℕ} :
    suppMax e v hv < n ↔ ∀ i ∈ supp e v, i < n := Finset.max'_lt_iff _ _

lemma suppMin_le_suppMax (e : Module.Basis ℕ F E) {v : E} (hv : v ≠ 0) :
    suppMin e v hv ≤ suppMax e v hv := suppMin_le e hv (suppMax_mem e hv)

lemma suppMax_lt_suppMin_iff (e : Module.Basis ℕ F E) {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    suppMax e u hu < suppMin e v hv ↔ ∀ a ∈ supp e u, ∀ b ∈ supp e v, a < b := by
  simp only [lt_suppMin_iff, suppMax_lt_iff]
  exact ⟨fun h a ha b hb ↦ h b hb a ha, fun h b hb a ha ↦ h a ha b hb⟩

@[simp, grind =] lemma suppMax_smul (e : Module.Basis ℕ F E) {c : F} (hc : c ≠ 0) {v : E}
    (hv : v ≠ 0) (hcv : c • v ≠ 0 := smul_ne_zero hc hv) :
    suppMax e (c • v) hcv = suppMax e v hv := by simp only [suppMax, supp_smul e hc]

@[simp, grind =] lemma suppMax_basis (e : Module.Basis ℕ F E) (n : ℕ) :
    suppMax e (e n) (basis_ne_zero e n) = n := by simp [suppMax]

end Support

/-! ### 2. Infinite block sequences `IsBlockSeq` and `BlockSeq` -/

section InfiniteBlockSeq

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- A sequence `X : ℕ → E` is a *block sequence* with respect to `e : Module.Basis ℕ F E` if every
entry `X n` is nonzero and `max (supp e (X n)) < min (supp e (X (n + 1)))` for all `n`. -/
def IsBlockSeq (e : Module.Basis ℕ F E) (X : ℕ → E) : Prop :=
  (∀ n : ℕ, X n ≠ 0) ∧ ∀ n : ℕ, ∀ a ∈ supp e (X n), ∀ b ∈ supp e (X (n + 1)), a < b

lemma isBlockSeq_def (e : Module.Basis ℕ F E) (X : ℕ → E) : IsBlockSeq e X =
    ((∀ n : ℕ, X n ≠ 0) ∧ ∀ n : ℕ, ∀ a ∈ supp e (X n), ∀ b ∈ supp e (X (n + 1)), a < b) := rfl

@[simp, grind =] lemma isBlockSeq_iff {e : Module.Basis ℕ F E} {X : ℕ → E} : IsBlockSeq e X ↔
    ((∀ n : ℕ, X n ≠ 0) ∧ ∀ n : ℕ, ∀ a ∈ supp e (X n), ∀ b ∈ supp e (X (n + 1)), a < b) := Iff.rfl

lemma isBlockSeq_iff_suppMax_lt_suppMin {e : Module.Basis ℕ F E} {X : ℕ → E} :
    IsBlockSeq e X ↔
      ∃ h : ∀ n : ℕ, X n ≠ 0,
        ∀ n : ℕ, suppMax e (X n) (h n) < suppMin e (X (n + 1)) (h (n + 1)) :=
  ⟨fun h ↦ ⟨h.1, fun n ↦ (suppMax_lt_suppMin_iff e (h.1 n) (h.1 (n + 1))).mpr (h.2 n)⟩,
   fun ⟨h1, h2⟩ ↦ ⟨h1, fun n ↦ (suppMax_lt_suppMin_iff e (h1 n) (h1 (n + 1))).mp (h2 n)⟩⟩

lemma IsBlockSeq.ne_zero {e : Module.Basis ℕ F E} {X : ℕ → E} (hX : IsBlockSeq e X) (n : ℕ) :
    X n ≠ 0 := hX.1 n

lemma IsBlockSeq.supp_nonempty {e : Module.Basis ℕ F E} {X : ℕ → E} (hX : IsBlockSeq e X)
    (n : ℕ) : (supp e (X n)).Nonempty := supp_nonempty_iff.mpr (hX.ne_zero n)

/-- Strict support separation propagates to arbitrary indices `m < n`. -/
theorem IsBlockSeq.lt_of_lt {e : Module.Basis ℕ F E} {X : ℕ → E} (hX : IsBlockSeq e X)
    {m n : ℕ} (hmn : m < n) {a b : ℕ} (ha : a ∈ supp e (X m)) (hb : b ∈ supp e (X n)) :
    a < b := by
  induction n generalizing b with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hmn) with hlt | rfl
    · obtain ⟨c, hc⟩ := hX.supp_nonempty k
      exact (ih hlt hc).trans (hX.2 k c hc b hb)
    · exact hX.2 m a ha b hb

/-- The supports of entries of a block sequence are pairwise disjoint. -/
theorem IsBlockSeq.pairwise_disjoint_supp {e : Module.Basis ℕ F E} {X : ℕ → E}
    (hX : IsBlockSeq e X) :
    Pairwise (fun m n : ℕ ↦ Disjoint (supp e (X m)) (supp e (X n))) := by
  intro m n hmn
  rw [Finset.disjoint_left]
  intro a ham han
  rcases hmn.lt_or_gt with hlt | hlt
  · exact (hX.lt_of_lt hlt ham han).ne rfl
  · exact (hX.lt_of_lt hlt han ham).ne rfl

/-- Every coordinate in `supp e (X n)` is at least `n`. -/
theorem IsBlockSeq.le_min_supp {e : Module.Basis ℕ F E} {X : ℕ → E} (hX : IsBlockSeq e X)
    (n : ℕ) : ∀ a ∈ supp e (X n), n ≤ a := by
  induction n with
  | zero => intro _ _; exact Nat.zero_le _
  | succ n ih =>
    intro a ha
    obtain ⟨b, hb⟩ := hX.supp_nonempty n
    exact Nat.succ_le_of_lt ((ih b hb).trans_lt (hX.2 n b hb a ha))

/-- Every block sequence is `F`-linearly independent. -/
theorem IsBlockSeq.linearIndependent {e : Module.Basis ℕ F E} {X : ℕ → E}
    (hX : IsBlockSeq e X) : LinearIndependent F X := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  obtain ⟨a, ha⟩ := hX.supp_nonempty i
  have hrepr := congrArg (fun v : E ↦ e.repr v a) hc
  simp only [map_sum, map_smul, map_zero, Finsupp.coe_zero, Pi.zero_apply,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul] at hrepr
  have hterm : ∑ j ∈ s, c j * e.repr (X j) a = c i * e.repr (X i) a := by
    refine Finset.sum_eq_single_of_mem i hi fun j _ hji ↦ ?_
    have haj : a ∉ supp e (X j) :=
      Finset.disjoint_right.mp (hX.pairwise_disjoint_supp hji) ha
    simp only [mem_supp_iff, not_not] at haj
    simp [haj]
  rw [hterm] at hrepr
  exact (mul_eq_zero.mp hrepr).resolve_right (mem_supp_iff.mp ha)

lemma IsBlockSeq.comp_strictMono {e : Module.Basis ℕ F E} {X : ℕ → E} (hX : IsBlockSeq e X)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : IsBlockSeq e (X ∘ φ) :=
  ⟨fun n ↦ hX.ne_zero (φ n), fun n _ ha _ hb ↦ hX.lt_of_lt (hφ (Nat.lt_succ_self n)) ha hb⟩

lemma isBlockSeq_basis (e : Module.Basis ℕ F E) : IsBlockSeq e e :=
  ⟨basis_ne_zero e, fun n a ha b hb ↦ by
    simp only [supp_basis, Finset.mem_singleton] at ha hb; omega⟩

/-- The space `E^[∞]` of infinite block sequences with respect to an `ℕ`-indexed basis `e`. -/
@[ext]
structure BlockSeq (e : Module.Basis ℕ F E) where
  /-- The underlying sequence of vectors `ℕ → E`. -/
  toFun : ℕ → E
  /-- Proof that `toFun` is a block sequence with respect to `e`. -/
  isBlockSeq' : IsBlockSeq e toFun

namespace BlockSeq

variable {e : Module.Basis ℕ F E}

/-- `FunLike` coercion identifying `X : BlockSeq e` with its sequence `ℕ → E`. -/
instance instFunLike : FunLike (BlockSeq e) ℕ E where
  coe := BlockSeq.toFun
  coe_injective _ _ h := by cases ‹BlockSeq e›; cases ‹BlockSeq e›; congr

@[simp, grind =] lemma coe_mk (f : ℕ → E) (hf : IsBlockSeq e f) :
    ((mk f hf : BlockSeq e) : ℕ → E) = f := rfl

@[simp, grind =] lemma toFun_eq_coe (X : BlockSeq e) : X.toFun = X := rfl

lemma isBlockSeq (X : BlockSeq e) : IsBlockSeq e X := X.isBlockSeq'

lemma ne_zero (X : BlockSeq e) (n : ℕ) : X n ≠ 0 := X.isBlockSeq.ne_zero n

lemma supp_nonempty (X : BlockSeq e) (n : ℕ) : (supp e (X n)).Nonempty :=
  X.isBlockSeq.supp_nonempty n

lemma lt_of_lt (X : BlockSeq e) {m n : ℕ} (hmn : m < n) {a b : ℕ}
    (ha : a ∈ supp e (X m)) (hb : b ∈ supp e (X n)) : a < b := X.isBlockSeq.lt_of_lt hmn ha hb

lemma pairwise_disjoint_supp (X : BlockSeq e) :
    Pairwise (fun m n : ℕ ↦ Disjoint (supp e (X m)) (supp e (X n))) :=
  X.isBlockSeq.pairwise_disjoint_supp

lemma le_min_supp (X : BlockSeq e) (n : ℕ) : ∀ a ∈ supp e (X n), n ≤ a :=
  X.isBlockSeq.le_min_supp n

lemma linearIndependent (X : BlockSeq e) : LinearIndependent F X :=
  X.isBlockSeq.linearIndependent

lemma injective (X : BlockSeq e) : Function.Injective X := X.linearIndependent.injective

/-- The canonical block sequence `n ↦ e n` formed by the basis vectors themselves. -/
noncomputable def basisSeq (e : Module.Basis ℕ F E) : BlockSeq e := ⟨e, isBlockSeq_basis e⟩

lemma basisSeq_def (e : Module.Basis ℕ F E) : basisSeq e = ⟨e, isBlockSeq_basis e⟩ := rfl

@[simp, grind =] lemma basisSeq_apply (e : Module.Basis ℕ F E) (n : ℕ) : basisSeq e n = e n := rfl

/-- Reindexing a block sequence along a strictly increasing map `φ : ℕ → ℕ`. -/
def compStrictMono (X : BlockSeq e) {φ : ℕ → ℕ} (hφ : StrictMono φ) : BlockSeq e :=
  ⟨X ∘ φ, X.isBlockSeq.comp_strictMono hφ⟩

lemma compStrictMono_def (X : BlockSeq e) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    X.compStrictMono hφ = ⟨X ∘ φ, X.isBlockSeq.comp_strictMono hφ⟩ := rfl

@[simp, grind =] lemma compStrictMono_apply (X : BlockSeq e) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (n : ℕ) : X.compStrictMono hφ n = X (φ n) := rfl

/-- Default inhabitant of `BlockSeq e` given by `basisSeq e`. -/
noncomputable instance instInhabited : Inhabited (BlockSeq e) := ⟨basisSeq e⟩

/-- `BlockSeq e` is nontrivial, witnessed by `basisSeq e` and `n ↦ e (n + 1)`. -/
instance instNontrivial : Nontrivial (BlockSeq e) :=
  ⟨⟨basisSeq e, (basisSeq e).compStrictMono (strictMono_id.add_const 1), fun h ↦
    Nat.zero_ne_one (e.injective (DFunLike.congr_fun h 0))⟩⟩

end BlockSeq

end InfiniteBlockSeq

/-! ### 3. Finite block lists and prefixes `IsBlockList` and `BlockPrefix` -/

section FiniteBlockPrefix

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- A finite list `l : List E` is a *finite block list* with respect to `e : Module.Basis ℕ F E` if
all its elements are nonzero and `max (supp e l[i]) < min (supp e l[i + 1])` for all
`i + 1 < l.length`. -/
def IsBlockList (e : Module.Basis ℕ F E) (l : List E) : Prop :=
  (∀ v ∈ l, v ≠ 0) ∧
    ∀ i (hi : i + 1 < l.length), ∀ a ∈ supp e l[i], ∀ b ∈ supp e l[i + 1], a < b

lemma isBlockList_def (e : Module.Basis ℕ F E) (l : List E) : IsBlockList e l =
    ((∀ v ∈ l, v ≠ 0) ∧
      ∀ i (hi : i + 1 < l.length), ∀ a ∈ supp e l[i], ∀ b ∈ supp e l[i + 1], a < b) := rfl

@[simp, grind =] lemma isBlockList_iff {e : Module.Basis ℕ F E} {l : List E} : IsBlockList e l ↔
    ((∀ v ∈ l, v ≠ 0) ∧
      ∀ i (hi : i + 1 < l.length), ∀ a ∈ supp e l[i], ∀ b ∈ supp e l[i + 1], a < b) := Iff.rfl

@[grind .] lemma isBlockList_nil (e : Module.Basis ℕ F E) : IsBlockList e [] :=
  ⟨fun _ h ↦ by simp at h, fun _ hi ↦ by simp at hi⟩

@[grind =] lemma isBlockList_singleton (e : Module.Basis ℕ F E) {v : E} :
    IsBlockList e [v] ↔ v ≠ 0 := by
  simp only [isBlockList_iff, List.mem_singleton, forall_eq, List.length_singleton]
  exact ⟨fun h ↦ h.1, fun hv ↦ ⟨hv, fun i hi ↦ by omega⟩⟩

lemma IsBlockList.ne_zero_of_mem {e : Module.Basis ℕ F E} {l : List E} (hl : IsBlockList e l)
    {v : E} (hv : v ∈ l) : v ≠ 0 := hl.1 v hv

lemma IsBlockList.ne_zero_get {e : Module.Basis ℕ F E} {l : List E} (hl : IsBlockList e l)
    {i : ℕ} (hi : i < l.length) : l[i] ≠ 0 := hl.ne_zero_of_mem (List.getElem_mem hi)

lemma IsBlockList.supp_nonempty_get {e : Module.Basis ℕ F E} {l : List E} (hl : IsBlockList e l)
    {i : ℕ} (hi : i < l.length) : (supp e l[i]).Nonempty :=
  supp_nonempty_iff.mpr (hl.ne_zero_get hi)

private lemma IsBlockList.lt_of_add {e : Module.Basis ℕ F E} {l : List E} (hl : IsBlockList e l)
    (i : ℕ) : ∀ d : ℕ, ∀ (_ : i + d + 1 < l.length) {a b : ℕ},
      a ∈ supp e l[i] → b ∈ supp e l[i + d + 1] → a < b
  | 0, hd, a, b, ha, hb => hl.2 i hd a ha b hb
  | d + 1, hd, a, b, ha, hb => by
    have hk : i + d + 1 < l.length := by omega
    obtain ⟨c, hc⟩ := hl.supp_nonempty_get hk
    exact (hl.lt_of_add i d hk ha hc).trans (hl.2 (i + d + 1) hd c hc b hb)

lemma IsBlockList.lt_of_lt {e : Module.Basis ℕ F E} {l : List E} (hl : IsBlockList e l)
    {i j : ℕ} (hij : i < j) (hj : j < l.length)
    {a b : ℕ} (ha : a ∈ supp e l[i]) (hb : b ∈ supp e l[j]) : a < b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  exact hl.lt_of_add i d hj ha hb

lemma IsBlockList.take {e : Module.Basis ℕ F E} {l : List E} (hl : IsBlockList e l) (k : ℕ) :
    IsBlockList e (l.take k) := by
  refine ⟨fun v hv ↦ hl.ne_zero_of_mem (List.mem_of_mem_take hv), fun i hi a ha b hb ↦ ?_⟩
  rw [List.length_take] at hi
  have hi1 : i + 1 < l.length := hi.trans_le (Nat.min_le_right _ _)
  simp only [List.getElem_take] at ha hb
  exact hl.2 i hi1 a ha b hb

lemma isBlockList_ofFn_of_isBlockSeq {e : Module.Basis ℕ F E} {X : ℕ → E}
    (hX : IsBlockSeq e X) (k : ℕ) : IsBlockList e (List.ofFn fun i : Fin k ↦ X i) := by
  refine ⟨fun v hv ↦ ?_, fun i hi a ha b hb ↦ ?_⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv; exact hX.ne_zero j
  · simp only [List.length_ofFn, List.getElem_ofFn] at hi ha hb; exact hX.2 i a ha b hb

/-- The space `E^[<∞]` of finite block sequences (block prefixes) with respect to `e`. -/
@[ext]
structure BlockPrefix (e : Module.Basis ℕ F E) where
  /-- The underlying list of nonzero vectors. -/
  toList : List E
  /-- Proof that `toList` is a finite block list with respect to `e`. -/
  isBlockList' : IsBlockList e toList

namespace BlockPrefix

variable {e : Module.Basis ℕ F E}

lemma toList_injective : Function.Injective (BlockPrefix.toList (e := e)) :=
  fun _ _ h ↦ BlockPrefix.ext h

/-- Length of a finite block prefix. -/
def length (x : BlockPrefix e) : ℕ := x.toList.length

lemma length_def (x : BlockPrefix e) : x.length = x.toList.length := rfl

lemma isBlockList (x : BlockPrefix e) : IsBlockList e x.toList := x.isBlockList'

lemma ne_zero_of_mem (x : BlockPrefix e) {v : E} (hv : v ∈ x.toList) : v ≠ 0 :=
  x.isBlockList.ne_zero_of_mem hv

/-- The empty block prefix `[]` in `BlockPrefix e`. -/
def empty (e : Module.Basis ℕ F E) : BlockPrefix e := ⟨[], isBlockList_nil e⟩

lemma empty_def (e : Module.Basis ℕ F E) : empty e = ⟨[], isBlockList_nil e⟩ := rfl

@[simp, grind =] lemma toList_empty (e : Module.Basis ℕ F E) : (empty e).toList = [] := rfl

@[simp, grind =] lemma length_empty (e : Module.Basis ℕ F E) : (empty e).length = 0 := rfl

/-- Default inhabitant of `BlockPrefix e` given by `BlockPrefix.empty e`. -/
instance instInhabited : Inhabited (BlockPrefix e) := ⟨empty e⟩

/-- The singleton block prefix `[v]` associated to a nonzero vector `v ≠ 0`. -/
def singleton (e : Module.Basis ℕ F E) (v : E) (hv : v ≠ 0) : BlockPrefix e :=
  ⟨[v], (isBlockList_singleton e).mpr hv⟩

lemma singleton_def (e : Module.Basis ℕ F E) (v : E) (hv : v ≠ 0) :
    singleton e v hv = ⟨[v], (isBlockList_singleton e).mpr hv⟩ := rfl

@[simp, grind =] lemma toList_singleton (e : Module.Basis ℕ F E) (v : E) (hv : v ≠ 0) :
    (singleton e v hv).toList = [v] := rfl

@[simp, grind =] lemma length_singleton (e : Module.Basis ℕ F E) (v : E) (hv : v ≠ 0) :
    (singleton e v hv).length = 1 := rfl

/-- Truncation of a finite block prefix `x` to its first `k` entries. -/
def take (x : BlockPrefix e) (k : ℕ) : BlockPrefix e :=
  ⟨x.toList.take k, x.isBlockList.take k⟩

lemma take_def (x : BlockPrefix e) (k : ℕ) :
    x.take k = ⟨x.toList.take k, x.isBlockList.take k⟩ := rfl

@[simp, grind =] lemma toList_take (x : BlockPrefix e) (k : ℕ) :
    (x.take k).toList = x.toList.take k := rfl

@[simp, grind =] lemma length_take (x : BlockPrefix e) (k : ℕ) :
    (x.take k).length = min k x.length := List.length_take

/-- Combined coordinate support `⋃ v ∈ x.toList, supp e v` of a finite block prefix `x`. -/
def supp (x : BlockPrefix e) : Finset ℕ :=
  x.toList.foldr (fun v s ↦ LinearAlgebra.supp e v ∪ s) ∅

lemma supp_def (x : BlockPrefix e) :
    x.supp = x.toList.foldr (fun v s ↦ LinearAlgebra.supp e v ∪ s) ∅ := rfl

@[simp, grind =]
lemma mem_supp_iff {x : BlockPrefix e} {i : ℕ} :
    i ∈ x.supp ↔ ∃ v ∈ x.toList, i ∈ LinearAlgebra.supp e v := by
  rw [supp]
  induction x.toList with
  | nil => simp
  | cons v l ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons]
    exact ⟨fun h ↦ h.elim (fun h ↦ ⟨v, Or.inl rfl, h⟩)
      (fun h ↦ let ⟨w, hw, hwi⟩ := ih.mp h; ⟨w, Or.inr hw, hwi⟩),
      fun ⟨w, hw, hwi⟩ ↦ hw.elim (fun h ↦ Or.inl (h ▸ hwi)) (fun h ↦ Or.inr (ih.mpr ⟨w, h, hwi⟩))⟩

@[simp, grind =] lemma supp_empty (e : Module.Basis ℕ F E) : (empty e).supp = ∅ := rfl

@[simp, grind =] lemma supp_singleton (e : Module.Basis ℕ F E) (v : E) (hv : v ≠ 0) :
    (singleton e v hv).supp = LinearAlgebra.supp e v := by simp [supp]

@[simp, grind =]
lemma supp_nonempty_iff {x : BlockPrefix e} : x.supp.Nonempty ↔ x.toList ≠ [] := by
  constructor
  · rintro ⟨i, hi⟩ hnil
    rw [mem_supp_iff, hnil] at hi
    obtain ⟨v, hv, _⟩ := hi
    simp at hv
  · intro hne
    obtain ⟨v, l, hvl⟩ := List.exists_cons_of_ne_nil hne
    have hv0 : v ≠ 0 := x.ne_zero_of_mem (hvl ▸ List.mem_cons_self)
    obtain ⟨i, hi⟩ := (LinearAlgebra.supp_nonempty_iff (e := e)).mpr hv0
    exact ⟨i, mem_supp_iff.mpr ⟨v, hvl ▸ List.mem_cons_self, hi⟩⟩

/-- Initial-segment relation `x⃗ ⊑ X` expressing that `x` is a finite prefix of `X`. -/
def IsPrefixOf (x : BlockPrefix e) (X : BlockSeq e) : Prop :=
  ∀ i : Fin x.length, X i = x.toList[i]

lemma isPrefixOf_def (x : BlockPrefix e) (X : BlockSeq e) :
    x.IsPrefixOf X = ∀ i : Fin x.length, X i = x.toList[i] := rfl

@[simp, grind =] lemma isPrefixOf_iff {x : BlockPrefix e} {X : BlockSeq e} :
    x.IsPrefixOf X ↔ ∀ i : Fin x.length, X i = x.toList[i] := Iff.rfl

@[grind .] lemma empty_isPrefixOf (X : BlockSeq e) : (empty e).IsPrefixOf X :=
  fun i ↦ Fin.elim0 i

@[grind =] lemma singleton_isPrefixOf_iff (v : E) (hv : v ≠ 0) (X : BlockSeq e) :
    (singleton e v hv).IsPrefixOf X ↔ X 0 = v := by simp [isPrefixOf_iff]

lemma IsPrefixOf.eq_get {x : BlockPrefix e} {X : BlockSeq e} (h : x.IsPrefixOf X)
    (i : Fin x.length) : X i = x.toList[i] := h i

end BlockPrefix

namespace BlockSeq

variable {e : Module.Basis ℕ F E}

/-- The finite initial segment `X ↾ k : BlockPrefix e` of length `k` of a block sequence `X`. -/
def take (X : BlockSeq e) (k : ℕ) : BlockPrefix e :=
  ⟨List.ofFn (fun i : Fin k ↦ X i), isBlockList_ofFn_of_isBlockSeq X.isBlockSeq k⟩

lemma take_def (X : BlockSeq e) (k : ℕ) : X.take k =
    ⟨List.ofFn (fun i : Fin k ↦ X i), isBlockList_ofFn_of_isBlockSeq X.isBlockSeq k⟩ := rfl

@[simp, grind =] lemma toList_take (X : BlockSeq e) (k : ℕ) :
    (X.take k).toList = List.ofFn (fun i : Fin k ↦ X i) := rfl

@[simp, grind =] lemma length_take (X : BlockSeq e) (k : ℕ) : (X.take k).length = k :=
  List.length_ofFn

@[simp, grind =] lemma take_zero (X : BlockSeq e) : X.take 0 = BlockPrefix.empty e := by
  ext; simp

@[grind .] lemma take_isPrefixOf (X : BlockSeq e) (k : ℕ) : (X.take k).IsPrefixOf X :=
  fun i ↦ by simp

end BlockSeq

lemma BlockPrefix.isPrefixOf_iff_take_eq {e : Module.Basis ℕ F E} {x : BlockPrefix e}
    {X : BlockSeq e} : x.IsPrefixOf X ↔ X.take x.length = x := by
  constructor
  · intro h
    refine BlockPrefix.ext (List.ext_getElem (by simp [BlockPrefix.length_def]) fun i hi _ ↦ ?_)
    have hi' : i < x.length := by simpa [BlockSeq.length_take] using hi
    simpa [BlockSeq.toList_take] using h ⟨i, hi'⟩
  · intro h i
    have hq := congrArg (fun p : BlockPrefix e ↦ p.toList[i.1]?) h
    have hq' := by simpa [List.getElem?_eq_getElem i.isLt, BlockPrefix.length_def] using hq
    exact hq'.2

/-- Under `[Countable F]`, an `F`-vector space with an `ℕ`-indexed basis `e` is countable. -/
theorem countable_of_basis [Countable F] (e : Module.Basis ℕ F E) : Countable E :=
  e.repr.toEquiv.countable_iff.mpr inferInstance

/-- Under `[Countable F]`, the space `BlockPrefix e` of finite block sequences is countable. -/
instance BlockPrefix.instCountable [Countable F] {e : Module.Basis ℕ F E} :
    Countable (BlockPrefix e) := by
  have : Countable E := countable_of_basis e
  exact BlockPrefix.toList_injective.countable

end FiniteBlockPrefix

/-! ### 4. Spans, uniqueness, and block-sequence extraction -/

section SpansAndExtraction

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

namespace BlockSeq

variable {e : Module.Basis ℕ F E}

/-- The `F`-linear subspace spanned by the entries of a block sequence `X : BlockSeq e`. -/
def submodule (X : BlockSeq e) : Submodule F E := Submodule.span F (Set.range X)

lemma submodule_def (X : BlockSeq e) : X.submodule = Submodule.span F (Set.range X) := rfl

@[simp, grind =] lemma mem_submodule_iff {X : BlockSeq e} {v : E} :
    v ∈ X.submodule ↔ v ∈ Submodule.span F (Set.range X) := Iff.rfl

lemma apply_mem_submodule (X : BlockSeq e) (n : ℕ) : X n ∈ X.submodule :=
  Submodule.subset_span (Set.mem_range_self n)

/-- The nonzero span `⟨X⟩ = X.submodule \ {0}` of a block sequence `X : BlockSeq e`. -/
def span (X : BlockSeq e) : Set E := (X.submodule : Set E) \ {0}

lemma span_def (X : BlockSeq e) : X.span = (X.submodule : Set E) \ {0} := rfl

@[simp, grind =] lemma mem_span_iff {X : BlockSeq e} {v : E} :
    v ∈ X.span ↔ v ∈ X.submodule ∧ v ≠ 0 := Iff.rfl

lemma apply_mem_span (X : BlockSeq e) (n : ℕ) : X n ∈ X.span :=
  ⟨X.apply_mem_submodule n, X.ne_zero n⟩

lemma zero_notMem_span (X : BlockSeq e) : (0 : E) ∉ X.span := fun h ↦ h.2 rfl

lemma smul_mem_span {X : BlockSeq e} {c : F} (hc : c ≠ 0) {v : E} (hv : v ∈ X.span) :
    c • v ∈ X.span := ⟨X.submodule.smul_mem c hv.1, smul_ne_zero hc hv.2⟩

lemma neg_mem_span {X : BlockSeq e} {v : E} (hv : v ∈ X.span) : -v ∈ X.span :=
  ⟨X.submodule.neg_mem hv.1, neg_ne_zero.mpr hv.2⟩

lemma span_subset_submodule (X : BlockSeq e) : X.span ⊆ (X.submodule : Set E) := Set.sdiff_subset

lemma submodule_eq_insert_zero_span (X : BlockSeq e) :
    (X.submodule : Set E) = insert 0 X.span := by
  ext v; simp only [SetLike.mem_coe, Set.mem_insert_iff, mem_span_iff]
  by_cases hv : v = 0 <;> simp [hv]

/-- The submodule spanned by a block sequence is never finite-dimensional over `F`. -/
theorem not_finite_submodule (X : BlockSeq e) : ¬ Module.Finite F X.submodule := by
  intro hfin
  have hfg : X.submodule.FG := by
    rw [← Submodule.map_subtype_top X.submodule]
    exact Module.Finite.fg_top.map X.submodule.subtype
  obtain ⟨T, hT⟩ := hfg
  let M : ℕ := (T.biUnion (supp e)).sup id + 1
  have hXM : X M ∈ Submodule.span F (T : Set E) := hT ▸ X.apply_mem_submodule M
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp hXM
  have hsupp_sub : supp e (X M) ⊆ T.biUnion (supp e) := by
    rw [← hc]
    refine (supp_sum_subset e T _).trans (Finset.biUnion_mono fun t _ ↦ ?_)
    by_cases hct : c t = 0 <;> simp [hct]
  obtain ⟨a, ha⟩ := X.supp_nonempty M
  have ha_le : a ≤ (T.biUnion (supp e)).sup id := Finset.le_sup (f := id) (hsupp_sub ha)
  have ha_ge : M ≤ a := X.le_min_supp M a ha
  omega

/-- Exact support union formula for a linear combination of a block sequence with nonzero
coefficients on `I : Finset ℕ`. -/
theorem supp_sum_eq_biUnion (X : BlockSeq e) {I : Finset ℕ} {c : ℕ → F}
    (hc : ∀ i ∈ I, c i ≠ 0) :
    supp e (∑ i ∈ I, c i • X i) = I.biUnion (fun i ↦ supp e (X i)) := by
  refine Finset.Subset.antisymm ?_ ?_
  · refine (supp_sum_subset e I _).trans (Finset.biUnion_mono fun i hi ↦ ?_)
    rw [supp_smul e (hc i hi)]
  · intro a ha
    obtain ⟨i, hi, hai⟩ := Finset.mem_biUnion.mp ha
    rw [mem_supp_iff, map_sum]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hsingle : ∑ j ∈ I, c j * e.repr (X j) a = c i * e.repr (X i) a := by
      refine Finset.sum_eq_single_of_mem i hi fun j _ hji ↦ ?_
      have haj : a ∉ supp e (X j) :=
        Finset.disjoint_right.mp (X.pairwise_disjoint_supp hji) hai
      simp only [mem_supp_iff, not_not] at haj
      simp [haj]
    rw [hsingle]
    exact mul_ne_zero (hc i hi) (mem_supp_iff.mp hai)

lemma supp_linearCombination_eq_biUnion (X : BlockSeq e) (c : ℕ →₀ F) :
    supp e (Finsupp.linearCombination F X c) = c.support.biUnion (fun i ↦ supp e (X i)) := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact X.supp_sum_eq_biUnion fun i hi ↦ Finsupp.mem_support_iff.mp hi

lemma sum_mem_span {X : BlockSeq e} {I : Finset ℕ} (hI : I.Nonempty) {c : ℕ → F}
    (hc : ∀ i ∈ I, c i ≠ 0) : (∑ i ∈ I, c i • X i) ∈ X.span := by
  refine ⟨Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (X.apply_mem_submodule i), ?_⟩
  intro h0
  obtain ⟨i, hi⟩ := hI
  obtain ⟨a, ha⟩ := X.supp_nonempty i
  have hasupp : a ∈ supp e (∑ j ∈ I, c j • X j) := by
    rw [X.supp_sum_eq_biUnion hc]
    exact Finset.mem_biUnion.mpr ⟨i, hi, ha⟩
  rw [h0, supp_zero] at hasupp
  exact Finset.notMem_empty a hasupp

/-- Every vector in `X.span` is uniquely a linear combination of `X` over a nonempty finite support
with nonzero coefficients. -/
theorem mem_span_iff_existsUnique (X : BlockSeq e) {v : E} :
    v ∈ X.span ↔
      ∃! c : ℕ →₀ F, c.support.Nonempty ∧ ∑ i ∈ c.support, c i • X i = v := by
  constructor
  · rintro ⟨hv_sub, hv_ne⟩
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv_sub
    have hc_ne : c.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      rintro rfl
      simp at hc
      exact hv_ne hc.symm
    refine ⟨c, ⟨hc_ne, by simpa [Finsupp.sum] using hc⟩, fun d ⟨_, hd⟩ ↦ ?_⟩
    apply X.linearIndependent.finsuppLinearCombination_injective
    rw [Finsupp.linearCombination_apply, Finsupp.sum, hd]
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hc.symm
  · rintro ⟨c, ⟨hc_ne, rfl⟩, -⟩
    exact sum_mem_span hc_ne fun i hi ↦ Finsupp.mem_support_iff.mp hi

lemma mem_span_iff_exists (X : BlockSeq e) {v : E} :
    v ∈ X.span ↔
      ∃ (I : Finset ℕ) (c : ℕ → F), I.Nonempty ∧ (∀ i ∈ I, c i ≠ 0) ∧ ∑ i ∈ I, c i • X i = v := by
  rw [X.mem_span_iff_existsUnique]
  exact ⟨fun ⟨c, ⟨h1, h2⟩, _⟩ ↦ ⟨c.support, c, h1, fun i hi ↦ Finsupp.mem_support_iff.mp hi, h2⟩,
    fun ⟨I, c, hI, hc, hv⟩ ↦ hv ▸ (X.mem_span_iff_existsUnique).mp (sum_mem_span hI hc)⟩

lemma sum_smul_eq_sum_smul_iff (X : BlockSeq e) {I J : Finset ℕ} {c d : ℕ → F}
    (hc : ∀ i ∈ I, c i ≠ 0) (hd : ∀ j ∈ J, d j ≠ 0) :
    ∑ i ∈ I, c i • X i = ∑ j ∈ J, d j • X j ↔ I = J ∧ ∀ i ∈ I, c i = d i := by
  classical
  constructor
  · intro heq
    let fc : ℕ →₀ F := ∑ i ∈ I, Finsupp.single i (c i)
    let fd : ℕ →₀ F := ∑ j ∈ J, Finsupp.single j (d j)
    have hfc_apply : ∀ k, fc k = if k ∈ I then c k else 0 := fun k ↦ by
      simp [fc, Finsupp.single_apply]
    have hfd_apply : ∀ k, fd k = if k ∈ J then d k else 0 := fun k ↦ by
      simp [fd, Finsupp.single_apply]
    have hcd : fc = fd := X.linearIndependent.finsuppLinearCombination_injective (by
      simpa [fc, fd, map_sum] using heq)
    have hI_supp : fc.support = I := by
      ext i; rw [Finsupp.mem_support_iff, hfc_apply]
      by_cases hi : i ∈ I <;> simp [hi, hc]
    have hJ_supp : fd.support = J := by
      ext j; rw [Finsupp.mem_support_iff, hfd_apply]
      by_cases hj : j ∈ J <;> simp [hj, hd]
    have hIJ : I = J := by rw [← hI_supp, ← hJ_supp, hcd]
    refine ⟨hIJ, fun i hi ↦ ?_⟩
    have hci := DFunLike.congr_fun hcd i
    simp only [hfc_apply, hfd_apply, hi, hIJ ▸ hi, ↓reduceIte] at hci
    exact hci
  · rintro ⟨rfl, hcd⟩
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hcd i hi]

end BlockSeq

private lemma exists_mem_ne_zero_forall_lt_supp (e : Module.Basis ℕ F E)
    {V : Submodule F E} (hV : ¬ Module.Finite F V) (n : ℕ) :
    ∃ v ∈ V, v ≠ 0 ∧ ∀ a ∈ supp e v, n < a := by
  let π : V →ₗ[F] (Fin (n + 1) → F) :=
    { toFun := fun v i ↦ e.repr v.1 i
      map_add' := fun u v ↦ by ext i; simp
      map_smul' := fun c v ↦ by ext i; simp }
  have hnot_inj : ¬ Function.Injective π := fun hinj ↦ hV (Module.Finite.of_injective π hinj)
  rw [injective_iff_map_eq_zero] at hnot_inj
  push Not at hnot_inj
  obtain ⟨w, hw_ker, hw_ne⟩ := hnot_inj
  refine ⟨w.1, w.2, fun h0 ↦ hw_ne (Subtype.ext h0), fun a ha ↦ ?_⟩
  by_contra hle
  exact (mem_supp_iff.mp ha) (congrFun hw_ker ⟨a, Nat.lt_succ_of_le (not_lt.mp hle)⟩)

end SpansAndExtraction

end LinearAlgebra

namespace Submodule

open LinearAlgebra

section BlockSeqExtraction

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- Every non-finitely-generated submodule `V` of `E` contains a block sequence `X : BlockSeq e`
with `X.span ⊆ (V : Set E) \ {0}`. -/
theorem exists_blockSeq_span_subset {V : Submodule F E}
    (hV : ¬ Module.Finite F V) (e : Module.Basis ℕ F E) :
    ∃ X : LinearAlgebra.BlockSeq e, X.span ⊆ (V : Set E) \ {0} := by
  classical
  let seq : ℕ → {v : E // v ∈ V ∧ v ≠ 0} :=
    Nat.rec
      (let h0 := exists_mem_ne_zero_forall_lt_supp e hV 0
       ⟨h0.choose, h0.choose_spec.1, h0.choose_spec.2.1⟩)
      (fun _ prev ↦
        let hn := exists_mem_ne_zero_forall_lt_supp e hV (suppMax e prev.1 prev.2.2)
        ⟨hn.choose, hn.choose_spec.1, hn.choose_spec.2.1⟩)
  have hseq_step : ∀ k : ℕ,
      ∀ b ∈ supp e (seq (k + 1)).1, suppMax e (seq k).1 (seq k).2.2 < b := fun k ↦
    (exists_mem_ne_zero_forall_lt_supp e hV (suppMax e (seq k).1 (seq k).2.2)).choose_spec.2.2
  have hblock : IsBlockSeq e (fun n ↦ (seq n).1) :=
    ⟨fun n ↦ (seq n).2.2, fun n a ha b hb ↦
      (le_suppMax e (seq n).2.2 ha).trans_lt (hseq_step n b hb)⟩
  refine ⟨⟨fun n ↦ (seq n).1, hblock⟩, ?_⟩
  have hsub : (⟨fun n ↦ (seq n).1, hblock⟩ : BlockSeq e).submodule ≤ V :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun n ↦ (seq n).2.1)
  exact fun _ hv ↦ ⟨hsub hv.1, hv.2⟩

end BlockSeqExtraction

end Submodule

namespace LinearAlgebra

/-! ### 5. Tails, span preorders, almost inclusion, and prefix order -/

section TailsAndPreorder

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

namespace BlockSeq

variable {e : Module.Basis ℕ F E}

lemma exists_tailAfterIndex (X : BlockSeq e) (n : ℕ) :
    ∃ k : ℕ, ∀ a ∈ supp e (X k), n < a :=
  ⟨n + 1, fun a ha ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (X.le_min_supp (n + 1) a ha)⟩

/-- First index `k` whose entry `X k` has support strictly above `n`. -/
noncomputable def tailAfterIndex (X : BlockSeq e) (n : ℕ) : ℕ := by
  classical exact Nat.find (X.exists_tailAfterIndex n)

lemma tailAfterIndex_def (X : BlockSeq e) (n : ℕ) :
    X.tailAfterIndex n = by classical exact Nat.find (X.exists_tailAfterIndex n) := rfl

lemma tailAfterIndex_le_iff (X : BlockSeq e) (n k : ℕ) :
    X.tailAfterIndex n ≤ k ↔ ∀ a ∈ supp e (X k), n < a := by
  classical
  have hspec : ∀ a ∈ supp e (X (X.tailAfterIndex n)), n < a :=
    Nat.find_spec (X.exists_tailAfterIndex n)
  constructor
  · intro hk a ha
    rcases hk.eq_or_lt with rfl | hlt
    · exact hspec a ha
    · obtain ⟨b, hb⟩ := X.supp_nonempty (X.tailAfterIndex n)
      exact (hspec b hb).trans (X.lt_of_lt hlt hb ha)
  · exact fun h ↦ Nat.find_le h

/-- Tail `X / n` consisting of all entries of `X` with support strictly above `n`. -/
noncomputable def tailAfter (X : BlockSeq e) (n : ℕ) : BlockSeq e :=
  X.compStrictMono (fun _ _ h ↦ Nat.add_lt_add_left h (X.tailAfterIndex n))

lemma tailAfter_def (X : BlockSeq e) (n : ℕ) : X.tailAfter n =
    X.compStrictMono (fun _ _ h ↦ Nat.add_lt_add_left h (X.tailAfterIndex n)) := rfl

@[simp, grind =] lemma tailAfter_apply (X : BlockSeq e) (n j : ℕ) :
    X.tailAfter n j = X (X.tailAfterIndex n + j) := rfl

lemma lt_supp_tailAfter (X : BlockSeq e) (n j : ℕ) :
    ∀ a ∈ supp e (X.tailAfter n j), n < a :=
  (X.tailAfterIndex_le_iff n (X.tailAfterIndex n + j)).mp (Nat.le_add_right _ _)

lemma tailAfter_eq_self_of_forall_lt {X : BlockSeq e} {n : ℕ}
    (h : ∀ a ∈ supp e (X 0), n < a) : X.tailAfter n = X := by
  have h0 : X.tailAfterIndex n = 0 :=
    Nat.eq_zero_of_le_zero ((X.tailAfterIndex_le_iff n 0).mpr h)
  refine DFunLike.ext _ _ fun j ↦ ?_
  simp [tailAfter_apply, h0]

lemma tailAfter_tailAfter (X : BlockSeq e) (m n : ℕ) :
    (X.tailAfter m).tailAfter n = X.tailAfter (max m n) := by
  have hidx : X.tailAfterIndex m + (X.tailAfter m).tailAfterIndex n =
      X.tailAfterIndex (max m n) := by
    refine le_antisymm ?_ ?_
    · have hm : X.tailAfterIndex m ≤ X.tailAfterIndex (max m n) :=
        (X.tailAfterIndex_le_iff m _).mpr fun a ha ↦
          lt_of_le_of_lt (le_max_left m n)
            ((X.tailAfterIndex_le_iff (max m n) _).mp le_rfl a ha)
      have hn :
          (X.tailAfter m).tailAfterIndex n ≤ X.tailAfterIndex (max m n) - X.tailAfterIndex m :=
        ((X.tailAfter m).tailAfterIndex_le_iff n _).mpr fun a ha ↦ by
          rw [tailAfter_apply, Nat.add_sub_of_le hm] at ha
          exact lt_of_le_of_lt (le_max_right m n)
            ((X.tailAfterIndex_le_iff (max m n) _).mp le_rfl a ha)
      omega
    · refine (X.tailAfterIndex_le_iff (max m n) _).mpr fun a ha ↦ ?_
      rw [max_lt_iff]
      exact ⟨X.lt_supp_tailAfter m _ a ha, (X.tailAfter m).lt_supp_tailAfter n 0 a ha⟩
  refine DFunLike.ext _ _ fun j ↦ ?_
  simp only [tailAfter_apply]
  rw [← Nat.add_assoc, hidx]

/-- Exact characterization of the span of the tail `X / n`: vectors in `X.span` whose support
lies strictly above `n`. -/
theorem mem_span_tailAfter_iff (X : BlockSeq e) (n : ℕ) {v : E} :
    v ∈ (X.tailAfter n).span ↔ v ∈ X.span ∧ ∀ i ∈ supp e v, n < i := by
  classical
  constructor
  · intro hv
    obtain ⟨J, c, hJ, hc, rfl⟩ := (X.tailAfter n).mem_span_iff_exists.mp hv
    refine ⟨?_, ?_⟩
    · refine (X.mem_span_iff_exists).mpr ⟨J.image (X.tailAfterIndex n + ·),
        fun k ↦ c (k - X.tailAfterIndex n), hJ.image _, fun k hk ↦ ?_, ?_⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
        simpa using hc j hj
      · rw [Finset.sum_image (fun a _ b _ hab ↦ Nat.add_left_cancel hab)]
        refine Finset.sum_congr rfl fun j _ ↦ by simp
    · intro i hi
      rw [(X.tailAfter n).supp_sum_eq_biUnion hc] at hi
      obtain ⟨j, _, hij⟩ := Finset.mem_biUnion.mp hi
      exact X.lt_supp_tailAfter n j i hij
  · rintro ⟨hv, hgt⟩
    obtain ⟨I, c, hI, hc, rfl⟩ := X.mem_span_iff_exists.mp hv
    have hle : ∀ i ∈ I, X.tailAfterIndex n ≤ i := fun i hi ↦
      (X.tailAfterIndex_le_iff n i).mpr fun a ha ↦
        hgt a (by rw [X.supp_sum_eq_biUnion hc]; exact Finset.mem_biUnion.mpr ⟨i, hi, ha⟩)
    refine (X.tailAfter n).mem_span_iff_exists.mpr
      ⟨I.image (· - X.tailAfterIndex n), fun j ↦ c (X.tailAfterIndex n + j), hI.image _,
        fun j hj ↦ ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      simp only [Nat.add_sub_of_le (hle i hi)]
      exact hc i hi
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [tailAfter_apply, Nat.add_sub_of_le (hle i hi)]
      · intro i hi j hj hij
        dsimp only at hij
        have h1 := hle i hi
        have h2 := hle j hj
        omega

/-- Tail `X / x⃗` consisting of all entries of `X` with support strictly above all supports of
vectors in `x`. -/
noncomputable def tailAfterPrefix (X : BlockSeq e) (x : BlockPrefix e) : BlockSeq e :=
  if h : x.supp.Nonempty then X.tailAfter (x.supp.max' h) else X

lemma tailAfterPrefix_def (X : BlockSeq e) (x : BlockPrefix e) :
    X.tailAfterPrefix x = if h : x.supp.Nonempty then X.tailAfter (x.supp.max' h) else X := rfl

@[simp, grind =] lemma tailAfterPrefix_empty (X : BlockSeq e) :
    X.tailAfterPrefix (BlockPrefix.empty e) = X := by simp [tailAfterPrefix]

@[simp, grind =] lemma tailAfterPrefix_singleton (X : BlockSeq e) {v : E} (hv : v ≠ 0) :
    X.tailAfterPrefix (BlockPrefix.singleton e v hv) = X.tailAfter (suppMax e v hv) := by
  have hne : (supp e v).Nonempty := supp_nonempty_iff.mpr hv
  simp only [tailAfterPrefix, BlockPrefix.supp_singleton, hne, ↓reduceDIte, suppMax_def]

lemma tailAfterPrefix_eq_tailAfter {X : BlockSeq e} {x : BlockPrefix e} (h : x.supp.Nonempty) :
    X.tailAfterPrefix x = X.tailAfter (x.supp.max' h) := by
  simp only [tailAfterPrefix, h, ↓reduceDIte]

theorem mem_span_tailAfterPrefix_iff (X : BlockSeq e) (x : BlockPrefix e) {v : E} :
    v ∈ (X.tailAfterPrefix x).span ↔
      v ∈ X.span ∧ ∀ w ∈ x.toList, ∀ a ∈ supp e w, ∀ b ∈ supp e v, a < b := by
  by_cases h : x.supp.Nonempty
  · rw [tailAfterPrefix_eq_tailAfter h, mem_span_tailAfter_iff]
    refine and_congr_right fun _ ↦ ⟨fun hgt w hw a ha b hb ↦
      (Finset.le_max' _ _ (BlockPrefix.mem_supp_iff.mpr ⟨w, hw, ha⟩)).trans_lt (hgt b hb),
      fun hlt b hb ↦ Finset.max'_lt_iff _ _ |>.mpr fun a ha ↦ ?_⟩
    obtain ⟨w, hw, haw⟩ := BlockPrefix.mem_supp_iff.mp ha
    exact hlt w hw a haw b hb
  · have hnil : x.toList = [] := by
      by_contra hne; exact h (BlockPrefix.supp_nonempty_iff.mpr hne)
    simp [tailAfterPrefix, h, hnil]

/-- Preorder on `BlockSeq e` given by span inclusion `X ≤ Y ↔ X.span ⊆ Y.span`. -/
instance instPreorder : Preorder (BlockSeq e) := Preorder.lift (fun X : BlockSeq e ↦ X.span)

@[simp, grind =] lemma le_iff_span_subset {X Y : BlockSeq e} : X ≤ Y ↔ X.span ⊆ Y.span := Iff.rfl

lemma le_iff_submodule_le {X Y : BlockSeq e} : X ≤ Y ↔ X.submodule ≤ Y.submodule := by
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ⟨h hv.1, hv.2⟩⟩
  by_cases hv0 : v = 0
  · exact hv0 ▸ Y.submodule.zero_mem
  · exact (h ⟨hv, hv0⟩).1

/-- A block sequence `X` precedes `Y` if and only if every entry `X n` lies in `Y.span`. -/
theorem le_iff_forall_mem_span {X Y : BlockSeq e} : X ≤ Y ↔ ∀ n : ℕ, X n ∈ Y.span := by
  rw [le_iff_submodule_le, submodule, Submodule.span_le, Set.range_subset_iff]
  exact ⟨fun h n ↦ ⟨h n, X.ne_zero n⟩, fun h n ↦ (h n).1⟩

lemma le_basisSeq (X : BlockSeq e) : X ≤ basisSeq e := by
  rw [le_iff_submodule_le, submodule, Submodule.span_le, Set.range_subset_iff]
  intro n
  rw [← e.linearCombination_repr (X n), Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

lemma tailAfter_le (X : BlockSeq e) (n : ℕ) : X.tailAfter n ≤ X :=
  fun _ hv ↦ ((X.mem_span_tailAfter_iff n).mp hv).1

lemma tailAfterPrefix_le (X : BlockSeq e) (x : BlockPrefix e) : X.tailAfterPrefix x ≤ X :=
  fun _ hv ↦ ((X.mem_span_tailAfterPrefix_iff x).mp hv).1

lemma tailAfter_mono {X Y : BlockSeq e} (h : X ≤ Y) (n : ℕ) : X.tailAfter n ≤ Y.tailAfter n := by
  intro v hv; rw [mem_span_tailAfter_iff] at hv ⊢; exact ⟨h hv.1, hv.2⟩

lemma tailAfter_antitone (X : BlockSeq e) {m n : ℕ} (h : m ≤ n) :
    X.tailAfter n ≤ X.tailAfter m := by
  intro v hv; rw [mem_span_tailAfter_iff] at hv ⊢
  exact ⟨hv.1, fun i hi ↦ lt_of_le_of_lt h (hv.2 i hi)⟩

/-- Almost-inclusion relation `X ⪯* Y` on `BlockSeq e`: `X.tailAfter n ≤ Y` for some `n`. -/
def leStar (X Y : BlockSeq e) : Prop := ∃ n : ℕ, X.tailAfter n ≤ Y

lemma leStar_def (X Y : BlockSeq e) : X.leStar Y = ∃ n : ℕ, X.tailAfter n ≤ Y := rfl

@[simp, grind =] lemma leStar_iff {X Y : BlockSeq e} : X.leStar Y ↔ ∃ n : ℕ, X.tailAfter n ≤ Y :=
  Iff.rfl

lemma leStar_of_le {X Y : BlockSeq e} (h : X ≤ Y) : X.leStar Y := ⟨0, (X.tailAfter_le 0).trans h⟩

lemma leStar_refl (X : BlockSeq e) : X.leStar X := leStar_of_le le_rfl

lemma leStar.trans {X Y Z : BlockSeq e} (hXY : X.leStar Y) (hYZ : Y.leStar Z) : X.leStar Z := by
  obtain ⟨m, hm⟩ := hXY
  obtain ⟨n, hn⟩ := hYZ
  refine ⟨max m n, ?_⟩
  rw [← X.tailAfter_tailAfter m n]
  exact (tailAfter_mono hm n).trans hn

lemma tailAfter_leStar (X : BlockSeq e) (n : ℕ) : (X.tailAfter n).leStar X :=
  leStar_of_le (X.tailAfter_le n)

lemma tailAfterPrefix_leStar (X : BlockSeq e) (x : BlockPrefix e) :
    (X.tailAfterPrefix x).leStar X := leStar_of_le (X.tailAfterPrefix_le x)

end BlockSeq

namespace BlockPrefix

variable {e : Module.Basis ℕ F E}

/-- Subordination relation `x⃗ ⪯ Y` for a finite block prefix `x` and infinite block sequence `Y`:
every vector in `x.toList` lies in `Y.span`. -/
def leSeq (x : BlockPrefix e) (Y : BlockSeq e) : Prop := ∀ v ∈ x.toList, v ∈ Y.span

lemma leSeq_def (x : BlockPrefix e) (Y : BlockSeq e) :
    x.leSeq Y = ∀ v ∈ x.toList, v ∈ Y.span := rfl

@[simp, grind =] lemma leSeq_iff {x : BlockPrefix e} {Y : BlockSeq e} :
    x.leSeq Y ↔ ∀ v ∈ x.toList, v ∈ Y.span := Iff.rfl

@[grind .] lemma empty_leSeq (Y : BlockSeq e) : (empty e).leSeq Y := fun _ h ↦ by simp at h

@[grind =] lemma singleton_leSeq_iff (v : E) (hv : v ≠ 0) (Y : BlockSeq e) :
    (singleton e v hv).leSeq Y ↔ v ∈ Y.span := by simp [leSeq_iff]

lemma leSeq.trans {x : BlockPrefix e} {Y Z : BlockSeq e} (hxY : x.leSeq Y) (hYZ : Y ≤ Z) :
    x.leSeq Z := fun v hv ↦ hYZ (hxY v hv)

lemma IsPrefixOf.leSeq {x : BlockPrefix e} {X : BlockSeq e} (h : x.IsPrefixOf X) : x.leSeq X := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  have hEq : X i = x.toList[i] := h.eq_get ⟨i, hi⟩
  rw [← hEq]
  exact X.apply_mem_span i

lemma take_leSeq (X : BlockSeq e) (k : ℕ) : (X.take k).leSeq X := (X.take_isPrefixOf k).leSeq

/-- Every finite block prefix `x` subordinate to `Y` extends to a block sequence `Z ≤ Y` with
initial segment `x`. -/
lemma exists_blockSeq_isPrefixOf_and_le {x : BlockPrefix e} {Y : BlockSeq e} (hxY : x.leSeq Y) :
    ∃ Z : BlockSeq e, Z ≤ Y ∧ x.IsPrefixOf Z := by
  let Zfn : ℕ → E := fun i ↦
    if hi : i < x.length then x.toList[i] else (Y.tailAfterPrefix x) (i - x.length)
  have hZ : IsBlockSeq e Zfn := by
    refine ⟨fun i ↦ ?_, fun i a ha b hb ↦ ?_⟩
    · by_cases hi : i < x.length
      · simp only [Zfn, hi, ↓reduceDIte]; exact x.isBlockList.ne_zero_get hi
      · simp only [Zfn, hi, ↓reduceDIte]; exact (Y.tailAfterPrefix x).ne_zero _
    · by_cases hi1 : i + 1 < x.length
      · have hi : i < x.length := Nat.lt_of_succ_lt hi1
        simp only [Zfn, hi, hi1, ↓reduceDIte] at ha hb
        exact x.isBlockList.2 i hi1 a ha b hb
      · by_cases hi : i < x.length
        · have hlen : i + 1 = x.length := by omega
          have hnot : ¬ x.length < x.length := lt_irrefl _
          simp only [Zfn, hi, hlen, hnot, ↓reduceDIte, Nat.sub_self] at ha hb
          have hmem := (Y.tailAfterPrefix x).apply_mem_span 0
          exact ((Y.mem_span_tailAfterPrefix_iff x).mp hmem).2 x.toList[i]
            (List.getElem_mem hi) a ha b hb
        · simp only [Zfn, hi, hi1, ↓reduceDIte] at ha hb
          rw [show i + 1 - x.length = (i - x.length) + 1 by omega] at hb
          exact (Y.tailAfterPrefix x).isBlockSeq.2 (i - x.length) a ha b hb
  refine ⟨⟨Zfn, hZ⟩, ?_, fun i ↦ ?_⟩
  · rw [BlockSeq.le_iff_forall_mem_span]
    intro n
    by_cases hn : n < x.length
    · simp only [BlockSeq.coe_mk, Zfn, hn, ↓reduceDIte]; exact hxY _ (List.getElem_mem hn)
    · simp only [BlockSeq.coe_mk, Zfn, hn, ↓reduceDIte]
      exact Y.tailAfterPrefix_le x ((Y.tailAfterPrefix x).apply_mem_span (n - x.length))
  · simp only [BlockSeq.coe_mk, Zfn, i.isLt, ↓reduceDIte]; rfl

end BlockPrefix

end TailsAndPreorder

/-! ### 6. Canonical Polish topology and Borel structure on `BlockSeq e` -/

section PolishTopology

open scoped Topology

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

namespace BlockSeq

variable {e : Module.Basis ℕ F E}

/-- Coordinate embedding `BlockSeq e → (ℕ → (ℕ →₀ F))` sending `X ↦ (fun n ↦ e.repr (X n))`. -/
noncomputable def toRepr (X : BlockSeq e) : ℕ → (ℕ →₀ F) := fun n ↦ e.repr (X n)

lemma toRepr_def (X : BlockSeq e) : X.toRepr = fun n ↦ e.repr (X n) := rfl

@[simp, grind =] lemma toRepr_apply (X : BlockSeq e) (n : ℕ) : X.toRepr n = e.repr (X n) := rfl

lemma injective_toRepr : Function.Injective (toRepr (e := e)) := fun _ _ h ↦
  DFunLike.ext _ _ fun n ↦ e.repr.injective (congrFun h n)

/-- Canonical Polish topology on `BlockSeq e`, induced from `ℕ → (ℕ →₀ F)` where `ℕ →₀ F` is
equipped with the discrete topology `⊥`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (BlockSeq e) :=
  let _ : TopologicalSpace (ℕ →₀ F) := ⊥
  TopologicalSpace.induced (toRepr (e := e)) inferInstance

lemma isClopen_setOf_apply_eq (n : ℕ) (v : E) : IsClopen {X : BlockSeq e | X n = v} := by
  let _ : TopologicalSpace (ℕ →₀ F) := ⊥
  have : DiscreteTopology (ℕ →₀ F) := ⟨rfl⟩
  have hcont : Continuous (fun X : BlockSeq e ↦ X.toRepr n) :=
    (continuous_apply n).comp (continuous_induced_dom : Continuous (toRepr (e := e)))
  have hpre : {X : BlockSeq e | X n = v} = (fun X : BlockSeq e ↦ X.toRepr n) ⁻¹' {e.repr v} := by
    ext X; simp [e.repr.injective.eq_iff]
  rw [hpre]
  exact (isClopen_discrete {e.repr v}).preimage hcont

/-- Evaluation at any index `n : ℕ` is continuous into `E` for any discrete topology on `E`. -/
theorem continuous_apply_of_discrete [TopologicalSpace E] [DiscreteTopology E] (n : ℕ) :
    Continuous (fun X : BlockSeq e ↦ X n) :=
  continuous_discrete_rng.mpr fun v ↦ (isClopen_setOf_apply_eq n v).isOpen

/-- `BlockSeq e` is Hausdorff (`T2Space`) for every field `F`. -/
instance instT2Space : T2Space (BlockSeq e) := by
  let _ : TopologicalSpace (ℕ →₀ F) := ⊥
  have : DiscreteTopology (ℕ →₀ F) := ⟨rfl⟩
  have hEmb : Topology.IsEmbedding (toRepr (e := e)) := ⟨⟨rfl⟩, injective_toRepr⟩
  exact hEmb.t2Space

/-- Borel measurable space on `BlockSeq e`. -/
noncomputable instance instMeasurableSpace : MeasurableSpace (BlockSeq e) := borel (BlockSeq e)

/-- `BlockSeq e` is a `BorelSpace` with respect to its canonical topology. -/
instance instBorelSpace : BorelSpace (BlockSeq e) := ⟨rfl⟩

end BlockSeq

namespace BlockPrefix

variable {e : Module.Basis ℕ F E}

/-- The basic cylinder `[x⃗] = {X : BlockSeq e | x⃗ ⊑ X}` in `BlockSeq e`. -/
def cylinder (x : BlockPrefix e) : Set (BlockSeq e) := {X : BlockSeq e | x.IsPrefixOf X}

lemma cylinder_def (x : BlockPrefix e) : x.cylinder = {X : BlockSeq e | x.IsPrefixOf X} := rfl

@[simp, grind =] lemma mem_cylinder_iff {x : BlockPrefix e} {X : BlockSeq e} :
    X ∈ x.cylinder ↔ x.IsPrefixOf X := Iff.rfl

@[simp, grind =] lemma cylinder_empty (e : Module.Basis ℕ F E) :
    (empty e).cylinder = Set.univ := by ext X; simp

lemma take_mem_cylinder (X : BlockSeq e) (k : ℕ) : X ∈ (X.take k).cylinder := X.take_isPrefixOf k

/-- Every basic cylinder `x.cylinder` is clopen in `BlockSeq e`. -/
theorem isClopen_cylinder (x : BlockPrefix e) : IsClopen x.cylinder := by
  have h : x.cylinder = ⋂ i ∈ (Finset.univ : Finset (Fin x.length)),
      {X : BlockSeq e | X i = x.toList[i]} := by
    ext X
    simp [mem_cylinder_iff, isPrefixOf_iff]
  rw [h]
  exact Finset.univ.finite_toSet.isClopen_biInter fun i _ ↦
    BlockSeq.isClopen_setOf_apply_eq i x.toList[i]

/-- Every basic cylinder `x.cylinder` is open in `BlockSeq e`. -/
theorem isOpen_cylinder (x : BlockPrefix e) : IsOpen x.cylinder := x.isClopen_cylinder.isOpen

/-- Every basic cylinder `x.cylinder` is closed in `BlockSeq e`. -/
theorem isClosed_cylinder (x : BlockPrefix e) : IsClosed x.cylinder := x.isClopen_cylinder.isClosed

/-- Every basic cylinder `x.cylinder` is Borel measurable in `BlockSeq e`. -/
@[measurability] theorem measurableSet_cylinder (x : BlockPrefix e) :
    MeasurableSet x.cylinder := x.isOpen_cylinder.measurableSet

end BlockPrefix

namespace BlockSeq

variable {e : Module.Basis ℕ F E}

/-- A set `s : Set (BlockSeq e)` is a neighborhood of `X` if and only if it contains the cylinder
around some finite initial segment `X.take k`. -/
theorem mem_nhds_iff_cylinder (X : BlockSeq e) (s : Set (BlockSeq e)) :
    s ∈ 𝓝 X ↔ ∃ k : ℕ, (X.take k).cylinder ⊆ s := by
  constructor
  · intro hs
    obtain ⟨U, hUs, hUopen, hXU⟩ := mem_nhds_iff.mp hs
    let _ : TopologicalSpace (ℕ →₀ F) := ⊥
    obtain ⟨V, hVopen, rfl⟩ := isOpen_induced_iff.mp hUopen
    obtain ⟨I, u, hu, hIsub⟩ := isOpen_pi_iff.mp hVopen X.toRepr hXU
    let k : ℕ := I.sup id + 1
    refine ⟨k, fun Y hY ↦ hUs (hIsub fun i hi ↦ ?_)⟩
    have hik : i < k := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    have hYi : Y i = X i := by
      have h1 : Y i = (X.take k).toList[i]'(by
          rw [BlockSeq.toList_take, List.length_ofFn]; exact hik) :=
        hY.eq_get ⟨i, by rw [BlockSeq.length_take]; exact hik⟩
      change Y i = (List.ofFn (fun j : Fin k ↦ X j))[i]'(by
          rw [List.length_ofFn]; exact hik) at h1
      rw [List.getElem_ofFn] at h1
      exact h1
    have hrepr : Y.toRepr i = X.toRepr i := by simp [hYi]
    exact hrepr ▸ (hu i hi).2
  · rintro ⟨k, hk⟩
    exact Filter.mem_of_superset ((X.take k).isOpen_cylinder.mem_nhds (X.take_isPrefixOf k)) hk

/-- Neighborhood characterization of `BlockSeq e` via arbitrary finite prefix cylinders. -/
theorem mem_nhds_iff_exists_cylinder (X : BlockSeq e) (s : Set (BlockSeq e)) :
    s ∈ 𝓝 X ↔ ∃ x : BlockPrefix e, x.IsPrefixOf X ∧ x.cylinder ⊆ s := by
  rw [mem_nhds_iff_cylinder]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨X.take k, X.take_isPrefixOf k, hk⟩, fun ⟨x, hx, hsub⟩ ↦ ⟨x.length, ?_⟩⟩
  rwa [BlockPrefix.isPrefixOf_iff_take_eq.mp hx]

/-- The family of basic cylinders forms a topological basis of `BlockSeq e`. -/
theorem isTopologicalBasis_cylinder (e : Module.Basis ℕ F E) :
    TopologicalSpace.IsTopologicalBasis (Set.range (BlockPrefix.cylinder (e := e))) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (fun _ ⟨x, hx⟩ ↦ hx ▸ x.isOpen_cylinder) ?_
  intro X U hXU hUopen
  obtain ⟨k, hk⟩ := (mem_nhds_iff_cylinder X U).mp (hUopen.mem_nhds hXU)
  exact ⟨(X.take k).cylinder, ⟨X.take k, rfl⟩, X.take_isPrefixOf k, hk⟩

/-- Under `[Countable F]`, the Borel `σ`-algebra on `BlockSeq e` is generated by the countable
family of basic cylinders. -/
theorem borel_eq_generateFrom_cylinder [Countable F] (e : Module.Basis ℕ F E) :
    (instMeasurableSpace (e := e)) =
      MeasurableSpace.generateFrom (Set.range (BlockPrefix.cylinder (e := e))) := by
  have : SecondCountableTopology (BlockSeq e) :=
    (isTopologicalBasis_cylinder e).secondCountableTopology (Set.countable_range _)
  exact borel_eq_generateFrom_of_subbasis (isTopologicalBasis_cylinder e).eq_generateFrom

/-- Under `[Countable F]`, `BlockSeq e` is second-countable. -/
instance instSecondCountableTopology [Countable F] :
    SecondCountableTopology (BlockSeq e) :=
  (isTopologicalBasis_cylinder e).secondCountableTopology (Set.countable_range _)

private lemma range_toRepr_eq (e : Module.Basis ℕ F E) :
    Set.range (toRepr (e := e)) =
      {f : ℕ → (ℕ →₀ F) |
        (∀ n : ℕ, f n ≠ 0) ∧
          ∀ n : ℕ, ∀ a ∈ (f n).support, ∀ b ∈ (f (n + 1)).support, a < b} := by
  ext f
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨X, rfl⟩
    refine ⟨fun n ↦ ?_, fun n a ha b hb ↦ X.isBlockSeq.2 n a ha b hb⟩
    simpa [e.repr.map_eq_zero_iff] using X.ne_zero n
  · rintro ⟨hf0, hfsep⟩
    have hY : IsBlockSeq e (fun n ↦ e.repr.symm (f n)) := by
      refine ⟨fun n h ↦ hf0 n (by simpa using congrArg e.repr h), fun n a ha b hb ↦ ?_⟩
      simp only [supp, LinearEquiv.apply_symm_apply] at ha hb
      exact hfsep n a ha b hb
    exact ⟨⟨fun n ↦ e.repr.symm (f n), hY⟩, funext fun n ↦ e.repr.apply_symm_apply (f n)⟩

/-- Under `[Countable F]`, `BlockSeq e` is a Polish space. -/
instance instPolishSpace [Countable F] : PolishSpace (BlockSeq e) := by
  let _ : TopologicalSpace (ℕ →₀ F) := ⊥
  have : DiscreteTopology (ℕ →₀ F) := ⟨rfl⟩
  have hInd : Topology.IsInducing (toRepr (e := e)) := ⟨rfl⟩
  have hEmb : Topology.IsEmbedding (toRepr (e := e)) := ⟨hInd, injective_toRepr⟩
  have hClosed : IsClosed (Set.range (toRepr (e := e))) := by
    rw [range_toRepr_eq]
    have hpair :
        {f : ℕ → (ℕ →₀ F) |
          (∀ n : ℕ, f n ≠ 0) ∧
            ∀ n : ℕ, ∀ a ∈ (f n).support, ∀ b ∈ (f (n + 1)).support, a < b} =
          (⋂ n : ℕ, (fun f : ℕ → (ℕ →₀ F) ↦ f n) ⁻¹' {g : ℕ →₀ F | g ≠ 0}) ∩
            ⋂ n : ℕ, (fun f : ℕ → (ℕ →₀ F) ↦ (f n, f (n + 1))) ⁻¹'
              {p : (ℕ →₀ F) × (ℕ →₀ F) | ∀ a ∈ p.1.support, ∀ b ∈ p.2.support, a < b} := by
      ext f
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [hpair]
    refine (isClosed_iInter fun n ↦ ?_).inter (isClosed_iInter fun n ↦ ?_)
    · exact (isClosed_discrete _).preimage (continuous_apply n)
    · exact (isClosed_discrete _).preimage ((continuous_apply n).prodMk (continuous_apply (n + 1)))
  have : PolishSpace (Set.range (toRepr (e := e))) := hClosed.polishSpace
  exact hEmb.toHomeomorph.isClosedEmbedding.polishSpace

/-- Under `[Countable F]`, `BlockSeq e` is a standard Borel space. -/
instance instStandardBorelSpace [Countable F] : StandardBorelSpace (BlockSeq e) := inferInstance

end BlockSeq

end PolishTopology

/-! ### 7. Concrete domain-authentic witnesses over `ℚ` and `ZMod 3` -/

section Witnesses

private lemma isBlockSeq_evenOddPair {F : Type*} [Field F] (a b : F) (ha : a ≠ 0) :
    IsBlockSeq (Finsupp.basisSingleOne : Module.Basis ℕ F (ℕ →₀ F))
      (fun n ↦ Finsupp.single (2 * n) a + Finsupp.single (2 * n + 1) b) := by
  let e : Module.Basis ℕ F (ℕ →₀ F) := Finsupp.basisSingleOne
  have hrepr : ∀ n, e.repr (Finsupp.single (2 * n) a + Finsupp.single (2 * n + 1) b) =
      Finsupp.single (2 * n) a + Finsupp.single (2 * n + 1) b := fun n ↦ by
    simp [e, Finsupp.basisSingleOne_repr]
  refine ⟨fun n h0 ↦ ?_, fun n i hi j hj ↦ ?_⟩
  · have hev := DFunLike.congr_fun h0 (2 * n)
    simp only [Finsupp.add_apply, Finsupp.zero_apply, Finsupp.single_eq_same] at hev
    rw [Finsupp.single_eq_of_ne (by omega), add_zero] at hev
    exact ha hev
  · rw [supp, hrepr] at hi hj
    rcases Finset.mem_union.mp (Finsupp.support_add hi) with hi1 | hi2 <;>
      rcases Finset.mem_union.mp (Finsupp.support_add hj) with hj1 | hj2 <;>
      simp only [Finsupp.mem_support_iff, Finsupp.single_apply] at * <;>
      split_ifs at * <;> simp_all <;> omega

/-- Positive Polish, extraction, and non-singleton support witness over `ℚ` using
`Finsupp.basisSingleOne : Module.Basis ℕ ℚ (ℕ →₀ ℚ)`. -/
theorem exists_blockSeq_rat_witness :
    let e : Module.Basis ℕ ℚ (ℕ →₀ ℚ) := Finsupp.basisSingleOne
    PolishSpace (BlockSeq e) ∧ StandardBorelSpace (BlockSeq e) ∧ Countable (BlockPrefix e) ∧
      ∃ X : BlockSeq e, (supp e (X 0)).card = 2 ∧
        X.span ⊆ ((Finsupp.supported ℚ ℚ Set.univ : Submodule ℚ (ℕ →₀ ℚ)) :
          Set (ℕ →₀ ℚ)) \ {0} := by
  let e : Module.Basis ℕ ℚ (ℕ →₀ ℚ) := Finsupp.basisSingleOne
  have hX := isBlockSeq_evenOddPair (1 : ℚ) 2 one_ne_zero
  let X : BlockSeq e := ⟨fun n ↦ Finsupp.single (2 * n) (1 : ℚ) + Finsupp.single (2 * n + 1) 2, hX⟩
  refine ⟨inferInstance, inferInstance, inferInstance, X, ?_, fun v hv ↦ ?_⟩
  · have hsupp0 : supp e (X 0) = {0, 1} := by
      ext i
      simp only [X, BlockSeq.coe_mk, supp, e, Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply,
        Nat.mul_zero, Nat.zero_add, Finsupp.mem_support_iff, Finsupp.add_apply,
        Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
      rcases eq_or_ne i 0 with rfl | hi0
      · simp
      · rcases eq_or_ne i 1 with rfl | hi1
        · simp
        · simp [hi0, hi1, hi0.symm, hi1.symm]
    rw [hsupp0]; decide
  · exact ⟨by simp [Finsupp.supported_univ], hv.2⟩

/-- Extraction witness on a genuine proper infinite-dimensional submodule of `ℕ →₀ ℚ`:
`V = Finsupp.supported ℚ ℚ {n | Even n}` satisfies `V ≠ ⊤`, `¬ Module.Finite ℚ V`, and contains
a block sequence `X : BlockSeq Finsupp.basisSingleOne` via
`Submodule.exists_blockSeq_span_subset`. -/
theorem exists_blockSeq_even_submodule_rat_witness :
    let e : Module.Basis ℕ ℚ (ℕ →₀ ℚ) := Finsupp.basisSingleOne
    let V : Submodule ℚ (ℕ →₀ ℚ) := Finsupp.supported ℚ ℚ {n : ℕ | Even n}
    V ≠ ⊤ ∧ ¬ Module.Finite ℚ V ∧ ∃ X : BlockSeq e, X.span ⊆ (V : Set (ℕ →₀ ℚ)) \ {0} := by
  let e : Module.Basis ℕ ℚ (ℕ →₀ ℚ) := Finsupp.basisSingleOne
  let V : Submodule ℚ (ℕ →₀ ℚ) := Finsupp.supported ℚ ℚ {n : ℕ | Even n}
  have hne : V ≠ ⊤ := by
    intro htop
    have hmem : Finsupp.single 1 (1 : ℚ) ∈ V := htop ▸ Submodule.mem_top
    have heven : Even (1 : ℕ) :=
      (Finsupp.mem_supported ℚ _).mp hmem (by simp)
    exact Nat.not_even_one heven
  have hY_block : IsBlockSeq e (fun n ↦ e (2 * n)) :=
    (isBlockSeq_basis e).comp_strictMono fun a b h ↦ by omega
  let Y : BlockSeq e := ⟨fun n ↦ e (2 * n), hY_block⟩
  have hle : Y.submodule ≤ V := by
    refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun n ↦ ?_)
    have hmem : e (2 * n) = Finsupp.single (2 * n) (1 : ℚ) := by
      simp [e, Finsupp.coe_basisSingleOne]
    rw [BlockSeq.coe_mk, hmem]
    exact Finsupp.single_mem_supported ℚ 1 ⟨n, by ring⟩
  have hnot : ¬ Module.Finite ℚ V := fun hfin ↦
    Y.not_finite_submodule
      (Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle))
  exact ⟨hne, hnot, V.exists_blockSeq_span_subset hnot e⟩

/-- Non-antisymmetry witness showing `BlockSeq` carries a genuine `Preorder` rather than a
`PartialOrder`: scaling `basisSeq` by `2 : ℚ` yields a distinct sequence with the same span. -/
theorem not_antisymm_le_rat_witness :
    let e : Module.Basis ℕ ℚ (ℕ →₀ ℚ) := Finsupp.basisSingleOne
    ∃ X Y : BlockSeq e, X ≤ Y ∧ Y ≤ X ∧ X ≠ Y := by
  let e : Module.Basis ℕ ℚ (ℕ →₀ ℚ) := Finsupp.basisSingleOne
  have hY : IsBlockSeq e (fun n ↦ (2 : ℚ) • e n) := by
    refine ⟨fun n ↦ smul_ne_zero two_ne_zero (basis_ne_zero e n), fun n a ha b hb ↦ ?_⟩
    rw [supp_smul e two_ne_zero, supp_basis] at ha hb
    simp only [Finset.mem_singleton] at ha hb; omega
  let X := BlockSeq.basisSeq e
  let Y : BlockSeq e := ⟨fun n ↦ (2 : ℚ) • e n, hY⟩
  refine ⟨X, Y, ?_, ?_, ?_⟩
  · rw [BlockSeq.le_iff_forall_mem_span]
    intro n
    have hmem : X n = ((2⁻¹ : ℚ) • Y n) := by simp [X, Y, smul_smul]
    rw [hmem]
    exact Y.smul_mem_span (inv_ne_zero two_ne_zero) (Y.apply_mem_span n)
  · rw [BlockSeq.le_iff_forall_mem_span]
    exact fun n ↦ X.smul_mem_span two_ne_zero (X.apply_mem_span n)
  · intro heq
    have h0 := DFunLike.congr_fun (DFunLike.congr_fun heq 0) 0
    simp [X, Y, e, Finsupp.coe_basisSingleOne] at h0

/-- Positive Polish, extraction, and strict-preorder witness over `ZMod 3`. -/
theorem exists_blockSeq_zmod3_witness :
    let e : Module.Basis ℕ (ZMod 3) (ℕ →₀ ZMod 3) := Finsupp.basisSingleOne
    PolishSpace (BlockSeq e) ∧ StandardBorelSpace (BlockSeq e) ∧ Countable (BlockPrefix e) ∧
      ∃ X : BlockSeq e, X < BlockSeq.basisSeq e ∧ X.leStar (BlockSeq.basisSeq e) := by
  let e : Module.Basis ℕ (ZMod 3) (ℕ →₀ ZMod 3) := Finsupp.basisSingleOne
  have hX := isBlockSeq_evenOddPair (1 : ZMod 3) 2 (by decide)
  let X : BlockSeq e :=
    ⟨fun n ↦ Finsupp.single (2 * n) (1 : ZMod 3) + Finsupp.single (2 * n + 1) 2, hX⟩
  refine ⟨inferInstance, inferInstance, inferInstance, X, ?_, BlockSeq.leStar_of_le X.le_basisSeq⟩
  refine ⟨X.le_basisSeq, fun hle ↦ ?_⟩
  have h0 : e 0 ∈ X.span := (BlockSeq.le_iff_forall_mem_span.mp hle) 0
  obtain ⟨c, ⟨_, hc⟩, -⟩ := X.mem_span_iff_existsUnique.mp h0
  have hev0 := DFunLike.congr_fun hc 0
  have hev1 := DFunLike.congr_fun hc 1
  have hsum0 : (∑ i ∈ c.support, c i • X i) 0 = c 0 := by
    rw [Finsupp.coe_finsetSum, Finset.sum_apply]
    by_cases h0c : 0 ∈ c.support
    · rw [Finset.sum_eq_single_of_mem 0 h0c]
      · simp [X]
      · intro j _ hj0
        have hne1 : 2 * j ≠ 0 := by omega
        have hne2 : 2 * j + 1 ≠ 0 := by omega
        have hX0 : X j 0 = 0 := by
          simp [X, Finsupp.single_eq_of_ne hne1.symm, Finsupp.single_eq_of_ne hne2.symm]
        simp [hX0]
    · have hc0 : c 0 = 0 := Finsupp.notMem_support_iff.mp h0c
      rw [hc0]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj0 : j ≠ 0 := fun h ↦ h0c (h ▸ hj)
      have hne1 : 2 * j ≠ 0 := by omega
      have hne2 : 2 * j + 1 ≠ 0 := by omega
      have hX0 : X j 0 = 0 := by
        simp [X, Finsupp.single_eq_of_ne hne1.symm, Finsupp.single_eq_of_ne hne2.symm]
      simp [hX0]
  have hc0 : c 0 = 1 := by
    rw [hsum0] at hev0
    simpa [e, Finsupp.coe_basisSingleOne] using hev0
  have h0c : 0 ∈ c.support := Finsupp.mem_support_iff.mpr (hc0 ▸ by decide)
  have hsum1 : (∑ i ∈ c.support, c i • X i) 1 = 2 := by
    rw [Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single_of_mem 0 h0c]
    · simp [X, hc0]
    · intro j _ hj0
      have hne1 : 2 * j ≠ 1 := by omega
      have hne2 : 2 * j + 1 ≠ 1 := by omega
      have hX1 : X j 1 = 0 := by
        simp [X, Finsupp.single_eq_of_ne hne1.symm, Finsupp.single_eq_of_ne hne2.symm]
      simp [hX1]
  rw [hsum1] at hev1
  have he01 : (e 0) 1 = 0 := by simp [e, Finsupp.coe_basisSingleOne]
  rw [he01] at hev1
  exact (by decide : (2 : ZMod 3) ≠ 0) hev1

/-- Negative witness over `ZMod 3`: overlapping supports prevent `n ↦ e n + e (n + 1)` from
forming a block sequence. -/
theorem not_isBlockSeq_overlap_zmod3 :
    let e : Module.Basis ℕ (ZMod 3) (ℕ →₀ ZMod 3) := Finsupp.basisSingleOne
    ¬ IsBlockSeq e (fun n ↦ e n + e (n + 1)) := by
  intro e h
  have h10 : 1 ∈ supp e (e 0 + e 1) := by simp [supp, e, Finsupp.coe_basisSingleOne]
  have h11 : 1 ∈ supp e (e 1 + e 2) := by simp [supp, e, Finsupp.coe_basisSingleOne]
  exact Nat.lt_irrefl 1 (h.2 0 1 h10 1 h11)

end Witnesses

end LinearAlgebra
