module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Aesop.BuiltinRules
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.TypeStar

/-!
# Sequential Ordered Series, Indicator Splitting, and Rearrangement Basics

Sequential ($\mathbb{N}$-ordered) partial sums, convergence, summability, and absolute summability
in topological additive monoids and seminormed groups, together with bridges to Mathlib's
unconditional `HasSum`/`Summable`/`tsum` API, Banach completeness, canonical `Set.indicator`
splittings, punctured-index shifts, iterative minimum removal (`iterRemoveMin`) and `Nat.nth`/
`Nat.count` compression, and invariance under bijective rearrangements of $\mathbb{N}$.

## Main definitions

* `PaperLib.seqPartialSum`, `PaperLib.HasSeqSum`, `PaperLib.IsSeqSummable`, `PaperLib.seqTsum`,
  `PaperLib.IsSeqAbsSummable`: sequential partial sums, ordered convergence, sequential summability,
  sequential sum via `Filter.limUnder`, and sequential absolute summability.
* `PaperLib.puncturedSeq`, `PaperLib.puncturedIndex`, `PaperLib.puncturedEquiv`: sequence and
  index-shift equivalence obtained by deleting a single index `k₀ : ℕ`.
* `PaperLib.iterRemoveMin`: iterative minimum-removal sequence on `Set ℕ`.

## Main results

* Unconditional bridges (`PaperLib.HasSum.hasSeqSum`, `PaperLib.Summable.isSeqSummable`,
  `PaperLib.Summable.seqTsum_eq_tsum`, `PaperLib.HasSeqSum.unique`, `PaperLib.HasSeqSum.seqTsum_eq`,
  `PaperLib.IsSeqSummable.hasSeqSum_seqTsum`) and linearity rules (`PaperLib.HasSeqSum.*`,
  `PaperLib.IsSeqSummable.*`, `PaperLib.IsSeqSummable.seqTsum_*` for `0`, `+`, `-`, `c • ·`).
* Non-negative comparison, Banach completeness, and `Set.Ici` tail bounds
  (`PaperLib.monotone_seqPartialSum_of_nonneg`, `PaperLib.isSeqSummable_iff_summable_of_nonneg`,
  `PaperLib.isSeqSummable_of_bddAbove_seqPartialSum`,
  `PaperLib.isSeqAbsSummable_iff_summable_norm`, `PaperLib.IsSeqAbsSummable.of_norm_le`,
  `PaperLib.IsSeqAbsSummable.summable`, `PaperLib.IsSeqAbsSummable.norm_seqTsum_le`,
  `PaperLib.tsum_indicator_Ici_eq_tsum_add`, `PaperLib.IsSeqAbsSummable.exists_tsum_norm_Ici_lt`).
* Canonical `Set.indicator` splitting lemmas (`PaperLib.seqPartialSum_indicator_add_compl`,
  `PaperLib.HasSeqSum.of_indicator_compl`, `PaperLib.IsSeqSummable.of_indicator_compl`,
  `PaperLib.seqTsum_eq_add_indicator_compl`,
  `PaperLib.isSeqAbsSummable_iff_indicator_and_compl`,
  `PaperLib.IsSeqAbsSummable.seqTsum_eq_add_indicator_compl`,
  `PaperLib.IsSeqAbsSummable.tsum_indicator_norm_le_of_subset`).
* Single-index deletion identities (`PaperLib.hasSeqSum_indicator_singleton`,
  `PaperLib.seqTsum_indicator_singleton`, `PaperLib.seqTsum_pi_single`,
  `PaperLib.isSeqAbsSummable_puncturedSeq_iff`, `PaperLib.seqTsum_indicator_compl_singleton`,
  `PaperLib.seqTsum_eq_seqTsum_puncturedSeq_add`).
* Iterative minimum removal and compression (`PaperLib.Set.Infinite.iterRemoveMin`,
  `PaperLib.iterRemoveMin_eq_setOf_forall_natNth_lt`, `PaperLib.sInf_iterRemoveMin_eq_natNth`,
  `PaperLib.eq_sInf_iterRemoveMin_iff`, `PaperLib.natCount_eq_ncard_lt`,
  `PaperLib.hasSum_indicator_iff_hasSum_natNth`, `PaperLib.tsum_indicator_eq_tsum_natNth`,
  `PaperLib.IsSeqAbsSummable.comp_natNth`, `PaperLib.seqTsum_indicator_eq_seqTsum_natNth`).
* $\mathbb{N}$-rearrangements (`PaperLib.IsSeqAbsSummable.comp_equiv`,
  `PaperLib.IsSeqAbsSummable.comp_bijective`, `PaperLib.IsSeqAbsSummable.seqTsum_comp_equiv`,
  `PaperLib.IsSeqAbsSummable.seqTsum_comp_bijective`, `PaperLib.IsSeqAbsSummable.even`,
  `PaperLib.IsSeqAbsSummable.odd`, `PaperLib.IsSeqAbsSummable.seqTsum_eq_even_add_odd`) and
  non-vacuity / conditional-convergence sharpness witnesses.

## References

* B. J. Pettis, *On integration in vector spaces*, Trans. Amer. Math. Soc. **44** (1938), no. 2,
  277–304, doi:10.1090/s0002-9947-1938-1501970-8.
* C. Bessaga and A. Pełczyński, *On bases and unconditional convergence of series in Banach
  spaces*, Studia Math. **17** (1958), 151–164, doi:10.4064/sm-17-2-151-164.
* J. Elton, *Extremely weakly unconditionally convergent series*, Israel J. Math. **40** (1981),
  no. 3–4, 255–258, doi:10.1007/bf02761366.
* J. Diestel, *Sequences and Series in Banach Spaces*, Springer, 1984,
  doi:10.1007/978-1-4612-5200-9.
* V. Kadets and M. Kadets, *Rearrangements of Series in Banach Spaces*, American Mathematical
  Society, 1991, doi:10.1090/mmono/086.
* M. I. Kadets and V. M. Kadets, *Series in Banach Spaces*, Birkhäuser, 1996,
  doi:10.1007/978-3-0348-9196-7.
-/

public section

namespace PaperLib

open Filter
open scoped Topology

/-! ### Sequential partial sums and ordered convergence -/

section SeqPartialSum

section AddCommMonoid

variable {X : Type*} [AddCommMonoid X]

/-- The `n`-th sequential partial sum `∑ i ∈ Finset.range n, a i` of `a : ℕ → X`. -/
@[expose] def seqPartialSum (a : ℕ → X) (n : ℕ) : X := ∑ i ∈ Finset.range n, a i

theorem seqPartialSum_def (a : ℕ → X) (n : ℕ) :
    seqPartialSum a n = ∑ i ∈ Finset.range n, a i := rfl

@[simp, grind =] theorem seqPartialSum_zero (a : ℕ → X) : seqPartialSum a 0 = 0 := by
  simp [seqPartialSum]

/-- Successor recurrence `seqPartialSum a (n + 1) = seqPartialSum a n + a n`. -/
theorem seqPartialSum_succ (a : ℕ → X) (n : ℕ) :
    seqPartialSum a (n + 1) = seqPartialSum a n + a n := by
  simp [seqPartialSum, Finset.sum_range_succ]

@[simp] theorem seqPartialSum_one (a : ℕ → X) : seqPartialSum a 1 = a 0 := by
  simp [seqPartialSum]

@[simp] theorem seqPartialSum_zero_seq (n : ℕ) : seqPartialSum (fun _ ↦ (0 : X)) n = 0 := by
  simp [seqPartialSum]

/-- Sequential partial sums are additive in the sequence argument. -/
theorem seqPartialSum_add (a b : ℕ → X) (n : ℕ) :
    seqPartialSum (fun i ↦ a i + b i) n = seqPartialSum a n + seqPartialSum b n := by
  simp [seqPartialSum, Finset.sum_add_distrib]

/-- Sequential partial sums commute with distributive scalar multiplication. -/
theorem seqPartialSum_smul {M : Type*} [DistribSMul M X] (c : M) (a : ℕ → X) (n : ℕ) :
    seqPartialSum (fun i ↦ c • a i) n = c • seqPartialSum a n := by
  simp [seqPartialSum, Finset.smul_sum]

end AddCommMonoid

section AddCommGroup

variable {X : Type*} [AddCommGroup X]

/-- Sequential partial sums preserve subtraction in an additive commutative group. -/
theorem seqPartialSum_sub (a b : ℕ → X) (n : ℕ) :
    seqPartialSum (fun i ↦ a i - b i) n = seqPartialSum a n - seqPartialSum b n := by
  simp [seqPartialSum, Finset.sum_sub_distrib]

/-- Sequential partial sums commute with negation in an additive commutative group. -/
theorem seqPartialSum_neg (a : ℕ → X) (n : ℕ) :
    seqPartialSum (fun i ↦ -a i) n = -seqPartialSum a n := by
  simp [seqPartialSum, Finset.sum_neg_distrib]

end AddCommGroup

/-- Triangle inequality for sequential partial sums: `‖seqPartialSum a n‖ ≤ ∑ i < n, ‖a i‖`
(expressed via `seqPartialSum`). -/
theorem norm_seqPartialSum_le {X : Type*} [SeminormedAddCommGroup X] (a : ℕ → X) (n : ℕ) :
    ‖seqPartialSum a n‖ ≤ seqPartialSum (fun i ↦ ‖a i‖) n :=
  norm_sum_le (Finset.range n) a

end SeqPartialSum

section SeqConvergence

section TopologicalAddCommMonoid

variable {X : Type*} [AddCommMonoid X] [TopologicalSpace X]

/-- Sequential ordered convergence: `seqPartialSum a n` tends to `s` along `Filter.atTop`. -/
@[expose] def HasSeqSum (a : ℕ → X) (s : X) : Prop :=
  Filter.Tendsto (seqPartialSum a) Filter.atTop (𝓝 s)

theorem hasSeqSum_def (a : ℕ → X) (s : X) :
    HasSeqSum a s ↔ Filter.Tendsto (seqPartialSum a) Filter.atTop (𝓝 s) := Iff.rfl

@[simp, grind =] theorem hasSeqSum_iff (a : ℕ → X) (s : X) :
    HasSeqSum a s ↔ Filter.Tendsto (seqPartialSum a) Filter.atTop (𝓝 s) := Iff.rfl

/-- Sequential ordered summability: `seqPartialSum a` converges to some limit in `X`. -/
@[expose] def IsSeqSummable (a : ℕ → X) : Prop := ∃ s, HasSeqSum a s

theorem isSeqSummable_def (a : ℕ → X) : IsSeqSummable a ↔ ∃ s, HasSeqSum a s := Iff.rfl

@[grind =] theorem isSeqSummable_iff (a : ℕ → X) :
    IsSeqSummable a ↔ ∃ s, Filter.Tendsto (seqPartialSum a) Filter.atTop (𝓝 s) := Iff.rfl

/-- A sequential convergence witness `HasSeqSum a s` implies `IsSeqSummable a`. -/
theorem HasSeqSum.isSeqSummable {a : ℕ → X} {s : X} (h : HasSeqSum a s) : IsSeqSummable a :=
  ⟨s, h⟩

/-- The sequential sum `Filter.limUnder Filter.atTop (seqPartialSum a)` (arbitrary when
`¬ IsSeqSummable a`; equality theorems require convergence hypotheses). -/
noncomputable def seqTsum (a : ℕ → X) : X := Filter.limUnder Filter.atTop (seqPartialSum a)

theorem seqTsum_def (a : ℕ → X) :
    seqTsum a = Filter.limUnder Filter.atTop (seqPartialSum a) := by rfl

end TopologicalAddCommMonoid

/-- Sequential absolute summability: `IsSeqSummable (fun i ↦ ‖a i‖)`. -/
@[expose] def IsSeqAbsSummable {X : Type*} [SeminormedAddCommGroup X] (a : ℕ → X) : Prop :=
  IsSeqSummable fun i ↦ ‖a i‖

theorem isSeqAbsSummable_def {X : Type*} [SeminormedAddCommGroup X] (a : ℕ → X) :
    IsSeqAbsSummable a ↔ IsSeqSummable fun i ↦ ‖a i‖ := Iff.rfl

@[simp, grind =] theorem isSeqAbsSummable_iff {X : Type*} [SeminormedAddCommGroup X]
    (a : ℕ → X) : IsSeqAbsSummable a ↔ IsSeqSummable fun i ↦ ‖a i‖ := Iff.rfl

end SeqConvergence

/-! ### Bridges to `HasSum`/`Summable`/`tsum` and algebraic rules -/

section BridgesAndAlgebra

section TopologicalAddCommMonoid

variable {X : Type*} [AddCommMonoid X] [TopologicalSpace X]

/-- Uniqueness of sequential limits in a `T2Space`. -/
theorem HasSeqSum.unique [T2Space X] {a : ℕ → X} {s₁ s₂ : X}
    (h₁ : HasSeqSum a s₁) (h₂ : HasSeqSum a s₂) : s₁ = s₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Unconditional convergence `HasSum a s` implies sequential convergence `HasSeqSum a s`. -/
theorem HasSum.hasSeqSum {a : ℕ → X} {s : X} (h : HasSum a s) : HasSeqSum a s :=
  h.tendsto_sum_nat

/-- Unconditional summability `Summable a` implies sequential summability `IsSeqSummable a`. -/
theorem Summable.isSeqSummable {a : ℕ → X} (h : Summable a) : IsSeqSummable a :=
  ⟨_, HasSum.hasSeqSum h.hasSum⟩

/-- If `HasSeqSum a s` in a `T2Space`, then `seqTsum a = s`. -/
theorem HasSeqSum.seqTsum_eq [T2Space X] {a : ℕ → X} {s : X} (h : HasSeqSum a s) :
    seqTsum a = s := h.limUnder_eq

/-- If `a` is sequentially summable, then `a` converges sequentially to `seqTsum a`. -/
theorem IsSeqSummable.hasSeqSum_seqTsum {a : ℕ → X} (h : IsSeqSummable a) :
    HasSeqSum a (seqTsum a) := tendsto_nhds_limUnder (X := X) h

/-- For an unconditionally summable sequence in a `T2Space`, `seqTsum a = ∑' i, a i`. -/
theorem Summable.seqTsum_eq_tsum [T2Space X] {a : ℕ → X} (h : Summable a) :
    seqTsum a = ∑' i, a i := (HasSum.hasSeqSum h.hasSum).seqTsum_eq.trans h.hasSum.tsum_eq.symm

/-- The zero sequence has sequential sum `0`. -/
theorem hasSeqSum_zero : HasSeqSum (fun _ : ℕ ↦ (0 : X)) 0 :=
  tendsto_const_nhds.congr fun n ↦ (seqPartialSum_zero_seq (X := X) n).symm

/-- The zero sequence is sequentially summable. -/
theorem isSeqSummable_zero : IsSeqSummable (fun _ : ℕ ↦ (0 : X)) := hasSeqSum_zero.isSeqSummable

/-- In a `T2Space`, the sequential sum of the zero sequence is `0`. -/
theorem seqTsum_zero [T2Space X] : seqTsum (fun _ : ℕ ↦ (0 : X)) = 0 :=
  hasSeqSum_zero.seqTsum_eq

/-- Termwise addition preserves `HasSeqSum` when addition is continuous. -/
theorem HasSeqSum.add [ContinuousAdd X] {a b : ℕ → X} {s₁ s₂ : X} (ha : HasSeqSum a s₁)
    (hb : HasSeqSum b s₂) : HasSeqSum (fun i ↦ a i + b i) (s₁ + s₂) :=
  (Filter.Tendsto.add ha hb).congr fun n ↦ (seqPartialSum_add a b n).symm

/-- Termwise addition preserves `IsSeqSummable` when addition is continuous. -/
theorem IsSeqSummable.add [ContinuousAdd X] {a b : ℕ → X}
    (ha : IsSeqSummable a) (hb : IsSeqSummable b) : IsSeqSummable (fun i ↦ a i + b i) :=
  let ⟨_, ha⟩ := ha; let ⟨_, hb⟩ := hb; (ha.add hb).isSeqSummable

/-- In a `T2Space` with continuous addition, `seqTsum` is additive on summable sequences. -/
theorem IsSeqSummable.seqTsum_add [ContinuousAdd X] [T2Space X] {a b : ℕ → X}
    (ha : IsSeqSummable a) (hb : IsSeqSummable b) :
    seqTsum (fun i ↦ a i + b i) = seqTsum a + seqTsum b :=
  (ha.hasSeqSum_seqTsum.add hb.hasSeqSum_seqTsum).seqTsum_eq

/-- Constant scalar multiplication preserves `HasSeqSum` under `ContinuousConstSMul`. -/
theorem HasSeqSum.const_smul {M : Type*} [DistribSMul M X] [ContinuousConstSMul M X]
    {a : ℕ → X} {s : X} (ha : HasSeqSum a s) (c : M) :
    HasSeqSum (fun i ↦ c • a i) (c • s) :=
  (Filter.Tendsto.const_smul ha c).congr fun n ↦ (seqPartialSum_smul c a n).symm

/-- Constant scalar multiplication preserves `IsSeqSummable` under `ContinuousConstSMul`. -/
theorem IsSeqSummable.const_smul {M : Type*} [DistribSMul M X] [ContinuousConstSMul M X]
    {a : ℕ → X} (ha : IsSeqSummable a) (c : M) : IsSeqSummable (fun i ↦ c • a i) :=
  let ⟨_, ha⟩ := ha; (ha.const_smul c).isSeqSummable

/-- In a `T2Space` with continuous scalar multiplication, `seqTsum` commutes with `c • ·`. -/
theorem IsSeqSummable.seqTsum_const_smul {M : Type*} [DistribSMul M X] [ContinuousConstSMul M X]
    [T2Space X] {a : ℕ → X} (ha : IsSeqSummable a) (c : M) :
    seqTsum (fun i ↦ c • a i) = c • seqTsum a :=
  (ha.hasSeqSum_seqTsum.const_smul c).seqTsum_eq

end TopologicalAddCommMonoid

section TopologicalAddCommGroup

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X]

/-- Termwise negation preserves `HasSeqSum` when negation is continuous. -/
theorem HasSeqSum.neg [ContinuousNeg X] {a : ℕ → X} {s : X} (ha : HasSeqSum a s) :
    HasSeqSum (fun i ↦ -a i) (-s) :=
  (Filter.Tendsto.neg ha).congr fun n ↦ (seqPartialSum_neg a n).symm

/-- Termwise negation preserves `IsSeqSummable` when negation is continuous. -/
theorem IsSeqSummable.neg [ContinuousNeg X] {a : ℕ → X} (ha : IsSeqSummable a) :
    IsSeqSummable (fun i ↦ -a i) :=
  let ⟨_, ha⟩ := ha; ha.neg.isSeqSummable

/-- In a `T2Space` with continuous negation, `seqTsum` commutes with negation. -/
theorem IsSeqSummable.seqTsum_neg [ContinuousNeg X] [T2Space X] {a : ℕ → X}
    (ha : IsSeqSummable a) : seqTsum (fun i ↦ -a i) = -seqTsum a :=
  ha.hasSeqSum_seqTsum.neg.seqTsum_eq

/-- Termwise subtraction preserves `HasSeqSum` when subtraction is continuous. -/
theorem HasSeqSum.sub [ContinuousSub X] {a b : ℕ → X} {s₁ s₂ : X} (ha : HasSeqSum a s₁)
    (hb : HasSeqSum b s₂) : HasSeqSum (fun i ↦ a i - b i) (s₁ - s₂) :=
  (Filter.Tendsto.sub ha hb).congr fun n ↦ (seqPartialSum_sub a b n).symm

/-- Termwise subtraction preserves `IsSeqSummable` when subtraction is continuous. -/
theorem IsSeqSummable.sub [ContinuousSub X] {a b : ℕ → X}
    (ha : IsSeqSummable a) (hb : IsSeqSummable b) : IsSeqSummable (fun i ↦ a i - b i) :=
  let ⟨_, ha⟩ := ha; let ⟨_, hb⟩ := hb; (ha.sub hb).isSeqSummable

/-- In a `T2Space` with continuous subtraction, `seqTsum` preserves subtraction. -/
theorem IsSeqSummable.seqTsum_sub [ContinuousSub X] [T2Space X] {a b : ℕ → X}
    (ha : IsSeqSummable a) (hb : IsSeqSummable b) :
    seqTsum (fun i ↦ a i - b i) = seqTsum a - seqTsum b :=
  (ha.hasSeqSum_seqTsum.sub hb.hasSeqSum_seqTsum).seqTsum_eq

end TopologicalAddCommGroup

end BridgesAndAlgebra

/-! ### Non-negative real series, direct comparison, Banach completeness, and tails -/

section NonnegComparisonAndBanach

/-- Partial sums of a non-negative sequence in an ordered monoid are monotone. -/
theorem monotone_seqPartialSum_of_nonneg {X : Type*} [AddCommMonoid X] [PartialOrder X]
    [IsOrderedAddMonoid X] {u : ℕ → X} (hu : ∀ i, 0 ≤ u i) : Monotone (seqPartialSum u) :=
  fun _ _ hmn ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun i _ _ ↦ hu i

/-- For a non-negative real sequence, sequential summability coincides with `Summable`. -/
theorem isSeqSummable_iff_summable_of_nonneg {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) :
    IsSeqSummable u ↔ Summable u :=
  exists_congr fun s ↦ (hasSum_iff_tendsto_nat_of_nonneg hu s).symm

/-- A non-negative real sequence with bounded partial sums is sequentially summable. -/
theorem isSeqSummable_of_bddAbove_seqPartialSum {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) {C : ℝ}
    (hC : ∀ n, seqPartialSum u n ≤ C) : IsSeqSummable u :=
  Summable.isSeqSummable (summable_of_sum_range_le hu hC)

/-- Any partial sum of a summable non-negative real sequence is at most `∑' i, u i`. -/
theorem seqPartialSum_le_tsum_of_nonneg {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hsum : Summable u) (n : ℕ) : seqPartialSum u n ≤ ∑' i, u i :=
  hsum.sum_le_tsum (Finset.range n) fun i _ ↦ hu i

/-- Any partial sum of a sequentially summable non-negative real sequence is at most `seqTsum u`. -/
theorem seqPartialSum_le_seqTsum_of_nonneg {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hsum : IsSeqSummable u) (n : ℕ) : seqPartialSum u n ≤ seqTsum u := by
  have hs : Summable u := (isSeqSummable_iff_summable_of_nonneg hu).mp hsum
  rw [Summable.seqTsum_eq_tsum hs]
  exact seqPartialSum_le_tsum_of_nonneg hu hs n

section Seminormed

variable {X : Type*} [SeminormedAddCommGroup X]

/-- Sequential absolute summability of `a` coincides with `Summable (fun i ↦ ‖a i‖)`. -/
theorem isSeqAbsSummable_iff_summable_norm (a : ℕ → X) :
    IsSeqAbsSummable a ↔ Summable fun i ↦ ‖a i‖ :=
  isSeqSummable_iff_summable_of_nonneg fun i ↦ norm_nonneg (a i)

/-- For sequentially absolutely summable `a`, `seqTsum (fun i ↦ ‖a i‖) = ∑' i, ‖a i‖`. -/
theorem seqTsum_norm_eq_tsum_norm {a : ℕ → X} (ha : IsSeqAbsSummable a) :
    seqTsum (fun i ↦ ‖a i‖) = ∑' i, ‖a i‖ :=
  Summable.seqTsum_eq_tsum ((isSeqAbsSummable_iff_summable_norm a).mp ha)

/-- Direct comparison test for sequential absolute summability. -/
theorem IsSeqAbsSummable.of_norm_le {Y : Type*} [SeminormedAddCommGroup Y]
    {a : ℕ → X} {b : ℕ → Y} (h : ∀ i, ‖a i‖ ≤ ‖b i‖) (hb : IsSeqAbsSummable b) :
    IsSeqAbsSummable a := by
  rw [isSeqAbsSummable_iff_summable_norm] at hb ⊢
  exact Summable.of_nonneg_of_le (fun i ↦ norm_nonneg (a i)) h hb

/-- Direct comparison inequality for norm series sums of sequentially absolutely summable
sequences. -/
theorem IsSeqAbsSummable.seqTsum_norm_le_of_norm_le {Y : Type*} [SeminormedAddCommGroup Y]
    {a : ℕ → X} {b : ℕ → Y} (h : ∀ i, ‖a i‖ ≤ ‖b i‖) (hb : IsSeqAbsSummable b) :
    seqTsum (fun i ↦ ‖a i‖) ≤ seqTsum (fun i ↦ ‖b i‖) := by
  have ha : IsSeqAbsSummable a := hb.of_norm_le h
  rw [seqTsum_norm_eq_tsum_norm ha, seqTsum_norm_eq_tsum_norm hb]
  exact ((isSeqAbsSummable_iff_summable_norm a).mp ha).tsum_le_tsum h
    ((isSeqAbsSummable_iff_summable_norm b).mp hb)

/-- In a complete seminormed group, sequential absolute summability implies `Summable`. -/
theorem IsSeqAbsSummable.summable [CompleteSpace X] {a : ℕ → X} (ha : IsSeqAbsSummable a) :
    Summable a := Summable.of_norm ((isSeqAbsSummable_iff_summable_norm a).mp ha)

/-- In a complete seminormed group, sequential absolute summability implies `IsSeqSummable`. -/
theorem IsSeqAbsSummable.isSeqSummable [CompleteSpace X] {a : ℕ → X} (ha : IsSeqAbsSummable a) :
    IsSeqSummable a := Summable.isSeqSummable ha.summable

end Seminormed

section Banach

variable {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]

/-- In a complete normed group, `seqTsum a = ∑' i, a i` for sequentially absolutely summable `a`.
-/
theorem IsSeqAbsSummable.seqTsum_eq_tsum {a : ℕ → X} (ha : IsSeqAbsSummable a) :
    seqTsum a = ∑' i, a i := Summable.seqTsum_eq_tsum ha.summable

/-- Infinite triangle inequality `‖seqTsum a‖ ≤ seqTsum (fun i ↦ ‖a i‖)` in a complete
normed group. -/
theorem IsSeqAbsSummable.norm_seqTsum_le {a : ℕ → X} (ha : IsSeqAbsSummable a) :
    ‖seqTsum a‖ ≤ seqTsum (fun i ↦ ‖a i‖) := by
  rw [ha.seqTsum_eq_tsum, seqTsum_norm_eq_tsum_norm ha]
  exact norm_tsum_le_tsum_norm ((isSeqAbsSummable_iff_summable_norm a).mp ha)

end Banach

private theorem indicator_eq_extend_zero_of_range {X : Type*} [AddCommMonoid X]
    (f : ℕ → X) {S : Set ℕ} {g : ℕ → ℕ}
    (hg : Function.Injective g) (hr : Set.range g = S) :
    S.indicator f = Function.extend g (fun n ↦ f (g n)) 0 := by
  ext i
  by_cases hi : i ∈ S
  · obtain ⟨n, rfl⟩ := (by rwa [hr] : i ∈ Set.range g)
    rw [Set.indicator_of_mem hi, hg.extend_apply]
  · have hnir : i ∉ Set.range g := by rwa [hr]
    rw [Set.indicator_of_notMem hi, Function.extend_apply' _ _ _ hnir, Pi.zero_apply]

private theorem hasSum_indicator_iff_of_range {X : Type*} [AddCommMonoid X] [TopologicalSpace X]
    (f : ℕ → X) {S : Set ℕ} {g : ℕ → ℕ}
    (hg : Function.Injective g) (hr : Set.range g = S) {L : X} :
    HasSum (S.indicator f) L ↔ HasSum (fun n : ℕ ↦ f (g n)) L := by
  rw [indicator_eq_extend_zero_of_range f hg hr]
  exact hasSum_extend_zero hg

private theorem tsum_indicator_of_range {X : Type*} [AddCommMonoid X] [TopologicalSpace X]
    (f : ℕ → X) {S : Set ℕ} {g : ℕ → ℕ}
    (hg : Function.Injective g) (hr : Set.range g = S) :
    (∑' i : ℕ, S.indicator f i) = ∑' n : ℕ, f (g n) := by
  rw [indicator_eq_extend_zero_of_range f hg hr]
  exact tsum_extend_zero hg (fun n ↦ f (g n))

/-- The infinite sum of `(Set.Ici n₀).indicator f` over `ℕ` equals `∑' k, f (k + n₀)`. -/
theorem tsum_indicator_Ici_eq_tsum_add {X : Type*} [AddCommMonoid X] [TopologicalSpace X]
    (f : ℕ → X) (n₀ : ℕ) :
    (∑' j : ℕ, (Set.Ici n₀).indicator f j) = ∑' k : ℕ, f (k + n₀) :=
  tsum_indicator_of_range f (add_left_injective n₀) <| Set.ext fun _ ↦
    ⟨fun ⟨k, hk⟩ ↦ hk ▸ Nat.le_add_left n₀ k,
      fun hj ↦ let ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hj; ⟨k, hk.symm⟩⟩

/-- For sequentially absolutely summable `a` and `ε > 0`, some tail satisfies
`∑' k, ‖a (k + n₀)‖ < ε`. -/
theorem IsSeqAbsSummable.exists_tsum_norm_add_lt {X : Type*} [SeminormedAddCommGroup X]
    {a : ℕ → X} (ha : IsSeqAbsSummable a) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∑' k : ℕ, ‖a (k + n₀)‖ < ε := by
  have hsum : Summable fun i ↦ ‖a i‖ := (isSeqAbsSummable_iff_summable_norm a).mp ha
  have htend :
      Filter.Tendsto (seqPartialSum fun i ↦ ‖a i‖) Filter.atTop (𝓝 (∑' i, ‖a i‖)) :=
    Summable.seqTsum_eq_tsum hsum ▸ ha.hasSeqSum_seqTsum
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp htend ε hε
  have hdist := hn₀ n₀ le_rfl
  rw [Real.dist_eq, seqPartialSum_def, abs_sub_lt_iff] at hdist
  have hsplit := hsum.sum_add_tsum_nat_add n₀
  exact ⟨n₀, by linarith [hdist.2]⟩

/-- For sequentially absolutely summable `a` and `ε > 0`, some indicator tail over `Set.Ici n₀`
has norm sum strictly less than `ε`. -/
theorem IsSeqAbsSummable.exists_tsum_norm_Ici_lt {X : Type*} [SeminormedAddCommGroup X]
    {a : ℕ → X} (ha : IsSeqAbsSummable a) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∑' j : ℕ, ‖(Set.Ici n₀).indicator a j‖ < ε := by
  obtain ⟨n₀, hn₀⟩ := ha.exists_tsum_norm_add_lt hε
  exact ⟨n₀, by simpa only [norm_indicator_eq_indicator_norm, tsum_indicator_Ici_eq_tsum_add]⟩

end NonnegComparisonAndBanach

/-! ### Canonical `Set.indicator` splitting lemmas -/

section IndicatorSplitting

/-- Finite partial sum decomposition along `S : Set ℕ` and its complement `Sᶜ`. -/
theorem seqPartialSum_indicator_add_compl {X : Type*} [AddCommMonoid X]
    (S : Set ℕ) (a : ℕ → X) (n : ℕ) :
    seqPartialSum (S.indicator a) n + seqPartialSum (Sᶜ.indicator a) n = seqPartialSum a n := by
  rw [← seqPartialSum_add]
  simp_rw [Set.indicator_self_add_compl_apply]

/-- If `S.indicator a` and `Sᶜ.indicator a` converge sequentially, `a` converges to their sum. -/
theorem HasSeqSum.of_indicator_compl {X : Type*} [AddCommMonoid X] [TopologicalSpace X]
    [ContinuousAdd X] {a : ℕ → X} {S : Set ℕ} {s₁ s₂ : X}
    (hS : HasSeqSum (S.indicator a) s₁) (hSc : HasSeqSum (Sᶜ.indicator a) s₂) :
    HasSeqSum a (s₁ + s₂) :=
  (Filter.Tendsto.add hS hSc).congr fun n ↦ seqPartialSum_indicator_add_compl S a n

/-- If `S.indicator a` and `Sᶜ.indicator a` are sequentially summable, then so is `a`. -/
theorem IsSeqSummable.of_indicator_compl {X : Type*} [AddCommMonoid X] [TopologicalSpace X]
    [ContinuousAdd X] {a : ℕ → X} {S : Set ℕ}
    (hS : IsSeqSummable (S.indicator a)) (hSc : IsSeqSummable (Sᶜ.indicator a)) :
    IsSeqSummable a :=
  let ⟨_, hS⟩ := hS; let ⟨_, hSc⟩ := hSc; (hS.of_indicator_compl hSc).isSeqSummable

/-- In a `T2Space` with continuous addition, `seqTsum` splits additively across `S` and `Sᶜ`. -/
theorem seqTsum_eq_add_indicator_compl {X : Type*} [AddCommMonoid X] [TopologicalSpace X]
    [ContinuousAdd X] [T2Space X] {a : ℕ → X} {S : Set ℕ}
    (hS : IsSeqSummable (S.indicator a)) (hSc : IsSeqSummable (Sᶜ.indicator a)) :
    seqTsum a = seqTsum (S.indicator a) + seqTsum (Sᶜ.indicator a) :=
  (hS.hasSeqSum_seqTsum.of_indicator_compl hSc.hasSeqSum_seqTsum).seqTsum_eq

/-- Restricting a sequentially absolutely summable sequence by `S.indicator` preserves it. -/
theorem IsSeqAbsSummable.indicator {X : Type*} [SeminormedAddCommGroup X]
    {a : ℕ → X} (ha : IsSeqAbsSummable a) (S : Set ℕ) : IsSeqAbsSummable (S.indicator a) :=
  ha.of_norm_le fun i ↦ by
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using norm_indicator_le_norm_self a i

/-- Restricting a sequentially absolutely summable sequence to `Sᶜ` preserves it. -/
theorem IsSeqAbsSummable.indicator_compl {X : Type*} [SeminormedAddCommGroup X]
    {a : ℕ → X} (ha : IsSeqAbsSummable a) (S : Set ℕ) : IsSeqAbsSummable (Sᶜ.indicator a) :=
  ha.indicator Sᶜ

/-- `a` is sequentially absolutely summable iff both `S.indicator a` and `Sᶜ.indicator a` are. -/
theorem isSeqAbsSummable_iff_indicator_and_compl {X : Type*} [SeminormedAddCommGroup X]
    (S : Set ℕ) (a : ℕ → X) :
    IsSeqAbsSummable a ↔
      IsSeqAbsSummable (S.indicator a) ∧ IsSeqAbsSummable (Sᶜ.indicator a) := by
  refine ⟨fun ha ↦ ⟨ha.indicator S, ha.indicator_compl S⟩, fun ⟨hS, hSc⟩ ↦ ?_⟩
  have hsum_add : Summable fun i ↦ ‖S.indicator a i‖ + ‖Sᶜ.indicator a i‖ :=
    (isSeqSummable_iff_summable_of_nonneg fun i ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)).mp
      (IsSeqSummable.add hS hSc)
  rw [isSeqAbsSummable_iff_summable_norm]
  refine Summable.of_nonneg_of_le (fun i ↦ norm_nonneg (a i)) (fun i ↦ ?_) hsum_add
  calc
    ‖a i‖ = ‖S.indicator a i + Sᶜ.indicator a i‖ := by
      rw [Set.indicator_self_add_compl_apply]
    _ ≤ ‖S.indicator a i‖ + ‖Sᶜ.indicator a i‖ := norm_add_le _ _

/-- In a complete normed group, `seqTsum` splits additively across `S` and `Sᶜ` for sequentially
absolutely summable `a`. -/
theorem IsSeqAbsSummable.seqTsum_eq_add_indicator_compl {X : Type*} [NormedAddCommGroup X]
    [CompleteSpace X] {a : ℕ → X} (ha : IsSeqAbsSummable a) (S : Set ℕ) :
    seqTsum a = seqTsum (S.indicator a) + seqTsum (Sᶜ.indicator a) :=
  PaperLib.seqTsum_eq_add_indicator_compl (ha.indicator S).isSeqSummable
    (ha.indicator_compl S).isSeqSummable

/-- Monotonicity of norm indicator sums with respect to subset inclusion `S ⊆ T`. -/
theorem IsSeqAbsSummable.tsum_indicator_norm_le_of_subset {X : Type*} [SeminormedAddCommGroup X]
    {a : ℕ → X} (ha : IsSeqAbsSummable a) {S T : Set ℕ} (hST : S ⊆ T) :
    (∑' i : ℕ, ‖S.indicator a i‖) ≤ ∑' i : ℕ, ‖T.indicator a i‖ :=
  ((isSeqAbsSummable_iff_summable_norm _).mp (ha.indicator S)).tsum_le_tsum
    (fun i ↦ norm_indicator_le_of_subset hST a i)
    ((isSeqAbsSummable_iff_summable_norm _).mp (ha.indicator T))

end IndicatorSplitting

/-! ### Punctured sequence and single-index removal -/

section PuncturedSequence

/-- Sequence obtained from `a : ℕ → X` by deleting the entry at index `k₀ : ℕ`. -/
@[expose] def puncturedSeq {X : Type*} (a : ℕ → X) (k₀ : ℕ) (i : ℕ) : X :=
  if i < k₀ then a i else a (i + 1)

theorem puncturedSeq_def {X : Type*} (a : ℕ → X) (k₀ i : ℕ) :
    puncturedSeq a k₀ i = if i < k₀ then a i else a (i + 1) := rfl

@[simp, grind =] theorem puncturedSeq_of_lt {X : Type*} (a : ℕ → X) {k₀ i : ℕ}
    (hi : i < k₀) : puncturedSeq a k₀ i = a i := by simp [puncturedSeq, hi]

@[simp, grind =] theorem puncturedSeq_of_le {X : Type*} (a : ℕ → X) {k₀ i : ℕ}
    (hi : k₀ ≤ i) : puncturedSeq a k₀ i = a (i + 1) := by simp [puncturedSeq, not_lt_of_ge hi]

/-- Position map sending `m ≠ k₀` into the punctured sequence (`m` if `< k₀`, else `m - 1`).
-/
@[expose] def puncturedIndex (k₀ m : ℕ) : ℕ := if m < k₀ then m else m - 1

theorem puncturedIndex_def (k₀ m : ℕ) :
    puncturedIndex k₀ m = if m < k₀ then m else m - 1 := rfl

@[simp, grind =] theorem puncturedIndex_of_lt {k₀ m : ℕ} (hm : m < k₀) :
    puncturedIndex k₀ m = m := by simp [puncturedIndex, hm]

@[simp, grind =] theorem puncturedIndex_of_le {k₀ m : ℕ} (hm : k₀ ≤ m) :
    puncturedIndex k₀ m = m - 1 := by simp [puncturedIndex, not_lt_of_ge hm]

/-- Evaluating `puncturedSeq a k₀` at `puncturedIndex k₀ m` recovers `a m` when `m ≠ k₀`. -/
theorem puncturedSeq_puncturedIndex {X : Type*} (a : ℕ → X) {k₀ m : ℕ} (hm : m ≠ k₀) :
    puncturedSeq a k₀ (puncturedIndex k₀ m) = a m := by
  rcases lt_or_gt_of_ne hm with hlt | hgt
  · rw [puncturedIndex_of_lt hlt, puncturedSeq_of_lt a hlt]
  · rw [puncturedIndex_of_le hgt.le, puncturedSeq_of_le a (Nat.le_sub_one_of_lt hgt),
      Nat.sub_add_cancel (Nat.one_le_of_lt hgt)]

/-- Canonical equivalence `{m : ℕ // m ≠ k₀} ≃ ℕ` matching `puncturedIndex k₀`. -/
@[expose] def puncturedEquiv (k₀ : ℕ) : {m : ℕ // m ≠ k₀} ≃ ℕ where
  toFun m := puncturedIndex k₀ m.1
  invFun i := ⟨if i < k₀ then i else i + 1, by split_ifs <;> omega⟩
  left_inv m := by
    ext; rcases lt_or_gt_of_ne m.2 with hlt | hgt
    · simp [hlt]
    · simp [hgt.le, not_lt_of_ge (Nat.le_sub_one_of_lt hgt),
        Nat.sub_add_cancel (Nat.one_le_of_lt hgt)]
  right_inv i := by
    by_cases hi : i < k₀
    · simp [hi]
    · simp [hi, show k₀ ≤ i + 1 by omega]

@[simp] theorem puncturedEquiv_apply (k₀ : ℕ) (m : {m : ℕ // m ≠ k₀}) :
    puncturedEquiv k₀ m = puncturedIndex k₀ m.1 := rfl

@[simp] theorem puncturedEquiv_symm_apply_coe (k₀ i : ℕ) :
    ((puncturedEquiv k₀).symm i : ℕ) = if i < k₀ then i else i + 1 := rfl

private theorem seqPartialSum_indicator_singleton_of_gt {X : Type*} [AddCommMonoid X]
    (a : ℕ → X) {k₀ n : ℕ} (hn : k₀ + 1 ≤ n) :
    seqPartialSum (({k₀} : Set ℕ).indicator a) n = a k₀ := by
  rw [seqPartialSum_def, Finset.sum_eq_single_of_mem k₀ (Finset.mem_range.mpr hn)]
  · exact Set.indicator_of_mem (Set.mem_singleton k₀) a
  · exact fun i _ hi ↦ Set.indicator_of_notMem (by simpa using hi) a

/-- Any singleton indicator sequence `{k₀}.indicator a` has sequential sum `a k₀`. -/
theorem hasSeqSum_indicator_singleton {X : Type*} [AddCommMonoid X] [TopologicalSpace X]
    (a : ℕ → X) (k₀ : ℕ) : HasSeqSum (({k₀} : Set ℕ).indicator a) (a k₀) := by
  rw [hasSeqSum_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (k₀ + 1)] with n hn
  exact (seqPartialSum_indicator_singleton_of_gt a hn).symm

/-- Any singleton indicator sequence `{k₀}.indicator a` has sequential sum `a k₀`. -/
theorem seqTsum_indicator_singleton {X : Type*} [AddCommMonoid X] [TopologicalSpace X]
    [T2Space X] (a : ℕ → X) (k₀ : ℕ) : seqTsum (({k₀} : Set ℕ).indicator a) = a k₀ :=
  (hasSeqSum_indicator_singleton a k₀).seqTsum_eq

@[simp, grind =] theorem seqTsum_pi_single {X : Type*} [AddCommMonoid X] [TopologicalSpace X]
    [T2Space X] (k₀ : ℕ) (x : X) : seqTsum (Pi.single k₀ x) = x := by
  simpa only [Set.indicator_singleton] using seqTsum_indicator_singleton (fun _ ↦ x) k₀

private theorem seqPartialSum_indicator_compl_singleton_of_le {X : Type*} [AddCommMonoid X]
    (a : ℕ → X) {k₀ n : ℕ} (hn : k₀ ≤ n) :
    seqPartialSum (({k₀} : Set ℕ)ᶜ.indicator a) (n + 1) =
      seqPartialSum (puncturedSeq a k₀) n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [seqPartialSum_succ, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr rfl), add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlt : i < k₀ := Finset.mem_range.mp hi
    rw [Set.indicator_of_mem (Set.mem_compl hlt.ne), puncturedSeq_of_lt a hlt]
  | succ m hm ih =>
    rw [seqPartialSum_succ, ih, seqPartialSum_succ,
      Set.indicator_of_mem (Set.mem_compl (by omega : m + 1 ≠ k₀)), puncturedSeq_of_le a hm]

/-- Puncturing a sequence at `k₀` preserves sequential absolute summability. -/
theorem isSeqAbsSummable_puncturedSeq_iff {X : Type*} [SeminormedAddCommGroup X]
    (a : ℕ → X) (k₀ : ℕ) :
    IsSeqAbsSummable (puncturedSeq a k₀) ↔ IsSeqAbsSummable a := by
  have hp : (fun i ↦ ‖puncturedSeq a k₀ i‖) = puncturedSeq (fun i ↦ ‖a i‖) k₀ := by
    ext i; simp only [puncturedSeq_def]; split_ifs <;> rfl
  have hev : (fun n ↦
      seqPartialSum (({k₀} : Set ℕ)ᶜ.indicator (fun i ↦ ‖a i‖)) (n + 1)) =ᶠ[atTop]
      seqPartialSum (fun i ↦ ‖puncturedSeq a k₀ i‖) := by
    rw [hp]
    filter_upwards [eventually_ge_atTop k₀] with n hn
    exact seqPartialSum_indicator_compl_singleton_of_le _ hn
  have hcompl : IsSeqAbsSummable (({k₀} : Set ℕ)ᶜ.indicator a) ↔
      IsSeqAbsSummable (puncturedSeq a k₀) := by
    simp only [isSeqAbsSummable_iff, norm_indicator_eq_indicator_norm]
    refine exists_congr fun s ↦ ?_
    rw [hasSeqSum_iff, hasSeqSum_iff, ← tendsto_add_atTop_iff_nat 1]
    exact Filter.tendsto_congr' hev
  have hsing : IsSeqAbsSummable (({k₀} : Set ℕ).indicator a) := by
    simpa only [isSeqAbsSummable_iff, norm_indicator_eq_indicator_norm] using
      (hasSeqSum_indicator_singleton (fun i ↦ ‖a i‖) k₀).isSeqSummable
  rw [isSeqAbsSummable_iff_indicator_and_compl {k₀} a, hcompl]
  exact ⟨fun h ↦ ⟨hsing, h⟩, fun h ↦ h.2⟩

/-- Shifting `atTop` on `ℕ` by `1` identifies `seqTsum` of `{k₀}ᶜ.indicator a` with
`seqTsum (puncturedSeq a k₀)`. -/
theorem seqTsum_indicator_compl_singleton {X : Type*} [AddCommMonoid X] [TopologicalSpace X]
    (a : ℕ → X) (k₀ : ℕ) :
    seqTsum (({k₀} : Set ℕ)ᶜ.indicator a) = seqTsum (puncturedSeq a k₀) := by
  have hmap_shift : Filter.map (· + 1 : ℕ → ℕ) Filter.atTop = Filter.atTop := by
    ext s
    simp only [Filter.mem_map, Filter.mem_atTop_sets, Set.mem_preimage]
    exact ⟨fun ⟨N, hN⟩ ↦ ⟨N + 1, fun m hm ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
      exact hN k (by omega)⟩, fun ⟨M, hM⟩ ↦ ⟨M, fun k hk ↦ hM (k + 1) (by omega)⟩⟩
  have hev :
      (fun n ↦ seqPartialSum (({k₀} : Set ℕ)ᶜ.indicator a) (n + 1)) =ᶠ[Filter.atTop]
        seqPartialSum (puncturedSeq a k₀) := by
    filter_upwards [Filter.eventually_ge_atTop k₀] with n hn
    exact seqPartialSum_indicator_compl_singleton_of_le a hn
  have hmap : Filter.map (seqPartialSum (({k₀} : Set ℕ)ᶜ.indicator a)) Filter.atTop =
      Filter.map (seqPartialSum (puncturedSeq a k₀)) Filter.atTop := by
    nth_rw 1 [← hmap_shift, Filter.map_map]
    exact Filter.map_congr hev
  dsimp [seqTsum, Filter.limUnder]
  rw [hmap]

/-- Single-index deletion identity for a sequentially summable series in a topological additive
commutative group with `T2Space`. -/
theorem seqTsum_eq_seqTsum_puncturedSeq_add {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [T2Space X] {a : ℕ → X} (ha : IsSeqSummable a) (k₀ : ℕ) :
    seqTsum a = seqTsum (puncturedSeq a k₀) + a k₀ := by
  have hshift :
      Filter.Tendsto (fun n ↦ seqPartialSum a (n + 1)) Filter.atTop (𝓝 (seqTsum a)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr ha.hasSeqSum_seqTsum
  have hp_tend : HasSeqSum (puncturedSeq a k₀) (seqTsum a - a k₀) := by
    rw [hasSeqSum_iff]
    refine (hshift.sub tendsto_const_nhds).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop k₀] with n hn
    symm
    refine eq_sub_of_add_eq ?_
    rw [← seqPartialSum_indicator_compl_singleton_of_le a hn,
      ← seqPartialSum_indicator_singleton_of_gt a (by omega : k₀ + 1 ≤ n + 1), add_comm,
      seqPartialSum_indicator_add_compl]
  rw [hp_tend.seqTsum_eq, sub_add_cancel]

end PuncturedSequence

/-! ### Iterative minimum removal, `Nat.nth`, and `ℕ`-rearrangement invariance -/

section IterRemoveMinAndRearrangement

/-- Set obtained from `S : Set ℕ` by iteratively removing its minimum element `n` times. -/
@[expose] noncomputable def iterRemoveMin (S : Set ℕ) : ℕ → Set ℕ
  | 0 => S
  | n + 1 => iterRemoveMin S n \ {sInf (iterRemoveMin S n)}

@[simp, grind =] theorem iterRemoveMin_zero (S : Set ℕ) : iterRemoveMin S 0 = S := rfl

@[simp, grind =] theorem iterRemoveMin_succ (S : Set ℕ) (n : ℕ) :
    iterRemoveMin S (n + 1) = iterRemoveMin S n \ {sInf (iterRemoveMin S n)} := rfl

/-- Removing finitely many elements from infinite `S : Set ℕ` via `iterRemoveMin` stays infinite.
-/
theorem Set.Infinite.iterRemoveMin {S : Set ℕ} (hS : S.Infinite) (n : ℕ) :
    (iterRemoveMin S n).Infinite := by
  induction n with
  | zero => exact hS
  | succ n ih => exact ih.sdiff (Set.finite_singleton _)

/-- Every iterate `iterRemoveMin S n` of an infinite set `S : Set ℕ` is nonempty. -/
theorem Set.Infinite.iterRemoveMin_nonempty {S : Set ℕ} (hS : S.Infinite) (n : ℕ) :
    (PaperLib.iterRemoveMin S n).Nonempty := (Set.Infinite.iterRemoveMin hS n).nonempty

private theorem iterRemoveMin_and_sInf_eq_natNth (S : Set ℕ) :
    ∀ n : ℕ,
      iterRemoveMin S n = {x : ℕ | x ∈ S ∧ ∀ k < n, Nat.nth (· ∈ S) k < x} ∧
      sInf (iterRemoveMin S n) = Nat.nth (· ∈ S) n
  | 0 => ⟨by ext x; simp, by rw [iterRemoveMin_zero, Nat.nth_zero]; rfl⟩
  | n + 1 => by
    obtain ⟨hset, hsInf⟩ := iterRemoveMin_and_sInf_eq_natNth S n
    have hnext : iterRemoveMin S (n + 1) =
        {x : ℕ | x ∈ S ∧ ∀ k < n + 1, Nat.nth (· ∈ S) k < x} := by
      ext x
      rw [iterRemoveMin_succ, Set.mem_sdiff, Set.mem_singleton_iff, hsInf]
      refine ⟨fun ⟨hx, hne⟩ ↦ ?_, fun ⟨hxS, hlt⟩ ↦
        ⟨hset ▸ ⟨hxS, fun k hk ↦ hlt k (hk.trans (Nat.lt_succ_self n))⟩,
          (hlt n (Nat.lt_succ_self n)).ne'⟩⟩
      have hx' : x ∈ S ∧ ∀ k < n, Nat.nth (· ∈ S) k < x := by simpa [hset] using hx
      refine ⟨hx'.1, fun k hk ↦ ?_⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | hEq
      · exact hx'.2 k hlt
      · subst hEq; exact lt_of_le_of_ne (hsInf ▸ Nat.sInf_le hx) (Ne.symm hne)
    exact ⟨hnext, by rw [hnext, Nat.nth_eq_sInf]⟩

/-- Explicit characterization of `iterRemoveMin S n` in terms of `Nat.nth (· ∈ S)`. -/
theorem iterRemoveMin_eq_setOf_forall_natNth_lt (S : Set ℕ) (n : ℕ) :
    iterRemoveMin S n = {x : ℕ | x ∈ S ∧ ∀ k < n, Nat.nth (· ∈ S) k < x} :=
  (iterRemoveMin_and_sInf_eq_natNth S n).1

/-- The infimum of `iterRemoveMin S n` equals `Nat.nth (· ∈ S) n`. -/
theorem sInf_iterRemoveMin_eq_natNth (S : Set ℕ) (n : ℕ) :
    sInf (iterRemoveMin S n) = Nat.nth (· ∈ S) n :=
  (iterRemoveMin_and_sInf_eq_natNth S n).2

/-- For infinite `S : Set ℕ` and `m ∈ S`, `m = sInf (iterRemoveMin S n)` iff
`n = Nat.count (· ∈ S) m`. -/
theorem eq_sInf_iterRemoveMin_iff {S : Set ℕ} (hS : S.Infinite) {m : ℕ} (hm : m ∈ S) (n : ℕ)
    [DecidablePred (· ∈ S)] : m = sInf (iterRemoveMin S n) ↔ n = Nat.count (· ∈ S) m := by
  rw [sInf_iterRemoveMin_eq_natNth]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Nat.nth_count hm]⟩
  have hc : Nat.count (· ∈ S) (Nat.nth (· ∈ S) n) = n := Nat.count_nth_of_infinite hS n
  rw [h, hc]

/-- `Nat.count (· ∈ S) m` equals `{k : ℕ | k ∈ S ∧ k < m}.ncard`. -/
theorem natCount_eq_ncard_lt (S : Set ℕ) [DecidablePred (· ∈ S)] (m : ℕ) :
    Nat.count (· ∈ S) m = {k : ℕ | k ∈ S ∧ k < m}.ncard := by
  rw [Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset]
  congr 1; ext k; simp [and_comm]

/-- For infinite `S : Set ℕ`, `S.indicator a` has unconditional sum `L` iff
`n ↦ a (Nat.nth (· ∈ S) n)` has unconditional sum `L`. -/
theorem hasSum_indicator_iff_hasSum_natNth {X : Type*} [AddCommMonoid X] [TopologicalSpace X]
    {a : ℕ → X} {S : Set ℕ} (hS : S.Infinite) {L : X} :
    HasSum (S.indicator a) L ↔ HasSum (fun n : ℕ ↦ a (Nat.nth (· ∈ S) n)) L :=
  hasSum_indicator_iff_of_range a (Nat.nth_injective hS) (Nat.range_nth_of_infinite hS)

/-- For infinite `S : Set ℕ`, the unconditional sum of `S.indicator a` equals the sum of
`n ↦ a (Nat.nth (· ∈ S) n)`. -/
theorem tsum_indicator_eq_tsum_natNth {X : Type*} [AddCommMonoid X] [TopologicalSpace X]
    (a : ℕ → X) {S : Set ℕ} (hS : S.Infinite) :
    (∑' i : ℕ, S.indicator a i) = ∑' n : ℕ, a (Nat.nth (· ∈ S) n) :=
  tsum_indicator_of_range a (Nat.nth_injective hS) (Nat.range_nth_of_infinite hS)

/-- Compressing sequentially absolutely summable `a` along `Nat.nth (· ∈ S)` preserves
sequential absolute summability. -/
theorem IsSeqAbsSummable.comp_natNth {X : Type*} [SeminormedAddCommGroup X]
    {a : ℕ → X} (ha : IsSeqAbsSummable a) {S : Set ℕ} (hS : S.Infinite) :
    IsSeqAbsSummable fun n ↦ a (Nat.nth (· ∈ S) n) := by
  rw [isSeqAbsSummable_iff_summable_norm] at ha ⊢
  exact ha.comp_injective (Nat.nth_injective hS)

/-- In a complete normed group, for infinite `S : Set ℕ` and sequentially absolutely summable `a`,
`seqTsum (S.indicator a) = seqTsum (fun n ↦ a (Nat.nth (· ∈ S) n))`. -/
theorem seqTsum_indicator_eq_seqTsum_natNth {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    {a : ℕ → X} {S : Set ℕ} (hS : S.Infinite) (ha : IsSeqAbsSummable a) :
    seqTsum (S.indicator a) = seqTsum fun n ↦ a (Nat.nth (· ∈ S) n) := by
  rw [(ha.indicator S).seqTsum_eq_tsum, (ha.comp_natNth hS).seqTsum_eq_tsum]
  exact tsum_indicator_eq_tsum_natNth a hS

/-- Reindexing by `e : ℕ ≃ ℕ` preserves sequential absolute summability. -/
theorem IsSeqAbsSummable.comp_equiv {X : Type*} [SeminormedAddCommGroup X]
    {a : ℕ → X} (ha : IsSeqAbsSummable a) (e : ℕ ≃ ℕ) : IsSeqAbsSummable (a ∘ e) := by
  rw [isSeqAbsSummable_iff_summable_norm] at ha ⊢
  exact e.summable_iff.mpr ha

/-- Reindexing by a bijection `f : ℕ → ℕ` preserves sequential absolute summability. -/
theorem IsSeqAbsSummable.comp_bijective {X : Type*} [SeminormedAddCommGroup X]
    {a : ℕ → X} (ha : IsSeqAbsSummable a) {f : ℕ → ℕ} (hf : Function.Bijective f) :
    IsSeqAbsSummable (a ∘ f) := ha.comp_equiv (Equiv.ofBijective f hf)

/-- In a complete seminormed group, bijective reindexing preserves sequential summability of
sequentially absolutely summable sequences. -/
theorem IsSeqAbsSummable.isSeqSummable_comp_bijective {X : Type*} [SeminormedAddCommGroup X]
    [CompleteSpace X] {a : ℕ → X} (ha : IsSeqAbsSummable a) {f : ℕ → ℕ}
    (hf : Function.Bijective f) : IsSeqSummable (a ∘ f) :=
  (ha.comp_bijective hf).isSeqSummable

/-- In a complete normed group, reindexing by `e : ℕ ≃ ℕ` preserves `seqTsum`. -/
theorem IsSeqAbsSummable.seqTsum_comp_equiv {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    {a : ℕ → X} (ha : IsSeqAbsSummable a) (e : ℕ ≃ ℕ) :
    seqTsum (a ∘ e) = seqTsum a := by
  rw [(ha.comp_equiv e).seqTsum_eq_tsum, ha.seqTsum_eq_tsum]
  exact e.tsum_eq a

/-- In a complete normed group, bijective reindexing preserves `seqTsum`. -/
theorem IsSeqAbsSummable.seqTsum_comp_bijective {X : Type*} [NormedAddCommGroup X]
    [CompleteSpace X] {a : ℕ → X} (ha : IsSeqAbsSummable a) {f : ℕ → ℕ}
    (hf : Function.Bijective f) : seqTsum (a ∘ f) = seqTsum a :=
  ha.seqTsum_comp_equiv (Equiv.ofBijective f hf)

/-- Even-indexed subseries of sequentially absolutely summable sequences are sequentially
absolutely summable. -/
theorem IsSeqAbsSummable.even {X : Type*} [SeminormedAddCommGroup X]
    {a : ℕ → X} (ha : IsSeqAbsSummable a) : IsSeqAbsSummable fun k ↦ a (2 * k) := by
  rw [isSeqAbsSummable_iff_summable_norm] at ha ⊢
  exact ha.comp_injective fun _ _ h ↦ by omega

/-- Odd-indexed subseries of sequentially absolutely summable sequences are sequentially
absolutely summable. -/
theorem IsSeqAbsSummable.odd {X : Type*} [SeminormedAddCommGroup X]
    {a : ℕ → X} (ha : IsSeqAbsSummable a) : IsSeqAbsSummable fun k ↦ a (2 * k + 1) := by
  rw [isSeqAbsSummable_iff_summable_norm] at ha ⊢
  exact ha.comp_injective fun _ _ h ↦ by omega

/-- In a complete normed group, `seqTsum` of a sequentially absolutely summable sequence decomposes
into its even-indexed and odd-indexed sequential sums. -/
theorem IsSeqAbsSummable.seqTsum_eq_even_add_odd {X : Type*} [NormedAddCommGroup X]
    [CompleteSpace X] {a : ℕ → X} (ha : IsSeqAbsSummable a) :
    seqTsum a = seqTsum (fun k ↦ a (2 * k)) + seqTsum (fun k ↦ a (2 * k + 1)) := by
  rw [ha.seqTsum_eq_tsum, ha.even.seqTsum_eq_tsum, ha.odd.seqTsum_eq_tsum]
  exact (tsum_even_add_odd ha.even.summable ha.odd.summable).symm

end IterRemoveMinAndRearrangement

/-! ### Non-vacuity, non-tautology, and conditional-convergence sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness for `HasSeqSum`: `n ↦ (1 / 2 : ℝ) ^ n` is nonzero and sums to `2`. -/
theorem exists_hasSeqSum_ne_zero : ∃ a : ℕ → ℝ, ∃ s : ℝ, a ≠ 0 ∧ HasSeqSum a s :=
  ⟨fun n ↦ (1 / 2 : ℝ) ^ n, 2, fun h ↦ by simpa using congr_fun h 0,
    HasSum.hasSeqSum hasSum_geometric_two⟩

/-- Non-vacuity witness for `IsSeqSummable`: a nonzero sequentially summable real sequence. -/
theorem exists_isSeqSummable_ne_zero : ∃ a : ℕ → ℝ, a ≠ 0 ∧ IsSeqSummable a :=
  let ⟨a, _, hne, hs⟩ := exists_hasSeqSum_ne_zero; ⟨a, hne, hs.isSeqSummable⟩

/-- Non-vacuity witness for `IsSeqAbsSummable`: `n ↦ (1 / 2 : ℝ) ^ n` is nonzero and
sequentially absolutely summable. -/
theorem exists_isSeqAbsSummable_ne_zero : ∃ a : ℕ → ℝ, a ≠ 0 ∧ IsSeqAbsSummable a := by
  refine ⟨fun n ↦ (1 / 2 : ℝ) ^ n, fun h ↦ by simpa using congr_fun h 0, ?_⟩
  rw [isSeqAbsSummable_iff_summable_norm]
  have hnonneg : ∀ i : ℕ, 0 ≤ ((1 / 2 : ℝ) ^ i) := fun _ ↦ pow_nonneg (by norm_num) _
  simpa only [Real.norm_of_nonneg (hnonneg _)] using summable_geometric_two

/-- Non-tautology witness for `IsSeqSummable`: the constant sequence `1` diverges. -/
theorem exists_not_isSeqSummable : ∃ a : ℕ → ℝ, ¬ IsSeqSummable a := by
  refine ⟨fun _ ↦ (1 : ℝ), fun ⟨s, hs⟩ ↦ ?_⟩
  have hps : seqPartialSum (fun _ ↦ (1 : ℝ)) = fun n : ℕ ↦ (n : ℝ) := by
    funext n; simp [seqPartialSum]
  rw [hasSeqSum_iff, hps] at hs
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop s hs

/-- Non-tautology witness for `HasSeqSum`: the constant sequence `1` has no sequential limit. -/
theorem exists_not_hasSeqSum : ∃ a : ℕ → ℝ, ∀ s : ℝ, ¬ HasSeqSum a s := by
  obtain ⟨a, ha⟩ := exists_not_isSeqSummable
  rw [isSeqSummable_iff] at ha; push Not at ha; exact ⟨a, ha⟩

/-- Conditional-convergence sharpness witness: the paired alternating harmonic sequence
`1, -1, 1/2, -1/2, 1/3, -1/3, ...` is sequentially summable yet not sequentially absolutely
summable. -/
theorem exists_isSeqSummable_and_not_isSeqAbsSummable :
    ∃ a : ℕ → ℝ, IsSeqSummable a ∧ ¬ IsSeqAbsSummable a := by
  let a : ℕ → ℝ := fun n ↦
    if Even n then (1 : ℝ) / ((n / 2 : ℕ) + 1) else -((1 : ℝ) / ((n / 2 : ℕ) + 1))
  have ha_even : ∀ k : ℕ, seqPartialSum a (2 * k) = 0 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, seqPartialSum_succ, seqPartialSum_succ, ih]
      simp [a, even_two_mul k, show (2 * k) / 2 = k by omega, show (2 * k + 1) / 2 = k by omega]
  have ha_odd : ∀ k : ℕ, seqPartialSum a (2 * k + 1) = (1 : ℝ) / ((k : ℝ) + 1) :=
    fun k ↦ by
      rw [seqPartialSum_succ, ha_even k, zero_add]
      simp [a, even_two_mul k, show (2 * k) / 2 = k by omega]
  have hle_bound : ∀ n : ℕ,
      0 ≤ seqPartialSum a n ∧ seqPartialSum a n ≤ (1 : ℝ) / ((n / 2 : ℕ) + 1) := by
    intro n; rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [ha_even k]; exact ⟨le_rfl, by positivity⟩
    · rw [ha_odd k, show (2 * k + 1) / 2 = k by omega]; exact ⟨by positivity, le_rfl⟩
  have hdiv_tend : Filter.Tendsto (fun n : ℕ ↦ n / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  have hconv : HasSeqSum a 0 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hdiv_tend)
    (fun n ↦ (hle_bound n).1) (fun n ↦ (hle_bound n).2)
  refine ⟨a, hconv.isSeqSummable, fun habs ↦ ?_⟩
  have heven := habs.even
  rw [isSeqAbsSummable_iff_summable_norm] at heven
  have hnorm_eq :
      (fun k : ℕ ↦ ‖a (2 * k)‖) = fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) := by
    funext k; have hpos : (0 : ℝ) ≤ (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    simp only [a, even_two_mul k, ↓reduceIte, show (2 * k) / 2 = k by omega,
      Real.norm_of_nonneg hpos]
  rw [hnorm_eq] at heven
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (f := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) 1).mp (by
      simpa only [Nat.cast_add, Nat.cast_one] using heven))

/-- Non-tautology witness for `IsSeqAbsSummable`: a real sequence that fails to be sequentially
absolutely summable. -/
theorem exists_not_isSeqAbsSummable : ∃ a : ℕ → ℝ, ¬ IsSeqAbsSummable a :=
  let ⟨a, _, hna⟩ := exists_isSeqSummable_and_not_isSeqAbsSummable; ⟨a, hna⟩

end Witnesses

end PaperLib

end
