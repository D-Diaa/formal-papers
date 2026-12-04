module

public import PaperLib.Optimization.LinearProgramming.StorageDispatch.Submodel
public import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Disaggregation and Temporal Aggregation for Storage Co-Scheduling

General disaggregation and temporal aggregation theory for time-coupled multi-period energy
storage co-scheduling linear programs over linearly ordered fields:

1. **Contiguous horizon partitions & submodel disaggregation**: `HorizonPartition`,
   `HorizonPartition.IsContiguous`, block index bijections (`blockLen`, `globalIdx`, `blockEnd`,
   `findBlock`, `findLocalIdx`, `sum_horizonPartition_eq`), submodel restriction
   (`subHorizon`, `restrictSchedule`), schedule concatenation (`concatSchedule`),
   subadditivity (`isDispatchPrimalFeasible_concatSchedule`, `objective_concatSchedule`), and
   exact disaggregation across `socMin` boundary periods
   (`exact_disaggregation_of_socMin_boundaries`).
2. **Consecutive empty-storage cut construction**: `disaggPartitionOfSplits` from interior split
   periods with consecutive empty state of charge, proving contiguity, `socMin` interior
   boundaries, single-period unlinked block isolation, exact disaggregation
   (`exact_disaggregation_of_consecutive_empty`), and zero storage operation at split periods.
3. **Chronological block aggregation & unconditional lower bound**: `aggregateHorizon`,
   `aggregateSchedule`, objective preservation (`objective_aggregateSchedule`), primal feasibility
   via state-of-charge telescoping (`isDispatchPrimalFeasible_aggregateSchedule`), and the
   unconditional optimal-value lower bound (`aggregate_optObj_le`).

Active constraint set preservation, dual aggregation/disaggregation, and exact aggregation under
constant block duals or unlinked storage are developed in
`PaperLib.Optimization.LinearProgramming.StorageDispatch.ExactAggregation`.

## References

- J. A. Taylor, *Convex Optimization of Power Systems*, CUP, 2015. `10.1017/cbo9781139924672`.
- G. B. Dantzig, *Linear Programming and Extensions*, PUP, 1963. `10.1515/9781400884179`.
- P. H. Zipkin, *Bounds on the Effect of Aggregating Variables in LPs*, Oper. Res. 28 (1980).
-/

public section

namespace PaperLib.Optimization

/-! ### 1. Contiguous Horizon Partitions and Submodel Disaggregation -/

section Partition

/-- Monotone cumulative boundary indices partitioning an `R`-period horizon into `M` blocks. -/
@[ext] structure HorizonPartition (R M : ℕ) where
  /-- Cumulative boundary index `bound i` for `i : Fin (M + 1)`. -/
  bound : Fin (M + 1) → ℕ

/-- Eta expansion for `HorizonPartition`. -/
@[simp] theorem HorizonPartition.eta {R M : ℕ} (part : HorizonPartition R M) :
    (⟨part.bound⟩ : HorizonPartition R M) = part := by rfl

/-- Contiguity predicate for a horizon partition: `bound 0 = 0`, `bound M = R`, and
strictly increasing boundary indices. -/
def HorizonPartition.IsContiguous {R M : ℕ} (part : HorizonPartition R M) : Prop :=
  part.bound 0 = 0 ∧ part.bound ⟨M, Nat.lt_succ_self M⟩ = R ∧ StrictMono part.bound

theorem HorizonPartition.isContiguous_def {R M : ℕ} (part : HorizonPartition R M) :
    part.IsContiguous =
      (part.bound 0 = 0 ∧ part.bound ⟨M, Nat.lt_succ_self M⟩ = R ∧ StrictMono part.bound) := by rfl

@[grind =] theorem HorizonPartition.isContiguous_iff {R M : ℕ}
    (part : HorizonPartition R M) : part.IsContiguous ↔
      part.bound 0 = 0 ∧ part.bound ⟨M, Nat.lt_succ_self M⟩ = R ∧ StrictMono part.bound := by rfl

namespace HorizonPartition

/-- Initial boundary equality `part.bound 0 = 0` for a contiguous partition. -/
theorem IsContiguous.bound_zero {R M : ℕ} {part : HorizonPartition R M}
    (hpart : part.IsContiguous) : part.bound 0 = 0 := by exact hpart.1

/-- Terminal boundary equality `part.bound ⟨M, _⟩ = R` for a contiguous partition. -/
theorem IsContiguous.bound_last {R M : ℕ} {part : HorizonPartition R M}
    (hpart : part.IsContiguous) : part.bound ⟨M, Nat.lt_succ_self M⟩ = R := by exact hpart.2.1

/-- Strict monotonicity of `part.bound` for a contiguous partition. -/
theorem IsContiguous.strictMono {R M : ℕ} {part : HorizonPartition R M}
    (hpart : part.IsContiguous) : StrictMono part.bound := by exact hpart.2.2

/-- Monotonicity of `part.bound` for a contiguous partition. -/
theorem IsContiguous.monotone {R M : ℕ} {part : HorizonPartition R M}
    (hpart : part.IsContiguous) : Monotone part.bound := by exact hpart.strictMono.monotone

/-- Every boundary index in a contiguous partition is at most `R`. -/
theorem IsContiguous.bound_le {R M : ℕ} {part : HorizonPartition R M}
    (hpart : part.IsContiguous) (i : Fin (M + 1)) : part.bound i ≤ R := by
  exact (hpart.monotone (Fin.le_last i)).trans_eq hpart.bound_last

/-- Number of periods in block `k : Fin M`. -/
def blockLen {R M : ℕ} (part : HorizonPartition R M) (k : Fin M) : ℕ :=
  part.bound k.succ - part.bound k.castSucc

theorem blockLen_def {R M : ℕ} (part : HorizonPartition R M) (k : Fin M) :
    part.blockLen k = part.bound k.succ - part.bound k.castSucc := by rfl

@[grind =] theorem blockLen_eq {R M : ℕ} (part : HorizonPartition R M) (k : Fin M) :
    part.blockLen k = part.bound k.succ - part.bound k.castSucc := by rfl

/-- Strict positivity of every block length in a contiguous partition. -/
theorem IsContiguous.blockLen_pos {R M : ℕ} {part : HorizonPartition R M}
    (hpart : part.IsContiguous) (k : Fin M) : 0 < part.blockLen k := by
  exact Nat.sub_pos_of_lt (hpart.strictMono Fin.castSucc_lt_succ)

/-- Global period index in `Fin R` corresponding to block `k : Fin M` and local offset
`j : Fin (part.blockLen k)`. -/
def globalIdx {R M : ℕ} (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (k : Fin M) (j : Fin (part.blockLen k)) : Fin R :=
  ⟨part.bound k.castSucc + j.val, by
    have := hpart.strictMono (Fin.castSucc_lt_succ (i := k))
    have := j.isLt; have := hpart.bound_le k.succ; simp only [blockLen] at *; omega⟩

@[simp] theorem globalIdx_val {R M : ℕ} (part : HorizonPartition R M)
    (hpart : part.IsContiguous) (k : Fin M) (j : Fin (part.blockLen k)) :
    (part.globalIdx hpart k j).val = part.bound k.castSucc + j.val := by rfl

/-- Final global period index in block `k : Fin M`. -/
def blockEnd {R M : ℕ} (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (k : Fin M) : Fin R :=
  part.globalIdx hpart k ⟨part.blockLen k - 1, Nat.sub_lt (hpart.blockLen_pos k) Nat.zero_lt_one⟩

theorem blockEnd_eq_globalIdx {R M : ℕ} (part : HorizonPartition R M)
    (hpart : part.IsContiguous) (k : Fin M) :
    part.blockEnd hpart k = part.globalIdx hpart k
      ⟨part.blockLen k - 1, Nat.sub_lt (hpart.blockLen_pos k) Nat.zero_lt_one⟩ := by rfl

@[simp] theorem blockEnd_val {R M : ℕ} (part : HorizonPartition R M)
    (hpart : part.IsContiguous) (k : Fin M) :
    (part.blockEnd hpart k).val = part.bound k.succ - 1 := by
  have := hpart.strictMono (Fin.castSucc_lt_succ (i := k))
  rw [blockEnd, globalIdx_val]; simp only [blockLen_def]; omega

/-- The first period of block `0` is global period `0`. -/
theorem globalIdx_zero_zero {R M : ℕ} (part : HorizonPartition R M)
    (hpart : part.IsContiguous) (hM : 0 < M) (hR : 0 < R) :
    part.globalIdx hpart ⟨0, hM⟩ ⟨0, hpart.blockLen_pos ⟨0, hM⟩⟩ = ⟨0, hR⟩ := by
  ext; simp [show (⟨0, hM⟩ : Fin M).castSucc = 0 from rfl, hpart.bound_zero]

/-- Advancing by one local step within block `k` advances the global index by `1`. -/
theorem globalIdx_succ_val {R M : ℕ} (part : HorizonPartition R M)
    (hpart : part.IsContiguous) (k : Fin M) {j : ℕ} (hj : j + 1 < part.blockLen k) :
    (part.globalIdx hpart k ⟨j + 1, hj⟩).val =
      (part.globalIdx hpart k ⟨j, Nat.lt_of_succ_lt hj⟩).val + 1 := by
  simp only [globalIdx_val]; omega

/-- The first period of block `k + 1` immediately follows `part.blockEnd hpart k`. -/
theorem globalIdx_succ_zero_val {R M : ℕ} (part : HorizonPartition R M)
    (hpart : part.IsContiguous) {k : ℕ} (hk : k + 1 < M) :
    (part.globalIdx hpart ⟨k + 1, hk⟩ ⟨0, hpart.blockLen_pos ⟨k + 1, hk⟩⟩).val =
      (part.blockEnd hpart ⟨k, Nat.lt_of_succ_lt hk⟩).val + 1 := by
  have hlt := hpart.strictMono (Fin.castSucc_lt_succ (i := (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin M)))
  have hcs : (⟨k + 1, hk⟩ : Fin M).castSucc = (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin M).succ := rfl
  simp only [globalIdx_val, blockEnd_val, hcs, add_zero]; omega

/-- The end of the final block `M - 1` is global period `R - 1`. -/
theorem blockEnd_last {R M : ℕ} (part : HorizonPartition R M)
    (hpart : part.IsContiguous) (hM : 0 < M) (hR : 0 < R) :
    part.blockEnd hpart ⟨M - 1, Nat.sub_lt hM Nat.zero_lt_one⟩ =
      ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩ := by
  ext
  have hs : (⟨M - 1, Nat.sub_lt hM Nat.zero_lt_one⟩ : Fin M).succ =
      ⟨M, Nat.lt_succ_self M⟩ := Fin.ext (by simp; omega)
  simp [hs, hpart.bound_last]

private lemma globalIdx_zero_eq {R M : ℕ} (part : HorizonPartition R M)
    (hpart : part.IsContiguous) {k : Fin M} (hk0 : k.val = 0) (hkLen : 0 < part.blockLen k)
    (hR : 0 < R) : part.globalIdx hpart k ⟨0, hkLen⟩ = ⟨0, hR⟩ := by
  ext; simp [show k.castSucc = 0 from Fin.ext (by simpa using hk0), hpart.bound_zero]

private lemma globalIdx_succ_eq {R M : ℕ} (part : HorizonPartition R M)
    (hpart : part.IsContiguous) (k : Fin M) {j : ℕ} (hj : j + 1 < part.blockLen k)
    (hlt : (part.globalIdx hpart k ⟨j, Nat.lt_of_succ_lt hj⟩).val + 1 < R) :
    (⟨(part.globalIdx hpart k ⟨j, Nat.lt_of_succ_lt hj⟩).val + 1, hlt⟩ : Fin R) =
      part.globalIdx hpart k ⟨j + 1, hj⟩ :=
  Fin.ext (globalIdx_succ_val part hpart k hj).symm

private lemma globalIdx_succ_zero_eq {R M : ℕ} (part : HorizonPartition R M)
    (hpart : part.IsContiguous) {k : Fin M} (hk : k.val + 1 < M)
    (hkLen : 0 < part.blockLen ⟨k.val + 1, hk⟩)
    (hlt : (part.blockEnd hpart k).val + 1 < R) :
    (⟨(part.blockEnd hpart k).val + 1, hlt⟩ : Fin R) =
      part.globalIdx hpart ⟨k.val + 1, hk⟩ ⟨0, hkLen⟩ := by
  ext
  have hsucc := globalIdx_succ_zero_val part hpart hk
  rw [show (⟨k.val, Nat.lt_of_succ_lt hk⟩ : Fin M) = k from Fin.ext rfl] at hsucc
  exact hsucc.symm

/-- Injectivity of `part.globalIdx` across block-local index pairs `(k, j)`. -/
theorem globalIdx_injective {R M : ℕ} (part : HorizonPartition R M)
    (hpart : part.IsContiguous) {k₁ k₂ : Fin M} {j₁ : Fin (part.blockLen k₁)}
    {j₂ : Fin (part.blockLen k₂)} (h : part.globalIdx hpart k₁ j₁ = part.globalIdx hpart k₂ j₂) :
    k₁ = k₂ ∧ j₁.val = j₂.val := by
  have hval : part.bound k₁.castSucc + j₁.val = part.bound k₂.castSucc + j₂.val :=
    congrArg Fin.val h
  have hj1 := j₁.isLt; have hj2 := j₂.isLt; simp only [blockLen_def] at hj1 hj2
  have hk : k₁ = k₂ := by
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have := hpart.monotone (Fin.succ_le_castSucc_iff.mpr hlt); omega
    · rfl
    · have := hpart.monotone (Fin.succ_le_castSucc_iff.mpr hgt); omega
  subst hk; exact ⟨rfl, by omega⟩

/-- Block index `k : Fin M` containing global period `r : Fin R`. -/
def findBlock {R M : ℕ} (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (r : Fin R) : Fin M :=
  let S : Finset (Fin (M + 1)) := Finset.univ.filter fun i ↦ part.bound i ≤ r.val
  have h0 : (0 : Fin (M + 1)) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hpart.bound_zero]⟩
  ⟨(S.max' ⟨0, h0⟩).val, by
    let i₀ := S.max' ⟨0, h0⟩
    have hi₀ : part.bound i₀ ≤ r.val := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0⟩)).2
    have hi₀_le : i₀.val ≤ M := Nat.lt_succ_iff.mp i₀.isLt
    by_contra hge
    have heq : i₀ = ⟨M, Nat.lt_succ_self M⟩ := by ext; simp only; omega
    rw [heq, hpart.bound_last] at hi₀
    exact absurd (hi₀.trans_lt r.isLt) (lt_irrefl _)⟩

private lemma bound_findBlock_le {R M : ℕ} (part : HorizonPartition R M)
    (hpart : part.IsContiguous) (r : Fin R) :
    part.bound (part.findBlock hpart r).castSucc ≤ r.val := by
  let S : Finset (Fin (M + 1)) := Finset.univ.filter fun i ↦ part.bound i ≤ r.val
  have h0 : (0 : Fin (M + 1)) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hpart.bound_zero]⟩
  exact (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0⟩)).2

private lemma lt_bound_findBlock_succ {R M : ℕ} (part : HorizonPartition R M)
    (hpart : part.IsContiguous) (r : Fin R) :
    r.val < part.bound (part.findBlock hpart r).succ := by
  let S : Finset (Fin (M + 1)) := Finset.univ.filter fun i ↦ part.bound i ≤ r.val
  have h0 : (0 : Fin (M + 1)) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hpart.bound_zero]⟩
  by_contra hle; push Not at hle
  have hmax := Finset.le_max' S _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
  have hlt : S.max' ⟨0, h0⟩ < (part.findBlock hpart r).succ :=
    Fin.lt_def.mpr (by simp [findBlock, S])
  exact absurd (lt_of_lt_of_le hlt hmax) (lt_irrefl _)

/-- Local within-block period index `j : Fin (part.blockLen (part.findBlock hpart r))`
corresponding to global period `r : Fin R`. -/
def findLocalIdx {R M : ℕ} (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (r : Fin R) : Fin (part.blockLen (part.findBlock hpart r)) :=
  ⟨r.val - part.bound (part.findBlock hpart r).castSucc, by
    have h1 := bound_findBlock_le part hpart r
    have h2 := lt_bound_findBlock_succ part hpart r
    simp only [blockLen_def]; omega⟩

/-- Round-trip identity
`part.globalIdx hpart (part.findBlock hpart r) (part.findLocalIdx hpart r) = r`. -/
@[simp] theorem globalIdx_findBlock {R M : ℕ} (part : HorizonPartition R M)
    (hpart : part.IsContiguous) (r : Fin R) :
    part.globalIdx hpart (part.findBlock hpart r) (part.findLocalIdx hpart r) = r := by
  ext; have h1 := bound_findBlock_le part hpart r; simp only [globalIdx_val, findLocalIdx]; omega

/-- Round-trip identity `part.findBlock hpart (part.globalIdx hpart k j) = k`. -/
@[simp] theorem findBlock_globalIdx {R M : ℕ} (part : HorizonPartition R M)
    (hpart : part.IsContiguous) (k : Fin M) (j : Fin (part.blockLen k)) :
    part.findBlock hpart (part.globalIdx hpart k j) = k :=
  (globalIdx_injective part hpart (globalIdx_findBlock part hpart (part.globalIdx hpart k j))).1

/-- Round-trip local index value identity for `findLocalIdx` after `globalIdx`. -/
@[simp] theorem findLocalIdx_globalIdx_val {R M : ℕ} (part : HorizonPartition R M)
    (hpart : part.IsContiguous) (k : Fin M) (j : Fin (part.blockLen k)) :
    (part.findLocalIdx hpart (part.globalIdx hpart k j)).val = j.val :=
  (globalIdx_injective part hpart (globalIdx_findBlock part hpart (part.globalIdx hpart k j))).2

/-- Explicit equivalence between block-local pairs `(k, j)` and global periods `Fin R`. -/
def sigmaEquiv {R M : ℕ} (part : HorizonPartition R M) (hpart : part.IsContiguous) :
    (Σ k : Fin M, Fin (part.blockLen k)) ≃ Fin R where
  toFun kj := part.globalIdx hpart kj.1 kj.2
  invFun r := ⟨part.findBlock hpart r, part.findLocalIdx hpart r⟩
  left_inv kj := by
    rcases kj with ⟨k, j⟩
    have hk := findBlock_globalIdx part hpart k j
    refine Sigma.ext hk ?_
    change HEq (part.findLocalIdx hpart (part.globalIdx hpart k j)) j
    rw [Fin.heq_ext_iff (by rw [hk])]
    exact findLocalIdx_globalIdx_val part hpart k j
  right_inv r := globalIdx_findBlock part hpart r

/-- The block lengths of a contiguous partition sum to the total horizon length `R`. -/
theorem IsContiguous.sum_blockLen {R M : ℕ} {part : HorizonPartition R M}
    (hpart : part.IsContiguous) : ∑ k : Fin M, part.blockLen k = R := by
  have hcard := (Fintype.card_congr (part.sigmaEquiv hpart)).symm
  simpa using hcard.symm

/-- Decomposition of a sum over `Fin R` into nested sums over blocks `k : Fin M` and local
indices `j : Fin (part.blockLen k)`. -/
theorem sum_horizonPartition_eq {R M : ℕ} {A : Type*} [AddCommMonoid A]
    (part : HorizonPartition R M) (hpart : part.IsContiguous) (f : Fin R → A) :
    ∑ r : Fin R, f r = ∑ k : Fin M, ∑ j : Fin (part.blockLen k), f (part.globalIdx hpart k j) :=
  (Fintype.sum_equiv (part.sigmaEquiv hpart)
    (fun kj ↦ f (part.globalIdx hpart kj.1 kj.2)) f (fun _ ↦ rfl)).symm.trans
    (Fintype.sum_sigma (fun kj : Σ k : Fin M, Fin (part.blockLen k) ↦
      f (part.globalIdx hpart kj.1 kj.2)))

/-! #### Submodel Restriction, Concatenation, and Exact Disaggregation -/

/-- Restrict a dispatch horizon `H` over `R` periods to block `k : Fin M`. -/
def subHorizon {VRE K : Type*} {R M : ℕ} (part : HorizonPartition R M)
    (hpart : part.IsContiguous) (H : DispatchHorizon VRE R K) (k : Fin M) :
    DispatchHorizon VRE (part.blockLen k) K where
  weight j := H.weight (part.globalIdx hpart k j)
  demand j := H.demand (part.globalIdx hpart k j)
  capFactor j v := H.capFactor (part.globalIdx hpart k j) v

/-- Restriction of a well-posed horizon to any contiguous block is well-posed. -/
theorem IsContiguous.subHorizon_isWellPosed {VRE K : Type*} {R M : ℕ} [Preorder K] [Zero K]
    {part : HorizonPartition R M} (hpart : part.IsContiguous) {H : DispatchHorizon VRE R K}
    (hH : H.IsWellPosed) (k : Fin M) : (part.subHorizon hpart H k).IsWellPosed := by
  exact (DispatchHorizon.isWellPosed_iff _).mpr
    ⟨fun _j ↦ hH.weight_pos _, fun _j ↦ hH.demand_nonneg _, fun _j v ↦ hH.capFactor_nonneg _ v⟩

/-- Restrict a full-horizon dispatch schedule `x` to block `k : Fin M`. -/
def restrictSchedule {VRE Therm Stor K : Type*} {R M : ℕ} (part : HorizonPartition R M)
    (hpart : part.IsContiguous) (x : DispatchSchedule VRE Therm Stor R K) (k : Fin M) :
    DispatchSchedule VRE Therm Stor (part.blockLen k) K where
  genVRE j v := x.genVRE (part.globalIdx hpart k j) v
  genTherm j t := x.genTherm (part.globalIdx hpart k j) t
  nsp j := x.nsp (part.globalIdx hpart k j)
  charge j s := x.charge (part.globalIdx hpart k j) s
  discharge j s := x.discharge (part.globalIdx hpart k j) s
  soc j s := x.soc (part.globalIdx hpart k j) s

/-- Concatenate block-level dispatch schedules `y k` into a full `R`-period schedule. -/
def concatSchedule {VRE Therm Stor K : Type*} {R M : ℕ} (part : HorizonPartition R M)
    (hpart : part.IsContiguous)
    (y : ∀ k : Fin M, DispatchSchedule VRE Therm Stor (part.blockLen k) K) :
    DispatchSchedule VRE Therm Stor R K where
  genVRE r v := (y (part.findBlock hpart r)).genVRE (part.findLocalIdx hpart r) v
  genTherm r t := (y (part.findBlock hpart r)).genTherm (part.findLocalIdx hpart r) t
  nsp r := (y (part.findBlock hpart r)).nsp (part.findLocalIdx hpart r)
  charge r s := (y (part.findBlock hpart r)).charge (part.findLocalIdx hpart r) s
  discharge r s := (y (part.findBlock hpart r)).discharge (part.findLocalIdx hpart r) s
  soc r s := (y (part.findBlock hpart r)).soc (part.findLocalIdx hpart r) s

private lemma dep_schedule_eq {VRE Therm Stor K : Type*} {R M : ℕ}
    {part : HorizonPartition R M}
    (y : ∀ k : Fin M, DispatchSchedule VRE Therm Stor (part.blockLen k) K)
    {k₁ k₂ : Fin M} (hk : k₁ = k₂) {j₁ : Fin (part.blockLen k₁)} {j₂ : Fin (part.blockLen k₂)}
    (hj : j₁.val = j₂.val) :
    (∀ v, (y k₁).genVRE j₁ v = (y k₂).genVRE j₂ v) ∧
    (∀ t, (y k₁).genTherm j₁ t = (y k₂).genTherm j₂ t) ∧
    ((y k₁).nsp j₁ = (y k₂).nsp j₂) ∧
    (∀ s, (y k₁).charge j₁ s = (y k₂).charge j₂ s) ∧
    (∀ s, (y k₁).discharge j₁ s = (y k₂).discharge j₂ s) ∧
    (∀ s, (y k₁).soc j₁ s = (y k₂).soc j₂ s) := by
  subst hk; obtain rfl := Fin.ext hj
  exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp] theorem concatSchedule_globalIdx_genVRE {VRE Therm Stor K : Type*} {R M : ℕ}
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (y : ∀ k : Fin M, DispatchSchedule VRE Therm Stor (part.blockLen k) K)
    (k : Fin M) (j : Fin (part.blockLen k)) (v : VRE) :
    (part.concatSchedule hpart y).genVRE (part.globalIdx hpart k j) v = (y k).genVRE j v :=
  (dep_schedule_eq y (findBlock_globalIdx part hpart k j)
    (findLocalIdx_globalIdx_val part hpart k j)).1 v

@[simp] theorem concatSchedule_globalIdx_genTherm {VRE Therm Stor K : Type*} {R M : ℕ}
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (y : ∀ k : Fin M, DispatchSchedule VRE Therm Stor (part.blockLen k) K)
    (k : Fin M) (j : Fin (part.blockLen k)) (t : Therm) :
    (part.concatSchedule hpart y).genTherm (part.globalIdx hpart k j) t = (y k).genTherm j t :=
  (dep_schedule_eq y (findBlock_globalIdx part hpart k j)
    (findLocalIdx_globalIdx_val part hpart k j)).2.1 t

@[simp] theorem concatSchedule_globalIdx_nsp {VRE Therm Stor K : Type*} {R M : ℕ}
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (y : ∀ k : Fin M, DispatchSchedule VRE Therm Stor (part.blockLen k) K)
    (k : Fin M) (j : Fin (part.blockLen k)) :
    (part.concatSchedule hpart y).nsp (part.globalIdx hpart k j) = (y k).nsp j :=
  (dep_schedule_eq y (findBlock_globalIdx part hpart k j)
    (findLocalIdx_globalIdx_val part hpart k j)).2.2.1

@[simp] theorem concatSchedule_globalIdx_charge {VRE Therm Stor K : Type*} {R M : ℕ}
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (y : ∀ k : Fin M, DispatchSchedule VRE Therm Stor (part.blockLen k) K)
    (k : Fin M) (j : Fin (part.blockLen k)) (s : Stor) :
    (part.concatSchedule hpart y).charge (part.globalIdx hpart k j) s = (y k).charge j s :=
  (dep_schedule_eq y (findBlock_globalIdx part hpart k j)
    (findLocalIdx_globalIdx_val part hpart k j)).2.2.2.1 s

@[simp] theorem concatSchedule_globalIdx_discharge {VRE Therm Stor K : Type*} {R M : ℕ}
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (y : ∀ k : Fin M, DispatchSchedule VRE Therm Stor (part.blockLen k) K)
    (k : Fin M) (j : Fin (part.blockLen k)) (s : Stor) :
    (part.concatSchedule hpart y).discharge (part.globalIdx hpart k j) s = (y k).discharge j s :=
  (dep_schedule_eq y (findBlock_globalIdx part hpart k j)
    (findLocalIdx_globalIdx_val part hpart k j)).2.2.2.2.1 s

@[simp] theorem concatSchedule_globalIdx_soc {VRE Therm Stor K : Type*} {R M : ℕ}
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (y : ∀ k : Fin M, DispatchSchedule VRE Therm Stor (part.blockLen k) K)
    (k : Fin M) (j : Fin (part.blockLen k)) (s : Stor) :
    (part.concatSchedule hpart y).soc (part.globalIdx hpart k j) s = (y k).soc j s :=
  (dep_schedule_eq y (findBlock_globalIdx part hpart k j)
    (findLocalIdx_globalIdx_val part hpart k j)).2.2.2.2.2 s

/-- Restricting a concatenated schedule to block `k` recovers `y k`. -/
theorem restrictSchedule_concatSchedule {VRE Therm Stor K : Type*} {R M : ℕ}
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (y : ∀ k : Fin M, DispatchSchedule VRE Therm Stor (part.blockLen k) K) (k : Fin M) :
    part.restrictSchedule hpart (part.concatSchedule hpart y) k = y k := by
  ext j <;> simp [restrictSchedule]

/-- Total submodel objective summed across all `M` contiguous blocks of a partition. -/
def subObjective {VRE Therm Stor K : Type*} {R M : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommSemiring K]
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (y : ∀ k : Fin M, DispatchSchedule VRE Therm Stor (part.blockLen k) K) : K :=
  ∑ k : Fin M, (y k).objective P (part.subHorizon hpart H k)

theorem subObjective_def {VRE Therm Stor K : Type*} {R M : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommSemiring K]
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (y : ∀ k : Fin M, DispatchSchedule VRE Therm Stor (part.blockLen k) K) :
    part.subObjective hpart P H y =
      ∑ k : Fin M, (y k).objective P (part.subHorizon hpart H k) := by rfl

@[simp, grind =] theorem subObjective_eq {VRE Therm Stor K : Type*} {R M : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommSemiring K]
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (y : ∀ k : Fin M, DispatchSchedule VRE Therm Stor (part.blockLen k) K) :
    part.subObjective hpart P H y =
      ∑ k : Fin M, (y k).objective P (part.subHorizon hpart H k) := by rfl

/-- Additivity of the dispatch objective under schedule concatenation. -/
theorem objective_concatSchedule {VRE Therm Stor K : Type*} {R M : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommSemiring K]
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (y : ∀ k : Fin M, DispatchSchedule VRE Therm Stor (part.blockLen k) K) :
    part.subObjective hpart P H y = (part.concatSchedule hpart y).objective P H := by
  rw [subObjective_eq]; simp_rw [DispatchSchedule.objective_eq]
  rw [sum_horizonPartition_eq part hpart]; simp [subHorizon]

/-- Concatenating any family of primal feasible block schedules yields a primal feasible
full-horizon schedule (unconditional subadditivity). -/
theorem isDispatchPrimalFeasible_concatSchedule {VRE Therm Stor K : Type*} {R M : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommRing K] [PartialOrder K] [Div K]
    {part : HorizonPartition R M} (hpart : part.IsContiguous)
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE R K}
    {y : ∀ k : Fin M, DispatchSchedule VRE Therm Stor (part.blockLen k) K}
    (hy : ∀ k : Fin M, IsDispatchPrimalFeasible P (part.subHorizon hpart H k) (y k)) :
    IsDispatchPrimalFeasible P H (part.concatSchedule hpart y) := by
  have hM_pos : 0 < R → 0 < M := fun hR ↦ by
    by_contra hle; push Not at hle
    have hM0 : M = 0 := Nat.eq_zero_of_le_zero hle
    have hsum := hpart.sum_blockLen; subst hM0; simp at hsum; omega
  rw [isDispatchPrimalFeasible_iff, isPowerBalanced_iff, isThermWithinBounds_iff,
    isVREWithinBounds_iff, isNspWithinBounds_iff, isSocInitialized_iff, isSocStepConsistent_iff,
    isSocTerminal_iff, isSocWithinBounds_iff, isChargeWithinBounds_iff,
    isDischargeWithinBounds_iff]
  refine ⟨fun r ↦ by
      simpa [concatSchedule, subHorizon] using
        (isPowerBalanced_iff _ _ _).mp (hy (part.findBlock hpart r)).powerBalanced
          (part.findLocalIdx hpart r),
    fun r t ↦ by
      simpa [concatSchedule, subHorizon] using
        (isThermWithinBounds_iff _ _).mp (hy (part.findBlock hpart r)).thermWithinBounds
          (part.findLocalIdx hpart r) t,
    fun r v ↦ by
      simpa [concatSchedule, subHorizon] using
        (isVREWithinBounds_iff _ _ _).mp (hy (part.findBlock hpart r)).vreWithinBounds
          (part.findLocalIdx hpart r) v,
    fun r ↦ by
      simpa [concatSchedule, subHorizon] using
        (isNspWithinBounds_iff _ _).mp (hy (part.findBlock hpart r)).nspWithinBounds
          (part.findLocalIdx hpart r),
    ?_, ?_, ?_,
    fun r s ↦ by
      simpa [concatSchedule, subHorizon] using
        (isSocWithinBounds_iff _ _).mp (hy (part.findBlock hpart r)).socWithinBounds
          (part.findLocalIdx hpart r) s,
    fun r s ↦ by
      simpa [concatSchedule, subHorizon] using
        (isChargeWithinBounds_iff _ _).mp (hy (part.findBlock hpart r)).chargeWithinBounds
          (part.findLocalIdx hpart r) s,
    fun r s ↦ by
      simpa [concatSchedule, subHorizon] using
        (isDischargeWithinBounds_iff _ _).mp (hy (part.findBlock hpart r)).dischargeWithinBounds
          (part.findLocalIdx hpart r) s⟩
  · intro hR s; have hM := hM_pos hR
    rw [← globalIdx_zero_zero part hpart hM hR]
    simpa [subHorizon] using
      (isSocInitialized_iff _ _ _).mp (hy ⟨0, hM⟩).socInitialized (hpart.blockLen_pos ⟨0, hM⟩) s
  · intro m hm s
    let r₁ : Fin R := ⟨m, Nat.lt_of_succ_lt hm⟩
    let r₂ : Fin R := ⟨m + 1, hm⟩
    obtain ⟨k, j, hr₁⟩ : ∃ (k : Fin M) (j : Fin (part.blockLen k)),
        part.globalIdx hpart k j = r₁ :=
      ⟨part.findBlock hpart r₁, part.findLocalIdx hpart r₁, globalIdx_findBlock part hpart r₁⟩
    by_cases hj : j.val + 1 < part.blockLen k
    · have hr₂ : part.globalIdx hpart k ⟨j.val + 1, hj⟩ = r₂ := by
        ext; rw [globalIdx_succ_val part hpart k hj, congrArg Fin.val hr₁]
      have hstep := (isSocStepConsistent_iff _ _ _).mp (hy k).socStepConsistent j.val hj s
      rw [show (⟨j.val, Nat.lt_of_succ_lt hj⟩ : Fin (part.blockLen k)) = j from Fin.ext rfl]
        at hstep
      rw [show (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin R) = part.globalIdx hpart k j from hr₁.symm,
        show (⟨m + 1, hm⟩ : Fin R) = part.globalIdx hpart k ⟨j.val + 1, hj⟩ from hr₂.symm]
      simpa [subHorizon] using hstep
    · have hj_last : j = ⟨part.blockLen k - 1,
          Nat.sub_lt (hpart.blockLen_pos k) Nat.zero_lt_one⟩ := by
        ext; simp only; have := j.isLt; omega
      have hr₁_end : part.blockEnd hpart k = r₁ := by rw [blockEnd_eq_globalIdx, ← hj_last, hr₁]
      have hk_lt : k.val + 1 < M := by
        by_contra hge
        have hklast : k.succ = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext (by simp; omega)
        have hbend : (part.blockEnd hpart k).val = R - 1 := by
          rw [blockEnd_val, hklast, hpart.bound_last]
        have hr1v : (part.blockEnd hpart k).val = m := congrArg Fin.val hr₁_end
        omega
      let k' : Fin M := ⟨k.val + 1, hk_lt⟩
      let j' : Fin (part.blockLen k') := ⟨0, hpart.blockLen_pos k'⟩
      have hr₂ : part.globalIdx hpart k' j' = r₂ := by
        ext
        have hsucc := globalIdx_succ_zero_val part hpart hk_lt
        rw [show (⟨k.val, Nat.lt_of_succ_lt hk_lt⟩ : Fin M) = k from Fin.ext rfl,
          congrArg Fin.val hr₁_end] at hsucc
        exact hsucc
      rw [show (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin R) = part.blockEnd hpart k from hr₁_end.symm,
        show (⟨m + 1, hm⟩ : Fin R) = part.globalIdx hpart k' j' from hr₂.symm,
        blockEnd_eq_globalIdx]
      simp only [concatSchedule_globalIdx_soc, concatSchedule_globalIdx_charge,
        concatSchedule_globalIdx_discharge]
      change (y k').soc j' s = (y k).soc ⟨part.blockLen k - 1,
        Nat.sub_lt (hpart.blockLen_pos k) Nat.zero_lt_one⟩ s +
        H.weight (part.globalIdx hpart k' j') *
          ((P.storage s).effCharge * (y k').charge j' s -
            (y k').discharge j' s / (P.storage s).effDischarge)
      rw [(isSocTerminal_iff _ _).mp (hy k).socTerminal (hpart.blockLen_pos k) s]
      exact (isSocInitialized_iff _ _ _).mp (hy k').socInitialized (hpart.blockLen_pos k') s
  · intro hR s; have hM := hM_pos hR
    let kLast : Fin M := ⟨M - 1, Nat.sub_lt hM Nat.zero_lt_one⟩
    rw [← blockEnd_last part hpart hM hR, blockEnd_eq_globalIdx]
    simpa [subHorizon] using
      (isSocTerminal_iff _ _).mp (hy kLast).socTerminal (hpart.blockLen_pos kLast) s

private lemma restrictSchedule_isDispatchPrimalFeasible_of_socMin_boundaries
    {VRE Therm Stor K : Type*} {R M : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommRing K] [PartialOrder K] [Div K]
    {part : HorizonPartition R M} (hpart : part.IsContiguous)
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE R K}
    {x : DispatchSchedule VRE Therm Stor R K} (hx : IsDispatchPrimalFeasible P H x)
    (hbnd : ∀ (k : Fin M), k.val + 1 < M → ∀ s : Stor,
      x.soc (part.blockEnd hpart k) s = (P.storage s).socMin) (k : Fin M) :
    IsDispatchPrimalFeasible P (part.subHorizon hpart H k) (part.restrictSchedule hpart x k) := by
  rw [isDispatchPrimalFeasible_iff, isPowerBalanced_iff, isThermWithinBounds_iff,
    isVREWithinBounds_iff, isNspWithinBounds_iff, isSocInitialized_iff, isSocStepConsistent_iff,
    isSocTerminal_iff, isSocWithinBounds_iff, isChargeWithinBounds_iff,
    isDischargeWithinBounds_iff]
  refine ⟨fun j ↦ by simpa [subHorizon, restrictSchedule] using
      (isPowerBalanced_iff _ _ _).mp hx.powerBalanced (part.globalIdx hpart k j),
    fun j t ↦ by simpa [subHorizon, restrictSchedule] using
      (isThermWithinBounds_iff _ _).mp hx.thermWithinBounds (part.globalIdx hpart k j) t,
    fun j v ↦ by simpa [subHorizon, restrictSchedule] using
      (isVREWithinBounds_iff _ _ _).mp hx.vreWithinBounds (part.globalIdx hpart k j) v,
    fun j ↦ by simpa [subHorizon, restrictSchedule] using
      (isNspWithinBounds_iff _ _).mp hx.nspWithinBounds (part.globalIdx hpart k j),
    ?_, ?_, ?_,
    fun j s ↦ by simpa [restrictSchedule] using
      (isSocWithinBounds_iff _ _).mp hx.socWithinBounds (part.globalIdx hpart k j) s,
    fun j s ↦ by simpa [restrictSchedule] using
      (isChargeWithinBounds_iff _ _).mp hx.chargeWithinBounds (part.globalIdx hpart k j) s,
    fun j s ↦ by simpa [restrictSchedule] using
      (isDischargeWithinBounds_iff _ _).mp hx.dischargeWithinBounds (part.globalIdx hpart k j) s⟩
  · intro hkLen s
    have hR : 0 < R := Nat.zero_lt_of_lt (part.globalIdx hpart k ⟨0, hkLen⟩).isLt
    by_cases hk0 : k.val = 0
    · simpa [subHorizon, restrictSchedule, globalIdx_zero_eq part hpart hk0 hkLen hR] using
        (isSocInitialized_iff _ _ _).mp hx.socInitialized hR s
    · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hk'M : k' + 1 < M := by have := k.isLt; omega
      have hk_eq : k = ⟨k' + 1, hk'M⟩ := Fin.ext hk'
      subst hk_eq
      let kPrev : Fin M := ⟨k', Nat.lt_of_succ_lt hk'M⟩
      have hlt : (part.blockEnd hpart kPrev).val + 1 < R := by
        rw [← globalIdx_succ_zero_val part hpart hk'M]
        exact (part.globalIdx hpart ⟨k' + 1, hk'M⟩ ⟨0, hkLen⟩).isLt
      have hstep := (isSocStepConsistent_iff _ _ _).mp hx.socStepConsistent
        (part.blockEnd hpart kPrev).val hlt s
      rw [globalIdx_succ_zero_eq part hpart hk'M hkLen hlt,
        show (⟨(part.blockEnd hpart kPrev).val, Nat.lt_of_succ_lt hlt⟩ : Fin R) =
          part.blockEnd hpart kPrev from Fin.ext rfl, hbnd kPrev hk'M s] at hstep
      simpa [subHorizon, restrictSchedule] using hstep
  · intro j hj s
    have hlt : (part.globalIdx hpart k ⟨j, Nat.lt_of_succ_lt hj⟩).val + 1 < R := by
      rw [← globalIdx_succ_val part hpart k hj]
      exact (part.globalIdx hpart k ⟨j + 1, hj⟩).isLt
    have hstep := (isSocStepConsistent_iff _ _ _).mp hx.socStepConsistent
      (part.globalIdx hpart k ⟨j, Nat.lt_of_succ_lt hj⟩).val hlt s
    rw [globalIdx_succ_eq part hpart k hj hlt,
      show (⟨(part.globalIdx hpart k ⟨j, Nat.lt_of_succ_lt hj⟩).val,
        Nat.lt_of_succ_lt hlt⟩ : Fin R) =
        part.globalIdx hpart k ⟨j, Nat.lt_of_succ_lt hj⟩ from Fin.ext rfl] at hstep
    simpa [subHorizon, restrictSchedule] using hstep
  · intro hkLen s
    by_cases hk_lt : k.val + 1 < M
    · simpa [restrictSchedule, blockEnd_eq_globalIdx] using hbnd k hk_lt s
    · have hM : 0 < M := Nat.zero_lt_of_lt k.isLt
      have hR : 0 < R := Nat.zero_lt_of_lt (part.blockEnd hpart k).isLt
      have hk_eq : k = ⟨M - 1, Nat.sub_lt hM Nat.zero_lt_one⟩ := by ext; simp only; omega
      have hgoal : part.blockEnd hpart k = ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩ := by
        rw [hk_eq, blockEnd_last part hpart hM hR]
      rw [blockEnd_eq_globalIdx] at hgoal
      simpa [restrictSchedule, hgoal] using (isSocTerminal_iff _ _).mp hx.socTerminal hR s

/-- **Exact disaggregation theorem across `socMin` boundaries**: if `x` is primal feasible and
reaches `socMin` at every interior block end `part.blockEnd hpart k` (`k.val + 1 < M`), then
1. every restricted submodel schedule `part.restrictSchedule hpart x k` is primal feasible,
2. the sum of submodel objectives equals `x.objective P H`, and
3. if `x` is primal optimal on `H`, then every `part.restrictSchedule hpart x k` is primal
   optimal on its block submodel, and concatenating any family `y` of block-optimal schedules
   yields a full-horizon primal optimal schedule with the same objective value. -/
theorem exact_disaggregation_of_socMin_boundaries
    {VRE Therm Stor K : Type*} {R M : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {part : HorizonPartition R M} (hpart : part.IsContiguous)
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE R K}
    {x : DispatchSchedule VRE Therm Stor R K} (hx : IsDispatchPrimalFeasible P H x)
    (hbnd : ∀ (k : Fin M), k.val + 1 < M → ∀ s : Stor,
      x.soc (part.blockEnd hpart k) s = (P.storage s).socMin) :
    (∀ k : Fin M,
      IsDispatchPrimalFeasible P (part.subHorizon hpart H k) (part.restrictSchedule hpart x k)) ∧
    (part.subObjective hpart P H (part.restrictSchedule hpart x) = x.objective P H) ∧
    (IsDispatchPrimalOptimal P H x →
      (∀ k : Fin M,
        IsDispatchPrimalOptimal P (part.subHorizon hpart H k) (part.restrictSchedule hpart x k)) ∧
      (∀ y : ∀ k : Fin M, DispatchSchedule VRE Therm Stor (part.blockLen k) K,
        (∀ k : Fin M, IsDispatchPrimalOptimal P (part.subHorizon hpart H k) (y k)) →
        IsDispatchPrimalOptimal P H (part.concatSchedule hpart y) ∧
        part.subObjective hpart P H y = x.objective P H)) := by
  classical
  have hfeas_sub := restrictSchedule_isDispatchPrimalFeasible_of_socMin_boundaries hpart hx hbnd
  have hobj_sub :
      part.subObjective hpart P H (part.restrictSchedule hpart x) = x.objective P H := by
    rw [subObjective_eq]; simp_rw [DispatchSchedule.objective_eq]
    rw [sum_horizonPartition_eq part hpart]; simp [subHorizon, restrictSchedule]
  refine ⟨hfeas_sub, hobj_sub, fun hx_opt ↦ ?_⟩
  have hopt_sub : ∀ k : Fin M,
      IsDispatchPrimalOptimal P (part.subHorizon hpart H k) (part.restrictSchedule hpart x k) := by
    intro k
    rw [isDispatchPrimalOptimal_iff]
    refine ⟨hfeas_sub k, fun z hz ↦ ?_⟩
    let y' : ∀ k' : Fin M, DispatchSchedule VRE Therm Stor (part.blockLen k') K :=
      fun k' ↦ if hk : k' = k then hk ▸ z else part.restrictSchedule hpart x k'
    have hy' : ∀ k' : Fin M,
        IsDispatchPrimalFeasible P (part.subHorizon hpart H k') (y' k') := fun k' ↦ by
      by_cases hk : k' = k
      · subst hk; simpa [y'] using hz
      · simpa [y', hk] using hfeas_sub k'
    have hle := hx_opt.objective_le (isDispatchPrimalFeasible_concatSchedule hpart hy')
    rw [← hobj_sub, ← objective_concatSchedule part hpart P H y'] at hle
    simp only [subObjective_eq] at hle
    have hsplit_x := (Finset.add_sum_erase Finset.univ
      (fun k' ↦ (part.restrictSchedule hpart x k').objective P (part.subHorizon hpart H k'))
      (Finset.mem_univ k)).symm
    have hsplit_y : (∑ k' : Fin M, (y' k').objective P (part.subHorizon hpart H k')) =
        z.objective P (part.subHorizon hpart H k) +
        ∑ k' ∈ Finset.univ.erase k,
          (part.restrictSchedule hpart x k').objective P (part.subHorizon hpart H k') := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      refine congrArg₂ (· + ·) (by simp [y'])
        (Finset.sum_congr rfl fun k' hk' ↦ by simp [y', Finset.ne_of_mem_erase hk'])
    linarith
  refine ⟨hopt_sub, fun y hy_opt ↦ ?_⟩
  have hsub_eq : part.subObjective hpart P H y = x.objective P H := by
    rw [← hobj_sub, subObjective_eq, subObjective_eq]
    exact Finset.sum_congr rfl fun k _ ↦
      le_antisymm ((hy_opt k).objective_le (hfeas_sub k))
        ((hopt_sub k).objective_le (hy_opt k).isDispatchPrimalFeasible)
  refine ⟨(isDispatchPrimalOptimal_iff _ _ _).mpr ⟨isDispatchPrimalFeasible_concatSchedule hpart
      fun k ↦ (hy_opt k).isDispatchPrimalFeasible, fun x' hx' ↦ ?_⟩, hsub_eq⟩
  rw [← objective_concatSchedule part hpart P H y, hsub_eq]
  exact hx_opt.objective_le hx'

/-- Reindex a dispatch horizon along a horizon length equality `R₁ = R₂`. -/
def castHorizon {VRE K : Type*} {R₁ R₂ : ℕ} (h : R₁ = R₂)
    (H : DispatchHorizon VRE R₁ K) : DispatchHorizon VRE R₂ K where
  weight r := H.weight (r.cast h.symm)
  demand r := H.demand (r.cast h.symm)
  capFactor r v := H.capFactor (r.cast h.symm) v

/-- Well-posedness is preserved under `castHorizon`. -/
theorem castHorizon_isWellPosed {VRE K : Type*} {R₁ R₂ : ℕ} [Preorder K] [Zero K]
    (h : R₁ = R₂) {H : DispatchHorizon VRE R₁ K} (hH : H.IsWellPosed) :
    (castHorizon h H).IsWellPosed := by
  exact (DispatchHorizon.isWellPosed_iff _).mpr
    ⟨fun _r ↦ hH.weight_pos _, fun _r ↦ hH.demand_nonneg _, fun _r v ↦ hH.capFactor_nonneg _ v⟩

/-- Reindex a dispatch schedule along a horizon length equality `R₁ = R₂`. -/
def castSchedule {VRE Therm Stor K : Type*} {R₁ R₂ : ℕ} (h : R₁ = R₂)
    (x : DispatchSchedule VRE Therm Stor R₁ K) : DispatchSchedule VRE Therm Stor R₂ K where
  genVRE r v := x.genVRE (r.cast h.symm) v
  genTherm r t := x.genTherm (r.cast h.symm) t
  nsp r := x.nsp (r.cast h.symm)
  charge r s := x.charge (r.cast h.symm) s
  discharge r s := x.discharge (r.cast h.symm) s
  soc r s := x.soc (r.cast h.symm) s

/-- Objective value is preserved under `castHorizon` and `castSchedule`. -/
theorem objective_castSchedule {VRE Therm Stor K : Type*} {R₁ R₂ : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommSemiring K] (h : R₁ = R₂)
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R₁ K)
    (x : DispatchSchedule VRE Therm Stor R₁ K) :
    (castSchedule h x).objective P (castHorizon h H) = x.objective P H := by
  subst h; rfl

/-- Primal feasibility is preserved under `castHorizon` and `castSchedule`. -/
theorem isDispatchPrimalFeasible_castSchedule_iff {VRE Therm Stor K : Type*} {R₁ R₂ : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommRing K] [PartialOrder K] [Div K]
    (h : R₁ = R₂) (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R₁ K)
    (x : DispatchSchedule VRE Therm Stor R₁ K) :
    IsDispatchPrimalFeasible P (castHorizon h H) (castSchedule h x) ↔
      IsDispatchPrimalFeasible P H x := by
  subst h; rfl

/-- Primal optimality is preserved under `castHorizon` and `castSchedule`. -/
theorem isDispatchPrimalOptimal_castSchedule_iff {VRE Therm Stor K : Type*} {R₁ R₂ : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommRing K] [PartialOrder K] [Div K]
    (h : R₁ = R₂) (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R₁ K)
    (x : DispatchSchedule VRE Therm Stor R₁ K) :
    IsDispatchPrimalOptimal P (castHorizon h H) (castSchedule h x) ↔
      IsDispatchPrimalOptimal P H x := by
  subst h; rfl

/-- When all blocks of a contiguous partition have uniform length `L`, `subObjective` coincides
with `multiDispatchObjective` on the casted block horizons and schedules. -/
theorem subObjective_eq_multiDispatchObjective_of_uniform {VRE Therm Stor K : Type*}
    {R M L : ℕ} [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommSemiring K]
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (hLen : ∀ k : Fin M, part.blockLen k = L)
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (y : ∀ k : Fin M, DispatchSchedule VRE Therm Stor (part.blockLen k) K) :
    part.subObjective hpart P H y =
      multiDispatchObjective P
        (fun k ↦ castHorizon (hLen k) (part.subHorizon hpart H k))
        (fun k ↦ castSchedule (hLen k) (y k)) := by
  simp only [subObjective_eq, multiDispatchObjective_eq]
  exact Finset.sum_congr rfl fun k _ ↦
    (objective_castSchedule (hLen k) P (part.subHorizon hpart H k) (y k)).symm

end HorizonPartition

end Partition

/-! ### 2. Consecutive Empty-Storage Cut Construction -/

section ConsecutiveEmptyCuts

/-- Boundary index set `{0, R} ∪ splits ∪ (splits + 1)` generated by interior split periods. -/
def cutPoints {R : ℕ} (splits : Finset (Fin R)) : Finset ℕ :=
  ({0, R} : Finset ℕ) ∪ splits.image Fin.val ∪ splits.image (fun r : Fin R ↦ r.val + 1)

private lemma zero_mem_cutPoints {R : ℕ} (splits : Finset (Fin R)) : 0 ∈ cutPoints splits := by
  simp [cutPoints]

private lemma horizon_mem_cutPoints {R : ℕ} (splits : Finset (Fin R)) : R ∈ cutPoints splits := by
  simp [cutPoints]

private lemma val_mem_cutPoints {R : ℕ} {splits : Finset (Fin R)} {r : Fin R}
    (hr : r ∈ splits) : r.val ∈ cutPoints splits := by
  simp only [cutPoints, Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inr ⟨r, hr, rfl⟩)

private lemma succ_mem_cutPoints {R : ℕ} {splits : Finset (Fin R)} {r : Fin R}
    (hr : r ∈ splits) : r.val + 1 ∈ cutPoints splits := by
  simp only [cutPoints, Finset.mem_union, Finset.mem_image]; exact Or.inr ⟨r, hr, rfl⟩

private lemma le_horizon_of_mem_cutPoints {R : ℕ} {splits : Finset (Fin R)} {n : ℕ}
    (hn : n ∈ cutPoints splits) : n ≤ R := by
  simp only [cutPoints, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image] at hn
  rcases hn with ((rfl | rfl) | ⟨r, _, rfl⟩) | ⟨r, _, rfl⟩
  · exact Nat.zero_le R
  · exact le_rfl
  · exact r.isLt.le
  · exact r.isLt

/-- The sorted list of cut points is nonempty (`length > 0`). -/
theorem cutPoints_sort_length_pos {R : ℕ} (splits : Finset (Fin R)) :
    0 < ((cutPoints splits).sort (· ≤ ·)).length :=
  List.length_pos_of_mem ((Finset.mem_sort (· ≤ ·)).mpr (zero_mem_cutPoints splits))

/-- Sorted contiguous horizon partition induced by a finite set of interior split periods
`splits : Finset (Fin R)`. -/
def disaggPartitionOfSplits {R : ℕ} (splits : Finset (Fin R)) :
    Σ M, HorizonPartition R M :=
  ⟨((cutPoints splits).sort (· ≤ ·)).length - 1, {
    bound := fun i ↦ ((cutPoints splits).sort (· ≤ ·))[i.val]'(by
      have hpos := cutPoints_sort_length_pos splits; omega)
  }⟩

/-- Contiguity of `disaggPartitionOfSplits splits` for any split set `splits : Finset (Fin R)`. -/
theorem disaggPartitionOfSplits_isContiguous {R : ℕ} (splits : Finset (Fin R)) :
    (disaggPartitionOfSplits splits).2.IsContiguous := by
  let L := (cutPoints splits).sort (· ≤ ·)
  have hpos := cutPoints_sort_length_pos splits
  have hM_eq : (disaggPartitionOfSplits splits).1 = L.length - 1 := rfl
  have hstrict : StrictMono (disaggPartitionOfSplits splits).2.bound := fun i j hij ↦ by
    have hi : i.val < L.length := by have := i.isLt; omega
    have hj : j.val < L.length := by have := j.isLt; omega
    refine lt_of_le_of_ne (((cutPoints splits).pairwise_sort (· ≤ ·)).rel_get_of_lt
      (Fin.lt_def.mpr hij)) fun heq ↦ ?_
    have hveq : i.val = j.val := congrArg (Fin.val : Fin L.length → ℕ)
      ((List.nodup_iff_injective_getElem.mp ((cutPoints splits).sort_nodup (· ≤ ·)))
        (a₁ := ⟨i.val, hi⟩) (a₂ := ⟨j.val, hj⟩) heq)
    omega
  refine ⟨?_, ?_, hstrict⟩
  · obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp
      ((Finset.mem_sort (· ≤ ·)).mpr (zero_mem_cutPoints splits))
    have hidx_lt' : idx < L.length := hidx_lt
    have hle : L[0]'(by omega) ≤ L[idx]'hidx_lt' :=
      hstrict.monotone (Fin.zero_le (⟨idx, by rw [hM_eq]; omega⟩ : Fin _))
    rw [hidx_eq] at hle; exact Nat.eq_zero_of_le_zero hle
  · obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp
      ((Finset.mem_sort (· ≤ ·)).mpr (horizon_mem_cutPoints splits))
    have hidx_lt' : idx < L.length := hidx_lt
    have hM_lt : (disaggPartitionOfSplits splits).1 < L.length := by rw [hM_eq]; omega
    have hle1 : L[idx]'hidx_lt' ≤ L[(disaggPartitionOfSplits splits).1]'hM_lt :=
      hstrict.monotone (Fin.le_last (⟨idx, by rw [hM_eq]; omega⟩ : Fin _))
    rw [hidx_eq] at hle1
    exact le_antisymm (le_horizon_of_mem_cutPoints
      ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hM_lt))) hle1

/-- Every interior boundary `part.blockEnd hpart k` (`k.val + 1 < M`) of `disaggPartitionOfSplits`
has storage state of charge equal to `socMin` for every storage unit `s`. -/
theorem disaggPartitionOfSplits_blockEnd_socMin {VRE Therm Stor K : Type*} {R : ℕ}
    (P : DispatchParameters VRE Therm Stor K) (x : DispatchSchedule VRE Therm Stor R K)
    (splits : Finset (Fin R))
    (hsoc : ∀ r ∈ splits, ∀ s : Stor,
      (∀ hr : 0 < r.val,
        x.soc ⟨r.val - 1, Nat.lt_trans (Nat.sub_lt hr Nat.zero_lt_one) r.isLt⟩ s =
          (P.storage s).socMin) ∧
      x.soc r s = (P.storage s).socMin)
    (k : Fin (disaggPartitionOfSplits splits).1)
    (hk : k.val + 1 < (disaggPartitionOfSplits splits).1) (s : Stor) :
    x.soc ((disaggPartitionOfSplits splits).2.blockEnd
      (disaggPartitionOfSplits_isContiguous splits) k) s = (P.storage s).socMin := by
  let part := (disaggPartitionOfSplits splits).2
  let hpart := disaggPartitionOfSplits_isContiguous splits
  let M := (disaggPartitionOfSplits splits).1
  let b := part.bound k.succ
  have hb_pos : 0 < b := hpart.bound_zero ▸ hpart.strictMono (Fin.succ_pos k)
  have hb_lt_R : b < R := by
    have hlt := hpart.strictMono ((Fin.lt_def (a := k.succ) (b := ⟨M, Nat.lt_succ_self M⟩)).mpr hk)
    rw [hpart.bound_last] at hlt; exact hlt
  have hb_mem : b ∈ cutPoints splits := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  simp only [cutPoints, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image] at hb_mem
  rcases hb_mem with ((hb0 | hbR) | ⟨r, hr, hrb⟩) | ⟨r, hr, hrb⟩
  · omega
  · omega
  · have hr_pos : 0 < r.val := by omega
    rw [show part.blockEnd hpart k =
        ⟨r.val - 1, Nat.lt_trans (Nat.sub_lt hr_pos Nat.zero_lt_one) r.isLt⟩ from
      Fin.ext (by rw [HorizonPartition.blockEnd_val]; simp only [b, hrb])]
    exact (hsoc r hr s).1 hr_pos
  · rw [show part.blockEnd hpart k = r from
      Fin.ext (by rw [HorizonPartition.blockEnd_val]; simp only [b, ← hrb]; omega)]
    exact (hsoc r hr s).2

/-- Every split period `r ∈ splits` appears as an isolated single-period (`blockLen k = 1`)
submodel in `disaggPartitionOfSplits splits`. -/
theorem disaggPartitionOfSplits_mem_splits_single {R : ℕ} (splits : Finset (Fin R))
    {r : Fin R} (hr : r ∈ splits) :
    ∃ k : Fin (disaggPartitionOfSplits splits).1,
      (disaggPartitionOfSplits splits).2.blockLen k = 1 ∧
      (disaggPartitionOfSplits splits).2.globalIdx
        (disaggPartitionOfSplits_isContiguous splits) k
        ⟨0, (disaggPartitionOfSplits_isContiguous splits).blockLen_pos k⟩ = r := by
  let part := (disaggPartitionOfSplits splits).2
  let hpart := disaggPartitionOfSplits_isContiguous splits
  let M := (disaggPartitionOfSplits splits).1
  have hpos := cutPoints_sort_length_pos splits
  obtain ⟨i₁, hi₁_lt, hi₁_eq⟩ := List.mem_iff_getElem.mp
    ((Finset.mem_sort (· ≤ ·)).mpr (val_mem_cutPoints hr))
  obtain ⟨i₂, hi₂_lt, hi₂_eq⟩ := List.mem_iff_getElem.mp
    ((Finset.mem_sort (· ≤ ·)).mpr (succ_mem_cutPoints hr))
  let j₁ : Fin (M + 1) := ⟨i₁, by simp only [M, disaggPartitionOfSplits]; omega⟩
  let j₂ : Fin (M + 1) := ⟨i₂, by simp only [M, disaggPartitionOfSplits]; omega⟩
  have hj₁ : part.bound j₁ = r.val := hi₁_eq
  have hj₂ : part.bound j₂ = r.val + 1 := hi₂_eq
  have hj_lt : j₁ < j₂ := by
    by_contra hle; push Not at hle
    have hmono : part.bound j₂ ≤ part.bound j₁ := hpart.monotone hle; omega
  have _hj₂_lt : j₂.val < M + 1 := j₂.isLt
  have hadj : j₂.val = j₁.val + 1 := by
    by_contra hne
    have hlt2 : j₁.val + 1 < j₂.val := by have : j₁.val < j₂.val := hj_lt; omega
    let jMid : Fin (M + 1) := ⟨j₁.val + 1, by omega⟩
    have hm1 : part.bound j₁ < part.bound jMid := hpart.strictMono
      ((Fin.lt_def (a := j₁) (b := jMid)).mpr (by change j₁.val < j₁.val + 1; omega))
    have hm2 : part.bound jMid < part.bound j₂ :=
      hpart.strictMono ((Fin.lt_def (a := jMid) (b := j₂)).mpr hlt2)
    omega
  let k : Fin M := ⟨j₁.val, by omega⟩
  have hk_cs : k.castSucc = j₁ := Fin.ext rfl
  refine ⟨k, ?_, ?_⟩
  · rw [HorizonPartition.blockLen_def, hk_cs, show k.succ = j₂ from Fin.ext hadj.symm, hj₁, hj₂]
    omega
  · ext; change part.bound k.castSucc + 0 = r.val; rw [hk_cs, hj₁, add_zero]

/-- **Exact disaggregation theorem from consecutive empty-storage periods**: given interior split
periods `splits : Finset (Fin R)` where `x.soc (r - 1) s = socMin` and `x.soc r s = socMin`, the
sorted cut partition `disaggPartitionOfSplits splits` is contiguous, isolates every `r ∈ splits`
into a single-period (`blockLen k = 1`) unlinked submodel, preserves total objective, and transfers
primal feasibility and primal optimality bijectively between the full horizon and the submodels. -/
theorem exact_disaggregation_of_consecutive_empty
    {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE R K}
    {x : DispatchSchedule VRE Therm Stor R K} (hx : IsDispatchPrimalFeasible P H x)
    (splits : Finset (Fin R))
    (hsoc : ∀ r ∈ splits, ∀ s : Stor,
      (∀ hr : 0 < r.val,
        x.soc ⟨r.val - 1, Nat.lt_trans (Nat.sub_lt hr Nat.zero_lt_one) r.isLt⟩ s =
          (P.storage s).socMin) ∧
      x.soc r s = (P.storage s).socMin) :
    let part := (disaggPartitionOfSplits splits).2
    let hpart := disaggPartitionOfSplits_isContiguous splits
    (∀ r ∈ splits, ∃ k : Fin (disaggPartitionOfSplits splits).1,
      part.blockLen k = 1 ∧ part.globalIdx hpart k ⟨0, hpart.blockLen_pos k⟩ = r) ∧
    (∀ k : Fin (disaggPartitionOfSplits splits).1,
      IsDispatchPrimalFeasible P (part.subHorizon hpart H k) (part.restrictSchedule hpart x k)) ∧
    (part.subObjective hpart P H (part.restrictSchedule hpart x) = x.objective P H) ∧
    (IsDispatchPrimalOptimal P H x →
      (∀ k : Fin (disaggPartitionOfSplits splits).1,
        IsDispatchPrimalOptimal P (part.subHorizon hpart H k) (part.restrictSchedule hpart x k)) ∧
      (∀ y : ∀ k : Fin (disaggPartitionOfSplits splits).1,
          DispatchSchedule VRE Therm Stor (part.blockLen k) K,
        (∀ k : Fin (disaggPartitionOfSplits splits).1,
          IsDispatchPrimalOptimal P (part.subHorizon hpart H k) (y k)) →
        IsDispatchPrimalOptimal P H (part.concatSchedule hpart y) ∧
        part.subObjective hpart P H y = x.objective P H)) := by
  intro part hpart
  exact ⟨fun r hr ↦ disaggPartitionOfSplits_mem_splits_single splits hr,
    HorizonPartition.exact_disaggregation_of_socMin_boundaries hpart hx
      (disaggPartitionOfSplits_blockEnd_socMin P x splits hsoc)⟩

/-- When `x` is primal optimal on `(P, H)` with positive discharge costs (or strictly lossy
round-trip efficiencies and positive generation/NSP costs), any period `r` flanked by consecutive
empty storage states (`soc (r - 1) = soc r = socMin`) has zero storage charging and discharging
(`x.charge r s = 0 ∧ x.discharge r s = 0`). -/
theorem charge_discharge_eq_zero_of_consecutive_empty
    {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE R K}
    {x : DispatchSchedule VRE Therm Stor R K}
    (hx : IsDispatchPrimalOptimal P H x) (hP : P.IsPhysical) (hH : H.IsWellPosed)
    (hcVRE : ∀ v, 0 ≤ P.genCostVRE v) (hcTherm : ∀ t, 0 ≤ P.genCostTherm t)
    (hcNsp : 0 ≤ P.nspCost)
    (hrt : ∀ s', (P.storage s').effCharge * (P.storage s').effDischarge ≤ 1)
    {r : Fin R}
    (hsoc : ∀ s' : Stor,
      (∀ hr : 0 < r.val,
        x.soc ⟨r.val - 1, Nat.lt_trans (Nat.sub_lt hr Nat.zero_lt_one) r.isLt⟩ s' =
          (P.storage s').socMin) ∧
      x.soc r s' = (P.storage s').socMin)
    {s : Stor} (hdis : 0 < (P.storage s).disCost) :
    x.charge r s = 0 ∧ x.discharge r s = 0 := by
  classical
  have hdisagg := exact_disaggregation_of_consecutive_empty hx.isDispatchPrimalFeasible {r}
    (fun r' hr' s' ↦ by obtain rfl := Finset.mem_singleton.mp hr'; exact hsoc s')
  obtain ⟨k, hk1, hr_eq⟩ := hdisagg.1 r (Finset.mem_singleton_self r)
  have hzero := ((HorizonPartition.isDispatchPrimalOptimal_castSchedule_iff hk1 P _ _).mpr
    ((hdisagg.2.2.2 hx).1 k)).unlinked_charge_discharge_eq_zero_of_disCost_pos hP
    (HorizonPartition.castHorizon_isWellPosed hk1
      ((disaggPartitionOfSplits_isContiguous {r}).subHorizon_isWellPosed hH k))
    hcVRE hcTherm hcNsp hrt hdis
  have h0_eq : (0 : Fin 1).cast hk1.symm =
      ⟨0, (disaggPartitionOfSplits_isContiguous {r}).blockLen_pos k⟩ := by ext; simp
  simpa [HorizonPartition.castSchedule, HorizonPartition.restrictSchedule, h0_eq, hr_eq] using hzero

end ConsecutiveEmptyCuts

/-! ### 3. Chronological Block Aggregation and Unconditional Lower Bound -/

section ChronologicalAggregation

private lemma weightedAvg_nonneg {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (w a : ι → K) (W : K) (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hW : 0 ≤ W) : 0 ≤ (∑ i ∈ s, w i * a i) / W :=
  div_nonneg (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (ha i hi)) hW

private lemma weightedAvg_le {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (w a b : ι → K) (W : K) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hab : ∀ i ∈ s, a i ≤ b i) (hW : 0 ≤ W) :
    (∑ i ∈ s, w i * a i) / W ≤ (∑ i ∈ s, w i * b i) / W :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hab i hi) (hw i hi)) hW

private lemma weightedAvg_const_le {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (w a : ι → K) (c : K) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hac : ∀ i ∈ s, a i ≤ c) (hW : 0 < ∑ i ∈ s, w i) :
    (∑ i ∈ s, w i * a i) / (∑ i ∈ s, w i) ≤ c := by
  rw [div_le_iff₀ hW, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi ↦
    (mul_le_mul_of_nonneg_left (hac i hi) (hw i hi)).trans_eq (mul_comm _ _)

private lemma weightedAvg_box {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (w a : ι → K) (c : K) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hac : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ c) (hW : 0 < ∑ i ∈ s, w i) :
    0 ≤ (∑ i ∈ s, w i * a i) / (∑ i ∈ s, w i) ∧
      (∑ i ∈ s, w i * a i) / (∑ i ∈ s, w i) ≤ c :=
  ⟨weightedAvg_nonneg s w a _ hw (fun i hi ↦ (hac i hi).1) hW.le,
    weightedAvg_const_le s w a c hw (fun i hi ↦ (hac i hi).2) hW⟩

private lemma weightedAvg_mul_const_le {ι K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (s : Finset ι) (w a b : ι → K) (c W : K)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hab : ∀ i ∈ s, a i ≤ c * b i) (hW : 0 ≤ W) :
    (∑ i ∈ s, w i * a i) / W ≤ c * ((∑ i ∈ s, w i * b i) / W) := by
  rw [mul_div_assoc', Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i hi ↦ ?_) hW
  calc w i * a i ≤ w i * (c * b i) := mul_le_mul_of_nonneg_left (hab i hi) (hw i hi)
    _ = c * (w i * b i) := by ring

private lemma sum_weightedAvg {ι κ K : Type*} [Fintype κ] [Field K]
    (s : Finset ι) (w : ι → K) (f : ι → κ → K) (W : K) :
    (∑ c : κ, (∑ i ∈ s, w i * f i c) / W) = (∑ i ∈ s, w i * ∑ c : κ, f i c) / W := by
  rw [← Finset.sum_div, Finset.sum_comm]
  exact congrArg (· / W) (Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm)

private lemma sum_mul_weightedAvg {ι κ K : Type*} [Fintype κ] [Field K]
    (s : Finset ι) (w : ι → K) (c : κ → K) (g : ι → κ → K) (W : K) :
    (∑ i : κ, c i * ((∑ j ∈ s, w j * g j i) / W)) =
      (∑ j ∈ s, w j * ∑ i : κ, c i * g j i) / W := by
  simp_rw [mul_div_assoc', Finset.mul_sum]; rw [← Finset.sum_div, Finset.sum_comm]
  exact congrArg (· / W) (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Aggregate a dispatch horizon `H` over `R` periods into `M` chronological blocks using
contiguous partition `part`: block weights are summed and demands / VRE capacity factors are
`H.weight`-weighted block averages. -/
@[expose] def HorizonPartition.aggregateHorizon {VRE K : Type*} {R M : ℕ} [Field K]
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (H : DispatchHorizon VRE R K) : DispatchHorizon VRE M K where
  weight k := ∑ j : Fin (part.blockLen k), H.weight (part.globalIdx hpart k j)
  demand k := (∑ j : Fin (part.blockLen k),
    H.weight (part.globalIdx hpart k j) * H.demand (part.globalIdx hpart k j)) /
    (∑ j : Fin (part.blockLen k), H.weight (part.globalIdx hpart k j))
  capFactor k v := (∑ j : Fin (part.blockLen k),
    H.weight (part.globalIdx hpart k j) * H.capFactor (part.globalIdx hpart k j) v) /
    (∑ j : Fin (part.blockLen k), H.weight (part.globalIdx hpart k j))

/-- Block weights of `part.aggregateHorizon hpart H` are strictly positive when `H` is
well-posed. -/
theorem HorizonPartition.aggregateHorizon_weight_pos {VRE K : Type*} {R M : ℕ}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    {H : DispatchHorizon VRE R K} (hH : H.IsWellPosed) (k : Fin M) :
    0 < (part.aggregateHorizon hpart H).weight k := by
  change 0 < ∑ j : Fin (part.blockLen k), H.weight (part.globalIdx hpart k j)
  exact Finset.sum_pos (fun j _ ↦ hH.weight_pos _)
    ⟨⟨0, hpart.blockLen_pos k⟩, Finset.mem_univ _⟩

/-- Chronological block aggregation preserves horizon well-posedness. -/
theorem HorizonPartition.aggregateHorizon_isWellPosed {VRE K : Type*} {R M : ℕ}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    {H : DispatchHorizon VRE R K} (hH : H.IsWellPosed) :
    (part.aggregateHorizon hpart H).IsWellPosed := by
  exact (DispatchHorizon.isWellPosed_iff _).mpr
    ⟨fun k ↦ part.aggregateHorizon_weight_pos hpart hH k,
      fun k ↦ weightedAvg_nonneg Finset.univ _ _ _ (fun _ _ ↦ (hH.weight_pos _).le)
        (fun _ _ ↦ hH.demand_nonneg _) (part.aggregateHorizon_weight_pos hpart hH k).le,
      fun k v ↦ weightedAvg_nonneg Finset.univ _ _ _ (fun _ _ ↦ (hH.weight_pos _).le)
        (fun _ _ ↦ hH.capFactor_nonneg _ v) (part.aggregateHorizon_weight_pos hpart hH k).le⟩

/-- Aggregate a full-horizon dispatch schedule `x` into an `M`-block schedule using
`H.weight`-weighted block averages for generation, non-served power, charging, and discharging,
and end-of-block state of charge `x.soc (part.blockEnd hpart k) s`. -/
@[expose] def HorizonPartition.aggregateSchedule {VRE Therm Stor K : Type*} {R M : ℕ} [Field K]
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (H : DispatchHorizon VRE R K) (x : DispatchSchedule VRE Therm Stor R K) :
    DispatchSchedule VRE Therm Stor M K where
  genVRE k v := (∑ j : Fin (part.blockLen k),
    H.weight (part.globalIdx hpart k j) * x.genVRE (part.globalIdx hpart k j) v) /
    (part.aggregateHorizon hpart H).weight k
  genTherm k t := (∑ j : Fin (part.blockLen k),
    H.weight (part.globalIdx hpart k j) * x.genTherm (part.globalIdx hpart k j) t) /
    (part.aggregateHorizon hpart H).weight k
  nsp k := (∑ j : Fin (part.blockLen k),
    H.weight (part.globalIdx hpart k j) * x.nsp (part.globalIdx hpart k j)) /
    (part.aggregateHorizon hpart H).weight k
  charge k s := (∑ j : Fin (part.blockLen k),
    H.weight (part.globalIdx hpart k j) * x.charge (part.globalIdx hpart k j) s) /
    (part.aggregateHorizon hpart H).weight k
  discharge k s := (∑ j : Fin (part.blockLen k),
    H.weight (part.globalIdx hpart k j) * x.discharge (part.globalIdx hpart k j) s) /
    (part.aggregateHorizon hpart H).weight k
  soc k s := x.soc (part.blockEnd hpart k) s

/-- Chronological block aggregation preserves the exact dispatch objective value. -/
theorem HorizonPartition.objective_aggregateSchedule {VRE Therm Stor K : Type*} {R M : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (P : DispatchParameters VRE Therm Stor K) {H : DispatchHorizon VRE R K}
    (hH : H.IsWellPosed) (x : DispatchSchedule VRE Therm Stor R K) :
    (part.aggregateSchedule hpart H x).objective P (part.aggregateHorizon hpart H) =
      x.objective P H := by
  rw [DispatchSchedule.objective_eq, DispatchSchedule.objective_eq,
    HorizonPartition.sum_horizonPartition_eq part hpart]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hW := (part.aggregateHorizon_weight_pos hpart hH k).ne'
  simp only [HorizonPartition.aggregateSchedule, HorizonPartition.aggregateHorizon] at hW ⊢
  rw [sum_mul_weightedAvg Finset.univ (fun j ↦ H.weight (part.globalIdx hpart k j))
      P.genCostVRE (fun j v ↦ x.genVRE (part.globalIdx hpart k j) v),
    sum_mul_weightedAvg Finset.univ (fun j ↦ H.weight (part.globalIdx hpart k j))
      P.genCostTherm (fun j t ↦ x.genTherm (part.globalIdx hpart k j) t),
    sum_mul_weightedAvg Finset.univ (fun j ↦ H.weight (part.globalIdx hpart k j))
      (fun s ↦ (P.storage s).disCost) (fun j s ↦ x.discharge (part.globalIdx hpart k j) s),
    mul_div_assoc', Finset.mul_sum]
  rw [← add_div, ← add_div, ← add_div, mul_div_cancel₀ _ hW,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mul_add, Finset.mul_sum, mul_left_comm P.nspCost]

private lemma soc_telescope_within_block {VRE Therm Stor K : Type*} {R M : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [Field K] [PartialOrder K]
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (x : DispatchSchedule VRE Therm Stor R K) (hx : IsDispatchPrimalFeasible P H x)
    (k : Fin M) (s : Stor) :
    ∀ (m : ℕ) (hm : m < part.blockLen k),
      x.soc (part.globalIdx hpart k ⟨m, hm⟩) s =
        (if _hk : k.val = 0 then (P.storage s).socMin else
          x.soc (part.blockEnd hpart ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩)
            s) +
        ∑ j : Fin (m + 1),
          H.weight (part.globalIdx hpart k ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) *
            ((P.storage s).effCharge *
              x.charge (part.globalIdx hpart k ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) s -
            x.discharge (part.globalIdx hpart k ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) s /
              (P.storage s).effDischarge) := by
  intro m; induction m with
  | zero =>
    intro hm; rw [Fin.sum_univ_one]; simp only [Fin.val_zero]
    have hR : 0 < R := Nat.zero_lt_of_lt (part.globalIdx hpart k ⟨0, hm⟩).isLt
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceDIte]
      rw [HorizonPartition.globalIdx_zero_eq part hpart hk0 hm hR]
      exact (isSocInitialized_iff _ _ _).mp hx.socInitialized hR s
    · simp only [hk0, ↓reduceDIte]
      obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hk'M : k' + 1 < M := by have := k.isLt; omega
      have hk_eq : k = ⟨k' + 1, hk'M⟩ := Fin.ext hk'
      subst hk_eq
      let kPrev : Fin M := ⟨k', Nat.lt_of_succ_lt hk'M⟩
      have hlt : (part.blockEnd hpart kPrev).val + 1 < R := by
        rw [← HorizonPartition.globalIdx_succ_zero_val part hpart hk'M]
        exact (part.globalIdx hpart ⟨k' + 1, hk'M⟩ ⟨0, hm⟩).isLt
      have hstep := (isSocStepConsistent_iff _ _ _).mp hx.socStepConsistent
        (part.blockEnd hpart kPrev).val hlt s
      rw [HorizonPartition.globalIdx_succ_zero_eq part hpart hk'M hm hlt,
        show (⟨(part.blockEnd hpart kPrev).val, Nat.lt_of_succ_lt hlt⟩ : Fin R) =
          part.blockEnd hpart kPrev from Fin.ext rfl] at hstep
      exact hstep
  | succ m ih =>
    intro hm; have hm' : m < part.blockLen k := Nat.lt_of_succ_lt hm
    have hlt : (part.globalIdx hpart k ⟨m, hm'⟩).val + 1 < R := by
      rw [← HorizonPartition.globalIdx_succ_val part hpart k hm]
      exact (part.globalIdx hpart k ⟨m + 1, hm⟩).isLt
    have hstep := (isSocStepConsistent_iff _ _ _).mp hx.socStepConsistent
      (part.globalIdx hpart k ⟨m, hm'⟩).val hlt s
    rw [HorizonPartition.globalIdx_succ_eq part hpart k hm hlt,
      show (⟨(part.globalIdx hpart k ⟨m, hm'⟩).val, Nat.lt_of_succ_lt hlt⟩ : Fin R) =
        part.globalIdx hpart k ⟨m, hm'⟩ from Fin.ext rfl] at hstep
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [hstep, ih hm', add_assoc]

private lemma soc_telescope_blockEnd {VRE Therm Stor K : Type*} {R M : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [Field K] [PartialOrder K]
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (x : DispatchSchedule VRE Therm Stor R K) (hx : IsDispatchPrimalFeasible P H x)
    (k : Fin M) (s : Stor) (hW : (part.aggregateHorizon hpart H).weight k ≠ 0) :
    (part.aggregateSchedule hpart H x).soc k s =
      (if _hk : k.val = 0 then (P.storage s).socMin else
        x.soc (part.blockEnd hpart ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩)
          s) +
      (part.aggregateHorizon hpart H).weight k *
        ((P.storage s).effCharge * (part.aggregateSchedule hpart H x).charge k s -
          (part.aggregateSchedule hpart H x).discharge k s / (P.storage s).effDischarge) := by
  have hm := Nat.sub_lt (hpart.blockLen_pos k) Nat.zero_lt_one
  have htel := soc_telescope_within_block part hpart P H x hx k s (part.blockLen k - 1) hm
  let e : Fin ((part.blockLen k - 1) + 1) ≃ Fin (part.blockLen k) :=
    (Fin.castOrderIso (Nat.sub_add_cancel (hpart.blockLen_pos k))).toEquiv
  have hsum := Fintype.sum_equiv e
    (fun j : Fin ((part.blockLen k - 1) + 1) ↦
      H.weight (part.globalIdx hpart k ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) *
        ((P.storage s).effCharge *
          x.charge (part.globalIdx hpart k ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) s -
        x.discharge (part.globalIdx hpart k ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) s /
          (P.storage s).effDischarge))
    (fun j : Fin (part.blockLen k) ↦ H.weight (part.globalIdx hpart k j) *
      ((P.storage s).effCharge * x.charge (part.globalIdx hpart k j) s -
        x.discharge (part.globalIdx hpart k j) s / (P.storage s).effDischarge))
    (fun j ↦ by rw [show (⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ : Fin (part.blockLen k)) = e j
      from Fin.ext rfl])
  rw [HorizonPartition.blockEnd_eq_globalIdx] at htel
  change (part.aggregateSchedule hpart H x).soc k s = _ at htel
  rw [htel, hsum]; congr 1
  set W := (part.aggregateHorizon hpart H).weight k
  simp only [HorizonPartition.aggregateSchedule]
  calc ∑ j : Fin (part.blockLen k), H.weight (part.globalIdx hpart k j) *
        ((P.storage s).effCharge * x.charge (part.globalIdx hpart k j) s -
          x.discharge (part.globalIdx hpart k j) s / (P.storage s).effDischarge)
      = (P.storage s).effCharge * (∑ j, H.weight (part.globalIdx hpart k j) *
          x.charge (part.globalIdx hpart k j) s) -
        (∑ j, H.weight (part.globalIdx hpart k j) *
          x.discharge (part.globalIdx hpart k j) s) / (P.storage s).effDischarge := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
          refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
            (Finset.sum_congr rfl fun j _ ↦ by ring)
    _ = W * ((P.storage s).effCharge * ((∑ j, H.weight (part.globalIdx hpart k j) *
          x.charge (part.globalIdx hpart k j) s) / W) -
        ((∑ j, H.weight (part.globalIdx hpart k j) *
          x.discharge (part.globalIdx hpart k j) s) / W) / (P.storage s).effDischarge) := by
          rw [mul_sub, mul_left_comm W (P.storage s).effCharge, mul_div_cancel₀ _ hW,
            div_right_comm, mul_div_cancel₀ _ hW]

/-- Chronological block aggregation preserves primal feasibility unconditionally for any
well-posed horizon `H` and contiguous partition `part`. -/
theorem HorizonPartition.isDispatchPrimalFeasible_aggregateSchedule
    {VRE Therm Stor K : Type*} {R M : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (P : DispatchParameters VRE Therm Stor K) {H : DispatchHorizon VRE R K}
    (hH : H.IsWellPosed) {x : DispatchSchedule VRE Therm Stor R K}
    (hx : IsDispatchPrimalFeasible P H x) :
    IsDispatchPrimalFeasible P (part.aggregateHorizon hpart H)
      (part.aggregateSchedule hpart H x) := by
  have hW_pos := fun k ↦ part.aggregateHorizon_weight_pos hpart hH k
  rw [isDispatchPrimalFeasible_iff, isPowerBalanced_iff, isThermWithinBounds_iff,
    isVREWithinBounds_iff, isNspWithinBounds_iff, isSocInitialized_iff, isSocStepConsistent_iff,
    isSocTerminal_iff, isSocWithinBounds_iff, isChargeWithinBounds_iff,
    isDischargeWithinBounds_iff]
  refine ⟨?_,
    fun k t ↦ weightedAvg_box Finset.univ _ _ _ (fun _ _ ↦ (hH.weight_pos _).le)
      (fun _ _ ↦ (isThermWithinBounds_iff _ _).mp hx.thermWithinBounds _ t) (hW_pos k),
    fun k v ↦ ⟨weightedAvg_nonneg Finset.univ _ _ _ (fun _ _ ↦ (hH.weight_pos _).le)
      (fun _ _ ↦ ((isVREWithinBounds_iff _ _ _).mp hx.vreWithinBounds _ v).1) (hW_pos k).le,
      weightedAvg_mul_const_le Finset.univ _ _ _ _ _ (fun _ _ ↦ (hH.weight_pos _).le)
        (fun _ _ ↦ ((isVREWithinBounds_iff _ _ _).mp hx.vreWithinBounds _ v).2) (hW_pos k).le⟩,
    fun k ↦ ⟨weightedAvg_nonneg Finset.univ _ _ _ (fun _ _ ↦ (hH.weight_pos _).le)
      (fun _ _ ↦ ((isNspWithinBounds_iff _ _).mp hx.nspWithinBounds _).1) (hW_pos k).le,
      weightedAvg_le Finset.univ _ _ _ _ (fun _ _ ↦ (hH.weight_pos _).le)
        (fun _ _ ↦ ((isNspWithinBounds_iff _ _).mp hx.nspWithinBounds _).2) (hW_pos k).le⟩,
    ?_, ?_, ?_,
    fun k s ↦ (isSocWithinBounds_iff _ _).mp hx.socWithinBounds (part.blockEnd hpart k) s,
    fun k s ↦ weightedAvg_box Finset.univ _ _ _ (fun _ _ ↦ (hH.weight_pos _).le)
      (fun _ _ ↦ (isChargeWithinBounds_iff _ _).mp hx.chargeWithinBounds _ s) (hW_pos k),
    fun k s ↦ weightedAvg_box Finset.univ _ _ _ (fun _ _ ↦ (hH.weight_pos _).le)
      (fun _ _ ↦ (isDischargeWithinBounds_iff _ _).mp hx.dischargeWithinBounds _ s) (hW_pos k)⟩
  · intro k
    simp only [HorizonPartition.aggregateSchedule, HorizonPartition.aggregateHorizon]
    let W := ∑ j : Fin (part.blockLen k), H.weight (part.globalIdx hpart k j)
    change _ = _ / W
    rw [Finset.sum_sub_distrib,
      sum_weightedAvg Finset.univ (fun j ↦ H.weight (part.globalIdx hpart k j))
        (fun j v ↦ x.genVRE (part.globalIdx hpart k j) v) W,
      sum_weightedAvg Finset.univ (fun j ↦ H.weight (part.globalIdx hpart k j))
        (fun j t ↦ x.genTherm (part.globalIdx hpart k j) t) W,
      sum_weightedAvg Finset.univ (fun j ↦ H.weight (part.globalIdx hpart k j))
        (fun j s ↦ x.discharge (part.globalIdx hpart k j) s) W,
      sum_weightedAvg Finset.univ (fun j ↦ H.weight (part.globalIdx hpart k j))
        (fun j s ↦ x.charge (part.globalIdx hpart k j) s) W,
      ← sub_div, ← add_div, ← add_div, ← add_div,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine congrArg (· / W) (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hmul := congrArg (H.weight (part.globalIdx hpart k j) * ·)
      ((isPowerBalanced_iff _ _ _).mp hx.powerBalanced (part.globalIdx hpart k j))
    rw [← hmul]; simp only [mul_add, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  · intro hM s
    simpa using soc_telescope_blockEnd part hpart P H x hx ⟨0, hM⟩ s (hW_pos ⟨0, hM⟩).ne'
  · intro k hk s
    have htel := soc_telescope_blockEnd part hpart P H x hx ⟨k + 1, hk⟩ s
      (hW_pos ⟨k + 1, hk⟩).ne'
    have hne : (⟨k + 1, hk⟩ : Fin M).val ≠ 0 := by simp
    have hprev : (⟨(⟨k + 1, hk⟩ : Fin M).val - 1,
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk⟩ : Fin M) = ⟨k, Nat.lt_of_succ_lt hk⟩ :=
      Fin.ext (by simp)
    simp only [hne, ↓reduceDIte, hprev] at htel
    exact htel
  · intro hM s
    have hR : 0 < R := by
      have hsum := hpart.sum_blockLen; have hpos := hpart.blockLen_pos ⟨0, hM⟩
      have := Finset.single_le_sum (f := part.blockLen) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ ⟨0, hM⟩)
      omega
    change x.soc (part.blockEnd hpart ⟨M - 1, Nat.sub_lt hM Nat.zero_lt_one⟩) s =
      (P.storage s).socMin
    rw [HorizonPartition.blockEnd_last part hpart hM hR]
    exact (isSocTerminal_iff _ _).mp hx.socTerminal hR s

/-- **Unconditional chronological aggregation lower bound**: for any contiguous partition `part`,
the optimal objective value of the aggregated dispatch model is at most the optimal objective
value of the full-horizon dispatch model. -/
theorem HorizonPartition.aggregate_optObj_le
    {VRE Therm Stor K : Type*} {R M : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE R K}
    (hH : H.IsWellPosed) {x : DispatchSchedule VRE Therm Stor R K}
    (hx : IsDispatchPrimalOptimal P H x)
    {y : DispatchSchedule VRE Therm Stor M K}
    (hy : IsDispatchPrimalOptimal P (part.aggregateHorizon hpart H) y) :
    y.objective P (part.aggregateHorizon hpart H) ≤ x.objective P H :=
  (hy.objective_le (part.isDispatchPrimalFeasible_aggregateSchedule hpart P hH
    hx.isDispatchPrimalFeasible)).trans_eq (part.objective_aggregateSchedule hpart P hH x)

end ChronologicalAggregation

end PaperLib.Optimization
