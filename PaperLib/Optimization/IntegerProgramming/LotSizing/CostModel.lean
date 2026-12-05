module

public import PaperLib.Optimization.IntegerProgramming.LotSizing.DynamicProgram
public import PaperLib.Optimization.IntegerProgramming.LotSizing.Schedule
public import Mathlib.Algebra.Order.Ring.Defs

import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum

/-!
# Discrete-Time Lot-Sizing Cost Model with Quantity Discounts and Deterioration

Discrete-time finite-horizon lot-sizing cost model over `Fin N` with piecewise-constant all-units
quantity discounts (`unitDiscountPrice`), linear inventory holding, fixed setup costs, and linear
excess shelf-life deterioration penalties (`blockTotalCost`), together with composition-indexed
and run-schedule-indexed cost functionals, their equivalence, Bellman DP bridges, and structural
theorems. Concrete `ℚ` (`N = 3`) non-vacuity and sharpness witnesses are verified internally as
`private` declarations.

## Main definitions

- `unitDiscountPrice`: piecewise-constant all-units quantity-discount unit price.
- `blockDemand`, `blockHoldingTerm`, `blockAcqCost`, `blockDetTerm`, `blockTotalCost`:
  single-block demand, holding, discounted acquisition, deterioration, and total cost terms.
- `setupCostComp`, `holdingCostComp`, `acqCostComp`, `detCostComp`, `totalCostComp`:
  composition-indexed cost functionals.
- `setupCostRun`, `holdingCostRun`, `acqCostRun`, `detCostRun`, `totalCostRun`:
  run-schedule-indexed cost functionals.

## Main results

- **Quantity discounts**: `unitDiscountPrice_def`, `unitDiscountPrice_zero`,
  `unitDiscountPrice_one`, `unitDiscountPrice_eq_of_le_zero`, `unitDiscountPrice_eq_of_lt_le`,
  `unitDiscountPrice_eq_of_bracket`, `unitDiscountPrice_eq_last_of_lt`,
  `unitDiscountPrice_antitone`, `unitDiscountPrice_bounds`, `unitDiscountPrice_nonneg`,
  `unitDiscountPrice_map`.
- **Block terms & costs**: `blockFinset_succ_self`, `_def`, empty/singleton/nonnegativity lemmas,
  `blockDetTerm_eq_zero_of_le`, and `RingHom` `_map` lemmas.
- **Schedule costs & DP bridge**: `*_runScheduleOfComp`, `totalCostComp_eq_intervalCompCost`,
  `dpMinCost_le_totalCostComp`, `totalCostComp_dpOptComp`,
  `lt_totalCostComp_of_ne_of_hasUniqueDPChain`,
  `totalCostComp_eq_dpMinCost_iff_of_hasUniqueDPChain`, `totalCostComp_map`.
- **Structural theorems**: `setupCostComp_mono_length`, `setupCostComp_strictMono_length`,
  `holdingCostComp_ones`, `holdingCostComp_nonneg`, `holdingCostComp_eq_zero_iff`,
  `detCostComp_nonneg`, `detCostComp_eq_zero_of_forall_blocks_le`, `detCostComp_pos_iff`,
  `acqCostComp_nonneg`, `sum_blockDemand_comp`, `acqCostComp_bounds`, `acqCostComp_zero_tiers`,
  `totalCostComp_nonneg`.
- **Internal witnesses (`N = 3` on `ℚ`)**: tier separation, quantity-discount separation,
  deterioration sharpness, and end-to-end DP optimality with strict uniqueness are verified
  internally as `private` declarations.

## References

- Y. Pochet and L. A. Wolsey, *Production Planning by Mixed Integer Programming*, Springer, 2006,
  `doi:10.1007/0-387-33477-7`.
-/

public section

namespace PaperLib.Optimization.LotSizing

/-! ### Piecewise-constant all-units quantity discount price -/

section QuantityDiscount

variable {R : Type*} [LinearOrder R]

/-- Piecewise-constant all-units quantity discount unit price: given breakpoints `q : Fin K → R`
and tier prices `ca : Fin (K + 1) → R`, returns `ca k.castSucc` for the least `k : Fin K` with
`qty ≤ q k`, or `ca (Fin.last K)` if `q k < qty` for all `k`. -/
@[expose] def unitDiscountPrice {K : ℕ} (q : Fin K → R) (ca : Fin (K + 1) → R) (qty : R) : R :=
  let s := Finset.univ.filter fun k : Fin K ↦ qty ≤ q k
  if hs : s.Nonempty then ca (s.min' hs).castSucc else ca (Fin.last K)

theorem unitDiscountPrice_def {K : ℕ} (q : Fin K → R) (ca : Fin (K + 1) → R) (qty : R) :
    unitDiscountPrice q ca qty =
      let s := Finset.univ.filter fun k : Fin K ↦ qty ≤ q k
      if hs : s.Nonempty then ca (s.min' hs).castSucc else ca (Fin.last K) := rfl

@[simp, grind =] theorem unitDiscountPrice_zero (q : Fin 0 → R) (ca : Fin 1 → R) (qty : R) :
    unitDiscountPrice q ca qty = ca 0 := by
  rw [unitDiscountPrice_def]; dsimp only
  rw [dite_eq_right (fun h ↦ by rcases h with ⟨k, _⟩; exact k.elim0)]; rfl

@[simp, grind =] theorem unitDiscountPrice_one (q : Fin 1 → R) (ca : Fin 2 → R) (qty : R) :
    unitDiscountPrice q ca qty = if qty ≤ q 0 then ca 0 else ca 1 := by
  rw [unitDiscountPrice_def]; dsimp only
  by_cases h : qty ≤ q 0
  · have hne : (Finset.univ.filter fun k : Fin 1 ↦ qty ≤ q k).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h⟩⟩
    have hmin : (Finset.univ.filter fun k : Fin 1 ↦ qty ≤ q k).min' hne = 0 := Subsingleton.elim _ _
    rw [dite_eq_left hne, hmin, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]; rfl
  · have hnot : ¬ (Finset.univ.filter fun k : Fin 1 ↦ qty ≤ q k).Nonempty := by
      rintro ⟨k, hk⟩; rw [Subsingleton.elim k 0, Finset.mem_filter] at hk; exact h hk.2
    rw [dite_eq_right hnot, ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]; rfl

/-- When `0 < K` and `qty ≤ q ⟨0, hK⟩`, `unitDiscountPrice` selects the base tier price `ca 0`. -/
theorem unitDiscountPrice_eq_of_le_zero {K : ℕ} {q : Fin K → R} (ca : Fin (K + 1) → R)
    {qty : R} (hK : 0 < K) (hq : qty ≤ q ⟨0, hK⟩) : unitDiscountPrice q ca qty = ca 0 := by
  rw [unitDiscountPrice_def]; dsimp only
  have hmem : (⟨0, hK⟩ : Fin K) ∈ Finset.univ.filter fun k : Fin K ↦ qty ≤ q k :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
  have hne : (Finset.univ.filter fun k : Fin K ↦ qty ≤ q k).Nonempty := ⟨⟨0, hK⟩, hmem⟩
  have hmin : (Finset.univ.filter fun k : Fin K ↦ qty ≤ q k).min' hne = ⟨0, hK⟩ :=
    le_antisymm (Finset.min'_le _ _ hmem) (Fin.le_def.mpr (Nat.zero_le _))
  rw [dite_eq_left hne, hmin]; rfl

/-- If `qty` strictly exceeds all thresholds below `k` and satisfies `qty ≤ q k`, then
`unitDiscountPrice` selects `ca k.castSucc`. -/
theorem unitDiscountPrice_eq_of_lt_le {K : ℕ} {q : Fin K → R} (ca : Fin (K + 1) → R) {qty : R}
    (k : Fin K) (hlt : ∀ j : Fin K, j < k → q j < qty) (hle : qty ≤ q k) :
    unitDiscountPrice q ca qty = ca k.castSucc := by
  rw [unitDiscountPrice_def]; dsimp only
  have hmem : k ∈ Finset.univ.filter fun j : Fin K ↦ qty ≤ q j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, hle⟩
  have hne : (Finset.univ.filter fun j : Fin K ↦ qty ≤ q j).Nonempty := ⟨k, hmem⟩
  have hk_le : k ≤ (Finset.univ.filter fun j : Fin K ↦ qty ≤ q j).min' hne := by
    by_contra hlt_min
    have hm_mem := Finset.min'_mem (Finset.univ.filter fun j : Fin K ↦ qty ≤ q j) hne
    rw [Finset.mem_filter] at hm_mem; exact (not_le_of_gt (hlt _ (lt_of_not_ge hlt_min))) hm_mem.2
  rw [dite_eq_left hne, le_antisymm (Finset.min'_le _ k hmem) hk_le]

/-- Bracket characterization for monotone thresholds `q`: if `0 < k.1` and
`q ⟨k.1 - 1, _⟩ < qty ≤ q k`, then `unitDiscountPrice` selects `ca k.castSucc`. -/
theorem unitDiscountPrice_eq_of_bracket {K : ℕ} {q : Fin K → R} (hq : Monotone q)
    (ca : Fin (K + 1) → R) {qty : R} (k : Fin K) (hk0 : 0 < k.1)
    (hlt : q ⟨k.1 - 1, by omega⟩ < qty) (hle : qty ≤ q k) :
    unitDiscountPrice q ca qty = ca k.castSucc :=
  unitDiscountPrice_eq_of_lt_le ca k
    (fun _ hj ↦ lt_of_le_of_lt (hq (Fin.le_def.mpr (by dsimp; exact Nat.le_sub_one_of_lt hj))) hlt)
    hle

/-- If `qty` strictly exceeds every threshold `q k`, `unitDiscountPrice` returns `ca (Fin.last K)`.
-/
theorem unitDiscountPrice_eq_last_of_lt {K : ℕ} {q : Fin K → R} (ca : Fin (K + 1) → R) {qty : R}
    (hlt : ∀ k : Fin K, q k < qty) : unitDiscountPrice q ca qty = ca (Fin.last K) := by
  rw [unitDiscountPrice_def]; dsimp only
  refine dite_eq_right ?_
  rintro ⟨k, hk⟩; rw [Finset.mem_filter] at hk; exact absurd hk.2 (not_le_of_gt (hlt k))

/-- Whenever the tier prices `ca` are antitone, `unitDiscountPrice q ca` is antitone in quantity. -/
theorem unitDiscountPrice_antitone {K : ℕ} (q : Fin K → R) {ca : Fin (K + 1) → R}
    (hca : Antitone ca) : Antitone (unitDiscountPrice q ca) := by
  intro qty₁ qty₂ hqty; rw [unitDiscountPrice_def, unitDiscountPrice_def]; dsimp only
  have hsub : (Finset.univ.filter fun k : Fin K ↦ qty₂ ≤ q k) ⊆
      Finset.univ.filter fun k : Fin K ↦ qty₁ ≤ q k := fun k hk ↦ by
    rw [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hqty.trans hk.2⟩
  split_ifs with hs₂ hs₁ hs₁
  · exact hca (Fin.castSucc_le_castSucc_iff.mpr (Finset.min'_le _ _ (hsub (Finset.min'_mem _ hs₂))))
  · exact absurd (hs₂.mono hsub) hs₁
  · exact hca (Fin.le_last _)
  · exact le_rfl

/-- For antitone tier prices `ca`, `unitDiscountPrice q ca qty` lies in `[ca (Fin.last K), ca 0]`.
-/
theorem unitDiscountPrice_bounds {K : ℕ} (q : Fin K → R) {ca : Fin (K + 1) → R} (qty : R)
    (hca : Antitone ca) :
    ca (Fin.last K) ≤ unitDiscountPrice q ca qty ∧ unitDiscountPrice q ca qty ≤ ca 0 := by
  rw [unitDiscountPrice_def]; dsimp only; split_ifs
  · exact ⟨hca (Fin.le_last _), hca (Fin.le_def.mpr (Nat.zero_le _))⟩
  · exact ⟨le_rfl, hca (Fin.le_def.mpr (Nat.zero_le _))⟩

/-- If every tier price `ca k` is nonnegative, `unitDiscountPrice q ca qty` is nonnegative. -/
theorem unitDiscountPrice_nonneg [Zero R] {K : ℕ} (q : Fin K → R) {ca : Fin (K + 1) → R}
    (qty : R) (hca : ∀ k : Fin (K + 1), 0 ≤ ca k) : 0 ≤ unitDiscountPrice q ca qty := by
  rw [unitDiscountPrice_def]; dsimp only; split_ifs <;> exact hca _

/-- Any strictly monotone map commutes with `unitDiscountPrice`. -/
theorem unitDiscountPrice_map {S : Type*} [LinearOrder S] (φ : R → S) (hφ : StrictMono φ)
    {K : ℕ} (q : Fin K → R) (ca : Fin (K + 1) → R) (qty : R) :
    unitDiscountPrice (φ ∘ q) (φ ∘ ca) (φ qty) = φ (unitDiscountPrice q ca qty) := by
  rw [unitDiscountPrice_def, unitDiscountPrice_def]; dsimp only
  have hfilter : (Finset.univ.filter fun k : Fin K ↦ φ qty ≤ (φ ∘ q) k) =
      Finset.univ.filter fun k : Fin K ↦ qty ≤ q k := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      hφ.le_iff_le]
  simp_rw [hfilter]; split_ifs <;> rfl

end QuantityDiscount

/-! ### Interval block quantities and costs -/

section BlockCosts

/-- When `i < N`, the singleton half-open block `blockFinset N i (i + 1)` equals `{⟨i, hi⟩}`. -/
theorem blockFinset_succ_self {N i : ℕ} (hi : i < N) : blockFinset N i (i + 1) = {⟨i, hi⟩} := by
  ext l; rw [mem_blockFinset, Finset.mem_singleton, Fin.ext_iff]; dsimp; omega

section BlockDemand
variable {R : Type*} [AddCommMonoid R]
/-- Total demand covered by a replenishment block `[i, j)` within horizon `N`. -/
@[expose] def blockDemand {N : ℕ} (α : Fin N → R) (i j : ℕ) : R := ∑ l ∈ blockFinset N i j, α l

theorem blockDemand_def {N : ℕ} (α : Fin N → R) (i j : ℕ) :
    blockDemand α i j = ∑ l ∈ blockFinset N i j, α l := rfl

theorem blockDemand_empty_of_le {N : ℕ} (α : Fin N → R) {i j : ℕ} (hij : j ≤ i) :
    blockDemand α i j = 0 := by rw [blockDemand_def, blockFinset_empty_of_le hij, Finset.sum_empty]

@[simp, grind =] theorem blockDemand_self {N : ℕ} (α : Fin N → R) (i : ℕ) :
    blockDemand α i i = 0 := blockDemand_empty_of_le α le_rfl

@[simp, grind =] theorem blockDemand_zero (α : Fin 0 → R) (i j : ℕ) :
    blockDemand α i j = 0 := by rw [blockDemand_def, blockFinset_zero, Finset.sum_empty]

theorem blockDemand_singleton {N : ℕ} (α : Fin N → R) {i : ℕ} (hi : i < N) :
    blockDemand α i (i + 1) = α ⟨i, hi⟩ := by
  rw [blockDemand_def, blockFinset_succ_self hi, Finset.sum_singleton]

theorem blockDemand_nonneg [PartialOrder R] [IsOrderedAddMonoid R] {N : ℕ} {α : Fin N → R}
    {i j : ℕ} (hα : ∀ l ∈ blockFinset N i j, 0 ≤ α l) : 0 ≤ blockDemand α i j :=
  Finset.sum_nonneg hα

theorem blockDemand_map {S F : Type*} [AddCommMonoid S] [FunLike F R S] [AddMonoidHomClass F R S]
    (φ : F) {N : ℕ} (α : Fin N → R) (i j : ℕ) :
    blockDemand (φ ∘ α) i j = φ (blockDemand α i j) := by
  rw [blockDemand_def, blockDemand_def, map_sum]; rfl
end BlockDemand

section BlockHolding
variable {R : Type*} [CommSemiring R]
/-- Unscaled linear holding term `∑ l ∈ blockFinset N i j, α l * ((l.1 - i : ℕ) : R)`. -/
@[expose] def blockHoldingTerm {N : ℕ} (α : Fin N → R) (i j : ℕ) : R :=
  ∑ l ∈ blockFinset N i j, α l * ((l.1 - i : ℕ) : R)

theorem blockHoldingTerm_def {N : ℕ} (α : Fin N → R) (i j : ℕ) :
    blockHoldingTerm α i j = ∑ l ∈ blockFinset N i j, α l * ((l.1 - i : ℕ) : R) := rfl

theorem blockHoldingTerm_empty_of_le {N : ℕ} (α : Fin N → R) {i j : ℕ} (hij : j ≤ i) :
    blockHoldingTerm α i j = 0 := by
  rw [blockHoldingTerm_def, blockFinset_empty_of_le hij, Finset.sum_empty]

@[simp, grind =] theorem blockHoldingTerm_self {N : ℕ} (α : Fin N → R) (i : ℕ) :
    blockHoldingTerm α i i = 0 := blockHoldingTerm_empty_of_le α le_rfl

@[simp, grind =] theorem blockHoldingTerm_zero (α : Fin 0 → R) (i j : ℕ) :
    blockHoldingTerm α i j = 0 := by rw [blockHoldingTerm_def, blockFinset_zero, Finset.sum_empty]

theorem blockHoldingTerm_singleton {N : ℕ} (α : Fin N → R) {i : ℕ} (hi : i < N) :
    blockHoldingTerm α i (i + 1) = 0 := by
  rw [blockHoldingTerm_def, blockFinset_succ_self hi, Finset.sum_singleton]; simp

theorem blockHoldingTerm_nonneg [PartialOrder R] [IsOrderedRing R] {N : ℕ} {α : Fin N → R}
    {i j : ℕ} (hα : ∀ l ∈ blockFinset N i j, 0 ≤ α l) : 0 ≤ blockHoldingTerm α i j :=
  Finset.sum_nonneg fun l hl ↦ mul_nonneg (hα l hl) (Nat.cast_nonneg _)

theorem blockHoldingTerm_map {S : Type*} [CommSemiring S] (φ : R →+* S) {N : ℕ} (α : Fin N → R)
    (i j : ℕ) : blockHoldingTerm (φ ∘ α) i j = φ (blockHoldingTerm α i j) := by
  rw [blockHoldingTerm_def, blockHoldingTerm_def, map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by simp only [Function.comp_apply, map_mul, map_natCast]
end BlockHolding

section BlockAcq
variable {R : Type*} [CommSemiring R] [LinearOrder R]
/-- All-units discounted acquisition cost on block `[i, j)`. -/
@[expose] def blockAcqCost {N K : ℕ} (q : Fin K → R) (ca : Fin (K + 1) → R) (α : Fin N → R)
    (i j : ℕ) : R :=
  unitDiscountPrice q ca (blockDemand α i j) * blockDemand α i j

theorem blockAcqCost_def {N K : ℕ} (q : Fin K → R) (ca : Fin (K + 1) → R) (α : Fin N → R)
    (i j : ℕ) :
    blockAcqCost q ca α i j = unitDiscountPrice q ca (blockDemand α i j) * blockDemand α i j := rfl

theorem blockAcqCost_empty_of_le {N K : ℕ} (q : Fin K → R) (ca : Fin (K + 1) → R)
    (α : Fin N → R) {i j : ℕ} (hij : j ≤ i) : blockAcqCost q ca α i j = 0 := by
  rw [blockAcqCost_def, blockDemand_empty_of_le α hij, mul_zero]

@[simp, grind =] theorem blockAcqCost_self {N K : ℕ} (q : Fin K → R) (ca : Fin (K + 1) → R)
    (α : Fin N → R) (i : ℕ) : blockAcqCost q ca α i i = 0 := blockAcqCost_empty_of_le q ca α le_rfl

@[simp, grind =] theorem blockAcqCost_zero {K : ℕ} (q : Fin K → R) (ca : Fin (K + 1) → R)
    (α : Fin 0 → R) (i j : ℕ) : blockAcqCost q ca α i j = 0 := by
  rw [blockAcqCost_def, blockDemand_zero, mul_zero]

theorem blockAcqCost_singleton {N K : ℕ} (q : Fin K → R) (ca : Fin (K + 1) → R)
    (α : Fin N → R) {i : ℕ} (hi : i < N) :
    blockAcqCost q ca α i (i + 1) = unitDiscountPrice q ca (α ⟨i, hi⟩) * α ⟨i, hi⟩ := by
  rw [blockAcqCost_def, blockDemand_singleton α hi]

theorem blockAcqCost_nonneg [IsOrderedRing R] {N K : ℕ} (q : Fin K → R) {ca : Fin (K + 1) → R}
    (hca : ∀ k : Fin (K + 1), 0 ≤ ca k) {α : Fin N → R} {i j : ℕ}
    (hα : ∀ l ∈ blockFinset N i j, 0 ≤ α l) : 0 ≤ blockAcqCost q ca α i j :=
  mul_nonneg (unitDiscountPrice_nonneg q (blockDemand α i j) hca) (blockDemand_nonneg hα)

theorem blockAcqCost_map {S : Type*} [CommSemiring S] [LinearOrder S] (φ : R →+* S)
    (hφ : StrictMono φ) {N K : ℕ} (q : Fin K → R) (ca : Fin (K + 1) → R) (α : Fin N → R)
    (i j : ℕ) : blockAcqCost (φ ∘ q) (φ ∘ ca) (φ ∘ α) i j = φ (blockAcqCost q ca α i j) := by
  rw [blockAcqCost_def, blockAcqCost_def, blockDemand_map, unitDiscountPrice_map φ hφ, map_mul]
end BlockAcq

section BlockDetAndTotal
variable {R : Type*} [CommRing R] [LinearOrder R]

/-- Unscaled excess shelf-life deterioration term on block `[i, j)` with shelf life `μ`. -/
@[expose] def blockDetTerm {N : ℕ} (α : Fin N → R) (μ : R) (i j : ℕ) : R :=
  ∑ l ∈ blockFinset N i j, α l * max (((l.1 - i : ℕ) : R) - μ) 0

theorem blockDetTerm_def {N : ℕ} (α : Fin N → R) (μ : R) (i j : ℕ) :
    blockDetTerm α μ i j = ∑ l ∈ blockFinset N i j, α l * max (((l.1 - i : ℕ) : R) - μ) 0 := rfl

theorem blockDetTerm_empty_of_le {N : ℕ} (α : Fin N → R) (μ : R) {i j : ℕ} (hij : j ≤ i) :
    blockDetTerm α μ i j = 0 := by
  rw [blockDetTerm_def, blockFinset_empty_of_le hij, Finset.sum_empty]

@[simp, grind =] theorem blockDetTerm_self {N : ℕ} (α : Fin N → R) (μ : R) (i : ℕ) :
    blockDetTerm α μ i i = 0 := blockDetTerm_empty_of_le α μ le_rfl

@[simp, grind =] theorem blockDetTerm_zero (α : Fin 0 → R) (μ : R) (i j : ℕ) :
    blockDetTerm α μ i j = 0 := by rw [blockDetTerm_def, blockFinset_zero, Finset.sum_empty]

theorem blockDetTerm_singleton {N : ℕ} (α : Fin N → R) (μ : R) {i : ℕ} (hi : i < N) :
    blockDetTerm α μ i (i + 1) = α ⟨i, hi⟩ * max (-μ) 0 := by
  rw [blockDetTerm_def, blockFinset_succ_self hi, Finset.sum_singleton]; simp

theorem blockDetTerm_singleton_of_nonneg [IsOrderedAddMonoid R] {N : ℕ} (α : Fin N → R) {μ : R}
    (hμ : 0 ≤ μ) {i : ℕ} (hi : i < N) : blockDetTerm α μ i (i + 1) = 0 := by
  rw [blockDetTerm_singleton α μ hi, max_eq_right (neg_nonpos.mpr hμ), mul_zero]

theorem blockDetTerm_nonneg [IsOrderedRing R] {N : ℕ} {α : Fin N → R} (μ : R) {i j : ℕ}
    (hα : ∀ l ∈ blockFinset N i j, 0 ≤ α l) : 0 ≤ blockDetTerm α μ i j :=
  Finset.sum_nonneg fun l hl ↦ mul_nonneg (hα l hl) (le_max_right _ _)

/-- If the longest holding duration `j - i - 1` in block `[i, j)` does not exceed the shelf life
`μ`, then `blockDetTerm α μ i j = 0`. -/
theorem blockDetTerm_eq_zero_of_le [IsOrderedRing R] {N : ℕ} (α : Fin N → R) {μ : R} {i j : ℕ}
    (hμ : ((j - i - 1 : ℕ) : R) ≤ μ) : blockDetTerm α μ i j = 0 := by
  rw [blockDetTerm_def]; refine Finset.sum_eq_zero fun l hl ↦ ?_; rw [mem_blockFinset] at hl
  rw [max_eq_right (sub_nonpos.mpr ((Nat.mono_cast (by omega : l.1 - i ≤ j - i - 1)).trans hμ)),
    mul_zero]

theorem blockDetTerm_map_of_monotone {S : Type*} [CommRing S] [LinearOrder S] (φ : R →+* S)
    (hφ : Monotone φ) {N : ℕ} (α : Fin N → R) (μ : R) (i j : ℕ) :
    blockDetTerm (φ ∘ α) (φ μ) i j = φ (blockDetTerm α μ i j) := by
  rw [blockDetTerm_def, blockDetTerm_def, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; simp only [Function.comp_apply, map_mul]
  congr 1; rw [← map_natCast φ (l.1 - i), ← map_sub φ, ← map_zero φ, hφ.map_max]

theorem blockDetTerm_map {S : Type*} [CommRing S] [LinearOrder S] (φ : R →+* S)
    (hφ : StrictMono φ) {N : ℕ} (α : Fin N → R) (μ : R) (i j : ℕ) :
    blockDetTerm (φ ∘ α) (φ μ) i j = φ (blockDetTerm α μ i j) :=
  blockDetTerm_map_of_monotone φ hφ.monotone α μ i j

/-- Total cost of a single replenishment block `[i, j)` covering demands `{l | i ≤ l < j}`: setup
`cp`, holding `cm * blockHoldingTerm`, discounted acquisition `blockAcqCost`, and deterioration
`cd * blockDetTerm`. -/
@[expose] def blockTotalCost {N K : ℕ} (α : Fin N → R) (cp cm : R) (q : Fin K → R)
    (ca : Fin (K + 1) → R) (cd μ : R) (i j : ℕ) : R :=
  cp + cm * blockHoldingTerm α i j + blockAcqCost q ca α i j + cd * blockDetTerm α μ i j

theorem blockTotalCost_def {N K : ℕ} (α : Fin N → R) (cp cm : R) (q : Fin K → R)
    (ca : Fin (K + 1) → R) (cd μ : R) (i j : ℕ) :
    blockTotalCost α cp cm q ca cd μ i j =
      cp + cm * blockHoldingTerm α i j + blockAcqCost q ca α i j + cd * blockDetTerm α μ i j := rfl

theorem blockTotalCost_empty_of_le {N K : ℕ} (α : Fin N → R) (cp cm : R) (q : Fin K → R)
    (ca : Fin (K + 1) → R) (cd μ : R) {i j : ℕ} (hij : j ≤ i) :
    blockTotalCost α cp cm q ca cd μ i j = cp := by
  rw [blockTotalCost_def, blockHoldingTerm_empty_of_le α hij, blockAcqCost_empty_of_le q ca α hij,
    blockDetTerm_empty_of_le α μ hij, mul_zero, mul_zero, add_zero, add_zero, add_zero]

@[simp, grind =] theorem blockTotalCost_self {N K : ℕ} (α : Fin N → R) (cp cm : R) (q : Fin K → R)
    (ca : Fin (K + 1) → R) (cd μ : R) (i : ℕ) : blockTotalCost α cp cm q ca cd μ i i = cp :=
  blockTotalCost_empty_of_le α cp cm q ca cd μ le_rfl

@[simp, grind =] theorem blockTotalCost_zero {K : ℕ} (α : Fin 0 → R) (cp cm : R) (q : Fin K → R)
    (ca : Fin (K + 1) → R) (cd μ : R) (i j : ℕ) : blockTotalCost α cp cm q ca cd μ i j = cp := by
  rw [blockTotalCost_def, blockHoldingTerm_zero, blockAcqCost_zero, blockDetTerm_zero,
    mul_zero, mul_zero, add_zero, add_zero, add_zero]

theorem blockTotalCost_singleton {N K : ℕ} (α : Fin N → R) (cp cm : R) (q : Fin K → R)
    (ca : Fin (K + 1) → R) (cd μ : R) {i : ℕ} (hi : i < N) :
    blockTotalCost α cp cm q ca cd μ i (i + 1) =
      cp + unitDiscountPrice q ca (α ⟨i, hi⟩) * α ⟨i, hi⟩ + cd * (α ⟨i, hi⟩ * max (-μ) 0) := by
  rw [blockTotalCost_def, blockHoldingTerm_singleton α hi, blockAcqCost_singleton q ca α hi,
    blockDetTerm_singleton α μ hi, mul_zero, add_zero]

theorem blockTotalCost_singleton_of_nonneg [IsOrderedAddMonoid R] {N K : ℕ} (α : Fin N → R)
    (cp cm : R) (q : Fin K → R) (ca : Fin (K + 1) → R) (cd : R) {μ : R} (hμ : 0 ≤ μ)
    {i : ℕ} (hi : i < N) :
    blockTotalCost α cp cm q ca cd μ i (i + 1) =
      cp + unitDiscountPrice q ca (α ⟨i, hi⟩) * α ⟨i, hi⟩ := by
  rw [blockTotalCost_def, blockHoldingTerm_singleton α hi, blockAcqCost_singleton q ca α hi,
    blockDetTerm_singleton_of_nonneg α hμ hi, mul_zero, mul_zero, add_zero, add_zero]

theorem blockTotalCost_nonneg [IsOrderedRing R] {N K : ℕ} {α : Fin N → R} {cp cm : R}
    (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) (q : Fin K → R) {ca : Fin (K + 1) → R}
    (hca : ∀ k : Fin (K + 1), 0 ≤ ca k) {cd : R} (hcd : 0 ≤ cd) (μ : R) {i j : ℕ}
    (hα : ∀ l ∈ blockFinset N i j, 0 ≤ α l) : 0 ≤ blockTotalCost α cp cm q ca cd μ i j := by
  rw [blockTotalCost_def]
  exact add_nonneg (add_nonneg (add_nonneg hcp (mul_nonneg hcm (blockHoldingTerm_nonneg hα)))
    (blockAcqCost_nonneg q hca hα)) (mul_nonneg hcd (blockDetTerm_nonneg μ hα))

theorem blockTotalCost_map {S : Type*} [CommRing S] [LinearOrder S] (φ : R →+* S)
    (hφ : StrictMono φ) {N K : ℕ} (α : Fin N → R) (cp cm : R) (q : Fin K → R)
    (ca : Fin (K + 1) → R) (cd μ : R) (i j : ℕ) :
    blockTotalCost (φ ∘ α) (φ cp) (φ cm) (φ ∘ q) (φ ∘ ca) (φ cd) (φ μ) i j =
      φ (blockTotalCost α cp cm q ca cd μ i j) := by
  rw [blockTotalCost_def, blockTotalCost_def, blockHoldingTerm_map, blockAcqCost_map φ hφ,
    blockDetTerm_map φ hφ]; simp only [map_add, map_mul]
end BlockDetAndTotal

end BlockCosts

/-! ### Composition-indexed and run-schedule-indexed cost functionals -/

section CompAndRunCosts

section Setup
variable {R : Type*} [Semiring R]

/-- Setup cost of a composition `c : Composition N`, charging `cp` per replenishment block. -/
@[expose] def setupCostComp {N : ℕ} (cp : R) (c : Composition N) : R := (c.length : R) * cp

theorem setupCostComp_def {N : ℕ} (cp : R) (c : Composition N) :
    setupCostComp cp c = (c.length : R) * cp := rfl

@[simp, grind =] theorem setupCostComp_zero (cp : R) (c : Composition 0) :
    setupCostComp cp c = 0 := by
  have hlen : c.length = 0 := c.length_eq_zero.mpr rfl; simp [setupCostComp_def, hlen]

@[simp, grind =] theorem setupCostComp_single {N : ℕ} (cp : R) (hN : 0 < N) :
    setupCostComp cp (Composition.single N hN) = cp := by
  simp [setupCostComp_def, Composition.single_length hN]

@[simp, grind =] theorem setupCostComp_ones (cp : R) (N : ℕ) :
    setupCostComp cp (Composition.ones N) = (N : R) * cp := by simp [setupCostComp_def]

theorem setupCostComp_map {S : Type*} [Semiring S] (φ : R →+* S) {N : ℕ} (cp : R)
    (c : Composition N) : setupCostComp (φ cp) c = φ (setupCostComp cp c) := by
  rw [setupCostComp_def, setupCostComp_def, map_mul, map_natCast]

/-- Setup cost of a run-length schedule `f : Fin N → ℕ`, counting active order periods via
`orderPeriodFinset f`. -/
@[expose] def setupCostRun {N : ℕ} (cp : R) (f : Fin N → ℕ) : R :=
  ((orderPeriodFinset f).card : R) * cp

theorem setupCostRun_def {N : ℕ} (cp : R) (f : Fin N → ℕ) :
    setupCostRun cp f = ((orderPeriodFinset f).card : R) * cp := rfl

@[simp, grind =] theorem setupCostRun_zero (cp : R) (f : Fin 0 → ℕ) : setupCostRun cp f = 0 := by
  simp [setupCostRun_def]

@[simp, grind =] theorem setupCostRun_runScheduleOfComp {N : ℕ} (cp : R) (c : Composition N) :
    setupCostRun cp (runScheduleOfComp c) = setupCostComp cp c := by
  rw [setupCostRun_def, setupCostComp_def, card_orderPeriodFinset_runScheduleOfComp]
end Setup

section Holding
variable {R : Type*} [CommSemiring R]

/-- Total holding cost of a composition `c : Composition N`. -/
@[expose] def holdingCostComp {N : ℕ} (cm : R) (α : Fin N → R) (c : Composition N) : R :=
  cm * ∑ r : Fin c.length, blockHoldingTerm α (c.sizeUpTo r) (c.sizeUpTo ((r : ℕ) + 1))

theorem holdingCostComp_def {N : ℕ} (cm : R) (α : Fin N → R) (c : Composition N) :
    holdingCostComp cm α c =
      cm * ∑ r : Fin c.length, blockHoldingTerm α (c.sizeUpTo r) (c.sizeUpTo ((r : ℕ) + 1)) := rfl

@[simp, grind =] theorem holdingCostComp_zero (cm : R) (α : Fin 0 → R) (c : Composition 0) :
    holdingCostComp cm α c = 0 := by
  have hlen : c.length = 0 := c.length_eq_zero.mpr rfl; simp [holdingCostComp_def, hlen]

@[simp, grind =] theorem holdingCostComp_single {N : ℕ} (cm : R) (α : Fin N → R) (hN : 0 < N) :
    holdingCostComp cm α (Composition.single N hN) = cm * blockHoldingTerm α 0 N := by
  rw [holdingCostComp_def, ← intervalCompCost_def, intervalCompCost_single]

theorem holdingCostComp_map {S : Type*} [CommSemiring S] (φ : R →+* S) {N : ℕ} (cm : R)
    (α : Fin N → R) (c : Composition N) :
    holdingCostComp (φ cm) (φ ∘ α) c = φ (holdingCostComp cm α c) := by
  rw [holdingCostComp_def, holdingCostComp_def, map_mul, map_sum]
  exact congrArg (φ cm * ·) (Finset.sum_congr rfl fun r _ ↦ blockHoldingTerm_map φ α _ _)

/-- Holding cost of a run-length schedule `f : Fin N → ℕ`. -/
@[expose] def holdingCostRun {N : ℕ} (cm : R) (α : Fin N → R) (f : Fin N → ℕ) : R :=
  cm * ∑ i : Fin N, ∑ l ∈ blockFinset N i.1 (i.1 + f i), α l * ((l.1 - i.1 : ℕ) : R)

theorem holdingCostRun_def {N : ℕ} (cm : R) (α : Fin N → R) (f : Fin N → ℕ) :
    holdingCostRun cm α f =
      cm * ∑ i : Fin N, ∑ l ∈ blockFinset N i.1 (i.1 + f i), α l * ((l.1 - i.1 : ℕ) : R) := rfl

@[simp, grind =] theorem holdingCostRun_zero (cm : R) (α : Fin 0 → R) (f : Fin 0 → ℕ) :
    holdingCostRun cm α f = 0 := by simp [holdingCostRun_def]

@[simp, grind =] theorem holdingCostRun_runScheduleOfComp {N : ℕ} (cm : R) (α : Fin N → R)
    (c : Composition N) : holdingCostRun cm α (runScheduleOfComp c) = holdingCostComp cm α c := by
  rw [holdingCostRun_def, holdingCostComp_def]; exact congrArg (cm * ·)
    (sum_double_blockFinset_runScheduleOfComp c (fun a l ↦ α l * ((l.1 - a : ℕ) : R)))
end Holding

section Acq
variable {R : Type*} [CommSemiring R] [LinearOrder R]

/-- Total all-units discounted acquisition cost of a composition `c : Composition N`. -/
@[expose] def acqCostComp {N K : ℕ} (q : Fin K → R) (ca : Fin (K + 1) → R) (α : Fin N → R)
    (c : Composition N) : R :=
  ∑ r : Fin c.length, blockAcqCost q ca α (c.sizeUpTo r) (c.sizeUpTo ((r : ℕ) + 1))

theorem acqCostComp_def {N K : ℕ} (q : Fin K → R) (ca : Fin (K + 1) → R) (α : Fin N → R)
    (c : Composition N) :
    acqCostComp q ca α c =
      ∑ r : Fin c.length, blockAcqCost q ca α (c.sizeUpTo r) (c.sizeUpTo ((r : ℕ) + 1)) := rfl

@[simp, grind =] theorem acqCostComp_zero {K : ℕ} (q : Fin K → R) (ca : Fin (K + 1) → R)
    (α : Fin 0 → R) (c : Composition 0) : acqCostComp q ca α c = 0 := by
  have hlen : c.length = 0 := c.length_eq_zero.mpr rfl; simp [acqCostComp_def, hlen]

@[simp, grind =] theorem acqCostComp_single {N K : ℕ} (q : Fin K → R) (ca : Fin (K + 1) → R)
    (α : Fin N → R) (hN : 0 < N) :
    acqCostComp q ca α (Composition.single N hN) = blockAcqCost q ca α 0 N := by
  rw [acqCostComp_def, ← intervalCompCost_def, intervalCompCost_single]

theorem acqCostComp_map {S : Type*} [CommSemiring S] [LinearOrder S] (φ : R →+* S)
    (hφ : StrictMono φ) {N K : ℕ} (q : Fin K → R) (ca : Fin (K + 1) → R) (α : Fin N → R)
    (c : Composition N) : acqCostComp (φ ∘ q) (φ ∘ ca) (φ ∘ α) c = φ (acqCostComp q ca α c) := by
  rw [acqCostComp_def, acqCostComp_def, map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ blockAcqCost_map φ hφ q ca α _ _

/-- All-units discounted acquisition cost of a run-length schedule `f : Fin N → ℕ`. -/
@[expose] def acqCostRun {N K : ℕ} (q : Fin K → R) (ca : Fin (K + 1) → R) (α : Fin N → R)
    (f : Fin N → ℕ) : R := ∑ i ∈ orderPeriodFinset f, blockAcqCost q ca α i.1 (i.1 + f i)

theorem acqCostRun_def {N K : ℕ} (q : Fin K → R) (ca : Fin (K + 1) → R) (α : Fin N → R)
    (f : Fin N → ℕ) :
    acqCostRun q ca α f = ∑ i ∈ orderPeriodFinset f, blockAcqCost q ca α i.1 (i.1 + f i) := rfl

@[simp, grind =] theorem acqCostRun_zero {K : ℕ} (q : Fin K → R) (ca : Fin (K + 1) → R)
    (α : Fin 0 → R) (f : Fin 0 → ℕ) : acqCostRun q ca α f = 0 := by simp [acqCostRun_def]

@[simp, grind =] theorem acqCostRun_runScheduleOfComp {N K : ℕ} (q : Fin K → R)
    (ca : Fin (K + 1) → R) (α : Fin N → R) (c : Composition N) :
    acqCostRun q ca α (runScheduleOfComp c) = acqCostComp q ca α c := by
  rw [acqCostRun_def, acqCostComp_def]
  exact sum_orderPeriod_runScheduleOfComp c (blockAcqCost q ca α)
end Acq

section DetAndTotal
variable {R : Type*} [CommRing R] [LinearOrder R]

/-- Total excess shelf-life deterioration cost of a composition `c : Composition N`. -/
@[expose] def detCostComp {N : ℕ} (cd μ : R) (α : Fin N → R) (c : Composition N) : R :=
  cd * ∑ r : Fin c.length, blockDetTerm α μ (c.sizeUpTo r) (c.sizeUpTo ((r : ℕ) + 1))

theorem detCostComp_def {N : ℕ} (cd μ : R) (α : Fin N → R) (c : Composition N) :
    detCostComp cd μ α c =
      cd * ∑ r : Fin c.length, blockDetTerm α μ (c.sizeUpTo r) (c.sizeUpTo ((r : ℕ) + 1)) := rfl

@[simp, grind =] theorem detCostComp_zero (cd μ : R) (α : Fin 0 → R) (c : Composition 0) :
    detCostComp cd μ α c = 0 := by
  have hlen : c.length = 0 := c.length_eq_zero.mpr rfl; simp [detCostComp_def, hlen]

@[simp, grind =] theorem detCostComp_single {N : ℕ} (cd μ : R) (α : Fin N → R) (hN : 0 < N) :
    detCostComp cd μ α (Composition.single N hN) = cd * blockDetTerm α μ 0 N := by
  rw [detCostComp_def, ← intervalCompCost_def, intervalCompCost_single]

theorem detCostComp_map_of_monotone {S : Type*} [CommRing S] [LinearOrder S] (φ : R →+* S)
    (hφ : Monotone φ) {N : ℕ} (cd μ : R) (α : Fin N → R) (c : Composition N) :
    detCostComp (φ cd) (φ μ) (φ ∘ α) c = φ (detCostComp cd μ α c) := by
  rw [detCostComp_def, detCostComp_def, map_mul, map_sum]
  exact congrArg (φ cd * ·) (Finset.sum_congr rfl fun r _ ↦
    blockDetTerm_map_of_monotone φ hφ α μ _ _)

theorem detCostComp_map {S : Type*} [CommRing S] [LinearOrder S] (φ : R →+* S)
    (hφ : StrictMono φ) {N : ℕ} (cd μ : R) (α : Fin N → R) (c : Composition N) :
    detCostComp (φ cd) (φ μ) (φ ∘ α) c = φ (detCostComp cd μ α c) :=
  detCostComp_map_of_monotone φ hφ.monotone cd μ α c

/-- Excess shelf-life deterioration cost of a run-length schedule `f : Fin N → ℕ`. -/
@[expose] def detCostRun {N : ℕ} (cd μ : R) (α : Fin N → R) (f : Fin N → ℕ) : R :=
  cd * ∑ i : Fin N, ∑ l ∈ blockFinset N i.1 (i.1 + f i), α l * max (((l.1 - i.1 : ℕ) : R) - μ) 0

theorem detCostRun_def {N : ℕ} (cd μ : R) (α : Fin N → R) (f : Fin N → ℕ) :
    detCostRun cd μ α f = cd * ∑ i : Fin N,
      ∑ l ∈ blockFinset N i.1 (i.1 + f i), α l * max (((l.1 - i.1 : ℕ) : R) - μ) 0 := rfl

@[simp, grind =] theorem detCostRun_zero (cd μ : R) (α : Fin 0 → R) (f : Fin 0 → ℕ) :
    detCostRun cd μ α f = 0 := by simp [detCostRun_def]

@[simp, grind =] theorem detCostRun_runScheduleOfComp {N : ℕ} (cd μ : R) (α : Fin N → R)
    (c : Composition N) : detCostRun cd μ α (runScheduleOfComp c) = detCostComp cd μ α c := by
  rw [detCostRun_def, detCostComp_def]; exact congrArg (cd * ·)
    (sum_double_blockFinset_runScheduleOfComp c (fun a l ↦ α l * max (((l.1 - a : ℕ) : R) - μ) 0))

/-- Total lot-sizing cost of a composition `c : Composition N`, summing setup, holding,
discounted acquisition, and deterioration components. -/
@[expose] def totalCostComp {N K : ℕ} (α : Fin N → R) (cp cm : R) (q : Fin K → R)
    (ca : Fin (K + 1) → R) (cd μ : R) (c : Composition N) : R :=
  setupCostComp cp c + holdingCostComp cm α c + acqCostComp q ca α c + detCostComp cd μ α c

theorem totalCostComp_def {N K : ℕ} (α : Fin N → R) (cp cm : R) (q : Fin K → R)
    (ca : Fin (K + 1) → R) (cd μ : R) (c : Composition N) :
    totalCostComp α cp cm q ca cd μ c = setupCostComp cp c + holdingCostComp cm α c +
      acqCostComp q ca α c + detCostComp cd μ α c := rfl

@[simp, grind =] theorem totalCostComp_zero {K : ℕ} (α : Fin 0 → R) (cp cm : R) (q : Fin K → R)
    (ca : Fin (K + 1) → R) (cd μ : R) (c : Composition 0) :
    totalCostComp α cp cm q ca cd μ c = 0 := by simp [totalCostComp_def]

@[simp, grind =] theorem totalCostComp_single {N K : ℕ} (α : Fin N → R) (cp cm : R) (q : Fin K → R)
    (ca : Fin (K + 1) → R) (cd μ : R) (hN : 0 < N) :
    totalCostComp α cp cm q ca cd μ (Composition.single N hN) =
      blockTotalCost α cp cm q ca cd μ 0 N := by simp [totalCostComp_def, blockTotalCost_def]

/-- Total cost on a composition equals `intervalCompCost` of `blockTotalCost`. -/
theorem totalCostComp_eq_intervalCompCost {N K : ℕ} (α : Fin N → R) (cp cm : R) (q : Fin K → R)
    (ca : Fin (K + 1) → R) (cd μ : R) (c : Composition N) :
    totalCostComp α cp cm q ca cd μ c = intervalCompCost (blockTotalCost α cp cm q ca cd μ) c := by
  rw [totalCostComp_def, setupCostComp_def, holdingCostComp_def, acqCostComp_def, detCostComp_def,
    intervalCompCost_def]
  simp only [blockTotalCost_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]

/-- Any strictly monotone `RingHom` commutes with `totalCostComp`. -/
theorem totalCostComp_map {S : Type*} [CommRing S] [LinearOrder S] (φ : R →+* S)
    (hφ : StrictMono φ) {N K : ℕ} (α : Fin N → R) (cp cm : R) (q : Fin K → R)
    (ca : Fin (K + 1) → R) (cd μ : R) (c : Composition N) :
    totalCostComp (φ ∘ α) (φ cp) (φ cm) (φ ∘ q) (φ ∘ ca) (φ cd) (φ μ) c =
      φ (totalCostComp α cp cm q ca cd μ c) := by
  rw [totalCostComp_eq_intervalCompCost, totalCostComp_eq_intervalCompCost]
  have hfn : blockTotalCost (φ ∘ α) (φ cp) (φ cm) (φ ∘ q) (φ ∘ ca) (φ cd) (φ μ) =
      fun i j ↦ φ (blockTotalCost α cp cm q ca cd μ i j) := by
    funext i j; exact blockTotalCost_map φ hφ α cp cm q ca cd μ i j
  rw [hfn]; exact intervalCompCost_map φ.toAddMonoidHom (blockTotalCost α cp cm q ca cd μ) c

/-- Total lot-sizing cost of a run-length schedule `f : Fin N → ℕ`. -/
@[expose] def totalCostRun {N K : ℕ} (α : Fin N → R) (cp cm : R) (q : Fin K → R)
    (ca : Fin (K + 1) → R) (cd μ : R) (f : Fin N → ℕ) : R :=
  setupCostRun cp f + holdingCostRun cm α f + acqCostRun q ca α f + detCostRun cd μ α f

theorem totalCostRun_def {N K : ℕ} (α : Fin N → R) (cp cm : R) (q : Fin K → R)
    (ca : Fin (K + 1) → R) (cd μ : R) (f : Fin N → ℕ) :
    totalCostRun α cp cm q ca cd μ f =
      setupCostRun cp f + holdingCostRun cm α f + acqCostRun q ca α f + detCostRun cd μ α f := rfl

@[simp, grind =] theorem totalCostRun_zero {K : ℕ} (α : Fin 0 → R) (cp cm : R) (q : Fin K → R)
    (ca : Fin (K + 1) → R) (cd μ : R) (f : Fin 0 → ℕ) :
    totalCostRun α cp cm q ca cd μ f = 0 := by simp [totalCostRun_def]

@[simp, grind =] theorem totalCostRun_runScheduleOfComp {N K : ℕ} (α : Fin N → R) (cp cm : R)
    (q : Fin K → R) (ca : Fin (K + 1) → R) (cd μ : R) (c : Composition N) :
    totalCostRun α cp cm q ca cd μ (runScheduleOfComp c) = totalCostComp α cp cm q ca cd μ c := by
  rw [totalCostRun_def, totalCostComp_def, setupCostRun_runScheduleOfComp,
    holdingCostRun_runScheduleOfComp, acqCostRun_runScheduleOfComp, detCostRun_runScheduleOfComp]

/-- DP optimality lower bound: every composition `c` has total lot-sizing cost at least
`dpMinCost (blockTotalCost α cp cm q ca cd μ) N`. -/
theorem dpMinCost_le_totalCostComp [IsOrderedRing R] {N K : ℕ} (α : Fin N → R) (cp cm : R)
    (q : Fin K → R) (ca : Fin (K + 1) → R) (cd μ : R) (c : Composition N) :
    dpMinCost (blockTotalCost α cp cm q ca cd μ) N ≤ totalCostComp α cp cm q ca cd μ c := by
  rw [totalCostComp_eq_intervalCompCost]
  exact dpMinCost_le_intervalCompCost (blockTotalCost α cp cm q ca cd μ) c

@[simp, grind =] theorem totalCostComp_dpOptComp {N K : ℕ} (α : Fin N → R) (cp cm : R)
    (q : Fin K → R) (ca : Fin (K + 1) → R) (cd μ : R) :
    totalCostComp α cp cm q ca cd μ (dpOptComp (blockTotalCost α cp cm q ca cd μ) N) =
      dpMinCost (blockTotalCost α cp cm q ca cd μ) N := by
  rw [totalCostComp_eq_intervalCompCost, intervalCompCost_dpOptComp]

/-- Under `HasUniqueDPChain (blockTotalCost α cp cm q ca cd μ) N`, every composition distinct
from `dpOptComp` incurs strictly greater total lot-sizing cost than `dpMinCost`. -/
theorem lt_totalCostComp_of_ne_of_hasUniqueDPChain [IsOrderedRing R] {N K : ℕ} (α : Fin N → R)
    (cp cm : R) (q : Fin K → R) (ca : Fin (K + 1) → R) (cd μ : R)
    (huniq : HasUniqueDPChain (blockTotalCost α cp cm q ca cd μ) N)
    {c : Composition N} (hc : c ≠ dpOptComp (blockTotalCost α cp cm q ca cd μ) N) :
    dpMinCost (blockTotalCost α cp cm q ca cd μ) N < totalCostComp α cp cm q ca cd μ c := by
  rw [totalCostComp_eq_intervalCompCost]
  exact lt_intervalCompCost_of_ne_of_hasUniqueDPChain (blockTotalCost α cp cm q ca cd μ) huniq hc

/-- Under `HasUniqueDPChain (blockTotalCost α cp cm q ca cd μ) N`, a composition attains
`dpMinCost` if and only if it equals `dpOptComp`. -/
theorem totalCostComp_eq_dpMinCost_iff_of_hasUniqueDPChain [IsOrderedRing R] {N K : ℕ}
    (α : Fin N → R) (cp cm : R) (q : Fin K → R) (ca : Fin (K + 1) → R) (cd μ : R)
    (huniq : HasUniqueDPChain (blockTotalCost α cp cm q ca cd μ) N) (c : Composition N) :
    totalCostComp α cp cm q ca cd μ c = dpMinCost (blockTotalCost α cp cm q ca cd μ) N ↔
      c = dpOptComp (blockTotalCost α cp cm q ca cd μ) N := by
  rw [totalCostComp_eq_intervalCompCost]
  exact intervalCompCost_eq_dpMinCost_iff_of_hasUniqueDPChain _ huniq c

end DetAndTotal

end CompAndRunCosts

/-! ### General structural theorems -/

section StructuralProperties

theorem setupCostComp_nonneg {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {N : ℕ} {cp : R} (hcp : 0 ≤ cp) (c : Composition N) : 0 ≤ setupCostComp cp c := by
  rw [setupCostComp_def]; exact mul_nonneg (Nat.cast_nonneg _) hcp

/-- `setupCostComp cp` is monotone with respect to `c.length` when `0 ≤ cp`. -/
theorem setupCostComp_mono_length {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {N₁ N₂ : ℕ} {cp : R} (hcp : 0 ≤ cp) {c₁ : Composition N₁} {c₂ : Composition N₂}
    (hlen : c₁.length ≤ c₂.length) : setupCostComp cp c₁ ≤ setupCostComp cp c₂ := by
  rw [setupCostComp_def, setupCostComp_def]
  exact mul_le_mul_of_nonneg_right (Nat.mono_cast hlen) hcp

/-- `setupCostComp cp` is strictly monotone with respect to `c.length` when `0 < cp`. -/
theorem setupCostComp_strictMono_length {R : Type*} [Semiring R] [PartialOrder R]
    [IsStrictOrderedRing R] {N₁ N₂ : ℕ} {cp : R} (hcp : 0 < cp)
    {c₁ : Composition N₁} {c₂ : Composition N₂} (hlen : c₁.length < c₂.length) :
    setupCostComp cp c₁ < setupCostComp cp c₂ := by
  rw [setupCostComp_def, setupCostComp_def]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlen) hcp

@[simp, grind =] theorem holdingCostComp_ones {R : Type*} [CommSemiring R] {N : ℕ} (cm : R)
    (α : Fin N → R) : holdingCostComp cm α (Composition.ones N) = 0 := by
  rw [holdingCostComp_def]
  have hsum : (∑ r : Fin (Composition.ones N).length, blockHoldingTerm α
      ((Composition.ones N).sizeUpTo r) ((Composition.ones N).sizeUpTo ((r : ℕ) + 1))) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hrN : (r : ℕ) < N := by simpa using r.isLt
    rw [Composition.ones_sizeUpTo, Composition.ones_sizeUpTo, Nat.min_eq_left hrN.le,
      Nat.min_eq_left hrN, blockHoldingTerm_singleton α hrN]
  rw [hsum, mul_zero]

theorem holdingCostComp_nonneg {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {N : ℕ} {cm : R} (hcm : 0 ≤ cm) {α : Fin N → R} (hα : ∀ i : Fin N, 0 ≤ α i)
    (c : Composition N) : 0 ≤ holdingCostComp cm α c := by
  rw [holdingCostComp_def]
  exact mul_nonneg hcm (Finset.sum_nonneg fun r _ ↦ blockHoldingTerm_nonneg fun l _ ↦ hα l)

private lemma comp_eq_ones_of_forall_blocksFun_eq_one {N : ℕ} {c : Composition N}
    (h : ∀ r : Fin c.length, c.blocksFun r = 1) : c = Composition.ones N := by
  have hmem : ∀ x ∈ c.blocks, x = 1 := fun x hx ↦ by
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩; exact h ⟨i, hi⟩
  have hrep : c.blocks = List.replicate c.blocks.length 1 := List.eq_replicate_iff.mpr ⟨rfl, hmem⟩
  have hlen : c.blocks.length = N := by
    have hsum := congrArg List.sum hrep
    rw [c.blocks_sum, List.sum_replicate, smul_eq_mul, mul_one] at hsum; exact hsum.symm
  ext1; rw [hrep, hlen, Composition.ones_blocks]

/-- For positive `cm` and strictly positive demands `α`, a composition incurs zero holding cost
if and only if it equals `Composition.ones N` (replenishing every period). -/
theorem holdingCostComp_eq_zero_iff {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsStrictOrderedRing R] {N : ℕ} {cm : R} (hcm : 0 < cm) {α : Fin N → R}
    (hα : ∀ i : Fin N, 0 < α i) (c : Composition N) :
    holdingCostComp cm α c = 0 ↔ c = Composition.ones N := by
  constructor
  · intro hz; rw [holdingCostComp_def] at hz
    have hsum_nonneg : 0 ≤ ∑ r : Fin c.length,
        blockHoldingTerm α (c.sizeUpTo r) (c.sizeUpTo ((r : ℕ) + 1)) :=
      Finset.sum_nonneg fun r _ ↦ blockHoldingTerm_nonneg fun l _ ↦ (hα l).le
    have hsum_zero : (∑ r : Fin c.length,
        blockHoldingTerm α (c.sizeUpTo r) (c.sizeUpTo ((r : ℕ) + 1))) = 0 := by
      by_contra hne; exact (mul_pos hcm (hsum_nonneg.lt_of_ne' hne)).ne' hz
    have hblock_zero : ∀ r : Fin c.length,
        blockHoldingTerm α (c.sizeUpTo r) (c.sizeUpTo ((r : ℕ) + 1)) = 0 := fun r ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun r' _ ↦
        blockHoldingTerm_nonneg fun l _ ↦ (hα l).le).mp hsum_zero r (Finset.mem_univ r)
    refine comp_eq_ones_of_forall_blocksFun_eq_one fun r ↦ ?_
    by_contra hne1
    have hge2 : 2 ≤ c.blocksFun r := by have h1 := c.one_le_blocksFun r; omega
    have hsucc := c.sizeUpTo_succ' r; have hleN := c.sizeUpTo_le ((r : ℕ) + 1)
    let l : Fin N := ⟨c.sizeUpTo r + 1, by omega⟩
    have hl_mem : l ∈ blockFinset N (c.sizeUpTo r) (c.sizeUpTo ((r : ℕ) + 1)) := by
      rw [mem_blockFinset]; dsimp [l]; omega
    have hterm_pos : 0 < α l * ((l.1 - c.sizeUpTo r : ℕ) : R) := by
      rw [show l.1 - c.sizeUpTo r = 1 by dsimp [l]; omega, Nat.cast_one, mul_one]; exact hα l
    have hle_sum : α l * ((l.1 - c.sizeUpTo r : ℕ) : R) ≤
        blockHoldingTerm α (c.sizeUpTo r) (c.sizeUpTo ((r : ℕ) + 1)) := by
      rw [blockHoldingTerm_def]
      exact Finset.single_le_sum (f := fun x : Fin N ↦ α x * ((x.1 - c.sizeUpTo r : ℕ) : R))
        (fun x _ ↦ mul_nonneg (hα x).le (Nat.cast_nonneg _)) hl_mem
    exact (hterm_pos.trans_le hle_sum).ne' (hblock_zero r)
  · rintro rfl; exact holdingCostComp_ones cm α

theorem detCostComp_nonneg {R : Type*} [CommRing R] [LinearOrder R] [IsOrderedRing R]
    {N : ℕ} {cd : R} (hcd : 0 ≤ cd) (μ : R) {α : Fin N → R} (hα : ∀ i : Fin N, 0 ≤ α i)
    (c : Composition N) : 0 ≤ detCostComp cd μ α c := by
  rw [detCostComp_def]
  exact mul_nonneg hcd (Finset.sum_nonneg fun r _ ↦ blockDetTerm_nonneg μ fun l _ ↦ hα l)

/-- If every block `r` of `c` satisfies `((c.blocksFun r - 1 : ℕ) : R) ≤ μ`, then `c` incurs
zero deterioration cost. -/
theorem detCostComp_eq_zero_of_forall_blocks_le {R : Type*} [CommRing R] [LinearOrder R]
    [IsOrderedRing R] {N : ℕ} (cd μ : R) (α : Fin N → R) {c : Composition N}
    (hle : ∀ r : Fin c.length, ((c.blocksFun r - 1 : ℕ) : R) ≤ μ) :
    detCostComp cd μ α c = 0 := by
  rw [detCostComp_def]
  have hsum : (∑ r : Fin c.length,
      blockDetTerm α μ (c.sizeUpTo r) (c.sizeUpTo ((r : ℕ) + 1))) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ blockDetTerm_eq_zero_of_le α ?_
    rw [show c.sizeUpTo ((r : ℕ) + 1) - c.sizeUpTo r - 1 = c.blocksFun r - 1 by
      rw [c.sizeUpTo_succ' r]; omega]
    exact hle r
  rw [hsum, mul_zero]

/-- For `0 < cd` and strictly positive demands `α`, a composition incurs strictly positive
deterioration cost if and only if some block `r` exceeds the shelf life `μ < c.blocksFun r - 1`.
-/
theorem detCostComp_pos_iff {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {N : ℕ} {cd : R} (hcd : 0 < cd) (μ : R) {α : Fin N → R} (hα : ∀ i : Fin N, 0 < α i)
    (c : Composition N) :
    0 < detCostComp cd μ α c ↔ ∃ r : Fin c.length, μ < ((c.blocksFun r - 1 : ℕ) : R) := by
  constructor
  · intro hpos; by_contra hnot
    have hle : ∀ r : Fin c.length, ((c.blocksFun r - 1 : ℕ) : R) ≤ μ :=
      fun r ↦ le_of_not_gt fun hlt ↦ hnot ⟨r, hlt⟩
    rw [detCostComp_eq_zero_of_forall_blocks_le cd μ α hle] at hpos; exact lt_irrefl _ hpos
  · rintro ⟨r, hμ⟩; rw [detCostComp_def]
    have h1 := c.one_le_blocksFun r; have hsucc := c.sizeUpTo_succ' r
    have hleN := c.sizeUpTo_le ((r : ℕ) + 1)
    let l : Fin N := ⟨c.sizeUpTo r + c.blocksFun r - 1, by omega⟩
    have hl_mem : l ∈ blockFinset N (c.sizeUpTo r) (c.sizeUpTo ((r : ℕ) + 1)) := by
      rw [mem_blockFinset]; dsimp [l]; omega
    have hmax_pos : 0 < max (((l.1 - c.sizeUpTo r : ℕ) : R) - μ) 0 := by
      rw [show l.1 - c.sizeUpTo r = c.blocksFun r - 1 by dsimp [l]; omega]
      exact lt_of_lt_of_le (sub_pos.mpr hμ) (le_max_left _ _)
    have hblock_pos : 0 < blockDetTerm α μ (c.sizeUpTo r) (c.sizeUpTo ((r : ℕ) + 1)) := by
      rw [blockDetTerm_def]
      exact (mul_pos (hα l) hmax_pos).trans_le (Finset.single_le_sum
        (f := fun x : Fin N ↦ α x * max (((x.1 - c.sizeUpTo r : ℕ) : R) - μ) 0)
        (fun x _ ↦ mul_nonneg (hα x).le (le_max_right _ _)) hl_mem)
    have hsum_pos : 0 < ∑ r' : Fin c.length,
        blockDetTerm α μ (c.sizeUpTo r') (c.sizeUpTo ((r' : ℕ) + 1)) :=
      hblock_pos.trans_le (Finset.single_le_sum
        (f := fun r' : Fin c.length ↦
          blockDetTerm α μ (c.sizeUpTo r') (c.sizeUpTo ((r' : ℕ) + 1)))
        (fun r' _ ↦ blockDetTerm_nonneg μ fun x _ ↦ (hα x).le) (Finset.mem_univ r))
    exact mul_pos hcd hsum_pos

theorem acqCostComp_nonneg {R : Type*} [CommSemiring R] [LinearOrder R] [IsOrderedRing R]
    {N K : ℕ} (q : Fin K → R) {ca : Fin (K + 1) → R} (hca : ∀ k : Fin (K + 1), 0 ≤ ca k)
    {α : Fin N → R} (hα : ∀ i : Fin N, 0 ≤ α i) (c : Composition N) :
    0 ≤ acqCostComp q ca α c := by
  rw [acqCostComp_def]; exact Finset.sum_nonneg fun r _ ↦ blockAcqCost_nonneg q hca fun l _ ↦ hα l

/-- Summing `blockDemand` over all blocks of a composition `c : Composition N` recovers the total
horizon demand `∑ i : Fin N, α i`. -/
theorem sum_blockDemand_comp {R : Type*} [AddCommMonoid R] {N : ℕ} (α : Fin N → R)
    (c : Composition N) :
    (∑ r : Fin c.length, blockDemand α (c.sizeUpTo r) (c.sizeUpTo ((r : ℕ) + 1))) =
      ∑ i : Fin N, α i := by
  have hpart : ∀ r : Fin c.length, blockFinset N (c.sizeUpTo r) (c.sizeUpTo ((r : ℕ) + 1)) =
      Finset.univ.filter fun l : Fin N ↦ c.index l = r := fun r ↦ by
    ext l; rw [mem_blockFinset, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, ← c.mem_range_embedding_iff, c.mem_range_embedding_iff',
      eq_comm]
  rw [Finset.sum_congr rfl fun r _ ↦ by rw [blockDemand_def, hpart r]]
  exact Finset.sum_fiberwise (Finset.univ : Finset (Fin N)) c.index α

/-- For antitone tier prices `ca` and nonnegative demands `α`, `acqCostComp q ca α c` lies in
`[ca (Fin.last K) * ∑ i, α i, ca 0 * ∑ i, α i]`. -/
theorem acqCostComp_bounds {R : Type*} [CommSemiring R] [LinearOrder R] [IsOrderedRing R]
    {N K : ℕ} (q : Fin K → R) {ca : Fin (K + 1) → R} (hca : Antitone ca) {α : Fin N → R}
    (hα : ∀ i : Fin N, 0 ≤ α i) (c : Composition N) :
    ca (Fin.last K) * (∑ i : Fin N, α i) ≤ acqCostComp q ca α c ∧
      acqCostComp q ca α c ≤ ca 0 * (∑ i : Fin N, α i) := by
  rw [acqCostComp_def, ← sum_blockDemand_comp α c, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun r _ ↦ ?_, Finset.sum_le_sum fun r _ ↦ ?_⟩
  · rw [blockAcqCost_def]; exact mul_le_mul_of_nonneg_right
      (unitDiscountPrice_bounds q (blockDemand α _ _) hca).1 (blockDemand_nonneg fun l _ ↦ hα l)
  · rw [blockAcqCost_def]; exact mul_le_mul_of_nonneg_right
      (unitDiscountPrice_bounds q (blockDemand α _ _) hca).2 (blockDemand_nonneg fun l _ ↦ hα l)

@[simp, grind =] theorem acqCostComp_zero_tiers {R : Type*} [CommSemiring R] [LinearOrder R]
    {N : ℕ} (q : Fin 0 → R) (ca : Fin 1 → R) (α : Fin N → R) (c : Composition N) :
    acqCostComp q ca α c = ca 0 * ∑ i : Fin N, α i := by
  rw [acqCostComp_def, ← sum_blockDemand_comp α c, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [blockAcqCost_def, unitDiscountPrice_zero]

theorem totalCostComp_nonneg {R : Type*} [CommRing R] [LinearOrder R] [IsOrderedRing R]
    {N K : ℕ} {α : Fin N → R} (hα : ∀ i : Fin N, 0 ≤ α i) {cp cm : R} (hcp : 0 ≤ cp)
    (hcm : 0 ≤ cm) (q : Fin K → R) {ca : Fin (K + 1) → R} (hca : ∀ k : Fin (K + 1), 0 ≤ ca k)
    {cd : R} (hcd : 0 ≤ cd) (μ : R) (c : Composition N) :
    0 ≤ totalCostComp α cp cm q ca cd μ c := by
  rw [totalCostComp_def]
  exact add_nonneg (add_nonneg (add_nonneg (setupCostComp_nonneg hcp c)
    (holdingCostComp_nonneg hcm hα c)) (acqCostComp_nonneg q hca hα c))
    (detCostComp_nonneg hcd μ hα c)

end StructuralProperties

/-! ### Non-vacuity and sharpness witnesses on `ℚ` (`N = 3`) -/

section Witnesses

/-- Concrete 3-period demand vector `![4, 5, 4]` on `ℚ`. -/
private def witnessAlpha3 : Fin 3 → ℚ := ![4, 5, 4]

/-- Concrete 2-breakpoint quantity discount thresholds `![5, 10]` on `ℚ`. -/
private def witnessThresh3 : Fin 2 → ℚ := ![5, 10]

/-- Concrete 3-tier antitone unit prices `![10, 8, 6]` on `ℚ`. -/
private def witnessPrices3 : Fin 3 → ℚ := ![10, 8, 6]

/-- Witness composition `[1, 2]` of `3`. -/
private def witnessCompOneTwo3 : Composition 3 :=
  ⟨[1, 2], fun {x} hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide, by decide⟩

/-- Tier separation witness: `unitDiscountPrice witnessThresh3 witnessPrices3` attains all three
distinct tier prices `10`, `8`, and `6` at block demands `4`, `9`, and `13`. -/
private theorem unitDiscountPrice_witness3 :
    unitDiscountPrice witnessThresh3 witnessPrices3 4 = 10 ∧
      unitDiscountPrice witnessThresh3 witnessPrices3 9 = 8 ∧
      unitDiscountPrice witnessThresh3 witnessPrices3 13 = 6 := by
  refine ⟨unitDiscountPrice_eq_of_le_zero witnessPrices3 (by decide)
      (by simp [witnessThresh3]; norm_num), ?_, ?_⟩
  · have hmono : Monotone witnessThresh3 := fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ by
      rw [Fin.le_def] at hij
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
        simp [witnessThresh3] at hij ⊢; norm_num
    exact unitDiscountPrice_eq_of_bracket hmono witnessPrices3 1 (by decide)
      (by simp [witnessThresh3]; norm_num) (by simp [witnessThresh3]; norm_num)
  · refine unitDiscountPrice_eq_last_of_lt witnessPrices3 fun ⟨k, hk⟩ ↦ ?_
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [witnessThresh3] <;> norm_num

private lemma blockDemand_witnessAlpha3_eval :
    blockDemand witnessAlpha3 0 1 = 4 ∧ blockDemand witnessAlpha3 0 2 = 9 ∧
      blockDemand witnessAlpha3 1 3 = 9 ∧ blockDemand witnessAlpha3 0 3 = 13 := by
  refine ⟨by rw [blockDemand_singleton witnessAlpha3 (by decide)]; rfl,
    by rw [blockDemand_def, show blockFinset 3 0 2 = {0, 1} by decide, Finset.sum_pair (by decide)]
       simp [witnessAlpha3]; norm_num,
    by rw [blockDemand_def, show blockFinset 3 1 3 = {1, 2} by decide, Finset.sum_pair (by decide)]
       simp [witnessAlpha3]; norm_num,
    by rw [blockDemand_def, show blockFinset 3 0 3 = Finset.univ by decide, Fin.sum_univ_three]
       simp [witnessAlpha3]; norm_num⟩

/-- Quantity-discount separation witness: on `witnessAlpha3`, `acqCostComp` achieves strictly
discounted values `78` (`[3]`) and `112` (`[1, 2]`) below the undiscounted baseline `130`. -/
private theorem acqCostComp_discount_witness3 :
    acqCostComp witnessThresh3 witnessPrices3 witnessAlpha3 (Composition.single 3 (by decide)) =
        78 ∧
      acqCostComp witnessThresh3 witnessPrices3 witnessAlpha3 witnessCompOneTwo3 = 112 ∧
      acqCostComp witnessThresh3 witnessPrices3 witnessAlpha3 (Composition.ones 3) = 130 ∧
      acqCostComp (Fin.elim0 : Fin 0 → ℚ) ![10] witnessAlpha3 witnessCompOneTwo3 = 130 := by
  have hp1 : unitDiscountPrice witnessThresh3 witnessPrices3 (witnessAlpha3 ⟨1, by decide⟩) =
      10 := unitDiscountPrice_eq_of_le_zero witnessPrices3 (by decide)
    (by simp [witnessAlpha3, witnessThresh3])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [acqCostComp_single, blockAcqCost_def, blockDemand_witnessAlpha3_eval.2.2.2,
      unitDiscountPrice_witness3.2.2]; norm_num
  · have hlen : witnessCompOneTwo3.length = 2 := rfl
    rw [acqCostComp_def, ← (Fin.castOrderIso hlen).symm.toEquiv.sum_comp, Fin.sum_univ_two]
    change blockAcqCost witnessThresh3 witnessPrices3 witnessAlpha3 0 1 +
        blockAcqCost witnessThresh3 witnessPrices3 witnessAlpha3 1 3 = 112
    rw [blockAcqCost_def, blockAcqCost_def, blockDemand_witnessAlpha3_eval.1,
      blockDemand_witnessAlpha3_eval.2.2.1, unitDiscountPrice_witness3.1,
      unitDiscountPrice_witness3.2.1]; norm_num
  · have hlen : (Composition.ones 3).length = 3 := rfl
    rw [acqCostComp_def, ← (Fin.castOrderIso hlen).symm.toEquiv.sum_comp, Fin.sum_univ_three]
    change blockAcqCost witnessThresh3 witnessPrices3 witnessAlpha3 0 1 +
        blockAcqCost witnessThresh3 witnessPrices3 witnessAlpha3 1 2 +
        blockAcqCost witnessThresh3 witnessPrices3 witnessAlpha3 2 3 = 130
    rw [blockAcqCost_singleton _ _ _ (by decide), blockAcqCost_singleton _ _ _ (by decide),
      blockAcqCost_singleton _ _ _ (by decide),
      show witnessAlpha3 ⟨0, by decide⟩ = 4 by rfl, show witnessAlpha3 ⟨2, by decide⟩ = 4 by rfl,
      unitDiscountPrice_witness3.1, hp1]; simp [witnessAlpha3]; norm_num
  · rw [acqCostComp_zero_tiers, Fin.sum_univ_three]; simp [witnessAlpha3]; norm_num

/-- Deterioration sharpness witness: with shelf life `μ = 1` and penalty `cd = 10`,
`witnessCompOneTwo3` incurs zero deterioration (`0`), whereas `Composition.single 3 _` incurs
strictly positive deterioration (`40 > 0`). -/
private theorem detCostComp_witness3 :
    detCostComp (10 : ℚ) 1 witnessAlpha3 witnessCompOneTwo3 = 0 ∧
      detCostComp (10 : ℚ) 1 witnessAlpha3 (Composition.single 3 (by decide)) = 40 ∧
      0 < detCostComp (10 : ℚ) 1 witnessAlpha3 (Composition.single 3 (by decide)) := by
  have hα : ∀ i : Fin 3, 0 < witnessAlpha3 i := fun ⟨i, hi⟩ ↦ by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp [witnessAlpha3]
  refine ⟨?_, ?_, ?_⟩
  · refine detCostComp_eq_zero_of_forall_blocks_le 10 1 witnessAlpha3 fun ⟨r, hr⟩ ↦ ?_
    have hlen : witnessCompOneTwo3.length = 2 := rfl; rw [hlen] at hr
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;>
      simp [witnessCompOneTwo3, Composition.blocksFun]
  · rw [detCostComp_single, blockDetTerm_def, show blockFinset 3 0 3 = Finset.univ by decide,
      Fin.sum_univ_three]; simp [witnessAlpha3]; norm_num
  · rw [detCostComp_pos_iff (by norm_num) 1 hα]
    exact ⟨⟨0, by decide⟩, by simp [Composition.single, Composition.blocksFun]⟩

private lemma blockTotalCost_witness3_eval :
    blockTotalCost witnessAlpha3 20 2 witnessThresh3 witnessPrices3 10 1 0 1 = 60 ∧
      blockTotalCost witnessAlpha3 20 2 witnessThresh3 witnessPrices3 10 1 1 2 = 70 ∧
      blockTotalCost witnessAlpha3 20 2 witnessThresh3 witnessPrices3 10 1 2 3 = 60 ∧
      blockTotalCost witnessAlpha3 20 2 witnessThresh3 witnessPrices3 10 1 0 2 = 102 ∧
      blockTotalCost witnessAlpha3 20 2 witnessThresh3 witnessPrices3 10 1 1 3 = 100 ∧
      blockTotalCost witnessAlpha3 20 2 witnessThresh3 witnessPrices3 10 1 0 3 = 164 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [blockTotalCost_singleton_of_nonneg _ _ _ _ _ _ (by norm_num) (by decide),
      show witnessAlpha3 ⟨0, by decide⟩ = 4 by rfl, unitDiscountPrice_witness3.1]; norm_num
  · rw [blockTotalCost_singleton_of_nonneg _ _ _ _ _ _ (by norm_num) (by decide),
      unitDiscountPrice_eq_of_le_zero witnessPrices3 (by decide)
        (by simp [witnessAlpha3, witnessThresh3])]
    simp [witnessAlpha3, witnessPrices3]; norm_num
  · rw [blockTotalCost_singleton_of_nonneg _ _ _ _ _ _ (by norm_num) (by decide),
      show witnessAlpha3 ⟨2, by decide⟩ = 4 by rfl, unitDiscountPrice_witness3.1]; norm_num
  · rw [blockTotalCost_def, show blockHoldingTerm witnessAlpha3 0 2 = 5 by
        rw [blockHoldingTerm_def, show blockFinset 3 0 2 = {0, 1} by decide,
          Finset.sum_pair (by decide)]; simp [witnessAlpha3],
      blockAcqCost_def, blockDemand_witnessAlpha3_eval.2.1, unitDiscountPrice_witness3.2.1,
      blockDetTerm_eq_zero_of_le witnessAlpha3 (by norm_num)]; norm_num
  · rw [blockTotalCost_def, show blockHoldingTerm witnessAlpha3 1 3 = 4 by
        rw [blockHoldingTerm_def, show blockFinset 3 1 3 = {1, 2} by decide,
          Finset.sum_pair (by decide)]; simp [witnessAlpha3],
      blockAcqCost_def, blockDemand_witnessAlpha3_eval.2.2.1, unitDiscountPrice_witness3.2.1,
      blockDetTerm_eq_zero_of_le witnessAlpha3 (by norm_num)]; norm_num
  · rw [blockTotalCost_def, show blockHoldingTerm witnessAlpha3 0 3 = 13 by
        rw [blockHoldingTerm_def, show blockFinset 3 0 3 = Finset.univ by decide,
          Fin.sum_univ_three]; simp [witnessAlpha3]; norm_num,
      blockAcqCost_def, blockDemand_witnessAlpha3_eval.2.2.2, unitDiscountPrice_witness3.2.2,
      show blockDetTerm witnessAlpha3 1 0 3 = 4 by
        rw [blockDetTerm_def, show blockFinset 3 0 3 = Finset.univ by decide,
          Fin.sum_univ_three]; simp [witnessAlpha3]; norm_num]; norm_num

/-- End-to-end DP optimality, strict uniqueness, and run-schedule witness on `ℚ` (`N = 3`):
with setup `20`, holding `2`, quantity discount `(![5, 10], ![10, 8, 6])`, deterioration `10`, and
shelf life `1` on `![4, 5, 4]`, the unique optimal schedule is `[1, 2]` (run schedule `![1, 2, 0]`)
with minimum total cost `160`, strictly below all other compositions of `3`. -/
private theorem dpOptComp_costModel_witness3 :
    let bc := blockTotalCost witnessAlpha3 20 2 witnessThresh3 witnessPrices3 10 1
    HasUniqueDPChain bc 3 ∧ dpMinCost bc 3 = 160 ∧ dpOptComp bc 3 = witnessCompOneTwo3 ∧
      totalCostRun witnessAlpha3 20 2 witnessThresh3 witnessPrices3 10 1 ![1, 2, 0] = 160 ∧
      (∀ c : Composition 3, c ≠ witnessCompOneTwo3 →
        160 < totalCostComp witnessAlpha3 20 2 witnessThresh3 witnessPrices3 10 1 c) := by
  intro bc; obtain ⟨h01, h12, h23, h02, h13, h03⟩ := blockTotalCost_witness3_eval
  have hlen : witnessCompOneTwo3.length = 2 := rfl
  have hp1 : dpPred bc 1 = 0 := Nat.lt_one_iff.mp (dpPred_lt bc 0)
  have hm1 : dpMinCost bc 1 = 60 := by
    rw [dpMinCost_pred_eq bc 0, hp1, dpMinCost_zero, zero_add]; exact h01
  have hm2_le : dpMinCost bc 2 ≤ 102 := (dpMinCost_le_add bc (k := 1) (i := 0)
    (by decide)).trans_eq (by rw [dpMinCost_zero, zero_add]; exact h02)
  have hp2 : dpPred bc 2 = 0 := by
    have hlt : dpPred bc 2 < 2 := dpPred_lt bc 1; have h2 := dpMinCost_pred_eq bc 1
    by_contra hne; have hp : dpPred bc 2 = 1 := by omega
    rw [hp, hm1] at h2; change dpMinCost bc 2 = 60 + bc 1 2 at h2; dsimp [bc] at h2
    rw [h12] at h2; rw [h2] at hm2_le; exact absurd hm2_le (by norm_num)
  have hm2 : dpMinCost bc 2 = 102 := by
    rw [dpMinCost_pred_eq bc 1, hp2, dpMinCost_zero, zero_add]; exact h02
  have hm3_le : dpMinCost bc 3 ≤ 160 := (dpMinCost_le_add bc (k := 2) (i := 1)
    (by decide)).trans_eq (by rw [hm1]; dsimp [bc]; rw [h13]; norm_num)
  have hp3 : dpPred bc 3 = 1 := by
    have hlt : dpPred bc 3 < 3 := dpPred_lt bc 2; have h3 := dpMinCost_pred_eq bc 2
    rcases (by omega : dpPred bc 3 = 0 ∨ dpPred bc 3 = 1 ∨ dpPred bc 3 = 2) with hp | hp | hp
    · rw [hp, dpMinCost_zero, zero_add] at h3; change dpMinCost bc 3 = bc 0 3 at h3
      dsimp [bc] at h3; rw [h03] at h3; rw [h3] at hm3_le; exact absurd hm3_le (by norm_num)
    · exact hp
    · rw [hp, hm2] at h3; change dpMinCost bc 3 = 102 + bc 2 3 at h3
      dsimp [bc] at h3; rw [h23] at h3; rw [h3] at hm3_le; exact absurd hm3_le (by norm_num)
  have hm3 : dpMinCost bc 3 = 160 := by
    rw [dpMinCost_pred_eq bc 2, hp3, hm1]; dsimp [bc]; rw [h13]; norm_num
  have huniq : HasUniqueDPChain bc 3 := by
    rw [hasUniqueDPChain_iff_fin]
    simp only [Fin.forall_fin_succ, Fin.isValue, Fin.val_zero, Fin.val_succ, IsEmpty.forall_iff,
      and_true]
    rw [dpMinCost_zero, hp1, hp2, hp3, hm1, hm2, hm3]; dsimp [bc]
    rw [h01, h12, h23, h02, h13, h03]; norm_num
  have hcost12 : totalCostComp witnessAlpha3 20 2 witnessThresh3 witnessPrices3 10 1
      witnessCompOneTwo3 = 160 := by
    rw [totalCostComp_eq_intervalCompCost, intervalCompCost_def,
      ← (Fin.castOrderIso hlen).symm.toEquiv.sum_comp, Fin.sum_univ_two]
    change blockTotalCost witnessAlpha3 20 2 witnessThresh3 witnessPrices3 10 1 0 1 +
        blockTotalCost witnessAlpha3 20 2 witnessThresh3 witnessPrices3 10 1 1 3 = 160
    rw [h01, h13]; norm_num
  have hopt : dpOptComp bc 3 = witnessCompOneTwo3 := by
    symm; rw [← intervalCompCost_eq_dpMinCost_iff_of_hasUniqueDPChain bc huniq witnessCompOneTwo3,
      ← totalCostComp_eq_intervalCompCost, hm3]; exact hcost12
  have hrun_eq : runScheduleOfComp witnessCompOneTwo3 = ![1, 2, 0] := by
    funext ⟨i, hi⟩; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simpa [witnessCompOneTwo3, Composition.blocksFun] using
        runScheduleOfComp_sizeUpTo witnessCompOneTwo3 ⟨0, by decide⟩
    · have h1 := runScheduleOfComp_sizeUpTo witnessCompOneTwo3 ⟨1, by decide⟩
      have hidx : (⟨witnessCompOneTwo3.sizeUpTo 1, sizeUpTo_lt_of_lt_length witnessCompOneTwo3
          (by decide)⟩ : Fin 3) = ⟨1, by decide⟩ := Fin.ext rfl
      rw [hidx] at h1; simpa [witnessCompOneTwo3, Composition.blocksFun] using h1
    · simpa [witnessCompOneTwo3] using runScheduleOfComp_eq_zero_of_interior witnessCompOneTwo3
        ⟨1, by decide⟩ (l := ⟨2, by decide⟩) (by decide) (by decide)
  have hrun_cost : totalCostRun witnessAlpha3 20 2 witnessThresh3 witnessPrices3 10 1
      ![1, 2, 0] = 160 := by rw [← hrun_eq, totalCostRun_runScheduleOfComp, hcost12]
  refine ⟨huniq, hm3, hopt, hrun_cost, fun c hc ↦ ?_⟩
  rw [← hm3]; exact lt_totalCostComp_of_ne_of_hasUniqueDPChain _ _ _ _ _ _ _ huniq (hopt ▸ hc)

end Witnesses

end PaperLib.Optimization.LotSizing
