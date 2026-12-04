module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.MetricSpace.ProperSpace

import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Compactness and Equismallness at Infinity in Sequence Spaces `lp E p`

This module develops finite coordinate truncations, complementary tail projections, equismallness
at infinity, and the discrete Kolmogorov–Riesz / Fréchet–Kolmogorov compactness characterization
for subsets of sequence spaces `lp E p`:

1. **Coordinate truncations and complementary tails**:
   - `lp.trunc` and `lp.truncCompl`: additive endomorphisms on `lp E p` retaining coordinates in a
     finite subset `F : Finset α` and outside `F`, respectively, with contractivity, tail
     antitonicity, series representations of tail norms, and pointwise convergence along `atTop`
     for finite exponents `1 ≤ p < ∞`.
2. **Equismallness at infinity**:
   - `lp.IsEquismallAtInfinity`: uniform vanishing of complementary coordinate tails
     `‖lp.truncCompl F x‖ < ε` across `x ∈ S`, together with `rpow`, `ℓ¹`, and `ℕ`-indexed tail
     series equivalences, monotonicity, finite unions, finite sets, and metric closures.
3. **Precompactness and compactness characterizations**:
   - `lp.totallyBounded_iff_forall_eval_and_isEquismallAtInfinity` and
     `lp.isCompact_iff_isClosed_and_forall_eval_and_isEquismallAtInfinity`: fiberwise general
     precompactness and compactness criteria on arbitrary normed and Banach spaces `E i`.
   - `lp.totallyBounded_iff_isBounded_and_isEquismallAtInfinity`,
     `lp.isCompact_iff_isBounded_and_isClosed_and_isEquismallAtInfinity`,
     `lp.isCompact_iff_isClosed_and_isBounded_and_isEquismallAtInfinity`, `lp.isCompact_one_iff`,
     and `lp.isCompact_nat_one_iff`: proper-fiber characterizations of precompactness and
     compactness via boundedness, closedness, and equismallness at infinity.
4. **Coercive weighted moment criterion and sharpness witnesses**:
   - `lp.isEquismallAtInfinity_of_tsum_rpow_mul_le`,
     `lp.isEquismallAtInfinity_of_tsum_norm_mul_le`, and
     `lp.isCompact_of_isClosed_of_isBounded_of_tsum_norm_mul_le`: uniform tail control from a
     nonnegative weight tending to `∞` along the cofinite filter.
   - `lp.momentSimplex` and `lp.isCompact_momentSimplex`: nontrivial compact moment-constrained
     probability simplex in `ℓ¹(ℕ, ℝ)`.
   - `lp.not_isCompact_range_single_one` and `lp.not_isEquismallAtInfinity_singleton_one_infty`:
     sharpness witnesses showing that equismallness at infinity cannot be omitted on `1 ≤ p < ∞`
     and that `p ≠ ∞` cannot be omitted in the necessity of equismallness at infinity.

All declarations hold under standard Lean axioms.

## Main declarations

- `lp.trunc`, `lp.truncCompl`, `lp.IsEquismallAtInfinity`, `lp.momentSimplex`
- `lp.norm_trunc_le`, `lp.norm_truncCompl_le`, `lp.norm_truncCompl_anti`,
  `lp.norm_truncCompl_rpow_eq_tsum`, `lp.norm_truncCompl_one_eq_tsum`,
  `lp.norm_truncCompl_range_one_eq_tsum`, `lp.norm_truncCompl_range_one_eq_tsum_add`,
  `lp.tendsto_trunc_atTop`, `lp.tendsto_norm_truncCompl_atTop`
- `lp.isEquismallAtInfinity_rpow_iff`, `lp.isEquismallAtInfinity_one_iff`,
  `lp.isEquismallAtInfinity_nat_iff`, `lp.isEquismallAtInfinity_nat_one_iff`,
  `lp.isEquismallAtInfinity_nat_one_iff_add`
- `lp.totallyBounded_iff_forall_eval_and_isEquismallAtInfinity`,
  `lp.isCompact_iff_isClosed_and_forall_eval_and_isEquismallAtInfinity`,
  `lp.totallyBounded_iff_isBounded_and_isEquismallAtInfinity`,
  `lp.isCompact_iff_isBounded_and_isClosed_and_isEquismallAtInfinity`,
  `lp.isCompact_iff_isClosed_and_isBounded_and_isEquismallAtInfinity`,
  `lp.isCompact_one_iff`, `lp.isCompact_nat_one_iff`
- `lp.isEquismallAtInfinity_of_tsum_rpow_mul_le`,
  `lp.isEquismallAtInfinity_of_tsum_norm_mul_le`,
  `lp.isCompact_of_isClosed_of_isBounded_of_tsum_norm_mul_le`
- `lp.isCompact_momentSimplex`, `lp.nontrivial_momentSimplex`,
  `lp.isClosed_range_single_one`, `lp.isBounded_range_single_one`,
  `lp.not_isEquismallAtInfinity_range_single_one`, `lp.not_isCompact_range_single_one`,
  `lp.not_isEquismallAtInfinity_singleton_one_infty`
-/

public section

open Filter Metric Set
open scoped ENNReal Topology

namespace lp

/-! ### Finite Coordinate Truncations and Complementary Tails -/

section Truncation

variable {α : Type*} {E : α → Type*} [∀ i, NormedAddCommGroup (E i)] {p : ℝ≥0∞}

private noncomputable def truncFun (F : Finset α) (x : ∀ i, E i) : PreLp E :=
  fun i ↦
    have := Classical.propDecidable (i ∈ F)
    if i ∈ F then x i else 0

private lemma truncFun_apply (F : Finset α) (x : ∀ i, E i) (i : α) [Decidable (i ∈ F)] :
    truncFun F x i = if i ∈ F then x i else 0 := by
  dsimp [truncFun]
  congr

private lemma memℓp_truncFun (F : Finset α) (x : lp E p) :
    Memℓp (truncFun F x) p := by
  refine (lp.memℓp x).mono' fun i ↦ ?_
  classical
  rw [truncFun_apply]
  by_cases hi : i ∈ F <;> simp [hi]

/-- Finite coordinate truncation on `lp E p`, retaining coordinates in `F` and setting all
coordinates outside `F` to `0`. -/
protected noncomputable def trunc (F : Finset α) : lp E p →+ lp E p where
  toFun x := ⟨truncFun F x, memℓp_truncFun F x⟩
  map_zero' := by
    ext i
    change truncFun F (0 : ∀ i, E i) i = 0
    dsimp [truncFun]
    split_ifs <;> rfl
  map_add' x y := by
    ext i
    change truncFun F (fun j ↦ x j + y j) i = truncFun F x i + truncFun F y i
    dsimp [truncFun]
    split_ifs <;> simp

/-- Coordinatewise evaluation of `lp.trunc` with an explicit decidability instance. -/
theorem trunc_apply (F : Finset α) (x : lp E p) (i : α) [Decidable (i ∈ F)] :
    lp.trunc F x i = if i ∈ F then x i else 0 :=
  truncFun_apply F x i

@[simp, grind =]
theorem trunc_apply_of_mem {F : Finset α} (x : lp E p) {i : α} (hi : i ∈ F) :
    lp.trunc F x i = x i := by
  classical
  simp [trunc_apply, hi]

@[simp, grind =]
theorem trunc_apply_of_notMem {F : Finset α} (x : lp E p) {i : α} (hi : i ∉ F) :
    lp.trunc F x i = 0 := by
  classical
  simp [trunc_apply, hi]

@[simp]
theorem trunc_empty : lp.trunc (E := E) (p := p) ∅ = 0 := by
  ext x i
  simp

@[simp]
theorem trunc_idem (F : Finset α) (x : lp E p) : lp.trunc F (lp.trunc F x) = lp.trunc F x := by
  ext i
  classical
  by_cases hi : i ∈ F <;> simp [hi]

/-- Over a decidable index type, `lp.trunc F x` equals the finite sum of coordinate vectors
`∑ i ∈ F, lp.single p i (x i)`. -/
theorem trunc_eq_sum_single [DecidableEq α] (F : Finset α) (x : lp E p) :
    lp.trunc F x = ∑ i ∈ F, lp.single p i (x i) := by
  ext i
  rw [trunc_apply, lp.coeFn_sum, Finset.sum_apply]
  simp [lp.single_apply, Finset.sum_pi_single]

/-- Finite coordinate truncation does not increase the `lp` norm for `p ≠ 0`. -/
theorem norm_trunc_le (hp : p ≠ 0) (F : Finset α) (x : lp E p) :
    ‖lp.trunc F x‖ ≤ ‖x‖ := by
  refine lp.norm_mono hp fun i ↦ ?_
  classical
  by_cases hi : i ∈ F <;> simp [hi]

/-- Complementary coordinate tail projection on `lp E p`, setting coordinates in `F` to `0` and
retaining all coordinates outside `F`. -/
noncomputable def truncCompl (F : Finset α) : lp E p →+ lp E p :=
  AddMonoidHom.id (lp E p) - lp.trunc F

theorem truncCompl_def (F : Finset α) :
    truncCompl (E := E) (p := p) F = AddMonoidHom.id (lp E p) - lp.trunc F := by
  ext x i
  rfl

/-- Applying `lp.truncCompl F` subtracts `lp.trunc F x` from `x`. -/
theorem truncCompl_eq_sub_trunc (F : Finset α) (x : lp E p) :
    truncCompl F x = x - lp.trunc F x := by
  ext i
  rfl

@[simp]
theorem trunc_add_truncCompl (F : Finset α) (x : lp E p) :
    lp.trunc F x + truncCompl F x = x :=
  add_sub_cancel (lp.trunc F x) x

/-- Coordinatewise evaluation of `lp.truncCompl` with an explicit decidability instance. -/
theorem truncCompl_apply (F : Finset α) (x : lp E p) (i : α) [Decidable (i ∈ F)] :
    truncCompl F x i = if i ∈ F then 0 else x i := by
  rw [truncCompl_eq_sub_trunc, lp.coeFn_sub, Pi.sub_apply, trunc_apply]
  split_ifs <;> simp

@[simp, grind =]
theorem truncCompl_apply_of_mem {F : Finset α} (x : lp E p) {i : α} (hi : i ∈ F) :
    truncCompl F x i = 0 := by
  classical
  simp [truncCompl_apply, hi]

@[simp, grind =]
theorem truncCompl_apply_of_notMem {F : Finset α} (x : lp E p) {i : α} (hi : i ∉ F) :
    truncCompl F x i = x i := by
  classical
  simp [truncCompl_apply, hi]

@[simp]
theorem truncCompl_empty :
    truncCompl (E := E) (p := p) ∅ = AddMonoidHom.id (lp E p) := by
  ext x i
  simp

/-- Complementary tail projection outside the empty set is the identity on `x`. -/
theorem truncCompl_empty_apply (x : lp E p) : truncCompl ∅ x = x := by
  simp

@[simp]
theorem truncCompl_idem (F : Finset α) (x : lp E p) :
    truncCompl F (truncCompl F x) = truncCompl F x := by
  ext i
  classical
  by_cases hi : i ∈ F <;> simp [hi]

/-- Complementary tail projection does not increase the `lp` norm for `p ≠ 0`. -/
theorem norm_truncCompl_le (hp : p ≠ 0) (F : Finset α) (x : lp E p) :
    ‖truncCompl F x‖ ≤ ‖x‖ := by
  refine lp.norm_mono hp fun i ↦ ?_
  classical
  by_cases hi : i ∈ F <;> simp [hi]

/-- Enlarging the finite set `F` decreases or preserves the complementary tail norm. -/
theorem norm_truncCompl_anti {F₁ F₂ : Finset α} (hF : F₁ ⊆ F₂) (x : lp E p) :
    ‖truncCompl F₂ x‖ ≤ ‖truncCompl F₁ x‖ := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [lp.norm_eq_card_dsupport]
    refine Nat.cast_le.mpr (Finset.card_le_card fun i hi ↦ ?_)
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hi ⊢
    intro hzero
    apply hi
    classical
    by_cases hi₂ : i ∈ F₂
    · exact truncCompl_apply_of_mem x hi₂
    · have hi₁ : i ∉ F₁ := fun h ↦ hi₂ (hF h)
      rwa [truncCompl_apply_of_notMem x hi₂, ← truncCompl_apply_of_notMem x hi₁]
  · refine lp.norm_mono hp fun i ↦ ?_
    classical
    by_cases hi₁ : i ∈ F₁
    · simp [hi₁, hF hi₁]
    · by_cases hi₂ : i ∈ F₂ <;> simp [hi₁, hi₂]

/-- For `0 < p.toReal`, the `p.toReal`-th power of the complementary tail norm equals the series
of `‖x i‖ ^ p.toReal` outside `F`. -/
theorem norm_truncCompl_rpow_eq_tsum (hp : 0 < p.toReal) (F : Finset α) (x : lp E p) :
    ‖truncCompl F x‖ ^ p.toReal = ∑' i : {i : α // i ∉ F}, ‖x i‖ ^ p.toReal := by
  have hsub := tsum_subtype ((F : Set α)ᶜ) (fun i : α ↦ ‖x i‖ ^ p.toReal)
  change (∑' i : {i : α // i ∉ F}, ‖x i.1‖ ^ p.toReal) = _ at hsub
  rw [lp.norm_rpow_eq_tsum hp, hsub]
  refine tsum_congr fun i ↦ ?_
  classical
  by_cases hi : i ∈ F
  · simp [hi, Real.zero_rpow hp.ne']
  · simp [hi]

/-- In `lp E 1`, the complementary tail norm equals the sum of coordinate norms outside `F`. -/
theorem norm_truncCompl_one_eq_tsum (F : Finset α) (x : lp E 1) :
    ‖truncCompl F x‖ = ∑' i : {i : α // i ∉ F}, ‖x i‖ := by
  simpa using norm_truncCompl_rpow_eq_tsum (p := 1) (by simp) F x

/-- For `ℕ`-indexed `ℓ¹` sequences, the tail norm outside `Finset.range N` equals the sum of
`‖x n‖` over `{n : ℕ // N ≤ n}`. -/
theorem norm_truncCompl_range_one_eq_tsum {G : Type*} [NormedAddCommGroup G] (N : ℕ)
    (x : lp (fun _ : ℕ ↦ G) 1) :
    ‖truncCompl (Finset.range N) x‖ = ∑' n : {n : ℕ // N ≤ n}, ‖x n‖ := by
  rw [norm_truncCompl_one_eq_tsum]
  let e : {n : ℕ // n ∉ Finset.range N} ≃ {n : ℕ // N ≤ n} :=
    Equiv.subtypeEquivRight fun n ↦ by simp
  exact Equiv.tsum_eq e fun n ↦ ‖x n.1‖

/-- For `ℕ`-indexed `ℓ¹` sequences, the tail norm outside `Finset.range N` equals the shifted
series `∑' k : ℕ, ‖x (N + k)‖`. -/
theorem norm_truncCompl_range_one_eq_tsum_add {G : Type*} [NormedAddCommGroup G] (N : ℕ)
    (x : lp (fun _ : ℕ ↦ G) 1) :
    ‖truncCompl (Finset.range N) x‖ = ∑' k : ℕ, ‖x (N + k)‖ := by
  have hsum : Summable (fun n : ℕ ↦ ‖truncCompl (Finset.range N) x n‖) :=
    (lp.hasSum_norm_one (truncCompl (Finset.range N) x)).summable
  have htsum : ‖truncCompl (Finset.range N) x‖ =
      ∑' n : ℕ, ‖truncCompl (Finset.range N) x n‖ :=
    (lp.hasSum_norm_one (truncCompl (Finset.range N) x)).tsum_eq.symm
  rw [htsum, ← hsum.sum_add_tsum_nat_add N]
  have hzero : ∑ i ∈ Finset.range N, ‖truncCompl (Finset.range N) x i‖ = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [hi]
  rw [hzero, zero_add]
  refine tsum_congr fun k ↦ ?_
  have hk : k + N ∉ Finset.range N := by simp
  rw [truncCompl_apply_of_notMem x hk, Nat.add_comm]

/-- For finite exponent `1 ≤ p < ∞`, finite coordinate truncations of `x : lp E p` converge to `x`
along the filter of finite subsets. -/
theorem tendsto_trunc_atTop [Fact (1 ≤ p)] (hp : p ≠ ∞) (x : lp E p) :
    Tendsto (fun F : Finset α ↦ lp.trunc F x) atTop (𝓝 x) := by
  classical
  have h := lp.hasSum_single hp x
  rw [HasSum, SummationFilter.unconditional_filter] at h
  simpa only [← trunc_eq_sum_single] using h

/-- For finite exponent `1 ≤ p < ∞`, the complementary tail norms `‖lp.truncCompl F x‖` converge
to `0` along the filter of finite subsets. -/
theorem tendsto_norm_truncCompl_atTop [Fact (1 ≤ p)] (hp : p ≠ ∞) (x : lp E p) :
    Tendsto (fun F : Finset α ↦ ‖truncCompl F x‖) atTop (𝓝 0) := by
  have hsub : Tendsto (fun F : Finset α ↦ x - lp.trunc F x) atTop (𝓝 (x - x)) :=
    tendsto_const_nhds.sub (tendsto_trunc_atTop hp x)
  simpa [truncCompl_eq_sub_trunc] using hsub.norm

end Truncation

/-! ### Equismallness at Infinity -/

section Equismall

variable {α : Type*} {E : α → Type*} [∀ i, NormedAddCommGroup (E i)] {p : ℝ≥0∞}

/-- A subset `S` of `lp E p` is **equismall at infinity** if its coordinate tails vanish uniformly
along finite subsets: for every `ε > 0`, there exists `F : Finset α` such that
`‖lp.truncCompl F x‖ < ε` for all `x ∈ S`. -/
def IsEquismallAtInfinity (S : Set (lp E p)) : Prop :=
  ∀ ε > 0, ∃ F : Finset α, ∀ x ∈ S, ‖truncCompl F x‖ < ε

theorem isEquismallAtInfinity_def (S : Set (lp E p)) :
    IsEquismallAtInfinity S = ∀ ε > 0, ∃ F : Finset α, ∀ x ∈ S, ‖truncCompl F x‖ < ε :=
  propext Iff.rfl

@[simp, grind =]
theorem isEquismallAtInfinity_iff (S : Set (lp E p)) :
    IsEquismallAtInfinity S ↔ ∀ ε > 0, ∃ F : Finset α, ∀ x ∈ S, ‖truncCompl F x‖ < ε :=
  Iff.rfl

/-- For `0 < p.toReal`, equismallness at infinity is equivalent to uniform smallness of the
complementary `p.toReal`-power tail series `∑' i : {i // i ∉ F}, ‖x i‖ ^ p.toReal`. -/
theorem isEquismallAtInfinity_rpow_iff (hp : 0 < p.toReal) {S : Set (lp E p)} :
    IsEquismallAtInfinity S ↔
      ∀ ε > 0, ∃ F : Finset α, ∀ x ∈ S, (∑' i : {i : α // i ∉ F}, ‖x i‖ ^ p.toReal) < ε := by
  rw [isEquismallAtInfinity_iff]
  constructor
  · intro hS ε hε
    have hδ : 0 < ε ^ (1 / p.toReal) := Real.rpow_pos_of_pos hε _
    obtain ⟨F, hF⟩ := hS (ε ^ (1 / p.toReal)) hδ
    refine ⟨F, fun x hx ↦ ?_⟩
    rw [← norm_truncCompl_rpow_eq_tsum hp]
    calc
      ‖truncCompl F x‖ ^ p.toReal < (ε ^ (1 / p.toReal)) ^ p.toReal :=
        Real.rpow_lt_rpow (lp.norm_nonneg' _) (hF x hx) hp
      _ = ε := by
        rw [← Real.rpow_mul hε.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  · intro hS ε hε
    obtain ⟨F, hF⟩ := hS (ε ^ p.toReal) (Real.rpow_pos_of_pos hε _)
    refine ⟨F, fun x hx ↦ ?_⟩
    rw [← Real.rpow_lt_rpow_iff (lp.norm_nonneg' _) hε.le hp, norm_truncCompl_rpow_eq_tsum hp]
    exact hF x hx

/-- In `lp E 1`, equismallness at infinity is equivalent to uniform smallness of the tail norm
series `∑' i : {i // i ∉ F}, ‖x i‖`. -/
theorem isEquismallAtInfinity_one_iff {S : Set (lp E 1)} :
    IsEquismallAtInfinity S ↔
      ∀ ε > 0, ∃ F : Finset α, ∀ x ∈ S, (∑' i : {i : α // i ∉ F}, ‖x i‖) < ε := by
  simpa using isEquismallAtInfinity_rpow_iff (p := 1) (by simp) (S := S)

/-- Over `ℕ`, equismallness at infinity can be tested strictly along initial segments
`Finset.range n₀`. -/
theorem isEquismallAtInfinity_nat_iff {G : ℕ → Type*} [∀ n, NormedAddCommGroup (G n)]
    {S : Set (lp G p)} :
    IsEquismallAtInfinity S ↔
      ∀ ε > 0, ∃ n₀ : ℕ, ∀ x ∈ S, ‖truncCompl (Finset.range n₀) x‖ < ε := by
  rw [isEquismallAtInfinity_iff]
  constructor
  · intro hS ε hε
    obtain ⟨F, hF⟩ := hS ε hε
    refine ⟨F.sup id + 1, fun x hx ↦ ?_⟩
    have hsub : F ⊆ Finset.range (F.sup id + 1) := fun n hn ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
    exact (norm_truncCompl_anti hsub x).trans_lt (hF x hx)
  · intro hS ε hε
    obtain ⟨n₀, hn₀⟩ := hS ε hε
    exact ⟨Finset.range n₀, hn₀⟩

/-- In `ℓ¹(ℕ, G)`, equismallness at infinity is equivalent to uniform smallness of the tail series
`∑' n : {n : ℕ // n₀ ≤ n}, ‖x n‖`. -/
theorem isEquismallAtInfinity_nat_one_iff {G : Type*} [NormedAddCommGroup G]
    {S : Set (lp (fun _ : ℕ ↦ G) 1)} :
    IsEquismallAtInfinity S ↔
      ∀ ε > 0, ∃ n₀ : ℕ, ∀ x ∈ S, (∑' n : {n : ℕ // n₀ ≤ n}, ‖x n‖) < ε := by
  simp_rw [isEquismallAtInfinity_nat_iff, norm_truncCompl_range_one_eq_tsum]

/-- In `ℓ¹(ℕ, G)`, equismallness at infinity is equivalent to uniform smallness of the shifted tail
series `∑' k : ℕ, ‖x (n₀ + k)‖`. -/
theorem isEquismallAtInfinity_nat_one_iff_add {G : Type*} [NormedAddCommGroup G]
    {S : Set (lp (fun _ : ℕ ↦ G) 1)} :
    IsEquismallAtInfinity S ↔
      ∀ ε > 0, ∃ n₀ : ℕ, ∀ x ∈ S, (∑' k : ℕ, ‖x (n₀ + k)‖) < ε := by
  simp_rw [isEquismallAtInfinity_nat_iff, norm_truncCompl_range_one_eq_tsum_add]

/-- The empty set is equismall at infinity. -/
theorem isEquismallAtInfinity_empty : IsEquismallAtInfinity (∅ : Set (lp E p)) := by
  simp

/-- Any subset of an equismall-at-infinity set is equismall at infinity. -/
theorem IsEquismallAtInfinity.mono {S T : Set (lp E p)} (hT : IsEquismallAtInfinity T)
    (hST : S ⊆ T) : IsEquismallAtInfinity S :=
  fun ε hε ↦ let ⟨F, hF⟩ := hT ε hε; ⟨F, fun x hx ↦ hF x (hST hx)⟩

/-- The union of two equismall-at-infinity sets is equismall at infinity. -/
theorem IsEquismallAtInfinity.union {S T : Set (lp E p)} (hS : IsEquismallAtInfinity S)
    (hT : IsEquismallAtInfinity T) : IsEquismallAtInfinity (S ∪ T) := by
  classical
  intro ε hε
  obtain ⟨F₁, hF₁⟩ := hS ε hε
  obtain ⟨F₂, hF₂⟩ := hT ε hε
  refine ⟨F₁ ∪ F₂, fun x hx ↦ ?_⟩
  rcases hx with hx | hx
  · exact (norm_truncCompl_anti Finset.subset_union_left x).trans_lt (hF₁ x hx)
  · exact (norm_truncCompl_anti Finset.subset_union_right x).trans_lt (hF₂ x hx)

/-- For `1 ≤ p < ∞`, every singleton in `lp E p` is equismall at infinity. -/
theorem isEquismallAtInfinity_singleton [Fact (1 ≤ p)] (hp : p ≠ ∞) (x : lp E p) :
    IsEquismallAtInfinity ({x} : Set (lp E p)) := by
  intro ε hε
  have hev := (tendsto_norm_truncCompl_atTop hp x).eventually (gt_mem_nhds hε)
  obtain ⟨F, hF⟩ := Filter.eventually_atTop.mp hev
  refine ⟨F, fun y hy ↦ ?_⟩
  rcases Set.mem_singleton_iff.mp hy with rfl
  exact hF F le_rfl

/-- For `1 ≤ p < ∞`, every finite subset of `lp E p` is equismall at infinity. -/
theorem isEquismallAtInfinity_of_finite [Fact (1 ≤ p)] (hp : p ≠ ∞) {S : Set (lp E p)}
    (hS : S.Finite) : IsEquismallAtInfinity S := by
  refine Set.Finite.induction_on S hS isEquismallAtInfinity_empty fun {a s} _ _ ih ↦ ?_
  rw [Set.insert_eq]
  exact (isEquismallAtInfinity_singleton hp a).union ih

/-- For `1 ≤ p ≤ ∞`, the metric closure of an equismall-at-infinity subset is equismall at
infinity. -/
theorem IsEquismallAtInfinity.closure [Fact (1 ≤ p)] {S : Set (lp E p)}
    (hS : IsEquismallAtInfinity S) : IsEquismallAtInfinity (closure S) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  intro ε hε
  obtain ⟨F, hF⟩ := hS (ε / 2) (half_pos hε)
  refine ⟨F, fun y hy ↦ ?_⟩
  obtain ⟨x, hxS, hxy⟩ := Metric.mem_closure_iff.mp hy (ε / 2) (half_pos hε)
  have hdecomp : truncCompl F y = truncCompl F (y - x) + truncCompl F x := by
    rw [← map_add, sub_add_cancel]
  rw [hdecomp]
  calc
    ‖truncCompl F (y - x) + truncCompl F x‖
      ≤ ‖truncCompl F (y - x)‖ + ‖truncCompl F x‖ := norm_add_le _ _
    _ ≤ ‖y - x‖ + ‖truncCompl F x‖ := by gcongr; exact norm_truncCompl_le hp₀ F (y - x)
    _ < ε / 2 + ε / 2 := add_lt_add (by simpa [dist_eq_norm] using hxy) (hF x hxS)
    _ = ε := add_halves ε

end Equismall

/-! ### Precompactness and Compactness Characterizations -/

section Compactness

variable {α : Type*} {E : α → Type*} [∀ i, NormedAddCommGroup (E i)] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Every totally bounded subset of `lp E p` (`1 ≤ p < ∞`) is equismall at infinity. -/
theorem isEquismallAtInfinity_of_totallyBounded (hp : p ≠ ∞) {S : Set (lp E p)}
    (hS : TotallyBounded S) : IsEquismallAtInfinity S := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  intro ε hε
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hS (ε / 2) (half_pos hε)
  obtain ⟨F, hF⟩ := (isEquismallAtInfinity_of_finite hp ht_fin) (ε / 2) (half_pos hε)
  refine ⟨F, fun x hx ↦ ?_⟩
  obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.mp (ht_cov hx)
  have hdecomp : truncCompl F x = truncCompl F (x - y) + truncCompl F y := by
    rw [← map_add, sub_add_cancel]
  rw [hdecomp]
  calc
    ‖truncCompl F (x - y) + truncCompl F y‖
      ≤ ‖truncCompl F (x - y)‖ + ‖truncCompl F y‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ + ‖truncCompl F y‖ := by gcongr; exact norm_truncCompl_le hp₀ F (x - y)
    _ < ε / 2 + ε / 2 := add_lt_add (by simpa [dist_eq_norm] using hxy) (hF y hyt)
    _ = ε := add_halves ε

/-- Every compact subset of `lp E p` (`1 ≤ p < ∞`) is equismall at infinity. -/
theorem isEquismallAtInfinity_of_isCompact (hp : p ≠ ∞) {S : Set (lp E p)} (hS : IsCompact S) :
    IsEquismallAtInfinity S :=
  isEquismallAtInfinity_of_totallyBounded hp hS.totallyBounded

private lemma totallyBounded_image_add {A B : Set (lp E p)} (hA : TotallyBounded A)
    (hB : TotallyBounded B) :
    TotallyBounded ((fun q : lp E p × lp E p ↦ q.1 + q.2) '' (A ×ˢ B)) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨t₁, ht₁_fin, ht₁_cov⟩ := Metric.totallyBounded_iff.mp hA (ε / 2) (half_pos hε)
  obtain ⟨t₂, ht₂_fin, ht₂_cov⟩ := Metric.totallyBounded_iff.mp hB (ε / 2) (half_pos hε)
  refine ⟨(fun q : lp E p × lp E p ↦ q.1 + q.2) '' (t₁ ×ˢ t₂),
    (ht₁_fin.prod ht₂_fin).image _, ?_⟩
  rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
  obtain ⟨u, hu, hau⟩ := Set.mem_iUnion₂.mp (ht₁_cov ha)
  obtain ⟨v, hv, hbv⟩ := Set.mem_iUnion₂.mp (ht₂_cov hb)
  refine Set.mem_iUnion₂.mpr ⟨u + v, ⟨(u, v), ⟨hu, hv⟩, rfl⟩, ?_⟩
  rw [Metric.mem_ball] at hau hbv ⊢
  calc
    dist (a + b) (u + v) = ‖(a - u) + (b - v)‖ := by rw [dist_eq_norm, add_sub_add_comm]
    _ ≤ ‖a - u‖ + ‖b - v‖ := norm_add_le _ _
    _ = dist a u + dist b v := by simp [dist_eq_norm]
    _ < ε / 2 + ε / 2 := add_lt_add hau hbv
    _ = ε := add_halves ε

private lemma totallyBounded_image_trunc {S : Set (lp E p)}
    (hcoord : ∀ i : α, TotallyBounded ((fun x : lp E p ↦ x i) '' S)) (F : Finset α) :
    TotallyBounded (lp.trunc F '' S) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine (totallyBounded_singleton (0 : lp E p)).subset ?_
    rintro _ ⟨x, -, rfl⟩
    simp
  | @insert a F' ha ih =>
    have hsingle : TotallyBounded ((fun x : lp E p ↦ lp.single p a (x a)) '' S) := by
      have heq : (fun x : lp E p ↦ lp.single p a (x a)) '' S =
          lp.single p a '' ((fun x : lp E p ↦ x a) '' S) :=
        (Set.image_image (lp.single p a) (fun x : lp E p ↦ x a) S).symm
      rw [heq]
      exact (hcoord a).image (lp.isometry_single a).uniformContinuous
    refine (totallyBounded_image_add hsingle ih).subset ?_
    rintro _ ⟨x, hxS, rfl⟩
    refine ⟨(lp.single p a (x a), lp.trunc F' x), ⟨⟨x, hxS, rfl⟩, ⟨x, hxS, rfl⟩⟩, ?_⟩
    simp [trunc_eq_sum_single, Finset.sum_insert ha]

/-- Coordinatewise total boundedness together with equismallness at infinity implies total
boundedness in `lp E p` (`1 ≤ p ≤ ∞`). -/
theorem totallyBounded_of_forall_eval_of_isEquismallAtInfinity {S : Set (lp E p)}
    (hcoord : ∀ i : α, TotallyBounded ((fun x : lp E p ↦ x i) '' S))
    (hequi : IsEquismallAtInfinity S) : TotallyBounded S := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨F, hF⟩ := hequi (ε / 2) (half_pos hε)
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp (totallyBounded_image_trunc hcoord F) (ε / 2) (half_pos hε)
  refine ⟨t, ht_fin, fun x hxS ↦ ?_⟩
  have hx_mem : lp.trunc F x ∈ lp.trunc F '' S := ⟨x, hxS, rfl⟩
  obtain ⟨y, hyt, hdist⟩ := Set.mem_iUnion₂.mp (ht_cov hx_mem)
  refine Set.mem_iUnion₂.mpr ⟨y, hyt, ?_⟩
  rw [Metric.mem_ball] at hdist ⊢
  calc
    dist x y ≤ dist x (lp.trunc F x) + dist (lp.trunc F x) y := dist_triangle _ _ _
    _ = ‖truncCompl F x‖ + dist (lp.trunc F x) y := by
      rw [dist_eq_norm, ← truncCompl_eq_sub_trunc]
    _ < ε / 2 + ε / 2 := add_lt_add (hF x hxS) hdist
    _ = ε := add_halves ε

/-- **Discrete Kolmogorov–Riesz Precompactness Theorem (general normed fibers)**: for `1 ≤ p < ∞`,
a subset `S ⊆ lp E p` is totally bounded if and only if each coordinate projection `(· i) '' S` is
totally bounded in `E i` and `S` is equismall at infinity. -/
theorem totallyBounded_iff_forall_eval_and_isEquismallAtInfinity (hp : p ≠ ∞)
    {S : Set (lp E p)} :
    TotallyBounded S ↔
      (∀ i : α, TotallyBounded ((fun x : lp E p ↦ x i) '' S)) ∧ IsEquismallAtInfinity S := by
  refine ⟨fun hS ↦ ⟨fun i ↦ hS.image (lp.lipschitzWith_one_eval p i).uniformContinuous,
    isEquismallAtInfinity_of_totallyBounded hp hS⟩,
    fun ⟨hcoord, hequi⟩ ↦ totallyBounded_of_forall_eval_of_isEquismallAtInfinity hcoord hequi⟩

/-- **Discrete Kolmogorov–Riesz Compactness Theorem (general Banach fibers)**: for `1 ≤ p < ∞` and
complete spaces `E i`, a subset `S ⊆ lp E p` is compact if and only if it is closed, each
coordinate projection `(· i) '' S` is totally bounded in `E i`, and `S` is equismall at
infinity. -/
theorem isCompact_iff_isClosed_and_forall_eval_and_isEquismallAtInfinity
    [∀ i, CompleteSpace (E i)] (hp : p ≠ ∞) {S : Set (lp E p)} :
    IsCompact S ↔
      IsClosed S ∧ (∀ i : α, TotallyBounded ((fun x : lp E p ↦ x i) '' S)) ∧
        IsEquismallAtInfinity S := by
  rw [isCompact_iff_totallyBounded_isComplete,
    totallyBounded_iff_forall_eval_and_isEquismallAtInfinity hp]
  refine ⟨fun ⟨⟨hc, he⟩, hcomp⟩ ↦ ⟨hcomp.isClosed, hc, he⟩,
    fun ⟨hcl, hc, he⟩ ↦ ⟨⟨hc, he⟩, hcl.isComplete⟩⟩

/-- **Precompactness in `lp E p` with proper fibers**: for `1 ≤ p < ∞` and proper metric fibers
`E i`, a subset `S ⊆ lp E p` is totally bounded if and only if it is metrically bounded and
equismall at infinity. -/
theorem totallyBounded_iff_isBounded_and_isEquismallAtInfinity [∀ i, ProperSpace (E i)]
    (hp : p ≠ ∞) {S : Set (lp E p)} :
    TotallyBounded S ↔ Bornology.IsBounded S ∧ IsEquismallAtInfinity S := by
  rw [totallyBounded_iff_forall_eval_and_isEquismallAtInfinity hp]
  constructor
  · intro ⟨hcoord, hequi⟩
    exact ⟨(totallyBounded_of_forall_eval_of_isEquismallAtInfinity hcoord hequi).isBounded, hequi⟩
  · rintro ⟨hbdd, hequi⟩
    refine ⟨fun i ↦ ?_, hequi⟩
    have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
    refine (isCompact_closedBall (0 : E i) R).totallyBounded.subset ?_
    rintro _ ⟨x, hxS, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (lp.norm_apply_le_norm hp₀ x i).trans (hR x hxS)

/-- **Compactness in `lp E p` with proper fibers**: for `1 ≤ p < ∞` and proper metric fibers `E i`,
a subset `S ⊆ lp E p` is compact if and only if it is bounded, closed, and equismall at
infinity. -/
theorem isCompact_iff_isBounded_and_isClosed_and_isEquismallAtInfinity [∀ i, ProperSpace (E i)]
    (hp : p ≠ ∞) {S : Set (lp E p)} :
    IsCompact S ↔ Bornology.IsBounded S ∧ IsClosed S ∧ IsEquismallAtInfinity S := by
  rw [isCompact_iff_totallyBounded_isComplete,
    totallyBounded_iff_isBounded_and_isEquismallAtInfinity hp]
  refine ⟨fun ⟨⟨hb, he⟩, hc⟩ ↦ ⟨hb, hc.isClosed, he⟩,
    fun ⟨hb, hcl, he⟩ ↦ ⟨⟨hb, he⟩, hcl.isComplete⟩⟩

/-- Reordered equivalence: for `1 ≤ p < ∞` and proper metric fibers `E i`, `S ⊆ lp E p` is compact
if and only if it is closed, bounded, and equismall at infinity. -/
theorem isCompact_iff_isClosed_and_isBounded_and_isEquismallAtInfinity [∀ i, ProperSpace (E i)]
    (hp : p ≠ ∞) {S : Set (lp E p)} :
    IsCompact S ↔ IsClosed S ∧ Bornology.IsBounded S ∧ IsEquismallAtInfinity S := by
  rw [isCompact_iff_isBounded_and_isClosed_and_isEquismallAtInfinity hp]
  tauto

/-- **Compactness in `lp E 1` with proper fibers**: a subset `S ⊆ lp E 1` is compact if and only if
it is bounded, closed, and its complementary tail series `∑' i : {i // i ∉ F}, ‖x i‖` vanish
uniformly across `S`. -/
theorem isCompact_one_iff [∀ i, ProperSpace (E i)] {S : Set (lp E 1)} :
    IsCompact S ↔
      Bornology.IsBounded S ∧ IsClosed S ∧
        ∀ ε > 0, ∃ F : Finset α, ∀ x ∈ S, (∑' i : {i : α // i ∉ F}, ‖x i‖) < ε := by
  rw [isCompact_iff_isBounded_and_isClosed_and_isEquismallAtInfinity (p := 1) (by simp),
    isEquismallAtInfinity_one_iff]

/-- **Compactness in `ℓ¹(ℕ, G)` with proper fiber `G`**: a subset `S ⊆ lp (fun _ : ℕ ↦ G) 1` is
compact if and only if it is bounded, closed, and for every `ε > 0` there exists `n₀ : ℕ` such that
`∑' n : {n : ℕ // n₀ ≤ n}, ‖x n‖ < ε` for all `x ∈ S`. -/
theorem isCompact_nat_one_iff {G : Type*} [NormedAddCommGroup G] [ProperSpace G]
    {S : Set (lp (fun _ : ℕ ↦ G) 1)} :
    IsCompact S ↔
      Bornology.IsBounded S ∧ IsClosed S ∧
        ∀ ε > 0, ∃ n₀ : ℕ, ∀ x ∈ S, (∑' n : {n : ℕ // n₀ ≤ n}, ‖x n‖) < ε := by
  rw [isCompact_iff_isBounded_and_isClosed_and_isEquismallAtInfinity (p := 1) (by simp),
    isEquismallAtInfinity_nat_one_iff]

end Compactness

/-! ### Coercive Weighted Moment Tightness Criterion -/

section WeightedMoment

variable {α : Type*} {E : α → Type*} [∀ i, NormedAddCommGroup (E i)]

/-- **Weighted moment criterion for equismallness at infinity (`0 < p.toReal`)**: if `w : α → ℝ` is
nonnegative and tends to `∞` along the cofinite filter, and `∑' i, ‖x i‖ ^ p.toReal * w i ≤ C`
uniformly across `x ∈ S`, then `S` is equismall at infinity in `lp E p`. -/
theorem isEquismallAtInfinity_of_tsum_rpow_mul_le {p : ℝ≥0∞} (hp : 0 < p.toReal)
    {w : α → ℝ} (hw_nonneg : ∀ i, 0 ≤ w i) (hw_top : Tendsto w cofinite atTop)
    {C : ℝ} {S : Set (lp E p)}
    (hC : ∀ x ∈ S, Summable (fun i ↦ ‖x i‖ ^ p.toReal * w i) ∧
      (∑' i, ‖x i‖ ^ p.toReal * w i) ≤ C) :
    IsEquismallAtInfinity S := by
  rw [isEquismallAtInfinity_rpow_iff hp]
  intro ε hε
  let M : ℝ := max C 0 / (ε / 2) + 1
  have hM : 0 < M := by positivity
  have hfin : {i : α | ¬ M ≤ w i}.Finite :=
    Filter.eventually_cofinite.mp (hw_top.eventually (Filter.eventually_ge_atTop M))
  refine ⟨hfin.toFinset, fun x hxS ↦ ?_⟩
  obtain ⟨hsum, hle⟩ := hC x hxS
  have hsub : Summable (fun i : {i : α // i ∉ hfin.toFinset} ↦ ‖x i.1‖ ^ p.toReal * w i.1) :=
    hsum.subtype _
  have hpoint : ∀ i : {i : α // i ∉ hfin.toFinset},
      ‖x i.1‖ ^ p.toReal ≤ (‖x i.1‖ ^ p.toReal * w i.1) / M := by
    intro ⟨i, hi⟩
    have hMi : M ≤ w i := by
      by_contra hnot
      exact hi (hfin.mem_toFinset.mpr hnot)
    rw [le_div_iff₀ hM]
    exact mul_le_mul_of_nonneg_left hMi (Real.rpow_nonneg (norm_nonneg _) _)
  have hsum_tail : Summable (fun i : {i : α // i ∉ hfin.toFinset} ↦ ‖x i.1‖ ^ p.toReal) :=
    ((lp.memℓp x).summable hp).subtype _
  calc
    (∑' i : {i : α // i ∉ hfin.toFinset}, ‖x i.1‖ ^ p.toReal)
      ≤ ∑' i : {i : α // i ∉ hfin.toFinset}, (‖x i.1‖ ^ p.toReal * w i.1) / M :=
        hsum_tail.tsum_le_tsum hpoint (hsub.div_const M)
    _ = (∑' i : {i : α // i ∉ hfin.toFinset}, ‖x i.1‖ ^ p.toReal * w i.1) / M := tsum_div_const
    _ ≤ (∑' i : α, ‖x i‖ ^ p.toReal * w i) / M := by
      gcongr
      have htsum_sub :=
        tsum_subtype ((hfin.toFinset : Set α)ᶜ) (fun i : α ↦ ‖x i‖ ^ p.toReal * w i)
      change (∑' i : {i : α // i ∉ hfin.toFinset}, ‖x i.1‖ ^ p.toReal * w i.1) = _ at htsum_sub
      rw [htsum_sub]
      refine Summable.tsum_le_tsum (fun i ↦ ?_) (hsum.indicator _) hsum
      rcases Set.indicator_eq_zero_or_self ((hfin.toFinset : Set α)ᶜ)
        (fun j : α ↦ ‖x j‖ ^ p.toReal * w j) i with h | h <;> rw [h]
      exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hw_nonneg i)
    _ ≤ max C 0 / M := by gcongr; exact hle.trans (le_max_left C 0)
    _ < ε := by
      rw [div_lt_iff₀ hM]
      have hM_def : (M - 1) * (ε / 2) = max C 0 := by
        dsimp [M]
        rw [add_sub_cancel_right, div_mul_cancel₀ _ (half_pos hε).ne']
      nlinarith

/-- **Weighted moment criterion for equismallness at infinity in `lp E 1`**: if `w : α → ℝ` is
nonnegative and tends to `∞` along the cofinite filter, and `∑' i, ‖x i‖ * w i ≤ C` uniformly
across `x ∈ S`, then `S` is equismall at infinity in `lp E 1`. -/
theorem isEquismallAtInfinity_of_tsum_norm_mul_le {w : α → ℝ} (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_top : Tendsto w cofinite atTop) {C : ℝ} {S : Set (lp E 1)}
    (hC : ∀ x ∈ S, Summable (fun i ↦ ‖x i‖ * w i) ∧ (∑' i, ‖x i‖ * w i) ≤ C) :
    IsEquismallAtInfinity S := by
  refine isEquismallAtInfinity_of_tsum_rpow_mul_le (p := 1) (C := C) (by simp)
    hw_nonneg hw_top ?_
  simpa using hC

/-- **Compactness in `lp E 1` from closedness, boundedness, and a coercive weighted moment**: if
`E i` are proper spaces, `w : α → ℝ` is nonnegative with `Tendsto w cofinite atTop`, and `S` is
closed, bounded, and satisfies a uniform moment bound `∑' i, ‖x i‖ * w i ≤ C`, then `S` is
compact. -/
theorem isCompact_of_isClosed_of_isBounded_of_tsum_norm_mul_le [∀ i, ProperSpace (E i)]
    {w : α → ℝ} (hw_nonneg : ∀ i, 0 ≤ w i) (hw_top : Tendsto w cofinite atTop)
    {C : ℝ} {S : Set (lp E 1)} (hcl : IsClosed S) (hbdd : Bornology.IsBounded S)
    (hC : ∀ x ∈ S, Summable (fun i ↦ ‖x i‖ * w i) ∧ (∑' i, ‖x i‖ * w i) ≤ C) :
    IsCompact S :=
  (isCompact_iff_isClosed_and_isBounded_and_isEquismallAtInfinity (p := 1) (by simp)).mpr
    ⟨hcl, hbdd, isEquismallAtInfinity_of_tsum_norm_mul_le hw_nonneg hw_top hC⟩

end WeightedMoment

/-! ### Concrete Witnesses and Sharpness -/

section Witnesses

/-- The first-moment probability simplex in `ℓ¹(ℕ, ℝ)` with moment bound `C`: nonnegative sequences
summing to `1` whose weighted series `∑' n, x n * n` is summable and bounded by `C`. -/
def momentSimplex (C : ℝ) : Set (lp (fun _ : ℕ ↦ ℝ) 1) :=
  {x | (∀ n, 0 ≤ x n) ∧ (∑' n, x n) = 1 ∧
    Summable (fun n : ℕ ↦ x n * (n : ℝ)) ∧ (∑' n : ℕ, x n * (n : ℝ)) ≤ C}

theorem momentSimplex_def (C : ℝ) :
    momentSimplex C =
      {x : lp (fun _ : ℕ ↦ ℝ) 1 | (∀ n, 0 ≤ x n) ∧ (∑' n, x n) = 1 ∧
        Summable (fun n : ℕ ↦ x n * (n : ℝ)) ∧ (∑' n : ℕ, x n * (n : ℝ)) ≤ C} := by
  ext x
  rfl

@[simp, grind =]
theorem mem_momentSimplex_iff {C : ℝ} {x : lp (fun _ : ℕ ↦ ℝ) 1} :
    x ∈ momentSimplex C ↔
      (∀ n, 0 ≤ x n) ∧ (∑' n, x n) = 1 ∧
        Summable (fun n : ℕ ↦ x n * (n : ℝ)) ∧ (∑' n : ℕ, x n * (n : ℝ)) ≤ C :=
  Iff.rfl

/-- Every element of `lp.momentSimplex C` lies in the closed unit sphere, so `lp.momentSimplex C`
is metrically bounded. -/
theorem isBounded_momentSimplex (C : ℝ) : Bornology.IsBounded (momentSimplex C) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨1, fun x hx ↦ ?_⟩
  obtain ⟨hnonneg, hsum1, -, -⟩ := hx
  have hnorm : ‖x‖ = ∑' n : ℕ, x n := by
    rw [← (lp.hasSum_norm_one x).tsum_eq]
    refine tsum_congr fun n ↦ Real.norm_of_nonneg (hnonneg n)
  exact (hnorm.trans hsum1).le

private lemma continuous_sum_moment (s : Finset ℕ) :
    Continuous (fun x : lp (fun _ : ℕ ↦ ℝ) 1 ↦ ∑ n ∈ s, x n * (n : ℝ)) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact ((lp.lipschitzWith_one_eval 1 a).continuous.mul continuous_const).add ih

/-- The moment-constrained probability simplex `lp.momentSimplex C` is norm-closed in
`ℓ¹(ℕ, ℝ)`. -/
theorem isClosed_momentSimplex (C : ℝ) : IsClosed (momentSimplex C) := by
  have heq : momentSimplex C =
      (⋂ n : ℕ, {x : lp (fun _ : ℕ ↦ ℝ) 1 | 0 ≤ x n}) ∩
      {x : lp (fun _ : ℕ ↦ ℝ) 1 | ‖x‖ = 1} ∩
      (⋂ s : Finset ℕ, {x : lp (fun _ : ℕ ↦ ℝ) 1 | ∑ n ∈ s, x n * (n : ℝ) ≤ C}) := by
    ext x
    simp only [mem_momentSimplex_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hnonneg, hsum1, hsum_w, hle_C⟩
      have hnorm : ‖x‖ = ∑' n : ℕ, x n := by
        rw [← (lp.hasSum_norm_one x).tsum_eq]
        exact tsum_congr fun n ↦ Real.norm_of_nonneg (hnonneg n)
      refine ⟨⟨hnonneg, hnorm.trans hsum1⟩, fun s ↦ ?_⟩
      exact (hsum_w.sum_le_tsum s fun n _ ↦ mul_nonneg (hnonneg n) (Nat.cast_nonneg n)).trans hle_C
    · rintro ⟨⟨hnonneg, hnorm1⟩, hfin⟩
      have hnorm : ∑' n : ℕ, x n = ‖x‖ := by
        rw [← (lp.hasSum_norm_one x).tsum_eq]
        exact tsum_congr fun n ↦ (Real.norm_of_nonneg (hnonneg n)).symm
      have hterm : ∀ n : ℕ, 0 ≤ x n * (n : ℝ) := fun n ↦ mul_nonneg (hnonneg n) (Nat.cast_nonneg n)
      have hsum_w : Summable (fun n : ℕ ↦ x n * (n : ℝ)) := summable_of_sum_le hterm hfin
      exact ⟨hnonneg, hnorm.trans hnorm1, hsum_w, hsum_w.tsum_le_of_sum_le hfin⟩
  rw [heq]
  refine ((isClosed_iInter fun n ↦ ?_).inter ?_).inter (isClosed_iInter fun s ↦ ?_)
  · exact isClosed_le continuous_const (lp.lipschitzWith_one_eval 1 n).continuous
  · exact isClosed_eq continuous_norm continuous_const
  · exact isClosed_le (continuous_sum_moment s) continuous_const

/-- The moment-constrained probability simplex `lp.momentSimplex C` is equismall at infinity. -/
theorem isEquismallAtInfinity_momentSimplex (C : ℝ) :
    IsEquismallAtInfinity (momentSimplex C) := by
  refine isEquismallAtInfinity_of_tsum_norm_mul_le (w := fun n : ℕ ↦ (n : ℝ)) (C := C)
    (fun n ↦ Nat.cast_nonneg n) (Nat.cofinite_eq_atTop ▸ tendsto_natCast_atTop_atTop) ?_
  intro x hx
  obtain ⟨hnonneg, -, hsum_w, hle_C⟩ := hx
  have heq : (fun n : ℕ ↦ ‖x n‖ * (n : ℝ)) = fun n : ℕ ↦ x n * (n : ℝ) := by
    ext n
    rw [Real.norm_of_nonneg (hnonneg n)]
  rw [heq]
  exact ⟨hsum_w, hle_C⟩

/-- **Positive compactness witness**: for every `C : ℝ`, the moment-constrained probability simplex
`lp.momentSimplex C` is compact in `ℓ¹(ℕ, ℝ)`. -/
theorem isCompact_momentSimplex (C : ℝ) : IsCompact (momentSimplex C) :=
  (isCompact_iff_isBounded_and_isClosed_and_isEquismallAtInfinity (p := 1) (by simp)).mpr
    ⟨isBounded_momentSimplex C, isClosed_momentSimplex C, isEquismallAtInfinity_momentSimplex C⟩

private lemma single_zero_mem_momentSimplex {C : ℝ} (hC : 0 ≤ C) :
    lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 1 ∈ momentSimplex C := by
  rw [mem_momentSimplex_iff]
  refine ⟨fun n ↦ ?_, ?_, ?_, ?_⟩
  · by_cases hn : n = 0 <;> simp [hn]
  · rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [hn]
  · refine summable_of_ne_finset_zero (s := ∅) fun n _ ↦ ?_
    by_cases hn : n = 0 <;> simp [hn]
  · rw [tsum_eq_single 0 (fun n hn ↦ by simp [hn])]
    simpa using hC

/-- For `0 ≤ C`, `lp.momentSimplex C` is nonempty (containing `lp.single 1 0 1`). -/
theorem nonempty_momentSimplex {C : ℝ} (hC : 0 ≤ C) : (momentSimplex C).Nonempty :=
  ⟨lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 1, single_zero_mem_momentSimplex hC⟩

/-- For `1 ≤ C`, `lp.momentSimplex C` contains at least two distinct elements
(`lp.single 1 0 1` and `lp.single 1 1 1`). -/
theorem nontrivial_momentSimplex {C : ℝ} (hC : 1 ≤ C) : (momentSimplex C).Nontrivial := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 1
  let e₁ : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single (E := fun _ : ℕ ↦ ℝ) 1 1 1
  refine ⟨e₀, single_zero_mem_momentSimplex (zero_le_one.trans hC), e₁, ?_, ?_⟩
  · rw [mem_momentSimplex_iff]
    refine ⟨fun n ↦ by by_cases hn : n = 1 <;> simp [e₁, hn],
      by rw [tsum_eq_single 1 (fun n hn ↦ by simp [e₁, hn])]; simp [e₁],
      summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
        simp only [Finset.mem_singleton] at hn; simp [e₁, hn], ?_⟩
    rw [tsum_eq_single 1 (fun n hn ↦ by simp [e₁, hn])]
    simpa [e₁] using hC
  · intro heq
    have h0 := congr_arg (fun z : lp (fun _ : ℕ ↦ ℝ) 1 ↦ z 0) heq
    simp [e₀, e₁] at h0

/-- The range of the standard unit coordinate vectors `lp.single p n 1` in `ℓ^p(ℕ, ℝ)` (`1 ≤ p`) is
metrically bounded. -/
theorem isBounded_range_single_one {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Bornology.IsBounded (Set.range fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) p n 1) := by
  have hp : 0 < p := zero_lt_one.trans_le Fact.out
  refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  simp [lp.norm_single hp]

private lemma one_le_dist_single_of_ne {p : ℝ≥0∞} [Fact (1 ≤ p)] {m n : ℕ} (hmn : m ≠ n) :
    1 ≤ dist (lp.single (E := fun _ : ℕ ↦ ℝ) p m 1)
      (lp.single (E := fun _ : ℕ ↦ ℝ) p n 1) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [dist_eq_norm]
  have heval := lp.norm_apply_le_norm hp₀
    (lp.single (E := fun _ : ℕ ↦ ℝ) p m 1 - lp.single (E := fun _ : ℕ ↦ ℝ) p n 1) m
  rw [lp.coeFn_sub, Pi.sub_apply, lp.single_apply_self, lp.single_apply_ne p n 1 hmn,
    sub_zero, norm_one] at heval
  exact heval

/-- The range of the standard unit coordinate vectors `lp.single p n 1` in `ℓ^p(ℕ, ℝ)` (`1 ≤ p`) is
norm-closed. -/
theorem isClosed_range_single_one {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    IsClosed (Set.range fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) p n 1) := by
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) p := fun n ↦ lp.single (E := fun _ : ℕ ↦ ℝ) p n 1
  rw [← closure_subset_iff_isClosed]
  intro y hy
  obtain ⟨x₁, ⟨n, rfl⟩, hx₁⟩ := Metric.mem_closure_iff.mp hy (1 / 2) (by norm_num)
  by_cases hyn : y = e n
  · exact hyn ▸ ⟨n, rfl⟩
  · have hpos : 0 < min (dist y (e n)) (1 / 2) :=
      lt_min (dist_pos.mpr hyn) (by norm_num)
    obtain ⟨x₂, ⟨m, rfl⟩, hx₂⟩ := Metric.mem_closure_iff.mp hy _ hpos
    have hmn : m ≠ n := by
      rintro rfl
      exact lt_irrefl _ (hx₂.trans_le (min_le_left _ _))
    have hdist_ge : 1 ≤ dist (e m) (e n) := one_le_dist_single_of_ne hmn
    have hdist_lt : dist (e m) (e n) < 1 := by
      calc
        dist (e m) (e n) ≤ dist (e m) y + dist y (e n) := dist_triangle _ _ _
        _ = dist y (e m) + dist y (e n) := by rw [dist_comm _ y]
        _ < 1 / 2 + 1 / 2 := add_lt_add (hx₂.trans_le (min_le_right _ _)) hx₁
        _ = 1 := by norm_num
    linarith

/-- **Negative sharpness witness**: for `1 ≤ p ≤ ∞`, the unit coordinate basis
`Set.range (fun n : ℕ ↦ lp.single p n 1)` in `ℓ^p(ℕ, ℝ)` is not equismall at infinity. -/
theorem not_isEquismallAtInfinity_range_single_one {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ¬ IsEquismallAtInfinity (Set.range fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) p n 1) := by
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) p := fun n ↦ lp.single (E := fun _ : ℕ ↦ ℝ) p n 1
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [isEquismallAtInfinity_iff]
  push Not
  refine ⟨1 / 2, by norm_num, fun F ↦ ?_⟩
  let n : ℕ := F.sup id + 1
  have hn : n ∉ F := fun h ↦
    Nat.lt_irrefl _ (Nat.lt_succ_of_le (Finset.le_sup (f := id) h))
  refine ⟨e n, ⟨n, rfl⟩, ?_⟩
  have heval := lp.norm_apply_le_norm hp₀ (truncCompl F (e n)) n
  rw [truncCompl_apply_of_notMem _ hn] at heval
  simp only [e, lp.single_apply_self, norm_one] at heval
  linarith

/-- **Negative compactness witness**: for `1 ≤ p ≤ ∞`, the closed and bounded unit coordinate basis
`Set.range (fun n : ℕ ↦ lp.single p n 1)` in `ℓ^p(ℕ, ℝ)` is not compact. -/
theorem not_isCompact_range_single_one {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ¬ IsCompact (Set.range fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) p n 1) := by
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) p := fun n ↦ lp.single (E := fun _ : ℕ ↦ ℝ) p n 1
  intro hcomp
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp hcomp.totallyBounded (1 / 2) (by norm_num)
  have hsub : ∀ n : ℕ, ∃ y ∈ t, dist (e n) y < 1 / 2 := by
    intro n
    have hmem : e n ∈ Set.range e := ⟨n, rfl⟩
    obtain ⟨y, hyt, hyb⟩ := Set.mem_iUnion₂.mp (ht_cov hmem)
    exact ⟨y, hyt, Metric.mem_ball.mp hyb⟩
  choose f hf_mem hf_dist using hsub
  have hinj : Function.Injective f := by
    intro m n hmn
    by_contra hne
    have hdist_ge : 1 ≤ dist (e m) (e n) := one_le_dist_single_of_ne hne
    have hdist_lt : dist (e m) (e n) < 1 := by
      calc
        dist (e m) (e n) ≤ dist (e m) (f m) + dist (f m) (e n) := dist_triangle _ _ _
        _ = dist (e m) (f m) + dist (e n) (f n) := by rw [hmn, dist_comm (f n)]
        _ < 1 / 2 + 1 / 2 := add_lt_add (hf_dist m) (hf_dist n)
        _ = 1 := by norm_num
    linarith
  have hrange_fin : (Set.range f).Finite := ht_fin.subset (by rintro _ ⟨n, rfl⟩; exact hf_mem n)
  have huniv_fin : (Set.univ : Set ℕ).Finite := by
    have hpre : f ⁻¹' Set.range f = Set.univ := Set.eq_univ_of_forall fun n ↦ ⟨n, rfl⟩
    rw [← hpre]
    exact hrange_fin.preimage hinj.injOn
  exact Set.infinite_univ.not_finite huniv_fin

/-- **Exponent-sharpness witness at `p = ∞`**: the compact singleton `{(1 : lp (fun _ : ℕ ↦ ℝ) ∞)}`
in `ℓ^∞(ℕ, ℝ)` is not equismall at infinity, showing that `p ≠ ∞` cannot be omitted in
`lp.isEquismallAtInfinity_of_isCompact`. -/
theorem not_isEquismallAtInfinity_singleton_one_infty :
    ¬ IsEquismallAtInfinity ({(1 : lp (fun _ : ℕ ↦ ℝ) ∞)} : Set (lp (fun _ : ℕ ↦ ℝ) ∞)) := by
  rw [isEquismallAtInfinity_iff]
  push Not
  refine ⟨1 / 2, by norm_num, fun F ↦ ⟨1, rfl, ?_⟩⟩
  let n : ℕ := F.sup id + 1
  have hn : n ∉ F := fun h ↦
    Nat.lt_irrefl _ (Nat.lt_succ_of_le (Finset.le_sup (f := id) h))
  have heval := lp.norm_apply_le_norm ENNReal.top_ne_zero
    (truncCompl F (1 : lp (fun _ : ℕ ↦ ℝ) ∞)) n
  rw [truncCompl_apply_of_notMem _ hn] at heval
  have hone : ((1 : lp (fun _ : ℕ ↦ ℝ) ∞) n) = 1 := rfl
  rw [hone, norm_one] at heval
  linarith

end Witnesses

end lp
