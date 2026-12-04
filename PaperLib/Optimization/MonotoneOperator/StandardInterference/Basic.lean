module

public import PaperLib.Optimization.GeometricProgramming.Basic
public import PaperLib.Optimization.MonotoneOperator.StandardInterference
public import PaperLib.Topology.MetricSpace.ThompsonCone
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.OrderClosed

/-!
# Standard Interference Extensions and Thompson-Metric Fixed-Point Theory

Reusable extensions to `PaperLib.Optimization.MonotoneOperator.StandardInterference` on
finite-dimensional orthants and Thompson's part-metric contraction and convergence theory,
formalized in Lean with standard Lean axioms:

1. **Orthants and Logarithmic Coordinates**:
   - `PaperLib.Optimization.nonnegOrthant` and `Optimization.positiveOrthant`: the closed
     nonnegative orthant `{p | ∀ i, 0 ≤ p i}` and open strictly positive orthant
     `{p | ∀ i, 0 < p i}` in `ι → ℝ`, together with convexity and membership API.
   - `Optimization.coordExp` and `Optimization.coordLog`: coordinatewise exponential and natural
     logarithm maps giving the order-isomorphic bijection between `ι → ℝ` and `positiveOrthant ι`.
2. **Monotonicity/Scalability Equivalence, Concavity Criterion, and Positive Restriction**:
   - `PaperLib.Optimization.IsStandardInterference.of_mono_scalable` and
     `PaperLib.Optimization.isStandardInterference_iff_mono_scalable`: monotonicity and strict
     scalability on `nonnegOrthant ι` automatically imply strict positivity `0 < I p i` (hence
     upstream `Optimization.IsStandardInterference`).
   - `PaperLib.Optimization.IsPosStandardInterference`: restriction of standard interference axioms
     to `positiveOrthant ι`, with
     `PaperLib.Optimization.IsStandardInterference.toIsPosStandardInterference`.
   - `PaperLib.Optimization.IsStandardInterference.zero_pos` and
     `PaperLib.Optimization.IsStandardInterference.of_pos_of_concaveOn`: origin positivity and
     automatic monotonicity/scalability for coordinatewise concave positive maps on
     `nonnegOrthant ι`.
   - `PaperLib.Optimization.IsPosStandardInterference.smul_le_of_one_le`,
     `PaperLib.Optimization.IsPosStandardInterference.le_smul_of_le_one`,
     `PaperLib.Optimization.IsStandardInterference.le_smul_of_le_one`,
     `PaperLib.Optimization.IsPosStandardInterference.abs_sub_le_of_abs_sub_le`, and
     `PaperLib.Optimization.IsPosStandardInterference.continuousAt`: subhomogeneity, quantitative
     local Lipschitz bounds, and automatic continuity on `positiveOrthant ι` for finite `ι`.
3. **Thompson Part-Metric Contraction and Bundled Yates Fixed-Point Theorem**:
   - Using the canonical Thompson part metric `Metric.thompsonDist` from
     `PaperLib.Topology.MetricSpace.ThompsonCone`, strict contraction
     `Metric.thompsonDist (I p) (I q) < Metric.thompsonDist p q` for `p ≠ q` and nonexpansiveness
     for positive and standard interference functions.
   - `PaperLib.Optimization.IsPosStandardInterference.eq_of_fixedPoint`,
     `PaperLib.Optimization.IsStandardInterference.eq_of_fixedPoint`,
     `PaperLib.Optimization.IsStandardInterference.fixedPoint_le_of_feasible`,
     `PaperLib.Optimization.IsStandardInterference.iterate_mono`,
     `PaperLib.Optimization.IsStandardInterference.existsUnique_fixedPoint_of_feasible`,
     `PaperLib.Optimization.IsStandardInterference.tendsto_iterate_fixedPoint`, and
     `PaperLib.Optimization.IsStandardInterference.yates_fixedPoint`: uniqueness, strict
     positivity, componentwise minimality among feasible vectors, and global convergence of Picard
     iteration from every nonnegative initial state.

## Main definitions

- `PaperLib.Optimization.nonnegOrthant`: closed nonnegative orthant `{p : ι → ℝ | ∀ i, 0 ≤ p i}`.
- `PaperLib.Optimization.IsPosStandardInterference`: positive standard interference function on
  `Optimization.positiveOrthant ι`.

## Main results

- `PaperLib.Optimization.nonnegOrthant_def`, `PaperLib.Optimization.mem_nonnegOrthant_iff`,
  `PaperLib.Optimization.zero_mem_nonnegOrthant`, `PaperLib.Optimization.smul_mem_nonnegOrthant`,
  `PaperLib.Optimization.nonnegOrthant_convex`,
  `PaperLib.Optimization.positiveOrthant_subset_nonnegOrthant`,
  `PaperLib.Optimization.mem_nonnegOrthant_of_mem_positiveOrthant`,
  `PaperLib.Optimization.smul_mem_positiveOrthant`, `PaperLib.Optimization.convex_positiveOrthant`.
- `PaperLib.Optimization.isPosStandardInterference_iff`,
  `PaperLib.Optimization.isPosStandardInterference_def`.
- `PaperLib.Optimization.IsStandardInterference.zero_pos`,
  `PaperLib.Optimization.IsStandardInterference.of_mono_scalable`,
  `PaperLib.Optimization.isStandardInterference_iff_mono_scalable`,
  `PaperLib.Optimization.IsStandardInterference.toIsPosStandardInterference`,
  `PaperLib.Optimization.IsStandardInterference.of_pos_of_concaveOn`,
  `PaperLib.Optimization.IsPosStandardInterference.smul_le_of_one_le`,
  `PaperLib.Optimization.IsPosStandardInterference.le_smul_of_le_one`,
  `PaperLib.Optimization.IsStandardInterference.le_smul_of_le_one`,
  `PaperLib.Optimization.IsPosStandardInterference.abs_sub_le_of_abs_sub_le`,
  `PaperLib.Optimization.IsPosStandardInterference.continuousAt`.
- `PaperLib.Optimization.IsPosStandardInterference.thompsonDist_lt`,
  `PaperLib.Optimization.IsPosStandardInterference.thompsonDist_le`,
  `PaperLib.Optimization.IsStandardInterference.thompsonDist_lt`,
  `PaperLib.Optimization.IsStandardInterference.thompsonDist_le`.
- `PaperLib.Optimization.IsPosStandardInterference.eq_of_fixedPoint`,
  `PaperLib.Optimization.IsStandardInterference.eq_of_fixedPoint`,
  `PaperLib.Optimization.IsPosStandardInterference.fixedPoint_le_of_feasible`,
  `PaperLib.Optimization.IsStandardInterference.fixedPoint_le_of_feasible`,
  `PaperLib.Optimization.IsStandardInterference.iterate_mono`,
  `PaperLib.Optimization.IsStandardInterference.existsUnique_fixedPoint_of_feasible`,
  `PaperLib.Optimization.IsStandardInterference.tendsto_iterate_fixedPoint`,
  `PaperLib.Optimization.IsStandardInterference.yates_fixedPoint`.

## References

- B. Lemmens and R. D. Nussbaum, *Nonlinear Perron–Frobenius Theory*, Cambridge Tracts in
  Mathematics 189, Cambridge University Press, 2012. DOI: `10.1017/cbo9781139026079`.
- A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994.
  DOI: `10.1137/1.9781611971262`.
- A. C. Thompson, *On Certain Contraction Mappings in a Partially Ordered Vector Space*, Proc.
  Amer. Math. Soc. 14 (1963), 438–443. DOI: `10.1090/s0002-9939-1963-0149237-7`.
- R. D. Nussbaum, *Hilbert's projective metric and iterated nonlinear maps*, Mem. Amer. Math. Soc.
  75 (1988), no. 391. DOI: `10.1090/memo/0391`.
- R. D. Yates, *A Framework for Uplink Power Control in Cellular Radio Systems*, IEEE J. Sel. Areas
  Commun. 13 (1995), no. 7, 1341–1347. DOI: `10.1109/49.414651`.
- U. Krause, *Concave Perron–Frobenius Theory and applications*, Nonlinear Analysis 47 (2001),
  1457–1466. DOI: `10.1016/s0362-546x(01)00281-4`.
- J. Zhang, Y. Jiang, P. Li, F.-C. Zheng, and X. You, *Energy Efficient Power Allocation in Massive
  MIMO Systems Based on Standard Interference Function*, IEEE VTC Spring, 2016.
  DOI: `10.1109/vtcspring.2016.7504223`.
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Optimization

open _root_.Optimization

/-! ### Orthants and Coordinate Exponential/Logarithm Maps -/

section Orthants

variable {ι : Type*}

/-- The closed nonnegative orthant `{p : ι → ℝ | ∀ i, 0 ≤ p i}`. -/
@[expose] def nonnegOrthant (ι : Type*) : Set (ι → ℝ) :=
  {p | ∀ i, 0 ≤ p i}

lemma nonnegOrthant_def (ι : Type*) : nonnegOrthant ι = {p | ∀ i, 0 ≤ p i} :=
  rfl

@[grind =]
lemma mem_nonnegOrthant_iff {p : ι → ℝ} : p ∈ nonnegOrthant ι ↔ ∀ i, 0 ≤ p i :=
  Iff.rfl

/-- The zero vector belongs to `nonnegOrthant ι`. -/
lemma zero_mem_nonnegOrthant : (0 : ι → ℝ) ∈ nonnegOrthant ι :=
  fun _ ↦ le_rfl

/-- Positive scalar multiples preserve `nonnegOrthant ι`. -/
lemma smul_mem_nonnegOrthant {α : ℝ} (hα : 0 ≤ α) {p : ι → ℝ} (hp : p ∈ nonnegOrthant ι) :
    α • p ∈ nonnegOrthant ι :=
  fun i ↦ mul_nonneg hα (hp i)

/-- The nonnegative orthant `nonnegOrthant ι` is convex over `ℝ`. -/
theorem nonnegOrthant_convex (ι : Type*) : Convex ℝ (nonnegOrthant ι) := by
  intro p hp q hq a b ha hb _ i
  exact add_nonneg (mul_nonneg ha (hp i)) (mul_nonneg hb (hq i))

/-- The strictly positive orthant is contained in the nonnegative orthant. -/
lemma positiveOrthant_subset_nonnegOrthant (ι : Type*) :
    positiveOrthant ι ⊆ nonnegOrthant ι :=
  fun _ hp i ↦ (hp i).le

/-- Every element of `positiveOrthant ι` belongs to `nonnegOrthant ι`. -/
lemma mem_nonnegOrthant_of_mem_positiveOrthant {p : ι → ℝ} (hp : p ∈ positiveOrthant ι) :
    p ∈ nonnegOrthant ι :=
  fun i ↦ (hp i).le

/-- Strictly positive scalar multiples preserve `positiveOrthant ι`. -/
lemma smul_mem_positiveOrthant {α : ℝ} (hα : 0 < α) {p : ι → ℝ} (hp : p ∈ positiveOrthant ι) :
    α • p ∈ positiveOrthant ι :=
  fun i ↦ mul_pos hα (hp i)

/-- The strictly positive orthant `positiveOrthant ι` is convex over `ℝ`. -/
theorem convex_positiveOrthant (ι : Type*) : Convex ℝ (positiveOrthant ι) := by
  intro p hp q hq a b ha hb hab i
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab
    rw [hab, zero_smul, one_smul, zero_add]
    exact hq i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hp i)) (mul_nonneg hb (hq i).le)

end Orthants

/-! ### Standard Interference Functions and Automatic Regularity -/

section Definitions

variable {ι : Type*}

/-- A map `I : (ι → ℝ) → (ι → ℝ)` is a *positive standard interference function* on
`positiveOrthant ι` if it maps `positiveOrthant ι` into itself and satisfies monotonicity and strict
scalability on `positiveOrthant ι`. -/
structure IsPosStandardInterference (I : (ι → ℝ) → (ι → ℝ)) : Prop where
  /-- Strict positivity of `I p` for every `p ∈ positiveOrthant ι`. -/
  pos : ∀ ⦃p : ι → ℝ⦄, (∀ i, 0 < p i) → ∀ i, 0 < I p i
  /-- Coordinatewise monotonicity on `positiveOrthant ι`. -/
  mono : ∀ ⦃p q : ι → ℝ⦄, (∀ i, 0 < q i) → (∀ i, q i ≤ p i) → ∀ i, I q i ≤ I p i
  /-- Strict scalability `I (α • p) i < α * I p i` for `1 < α` and `p ∈ positiveOrthant ι`. -/
  scalable : ∀ ⦃α : ℝ⦄, 1 < α → ∀ ⦃p : ι → ℝ⦄, (∀ i, 0 < p i) →
    ∀ i, I (α • p) i < α * I p i

lemma isPosStandardInterference_iff {I : (ι → ℝ) → (ι → ℝ)} :
    IsPosStandardInterference I ↔
      (∀ ⦃p : ι → ℝ⦄, (∀ i, 0 < p i) → ∀ i, 0 < I p i) ∧
      (∀ ⦃p q : ι → ℝ⦄, (∀ i, 0 < q i) → (∀ i, q i ≤ p i) → ∀ i, I q i ≤ I p i) ∧
      (∀ ⦃α : ℝ⦄, 1 < α → ∀ ⦃p : ι → ℝ⦄, (∀ i, 0 < p i) →
        ∀ i, I (α • p) i < α * I p i) :=
  ⟨fun h ↦ ⟨h.pos, h.mono, h.scalable⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

lemma isPosStandardInterference_def {I : (ι → ℝ) → (ι → ℝ)} :
    IsPosStandardInterference I =
      ((∀ ⦃p : ι → ℝ⦄, (∀ i, 0 < p i) → ∀ i, 0 < I p i) ∧
      (∀ ⦃p q : ι → ℝ⦄, (∀ i, 0 < q i) → (∀ i, q i ≤ p i) → ∀ i, I q i ≤ I p i) ∧
      (∀ ⦃α : ℝ⦄, 1 < α → ∀ ⦃p : ι → ℝ⦄, (∀ i, 0 < p i) →
        ∀ i, I (α • p) i < α * I p i)) :=
  propext isPosStandardInterference_iff

end Definitions

section Regularity

variable {ι : Type*}

/-- Every standard interference function is strictly positive at `0`. -/
theorem IsStandardInterference.zero_pos [Fintype ι] [Nonempty ι]
    {I : (ι → ℝ) → (ι → ℝ)} (hI : IsStandardInterference I) (i : ι) : 0 < I 0 i :=
  hI.pos 0 (fun _ ↦ le_rfl) i

/-- Every map `I : (ι → ℝ) → (ι → ℝ)` that is monotone and strictly scalable on
`nonnegOrthant ι` is automatically strictly positive (`0 < I p i`) and therefore a standard
interference function. -/
theorem IsStandardInterference.of_mono_scalable [Fintype ι] [Nonempty ι]
    {I : (ι → ℝ) → (ι → ℝ)}
    (hmono : ∀ ⦃p q : ι → ℝ⦄, (∀ i, 0 ≤ q i) → (∀ i, q i ≤ p i) → ∀ i, I q i ≤ I p i)
    (hscal : ∀ ⦃α : ℝ⦄, 1 < α → ∀ ⦃p : ι → ℝ⦄, (∀ i, 0 ≤ p i) →
      ∀ i, I (α • p) i < α * I p i) :
    IsStandardInterference I where
  pos p hp i := by
    have h0 := hscal one_lt_two (fun _ ↦ le_rfl) i
    have hzero : (2 : ℝ) • (0 : ι → ℝ) = 0 := smul_zero (2 : ℝ)
    change I ((2 : ℝ) • (0 : ι → ℝ)) i < 2 * I 0 i at h0
    rw [hzero] at h0
    exact lt_of_lt_of_le (by linarith : 0 < I 0 i)
      (hmono (q := (0 : ι → ℝ)) (fun _ ↦ le_rfl) hp i)
  mono p q hq hqp := hmono hq hqp
  scalable p α hp hα := hscal hα hp

/-- Characterization of `Optimization.IsStandardInterference` via monotonicity and strict
scalability alone on `nonnegOrthant ι` (positivity is automatic from `I (2 • 0) < 2 * I 0`). -/
theorem isStandardInterference_iff_mono_scalable [Fintype ι] [Nonempty ι]
    (I : (ι → ℝ) → (ι → ℝ)) :
    IsStandardInterference I ↔
      (∀ ⦃p q : ι → ℝ⦄, (∀ i, 0 ≤ q i) → (∀ i, q i ≤ p i) → ∀ i, I q i ≤ I p i) ∧
      (∀ ⦃α : ℝ⦄, 1 < α → ∀ ⦃p : ι → ℝ⦄, (∀ i, 0 ≤ p i) →
        ∀ i, I (α • p) i < α * I p i) :=
  ⟨fun h ↦ ⟨fun _ _ hq hqp ↦ h.mono _ _ hq hqp, fun _ hα _ hp ↦ h.scalable _ _ hp hα⟩,
   fun ⟨hm, hs⟩ ↦ IsStandardInterference.of_mono_scalable hm hs⟩

/-- Restricting a standard interference function to `positiveOrthant ι` yields a positive standard
interference function. -/
theorem IsStandardInterference.toIsPosStandardInterference [Fintype ι] [Nonempty ι]
    {I : (ι → ℝ) → (ι → ℝ)} (hI : IsStandardInterference I) :
    IsPosStandardInterference I where
  pos p hp i := hI.pos p (fun j ↦ (hp j).le) i
  mono p q hq hqp := hI.mono p q (fun j ↦ (hq j).le) hqp
  scalable α hα p hp := hI.scalable p α (fun j ↦ (hp j).le) hα

/-- Any map on `ι → ℝ` that is coordinatewise strictly positive and concave on `nonnegOrthant ι`
is automatically monotone and strictly scalable, hence a standard interference function. -/
theorem IsStandardInterference.of_pos_of_concaveOn [Fintype ι] [Nonempty ι]
    {I : (ι → ℝ) → (ι → ℝ)}
    (hpos : ∀ p : ι → ℝ, (∀ i, 0 ≤ p i) → ∀ i, 0 < I p i)
    (hconc : ∀ i, ConcaveOn ℝ (nonnegOrthant ι) (fun p ↦ I p i)) :
    IsStandardInterference I where
  pos := hpos
  mono p q hq hqp i := by
    by_contra! hlt
    set Δ : ℝ := I q i - I p i
    have hΔ : 0 < Δ := sub_pos.mpr hlt
    have hq_pos : 0 < I q i := hpos q hq i
    set t : ℝ := 1 + I q i / Δ
    have ht_one : 1 < t := lt_add_of_pos_right 1 (div_pos hq_pos hΔ)
    have ht_pos : 0 < t := zero_lt_one.trans ht_one
    set r : ι → ℝ := fun j ↦ q j + t * (p j - q j)
    have hr : r ∈ nonnegOrthant ι := fun j ↦
      add_nonneg (hq j) (mul_nonneg ht_pos.le (sub_nonneg.mpr (hqp j)))
    set a : ℝ := 1 - 1 / t
    set b : ℝ := 1 / t
    have ha : 0 ≤ a := sub_nonneg.mpr (div_le_one_of_le₀ ht_one.le ht_pos.le)
    have hb : 0 < b := one_div_pos.mpr ht_pos
    have hab : a + b = 1 := sub_add_cancel 1 (1 / t)
    have hcomb : a • q + b • r = p := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b, r]
      field_simp [ht_pos.ne']
      ring
    have hineq := (hconc i).2 hq hr ha hb.le hab
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hineq
    have hr_pos : 0 < I r i := hpos r hr i
    have ha_lt : a * I q i < I p i := by nlinarith
    have ht_lt : t * Δ < I q i := by
      have hmul : t * (a * I q i) < t * I p i := mul_lt_mul_of_pos_left ha_lt ht_pos
      have hta : t * a = t - 1 := by
        simp only [a]
        field_simp [ht_pos.ne']
      rw [← mul_assoc, hta] at hmul
      linarith
    have ht_eq : t * Δ = Δ + I q i := by
      simp only [t]
      field_simp [hΔ.ne']
    linarith
  scalable p α hp hα i := by
    have hα_pos : 0 < α := zero_lt_one.trans hα
    set a : ℝ := 1 - 1 / α
    set b : ℝ := 1 / α
    have ha : 0 < a := sub_pos.mpr (div_lt_one hα_pos |>.mpr hα)
    have hb : 0 < b := one_div_pos.mpr hα_pos
    have hab : a + b = 1 := sub_add_cancel 1 (1 / α)
    have hcomb : a • (0 : ι → ℝ) + b • (α • p) = p := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero, zero_add, b]
      field_simp [hα_pos.ne']
    have hineq :=
      (hconc i).2 zero_mem_nonnegOrthant (smul_mem_nonnegOrthant hα_pos.le hp) ha.le hb.le hab
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hineq
    have h0_pos : 0 < I 0 i := hpos 0 zero_mem_nonnegOrthant i
    have hb_lt : (1 / α) * I (α • p) i < I p i := by nlinarith
    have hmul : α * ((1 / α) * I (α • p) i) < α * I p i :=
      mul_lt_mul_of_pos_left hb_lt hα_pos
    rwa [← mul_assoc, mul_one_div_cancel hα_pos.ne', one_mul] at hmul

/-- Subhomogeneity for dilations `1 ≤ α` on `positiveOrthant ι`. -/
theorem IsPosStandardInterference.smul_le_of_one_le {I : (ι → ℝ) → (ι → ℝ)}
    (hI : IsPosStandardInterference I) {α : ℝ} (hα : 1 ≤ α) {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (i : ι) : I (α • p) i ≤ α * I p i := by
  rcases eq_or_lt_of_le hα with rfl | hlt
  · simp
  · exact (hI.scalable hlt hp i).le

/-- Reverse subhomogeneity for contractions `0 < β ≤ 1` on `positiveOrthant ι`. -/
theorem IsPosStandardInterference.le_smul_of_le_one {I : (ι → ℝ) → (ι → ℝ)}
    (hI : IsPosStandardInterference I) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (i : ι) : β * I p i ≤ I (β • p) i := by
  have hinv : 1 ≤ β⁻¹ := (one_le_inv₀ hβ₀).mpr hβ₁
  have hβp : ∀ j, 0 < (β • p) j := fun j ↦ mul_pos hβ₀ (hp j)
  have h := hI.smul_le_of_one_le hinv hβp i
  rw [inv_smul_smul₀ hβ₀.ne'] at h
  have hmul : β * I p i ≤ β * (β⁻¹ * I (β • p) i) := mul_le_mul_of_nonneg_left h hβ₀.le
  rwa [← mul_assoc, mul_inv_cancel₀ hβ₀.ne', one_mul] at hmul

/-- Reverse subhomogeneity for contractions `0 < β ≤ 1` on `nonnegOrthant ι`. -/
theorem IsStandardInterference.le_smul_of_le_one [Fintype ι] [Nonempty ι]
    {I : (ι → ℝ) → (ι → ℝ)} (hI : IsStandardInterference I) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β ≤ 1) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (i : ι) :
    β * I p i ≤ I (β • p) i := by
  have hinv : 1 ≤ β⁻¹ := (one_le_inv₀ hβ₀).mpr hβ₁
  have hβp : ∀ j, 0 ≤ (β • p) j := fun j ↦ mul_nonneg hβ₀.le (hp j)
  have h := hI.smul_le_of_one_le hβp hinv i
  rw [Pi.smul_apply, smul_eq_mul, inv_smul_smul₀ hβ₀.ne'] at h
  have hmul : β * I p i ≤ β * (β⁻¹ * I (β • p) i) := mul_le_mul_of_nonneg_left h hβ₀.le
  rwa [← mul_assoc, mul_inv_cancel₀ hβ₀.ne', one_mul] at hmul

/-- Quantitative coordinatewise local Lipschitz bound for a positive standard interference function
around any `p ∈ positiveOrthant ι`. -/
theorem IsPosStandardInterference.abs_sub_le_of_abs_sub_le {I : (ι → ℝ) → (ι → ℝ)}
    (hI : IsPosStandardInterference I) {p q : ι → ℝ} (hp : ∀ i, 0 < p i)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hq : ∀ j, |q j - p j| ≤ ε * p j) (i : ι) :
    |I q i - I p i| ≤ ε * I p i := by
  have h1m_pos : 0 < 1 - ε := sub_pos.mpr hε₁
  have h1m_le : 1 - ε ≤ 1 := sub_le_self 1 hε₀
  have h1p_ge : 1 ≤ 1 + ε := le_add_of_nonneg_right hε₀
  have hlow_pos : ∀ j, 0 < ((1 - ε) • p) j := fun j ↦ mul_pos h1m_pos (hp j)
  have hlow_le : ∀ j, ((1 - ε) • p) j ≤ q j := by
    intro j
    have hj := (abs_sub_le_iff.mp (hq j)).2
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  have hle_high : ∀ j, q j ≤ ((1 + ε) • p) j := by
    intro j
    have hj := (abs_sub_le_iff.mp (hq j)).1
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  have h_lower : (1 - ε) * I p i ≤ I q i :=
    le_trans (hI.le_smul_of_le_one h1m_pos h1m_le hp i) (hI.mono hlow_pos hlow_le i)
  have hq_pos : ∀ j, 0 < q j := fun j ↦ lt_of_lt_of_le (hlow_pos j) (hlow_le j)
  have h_upper : I q i ≤ (1 + ε) * I p i :=
    le_trans (hI.mono hq_pos hle_high i) (hI.smul_le_of_one_le h1p_ge hp i)
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- Every positive standard interference function over a finite index type `ι` is continuous at
every point of `positiveOrthant ι`. -/
theorem IsPosStandardInterference.continuousAt [Finite ι] {I : (ι → ℝ) → (ι → ℝ)}
    (hI : IsPosStandardInterference I) {p : ι → ℝ} (hp : ∀ i, 0 < p i) : ContinuousAt I p := by
  cases isEmpty_or_nonempty ι
  · exact continuous_of_discreteTopology.continuousAt
  · cases nonempty_fintype ι
    rw [continuousAt_pi]
    intro i
    change Tendsto (fun q ↦ I q i) (𝓝 p) (𝓝 (I p i))
    rw [Metric.tendsto_nhds]
    intro η hη
    set m : ℝ := Finset.univ.inf' Finset.univ_nonempty p
    have hm : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hp j
    have hIp_pos : 0 < I p i := hI.pos hp i
    set ε : ℝ := min (1 / 2) (η / (2 * I p i))
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hη (mul_pos two_pos hIp_pos))
    have hε_lt : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hε_mul : ε * I p i < η := by
      have h1 : ε * I p i ≤ (η / (2 * I p i)) * I p i :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hIp_pos.le
      have h2 : (η / (2 * I p i)) * I p i = η / 2 := by
        field_simp [hIp_pos.ne']
      linarith
    set δ : ℝ := ε * m
    have hδ : 0 < δ := mul_pos hε_pos hm
    have hev : ∀ᶠ q in 𝓝 p, ∀ j : ι, dist (q j) (p j) < δ := by
      rw [eventually_all]
      intro j
      exact (continuous_apply j).continuousAt (Metric.ball_mem_nhds (p j) hδ)
    filter_upwards [hev] with q hq
    simp only [Real.dist_eq] at hq ⊢
    have hq_bound : ∀ j, |q j - p j| ≤ ε * p j := fun j ↦
      le_trans (hq j).le (mul_le_mul_of_nonneg_left
        (Finset.inf'_le p (Finset.mem_univ j)) hε_pos.le)
    exact lt_of_le_of_lt (hI.abs_sub_le_of_abs_sub_le hp hε_pos.le hε_lt hq_bound i) hε_mul

end Regularity

/-! ### Thompson Part Metric and Strict Contraction -/

section ThompsonMetric

variable {ι : Type*}

/-- Strict contraction of a positive standard interference function in `Metric.thompsonDist` for
distinct points in `positiveOrthant ι`. -/
theorem IsPosStandardInterference.thompsonDist_lt [Finite ι] {I : (ι → ℝ) → (ι → ℝ)}
    (hI : IsPosStandardInterference I) {p q : ι → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hne : p ≠ q) : Metric.thompsonDist (I p) (I q) < Metric.thompsonDist p q := by
  cases nonempty_fintype ι
  set d : ℝ := Metric.thompsonDist p q
  have hp' : p ∈ Metric.PosOrthant ι := hp
  have hq' : q ∈ Metric.PosOrthant ι := hq
  have hd : 0 < d := (Metric.thompsonDist_pos_iff hp' hq').mpr hne
  set α : ℝ := Real.exp d
  have hα : 1 < α := Real.one_lt_exp_iff.mpr hd
  have hp_le : ∀ j, p j ≤ (α • q) j :=
    fun j ↦ ((Metric.thompsonDist_le_iff_exp_mul hp' hq' hd.le).mp le_rfl j).2
  have hq_le : ∀ j, q j ≤ (α • p) j := by
    intro j
    have hcomm : Metric.thompsonDist q p ≤ d := by rw [Metric.thompsonDist_comm]
    exact ((Metric.thompsonDist_le_iff_exp_mul hq' hp' hd.le).mp hcomm j).2
  rw [Metric.thompsonDist_lt_iff (hI.pos hp) (hI.pos hq) hd]
  intro i
  have hIp_pos : 0 < I p i := hI.pos hp i
  have hIq_pos : 0 < I q i := hI.pos hq i
  have hIp_lt : I p i < α * I q i :=
    lt_of_le_of_lt (hI.mono hp hp_le i) (hI.scalable hα hq i)
  have hIq_lt : I q i < α * I p i :=
    lt_of_le_of_lt (hI.mono hq hq_le i) (hI.scalable hα hp i)
  rw [Real.log_div hIp_pos.ne' hIq_pos.ne']
  have hlog1 : Real.log (I p i) - Real.log (I q i) < d := by
    have h := Real.log_lt_log hIp_pos hIp_lt
    rw [Real.log_mul (Real.exp_pos d).ne' hIq_pos.ne', Real.log_exp] at h
    linarith
  have hlog2 : Real.log (I q i) - Real.log (I p i) < d := by
    have h := Real.log_lt_log hIq_pos hIq_lt
    rw [Real.log_mul (Real.exp_pos d).ne' hIp_pos.ne', Real.log_exp] at h
    linarith
  exact abs_lt.mpr ⟨by linarith, hlog1⟩

/-- Nonexpansiveness of a positive standard interference function in `Metric.thompsonDist`. -/
theorem IsPosStandardInterference.thompsonDist_le [Finite ι] {I : (ι → ℝ) → (ι → ℝ)}
    (hI : IsPosStandardInterference I) {p q : ι → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    Metric.thompsonDist (I p) (I q) ≤ Metric.thompsonDist p q := by
  by_cases h : p = q
  · subst h
    rw [Metric.thompsonDist_self (hI.pos hp), Metric.thompsonDist_self hp]
  · exact (hI.thompsonDist_lt hp hq h).le

/-- Strict contraction of a standard interference function in `Metric.thompsonDist` for distinct
points in `positiveOrthant ι`. -/
theorem IsStandardInterference.thompsonDist_lt [Fintype ι] [Nonempty ι] {I : (ι → ℝ) → (ι → ℝ)}
    (hI : IsStandardInterference I) {p q : ι → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hne : p ≠ q) : Metric.thompsonDist (I p) (I q) < Metric.thompsonDist p q :=
  (IsStandardInterference.toIsPosStandardInterference hI).thompsonDist_lt hp hq hne

/-- Nonexpansiveness of a standard interference function in `Metric.thompsonDist` on
`positiveOrthant ι`. -/
theorem IsStandardInterference.thompsonDist_le [Fintype ι] [Nonempty ι] {I : (ι → ℝ) → (ι → ℝ)}
    (hI : IsStandardInterference I) {p q : ι → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    Metric.thompsonDist (I p) (I q) ≤ Metric.thompsonDist p q :=
  (IsStandardInterference.toIsPosStandardInterference hI).thompsonDist_le hp hq

end ThompsonMetric

/-! ### Fixed-Point Uniqueness, Minimality, and Yates's Fixed-Point Theorem -/

section FixedPoints

variable {ι : Type*}

/-- Uniqueness of fixed points in `positiveOrthant ι` for a positive standard interference
function. -/
theorem IsPosStandardInterference.eq_of_fixedPoint [Finite ι] {I : (ι → ℝ) → (ι → ℝ)}
    (hI : IsPosStandardInterference I) {p q : ι → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hIp : I p = p) (hIq : I q = q) : p = q := by
  by_contra hne
  have hlt := hI.thompsonDist_lt hp hq hne
  rw [hIp, hIq] at hlt
  exact lt_irrefl _ hlt

/-- Uniqueness of fixed points in `nonnegOrthant ι` for a standard interference function. -/
theorem IsStandardInterference.eq_of_fixedPoint [Fintype ι] [Nonempty ι]
    {I : (ι → ℝ) → (ι → ℝ)} (hI : IsStandardInterference I) {p q : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hIp : I p = p) (hIq : I q = q) : p = q :=
  hI.fixedPoint_unique hp hq hIp hIq

/-- Componentwise minimality of a fixed point in `positiveOrthant ι` among all positive feasible
points. -/
theorem IsPosStandardInterference.fixedPoint_le_of_feasible [Finite ι] {I : (ι → ℝ) → (ι → ℝ)}
    (hI : IsPosStandardInterference I) {pStar : ι → ℝ} (hpStar : ∀ i, 0 < pStar i)
    (hfix : I pStar = pStar) {q : ι → ℝ} (hq : ∀ i, 0 < q i) (hIq : ∀ i, I q i ≤ q i)
    (i : ι) : pStar i ≤ q i := by
  by_contra! hlt
  have : Nonempty ι := ⟨i⟩
  cases nonempty_fintype ι
  set α : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ pStar j / q j)
  have hα : 1 < α := by
    have h1 : 1 < pStar i / q i := (one_lt_div (hq i)).mpr hlt
    exact lt_of_lt_of_le h1
      (Finset.le_sup' (fun j ↦ pStar j / q j) (Finset.mem_univ i))
  have hp_le : ∀ j, pStar j ≤ (α • q) j := by
    intro j
    have hj : pStar j / q j ≤ α :=
      Finset.le_sup' (fun k ↦ pStar k / q k) (Finset.mem_univ j)
    simpa [Pi.smul_apply, smul_eq_mul] using (div_le_iff₀ (hq j)).mp hj
  obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ pStar j / q j)
  have hp_eq : pStar i₁ = α * q i₁ := (div_eq_iff (hq i₁).ne').mp hi₁.symm
  have h1 : α * q i₁ = I pStar i₁ := by rw [hfix, hp_eq]
  have h2 : I pStar i₁ ≤ I (α • q) i₁ := hI.mono hpStar hp_le i₁
  have h3 : I (α • q) i₁ < α * I q i₁ := hI.scalable hα hq i₁
  have h4 : α * I q i₁ ≤ α * q i₁ :=
    mul_le_mul_of_nonneg_left (hIq i₁) (zero_lt_one.trans hα).le
  linarith

/-- Componentwise minimality of a fixed point of a standard interference function among all
feasible points in `nonnegOrthant ι`. -/
theorem IsStandardInterference.fixedPoint_le_of_feasible [Fintype ι] [Nonempty ι]
    {I : (ι → ℝ) → (ι → ℝ)} (hI : IsStandardInterference I) {pStar : ι → ℝ}
    (hpStar : ∀ i, 0 ≤ pStar i) (hfix : I pStar = pStar) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hIq : ∀ i, I q i ≤ q i) (i : ι) : pStar i ≤ q i := by
  have hpStar_pos : ∀ j, 0 < pStar j := fun j ↦ hfix ▸ hI.pos pStar hpStar j
  have hq_pos : ∀ j, 0 < q j := fun j ↦ lt_of_lt_of_le (hI.pos q hq j) (hIq j)
  exact (IsStandardInterference.toIsPosStandardInterference hI).fixedPoint_le_of_feasible
    hpStar_pos hfix hq_pos hIq i

/-- Picard iterates of a standard interference function preserve coordinatewise order on
`nonnegOrthant ι`. -/
theorem IsStandardInterference.iterate_mono [Fintype ι] [Nonempty ι]
    {I : (ι → ℝ) → (ι → ℝ)} (hI : IsStandardInterference I) {q₁ q₂ : ι → ℝ}
    (hq₁ : ∀ i, 0 ≤ q₁ i) (h₁₂ : ∀ i, q₁ i ≤ q₂ i) (t : ℕ) (i : ι) :
    (I^[t] q₁) i ≤ (I^[t] q₂) i := by
  induction t generalizing i with
  | zero => exact h₁₂ i
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hI.mono (I^[t] q₂) (I^[t] q₁) (hI.iterate_nonneg hq₁ t) ih i

/-- **Yates's Fixed-Point Theorem (Existence and Uniqueness)**: If a standard interference
function `I` over a finite nonempty index type `ι` admits a feasible point `p₀ ∈ nonnegOrthant ι`
with `I p₀ ≤ p₀` coordinatewise, then `I` admits a unique fixed point in `nonnegOrthant ι`. -/
theorem IsStandardInterference.existsUnique_fixedPoint_of_feasible [Fintype ι] [Nonempty ι]
    {I : (ι → ℝ) → (ι → ℝ)} (hI : IsStandardInterference I)
    (hfeas : ∃ p₀ : ι → ℝ, (∀ i, 0 ≤ p₀ i) ∧ ∀ i, I p₀ i ≤ p₀ i) :
    ∃! pStar : ι → ℝ, (∀ i, 0 ≤ pStar i) ∧ I pStar = pStar := by
  obtain ⟨pStar, hpStar_pos, hpStar_fix, _⟩ := hI.exists_fixedPoint_le_of_subinvariant hfeas
  refine ⟨pStar, ⟨fun i ↦ (hpStar_pos i).le, hpStar_fix⟩, ?_⟩
  rintro q ⟨hq, hIq⟩
  exact hI.fixedPoint_unique hq (fun i ↦ (hpStar_pos i).le) hIq hpStar_fix

/-- **Yates's Fixed-Point Theorem (Global Convergence of Picard Iteration)**: If `pStar` is the
fixed point of a standard interference function `I` over a finite nonempty index type `ι`, then
for every initial vector `q₀ ∈ nonnegOrthant ι`, the Picard iterates `I^[t] q₀` converge to
`pStar` as `t → ∞`. -/
theorem IsStandardInterference.tendsto_iterate_fixedPoint [Fintype ι] [Nonempty ι]
    {I : (ι → ℝ) → (ι → ℝ)} (hI : IsStandardInterference I)
    {pStar : ι → ℝ} (hpStar : ∀ i, 0 ≤ pStar i) (hfix : I pStar = pStar)
    {q₀ : ι → ℝ} (hq₀ : ∀ i, 0 ≤ q₀ i) :
    Tendsto (fun t ↦ I^[t] q₀) atTop (𝓝 pStar) := by
  obtain ⟨qStar, hqStar_pos, hqStar_fix, htend⟩ :=
    hI.iterate_tendsto ⟨pStar, hpStar, le_of_eq hfix⟩ hq₀
  have hEq : qStar = pStar :=
    hI.fixedPoint_unique (fun i ↦ (hqStar_pos i).le) hpStar hqStar_fix hfix
  rwa [hEq] at htend

/-- Complete **Yates Fixed-Point Theorem** bundling existence and uniqueness, strict positivity,
componentwise minimality among feasible vectors, and global convergence of Picard iteration. -/
theorem IsStandardInterference.yates_fixedPoint [Fintype ι] [Nonempty ι]
    {I : (ι → ℝ) → (ι → ℝ)} (hI : IsStandardInterference I)
    (hfeas : ∃ p₀ : ι → ℝ, (∀ i, 0 ≤ p₀ i) ∧ ∀ i, I p₀ i ≤ p₀ i) :
    ∃! pStar : ι → ℝ,
      (∀ i, 0 ≤ pStar i) ∧ I pStar = pStar ∧
      (∀ i, 0 < pStar i) ∧
      (∀ q : ι → ℝ, (∀ i, 0 ≤ q i) → (∀ i, I q i ≤ q i) → ∀ i, pStar i ≤ q i) ∧
      (∀ q₀ : ι → ℝ, (∀ i, 0 ≤ q₀ i) → Tendsto (fun t ↦ I^[t] q₀) atTop (𝓝 pStar)) := by
  obtain ⟨pStar, ⟨hpStar_nn, hpStar_fix⟩, hpStar_uniq⟩ :=
    IsStandardInterference.existsUnique_fixedPoint_of_feasible hI hfeas
  refine ⟨pStar, ⟨hpStar_nn, hpStar_fix, fun i ↦ hpStar_fix ▸ hI.pos pStar hpStar_nn i,
    fun q hq hIq i ↦
      IsStandardInterference.fixedPoint_le_of_feasible hI hpStar_nn hpStar_fix hq hIq i,
    fun q₀ hq₀ ↦
      IsStandardInterference.tendsto_iterate_fixedPoint hI hpStar_nn hpStar_fix hq₀⟩, ?_⟩
  rintro q ⟨hq_nn, hq_fix, _⟩
  exact hpStar_uniq q ⟨hq_nn, hq_fix⟩

end FixedPoints

/-! ### Concrete `Fin 2` Witnesses -/

section Witnesses

/-- Concrete asymmetric affine standard interference function on `Fin 2 → ℝ` with explicit
positive fixed point `(13 / 4, 5 / 2)` and global Picard convergence. -/
private theorem exists_linearSIF_witness_fin2 :
    ∃ (I : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (pStar : Fin 2 → ℝ),
      IsStandardInterference I ∧
      (∀ i, 0 < pStar i) ∧
      I pStar = pStar ∧
      (∀ q₀ : Fin 2 → ℝ, (∀ i, 0 ≤ q₀ i) → Tendsto (fun t ↦ I^[t] q₀) atTop (𝓝 pStar)) := by
  let I : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun p i ↦
    if i.val = 0 then (1 / 2 : ℝ) * p 0 + (1 / 4 : ℝ) * p 1 + 1
    else (1 / 5 : ℝ) * p 0 + (1 / 2 : ℝ) * p 1 + 3 / 5
  let pStar : Fin 2 → ℝ := fun i ↦ if i.val = 0 then 13 / 4 else 5 / 2
  have hI : IsStandardInterference I := by
    refine IsStandardInterference.of_mono_scalable (fun p q _ hqp i ↦ ?_) (fun α hα p _ i ↦ ?_)
    · fin_cases i
      · dsimp [I]
        linarith [hqp 0, hqp 1]
      · dsimp [I]
        linarith [hqp 0, hqp 1]
    · fin_cases i
      · dsimp [I]
        linarith
      · dsimp [I]
        linarith
  have hpStar_pos : ∀ i, 0 < pStar i := by
    intro i
    fin_cases i <;> norm_num [pStar]
  have hpStar_fix : I pStar = pStar := by
    ext i
    fin_cases i <;> norm_num [I, pStar]
  exact ⟨I, pStar, hI, hpStar_pos, hpStar_fix, fun q₀ hq₀ ↦
    IsStandardInterference.tendsto_iterate_fixedPoint hI (fun i ↦ (hpStar_pos i).le)
      hpStar_fix hq₀⟩

/-- Concrete non-concave piecewise-linear standard interference function on `Fin 2 → ℝ` with
explicit fixed point `(48 / 7, 40 / 7)`, proving that concavity is sufficient but not necessary
for the standard interference axioms. -/
private theorem exists_nonconcave_piecewiseSIF_witness_fin2 :
    ∃ (I : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (pStar : Fin 2 → ℝ),
      IsStandardInterference I ∧
      ¬ ConcaveOn ℝ (nonnegOrthant (Fin 2)) (fun p ↦ I p 0) ∧
      (∀ i, 0 < pStar i) ∧
      I pStar = pStar ∧
      (∀ q₀ : Fin 2 → ℝ, (∀ i, 0 ≤ q₀ i) → Tendsto (fun t ↦ I^[t] q₀) atTop (𝓝 pStar)) := by
  let φ : ℝ → ℝ := fun x ↦ 3 + max ((1 / 4 : ℝ) * x) ((1 / 2 : ℝ) * x - 1)
  have hφ_mono : ∀ ⦃x y : ℝ⦄, x ≤ y → φ x ≤ φ y := by
    intro x y hxy
    simp only [φ]
    gcongr
  have hφ_scal : ∀ ⦃α : ℝ⦄, 1 < α → ∀ x : ℝ, φ (α * x) < α * φ x := by
    intro α hα x
    simp only [φ]
    rw [mul_add, mul_max_of_nonneg _ _ (zero_lt_one.trans hα).le, add_max, add_max]
    have h1 : 3 + (1 / 4 : ℝ) * (α * x) < α * 3 + α * ((1 / 4 : ℝ) * x) := by linarith
    have h2 : 3 + ((1 / 2 : ℝ) * (α * x) - 1) < α * 3 + α * ((1 / 2 : ℝ) * x - 1) := by
      linarith
    exact max_lt_iff.mpr ⟨lt_of_lt_of_le h1 (le_max_left _ _),
      lt_of_lt_of_le h2 (le_max_right _ _)⟩
  let I : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun p i ↦
    if i.val = 0 then φ (p 0) + (1 / 4 : ℝ) * p 1
    else (1 / 8 : ℝ) * p 0 + φ (p 1)
  let pStar : Fin 2 → ℝ := fun i ↦ if i.val = 0 then 48 / 7 else 40 / 7
  have hI : IsStandardInterference I := by
    refine IsStandardInterference.of_mono_scalable (fun p q _ hqp i ↦ ?_) (fun α hα p _ i ↦ ?_)
    · fin_cases i
      · dsimp [I]
        exact add_le_add (hφ_mono (hqp 0)) (by linarith [hqp 1])
      · dsimp [I]
        exact add_le_add (by linarith [hqp 0]) (hφ_mono (hqp 1))
    · fin_cases i
      · dsimp [I]
        have h := hφ_scal hα (p 0)
        linarith
      · dsimp [I]
        have h := hφ_scal hα (p 1)
        linarith
  have hnot_conc : ¬ ConcaveOn ℝ (nonnegOrthant (Fin 2)) (fun p ↦ I p 0) := by
    intro hconc
    let p₁ : Fin 2 → ℝ := fun _ ↦ 0
    let p₂ : Fin 2 → ℝ := fun i ↦ if i.val = 0 then 8 else 0
    have hp₁ : p₁ ∈ nonnegOrthant (Fin 2) := fun i ↦ by fin_cases i <;> norm_num [p₁]
    have hp₂ : p₂ ∈ nonnegOrthant (Fin 2) := fun i ↦ by fin_cases i <;> norm_num [p₂]
    have hineq := hconc.2 hp₁ hp₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hval1 : I p₁ 0 = 3 := by norm_num [I, φ, p₁]
    have hval2 : I p₂ 0 = 6 := by norm_num [I, φ, p₂]
    have hvalm : I ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) 0 = 4 := by
      norm_num [I, φ, p₁, p₂]
    simp only [smul_eq_mul, hval1, hval2, hvalm] at hineq
    norm_num at hineq
  have hpStar_pos : ∀ i, 0 < pStar i := by
    intro i
    fin_cases i <;> norm_num [pStar]
  have hpStar_fix : I pStar = pStar := by
    ext i
    fin_cases i <;> norm_num [I, φ, pStar]
  exact ⟨I, pStar, hI, hnot_conc, hpStar_pos, hpStar_fix, fun q₀ hq₀ ↦
    IsStandardInterference.tendsto_iterate_fixedPoint hI (fun i ↦ (hpStar_pos i).le)
      hpStar_fix hq₀⟩

end Witnesses

end PaperLib.Optimization
