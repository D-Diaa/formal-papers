module

public import PaperLib.NumericalAnalysis.TimeIntegration.BSeries.Assignment
public import PaperLib.NumericalAnalysis.TimeIntegration.BSeries.ElementaryDiff

/-!
# Formal B-Series and Formal B-Series Composition on Real Normed Spaces

Formal B-series `bseriesSeries f a y₀ ∈ HahnSeries ℕ E` associated with a vector field `f : E → E`,
a B-series coefficient map `a : BSeriesMap`, and a base point `y₀ : E` on a real normed space `E`,
together with formal B-series composition `bseriesComposition f a b y₀ ∈ HahnSeries ℕ E`, degree-by-
degree coefficient formulas, truncation invariance, linearity, and identity laws.

## Main declarations

- `PaperLib.NumericalAnalysis.BSeries.bseriesTerm`,
  `PaperLib.NumericalAnalysis.BSeries.bseriesSeries`,
  `PaperLib.NumericalAnalysis.BSeries.coeff_bseriesSeries_zero`,
  `PaperLib.NumericalAnalysis.BSeries.coeff_bseriesSeries_succ`,
  `PaperLib.NumericalAnalysis.BSeries.coeff_bseriesSeries_one`,
  `PaperLib.NumericalAnalysis.BSeries.coeff_bseriesSeries_eq_sum_treesLeOrder`,
  `PaperLib.NumericalAnalysis.BSeries.bseriesSeries_zero`,
  `PaperLib.NumericalAnalysis.BSeries.bseriesSeries_add`,
  `PaperLib.NumericalAnalysis.BSeries.bseriesSeries_smul`,
  `PaperLib.NumericalAnalysis.BSeries.bseriesSeries_sub`,
  `PaperLib.NumericalAnalysis.BSeries.bseriesSeries_butcherId`,
  `PaperLib.NumericalAnalysis.BSeries.bseriesSeries_coeff_eq_of_eq_on_treesLeOrder`:
  formal B-series in step size `HahnSeries ℕ E`, degree coefficients, finite truncation sum,
  linearity, unit law, and truncation agreement.
- `PaperLib.NumericalAnalysis.BSeries.bseriesComposition`,
  `PaperLib.NumericalAnalysis.BSeries.coeff_bseriesComposition_zero`,
  `PaperLib.NumericalAnalysis.BSeries.coeff_bseriesComposition_succ`,
  `PaperLib.NumericalAnalysis.BSeries.coeff_bseriesComposition_succ_eq_sum_treesLeOrder`,
  `PaperLib.NumericalAnalysis.BSeries.bseriesComposition_zero_right`,
  `PaperLib.NumericalAnalysis.BSeries.bseriesComposition_add_right`,
  `PaperLib.NumericalAnalysis.BSeries.bseriesComposition_smul_right`,
  `PaperLib.NumericalAnalysis.BSeries.bseriesComposition_sub_right`,
  `PaperLib.NumericalAnalysis.BSeries.bseriesComposition_butcherId_left`,
  `PaperLib.NumericalAnalysis.BSeries.bseriesComposition_butcherId_right`: formal B-series
  composition via formal Taylor evaluation of elementary differentials, degree-by-degree
  truncation, right-linearity, and left and right identity laws.
-/

public section
noncomputable section
open scoped Finset

namespace PaperLib.NumericalAnalysis.BSeries

section BSeriesCarrier
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Single-tree monomial `(h^{|t|} a(t) / σ(t)) 𝐅_f(t)(y₀)` in `HahnSeries ℕ E`. -/
def bseriesTerm (f : E → E) (a : BSeriesMap) (t : RootedTree) (y₀ : E) : HahnSeries ℕ E :=
  HahnSeries.single t.order ((t.symmetry)⁻¹ • (a (some t) • elementaryDiff f t y₀))

/-- Definitional unfolding of `bseriesTerm`. -/
theorem bseriesTerm_def (f : E → E) (a : BSeriesMap) (t : RootedTree) (y₀ : E) :
    bseriesTerm f a t y₀ =
      HahnSeries.single t.order ((t.symmetry)⁻¹ • (a (some t) • elementaryDiff f t y₀)) := by rfl

@[simp, grind =] theorem coeff_bseriesTerm_self (f : E → E) (a : BSeriesMap) (t : RootedTree)
    (y₀ : E) :
    (bseriesTerm f a t y₀).coeff t.order =
      (t.symmetry)⁻¹ • (a (some t) • elementaryDiff f t y₀) := by
  rw [bseriesTerm_def, HahnSeries.coeff_single_same]

/-- Any coefficient of `bseriesTerm f a t y₀` away from `t.order` vanishes. -/
theorem coeff_bseriesTerm_of_ne (f : E → E) (a : BSeriesMap) (t : RootedTree) (y₀ : E)
    {k : ℕ} (hk : k ≠ t.order) : (bseriesTerm f a t y₀).coeff k = 0 := by
  rw [bseriesTerm_def, HahnSeries.coeff_single_of_ne hk]

/-- The formal B-series `(B_h y₀) a = a(∅) y₀ + ∑_{t ∈ T} (h^{|t|} a(t) / σ(t)) 𝐅_f(t)(y₀)`
represented in `HahnSeries ℕ E` graded by powers of the step size `h`. -/
def bseriesSeries (f : E → E) (a : BSeriesMap) (y₀ : E) : HahnSeries ℕ E :=
  ofCoeff fun
    | 0 => a none • y₀
    | k + 1 => ∑ t ∈ treesOfOrder (k + 1),
        (t.symmetry)⁻¹ • (a (some t) • elementaryDiff f t y₀)

/-- Definitional unfolding of `bseriesSeries`. -/
theorem bseriesSeries_def (f : E → E) (a : BSeriesMap) (y₀ : E) :
    bseriesSeries f a y₀ =
      ofCoeff fun
        | 0 => a none • y₀
        | k + 1 => ∑ t ∈ treesOfOrder (k + 1),
            (t.symmetry)⁻¹ • (a (some t) • elementaryDiff f t y₀) := by rfl

@[simp, grind =] theorem coeff_bseriesSeries_zero (f : E → E) (a : BSeriesMap) (y₀ : E) :
    (bseriesSeries f a y₀).coeff 0 = a none • y₀ := by
  rw [bseriesSeries_def, coeff_ofCoeff]

@[simp, grind =] theorem coeff_bseriesSeries_succ (f : E → E) (a : BSeriesMap) (y₀ : E)
    (k : ℕ) :
    (bseriesSeries f a y₀).coeff (k + 1) =
      ∑ t ∈ treesOfOrder (k + 1),
        (t.symmetry)⁻¹ • (a (some t) • elementaryDiff f t y₀) := by
  rw [bseriesSeries_def, coeff_ofCoeff]

/-- The degree-`1` coefficient of `bseriesSeries f a y₀` equals `a (some tau) • f y₀`. -/
theorem coeff_bseriesSeries_one (f : E → E) (a : BSeriesMap) (y₀ : E) :
    (bseriesSeries f a y₀).coeff 1 = a (some tau) • f y₀ := by
  rw [coeff_bseriesSeries_succ, treesOfOrder_one, Finset.sum_singleton, symmetry_tau, inv_one,
    one_smul, elementaryDiff_tau]

/-- For every truncation bound `N` and degree `k ≤ N`, `(bseriesSeries f a y₀).coeff k` equals
the degree-`k` coefficient of the truncated finite B-series sum over `treesLeOrder N`. -/
theorem coeff_bseriesSeries_eq_sum_treesLeOrder (f : E → E) (a : BSeriesMap) (y₀ : E)
    {k N : ℕ} (hkN : k ≤ N) :
    (bseriesSeries f a y₀).coeff k =
      (constSeries (a none • y₀) + ∑ t ∈ treesLeOrder N, bseriesTerm f a t y₀).coeff k := by
  rcases k with _ | k
  · rw [coeff_bseriesSeries_zero, HahnSeries.coeff_add, coeff_constSeries_zero,
      HahnSeries.coeff_sum]
    have hzero : ∑ t ∈ treesLeOrder N, (bseriesTerm f a t y₀).coeff 0 = 0 :=
      Finset.sum_eq_zero fun t _ ↦ coeff_bseriesTerm_of_ne f a t y₀ (order_ne_zero t).symm
    rw [hzero, add_zero]
  · rw [coeff_bseriesSeries_succ, HahnSeries.coeff_add, coeff_constSeries_succ, zero_add,
      HahnSeries.coeff_sum]
    have hsub : treesOfOrder (k + 1) ⊆ treesLeOrder N := fun t ht ↦
      mem_treesLeOrder.mpr ((mem_treesOfOrder.mp ht).le.trans hkN)
    rw [← Finset.sum_subset hsub (fun t _ hnot ↦
      coeff_bseriesTerm_of_ne f a t y₀ fun h ↦ hnot (mem_treesOfOrder.mpr h.symm))]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [← mem_treesOfOrder.mp ht, coeff_bseriesTerm_self]

/-- The zero B-series character produces the zero formal series. -/
@[simp, grind =] theorem bseriesSeries_zero (f : E → E) (y₀ : E) :
    bseriesSeries f 0 y₀ = 0 := by
  ext (_ | k)
  · simp
  · simp [coeff_bseriesSeries_succ]

/-- `bseriesSeries f · y₀` is additive in the B-series character. -/
theorem bseriesSeries_add (f : E → E) (a₁ a₂ : BSeriesMap) (y₀ : E) :
    bseriesSeries f (a₁ + a₂) y₀ = bseriesSeries f a₁ y₀ + bseriesSeries f a₂ y₀ := by
  ext (_ | k)
  · simp [add_smul]
  · simp [coeff_bseriesSeries_succ, add_smul, smul_add, Finset.sum_add_distrib]

/-- `bseriesSeries f · y₀` is `ℝ`-homogeneous in the B-series character. -/
theorem bseriesSeries_smul (f : E → E) (c : ℝ) (a : BSeriesMap) (y₀ : E) :
    bseriesSeries f (c • a) y₀ = c • bseriesSeries f a y₀ := by
  ext (_ | k)
  · simp [mul_smul]
  · simp only [coeff_bseriesSeries_succ, Pi.smul_apply, smul_eq_mul, HahnSeries.coeff_smul,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mul_smul, smul_comm]

/-- `bseriesSeries f · y₀` preserves subtraction of B-series characters. -/
theorem bseriesSeries_sub (f : E → E) (a₁ a₂ : BSeriesMap) (y₀ : E) :
    bseriesSeries f (a₁ - a₂) y₀ = bseriesSeries f a₁ y₀ - bseriesSeries f a₂ y₀ := by
  ext (_ | k)
  · simp [sub_smul]
  · simp [coeff_bseriesSeries_succ, sub_smul, smul_sub, Finset.sum_sub_distrib]

/-- Evaluating a formal B-series at the identity character `butcherId` yields `constSeries y₀`. -/
@[simp, grind =] theorem bseriesSeries_butcherId (f : E → E) (y₀ : E) :
    bseriesSeries f butcherId y₀ = constSeries y₀ := by
  ext (_ | k)
  · simp
  · simp [coeff_bseriesSeries_succ]

/-- Two B-series characters agreeing on `none` and all trees of order `≤ N` have identical
B-series coefficients up to degree `N`. -/
theorem bseriesSeries_coeff_eq_of_eq_on_treesLeOrder (f : E → E) {a₁ a₂ : BSeriesMap}
    (y₀ : E) {N : ℕ} (h0 : a₁ none = a₂ none)
    (ht : ∀ t ∈ treesLeOrder N, a₁ (some t) = a₂ (some t)) {k : ℕ} (hkN : k ≤ N) :
    (bseriesSeries f a₁ y₀).coeff k = (bseriesSeries f a₂ y₀).coeff k := by
  rcases k with _ | k
  · simp [h0]
  · simp only [coeff_bseriesSeries_succ]
    refine Finset.sum_congr rfl fun t ht_ord ↦ ?_
    have hmem : t ∈ treesLeOrder N :=
      mem_treesLeOrder.mpr ((mem_treesOfOrder.mp ht_ord).le.trans hkN)
    rw [ht t hmem]

end BSeriesCarrier

section BSeriesCompositionCarrier
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Formal composition `(B_h ((B_h y₀) a)) b` of two B-series characters `a, b : BSeriesMap`
for a vector field `f : E → E` at base point `y₀ : E`, obtained by formally evaluating each
elementary differential `𝐅_f(t')` at the inner B-series `bseriesSeries f a y₀`. -/
def bseriesComposition (f : E → E) (a b : BSeriesMap) (y₀ : E) : HahnSeries ℕ E :=
  b none • bseriesSeries f a y₀ +
    ofCoeff fun
      | 0 => 0
      | k + 1 => ∑ t' ∈ treesLeOrder (k + 1),
          (t'.symmetry)⁻¹ • (b (some t') •
            (hPowSMul t'.order (formalTaylorEval (elementaryDiff f t')
              (bseriesSeries f a y₀))).coeff (k + 1))

/-- Definitional unfolding of `bseriesComposition`. -/
theorem bseriesComposition_def (f : E → E) (a b : BSeriesMap) (y₀ : E) :
    bseriesComposition f a b y₀ =
      b none • bseriesSeries f a y₀ +
        ofCoeff fun
          | 0 => 0
          | k + 1 => ∑ t' ∈ treesLeOrder (k + 1),
              (t'.symmetry)⁻¹ • (b (some t') •
                (hPowSMul t'.order (formalTaylorEval (elementaryDiff f t')
                  (bseriesSeries f a y₀))).coeff (k + 1)) := by rfl

@[simp, grind =] theorem coeff_bseriesComposition_zero (f : E → E) (a b : BSeriesMap) (y₀ : E) :
    (bseriesComposition f a b y₀).coeff 0 = (b none * a none) • y₀ := by
  rw [bseriesComposition_def, HahnSeries.coeff_add, HahnSeries.coeff_smul,
    coeff_bseriesSeries_zero, coeff_ofCoeff, add_zero, mul_smul]

@[simp, grind =] theorem coeff_bseriesComposition_succ (f : E → E) (a b : BSeriesMap) (y₀ : E)
    (k : ℕ) :
    (bseriesComposition f a b y₀).coeff (k + 1) =
      b none • (bseriesSeries f a y₀).coeff (k + 1) +
        ∑ t' ∈ treesLeOrder (k + 1),
          (t'.symmetry)⁻¹ • (b (some t') •
            (hPowSMul t'.order (formalTaylorEval (elementaryDiff f t')
              (bseriesSeries f a y₀))).coeff (k + 1)) := by
  rw [bseriesComposition_def, HahnSeries.coeff_add, HahnSeries.coeff_smul, coeff_ofCoeff]

/-- Extending the outer summation range in `(bseriesComposition f a b y₀).coeff (k + 1)` from
`treesLeOrder (k + 1)` to `treesLeOrder N` for any `N ≥ k + 1` leaves the sum unchanged. -/
theorem coeff_bseriesComposition_succ_eq_sum_treesLeOrder (f : E → E) (a b : BSeriesMap) (y₀ : E)
    {k N : ℕ} (hkN : k + 1 ≤ N) :
    (bseriesComposition f a b y₀).coeff (k + 1) =
      b none • (bseriesSeries f a y₀).coeff (k + 1) +
        ∑ t' ∈ treesLeOrder N,
          (t'.symmetry)⁻¹ • (b (some t') •
            (hPowSMul t'.order (formalTaylorEval (elementaryDiff f t')
              (bseriesSeries f a y₀))).coeff (k + 1)) := by
  rw [coeff_bseriesComposition_succ]
  congr 1
  have hsub : treesLeOrder (k + 1) ⊆ treesLeOrder N := fun t' ht' ↦
    mem_treesLeOrder.mpr ((mem_treesLeOrder.mp ht').trans hkN)
  refine Finset.sum_subset hsub fun t' _ hnot ↦ ?_
  have hlt : k + 1 < t'.order := Nat.lt_of_not_ge fun hle ↦ hnot (mem_treesLeOrder.mpr hle)
  rw [coeff_hPowSMul, ite_eq_right (Nat.not_le_of_gt hlt), smul_zero, smul_zero]

/-- Composing with the zero outer character produces the zero formal series. -/
@[simp, grind =] theorem bseriesComposition_zero_right (f : E → E) (a : BSeriesMap) (y₀ : E) :
    bseriesComposition f a 0 y₀ = 0 := by
  ext (_ | k)
  · simp
  · simp [coeff_bseriesComposition_succ]

/-- Formal B-series composition is additive in the outer character `b`. -/
theorem bseriesComposition_add_right (f : E → E) (a b₁ b₂ : BSeriesMap) (y₀ : E) :
    bseriesComposition f a (b₁ + b₂) y₀ =
      bseriesComposition f a b₁ y₀ + bseriesComposition f a b₂ y₀ := by
  ext (_ | k)
  · simp [add_mul, add_smul]
  · simp only [coeff_bseriesComposition_succ, Pi.add_apply, add_smul, smul_add,
      Finset.sum_add_distrib, HahnSeries.coeff_add]
    abel

/-- Formal B-series composition is `ℝ`-homogeneous in the outer character `b`. -/
theorem bseriesComposition_smul_right (f : E → E) (a : BSeriesMap) (c : ℝ) (b : BSeriesMap)
    (y₀ : E) :
    bseriesComposition f a (c • b) y₀ = c • bseriesComposition f a b y₀ := by
  ext (_ | k)
  · simp [mul_assoc, mul_smul]
  · simp only [coeff_bseriesComposition_succ, Pi.smul_apply, smul_eq_mul, HahnSeries.coeff_smul,
      smul_add, Finset.smul_sum]
    congr 1
    · rw [mul_smul]
    · refine Finset.sum_congr rfl fun t' _ ↦ ?_
      rw [mul_smul, smul_comm]

/-- Formal B-series composition preserves subtraction in the outer character `b`. -/
theorem bseriesComposition_sub_right (f : E → E) (a b₁ b₂ : BSeriesMap) (y₀ : E) :
    bseriesComposition f a (b₁ - b₂) y₀ =
      bseriesComposition f a b₁ y₀ - bseriesComposition f a b₂ y₀ := by
  ext (_ | k)
  · simp [sub_mul, sub_smul]
  · simp only [coeff_bseriesComposition_succ, Pi.sub_apply, sub_smul, smul_sub,
      Finset.sum_sub_distrib, HahnSeries.coeff_sub]
    abel

/-- Composing on the inner argument with `butcherId` recovers `bseriesSeries f b y₀`. -/
@[simp, grind =] theorem bseriesComposition_butcherId_left (f : E → E) (b : BSeriesMap) (y₀ : E) :
    bseriesComposition f butcherId b y₀ = bseriesSeries f b y₀ := by
  ext (_ | k)
  · simp
  · rw [coeff_bseriesComposition_succ, bseriesSeries_butcherId, coeff_constSeries_succ, smul_zero,
      zero_add, coeff_bseriesSeries_succ]
    have hsub : treesOfOrder (k + 1) ⊆ treesLeOrder (k + 1) := fun t' ht' ↦
      mem_treesLeOrder.mpr (mem_treesOfOrder.mp ht').le
    rw [← Finset.sum_subset hsub (fun t' _ hnot ↦ by
      have hne : t'.order ≠ k + 1 := fun h ↦ hnot (mem_treesOfOrder.mpr h)
      rw [formalTaylorEval_constSeries, hPowSMul_constSeries,
        HahnSeries.coeff_single_of_ne (Ne.symm hne), smul_zero, smul_zero])]
    refine Finset.sum_congr rfl fun t' ht' ↦ ?_
    have hord : t'.order = k + 1 := mem_treesOfOrder.mp ht'
    rw [formalTaylorEval_constSeries, hPowSMul_constSeries, hord, HahnSeries.coeff_single_same]

/-- Composing on the outer argument with `butcherId` leaves `bseriesSeries f a y₀` unchanged. -/
@[simp, grind =] theorem bseriesComposition_butcherId_right (f : E → E) (a : BSeriesMap) (y₀ : E) :
    bseriesComposition f a butcherId y₀ = bseriesSeries f a y₀ := by
  ext (_ | k)
  · simp
  · simp [coeff_bseriesComposition_succ]

end BSeriesCompositionCarrier
end PaperLib.NumericalAnalysis.BSeries
