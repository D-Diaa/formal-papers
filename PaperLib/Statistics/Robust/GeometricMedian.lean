module

public import PaperLib.Statistics.Estimation.FrechetMean.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact

/-!
# Geometric Median Robustness, Hilbert-Space Existence, and Finite-Sample Breakdown

This module develops the variational, geometric, and finite-sample robustness theory of exact and
approximate geometric medians for finite samples in pseudometric spaces, normed spaces, and real
inner product spaces under standard Lean axioms:

1. **Unnormalized geometric median sum and approximate geometric medians**:
   `geometricMedianSum x y = ∑ i, dist y (x i)`, additive `ε`-approximate geometric medians
   `IsAddApproxGeometricMedian`, multiplicative `(1 + ε)`-approximate geometric medians
   `IsMulApproxGeometricMedian`, equivalence with `empiricalFrechetMedianSet` at `ε = 0`,
   reindexing, bijective-isometry, and translation equivariance, and conversion from multiplicative
   to additive slack against any exact median.
2. **Orthogonal projection contraction and existence in real inner product spaces**:
   Pythagorean contraction `geometricMedianSum_starProjection_le` onto any submodule with
   orthogonal projection containing the sample, strict contraction outside the submodule,
   localization of exact medians inside `Submodule.span ℝ (Set.range x)`, and unconditional
   existence `empiricalFrechetMedianSet_nonempty_of_innerProductSpace` in arbitrary (possibly
   infinite-dimensional and incomplete) real inner product spaces.
3. **Gross-corruption bounds for additive approximate geometric medians**:
   Linear and squared metric deviation bounds relative to any clean-subset anchor when fewer than
   half of the sample points are corrupted, together with normed-space specializations to the clean
   sample mean `(G.card : ℝ)⁻¹ • ∑ i ∈ G, x i` in both cardinality and corruption-ratio forms.
4. **Finite-sample replacement breakdown and sharpness witnesses**:
   Hamming corruption neighborhoods `hammingCorruptedWithin`, uniform replacement resilience
   `IsCorruptionResilientAt`, optimal `< 1 / 2` resilience for additive `ε`-approximate and exact
   geometric medians, majority-point capture and `≥ 1 / 2` breakdown (yielding the exact threshold
   `2 * m < Fintype.card ι` in nontrivial real inner product spaces), single-corruption sample-mean
   steering and `m = 1` breakdown of the sample mean, and `m = 1` breakdown of multiplicative
   `(1 + ε)`-approximate geometric medians for every `0 < ε`.

## Main declarations

* `ProbabilityTheory.geometricMedianSum`, `ProbabilityTheory.IsAddApproxGeometricMedian`,
  `ProbabilityTheory.IsMulApproxGeometricMedian`,
  `ProbabilityTheory.IsMulApproxGeometricMedian.isAddApproxGeometricMedian`: unnormalized distance
  sum, additive and multiplicative approximate geometric medians, and slack conversion.
* `ProbabilityTheory.geometricMedianSum_starProjection_le`,
  `ProbabilityTheory.geometricMedianSum_starProjection_lt`,
  `ProbabilityTheory.mem_submodule_of_mem_empiricalFrechetMedianSet`,
  `ProbabilityTheory.empiricalFrechetMedianSet_nonempty_of_innerProductSpace`: orthogonal
  projection contraction, subspace localization, and existence in real inner product spaces.
* `ProbabilityTheory.IsAddApproxGeometricMedian.card_sub_mul_dist_le`,
  `ProbabilityTheory.IsAddApproxGeometricMedian.dist_sq_le_of_corrupt_lt_good`,
  `ProbabilityTheory.IsAddApproxGeometricMedian.norm_sub_cleanMean_sq_le`,
  `ProbabilityTheory.IsAddApproxGeometricMedian.norm_sub_cleanMean_sq_le_of_div`: linear, squared,
  and clean-mean gross-corruption bounds.
* `ProbabilityTheory.hammingCorruptedWithin`, `ProbabilityTheory.IsCorruptionResilientAt`,
  `ProbabilityTheory.isCorruptionResilientAt_isAddApproxGeometricMedian`,
  `ProbabilityTheory.isCorruptionResilientAt_empiricalFrechetMedianSet_iff`,
  `ProbabilityTheory.not_isCorruptionResilientAt_sampleMean`,
  `ProbabilityTheory.not_isCorruptionResilientAt_isMulApproxGeometricMedian_zero`: replacement
  breakdown theory and sharpness witnesses.
-/

public section

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory

/-! ### 1. Unnormalized geometric median sum and approximate geometric medians -/

section ApproxGeometricMedian

variable {ι ι' X Y E : Type*}

/-- The unnormalized geometric median objective `y ↦ ∑ i, dist y (x i)` of a sample `x : ι → X`. -/
noncomputable def geometricMedianSum [Fintype ι] [PseudoMetricSpace X] (x : ι → X) (y : X) : ℝ :=
  ∑ i : ι, dist y (x i)

/-- Unapplied unfolding lemma for `ProbabilityTheory.geometricMedianSum`. -/
theorem geometricMedianSum_def [Fintype ι] [PseudoMetricSpace X] (x : ι → X) :
    geometricMedianSum x = fun y ↦ ∑ i : ι, dist y (x i) := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.geometricMedianSum`. -/
@[simp, grind =]
theorem geometricMedianSum_apply [Fintype ι] [PseudoMetricSpace X] (x : ι → X) (y : X) :
    geometricMedianSum x y = ∑ i : ι, dist y (x i) := (rfl)

/-- Nonnegativity of `ProbabilityTheory.geometricMedianSum`. -/
theorem geometricMedianSum_nonneg [Fintype ι] [PseudoMetricSpace X] (x : ι → X) (y : X) :
    0 ≤ geometricMedianSum x y :=
  Finset.sum_nonneg fun _ _ ↦ dist_nonneg

/-- Relation between `empiricalFrechetMedianFunction` and `geometricMedianSum`. -/
theorem empiricalFrechetMedianFunction_eq_inv_card_mul_geometricMedianSum
    [Fintype ι] [PseudoMetricSpace X] (x : ι → X) (y : X) :
    empiricalFrechetMedianFunction x y = (Fintype.card ι : ℝ)⁻¹ * geometricMedianSum x y := by
  rw [empiricalFrechetMedianFunction_def, geometricMedianSum_apply]

/-- Membership in `empiricalFrechetMedianSet x` is equivalent to minimizing `geometricMedianSum`. -/
theorem mem_empiricalFrechetMedianSet_iff_geometricMedianSum_le
    [Fintype ι] [PseudoMetricSpace X] {x : ι → X} {y : X} :
    y ∈ empiricalFrechetMedianSet x ↔ ∀ z : X, geometricMedianSum x y ≤ geometricMedianSum x z := by
  by_cases hι : IsEmpty ι
  · simp [empiricalFrechetMedianSet_of_isEmpty]
  · rw [not_isEmpty_iff] at hι
    simpa only [geometricMedianSum_apply] using
      (mem_empiricalFrechetMedianSet_iff_sum_le (x := x) (y := y))

/-- Reindexing a sample along an equivalence preserves `geometricMedianSum`. -/
theorem geometricMedianSum_comp_equiv [Fintype ι'] [Fintype ι] [PseudoMetricSpace X]
    (e : ι' ≃ ι) (x : ι → X) (y : X) :
    geometricMedianSum (x ∘ e) y = geometricMedianSum x y := by
  rw [geometricMedianSum_apply, geometricMedianSum_apply]
  exact e.sum_comp fun i ↦ dist y (x i)

/-- Applying an isometric equivalence preserves `geometricMedianSum`. -/
theorem geometricMedianSum_comp_isometryEquiv [Fintype ι] [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) (x : ι → X) (y : X) :
    geometricMedianSum (e ∘ x) (e y) = geometricMedianSum x y := by
  simp [geometricMedianSum_apply, e.dist_eq]

/-- Subtracting a constant vector preserves `geometricMedianSum`. -/
theorem geometricMedianSum_sub_const [Fintype ι] [SeminormedAddCommGroup E]
    (x : ι → E) (c y : E) :
    geometricMedianSum (fun i ↦ x i - c) (y - c) = geometricMedianSum x y := by
  simp [geometricMedianSum_apply]

/-- Additive `ε`-approximate geometric median predicate `0 ≤ ε ∧ ∀ z, F(y) ≤ F(z) + ε`. -/
def IsAddApproxGeometricMedian [Fintype ι] [PseudoMetricSpace X]
    (x : ι → X) (ε : ℝ) (y : X) : Prop :=
  0 ≤ ε ∧ ∀ z : X, geometricMedianSum x y ≤ geometricMedianSum x z + ε

/-- Unapplied unfolding lemma for `ProbabilityTheory.IsAddApproxGeometricMedian`. -/
theorem isAddApproxGeometricMedian_def [Fintype ι] [PseudoMetricSpace X] (x : ι → X) (ε : ℝ) :
    IsAddApproxGeometricMedian x ε =
      fun y ↦ 0 ≤ ε ∧ ∀ z : X, geometricMedianSum x y ≤ geometricMedianSum x z + ε := (rfl)

/-- Pointwise characterization of `ProbabilityTheory.IsAddApproxGeometricMedian`. -/
theorem isAddApproxGeometricMedian_iff [Fintype ι] [PseudoMetricSpace X]
    {x : ι → X} {ε : ℝ} {y : X} :
    IsAddApproxGeometricMedian x ε y ↔
      0 ≤ ε ∧ ∀ z : X, geometricMedianSum x y ≤ geometricMedianSum x z + ε := Iff.rfl

/-- Tolerance nonnegativity `0 ≤ ε` for an additive `ε`-approximate geometric median. -/
theorem IsAddApproxGeometricMedian.nonneg [Fintype ι] [PseudoMetricSpace X]
    {x : ι → X} {ε : ℝ} {y : X} (hy : IsAddApproxGeometricMedian x ε y) : 0 ≤ ε := hy.1

/-- Additive optimality inequality `geometricMedianSum x y ≤ geometricMedianSum x z + ε`. -/
theorem IsAddApproxGeometricMedian.le_add [Fintype ι] [PseudoMetricSpace X]
    {x : ι → X} {ε : ℝ} {y : X} (hy : IsAddApproxGeometricMedian x ε y) (z : X) :
    geometricMedianSum x y ≤ geometricMedianSum x z + ε := hy.2 z

/-- Monotonicity of `IsAddApproxGeometricMedian` in the additive tolerance `ε`. -/
theorem IsAddApproxGeometricMedian.mono [Fintype ι] [PseudoMetricSpace X]
    {x : ι → X} {ε₁ ε₂ : ℝ} {y : X}
    (hy : IsAddApproxGeometricMedian x ε₁ y) (hε : ε₁ ≤ ε₂) :
    IsAddApproxGeometricMedian x ε₂ y :=
  ⟨hy.1.trans hε, fun z ↦ by linarith [hy.2 z]⟩

/-- At tolerance `ε = 0`, `IsAddApproxGeometricMedian` coincides with
`empiricalFrechetMedianSet`. -/
theorem isAddApproxGeometricMedian_zero_iff [Fintype ι] [PseudoMetricSpace X]
    {x : ι → X} {y : X} :
    IsAddApproxGeometricMedian x 0 y ↔ y ∈ empiricalFrechetMedianSet x := by
  rw [isAddApproxGeometricMedian_iff, mem_empiricalFrechetMedianSet_iff_geometricMedianSum_le]
  simp

/-- Every exact empirical Fréchet median is an additive `ε`-approximate median for `0 ≤ ε`. -/
theorem IsAddApproxGeometricMedian.of_mem_empiricalFrechetMedianSet
    [Fintype ι] [PseudoMetricSpace X] {x : ι → X} {y : X}
    (hy : y ∈ empiricalFrechetMedianSet x) {ε : ℝ} (hε : 0 ≤ ε) :
    IsAddApproxGeometricMedian x ε y :=
  (isAddApproxGeometricMedian_zero_iff.mpr hy).mono hε

/-- Equivariance of `IsAddApproxGeometricMedian` under an isometric equivalence. -/
theorem IsAddApproxGeometricMedian.map_isometryEquiv [Fintype ι] [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) {x : ι → X} {ε : ℝ} {y : X}
    (hy : IsAddApproxGeometricMedian x ε y) :
    IsAddApproxGeometricMedian (e ∘ x) ε (e y) := by
  refine ⟨hy.1, fun w ↦ ?_⟩
  obtain ⟨z, rfl⟩ := e.surjective w
  rw [geometricMedianSum_comp_isometryEquiv, geometricMedianSum_comp_isometryEquiv]
  exact hy.2 z

/-- Translation invariance of `IsAddApproxGeometricMedian` under subtracting a constant vector. -/
theorem isAddApproxGeometricMedian_sub_const [Fintype ι] [SeminormedAddCommGroup E]
    (x : ι → E) (c : E) (ε : ℝ) (y : E) :
    IsAddApproxGeometricMedian (fun i ↦ x i - c) ε (y - c) ↔
      IsAddApproxGeometricMedian x ε y := by
  refine ⟨fun ⟨hε, h⟩ ↦ ⟨hε, fun z ↦ ?_⟩, fun ⟨hε, h⟩ ↦ ⟨hε, fun z ↦ ?_⟩⟩
  · have hz := h (z - c)
    rwa [geometricMedianSum_sub_const, geometricMedianSum_sub_const] at hz
  · have hz := h (z + c)
    rwa [← geometricMedianSum_sub_const x c y,
      ← geometricMedianSum_sub_const x c (z + c), add_sub_cancel_right] at hz

/-- Multiplicative `(1 + ε)`-approximate geometric median predicate
`0 ≤ ε ∧ ∀ z, F(y) ≤ (1 + ε) * F(z)`. -/
def IsMulApproxGeometricMedian [Fintype ι] [PseudoMetricSpace X]
    (x : ι → X) (ε : ℝ) (y : X) : Prop :=
  0 ≤ ε ∧ ∀ z : X, geometricMedianSum x y ≤ (1 + ε) * geometricMedianSum x z

/-- Unapplied unfolding lemma for `ProbabilityTheory.IsMulApproxGeometricMedian`. -/
theorem isMulApproxGeometricMedian_def [Fintype ι] [PseudoMetricSpace X] (x : ι → X) (ε : ℝ) :
    IsMulApproxGeometricMedian x ε =
      fun y ↦ 0 ≤ ε ∧ ∀ z : X, geometricMedianSum x y ≤ (1 + ε) * geometricMedianSum x z := (rfl)

/-- Pointwise characterization of `ProbabilityTheory.IsMulApproxGeometricMedian`. -/
theorem isMulApproxGeometricMedian_iff [Fintype ι] [PseudoMetricSpace X]
    {x : ι → X} {ε : ℝ} {y : X} :
    IsMulApproxGeometricMedian x ε y ↔
      0 ≤ ε ∧ ∀ z : X, geometricMedianSum x y ≤ (1 + ε) * geometricMedianSum x z := Iff.rfl

/-- Tolerance nonnegativity `0 ≤ ε` for a multiplicative `(1 + ε)`-approximate geometric median. -/
theorem IsMulApproxGeometricMedian.nonneg [Fintype ι] [PseudoMetricSpace X]
    {x : ι → X} {ε : ℝ} {y : X} (hy : IsMulApproxGeometricMedian x ε y) : 0 ≤ ε := hy.1

/-- Monotonicity of `IsMulApproxGeometricMedian` in the relative tolerance `ε`. -/
theorem IsMulApproxGeometricMedian.mono [Fintype ι] [PseudoMetricSpace X]
    {x : ι → X} {ε₁ ε₂ : ℝ} {y : X}
    (hy : IsMulApproxGeometricMedian x ε₁ y) (hε : ε₁ ≤ ε₂) :
    IsMulApproxGeometricMedian x ε₂ y :=
  ⟨hy.1.trans hε, fun z ↦ (hy.2 z).trans
    (mul_le_mul_of_nonneg_right (by linarith) (geometricMedianSum_nonneg x z))⟩

/-- At tolerance `ε = 0`, `IsMulApproxGeometricMedian` coincides with
`empiricalFrechetMedianSet`. -/
theorem isMulApproxGeometricMedian_zero_iff [Fintype ι] [PseudoMetricSpace X]
    {x : ι → X} {y : X} :
    IsMulApproxGeometricMedian x 0 y ↔ y ∈ empiricalFrechetMedianSet x := by
  rw [isMulApproxGeometricMedian_iff, mem_empiricalFrechetMedianSet_iff_geometricMedianSum_le]
  simp

/-- Every exact empirical Fréchet median is a multiplicative `(1 + ε)`-approximate median. -/
theorem IsMulApproxGeometricMedian.of_mem_empiricalFrechetMedianSet
    [Fintype ι] [PseudoMetricSpace X] {x : ι → X} {y : X}
    (hy : y ∈ empiricalFrechetMedianSet x) {ε : ℝ} (hε : 0 ≤ ε) :
    IsMulApproxGeometricMedian x ε y :=
  (isMulApproxGeometricMedian_zero_iff.mpr hy).mono hε

/-- Characterization of `IsMulApproxGeometricMedian` against any exact median `yStar`. -/
theorem isMulApproxGeometricMedian_iff_of_mem_empiricalFrechetMedianSet
    [Fintype ι] [PseudoMetricSpace X] {x : ι → X} {ε : ℝ} {y yStar : X}
    (hyStar : yStar ∈ empiricalFrechetMedianSet x) :
    IsMulApproxGeometricMedian x ε y ↔
      0 ≤ ε ∧ geometricMedianSum x y ≤ (1 + ε) * geometricMedianSum x yStar := by
  refine ⟨fun hy ↦ ⟨hy.1, hy.2 yStar⟩, fun ⟨hε, hy⟩ ↦ ⟨hε, fun z ↦ hy.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_left
    (mem_empiricalFrechetMedianSet_iff_geometricMedianSum_le.mp hyStar z) (by linarith)

/-- Every `(1 + ε)`-multiplicative geometric median is an additive approximate median with slack
`ε * geometricMedianSum x yStar` for any exact median `yStar`. -/
theorem IsMulApproxGeometricMedian.isAddApproxGeometricMedian
    [Fintype ι] [PseudoMetricSpace X] {x : ι → X} {ε : ℝ} {y yStar : X}
    (hy : IsMulApproxGeometricMedian x ε y) (hyStar : yStar ∈ empiricalFrechetMedianSet x) :
    IsAddApproxGeometricMedian x (ε * geometricMedianSum x yStar) y := by
  refine ⟨mul_nonneg hy.1 (geometricMedianSum_nonneg x yStar), fun z ↦ ?_⟩
  have hmin := mem_empiricalFrechetMedianSet_iff_geometricMedianSum_le.mp hyStar z
  linarith [hy.2 yStar]

end ApproxGeometricMedian

/-! ### 2. Orthogonal projection reduction and existence in real inner product spaces -/

section InnerProductExistence

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_sub_sq_eq_starProjection_add_sq
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] {w : E} (hw : w ∈ K) (y : E) :
    ‖y - w‖ ^ 2 = ‖y - K.starProjection y‖ ^ 2 + ‖K.starProjection y - w‖ ^ 2 := by
  have hmem : K.starProjection y - w ∈ K := K.sub_mem (K.starProjection_apply_mem y) hw
  have horth : @inner ℝ E _ (y - K.starProjection y) (K.starProjection y - w) = 0 :=
    K.starProjection_inner_eq_zero y (K.starProjection y - w) hmem
  have hdecomp : y - w = (y - K.starProjection y) + (K.starProjection y - w) := by abel
  rw [hdecomp, norm_add_sq_real, horth]; ring

private lemma dist_starProjection_le (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    {w : E} (hw : w ∈ K) (y : E) : dist (K.starProjection y) w ≤ dist y w := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖K.starProjection y - w‖ ^ 2 ≤ ‖y - w‖ ^ 2 := by
    rw [norm_sub_sq_eq_starProjection_add_sq K hw y]
    linarith [sq_nonneg ‖y - K.starProjection y‖]
  nlinarith [norm_nonneg (K.starProjection y - w), norm_nonneg (y - w)]

private lemma dist_starProjection_lt (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    {w : E} (hw : w ∈ K) {y : E} (hy : y ∉ K) : dist (K.starProjection y) w < dist y w := by
  rw [dist_eq_norm, dist_eq_norm]
  have hne : y - K.starProjection y ≠ 0 := fun hsub ↦
    hy (K.starProjection_eq_self_iff.mp (sub_eq_zero.mp hsub).symm)
  have hpos : 0 < ‖y - K.starProjection y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hsq : ‖K.starProjection y - w‖ ^ 2 < ‖y - w‖ ^ 2 := by
    rw [norm_sub_sq_eq_starProjection_add_sq K hw y]; linarith
  nlinarith [norm_nonneg (K.starProjection y - w), norm_nonneg (y - w)]

/-- Orthogonal projection onto any submodule `K` containing the sample does not increase
`geometricMedianSum`. -/
theorem geometricMedianSum_starProjection_le
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] {x : ι → E}
    (hK : ∀ i, x i ∈ K) (y : E) :
    geometricMedianSum x (K.starProjection y) ≤ geometricMedianSum x y :=
  Finset.sum_le_sum fun i _ ↦ dist_starProjection_le K (hK i) y

/-- For a nonempty sample contained in `K`, orthogonal projection onto `K` strictly decreases
`geometricMedianSum` at every `y ∉ K`. -/
theorem geometricMedianSum_starProjection_lt [Nonempty ι]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] {x : ι → E}
    (hK : ∀ i, x i ∈ K) {y : E} (hy : y ∉ K) :
    geometricMedianSum x (K.starProjection y) < geometricMedianSum x y :=
  Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
    dist_starProjection_lt K (hK i) hy

/-- Every exact empirical geometric median of a nonempty sample contained in `K` lies in `K`. -/
theorem mem_submodule_of_mem_empiricalFrechetMedianSet [Nonempty ι]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] {x : ι → E}
    (hK : ∀ i, x i ∈ K) {y : E} (hy : y ∈ empiricalFrechetMedianSet x) : y ∈ K := by
  by_contra hyK
  exact (geometricMedianSum_starProjection_lt K hK hyK).not_ge
    (mem_empiricalFrechetMedianSet_iff_geometricMedianSum_le.mp hy (K.starProjection y))

/-- Every exact empirical geometric median of a nonempty sample in a real inner product space lies
in `Submodule.span ℝ (Set.range x)`. -/
theorem mem_span_range_of_mem_empiricalFrechetMedianSet [Nonempty ι]
    {x : ι → E} {y : E} (hy : y ∈ empiricalFrechetMedianSet x) :
    y ∈ Submodule.span ℝ (Set.range x) := by
  let K : Submodule ℝ E := Submodule.span ℝ (Set.range x)
  have : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  have : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  exact mem_submodule_of_mem_empiricalFrechetMedianSet K
    (fun i ↦ Submodule.subset_span ⟨i, rfl⟩) hy

/-- Every finite sample in a real inner product space admits an exact empirical geometric median,
without completeness or finite-dimensionality assumptions on `E`. -/
theorem empiricalFrechetMedianSet_nonempty_of_innerProductSpace (x : ι → E) :
    (empiricalFrechetMedianSet x).Nonempty := by
  by_cases hι : IsEmpty ι
  · exact ⟨0, by simp [empiricalFrechetMedianSet_of_isEmpty]⟩
  · rw [not_isEmpty_iff] at hι
    obtain ⟨i₀⟩ := hι
    let K : Submodule ℝ E := Submodule.span ℝ (Set.range x)
    have : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
    have : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
    have : ProperSpace K := FiniteDimensional.proper ℝ K
    let g : K → ℝ := fun v ↦ geometricMedianSum x (v : E)
    have hg_cont : Continuous g := by
      change Continuous fun v : K ↦ ∑ i : ι, dist (v : E) (x i)
      fun_prop
    let R : ℝ := g 0 + ‖x i₀‖
    have hR : 0 ≤ R := add_nonneg (geometricMedianSum_nonneg x 0) (norm_nonneg _)
    have h0B : (0 : K) ∈ Metric.closedBall (0 : K) R := by simp [hR]
    obtain ⟨v₀, -, hv₀_min⟩ :=
      (isCompact_closedBall (0 : K) R).exists_isMinOn ⟨0, h0B⟩ hg_cont.continuousOn
    refine ⟨(v₀ : E), mem_empiricalFrechetMedianSet_iff_geometricMedianSum_le.mpr fun z ↦ ?_⟩
    let vz : K := ⟨K.starProjection z, K.starProjection_apply_mem z⟩
    have hv₀_le_vz : g v₀ ≤ g vz := by
      by_cases hvz : vz ∈ Metric.closedBall (0 : K) R
      · exact hv₀_min hvz
      · have hgt : R < ‖vz‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hvz
        have hi₀_le : ‖(vz : E) - x i₀‖ ≤ g vz := by
          simpa [g, geometricMedianSum_apply, dist_eq_norm] using
            Finset.single_le_sum (f := fun i ↦ dist (vz : E) (x i))
              (fun _ _ ↦ dist_nonneg) (Finset.mem_univ i₀)
        have htri : ‖(vz : E)‖ - ‖x i₀‖ ≤ ‖(vz : E) - x i₀‖ := norm_sub_norm_le (vz : E) (x i₀)
        have hv₀_le_0 : g v₀ ≤ g 0 := hv₀_min h0B
        have hnorm_eq : ‖(vz : E)‖ = ‖vz‖ := rfl
        linarith
    exact hv₀_le_vz.trans
      (geometricMedianSum_starProjection_le K (fun i ↦ Submodule.subset_span ⟨i, rfl⟩) z)

/-- Existence of an additive `ε`-approximate geometric median in a real inner product space. -/
theorem exists_isAddApproxGeometricMedian_of_innerProductSpace
    (x : ι → E) {ε : ℝ} (hε : 0 ≤ ε) : ∃ y : E, IsAddApproxGeometricMedian x ε y :=
  let ⟨y, hy⟩ := empiricalFrechetMedianSet_nonempty_of_innerProductSpace x
  ⟨y, IsAddApproxGeometricMedian.of_mem_empiricalFrechetMedianSet hy hε⟩

/-- Existence of a multiplicative `(1 + ε)`-approximate geometric median in a real inner product
space. -/
theorem exists_isMulApproxGeometricMedian_of_innerProductSpace
    (x : ι → E) {ε : ℝ} (hε : 0 ≤ ε) : ∃ y : E, IsMulApproxGeometricMedian x ε y :=
  let ⟨y, hy⟩ := empiricalFrechetMedianSet_nonempty_of_innerProductSpace x
  ⟨y, IsMulApproxGeometricMedian.of_mem_empiricalFrechetMedianSet hy hε⟩

end InnerProductExistence

/-! ### 3. Gross-corruption bounds for additive approximate geometric medians -/

section CorruptionBounds

variable {ι X E : Type*} [Fintype ι] [DecidableEq ι]

private lemma sum_univ_eq_add_of_partition {M : Type*} [AddCommMonoid M]
    {G B : Finset ι} (hdisj : Disjoint G B) (hcov : G ∪ B = Finset.univ) (f : ι → M) :
    (∑ i : ι, f i) = (∑ i ∈ G, f i) + ∑ i ∈ B, f i := by
  rw [← hcov, Finset.sum_union hdisj]

/-- Linear gross-corruption inequality for an additive `ε`-approximate geometric median relative
to any partition `G ∪ B = Finset.univ` and any anchor `z : X`. -/
theorem IsAddApproxGeometricMedian.card_sub_mul_dist_le [PseudoMetricSpace X]
    {G B : Finset ι} (hdisj : Disjoint G B) (hcov : G ∪ B = Finset.univ)
    {x : ι → X} {ε : ℝ} {y : X} (hy : IsAddApproxGeometricMedian x ε y) (z : X) :
    ((G.card : ℝ) - B.card) * dist y z ≤ 2 * (∑ i ∈ G, dist (x i) z) + ε := by
  have hG : (G.card : ℝ) * dist y z - ∑ i ∈ G, dist (x i) z ≤ ∑ i ∈ G, dist y (x i) := by
    have hsum : (∑ i ∈ G, (dist y z - dist (x i) z)) ≤ ∑ i ∈ G, dist y (x i) :=
      Finset.sum_le_sum fun i _ ↦ by linarith [dist_triangle y (x i) z]
    simpa [Finset.sum_sub_distrib, nsmul_eq_mul] using hsum
  have hB : (∑ i ∈ B, dist (x i) z) - (B.card : ℝ) * dist y z ≤ ∑ i ∈ B, dist y (x i) := by
    have hsum : (∑ i ∈ B, (dist (x i) z - dist y z)) ≤ ∑ i ∈ B, dist y (x i) :=
      Finset.sum_le_sum fun i _ ↦ by linarith [dist_triangle (x i) y z, dist_comm (x i) y]
    simpa [Finset.sum_sub_distrib, nsmul_eq_mul] using hsum
  have hy_split : geometricMedianSum x y = (∑ i ∈ G, dist y (x i)) + ∑ i ∈ B, dist y (x i) := by
    rw [geometricMedianSum_apply, sum_univ_eq_add_of_partition hdisj hcov]
  have hz_split : geometricMedianSum x z = (∑ i ∈ G, dist (x i) z) + ∑ i ∈ B, dist (x i) z := by
    rw [geometricMedianSum_apply, sum_univ_eq_add_of_partition hdisj hcov]
    simp [dist_comm z]
  linarith [hy.le_add z]

/-- Divided linear gross-corruption bound when `B.card < G.card`. -/
theorem IsAddApproxGeometricMedian.dist_le_of_corrupt_lt_good [PseudoMetricSpace X]
    {G B : Finset ι} (hdisj : Disjoint G B) (hcov : G ∪ B = Finset.univ) (hBG : B.card < G.card)
    {x : ι → X} {ε : ℝ} {y : X} (hy : IsAddApproxGeometricMedian x ε y) (z : X) :
    dist y z ≤ (2 * (∑ i ∈ G, dist (x i) z) + ε) / ((G.card : ℝ) - B.card) := by
  have hpos : (0 : ℝ) < (G.card : ℝ) - B.card := sub_pos.mpr (Nat.cast_lt.mpr hBG)
  rw [le_div_iff₀ hpos, mul_comm]
  exact hy.card_sub_mul_dist_le hdisj hcov z

/-- Squared gross-corruption bound relative to any anchor `z : X` when `B.card < G.card`. -/
theorem IsAddApproxGeometricMedian.dist_sq_le_of_corrupt_lt_good [PseudoMetricSpace X]
    {G B : Finset ι} (hdisj : Disjoint G B) (hcov : G ∪ B = Finset.univ) (hBG : B.card < G.card)
    {x : ι → X} {ε : ℝ} {y : X} (hy : IsAddApproxGeometricMedian x ε y) (z : X) :
    dist y z ^ 2 ≤
      8 * G.card / ((G.card : ℝ) - B.card) ^ 2 * (∑ i ∈ G, dist (x i) z ^ 2) +
        2 * ε ^ 2 / ((G.card : ℝ) - B.card) ^ 2 := by
  set D : ℝ := (G.card : ℝ) - B.card
  set S : ℝ := ∑ i ∈ G, dist (x i) z
  have hD : 0 < D := sub_pos.mpr (Nat.cast_lt.mpr hBG)
  have hsq1 : (D * dist y z) ^ 2 ≤ (2 * S + ε) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hD.le dist_nonneg) (hy.card_sub_mul_dist_le hdisj hcov z) 2
  have hsq2 : (2 * S + ε) ^ 2 ≤ 8 * S ^ 2 + 2 * ε ^ 2 := by nlinarith [sq_nonneg (2 * S - ε)]
  have hcs : S ^ 2 ≤ (G.card : ℝ) * ∑ i ∈ G, dist (x i) z ^ 2 := by
    simpa [S] using Finset.sum_mul_sq_le_sq_mul_sq G (fun _ ↦ (1 : ℝ)) (fun i ↦ dist (x i) z)
  have hdiv : dist y z ^ 2 ≤
      (8 * G.card * (∑ i ∈ G, dist (x i) z ^ 2) + 2 * ε ^ 2) / D ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hD)).mpr (by nlinarith)
  exact hdiv.trans_eq (by ring)

/-- Squared gross-corruption bound around the clean sample mean
`(G.card : ℝ)⁻¹ • ∑ i ∈ G, x i` in a normed ℝ-vector space (cardinality form). -/
theorem IsAddApproxGeometricMedian.norm_sub_cleanMean_sq_le
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {G B : Finset ι} (hdisj : Disjoint G B) (hcov : G ∪ B = Finset.univ) (hBG : B.card < G.card)
    {x : ι → E} {ε : ℝ} {y : E} (hy : IsAddApproxGeometricMedian x ε y) :
    ‖y - (G.card : ℝ)⁻¹ • ∑ i ∈ G, x i‖ ^ 2 ≤
      8 * G.card / ((G.card : ℝ) - B.card) ^ 2 *
        (∑ i ∈ G, ‖x i - (G.card : ℝ)⁻¹ • ∑ j ∈ G, x j‖ ^ 2) +
        2 * ε ^ 2 / ((G.card : ℝ) - B.card) ^ 2 := by
  simpa only [dist_eq_norm] using
    hy.dist_sq_le_of_corrupt_lt_good hdisj hcov hBG ((G.card : ℝ)⁻¹ • ∑ i ∈ G, x i)

/-- Squared gross-corruption bound around the clean sample mean in corruption-ratio form with
`α = (B.card : ℝ) / G.card`. -/
theorem IsAddApproxGeometricMedian.norm_sub_cleanMean_sq_le_of_div
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {G B : Finset ι} (hdisj : Disjoint G B) (hcov : G ∪ B = Finset.univ) (hBG : B.card < G.card)
    {x : ι → E} {ε : ℝ} {y : E} (hy : IsAddApproxGeometricMedian x ε y) :
    ‖y - (G.card : ℝ)⁻¹ • ∑ i ∈ G, x i‖ ^ 2 ≤
      8 / ((G.card : ℝ) * (1 - (B.card : ℝ) / G.card) ^ 2) *
        (∑ i ∈ G, ‖x i - (G.card : ℝ)⁻¹ • ∑ j ∈ G, x j‖ ^ 2) +
        2 * ε ^ 2 / ((G.card : ℝ) ^ 2 * (1 - (B.card : ℝ) / G.card) ^ 2) := by
  have hGne : (G.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt hBG)).ne'
  have hsub : (G.card : ℝ) - B.card = (G.card : ℝ) * (1 - (B.card : ℝ) / G.card) := by
    field_simp [hGne]
  refine (hy.norm_sub_cleanMean_sq_le hdisj hcov hBG).trans_eq ?_
  rw [hsub, mul_pow]
  field_simp [hGne]

/-- Monotone corruption-ratio form of the clean-mean bound for any `α < 1` upper-bounding
`(B.card : ℝ) / G.card`. -/
theorem IsAddApproxGeometricMedian.norm_sub_cleanMean_sq_le_of_ratio_le
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {G B : Finset ι} (hdisj : Disjoint G B) (hcov : G ∪ B = Finset.univ) (hG : G.Nonempty)
    {α : ℝ} (hα : (B.card : ℝ) / G.card ≤ α) (hα1 : α < 1)
    {x : ι → E} {ε : ℝ} {y : E} (hy : IsAddApproxGeometricMedian x ε y) :
    ‖y - (G.card : ℝ)⁻¹ • ∑ i ∈ G, x i‖ ^ 2 ≤
      8 / ((G.card : ℝ) * (1 - α) ^ 2) *
        (∑ i ∈ G, ‖x i - (G.card : ℝ)⁻¹ • ∑ j ∈ G, x j‖ ^ 2) +
        2 * ε ^ 2 / ((G.card : ℝ) ^ 2 * (1 - α) ^ 2) := by
  have hGpos : (0 : ℝ) < G.card := Nat.cast_pos.mpr hG.card_pos
  have hBG : B.card < G.card := Nat.cast_lt.mp ((div_lt_one hGpos).mp (hα.trans_lt hα1))
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hsq : (1 - α) ^ 2 ≤ (1 - (B.card : ℝ) / G.card) ^ 2 :=
    pow_le_pow_left₀ h1α.le (by linarith) 2
  refine (hy.norm_sub_cleanMean_sq_le_of_div hdisj hcov hBG).trans ?_
  have hsum_nn : 0 ≤ ∑ i ∈ G, ‖x i - (G.card : ℝ)⁻¹ • ∑ j ∈ G, x j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : 8 / ((G.card : ℝ) * (1 - (B.card : ℝ) / G.card) ^ 2) ≤
      8 / ((G.card : ℝ) * (1 - α) ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hsq hGpos.le)
  have h2 : 2 * ε ^ 2 / ((G.card : ℝ) ^ 2 * (1 - (B.card : ℝ) / G.card) ^ 2) ≤
      2 * ε ^ 2 / ((G.card : ℝ) ^ 2 * (1 - α) ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hsq (sq_nonneg _))
  exact add_le_add (mul_le_mul_of_nonneg_right h1 hsum_nn) h2

end CorruptionBounds

/-! ### 4. Finite-sample replacement breakdown and sharpness witnesses -/

section Breakdown

variable {ι X E : Type*}

/-- The finite-sample replacement neighborhood of samples obtained from `x` by modifying at most
`m` coordinates. -/
def hammingCorruptedWithin (x : ι → X) (m : ℕ) : Set (ι → X) :=
  {z | ∃ B : Finset ι, B.card ≤ m ∧ ∀ i ∉ B, z i = x i}

/-- Unfolding lemma for `ProbabilityTheory.hammingCorruptedWithin`. -/
theorem hammingCorruptedWithin_def (x : ι → X) (m : ℕ) :
    hammingCorruptedWithin x m = {z | ∃ B : Finset ι, B.card ≤ m ∧ ∀ i ∉ B, z i = x i} := (rfl)

/-- Membership characterization for `ProbabilityTheory.hammingCorruptedWithin`. -/
theorem mem_hammingCorruptedWithin_iff {x z : ι → X} {m : ℕ} :
    z ∈ hammingCorruptedWithin x m ↔ ∃ B : Finset ι, B.card ≤ m ∧ ∀ i ∉ B, z i = x i := Iff.rfl

/-- The uncorrupted sample `x` belongs to `hammingCorruptedWithin x m` for every `m`. -/
theorem self_mem_hammingCorruptedWithin (x : ι → X) (m : ℕ) :
    x ∈ hammingCorruptedWithin x m := ⟨∅, by simp⟩

/-- At budget `m = 0`, `hammingCorruptedWithin x 0` reduces to `{x}`. -/
theorem mem_hammingCorruptedWithin_zero_iff {x z : ι → X} :
    z ∈ hammingCorruptedWithin x 0 ↔ z = x := by
  refine ⟨fun ⟨B, hB, hz⟩ ↦ funext fun i ↦ ?_, fun h ↦ h ▸ self_mem_hammingCorruptedWithin x 0⟩
  exact hz i (by simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hB)])

/-- Monotonicity of `hammingCorruptedWithin` in the corruption budget `m`. -/
theorem hammingCorruptedWithin_mono {x : ι → X} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    hammingCorruptedWithin x m₁ ⊆ hammingCorruptedWithin x m₂ :=
  fun _ ⟨B, hB, hz⟩ ↦ ⟨B, hB.trans hm, hz⟩

/-- Donoho–Huber finite-sample replacement resilience: a set-valued estimator `T : (ι → X) → Set X`
is corruption-resilient at `x` up to `m` replacements if all outputs on `m`-corrupted samples stay
within a uniform finite distance `R` of all uncorrupted outputs. -/
def IsCorruptionResilientAt [PseudoMetricSpace X]
    (T : (ι → X) → Set X) (x : ι → X) (m : ℕ) : Prop :=
  ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ hammingCorruptedWithin x m, ∀ y ∈ T z, ∀ y₀ ∈ T x, dist y y₀ ≤ R

/-- Unapplied unfolding lemma for `ProbabilityTheory.IsCorruptionResilientAt`. -/
theorem isCorruptionResilientAt_def [PseudoMetricSpace X] (T : (ι → X) → Set X) (x : ι → X) :
    IsCorruptionResilientAt T x =
      fun m ↦ ∃ R : ℝ, 0 ≤ R ∧
        ∀ z ∈ hammingCorruptedWithin x m, ∀ y ∈ T z, ∀ y₀ ∈ T x, dist y y₀ ≤ R := (rfl)

/-- Pointwise characterization of `ProbabilityTheory.IsCorruptionResilientAt`. -/
theorem isCorruptionResilientAt_iff [PseudoMetricSpace X]
    {T : (ι → X) → Set X} {x : ι → X} {m : ℕ} :
    IsCorruptionResilientAt T x m ↔
      ∃ R : ℝ, 0 ≤ R ∧
        ∀ z ∈ hammingCorruptedWithin x m, ∀ y ∈ T z, ∀ y₀ ∈ T x, dist y y₀ ≤ R := Iff.rfl

/-- Antitonicity of `IsCorruptionResilientAt` in the corruption count `m`. -/
theorem IsCorruptionResilientAt.anti_corruption [PseudoMetricSpace X]
    {T : (ι → X) → Set X} {x : ι → X} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (h : IsCorruptionResilientAt T x m₂) : IsCorruptionResilientAt T x m₁ :=
  let ⟨R, hR, hbound⟩ := h
  ⟨R, hR, fun z hz ↦ hbound z (hammingCorruptedWithin_mono hm hz)⟩

/-- Monotonicity of `IsCorruptionResilientAt` under pointwise shrinking of the estimator. -/
theorem IsCorruptionResilientAt.mono_set [PseudoMetricSpace X]
    {T₁ T₂ : (ι → X) → Set X} {x : ι → X} {m : ℕ} (hsub : ∀ z, T₁ z ⊆ T₂ z)
    (h : IsCorruptionResilientAt T₂ x m) : IsCorruptionResilientAt T₁ x m :=
  let ⟨R, hR, hbound⟩ := h
  ⟨R, hR, fun z hz y hy y₀ hy₀ ↦ hbound z hz y (hsub z hy) y₀ (hsub x hy₀)⟩

/-- Optimal `< 1 / 2` corruption resilience of additive `ε`-approximate geometric medians when
`2 * m < Fintype.card ι` and `0 ≤ ε`. -/
theorem isCorruptionResilientAt_isAddApproxGeometricMedian
    [Fintype ι] [PseudoMetricSpace X] (x : ι → X) {m : ℕ} (hm : 2 * m < Fintype.card ι)
    {ε : ℝ} (hε : 0 ≤ ε) :
    IsCorruptionResilientAt (fun z ↦ {y | IsAddApproxGeometricMedian z ε y}) x m := by
  classical
  have hpos : 0 < Fintype.card ι := by omega
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hpos
  let a : X := x i₀
  let S₀ : ℝ := ∑ i : ι, dist (x i) a
  refine ⟨4 * S₀ + 2 * ε, by positivity, fun z hz y hy y₀ hy₀ ↦ ?_⟩
  obtain ⟨B, hBcard, hzB⟩ := hz
  let G : Finset ι := Finset.univ \ B
  have hdisj : Disjoint G B := Finset.sdiff_disjoint
  have hcov : G ∪ B = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ B)
  have hcard_sum : G.card + B.card = Fintype.card ι := by
    rw [← Finset.card_union_of_disjoint hdisj, hcov, Finset.card_univ]
  have hdiff_ge_one : (1 : ℝ) ≤ (G.card : ℝ) - B.card := by
    have hcast : (B.card : ℝ) + 1 ≤ G.card := by exact_mod_cast (show B.card + 1 ≤ G.card by omega)
    linarith
  have hy_lin := IsAddApproxGeometricMedian.card_sub_mul_dist_le hdisj hcov hy a
  have hG_sum_le : (∑ i ∈ G, dist (z i) a) ≤ S₀ := by
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [hzB i (Finset.mem_sdiff.mp hi).2]]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ dist_nonneg
  have hya : dist y a ≤ 2 * S₀ + ε := by
    linarith [mul_le_mul_of_nonneg_right hdiff_ge_one (dist_nonneg (x := y) (y := a))]
  have hy₀_lin := IsAddApproxGeometricMedian.card_sub_mul_dist_le
    (G := Finset.univ) (B := ∅) (by simp) (by simp) hy₀ a
  have hcard_ge_one : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hpos
  have hy₀a : dist y₀ a ≤ 2 * S₀ + ε := by
    have hmul : 1 * dist y₀ a ≤
        (((Finset.univ : Finset ι).card : ℝ) - (∅ : Finset ι).card) * dist y₀ a := by
      simpa using mul_le_mul_of_nonneg_right hcard_ge_one (dist_nonneg (x := y₀) (y := a))
    linarith [hy₀_lin]
  linarith [dist_triangle_right y y₀ a]

/-- Optimal `< 1 / 2` corruption resilience of `empiricalFrechetMedianSet` when
`2 * m < Fintype.card ι`. -/
theorem isCorruptionResilientAt_empiricalFrechetMedianSet
    [Fintype ι] [PseudoMetricSpace X] (x : ι → X) {m : ℕ} (hm : 2 * m < Fintype.card ι) :
    IsCorruptionResilientAt empiricalFrechetMedianSet x m :=
  (isCorruptionResilientAt_isAddApproxGeometricMedian x hm le_rfl).mono_set
    fun _ _ hy ↦ isAddApproxGeometricMedian_zero_iff.mpr hy

/-- Majority-point capture: if `G ∪ B = Finset.univ` is a disjoint partition with
`G.card ≤ B.card` and `z i = p` on `B`, then `p ∈ empiricalFrechetMedianSet z`. -/
theorem mem_empiricalFrechetMedianSet_of_majority [Fintype ι] [DecidableEq ι]
    [PseudoMetricSpace X] {G B : Finset ι} (hdisj : Disjoint G B) (hcov : G ∪ B = Finset.univ)
    (hGB : G.card ≤ B.card) {z : ι → X} {p : X} (hp : ∀ i ∈ B, z i = p) :
    p ∈ empiricalFrechetMedianSet z := by
  rw [mem_empiricalFrechetMedianSet_iff_geometricMedianSum_le]
  intro w
  have hpB : (∑ i ∈ B, dist p (z i)) = 0 := Finset.sum_eq_zero fun i hi ↦ by simp [hp i hi]
  have hwB : (∑ i ∈ B, dist w (z i)) = (B.card : ℝ) * dist p w := by
    have hcongr : (∑ i ∈ B, dist w (z i)) = ∑ _i ∈ B, dist p w :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hp i hi, dist_comm]
    simpa [nsmul_eq_mul] using hcongr
  have hpG : (∑ i ∈ G, dist p (z i)) ≤ (G.card : ℝ) * dist p w + ∑ i ∈ G, dist w (z i) := by
    have hsum : (∑ i ∈ G, dist p (z i)) ≤ ∑ i ∈ G, (dist p w + dist w (z i)) :=
      Finset.sum_le_sum fun i _ ↦ dist_triangle p w (z i)
    simpa [Finset.sum_add_distrib, nsmul_eq_mul] using hsum
  have hcard : (G.card : ℝ) * dist p w ≤ (B.card : ℝ) * dist p w :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hGB) dist_nonneg
  rw [geometricMedianSum_apply, sum_univ_eq_add_of_partition hdisj hcov,
    geometricMedianSum_apply, sum_univ_eq_add_of_partition hdisj hcov]
  linarith

private lemma exists_vector_at_dist [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (y₀ : E) (R : ℝ) (hR : 0 ≤ R) : ∃ p : E, dist p y₀ = R + 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨y₀ + ((R + 1) / ‖v‖) • v, ?_⟩
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (div_nonneg (by linarith) hv_pos.le), div_mul_cancel₀ _ hv_pos.ne']

/-- Finite-sample breakdown of `empiricalFrechetMedianSet` for `Fintype.card ι ≤ 2 * m` in any
nontrivial normed ℝ-vector space whenever `(empiricalFrechetMedianSet x).Nonempty`. -/
theorem not_isCorruptionResilientAt_empiricalFrechetMedianSet
    [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {x : ι → E} (hcard : 1 ≤ Fintype.card ι) {m : ℕ} (hm : Fintype.card ι ≤ 2 * m)
    (hne : (empiricalFrechetMedianSet x).Nonempty) :
    ¬ IsCorruptionResilientAt empiricalFrechetMedianSet x m := by
  classical
  rintro ⟨R, hR, hbound⟩
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨p, hp_dist⟩ := exists_vector_at_dist y₀ R hR
  let k : ℕ := min m (Fintype.card ι)
  have hk : k ≤ (Finset.univ : Finset ι).card := by simp [k]
  obtain ⟨B, -, hBcard⟩ := Finset.exists_subset_card_eq hk
  let G : Finset ι := Finset.univ \ B
  have hdisj : Disjoint G B := Finset.sdiff_disjoint
  have hcov : G ∪ B = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ B)
  have hGcard : G.card + B.card = Fintype.card ι := by
    rw [← Finset.card_union_of_disjoint hdisj, hcov, Finset.card_univ]
  have hBm : B.card ≤ m := hBcard.trans_le (min_le_left m _)
  have hGB : G.card ≤ B.card := by omega
  let z : ι → E := fun i ↦ if i ∈ B then p else x i
  have hz_mem : z ∈ hammingCorruptedWithin x m := ⟨B, hBm, fun i hi ↦ by simp [z, hi]⟩
  have hp_med : p ∈ empiricalFrechetMedianSet z :=
    mem_empiricalFrechetMedianSet_of_majority hdisj hcov hGB fun i hi ↦ by simp [z, hi]
  linarith [hbound z hz_mem p hp_med y₀ hy₀]

/-- Unconditional `≥ 1 / 2` replacement breakdown of `empiricalFrechetMedianSet` in any nontrivial
real inner product space. -/
theorem not_isCorruptionResilientAt_empiricalFrechetMedianSet_of_innerProductSpace
    [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    (x : ι → E) (hcard : 1 ≤ Fintype.card ι) {m : ℕ} (hm : Fintype.card ι ≤ 2 * m) :
    ¬ IsCorruptionResilientAt empiricalFrechetMedianSet x m :=
  not_isCorruptionResilientAt_empiricalFrechetMedianSet hcard hm
    (empiricalFrechetMedianSet_nonempty_of_innerProductSpace x)

/-- Exact `1 / 2` replacement breakdown threshold for `empiricalFrechetMedianSet` on nonempty
samples in a nontrivial real inner product space: resilience holds iff `2 * m < Fintype.card ι`. -/
theorem isCorruptionResilientAt_empiricalFrechetMedianSet_iff
    [Fintype ι] [Nonempty ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    (x : ι → E) (m : ℕ) :
    IsCorruptionResilientAt empiricalFrechetMedianSet x m ↔ 2 * m < Fintype.card ι := by
  refine ⟨fun h ↦ ?_, isCorruptionResilientAt_empiricalFrechetMedianSet x⟩
  by_contra hnot
  exact not_isCorruptionResilientAt_empiricalFrechetMedianSet_of_innerProductSpace
    x Fintype.card_pos (by omega) h

/-- Modifying coordinate `i₀` to `x i₀ + (Fintype.card ι : ℝ) • v - ∑ j, x j` steers the sample
mean directly to any target vector `v : E`. -/
theorem sampleMean_update_eq [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (x : ι → E) (i₀ : ι) (v : E) :
    (Fintype.card ι : ℝ)⁻¹ •
      ∑ i : ι, Function.update x i₀ (x i₀ + (Fintype.card ι : ℝ) • v - ∑ j : ι, x j) i = v := by
  have hi₀ : i₀ ∈ (Finset.univ : Finset ι) := Finset.mem_univ i₀
  have hsum_split : x i₀ + ∑ i ∈ Finset.univ.erase i₀, x i = ∑ j : ι, x j :=
    Finset.add_sum_erase Finset.univ x hi₀
  have hupd_sum :
      (∑ i : ι, Function.update x i₀ (x i₀ + (Fintype.card ι : ℝ) • v - ∑ j : ι, x j) i) =
        (Fintype.card ι : ℝ) • v := by
    rw [← Finset.add_sum_erase Finset.univ _ hi₀, Function.update_self]
    have herase :
        (∑ i ∈ Finset.univ.erase i₀,
          Function.update x i₀ (x i₀ + (Fintype.card ι : ℝ) • v - ∑ j : ι, x j) i) =
          ∑ i ∈ Finset.univ.erase i₀, x i :=
      Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ x
    rw [herase, ← hsum_split]; abel
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero ι _ ⟨i₀⟩)
  rw [hupd_sum, inv_smul_smul₀ hne]

/-- For `1 ≤ m` on a nonempty finite index type, a single coordinate corruption steers the sample
mean to any target vector `v : E`. -/
theorem exists_mem_hammingCorruptedWithin_sampleMean_eq
    [Fintype ι] [Nonempty ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ι → E) {m : ℕ} (hm : 1 ≤ m) (v : E) :
    ∃ z ∈ hammingCorruptedWithin x m, (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, z i = v := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨Function.update x i₀ (x i₀ + (Fintype.card ι : ℝ) • v - ∑ j : ι, x j), ?_,
    sampleMean_update_eq x i₀ v⟩
  exact ⟨{i₀}, by simpa using hm, fun i hi ↦
    Function.update_of_ne (by simpa using hi) _ x⟩

/-- Breakdown of the empirical mean at a single corrupted observation (`1 ≤ m`) in any nontrivial
normed ℝ-vector space. -/
theorem not_isCorruptionResilientAt_sampleMean
    [Fintype ι] [Nonempty ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (x : ι → E) {m : ℕ} (hm : 1 ≤ m) :
    ¬ IsCorruptionResilientAt (fun z ↦ {(Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, z i}) x m := by
  rintro ⟨R, hR, hbound⟩
  let μ₀ : E := (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, x i
  obtain ⟨v, hv_dist⟩ := exists_vector_at_dist μ₀ R hR
  obtain ⟨z, hz_mem, hz_mean⟩ := exists_mem_hammingCorruptedWithin_sampleMean_eq x hm v
  linarith [hbound z hz_mem v (by simp [hz_mean]) μ₀ rfl]

/-- Breakdown of multiplicative `(1 + ε)`-approximate geometric medians at a single corruption
(`1 ≤ m`) for every `0 < ε` when `2 ≤ Fintype.card ι` and the clean sample admits at least one
`(1 + ε)`-multiplicative geometric median. -/
theorem not_isCorruptionResilientAt_isMulApproxGeometricMedian
    [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {x : ι → E} (hcard : 2 ≤ Fintype.card ι) {m : ℕ} (hm : 1 ≤ m)
    {ε : ℝ} (hε : 0 < ε) (hne : ∃ y₀ : E, IsMulApproxGeometricMedian x ε y₀) :
    ¬ IsCorruptionResilientAt (fun z ↦ {y | IsMulApproxGeometricMedian z ε y}) x m := by
  classical
  rintro ⟨R, hR, hbound⟩
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨y, hy_dist⟩ := exists_vector_at_dist y₀ R hR
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i₀, i₁, hi₀₁⟩ := exists_pair_ne ι
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let S : ℝ := ∑ i ∈ Finset.univ.erase i₀, ‖x i‖
  let M : ℝ := ((Fintype.card ι : ℝ) * ‖y‖ + S + (1 + ε) * ‖x i₁‖) / ε
  have hM_nn : 0 ≤ M := by positivity
  let w : E := (M / ‖v‖) • v
  have hw_norm : ‖w‖ = M := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hM_nn hv_pos.le), div_mul_cancel₀ _ hv_pos.ne']
  have hεw : ε * ‖w‖ = (Fintype.card ι : ℝ) * ‖y‖ + S + (1 + ε) * ‖x i₁‖ := by
    rw [hw_norm]; exact mul_div_cancel₀ _ hε.ne'
  let z : ι → E := Function.update x i₀ w
  have hz_mem : z ∈ hammingCorruptedWithin x m :=
    ⟨{i₀}, by simpa using hm, fun i hi ↦ Function.update_of_ne (by simpa using hi) _ x⟩
  have hy_mul : IsMulApproxGeometricMedian z ε y := by
    refine ⟨hε.le, fun u ↦ ?_⟩
    have hz_sum : (∑ i : ι, ‖z i‖) = ‖w‖ + S := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have herase : (∑ i ∈ Finset.univ.erase i₀, ‖z i‖) = S :=
        Finset.sum_congr rfl fun i hi ↦ by
          simp [z, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [herase]; simp [z]
    have hy_upper : geometricMedianSum z y ≤ (Fintype.card ι : ℝ) * ‖y‖ + (‖w‖ + S) := by
      have htri : (∑ i : ι, dist y (z i)) ≤ ∑ i : ι, (‖y‖ + ‖z i‖) :=
        Finset.sum_le_sum fun i _ ↦ by rw [dist_eq_norm]; exact norm_sub_le y (z i)
      rw [geometricMedianSum_apply]
      refine htri.trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hz_sum]
    have hu_lower : ‖w‖ - ‖x i₁‖ ≤ geometricMedianSum z u := by
      have hpair : dist u (z i₀) + dist u (z i₁) ≤ geometricMedianSum z u := by
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i ↦ dist u (z i))
          (Finset.subset_univ ({i₀, i₁} : Finset ι)) fun _ _ _ ↦ dist_nonneg
        simpa [geometricMedianSum_apply, Finset.sum_pair hi₀₁] using hsum
      rw [show z i₀ = w from Function.update_self i₀ w x,
        show z i₁ = x i₁ from Function.update_of_ne hi₀₁.symm w x] at hpair
      have hw_tri : ‖w‖ - ‖x i₁‖ ≤ dist w (x i₁) := by
        simpa [dist_eq_norm] using norm_sub_norm_le w (x i₁)
      have hu_tri : dist w (x i₁) ≤ dist u w + dist u (x i₁) := by
        simpa [dist_comm w u] using dist_triangle w u (x i₁)
      linarith
    have hmul_lower : (1 + ε) * (‖w‖ - ‖x i₁‖) ≤ (1 + ε) * geometricMedianSum z u :=
      mul_le_mul_of_nonneg_left hu_lower (by linarith)
    linarith
  linarith [hbound z hz_mem y hy_mul y₀ hy₀]

/-- Breakdown of multiplicative `(1 + ε)`-approximate geometric medians at the zero sample
`fun _ ↦ (0 : E)` for a single corruption (`1 ≤ m`), any `2 ≤ Fintype.card ι`, and any `0 < ε`. -/
theorem not_isCorruptionResilientAt_isMulApproxGeometricMedian_zero
    [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (hcard : 2 ≤ Fintype.card ι) {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ¬ IsCorruptionResilientAt
        (fun z ↦ {y | IsMulApproxGeometricMedian z ε y}) (fun _ : ι ↦ (0 : E)) m :=
  not_isCorruptionResilientAt_isMulApproxGeometricMedian hcard hm hε
    ⟨0, hε.le, fun z ↦ by
      have h0 : geometricMedianSum (fun _ : ι ↦ (0 : E)) 0 = 0 := by simp [geometricMedianSum_apply]
      rw [h0]
      exact mul_nonneg (by linarith) (geometricMedianSum_nonneg _ z)⟩

end Breakdown

end ProbabilityTheory
