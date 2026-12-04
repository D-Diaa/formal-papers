/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import PaperLib.Statistics.HighDimensional.SoftThresholding

/-!
# Asymmetric One-Norm Penalties, Subdifferentials, and Asymmetric Soft Thresholding

This module develops the convex analysis, subdifferential calculus, and Hilbert proximal calculus
of the scalar and coordinatewise asymmetric one-norm (piecewise-linear check/pinball) penalties
`Optimization.asymOneNorm α β x := α * max (-x) 0 + β * max x 0` (`α, β ≥ 0`) and their closed-form
asymmetric soft-thresholding operators `Optimization.asymSoftThreshold α β z :=
max (z - β) 0 - max (-z - α) 0`:

- **Scalar and coordinatewise asymmetric one-norms** (`Optimization.asymOneNorm`,
  `Optimization.vecAsymOneNorm`, `Optimization.eucAsymOneNorm`): piecewise evaluation, positive
  homogeneity, subadditivity, global convexity, continuity, symmetry at equal weights recovering
  `α * |x|`, and extended-real properness, epigraphical convexity, and lower semicontinuity.
- **Exact subdifferentials** (`Optimization.mem_subdifferential_asymOneNorm_iff`,
  `Optimization.mem_subdifferential_eucAsymOneNorm_iff`): for `0 ≤ α + β`, the subdifferential of
  `asymOneNorm α β` at `x ∈ ℝ` equals `{β}` for `x > 0`, `[-α, β]` for `x = 0`, and `{-α}` for
  `x < 0`, with coordinatewise decoupling on `EuclideanSpace ℝ ι`.
- **Asymmetric soft thresholding and proximal optimality** (`Optimization.asymSoftThreshold`,
  `Optimization.vecAsymSoftThreshold`, `Optimization.eucAsymSoftThreshold`): piecewise deadzone
  `[-α, β]` and linear shrinkage formulas, firm non-expansiveness, `1`-Lipschitz continuity,
  monotonicity, reduction to `Real.softThreshold` at symmetric thresholds, strong-convexity
  quadratic proximal gap inequality, and exact identification with
  `VariationalAnalysis.proximalOp` on `ℝ` and `EuclideanSpace ℝ ι`.
- **Sharpness of the slope-sum threshold**: failure of convexity and subdifferential nonemptiness
  at `0` whenever `α + β < 0`.

## Main declarations

- `Optimization.asymOneNorm`, `Optimization.asymOneNorm_def`,
  `Optimization.asymOneNorm_zero`, `Optimization.asymOneNorm_of_nonneg`,
  `Optimization.asymOneNorm_of_nonpos`, `Optimization.asymOneNorm_same`,
  `Optimization.asymOneNorm_eq_max_of_nonneg`, `Optimization.asymOneNorm_nonneg`,
  `Optimization.asymOneNorm_add_le`, `Optimization.asymOneNorm_mul_of_nonneg`,
  `Optimization.convexOn_asymOneNorm`, `Optimization.continuous_asymOneNorm`.
- `Optimization.vecAsymOneNorm`, `Optimization.eucAsymOneNorm`,
  `Optimization.convexOn_vecAsymOneNorm`, `Optimization.convexOn_eucAsymOneNorm`,
  `Optimization.isProperPotential_asymOneNorm_ereal`,
  `Optimization.isProperPotential_eucAsymOneNorm_ereal`.
- `Optimization.mem_subdifferential_asymOneNorm_iff`,
  `Optimization.subdifferential_asymOneNorm_of_pos`,
  `Optimization.subdifferential_asymOneNorm_zero`,
  `Optimization.subdifferential_asymOneNorm_of_neg`,
  `Optimization.mem_subdifferential_eucAsymOneNorm_iff`.
- `Optimization.asymSoftThreshold`, `Optimization.asymSoftThreshold_of_ge`,
  `Optimization.asymSoftThreshold_of_mem_Icc`, `Optimization.asymSoftThreshold_of_le_neg`,
  `Optimization.asymSoftThreshold_same`, `Optimization.firmly_nonexpansive_asymSoftThreshold`,
  `Optimization.proximal_gap_asymSoftThreshold`,
  `Optimization.isMinOn_proximal_asymSoftThreshold`,
  `Optimization.proximal_le_forall_iff_eq_asymSoftThreshold`,
  `Optimization.proximalOp_asymOneNorm_eq`.
- `Optimization.vecAsymSoftThreshold`, `Optimization.eucAsymSoftThreshold`,
  `Optimization.proximal_gap_vecAsymSoftThreshold`,
  `Optimization.proximal_le_forall_iff_eq_vecAsymSoftThreshold`,
  `Optimization.proximalOp_eucAsymOneNorm_eq`.
- `Optimization.subdifferential_asymOneNorm_empty_of_add_neg`.
-/

public section

noncomputable section

open Set Topology
open scoped NNReal RealInnerProductSpace

namespace Optimization

/-! ### Scalar and coordinatewise asymmetric one-norm penalties -/

/-- Scalar asymmetric one-norm penalty `α * max (-x) 0 + β * max x 0` with left slope `α` and
right slope `β`. -/
def asymOneNorm (α β x : ℝ) : ℝ :=
  α * max (-x) 0 + β * max x 0

theorem asymOneNorm_def (α β x : ℝ) :
    asymOneNorm α β x = α * max (-x) 0 + β * max x 0 := by
  rfl

@[simp, grind =]
theorem asymOneNorm_zero (α β : ℝ) : asymOneNorm α β 0 = 0 := by
  simp [asymOneNorm]

@[simp, grind =]
theorem asymOneNorm_zero_weights (x : ℝ) : asymOneNorm 0 0 x = 0 := by
  simp [asymOneNorm]

theorem asymOneNorm_neg (α β x : ℝ) : asymOneNorm α β (-x) = asymOneNorm β α x := by
  simp [asymOneNorm, add_comm]

theorem asymOneNorm_of_nonneg (α β : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    asymOneNorm α β x = β * x := by
  have hnx : -x ≤ 0 := neg_nonpos.mpr hx
  simp [asymOneNorm, max_eq_right hnx, max_eq_left hx]

theorem asymOneNorm_of_pos (α β : ℝ) {x : ℝ} (hx : 0 < x) :
    asymOneNorm α β x = β * x :=
  asymOneNorm_of_nonneg α β hx.le

theorem asymOneNorm_of_nonpos (α β : ℝ) {x : ℝ} (hx : x ≤ 0) :
    asymOneNorm α β x = -α * x := by
  have hnx : 0 ≤ -x := neg_nonneg.mpr hx
  rw [asymOneNorm, max_eq_left hnx, max_eq_right hx]
  ring

theorem asymOneNorm_of_neg (α β : ℝ) {x : ℝ} (hx : x < 0) :
    asymOneNorm α β x = -α * x :=
  asymOneNorm_of_nonpos α β hx.le

/-- When left and right slopes coincide, `asymOneNorm α α x = α * |x|`. -/
theorem asymOneNorm_same (α x : ℝ) : asymOneNorm α α x = α * |x| := by
  rcases le_total 0 x with hx | hx
  · rw [asymOneNorm_of_nonneg α α hx, abs_of_nonneg hx]
  · rw [asymOneNorm_of_nonpos α α hx, abs_of_nonpos hx]; ring

/-- Representation of `asymOneNorm α β x` as the pointwise maximum `max (-α * x) (β * x)` whenever
`0 ≤ α + β`. -/
theorem asymOneNorm_eq_max_of_add_nonneg {α β : ℝ} (hαβ : 0 ≤ α + β) (x : ℝ) :
    asymOneNorm α β x = max (-α * x) (β * x) := by
  rcases le_total 0 x with hx | hx
  · rw [asymOneNorm_of_nonneg α β hx, eq_comm, max_eq_right_iff]
    nlinarith
  · rw [asymOneNorm_of_nonpos α β hx, eq_comm, max_eq_left_iff]
    nlinarith

/-- Representation of `asymOneNorm α β x` as `max (-α * x) (β * x)` for nonnegative slopes. -/
theorem asymOneNorm_eq_max_of_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (x : ℝ) :
    asymOneNorm α β x = max (-α * x) (β * x) :=
  asymOneNorm_eq_max_of_add_nonneg (by linarith) x

theorem asymOneNorm_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (x : ℝ) :
    0 ≤ asymOneNorm α β x := by
  rw [asymOneNorm]
  positivity

theorem asymOneNorm_eq_zero_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    asymOneNorm α β x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [asymOneNorm_of_neg α β hx] at h
      nlinarith
    · rfl
    · rw [asymOneNorm_of_pos α β hx] at h
      nlinarith
  · rintro rfl
    exact asymOneNorm_zero α β

/-- Positive homogeneity of `asymOneNorm` for nonnegative scalar multipliers. -/
theorem asymOneNorm_mul_of_nonneg (α β : ℝ) {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    asymOneNorm α β (c * x) = c * asymOneNorm α β x := by
  rcases le_total 0 x with hx | hx
  · rw [asymOneNorm_of_nonneg α β (mul_nonneg hc hx), asymOneNorm_of_nonneg α β hx]
    ring
  · rw [asymOneNorm_of_nonpos α β (mul_nonpos_of_nonneg_of_nonpos hc hx),
      asymOneNorm_of_nonpos α β hx]
    ring

/-- Scale equivariance under scalar multiplier `lam` on the slope parameters. -/
theorem mul_asymOneNorm (lam α β x : ℝ) :
    lam * asymOneNorm α β x = asymOneNorm (lam * α) (lam * β) x := by
  simp only [asymOneNorm]
  ring

/-- Subadditivity of `asymOneNorm α β` whenever `0 ≤ α + β`. -/
theorem asymOneNorm_add_le {α β : ℝ} (hαβ : 0 ≤ α + β) (x y : ℝ) :
    asymOneNorm α β (x + y) ≤ asymOneNorm α β x + asymOneNorm α β y := by
  simp only [asymOneNorm_eq_max_of_add_nonneg hαβ]
  refine max_le ?_ ?_
  · calc
      -α * (x + y) = -α * x + -α * y := by ring
      _ ≤ max (-α * x) (β * x) + max (-α * y) (β * y) :=
        add_le_add (le_max_left _ _) (le_max_left _ _)
  · calc
      β * (x + y) = β * x + β * y := by ring
      _ ≤ max (-α * x) (β * x) + max (-α * y) (β * y) :=
        add_le_add (le_max_right _ _) (le_max_right _ _)

/-- Global convexity of `asymOneNorm α β` on `ℝ` whenever `0 ≤ α + β`. -/
theorem convexOn_asymOneNorm {α β : ℝ} (hαβ : 0 ≤ α + β) :
    ConvexOn ℝ univ (asymOneNorm α β) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  calc
    asymOneNorm α β (a • x + b • y)
        ≤ asymOneNorm α β (a * x) + asymOneNorm α β (b * y) := by
          simpa [smul_eq_mul] using asymOneNorm_add_le hαβ (a * x) (b * y)
    _ = a • asymOneNorm α β x + b • asymOneNorm α β y := by
          simp [smul_eq_mul, asymOneNorm_mul_of_nonneg _ _ ha, asymOneNorm_mul_of_nonneg _ _ hb]

@[continuity, fun_prop]
theorem continuous_asymOneNorm (α β : ℝ) : Continuous (asymOneNorm α β) := by
  unfold asymOneNorm
  fun_prop

/-- Coordinatewise asymmetric one-norm `∑ i, asymOneNorm (α i) (β i) (x i)` on `ι → ℝ`. -/
def vecAsymOneNorm {ι : Type*} [Fintype ι] (α β x : ι → ℝ) : ℝ :=
  ∑ i, asymOneNorm (α i) (β i) (x i)

theorem vecAsymOneNorm_def {ι : Type*} [Fintype ι] (α β x : ι → ℝ) :
    vecAsymOneNorm α β x = ∑ i, asymOneNorm (α i) (β i) (x i) := by
  rfl

@[simp, grind =]
theorem vecAsymOneNorm_zero {ι : Type*} [Fintype ι] (α β : ι → ℝ) :
    vecAsymOneNorm α β 0 = 0 := by
  simp [vecAsymOneNorm]

theorem vecAsymOneNorm_nonneg {ι : Type*} [Fintype ι] {α β : ι → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i) (x : ι → ℝ) :
    0 ≤ vecAsymOneNorm α β x :=
  Finset.sum_nonneg fun i _ ↦ asymOneNorm_nonneg (hα i) (hβ i) (x i)

theorem vecAsymOneNorm_same {ι : Type*} [Fintype ι] (α x : ι → ℝ) :
    vecAsymOneNorm α α x = ∑ i, α i * |x i| := by
  simp [vecAsymOneNorm, asymOneNorm_same]

theorem convexOn_vecAsymOneNorm {ι : Type*} [Fintype ι] {α β : ι → ℝ}
    (hαβ : ∀ i, 0 ≤ α i + β i) :
    ConvexOn ℝ univ (vecAsymOneNorm α β) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [vecAsymOneNorm, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [smul_eq_mul] using (convexOn_asymOneNorm (hαβ i)).2 trivial trivial ha hb hab

theorem continuous_vecAsymOneNorm {ι : Type*} [Fintype ι] (α β : ι → ℝ) :
    Continuous (vecAsymOneNorm α β) := by
  unfold vecAsymOneNorm
  fun_prop

/-- Coordinatewise asymmetric one-norm on `EuclideanSpace ℝ ι`. -/
def eucAsymOneNorm {ι : Type*} [Fintype ι] (α β : ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i, asymOneNorm (α i) (β i) (x i)

theorem eucAsymOneNorm_def {ι : Type*} [Fintype ι] (α β : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    eucAsymOneNorm α β x = ∑ i, asymOneNorm (α i) (β i) (x i) := by
  rfl

@[simp, grind =]
theorem eucAsymOneNorm_zero {ι : Type*} [Fintype ι] (α β : ι → ℝ) :
    eucAsymOneNorm α β 0 = 0 := by
  simp [eucAsymOneNorm]

theorem convexOn_eucAsymOneNorm {ι : Type*} [Fintype ι] {α β : ι → ℝ}
    (hαβ : ∀ i, 0 ≤ α i + β i) :
    ConvexOn ℝ univ (eucAsymOneNorm α β) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [eucAsymOneNorm, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
    (convexOn_asymOneNorm (hαβ i)).2 trivial trivial ha hb hab

theorem continuous_eucAsymOneNorm {ι : Type*} [Fintype ι] (α β : ι → ℝ) :
    Continuous (eucAsymOneNorm α β) := by
  have heq : eucAsymOneNorm α β =
      (vecAsymOneNorm α β) ∘ (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ) := rfl
  rw [heq]
  exact (continuous_vecAsymOneNorm α β).comp (PiLp.continuous_ofLp 2 _)

theorem isProperPotential_asymOneNorm_ereal (α β : ℝ) :
    VariationalAnalysis.IsProperPotential (fun x : ℝ ↦ (asymOneNorm α β x : EReal)) :=
  ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩

theorem lowerSemicontinuous_asymOneNorm_ereal (α β : ℝ) :
    LowerSemicontinuous (fun x : ℝ ↦ (asymOneNorm α β x : EReal)) :=
  (EReal.continuous_coe_iff.mpr (continuous_asymOneNorm α β)).lowerSemicontinuous

theorem convex_epigraph_asymOneNorm_ereal {α β : ℝ} (hαβ : 0 ≤ α + β) :
    Convex ℝ {q : ℝ × ℝ | (asymOneNorm α β q.1 : EReal) ≤ (q.2 : EReal)} := by
  have heq : {q : ℝ × ℝ | (asymOneNorm α β q.1 : EReal) ≤ (q.2 : EReal)} =
      {q : ℝ × ℝ | q.1 ∈ (univ : Set ℝ) ∧ asymOneNorm α β q.1 ≤ q.2} := by
    ext q; simp
  rw [heq]
  exact (convexOn_asymOneNorm hαβ).convex_epigraph

theorem isProperPotential_eucAsymOneNorm_ereal {ι : Type*} [Fintype ι] (α β : ι → ℝ) :
    VariationalAnalysis.IsProperPotential
      (fun x : EuclideanSpace ℝ ι ↦ (eucAsymOneNorm α β x : EReal)) :=
  ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩

theorem lowerSemicontinuous_eucAsymOneNorm_ereal {ι : Type*} [Fintype ι] (α β : ι → ℝ) :
    LowerSemicontinuous (fun x : EuclideanSpace ℝ ι ↦ (eucAsymOneNorm α β x : EReal)) :=
  (EReal.continuous_coe_iff.mpr (continuous_eucAsymOneNorm α β)).lowerSemicontinuous

theorem convex_epigraph_eucAsymOneNorm_ereal {ι : Type*} [Fintype ι] {α β : ι → ℝ}
    (hαβ : ∀ i, 0 ≤ α i + β i) :
    Convex ℝ {q : EuclideanSpace ℝ ι × ℝ | (eucAsymOneNorm α β q.1 : EReal) ≤ (q.2 : EReal)} := by
  have heq : {q : EuclideanSpace ℝ ι × ℝ | (eucAsymOneNorm α β q.1 : EReal) ≤ (q.2 : EReal)} =
      {q : EuclideanSpace ℝ ι × ℝ |
        q.1 ∈ (univ : Set (EuclideanSpace ℝ ι)) ∧ eucAsymOneNorm α β q.1 ≤ q.2} := by
    ext q; simp
  rw [heq]
  exact (convexOn_eucAsymOneNorm hαβ).convex_epigraph

/-! ### Exact subdifferential characterization -/

private lemma innerₗ_real_apply (u v : ℝ) : innerₗ ℝ u v = u * v := by
  rw [innerₗ_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
    RCLike.re_to_real, mul_comm]

/-- Complete subdifferential characterization of `asymOneNorm α β` on `ℝ` when `0 ≤ α + β`:
`g ∈ ∂(asymOneNorm α β)(x)` holds iff `(0 < x ∧ g = β) ∨ (x = 0 ∧ g ∈ [-α, β]) ∨
(x < 0 ∧ g = -α)`. -/
theorem mem_subdifferential_asymOneNorm_iff {α β : ℝ} (hαβ : 0 ≤ α + β) {x g : ℝ} :
    g ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (asymOneNorm α β z : EReal)) x ↔
      (0 < x ∧ g = β) ∨ (x = 0 ∧ -α ≤ g ∧ g ≤ β) ∨ (x < 0 ∧ g = -α) := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  simp only [innerₗ_real_apply]
  constructor
  · intro h
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · right; right
      refine ⟨hx, le_antisymm ?_ ?_⟩
      · have h1 := h 0
        rw [asymOneNorm_zero, asymOneNorm_of_neg α β hx] at h1
        nlinarith
      · have h2 := h (2 * x)
        have h2x : 2 * x < 0 := by linarith
        rw [asymOneNorm_of_neg α β hx, asymOneNorm_of_neg α β h2x] at h2
        nlinarith
    · right; left
      refine ⟨rfl, ?_, ?_⟩
      · have h1 := h (-1)
        rw [asymOneNorm_zero, asymOneNorm_of_neg α β (by norm_num : (-1 : ℝ) < 0)] at h1
        linarith
      · have h2 := h 1
        rw [asymOneNorm_zero, asymOneNorm_of_pos α β (by norm_num : (0 : ℝ) < 1)] at h2
        linarith
    · left
      refine ⟨hx, le_antisymm ?_ ?_⟩
      · have h1 := h (2 * x)
        have h2x : 0 < 2 * x := by linarith
        rw [asymOneNorm_of_pos α β hx, asymOneNorm_of_pos α β h2x] at h1
        nlinarith
      · have h2 := h 0
        rw [asymOneNorm_zero, asymOneNorm_of_pos α β hx] at h2
        nlinarith
  · intro h x'
    rw [asymOneNorm_eq_max_of_add_nonneg hαβ x']
    rcases h with ⟨hx, hg⟩ | ⟨h0, hg1, hg2⟩ | ⟨hx, hg⟩
    · rw [hg, asymOneNorm_of_pos α β hx]
      calc
        β * x + (x' - x) * β = β * x' := by ring
        _ ≤ max (-α * x') (β * x') := le_max_right _ _
    · subst h0
      rw [asymOneNorm_zero, zero_add, sub_zero]
      rcases le_total 0 x' with hx' | hx'
      · exact le_trans (mul_le_mul_of_nonneg_left hg2 hx')
          (by rw [mul_comm]; exact le_max_right _ _)
      · have : x' * g ≤ -α * x' := by nlinarith
        exact le_trans this (le_max_left _ _)
    · rw [hg, asymOneNorm_of_neg α β hx]
      calc
        -α * x + (x' - x) * (-α) = -α * x' := by ring
        _ ≤ max (-α * x') (β * x') := le_max_left _ _

/-- At `x > 0` with `0 ≤ α + β`, the subdifferential of `asymOneNorm α β` is `{β}`. -/
theorem subdifferential_asymOneNorm_of_pos {α β x : ℝ} (hαβ : 0 ≤ α + β) (hx : 0 < x) :
    TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (asymOneNorm α β z : EReal)) x = {β} := by
  ext g
  rw [mem_subdifferential_asymOneNorm_iff hαβ, mem_singleton_iff]
  constructor
  · rintro (⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨hx', _⟩)
    · rfl
    · exact absurd hx (lt_irrefl 0)
    · linarith
  · rintro rfl
    exact Or.inl ⟨hx, rfl⟩

/-- At `x = 0` with `0 ≤ α + β`, the subdifferential of `asymOneNorm α β` is `Icc (-α) β`. -/
theorem subdifferential_asymOneNorm_zero {α β : ℝ} (hαβ : 0 ≤ α + β) :
    TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (asymOneNorm α β z : EReal)) 0 = Icc (-α) β := by
  ext g
  rw [mem_subdifferential_asymOneNorm_iff hαβ, mem_Icc]
  simp

/-- At `x < 0` with `0 ≤ α + β`, the subdifferential of `asymOneNorm α β` is `{-α}`. -/
theorem subdifferential_asymOneNorm_of_neg {α β x : ℝ} (hαβ : 0 ≤ α + β) (hx : x < 0) :
    TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (asymOneNorm α β z : EReal)) x = {-α} := by
  ext g
  rw [mem_subdifferential_asymOneNorm_iff hαβ, mem_singleton_iff]
  constructor
  · rintro (⟨hx', _⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩)
    · linarith
    · exact absurd hx (lt_irrefl 0)
    · rfl
  · rintro rfl
    exact Or.inr (Or.inr ⟨hx, rfl⟩)

/-- Coordinatewise decoupling of the subdifferential of `eucAsymOneNorm α β` on
`EuclideanSpace ℝ ι`. -/
theorem mem_subdifferential_eucAsymOneNorm_iff {ι : Type*} [Fintype ι] {α β : ι → ℝ}
    {x g : EuclideanSpace ℝ ι} :
    g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
        (fun z ↦ (eucAsymOneNorm α β z : EReal)) x ↔
      ∀ i, g i ∈ TauCeti.subdifferential (innerₗ ℝ)
        (fun t ↦ (asymOneNorm (α i) (β i) t : EReal)) (x i) := by
  classical
  rw [TauCeti.mem_subdifferential_coe_iff]
  simp only [TauCeti.mem_subdifferential_coe_iff, innerₗ_real_apply]
  constructor
  · intro h i t
    let x' : EuclideanSpace ℝ ι := WithLp.toLp 2 (Function.update x.ofLp i t)
    have h1 := h x'
    have hsum : eucAsymOneNorm α β x' - eucAsymOneNorm α β x =
        asymOneNorm (α i) (β i) t - asymOneNorm (α i) (β i) (x i) := by
      simp only [eucAsymOneNorm, x', Function.update_apply]
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hinner : innerₗ (EuclideanSpace ℝ ι) (x' - x) g = (t - x i) * g i := by
      rw [innerₗ_apply_apply, PiLp.inner_apply]
      rw [Finset.sum_eq_single i]
      · have hrr := innerₗ_real_apply (x' i - x i) (g i)
        rw [innerₗ_apply_apply] at hrr
        simpa [x'] using hrr
      · intro j _ hji; simp [x', hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    linarith
  · intro h x'
    have hsum : ∀ i ∈ (Finset.univ : Finset ι),
        asymOneNorm (α i) (β i) (x i) + (x' i - x i) * g i ≤ asymOneNorm (α i) (β i) (x' i) :=
      fun i _ ↦ h i (x' i)
    have htot := Finset.sum_le_sum hsum
    rw [Finset.sum_add_distrib] at htot
    have hinner : innerₗ (EuclideanSpace ℝ ι) (x' - x) g = ∑ i, (x' i - x i) * g i := by
      rw [innerₗ_apply_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrr := innerₗ_real_apply (x' i - x i) (g i)
      rw [innerₗ_apply_apply] at hrr
      exact hrr
    rw [eucAsymOneNorm, eucAsymOneNorm, hinner]
    exact htot

/-! ### Scalar and coordinatewise asymmetric soft thresholding -/

/-- Asymmetric soft-thresholding operator `max (z - β) 0 - max (-z - α) 0`, shrinking inputs
above `β` downward by `β`, inputs below `-α` upward by `α`, and zeroing `[-α, β]`. -/
def asymSoftThreshold (α β z : ℝ) : ℝ :=
  max (z - β) 0 - max (-z - α) 0

theorem asymSoftThreshold_def (α β z : ℝ) :
    asymSoftThreshold α β z = max (z - β) 0 - max (-z - α) 0 := by
  rfl

@[simp, grind =]
theorem asymSoftThreshold_zero_thresholds (z : ℝ) : asymSoftThreshold 0 0 z = z := by
  rcases le_total 0 z with hz | hz
  · have hnz : -z ≤ 0 := neg_nonpos.mpr hz
    simp [asymSoftThreshold, max_eq_left hz, max_eq_right hnz]
  · have hnz : 0 ≤ -z := neg_nonneg.mpr hz
    simp [asymSoftThreshold, max_eq_right hz, max_eq_left hnz]

/-- At equal thresholds, asymmetric soft thresholding coincides with `Real.softThreshold`. -/
theorem asymSoftThreshold_same (τ z : ℝ) :
    asymSoftThreshold τ τ z = Real.softThreshold τ z := by
  rw [asymSoftThreshold_def, Real.softThreshold_def]

theorem asymSoftThreshold_neg (α β z : ℝ) :
    asymSoftThreshold α β (-z) = -asymSoftThreshold β α z := by
  simp only [asymSoftThreshold]
  ring_nf

@[simp, grind =]
theorem asymSoftThreshold_zero_of_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    asymSoftThreshold α β 0 = 0 := by
  have h1 : -β ≤ (0 : ℝ) := by linarith
  have h2 : -α ≤ (0 : ℝ) := by linarith
  rw [asymSoftThreshold, zero_sub, neg_zero, zero_sub, max_eq_right h1, max_eq_right h2, sub_self]

theorem asymSoftThreshold_of_ge {α β z : ℝ} (hαβ : 0 ≤ α + β) (hz : β ≤ z) :
    asymSoftThreshold α β z = z - β := by
  have h1 : 0 ≤ z - β := sub_nonneg.mpr hz
  have h2 : -z - α ≤ 0 := by linarith
  simp [asymSoftThreshold, max_eq_left h1, max_eq_right h2]

theorem asymSoftThreshold_of_mem_Icc {α β z : ℝ} (hz1 : -α ≤ z) (hz2 : z ≤ β) :
    asymSoftThreshold α β z = 0 := by
  have h1 : z - β ≤ 0 := sub_nonpos.mpr hz2
  have h2 : -z - α ≤ 0 := by linarith
  simp [asymSoftThreshold, max_eq_right h1, max_eq_right h2]

theorem asymSoftThreshold_of_mem_Ioo {α β z : ℝ} (hz1 : -α < z) (hz2 : z < β) :
    asymSoftThreshold α β z = 0 :=
  asymSoftThreshold_of_mem_Icc hz1.le hz2.le

theorem asymSoftThreshold_of_le_neg {α β z : ℝ} (hαβ : 0 ≤ α + β) (hz : z ≤ -α) :
    asymSoftThreshold α β z = z + α := by
  have h1 : z - β ≤ 0 := by linarith
  have h2 : 0 ≤ -z - α := by linarith
  rw [asymSoftThreshold, max_eq_right h1, max_eq_left h2]
  ring

theorem asymSoftThreshold_pos_iff {α β z : ℝ} (hαβ : 0 ≤ α + β) :
    0 < asymSoftThreshold α β z ↔ β < z := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    rcases le_or_gt (-α) z with hz | hz
    · rw [asymSoftThreshold_of_mem_Icc hz hle] at h; exact lt_irrefl 0 h
    · rw [asymSoftThreshold_of_le_neg hαβ hz.le] at h; linarith
  · intro hz
    rw [asymSoftThreshold_of_ge hαβ hz.le]
    linarith

theorem asymSoftThreshold_neg_iff {α β z : ℝ} (hαβ : 0 ≤ α + β) :
    asymSoftThreshold α β z < 0 ↔ z < -α := by
  constructor
  · intro h
    by_contra hge
    push Not at hge
    rcases le_or_gt z β with hz | hz
    · rw [asymSoftThreshold_of_mem_Icc hge hz] at h; exact lt_irrefl 0 h
    · rw [asymSoftThreshold_of_ge hαβ hz.le] at h; linarith
  · intro hz
    rw [asymSoftThreshold_of_le_neg hαβ hz.le]
    linarith

theorem asymSoftThreshold_eq_zero_iff {α β z : ℝ} (hαβ : 0 ≤ α + β) :
    asymSoftThreshold α β z = 0 ↔ -α ≤ z ∧ z ≤ β := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have := (asymSoftThreshold_neg_iff hαβ).mpr hlt
      linarith
    · by_contra hgt; push Not at hgt
      have := (asymSoftThreshold_pos_iff hαβ).mpr hgt
      linarith
  · rintro ⟨h1, h2⟩
    exact asymSoftThreshold_of_mem_Icc h1 h2

/-- Residual clipping identity `z - asymSoftThreshold α β z = min (max z (-α)) β`. -/
theorem sub_asymSoftThreshold_eq_min_max {α β : ℝ} (hαβ : 0 ≤ α + β) (z : ℝ) :
    z - asymSoftThreshold α β z = min (max z (-α)) β := by
  rcases lt_or_ge z (-α) with hz1 | hz1
  · rw [asymSoftThreshold_of_le_neg hαβ hz1.le, max_eq_right hz1.le, min_eq_left (by linarith)]
    ring
  · rcases le_or_gt z β with hz2 | hz2
    · rw [asymSoftThreshold_of_mem_Icc hz1 hz2, sub_zero, max_eq_left hz1, min_eq_left hz2]
    · rw [asymSoftThreshold_of_ge hαβ hz2.le, max_eq_left hz1, min_eq_right hz2.le]
      ring

theorem monotone_asymSoftThreshold (α β : ℝ) : Monotone (asymSoftThreshold α β) := by
  intro x y hxy
  simp only [asymSoftThreshold]
  have h1 : max (x - β) 0 ≤ max (y - β) 0 := max_le_max_right 0 (by linarith)
  have h2 : max (-y - α) 0 ≤ max (-x - α) 0 := max_le_max_right 0 (by linarith)
  linarith

theorem monotone_sub_asymSoftThreshold {α β : ℝ} (hαβ : 0 ≤ α + β) :
    Monotone (fun z ↦ z - asymSoftThreshold α β z) := by
  intro x y hxy
  simp only [sub_asymSoftThreshold_eq_min_max hαβ]
  exact min_le_min_right β (max_le_max_right (-α) hxy)

/-- Firm non-expansiveness of `asymSoftThreshold α β` for `0 ≤ α + β`. -/
theorem firmly_nonexpansive_asymSoftThreshold {α β : ℝ} (hαβ : 0 ≤ α + β) (x y : ℝ) :
    (asymSoftThreshold α β x - asymSoftThreshold α β y) ^ 2 +
      ((x - asymSoftThreshold α β x) - (y - asymSoftThreshold α β y)) ^ 2 ≤ (x - y) ^ 2 := by
  set sx := asymSoftThreshold α β x
  set sy := asymSoftThreshold α β y
  have hprod : 0 ≤ (sx - sy) * ((x - sx) - (y - sy)) := by
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (monotone_asymSoftThreshold α β hxy))
        (sub_nonpos.mpr (monotone_sub_asymSoftThreshold hαβ hxy))
    · exact mul_nonneg
        (sub_nonneg.mpr (monotone_asymSoftThreshold α β hyx))
        (sub_nonneg.mpr (monotone_sub_asymSoftThreshold hαβ hyx))
  nlinarith

theorem abs_asymSoftThreshold_sub_le {α β : ℝ} (hαβ : 0 ≤ α + β) (x y : ℝ) :
    |asymSoftThreshold α β x - asymSoftThreshold α β y| ≤ |x - y| := by
  have h := firmly_nonexpansive_asymSoftThreshold hαβ x y
  have hsq : (asymSoftThreshold α β x - asymSoftThreshold α β y) ^ 2 ≤ (x - y) ^ 2 := by
    nlinarith [sq_nonneg ((x - asymSoftThreshold α β x) - (y - asymSoftThreshold α β y))]
  exact sq_le_sq.mp hsq

theorem lipschitzWith_asymSoftThreshold {α β : ℝ} (hαβ : 0 ≤ α + β) :
    LipschitzWith 1 (asymSoftThreshold α β) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq] using abs_asymSoftThreshold_sub_le hαβ x y

theorem continuous_asymSoftThreshold (α β : ℝ) : Continuous (asymSoftThreshold α β) := by
  unfold asymSoftThreshold
  fun_prop

/-- First-order subdifferential optimality identity for `asymSoftThreshold`:
`z - asymSoftThreshold α β z ∈ ∂(asymOneNorm α β)(asymSoftThreshold α β z)`. -/
theorem sub_asymSoftThreshold_mem_subdifferential {α β : ℝ} (hαβ : 0 ≤ α + β) (z : ℝ) :
    z - asymSoftThreshold α β z ∈
      TauCeti.subdifferential (innerₗ ℝ) (fun x ↦ (asymOneNorm α β x : EReal))
        (asymSoftThreshold α β z) := by
  rw [mem_subdifferential_asymOneNorm_iff hαβ]
  rcases lt_or_ge z (-α) with hz1 | hz1
  · right; right
    have hs := (asymSoftThreshold_neg_iff hαβ).mpr hz1
    refine ⟨hs, ?_⟩
    rw [asymSoftThreshold_of_le_neg hαβ hz1.le]
    ring
  · rcases le_or_gt z β with hz2 | hz2
    · right; left
      rw [asymSoftThreshold_of_mem_Icc hz1 hz2]
      exact ⟨rfl, by linarith, by linarith⟩
    · left
      have hs := (asymSoftThreshold_pos_iff hαβ).mpr hz2
      refine ⟨hs, ?_⟩
      rw [asymSoftThreshold_of_ge hαβ hz2.le]
      ring

/-- Strong-convexity quadratic proximal gap inequality for `asymSoftThreshold α β` (`0 ≤ α + β`). -/
theorem proximal_gap_asymSoftThreshold {α β : ℝ} (hαβ : 0 ≤ α + β) (z x : ℝ) :
    (1 / 2 : ℝ) * (asymSoftThreshold α β z - z) ^ 2 +
        asymOneNorm α β (asymSoftThreshold α β z) +
        (1 / 2 : ℝ) * (x - asymSoftThreshold α β z) ^ 2 ≤
      (1 / 2 : ℝ) * (x - z) ^ 2 + asymOneNorm α β x := by
  set s := asymSoftThreshold α β z
  have hsub := sub_asymSoftThreshold_mem_subdifferential hαβ z
  rw [TauCeti.mem_subdifferential_coe_iff] at hsub
  have hx := hsub x
  simp only [innerₗ_real_apply] at hx
  nlinarith

/-- Scaled proximal gap inequality for `(1/2) * (x - z)^2 + lam * asymOneNorm α β x`. -/
theorem scaled_proximal_gap_asymSoftThreshold {lam α β : ℝ} (hlam : 0 ≤ lam) (hαβ : 0 ≤ α + β)
    (z x : ℝ) :
    let s := asymSoftThreshold (lam * α) (lam * β) z
    (1 / 2 : ℝ) * (s - z) ^ 2 + lam * asymOneNorm α β s + (1 / 2 : ℝ) * (x - s) ^ 2 ≤
      (1 / 2 : ℝ) * (x - z) ^ 2 + lam * asymOneNorm α β x := by
  dsimp only
  rw [mul_asymOneNorm, mul_asymOneNorm]
  exact proximal_gap_asymSoftThreshold (by nlinarith) z x

theorem isMinOn_proximal_asymSoftThreshold {α β : ℝ} (hαβ : 0 ≤ α + β) (z : ℝ) :
    IsMinOn (fun x ↦ (1 / 2 : ℝ) * (x - z) ^ 2 + asymOneNorm α β x) univ
      (asymSoftThreshold α β z) := by
  rw [isMinOn_univ_iff]
  intro x
  have h := proximal_gap_asymSoftThreshold hαβ z x
  have hsq : 0 ≤ (x - asymSoftThreshold α β z) ^ 2 := sq_nonneg _
  linarith

/-- Unique global minimizer characterization of the scalar asymmetric one-norm proximal map. -/
theorem proximal_le_forall_iff_eq_asymSoftThreshold {α β : ℝ} (hαβ : 0 ≤ α + β) (z x : ℝ) :
    (∀ x' : ℝ, (1 / 2 : ℝ) * (x - z) ^ 2 + asymOneNorm α β x ≤
      (1 / 2 : ℝ) * (x' - z) ^ 2 + asymOneNorm α β x') ↔
      x = asymSoftThreshold α β z := by
  constructor
  · intro h
    have h1 := h (asymSoftThreshold α β z)
    have h2 := proximal_gap_asymSoftThreshold hαβ z x
    have hsq : (x - asymSoftThreshold α β z) ^ 2 ≤ 0 := by linarith
    have hzero : x - asymSoftThreshold α β z = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    linarith
  · rintro rfl x'
    exact isMinOn_univ_iff.mp (isMinOn_proximal_asymSoftThreshold hαβ z) x'

/-- Exact identification of `VariationalAnalysis.proximalOp` of `asymOneNorm α β` on `ℝ` with
`asymSoftThreshold (τ * α) (τ * β)`. -/
theorem proximalOp_asymOneNorm_eq {α β : ℝ} (hαβ : 0 ≤ α + β) {τ : ℝ≥0} (hτ : 0 < τ) (z : ℝ) :
    VariationalAnalysis.proximalOp (fun x : ℝ ↦ (asymOneNorm α β x : EReal)) τ z =
      asymSoftThreshold ((τ : ℝ) * α) ((τ : ℝ) * β) z := by
  symm
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    (isProperPotential_asymOneNorm_ereal α β) (convex_epigraph_asymOneNorm_ereal hαβ)
    (lowerSemicontinuous_asymOneNorm_ereal α β) hτ]
  set s := asymSoftThreshold ((τ : ℝ) * α) ((τ : ℝ) * β) z
  have hτpos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.mpr hτ
  have hsub := sub_asymSoftThreshold_mem_subdifferential
    (α := (τ : ℝ) * α) (β := (τ : ℝ) * β) (by nlinarith) z
  rw [TauCeti.mem_subdifferential_coe_iff] at hsub ⊢
  intro x'
  have hx' := hsub x'
  simp only [innerₗ_real_apply, smul_eq_mul] at hx' ⊢
  rw [← mul_asymOneNorm, ← mul_asymOneNorm] at hx'
  have hmul : (τ : ℝ) * (asymOneNorm α β s + (x' - s) * ((τ : ℝ)⁻¹ * (z - s))) ≤
      (τ : ℝ) * asymOneNorm α β x' := by
    calc
      (τ : ℝ) * (asymOneNorm α β s + (x' - s) * ((τ : ℝ)⁻¹ * (z - s)))
          = (τ : ℝ) * asymOneNorm α β s + (x' - s) * (((τ : ℝ) * (τ : ℝ)⁻¹) * (z - s)) := by ring
      _ = (τ : ℝ) * asymOneNorm α β s + (x' - s) * (z - s) := by
            rw [mul_inv_cancel₀ hτpos.ne', one_mul]
      _ ≤ (τ : ℝ) * asymOneNorm α β x' := hx'
  exact le_of_mul_le_mul_left hmul hτpos

/-- Coordinatewise asymmetric soft thresholding on `ι → ℝ`. -/
def vecAsymSoftThreshold {ι : Type*} (α β z : ι → ℝ) : ι → ℝ :=
  fun i ↦ asymSoftThreshold (α i) (β i) (z i)

theorem vecAsymSoftThreshold_def {ι : Type*} (α β z : ι → ℝ) :
    vecAsymSoftThreshold α β z = fun i ↦ asymSoftThreshold (α i) (β i) (z i) := by
  rfl

@[simp, grind =]
theorem vecAsymSoftThreshold_apply {ι : Type*} (α β z : ι → ℝ) (i : ι) :
    vecAsymSoftThreshold α β z i = asymSoftThreshold (α i) (β i) (z i) := by
  rfl

/-- Coordinatewise asymmetric soft thresholding on `EuclideanSpace ℝ ι`. -/
def eucAsymSoftThreshold {ι : Type*} (α β : ι → ℝ) (z : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ asymSoftThreshold (α i) (β i) (z i))

theorem eucAsymSoftThreshold_def {ι : Type*} (α β : ι → ℝ) (z : EuclideanSpace ℝ ι) :
    eucAsymSoftThreshold α β z = WithLp.toLp 2 (fun i ↦ asymSoftThreshold (α i) (β i) (z i)) := by
  rfl

@[simp, grind =]
theorem eucAsymSoftThreshold_apply {ι : Type*} (α β : ι → ℝ) (z : EuclideanSpace ℝ ι) (i : ι) :
    (eucAsymSoftThreshold α β z) i = asymSoftThreshold (α i) (β i) (z i) := by
  rfl

/-- Quadratic proximal gap inequality for `vecAsymSoftThreshold` on `ι → ℝ`. -/
theorem proximal_gap_vecAsymSoftThreshold {ι : Type*} [Fintype ι] {α β : ι → ℝ}
    (hαβ : ∀ i, 0 ≤ α i + β i) (z x : ι → ℝ) :
    (1 / 2 : ℝ) * (∑ i, (vecAsymSoftThreshold α β z i - z i) ^ 2) +
        vecAsymOneNorm α β (vecAsymSoftThreshold α β z) +
        (1 / 2 : ℝ) * (∑ i, (x i - vecAsymSoftThreshold α β z i) ^ 2) ≤
      (1 / 2 : ℝ) * (∑ i, (x i - z i) ^ 2) + vecAsymOneNorm α β x := by
  simp only [vecAsymOneNorm, vecAsymSoftThreshold_apply, Finset.mul_sum]
  calc
    (∑ i, (1 / 2 : ℝ) * (asymSoftThreshold (α i) (β i) (z i) - z i) ^ 2 +
        ∑ i, asymOneNorm (α i) (β i) (asymSoftThreshold (α i) (β i) (z i))) +
        ∑ i, (1 / 2 : ℝ) * (x i - asymSoftThreshold (α i) (β i) (z i)) ^ 2
        = ∑ i, ((1 / 2 : ℝ) * (asymSoftThreshold (α i) (β i) (z i) - z i) ^ 2 +
            asymOneNorm (α i) (β i) (asymSoftThreshold (α i) (β i) (z i)) +
            (1 / 2 : ℝ) * (x i - asymSoftThreshold (α i) (β i) (z i)) ^ 2) := by
          simp [Finset.sum_add_distrib]
    _ ≤ ∑ i, ((1 / 2 : ℝ) * (x i - z i) ^ 2 + asymOneNorm (α i) (β i) (x i)) :=
          Finset.sum_le_sum fun i _ ↦ proximal_gap_asymSoftThreshold (hαβ i) (z i) (x i)
    _ = ∑ i, (1 / 2 : ℝ) * (x i - z i) ^ 2 + ∑ i, asymOneNorm (α i) (β i) (x i) :=
          Finset.sum_add_distrib

/-- Unique global minimizer characterization of `vecAsymSoftThreshold` on `ι → ℝ`. -/
theorem proximal_le_forall_iff_eq_vecAsymSoftThreshold {ι : Type*} [Fintype ι] {α β : ι → ℝ}
    (hαβ : ∀ i, 0 ≤ α i + β i) (z x : ι → ℝ) :
    (∀ x' : ι → ℝ, (1 / 2 : ℝ) * (∑ i, (x i - z i) ^ 2) + vecAsymOneNorm α β x ≤
      (1 / 2 : ℝ) * (∑ i, (x' i - z i) ^ 2) + vecAsymOneNorm α β x') ↔
      x = vecAsymSoftThreshold α β z := by
  constructor
  · intro h
    have h1 := h (vecAsymSoftThreshold α β z)
    have h2 := proximal_gap_vecAsymSoftThreshold hαβ z x
    have hsum : ∑ i, (x i - vecAsymSoftThreshold α β z i) ^ 2 ≤ 0 := by linarith
    have hall : ∀ i ∈ (Finset.univ : Finset ι), (x i - vecAsymSoftThreshold α β z i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp
        (le_antisymm hsum (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
    funext i
    have hi := sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))
    linarith
  · rintro rfl x'
    have h := proximal_gap_vecAsymSoftThreshold hαβ z x'
    have hnn : 0 ≤ ∑ i, (x' i - vecAsymSoftThreshold α β z i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    linarith

/-- Exact identification of `VariationalAnalysis.proximalOp` of `eucAsymOneNorm α β` on
`EuclideanSpace ℝ ι` with `eucAsymSoftThreshold (τ • α) (τ • β)`. -/
theorem proximalOp_eucAsymOneNorm_eq {ι : Type*} [Fintype ι] {α β : ι → ℝ}
    (hαβ : ∀ i, 0 ≤ α i + β i) {τ : ℝ≥0} (hτ : 0 < τ) (z : EuclideanSpace ℝ ι) :
    VariationalAnalysis.proximalOp (fun x : EuclideanSpace ℝ ι ↦ (eucAsymOneNorm α β x : EReal))
        τ z =
      eucAsymSoftThreshold (fun i ↦ (τ : ℝ) * α i) (fun i ↦ (τ : ℝ) * β i) z := by
  symm
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    (isProperPotential_eucAsymOneNorm_ereal α β) (convex_epigraph_eucAsymOneNorm_ereal hαβ)
    (lowerSemicontinuous_eucAsymOneNorm_ereal α β) hτ]
  rw [mem_subdifferential_eucAsymOneNorm_iff]
  intro i
  have hτpos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.mpr hτ
  have hsub := sub_asymSoftThreshold_mem_subdifferential
    (α := (τ : ℝ) * α i) (β := (τ : ℝ) * β i) (by nlinarith [hαβ i]) (z i)
  rw [TauCeti.mem_subdifferential_coe_iff] at hsub ⊢
  intro t
  have ht := hsub t
  simp only [innerₗ_real_apply, eucAsymSoftThreshold_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul] at ht ⊢
  rw [← mul_asymOneNorm, ← mul_asymOneNorm] at ht
  have hmul : (τ : ℝ) * (asymOneNorm (α i) (β i)
      (asymSoftThreshold ((τ : ℝ) * α i) ((τ : ℝ) * β i) (z i)) +
      (t - asymSoftThreshold ((τ : ℝ) * α i) ((τ : ℝ) * β i) (z i)) *
        ((τ : ℝ)⁻¹ * (z i - asymSoftThreshold ((τ : ℝ) * α i) ((τ : ℝ) * β i) (z i)))) ≤
      (τ : ℝ) * asymOneNorm (α i) (β i) t := by
    calc
      (τ : ℝ) * (asymOneNorm (α i) (β i)
          (asymSoftThreshold ((τ : ℝ) * α i) ((τ : ℝ) * β i) (z i)) +
          (t - asymSoftThreshold ((τ : ℝ) * α i) ((τ : ℝ) * β i) (z i)) *
            ((τ : ℝ)⁻¹ * (z i - asymSoftThreshold ((τ : ℝ) * α i) ((τ : ℝ) * β i) (z i))))
          = (τ : ℝ) * asymOneNorm (α i) (β i)
              (asymSoftThreshold ((τ : ℝ) * α i) ((τ : ℝ) * β i) (z i)) +
            (t - asymSoftThreshold ((τ : ℝ) * α i) ((τ : ℝ) * β i) (z i)) *
              (((τ : ℝ) * (τ : ℝ)⁻¹) *
                (z i - asymSoftThreshold ((τ : ℝ) * α i) ((τ : ℝ) * β i) (z i))) := by ring
      _ = (τ : ℝ) * asymOneNorm (α i) (β i)
            (asymSoftThreshold ((τ : ℝ) * α i) ((τ : ℝ) * β i) (z i)) +
          (t - asymSoftThreshold ((τ : ℝ) * α i) ((τ : ℝ) * β i) (z i)) *
            (z i - asymSoftThreshold ((τ : ℝ) * α i) ((τ : ℝ) * β i) (z i)) := by
            rw [mul_inv_cancel₀ hτpos.ne', one_mul]
      _ ≤ (τ : ℝ) * asymOneNorm (α i) (β i) t := ht
  exact le_of_mul_le_mul_left hmul hτpos

/-! ### Sharpness of the slope-sum hypothesis -/

/-- Sharpness of the slope-sum hypothesis `0 ≤ α + β`: whenever `α + β < 0`, the subdifferential
of `asymOneNorm α β` at `0` is empty and `asymOneNorm α β` fails to be convex on `ℝ`. -/
theorem subdifferential_asymOneNorm_empty_of_add_neg {α β : ℝ} (hneg : α + β < 0) :
    TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (asymOneNorm α β z : EReal)) 0 = ∅ ∧
      ¬ ConvexOn ℝ univ (asymOneNorm α β) := by
  refine ⟨?_, ?_⟩
  · ext g
    simp only [mem_empty_iff_false, iff_false]
    intro hg
    rw [TauCeti.mem_subdifferential_coe_iff] at hg
    have h1 := hg 1
    have h2 := hg (-1)
    simp only [innerₗ_real_apply, asymOneNorm_zero,
      asymOneNorm_of_pos α β (by norm_num : (0 : ℝ) < 1),
      asymOneNorm_of_neg α β (by norm_num : (-1 : ℝ) < 0)] at h1 h2
    linarith
  · intro hconv
    have h2 := hconv.2 (mem_univ (-1 : ℝ)) (mem_univ (1 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have harg : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 0 := by norm_num
    rw [harg, asymOneNorm_zero, asymOneNorm_of_neg α β (by norm_num : (-1 : ℝ) < 0),
      asymOneNorm_of_pos α β (by norm_num : (0 : ℝ) < 1)] at h2
    simp only [smul_eq_mul] at h2
    linarith

end Optimization
