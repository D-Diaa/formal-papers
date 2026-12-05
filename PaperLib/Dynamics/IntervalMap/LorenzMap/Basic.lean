module

public import PaperLib.Dynamics.Circle.MapLift
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Topology.Instances.AddCircle
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Piecewise-Linear Lorenz Maps and Homogeneous Positive-Slope Circle Conjugacies

One-dimensional piecewise-linear Lorenz maps with a single discontinuity at $0$, their
gap/circle/overlapping regime trichotomy and shared virtual fixed-point criterion, and two-branch
homogeneous positive-slope maps with logarithmic conjugacy to rigid rotations on `UnitAddCircle`:
- Piecewise-linear Lorenz maps (`PaperLib.Dynamics.pwlLorenzMap`), absorbing-interval admissibility
  (`PaperLib.Dynamics.IsAdmissibleLorenz`), and the mutually exclusive gap
  (`PaperLib.Dynamics.IsGapLorenz`), circle (`PaperLib.Dynamics.IsCircleLorenz`), and overlapping
  (`PaperLib.Dynamics.IsOverlappingLorenz`) regimes with rank-one image/preimage characterizations
  and virtual fixed-point coincidence.
- Two-branch homogeneous positive-slope maps (`PaperLib.Dynamics.homogTwoBranch`), absorbing entry
  into $[s_R h, s_L h)$ from $(0, \infty)$, logarithmic rotation number
  (`PaperLib.Dynamics.homogRotationNum`), and universal logarithmic phase semiconjugacy
  (`PaperLib.Dynamics.homogLogPhase`) to `Dynamics.circleRotation`.
- Rational slope resonance $s_L^p s_R^q = 1$ versus irrationality of
  `PaperLib.Dynamics.homogRotationNum`, periodic intervals of period $p + q$, global aperiodicity
  and dense orbits / $\omega$-limit sets on $[s_R h, s_L h]$, weak sensitivity to initial
  conditions with threshold $\delta = (s_L - s_R) h / 2$, zero planar Lebesgue measure of the
  rational resonance locus, and concrete rational/irrational benchmark witnesses.

## Main declarations
- `PaperLib.Dynamics.pwlLorenzMap`, `PaperLib.Dynamics.IsAdmissibleLorenz`,
  `PaperLib.Dynamics.IsGapLorenz`, `PaperLib.Dynamics.IsCircleLorenz`,
  `PaperLib.Dynamics.IsOverlappingLorenz`: piecewise-linear Lorenz maps and admissible regime
  predicates.
- `PaperLib.Dynamics.IsAdmissibleLorenz.mapsTo_Icc`,
  `PaperLib.Dynamics.IsAdmissibleLorenz.trichotomy`,
  `PaperLib.Dynamics.IsGapLorenz.injOn_Icc_diff_zero`,
  `PaperLib.Dynamics.IsGapLorenz.image_Icc_diff_zero_inter_gap_eq_empty`,
  `PaperLib.Dynamics.IsCircleLorenz.bijOn_Ico`,
  `PaperLib.Dynamics.IsCircleLorenz.closure_image_Icc`,
  `PaperLib.Dynamics.IsOverlappingLorenz.exists_two_preimages`,
  `PaperLib.Dynamics.circleLorenz_eq_iff_shared_virtual_fixedPt`: trichotomy, preimage structure,
  and shared virtual fixed-point characterization.
- `PaperLib.Dynamics.homogTwoBranch`, `PaperLib.Dynamics.homogRotationNum`,
  `PaperLib.Dynamics.homogLogPhase`: homogeneous two-branch circle map, logarithmic rotation
  number, and logarithmic phase map to `UnitAddCircle`.
- `PaperLib.Dynamics.bijOn_homogTwoBranch_Ico`,
  `PaperLib.Dynamics.exists_absorbing_homogTwoBranch_Ico`,
  `PaperLib.Dynamics.homogLogPhase_homogTwoBranch`,
  `PaperLib.Dynamics.bijOn_homogLogPhase_Ico`,
  `PaperLib.Dynamics.exists_pow_mul_pow_eq_one_iff_not_irrational`,
  `PaperLib.Dynamics.homogTwoBranch_iterate_eq_self_of_resonance`: absorbing interval, logarithmic
  conjugacy, and rational resonance periodicity.
- `PaperLib.Dynamics.homogTwoBranch_iterate_ne_self_of_irrational`,
  `PaperLib.Dynamics.omegaLimit_homogTwoBranch_of_irrational`,
  `PaperLib.Dynamics.closure_range_homogTwoBranch_iterate_of_irrational`,
  `PaperLib.Dynamics.weak_sensitivity_homogTwoBranch_of_irrational`,
  `PaperLib.Dynamics.volume_homogResonanceSet_eq_zero`: irrational dense dynamics, weak
  sensitivity, and zero planar measure of rational resonances.
-/

public section

namespace PaperLib.Dynamics

open _root_.Dynamics
open Filter Function MeasureTheory Set
open scoped Topology

/-! ### 1. Piecewise-linear Lorenz maps and the gap / circle / overlapping trichotomy -/

section PwlLorenzMap

/-- One-dimensional piecewise-linear Lorenz map with discontinuity at $0$:
$f(x) = a_L x + \mu_L$ for $x < 0$, $f(x) = a_R x + \mu_R$ for $x > 0$, and $f(0) = \mu_R$. -/
noncomputable def pwlLorenzMap (aL aR μL μR x : ℝ) : ℝ :=
  if x < 0 then aL * x + μL else if 0 < x then aR * x + μR else μR

theorem pwlLorenzMap_def (aL aR μL μR x : ℝ) :
    pwlLorenzMap aL aR μL μR x =
      if x < 0 then aL * x + μL else if 0 < x then aR * x + μR else μR := by rfl

@[simp, grind =] theorem pwlLorenzMap_of_neg {aL aR μL μR x : ℝ} (hx : x < 0) :
    pwlLorenzMap aL aR μL μR x = aL * x + μL := by simp [pwlLorenzMap_def, hx]

@[simp, grind =] theorem pwlLorenzMap_of_pos {aL aR μL μR x : ℝ} (hx : 0 < x) :
    pwlLorenzMap aL aR μL μR x = aR * x + μR := by
  simp [pwlLorenzMap_def, not_lt.mpr hx.le, hx]

@[simp, grind =] theorem pwlLorenzMap_zero (aL aR μL μR : ℝ) :
    pwlLorenzMap aL aR μL μR 0 = μR := by simp [pwlLorenzMap_def]

/-- On $[0, \infty)$, `pwlLorenzMap` agrees with its right affine branch
$x \mapsto a_R x + \mu_R$. -/
theorem pwlLorenzMap_of_nonneg {aL aR μL μR x : ℝ} (hx : 0 ≤ x) :
    pwlLorenzMap aL aR μL μR x = aR * x + μR := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · exact pwlLorenzMap_of_pos hpos

/-- Admissibility of a piecewise-linear Lorenz map on the absorbing interval $[\mu_R, \mu_L]$:
positive slopes $a_L, a_R > 0$, straddling offsets $\mu_R < 0 < \mu_L$, and forward-invariance
bounds $\mu_R \le a_L \mu_R + \mu_L$ and $a_R \mu_L + \mu_R \le \mu_L$. -/
def IsAdmissibleLorenz (aL aR μL μR : ℝ) : Prop :=
  0 < aL ∧ 0 < aR ∧ μR < 0 ∧ 0 < μL ∧ μR ≤ aL * μR + μL ∧ aR * μL + μR ≤ μL

theorem isAdmissibleLorenz_def (aL aR μL μR : ℝ) :
    IsAdmissibleLorenz aL aR μL μR =
      (0 < aL ∧ 0 < aR ∧ μR < 0 ∧ 0 < μL ∧ μR ≤ aL * μR + μL ∧ aR * μL + μR ≤ μL) := by rfl

@[grind =] theorem isAdmissibleLorenz_iff (aL aR μL μR : ℝ) :
    IsAdmissibleLorenz aL aR μL μR ↔
      0 < aL ∧ 0 < aR ∧ μR < 0 ∧ 0 < μL ∧ μR ≤ aL * μR + μL ∧ aR * μL + μR ≤ μL := by rfl

/-- Under `IsAdmissibleLorenz`, $[\mu_R, \mu_L]$ is forward invariant under `pwlLorenzMap`. -/
theorem IsAdmissibleLorenz.mapsTo_Icc {aL aR μL μR : ℝ} (h : IsAdmissibleLorenz aL aR μL μR) :
    MapsTo (pwlLorenzMap aL aR μL μR) (Icc μR μL) (Icc μR μL) := by
  rcases h with ⟨haL, haR, _, _, hL, hR⟩; intro x hx
  rcases lt_or_ge x 0 with hx0 | hx0
  · rw [pwlLorenzMap_of_neg hx0]; exact ⟨by nlinarith [hx.1], by nlinarith⟩
  · rw [pwlLorenzMap_of_nonneg hx0]; exact ⟨by nlinarith, by nlinarith [hx.2]⟩

/-- Under `IsAdmissibleLorenz`, $[\mu_R, \mu_L)$ is forward invariant under `pwlLorenzMap`. -/
theorem IsAdmissibleLorenz.mapsTo_Ico {aL aR μL μR : ℝ} (h : IsAdmissibleLorenz aL aR μL μR) :
    MapsTo (pwlLorenzMap aL aR μL μR) (Ico μR μL) (Ico μR μL) := by
  rcases h with ⟨haL, haR, _, _, hL, hR⟩; intro x hx
  rcases lt_or_ge x 0 with hx0 | hx0
  · rw [pwlLorenzMap_of_neg hx0]; exact ⟨by nlinarith [hx.1], by nlinarith⟩
  · rw [pwlLorenzMap_of_nonneg hx0]; exact ⟨by nlinarith, by nlinarith [hx.2]⟩

/-- Gap regime for an admissible Lorenz map: $a_R \mu_L + \mu_R < a_L \mu_R + \mu_L$. -/
def IsGapLorenz (aL aR μL μR : ℝ) : Prop :=
  IsAdmissibleLorenz aL aR μL μR ∧ aR * μL + μR < aL * μR + μL

theorem isGapLorenz_def (aL aR μL μR : ℝ) :
    IsGapLorenz aL aR μL μR =
      (IsAdmissibleLorenz aL aR μL μR ∧ aR * μL + μR < aL * μR + μL) := by rfl

@[grind =] theorem isGapLorenz_iff (aL aR μL μR : ℝ) :
    IsGapLorenz aL aR μL μR ↔
      IsAdmissibleLorenz aL aR μL μR ∧ aR * μL + μR < aL * μR + μL := by rfl

/-- Circle-map regime for a Lorenz map: $a_L, a_R > 0$, $\mu_R < 0 < \mu_L$, and
$a_R \mu_L + \mu_R = a_L \mu_R + \mu_L$. -/
def IsCircleLorenz (aL aR μL μR : ℝ) : Prop :=
  0 < aL ∧ 0 < aR ∧ μR < 0 ∧ 0 < μL ∧ aR * μL + μR = aL * μR + μL

theorem isCircleLorenz_def (aL aR μL μR : ℝ) :
    IsCircleLorenz aL aR μL μR =
      (0 < aL ∧ 0 < aR ∧ μR < 0 ∧ 0 < μL ∧ aR * μL + μR = aL * μR + μL) := by rfl

@[grind =] theorem isCircleLorenz_iff (aL aR μL μR : ℝ) :
    IsCircleLorenz aL aR μL μR ↔
      0 < aL ∧ 0 < aR ∧ μR < 0 ∧ 0 < μL ∧ aR * μL + μR = aL * μR + μL := by rfl

/-- Every circle-regime Lorenz map automatically satisfies absorbing-interval admissibility. -/
theorem IsCircleLorenz.isAdmissibleLorenz {aL aR μL μR : ℝ} (h : IsCircleLorenz aL aR μL μR) :
    IsAdmissibleLorenz aL aR μL μR := by
  rcases h with ⟨haL, haR, hμR, hμL, heq⟩
  exact ⟨haL, haR, hμR, hμL, by nlinarith, by nlinarith⟩

/-- Characterization of `IsCircleLorenz` as `IsAdmissibleLorenz` with equal critical images. -/
theorem isCircleLorenz_iff_isAdmissibleLorenz (aL aR μL μR : ℝ) :
    IsCircleLorenz aL aR μL μR ↔
      IsAdmissibleLorenz aL aR μL μR ∧ aR * μL + μR = aL * μR + μL := by
  exact ⟨fun h ↦ ⟨h.isAdmissibleLorenz, h.2.2.2.2⟩,
    fun ⟨hadm, heq⟩ ↦ ⟨hadm.1, hadm.2.1, hadm.2.2.1, hadm.2.2.2.1, heq⟩⟩

/-- Overlapping regime for an admissible Lorenz map: $a_L \mu_R + \mu_L < a_R \mu_L + \mu_R$. -/
def IsOverlappingLorenz (aL aR μL μR : ℝ) : Prop :=
  IsAdmissibleLorenz aL aR μL μR ∧ aL * μR + μL < aR * μL + μR

theorem isOverlappingLorenz_def (aL aR μL μR : ℝ) :
    IsOverlappingLorenz aL aR μL μR =
      (IsAdmissibleLorenz aL aR μL μR ∧ aL * μR + μL < aR * μL + μR) := by rfl

@[grind =] theorem isOverlappingLorenz_iff (aL aR μL μR : ℝ) :
    IsOverlappingLorenz aL aR μL μR ↔
      IsAdmissibleLorenz aL aR μL μR ∧ aL * μR + μL < aR * μL + μR := by rfl

/-- Every admissible piecewise-linear Lorenz map falls into the gap, circle, or overlapping
regime. -/
theorem IsAdmissibleLorenz.trichotomy {aL aR μL μR : ℝ} (h : IsAdmissibleLorenz aL aR μL μR) :
    IsGapLorenz aL aR μL μR ∨ IsCircleLorenz aL aR μL μR ∨ IsOverlappingLorenz aL aR μL μR := by
  rcases lt_trichotomy (aR * μL + μR) (aL * μR + μL) with hlt | heq | hgt
  · exact Or.inl ⟨h, hlt⟩
  · exact Or.inr (Or.inl ((isCircleLorenz_iff_isAdmissibleLorenz aL aR μL μR).mpr ⟨h, heq⟩))
  · exact Or.inr (Or.inr ⟨h, hgt⟩)

/-- Mutual exclusivity between `IsGapLorenz` and `IsCircleLorenz`. -/
theorem IsGapLorenz.not_isCircleLorenz {aL aR μL μR : ℝ} (h : IsGapLorenz aL aR μL μR) :
    ¬ IsCircleLorenz aL aR μL μR := fun hc ↦ h.2.ne hc.2.2.2.2

/-- Mutual exclusivity between `IsGapLorenz` and `IsOverlappingLorenz`. -/
theorem IsGapLorenz.not_isOverlappingLorenz {aL aR μL μR : ℝ} (h : IsGapLorenz aL aR μL μR) :
    ¬ IsOverlappingLorenz aL aR μL μR := fun ho ↦ lt_asymm h.2 ho.2

/-- Mutual exclusivity between `IsCircleLorenz` and `IsOverlappingLorenz`. -/
theorem IsCircleLorenz.not_isOverlappingLorenz {aL aR μL μR : ℝ} (h : IsCircleLorenz aL aR μL μR) :
    ¬ IsOverlappingLorenz aL aR μL μR := fun ho ↦ ho.2.ne' h.2.2.2.2

/-- In the gap regime, `pwlLorenzMap` is injective on $[\mu_R, \mu_L]$. -/
theorem IsGapLorenz.injOn_Icc {aL aR μL μR : ℝ} (h : IsGapLorenz aL aR μL μR) :
    InjOn (pwlLorenzMap aL aR μL μR) (Icc μR μL) := by
  rcases h with ⟨⟨haL, haR, _, _, _, _⟩, hgap⟩; intro x hx y hy hxy
  rcases lt_or_ge x 0 with hx0 | hx0 <;> rcases lt_or_ge y 0 with hy0 | hy0
  · rw [pwlLorenzMap_of_neg hx0, pwlLorenzMap_of_neg hy0] at hxy; nlinarith
  · rw [pwlLorenzMap_of_neg hx0, pwlLorenzMap_of_nonneg hy0] at hxy; exfalso; nlinarith [hx.1, hy.2]
  · rw [pwlLorenzMap_of_nonneg hx0, pwlLorenzMap_of_neg hy0] at hxy; exfalso; nlinarith [hx.2, hy.1]
  · rw [pwlLorenzMap_of_nonneg hx0, pwlLorenzMap_of_nonneg hy0] at hxy; nlinarith

/-- In the gap regime, `pwlLorenzMap` is injective on $[\mu_R, \mu_L] \setminus \{0\}$. -/
theorem IsGapLorenz.injOn_Icc_diff_zero {aL aR μL μR : ℝ} (h : IsGapLorenz aL aR μL μR) :
    InjOn (pwlLorenzMap aL aR μL μR) (Icc μR μL \ {0}) :=
  h.injOn_Icc.mono sdiff_subset

/-- In the gap regime, $(a_R \mu_L + \mu_R, a_L \mu_R + \mu_L)$ is disjoint from the image of
$[\mu_R, \mu_L]$. -/
theorem IsGapLorenz.image_Icc_inter_gap_eq_empty {aL aR μL μR : ℝ} (h : IsGapLorenz aL aR μL μR) :
    (pwlLorenzMap aL aR μL μR '' Icc μR μL) ∩ Ioo (aR * μL + μR) (aL * μR + μL) = ∅ := by
  rcases h with ⟨⟨haL, haR, _, _, _, _⟩, _⟩
  refine eq_empty_iff_forall_notMem.mpr fun _ ⟨⟨x, hx, hfx⟩, hy⟩ ↦ ?_
  rw [← hfx] at hy
  rcases lt_or_ge x 0 with hx0 | hx0
  · rw [pwlLorenzMap_of_neg hx0] at hy; nlinarith [hx.1, hy.2]
  · rw [pwlLorenzMap_of_nonneg hx0] at hy; nlinarith [hx.2, hy.1]

/-- In the gap regime, $(a_R \mu_L + \mu_R, a_L \mu_R + \mu_L)$ is disjoint from the image of
$[\mu_R, \mu_L] \setminus \{0\}$. -/
theorem IsGapLorenz.image_Icc_diff_zero_inter_gap_eq_empty {aL aR μL μR : ℝ}
    (h : IsGapLorenz aL aR μL μR) :
    (pwlLorenzMap aL aR μL μR '' (Icc μR μL \ {0})) ∩
      Ioo (aR * μL + μR) (aL * μR + μL) = ∅ :=
  subset_empty_iff.mp <|
    (inter_subset_inter_left _ (image_mono sdiff_subset)).trans
      h.image_Icc_inter_gap_eq_empty.subset

/-- In the circle regime, `pwlLorenzMap` restricts to a bijection on $[\mu_R, \mu_L)$. -/
theorem IsCircleLorenz.bijOn_Ico {aL aR μL μR : ℝ} (h : IsCircleLorenz aL aR μL μR) :
    BijOn (pwlLorenzMap aL aR μL μR) (Ico μR μL) (Ico μR μL) := by
  have hadm := h.isAdmissibleLorenz
  rcases h with ⟨haL, haR, hμR, hμL, heq⟩
  refine ⟨hadm.mapsTo_Ico, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases lt_or_ge x 0 with hx0 | hx0 <;> rcases lt_or_ge y 0 with hy0 | hy0
    · rw [pwlLorenzMap_of_neg hx0, pwlLorenzMap_of_neg hy0] at hxy; nlinarith
    · rw [pwlLorenzMap_of_neg hx0, pwlLorenzMap_of_nonneg hy0] at hxy
      exfalso; nlinarith [hx.1, hy.2]
    · rw [pwlLorenzMap_of_nonneg hx0, pwlLorenzMap_of_neg hy0] at hxy
      exfalso; nlinarith [hx.2, hy.1]
    · rw [pwlLorenzMap_of_nonneg hx0, pwlLorenzMap_of_nonneg hy0] at hxy; nlinarith
  · intro y hy
    rcases lt_or_ge y (aR * μL + μR) with hyc | hyc
    · have h0 : 0 ≤ (y - μR) / aR := div_nonneg (by linarith [hy.1]) haR.le
      refine ⟨(y - μR) / aR, ⟨by linarith, (div_lt_iff₀ haR).mpr (by linarith)⟩, ?_⟩
      rw [pwlLorenzMap_of_nonneg h0, mul_div_cancel₀ _ haR.ne', sub_add_cancel]
    · have h0 : (y - μL) / aL < 0 := div_neg_of_neg_of_pos (by linarith [hy.2]) haL
      refine ⟨(y - μL) / aL, ⟨(le_div_iff₀ haL).mpr (by linarith [heq, hyc]), by linarith⟩, ?_⟩
      rw [pwlLorenzMap_of_neg h0, mul_div_cancel₀ _ haL.ne', sub_add_cancel]

/-- In the circle regime, `pwlLorenzMap '' Ico μR μL = Ico μR μL`. -/
theorem IsCircleLorenz.image_Ico {aL aR μL μR : ℝ} (h : IsCircleLorenz aL aR μL μR) :
    pwlLorenzMap aL aR μL μR '' Ico μR μL = Ico μR μL := h.bijOn_Ico.image_eq

/-- In the circle regime, `pwlLorenzMap '' Icc μR μL = Ico μR μL` (as $f(0) = \mu_R$ and $\mu_L$ is
approached as $x \to 0^-$). -/
theorem IsCircleLorenz.image_Icc {aL aR μL μR : ℝ} (h : IsCircleLorenz aL aR μL μR) :
    pwlLorenzMap aL aR μL μR '' Icc μR μL = Ico μR μL := by
  refine Subset.antisymm ?_ (h.image_Ico ▸ image_mono Ico_subset_Icc_self)
  rcases h with ⟨haL, haR, hμR, hμL, heq⟩
  rintro _ ⟨x, hx, hfx⟩; rw [← hfx]
  rcases lt_or_ge x 0 with hx0 | hx0
  · rw [pwlLorenzMap_of_neg hx0]; exact ⟨by nlinarith [hx.1], by nlinarith⟩
  · rw [pwlLorenzMap_of_nonneg hx0]; exact ⟨by nlinarith, by nlinarith [hx.2]⟩

/-- In the circle regime, `closure (pwlLorenzMap '' Icc μR μL) = Icc μR μL`. -/
theorem IsCircleLorenz.closure_image_Icc {aL aR μL μR : ℝ} (h : IsCircleLorenz aL aR μL μR) :
    closure (pwlLorenzMap aL aR μL μR '' Icc μR μL) = Icc μR μL := by
  rw [h.image_Icc, closure_Ico (by linarith [h.2.2.1, h.2.2.2.1])]

/-- In the circle regime, $\mu_L$ is not attained on $[\mu_R, \mu_L]$ by the right-continuous map
`pwlLorenzMap`. -/
theorem IsCircleLorenz.not_mem_image_Icc {aL aR μL μR : ℝ} (h : IsCircleLorenz aL aR μL μR) :
    μL ∉ pwlLorenzMap aL aR μL μR '' Icc μR μL := by rw [h.image_Icc]; simp

/-- In the overlapping regime, every $y \in (a_L \mu_R + \mu_L, a_R \mu_L + \mu_R)$ admits two
rank-one preimages, one in $(\mu_R, 0)$ and one in $(0, \mu_L)$. -/
theorem IsOverlappingLorenz.exists_two_preimages {aL aR μL μR : ℝ}
    (h : IsOverlappingLorenz aL aR μL μR) :
    ∀ y ∈ Ioo (aL * μR + μL) (aR * μL + μR),
      ∃ x₁ ∈ Ioo μR 0, ∃ x₂ ∈ Ioo 0 μL,
        pwlLorenzMap aL aR μL μR x₁ = y ∧ pwlLorenzMap aL aR μL μR x₂ = y := by
  rcases h with ⟨⟨haL, haR, _, _, hL, hR⟩, _⟩; intro y hy
  have hx₁_mem : (y - μL) / aL ∈ Ioo μR 0 :=
    ⟨(lt_div_iff₀ haL).mpr (by linarith [hy.1]),
      div_neg_of_neg_of_pos (by linarith [hy.2, hR]) haL⟩
  have hx₂_mem : (y - μR) / aR ∈ Ioo 0 μL :=
    ⟨div_pos (by linarith [hy.1, hL]) haR, (div_lt_iff₀ haR).mpr (by linarith [hy.2])⟩
  refine ⟨(y - μL) / aL, hx₁_mem, (y - μR) / aR, hx₂_mem, ?_, ?_⟩
  · rw [pwlLorenzMap_of_neg hx₁_mem.2, mul_div_cancel₀ _ haL.ne', sub_add_cancel]
  · rw [pwlLorenzMap_of_pos hx₂_mem.1, mul_div_cancel₀ _ haR.ne', sub_add_cancel]

/-- Shared virtual fixed-point criterion for $a_R \mu_L + \mu_R = a_L \mu_R + \mu_L$ under
$\mu_R < 0 < \mu_L$. -/
theorem circleLorenz_eq_iff_shared_virtual_fixedPt {aL aR μL μR : ℝ}
    (hμR : μR < 0) (hμL : 0 < μL) :
    aR * μL + μR = aL * μR + μL ↔
      (aL = 1 ∧ aR = 1) ∨ (aL ≠ 1 ∧ aR ≠ 1 ∧ μL / (1 - aL) = μR / (1 - aR)) := by
  constructor
  · intro heq
    have hprod : μR * (1 - aL) = μL * (1 - aR) := by linarith
    by_cases h1 : aL = 1
    · refine Or.inl ⟨h1, ?_⟩
      have h0 : μL * (1 - aR) = 0 := by rw [← hprod, h1, sub_self, mul_zero]
      rcases mul_eq_zero.mp h0 with hμL0 | haR1 <;> linarith
    · have h1L : 1 - aL ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
      have h2 : aR ≠ 1 := fun h2 ↦ by
        rw [h2, sub_self, mul_zero] at hprod; exact mul_ne_zero hμR.ne h1L hprod
      refine Or.inr ⟨h1, h2, ?_⟩
      rw [div_eq_div_iff h1L (sub_ne_zero.mpr (Ne.symm h2))]; linarith
  · rintro (⟨rfl, rfl⟩ | ⟨h1, h2, hdiv⟩)
    · ring
    · rw [div_eq_div_iff (sub_ne_zero.mpr (Ne.symm h1)) (sub_ne_zero.mpr (Ne.symm h2))] at hdiv
      linarith

/-- Shared virtual fixed-point characterization of `IsCircleLorenz`. -/
theorem isCircleLorenz_iff_shared_virtual_fixedPt {aL aR μL μR : ℝ} :
    IsCircleLorenz aL aR μL μR ↔
      0 < aL ∧ 0 < aR ∧ μR < 0 ∧ 0 < μL ∧
        ((aL = 1 ∧ aR = 1) ∨ (aL ≠ 1 ∧ aR ≠ 1 ∧ μL / (1 - aL) = μR / (1 - aR))) :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    (circleLorenz_eq_iff_shared_virtual_fixedPt h.2.2.1 h.2.2.2.1).mp h.2.2.2.2⟩,
   fun ⟨haL, haR, hμR, hμL, hv⟩ ↦
    ⟨haL, haR, hμR, hμL,
      (circleLorenz_eq_iff_shared_virtual_fixedPt hμR hμL).mpr hv⟩⟩

/-- Concrete gap-regime witness: $a_L = a_R = 1/2$, $\mu_L = 1$, $\mu_R = -1$. -/
theorem isGapLorenz_half_half_one_neg_one : IsGapLorenz (1 / 2) (1 / 2) 1 (-1) := by
  rw [isGapLorenz_iff, isAdmissibleLorenz_iff]; norm_num

/-- Concrete non-translation circle-regime witness: $a_L = 2$, $a_R = 1/2$, $\mu_L = 1$,
$\mu_R = -1/2$ share the virtual fixed point $-1$. -/
theorem isCircleLorenz_two_half_one_neg_half : IsCircleLorenz 2 (1 / 2) 1 (-1 / 2) := by
  rw [isCircleLorenz_iff]; norm_num

/-- Concrete overlapping-regime witness: $a_L = a_R = 3/2$, $\mu_L = 1$, $\mu_R = -1$. -/
theorem isOverlappingLorenz_three_halves : IsOverlappingLorenz (3 / 2) (3 / 2) 1 (-1) := by
  rw [isOverlappingLorenz_iff, isAdmissibleLorenz_iff]; norm_num

end PwlLorenzMap

/-! ### 2. Homogeneous positive-slope circle maps, logarithmic conjugacy, and weak sensitivity -/

section HomogTwoBranch

/-- Two-branch homogeneous piecewise-linear map with discontinuity at $h$:
$F(x) = s_L x$ for $x < h$ and $F(x) = s_R x$ for $x \ge h$. -/
noncomputable def homogTwoBranch (h sL sR x : ℝ) : ℝ :=
  if x < h then sL * x else sR * x

theorem homogTwoBranch_def (h sL sR x : ℝ) :
    homogTwoBranch h sL sR x = if x < h then sL * x else sR * x := by rfl

@[simp, grind =] theorem homogTwoBranch_of_lt {h sL sR x : ℝ} (hx : x < h) :
    homogTwoBranch h sL sR x = sL * x := by simp [homogTwoBranch_def, hx]

@[simp, grind =] theorem homogTwoBranch_of_ge {h sL sR x : ℝ} (hx : h ≤ x) :
    homogTwoBranch h sL sR x = sR * x := by simp [homogTwoBranch_def, not_lt.mpr hx]

/-- Affine-translation conjugacy from a circle-regime piecewise-linear Lorenz map with $a_L > 1$
to `homogTwoBranch`: shifting by $h = \mu_L / (a_L - 1) > 0$ intertwines `pwlLorenzMap` with
`homogTwoBranch h aL aR`. -/
theorem IsCircleLorenz.pwlLorenzMap_add_eq_homogTwoBranch {aL aR μL μR : ℝ}
    (h : IsCircleLorenz aL aR μL μR) (haL : 1 < aL) (x : ℝ) :
    pwlLorenzMap aL aR μL μR x + μL / (aL - 1) =
      homogTwoBranch (μL / (aL - 1)) aL aR (x + μL / (aL - 1)) := by
  rcases h with ⟨_, _, _, _, heq⟩
  set s := μL / (aL - 1)
  have haL1 : aL - 1 ≠ 0 := sub_ne_zero.mpr haL.ne'
  have hs_eq : (aL - 1) * s = μL := mul_div_cancel₀ μL haL1
  have hsL : μL + s = aL * s := by
    calc μL + s = (aL - 1) * s + s := by rw [hs_eq]
      _ = aL * s := by ring
  have hsR : μR + s = aR * s := by
    refine mul_left_cancel₀ haL1 ?_
    calc (aL - 1) * (μR + s) = aL * μR - μR + (aL - 1) * s := by ring
      _ = aL * μR - μR + μL := by rw [hs_eq]
      _ = aR * μL := by linarith
      _ = aR * ((aL - 1) * s) := by rw [hs_eq]
      _ = (aL - 1) * (aR * s) := by ring
  rcases lt_or_ge x 0 with hx | hx
  · have hxs : x + s < s := by linarith
    rw [pwlLorenzMap_of_neg hx, homogTwoBranch_of_lt hxs, add_assoc, hsL]; ring
  · have hxs : s ≤ x + s := by linarith
    rw [pwlLorenzMap_of_nonneg hx, homogTwoBranch_of_ge hxs, add_assoc, hsR]; ring

private lemma homogTwoBranch_pos {h sL sR x : ℝ} (hsR : 0 < sR) (hsL : 1 < sL) (hx : 0 < x) :
    0 < homogTwoBranch h sL sR x := by
  rcases lt_or_ge x h with hlt | hge
  · rw [homogTwoBranch_of_lt hlt]; positivity
  · rw [homogTwoBranch_of_ge hge]; positivity

private lemma homogTwoBranch_iterate_pos {h sL sR x : ℝ} (hsR : 0 < sR) (hsL : 1 < sL)
    (hx : 0 < x) (n : ℕ) : 0 < (homogTwoBranch h sL sR)^[n] x := by
  induction n with
  | zero => exact hx
  | succ k ih => rw [iterate_succ_apply']; exact homogTwoBranch_pos hsR hsL ih

/-- Under $0 < s_R < 1 < s_L$ and $h > 0$, $[s_R h, s_L h]$ is forward invariant under
`homogTwoBranch`. -/
theorem mapsTo_homogTwoBranch_Icc {h sL sR : ℝ} (hsR0 : 0 < sR) (hsR1 : sR < 1)
    (hsL : 1 < sL) (hh : 0 < h) :
    MapsTo (homogTwoBranch h sL sR) (Icc (sR * h) (sL * h)) (Icc (sR * h) (sL * h)) := by
  intro x hx; have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
  rcases lt_or_ge x h with hlt | hge
  · rw [homogTwoBranch_of_lt hlt]; exact ⟨by nlinarith [hx.1], by nlinarith⟩
  · rw [homogTwoBranch_of_ge hge]; exact ⟨by nlinarith, by nlinarith [hx.2]⟩

/-- Under $0 < s_R < 1 < s_L$ and $h > 0$, $[s_R h, s_L h)$ is forward invariant under
`homogTwoBranch`. -/
theorem mapsTo_homogTwoBranch_Ico {h sL sR : ℝ} (hsR0 : 0 < sR) (hsR1 : sR < 1)
    (hsL : 1 < sL) (hh : 0 < h) :
    MapsTo (homogTwoBranch h sL sR) (Ico (sR * h) (sL * h)) (Ico (sR * h) (sL * h)) := by
  intro x hx; have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
  rcases lt_or_ge x h with hlt | hge
  · rw [homogTwoBranch_of_lt hlt]; exact ⟨by nlinarith [hx.1], by nlinarith⟩
  · rw [homogTwoBranch_of_ge hge]; exact ⟨by nlinarith, by nlinarith [hx.2]⟩

/-- Under $0 < s_R < 1 < s_L$ and $h > 0$, `homogTwoBranch` restricts to a bijection on
$[s_R h, s_L h)$. -/
theorem bijOn_homogTwoBranch_Ico {h sL sR : ℝ} (hsR0 : 0 < sR) (hsR1 : sR < 1)
    (hsL : 1 < sL) (hh : 0 < h) :
    BijOn (homogTwoBranch h sL sR) (Ico (sR * h) (sL * h)) (Ico (sR * h) (sL * h)) := by
  have hsL0 : 0 < sL := by linarith
  refine ⟨mapsTo_homogTwoBranch_Ico hsR0 hsR1 hsL hh, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases lt_or_ge x h with hx0 | hx0 <;> rcases lt_or_ge y h with hy0 | hy0
    · rw [homogTwoBranch_of_lt hx0, homogTwoBranch_of_lt hy0] at hxy; nlinarith
    · rw [homogTwoBranch_of_lt hx0, homogTwoBranch_of_ge hy0] at hxy
      exfalso; nlinarith [hx.1, hy.2]
    · rw [homogTwoBranch_of_ge hx0, homogTwoBranch_of_lt hy0] at hxy
      exfalso; nlinarith [hx.2, hy.1]
    · rw [homogTwoBranch_of_ge hx0, homogTwoBranch_of_ge hy0] at hxy; nlinarith
  · intro y hy
    rcases lt_or_ge y (sL * sR * h) with hyc | hyc
    · have h1 : h ≤ y / sR := (le_div_iff₀ hsR0).mpr (by linarith [hy.1])
      refine ⟨y / sR, ⟨by nlinarith, (div_lt_iff₀ hsR0).mpr (by linarith)⟩, ?_⟩
      rw [homogTwoBranch_of_ge h1, mul_div_cancel₀ _ hsR0.ne']
    · have h2 : y / sL < h := (div_lt_iff₀ hsL0).mpr (by linarith [hy.2])
      refine ⟨y / sL, ⟨(le_div_iff₀ hsL0).mpr (by linarith), by nlinarith⟩, ?_⟩
      rw [homogTwoBranch_of_lt h2, mul_div_cancel₀ _ hsL0.ne']

/-- Under $0 < s_R < 1 < s_L$ and $h > 0$, `homogTwoBranch '' Ico (sR * h) (sL * h)` equals
$[s_R h, s_L h)$. -/
theorem image_homogTwoBranch_Ico {h sL sR : ℝ} (hsR0 : 0 < sR) (hsR1 : sR < 1)
    (hsL : 1 < sL) (hh : 0 < h) :
    homogTwoBranch h sL sR '' Ico (sR * h) (sL * h) = Ico (sR * h) (sL * h) :=
  (bijOn_homogTwoBranch_Ico hsR0 hsR1 hsL hh).image_eq

/-- Under $0 < s_R < 1 < s_L$ and $h > 0$, `homogTwoBranch '' Icc (sR * h) (sL * h)` equals
$[s_R h, s_L h)$. -/
theorem image_homogTwoBranch_Icc {h sL sR : ℝ} (hsR0 : 0 < sR) (hsR1 : sR < 1)
    (hsL : 1 < sL) (hh : 0 < h) :
    homogTwoBranch h sL sR '' Icc (sR * h) (sL * h) = Ico (sR * h) (sL * h) := by
  refine Subset.antisymm ?_
    (image_homogTwoBranch_Ico hsR0 hsR1 hsL hh ▸ image_mono Ico_subset_Icc_self)
  rintro _ ⟨x, hx, hfx⟩; rw [← hfx]
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
  rcases lt_or_ge x h with hlt | hge
  · rw [homogTwoBranch_of_lt hlt]; exact ⟨by nlinarith [hx.1], by nlinarith⟩
  · rw [homogTwoBranch_of_ge hge]; exact ⟨by nlinarith, by nlinarith [hx.2]⟩

/-- Under $0 < s_R < 1 < s_L$ and $h > 0$, `closure (homogTwoBranch '' Icc (sR * h) (sL * h))`
equals $[s_R h, s_L h]$. -/
theorem closure_image_homogTwoBranch_Icc {h sL sR : ℝ} (hsR0 : 0 < sR) (hsR1 : sR < 1)
    (hsL : 1 < sL) (hh : 0 < h) :
    closure (homogTwoBranch h sL sR '' Icc (sR * h) (sL * h)) = Icc (sR * h) (sL * h) := by
  rw [image_homogTwoBranch_Icc hsR0 hsR1 hsL hh, closure_Ico (by nlinarith)]

/-- Under $0 < s_R < 1 < s_L$ and $h > 0$, $s_L h$ is not attained on $[s_R h, s_L h]$ by
`homogTwoBranch`. -/
theorem not_mem_image_homogTwoBranch_Icc {h sL sR : ℝ} (hsR0 : 0 < sR) (hsR1 : sR < 1)
    (hsL : 1 < sL) (hh : 0 < h) :
    sL * h ∉ homogTwoBranch h sL sR '' Icc (sR * h) (sL * h) := by
  rw [image_homogTwoBranch_Icc hsR0 hsR1 hsL hh]; simp

/-- Absorbing entry on $(0, \infty)$: under $0 < s_R < 1 < s_L$ and $h > 0$, every $x > 0$ enters
$[s_R h, s_L h)$ in finitely many steps and remains inside thereafter. -/
theorem exists_absorbing_homogTwoBranch_Ico {h sL sR : ℝ} (hsR0 : 0 < sR) (hsR1 : sR < 1)
    (hsL : 1 < sL) (hh : 0 < h) :
    ∀ x > 0, ∃ N : ℕ, ∀ n ≥ N, (homogTwoBranch h sL sR)^[n] x ∈ Ico (sR * h) (sL * h) := by
  classical
  have hmaps := mapsTo_homogTwoBranch_Ico hsR0 hsR1 hsL hh
  suffices hentry : ∀ x > 0, ∃ N : ℕ, (homogTwoBranch h sL sR)^[N] x ∈ Ico (sR * h) (sL * h) by
    intro x hx; obtain ⟨N, hN⟩ := hentry x hx
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [(Nat.sub_add_cancel hn).symm, iterate_add_apply]
    exact (hmaps.iterate (n - N)) hN
  intro x hx
  rcases lt_or_ge x (sR * h) with hlow | hmid
  · have htend : Tendsto (fun k : ℕ ↦ sL ^ k * x) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hsL).atTop_mul_const hx
    have hex : ∃ k : ℕ, sR * h ≤ sL ^ k * x := (htend.eventually_ge_atTop (sR * h)).exists
    have hk_spec : sR * h ≤ sL ^ (Nat.find hex) * x := Nat.find_spec hex
    have hk_ne : Nat.find hex ≠ 0 := fun hk0 ↦ by simp [hk0] at hk_spec; linarith
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
    have hm_lt : sL ^ m * x < sR * h :=
      not_le.mp (Nat.find_min hex (hm_eq ▸ Nat.lt_succ_self m))
    have hm_spec : sR * h ≤ sL ^ (m + 1) * x := by simpa [hm_eq] using hk_spec
    have hm_lt_h : sL ^ m * x < h := lt_trans hm_lt (by nlinarith)
    have hiter : ∀ j ≤ m, (homogTwoBranch h sL sR)^[j] x = sL ^ j * x := by
      intro j hj; induction j with
      | zero => simp
      | succ i ih =>
        have hi : i ≤ m := Nat.le_of_succ_le hj
        have hpow_le : sL ^ i * x ≤ sL ^ m * x :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hsL.le hi) hx.le
        rw [iterate_succ_apply', ih hi, homogTwoBranch_of_lt (by linarith), pow_succ', mul_assoc]
    refine ⟨m + 1, ?_⟩
    rw [iterate_succ_apply', hiter m le_rfl, homogTwoBranch_of_lt hm_lt_h]
    exact ⟨by simpa [pow_succ', mul_assoc] using hm_spec,
      mul_lt_mul_of_pos_left hm_lt_h (by linarith)⟩
  · rcases lt_or_ge x (sL * h) with hhi | hhi
    · exact ⟨0, ⟨hmid, hhi⟩⟩
    · have htend : Tendsto (fun k : ℕ ↦ sR ^ k * x) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hsR0.le hsR1).mul_const x
      have hex : ∃ k : ℕ, sR ^ k * x < sL * h :=
        (htend.eventually (Iio_mem_nhds (by positivity))).exists
      have hk_spec : sR ^ (Nat.find hex) * x < sL * h := Nat.find_spec hex
      have hk_ne : Nat.find hex ≠ 0 := fun hk0 ↦ by simp [hk0] at hk_spec; linarith
      obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
      have hm_ge : sL * h ≤ sR ^ m * x :=
        not_lt.mp (Nat.find_min hex (hm_eq ▸ Nat.lt_succ_self m))
      have hm_spec : sR ^ (m + 1) * x < sL * h := by simpa [hm_eq] using hk_spec
      have hm_gt_h : h < sR ^ m * x := lt_of_lt_of_le (by nlinarith) hm_ge
      have hiter : ∀ j ≤ m, (homogTwoBranch h sL sR)^[j] x = sR ^ j * x := by
        intro j hj; induction j with
        | zero => simp
        | succ i ih =>
          have hi : i ≤ m := Nat.le_of_succ_le hj
          have hpow_ge : sR ^ m * x ≤ sR ^ i * x :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hsR0.le hsR1.le hi) hx.le
          rw [iterate_succ_apply', ih hi, homogTwoBranch_of_ge (by linarith), pow_succ', mul_assoc]
      refine ⟨m + 1, ?_⟩
      rw [iterate_succ_apply', hiter m le_rfl, homogTwoBranch_of_ge hm_gt_h.le]
      exact ⟨mul_le_mul_of_nonneg_left hm_gt_h.le hsR0.le,
        by simpa [pow_succ', mul_assoc] using hm_spec⟩

/-- Logarithmic rotation number $\rho(s_L, s_R) = \frac{\log s_L}{\log s_L - \log s_R}$. -/
noncomputable def homogRotationNum (sL sR : ℝ) : ℝ :=
  Real.log sL / (Real.log sL - Real.log sR)

theorem homogRotationNum_def (sL sR : ℝ) :
    homogRotationNum sL sR = Real.log sL / (Real.log sL - Real.log sR) := by rfl

theorem homogRotationNum_apply (sL sR : ℝ) :
    homogRotationNum sL sR = Real.log sL / (Real.log sL - Real.log sR) := by rfl

/-- Logarithmic phase coordinate $\Phi(x) = \frac{\log(x / (s_R h))}{\log s_L - \log s_R} \bmod 1$
in `UnitAddCircle`. -/
noncomputable def homogLogPhase (h sL sR x : ℝ) : UnitAddCircle :=
  ((Real.log (x / (sR * h)) / (Real.log sL - Real.log sR) : ℝ) : UnitAddCircle)

theorem homogLogPhase_def (h sL sR x : ℝ) :
    homogLogPhase h sL sR x =
      ((Real.log (x / (sR * h)) / (Real.log sL - Real.log sR) : ℝ) : UnitAddCircle) := by rfl

@[simp, grind =] theorem homogLogPhase_apply (h sL sR x : ℝ) :
    homogLogPhase h sL sR x =
      ((Real.log (x / (sR * h)) / (Real.log sL - Real.log sR) : ℝ) : UnitAddCircle) := by rfl

private lemma log_diff_pos {sL sR : ℝ} (hsR0 : 0 < sR) (hsR1 : sR < 1) (hsL : 1 < sL) :
    0 < Real.log sL - Real.log sR := by
  linarith [Real.log_pos hsL, Real.log_neg hsR0 hsR1]

/-- Under $0 < s_R < 1 < s_L$, `homogRotationNum sL sR` lies strictly in $(0, 1)$. -/
theorem homogRotationNum_mem_Ioo {sL sR : ℝ} (hsR0 : 0 < sR) (hsR1 : sR < 1) (hsL : 1 < sL) :
    homogRotationNum sL sR ∈ Ioo 0 1 := by
  have hL : 0 < Real.log sL := Real.log_pos hsL
  have hR : Real.log sR < 0 := Real.log_neg hsR0 hsR1
  have hden : 0 < Real.log sL - Real.log sR := by linarith
  rw [homogRotationNum_def]
  exact ⟨div_pos hL hden, (div_lt_one hden).mpr (by linarith)⟩

/-- Poincaré rotation number of `circleRotation (homogRotationNum sL sR)` equals
`homogRotationNum sL sR`. -/
theorem circleRotationNumber_homogRotationNum {sL sR : ℝ} (hsR0 : 0 < sR) (hsR1 : sR < 1)
    (hsL : 1 < sL) :
    circleRotationNumber (circleRotation (homogRotationNum sL sR)) = homogRotationNum sL sR := by
  have hmem := homogRotationNum_mem_Ioo hsR0 hsR1 hsL
  rw [circleRotationNumber_circleRotation]
  exact Int.fract_eq_self.mpr ⟨hmem.1.le, hmem.2⟩

/-- Universal logarithmic semiconjugacy on $(0, \infty)$: `homogLogPhase` intertwines
`homogTwoBranch` with rigid rotation by `homogRotationNum sL sR` on `UnitAddCircle`. -/
theorem homogLogPhase_homogTwoBranch {h sL sR : ℝ} (hsR0 : 0 < sR) (hsR1 : sR < 1)
    (hsL : 1 < sL) (hh : 0 < h) :
    ∀ x > 0,
      homogLogPhase h sL sR (homogTwoBranch h sL sR x) =
        circleRotation (homogRotationNum sL sR) (homogLogPhase h sL sR x) := by
  have hsL0 : 0 < sL := by linarith
  have hden : 0 < Real.log sL - Real.log sR := log_diff_pos hsR0 hsR1 hsL
  have hsRh : 0 < sR * h := by positivity
  intro x hx; have hdiv_pos : 0 < x / (sR * h) := div_pos hx hsRh
  rcases lt_or_ge x h with hlt | hge
  · rw [homogTwoBranch_of_lt hlt, homogLogPhase_def, homogLogPhase_def, circleRotation_coe,
      homogRotationNum_def]
    congr 1
    rw [mul_div_assoc sL x (sR * h), Real.log_mul hsL0.ne' hdiv_pos.ne', add_div]
  · rw [homogTwoBranch_of_ge hge, homogLogPhase_def, homogLogPhase_def, circleRotation_coe,
      homogRotationNum_def]
    refine (UnitAddCircle.coe_eq_coe_iff_exists_int_sub _ _).mpr ⟨-1, ?_⟩
    rw [mul_div_assoc sR x (sR * h), Real.log_mul hsR0.ne' hdiv_pos.ne', Int.cast_neg, Int.cast_one]
    field_simp [hden.ne']; ring

/-- Iterate semiconjugacy on $(0, \infty)$ between `(homogTwoBranch h sL sR)^[n]` and
`(circleRotation (homogRotationNum sL sR))^[n]`. -/
theorem homogLogPhase_homogTwoBranch_iterate {h sL sR : ℝ} (hsR0 : 0 < sR) (hsR1 : sR < 1)
    (hsL : 1 < sL) (hh : 0 < h) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    homogLogPhase h sL sR ((homogTwoBranch h sL sR)^[n] x) =
      (circleRotation (homogRotationNum sL sR))^[n] (homogLogPhase h sL sR x) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply',
      homogLogPhase_homogTwoBranch hsR0 hsR1 hsL hh _
        (homogTwoBranch_iterate_pos hsR0 hsL hx k), ih]

/-- `homogLogPhase` is continuous on $[s_R h, s_L h]$. -/
theorem continuousOn_homogLogPhase_Icc {h sL sR : ℝ} (hsR0 : 0 < sR) (hh : 0 < h) :
    ContinuousOn (homogLogPhase h sL sR) (Icc (sR * h) (sL * h)) := by
  have hsRh : 0 < sR * h := by positivity
  refine (AddCircle.continuous_mk' 1).comp_continuousOn <| ContinuousOn.div_const ?_ _
  exact Real.continuousOn_log.comp (continuousOn_id.div_const (sR * h)) fun x hx ↦
    (div_pos (lt_of_lt_of_le hsRh hx.1) hsRh).ne'

/-- Endpoint gluing identity: `homogLogPhase` identifies $s_R h$ and $s_L h$ in `UnitAddCircle`. -/
theorem homogLogPhase_endpoints {h sL sR : ℝ} (hsR0 : 0 < sR) (hsR1 : sR < 1)
    (hsL : 1 < sL) (hh : 0 < h) :
    homogLogPhase h sL sR (sR * h) = homogLogPhase h sL sR (sL * h) := by
  have hsL0 : 0 < sL := by linarith
  have hden : 0 < Real.log sL - Real.log sR := log_diff_pos hsR0 hsR1 hsL
  have hsRh : sR * h ≠ 0 := by positivity
  rw [homogLogPhase_def, homogLogPhase_def, div_self hsRh, Real.log_one, zero_div,
    mul_div_mul_right sL sR hh.ne', Real.log_div hsL0.ne' hsR0.ne', div_self hden.ne']
  exact (UnitAddCircle.coe_eq_coe_iff_exists_int_sub 0 1).mpr ⟨-1, by norm_num⟩

private noncomputable def homogExpInv (h sL sR t : ℝ) : ℝ :=
  sR * h * Real.exp (t * (Real.log sL - Real.log sR))

private lemma homogExpInv_mem_Ico {h sL sR t : ℝ} (hsR0 : 0 < sR) (hsR1 : sR < 1)
    (hsL : 1 < sL) (hh : 0 < h) (ht : t ∈ Ico (0 : ℝ) 1) :
    homogExpInv h sL sR t ∈ Ico (sR * h) (sL * h) := by
  have hsL0 : 0 < sL := by linarith
  have hden : 0 < Real.log sL - Real.log sR := log_diff_pos hsR0 hsR1 hsL
  have hsRh : 0 < sR * h := by positivity
  dsimp [homogExpInv]; refine ⟨?_, ?_⟩
  · have h1 : 1 ≤ Real.exp (t * (Real.log sL - Real.log sR)) :=
      Real.one_le_exp (mul_nonneg ht.1 hden.le)
    nlinarith
  · have hexp : Real.exp (Real.log sL - Real.log sR) = sL / sR := by
      rw [← Real.log_div hsL0.ne' hsR0.ne', Real.exp_log (div_pos hsL0 hsR0)]
    have hlt : Real.exp (t * (Real.log sL - Real.log sR)) < sL / sR := by
      rw [← hexp]; exact Real.exp_lt_exp.mpr (by nlinarith [ht.2])
    calc sR * h * Real.exp (t * (Real.log sL - Real.log sR))
        < sR * h * (sL / sR) := mul_lt_mul_of_pos_left hlt hsRh
      _ = sL * h := by field_simp [hsR0.ne']

private lemma log_div_mem_Ico {h sL sR x : ℝ} (hsR0 : 0 < sR) (hsR1 : sR < 1)
    (hsL : 1 < sL) (hh : 0 < h) (hx : x ∈ Ico (sR * h) (sL * h)) :
    Real.log (x / (sR * h)) / (Real.log sL - Real.log sR) ∈ Ico (0 : ℝ) 1 := by
  have hsL0 : 0 < sL := by linarith
  have hden : 0 < Real.log sL - Real.log sR := log_diff_pos hsR0 hsR1 hsL
  have hsRh : 0 < sR * h := by positivity
  have hge1 : 1 ≤ x / (sR * h) := (one_le_div hsRh).mpr hx.1
  have hlt : x / (sR * h) < sL / sR :=
    (div_lt_div_of_pos_right hx.2 hsRh).trans_eq (mul_div_mul_right sL sR hh.ne')
  refine ⟨div_nonneg (Real.log_nonneg hge1) hden.le, (div_lt_one hden).mpr ?_⟩
  rw [← Real.log_div hsL0.ne' hsR0.ne']; exact Real.log_lt_log (by linarith) hlt

private lemma homogExpInv_log_div {h sL sR x : ℝ} (hsR0 : 0 < sR) (hsR1 : sR < 1)
    (hsL : 1 < sL) (hh : 0 < h) (hx : 0 < x) :
    homogExpInv h sL sR (Real.log (x / (sR * h)) / (Real.log sL - Real.log sR)) = x := by
  have hden : 0 < Real.log sL - Real.log sR := log_diff_pos hsR0 hsR1 hsL
  have hsRh : 0 < sR * h := by positivity
  dsimp [homogExpInv]
  rw [div_mul_cancel₀ _ hden.ne', Real.exp_log (div_pos hx hsRh), mul_div_cancel₀ _ hsRh.ne']

private lemma log_div_homogExpInv {h sL sR t : ℝ} (hsR0 : 0 < sR) (hsR1 : sR < 1)
    (hsL : 1 < sL) (hh : 0 < h) :
    Real.log (homogExpInv h sL sR t / (sR * h)) / (Real.log sL - Real.log sR) = t := by
  have hden : 0 < Real.log sL - Real.log sR := log_diff_pos hsR0 hsR1 hsL
  have hsRh : 0 < sR * h := by positivity
  dsimp [homogExpInv]
  rw [mul_div_cancel_left₀ _ hsRh.ne', Real.log_exp, mul_div_cancel_right₀ _ hden.ne']

/-- `homogLogPhase` maps $[s_R h, s_L h)$ bijectively onto `UnitAddCircle`. -/
theorem bijOn_homogLogPhase_Ico {h sL sR : ℝ} (hsR0 : 0 < sR) (hsR1 : sR < 1)
    (hsL : 1 < sL) (hh : 0 < h) :
    BijOn (homogLogPhase h sL sR) (Ico (sR * h) (sL * h)) univ := by
  have hsRh : 0 < sR * h := by positivity
  refine ⟨mapsTo_univ _ _, ?_, ?_⟩
  · intro x hx y hy hxy
    have htx := log_div_mem_Ico hsR0 hsR1 hsL hh hx
    have hty := log_div_mem_Ico hsR0 hsR1 hsL hh hy
    have heq_t := UnitAddCircle.injOn_coe_Ico 0 (by simpa using htx) (by simpa using hty) hxy
    calc x = homogExpInv h sL sR (Real.log (x / (sR * h)) / (Real.log sL - Real.log sR)) :=
          (homogExpInv_log_div hsR0 hsR1 hsL hh (lt_of_lt_of_le hsRh hx.1)).symm
      _ = homogExpInv h sL sR (Real.log (y / (sR * h)) / (Real.log sL - Real.log sR)) := by
          rw [heq_t]
      _ = y := homogExpInv_log_div hsR0 hsR1 hsL hh (lt_of_lt_of_le hsRh hy.1)
  · intro z _
    set t : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)
    have ht : t ∈ Ico (0 : ℝ) 1 := by simpa [t] using (AddCircle.equivIco (1 : ℝ) 0 z).2
    refine ⟨homogExpInv h sL sR t, homogExpInv_mem_Ico hsR0 hsR1 hsL hh ht, ?_⟩
    rw [homogLogPhase_def, log_div_homogExpInv hsR0 hsR1 hsL hh]; exact AddCircle.coe_equivIco

/-- Rational slope resonance $s_L^p s_R^q = 1$ ($p, q \ge 1$) holds iff `homogRotationNum sL sR`
is rational (`¬ Irrational`). -/
theorem exists_pow_mul_pow_eq_one_iff_not_irrational {sL sR : ℝ} (hsR0 : 0 < sR)
    (hsR1 : sR < 1) (hsL : 1 < sL) :
    (∃ p q : ℕ, 0 < p ∧ 0 < q ∧ sL ^ p * sR ^ q = 1) ↔
      ¬ Irrational (homogRotationNum sL sR) := by
  have hsL0 : 0 < sL := by linarith
  have hden : 0 < Real.log sL - Real.log sR := log_diff_pos hsR0 hsR1 hsL
  have hmem := homogRotationNum_mem_Ioo hsR0 hsR1 hsL
  rw [Irrational, not_not]; constructor
  · rintro ⟨p, q, hp, hq, hpow⟩
    have hlog0 : (p : ℝ) * Real.log sL + (q : ℝ) * Real.log sR = 0 := by
      have h1 := congr_arg Real.log hpow
      rwa [Real.log_mul (pow_ne_zero p hsL0.ne') (pow_ne_zero q hsR0.ne'),
        Real.log_pow, Real.log_pow, Real.log_one] at h1
    have hpq_pos : (0 : ℝ) < (p : ℝ) + (q : ℝ) := by positivity
    refine ⟨(q : ℚ) / ((p : ℚ) + (q : ℚ)), ?_⟩
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_add, Rat.cast_natCast, Rat.cast_natCast,
      homogRotationNum_def, div_eq_div_iff hpq_pos.ne' hden.ne']
    linarith
  · rintro ⟨r, hr⟩
    have hr_pos : (0 : ℚ) < r := by exact_mod_cast (by linarith [hmem.1] : (0 : ℝ) < (r : ℝ))
    have hr_lt1 : r < 1 := by exact_mod_cast (by linarith [hmem.2] : (r : ℝ) < 1)
    have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
    set q : ℕ := r.num.natAbs
    have hq_pos : 0 < q := Int.natAbs_pos.mpr hnum_pos.ne'
    have hnum_eq : (q : ℤ) = r.num := Int.natAbs_of_nonneg hnum_pos.le
    have hq_lt_den : q < r.den := by
      have hlt : (r.num : ℚ) < (r.den : ℚ) := by
        rwa [← Rat.num_div_den r, div_lt_one (Nat.cast_pos.mpr r.den_pos)] at hr_lt1
      have hlt_int : r.num < (r.den : ℤ) := by exact_mod_cast hlt
      omega
    set p : ℕ := r.den - q
    have hp_pos : 0 < p := Nat.sub_pos_of_lt hq_lt_den
    have hpq_eq : p + q = r.den := Nat.sub_add_cancel hq_lt_den.le
    have hr_eq : (r : ℝ) = (q : ℝ) / ((p : ℝ) + (q : ℝ)) := by
      rw [← Rat.cast_id r, ← Rat.num_div_den r]; push_cast; rw [← hnum_eq, ← hpq_eq]; push_cast; rfl
    have hpq_real_pos : (0 : ℝ) < (p : ℝ) + (q : ℝ) := by positivity
    have hrel : (p : ℝ) * Real.log sL + (q : ℝ) * Real.log sR = 0 := by
      rw [homogRotationNum_def, hr_eq, div_eq_div_iff hpq_real_pos.ne' hden.ne'] at hr; linarith
    refine ⟨p, q, hp_pos, hq_pos, ?_⟩
    rw [show sL ^ p * sR ^ q = Real.exp ((p : ℝ) * Real.log sL + (q : ℝ) * Real.log sR) by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hsL0, Real.exp_log hsR0],
      hrel, Real.exp_zero]

/-- Under a rational slope resonance $s_L^p s_R^q = 1$, every $x \in [s_R h, s_L h)$ satisfies
$(F_{h, s_L, s_R})^{[p + q]}(x) = x$. -/
theorem homogTwoBranch_iterate_eq_self_of_resonance {h sL sR : ℝ} (hsR0 : 0 < sR)
    (hsR1 : sR < 1) (hsL : 1 < sL) (hh : 0 < h) {p q : ℕ}
    (hpow : sL ^ p * sR ^ q = 1) :
    ∀ x ∈ Ico (sR * h) (sL * h), (homogTwoBranch h sL sR)^[p + q] x = x := by
  have hsL0 : 0 < sL := by linarith
  have hden : 0 < Real.log sL - Real.log sR := log_diff_pos hsR0 hsR1 hsL
  have hsRh : 0 < sR * h := by positivity
  have hlog0 : (p : ℝ) * Real.log sL + (q : ℝ) * Real.log sR = 0 := by
    have h1 := congr_arg Real.log hpow
    rwa [Real.log_mul (pow_ne_zero p hsL0.ne') (pow_ne_zero q hsR0.ne'),
      Real.log_pow, Real.log_pow, Real.log_one] at h1
  have hrot_eq : ((p + q : ℕ) : ℝ) * homogRotationNum sL sR = (q : ℝ) := by
    rw [homogRotationNum_def, mul_div_assoc', div_eq_iff hden.ne']; push_cast; linarith
  intro x hx
  have hy_mem : (homogTwoBranch h sL sR)^[p + q] x ∈ Ico (sR * h) (sL * h) :=
    ((mapsTo_homogTwoBranch_Ico hsR0 hsR1 hsL hh).iterate (p + q)) hx
  refine (bijOn_homogLogPhase_Ico hsR0 hsR1 hsL hh).injOn hy_mem hx ?_
  rw [homogLogPhase_homogTwoBranch_iterate hsR0 hsR1 hsL hh (lt_of_lt_of_le hsRh hx.1) (p + q),
    homogLogPhase_def, circleRotation_iterate_coe, hrot_eq]
  exact (UnitAddCircle.coe_eq_coe_iff_exists_int_sub _ _).mpr ⟨q, by push_cast; ring⟩

/-- Under a rational slope resonance $s_L^p s_R^q = 1$ with $p \ge 1$, every point of
$[s_R h, s_L h)$ belongs to `periodicPts (homogTwoBranch h sL sR)`. -/
theorem mem_periodicPts_homogTwoBranch_of_resonance {h sL sR : ℝ} (hsR0 : 0 < sR)
    (hsR1 : sR < 1) (hsL : 1 < sL) (hh : 0 < h) {p q : ℕ} (hp : 0 < p)
    (hpow : sL ^ p * sR ^ q = 1) :
    ∀ x ∈ Ico (sR * h) (sL * h), x ∈ periodicPts (homogTwoBranch h sL sR) := fun x hx ↦
  ⟨p + q, Nat.add_pos_left hp q, homogTwoBranch_iterate_eq_self_of_resonance hsR0 hsR1 hsL hh
    hpow x hx⟩

/-- When `homogRotationNum sL sR` is irrational, `homogTwoBranch` has no periodic points on
$(0, \infty)$. -/
theorem homogTwoBranch_iterate_ne_self_of_irrational {h sL sR : ℝ} (hsR0 : 0 < sR)
    (hsR1 : sR < 1) (hsL : 1 < sL) (hh : 0 < h) (hirr : Irrational (homogRotationNum sL sR)) :
    ∀ x > 0, ∀ n ≥ 1, (homogTwoBranch h sL sR)^[n] x ≠ x := by
  intro x hx n hn heq
  have hphase := homogLogPhase_homogTwoBranch_iterate hsR0 hsR1 hsL hh hx n
  rw [heq, homogLogPhase_def, circleRotation_iterate_coe] at hphase
  obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub _ _).mp hphase.symm
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact hirr ⟨(k : ℚ) / (n : ℚ), (by push_cast; rw [eq_div_iff hn0]; linarith :
    homogRotationNum sL sR = ((k : ℚ) / (n : ℚ) : ℚ)).symm⟩

private lemma exists_iterate_circleRotation_mem_ball_of_irrational {α : ℝ} (hα : Irrational α)
    (z₀ w : UnitAddCircle) {δ : ℝ} (hδ : 0 < δ) (M : ℕ) :
    ∃ n ≥ M, (circleRotation α)^[n] z₀ ∈ Metric.ball w δ := by
  have hz : DenseRange (fun k : ℤ ↦ k • (α : UnitAddCircle)) :=
    UnitAddCircle.denseRange_zsmul_coe_iff.mpr hα
  have hord : addOrderOf (α : UnitAddCircle) = 0 := AddCircle.denseRange_zsmul_iff.mp hz
  have hdense :
      Dense (range fun k : ℕ ↦ (z₀ + M • (α : UnitAddCircle)) + k • (α : UnitAddCircle)) :=
    AddCircle.denseRange_add_nsmul_iff_addOrderOf_eq_zero.mpr hord (z₀ + M • (α : UnitAddCircle))
  obtain ⟨_, ⟨hball, k, rfl⟩⟩ :=
    hdense.inter_open_nonempty (Metric.ball w δ) Metric.isOpen_ball (Metric.nonempty_ball.mpr hδ)
  refine ⟨M + k, Nat.le_add_right M k, ?_⟩
  induction z₀ using QuotientAddGroup.induction_on with | H t₀ =>
  have heq : (t₀ : UnitAddCircle) + M • (α : UnitAddCircle) + k • (α : UnitAddCircle) =
      (circleRotation α)^[M + k] (t₀ : UnitAddCircle) := by
    rw [circleRotation_iterate_coe, add_assoc, ← add_nsmul,
      ← AddCircle.coe_nsmul, ← AddCircle.coe_add, nsmul_eq_mul, add_comm]
  rwa [← heq]

private lemma abs_sub_lt_of_dist_coe_lt {t t₀ δ : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (ht₀_lo : δ ≤ t₀) (ht₀_hi : t₀ + δ ≤ 1)
    (hdist : dist (t : UnitAddCircle) (t₀ : UnitAddCircle) < δ) :
    |t - t₀| < δ := by
  have hδ0 : 0 < δ := lt_of_le_of_lt dist_nonneg hdist
  have ht₀ : t₀ ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [UnitAddCircle.dist_coe_eq_min ht ht₀] at hdist
  rcases min_cases |t - t₀| (1 - |t - t₀|) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rwa [hmin] at hdist
  · rw [hmin] at hdist
    have habs : |t - t₀| ≤ 1 - δ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    linarith

/-- When `homogRotationNum sL sR` is irrational, every $x > 0$ has $\omega$-limit set
$[s_R h, s_L h]$. -/
theorem omegaLimit_homogTwoBranch_of_irrational {h sL sR : ℝ} (hsR0 : 0 < sR) (hsR1 : sR < 1)
    (hsL : 1 < sL) (hh : 0 < h) (hirr : Irrational (homogRotationNum sL sR)) :
    ∀ x > 0,
      omegaLimit atTop (fun n y ↦ (homogTwoBranch h sL sR)^[n] y) {x} =
        Icc (sR * h) (sL * h) := by
  have hsRh : 0 < sR * h := by positivity
  intro x hx
  obtain ⟨N, hN⟩ := exists_absorbing_homogTwoBranch_Ico hsR0 hsR1 hsL hh x hx
  refine Subset.antisymm ?_ ?_
  · refine (omegaLimit_subset_closure_image2 _ _ _ (Ici_mem_atTop N)).trans ?_
    refine closure_minimal ?_ isClosed_Icc
    rintro _ ⟨n, hn, z, rfl, rfl⟩; exact Ico_subset_Icc_self (hN n hn)
  · rw [← closure_Ioo (by nlinarith : sR * h ≠ sL * h)]
    refine closure_minimal (fun y hy ↦ ?_) (isClosed_omegaLimit _ _ _)
    rw [mem_omegaLimit_singleton_iff_mapClusterPt, mapClusterPt_iff_frequently]
    intro U hU; obtain ⟨ε, hε, hball_sub⟩ := Metric.mem_nhds_iff.mp hU
    rw [Filter.frequently_atTop]; intro M
    have hy_pos : 0 < y := lt_trans hsRh hy.1
    set ty := Real.log (y / (sR * h)) / (Real.log sL - Real.log sR)
    have hty_Ioo : ty ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (Real.log_pos ((one_lt_div hsRh).mpr hy.1)) (log_diff_pos hsR0 hsR1 hsL),
        (log_div_mem_Ico hsR0 hsR1 hsL hh ⟨hy.1.le, hy.2⟩).2⟩
    have hcont_exp : ContinuousAt (homogExpInv h sL sR) ty := by unfold homogExpInv; fun_prop
    obtain ⟨δ₁, hδ₁, hexp_close⟩ := Metric.continuousAt_iff.mp hcont_exp ε hε
    set δ := min δ₁ (min (ty / 2) ((1 - ty) / 2))
    have hδ_pos : 0 < δ := lt_min hδ₁ (lt_min (by linarith [hty_Ioo.1]) (by linarith [hty_Ioo.2]))
    obtain ⟨n, hn, hn_ball⟩ := exists_iterate_circleRotation_mem_ball_of_irrational hirr
      (homogLogPhase h sL sR x) (ty : UnitAddCircle) hδ_pos (max M N)
    have hFn_mem : (homogTwoBranch h sL sR)^[n] x ∈ Ico (sR * h) (sL * h) :=
      hN n (le_trans (le_max_right M N) hn)
    set tn := Real.log ((homogTwoBranch h sL sR)^[n] x / (sR * h)) / (Real.log sL - Real.log sR)
    have htn_Ico : tn ∈ Ico (0 : ℝ) 1 := log_div_mem_Ico hsR0 hsR1 hsL hh hFn_mem
    have hcoe_tn : (tn : UnitAddCircle) =
        (circleRotation (homogRotationNum sL sR))^[n] (homogLogPhase h sL sR x) := by
      simpa [tn, homogLogPhase_def] using
        homogLogPhase_homogTwoBranch_iterate hsR0 hsR1 hsL hh hx n
    rw [← hcoe_tn, Metric.mem_ball] at hn_ball
    have habs_t : |tn - ty| < δ := abs_sub_lt_of_dist_coe_lt htn_Ico
      (le_trans (min_le_right _ _) ((min_le_left _ _).trans (by linarith [hty_Ioo.1])))
      (by have : δ ≤ (1 - ty) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
          linarith [hty_Ioo.2]) hn_ball
    have hdist_y : dist ((homogTwoBranch h sL sR)^[n] x) y < ε := by
      rw [← homogExpInv_log_div hsR0 hsR1 hsL hh (lt_of_lt_of_le hsRh hFn_mem.1),
        ← homogExpInv_log_div hsR0 hsR1 hsL hh hy_pos]
      exact hexp_close (by rw [Real.dist_eq]; exact lt_of_lt_of_le habs_t (min_le_left _ _))
    exact ⟨n, le_trans (le_max_left M N) hn, hball_sub hdist_y⟩

/-- When `homogRotationNum sL sR` is irrational, every forward orbit starting in $[s_R h, s_L h]$
is dense in $[s_R h, s_L h]$. -/
theorem closure_range_homogTwoBranch_iterate_of_irrational {h sL sR : ℝ} (hsR0 : 0 < sR)
    (hsR1 : sR < 1) (hsL : 1 < sL) (hh : 0 < h) (hirr : Irrational (homogRotationNum sL sR)) :
    ∀ x ∈ Icc (sR * h) (sL * h),
      closure (range fun n : ℕ ↦ (homogTwoBranch h sL sR)^[n] x) = Icc (sR * h) (sL * h) := by
  have hsRh : 0 < sR * h := by positivity
  have hmaps := mapsTo_homogTwoBranch_Icc hsR0 hsR1 hsL hh
  intro x hx; refine Subset.antisymm ?_ ?_
  · refine closure_minimal ?_ isClosed_Icc; rintro _ ⟨n, rfl⟩; exact (hmaps.iterate n) hx
  · rw [← omegaLimit_homogTwoBranch_of_irrational hsR0 hsR1 hsL hh hirr x
      (lt_of_lt_of_le hsRh hx.1)]
    refine (omegaLimit_subset_closure_image2 _ _ _ univ_mem).trans (closure_mono ?_)
    rintro _ ⟨n, -, z, rfl, rfl⟩; exact ⟨n, rfl⟩

private lemma split_pair_near_discontinuity {h sL sR : ℝ} (hsR0 : 0 < sR) (hsR1 : sR < 1)
    (hsL : 1 < sL) (hh : 0 < h) {η : ℝ} (hη : 0 < η) :
    ∃ τ > 0, ∀ u v : ℝ,
      ((u ∈ Ioo (h - τ) h ∧ v ∈ Ioo h (h + τ)) ∨ (v ∈ Ioo (h - τ) h ∧ u ∈ Ioo h (h + τ))) →
        |homogTwoBranch h sL sR u - homogTwoBranch h sL sR v| > (sL - sR) * h / 2 ∧
          |homogTwoBranch h sL sR (homogTwoBranch h sL sR u) -
            homogTwoBranch h sL sR (homogTwoBranch h sL sR v)| < η := by
  have hsL0 : 0 < sL := by linarith
  let τ₁ := (sL - sR) * h / (4 * (sL + sR))
  let τ₂ := (h - h / sL) / 2
  let τ₃ := (h / sR - h) / 2
  let τ₄ := η / (4 * (sL * sR))
  have hltL : h / sL < h := (div_lt_iff₀ hsL0).mpr (by nlinarith)
  have hltR : h < h / sR := (lt_div_iff₀ hsR0).mpr (by nlinarith)
  have hτ₁ : 0 < τ₁ := div_pos (by nlinarith) (by positivity)
  have hτ₂ : 0 < τ₂ := by dsimp [τ₂]; linarith
  have hτ₃ : 0 < τ₃ := by dsimp [τ₃]; linarith
  have hτ₄ : 0 < τ₄ := div_pos hη (by positivity)
  set τ := min (min τ₁ τ₂) (min τ₃ τ₄)
  have hτ : 0 < τ := lt_min (lt_min hτ₁ hτ₂) (lt_min hτ₃ hτ₄)
  have hcore : ∀ u v : ℝ, u ∈ Ioo (h - τ) h → v ∈ Ioo h (h + τ) →
      |homogTwoBranch h sL sR u - homogTwoBranch h sL sR v| > (sL - sR) * h / 2 ∧
        |homogTwoBranch h sL sR (homogTwoBranch h sL sR u) -
          homogTwoBranch h sL sR (homogTwoBranch h sL sR v)| < η := by
    intro u v hu hv
    have hle1 : τ ≤ τ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
    have hle2 : τ ≤ τ₂ := le_trans (min_le_left _ _) (min_le_right _ _)
    have hle3 : τ ≤ τ₃ := le_trans (min_le_right _ _) (min_le_left _ _)
    have hle4 : τ ≤ τ₄ := le_trans (min_le_right _ _) (min_le_right _ _)
    have hFu : homogTwoBranch h sL sR u = sL * u := homogTwoBranch_of_lt hu.2
    have hFv : homogTwoBranch h sL sR v = sR * v := homogTwoBranch_of_ge hv.1.le
    have hsum_τ : (sL + sR) * τ ≤ (sL - sR) * h / 4 := by
      calc (sL + sR) * τ ≤ (sL + sR) * τ₁ := mul_le_mul_of_nonneg_left hle1 (by positivity)
        _ = (sL - sR) * h / 4 := by dsimp [τ₁]; field_simp [(by positivity : sL + sR ≠ 0)]
    have hdiff_gt : homogTwoBranch h sL sR u - homogTwoBranch h sL sR v > (sL - sR) * h / 2 := by
      rw [hFu, hFv]; nlinarith [hu.1, hv.2, hsum_τ]
    have hFu_gt_h : h < sL * u := by
      have hu_gt : h / sL < u := by dsimp [τ₂] at hle2; linarith [hu.1]
      have hmul := (div_lt_iff₀ hsL0).mp hu_gt; linarith
    have hFv_lt_h : sR * v < h := by
      have hv_lt : v < h / sR := by dsimp [τ₃] at hle3; linarith [hv.2]
      have hmul := (lt_div_iff₀ hsR0).mp hv_lt; linarith
    refine ⟨gt_iff_lt.mpr (lt_of_lt_of_le hdiff_gt (le_abs_self _)), ?_⟩
    rw [hFu, hFv, homogTwoBranch_of_ge hFu_gt_h.le, homogTwoBranch_of_lt hFv_lt_h]
    have hprod_eq : |sR * (sL * u) - sL * (sR * v)| = sL * sR * |u - v| := by
      rw [show sR * (sL * u) - sL * (sR * v) = sL * sR * (u - v) by ring,
        abs_mul, abs_of_pos (by positivity)]
    have huv_lt : |u - v| < 2 * τ := abs_lt.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
    have hbound4 : sL * sR * (2 * τ) ≤ η / 2 := by
      calc sL * sR * (2 * τ) ≤ sL * sR * (2 * τ₄) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = η / 2 := by dsimp [τ₄]; field_simp [(by positivity : sL * sR ≠ 0)]; ring
    rw [hprod_eq]
    linarith [mul_lt_mul_of_pos_left huv_lt (by positivity : 0 < sL * sR)]
  refine ⟨τ, hτ, fun u v hor ↦ ?_⟩
  rcases hor with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · exact hcore u v hu hv
  · obtain ⟨h1, h2⟩ := hcore v u hv hu
    refine ⟨?_, ?_⟩
    · rw [abs_sub_comm]; exact h1
    · rw [abs_sub_comm]; exact h2

private lemma exists_straddle_iterate_of_phase_offset {h sL sR : ℝ} (hsR0 : 0 < sR)
    (hsR1 : sR < 1) (hsL : 1 < sL) (hh : 0 < h) (hirr : Irrational (homogRotationNum sL sR))
    {z₁ z₂ t₁ σ τ : ℝ} (hz₁ : z₁ ∈ Icc (sR * h) (sL * h)) (hz₂ : z₂ ∈ Icc (sR * h) (sL * h))
    (hp₁ : homogLogPhase h sL sR z₁ = (t₁ : UnitAddCircle))
    (hp₂ : homogLogPhase h sL sR z₂ = ((t₁ + σ : ℝ) : UnitAddCircle))
    (hσ : 0 < σ)
    {δt : ℝ} (hσ_δt : σ < δt)
    (hσ_th1 : σ ≤ (Real.log (h / (sR * h)) / (Real.log sL - Real.log sR)) / 2)
    (hσ_th2 : σ ≤ (1 - Real.log (h / (sR * h)) / (Real.log sL - Real.log sR)) / 2)
    (hth_close : ∀ ⦃t : ℝ⦄,
      dist t (Real.log (h / (sR * h)) / (Real.log sL - Real.log sR)) < δt →
        dist (homogExpInv h sL sR t)
          (homogExpInv h sL sR (Real.log (h / (sR * h)) / (Real.log sL - Real.log sR))) < τ) :
    ∃ m ≥ 1, (homogTwoBranch h sL sR)^[m] z₁ ∈ Ioo (h - τ) h ∧
      (homogTwoBranch h sL sR)^[m] z₂ ∈ Ioo h (h + τ) := by
  have hden : 0 < Real.log sL - Real.log sR := log_diff_pos hsR0 hsR1 hsL
  have hsRh : 0 < sR * h := by positivity
  set th := Real.log (h / (sR * h)) / (Real.log sL - Real.log sR)
  have hth_Ioo : th ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (Real.log_pos ((one_lt_div hsRh).mpr (by nlinarith))) hden,
      (log_div_mem_Ico hsR0 hsR1 hsL hh ⟨by nlinarith, by nlinarith⟩).2⟩
  have hth_val : homogExpInv h sL sR th = h := homogExpInv_log_div hsR0 hsR1 hsL hh hh
  have hmono_exp : StrictMono (homogExpInv h sL sR) := fun a b hab ↦
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hab hden)) hsRh
  have hmaps_Icc_Ico : ∀ z ∈ Icc (sR * h) (sL * h), ∀ m ≥ 1,
      (homogTwoBranch h sL sR)^[m] z ∈ Ico (sR * h) (sL * h) := fun z hz m hm ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [iterate_add_apply, iterate_one]
    have hz1 : homogTwoBranch h sL sR z ∈ Ico (sR * h) (sL * h) := by
      rw [← image_homogTwoBranch_Icc hsR0 hsR1 hsL hh]; exact ⟨z, hz, rfl⟩
    exact ((mapsTo_homogTwoBranch_Ico hsR0 hsR1 hsL hh).iterate k) hz1
  obtain ⟨m, hm, hm_ball⟩ := exists_iterate_circleRotation_mem_ball_of_irrational hirr
    (homogLogPhase h sL sR z₁) ((th - σ / 2 : ℝ) : UnitAddCircle) (half_pos hσ) 1
  have hFz₁_m := hmaps_Icc_Ico z₁ hz₁ m hm
  have hFz₂_m := hmaps_Icc_Ico z₂ hz₂ m hm
  set um := Real.log ((homogTwoBranch h sL sR)^[m] z₁ / (sR * h)) / (Real.log sL - Real.log sR)
  have hum_Ico : um ∈ Ico (0 : ℝ) 1 := log_div_mem_Ico hsR0 hsR1 hsL hh hFz₁_m
  have hcoe_um : (um : UnitAddCircle) =
      (circleRotation (homogRotationNum sL sR))^[m] (homogLogPhase h sL sR z₁) := by
    simpa [um, homogLogPhase_def] using
      homogLogPhase_homogTwoBranch_iterate hsR0 hsR1 hsL hh (lt_of_lt_of_le hsRh hz₁.1) m
  rw [← hcoe_um, Metric.mem_ball] at hm_ball
  have hum_abs : |um - (th - σ / 2)| < σ / 2 := abs_sub_lt_of_dist_coe_lt hum_Ico
    (by linarith) (by linarith) hm_ball
  have hum_Ioo : um ∈ Ioo (th - σ) th :=
    ⟨by linarith [(abs_lt.mp hum_abs).1], by linarith [(abs_lt.mp hum_abs).2]⟩
  set vm := um + σ
  have hvm_Ioo : vm ∈ Ioo th (th + σ) := ⟨by linarith [hum_Ioo.1], by linarith [hum_Ioo.2]⟩
  have hvm_Ico : vm ∈ Ico (0 : ℝ) 1 :=
    ⟨by linarith [hth_Ioo.1, hvm_Ioo.1], by linarith [hvm_Ioo.2]⟩
  have hFz₁_eq : (homogTwoBranch h sL sR)^[m] z₁ = homogExpInv h sL sR um :=
    (homogExpInv_log_div hsR0 hsR1 hsL hh (lt_of_lt_of_le hsRh hFz₁_m.1)).symm
  have hFz₂_eq : (homogTwoBranch h sL sR)^[m] z₂ = homogExpInv h sL sR vm := by
    refine (bijOn_homogLogPhase_Ico hsR0 hsR1 hsL hh).injOn hFz₂_m
      (homogExpInv_mem_Ico hsR0 hsR1 hsL hh hvm_Ico) ?_
    have lhs_eq := homogLogPhase_homogTwoBranch_iterate hsR0 hsR1 hsL hh
      (lt_of_lt_of_le hsRh hz₂.1) m
    have rhs_eq : homogLogPhase h sL sR (homogExpInv h sL sR vm) = (vm : UnitAddCircle) := by
      rw [homogLogPhase_def, log_div_homogExpInv hsR0 hsR1 hsL hh]
    rw [lhs_eq, hp₂, rhs_eq, circleRotation_iterate_coe]
    rw [hp₁, circleRotation_iterate_coe] at hcoe_um
    obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub _ _).mp hcoe_um
    exact (UnitAddCircle.coe_eq_coe_iff_exists_int_sub _ _).mpr ⟨-k, by
      push_cast; rw [homogRotationNum_def] at hk ⊢; dsimp [vm]; linarith⟩
  have hum_close : |(homogTwoBranch h sL sR)^[m] z₁ - h| < τ := by
    have hd := hth_close (t := um)
      (by rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [hum_Ioo.1], by linarith [hum_Ioo.2]⟩)
    rwa [Real.dist_eq, hth_val, ← hFz₁_eq] at hd
  have hvm_close : |(homogTwoBranch h sL sR)^[m] z₂ - h| < τ := by
    have hd := hth_close (t := vm)
      (by rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [hvm_Ioo.1], by linarith [hvm_Ioo.2]⟩)
    rwa [Real.dist_eq, hth_val, ← hFz₂_eq] at hd
  have hu_lt_h : (homogTwoBranch h sL sR)^[m] z₁ < h := by
    have := hmono_exp hum_Ioo.2; rwa [hth_val, ← hFz₁_eq] at this
  have hv_gt_h : h < (homogTwoBranch h sL sR)^[m] z₂ := by
    have := hmono_exp hvm_Ioo.1; rwa [hth_val, ← hFz₂_eq] at this
  exact ⟨m, hm, ⟨by linarith [(abs_lt.mp hum_close).1], hu_lt_h⟩,
    ⟨hv_gt_h, by linarith [(abs_lt.mp hvm_close).2]⟩⟩

/-- Weak sensitivity to initial conditions on $[s_R h, s_L h]$: when `homogRotationNum sL sR` is
irrational, with threshold $\delta = (s_L - s_R) h / 2 > 0$, every $x \in [s_R h, s_L h]$ and
every $\varepsilon, \eta > 0$ admit $y \in [s_R h, s_L h]$ with $|y - x| < \varepsilon$ and an
iterate $n \ge 1$ such that $|F^{[n]}(x) - F^{[n]}(y)| > \delta$ while
$|F^{[n+1]}(x) - F^{[n+1]}(y)| < \eta$. -/
theorem weak_sensitivity_homogTwoBranch_of_irrational {h sL sR : ℝ} (hsR0 : 0 < sR)
    (hsR1 : sR < 1) (hsL : 1 < sL) (hh : 0 < h) (hirr : Irrational (homogRotationNum sL sR)) :
    ∀ x ∈ Icc (sR * h) (sL * h), ∀ ε > 0, ∀ η > 0,
      ∃ y ∈ Icc (sR * h) (sL * h), |y - x| < ε ∧
        ∃ n ≥ 1,
          |(homogTwoBranch h sL sR)^[n] x - (homogTwoBranch h sL sR)^[n] y| >
            (sL - sR) * h / 2 ∧
          |(homogTwoBranch h sL sR)^[n + 1] x - (homogTwoBranch h sL sR)^[n + 1] y| < η := by
  have hsL0 : 0 < sL := by linarith
  have hden : 0 < Real.log sL - Real.log sR := log_diff_pos hsR0 hsR1 hsL
  have hsRh : 0 < sR * h := by positivity
  intro x hx ε hε η hη
  obtain ⟨τ, hτ, hsplit⟩ := split_pair_near_discontinuity hsR0 hsR1 hsL hh hη
  set th := Real.log (h / (sR * h)) / (Real.log sL - Real.log sR)
  have hth_Ioo : th ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (Real.log_pos ((one_lt_div hsRh).mpr (by nlinarith))) hden,
      (log_div_mem_Ico hsR0 hsR1 hsL hh ⟨by nlinarith, by nlinarith⟩).2⟩
  have hcont_th : ContinuousAt (homogExpInv h sL sR) th := by unfold homogExpInv; fun_prop
  obtain ⟨δt, hδt, hth_close⟩ := Metric.continuousAt_iff.mp hcont_th τ hτ
  set δ₀ := min δt (min (th / 2) ((1 - th) / 2))
  have hδ₀ : 0 < δ₀ := lt_min hδt (lt_min (by linarith [hth_Ioo.1]) (by linarith [hth_Ioo.2]))
  set tx := Real.log (x / (sR * h)) / (Real.log sL - Real.log sR)
  have htx_val : homogExpInv h sL sR tx = x :=
    homogExpInv_log_div hsR0 hsR1 hsL hh (lt_of_lt_of_le hsRh hx.1)
  have hcont_tx : ContinuousAt (homogExpInv h sL sR) tx := by unfold homogExpInv; fun_prop
  obtain ⟨δx, hδx, htx_close⟩ := Metric.continuousAt_iff.mp hcont_tx ε hε
  rcases lt_or_eq_of_le hx.2 with hx_lt | rfl
  · have htx_Ico : tx ∈ Ico (0 : ℝ) 1 := log_div_mem_Ico hsR0 hsR1 hsL hh ⟨hx.1, hx_lt⟩
    set σ := min (min (δ₀ / 2) (δx / 2)) ((1 - tx) / 2)
    have hσ : 0 < σ := lt_min (lt_min (half_pos hδ₀) (half_pos hδx)) (by linarith [htx_Ico.2])
    set y := homogExpInv h sL sR (tx + σ)
    have hy_Ico : y ∈ Ico (sR * h) (sL * h) := homogExpInv_mem_Ico hsR0 hsR1 hsL hh
      ⟨by linarith [htx_Ico.1],
        by have : σ ≤ (1 - tx) / 2 := min_le_right _ _; linarith [htx_Ico.2]⟩
    have hy_close : |y - x| < ε := by
      have hd := htx_close (x := tx + σ) (by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hσ]
        have : σ ≤ δx / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
        linarith)
      rwa [Real.dist_eq, htx_val] at hd
    have hσ_δ₀ : σ ≤ δ₀ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    obtain ⟨m, hm, hu_in, hv_in⟩ := exists_straddle_iterate_of_phase_offset hsR0 hsR1 hsL hh hirr
      hx (Ico_subset_Icc_self hy_Ico) (t₁ := tx) rfl
      (by rw [homogLogPhase_def, log_div_homogExpInv hsR0 hsR1 hsL hh])
      hσ (lt_of_le_of_lt hσ_δ₀ (lt_of_lt_of_le (half_lt_self hδ₀) (min_le_left _ _)))
      (le_trans hσ_δ₀ ((half_le_self hδ₀.le).trans
        (le_trans (min_le_right _ _) (min_le_left _ _))))
      (le_trans hσ_δ₀ ((half_le_self hδ₀.le).trans
        (le_trans (min_le_right _ _) (min_le_right _ _)))) hth_close
    obtain ⟨hgt, hlt⟩ := hsplit _ _ (Or.inl ⟨hu_in, hv_in⟩)
    refine ⟨y, Ico_subset_Icc_self hy_Ico, hy_close, m + 1, by omega, ?_, ?_⟩
    · simpa [iterate_succ_apply'] using hgt
    · simpa [iterate_succ_apply'] using hlt
  · have htx_eq_one : tx = 1 := by
      dsimp [tx]
      rw [mul_div_mul_right sL sR hh.ne', Real.log_div hsL0.ne' hsR0.ne', div_self hden.ne']
    set σ := min (min (δ₀ / 2) (δx / 2)) (1 / 2)
    have hσ : 0 < σ := lt_min (lt_min (half_pos hδ₀) (half_pos hδx)) (by norm_num)
    set y := homogExpInv h sL sR (1 - σ)
    have hy_Ico : y ∈ Ico (sR * h) (sL * h) := homogExpInv_mem_Ico hsR0 hsR1 hsL hh
      ⟨by have : σ ≤ 1 / 2 := min_le_right _ _; linarith, by linarith⟩
    have hy_close : |y - sL * h| < ε := by
      have hd := htx_close (x := 1 - σ) (by
        rw [Real.dist_eq, htx_eq_one, show 1 - σ - 1 = -σ by ring, abs_neg, abs_of_pos hσ]
        have : σ ≤ δx / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
        linarith)
      rwa [Real.dist_eq, htx_val] at hd
    have hσ_δ₀ : σ ≤ δ₀ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    obtain ⟨m, hm, hv_in, hu_in⟩ := exists_straddle_iterate_of_phase_offset hsR0 hsR1 hsL hh hirr
      (Ico_subset_Icc_self hy_Ico) hx (t₁ := 1 - σ)
      (by rw [homogLogPhase_def, log_div_homogExpInv hsR0 hsR1 hsL hh])
      (by rw [sub_add_cancel]; exact congr_arg ((↑) : ℝ → UnitAddCircle) htx_eq_one)
      hσ (lt_of_le_of_lt hσ_δ₀ (lt_of_lt_of_le (half_lt_self hδ₀) (min_le_left _ _)))
      (le_trans hσ_δ₀ ((half_le_self hδ₀.le).trans
        (le_trans (min_le_right _ _) (min_le_left _ _))))
      (le_trans hσ_δ₀ ((half_le_self hδ₀.le).trans
        (le_trans (min_le_right _ _) (min_le_right _ _)))) hth_close
    obtain ⟨hgt, hlt⟩ := hsplit _ _ (Or.inr ⟨hv_in, hu_in⟩)
    refine ⟨y, Ico_subset_Icc_self hy_Ico, hy_close, m + 1, by omega, ?_, ?_⟩
    · simpa [iterate_succ_apply'] using hgt
    · simpa [iterate_succ_apply'] using hlt

private lemma volume_measurable_graph_eq_zero {g : ℝ → ℝ} (hg : Measurable g) :
    volume {p : ℝ × ℝ | p.2 = g p.1} = 0 := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.2 = g p.1} :=
    measurableSet_eq_fun measurable_snd (hg.comp measurable_fst)
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = g p.1}) = 0 := fun x ↦ by
    have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = g p.1} = {g x} := by ext y; simp
    rw [hpre, measure_singleton]
  simp_rw [hslice]
  simp

/-- Zero planar Lebesgue measure of the rational resonance locus in the $(s_R, s_L)$ parameter
plane $(0, 1) \times (1, \infty)$. -/
theorem volume_homogResonanceSet_eq_zero :
    volume {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1 ∧ 1 < p.2 ∧
      ∃ m k : ℕ, 0 < m ∧ 0 < k ∧ p.2 ^ m * p.1 ^ k = 1} = 0 := by
  let curve : ℕ × ℕ → Set (ℝ × ℝ) := fun q ↦
    {p : ℝ × ℝ | p.2 = Real.exp (-((q.2 : ℝ) / (q.1 : ℝ)) * Real.log p.1)}
  have hsub : {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1 ∧ 1 < p.2 ∧
      ∃ m k : ℕ, 0 < m ∧ 0 < k ∧ p.2 ^ m * p.1 ^ k = 1} ⊆ ⋃ q : ℕ × ℕ, curve q := by
    rintro ⟨sR, sL⟩ ⟨hsR0, _, hsL1, m, k, hm, _, hpow⟩
    refine mem_iUnion.mpr ⟨(m, k), ?_⟩
    dsimp [curve]
    have hsL_pos : 0 < sL := by linarith
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hlog0 : (m : ℝ) * Real.log sL + (k : ℝ) * Real.log sR = 0 := by
      have h1 := congr_arg Real.log hpow
      rwa [Real.log_mul (pow_ne_zero m hsL_pos.ne') (pow_ne_zero k hsR0.ne'),
        Real.log_pow, Real.log_pow, Real.log_one] at h1
    have hlog_eq : Real.log sL = -((k : ℝ) / (m : ℝ)) * Real.log sR := by
      field_simp [hm_ne]; linarith
    rw [← hlog_eq, Real.exp_log hsL_pos]
  refine measure_mono_null hsub (measure_iUnion_null fun q ↦ ?_)
  exact volume_measurable_graph_eq_zero
    (g := fun x : ℝ ↦ Real.exp (-((q.2 : ℝ) / (q.1 : ℝ)) * Real.log x))
    (Real.continuous_exp.measurable.comp (measurable_const.mul Real.measurable_log))

/-! ### 3. Concrete irrational and rational benchmark witnesses -/

/-- No integer $p \in \mathbb{N}$ and positive integer $q \ge 1$ satisfy $2^p (1/3)^q = 1$. -/
theorem two_pow_mul_one_third_pow_ne_one {p q : ℕ} (hq : 0 < q) :
    (2 : ℝ) ^ p * (1 / 3 : ℝ) ^ q ≠ 1 := by
  intro heq
  have hmul : (1 / 3 : ℝ) ^ q * (3 : ℝ) ^ q = 1 := by rw [← mul_pow]; norm_num
  have hreal : (2 : ℝ) ^ p = (3 : ℝ) ^ q := by
    calc (2 : ℝ) ^ p = (2 : ℝ) ^ p * ((1 / 3 : ℝ) ^ q * (3 : ℝ) ^ q) := by rw [hmul, mul_one]
      _ = ((2 : ℝ) ^ p * (1 / 3 : ℝ) ^ q) * (3 : ℝ) ^ q := by ring
      _ = (3 : ℝ) ^ q := by rw [heq, one_mul]
  have hnat : (2 : ℕ) ^ p = 3 ^ q := by exact_mod_cast hreal
  have hdvd : 3 ∣ (2 : ℕ) ^ p := hnat ▸ dvd_pow_self 3 hq.ne'
  have hdvd2 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow hdvd
  omega

/-- Concrete irrational witness: `homogRotationNum 2 (1 / 3)` is irrational. -/
theorem irrational_homogRotationNum_two_one_third :
    Irrational (homogRotationNum 2 (1 / 3)) := by
  by_contra hnot
  obtain ⟨_, q, _, hq, hpow⟩ :=
    (exists_pow_mul_pow_eq_one_iff_not_irrational (by norm_num) (by norm_num)
      (by norm_num)).mpr hnot
  exact two_pow_mul_one_third_pow_ne_one hq hpow

/-- For $(h, s_L, s_R) = (1, 2, 1/3)$, every $x > 0$ has $\omega$-limit set $[1/3, 2]$. -/
theorem omegaLimit_homogTwoBranch_two_one_third {x : ℝ} (hx : 0 < x) :
    omegaLimit atTop (fun n y ↦ (homogTwoBranch 1 2 (1 / 3))^[n] y) {x} = Icc (1 / 3) 2 := by
  simpa using omegaLimit_homogTwoBranch_of_irrational (h := 1) (sL := 2) (sR := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    irrational_homogRotationNum_two_one_third x hx

/-- For $(h, s_L, s_R) = (1, 2, 1/3)$, `homogTwoBranch 1 2 (1 / 3)` is weakly sensitive on
$[1/3, 2]$ with separation constant $5/6$. -/
theorem weak_sensitivity_homogTwoBranch_two_one_third :
    ∀ x ∈ Icc (1 / 3 : ℝ) 2, ∀ ε > 0, ∀ η > 0,
      ∃ y ∈ Icc (1 / 3 : ℝ) 2, |y - x| < ε ∧
        ∃ n ≥ 1,
          |(homogTwoBranch 1 2 (1 / 3))^[n] x - (homogTwoBranch 1 2 (1 / 3))^[n] y| > 5 / 6 ∧
          |(homogTwoBranch 1 2 (1 / 3))^[n + 1] x -
            (homogTwoBranch 1 2 (1 / 3))^[n + 1] y| < η := by
  intro x hx ε hε η hη
  obtain ⟨y, hy, hyx, n, hn, h1, h2⟩ :=
    weak_sensitivity_homogTwoBranch_of_irrational (h := 1) (sL := 2) (sR := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      irrational_homogRotationNum_two_one_third x (by simpa using hx) ε hε η hη
  exact ⟨y, by simpa using hy, hyx, n, hn, by linarith, h2⟩

/-- Concrete rational resonance witness: $4^1 (1/2)^2 = 1$. -/
theorem four_pow_one_mul_half_pow_two : (4 : ℝ) ^ 1 * (1 / 2 : ℝ) ^ 2 = 1 := by norm_num

/-- For $(s_L, s_R) = (4, 1/2)$, the logarithmic rotation number equals $2/3$. -/
theorem homogRotationNum_four_half : homogRotationNum 4 (1 / 2) = 2 / 3 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [homogRotationNum_def, hlog4, one_div, Real.log_inv]
  field_simp [hlog2]; ring

/-- For $(h, s_L, s_R) = (1, 4, 1/2)$, every point in $[1/2, 4)$ is periodic of period $3$. -/
theorem homogTwoBranch_four_half_iterate_three {x : ℝ} (hx : x ∈ Ico (1 / 2 : ℝ) 4) :
    (homogTwoBranch 1 4 (1 / 2))^[3] x = x := by
  have h := homogTwoBranch_iterate_eq_self_of_resonance (h := 1) (sL := 4) (sR := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (p := 1) (q := 2) four_pow_one_mul_half_pow_two x (by simpa using hx)
  simpa using h

/-- At $(h, s_L, s_R) = (1, 4, 1/2)$, the point $x = 1 \in [1/2, 4)$ has minimal period $3$. -/
theorem minimalPeriod_homogTwoBranch_four_half_one :
    minimalPeriod (homogTwoBranch 1 4 (1 / 2)) 1 = 3 := by
  set f := homogTwoBranch 1 4 (1 / 2)
  have h1 : f 1 = 1 / 2 := by dsimp [f]; rw [homogTwoBranch_of_ge le_rfl]; norm_num
  have h3 : IsPeriodicPt f 3 1 := homogTwoBranch_four_half_iterate_three ⟨by norm_num, by norm_num⟩
  rcases Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three (minimalPeriod f 1) h3.minimalPeriod_dvd
      with hmp1 | hmp3
  · exfalso
    have hfix : f 1 = 1 := by
      have hp := isPeriodicPt_minimalPeriod f 1
      rwa [hmp1, IsPeriodicPt, IsFixedPt, iterate_one] at hp
    linarith
  · exact hmp3

end HomogTwoBranch

end PaperLib.Dynamics
