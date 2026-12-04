module

public import PaperLib.Topology.SurfaceMappingClass.CrossCoords

/-!
# Planar Three-Holed Sphere Ribbon Map for a Single Transverse Crossing

Provides the rectangular planar model `rectModelOne`, its inner sub-ribbon and outer collar,
arclength boundary parametrization `loopJout`, equivariant unit-path lift extension, and the
open-embedding ribbon map `OneCrossRibbon.psi` modeling `(U_A(ε) ∪ U_B(δ)) \ A` around two simple
closed geodesics meeting at a single transverse intersection.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup
  TauCeti TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups Pointwise Real unitInterval

namespace TopologicalSpace

/-! ### Section 1: Planar Three-Holed Rectangular Model `rectModelOne` -/

section PlanarModelOne

/-- Open planar three-holed sphere `(-5, 5) × (-2, 2) \ ([-4, -2] × [-1, 1] ∪ [2, 4] × [-1, 1])`
modeling `(U_A(ε) ∪ U_B(δ)) \ A` around a single transverse intersection. -/
def rectModelOne : Set ℂ :=
  rectOpen 0 5 2 \ (rectClosed (-3) 1 1 ∪ rectClosed 3 1 1)

/-- Inner sub-ribbon inside `rectModelOne`, bounded externally by `rectBoundary 0 (9/2) (3/2)`. -/
def rectModelOneInner : Set ℂ :=
  rectOpen 0 (9 / 2) (3 / 2) \ (rectClosed (-3) 1 1 ∪ rectClosed 3 1 1)

/-- Outer open rectangular annulus `rectOpen 0 5 2 \ rectClosed 0 (9/2) (3/2)`. -/
def rectModelOneOuter : Set ℂ :=
  rectOpen 0 5 2 \ rectClosed 0 (9 / 2) (3 / 2)

/-- Annular scale `max |3 - |z.re|| |z.im|` measuring `L∞`-distance from the nearest hole center
`±3` on the left and right annuli of `rectModelOne`. -/
def annScale (z : ℂ) : ℝ :=
  max (abs (3 - |z.re|)) |z.im|

/-- Unit-interval arclength parameter along the three non-seam edges (top, left, bottom) of the
unit square `rectBoundary 0 1 1`, running from `0` at `(1, 1)` to `1` at `(1, -1)`. -/
def squareParam (u v : ℝ) : ℝ :=
  (if 0 ≤ v then 2 - u - v else 4 + u - v) / 6

/-- Value of `annScale` at `0`. -/
@[simp] theorem annScale_zero : annScale 0 = 3 := by
  simp [annScale]

/-- Symmetry of `annScale` under negation. -/
@[simp] theorem annScale_neg (z : ℂ) : annScale (-z) = annScale z := by
  simp [annScale]

/-- Definitional equation for `rectModelOne`. -/
theorem rectModelOne_def :
    rectModelOne = rectOpen 0 5 2 \ (rectClosed (-3) 1 1 ∪ rectClosed 3 1 1) := rfl

/-- Definitional equation for `rectModelOneInner`. -/
theorem rectModelOneInner_def :
    rectModelOneInner = rectOpen 0 (9 / 2) (3 / 2) \ (rectClosed (-3) 1 1 ∪ rectClosed 3 1 1) := rfl

/-- Definitional equation for `rectModelOneOuter`. -/
theorem rectModelOneOuter_def :
    rectModelOneOuter = rectOpen 0 5 2 \ rectClosed 0 (9 / 2) (3 / 2) := rfl

/-- Definitional equation for `annScale`. -/
theorem annScale_def (z : ℂ) : annScale z = max (abs (3 - |z.re|)) |z.im| := rfl

/-- Definitional equation for `squareParam`. -/
theorem squareParam_def (u v : ℝ) :
    squareParam u v = (if 0 ≤ v then 2 - u - v else 4 + u - v) / 6 := rfl

/-- Continuity of `annScale`. -/
theorem continuous_annScale : Continuous annScale :=
  (continuous_abs.comp (continuous_const.sub (continuous_abs.comp Complex.continuous_re))).max
    (continuous_abs.comp Complex.continuous_im)

/-- Membership criterion for `rectOpen`. -/
theorem mem_rectOpen_one {c z : ℂ} {a b : ℝ} :
    z ∈ rectOpen c a b ↔ |z.re - c.re| < a ∧ |z.im - c.im| < b := Iff.rfl

/-- Membership criterion for `rectClosed`. -/
theorem mem_rectClosed_one {c z : ℂ} {a b : ℝ} :
    z ∈ rectClosed c a b ↔ |z.re - c.re| ≤ a ∧ |z.im - c.im| ≤ b := Iff.rfl

/-- Membership criterion for `rectBoundary`. -/
theorem mem_rectBoundary_one {c z : ℂ} {a b : ℝ} :
    z ∈ rectBoundary c a b ↔ max (|z.re - c.re| / a) (|z.im - c.im| / b) = 1 := Iff.rfl

/-- `rectModelOne` is open in `ℂ`. -/
theorem isOpen_rectModelOne : IsOpen rectModelOne :=
  (isOpen_rectOpen 0 (by norm_num) (by norm_num)).sdiff
    ((isClosed_rectClosed (-3) (by norm_num) (by norm_num)).union
      (isClosed_rectClosed 3 (by norm_num) (by norm_num)))

/-- `rectModelOneInner` is open in `ℂ`. -/
theorem isOpen_rectModelOneInner : IsOpen rectModelOneInner :=
  (isOpen_rectOpen 0 (by norm_num) (by norm_num)).sdiff
    ((isClosed_rectClosed (-3) (by norm_num) (by norm_num)).union
      (isClosed_rectClosed 3 (by norm_num) (by norm_num)))

/-- `rectModelOneOuter` is open in `ℂ`. -/
theorem isOpen_rectModelOneOuter : IsOpen rectModelOneOuter :=
  (isOpen_rectOpen 0 (by norm_num) (by norm_num)).sdiff
    (isClosed_rectClosed 0 (by norm_num) (by norm_num))

/-- Every closed axis-aligned rectangle `rectClosed c a b` is compact in `ℂ`. -/
theorem isCompact_rectClosed_one (c : ℂ) (a b : ℝ) : IsCompact (rectClosed c a b) := by
  refine (isCompact_closedBall c (|a| + |b|)).of_isClosed_subset
    ((isClosed_le (continuous_abs.comp (Complex.continuous_re.sub continuous_const))
        continuous_const).inter
      (isClosed_le (continuous_abs.comp (Complex.continuous_im.sub continuous_const))
        continuous_const))
    fun z hz ↦ ?_
  rw [mem_closedBall, Complex.dist_eq]
  have hre : |(z - c).re| ≤ |a| := hz.1.trans (le_abs_self a)
  have him : |(z - c).im| ≤ |b| := hz.2.trans (le_abs_self b)
  exact (Complex.norm_le_abs_re_add_abs_im (z - c)).trans (add_le_add hre him)

private lemma isConnected_rectOpen_one (c : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsConnected (rectOpen c a b) := by
  rw [← jordanInside_rectBoundary c ha hb]
  exact (isJordanCurve_rectBoundary c ha hb).isConnected_jordanInside

/-- Identification of `rectModelOne` with the three-hole planar domain of `PlanarThreeHole`. -/
theorem rectModelOne_eq_threeHole :
    rectModelOne = jordanInside (rectBoundary 0 5 2) \
      (filledHull (rectBoundary (-3) 1 1) ∪ filledHull (rectBoundary 3 1 1)) := by
  rw [jordanInside_rectBoundary 0 (by norm_num) (by norm_num),
    filledHull_rectBoundary (-3) (by norm_num) (by norm_num),
    filledHull_rectBoundary 3 (by norm_num) (by norm_num)]
  rfl

/-- `rectModelOneOuter` is connected. -/
theorem isConnected_rectModelOneOuter : IsConnected rectModelOneOuter := by
  have heq : rectModelOneOuter =
      jordanAnnulus (rectBoundary 0 (9 / 2) (3 / 2)) (rectBoundary 0 5 2) := by
    rw [jordanAnnulus_def, jordanInside_rectBoundary 0 (by norm_num) (by norm_num),
      filledHull_rectBoundary 0 (by norm_num) (by norm_num)]
    rfl
  rw [heq]
  exact (jordanStrictlyEncloses_rectBoundary (by norm_num) (by norm_num)
    (rectBoundary_subset_rectOpen (by norm_num) (by norm_num) (by simp; norm_num)
      (by simp; norm_num))).isConnected_jordanAnnulus
    (isJordanCurve_rectBoundary 0 (by norm_num) (by norm_num))
    (isJordanCurve_rectBoundary 0 (by norm_num) (by norm_num))

/-- `rectModelOneInner` is connected. -/
theorem isConnected_rectModelOneInner : IsConnected rectModelOneInner := by
  let St : Set ℂ := rectOpen ⟨0, 5 / 4⟩ (9 / 2) (1 / 4)
  let Sb : Set ℂ := rectOpen ⟨0, -5 / 4⟩ (9 / 2) (1 / 4)
  let Sm : Set ℂ := rectOpen 0 2 (3 / 2)
  let Sl : Set ℂ := rectOpen ⟨-17 / 4, 0⟩ (1 / 4) (3 / 2)
  let Sr : Set ℂ := rectOpen ⟨17 / 4, 0⟩ (1 / 4) (3 / 2)
  have hSt : IsConnected St := isConnected_rectOpen_one _ (by norm_num) (by norm_num)
  have hSb : IsConnected Sb := isConnected_rectOpen_one _ (by norm_num) (by norm_num)
  have hSm : IsConnected Sm := isConnected_rectOpen_one _ (by norm_num) (by norm_num)
  have hSl : IsConnected Sl := isConnected_rectOpen_one _ (by norm_num) (by norm_num)
  have hSr : IsConnected Sr := isConnected_rectOpen_one _ (by norm_num) (by norm_num)
  have h1 : IsConnected (St ∪ Sm) := hSt.union ⟨⟨0, 5 / 4⟩,
    by rw [mem_rectOpen_one]; simp,
    by rw [mem_rectOpen_one]; simp; norm_num⟩ hSm
  have h2 : IsConnected (St ∪ Sm ∪ Sb) := h1.union ⟨⟨0, -5 / 4⟩,
    Or.inr (by rw [mem_rectOpen_one]; simp; norm_num),
    by rw [mem_rectOpen_one]; simp⟩ hSb
  have h3 : IsConnected (St ∪ Sm ∪ Sb ∪ Sl) := h2.union ⟨⟨-17 / 4, 5 / 4⟩,
    Or.inl (Or.inl (by rw [mem_rectOpen_one]; simp; norm_num)),
    by rw [mem_rectOpen_one]; simp; norm_num⟩ hSl
  have h4 : IsConnected (St ∪ Sm ∪ Sb ∪ Sl ∪ Sr) := h3.union ⟨⟨17 / 4, 5 / 4⟩,
    Or.inl (Or.inl (Or.inl (by rw [mem_rectOpen_one]; simp; norm_num))),
    by rw [mem_rectOpen_one]; simp; norm_num⟩ hSr
  have heq : St ∪ Sm ∪ Sb ∪ Sl ∪ Sr = rectModelOneInner := by
    ext z
    simp only [St, Sb, Sm, Sl, Sr, rectModelOneInner, mem_union, Set.mem_sdiff, mem_rectOpen_one,
      zero_re, zero_im, sub_zero]
    constructor
    · rintro ((((⟨hx, hy⟩ | ⟨hx, hy⟩) | ⟨hx, hy⟩) | ⟨hx, hy⟩) | ⟨hx, hy⟩) <;>
        rw [abs_lt] at hx hy <;>
        refine ⟨⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩,
          fun h ↦ ?_⟩ <;>
        rcases h with h1 | h1 <;> rw [mem_rectClosed_one] at h1 <;>
        simp only [neg_re, neg_im, neg_zero, Complex.re_ofNat, Complex.im_ofNat, sub_zero] at h1 <;>
        have h1x := abs_le.mp h1.1 <;> have h1y := abs_le.mp h1.2 <;> linarith
    · rintro ⟨⟨hx, hy⟩, hnot⟩
      rw [abs_lt] at hx hy
      by_cases hy1 : 1 < z.im
      · exact Or.inl (Or.inl (Or.inl (Or.inl
          ⟨abs_lt.mpr hx, abs_lt.mpr ⟨by linarith, by linarith⟩⟩)))
      · by_cases hy2 : z.im < -1
        · exact Or.inl (Or.inl (Or.inr
            ⟨abs_lt.mpr hx, abs_lt.mpr ⟨by linarith, by linarith⟩⟩))
        · push Not at hy1 hy2
          have hyl : |z.im| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          have hx1 : ¬ |z.re - -3| ≤ 1 := fun h ↦ hnot (Or.inl (mem_rectClosed_one.mpr
            ⟨by simpa only [neg_re, Complex.re_ofNat] using h,
             by simpa only [neg_im, Complex.im_ofNat, neg_zero, sub_zero] using hyl⟩))
          have hx2 : ¬ |z.re - 3| ≤ 1 := fun h ↦ hnot (Or.inr (mem_rectClosed_one.mpr
            ⟨by simpa only [Complex.re_ofNat] using h,
             by simpa only [Complex.im_ofNat, sub_zero] using hyl⟩))
          rw [abs_le] at hx1 hx2
          push Not at hx1 hx2
          by_cases hlt : z.re < -4
          · exact Or.inl (Or.inr ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr hy⟩)
          · by_cases hgt : 4 < z.re
            · exact Or.inr ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr hy⟩
            · push Not at hlt hgt
              have hgt2 : -2 < z.re := by linarith [hx1 (by linarith)]
              have hlt2 : z.re < 2 := by
                by_contra hge
                push Not at hge
                linarith [hx2 (by linarith)]
              exact Or.inl (Or.inl (Or.inl (Or.inr ⟨abs_lt.mpr ⟨hgt2, hlt2⟩, abs_lt.mpr hy⟩)))
  rwa [← heq]

/-- `rectModelOneInner` is contained in `rectModelOne`. -/
theorem rectModelOneInner_subset : rectModelOneInner ⊆ rectModelOne := fun z hz ↦ by
  have ho := mem_rectOpen_one.mp hz.1
  exact ⟨mem_rectOpen_one.mpr ⟨by linarith [ho.1], by linarith [ho.2]⟩, hz.2⟩

/-- `rectModelOneOuter` is contained in `rectModelOne`. -/
theorem rectModelOneOuter_subset : rectModelOneOuter ⊆ rectModelOne := fun z hz ↦ by
  refine ⟨hz.1, fun h ↦ hz.2 ?_⟩
  rcases h with h1 | h1 <;> rw [mem_rectClosed_one] at h1 ⊢ <;>
    simp only [neg_re, neg_im, zero_re, zero_im, neg_zero, Complex.re_ofNat, Complex.im_ofNat,
      sub_zero] at h1 ⊢ <;>
    have h1x := abs_le.mp h1.1 <;>
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith [h1.2]⟩

/-- The boundary `rectBoundary 0 (9/2) (3/2)` lies inside `rectModelOne`. -/
theorem rectBoundary_outer_subset_modelOne :
    rectBoundary 0 (9 / 2) (3 / 2) ⊆ rectModelOne := fun z hz ↦ by
  have hm := mem_rectBoundary_one.mp hz
  simp only [zero_re, zero_im, sub_zero] at hm
  have hx := (div_le_one (by norm_num)).mp ((le_max_left _ _).trans hm.le)
  have hy := (div_le_one (by norm_num)).mp ((le_max_right _ _).trans hm.le)
  refine ⟨by rw [mem_rectOpen_one]; simp only [zero_re, zero_im, sub_zero]
             exact ⟨by linarith, by linarith⟩, fun h ↦ ?_⟩
  rcases h with h1 | h1 <;> rw [mem_rectClosed_one] at h1 <;>
    simp only [neg_re, neg_im, neg_zero, Complex.re_ofNat, Complex.im_ofNat, sub_zero] at h1
  · have hx1 := abs_le.mp h1.1
    have hlt : max (|z.re| / (9 / 2)) (|z.im| / (3 / 2)) < 1 :=
      max_lt ((div_lt_one (by norm_num)).mpr (abs_lt.mpr ⟨by linarith, by linarith⟩))
        ((div_lt_one (by norm_num)).mpr (by linarith [h1.2]))
    linarith
  · have hx1 := abs_le.mp h1.1
    have hlt : max (|z.re| / (9 / 2)) (|z.im| / (3 / 2)) < 1 :=
      max_lt ((div_lt_one (by norm_num)).mpr (abs_lt.mpr ⟨by linarith, by linarith⟩))
        ((div_lt_one (by norm_num)).mpr (by linarith [h1.2]))
    linarith

/-- Exact partition of `rectModelOne` into inner sub-ribbon, outer curve, and outer collar. -/
theorem rectModelOne_partition :
    rectModelOne = rectModelOneInner ∪ rectBoundary 0 (9 / 2) (3 / 2) ∪ rectModelOneOuter := by
  ext z
  constructor
  · intro hz
    by_cases hc : z ∈ rectClosed 0 (9 / 2) (3 / 2)
    · by_cases ho : z ∈ rectOpen 0 (9 / 2) (3 / 2)
      · exact Or.inl (Or.inl ⟨ho, hz.2⟩)
      · left; right
        rw [mem_rectClosed_one] at hc
        rw [mem_rectOpen_one] at ho
        rw [mem_rectBoundary_one]
        have h1 : |z.re - (0 : ℂ).re| / (9 / 2) ≤ 1 := (div_le_one (by norm_num)).mpr hc.1
        have h2 : |z.im - (0 : ℂ).im| / (3 / 2) ≤ 1 := (div_le_one (by norm_num)).mpr hc.2
        refine le_antisymm (max_le h1 h2) ?_
        by_contra hlt
        push Not at hlt
        exact ho ⟨(div_lt_one (by norm_num)).mp (lt_of_le_of_lt (le_max_left _ _) hlt),
          (div_lt_one (by norm_num)).mp (lt_of_le_of_lt (le_max_right _ _) hlt)⟩
    · exact Or.inr ⟨hz.1, hc⟩
  · rintro ((hz | hz) | hz)
    · exact rectModelOneInner_subset hz
    · exact rectBoundary_outer_subset_modelOne hz
    · exact rectModelOneOuter_subset hz

/-- Strict lower bound `1 < annScale z` for every `z ∈ rectModelOne`. -/
theorem annScale_gt_one_of_mem {z : ℂ} (hz : z ∈ rectModelOne) : 1 < annScale z := by
  by_contra hle
  push Not at hle
  have h1 : abs (3 - |z.re|) ≤ 1 := (le_max_left _ _).trans hle
  have h2 : |z.im| ≤ 1 := (le_max_right _ _).trans hle
  rcases le_or_gt 0 z.re with hnn | hneg
  · rw [abs_of_nonneg hnn] at h1
    exact hz.2 (Or.inr ⟨by simp only [Complex.re_ofNat]; rw [abs_sub_comm]; exact h1,
      by simp only [Complex.im_ofNat, sub_zero]; exact h2⟩)
  · rw [abs_of_neg hneg] at h1
    exact hz.2 (Or.inl ⟨by simp only [neg_re, Complex.re_ofNat, sub_neg_eq_add]
                           rwa [show 3 - -z.re = z.re + 3 by ring] at h1,
      by simp only [neg_im, Complex.im_ofNat, neg_zero, sub_zero]; exact h2⟩)

/-- Strict upper bound `annScale z < 2` on the open left and right annuli (`1 < |z.re|`). -/
theorem annScale_lt_two_of_mem {z : ℂ} (hz : z ∈ rectModelOne) (hre : 1 < |z.re|) :
    annScale z < 2 := by
  have h0 := mem_rectOpen_one.mp hz.1
  simp only [zero_re, zero_im, sub_zero] at h0
  exact max_lt (abs_lt.mpr ⟨by linarith [h0.1], by linarith⟩) h0.2

/-- Exact value `annScale z = 2` on the vertical seams `|z.re| = 1` inside `rectModelOne`. -/
theorem annScale_eq_two_of_abs_re_eq_one {z : ℂ} (hz : z ∈ rectModelOne)
    (hre : |z.re| = 1) : annScale z = 2 := by
  have h0 := mem_rectOpen_one.mp hz.1
  simp only [zero_re, zero_im, sub_zero] at h0
  rw [annScale_def, hre, show abs ((3 : ℝ) - 1) = 2 by norm_num]
  exact max_eq_left h0.2.le

/-- Continuity on `U` from continuity on two closed subsets covering `U`. -/
theorem continuousOn_of_closed_cover_one {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {U A B : Set X} {f : X → Y} (hA : IsClosed A) (hB : IsClosed B)
    (hcov : U ⊆ A ∪ B) (hfA : ContinuousOn f (U ∩ A)) (hfB : ContinuousOn f (U ∩ B)) :
    ContinuousOn f U := by
  intro x hx
  have h1 : U ∩ A ∪ U ∩ B = U := by
    ext y
    exact ⟨fun h ↦ h.elim And.left And.left, fun hy ↦ (hcov hy).imp (⟨hy, ·⟩) (⟨hy, ·⟩)⟩
  rw [← h1]
  by_cases hxA : x ∈ A
  · by_cases hxB : x ∈ B
    · exact (hfA x ⟨hx, hxA⟩).union (hfB x ⟨hx, hxB⟩)
    · exact (hfA x ⟨hx, hxA⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Bᶜ, hB.isOpen_compl.mem_nhds hxB,
          fun _ ⟨hyB, hy⟩ ↦ hy.elim id (fun h ↦ absurd h.2 hyB)⟩)
  · exact (hfB x ⟨hx, (hcov hx).resolve_left hxA⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Aᶜ, hA.isOpen_compl.mem_nhds hxA,
        fun _ ⟨hyA, hy⟩ ↦ hy.elim (fun h ↦ absurd h.2 hyA) id⟩)

/-- First half of the CCW arclength parametrization of `rectBoundary 0 (9/2) (3/2)`,
mapping `s ∈ [0, 12]` from `(-1, -3/2)` via `(9/2, -3/2)` and `(9/2, 3/2)` to `(1, 3/2)`. -/
def loopJoutHalf (s : ℝ) : ℂ :=
  if s ≤ 11 / 2 then ⟨s - 1, -3 / 2⟩
  else if s ≤ 17 / 2 then ⟨9 / 2, s - 7⟩
  else ⟨13 - s, 3 / 2⟩

/-- Full CCW arclength parametrization of `rectBoundary 0 (9/2) (3/2)` on `[0, 1]`,
starting and ending at `(-1, -3/2)` with antipodal half-period symmetry. -/
def loopJout (t : ℝ) : ℂ :=
  if t ≤ 1 / 2 then loopJoutHalf (24 * t)
  else -loopJoutHalf (24 * t - 12)

/-- Definitional equation for `loopJoutHalf`. -/
theorem loopJoutHalf_def (s : ℝ) : loopJoutHalf s =
    if s ≤ 11 / 2 then ⟨s - 1, -3 / 2⟩
    else if s ≤ 17 / 2 then ⟨9 / 2, s - 7⟩
    else ⟨13 - s, 3 / 2⟩ := rfl

/-- Definitional equation for `loopJout`. -/
theorem loopJout_def (t : ℝ) : loopJout t =
    if t ≤ 1 / 2 then loopJoutHalf (24 * t) else -loopJoutHalf (24 * t - 12) := rfl

/-- Continuity of `loopJoutHalf`. -/
theorem continuous_loopJoutHalf : Continuous loopJoutHalf := by
  have hmk : ∀ (f g : ℝ → ℝ), Continuous f → Continuous g →
      Continuous (fun s : ℝ ↦ (⟨f s, g s⟩ : ℂ)) := fun _ _ hf hg ↦
    Complex.equivRealProdCLM.toHomeomorph.symm.continuous.comp (hf.prodMk hg)
  unfold loopJoutHalf
  refine Continuous.if_le (hmk _ _ (continuous_id.sub continuous_const) continuous_const)
    (Continuous.if_le (hmk _ _ continuous_const (continuous_id.sub continuous_const))
      (hmk _ _ (continuous_const.sub continuous_id) continuous_const) continuous_id continuous_const
      fun s hs ↦ Complex.ext (by dsimp; linarith) (by dsimp; linarith))
    continuous_id continuous_const fun s hs ↦ ?_
  rw [ite_eq_left (by linarith)]
  exact Complex.ext (by dsimp; linarith) (by dsimp; linarith)

/-- Continuity of `loopJout`. -/
theorem continuous_loopJout : Continuous loopJout := by
  unfold loopJout
  refine Continuous.if_le
    (continuous_loopJoutHalf.comp (continuous_const.mul continuous_id))
    (continuous_loopJoutHalf.comp ((continuous_const.mul continuous_id).sub continuous_const)).neg
    continuous_id continuous_const fun t ht ↦ ?_
  have h1 : 24 * t = 12 := by linarith
  rw [h1, show (12 : ℝ) - 12 = 0 by norm_num]
  unfold loopJoutHalf
  simp only [show ¬ (12 : ℝ) ≤ 11 / 2 by norm_num, show ¬ (12 : ℝ) ≤ 17 / 2 by norm_num,
    show (0 : ℝ) ≤ 11 / 2 by norm_num, ↓reduceIte]
  exact Complex.ext (by norm_num) (by norm_num)

/-- Image of `[0, 1]` under `loopJout` is `rectBoundary 0 (9/2) (3/2)`. -/
theorem image_loopJout_Icc : loopJout '' Icc (0 : ℝ) 1 = rectBoundary 0 (9 / 2) (3 / 2) := by
  have hhalf_mem : ∀ s ∈ Icc (0 : ℝ) 12, loopJoutHalf s ∈ rectBoundary 0 (9 / 2) (3 / 2) := by
    intro s hs
    rw [mem_rectBoundary_one]
    unfold loopJoutHalf
    split_ifs <;> simp only [zero_re, zero_im, sub_zero]
    · rw [show |-(3 : ℝ) / 2| / (3 / 2) = 1 by norm_num]
      exact max_eq_right ((div_le_one (by norm_num)).mpr (abs_le.mpr ⟨by linarith [hs.1],
        by linarith⟩))
    · rw [show |(9 : ℝ) / 2| / (9 / 2) = 1 by norm_num]
      exact max_eq_left ((div_le_one (by norm_num)).mpr (abs_le.mpr ⟨by linarith, by linarith⟩))
    · rw [show |(3 : ℝ) / 2| / (3 / 2) = 1 by norm_num]
      exact max_eq_right ((div_le_one (by norm_num)).mpr (abs_le.mpr ⟨by linarith [hs.2],
        by linarith⟩))
  have hneg_bd : ∀ {z : ℂ}, z ∈ rectBoundary 0 (9 / 2) (3 / 2) →
      -z ∈ rectBoundary 0 (9 / 2) (3 / 2) := fun {z} hz ↦ by
    have h := mem_rectBoundary_one.mp hz
    rw [mem_rectBoundary_one]
    simpa only [zero_re, zero_im, sub_zero, neg_re, neg_im, abs_neg] using h
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    unfold loopJout
    split_ifs with h1
    · exact hhalf_mem (24 * t) ⟨by linarith [ht.1], by linarith⟩
    · exact hneg_bd (hhalf_mem (24 * t - 12) ⟨by linarith, by linarith [ht.2]⟩)
  · intro z hz
    have hhalf_hit : ∀ {w : ℂ}, w ∈ rectBoundary 0 (9 / 2) (3 / 2) →
        (w.im = -(3 / 2) ∧ -1 ≤ w.re) ∨ w.re = 9 / 2 ∨ (w.im = 3 / 2 ∧ 1 ≤ w.re) →
        ∃ s ∈ Icc (0 : ℝ) 12, loopJoutHalf s = w := by
      intro w hw hcase
      have hm := mem_rectBoundary_one.mp hw
      simp only [zero_re, zero_im, sub_zero] at hm
      have hx := abs_le.mp ((div_le_one (by norm_num)).mp ((le_max_left _ _).trans hm.le))
      have hy := abs_le.mp ((div_le_one (by norm_num)).mp ((le_max_right _ _).trans hm.le))
      rcases hcase with ⟨him, hre⟩ | hre | ⟨him, hre⟩
      · refine ⟨w.re + 1, ⟨by linarith, by linarith⟩, ?_⟩
        unfold loopJoutHalf
        rw [ite_eq_left (by linarith)]
        exact Complex.ext (by linarith) (by linarith)
      · refine ⟨w.im + 7, ⟨by linarith, by linarith⟩, ?_⟩
        unfold loopJoutHalf
        by_cases hb : w.im = -(3 / 2)
        · rw [ite_eq_left (by linarith)]; exact Complex.ext (by linarith) (by linarith)
        · have hgt : -(3 / 2) < w.im := lt_of_le_of_ne hy.1 (Ne.symm hb)
          rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
          exact Complex.ext (by linarith) (by linarith)
      · refine ⟨13 - w.re, ⟨by linarith, by linarith⟩, ?_⟩
        unfold loopJoutHalf
        by_cases hr : w.re = 9 / 2
        · rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
          exact Complex.ext (by linarith) (by linarith)
        · have hlt : w.re < 9 / 2 := lt_of_le_of_ne hx.2 hr
          rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
          exact Complex.ext (by linarith) (by linarith)
    have hm := mem_rectBoundary_one.mp hz
    simp only [zero_re, zero_im, sub_zero] at hm
    have hx := abs_le.mp ((div_le_one (by norm_num)).mp ((le_max_left _ _).trans hm.le))
    have hy := abs_le.mp ((div_le_one (by norm_num)).mp ((le_max_right _ _).trans hm.le))
    have hcase : ((z.im = -(3 / 2) ∧ -1 ≤ z.re) ∨ z.re = 9 / 2 ∨ (z.im = 3 / 2 ∧ 1 ≤ z.re)) ∨
        (((-z).im = -(3 / 2) ∧ -1 ≤ (-z).re) ∨ (-z).re = 9 / 2 ∨
          ((-z).im = 3 / 2 ∧ 1 ≤ (-z).re)) := by
      rcases max_eq_iff.mp hm with ⟨hx1, _⟩ | ⟨hy1, _⟩
      · rcases eq_or_eq_neg_of_abs_eq ((div_eq_one_iff_eq (by norm_num)).mp hx1) with hr | hl
        · exact Or.inl (Or.inr (Or.inl hr))
        · exact Or.inr (Or.inr (Or.inl (by simp [hl])))
      · rcases eq_or_eq_neg_of_abs_eq ((div_eq_one_iff_eq (by norm_num)).mp hy1) with ht | hb
        · by_cases h1 : 1 ≤ z.re
          · exact Or.inl (Or.inr (Or.inr ⟨ht, h1⟩))
          · exact Or.inr (Or.inl ⟨by simp [ht], by simp; linarith⟩)
        · by_cases h1 : -1 ≤ z.re
          · exact Or.inl (Or.inl ⟨hb, h1⟩)
          · exact Or.inr (Or.inr (Or.inr ⟨by simp [hb], by simp; linarith⟩))
    rcases hcase with hc | hc
    · obtain ⟨s, hs, hseq⟩ := hhalf_hit hz hc
      refine ⟨s / 24, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      unfold loopJout
      rw [ite_eq_left (by linarith [hs.2]), show 24 * (s / 24) = s by ring, hseq]
    · obtain ⟨s, hs, hseq⟩ := hhalf_hit (hneg_bd hz) hc
      by_cases hs0 : s = 0
      · subst hs0
        refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        unfold loopJout
        rw [ite_eq_left le_rfl]
        have hz_eq : z = -loopJoutHalf 0 := by rw [hseq, neg_neg]
        rw [hz_eq]; unfold loopJoutHalf
        simp only [show ¬ (24 : ℝ) * (1 / 2) ≤ 11 / 2 by norm_num,
          show ¬ (24 : ℝ) * (1 / 2) ≤ 17 / 2 by norm_num,
          show (0 : ℝ) ≤ 11 / 2 by norm_num, ↓reduceIte]
        exact Complex.ext (by norm_num) (by norm_num)
      · refine ⟨(s + 12) / 24, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
        unfold loopJout
        have hpos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
        rw [ite_eq_right (by linarith), show 24 * ((s + 12) / 24) - 12 = s by ring, hseq, neg_neg]

/-- `loopJout` identifies only the endpoints `0` and `1` on `[0, 1]`. -/
theorem loopJout_inj_Icc {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hlt : s < t) (heq : loopJout s = loopJout t) : s = 0 ∧ t = 1 := by
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  unfold loopJout loopJoutHalf at hre him
  split_ifs at hre him <;> simp only [neg_re, neg_im] at hre him <;>
    try linarith [hs.1, hs.2, ht.1, ht.2]
  exact ⟨by linarith [hs.1, ht.2], by linarith [hs.1, ht.2]⟩

end PlanarModelOne

/-! ### Section 2: Hyperbolic Lift Helpers -/

section HyperbolicHelpers

/-- An integer whose multiple by a positive real `ℓ` lies strictly between `(k-1)*ℓ` and `(k+1)*ℓ`
must equal `k`. -/
theorem int_eq_of_mul_between_one {n k : ℤ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h1 : ((k - 1 : ℤ) : ℝ) * ℓ < (n : ℝ) * ℓ) (h2 : (n : ℝ) * ℓ < ((k + 1 : ℤ) : ℝ) * ℓ) :
    n = k := by
  have hk1 : k - 1 < n := by exact_mod_cast lt_of_mul_lt_mul_right h1 hℓ.le
  have hk2 : n < k + 1 := by exact_mod_cast lt_of_mul_lt_mul_right h2 hℓ.le
  omega

/-- Shifting `geodesicCoordInv` along the axis by `n * ℓ` equals deck multiplication by `γ ^ n`. -/
theorem geodesicCoordInv_add_zpow_one {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) (n : ℤ) (s r : ℝ) :
    geodesicCoordInv (hyperbolicAxisFrame g hg γ hγ hne)
        (s + (n : ℝ) * hyperbolicTranslationLength g hg γ hγ hne, r) =
      (γ ^ n) • geodesicCoordInv (hyperbolicAxisFrame g hg γ hγ hne) (s, r) := by
  apply (geodesicCoordsHomeo (hyperbolicAxisFrame g hg γ hγ hne)).injective
  refine Prod.ext ?_ ?_
  · change geodesicCoordS _ _ = geodesicCoordS _ _
    rw [geodesicCoordS_geodesicCoordInv, geodesicCoordS_zpow_smul hg hγ hne n,
      geodesicCoordS_geodesicCoordInv]
  · change geodesicCoordR _ _ = geodesicCoordR _ _
    rw [geodesicCoordR_geodesicCoordInv, geodesicCoordR_zpow_smul hg hγ hne n,
      geodesicCoordR_geodesicCoordInv]

/-- Extend a continuous unit-interval path `c₀ : ℝ → ℍ` with `c₀ 1 = γ • c₀ 0` into a
`γ`-equivariant continuous lift `c : C(ℝ, ℍ)` and its descended injective loop `f`. -/
theorem equivariantLift_of_unitPath_one {g : ℕ} (hg : 2 ≤ g) {γ : hyperbolicSurfaceGroup g hg}
    {c₀ : ℝ → ℍ} (hc₀_cont : ContinuousOn c₀ (Icc 0 1)) (hc₀_end : c₀ 1 = γ • c₀ 0)
    (hc₀_inj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s < t →
      hyperbolicSurfaceProj g hg (c₀ s) = hyperbolicSurfaceProj g hg (c₀ t) → s = 0 ∧ t = 1) :
    ∃ (c : C(ℝ, ℍ)) (f : C(Circle, HyperbolicSurface g hg)),
      Function.Injective f ∧
      (∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t))) ∧
      (∀ t : ℝ, c (t + 1) = γ • c t) ∧
      Set.range f = hyperbolicSurfaceProj g hg '' (c₀ '' Icc 0 1) := by
  let cf : ℝ → ℍ := fun t ↦ (γ ^ ⌊t⌋) • c₀ (t - (⌊t⌋ : ℝ))
  have hcf_per : ∀ t : ℝ, cf (t + 1) = γ • cf t := fun t ↦ by
    dsimp only [cf]
    rw [Int.floor_add_one, Int.cast_add, Int.cast_one, add_sub_add_right_eq_sub,
      add_comm ⌊t⌋ 1, zpow_add, zpow_one, mul_smul]
  have hcf_cont : Continuous cf := continuous_iff_continuousAt.mpr fun t₀ ↦ by
    by_cases hint : ∃ n : ℤ, t₀ = n
    · obtain ⟨n, rfl⟩ := hint
      have hR : ContinuousWithinAt cf (Ioi (n : ℝ)) (n : ℝ) := by
        have hlt1 : (n : ℝ) < (n : ℝ) + 1 := by linarith
        have hseg : ContinuousOn (fun t : ℝ ↦ (γ ^ n) • c₀ (t - (n : ℝ))) (Icc (n : ℝ) (n + 1)) :=
          (continuous_const_smul (γ ^ n)).comp_continuousOn (hc₀_cont.comp
            (continuous_id.sub continuous_const).continuousOn
            fun t ht ↦ ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩)
        have hEq : EqOn cf (fun t : ℝ ↦ (γ ^ n) • c₀ (t - (n : ℝ))) (Ico (n : ℝ) (n + 1)) :=
          fun t ht ↦ by dsimp only [cf]; rw [Int.floor_eq_iff.mpr ⟨ht.1, ht.2⟩]
        exact ((((hseg _ ⟨le_rfl, hlt1.le⟩).mono Ico_subset_Icc_self).congr hEq
          (hEq ⟨le_rfl, hlt1⟩)).mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hlt1)).mono
          Ioi_subset_Ici_self
      have hL : ContinuousWithinAt cf (Iio (n : ℝ)) (n : ℝ) := by
        have hlt1 : ((n - 1 : ℤ) : ℝ) < (n : ℝ) := by push_cast; linarith
        have hseg : ContinuousOn (fun t : ℝ ↦ (γ ^ (n - 1)) • c₀ (t - ((n - 1 : ℤ) : ℝ)))
            (Icc ((n - 1 : ℤ) : ℝ) n) :=
          (continuous_const_smul (γ ^ (n - 1))).comp_continuousOn (hc₀_cont.comp
            (continuous_id.sub continuous_const).continuousOn
            fun t ht ↦ ⟨sub_nonneg.mpr ht.1, by push_cast at ht ⊢; linarith [ht.2]⟩)
        have hEq : EqOn cf (fun t : ℝ ↦ (γ ^ (n - 1)) • c₀ (t - ((n - 1 : ℤ) : ℝ)))
            (Icc ((n - 1 : ℤ) : ℝ) n) := fun t ht ↦ by
          rcases eq_or_lt_of_le ht.2 with rfl | hlt
          · dsimp only [cf]
            rw [Int.floor_intCast, sub_self, show (n : ℝ) - ((n - 1 : ℤ) : ℝ) = 1 by
              push_cast; ring, hc₀_end, ← mul_smul, ← zpow_add_one, sub_add_cancel]
          · dsimp only [cf]
            rw [Int.floor_eq_iff.mpr ⟨ht.1, by push_cast; linarith⟩]
        exact (((hseg _ ⟨hlt1.le, le_rfl⟩).congr hEq
          (hEq ⟨hlt1.le, le_rfl⟩)).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Ioc_mem_nhdsLE hlt1) Ioc_subset_Icc_self)).mono
          Iio_subset_Iic_self
      exact continuousAt_iff_continuous_left'_right'.mpr ⟨hL, hR⟩
    · have hlt_fl : (⌊t₀⌋ : ℝ) < t₀ :=
        lt_of_le_of_ne (Int.floor_le t₀) fun h ↦ hint ⟨⌊t₀⌋, h.symm⟩
      have hseg : ContinuousOn (fun t : ℝ ↦ (γ ^ ⌊t₀⌋) • c₀ (t - (⌊t₀⌋ : ℝ)))
          (Ioo (⌊t₀⌋ : ℝ) ((⌊t₀⌋ : ℝ) + 1)) :=
        (continuous_const_smul (γ ^ ⌊t₀⌋)).comp_continuousOn (hc₀_cont.comp
          (continuous_id.sub continuous_const).continuousOn
          fun t ht ↦ ⟨sub_nonneg.mpr ht.1.le, by linarith [ht.2]⟩)
      exact ((hseg t₀ ⟨hlt_fl, Int.lt_floor_add_one t₀⟩).continuousAt
        (isOpen_Ioo.mem_nhds ⟨hlt_fl, Int.lt_floor_add_one t₀⟩)).congr
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hlt_fl, Int.lt_floor_add_one t₀⟩)
          fun t ht ↦ by dsimp only [cf]; rw [Int.floor_eq_iff.mpr ⟨ht.1.le, ht.2⟩])
  let c : C(ℝ, ℍ) := ⟨cf, hcf_cont⟩
  let f : C(Circle, HyperbolicSurface g hg) :=
    descendPeriodicCircle (fun t ↦ hyperbolicSurfaceProj g hg (c t))
      ((isCoveringMap_hyperbolicSurfaceProj g hg).continuous.comp c.continuous) fun t ↦ by
        change hyperbolicSurfaceProj g hg (cf (t + 1)) = hyperbolicSurfaceProj g hg (cf t)
        rw [hcf_per t, hyperbolicSurfaceProj_smul]
  have hproj : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t)) :=
    fun t ↦ by dsimp only [f]; rw [descendPeriodicCircle_apply_exp]
  have hproj_cf : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) =
      hyperbolicSurfaceProj g hg (c₀ (t - (⌊t⌋ : ℝ))) :=
    fun t ↦ hyperbolicSurfaceProj_smul g hg (γ ^ ⌊t⌋) _
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine ⟨c, f, ?_, hproj, hcf_per, ?_⟩
  · intro u₁ u₂ hu
    obtain ⟨θ₁, rfl⟩ := Circle.exp_surjective u₁
    obtain ⟨θ₂, rfl⟩ := Circle.exp_surjective u₂
    let t₁ := θ₁ / (2 * Real.pi)
    let t₂ := θ₂ / (2 * Real.pi)
    let s₁ := t₁ - (⌊t₁⌋ : ℝ)
    let s₂ := t₂ - (⌊t₂⌋ : ℝ)
    have hpeq : hyperbolicSurfaceProj g hg (c₀ s₁) = hyperbolicSurfaceProj g hg (c₀ s₂) := by
      rw [← hproj_cf t₁, ← hproj_cf t₂, hproj t₁, hproj t₂]
      simpa [t₁, t₂, mul_div_cancel₀ _ h2pi] using hu
    have hs_eq : s₁ = s₂ := by
      rcases lt_trichotomy s₁ s₂ with hlt | heq | hgt
      · exact absurd (hc₀_inj _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
          _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ hlt hpeq).2 (Int.fract_lt_one _).ne
      · exact heq
      · exact absurd (hc₀_inj _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
          _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ hgt hpeq.symm).2 (Int.fract_lt_one _).ne
    have hdiff : θ₁ = θ₂ + ((⌊t₁⌋ - ⌊t₂⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
      have h1 : t₁ - t₂ = (⌊t₁⌋ : ℝ) - (⌊t₂⌋ : ℝ) := by
        change t₁ - (⌊t₁⌋ : ℝ) = t₂ - (⌊t₂⌋ : ℝ) at hs_eq; linarith
      have h2 : θ₁ - θ₂ = (t₁ - t₂) * (2 * Real.pi) := by dsimp [t₁, t₂]; field_simp [h2pi]
      rw [h1] at h2; push_cast; linarith
    rw [hdiff, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  · ext x; constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      let t := θ / (2 * Real.pi)
      rw [show θ = 2 * Real.pi * t by dsimp [t]; field_simp [h2pi], ← hproj t, hproj_cf t]
      exact ⟨c₀ (t - (⌊t⌋ : ℝ)), ⟨_, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨Circle.exp (2 * Real.pi * t), ?_⟩
      rw [← hproj t]
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · rw [hproj_cf 1, Int.floor_one, Int.cast_one, sub_self, hc₀_end, hyperbolicSurfaceProj_smul]
      · rw [hproj_cf t, Int.floor_eq_zero_iff.mpr ⟨ht.1, hlt⟩, Int.cast_zero, sub_zero]

end HyperbolicHelpers

/-! ### Section 3: Unified Ribbon Map `OneCrossRibbon.psi` on `rectModelOne` -/

section RibbonMapOne

/-- Packaged collar-crossing parameters for two simple closed geodesics `A, B` on
`HyperbolicSurface g hg` meeting transversely at a single point. -/
structure OneCrossRibbon {g : ℕ} (hg : 2 ≤ g) {γA γB : PSL(2, ℝ)}
    (hγA : γA ∈ hyperbolicSurfaceGroup g hg) (hneA : γA ≠ 1)
    (hγB : γB ∈ hyperbolicSurfaceGroup g hg) (hneB : γB ≠ 1)
    (U_avoid : Set (HyperbolicSurface g hg))
    (δ₀ : PSL(2, ℝ))
    (hne₀ : Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ≠
      Set.range (geodesicLine (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB)))
    (hint₀ : (Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ∩
      Set.range (geodesicLine (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB))).Nonempty) where
  /-- Membership of the crossing deck element `δ₀` in `hyperbolicSurfaceGroup g hg`. -/
  hδ₀ : δ₀ ∈ hyperbolicSurfaceGroup g hg
  /-- Boolean recording `crossingSign` of the crossing pair `(hA, δ₀ * hB)`. -/
  posSign : Bool
  /-- Compatibility of `posSign` with `crossingSign`. -/
  hsign : if posSign then
      crossingSign (hyperbolicAxisFrame g hg γA hγA hneA)
        (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB)
    else
      ¬ crossingSign (hyperbolicAxisFrame g hg γA hγA hneA)
        (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB)
  /-- Half-width of the embedded collar around `A`. -/
  ε : ℝ
  /-- Half-width of the embedded collar around `B`. -/
  δ : ℝ
  /-- Positivity of `ε`. -/
  hε : 0 < ε
  /-- Positivity of `δ`. -/
  hδ : 0 < δ
  /-- Open embedding of the `2ε`-collar around `A`. -/
  hembA : Topology.IsOpenEmbedding (((annularCoverHomeo hg γA hγA hneA) ⁻¹'
    (Set.univ ×ˢ Set.Ioo (-(2 * ε)) (2 * ε))).domRestrict (annularCoverProj hg γA hγA hneA))
  /-- Open embedding of the `2δ`-collar around `B`. -/
  hembB : Topology.IsOpenEmbedding (((annularCoverHomeo hg γB hγB hneB) ⁻¹'
    (Set.univ ×ˢ Set.Ioo (-(2 * δ)) (2 * δ))).domRestrict (annularCoverProj hg γB hγB hneB))
  /-- Containment of the `2ε`-collar around `A` in `U_avoid`. -/
  hUA : geodesicCollarSet hg hγA hneA (2 * ε) ⊆ U_avoid
  /-- Containment of the `2δ`-collar around `B` in `U_avoid`. -/
  hUB : geodesicCollarSet hg hγB hneB (2 * δ) ⊆ U_avoid
  /-- Oscillation bound `< ℓA / 4`, `< ℓB / 4` on the closed box `[-2ε, 2ε] × [-2δ, 2δ]`. -/
  hosc :
    let hA := hyperbolicAxisFrame g hg γA hγA hneA
    let hB := hyperbolicAxisFrame g hg γB hγB hneB
    let Φ := crossCoordsHomeo hA (δ₀ * hB) hne₀ hint₀
    ∀ p : ℝ × ℝ, |p.1| ≤ 2 * ε → |p.2| ≤ 2 * δ →
      |geodesicCoordS hA (Φ p) - geodesicCoordS hA (Φ (0, 0))| <
          hyperbolicTranslationLength g hg γA hγA hneA / 4 ∧
        |geodesicCoordS (δ₀ * hB) (Φ p) - geodesicCoordS (δ₀ * hB) (Φ (0, 0))| <
          hyperbolicTranslationLength g hg γB hγB hneB / 4
  /-- Exact description of the intersection of the `2ε`- and `2δ`-collars as the single box. -/
  hinter :
    let hA := hyperbolicAxisFrame g hg γA hγA hneA
    let hB := hyperbolicAxisFrame g hg γB hγB hneB
    geodesicCollarSet hg hγA hneA (2 * ε) ∩ geodesicCollarSet hg hγB hneB (2 * δ) =
      hyperbolicSurfaceProj g hg '' (crossCoordsHomeo hA (δ₀ * hB) hne₀ hint₀ ''
        (Set.Ioo (-(2 * ε)) (2 * ε) ×ˢ Set.Ioo (-(2 * δ)) (2 * δ)))

namespace OneCrossRibbon

variable {g : ℕ} {hg : 2 ≤ g} {γA γB : PSL(2, ℝ)}
  {hγA : γA ∈ hyperbolicSurfaceGroup g hg} {hneA : γA ≠ 1}
  {hγB : γB ∈ hyperbolicSurfaceGroup g hg} {hneB : γB ≠ 1}
  {U_avoid : Set (HyperbolicSurface g hg)} {δ₀ : PSL(2, ℝ)}
  {hne₀ : Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ≠
    Set.range (geodesicLine (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB))}
  {hint₀ : (Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ∩
    Set.range (geodesicLine (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB))).Nonempty}
  (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀)

/-- Hyperbolic axis frame of `γA`. -/
abbrev hA (_ : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀) :=
  hyperbolicAxisFrame g hg γA hγA hneA

/-- Hyperbolic axis frame of `γB`. -/
abbrev hB (_ : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀) :=
  hyperbolicAxisFrame g hg γB hγB hneB

/-- Translation length of `γA`. -/
abbrev ℓA (_ : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀) :=
  hyperbolicTranslationLength g hg γA hγA hneA

/-- Translation length of `γB`. -/
abbrev ℓB (_ : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀) :=
  hyperbolicTranslationLength g hg γB hγB hneB

/-- Global cross-coordinate homeomorphism `ℝ × ℝ ≃ₜ ℍ` at the crossing `(hA, δ₀ * hB)`. -/
abbrev Φ := crossCoordsHomeo ctx.hA (δ₀ * ctx.hB) hne₀ hint₀

/-- Longitudinal `A`-coordinate in cross-coordinates. -/
abbrev sA (r ρ : ℝ) := geodesicCoordS ctx.hA (ctx.Φ (r, ρ))

/-- Longitudinal `B`-coordinate in cross-coordinates. -/
abbrev sB (r ρ : ℝ) := geodesicCoordS (δ₀ * ctx.hB) (ctx.Φ (r, ρ))

/-- Real sign `±1` encoding `ctx.posSign`. -/
def sigma : ℝ := if ctx.posSign then 1 else -1

/-- Definitional equation for `sigma`. -/
theorem sigma_def : ctx.sigma = if ctx.posSign then 1 else -1 := rfl

/-- `ctx.sigma ^ 2 = 1`. -/
@[simp] theorem sigma_sq : ctx.sigma ^ 2 = 1 := by
  rw [sigma_def]; cases ctx.posSign <;> norm_num

/-- `ctx.sigma * ctx.sigma = 1`. -/
@[simp] theorem sigma_mul_self : ctx.sigma * ctx.sigma = 1 := by
  rw [sigma_def]; cases ctx.posSign <;> norm_num

/-- `|ctx.sigma| = 1`. -/
@[simp] theorem abs_sigma : |ctx.sigma| = 1 := by
  rw [sigma_def]; cases ctx.posSign <;> norm_num

/-- `ctx.sigma ≠ 0`. -/
theorem sigma_ne_zero : ctx.sigma ≠ 0 := by
  rw [sigma_def]; cases ctx.posSign <;> norm_num

/-- Signed transverse `A`-coordinate on the left (`z.re ≤ 0`) and right (`z.re > 0`) annuli. -/
def rAnn (z : ℂ) : ℝ :=
  (if z.re ≤ 0 then ctx.sigma else -ctx.sigma) * ctx.ε * (annScale z - 1)

/-- Definitional equation for `rAnn`. -/
theorem rAnn_def (z : ℂ) :
    ctx.rAnn z = (if z.re ≤ 0 then ctx.sigma else -ctx.sigma) * ctx.ε * (annScale z - 1) := rfl

/-- Longitudinal `A`-coordinate along the unit square `rectBoundary 0 1 1` at fixed `r`. -/
def sALoop (r u v : ℝ) : ℝ :=
  if u = 1 ∧ |v| < 1 then ctx.sA r (-ctx.sigma * ctx.δ * v)
  else (1 - squareParam u v) * ctx.sA r (-ctx.sigma * ctx.δ) +
    squareParam u v * (ctx.sA r (ctx.sigma * ctx.δ) + ctx.ℓA)

/-- Definitional equation for `sALoop`. -/
theorem sALoop_def (r u v : ℝ) : ctx.sALoop r u v =
    if u = 1 ∧ |v| < 1 then ctx.sA r (-ctx.sigma * ctx.δ * v)
    else (1 - squareParam u v) * ctx.sA r (-ctx.sigma * ctx.δ) +
      squareParam u v * (ctx.sA r (ctx.sigma * ctx.δ) + ctx.ℓA) := rfl

/-- Longitudinal `B`-coordinate on the central bridge `|x| ≤ 1, |y| < 2`. -/
def sBBridge (x y : ℝ) : ℝ :=
  let ρ := -ctx.sigma * (ctx.δ / 2) * y
  (1 - (x + 1) / 2) * ctx.sB (ctx.sigma * ctx.ε) ρ +
    ((x + 1) / 2) * (ctx.sB (-ctx.sigma * ctx.ε) ρ + ctx.ℓB)

/-- Definitional equation for `sBBridge`. -/
theorem sBBridge_def (x y : ℝ) : ctx.sBBridge x y =
    (1 - (x + 1) / 2) * ctx.sB (ctx.sigma * ctx.ε) (-ctx.sigma * (ctx.δ / 2) * y) +
      ((x + 1) / 2) * (ctx.sB (-ctx.sigma * ctx.ε) (-ctx.sigma * (ctx.δ / 2) * y) + ctx.ℓB) := rfl

/-- Unified planar ribbon map `rectModelOne → HyperbolicSurface g hg` onto
`(U_A(ε) ∪ U_B(δ)) \ A`. -/
def psi (z : ℂ) : HyperbolicSurface g hg :=
  if |z.re| ≤ 1 then
    hyperbolicSurfaceProj g hg
      (geodesicCoordInv ctx.hB (ctx.sBBridge z.re z.im, -ctx.sigma * (ctx.δ / 2) * z.im))
  else
    hyperbolicSurfaceProj g hg (geodesicCoordInv ctx.hA
      (ctx.sALoop (ctx.rAnn z) ((3 - |z.re|) / annScale z) (z.im / annScale z), ctx.rAnn z))

/-- Definitional equation for `psi`. -/
theorem psi_def (z : ℂ) : ctx.psi z =
    if |z.re| ≤ 1 then
      hyperbolicSurfaceProj g hg
        (geodesicCoordInv ctx.hB (ctx.sBBridge z.re z.im, -ctx.sigma * (ctx.δ / 2) * z.im))
    else
      hyperbolicSurfaceProj g hg (geodesicCoordInv ctx.hA
        (ctx.sALoop (ctx.rAnn z) ((3 - |z.re|) / annScale z) (z.im / annScale z), ctx.rAnn z)) :=
  rfl

/-- Strict monotonicity of `t ↦ sB (σ * t, ρ)` regardless of crossing sign. -/
theorem sB_strictMono (ρ : ℝ) : StrictMono (fun t : ℝ ↦ ctx.sB (ctx.sigma * t) ρ) := by
  intro t₁ t₂ hlt
  have h := ctx.hsign
  rw [sigma_def]
  cases hpos : ctx.posSign
  · simp only [hpos, Bool.false_eq_true, ↓reduceIte] at h ⊢
    simpa only [neg_mul, one_mul] using
      strictAnti_geodesicCoordS_right_of_not_crossingSign hne₀ hint₀ h ρ (by linarith : -t₂ < -t₁)
  · simp only [hpos, ↓reduceIte] at h ⊢
    simpa only [one_mul] using
      strictMono_geodesicCoordS_right_of_crossingSign hne₀ hint₀ h ρ hlt

/-- Strict monotonicity of `u ↦ sA (r, -σ * u)` regardless of crossing sign. -/
theorem sA_strictMono (r : ℝ) : StrictMono (fun u : ℝ ↦ ctx.sA r (-ctx.sigma * u)) := by
  intro u₁ u₂ hlt
  have h := ctx.hsign
  rw [sigma_def]
  cases hpos : ctx.posSign
  · simp only [hpos, Bool.false_eq_true, ↓reduceIte] at h ⊢
    simpa only [neg_neg, one_mul] using
      strictMono_geodesicCoordS_left_of_not_crossingSign hne₀ hint₀ h r hlt
  · simp only [hpos, ↓reduceIte] at h ⊢
    simpa only [neg_mul, one_mul] using
      strictAnti_geodesicCoordS_left_of_crossingSign hne₀ hint₀ h r (by linarith : -u₂ < -u₁)

/-- Injectivity of projection inside the embedded `2ε`-collar of `A`. -/
theorem eq_of_proj_collarA {z₁ z₂ : ℍ} (h1 : |geodesicCoordR ctx.hA z₁| < 2 * ctx.ε)
    (h2 : |geodesicCoordR ctx.hA z₂| < 2 * ctx.ε)
    (hp : hyperbolicSurfaceProj g hg z₁ = hyperbolicSurfaceProj g hg z₂) :
    geodesicCoordR ctx.hA z₁ = geodesicCoordR ctx.hA z₂ ∧
      ∃ n : ℤ, geodesicCoordS ctx.hA z₁ = geodesicCoordS ctx.hA z₂ + (n : ℝ) * ctx.ℓA := by
  have hm1 : annularCoverQuot hg γA hγA hneA z₁ ∈ (annularCoverHomeo hg γA hγA hneA) ⁻¹'
      (Set.univ ×ˢ Set.Ioo (-(2 * ctx.ε)) (2 * ctx.ε)) :=
    ⟨trivial, by rw [annularCoverHomeo_apply_geodesicCoord]; exact abs_lt.mp h1⟩
  have hm2 : annularCoverQuot hg γA hγA hneA z₂ ∈ (annularCoverHomeo hg γA hγA hneA) ⁻¹'
      (Set.univ ×ˢ Set.Ioo (-(2 * ctx.ε)) (2 * ctx.ε)) :=
    ⟨trivial, by rw [annularCoverHomeo_apply_geodesicCoord]; exact abs_lt.mp h2⟩
  have he := congrArg (annularCoverHomeo hg γA hγA hneA)
    (congrArg Subtype.val (ctx.hembA.injective (a₁ := ⟨_, hm1⟩) (a₂ := ⟨_, hm2⟩) hp))
  rw [annularCoverHomeo_apply_geodesicCoord, annularCoverHomeo_apply_geodesicCoord] at he
  refine ⟨congrArg Prod.snd he, ?_⟩
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp (congrArg Prod.fst he)
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hℓ : ctx.ℓA ≠ 0 := (hyperbolicTranslationLength_pos g hg γA hγA hneA).ne'
  refine ⟨n, ?_⟩
  have hdiv : geodesicCoordS ctx.hA z₁ / ctx.ℓA = geodesicCoordS ctx.hA z₂ / ctx.ℓA + n :=
    mul_left_cancel₀ h2pi (show 2 * Real.pi * (geodesicCoordS ctx.hA z₁ / ctx.ℓA) =
      2 * Real.pi * (geodesicCoordS ctx.hA z₂ / ctx.ℓA + n) by linarith)
  field_simp [hℓ] at hdiv
  linarith

/-- Injectivity of projection inside the embedded `2δ`-collar of `B`. -/
theorem eq_of_proj_collarB {w₁ w₂ : ℍ} (h1 : |geodesicCoordR ctx.hB w₁| < 2 * ctx.δ)
    (h2 : |geodesicCoordR ctx.hB w₂| < 2 * ctx.δ)
    (hp : hyperbolicSurfaceProj g hg w₁ = hyperbolicSurfaceProj g hg w₂) :
    geodesicCoordR ctx.hB w₁ = geodesicCoordR ctx.hB w₂ ∧
      ∃ n : ℤ, geodesicCoordS ctx.hB w₁ = geodesicCoordS ctx.hB w₂ + (n : ℝ) * ctx.ℓB := by
  have hm1 : annularCoverQuot hg γB hγB hneB w₁ ∈ (annularCoverHomeo hg γB hγB hneB) ⁻¹'
      (Set.univ ×ˢ Set.Ioo (-(2 * ctx.δ)) (2 * ctx.δ)) :=
    ⟨trivial, by rw [annularCoverHomeo_apply_geodesicCoord]; exact abs_lt.mp h1⟩
  have hm2 : annularCoverQuot hg γB hγB hneB w₂ ∈ (annularCoverHomeo hg γB hγB hneB) ⁻¹'
      (Set.univ ×ˢ Set.Ioo (-(2 * ctx.δ)) (2 * ctx.δ)) :=
    ⟨trivial, by rw [annularCoverHomeo_apply_geodesicCoord]; exact abs_lt.mp h2⟩
  have he := congrArg (annularCoverHomeo hg γB hγB hneB)
    (congrArg Subtype.val (ctx.hembB.injective (a₁ := ⟨_, hm1⟩) (a₂ := ⟨_, hm2⟩) hp))
  rw [annularCoverHomeo_apply_geodesicCoord, annularCoverHomeo_apply_geodesicCoord] at he
  refine ⟨congrArg Prod.snd he, ?_⟩
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp (congrArg Prod.fst he)
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hℓ : ctx.ℓB ≠ 0 := (hyperbolicTranslationLength_pos g hg γB hγB hneB).ne'
  refine ⟨n, ?_⟩
  have hdiv : geodesicCoordS ctx.hB w₁ / ctx.ℓB = geodesicCoordS ctx.hB w₂ / ctx.ℓB + n :=
    mul_left_cancel₀ h2pi (show 2 * Real.pi * (geodesicCoordS ctx.hB w₁ / ctx.ℓB) =
      2 * Real.pi * (geodesicCoordS ctx.hB w₂ / ctx.ℓB + n) by linarith)
  field_simp [hℓ] at hdiv
  linarith

/-- Rewriting `geodesicCoordInv hA (sA r ρ, r)` as `Φ (r, ρ)`. -/
theorem coordInv_A (r ρ : ℝ) : geodesicCoordInv ctx.hA (ctx.sA r ρ, r) = ctx.Φ (r, ρ) := by
  apply (geodesicCoordsHomeo ctx.hA).injective
  refine Prod.ext ?_ ?_
  · change geodesicCoordS ctx.hA _ = ctx.sA r ρ
    exact geodesicCoordS_geodesicCoordInv ctx.hA _
  · change geodesicCoordR ctx.hA _ = geodesicCoordR ctx.hA (ctx.Φ (r, ρ))
    rw [geodesicCoordR_geodesicCoordInv, geodesicCoordR_crossCoordsHomeo_left]

/-- Rewriting `δ₀ • geodesicCoordInv hB (sB r ρ, ρ)` as `Φ (r, ρ)`. -/
theorem smul_coordInv_B (r ρ : ℝ) :
    δ₀ • geodesicCoordInv ctx.hB (ctx.sB r ρ, ρ) = ctx.Φ (r, ρ) := by
  apply (geodesicCoordsHomeo (δ₀ * ctx.hB)).injective
  refine Prod.ext ?_ ?_
  · change geodesicCoordS (δ₀ * ctx.hB) _ = ctx.sB r ρ
    rw [geodesicCoordS_mul_smul, geodesicCoordS_geodesicCoordInv]
  · change geodesicCoordR (δ₀ * ctx.hB) _ = geodesicCoordR (δ₀ * ctx.hB) (ctx.Φ (r, ρ))
    rw [geodesicCoordR_mul_smul, geodesicCoordR_geodesicCoordInv,
      geodesicCoordR_crossCoordsHomeo_right]

/-- Strict separation `sA r (-σ * δ) < sA r (σ * δ) + ℓA` on the `2ε`-collar. -/
theorem sA_span_lt {r : ℝ} (hr : |r| ≤ 2 * ctx.ε) :
    ctx.sA r (-ctx.sigma * ctx.δ) < ctx.sA r (ctx.sigma * ctx.δ) + ctx.ℓA := by
  have hδ1 : |-ctx.sigma * ctx.δ| ≤ 2 * ctx.δ := by
    rw [abs_mul, abs_neg, ctx.abs_sigma, one_mul, abs_of_pos ctx.hδ]; linarith [ctx.hδ]
  have hδ2 : |ctx.sigma * ctx.δ| ≤ 2 * ctx.δ := by
    rw [abs_mul, ctx.abs_sigma, one_mul, abs_of_pos ctx.hδ]; linarith [ctx.hδ]
  have h1 := abs_lt.mp (ctx.hosc (r, -ctx.sigma * ctx.δ) hr hδ1).1
  have h2 := abs_lt.mp (ctx.hosc (r, ctx.sigma * ctx.δ) hr hδ2).1
  linarith [hyperbolicTranslationLength_pos g hg γA hγA hneA]

/-- Strict separation `sB (σ * ε, ρ) < sB (-σ * ε, ρ) + ℓB` on the `2δ`-collar. -/
theorem sB_bridge_nonempty {ρ : ℝ} (hρ : |ρ| ≤ 2 * ctx.δ) :
    ctx.sB (ctx.sigma * ctx.ε) ρ < ctx.sB (-ctx.sigma * ctx.ε) ρ + ctx.ℓB := by
  have hε1 : |ctx.sigma * ctx.ε| ≤ 2 * ctx.ε := by
    rw [abs_mul, ctx.abs_sigma, one_mul, abs_of_pos ctx.hε]; linarith [ctx.hε]
  have hε2 : |-ctx.sigma * ctx.ε| ≤ 2 * ctx.ε := by
    rw [abs_mul, abs_neg, ctx.abs_sigma, one_mul, abs_of_pos ctx.hε]; linarith [ctx.hε]
  have h1 := abs_lt.mp (ctx.hosc (ctx.sigma * ctx.ε, ρ) hε1 hρ).2
  have h2 := abs_lt.mp (ctx.hosc (-ctx.sigma * ctx.ε, ρ) hε2 hρ).2
  linarith [hyperbolicTranslationLength_pos g hg γB hγB hneB]

/-- Every open bridge point in the `2ε`-collar of `A` satisfies `ε < |geodesicCoordR hA z|`. -/
theorem bridge_strict_collarA {s ρ : ℝ} (hρ : |ρ| < ctx.δ)
    (hs : ctx.sB (ctx.sigma * ctx.ε) ρ < s ∧ s < ctx.sB (-ctx.sigma * ctx.ε) ρ + ctx.ℓB)
    {z : ℍ} (hzA : |geodesicCoordR ctx.hA z| < 2 * ctx.ε)
    (hp : hyperbolicSurfaceProj g hg (geodesicCoordInv ctx.hB (s, ρ)) =
      hyperbolicSurfaceProj g hg z) :
    ctx.ε < |geodesicCoordR ctx.hA z| := by
  have hmem : hyperbolicSurfaceProj g hg z ∈
      geodesicCollarSet hg hγA hneA (2 * ctx.ε) ∩ geodesicCollarSet hg hγB hneB (2 * ctx.δ) :=
    ⟨⟨z, hzA, rfl⟩, ⟨geodesicCoordInv ctx.hB (s, ρ), by
      change |geodesicCoordR ctx.hB _| < 2 * ctx.δ
      rw [geodesicCoordR_geodesicCoordInv]
      linarith [ctx.hδ], hp⟩⟩
  rw [ctx.hinter] at hmem
  obtain ⟨_, ⟨p, hp_box, rfl⟩, hpeq⟩ := hmem
  have hr_eq := (ctx.eq_of_proj_collarA hzA (by
    rw [geodesicCoordR_crossCoordsHomeo_left]; exact abs_lt.mpr hp_box.1) hpeq.symm).1
  rw [geodesicCoordR_crossCoordsHomeo_left] at hr_eq
  have hpB : hyperbolicSurfaceProj g hg (geodesicCoordInv ctx.hB (s, ρ)) =
      hyperbolicSurfaceProj g hg (geodesicCoordInv ctx.hB (ctx.sB p.1 p.2, p.2)) := by
    rw [hp, ← hpeq, ← ctx.smul_coordInv_B p.1 p.2]
    exact hyperbolicSurfaceProj_smul g hg ⟨δ₀, ctx.hδ₀⟩ _
  obtain ⟨hρ_eq, n, hn⟩ := ctx.eq_of_proj_collarB
    (by rw [geodesicCoordR_geodesicCoordInv]; linarith [ctx.hδ])
    (by rw [geodesicCoordR_geodesicCoordInv]; exact abs_lt.mpr hp_box.2) hpB
  rw [geodesicCoordR_geodesicCoordInv, geodesicCoordR_geodesicCoordInv] at hρ_eq
  rw [geodesicCoordS_geodesicCoordInv, geodesicCoordS_geodesicCoordInv, ← hρ_eq] at hn
  have hρ_le : |ρ| ≤ 2 * ctx.δ := by linarith [ctx.hδ]
  have hε1 : |ctx.sigma * ctx.ε| ≤ 2 * ctx.ε := by
    rw [abs_mul, ctx.abs_sigma, one_mul, abs_of_pos ctx.hε]; linarith [ctx.hε]
  have hε2 : |-ctx.sigma * ctx.ε| ≤ 2 * ctx.ε := by
    rw [abs_mul, abs_neg, ctx.abs_sigma, one_mul, abs_of_pos ctx.hε]; linarith [ctx.hε]
  have hosc_p := abs_lt.mp (ctx.hosc (p.1, ρ) (abs_lt.mpr hp_box.1).le hρ_le).2
  have hosc_1 := abs_lt.mp (ctx.hosc (ctx.sigma * ctx.ε, ρ) hε1 hρ_le).2
  have hosc_2 := abs_lt.mp (ctx.hosc (-ctx.sigma * ctx.ε, ρ) hε2 hρ_le).2
  have hℓB := hyperbolicTranslationLength_pos g hg γB hγB hneB
  have hn_lo : (-1 : ℤ) < n := by
    have : ((-1 : ℤ) : ℝ) * ctx.ℓB < (n : ℝ) * ctx.ℓB := by push_cast; linarith
    exact_mod_cast lt_of_mul_lt_mul_right this hℓB.le
  have hn_hi : n < 2 := by
    have : (n : ℝ) * ctx.ℓB < ((2 : ℤ) : ℝ) * ctx.ℓB := by push_cast; linarith
    exact_mod_cast lt_of_mul_lt_mul_right this hℓB.le
  have hn_cases : n = 0 ∨ n = 1 := by omega
  have hp1_eq : p.1 = ctx.sigma * (ctx.sigma * p.1) := by
    rw [← mul_assoc, ctx.sigma_mul_self, one_mul]
  rw [hr_eq]
  rcases hn_cases with rfl | rfl
  · simp only [Int.cast_zero, zero_mul, add_zero] at hn
    have hgt : ctx.ε < ctx.sigma * p.1 :=
      (ctx.sB_strictMono ρ).lt_iff_lt.mp (by rw [← hp1_eq]; linarith)
    calc ctx.ε < |ctx.sigma * p.1| := lt_of_lt_of_le hgt (le_abs_self _)
      _ = |p.1| := by rw [abs_mul, ctx.abs_sigma, one_mul]
  · simp only [Int.cast_one, one_mul] at hn
    have hlt : ctx.sigma * p.1 < -ctx.ε :=
      (ctx.sB_strictMono ρ).lt_iff_lt.mp (by
        rw [← hp1_eq, show ctx.sigma * -ctx.ε = -ctx.sigma * ctx.ε by ring]; linarith)
    calc ctx.ε < |ctx.sigma * p.1| := by rw [abs_of_neg (by linarith [ctx.hε])]; linarith
      _ = |p.1| := by rw [abs_mul, ctx.abs_sigma, one_mul]

/-- Bijectivity of `sALoop r` from the unit square `rectBoundary 0 1 1` onto
`(sA r (σ * δ), sA r (σ * δ) + ℓA]`. -/
theorem sALoop_bijective {r : ℝ} (hr : |r| ≤ 2 * ctx.ε) :
    (∀ z ∈ rectBoundary 0 1 1,
      ctx.sA r (ctx.sigma * ctx.δ) < ctx.sALoop r z.re z.im ∧
        ctx.sALoop r z.re z.im ≤ ctx.sA r (ctx.sigma * ctx.δ) + ctx.ℓA) ∧
    Set.InjOn (fun z : ℂ ↦ ctx.sALoop r z.re z.im) (rectBoundary 0 1 1) ∧
    (∀ s ∈ Ioc (ctx.sA r (ctx.sigma * ctx.δ)) (ctx.sA r (ctx.sigma * ctx.δ) + ctx.ℓA),
      ∃ z ∈ rectBoundary 0 1 1, ctx.sALoop r z.re z.im = s) := by
  have hmono := ctx.sA_strictMono r
  have hspan := ctx.sA_span_lt hr
  have hmid : ctx.sA r (ctx.sigma * ctx.δ) < ctx.sA r (-ctx.sigma * ctx.δ) := by
    have h1 := hmono (by linarith [ctx.hδ] : -ctx.δ < ctx.δ)
    simpa only [mul_neg, neg_mul, neg_neg] using h1
  have hbd_norm : ∀ {z : ℂ}, z ∈ rectBoundary 0 1 1 → max |z.re| |z.im| = 1 := fun hz ↦ by
    have h := mem_rectBoundary_one.mp hz
    simpa only [zero_re, zero_im, sub_zero, div_one] using h
  have hsq_mem : ∀ {u v : ℝ}, max |u| |v| = 1 → ¬ (u = 1 ∧ |v| < 1) →
      squareParam u v ∈ Icc (0 : ℝ) 1 ∧
        (u = 1 ∧ v = 1 ↔ squareParam u v = 0) ∧ (u = 1 ∧ v = -1 ↔ squareParam u v = 1) := by
    intro u v hm hnot
    have hu := abs_le.mp ((le_max_left _ _).trans hm.le)
    have hv := abs_le.mp ((le_max_right _ _).trans hm.le)
    have hcase : v = 1 ∨ u = -1 ∨ v = -1 := by
      rcases max_eq_iff.mp hm with ⟨h1, _⟩ | ⟨h2, _⟩
      · rcases eq_or_eq_neg_of_abs_eq h1 with rfl | rfl
        · have hv1 : |v| = 1 := le_antisymm ((le_max_right _ _).trans hm.le)
            (not_lt.mp fun hlt ↦ hnot ⟨rfl, hlt⟩)
          rcases eq_or_eq_neg_of_abs_eq hv1 with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
      · rcases eq_or_eq_neg_of_abs_eq h2 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
    rw [squareParam_def]
    split_ifs with hv0
    · refine ⟨⟨by rcases hcase with rfl | rfl | rfl <;> linarith,
          by rcases hcase with rfl | rfl | rfl <;> linarith⟩,
        ⟨fun ⟨h1, h2⟩ ↦ by rw [h1, h2]; norm_num,
          fun h0 ↦ by rcases hcase with rfl | rfl | rfl <;> exact ⟨by linarith, by linarith⟩⟩,
        ⟨fun ⟨_, h2⟩ ↦ by linarith,
          fun h1 ↦ by rcases hcase with rfl | rfl | rfl <;> linarith⟩⟩
    · refine ⟨⟨by rcases hcase with rfl | rfl | rfl <;> linarith,
          by rcases hcase with rfl | rfl | rfl <;> linarith⟩,
        ⟨fun ⟨_, h2⟩ ↦ by linarith,
          fun h0 ↦ by rcases hcase with rfl | rfl | rfl <;> linarith⟩,
        ⟨fun ⟨h1, h2⟩ ↦ by rw [h1, h2]; norm_num,
          fun h1 ↦ by rcases hcase with rfl | rfl | rfl <;> exact ⟨by linarith, by linarith⟩⟩⟩
  have hsq_inj : ∀ {u₁ v₁ u₂ v₂ : ℝ}, max |u₁| |v₁| = 1 → max |u₂| |v₂| = 1 →
      ¬ (u₁ = 1 ∧ |v₁| < 1) → ¬ (u₂ = 1 ∧ |v₂| < 1) →
      squareParam u₁ v₁ = squareParam u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ v₁ u₂ v₂ hm1 hm2 hn1 hn2 heq
    have hc : ∀ {u v : ℝ}, max |u| |v| = 1 → ¬ (u = 1 ∧ |v| < 1) →
        (v = 1 ∧ -1 ≤ u ∧ u ≤ 1) ∨ (u = -1 ∧ -1 ≤ v ∧ v ≤ 1) ∨ (v = -1 ∧ -1 ≤ u ∧ u ≤ 1) := by
      intro u v hm hn
      have hu := abs_le.mp ((le_max_left _ _).trans hm.le)
      have hv := abs_le.mp ((le_max_right _ _).trans hm.le)
      rcases max_eq_iff.mp hm with ⟨h1, _⟩ | ⟨h2, _⟩
      · rcases eq_or_eq_neg_of_abs_eq h1 with rfl | rfl
        · have hv1 : |v| = 1 := le_antisymm ((le_max_right _ _).trans hm.le)
            (not_lt.mp fun hlt ↦ hn ⟨rfl, hlt⟩)
          rcases eq_or_eq_neg_of_abs_eq hv1 with rfl | rfl
          · exact Or.inl ⟨rfl, hu⟩
          · exact Or.inr (Or.inr ⟨rfl, hu⟩)
        · exact Or.inr (Or.inl ⟨rfl, hv⟩)
      · rcases eq_or_eq_neg_of_abs_eq h2 with rfl | rfl
        · exact Or.inl ⟨rfl, hu⟩
        · exact Or.inr (Or.inr ⟨rfl, hu⟩)
    rw [squareParam_def, squareParam_def] at heq
    rcases hc hm1 hn1 with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;>
      rcases hc hm2 hn2 with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;>
      split_ifs at heq <;> exact ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hm := hbd_norm hz
    rw [sALoop_def]
    split_ifs with h1
    · have hv := abs_lt.mp h1.2
      have hlo := hmono (by nlinarith [ctx.hδ] : -ctx.δ < ctx.δ * z.im)
      have hhi := hmono (by nlinarith [ctx.hδ] : ctx.δ * z.im < ctx.δ)
      have hlo' : ctx.sA r (ctx.sigma * ctx.δ) < ctx.sA r (-ctx.sigma * ctx.δ * z.im) := by
        simpa only [mul_neg, neg_mul, neg_neg, mul_assoc] using hlo
      have hhi' : ctx.sA r (-ctx.sigma * ctx.δ * z.im) < ctx.sA r (-ctx.sigma * ctx.δ) := by
        simpa only [mul_assoc] using hhi
      exact ⟨hlo', by linarith⟩
    · have ht := (hsq_mem hm h1).1
      exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    have hm1 := hbd_norm hz₁
    have hm2 := hbd_norm hz₂
    dsimp only at heq
    rw [sALoop_def, sALoop_def] at heq
    split_ifs at heq with h1 h2 h2
    · have hv_eq : ctx.δ * z₁.im = ctx.δ * z₂.im :=
        hmono.injective (by simpa only [mul_assoc] using heq)
      exact Complex.ext (h1.1.trans h2.1.symm) (mul_left_cancel₀ ctx.hδ.ne' hv_eq)
    · exfalso
      have hv1 := abs_lt.mp h1.2
      have hhi : ctx.sA r (-ctx.sigma * ctx.δ * z₁.im) < ctx.sA r (-ctx.sigma * ctx.δ) := by
        simpa only [mul_assoc] using hmono (by nlinarith [ctx.hδ] : ctx.δ * z₁.im < ctx.δ)
      have ht2 := (hsq_mem hm2 h2).1
      nlinarith [ht2.1, ht2.2]
    · exfalso
      have hv2 := abs_lt.mp h2.2
      have hhi : ctx.sA r (-ctx.sigma * ctx.δ * z₂.im) < ctx.sA r (-ctx.sigma * ctx.δ) := by
        simpa only [mul_assoc] using hmono (by nlinarith [ctx.hδ] : ctx.δ * z₂.im < ctx.δ)
      have ht1 := (hsq_mem hm1 h1).1
      nlinarith [ht1.1, ht1.2]
    · obtain ⟨hu, hv⟩ := hsq_inj hm1 hm2 h1 h2 (by nlinarith)
      exact Complex.ext hu hv
  · intro s hs
    by_cases h1 : s < ctx.sA r (-ctx.sigma * ctx.δ)
    · let gA : ℝ → ℝ := fun v ↦ ctx.sA r (-ctx.sigma * ctx.δ * v)
      have hcont : Continuous gA :=
        ((continuous_fst.comp (geodesicCoordsHomeo ctx.hA).continuous).comp ctx.Φ.continuous).comp
          (continuous_const.prodMk (continuous_const.mul continuous_id))
      have hmem : s ∈ Icc (gA (-1)) (gA 1) :=
        ⟨by
            dsimp only [gA]
            rw [show -ctx.sigma * ctx.δ * -1 = ctx.sigma * ctx.δ by ring]
            exact hs.1.le,
         by dsimp only [gA]; rw [mul_one]; exact h1.le⟩
      obtain ⟨v, hv, hsv⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
        hcont.continuousOn hmem
      have hv_lt : |v| < 1 := abs_lt.mpr
        ⟨lt_of_le_of_ne hv.1 fun h ↦ by
            dsimp only [gA] at hsv
            rw [← h, show -ctx.sigma * ctx.δ * -1 = ctx.sigma * ctx.δ by ring] at hsv
            linarith [hs.1],
         lt_of_le_of_ne hv.2 fun h ↦ by
            dsimp only [gA] at hsv; rw [h, mul_one] at hsv; linarith⟩
      refine ⟨⟨1, v⟩, ?_, ?_⟩
      · rw [mem_rectBoundary_one]; simp only [zero_re, zero_im, sub_zero, div_one, abs_one]
        exact max_eq_left hv_lt.le
      · rw [sALoop_def, ite_eq_left ⟨rfl, hv_lt⟩]; exact hsv
    · push Not at h1
      set a := ctx.sA r (-ctx.sigma * ctx.δ)
      set b := ctx.sA r (ctx.sigma * ctx.δ) + ctx.ℓA
      let t := (s - a) / (b - a)
      have hba : 0 < b - a := sub_pos.mpr hspan
      have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) hba.le,
        (div_le_one hba).mpr (by linarith [hs.2])⟩
      have hhit : ∃ z ∈ rectBoundary 0 1 1,
          ¬ (z.re = 1 ∧ |z.im| < 1) ∧ squareParam z.re z.im = t := by
        by_cases ha : t ≤ 1 / 3
        · refine ⟨⟨1 - 6 * t, 1⟩, ?_, fun h ↦ by simp at h,
            by rw [squareParam_def, ite_eq_left (by norm_num)]; ring⟩
          rw [mem_rectBoundary_one]; simp only [zero_re, zero_im, sub_zero, div_one, abs_one]
          exact max_eq_right (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.1]⟩)
        · by_cases hb : t ≤ 2 / 3
          · refine ⟨⟨-1, 3 - 6 * t⟩, ?_, fun h ↦ by norm_num at h,
              by rw [squareParam_def]; split_ifs <;> ring⟩
            rw [mem_rectBoundary_one]
            simp only [zero_re, zero_im, sub_zero, div_one, abs_neg, abs_one]
            exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
          · refine ⟨⟨6 * t - 5, -1⟩, ?_, fun h ↦ by simp at h,
              by rw [squareParam_def, ite_eq_right (by norm_num)]; ring⟩
            rw [mem_rectBoundary_one]
            simp only [zero_re, zero_im, sub_zero, div_one, abs_neg, abs_one]
            exact max_eq_right (abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.2]⟩)
      obtain ⟨z, hz, hnot, hsq⟩ := hhit
      refine ⟨z, hz, ?_⟩
      rw [sALoop_def, ite_eq_right hnot, hsq]
      change (1 - (s - a) / (b - a)) * a + ((s - a) / (b - a)) * b = s
      field_simp [hba.ne']
      ring

/-- On the closed left and right annuli (`1 ≤ |z.re|`) inside `rectModelOne`, `psi z` equals the
annular formula (including on both vertical seams `z.re = ±1`). -/
theorem psi_eq_ann_of_abs_re_ge_one {z : ℂ} (hz : z ∈ rectModelOne) (hre : 1 ≤ |z.re|) :
    ctx.psi z = hyperbolicSurfaceProj g hg (geodesicCoordInv ctx.hA
      (ctx.sALoop (ctx.rAnn z) ((3 - |z.re|) / annScale z) (z.im / annScale z), ctx.rAnn z)) := by
  rw [psi_def]
  by_cases hle : |z.re| ≤ 1
  · rw [ite_eq_left hle]
    have heq1 : |z.re| = 1 := le_antisymm hle hre
    have hsc : annScale z = 2 := annScale_eq_two_of_abs_re_eq_one hz heq1
    have h0 := mem_rectOpen_one.mp hz.1
    simp only [zero_re, zero_im, sub_zero] at h0
    have hv : |z.im / 2| < 1 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [h0.2]
    have hu : (3 - |z.re|) / annScale z = 1 := by rw [heq1, hsc]; norm_num
    rw [hu, hsc, sALoop_def, ite_eq_left ⟨rfl, hv⟩, sBBridge_def, rAnn_def, hsc]
    rcases eq_or_eq_neg_of_abs_eq heq1 with h1 | h1
    · rw [h1, ite_eq_right (by norm_num)]
      have hlin : (1 + (1 : ℝ)) / 2 = 1 := by norm_num
      rw [hlin, sub_self, zero_mul, zero_add, one_mul,
        show -ctx.sigma * ctx.ε * (2 - 1) = -ctx.sigma * ctx.ε by ring,
        show -ctx.sigma * ctx.δ * (z.im / 2) = -ctx.sigma * (ctx.δ / 2) * z.im by ring]
      have hadd : ctx.sB (-ctx.sigma * ctx.ε) (-ctx.sigma * (ctx.δ / 2) * z.im) + ctx.ℓB =
          ctx.sB (-ctx.sigma * ctx.ε) (-ctx.sigma * (ctx.δ / 2) * z.im) +
            ((1 : ℤ) : ℝ) * ctx.ℓB := by simp
      rw [hadd, geodesicCoordInv_add_zpow_one hg hγB hneB 1, zpow_one]
      change hyperbolicSurfaceProj g hg ((⟨γB, hγB⟩ : hyperbolicSurfaceGroup g hg) • _) = _
      rw [hyperbolicSurfaceProj_smul g hg ⟨γB, hγB⟩,
        ← hyperbolicSurfaceProj_smul g hg ⟨δ₀, ctx.hδ₀⟩]
      change hyperbolicSurfaceProj g hg (δ₀ • _) = _
      rw [ctx.smul_coordInv_B, ctx.coordInv_A]
    · rw [h1, ite_eq_left (by norm_num)]
      have hlin : (-1 + (1 : ℝ)) / 2 = 0 := by norm_num
      rw [hlin, sub_zero, one_mul, zero_mul, add_zero,
        show ctx.sigma * ctx.ε * (2 - 1) = ctx.sigma * ctx.ε by ring,
        show -ctx.sigma * ctx.δ * (z.im / 2) = -ctx.sigma * (ctx.δ / 2) * z.im by ring,
        ← hyperbolicSurfaceProj_smul g hg ⟨δ₀, ctx.hδ₀⟩]
      change hyperbolicSurfaceProj g hg (δ₀ • _) = _
      rw [ctx.smul_coordInv_B, ctx.coordInv_A]
  · rw [ite_eq_right hle]

/-- Continuity of `ctx.psi` on `rectModelOne`. -/
theorem continuousOn_psi : ContinuousOn ctx.psi rectModelOne := by
  let S : Set ℂ := rectBoundary 0 1 1
  have hS_cont : ContinuousOn (fun p : ℝ × ℂ ↦
      Circle.exp (2 * Real.pi * (ctx.sALoop p.1 p.2.re p.2.im / ctx.ℓA))) (Set.univ ×ˢ S) := by
    have hℓA : ctx.ℓA ≠ 0 := (hyperbolicTranslationLength_pos g hg γA hγA hneA).ne'
    have hcsA : Continuous (fun p : ℝ × ℝ ↦ ctx.sA p.1 p.2) :=
      (continuous_fst.comp (geodesicCoordsHomeo ctx.hA).continuous).comp ctx.Φ.continuous
    let fSeam : ℝ × ℂ → Circle := fun p ↦
      Circle.exp (2 * Real.pi * (ctx.sA p.1 (-ctx.sigma * ctx.δ * p.2.im) / ctx.ℓA))
    let fArc : ℝ × ℂ → Circle := fun p ↦
      Circle.exp (2 * Real.pi *
        (((1 - squareParam p.2.re p.2.im) * ctx.sA p.1 (-ctx.sigma * ctx.δ) +
          squareParam p.2.re p.2.im * (ctx.sA p.1 (ctx.sigma * ctx.δ) + ctx.ℓA)) / ctx.ℓA))
    have hfSeam_c : Continuous fSeam :=
      Circle.exp.continuous.comp (continuous_const.mul
        ((hcsA.comp (continuous_fst.prodMk
          (continuous_const.mul (Complex.continuous_im.comp continuous_snd)))).div_const _))
    let A1 : Set (ℝ × ℂ) := {p | p.2.re = 1}
    let A2 : Set (ℝ × ℂ) := {p | p.2.im = 1 ∨ p.2.re = -1 ∨ p.2.im = -1}
    have hA1_cl : IsClosed A1 :=
      isClosed_eq (Complex.continuous_re.comp continuous_snd) continuous_const
    have hA2_cl : IsClosed A2 :=
      (isClosed_eq (Complex.continuous_im.comp continuous_snd) continuous_const).union
        ((isClosed_eq (Complex.continuous_re.comp continuous_snd) continuous_const).union
          (isClosed_eq (Complex.continuous_im.comp continuous_snd) continuous_const))
    have hcov : Set.univ ×ˢ S ⊆ A1 ∪ A2 := fun p hp ↦ by
      have hm := mem_rectBoundary_one.mp hp.2
      simp only [zero_re, zero_im, sub_zero, div_one] at hm
      rcases max_eq_iff.mp hm with ⟨h1, _⟩ | ⟨h2, _⟩
      · rcases eq_or_eq_neg_of_abs_eq h1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases eq_or_eq_neg_of_abs_eq h2 with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))
    have hsq_c : ContinuousOn (fun p : ℝ × ℂ ↦ squareParam p.2.re p.2.im)
        ((Set.univ ×ˢ S) ∩ A2) := by
      refine continuousOn_of_closed_cover_one
        (isClosed_le continuous_const (Complex.continuous_im.comp continuous_snd))
        (isClosed_le (Complex.continuous_im.comp continuous_snd) continuous_const)
        (fun p _ ↦ le_total 0 p.2.im) ?_ ?_
      · refine (((continuous_const (y := (2 : ℝ)).sub
          (Complex.continuous_re.comp continuous_snd)).sub
          (Complex.continuous_im.comp continuous_snd)).div_const 6).continuousOn.congr fun p hp ↦ ?_
        have h0 : 0 ≤ p.2.im := hp.2
        rw [squareParam_def, ite_eq_left h0]; rfl
      · refine (((continuous_const (y := (4 : ℝ)).add
          (Complex.continuous_re.comp continuous_snd)).sub
          (Complex.continuous_im.comp continuous_snd)).div_const 6).continuousOn.congr fun p hp ↦ ?_
        rw [squareParam_def]
        split_ifs with hv0
        · have hv : p.2.im = 0 := le_antisymm hp.2 hv0
          have hu : p.2.re = -1 := by
            rcases hp.1.2 with h | h | h
            · linarith
            · exact h
            · linarith
          change (2 - p.2.re - p.2.im) / 6 = (4 + p.2.re - p.2.im) / 6
          rw [hv, hu]; ring
        · rfl
    have hfArc_c : ContinuousOn fArc ((Set.univ ×ˢ S) ∩ A2) :=
      Circle.exp.continuous.comp_continuousOn (continuousOn_const.mul
        (((((continuousOn_const.sub hsq_c).mul
            (hcsA.comp (continuous_fst.prodMk continuous_const)).continuousOn).add
          (hsq_c.mul ((hcsA.comp (continuous_fst.prodMk continuous_const)).add
            continuous_const).continuousOn))).div_const _))
    refine continuousOn_of_closed_cover_one hA1_cl hA2_cl hcov ?_ ?_
    · refine hfSeam_c.continuousOn.congr fun p hp ↦ ?_
      dsimp only [fSeam]
      rw [sALoop_def]
      split_ifs with h1
      · rfl
      · have hm := mem_rectBoundary_one.mp hp.1.2
        simp only [zero_re, zero_im, sub_zero, div_one] at hm
        have hv1 : |p.2.im| = 1 := le_antisymm ((le_max_right _ _).trans hm.le)
          (not_lt.mp fun hlt ↦ h1 ⟨hp.2, hlt⟩)
        rcases eq_or_eq_neg_of_abs_eq hv1 with hv | hv
        · rw [hp.2, hv, squareParam_def, ite_eq_left (by norm_num)]
          norm_num
        · rw [hp.2, hv, squareParam_def, ite_eq_right (by norm_num)]
          have hsq1 : (4 + (1 : ℝ) - -1) / 6 = 1 := by norm_num
          rw [hsq1, sub_self, zero_mul, zero_add, one_mul, mul_neg, mul_one, neg_mul, neg_neg,
            add_div, div_self hℓA, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
    · refine hfArc_c.congr fun p hp ↦ ?_
      dsimp only [fArc]
      rw [sALoop_def]
      have hnot : ¬ (p.2.re = 1 ∧ |p.2.im| < 1) := by
        rintro ⟨hu, hv⟩
        rcases hp.2 with h | h | h
        · rw [h, abs_one] at hv; exact lt_irrefl 1 hv
        · linarith
        · rw [h, abs_neg, abs_one] at hv; exact lt_irrefl 1 hv
      rw [ite_eq_right hnot]
  have hann_cont : ∀ {C : Set ℂ}, C ⊆ {z : ℂ | 1 ≤ |z.re|} →
      ContinuousOn ctx.rAnn (rectModelOne ∩ C) →
      ContinuousOn ctx.psi (rectModelOne ∩ C) := fun {C} hC hr_cont ↦ by
    have hne_sc : ∀ z ∈ rectModelOne ∩ C, annScale z ≠ 0 :=
      fun z hz ↦ (lt_trans zero_lt_one (annScale_gt_one_of_mem hz.1)).ne'
    have hmap : ContinuousOn (fun z : ℂ ↦
        (ctx.rAnn z, (⟨(3 - |z.re|) / annScale z, z.im / annScale z⟩ : ℂ))) (rectModelOne ∩ C) :=
      hr_cont.prodMk (Complex.equivRealProdCLM.toHomeomorph.symm.continuous.comp_continuousOn
        ((((continuous_const.sub (continuous_abs.comp Complex.continuous_re)).continuousOn.div
          continuous_annScale.continuousOn hne_sc)).prodMk
          (Complex.continuous_im.continuousOn.div continuous_annScale.continuousOn hne_sc)))
    have htoS : MapsTo (fun z : ℂ ↦
        (ctx.rAnn z, (⟨(3 - |z.re|) / annScale z, z.im / annScale z⟩ : ℂ)))
        (rectModelOne ∩ C) (Set.univ ×ˢ S) := fun z hz ↦ by
      refine ⟨trivial, ?_⟩
      have hsc_pos : 0 < annScale z := lt_trans zero_lt_one (annScale_gt_one_of_mem hz.1)
      rw [mem_rectBoundary_one]
      simp only [zero_re, zero_im, sub_zero, div_one, abs_div, abs_of_pos hsc_pos]
      rw [div_eq_mul_inv, div_eq_mul_inv, ← max_mul_of_nonneg _ _ (inv_nonneg.mpr hsc_pos.le),
        ← annScale_def, mul_inv_cancel₀ hsc_pos.ne']
    have hpe_c : Continuous (fun q : Circle × ℝ ↦
        annularCoverProj hg γA hγA hneA ((annularCoverHomeo hg γA hγA hneA).symm q)) :=
      (isCoveringMap_annularCoverProj hg hγA hneA).continuous.comp
        (annularCoverHomeo hg γA hγA hneA).symm.continuous
    refine (hpe_c.comp_continuousOn ((hS_cont.comp hmap htoS).prodMk hr_cont)).congr fun z hz ↦ ?_
    rw [ctx.psi_eq_ann_of_abs_re_ge_one hz.1 (hC hz.2)]
    set s := ctx.sALoop (ctx.rAnn z) ((3 - |z.re|) / annScale z) (z.im / annScale z)
    have hpair : annularCoverHomeo hg γA hγA hneA
        (annularCoverQuot hg γA hγA hneA (geodesicCoordInv ctx.hA (s, ctx.rAnn z))) =
        (Circle.exp (2 * Real.pi * (s / ctx.ℓA)), ctx.rAnn z) := by
      rw [annularCoverHomeo_apply_geodesicCoord, geodesicCoordS_geodesicCoordInv,
        geodesicCoordR_geodesicCoordInv]
    change hyperbolicSurfaceProj g hg (geodesicCoordInv ctx.hA (s, ctx.rAnn z)) =
      annularCoverProj hg γA hγA hneA ((annularCoverHomeo hg γA hγA hneA).symm
        (Circle.exp (2 * Real.pi * (s / ctx.ℓA)), ctx.rAnn z))
    rw [← hpair, Homeomorph.symm_apply_apply]
    rfl
  have hmid_c : ContinuousOn ctx.psi (rectModelOne ∩ {z : ℂ | |z.re| ≤ 1}) := by
    have hcsB : Continuous (fun p : ℝ × ℝ ↦ ctx.sB p.1 p.2) :=
      (continuous_fst.comp (geodesicCoordsHomeo (δ₀ * ctx.hB)).continuous).comp ctx.Φ.continuous
    have hbr_c : Continuous (fun z : ℂ ↦ ctx.sBBridge z.re z.im) := by
      have heq : (fun z : ℂ ↦ ctx.sBBridge z.re z.im) = fun z : ℂ ↦
          (1 - (z.re + 1) / 2) * ctx.sB (ctx.sigma * ctx.ε) (-ctx.sigma * (ctx.δ / 2) * z.im) +
            ((z.re + 1) / 2) * (ctx.sB (-ctx.sigma * ctx.ε) (-ctx.sigma * (ctx.δ / 2) * z.im) +
              ctx.ℓB) := funext fun z ↦ ctx.sBBridge_def z.re z.im
      rw [heq]
      have hρc : Continuous (fun z : ℂ ↦ -ctx.sigma * (ctx.δ / 2) * z.im) :=
        continuous_const.mul Complex.continuous_im
      exact ((continuous_const.sub ((Complex.continuous_re.add continuous_const).div_const 2)).mul
        (hcsB.comp (continuous_const.prodMk hρc))).add
        (((Complex.continuous_re.add continuous_const).div_const 2).mul
          ((hcsB.comp (continuous_const.prodMk hρc)).add continuous_const))
    refine ((isCoveringMap_hyperbolicSurfaceProj g hg).continuous.comp
      ((geodesicCoordsHomeo ctx.hB).symm.continuous.comp
        (hbr_c.prodMk ((continuous_const (y := -ctx.sigma * (ctx.δ / 2))).mul
          Complex.continuous_im)))).continuousOn.congr fun z hz ↦ ?_
    have hle : |z.re| ≤ 1 := hz.2
    rw [psi_def, ite_eq_left hle]; rfl
  have hleft_c : ContinuousOn ctx.psi (rectModelOne ∩ {z : ℂ | z.re ≤ -1}) :=
    hann_cont (fun z hz ↦ by
      have hz' : z.re ≤ -1 := hz
      change 1 ≤ |z.re|
      rw [abs_of_neg (by linarith)]; linarith)
      ((continuousOn_const (c := ctx.sigma * ctx.ε).mul
        (continuous_annScale.sub (continuous_const (y := (1 : ℝ)))).continuousOn).congr
        fun z hz ↦ by
          have hz' : z.re ≤ -1 := hz.2
          rw [rAnn_def, ite_eq_left (by linarith : z.re ≤ 0)]; rfl)
  have hright_c : ContinuousOn ctx.psi (rectModelOne ∩ {z : ℂ | 1 ≤ z.re}) :=
    hann_cont (fun z hz ↦ by
      have hz' : 1 ≤ z.re := hz
      change 1 ≤ |z.re|
      rw [abs_of_nonneg (by linarith)]; exact hz')
      ((continuousOn_const (c := -ctx.sigma * ctx.ε).mul
        (continuous_annScale.sub (continuous_const (y := (1 : ℝ)))).continuousOn).congr
        fun z hz ↦ by
          have hz' : 1 ≤ z.re := hz.2
          rw [rAnn_def, ite_eq_right (by linarith : ¬ z.re ≤ 0)]; rfl)
  refine continuousOn_of_closed_cover_one
    (isClosed_le (continuous_abs.comp Complex.continuous_re) (continuous_const (y := (1 : ℝ))))
    ((isClosed_le Complex.continuous_re (continuous_const (y := (-1 : ℝ)))).union
      (isClosed_le (continuous_const (y := (1 : ℝ))) Complex.continuous_re))
    (fun z _ ↦ by
      by_cases h : |z.re| ≤ 1
      · exact Or.inl h
      · push Not at h
        rcases le_or_gt 0 z.re with hnn | hneg
        · rw [abs_of_nonneg hnn] at h; exact Or.inr (Or.inr h.le)
        · rw [abs_of_neg hneg] at h; exact Or.inr (Or.inl (show z.re ≤ -1 by linarith)))
    hmid_c ?_
  refine continuousOn_of_closed_cover_one
    (isClosed_le Complex.continuous_re (continuous_const (y := (-1 : ℝ))))
    (isClosed_le (continuous_const (y := (1 : ℝ))) Complex.continuous_re)
    (fun _ hz ↦ hz.2)
    (hleft_c.mono fun _ hz ↦ ⟨hz.1.1, hz.2⟩)
    (hright_c.mono fun _ hz ↦ ⟨hz.1.1, hz.2⟩)

end OneCrossRibbon

end RibbonMapOne

end TopologicalSpace
