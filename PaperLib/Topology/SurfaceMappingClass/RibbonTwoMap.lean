module

public import PaperLib.Topology.SurfaceMappingClass.CrossCoords

import PaperLib.Topology.SurfaceMappingClass.AnnulusTheorem

/-!
# Planar Three-Holed Sphere Ribbon Maps for Two Opposite-Sign Crossings

Provides the rectangular planar model `rectModelTwo`, lift normalization, unit-interval
equivariant lift extension, and the unified open-embedding ribbon maps `TwoCrossRibbon.psi`
modeling the two halves `W_±` of `(U_A(ε) ∪ U_B(δ)) \ A` around two simple closed geodesics
meeting at two opposite-sign intersections.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup
  TauCeti TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups Pointwise Real unitInterval

namespace TopologicalSpace

/-! ### Section 1: Planar Three-Holed Rectangular Model `rectModelTwo` -/

section PlanarModelTwo

/-- The open planar three-holed sphere
`(-6, 6) × (-2, 2) \ ([-3, -1] × [-1, 1] ∪ [1, 3] × [-1, 1])`. -/
def rectModelTwo : Set ℂ := rectOpen 0 6 2 \ (rectClosed (-2) 1 1 ∪ rectClosed 2 1 1)

/-- Inner sub-ribbon inside `rectModelTwo`, deleting `rectClosed (±2) (5/4) (5/4)`. -/
def rectModelTwoInner : Set ℂ :=
  rectOpen 0 6 2 \ (rectClosed (-2) (5 / 4) (5 / 4) ∪ rectClosed 2 (5 / 4) (5 / 4))

/-- Open rectangular collar `rectOpen c (5/4) (5/4) \ rectClosed c 1 1` around a hole `c`. -/
def rectModelTwoCollar (c : ℂ) : Set ℂ := rectOpen c (5 / 4) (5 / 4) \ rectClosed c 1 1

/-- Rectangular scale function `max (|z.re| / 3) |z.im|`. -/
def rectScale (z : ℂ) : ℝ := max (|z.re| / 3) |z.im|

/-- Unit-interval arclength parameter along the right U-turn of `rectBoundary 0 3 1`. -/
def uTurnParam (u v : ℝ) : ℝ := (if 0 ≤ v then u - v else 6 - u - v) / 6

@[simp] theorem rectScale_zero : rectScale 0 = 0 := by simp [rectScale]

@[simp] theorem rectScale_neg (z : ℂ) : rectScale (-z) = rectScale z := by simp [rectScale]

theorem continuous_rectScale : Continuous rectScale :=
  ((continuous_abs.comp Complex.continuous_re).div_const 3).max
    (continuous_abs.comp Complex.continuous_im)

theorem rectScale_nonneg (z : ℂ) : 0 ≤ rectScale z := le_max_of_le_right (abs_nonneg _)

theorem isOpen_rectModelTwo : IsOpen rectModelTwo :=
  (isOpen_rectOpen 0 (by norm_num) (by norm_num)).sdiff
    ((isClosed_rectClosed (-2) (by norm_num) (by norm_num)).union
      (isClosed_rectClosed 2 (by norm_num) (by norm_num)))

theorem isOpen_rectModelTwoInner : IsOpen rectModelTwoInner :=
  (isOpen_rectOpen 0 (by norm_num) (by norm_num)).sdiff
    ((isClosed_rectClosed (-2) (by norm_num) (by norm_num)).union
      (isClosed_rectClosed 2 (by norm_num) (by norm_num)))

theorem isOpen_rectModelTwoCollar (c : ℂ) : IsOpen (rectModelTwoCollar c) :=
  (isOpen_rectOpen c (by norm_num) (by norm_num)).sdiff
    (isClosed_rectClosed c (by norm_num) (by norm_num))

private lemma isConnected_rectOpen (c : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsConnected (rectOpen c a b) := by
  rw [← jordanInside_rectBoundary c ha hb]
  exact (isJordanCurve_rectBoundary c ha hb).isConnected_jordanInside

theorem rectScale_def (z : ℂ) : rectScale z = max (|z.re| / 3) |z.im| := rfl

theorem uTurnParam_def (u v : ℝ) : uTurnParam u v = (if 0 ≤ v then u - v else 6 - u - v) / 6 := rfl

theorem mem_rectOpen_iff {c z : ℂ} {a b : ℝ} :
    z ∈ rectOpen c a b ↔ |z.re - c.re| < a ∧ |z.im - c.im| < b := Iff.rfl

theorem mem_rectClosed_iff {c z : ℂ} {a b : ℝ} :
    z ∈ rectClosed c a b ↔ |z.re - c.re| ≤ a ∧ |z.im - c.im| ≤ b := Iff.rfl

theorem mem_rectBoundary_iff {c z : ℂ} {a b : ℝ} :
    z ∈ rectBoundary c a b ↔ max (|z.re - c.re| / a) (|z.im - c.im| / b) = 1 := Iff.rfl

theorem isCompact_rectClosed (c : ℂ) (a b : ℝ) : IsCompact (rectClosed c a b) := by
  refine (isCompact_closedBall c (|a| + |b|)).of_isClosed_subset
    ((isClosed_le (continuous_abs.comp (Complex.continuous_re.sub continuous_const))
        continuous_const).inter
      (isClosed_le (continuous_abs.comp (Complex.continuous_im.sub continuous_const))
        continuous_const))
    fun z hz ↦ ?_
  rw [mem_closedBall, Complex.dist_eq]
  have hre : |(z - c).re| ≤ |a| := (hz.1).trans (le_abs_self a)
  have him : |(z - c).im| ≤ |b| := (hz.2).trans (le_abs_self b)
  exact (Complex.norm_le_abs_re_add_abs_im (z - c)).trans (add_le_add hre him)

theorem isConnected_rectModelTwoInner : IsConnected rectModelTwoInner := by
  let St : Set ℂ := rectOpen ⟨0, 13 / 8⟩ 6 (3 / 8)
  let Sb : Set ℂ := rectOpen ⟨0, -13 / 8⟩ 6 (3 / 8)
  let Sm : Set ℂ := rectOpen 0 (3 / 4) 2
  let Sl : Set ℂ := rectOpen ⟨-37 / 8, 0⟩ (11 / 8) 2
  let Sr : Set ℂ := rectOpen ⟨37 / 8, 0⟩ (11 / 8) 2
  have h1 : IsConnected (St ∪ Sm) := (isConnected_rectOpen _ (by norm_num) (by norm_num)).union
    ⟨⟨0, 13 / 8⟩, by rw [mem_rectOpen_iff]; simp, by rw [mem_rectOpen_iff]; simp; norm_num⟩
    (isConnected_rectOpen _ (by norm_num) (by norm_num))
  have h2 : IsConnected ((St ∪ Sm) ∪ Sb) := h1.union ⟨⟨0, -13 / 8⟩,
    Or.inr (by rw [mem_rectOpen_iff]; simp; norm_num), by rw [mem_rectOpen_iff]; simp⟩
    (isConnected_rectOpen _ (by norm_num) (by norm_num))
  have h3 : IsConnected (((St ∪ Sm) ∪ Sb) ∪ Sl) := h2.union ⟨⟨-37 / 8, 13 / 8⟩,
    Or.inl (Or.inl (by rw [mem_rectOpen_iff]; simp; norm_num)),
    by rw [mem_rectOpen_iff]; simp; norm_num⟩ (isConnected_rectOpen _ (by norm_num) (by norm_num))
  have h4 : IsConnected ((((St ∪ Sm) ∪ Sb) ∪ Sl) ∪ Sr) := h3.union ⟨⟨37 / 8, 13 / 8⟩,
    Or.inl (Or.inl (Or.inl (by rw [mem_rectOpen_iff]; simp; norm_num))),
    by rw [mem_rectOpen_iff]; simp; norm_num⟩ (isConnected_rectOpen _ (by norm_num) (by norm_num))
  have heq : (((St ∪ Sm) ∪ Sb) ∪ Sl) ∪ Sr = rectModelTwoInner := by
    ext z
    simp only [St, Sb, Sm, Sl, Sr, rectModelTwoInner, mem_union, Set.mem_sdiff, mem_rectOpen_iff,
      mem_rectClosed_iff, zero_re, zero_im, neg_re, neg_im, Complex.re_ofNat, Complex.im_ofNat,
      neg_zero, sub_zero]
    constructor
    · rintro ((((⟨hx, hy⟩ | ⟨hx, hy⟩) | ⟨hx, hy⟩) | ⟨hx, hy⟩) | ⟨hx, hy⟩) <;>
        rw [abs_lt] at hx hy <;>
        refine ⟨⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩,
          fun h ↦ ?_⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] at h1 h2 <;> linarith
    · rintro ⟨⟨hx, hy⟩, hnot⟩; rw [abs_lt] at hx hy
      by_cases hy1 : 5 / 4 < z.im
      · exact Or.inl (Or.inl (Or.inl (Or.inl
          ⟨abs_lt.mpr hx, abs_lt.mpr ⟨by linarith, by linarith⟩⟩)))
      · by_cases hy2 : z.im < -5 / 4
        · exact Or.inl (Or.inl (Or.inr ⟨abs_lt.mpr hx, abs_lt.mpr ⟨by linarith, by linarith⟩⟩))
        · push Not at hy1 hy2
          have hyl : |z.im| ≤ 5 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
          have hx1 : ¬ |z.re - -2| ≤ 5 / 4 := fun h ↦ hnot (Or.inl ⟨h, hyl⟩)
          have hx2 : ¬ |z.re - 2| ≤ 5 / 4 := fun h ↦ hnot (Or.inr ⟨h, hyl⟩)
          rw [abs_le] at hx1 hx2; push Not at hx1 hx2
          by_cases hlt : z.re < -13 / 4
          · exact Or.inl (Or.inr ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr hy⟩)
          · by_cases hgt : 13 / 4 < z.re
            · exact Or.inr ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr hy⟩
            · push Not at hlt hgt
              have hxr : z.re < 3 / 4 := by
                by_contra hge; push Not at hge; linarith [hx2 (by linarith)]
              exact Or.inl (Or.inl (Or.inl (Or.inr
                ⟨abs_lt.mpr ⟨by linarith [hx1 (by linarith)], hxr⟩, abs_lt.mpr hy⟩)))
  rwa [← heq]

theorem isConnected_rectModelTwoCollar (c : ℂ) : IsConnected (rectModelTwoCollar c) := by
  have heq : rectModelTwoCollar c =
      jordanAnnulus (rectBoundary c 1 1) (rectBoundary c (5 / 4) (5 / 4)) := by
    rw [jordanAnnulus_def, jordanInside_rectBoundary c (by norm_num) (by norm_num),
      filledHull_rectBoundary c (by norm_num) (by norm_num)]; rfl
  rw [heq]
  exact (jordanStrictlyEncloses_rectBoundary (by norm_num) (by norm_num)
    (rectBoundary_subset_rectOpen (by norm_num) (by norm_num) (by simp; norm_num)
      (by simp; norm_num))).isConnected_jordanAnnulus
    (isJordanCurve_rectBoundary c (by norm_num) (by norm_num))
    (isJordanCurve_rectBoundary c (by norm_num) (by norm_num))

theorem rectModelTwo_eq_threeHole :
    rectModelTwo = jordanInside (rectBoundary 0 6 2) \
      (filledHull (rectBoundary (-2) 1 1) ∪ filledHull (rectBoundary 2 1 1)) := by
  rw [jordanInside_rectBoundary 0 (by norm_num) (by norm_num),
    filledHull_rectBoundary (-2) (by norm_num) (by norm_num),
    filledHull_rectBoundary 2 (by norm_num) (by norm_num)]; rfl

theorem rectScale_le_one_iff_of_mem {z : ℂ} (hz : z ∈ rectModelTwo) :
    rectScale z ≤ 1 ↔ |z.re| < 1 ∧ |z.im| ≤ 1 := by
  constructor
  · intro hs
    have hx3 : |z.re| / 3 ≤ 1 := (le_max_left _ _).trans hs
    have hy1 : |z.im| ≤ 1 := (le_max_right _ _).trans hs
    refine ⟨?_, hy1⟩
    by_contra hge; push Not at hge; rw [abs_le] at hy1
    rcases le_or_gt 0 z.re with hnn | hneg
    · rw [abs_of_nonneg hnn] at hge hx3
      exact hz.2 (Or.inr ⟨abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩,
        abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩⟩)
    · rw [abs_of_neg hneg] at hge hx3
      exact hz.2 (Or.inl ⟨abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩,
        abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩⟩)
  · rintro ⟨hx, hy⟩; exact max_le (by linarith) hy

theorem rectScale_lt_two_of_mem {z : ℂ} (hz : z ∈ rectModelTwo) : rectScale z < 2 := by
  have h0 := mem_rectOpen_iff.mp hz.1; simp only [zero_re, zero_im, sub_zero] at h0
  exact max_lt (by linarith [h0.1]) h0.2

theorem continuousOn_of_closed_cover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {U A B : Set X} {f : X → Y} (hA : IsClosed A) (hB : IsClosed B)
    (hcov : U ⊆ A ∪ B) (hfA : ContinuousOn f (U ∩ A)) (hfB : ContinuousOn f (U ∩ B)) :
    ContinuousOn f U := by
  intro x hx
  have h1 : U ∩ A ∪ U ∩ B = U := by
    ext y; exact ⟨fun h ↦ h.elim And.left And.left, fun hy ↦ (hcov hy).imp (⟨hy, ·⟩) (⟨hy, ·⟩)⟩
  rw [← h1]
  by_cases hxA : x ∈ A
  · by_cases hxB : x ∈ B
    · exact (hfA x ⟨hx, hxA⟩).union (hfB x ⟨hx, hxB⟩)
    · exact (hfA x ⟨hx, hxA⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Bᶜ, hB.isOpen_compl.mem_nhds hxB,
          fun _ ⟨hyB, hy⟩ ↦ hy.elim id (fun h ↦ absurd h.2 hyB)⟩)
  · exact (hfB x ⟨hx, (hcov hx).resolve_left hxA⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Aᶜ, hA.isOpen_compl.mem_nhds hxA,
          fun _ ⟨hyA, hy⟩ ↦ hy.elim (fun h ↦ absurd h.2 hyA) id⟩)

end PlanarModelTwo

/-! ### Section 2: Hyperbolic Lift Normalization and Unit-Path Equivariant Extension -/

section NormalizationAndLift

theorem zpow_mul_axisFrame {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) (n : ℤ) :
    (γ ^ n) * hyperbolicAxisFrame g hg γ hγ hne =
      hyperbolicAxisFrame g hg γ hγ hne *
        ((dilation ((n : ℝ) * hyperbolicTranslationLength g hg γ hγ hne) : SL(2, ℝ)) :
          PSL(2, ℝ)) := by
  set h := hyperbolicAxisFrame g hg γ hγ hne
  set ℓ := hyperbolicTranslationLength g hg γ hγ hne
  have h1 : γ * h = h * ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) := by
    have h0 := eq_conj_dilation_hyperbolicAxisFrame g hg γ hγ hne
    change γ = h * ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) * h⁻¹ at h0
    calc γ * h = h * ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) * h⁻¹ * h := by rw [← h0]
      _ = h * ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) := by group
  have hinv : γ⁻¹ * h = h * ((dilation (-ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
    have hd : (((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)))⁻¹ =
        ((dilation (-ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      rw [inv_eq_iff_mul_eq_one, ← QuotientGroup.mk_mul,
        ← Matrix.SpecialLinearGroup.dilation_add, add_neg_cancel,
        Matrix.SpecialLinearGroup.dilation_zero, QuotientGroup.mk_one]
    calc γ⁻¹ * h = γ⁻¹ * (γ * h) * (((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)))⁻¹ := by
          rw [h1]; group
      _ = h * ((dilation (-ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) := by rw [hd]; group
  induction n using Int.induction_on with
  | zero => simp [Matrix.SpecialLinearGroup.dilation_zero]
  | succ k ih =>
    rw [zpow_add, zpow_one, mul_assoc, h1, ← mul_assoc, ih, mul_assoc, ← QuotientGroup.mk_mul,
      ← Matrix.SpecialLinearGroup.dilation_add]; congr 3; push_cast; ring
  | pred k ih =>
    rw [zpow_sub, zpow_one, mul_assoc, hinv, ← mul_assoc, ih, mul_assoc, ← QuotientGroup.mk_mul,
      ← Matrix.SpecialLinearGroup.dilation_add]; congr 3; push_cast; ring

theorem geodesicCoordInv_add_zpow {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) (n : ℤ) (s r : ℝ) :
    geodesicCoordInv (hyperbolicAxisFrame g hg γ hγ hne)
        (s + (n : ℝ) * hyperbolicTranslationLength g hg γ hγ hne, r) =
      (γ ^ n) • geodesicCoordInv (hyperbolicAxisFrame g hg γ hγ hne) (s, r) :=
  (geodesicCoordsHomeo (hyperbolicAxisFrame g hg γ hγ hne)).injective <| Prod.ext
    (by change geodesicCoordS _ _ = geodesicCoordS _ _
        rw [geodesicCoordS_geodesicCoordInv, geodesicCoordS_zpow_smul hg hγ hne n,
          geodesicCoordS_geodesicCoordInv])
    (by change geodesicCoordR _ _ = geodesicCoordR _ _
        rw [geodesicCoordR_geodesicCoordInv, geodesicCoordR_zpow_smul hg hγ hne n,
          geodesicCoordR_geodesicCoordInv])

theorem normalize_opposite_crossings {g : ℕ} (hg : 2 ≤ g) {γA γB : PSL(2, ℝ)}
    (hγA : γA ∈ hyperbolicSurfaceGroup g hg) (hneA : γA ≠ 1)
    (hγB : γB ∈ hyperbolicSurfaceGroup g hg) (hneB : γB ≠ 1)
    {δ₁ δ₂ : PSL(2, ℝ)}
    (hδ₁ : δ₁ ∈ hyperbolicSurfaceGroup g hg) (hδ₂ : δ₂ ∈ hyperbolicSurfaceGroup g hg)
    (hne₁ : Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ≠
      Set.range (geodesicLine (δ₁ * hyperbolicAxisFrame g hg γB hγB hneB)))
    (hint₁ : (Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ∩
      Set.range (geodesicLine (δ₁ * hyperbolicAxisFrame g hg γB hγB hneB))).Nonempty)
    (hne₂ : Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ≠
      Set.range (geodesicLine (δ₂ * hyperbolicAxisFrame g hg γB hγB hneB)))
    (hint₂ : (Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ∩
      Set.range (geodesicLine (δ₂ * hyperbolicAxisFrame g hg γB hγB hneB))).Nonempty)
    (hneg₂ : ¬ crossingSign (hyperbolicAxisFrame g hg γA hγA hneA)
      (δ₂ * hyperbolicAxisFrame g hg γB hγB hneB))
    (hpx_ne : hyperbolicSurfaceProj g hg
        (crossCoordsHomeo (hyperbolicAxisFrame g hg γA hγA hneA)
          (δ₁ * hyperbolicAxisFrame g hg γB hγB hneB) hne₁ hint₁ (0, 0)) ≠
      hyperbolicSurfaceProj g hg
        (crossCoordsHomeo (hyperbolicAxisFrame g hg γA hγA hneA)
          (δ₂ * hyperbolicAxisFrame g hg γB hγB hneB) hne₂ hint₂ (0, 0))) :
    let hA := hyperbolicAxisFrame g hg γA hγA hneA
    let hB := hyperbolicAxisFrame g hg γB hγB hneB
    let ℓA := hyperbolicTranslationLength g hg γA hγA hneA
    let ℓB := hyperbolicTranslationLength g hg γB hγB hneB
    let z₁ := crossCoordsHomeo hA (δ₁ * hB) hne₁ hint₁ (0, 0)
    ∃ (δ₂' : PSL(2, ℝ)) (_ : δ₂' ∈ hyperbolicSurfaceGroup g hg)
      (hne₂' : Set.range (geodesicLine hA) ≠ Set.range (geodesicLine (δ₂' * hB)))
      (hint₂' : (Set.range (geodesicLine hA) ∩ Set.range (geodesicLine (δ₂' * hB))).Nonempty),
      let z₂' := crossCoordsHomeo hA (δ₂' * hB) hne₂' hint₂' (0, 0)
      ¬ crossingSign hA (δ₂' * hB) ∧
      hyperbolicSurfaceProj g hg z₂' =
        hyperbolicSurfaceProj g hg (crossCoordsHomeo hA (δ₂ * hB) hne₂ hint₂ (0, 0)) ∧
      geodesicCoordS hA z₁ < geodesicCoordS hA z₂' ∧
      geodesicCoordS hA z₂' < geodesicCoordS hA z₁ + ℓA ∧
      geodesicCoordS (δ₁ * hB) z₁ < geodesicCoordS (δ₂' * hB) z₂' ∧
      geodesicCoordS (δ₂' * hB) z₂' < geodesicCoordS (δ₁ * hB) z₁ + ℓB := by
  intro hA hB ℓA ℓB z₁
  have hℓA := hyperbolicTranslationLength_pos g hg γA hγA hneA
  have hℓB := hyperbolicTranslationLength_pos g hg γB hγB hneB
  let z₂₀ := crossCoordsHomeo hA (δ₂ * hB) hne₂ hint₂ (0, 0)
  let k : ℤ := ⌊(geodesicCoordS hA z₂₀ - geodesicCoordS hA z₁) / ℓA⌋
  let δ₂a : PSL(2, ℝ) := γA ^ (-k) * δ₂
  let z₂a : ℍ := (γA ^ (-k)) • z₂₀
  let m : ℤ := ⌊(geodesicCoordS (δ₂a * hB) z₂a - geodesicCoordS (δ₁ * hB) z₁) / ℓB⌋
  let δ₂' : PSL(2, ℝ) := δ₂a * γB ^ m
  have hδ₂a : δ₂a ∈ hyperbolicSurfaceGroup g hg :=
    Subgroup.mul_mem _ (Subgroup.zpow_mem _ hγA _) hδ₂
  have hδ₂' : δ₂' ∈ hyperbolicSurfaceGroup g hg :=
    Subgroup.mul_mem _ hδ₂a (Subgroup.zpow_mem _ hγB _)
  have hrB_eq : ∀ z : ℍ, geodesicCoordR (δ₂' * hB) z = geodesicCoordR (δ₂a * hB) z := fun z ↦ by
    have h1 := geodesicCoordR_mul_smul δ₂' hB (δ₂'⁻¹ • z); rw [smul_inv_smul] at h1
    have h2 : δ₂'⁻¹ • z = (γB ^ (-m)) • (δ₂a⁻¹ • z) := by
      dsimp only [δ₂']; rw [mul_inv_rev, zpow_neg, mul_smul]
    rw [h1, h2, geodesicCoordR_zpow_smul hg hγB hneB (-m),
      ← geodesicCoordR_mul_smul δ₂a hB (δ₂a⁻¹ • z), smul_inv_smul]
  have hz₂a_rA : geodesicCoordR hA z₂a = 0 := by
    dsimp only [z₂a]
    rw [geodesicCoordR_zpow_smul hg hγA hneA (-k), geodesicCoordR_crossCoordsHomeo_left]
  have hz₂a_rB : geodesicCoordR (δ₂' * hB) z₂a = 0 := by
    rw [hrB_eq]; dsimp only [z₂a, δ₂a]
    rw [mul_assoc, geodesicCoordR_mul_smul, geodesicCoordR_crossCoordsHomeo_right]
  have hne₂' : Set.range (geodesicLine hA) ≠ Set.range (geodesicLine (δ₂' * hB)) := by
    intro heq; apply hne₂; ext z
    have hzA := geodesicCoordR_zpow_smul hg hγA hneA (-k) z
    have hzB : geodesicCoordR (δ₂a * hB) ((γA ^ (-k)) • z) = geodesicCoordR (δ₂ * hB) z := by
      dsimp only [δ₂a]; rw [mul_assoc, geodesicCoordR_mul_smul]
    rw [mem_range_geodesicLine_iff, mem_range_geodesicLine_iff, ← hzA, ← hzB, ← hrB_eq,
      ← mem_range_geodesicLine_iff, ← mem_range_geodesicLine_iff, heq]
  have hint₂' : (Set.range (geodesicLine hA) ∩ Set.range (geodesicLine (δ₂' * hB))).Nonempty :=
    ⟨z₂a, (mem_range_geodesicLine_iff _ _).mpr hz₂a_rA,
      (mem_range_geodesicLine_iff _ _).mpr hz₂a_rB⟩
  have hz₂'_eq : crossCoordsHomeo hA (δ₂' * hB) hne₂' hint₂' (0, 0) = z₂a := by
    apply (crossCoordsHomeo hA (δ₂' * hB) hne₂' hint₂').symm.injective
    rw [Homeomorph.symm_apply_apply]; exact Prod.ext hz₂a_rA.symm hz₂a_rB.symm
  have hneg₂' : ¬ crossingSign hA (δ₂' * hB) := by
    have hmul1 : δ₂' * hB = δ₂a * hB * ((dilation ((m : ℝ) * ℓB) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      rw [show δ₂' * hB = δ₂a * (γB ^ m * hB) by dsimp only [δ₂']; rw [mul_assoc],
        zpow_mul_axisFrame hg hγB hneB m, ← mul_assoc]
    rw [hmul1, crossingSign_mul_dilation_right]
    have hmul2 : crossingSign hA (δ₂a * hB) ↔ crossingSign ((γA ^ k) * hA) (δ₂ * hB) := by
      rw [← crossingSign_mul_left (γA ^ k) hA (δ₂a * hB)]
      rw [show (γA ^ k) * (δ₂a * hB) = δ₂ * hB by dsimp only [δ₂a]; group]
    rw [hmul2, zpow_mul_axisFrame hg hγA hneA k, crossingSign_mul_dilation_left]; exact hneg₂
  have hproj_eq : hyperbolicSurfaceProj g hg z₂a = hyperbolicSurfaceProj g hg z₂₀ :=
    hyperbolicSurfaceProj_smul g hg ⟨γA ^ (-k), Subgroup.zpow_mem _ hγA (-k)⟩ z₂₀
  have hsA_val : geodesicCoordS hA z₂a = geodesicCoordS hA z₂₀ - (k : ℝ) * ℓA := by
    dsimp only [z₂a]; rw [geodesicCoordS_zpow_smul hg hγA hneA (-k)]; push_cast; ring
  have hk_le :=
    (le_div_iff₀ hℓA).mp (Int.floor_le ((geodesicCoordS hA z₂₀ - geodesicCoordS hA z₁) / ℓA))
  have hk_lt := (div_lt_iff₀ hℓA).mp
    (Int.lt_floor_add_one ((geodesicCoordS hA z₂₀ - geodesicCoordS hA z₁) / ℓA))
  have hsA_ne : geodesicCoordS hA z₁ ≠ geodesicCoordS hA z₂a := fun heq ↦ hpx_ne <| by
    have hz_eq : z₁ = z₂a := (geodesicCoordsHomeo hA).injective (Prod.ext heq (by
      change geodesicCoordR hA z₁ = geodesicCoordR hA z₂a
      rw [geodesicCoordR_crossCoordsHomeo_left, hz₂a_rA]))
    change hyperbolicSurfaceProj g hg z₁ = hyperbolicSurfaceProj g hg z₂₀
    rw [hz_eq, hproj_eq]
  have hsB_val : geodesicCoordS (δ₂' * hB) z₂a =
      geodesicCoordS (δ₂a * hB) z₂a - (m : ℝ) * ℓB := by
    have h1 := geodesicCoordS_mul_smul δ₂' hB (δ₂'⁻¹ • z₂a); rw [smul_inv_smul] at h1
    have h2 : δ₂'⁻¹ • z₂a = (γB ^ (-m)) • (δ₂a⁻¹ • z₂a) := by
      dsimp only [δ₂']; rw [mul_inv_rev, zpow_neg, mul_smul]
    rw [h1, h2, geodesicCoordS_zpow_smul hg hγB hneB (-m),
      ← geodesicCoordS_mul_smul δ₂a hB (δ₂a⁻¹ • z₂a), smul_inv_smul]; push_cast; ring
  have hm_le := (le_div_iff₀ hℓB).mp
    (Int.floor_le ((geodesicCoordS (δ₂a * hB) z₂a - geodesicCoordS (δ₁ * hB) z₁) / ℓB))
  have hm_lt := (div_lt_iff₀ hℓB).mp
    (Int.lt_floor_add_one ((geodesicCoordS (δ₂a * hB) z₂a - geodesicCoordS (δ₁ * hB) z₁) / ℓB))
  have hsB_ne : geodesicCoordS (δ₁ * hB) z₁ ≠ geodesicCoordS (δ₂' * hB) z₂a := fun heq ↦
    hpx_ne <| by
      have hw_eq : δ₁⁻¹ • z₁ = δ₂'⁻¹ • z₂a := (geodesicCoordsHomeo hB).injective <| Prod.ext
        (by change geodesicCoordS hB _ = geodesicCoordS hB _
            rw [← geodesicCoordS_mul_smul δ₁ hB, smul_inv_smul,
              ← geodesicCoordS_mul_smul δ₂' hB, smul_inv_smul, heq])
        (by change geodesicCoordR hB _ = geodesicCoordR hB _
            rw [← geodesicCoordR_mul_smul δ₁ hB, smul_inv_smul,
              ← geodesicCoordR_mul_smul δ₂' hB, smul_inv_smul,
              geodesicCoordR_crossCoordsHomeo_right, hz₂a_rB])
      change hyperbolicSurfaceProj g hg z₁ = hyperbolicSurfaceProj g hg z₂₀
      let g₁ : hyperbolicSurfaceGroup g hg := ⟨δ₁⁻¹, Subgroup.inv_mem _ hδ₁⟩
      let g₂ : hyperbolicSurfaceGroup g hg := ⟨δ₂'⁻¹, Subgroup.inv_mem _ hδ₂'⟩
      calc hyperbolicSurfaceProj g hg z₁
          = hyperbolicSurfaceProj g hg (g₁ • z₁) := (hyperbolicSurfaceProj_smul g hg g₁ z₁).symm
        _ = hyperbolicSurfaceProj g hg (g₂ • z₂a) := congrArg (hyperbolicSurfaceProj g hg) hw_eq
        _ = hyperbolicSurfaceProj g hg z₂a := hyperbolicSurfaceProj_smul g hg g₂ z₂a
        _ = hyperbolicSurfaceProj g hg z₂₀ := hproj_eq
  refine ⟨δ₂', hδ₂', hne₂', hint₂', hneg₂', by rw [hz₂'_eq, hproj_eq], ?_, ?_, ?_, ?_⟩
  · rw [hz₂'_eq]; exact lt_of_le_of_ne (by linarith) hsA_ne
  · rw [hz₂'_eq]; linarith
  · rw [hz₂'_eq]; exact lt_of_le_of_ne (by linarith) hsB_ne
  · rw [hz₂'_eq]; linarith

/-- Extend a continuous unit-interval path `c₀ : ℝ → ℍ` with `c₀ 1 = γ • c₀ 0` into a
`γ`-equivariant continuous lift `c : C(ℝ, ℍ)` and its descended injective loop `f`. -/
theorem equivariantLift_of_unitPath {g : ℕ} (hg : 2 ≤ g) {γ : hyperbolicSurfaceGroup g hg}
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
      add_comm ⌊t⌋ 1, zpow_one_add, mul_smul]
  have hcf_cont : Continuous cf := continuous_iff_continuousAt.mpr fun t₀ ↦ by
    have hseg : ∀ k : ℤ, ContinuousOn (fun t : ℝ ↦ (γ ^ k) • c₀ (t - (k : ℝ)))
        (Icc (k : ℝ) ((k : ℝ) + 1)) := fun k ↦
      (continuous_const_smul (γ ^ k)).comp_continuousOn (hc₀_cont.comp
        (continuous_id.sub continuous_const).continuousOn
        fun t ht ↦ ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩)
    by_cases hint : ∃ n : ℤ, t₀ = n
    · obtain ⟨n, rfl⟩ := hint
      have hR : ContinuousWithinAt cf (Ici (n : ℝ)) (n : ℝ) := by
        have hEq : EqOn cf (fun t : ℝ ↦ (γ ^ n) • c₀ (t - (n : ℝ))) (Ico (n : ℝ) (n + 1)) :=
          fun t ht ↦ by dsimp only [cf]; rw [Int.floor_eq_iff.mpr ⟨ht.1, ht.2⟩]
        exact (((hseg n _ ⟨le_rfl, by linarith⟩).mono Ico_subset_Icc_self).congr hEq
          (hEq ⟨le_rfl, lt_add_one _⟩)).mono_of_mem_nhdsWithin (Ico_mem_nhdsGE (lt_add_one (n : ℝ)))
      have hL : ContinuousWithinAt cf (Iic (n : ℝ)) (n : ℝ) := by
        have hEq : EqOn cf (fun t : ℝ ↦ (γ ^ (n - 1)) • c₀ (t - ((n - 1 : ℤ) : ℝ)))
            (Icc ((n - 1 : ℤ) : ℝ) ((n - 1 : ℤ) + 1 : ℝ)) := fun t ht ↦ by
          have hn1 : ((n - 1 : ℤ) : ℝ) + 1 = n := by push_cast; ring
          rcases eq_or_lt_of_le (hn1 ▸ ht.2) with rfl | hlt
          · dsimp only [cf]
            rw [Int.floor_intCast, sub_self, show (n : ℝ) - ((n - 1 : ℤ) : ℝ) = 1 by
              push_cast; ring, hc₀_end, ← mul_smul, ← zpow_add_one, sub_add_cancel]
          · dsimp only [cf]; rw [Int.floor_eq_iff.mpr ⟨ht.1, by linarith⟩]
        have hn1 : ((n - 1 : ℤ) : ℝ) + 1 = n := by push_cast; ring
        exact ((hseg (n - 1) n ⟨by linarith, hn1.ge⟩).congr hEq
          (hEq ⟨by linarith, hn1.ge⟩)).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Ioc_mem_nhdsLE (by linarith : ((n - 1 : ℤ) : ℝ) < n))
            fun _ ht ↦ ⟨ht.1.le, ht.2.trans hn1.ge⟩)
      exact continuousAt_iff_continuous_left_right.mpr ⟨hL, hR⟩
    · have hlt_fl : (⌊t₀⌋ : ℝ) < t₀ := lt_of_le_of_ne (Int.floor_le t₀) fun h ↦ hint ⟨⌊t₀⌋, h.symm⟩
      have hmem := isOpen_Ioo.mem_nhds ⟨hlt_fl, Int.lt_floor_add_one t₀⟩
      exact (((hseg ⌊t₀⌋ t₀ ⟨hlt_fl.le, (Int.lt_floor_add_one t₀).le⟩).mono
        Ioo_subset_Icc_self).continuousAt hmem).congr
        (Filter.eventually_of_mem hmem fun t ht ↦ by
          dsimp only [cf]; rw [Int.floor_eq_iff.mpr ⟨ht.1.le, ht.2⟩])
  let c : C(ℝ, ℍ) := ⟨cf, hcf_cont⟩
  let f : C(Circle, HyperbolicSurface g hg) :=
    descendPeriodicCircle (fun t ↦ hyperbolicSurfaceProj g hg (c t))
      ((isCoveringMap_hyperbolicSurfaceProj g hg).continuous.comp c.continuous) fun t ↦ by
        change hyperbolicSurfaceProj g hg (cf (t + 1)) = hyperbolicSurfaceProj g hg (cf t)
        rw [hcf_per t, hyperbolicSurfaceProj_smul]
  have hproj : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t)) :=
    fun t ↦ (descendPeriodicCircle_apply_exp
      (fun s ↦ hyperbolicSurfaceProj g hg (c s)) _ _ t).symm
  have hproj_cf : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) =
      hyperbolicSurfaceProj g hg (c₀ (t - (⌊t⌋ : ℝ))) :=
    fun t ↦ hyperbolicSurfaceProj_smul g hg (γ ^ ⌊t⌋) _
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine ⟨c, f, ?_, hproj, hcf_per, ?_⟩
  · intro u₁ u₂ hu
    obtain ⟨θ₁, rfl⟩ := Circle.exp_surjective u₁; obtain ⟨θ₂, rfl⟩ := Circle.exp_surjective u₂
    let t₁ := θ₁ / (2 * Real.pi); let t₂ := θ₂ / (2 * Real.pi)
    let s₁ := t₁ - (⌊t₁⌋ : ℝ); let s₂ := t₂ - (⌊t₂⌋ : ℝ)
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
    · rintro ⟨u, rfl⟩; obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      let t := θ / (2 * Real.pi)
      rw [show θ = 2 * Real.pi * t by dsimp [t]; field_simp [h2pi], ← hproj t, hproj_cf t]
      exact ⟨c₀ (t - (⌊t⌋ : ℝ)), ⟨_, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨Circle.exp (2 * Real.pi * t), ?_⟩; rw [← hproj t]
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · rw [hproj_cf 1, Int.floor_one, Int.cast_one, sub_self, hc₀_end, hyperbolicSurfaceProj_smul]
      · rw [hproj_cf t, Int.floor_eq_zero_iff.mpr ⟨ht.1, hlt⟩, Int.cast_zero, sub_zero]

end NormalizationAndLift

/-! ### Section 3: Unified Ribbon Map `TwoCrossRibbon.psi` on `rectModelTwo` -/

section RibbonMap

/-- Packaged normalized opposite-sign double-crossing collar parameters on `HyperbolicSurface`. -/
structure TwoCrossRibbon {g : ℕ} (hg : 2 ≤ g) {γA γB : PSL(2, ℝ)}
    (hγA : γA ∈ hyperbolicSurfaceGroup g hg) (hneA : γA ≠ 1)
    (hγB : γB ∈ hyperbolicSurfaceGroup g hg) (hneB : γB ≠ 1)
    (U_avoid : Set (HyperbolicSurface g hg))
    (δ₁ δ₂ : PSL(2, ℝ))
    (hne₁ : Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ≠
      Set.range (geodesicLine (δ₁ * hyperbolicAxisFrame g hg γB hγB hneB)))
    (hint₁ : (Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ∩
      Set.range (geodesicLine (δ₁ * hyperbolicAxisFrame g hg γB hγB hneB))).Nonempty)
    (hne₂ : Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ≠
      Set.range (geodesicLine (δ₂ * hyperbolicAxisFrame g hg γB hγB hneB)))
    (hint₂ : (Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ∩
      Set.range (geodesicLine (δ₂ * hyperbolicAxisFrame g hg γB hγB hneB))).Nonempty) where
  hδ₁ : δ₁ ∈ hyperbolicSurfaceGroup g hg
  hδ₂ : δ₂ ∈ hyperbolicSurfaceGroup g hg
  hpos₁ : crossingSign (hyperbolicAxisFrame g hg γA hγA hneA)
    (δ₁ * hyperbolicAxisFrame g hg γB hγB hneB)
  hneg₂ : ¬ crossingSign (hyperbolicAxisFrame g hg γA hγA hneA)
    (δ₂ * hyperbolicAxisFrame g hg γB hγB hneB)
  hpx_ne :
    let hA := hyperbolicAxisFrame g hg γA hγA hneA; let hB := hyperbolicAxisFrame g hg γB hγB hneB
    hyperbolicSurfaceProj g hg (crossCoordsHomeo hA (δ₁ * hB) hne₁ hint₁ (0, 0)) ≠
      hyperbolicSurfaceProj g hg (crossCoordsHomeo hA (δ₂ * hB) hne₂ hint₂ (0, 0))
  /-- Collar half-width around the geodesic `A`. -/
  ε : ℝ
  /-- Collar half-width around the geodesic `B`. -/
  δ : ℝ
  hε : 0 < ε
  hδ : 0 < δ
  hembA : Topology.IsOpenEmbedding (((annularCoverHomeo hg γA hγA hneA) ⁻¹'
    (Set.univ ×ˢ Set.Ioo (-(2 * ε)) (2 * ε))).domRestrict (annularCoverProj hg γA hγA hneA))
  hembB : Topology.IsOpenEmbedding (((annularCoverHomeo hg γB hγB hneB) ⁻¹'
    (Set.univ ×ˢ Set.Ioo (-(2 * δ)) (2 * δ))).domRestrict (annularCoverProj hg γB hγB hneB))
  hUA : geodesicCollarSet hg hγA hneA (2 * ε) ⊆ U_avoid
  hUB : geodesicCollarSet hg hγB hneB (2 * δ) ⊆ U_avoid
  /-- Crossing-box longitudinal half-width along `A`. -/
  dA : ℝ
  /-- Crossing-box longitudinal half-width along `B`. -/
  dB : ℝ
  hdA_le1 :
    let hA := hyperbolicAxisFrame g hg γA hγA hneA; let hB := hyperbolicAxisFrame g hg γB hγB hneB
    4 * dA ≤ geodesicCoordS hA (crossCoordsHomeo hA (δ₂ * hB) hne₂ hint₂ (0, 0)) -
      geodesicCoordS hA (crossCoordsHomeo hA (δ₁ * hB) hne₁ hint₁ (0, 0))
  hdA_le2 :
    let hA := hyperbolicAxisFrame g hg γA hγA hneA; let hB := hyperbolicAxisFrame g hg γB hγB hneB
    4 * dA ≤ geodesicCoordS hA (crossCoordsHomeo hA (δ₁ * hB) hne₁ hint₁ (0, 0)) +
      hyperbolicTranslationLength g hg γA hγA hneA -
      geodesicCoordS hA (crossCoordsHomeo hA (δ₂ * hB) hne₂ hint₂ (0, 0))
  hdB_le1 :
    let hA := hyperbolicAxisFrame g hg γA hγA hneA; let hB := hyperbolicAxisFrame g hg γB hγB hneB
    4 * dB ≤ geodesicCoordS (δ₂ * hB) (crossCoordsHomeo hA (δ₂ * hB) hne₂ hint₂ (0, 0)) -
      geodesicCoordS (δ₁ * hB) (crossCoordsHomeo hA (δ₁ * hB) hne₁ hint₁ (0, 0))
  hdB_le2 :
    let hA := hyperbolicAxisFrame g hg γA hγA hneA; let hB := hyperbolicAxisFrame g hg γB hγB hneB
    4 * dB ≤ geodesicCoordS (δ₁ * hB) (crossCoordsHomeo hA (δ₁ * hB) hne₁ hint₁ (0, 0)) +
      hyperbolicTranslationLength g hg γB hγB hneB -
      geodesicCoordS (δ₂ * hB) (crossCoordsHomeo hA (δ₂ * hB) hne₂ hint₂ (0, 0))
  hosc₁ :
    let hA := hyperbolicAxisFrame g hg γA hγA hneA; let hB := hyperbolicAxisFrame g hg γB hγB hneB
    let Φ₁ := crossCoordsHomeo hA (δ₁ * hB) hne₁ hint₁
    ∀ p : ℝ × ℝ, |p.1| ≤ 2 * ε → |p.2| ≤ 2 * δ →
      |geodesicCoordS hA (Φ₁ p) - geodesicCoordS hA (Φ₁ (0, 0))| < dA ∧
      |geodesicCoordS (δ₁ * hB) (Φ₁ p) - geodesicCoordS (δ₁ * hB) (Φ₁ (0, 0))| < dB
  hosc₂ :
    let hA := hyperbolicAxisFrame g hg γA hγA hneA; let hB := hyperbolicAxisFrame g hg γB hγB hneB
    let Φ₂ := crossCoordsHomeo hA (δ₂ * hB) hne₂ hint₂
    ∀ p : ℝ × ℝ, |p.1| ≤ 2 * ε → |p.2| ≤ 2 * δ →
      |geodesicCoordS hA (Φ₂ p) - geodesicCoordS hA (Φ₂ (0, 0))| < dA ∧
      |geodesicCoordS (δ₂ * hB) (Φ₂ p) - geodesicCoordS (δ₂ * hB) (Φ₂ (0, 0))| < dB
  hinter_eq :
    let hA := hyperbolicAxisFrame g hg γA hγA hneA; let hB := hyperbolicAxisFrame g hg γB hγB hneB
    geodesicCollarSet hg hγA hneA (2 * ε) ∩ geodesicCollarSet hg hγB hneB (2 * δ) =
      hyperbolicSurfaceProj g hg '' (crossCoordsHomeo hA (δ₁ * hB) hne₁ hint₁ ''
          (Set.Ioo (-(2 * ε)) (2 * ε) ×ˢ Set.Ioo (-(2 * δ)) (2 * δ))) ∪
        hyperbolicSurfaceProj g hg '' (crossCoordsHomeo hA (δ₂ * hB) hne₂ hint₂ ''
          (Set.Ioo (-(2 * ε)) (2 * ε) ×ˢ Set.Ioo (-(2 * δ)) (2 * δ)))

namespace TwoCrossRibbon

variable {g : ℕ} {hg : 2 ≤ g} {γA γB : PSL(2, ℝ)}
  {hγA : γA ∈ hyperbolicSurfaceGroup g hg} {hneA : γA ≠ 1}
  {hγB : γB ∈ hyperbolicSurfaceGroup g hg} {hneB : γB ≠ 1}
  {U_avoid : Set (HyperbolicSurface g hg)} {δ₁ δ₂ : PSL(2, ℝ)}
  {hne₁ : Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ≠
    Set.range (geodesicLine (δ₁ * hyperbolicAxisFrame g hg γB hγB hneB))}
  {hint₁ : (Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ∩
    Set.range (geodesicLine (δ₁ * hyperbolicAxisFrame g hg γB hγB hneB))).Nonempty}
  {hne₂ : Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ≠
    Set.range (geodesicLine (δ₂ * hyperbolicAxisFrame g hg γB hγB hneB))}
  {hint₂ : (Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ∩
    Set.range (geodesicLine (δ₂ * hyperbolicAxisFrame g hg γB hγB hneB))).Nonempty}
  (ctx : TwoCrossRibbon hg hγA hneA hγB hneB U_avoid δ₁ δ₂ hne₁ hint₁ hne₂ hint₂)

/-- Axis frame of the first closed geodesic `γA`. -/
abbrev hA (_ : TwoCrossRibbon hg hγA hneA hγB hneB U_avoid δ₁ δ₂ hne₁ hint₁ hne₂ hint₂) :=
  hyperbolicAxisFrame g hg γA hγA hneA

/-- Axis frame of the second closed geodesic `γB`. -/
abbrev hB (_ : TwoCrossRibbon hg hγA hneA hγB hneB U_avoid δ₁ δ₂ hne₁ hint₁ hne₂ hint₂) :=
  hyperbolicAxisFrame g hg γB hγB hneB

/-- Translation length of `γA`. -/
abbrev ℓA (_ : TwoCrossRibbon hg hγA hneA hγB hneB U_avoid δ₁ δ₂ hne₁ hint₁ hne₂ hint₂) :=
  hyperbolicTranslationLength g hg γA hγA hneA

/-- Translation length of `γB`. -/
abbrev ℓB (_ : TwoCrossRibbon hg hγA hneA hγB hneB U_avoid δ₁ δ₂ hne₁ hint₁ hne₂ hint₂) :=
  hyperbolicTranslationLength g hg γB hγB hneB

/-- Global crossing coordinate chart at the first intersection `δ₁`. -/
abbrev Φ₁ := crossCoordsHomeo ctx.hA (δ₁ * ctx.hB) hne₁ hint₁

/-- Global crossing coordinate chart at the second intersection `δ₂`. -/
abbrev Φ₂ := crossCoordsHomeo ctx.hA (δ₂ * ctx.hB) hne₂ hint₂

/-- `A`-longitudinal coordinate at the first crossing chart `Φ₁`. -/
abbrev sA1 (r ρ : ℝ) := geodesicCoordS ctx.hA (ctx.Φ₁ (r, ρ))

/-- `A`-longitudinal coordinate at the second crossing chart `Φ₂`. -/
abbrev sA2 (r ρ : ℝ) := geodesicCoordS ctx.hA (ctx.Φ₂ (r, ρ))

/-- `B`-longitudinal coordinate at the first crossing chart `Φ₁`. -/
abbrev sB1 (r ρ : ℝ) := geodesicCoordS (δ₁ * ctx.hB) (ctx.Φ₁ (r, ρ))

/-- `B`-longitudinal coordinate at the second crossing chart `Φ₂`. -/
abbrev sB2 (r ρ : ℝ) := geodesicCoordS (δ₂ * ctx.hB) (ctx.Φ₂ (r, ρ))

/-- Signed transverse coordinate `±ε (2 - rectScale z)` on the outer annulus. -/
def rVal (pos : Bool) (z : ℂ) : ℝ := (if pos then 1 else -1) * ctx.ε * (2 - rectScale z)

theorem rVal_def (pos : Bool) (z : ℂ) :
    ctx.rVal pos z = (if pos then 1 else -1) * ctx.ε * (2 - rectScale z) := rfl

/-- Longitudinal `A`-coordinate on the outer region `1 ≤ rectScale z`. -/
def sAOuter (r u v : ℝ) : ℝ :=
  if u ≤ -1 then
    (1 - uTurnParam (-u) (-v)) * ctx.sA2 r ctx.δ + uTurnParam (-u) (-v) * (ctx.sA1 r ctx.δ + ctx.ℓA)
  else if u ≤ 1 then (if 0 ≤ v then ctx.sA1 r (-ctx.δ * u) else ctx.sA2 r (-ctx.δ * u))
  else (1 - uTurnParam u v) * ctx.sA1 r (-ctx.δ) + uTurnParam u v * ctx.sA2 r (-ctx.δ)

theorem sAOuter_def (r u v : ℝ) : ctx.sAOuter r u v =
    if u ≤ -1 then (1 - uTurnParam (-u) (-v)) * ctx.sA2 r ctx.δ +
      uTurnParam (-u) (-v) * (ctx.sA1 r ctx.δ + ctx.ℓA)
    else if u ≤ 1 then (if 0 ≤ v then ctx.sA1 r (-ctx.δ * u) else ctx.sA2 r (-ctx.δ * u))
    else (1 - uTurnParam u v) * ctx.sA1 r (-ctx.δ) + uTurnParam u v * ctx.sA2 r (-ctx.δ) := rfl

/-- Continuous branch of `sAOuter` shifted by `+ℓA` on the left half `u ≤ 0`. -/
def sAOuterJ1 (r u v : ℝ) : ℝ :=
  if u ≤ -1 then
    (1 - uTurnParam (-u) (-v)) * ctx.sA2 r ctx.δ + uTurnParam (-u) (-v) * (ctx.sA1 r ctx.δ + ctx.ℓA)
  else if 0 ≤ v then ctx.sA1 r (-ctx.δ * u) + ctx.ℓA else ctx.sA2 r (-ctx.δ * u)

theorem sAOuterJ1_def (r u v : ℝ) : ctx.sAOuterJ1 r u v =
    if u ≤ -1 then (1 - uTurnParam (-u) (-v)) * ctx.sA2 r ctx.δ +
      uTurnParam (-u) (-v) * (ctx.sA1 r ctx.δ + ctx.ℓA)
    else if 0 ≤ v then ctx.sA1 r (-ctx.δ * u) + ctx.ℓA else ctx.sA2 r (-ctx.δ * u) := rfl

/-- Longitudinal `B`-coordinate on the bridge `rectScale z ≤ 1`. -/
def sBBridge (pos : Bool) (x y : ℝ) : ℝ :=
  if pos then
    (1 - (1 - y) / 2) * ctx.sB1 ctx.ε (-ctx.δ * x) + ((1 - y) / 2) * ctx.sB2 ctx.ε (-ctx.δ * x)
  else (1 - (y + 1) / 2) * ctx.sB2 (-ctx.ε) (-ctx.δ * x) +
    ((y + 1) / 2) * (ctx.sB1 (-ctx.ε) (-ctx.δ * x) + ctx.ℓB)

theorem sBBridge_def (pos : Bool) (x y : ℝ) : ctx.sBBridge pos x y =
    if pos then
      (1 - (1 - y) / 2) * ctx.sB1 ctx.ε (-ctx.δ * x) + ((1 - y) / 2) * ctx.sB2 ctx.ε (-ctx.δ * x)
    else (1 - (y + 1) / 2) * ctx.sB2 (-ctx.ε) (-ctx.δ * x) +
      ((y + 1) / 2) * (ctx.sB1 (-ctx.ε) (-ctx.δ * x) + ctx.ℓB) := rfl

/-- Unified ribbon map from `rectModelTwo` to the `±` half of the collar union. -/
def psi (pos : Bool) (z : ℂ) : HyperbolicSurface g hg :=
  if rectScale z ≤ 1 then
    hyperbolicSurfaceProj g hg (geodesicCoordInv ctx.hB (ctx.sBBridge pos z.re z.im, -ctx.δ * z.re))
  else hyperbolicSurfaceProj g hg (geodesicCoordInv ctx.hA
    (ctx.sAOuter (ctx.rVal pos z) (z.re / rectScale z) (z.im / rectScale z), ctx.rVal pos z))

theorem psi_def (pos : Bool) (z : ℂ) : ctx.psi pos z =
    if rectScale z ≤ 1 then
      hyperbolicSurfaceProj g hg
        (geodesicCoordInv ctx.hB (ctx.sBBridge pos z.re z.im, -ctx.δ * z.re))
    else hyperbolicSurfaceProj g hg (geodesicCoordInv ctx.hA
      (ctx.sAOuter (ctx.rVal pos z) (z.re / rectScale z) (z.im / rectScale z),
        ctx.rVal pos z)) := rfl

private lemma int_eq_of_mul_between {n k : ℤ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h1 : ((k - 1 : ℤ) : ℝ) * ℓ < (n : ℝ) * ℓ) (h2 : (n : ℝ) * ℓ < ((k + 1 : ℤ) : ℝ) * ℓ) :
    n = k := by
  have hk1 : k - 1 < n := by exact_mod_cast lt_of_mul_lt_mul_right h1 hℓ.le
  have hk2 : n < k + 1 := by exact_mod_cast lt_of_mul_lt_mul_right h2 hℓ.le
  omega

private lemma eq_of_proj_collar_aux {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) {w : ℝ}
    (hemb : Topology.IsOpenEmbedding
      (((annularCoverHomeo hg γ hγ hne) ⁻¹' (Set.univ ×ˢ Set.Ioo (-w) w)).domRestrict
        (annularCoverProj hg γ hγ hne)))
    {z₁ z₂ : ℍ} (h1 : |geodesicCoordR (hyperbolicAxisFrame g hg γ hγ hne) z₁| < w)
    (h2 : |geodesicCoordR (hyperbolicAxisFrame g hg γ hγ hne) z₂| < w)
    (hp : hyperbolicSurfaceProj g hg z₁ = hyperbolicSurfaceProj g hg z₂) :
    geodesicCoordR (hyperbolicAxisFrame g hg γ hγ hne) z₁ =
        geodesicCoordR (hyperbolicAxisFrame g hg γ hγ hne) z₂ ∧
      ∃ n : ℤ, geodesicCoordS (hyperbolicAxisFrame g hg γ hγ hne) z₁ =
        geodesicCoordS (hyperbolicAxisFrame g hg γ hγ hne) z₂ +
          (n : ℝ) * hyperbolicTranslationLength g hg γ hγ hne := by
  have hm1 : annularCoverQuot hg γ hγ hne z₁ ∈
      (annularCoverHomeo hg γ hγ hne) ⁻¹' (Set.univ ×ˢ Set.Ioo (-w) w) :=
    ⟨trivial, by rw [annularCoverHomeo_apply_geodesicCoord]; exact abs_lt.mp h1⟩
  have hm2 : annularCoverQuot hg γ hγ hne z₂ ∈
      (annularCoverHomeo hg γ hγ hne) ⁻¹' (Set.univ ×ˢ Set.Ioo (-w) w) :=
    ⟨trivial, by rw [annularCoverHomeo_apply_geodesicCoord]; exact abs_lt.mp h2⟩
  have he := congrArg (annularCoverHomeo hg γ hγ hne)
    (congrArg Subtype.val (hemb.injective (a₁ := ⟨_, hm1⟩) (a₂ := ⟨_, hm2⟩) hp))
  rw [annularCoverHomeo_apply_geodesicCoord, annularCoverHomeo_apply_geodesicCoord] at he
  refine ⟨congrArg Prod.snd he, ?_⟩
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp (congrArg Prod.fst he)
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hℓ : hyperbolicTranslationLength g hg γ hγ hne ≠ 0 :=
    (hyperbolicTranslationLength_pos g hg γ hγ hne).ne'
  have hdiv : geodesicCoordS (hyperbolicAxisFrame g hg γ hγ hne) z₁ /
      hyperbolicTranslationLength g hg γ hγ hne =
      geodesicCoordS (hyperbolicAxisFrame g hg γ hγ hne) z₂ /
      hyperbolicTranslationLength g hg γ hγ hne + n := mul_left_cancel₀ h2pi (by linarith)
  exact ⟨n, by field_simp [hℓ] at hdiv; linarith⟩

theorem eq_of_proj_collarA {z₁ z₂ : ℍ} (h1 : |geodesicCoordR ctx.hA z₁| < 2 * ctx.ε)
    (h2 : |geodesicCoordR ctx.hA z₂| < 2 * ctx.ε)
    (hp : hyperbolicSurfaceProj g hg z₁ = hyperbolicSurfaceProj g hg z₂) :
    geodesicCoordR ctx.hA z₁ = geodesicCoordR ctx.hA z₂ ∧
      ∃ n : ℤ, geodesicCoordS ctx.hA z₁ = geodesicCoordS ctx.hA z₂ + (n : ℝ) * ctx.ℓA :=
  eq_of_proj_collar_aux hg hγA hneA ctx.hembA h1 h2 hp

theorem eq_of_proj_collarB {w₁ w₂ : ℍ} (h1 : |geodesicCoordR ctx.hB w₁| < 2 * ctx.δ)
    (h2 : |geodesicCoordR ctx.hB w₂| < 2 * ctx.δ)
    (hp : hyperbolicSurfaceProj g hg w₁ = hyperbolicSurfaceProj g hg w₂) :
    geodesicCoordR ctx.hB w₁ = geodesicCoordR ctx.hB w₂ ∧
      ∃ n : ℤ, geodesicCoordS ctx.hB w₁ = geodesicCoordS ctx.hB w₂ + (n : ℝ) * ctx.ℓB :=
  eq_of_proj_collar_aux hg hγB hneB ctx.hembB h1 h2 hp

theorem coordInv_A1 (r ρ : ℝ) : geodesicCoordInv ctx.hA (ctx.sA1 r ρ, r) = ctx.Φ₁ (r, ρ) := by
  rw [show (ctx.sA1 r ρ, r) = (geodesicCoordS ctx.hA (ctx.Φ₁ (r, ρ)),
      geodesicCoordR ctx.hA (ctx.Φ₁ (r, ρ))) from
    Prod.ext rfl (geodesicCoordR_crossCoordsHomeo_left hne₁ hint₁ (r, ρ)).symm]
  exact geodesicCoordInv_geodesicCoord ctx.hA _

theorem coordInv_A2 (r ρ : ℝ) : geodesicCoordInv ctx.hA (ctx.sA2 r ρ, r) = ctx.Φ₂ (r, ρ) := by
  rw [show (ctx.sA2 r ρ, r) = (geodesicCoordS ctx.hA (ctx.Φ₂ (r, ρ)),
      geodesicCoordR ctx.hA (ctx.Φ₂ (r, ρ))) from
    Prod.ext rfl (geodesicCoordR_crossCoordsHomeo_left hne₂ hint₂ (r, ρ)).symm]
  exact geodesicCoordInv_geodesicCoord ctx.hA _

theorem smul_coordInv_B1 (r ρ : ℝ) :
    δ₁ • geodesicCoordInv ctx.hB (ctx.sB1 r ρ, ρ) = ctx.Φ₁ (r, ρ) :=
  (geodesicCoordsHomeo (δ₁ * ctx.hB)).injective <| Prod.ext
    (by change geodesicCoordS (δ₁ * ctx.hB) _ = ctx.sB1 r ρ
        rw [geodesicCoordS_mul_smul, geodesicCoordS_geodesicCoordInv])
    (by change geodesicCoordR (δ₁ * ctx.hB) _ = geodesicCoordR (δ₁ * ctx.hB) (ctx.Φ₁ (r, ρ))
        rw [geodesicCoordR_mul_smul, geodesicCoordR_geodesicCoordInv,
          geodesicCoordR_crossCoordsHomeo_right])

theorem smul_coordInv_B2 (r ρ : ℝ) :
    δ₂ • geodesicCoordInv ctx.hB (ctx.sB2 r ρ, ρ) = ctx.Φ₂ (r, ρ) :=
  (geodesicCoordsHomeo (δ₂ * ctx.hB)).injective <| Prod.ext
    (by change geodesicCoordS (δ₂ * ctx.hB) _ = ctx.sB2 r ρ
        rw [geodesicCoordS_mul_smul, geodesicCoordS_geodesicCoordInv])
    (by change geodesicCoordR (δ₂ * ctx.hB) _ = geodesicCoordR (δ₂ * ctx.hB) (ctx.Φ₂ (r, ρ))
        rw [geodesicCoordR_mul_smul, geodesicCoordR_geodesicCoordInv,
          geodesicCoordR_crossCoordsHomeo_right])

theorem sA_sep {r ρ₁ ρ₂ : ℝ} (hr : |r| ≤ 2 * ctx.ε)
    (hρ₁ : |ρ₁| ≤ 2 * ctx.δ) (hρ₂ : |ρ₂| ≤ 2 * ctx.δ) :
    ctx.sA1 r ρ₁ < ctx.sA2 r ρ₂ ∧ ctx.sA2 r ρ₂ < ctx.sA1 r ρ₁ + ctx.ℓA := by
  have h1 := abs_lt.mp (ctx.hosc₁ (r, ρ₁) hr hρ₁).1
  have h2 := abs_lt.mp (ctx.hosc₂ (r, ρ₂) hr hρ₂).1
  exact ⟨by linarith [ctx.hdA_le1], by linarith [ctx.hdA_le2]⟩

theorem sB_sep {r₁ r₂ ρ : ℝ} (hr₁ : |r₁| ≤ 2 * ctx.ε) (hr₂ : |r₂| ≤ 2 * ctx.ε)
    (hρ : |ρ| ≤ 2 * ctx.δ) :
    ctx.sB1 r₁ ρ < ctx.sB2 r₂ ρ ∧ ctx.sB2 r₂ ρ < ctx.sB1 r₁ ρ + ctx.ℓB := by
  have h1 := abs_lt.mp (ctx.hosc₁ (r₁, ρ) hr₁ hρ).2
  have h2 := abs_lt.mp (ctx.hosc₂ (r₂, ρ) hr₂ hρ).2
  exact ⟨by linarith [ctx.hdB_le1], by linarith [ctx.hdB_le2]⟩

theorem bridge_strict_collarA (pos : Bool) {s ρ : ℝ} (hρ : |ρ| < ctx.δ)
    (hs : if pos then ctx.sB1 ctx.ε ρ < s ∧ s < ctx.sB2 ctx.ε ρ
      else ctx.sB2 (-ctx.ε) ρ < s ∧ s < ctx.sB1 (-ctx.ε) ρ + ctx.ℓB)
    {z : ℍ} (hzA : |geodesicCoordR ctx.hA z| < 2 * ctx.ε)
    (hp : hyperbolicSurfaceProj g hg (geodesicCoordInv ctx.hB (s, ρ)) =
      hyperbolicSurfaceProj g hg z) :
    if pos then ctx.ε < geodesicCoordR ctx.hA z else geodesicCoordR ctx.hA z < -ctx.ε := by
  have hmem : hyperbolicSurfaceProj g hg z ∈
      geodesicCollarSet hg hγA hneA (2 * ctx.ε) ∩ geodesicCollarSet hg hγB hneB (2 * ctx.δ) :=
    ⟨⟨z, hzA, rfl⟩, ⟨geodesicCoordInv ctx.hB (s, ρ), by
      change |geodesicCoordR ctx.hB _| < 2 * ctx.δ
      rw [geodesicCoordR_geodesicCoordInv]; dsimp only; linarith [ctx.hδ], hp⟩⟩
  rw [ctx.hinter_eq] at hmem
  have hε_le : |ctx.ε| ≤ 2 * ctx.ε := by rw [abs_of_pos ctx.hε]; linarith [ctx.hε]
  have hnegε_le : |-ctx.ε| ≤ 2 * ctx.ε := by rw [abs_neg, abs_of_pos ctx.hε]; linarith [ctx.hε]
  have hρ_le : |ρ| ≤ 2 * ctx.δ := by linarith [ctx.hδ]
  have hℓB := hyperbolicTranslationLength_pos g hg γB hγB hneB
  have hosc_1 := abs_lt.mp (ctx.hosc₁ (ctx.ε, ρ) hε_le hρ_le).2
  have hosc_1n := abs_lt.mp (ctx.hosc₁ (-ctx.ε, ρ) hnegε_le hρ_le).2
  have hosc_2 := abs_lt.mp (ctx.hosc₂ (ctx.ε, ρ) hε_le hρ_le).2
  have hosc_2n := abs_lt.mp (ctx.hosc₂ (-ctx.ε, ρ) hnegε_le hρ_le).2
  rcases hmem with ⟨_, ⟨p, hp_box, rfl⟩, hpeq⟩ | ⟨_, ⟨p, hp_box, rfl⟩, hpeq⟩
  · have hr_eq := (ctx.eq_of_proj_collarA hzA (by
      rw [geodesicCoordR_crossCoordsHomeo_left]; exact abs_lt.mpr hp_box.1) hpeq.symm).1
    rw [geodesicCoordR_crossCoordsHomeo_left] at hr_eq
    have hpB : hyperbolicSurfaceProj g hg (geodesicCoordInv ctx.hB (s, ρ)) =
        hyperbolicSurfaceProj g hg (geodesicCoordInv ctx.hB (ctx.sB1 p.1 p.2, p.2)) := by
      rw [hp, ← hpeq, ← ctx.smul_coordInv_B1 p.1 p.2]
      exact hyperbolicSurfaceProj_smul g hg ⟨δ₁, ctx.hδ₁⟩ _
    obtain ⟨hρ_eq, n, hn⟩ := ctx.eq_of_proj_collarB
      (by rw [geodesicCoordR_geodesicCoordInv]; dsimp only; linarith [ctx.hδ])
      (by rw [geodesicCoordR_geodesicCoordInv]; exact abs_lt.mpr hp_box.2) hpB
    simp only [geodesicCoordR_geodesicCoordInv] at hρ_eq
    simp only [geodesicCoordS_geodesicCoordInv, ← hρ_eq] at hn
    have hosc_p := abs_lt.mp (ctx.hosc₁ (p.1, ρ) (abs_lt.mpr hp_box.1).le hρ_le).2
    have hmono := strictMono_geodesicCoordS_right_of_crossingSign hne₁ hint₁ ctx.hpos₁ ρ
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
      have hn1 : n = 1 := int_eq_of_mul_between (k := 1) hℓB
        (by push_cast; linarith [ctx.hdB_le1, ctx.hdB_le2])
        (by push_cast; linarith [ctx.hdB_le1, ctx.hdB_le2])
      rw [hn1, Int.cast_one, one_mul] at hn; rw [hr_eq]; exact hmono.lt_iff_lt.mp (by linarith)
    · simp only [↓reduceIte] at hs ⊢
      have hn0 : n = 0 := int_eq_of_mul_between (k := 0) hℓB
        (by push_cast; linarith [ctx.hdB_le1, ctx.hdB_le2])
        (by push_cast; linarith [ctx.hdB_le1, ctx.hdB_le2])
      rw [hn0, Int.cast_zero, zero_mul, add_zero] at hn; rw [hr_eq]
      exact hmono.lt_iff_lt.mp (by linarith)
  · have hr_eq := (ctx.eq_of_proj_collarA hzA (by
      rw [geodesicCoordR_crossCoordsHomeo_left]; exact abs_lt.mpr hp_box.1) hpeq.symm).1
    rw [geodesicCoordR_crossCoordsHomeo_left] at hr_eq
    have hpB : hyperbolicSurfaceProj g hg (geodesicCoordInv ctx.hB (s, ρ)) =
        hyperbolicSurfaceProj g hg (geodesicCoordInv ctx.hB (ctx.sB2 p.1 p.2, p.2)) := by
      rw [hp, ← hpeq, ← ctx.smul_coordInv_B2 p.1 p.2]
      exact hyperbolicSurfaceProj_smul g hg ⟨δ₂, ctx.hδ₂⟩ _
    obtain ⟨hρ_eq, n, hn⟩ := ctx.eq_of_proj_collarB
      (by rw [geodesicCoordR_geodesicCoordInv]; dsimp only; linarith [ctx.hδ])
      (by rw [geodesicCoordR_geodesicCoordInv]; exact abs_lt.mpr hp_box.2) hpB
    simp only [geodesicCoordR_geodesicCoordInv] at hρ_eq
    simp only [geodesicCoordS_geodesicCoordInv, ← hρ_eq] at hn
    have hosc_p := abs_lt.mp (ctx.hosc₂ (p.1, ρ) (abs_lt.mpr hp_box.1).le hρ_le).2
    have hanti := strictAnti_geodesicCoordS_right_of_not_crossingSign hne₂ hint₂ ctx.hneg₂ ρ
    cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢ <;>
      have hn0 : n = 0 := int_eq_of_mul_between (k := 0) hℓB
        (by push_cast; linarith [ctx.hdB_le1, ctx.hdB_le2])
        (by push_cast; linarith [ctx.hdB_le1, ctx.hdB_le2]) <;>
      (rw [hn0, Int.cast_zero, zero_mul, add_zero] at hn; rw [hr_eq]
       exact hanti.lt_iff_gt.mp (by linarith))

private lemma uTurnParam_spec {u v : ℝ} (hmax : max (|u| / 3) |v| = 1) (hu1 : 1 ≤ u) :
    uTurnParam u v ∈ Icc (0 : ℝ) 1 ∧
      (u = 1 ∧ v = 1 ↔ uTurnParam u v = 0) ∧ (u = 1 ∧ v = -1 ↔ uTurnParam u v = 1) := by
  have hu3 : u ≤ 3 := by
    have := (le_max_left _ _).trans hmax.le; rw [abs_of_nonneg (by linarith)] at this; linarith
  have hv1 := abs_le.mp ((le_max_right _ _).trans hmax.le)
  have hcase : u = 3 ∨ v = 1 ∨ v = -1 := (max_eq_iff.mp hmax).elim
    (fun ⟨h1, _⟩ ↦ Or.inl (by rw [abs_of_nonneg (by linarith)] at h1; linarith))
    (fun ⟨h2, _⟩ ↦ Or.inr (eq_or_eq_neg_of_abs_eq h2))
  unfold uTurnParam; split_ifs with hv0
  · refine ⟨⟨by rcases hcase with rfl | rfl | rfl <;> linarith,
      by rcases hcase with rfl | rfl | rfl <;> linarith⟩,
      ⟨fun ⟨h1, h2⟩ ↦ by rw [h1, h2]; norm_num, fun h0 ↦ by
        rcases hcase with rfl | rfl | rfl <;> exact ⟨by linarith, by linarith⟩⟩,
      ⟨fun ⟨_, h2⟩ ↦ by linarith, fun h1 ↦ by rcases hcase with rfl | rfl | rfl <;> linarith⟩⟩
  · refine ⟨⟨by rcases hcase with rfl | rfl | rfl <;> linarith,
      by rcases hcase with rfl | rfl | rfl <;> linarith⟩,
      ⟨fun ⟨_, h2⟩ ↦ by linarith, fun h0 ↦ by rcases hcase with rfl | rfl | rfl <;> linarith⟩,
      ⟨fun ⟨h1, h2⟩ ↦ by rw [h1, h2]; norm_num, fun h1 ↦ by
        rcases hcase with rfl | rfl | rfl <;> exact ⟨by linarith, by linarith⟩⟩⟩

private lemma uTurnParam_inj {u₁ v₁ u₂ v₂ : ℝ} (hm1 : max (|u₁| / 3) |v₁| = 1)
    (hm2 : max (|u₂| / 3) |v₂| = 1) (hu1 : 1 ≤ u₁) (hu2 : 1 ≤ u₂)
    (heq : uTurnParam u₁ v₁ = uTurnParam u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have hc : ∀ {u v : ℝ}, max (|u| / 3) |v| = 1 → 1 ≤ u →
      (v = 1 ∧ 1 ≤ u ∧ u ≤ 3) ∨ (u = 3 ∧ -1 ≤ v ∧ v ≤ 1) ∨ (v = -1 ∧ 1 ≤ u ∧ u ≤ 3) := by
    intro u v hm hu
    have hu3 : u ≤ 3 := by
      have := (le_max_left _ _).trans hm.le; rw [abs_of_nonneg (by linarith)] at this; linarith
    have hv1 := abs_le.mp ((le_max_right _ _).trans hm.le)
    rcases max_eq_iff.mp hm with ⟨h1, _⟩ | ⟨h2, _⟩
    · rw [abs_of_nonneg (by linarith)] at h1; exact Or.inr (Or.inl ⟨by linarith, hv1⟩)
    · exact (eq_or_eq_neg_of_abs_eq h2).elim (fun h ↦ Or.inl ⟨h, hu, hu3⟩)
        (fun h ↦ Or.inr (Or.inr ⟨h, hu, hu3⟩))
  unfold uTurnParam at heq
  rcases hc hm1 hu1 with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;>
    rcases hc hm2 hu2 with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;>
    split_ifs at heq <;> exact ⟨by linarith, by linarith⟩

private lemma sA_chain {r : ℝ} (hr : |r| ≤ 2 * ctx.ε) :
    ctx.sA1 r ctx.δ < ctx.sA1 r (-ctx.δ) ∧ ctx.sA1 r (-ctx.δ) < ctx.sA2 r (-ctx.δ) ∧
    ctx.sA2 r (-ctx.δ) < ctx.sA2 r ctx.δ ∧ ctx.sA2 r ctx.δ < ctx.sA1 r ctx.δ + ctx.ℓA := by
  have hd : |-ctx.δ| ≤ 2 * ctx.δ := by rw [abs_neg, abs_of_pos ctx.hδ]; linarith [ctx.hδ]
  have hd' : |ctx.δ| ≤ 2 * ctx.δ := by rw [abs_of_pos ctx.hδ]; linarith [ctx.hδ]
  have hδ : -ctx.δ < ctx.δ := by linarith [ctx.hδ]
  exact ⟨strictAnti_geodesicCoordS_left_of_crossingSign hne₁ hint₁ ctx.hpos₁ r hδ,
    (ctx.sA_sep hr hd hd).1,
    strictMono_geodesicCoordS_left_of_not_crossingSign hne₂ hint₂ ctx.hneg₂ r hδ,
    (ctx.sA_sep hr hd' hd').2⟩

private lemma sAOuter_injOn_aux {r : ℝ} (hr : |r| ≤ 2 * ctx.ε) :
    Set.InjOn (fun z : ℂ ↦ ctx.sAOuter r z.re z.im) (rectBoundary 0 3 1) := by
  have h1anti := strictAnti_geodesicCoordS_left_of_crossingSign hne₁ hint₁ ctx.hpos₁ r
  have h2mono := strictMono_geodesicCoordS_left_of_not_crossingSign hne₂ hint₂ ctx.hneg₂ r
  obtain ⟨ha1, ha2, ha3, ha4⟩ := ctx.sA_chain hr
  have hbd : ∀ {z : ℂ}, z ∈ rectBoundary 0 3 1 → max (|z.re| / 3) |z.im| = 1 := fun hz ↦ by
    simpa only [zero_re, zero_im, sub_zero, div_one] using mem_rectBoundary_iff.mp hz
  have hv_abs : ∀ {z : ℂ}, max (|z.re| / 3) |z.im| = 1 → |z.re| ≤ 1 → |z.im| = 1 :=
    fun hm hx ↦ (max_eq_iff.mp hm).elim (fun ⟨h, _⟩ ↦ by linarith) And.left
  have hrange : ∀ {z : ℂ}, max (|z.re| / 3) |z.im| = 1 →
      (z.re ≤ -1 → ctx.sA2 r ctx.δ ≤ ctx.sAOuter r z.re z.im ∧
        ctx.sAOuter r z.re z.im ≤ ctx.sA1 r ctx.δ + ctx.ℓA) ∧
      (-1 < z.re ∧ z.re ≤ 1 ∧ 0 ≤ z.im →
        ctx.sA1 r ctx.δ < ctx.sAOuter r z.re z.im ∧
          ctx.sAOuter r z.re z.im ≤ ctx.sA1 r (-ctx.δ)) ∧
      (-1 < z.re ∧ z.re ≤ 1 ∧ z.im < 0 →
        ctx.sA2 r (-ctx.δ) ≤ ctx.sAOuter r z.re z.im ∧
          ctx.sAOuter r z.re z.im < ctx.sA2 r ctx.δ) ∧
      (1 < z.re → ctx.sA1 r (-ctx.δ) < ctx.sAOuter r z.re z.im ∧
        ctx.sAOuter r z.re z.im < ctx.sA2 r (-ctx.δ)) := by
    intro z hm; refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ ?_, fun h ↦ ?_⟩
    · unfold sAOuter; rw [ite_eq_left h]
      have ht := (uTurnParam_spec (u := -z.re) (v := -z.im) (by simpa using hm) (by linarith)).1
      exact ⟨by nlinarith [ht.1, ht.2, ha4], by nlinarith [ht.1, ht.2, ha4]⟩
    · unfold sAOuter; rw [ite_eq_right (not_le.mpr h1), ite_eq_left h2, ite_eq_left h3]
      exact ⟨h1anti (by nlinarith [ctx.hδ]), h1anti.antitone (by nlinarith [ctx.hδ])⟩
    · unfold sAOuter
      rw [ite_eq_right (not_le.mpr h1), ite_eq_left h2, ite_eq_right (not_le.mpr h3)]
      exact ⟨h2mono.monotone (by nlinarith [ctx.hδ]), h2mono (by nlinarith [ctx.hδ])⟩
    · unfold sAOuter; rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr h)]
      have ht := uTurnParam_spec hm h.le
      have hgt0 : 0 < uTurnParam z.re z.im :=
        lt_of_le_of_ne ht.1.1 fun h0 ↦ by linarith [(ht.2.1.mpr h0.symm).1]
      have hlt1 : uTurnParam z.re z.im < 1 :=
        lt_of_le_of_ne ht.1.2 fun h1 ↦ by linarith [(ht.2.2.mpr h1).1]
      exact ⟨by nlinarith [ha2], by nlinarith [ha2]⟩
  intro z₁ hz₁ z₂ hz₂ heq; dsimp only at heq
  have hm1 := hbd hz₁; have hm2 := hbd hz₂
  have h1 := hrange hm1; have h2 := hrange hm2
  have hneδ : -ctx.δ ≠ 0 := neg_ne_zero.mpr ctx.hδ.ne'
  by_cases a1 : z₁.re ≤ -1 <;> by_cases a2 : z₂.re ≤ -1
  · unfold sAOuter at heq; rw [ite_eq_left a1, ite_eq_left a2] at heq
    have ht_eq : uTurnParam (-z₁.re) (-z₁.im) = uTurnParam (-z₂.re) (-z₂.im) := by
      have hsub := sub_pos.mpr ha4; nlinarith only [heq, hsub]
    obtain ⟨hx, hy⟩ := uTurnParam_inj (u₁ := -z₁.re) (v₁ := -z₁.im) (u₂ := -z₂.re) (v₂ := -z₂.im)
      (by simpa using hm1) (by simpa using hm2) (by linarith) (by linarith) ht_eq
    exact Complex.ext (by linarith) (by linarith)
  · exfalso; have ha2' := not_le.mp a2
    by_cases b2 : z₂.re ≤ 1
    · rcases le_or_gt 0 z₂.im with c2 | c2
      · linarith only [heq, ha2, ha3, (h1.1 a1).1, (h2.2.1 ⟨ha2', b2, c2⟩).2]
      · linarith only [heq, (h1.1 a1).1, (h2.2.2.1 ⟨ha2', b2, c2⟩).2]
    · linarith only [heq, ha3, (h1.1 a1).1, (h2.2.2.2 (not_le.mp b2)).2]
  · exfalso; have ha1' := not_le.mp a1
    by_cases b1 : z₁.re ≤ 1
    · rcases le_or_gt 0 z₁.im with c1 | c1
      · linarith only [heq, ha2, ha3, (h2.1 a2).1, (h1.2.1 ⟨ha1', b1, c1⟩).2]
      · linarith only [heq, (h2.1 a2).1, (h1.2.2.1 ⟨ha1', b1, c1⟩).2]
    · linarith only [heq, ha3, (h2.1 a2).1, (h1.2.2.2 (not_le.mp b1)).2]
  · have ha1' := not_le.mp a1; have ha2' := not_le.mp a2
    by_cases b1 : z₁.re ≤ 1 <;> by_cases b2 : z₂.re ≤ 1
    · by_cases c1 : 0 ≤ z₁.im <;> by_cases c2 : 0 ≤ z₂.im
      · unfold sAOuter at heq
        rw [ite_eq_right a1, ite_eq_left b1, ite_eq_left c1, ite_eq_right a2, ite_eq_left b2,
          ite_eq_left c2] at heq
        have hx : z₁.re = z₂.re := mul_left_cancel₀ hneδ (h1anti.injective heq)
        have hv1 := hv_abs hm1 (abs_le.mpr ⟨ha1'.le, b1⟩)
        have hv2 := hv_abs hm2 (abs_le.mpr ⟨ha2'.le, b2⟩)
        rw [abs_of_nonneg c1] at hv1; rw [abs_of_nonneg c2] at hv2
        exact Complex.ext hx (hv1.trans hv2.symm)
      · exact absurd (by linarith only [heq, ha2, (h1.2.1 ⟨ha1', b1, c1⟩).2,
          (h2.2.2.1 ⟨ha2', b2, not_le.mp c2⟩).1]) id
      · exact absurd (by linarith only [heq, ha2, (h2.2.1 ⟨ha2', b2, c2⟩).2,
          (h1.2.2.1 ⟨ha1', b1, not_le.mp c1⟩).1]) id
      · unfold sAOuter at heq
        rw [ite_eq_right a1, ite_eq_left b1, ite_eq_right c1, ite_eq_right a2, ite_eq_left b2,
          ite_eq_right c2] at heq
        have hx : z₁.re = z₂.re := mul_left_cancel₀ hneδ (h2mono.injective heq)
        have hv1 := hv_abs hm1 (abs_le.mpr ⟨ha1'.le, b1⟩)
        have hv2 := hv_abs hm2 (abs_le.mpr ⟨ha2'.le, b2⟩)
        rw [abs_of_neg (not_le.mp c1)] at hv1; rw [abs_of_neg (not_le.mp c2)] at hv2
        exact Complex.ext hx (by linarith)
    · exfalso; rcases le_or_gt 0 z₁.im with c1 | c1
      · linarith only [heq, (h1.2.1 ⟨ha1', b1, c1⟩).2, (h2.2.2.2 (not_le.mp b2)).1]
      · linarith only [heq, (h1.2.2.1 ⟨ha1', b1, c1⟩).1, (h2.2.2.2 (not_le.mp b2)).2]
    · exfalso; rcases le_or_gt 0 z₂.im with c2 | c2
      · linarith only [heq, (h2.2.1 ⟨ha2', b2, c2⟩).2, (h1.2.2.2 (not_le.mp b1)).1]
      · linarith only [heq, (h2.2.2.1 ⟨ha2', b2, c2⟩).1, (h1.2.2.2 (not_le.mp b1)).2]
    · unfold sAOuter at heq
      rw [ite_eq_right a1, ite_eq_right b1, ite_eq_right a2, ite_eq_right b2] at heq
      have ht_eq : uTurnParam z₁.re z₁.im = uTurnParam z₂.re z₂.im := by
        have hsub := sub_pos.mpr ha2; nlinarith only [heq, hsub]
      obtain ⟨hx, hy⟩ := uTurnParam_inj hm1 hm2 (not_le.mp b1).le (not_le.mp b2).le ht_eq
      exact Complex.ext hx hy

theorem sAOuter_bijective {r : ℝ} (hr : |r| ≤ 2 * ctx.ε) :
    (∀ z ∈ rectBoundary 0 3 1,
      ctx.sA1 r ctx.δ < ctx.sAOuter r z.re z.im ∧
        ctx.sAOuter r z.re z.im ≤ ctx.sA1 r ctx.δ + ctx.ℓA) ∧
    Set.InjOn (fun z : ℂ ↦ ctx.sAOuter r z.re z.im) (rectBoundary 0 3 1) ∧
    (∀ s ∈ Ioc (ctx.sA1 r ctx.δ) (ctx.sA1 r ctx.δ + ctx.ℓA),
      ∃ z ∈ rectBoundary 0 3 1, ctx.sAOuter r z.re z.im = s) := by
  have h1anti := strictAnti_geodesicCoordS_left_of_crossingSign hne₁ hint₁ ctx.hpos₁ r
  have h2mono := strictMono_geodesicCoordS_left_of_not_crossingSign hne₂ hint₂ ctx.hneg₂ r
  obtain ⟨ha1, ha2, ha3, ha4⟩ := ctx.sA_chain hr
  have hbd_norm : ∀ {z : ℂ}, z ∈ rectBoundary 0 3 1 → max (|z.re| / 3) |z.im| = 1 := fun hz ↦ by
    simpa only [zero_re, zero_im, sub_zero, div_one] using mem_rectBoundary_iff.mp hz
  refine ⟨?_, ctx.sAOuter_injOn_aux hr, ?_⟩
  · intro z hz
    have hm := hbd_norm hz; unfold sAOuter; split_ifs with h1 h2 h3
    · have ht := (uTurnParam_spec (u := -z.re) (v := -z.im) (by simpa using hm) (by linarith)).1
      exact ⟨by nlinarith [ht.1, ht.2, ha1, ha2, ha3, ha4], by nlinarith [ht.1, ht.2, ha4]⟩
    · have hu_gt : -1 < z.re := not_le.mp h1
      exact ⟨h1anti (by nlinarith [ctx.hδ]),
        by linarith [h1anti.antitone (by nlinarith [ctx.hδ] : -ctx.δ ≤ -ctx.δ * z.re)]⟩
    · have hu_gt : -1 < z.re := not_le.mp h1
      exact ⟨by linarith [h2mono.monotone (by nlinarith [ctx.hδ] : -ctx.δ ≤ -ctx.δ * z.re)],
        by linarith [h2mono (by nlinarith [ctx.hδ] : -ctx.δ * z.re < ctx.δ)]⟩
    · have ht := (uTurnParam_spec hm (by linarith)).1
      exact ⟨by nlinarith [ht.1, ht.2, ha1, ha2], by nlinarith [ht.1, ht.2, ha2, ha3, ha4]⟩
  · intro s hs
    have hcont1 : Continuous (fun u : ℝ ↦ ctx.sA1 r (-ctx.δ * u)) :=
      ((continuous_fst.comp (geodesicCoordsHomeo ctx.hA).continuous).comp ctx.Φ₁.continuous).comp
        (continuous_const.prodMk (continuous_const.mul continuous_id))
    have hcont2 : Continuous (fun u : ℝ ↦ ctx.sA2 r (-ctx.δ * u)) :=
      ((continuous_fst.comp (geodesicCoordsHomeo ctx.hA).continuous).comp ctx.Φ₂.continuous).comp
        (continuous_const.prodMk (continuous_const.mul continuous_id))
    have hRU : ∀ t ∈ Icc (0 : ℝ) 1,
        ∃ z ∈ rectBoundary 0 3 1, 1 ≤ z.re ∧ uTurnParam z.re z.im = t := by
      intro t ht
      by_cases h1 : t ≤ 1 / 3
      · refine ⟨⟨1 + 6 * t, 1⟩, ?_, by linarith [ht.1],
          by unfold uTurnParam; rw [ite_eq_left (by norm_num)]; ring⟩
        change max (|1 + 6 * t - 0| / 3) (|(1 : ℝ) - 0| / 1) = 1
        simp only [sub_zero, div_one, abs_one]
        exact max_eq_right (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith)
      · by_cases h2 : t ≤ 2 / 3
        · refine ⟨⟨3, 3 - 6 * t⟩, ?_, by norm_num, by unfold uTurnParam; split_ifs <;> ring⟩
          change max (|(3 : ℝ) - 0| / 3) (|3 - 6 * t - 0| / 1) = 1
          simp only [sub_zero, div_one, show |(3 : ℝ)| / 3 = 1 by norm_num]
          exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
        · refine ⟨⟨7 - 6 * t, -1⟩, ?_, by linarith [ht.2],
            by unfold uTurnParam; rw [ite_eq_right (by norm_num)]; ring⟩
          change max (|7 - 6 * t - 0| / 3) (|-(1 : ℝ) - 0| / 1) = 1
          simp only [sub_zero, div_one, abs_neg, abs_one]
          exact max_eq_right (by rw [abs_of_nonneg (by linarith [ht.2])]; linarith)
    by_cases h1 : s ≤ ctx.sA1 r (-ctx.δ)
    · obtain ⟨u, hu, hsu⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hcont1.continuousOn
        ⟨by simpa using hs.1.le, by simpa using h1⟩
      have hu_gt : -1 < u := lt_of_le_of_ne hu.1 fun h ↦ by
        rw [← h] at hsu; simp at hsu; linarith [hs.1]
      refine ⟨⟨u, 1⟩, by
        change max (|u - 0| / 3) (|(1 : ℝ) - 0| / 1) = 1
        simp only [sub_zero, div_one, abs_one]
        have hau : |u| ≤ 1 := abs_le.mpr hu; exact max_eq_right (by linarith), ?_⟩
      unfold sAOuter
      rw [ite_eq_right (not_le.mpr hu_gt), ite_eq_left hu.2, ite_eq_left (by norm_num)]; exact hsu
    · by_cases h2 : s < ctx.sA2 r (-ctx.δ)
      · let t := (s - ctx.sA1 r (-ctx.δ)) / (ctx.sA2 r (-ctx.δ) - ctx.sA1 r (-ctx.δ))
        have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (sub_pos.mpr (not_le.mp h1)) (sub_pos.mpr ha2),
          (div_lt_one (sub_pos.mpr ha2)).mpr (sub_lt_sub_right h2 _)⟩
        obtain ⟨z, hz, hzre, hzt⟩ := hRU t ⟨ht.1.le, ht.2.le⟩
        have hzgt : 1 < z.re := lt_of_le_of_ne hzre fun h ↦ by
          have hmv := (uTurnParam_spec (hbd_norm hz) hzre).2
          have hv1 : |z.im| = 1 := (max_eq_iff.mp (hbd_norm hz)).elim
            (fun ⟨h3, _⟩ ↦ by rw [← h] at h3; norm_num at h3) And.left
          rcases eq_or_eq_neg_of_abs_eq hv1 with hv | hv
          · linarith [hmv.1.mp ⟨h.symm, hv⟩, ht.1]
          · linarith [hmv.2.mp ⟨h.symm, hv⟩, ht.2]
        refine ⟨z, hz, ?_⟩
        unfold sAOuter; rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr hzgt), hzt]
        dsimp only [t]; field_simp [(sub_pos.mpr ha2).ne']; ring
      · by_cases h3 : s < ctx.sA2 r ctx.δ
        · obtain ⟨u, hu, hsu⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 1)
            hcont2.continuousOn ⟨by simpa using not_lt.mp h2, by simpa using h3.le⟩
          have hu_gt : -1 < u := lt_of_le_of_ne hu.1 fun h ↦ by
            rw [← h] at hsu; simp at hsu; linarith
          refine ⟨⟨u, -1⟩, by
            change max (|u - 0| / 3) (|-(1 : ℝ) - 0| / 1) = 1
            simp only [sub_zero, div_one, abs_neg, abs_one]
            have hau : |u| ≤ 1 := abs_le.mpr hu; exact max_eq_right (by linarith), ?_⟩
          unfold sAOuter
          rw [ite_eq_right (not_le.mpr hu_gt), ite_eq_left hu.2, ite_eq_right (by norm_num)]
          exact hsu
        · let t := (s - ctx.sA2 r ctx.δ) / (ctx.sA1 r ctx.δ + ctx.ℓA - ctx.sA2 r ctx.δ)
          have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr (not_lt.mp h3))
            (sub_pos.mpr ha4).le, (div_le_one (sub_pos.mpr ha4)).mpr (sub_le_sub_right hs.2 _)⟩
          obtain ⟨z, hz, hzre, hzt⟩ := hRU t ht
          refine ⟨-z, by
            rw [mem_rectBoundary_iff]
            simpa only [zero_re, zero_im, sub_zero, div_one, neg_re, neg_im, abs_neg] using
              mem_rectBoundary_iff.mp hz, ?_⟩
          unfold sAOuter; rw [ite_eq_left (by simp; linarith)]
          simp only [Complex.neg_re, Complex.neg_im, neg_neg, hzt]
          dsimp only [t]; field_simp [(sub_pos.mpr ha4).ne']; ring

theorem psi_eq_outer_of_scale_ge_one (pos : Bool) {z : ℂ} (hz : z ∈ rectModelTwo)
    (hs : 1 ≤ rectScale z) :
    ctx.psi pos z = hyperbolicSurfaceProj g hg
      (geodesicCoordInv ctx.hA
        (ctx.sAOuter (ctx.rVal pos z) (z.re / rectScale z) (z.im / rectScale z),
          ctx.rVal pos z)) := by
  unfold psi; split_ifs with hle
  · have hs1 : rectScale z = 1 := le_antisymm hle hs
    obtain ⟨hx, hy⟩ := (rectScale_le_one_iff_of_mem hz).mp hle
    have hy1 : |z.im| = 1 := (max_eq_iff.mp hs1).elim (fun ⟨h, _⟩ ↦ by linarith) And.left
    have hr : ctx.rVal pos z = (if pos then ctx.ε else -ctx.ε) := by
      unfold rVal; rw [hs1]; cases pos <;> norm_num
    rw [hs1, div_one, div_one, hr]; unfold sAOuter
    rw [ite_eq_right (by linarith [(abs_lt.mp hx).1]), ite_eq_left (abs_lt.mp hx).2.le]
    rcases eq_or_eq_neg_of_abs_eq hy1 with hyt | hyb
    · rw [hyt, ite_eq_left (by norm_num), ctx.coordInv_A1]; unfold sBBridge; cases pos
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, sub_self, zero_mul, zero_add, one_mul,
          show ctx.sB1 (-ctx.ε) (-ctx.δ * z.re) + ctx.ℓB =
            ctx.sB1 (-ctx.ε) (-ctx.δ * z.re) + ((1 : ℤ) : ℝ) * ctx.ℓB by simp,
          geodesicCoordInv_add_zpow hg hγB hneB 1, zpow_one, ← ctx.smul_coordInv_B1]
        exact (hyperbolicSurfaceProj_smul g hg ⟨γB, hγB⟩ _).trans
          (hyperbolicSurfaceProj_smul g hg ⟨δ₁, ctx.hδ₁⟩ _).symm
      · simp only [↓reduceIte]
        rw [show (1 - (1 : ℝ)) / 2 = 0 by norm_num, sub_zero, one_mul, zero_mul, add_zero,
          ← ctx.smul_coordInv_B1]
        exact (hyperbolicSurfaceProj_smul g hg ⟨δ₁, ctx.hδ₁⟩ _).symm
    · rw [hyb, ite_eq_right (by norm_num), ctx.coordInv_A2]; unfold sBBridge; cases pos
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show (-(1 : ℝ) + 1) / 2 = 0 by norm_num, sub_zero, one_mul, zero_mul, add_zero,
          ← ctx.smul_coordInv_B2]
        exact (hyperbolicSurfaceProj_smul g hg ⟨δ₂, ctx.hδ₂⟩ _).symm
      · simp only [↓reduceIte]
        rw [show (1 - -(1 : ℝ)) / 2 = 1 by norm_num, sub_self, zero_mul, zero_add, one_mul,
          ← ctx.smul_coordInv_B2]
        exact (hyperbolicSurfaceProj_smul g hg ⟨δ₂, ctx.hδ₂⟩ _).symm
  · rfl

private lemma abs_im_eq_rectScale {z : ℂ} (hre : |z.re| ≤ rectScale z) (hs : 0 < rectScale z) :
    |z.im| = rectScale z := by
  unfold rectScale at hre hs ⊢
  exact (max_eq_iff.mp rfl).elim (fun ⟨h, _⟩ ↦ by linarith) And.left

private lemma rectScale_of_im_zero {z : ℂ} (h0 : z.im = 0) : rectScale z = |z.re| / 3 := by
  unfold rectScale; rw [h0, abs_zero, max_eq_left (div_nonneg (abs_nonneg _) (by norm_num))]

private lemma cont_sA1 : Continuous (fun p : ℝ × ℝ ↦ ctx.sA1 p.1 p.2) :=
  (continuous_fst.comp (geodesicCoordsHomeo ctx.hA).continuous).comp ctx.Φ₁.continuous

private lemma cont_sA2 : Continuous (fun p : ℝ × ℝ ↦ ctx.sA2 p.1 p.2) :=
  (continuous_fst.comp (geodesicCoordsHomeo ctx.hA).continuous).comp ctx.Φ₂.continuous

private lemma cont_rVal (pos : Bool) : Continuous (ctx.rVal pos) :=
  continuous_const.mul (continuous_const.sub continuous_rectScale)

private lemma contOn_re_div :
    ContinuousOn (fun z : ℂ ↦ z.re / rectScale z) {z : ℂ | 1 ≤ rectScale z} :=
  Complex.continuous_re.continuousOn.div continuous_rectScale.continuousOn
    fun _ hz ↦ (lt_of_lt_of_le zero_lt_one hz).ne'

private lemma contOn_im_div :
    ContinuousOn (fun z : ℂ ↦ z.im / rectScale z) {z : ℂ | 1 ≤ rectScale z} :=
  Complex.continuous_im.continuousOn.div continuous_rectScale.continuousOn
    fun _ hz ↦ (lt_of_lt_of_le zero_lt_one hz).ne'

private lemma contOn_comb {s : Set ℂ} {f g h : ℂ → ℝ} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) (hh : ContinuousOn h s) :
    ContinuousOn (fun z ↦ (1 - f z) * g z + f z * h z) s :=
  ((continuousOn_const.sub hf).mul hg).add (hf.mul hh)

theorem continuousOn_sAOuter_right (pos : Bool) :
    ContinuousOn
      (fun z : ℂ ↦ ctx.sAOuter (ctx.rVal pos z) (z.re / rectScale z) (z.im / rectScale z))
      {z : ℂ | 1 ≤ rectScale z ∧ 0 ≤ z.re} := by
  have hT := isClosed_le (continuous_const (y := (0 : ℝ))) Complex.continuous_im
  have hB := isClosed_le Complex.continuous_im (continuous_const (y := (0 : ℝ)))
  have h1c : Continuous (fun z : ℂ ↦ ctx.sA1 (ctx.rVal pos z) (-ctx.δ)) :=
    ctx.cont_sA1.comp ((ctx.cont_rVal pos).prodMk continuous_const)
  have h2c : Continuous (fun z : ℂ ↦ ctx.sA2 (ctx.rVal pos z) (-ctx.δ)) :=
    ctx.cont_sA2.comp ((ctx.cont_rVal pos).prodMk continuous_const)
  refine continuousOn_of_closed_cover (isClosed_le Complex.continuous_re continuous_rectScale)
    (isClosed_le continuous_rectScale Complex.continuous_re)
    (fun z _ ↦ le_total z.re (rectScale z)) ?_ ?_
  · refine continuousOn_of_closed_cover hT hB (fun z _ ↦ le_total 0 z.im) ?_ ?_
    · refine (ctx.cont_sA1.comp_continuousOn ((ctx.cont_rVal pos).continuousOn.prodMk
        ((continuousOn_const (c := -ctx.δ)).mul
          (contOn_re_div.mono (by intro _ hz; exact hz.1.1.1))))).congr fun z hz ↦ ?_
      have hs : 0 < rectScale z := by linarith [hz.1.1.1]
      unfold sAOuter; dsimp only [Function.comp_apply, Pi.mul_apply]
      rw [ite_eq_right (not_le.mpr (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0)
        (div_nonneg hz.1.1.2 hs.le))), ite_eq_left ((div_le_one hs).mpr hz.1.2),
        ite_eq_left (div_nonneg hz.2 hs.le)]
    · refine (ctx.cont_sA2.comp_continuousOn ((ctx.cont_rVal pos).continuousOn.prodMk
        ((continuousOn_const (c := -ctx.δ)).mul
          (contOn_re_div.mono (by intro _ hz; exact hz.1.1.1))))).congr fun z hz ↦ ?_
      have hs : 0 < rectScale z := by linarith [hz.1.1.1]
      have hne0 : z.im ≠ 0 := fun h0 ↦ by
        have h1 := abs_im_eq_rectScale (by rw [abs_of_nonneg hz.1.1.2]; exact hz.1.2) hs
        rw [h0, abs_zero] at h1; linarith
      unfold sAOuter; dsimp only [Function.comp_apply, Pi.mul_apply]
      rw [ite_eq_right (not_le.mpr (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0)
        (div_nonneg hz.1.1.2 hs.le))), ite_eq_left ((div_le_one hs).mpr hz.1.2),
        ite_eq_right (not_le.mpr (div_neg_of_neg_of_pos (lt_of_le_of_ne hz.2 hne0) hs))]
  · refine continuousOn_of_closed_cover hT hB (fun z _ ↦ le_total 0 z.im) ?_ ?_
    · have ht_c : ContinuousOn (fun z : ℂ ↦ (z.re / rectScale z - z.im / rectScale z) / 6)
          {z : ℂ | 1 ≤ rectScale z} := (contOn_re_div.sub contOn_im_div).div_const 6
      refine (contOn_comb (ht_c.mono (by intro _ hz; exact hz.1.1.1))
        h1c.continuousOn h2c.continuousOn).congr fun z hz ↦ ?_
      have hs : 0 < rectScale z := by linarith [hz.1.1.1]
      have hu1 : 1 ≤ z.re / rectScale z := (one_le_div hs).mpr hz.1.2
      unfold sAOuter; dsimp only; rw [ite_eq_right (by linarith)]
      split_ifs with h2 h3
      · have hueq : z.re / rectScale z = 1 := le_antisymm h2 hu1
        have hre : z.re = rectScale z := (div_eq_one_iff_eq hs.ne').mp hueq
        have hy := abs_im_eq_rectScale (by rw [hre, abs_of_pos hs]) hs
        rw [abs_of_nonneg hz.2] at hy
        rw [hueq, (div_eq_one_iff_eq hs.ne').mpr hy]; norm_num
      · exact absurd (div_nonneg hz.2 hs.le) h3
      · unfold uTurnParam; rw [ite_eq_left (div_nonneg hz.2 hs.le)]
    · have ht_c : ContinuousOn (fun z : ℂ ↦ (6 - z.re / rectScale z - z.im / rectScale z) / 6)
          {z : ℂ | 1 ≤ rectScale z} :=
        (((continuousOn_const (c := (6 : ℝ))).sub contOn_re_div).sub contOn_im_div).div_const 6
      refine (contOn_comb (ht_c.mono (by intro _ hz; exact hz.1.1.1))
        h1c.continuousOn h2c.continuousOn).congr fun z hz ↦ ?_
      have hs : 0 < rectScale z := by linarith [hz.1.1.1]
      have hge : rectScale z ≤ z.re := hz.1.2
      have hu1 : 1 ≤ z.re / rectScale z := (one_le_div hs).mpr hge
      unfold sAOuter; dsimp only; rw [ite_eq_right (by linarith)]
      split_ifs with h2 h3
      · have hre : z.re = rectScale z := (div_eq_one_iff_eq hs.ne').mp (le_antisymm h2 hu1)
        have hy := abs_im_eq_rectScale (by rw [hre, abs_of_pos hs]) hs
        rw [abs_of_nonpos hz.2] at hy
        linarith [(div_eq_iff hs.ne').mpr (by linarith : z.im = (-1) * rectScale z)]
      · have hueq : z.re / rectScale z = 1 := le_antisymm h2 hu1
        have hre : z.re = rectScale z := (div_eq_one_iff_eq hs.ne').mp hueq
        have hy := abs_im_eq_rectScale (by rw [hre, abs_of_pos hs]) hs
        rw [abs_of_nonpos hz.2] at hy
        rw [hueq, (div_eq_iff hs.ne').mpr (by linarith : z.im = (-1) * rectScale z)]; norm_num
      · unfold uTurnParam
        by_cases hv0 : z.im = 0
        · have hpos : 0 < z.re := by linarith
          have hs_eq := rectScale_of_im_zero hv0; rw [abs_of_pos hpos] at hs_eq
          have hu3 : z.re / rectScale z = 3 := by rw [hs_eq]; field_simp [hpos.ne']
          rw [hv0, zero_div, ite_eq_left le_rfl, hu3]; norm_num
        · rw [ite_eq_right (not_le.mpr (div_neg_of_neg_of_pos (lt_of_le_of_ne hz.2 hv0) hs))]

theorem continuousOn_sAOuterJ1_left (pos : Bool) :
    ContinuousOn
      (fun z : ℂ ↦ ctx.sAOuterJ1 (ctx.rVal pos z) (z.re / rectScale z) (z.im / rectScale z))
      {z : ℂ | 1 ≤ rectScale z ∧ z.re ≤ 0} := by
  have hT := isClosed_le (continuous_const (y := (0 : ℝ))) Complex.continuous_im
  have hB := isClosed_le Complex.continuous_im (continuous_const (y := (0 : ℝ)))
  have h2c : Continuous (fun z : ℂ ↦ ctx.sA2 (ctx.rVal pos z) ctx.δ) :=
    ctx.cont_sA2.comp ((ctx.cont_rVal pos).prodMk continuous_const)
  have h1c : Continuous (fun z : ℂ ↦ ctx.sA1 (ctx.rVal pos z) ctx.δ + ctx.ℓA) :=
    (ctx.cont_sA1.comp ((ctx.cont_rVal pos).prodMk continuous_const)).add continuous_const
  refine continuousOn_of_closed_cover (isClosed_le Complex.continuous_re continuous_rectScale.neg)
    (isClosed_le continuous_rectScale.neg Complex.continuous_re)
    (fun z _ ↦ le_total z.re (-rectScale z)) ?_ ?_
  · refine continuousOn_of_closed_cover hT hB (fun z _ ↦ le_total 0 z.im) ?_ ?_
    · have ht_c : ContinuousOn (fun z : ℂ ↦ (6 + z.re / rectScale z + z.im / rectScale z) / 6)
          {z : ℂ | 1 ≤ rectScale z} :=
        (((continuousOn_const (c := (6 : ℝ))).add contOn_re_div).add contOn_im_div).div_const 6
      refine (contOn_comb (ht_c.mono (by intro _ hz; exact hz.1.1.1))
        h2c.continuousOn h1c.continuousOn).congr fun z hz ↦ ?_
      have hs : 0 < rectScale z := by linarith [hz.1.1.1]
      have hle : z.re ≤ -rectScale z := hz.1.2
      unfold sAOuterJ1; dsimp only
      rw [ite_eq_left ((div_le_iff₀ hs).mpr (by linarith))]; unfold uTurnParam
      by_cases hv0 : z.im = 0
      · have hneg : z.re < 0 := by linarith
        have hs_eq := rectScale_of_im_zero hv0; rw [abs_of_neg hneg] at hs_eq
        have hu3 : z.re / rectScale z = -3 := by rw [hs_eq]; field_simp [hneg.ne]
        rw [hv0, zero_div, neg_zero, ite_eq_left le_rfl, hu3]; norm_num
      · rw [ite_eq_right
          (not_le.mpr (neg_lt_zero.mpr (div_pos (lt_of_le_of_ne hz.2 (Ne.symm hv0)) hs)))]
        ring
    · have ht_c : ContinuousOn (fun z : ℂ ↦ (-(z.re / rectScale z) + z.im / rectScale z) / 6)
          {z : ℂ | 1 ≤ rectScale z} := (contOn_re_div.neg.add contOn_im_div).div_const 6
      refine (contOn_comb (ht_c.mono (by intro _ hz; exact hz.1.1.1))
        h2c.continuousOn h1c.continuousOn).congr fun z hz ↦ ?_
      have hs : 0 < rectScale z := by linarith [hz.1.1.1]
      have hle : z.re ≤ -rectScale z := hz.1.2
      unfold sAOuterJ1; dsimp only
      rw [ite_eq_left ((div_le_iff₀ hs).mpr (by linarith))]; unfold uTurnParam
      rw [ite_eq_left (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hz.2 hs.le))]
      ring
  · refine continuousOn_of_closed_cover hT hB (fun z _ ↦ le_total 0 z.im) ?_ ?_
    · refine ((ctx.cont_sA1.comp_continuousOn ((ctx.cont_rVal pos).continuousOn.prodMk
        ((continuousOn_const (c := -ctx.δ)).mul
          (contOn_re_div.mono (by intro _ hz; exact hz.1.1.1))))).add
        (continuousOn_const (c := ctx.ℓA))).congr fun z hz ↦ ?_
      have hs : 0 < rectScale z := by linarith [hz.1.1.1]
      have hge : -rectScale z ≤ z.re := hz.1.2
      have hu_ge : -1 ≤ z.re / rectScale z := (le_div_iff₀ hs).mpr (by linarith)
      unfold sAOuterJ1; dsimp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply]
      split_ifs with h1 h2
      · have hueq : z.re / rectScale z = -1 := le_antisymm h1 hu_ge
        have hre : z.re = -rectScale z := by have := (div_eq_iff hs.ne').mp hueq; linarith
        have hy := abs_im_eq_rectScale (by rw [hre, abs_neg, abs_of_pos hs]) hs
        rw [abs_of_nonneg hz.2] at hy
        rw [hueq, (div_eq_one_iff_eq hs.ne').mpr hy]; unfold uTurnParam
        rw [ite_eq_right (by norm_num), show (6 - -(-1 : ℝ) - -(1 : ℝ)) / 6 = 1 by norm_num]; ring
      · rfl
      · exact absurd (div_nonneg hz.2 hs.le) h2
    · refine (ctx.cont_sA2.comp_continuousOn ((ctx.cont_rVal pos).continuousOn.prodMk
        ((continuousOn_const (c := -ctx.δ)).mul
          (contOn_re_div.mono (by intro _ hz; exact hz.1.1.1))))).congr fun z hz ↦ ?_
      have hs : 0 < rectScale z := by linarith [hz.1.1.1]
      have hge : -rectScale z ≤ z.re := hz.1.2
      have hu_ge : -1 ≤ z.re / rectScale z := (le_div_iff₀ hs).mpr (by linarith)
      have hv_neg : z.im / rectScale z = -1 := by
        have hy := abs_im_eq_rectScale (by rw [abs_of_nonpos hz.1.1.2]; linarith) hs
        rw [abs_of_nonpos hz.2] at hy; exact (div_eq_iff hs.ne').mpr (by linarith)
      unfold sAOuterJ1; dsimp only [Function.comp_apply, Pi.mul_apply]
      split_ifs with h1 h2
      · rw [le_antisymm h1 hu_ge, hv_neg]; unfold uTurnParam
        rw [ite_eq_left (by norm_num), show (-(-1 : ℝ) - -(-1 : ℝ)) / 6 = 0 by norm_num]; ring
      · linarith
      · rfl

theorem continuousOn_psi (pos : Bool) : ContinuousOn (ctx.psi pos) rectModelTwo := by
  have hp_c := (isCoveringMap_hyperbolicSurfaceProj g hg).continuous
  have hcA_inv := (geodesicCoordsHomeo ctx.hA).symm.continuous
  have hcB_inv := (geodesicCoordsHomeo ctx.hB).symm.continuous
  have hcsB1 : Continuous (fun p : ℝ × ℝ ↦ ctx.sB1 p.1 p.2) :=
    (continuous_fst.comp (geodesicCoordsHomeo (δ₁ * ctx.hB)).continuous).comp ctx.Φ₁.continuous
  have hcsB2 : Continuous (fun p : ℝ × ℝ ↦ ctx.sB2 p.1 p.2) :=
    (continuous_fst.comp (geodesicCoordsHomeo (δ₂ * ctx.hB)).continuous).comp ctx.Φ₂.continuous
  refine continuousOn_of_closed_cover (isClosed_le continuous_rectScale continuous_const)
    (isClosed_le continuous_const continuous_rectScale) (fun z _ ↦ le_total (rectScale z) 1) ?_ ?_
  · have hbr_c : Continuous (fun z : ℂ ↦ hyperbolicSurfaceProj g hg
        (geodesicCoordInv ctx.hB (ctx.sBBridge pos z.re z.im, -ctx.δ * z.re))) := by
      refine hp_c.comp (hcB_inv.comp
        (Continuous.prodMk ?_ (continuous_const.mul Complex.continuous_re)))
      have harg : Continuous (fun z : ℂ ↦ (if pos then ctx.ε else -ctx.ε, -ctx.δ * z.re)) :=
        continuous_const.prodMk (continuous_const.mul Complex.continuous_re)
      unfold sBBridge; cases pos
      · simp only [Bool.false_eq_true, ↓reduceIte] at harg ⊢
        exact ((continuous_const.sub ((Complex.continuous_im.add continuous_const).div_const 2)).mul
          (hcsB2.comp harg)).add (((Complex.continuous_im.add continuous_const).div_const 2).mul
          ((hcsB1.comp harg).add continuous_const))
      · simp only [↓reduceIte] at harg ⊢
        exact ((continuous_const.sub ((continuous_const.sub Complex.continuous_im).div_const 2)).mul
          (hcsB1.comp harg)).add (((continuous_const.sub Complex.continuous_im).div_const 2).mul
          (hcsB2.comp harg))
    exact hbr_c.continuousOn.congr fun z hz ↦ by
      have hle : rectScale z ≤ 1 := hz.2; unfold psi; rw [ite_eq_left hle]
  · refine continuousOn_of_closed_cover (isClosed_le Complex.continuous_re continuous_const)
      (isClosed_le continuous_const Complex.continuous_re) (fun z _ ↦ le_total z.re 0) ?_ ?_
    · refine (hp_c.comp_continuousOn (hcA_inv.comp_continuousOn
        (((ctx.continuousOn_sAOuterJ1_left pos).mono (by intro _ hz; exact ⟨hz.1.2, hz.2⟩)).prodMk
          (ctx.cont_rVal pos).continuousOn))).congr fun z hz ↦ ?_
      rw [ctx.psi_eq_outer_of_scale_ge_one pos hz.1.1 hz.1.2]; dsimp only [Function.comp_apply]
      change hyperbolicSurfaceProj g hg (geodesicCoordInv ctx.hA _) =
        hyperbolicSurfaceProj g hg (geodesicCoordInv ctx.hA _)
      have hs : 0 < rectScale z := lt_of_lt_of_le zero_lt_one hz.1.2
      have hu_le : z.re / rectScale z ≤ 0 := div_nonpos_of_nonpos_of_nonneg hz.2 hs.le
      unfold sAOuter sAOuterJ1
      by_cases h1 : z.re / rectScale z ≤ -1
      · rw [ite_eq_left h1, ite_eq_left h1]
      · rw [ite_eq_right h1, ite_eq_left (hu_le.trans zero_le_one), ite_eq_right h1]
        by_cases h3 : 0 ≤ z.im / rectScale z
        · rw [ite_eq_left h3, ite_eq_left h3,
            show ctx.sA1 (ctx.rVal pos z) (-ctx.δ * (z.re / rectScale z)) + ctx.ℓA =
              ctx.sA1 (ctx.rVal pos z) (-ctx.δ * (z.re / rectScale z)) + ((1 : ℤ) : ℝ) * ctx.ℓA
              by simp,
            geodesicCoordInv_add_zpow hg hγA hneA 1, zpow_one]
          exact (hyperbolicSurfaceProj_smul g hg ⟨γA, hγA⟩ _).symm
        · rw [ite_eq_right h3, ite_eq_right h3]
    · refine (hp_c.comp_continuousOn (hcA_inv.comp_continuousOn
        (((ctx.continuousOn_sAOuter_right pos).mono (by intro _ hz; exact ⟨hz.1.2, hz.2⟩)).prodMk
          (ctx.cont_rVal pos).continuousOn))).congr fun z hz ↦ by
        dsimp only [Function.comp_apply]
        exact ctx.psi_eq_outer_of_scale_ge_one pos hz.1.1 hz.1.2

/-- Construct a `TwoCrossRibbon` from normalized opposite-sign crossing lifts and an open
neighborhood `U_avoid ⊇ A ∪ B` via `exists_collar_crossing_boxes`. -/
theorem exists_ofNormalized {g : ℕ} (hg : 2 ≤ g) {γA γB : PSL(2, ℝ)}
    (hγA : γA ∈ hyperbolicSurfaceGroup g hg) (hneA : γA ≠ 1) (hprimA : IsPrimitiveHyp g hg γA)
    (hdisjA : ∀ η ∈ hyperbolicSurfaceGroup g hg,
      η • hyperbolicAxis g hg γA hγA hneA = hyperbolicAxis g hg γA hγA hneA ∨
        Disjoint (η • hyperbolicAxis g hg γA hγA hneA) (hyperbolicAxis g hg γA hγA hneA))
    (hγB : γB ∈ hyperbolicSurfaceGroup g hg) (hneB : γB ≠ 1) (hprimB : IsPrimitiveHyp g hg γB)
    (hdisjB : ∀ η ∈ hyperbolicSurfaceGroup g hg,
      η • hyperbolicAxis g hg γB hγB hneB = hyperbolicAxis g hg γB hγB hneB ∨
        Disjoint (η • hyperbolicAxis g hg γB hγB hneB) (hyperbolicAxis g hg γB hγB hneB))
    {U_avoid : Set (HyperbolicSurface g hg)} (hU_open : IsOpen U_avoid)
    (hAB_sub : closedGeodesicSet hg γA hγA hneA ∪ closedGeodesicSet hg γB hγB hneB ⊆ U_avoid)
    {δ₁ δ₂ : PSL(2, ℝ)}
    (hδ₁ : δ₁ ∈ hyperbolicSurfaceGroup g hg) (hδ₂ : δ₂ ∈ hyperbolicSurfaceGroup g hg)
    (hne₁ : Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ≠
      Set.range (geodesicLine (δ₁ * hyperbolicAxisFrame g hg γB hγB hneB)))
    (hint₁ : (Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ∩
      Set.range (geodesicLine (δ₁ * hyperbolicAxisFrame g hg γB hγB hneB))).Nonempty)
    (hne₂ : Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ≠
      Set.range (geodesicLine (δ₂ * hyperbolicAxisFrame g hg γB hγB hneB)))
    (hint₂ : (Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ∩
      Set.range (geodesicLine (δ₂ * hyperbolicAxisFrame g hg γB hγB hneB))).Nonempty) :
    let hA := hyperbolicAxisFrame g hg γA hγA hneA
    let hB := hyperbolicAxisFrame g hg γB hγB hneB
    let ℓA := hyperbolicTranslationLength g hg γA hγA hneA
    let ℓB := hyperbolicTranslationLength g hg γB hγB hneB
    let z₁ := crossCoordsHomeo hA (δ₁ * hB) hne₁ hint₁ (0, 0)
    let z₂ := crossCoordsHomeo hA (δ₂ * hB) hne₂ hint₂ (0, 0)
    crossingSign hA (δ₁ * hB) → ¬ crossingSign hA (δ₂ * hB) →
    hyperbolicSurfaceProj g hg z₁ ≠ hyperbolicSurfaceProj g hg z₂ →
    closedGeodesicSet hg γA hγA hneA ∩ closedGeodesicSet hg γB hγB hneB ⊆
      {hyperbolicSurfaceProj g hg z₁, hyperbolicSurfaceProj g hg z₂} →
    geodesicCoordS hA z₁ < geodesicCoordS hA z₂ →
    geodesicCoordS hA z₂ < geodesicCoordS hA z₁ + ℓA →
    geodesicCoordS (δ₁ * hB) z₁ < geodesicCoordS (δ₂ * hB) z₂ →
    geodesicCoordS (δ₂ * hB) z₂ < geodesicCoordS (δ₁ * hB) z₁ + ℓB →
    Nonempty (TwoCrossRibbon hg hγA hneA hγB hneB U_avoid δ₁ δ₂ hne₁ hint₁ hne₂ hint₂) := by
  intro hA hB ℓA ℓB z₁ z₂ hpos₁ hneg₂ hpx_ne hcover hsA₁₂ hsA₂₁ hsB₁₂ hsB₂₁
  let dA := min (geodesicCoordS hA z₂ - geodesicCoordS hA z₁)
    (geodesicCoordS hA z₁ + ℓA - geodesicCoordS hA z₂) / 4
  let dB := min (geodesicCoordS (δ₂ * hB) z₂ - geodesicCoordS (δ₁ * hB) z₁)
    (geodesicCoordS (δ₁ * hB) z₁ + ℓB - geodesicCoordS (δ₂ * hB) z₂) / 4
  have hdA : 0 < dA := div_pos (lt_min (sub_pos.mpr hsA₁₂) (sub_pos.mpr hsA₂₁)) (by norm_num)
  have hdB : 0 < dB := div_pos (lt_min (sub_pos.mpr hsB₁₂) (sub_pos.mpr hsB₂₁)) (by norm_num)
  let δB : Fin 2 → PSL(2, ℝ) := fun i ↦ if i = 0 then δ₁ else δ₂
  have hδB : ∀ i, δB i ∈ hyperbolicSurfaceGroup g hg := fun i ↦ by fin_cases i <;> assumption
  have hne_ax : ∀ i, Set.range (geodesicLine hA) ≠ Set.range (geodesicLine (δB i * hB)) :=
    fun i ↦ by fin_cases i <;> assumption
  have hint_ax : ∀ i,
      (Set.range (geodesicLine hA) ∩ Set.range (geodesicLine (δB i * hB))).Nonempty :=
    fun i ↦ by fin_cases i <;> assumption
  have hcov' : closedGeodesicSet hg γA hγA hneA ∩ closedGeodesicSet hg γB hγB hneB ⊆
      ⋃ i : Fin 2, {(hyperbolicSurfaceProj g hg
        (crossCoordsHomeo hA (δB i * hB) (hne_ax i) (hint_ax i) (0, 0)))} := by
    intro x hx; rcases hcover hx with rfl | rfl
    · exact mem_iUnion.mpr ⟨0, rfl⟩
    · exact mem_iUnion.mpr ⟨1, rfl⟩
  obtain ⟨ε, hε, δ, hδ, hembA, hembB, hUA, hUB, hosc, hinter⟩ :=
    exists_collar_crossing_boxes hg hγA hneA hprimA hdisjA hγB hneB hprimB hdisjB
      δB hδB hne_ax hint_ax hcov' hU_open hAB_sub hdA hdB
  have hA1 := min_le_left (geodesicCoordS hA z₂ - geodesicCoordS hA z₁)
    (geodesicCoordS hA z₁ + ℓA - geodesicCoordS hA z₂)
  have hA2 := min_le_right (geodesicCoordS hA z₂ - geodesicCoordS hA z₁)
    (geodesicCoordS hA z₁ + ℓA - geodesicCoordS hA z₂)
  have hB1 := min_le_left (geodesicCoordS (δ₂ * hB) z₂ - geodesicCoordS (δ₁ * hB) z₁)
    (geodesicCoordS (δ₁ * hB) z₁ + ℓB - geodesicCoordS (δ₂ * hB) z₂)
  have hB2 := min_le_right (geodesicCoordS (δ₂ * hB) z₂ - geodesicCoordS (δ₁ * hB) z₁)
    (geodesicCoordS (δ₁ * hB) z₁ + ℓB - geodesicCoordS (δ₂ * hB) z₂)
  refine ⟨⟨hδ₁, hδ₂, hpos₁, hneg₂, hpx_ne, ε, δ, hε, hδ, hembA, hembB, hUA, hUB, dA, dB,
    by dsimp [dA]; linarith, by dsimp [dA]; linarith, by dsimp [dB]; linarith,
    by dsimp [dB]; linarith, fun p hp1 hp2 ↦ hosc 0 p hp1 hp2, fun p hp1 hp2 ↦ hosc 1 p hp1 hp2,
    by rw [hinter]; ext x; simp only [mem_iUnion, mem_union, Fin.exists_fin_two]; rfl⟩⟩

end TwoCrossRibbon
end RibbonMap
end TopologicalSpace
