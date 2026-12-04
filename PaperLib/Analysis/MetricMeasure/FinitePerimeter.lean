module

public import PaperLib.Analysis.MetricMeasure.DoublingMeasure
public import TauCeti.MeasureTheory.Function.MetricDerivative.Basic

import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Properness of Doubling Spaces and Ambrosio's Metric Sets of Finite Perimeter

This module formalizes properness of complete globally doubling metric measure spaces, localized
strong upper gradients `PaperLib.MeasureTheory.IsStrongUpperGradientOn`, Ambrosio's localized
metric perimeter relaxation `PaperLib.MeasureTheory.metricPerimeter` and finite metric perimeter
predicate `PaperLib.MeasureTheory.HasMetricFinitePerimeter`, basic monotonicity, complement,
almost-everywhere, locality, and disjoint open additivity laws, together with quantitative and
localized witnesses on `(ℝ, volume)`.

All results are proved under standard Lean axioms.

## Main declarations

* `MeasureTheory.IsDoublingMeasureWith.properSpace`,
  `MeasureTheory.IsDoublingMeasureWith.isCompact_closedBall`: properness and compactness of closed
  balls in complete locally finite open-positive globally doubling pseudometric measure spaces.
* `PaperLib.MeasureTheory.IsStrongUpperGradientOn`,
  `PaperLib.MeasureTheory.isStrongUpperGradientOn_def`,
  `PaperLib.MeasureTheory.isStrongUpperGradientOn_iff`,
  `PaperLib.MeasureTheory.IsStrongUpperGradientOn.le_add_lintegral`,
  `PaperLib.MeasureTheory.IsStrongUpperGradientOn.mono`,
  `PaperLib.MeasureTheory.IsStrongUpperGradientOn.mono_set`,
  `PaperLib.MeasureTheory.IsStrongUpperGradientOn.congr`,
  `PaperLib.MeasureTheory.IsStrongUpperGradientOn.edist_le_lintegral`,
  `PaperLib.MeasureTheory.isStrongUpperGradientOn_const`,
  `PaperLib.MeasureTheory.IsStrongUpperGradientOn.one_sub`,
  `PaperLib.MeasureTheory.isStrongUpperGradientOn_of_lipschitzOnWith`,
  `PaperLib.MeasureTheory.isStrongUpperGradientOn_union_of_isOpen`: localized strong upper
  gradients and their basic calculus.
* `PaperLib.MeasureTheory.metricPerimeter`, `PaperLib.MeasureTheory.metricPerimeter_def`,
  `PaperLib.MeasureTheory.HasMetricFinitePerimeter`,
  `PaperLib.MeasureTheory.hasMetricFinitePerimeter_iff`,
  `PaperLib.MeasureTheory.metricPerimeter_le_liminf`,
  `PaperLib.MeasureTheory.le_metricPerimeter_iff`,
  `PaperLib.MeasureTheory.exists_seq_of_metricPerimeter_lt`: Ambrosio's localized metric perimeter
  and extremal approximating sequences.
* `PaperLib.MeasureTheory.metricPerimeter_mono`, `PaperLib.MeasureTheory.metricPerimeter_empty`,
  `PaperLib.MeasureTheory.metricPerimeter_univ`, `PaperLib.MeasureTheory.metricPerimeter_compl`,
  `PaperLib.MeasureTheory.metricPerimeter_congr_ae_restrict`,
  `PaperLib.MeasureTheory.metricPerimeter_congr_ae`,
  `PaperLib.MeasureTheory.metricPerimeter_congr_inter`,
  `PaperLib.MeasureTheory.metricPerimeter_inter_self`,
  `PaperLib.MeasureTheory.metricPerimeter_eq_zero_of_disjoint`,
  `PaperLib.MeasureTheory.metricPerimeter_eq_zero_of_subset`,
  `PaperLib.MeasureTheory.hasMetricFinitePerimeter_empty`,
  `PaperLib.MeasureTheory.hasMetricFinitePerimeter_univ`,
  `PaperLib.MeasureTheory.hasMetricFinitePerimeter_compl`,
  `PaperLib.MeasureTheory.hasMetricFinitePerimeter_congr_ae`: monotonicity, trivial sets,
  complement invariance, almost-everywhere congruence, and locality.
* `PaperLib.MeasureTheory.metricPerimeter_union_le_of_isOpen`,
  `PaperLib.MeasureTheory.le_metricPerimeter_union`,
  `PaperLib.MeasureTheory.metricPerimeter_union_of_isOpen`: subadditivity, superadditivity, and
  finite additivity on disjoint open regions.
* `PaperLib.MeasureTheory.metricPerimeter_Ioi_volume_real_le_one`,
  `PaperLib.MeasureTheory.hasMetricFinitePerimeter_Ioi_volume_real`,
  `PaperLib.MeasureTheory.metricPerimeter_iUnion_even_Icc_volume_real`,
  `PaperLib.MeasureTheory.not_hasMetricFinitePerimeter_iUnion_even_Icc_volume_real`,
  `PaperLib.MeasureTheory.metricPerimeter_Ioo_union_Ioo_volume_real`: quantitative and localized
  witnesses on `(ℝ, volume)`.

## References

* Luigi Ambrosio, *Fine Properties of Sets of Finite Perimeter in Doubling Metric Measure Spaces*,
  Set-Valued Anal. 10 (2002), no. 2–3, 111–128, DOI `10.1023/a:1016548402502`.
* Michele Miranda Jr., *Functions of bounded variation on "good" metric spaces*, J. Math. Pures
  Appl. (9) 82 (2003), no. 8, 975–1004, DOI `10.1016/s0021-7824(03)00036-9`.
* Luigi Ambrosio, Nicola Fusco, and Diego Pallara, *Functions of Bounded Variation and Free
  Discontinuity Problems*, Oxford Mathematical Monographs, Oxford University Press, 2000,
  DOI `10.1093/oso/9780198502456.001.0001`.
* William P. Ziemer, *Weakly Differentiable Functions*, Graduate Texts in Mathematics, vol. 120,
  Springer-Verlag, New York, 1989, DOI `10.1007/978-1-4612-1015-3`.
-/

public section

open Filter Metric MeasureTheory Set Topology
open scoped ENNReal NNReal Interval

namespace MeasureTheory

section Properness

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private lemma measure_closedBall_lt_top_of_doubling {C : ℝ≥0} {μ : Measure X}
    [IsLocallyFiniteMeasure μ] (h : IsDoublingMeasureWith C μ) (x : X) (r : ℝ) :
    μ (closedBall x r) < ⊤ := by
  rcases μ.finiteAt_nhds x with ⟨s, hs_nhds, hs_lt⟩
  obtain ⟨r₀, hr₀, hsub₀⟩ := nhds_basis_closedBall.mem_iff.mp hs_nhds
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (r / r₀) one_lt_two
  exact ((measure_mono (closedBall_subset_closedBall ((div_lt_iff₀ hr₀).mp hk).le)).trans
    (h.measure_closedBall_two_pow_mul_le k x hr₀)).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
      ((measure_mono hsub₀).trans_lt hs_lt))

/-- A complete locally finite open-positive globally doubling pseudometric measure space is proper.
Registered as a theorem rather than an instance to avoid `ProperSpace` ↔ `CompleteSpace` loops. -/
theorem IsDoublingMeasureWith.properSpace [OpensMeasurableSpace X] [CompleteSpace X] {C : ℝ≥0}
    {μ : Measure X} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (h : IsDoublingMeasureWith C μ) : ProperSpace X := by
  have hpos : IsEmpty X ∨ ∃ (x₀ : X) (r₀ : ℝ), 0 < r₀ ∧ 0 < μ (closedBall x₀ r₀) := by
    by_cases hne : Nonempty X
    · obtain ⟨x₀⟩ := hne
      exact Or.inr ⟨x₀, 1, zero_lt_one,
        (Metric.measure_ball_pos μ x₀ zero_lt_one).trans_le (measure_mono ball_subset_closedBall)⟩
    · exact Or.inl (not_nonempty_iff.mp hne)
  have : Metric.IsDoubling X :=
    h.isDoubling (fun x r _ ↦ (measure_closedBall_lt_top_of_doubling h x r).ne) hpos
  exact Metric.properSpace_of_completeSpace_of_isDoubling

/-- In a complete locally finite open-positive globally doubling pseudometric measure space, every
closed ball is compact. -/
theorem IsDoublingMeasureWith.isCompact_closedBall [OpensMeasurableSpace X] [CompleteSpace X]
    {C : ℝ≥0} {μ : Measure X} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (h : IsDoublingMeasureWith C μ) (x : X) (r : ℝ) : IsCompact (closedBall x r) :=
  let _ : ProperSpace X := h.properSpace
  ProperSpace.isCompact_closedBall x r

end Properness

end MeasureTheory

namespace PaperLib.MeasureTheory

/-! ### 1. Localized Strong Upper Gradients -/

section StrongUpperGradient

variable {X : Type*} [PseudoMetricSpace X]

/-- A function `g : X → ℝ≥0∞` is a **strong upper gradient of `φ : X → EReal` localized to `U`**
if along every curve `γ : ℝ → X` absolutely continuous on `uIcc a b` with image in `U`,
`φ (γ a) ≤ φ (γ b) + ↑(∫⁻ r in uIoc a b, g (γ r) * TauCeti.metricDerivative γ r)`. -/
@[expose] def IsStrongUpperGradientOn (U : Set X) (φ : X → EReal) (g : X → ℝ≥0∞) : Prop :=
  ∀ ⦃γ : ℝ → X⦄ ⦃a b : ℝ⦄,
    AbsolutelyContinuousOnInterval γ a b → MapsTo γ [[a, b]] U →
      φ (γ a) ≤ φ (γ b) + ↑(∫⁻ r in Ι a b, g (γ r) * TauCeti.metricDerivative γ r)

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsStrongUpperGradientOn`. -/
theorem isStrongUpperGradientOn_def (U : Set X) (φ : X → EReal) (g : X → ℝ≥0∞) :
    IsStrongUpperGradientOn U φ g =
      (∀ ⦃γ : ℝ → X⦄ ⦃a b : ℝ⦄,
        AbsolutelyContinuousOnInterval γ a b → MapsTo γ [[a, b]] U →
          φ (γ a) ≤ φ (γ b) + ↑(∫⁻ r in Ι a b, g (γ r) * TauCeti.metricDerivative γ r)) := rfl

/-- Logical characterization of `PaperLib.MeasureTheory.IsStrongUpperGradientOn`. -/
theorem isStrongUpperGradientOn_iff {U : Set X} {φ : X → EReal} {g : X → ℝ≥0∞} :
    IsStrongUpperGradientOn U φ g ↔
      ∀ ⦃γ : ℝ → X⦄ ⦃a b : ℝ⦄,
        AbsolutelyContinuousOnInterval γ a b → MapsTo γ [[a, b]] U →
          φ (γ a) ≤ φ (γ b) + ↑(∫⁻ r in Ι a b, g (γ r) * TauCeti.metricDerivative γ r) := Iff.rfl

/-- Pathwise upper-gradient inequality along an absolutely continuous curve in `U`. -/
theorem IsStrongUpperGradientOn.le_add_lintegral {U : Set X} {φ : X → EReal} {g : X → ℝ≥0∞}
    (h : IsStrongUpperGradientOn U φ g) {γ : ℝ → X} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hmap : MapsTo γ [[a, b]] U) :
    φ (γ a) ≤ φ (γ b) + ↑(∫⁻ r in Ι a b, g (γ r) * TauCeti.metricDerivative γ r) :=
  h hγ hmap

/-- Pointwise monotonicity of `IsStrongUpperGradientOn` in the gradient on `U`. -/
theorem IsStrongUpperGradientOn.mono {U : Set X} {φ : X → EReal} {g₁ g₂ : X → ℝ≥0∞}
    (h : IsStrongUpperGradientOn U φ g₁) (hle : ∀ x ∈ U, g₁ x ≤ g₂ x) :
    IsStrongUpperGradientOn U φ g₂ := by
  intro γ a b hγ hmap
  refine (h hγ hmap).trans (add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr ?_) _)
  refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
  exact Eventually.of_forall fun r hr ↦ mul_le_mul_left (hle _ (hmap (uIoc_subset_uIcc hr))) _

/-- Restriction of `IsStrongUpperGradientOn` to a smaller region `U₁ ⊆ U₂`. -/
theorem IsStrongUpperGradientOn.mono_set {U₁ U₂ : Set X} {φ : X → EReal} {g : X → ℝ≥0∞}
    (h : IsStrongUpperGradientOn U₂ φ g) (hU : U₁ ⊆ U₂) :
    IsStrongUpperGradientOn U₁ φ g :=
  fun _ _ _ hγ hmap ↦ h hγ (hmap.mono_right hU)

/-- Congruence of `IsStrongUpperGradientOn` under agreement on `U`. -/
theorem IsStrongUpperGradientOn.congr {U : Set X} {φ₁ φ₂ : X → EReal} {g₁ g₂ : X → ℝ≥0∞}
    (h : IsStrongUpperGradientOn U φ₁ g₁) (hφ : EqOn φ₁ φ₂ U) (hg : EqOn g₁ g₂ U) :
    IsStrongUpperGradientOn U φ₂ g₂ := by
  intro γ a b hγ hmap
  have ha : γ a ∈ U := hmap left_mem_uIcc
  have hb : γ b ∈ U := hmap right_mem_uIcc
  have hI : ∫⁻ r in Ι a b, g₁ (γ r) * TauCeti.metricDerivative γ r =
      ∫⁻ r in Ι a b, g₂ (γ r) * TauCeti.metricDerivative γ r := by
    refine lintegral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
    exact Eventually.of_forall fun r hr ↦ by
      dsimp only
      rw [hg (hmap (uIoc_subset_uIcc hr))]
  rw [← hφ ha, ← hφ hb, ← hI]
  exact h hγ hmap

/-- Two-sided extended-distance bound along an absolutely continuous curve in `U` for a
real-valued function admitting a localized strong upper gradient on `U`. -/
theorem IsStrongUpperGradientOn.edist_le_lintegral {U : Set X} {g : X → ℝ≥0∞} {f : X → ℝ}
    (h : IsStrongUpperGradientOn U (fun x ↦ (f x : EReal)) g) {γ : ℝ → X} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hmap : MapsTo γ [[a, b]] U) :
    edist (f (γ a)) (f (γ b)) ≤ ∫⁻ r in Ι a b, g (γ r) * TauCeti.metricDerivative γ r := by
  set J := ∫⁻ r in Ι a b, g (γ r) * TauCeti.metricDerivative γ r
  rcases eq_or_ne J ∞ with hJ | hJ
  · rw [hJ]; exact le_top
  · have h₁ : (f (γ a) : EReal) ≤ (f (γ b) : EReal) + ↑J := h hγ hmap
    have hmap' : MapsTo γ [[b, a]] U := by simpa only [uIcc_comm] using hmap
    have h₂ : (f (γ b) : EReal) ≤ (f (γ a) : EReal) + ↑J := by
      simpa only [J, uIoc_comm] using h hγ.symm hmap'
    rw [EReal.coe_le_coe_add_coe_ennreal_iff hJ] at h₁ h₂
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_le_iff_le_toReal hJ]
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Any constant `EReal`-valued function has `0` as a localized strong upper gradient on `U`. -/
theorem isStrongUpperGradientOn_const (U : Set X) (c : EReal) :
    IsStrongUpperGradientOn U (fun _ : X ↦ c) (fun _ ↦ 0) := by
  intro γ a b _ _
  simp

/-- Complement reflection: if `g` is a localized strong upper gradient of `f : X → ℝ` on `U`,
then `g` is also a localized strong upper gradient of `1 - f` on `U`. -/
theorem IsStrongUpperGradientOn.one_sub {U : Set X} {f : X → ℝ} {g : X → ℝ≥0∞}
    (h : IsStrongUpperGradientOn U (fun x ↦ (f x : EReal)) g) :
    IsStrongUpperGradientOn U (fun x ↦ ((1 - f x : ℝ) : EReal)) g := by
  intro γ a b hγ hmap
  set J := ∫⁻ r in Ι a b, g (γ r) * TauCeti.metricDerivative γ r
  have hed : edist (1 - f (γ a)) (1 - f (γ b)) ≤ J := by
    simpa only [eDist_eq_eNorm_sub, sub_sub_sub_cancel_left, eNorm_sub_rev] using
      h.edist_le_lintegral hγ hmap
  rcases eq_or_ne J ∞ with hJ | hJ
  · rw [hJ, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  · rw [EReal.coe_le_coe_add_coe_ennreal_iff hJ]
    have hreal : |1 - f (γ a) - (1 - f (γ b))| ≤ J.toReal := by
      rw [← ENNReal.ofReal_le_iff_le_toReal hJ, ← Real.dist_eq, ← edist_dist]; exact hed
    linarith [(abs_le.mp hreal).2]

/-- A `K`-Lipschitz function on `U` admits the constant function `K` as a strong upper gradient
localized to `U`. -/
theorem isStrongUpperGradientOn_of_lipschitzOnWith {U : Set X} {K : ℝ≥0} {f : X → ℝ}
    (hf : LipschitzOnWith K f U) :
    IsStrongUpperGradientOn U (fun x ↦ (f x : EReal)) (fun _ ↦ (K : ℝ≥0∞)) := by
  intro γ a b hγ hmap
  set J := ∫⁻ r in Ι a b, (K : ℝ≥0∞) * TauCeti.metricDerivative γ r
  have hed : edist (f (γ a)) (f (γ b)) ≤ J := by
    calc edist (f (γ a)) (f (γ b))
        ≤ (K : ℝ≥0∞) * edist (γ a) (γ b) :=
          hf (hmap left_mem_uIcc) (hmap right_mem_uIcc)
      _ ≤ (K : ℝ≥0∞) * ∫⁻ r in Ι a b, TauCeti.metricDerivative γ r :=
          mul_le_mul_right
            (hγ.edist_le_lintegral_metricDerivative left_mem_uIcc right_mem_uIcc) _
      _ = J := (lintegral_const_mul' (K : ℝ≥0∞) _ ENNReal.coe_ne_top).symm
  rcases eq_or_ne J ∞ with hJ | hJ
  · rw [hJ, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  · rw [EReal.coe_le_coe_add_coe_ennreal_iff hJ]
    have hreal : |f (γ a) - f (γ b)| ≤ J.toReal := by
      rw [← ENNReal.ofReal_le_iff_le_toReal hJ, ← Real.dist_eq, ← edist_dist]; exact hed
    linarith [(abs_le.mp hreal).2]

/-- Gluing localized strong upper gradients across disjoint open sets `U₁` and `U₂`. -/
theorem isStrongUpperGradientOn_union_of_isOpen {U₁ U₂ : Set X}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hdisj : Disjoint U₁ U₂)
    {φ₁ φ₂ φ : X → EReal} {g₁ g₂ g : X → ℝ≥0∞}
    (h₁ : IsStrongUpperGradientOn U₁ φ₁ g₁) (h₂ : IsStrongUpperGradientOn U₂ φ₂ g₂)
    (hφ₁ : EqOn φ φ₁ U₁) (hφ₂ : EqOn φ φ₂ U₂)
    (hg₁ : EqOn g g₁ U₁) (hg₂ : EqOn g g₂ U₂) :
    IsStrongUpperGradientOn (U₁ ∪ U₂) φ g := by
  intro γ a b hγ hmap
  have himg_pre : IsPreconnected (γ '' [[a, b]]) :=
    isPreconnected_uIcc.image γ hγ.continuousOn'
  have himg_sub : γ '' [[a, b]] ⊆ U₁ ∪ U₂ := hmap.image_subset
  have ha_mem : γ a ∈ γ '' [[a, b]] := mem_image_of_mem γ left_mem_uIcc
  rcases hmap left_mem_uIcc with ha₁ | ha₂
  · have hsub₁ : γ '' [[a, b]] ⊆ U₁ :=
      himg_pre.subset_left_of_subset_union hU₁ hU₂ hdisj himg_sub ⟨γ a, ha_mem, ha₁⟩
    exact (h₁.congr hφ₁.symm hg₁.symm).le_add_lintegral hγ
      (mapsTo_iff_image_subset.mpr hsub₁)
  · have hsub₂ : γ '' [[a, b]] ⊆ U₂ :=
      himg_pre.subset_left_of_subset_union hU₂ hU₁ hdisj.symm
        (union_comm U₁ U₂ ▸ himg_sub) ⟨γ a, ha_mem, ha₂⟩
    exact (h₂.congr hφ₂.symm hg₂.symm).le_add_lintegral hγ
      (mapsTo_iff_image_subset.mpr hsub₂)

end StrongUpperGradient

/-! ### 2. Ambrosio's Metric Perimeter and Sets of Finite Perimeter -/

section MetricPerimeter

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- **Ambrosio's metric perimeter** of `E ⊆ X` in `U ⊆ X` with respect to `μ`: the infimum of
`liminf_{n → ∞} ∫⁻_{y ∈ U} g_n(y) dμ` over sequences `f_n` locally integrable on `B(x, r) ∩ U`
with measurable strong upper gradients `g_n` localized to `U` converging to `1_E` in
`L¹(B(x, r) ∩ U, μ)`. -/
@[expose] noncomputable def metricPerimeter (μ : Measure X) (U E : Set X) : ℝ≥0∞ :=
  ⨅ (f : ℕ → X → ℝ) (g : ℕ → X → ℝ≥0∞)
    (_ : ∀ n (x : X) {r : ℝ}, 0 < r → IntegrableOn (f n) (ball x r ∩ U) μ)
    (_ : ∀ n, Measurable (g n) ∧ IsStrongUpperGradientOn U (fun x ↦ (f n x : EReal)) (g n))
    (_ : ∀ (x : X) {r : ℝ}, 0 < r →
      Tendsto (fun n ↦ ∫⁻ y in ball x r ∩ U, ‖f n y - E.indicator 1 y‖ₑ ∂μ) atTop (𝓝 0)),
    liminf (fun n ↦ ∫⁻ y in U, g n y ∂μ) atTop

/-- Definitional unfolding of `PaperLib.MeasureTheory.metricPerimeter`. -/
theorem metricPerimeter_def (μ : Measure X) (U E : Set X) :
    metricPerimeter μ U E =
      ⨅ (f : ℕ → X → ℝ) (g : ℕ → X → ℝ≥0∞)
        (_ : ∀ n (x : X) {r : ℝ}, 0 < r → IntegrableOn (f n) (ball x r ∩ U) μ)
        (_ : ∀ n, Measurable (g n) ∧ IsStrongUpperGradientOn U (fun x ↦ (f n x : EReal)) (g n))
        (_ : ∀ (x : X) {r : ℝ}, 0 < r →
          Tendsto (fun n ↦ ∫⁻ y in ball x r ∩ U, ‖f n y - E.indicator 1 y‖ₑ ∂μ) atTop (𝓝 0)),
        liminf (fun n ↦ ∫⁻ y in U, g n y ∂μ) atTop := rfl

/-- A set `E ⊆ X` *has finite metric perimeter* with respect to `μ` if `E` is measurable and
`metricPerimeter μ univ E < ⊤`. -/
@[expose] def HasMetricFinitePerimeter (μ : Measure X) (E : Set X) : Prop :=
  MeasurableSet E ∧ metricPerimeter μ univ E < ⊤

/-- Logical characterization of `PaperLib.MeasureTheory.HasMetricFinitePerimeter`. -/
@[grind =]
theorem hasMetricFinitePerimeter_iff {μ : Measure X} {E : Set X} :
    HasMetricFinitePerimeter μ E ↔ MeasurableSet E ∧ metricPerimeter μ univ E < ⊤ := Iff.rfl

/-- Any admissible approximating sequence `(f, g)` bounds `metricPerimeter μ U E` from above. -/
theorem metricPerimeter_le_liminf {μ : Measure X} {U E : Set X} {f : ℕ → X → ℝ}
    {g : ℕ → X → ℝ≥0∞}
    (hf : ∀ n (x : X) {r : ℝ}, 0 < r → IntegrableOn (f n) (ball x r ∩ U) μ)
    (hg : ∀ n, Measurable (g n) ∧ IsStrongUpperGradientOn U (fun x ↦ (f n x : EReal)) (g n))
    (hlim : ∀ (x : X) {r : ℝ}, 0 < r →
      Tendsto (fun n ↦ ∫⁻ y in ball x r ∩ U, ‖f n y - E.indicator 1 y‖ₑ ∂μ) atTop (𝓝 0)) :
    metricPerimeter μ U E ≤ liminf (fun n ↦ ∫⁻ y in U, g n y ∂μ) atTop :=
  iInf_le_of_le f <| iInf_le_of_le g <| iInf_le_of_le hf <|
    iInf_le_of_le hg <| iInf_le_of_le hlim le_rfl

/-- Universal lower-bound characterization of `metricPerimeter μ U E`. -/
theorem le_metricPerimeter_iff {μ : Measure X} {U E : Set X} {c : ℝ≥0∞} :
    c ≤ metricPerimeter μ U E ↔
      ∀ (f : ℕ → X → ℝ) (g : ℕ → X → ℝ≥0∞),
        (∀ n (x : X) {r : ℝ}, 0 < r → IntegrableOn (f n) (ball x r ∩ U) μ) →
        (∀ n, Measurable (g n) ∧ IsStrongUpperGradientOn U (fun x ↦ (f n x : EReal)) (g n)) →
        (∀ (x : X) {r : ℝ}, 0 < r →
          Tendsto (fun n ↦ ∫⁻ y in ball x r ∩ U, ‖f n y - E.indicator 1 y‖ₑ ∂μ)
            atTop (𝓝 0)) →
        c ≤ liminf (fun n ↦ ∫⁻ y in U, g n y ∂μ) atTop := by
  simp only [metricPerimeter_def, le_iInf_iff]

/-- Extracting an approximating sequence whose `liminf` perimeter energy lies strictly below `c`. -/
theorem exists_seq_of_metricPerimeter_lt {μ : Measure X} {U E : Set X} {c : ℝ≥0∞}
    (h : metricPerimeter μ U E < c) :
    ∃ (f : ℕ → X → ℝ) (g : ℕ → X → ℝ≥0∞),
      (∀ n (x : X) {r : ℝ}, 0 < r → IntegrableOn (f n) (ball x r ∩ U) μ) ∧
      (∀ n, Measurable (g n) ∧ IsStrongUpperGradientOn U (fun x ↦ (f n x : EReal)) (g n)) ∧
      (∀ (x : X) {r : ℝ}, 0 < r →
        Tendsto (fun n ↦ ∫⁻ y in ball x r ∩ U, ‖f n y - E.indicator 1 y‖ₑ ∂μ) atTop (𝓝 0)) ∧
      liminf (fun n ↦ ∫⁻ y in U, g n y ∂μ) atTop < c := by
  simp only [metricPerimeter_def, iInf_lt_iff] at h
  rcases h with ⟨f, g, hf, hg, hlim, hlt⟩
  exact ⟨f, g, hf, hg, hlim, hlt⟩

/-! ### 3. Basic Laws and Locality -/

private lemma metricPerimeter_le_liminf_of_subset {μ : Measure X} {U₁ U₂ E : Set X}
    (hU : U₁ ⊆ U₂) {f : ℕ → X → ℝ} {g : ℕ → X → ℝ≥0∞}
    (hf : ∀ n (x : X) {r : ℝ}, 0 < r → IntegrableOn (f n) (ball x r ∩ U₂) μ)
    (hg : ∀ n, Measurable (g n) ∧ IsStrongUpperGradientOn U₂ (fun x ↦ (f n x : EReal)) (g n))
    (hlim : ∀ (x : X) {r : ℝ}, 0 < r →
      Tendsto (fun n ↦ ∫⁻ y in ball x r ∩ U₂, ‖f n y - E.indicator 1 y‖ₑ ∂μ) atTop (𝓝 0)) :
    metricPerimeter μ U₁ E ≤ liminf (fun n ↦ ∫⁻ y in U₁, g n y ∂μ) atTop :=
  metricPerimeter_le_liminf
    (fun n x _ hr ↦ (hf n x hr).mono_set (inter_subset_inter_right _ hU))
    (fun n ↦ ⟨(hg n).1, (hg n).2.mono_set hU⟩)
    (fun x _ hr ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim x hr)
      (fun _ ↦ zero_le) (fun _ ↦ lintegral_mono_set (inter_subset_inter_right _ hU)))

/-- Monotonicity of `metricPerimeter` in the region `U`. -/
@[gcongr]
theorem metricPerimeter_mono {μ : Measure X} {U₁ U₂ E : Set X} (hU : U₁ ⊆ U₂) :
    metricPerimeter μ U₁ E ≤ metricPerimeter μ U₂ E := by
  rw [le_metricPerimeter_iff]; intro f g hf hg hlim
  exact (metricPerimeter_le_liminf_of_subset hU hf hg hlim).trans
    (liminf_le_liminf (Eventually.of_forall fun _ ↦ lintegral_mono_set hU))

/-- The empty set has zero metric perimeter in every region `U`. -/
@[simp]
theorem metricPerimeter_empty (μ : Measure X) (U : Set X) : metricPerimeter μ U ∅ = 0 := by
  rw [← nonpos_iff_eq_zero]
  exact (metricPerimeter_le_liminf (f := fun _ _ ↦ 0) (g := fun _ _ ↦ 0)
    (fun _ _ _ _ ↦ integrableOn_zero)
    (fun _ ↦ ⟨measurable_const, isStrongUpperGradientOn_const U 0⟩)
    (fun _ _ _ ↦ by simp)).trans_eq (by simp)

/-- The whole space `univ` has zero metric perimeter in `U` whenever `μ (ball x r ∩ U) < ⊤` for
all `x` and `0 < r`. -/
theorem metricPerimeter_univ {μ : Measure X} {U : Set X}
    (hfin : ∀ (x : X) {r : ℝ}, 0 < r → μ (ball x r ∩ U) < ⊤) :
    metricPerimeter μ U univ = 0 := by
  rw [← nonpos_iff_eq_zero]
  exact (metricPerimeter_le_liminf (f := fun _ _ ↦ 1) (g := fun _ _ ↦ 0)
    (fun _ x _ hr ↦ integrableOn_const (hfin x hr).ne)
    (fun _ ↦ ⟨measurable_const, isStrongUpperGradientOn_const U 1⟩)
    (fun _ _ _ ↦ by simp)).trans_eq (by simp)

/-- **Complement invariance of metric perimeter**, provided `μ (ball x r ∩ U) < ⊤` for all `x`
and `0 < r`. -/
theorem metricPerimeter_compl {μ : Measure X} {U : Set X}
    (hfin : ∀ (x : X) {r : ℝ}, 0 < r → μ (ball x r ∩ U) < ⊤) (E : Set X) :
    metricPerimeter μ U Eᶜ = metricPerimeter μ U E := by
  suffices hle : ∀ S : Set X, metricPerimeter μ U Sᶜ ≤ metricPerimeter μ U S from
    le_antisymm (hle E) (by simpa only [compl_compl] using hle Eᶜ)
  intro S; rw [le_metricPerimeter_iff]; intro f g hf hg hlim
  refine metricPerimeter_le_liminf (f := fun n x ↦ 1 - f n x) (g := g)
    (fun n x _ hr ↦ (integrableOn_const (hfin x hr).ne).sub (hf n x hr))
    (fun n ↦ ⟨(hg n).1, (hg n).2.one_sub⟩) fun x _ hr ↦ ?_
  refine (hlim x hr).congr fun n ↦ lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ S <;> simp [hy, eNorm_sub_rev]

/-- Almost-everywhere congruence of `metricPerimeter` with respect to `μ.restrict U`. -/
theorem metricPerimeter_congr_ae_restrict {μ : Measure X} {U E₁ E₂ : Set X}
    (h : E₁ =ᵐ[μ.restrict U] E₂) :
    metricPerimeter μ U E₁ = metricPerimeter μ U E₂ := by
  have hind (x : X) (r : ℝ) :
      E₁.indicator (1 : X → ℝ) =ᵐ[μ.restrict (ball x r ∩ U)] E₂.indicator 1 := by
    have hsub : E₁ =ᵐ[μ.restrict (ball x r ∩ U)] E₂ :=
      ae_mono (Measure.restrict_mono inter_subset_right le_rfl) h
    exact hsub.mono fun y hy ↦ by
      by_cases hy₁ : y ∈ E₁
      · simp [hy₁, hy.mp hy₁]
      · simp [hy₁, mt hy.mpr hy₁]
  have hfun (f : ℕ → X → ℝ) (x : X) (r : ℝ) :
      (fun n ↦ ∫⁻ y in ball x r ∩ U, ‖f n y - E₁.indicator 1 y‖ₑ ∂μ) =
        fun n ↦ ∫⁻ y in ball x r ∩ U, ‖f n y - E₂.indicator 1 y‖ₑ ∂μ :=
    funext fun n ↦ lintegral_congr_ae ((hind x r).mono fun y hy ↦ by dsimp; rw [hy])
  simp only [metricPerimeter_def, hfun]

/-- Almost-everywhere congruence of `metricPerimeter` with respect to `μ`. -/
theorem metricPerimeter_congr_ae {μ : Measure X} {U E₁ E₂ : Set X} (h : E₁ =ᵐ[μ] E₂) :
    metricPerimeter μ U E₁ = metricPerimeter μ U E₂ :=
  metricPerimeter_congr_ae_restrict (ae_restrict_of_ae h)

/-- Locality on measurable regions: `metricPerimeter μ U` depends only on `E ∩ U`. -/
theorem metricPerimeter_congr_inter {μ : Measure X} {U E₁ E₂ : Set X} (hU : MeasurableSet U)
    (h : E₁ ∩ U = E₂ ∩ U) :
    metricPerimeter μ U E₁ = metricPerimeter μ U E₂ := by
  refine metricPerimeter_congr_ae_restrict ?_
  filter_upwards [ae_restrict_mem hU] with y hy
  have hy' : y ∈ E₁ ∩ U ↔ y ∈ E₂ ∩ U := by rw [h]
  simpa [hy] using hy'

/-- Replacing `E` with `E ∩ U` preserves `metricPerimeter μ U` when `U` is measurable. -/
theorem metricPerimeter_inter_self {μ : Measure X} {U E : Set X} (hU : MeasurableSet U) :
    metricPerimeter μ U (E ∩ U) = metricPerimeter μ U E :=
  metricPerimeter_congr_inter hU (by rw [inter_assoc, inter_self])

/-- A set disjoint from a measurable region `U` has zero metric perimeter in `U`. -/
theorem metricPerimeter_eq_zero_of_disjoint {μ : Measure X} {U E : Set X} (hU : MeasurableSet U)
    (hdisj : Disjoint E U) :
    metricPerimeter μ U E = 0 := by
  rw [metricPerimeter_congr_inter hU
    (show E ∩ U = ∅ ∩ U by rw [hdisj.inter_eq, empty_inter]), metricPerimeter_empty]

/-- A set containing a measurable region `U` has zero metric perimeter in `U` provided
`μ (ball x r ∩ U) < ⊤` for all `x` and `0 < r`. -/
theorem metricPerimeter_eq_zero_of_subset {μ : Measure X} {U E : Set X} (hU : MeasurableSet U)
    (hsub : U ⊆ E) (hfin : ∀ (x : X) {r : ℝ}, 0 < r → μ (ball x r ∩ U) < ⊤) :
    metricPerimeter μ U E = 0 := by
  rw [metricPerimeter_congr_inter hU
    (show E ∩ U = univ ∩ U by rw [inter_eq_right.mpr hsub, univ_inter]),
    metricPerimeter_univ hfin]

/-- The empty set has finite metric perimeter for every measure `μ`. -/
theorem hasMetricFinitePerimeter_empty (μ : Measure X) : HasMetricFinitePerimeter μ ∅ :=
  ⟨MeasurableSet.empty, by simp⟩

/-- The whole space `univ` has finite metric perimeter when every open ball has finite measure. -/
theorem hasMetricFinitePerimeter_univ {μ : Measure X}
    (hfin : ∀ (x : X) {r : ℝ}, 0 < r → μ (ball x r) < ⊤) :
    HasMetricFinitePerimeter μ univ := by
  have hfin' : ∀ (x : X) {r : ℝ}, 0 < r → μ (ball x r ∩ univ) < ⊤ :=
    fun x _ hr ↦ by simpa only [inter_univ] using hfin x hr
  exact ⟨MeasurableSet.univ, by rw [metricPerimeter_univ hfin']; exact ENNReal.zero_lt_top⟩

/-- Complement invariance of `HasMetricFinitePerimeter` when every open ball has finite measure. -/
theorem hasMetricFinitePerimeter_compl {μ : Measure X}
    (hfin : ∀ (x : X) {r : ℝ}, 0 < r → μ (ball x r) < ⊤) {E : Set X} :
    HasMetricFinitePerimeter μ Eᶜ ↔ HasMetricFinitePerimeter μ E := by
  have hfin' : ∀ (x : X) {r : ℝ}, 0 < r → μ (ball x r ∩ univ) < ⊤ :=
    fun x _ hr ↦ by simpa only [inter_univ] using hfin x hr
  simp only [hasMetricFinitePerimeter_iff, metricPerimeter_compl hfin']
  exact ⟨fun ⟨hc, h⟩ ↦ ⟨compl_compl E ▸ hc.compl, h⟩, fun ⟨he, h⟩ ↦ ⟨he.compl, h⟩⟩

/-- Almost-everywhere congruence of `HasMetricFinitePerimeter` between measurable sets. -/
theorem hasMetricFinitePerimeter_congr_ae {μ : Measure X} {E₁ E₂ : Set X}
    (h₁ : MeasurableSet E₁) (h₂ : MeasurableSet E₂) (hae : E₁ =ᵐ[μ] E₂) :
    HasMetricFinitePerimeter μ E₁ ↔ HasMetricFinitePerimeter μ E₂ := by
  simp only [hasMetricFinitePerimeter_iff, h₁, h₂, true_and, metricPerimeter_congr_ae hae]

/-! ### 4. Additivity on Disjoint Open Regions -/

private lemma exists_strictMono_of_liminf_lt {u : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (h : liminf u atTop < c) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, u (φ k) < c := by
  have hfreq : ∀ N : ℕ, ∃ n ≥ N, u n < c :=
    frequently_atTop.mp (frequently_lt_of_liminf_lt (by isBoundedDefault) h)
  choose next hge hlt using hfreq
  refine ⟨Nat.rec (next 0) (fun _ p ↦ next (p + 1)), ?_, ?_⟩
  · exact strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hge _)
  · intro k; cases k <;> exact hlt _

private lemma liminf_add_le_liminf {α : Type*} {f : Filter α} (u v : α → ℝ≥0∞) :
    liminf u f + liminf v f ≤ liminf (fun a ↦ u a + v a) f := by
  rw [liminf_eq_iSup_iInf, liminf_eq_iSup_iInf, liminf_eq_iSup_iInf]
  let _ : Nonempty {s : Set α // s ∈ f} := ⟨⟨univ, univ_mem⟩⟩
  simp only [iSup_subtype']
  rw [ENNReal.iSup_add]
  refine iSup_le fun s ↦ ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun t ↦ ?_
  refine le_iSup_of_le ⟨s.1 ∩ t.1, inter_mem s.2 t.2⟩ (le_iInf₂ fun a ha ↦ ?_)
  exact add_le_add (iInf₂_le a ha.1) (iInf₂_le a ha.2)

/-- Subadditivity of `metricPerimeter` on disjoint open regions when `μ` is opens-measurable. -/
theorem metricPerimeter_union_le_of_isOpen [OpensMeasurableSpace X] {μ : Measure X}
    {U₁ U₂ E : Set X} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hdisj : Disjoint U₁ U₂) :
    metricPerimeter μ (U₁ ∪ U₂) E ≤ metricPerimeter μ U₁ E + metricPerimeter μ U₂ E := by
  rcases eq_or_ne (metricPerimeter μ U₁ E) ⊤ with h₁ | h₁
  · rw [h₁, top_add]; exact le_top
  rcases eq_or_ne (metricPerimeter μ U₂ E) ⊤ with h₂ | h₂
  · rw [h₂, add_top]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hc₁ : metricPerimeter μ U₁ E < metricPerimeter μ U₁ E + (ε / 2 : ℝ≥0) :=
    ENNReal.lt_add_right h₁ (ENNReal.coe_pos.mpr (half_pos hε)).ne'
  have hc₂ : metricPerimeter μ U₂ E < metricPerimeter μ U₂ E + (ε / 2 : ℝ≥0) :=
    ENNReal.lt_add_right h₂ (ENNReal.coe_pos.mpr (half_pos hε)).ne'
  obtain ⟨f₁, g₁, hf₁, hg₁, hlim₁, hlt₁⟩ := exists_seq_of_metricPerimeter_lt hc₁
  obtain ⟨f₂, g₂, hf₂, hg₂, hlim₂, hlt₂⟩ := exists_seq_of_metricPerimeter_lt hc₂
  obtain ⟨φ, hφ_mono, hφ_lt⟩ := exists_strictMono_of_liminf_lt hlt₁
  obtain ⟨ψ, hψ_mono, hψ_lt⟩ := exists_strictMono_of_liminf_lt hlt₂
  let f : ℕ → X → ℝ := fun k ↦ U₁.indicator (f₁ (φ k)) + U₂.indicator (f₂ (ψ k))
  let g : ℕ → X → ℝ≥0∞ := fun k ↦ U₁.indicator (g₁ (φ k)) + U₂.indicator (g₂ (ψ k))
  have hf_eq₁ (k : ℕ) : EqOn (f k) (f₁ (φ k)) U₁ := fun x hx ↦ by
    simp [f, indicator_of_mem hx, indicator_of_notMem (hdisj.notMem_of_mem_left hx)]
  have hf_eq₂ (k : ℕ) : EqOn (f k) (f₂ (ψ k)) U₂ := fun x hx ↦ by
    simp [f, indicator_of_mem hx, indicator_of_notMem (hdisj.notMem_of_mem_right hx)]
  have hg_eq₁ (k : ℕ) : EqOn (g k) (g₁ (φ k)) U₁ := fun x hx ↦ by
    simp [g, indicator_of_mem hx, indicator_of_notMem (hdisj.notMem_of_mem_left hx)]
  have hg_eq₂ (k : ℕ) : EqOn (g k) (g₂ (ψ k)) U₂ := fun x hx ↦ by
    simp [g, indicator_of_mem hx, indicator_of_notMem (hdisj.notMem_of_mem_right hx)]
  have hf_int (k : ℕ) (x : X) {r : ℝ} (hr : 0 < r) :
      IntegrableOn (f k) (ball x r ∩ (U₁ ∪ U₂)) μ := by
    rw [inter_union_distrib_left]
    have hi₁ : IntegrableOn (f k) (ball x r ∩ U₁) μ :=
      (hf₁ (φ k) x hr).congr_fun ((hf_eq₁ k).symm.mono inter_subset_right)
        (isOpen_ball.inter hU₁).measurableSet
    have hi₂ : IntegrableOn (f k) (ball x r ∩ U₂) μ :=
      (hf₂ (ψ k) x hr).congr_fun ((hf_eq₂ k).symm.mono inter_subset_right)
        (isOpen_ball.inter hU₂).measurableSet
    exact hi₁.union hi₂
  have hg_sug (k : ℕ) :
      Measurable (g k) ∧ IsStrongUpperGradientOn (U₁ ∪ U₂) (fun x ↦ (f k x : EReal)) (g k) := by
    refine ⟨((hg₁ (φ k)).1.indicator hU₁.measurableSet).add
      ((hg₂ (ψ k)).1.indicator hU₂.measurableSet), ?_⟩
    exact isStrongUpperGradientOn_union_of_isOpen hU₁ hU₂ hdisj (hg₁ (φ k)).2 (hg₂ (ψ k)).2
      (fun x hx ↦ congrArg Real.toEReal (hf_eq₁ k hx))
      (fun x hx ↦ congrArg Real.toEReal (hf_eq₂ k hx))
      (hg_eq₁ k) (hg_eq₂ k)
  have hlim (x : X) {r : ℝ} (hr : 0 < r) :
      Tendsto (fun k ↦ ∫⁻ y in ball x r ∩ (U₁ ∪ U₂), ‖f k y - E.indicator 1 y‖ₑ ∂μ)
        atTop (𝓝 0) := by
    have hsplit (k : ℕ) :
        ∫⁻ y in ball x r ∩ (U₁ ∪ U₂), ‖f k y - E.indicator 1 y‖ₑ ∂μ =
          ∫⁻ y in ball x r ∩ U₁, ‖f₁ (φ k) y - E.indicator 1 y‖ₑ ∂μ +
            ∫⁻ y in ball x r ∩ U₂, ‖f₂ (ψ k) y - E.indicator 1 y‖ₑ ∂μ := by
      rw [inter_union_distrib_left,
        lintegral_union (isOpen_ball.inter hU₂).measurableSet
          (hdisj.mono inter_subset_right inter_subset_right)]
      have hl₁ : ∫⁻ y in ball x r ∩ U₁, ‖f k y - E.indicator 1 y‖ₑ ∂μ =
          ∫⁻ y in ball x r ∩ U₁, ‖f₁ (φ k) y - E.indicator 1 y‖ₑ ∂μ :=
        setLIntegral_congr_fun (isOpen_ball.inter hU₁).measurableSet
          (fun y hy ↦ by rw [hf_eq₁ k hy.2])
      have hl₂ : ∫⁻ y in ball x r ∩ U₂, ‖f k y - E.indicator 1 y‖ₑ ∂μ =
          ∫⁻ y in ball x r ∩ U₂, ‖f₂ (ψ k) y - E.indicator 1 y‖ₑ ∂μ :=
        setLIntegral_congr_fun (isOpen_ball.inter hU₂).measurableSet
          (fun y hy ↦ by rw [hf_eq₂ k hy.2])
      rw [hl₁, hl₂]
    simp_rw [hsplit]
    simpa only [Function.comp_apply, add_zero] using
      ((hlim₁ x hr).comp hφ_mono.tendsto_atTop).add ((hlim₂ x hr).comp hψ_mono.tendsto_atTop)
  have hbound : liminf (fun k ↦ ∫⁻ y in U₁ ∪ U₂, g k y ∂μ) atTop ≤
      metricPerimeter μ U₁ E + metricPerimeter μ U₂ E + (ε : ℝ≥0∞) := by
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦ ?_)
    have hhalf : ((ε / 2 : ℝ≥0) : ℝ≥0∞) + ((ε / 2 : ℝ≥0) : ℝ≥0∞) = (ε : ℝ≥0∞) := by
      rw [← ENNReal.coe_add, add_halves]
    calc ∫⁻ y in U₁ ∪ U₂, g k y ∂μ
        = ∫⁻ y in U₁, g k y ∂μ + ∫⁻ y in U₂, g k y ∂μ :=
          lintegral_union hU₂.measurableSet hdisj
      _ = ∫⁻ y in U₁, g₁ (φ k) y ∂μ + ∫⁻ y in U₂, g₂ (ψ k) y ∂μ := by
          rw [setLIntegral_congr_fun hU₁.measurableSet (hg_eq₁ k),
            setLIntegral_congr_fun hU₂.measurableSet (hg_eq₂ k)]
      _ ≤ (metricPerimeter μ U₁ E + (ε / 2 : ℝ≥0)) + (metricPerimeter μ U₂ E + (ε / 2 : ℝ≥0)) :=
          add_le_add (hφ_lt k).le (hψ_lt k).le
      _ = metricPerimeter μ U₁ E + metricPerimeter μ U₂ E + (ε : ℝ≥0∞) := by
          rw [add_add_add_comm, hhalf]
  exact (metricPerimeter_le_liminf hf_int hg_sug hlim).trans hbound

/-- Superadditivity of `metricPerimeter` on disjoint regions when `U₂` is measurable. -/
theorem le_metricPerimeter_union {μ : Measure X} {U₁ U₂ E : Set X} (hU₂ : MeasurableSet U₂)
    (hdisj : Disjoint U₁ U₂) :
    metricPerimeter μ U₁ E + metricPerimeter μ U₂ E ≤ metricPerimeter μ (U₁ ∪ U₂) E := by
  rw [le_metricPerimeter_iff]; intro f g hf hg hlim
  have h₁ := metricPerimeter_le_liminf_of_subset subset_union_left hf hg hlim
  have h₂ := metricPerimeter_le_liminf_of_subset subset_union_right hf hg hlim
  calc metricPerimeter μ U₁ E + metricPerimeter μ U₂ E
      ≤ liminf (fun n ↦ ∫⁻ y in U₁, g n y ∂μ) atTop +
          liminf (fun n ↦ ∫⁻ y in U₂, g n y ∂μ) atTop := add_le_add h₁ h₂
    _ ≤ liminf (fun n ↦ ∫⁻ y in U₁, g n y ∂μ + ∫⁻ y in U₂, g n y ∂μ) atTop :=
        liminf_add_le_liminf _ _
    _ = liminf (fun n ↦ ∫⁻ y in U₁ ∪ U₂, g n y ∂μ) atTop := by
        simp_rw [← lintegral_union hU₂ hdisj]

/-- Finite additivity of `metricPerimeter` on disjoint open regions when `μ` is
opens-measurable. -/
theorem metricPerimeter_union_of_isOpen [OpensMeasurableSpace X] {μ : Measure X}
    {U₁ U₂ E : Set X} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hdisj : Disjoint U₁ U₂) :
    metricPerimeter μ (U₁ ∪ U₂) E = metricPerimeter μ U₁ E + metricPerimeter μ U₂ E :=
  le_antisymm (metricPerimeter_union_le_of_isOpen hU₁ hU₂ hdisj)
    (le_metricPerimeter_union hU₂.measurableSet hdisj)

end MetricPerimeter

/-! ### 5. Quantitative and Localized Witnesses on `(ℝ, volume)` -/

section RealWitnesses

private lemma exists_Icc_subinterval_eq_endpoints {γ : ℝ → ℝ} {a b y₁ y₂ : ℝ}
    (hcont : ContinuousOn γ (Icc a b)) (hab : a ≤ b) (hy : y₂ < y₁)
    (ha : y₁ ≤ γ a) (hb : γ b ≤ y₂) :
    ∃ t₁ t₂ : ℝ, t₁ ∈ Icc a b ∧ t₂ ∈ Icc a b ∧ t₁ ≤ t₂ ∧
      γ t₁ = y₁ ∧ γ t₂ = y₂ ∧ MapsTo γ (Icc t₁ t₂) (Icc y₂ y₁) := by
  let S₁ : Set ℝ := Icc a b ∩ γ ⁻¹' Ici y₁
  have ha₁ : a ∈ S₁ := ⟨⟨le_rfl, hab⟩, ha⟩
  have hbdd₁ : BddAbove S₁ := ⟨b, fun _ ht ↦ ht.1.2⟩
  have hcl₁ : IsClosed S₁ := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let t₁ : ℝ := sSup S₁
  have ht₁_mem : t₁ ∈ S₁ := hcl₁.csSup_mem ⟨a, ha₁⟩ hbdd₁
  have ht₁_lt : t₁ < b := lt_of_le_of_ne ht₁_mem.1.2 fun heq ↦ by
    have hge : y₁ ≤ γ b := heq ▸ ht₁_mem.2
    linarith
  have h_lt_y₁ : ∀ t ∈ Ioc t₁ b, γ t < y₁ := fun t ht ↦ by
    by_contra! hge
    exact ht.1.not_ge (le_csSup hbdd₁ ⟨⟨ht₁_mem.1.1.trans ht.1.le, ht.2⟩, hge⟩)
  have hγt₁_le : γ t₁ ≤ y₁ := by
    have htend : Tendsto γ (𝓝[>] t₁) (𝓝 (γ t₁)) :=
      (hcont t₁ ht₁_mem.1).mono_left (nhdsWithin_le_iff.mpr
        (mem_of_superset (Ioc_mem_nhdsGT ht₁_lt) fun t ht ↦ ⟨ht₁_mem.1.1.trans ht.1.le, ht.2⟩))
    exact le_of_tendsto htend
      (eventually_of_mem (Ioc_mem_nhdsGT ht₁_lt) fun t ht ↦ (h_lt_y₁ t ht).le)
  have hγt₁ : γ t₁ = y₁ := le_antisymm hγt₁_le ht₁_mem.2
  let S₂ : Set ℝ := Icc t₁ b ∩ γ ⁻¹' Iic y₂
  have hb₂ : b ∈ S₂ := ⟨⟨ht₁_lt.le, le_rfl⟩, hb⟩
  have hbdd₂ : BddBelow S₂ := ⟨t₁, fun _ ht ↦ ht.1.1⟩
  have hcl₂ : IsClosed S₂ :=
    (hcont.mono (Icc_subset_Icc_left ht₁_mem.1.1)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  let t₂ : ℝ := sInf S₂
  have ht₂_mem : t₂ ∈ S₂ := hcl₂.csInf_mem ⟨b, hb₂⟩ hbdd₂
  have ht₁₂_lt : t₁ < t₂ := lt_of_le_of_ne ht₂_mem.1.1 fun heq ↦ by
    have hle : γ t₁ ≤ y₂ := heq ▸ ht₂_mem.2
    linarith
  have h_gt_y₂ : ∀ t ∈ Ico t₁ t₂, y₂ < γ t := fun t ht ↦ by
    by_contra! hle
    exact ht.2.not_ge (csInf_le hbdd₂ ⟨⟨ht.1, ht.2.le.trans ht₂_mem.1.2⟩, hle⟩)
  have ht₂_Icc : t₂ ∈ Icc a b := ⟨ht₁_mem.1.1.trans ht₂_mem.1.1, ht₂_mem.1.2⟩
  have hy₂_le : y₂ ≤ γ t₂ := by
    have htend : Tendsto γ (𝓝[<] t₂) (𝓝 (γ t₂)) :=
      (hcont t₂ ht₂_Icc).mono_left (nhdsWithin_le_iff.mpr
        (mem_of_superset (Ico_mem_nhdsLT ht₁₂_lt)
          fun t ht ↦ ⟨ht₁_mem.1.1.trans ht.1, ht.2.le.trans ht₂_mem.1.2⟩))
    exact ge_of_tendsto htend
      (eventually_of_mem (Ico_mem_nhdsLT ht₁₂_lt) fun t ht ↦ (h_gt_y₂ t ht).le)
  have hγt₂ : γ t₂ = y₂ := le_antisymm ht₂_mem.2 hy₂_le
  refine ⟨t₁, t₂, ht₁_mem.1, ht₂_Icc, ht₁₂_lt.le, hγt₁, hγt₂, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht₁_t
  · rw [hγt₁]; exact ⟨hy.le, le_rfl⟩
  · rcases eq_or_lt_of_le ht.2 with rfl | ht_t₂
    · rw [hγt₂]; exact ⟨le_rfl, hy.le⟩
    · exact ⟨(h_gt_y₂ t ⟨ht.1, ht_t₂⟩).le, (h_lt_y₁ t ⟨ht₁_t, ht.2.trans ht₂_mem.1.2⟩).le⟩

private lemma exists_uIcc_subinterval_eq_endpoints {γ : ℝ → ℝ} {a b y₁ y₂ : ℝ}
    (hcont : ContinuousOn γ [[a, b]]) (hy : y₂ < y₁) (ha : y₁ ≤ γ a) (hb : γ b ≤ y₂) :
    ∃ t₁ t₂ : ℝ, t₁ ∈ [[a, b]] ∧ t₂ ∈ [[a, b]] ∧
      γ t₁ = y₁ ∧ γ t₂ = y₂ ∧ MapsTo γ [[t₁, t₂]] (Icc y₂ y₁) := by
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hcont ⊢
    obtain ⟨t₁, t₂, ht₁, ht₂, ht₁₂, hγ₁, hγ₂, hmap⟩ :=
      exists_Icc_subinterval_eq_endpoints hcont hab hy ha hb
    exact ⟨t₁, t₂, ht₁, ht₂, hγ₁, hγ₂, by simpa only [uIcc_of_le ht₁₂] using hmap⟩
  · have hcont' : ContinuousOn (fun t ↦ γ (-t)) (Icc (-a) (-b)) := by
      refine hcont.comp continuous_neg.continuousOn fun t ht ↦ ?_
      rw [uIcc_of_ge hba]
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨s₁, s₂, hs₁, hs₂, hs₁₂, hγ₁, hγ₂, hmap⟩ :=
      exists_Icc_subinterval_eq_endpoints hcont' (neg_le_neg hba) hy (by simpa) (by simpa)
    refine ⟨-s₁, -s₂, ?_, ?_, hγ₁, hγ₂, fun t ht ↦ ?_⟩
    · rw [uIcc_of_ge hba]; exact ⟨by linarith [hs₁.2], by linarith [hs₁.1]⟩
    · rw [uIcc_of_ge hba]; exact ⟨by linarith [hs₂.2], by linarith [hs₂.1]⟩
    · rw [uIcc_of_ge (neg_le_neg hs₁₂)] at ht
      simpa only [neg_neg] using
        hmap (show -t ∈ Icc s₁ s₂ from ⟨by linarith [ht.2], by linarith [ht.1]⟩)

/-- Quantitative witness on `(ℝ, volume)`: `Ioi (0 : ℝ)` has metric perimeter at most `1` in
`univ`. -/
theorem metricPerimeter_Ioi_volume_real_le_one :
    metricPerimeter (volume : Measure ℝ) univ (Ioi (0 : ℝ)) ≤ 1 := by
  let K : ℕ → ℝ≥0 := fun n ↦ ⟨(n : ℝ) + 1, by positivity⟩
  let f : ℕ → ℝ → ℝ := fun n x ↦ max 0 (min 1 (((n : ℝ) + 1) * x))
  let A : ℕ → Set ℝ := fun n ↦ Icc 0 ((n + 1 : ℝ)⁻¹)
  let g : ℕ → ℝ → ℝ≥0∞ := fun n ↦ (A n).indicator (fun _ ↦ (K n : ℝ≥0∞))
  have hpos (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlip (n : ℕ) : LipschitzWith (K n) (f n) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq]
      refine (abs_max_sub_max_le_max 0 _ 0 _).trans
        (max_le (by simp only [sub_self, abs_zero]; positivity) ?_)
      refine (abs_min_sub_min_le_max 1 _ 1 _).trans
        (max_le (by simp only [sub_self, abs_zero]; positivity) ?_)
      rw [← mul_sub, abs_mul, abs_of_pos (hpos n)]; exact le_rfl
  have hf0 (n : ℕ) {y : ℝ} (hy : y < 0) : f n y = 0 :=
    max_eq_left ((min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (hpos n).le hy.le))
  have hf1 (n : ℕ) {y : ℝ} (hy : ((n : ℝ) + 1)⁻¹ < y) : f n y = 1 := by
    have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * y := by linarith [(inv_lt_iff_one_lt_mul₀ (hpos n)).mp hy]
    simp [f, min_eq_left h1]
  have hg_sug (n : ℕ) :
      IsStrongUpperGradientOn univ (fun x ↦ (f n x : EReal)) (g n) := by
    intro γ a b hγ _
    set J := ∫⁻ r in Ι a b, g n (γ r) * TauCeti.metricDerivative γ r
    rcases le_or_gt (f n (γ a)) (f n (γ b)) with hle | hlt
    · exact (EReal.coe_le_coe_iff.mpr hle).trans
        (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg J))
    · rcases eq_or_ne J ∞ with hJ | hJ
      · rw [hJ, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
      · have hfa_pos : 0 < f n (γ a) := lt_of_le_of_lt (le_max_left _ _) hlt
        have hfb_lt : f n (γ b) < 1 := lt_of_lt_of_le hlt (max_le zero_le_one (min_le_left _ _))
        let δ : ℝ := ((n : ℝ) + 1)⁻¹
        have hδ_pos : 0 < δ := inv_pos.mpr (hpos n)
        let y₁ : ℝ := δ * f n (γ a)
        let y₂ : ℝ := δ * f n (γ b)
        have hy₁_le : y₁ ≤ γ a := by
          have hm_pos : 0 < min 1 (((n : ℝ) + 1) * γ a) := by
            rcases lt_max_iff.mp hfa_pos with h0 | hm
            · exact absurd h0 (lt_irrefl 0)
            · exact hm
          have hfa_le : f n (γ a) ≤ ((n : ℝ) + 1) * γ a := by
            rw [show f n (γ a) = min 1 (((n : ℝ) + 1) * γ a) from max_eq_right hm_pos.le]
            exact min_le_right _ _
          calc y₁ = δ * f n (γ a) := rfl
            _ ≤ δ * (((n : ℝ) + 1) * γ a) := mul_le_mul_of_nonneg_left hfa_le hδ_pos.le
            _ = γ a := by rw [← mul_assoc, inv_mul_cancel₀ (hpos n).ne', one_mul]
        have hy₂_ge : γ b ≤ y₂ := by
          have hm_lt : ((n : ℝ) + 1) * γ b < 1 := by
            by_contra! hge
            have : f n (γ b) = 1 := by simp [f, min_eq_left hge]
            linarith
          have hm_le : ((n : ℝ) + 1) * γ b ≤ f n (γ b) := by
            calc ((n : ℝ) + 1) * γ b = min 1 (((n : ℝ) + 1) * γ b) := (min_eq_right hm_lt.le).symm
              _ ≤ f n (γ b) := le_max_right _ _
          calc γ b = δ * (((n : ℝ) + 1) * γ b) := by
                rw [← mul_assoc, inv_mul_cancel₀ (hpos n).ne', one_mul]
            _ ≤ δ * f n (γ b) := mul_le_mul_of_nonneg_left hm_le hδ_pos.le
        have hy₂₁ : y₂ < y₁ := mul_lt_mul_of_pos_left hlt hδ_pos
        obtain ⟨t₁, t₂, ht₁, ht₂, hγt₁, hγt₂, hmapA⟩ :=
          exists_uIcc_subinterval_eq_endpoints hγ.continuousOn' hy₂₁ hy₁_le hy₂_ge
        have hsubA : Icc y₂ y₁ ⊆ A n := by
          intro y hy
          have hfb_nn : 0 ≤ f n (γ b) := le_max_left _ _
          have hfa_le1 : f n (γ a) ≤ 1 := max_le zero_le_one (min_le_left _ _)
          exact ⟨(mul_nonneg hδ_pos.le hfb_nn).trans hy.1,
            hy.2.trans (by simpa [y₁, δ] using mul_le_mul_of_nonneg_left hfa_le1 hδ_pos.le)⟩
        have hsub_uIoc : Ι t₁ t₂ ⊆ Ι a b :=
          fun r hr ↦ ⟨(le_min ht₁.1 ht₂.1).trans_lt hr.1, hr.2.trans (max_le ht₁.2 ht₂.2)⟩
        have hed : ENNReal.ofReal (f n (γ a) - f n (γ b)) ≤ J := by
          calc ENNReal.ofReal (f n (γ a) - f n (γ b))
              = ENNReal.ofReal (((n : ℝ) + 1) * dist (γ t₁) (γ t₂)) := by
                  rw [hγt₁, hγt₂, Real.dist_eq, abs_of_pos (sub_pos.mpr hy₂₁)]
                  simp only [y₁, y₂, δ, ← mul_sub, ← mul_assoc, mul_inv_cancel₀ (hpos n).ne',
                    one_mul]
            _ = (K n : ℝ≥0∞) * edist (γ t₁) (γ t₂) := by
                  rw [ENNReal.ofReal_mul (hpos n).le, edist_dist, ← ENNReal.ofReal_coe_nnreal]
                  rfl
            _ ≤ (K n : ℝ≥0∞) * ∫⁻ r in Ι t₁ t₂, TauCeti.metricDerivative γ r :=
                  mul_le_mul_right (hγ.edist_le_lintegral_metricDerivative ht₁ ht₂) _
            _ = ∫⁻ r in Ι t₁ t₂, (K n : ℝ≥0∞) * TauCeti.metricDerivative γ r :=
                  (lintegral_const_mul' (K n : ℝ≥0∞) _ ENNReal.coe_ne_top).symm
            _ = ∫⁻ r in Ι t₁ t₂, g n (γ r) * TauCeti.metricDerivative γ r := by
                  refine lintegral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
                  exact Eventually.of_forall fun r hr ↦ by
                    dsimp only
                    rw [show g n (γ r) = (K n : ℝ≥0∞) from
                      indicator_of_mem (hsubA (hmapA (uIoc_subset_uIcc hr))) _]
            _ ≤ J := lintegral_mono_set hsub_uIoc
        rw [EReal.coe_le_coe_add_coe_ennreal_iff hJ]
        linarith [(ENNReal.ofReal_le_iff_le_toReal hJ).mp hed]
  have hlim : ∀ (x : ℝ) {r : ℝ}, 0 < r →
      Tendsto (fun n ↦ ∫⁻ y in ball x r ∩ univ, ‖f n y - (Ioi (0 : ℝ)).indicator 1 y‖ₑ ∂volume)
        atTop (𝓝 0) := by
    intro x r _
    have hbound (n : ℕ) :
        ∫⁻ y in ball x r ∩ univ, ‖f n y - (Ioi (0 : ℝ)).indicator 1 y‖ₑ ∂volume ≤
          ENNReal.ofReal (((n : ℝ) + 1)⁻¹) := by
      calc ∫⁻ y in ball x r ∩ univ, ‖f n y - (Ioi (0 : ℝ)).indicator 1 y‖ₑ ∂volume
          ≤ ∫⁻ y in (univ : Set ℝ), ‖f n y - (Ioi (0 : ℝ)).indicator 1 y‖ₑ ∂volume :=
            lintegral_mono_set (subset_univ _)
        _ = ∫⁻ y, ‖f n y - (Ioi (0 : ℝ)).indicator 1 y‖ₑ ∂volume := by rw [Measure.restrict_univ]
        _ ≤ ∫⁻ y, (A n).indicator (1 : ℝ → ℝ≥0∞) y ∂volume := lintegral_mono fun y ↦ by
            by_cases hy : y ∈ A n
            · simp only [indicator_of_mem hy, Pi.one_apply]
              have hfb : 0 ≤ f n y ∧ f n y ≤ 1 :=
                ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
              by_cases hyI : y ∈ Ioi (0 : ℝ) <;>
                simp [hyI, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_one, abs_le] <;>
                constructor <;> linarith
            · simp only [indicator_of_notMem hy]
              simp only [A, mem_Icc, not_and_or, not_le] at hy
              rcases hy with hlt | hgt
              · simp [hf0 n hlt, hlt.not_gt]
              · have hinv : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (hpos n)
                simp [hf1 n hgt, show (0 : ℝ) < y by linarith]
        _ = volume (A n) := lintegral_indicator_one measurableSet_Icc
        _ = ENNReal.ofReal (((n : ℝ) + 1)⁻¹) := by rw [Real.volume_Icc, sub_zero]
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun _ ↦ zero_le) hbound
  refine (metricPerimeter_le_liminf
    (fun n x r _ ↦ ((hlip n).continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall x r)).mono_set (inter_subset_left.trans ball_subset_closedBall))
    (fun n ↦ ⟨measurable_const.indicator measurableSet_Icc, hg_sug n⟩) hlim).trans ?_
  refine liminf_le_of_frequently_le' <| Frequently.of_forall fun n ↦ ?_
  rw [Measure.restrict_univ, lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
    sub_zero, ← ENNReal.ofReal_coe_nnreal]
  have hK_eq : ((K n : ℝ≥0) : ℝ) = (n : ℝ) + 1 := rfl
  rw [hK_eq, ← ENNReal.ofReal_mul (hpos n).le, mul_inv_cancel₀ (hpos n).ne', ENNReal.ofReal_one]

/-- Positive witness on `(ℝ, volume)`: the half-line `Ioi (0 : ℝ)` has finite metric perimeter. -/
theorem hasMetricFinitePerimeter_Ioi_volume_real :
    HasMetricFinitePerimeter (volume : Measure ℝ) (Ioi (0 : ℝ)) :=
  ⟨measurableSet_Ioi, metricPerimeter_Ioi_volume_real_le_one.trans_lt ENNReal.one_lt_top⟩

/-- Negative quantitative witness on `(ℝ, volume)`: the countable union of separated unit
intervals `⋃ n : ℕ, Icc (2 * n : ℝ) (2 * n + 1)` has infinite metric perimeter in `univ`. -/
theorem metricPerimeter_iUnion_even_Icc_volume_real :
    metricPerimeter (volume : Measure ℝ) univ
        (⋃ n : ℕ, Icc (2 * (n : ℝ)) (2 * (n : ℝ) + 1)) = ⊤ := by
  set E : Set ℝ := ⋃ n : ℕ, Icc (2 * (n : ℝ)) (2 * (n : ℝ) + 1)
  rw [eq_top_iff, le_metricPerimeter_iff]; intro f g _ hg hlim
  have hball_step (k : ℕ) :
      ∀ᶠ n in atTop, (1 / 2 : ℝ≥0∞) ≤ ∫⁻ y in ball (2 * (k : ℝ) + 1) 1, g n y ∂volume := by
    set x₀ : ℝ := 2 * (k : ℝ) + 1; set B : Set ℝ := ball x₀ 1
    set L : Set ℝ := Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1)
    set R : Set ℝ := Ioo (2 * (k : ℝ) + 1) (2 * (k : ℝ) + 2)
    have hL_sub : L ⊆ B := fun y hy ↦
      mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
    have hR_sub : R ⊆ B := fun y hy ↦
      mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
    have hR_not : ∀ y ∈ R, y ∉ E := fun y hy hmem ↦ by
      rcases mem_iUnion.mp hmem with ⟨m, hm1, hm2⟩
      rcases lt_trichotomy m k with hlt' | rfl | hgt'
      · have : (m : ℝ) + 1 ≤ k := by exact_mod_cast hlt'
        linarith [hy.1]
      · linarith [hy.1]
      · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hgt'
        linarith [hy.2]
    have hlim_k := hlim x₀ zero_lt_one; rw [inter_univ] at hlim_k
    filter_upwards [hlim_k.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1 / 4))] with n hn
    have hpick {S : Set ℝ} (hS : S ⊆ B) (hmS : MeasurableSet S) (hvol : volume S = 1) :
        ∃ a ∈ S, ‖f n a - E.indicator 1 a‖ₑ ≤ 1 / 4 := by
      by_contra! hall
      have hbad : (1 / 4 : ℝ≥0∞) ≤ ∫⁻ y in S, ‖f n y - E.indicator 1 y‖ₑ ∂volume := by
        calc (1 / 4 : ℝ≥0∞) = ∫⁻ _ in S, (1 / 4 : ℝ≥0∞) ∂volume := by
              rw [setLIntegral_const, hvol, mul_one]
          _ ≤ ∫⁻ y in S, ‖f n y - E.indicator 1 y‖ₑ ∂volume :=
              setLIntegral_mono' hmS fun y hy ↦ (hall y hy).le
      exact hn.not_ge (hbad.trans (lintegral_mono_set hS))
    obtain ⟨a, haL, ha⟩ := hpick hL_sub measurableSet_Ioo (by rw [Real.volume_Ioo]; norm_num)
    obtain ⟨b, hbR, hb⟩ := hpick hR_sub measurableSet_Ioo (by rw [Real.volume_Ioo]; norm_num)
    have haE : a ∈ E := mem_iUnion.mpr ⟨k, haL.1.le, haL.2.le⟩
    rw [indicator_of_mem haE, Pi.one_apply] at ha
    rw [indicator_of_notMem (hR_not b hbR), sub_zero] at hb
    have hdiff : (1 / 2 : ℝ≥0∞) ≤ edist (f n a) (f n b) := by
      have h14 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
        rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
      have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [one_div, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
      have ha' : |f n a - 1| ≤ 1 / 4 := by
        rw [Real.eNorm_eq_ofReal_abs, h14] at ha
        exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp ha
      have hb' : |f n b| ≤ 1 / 4 := by
        rw [Real.eNorm_eq_ofReal_abs, h14] at hb
        exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hb
      rw [edist_dist, Real.dist_eq, h12]
      exact ENNReal.ofReal_le_ofReal (by
        have := abs_le.mp ha'; have := abs_le.mp hb'
        exact (le_abs_self _).trans' (by linarith))
    have hsub_uIoc : Ι a b ⊆ B := fun y hy ↦ by
      rw [uIoc_of_le (haL.2.trans hbR.1).le] at hy
      exact mem_ball.mpr (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, haL.1, hbR.2])
    have hsug : edist (f n a) (f n b) ≤ ∫⁻ r in Ι a b, g n r := by
      simpa [(hasDerivAt_id _).metricDerivative_eq] using
        (hg n).2.edist_le_lintegral (a := a) (b := b)
          LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval (mapsTo_univ _ _)
    exact hdiff.trans (hsug.trans (lintegral_mono_set hsub_uIoc))
  have hM_le (M : ℕ) : (M : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ≤
      liminf (fun n ↦ ∫⁻ y in (univ : Set ℝ), g n y ∂volume) atTop := by
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [(Finset.eventually_all (Finset.range M)).mpr fun k _ ↦ hball_step k] with n hn
    have hdisj : (Finset.range M : Set ℕ).PairwiseDisjoint fun k ↦ ball (2 * (k : ℝ) + 1) 1 := by
      intro i _ j _ hij; refine disjoint_left.mpr fun y hyi hyj ↦ ?_
      rw [mem_ball, Real.dist_eq] at hyi hyj
      rcases Nat.lt_or_gt_of_ne hij with hlt' | hgt'
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt'
        linarith [(abs_lt.mp hyi).2, (abs_lt.mp hyj).1]
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hgt'
        linarith [(abs_lt.mp hyj).2, (abs_lt.mp hyi).1]
    calc (M : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = ∑ _k ∈ Finset.range M, (1 / 2 : ℝ≥0∞) := by simp
      _ ≤ ∑ k ∈ Finset.range M, ∫⁻ y in ball (2 * (k : ℝ) + 1) 1, g n y ∂volume :=
          Finset.sum_le_sum hn
      _ = ∫⁻ y in ⋃ k ∈ Finset.range M, ball (2 * (k : ℝ) + 1) 1, g n y ∂volume :=
          (lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball) (g n)).symm
      _ ≤ ∫⁻ y in (univ : Set ℝ), g n y ∂volume := lintegral_mono_set (subset_univ _)
  by_contra! hlt
  obtain ⟨M, hM⟩ := exists_nat_gt ((liminf (fun n ↦ ∫⁻ y in (univ : Set ℝ), g n y ∂volume)
    atTop).toReal * 2)
  have hle := ENNReal.toReal_mono hlt.ne (hM_le M)
  have hnn := ENNReal.toReal_nonneg
    (a := liminf (fun n ↦ ∫⁻ y in (univ : Set ℝ), g n y ∂volume) atTop)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, one_div, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat] at hle
  linarith

/-- Negative witness on `(ℝ, volume)`: the countable union of separated unit intervals
`⋃ n : ℕ, Icc (2 * n : ℝ) (2 * n + 1)` does not have finite metric perimeter. -/
theorem not_hasMetricFinitePerimeter_iUnion_even_Icc_volume_real :
    ¬ HasMetricFinitePerimeter (volume : Measure ℝ)
        (⋃ n : ℕ, Icc (2 * (n : ℝ)) (2 * (n : ℝ) + 1)) := by
  rintro ⟨-, hlt⟩
  exact hlt.ne metricPerimeter_iUnion_even_Icc_volume_real

/-- Localized witness on `(ℝ, volume)`: `Ioo (0 : ℝ) 1` has zero metric perimeter inside the
disconnected open region `Ioo (-1 : ℝ) 0 ∪ Ioo 0 1`. -/
theorem metricPerimeter_Ioo_union_Ioo_volume_real :
    metricPerimeter (volume : Measure ℝ) (Ioo (-1 : ℝ) 0 ∪ Ioo 0 1) (Ioo (0 : ℝ) 1) = 0 := by
  have hdisj : Disjoint (Ioo (-1 : ℝ) 0) (Ioo 0 1) :=
    disjoint_left.mpr fun _ hx₁ hx₂ ↦ by linarith [hx₁.2, hx₂.1]
  have hfin : ∀ (x : ℝ) {r : ℝ}, 0 < r → volume (ball x r ∩ Ioo (0 : ℝ) 1) < ⊤ :=
    fun x _ _ ↦ (measure_mono inter_subset_left).trans_lt isBounded_ball.measure_lt_top
  rw [metricPerimeter_union_of_isOpen isOpen_Ioo isOpen_Ioo hdisj,
    metricPerimeter_eq_zero_of_disjoint isOpen_Ioo.measurableSet hdisj.symm,
    metricPerimeter_eq_zero_of_subset isOpen_Ioo.measurableSet Subset.rfl hfin, zero_add]

example : ProperSpace ℝ := MeasureTheory.isDoublingMeasureWith_two_volume_real.properSpace

end RealWitnesses

end PaperLib.MeasureTheory

end
