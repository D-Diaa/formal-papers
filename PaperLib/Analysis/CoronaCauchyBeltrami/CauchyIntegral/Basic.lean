module

public import PaperLib.MeasureTheory.Geometric.PurelyUnrectifiable
public import PaperLib.Analysis.QuantitativeRectifiability.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Rectifiable Planar Sets, Ahlfors–David Regularity, and Off-Curve Cauchy Integrals

This module develops arc-length Hausdorff measure $\sigma_\Gamma := \mathcal{H}^1 \llcorner_\Gamma$
on planar subsets $\Gamma \subseteq \mathbb{C}$, rectifiable and Ahlfors–David $1$-regular planar
sets, Lipschitz graphs and chord-arc curve parameterizations, and the off-curve Cauchy integral
$\mathcal{C}_\Gamma f$ together with its off-curve modulus decay, holomorphicity on
$\mathbb{C} \setminus \Gamma$, and decay at infinity.

All declarations in this module are proved unconditionally under standard Lean axioms. The
$\varepsilon$-truncated
Cauchy singular integral $T_{\Gamma, \varepsilon} f$, fixed-scale $L^p$ bounds, endpoint sharpness
counterexamples, and the Calderón–Coifman–McIntosh–Meyer–David $L^p$ boundedness megatheorem live in
`PaperLib.Analysis.CoronaCauchyBeltrami.CauchyIntegral`.

## Main declarations

- `Complex.curveArcLengthMeasure`, `Complex.curveArcLengthMeasure_ofReal_image`,
  `Complex.curveArcLengthMeasure_ofReal_Icc`: restricted $1$-dimensional Hausdorff measure
  $\sigma_\Gamma = \mathcal{H}^1 \llcorner_\Gamma$ on $\mathbb{C}$ and its isometric pushforward
  along $\mathbb{R} \hookrightarrow \mathbb{C}$.
- `Complex.IsRectifiablePlanarSet`, `Complex.isRectifiablePlanarSet_of_lipschitzWith`,
  `Complex.isRectifiablePlanarSet_ofReal_Icc`, `Complex.not_isRectifiablePlanarSet_univ`:
  Borel measurable planar sets of finite $1$-dimensional Hausdorff measure whose arc-length measure
  is countably $1$-rectifiable (`MeasureTheory.IsRectifiableMeasure`).
- `Complex.IsAhlforsDavidOneRegularSet`, `Complex.isAhlforsDavidOneRegularSet_ofReal_Icc_of_lt`,
  `Complex.isAhlforsDavidOneRegularSet_ofReal_Icc`, `Complex.IsAhlforsDavidOneRegularSet.one_le`,
  `Complex.not_isAhlforsDavidOneRegularSet_of_lt_one`,
  `Complex.not_isAhlforsDavidOneRegularSet_singleton`,
  `Complex.isAhlforsDavidOneRegularSet_lipschitzGraph`,
  `Complex.isAhlforsDavidOneRegularSet_of_isChordArcCurveParam`: $(1, D)$-Ahlfors–David regular
  planar sets (`MeasureTheory.IsADRegularSetWith 1 D Γ`) and (under standard Lean axioms) regularity
  criteria for real
  intervals, Lipschitz graphs, and chord-arc curves.
- `Complex.IsChordArcCurveParam`, `Complex.isChordArcCurveParam_ofReal`,
  `Complex.not_isChordArcCurveParam_const`: bi-Lipschitz unit-speed chord-arc curve
  parameterizations $\gamma : \mathbb{R} \to \mathbb{C}$.
- `Complex.offCurveCauchyIntegral`, `Complex.norm_offCurveCauchyIntegral_le_of_dist_ge`,
  `Complex.hasDerivAt_offCurveCauchyIntegral_of_isClosed`,
  `Complex.differentiableOn_offCurveCauchyIntegral_compl`,
  `Complex.tendsto_offCurveCauchyIntegral_cocompact`: the off-curve Cauchy integral
  $\mathcal{C}_\Gamma f$, off-curve modulus decay, holomorphicity on $\mathbb{C} \setminus \Gamma$,
  and vanishing at infinity.
-/

@[expose] public section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Complex

/-! ### Curve arc-length measure and rectifiable planar sets -/

/-- Arc-length measure $\sigma_\Gamma := \mathcal{H}^1 \llcorner_\Gamma$ on a planar set
$\Gamma \subseteq \mathbb{C}$, defined as $1$-dimensional Hausdorff Borel measure restricted to
$\Gamma$. -/
noncomputable def curveArcLengthMeasure (Γ : Set ℂ) : Measure ℂ :=
  (μH[1] : Measure ℂ).restrict Γ

/-- Explicit formula for `Complex.curveArcLengthMeasure`. -/
theorem curveArcLengthMeasure_def (Γ : Set ℂ) :
    curveArcLengthMeasure Γ = (μH[1] : Measure ℂ).restrict Γ := rfl

/-- Total mass of `Complex.curveArcLengthMeasure` on $\mathbb{C}$ equals $\mathcal{H}^1(\Gamma)$. -/
@[simp, grind =]
theorem curveArcLengthMeasure_univ (Γ : Set ℂ) :
    curveArcLengthMeasure Γ Set.univ = (μH[1] : Measure ℂ) Γ := by
  rw [curveArcLengthMeasure_def, Measure.restrict_apply_univ]

/-- The arc-length measure of the empty set is zero. -/
@[simp]
theorem curveArcLengthMeasure_empty : curveArcLengthMeasure ∅ = 0 := by
  simp [curveArcLengthMeasure_def]

/-- The arc-length measure of any singleton $\{z_0\} \subseteq \mathbb{C}$ is zero. -/
@[simp]
theorem curveArcLengthMeasure_singleton (z₀ : ℂ) :
    curveArcLengthMeasure ({z₀} : Set ℂ) = 0 :=
  Measure.restrict_eq_zero.mpr
    ((Measure.nullSingletonClass_hausdorff ℂ zero_lt_one).measure_singleton z₀)

/-- Along the isometric inclusion $\mathbb{R} \hookrightarrow \mathbb{C}$, pushing restricted
Lebesgue measure on a Borel set $s \subseteq \mathbb{R}$ forward yields
`Complex.curveArcLengthMeasure` on the image of $s$. -/
theorem curveArcLengthMeasure_ofReal_image {s : Set ℝ} (hs : MeasurableSet s) :
    Measure.map Complex.ofReal (volume.restrict s) =
      curveArcLengthMeasure (Complex.ofReal '' s) := by
  ext t ht
  have himg_meas : MeasurableSet (Complex.ofReal '' s) :=
    Complex.isometry_ofReal.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr hs
  rw [curveArcLengthMeasure_def, Measure.map_apply Complex.continuous_ofReal.measurable ht,
    Measure.restrict_apply' himg_meas, Measure.restrict_apply' hs, ← hausdorffMeasure_real,
    ← Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl zero_le_one)]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
  exact ⟨by rintro ⟨x, ⟨hxt, hxs⟩, rfl⟩; exact ⟨hxt, x, hxs, rfl⟩,
    by rintro ⟨hzt, x, hxs, rfl⟩; exact ⟨x, ⟨hzt, hxs⟩, rfl⟩⟩

/-- The arc-length measure of a real segment $[a, b] \subseteq \mathbb{C}$ equals
$\mathrm{ofReal}(b - a)$. -/
theorem curveArcLengthMeasure_ofReal_Icc (a b : ℝ) :
    curveArcLengthMeasure (Complex.ofReal '' Set.Icc a b) Set.univ = ENNReal.ofReal (b - a) := by
  rw [← curveArcLengthMeasure_ofReal_image isClosed_Icc.measurableSet,
    Measure.map_apply Complex.continuous_ofReal.measurable MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ, Real.volume_Icc]

/-- A subset $\Gamma \subseteq \mathbb{C}$ is a *rectifiable planar set* if $\Gamma$ is Borel
measurable, has finite $1$-dimensional Hausdorff measure $\mathcal{H}^1(\Gamma) < \infty$, and
its arc-length measure $\mathcal{H}^1 \llcorner_\Gamma$ is a countably $1$-rectifiable Borel measure
(`MeasureTheory.IsRectifiableMeasure 1 (curveArcLengthMeasure Γ)`). -/
def IsRectifiablePlanarSet (Γ : Set ℂ) : Prop :=
  MeasurableSet Γ ∧ (μH[1] : Measure ℂ) Γ < ⊤ ∧
    MeasureTheory.IsRectifiableMeasure 1 (curveArcLengthMeasure Γ)

/-- Explicit propositional formula for `Complex.IsRectifiablePlanarSet`. -/
theorem isRectifiablePlanarSet_def (Γ : Set ℂ) :
    IsRectifiablePlanarSet Γ =
      (MeasurableSet Γ ∧ (μH[1] : Measure ℂ) Γ < ⊤ ∧
        MeasureTheory.IsRectifiableMeasure 1 (curveArcLengthMeasure Γ)) := rfl

/-- Definitional characterization of `Complex.IsRectifiablePlanarSet`. -/
@[simp, grind =]
theorem isRectifiablePlanarSet_iff {Γ : Set ℂ} :
    IsRectifiablePlanarSet Γ ↔
      MeasurableSet Γ ∧ (μH[1] : Measure ℂ) Γ < ⊤ ∧
        MeasureTheory.IsRectifiableMeasure 1 (curveArcLengthMeasure Γ) := Iff.rfl

/-- Borel measurability projection for `Complex.IsRectifiablePlanarSet`. -/
theorem IsRectifiablePlanarSet.measurableSet {Γ : Set ℂ} (hΓ : IsRectifiablePlanarSet Γ) :
    MeasurableSet Γ := hΓ.1

/-- Finite $1$-dimensional Hausdorff measure projection for `Complex.IsRectifiablePlanarSet`. -/
theorem IsRectifiablePlanarSet.measure_lt_top {Γ : Set ℂ} (hΓ : IsRectifiablePlanarSet Γ) :
    (μH[1] : Measure ℂ) Γ < ⊤ := hΓ.2.1

/-- Countably $1$-rectifiable arc-length measure projection for `Complex.IsRectifiablePlanarSet`. -/
theorem IsRectifiablePlanarSet.isRectifiableMeasure {Γ : Set ℂ} (hΓ : IsRectifiablePlanarSet Γ) :
    MeasureTheory.IsRectifiableMeasure 1 (curveArcLengthMeasure Γ) := hΓ.2.2

/-- Every Lipschitz image $\gamma([a, b]) \subseteq \mathbb{C}$ of a compact interval $[a, b]$ is a
rectifiable planar set. -/
theorem isRectifiablePlanarSet_of_lipschitzWith {a b : ℝ} {L : ℝ≥0} {γ : ℝ → ℂ}
    (hγ : LipschitzWith L γ) :
    IsRectifiablePlanarSet (γ '' Set.Icc a b) := by
  have hmeas : MeasurableSet (γ '' Set.Icc a b) :=
    (isCompact_Icc.image hγ.continuous).isClosed.measurableSet
  have hfin : (μH[1] : Measure ℂ) (γ '' Set.Icc a b) < ⊤ := by
    calc (μH[1] : Measure ℂ) (γ '' Set.Icc a b)
        ≤ (L : ℝ≥0∞) ^ (1 : ℝ) * (μH[1] : Measure ℝ) (Set.Icc a b) :=
          hγ.hausdorffMeasure_image_le zero_le_one (Set.Icc a b)
      _ = (L : ℝ≥0∞) * ENNReal.ofReal (b - a) := by
          rw [ENNReal.rpow_one, hausdorffMeasure_real, Real.volume_Icc]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  have hac : curveArcLengthMeasure (γ '' Set.Icc a b) ≪ (μHE[1] : Measure ℂ) := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    rw [Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul,
      mul_eq_zero, ENNReal.coe_eq_zero,
      or_iff_right (Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero 1),
      Nat.cast_one] at hs
    exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self s).trans hs.le)
  let φ : EuclideanSpace ℝ (Fin 1) → ℂ := fun u ↦ γ (u 0)
  have hproj : LipschitzWith 1 (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      exact PiLp.norm_apply_le (u - v) 0
  have hφ_lip : LipschitzWith (L * 1) φ := hγ.comp hproj
  have himg : φ '' {u : EuclideanSpace ℝ (Fin 1) | u 0 ∈ Set.Icc a b} = γ '' Set.Icc a b := by
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq, φ]
    exact ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨u 0, hu, rfl⟩,
      by rintro ⟨t, ht, rfl⟩; exact ⟨EuclideanSpace.single 0 t, by simpa using ht, by simp⟩⟩
  have hrect : TauCeti.CountablyRectifiable 1 (γ '' Set.Icc a b) :=
    himg ▸ TauCeti.CountablyRectifiable.of_lipschitzOnWith hφ_lip.lipschitzOnWith
  refine ⟨hmeas, hfin,
    MeasureTheory.isRectifiableMeasure_iff.mpr ⟨hac, γ '' Set.Icc a b, hrect, ?_⟩⟩
  rw [curveArcLengthMeasure_def, Measure.restrict_apply hmeas.compl, Set.compl_inter_self,
    measure_empty]

/-- Positive non-vacuity witness: the unit real segment $[0, 1] \subseteq \mathbb{C}$ is a
rectifiable planar set. -/
theorem isRectifiablePlanarSet_ofReal_Icc :
    IsRectifiablePlanarSet (Complex.ofReal '' Set.Icc (0 : ℝ) 1) :=
  isRectifiablePlanarSet_of_lipschitzWith Complex.isometry_ofReal.lipschitzWith

/-- Negative non-tautology witness: the full plane $\mathbb{C}$ is not a rectifiable planar set. -/
theorem not_isRectifiablePlanarSet_univ :
    ¬ IsRectifiablePlanarSet (Set.univ : Set ℂ) := by
  rintro ⟨_, hfin, _⟩
  have hsub : Complex.ofReal '' (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℂ) := Set.subset_univ _
  have htop : (μH[1] : Measure ℂ) (Complex.ofReal '' (Set.univ : Set ℝ)) = ⊤ := by
    rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl zero_le_one),
      hausdorffMeasure_real, Real.volume_univ]
  exact hfin.ne (top_unique (htop ▸ measure_mono hsub))

/-! ### Ahlfors–David 1-regular planar sets and chord-arc parameterizations -/

/-- A subset $\Gamma \subseteq \mathbb{C}$ is an *Ahlfors–David $1$-regular planar set* with
constant $D > 0$ if $\Gamma$ is a $(1, D)$-Ahlfors–David regular set in $\mathbb{C}$
(`MeasureTheory.IsADRegularSetWith 1 D Γ`). -/
def IsAhlforsDavidOneRegularSet (D : ℝ) (Γ : Set ℂ) : Prop :=
  MeasureTheory.IsADRegularSetWith 1 D Γ

/-- Explicit propositional formula for `Complex.IsAhlforsDavidOneRegularSet`. -/
theorem isAhlforsDavidOneRegularSet_def (D : ℝ) (Γ : Set ℂ) :
    IsAhlforsDavidOneRegularSet D Γ = MeasureTheory.IsADRegularSetWith 1 D Γ := rfl

/-- Definitional characterization of `Complex.IsAhlforsDavidOneRegularSet`. -/
@[simp, grind =]
theorem isAhlforsDavidOneRegularSet_iff {D : ℝ} {Γ : Set ℂ} :
    IsAhlforsDavidOneRegularSet D Γ ↔ MeasureTheory.IsADRegularSetWith 1 D Γ := Iff.rfl

private lemma isADRegularSetWith_Icc_real {a b : ℝ} (hab : a < b) :
    MeasureTheory.IsADRegularSetWith 1 2 (Set.Icc a b) := by
  have hmeas_eq (s : Set ℝ) : (μH[(1 : ℕ)] : Measure ℝ) s = volume s := by
    rw [Nat.cast_one, hausdorffMeasure_real]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hne : (μH[(1 : ℕ)] : Measure ℝ) (Set.Icc a b) ≠ 0 := by
    rw [hmeas_eq, Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr hba).ne'
  have hediam : Metric.ediam (Set.Icc a b) = ENNReal.ofReal (b - a) := Real.ediam_Icc a b
  refine ⟨isClosed_Icc, hne, two_pos, ?_, ?_⟩
  · intro x hx r hr hr_diam
    rw [hediam] at hr_diam
    have hrba : r ≤ b - a := (ENNReal.ofReal_le_ofReal_iff hba.le).mp hr_diam
    rw [hmeas_eq, Real.ball_eq_Ioo]
    by_cases hx_half : x ≤ (a + b) / 2
    · have hsub : Set.Ioo x (x + r / 2) ⊆ Set.Icc a b ∩ Set.Ioo (x - r) (x + r) :=
        fun y hy ↦ ⟨⟨by linarith [hx.1, hy.1], by linarith [hy.2]⟩,
          ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
      calc ENNReal.ofReal (2⁻¹ * r ^ 1)
          = ENNReal.ofReal (x + r / 2 - x) := by ring_nf
        _ = volume (Set.Ioo x (x + r / 2)) := Real.volume_Ioo.symm
        _ ≤ volume (Set.Icc a b ∩ Set.Ioo (x - r) (x + r)) := measure_mono hsub
    · have hsub : Set.Ioo (x - r / 2) x ⊆ Set.Icc a b ∩ Set.Ioo (x - r) (x + r) :=
        fun y hy ↦ ⟨⟨by linarith [hy.1], by linarith [hx.2, hy.2]⟩,
          ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
      calc ENNReal.ofReal (2⁻¹ * r ^ 1)
          = ENNReal.ofReal (x - (x - r / 2)) := by ring_nf
        _ = volume (Set.Ioo (x - r / 2) x) := Real.volume_Ioo.symm
        _ ≤ volume (Set.Icc a b ∩ Set.Ioo (x - r) (x + r)) := measure_mono hsub
  · intro x _ r _ _
    rw [hmeas_eq, Real.ball_eq_Ioo]
    calc volume (Set.Icc a b ∩ Set.Ioo (x - r) (x + r))
        ≤ volume (Set.Ioo (x - r) (x + r)) := measure_mono Set.inter_subset_right
      _ = ENNReal.ofReal (x + r - (x - r)) := Real.volume_Ioo
      _ = ENNReal.ofReal (2 * r ^ 1) := by ring_nf

/-- Every non-degenerate compact real interval $[a, b] \subseteq \mathbb{C}$ ($a < b$) is an
Ahlfors–David $1$-regular planar set with constant $2$. -/
theorem isAhlforsDavidOneRegularSet_ofReal_Icc_of_lt {a b : ℝ} (hab : a < b) :
    IsAhlforsDavidOneRegularSet 2 (Complex.ofReal '' Set.Icc a b) := by
  rw [isAhlforsDavidOneRegularSet_iff]
  exact (isADRegularSetWith_Icc_real hab).isometry_image Complex.isometry_ofReal
    Complex.isometry_ofReal.isClosedEmbedding.isClosed_range

/-- Positive non-vacuity witness: the unit real segment $[0, 1] \subseteq \mathbb{C}$ is an
Ahlfors–David $1$-regular planar set with constant $2$. -/
theorem isAhlforsDavidOneRegularSet_ofReal_Icc :
    IsAhlforsDavidOneRegularSet 2 (Complex.ofReal '' Set.Icc (0 : ℝ) 1) :=
  isAhlforsDavidOneRegularSet_ofReal_Icc_of_lt zero_lt_one

/-- Every Ahlfors–David $1$-regular planar set has regularity constant $D \ge 1$. -/
theorem IsAhlforsDavidOneRegularSet.one_le {D : ℝ} {Γ : Set ℂ}
    (hΓ : IsAhlforsDavidOneRegularSet D Γ) : 1 ≤ D :=
  hΓ.one_le_of_ediam_pos (hΓ.ediam_pos le_rfl)

/-- No planar subset $\Gamma \subseteq \mathbb{C}$ is Ahlfors–David $1$-regular with constant
$D < 1$. -/
theorem not_isAhlforsDavidOneRegularSet_of_lt_one {D : ℝ} (hD : D < 1) (Γ : Set ℂ) :
    ¬ IsAhlforsDavidOneRegularSet D Γ :=
  fun hΓ ↦ not_lt_of_ge hΓ.one_le hD

/-- Negative non-tautology witness: no singleton $\{z_0\} \subseteq \mathbb{C}$ is an
Ahlfors–David $1$-regular planar set for any constant $D$. -/
theorem not_isAhlforsDavidOneRegularSet_singleton (D : ℝ) (z₀ : ℂ) :
    ¬ IsAhlforsDavidOneRegularSet D ({z₀} : Set ℂ) := by
  intro h
  rw [isAhlforsDavidOneRegularSet_iff] at h
  apply h.hausdorffMeasure_ne_zero
  rw [Nat.cast_one]
  exact (Measure.nullSingletonClass_hausdorff ℂ zero_lt_one).measure_singleton z₀

private lemma isAhlforsDavidOneRegularSet_of_biLipschitz {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {γ : ℝ → ℂ} (hγ : ∀ s t : ℝ, A⁻¹ * |s - t| ≤ ‖γ s - γ t‖ ∧ ‖γ s - γ t‖ ≤ B * |s - t|) :
    IsAhlforsDavidOneRegularSet (2 * A * B) (Set.range γ) := by
  have hlip : LipschitzWith B.toNNReal γ :=
    LipschitzWith.of_dist_le_mul fun s t ↦ by
      rw [Real.coe_toNNReal B hB.le, dist_eq_norm, Real.dist_eq]
      exact (hγ s t).2
  have hanti : AntilipschitzWith A.toNNReal γ :=
    AntilipschitzWith.of_le_mul_dist fun s t ↦ by
      rw [Real.coe_toNNReal A hA.le, Real.dist_eq, dist_eq_norm]
      have h := (hγ s t).1
      rwa [inv_mul_le_iff₀ hA] at h
  have hclosed : IsClosed (Set.range γ) := hanti.isClosed_range hlip.uniformContinuous
  let ψ : ℂ → ℝ := Function.invFun γ
  have hψ_left : ∀ t : ℝ, ψ (γ t) = t := Function.leftInverse_invFun hanti.injective
  have hψ_lip : LipschitzOnWith A.toNNReal ψ (Set.range γ) :=
    LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ by
      rcases hz₁ with ⟨s, rfl⟩
      rcases hz₂ with ⟨t, rfl⟩
      rw [hψ_left s, hψ_left t, Real.coe_toNNReal A hA.le, Real.dist_eq, dist_eq_norm]
      have h := (hγ s t).1
      rwa [inv_mul_le_iff₀ hA] at h
  have hlower_img : ∀ s : Set ℝ,
      volume s ≤ ENNReal.ofReal A * (μH[(1 : ℕ)] : Measure ℂ) (γ '' s) := by
    intro s
    have hcomp : ψ '' (γ '' s) = s := by
      ext t
      simp only [Set.mem_image]
      exact ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; rwa [hψ_left],
        fun ht ↦ ⟨γ t, ⟨t, ht, rfl⟩, hψ_left t⟩⟩
    have hle := (hψ_lip.mono (Set.image_subset_range γ s)).hausdorffMeasure_image_le zero_le_one
    rw [hcomp, hausdorffMeasure_real, ENNReal.rpow_one, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal A hA.le] at hle
    simpa only [Nat.cast_one] using hle
  have hne : (μH[(1 : ℕ)] : Measure ℂ) (Set.range γ) ≠ 0 := by
    intro h0
    have h0' : (μH[(1 : ℕ)] : Measure ℂ) (γ '' Set.Ioo (0 : ℝ) 1) = 0 :=
      measure_mono_null (Set.image_subset_range γ _) h0
    have hvol := hlower_img (Set.Ioo (0 : ℝ) 1)
    rw [h0', mul_zero, Real.volume_Ioo] at hvol
    norm_num at hvol
  rw [isAhlforsDavidOneRegularSet_iff]
  refine ⟨hclosed, hne, by positivity, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ r hr _
    let s := Set.Ioo (x - r / B) (x + r / B)
    have hsub : γ '' s ⊆ Set.range γ ∩ Metric.ball (γ x) r := by
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨⟨t, rfl⟩, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have habs : |t - x| < r / B := abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      calc ‖γ t - γ x‖ ≤ B * |t - x| := (hγ t x).2
        _ < B * (r / B) := mul_lt_mul_of_pos_left habs hB
        _ = r := mul_div_cancel₀ r hB.ne'
    have hA_ne0 : ENNReal.ofReal A ≠ 0 := (ENNReal.ofReal_pos.mpr hA).ne'
    have hreal : A * ((2 * A * B)⁻¹ * r ^ 1) ≤ x + r / B - (x - r / B) := by
      have h1 : A * ((2 * A * B)⁻¹ * r ^ 1) = r / (2 * B) := by
        field_simp [hA.ne', hB.ne']
      have h2 : x + r / B - (x - r / B) = 2 * r / B := by ring
      rw [h1, h2]
      have hdiff : 2 * r / B - r / (2 * B) = 3 * r / (2 * B) := by ring
      have hpos : 0 ≤ 3 * r / (2 * B) := by positivity
      linarith
    have hmul : ENNReal.ofReal A * ENNReal.ofReal ((2 * A * B)⁻¹ * r ^ 1) ≤
        ENNReal.ofReal A * (μH[(1 : ℕ)] : Measure ℂ) (Set.range γ ∩ Metric.ball (γ x) r) := by
      calc ENNReal.ofReal A * ENNReal.ofReal ((2 * A * B)⁻¹ * r ^ 1)
          = ENNReal.ofReal (A * ((2 * A * B)⁻¹ * r ^ 1)) :=
            (ENNReal.ofReal_mul hA.le).symm
        _ ≤ ENNReal.ofReal (x + r / B - (x - r / B)) := ENNReal.ofReal_le_ofReal hreal
        _ = volume s := Real.volume_Ioo.symm
        _ ≤ ENNReal.ofReal A * (μH[(1 : ℕ)] : Measure ℂ) (γ '' s) := hlower_img s
        _ ≤ ENNReal.ofReal A * (μH[(1 : ℕ)] : Measure ℂ) (Set.range γ ∩ Metric.ball (γ x) r) := by
            gcongr
    calc ENNReal.ofReal ((2 * A * B)⁻¹ * r ^ 1)
        = (ENNReal.ofReal A)⁻¹ * (ENNReal.ofReal A * ENNReal.ofReal ((2 * A * B)⁻¹ * r ^ 1)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hA_ne0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal A)⁻¹ *
            (ENNReal.ofReal A *
              (μH[(1 : ℕ)] : Measure ℂ) (Set.range γ ∩ Metric.ball (γ x) r)) := by
          gcongr
      _ = (μH[(1 : ℕ)] : Measure ℂ) (Set.range γ ∩ Metric.ball (γ x) r) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hA_ne0 ENNReal.ofReal_ne_top, one_mul]
  · rintro _ ⟨x, rfl⟩ r hr _
    let s := Set.Ioo (x - A * r) (x + A * r)
    have hsub : Set.range γ ∩ Metric.ball (γ x) r ⊆ γ '' s := by
      rintro _ ⟨⟨t, rfl⟩, ht⟩
      rw [Metric.mem_ball, dist_eq_norm] at ht
      have h1 : A⁻¹ * |t - x| < r := (hγ t x).1.trans_lt ht
      have habs : |t - x| < A * r := (inv_mul_lt_iff₀ hA).mp h1
      have hpair := abs_sub_lt_iff.mp habs
      exact ⟨t, ⟨by linarith [hpair.2], by linarith [hpair.1]⟩, rfl⟩
    have hup := hlip.hausdorffMeasure_image_le zero_le_one s
    rw [ENNReal.rpow_one, hausdorffMeasure_real, Real.volume_Ioo, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal B hB.le] at hup
    calc (μH[(1 : ℕ)] : Measure ℂ) (Set.range γ ∩ Metric.ball (γ x) r)
        ≤ (μH[(1 : ℕ)] : Measure ℂ) (γ '' s) := measure_mono hsub
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal (x + A * r - (x - A * r)) := by
          simpa only [Nat.cast_one] using hup
      _ = ENNReal.ofReal (B * (x + A * r - (x - A * r))) := (ENNReal.ofReal_mul hB.le).symm
      _ = ENNReal.ofReal (2 * A * B * r ^ 1) := by ring_nf

/-- Every Lipschitz graph $\{t + i \varphi(t) : t \in \mathbb{R}\} \subseteq \mathbb{C}$ with
Lipschitz constant $L \ge 0$ is an Ahlfors–David $1$-regular planar set with constant
$2(1 + L)$. -/
theorem isAhlforsDavidOneRegularSet_lipschitzGraph {L : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L φ) :
    IsAhlforsDavidOneRegularSet (2 * (1 + (L : ℝ)))
      (Set.range (fun t : ℝ ↦ (t : ℂ) + Complex.I * (φ t : ℂ))) := by
  have h1L : 0 < 1 + (L : ℝ) := by positivity
  have hconst : 2 * (1 + (L : ℝ)) = 2 * 1 * (1 + (L : ℝ)) := by ring
  rw [hconst]
  refine isAhlforsDavidOneRegularSet_of_biLipschitz zero_lt_one h1L fun s t ↦ ?_
  have hdiff : ((s : ℂ) + Complex.I * (φ s : ℂ)) - ((t : ℂ) + Complex.I * (φ t : ℂ)) =
      ((s - t : ℝ) : ℂ) + Complex.I * ((φ s - φ t : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hdiff, inv_one, one_mul]
  refine ⟨?_, ?_⟩
  · have hre : (((s - t : ℝ) : ℂ) + Complex.I * ((φ s - φ t : ℝ) : ℂ)).re = s - t := by simp
    calc |s - t|
        = |(((s - t : ℝ) : ℂ) + Complex.I * ((φ s - φ t : ℝ) : ℂ)).re| := by rw [hre]
      _ ≤ ‖((s - t : ℝ) : ℂ) + Complex.I * ((φ s - φ t : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
  · have hφst : |φ s - φ t| ≤ (L : ℝ) * |s - t| := by
      simpa only [Real.dist_eq] using hφ.dist_le_mul s t
    calc ‖((s - t : ℝ) : ℂ) + Complex.I * ((φ s - φ t : ℝ) : ℂ)‖
        ≤ ‖((s - t : ℝ) : ℂ)‖ + ‖Complex.I * ((φ s - φ t : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = |s - t| + |φ s - φ t| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ |s - t| + (L : ℝ) * |s - t| := by gcongr
      _ = (1 + (L : ℝ)) * |s - t| := by ring

/-- A parameterization $\gamma : \mathbb{R} \to \mathbb{C}$ is an *$L$-chord-arc curve
parameterization* if $L \ge 1$, $L^{-1} |s - t| \le \|\gamma(s) - \gamma(t)\| \le L |s - t|$ for all
$s, t \in \mathbb{R}$, and $\|\gamma'(t)\| = 1$ for Lebesgue almost every $t \in \mathbb{R}$. -/
def IsChordArcCurveParam (L : ℝ) (γ : ℝ → ℂ) : Prop :=
  1 ≤ L ∧ (∀ s t : ℝ, L⁻¹ * |s - t| ≤ ‖γ s - γ t‖ ∧ ‖γ s - γ t‖ ≤ L * |s - t|) ∧
    ∀ᵐ t : ℝ, ‖deriv γ t‖ = 1

/-- Explicit propositional formula for `Complex.IsChordArcCurveParam`. -/
theorem isChordArcCurveParam_def (L : ℝ) (γ : ℝ → ℂ) :
    IsChordArcCurveParam L γ =
      (1 ≤ L ∧ (∀ s t : ℝ, L⁻¹ * |s - t| ≤ ‖γ s - γ t‖ ∧ ‖γ s - γ t‖ ≤ L * |s - t|) ∧
        ∀ᵐ t : ℝ, ‖deriv γ t‖ = 1) := rfl

/-- Definitional characterization of `Complex.IsChordArcCurveParam`. -/
@[simp, grind =]
theorem isChordArcCurveParam_iff {L : ℝ} {γ : ℝ → ℂ} :
    IsChordArcCurveParam L γ ↔
      1 ≤ L ∧ (∀ s t : ℝ, L⁻¹ * |s - t| ≤ ‖γ s - γ t‖ ∧ ‖γ s - γ t‖ ≤ L * |s - t|) ∧
        ∀ᵐ t : ℝ, ‖deriv γ t‖ = 1 := Iff.rfl

/-- Positive non-vacuity witness: the real axis embedding $t \mapsto (t : \mathbb{C})$ is a
$1$-chord-arc curve parameterization. -/
theorem isChordArcCurveParam_ofReal :
    IsChordArcCurveParam 1 (fun t : ℝ ↦ (t : ℂ)) := by
  refine ⟨le_rfl, fun s t ↦ ?_, Filter.Eventually.of_forall fun t ↦ ?_⟩
  · simp only [inv_one, one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact ⟨le_rfl, le_rfl⟩
  · have hd : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hev : (fun h : ℝ ↦ h⁻¹ • (((t + h : ℝ) : ℂ) - (t : ℂ))) =ᶠ[𝓝[≠] (0 : ℝ)]
          fun _ ↦ (1 : ℂ) := by
        filter_upwards [self_mem_nhdsWithin] with h hh
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hh
        rw [Complex.ofReal_add, add_sub_cancel_left, Complex.real_smul, ← Complex.ofReal_mul,
          inv_mul_cancel₀ hh, Complex.ofReal_one]
      exact tendsto_const_nhds.congr' hev.symm
    rw [hd.deriv, norm_one]

/-- Negative non-tautology witness: a constant map $t \mapsto c$ is never a chord-arc curve
parameterization. -/
theorem not_isChordArcCurveParam_const (L : ℝ) (c : ℂ) :
    ¬ IsChordArcCurveParam L (fun _ : ℝ ↦ c) := by
  rintro ⟨hL1, hlip, _⟩
  have h := (hlip 1 0).1
  rw [sub_zero, abs_one, mul_one, sub_self, norm_zero] at h
  have hpos : 0 < L⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hL1)
  linarith

/-- The image of every $L$-chord-arc curve parameterization $\gamma : \mathbb{R} \to \mathbb{C}$ is
an Ahlfors–David $1$-regular planar set with constant $2 L^2$. -/
theorem isAhlforsDavidOneRegularSet_of_isChordArcCurveParam {L : ℝ} {γ : ℝ → ℂ}
    (hγ : IsChordArcCurveParam L γ) :
    IsAhlforsDavidOneRegularSet (2 * L ^ 2) (Set.range γ) := by
  have hL : 0 < L := zero_lt_one.trans_le hγ.1
  have hconst : 2 * L ^ 2 = 2 * L * L := by ring
  rw [hconst]
  exact isAhlforsDavidOneRegularSet_of_biLipschitz hL hL hγ.2.1

/-! ### Off-curve Cauchy integral, holomorphicity, and decay at infinity -/

/-- Off-curve Cauchy integral
$\mathcal{C}_\Gamma f(z) = \frac{1}{2\pi i} \int_\Gamma \frac{f(\zeta)}{\zeta - z} \,
d\mathcal{H}^1(\zeta)$ for $\Gamma \subseteq \mathbb{C}$, $f : \mathbb{C} \to \mathbb{C}$, and
$z \in \mathbb{C}$. -/
noncomputable def offCurveCauchyIntegral (Γ : Set ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * ∫ ζ, f ζ / (ζ - z) ∂curveArcLengthMeasure Γ

/-- Pointwise evaluation formula for `Complex.offCurveCauchyIntegral`. -/
@[simp, grind =]
theorem offCurveCauchyIntegral_apply (Γ : Set ℂ) (f : ℂ → ℂ) (z : ℂ) :
    offCurveCauchyIntegral Γ f z =
      (2 * Real.pi * Complex.I)⁻¹ * ∫ ζ, f ζ / (ζ - z) ∂curveArcLengthMeasure Γ := rfl

/-- Explicit function-level formula for `Complex.offCurveCauchyIntegral`. -/
theorem offCurveCauchyIntegral_def (Γ : Set ℂ) (f : ℂ → ℂ) :
    offCurveCauchyIntegral Γ f =
      fun z ↦ (2 * Real.pi * Complex.I)⁻¹ * ∫ ζ, f ζ / (ζ - z) ∂curveArcLengthMeasure Γ := rfl

/-- The off-curve Cauchy integral of the zero density vanishes identically. -/
theorem offCurveCauchyIntegral_zero (Γ : Set ℂ) (z : ℂ) :
    offCurveCauchyIntegral Γ 0 z = 0 := by
  simp

/-- Off-curve modulus decay bound: if $\Gamma \subseteq \mathbb{C}$ is Borel measurable,
$f \in L^1(\sigma_\Gamma)$, and $\|\zeta - z\| \ge d > 0$ for all $\zeta \in \Gamma$, then
$\|\mathcal{C}_\Gamma f(z)\| \le (2\pi d)^{-1} \int_\Gamma \|f(\zeta)\| \,
d\mathcal{H}^1(\zeta)$. -/
theorem norm_offCurveCauchyIntegral_le_of_dist_ge {Γ : Set ℂ} (hΓ : MeasurableSet Γ)
    {f : ℂ → ℂ} (hf : Integrable f (curveArcLengthMeasure Γ)) {z : ℂ} {d : ℝ} (hd : 0 < d)
    (hdist : ∀ ζ ∈ Γ, d ≤ ‖ζ - z‖) :
    ‖offCurveCauchyIntegral Γ f z‖ ≤
      (2 * Real.pi * d)⁻¹ * ∫ ζ, ‖f ζ‖ ∂curveArcLengthMeasure Γ := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hae : ∀ᵐ ζ ∂curveArcLengthMeasure Γ, ‖f ζ / (ζ - z)‖ ≤ d⁻¹ * ‖f ζ‖ := by
    rw [curveArcLengthMeasure_def, ae_restrict_iff' hΓ]
    refine Filter.Eventually.of_forall fun ζ hζ ↦ ?_
    rw [norm_div, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hd (hdist ζ hζ)) (norm_nonneg _)
  have hint_norm : Integrable (fun ζ ↦ d⁻¹ * ‖f ζ‖) (curveArcLengthMeasure Γ) :=
    hf.norm.const_mul d⁻¹
  calc ‖offCurveCauchyIntegral Γ f z‖
      = (2 * Real.pi)⁻¹ * ‖∫ ζ, f ζ / (ζ - z) ∂curveArcLengthMeasure Γ‖ := by
        rw [offCurveCauchyIntegral_apply, norm_mul, norm_inv, norm_mul,
          Complex.norm_I, mul_one, norm_mul, Complex.norm_ofNat,
          Complex.norm_of_nonneg Real.pi_pos.le]
    _ ≤ (2 * Real.pi)⁻¹ * ∫ ζ, ‖f ζ / (ζ - z)‖ ∂curveArcLengthMeasure Γ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr h2pi.le)
    _ ≤ (2 * Real.pi)⁻¹ * ∫ ζ, d⁻¹ * ‖f ζ‖ ∂curveArcLengthMeasure Γ := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h2pi.le)
        by_cases hiz : Integrable (fun ζ ↦ ‖f ζ / (ζ - z)‖) (curveArcLengthMeasure Γ)
        · exact integral_mono_ae hiz hint_norm hae
        · rw [integral_undef hiz]
          exact integral_nonneg fun _ ↦ mul_nonneg (inv_nonneg.mpr hd.le) (norm_nonneg _)
    _ = (2 * Real.pi * d)⁻¹ * ∫ ζ, ‖f ζ‖ ∂curveArcLengthMeasure Γ := by
        rw [integral_const_mul, ← mul_assoc, ← mul_inv]

/-- Complex differentiation under the integral sign for the off-curve Cauchy integral: if
$\Gamma \subseteq \mathbb{C}$ is closed, $f \in L^1(\sigma_\Gamma)$, and $z_0 \notin \Gamma$, then
$\mathcal{C}_\Gamma f$ has complex derivative
$\frac{1}{2\pi i} \int_\Gamma \frac{f(\zeta)}{(\zeta - z_0)^2} \, d\mathcal{H}^1(\zeta)$ at
$z_0$. -/
theorem hasDerivAt_offCurveCauchyIntegral_of_isClosed {Γ : Set ℂ} (hΓ : IsClosed Γ)
    {f : ℂ → ℂ} (hf : Integrable f (curveArcLengthMeasure Γ)) {z₀ : ℂ} (hz₀ : z₀ ∉ Γ) :
    HasDerivAt (offCurveCauchyIntegral Γ f)
      ((2 * Real.pi * Complex.I)⁻¹ *
        ∫ ζ, f ζ / (ζ - z₀) ^ 2 ∂curveArcLengthMeasure Γ) z₀ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΓ.isOpen_compl z₀ hz₀
  let δ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hdist : ∀ z ∈ Metric.ball z₀ δ, ∀ ζ ∈ Γ, δ ≤ ‖ζ - z‖ := by
    intro z hz ζ hζ
    have hnot : ζ ∉ Metric.ball z₀ r := fun hm ↦ hball hm hζ
    rw [Metric.mem_ball, not_lt, dist_eq_norm] at hnot
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have htri : ‖ζ - z₀‖ ≤ ‖ζ - z‖ + ‖z - z₀‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (ζ - z) (z - z₀)
    have hδ_def : δ = r / 2 := rfl
    linarith
  let μ := curveArcLengthMeasure Γ
  have hae_Γ : ∀ᵐ ζ ∂μ, ζ ∈ Γ := self_mem_ae_restrict hΓ.measurableSet
  have hmeas_div : ∀ z : ℂ, AEStronglyMeasurable (fun ζ ↦ f ζ / (ζ - z)) μ := fun z ↦ by
    have hinv_m : Measurable (fun ζ : ℂ ↦ (ζ - z)⁻¹) :=
      (measurable_id.sub measurable_const).inv
    have hprod := hf.aestronglyMeasurable.mul hinv_m.aestronglyMeasurable
    exact hprod.congr (Filter.Eventually.of_forall fun ζ ↦ (div_eq_mul_inv (f ζ) (ζ - z)).symm)
  have hmeas_F : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (fun ζ ↦ f ζ / (ζ - z)) μ :=
    Filter.Eventually.of_forall hmeas_div
  have hint_F0 : Integrable (fun ζ ↦ f ζ / (ζ - z₀)) μ := by
    refine (hf.norm.const_mul δ⁻¹).mono' (hmeas_div z₀) ?_
    filter_upwards [hae_Γ] with ζ hζ
    rw [norm_div, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ hδ (hdist z₀ (Metric.mem_ball_self hδ) ζ hζ)) (norm_nonneg _)
  have hmeas_F' : AEStronglyMeasurable (fun ζ ↦ f ζ / (ζ - z₀) ^ 2) μ := by
    have hinv_m : Measurable (fun ζ : ℂ ↦ ((ζ - z₀) ^ 2)⁻¹) :=
      ((measurable_id.sub measurable_const).pow_const 2).inv
    have hprod := hf.aestronglyMeasurable.mul hinv_m.aestronglyMeasurable
    exact hprod.congr (Filter.Eventually.of_forall fun ζ ↦
      (div_eq_mul_inv (f ζ) ((ζ - z₀) ^ 2)).symm)
  have hbound : ∀ᵐ ζ ∂μ, ∀ z ∈ Metric.ball z₀ δ,
      ‖f ζ / (ζ - z) ^ 2‖ ≤ (δ ^ 2)⁻¹ * ‖f ζ‖ := by
    filter_upwards [hae_Γ] with ζ hζ z hz
    rw [norm_div, norm_pow, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le (hdist z hz ζ hζ) 2))
      (norm_nonneg _)
  have hderiv : ∀ᵐ ζ ∂μ, ∀ z ∈ Metric.ball z₀ δ,
      HasDerivAt (fun w ↦ f ζ / (ζ - w)) (f ζ / (ζ - z) ^ 2) z := by
    filter_upwards [hae_Γ] with ζ hζ z hz
    have hne : ζ - z ≠ 0 := by
      intro heq
      have h0 : ‖ζ - z‖ = 0 := by rw [heq, norm_zero]
      linarith [hdist z hz ζ hζ]
    simpa only [div_eq_mul_inv, Pi.inv_apply, id_eq, neg_neg, one_mul] using
      (((hasDerivAt_id z).const_sub ζ).inv hne).const_mul (f ζ)
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ hδ) hmeas_F hint_F0 hmeas_F' hbound
    (hf.norm.const_mul (δ ^ 2)⁻¹) hderiv).2
  exact hparam.const_mul (2 * Real.pi * Complex.I)⁻¹

/-- For every closed set $\Gamma \subseteq \mathbb{C}$ and $f \in L^1(\sigma_\Gamma)$, the
off-curve Cauchy integral $\mathcal{C}_\Gamma f$ is complex differentiable on
$\mathbb{C} \setminus \Gamma$. -/
theorem differentiableOn_offCurveCauchyIntegral_compl {Γ : Set ℂ} (hΓ : IsClosed Γ)
    {f : ℂ → ℂ} (hf : Integrable f (curveArcLengthMeasure Γ)) :
    DifferentiableOn ℂ (offCurveCauchyIntegral Γ f) Γᶜ :=
  fun _ hz ↦ (hasDerivAt_offCurveCauchyIntegral_of_isClosed hΓ hf hz).differentiableAt
    |>.differentiableWithinAt

/-- Decay at infinity: if $\Gamma \subseteq \mathbb{C}$ is bounded and Borel measurable and
$f \in L^1(\sigma_\Gamma)$, then $\lim_{z \to \infty} \mathcal{C}_\Gamma f(z) = 0$ along
`Filter.cocompact ℂ`. -/
theorem tendsto_offCurveCauchyIntegral_cocompact {Γ : Set ℂ} (hΓ_meas : MeasurableSet Γ)
    (hΓ_bdd : Bornology.IsBounded Γ) {f : ℂ → ℂ}
    (hf : Integrable f (curveArcLengthMeasure Γ)) :
    Tendsto (offCurveCauchyIntegral Γ f) (cocompact ℂ) (𝓝 0) := by
  rcases hΓ_bdd.subset_closedBall 0 with ⟨R, hR⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M := ∫ ζ, ‖f ζ‖ ∂curveArcLengthMeasure Γ
  have hM0 : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  let d := max 1 ((M + 1) / (Real.pi * ε))
  have hd_pos : 0 < d := lt_max_of_lt_left zero_lt_one
  refine Filter.mem_of_superset
    ((isCompact_closedBall (0 : ℂ) (max R 0 + d)).compl_mem_cocompact) ?_
  intro z hz
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
  have hdist : ∀ ζ ∈ Γ, d ≤ ‖ζ - z‖ := by
    intro ζ hζ
    have hζR : ‖ζ‖ ≤ max R 0 := by
      have h1 := Metric.mem_closedBall.mp (hR hζ)
      rw [dist_zero_right] at h1
      exact h1.trans (le_max_left R 0)
    have htri : ‖z‖ ≤ ‖ζ - z‖ + ‖ζ‖ := by
      calc ‖z‖ = ‖ζ - (ζ - z)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖ζ‖ + ‖ζ - z‖ := norm_sub_le ζ (ζ - z)
        _ = ‖ζ - z‖ + ‖ζ‖ := add_comm _ _
    linarith
  simp only [Set.mem_ofPred_eq, dist_zero_right]
  have hbound := norm_offCurveCauchyIntegral_le_of_dist_ge hΓ_meas hf hd_pos hdist
  have hpi_d : 0 < 2 * Real.pi * d := by positivity
  have hd_ge : (M + 1) / (Real.pi * ε) ≤ d := le_max_right _ _
  have hlt : (2 * Real.pi * d)⁻¹ * M < ε := by
    rw [inv_mul_eq_div, div_lt_iff₀ hpi_d]
    have h1 : M + 1 ≤ d * (Real.pi * ε) := (div_le_iff₀ (by positivity)).mp hd_ge
    nlinarith [Real.pi_pos, hε, hM0]
  exact hbound.trans_lt hlt

end Complex

end
