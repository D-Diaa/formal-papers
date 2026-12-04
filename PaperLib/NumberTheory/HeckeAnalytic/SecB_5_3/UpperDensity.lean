module

public import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Vertical Strips, Upper Lebesgue Density, and Strong Recurrence

This module defines vertical strips in $\mathbb{C}$, upper and lower Lebesgue density on
$\mathbb{R}$ (valued in $\mathbb{R}_{\ge 0}^\infty$), and strong recurrence of complex functions
along vertical translations $s \mapsto s + it$ on compact subsets of a vertical strip.

## Main declarations

- `TauCeti.LFunctions.verticalStrip`: the vertical strip $\mathrm{Re}^{-1}(I) \subseteq \mathbb{C}$
  over an interval or arbitrary real set $I \subseteq \mathbb{R}$, together with open, convex,
  preconnected, and vertical-translation invariance lemmas and agreement with
  `Complex.HadamardThreeLines.verticalStrip` and `Complex.HadamardThreeLines.verticalClosedStrip`.
- `TauCeti.LFunctions.upperDensity`, `TauCeti.LFunctions.lowerDensity`: upper and lower Lebesgue
  density $\limsup_{T \to \infty} \mathrm{vol}([-T, T] \cap X) / (2T)$ and
  $\liminf_{T \to \infty} \mathrm{vol}([-T, T] \cap X) / (2T)$ in $\mathbb{R}_{\ge 0}^\infty$,
  with unit upper bounds, monotonicity, symmetry under negation and translation, vanishing on
  bounded sets, `toReal` conversion, and interval-integral lower bounds on $[0, \infty)$ and
  $(-\infty, 0]$ tailored to Weyl equidistribution arguments.
- `TauCeti.LFunctions.recurrenceSet`: the set of vertical shifts $t \in \mathbb{R}$ for which
  $\|f(s + it) - f(s)\| < \varepsilon$ for all $s \in K$, together with compactness-driven
  openness, measurability, and supremum characterizations.
- `TauCeti.LFunctions.IsStronglyRecurrentOn`, `TauCeti.LFunctions.IsPosStronglyRecurrentOn`,
  `TauCeti.LFunctions.IsNegStronglyRecurrentOn`: positive upper density of recurrence sets on
  $\mathbb{R}$, $[0, \infty)$, and $(-\infty, 0]$ respectively.
-/

public section
open scoped Pointwise

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti.LFunctions

/-! ### Vertical strips -/

/-- The vertical strip in $\mathbb{C}$ consisting of all complex numbers whose real part lies
in `I`. -/
def verticalStrip (I : Set ℝ) : Set ℂ :=
  Complex.re ⁻¹' I

/-- Definitional equality for `verticalStrip`. -/
theorem verticalStrip_def (I : Set ℝ) : verticalStrip I = Complex.re ⁻¹' I := by
  rfl

/-- Membership in a vertical strip is determined by the real part. -/
@[simp]
theorem mem_verticalStrip_iff {I : Set ℝ} {s : ℂ} : s ∈ verticalStrip I ↔ s.re ∈ I :=
  Iff.rfl

/-- On an open interval `Set.Ioo a b`, `verticalStrip` agrees with
`Complex.HadamardThreeLines.verticalStrip`. -/
theorem verticalStrip_Ioo (a b : ℝ) :
    verticalStrip (Set.Ioo a b) = Complex.HadamardThreeLines.verticalStrip a b := by
  rfl

/-- On a closed interval `Set.Icc a b`, `verticalStrip` agrees with
`Complex.HadamardThreeLines.verticalClosedStrip`. -/
theorem verticalStrip_Icc (a b : ℝ) :
    verticalStrip (Set.Icc a b) = Complex.HadamardThreeLines.verticalClosedStrip a b := by
  rfl

/-- A vertical strip over an open set of real numbers is open in $\mathbb{C}$. -/
theorem isOpen_verticalStrip {I : Set ℝ} (hI : IsOpen I) : IsOpen (verticalStrip I) :=
  hI.preimage Complex.continuous_re

/-- A vertical strip over a convex set of real numbers is convex in $\mathbb{C}$. -/
theorem convex_verticalStrip {I : Set ℝ} (hI : Convex ℝ I) : Convex ℝ (verticalStrip I) :=
  hI.linear_preimage Complex.reCLM.toLinearMap

/-- A vertical strip over a convex set of real numbers is preconnected in $\mathbb{C}$. -/
theorem isPreconnected_verticalStrip {I : Set ℝ} (hI : Convex ℝ I) :
    IsPreconnected (verticalStrip I) :=
  (convex_verticalStrip hI).isPreconnected

/-- Vertical strips are invariant under purely imaginary translations. -/
theorem add_I_mul_real_mem_verticalStrip_iff {I : Set ℝ} {s : ℂ} {t : ℝ} :
    s + Complex.I * (t : ℂ) ∈ verticalStrip I ↔ s ∈ verticalStrip I := by
  simp [verticalStrip_def]

/-! ### Upper and lower Lebesgue density -/

/-- The upper Lebesgue density of `X : Set ℝ`, defined in $\mathbb{R}_{\ge 0}^\infty$ as
$\limsup_{T \to \infty} \mathrm{vol}([-T, T] \cap X) / (2T)$. -/
noncomputable def upperDensity (X : Set ℝ) : ℝ≥0∞ :=
  Filter.limsup
    (fun T : ℝ ↦ MeasureTheory.volume (Set.Icc (-T) T ∩ X) / ENNReal.ofReal (2 * T))
    Filter.atTop

/-- The lower Lebesgue density of `X : Set ℝ`, defined in $\mathbb{R}_{\ge 0}^\infty$ as
$\liminf_{T \to \infty} \mathrm{vol}([-T, T] \cap X) / (2T)$. -/
noncomputable def lowerDensity (X : Set ℝ) : ℝ≥0∞ :=
  Filter.liminf
    (fun T : ℝ ↦ MeasureTheory.volume (Set.Icc (-T) T ∩ X) / ENNReal.ofReal (2 * T))
    Filter.atTop

/-- Definitional equality for `upperDensity`. -/
theorem upperDensity_def (X : Set ℝ) :
    upperDensity X = Filter.limsup
      (fun T : ℝ ↦ MeasureTheory.volume (Set.Icc (-T) T ∩ X) / ENNReal.ofReal (2 * T))
      Filter.atTop := by
  rfl

/-- Definitional equality for `lowerDensity`. -/
theorem lowerDensity_def (X : Set ℝ) :
    lowerDensity X = Filter.liminf
      (fun T : ℝ ↦ MeasureTheory.volume (Set.Icc (-T) T ∩ X) / ENNReal.ofReal (2 * T))
      Filter.atTop := by
  rfl

private lemma densityRatio_le_one (X : Set ℝ) {T : ℝ} (hT : 0 < T) :
    volume (Icc (-T) T ∩ X) / ENNReal.ofReal (2 * T) ≤ 1 := by
  have h2T : ENNReal.ofReal (2 * T) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  rw [ENNReal.div_le_iff_le_mul (Or.inl h2T) (Or.inl ENNReal.ofReal_ne_top), one_mul]
  calc
    volume (Icc (-T) T ∩ X) ≤ volume (Icc (-T) T) := measure_mono inter_subset_left
    _ = ENNReal.ofReal (2 * T) := by
      rw [Real.volume_Icc]
      ring_nf

private lemma eventually_densityRatio_le_one (X : Set ℝ) :
    ∀ᶠ T : ℝ in atTop, volume (Icc (-T) T ∩ X) / ENNReal.ofReal (2 * T) ≤ 1 :=
  (eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦ densityRatio_le_one X hT

/-- The lower Lebesgue density of any set is at most its upper Lebesgue density. -/
theorem lowerDensity_le_upperDensity (X : Set ℝ) : lowerDensity X ≤ upperDensity X :=
  Filter.liminf_le_limsup

/-- The upper Lebesgue density of any set is at most `1`. -/
theorem upperDensity_le_one (X : Set ℝ) : upperDensity X ≤ 1 :=
  Filter.limsup_le_of_le (by isBoundedDefault) (eventually_densityRatio_le_one X)

/-- The upper Lebesgue density of any set is finite. -/
theorem upperDensity_ne_top (X : Set ℝ) : upperDensity X ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (upperDensity_le_one X)

/-- The lower Lebesgue density of any set is at most `1`. -/
theorem lowerDensity_le_one (X : Set ℝ) : lowerDensity X ≤ 1 :=
  (lowerDensity_le_upperDensity X).trans (upperDensity_le_one X)

/-- The lower Lebesgue density of any set is finite. -/
theorem lowerDensity_ne_top (X : Set ℝ) : lowerDensity X ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (lowerDensity_le_one X)

/-- Upper Lebesgue density is monotone with respect to set inclusion. -/
theorem upperDensity_mono {X Y : Set ℝ} (h : X ⊆ Y) : upperDensity X ≤ upperDensity Y :=
  Filter.limsup_le_limsup
    (Eventually.of_forall fun _ ↦
      ENNReal.div_le_div_right (measure_mono (inter_subset_inter_right _ h)) _)

/-- Lower Lebesgue density is monotone with respect to set inclusion. -/
theorem lowerDensity_mono {X Y : Set ℝ} (h : X ⊆ Y) : lowerDensity X ≤ lowerDensity Y :=
  Filter.liminf_le_liminf
    (Eventually.of_forall fun _ ↦
      ENNReal.div_le_div_right (measure_mono (inter_subset_inter_right _ h)) _)

/-- The empty set has upper Lebesgue density `0`. -/
@[simp]
theorem upperDensity_empty : upperDensity ∅ = 0 := by
  simp [upperDensity_def]

private lemma tendsto_densityRatio_univ :
    Tendsto (fun T : ℝ ↦ volume (Icc (-T) T ∩ univ) / ENNReal.ofReal (2 * T)) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have h2T : ENNReal.ofReal (2 * T) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  rw [inter_univ, Real.volume_Icc, show T - -T = 2 * T by ring,
    ENNReal.div_self h2T ENNReal.ofReal_ne_top]

/-- The whole real line has upper Lebesgue density `1`. -/
@[simp]
theorem upperDensity_univ : upperDensity Set.univ = 1 :=
  tendsto_densityRatio_univ.limsup_eq

/-- The whole real line has lower Lebesgue density `1`. -/
@[simp]
theorem lowerDensity_univ : lowerDensity Set.univ = 1 :=
  tendsto_densityRatio_univ.liminf_eq

/-- Every bounded subset of $\mathbb{R}$ has upper Lebesgue density `0`. -/
theorem upperDensity_eq_zero_of_isBounded {X : Set ℝ} (hX : Bornology.IsBounded X) :
    upperDensity X = 0 := by
  obtain ⟨R, hR⟩ := hX.subset_closedBall 0
  have hvol_fin : volume X ≠ ⊤ := by
    have hsub : X ⊆ Icc (-R) R := by
      intro x hx
      have hx' : |x| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hx
      exact abs_le.mp hx'
    exact ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono hsub)
  have h0 : Tendsto (fun T : ℝ ↦ volume X / ENNReal.ofReal (2 * T)) atTop (𝓝 0) := by
    have hreal : Tendsto (fun T : ℝ ↦ (volume X).toReal / (2 * T)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop zero_lt_two)
    simpa only [ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0 |>.comp hreal).congr'
        (by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
          rw [Function.comp_apply, ENNReal.ofReal_div_of_pos (by linarith),
            ENNReal.ofReal_toReal hvol_fin])
  have hle : upperDensity X ≤ 0 := by
    calc
      upperDensity X ≤ Filter.limsup (fun T : ℝ ↦ volume X / ENNReal.ofReal (2 * T)) atTop :=
        Filter.limsup_le_limsup
          (Eventually.of_forall fun _ ↦
            ENNReal.div_le_div_right (measure_mono inter_subset_right) _)
      _ = 0 := h0.limsup_eq
  exact le_antisymm hle (zero_le (a := upperDensity X))

/-- A set of positive upper Lebesgue density is unbounded. -/
theorem not_isBounded_of_pos_upperDensity {X : Set ℝ} (hX : 0 < upperDensity X) :
    ¬ Bornology.IsBounded X := fun hb ↦
  (ne_of_gt hX) (upperDensity_eq_zero_of_isBounded hb)

/-- If `Set.Ici 0 ∩ X` has positive upper Lebesgue density, then `X` contains arbitrarily large
elements. -/
theorem exists_gt_of_pos_upperDensity_inter_Ici {X : Set ℝ}
    (hX : 0 < upperDensity (Set.Ici 0 ∩ X)) (M : ℝ) : ∃ t ∈ X, M < t := by
  by_contra h
  push Not at h
  have hsub : Set.Ici 0 ∩ X ⊆ Icc 0 (max 0 M) := fun x hx ↦
    ⟨hx.1, (h x hx.2).trans (le_max_right 0 M)⟩
  exact not_isBounded_of_pos_upperDensity hX (Metric.isBounded_Icc 0 (max 0 M) |>.subset hsub)

/-- If `Set.Iic 0 ∩ X` has positive upper Lebesgue density, then `X` contains arbitrarily negative
elements. -/
theorem exists_lt_of_pos_upperDensity_inter_Iic {X : Set ℝ}
    (hX : 0 < upperDensity (Set.Iic 0 ∩ X)) (M : ℝ) : ∃ t ∈ X, t < M := by
  by_contra h
  push Not at h
  have hsub : Set.Iic 0 ∩ X ⊆ Icc (min 0 M) 0 := fun x hx ↦
    ⟨(min_le_right 0 M).trans (h x hx.2), hx.1⟩
  exact not_isBounded_of_pos_upperDensity hX (Metric.isBounded_Icc (min 0 M) 0 |>.subset hsub)

private lemma volume_Icc_inter_neg (X : Set ℝ) (T : ℝ) :
    volume (Icc (-T) T ∩ -X) = volume (Icc (-T) T ∩ X) := by
  have hset : Icc (-T) T ∩ -X = -(Icc (-T) T ∩ X) := by
    ext x
    simp only [mem_inter_iff, Set.mem_neg, mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hx⟩
      exact ⟨⟨by linarith, by linarith⟩, hx⟩
    · rintro ⟨⟨h1, h2⟩, hx⟩
      exact ⟨⟨by linarith, by linarith⟩, hx⟩
  rw [hset, Measure.measure_neg]

/-- Upper Lebesgue density is invariant under negation. -/
theorem upperDensity_neg (X : Set ℝ) : upperDensity (-X) = upperDensity X := by
  simp only [upperDensity_def, volume_Icc_inter_neg]

/-- Lower Lebesgue density is invariant under negation. -/
theorem lowerDensity_neg (X : Set ℝ) : lowerDensity (-X) = lowerDensity X := by
  simp only [lowerDensity_def, volume_Icc_inter_neg]

private lemma upperDensity_image_add_le (X : Set ℝ) (a : ℝ) :
    upperDensity ((· + a) '' X) ≤ upperDensity X := by
  have hvol : ∀ T : ℝ,
      volume (Icc (-T) T ∩ (· + a) '' X) ≤ volume (Icc (-(T + |a|)) (T + |a|) ∩ X) := by
    intro T
    have hpre :
        Icc (-T) T ∩ (· + a) '' X = (· + a) '' (Icc (-T - a) (T - a) ∩ X) := by
      ext y
      constructor
      · rintro ⟨hy, x, hx, rfl⟩
        exact ⟨x, ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, hx⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxX⟩, rfl⟩
        exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, x, hxX, rfl⟩
    rw [hpre, Set.image_add_right, measure_preimage_add_right]
    refine measure_mono (inter_subset_inter_left X fun x hx ↦ ?_)
    have ha : -|a| ≤ a ∧ a ≤ |a| := ⟨neg_abs_le a, le_abs_self a⟩
    exact ⟨by linarith [hx.1, ha.2], by linarith [hx.2, ha.1]⟩
  let d : ℝ → ℝ≥0∞ :=
    fun T ↦ volume (Icc (-T) T ∩ X) / ENNReal.ofReal (2 * T)
  let u : ℝ → ℝ≥0∞ := fun T ↦ d (T + |a|)
  let v : ℝ → ℝ≥0∞ :=
    fun T ↦ ENNReal.ofReal (2 * (T + |a|)) / ENNReal.ofReal (2 * T)
  have hshift_le : Filter.limsup u atTop ≤ upperDensity X := by
    rw [upperDensity_def]
    exact (tendsto_atTop_add_const_right atTop |a| tendsto_id).limsup_comp_le_limsup (u := d)
  have hu_ne_top : Filter.limsup u atTop ≠ ⊤ :=
    ne_top_of_le_ne_top (upperDensity_ne_top X) hshift_le
  have hratio : Tendsto v atTop (𝓝 1) := by
    have hreal : Tendsto (fun T : ℝ ↦ (2 * (T + |a|)) / (2 * T)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun T : ℝ ↦ 1 + |a| * T⁻¹) atTop (𝓝 (1 + |a| * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
      rw [mul_zero, add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have hTne : T ≠ 0 := hT.ne'
      field_simp
    simpa only [ENNReal.ofReal_one] using
      (ENNReal.continuous_ofReal.tendsto 1 |>.comp hreal).congr'
        (by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
          exact ENNReal.ofReal_div_of_pos (by linarith))
  have hv_lim : Filter.limsup v atTop = 1 := hratio.limsup_eq
  have hmul :
      Filter.limsup
          (fun T : ℝ ↦ volume (Icc (-(T + |a|)) (T + |a|) ∩ X) / ENNReal.ofReal (2 * T))
          atTop ≤ upperDensity X := by
    have heq :
        ∀ᶠ T : ℝ in atTop,
          volume (Icc (-(T + |a|)) (T + |a|) ∩ X) / ENNReal.ofReal (2 * T) =
            (u * v) T := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have hpos : 0 < 2 * (T + |a|) := by linarith [abs_nonneg a]
      have hne0 : ENNReal.ofReal (2 * (T + |a|)) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
      change volume (Icc (-(T + |a|)) (T + |a|) ∩ X) / ENNReal.ofReal (2 * T) =
        u T * v T
      simp only [u, v, d]
      rw [mul_div_assoc', ENNReal.div_mul_cancel hne0 ENNReal.ofReal_ne_top]
    rw [Filter.limsup_congr heq]
    calc
      Filter.limsup (u * v) atTop
        ≤ Filter.limsup u atTop * Filter.limsup v atTop :=
          ENNReal.limsup_mul_le' (Or.inr (hv_lim.symm ▸ ENNReal.one_ne_top)) (Or.inl hu_ne_top)
      _ = Filter.limsup u atTop := by rw [hv_lim, mul_one]
      _ ≤ upperDensity X := hshift_le
  calc
    upperDensity ((· + a) '' X)
      ≤ Filter.limsup
          (fun T : ℝ ↦ volume (Icc (-(T + |a|)) (T + |a|) ∩ X) / ENNReal.ofReal (2 * T))
          atTop :=
        Filter.limsup_le_limsup
          (Eventually.of_forall fun T ↦ ENNReal.div_le_div_right (hvol T) _)
    _ ≤ upperDensity X := hmul

/-- Upper Lebesgue density is invariant under translation. -/
theorem upperDensity_image_add (X : Set ℝ) (a : ℝ) :
    upperDensity ((· + a) '' X) = upperDensity X := by
  refine le_antisymm (upperDensity_image_add_le X a) ?_
  have hback : (· + -a) '' ((· + a) '' X) = X := by
    ext x
    simp
  simpa only [hback] using upperDensity_image_add_le ((· + a) '' X) (-a)

/-- Real-valued expression for `(upperDensity X).toReal` as a real `limsup`. -/
theorem upperDensity_toReal_eq_limsup (X : Set ℝ) :
    (upperDensity X).toReal =
      Filter.limsup
        (fun T : ℝ ↦ (MeasureTheory.volume (Set.Icc (-T) T ∩ X)).toReal / (2 * T))
        Filter.atTop := by
  rw [upperDensity_def, ← ENNReal.limsup_toReal_eq ENNReal.one_ne_top
    (eventually_densityRatio_le_one X)]
  refine Filter.limsup_congr ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (by linarith)]

/-- Positivity of `upperDensity X` is equivalent to positivity of `(upperDensity X).toReal`. -/
theorem pos_upperDensity_iff_toReal_pos (X : Set ℝ) :
    0 < upperDensity X ↔ 0 < (upperDensity X).toReal := by
  rw [ENNReal.toReal_pos_iff]
  exact ⟨fun h ↦ ⟨h, (upperDensity_ne_top X).lt_top⟩, fun h ↦ h.1⟩

private lemma integral_le_volume_inter_Ici {X : Set ℝ} (hXm : MeasurableSet X) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_le : ∀ t, 0 ≤ t → g t ≤ X.indicator (fun _ ↦ (1 : ℝ)) t)
    {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, g t ≤ (volume (Icc (-T) T ∩ (Ici 0 ∩ X))).toReal := by
  have hint_g : IntegrableOn g (Ioc 0 T) volume :=
    (hg_cont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hint_ind : IntegrableOn (X.indicator (fun _ ↦ (1 : ℝ))) (Ioc 0 T) volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator hXm
  have hle_ae : ∀ t ∈ Ioc 0 T, g t ≤ X.indicator (fun _ ↦ (1 : ℝ)) t :=
    fun t ht ↦ hg_le t ht.1.le
  rw [intervalIntegral.integral_of_le hT]
  calc
    ∫ t in Ioc 0 T, g t ≤ ∫ t in Ioc 0 T, X.indicator (fun _ ↦ (1 : ℝ)) t :=
      setIntegral_mono_on hint_g hint_ind measurableSet_Ioc hle_ae
    _ = (volume (X ∩ Ioc 0 T)).toReal := by
      rw [integral_indicator hXm, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def, Measure.restrict_apply hXm]
    _ ≤ (volume (Icc (-T) T ∩ (Ici 0 ∩ X))).toReal := by
      refine ENNReal.toReal_mono ?_ (measure_mono ?_)
      · exact ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
          (measure_mono inter_subset_left)
      · rintro t ⟨htX, ht0, htT⟩
        exact ⟨⟨by linarith, htT⟩, ht0.le, htX⟩

/-- If a nonnegative continuous function `g` is bounded on `[0, ∞)` by the indicator of a
measurable set `X` and has Cesàro limit `c > 0`, then `Set.Ici 0 ∩ X` has lower Lebesgue density
at least `c / 2`. -/
theorem le_lowerDensity_inter_Ici_of_tendsto_intervalIntegral {X : Set ℝ} (hXm : MeasurableSet X)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_le : ∀ t, 0 ≤ t → g t ≤ X.indicator (fun _ ↦ (1 : ℝ)) t)
    {c : ℝ} (hc : 0 < c)
    (hlim : Filter.Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, g t) Filter.atTop (nhds c)) :
    ENNReal.ofReal (c / 2) ≤ lowerDensity (Set.Ici 0 ∩ X) := by
  have hlim_half :
      Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in (0 : ℝ)..T, g t) atTop (𝓝 (c / 2)) := by
    have h1 : Tendsto (fun T : ℝ ↦ (1 / 2 : ℝ) * (T⁻¹ * ∫ t in (0 : ℝ)..T, g t))
        atTop (𝓝 ((1 / 2 : ℝ) * c)) :=
      hlim.const_mul (1 / 2 : ℝ)
    rw [one_div_mul_eq_div] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _
    ring
  rw [← ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (lowerDensity_ne_top _),
    ENNReal.toReal_ofReal (half_pos hc).le]
  have htoReal :
      (lowerDensity (Set.Ici 0 ∩ X)).toReal =
        Filter.liminf
          (fun T : ℝ ↦ (volume (Icc (-T) T ∩ (Set.Ici 0 ∩ X))).toReal / (2 * T)) atTop := by
    rw [lowerDensity_def, ← ENNReal.liminf_toReal_eq ENNReal.one_ne_top
      (eventually_densityRatio_le_one _)]
    refine Filter.liminf_congr ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (by linarith)]
  rw [htoReal, ← hlim_half.liminf_eq]
  have hbdd_lhs :
      Filter.IsBoundedUnder (· ≥ ·) atTop
        (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in (0 : ℝ)..T, g t) :=
    Filter.isBoundedUnder_of_eventually_ge (a := 0) (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact mul_nonneg (inv_nonneg.mpr (by linarith))
        (intervalIntegral.integral_nonneg hT.le fun t _ ↦ hg_nonneg t))
  have hcobdd_rhs :
      Filter.IsCoboundedUnder (· ≥ ·) atTop
        (fun T : ℝ ↦ (volume (Icc (-T) T ∩ (Set.Ici 0 ∩ X))).toReal / (2 * T)) :=
    Filter.isCoboundedUnder_ge_of_eventually_le atTop (x := 1) (by
      filter_upwards [eventually_densityRatio_le_one (Set.Ici 0 ∩ X),
        eventually_gt_atTop (0 : ℝ)] with T hle hT
      have h1 : (volume (Icc (-T) T ∩ (Set.Ici 0 ∩ X)) / ENNReal.ofReal (2 * T)).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
      rwa [ENNReal.toReal_div, ENNReal.toReal_ofReal (by linarith)] at h1)
  refine Filter.liminf_le_liminf ?_ hbdd_lhs hcobdd_rhs
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (integral_le_volume_inter_Ici hXm hg_cont hg_le hT.le)
    (by linarith)

/-- Under the hypotheses of `le_lowerDensity_inter_Ici_of_tendsto_intervalIntegral`, the set
`Set.Ici 0 ∩ X` has positive upper Lebesgue density. -/
theorem pos_upperDensity_inter_Ici_of_tendsto_intervalIntegral {X : Set ℝ} (hXm : MeasurableSet X)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_le : ∀ t, 0 ≤ t → g t ≤ X.indicator (fun _ ↦ (1 : ℝ)) t)
    {c : ℝ} (hc : 0 < c)
    (hlim : Filter.Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, g t) Filter.atTop (nhds c)) :
    0 < upperDensity (Set.Ici 0 ∩ X) :=
  lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (half_pos hc))
    ((le_lowerDensity_inter_Ici_of_tendsto_intervalIntegral
        hXm hg_cont hg_nonneg hg_le hc hlim).trans
      (lowerDensity_le_upperDensity _))

/-- Reflection counterpart of `le_lowerDensity_inter_Ici_of_tendsto_intervalIntegral` for the
negative half-line `Set.Iic 0 ∩ X`. -/
theorem le_lowerDensity_inter_Iic_of_tendsto_intervalIntegral {X : Set ℝ} (hXm : MeasurableSet X)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_le : ∀ t, 0 ≤ t → g t ≤ X.indicator (fun _ ↦ (1 : ℝ)) (-t))
    {c : ℝ} (hc : 0 < c)
    (hlim : Filter.Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, g t) Filter.atTop (nhds c)) :
    ENNReal.ofReal (c / 2) ≤ lowerDensity (Set.Iic 0 ∩ X) := by
  have hXm' : MeasurableSet (-X) := hXm.neg
  have hg_le' : ∀ t, 0 ≤ t → g t ≤ (-X).indicator (fun _ ↦ (1 : ℝ)) t := by
    intro t ht
    have hind : (-X).indicator (fun _ ↦ (1 : ℝ)) t = X.indicator (fun _ ↦ (1 : ℝ)) (-t) := by
      by_cases hmem : -t ∈ X <;> simp [Set.indicator, hmem]
    rw [hind]
    exact hg_le t ht
  have hset : -(Set.Ici (0 : ℝ) ∩ -X) = Set.Iic 0 ∩ X := by
    ext x
    simp only [Set.mem_neg, mem_inter_iff, mem_Ici, mem_Iic, neg_neg]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, h2⟩
  rw [← hset, lowerDensity_neg]
  exact le_lowerDensity_inter_Ici_of_tendsto_intervalIntegral hXm' hg_cont hg_nonneg hg_le' hc hlim

/-- Reflection counterpart of `pos_upperDensity_inter_Ici_of_tendsto_intervalIntegral` for the
negative half-line `Set.Iic 0 ∩ X`. -/
theorem pos_upperDensity_inter_Iic_of_tendsto_intervalIntegral {X : Set ℝ} (hXm : MeasurableSet X)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_le : ∀ t, 0 ≤ t → g t ≤ X.indicator (fun _ ↦ (1 : ℝ)) (-t))
    {c : ℝ} (hc : 0 < c)
    (hlim : Filter.Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, g t) Filter.atTop (nhds c)) :
    0 < upperDensity (Set.Iic 0 ∩ X) :=
  lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (half_pos hc))
    ((le_lowerDensity_inter_Iic_of_tendsto_intervalIntegral
        hXm hg_cont hg_nonneg hg_le hc hlim).trans
      (lowerDensity_le_upperDensity _))

/-! ### Recurrence sets and strong recurrence -/

/-- The set of real vertical shifts `t` such that `‖f (s + I * t) - f s‖ < ε` for all `s ∈ K`. -/
def recurrenceSet (f : ℂ → ℂ) (K : Set ℂ) (ε : ℝ) : Set ℝ :=
  {t : ℝ | ∀ s ∈ K, ‖f (s + Complex.I * (t : ℂ)) - f s‖ < ε}

/-- Definitional equality for `recurrenceSet`. -/
theorem recurrenceSet_def (f : ℂ → ℂ) (K : Set ℂ) (ε : ℝ) :
    recurrenceSet f K ε = {t : ℝ | ∀ s ∈ K, ‖f (s + Complex.I * (t : ℂ)) - f s‖ < ε} := by
  rfl

/-- Membership characterization for `recurrenceSet`. -/
@[simp]
theorem mem_recurrenceSet_iff {f : ℂ → ℂ} {K : Set ℂ} {ε : ℝ} {t : ℝ} :
    t ∈ recurrenceSet f K ε ↔ ∀ s ∈ K, ‖f (s + Complex.I * (t : ℂ)) - f s‖ < ε :=
  Iff.rfl

/-- Enlarging the set `K` shrinks `recurrenceSet f K ε`. -/
theorem recurrenceSet_anti_left {f : ℂ → ℂ} {K₁ K₂ : Set ℂ} {ε : ℝ} (h : K₁ ⊆ K₂) :
    recurrenceSet f K₂ ε ⊆ recurrenceSet f K₁ ε :=
  fun _ ht s hs ↦ ht s (h hs)

/-- Increasing the tolerance `ε` enlarges `recurrenceSet f K ε`. -/
theorem recurrenceSet_mono_right {f : ℂ → ℂ} {K : Set ℂ} {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    recurrenceSet f K ε₁ ⊆ recurrenceSet f K ε₂ :=
  fun _ ht s hs ↦ (ht s hs).trans_le h

/-- Zero is a recurrence shift for every positive tolerance `ε`. -/
theorem zero_mem_recurrenceSet (f : ℂ → ℂ) (K : Set ℂ) {ε : ℝ} (hε : 0 < ε) :
    (0 : ℝ) ∈ recurrenceSet f K ε := by
  intro s _
  simpa using hε

/-- On a compact subset `K` of a vertical strip where `f` is continuous, membership in
`recurrenceSet f K ε` for `ε > 0` is equivalent to the supremum of
`‖f (s + I * t) - f s‖` over `K` being strictly less than `ε`. -/
theorem mem_recurrenceSet_iff_sSup_lt {f : ℂ → ℂ} {I : Set ℝ} {K : Set ℂ} {ε : ℝ} {t : ℝ}
    (hK : IsCompact K) (hKI : K ⊆ verticalStrip I) (hf : ContinuousOn f (verticalStrip I))
    (hε : 0 < ε) :
    t ∈ recurrenceSet f K ε ↔
      sSup ((fun s ↦ ‖f (s + Complex.I * (t : ℂ)) - f s‖) '' K) < ε := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [hε]
  have hcont : ContinuousOn (fun s ↦ ‖f (s + Complex.I * (t : ℂ)) - f s‖) K := by
    have hshift : ContinuousOn (fun s : ℂ ↦ s + Complex.I * (t : ℂ)) K :=
      (continuous_id.add continuous_const).continuousOn
    have hmaps : MapsTo (fun s : ℂ ↦ s + Complex.I * (t : ℂ)) K (verticalStrip I) :=
      fun s hs ↦ (add_I_mul_real_mem_verticalStrip_iff).mpr (hKI hs)
    exact ((hf.comp hshift hmaps).sub (hf.mono hKI)).norm
  have hcomp : IsCompact ((fun s ↦ ‖f (s + Complex.I * (t : ℂ)) - f s‖) '' K) :=
    hK.image_of_continuousOn hcont
  have himg_ne : ((fun s ↦ ‖f (s + Complex.I * (t : ℂ)) - f s‖) '' K).Nonempty := hKne.image _
  constructor
  · intro ht
    obtain ⟨s₀, hs₀K, hs₀max⟩ := hK.exists_isMaxOn hKne hcont
    have hsup :
        sSup ((fun s ↦ ‖f (s + Complex.I * (t : ℂ)) - f s‖) '' K) =
          ‖f (s₀ + Complex.I * (t : ℂ)) - f s₀‖ := by
      refine le_antisymm ?_ ?_
      · exact csSup_le himg_ne (by rintro _ ⟨s, hs, rfl⟩; exact hs₀max hs)
      · exact le_csSup hcomp.bddAbove ⟨s₀, hs₀K, rfl⟩
    rw [hsup]
    exact ht s₀ hs₀K
  · intro hsup s hs
    exact (le_csSup hcomp.bddAbove ⟨s, hs, rfl⟩).trans_lt hsup

/-- For a function continuous on a vertical strip `verticalStrip I` and a compact subset
`K ⊆ verticalStrip I`, the recurrence set `recurrenceSet f K ε` is open in $\mathbb{R}$. -/
theorem isOpen_recurrenceSet {f : ℂ → ℂ} {I : Set ℝ} {K : Set ℂ} {ε : ℝ}
    (hK : IsCompact K) (hKI : K ⊆ verticalStrip I) (hf : ContinuousOn f (verticalStrip I)) :
    IsOpen (recurrenceSet f K ε) := by
  rw [isOpen_iff_eventually]
  intro t₀ ht₀
  let φ : ℝ × K → ℝ := fun p ↦ ‖f (p.2.1 + Complex.I * (p.1 : ℂ)) - f p.2.1‖
  have hcont_φ : Continuous φ := by
    have h1 : Continuous (fun p : ℝ × K ↦ p.2.1 + Complex.I * (p.1 : ℂ)) :=
      (continuous_subtype_val.comp continuous_snd).add
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))
    have h2 : Continuous (fun p : ℝ × K ↦ p.2.1) :=
      continuous_subtype_val.comp continuous_snd
    have hf1 : Continuous (fun p : ℝ × K ↦ f (p.2.1 + Complex.I * (p.1 : ℂ))) :=
      hf.comp_continuous h1 fun p ↦ (add_I_mul_real_mem_verticalStrip_iff).mpr (hKI p.2.2)
    have hf2 : Continuous (fun p : ℝ × K ↦ f p.2.1) :=
      hf.comp_continuous h2 fun p ↦ hKI p.2.2
    exact (hf1.sub hf2).norm
  have hK' : IsCompact (univ : Set K) := isCompact_iff_isCompact_univ.mp hK
  have hev : ∀ s ∈ (univ : Set K), ∀ᶠ p : ℝ × K in 𝓝 (t₀, s), φ (p.1, p.2) < ε :=
    fun s _ ↦ (hcont_φ.continuousAt (x := (t₀, s))).eventually (Iio_mem_nhds (ht₀ s.1 s.2))
  filter_upwards [hK'.eventually_forall_of_forall_eventually
    (P := fun (t : ℝ) (s : K) ↦ φ (t, s) < ε) hev] with t ht s hs
  exact ht ⟨s, hs⟩ trivial

/-- For a function continuous on a vertical strip `verticalStrip I` and a compact subset
`K ⊆ verticalStrip I`, `recurrenceSet f K ε` is measurable. -/
theorem measurableSet_recurrenceSet {f : ℂ → ℂ} {I : Set ℝ} {K : Set ℂ} {ε : ℝ}
    (hK : IsCompact K) (hKI : K ⊆ verticalStrip I) (hf : ContinuousOn f (verticalStrip I)) :
    MeasurableSet (recurrenceSet f K ε) :=
  (isOpen_recurrenceSet hK hKI hf).measurableSet

/-- A function `f : ℂ → ℂ` is strongly recurrent on `K` if for every `ε > 0`, the recurrence set
`recurrenceSet f K ε` has positive upper Lebesgue density. -/
def IsStronglyRecurrentOn (f : ℂ → ℂ) (K : Set ℂ) : Prop :=
  ∀ ε > 0, 0 < upperDensity (recurrenceSet f K ε)

/-- A function `f : ℂ → ℂ` is positively strongly recurrent on `K` if for every `ε > 0`, the
positive recurrence set `Set.Ici 0 ∩ recurrenceSet f K ε` has positive upper Lebesgue density. -/
def IsPosStronglyRecurrentOn (f : ℂ → ℂ) (K : Set ℂ) : Prop :=
  ∀ ε > 0, 0 < upperDensity (Set.Ici 0 ∩ recurrenceSet f K ε)

/-- A function `f : ℂ → ℂ` is negatively strongly recurrent on `K` if for every `ε > 0`, the
negative recurrence set `Set.Iic 0 ∩ recurrenceSet f K ε` has positive upper Lebesgue density. -/
def IsNegStronglyRecurrentOn (f : ℂ → ℂ) (K : Set ℂ) : Prop :=
  ∀ ε > 0, 0 < upperDensity (Set.Iic 0 ∩ recurrenceSet f K ε)

/-- Definitional equality for `IsStronglyRecurrentOn`. -/
theorem isStronglyRecurrentOn_def (f : ℂ → ℂ) (K : Set ℂ) :
    IsStronglyRecurrentOn f K = ∀ ε > 0, 0 < upperDensity (recurrenceSet f K ε) := by
  rfl

/-- Definitional equality for `IsPosStronglyRecurrentOn`. -/
theorem isPosStronglyRecurrentOn_def (f : ℂ → ℂ) (K : Set ℂ) :
    IsPosStronglyRecurrentOn f K =
      ∀ ε > 0, 0 < upperDensity (Set.Ici 0 ∩ recurrenceSet f K ε) := by
  rfl

/-- Definitional equality for `IsNegStronglyRecurrentOn`. -/
theorem isNegStronglyRecurrentOn_def (f : ℂ → ℂ) (K : Set ℂ) :
    IsNegStronglyRecurrentOn f K =
      ∀ ε > 0, 0 < upperDensity (Set.Iic 0 ∩ recurrenceSet f K ε) := by
  rfl

/-- Strong recurrence passes to subsets. -/
theorem IsStronglyRecurrentOn.mono {f : ℂ → ℂ} {K K' : Set ℂ}
    (hf : IsStronglyRecurrentOn f K) (h : K' ⊆ K) : IsStronglyRecurrentOn f K' :=
  fun ε hε ↦ (hf ε hε).trans_le (upperDensity_mono (recurrenceSet_anti_left h))

/-- Positive strong recurrence passes to subsets. -/
theorem IsPosStronglyRecurrentOn.mono {f : ℂ → ℂ} {K K' : Set ℂ}
    (hf : IsPosStronglyRecurrentOn f K) (h : K' ⊆ K) : IsPosStronglyRecurrentOn f K' :=
  fun ε hε ↦ (hf ε hε).trans_le
    (upperDensity_mono (inter_subset_inter_right _ (recurrenceSet_anti_left h)))

/-- Negative strong recurrence passes to subsets. -/
theorem IsNegStronglyRecurrentOn.mono {f : ℂ → ℂ} {K K' : Set ℂ}
    (hf : IsNegStronglyRecurrentOn f K) (h : K' ⊆ K) : IsNegStronglyRecurrentOn f K' :=
  fun ε hε ↦ (hf ε hε).trans_le
    (upperDensity_mono (inter_subset_inter_right _ (recurrenceSet_anti_left h)))

/-- Positive strong recurrence implies strong recurrence. -/
theorem IsPosStronglyRecurrentOn.isStronglyRecurrentOn {f : ℂ → ℂ} {K : Set ℂ}
    (hf : IsPosStronglyRecurrentOn f K) : IsStronglyRecurrentOn f K :=
  fun ε hε ↦ (hf ε hε).trans_le (upperDensity_mono inter_subset_right)

/-- Negative strong recurrence implies strong recurrence. -/
theorem IsNegStronglyRecurrentOn.isStronglyRecurrentOn {f : ℂ → ℂ} {K : Set ℂ}
    (hf : IsNegStronglyRecurrentOn f K) : IsStronglyRecurrentOn f K :=
  fun ε hε ↦ (hf ε hε).trans_le (upperDensity_mono inter_subset_right)

/-- Every constant function is strongly recurrent on any set `K`. -/
theorem isStronglyRecurrentOn_const (c : ℂ) (K : Set ℂ) :
    IsStronglyRecurrentOn (fun _ ↦ c) K := by
  intro ε hε
  have hrec : recurrenceSet (fun _ ↦ c) K ε = univ := by
    ext t
    simp [recurrenceSet_def, hε]
  rw [hrec, upperDensity_univ]
  exact zero_lt_one

/-- Every function is strongly recurrent on the empty set. -/
theorem isStronglyRecurrentOn_empty (f : ℂ → ℂ) : IsStronglyRecurrentOn f ∅ := by
  intro ε _
  have hrec : recurrenceSet f ∅ ε = univ := by
    ext t
    simp [recurrenceSet_def]
  rw [hrec, upperDensity_univ]
  exact zero_lt_one

end TauCeti.LFunctions
