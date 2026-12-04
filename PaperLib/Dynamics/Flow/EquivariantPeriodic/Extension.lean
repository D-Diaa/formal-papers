module

public import PaperLib.Dynamics.Flow.EquivariantPeriodic.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Equivariant Periodic Solutions: Smooth Corner Smoothing and Tangent Extension

This module constructs smooth symmetric corner transitions and compactly supported $C^\infty$
$\Gamma$-equivariant vector field extensions of $H$-equivariant embedded periodic curves avoiding
their $\Gamma \setminus H$-translates, formalized under standard Lean axioms.

## Main declarations

* `PaperLib.Dynamics.cornerWeight`, `PaperLib.Dynamics.cornerPhi`, `PaperLib.Dynamics.smoothCorner`:
  smooth symmetric corner transition interpolating between incoming and outgoing unit tangent
  directions inside a ball of radius $\delta$.
* `PaperLib.Dynamics.exists_equivariant_tangent_extension`: extends an embedded $H$-equivariant
  smooth periodic curve avoiding $\Gamma \setminus H$-translates to a compactly supported $C^\infty$
  $\Gamma$-equivariant vector field.
-/

public section

namespace PaperLib.Dynamics

open scoped ContDiff Topology

section SmoothCorner

/-- Smooth antisymmetric weight function transitioning from `0` on `(-∞, -1/2]` to `1` on
`[1/2, ∞)`. -/
noncomputable def cornerWeight (s : ℝ) : ℝ :=
  (Real.smoothTransition (s + 1 / 2) + (1 - Real.smoothTransition (-s + 1 / 2))) / 2

private lemma cornerWeight_contDiff : ContDiff ℝ (⊤ : ℕ∞) cornerWeight :=
  ((Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).add
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (contDiff_id.neg.add contDiff_const)))).div_const 2

private lemma cornerWeight_bounds (s : ℝ) : 0 ≤ cornerWeight s ∧ cornerWeight s ≤ 1 := by
  unfold cornerWeight
  exact ⟨by linarith [Real.smoothTransition.nonneg (s + 1 / 2),
      Real.smoothTransition.le_one (-s + 1 / 2)],
    by linarith [Real.smoothTransition.le_one (s + 1 / 2),
      Real.smoothTransition.nonneg (-s + 1 / 2)]⟩

private lemma cornerWeight_zero_of_le {s : ℝ} (hs : s ≤ -1 / 2) : cornerWeight s = 0 := by
  unfold cornerWeight; rw [Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]; ring

private lemma cornerWeight_one_of_ge {s : ℝ} (hs : 1 / 2 ≤ s) : cornerWeight s = 1 := by
  unfold cornerWeight; rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

private lemma cornerWeight_neg (s : ℝ) : cornerWeight (-s) = 1 - cornerWeight s := by
  unfold cornerWeight; rw [neg_neg]; ring

/-- Value of `cornerWeight` at the origin `0`. -/
@[simp]
theorem cornerWeight_zero : cornerWeight 0 = 1 / 2 := by
  have h := cornerWeight_neg 0; rw [neg_zero] at h; linarith

private lemma cornerWeight_monotone : Monotone cornerWeight := fun a b _ ↦ by
  unfold cornerWeight
  linarith [Real.smoothTransition.monotone (show a + 1 / 2 ≤ b + 1 / 2 by linarith),
    Real.smoothTransition.monotone (show -b + 1 / 2 ≤ -a + 1 / 2 by linarith)]

private lemma cornerWeight_integral : ∫ s in (-1 : ℝ)..1, cornerWeight s = 1 := by
  have h1 : ∫ s in (-1 : ℝ)..1, cornerWeight (-s) = ∫ s in (-1 : ℝ)..1, cornerWeight s := by simp
  have h2 : ∫ s in (-1 : ℝ)..1, cornerWeight (-s) =
      (∫ _ in (-1 : ℝ)..1, (1 : ℝ)) - ∫ s in (-1 : ℝ)..1, cornerWeight s := by
    simp_rw [cornerWeight_neg]
    exact intervalIntegral.integral_sub intervalIntegrable_const
      (cornerWeight_contDiff.continuous.intervalIntegrable _ _)
  simp only [intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul] at h2; linarith

/-- Smooth scalar transition antiderivative `∫ s in (-δ)..t, cornerWeight (s / δ)` used to define
`smoothCorner`. -/
noncomputable def cornerPhi (δ t : ℝ) : ℝ := ∫ s in (-δ)..t, cornerWeight (s / δ)

/-- `cornerPhi δ (-δ)` vanishes identically. -/
@[simp]
theorem cornerPhi_neg_self (δ : ℝ) : cornerPhi δ (-δ) = 0 := by simp [cornerPhi]

/-- Derivative of `cornerPhi δ` at `t` equals `cornerWeight (t / δ)`. -/
theorem cornerPhi_hasDerivAt (δ t : ℝ) : HasDerivAt (cornerPhi δ) (cornerWeight (t / δ)) t :=
  let hc : Continuous (fun s : ℝ ↦ cornerWeight (s / δ)) :=
    cornerWeight_contDiff.continuous.comp (continuous_id.div_const δ)
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

/-- `cornerPhi δ` is smooth of class $C^\infty$ for every `δ : ℝ`. -/
theorem cornerPhi_contDiff (δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cornerPhi δ) := by
  change ContDiff ℝ ∞ (cornerPhi δ); rw [contDiff_infty_iff_deriv]
  refine ⟨fun t ↦ (cornerPhi_hasDerivAt δ t).differentiableAt, ?_⟩
  rw [show deriv (cornerPhi δ) = fun t ↦ cornerWeight (t / δ) from
    funext fun t ↦ (cornerPhi_hasDerivAt δ t).deriv]
  exact cornerWeight_contDiff.comp (contDiff_id.div_const δ)

/-- When `0 < δ` and `t ≤ -δ / 2`, `cornerPhi δ t` vanishes identically. -/
theorem cornerPhi_eq_zero_of_le {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ -δ / 2) :
    cornerPhi δ t = 0 := by
  unfold cornerPhi
  have hc : Set.EqOn (fun s : ℝ ↦ cornerWeight (s / δ)) (fun _ ↦ 0) (Set.uIcc (-δ) t) :=
    fun s hs ↦ cornerWeight_zero_of_le ((div_le_iff₀ hδ).mpr <| by
      linarith [(Set.mem_uIcc.mp hs).elim (fun h ↦ h.2.trans ht) (fun h ↦ h.2.trans (by linarith))])
  rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]

/-- For `0 < δ`, `cornerPhi δ δ = δ`. -/
theorem cornerPhi_at_right {δ : ℝ} (hδ : 0 < δ) : cornerPhi δ δ = δ := by
  unfold cornerPhi
  rw [intervalIntegral.integral_comp_div (f := cornerWeight) (a := -δ) (b := δ) hδ.ne',
    neg_div, div_self hδ.ne', smul_eq_mul, cornerWeight_integral, mul_one]

/-- When `0 < δ` and `δ / 2 ≤ t`, `cornerPhi δ t` equals `t`. -/
theorem cornerPhi_eq_self_of_ge {δ t : ℝ} (hδ : 0 < δ) (ht : δ / 2 ≤ t) : cornerPhi δ t = t := by
  have hc : Continuous (fun s : ℝ ↦ cornerWeight (s / δ)) :=
    cornerWeight_contDiff.continuous.comp (continuous_id.div_const δ)
  have hcOn : Set.EqOn (fun s : ℝ ↦ cornerWeight (s / δ)) (fun _ ↦ 1) (Set.uIcc δ t) :=
    fun s hs ↦ cornerWeight_one_of_ge ((le_div_iff₀ hδ).mpr <| by
      linarith [(Set.mem_uIcc.mp hs).elim
        (fun h ↦ le_trans (by linarith) h.1) (fun h ↦ le_trans ht h.1)])
  change cornerPhi δ t = t; unfold cornerPhi
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-δ) δ)
    (hc.intervalIntegrable δ t),
    show ∫ s in (-δ)..δ, cornerWeight (s / δ) = cornerPhi δ δ from rfl,
    cornerPhi_at_right hδ, intervalIntegral.integral_congr hcOn]; simp

/-- Reflection identity `cornerPhi δ (-t) = cornerPhi δ t - t`. -/
theorem cornerPhi_neg (δ t : ℝ) : cornerPhi δ (-t) = cornerPhi δ t - t := by
  let g : ℝ → ℝ := fun r ↦ cornerPhi δ (-r) - (cornerPhi δ r - r)
  have hd : ∀ r : ℝ, HasDerivAt g 0 r := fun r ↦ by
    have hsub := ((cornerPhi_hasDerivAt δ (-r)).comp r (hasDerivAt_neg r)).sub
      ((cornerPhi_hasDerivAt δ r).sub (hasDerivAt_id r))
    rwa [show cornerWeight (-r / δ) * -1 - (cornerWeight (r / δ) - 1) = 0 by
      rw [neg_div, cornerWeight_neg]; ring] at hsub
  have hg := is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt) (fun r ↦ (hd r).deriv) t 0
  simp only [g, neg_zero, sub_zero, sub_self] at hg; linarith

private lemma cornerPhi_nonneg {δ t : ℝ} (ht : -δ ≤ t) : 0 ≤ cornerPhi δ t := by
  have hmono : Monotone (cornerPhi δ) := monotone_of_deriv_nonneg
    (fun r ↦ (cornerPhi_hasDerivAt δ r).differentiableAt)
    (fun r ↦ by rw [(cornerPhi_hasDerivAt δ r).deriv]; exact (cornerWeight_bounds _).1)
  linarith [hmono ht, show cornerPhi δ (-δ) = 0 by simp [cornerPhi]]

private lemma cornerPhi_ge_self {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ δ) : t ≤ cornerPhi δ t := by
  have hd : ∀ r, HasDerivAt (fun x ↦ cornerPhi δ x - x) (cornerWeight (r / δ) - 1) r :=
    fun r ↦ (cornerPhi_hasDerivAt δ r).sub (hasDerivAt_id r)
  have hanti : Antitone (fun r ↦ cornerPhi δ r - r) := antitone_of_deriv_nonpos
    (fun r ↦ (hd r).differentiableAt)
    (fun r ↦ by rw [(hd r).deriv]; linarith [(cornerWeight_bounds (r / δ)).2])
  linarith [hanti ht, show cornerPhi δ δ - δ = 0 by rw [cornerPhi_at_right hδ, sub_self]]

private lemma two_mul_cornerPhi_sub_anti_mono {δ : ℝ} (hδ : 0 < δ) :
    AntitoneOn (fun r ↦ 2 * cornerPhi δ r - r) (Set.Iic 0) ∧
      MonotoneOn (fun r ↦ 2 * cornerPhi δ r - r) (Set.Ici 0) := by
  have hd : ∀ r, HasDerivAt (fun x ↦ 2 * cornerPhi δ x - x) (2 * cornerWeight (r / δ) - 1) r :=
    fun r ↦ ((cornerPhi_hasDerivAt δ r).const_mul 2).sub (hasDerivAt_id r)
  refine ⟨antitoneOn_of_deriv_nonpos (convex_Iic 0)
      (fun r _ ↦ (hd r).continuousAt.continuousWithinAt)
      (fun r _ ↦ (hd r).differentiableAt.differentiableWithinAt) fun r hr ↦ ?_,
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun r _ ↦ (hd r).continuousAt.continuousWithinAt)
      (fun r _ ↦ (hd r).differentiableAt.differentiableWithinAt) fun r hr ↦ ?_⟩
  · have h := cornerWeight_monotone (div_nonpos_of_nonpos_of_nonneg (interior_subset hr) hδ.le)
    rw [(hd r).deriv, cornerWeight_zero] at *; linarith
  · have h := cornerWeight_monotone (div_nonneg (interior_subset hr) hδ.le)
    rw [(hd r).deriv, cornerWeight_zero] at *; linarith

private lemma two_mul_cornerPhi_sub_le {δ t : ℝ} (hδ : 0 < δ) (ht1 : -δ ≤ t) (ht2 : t ≤ δ) :
    2 * cornerPhi δ t - t ≤ δ := by
  obtain ⟨hanti, hmono⟩ := two_mul_cornerPhi_sub_anti_mono hδ
  by_cases ht0 : t ≤ 0
  · simpa [cornerPhi] using hanti (Set.mem_Iic.mpr (by linarith)) ht0 ht1
  · have h := hmono (le_of_not_ge ht0) hδ.le ht2; dsimp at h
    rw [cornerPhi_at_right hδ] at h; linarith

private lemma two_mul_cornerPhi_sub_lt {δ t : ℝ} (hδ : 0 < δ) (ht1 : -δ < t) (ht2 : t < δ) :
    2 * cornerPhi δ t - t < δ := by
  obtain ⟨hanti, hmono⟩ := two_mul_cornerPhi_sub_anti_mono hδ
  by_cases ht_l : t ≤ -δ / 2; · rw [cornerPhi_eq_zero_of_le hδ ht_l]; linarith
  · by_cases ht_r : δ / 2 ≤ t; · rw [cornerPhi_eq_self_of_ge hδ ht_r]; linarith
    · by_cases ht0 : t ≤ 0
      · have h := hanti (Set.mem_Iic.mpr (by linarith)) (Set.mem_Iic.mpr ht0) (le_of_not_ge ht_l)
        dsimp at h; rw [cornerPhi_eq_zero_of_le hδ le_rfl] at h; linarith
      · have h := hmono (Set.mem_Ici.mpr (le_of_not_ge ht0)) (Set.mem_Ici.mpr (by linarith))
          (le_of_not_ge ht_r); dsimp at h; rw [cornerPhi_eq_self_of_ge hδ le_rfl] at h; linarith

/-- Smooth symmetric corner curve interpolating between `p + t • u` (for `t ≤ -δ / 2`) and
`p + t • v` (for `δ / 2 ≤ t`). -/
noncomputable def smoothCorner {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p u v : V) (δ t : ℝ) : V :=
  p + (t - cornerPhi δ t) • u + cornerPhi δ t • v

/-- Definitional expansion of `smoothCorner`. -/
theorem smoothCorner_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p u v : V) (δ t : ℝ) :
    smoothCorner p u v δ t = p + (t - cornerPhi δ t) • u + cornerPhi δ t • v := by
  rfl

/-- When incoming and outgoing directions coincide (`v = u`), `smoothCorner` reduces to
`p + t • u`. -/
@[simp]
theorem smoothCorner_same {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p u : V) (δ t : ℝ) : smoothCorner p u u δ t = p + t • u := by
  simp [smoothCorner, sub_smul, add_assoc]

/-- `smoothCorner p u v δ` is of class $C^\infty$ in any real normed vector space. -/
theorem smoothCorner_contDiff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p u v : V) (δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (smoothCorner p u v δ) :=
  (contDiff_const.add ((contDiff_id.sub (cornerPhi_contDiff δ)).smul contDiff_const)).add
    ((cornerPhi_contDiff δ).smul contDiff_const)

/-- On the incoming half-line `t ≤ -δ / 2` (for `0 < δ`), `smoothCorner` agrees with `p + t • u`. -/
theorem smoothCorner_left {V : Type*} [AddCommGroup V] [Module ℝ V]
    {p u v : V} {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ -δ / 2) :
    smoothCorner p u v δ t = p + t • u := by simp [smoothCorner, cornerPhi_eq_zero_of_le hδ ht]

/-- On the outgoing half-line `δ / 2 ≤ t` (for `0 < δ`), `smoothCorner` agrees with `p + t • v`. -/
theorem smoothCorner_right {V : Type*} [AddCommGroup V] [Module ℝ V]
    {p u v : V} {δ t : ℝ} (hδ : 0 < δ) (ht : δ / 2 ≤ t) :
    smoothCorner p u v δ t = p + t • v := by simp [smoothCorner, cornerPhi_eq_self_of_ge hδ ht]

/-- Derivative of `smoothCorner p u v δ` at `t` is `(1 - cornerWeight (t / δ)) • u +
cornerWeight (t / δ) • v`. -/
theorem smoothCorner_hasDerivAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p u v : V) (δ t : ℝ) : HasDerivAt (smoothCorner p u v δ)
      ((1 - cornerWeight (t / δ)) • u + cornerWeight (t / δ) • v) t :=
  (by simpa using (((hasDerivAt_id t).sub (cornerPhi_hasDerivAt δ t)).smul_const u).const_add p :
    HasDerivAt (fun r ↦ p + (r - cornerPhi δ r) • u) ((1 - cornerWeight (t / δ)) • u) t).add
    ((cornerPhi_hasDerivAt δ t).smul_const v)

private lemma smoothCorner_inner_deriv_pos {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ -v) (δ t : ℝ) :
    0 < inner ℝ ((1 - cornerWeight (t / δ)) • u + cornerWeight (t / δ) • v) (u + v) := by
  have hnorm : 0 < ‖u + v‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h ↦ huv (eq_neg_of_add_eq_zero_left h))
  rw [norm_add_sq_real, hu, hv] at hnorm
  rw [inner_add_left, inner_smul_left, inner_smul_left, inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv, real_inner_comm v u]
  simp only [starRingEnd_apply, star_trivial, one_pow]
  have hval : (1 - cornerWeight (t / δ)) * (1 + inner ℝ v u) +
      cornerWeight (t / δ) * (inner ℝ v u + 1) = 1 + inner ℝ u v := by
    rw [real_inner_comm v u]; ring
  linarith

/-- When `u` and `v` are non-opposite unit vectors, the projection of `smoothCorner p u v δ`
along `u + v` is strictly increasing. -/
theorem smoothCorner_inner_strictMono {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {p u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ -v)
    (δ : ℝ) : StrictMono (fun t ↦ inner ℝ (smoothCorner p u v δ t) (u + v)) := by
  refine strictMono_of_deriv_pos fun t ↦ ?_
  have hc := (innerSL ℝ (u + v)).hasFDerivAt.comp_hasDerivAt t (smoothCorner_hasDerivAt p u v δ t)
  have hder : HasDerivAt (fun r ↦ inner ℝ (smoothCorner p u v δ r) (u + v))
      (inner ℝ ((1 - cornerWeight (t / δ)) • u + cornerWeight (t / δ) • v) (u + v)) t := by
    convert hc using 1
    · ext r; exact real_inner_comm _ _
    · exact real_inner_comm _ _
  rw [hder.deriv]; exact smoothCorner_inner_deriv_pos hu hv huv δ t

/-- When `u` and `v` are non-opposite unit vectors, `smoothCorner p u v δ` has everywhere nonzero
velocity. -/
theorem smoothCorner_deriv_ne_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ -v) (δ t : ℝ) :
    deriv (smoothCorner p u v δ) t ≠ 0 := fun hzero ↦ by
  have hpos := smoothCorner_inner_deriv_pos hu hv huv δ t
  rw [← (smoothCorner_hasDerivAt p u v δ t).deriv, hzero, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

/-- When `u` and `v` are non-opposite unit vectors, `smoothCorner p u v δ` is globally injective. -/
theorem smoothCorner_injective {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ -v) (δ : ℝ) :
    Function.Injective (smoothCorner p u v δ) := fun _ _ h ↦
  (smoothCorner_inner_strictMono (p := p) hu hv huv δ).injective (by simp [h])

/-- For `0 < δ` and `t ∈ [-δ, δ]`, `smoothCorner p u v δ t` lies in the convex hull of
`{p - δ • u, p, p + δ • v}`. -/
theorem smoothCorner_mem_convexHull {V : Type*} [NormedAddCommGroup V] [Module ℝ V]
    {p u v : V} {δ t : ℝ} (hδ : 0 < δ) (ht1 : -δ ≤ t) (ht2 : t ≤ δ) :
    smoothCorner p u v δ t ∈ convexHull ℝ ({p - δ • u, p, p + δ • v} : Set V) := by
  let a : ℝ := (cornerPhi δ t - t) / δ; let b : ℝ := cornerPhi δ t / δ
  have ha0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr (cornerPhi_ge_self hδ ht2)) hδ.le
  have hb0 : 0 ≤ b := div_nonneg (cornerPhi_nonneg ht1) hδ.le
  have hab1 : a + b ≤ 1 := by
    dsimp [a, b]; rw [← add_div, div_le_one hδ]; linarith [two_mul_cornerPhi_sub_le hδ ht1 ht2]
  have h1 : a * δ = cornerPhi δ t - t := div_mul_cancel₀ _ hδ.ne'
  have h2 : b * δ = cornerPhi δ t := div_mul_cancel₀ _ hδ.ne'
  have hcomb : smoothCorner p u v δ t = a • (p - δ • u) + b • (p + δ • v) + (1 - a - b) • p := by
    simp only [smoothCorner, smul_sub, smul_add, smul_smul, h1, h2]; module
  have hconv := convex_convexHull ℝ ({p - δ • u, p, p + δ • v} : Set V)
  have hp1 : p - δ • u ∈ convexHull ℝ ({p - δ • u, p, p + δ • v} : Set V) :=
    subset_convexHull ℝ _ (by simp)
  have hp2 : p ∈ convexHull ℝ ({p - δ • u, p, p + δ • v} : Set V) :=
    subset_convexHull ℝ _ (by simp)
  have hp3 : p + δ • v ∈ convexHull ℝ ({p - δ • u, p, p + δ • v} : Set V) :=
    subset_convexHull ℝ _ (by simp)
  rcases eq_or_lt_of_le (show b ≤ 1 by linarith) with hb1 | hb1
  · have ha0' : a = 0 := by linarith
    simpa [hcomb, ha0', hb1] using hp3
  · have h1b : 0 < 1 - b := sub_pos.mpr hb1
    have hle : a / (1 - b) ≤ 1 := (div_le_one h1b).mpr (by linarith)
    have hpt := hconv (hconv hp1 hp2 (div_nonneg ha0 h1b.le) (sub_nonneg.mpr hle) (by ring))
      hp3 h1b.le hb0 (by ring)
    have ha1 : (1 - b) * (a / (1 - b)) = a := mul_div_cancel₀ _ h1b.ne'
    have hb2 : (1 - b) * (1 - a / (1 - b)) = 1 - a - b := by rw [mul_sub, mul_one, ha1]; ring
    have hcomb' : smoothCorner p u v δ t =
        (1 - b) • ((a / (1 - b)) • (p - δ • u) + (1 - a / (1 - b)) • p) + b • (p + δ • v) := by
      rw [hcomb]; simp only [smul_add, smul_smul, ha1, hb2]; module
    rwa [hcomb']

private lemma smoothCorner_norm_sub_aux {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {δ t : ℝ} (hδ : 0 < δ)
    (ht1 : -δ ≤ t) (ht2 : t ≤ δ) : ‖smoothCorner p u v δ t - p‖ ≤ 2 * cornerPhi δ t - t := by
  calc ‖smoothCorner p u v δ t - p‖
      = ‖(t - cornerPhi δ t) • u + cornerPhi δ t • v‖ := by simp [smoothCorner, add_assoc]
    _ ≤ ‖(t - cornerPhi δ t) • u‖ + ‖cornerPhi δ t • v‖ := norm_add_le _ _
    _ = 2 * cornerPhi δ t - t := by
      simp [norm_smul, hu, hv, abs_of_nonpos (sub_nonpos.mpr (cornerPhi_ge_self hδ ht2)),
        abs_of_nonneg (cornerPhi_nonneg ht1)]; ring

/-- For unit vectors `u`, `v`, `0 < δ`, and `t ∈ [-δ, δ]`, `smoothCorner p u v δ t` stays within
closed radius `δ` of the vertex `p`. -/
theorem smoothCorner_norm_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {δ t : ℝ} (hδ : 0 < δ)
    (ht1 : -δ ≤ t) (ht2 : t ≤ δ) : ‖smoothCorner p u v δ t - p‖ ≤ δ :=
  (smoothCorner_norm_sub_aux hu hv hδ ht1 ht2).trans (two_mul_cornerPhi_sub_le hδ ht1 ht2)

/-- For unit vectors `u`, `v`, `0 < δ`, and `t ∈ (-δ, δ)`, `smoothCorner p u v δ t` stays strictly
inside the open ball of radius `δ` around `p`. -/
theorem smoothCorner_norm_sub_lt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {δ t : ℝ} (hδ : 0 < δ)
    (ht1 : -δ < t) (ht2 : t < δ) : ‖smoothCorner p u v δ t - p‖ < δ :=
  (smoothCorner_norm_sub_aux hu hv hδ ht1.le ht2.le).trans_lt (two_mul_cornerPhi_sub_lt hδ ht1 ht2)

/-- Any real linear map `T` commutes with `smoothCorner`. -/
theorem smoothCorner_map {V : Type*} [AddCommGroup V] [Module ℝ V] (T : V →ₗ[ℝ] V)
    (p u v : V) (δ t : ℝ) : T (smoothCorner p u v δ t) = smoothCorner (T p) (T u) (T v) δ t := by
  simp [smoothCorner, map_add, map_smul]

/-- Time reversal identity `smoothCorner p u v δ (-t) = smoothCorner p (-v) (-u) δ t`. -/
theorem smoothCorner_neg {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p u v : V) (δ t : ℝ) : smoothCorner p u v δ (-t) = smoothCorner p (-v) (-u) δ t := by
  simp only [smoothCorner, cornerPhi_neg, smul_neg]; module

end SmoothCorner

section EquivariantExtension

private lemma exists_shift_mem_Ico {a T₀ : ℝ} (hT₀ : 0 < T₀) (t : ℝ) :
    ∃ k : ℤ, t - k * T₀ ∈ Set.Ico a (a + T₀) :=
  ⟨⌊(t - a) / T₀⌋, by linarith [(le_div_iff₀ hT₀).mp (Int.floor_le ((t - a) / T₀))],
    by linarith [(div_lt_iff₀ hT₀).mp (Int.lt_floor_add_one ((t - a) / T₀))]⟩

private lemma periodic_eq_iff_exists_int {V : Type*} {x : ℝ → V} {T₀ : ℝ} (hT₀ : 0 < T₀)
    (hper : Function.Periodic x T₀) (hinj : Set.InjOn x (Set.Ico 0 T₀)) (t₁ t₂ : ℝ) :
    x t₁ = x t₂ ↔ ∃ k : ℤ, t₁ = t₂ + k * T₀ := by
  constructor
  · intro heq; obtain ⟨k₁, hk₁⟩ := exists_shift_mem_Ico (a := 0) hT₀ t₁
    obtain ⟨k₂, hk₂⟩ := exists_shift_mem_Ico (a := 0) hT₀ t₂
    have hx₁ : x (t₁ - k₁ * T₀) = x t₁ := by
      simpa [sub_eq_add_neg, neg_mul] using hper.zsmul (-k₁) t₁
    have hx₂ : x (t₂ - k₂ * T₀) = x t₂ := by
      simpa [sub_eq_add_neg, neg_mul] using hper.zsmul (-k₂) t₂
    have hr := hinj (by simpa only [zero_add] using hk₁) (by simpa only [zero_add] using hk₂)
      (by rw [hx₁, hx₂, heq])
    exact ⟨k₁ - k₂, by push_cast; linarith⟩
  · rintro ⟨k, rfl⟩; simpa [zsmul_eq_mul] using hper.zsmul k t₂

private lemma range_eq_image_Icc_of_periodic {V : Type*} {x : ℝ → V} {T₀ : ℝ}
    (hT₀ : 0 < T₀) (hper : Function.Periodic x T₀) : Set.range x = x '' Set.Icc 0 T₀ := by
  ext y; refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨t, _, h⟩ ↦ ⟨t, h⟩⟩
  obtain ⟨k, hk⟩ := exists_shift_mem_Ico (a := 0) hT₀ t
  exact ⟨t - k * T₀, ⟨hk.1, hk.2.le.trans (by linarith)⟩,
    ht ▸ by simpa [sub_eq_add_neg, neg_mul] using hper.zsmul (-k) t⟩

private lemma exists_local_tangent_extension {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {T₀ : ℝ} (hT₀ : 0 < T₀) {x : ℝ → V}
    (hx_cd : ContDiff ℝ (⊤ : ℕ∞) x) (hx_per : Function.Periodic x T₀)
    (hx_deriv : ∀ t : ℝ, deriv x t ≠ 0) (hx_inj : Set.InjOn x (Set.Ico 0 T₀))
    {U : Set V} (hU_open : IsOpen U) (hJU : Set.range x ⊆ U) (t₀ : ℝ) :
    ∃ (r : ℝ) (w : V → V), 0 < r ∧ Metric.ball (x t₀) r ⊆ U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) w (Metric.ball (x t₀) r) ∧
      ∀ t : ℝ, x t ∈ Metric.ball (x t₀) r → w (x t) = deriv x t := by
  have hx_diff := hx_cd.differentiable (by simp)
  have hx_deriv_cd := (contDiff_infty_iff_deriv.mp (hx_cd : ContDiff ℝ ∞ x)).2
  let v₀ := deriv x t₀; let ℓ := innerSL ℝ v₀; let g : ℝ → ℝ := fun t ↦ ℓ (x t - x t₀)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := ℓ.contDiff.comp (hx_cd.sub contDiff_const)
  have hg_deriv : HasDerivAt g (‖v₀‖ ^ 2) t₀ := by
    have hcomp := ℓ.hasFDerivAt.comp_hasDerivAt t₀ ((hx_diff t₀).hasDerivAt.sub_const (x t₀))
    rwa [show ℓ v₀ = ‖v₀‖ ^ 2 by simp [ℓ]] at hcomp
  have hpos : 0 < ‖v₀‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hx_deriv t₀))
  let cEquiv : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.equivOfInverse
    (‖v₀‖ ^ 2 • ContinuousLinearMap.id ℝ ℝ) ((‖v₀‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    (fun r ↦ by simp [hpos.ne']) (fun r ↦ by simp [hpos.ne'])
  have hg_strict : HasStrictFDerivAt g (cEquiv : ℝ →L[ℝ] ℝ) t₀ :=
    (hg_cd.contDiffAt : ContDiffAt ℝ ∞ g t₀).hasStrictFDerivAt (by
      convert hg_deriv.hasFDerivAt using 1
      ext; simp [cEquiv, ContinuousLinearEquiv.equivOfInverse, smul_eq_mul, mul_comm]) (by simp)
  let φ := hg_strict.toOpenPartialHomeomorph g
  have hφ_src : t₀ ∈ φ.source := hg_strict.mem_toOpenPartialHomeomorph_source
  obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
    (φ.open_source.mem_nhds hφ_src)
    ((isOpen_ne.preimage
      (contDiff_infty_iff_deriv.mp (hg_cd : ContDiff ℝ ∞ g)).2.continuous).mem_nhds
        (show deriv g t₀ ≠ 0 by rw [hg_deriv.deriv]; exact hpos.ne'))
  let δ : ℝ := min (δ' / 2) (T₀ / 8)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ'_pos) (by positivity)
  have hδ_sub : Set.Ioo (t₀ - δ) (t₀ + δ) ⊆ φ.source ∩ {t | deriv g t ≠ 0} := fun t ht ↦
    hδ'_sub <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : δ < δ' := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ'_pos)
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let I : Set ℝ := φ.target ∩ φ.symm ⁻¹' Set.Ioo (t₀ - δ) (t₀ + δ)
  have h0I : (0 : ℝ) ∈ I := by
    have hgt0 : φ t₀ = 0 := by simp [φ, g]
    refine ⟨hgt0 ▸ φ.map_source hφ_src, ?_⟩
    simp only [Set.mem_preimage]; rw [← hgt0, φ.left_inv hφ_src]; exact ⟨by linarith, by linarith⟩
  have hx_not_far : x t₀ ∉ x '' Set.Icc (t₀ + δ / 2) (t₀ + T₀ - δ / 2) := by
    rintro ⟨s, hs, hxs⟩
    obtain ⟨k, hk⟩ := (periodic_eq_iff_exists_int hT₀ hx_per hx_inj s t₀).mp hxs
    have hk_pos : (0 : ℝ) < k := by
      by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonpos_of_nonneg hle hT₀.le, hs.1]
    have hk_lt : (k : ℝ) < 1 := by
      by_contra hge; push Not at hge; linarith [le_mul_of_one_le_left hT₀.le hge, hs.2]
    have : (0 : ℤ) < k ∧ k < 1 := ⟨Int.cast_pos.mp hk_pos, Int.cast_lt.mp (by simpa using hk_lt)⟩
    omega
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
    (Filter.inter_mem (hU_open.mem_nhds (hJU ⟨t₀, rfl⟩))
      ((isCompact_Icc.image hx_cd.continuous).isClosed.isOpen_compl.mem_nhds hx_not_far))
    (((φ.continuousOn_invFun.isOpen_inter_preimage φ.open_target isOpen_Ioo).preimage
      (ℓ.continuous.comp
        (continuous_id.sub continuous_const : Continuous fun y : V ↦ y - x t₀))).mem_nhds
      (show ℓ (x t₀ - x t₀) ∈ I by simpa using h0I))
  refine ⟨r, fun y ↦ deriv x (φ.symm (ℓ (y - x t₀))), hr_pos,
    fun y hy ↦ (hr_sub hy).1.1, fun y hy ↦ ?_, fun t ht ↦ ?_⟩
  · have hyI : ℓ (y - x t₀) ∈ I := (hr_sub hy).2
    have hds : HasDerivAt φ (deriv g (φ.symm (ℓ (y - x t₀)))) (φ.symm (ℓ (y - x t₀))) :=
      ((hg_cd.differentiable (by simp)) _).hasDerivAt
    exact (hx_deriv_cd.contDiffAt.comp y ((φ.contDiffAt_symm_deriv (hδ_sub hyI.2).2 hyI.1 hds
      (hg_cd.contDiffAt : ContDiffAt ℝ ∞ g _)).comp y
      (ℓ.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt)).contDiffWithinAt
  · obtain ⟨k, hk⟩ := exists_shift_mem_Ico (a := t₀ - δ / 2) hT₀ t; let s : ℝ := t - k * T₀
    have hs_eq : x s = x t := by simpa [s, sub_eq_add_neg, neg_mul] using hx_per.zsmul (-k) t
    have hs_lt : s < t₀ + δ / 2 := by
      by_contra hge; push Not at hge; exact (hr_sub ht).1.2 ⟨s, ⟨hge, by linarith [hk.2]⟩, hs_eq⟩
    have hsymm : φ.symm (ℓ (x t - x t₀)) = s := by
      rw [show ℓ (x t - x t₀) = φ s from by rw [← hs_eq]; rfl,
        φ.left_inv (hδ_sub ⟨by linarith [hk.1], by linarith⟩).1]
    dsimp only; rw [hsymm]
    have hper_shift : (fun u ↦ x (u - k * T₀)) = x := by
      ext u; simpa [sub_eq_add_neg, neg_mul] using hx_per.zsmul (-k) u
    have h1 : HasDerivAt (fun u ↦ x (u - k * T₀)) (deriv x s) t := by
      have hs0 := (hx_diff s).hasDerivAt.scomp t ((hasDerivAt_id t).sub_const (k * T₀))
      rwa [one_smul] at hs0
    rw [hper_shift] at h1; exact h1.unique (hx_diff t).hasDerivAt

private lemma exists_equivariant_tangent_extension_inner {Γ V : Type*} [Group Γ] [Finite Γ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ρ : Representation ℝ Γ V} (hisom : ∀ γ : Γ, Isometry (ρ γ))
    {H : Subgroup Γ} {T₀ : ℝ} (hT₀ : 0 < T₀) {x : ℝ → V}
    (hx_cd : ContDiff ℝ (⊤ : ℕ∞) x) (hx_per : Function.Periodic x T₀)
    (hx_deriv : ∀ t : ℝ, deriv x t ≠ 0) (hx_inj : Set.InjOn x (Set.Ico 0 T₀))
    (hx_H : ∀ h ∈ H, ∃ θ : ℝ, ∀ t : ℝ, ρ h (x t) = x (t + θ))
    (hx_notH : ∀ γ : Γ, γ ∉ H → Disjoint (ρ γ '' Set.range x) (Set.range x)) :
    ∃ f : V → V, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ IsRepEquivariant ρ f ∧
      ∀ t : ℝ, f (x t) = deriv x t := by
  classical
  let _ : Fintype Γ := Fintype.ofFinite Γ; let J : Set V := Set.range x
  have hJ_comp : IsCompact J := by
    rw [show J = x '' Set.Icc 0 T₀ from range_eq_image_Icc_of_periodic hT₀ hx_per]
    exact isCompact_Icc.image hx_cd.continuous
  let J' : Set V := ⋃ γ ∈ Finset.univ.filter (· ∉ H), (fun y ↦ ρ γ y) '' J
  have hJ'_comp : IsCompact J' :=
    Finset.isCompact_biUnion _ fun γ _ ↦ hJ_comp.image (hisom γ).continuous
  have hJJ' : Disjoint J J' := by
    rw [Set.disjoint_left]; intro y hyJ hyJ'
    simp only [J', Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
      at hyJ'
    rcases hyJ' with ⟨γ, hγ, hy⟩; exact Set.disjoint_left.mp (hx_notH γ hγ) hy hyJ
  choose r_fn w_fn hr_pos hr_U hw_cd hw_eq using fun t₀ ↦ exists_local_tangent_extension
    hT₀ hx_cd hx_per hx_deriv hx_inj hJ'_comp.isClosed.isOpen_compl hJJ'.subset_compl_right t₀
  obtain ⟨S_idx, hS_cov⟩ := hJ_comp.elim_finite_subcover
    (fun t₀ ↦ Metric.ball (x t₀) (r_fn t₀ / 3)) (fun _ ↦ Metric.isOpen_ball)
    fun _ ⟨t₀, ht₀⟩ ↦
      Set.mem_iUnion.mpr ⟨t₀, ht₀ ▸ Metric.mem_ball_self (by positivity [hr_pos t₀])⟩
  let idx := (S_idx : Finset ℝ)
  let χ_bump : ∀ t₀ : ℝ, ContDiffBump (x t₀) := fun t₀ ↦
    { rIn := r_fn t₀ / 3, rOut := r_fn t₀ / 2
      rIn_pos := by positivity [hr_pos t₀], rIn_lt_rOut := by linarith [hr_pos t₀] }
  let χ : ℝ → V → ℝ := fun t₀ ↦ χ_bump t₀
  have hχ_supp : ∀ t₀, Function.support (χ t₀) = Metric.ball (x t₀) (r_fn t₀ / 2) :=
    fun t₀ ↦ ContDiffBump.support_eq _
  have hterm_cd : ∀ t₀, ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ χ t₀ y • w_fn t₀ y) := fun t₀ ↦ by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hy : y ∈ Metric.ball (x t₀) (r_fn t₀)
    · exact (ContDiffBump.contDiff _).contDiffAt.smul
        ((hw_cd t₀).contDiffAt (Metric.isOpen_ball.mem_nhds hy))
    · have hnotin : y ∉ Metric.closedBall (x t₀) (r_fn t₀ / 2) := by
        rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hy; linarith [hr_pos t₀]
      refine (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
      filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds hnotin] with z hz
      have hz_supp : z ∉ Function.support (χ t₀) := by
        rw [hχ_supp, Metric.mem_ball]; rw [Set.mem_compl_iff, Metric.mem_closedBall] at hz; linarith
      rw [Function.notMem_support.mp hz_supp, zero_smul]
  let S : V → ℝ := fun y ↦ ∑ t₀ ∈ idx, χ t₀ y
  have hS_cd : ContDiff ℝ (⊤ : ℕ∞) S := ContDiff.sum fun t₀ _ ↦ ContDiffBump.contDiff _
  have hS_ge_one : ∀ y ∈ J, 1 ≤ S y := fun y hy ↦ by
    rcases Set.mem_iUnion₂.mp (hS_cov hy) with ⟨t₀, ht₀, hyb⟩
    exact (ContDiffBump.one_of_mem_closedBall _ (Metric.ball_subset_closedBall hyb)).symm.trans_le
      (Finset.single_le_sum (fun i _ ↦ (χ_bump i).nonneg (x := y)) ht₀)
  let w : V → V := fun y ↦ if 1 / 8 < S y then
    (Real.smoothTransition (4 * S y - 1) / S y) • ∑ t₀ ∈ idx, χ t₀ y • w_fn t₀ y else 0
  have hw_cd_all : ContDiff ℝ (⊤ : ℕ∞) w := by
    rw [contDiff_iff_contDiffAt]; intro y
    rcases lt_or_ge (S y) (1 / 4) with hy | hy
    · refine (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.preimage hS_cd.continuous).mem_nhds hy] with z hz
      dsimp only [w, Pi.zero_apply]; split_ifs
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith [show S z < 1 / 4 from hz])]; simp
      · rfl
    · have hgt : 1 / 8 < S y := by linarith
      have heq : w =ᶠ[𝓝 y] fun z ↦
          (Real.smoothTransition (4 * S z - 1) / S z) • ∑ t₀ ∈ idx, χ t₀ z • w_fn t₀ z := by
        filter_upwards [(isOpen_Ioi.preimage hS_cd.continuous).mem_nhds hgt] with z hz
        dsimp only [w]; rw [ite_eq_left_iff]; exact fun hnot ↦ absurd hz hnot
      exact (((Real.smoothTransition.contDiff.comp ((contDiff_const.mul hS_cd).sub
        contDiff_const)).contDiffAt.div hS_cd.contDiffAt (by linarith)).smul
        (ContDiff.sum fun t₀ _ ↦ hterm_cd t₀).contDiffAt).congr_of_eventuallyEq heq
  have hw_supp_U : ∀ y, y ∉ J'ᶜ → w y = 0 := fun y hyU ↦ by
    have hchi0 : ∀ t₀, χ t₀ y = 0 := fun t₀ ↦ by
      by_contra hne; exact hyU (hr_U t₀ (Metric.ball_subset_ball (by linarith [hr_pos t₀])
        ((hχ_supp t₀) ▸ Function.mem_support.mpr hne)))
    simp [w, S, hchi0]
  have hw_compact : HasCompactSupport w := by
    refine HasCompactSupport.of_support_subset_isCompact
      (idx.isCompact_biUnion fun t₀ _ ↦ isCompact_closedBall (x t₀) (r_fn t₀ / 2)) fun y hy ↦ ?_
    by_contra hyK; exact hy (by simp [w, S, Finset.sum_eq_zero fun t₀ ht₀ ↦ by
      by_contra hne; exact hyK (Set.mem_biUnion ht₀ (Metric.ball_subset_closedBall
        ((hχ_supp t₀) ▸ Function.mem_support.mpr hne)))])
  have hw_on_J : ∀ t : ℝ, w (x t) = deriv x t := fun t ↦ by
    have hS1 : 1 ≤ S (x t) := hS_ge_one (x t) ⟨t, rfl⟩
    have hsum : ∑ t₀ ∈ idx, χ t₀ (x t) • w_fn t₀ (x t) = S (x t) • deriv x t := by
      rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun t₀ _ ↦ ?_
      by_cases h0 : χ t₀ (x t) = 0; · simp [h0]
      · rw [hw_eq t₀ t (Metric.ball_subset_ball (by linarith [hr_pos t₀])
          ((hχ_supp t₀) ▸ Function.mem_support.mpr h0))]
    simp only [w, show 1 / 8 < S (x t) by linarith, ↓reduceIte,
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * S (x t) - 1), hsum, smul_smul]
    rw [one_div, inv_mul_cancel₀ (by linarith), one_smul]
  let cH : ℝ := (Nat.card H : ℝ)⁻¹; let f : V → V := fun y ↦ cH • ∑ g : Γ, ρ g (w (ρ g⁻¹ y))
  refine ⟨f, ContDiff.const_smul cH (ContDiff.sum fun g _ ↦
      (ρ g).toContinuousLinearMap.contDiff.comp (hw_cd_all.comp
        (ρ g⁻¹).toContinuousLinearMap.contDiff)), ?_, ?_, ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion fun g ↦ hw_compact.isCompact.image (hisom g).continuous) fun y hy ↦ ?_
    by_contra hyK; apply hy; simp [f, fun g : Γ ↦ by
      by_contra hne; exact hyK (Set.mem_iUnion.mpr ⟨g, ρ g⁻¹ y,
        subset_tsupport w (Function.mem_support.mpr hne), by simp⟩)]
  · rw [isRepEquivariant_iff]; intro γ y; dsimp only [f]; rw [map_smul, map_sum]; congr 1
    refine (Fintype.sum_equiv (Equiv.mulLeft γ) _ _ fun g ↦ ?_).symm
    change ρ γ (ρ g (w (ρ g⁻¹ y))) = ρ (γ * g) (w (ρ (γ * g)⁻¹ (ρ γ y)))
    have harg : ρ (γ * g)⁻¹ (ρ γ y) = ρ g⁻¹ y := by
      rw [mul_inv_rev, map_mul]; change ρ g⁻¹ (ρ γ⁻¹ (ρ γ y)) = ρ g⁻¹ y; congr 1; simp
    rw [harg, map_mul, mul_apply_eq_comp]
  · intro t; have hx_diff : Differentiable ℝ x := hx_cd.differentiable (by simp)
    have hsplit : ∑ g : Γ, ρ g (w (ρ g⁻¹ (x t))) =
        (∑ g ∈ Finset.univ.filter (· ∈ H), ρ g (w (ρ g⁻¹ (x t)))) +
          ∑ g ∈ Finset.univ.filter (· ∉ H), ρ g (w (ρ g⁻¹ (x t))) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ H) _).symm
    have hnotH_sum : ∑ g ∈ Finset.univ.filter (· ∉ H), ρ g (w (ρ g⁻¹ (x t))) = 0 := by
      refine Finset.sum_eq_zero fun g hg ↦ ?_
      have hg_not := (Finset.mem_filter.mp hg).2
      have hmemJ' : ρ g⁻¹ (x t) ∈ J' := by
        simp only [J', Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
        exact ⟨g⁻¹, fun h ↦ hg_not (by simpa using H.inv_mem h), x t, ⟨t, rfl⟩, rfl⟩
      rw [hw_supp_U _ (by simp [hmemJ']), map_zero]
    have hH_sum : ∑ g ∈ Finset.univ.filter (· ∈ H), ρ g (w (ρ g⁻¹ (x t))) =
        (Nat.card H : ℝ) • deriv x t := by
      have hterm : ∀ g ∈ Finset.univ.filter (· ∈ H), ρ g (w (ρ g⁻¹ (x t))) = deriv x t := by
        intro g hg; obtain ⟨θ, hθ⟩ := hx_H g (Finset.mem_filter.mp hg).2
        have hinv : ρ g⁻¹ (x t) = x (t - θ) := by
          have h1 := congrArg (ρ g⁻¹) (hθ (t - θ)); rw [sub_add_cancel] at h1
          have h2 : ρ g⁻¹ (ρ g (x (t - θ))) = x (t - θ) := by simp
          rw [h2] at h1; exact h1.symm
        rw [hinv, hw_on_J (t - θ)]
        have hcomp : (fun s ↦ ρ g (x (s - θ))) = x := by ext s; rw [hθ (s - θ), sub_add_cancel]
        have hs : HasDerivAt (fun s ↦ x (s - θ)) (deriv x (t - θ)) t := by
          have hs0 := (hx_diff (t - θ)).hasDerivAt.scomp t ((hasDerivAt_id t).sub_const θ)
          rwa [one_smul] at hs0
        have hd1 : HasDerivAt (fun s ↦ ρ g (x (s - θ)))
            ((ρ g).toContinuousLinearMap (deriv x (t - θ))) t :=
          (ρ g).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hs
        rw [hcomp] at hd1; exact hd1.unique (hx_diff t).hasDerivAt
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        show (Finset.univ.filter (· ∈ H)).card = Nat.card H by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype], ← Nat.cast_smul_eq_nsmul ℝ]
    dsimp only [f, cH]; rw [hsplit, hH_sum, hnotH_sum, add_zero, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.card_pos : 0 < Nat.card H).ne'), one_smul]

/-- Every smooth $H$-equivariant periodic embedded curve whose image is disjoint from its
$\Gamma \setminus H$-translates extends to a compactly supported $C^\infty$ $\Gamma$-equivariant
vector field realizing the curve as an ODE solution. -/
theorem exists_equivariant_tangent_extension {Γ V : Type*} [Group Γ] [Finite Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ρ : Representation ℝ Γ V} {H : Subgroup Γ} {T₀ : ℝ} (hT₀ : 0 < T₀) {x : ℝ → V}
    (hx_cd : ContDiff ℝ (⊤ : ℕ∞) x) (hx_per : Function.Periodic x T₀)
    (hx_deriv : ∀ t : ℝ, deriv x t ≠ 0) (hx_inj : Set.InjOn x (Set.Ico 0 T₀))
    (hx_H : ∀ h ∈ H, ∃ θ : ℝ, ∀ t : ℝ, ρ h (x t) = x (t + θ))
    (hx_notH : ∀ γ : Γ, γ ∉ H → Disjoint (ρ γ '' Set.range x) (Set.range x)) :
    ∃ f : V → V, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ IsRepEquivariant ρ f ∧
      ∀ t : ℝ, f (x t) = deriv x t := by
  obtain ⟨m⟩ := exists_equivariantInnerSpace ρ
  let y : ℝ → m.Carrier := fun t ↦ m.equiv (x t)
  have hy_cd := m.equiv.toContinuousLinearMap.contDiff.comp hx_cd
  have hy_diff := hx_cd.differentiable (by simp)
  have hy_deriv_eq : ∀ t : ℝ, deriv y t = m.equiv (deriv x t) := fun t ↦
    (m.equiv.hasFDerivAt.comp_hasDerivAt t (hy_diff t).hasDerivAt).deriv
  have hy_notH : ∀ γ : Γ, γ ∉ H → Disjoint (m.rep γ '' Set.range y) (Set.range y) := by
    intro γ hγ; rw [Set.disjoint_left]; rintro z ⟨_, ⟨t₁, rfl⟩, rfl⟩ ⟨t₂, ht₂⟩
    exact Set.disjoint_left.mp (hx_notH γ hγ)
      ⟨x t₁, ⟨t₁, rfl⟩, m.equiv.injective (by simpa [y, m.equiv_apply] using ht₂.symm)⟩ ⟨t₂, rfl⟩
  obtain ⟨g, hg_cd, hg_supp, hg_eq, hg_xt⟩ := exists_equivariant_tangent_extension_inner
    m.isometry hT₀ hy_cd (fun t ↦ by simp [hx_per t])
    (fun t ↦ by
      change deriv y t ≠ 0; rw [hy_deriv_eq t]
      exact fun h ↦ hx_deriv t (m.equiv.injective (by simpa using h)))
    (fun _ ht₁ _ ht₂ h ↦ hx_inj ht₁ ht₂ (m.equiv.injective h))
    (fun h hh ↦ let ⟨θ, hθ⟩ := hx_H h hh; ⟨θ, fun t ↦ by simp [← m.equiv_apply, hθ t]⟩) hy_notH
  let f : V → V := fun v ↦ m.equiv.symm (g (m.equiv v))
  refine ⟨f, m.equiv.symm.toContinuousLinearMap.contDiff.comp
      (hg_cd.comp m.equiv.toContinuousLinearMap.contDiff),
    (hg_supp.comp_homeomorph m.equiv.toHomeomorph).comp_left (by simp),
    (isRepEquivariant_iff_of_linearEquiv m.equiv.toLinearEquiv m.equiv_apply f).mpr
      (by simpa [f] using hg_eq),
    fun t ↦ by
      have h := congrArg m.equiv.symm (hg_xt t)
      change m.equiv.symm (g (y t)) = m.equiv.symm (deriv y t) at h
      rw [hy_deriv_eq t] at h; simpa [f, y] using h⟩

end EquivariantExtension

end PaperLib.Dynamics
