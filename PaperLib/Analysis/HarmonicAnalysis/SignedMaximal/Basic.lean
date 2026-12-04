module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Signed One-Dimensional Hardy–Littlewood Maximal Operators

This module develops the one-dimensional **signed** (without absolute value) uncentered and
centered Hardy–Littlewood maximal operators on `ℝ` with respect to Lebesgue measure. Unlike
`TauCeti.maximalFunction` (which averages `‖f y‖ₑ` into `ℝ≥0∞`), signed averages take negative
values and `+∞`, so `eSignedMaximal1D` and `eCenteredSignedMaximal1D` take values in `EReal`
(avoiding totalized `0` defaults), with real projections `signedMaximal1D` and
`centeredSignedMaximal1D` via `EReal.toReal`.

## Main definitions

* `PaperLib.MeasureTheory.intervalAvg`: signed interval average `(b - a)⁻¹ * ∫ y in a..b, f y`
  (totalized to `0` when `a = b`).
* `PaperLib.MeasureTheory.eSignedMaximal1D`, `PaperLib.MeasureTheory.signedMaximal1D`:
  extended (`EReal`) and real uncentered signed 1D Hardy–Littlewood maximal operators.
* `PaperLib.MeasureTheory.eCenteredSignedMaximal1D`,
  `PaperLib.MeasureTheory.centeredSignedMaximal1D`: extended (`EReal`) and real centered signed
  1D Hardy–Littlewood maximal operators.
* `PaperLib.MeasureTheory.asymHat`: canonical asymmetric hat profile (`A * x` on `(-∞, 0]`,
  `-B * x` on `(0, ∞)`).
* `PaperLib.MeasureTheory.doubleBump`: symmetric shift-`s` double-bump construction
  `x ↦ g (x + s) + g (x - s)`.

## Main results

* `PaperLib.MeasureTheory.intervalAvg_convex_comb`,
  `PaperLib.MeasureTheory.intervalAvg_le_max_split`,
  `PaperLib.MeasureTheory.continuousAt_intervalAvg_right`,
  `PaperLib.MeasureTheory.tendsto_intervalAvg_centered_of_continuousAt`: symmetry, linearity,
  monotonicity, a.e. congruence, affine change of variables, convex splitting, and endpoint
  continuity for `PaperLib.MeasureTheory.intervalAvg`.
* `PaperLib.MeasureTheory.signedMaximal1D_mono_ae`,
  `PaperLib.MeasureTheory.intervalAvg_le_eSignedMaximal1D_of_mem_Icc`,
  `PaperLib.MeasureTheory.eSignedMaximal1D_eq_iSup_ne`,
  `PaperLib.MeasureTheory.eSignedMaximal1D_eq_iSup_nonpos_of_antitoneOn`,
  `PaperLib.MeasureTheory.antitoneOn_eSignedMaximal1D_Ici`,
  `PaperLib.MeasureTheory.monotoneOn_eSignedMaximal1D_Iic`,
  `PaperLib.MeasureTheory.eSignedMaximal1D_eq_restricted_of_even_antitoneOn`,
  `PaperLib.MeasureTheory.signedMaximal1D_eq_restricted_of_even_antitoneOn_of_pos`,
  `PaperLib.MeasureTheory.signedMaximal1D_eq_restricted_of_even_antitoneOn_of_neg`: closed-endpoint
  extension, one-sided representation, unimodal reductions, and even radially-decreasing
  restriction identities.
* `PaperLib.MeasureTheory.eCenteredSignedMaximal1D_le_eSignedMaximal1D`,
  `PaperLib.MeasureTheory.le_eCenteredSignedMaximal1D_of_continuousAt`,
  `PaperLib.MeasureTheory.centeredSignedMaximal1D_eq_of_concave`: comparison between centered and
  uncentered operators, continuity lower bound, and concave fixed-point identity.
* `PaperLib.MeasureTheory.signedMaximal1D_asymHat_of_pos`,
  `PaperLib.MeasureTheory.deriv_signedMaximal1D_asymHat_perturbation_ge`,
  `PaperLib.MeasureTheory.eSignedMaximal1D_doubleBump_of_mem_Icc_neg_zero`,
  `PaperLib.MeasureTheory.sSup_centered_gt_mul_lt_centeredSignedMaximal1D_neg_abs`: exact
  asymmetric-hat formula, derivative perturbation amplification, double-bump local reduction,
  centered radius-restriction failure on `t ↦ -|t|`, and separation witnesses.

## References

* G. H. Hardy and J. E. Littlewood, *A maximal theorem with function-theoretic applications*,
  Acta Math. 54 (1930), 81–116, `doi:10.1007/bf02547518`.
* A. Melas, *The best constant for the centered Hardy–Littlewood maximal inequality*,
  Ann. of Math. (2) 157 (2003), no. 2, 647–688, `doi:10.4007/annals.2003.157.647`.
* C. Muscalu and W. Schlag, *Classical and Multilinear Harmonic Analysis*,
  Cambridge University Press, 2013, `doi:10.1017/cbo9781139047081`.
* D. J. H. Garling, *Inequalities: A Journey into Linear Analysis*,
  Cambridge University Press, 2007, `doi:10.1017/cbo9780511755217`.
-/

public section

namespace PaperLib.MeasureTheory

open Set Filter Topology _root_.MeasureTheory intervalIntegral

/-! ### Private integration helpers -/

private lemma locInt_intervalIntegrable {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  ⟨(LocallyIntegrable.integrableOn_isCompact hf isCompact_Icc).mono_set Ioc_subset_Icc_self,
   (LocallyIntegrable.integrableOn_isCompact hf isCompact_Icc).mono_set Ioc_subset_Icc_self⟩

private lemma ae_mem_Ioo_of_uIoc {a b : ℝ} (hab : a < b) :
    ∀ᵐ y ∂volume, y ∈ Set.uIoc a b → y ∈ Set.Ioo a b := by
  have hb : ({b} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; exact measure_singleton b
  filter_upwards [hb] with y hy hmem
  exact ⟨(Set.uIoc_of_le hab.le ▸ hmem).1, lt_of_le_of_ne (Set.uIoc_of_le hab.le ▸ hmem).2 hy⟩

private lemma ae_Icc_of_uIoc {a b : ℝ} (hab : a < b) {P : ℝ → Prop}
    (h : ∀ᵐ y ∂volume, y ∈ Set.uIoc a b → P y) : ∀ᵐ y ∂volume.restrict (Set.Icc a b), P y := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have ha : ({a} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; exact measure_singleton a
  filter_upwards [h, ha] with y hy hya hmem
  exact hy (Set.uIoc_of_le hab.le ▸ ⟨lt_of_le_of_ne hmem.1 (Ne.symm hya), hmem.2⟩)

/-! ### Signed interval averages -/

section IntervalAvg

/-- The signed interval average `(b - a)⁻¹ * ∫ y in a..b, f y` (taking `0` when `a = b`). -/
noncomputable def intervalAvg (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (b - a)⁻¹ * ∫ y in a..b, f y

/-- Pointwise evaluation formula for `intervalAvg f a b`. -/
theorem intervalAvg_apply (f : ℝ → ℝ) (a b : ℝ) :
    intervalAvg f a b = (b - a)⁻¹ * ∫ y in a..b, f y := by rfl

/-- Multiplying `intervalAvg f a b` by `b - a` recovers `∫ y in a..b, f y` for all `a, b : ℝ`. -/
theorem mul_intervalAvg (f : ℝ → ℝ) (a b : ℝ) :
    (b - a) * intervalAvg f a b = ∫ y in a..b, f y := by
  by_cases h : a = b
  · subst h; simp [intervalAvg]
  · rw [intervalAvg, mul_inv_cancel_left₀ (sub_ne_zero.mpr (Ne.symm h))]

/-- `intervalAvg f a b` is symmetric in its endpoints `a` and `b` for all `a, b : ℝ`. -/
theorem intervalAvg_symm (f : ℝ → ℝ) (a b : ℝ) : intervalAvg f a b = intervalAvg f b a := by
  rw [intervalAvg, intervalAvg, intervalIntegral.integral_symm a b, ← neg_sub b a,
    inv_neg, neg_mul_neg]

@[simp, grind =] theorem intervalAvg_self (f : ℝ → ℝ) (a : ℝ) : intervalAvg f a a = 0 := by
  simp [intervalAvg]

@[simp, grind =] theorem intervalAvg_zero (a b : ℝ) :
    intervalAvg (fun _ ↦ (0 : ℝ)) a b = 0 := by simp [intervalAvg]

@[simp] theorem intervalAvg_const {a b : ℝ} (c : ℝ) (hab : a ≠ b) :
    intervalAvg (fun _ ↦ c) a b = c := by
  rw [intervalAvg, intervalIntegral.integral_const, smul_eq_mul,
    inv_mul_cancel_left₀ (sub_ne_zero.mpr hab.symm)]

@[simp] theorem intervalAvg_neg (f : ℝ → ℝ) (a b : ℝ) :
    intervalAvg (fun y ↦ -f y) a b = -intervalAvg f a b := by
  rw [intervalAvg, intervalAvg, intervalIntegral.integral_neg, mul_neg]

@[simp] theorem intervalAvg_const_mul (c : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    intervalAvg (fun y ↦ c * f y) a b = c * intervalAvg f a b := by
  rw [intervalAvg, intervalAvg, intervalIntegral.integral_const_mul]; ring

/-- Additivity of `intervalAvg` on interval-integrable maps. -/
theorem intervalAvg_add {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    intervalAvg (fun y ↦ f y + g y) a b = intervalAvg f a b + intervalAvg g a b := by
  rw [intervalAvg, intervalAvg, intervalAvg, intervalIntegral.integral_add hf hg, mul_add]

/-- Adding a constant `c` shifts `intervalAvg` by `c` whenever `a ≠ b`. -/
theorem intervalAvg_add_const {f : ℝ → ℝ} {a b : ℝ} (c : ℝ) (hab : a ≠ b)
    (hf : IntervalIntegrable f volume a b) :
    intervalAvg (fun y ↦ f y + c) a b = intervalAvg f a b + c := by
  rw [intervalAvg_add hf intervalIntegrable_const, intervalAvg_const c hab]

/-- Congruence of `intervalAvg` under a.e. equality on `Set.uIoc a b`. -/
theorem intervalAvg_congr_ae_uIoc {f g : ℝ → ℝ} {a b : ℝ}
    (hfg : ∀ᵐ y ∂volume, y ∈ Set.uIoc a b → f y = g y) : intervalAvg f a b = intervalAvg g a b := by
  rw [intervalAvg, intervalAvg, intervalIntegral.integral_congr_ae hfg]

/-- Almost-everywhere congruence for `intervalAvg`. -/
theorem intervalAvg_congr_ae {f g : ℝ → ℝ} {a b : ℝ} (hfg : f =ᵐ[volume] g) :
    intervalAvg f a b = intervalAvg g a b := intervalAvg_congr_ae_uIoc (hfg.mono fun _ hy _ ↦ hy)

/-- Monotonicity of `intervalAvg` under an a.e. inequality on `Set.uIoc a b` (any `a, b : ℝ`). -/
theorem intervalAvg_mono_ae {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (hfg : ∀ᵐ y ∂volume, y ∈ Set.uIoc a b → f y ≤ g y) :
    intervalAvg f a b ≤ intervalAvg g a b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [intervalAvg, intervalAvg]
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_ae_restrict hab.le hf hg (ae_Icc_of_uIoc hab hfg))
      (inv_nonneg.mpr (sub_nonneg.mpr hab.le))
  · simp
  · rw [intervalAvg_symm f a b, intervalAvg_symm g a b, intervalAvg, intervalAvg]
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_ae_restrict hba.le hf.symm hg.symm
        (ae_Icc_of_uIoc hba (hfg.mono fun _ hy hm ↦ hy (Set.uIoc_comm a b ▸ hm))))
      (inv_nonneg.mpr (sub_nonneg.mpr hba.le))

/-- Pointwise monotonicity of `intervalAvg` on `Set.uIcc a b`. -/
theorem intervalAvg_mono {f g : ℝ → ℝ} {a b : ℝ} (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b) (hfg : ∀ y ∈ Set.uIcc a b, f y ≤ g y) :
    intervalAvg f a b ≤ intervalAvg g a b :=
  intervalAvg_mono_ae hf hg (ae_of_all _ fun y hy ↦ hfg y (Set.uIoc_subset_uIcc hy))

/-- Constant upper bound on `Set.uIcc a b` transfers to `intervalAvg` when `a ≠ b`. -/
theorem intervalAvg_le_const {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≠ b)
    (hf : IntervalIntegrable f volume a b) (hfc : ∀ y ∈ Set.uIcc a b, f y ≤ c) :
    intervalAvg f a b ≤ c := by
  simpa [intervalAvg_const c hab] using intervalAvg_mono hf intervalIntegrable_const hfc

/-- Constant lower bound on `Set.uIcc a b` transfers to `intervalAvg` when `a ≠ b`. -/
theorem const_le_intervalAvg {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≠ b)
    (hf : IntervalIntegrable f volume a b) (hcf : ∀ y ∈ Set.uIcc a b, c ≤ f y) :
    c ≤ intervalAvg f a b := by
  simpa [intervalAvg_const c hab] using intervalAvg_mono intervalIntegrable_const hf hcf

/-- Reflection change-of-variables formula for `intervalAvg`. -/
theorem intervalAvg_comp_neg (f : ℝ → ℝ) (a b : ℝ) :
    intervalAvg (fun t ↦ f (-t)) a b = intervalAvg f (-b) (-a) := by
  rw [intervalAvg, intervalAvg, intervalIntegral.integral_comp_neg]; congr 1; ring_nf

/-- Translation change-of-variables formula for `intervalAvg`. -/
theorem intervalAvg_comp_add (f : ℝ → ℝ) (c a b : ℝ) :
    intervalAvg (fun t ↦ f (t + c)) a b = intervalAvg f (a + c) (b + c) := by
  rw [intervalAvg, intervalAvg, intervalIntegral.integral_comp_add_right]; congr 1; ring_nf

/-- Dilation change-of-variables formula for `intervalAvg` with nonzero factor `c`. -/
theorem intervalAvg_comp_mul (f : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    intervalAvg (fun t ↦ f (c * t)) a b = intervalAvg f (c * a) (c * b) := by
  rw [intervalAvg, intervalAvg, intervalIntegral.integral_comp_mul_left f hc,
    smul_eq_mul, ← mul_assoc]
  congr 1; rw [← mul_sub c b a, mul_inv, mul_comm]

/-- Convex-combination identity for `intervalAvg` across a split point `a < m < b`. -/
theorem intervalAvg_convex_comb {f : ℝ → ℝ} {a m b : ℝ} (ham : a < m) (hmb : m < b)
    (h1 : IntervalIntegrable f volume a m) (h2 : IntervalIntegrable f volume m b) :
    intervalAvg f a b =
      (m - a) / (b - a) * intervalAvg f a m + (b - m) / (b - a) * intervalAvg f m b := by
  rw [intervalAvg, ← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    ← mul_intervalAvg f a m, ← mul_intervalAvg f m b]
  field_simp [(sub_ne_zero.mpr (ham.trans hmb).ne')]

/-- Maximum splitting inequality for `intervalAvg` across `a < m < b`. -/
theorem intervalAvg_le_max_split {f : ℝ → ℝ} {a m b : ℝ} (ham : a < m) (hmb : m < b)
    (h1 : IntervalIntegrable f volume a m) (h2 : IntervalIntegrable f volume m b) :
    intervalAvg f a b ≤ max (intervalAvg f a m) (intervalAvg f m b) := by
  rw [intervalAvg_convex_comb ham hmb h1 h2]
  have hba : 0 < b - a := sub_pos.mpr (ham.trans hmb)
  have hsum : (m - a) / (b - a) + (b - m) / (b - a) = 1 := by field_simp [hba.ne']; ring
  set M := max (intervalAvg f a m) (intervalAvg f m b)
  calc (m - a) / (b - a) * intervalAvg f a m + (b - m) / (b - a) * intervalAvg f m b
      ≤ (m - a) / (b - a) * M + (b - m) / (b - a) * M := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = M := by rw [← add_mul, hsum, one_mul]

/-- Right-endpoint continuity of `intervalAvg f a ·` for locally integrable `f` away from `a`. -/
theorem continuousAt_intervalAvg_right {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    {a b : ℝ} (hab : a ≠ b) : ContinuousAt (fun t ↦ intervalAvg f a t) b :=
  ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hab.symm)).mul
    (intervalIntegral.continuous_primitive (locInt_intervalIntegrable hf) a).continuousAt

/-- Left-endpoint continuity of `intervalAvg f · b` for locally integrable `f` away from `b`. -/
theorem continuousAt_intervalAvg_left {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    {a b : ℝ} (hab : a ≠ b) : ContinuousAt (fun t ↦ intervalAvg f t b) a := by
  rw [show (fun t ↦ intervalAvg f t b) = (fun t ↦ intervalAvg f b t) from
    funext fun t ↦ intervalAvg_symm f t b]
  exact continuousAt_intervalAvg_right hf hab.symm

/-- Centered averages converge to `f x` as `r → 0⁺` at any continuity point of `f ∈ L¹_loc`. -/
theorem tendsto_intervalAvg_centered_of_continuousAt {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) {x : ℝ} (hfc : ContinuousAt f x) :
    Tendsto (fun r ↦ intervalAvg f (x - r) (x + r)) (𝓝[>] 0) (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hfc (ε / 2) (half_pos hε)
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hδ)] with r hr hr_mem
  have hr_pos : 0 < r := Set.mem_Ioi.mp hr_mem
  have hr_lt : r < δ := by
    have : |r| < δ / 2 := by simpa [Real.dist_eq] using hr
    linarith [abs_of_pos hr_pos]
  have hint := locInt_intervalIntegrable hf (x - r) (x + r)
  have hpt : ∀ y ∈ Set.uIcc (x - r) (x + r), |f y - f x| < ε / 2 := fun y hy ↦ by
    rw [Set.uIcc_of_le (by linarith)] at hy
    simpa [Real.dist_eq] using hball (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
  have hlo : f x - ε / 2 ≤ intervalAvg f (x - r) (x + r) :=
    const_le_intervalAvg (by linarith) hint fun y hy ↦ by linarith [(abs_lt.mp (hpt y hy)).1]
  have hhi : intervalAvg f (x - r) (x + r) ≤ f x + ε / 2 :=
    intervalAvg_le_const (by linarith) hint fun y hy ↦ by linarith [(abs_lt.mp (hpt y hy)).2]
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end IntervalAvg

/-! ### Signed uncentered 1D Hardy–Littlewood maximal operator -/

section UncenteredMaximal

/-- The extended (`EReal`-valued) signed uncentered 1D Hardy–Littlewood maximal operator, defined
as `⨆ a < x < b, intervalAvg f a b`. Using `EReal` avoids totalized `0` defaults. -/
noncomputable def eSignedMaximal1D (f : ℝ → ℝ) (x : ℝ) : EReal :=
  ⨆ (a : ℝ) (b : ℝ) (_ : a < x) (_ : x < b), (intervalAvg f a b : EReal)

/-- The real-valued projection `(eSignedMaximal1D f x).toReal`. -/
noncomputable def signedMaximal1D (f : ℝ → ℝ) (x : ℝ) : ℝ := (eSignedMaximal1D f x).toReal

/-- Unfolding formula for `signedMaximal1D f x`. -/
theorem signedMaximal1D_def (f : ℝ → ℝ) (x : ℝ) :
    signedMaximal1D f x = (eSignedMaximal1D f x).toReal := by rfl

/-- Any open interval `(a, b)` containing `x` bounds `eSignedMaximal1D f x` from below. -/
theorem intervalAvg_le_eSignedMaximal1D {f : ℝ → ℝ} {a b x : ℝ} (hax : a < x) (hxb : x < b) :
    (intervalAvg f a b : EReal) ≤ eSignedMaximal1D f x :=
  le_iSup_of_le a <| le_iSup_of_le b <| le_iSup_of_le hax <| le_iSup_of_le hxb le_rfl

/-- Characterization of upper bounds for `eSignedMaximal1D f x`. -/
theorem eSignedMaximal1D_le_iff {f : ℝ → ℝ} {x : ℝ} {z : EReal} :
    eSignedMaximal1D f x ≤ z ↔ ∀ a b : ℝ, a < x → x < b → (intervalAvg f a b : EReal) ≤ z :=
  ⟨fun h _ _ hax hxb ↦ (intervalAvg_le_eSignedMaximal1D hax hxb).trans h,
   fun h ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hax ↦ iSup_le fun hxb ↦ h a b hax hxb⟩

/-- `eSignedMaximal1D f x` is never `⊥` because open intervals around `x` always exist. -/
theorem eSignedMaximal1D_ne_bot (f : ℝ → ℝ) (x : ℝ) : eSignedMaximal1D f x ≠ ⊥ := fun hbot ↦ by
  have h := intervalAvg_le_eSignedMaximal1D (f := f) (a := x - 1) (b := x + 1) (x := x)
    (by linarith) (by linarith)
  rw [hbot] at h; exact EReal.coe_ne_bot _ (le_bot_iff.mp h)

/-- Coercion recovery for `signedMaximal1D f x` when `eSignedMaximal1D f x ≠ ⊤`. -/
theorem coe_signedMaximal1D {f : ℝ → ℝ} {x : ℝ} (htop : eSignedMaximal1D f x ≠ ⊤) :
    (signedMaximal1D f x : EReal) = eSignedMaximal1D f x :=
  EReal.coe_toReal htop (eSignedMaximal1D_ne_bot f x)

/-- Real `sSup` representation of `signedMaximal1D` whenever `eSignedMaximal1D f x ≠ ⊤`. -/
theorem signedMaximal1D_eq_sSup {f : ℝ → ℝ} {x : ℝ} (htop : eSignedMaximal1D f x ≠ ⊤) :
    signedMaximal1D f x =
      sSup {v : ℝ | ∃ a b : ℝ, a < x ∧ x < b ∧ intervalAvg f a b = v} := by
  set S : Set ℝ := {v : ℝ | ∃ a b : ℝ, a < x ∧ x < b ∧ intervalAvg f a b = v}
  have hne : S.Nonempty := ⟨_, x - 1, x + 1, by linarith, by linarith, rfl⟩
  have hle : ∀ a b, a < x → x < b → intervalAvg f a b ≤ signedMaximal1D f x := fun _ _ hax hxb ↦
    EReal.coe_le_coe_iff.mp
      ((intervalAvg_le_eSignedMaximal1D hax hxb).trans_eq (coe_signedMaximal1D htop).symm)
  have hbdd : BddAbove S := ⟨signedMaximal1D f x, fun _ ⟨a, b, hax, hxb, hv⟩ ↦ hv ▸ hle a b hax hxb⟩
  refine le_antisymm ?_ (csSup_le hne fun _ ⟨a, b, hax, hxb, hv⟩ ↦ hv ▸ hle a b hax hxb)
  refine EReal.coe_le_coe_iff.mp ?_
  rw [coe_signedMaximal1D htop, eSignedMaximal1D_le_iff]
  exact fun a b hax hxb ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨a, b, hax, hxb, rfl⟩)

@[simp] theorem eSignedMaximal1D_const (c x : ℝ) :
    eSignedMaximal1D (fun _ ↦ c) x = (c : EReal) := by
  refine le_antisymm
    (eSignedMaximal1D_le_iff.mpr fun _ _ hax hxb ↦ by rw [intervalAvg_const c (hax.trans hxb).ne])
    ?_
  simpa [intervalAvg_const c (by linarith : x - 1 ≠ x + 1)] using
    intervalAvg_le_eSignedMaximal1D (f := fun _ ↦ c) (a := x - 1) (b := x + 1) (x := x)
      (by linarith) (by linarith)

@[simp] theorem signedMaximal1D_const (c x : ℝ) : signedMaximal1D (fun _ ↦ c) x = c := by
  rw [signedMaximal1D, eSignedMaximal1D_const, EReal.toReal_coe]

/-- `eSignedMaximal1D` vanishes on the zero function. -/
theorem eSignedMaximal1D_zero (x : ℝ) : eSignedMaximal1D (fun _ ↦ (0 : ℝ)) x = 0 :=
  eSignedMaximal1D_const 0 x

/-- `signedMaximal1D` vanishes on the zero function. -/
theorem signedMaximal1D_zero (x : ℝ) : signedMaximal1D (fun _ ↦ (0 : ℝ)) x = 0 :=
  signedMaximal1D_const 0 x

/-- Monotonicity of `eSignedMaximal1D` under an a.e. inequality on locally integrable maps. -/
theorem eSignedMaximal1D_mono_ae {f g : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) (hfg : f ≤ᵐ[volume] g) (x : ℝ) :
    eSignedMaximal1D f x ≤ eSignedMaximal1D g x :=
  eSignedMaximal1D_le_iff.mpr fun a b hax hxb ↦
    (EReal.coe_le_coe_iff.mpr (intervalAvg_mono_ae (locInt_intervalIntegrable hf a b)
      (locInt_intervalIntegrable hg a b) (hfg.mono fun _ hy _ ↦ hy))).trans
      (intervalAvg_le_eSignedMaximal1D hax hxb)

/-- Pointwise monotonicity of `eSignedMaximal1D` on locally integrable maps. -/
theorem eSignedMaximal1D_mono {f g : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) (hfg : ∀ y, f y ≤ g y) (x : ℝ) :
    eSignedMaximal1D f x ≤ eSignedMaximal1D g x :=
  eSignedMaximal1D_mono_ae hf hg (ae_of_all _ hfg) x

/-- Monotonicity of `signedMaximal1D` under an a.e. inequality on locally integrable maps
when `eSignedMaximal1D g x ≠ ⊤`. -/
theorem signedMaximal1D_mono_ae {f g : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) (hfg : f ≤ᵐ[volume] g) {x : ℝ}
    (htop : eSignedMaximal1D g x ≠ ⊤) : signedMaximal1D f x ≤ signedMaximal1D g x :=
  EReal.toReal_le_toReal (eSignedMaximal1D_mono_ae hf hg hfg x) (eSignedMaximal1D_ne_bot f x)
    htop

/-- Pointwise monotonicity of `signedMaximal1D` when `eSignedMaximal1D g x ≠ ⊤`. -/
theorem signedMaximal1D_mono {f g : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) (hfg : ∀ y, f y ≤ g y) {x : ℝ}
    (htop : eSignedMaximal1D g x ≠ ⊤) : signedMaximal1D f x ≤ signedMaximal1D g x :=
  signedMaximal1D_mono_ae hf hg (ae_of_all _ hfg) htop

/-- Almost-everywhere congruence for `eSignedMaximal1D`. -/
theorem eSignedMaximal1D_congr_ae {f g : ℝ → ℝ} (hfg : f =ᵐ[volume] g) (x : ℝ) :
    eSignedMaximal1D f x = eSignedMaximal1D g x :=
  le_antisymm
    (eSignedMaximal1D_le_iff.mpr fun _ _ hax hxb ↦
      intervalAvg_congr_ae hfg ▸ intervalAvg_le_eSignedMaximal1D hax hxb)
    (eSignedMaximal1D_le_iff.mpr fun _ _ hax hxb ↦
      (intervalAvg_congr_ae hfg).symm ▸ intervalAvg_le_eSignedMaximal1D hax hxb)

/-- Almost-everywhere congruence for `signedMaximal1D`. -/
theorem signedMaximal1D_congr_ae {f g : ℝ → ℝ} (hfg : f =ᵐ[volume] g) (x : ℝ) :
    signedMaximal1D f x = signedMaximal1D g x := by
  rw [signedMaximal1D, signedMaximal1D, eSignedMaximal1D_congr_ae hfg]

/-- Reflection equivariance of `eSignedMaximal1D`. -/
theorem eSignedMaximal1D_comp_neg (f : ℝ → ℝ) (x : ℝ) :
    eSignedMaximal1D (fun t ↦ f (-t)) x = eSignedMaximal1D f (-x) :=
  le_antisymm
    (eSignedMaximal1D_le_iff.mpr fun _ _ hax hxb ↦ by
      rw [intervalAvg_comp_neg]
      exact intervalAvg_le_eSignedMaximal1D (neg_lt_neg hxb) (neg_lt_neg hax))
    (eSignedMaximal1D_le_iff.mpr fun a b hax hxb ↦ by
      simpa [intervalAvg_comp_neg] using intervalAvg_le_eSignedMaximal1D (f := fun t ↦ f (-t))
        (a := -b) (b := -a) (x := x) (by linarith) (by linarith))

/-- Reflection equivariance of `signedMaximal1D`. -/
theorem signedMaximal1D_comp_neg (f : ℝ → ℝ) (x : ℝ) :
    signedMaximal1D (fun t ↦ f (-t)) x = signedMaximal1D f (-x) := by
  rw [signedMaximal1D, signedMaximal1D, eSignedMaximal1D_comp_neg]

/-- Translation equivariance of `eSignedMaximal1D`. -/
theorem eSignedMaximal1D_comp_add (f : ℝ → ℝ) (c x : ℝ) :
    eSignedMaximal1D (fun t ↦ f (t + c)) x = eSignedMaximal1D f (x + c) :=
  le_antisymm
    (eSignedMaximal1D_le_iff.mpr fun _ _ hax hxb ↦ by
      rw [intervalAvg_comp_add]; exact intervalAvg_le_eSignedMaximal1D (by linarith) (by linarith))
    (eSignedMaximal1D_le_iff.mpr fun a b hax hxb ↦ by
      simpa [intervalAvg_comp_add] using intervalAvg_le_eSignedMaximal1D (f := fun t ↦ f (t + c))
        (a := a - c) (b := b - c) (x := x) (by linarith) (by linarith))

/-- Translation equivariance of `signedMaximal1D`. -/
theorem signedMaximal1D_comp_add (f : ℝ → ℝ) (c x : ℝ) :
    signedMaximal1D (fun t ↦ f (t + c)) x = signedMaximal1D f (x + c) := by
  rw [signedMaximal1D, signedMaximal1D, eSignedMaximal1D_comp_add]

/-- Adding a constant `c` shifts `eSignedMaximal1D` by `c` for locally integrable functions. -/
theorem eSignedMaximal1D_add_const {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) (c x : ℝ) :
    eSignedMaximal1D (fun t ↦ f t + c) x = eSignedMaximal1D f x + (c : EReal) := by
  have hle : ∀ (g : ℝ → ℝ), LocallyIntegrable g volume → ∀ d : ℝ,
      eSignedMaximal1D (fun t ↦ g t + d) x ≤ eSignedMaximal1D g x + (d : EReal) :=
    fun g hg d ↦ eSignedMaximal1D_le_iff.mpr fun a b hax hxb ↦ by
      rw [intervalAvg_add_const d (hax.trans hxb).ne (locInt_intervalIntegrable hg a b),
        EReal.coe_add]
      exact add_le_add_left (intervalAvg_le_eSignedMaximal1D hax hxb) (d : EReal)
  refine le_antisymm (hle f hf c) ?_
  have hback := hle (fun t ↦ f t + c) (hf.add (locallyIntegrable_const c)) (-c)
  rw [show (fun t ↦ f t + c + -c) = f by ext t; ring] at hback
  have hcancel : ∀ z : EReal, z + ((-c : ℝ) : EReal) + (c : EReal) = z := fun z ↦ by
    induction z using EReal.rec with | bot => simp | coe r => norm_cast; ring | top => simp
  have hadd := add_le_add_left hback (c : EReal)
  rwa [hcancel] at hadd

/-- Adding a constant `c` shifts `signedMaximal1D` by `c` when `eSignedMaximal1D f x ≠ ⊤`. -/
theorem signedMaximal1D_add_const {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) (c : ℝ) {x : ℝ}
    (htop : eSignedMaximal1D f x ≠ ⊤) :
    signedMaximal1D (fun t ↦ f t + c) x = signedMaximal1D f x + c := by
  rw [signedMaximal1D, eSignedMaximal1D_add_const hf c x, ← coe_signedMaximal1D htop,
    ← EReal.coe_add, EReal.toReal_coe]

/-- Positive homogeneity of `eSignedMaximal1D`. -/
theorem eSignedMaximal1D_const_mul {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ) (x : ℝ) :
    eSignedMaximal1D (fun t ↦ c * f t) x = (c : EReal) * eSignedMaximal1D f x := by
  have hle : ∀ {d : ℝ}, 0 < d → ∀ g : ℝ → ℝ,
      eSignedMaximal1D (fun t ↦ d * g t) x ≤ (d : EReal) * eSignedMaximal1D g x :=
    fun hd g ↦ eSignedMaximal1D_le_iff.mpr fun _ _ hax hxb ↦ by
      rw [intervalAvg_const_mul, EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left (intervalAvg_le_eSignedMaximal1D hax hxb)
        (EReal.coe_nonneg.mpr hd.le)
  refine le_antisymm (hle hc f) ?_
  have hback := hle (inv_pos.mpr hc) (fun t ↦ c * f t)
  rw [show (fun t ↦ c⁻¹ * (c * f t)) = f from funext fun t ↦ inv_mul_cancel_left₀ hc.ne' _] at hback
  have hcancel : ∀ z : EReal, (c : EReal) * (((c⁻¹ : ℝ) : EReal) * z) = z := fun z ↦ by
    induction z using EReal.rec with
    | bot => rw [EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hc)),
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc)]
    | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, mul_inv_cancel_left₀ hc.ne']
    | top => rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hc)),
        EReal.mul_top_of_pos (EReal.coe_pos.mpr hc)]
  have hmul := mul_le_mul_of_nonneg_left hback (EReal.coe_nonneg.mpr hc.le)
  rwa [hcancel] at hmul

/-- Positive homogeneity of `signedMaximal1D`. -/
theorem signedMaximal1D_const_mul {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ) (x : ℝ) :
    signedMaximal1D (fun t ↦ c * f t) x = c * signedMaximal1D f x := by
  rw [signedMaximal1D, signedMaximal1D, eSignedMaximal1D_const_mul hc f x,
    EReal.toReal_mul, EReal.toReal_coe]

/-- A global upper bound `M` on `f ∈ L¹_loc` bounds `eSignedMaximal1D f x`. -/
theorem eSignedMaximal1D_le_of_forall_le {f : ℝ → ℝ} {M : ℝ} (hf : LocallyIntegrable f volume)
    (hM : ∀ y, f y ≤ M) (x : ℝ) : eSignedMaximal1D f x ≤ (M : EReal) :=
  eSignedMaximal1D_le_iff.mpr fun a b hax hxb ↦ EReal.coe_le_coe_iff.mpr
    (intervalAvg_le_const (hax.trans hxb).ne (locInt_intervalIntegrable hf a b) fun y _ ↦ hM y)

/-- Any locally integrable function bounded above has finite `eSignedMaximal1D`. -/
theorem eSignedMaximal1D_ne_top_of_bddAbove {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (hbdd : BddAbove (Set.range f)) (x : ℝ) : eSignedMaximal1D f x ≠ ⊤ := by
  obtain ⟨M, hM⟩ := hbdd
  exact ne_top_of_le_ne_top (EReal.coe_ne_top M)
    (eSignedMaximal1D_le_of_forall_le hf (fun y ↦ hM ⟨y, rfl⟩) x)

/-! #### Closed-endpoint extension and unimodal/even reductions -/

/-- Closed-endpoint extension: for `f ∈ L¹_loc` and `a ≤ x ≤ b` with `a < b`,
`(intervalAvg f a b : EReal) ≤ eSignedMaximal1D f x`. -/
theorem intervalAvg_le_eSignedMaximal1D_of_mem_Icc {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    {a b x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) (hab : a < b) :
    (intervalAvg f a b : EReal) ≤ eSignedMaximal1D f x := by
  by_cases htop : eSignedMaximal1D f x = ⊤
  · rw [htop]; exact le_top
  rw [← coe_signedMaximal1D htop, EReal.coe_le_coe_iff]
  have toR : ∀ {u v}, u < x → x < v → intervalAvg f u v ≤ signedMaximal1D f x := fun h1 h2 ↦
    EReal.coe_le_coe_iff.mp
      ((intervalAvg_le_eSignedMaximal1D h1 h2).trans_eq (coe_signedMaximal1D htop).symm)
  rcases hax.lt_or_eq with hax' | rfl
  · rcases hxb.lt_or_eq with hxb' | rfl
    · exact toR hax' hxb'
    · refine le_of_tendsto ((continuousAt_intervalAvg_right hf hab.ne).continuousWithinAt
        (s := Set.Ioi x)) ?_
      filter_upwards [self_mem_nhdsWithin] with _ ht; exact toR hax' ht
  · refine le_of_tendsto ((continuousAt_intervalAvg_left hf hab.ne).continuousWithinAt
      (s := Set.Iio a)) ?_
    filter_upwards [self_mem_nhdsWithin] with _ ht; exact toR ht hab

/-- One-sided endpoint bound for locally integrable `f` and `y ≠ x`. -/
theorem intervalAvg_le_eSignedMaximal1D_of_ne {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    {y x : ℝ} (hyx : y ≠ x) : (intervalAvg f y x : EReal) ≤ eSignedMaximal1D f x := by
  rcases hyx.lt_or_gt with hlt | hgt
  · exact intervalAvg_le_eSignedMaximal1D_of_mem_Icc hf hlt.le le_rfl hlt
  · rw [intervalAvg_symm]; exact intervalAvg_le_eSignedMaximal1D_of_mem_Icc hf le_rfl hgt.le hgt

/-- Real-valued closed-endpoint bound for `signedMaximal1D` when `eSignedMaximal1D f x ≠ ⊤`. -/
theorem intervalAvg_le_signedMaximal1D {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    {a b x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) (hab : a < b) (htop : eSignedMaximal1D f x ≠ ⊤) :
    intervalAvg f a b ≤ signedMaximal1D f x :=
  EReal.coe_le_coe_iff.mp ((intervalAvg_le_eSignedMaximal1D_of_mem_Icc hf hax hxb hab).trans_eq
    (coe_signedMaximal1D htop).symm)

/-- Real-valued one-sided endpoint bound for `signedMaximal1D` when `eSignedMaximal1D f x ≠ ⊤`. -/
theorem intervalAvg_le_signedMaximal1D_of_ne {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    {y x : ℝ} (hyx : y ≠ x) (htop : eSignedMaximal1D f x ≠ ⊤) :
    intervalAvg f y x ≤ signedMaximal1D f x :=
  EReal.coe_le_coe_iff.mp
    ((intervalAvg_le_eSignedMaximal1D_of_ne hf hyx).trans_eq (coe_signedMaximal1D htop).symm)

/-- For every locally integrable `f`, `eSignedMaximal1D f x` equals the supremum over one-sided
intervals with `x` as an endpoint. -/
theorem eSignedMaximal1D_eq_iSup_ne {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) (x : ℝ) :
    eSignedMaximal1D f x = ⨆ (y : ℝ) (_ : y ≠ x), (intervalAvg f y x : EReal) := by
  refine le_antisymm (eSignedMaximal1D_le_iff.mpr fun a b hax hxb ↦ ?_)
    (iSup_le fun _ ↦ iSup_le fun hyx ↦ intervalAvg_le_eSignedMaximal1D_of_ne hf hyx)
  refine (EReal.coe_le_coe_iff.mpr (intervalAvg_le_max_split hax hxb
    (locInt_intervalIntegrable hf a x) (locInt_intervalIntegrable hf x b))).trans ?_
  rcases le_total (intervalAvg f a x) (intervalAvg f x b) with h | h
  · rw [max_eq_right h, intervalAvg_symm f x b]
    exact le_iSup_of_le b <| le_iSup_of_le hxb.ne' le_rfl
  · rw [max_eq_left h]; exact le_iSup_of_le a <| le_iSup_of_le hax.ne le_rfl

/-- Every unimodal function continuous at `0` attains its global maximum at `0`. -/
theorem apply_le_zero_of_unimodal {f : ℝ → ℝ} (h0 : ContinuousAt f 0)
    (hmono : MonotoneOn f (Set.Iio 0)) (hanti : AntitoneOn f (Set.Ioi 0)) (y : ℝ) :
    f y ≤ f 0 := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · refine ge_of_tendsto (h0.continuousWithinAt (s := Set.Iio 0)) ?_
    filter_upwards [Ioo_mem_nhdsLT hy] with _ ht; exact hmono hy ht.2 ht.1.le
  · exact le_rfl
  · refine ge_of_tendsto (h0.continuousWithinAt (s := Set.Ioi 0)) ?_
    filter_upwards [Ioo_mem_nhdsGT hy] with _ ht; exact hanti ht.1 hy ht.2.le

/-- A unimodal locally integrable function continuous at `0` has finite `eSignedMaximal1D`. -/
theorem eSignedMaximal1D_ne_top_of_unimodal {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (h0 : ContinuousAt f 0) (hmono : MonotoneOn f (Set.Iio 0))
    (hanti : AntitoneOn f (Set.Ioi 0)) (x : ℝ) : eSignedMaximal1D f x ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top (f 0))
    (eSignedMaximal1D_le_of_forall_le hf (apply_le_zero_of_unimodal h0 hmono hanti) x)

private lemma intervalAvg_zero_ge_of_anti {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (hanti : AntitoneOn f (Set.Ioi 0)) {x : ℝ} (hx : 0 < x) : f x ≤ intervalAvg f 0 x := by
  simpa [intervalAvg_const (f x) hx.ne] using intervalAvg_mono_ae intervalIntegrable_const
    (locInt_intervalIntegrable hf 0 x)
    ((ae_mem_Ioo_of_uIoc hx).mono fun _ hy h ↦ hanti (hy h).1 hx (hy h).2.le)

private lemma intervalAvg_le_of_anti {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (hanti : AntitoneOn f (Set.Ioi 0)) {x b : ℝ} (hx : 0 < x) (hxb : x < b) :
    intervalAvg f x b ≤ f x := by
  simpa [intervalAvg_const (f x) hxb.ne] using intervalAvg_mono_ae
    (locInt_intervalIntegrable hf x b) intervalIntegrable_const
    ((ae_mem_Ioo_of_uIoc hxb).mono fun _ hy h ↦ hanti hx (hx.trans (hy h).1) (hy h).1.le)

/-- For `f ∈ L¹_loc` antitone on `(0, ∞)` and `x > 0`, `eSignedMaximal1D f x` reduces to
intervals `[y, x]` with `y ≤ 0`. -/
theorem eSignedMaximal1D_eq_iSup_nonpos_of_antitoneOn {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (hanti : AntitoneOn f (Set.Ioi 0))
    {x : ℝ} (hx : 0 < x) :
    eSignedMaximal1D f x = ⨆ (y : ℝ) (_ : y ≤ 0), (intervalAvg f y x : EReal) := by
  refine le_antisymm ?_ (iSup_le fun _ ↦ iSup_le fun hy ↦
    intervalAvg_le_eSignedMaximal1D_of_ne hf (hy.trans_lt hx).ne)
  rw [eSignedMaximal1D_eq_iSup_ne hf x]
  refine iSup_le fun y ↦ iSup_le fun hyx ↦ ?_
  by_cases hy0 : y ≤ 0
  · exact le_iSup_of_le y <| le_iSup_of_le hy0 le_rfl
  · push Not at hy0
    refine le_trans ?_ (le_iSup_of_le (0 : ℝ) <| le_iSup_of_le (le_refl 0) le_rfl)
    rw [EReal.coe_le_coe_iff]
    rcases hyx.lt_or_gt with hlt | hgt
    · have hle := (intervalAvg_le_of_anti hf hanti hy0 hlt).trans
        (intervalAvg_zero_ge_of_anti hf hanti hy0)
      have hcomb := intervalAvg_convex_comb hy0 hlt
        (locInt_intervalIntegrable hf 0 y) (locInt_intervalIntegrable hf y x)
      have hsum : (y - 0) / (x - 0) + (x - y) / (x - 0) = 1 := by field_simp [hx.ne']; ring
      have h1 := mul_le_mul_of_nonneg_left hle (div_nonneg (by linarith) (by linarith) :
        0 ≤ (y - 0) / (x - 0))
      have h2 : intervalAvg f y x =
          (y - 0) / (x - 0) * intervalAvg f y x + (x - y) / (x - 0) * intervalAvg f y x := by
        rw [← add_mul, hsum, one_mul]
      linarith
    · rw [intervalAvg_symm f y x]
      exact (intervalAvg_le_of_anti hf hanti hx hgt).trans (intervalAvg_zero_ge_of_anti hf hanti hx)

/-- Strict left-endpoint reduction for `f ∈ L¹_loc` antitone on `(0, ∞)` and `x > 0`. -/
theorem eSignedMaximal1D_eq_iSup_neg_of_antitoneOn {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (hanti : AntitoneOn f (Set.Ioi 0))
    {x : ℝ} (hx : 0 < x) :
    eSignedMaximal1D f x = ⨆ (y : ℝ) (_ : y < 0), (intervalAvg f y x : EReal) := by
  refine le_antisymm ?_ (iSup_le fun _ ↦ iSup_le fun hy ↦
    intervalAvg_le_eSignedMaximal1D_of_ne hf (hy.trans hx).ne)
  rw [eSignedMaximal1D_eq_iSup_nonpos_of_antitoneOn hf hanti hx]
  refine iSup_le fun y ↦ iSup_le fun hy ↦ ?_
  rcases hy.lt_or_eq with hy' | rfl
  · exact le_iSup_of_le y <| le_iSup_of_le hy' le_rfl
  · set S : EReal := ⨆ (y : ℝ) (_ : y < 0), (intervalAvg f y x : EReal)
    by_cases htop : S = ⊤
    · rw [htop]; exact le_top
    have hbot : S ≠ ⊥ := fun hb ↦ by
      have h : (intervalAvg f (-1) x : EReal) ≤ S :=
        le_iSup₂ (f := fun y (_ : y < 0) ↦ (intervalAvg f y x : EReal)) (-1) (by norm_num)
      rw [hb] at h; exact EReal.coe_ne_bot _ (le_bot_iff.mp h)
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
    refine le_of_tendsto ((continuousAt_intervalAvg_left hf hx.ne).continuousWithinAt
      (s := Set.Iio 0)) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact EReal.coe_le_coe_iff.mp
      ((le_iSup₂ (f := fun y (_ : y < 0) ↦ (intervalAvg f y x : EReal)) t ht).trans_eq
        (EReal.coe_toReal htop hbot).symm)

/-- If `f ∈ L¹_loc` is antitone on `(0, ∞)`, `eSignedMaximal1D f` is antitone on `[0, ∞)`. -/
theorem antitoneOn_eSignedMaximal1D_Ici {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (hanti : AntitoneOn f (Set.Ioi 0)) : AntitoneOn (eSignedMaximal1D f) (Set.Ici 0) := by
  intro x₁ hx₁ x₂ _ hle
  rcases hle.lt_or_eq with hlt | rfl
  swap; · exact le_rfl
  rw [eSignedMaximal1D_eq_iSup_nonpos_of_antitoneOn hf hanti (lt_of_le_of_lt hx₁ hlt)]
  refine iSup_le fun y ↦ iSup_le fun hy ↦ ?_
  rcases (Set.mem_Ici.mp hx₁).lt_or_eq with hx₁_pos | hx₁_eq
  · refine (EReal.coe_le_coe_iff.mpr (intervalAvg_le_max_split (hy.trans_lt hx₁_pos) hlt
      (locInt_intervalIntegrable hf y x₁) (locInt_intervalIntegrable hf x₁ x₂))).trans ?_
    rcases le_total (intervalAvg f y x₁) (intervalAvg f x₁ x₂) with h | h
    · rw [max_eq_right h]
      exact (EReal.coe_le_coe_iff.mpr ((intervalAvg_le_of_anti hf hanti hx₁_pos hlt).trans
        (intervalAvg_zero_ge_of_anti hf hanti hx₁_pos))).trans
        (intervalAvg_le_eSignedMaximal1D_of_ne hf hx₁_pos.ne)
    · rw [max_eq_left h]; exact intervalAvg_le_eSignedMaximal1D_of_ne hf (hy.trans_lt hx₁_pos).ne
  · subst hx₁_eq
    rcases hy.lt_or_eq with hy_neg | rfl
    · refine (EReal.coe_le_coe_iff.mpr (intervalAvg_le_max_split hy_neg hlt
        (locInt_intervalIntegrable hf y 0) (locInt_intervalIntegrable hf 0 x₂))).trans ?_
      rcases le_total (intervalAvg f y 0) (intervalAvg f 0 x₂) with h | h
      · rw [max_eq_right h, intervalAvg_symm f 0 x₂]
        exact intervalAvg_le_eSignedMaximal1D_of_ne hf hlt.ne'
      · rw [max_eq_left h]; exact intervalAvg_le_eSignedMaximal1D_of_ne hf hy_neg.ne
    · rw [intervalAvg_symm f 0 x₂]; exact intervalAvg_le_eSignedMaximal1D_of_ne hf hlt.ne'

/-- If `f ∈ L¹_loc` is monotone on `(-∞, 0)`, `eSignedMaximal1D f` is monotone on `(-∞, 0]`. -/
theorem monotoneOn_eSignedMaximal1D_Iic {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (hmono : MonotoneOn f (Set.Iio 0)) : MonotoneOn (eSignedMaximal1D f) (Set.Iic 0) := by
  have hg_loc : LocallyIntegrable (fun t ↦ f (-t)) volume :=
    (locallyIntegrable_map_homeomorph (Homeomorph.neg ℝ)).mp
      (by rwa [show Measure.map (Homeomorph.neg ℝ) (volume : Measure ℝ) = volume from
        Measure.map_neg_eq_self volume])
  have hg_anti : AntitoneOn (fun t ↦ f (-t)) (Set.Ioi 0) := fun _ ha _ hb hab ↦
    hmono (neg_lt_zero.mpr hb) (neg_lt_zero.mpr ha) (neg_le_neg hab)
  intro x₁ hx₁ x₂ hx₂ hle
  simpa [eSignedMaximal1D_comp_neg] using antitoneOn_eSignedMaximal1D_Ici hg_loc hg_anti
    (neg_nonneg.mpr hx₂) (neg_nonneg.mpr hx₁) (neg_le_neg hle)

/-- Real-valued antitonicity on `[0, ∞)` of `signedMaximal1D f` for unimodal `f`. -/
theorem antitoneOn_signedMaximal1D_Ici_of_unimodal {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (h0 : ContinuousAt f 0) (hmono : MonotoneOn f (Set.Iio 0))
    (hanti : AntitoneOn f (Set.Ioi 0)) : AntitoneOn (signedMaximal1D f) (Set.Ici 0) :=
  fun x₁ hx₁ x₂ hx₂ hle ↦ EReal.toReal_le_toReal
    (antitoneOn_eSignedMaximal1D_Ici hf hanti hx₁ hx₂ hle) (eSignedMaximal1D_ne_bot f x₂)
    (eSignedMaximal1D_ne_top_of_unimodal hf h0 hmono hanti x₁)

/-- Real-valued monotonicity on `(-∞, 0]` of `signedMaximal1D f` for unimodal `f`. -/
theorem monotoneOn_signedMaximal1D_Iic_of_unimodal {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (h0 : ContinuousAt f 0) (hmono : MonotoneOn f (Set.Iio 0))
    (hanti : AntitoneOn f (Set.Ioi 0)) : MonotoneOn (signedMaximal1D f) (Set.Iic 0) :=
  fun x₁ hx₁ x₂ hx₂ hle ↦ EReal.toReal_le_toReal
    (monotoneOn_eSignedMaximal1D_Iic hf hmono hx₁ hx₂ hle) (eSignedMaximal1D_ne_bot f x₁)
    (eSignedMaximal1D_ne_top_of_unimodal hf h0 hmono hanti x₂)

/-- For even `f ∈ L¹_loc` antitone on `(0, ∞)` and `x > 0`, averages over `[y, x]` with `y < -x`
are dominated by `intervalAvg f (-x) x`. -/
theorem eSignedMaximal1D_eq_restricted_of_even_antitoneOn {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (heven : ∀ t : ℝ, f (-t) = f t)
    (hanti : AntitoneOn f (Set.Ioi 0)) {x : ℝ} (hx : 0 < x) :
    eSignedMaximal1D f x =
      ⨆ (y : ℝ) (_ : -x ≤ y) (_ : y ≠ x), (intervalAvg f y x : EReal) := by
  refine le_antisymm ?_ (iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hyx ↦
    intervalAvg_le_eSignedMaximal1D_of_ne hf hyx)
  rw [eSignedMaximal1D_eq_iSup_nonpos_of_antitoneOn hf hanti hx]
  refine iSup_le fun y ↦ iSup_le fun hy0 ↦ ?_
  by_cases hy : -x ≤ y
  · exact le_iSup_of_le y <| le_iSup_of_le hy <| le_iSup_of_le (hy0.trans_lt hx).ne le_rfl
  · push Not at hy
    refine le_trans ?_ (le_iSup_of_le (-x) <| le_iSup_of_le le_rfl <|
      le_iSup_of_le (by linarith : -x ≠ x) le_rfl)
    rw [EReal.coe_le_coe_iff]
    have hl : intervalAvg f y (-x) ≤ f x := by
      have hle : ∀ᵐ t ∂volume, t ∈ Set.uIoc y (-x) → f t ≤ f x :=
        (ae_mem_Ioo_of_uIoc hy).mono fun t ht hm ↦ by
          have := (ht hm).2; rw [← heven t]
          exact hanti hx (Set.mem_Ioi.mpr (by linarith)) (by linarith)
      simpa [intervalAvg_const (f x) hy.ne] using intervalAvg_mono_ae
        (locInt_intervalIntegrable hf y (-x)) intervalIntegrable_const hle
    have hr : f x ≤ intervalAvg f (-x) x := by
      have hz : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
      have hle : ∀ᵐ t ∂volume, t ∈ Set.uIoc (-x) x → f x ≤ f t := by
        filter_upwards [ae_mem_Ioo_of_uIoc (by linarith : -x < x), hz] with t ht ht0 hm
        have hft : f |t| = f t := by
          rcases le_or_gt 0 t with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_neg h, heven]
        rw [← hft]; exact hanti (abs_pos.mpr ht0) hx (abs_le.mpr ⟨(ht hm).1.le, (ht hm).2.le⟩)
      simpa [intervalAvg_const (f x) (by linarith : -x ≠ x)] using intervalAvg_mono_ae
        intervalIntegrable_const (locInt_intervalIntegrable hf (-x) x) hle
    exact (intervalAvg_le_max_split hy (by linarith) (locInt_intervalIntegrable hf y (-x))
      (locInt_intervalIntegrable hf (-x) x)).trans (max_le (hl.trans hr) le_rfl)

/-- Real-valued restricted supremum identity for even `f` antitone on `(0, ∞)` (`x > 0`). -/
theorem signedMaximal1D_eq_restricted_of_even_antitoneOn_of_pos {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (h0 : ContinuousAt f 0) (heven : ∀ t : ℝ, f (-t) = f t)
    (hanti : AntitoneOn f (Set.Ioi 0)) {x : ℝ} (hx : 0 < x) :
    signedMaximal1D f x =
      sSup ((fun y ↦ intervalAvg f y x) '' {y : ℝ | -x ≤ y ∧ y ≠ x}) := by
  have hmono : MonotoneOn f (Set.Iio 0) := fun a _ b hb hab ↦ by
    rw [← heven a, ← heven b]
    exact hanti (neg_pos.mpr hb) (neg_pos.mpr (hab.trans_lt hb)) (neg_le_neg hab)
  have htop := eSignedMaximal1D_ne_top_of_unimodal hf h0 hmono hanti x
  set S : Set ℝ := (fun y ↦ intervalAvg f y x) '' {y : ℝ | -x ≤ y ∧ y ≠ x}
  have hne : S.Nonempty := ⟨intervalAvg f (-x) x, -x, ⟨le_rfl, by linarith⟩, rfl⟩
  have hbdd : BddAbove S := ⟨signedMaximal1D f x, fun _ ⟨_, ⟨_, hyx⟩, hv⟩ ↦
    hv ▸ intervalAvg_le_signedMaximal1D_of_ne hf hyx htop⟩
  refine le_antisymm ?_ (csSup_le hne fun _ ⟨_, ⟨_, hyx⟩, hv⟩ ↦
    hv ▸ intervalAvg_le_signedMaximal1D_of_ne hf hyx htop)
  refine EReal.coe_le_coe_iff.mp ?_
  rw [coe_signedMaximal1D htop, eSignedMaximal1D_eq_restricted_of_even_antitoneOn hf heven hanti hx]
  exact iSup_le fun y ↦ iSup_le fun hy ↦ iSup_le fun hyx ↦
    EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨y, ⟨hy, hyx⟩, rfl⟩)

/-- Symmetric restricted supremum identity for even `f` antitone on `(0, ∞)` (`x < 0`). -/
theorem signedMaximal1D_eq_restricted_of_even_antitoneOn_of_neg {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (h0 : ContinuousAt f 0) (heven : ∀ t : ℝ, f (-t) = f t)
    (hanti : AntitoneOn f (Set.Ioi 0)) {x : ℝ} (hx : x < 0) :
    signedMaximal1D f x =
      sSup ((fun y ↦ intervalAvg f y x) '' {y : ℝ | y ≤ -x ∧ y ≠ x}) := by
  have hfn : (fun t ↦ f (-t)) = f := funext heven
  have hevM : signedMaximal1D f (-x) = signedMaximal1D f x := by
    have h := signedMaximal1D_comp_neg f x; rw [hfn] at h; exact h.symm
  rw [← hevM, signedMaximal1D_eq_restricted_of_even_antitoneOn_of_pos hf h0 heven hanti
    (neg_pos.mpr hx)]
  congr 1; ext v; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨y, ⟨hy1, hy2⟩, hv⟩ ↦ ⟨-y, ⟨by linarith, fun h ↦ hy2 (by linarith)⟩, ?_⟩,
    fun ⟨y, ⟨hy1, hy2⟩, hv⟩ ↦ ⟨-y, ⟨by linarith, fun h ↦ hy2 (by linarith)⟩, ?_⟩⟩
  · have h := intervalAvg_comp_neg f y (-x); rw [hfn, neg_neg] at h
    rw [← hv, h, intervalAvg_symm]
  · have h := intervalAvg_comp_neg f (-y) (-x); rw [hfn, neg_neg, neg_neg] at h
    rw [← hv, h, intervalAvg_symm]

end UncenteredMaximal

/-! ### Signed centered 1D Hardy–Littlewood maximal operator -/

section CenteredMaximal

/-- The extended (`EReal`-valued) signed centered 1D Hardy–Littlewood maximal operator, defined
as `⨆ r > 0, intervalAvg f (x - r) (x + r)`. -/
noncomputable def eCenteredSignedMaximal1D (f : ℝ → ℝ) (x : ℝ) : EReal :=
  ⨆ (r : ℝ) (_ : 0 < r), (intervalAvg f (x - r) (x + r) : EReal)

/-- The real-valued projection `(eCenteredSignedMaximal1D f x).toReal`. -/
noncomputable def centeredSignedMaximal1D (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (eCenteredSignedMaximal1D f x).toReal

/-- Unfolding formula for `centeredSignedMaximal1D f x`. -/
theorem centeredSignedMaximal1D_def (f : ℝ → ℝ) (x : ℝ) :
    centeredSignedMaximal1D f x = (eCenteredSignedMaximal1D f x).toReal := by rfl

/-- Any centered interval average of radius `r > 0` bounds `eCenteredSignedMaximal1D f x` below. -/
theorem intervalAvg_le_eCenteredSignedMaximal1D {f : ℝ → ℝ} {x r : ℝ} (hr : 0 < r) :
    (intervalAvg f (x - r) (x + r) : EReal) ≤ eCenteredSignedMaximal1D f x :=
  le_iSup_of_le r <| le_iSup_of_le hr le_rfl

/-- Characterization of upper bounds for `eCenteredSignedMaximal1D f x`. -/
theorem eCenteredSignedMaximal1D_le_iff {f : ℝ → ℝ} {x : ℝ} {z : EReal} :
    eCenteredSignedMaximal1D f x ≤ z ↔
      ∀ r : ℝ, 0 < r → (intervalAvg f (x - r) (x + r) : EReal) ≤ z :=
  ⟨fun h _ hr ↦ (intervalAvg_le_eCenteredSignedMaximal1D hr).trans h,
   fun h ↦ iSup_le fun r ↦ iSup_le fun hr ↦ h r hr⟩

/-- `eCenteredSignedMaximal1D f x` is never `⊥` since positive radii always exist. -/
theorem eCenteredSignedMaximal1D_ne_bot (f : ℝ → ℝ) (x : ℝ) :
    eCenteredSignedMaximal1D f x ≠ ⊥ := fun hbot ↦ by
  have h := intervalAvg_le_eCenteredSignedMaximal1D (f := f) (x := x) zero_lt_one
  rw [hbot] at h; exact EReal.coe_ne_bot _ (le_bot_iff.mp h)

/-- Coercion recovery for `centeredSignedMaximal1D f x` when `eCenteredSignedMaximal1D f x ≠ ⊤`. -/
theorem coe_centeredSignedMaximal1D {f : ℝ → ℝ} {x : ℝ}
    (htop : eCenteredSignedMaximal1D f x ≠ ⊤) :
    (centeredSignedMaximal1D f x : EReal) = eCenteredSignedMaximal1D f x :=
  EReal.coe_toReal htop (eCenteredSignedMaximal1D_ne_bot f x)

/-- Pointwise comparison: the centered operator is bounded above by the uncentered operator. -/
theorem eCenteredSignedMaximal1D_le_eSignedMaximal1D (f : ℝ → ℝ) (x : ℝ) :
    eCenteredSignedMaximal1D f x ≤ eSignedMaximal1D f x :=
  eCenteredSignedMaximal1D_le_iff.mpr fun _ hr ↦
    intervalAvg_le_eSignedMaximal1D (by linarith) (by linarith)

/-- Real-valued pointwise comparison `centeredSignedMaximal1D ≤ signedMaximal1D`. -/
theorem centeredSignedMaximal1D_le_signedMaximal1D {f : ℝ → ℝ} {x : ℝ}
    (htop : eSignedMaximal1D f x ≠ ⊤) : centeredSignedMaximal1D f x ≤ signedMaximal1D f x :=
  EReal.toReal_le_toReal (eCenteredSignedMaximal1D_le_eSignedMaximal1D f x)
    (eCenteredSignedMaximal1D_ne_bot f x) htop

@[simp] theorem eCenteredSignedMaximal1D_const (c x : ℝ) :
    eCenteredSignedMaximal1D (fun _ ↦ c) x = (c : EReal) :=
  le_antisymm
    (eCenteredSignedMaximal1D_le_iff.mpr fun _ hr ↦ by rw [intervalAvg_const c (by linarith)])
    (by simpa [intervalAvg_const c (by linarith : x - 1 ≠ x + 1)] using
      intervalAvg_le_eCenteredSignedMaximal1D (f := fun _ ↦ c) (x := x) zero_lt_one)

@[simp] theorem centeredSignedMaximal1D_const (c x : ℝ) :
    centeredSignedMaximal1D (fun _ ↦ c) x = c := by
  rw [centeredSignedMaximal1D, eCenteredSignedMaximal1D_const, EReal.toReal_coe]

/-- Reflection equivariance of `eCenteredSignedMaximal1D`. -/
theorem eCenteredSignedMaximal1D_comp_neg (f : ℝ → ℝ) (x : ℝ) :
    eCenteredSignedMaximal1D (fun t ↦ f (-t)) x = eCenteredSignedMaximal1D f (-x) := by
  have havg : ∀ r, intervalAvg (fun t ↦ f (-t)) (x - r) (x + r) =
      intervalAvg f (-x - r) (-x + r) := fun r ↦ by rw [intervalAvg_comp_neg]; congr 1 <;> ring
  exact le_antisymm
    (eCenteredSignedMaximal1D_le_iff.mpr fun r hr ↦
      havg r ▸ intervalAvg_le_eCenteredSignedMaximal1D hr)
    (eCenteredSignedMaximal1D_le_iff.mpr fun r hr ↦
      (havg r).symm ▸ intervalAvg_le_eCenteredSignedMaximal1D hr)

/-- Translation equivariance of `eCenteredSignedMaximal1D`. -/
theorem eCenteredSignedMaximal1D_comp_add (f : ℝ → ℝ) (c x : ℝ) :
    eCenteredSignedMaximal1D (fun t ↦ f (t + c)) x = eCenteredSignedMaximal1D f (x + c) := by
  have havg : ∀ r, intervalAvg (fun t ↦ f (t + c)) (x - r) (x + r) =
      intervalAvg f ((x + c) - r) ((x + c) + r) := fun r ↦ by
    rw [intervalAvg_comp_add]; congr 1 <;> ring
  exact le_antisymm
    (eCenteredSignedMaximal1D_le_iff.mpr fun r hr ↦
      havg r ▸ intervalAvg_le_eCenteredSignedMaximal1D hr)
    (eCenteredSignedMaximal1D_le_iff.mpr fun r hr ↦
      (havg r).symm ▸ intervalAvg_le_eCenteredSignedMaximal1D hr)

/-- Almost-everywhere congruence for `eCenteredSignedMaximal1D`. -/
theorem eCenteredSignedMaximal1D_congr_ae {f g : ℝ → ℝ} (hfg : f =ᵐ[volume] g) (x : ℝ) :
    eCenteredSignedMaximal1D f x = eCenteredSignedMaximal1D g x :=
  le_antisymm
    (eCenteredSignedMaximal1D_le_iff.mpr fun _ hr ↦
      intervalAvg_congr_ae hfg ▸ intervalAvg_le_eCenteredSignedMaximal1D hr)
    (eCenteredSignedMaximal1D_le_iff.mpr fun _ hr ↦
      (intervalAvg_congr_ae hfg).symm ▸ intervalAvg_le_eCenteredSignedMaximal1D hr)

/-- At any continuity point of `f ∈ L¹_loc`, `(f x : EReal) ≤ eCenteredSignedMaximal1D f x`.
Local integrability guards against Bochner totalization degeneracy on non-measurable maps. -/
theorem le_eCenteredSignedMaximal1D_of_continuousAt {f : ℝ → ℝ} {x : ℝ}
    (hf : LocallyIntegrable f volume) (hfc : ContinuousAt f x) :
    (f x : EReal) ≤ eCenteredSignedMaximal1D f x := by
  by_cases htop : eCenteredSignedMaximal1D f x = ⊤
  · rw [htop]; exact le_top
  rw [← coe_centeredSignedMaximal1D htop, EReal.coe_le_coe_iff]
  refine le_of_tendsto (tendsto_intervalAvg_centered_of_continuousAt hf hfc) ?_
  filter_upwards [self_mem_nhdsWithin] with _ hr
  exact EReal.coe_le_coe_iff.mp
    ((intervalAvg_le_eCenteredSignedMaximal1D hr).trans_eq (coe_centeredSignedMaximal1D htop).symm)

/-- At any continuity point of `f ∈ L¹_loc`, `(f x : EReal) ≤ eSignedMaximal1D f x`. -/
theorem le_eSignedMaximal1D_of_continuousAt {f : ℝ → ℝ} {x : ℝ}
    (hf : LocallyIntegrable f volume) (hfc : ContinuousAt f x) :
    (f x : EReal) ≤ eSignedMaximal1D f x :=
  (le_eCenteredSignedMaximal1D_of_continuousAt hf hfc).trans
    (eCenteredSignedMaximal1D_le_eSignedMaximal1D f x)

/-- At `0`, a unimodal `f ∈ L¹_loc` continuous at `0` satisfies `eSignedMaximal1D f 0 = f 0`. -/
theorem eSignedMaximal1D_zero_of_unimodal {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (h0 : ContinuousAt f 0) (hmono : MonotoneOn f (Set.Iio 0))
    (hanti : AntitoneOn f (Set.Ioi 0)) : eSignedMaximal1D f 0 = (f 0 : EReal) :=
  le_antisymm
    (eSignedMaximal1D_le_of_forall_le hf (apply_le_zero_of_unimodal h0 hmono hanti) 0)
    (le_eSignedMaximal1D_of_continuousAt hf h0)

/-- At `0`, a unimodal `f ∈ L¹_loc` continuous at `0` satisfies `signedMaximal1D f 0 = f 0`. -/
theorem signedMaximal1D_zero_of_unimodal {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (h0 : ContinuousAt f 0) (hmono : MonotoneOn f (Set.Iio 0))
    (hanti : AntitoneOn f (Set.Ioi 0)) : signedMaximal1D f 0 = f 0 := by
  rw [signedMaximal1D, eSignedMaximal1D_zero_of_unimodal hf h0 hmono hanti, EReal.toReal_coe]

/-- For every globally concave `f : ℝ → ℝ` (automatically continuous), centered averages satisfy
`intervalAvg f (x - r) (x + r) ≤ f x`. -/
theorem intervalAvg_centered_le_of_concave {f : ℝ → ℝ} (hconc : ConcaveOn ℝ Set.univ f)
    (x : ℝ) {r : ℝ} (hr : 0 < r) : intervalAvg f (x - r) (x + r) ≤ f x := by
  have hf_cont : Continuous f := continuousOn_univ.mp (hconc.continuousOn isOpen_univ)
  have hint1 := hf_cont.intervalIntegrable (μ := volume) (x - r) (x + r)
  have hint2 : IntervalIntegrable (fun y ↦ f (2 * x - y)) volume (x - r) (x + r) :=
    (hf_cont.comp ((continuous_const (y := 2 * x)).sub continuous_id)).intervalIntegrable _ _
  have hrefl : ∫ y in (x - r)..(x + r), f (2 * x - y) = ∫ y in (x - r)..(x + r), f y := by
    rw [intervalIntegral.integral_comp_sub_left f (2 * x)]; congr 1 <;> ring
  have hmid : ∀ y : ℝ, f y + f (2 * x - y) ≤ 2 * f x := fun y ↦ by
    have h := hconc.2 (Set.mem_univ y) (Set.mem_univ (2 * x - y))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    rw [show (1 / 2 : ℝ) * y + (1 / 2 : ℝ) * (2 * x - y) = x by ring] at h; linarith
  have hsum : 2 * ∫ y in (x - r)..(x + r), f y ≤ 2 * (2 * r * f x) :=
    calc 2 * ∫ y in (x - r)..(x + r), f y
        = (∫ y in (x - r)..(x + r), f y) + ∫ y in (x - r)..(x + r), f (2 * x - y) := by
          rw [hrefl]; ring
      _ = ∫ y in (x - r)..(x + r), (f y + f (2 * x - y)) :=
          (intervalIntegral.integral_add hint1 hint2).symm
      _ ≤ ∫ _ in (x - r)..(x + r), (2 * f x) := intervalIntegral.integral_mono_on (by linarith)
          (hint1.add hint2) intervalIntegrable_const fun y _ ↦ hmid y
      _ = 2 * (2 * r * f x) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [intervalAvg, show (x + r) - (x - r) = 2 * r by ring,
    inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 2 * r)]
  linarith

/-- Every globally concave `f : ℝ → ℝ` is a fixed point of `eCenteredSignedMaximal1D`. -/
theorem eCenteredSignedMaximal1D_eq_of_concave {f : ℝ → ℝ} (hconc : ConcaveOn ℝ Set.univ f)
    (x : ℝ) : eCenteredSignedMaximal1D f x = (f x : EReal) := by
  have hf_cont : Continuous f := continuousOn_univ.mp (hconc.continuousOn isOpen_univ)
  exact le_antisymm
    (eCenteredSignedMaximal1D_le_iff.mpr fun _ hr ↦
      EReal.coe_le_coe_iff.mpr (intervalAvg_centered_le_of_concave hconc x hr))
    (le_eCenteredSignedMaximal1D_of_continuousAt hf_cont.locallyIntegrable hf_cont.continuousAt)

/-- Every globally concave `f : ℝ → ℝ` is a fixed point of `centeredSignedMaximal1D`. -/
theorem centeredSignedMaximal1D_eq_of_concave {f : ℝ → ℝ} (hconc : ConcaveOn ℝ Set.univ f)
    (x : ℝ) : centeredSignedMaximal1D f x = f x := by
  rw [centeredSignedMaximal1D, eCenteredSignedMaximal1D_eq_of_concave hconc x, EReal.toReal_coe]

end CenteredMaximal

/-! ### Asymmetric hat profile, double-bump construction, and witnesses -/

section ProfilesAndWitnesses

/-- The canonical asymmetric hat profile: `A * x` for `x ≤ 0` and `-B * x` for `x > 0`. -/
noncomputable def asymHat (A B : ℝ) (x : ℝ) : ℝ := if x ≤ 0 then A * x else -B * x

@[simp, grind =] theorem asymHat_of_nonpos (A B : ℝ) {x : ℝ} (hx : x ≤ 0) :
    asymHat A B x = A * x := by simp [asymHat, hx]

@[simp, grind =] theorem asymHat_of_pos (A B : ℝ) {x : ℝ} (hx : 0 < x) :
    asymHat A B x = -B * x := by simp [asymHat, not_le.mpr hx]

/-- `asymHat A B` vanishes at `0`. -/
theorem asymHat_zero (A B : ℝ) : asymHat A B 0 = 0 := by simp

/-- Reflecting `asymHat A B` swaps the left and right slopes `A` and `B`. -/
theorem asymHat_neg (A B x : ℝ) : asymHat A B (-x) = asymHat B A x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [asymHat_of_pos A B (neg_pos.mpr hx), asymHat_of_nonpos B A hx.le]; ring
  · simp
  · rw [asymHat_of_nonpos A B (by linarith), asymHat_of_pos B A hx]; ring

/-- The symmetric unit hat `asymHat 1 1` equals `x ↦ -|x|`. -/
theorem asymHat_one_one (x : ℝ) : asymHat 1 1 x = -|x| := by
  rcases le_or_gt x 0 with hx | hx
  · rw [asymHat_of_nonpos 1 1 hx, abs_of_nonpos hx]; ring
  · rw [asymHat_of_pos 1 1 hx, abs_of_pos hx]; ring

/-- `asymHat A B` is continuous for all slopes `A, B : ℝ`. -/
@[fun_prop] theorem continuous_asymHat (A B : ℝ) : Continuous (asymHat A B) :=
  Continuous.if_le (continuous_const.mul continuous_id) (continuous_const.mul continuous_id)
    continuous_id continuous_const fun _ hx ↦ by simp [hx]

/-- `asymHat A B` is monotone on `(-∞, 0]` whenever `0 ≤ A`. -/
theorem monotoneOn_asymHat_Iic {A B : ℝ} (hA : 0 ≤ A) : MonotoneOn (asymHat A B) (Set.Iic 0) :=
  fun _ ha _ hb hab ↦ by
    rw [asymHat_of_nonpos A B ha, asymHat_of_nonpos A B hb]; exact mul_le_mul_of_nonneg_left hab hA

/-- `asymHat A B` is antitone on `[0, ∞)` whenever `0 ≤ B`. -/
theorem antitoneOn_asymHat_Ici {A B : ℝ} (hB : 0 ≤ B) : AntitoneOn (asymHat A B) (Set.Ici 0) := by
  intro _ ha _ hb hab
  rcases (Set.mem_Ici.mp ha).lt_or_eq with ha' | rfl
  · rw [asymHat_of_pos A B ha', asymHat_of_pos A B (ha'.trans_le hab)]; nlinarith
  · rcases (Set.mem_Ici.mp hb).lt_or_eq with hb' | rfl
    · rw [asymHat_zero, asymHat_of_pos A B hb']; nlinarith
    · exact le_rfl

/-- Sharp concavity criterion: `asymHat A B` is concave on `ℝ` whenever `0 ≤ A + B`. -/
theorem concaveOn_asymHat {A B : ℝ} (hAB : 0 ≤ A + B) : ConcaveOn ℝ Set.univ (asymHat A B) := by
  rw [show asymHat A B = fun x ↦ min (A * x) (-B * x) from funext fun x ↦ by
    rcases le_or_gt x 0 with hx | hx
    · rw [asymHat_of_nonpos A B hx, min_eq_left (by nlinarith)]
    · rw [asymHat_of_pos A B hx, min_eq_right (by nlinarith)]]
  exact ((LinearMap.mulLeft ℝ A).concaveOn convex_univ).inf
    ((LinearMap.mulLeft ℝ (-B)).concaveOn convex_univ)

/-- When `0 ≤ A + B`, `asymHat A B` is a fixed point of `centeredSignedMaximal1D`. -/
theorem centeredSignedMaximal1D_asymHat {A B : ℝ} (hAB : 0 ≤ A + B) (x : ℝ) :
    centeredSignedMaximal1D (asymHat A B) x = asymHat A B x :=
  centeredSignedMaximal1D_eq_of_concave (concaveOn_asymHat hAB) x

/-- Exact interval integral of `asymHat A B` across `0` for `a ≤ 0 ≤ b`. -/
theorem intervalIntegral_asymHat_of_nonpos_of_nonneg (A B : ℝ) {a b : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) : ∫ t in a..b, asymHat A B t = -(A * a ^ 2 + B * b ^ 2) / 2 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((continuous_asymHat A B).intervalIntegrable a 0)
    ((continuous_asymHat A B).intervalIntegrable 0 b)]
  have hL : ∫ t in a..0, asymHat A B t = -(A * a ^ 2) / 2 := by
    rw [intervalIntegral.integral_congr (fun _ ht ↦
      asymHat_of_nonpos A B (Set.uIcc_of_le ha ▸ ht).2),
      intervalIntegral.integral_const_mul, integral_id]; ring
  have hR : ∫ t in 0..b, asymHat A B t = -(B * b ^ 2) / 2 := by
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun _ ht ↦
      asymHat_of_pos A B (Set.uIoc_of_le hb ▸ ht).1),
      intervalIntegral.integral_const_mul, integral_id]; ring
  rw [hL, hR]; ring

/-- Exact closed-form formula for `eSignedMaximal1D (asymHat A B) x` when `A, B, x > 0`. -/
theorem eSignedMaximal1D_asymHat_of_pos {A B x : ℝ} (hA : 0 < A) (hB : 0 < B) (hx : 0 < x) :
    eSignedMaximal1D (asymHat A B) x = ((-(Real.sqrt (A * (A + B)) - A) * x : ℝ) : EReal) := by
  set μ : ℝ := Real.sqrt (A * (A + B)) - A
  have hsq : (μ + A) ^ 2 = A * (A + B) := by
    rw [show μ + A = Real.sqrt (A * (A + B)) by ring, Real.sq_sqrt (by positivity)]
  have hμ_pos : 0 < μ := by
    have hlt : A < Real.sqrt (A * (A + B)) :=
      calc A = Real.sqrt (A ^ 2) := (Real.sqrt_sq hA.le).symm
        _ < Real.sqrt (A * (A + B)) := Real.sqrt_lt_sqrt (sq_nonneg A) (by nlinarith)
    linarith
  have hquad : μ ^ 2 + 2 * A * μ = A * B := by nlinarith
  rw [eSignedMaximal1D_eq_iSup_nonpos_of_antitoneOn (continuous_asymHat A B).locallyIntegrable
    ((antitoneOn_asymHat_Ici hB.le).mono Set.Ioi_subset_Ici_self) hx]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun y ↦ iSup_le fun hy ↦ EReal.coe_le_coe_iff.mpr ?_
    rw [intervalAvg, intervalIntegral_asymHat_of_nonpos_of_nonneg A B hy hx.le,
      inv_mul_le_iff₀ (by linarith : 0 < x - y)]
    have : A * (A * y ^ 2 + B * x ^ 2 - 2 * μ * x * (x - y)) = (A * y + μ * x) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (A * y + μ * x)]
  · set y₀ : ℝ := -(μ / A) * x
    have hy₀ : y₀ ≤ 0 := by have := div_pos hμ_pos hA; nlinarith
    refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (le_iSup_of_le y₀ <| le_iSup_of_le hy₀ le_rfl)
    rw [intervalAvg, intervalIntegral_asymHat_of_nonpos_of_nonneg A B hy₀ hx.le]
    have hAy : A * y₀ = -μ * x := by dsimp [y₀]; field_simp [hA.ne']
    rw [show -(A * y₀ ^ 2 + B * x ^ 2) / 2 = (x - y₀) * (-μ * x) by nlinarith [hquad],
      inv_mul_cancel_left₀ (by linarith : x - y₀ ≠ 0)]

/-- Exact closed-form formula for `signedMaximal1D (asymHat A B) x` when `A, B, x > 0`. -/
theorem signedMaximal1D_asymHat_of_pos {A B x : ℝ} (hA : 0 < A) (hB : 0 < B) (hx : 0 < x) :
    signedMaximal1D (asymHat A B) x = -(Real.sqrt (A * (A + B)) - A) * x := by
  rw [signedMaximal1D, eSignedMaximal1D_asymHat_of_pos hA hB hx, EReal.toReal_coe]

/-- Exact closed-form formula for `signedMaximal1D (asymHat A B) x` when `A, B > 0` and `x < 0`. -/
theorem signedMaximal1D_asymHat_of_neg {A B x : ℝ} (hA : 0 < A) (hB : 0 < B) (hx : x < 0) :
    signedMaximal1D (asymHat A B) x = (Real.sqrt (B * (B + A)) - B) * x := by
  have h := signedMaximal1D_comp_neg (asymHat A B) (-x)
  rw [neg_neg, show (fun t ↦ asymHat A B (-t)) = asymHat B A from funext (asymHat_neg A B)] at h
  rw [← h, signedMaximal1D_asymHat_of_pos hB hA (neg_pos.mpr hx)]; ring

/-- `HasDerivAt` formula for `signedMaximal1D (asymHat A B)` on `(0, ∞)`. -/
theorem hasDerivAt_signedMaximal1D_asymHat_of_pos {A B x : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hx : 0 < x) :
    HasDerivAt (signedMaximal1D (asymHat A B)) (-(Real.sqrt (A * (A + B)) - A)) x := by
  refine (by simpa using (hasDerivAt_id x).const_mul (-(Real.sqrt (A * (A + B)) - A)) :
    HasDerivAt (fun t ↦ -(Real.sqrt (A * (A + B)) - A) * t)
      (-(Real.sqrt (A * (A + B)) - A)) x).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with _ ht; exact signedMaximal1D_asymHat_of_pos hA hB ht

/-- Exact derivative formula for `signedMaximal1D (asymHat A B)` on `(0, ∞)`. -/
theorem deriv_signedMaximal1D_asymHat_of_pos {A B x : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hx : 0 < x) :
    deriv (signedMaximal1D (asymHat A B)) x = -(Real.sqrt (A * (A + B)) - A) :=
  (hasDerivAt_signedMaximal1D_asymHat_of_pos hA hB hx).deriv

/-- Slope-disturbance amplification for `asymHat`: when `0 < A`, `64 * A ≤ B`, `0 ≤ ε ≤ 1`, and
`0 < x`, perturbing the left slope by `ε * A` perturbs `(M f)'(x)` by at least `ε √(A B) / 5`. -/
theorem deriv_signedMaximal1D_asymHat_perturbation_ge {A B ε x : ℝ}
    (hA : 0 < A) (hAB : 64 * A ≤ B) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hx : 0 < x) :
    ε * Real.sqrt (A * B) / 5 ≤
      |deriv (signedMaximal1D (asymHat ((1 + ε) * A) B)) x -
        deriv (signedMaximal1D (asymHat A B)) x| := by
  have hB : 0 < B := by linarith
  have hA' : 0 < (1 + ε) * A := mul_pos (by linarith) hA
  rw [deriv_signedMaximal1D_asymHat_of_pos hA' hB hx, deriv_signedMaximal1D_asymHat_of_pos hA hB hx]
  set S₀ : ℝ := Real.sqrt (A * (A + B))
  set S₁ : ℝ := Real.sqrt ((1 + ε) * A * ((1 + ε) * A + B))
  have hAB_nn : 0 ≤ A * B := by positivity
  have hS₁_le : S₁ ≤ (3 / 2 : ℝ) * Real.sqrt (A * B) := by
    have h1 : (1 + ε) * A * ((1 + ε) * A + B) ≤ (3 / 2 : ℝ) ^ 2 * (A * B) := by
      have hε_sq : (1 + ε) ^ 2 * A ^ 2 ≤ 4 * A ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg A)
      have hA_ab : 64 * A ^ 2 ≤ A * B := by nlinarith
      have hB_ab : (1 + ε) * (A * B) ≤ 2 * (A * B) :=
        mul_le_mul_of_nonneg_right (by linarith) hAB_nn
      rw [show (1 + ε) * A * ((1 + ε) * A + B) = (1 + ε) ^ 2 * A ^ 2 + (1 + ε) * (A * B) by ring,
        show (3 / 2 : ℝ) ^ 2 = 9 / 4 by norm_num]; linarith
    exact (Real.sqrt_le_sqrt h1).trans_eq
      (by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)])
  have hdiff_sq : (S₁ - S₀) * (S₁ + S₀) = (2 * ε + ε ^ 2) * A ^ 2 + ε * A * B := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ A * (A + B)),
      Real.sq_sqrt (by positivity : 0 ≤ (1 + ε) * A * ((1 + ε) * A + B))]
  have hS_diff_ge : ε * Real.sqrt (A * B) / 3 ≤ S₁ - S₀ := by
    have hrhs_nn : 0 ≤ (2 * ε + ε ^ 2) * A ^ 2 + ε * A * B := by positivity
    have hdiff_nn : 0 ≤ S₁ - S₀ := nonneg_of_mul_nonneg_left (hdiff_sq.symm ▸ hrhs_nn)
      (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by positivity)))
    have hmul : ε * A * B ≤ (S₁ - S₀) * (3 * Real.sqrt (A * B)) :=
      calc ε * A * B ≤ (2 * ε + ε ^ 2) * A ^ 2 + ε * A * B := le_add_of_nonneg_left (by positivity)
        _ = (S₁ - S₀) * (S₁ + S₀) := hdiff_sq.symm
        _ ≤ (S₁ - S₀) * (3 * Real.sqrt (A * B)) := mul_le_mul_of_nonneg_left (by linarith) hdiff_nn
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]; nlinarith [Real.sq_sqrt hAB_nn]
  have hA_le : A ≤ Real.sqrt (A * B) / 8 := by
    have : 8 * A ≤ Real.sqrt (A * B) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 8 * A)]; exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hεA_le := mul_le_mul_of_nonneg_left hA_le hε0
  rw [show -(S₁ - (1 + ε) * A) - -(S₀ - A) = -((S₁ - S₀) - ε * A) by ring, abs_neg]
  have : 0 ≤ ε * Real.sqrt (A * B) := mul_nonneg hε0 (Real.sqrt_nonneg _)
  exact (by linarith : ε * Real.sqrt (A * B) / 5 ≤ (S₁ - S₀) - ε * A).trans (le_abs_self _)

/-! #### Symmetric double-bump construction -/

/-- Symmetric double-bump shift construction: `doubleBump g s x = g (x + s) + g (x - s)`. -/
def doubleBump (g : ℝ → ℝ) (s x : ℝ) : ℝ := g (x + s) + g (x - s)

/-- Pointwise evaluation formula for `doubleBump g s`. -/
@[grind =] theorem doubleBump_apply (g : ℝ → ℝ) (s x : ℝ) :
    doubleBump g s x = g (x + s) + g (x - s) := by rfl

/-- If `g` is even, then `doubleBump g s` is even. -/
theorem doubleBump_even {g : ℝ → ℝ} (heven : ∀ t : ℝ, g (-t) = g t) (s x : ℝ) :
    doubleBump g s (-x) = doubleBump g s x := by
  simp only [doubleBump_apply]
  rw [show g (-x + s) = g (x - s) by rw [← heven (x - s)]; congr 1; ring,
    show g (-x - s) = g (x + s) by rw [← heven (x + s)]; congr 1; ring, add_comm]

/-- Continuity of `doubleBump g s` from continuity of `g`. -/
@[fun_prop] theorem continuous_doubleBump {g : ℝ → ℝ} (hg : Continuous g) (s : ℝ) :
    Continuous (doubleBump g s) :=
  (hg.comp (continuous_id.add continuous_const)).add (hg.comp (continuous_id.sub continuous_const))

/-- Local maximal reduction for `doubleBump`: if `g ∈ L¹_loc` is even, antitone on `(0, ∞)`, and
vanishes outside `(-s, s)` (`s > 0`), then on `[-s, 0]` `eSignedMaximal1D (doubleBump g s) x =
eSignedMaximal1D g (x + s)`. -/
theorem eSignedMaximal1D_doubleBump_of_mem_Icc_neg_zero {g : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hg : LocallyIntegrable g volume) (heven : ∀ t : ℝ, g (-t) = g t)
    (hanti : AntitoneOn g (Set.Ioi 0)) (hsupp : ∀ t : ℝ, s ≤ |t| → g t = 0)
    {x : ℝ} (hx : x ∈ Set.Icc (-s) 0) :
    eSignedMaximal1D (doubleBump g s) x = eSignedMaximal1D g (x + s) := by
  have locShift : ∀ c : ℝ, LocallyIntegrable (fun t ↦ g (t + c)) volume := fun c ↦
    (locallyIntegrable_map_homeomorph (Homeomorph.addRight c)).mp
      (by rwa [show Measure.map (Homeomorph.addRight c) (volume : Measure ℝ) = volume from
        (measurePreserving_add_right volume c).map_eq])
  have hg_add := locShift s
  have hdb_loc : LocallyIntegrable (doubleBump g s) volume :=
    hg_add.add (by simpa [sub_eq_add_neg] using locShift (-s))
  have hg_nn_ae : ∀ᵐ t ∂volume, 0 ≤ g t := by
    have hz : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
    filter_upwards [hz] with t ht
    by_cases hts : s ≤ |t|
    · rw [hsupp t hts]
    · push Not at hts
      have hgt : g t = g |t| := by
        rcases le_or_gt 0 t with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, heven]
      rw [hgt, ← hsupp s (by rw [abs_of_pos hs])]; exact hanti (abs_pos.mpr ht) hs hts.le
  have hle_ae : (fun t ↦ g (t + s)) ≤ᵐ[volume] doubleBump g s := by
    filter_upwards [(measurePreserving_sub_right (volume : Measure ℝ) s).quasiMeasurePreserving.ae
      hg_nn_ae] with _ ht; simp only [doubleBump_apply]; linarith
  refine le_antisymm (eSignedMaximal1D_le_iff.mpr fun a b hax hxb ↦ ?_) ?_
  · have hleft_eq : ∀ u v : ℝ, v ≤ 0 → u ≤ v →
        intervalAvg (doubleBump g s) u v = intervalAvg g (u + s) (v + s) := fun u v hv huv ↦ by
      have hc : ∀ᵐ t ∂volume, t ∈ Set.uIoc u v → doubleBump g s t = g (t + s) :=
        ae_of_all _ fun t ht ↦ by
          have ht2 := (Set.uIoc_of_le huv ▸ ht).2
          simp [doubleBump_apply, hsupp (t - s) (by rw [abs_of_nonpos (by linarith)]; linarith)]
      rw [intervalAvg_congr_ae_uIoc hc, intervalAvg_comp_add]
    by_cases hb0 : b ≤ 0
    · rw [hleft_eq a b hb0 (hax.trans hxb).le]
      exact intervalAvg_le_eSignedMaximal1D (by linarith) (by linarith)
    · push Not at hb0
      have ha0 : a < 0 := hax.trans_le hx.2
      refine (EReal.coe_le_coe_iff.mpr (intervalAvg_le_max_split ha0 hb0
        (locInt_intervalIntegrable hdb_loc a 0) (locInt_intervalIntegrable hdb_loc 0 b))).trans ?_
      have hR_eq : intervalAvg (doubleBump g s) 0 b = intervalAvg g (s - b) s := by
        have hc : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 b → doubleBump g s t = g (t - s) :=
          ae_of_all _ fun t ht ↦ by
            have ht1 := (Set.uIoc_of_le hb0.le ▸ ht).1
            simp [doubleBump_apply, hsupp (t + s) (by rw [abs_of_nonneg (by linarith)]; linarith)]
        have hcomp : intervalAvg (fun t ↦ g (t - s)) 0 b = intervalAvg g (-s) (b - s) := by
          simpa [sub_eq_add_neg] using intervalAvg_comp_add g (-s) 0 b
        have hneg : intervalAvg g (-s) (b - s) = intervalAvg g (s - b) s := by
          have h := intervalAvg_comp_neg g (-s) (b - s)
          rwa [show (fun t ↦ g (-t)) = g from funext heven, neg_neg,
            show -(b - s) = s - b by ring] at h
        rw [intervalAvg_congr_ae_uIoc hc, hcomp, hneg]
      rcases le_total (intervalAvg (doubleBump g s) a 0) (intervalAvg (doubleBump g s) 0 b) with
        h | h
      · rw [max_eq_right h, hR_eq]
        exact (intervalAvg_le_eSignedMaximal1D_of_ne hg (by linarith : s - b ≠ s)).trans
          (antitoneOn_eSignedMaximal1D_Ici hg hanti
            (Set.mem_Ici.mpr (by linarith [hx.1])) (Set.mem_Ici.mpr hs.le) (by linarith [hx.2]))
      · rw [max_eq_left h, hleft_eq a 0 le_rfl ha0.le, zero_add]
        exact intervalAvg_le_eSignedMaximal1D_of_mem_Icc hg (by linarith) (by linarith [hx.2])
          (by linarith)
  · rw [← eSignedMaximal1D_comp_add g s x]; exact eSignedMaximal1D_mono_ae hg_add hdb_loc hle_ae x

/-- Symmetric local maximal reduction for `doubleBump` on `[0, s]`. -/
theorem eSignedMaximal1D_doubleBump_of_mem_Icc_zero {g : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hg : LocallyIntegrable g volume) (heven : ∀ t : ℝ, g (-t) = g t)
    (hanti : AntitoneOn g (Set.Ioi 0)) (hsupp : ∀ t : ℝ, s ≤ |t| → g t = 0)
    {x : ℝ} (hx : x ∈ Set.Icc 0 s) :
    eSignedMaximal1D (doubleBump g s) x = eSignedMaximal1D g (x - s) := by
  have h1 := eSignedMaximal1D_doubleBump_of_mem_Icc_neg_zero hs hg heven hanti hsupp
    (x := -x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hM_db := eSignedMaximal1D_comp_neg (doubleBump g s) x
  rw [show (fun t ↦ doubleBump g s (-t)) = doubleBump g s from funext (doubleBump_even heven s)]
    at hM_db
  have hM_g := eSignedMaximal1D_comp_neg g (x - s)
  rw [show (fun t ↦ g (-t)) = g from funext heven, show -(x - s) = -x + s by ring] at hM_g
  rw [hM_db, h1, ← hM_g]

/-- Real-valued local maximal reduction for `doubleBump` on `[-s, 0]`. -/
theorem signedMaximal1D_doubleBump_of_mem_Icc_neg_zero {g : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hg : LocallyIntegrable g volume) (heven : ∀ t : ℝ, g (-t) = g t)
    (hanti : AntitoneOn g (Set.Ioi 0)) (hsupp : ∀ t : ℝ, s ≤ |t| → g t = 0)
    {x : ℝ} (hx : x ∈ Set.Icc (-s) 0) :
    signedMaximal1D (doubleBump g s) x = signedMaximal1D g (x + s) := by
  rw [signedMaximal1D, signedMaximal1D,
    eSignedMaximal1D_doubleBump_of_mem_Icc_neg_zero hs hg heven hanti hsupp hx]

/-- Real-valued local maximal reduction for `doubleBump` on `[0, s]`. -/
theorem signedMaximal1D_doubleBump_of_mem_Icc_zero {g : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hg : LocallyIntegrable g volume) (heven : ∀ t : ℝ, g (-t) = g t)
    (hanti : AntitoneOn g (Set.Ioi 0)) (hsupp : ∀ t : ℝ, s ≤ |t| → g t = 0)
    {x : ℝ} (hx : x ∈ Set.Icc 0 s) :
    signedMaximal1D (doubleBump g s) x = signedMaximal1D g (x - s) := by
  rw [signedMaximal1D, signedMaximal1D,
    eSignedMaximal1D_doubleBump_of_mem_Icc_zero hs hg heven hanti hsupp hx]

/-! #### Centered radius-restriction failure and nontrivial separation witnesses -/

private lemma intervalAvg_neg_abs_le_gap {c x r : ℝ} (hc : 0 < c) (hx : x ≠ 0)
    (hr : (1 + c) * |x| < r) :
    intervalAvg (fun t : ℝ ↦ -|t|) (x - r) (x + r) ≤ -|x| - c ^ 2 / (2 * (1 + c)) * |x| := by
  have hx_pos : 0 < |x| := abs_pos.mpr hx
  have hr_gt : |x| < r := by nlinarith
  have hr_pos : 0 < r := hx_pos.trans hr_gt
  rw [show (fun t : ℝ ↦ -|t|) = asymHat 1 1 from (funext asymHat_one_one).symm, intervalAvg,
    intervalIntegral_asymHat_of_nonpos_of_nonneg 1 1
      (by linarith [(abs_le.mp (le_refl |x|)).2]) (by linarith [(abs_le.mp (le_refl |x|)).1])]
  rw [show (x + r - (x - r))⁻¹ * (-(1 * (x - r) ^ 2 + 1 * (x + r) ^ 2) / 2) =
      -|x| - (r - |x|) ^ 2 / (2 * r) by field_simp [hr_pos.ne']; nlinarith [sq_abs x]]
  have hd1 : c * |x| < r - |x| := by linarith
  have hd2 : c / (1 + c) * r < r - |x| := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 1 + c)]; nlinarith
  have hprod : c * |x| * (c / (1 + c) * r) ≤ (r - |x|) ^ 2 := by
    rw [sq]; exact mul_le_mul hd1.le hd2.le (by positivity) (by linarith)
  have hgap : c ^ 2 / (2 * (1 + c)) * |x| ≤ (r - |x|) ^ 2 / (2 * r) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * r)]
    have : c ^ 2 / (2 * (1 + c)) * |x| * (2 * r) = c * |x| * (c / (1 + c) * r) := by
      field_simp [(by positivity : (1 + c) ≠ 0)]
    linarith
  linarith

/-- Failure of the centered radius-restriction hypothesis on `t ↦ -|t|`: for `c > 0` and `x ≠ 0`,
`sSup_{r > (1 + c)|x|} intervalAvg (-|·|) (x - r) (x + r) < centeredSignedMaximal1D (-|·|) x`. -/
theorem sSup_centered_gt_mul_lt_centeredSignedMaximal1D_neg_abs {c x : ℝ}
    (hc : 0 < c) (hx : x ≠ 0) :
    sSup ((fun r ↦ intervalAvg (fun t : ℝ ↦ -|t|) (x - r) (x + r)) ''
        {r : ℝ | (1 + c) * |x| < r}) < centeredSignedMaximal1D (fun t : ℝ ↦ -|t|) x := by
  have heq : (fun t : ℝ ↦ -|t|) = asymHat 1 1 := (funext asymHat_one_one).symm
  rw [heq, centeredSignedMaximal1D_asymHat (by norm_num) x, ← heq]
  have hgap_pos : 0 < c ^ 2 / (2 * (1 + c)) * |x| := by have := abs_pos.mpr hx; positivity
  have hne : ((fun r ↦ intervalAvg (fun t : ℝ ↦ -|t|) (x - r) (x + r)) ''
      {r : ℝ | (1 + c) * |x| < r}).Nonempty := ⟨_, (1 + c) * |x| + 1, by dsimp; linarith, rfl⟩
  have hle : sSup ((fun r ↦ intervalAvg (fun t : ℝ ↦ -|t|) (x - r) (x + r)) ''
      {r : ℝ | (1 + c) * |x| < r}) ≤ -|x| - c ^ 2 / (2 * (1 + c)) * |x| :=
    csSup_le hne fun _ ⟨_, hr, hv⟩ ↦ hv ▸ intervalAvg_neg_abs_le_gap hc hx hr
  exact hle.trans_lt (by linarith)

/-- Extended (`EReal`) version of the centered radius-restriction failure on `t ↦ -|t|`. -/
theorem iSup_centered_gt_mul_lt_eCenteredSignedMaximal1D_neg_abs {c x : ℝ}
    (hc : 0 < c) (hx : x ≠ 0) :
    (⨆ (r : ℝ) (_ : (1 + c) * |x| < r),
        (intervalAvg (fun t : ℝ ↦ -|t|) (x - r) (x + r) : EReal)) <
      eCenteredSignedMaximal1D (fun t : ℝ ↦ -|t|) x := by
  have heq : (fun t : ℝ ↦ -|t|) = asymHat 1 1 := (funext asymHat_one_one).symm
  rw [heq, eCenteredSignedMaximal1D_eq_of_concave (concaveOn_asymHat (by norm_num)) x, ← heq]
  have hgap_pos : 0 < c ^ 2 / (2 * (1 + c)) * |x| := by have := abs_pos.mpr hx; positivity
  refine lt_of_le_of_lt (iSup_le fun _ ↦ iSup_le fun hr ↦
    EReal.coe_le_coe_iff.mpr (intervalAvg_neg_abs_le_gap hc hx hr)) ?_
  exact EReal.coe_lt_coe_iff.mpr (by linarith)

/-- Negative-value witness distinguishing `signedMaximal1D` from unsigned maximal operators. -/
theorem signedMaximal1D_const_neg_lt_zero : signedMaximal1D (fun _ ↦ (-1 : ℝ)) 0 < 0 := by
  rw [signedMaximal1D_const]; norm_num

/-- Negative-value witness for `centeredSignedMaximal1D`. -/
theorem centeredSignedMaximal1D_const_neg_lt_zero :
    centeredSignedMaximal1D (fun _ ↦ (-1 : ℝ)) 0 < 0 := by
  rw [centeredSignedMaximal1D_const]; norm_num

/-- Strict separation: `centeredSignedMaximal1D f 1 < signedMaximal1D f 1` on `asymHat 1 1`. -/
theorem centeredSignedMaximal1D_lt_signedMaximal1D_asymHat_one_one :
    centeredSignedMaximal1D (asymHat 1 1) 1 < signedMaximal1D (asymHat 1 1) 1 := by
  rw [centeredSignedMaximal1D_asymHat (by norm_num), asymHat_of_pos 1 1 zero_lt_one,
    signedMaximal1D_asymHat_of_pos zero_lt_one zero_lt_one zero_lt_one]
  have h : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  norm_num [h]

/-- Unbounded witness: `eSignedMaximal1D id x = ⊤` for every `x : ℝ`. -/
theorem eSignedMaximal1D_id_eq_top (x : ℝ) : eSignedMaximal1D (fun t : ℝ ↦ t) x = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun z hz ↦ ?_
  induction z using EReal.rec with
  | bot => exact bot_le
  | top => exact (lt_irrefl _ hz).elim
  | coe M =>
    set b : ℝ := max (x + 1) (2 * M - (x - 1) + 1)
    have hxb : x < b := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have havg : intervalAvg (fun t : ℝ ↦ t) (x - 1) b = ((x - 1) + b) / 2 := by
      rw [intervalAvg, integral_id]; field_simp [(by linarith : b - (x - 1) ≠ 0)]; ring
    exact (EReal.coe_le_coe_iff.mpr (by
      rw [havg]; linarith [le_max_right (x + 1) (2 * M - (x - 1) + 1)])).trans
      (intervalAvg_le_eSignedMaximal1D (by linarith) hxb)

/-- Contrasting finite witness on the same map `id`: `eCenteredSignedMaximal1D id x = x`. -/
theorem eCenteredSignedMaximal1D_id (x : ℝ) :
    eCenteredSignedMaximal1D (fun t : ℝ ↦ t) x = (x : EReal) :=
  eCenteredSignedMaximal1D_eq_of_concave (LinearMap.id.concaveOn convex_univ) x

/-- Non-concave witness where `eCenteredSignedMaximal1D` reaches `⊤` at `0`. -/
theorem eCenteredSignedMaximal1D_sq_zero_eq_top :
    eCenteredSignedMaximal1D (fun t : ℝ ↦ t ^ 2) 0 = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun z hz ↦ ?_
  induction z using EReal.rec with
  | bot => exact bot_le
  | top => exact (lt_irrefl _ hz).elim
  | coe M =>
    set r : ℝ := max 1 (Real.sqrt (3 * max M 0) + 1)
    have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have havg : intervalAvg (fun t : ℝ ↦ t ^ 2) (0 - r) (0 + r) = r ^ 2 / 3 := by
      rw [intervalAvg, zero_sub, zero_add, integral_pow 2]; field_simp [hr.ne']; ring
    have hsq : 3 * max M 0 ≤ r ^ 2 := by
      have h := mul_self_le_mul_self (Real.sqrt_nonneg _)
        (le_trans (by linarith) (le_max_right _ _) : Real.sqrt (3 * max M 0) ≤ r)
      rwa [← sq, ← sq, Real.sq_sqrt (by positivity)] at h
    exact (EReal.coe_le_coe_iff.mpr (by linarith [le_max_left M 0])).trans
      (havg ▸ intervalAvg_le_eCenteredSignedMaximal1D (f := fun t : ℝ ↦ t ^ 2) (x := 0) hr)

end ProfilesAndWitnesses

end PaperLib.MeasureTheory

end
