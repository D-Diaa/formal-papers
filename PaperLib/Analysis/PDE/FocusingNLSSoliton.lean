module

public import PaperLib.Analysis.Sobolev.HalfLine
public import PaperLib.Analysis.Sobolev.RealLineH2

import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Whole-Line Focusing NLS Energy and Soliton Ground States

One-dimensional focusing nonlinear Schrödinger (NLS) energy minimization on the real line for all
subcritical exponents `2 < p < 6` and prescribed `L²` masses `0 < μ`, working on
`PaperLib.FocusingNLS.RealLineH1 := TauCeti.W1p (volume : Measure ℝ) ⊤ 2`.

## Main definitions

- `PaperLib.FocusingNLS.RealLineH1`, `PaperLib.FocusingNLS.realLineEval`,
  `PaperLib.FocusingNLS.realLineH1OfHalfLineZero`, `PaperLib.FocusingNLS.realLineEnergy`
- `PaperLib.FocusingNLS.solitonAlpha`, `PaperLib.FocusingNLS.solitonBeta`,
  `PaperLib.FocusingNLS.solitonBase`, `PaperLib.FocusingNLS.solitonBaseMass`,
  `PaperLib.FocusingNLS.lineSoliton`, `PaperLib.FocusingNLS.solitonEnergyCoeff`,
  `PaperLib.FocusingNLS.lineSolitonH1`, `PaperLib.FocusingNLS.realLineExpAbs`

## Main results

- `PaperLib.FocusingNLS.tendsto_realLineEval_atTop`,
  `PaperLib.FocusingNLS.tendsto_realLineEval_atBot`,
  `PaperLib.FocusingNLS.realLineEval_sub_eq_integral_deriv`
- `PaperLib.FocusingNLS.lineSoliton_le_realLineEnergy`,
  `PaperLib.FocusingNLS.realLineEval_ne_zero_of_realLineEnergy_eq`,
  `PaperLib.FocusingNLS.lineSoliton_lt_halfLineZero_energy`,
  `PaperLib.FocusingNLS.realLineEnergy_lineSolitonH1_four_lt_expAbs`

## References

- M. I. Weinstein, *Nonlinear Schrödinger equations and sharp interpolation estimates*,
  Comm. Math. Phys. 87 (1983), https://doi.org/10.1007/bf01208265
- T. Cazenave, *Semilinear Schrödinger Equations*, AMS, 2003, https://doi.org/10.1090/cln/010
- R. Adami, E. Serra, P. Tilli, *NLS ground states on graphs*, Calc. Var. PDE (2014),
  https://doi.org/10.1007/s00526-014-0804-z
- R. Adami, E. Serra, P. Tilli, *Threshold phenomena and existence results for NLS ground states
  on metric graphs*, J. Funct. Anal. 271 (2016), https://doi.org/10.1016/j.jfa.2016.04.004
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.FocusingNLS

local instance instFactOneLeTwo : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma restrict_top_vol :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  rw [Opens.coe_top, Measure.restrict_univ]

/-! ### 1. Whole-line Sobolev space `RealLineH1`, `realLineEval`, and `realLineEnergy` -/

/-- The whole-line first-order Hilbert Sobolev space `H¹(ℝ) = W^{1,2}(ℝ)`. -/
abbrev RealLineH1 : Type := W1p (volume : Measure ℝ) ⊤ 2

private def realLineEvalCLM : RealLineH1 →L[ℝ] BoundedContinuousFunction ℝ ℝ :=
  HolderSpace.toBoundedContinuousFunctionCLM.comp
    (W1p.morreyEmbedding (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) (by simp))

/-- Canonical global continuous representative of `u ∈ H¹(ℝ)` obtained via Morrey's embedding. -/
def realLineEval (u : RealLineH1) (x : ℝ) : ℝ := realLineEvalCLM u x

theorem realLineEval_def (u : RealLineH1) (x : ℝ) :
    realLineEval u x = HolderSpace.toBoundedContinuousFunctionCLM
      (W1p.morreyEmbedding (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
        (by simp : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0))
        (u : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞))) x := (rfl)

/-- The canonical representative `realLineEval u` is continuous on `ℝ`. -/
theorem continuous_realLineEval (u : RealLineH1) : Continuous (realLineEval u) :=
  (realLineEvalCLM u).continuous

/-- The canonical representative `realLineEval u` agrees a.e. on `ℝ` with `h1ValueL u`. -/
theorem value_ae_eq_realLineEval (u : RealLineH1) :
    (h1ValueL u : ℝ → ℝ) =ᵐ[volume] realLineEval u := by
  filter_upwards [W1p.value_ae_eq_morreyEmbedding (mu := (volume : Measure ℝ))
    (p := (2 : ℝ≥0)) (by simp) (u : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞))] with x hx
  rw [coeFn_h1ValueL, realLineEval_def, HolderSpace.toBoundedContinuousFunctionCLM_apply,
    HolderSpace.toBoundedContinuousFunction_apply]; exact hx

/-- Any continuous function on `ℝ` agreeing a.e. with `h1ValueL u` equals `realLineEval u`. -/
theorem realLineEval_eq_of_continuous_ae_eq (u : RealLineH1) {f : ℝ → ℝ} (hf : Continuous f)
    (hae : (h1ValueL u : ℝ → ℝ) =ᵐ[volume] f) (x : ℝ) : realLineEval u x = f x :=
  Measure.eqOn_Icc_of_ae_eq volume (by linarith : x - 1 ≠ x + 1)
    (ae_restrict_of_ae ((value_ae_eq_realLineEval u).symm.trans hae))
    (continuous_realLineEval u).continuousOn hf.continuousOn ⟨by linarith, by linarith⟩

/-- Pointwise equality of `realLineEval` determines the `H¹(ℝ)` element uniquely. -/
theorem realLineEval_injective : Function.Injective realLineEval := fun u v h ↦
  h1ValueL_injective <| Lp.ext <|
    (value_ae_eq_realLineEval u).trans (h ▸ (value_ae_eq_realLineEval v).symm)

@[simp, grind =] theorem realLineEval_zero (x : ℝ) : realLineEval 0 x = 0 := by simp [realLineEval]
@[simp, grind =] theorem realLineEval_add (u v : RealLineH1) (x : ℝ) :
    realLineEval (u + v) x = realLineEval u x + realLineEval v x := by simp [realLineEval]
@[simp, grind =] theorem realLineEval_smul (c : ℝ) (u : RealLineH1) (x : ℝ) :
    realLineEval (c • u) x = c * realLineEval u x := by simp [realLineEval]
@[simp, grind =] theorem realLineEval_neg (u : RealLineH1) (x : ℝ) :
    realLineEval (-u) x = -realLineEval u x := by simp [realLineEval]
@[simp, grind =] theorem realLineEval_sub (u v : RealLineH1) (x : ℝ) :
    realLineEval (u - v) x = realLineEval u x - realLineEval v x := by simp [realLineEval]

@[simp, grind =] theorem realLineEval_abs (u : RealLineH1) (x : ℝ) :
    realLineEval (W1p.abs ENNReal.ofNat_ne_top u) x = |realLineEval u x| := by
  refine realLineEval_eq_of_continuous_ae_eq _ (continuous_realLineEval u).abs ?_ x
  filter_upwards [(W1p.value_abs_ae ENNReal.ofNat_ne_top u).filter_mono
    (ae_mono restrict_top_vol.ge), value_ae_eq_realLineEval u] with t ht hvt
  rw [coeFn_h1ValueL, ht, ← coeFn_h1ValueL, hvt]

@[grind =] theorem norm_h1ValueL_abs (u : RealLineH1) :
    ‖h1ValueL (W1p.abs ENNReal.ofNat_ne_top u)‖ = ‖h1ValueL u‖ := by
  have hae : ∀ᵐ x ∂(volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ),
      ‖W1p.value (W1p.abs ENNReal.ofNat_ne_top u) x‖ = ‖W1p.value u x‖ :=
    (W1p.value_abs_ae ENNReal.ofNat_ne_top u).mono fun _ hx ↦ by
      rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  rw [norm_h1ValueL, norm_h1ValueL]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hae.mono fun _ h ↦ h.le))
    (Lp.norm_le_norm_of_ae_le (hae.mono fun _ h ↦ h.ge))

@[grind =] theorem norm_h1DerivL_abs (u : RealLineH1) :
    ‖h1DerivL (W1p.abs ENNReal.ofNat_ne_top u)‖ = ‖h1DerivL u‖ := by
  rw [norm_h1DerivL, norm_h1DerivL]; have hae := W1p.norm_gradient_abs_ae ENNReal.ofNat_ne_top u
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hae.mono fun _ h ↦ h.le))
    (Lp.norm_le_norm_of_ae_le (hae.mono fun _ h ↦ h.ge))

private lemma realLineEval_eq_halfLine (u : RealLineH1) {x : ℝ} (hx : 0 ≤ x) :
    realLineEval u x = W1p.halfLineEval (W1p.restrictL (le_top : W1p.halfLineOpens ≤ ⊤) u) x :=
  (W1p.halfLineEval_eq_of_continuousOn_ae_eq _ (continuous_realLineEval u).continuousOn
    ((W1p.value_restrictL_ae (le_top : W1p.halfLineOpens ≤ ⊤) u).trans (ae_restrict_of_ae
      ((value_ae_eq_realLineEval u).mono fun _ h ↦ by rwa [coeFn_h1ValueL] at h))) hx).symm

private def realNegEquiv : ℝ ≃ᵃⁱ[ℝ] ℝ := (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv

private lemma realLineEval_comp_neg (u : RealLineH1) (x : ℝ) :
    realLineEval (W1p.compAffineIsometryEquivL realNegEquiv (by simp : ((⊤ : Opens ℝ) : Set ℝ) =
      realNegEquiv ⁻¹' ((⊤ : Opens ℝ) : Set ℝ)) u) x = realLineEval u (-x) := by
  refine realLineEval_eq_of_continuous_ae_eq _
    ((continuous_realLineEval u).comp continuous_neg) ?_ x
  have h1 := (W1p.value_compAffineIsometryEquivL_ae realNegEquiv (by simp :
    ((⊤ : Opens ℝ) : Set ℝ) = realNegEquiv ⁻¹' ((⊤ : Opens ℝ) : Set ℝ)) u).filter_mono
    (ae_mono restrict_top_vol.ge)
  have h2 := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    (value_ae_eq_realLineEval u)
  filter_upwards [h1, h2] with t ht1 ht2; rw [coeFn_h1ValueL, ht1, ← coeFn_h1ValueL]; exact ht2

/-- Every whole-line Sobolev function `u ∈ H¹(ℝ)` vanishes at `+∞`. -/
theorem tendsto_realLineEval_atTop (u : RealLineH1) : Tendsto (realLineEval u) atTop (𝓝 0) :=
  (W1p.tendsto_halfLineEval_atTop (W1p.restrictL (le_top : W1p.halfLineOpens ≤ ⊤) u)).congr' <|
    (eventually_ge_atTop (0 : ℝ)).mono fun _ hx ↦ (realLineEval_eq_halfLine u hx).symm

/-- Every whole-line Sobolev function `u ∈ H¹(ℝ)` vanishes at `-∞`. -/
theorem tendsto_realLineEval_atBot (u : RealLineH1) : Tendsto (realLineEval u) atBot (𝓝 0) := by
  let uNeg := W1p.compAffineIsometryEquivL realNegEquiv
    (by simp : ((⊤ : Opens ℝ) : Set ℝ) = realNegEquiv ⁻¹' ((⊤ : Opens ℝ) : Set ℝ)) u
  exact ((tendsto_realLineEval_atTop uNeg).comp tendsto_neg_atBot_atTop).congr fun x ↦ by
    simp only [Function.comp_apply, uNeg, realLineEval_comp_neg, neg_neg]

private lemma realLineEval_eq_Ioo {R₁ R₂ : ℝ} (hR : R₁ < R₂) (u : RealLineH1) {x : ℝ}
    (hx : x ∈ Icc R₁ R₂) :
    realLineEval u x = W1p.intervalRepresentativeL hR
      (W1p.restrictL (le_top : (⟨Ioo R₁ R₂, isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤) u) ⟨x, hx⟩ := by
  let uIoo := W1p.restrictL (le_top : (⟨Ioo R₁ R₂, isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤) u
  have hae : (fun t ↦ realLineEval u t) =ᵐ[volume.restrict (Icc R₁ R₂)]
      (fun t ↦ W1p.intervalRepresentativeL hR uIoo (projIcc R₁ R₂ hR.le t)) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_of_ae ((value_ae_eq_realLineEval u).mono fun _ h ↦ by
        rwa [coeFn_h1ValueL] at h),
      W1p.value_restrictL_ae (le_top : (⟨Ioo R₁ R₂, isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤) u,
      W1p.value_ae_eq_intervalRepresentativeL hR uIoo] with t ht0 ht1 ht2
    rw [← ht0, ← ht1, ht2]
  simpa only [Function.comp_apply, projIcc_of_mem hR.le hx] using Measure.eqOn_Icc_of_ae_eq
    volume hR.ne hae (continuous_realLineEval u).continuousOn
    ((W1p.intervalRepresentativeL hR uIoo).continuous.comp continuous_projIcc).continuousOn hx

/-- **Exact fundamental theorem of calculus on `ℝ`** for `u ∈ H¹(ℝ)`:
`realLineEval u b - realLineEval u a = ∫ t in a..b, h1DerivL u t` for all `a, b : ℝ`. -/
theorem realLineEval_sub_eq_integral_deriv (u : RealLineH1) (a b : ℝ) :
    realLineEval u b - realLineEval u a = ∫ t in a..b, (h1DerivL u : ℝ → ℝ) t := by
  have hR : min a b - 1 < max a b + 1 := by linarith [min_le_max (a := a) (b := b)]
  have ha : a ∈ Icc (min a b - 1) (max a b + 1) :=
    ⟨by linarith [min_le_left a b], by linarith [le_max_left a b]⟩
  have hb : b ∈ Icc (min a b - 1) (max a b + 1) :=
    ⟨by linarith [min_le_right a b], by linarith [le_max_right a b]⟩
  rw [realLineEval_eq_Ioo hR u hb, realLineEval_eq_Ioo hR u ha,
    ← W1p.integral_gradient_eq_intervalRepresentativeL_sub hR (W1p.restrictL
      (le_top : (⟨Ioo (min a b - 1) (max a b + 1), isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤) u)
      ⟨a, ha⟩ ⟨b, hb⟩]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (W1p.gradient_restrictL_ae (le_top :
    (⟨Ioo (min a b - 1) (max a b + 1), isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤) u)] with t ht hm
  rw [coeFn_h1DerivL]; exact ht ((mem_uIoc.mp hm).elim
    (fun ⟨h1, h2⟩ ↦ ⟨ha.1.trans_lt h1, h2.trans_lt (by linarith [le_max_right a b])⟩)
    (fun ⟨h1, h2⟩ ↦ ⟨hb.1.trans_lt h1, h2.trans_lt (by linarith [le_max_left a b])⟩))

private lemma integrable_realLineEval_sq (u : RealLineH1) :
    Integrable (fun x : ℝ ↦ (realLineEval u x) ^ 2) volume :=
  ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp (h1ValueL u))).congr
    ((value_ae_eq_realLineEval u).mono fun _ hx ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs, hx])

/-- The `L²(ℝ)` integral of `(realLineEval u)^2` equals `‖h1ValueL u‖ ^ 2`. -/
theorem integral_realLineEval_sq_eq (u : RealLineH1) :
    ∫ x : ℝ, (realLineEval u x) ^ 2 = ‖h1ValueL u‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (h1ValueL u)]
  exact integral_congr_ae <| (value_ae_eq_realLineEval u).mono fun _ hx ↦ by
    dsimp only; rw [Real.norm_eq_abs, sq_abs, hx]

private lemma integrable_h1DerivL_sq (u : RealLineH1) :
    Integrable (fun x : ℝ ↦ ((h1DerivL u : ℝ → ℝ) x) ^ 2) volume := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp (h1DerivL u))

private lemma integral_h1DerivL_sq_eq (u : RealLineH1) :
    ∫ x : ℝ, ((h1DerivL u : ℝ → ℝ) x) ^ 2 = ‖h1DerivL u‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (h1DerivL u)]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])

private lemma norm_restrictL_le_self {U : Opens ℝ} (u : RealLineH1) :
    ‖W1p.restrictL (le_top : U ≤ ⊤) u‖ ≤ ‖u‖ := by
  rw [← Submodule.norm_coe, W1p.coe_restrictL]
  exact Sobolev1JetLp.norm_restrictL_le (le_top : U ≤ ⊤) (u : Sobolev1JetLp volume ⊤ 2)

/-- Uniform `L^∞` embedding bound `|realLineEval u x| ≤ ‖u‖` for `u ∈ H¹(ℝ)`. -/
theorem abs_realLineEval_le_norm (u : RealLineH1) (x : ℝ) : |realLineEval u x| ≤ ‖u‖ := by
  rcases le_total 0 x with hx | hx
  · rw [realLineEval_eq_halfLine u hx]
    exact (W1p.abs_halfLineEval_le_norm _ hx).trans (norm_restrictL_le_self u)
  · let uNeg := W1p.compAffineIsometryEquivL realNegEquiv
      (by simp : ((⊤ : Opens ℝ) : Set ℝ) = realNegEquiv ⁻¹' ((⊤ : Opens ℝ) : Set ℝ)) u
    rw [show realLineEval u x = realLineEval uNeg (-x) by rw [realLineEval_comp_neg, neg_neg],
      realLineEval_eq_halfLine uNeg (neg_nonneg.mpr hx)]
    exact (W1p.abs_halfLineEval_le_norm _ (neg_nonneg.mpr hx)).trans
      ((norm_restrictL_le_self uNeg).trans (W1p.norm_compAffineIsometryEquivL_le _ _ u))

/-- For every `2 ≤ p` and `u ∈ H¹(ℝ)`, `x ↦ |realLineEval u x| ^ p` is integrable on `ℝ`. -/
theorem integrable_abs_realLineEval_rpow {p : ℝ} (hp : 2 ≤ p) (u : RealLineH1) :
    Integrable (fun x : ℝ ↦ |realLineEval u x| ^ p) volume := by
  have hp0 : 0 < p := by linarith
  refine ((integrable_realLineEval_sq u).const_mul (‖u‖ ^ (p - 2))).mono'
    ((continuous_realLineEval u).abs.rpow_const fun _ ↦ Or.inr hp0.le).aestronglyMeasurable ?_
  filter_upwards with x; rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  rcases eq_or_lt_of_le (abs_nonneg (realLineEval u x)) with h0 | hpos
  · rw [← h0, Real.zero_rpow hp0.ne']; positivity
  · rw [show |realLineEval u x| ^ p = |realLineEval u x| ^ (p - 2) * (realLineEval u x) ^ 2 by
      rw [← sq_abs, ← Real.rpow_natCast |realLineEval u x| 2, ← Real.rpow_add hpos]; push_cast
      ring_nf]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hpos.le (abs_realLineEval_le_norm u x) (by linarith)) (sq_nonneg _)

/-! ### Whole-line FTC constructor, zero-extension, and energy -/

private lemma intervalIntegrable_memLp_two {g : ℝ → ℝ} (hg : MemLp g 2 volume) (a b : ℝ) :
    IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  exact (hg.mono_measure Measure.restrict_le_self).integrable Fact.out

private lemma ftc_split_zero {f g : ℝ → ℝ} (hg : MemLp g 2 volume)
    (hneg : ∀ c d, c ≤ d → d ≤ 0 → f d - f c = ∫ t in c..d, g t)
    (hpos : ∀ c d, 0 ≤ c → c ≤ d → f d - f c = ∫ t in c..d, g t)
    {a b : ℝ} (hab : a ≤ b) : f b - f a = ∫ t in a..b, g t := by
  rcases le_or_gt b 0 with hb0 | hb0
  · exact hneg a b hab hb0
  · rcases le_or_gt 0 a with ha0 | ha0
    · exact hpos a b ha0 hab
    · rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_memLp_two hg a 0) (intervalIntegrable_memLp_two hg 0 b),
        ← hneg a 0 ha0.le le_rfl, ← hpos 0 b le_rfl hb0.le]; ring

private lemma memLp_top_vol {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    MemLp f 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
  rwa [restrict_top_vol]

private def realLineH1OfFTC {f g : ℝ → ℝ} (hfc : Continuous f) (hfl : MemLp f 2 volume)
    (hgl : MemLp g 2 volume) (hftc : ∀ a b : ℝ, a ≤ b → f b - f a = ∫ t in a..b, g t) :
    RealLineH1 :=
  have hweak : HasWeakFDerivOn (volume : Measure ℝ) ⊤ f (fun x ↦ innerSL ℝ (g x)) := by
    have hline : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ f g 1 := by
      refine hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance,
        hfc.locallyIntegrable.locallyIntegrableOn _,
        (hgl.locallyIntegrable Fact.out).locallyIntegrableOn _, fun φ ↦ ?_⟩
      obtain ⟨A, hA⟩ := φ.hasCompactSupport.bddBelow
      obtain ⟨B, hB⟩ := φ.hasCompactSupport.bddAbove
      let a : ℝ := A - 1; let b : ℝ := max B A + 1
      have hg_int : IntegrableOn g (Ioo a b) volume := by
        have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
        exact (hgl.mono_measure Measure.restrict_le_self).integrable Fact.out
      have hw : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f g 1 :=
        (((hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo a b, isOpen_Ioo⟩) (v := 1)
          (f a)).add (hasWeakLineDerivOn_intervalIntegral_left hg_int)).congr_ae
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
              dsimp only [Pi.add_apply]; linarith [hftc a t ht.1.le])).congr_ae_deriv
          (EventuallyEq.of_eq (zero_add g))
      exact hw.integral_lineDeriv_smul_eq_neg_integral_smul ⟨φ, φ.contDiff, φ.hasCompactSupport,
        fun x hx ↦ ⟨by linarith [hA hx],
          (hB hx).trans_lt ((le_max_left B A).trans_lt (lt_add_one _))⟩⟩
    exact hasWeakFDerivOn_iff.mpr fun v ↦ by
      simpa [Pi.smul_def, smul_eq_mul, real_inner_comm, mul_comm] using hline.smul_direction v
  W1p.mk ((memLp_top_vol hfl).toLp f) ((memLp_top_vol hgl).toLp g)
    ((hweak.congr_ae (memLp_top_vol hfl).coeFn_toLp.symm).congr_ae_deriv
      ((memLp_top_vol hgl).coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx]))

private theorem realLineEval_ofFTC {f g : ℝ → ℝ} (hfc : Continuous f) (hfl : MemLp f 2 volume)
    (hgl : MemLp g 2 volume) (hftc : ∀ a b : ℝ, a ≤ b → f b - f a = ∫ t in a..b, g t) (x : ℝ) :
    realLineEval (realLineH1OfFTC hfc hfl hgl hftc) x = f x := by
  refine realLineEval_eq_of_continuous_ae_eq _ hfc ?_ x
  filter_upwards [(memLp_top_vol hfl).coeFn_toLp.filter_mono
    (ae_mono restrict_top_vol.ge)] with t ht
  rw [coeFn_h1ValueL, realLineH1OfFTC, W1p.value_mk]; exact ht

private theorem h1DerivL_ofFTC_ae {f g : ℝ → ℝ} (hfc : Continuous f) (hfl : MemLp f 2 volume)
    (hgl : MemLp g 2 volume) (hftc : ∀ a b : ℝ, a ≤ b → f b - f a = ∫ t in a..b, g t) :
    (h1DerivL (realLineH1OfFTC hfc hfl hgl hftc) : ℝ → ℝ) =ᵐ[volume] g := by
  filter_upwards [(memLp_top_vol hgl).coeFn_toLp.filter_mono
    (ae_mono restrict_top_vol.ge)] with x hx
  rw [coeFn_h1DerivL, realLineH1OfFTC, W1p.gradient_mk]; exact hx

private lemma memLp_ind_Ioi {h : ℝ → ℝ} (hh : MemLp h 2 (volume.restrict (Ioi 0))) :
    MemLp ((Ioi (0 : ℝ)).indicator h) 2 (volume : Measure ℝ) := by
  rw [memLp_two_iff_integrable_sq_norm
    ((aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr hh.aestronglyMeasurable)]
  exact ((integrable_indicator_iff measurableSet_Ioi).mpr
    ((memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh)).congr
    (Eventually.of_forall fun x ↦ by by_cases hx : 0 < x <;> simp [hx])

private lemma halfLineEval_nonpos_zero (w : W1p volume W1p.halfLineOpens 2)
    (hw0 : W1p.halfLineEval w 0 = 0) {x : ℝ} (hx : x ≤ 0) : W1p.halfLineEval w x = 0 :=
  hx.eq_or_lt.elim (fun h ↦ h ▸ hw0) (W1p.halfLineEval_of_neg w)

/-- **Zero-extension from `(0, ∞)` to `ℝ`**: extends `w ∈ H¹(0, ∞)` satisfying
`W1p.halfLineEval w 0 = 0` by `0` on `(-∞, 0]` into `RealLineH1`. -/
def realLineH1OfHalfLineZero (w : W1p volume W1p.halfLineOpens 2)
    (hw0 : W1p.halfLineEval w 0 = 0) : RealLineH1 :=
  let g := (Ioi (0 : ℝ)).indicator (W1p.gradient w : ℝ → ℝ)
  have hfc : Continuous (W1p.halfLineEval w) := by
    rw [← continuousOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ici 0 by
        ext x; simp only [mem_univ, mem_union, mem_Iic, mem_Ici, true_iff]; exact le_total x 0,
      continuousOn_union_iff_of_isClosed isClosed_Iic isClosed_Ici]
    exact ⟨(continuousOn_const (c := (0 : ℝ))).congr fun _ hx ↦
      halfLineEval_nonpos_zero w hw0 hx, W1p.continuousOn_halfLineEval w⟩
  have hfl : MemLp (W1p.halfLineEval w) 2 volume :=
    (memLp_ind_Ioi ((Lp.memLp (W1p.value w)).ae_eq (W1p.value_ae_eq_halfLineEval w))).ae_eq <|
      Eventually.of_forall fun x ↦ by
        by_cases hx : 0 < x
        · simp [hx]
        · simp [hx, halfLineEval_nonpos_zero w hw0 (not_lt.mp hx)]
  have hgl : MemLp g 2 volume := memLp_ind_Ioi (Lp.memLp (W1p.gradient w))
  have hneg : ∀ c d : ℝ, c ≤ d → d ≤ 0 → W1p.halfLineEval w d - W1p.halfLineEval w c =
      ∫ t in c..d, g t := fun c d hcd hd0 ↦ by
    rw [halfLineEval_nonpos_zero w hw0 hd0, halfLineEval_nonpos_zero w hw0 (hcd.trans hd0),
      sub_self, intervalIntegral.integral_of_le hcd, eq_comm]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
      indicator_of_notMem (not_lt.mpr (ht.2.trans hd0)) _
  have hpos : ∀ c d : ℝ, 0 ≤ c → c ≤ d → W1p.halfLineEval w d - W1p.halfLineEval w c =
      ∫ t in c..d, g t := fun c d hc0 hcd ↦ by
    rw [W1p.halfLineEval_sub_eq_integral_gradient w hc0 (hc0.trans hcd)]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
    rw [uIoc_of_le hcd] at ht; exact (indicator_of_mem (hc0.trans_lt ht.1) _).symm
  realLineH1OfFTC hfc hfl hgl fun _ _ hab ↦ ftc_split_zero hgl hneg hpos hab

@[simp, grind =] theorem realLineEval_of_halfLineZero (w : W1p volume W1p.halfLineOpens 2)
    (hw0 : W1p.halfLineEval w 0 = 0) (x : ℝ) :
    realLineEval (realLineH1OfHalfLineZero w hw0) x = W1p.halfLineEval w x := by
  unfold realLineH1OfHalfLineZero; exact realLineEval_ofFTC _ _ _ _ x

/-- For `x ≤ 0`, `realLineH1OfHalfLineZero w hw0` evaluates to `0`. -/
theorem realLineEval_of_halfLineZero_of_nonpos (w : W1p volume W1p.halfLineOpens 2)
    (hw0 : W1p.halfLineEval w 0 = 0) {x : ℝ} (hx : x ≤ 0) :
    realLineEval (realLineH1OfHalfLineZero w hw0) x = 0 := by
  rw [realLineEval_of_halfLineZero]; exact halfLineEval_nonpos_zero w hw0 hx

/-- Zero-extension from `(0, ∞)` preserves the squared `L²` value norm. -/
@[grind =] theorem norm_h1ValueL_sq_of_halfLineZero (w : W1p volume W1p.halfLineOpens 2)
    (hw0 : W1p.halfLineEval w 0 = 0) :
    ‖h1ValueL (realLineH1OfHalfLineZero w hw0)‖ ^ 2 = ‖W1p.value w‖ ^ 2 := by
  rw [← integral_realLineEval_sq_eq, show (fun x : ℝ ↦
      (realLineEval (realLineH1OfHalfLineZero w hw0) x) ^ 2) =
      (Ioi (0 : ℝ)).indicator (fun x ↦ (W1p.halfLineEval w x) ^ 2) by
    ext x; rw [realLineEval_of_halfLineZero]; by_cases hx : 0 < x
    · simp [hx]
    · simp [hx, halfLineEval_nonpos_zero w hw0 (not_lt.mp hx)],
    integral_indicator measurableSet_Ioi, ← W1p.integral_value_sq_eq_norm_value_sq w]
  exact integral_congr_ae ((W1p.value_ae_eq_halfLineEval w).symm.mono fun _ h ↦ congrArg (· ^ 2) h)

/-- Zero-extension from `(0, ∞)` preserves the squared `L²` weak-derivative norm. -/
@[grind =] theorem norm_h1DerivL_sq_of_halfLineZero (w : W1p volume W1p.halfLineOpens 2)
    (hw0 : W1p.halfLineEval w 0 = 0) :
    ‖h1DerivL (realLineH1OfHalfLineZero w hw0)‖ ^ 2 = ‖W1p.gradient w‖ ^ 2 := by
  rw [← integral_h1DerivL_sq_eq, integral_congr_ae (show (fun x : ℝ ↦
      ((h1DerivL (realLineH1OfHalfLineZero w hw0) : ℝ → ℝ) x) ^ 2) =ᵐ[volume]
      (Ioi (0 : ℝ)).indicator (fun x ↦ ‖(W1p.gradient w : ℝ → ℝ) x‖ ^ 2) from by
    filter_upwards [show (h1DerivL (realLineH1OfHalfLineZero w hw0) : ℝ → ℝ) =ᵐ[volume]
        (Ioi (0 : ℝ)).indicator (W1p.gradient w : ℝ → ℝ) from by
          unfold realLineH1OfHalfLineZero; exact h1DerivL_ofFTC_ae _ _ _ _] with x hx
    rw [hx]; by_cases hp : 0 < x <;> simp [hp, Real.norm_eq_abs, sq_abs]),
    integral_indicator measurableSet_Ioi]
  exact W1p.integral_norm_gradient_sq_eq_norm_gradient_sq w

/-- Zero-extension from `(0, ∞)` preserves the `L^p` integral for all `p > 0`. -/
theorem integral_abs_rpow_of_halfLineZero {p : ℝ} (hp : 0 < p)
    (w : W1p volume W1p.halfLineOpens 2) (hw0 : W1p.halfLineEval w 0 = 0) :
    ∫ x : ℝ, |realLineEval (realLineH1OfHalfLineZero w hw0) x| ^ p =
      ∫ x in Ioi (0 : ℝ), |W1p.halfLineEval w x| ^ p := by
  rw [show (fun x : ℝ ↦ |realLineEval (realLineH1OfHalfLineZero w hw0) x| ^ p) =
      (Ioi (0 : ℝ)).indicator (fun x ↦ |W1p.halfLineEval w x| ^ p) by
    ext x; rw [realLineEval_of_halfLineZero]; by_cases hx : 0 < x
    · simp [hx]
    · simp [hx, halfLineEval_nonpos_zero w hw0 (not_lt.mp hx), Real.zero_rpow hp.ne'],
    integral_indicator measurableSet_Ioi]

/-- The one-dimensional focusing NLS energy functional on `H¹(ℝ)`:
`E_p(u) = (1 / 2) ‖u'‖_{L²(ℝ)}² - (1 / p) ∫_ℝ |u(x)|^p dx`. -/
def realLineEnergy (p : ℝ) (u : RealLineH1) : ℝ :=
  (1 / 2 : ℝ) * ‖h1DerivL u‖ ^ 2 - (1 / p) * ∫ x : ℝ, |realLineEval u x| ^ p

theorem realLineEnergy_def (p : ℝ) (u : RealLineH1) : realLineEnergy p u =
    (1 / 2 : ℝ) * ‖h1DerivL u‖ ^ 2 - (1 / p) * ∫ x : ℝ, |realLineEval u x| ^ p := (rfl)

@[simp, grind =] theorem realLineEnergy_zero {p : ℝ} (hp : 0 < p) : realLineEnergy p 0 = 0 := by
  simp [realLineEnergy_def, Real.zero_rpow hp.ne']

/-- Taking the Sobolev modulus `|u|` preserves `realLineEnergy p`. -/
@[simp, grind =] theorem realLineEnergy_abs_eq (p : ℝ) (u : RealLineH1) :
    realLineEnergy p (W1p.abs ENNReal.ofNat_ne_top u) = realLineEnergy p u := by
  rw [realLineEnergy_def, realLineEnergy_def, norm_h1DerivL_abs]; simp [realLineEval_abs]

/-- Zero-extension from `(0, ∞)` preserves the focusing NLS energy for `p > 0`. -/
theorem realLineEnergy_of_halfLineZero {p : ℝ} (hp : 0 < p)
    (w : W1p volume W1p.halfLineOpens 2) (hw0 : W1p.halfLineEval w 0 = 0) :
    realLineEnergy p (realLineH1OfHalfLineZero w hw0) =
      (1 / 2 : ℝ) * ‖W1p.gradient w‖ ^ 2 -
        (1 / p) * ∫ x in Ioi (0 : ℝ), |W1p.halfLineEval w x| ^ p := by
  rw [realLineEnergy_def, norm_h1DerivL_sq_of_halfLineZero, integral_abs_rpow_of_halfLineZero hp]

/-! ### 2. Explicit 1D focusing NLS soliton for `2 < p < 6` and `0 < μ` -/

/-- Amplitude scaling exponent `α = 2 / (6 - p)` of the 1D focusing NLS soliton. -/
def solitonAlpha (p : ℝ) : ℝ := 2 / (6 - p)
theorem solitonAlpha_def (p : ℝ) : solitonAlpha p = 2 / (6 - p) := (rfl)

/-- Spatial scaling exponent `β = (p - 2) / (6 - p)` of the 1D focusing NLS soliton. -/
def solitonBeta (p : ℝ) : ℝ := (p - 2) / (6 - p)
theorem solitonBeta_def (p : ℝ) : solitonBeta p = (p - 2) / (6 - p) := (rfl)

/-- For `p < 6`, `solitonAlpha p` is strictly positive. -/
theorem solitonAlpha_pos {p : ℝ} (hp6 : p < 6) : 0 < solitonAlpha p := div_pos two_pos (by linarith)

/-- For `2 < p < 6`, `solitonBeta p` is strictly positive. -/
theorem solitonBeta_pos {p : ℝ} (hp2 : 2 < p) (hp6 : p < 6) : 0 < solitonBeta p :=
  div_pos (by linarith) (by linarith)

/-- Unit-frequency soliton profile
`Q_p(x) = (p / 2)^{1/(p - 2)} (cosh (((p - 2) / 2) x))^{-2/(p - 2)}` for `2 < p`. -/
def solitonBase (p x : ℝ) : ℝ :=
  (p / 2) ^ (1 / (p - 2)) * (Real.cosh (((p - 2) / 2) * x)) ^ (-(2 / (p - 2)))

theorem solitonBase_def (p x : ℝ) : solitonBase p x =
    (p / 2) ^ (1 / (p - 2)) * (Real.cosh (((p - 2) / 2) * x)) ^ (-(2 / (p - 2))) := (rfl)

/-- For `2 < p`, `solitonBase p` is strictly positive everywhere on `ℝ`. -/
theorem solitonBase_pos {p : ℝ} (hp : 2 < p) (x : ℝ) : 0 < solitonBase p x :=
  mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (Real.cosh_pos _) _)

@[simp, grind =] theorem solitonBase_zero (p : ℝ) : solitonBase p 0 = (p / 2) ^ (1 / (p - 2)) := by
  rw [solitonBase_def, mul_zero, Real.cosh_zero, Real.one_rpow, mul_one]

/-- The base soliton profile `solitonBase p` is even on `ℝ`. -/
@[simp, grind =] theorem solitonBase_even (p x : ℝ) : solitonBase p (-x) = solitonBase p x := by
  rw [solitonBase_def, solitonBase_def, mul_neg, Real.cosh_neg]

private lemma continuous_solitonBase (p : ℝ) : Continuous (solitonBase p) := by
  unfold solitonBase
  exact continuous_const.mul ((Real.continuous_cosh.comp (by fun_prop)).rpow_const
    fun _ ↦ Or.inl (Real.cosh_pos _).ne')

private lemma continuous_tanh_mul (r : ℝ) : Continuous (fun x : ℝ ↦ Real.tanh (r * x)) := by
  simp only [Real.tanh_eq_sinh_div_cosh]
  exact (Real.continuous_sinh.comp (by fun_prop)).div
    (Real.continuous_cosh.comp (by fun_prop)) fun _ ↦ (Real.cosh_pos _).ne'

/-- For `2 < p`, `solitonBase p` is strictly decreasing on `[0, ∞)`. -/
theorem solitonBase_strictAntiOn {p : ℝ} (hp : 2 < p) : StrictAntiOn (solitonBase p) (Ici 0) := by
  intro x hx y _ hxy; have hr : 0 < (p - 2) / 2 := by linarith
  have hcosh : Real.cosh (((p - 2) / 2) * x) < Real.cosh (((p - 2) / 2) * y) := by
    set a := ((p - 2) / 2) * x; set b := ((p - 2) / 2) * y
    have ha : 0 ≤ a := mul_nonneg hr.le hx; have hab : a < b := mul_lt_mul_of_pos_left hxy hr
    have hsum : Real.exp (-(a + b)) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    have hprod := mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr hab)) (sub_pos.mpr hsum)
    have h1 : Real.exp b * Real.exp (-(a + b)) = Real.exp (-a) := by rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp a * Real.exp (-(a + b)) = Real.exp (-b) := by rw [← Real.exp_add]; ring_nf
    rw [Real.cosh_eq, Real.cosh_eq]; linarith
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg (Real.cosh_pos _) hcosh
    (neg_neg_of_pos (div_pos two_pos (by linarith)))) (Real.rpow_pos_of_pos (by linarith) _)

private lemma two_div_mul_solitonBase_rpow {p : ℝ} (hp : 2 < p) (x : ℝ) :
    (2 / p) * (solitonBase p x) ^ p =
      (solitonBase p x) ^ 2 / (Real.cosh (((p - 2) / 2) * x)) ^ 2 := by
  have hpos := solitonBase_pos hp x; have hp2_ne : p - 2 ≠ 0 := by linarith
  have hsplit : (solitonBase p x) ^ p = (solitonBase p x) ^ (p - 2) * (solitonBase p x) ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_add hpos]; congr 1; ring
  have hrpow : (solitonBase p x) ^ (p - 2) = (p / 2) / (Real.cosh (((p - 2) / 2) * x)) ^ 2 := by
    rw [solitonBase_def, Real.mul_rpow (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (Real.cosh_pos _).le _), ← Real.rpow_mul (by linarith : 0 ≤ p / 2),
      ← Real.rpow_mul (Real.cosh_pos _).le, one_div_mul_cancel hp2_ne, Real.rpow_one,
      show -(2 / (p - 2)) * (p - 2) = -(2 : ℝ) by field_simp,
      Real.rpow_neg (Real.cosh_pos _).le, Real.rpow_two]; ring
  rw [hsplit, hrpow]; field_simp

private lemma hasDerivAt_cosh_real (y : ℝ) : HasDerivAt Real.cosh (Real.sinh y) y := by
  rw [funext Real.cosh_eq, Real.sinh_eq]; exact (((Real.hasDerivAt_exp y).add
    ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y))).div_const 2).congr_deriv (by ring)

private lemma hasDerivAt_tanh_real (y : ℝ) : HasDerivAt Real.tanh (1 / (Real.cosh y) ^ 2) y := by
  have hsinh : HasDerivAt Real.sinh (Real.cosh y) y := by
    rw [funext Real.sinh_eq, Real.cosh_eq]; exact (((Real.hasDerivAt_exp y).sub
      ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y))).div_const 2).congr_deriv (by ring)
  rw [funext Real.tanh_eq_sinh_div_cosh]
  refine (hsinh.div (hasDerivAt_cosh_real y) (Real.cosh_pos y).ne').congr_deriv ?_
  have hcs := Real.cosh_sq_sub_sinh_sq y; congr 1; nlinarith

/-- Pointwise classical derivative of `solitonBase p`:
`Q_p'(x) = -Q_p(x) tanh (((p - 2) / 2) x)` for `2 < p`. -/
theorem hasDerivAt_solitonBase {p : ℝ} (hp : 2 < p) (x : ℝ) :
    HasDerivAt (solitonBase p) (-solitonBase p x * Real.tanh (((p - 2) / 2) * x)) x := by
  set r : ℝ := (p - 2) / 2; set s : ℝ := -(2 / (p - 2)); have hp2_ne : p - 2 ≠ 0 := by linarith
  have hc_pos := Real.cosh_pos (r * x)
  have hcosh : HasDerivAt (fun y : ℝ ↦ Real.cosh (r * y)) (Real.sinh (r * x) * r) x :=
    (hasDerivAt_cosh_real (r * x)).comp x (by simpa using (hasDerivAt_id x).const_mul r)
  refine ((hcosh.rpow_const (Or.inl hc_pos.ne')).const_mul ((p / 2) ^ (1 / (p - 2)))).congr_deriv ?_
  have hrs : r * s = -1 := by simp only [r, s]; field_simp
  rw [solitonBase_def, Real.tanh_eq_sinh_div_cosh, Real.rpow_sub hc_pos, Real.rpow_one, show
      (p / 2) ^ (1 / (p - 2)) * (Real.sinh (r * x) * r * s * ((Real.cosh (r * x)) ^ s /
        Real.cosh (r * x))) = (p / 2) ^ (1 / (p - 2)) * ((r * s) * (Real.cosh (r * x)) ^ s *
        (Real.sinh (r * x) / Real.cosh (r * x))) by ring, hrs]; ring

private lemma deriv_solitonBase {p : ℝ} (hp : 2 < p) (x : ℝ) :
    deriv (solitonBase p) x = -solitonBase p x * Real.tanh (((p - 2) / 2) * x) :=
  (hasDerivAt_solitonBase hp x).deriv

private lemma tanh_sq_eq (y : ℝ) : (Real.tanh y) ^ 2 = 1 - 1 / (Real.cosh y) ^ 2 := by
  have hc := (Real.cosh_pos y).ne'; have hcs := Real.cosh_sq_sub_sinh_sq y
  rw [Real.tanh_eq_sinh_div_cosh, div_pow]; field_simp; linarith

/-- First-integral ODE identity for `solitonBase p`:
`(Q_p'(x))² = Q_p(x)² - (2 / p) Q_p(x)^p` for all `2 < p` and `x : ℝ`. -/
theorem deriv_sq_solitonBase {p : ℝ} (hp : 2 < p) (x : ℝ) :
    (deriv (solitonBase p) x) ^ 2 = (solitonBase p x) ^ 2 - (2 / p) * (solitonBase p x) ^ p := by
  rw [deriv_solitonBase hp, mul_pow, neg_sq, tanh_sq_eq, two_div_mul_solitonBase_rpow hp]; ring

/-- Global uniform exponential decay bound `solitonBase p x ≤ (2 p)^{1/(p - 2)} exp (-|x|)`
for `2 < p`. -/
theorem solitonBase_le_mul_exp_neg_abs {p : ℝ} (hp : 2 < p) (x : ℝ) :
    solitonBase p x ≤ (2 * p) ^ (1 / (p - 2)) * Real.exp (-|x|) := by
  have hp2 : 0 < p - 2 := by linarith
  have hr : 0 < (p - 2) / 2 := by linarith
  have hcosh_ge : Real.exp (((p - 2) / 2) * |x|) / 2 ≤ Real.cosh (((p - 2) / 2) * x) := by
    rw [← show |((p - 2) / 2) * x| = ((p - 2) / 2) * |x| by rw [abs_mul, abs_of_pos hr],
      Real.cosh_eq]
    rcases abs_cases (((p - 2) / 2) * x) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
      linarith [Real.exp_pos (((p - 2) / 2) * x), Real.exp_pos (-(((p - 2) / 2) * x))]
  have hrpow_le : (Real.cosh (((p - 2) / 2) * x)) ^ (-(2 / (p - 2))) ≤
      (4 : ℝ) ^ (1 / (p - 2)) * Real.exp (-|x|) := by
    refine (Real.rpow_le_rpow_of_nonpos (half_pos (Real.exp_pos _)) hcosh_ge
      (neg_nonpos.mpr (div_nonneg zero_le_two hp2.le))).trans_eq ?_
    rw [Real.div_rpow (Real.exp_pos _).le zero_le_two, ← Real.exp_mul,
      show ((p - 2) / 2) * |x| * -(2 / (p - 2)) = -|x| by field_simp, div_eq_mul_inv,
      ← Real.rpow_neg zero_le_two, neg_neg, show 2 / (p - 2) = (2 : ℝ) * (1 / (p - 2)) by ring,
      Real.rpow_mul zero_le_two, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, mul_comm]
  rw [solitonBase_def, show (2 * p) ^ (1 / (p - 2)) * Real.exp (-|x|) =
      (p / 2) ^ (1 / (p - 2)) * ((4 : ℝ) ^ (1 / (p - 2)) * Real.exp (-|x|)) by
    rw [← mul_assoc, ← Real.mul_rpow (by linarith : 0 ≤ p / 2) (by norm_num)]; ring_nf]
  exact mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg (by linarith) _)

private lemma integrable_solitonBase_rpow {p q : ℝ} (hp : 2 < p) (hq : 0 < q) :
    Integrable (fun x : ℝ ↦ (solitonBase p x) ^ q) volume := by
  set C := (2 * p) ^ (1 / (p - 2)); have hC : 0 < C := Real.rpow_pos_of_pos (by linarith) _
  refine ((integrable_exp_neg_mul_abs hq).const_mul (C ^ q)).mono'
    ((continuous_solitonBase p).rpow_const fun _ ↦ Or.inr hq.le).aestronglyMeasurable ?_
  filter_upwards with x; rw [Real.norm_of_nonneg (Real.rpow_nonneg (solitonBase_pos hp x).le _)]
  exact (Real.rpow_le_rpow (solitonBase_pos hp x).le
    (solitonBase_le_mul_exp_neg_abs hp x) hq.le).trans_eq <| by
      rw [Real.mul_rpow hC.le (Real.exp_pos _).le, ← Real.exp_mul]; ring_nf

private lemma integrable_solitonBase_sq {p : ℝ} (hp : 2 < p) :
    Integrable (fun x : ℝ ↦ (solitonBase p x) ^ 2) volume := by
  simpa only [Real.rpow_two] using integrable_solitonBase_rpow hp two_pos

private lemma abs_tanh_le_one (y : ℝ) : |Real.tanh y| ≤ 1 := by
  have hsq : |Real.tanh y| ^ 2 ≤ 1 ^ 2 := by
    rw [sq_abs, tanh_sq_eq]; linarith [show 0 ≤ 1 / (Real.cosh y) ^ 2 by positivity]
  rwa [sq_le_sq, abs_of_nonneg (abs_nonneg _), abs_one] at hsq

private lemma integrable_deriv_solitonBase_sq {p : ℝ} (hp : 2 < p) :
    Integrable (fun x : ℝ ↦ (deriv (solitonBase p) x) ^ 2) volume := by
  have hcont : Continuous (fun x : ℝ ↦ (deriv (solitonBase p) x) ^ 2) := by
    rw [funext (deriv_solitonBase hp)]
    exact ((continuous_solitonBase p).neg.mul (continuous_tanh_mul _)).pow 2
  refine (integrable_solitonBase_sq hp).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _), deriv_solitonBase hp, mul_pow, neg_sq]
  exact mul_le_of_le_one_right (sq_nonneg _)
    (by simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_tanh_le_one _) 2)

/-- Total `L²` mass `M_0(p) = ∫_ℝ Q_p(x)² dx` of the base soliton profile. -/
def solitonBaseMass (p : ℝ) : ℝ := ∫ x : ℝ, (solitonBase p x) ^ 2
theorem solitonBaseMass_def (p : ℝ) : solitonBaseMass p = ∫ x : ℝ, (solitonBase p x) ^ 2 := (rfl)

/-- For `2 < p`, the base soliton mass `solitonBaseMass p` is strictly positive. -/
theorem solitonBaseMass_pos {p : ℝ} (hp : 2 < p) : 0 < solitonBaseMass p := by
  rw [solitonBaseMass_def]
  have hsub : (solitonBase p 1) ^ 2 ≤ ∫ x in Ioc (0 : ℝ) 1, (solitonBase p x) ^ 2 := by
    simpa [Measure.real] using setIntegral_mono_on (integrableOn_const (hs := by simp))
      (integrable_solitonBase_sq hp).integrableOn measurableSet_Ioc fun x hx ↦
      pow_le_pow_left₀ (solitonBase_pos hp 1).le
        ((solitonBase_strictAntiOn hp).antitoneOn (mem_Ici.mpr hx.1.le) zero_le_one hx.2) 2
  linarith [sq_pos_of_pos (solitonBase_pos hp 1), setIntegral_le_integral
    (integrable_solitonBase_sq hp) (Eventually.of_forall fun _ ↦ sq_nonneg _) (s := Ioc (0 : ℝ) 1)]

private lemma pohozaev_solitonBase {p : ℝ} (hp : 2 < p) :
    ∫ x : ℝ, (deriv (solitonBase p) x) ^ 2 = ((p - 2) / (p + 2)) * solitonBaseMass p ∧
      ∫ x : ℝ, (solitonBase p x) ^ p = (2 * p / (p + 2)) * solitonBaseMass p := by
  have hp0 : 0 < p := by linarith
  have hode : ∫ x : ℝ, (deriv (solitonBase p) x) ^ 2 =
      solitonBaseMass p - (2 / p) * ∫ x : ℝ, (solitonBase p x) ^ p := by
    rw [solitonBaseMass_def, ← integral_const_mul, ← integral_sub (integrable_solitonBase_sq hp)
        ((integrable_solitonBase_rpow hp hp0).const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ deriv_sq_solitonBase hp x)
  set F : ℝ → ℝ := fun x ↦ -(solitonBase p x) ^ 2 * Real.tanh (((p - 2) / 2) * x)
  set F' : ℝ → ℝ := fun x ↦
    2 * (deriv (solitonBase p) x) ^ 2 - ((p - 2) / p) * (solitonBase p x) ^ p
  have hF_deriv (x : ℝ) : HasDerivAt F (F' x) x := by
    set r := (p - 2) / 2
    have h1 : HasDerivAt (fun y ↦ -(solitonBase p y) ^ 2)
        (2 * solitonBase p x * (solitonBase p x * Real.tanh (r * x))) x :=
      (((hasDerivAt_solitonBase hp x).pow 2).neg).congr_deriv (by simp [r])
    have h2 := (hasDerivAt_tanh_real (r * x)).comp x (by simpa using (hasDerivAt_id x).const_mul r)
    refine (h1.mul h2).congr_deriv ?_; dsimp only [Function.comp_def, F', r] at *
    rw [deriv_solitonBase hp, show (-solitonBase p x ^ 2) * (1 / Real.cosh ((p - 2) / 2 * x) ^ 2 *
        ((p - 2) / 2)) = -((p - 2) / 2) * (solitonBase p x ^ 2 / Real.cosh ((p - 2) / 2 *
        x) ^ 2) by ring, ← two_div_mul_solitonBase_rpow hp]
    have hp0' : p ≠ 0 := hp0.ne'; field_simp; ring
  set A₀ : ℝ := ((2 * p) ^ (1 / (p - 2))) ^ 2
  have hF_bound (x : ℝ) : |F x| ≤ A₀ * Real.exp (-(2 * |x|)) := by
    dsimp only [F, A₀]; rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _),
      show ((2 * p) ^ (1 / (p - 2))) ^ 2 * Real.exp (-(2 * |x|)) =
          ((2 * p) ^ (1 / (p - 2)) * Real.exp (-|x|)) ^ 2 by
        rw [mul_pow, sq (Real.exp (-|x|)), ← Real.exp_add]; ring_nf]
    exact (mul_le_of_le_one_right (sq_nonneg _) (abs_tanh_le_one _)).trans
      (pow_le_pow_left₀ (solitonBase_pos hp x).le (solitonBase_le_mul_exp_neg_abs hp x) 2)
  have hlim {l : Filter ℝ} (hl : Tendsto (fun x : ℝ ↦ |x|) l atTop) :
      Tendsto (fun x : ℝ ↦ A₀ * Real.exp (-(2 * |x|))) l (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using (tendsto_const_nhds (x := A₀)).mul
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hl.const_mul_atTop two_pos)))
  have hvir := integral_of_hasDerivAt_of_tendsto hF_deriv (((integrable_deriv_solitonBase_sq hp
    ).const_mul 2).sub ((integrable_solitonBase_rpow hp hp0).const_mul ((p - 2) / p)))
    (squeeze_zero_norm (fun x ↦ by rw [Real.norm_eq_abs]; exact hF_bound x)
      (hlim tendsto_abs_atBot_atTop))
    (squeeze_zero_norm (fun x ↦ by rw [Real.norm_eq_abs]; exact hF_bound x)
      (hlim tendsto_abs_atTop_atTop))
  rw [show ∫ x : ℝ, F' x = 2 * (∫ x : ℝ, (deriv (solitonBase p) x) ^ 2) -
      ((p - 2) / p) * ∫ x : ℝ, (solitonBase p x) ^ p by
    dsimp only [F']; rw [integral_sub ((integrable_deriv_solitonBase_sq hp).const_mul 2)
      ((integrable_solitonBase_rpow hp hp0).const_mul _), integral_const_mul, integral_const_mul],
    sub_zero] at hvir
  set Ik := ∫ x : ℝ, (deriv (solitonBase p) x) ^ 2; set Ip := ∫ x : ℝ, (solitonBase p x) ^ p
  have hp_add_ne : p + 2 ≠ 0 := by linarith
  have h1 : (p - 2) * Ik = (p - 2) * solitonBaseMass p - 2 * (((p - 2) / p) * Ip) := by
    rw [hode]; ring
  have hIk : Ik = ((p - 2) / (p + 2)) * solitonBaseMass p := by field_simp; linarith
  have hIp : Ip = (2 * p / (p + 2)) * solitonBaseMass p := by
    have h2 : (2 / p) * Ip = solitonBaseMass p - Ik := by linarith
    rw [hIk] at h2; field_simp at h2 ⊢; nlinarith
  exact ⟨hIk, hIp⟩

/-- Mass-`μ` whole-line soliton profile `φ_{p, μ}(x) = (μ / M_0)^α Q_p((μ / M_0)^β x)`. -/
def lineSoliton (p μ x : ℝ) : ℝ :=
  (μ / solitonBaseMass p) ^ (solitonAlpha p) *
    solitonBase p ((μ / solitonBaseMass p) ^ (solitonBeta p) * x)

theorem lineSoliton_def (p μ x : ℝ) : lineSoliton p μ x = (μ / solitonBaseMass p) ^
    (solitonAlpha p) * solitonBase p ((μ / solitonBaseMass p) ^ (solitonBeta p) * x) := (rfl)

/-- For `2 < p` and `0 < μ`, `lineSoliton p μ` is strictly positive everywhere on `ℝ`. -/
theorem lineSoliton_pos {p μ : ℝ} (hp : 2 < p) (hμ : 0 < μ) (x : ℝ) : 0 < lineSoliton p μ x :=
  mul_pos (Real.rpow_pos_of_pos (div_pos hμ (solitonBaseMass_pos hp)) _) (solitonBase_pos hp _)

@[simp, grind =] theorem lineSoliton_even (p μ x : ℝ) : lineSoliton p μ (-x) = lineSoliton p μ x :=
  by rw [lineSoliton_def, lineSoliton_def, mul_neg, solitonBase_even]

/-- Ground-state energy coefficient
`C_E(p) = ((6 - p) / (2 (p + 2))) M_0(p)^{-2 β}` so that `E_p(φ_{p, μ}) = -C_E(p) μ^{2 β + 1}`. -/
def solitonEnergyCoeff (p : ℝ) : ℝ :=
  ((6 - p) / (2 * (p + 2))) * (solitonBaseMass p) ^ (-(2 * solitonBeta p))

theorem solitonEnergyCoeff_def (p : ℝ) : solitonEnergyCoeff p =
    ((6 - p) / (2 * (p + 2))) * (solitonBaseMass p) ^ (-(2 * solitonBeta p)) := (rfl)

/-- For `2 < p < 6`, `solitonEnergyCoeff p` is strictly positive. -/
theorem solitonEnergyCoeff_pos {p : ℝ} (hp2 : 2 < p) (hp6 : p < 6) : 0 < solitonEnergyCoeff p :=
  mul_pos (div_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos (solitonBaseMass_pos hp2) _)

private lemma hasDerivAt_lineSoliton {p μ : ℝ} (hp : 2 < p) (x : ℝ) :
    HasDerivAt (lineSoliton p μ) ((μ / solitonBaseMass p) ^ (solitonAlpha p) *
      (μ / solitonBaseMass p) ^ (solitonBeta p) *
      deriv (solitonBase p) ((μ / solitonBaseMass p) ^ (solitonBeta p) * x)) x := by
  set a := (μ / solitonBaseMass p) ^ (solitonAlpha p)
  set b := (μ / solitonBaseMass p) ^ (solitonBeta p)
  have hcomp : HasDerivAt (fun y : ℝ ↦ solitonBase p (b * y))
      (deriv (solitonBase p) (b * x) * b) x := by
    rw [deriv_solitonBase hp]
    exact (hasDerivAt_solitonBase hp (b * x)).comp x (by simpa using (hasDerivAt_id x).const_mul b)
  exact (hcomp.const_mul a).congr_deriv (by ring)

/-- The mass-`μ` focusing soliton bundled as an element of `RealLineH1` for `2 < p < 6` and
`0 < μ`. -/
def lineSolitonH1 {p μ : ℝ} (hp2 : 2 < p) (_hp6 : p < 6) (hμ : 0 < μ) : RealLineH1 :=
  let a := (μ / solitonBaseMass p) ^ (solitonAlpha p)
  let b := (μ / solitonBaseMass p) ^ (solitonBeta p)
  let g : ℝ → ℝ := fun x ↦ a * b * deriv (solitonBase p) (b * x)
  have hb : 0 < b := Real.rpow_pos_of_pos (div_pos hμ (solitonBaseMass_pos hp2)) _
  have hfc : Continuous (lineSoliton p μ) := (show Differentiable ℝ (lineSoliton p μ) from
    fun x ↦ (hasDerivAt_lineSoliton hp2 x).differentiableAt).continuous
  have hgc : Continuous g := by
    dsimp only [g]; rw [funext (deriv_solitonBase hp2)]
    exact continuous_const.mul
      (((continuous_solitonBase p).neg.mul (continuous_tanh_mul _)).comp (by fun_prop))
  have hfl : MemLp (lineSoliton p μ) 2 volume :=
    (memLp_two_iff_integrable_sq hfc.aestronglyMeasurable).mpr <|
      (((integrable_solitonBase_sq hp2).comp_mul_left' hb.ne').const_mul (a ^ 2)).congr
        (Eventually.of_forall fun x ↦ by dsimp only; rw [lineSoliton_def, mul_pow])
  have hgl : MemLp g 2 volume :=
    (memLp_two_iff_integrable_sq hgc.aestronglyMeasurable).mpr <|
      (((integrable_deriv_solitonBase_sq hp2).comp_mul_left' hb.ne').const_mul
        ((a * b) ^ 2)).congr (Eventually.of_forall fun x ↦ by dsimp only [g]; ring)
  realLineH1OfFTC hfc hfl hgl fun x₁ x₂ _ ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_lineSoliton hp2 x) (hgc.intervalIntegrable x₁ x₂)).symm

@[simp, grind =] theorem realLineEval_lineSolitonH1 {p μ : ℝ} (hp2 : 2 < p) (hp6 : p < 6)
    (hμ : 0 < μ) (x : ℝ) : realLineEval (lineSolitonH1 hp2 hp6 hμ) x = lineSoliton p μ x := by
  unfold lineSolitonH1; exact realLineEval_ofFTC _ _ _ _ x

private theorem h1DerivL_lineSolitonH1_ae {p μ : ℝ} (hp2 : 2 < p) (hp6 : p < 6) (hμ : 0 < μ) :
    (h1DerivL (lineSolitonH1 hp2 hp6 hμ) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ (μ / solitonBaseMass p) ^ (solitonAlpha p) *
        (μ / solitonBaseMass p) ^ (solitonBeta p) *
        deriv (solitonBase p) ((μ / solitonBaseMass p) ^ (solitonBeta p) * x) := by
  unfold lineSolitonH1; exact h1DerivL_ofFTC_ae _ _ _ _

private lemma lineSoliton_scale_int {p μ : ℝ} (hp : 2 < p) (hμ : 0 < μ) (f : ℝ → ℝ) :
    ∫ x : ℝ, f ((μ / solitonBaseMass p) ^ solitonBeta p * x) =
      (μ / solitonBaseMass p) ^ (-solitonBeta p) * ∫ y : ℝ, f y := by
  have hlam : 0 < μ / solitonBaseMass p := div_pos hμ (solitonBaseMass_pos hp)
  have hb : 0 < (μ / solitonBaseMass p) ^ solitonBeta p := Real.rpow_pos_of_pos hlam _
  rw [Measure.integral_comp_mul_left f _, abs_of_pos (inv_pos.mpr hb), smul_eq_mul,
    Real.rpow_neg hlam.le]

/-- The `L²(ℝ)` mass `‖h1ValueL (lineSolitonH1 hp2 hp6 hμ)‖ ^ 2` equals `μ`. -/
@[grind =] theorem norm_h1ValueL_sq_lineSolitonH1 {p μ : ℝ} (hp2 : 2 < p) (hp6 : p < 6)
    (hμ : 0 < μ) : ‖h1ValueL (lineSolitonH1 hp2 hp6 hμ)‖ ^ 2 = μ := by
  set M₀ := solitonBaseMass p; have hM₀ := solitonBaseMass_pos hp2
  set lam := μ / M₀; have hlam := div_pos hμ hM₀; have h6p : 6 - p ≠ 0 := by linarith
  rw [← integral_realLineEval_sq_eq, show (fun x : ℝ ↦
      (realLineEval (lineSolitonH1 hp2 hp6 hμ) x) ^ 2) = fun x : ℝ ↦
      (lam ^ solitonAlpha p) ^ 2 * (solitonBase p (lam ^ solitonBeta p * x)) ^ 2 by
    ext x; rw [realLineEval_lineSolitonH1, lineSoliton_def, mul_pow],
    integral_const_mul, lineSoliton_scale_int hp2 hμ (fun y ↦ (solitonBase p y) ^ 2),
    ← solitonBaseMass_def, ← mul_assoc,
    show (lam ^ solitonAlpha p) ^ 2 * lam ^ (-solitonBeta p) = lam by
      rw [← Real.rpow_two, ← Real.rpow_mul hlam.le, ← Real.rpow_add hlam,
        show solitonAlpha p * 2 + -solitonBeta p = 1 by
          rw [solitonAlpha_def, solitonBeta_def]; field_simp; ring, Real.rpow_one]]
  exact div_mul_cancel₀ μ hM₀.ne'

/-- Exact focusing NLS energy of the mass-`μ` soliton:
`realLineEnergy p (lineSolitonH1 hp2 hp6 hμ) = -solitonEnergyCoeff p * μ ^ (2 * solitonBeta p + 1)`.
-/
@[simp, grind =] theorem realLineEnergy_lineSolitonH1 {p μ : ℝ} (hp2 : 2 < p) (hp6 : p < 6)
    (hμ : 0 < μ) :
    realLineEnergy p (lineSolitonH1 hp2 hp6 hμ) =
      -solitonEnergyCoeff p * μ ^ (2 * solitonBeta p + 1) := by
  set M₀ := solitonBaseMass p; have hM₀ := solitonBaseMass_pos hp2
  set lam := μ / M₀; have hlam := div_pos hμ hM₀
  set a := lam ^ solitonAlpha p; set b := lam ^ solitonBeta p
  have ha : 0 < a := Real.rpow_pos_of_pos hlam _
  have h6p : 6 - p ≠ 0 := by linarith
  have hp0 : p ≠ 0 := by linarith
  have hp2_ne : p + 2 ≠ 0 := by linarith
  have hder : ‖h1DerivL (lineSolitonH1 hp2 hp6 hμ)‖ ^ 2 =
      ((p - 2) / (p + 2)) * lam ^ (2 * solitonBeta p + 1) * M₀ := by
    have hae : (fun x : ℝ ↦ ((h1DerivL (lineSolitonH1 hp2 hp6 hμ) : ℝ → ℝ) x) ^ 2) =ᵐ[volume]
        fun x : ℝ ↦ (a * b) ^ 2 * (deriv (solitonBase p) (b * x)) ^ 2 := by
      filter_upwards [h1DerivL_lineSolitonH1_ae hp2 hp6 hμ] with x hx; rw [hx, mul_pow]
    rw [← integral_h1DerivL_sq_eq, integral_congr_ae hae, integral_const_mul,
      lineSoliton_scale_int hp2 hμ (fun y ↦ (deriv (solitonBase p) y) ^ 2),
      (pohozaev_solitonBase hp2).1, ← mul_assoc,
      show (a * b) ^ 2 * lam ^ (-solitonBeta p) = lam ^ (2 * solitonBeta p + 1) by
        rw [← Real.rpow_add hlam, ← Real.rpow_two, ← Real.rpow_mul hlam.le, ← Real.rpow_add hlam]
        congr 1; rw [solitonAlpha_def, solitonBeta_def]; field_simp; ring]; ring
  have hrpow : ∫ x : ℝ, |realLineEval (lineSolitonH1 hp2 hp6 hμ) x| ^ p =
      (2 * p / (p + 2)) * lam ^ (2 * solitonBeta p + 1) * M₀ := by
    rw [show (fun x : ℝ ↦ |realLineEval (lineSolitonH1 hp2 hp6 hμ) x| ^ p) =
        fun x : ℝ ↦ a ^ p * (solitonBase p (b * x)) ^ p by
      ext x; rw [realLineEval_lineSolitonH1, abs_of_pos (lineSoliton_pos hp2 hμ x),
        lineSoliton_def, Real.mul_rpow ha.le (solitonBase_pos hp2 _).le], integral_const_mul,
      lineSoliton_scale_int hp2 hμ (fun y ↦ (solitonBase p y) ^ p), (pohozaev_solitonBase hp2).2,
      ← mul_assoc, show a ^ p * lam ^ (-solitonBeta p) = lam ^ (2 * solitonBeta p + 1) by
        rw [← Real.rpow_mul hlam.le, ← Real.rpow_add hlam]
        congr 1; rw [solitonAlpha_def, solitonBeta_def]; field_simp; ring]; ring
  have hM_pow : M₀ / M₀ ^ (2 * solitonBeta p + 1) = M₀ ^ (-(2 * solitonBeta p)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hM₀.le]
    nth_rw 1 [← Real.rpow_one M₀]; rw [← Real.rpow_add hM₀]; congr 1; ring
  rw [realLineEnergy_def, hder, hrpow, solitonEnergyCoeff_def, Real.div_rpow hμ.le hM₀.le _]
  rw [show (1 / 2 : ℝ) * (((p - 2) / (p + 2)) * (μ ^ (2 * solitonBeta p + 1) /
        M₀ ^ (2 * solitonBeta p + 1)) * M₀) - (1 / p) * ((2 * p / (p + 2)) *
        (μ ^ (2 * solitonBeta p + 1) / M₀ ^ (2 * solitonBeta p + 1)) * M₀) =
      ((1 / 2 : ℝ) * ((p - 2) / (p + 2)) - (1 / p) * (2 * p / (p + 2))) *
        (M₀ / M₀ ^ (2 * solitonBeta p + 1)) * μ ^ (2 * solitonBeta p + 1) by ring, hM_pow]
  congr 1; field_simp; ring

/-! ### 3. Elementary Bogomolny proof of whole-line minimality -/

private def bogomolnyG (p M t : ℝ) : ℝ :=
  if 0 ≤ t then Real.sqrt (max 0 (((2 / p) * M ^ (p - 2)) * t ^ 2 - (2 / p) * t ^ p)) else 0

private def bogomolnyPrim (p M s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, bogomolnyG p M t

private lemma bogomolnyG_nonneg (p M t : ℝ) : 0 ≤ bogomolnyG p M t := by
  unfold bogomolnyG; split_ifs <;> positivity

private lemma bogomolnyG_of_nonpos {p M t : ℝ} (hp : 0 < p) (ht : t ≤ 0) :
    bogomolnyG p M t = 0 := by
  unfold bogomolnyG; rcases ht.eq_or_lt with rfl | hlt
  · simp [Real.zero_rpow hp.ne']
  · simp [not_le.mpr hlt]

private lemma bogomolnyG_sq_of_mem_Icc {p M t : ℝ} (hp : 2 < p) (ht0 : 0 ≤ t) (htM : t ≤ M) :
    (bogomolnyG p M t) ^ 2 = ((2 / p) * M ^ (p - 2)) * t ^ 2 - (2 / p) * t ^ p := by
  have hrad : 0 ≤ ((2 / p) * M ^ (p - 2)) * t ^ 2 - (2 / p) * t ^ p := by
    rcases ht0.eq_or_lt with rfl | hpos
    · simp [Real.zero_rpow (by linarith : p ≠ 0)]
    · rw [show t ^ p = t ^ (p - 2) * t ^ 2 by
          rw [← Real.rpow_two, ← Real.rpow_add hpos]; congr 1; ring,
        show (2 / p) * (t ^ (p - 2) * t ^ 2) = ((2 / p) * t ^ (p - 2)) * t ^ 2 by ring, ← sub_mul]
      exact mul_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hpos.le htM (by linarith)) (by positivity))) (sq_nonneg _)
  simp only [bogomolnyG, ht0, ↓reduceIte, max_eq_right hrad, Real.sq_sqrt hrad]

private lemma bogomolnyG_le_sqrt_mul {p M t : ℝ} (hp : 2 < p) (hM : 0 < M) (ht : 0 ≤ t) :
    bogomolnyG p M t ≤ Real.sqrt ((2 / p) * M ^ (p - 2)) * t := by
  set w := (2 / p) * M ^ (p - 2); have hw : 0 < w := by positivity
  simp only [bogomolnyG, ht, ↓reduceIte]; rw [← Real.sqrt_sq ht, ← Real.sqrt_mul hw.le]
  exact Real.sqrt_le_sqrt (max_le (mul_nonneg hw.le (sq_nonneg t)) <| by
    rw [Real.sq_sqrt (sq_nonneg t), Real.sqrt_sq ht]
    exact sub_le_self _ (mul_nonneg (by positivity) (Real.rpow_nonneg ht _)))

private lemma continuous_bogomolnyG {p M : ℝ} (hp : 2 < p) : Continuous (bogomolnyG p M) := by
  have hp0 : 0 < p := by linarith
  rw [← continuousOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ici 0 by
      ext t; simp only [mem_univ, mem_union, mem_Iic, mem_Ici, true_iff]; exact le_total t 0,
    continuousOn_union_iff_of_isClosed isClosed_Iic isClosed_Ici]
  refine ⟨(continuousOn_const (c := (0 : ℝ))).congr fun _ ht ↦ bogomolnyG_of_nonpos hp0 ht, ?_⟩
  let f : ℝ → ℝ := fun t ↦ Real.sqrt (max 0 (((2 / p) * M ^ (p - 2)) * t ^ 2 - (2 / p) * |t| ^ p))
  have hf : Continuous f := Real.continuous_sqrt.comp (continuous_const.max
    ((continuous_const.mul (continuous_pow 2)).sub
      (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le))))
  exact hf.continuousOn.congr fun t ht ↦ by
    have hnn : 0 ≤ t := mem_Ici.mp ht; simp [bogomolnyG, f, hnn, abs_of_nonneg hnn]

private lemma hasDerivAt_bogomolnyPrim {p M : ℝ} (hp : 2 < p) (s : ℝ) :
    HasDerivAt (bogomolnyPrim p M) (bogomolnyG p M s) s :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_bogomolnyG hp).intervalIntegrable 0 s)
    ((continuous_bogomolnyG hp).stronglyMeasurableAtFilter volume (𝓝 s))
    (continuous_bogomolnyG hp).continuousAt

private lemma contDiff_bogomolnyPrim {p M : ℝ} (hp : 2 < p) : ContDiff ℝ 1 (bogomolnyPrim p M) := by
  rw [contDiff_one_iff_deriv, show deriv (bogomolnyPrim p M) = bogomolnyG p M from
    funext fun s ↦ (hasDerivAt_bogomolnyPrim hp s).deriv]
  exact ⟨fun s ↦ (hasDerivAt_bogomolnyPrim hp s).differentiableAt, continuous_bogomolnyG hp⟩

private lemma bogomolnyPrim_sub_eq_integral {p M : ℝ} (hp : 2 < p) (hM : 0 < M)
    (v : RealLineH1) (a b : ℝ) :
    bogomolnyPrim p M (realLineEval v b) - bogomolnyPrim p M (realLineEval v a) =
      ∫ x in a..b, bogomolnyG p M (realLineEval v x) * (h1DerivL v : ℝ → ℝ) x := by
  set K : ℝ≥0 := (Real.sqrt ((2 / p) * M ^ (p - 2)) * M).toNNReal
  have hK (t : ℝ) : ‖deriv (bogomolnyPrim p M) t‖₊ ≤ K := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity),
      (hasDerivAt_bogomolnyPrim hp t).deriv, Real.norm_eq_abs,
      abs_of_nonneg (bogomolnyG_nonneg p M t)]
    rcases lt_or_ge t 0 with ht | ht
    · rw [bogomolnyG_of_nonpos (by linarith) ht.le]; positivity
    · rcases le_or_gt t M with htM | hMt
      · exact (bogomolnyG_le_sqrt_mul hp hM ht).trans
          (mul_le_mul_of_nonneg_left htM (Real.sqrt_nonneg _))
      · have ht0 : 0 < t := hM.trans_le hMt.le
        have hle : ((2 / p) * M ^ (p - 2)) * t ^ 2 - (2 / p) * t ^ p ≤ 0 := by
          rw [show t ^ p = t ^ (p - 2) * t ^ 2 by
              rw [← Real.rpow_two, ← Real.rpow_add ht0]; congr 1; ring,
            show (2 / p) * (t ^ (p - 2) * t ^ 2) = ((2 / p) * t ^ (p - 2)) * t ^ 2 by ring,
            ← sub_mul]
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hM.le hMt.le (by linarith)) (by positivity))) (sq_nonneg _)
        rw [bogomolnyG, ite_eq_left_iff.mpr fun h ↦ absurd ht0.le h, max_eq_left hle,
          Real.sqrt_zero]; positivity
  have h0 : bogomolnyPrim p M 0 = 0 := by simp [bogomolnyPrim]
  let W := W1p.contDiffComp ENNReal.ofNat_ne_top (contDiff_bogomolnyPrim hp) hK h0 v
  have hWev (x : ℝ) : realLineEval W x = bogomolnyPrim p M (realLineEval v x) :=
    realLineEval_eq_of_continuous_ae_eq W
      ((contDiff_bogomolnyPrim hp).continuous.comp (continuous_realLineEval v)) (by
      filter_upwards [(W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top (contDiff_bogomolnyPrim hp)
        hK h0 v).filter_mono (ae_mono restrict_top_vol.ge), value_ae_eq_realLineEval v] with t h1 h2
      rw [coeFn_h1ValueL, h1, show W1p.value v t = realLineEval v t by rwa [coeFn_h1ValueL] at h2]
      rfl) x
  have hWder : (h1DerivL W : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ bogomolnyG p M (realLineEval v x) * (h1DerivL v : ℝ → ℝ) x := by
    filter_upwards [(W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top (contDiff_bogomolnyPrim hp)
      hK h0 v).filter_mono (ae_mono restrict_top_vol.ge), value_ae_eq_realLineEval v] with t h1 h2
    rw [coeFn_h1DerivL, h1, show W1p.value v t = realLineEval v t by rwa [coeFn_h1ValueL] at h2,
      (hasDerivAt_bogomolnyPrim hp _).deriv, smul_eq_mul, coeFn_h1DerivL]
  rw [← hWev b, ← hWev a, realLineEval_sub_eq_integral_deriv W a b]
  exact intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict (ae_restrict_of_ae hWder))

private lemma integrable_bogomolnyG_mul_deriv {p M : ℝ} (hp : 2 < p) (hM : 0 < M)
    {v : RealLineH1} (hv_nn : ∀ x, 0 ≤ realLineEval v x) :
    Integrable (fun x : ℝ ↦ bogomolnyG p M (realLineEval v x) * (h1DerivL v : ℝ → ℝ) x) volume := by
  set c := Real.sqrt ((2 / p) * M ^ (p - 2))
  refine ((((Lp.memLp (h1ValueL v)).ae_eq (value_ae_eq_realLineEval v)).integrable_mul
    (Lp.memLp (h1DerivL v)).norm).const_mul c).mono' ((((continuous_bogomolnyG hp).comp
    (continuous_realLineEval v)).aestronglyMeasurable).mul (Lp.aestronglyMeasurable _)) ?_
  filter_upwards with x; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bogomolnyG_nonneg p M _)]
  calc bogomolnyG p M (realLineEval v x) * |(h1DerivL v : ℝ → ℝ) x|
      ≤ (c * realLineEval v x) * |(h1DerivL v : ℝ → ℝ) x| :=
        mul_le_mul_of_nonneg_right (bogomolnyG_le_sqrt_mul hp hM (hv_nn x)) (abs_nonneg _)
    _ = c * (realLineEval v x * |(h1DerivL v : ℝ → ℝ) x|) := by ring

private lemma bogomolny_defect_eq {p M x₀ : ℝ} (hp : 2 < p) (hM : 0 < M) {v : RealLineH1}
    (hv_nn : ∀ x, 0 ≤ realLineEval v x) (hv_x₀ : realLineEval v x₀ = M)
    (hv_le : ∀ x, realLineEval v x ≤ M) :
    realLineEnergy p v + (((2 / p) * M ^ (p - 2)) / 2) * ‖h1ValueL v‖ ^ 2 -
        2 * bogomolnyPrim p M M =
      (1 / 2 : ℝ) * (∫ x in Iic x₀,
          ((h1DerivL v : ℝ → ℝ) x - bogomolnyG p M (realLineEval v x)) ^ 2) +
        (1 / 2 : ℝ) * (∫ x in Ioi x₀,
          ((h1DerivL v : ℝ → ℝ) x + bogomolnyG p M (realLineEval v x)) ^ 2) := by
  set w := (2 / p) * M ^ (p - 2)
  set f₁ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * ((h1DerivL v : ℝ → ℝ) x) ^ 2
  set f₂ : ℝ → ℝ := fun x ↦ (w / 2) * (realLineEval v x) ^ 2
  set f₃ : ℝ → ℝ := fun x ↦ (1 / p) * |realLineEval v x| ^ p
  set D : ℝ → ℝ := fun x ↦ f₁ x + f₂ x - f₃ x
  set J : ℝ → ℝ := fun x ↦ bogomolnyG p M (realLineEval v x) * (h1DerivL v : ℝ → ℝ) x
  have h1i : Integrable f₁ volume := (integrable_h1DerivL_sq v).const_mul _
  have h2i : Integrable f₂ volume := (integrable_realLineEval_sq v).const_mul _
  have h3i : Integrable f₃ volume := (integrable_abs_realLineEval_rpow hp.le v).const_mul _
  have hD_int : Integrable D volume := (h1i.add h2i).sub h3i
  have hJ_int := integrable_bogomolnyG_mul_deriv hp hM hv_nn
  have hD_tot : ∫ x : ℝ, D x = realLineEnergy p v + (w / 2) * ‖h1ValueL v‖ ^ 2 := by
    calc ∫ x : ℝ, D x = (∫ x : ℝ, f₁ x + f₂ x) - ∫ x : ℝ, f₃ x := integral_sub (h1i.add h2i) h3i
      _ = ((∫ x : ℝ, f₁ x) + ∫ x : ℝ, f₂ x) - ∫ x : ℝ, f₃ x := by rw [integral_add h1i h2i]
      _ = _ := by
          simp only [f₁, f₂, f₃, integral_const_mul, integral_h1DerivL_sq_eq,
            integral_realLineEval_sq_eq, realLineEnergy_def]; ring
  have hD_split : (∫ x in Iic x₀, D x) + (∫ x in Ioi x₀, D x) = ∫ x : ℝ, D x := by
    simpa only [compl_Iic] using integral_add_compl measurableSet_Iic hD_int
  have hP0 : bogomolnyPrim p M 0 = 0 := by simp [bogomolnyPrim]
  have hJ_Iic : ∫ x in Iic x₀, J x = bogomolnyPrim p M M := by
    have hc : Tendsto (fun a ↦ bogomolnyPrim p M M - bogomolnyPrim p M (realLineEval v a))
        atBot (𝓝 (bogomolnyPrim p M M - 0)) := tendsto_const_nhds.sub <|
      hP0 ▸ ((contDiff_bogomolnyPrim hp).continuous.tendsto 0).comp (tendsto_realLineEval_atBot v)
    rw [sub_zero] at hc
    exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Iic x₀ hJ_int.integrableOn
      tendsto_id) (hc.congr fun a ↦ by
        have heq := bogomolnyPrim_sub_eq_integral hp hM v a x₀; rwa [hv_x₀] at heq)
  have hJ_Ioi : ∫ x in Ioi x₀, J x = -bogomolnyPrim p M M := by
    have hc : Tendsto (fun b ↦ bogomolnyPrim p M (realLineEval v b) - bogomolnyPrim p M M)
        atTop (𝓝 (0 - bogomolnyPrim p M M)) := (hP0 ▸
      ((contDiff_bogomolnyPrim hp).continuous.tendsto 0).comp (tendsto_realLineEval_atTop v)).sub
      tendsto_const_nhds
    rw [zero_sub] at hc
    exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi x₀ hJ_int.integrableOn
      tendsto_id) (hc.congr fun b ↦ by
        have heq := bogomolnyPrim_sub_eq_integral hp hM v x₀ b; rwa [hv_x₀] at heq)
  have hpt (s : ℝ) (hs : s ^ 2 = 1) (x : ℝ) :
      (1 / 2 : ℝ) * ((h1DerivL v : ℝ → ℝ) x - s * bogomolnyG p M (realLineEval v x)) ^ 2 =
        D x - s * J x := by
    have hgsq := bogomolnyG_sq_of_mem_Icc hp (hv_nn x) (hv_le x)
    dsimp only [D, f₁, f₂, f₃, J, w]; rw [abs_of_nonneg (hv_nn x), show (1 / 2 : ℝ) *
        ((h1DerivL v : ℝ → ℝ) x - s * bogomolnyG p M (realLineEval v x)) ^ 2 = (1 / 2 : ℝ) *
        ((h1DerivL v : ℝ → ℝ) x) ^ 2 + (1 / 2 : ℝ) * s ^ 2 *
        (bogomolnyG p M (realLineEval v x)) ^ 2 -
        s * (bogomolnyG p M (realLineEval v x) * (h1DerivL v : ℝ → ℝ) x) by ring, hs, mul_one,
      hgsq]; ring
  rw [← integral_const_mul, ← integral_const_mul,
    show (fun x ↦ (1 / 2 : ℝ) * ((h1DerivL v : ℝ → ℝ) x -
      bogomolnyG p M (realLineEval v x)) ^ 2) = fun x ↦ D x - J x from
      funext fun x ↦ by simpa using hpt 1 (one_pow 2) x,
    show (fun x ↦ (1 / 2 : ℝ) * ((h1DerivL v : ℝ → ℝ) x +
      bogomolnyG p M (realLineEval v x)) ^ 2) = fun x ↦ D x + J x from
      funext fun x ↦ by simpa [sub_neg_eq_add] using hpt (-1) (by norm_num) x,
    integral_sub hD_int.integrableOn hJ_int.integrableOn,
    integral_add hD_int.integrableOn hJ_int.integrableOn, hJ_Iic, hJ_Ioi]
  linarith [hD_split, hD_tot]

private lemma exists_isMax_realLineEval {v : RealLineH1}
    (hv_nn : ∀ x, 0 ≤ realLineEval v x) (hv_ne : v ≠ 0) :
    ∃ x₀ : ℝ, 0 < realLineEval v x₀ ∧ ∀ x : ℝ, realLineEval v x ≤ realLineEval v x₀ := by
  have hex : ∃ x₁ : ℝ, 0 < realLineEval v x₁ := by
    by_contra! hle; exact hv_ne <| realLineEval_injective <| funext fun x ↦ by
      rw [realLineEval_zero]; exact le_antisymm (hle x) (hv_nn x)
  obtain ⟨x₁, hx₁⟩ := hex; set ε := realLineEval v x₁ / 2; have hε : 0 < ε := half_pos hx₁
  obtain ⟨R₁, hR₁⟩ :=
    eventually_atTop.mp ((tendsto_realLineEval_atTop v).eventually (Iio_mem_nhds hε))
  obtain ⟨R₂, hR₂⟩ :=
    eventually_atBot.mp ((tendsto_realLineEval_atBot v).eventually (Iio_mem_nhds hε))
  let R : ℝ := max (max |R₁| |R₂|) (|x₁| + 1)
  have hx₁_mem : x₁ ∈ Icc (-R) R :=
    abs_le.mp ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
  obtain ⟨x₀, _, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨x₁, hx₁_mem⟩
    (continuous_realLineEval v).continuousOn
  have hx₁_le := hx₀_max hx₁_mem; refine ⟨x₀, hx₁.trans_le hx₁_le, fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (-R) R
  · exact hx₀_max hx
  · simp only [mem_Icc, not_and_or, not_le] at hx; rcases hx with hlt | hgt
    · have h2 : |R₂| ≤ R := (le_max_right _ _).trans (le_max_left _ _)
      exact (hR₂ x (by linarith [neg_abs_le R₂])).le.trans ((half_lt_self hx₁).le.trans hx₁_le)
    · have h1 : |R₁| ≤ R := (le_max_left _ _).trans (le_max_left _ _)
      exact (hR₁ x (by linarith [le_abs_self R₁])).le.trans ((half_lt_self hx₁).le.trans hx₁_le)

private lemma two_mul_bogomolnyPrim_eq {p M : ℝ} (hp2 : 2 < p) (hp6 : p < 6) (hM : 0 < M) :
    2 * bogomolnyPrim p M M =
      ((p - 2) / (p + 2)) * ((2 / p) * M ^ (p - 2)) *
        (((2 / p) * M ^ (p - 2)) ^ (1 / (2 * solitonBeta p)) * solitonBaseMass p) := by
  set w := (2 / p) * M ^ (p - 2); have hw : 0 < w := by positivity
  set β := solitonBeta p; have hβ : 0 < β := solitonBeta_pos hp2 hp6
  set M₀ := solitonBaseMass p; have hM₀ : 0 < M₀ := solitonBaseMass_pos hp2
  set μ_w := w ^ (1 / (2 * β)) * M₀; have hμ_w : 0 < μ_w := by positivity
  let Q := lineSolitonH1 hp2 hp6 hμ_w
  have hlam : μ_w / M₀ = w ^ (1 / (2 * β)) := mul_div_cancel_right₀ _ hM₀.ne'
  have h6p : 6 - p ≠ 0 := by linarith
  have hp2_ne : p - 2 ≠ 0 := by linarith
  have hp_add_ne : p + 2 ≠ 0 := by linarith
  have ha_eq : (μ_w / M₀) ^ solitonAlpha p = w ^ (1 / (p - 2)) := by
    rw [hlam, ← Real.rpow_mul hw.le]; congr 1
    rw [solitonAlpha_def, show β = (p - 2) / (6 - p) from rfl]; field_simp
  have hb_eq : (μ_w / M₀) ^ β = Real.sqrt w := by
    rw [hlam, ← Real.rpow_mul hw.le, show (1 / (2 * β)) * β = 1 / 2 by field_simp,
      Real.sqrt_eq_rpow]
  have hQ0 : realLineEval Q 0 = M := by
    rw [realLineEval_lineSolitonH1, lineSoliton_def, ha_eq, mul_zero, solitonBase_zero,
      ← Real.mul_rpow hw.le (by linarith : 0 ≤ p / 2),
      show w * (p / 2) = M ^ (p - 2) by dsimp only [w]; field_simp,
      ← Real.rpow_mul hM.le, mul_one_div_cancel hp2_ne, Real.rpow_one]
  have hQ_le (x : ℝ) : realLineEval Q x ≤ M := by
    rw [← hQ0, realLineEval_lineSolitonH1, realLineEval_lineSolitonH1, lineSoliton_def,
      lineSoliton_def, mul_zero, show solitonBase p ((μ_w / M₀) ^ β * x) =
        solitonBase p |(μ_w / M₀) ^ β * x| by
      rcases abs_cases ((μ_w / M₀) ^ β * x) with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]]
    exact mul_le_mul_of_nonneg_left ((solitonBase_strictAntiOn hp2).antitoneOn
      (le_rfl : (0 : ℝ) ∈ Ici 0) (abs_nonneg _) (abs_nonneg _)) (by positivity)
  have hQ_nn (x : ℝ) : 0 ≤ realLineEval Q x := by
    rw [realLineEval_lineSolitonH1]; exact (lineSoliton_pos hp2 hμ_w x).le
  have hQ_der_sq (x : ℝ) : ((μ_w / M₀) ^ solitonAlpha p * (μ_w / M₀) ^ β *
      deriv (solitonBase p) ((μ_w / M₀) ^ β * x)) ^ 2 =
      (bogomolnyG p M (realLineEval Q x)) ^ 2 := by
    rw [bogomolnyG_sq_of_mem_Icc hp2 (hQ_nn x) (hQ_le x), realLineEval_lineSolitonH1,
      lineSoliton_def, ha_eq, hb_eq]
    set S := solitonBase p (Real.sqrt w * x); have hS := solitonBase_pos hp2 (Real.sqrt w * x)
    have hexp : w ^ ((1 / (p - 2)) * (2 : ℝ)) * w = w ^ ((1 / (p - 2)) * p) := by
      nth_rw 2 [← Real.rpow_one w]; rw [← Real.rpow_add hw]; congr 1; field_simp; ring
    have hw2 : w ^ ((1 / (p - 2)) * (2 : ℝ)) = (w ^ (1 / (p - 2))) ^ 2 := by
      rw [Real.rpow_mul hw.le, Real.rpow_two]
    rw [mul_pow, mul_pow, Real.sq_sqrt hw.le, deriv_sq_solitonBase hp2,
      Real.mul_rpow (Real.rpow_nonneg hw.le _) hS.le, ← Real.rpow_two (w ^ (1 / (p - 2))),
      ← Real.rpow_mul hw.le, ← Real.rpow_mul hw.le]
    change w ^ ((1 / (p - 2)) * 2) * w * (S ^ 2 - 2 / p * S ^ p) =
      w * (w ^ (1 / (p - 2)) * S) ^ 2 - 2 / p * (w ^ ((1 / (p - 2)) * p) * S ^ p)
    rw [mul_pow, ← hw2, ← hexp]; ring
  have htanh_sgn (y : ℝ) : (y ≤ 0 → Real.tanh y ≤ 0) ∧ (0 ≤ y → 0 ≤ Real.tanh y) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    exact ⟨fun hy ↦ div_nonpos_of_nonpos_of_nonneg (by linarith [Real.exp_le_exp.mpr (by linarith :
        y ≤ -y)]) (Real.cosh_pos _).le,
      fun hy ↦ div_nonneg (by linarith [Real.exp_le_exp.mpr (by linarith : -y ≤ y)])
        (Real.cosh_pos _).le⟩
  have hIic0 : ∫ x in Iic (0 : ℝ),
      ((h1DerivL Q : ℝ → ℝ) x - bogomolnyG p M (realLineEval Q x)) ^ 2 = 0 := by
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [h1DerivL_lineSolitonH1_ae hp2 hp6 hμ_w] with x hx hm
    have hd : 0 ≤ (μ_w / M₀) ^ solitonAlpha p * (μ_w / M₀) ^ β *
        deriv (solitonBase p) ((μ_w / M₀) ^ β * x) := by
      rw [deriv_solitonBase hp2, hb_eq]; exact mul_nonneg (by positivity)
        (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (solitonBase_pos hp2 _).le)
          ((htanh_sgn _).1 (mul_nonpos_of_nonneg_of_nonpos (by linarith)
            (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (mem_Iic.mp hm)))))
    rw [hx, (sq_eq_sq₀ hd (bogomolnyG_nonneg p M _)).mp (hQ_der_sq x), sub_self,
      zero_pow two_ne_zero]
  have hIoi0 : ∫ x in Ioi (0 : ℝ),
      ((h1DerivL Q : ℝ → ℝ) x + bogomolnyG p M (realLineEval Q x)) ^ 2 = 0 := by
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [h1DerivL_lineSolitonH1_ae hp2 hp6 hμ_w] with x hx hm
    have hd : (μ_w / M₀) ^ solitonAlpha p * (μ_w / M₀) ^ β *
        deriv (solitonBase p) ((μ_w / M₀) ^ β * x) ≤ 0 := by
      rw [deriv_solitonBase hp2, hb_eq]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (solitonBase_pos hp2 _).le)
          ((htanh_sgn _).2 (mul_nonneg (by linarith)
            (mul_nonneg (Real.sqrt_nonneg _) (mem_Ioi.mp hm).le))))
    rw [hx, ← (sq_eq_sq₀ (neg_nonneg.mpr hd) (bogomolnyG_nonneg p M _)).mp
      (by rw [neg_sq]; exact hQ_der_sq x), add_neg_cancel, zero_pow two_ne_zero]
  have hQ_def := bogomolny_defect_eq hp2 hM hQ_nn hQ0 hQ_le
  rw [hIic0, hIoi0, mul_zero, add_zero, norm_h1ValueL_sq_lineSolitonH1,
    realLineEnergy_lineSolitonH1] at hQ_def
  have hcoeff : solitonEnergyCoeff p * μ_w ^ (2 * β + 1) =
      ((6 - p) / (2 * (p + 2))) * w * μ_w := by
    rw [solitonEnergyCoeff_def, Real.rpow_add hμ_w, Real.rpow_one,
      show μ_w ^ (2 * β) = w * M₀ ^ (2 * β) by dsimp only [μ_w]; rw [Real.mul_rpow
        (Real.rpow_nonneg hw.le _) hM₀.le, ← Real.rpow_mul hw.le,
        one_div_mul_cancel (by positivity : 2 * β ≠ 0), Real.rpow_one]]
    have hMc : M₀ ^ (-(2 * β)) * M₀ ^ (2 * β) = 1 := by
      rw [← Real.rpow_add hM₀, neg_add_cancel, Real.rpow_zero]
    dsimp only [β]; linear_combination ((6 - p) / (2 * (p + 2))) * w * μ_w * hMc
  have halg : -(((6 - p) / (2 * (p + 2))) * w * μ_w) + (w / 2) * μ_w =
      ((p - 2) / (p + 2)) * w * μ_w := by field_simp; ring
  have hres : 2 * bogomolnyPrim p M M = ((p - 2) / (p + 2)) * w * μ_w := by linarith
  exact hres

private lemma bogomolny_young_bound {p μ w : ℝ} (hp2 : 2 < p) (hp6 : p < 6)
    (hμ : 0 < μ) (hw : 0 < w) :
    -solitonEnergyCoeff p * μ ^ (2 * solitonBeta p + 1) ≤ ((p - 2) / (p + 2)) * w *
      (w ^ (1 / (2 * solitonBeta p)) * solitonBaseMass p) - (w / 2) * μ := by
  set β := solitonBeta p; have hβ : 0 < β := solitonBeta_pos hp2 hp6
  set M₀ := solitonBaseMass p; have hM₀ : 0 < M₀ := solitonBaseMass_pos hp2
  set θ := 2 * β / (2 * β + 1); have h2β1 : 0 < 2 * β + 1 := by positivity
  have hθ0 : 0 < θ := div_pos (by positivity) h2β1
  have h6p : 6 - p ≠ 0 := by linarith
  have hp2_ne : p + 2 ≠ 0 := by linarith
  have h1θ : 1 - θ = 1 / (2 * β + 1) := by dsimp only [θ]; field_simp; ring
  have h1θ0 : 0 < 1 - θ := by rw [h1θ]; positivity
  set A := w * (w ^ (1 / (2 * β)) * M₀); set B := M₀ ^ (-(2 * β)) * μ ^ (2 * β + 1)
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hθ0.le h1θ0.le (by positivity : 0 ≤ A)
    (by positivity : 0 ≤ B) (show θ + (1 - θ) = 1 by ring)
  have hLHS : A ^ θ * B ^ (1 - θ) = w * μ := by
    rw [show A = M₀ * w ^ (1 / θ) by dsimp only [A, θ]; nth_rw 1 [← Real.rpow_one w]; rw [
        ← mul_assoc, ← Real.rpow_add hw, mul_comm]; congr 2; field_simp,
      Real.mul_rpow hM₀.le (Real.rpow_nonneg hw.le _), ← Real.rpow_mul hw.le,
      one_div_mul_cancel hθ0.ne', Real.rpow_one, Real.mul_rpow (Real.rpow_nonneg hM₀.le _)
        (Real.rpow_nonneg hμ.le _), ← Real.rpow_mul hM₀.le, ← Real.rpow_mul hμ.le, h1θ,
      mul_one_div_cancel h2β1.ne', Real.rpow_one]
    have hMc : M₀ ^ θ * M₀ ^ (-(2 * β) * (1 / (2 * β + 1))) = 1 := by
      rw [← Real.rpow_add hM₀, show θ + -(2 * β) * (1 / (2 * β + 1)) = 0 by
        dsimp only [θ]; ring, Real.rpow_zero]
    linear_combination (w * μ) * hMc
  have hθ_val : θ / 2 = (p - 2) / (p + 2) := by
    dsimp only [θ, β]; rw [solitonBeta_def]; field_simp; ring
  have h1θ_val : ((1 - θ) / 2) * B = solitonEnergyCoeff p * μ ^ (2 * β + 1) := by
    rw [h1θ, solitonEnergyCoeff_def]; dsimp only [B, M₀, β]; rw [solitonBeta_def]; field_simp; ring
  rw [hLHS] at hamgm
  have hhalf : (w / 2) * μ ≤ (θ / 2) * A + ((1 - θ) / 2) * B := by linarith
  rw [hθ_val, h1θ_val] at hhalf; dsimp only [A, M₀, β] at hhalf; linarith

private lemma bogomolny_abs_defect_le {p μ : ℝ} (hp2 : 2 < p) (hp6 : p < 6) (hμ : 0 < μ)
    {u : RealLineH1} (hu : ‖h1ValueL u‖ ^ 2 = μ) :
    ∃ x₀ M : ℝ, 0 < M ∧ realLineEval (W1p.abs ENNReal.ofNat_ne_top u) x₀ = M ∧
      (∀ x, realLineEval (W1p.abs ENNReal.ofNat_ne_top u) x ≤ M) ∧
      realLineEnergy p (lineSolitonH1 hp2 hp6 hμ) +
          (1 / 2 : ℝ) * (∫ x in Iic x₀, ((h1DerivL (W1p.abs ENNReal.ofNat_ne_top u) : ℝ → ℝ) x -
            bogomolnyG p M (realLineEval (W1p.abs ENNReal.ofNat_ne_top u) x)) ^ 2) +
          (1 / 2 : ℝ) * (∫ x in Ioi x₀, ((h1DerivL (W1p.abs ENNReal.ofNat_ne_top u) : ℝ → ℝ) x +
            bogomolnyG p M (realLineEval (W1p.abs ENNReal.ofNat_ne_top u) x)) ^ 2) ≤
        realLineEnergy p u := by
  let v := W1p.abs ENNReal.ofNat_ne_top u
  have hv_nn : ∀ x, 0 ≤ realLineEval v x := fun x ↦ by rw [realLineEval_abs]; exact abs_nonneg _
  have hv_mass : ‖h1ValueL v‖ ^ 2 = μ := by rw [norm_h1ValueL_abs, hu]
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, norm_zero, zero_pow two_ne_zero] at hv_mass; linarith
  obtain ⟨x₀, hM, hv_le⟩ := exists_isMax_realLineEval hv_nn hv_ne
  set M := realLineEval v x₀; set w := (2 / p) * M ^ (p - 2); have hw : 0 < w := by positivity
  have hdef := bogomolny_defect_eq hp2 hM hv_nn rfl hv_le
  rw [hv_mass] at hdef; refine ⟨x₀, M, hM, rfl, hv_le, ?_⟩
  rw [realLineEnergy_lineSolitonH1, ← realLineEnergy_abs_eq p u]
  change (-solitonEnergyCoeff p * μ ^ (2 * solitonBeta p + 1) + _) + _ ≤ realLineEnergy p v
  have hprim := two_mul_bogomolnyPrim_eq hp2 hp6 hM
  have hyoung := bogomolny_young_bound hp2 hp6 hμ hw
  dsimp only [M, w] at hdef hprim hyoung; linarith

/-- **Whole-line focusing NLS ground-state minimality**: for all `2 < p < 6`, `0 < μ`, and every
`u ∈ H¹(ℝ)` of mass `‖h1ValueL u‖ ^ 2 = μ`,
`realLineEnergy p (lineSolitonH1 hp2 hp6 hμ) ≤ realLineEnergy p u`. -/
theorem lineSoliton_le_realLineEnergy {p μ : ℝ} (hp2 : 2 < p) (hp6 : p < 6) (hμ : 0 < μ)
    {u : RealLineH1} (hu : ‖h1ValueL u‖ ^ 2 = μ) :
    realLineEnergy p (lineSolitonH1 hp2 hp6 hμ) ≤ realLineEnergy p u := by
  obtain ⟨x₀, M, _, _, _, hle⟩ := bogomolny_abs_defect_le hp2 hp6 hμ hu
  let v := W1p.abs ENNReal.ofNat_ne_top u
  have h1 := mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (integral_nonneg (μ := volume.restrict
    (Iic x₀)) fun x ↦ sq_nonneg ((h1DerivL v : ℝ → ℝ) x - bogomolnyG p M (realLineEval v x)))
  have h2 := mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (integral_nonneg (μ := volume.restrict
    (Ioi x₀)) fun x ↦ sq_nonneg ((h1DerivL v : ℝ → ℝ) x + bogomolnyG p M (realLineEval v x)))
  linarith

private lemma step_zero_right {v : RealLineH1} {a b K : ℝ} (hab : a ≤ b) (hK0 : 0 ≤ K)
    (hbaK : (b - a) * K < 1) (hv_nn : ∀ x, 0 ≤ realLineEval v x) (ha0 : realLineEval v a = 0)
    (hder : ∀ᵐ t ∂volume.restrict (Iic b), (h1DerivL v : ℝ → ℝ) t ≤ K * realLineEval v t) :
    realLineEval v b = 0 := by
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩
    (continuous_realLineEval v).continuousOn
  set m := realLineEval v t₀; have hm0 : 0 ≤ m := hv_nn t₀
  have hsub := realLineEval_sub_eq_integral_deriv v a t₀
  rw [ha0, sub_zero, intervalIntegral.integral_of_le ht₀.1] at hsub
  have hae : ∀ᵐ t ∂volume.restrict (Ioc a t₀), (h1DerivL v : ℝ → ℝ) t ≤ K * m := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (fun t (ht : t ∈ Ioc a t₀) ↦ ht.2.trans ht₀.2) hder,
      ae_restrict_mem measurableSet_Ioc] with t ht hm
    exact ht.trans (mul_le_mul_of_nonneg_left (hmax ⟨hm.1.le, hm.2.trans ht₀.2⟩) hK0)
  have he := integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀.1).mp
    (intervalIntegrable_memLp_two (Lp.memLp (h1DerivL v)) a t₀))
    (integrableOn_const (hs := by simp)) hae
  simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht₀.1)] at he
  have hle2 : (t₀ - a) * (K * m) ≤ (b - a) * K * m := by nlinarith [ht₀.2, mul_nonneg hK0 hm0]
  exact le_antisymm ((hmax (right_mem_Icc.mpr hab)).trans_eq
    (le_antisymm (by nlinarith [hsub, he]) hm0)) (hv_nn b)

private lemma step_zero_left {v : RealLineH1} {a b K : ℝ} (hab : a ≤ b) (hK0 : 0 ≤ K)
    (hbaK : (b - a) * K < 1) (hv_nn : ∀ x, 0 ≤ realLineEval v x) (hb0 : realLineEval v b = 0)
    (hder : ∀ᵐ t ∂volume.restrict (Ioi a), -(K * realLineEval v t) ≤ (h1DerivL v : ℝ → ℝ) t) :
    realLineEval v a = 0 := by
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩
    (continuous_realLineEval v).continuousOn
  set m := realLineEval v t₀; have hm0 : 0 ≤ m := hv_nn t₀
  have hsub := realLineEval_sub_eq_integral_deriv v t₀ b
  rw [hb0, zero_sub, intervalIntegral.integral_of_le ht₀.2] at hsub
  have hae : ∀ᵐ t ∂volume.restrict (Ioc t₀ b), -(K * m) ≤ (h1DerivL v : ℝ → ℝ) t := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (fun t (ht : t ∈ Ioc t₀ b) ↦ ht₀.1.trans_lt ht.1) hder,
      ae_restrict_mem measurableSet_Ioc] with t ht hm
    exact (neg_le_neg (mul_le_mul_of_nonneg_left
      (hmax ⟨ht₀.1.trans hm.1.le, hm.2⟩) hK0)).trans ht
  have he := integral_mono_ae (integrableOn_const (hs := by simp))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀.2).mp
      (intervalIntegrable_memLp_two (Lp.memLp (h1DerivL v)) t₀ b)) hae
  simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht₀.2)] at he
  have hle2 : (b - t₀) * (K * m) ≤ (b - a) * K * m := by nlinarith [ht₀.1, mul_nonneg hK0 hm0]
  exact le_antisymm ((hmax (left_mem_Icc.mpr hab)).trans_eq
    (le_antisymm (by nlinarith [hsub, he]) hm0)) (hv_nn a)

/-- **Zero-free property of whole-line ground states**: any `u ∈ H¹(ℝ)` of mass
`‖h1ValueL u‖ ^ 2 = μ > 0` attaining `realLineEnergy p u ≤ realLineEnergy p (lineSolitonH1 ...)`
is strictly nonzero everywhere on `ℝ`. -/
theorem realLineEval_ne_zero_of_realLineEnergy_eq {p μ : ℝ} (hp2 : 2 < p) (hp6 : p < 6)
    (hμ : 0 < μ) {u : RealLineH1} (hu : ‖h1ValueL u‖ ^ 2 = μ)
    (hE : realLineEnergy p u ≤ realLineEnergy p (lineSolitonH1 hp2 hp6 hμ)) (x : ℝ) :
    realLineEval u x ≠ 0 := by
  let v := W1p.abs ENNReal.ofNat_ne_top u
  have hv_nn : ∀ t, 0 ≤ realLineEval v t := fun t ↦ by rw [realLineEval_abs]; exact abs_nonneg _
  obtain ⟨x₀, M, hM, hv_x₀, hv_le, hdef⟩ := bogomolny_abs_defect_le hp2 hp6 hμ hu
  set w := (2 / p) * M ^ (p - 2)
  have hg_sq : Integrable (fun t ↦ (bogomolnyG p M (realLineEval v t)) ^ 2) volume :=
    (((integrable_realLineEval_sq v).const_mul w).sub
      ((integrable_abs_realLineEval_rpow hp2.le v).const_mul (2 / p))).congr <|
      Eventually.of_forall fun t ↦ by
        change w * realLineEval v t ^ 2 - 2 / p * |realLineEval v t| ^ p =
          bogomolnyG p M (realLineEval v t) ^ 2
        rw [abs_of_nonneg (hv_nn t), ← bogomolnyG_sq_of_mem_Icc hp2 (hv_nn t) (hv_le t)]
  have hint_sub : IntegrableOn (fun t ↦ ((h1DerivL v : ℝ → ℝ) t -
      bogomolnyG p M (realLineEval v t)) ^ 2) (Iic x₀) volume :=
    (((integrable_h1DerivL_sq v).add hg_sq).sub ((integrable_bogomolnyG_mul_deriv hp2 hM hv_nn
      ).const_mul 2)).integrableOn.congr_fun (fun t _ ↦ by dsimp; ring) measurableSet_Iic
  have hint_add : IntegrableOn (fun t ↦ ((h1DerivL v : ℝ → ℝ) t +
      bogomolnyG p M (realLineEval v t)) ^ 2) (Ioi x₀) volume :=
    (((integrable_h1DerivL_sq v).add hg_sq).add ((integrable_bogomolnyG_mul_deriv hp2 hM hv_nn
      ).const_mul 2)).integrableOn.congr_fun (fun t _ ↦ by dsimp; ring) measurableSet_Ioi
  have hnn1 : 0 ≤ ∫ t in Iic x₀, ((h1DerivL v : ℝ → ℝ) t -
      bogomolnyG p M (realLineEval v t)) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hnn2 : 0 ≤ ∫ t in Ioi x₀, ((h1DerivL v : ℝ → ℝ) t +
      bogomolnyG p M (realLineEval v t)) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hae_Iic : ∀ᵐ t ∂volume.restrict (Iic x₀),
      (h1DerivL v : ℝ → ℝ) t ≤ Real.sqrt w * realLineEval v t := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hint_sub).mp (by linarith)] with t ht
    rw [sub_eq_zero.mp (sq_eq_zero_iff.mp ht)]; exact bogomolnyG_le_sqrt_mul hp2 hM (hv_nn t)
  have hae_Ioi : ∀ᵐ t ∂volume.restrict (Ioi x₀),
      -(Real.sqrt w * realLineEval v t) ≤ (h1DerivL v : ℝ → ℝ) t := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hint_add).mp (by linarith)] with t ht
    rw [eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp ht)]
    exact neg_le_neg (bogomolnyG_le_sqrt_mul hp2 hM (hv_nn t))
  intro hx0; have hvx0 : realLineEval v x = 0 := by rw [realLineEval_abs, hx0, abs_zero]
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · obtain ⟨N, hN⟩ := exists_nat_gt ((x₀ - x) * Real.sqrt w)
    set δ := (x₀ - x) / ((N : ℝ) + 1); have hδ0 : 0 < δ := div_pos (sub_pos.mpr hlt) (by positivity)
    have hδK : δ * Real.sqrt w < 1 := by
      dsimp only [δ]; rw [div_mul_eq_mul_div, div_lt_one (by positivity)]; linarith
    have hind : ∀ j : ℕ, j ≤ N + 1 → realLineEval v (x + (j : ℝ) * δ) = 0 := fun j ↦ by
      induction j with
      | zero => intro _; simpa using hvx0
      | succ k ih =>
        intro hk; have hk' : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hk
        exact step_zero_right (by push_cast; linarith [hδ0]) (Real.sqrt_nonneg _)
          (by convert hδK using 2; push_cast; ring) hv_nn (ih (Nat.le_of_succ_le hk))
          (ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr (by
            linarith [mul_le_mul_of_nonneg_right hk' hδ0.le, show x + ((N : ℝ) + 1) * δ = x₀ by
              dsimp only [δ]; field_simp; ring])) hae_Iic)
    have hc := hind (N + 1) le_rfl; rw [show x + ((N + 1 : ℕ) : ℝ) * δ = x₀ by
      dsimp only [δ]; push_cast; field_simp; ring] at hc; linarith [hM, hv_x₀]
  · linarith [hM, hv_x₀]
  · obtain ⟨N, hN⟩ := exists_nat_gt ((x - x₀) * Real.sqrt w)
    set δ := (x - x₀) / ((N : ℝ) + 1); have hδ0 : 0 < δ := div_pos (sub_pos.mpr hgt) (by positivity)
    have hδK : δ * Real.sqrt w < 1 := by
      dsimp only [δ]; rw [div_mul_eq_mul_div, div_lt_one (by positivity)]; linarith
    have hind : ∀ j : ℕ, j ≤ N + 1 → realLineEval v (x - (j : ℝ) * δ) = 0 := fun j ↦ by
      induction j with
      | zero => intro _; simpa using hvx0
      | succ k ih =>
        intro hk; have hk' : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hk
        exact step_zero_left (by push_cast; linarith [hδ0]) (Real.sqrt_nonneg _)
          (by convert hδK using 2; push_cast; ring) hv_nn (ih (Nat.le_of_succ_le hk))
          (ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi (by
            linarith [mul_le_mul_of_nonneg_right hk' hδ0.le, show x - ((N : ℝ) + 1) * δ = x₀ by
              dsimp only [δ]; field_simp; ring])) hae_Ioi)
    have hc := hind (N + 1) le_rfl; rw [show x - ((N + 1 : ℕ) : ℝ) * δ = x₀ by
      dsimp only [δ]; push_cast; field_simp; ring] at hc; linarith [hM, hv_x₀]

/-- Any `w ∈ H¹(0, ∞)` with `W1p.halfLineEval w 0 = 0` and positive mass `‖W1p.value w‖ ^ 2 = μ`
has focusing NLS energy strictly above the mass-`μ` whole-line soliton energy. -/
theorem lineSoliton_lt_halfLineZero_energy {p μ : ℝ} (hp2 : 2 < p) (hp6 : p < 6) (hμ : 0 < μ)
    {w : W1p volume W1p.halfLineOpens 2} (hw0 : W1p.halfLineEval w 0 = 0)
    (hwμ : ‖W1p.value w‖ ^ 2 = μ) :
    realLineEnergy p (lineSolitonH1 hp2 hp6 hμ) <
      (1 / 2 : ℝ) * ‖W1p.gradient w‖ ^ 2 -
        (1 / p) * ∫ x in Ioi (0 : ℝ), |W1p.halfLineEval w x| ^ p := by
  rw [← realLineEnergy_of_halfLineZero (by linarith) w hw0]
  have hmass : ‖h1ValueL (realLineH1OfHalfLineZero w hw0)‖ ^ 2 = μ := by
    rw [norm_h1ValueL_sq_of_halfLineZero, hwμ]
  refine lt_of_le_of_ne (lineSoliton_le_realLineEnergy hp2 hp6 hμ hmass) fun heq ↦ ?_
  exact realLineEval_ne_zero_of_realLineEnergy_eq hp2 hp6 hμ hmass heq.symm.le 0
    (by rw [realLineEval_of_halfLineZero, hw0])

/-! ### 4. Cubic (`p = 4`) explicit formulas and sharpness witness -/

/-- Explicit cubic (`p = 4`) base soliton `solitonBase 4 x = √2 / cosh x`. -/
theorem solitonBase_four (x : ℝ) : solitonBase 4 x = Real.sqrt 2 / Real.cosh x := by
  rw [solitonBase_def]; norm_num; rw [← Real.sqrt_eq_rpow, Real.rpow_neg_one, div_eq_mul_inv]

private lemma tendsto_tanh_atTop_one : Tendsto Real.tanh atTop (𝓝 1) := by
  rw [show Real.tanh = fun x ↦ (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))) by
    ext x; rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
      div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0),
      div_eq_div_iff (by positivity) (by positivity)]
    have h2 : Real.exp (-x) * Real.exp (-x) = Real.exp (-(2 * x)) := by rw [← Real.exp_add]; ring_nf
    have h0 : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [← h2]; linear_combination 2 * Real.exp (-x) * h0]
  have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp (-(2 * x))) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop two_pos))).congr fun _ ↦ rfl
  have hd : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))))
      atTop (𝓝 ((1 - 0) / (1 + 0))) :=
    (tendsto_const_nhds.sub hexp0).div (tendsto_const_nhds.add hexp0) (by norm_num)
  simpa using hd

/-- The cubic (`p = 4`) base soliton mass equals `4`. -/
@[simp, grind =] theorem solitonBaseMass_four_eq : solitonBaseMass 4 = 4 := by
  rw [solitonBaseMass_def]
  have hd : ∀ x : ℝ, HasDerivAt (fun t ↦ 2 * Real.tanh t) ((solitonBase 4 x) ^ 2) x := fun x ↦
    ((hasDerivAt_tanh_real x).const_mul 2).congr_deriv
      (by rw [solitonBase_four, div_pow, Real.sq_sqrt zero_le_two]; ring)
  have htop : Tendsto (fun t ↦ 2 * Real.tanh t) atTop (𝓝 2) := by
    simpa using tendsto_tanh_atTop_one.const_mul 2
  have hbot : Tendsto (fun t ↦ 2 * Real.tanh t) atBot (𝓝 (-2)) := by
    have ht : Tendsto Real.tanh atBot (𝓝 (-1)) :=
      (tendsto_tanh_atTop_one.neg.comp tendsto_neg_atBot_atTop).congr fun x ↦ by
        simp only [Function.comp_apply, Real.tanh_neg, neg_neg]
    simpa using ht.const_mul 2
  linarith [integral_of_hasDerivAt_of_tendsto hd
    (integrable_solitonBase_sq (by norm_num : (2 : ℝ) < 4)) hbot htop]

/-- The cubic (`p = 4`) soliton energy coefficient equals `1 / 96`. -/
@[simp, grind =] theorem solitonEnergyCoeff_four_eq : solitonEnergyCoeff 4 = 1 / 96 := by
  rw [solitonEnergyCoeff_def, solitonBeta_def, solitonBaseMass_four_eq]; norm_num

/-- Exact cubic (`p = 4`) focusing NLS ground-state energy `-μ ^ 3 / 96`. -/
theorem realLineEnergy_lineSolitonH1_four {μ : ℝ} (hμ : 0 < μ) :
    realLineEnergy 4 (lineSolitonH1 (by norm_num : (2 : ℝ) < 4) (by norm_num : (4 : ℝ) < 6) hμ) =
      -μ ^ 3 / 96 := by
  rw [realLineEnergy_lineSolitonH1, solitonEnergyCoeff_four_eq, solitonBeta_def,
    show (2 : ℝ) * ((4 - 2) / (6 - 4)) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring

/-- Unit-mass two-sided exponential witness `x ↦ exp (-|x|)` in `RealLineH1`. -/
def realLineExpAbs : RealLineH1 :=
  let f : ℝ → ℝ := fun x ↦ Real.exp (-|x|)
  let g : ℝ → ℝ := fun x ↦ -realSign x * Real.exp (-|x|)
  have hfc : Continuous f := by fun_prop
  have hfl : MemLp f 2 volume := (memLp_two_iff_integrable_sq hfc.aestronglyMeasurable).mpr <|
    (integrable_exp_neg_mul_abs two_pos).congr <|
      Eventually.of_forall fun x ↦ by dsimp only [f]; rw [sq, ← Real.exp_add]; ring_nf
  have hgl : MemLp g 2 volume := by
    have hgm : AEStronglyMeasurable g volume :=
      ((measurable_realSign.neg).mul (by fun_prop)).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hgm).mpr <|
      (integrable_exp_neg_mul_abs two_pos).mono' (hgm.pow 2) ?_
    filter_upwards with x; dsimp only [g]
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, neg_sq, sq (Real.exp (-|x|)), ← Real.exp_add,
      show -|x| + -|x| = -(2 * |x|) by ring]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_realSign_le_one x) 2)
  have hneg : ∀ c d : ℝ, c ≤ d → d ≤ 0 → f d - f c = ∫ t in c..d, g t := fun c d hcd hd0 ↦ by
    rw [show ∫ t in c..d, g t = ∫ t in c..d, Real.exp t from intervalIntegral.integral_congr_ae (by
        filter_upwards [volume.ae_ne d] with t htd ht; rw [uIoc_of_le hcd] at ht
        have ht0 : t < 0 := (lt_of_le_of_ne ht.2 htd).trans_le hd0
        dsimp only [g]; rw [realSign_of_neg ht0, abs_of_neg ht0, neg_neg, neg_neg, one_mul]),
      integral_exp]; simp [f, abs_of_nonpos hd0, abs_of_nonpos (hcd.trans hd0)]
  have hpos : ∀ c d : ℝ, 0 ≤ c → c ≤ d → f d - f c = ∫ t in c..d, g t := fun c d hc0 hcd ↦ by
    rw [show ∫ t in c..d, g t = ∫ t in c..d, -Real.exp (-t) from
        intervalIntegral.integral_congr_ae (by
          filter_upwards with t ht; rw [uIoc_of_le hcd] at ht; dsimp only [g]
          rw [realSign_of_pos (hc0.trans_lt ht.1), abs_of_pos (hc0.trans_lt ht.1)]; ring),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ Real.exp (-t))
        (fun t _ ↦ by simpa using (hasDerivAt_neg t).exp)
        ((by fun_prop : Continuous fun t ↦ -Real.exp (-t)).intervalIntegrable c d)]
    simp [f, abs_of_nonneg hc0, abs_of_nonneg (hc0.trans hcd)]
  realLineH1OfFTC hfc hfl hgl fun _ _ hab ↦ ftc_split_zero hgl hneg hpos hab

@[simp, grind =] theorem realLineEval_realLineExpAbs (x : ℝ) :
    realLineEval realLineExpAbs x = Real.exp (-|x|) := by
  unfold realLineExpAbs; exact realLineEval_ofFTC _ _ _ _ x

/-- `realLineExpAbs` is nonzero in `RealLineH1`. -/
theorem realLineExpAbs_ne_zero : realLineExpAbs ≠ 0 := fun h ↦ by
  have := congrArg (fun u ↦ realLineEval u 0) h; simp at this

@[grind =] theorem norm_h1ValueL_sq_realLineExpAbs : ‖h1ValueL realLineExpAbs‖ ^ 2 = 1 := by
  rw [← integral_realLineEval_sq_eq, show (fun x : ℝ ↦ (realLineEval realLineExpAbs x) ^ 2) =
      fun x : ℝ ↦ Real.exp (-(2 * |x|)) by
    ext x; rw [realLineEval_realLineExpAbs, sq, ← Real.exp_add]; ring_nf,
    integral_exp_neg_mul_abs two_pos]; norm_num

@[grind =] theorem norm_h1DerivL_sq_realLineExpAbs : ‖h1DerivL realLineExpAbs‖ ^ 2 = 1 := by
  rw [← integral_h1DerivL_sq_eq, integral_congr_ae (show
      (fun x : ℝ ↦ ((h1DerivL realLineExpAbs : ℝ → ℝ) x) ^ 2) =ᵐ[volume]
      fun x ↦ Real.exp (-(2 * |x|)) from by
    filter_upwards [show (h1DerivL realLineExpAbs : ℝ → ℝ) =ᵐ[volume]
        fun x ↦ -realSign x * Real.exp (-|x|) from by
          unfold realLineExpAbs; exact h1DerivL_ofFTC_ae _ _ _ _, volume.ae_ne 0] with x hx hx0
    rw [hx, mul_pow, neg_sq, sq (Real.exp (-|x|)), ← Real.exp_add]
    have hs : (realSign x) ^ 2 = 1 := by
      rcases lt_trichotomy x 0 with h | rfl | h
      · simp [realSign_of_neg h]
      · exact absurd rfl hx0
      · simp [realSign_of_pos h]
    rw [hs, one_mul]; ring_nf), integral_exp_neg_mul_abs two_pos]; norm_num

/-- For `μ > 0`, `√μ • realLineExpAbs` is a nonzero `RealLineH1` element of exact `L²` mass `μ`
whose cubic (`p = 4`) energy `μ / 2 - μ ^ 2 / 8` strictly exceeds the soliton ground-state energy
`-μ ^ 3 / 96`. -/
theorem realLineEnergy_lineSolitonH1_four_lt_expAbs {μ : ℝ} (hμ : 0 < μ) :
    Real.sqrt μ • realLineExpAbs ≠ 0 ∧
      ‖h1ValueL (Real.sqrt μ • realLineExpAbs)‖ ^ 2 = μ ∧
      realLineEnergy 4
          (lineSolitonH1 (by norm_num : (2 : ℝ) < 4) (by norm_num : (4 : ℝ) < 6) hμ) <
        realLineEnergy 4 (Real.sqrt μ • realLineExpAbs) := by
  have hmass : ‖h1ValueL (Real.sqrt μ • realLineExpAbs)‖ ^ 2 = μ := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg μ), mul_pow,
      Real.sq_sqrt hμ.le, norm_h1ValueL_sq_realLineExpAbs, mul_one]
  have hder : ‖h1DerivL (Real.sqrt μ • realLineExpAbs)‖ ^ 2 = μ := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg μ), mul_pow,
      Real.sq_sqrt hμ.le, norm_h1DerivL_sq_realLineExpAbs, mul_one]
  have hint4 : ∫ x : ℝ, |realLineEval (Real.sqrt μ • realLineExpAbs) x| ^ (4 : ℝ) = μ ^ 2 / 2 := by
    rw [show (fun x : ℝ ↦ |realLineEval (Real.sqrt μ • realLineExpAbs) x| ^ (4 : ℝ)) = fun x : ℝ ↦
        μ ^ 2 * Real.exp (-(4 * |x|)) by
      ext x; rw [realLineEval_smul, realLineEval_realLineExpAbs, abs_of_pos (mul_pos
        (Real.sqrt_pos.mpr hμ) (Real.exp_pos _)), show (4 : ℝ) = (4 : ℕ) by norm_num,
        Real.rpow_natCast, mul_pow, show (Real.sqrt μ) ^ 4 = (Real.sqrt μ ^ 2) ^ 2 by ring,
        Real.sq_sqrt hμ.le, ← Real.exp_nat_mul]; push_cast; ring_nf,
      integral_const_mul, integral_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 4)]; ring
  refine ⟨smul_ne_zero (Real.sqrt_ne_zero'.mpr hμ) realLineExpAbs_ne_zero, hmass, ?_⟩
  rw [realLineEnergy_lineSolitonH1_four hμ, realLineEnergy_def, hder, hint4]
  nlinarith [sq_nonneg (μ - 6)]

end PaperLib.FocusingNLS

end
