module

public import PaperLib.Analysis.FrequencyEnvelope.SmoothCompositionLipschitz

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Reciprocal Shift and Global Real Cole–Hopf Inverse on `H^{s}(ℝ)`

Building on `PaperLib.Analysis.FrequencyEnvelope.SmoothCompositionLipschitz`, this module
constructs the reciprocal shift `invOneAddSubOne` (`(1 + u)⁻¹ - 1`) and the global real Cole–Hopf
inverse `twoLogNormOneAdd` (`2 ln |1 + u| = ln((1 + Re u)² + (Im u)²)`) on `H^{s}(ℝ)` (`s > 1/2`),
restricted away from the singularity `-1 : ℂ` via a smooth cutoff parameterized by a lower
nonvanishing threshold `c : ℝ`.

## Main declarations

* `BesselPotentialSpace.invOneAddSubOne`: reciprocal shift `(1 + u)⁻¹ - 1` on `H^{s}(ℝ)`.
* `BesselPotentialSpace.twoLogNormOneAdd`: real Cole–Hopf inverse `2 ln |1 + u|` on `H^{s}(ℝ)`.
* `BesselPotentialSpace.toZeroAtInftyCLM_invOneAddSubOne`,
  `BesselPotentialSpace.toZeroAtInftyCLM_twoLogNormOneAdd`: pointwise evaluation on
  `{u | ∀ x, c ≤ ‖1 + u(x)‖}` (`c > 0`).
* `BesselPotentialSpace.IsRealValued.twoLogNormOneAdd`: real-valuedness of `twoLogNormOneAdd`.
* `BesselPotentialSpace.norm_one_add_expSubOne_hardyPosCLM`,
  `BesselPotentialSpace.twoLogNormOneAdd_expSubOne_hardyPosCLM`: exact Cole–Hopf modulus identity
  `|1 + (e^{P_+ u} - 1)| = e^{u/2}` and exact inversion `2 ln |1 + (e^{P_+ u} - 1)| = u` for
  real-valued `u ∈ H^{s}(ℝ)`.
* `BesselPotentialSpace.exists_norm_invOneAddSubOne_le`,
  `BesselPotentialSpace.exists_norm_twoLogNormOneAdd_le`,
  `BesselPotentialSpace.exists_norm_twoLogNormOneAdd_sub_le`,
  `BesselPotentialSpace.exists_norm_inclusion_twoLogNormOneAdd_sub_le`,
  `BesselPotentialSpace.exists_norm_invOneAddSubOne_tame_le`,
  `BesselPotentialSpace.exists_norm_twoLogNormOneAdd_tame_le`: uniform `H^{s}` ball bounds, local
  `H^{s}` and `L²` Lipschitz bounds, and tame `H^{σ}` bounds (`σ ≥ s > 3/2`).
* `BesselPotentialSpace.derivCLM_invOneAddSubOne`,
  `BesselPotentialSpace.derivCLM_twoLogNormOneAdd`: spatial chain rules (`s > 3/2`).
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Filter Topology ContinuousLinearMap Metric
open scoped ENNReal SchwartzMap BesselPotentialSpace ComplexInnerProductSpace ZeroAtInfty
  LineDeriv RealInnerProductSpace Real ContDiff

namespace BesselPotentialSpace

/-! ### Reciprocal Shift `invOneAddSubOne` and Real Cole–Hopf Inverse `twoLogNormOneAdd` -/

section ColeHopfInverse

/-- Smooth cutoff `1 - χ_c(z)` vanishing near `-1 : ℂ` (`dist z (-1) ≤ min c 1 / 4`) and equal to
`1` on `{z : ℂ | min c 1 / 2 ≤ ‖1 + z‖}` (which includes `0` and `{z : ℂ | c ≤ ‖1 + z‖}`). -/
private def awayFromNegOneCutoff (c : ℝ) (z : ℂ) : ℝ :=
  if hc : 0 < c then
    let r : ℝ := min c 1
    let χ : ContDiffBump (-1 : ℂ) :=
      ⟨r / 4, r / 2, by positivity, by linarith [lt_min hc zero_lt_one]⟩
    1 - χ z
  else 0

private theorem contDiff_awayFromNegOneCutoff (c : ℝ) :
    ContDiff ℝ ∞ (awayFromNegOneCutoff c) := by
  unfold awayFromNegOneCutoff
  split_ifs with hc
  · dsimp only
    set r : ℝ := min c 1
    set χ : ContDiffBump (-1 : ℂ) :=
      ⟨r / 4, r / 2, by positivity, by linarith [lt_min hc zero_lt_one]⟩
    exact contDiff_const.sub χ.contDiff
  · exact contDiff_const

private theorem awayFromNegOneCutoff_eq_one_of_le {c : ℝ} (hc : 0 < c) {z : ℂ}
    (hz : min c 1 / 2 ≤ ‖1 + z‖) :
    awayFromNegOneCutoff c z = 1 := by
  unfold awayFromNegOneCutoff
  rw [dite_eq_left_of_eq_true (eq_true hc)]
  dsimp only
  set r : ℝ := min c 1
  set χ : ContDiffBump (-1 : ℂ) :=
    ⟨r / 4, r / 2, by positivity, by linarith [lt_min hc zero_lt_one]⟩
  have hdist : χ.rOut ≤ dist z (-1) := by
    rw [dist_eq_norm, sub_neg_eq_add, add_comm]
    exact hz
  rw [χ.zero_of_le_dist hdist, sub_zero]

private theorem awayFromNegOneCutoff_eventually_zero {c : ℝ} (hc : 0 < c)
    {z : ℂ} (hz : ‖1 + z‖ < min c 1 / 4) :
    awayFromNegOneCutoff c =ᶠ[𝓝 z] fun _ ↦ 0 := by
  have hr : 0 < min c 1 := lt_min hc zero_lt_one
  have hopen : IsOpen {w : ℂ | ‖1 + w‖ < min c 1 / 4} :=
    isOpen_lt (continuous_norm.comp (continuous_const.add continuous_id)) continuous_const
  filter_upwards [hopen.mem_nhds hz] with w hw
  unfold awayFromNegOneCutoff
  rw [dite_eq_left_of_eq_true (eq_true hc)]
  dsimp only
  set r : ℝ := min c 1
  set χ : ContDiffBump (-1 : ℂ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hmem : w ∈ closedBall (-1 : ℂ) χ.rIn := by
    rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add, add_comm]
    exact le_of_lt hw
  rw [χ.one_of_mem_closedBall hmem, sub_self]

/-- Smooth globalized reciprocal shift `z ↦ (awayFromNegOneCutoff c z) * ((1 + z)⁻¹ - 1)`. -/
private def smoothInvOneAddSubOneFun (c : ℝ) (z : ℂ) : ℂ :=
  (awayFromNegOneCutoff c z : ℂ) * ((1 + z)⁻¹ - 1)

private theorem smoothInvOneAddSubOneFun_zero (c : ℝ) :
    smoothInvOneAddSubOneFun c 0 = 0 := by
  simp [smoothInvOneAddSubOneFun]

private theorem smoothInvOneAddSubOneFun_eq_of_le {c : ℝ} (hc : 0 < c) {z : ℂ}
    (hz : c ≤ ‖1 + z‖) :
    smoothInvOneAddSubOneFun c z = (1 + z)⁻¹ - 1 := by
  unfold smoothInvOneAddSubOneFun
  have hmin : min c 1 / 2 ≤ ‖1 + z‖ := by linarith [min_le_left c 1, hc]
  rw [awayFromNegOneCutoff_eq_one_of_le hc hmin, Complex.ofReal_one, one_mul]

private theorem contDiff_smoothInvOneAddSubOneFun (c : ℝ) :
    ContDiff ℝ ∞ (smoothInvOneAddSubOneFun c) := by
  by_cases hc : 0 < c
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : ‖1 + z‖ < min c 1 / 4
    · have hev : smoothInvOneAddSubOneFun c =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
        filter_upwards [awayFromNegOneCutoff_eventually_zero hc hz] with w hw
        simp [smoothInvOneAddSubOneFun, hw]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · push Not at hz
      have hne : 1 + z ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hz
        linarith [lt_min hc zero_lt_one]
      have hinv : ContDiffAt ℝ ∞ (fun w : ℂ ↦ (1 + w)⁻¹ - 1) z := by
        have h1 : ContDiffAt ℂ ∞ (fun w : ℂ ↦ (1 + w)⁻¹) z :=
          (contDiffAt_inv ℂ hne).comp z (contDiffAt_const.add contDiffAt_id)
        exact (h1.restrict_scalars ℝ).sub contDiffAt_const
      exact (Complex.ofRealCLM.contDiff.comp (contDiff_awayFromNegOneCutoff c)).contDiffAt.mul hinv
  · have heq : smoothInvOneAddSubOneFun c = fun _ ↦ 0 := by
      funext z; simp [smoothInvOneAddSubOneFun, awayFromNegOneCutoff, hc]
    rw [heq]; exact contDiff_const

/-- Smooth globalized real Cole–Hopf logarithm `z ↦ awayFromNegOneCutoff c z * ln(‖1 + z‖²)`. -/
private def smoothTwoLogNormOneAddFun (c : ℝ) (z : ℂ) : ℂ :=
  ((awayFromNegOneCutoff c z * Real.log (Complex.normSq (1 + z)) : ℝ) : ℂ)

private theorem smoothTwoLogNormOneAddFun_zero (c : ℝ) :
    smoothTwoLogNormOneAddFun c 0 = 0 := by
  simp [smoothTwoLogNormOneAddFun]

private theorem smoothTwoLogNormOneAddFun_im (c : ℝ) (z : ℂ) :
    (smoothTwoLogNormOneAddFun c z).im = 0 := by
  simp [smoothTwoLogNormOneAddFun]

private theorem smoothTwoLogNormOneAddFun_eq_of_le {c : ℝ} (hc : 0 < c) {z : ℂ}
    (hz : c ≤ ‖1 + z‖) :
    smoothTwoLogNormOneAddFun c z = ((2 * Real.log ‖1 + z‖ : ℝ) : ℂ) := by
  unfold smoothTwoLogNormOneAddFun
  have hmin : min c 1 / 2 ≤ ‖1 + z‖ := by linarith [min_le_left c 1, hc]
  rw [awayFromNegOneCutoff_eq_one_of_le hc hmin, one_mul, ← Complex.sq_norm,
    Real.log_pow, Nat.cast_ofNat]

private theorem contDiff_smoothTwoLogNormOneAddFun (c : ℝ) :
    ContDiff ℝ ∞ (smoothTwoLogNormOneAddFun c) := by
  by_cases hc : 0 < c
  · suffices hreal : ContDiff ℝ ∞
        (fun z : ℂ ↦ awayFromNegOneCutoff c z * Real.log (Complex.normSq (1 + z))) from
      Complex.ofRealCLM.contDiff.comp hreal
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : ‖1 + z‖ < min c 1 / 4
    · have hev : (fun w : ℂ ↦ awayFromNegOneCutoff c w * Real.log (Complex.normSq (1 + w))) =ᶠ[𝓝 z]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [awayFromNegOneCutoff_eventually_zero hc hz] with w hw
        simp [hw]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · push Not at hz
      have hne : 1 + z ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hz
        linarith [lt_min hc zero_lt_one]
      have hnsq_ne : Complex.normSq (1 + z) ≠ 0 := (Complex.normSq_pos.2 hne).ne'
      have hnsq_smooth : ContDiff ℝ ∞ (fun w : ℂ ↦ Complex.normSq (1 + w)) := by
        have heq : (fun w : ℂ ↦ Complex.normSq (1 + w)) =
            fun w : ℂ ↦ (1 + Complex.reCLM w) * (1 + Complex.reCLM w) +
              Complex.imCLM w * Complex.imCLM w := by
          funext w; simp [Complex.normSq_apply]
        rw [heq]
        exact ((contDiff_const.add Complex.reCLM.contDiff).mul
          (contDiff_const.add Complex.reCLM.contDiff)).add
          (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
      have hlog : ContDiffAt ℝ ∞ (fun w : ℂ ↦ Real.log (Complex.normSq (1 + w))) z :=
        hnsq_smooth.contDiffAt.log hnsq_ne
      exact (contDiff_awayFromNegOneCutoff c).contDiffAt.mul hlog
  · have heq : smoothTwoLogNormOneAddFun c = fun _ ↦ 0 := by
      funext z; simp [smoothTwoLogNormOneAddFun, awayFromNegOneCutoff, hc]
    rw [heq]; exact contDiff_const

/-- **Reciprocal shift `(1 + u)⁻¹ - 1` on `H^{s}(ℝ)`** (`s > 1/2`), parameterized by a lower
nonvanishing threshold `c : ℝ`. Whenever `c > 0` and `∀ x, c ≤ ‖1 + u(x)‖`, its continuous
representative equals `(1 + u(x))⁻¹ - 1` everywhere (independent of `c`). -/
def invOneAddSubOne {s : ℝ} (hs : 1 < 2 * s) (c : ℝ) (u : H^{s}(ℝ)) : H^{s}(ℝ) :=
  compSmooth hs (smoothInvOneAddSubOneFun c) (contDiff_smoothInvOneAddSubOneFun c)
    (smoothInvOneAddSubOneFun_zero c) u

/-- **Global real Cole–Hopf inverse `2 ln |1 + u|` on `H^{s}(ℝ)`** (`s > 1/2`), parameterized by a
lower nonvanishing threshold `c : ℝ`. Whenever `c > 0` and `∀ x, c ≤ ‖1 + u(x)‖`, its continuous
representative equals `2 * Real.log ‖1 + u(x)‖` everywhere (independent of `c`). -/
def twoLogNormOneAdd {s : ℝ} (hs : 1 < 2 * s) (c : ℝ) (u : H^{s}(ℝ)) : H^{s}(ℝ) :=
  compSmooth hs (smoothTwoLogNormOneAddFun c) (contDiff_smoothTwoLogNormOneAddFun c)
    (smoothTwoLogNormOneAddFun_zero c) u

@[simp]
theorem invOneAddSubOne_zero {s : ℝ} (hs : 1 < 2 * s) (c : ℝ) :
    invOneAddSubOne hs c 0 = 0 :=
  compSmooth_zero hs _ _ _

@[simp]
theorem twoLogNormOneAdd_zero {s : ℝ} (hs : 1 < 2 * s) (c : ℝ) :
    twoLogNormOneAdd hs c 0 = 0 :=
  compSmooth_zero hs _ _ _

/-- Pointwise evaluation of `invOneAddSubOne` under `∀ x, c ≤ ‖1 + u(x)‖` (`c > 0`). -/
theorem toZeroAtInftyCLM_invOneAddSubOne {s : ℝ} (hs : 1 < 2 * s)
    (hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s) {c : ℝ} (hc : 0 < c) {u : H^{s}(ℝ)}
    (hlb : ∀ x : ℝ, c ≤ ‖1 + toZeroAtInftyCLM hs' u x‖) (x : ℝ) :
    toZeroAtInftyCLM hs' (invOneAddSubOne hs c u) x = (1 + toZeroAtInftyCLM hs' u x)⁻¹ - 1 := by
  rw [invOneAddSubOne, toZeroAtInftyCLM_compSmooth, smoothInvOneAddSubOneFun_eq_of_le hc (hlb x)]

/-- Pointwise evaluation of `twoLogNormOneAdd` under `∀ x, c ≤ ‖1 + u(x)‖` (`c > 0`). -/
theorem toZeroAtInftyCLM_twoLogNormOneAdd {s : ℝ} (hs : 1 < 2 * s)
    (hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s) {c : ℝ} (hc : 0 < c) {u : H^{s}(ℝ)}
    (hlb : ∀ x : ℝ, c ≤ ‖1 + toZeroAtInftyCLM hs' u x‖) (x : ℝ) :
    toZeroAtInftyCLM hs' (twoLogNormOneAdd hs c u) x =
      ((2 * Real.log ‖1 + toZeroAtInftyCLM hs' u x‖ : ℝ) : ℂ) := by
  rw [twoLogNormOneAdd, toZeroAtInftyCLM_compSmooth, smoothTwoLogNormOneAddFun_eq_of_le hc (hlb x)]

/-- Threshold independence of `invOneAddSubOne` on nonvanishing functions. -/
theorem invOneAddSubOne_congr_threshold {s : ℝ} (hs : 1 < 2 * s)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {u : H^{s}(ℝ)}
    (hlb₁ : ∀ x : ℝ,
      c₁ ≤ ‖1 + toZeroAtInftyCLM (by rw [Module.finrank_self, Nat.cast_one]; exact hs) u x‖)
    (hlb₂ : ∀ x : ℝ,
      c₂ ≤ ‖1 + toZeroAtInftyCLM (by rw [Module.finrank_self, Nat.cast_one]; exact hs) u x‖) :
    invOneAddSubOne hs c₁ u = invOneAddSubOne hs c₂ u := by
  have hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by rw [Module.finrank_self, Nat.cast_one]; exact hs
  apply toZeroAtInftyCLM_injective hs'
  ext x
  rw [toZeroAtInftyCLM_invOneAddSubOne hs hs' hc₁ hlb₁ x,
    toZeroAtInftyCLM_invOneAddSubOne hs hs' hc₂ hlb₂ x]

/-- Threshold independence of `twoLogNormOneAdd` on nonvanishing functions. -/
theorem twoLogNormOneAdd_congr_threshold {s : ℝ} (hs : 1 < 2 * s)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {u : H^{s}(ℝ)}
    (hlb₁ : ∀ x : ℝ,
      c₁ ≤ ‖1 + toZeroAtInftyCLM (by rw [Module.finrank_self, Nat.cast_one]; exact hs) u x‖)
    (hlb₂ : ∀ x : ℝ,
      c₂ ≤ ‖1 + toZeroAtInftyCLM (by rw [Module.finrank_self, Nat.cast_one]; exact hs) u x‖) :
    twoLogNormOneAdd hs c₁ u = twoLogNormOneAdd hs c₂ u := by
  have hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by rw [Module.finrank_self, Nat.cast_one]; exact hs
  apply toZeroAtInftyCLM_injective hs'
  ext x
  rw [toZeroAtInftyCLM_twoLogNormOneAdd hs hs' hc₁ hlb₁ x,
    toZeroAtInftyCLM_twoLogNormOneAdd hs hs' hc₂ hlb₂ x]

/-- Inclusion compatibility of `invOneAddSubOne`. -/
theorem inclusion_invOneAddSubOne {r s : ℝ} (hr : 1 < 2 * r) (hrs : r ≤ s) (c : ℝ) (u : H^{s}(ℝ)) :
    inclusion hrs (invOneAddSubOne (by linarith) c u) =
      invOneAddSubOne hr c (inclusion hrs u) :=
  inclusion_compSmooth hr hrs _ _ _ u

/-- Inclusion compatibility of `twoLogNormOneAdd`. -/
theorem inclusion_twoLogNormOneAdd {r s : ℝ} (hr : 1 < 2 * r) (hrs : r ≤ s) (c : ℝ)
    (u : H^{s}(ℝ)) :
    inclusion hrs (twoLogNormOneAdd (by linarith) c u) =
      twoLogNormOneAdd hr c (inclusion hrs u) :=
  inclusion_compSmooth hr hrs _ _ _ u

/-- `twoLogNormOneAdd` is always real-valued (`H^{s}(ℝ → ℝ)`). -/
theorem IsRealValued.twoLogNormOneAdd {s : ℝ} (hs : 1 < 2 * s) (c : ℝ) (u : H^{s}(ℝ)) :
    (BesselPotentialSpace.twoLogNormOneAdd hs c u).IsRealValued := by
  have hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by rw [Module.finrank_self, Nat.cast_one]; exact hs
  rw [isRealValued_iff_im_toZeroAtInftyCLM_eq_zero hs']
  intro x
  rw [BesselPotentialSpace.twoLogNormOneAdd, toZeroAtInftyCLM_compSmooth,
    smoothTwoLogNormOneAddFun_im]

/-- Multiplicative inverse identity `(1 + u) * ((1 + u)⁻¹ - 1) + u = 0` in `H^{s}(ℝ)` (`s > 1/2`),
expressed as `invOneAddSubOne + u + u * invOneAddSubOne = 0`. -/
theorem invOneAddSubOne_add_mulCLM_eq_zero {s : ℝ} (hs : 1 < 2 * s)
    {c : ℝ} (hc : 0 < c) {u : H^{s}(ℝ)}
    (hlb : ∀ x : ℝ,
      c ≤ ‖1 + toZeroAtInftyCLM (by rw [Module.finrank_self, Nat.cast_one]; exact hs) u x‖) :
    invOneAddSubOne hs c u + u +
      mulCLM (by rw [Module.finrank_self, Nat.cast_one]; exact hs) u
        (invOneAddSubOne hs c u) = 0 := by
  have hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by
    rw [Module.finrank_self, Nat.cast_one]; exact hs
  apply toZeroAtInftyCLM_injective hs'
  ext x
  simp only [map_add, map_zero, FunLike.coe_add, FunLike.coe_zero,
    Pi.add_apply, Pi.zero_apply, toZeroAtInftyCLM_mulCLM,
    toZeroAtInftyCLM_invOneAddSubOne hs hs' hc hlb x]
  have hne : 1 + toZeroAtInftyCLM hs' u x ≠ 0 := by
    intro h0; have h := hlb x; rw [h0, norm_zero] at h; linarith
  set z := toZeroAtInftyCLM hs' u x
  have hcalc : (1 + z) * ((1 + z)⁻¹ - 1) + z = 0 := by
    rw [mul_sub, mul_inv_cancel₀ hne, mul_one]; ring
  calc (1 + z)⁻¹ - 1 + z + z * ((1 + z)⁻¹ - 1)
      = (1 + z) * ((1 + z)⁻¹ - 1) + z := by ring
    _ = 0 := hcalc

/-- **Cole–Hopf modulus identity**: for real-valued `u ∈ H^{s}(ℝ)` (`s > 1/2`),
`‖1 + (e^{P_+ u} - 1)(x)‖ = exp((u x).re / 2)`. -/
theorem norm_one_add_expSubOne_hardyPosCLM {s : ℝ} (hs : 1 < 2 * s)
    {u : H^{s}(ℝ)} (hu : u.IsRealValued) (x : ℝ) :
    let hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by
      rw [Module.finrank_self, Nat.cast_one]; exact hs
    ‖1 + toZeroAtInftyCLM hs' (expSubOne hs' (hardyPosCLM s u)) x‖ =
      Real.exp ((toZeroAtInftyCLM hs' u x).re / 2) := by
  intro hs'
  rw [toZeroAtInftyCLM_expSubOne, add_sub_cancel, Complex.norm_exp]
  congr 1
  have hHu : (hilbertTransformCLM s u).IsRealValued := hu.hilbertTransformCLM
  have him_u := (isRealValued_iff_im_toZeroAtInftyCLM_eq_zero hs' u).1 hu x
  have him_Hu := (isRealValued_iff_im_toZeroAtInftyCLM_eq_zero hs' _).1 hHu x
  rw [hardyPosCLM_def]
  simp only [smul_apply, add_apply, id_apply, map_smul, map_add, smul_eq_mul]
  simp [Complex.mul_re, him_u, him_Hu]
  ring

/-- Uniform positive lower bound `exp(-‖u‖_{L^∞} / 2) ≤ ‖1 + (e^{P_+ u} - 1)(x)‖` for real-valued
`u ∈ H^{s}(ℝ)` (`s > 1/2`). -/
theorem exp_neg_div_two_le_norm_one_add_expSubOne_hardyPosCLM {s : ℝ} (hs : 1 < 2 * s)
    {u : H^{s}(ℝ)} (hu : u.IsRealValued) (x : ℝ) :
    let hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by
      rw [Module.finrank_self, Nat.cast_one]; exact hs
    Real.exp (-‖toZeroAtInftyCLM hs' u‖ / 2) ≤
      ‖1 + toZeroAtInftyCLM hs' (expSubOne hs' (hardyPosCLM s u)) x‖ := by
  intro hs'
  rw [norm_one_add_expSubOne_hardyPosCLM hs hu x]
  refine Real.exp_le_exp.2 ?_
  have h1 : |(toZeroAtInftyCLM hs' u x).re| ≤ ‖toZeroAtInftyCLM hs' u x‖ :=
    Complex.abs_re_le_norm _
  have h2 : ‖toZeroAtInftyCLM hs' u x‖ ≤ ‖toZeroAtInftyCLM hs' u‖ := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact BoundedContinuousFunction.norm_coe_le_norm (toZeroAtInftyCLM hs' u).toBCF x
  linarith [neg_abs_le (toZeroAtInftyCLM hs' u x).re]

/-- **Exact Cole–Hopf inversion**: for real-valued `u ∈ H^{s}(ℝ)` (`s > 1/2`) and any `c > 0` with
`∀ x, c ≤ ‖1 + (e^{P_+ u} - 1)(x)‖`,
`twoLogNormOneAdd hs c (expSubOne hs' (hardyPosCLM s u)) = u`. -/
theorem twoLogNormOneAdd_expSubOne_hardyPosCLM {s : ℝ} (hs : 1 < 2 * s)
    {u : H^{s}(ℝ)} (hu : u.IsRealValued) {c : ℝ} (hc : 0 < c)
    (hlb : ∀ x : ℝ,
      c ≤ ‖1 + toZeroAtInftyCLM (by rw [Module.finrank_self, Nat.cast_one]; exact hs)
        (expSubOne (by rw [Module.finrank_self, Nat.cast_one]; exact hs) (hardyPosCLM s u)) x‖) :
    twoLogNormOneAdd hs c
      (expSubOne (by rw [Module.finrank_self, Nat.cast_one]; exact hs) (hardyPosCLM s u)) = u := by
  have hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by rw [Module.finrank_self, Nat.cast_one]; exact hs
  apply toZeroAtInftyCLM_injective hs'
  ext x
  rw [toZeroAtInftyCLM_twoLogNormOneAdd hs hs' hc hlb x,
    norm_one_add_expSubOne_hardyPosCLM hs hu x, Real.log_exp]
  have him_u := (isRealValued_iff_im_toZeroAtInftyCLM_eq_zero hs' u).1 hu x
  apply Complex.ext
  · simp; ring
  · simp [him_u]

/-- **Uniform `H^{s}(ℝ)` bound for `invOneAddSubOne` on balls** (`s > 1/2`). -/
theorem exists_norm_invOneAddSubOne_le {s : ℝ} (hs : 1 < 2 * s) (c : ℝ) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H^{s}(ℝ), ‖u‖ ≤ M → ‖invOneAddSubOne hs c u‖ ≤ C * ‖u‖ :=
  exists_norm_compSmooth_le hs _ _ _ M hM

/-- **Uniform `H^{s}(ℝ)` bound for `twoLogNormOneAdd` on balls** (`s > 1/2`). -/
theorem exists_norm_twoLogNormOneAdd_le {s : ℝ} (hs : 1 < 2 * s) (c : ℝ) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H^{s}(ℝ), ‖u‖ ≤ M → ‖twoLogNormOneAdd hs c u‖ ≤ C * ‖u‖ :=
  exists_norm_compSmooth_le hs _ _ _ M hM

/-- **Local `H^{s}(ℝ)` Lipschitz bound for `twoLogNormOneAdd`** (`s > 1/2`). -/
theorem exists_norm_twoLogNormOneAdd_sub_le {s : ℝ} (hs : 1 < 2 * s) (c : ℝ) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : H^{s}(ℝ), ‖u‖ ≤ M → ‖v‖ ≤ M →
      ‖twoLogNormOneAdd hs c u - twoLogNormOneAdd hs c v‖ ≤ C * ‖u - v‖ :=
  exists_norm_compSmooth_sub_le hs _ _ _ M hM

/-- **Local `H^{s}(ℝ)` Lipschitz bound for `invOneAddSubOne`** (`s > 1/2`). -/
theorem exists_norm_invOneAddSubOne_sub_le {s : ℝ} (hs : 1 < 2 * s) (c : ℝ) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : H^{s}(ℝ), ‖u‖ ≤ M → ‖v‖ ≤ M →
      ‖invOneAddSubOne hs c u - invOneAddSubOne hs c v‖ ≤ C * ‖u - v‖ :=
  exists_norm_compSmooth_sub_le hs _ _ _ M hM

/-- **Local `L²(ℝ)` Lipschitz bound for `twoLogNormOneAdd`** (`s > 1/2`). -/
theorem exists_norm_inclusion_twoLogNormOneAdd_sub_le {s : ℝ} (hs : 1 < 2 * s) (c : ℝ)
    (R : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u v : H^{s}(ℝ),
      ‖toZeroAtInftyCLM (by rw [Module.finrank_self, Nat.cast_one]; exact hs) u‖ ≤ R →
      ‖toZeroAtInftyCLM (by rw [Module.finrank_self, Nat.cast_one]; exact hs) v‖ ≤ R →
      ‖inclusion (by linarith : (0 : ℝ) ≤ s)
          (twoLogNormOneAdd hs c u - twoLogNormOneAdd hs c v)‖ ≤
        L * ‖inclusion (by linarith : (0 : ℝ) ≤ s) (u - v)‖ :=
  exists_norm_inclusion_compSmooth_sub_le hs _ _ _ R

/-- **Tame `H^{σ}(ℝ)` bound for `invOneAddSubOne`** (`σ ≥ s > 3/2`). -/
theorem exists_norm_invOneAddSubOne_tame_le {s σ : ℝ} (hs : 3 < 2 * s) (hsσ : s ≤ σ)
    (c : ℝ) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H^{σ}(ℝ), ‖inclusion hsσ u‖ ≤ M →
      ‖invOneAddSubOne (by linarith) c u‖ ≤ C * ‖u‖ :=
  exists_norm_compSmooth_tame_le hs hsσ _ _ _ M hM

/-- **Tame `H^{σ}(ℝ)` bound for `twoLogNormOneAdd`** (`σ ≥ s > 3/2`). -/
theorem exists_norm_twoLogNormOneAdd_tame_le {s σ : ℝ} (hs : 3 < 2 * s) (hsσ : s ≤ σ)
    (c : ℝ) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H^{σ}(ℝ), ‖inclusion hsσ u‖ ≤ M →
      ‖twoLogNormOneAdd (by linarith) c u‖ ≤ C * ‖u‖ :=
  exists_norm_compSmooth_tame_le hs hsσ _ _ _ M hM

/-- **Spatial chain rule for `invOneAddSubOne`** (`s > 3/2`):
when `∀ x, c ≤ ‖1 + u(x)‖` (`c > 0`), denoting `b = invOneAddSubOne (s - 1) c (inclusion _ u)`,
`∂_x ((1 + u)⁻¹ - 1) = - (u_x + 2 b u_x + b² u_x)` in `H^{s - 1}(ℝ)`. -/
theorem derivCLM_invOneAddSubOne {s : ℝ} (hs : 3 < 2 * s) {c : ℝ} (hc : 0 < c)
    {u : H^{s}(ℝ)}
    (hlb : ∀ x : ℝ,
      c ≤ ‖1 + toZeroAtInftyCLM (by rw [Module.finrank_self, Nat.cast_one]; linarith) u x‖) :
    let hs1' : (Module.finrank ℝ ℝ : ℝ) < 2 * (s - 1) := by
      rw [Module.finrank_self, Nat.cast_one]; linarith
    let b : H^{s - 1}(ℝ) := invOneAddSubOne (by linarith) c (inclusion (by linarith) u)
    let ux : H^{s - 1}(ℝ) := derivCLM s u
    derivCLM s (invOneAddSubOne (by linarith) c u) =
      -(ux + (2 : ℂ) • mulCLM hs1' b ux + mulCLM hs1' (mulCLM hs1' b b) ux) := by
  intro hs1' b ux
  have hs_half : 1 < 2 * s := by linarith
  have hs1_half : 1 < 2 * (s - 1) := by linarith
  have hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by
    rw [Module.finrank_self, Nat.cast_one]; exact hs_half
  apply toZeroAtInftyCLM_injective hs1'
  ext x
  have hlb1 : ∀ y : ℝ, c ≤ ‖1 + toZeroAtInftyCLM hs1' (inclusion (by linarith) u) y‖ := fun y ↦ by
    rw [toZeroAtInftyCLM_inclusion]; exact hlb y
  have hne : ∀ y : ℝ, 1 + toZeroAtInftyCLM hs' u y ≠ 0 := fun y h0 ↦ by
    have h := hlb y; rw [h0, norm_zero] at h; linarith
  have hd_u : HasDerivAt (fun y : ℝ ↦ 1 + toZeroAtInftyCLM hs' u y)
      (toZeroAtInftyCLM hs1' ux x) x :=
    (hasDerivAt_toZeroAtInftyCLM hs' hs1' u x).const_add 1
  have hd_inv : HasDerivAt (fun y : ℝ ↦ (1 + toZeroAtInftyCLM hs' u y)⁻¹ - 1)
      (-toZeroAtInftyCLM hs1' ux x / (1 + toZeroAtInftyCLM hs' u x) ^ 2) x :=
    (hd_u.inv (hne x)).sub_const 1
  have hd_lhs : HasDerivAt (fun y : ℝ ↦ (1 + toZeroAtInftyCLM hs' u y)⁻¹ - 1)
      (toZeroAtInftyCLM hs1' (derivCLM s (invOneAddSubOne hs_half c u)) x) x :=
    (hasDerivAt_toZeroAtInftyCLM hs' hs1' (invOneAddSubOne hs_half c u) x).congr_of_eventuallyEq
      (.of_forall fun y ↦ (toZeroAtInftyCLM_invOneAddSubOne hs_half hs' hc hlb y).symm)
  rw [hd_lhs.unique hd_inv]
  simp only [b, map_neg, map_add, map_smul, FunLike.coe_neg,
    FunLike.coe_add, FunLike.coe_smul, Pi.neg_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, toZeroAtInftyCLM_mulCLM,
    toZeroAtInftyCLM_invOneAddSubOne hs1_half hs1' hc hlb1 x,
    toZeroAtInftyCLM_inclusion]
  set z := 1 + toZeroAtInftyCLM hs' u x
  have hz : z ≠ 0 := hne x
  field_simp [hz]
  ring

/-- **Spatial chain rule for `twoLogNormOneAdd`** (`s > 3/2`):
when `∀ x, c ≤ ‖1 + u(x)‖` (`c > 0`),
`∂_x (2 ln |1 + u|) = 2 Re(u_x + ((1 + u)⁻¹ - 1) u_x)` in `H^{s - 1}(ℝ)`. -/
theorem derivCLM_twoLogNormOneAdd {s : ℝ} (hs : 3 < 2 * s) {c : ℝ} (hc : 0 < c)
    {u : H^{s}(ℝ)}
    (hlb : ∀ x : ℝ,
      c ≤ ‖1 + toZeroAtInftyCLM (by rw [Module.finrank_self, Nat.cast_one]; linarith) u x‖) :
    let hs1' : (Module.finrank ℝ ℝ : ℝ) < 2 * (s - 1) := by
      rw [Module.finrank_self, Nat.cast_one]; linarith
    let b : H^{s - 1}(ℝ) := invOneAddSubOne (by linarith) c (inclusion (by linarith) u)
    let ux : H^{s - 1}(ℝ) := derivCLM s u
    derivCLM s (twoLogNormOneAdd (by linarith) c u) =
      (2 : ℂ) • realPartRCLM (s - 1) (ux + mulCLM hs1' b ux) := by
  intro hs1' b ux
  have hs_half : 1 < 2 * s := by linarith
  have hs1_half : 1 < 2 * (s - 1) := by linarith
  have hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by
    rw [Module.finrank_self, Nat.cast_one]; exact hs_half
  apply toZeroAtInftyCLM_injective hs1'
  ext x
  have hlb1 : ∀ y : ℝ, c ≤ ‖1 + toZeroAtInftyCLM hs1' (inclusion (by linarith) u) y‖ := fun y ↦ by
    rw [toZeroAtInftyCLM_inclusion]; exact hlb y
  have hne : ∀ y : ℝ, 1 + toZeroAtInftyCLM hs' u y ≠ 0 := fun y h0 ↦ by
    have h := hlb y; rw [h0, norm_zero] at h; linarith
  have hd_u : HasDerivAt (toZeroAtInftyCLM hs' u) (toZeroAtInftyCLM hs1' ux x) x :=
    hasDerivAt_toZeroAtInftyCLM hs' hs1' u x
  have hd_re : HasDerivAt (fun y : ℝ ↦ 1 + (toZeroAtInftyCLM hs' u y).re)
      (toZeroAtInftyCLM hs1' ux x).re x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ Complex.reCLM (toZeroAtInftyCLM hs' u y))
        (Complex.reCLM (toZeroAtInftyCLM hs1' ux x)) x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd_u
    simpa using h1.const_add 1
  have hd_im : HasDerivAt (fun y : ℝ ↦ (toZeroAtInftyCLM hs' u y).im)
      (toZeroAtInftyCLM hs1' ux x).im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd_u
  set zr := 1 + (toZeroAtInftyCLM hs' u x).re
  set zi := (toZeroAtInftyCLM hs' u x).im
  set dr := (toZeroAtInftyCLM hs1' ux x).re
  set di := (toZeroAtInftyCLM hs1' ux x).im
  have hd_nsq : HasDerivAt (fun y : ℝ ↦ Complex.normSq (1 + toZeroAtInftyCLM hs' u y))
      (2 * zr * dr + 2 * zi * di) x := by
    have heq : (fun y : ℝ ↦ Complex.normSq (1 + toZeroAtInftyCLM hs' u y)) =
        fun y : ℝ ↦ (1 + (toZeroAtInftyCLM hs' u y).re) * (1 + (toZeroAtInftyCLM hs' u y).re) +
          (toZeroAtInftyCLM hs' u y).im * (toZeroAtInftyCLM hs' u y).im := by
      funext y; simp [Complex.normSq_apply]
    rw [heq]
    convert (hd_re.mul hd_re).add (hd_im.mul hd_im) using 1
    dsimp only [zr, zi, dr, di]; ring
  have hnsq_ne : Complex.normSq (1 + toZeroAtInftyCLM hs' u x) ≠ 0 :=
    (Complex.normSq_pos.2 (hne x)).ne'
  have hd_log_real : HasDerivAt
      (fun y : ℝ ↦ Real.log (Complex.normSq (1 + toZeroAtInftyCLM hs' u y)))
      ((2 * zr * dr + 2 * zi * di) / Complex.normSq (1 + toZeroAtInftyCLM hs' u x)) x :=
    hd_nsq.log hnsq_ne
  have hd_log_c : HasDerivAt
      (fun y : ℝ ↦ ((2 * Real.log ‖1 + toZeroAtInftyCLM hs' u y‖ : ℝ) : ℂ))
      ((((2 * zr * dr + 2 * zi * di) /
        Complex.normSq (1 + toZeroAtInftyCLM hs' u x)) : ℝ) : ℂ) x := by
    have heq : (fun y : ℝ ↦ ((2 * Real.log ‖1 + toZeroAtInftyCLM hs' u y‖ : ℝ) : ℂ)) =
        fun y : ℝ ↦
          Complex.ofRealCLM (Real.log (Complex.normSq (1 + toZeroAtInftyCLM hs' u y))) := by
      funext y
      simp [← Complex.sq_norm, Real.log_pow]
    rw [heq]
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd_log_real
  have hd_lhs : HasDerivAt
      (fun y : ℝ ↦ ((2 * Real.log ‖1 + toZeroAtInftyCLM hs' u y‖ : ℝ) : ℂ))
      (toZeroAtInftyCLM hs1' (derivCLM s (twoLogNormOneAdd hs_half c u)) x) x :=
    (hasDerivAt_toZeroAtInftyCLM hs' hs1' (twoLogNormOneAdd hs_half c u) x).congr_of_eventuallyEq
      (.of_forall fun y ↦ (toZeroAtInftyCLM_twoLogNormOneAdd hs_half hs' hc hlb y).symm)
  rw [hd_lhs.unique hd_log_c]
  simp only [b, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    toZeroAtInftyCLM_realPartRCLM, map_add, FunLike.coe_add, Pi.add_apply,
    toZeroAtInftyCLM_mulCLM, toZeroAtInftyCLM_invOneAddSubOne hs1_half hs1' hc hlb1 x,
    toZeroAtInftyCLM_inclusion]
  have hprod :
      (↑(toZeroAtInftyCLM hs1' ux x).re +
        ↑((((1 + toZeroAtInftyCLM hs' u x)⁻¹ - 1) * toZeroAtInftyCLM hs1' ux x).re) : ℂ) =
      ↑(((1 + toZeroAtInftyCLM hs' u x)⁻¹ * toZeroAtInftyCLM hs1' ux x).re) := by
    have halg : toZeroAtInftyCLM hs1' ux x +
        ((1 + toZeroAtInftyCLM hs' u x)⁻¹ - 1) * toZeroAtInftyCLM hs1' ux x =
        (1 + toZeroAtInftyCLM hs' u x)⁻¹ * toZeroAtInftyCLM hs1' ux x := by ring
    rw [← Complex.ofReal_add, ← Complex.add_re, halg]
  rw [hprod, Complex.inv_def, Complex.mul_re]
  simp only [Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.one_re, Complex.add_im,
    Complex.one_im, zero_add]
  dsimp only [zr, zi, dr, di]
  push_cast
  field_simp [hnsq_ne]
  ring

end ColeHopfInverse

end BesselPotentialSpace
