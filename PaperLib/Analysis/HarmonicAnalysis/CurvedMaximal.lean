module

public import PaperLib.MeasureTheory.Function.LorentzSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.Integral.MaximalFunction

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Curved Maximal Operators Along Power Curves

One-dimensional curved averages and curved bilinear maximal operators along spatially varying
power curves $t \mapsto a(x) p(t)$, where $p \colon \mathbb{R} \to \mathbb{R}$ is an admissible
power map of exponent $\alpha > 0$ (agreeing with $t^\alpha$ on $(0, \infty)$ and with either
$-\lvert t \rvert^\alpha$ or $\lvert t \rvert^\alpha$ on $(-\infty, 0)$, encompassing odd/even
real powers and integer monomials $t^n$).

## Main declarations

* Admissible power maps: `MeasureTheory.oddRpow`, `MeasureTheory.evenRpow`,
  `MeasureTheory.IsAdmissiblePower`, `MeasureTheory.oddRpow_isAdmissiblePower`,
  `MeasureTheory.evenRpow_isAdmissiblePower`, `MeasureTheory.pow_isAdmissiblePower`,
  `MeasureTheory.IsAdmissiblePower.measurable`, and witnesses
  `MeasureTheory.exists_isAdmissiblePower`, `MeasureTheory.not_isAdmissiblePower_zero`,
  `MeasureTheory.exists_not_isAdmissiblePower`.
* Curved maximal averages: `MeasureTheory.ae_enorm_le_maximalFunction_volume`,
  `MeasureTheory.setLIntegral_Ioo_comp_add_mul_rpow_le`,
  `MeasureTheory.setLIntegral_ball_comp_admissible_le`,
  `MeasureTheory.ae_iSup_setLIntegral_ball_comp_admissible_le`,
  `MeasureTheory.ae_setLIntegral_ball_comp_admissible_le`,
  `MeasureTheory.ofReal_curvedAverage_le_maximalFunction`,
  `MeasureTheory.curvedAverage_le_maximalFunction_toReal`.
* Curved bilinear maximal operator & uniform bounds: `MeasureTheory.curvedBilinearMaximalENN`,
  `MeasureTheory.curvedBilinearMaximal`, `MeasureTheory.curvedBilinearMaximalENN_eq_iSup_rat`,
  `MeasureTheory.curvedBilinearMaximalENN_congr_ae`,
  `MeasureTheory.aemeasurable_curvedBilinearMaximalENN`,
  `MeasureTheory.ae_curvedBilinearMaximalENN_le_mul_maximalFunction`,
  `MeasureTheory.eLpNorm_curvedBilinearMaximalENN_le`,
  `MeasureTheory.eLpNorm_curvedBilinearMaximal_le`,
  `MeasureTheory.eLorentzNorm_curvedBilinearMaximalENN_one_top_le`,
  `MeasureTheory.memLorentz_curvedBilinearMaximalENN_one_top`,
  `MeasureTheory.eLorentzNorm_curvedBilinearMaximal_one_top_le`.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Admissible power maps -/

section AdmissiblePower

/-- The **odd real power** of exponent `α : ℝ`: `t ^ α` for `t ≥ 0` and `-((-t) ^ α)` for `t < 0`.
-/
noncomputable def oddRpow (α t : ℝ) : ℝ := if 0 ≤ t then t ^ α else -((-t) ^ α)

/-- The **even real power** of exponent `α : ℝ`: `|t| ^ α`. -/
noncomputable def evenRpow (α t : ℝ) : ℝ := |t| ^ α

/-- Definitional unfolding of `MeasureTheory.oddRpow`. -/
theorem oddRpow_def (α t : ℝ) : oddRpow α t = if 0 ≤ t then t ^ α else -((-t) ^ α) := (rfl)

/-- Definitional unfolding of `MeasureTheory.evenRpow`. -/
theorem evenRpow_def (α t : ℝ) : evenRpow α t = |t| ^ α := (rfl)

@[simp, grind =] theorem oddRpow_of_nonneg (α : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    oddRpow α t = t ^ α := by simp [oddRpow_def, ht]

theorem oddRpow_of_pos (α : ℝ) {t : ℝ} (ht : 0 < t) : oddRpow α t = t ^ α :=
  oddRpow_of_nonneg α ht.le

@[simp, grind =] theorem oddRpow_of_neg (α : ℝ) {t : ℝ} (ht : t < 0) :
    oddRpow α t = -((-t) ^ α) := by simp [oddRpow_def, not_le.mpr ht]

@[grind =] theorem oddRpow_zero {α : ℝ} (hα : 0 < α) : oddRpow α 0 = 0 := by
  rw [oddRpow_of_nonneg α le_rfl, Real.zero_rpow hα.ne']

@[simp, grind =] theorem abs_oddRpow (α t : ℝ) : |oddRpow α t| = |t| ^ α := by
  by_cases ht : 0 ≤ t
  · rw [oddRpow_of_nonneg α ht, abs_of_nonneg (Real.rpow_nonneg ht α), abs_of_nonneg ht]
  · push Not at ht
    rw [oddRpow_of_neg α ht, abs_neg, abs_of_nonneg (Real.rpow_nonneg (neg_pos.mpr ht).le α),
      abs_of_neg ht]

@[simp, grind =] theorem evenRpow_of_nonneg (α : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    evenRpow α t = t ^ α := by rw [evenRpow_def, abs_of_nonneg ht]

@[simp, grind =] theorem evenRpow_of_neg (α : ℝ) {t : ℝ} (ht : t < 0) :
    evenRpow α t = (-t) ^ α := by rw [evenRpow_def, abs_of_neg ht]

@[grind =] theorem evenRpow_zero {α : ℝ} (hα : 0 < α) : evenRpow α 0 = 0 := by
  rw [evenRpow_of_nonneg α le_rfl, Real.zero_rpow hα.ne']

@[simp, grind =] theorem abs_evenRpow (α t : ℝ) : |evenRpow α t| = |t| ^ α := by
  rw [evenRpow_def, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) α)]

/-- A function `p : ℝ → ℝ` is an **admissible power map** of exponent `α : ℝ` if it agrees with
`t ↦ t ^ α` on `(0, ∞)` and agrees on `(-∞, 0)` with either the odd extension `t ↦ -((-t) ^ α)` or
the even extension `t ↦ (-t) ^ α`. -/
def IsAdmissiblePower (α : ℝ) (p : ℝ → ℝ) : Prop :=
  (∀ t > 0, p t = t ^ α) ∧ ((∀ t < 0, p t = -((-t) ^ α)) ∨ (∀ t < 0, p t = (-t) ^ α))

@[simp, grind =] theorem isAdmissiblePower_iff (α : ℝ) (p : ℝ → ℝ) : IsAdmissiblePower α p ↔
    (∀ t > 0, p t = t ^ α) ∧ ((∀ t < 0, p t = -((-t) ^ α)) ∨ (∀ t < 0, p t = (-t) ^ α)) := Iff.rfl

/-- `MeasureTheory.oddRpow α` is an admissible power map of exponent `α`. -/
theorem oddRpow_isAdmissiblePower (α : ℝ) : IsAdmissiblePower α (oddRpow α) :=
  ⟨fun _ ht ↦ oddRpow_of_pos α ht, Or.inl fun _ ht ↦ oddRpow_of_neg α ht⟩

/-- `MeasureTheory.evenRpow α` is an admissible power map of exponent `α`. -/
theorem evenRpow_isAdmissiblePower (α : ℝ) : IsAdmissiblePower α (evenRpow α) :=
  ⟨fun _ ht ↦ evenRpow_of_nonneg α ht.le, Or.inr fun _ ht ↦ evenRpow_of_neg α ht⟩

/-- Every natural-number monomial `t ↦ t ^ n` is an admissible power map of exponent `(n : ℝ)`. -/
theorem pow_isAdmissiblePower (n : ℕ) : IsAdmissiblePower (n : ℝ) (fun t ↦ t ^ n) :=
  ⟨fun t _ ↦ (Real.rpow_natCast t n).symm, (Nat.even_or_odd n).elim
    (fun hn ↦ Or.inr fun t _ ↦ by rw [Real.rpow_natCast, hn.neg_pow])
    (fun hn ↦ Or.inl fun t _ ↦ by rw [Real.rpow_natCast, hn.neg_pow, neg_neg])⟩

/-- Every admissible power map satisfies `|p t| = |t| ^ α` for all `t ≠ 0`. -/
theorem IsAdmissiblePower.abs_eq_rpow {α : ℝ} {p : ℝ → ℝ} (hp : IsAdmissiblePower α p)
    {t : ℝ} (ht : t ≠ 0) : |p t| = |t| ^ α := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · rcases hp.2 with hodd | heven
    · rw [hodd t hneg, abs_neg, abs_of_nonneg (Real.rpow_nonneg (neg_pos.mpr hneg).le α),
        abs_of_neg hneg]
    · rw [heven t hneg, abs_of_nonneg (Real.rpow_nonneg (neg_pos.mpr hneg).le α), abs_of_neg hneg]
  · rw [hp.1 t hpos, abs_of_nonneg (Real.rpow_nonneg hpos.le α), abs_of_pos hpos]

/-- Every admissible power map is Borel measurable (without requiring any continuity condition at
`0`). -/
@[fun_prop] theorem IsAdmissiblePower.measurable {α : ℝ} {p : ℝ → ℝ} (hp : IsAdmissiblePower α p) :
    Measurable p := by
  have hpiece : ∀ g : ℝ → ℝ, Measurable g → (∀ t < 0, p t = g t) → Measurable p := fun g hg h ↦ by
    have heq : p = fun t ↦ if 0 < t then t ^ α else if t < 0 then g t else p 0 := funext fun t ↦ by
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · simp [not_lt.mpr hlt.le, hlt, h t hlt]
      · simp
      · simp [hgt, hp.1 t hgt]
    rw [heq]; exact Measurable.ite measurableSet_Ioi (measurable_id.pow_const α)
      (Measurable.ite measurableSet_Iio hg measurable_const)
  exact hp.2.elim (hpiece _ (measurable_neg.pow_const α).neg)
    (hpiece _ (measurable_neg.pow_const α))

/-- Nontrivial positive witness: for every `α : ℝ`, there exists an admissible power map. -/
theorem exists_isAdmissiblePower (α : ℝ) : ∃ p : ℝ → ℝ, IsAdmissiblePower α p :=
  ⟨oddRpow α, oddRpow_isAdmissiblePower α⟩

/-- The identically zero function is never an admissible power map for any `α : ℝ`. -/
theorem not_isAdmissiblePower_zero (α : ℝ) : ¬ IsAdmissiblePower α (fun _ ↦ 0) := by
  rintro ⟨hpos, -⟩; have h1 := hpos 1 one_pos; norm_num at h1

/-- Nontrivial negative witness: for every `α : ℝ`, there exists a non-admissible function. -/
theorem exists_not_isAdmissiblePower (α : ℝ) : ∃ p : ℝ → ℝ, ¬ IsAdmissiblePower α p :=
  ⟨fun _ ↦ 0, not_isAdmissiblePower_zero α⟩

end AdmissiblePower

/-! ### Pointwise a.e. domination by the Hardy–Littlewood maximal function -/

section LebesgueDiff

/-- **Pointwise a.e. domination by the centered Hardy–Littlewood maximal function on `ℝ`**:
for any target space with an extended norm and any `h : ℝ → F` whose extended norm is
`volume`-a.e. measurable, `‖h x‖ₑ ≤ TauCeti.maximalFunction volume h x` for `volume`-almost every
`x : ℝ`. -/
theorem ae_enorm_le_maximalFunction_volume {F : Type*} [ENorm F] {h : ℝ → F}
    (hh : AEMeasurable (fun y ↦ ‖h y‖ₑ) volume) :
    ∀ᵐ x ∂volume, ‖h x‖ₑ ≤ TauCeti.maximalFunction volume h x := by
  have hN : ∀ N : ℕ, ∀ᵐ x ∂volume, min ‖h x‖ₑ (N : ℝ≥0∞) ≤ TauCeti.maximalFunction volume h x := by
    intro N
    let g : ℝ → ℝ := fun y ↦ (min ‖h y‖ₑ (N : ℝ≥0∞)).toReal
    have hg_loc : LocallyIntegrable g volume :=
      (memLp_top_of_bound (hh.min aemeasurable_const).ennreal_toReal.aestronglyMeasurable
        (N : ℝ) (.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg N) (by simp))).locallyIntegrable
        le_top
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hg_loc 1] with x hx
    have hδ : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        (.of_forall fun k ↦ div_pos one_pos (by positivity))
    have hlim_enn : Tendsto
        (fun k : ℕ ↦ ENNReal.ofReal (⨍ y in closedBall x ((1 : ℝ) / ((k : ℝ) + 1)), g y ∂volume))
        atTop (𝓝 (ENNReal.ofReal (g x))) :=
      (ENNReal.continuous_ofReal.tendsto (g x)).comp
        (hx (ι := ℕ) (fun _ ↦ x) (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) hδ
          (.of_forall fun k ↦ mem_closedBall_self (by
            rw [one_mul]; exact (div_pos one_pos (by positivity)).le)))
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (min_le_right _ _))]
    refine le_of_tendsto hlim_enn (.of_forall fun k ↦ ?_)
    set r : ℝ := (1 : ℝ) / ((k : ℝ) + 1)
    have hr : 0 < r := div_pos one_pos (by positivity)
    have hvol_ne_top : volume (closedBall x r) ≠ ∞ := measure_closedBall_lt_top.ne
    have hvol_pos : 0 < volume (closedBall x r) := by
      rw [Real.volume_closedBall]; exact ENNReal.ofReal_pos.mpr (by positivity)
    have havg_eq : ENNReal.ofReal (⨍ y in closedBall x r, g y ∂volume) =
        ⨍⁻ y in ball x r, ENNReal.ofReal (g y) ∂volume := by
      rw [setAverage_eq, smul_eq_mul, Measure.real,
        ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
        ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hvol_pos.ne' hvol_ne_top),
        ENNReal.ofReal_toReal hvol_ne_top, ofReal_integral_eq_lintegral_ofReal
          (hg_loc.integrableOn_isCompact (isCompact_closedBall x r))
          (.of_forall fun _ ↦ ENNReal.toReal_nonneg),
        setLAverage_eq, ← show volume (closedBall x r) = volume (ball x r) by
          rw [Real.volume_closedBall, Real.volume_ball],
        Measure.restrict_congr_set (show (closedBall x r : Set ℝ) =ᵐ[volume] ball x r by
          rw [Real.ball_eq_Ioo, Real.closedBall_eq_Icc]; exact Ioo_ae_eq_Icc.symm),
        ENNReal.div_eq_inv_mul]
    rw [havg_eq]
    exact (setLAverage_mono_ae _ (.of_forall fun _ ↦ (ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (min_le_right _ _))).le.trans
      (min_le_left _ _))).trans (TauCeti.setLAverage_le_maximalFunction volume h x hr)
  filter_upwards [ae_all_iff.mpr hN] with x hx
  rcases eq_or_ne ‖h x‖ₑ ∞ with htop | hfin
  · rw [htop, top_le_iff, eq_top_iff, ← ENNReal.iSup_natCast]
    exact iSup_le fun N ↦ by simpa [htop] using hx N
  · obtain ⟨N, hN⟩ := exists_nat_ge ‖h x‖ₑ.toReal
    have hleN : ‖h x‖ₑ ≤ (N : ℝ≥0∞) :=
      (ENNReal.ofReal_toReal hfin).symm.trans_le ((ENNReal.ofReal_le_ofReal hN).trans (by simp))
    simpa [min_eq_left hleN] using hx N

end LebesgueDiff

/-! ### Curved averages dominated by the Hardy–Littlewood maximal function -/

section CurvedAverage

/-- On `(0, s)`, the Lebesgue integral of `‖h (x + u)‖ₑ` is bounded by `2 * s * M h x`. -/
private lemma setLIntegral_Ioo_add_le_two_mul_maximalFunction {F : Type*} [ENorm F]
    (h : ℝ → F) (x : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫⁻ u in Ioo 0 s, ‖h (x + u)‖ₑ ∂volume ≤
      2 * ENNReal.ofReal s * TauCeti.maximalFunction volume h x := by
  have himg : (fun u : ℝ ↦ x + u) '' Ioo 0 s = Ioo x (x + s) := by
    ext y; simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨u, ⟨h1, h2⟩, hy⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨y - x, ⟨by linarith, by linarith⟩, by ring⟩⟩
  have hshift : ∫⁻ u in Ioo 0 s, ‖h (x + u)‖ₑ ∂volume = ∫⁻ y in Ioo x (x + s), ‖h y‖ₑ ∂volume := by
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun u _ ↦ ((hasDerivAt_id' u).const_add x).hasDerivWithinAt)
      (fun _ _ _ _ heq ↦ add_left_cancel heq)]; simp
  calc _ = ∫⁻ y in Ioo x (x + s), ‖h y‖ₑ ∂volume := hshift
    _ ≤ ∫⁻ y in ball x s, ‖h y‖ₑ ∂volume := lintegral_mono_set fun _ hy ↦ by
        rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hy.1], hy.2⟩
    _ ≤ volume (ball x s) * TauCeti.maximalFunction volume h x :=
        TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction hs measure_ball_lt_top.ne
    _ = 2 * ENNReal.ofReal s * TauCeti.maximalFunction volume h x := by
        rw [Real.volume_ball, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

/-- Change of variables `u = a * t ^ α` on `(0, R)` for `α > 0`, `a > 0`, `R > 0`. -/
private lemma setLIntegral_Ioo_comp_add_mul_rpow_eq {F : Type*} [ENorm F]
    {α a R : ℝ} (hα : 0 < α) (ha : 0 < a) (hR : 0 < R) (h : ℝ → F) (x : ℝ) :
    ∫⁻ t in Ioo 0 R, ‖h (x + a * t ^ α)‖ₑ ∂volume =
      ∫⁻ u in Ioo 0 (a * R ^ α),
        ENNReal.ofReal (u ^ (α⁻¹ - 1) / (α * a ^ α⁻¹)) * ‖h (x + u)‖ₑ ∂volume := by
  let L : ℝ := a * R ^ α; let φ : ℝ → ℝ := fun u ↦ (u / a) ^ α⁻¹
  have hφ_img : φ '' Ioo 0 L = Ioo 0 R := by
    ext t; simp only [mem_image, mem_Ioo, φ, L]; constructor
    · rintro ⟨u, ⟨hu0, huL⟩, rfl⟩
      refine ⟨Real.rpow_pos_of_pos (div_pos hu0 ha) _, ?_⟩
      have hpow := Real.rpow_lt_rpow (div_pos hu0 ha).le ((div_lt_iff₀ ha).mpr (by linarith))
        (inv_pos.mpr hα)
      rwa [← Real.rpow_mul hR.le, mul_inv_cancel₀ hα.ne', Real.rpow_one] at hpow
    · rintro ⟨ht0, htR⟩
      exact ⟨a * t ^ α, ⟨mul_pos ha (Real.rpow_pos_of_pos ht0 α),
        mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ht0.le htR hα) ha⟩, by
          rw [mul_div_cancel_left₀ _ ha.ne', ← Real.rpow_mul ht0.le, mul_inv_cancel₀ hα.ne',
            Real.rpow_one]⟩
  have hφ_inj : InjOn φ (Ioo 0 L) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    have hpow := congrArg (· ^ α) heq
    rw [← Real.rpow_mul (div_pos hu₁.1 ha).le, ← Real.rpow_mul (div_pos hu₂.1 ha).le,
      inv_mul_cancel₀ hα.ne', Real.rpow_one, Real.rpow_one] at hpow
    exact (div_left_inj₀ ha.ne').mp hpow
  have hφ_deriv : ∀ u ∈ Ioo 0 L,
      HasDerivWithinAt φ (u ^ (α⁻¹ - 1) / (α * a ^ α⁻¹)) (Ioo 0 L) u := fun u hu ↦ by
    have hd1 : HasDerivAt (fun z : ℝ ↦ z / a) a⁻¹ u := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id u).mul_const a⁻¹
    have hd2 := Real.hasDerivAt_rpow_const (p := α⁻¹) (Or.inl (div_pos hu.1 ha).ne')
    refine ((hd2.comp u hd1).congr_deriv ?_).hasDerivWithinAt
    rw [Real.div_rpow hu.1.le ha.le, Real.rpow_sub ha, Real.rpow_one]
    have ha_pow : a ^ α⁻¹ ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
    field_simp [hα.ne', ha.ne', ha_pow]
  rw [← hφ_img, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hφ_deriv hφ_inj]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hcomp : a * (φ u) ^ α = u := by
    dsimp [φ]; rw [← Real.rpow_mul (div_pos hu.1 ha).le, inv_mul_cancel₀ hα.ne', Real.rpow_one,
      mul_div_cancel₀ _ ha.ne']
  rw [abs_of_pos (div_pos (Real.rpow_pos_of_pos hu.1 _) (mul_pos hα (Real.rpow_pos_of_pos ha _))),
    hcomp]

/-- FTC representation of `u ^ (β - 1)` for `0 < β < 1` and `u ∈ (0, L)`. -/
private lemma ofReal_rpow_sub_one_eq_add_lintegral {β L u : ℝ} (hβ1 : β < 1) (hu : u ∈ Ioo 0 L) :
    ENNReal.ofReal (u ^ (β - 1)) =
      ENNReal.ofReal (L ^ (β - 1)) +
        ∫⁻ s in Ioo u L, ENNReal.ofReal ((1 - β) * s ^ (β - 2)) ∂volume := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hderiv : ∀ s ∈ uIcc u L,
      HasDerivAt (fun z : ℝ ↦ -(z ^ (β - 1))) ((1 - β) * s ^ (β - 2)) s := fun s hs ↦ by
    rw [uIcc_of_le hu.2.le] at hs
    convert (Real.hasDerivAt_rpow_const (p := β - 1) (Or.inl (hu.1.trans_le hs.1).ne')).neg using 1
    ring_nf
  have hcont : ContinuousOn (fun s : ℝ ↦ (1 - β) * s ^ (β - 2)) (uIcc u L) := by
    rw [uIcc_of_le hu.2.le]
    exact continuousOn_const.mul
      (continuousOn_id.rpow_const fun s hs ↦ Or.inl (hu.1.trans_le hs.1).ne')
  have hlint : ∫⁻ s in Ioo u L, ENNReal.ofReal ((1 - β) * s ^ (β - 2)) ∂volume =
      ENNReal.ofReal (u ^ (β - 1) - L ^ (β - 1)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hcont.intervalIntegrable.1
        ((ae_restrict_iff' measurableSet_Ioc).mpr
          (.of_forall fun s hs ↦ mul_nonneg h1β.le (Real.rpow_nonneg (hu.1.trans hs.1).le _))),
      ← intervalIntegral.integral_of_le hu.2.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    ring_nf
  rw [hlint, ← ENNReal.ofReal_add (Real.rpow_nonneg (hu.1.trans hu.2).le _)
    (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hu.1 hu.2.le (by linarith)))]
  ring_nf

/-- Tonelli estimate for `∫⁻ u in Ioo 0 L, ofReal (u ^ (β - 1)) * ‖h (x + u)‖ₑ` when `0 < β < 1`. -/
private lemma setLIntegral_Ioo_rpow_sub_one_mul_le {F : Type*} [ENorm F]
    {β L : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L)
    {h : ℝ → F} (hh : AEMeasurable (fun y ↦ ‖h y‖ₑ) volume) (x : ℝ) :
    ∫⁻ u in Ioo 0 L, ENNReal.ofReal (u ^ (β - 1)) * ‖h (x + u)‖ₑ ∂volume ≤
      ENNReal.ofReal (L ^ β / β) * (2 * TauCeti.maximalFunction volume h x) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hh_shift : AEMeasurable (fun u : ℝ ↦ ‖h (x + u)‖ₑ) (volume.restrict (Ioo 0 L)) :=
    (hh.comp_quasiMeasurePreserving
      (measurePreserving_add_left volume x).quasiMeasurePreserving).restrict
  have hg2_meas : Measurable (fun s : ℝ ↦ ENNReal.ofReal ((1 - β) * s ^ (β - 2))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const _))
  have hg1_meas : Measurable (fun s : ℝ ↦ ENNReal.ofReal ((1 - β) * s ^ (β - 1))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const _))
  have hsplit : ∫⁻ u in Ioo 0 L, ENNReal.ofReal (u ^ (β - 1)) * ‖h (x + u)‖ₑ ∂volume =
      ENNReal.ofReal (L ^ (β - 1)) * (∫⁻ u in Ioo 0 L, ‖h (x + u)‖ₑ ∂volume) +
        ∫⁻ u in Ioo 0 L,
          (∫⁻ s in Ioo u L, ENNReal.ofReal ((1 - β) * s ^ (β - 2)) ∂volume) *
            ‖h (x + u)‖ₑ ∂volume := by
    rw [setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        rw [ofReal_rpow_sub_one_eq_add_lintegral hβ1 hu, add_mul],
      lintegral_add_left' (hh_shift.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  let μL : Measure ℝ := volume.restrict (Ioo 0 L)
  let K : ℝ → ℝ → ℝ≥0∞ := fun u s ↦ ({p : ℝ × ℝ | p.1 < p.2}.indicator
    (fun p ↦ ENNReal.ofReal ((1 - β) * p.2 ^ (β - 2)) * ‖h (x + p.1)‖ₑ)) (u, s)
  have hK_meas : AEMeasurable (Function.uncurry K) (μL.prod μL) :=
    (((hg2_meas.comp measurable_snd).aemeasurable.mul
      (hh_shift.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).indicator
      (isOpen_lt continuous_fst continuous_snd).measurableSet)
  have hlhs : ∫⁻ u in Ioo 0 L,
      (∫⁻ s in Ioo u L, ENNReal.ofReal ((1 - β) * s ^ (β - 2)) ∂volume) * ‖h (x + u)‖ₑ ∂volume =
      ∫⁻ u, ∫⁻ s, K u s ∂μL ∂μL := setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
    rw [← lintegral_mul_const _ hg2_meas]; dsimp only [μL, K]
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ∈ Ioo 0 L
    · by_cases hus : u < s <;> simp [hs, hus, hs.2]
    · simp [hs, show s ∉ Ioo u L from fun h' ↦ hs ⟨hu.1.trans h'.1, h'.2⟩]
  have hrhs : ∫⁻ s, ∫⁻ u, K u s ∂μL ∂μL =
      ∫⁻ s in Ioo 0 L, ENNReal.ofReal ((1 - β) * s ^ (β - 2)) *
        (∫⁻ u in Ioo 0 s, ‖h (x + u)‖ₑ ∂volume) ∂volume :=
    setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; dsimp only [μL, K]
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ Ioo 0 L
      · by_cases hus : u < s <;> simp [hu, hus, hu.1]
      · simp [hu, show u ∉ Ioo 0 s from fun h' ↦ hu ⟨h'.1, h'.2.trans hs.2⟩]
  have hpow_int : ∫⁻ s in Ioo 0 L, ENNReal.ofReal ((1 - β) * s ^ (β - 1)) ∂volume =
      ENNReal.ofReal ((1 - β) * (L ^ β / β)) := by
    have hint : IntervalIntegrable (fun s : ℝ ↦ (1 - β) * s ^ (β - 1)) volume 0 L :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul (1 - β)
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hint.1 ((ae_restrict_iff' measurableSet_Ioc).mpr
        (.of_forall fun s hs ↦ mul_nonneg h1β.le (Real.rpow_nonneg hs.1.le _))),
      ← intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hβ0.ne', sub_zero]
  have htonelli_le : ∫⁻ s in Ioo 0 L, ENNReal.ofReal ((1 - β) * s ^ (β - 2)) *
        (∫⁻ u in Ioo 0 s, ‖h (x + u)‖ₑ ∂volume) ∂volume ≤
      ENNReal.ofReal ((1 - β) * (L ^ β / β)) * (2 * TauCeti.maximalFunction volume h x) :=
    calc _ ≤ ∫⁻ s in Ioo 0 L, ENNReal.ofReal ((1 - β) * s ^ (β - 2)) *
              (2 * ENNReal.ofReal s * TauCeti.maximalFunction volume h x) ∂volume :=
            setLIntegral_mono' measurableSet_Ioo fun s hs ↦
              mul_le_mul_right (setLIntegral_Ioo_add_le_two_mul_maximalFunction h x hs.1) _
      _ = ∫⁻ s in Ioo 0 L, ENNReal.ofReal ((1 - β) * s ^ (β - 1)) *
            (2 * TauCeti.maximalFunction volume h x) ∂volume :=
          setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
            have hs_pow : (1 - β) * s ^ (β - 2) * s = (1 - β) * s ^ (β - 1) := by
              rw [mul_assoc, ← Real.rpow_add_one hs.1.ne']; congr 2; ring
            rw [← mul_assoc, mul_comm (2 : ℝ≥0∞), ← mul_assoc,
              ← ENNReal.ofReal_mul (mul_nonneg h1β.le (Real.rpow_nonneg hs.1.le _)), hs_pow,
              mul_assoc]
      _ = ENNReal.ofReal ((1 - β) * (L ^ β / β)) * (2 * TauCeti.maximalFunction volume h x) := by
          rw [lintegral_mul_const _ hg1_meas, hpow_int]
  have hsum_coef : ENNReal.ofReal (L ^ (β - 1)) * ENNReal.ofReal L +
      ENNReal.ofReal ((1 - β) * (L ^ β / β)) = ENNReal.ofReal (L ^ β / β) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hL.le _), ← Real.rpow_add_one hL.ne',
      sub_add_cancel, ← ENNReal.ofReal_add (Real.rpow_nonneg hL.le _)
        (mul_nonneg h1β.le (div_nonneg (Real.rpow_nonneg hL.le _) hβ0.le))]
    congr 1; field_simp [hβ0.ne']; ring
  have hbd_le : ENNReal.ofReal (L ^ (β - 1)) * (∫⁻ u in Ioo 0 L, ‖h (x + u)‖ₑ ∂volume) ≤
      (ENNReal.ofReal (L ^ (β - 1)) * ENNReal.ofReal L) *
        (2 * TauCeti.maximalFunction volume h x) :=
    (mul_le_mul_right (setLIntegral_Ioo_add_le_two_mul_maximalFunction h x hL) _).trans_eq (by ring)
  rw [hsplit, hlhs, lintegral_lintegral_swap hK_meas, hrhs]
  exact (add_le_add hbd_le htonelli_le).trans_eq (by rw [← add_mul, hsum_coef])

/-- One-sided curved maximal bound for `a > 0`. -/
private lemma setLIntegral_Ioo_comp_add_mul_rpow_le_of_pos {F : Type*} [ENorm F]
    {α a R : ℝ} (hα : 0 < α) (ha : 0 < a) (hR : 0 < R)
    {h : ℝ → F} (hh : AEMeasurable (fun y ↦ ‖h y‖ₑ) volume) (x : ℝ) :
    (ENNReal.ofReal R)⁻¹ * ∫⁻ t in Ioo 0 R, ‖h (x + a * t ^ α)‖ₑ ∂volume ≤
      ENNReal.ofReal (2 * max 1 α⁻¹) * TauCeti.maximalFunction volume h x := by
  let L : ℝ := a * R ^ α
  have hL : 0 < L := mul_pos ha (Real.rpow_pos_of_pos hR α)
  have hL_pow : L ^ α⁻¹ = a ^ α⁻¹ * R := by
    rw [Real.mul_rpow ha.le (Real.rpow_pos_of_pos hR α).le, ← Real.rpow_mul hR.le,
      mul_inv_cancel₀ hα.ne', Real.rpow_one]
  have hconst_pos : 0 < α * a ^ α⁻¹ * R := mul_pos (mul_pos hα (Real.rpow_pos_of_pos ha _)) hR
  have hsub : (ENNReal.ofReal R)⁻¹ * ∫⁻ t in Ioo 0 R, ‖h (x + a * t ^ α)‖ₑ ∂volume =
      (ENNReal.ofReal (α * a ^ α⁻¹ * R))⁻¹ *
        ∫⁻ u in Ioo 0 L, ENNReal.ofReal (u ^ (α⁻¹ - 1)) * ‖h (x + u)‖ₑ ∂volume := by
    rw [setLIntegral_Ioo_comp_add_mul_rpow_eq hα ha hR h x,
      ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hR).ne'),
      ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hconst_pos).ne')]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [← mul_assoc, ← mul_assoc]; congr 1
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (Real.rpow_nonneg hu.1.le _),
      ENNReal.ofReal_inv_of_pos (mul_pos hα (Real.rpow_pos_of_pos ha _)),
      ENNReal.ofReal_mul (mul_pos hα (Real.rpow_pos_of_pos ha _)).le,
      ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (mul_pos hα (Real.rpow_pos_of_pos ha _))).ne')
        (Or.inl ENNReal.ofReal_ne_top)]
    ring
  rw [hsub]
  rcases le_or_gt α 1 with hα1 | hα1
  · have hexp : 0 ≤ α⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hα).mpr hα1)
    have hL_rel : L ^ (α⁻¹ - 1) * L = a ^ α⁻¹ * R := by
      rw [Real.rpow_sub hL, Real.rpow_one, div_mul_cancel₀ _ hL.ne', hL_pow]
    have hmono : ∫⁻ u in Ioo 0 L, ENNReal.ofReal (u ^ (α⁻¹ - 1)) * ‖h (x + u)‖ₑ ∂volume ≤
        ENNReal.ofReal (L ^ (α⁻¹ - 1)) * ∫⁻ u in Ioo 0 L, ‖h (x + u)‖ₑ ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_mono' measurableSet_Ioo fun u hu ↦
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hu.1.le hu.2.le hexp)) _
    have hcoef : (ENNReal.ofReal (α * a ^ α⁻¹ * R))⁻¹ *
        (ENNReal.ofReal (L ^ (α⁻¹ - 1)) * (2 * ENNReal.ofReal L)) = ENNReal.ofReal (2 * α⁻¹) := by
      rw [← ENNReal.ofReal_ofNat 2, mul_left_comm (ENNReal.ofReal (L ^ (α⁻¹ - 1))),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hL.le _), hL_rel,
        ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_inv_of_pos hconst_pos,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hconst_pos.le)]
      congr 1; have ha_pow : a ^ α⁻¹ ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
      field_simp [hα.ne', ha_pow, hR.ne']
    calc _ ≤ (ENNReal.ofReal (α * a ^ α⁻¹ * R))⁻¹ * (ENNReal.ofReal (L ^ (α⁻¹ - 1)) *
              (2 * ENNReal.ofReal L * TauCeti.maximalFunction volume h x)) :=
            mul_le_mul_right (hmono.trans (mul_le_mul_right
              (setLIntegral_Ioo_add_le_two_mul_maximalFunction h x hL) _)) _
      _ = ENNReal.ofReal (2 * α⁻¹) * TauCeti.maximalFunction volume h x := by rw [← hcoef]; ring
      _ ≤ ENNReal.ofReal (2 * max 1 α⁻¹) * TauCeti.maximalFunction volume h x := by
            gcongr; exact le_max_right 1 α⁻¹
  · have hLβ : L ^ α⁻¹ / α⁻¹ = α * a ^ α⁻¹ * R := by rw [div_inv_eq_mul, hL_pow]; ring
    calc _ ≤ (ENNReal.ofReal (α * a ^ α⁻¹ * R))⁻¹ *
              (ENNReal.ofReal (L ^ α⁻¹ / α⁻¹) * (2 * TauCeti.maximalFunction volume h x)) :=
            mul_le_mul_right (setLIntegral_Ioo_rpow_sub_one_mul_le (inv_pos.mpr hα)
              (inv_lt_one_of_one_lt₀ hα1) hL hh x) _
      _ = 2 * TauCeti.maximalFunction volume h x := by
            rw [hLβ, ← mul_assoc,
              ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hconst_pos).ne' ENNReal.ofReal_ne_top,
              one_mul]
      _ ≤ ENNReal.ofReal (2 * max 1 α⁻¹) * TauCeti.maximalFunction volume h x := by
            refine mul_le_mul_left ?_ _
            rw [← ENNReal.ofReal_ofNat 2]
            exact ENNReal.ofReal_le_ofReal (by linarith [le_max_left 1 α⁻¹])

/-- Reflecting a function around `x` preserves `TauCeti.maximalFunction volume · x`. -/
private lemma maximalFunction_reflect_eq {F : Type*} [ENorm F] (h : ℝ → F) (x : ℝ) :
    TauCeti.maximalFunction volume (fun y ↦ h (2 * x - y)) x =
      TauCeti.maximalFunction volume h x := by
  have hball : ∀ r : ℝ, (fun y : ℝ ↦ 2 * x - y) ⁻¹' ball x r = ball x r := fun r ↦ by
    ext y; simp only [mem_preimage, mem_ball, Real.dist_eq,
      show 2 * x - y - x = -(y - x) by ring, abs_neg]
  simp only [TauCeti.maximalFunction_def]
  refine iSup_congr fun r ↦ iSup_congr fun _ ↦ by
    rw [setLAverage_eq, setLAverage_eq]; congr 1
    simpa only [hball r] using
      (volume.measurePreserving_sub_left (2 * x)).setLIntegral_comp_preimage_emb
        (MeasurableEquiv.subLeft (2 * x)).measurableEmbedding (fun y ↦ ‖h y‖ₑ) (ball x r)

/-- **One-sided curved maximal bound (pointwise everywhere for `a ≠ 0`)**:
for `α > 0`, `a ≠ 0`, `R > 0`, and any `h : ℝ → F` with `AEMeasurable (‖h ·‖ₑ) volume`,
`(ENNReal.ofReal R)⁻¹ * ∫⁻ t in Ioo 0 R, ‖h (x + a * t ^ α)‖ₑ ≤
  ENNReal.ofReal (2 * max 1 α⁻¹) * TauCeti.maximalFunction volume h x`
holds at every `x : ℝ` with constant `2 * max 1 α⁻¹` independent of `a` and `R`. -/
theorem setLIntegral_Ioo_comp_add_mul_rpow_le {F : Type*} [ENorm F]
    {α a R : ℝ} (hα : 0 < α) (ha : a ≠ 0) (hR : 0 < R)
    {h : ℝ → F} (hh : AEMeasurable (fun y ↦ ‖h y‖ₑ) volume) (x : ℝ) :
    (ENNReal.ofReal R)⁻¹ * ∫⁻ t in Ioo 0 R, ‖h (x + a * t ^ α)‖ₑ ∂volume ≤
      ENNReal.ofReal (2 * max 1 α⁻¹) * TauCeti.maximalFunction volume h x := by
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · rw [setLIntegral_congr_fun measurableSet_Ioo
        (g := fun t ↦ ‖h (2 * x - (x + (-a) * t ^ α))‖ₑ) fun _ _ ↦ by congr 2; ring,
      ← maximalFunction_reflect_eq h x]
    exact setLIntegral_Ioo_comp_add_mul_rpow_le_of_pos hα (neg_pos.mpr ha_neg) hR
      (hh.comp_quasiMeasurePreserving
        (volume.measurePreserving_sub_left (2 * x)).quasiMeasurePreserving) x
  · exact setLIntegral_Ioo_comp_add_mul_rpow_le_of_pos hα ha_pos hR hh x

/-- **Two-sided curved maximal bound (pointwise everywhere for `a ≠ 0`)**:
for `α > 0`, `a ≠ 0`, `R > 0`, any admissible power map `p` of exponent `α`, and any `h : ℝ → F`
with `AEMeasurable (‖h ·‖ₑ) volume`,
`(ENNReal.ofReal (2 * R))⁻¹ * ∫⁻ t in ball 0 R, ‖h (x + a * p t)‖ₑ ≤
  ENNReal.ofReal (2 * max 1 α⁻¹) * TauCeti.maximalFunction volume h x`
holds at every `x : ℝ`. -/
theorem setLIntegral_ball_comp_admissible_le {F : Type*} [ENorm F]
    {α a R : ℝ} (hα : 0 < α) (ha : a ≠ 0) (hR : 0 < R) {p : ℝ → ℝ} (hp : IsAdmissiblePower α p)
    {h : ℝ → F} (hh : AEMeasurable (fun y ↦ ‖h y‖ₑ) volume) (x : ℝ) :
    (ENNReal.ofReal (2 * R))⁻¹ * ∫⁻ t in ball 0 R, ‖h (x + a * p t)‖ₑ ∂volume ≤
      ENNReal.ofReal (2 * max 1 α⁻¹) * TauCeti.maximalFunction volume h x := by
  have hball_ae : (ball (0 : ℝ) R : Set ℝ) =ᵐ[volume] Ioo (-R) 0 ∪ Ioo 0 R := by
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]
    have hdiff : (Ioo (-R) R : Set ℝ) \ (Ioo (-R) 0 ∪ Ioo 0 R) = {0} := by
      ext t; simp only [Set.mem_sdiff, mem_Ioo, mem_union, mem_singleton_iff]; constructor
      · rintro ⟨⟨h1, h2⟩, hnot⟩; rcases lt_trichotomy t 0 with hlt | rfl | hgt
        · exact (hnot (Or.inl ⟨h1, hlt⟩)).elim
        · rfl
        · exact (hnot (Or.inr ⟨hgt, h2⟩)).elim
      · rintro rfl; exact ⟨⟨neg_lt_zero.mpr hR, hR⟩, by simp⟩
    have hsub : Ioo (-R) 0 ∪ Ioo 0 R ⊆ Ioo (-R) R := by
      rintro t (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
    exact ae_eq_set.mpr ⟨by rw [hdiff]; simp, by simp [sdiff_eq_empty.mpr hsub]⟩
  have hdisj : Disjoint (Ioo (-R) 0) (Ioo 0 R) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2.le h2.1
  have hsplit : ∫⁻ t in ball 0 R, ‖h (x + a * p t)‖ₑ ∂volume =
      (∫⁻ t in Ioo (-R) 0, ‖h (x + a * p t)‖ₑ ∂volume) +
        (∫⁻ t in Ioo 0 R, ‖h (x + a * p t)‖ₑ ∂volume) := by
    rw [Measure.restrict_congr_set hball_ae, lintegral_union measurableSet_Ioo hdisj]
  have hpos_int : (ENNReal.ofReal R)⁻¹ * ∫⁻ t in Ioo 0 R, ‖h (x + a * p t)‖ₑ ∂volume ≤
      ENNReal.ofReal (2 * max 1 α⁻¹) * TauCeti.maximalFunction volume h x := by
    rw [setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [hp.1 t ht.1]]
    exact setLIntegral_Ioo_comp_add_mul_rpow_le hα ha hR hh x
  have hneg_int : (ENNReal.ofReal R)⁻¹ * ∫⁻ t in Ioo (-R) 0, ‖h (x + a * p t)‖ₑ ∂volume ≤
      ENNReal.ofReal (2 * max 1 α⁻¹) * TauCeti.maximalFunction volume h x := by
    have himg : Neg.neg ⁻¹' Ioo (-R) 0 = Ioo 0 R := by
      ext u; simp only [mem_preimage, mem_Ioo]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hchange : ∫⁻ t in Ioo (-R) 0, ‖h (x + a * p t)‖ₑ ∂volume =
        ∫⁻ u in Ioo 0 R, ‖h (x + a * p (-u))‖ₑ ∂volume := by
      simpa only [himg] using ((Measure.measurePreserving_neg volume).setLIntegral_comp_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t ↦ ‖h (x + a * p t)‖ₑ) (Ioo (-R) 0)).symm
    rw [hchange]
    rcases hp.2 with hodd | heven
    · rw [setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        rw [hodd (-u) (neg_lt_zero.mpr hu.1), neg_neg, show a * -(u ^ α) = (-a) * u ^ α by ring]]
      exact setLIntegral_Ioo_comp_add_mul_rpow_le hα (neg_ne_zero.mpr ha) hR hh x
    · rw [setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        rw [heven (-u) (neg_lt_zero.mpr hu.1), neg_neg]]
      exact setLIntegral_Ioo_comp_add_mul_rpow_le hα ha hR hh x
  have h2R : (ENNReal.ofReal (2 * R))⁻¹ = (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal R)⁻¹ := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]
  rw [hsplit, h2R, mul_assoc, mul_add]
  calc _ ≤ (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (2 * max 1 α⁻¹) * TauCeti.maximalFunction volume h x +
          ENNReal.ofReal (2 * max 1 α⁻¹) * TauCeti.maximalFunction volume h x) := by gcongr
    _ = ENNReal.ofReal (2 * max 1 α⁻¹) * TauCeti.maximalFunction volume h x := by
        rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
          one_mul]

/-- **Supremal curved maximal bound for arbitrary `a : ℝ → ℝ` (almost everywhere)**:
for `α > 0`, any admissible power map `p` of exponent `α`, any `a : ℝ → ℝ` (allowing `a x = 0`),
and any `h : ℝ → F` with `AEMeasurable (‖h ·‖ₑ) volume`, the supremum over `R > 0` of the curved
averages is bounded by `2 * max 1 α⁻¹ * M h x` for `volume`-almost every `x : ℝ`. -/
theorem ae_iSup_setLIntegral_ball_comp_admissible_le {F : Type*} [ENorm F]
    {α : ℝ} (hα : 0 < α) {p : ℝ → ℝ} (hp : IsAdmissiblePower α p)
    (a : ℝ → ℝ) {h : ℝ → F} (hh : AEMeasurable (fun y ↦ ‖h y‖ₑ) volume) :
    ∀ᵐ x ∂volume, (⨆ R > (0 : ℝ), (ENNReal.ofReal (2 * R))⁻¹ *
        ∫⁻ t in ball 0 R, ‖h (x + a x * p t)‖ₑ ∂volume) ≤
      ENNReal.ofReal (2 * max 1 α⁻¹) * TauCeti.maximalFunction volume h x := by
  filter_upwards [ae_enorm_le_maximalFunction_volume hh] with x hx
  refine iSup₂_le fun R hR ↦ ?_
  by_cases hax : a x = 0
  · simp only [hax, zero_mul, add_zero, setLIntegral_const, Real.volume_ball]
    rw [mul_left_comm, mul_comm (ENNReal.ofReal (2 * R))⁻¹,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
      mul_one]
    exact hx.trans (le_mul_of_one_le_left' (by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [le_max_left 1 α⁻¹])))
  · exact setLIntegral_ball_comp_admissible_le hα hax hR hp hh x

/-- **Two-sided curved maximal bound at fixed radius `R > 0` for arbitrary `a : ℝ → ℝ` (a.e.)**. -/
theorem ae_setLIntegral_ball_comp_admissible_le {F : Type*} [ENorm F]
    {α R : ℝ} (hα : 0 < α) (hR : 0 < R) {p : ℝ → ℝ} (hp : IsAdmissiblePower α p)
    (a : ℝ → ℝ) {h : ℝ → F} (hh : AEMeasurable (fun y ↦ ‖h y‖ₑ) volume) :
    ∀ᵐ x ∂volume, (ENNReal.ofReal (2 * R))⁻¹ *
        ∫⁻ t in ball 0 R, ‖h (x + a x * p t)‖ₑ ∂volume ≤
      ENNReal.ofReal (2 * max 1 α⁻¹) * TauCeti.maximalFunction volume h x :=
  (ae_iSup_setLIntegral_ball_comp_admissible_le hα hp a hh).mono fun _ hx ↦
    (le_iSup₂_of_le R hR le_rfl).trans hx

/-- Convert a symmetric Bochner interval integral of a nonnegative map to a ball `lintegral`. -/
private lemma ofReal_intervalIntegral_le_setLIntegral_ball {R : ℝ} (hR : 0 < R)
    {φ : ℝ → ℝ} (hφ : ∀ t, 0 ≤ φ t) :
    ENNReal.ofReal (∫ t in (-R)..R, φ t) ≤ ∫⁻ t in ball 0 R, ENNReal.ofReal (φ t) ∂volume := by
  have hball_Ioc : (Ioc (-R) R : Set ℝ) =ᵐ[volume] ball 0 R := by
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]; exact Ioo_ae_eq_Ioc.symm
  rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R), Measure.restrict_congr_set hball_Ioc]
  by_cases hint : IntegrableOn φ (ball 0 R) volume
  · rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall hφ)]
  · rw [integral_undef hint, ENNReal.ofReal_zero]; exact bot_le

/-- **Bochner interval-integral form of the curved maximal bound (`ℝ≥0∞`-valued)**. -/
theorem ofReal_curvedAverage_le_maximalFunction {F : Type*} [SeminormedAddCommGroup F]
    {α a R : ℝ} (hα : 0 < α) (ha : a ≠ 0) (hR : 0 < R) {p : ℝ → ℝ} (hp : IsAdmissiblePower α p)
    {h : ℝ → F} (hh : AEMeasurable (fun y ↦ ‖h y‖ₑ) volume) (x : ℝ) :
    ENNReal.ofReal ((2 * R)⁻¹ * ∫ t in (-R)..R, ‖h (x + a * p t)‖) ≤
      ENNReal.ofReal (2 * max 1 α⁻¹) * TauCeti.maximalFunction volume h x := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
  exact (mul_le_mul_right ((ofReal_intervalIntegral_le_setLIntegral_ball hR
    fun _ ↦ norm_nonneg _).trans_eq (setLIntegral_congr_fun measurableSet_ball
      fun _ _ ↦ ofReal_norm _)) _).trans (setLIntegral_ball_comp_admissible_le hα ha hR hp hh x)

/-- **Real-valued Bochner curved maximal bound** under `TauCeti.maximalFunction volume h x ≠ ∞`. -/
theorem curvedAverage_le_maximalFunction_toReal {F : Type*} [SeminormedAddCommGroup F]
    {α a R : ℝ} (hα : 0 < α) (ha : a ≠ 0) (hR : 0 < R) {p : ℝ → ℝ} (hp : IsAdmissiblePower α p)
    {h : ℝ → F} (hh : AEMeasurable (fun y ↦ ‖h y‖ₑ) volume) {x : ℝ}
    (hM : TauCeti.maximalFunction volume h x ≠ ∞) :
    (2 * R)⁻¹ * ∫ t in (-R)..R, ‖h (x + a * p t)‖ ≤
      (2 * max 1 α⁻¹) * (TauCeti.maximalFunction volume h x).toReal := by
  have hC : 0 ≤ 2 * max 1 α⁻¹ := by linarith [le_max_left 1 α⁻¹]
  have hbound := ofReal_curvedAverage_le_maximalFunction hα ha hR hp hh x
  rw [← ENNReal.ofReal_toReal hM, ← ENNReal.ofReal_mul hC] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC ENNReal.toReal_nonneg)).mp hbound

end CurvedAverage

/-! ### Curved bilinear maximal operators -/

section CurvedBilinearMaximal

/-- The extended-real **curved bilinear maximal operator** associated with a curve map `p : ℝ → ℝ`
and coefficient function `a : ℝ → ℝ`:
`curvedBilinearMaximalENN p a f g x =
  ⨆ r > 0, (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ t in ball 0 r, ‖f (x - t)‖ₑ * ‖g (x + a x * p t)‖ₑ`.
-/
noncomputable def curvedBilinearMaximalENN {F G : Type*} [ENorm F] [ENorm G]
    (p a : ℝ → ℝ) (f : ℝ → F) (g : ℝ → G) (x : ℝ) : ℝ≥0∞ :=
  ⨆ r > (0 : ℝ), (ENNReal.ofReal (2 * r))⁻¹ *
    ∫⁻ t in ball 0 r, ‖f (x - t)‖ₑ * ‖g (x + a x * p t)‖ₑ ∂volume

/-- The real-valued **curved bilinear maximal operator**, `ENNReal.toReal` projection of
`MeasureTheory.curvedBilinearMaximalENN`. -/
noncomputable def curvedBilinearMaximal {F G : Type*} [ENorm F] [ENorm G]
    (p a : ℝ → ℝ) (f : ℝ → F) (g : ℝ → G) (x : ℝ) : ℝ :=
  (curvedBilinearMaximalENN p a f g x).toReal

/-- Definitional unfolding of `MeasureTheory.curvedBilinearMaximalENN`. -/
theorem curvedBilinearMaximalENN_def {F G : Type*} [ENorm F] [ENorm G]
    (p a : ℝ → ℝ) (f : ℝ → F) (g : ℝ → G) (x : ℝ) :
    curvedBilinearMaximalENN p a f g x = ⨆ r > (0 : ℝ), (ENNReal.ofReal (2 * r))⁻¹ *
      ∫⁻ t in ball 0 r, ‖f (x - t)‖ₑ * ‖g (x + a x * p t)‖ₑ ∂volume := (rfl)

/-- Definitional unfolding of `MeasureTheory.curvedBilinearMaximal`. -/
theorem curvedBilinearMaximal_def {F G : Type*} [ENorm F] [ENorm G]
    (p a : ℝ → ℝ) (f : ℝ → F) (g : ℝ → G) (x : ℝ) :
    curvedBilinearMaximal p a f g x = (curvedBilinearMaximalENN p a f g x).toReal := (rfl)

theorem curvedBilinearMaximal_nonneg {F G : Type*} [ENorm F] [ENorm G] (p a : ℝ → ℝ) (f : ℝ → F)
    (g : ℝ → G) (x : ℝ) : 0 ≤ curvedBilinearMaximal p a f g x := ENNReal.toReal_nonneg

/-- Introduction rule for `MeasureTheory.curvedBilinearMaximalENN`. -/
theorem setLIntegral_ball_le_curvedBilinearMaximalENN {F G : Type*} [ENorm F] [ENorm G]
    (p a : ℝ → ℝ) (f : ℝ → F) (g : ℝ → G) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ t in ball 0 r, ‖f (x - t)‖ₑ * ‖g (x + a x * p t)‖ₑ ∂volume ≤
      curvedBilinearMaximalENN p a f g x := le_iSup₂_of_le r hr le_rfl

/-- Elimination rule for `MeasureTheory.curvedBilinearMaximalENN`. -/
theorem curvedBilinearMaximalENN_le {F G : Type*} [ENorm F] [ENorm G] {p a : ℝ → ℝ} {f : ℝ → F}
    {g : ℝ → G} {x : ℝ} {c : ℝ≥0∞} (h : ∀ r > (0 : ℝ), (ENNReal.ofReal (2 * r))⁻¹ *
      ∫⁻ t in ball 0 r, ‖f (x - t)‖ₑ * ‖g (x + a x * p t)‖ₑ ∂volume ≤ c) :
    curvedBilinearMaximalENN p a f g x ≤ c := iSup₂_le h

@[simp, grind =] theorem curvedBilinearMaximalENN_zero_left {F G : Type*} [TopologicalSpace F]
    [ESeminormedAddMonoid F] [ENorm G] (p a : ℝ → ℝ) (g : ℝ → G) (x : ℝ) :
    curvedBilinearMaximalENN p a (0 : ℝ → F) g x = 0 := by simp [curvedBilinearMaximalENN_def]

@[simp, grind =] theorem curvedBilinearMaximalENN_zero_right {F G : Type*} [ENorm F]
    [TopologicalSpace G] [ESeminormedAddMonoid G] (p a : ℝ → ℝ) (f : ℝ → F) (x : ℝ) :
    curvedBilinearMaximalENN p a f (0 : ℝ → G) x = 0 := by simp [curvedBilinearMaximalENN_def]

@[simp, grind =] theorem curvedBilinearMaximalENN_const_smul_left {𝕜 F G : Type*} [NNNorm 𝕜]
    [SMul 𝕜 F] [ENorm F] [ENormSMulClass 𝕜 F] [ENorm G] (p a : ℝ → ℝ) (c : 𝕜) (f : ℝ → F)
    (g : ℝ → G) (x : ℝ) :
    curvedBilinearMaximalENN p a (c • f) g x = ‖c‖ₑ * curvedBilinearMaximalENN p a f g x := by
  simp only [curvedBilinearMaximalENN_def, Pi.smul_apply, eNorm_smul, ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ iSup_congr fun _ ↦ ?_
  simp_rw [mul_assoc, lintegral_const_mul' _ _ eNorm_ne_top]; ring

@[simp, grind =] theorem curvedBilinearMaximalENN_const_smul_right {𝕜 F G : Type*} [NNNorm 𝕜]
    [ENorm F] [SMul 𝕜 G] [ENorm G] [ENormSMulClass 𝕜 G] (p a : ℝ → ℝ) (f : ℝ → F) (c : 𝕜)
    (g : ℝ → G) (x : ℝ) :
    curvedBilinearMaximalENN p a f (c • g) x = ‖c‖ₑ * curvedBilinearMaximalENN p a f g x := by
  simp only [curvedBilinearMaximalENN_def, Pi.smul_apply, eNorm_smul, ENNReal.mul_iSup]
  refine iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  rw [setLIntegral_congr_fun measurableSet_ball (g := fun t ↦ ‖c‖ₑ *
      (‖f (x - t)‖ₑ * ‖g (x + a x * p t)‖ₑ)) fun _ _ ↦ by ring,
    lintegral_const_mul' _ _ eNorm_ne_top]; ring

/-- **Bochner comparison**: for real-valued `f, g : ℝ → ℝ` and any `r > 0`,
`ENNReal.ofReal ((2 * r)⁻¹ * ∫ t in (-r)..r, |f (x - t) * g (x + a x * p t)|) ≤
  curvedBilinearMaximalENN p a f g x`. -/
theorem ofReal_intervalIntegral_abs_mul_le_curvedBilinearMaximalENN
    (p a f g : ℝ → ℝ) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal ((2 * r)⁻¹ * ∫ t in (-r)..r, |f (x - t) * g (x + a x * p t)|) ≤
      curvedBilinearMaximalENN p a f g x := by
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity)),
    ENNReal.ofReal_inv_of_pos (by positivity)]
  refine (mul_le_mul_right ((ofReal_intervalIntegral_le_setLIntegral_ball hr
    fun _ ↦ abs_nonneg _).trans_eq (setLIntegral_congr_fun measurableSet_ball
      fun _ _ ↦ by rw [← Real.norm_eq_abs, ofReal_norm, eNorm_mul])) _).trans
    (setLIntegral_ball_le_curvedBilinearMaximalENN p a f g x hr)

/-- **Rational-radius reduction**: the supremum over all `r > 0` in
`MeasureTheory.curvedBilinearMaximalENN` equals the countable supremum over positive rationals. -/
theorem curvedBilinearMaximalENN_eq_iSup_rat {F G : Type*} [ENorm F] [ENorm G]
    (p a : ℝ → ℝ) (f : ℝ → F) (g : ℝ → G) (x : ℝ) :
    curvedBilinearMaximalENN p a f g x =
      ⨆ q : {q : ℚ // 0 < q}, (ENNReal.ofReal (2 * (q : ℝ)))⁻¹ *
        ∫⁻ t in ball 0 (q : ℝ), ‖f (x - t)‖ₑ * ‖g (x + a x * p t)‖ₑ ∂volume := by
  refine le_antisymm ?_ (iSup_le fun q ↦
    setLIntegral_ball_le_curvedBilinearMaximalENN p a f g x (by exact_mod_cast q.2))
  refine curvedBilinearMaximalENN_le fun r hr ↦ ?_
  set I : ℝ≥0∞ := ∫⁻ t in ball 0 r, ‖f (x - t)‖ₑ * ‖g (x + a x * p t)‖ₑ ∂volume
  rcases eq_or_ne I ∞ with htop | hfin
  · obtain ⟨q, hrq, -⟩ := exists_rat_btwn (lt_add_one r)
    have hIq : ∫⁻ t in ball 0 (q : ℝ), ‖f (x - t)‖ₑ * ‖g (x + a x * p t)‖ₑ ∂volume = ∞ :=
      top_unique (htop ▸ lintegral_mono_set (ball_subset_ball hrq.le))
    refine le_trans le_top (le_iSup_of_le ⟨q, by exact_mod_cast hr.trans hrq⟩ ?_)
    rw [hIq, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)]
  · have hex : ∀ n : ℕ, ∃ q : {q : ℚ // 0 < q}, r < (q : ℝ) ∧ (q : ℝ) < r + 1 / ((n : ℝ) + 1) :=
      fun n ↦ by
        obtain ⟨q, h1, h2⟩ := exists_rat_btwn (lt_add_of_pos_right r (div_pos one_pos
          (by positivity : (0 : ℝ) < (n : ℝ) + 1)))
        exact ⟨⟨q, by exact_mod_cast hr.trans h1⟩, h1, h2⟩
    choose q hq_gt hq_lt using hex
    have hq_tend : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 r) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        (fun n ↦ (hq_gt n).le) (fun n ↦ (hq_lt n).le)
    have hinv_tend : Tendsto (fun n : ℕ ↦ (ENNReal.ofReal (2 * (q n : ℝ)))⁻¹ * I) atTop
        (𝓝 ((ENNReal.ofReal (2 * r))⁻¹ * I)) := by
      have hreal : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 * (q n : ℝ))⁻¹ * I) atTop
          (𝓝 (ENNReal.ofReal (2 * r)⁻¹ * I)) := ENNReal.Tendsto.mul_const
        ((ENNReal.continuous_ofReal.tendsto _).comp
          ((tendsto_const_nhds.mul hq_tend).inv₀ (by positivity))) (Or.inr hfin)
      simpa only [ENNReal.ofReal_inv_of_pos (mul_pos two_pos hr),
        ENNReal.ofReal_inv_of_pos (mul_pos two_pos (hr.trans (hq_gt _)))] using hreal
    refine le_of_tendsto hinv_tend (.of_forall fun n ↦ le_trans
      (mul_le_mul_right (lintegral_mono_set (ball_subset_ball (hq_gt n).le)) _)
      (le_iSup (fun q : {q : ℚ // 0 < q} ↦ (ENNReal.ofReal (2 * (q : ℝ)))⁻¹ *
        ∫⁻ t in ball 0 (q : ℝ), ‖f (x - t)‖ₑ * ‖g (x + a x * p t)‖ₑ ∂volume) (q n)))

/-- Null-preimage preservation along admissible power curves. -/
private lemma ae_curved_preimage_not_mem_of_null {α : ℝ} (hα : 0 < α) {p : ℝ → ℝ}
    (hp : IsAdmissiblePower α p) (a : ℝ → ℝ) {S : Set ℝ} (hS : volume S = 0) :
    ∀ᵐ x ∂volume, ∀ᵐ t ∂volume, x + a x * p t ∉ S := by
  obtain ⟨E, hSE, hE_meas, hE_vol⟩ := exists_measurable_superset_of_null hS
  let ind : ℝ → ℝ≥0∞ := E.indicator fun _ ↦ (1 : ℝ≥0∞)
  have hind_meas : AEMeasurable (fun y ↦ ‖ind y‖ₑ) volume :=
    (measurable_const.indicator hE_meas).aemeasurable
  have hMind : ∀ x : ℝ, TauCeti.maximalFunction volume ind x = 0 := fun x ↦
    le_antisymm (TauCeti.maximalFunction_le fun r _ ↦ by
      have h1 : ∫⁻ y in ball x r, ‖ind y‖ₑ ∂volume ≤ 0 := by
        simpa only [eNorm_eq_self] using (setLIntegral_le_lintegral (μ := volume) (ball x r)
          ind).trans_eq (by rw [lintegral_indicator hE_meas, setLIntegral_const, hE_vol, mul_zero])
      rw [setLAverage_eq, le_antisymm h1 bot_le, ENNReal.zero_div]) bot_le
  filter_upwards [show ∀ᵐ x ∂volume, x ∉ E from by rw [ae_iff]; simpa using hE_vol] with x hx
  by_cases hax : a x = 0
  · exact .of_forall fun _ ↦ by simpa [hax] using fun hmem ↦ hx (hSE hmem)
  · have hball_ae : ∀ n : ℕ,
        ∀ᵐ t ∂volume.restrict (ball 0 ((n : ℝ) + 1)), x + a x * p t ∉ E := fun n ↦ by
      have hle := setLIntegral_ball_comp_admissible_le hα hax (by positivity : (0 : ℝ) < n + 1)
        hp hind_meas x
      rw [hMind x, mul_zero, le_zero_iff, mul_eq_zero] at hle
      have hint0 : ∫⁻ t in ball 0 ((n : ℝ) + 1), ind (x + a x * p t) ∂volume = 0 := by
        simpa only [eNorm_eq_self] using hle.resolve_left
          (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      exact ((lintegral_eq_zero_iff ((measurable_const.indicator hE_meas).comp
        (measurable_const.add (measurable_const.mul hp.measurable)))).mp hint0).mono
        fun _ ht hmem ↦ by simp [hmem] at ht
    have hall : ∀ᵐ t ∂volume, x + a x * p t ∉ E := by
      rw [← Measure.restrict_univ (μ := volume), ← iUnion_ball_nat_succ (0 : ℝ),
        ae_restrict_iUnion_iff]
      exact hball_ae
    exact hall.mono fun _ ht hmem ↦ ht (hSE hmem)

/-- **Almost-everywhere congruence for `MeasureTheory.curvedBilinearMaximalENN`**. -/
theorem curvedBilinearMaximalENN_congr_ae {F G F' G' : Type*} [ENorm F] [ENorm G]
    [ENorm F'] [ENorm G'] {α : ℝ} (hα : 0 < α) {p : ℝ → ℝ} (hp : IsAdmissiblePower α p)
    (a : ℝ → ℝ) {f : ℝ → F} {g : ℝ → G} {f' : ℝ → F'} {g' : ℝ → G'}
    (hf : ∀ᵐ y ∂volume, ‖f y‖ₑ = ‖f' y‖ₑ) (hg : ∀ᵐ y ∂volume, ‖g y‖ₑ = ‖g' y‖ₑ) :
    curvedBilinearMaximalENN p a f g =ᵐ[volume] curvedBilinearMaximalENN p a f' g' := by
  filter_upwards [ae_curved_preimage_not_mem_of_null hα hp a (ae_iff.mp hg)] with x hx
  simp only [curvedBilinearMaximalENN_def]
  refine iSup_congr fun _ ↦ iSup_congr fun _ ↦ congrArg _ (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae
    ((volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hf),
    ae_restrict_of_ae hx] with _ hft hgt
  rw [hft, not_not.mp hgt]

/-- **Almost-everywhere monotonicity for `MeasureTheory.curvedBilinearMaximalENN`**. -/
theorem curvedBilinearMaximalENN_mono_ae {F G F' G' : Type*} [ENorm F] [ENorm G]
    [ENorm F'] [ENorm G'] {α : ℝ} (hα : 0 < α) {p : ℝ → ℝ} (hp : IsAdmissiblePower α p)
    (a : ℝ → ℝ) {f : ℝ → F} {g : ℝ → G} {f' : ℝ → F'} {g' : ℝ → G'}
    (hf : ∀ᵐ y ∂volume, ‖f y‖ₑ ≤ ‖f' y‖ₑ) (hg : ∀ᵐ y ∂volume, ‖g y‖ₑ ≤ ‖g' y‖ₑ) :
    ∀ᵐ x ∂volume, curvedBilinearMaximalENN p a f g x ≤ curvedBilinearMaximalENN p a f' g' x := by
  filter_upwards [ae_curved_preimage_not_mem_of_null hα hp a (ae_iff.mp hg)] with x hx
  refine curvedBilinearMaximalENN_le fun r hr ↦
    le_trans (mul_le_mul_right (lintegral_mono_ae ?_) _)
      (setLIntegral_ball_le_curvedBilinearMaximalENN p a f' g' x hr)
  filter_upwards [ae_restrict_of_ae
    ((volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hf),
    ae_restrict_of_ae hx] with _ hft hgt
  exact mul_le_mul' hft (not_not.mp hgt)

/-- **Measurability of `MeasureTheory.curvedBilinearMaximalENN`** for measurable `a` and
`AEMeasurable` norms of `f` and `g`. -/
theorem aemeasurable_curvedBilinearMaximalENN {F G : Type*} [ENorm F] [ENorm G]
    {α : ℝ} (hα : 0 < α) {p : ℝ → ℝ} (hp : IsAdmissiblePower α p)
    {a : ℝ → ℝ} (ha : Measurable a) {f : ℝ → F} {g : ℝ → G}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) volume) (hg : AEMeasurable (fun y ↦ ‖g y‖ₑ) volume) :
    AEMeasurable (curvedBilinearMaximalENN p a f g) volume := by
  let F₀ : ℝ → ℝ≥0∞ := hf.mk (fun y ↦ ‖f y‖ₑ)
  let G₀ : ℝ → ℝ≥0∞ := hg.mk (fun y ↦ ‖g y‖ₑ)
  have hmeas_rat : Measurable (curvedBilinearMaximalENN p a F₀ G₀) := by
    rw [show curvedBilinearMaximalENN p a F₀ G₀ = fun x ↦
        ⨆ q : {q : ℚ // 0 < q}, (ENNReal.ofReal (2 * (q : ℝ)))⁻¹ *
          ∫⁻ t in ball 0 (q : ℝ), F₀ (x - t) * G₀ (x + a x * p t) ∂volume from
      funext fun x ↦ by
        simpa only [eNorm_eq_self] using curvedBilinearMaximalENN_eq_iSup_rat p a F₀ G₀ x]
    exact Measurable.iSup fun _ ↦ measurable_const.mul
      (((hf.measurable_mk.comp (measurable_fst.sub measurable_snd)).mul
        (hg.measurable_mk.comp (measurable_fst.add ((ha.comp measurable_fst).mul
          (hp.measurable.comp measurable_snd))))).lintegral_prod_right')
  exact hmeas_rat.aemeasurable.congr (curvedBilinearMaximalENN_congr_ae hα hp a
    (hf.ae_eq_mk.symm.mono fun _ h ↦ by simpa only [eNorm_eq_self] using h)
    (hg.ae_eq_mk.symm.mono fun _ h ↦ by simpa only [eNorm_eq_self] using h))

/-- Centered ball average of `‖f (x - ·)‖ₑ` is bounded by `TauCeti.maximalFunction volume f x`. -/
private lemma setLIntegral_ball_sub_le_maximalFunction {F : Type*} [ENorm F]
    (f : ℝ → F) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ t in ball 0 r, ‖f (x - t)‖ₑ ∂volume ≤
      TauCeti.maximalFunction volume f x := by
  have himg : (fun t : ℝ ↦ x - t) ⁻¹' ball x r = ball 0 r := by ext t; simp
  have hchange := (volume.measurePreserving_sub_left x).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.subLeft x).measurableEmbedding (fun y ↦ ‖f y‖ₑ) (ball x r)
  rw [himg] at hchange
  rw [hchange, ← Real.volume_ball x r, ← ENNReal.div_eq_inv_mul, ← setLAverage_eq]
  exact TauCeti.setLAverage_le_maximalFunction volume f x hr

/-- **Pointwise a.e. Hölder–maximal domination**: for any Hölder conjugate pair `s, s' > 1`,
`curvedBilinearMaximalENN p a f g x` is controlled almost everywhere by
`(2 * max 1 α⁻¹) ^ (1 / s') * (M (‖f‖ₑ ^ s) x) ^ (1 / s) * (M (‖g‖ₑ ^ s') x) ^ (1 / s')`. -/
theorem ae_curvedBilinearMaximalENN_le_mul_maximalFunction {F G : Type*} [ENorm F] [ENorm G]
    {α s s' : ℝ} (hα : 0 < α) (hs : s.HolderConjugate s')
    {p : ℝ → ℝ} (hp : IsAdmissiblePower α p) (a : ℝ → ℝ)
    {f : ℝ → F} {g : ℝ → G}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) volume) (hg : AEMeasurable (fun y ↦ ‖g y‖ₑ) volume) :
    ∀ᵐ x ∂volume, curvedBilinearMaximalENN p a f g x ≤
      ENNReal.ofReal (2 * max 1 α⁻¹) ^ (1 / s') *
        TauCeti.maximalFunction volume (fun y ↦ ‖f y‖ₑ ^ s) x ^ (1 / s) *
        TauCeti.maximalFunction volume (fun y ↦ ‖g y‖ₑ ^ s') x ^ (1 / s') := by
  have hg_pow_meas : AEMeasurable (fun y ↦ ‖‖g y‖ₑ ^ s'‖ₑ) volume := by
    simpa only [eNorm_eq_self] using hg.pow_const s'
  filter_upwards [ae_iSup_setLIntegral_ball_comp_admissible_le hα hp a hg_pow_meas,
    ae_curved_preimage_not_mem_of_null hα hp a (ae_iff.mp hg.ae_eq_mk)] with x hx_max hx_meas
  refine curvedBilinearMaximalENN_le fun r hr ↦ ?_
  have hf_t : AEMeasurable (fun t : ℝ ↦ ‖f (x - t)‖ₑ) (volume.restrict (ball 0 r)) :=
    (hf.comp_quasiMeasurePreserving
      (volume.measurePreserving_sub_left x).quasiMeasurePreserving).restrict
  have hg_t : AEMeasurable (fun t : ℝ ↦ ‖g (x + a x * p t)‖ₑ) (volume.restrict (ball 0 r)) :=
    (hg.measurable_mk.comp (measurable_const.add
      (measurable_const.mul hp.measurable))).aemeasurable.restrict.congr
      ((ae_restrict_of_ae hx_meas).mono fun _ ht ↦ (not_not.mp ht).symm)
  have hs0 : 0 ≤ 1 / s := one_div_nonneg.mpr hs.pos.le
  have hs'0 : 0 ≤ 1 / s' := one_div_nonneg.mpr hs.symm.pos.le
  have h2r_split : (ENNReal.ofReal (2 * r))⁻¹ =
      ((ENNReal.ofReal (2 * r))⁻¹) ^ (1 / s) * ((ENNReal.ofReal (2 * r))⁻¹) ^ (1 / s') := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ hs0 hs'0, one_div, one_div, hs.inv_add_inv_eq_one,
      ENNReal.rpow_one]
  have hf_ball : (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ t in ball 0 r, ‖f (x - t)‖ₑ ^ s ∂volume ≤
      TauCeti.maximalFunction volume (fun y ↦ ‖f y‖ₑ ^ s) x := by
    simpa only [eNorm_eq_self] using
      setLIntegral_ball_sub_le_maximalFunction (fun y ↦ ‖f y‖ₑ ^ s) x hr
  have hg_ball : (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ t in ball 0 r, ‖g (x + a x * p t)‖ₑ ^ s' ∂volume ≤
      ENNReal.ofReal (2 * max 1 α⁻¹) * TauCeti.maximalFunction volume (fun y ↦ ‖g y‖ₑ ^ s') x := by
    simpa only [eNorm_eq_self] using (le_iSup₂_of_le r hr le_rfl).trans hx_max
  calc _ ≤ (ENNReal.ofReal (2 * r))⁻¹ *
        ((∫⁻ t in ball 0 r, ‖f (x - t)‖ₑ ^ s ∂volume) ^ (1 / s) *
          (∫⁻ t in ball 0 r, ‖g (x + a x * p t)‖ₑ ^ s' ∂volume) ^ (1 / s')) :=
        mul_le_mul_right (ENNReal.lintegral_mul_le_Lp_mul_Lq _ hs hf_t hg_t) _
    _ = ((ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ t in ball 0 r, ‖f (x - t)‖ₑ ^ s ∂volume) ^ (1 / s) *
        ((ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ t in ball 0 r, ‖g (x + a x * p t)‖ₑ ^ s' ∂volume) ^
          (1 / s') := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs0, ENNReal.mul_rpow_of_nonneg _ _ hs'0]
        conv_lhs => rw [h2r_split]
        ring
    _ ≤ TauCeti.maximalFunction volume (fun y ↦ ‖f y‖ₑ ^ s) x ^ (1 / s) *
        (ENNReal.ofReal (2 * max 1 α⁻¹) *
          TauCeti.maximalFunction volume (fun y ↦ ‖g y‖ₑ ^ s') x) ^ (1 / s') :=
        mul_le_mul' (ENNReal.rpow_le_rpow hf_ball hs0) (ENNReal.rpow_le_rpow hg_ball hs'0)
    _ = ENNReal.ofReal (2 * max 1 α⁻¹) ^ (1 / s') *
        TauCeti.maximalFunction volume (fun y ↦ ‖f y‖ₑ ^ s) x ^ (1 / s) *
        TauCeti.maximalFunction volume (fun y ↦ ‖g y‖ₑ ^ s') x ^ (1 / s') := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs'0]; ring

/-- Pointwise a.e. domination pulling out `eLpNormEssSup f volume`. -/
private lemma ae_curvedBilinearMaximalENN_le_essSup_left {F G : Type*} [ENorm F] [ENorm G]
    {α : ℝ} (hα : 0 < α) {p : ℝ → ℝ} (hp : IsAdmissiblePower α p) (a : ℝ → ℝ)
    (f : ℝ → F) {g : ℝ → G} (hg : AEMeasurable (fun y ↦ ‖g y‖ₑ) volume) :
    ∀ᵐ x ∂volume, curvedBilinearMaximalENN p a f g x ≤
      ENNReal.ofReal (2 * max 1 α⁻¹) * eLpNormEssSup f volume *
        TauCeti.maximalFunction volume g x := by
  have hf_ae : ∀ᵐ y ∂volume, ‖f y‖ₑ ≤ eLpNormEssSup f volume := by
    rw [eLpNormEssSup_eq_essSup_eNorm]; exact ae_le_essSup
  rcases eq_or_ne (eLpNormEssSup f volume) ∞ with htop | hfin
  · by_cases hzero : ∃ x₀, TauCeti.maximalFunction volume g x₀ = 0
    · obtain ⟨x₀, hx₀⟩ := hzero
      exact (curvedBilinearMaximalENN_congr_ae hα hp a (f' := f) (g' := (0 : ℝ → ℝ≥0∞))
        (.of_forall fun _ ↦ rfl) ((TauCeti.ae_enorm_eq_zero_of_maximalFunction_eq_zero hg hx₀).mono
          fun _ hy ↦ by simpa using hy)).mono fun _ hx ↦ by
            rw [hx, curvedBilinearMaximalENN_zero_right]; exact bot_le
    · push Not at hzero; exact .of_forall fun x ↦ by
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by linarith [le_max_left 1 α⁻¹])).ne',
          ENNReal.top_mul (hzero x)]; exact le_top
  · filter_upwards [ae_iSup_setLIntegral_ball_comp_admissible_le hα hp a hg] with x hx
    refine curvedBilinearMaximalENN_le fun r hr ↦ ?_
    have hf_shift := ae_restrict_of_ae (s := ball 0 r)
      ((volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hf_ae)
    calc _ ≤ (ENNReal.ofReal (2 * r))⁻¹ *
          ∫⁻ t in ball 0 r, eLpNormEssSup f volume * ‖g (x + a x * p t)‖ₑ ∂volume :=
          mul_le_mul_right (lintegral_mono_ae (hf_shift.mono fun _ ht ↦ mul_le_mul_left ht _)) _
      _ = eLpNormEssSup f volume *
          ((ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ t in ball 0 r, ‖g (x + a x * p t)‖ₑ ∂volume) := by
          rw [lintegral_const_mul' _ _ hfin]; ring
      _ ≤ eLpNormEssSup f volume *
          (ENNReal.ofReal (2 * max 1 α⁻¹) * TauCeti.maximalFunction volume g x) :=
          mul_le_mul_right ((le_iSup₂_of_le r hr le_rfl).trans hx) _
      _ = _ := by ring

/-- Pointwise a.e. domination pulling out `eLpNormEssSup g volume`. -/
private lemma ae_curvedBilinearMaximalENN_le_essSup_right {F G : Type*} [ENorm F] [ENorm G]
    {α : ℝ} (hα : 0 < α) {p : ℝ → ℝ} (hp : IsAdmissiblePower α p) (a : ℝ → ℝ)
    {f : ℝ → F} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) volume) (g : ℝ → G) :
    ∀ᵐ x ∂volume, curvedBilinearMaximalENN p a f g x ≤
      eLpNormEssSup g volume * TauCeti.maximalFunction volume f x := by
  have hg_ae : ∀ᵐ y ∂volume, ‖g y‖ₑ ≤ eLpNormEssSup g volume := by
    rw [eLpNormEssSup_eq_essSup_eNorm]; exact ae_le_essSup
  rcases eq_or_ne (eLpNormEssSup g volume) ∞ with htop | hfin
  · by_cases hzero : ∃ x₀, TauCeti.maximalFunction volume f x₀ = 0
    · obtain ⟨x₀, hx₀⟩ := hzero
      exact (curvedBilinearMaximalENN_congr_ae hα hp a (f' := (0 : ℝ → ℝ≥0∞)) (g' := g)
        ((TauCeti.ae_enorm_eq_zero_of_maximalFunction_eq_zero hf hx₀).mono
          fun _ hy ↦ by simpa using hy) (.of_forall fun _ ↦ rfl)).mono fun _ hx ↦ by
            rw [hx, curvedBilinearMaximalENN_zero_left]; exact bot_le
    · push Not at hzero
      exact .of_forall fun x ↦ by rw [htop, ENNReal.top_mul (hzero x)]; exact le_top
  · filter_upwards [ae_curved_preimage_not_mem_of_null hα hp a (ae_iff.mp hg_ae)] with x hx
    refine curvedBilinearMaximalENN_le fun r hr ↦ ?_
    calc _ ≤ (ENNReal.ofReal (2 * r))⁻¹ *
          ∫⁻ t in ball 0 r, ‖f (x - t)‖ₑ * eLpNormEssSup g volume ∂volume :=
          mul_le_mul_right (lintegral_mono_ae
            ((ae_restrict_of_ae hx).mono fun _ ht ↦ mul_le_mul_right (not_not.mp ht) _)) _
      _ = eLpNormEssSup g volume *
          ((ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ t in ball 0 r, ‖f (x - t)‖ₑ ∂volume) := by
          rw [lintegral_mul_const' _ _ hfin]; ring
      _ ≤ eLpNormEssSup g volume * TauCeti.maximalFunction volume f x :=
          mul_le_mul_right (setLIntegral_ball_sub_le_maximalFunction f x hr) _

/-- Pointwise a.e. `L^∞ × L^∞ → L^∞` domination. -/
private lemma ae_curvedBilinearMaximalENN_le_essSup_mul {F G : Type*} [ENorm F] [ENorm G]
    {α : ℝ} (hα : 0 < α) {p : ℝ → ℝ} (hp : IsAdmissiblePower α p) (a : ℝ → ℝ)
    {f : ℝ → F} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) volume) (g : ℝ → G) :
    ∀ᵐ x ∂volume, curvedBilinearMaximalENN p a f g x ≤
      eLpNormEssSup f volume * eLpNormEssSup g volume :=
  (ae_curvedBilinearMaximalENN_le_essSup_right hα hp a hf g).mono fun x hx ↦
    hx.trans ((mul_le_mul_right (TauCeti.maximalFunction_le_eLpNormEssSup volume f x) _).trans_eq
      (mul_comm _ _))

end CurvedBilinearMaximal

/-! ### Strong-type and weak-type `L^p` bounds -/

section Boundedness

/-- Pull out a constant `c : ℝ≥0∞` from `eLpNorm (fun x ↦ c * φ x) q volume` for `0 < q < ∞`. -/
private lemma eLpNorm_const_mul_ennreal_le {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) (c : ℝ≥0∞)
    {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq_top : q ≠ ∞) :
    eLpNorm (fun x ↦ c * φ x) q volume ≤ c * eLpNorm φ q volume := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top (hφ.const_mul c).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hφ.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hqr.le]
  rw [lintegral_const_mul _ (hφ.pow_const _), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hqr.ne', ENNReal.rpow_one]

/-- Helper for maximal-function `L^{P/s}` estimate on `(M (‖h‖ₑ ^ s)) ^ (R / s)`. -/
private lemma lintegral_rpow_maximalFunction_rpow_le {H : Type*} [ENorm H]
    {h : ℝ → H} (hh : AEMeasurable (fun y ↦ ‖h y‖ₑ) volume) {P R s : ℝ}
    (hR0 : 0 < R) (hs0 : 0 < s) (hPs : 1 < P / s) :
    ∫⁻ x, (TauCeti.maximalFunction volume (fun y ↦ ‖h y‖ₑ ^ s) x ^ (R / s)) ^ (P / R) ∂volume ≤
      TauCeti.maximalFunctionConst (Module.finrank ℝ ℝ) (P / s) * ∫⁻ x, ‖h x‖ₑ ^ P ∂volume := by
  simp_rw [← ENNReal.rpow_mul, show R / s * (P / R) = P / s by field_simp [hR0.ne', hs0.ne']]
  simpa only [eNorm_eq_self, ← ENNReal.rpow_mul, mul_div_cancel₀ _ hs0.ne'] using
    TauCeti.lintegral_rpow_maximalFunction_le volume (f := fun y ↦ ‖h y‖ₑ ^ s)
      (by simpa only [eNorm_eq_self] using hh.pow_const s) hPs

/-- Strong-type `L^{p₁} × L^{p₂} → L^r` bound for finite exponents `1 < p₁, p₂ < ∞`, `1 < r`. -/
private lemma eLpNorm_curvedBilinearMaximalENN_le_finite {F G : Type*}
    [TopologicalSpace F] [ContinuousENorm F] [TopologicalSpace G] [ContinuousENorm G]
    {α : ℝ} (hα : 0 < α) {p : ℝ → ℝ} (hp : IsAdmissiblePower α p)
    {p₁ p₂ r : ℝ≥0∞} (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (hr : 1 < r)
    (hp₁_top : p₁ ≠ ∞) (hp₂_top : p₂ ≠ ∞) (hsum : p₁⁻¹ + p₂⁻¹ = r⁻¹) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ (a : ℝ → ℝ) (f : ℝ → F) (g : ℝ → G),
        Measurable a → AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
          eLpNorm (curvedBilinearMaximalENN p a f g) r volume ≤
            C * eLpNorm f p₁ volume * eLpNorm g p₂ volume := by
  have hp₁0 : p₁ ≠ 0 := (zero_lt_one.trans hp₁).ne'
  have hp₂0 : p₂ ≠ 0 := (zero_lt_one.trans hp₂).ne'
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr).ne'
  have hr_top : r ≠ ∞ := fun htop ↦ by
    rw [htop, ENNReal.inv_top, add_eq_zero] at hsum; exact (ENNReal.inv_ne_zero.mpr hp₁_top) hsum.1
  set P : ℝ := p₁.toReal; set Q : ℝ := p₂.toReal; set R : ℝ := r.toReal
  have hP1 : 1 < P := by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp₁_top).mpr hp₁
  have hQ1 : 1 < Q := by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp₂_top).mpr hp₂
  have hR1 : 1 < R := by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hr_top).mpr hr
  have hP0 : 0 < P := zero_lt_one.trans hP1
  have hQ0 : 0 < Q := zero_lt_one.trans hQ1
  have hR0 : 0 < R := zero_lt_one.trans hR1
  have hsum_real : P⁻¹ + Q⁻¹ = R⁻¹ := by
    have h := congrArg ENNReal.toReal hsum
    rwa [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp₁0) (ENNReal.inv_ne_top.mpr hp₂0),
      ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv] at h
  set u : ℝ := (P⁻¹ + (1 - Q⁻¹)) / 2
  have hu_gt : P⁻¹ < u := by dsimp [u]; linarith [inv_lt_one_of_one_lt₀ hR1]
  have hu_lt : u < 1 - Q⁻¹ := by dsimp [u]; linarith [inv_lt_one_of_one_lt₀ hR1]
  set s : ℝ := u⁻¹; set s' : ℝ := (1 - u)⁻¹
  have hs : s.HolderConjugate s' := Real.holderConjugate_iff.mpr
    ⟨(one_lt_inv₀ ((inv_pos.mpr hP0).trans hu_gt)).mpr
      (hu_lt.trans (by linarith [inv_pos.mpr hQ0])), by simp [s, s']⟩
  have hPs : 1 < P / s := (one_lt_div hs.pos).mpr
    ((inv_strictAnti₀ (inv_pos.mpr hP0) hu_gt).trans_eq (inv_inv P))
  have hQs' : 1 < Q / s' := (one_lt_div hs.symm.pos).mpr
    ((inv_strictAnti₀ (inv_pos.mpr hQ0) (by linarith : Q⁻¹ < 1 - u)).trans_eq (inv_inv Q))
  have hPR_conj : (P / R).HolderConjugate (Q / R) := Real.holderConjugate_iff.mpr
    ⟨(one_lt_div hR0).mpr ((inv_lt_inv₀ hP0 hR0).mp (by linarith [inv_pos.mpr hQ0])), by
      calc (P / R)⁻¹ + (Q / R)⁻¹ = R * (P⁻¹ + Q⁻¹) := by field_simp [hP0.ne', hQ0.ne', hR0.ne']
        _ = 1 := by rw [hsum_real, mul_inv_cancel₀ hR0.ne']⟩
  let cM : ℝ → ℝ≥0∞ := TauCeti.maximalFunctionConst (Module.finrank ℝ ℝ)
  let C : ℝ≥0∞ :=
    ENNReal.ofReal (2 * max 1 α⁻¹) ^ (1 / s') * cM (P / s) ^ (1 / P) * cM (Q / s') ^ (1 / Q)
  refine ⟨C, ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
      (one_div_nonneg.mpr hs.symm.pos.le) ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (TauCeti.maximalFunctionConst_ne_top _ _)))
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (TauCeti.maximalFunctionConst_ne_top _ _)),
    fun a f g ha hf hg ↦ ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top
      (aemeasurable_curvedBilinearMaximalENN hα hp ha hf.eNorm hg.eNorm).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₁0 hp₁_top hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₂0 hp₂_top hg]
  simp only [eNorm_eq_self]
  have hstep1 : ∫⁻ x, curvedBilinearMaximalENN p a f g x ^ R ∂volume ≤
      (ENNReal.ofReal (2 * max 1 α⁻¹) ^ (1 / s')) ^ R *
        ∫⁻ x, TauCeti.maximalFunction volume (fun y ↦ ‖f y‖ₑ ^ s) x ^ (R / s) *
          TauCeti.maximalFunction volume (fun y ↦ ‖g y‖ₑ ^ s') x ^ (R / s') ∂volume := by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hR0.le
      (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hs.symm.pos.le) ENNReal.ofReal_ne_top))]
    refine lintegral_mono_ae
      ((ae_curvedBilinearMaximalENN_le_mul_maximalFunction hα hs hp a hf.eNorm hg.eNorm).mono
        fun _ hx ↦ (ENNReal.rpow_le_rpow hx hR0.le).trans_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hR0.le, ENNReal.mul_rpow_of_nonneg _ _ hR0.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_eq_div, one_div_mul_eq_div, mul_assoc]
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure ℝ) hPR_conj
    ((TauCeti.measurable_maximalFunction (volume : Measure ℝ)
      (fun y ↦ ‖f y‖ₑ ^ s)).pow_const (R / s)).aemeasurable
    ((TauCeti.measurable_maximalFunction (volume : Measure ℝ)
      (fun y ↦ ‖g y‖ₑ ^ s')).pow_const (R / s')).aemeasurable
  have hstep2 := hstep1.trans (mul_le_mul_right (hholder.trans (mul_le_mul'
    (ENNReal.rpow_le_rpow (lintegral_rpow_maximalFunction_rpow_le hf.eNorm hR0 hs.pos hPs)
      (by positivity))
    (ENNReal.rpow_le_rpow (lintegral_rpow_maximalFunction_rpow_le hg.eNorm hR0 hs.symm.pos hQs')
      (by positivity)))) _)
  calc (∫⁻ x, curvedBilinearMaximalENN p a f g x ^ R ∂volume) ^ (1 / R)
      ≤ _ := ENNReal.rpow_le_rpow hstep2 (by positivity)
    _ = ENNReal.ofReal (2 * max 1 α⁻¹) ^ (1 / s') *
        ((cM (P / s) * ∫⁻ x, ‖f x‖ₑ ^ P ∂volume) ^ (1 / P) *
          (cM (Q / s') * ∫⁻ x, ‖g x‖ₑ ^ Q ∂volume) ^ (1 / Q)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hR0.ne', ENNReal.rpow_one,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          show 1 / (P / R) * (1 / R) = 1 / P by field_simp [hP0.ne', hR0.ne'],
          show 1 / (Q / R) * (1 / R) = 1 / Q by field_simp [hQ0.ne', hR0.ne']]
    _ = C * (∫⁻ x, ‖f x‖ₑ ^ P ∂volume) ^ (1 / P) * (∫⁻ x, ‖g x‖ₑ ^ Q ∂volume) ^ (1 / Q) := by
        dsimp only [C]
        rw [ENNReal.mul_rpow_of_nonneg (cM (P / s)) _ (by positivity),
          ENNReal.mul_rpow_of_nonneg (cM (Q / s')) _ (by positivity)]
        ring

/-- **Strong-type boundedness of `MeasureTheory.curvedBilinearMaximalENN` with uniform constants**:
for `α > 0`, any admissible power map `p` of exponent `α`, and exponents `1 < p₁, p₂ ≤ ∞`, `1 < r`
satisfying `p₁⁻¹ + p₂⁻¹ = r⁻¹`, there exists a finite constant `C : ℝ≥0∞` (`C ≠ ∞`), depending only
on `α`, `p₁`, and `p₂` (independent of `a`, `f`, and `g`), such that for every measurable
`a : ℝ → ℝ` and all `AEStronglyMeasurable` `f : ℝ → F` and `g : ℝ → G`,
`eLpNorm (curvedBilinearMaximalENN p a f g) r volume ≤
  C * eLpNorm f p₁ volume * eLpNorm g p₂ volume`. -/
theorem eLpNorm_curvedBilinearMaximalENN_le {F G : Type*}
    [TopologicalSpace F] [ContinuousENorm F] [TopologicalSpace G] [ContinuousENorm G]
    {α : ℝ} (hα : 0 < α) {p : ℝ → ℝ} (hp : IsAdmissiblePower α p)
    {p₁ p₂ r : ℝ≥0∞} (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (hr : 1 < r) (hsum : p₁⁻¹ + p₂⁻¹ = r⁻¹) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ (a : ℝ → ℝ) (f : ℝ → F) (g : ℝ → G),
        Measurable a → AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
          eLpNorm (curvedBilinearMaximalENN p a f g) r volume ≤
            C * eLpNorm f p₁ volume * eLpNorm g p₂ volume := by
  let cM : ℝ≥0∞ → ℝ≥0∞ := fun q ↦
    TauCeti.maximalFunctionConst (Module.finrank ℝ ℝ) q.toReal ^ (1 / q.toReal)
  have hcM : ∀ q : ℝ≥0∞, cM q ≠ ∞ := fun _ ↦ ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (TauCeti.maximalFunctionConst_ne_top _ _)
  rcases eq_or_ne p₁ ∞ with rfl | hp₁_top
  · rcases eq_or_ne p₂ ∞ with rfl | hp₂_top
    · obtain rfl : r = ∞ := by simpa [ENNReal.inv_top] using hsum.symm
      refine ⟨1, ENNReal.one_ne_top, fun a f g ha hf hg ↦ ?_⟩
      rw [one_mul, eLpNorm_exponent_top
          (aemeasurable_curvedBilinearMaximalENN hα hp ha hf.eNorm hg.eNorm).aestronglyMeasurable,
        eLpNorm_exponent_top hf, eLpNorm_exponent_top hg]
      exact eLpNormEssSup_le_of_ae_eNorm_bound
        ((ae_curvedBilinearMaximalENN_le_essSup_mul hα hp a hf.eNorm g).mono
          fun _ hx ↦ by simpa only [eNorm_eq_self] using hx)
    · obtain rfl : r = p₂ := by
        rw [ENNReal.inv_top, zero_add] at hsum; exact inv_injective hsum.symm
      refine ⟨ENNReal.ofReal (2 * max 1 α⁻¹) * cM r, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (hcM r), fun a f g ha hf hg ↦ ?_⟩
      have h1 := (eLpNorm_mono_eNorm_ae
          (aemeasurable_curvedBilinearMaximalENN hα hp ha hf.eNorm hg.eNorm).aestronglyMeasurable
          ((ae_curvedBilinearMaximalENN_le_essSup_left hα hp a f hg.eNorm).mono
            fun _ hx ↦ by simpa only [eNorm_eq_self, mul_assoc] using hx)).trans
        (eLpNorm_const_mul_ennreal_le (TauCeti.measurable_maximalFunction volume g)
          (ENNReal.ofReal (2 * max 1 α⁻¹) * eLpNormEssSup f volume)
          (zero_lt_one.trans hr).ne' hp₂_top)
      calc _ ≤ ENNReal.ofReal (2 * max 1 α⁻¹) * eLpNormEssSup f volume *
              (cM r * eLpNorm g r volume) := h1.trans (mul_le_mul_right
            (TauCeti.eLpNorm_maximalFunction_le volume hg.eNorm hr hp₂_top) _)
        _ = ENNReal.ofReal (2 * max 1 α⁻¹) * cM r * eLpNorm f ∞ volume * eLpNorm g r volume := by
            rw [eLpNorm_exponent_top hf]; ring
  · rcases eq_or_ne p₂ ∞ with rfl | hp₂_top
    · obtain rfl : r = p₁ := by
        rw [ENNReal.inv_top, add_zero] at hsum; exact inv_injective hsum.symm
      refine ⟨cM r, hcM r, fun a f g ha hf hg ↦ ?_⟩
      have h1 := (eLpNorm_mono_eNorm_ae
          (aemeasurable_curvedBilinearMaximalENN hα hp ha hf.eNorm hg.eNorm).aestronglyMeasurable
          ((ae_curvedBilinearMaximalENN_le_essSup_right hα hp a hf.eNorm g).mono
            fun _ hx ↦ by simpa only [eNorm_eq_self] using hx)).trans
        (eLpNorm_const_mul_ennreal_le (TauCeti.measurable_maximalFunction volume f)
          (eLpNormEssSup g volume) (zero_lt_one.trans hr).ne' hp₁_top)
      calc _ ≤ eLpNormEssSup g volume * (cM r * eLpNorm f r volume) := h1.trans (mul_le_mul_right
            (TauCeti.eLpNorm_maximalFunction_le volume hf.eNorm hr hp₁_top) _)
        _ = cM r * eLpNorm f r volume * eLpNorm g ∞ volume := by
            rw [eLpNorm_exponent_top hg]; ring
    · exact eLpNorm_curvedBilinearMaximalENN_le_finite hα hp hp₁ hp₂ hr hp₁_top hp₂_top hsum

/-- **Real-valued strong-type boundedness of `MeasureTheory.curvedBilinearMaximal`**:
corollary of `MeasureTheory.eLpNorm_curvedBilinearMaximalENN_le`. -/
theorem eLpNorm_curvedBilinearMaximal_le {F G : Type*}
    [TopologicalSpace F] [ContinuousENorm F] [TopologicalSpace G] [ContinuousENorm G]
    {α : ℝ} (hα : 0 < α) {p : ℝ → ℝ} (hp : IsAdmissiblePower α p)
    {p₁ p₂ r : ℝ≥0∞} (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (hr : 1 < r) (hsum : p₁⁻¹ + p₂⁻¹ = r⁻¹) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ (a : ℝ → ℝ) (f : ℝ → F) (g : ℝ → G),
        Measurable a → AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
          eLpNorm (curvedBilinearMaximal p a f g) r volume ≤
            C * eLpNorm f p₁ volume * eLpNorm g p₂ volume := by
  obtain ⟨C, hC_top, hC⟩ :=
    eLpNorm_curvedBilinearMaximalENN_le (F := F) (G := G) hα hp hp₁ hp₂ hr hsum
  refine ⟨C, hC_top, fun a f g ha hf hg ↦ ?_⟩
  have hmeas : AEStronglyMeasurable (curvedBilinearMaximal p a f g) volume :=
    (aemeasurable_curvedBilinearMaximalENN hα hp ha hf.eNorm hg.eNorm).ennreal_toReal
      |>.aestronglyMeasurable
  exact (eLpNorm_mono_eNorm_ae (g := curvedBilinearMaximalENN p a f g) hmeas (.of_forall fun _ ↦ by
    rw [eNorm_eq_self, curvedBilinearMaximal_def, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le)).trans (hC a f g ha hf hg)

/-- Helper: if `eLpNorm f p volume = 0` for `p ≠ 0`, then `‖f‖ₑ =ᵐ[volume] 0`. -/
private lemma ae_enorm_eq_zero_of_eLpNorm_eq_zero {F : Type*}
    [TopologicalSpace F] [ContinuousENorm F] {f : ℝ → F} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hf : AEStronglyMeasurable f volume) (h0 : eLpNorm f p volume = 0) :
    ∀ᵐ y ∂volume, ‖f y‖ₑ = 0 := by
  rcases eq_or_ne p ∞ with rfl | hptop
  · rw [eLpNorm_exponent_top hf, eLpNormEssSup_eq_essSup_eNorm] at h0
    exact (ae_le_essSup (f := fun y ↦ ‖f y‖ₑ) (μ := volume)).mono
      fun _ hy ↦ le_antisymm (h0 ▸ hy) bot_le
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf] at h0
    have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
    have hint0 : ∫⁻ y, ‖f y‖ₑ ^ p.toReal ∂volume = 0 :=
      ((ENNReal.rpow_eq_zero_iff.mp h0).resolve_right
        fun h ↦ not_lt.mpr (one_div_nonneg.mpr hpr.le) h.2).1
    exact ((lintegral_eq_zero_iff' (hf.eNorm.pow_const p.toReal)).mp hint0).mono fun _ hy ↦
      ((ENNReal.rpow_eq_zero_iff.mp hy).resolve_right fun h ↦ not_lt.mpr hpr.le h.2).1

/-- Weak-`(1, 1)` transfer from a pointwise a.e. bound `φ ≤ K * M h`. -/
private lemma mul_measure_lt_of_ae_le_mul_maximalFunction {H : Type*} [ENorm H]
    {φ : ℝ → ℝ≥0∞} {h : ℝ → H} {K lam : ℝ≥0∞} (hK0 : K ≠ 0) (hKtop : K ≠ ∞)
    (hle : ∀ᵐ x ∂volume, φ x ≤ K * TauCeti.maximalFunction volume h x) :
    lam * volume {x | lam < φ x} ≤ 4 * K * ∫⁻ x, ‖h x‖ₑ ∂volume := by
  have hsub : volume {x | lam < φ x} ≤
      volume {x | lam / K < TauCeti.maximalFunction volume h x} :=
    measure_mono_ae (hle.mono fun _ hx hlt ↦ (ENNReal.div_lt_iff (Or.inl hK0) (Or.inl hKtop)).mpr
      (by rw [mul_comm]; exact hlt.trans_le hx))
  have hweak := TauCeti.mul_measure_lt_maximalFunction_le volume h (lam / K)
  rw [Module.finrank_self, pow_one] at hweak
  calc lam * volume {x | lam < φ x}
      ≤ K * ((lam / K) * volume {x | lam / K < TauCeti.maximalFunction volume h x}) := by
        rw [← mul_assoc, mul_comm K, ENNReal.div_mul_cancel hK0 hKtop]
        exact mul_le_mul_right hsub _
    _ ≤ K * (4 * ∫⁻ x, ‖h x‖ₑ ∂volume) := mul_le_mul_right hweak _
    _ = 4 * K * ∫⁻ x, ‖h x‖ₑ ∂volume := by ring

/-- Algebraic cancellation helper for the weak-type `(P, Q) → (1, ∞)` balancing threshold:
`lam * (4 * A ^ P / ((lam / C₀) * A ^ (P - 1) / B)) = 4 * C₀ * A * B`. -/
private lemma weak_one_top_threshold_cancel {lam C₀ A B : ℝ≥0∞} {P : ℝ} (hP1 : 1 < P)
    (hlam0 : lam ≠ 0) (hlam_top : lam ≠ ∞) (hC₀0 : C₀ ≠ 0) (hC₀_top : C₀ ≠ ∞)
    (hA0 : A ≠ 0) (hA_top : A ≠ ∞) (hB0 : B ≠ 0) (hB_top : B ≠ ∞) :
    lam * (4 * A ^ P / ((lam / C₀) * A ^ (P - 1) / B)) = 4 * C₀ * A * B := by
  have hAP : A ^ P = A * A ^ (P - 1) := by
    conv_lhs => rw [show P = 1 + (P - 1) by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one (sub_nonneg.mpr hP1.le), ENNReal.rpow_one]
  have hinv : ((lam / C₀) * A ^ (P - 1) / B)⁻¹ = B * C₀ * (lam * A ^ (P - 1))⁻¹ := by
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hB_top))
        (Or.inl (ENNReal.inv_ne_top.mpr hB0)), inv_inv,
      ENNReal.mul_inv (Or.inl (mul_ne_zero (ENNReal.inv_ne_zero.mpr hC₀_top) hlam0))
        (Or.inl (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hC₀0) hlam_top)),
      ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hC₀_top))
        (Or.inl (ENNReal.inv_ne_top.mpr hC₀0)), inv_inv,
      ENNReal.mul_inv (Or.inl hlam0) (Or.inl hlam_top)]
    ring
  rw [ENNReal.div_eq_inv_mul, hinv, hAP]
  calc lam * (B * C₀ * (lam * A ^ (P - 1))⁻¹ * (4 * (A * A ^ (P - 1))))
      = 4 * C₀ * A * B * ((lam * A ^ (P - 1)) * (lam * A ^ (P - 1))⁻¹) := by ring
    _ = 4 * C₀ * A * B := by
        rw [ENNReal.mul_inv_cancel (mul_ne_zero hlam0 (ENNReal.rpow_pos
            (pos_iff_ne_zero.mpr hA0) hA_top).ne')
          (ENNReal.mul_ne_top hlam_top (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hP1.le)
            hA_top)), mul_one]

/-- Finite-conjugate (`1 < p₁, p₂ < ∞`, `p₁⁻¹ + p₂⁻¹ = 1`) level-set bound for
`eLorentzNorm_curvedBilinearMaximalENN_one_top_le`. -/
private lemma weak_one_top_finite_bound {F G : Type*}
    [TopologicalSpace F] [ContinuousENorm F] [TopologicalSpace G] [ContinuousENorm G]
    {α : ℝ} (hα : 0 < α) {p : ℝ → ℝ} (hp : IsAdmissiblePower α p)
    {p₁ p₂ : ℝ≥0∞} (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (hp₁_top : p₁ ≠ ∞) (hp₂_top : p₂ ≠ ∞)
    (hsum : p₁⁻¹ + p₂⁻¹ = 1) (a : ℝ → ℝ) {f : ℝ → F} {g : ℝ → G}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (hf_ne0 : eLpNorm f p₁ volume ≠ 0) (hf_top : eLpNorm f p₁ volume ≠ ∞)
    (hg_ne0 : eLpNorm g p₂ volume ≠ 0) (hg_top : eLpNorm g p₂ volume ≠ ∞)
    {lam : ℝ≥0∞} (hlam0 : lam ≠ 0) (hlam_top : lam ≠ ∞) :
    lam * volume {x | lam < curvedBilinearMaximalENN p a f g x} ≤
      8 * ENNReal.ofReal (2 * max 1 α⁻¹) * eLpNorm f p₁ volume * eLpNorm g p₂ volume := by
  have hp₁0 : p₁ ≠ 0 := (zero_lt_one.trans hp₁).ne'
  have hp₂0 : p₂ ≠ 0 := (zero_lt_one.trans hp₂).ne'
  set Cα : ℝ≥0∞ := ENNReal.ofReal (2 * max 1 α⁻¹)
  have hCα1 : 1 ≤ Cα := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [le_max_left 1 α⁻¹])
  set P : ℝ := p₁.toReal; set Q : ℝ := p₂.toReal
  have hP1 : 1 < P := by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp₁_top).mpr hp₁
  have hQ1 : 1 < Q := by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp₂_top).mpr hp₂
  have hPQ : P.HolderConjugate Q := by
    rw [Real.holderConjugate_iff]; refine ⟨hP1, ?_⟩
    have h := congrArg ENNReal.toReal hsum
    rwa [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp₁0) (ENNReal.inv_ne_top.mpr hp₂0),
      ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at h
  set A : ℝ≥0∞ := eLpNorm f p₁ volume; set B : ℝ≥0∞ := eLpNorm g p₂ volume
  set C₀ : ℝ≥0∞ := Cα ^ (1 / Q)
  have hC₀_le : C₀ ≤ Cα := (ENNReal.rpow_le_rpow_of_exponent_le hCα1
    (by rw [one_div]; exact inv_le_one_of_one_le₀ hQ1.le)).trans_eq (ENNReal.rpow_one Cα)
  have hC₀0 : C₀ ≠ 0 := (ENNReal.rpow_pos (zero_lt_one.trans_le hCα1) ENNReal.ofReal_ne_top).ne'
  have hC₀_top : C₀ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hPQ.symm.pos.le) ENNReal.ofReal_ne_top
  set μ : ℝ≥0∞ := (lam / C₀) * A ^ (P - 1) / B; set ν : ℝ≥0∞ := (lam / C₀) * B ^ (Q - 1) / A
  have hμ0 : μ ≠ 0 := ENNReal.div_ne_zero.mpr ⟨mul_ne_zero
    (ENNReal.div_ne_zero.mpr ⟨hlam0, hC₀_top⟩)
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hf_ne0) hf_top).ne', hg_top⟩
  have hν0 : ν ≠ 0 := ENNReal.div_ne_zero.mpr ⟨mul_ne_zero
    (ENNReal.div_ne_zero.mpr ⟨hlam0, hC₀_top⟩)
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hg_ne0) hg_top).ne', hf_top⟩
  have hμν_prod : C₀ * μ ^ (1 / P) * ν ^ (1 / Q) = lam := by
    have hrew : ∀ (X Y : ℝ≥0∞) {E : ℝ}, 0 < E → ((lam / C₀) * X ^ (E - 1) / Y) ^ (1 / E) =
        (lam / C₀) ^ (1 / E) * X ^ ((E - 1) / E) * (Y ^ (1 / E))⁻¹ := fun X Y {E} _ ↦ by
      rw [ENNReal.div_eq_inv_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.inv_rpow,
        ← ENNReal.rpow_mul, mul_one_div]; ring
    have hAc : A ^ (1 / Q) * (A ^ (1 / Q))⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hf_ne0) hf_top).ne'
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hf_top)
    have hBc : B ^ (1 / P) * (B ^ (1 / P))⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hg_ne0) hg_top).ne'
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hg_top)
    rw [hrew A B hPQ.pos, hrew B A hPQ.symm.pos,
      show (P - 1) / P = 1 / Q by
        have := hPQ.inv_add_inv_eq_one; field_simp [hPQ.pos.ne', hPQ.symm.pos.ne'] at this ⊢
        linarith,
      show (Q - 1) / Q = 1 / P by
        have := hPQ.inv_add_inv_eq_one; field_simp [hPQ.pos.ne', hPQ.symm.pos.ne'] at this ⊢
        linarith]
    calc _ = C₀ * ((lam / C₀) ^ (1 / P) * (lam / C₀) ^ (1 / Q)) *
          (A ^ (1 / Q) * (A ^ (1 / Q))⁻¹) * (B ^ (1 / P) * (B ^ (1 / P))⁻¹) := by ring
      _ = C₀ * (lam / C₀) * 1 * 1 := by
          rw [hAc, hBc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
            one_div, one_div, hPQ.inv_add_inv_eq_one, ENNReal.rpow_one]
      _ = lam := by rw [mul_one, mul_one, mul_comm, ENNReal.div_mul_cancel hC₀0 hC₀_top]
  have hunion : volume {x | lam < curvedBilinearMaximalENN p a f g x} ≤
      volume {x | μ < TauCeti.maximalFunction volume (fun y ↦ ‖f y‖ₑ ^ P) x} +
        volume {x | ν < TauCeti.maximalFunction volume (fun y ↦ ‖g y‖ₑ ^ Q) x} := by
    refine (measure_mono_ae ((ae_curvedBilinearMaximalENN_le_mul_maximalFunction hα hPQ hp a
      hf.eNorm hg.eNorm).mono fun x hx hlt ↦ ?_)).trans (measure_union_le _ _)
    by_contra hnot
    rw [mem_union, not_or] at hnot; simp only [mem_ofPred_eq, not_lt] at hnot hlt
    exact not_lt.mpr (hx.trans ((mul_le_mul' (mul_le_mul_right
      (ENNReal.rpow_le_rpow hnot.1 (one_div_nonneg.mpr hPQ.pos.le)) _)
      (ENNReal.rpow_le_rpow hnot.2 (one_div_nonneg.mpr hPQ.symm.pos.le))).trans_eq hμν_prod)) hlt
  have hA_int : ∫⁻ x, ‖‖f x‖ₑ ^ P‖ₑ ∂volume = A ^ P := by
    simp only [eNorm_eq_self, A]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₁0 hp₁_top hf, ← ENNReal.rpow_mul,
      one_div_mul_cancel hPQ.pos.ne', ENNReal.rpow_one]
  have hB_int : ∫⁻ x, ‖‖g x‖ₑ ^ Q‖ₑ ∂volume = B ^ Q := by
    simp only [eNorm_eq_self, B]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₂0 hp₂_top hg, ← ENNReal.rpow_mul,
      one_div_mul_cancel hPQ.symm.pos.ne', ENNReal.rpow_one]
  have hweak1 : volume {x | μ < TauCeti.maximalFunction volume (fun y ↦ ‖f y‖ₑ ^ P) x} ≤
      4 * A ^ P / μ := by
    simpa only [Module.finrank_self, pow_one, hA_int] using
      TauCeti.measure_lt_maximalFunction_le volume (fun y ↦ ‖f y‖ₑ ^ P) hμ0
  have hweak2 : volume {x | ν < TauCeti.maximalFunction volume (fun y ↦ ‖g y‖ₑ ^ Q) x} ≤
      4 * B ^ Q / ν := by
    simpa only [Module.finrank_self, pow_one, hB_int] using
      TauCeti.measure_lt_maximalFunction_le volume (fun y ↦ ‖g y‖ₑ ^ Q) hν0
  calc _ ≤ lam * (4 * A ^ P / μ + 4 * B ^ Q / ν) :=
        mul_le_mul_right (hunion.trans (add_le_add hweak1 hweak2)) _
    _ = 4 * C₀ * A * B + 4 * C₀ * A * B := by
        rw [mul_add,
          weak_one_top_threshold_cancel hP1 hlam0 hlam_top hC₀0 hC₀_top hf_ne0 hf_top hg_ne0 hg_top,
          weak_one_top_threshold_cancel hQ1 hlam0 hlam_top hC₀0 hC₀_top hg_ne0 hg_top hf_ne0 hf_top,
          mul_right_comm (4 * C₀) B A]
    _ = 8 * C₀ * A * B := by ring
    _ ≤ 8 * Cα * A * B := by gcongr

/-- **Weak-type `L^{1, ∞}` endpoint boundedness of `MeasureTheory.curvedBilinearMaximalENN`**:
for `α > 0`, any admissible power map `p` of exponent `α`, and any `1 ≤ p₁, p₂ ≤ ∞` satisfying
`p₁⁻¹ + p₂⁻¹ = 1`, for every `a : ℝ → ℝ` and all `AEStronglyMeasurable` `f : ℝ → F`, `g : ℝ → G`,
`eLorentzNorm (curvedBilinearMaximalENN p a f g) 1 ∞ volume ≤
  8 * ENNReal.ofReal (2 * max 1 α⁻¹) * eLpNorm f p₁ volume * eLpNorm g p₂ volume`. -/
theorem eLorentzNorm_curvedBilinearMaximalENN_one_top_le {F G : Type*}
    [TopologicalSpace F] [ContinuousENorm F] [TopologicalSpace G] [ContinuousENorm G]
    {α : ℝ} (hα : 0 < α) {p : ℝ → ℝ} (hp : IsAdmissiblePower α p)
    {p₁ p₂ : ℝ≥0∞} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hsum : p₁⁻¹ + p₂⁻¹ = 1)
    (a : ℝ → ℝ) {f : ℝ → F} {g : ℝ → G}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    eLorentzNorm (curvedBilinearMaximalENN p a f g) 1 ∞ volume ≤
      8 * ENNReal.ofReal (2 * max 1 α⁻¹) * eLpNorm f p₁ volume * eLpNorm g p₂ volume := by
  have hp₁0 : p₁ ≠ 0 := (zero_lt_one.trans_le hp₁).ne'
  have hp₂0 : p₂ ≠ 0 := (zero_lt_one.trans_le hp₂).ne'
  set Cα : ℝ≥0∞ := ENNReal.ofReal (2 * max 1 α⁻¹)
  have hCα_ge_one : 1 ≤ Cα := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [le_max_left 1 α⁻¹])
  have hCα_ne_zero : Cα ≠ 0 := (zero_lt_one.trans_le hCα_ge_one).ne'
  rcases eq_or_ne (eLpNorm f p₁ volume) 0 with hf0 | hf_ne0
  · rw [eLorentzNorm_congr_ae (curvedBilinearMaximalENN_congr_ae hα hp a (f' := (0 : ℝ → ℝ≥0∞))
        (g' := g) ((ae_enorm_eq_zero_of_eLpNorm_eq_zero hp₁0 hf hf0).mono
          fun _ h ↦ by simpa using h) (.of_forall fun _ ↦ rfl)) 1 ∞,
      show curvedBilinearMaximalENN p a (0 : ℝ → ℝ≥0∞) g = 0 from
        funext fun x ↦ curvedBilinearMaximalENN_zero_left p a g x, eLorentzNorm_zero]; exact bot_le
  rcases eq_or_ne (eLpNorm g p₂ volume) 0 with hg0 | hg_ne0
  · rw [eLorentzNorm_congr_ae (curvedBilinearMaximalENN_congr_ae hα hp a (f' := f)
        (g' := (0 : ℝ → ℝ≥0∞)) (.of_forall fun _ ↦ rfl)
        ((ae_enorm_eq_zero_of_eLpNorm_eq_zero hp₂0 hg hg0).mono fun _ h ↦ by simpa using h)) 1 ∞,
      show curvedBilinearMaximalENN p a f (0 : ℝ → ℝ≥0∞) = 0 from
        funext fun x ↦ curvedBilinearMaximalENN_zero_right p a f x, eLorentzNorm_zero]; exact bot_le
  rcases eq_or_ne (eLpNorm f p₁ volume) ∞ with hftop | hf_top
  · rw [hftop, ENNReal.mul_top (mul_ne_zero (by norm_num) hCα_ne_zero), ENNReal.top_mul hg_ne0]
    exact le_top
  rcases eq_or_ne (eLpNorm g p₂ volume) ∞ with hgtop | hg_top
  · rw [hgtop, ENNReal.mul_top (mul_ne_zero (mul_ne_zero (by norm_num) hCα_ne_zero) hf_ne0)]
    exact le_top
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt _ one_ne_zero ENNReal.one_ne_top volume]
  simp only [inv_one, ENNReal.toReal_one, ENNReal.rpow_one, eNorm_eq_self]
  refine iSup₂_le fun t (ht : 0 < t) ↦ ?_
  rcases eq_or_ne p₁ ∞ with rfl | hp₁_top
  · obtain rfl : p₂ = 1 := by
      rw [ENNReal.inv_top, zero_add] at hsum; exact inv_injective (by simpa using hsum)
    rw [eLpNorm_exponent_top hf] at hf_ne0 hf_top ⊢; rw [eLpNorm_one_eq_lintegral_eNorm hg]
    calc _ ≤ 4 * (Cα * eLpNormEssSup f volume) * ∫⁻ x, ‖g x‖ₑ ∂volume :=
          mul_measure_lt_of_ae_le_mul_maximalFunction (mul_ne_zero hCα_ne_zero hf_ne0)
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf_top)
            (ae_curvedBilinearMaximalENN_le_essSup_left hα hp a f hg.eNorm)
      _ ≤ 8 * Cα * eLpNormEssSup f volume * ∫⁻ x, ‖g x‖ₑ ∂volume := by
          rw [← mul_assoc 4]; gcongr; norm_num
  · rcases eq_or_ne p₂ ∞ with rfl | hp₂_top
    · obtain rfl : p₁ = 1 := by
        rw [ENNReal.inv_top, add_zero] at hsum; exact inv_injective (by simpa using hsum)
      rw [eLpNorm_one_eq_lintegral_eNorm hf]; rw [eLpNorm_exponent_top hg] at hg_ne0 hg_top ⊢
      have h48 : (4 : ℝ≥0∞) ≤ 8 * Cα :=
        le_trans (by norm_num : (4 : ℝ≥0∞) ≤ 8) (le_mul_of_one_le_right' hCα_ge_one)
      exact (mul_measure_lt_of_ae_le_mul_maximalFunction hg_ne0 hg_top
        (ae_curvedBilinearMaximalENN_le_essSup_right hα hp a hf.eNorm g)).trans_eq
        (by ring : _ = 4 * (∫⁻ x, ‖f x‖ₑ ∂volume) * eLpNormEssSup g volume) |>.trans (by gcongr)
    · have hp₁_lt : 1 < p₁ := lt_of_le_of_ne hp₁ fun h1 ↦ by
        rw [← h1, inv_one] at hsum; exact hp₂_top (ENNReal.inv_eq_zero.mp
          ((ENNReal.add_right_inj ENNReal.one_ne_top).mp (hsum.trans (add_zero 1).symm)))
      have hp₂_lt : 1 < p₂ := lt_of_le_of_ne hp₂ fun h2 ↦ by
        rw [← h2, inv_one] at hsum; exact hp₁_top (ENNReal.inv_eq_zero.mp
          ((ENNReal.add_left_inj ENNReal.one_ne_top).mp (hsum.trans (zero_add 1).symm)))
      exact weak_one_top_finite_bound hα hp hp₁_lt hp₂_lt hp₁_top hp₂_top hsum a hf hg
        hf_ne0 hf_top hg_ne0 hg_top (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top

/-- **Weak-`L^{1, ∞}` membership for `MeasureTheory.curvedBilinearMaximalENN`**. -/
theorem memLorentz_curvedBilinearMaximalENN_one_top {F G : Type*}
    [TopologicalSpace F] [ContinuousENorm F] [TopologicalSpace G] [ContinuousENorm G]
    {α : ℝ} (hα : 0 < α) {p : ℝ → ℝ} (hp : IsAdmissiblePower α p)
    {p₁ p₂ : ℝ≥0∞} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hsum : p₁⁻¹ + p₂⁻¹ = 1)
    {a : ℝ → ℝ} (ha : Measurable a) {f : ℝ → F} {g : ℝ → G}
    (hf : MemLp f p₁ volume) (hg : MemLp g p₂ volume) :
    MemLorentz (curvedBilinearMaximalENN p a f g) 1 ∞ volume :=
  memLorentz_iff.mpr ⟨(aemeasurable_curvedBilinearMaximalENN hα hp ha
      hf.aestronglyMeasurable.eNorm hg.aestronglyMeasurable.eNorm).aestronglyMeasurable,
    (eLorentzNorm_curvedBilinearMaximalENN_one_top_le hα hp hp₁ hp₂ hsum a
      hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)
        hf.eLpNorm_lt_top) hg.eLpNorm_lt_top)⟩

/-- **Real-valued weak-`L^{1, ∞}` endpoint boundedness of `MeasureTheory.curvedBilinearMaximal`**:
corollary of `MeasureTheory.eLorentzNorm_curvedBilinearMaximalENN_one_top_le`. -/
theorem eLorentzNorm_curvedBilinearMaximal_one_top_le {F G : Type*}
    [TopologicalSpace F] [ContinuousENorm F] [TopologicalSpace G] [ContinuousENorm G]
    {α : ℝ} (hα : 0 < α) {p : ℝ → ℝ} (hp : IsAdmissiblePower α p)
    {p₁ p₂ : ℝ≥0∞} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hsum : p₁⁻¹ + p₂⁻¹ = 1)
    (a : ℝ → ℝ) {f : ℝ → F} {g : ℝ → G}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    eLorentzNorm (curvedBilinearMaximal p a f g) 1 ∞ volume ≤
      8 * ENNReal.ofReal (2 * max 1 α⁻¹) * eLpNorm f p₁ volume * eLpNorm g p₂ volume := by
  refine le_trans ?_
    (eLorentzNorm_curvedBilinearMaximalENN_one_top_le hα hp hp₁ hp₂ hsum a hf hg)
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt _ one_ne_zero ENNReal.one_ne_top volume,
    eLorentzNorm_top_right_eq_iSup_meas_lt _ one_ne_zero ENNReal.one_ne_top volume]
  exact iSup₂_le fun t ht ↦ le_iSup₂_of_le t ht (mul_le_mul_right (ENNReal.rpow_le_rpow
    (measure_mono fun _ hx ↦ by
      simp only [mem_ofPred_eq, eNorm_eq_self, curvedBilinearMaximal_def,
        Real.eNorm_eq_ofReal ENNReal.toReal_nonneg] at hx ⊢
      exact hx.trans_le ENNReal.ofReal_toReal_le) ENNReal.toReal_nonneg) _)

end Boundedness

end MeasureTheory
