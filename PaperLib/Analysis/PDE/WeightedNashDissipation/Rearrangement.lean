module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Cumulative Weight Primitives, Weighted Decreasing Rearrangement, and Antitone Nash Inequality

This module defines the cumulative weight primitives $\overline{r}(x) = \int_{-\infty}^x r(y)\,dy$
and $\overline{\overline{r}}(x) = \int_{-\infty}^x \overline{r}(y)\,dy$, proves the sharp
comparison $\overline{r}(x)^2 \le 2 r(x)\overline{\overline{r}}(x)$, establishes the weighted
Nash inequality for antitone nonnegative $C^1$ functions, and develops the 1D weighted decreasing
rearrangement $\varphi^*$ together with its $L^p$ equimeasurability.

## Main declarations

* `TauCeti.PDE.weightCumul`, `TauCeti.PDE.weightDoubleCumul`: cumulative weight primitives.
* `TauCeti.PDE.weightCumul_sq_le_two_mul_self_mul_doubleCumul`: sharp primitive inequality.
* `TauCeti.PDE.weighted_nash_antitone`: weighted Nash inequality for antitone functions.
* `TauCeti.PDE.weightSuperlevelMass`, `TauCeti.PDE.weightedDecreasingRearr`: 1D weighted
  decreasing rearrangement and superlevel mass.
* `TauCeti.PDE.weightSuperlevelMass_weightedDecreasingRearr_eq`,
  `TauCeti.PDE.integral_rpow_weightedDecreasingRearr_eq`: equimeasurability.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set Topology
open scoped Real
/-! ### 2. Cumulative weight primitives and weighted Nash inequality for antitone functions -/

section WeightedNashPrimitives

/-- First cumulative primitive $\overline{r}(x) = \int_{-\infty}^x r(y)\,dy$. -/
def weightCumul (r : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Iic x, r y

/-- Definitional expansion of `TauCeti.PDE.weightCumul`. -/
theorem weightCumul_def (r : ℝ → ℝ) :
    weightCumul r = fun x ↦ ∫ y in Iic x, r y := rfl

/-- Pointwise evaluation of `TauCeti.PDE.weightCumul`. -/
@[simp, grind =]
theorem weightCumul_apply (r : ℝ → ℝ) (x : ℝ) :
    weightCumul r x = ∫ y in Iic x, r y := rfl

/-- Second cumulative primitive
$\overline{\overline{r}}(x) = \int_{-\infty}^x \overline{r}(y)\,dy$. -/
def weightDoubleCumul (r : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Iic x, weightCumul r y

/-- Definitional expansion of `TauCeti.PDE.weightDoubleCumul`. -/
theorem weightDoubleCumul_def (r : ℝ → ℝ) :
    weightDoubleCumul r = fun x ↦ ∫ y in Iic x, weightCumul r y := rfl

/-- Pointwise evaluation of `TauCeti.PDE.weightDoubleCumul`. -/
@[simp, grind =]
theorem weightDoubleCumul_apply (r : ℝ → ℝ) (x : ℝ) :
    weightDoubleCumul r x = ∫ y in Iic x, weightCumul r y := rfl

/-- Nonnegativity of `TauCeti.PDE.weightCumul` when $r \ge 0$. -/
theorem weightCumul_nonneg {r : ℝ → ℝ} (hr : ∀ x, 0 ≤ r x) (x : ℝ) :
    0 ≤ weightCumul r x :=
  setIntegral_nonneg measurableSet_Iic fun y _ ↦ hr y

/-- Nonnegativity of `TauCeti.PDE.weightDoubleCumul` when $r \ge 0$. -/
theorem weightDoubleCumul_nonneg {r : ℝ → ℝ} (hr : ∀ x, 0 ≤ r x) (x : ℝ) :
    0 ≤ weightDoubleCumul r x :=
  setIntegral_nonneg measurableSet_Iic fun y _ ↦ weightCumul_nonneg hr y

/-- Integrability of $r$ on $(-\infty, x]$ for every $x \in \mathbb{R}$, deduced from
integrability on $(-\infty, 0]$ and continuity. -/
theorem integrableOn_Iic_of_continuous {r : ℝ → ℝ} (hrc : Continuous r)
    (hr_int₀ : IntegrableOn r (Iic 0)) (x : ℝ) :
    IntegrableOn r (Iic x) := by
  rcases le_or_gt x 0 with hx | hx
  · exact hr_int₀.mono_set (Iic_subset_Iic.mpr hx)
  · have hIoc : IntegrableOn r (Ioc 0 x) :=
      hrc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    simpa only [Iic_union_Ioc_eq_Iic hx.le] using hr_int₀.union hIoc

/-- Monotonicity of `TauCeti.PDE.weightCumul r` when $r \ge 0$ is integrable on every
$(-\infty, x]$. -/
theorem monotone_weightCumul {r : ℝ → ℝ} (hr : ∀ x, 0 ≤ r x)
    (hr_int : ∀ x, IntegrableOn r (Iic x)) :
    Monotone (weightCumul r) := by
  intro a b hab
  rw [weightCumul_apply, weightCumul_apply, ← sub_nonneg,
    intervalIntegral.integral_Iic_sub_Iic (hr_int a) (hr_int b)]
  exact intervalIntegral.integral_nonneg hab fun y _ ↦ hr y

/-- Monotonicity of `TauCeti.PDE.weightDoubleCumul r` when $r \ge 0$ and $\overline{r}$ is
integrable on every $(-\infty, x]$. -/
theorem monotone_weightDoubleCumul {r : ℝ → ℝ} (hr : ∀ x, 0 ≤ r x)
    (hR_int : ∀ x, IntegrableOn (weightCumul r) (Iic x)) :
    Monotone (weightDoubleCumul r) := by
  intro a b hab
  rw [weightDoubleCumul_apply, weightDoubleCumul_apply, ← sub_nonneg,
    intervalIntegral.integral_Iic_sub_Iic (hR_int a) (hR_int b)]
  exact intervalIntegral.integral_nonneg hab fun y _ ↦ weightCumul_nonneg hr y

/-- FTC derivative of `TauCeti.PDE.weightCumul r`: if $r$ is continuous and integrable on
$(-\infty, x]$ for every $x$, then $\frac{d}{dx} \overline{r}(x) = r(x)$. -/
theorem hasDerivAt_weightCumul {r : ℝ → ℝ} (hrc : Continuous r)
    (hr_int : ∀ x, IntegrableOn r (Iic x)) (x : ℝ) :
    HasDerivAt (weightCumul r) (r x) x := by
  have hdiff : ∀ y, HasDerivAt (fun z ↦ ∫ t in x..z, r t) (r y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (hrc.intervalIntegrable x y)
      (hrc.stronglyMeasurableAtFilter _ _) hrc.continuousAt
  have heq : weightCumul r = fun z ↦ weightCumul r x + ∫ t in x..z, r t := by
    ext z
    rw [weightCumul_apply, weightCumul_apply,
      ← intervalIntegral.integral_Iic_sub_Iic (hr_int x) (hr_int z)]
    ring
  rw [heq]
  exact (hdiff x).const_add (weightCumul r x)

/-- Limit $\lim_{x \to -\infty} \overline{r}(x) = 0$. -/
theorem tendsto_weightCumul_atBot {r : ℝ → ℝ} :
    Tendsto (weightCumul r) atBot (𝓝 0) :=
  tendsto_integral_Iic_zero tendsto_id

/-- Divergence $\lim_{x \to +\infty} \overline{r}(x) = +\infty$ when $r \ge 0$ is integrable on
every $(-\infty, x]$ and $\lim_{x \to +\infty} r(x) = r_+ > 0$. -/
theorem tendsto_weightCumul_atTop {r : ℝ → ℝ} {r_pos : ℝ}
    (hr_nonneg : ∀ x, 0 ≤ r x) (hr_int : ∀ x, IntegrableOn r (Iic x))
    (hr_top : Tendsto r atTop (𝓝 r_pos)) (hr_pos_gt : 0 < r_pos) :
    Tendsto (weightCumul r) atTop atTop := by
  have hev : ∀ᶠ x in atTop, r_pos / 2 ≤ r x :=
    hr_top.eventually (Ici_mem_nhds (by linarith))
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev
  rw [tendsto_atTop_atTop]
  intro B
  refine ⟨max M (M + 2 * max B 0 / r_pos), fun x hx ↦ ?_⟩
  have hMx : M ≤ x := (le_max_left _ _).trans hx
  have hlin : M + 2 * max B 0 / r_pos ≤ x := (le_max_right _ _).trans hx
  have hsub : weightCumul r x - weightCumul r M = ∫ y in M..x, r y := by
    rw [weightCumul_apply, weightCumul_apply]
    exact intervalIntegral.integral_Iic_sub_Iic (hr_int M) (hr_int x)
  have hint : ∫ y in M..x, (r_pos / 2) ≤ ∫ y in M..x, r y := by
    refine intervalIntegral.integral_mono_on hMx intervalIntegrable_const
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hMx).mpr
        ((hr_int x).mono_set fun y hy ↦ hy.2)) fun y hy ↦ hM y hy.1
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  have hR_M : 0 ≤ weightCumul r M := weightCumul_nonneg hr_nonneg M
  have h1 : B ≤ (x - M) * (r_pos / 2) := by
    have hB : max B 0 ≤ (x - M) * (r_pos / 2) := by
      have hdiff : 2 * max B 0 / r_pos ≤ x - M := by linarith
      calc max B 0 = (2 * max B 0 / r_pos) * (r_pos / 2) := by
            field_simp [hr_pos_gt.ne']
        _ ≤ (x - M) * (r_pos / 2) :=
            mul_le_mul_of_nonneg_right hdiff (by linarith)
    exact (le_max_left B 0).trans hB
  linarith

/-- FTC derivative of `TauCeti.PDE.weightDoubleCumul r`: if $r \ge 0$ is continuous and
both $r$ and $\overline{r}$ are integrable on every $(-\infty, x]$, then
$\frac{d}{dx} \overline{\overline{r}}(x) = \overline{r}(x)$. -/
theorem hasDerivAt_weightDoubleCumul {r : ℝ → ℝ} (hrc : Continuous r)
    (hr_int : ∀ x, IntegrableOn r (Iic x))
    (hR_int : ∀ x, IntegrableOn (weightCumul r) (Iic x)) (x : ℝ) :
    HasDerivAt (weightDoubleCumul r) (weightCumul r x) x := by
  have hRc : Continuous (weightCumul r) :=
    continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_weightCumul hrc hr_int y).continuousAt
  have hdiff : ∀ y, HasDerivAt (fun z ↦ ∫ t in x..z, weightCumul r t) (weightCumul r y) y :=
    fun y ↦ intervalIntegral.integral_hasDerivAt_right (hRc.intervalIntegrable x y)
      (hRc.stronglyMeasurableAtFilter _ _) hRc.continuousAt
  have heq : weightDoubleCumul r =
      fun z ↦ weightDoubleCumul r x + ∫ t in x..z, weightCumul r t := by
    ext z
    rw [weightDoubleCumul_apply, weightDoubleCumul_apply,
      ← intervalIntegral.integral_Iic_sub_Iic (hR_int x) (hR_int z)]
    ring
  rw [heq]
  exact (hdiff x).const_add (weightDoubleCumul r x)

/-- Limit $\lim_{x \to -\infty} \overline{\overline{r}}(x) = 0$. -/
theorem tendsto_weightDoubleCumul_atBot {r : ℝ → ℝ} :
    Tendsto (weightDoubleCumul r) atBot (𝓝 0) :=
  tendsto_integral_Iic_zero tendsto_id

/-- **Cumulative-primitive comparison (`e.c647`)**: if $r$ is monotone increasing, continuous,
nonnegative, and both $r$ and $\overline{r}$ are integrable on $(-\infty, x]$, then
$$\overline{r}(x)^2 \le 2\,r(x)\,\overline{\overline{r}}(x).$$ -/
theorem weightCumul_sq_le_two_mul_self_mul_doubleCumul {r : ℝ → ℝ}
    (hr_mono : Monotone r) (hrc : Continuous r) (hr_nonneg : ∀ y, 0 ≤ r y)
    (hr_int : ∀ y, IntegrableOn r (Iic y))
    (hR_int : ∀ y, IntegrableOn (weightCumul r) (Iic y)) (x : ℝ) :
    weightCumul r x ^ 2 ≤ 2 * r x * weightDoubleCumul r x := by
  have hderiv : ∀ y ∈ Iic x, HasDerivAt (fun z ↦ weightCumul r z ^ 2)
      (2 * weightCumul r y * r y) y := by
    intro y _
    have hsq : (fun z ↦ weightCumul r z ^ 2) = fun z ↦ weightCumul r z * weightCumul r z :=
      funext fun z ↦ sq _
    rw [hsq]
    have hd := hasDerivAt_weightCumul hrc hr_int y
    exact (hd.mul hd).congr_deriv (by ring)
  have hR_cont : Continuous (weightCumul r) :=
    continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_weightCumul hrc hr_int y).continuousAt
  have hprod_int : IntegrableOn (fun y ↦ 2 * weightCumul r y * r y) (Iic x) := by
    have hbd : ∀ y ∈ Iic x, ‖2 * weightCumul r y * r y‖ ≤ (2 * weightCumul r x) * r y := by
      intro y hy
      have hy_nonneg : 0 ≤ weightCumul r y := weightCumul_nonneg hr_nonneg y
      have hry_nonneg : 0 ≤ r y := hr_nonneg y
      have hR_le : weightCumul r y ≤ weightCumul r x := monotone_weightCumul hr_nonneg hr_int hy
      rw [Real.norm_of_nonneg (by positivity)]
      nlinarith
    have hmeas : AEStronglyMeasurable (fun y ↦ 2 * weightCumul r y * r y)
        (volume.restrict (Iic x)) :=
      ((continuous_const.mul hR_cont).mul hrc).aestronglyMeasurable
    exact ((hr_int x).const_mul (2 * weightCumul r x)).mono' hmeas
      ((ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall hbd))
  have hbot : Tendsto (fun y ↦ weightCumul r y ^ 2) atBot (𝓝 0) := by
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
      (tendsto_weightCumul_atBot (r := r)).pow 2
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' hderiv hprod_int hbot
  rw [sub_zero] at hftc
  have hle : ∫ y in Iic x, 2 * weightCumul r y * r y ≤
      ∫ y in Iic x, 2 * r x * weightCumul r y := by
    refine setIntegral_mono_on hprod_int ((hR_int x).const_mul (2 * r x))
      measurableSet_Iic fun y hy ↦ ?_
    have hy_nonneg : 0 ≤ weightCumul r y := weightCumul_nonneg hr_nonneg y
    have hry_le : r y ≤ r x := hr_mono hy
    nlinarith
  have hconst_pull : ∫ y in Iic x, 2 * r x * weightCumul r y =
      2 * r x * weightDoubleCumul r x := by
    simp only [weightDoubleCumul_apply, integral_const_mul]
  linarith [hftc, hle, hconst_pull]

end WeightedNashPrimitives

section WeightedNashAntitone

/-- Fundamental theorem of calculus on $(-\infty, L]$ for a continuous function differentiable
outside a finite set $F$ and vanishing at $-\infty$. -/
private lemma integral_Iic_of_hasDerivAt_compl_finset {G g : ℝ → ℝ} {L : ℝ} (F : Finset ℝ)
    (hG_cont : ContinuousOn G (Iic L))
    (hG_bot : Tendsto G atBot (𝓝 0))
    (hg_int : IntegrableOn g (Iic L))
    (hG_deriv : ∀ y ∈ Iio L, y ∉ (F : Set ℝ) → HasDerivAt G (g y) y) :
    ∫ y in Iic L, g y = G L := by
  classical
  have haux : ∀ n : ℕ, ∀ L' : ℝ, L' ≤ L → (F.filter (· < L')).card ≤ n →
      ∫ y in Iic L', g y = G L' := by
    intro n
    induction n with
    | zero =>
      intro L' hL' hcard
      have hemp : F.filter (· < L') = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hderiv_Iio : ∀ y < L', HasDerivAt G (g y) y := fun y hy ↦ by
        refine hG_deriv y (lt_of_lt_of_le hy hL') fun hmem ↦ ?_
        have : y ∈ F.filter (· < L') := Finset.mem_filter.mpr ⟨hmem, hy⟩
        rw [hemp] at this
        exact Finset.notMem_empty y this
      have hsub : ∀ a < L', ∫ y in a..L', g y = G L' - G a := fun a ha ↦
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.le
          (hG_cont.mono (Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr hL')))
          (fun y hy ↦ hderiv_Iio y hy.2)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mpr
            (hg_int.mono_set (Ioc_subset_Iic_self.trans (Iic_subset_Iic.mpr hL'))))
      have ht1 : Tendsto (fun a ↦ ∫ y in a..L', g y) atBot (𝓝 (∫ y in Iic L', g y)) :=
        intervalIntegral_tendsto_integral_Iic L' (hg_int.mono_set (Iic_subset_Iic.mpr hL'))
          tendsto_id
      have ht2 : Tendsto (fun a ↦ G L' - G a) atBot (𝓝 (G L' - 0)) :=
        tendsto_const_nhds.sub hG_bot
      have hev : (fun a ↦ ∫ y in a..L', g y) =ᶠ[atBot] fun a ↦ G L' - G a := by
        filter_upwards [Iio_mem_atBot L'] with a ha using hsub a ha
      simpa only [sub_zero] using tendsto_nhds_unique ht1 (ht2.congr' hev.symm)
    | succ n ih =>
      intro L' hL' hcard
      by_cases hne : (F.filter (· < L')).Nonempty
      · set m : ℝ := (F.filter (· < L')).max' hne
        have hm_mem : m ∈ F.filter (· < L') := Finset.max'_mem _ hne
        have hm_lt : m < L' := (Finset.mem_filter.mp hm_mem).2
        have hsub_card : (F.filter (· < m)).card ≤ n := by
          have hss : F.filter (· < m) ⊆ (F.filter (· < L')).erase m := by
            intro x hx
            rw [Finset.mem_erase, Finset.mem_filter]
            have hx' := Finset.mem_filter.mp hx
            exact ⟨hx'.2.ne, hx'.1, hx'.2.trans hm_lt⟩
          have h1 := Finset.card_le_card hss
          rw [Finset.card_erase_of_mem hm_mem] at h1
          omega
        have hleft : ∫ y in Iic m, g y = G m := ih m (hm_lt.le.trans hL') hsub_card
        have hmid : ∫ y in m..L', g y = G L' - G m := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hm_lt.le
            (hG_cont.mono (Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr hL')))
            (fun y hy ↦ hG_deriv y (lt_of_lt_of_le hy.2 hL') fun hF ↦ ?_)
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hm_lt.le).mpr
              (hg_int.mono_set (Ioc_subset_Iic_self.trans (Iic_subset_Iic.mpr hL'))))
          have hle : y ≤ m := Finset.le_max' _ y (Finset.mem_filter.mpr ⟨hF, hy.2⟩)
          exact hy.1.not_ge hle
        have hadd := intervalIntegral.integral_Iic_sub_Iic
          (hg_int.mono_set (Iic_subset_Iic.mpr (hm_lt.le.trans hL')))
          (hg_int.mono_set (Iic_subset_Iic.mpr hL'))
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact ih L' hL' (by rw [hne]; simp)
  exact haux (F.filter (· < L)).card L le_rfl le_rfl

/-- Existence of a threshold $L \in \mathbb{R}$ with $\overline{r}(L) = \theta$. -/
theorem exists_weightCumul_eq {r : ℝ → ℝ} {r_pos θ : ℝ}
    (hrc : Continuous r) (hr_nonneg : ∀ x, 0 ≤ r x)
    (hr_top : Tendsto r atTop (𝓝 r_pos)) (hr_pos_gt : 0 < r_pos)
    (hr_int : ∀ x, IntegrableOn r (Iic x)) (hθ : 0 < θ) :
    ∃ L : ℝ, weightCumul r L = θ := by
  have hR_cont : Continuous (weightCumul r) :=
    continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_weightCumul hrc hr_int y).continuousAt
  have hR_bot : Tendsto (weightCumul r) atBot (𝓝 0) := tendsto_weightCumul_atBot
  have hR_top : Tendsto (weightCumul r) atTop atTop :=
    tendsto_weightCumul_atTop hr_nonneg hr_int hr_top hr_pos_gt
  obtain ⟨a, ha⟩ := eventually_atBot.mp (hR_bot.eventually (Iio_mem_nhds hθ))
  obtain ⟨b, hb⟩ := eventually_atTop.mp (hR_top.eventually (Ici_mem_atTop θ))
  have hR_mono : Monotone (weightCumul r) := monotone_weightCumul hr_nonneg hr_int
  have hab : a ≤ b := by
    by_contra hba
    have h1 : weightCumul r b ≤ weightCumul r a := hR_mono (lt_of_not_ge hba).le
    linarith [ha a le_rfl, hb b le_rfl]
  obtain ⟨L, _, hL⟩ := intermediate_value_Icc hab hR_cont.continuousOn
    ⟨(ha a le_rfl).le, hb b le_rfl⟩
  exact ⟨L, hL⟩

/-- Uniform bound on $\overline{\overline{r}}$ over $(-\infty, L]$ when
$\overline{r}(L) = \theta$. -/
private lemma weightDoubleCumul_le_on_Iic_of_eq {r : ℝ → ℝ} {C₁ θ L : ℝ}
    (hr_nonneg : ∀ x, 0 ≤ r x) (hr_int : ∀ x, IntegrableOn r (Iic x))
    (hC₁ : 0 ≤ C₁)
    (hr_growth : ∀ x, weightDoubleCumul r x ≤ C₁ * max 1 (weightCumul r x ^ 2) * r x)
    (hL : weightCumul r L = θ) :
    ∀ y ∈ Iic L, weightDoubleCumul r y ≤ C₁ * max 1 (θ ^ 2) * r y := by
  intro y hy
  have hR1_le : weightCumul r y ≤ θ := hL ▸ monotone_weightCumul hr_nonneg hr_int hy
  have hR1_nn : 0 ≤ weightCumul r y := weightCumul_nonneg hr_nonneg y
  have hsq_le : weightCumul r y ^ 2 ≤ θ ^ 2 := by nlinarith
  calc weightDoubleCumul r y
      ≤ C₁ * max 1 (weightCumul r y ^ 2) * r y := hr_growth y
    _ ≤ C₁ * max 1 (θ ^ 2) * r y := by
        gcongr
        exact hr_nonneg y

/-- Boundary decay $\lim_{y \to -\infty} \varphi(y)^2 \overline{r}(y) = 0$ for an antitone
nonnegative function with $\varphi^2 r \in L^1(\mathbb{R})$. -/
private lemma tendsto_sq_mul_weightCumul_atBot {r φ : ℝ → ℝ}
    (hr_nonneg : ∀ x, 0 ≤ r x) (hr_int : ∀ x, IntegrableOn r (Iic x))
    (hφ_anti : Antitone φ) (hφ_nonneg : ∀ x, 0 ≤ φ x)
    (hφ2_r_int : Integrable (fun x ↦ φ x ^ 2 * r x)) :
    Tendsto (fun y ↦ φ y ^ 2 * weightCumul r y) atBot (𝓝 0) := by
  have hbound : ∀ y, 0 ≤ φ y ^ 2 * weightCumul r y ∧
      φ y ^ 2 * weightCumul r y ≤ ∫ z in Iic y, φ z ^ 2 * r z := by
    intro y
    refine ⟨mul_nonneg (sq_nonneg _) (weightCumul_nonneg hr_nonneg y), ?_⟩
    have hpt : ∀ z ∈ Iic y, φ y ^ 2 * r z ≤ φ z ^ 2 * r z := fun z hz ↦ by
      have hle : φ y ≤ φ z := hφ_anti hz
      have hnn : 0 ≤ φ y := hφ_nonneg y
      exact mul_le_mul_of_nonneg_right (by nlinarith) (hr_nonneg z)
    calc φ y ^ 2 * weightCumul r y
        = ∫ z in Iic y, φ y ^ 2 * r z := by
          rw [weightCumul_apply, integral_const_mul (φ y ^ 2) r]
      _ ≤ ∫ z in Iic y, φ z ^ 2 * r z :=
          setIntegral_mono_on ((hr_int y).const_mul (φ y ^ 2)) hφ2_r_int.integrableOn
            measurableSet_Iic hpt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_integral_Iic_zero tendsto_id) (fun y ↦ (hbound y).1) (fun y ↦ (hbound y).2)

/-- Pointwise quadratic lower bound used to absorb the cross term in the antitone weighted Nash
integration by parts. -/
private lemma pointwise_quad_nash_Iic {r φ : ℝ → ℝ}
    (hr_mono : Monotone r) (hrc : Continuous r) (hr_nonneg : ∀ x, 0 ≤ r x)
    (hr_int : ∀ x, IntegrableOn r (Iic x))
    (hR_int : ∀ x, IntegrableOn (weightCumul r) (Iic x)) (y : ℝ) :
    (1 / 8 : ℝ) * (φ y ^ 2 * r y) ≤
      deriv φ y ^ 2 * weightDoubleCumul r y +
        (1 / 4 : ℝ) * ((2 * φ y * deriv φ y) * weightCumul r y) +
        (1 / 4 : ℝ) * (φ y ^ 2 * r y) := by
  have hR2_nonneg : 0 ≤ weightDoubleCumul r y := weightDoubleCumul_nonneg hr_nonneg y
  have hry_nonneg : 0 ≤ r y := hr_nonneg y
  have hcmp := weightCumul_sq_le_two_mul_self_mul_doubleCumul hr_mono hrc hr_nonneg hr_int
    hR_int y
  have hquad : 0 ≤ deriv φ y ^ 2 * weightDoubleCumul r y +
      (1 / 4 : ℝ) * ((2 * φ y * deriv φ y) * weightCumul r y) +
      (1 / 8 : ℝ) * (φ y ^ 2 * r y) := by
    rcases eq_or_lt_of_le hR2_nonneg with hR2_zero | hR2_pos
    · rw [← hR2_zero] at hcmp ⊢
      have hR1_zero : weightCumul r y = 0 := by nlinarith [sq_nonneg (weightCumul r y)]
      rw [hR1_zero]
      have hnn : 0 ≤ φ y ^ 2 * r y := mul_nonneg (sq_nonneg _) hry_nonneg
      linarith
    · have hexp : deriv φ y ^ 2 * weightDoubleCumul r y +
          (1 / 4 : ℝ) * ((2 * φ y * deriv φ y) * weightCumul r y) +
          (1 / 8 : ℝ) * (φ y ^ 2 * r y) =
          ((deriv φ y * weightDoubleCumul r y + (1 / 4 : ℝ) * (φ y * weightCumul r y)) ^ 2 +
            (1 / 16 : ℝ) * φ y ^ 2 * (2 * r y * weightDoubleCumul r y - weightCumul r y ^ 2)) /
            weightDoubleCumul r y := by
        field_simp [hR2_pos.ne']
        ring
      rw [hexp]
      exact div_nonneg (add_nonneg (sq_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith))) hR2_pos.le
  linarith

/-- Integrability of the weighted gradient and cross terms on $(-\infty, L]$. -/
private lemma integrableOn_nash_Iic_terms {r φ : ℝ → ℝ} {C₁ θ L : ℝ}
    (hr_mono : Monotone r) (hrc : Continuous r) (hr_nonneg : ∀ x, 0 ≤ r x)
    (hr_int : ∀ x, IntegrableOn r (Iic x))
    (hR_int : ∀ x, IntegrableOn (weightCumul r) (Iic x))
    (hC₁ : 0 ≤ C₁) (hR2_le : ∀ y ∈ Iic L, weightDoubleCumul r y ≤ C₁ * max 1 (θ ^ 2) * r y)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) (hφ_cont : Continuous φ)
    (hφ2_r_int : Integrable (fun x ↦ φ x ^ 2 * r x))
    (hφ'2_r_int : Integrable (fun x ↦ deriv φ x ^ 2 * r x)) :
    IntegrableOn (fun y ↦ deriv φ y ^ 2 * weightDoubleCumul r y) (Iic L) ∧
      IntegrableOn (fun y ↦ (2 * φ y * deriv φ y) * weightCumul r y) (Iic L) := by
  have hR_cont : Continuous (weightCumul r) :=
    continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_weightCumul hrc hr_int y).continuousAt
  have hR2_cont : Continuous (weightDoubleCumul r) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_weightDoubleCumul hrc hr_int hR_int y).continuousAt
  have h1 : IntegrableOn (fun y ↦ deriv φ y ^ 2 * weightDoubleCumul r y) (Iic L) := by
    have hmeas : AEStronglyMeasurable (fun y ↦ deriv φ y ^ 2 * weightDoubleCumul r y)
        (volume.restrict (Iic L)) :=
      (((measurable_deriv φ).pow_const 2).mul hR2_cont.measurable).aestronglyMeasurable
    have hbd : ∀ y ∈ Iic L,
        ‖deriv φ y ^ 2 * weightDoubleCumul r y‖ ≤
          C₁ * max 1 (θ ^ 2) * (deriv φ y ^ 2 * r y) := fun y hy ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (weightDoubleCumul_nonneg hr_nonneg y))]
      calc deriv φ y ^ 2 * weightDoubleCumul r y
          ≤ deriv φ y ^ 2 * (C₁ * max 1 (θ ^ 2) * r y) :=
            mul_le_mul_of_nonneg_left (hR2_le y hy) (sq_nonneg _)
        _ = C₁ * max 1 (θ ^ 2) * (deriv φ y ^ 2 * r y) := by ring
    exact (hφ'2_r_int.integrableOn.const_mul (C₁ * max 1 (θ ^ 2))).mono' hmeas
      ((ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall hbd))
  have h2 : IntegrableOn (fun y ↦ (2 * φ y * deriv φ y) * weightCumul r y) (Iic L) := by
    let K : ℝ := Real.sqrt (2 * C₁ * max 1 (θ ^ 2))
    have hK_nn : 0 ≤ K := Real.sqrt_nonneg _
    have hR1_le_K_r : ∀ y ∈ Iic L, weightCumul r y ≤ K * r y := fun y hy ↦ by
      have hcmp := weightCumul_sq_le_two_mul_self_mul_doubleCumul hr_mono hrc hr_nonneg hr_int
        hR_int y
      have hK_sq : K ^ 2 = 2 * C₁ * max 1 (θ ^ 2) := by
        refine Real.sq_sqrt ?_
        have h1 : (0 : ℝ) ≤ max 1 (θ ^ 2) := le_trans zero_le_one (le_max_left _ _)
        positivity
      have hsq : weightCumul r y ^ 2 ≤ (K * r y) ^ 2 := by
        calc weightCumul r y ^ 2
            ≤ 2 * r y * weightDoubleCumul r y := hcmp
          _ ≤ 2 * r y * (C₁ * max 1 (θ ^ 2) * r y) :=
              mul_le_mul_of_nonneg_left (hR2_le y hy) (by linarith [hr_nonneg y])
          _ = (K * r y) ^ 2 := by rw [mul_pow, hK_sq]; ring
      nlinarith [weightCumul_nonneg hr_nonneg y, mul_nonneg hK_nn (hr_nonneg y)]
    have hmeas : AEStronglyMeasurable (fun y ↦ (2 * φ y * deriv φ y) * weightCumul r y)
        (volume.restrict (Iic L)) :=
      ((((measurable_const.mul hφ_cont.measurable).mul (measurable_deriv φ)).mul
        hR_cont.measurable)).aestronglyMeasurable
    have hbd : ∀ y ∈ Iic L,
        ‖(2 * φ y * deriv φ y) * weightCumul r y‖ ≤
          K * (φ y ^ 2 * r y + deriv φ y ^ 2 * r y) := fun y hy ↦ by
      have h2ab : 2 * φ y * |deriv φ y| ≤ φ y ^ 2 + deriv φ y ^ 2 := by
        nlinarith [sq_nonneg (φ y - |deriv φ y|), sq_abs (deriv φ y)]
      calc ‖(2 * φ y * deriv φ y) * weightCumul r y‖
          = (2 * φ y * |deriv φ y|) * weightCumul r y := by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num),
              abs_of_nonneg (hφ_nonneg y), abs_of_nonneg (weightCumul_nonneg hr_nonneg y)]
        _ ≤ (2 * φ y * |deriv φ y|) * (K * r y) :=
            mul_le_mul_of_nonneg_left (hR1_le_K_r y hy)
              (mul_nonneg (mul_nonneg (by norm_num) (hφ_nonneg y)) (abs_nonneg _))
        _ ≤ (φ y ^ 2 + deriv φ y ^ 2) * (K * r y) :=
            mul_le_mul_of_nonneg_right h2ab (mul_nonneg hK_nn (hr_nonneg y))
        _ = K * (φ y ^ 2 * r y + deriv φ y ^ 2 * r y) := by ring
    exact ((hφ2_r_int.integrableOn.add hφ'2_r_int.integrableOn).const_mul K).mono' hmeas
      ((ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall hbd))
  exact ⟨h1, h2⟩

/-- Elementary mass-splitting inequality $2\theta u^2 + u M_2 \le \frac{2}{\theta}(M_1 + M_2)^2$
when $u \theta \le M_1$. -/
private lemma mass_split_nash_bound {θ u M₁ M₂ : ℝ} (hθ : 0 < θ) (hu : 0 ≤ u)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hu_le : u * θ ≤ M₁) :
    2 * θ * u ^ 2 + u * M₂ ≤ (2 / θ) * (M₁ + M₂) ^ 2 := by
  have h1 : 2 * θ * u ^ 2 ≤ (2 / θ) * M₁ ^ 2 := by
    have hmul : θ * u ≤ M₁ := by linarith
    have hnn : 0 ≤ θ * u := mul_nonneg hθ.le hu
    calc 2 * θ * u ^ 2 = (2 / θ) * (θ * u) ^ 2 := by field_simp [hθ.ne']
      _ ≤ (2 / θ) * M₁ ^ 2 := by gcongr
  have h2 : u * M₂ ≤ (1 / θ) * M₁ * M₂ := by
    have hu_le' : u ≤ (1 / θ) * M₁ := by
      rw [one_div, inv_mul_eq_div]
      exact (le_div_iff₀ hθ).mpr hu_le
    exact mul_le_mul_of_nonneg_right hu_le' hM₂
  have hdiff : (2 / θ) * (M₁ + M₂) ^ 2 - ((2 / θ) * M₁ ^ 2 + (1 / θ) * M₁ * M₂) =
      (1 / θ) * (3 * M₁ * M₂ + 2 * M₂ ^ 2) := by
    field_simp [hθ.ne']
    ring
  have hpos : 0 ≤ (1 / θ) * (3 * M₁ * M₂ + 2 * M₂ ^ 2) :=
    mul_nonneg (one_div_nonneg.mpr hθ.le) (by nlinarith)
  linarith

/-- **Weighted Nash inequality for continuous piecewise-differentiable antitone functions**:
extends `weighted_nash_antitone` to any continuous antitone nonnegative $\varphi$ differentiable
outside a finite set $F$. -/
theorem weighted_nash_antitone_piecewise {r φ : ℝ → ℝ} {r_pos C₁ θ : ℝ}
    (hr_mono : Monotone r) (hrc : Continuous r) (hr_nonneg : ∀ x, 0 ≤ r x)
    (hr_top : Tendsto r atTop (𝓝 r_pos)) (hr_pos_gt : 0 < r_pos)
    (hr_int₀ : IntegrableOn r (Iic 0))
    (hR_int : ∀ x, IntegrableOn (weightCumul r) (Iic x))
    (hC₁ : 0 ≤ C₁)
    (hr_growth : ∀ x, weightDoubleCumul r x ≤ C₁ * max 1 (weightCumul r x ^ 2) * r x)
    (hθ : 0 < θ)
    (hφ_anti : Antitone φ) (hφ_nonneg : ∀ x, 0 ≤ φ x)
    (hφ_cont : Continuous φ) (F : Finset ℝ)
    (hφ_diff : ∀ x ∉ (F : Set ℝ), DifferentiableAt ℝ φ x)
    (hφ_r_int : Integrable (fun x ↦ φ x * r x))
    (hφ2_r_int : Integrable (fun x ↦ φ x ^ 2 * r x))
    (hφ'2_r_int : Integrable (fun x ↦ deriv φ x ^ 2 * r x)) :
    ∫ x, φ x ^ 2 * r x ≤
      (2 / θ) * (∫ x, φ x * r x) ^ 2 +
        8 * C₁ * max 1 (θ ^ 2) * ∫ x, deriv φ x ^ 2 * r x := by
  have hr_int : ∀ x, IntegrableOn r (Iic x) := integrableOn_Iic_of_continuous hrc hr_int₀
  obtain ⟨L, hL⟩ := exists_weightCumul_eq hrc hr_nonneg hr_top hr_pos_gt hr_int hθ
  have hR2_le := weightDoubleCumul_le_on_Iic_of_eq hr_nonneg hr_int hC₁ hr_growth hL
  obtain ⟨hφ'2_R_int, hφ_deriv_R_int⟩ := integrableOn_nash_Iic_terms hr_mono hrc hr_nonneg hr_int
    hR_int hC₁ hR2_le hφ_nonneg hφ_cont hφ2_r_int hφ'2_r_int
  have hφ2_R_bot := tendsto_sq_mul_weightCumul_atBot hr_nonneg hr_int hφ_anti hφ_nonneg hφ2_r_int
  have hIBP : ∫ y in Iic L, (2 * φ y * deriv φ y) * weightCumul r y =
      φ L ^ 2 * θ - ∫ y in Iic L, φ y ^ 2 * r y := by
    have hR_cont : Continuous (weightCumul r) :=
      continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_weightCumul hrc hr_int y).continuousAt
    have hderiv_prod : ∀ y ∈ Iio L, y ∉ (F : Set ℝ) →
        HasDerivAt (fun z ↦ φ z ^ 2 * weightCumul r z)
          ((2 * φ y * deriv φ y) * weightCumul r y + φ y ^ 2 * r y) y := by
      intro y _ hyF
      have hd : HasDerivAt (fun z ↦ φ z ^ 2) (2 * φ y * deriv φ y) y := by
        have hsq : (fun z ↦ φ z ^ 2) = fun z ↦ φ z * φ z := funext fun z ↦ sq _
        rw [hsq]
        exact ((hφ_diff y hyF).hasDerivAt.mul (hφ_diff y hyF).hasDerivAt).congr_deriv (by ring)
      exact hd.mul (hasDerivAt_weightCumul hrc hr_int y)
    have hG_cont : Continuous (fun z ↦ φ z ^ 2 * weightCumul r z) := (hφ_cont.pow 2).mul hR_cont
    have hsum_int : IntegrableOn
        (fun y ↦ (2 * φ y * deriv φ y) * weightCumul r y + φ y ^ 2 * r y) (Iic L) :=
      hφ_deriv_R_int.add hφ2_r_int.integrableOn
    have hftc := integral_Iic_of_hasDerivAt_compl_finset F
      hG_cont.continuousOn hφ2_R_bot hsum_int hderiv_prod
    rw [integral_add hφ_deriv_R_int hφ2_r_int.integrableOn, hL] at hftc
    linarith
  have hbound_Iic : (1 / 8 : ℝ) * (∫ y in Iic L, φ y ^ 2 * r y) ≤
      (∫ y in Iic L, deriv φ y ^ 2 * weightDoubleCumul r y) + (1 / 4 : ℝ) * θ * φ L ^ 2 := by
    have h12 : IntegrableOn (fun y ↦ deriv φ y ^ 2 * weightDoubleCumul r y +
        (1 / 4 : ℝ) * ((2 * φ y * deriv φ y) * weightCumul r y)) (Iic L) :=
      hφ'2_R_int.add (hφ_deriv_R_int.const_mul (1 / 4 : ℝ))
    have h3 : IntegrableOn (fun y ↦ (1 / 4 : ℝ) * (φ y ^ 2 * r y)) (Iic L) :=
      hφ2_r_int.integrableOn.const_mul (1 / 4 : ℝ)
    have hint_mono : ∫ y in Iic L, (1 / 8 : ℝ) * (φ y ^ 2 * r y) ≤
        ∫ y in Iic L, (deriv φ y ^ 2 * weightDoubleCumul r y +
          (1 / 4 : ℝ) * ((2 * φ y * deriv φ y) * weightCumul r y) +
          (1 / 4 : ℝ) * (φ y ^ 2 * r y)) :=
      setIntegral_mono_on (hφ2_r_int.integrableOn.const_mul (1 / 8 : ℝ)) (h12.add h3)
        measurableSet_Iic fun y _ ↦
          pointwise_quad_nash_Iic hr_mono hrc hr_nonneg hr_int hR_int y
    rw [integral_const_mul, integral_add h12 h3,
      integral_add hφ'2_R_int (hφ_deriv_R_int.const_mul (1 / 4 : ℝ)),
      integral_const_mul, integral_const_mul, hIBP] at hint_mono
    linarith
  have hbound_Ioi : ∫ y in Ioi L, φ y ^ 2 * r y ≤ φ L * ∫ y in Ioi L, φ y * r y := by
    calc ∫ y in Ioi L, φ y ^ 2 * r y
        ≤ ∫ y in Ioi L, φ L * (φ y * r y) :=
          setIntegral_mono_on hφ2_r_int.integrableOn (hφ_r_int.integrableOn.const_mul (φ L))
            measurableSet_Ioi fun y hy ↦ by
              have hle : φ y ≤ φ L := hφ_anti (le_of_lt hy)
              nlinarith [mul_nonneg (hφ_nonneg y) (hr_nonneg y)]
      _ = φ L * ∫ y in Ioi L, φ y * r y := integral_const_mul (φ L) _
  have hφL_bound : φ L * θ ≤ ∫ y in Iic L, φ y * r y := by
    calc φ L * θ = ∫ y in Iic L, φ L * r y := by
          rw [← hL, weightCumul_apply, ← integral_const_mul (φ L) r]
      _ ≤ ∫ y in Iic L, φ y * r y :=
          setIntegral_mono_on ((hr_int L).const_mul (φ L)) hφ_r_int.integrableOn
            measurableSet_Iic fun y hy ↦ mul_le_mul_of_nonneg_right (hφ_anti hy) (hr_nonneg y)
  have hR2_bound : ∫ y in Iic L, deriv φ y ^ 2 * weightDoubleCumul r y ≤
      C₁ * max 1 (θ ^ 2) * ∫ y, deriv φ y ^ 2 * r y := by
    have hIic_r : ∫ y in Iic L, deriv φ y ^ 2 * r y ≤ ∫ y, deriv φ y ^ 2 * r y := by
      have hnn : 0 ≤ ∫ y in Ioi L, deriv φ y ^ 2 * r y :=
        setIntegral_nonneg measurableSet_Ioi fun y _ ↦ mul_nonneg (sq_nonneg _) (hr_nonneg y)
      have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := L)
        hφ'2_r_int.integrableOn hφ'2_r_int.integrableOn
      linarith
    have hcm : 0 ≤ C₁ * max 1 (θ ^ 2) :=
      mul_nonneg hC₁ (le_trans zero_le_one (le_max_left _ _))
    calc ∫ y in Iic L, deriv φ y ^ 2 * weightDoubleCumul r y
        ≤ ∫ y in Iic L, C₁ * max 1 (θ ^ 2) * (deriv φ y ^ 2 * r y) :=
          setIntegral_mono_on hφ'2_R_int (hφ'2_r_int.integrableOn.const_mul _)
            measurableSet_Iic fun y hy ↦ by
              calc deriv φ y ^ 2 * weightDoubleCumul r y
                  ≤ deriv φ y ^ 2 * (C₁ * max 1 (θ ^ 2) * r y) :=
                    mul_le_mul_of_nonneg_left (hR2_le y hy) (sq_nonneg _)
                _ = C₁ * max 1 (θ ^ 2) * (deriv φ y ^ 2 * r y) := by ring
      _ = C₁ * max 1 (θ ^ 2) * ∫ y in Iic L, deriv φ y ^ 2 * r y := integral_const_mul _ _
      _ ≤ C₁ * max 1 (θ ^ 2) * ∫ y, deriv φ y ^ 2 * r y := mul_le_mul_of_nonneg_left hIic_r hcm
  have hM_split : (∫ y in Iic L, φ y * r y) + (∫ y in Ioi L, φ y * r y) = ∫ y, φ y * r y :=
    intervalIntegral.integral_Iic_add_Ioi (b := L) hφ_r_int.integrableOn hφ_r_int.integrableOn
  have hcomb_mass := mass_split_nash_bound (M₁ := ∫ y in Iic L, φ y * r y)
    (M₂ := ∫ y in Ioi L, φ y * r y) hθ (hφ_nonneg L)
    (setIntegral_nonneg measurableSet_Iic fun y _ ↦ mul_nonneg (hφ_nonneg y) (hr_nonneg y))
    (setIntegral_nonneg measurableSet_Ioi fun y _ ↦ mul_nonneg (hφ_nonneg y) (hr_nonneg y))
    hφL_bound
  rw [hM_split] at hcomb_mass
  have hsplit_L2 : (∫ y in Iic L, φ y ^ 2 * r y) + (∫ y in Ioi L, φ y ^ 2 * r y) =
      ∫ y, φ y ^ 2 * r y :=
    intervalIntegral.integral_Iic_add_Ioi (b := L) hφ2_r_int.integrableOn hφ2_r_int.integrableOn
  linarith

/-- **Weighted Nash inequality for antitone functions**: if $r \ge 0$ is monotone increasing,
continuous, tends to $r_+ > 0$ at $+\infty$, satisfies $r \in L^1(\mathbb{R}_-)$,
$\overline{r} \in L^1_{\mathrm{loc}-}$, and
$$\overline{\overline{r}}(x) \le C_1 \max(1, \overline{r}(x)^2) r(x)$$
for all $x \in \mathbb{R}$, then for any $\theta > 0$ and any antitone $C^1$ nonnegative function
$\varphi$ with $\varphi r, \varphi^2 r, (\varphi')^2 r \in L^1(\mathbb{R})$,
$$\int_{\mathbb{R}} \varphi(x)^2 r(x)\,dx
  \le \frac{2}{\theta} \Bigl(\int_{\mathbb{R}} \varphi(x) r(x)\,dx\Bigr)^2
    + 8 C_1 \max(1, \theta^2) \int_{\mathbb{R}} \varphi'(x)^2 r(x)\,dx.$$ -/
theorem weighted_nash_antitone {r φ : ℝ → ℝ} {r_pos C₁ θ : ℝ}
    (hr_mono : Monotone r) (hrc : Continuous r) (hr_nonneg : ∀ x, 0 ≤ r x)
    (hr_top : Tendsto r atTop (𝓝 r_pos)) (hr_pos_gt : 0 < r_pos)
    (hr_int₀ : IntegrableOn r (Iic 0))
    (hR_int : ∀ x, IntegrableOn (weightCumul r) (Iic x))
    (hC₁ : 0 ≤ C₁)
    (hr_growth : ∀ x, weightDoubleCumul r x ≤ C₁ * max 1 (weightCumul r x ^ 2) * r x)
    (hθ : 0 < θ)
    (hφ_anti : Antitone φ) (hφ_nonneg : ∀ x, 0 ≤ φ x)
    (hφ_c1 : ContDiff ℝ 1 φ)
    (hφ_r_int : Integrable (fun x ↦ φ x * r x))
    (hφ2_r_int : Integrable (fun x ↦ φ x ^ 2 * r x))
    (hφ'2_r_int : Integrable (fun x ↦ deriv φ x ^ 2 * r x)) :
    ∫ x, φ x ^ 2 * r x ≤
      (2 / θ) * (∫ x, φ x * r x) ^ 2 +
        8 * C₁ * max 1 (θ ^ 2) * ∫ x, deriv φ x ^ 2 * r x :=
  weighted_nash_antitone_piecewise hr_mono hrc hr_nonneg hr_top hr_pos_gt hr_int₀ hR_int hC₁
    hr_growth hθ hφ_anti hφ_nonneg hφ_c1.continuous ∅
    (fun x _ ↦ hφ_c1.differentiable one_ne_zero x) hφ_r_int hφ2_r_int hφ'2_r_int

end WeightedNashAntitone

/-! ### 3. One-dimensional weighted decreasing rearrangement and Pólya–Szegő -/

section WeightedRearrangement

/-- Weighted superlevel mass
$m_r(\{x : \varphi(x) > t\}) = \int_{\{x : \varphi(x) > t\}} r(x)\,dx$. -/
def weightSuperlevelMass (r φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in {x : ℝ | t < φ x}, r x

/-- Definitional expansion of `TauCeti.PDE.weightSuperlevelMass`. -/
theorem weightSuperlevelMass_def (r φ : ℝ → ℝ) :
    weightSuperlevelMass r φ = fun t ↦ ∫ x in {x : ℝ | t < φ x}, r x := rfl

/-- Pointwise evaluation of `TauCeti.PDE.weightSuperlevelMass`. -/
@[simp, grind =]
theorem weightSuperlevelMass_apply (r φ : ℝ → ℝ) (t : ℝ) :
    weightSuperlevelMass r φ t = ∫ x in {x : ℝ | t < φ x}, r x := rfl

/-- One-dimensional weighted decreasing rearrangement $\varphi^*(x)$ defined via the
layer-cake representation: $\varphi^*(x) = \sup \{t > 0 : \overline{r}(x) < m_r(\{\varphi > t\})\}$
when the set is nonempty (and $0$ otherwise). -/
def weightedDecreasingRearr (r φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ weightCumul r x < weightSuperlevelMass r φ t}

/-- Definitional expansion of `TauCeti.PDE.weightedDecreasingRearr`. -/
theorem weightedDecreasingRearr_def (r φ : ℝ → ℝ) :
    weightedDecreasingRearr r φ =
      fun x ↦ sSup {t : ℝ | 0 ≤ t ∧ weightCumul r x < weightSuperlevelMass r φ t} := rfl

/-- Pointwise evaluation of `TauCeti.PDE.weightedDecreasingRearr`. -/
@[simp, grind =]
theorem weightedDecreasingRearr_apply (r φ : ℝ → ℝ) (x : ℝ) :
    weightedDecreasingRearr r φ x =
      sSup {t : ℝ | 0 ≤ t ∧ weightCumul r x < weightSuperlevelMass r φ t} := rfl

/-- Nonnegativity of `TauCeti.PDE.weightedDecreasingRearr`: since every element of the
defining set is nonnegative and `Real.sSup_nonneg` yields `0 ≤ sSup S` whenever `∀ x ∈ S, 0 ≤ x`
(including the empty set, where `sSup ∅ = 0`). -/
theorem weightedDecreasingRearr_nonneg (r φ : ℝ → ℝ) (x : ℝ) :
    0 ≤ weightedDecreasingRearr r φ x := by
  rw [weightedDecreasingRearr_apply]
  exact Real.sSup_nonneg fun _ ht ↦ ht.1

/-- `TauCeti.PDE.weightedDecreasingRearr r φ` is antitone when $r \ge 0$ is integrable on every
$(-\infty, x]$ and $\varphi$ is bounded above. -/
theorem antitone_weightedDecreasingRearr {r φ : ℝ → ℝ} (hr_nonneg : ∀ x, 0 ≤ r x)
    (hr_int : ∀ x, IntegrableOn r (Iic x)) (hφ_bdd : BddAbove (range φ)) :
    Antitone (weightedDecreasingRearr r φ) := by
  intro x y hxy
  rw [weightedDecreasingRearr_apply, weightedDecreasingRearr_apply]
  set Sx : Set ℝ := {t : ℝ | 0 ≤ t ∧ weightCumul r x < weightSuperlevelMass r φ t}
  set Sy : Set ℝ := {t : ℝ | 0 ≤ t ∧ weightCumul r y < weightSuperlevelMass r φ t}
  rcases Sy.eq_empty_or_nonempty with hSy_emp | hSy_ne
  · rw [hSy_emp, Real.sSup_empty]
    exact Real.sSup_nonneg fun _ ht ↦ ht.1
  · have hsub : Sy ⊆ Sx := fun t ht ↦
      ⟨ht.1, lt_of_le_of_lt (monotone_weightCumul hr_nonneg hr_int hxy) ht.2⟩
    obtain ⟨M, hM⟩ := hφ_bdd
    have hbdd : BddAbove Sx := by
      refine ⟨max M 0, fun t ht ↦ ?_⟩
      by_contra hgt
      have hMt : M < t := lt_of_le_of_lt (le_max_left M 0) (not_le.mp hgt)
      have hemp : {z : ℝ | t < φ z} = ∅ := by
        ext z
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact (hM (mem_range_self z)).trans hMt.le
      have h0 : weightSuperlevelMass r φ t = 0 := by simp [weightSuperlevelMass_apply, hemp]
      have hRx_nn : 0 ≤ weightCumul r x := weightCumul_nonneg hr_nonneg x
      linarith [ht.2]
    exact csSup_le_csSup hbdd hSy_ne hsub

/-- Characterization of strict superlevel sets of `TauCeti.PDE.weightedDecreasingRearr`:
for $t \ge 0$ and $r \ge 0$ continuous with $r \in L^1_{\mathrm{loc}-}$,
if $m_r(\{\varphi > \cdot\})$ is antitone (e.g. $r \ge 0$), then
`t < weightedDecreasingRearr r φ x ↔ ∃ s > t, weightCumul r x < weightSuperlevelMass r φ s`. -/
theorem lt_weightedDecreasingRearr_iff {r φ : ℝ → ℝ} (hr_nonneg : ∀ x, 0 ≤ r x)
    (hφ_bdd : BddAbove (range φ)) {x t : ℝ} (ht : 0 ≤ t) :
    t < weightedDecreasingRearr r φ x ↔
      ∃ s > t, weightCumul r x < weightSuperlevelMass r φ s := by
  rw [weightedDecreasingRearr_apply]
  set S : Set ℝ := {s : ℝ | 0 ≤ s ∧ weightCumul r x < weightSuperlevelMass r φ s}
  obtain ⟨M, hM⟩ := hφ_bdd
  have hbdd : BddAbove S := by
    refine ⟨max M 0, fun s hs ↦ ?_⟩
    by_contra hgt
    have hMs : M < s := lt_of_le_of_lt (le_max_left M 0) (not_le.mp hgt)
    have hemp : {z : ℝ | s < φ z} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (hM (mem_range_self z)).trans hMs.le
    have h0 : weightSuperlevelMass r φ s = 0 := by simp [weightSuperlevelMass_apply, hemp]
    have hRx_nn : 0 ≤ weightCumul r x := weightCumul_nonneg hr_nonneg x
    linarith [hs.2]
  constructor
  · intro hlt
    rcases S.eq_empty_or_nonempty with hS_emp | hS_ne
    · rw [hS_emp, Real.sSup_empty] at hlt
      linarith
    · obtain ⟨s, hs, hts⟩ := (lt_csSup_iff hbdd hS_ne).mp hlt
      exact ⟨s, hts, hs.2⟩
  · rintro ⟨s, hts, hs⟩
    have hs_mem : s ∈ S := ⟨ht.trans hts.le, hs⟩
    exact lt_of_lt_of_le hts (le_csSup hbdd hs_mem)

/-- Right-continuity of `t ↦ weightSuperlevelMass r φ t` whenever $r \ge 0$ is integrable
on $\{x : t/2 < \varphi(x)\}$. -/
theorem continuousWithinAt_weightSuperlevelMass_right {r φ : ℝ → ℝ}
    (hr_nonneg : ∀ x, 0 ≤ r x) (hr_meas : Measurable r) (hφ_meas : Measurable φ)
    {t : ℝ} (ht : 0 < t)
    (hdom : IntegrableOn r {x : ℝ | t / 2 < φ x}) :
    ContinuousWithinAt (weightSuperlevelMass r φ) (Ioi t) t := by
  have heq : weightSuperlevelMass r φ = fun s ↦ ∫ x, {y : ℝ | s < φ y}.indicator r x := by
    ext s
    rw [weightSuperlevelMass_apply,
      integral_indicator (measurableSet_lt measurable_const hφ_meas)]
  rw [ContinuousWithinAt, heq]
  refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ {y : ℝ | t / 2 < φ y}.indicator r x) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s _
    exact (hr_meas.indicator (measurableSet_lt measurable_const hφ_meas)).aestronglyMeasurable
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : t / 2 < t))] with s hs
    filter_upwards with x
    by_cases hsx : s < φ x
    · have htx : t / 2 < φ x := hs.trans hsx
      rw [indicator_of_mem hsx, indicator_of_mem htx, Real.norm_of_nonneg (hr_nonneg x)]
    · rw [indicator_of_notMem hsx, norm_zero]
      exact indicator_nonneg (fun y _ ↦ hr_nonneg y) x
  · exact (integrable_indicator_iff (measurableSet_lt measurable_const hφ_meas)).mpr hdom
  · filter_upwards with x
    by_cases htx : t < φ x
    · have hev : (fun s ↦ {y : ℝ | s < φ y}.indicator r x) =ᶠ[𝓝[Ioi t] t]
          fun _ ↦ {y : ℝ | t < φ y}.indicator r x := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htx)] with s (hs : s < φ x)
        rw [indicator_of_mem hs, indicator_of_mem htx]
      exact tendsto_const_nhds.congr' hev.symm
    · have hev : (fun s ↦ {y : ℝ | s < φ y}.indicator r x) =ᶠ[𝓝[Ioi t] t]
          fun _ ↦ {y : ℝ | t < φ y}.indicator r x := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
        have hns : ¬ s < φ x := fun h ↦ htx (hs.trans h)
        rw [indicator_of_notMem hns, indicator_of_notMem htx]
      exact tendsto_const_nhds.congr' hev.symm

/-- Antitonicity of `t ↦ weightSuperlevelMass r φ t` on `(0, ∞)` when $r \ge 0$ and
superlevel sets have finite $r$-measure for $t > 0$. -/
theorem antitoneOn_weightSuperlevelMass {r φ : ℝ → ℝ}
    (hr_nonneg : ∀ x, 0 ≤ r x)
    (hdom : ∀ t > 0, IntegrableOn r {x : ℝ | t < φ x}) :
    AntitoneOn (weightSuperlevelMass r φ) (Ioi 0) := by
  intro s hs _ _ hst
  rw [weightSuperlevelMass_apply, weightSuperlevelMass_apply]
  exact setIntegral_mono_set (hdom s hs)
    (ae_of_all _ fun x ↦ hr_nonneg x)
    (Eventually.of_forall fun x (hx : _ < φ x) ↦ lt_of_le_of_lt hst hx)

/-- Exact characterization
`t < weightedDecreasingRearr r φ x ↔ weightCumul r x < weightSuperlevelMass r φ t`
for $t > 0$ under right-continuity of the superlevel mass. -/
theorem lt_weightedDecreasingRearr_iff_of_pos {r φ : ℝ → ℝ}
    (hr_nonneg : ∀ x, 0 ≤ r x) (hr_meas : Measurable r) (hφ_meas : Measurable φ)
    (hφ_bdd : BddAbove (range φ))
    (hdom : ∀ t > 0, IntegrableOn r {x : ℝ | t < φ x}) {x t : ℝ} (ht : 0 < t) :
    t < weightedDecreasingRearr r φ x ↔ weightCumul r x < weightSuperlevelMass r φ t := by
  rw [weightedDecreasingRearr_apply]
  set S : Set ℝ := {s : ℝ | 0 ≤ s ∧ weightCumul r x < weightSuperlevelMass r φ s}
  obtain ⟨M, hM⟩ := hφ_bdd
  have hbdd : BddAbove S := by
    refine ⟨max M 0, fun s hs ↦ ?_⟩
    by_contra hgt
    have hMs : M < s := lt_of_le_of_lt (le_max_left M 0) (not_le.mp hgt)
    have hemp : {z : ℝ | s < φ z} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (hM (mem_range_self z)).trans hMs.le
    have h0 : weightSuperlevelMass r φ s = 0 := by simp [weightSuperlevelMass_apply, hemp]
    have hRx_nn : 0 ≤ weightCumul r x := weightCumul_nonneg hr_nonneg x
    linarith [hs.2]
  have hcont : ContinuousWithinAt (weightSuperlevelMass r φ) (Ioi t) t :=
    continuousWithinAt_weightSuperlevelMass_right hr_nonneg hr_meas hφ_meas ht
      (hdom (t / 2) (by linarith))
  constructor
  · intro hlt
    rcases S.eq_empty_or_nonempty with hS_emp | hS_ne
    · rw [hS_emp, Real.sSup_empty] at hlt
      linarith
    · obtain ⟨s, hs, hts⟩ := (lt_csSup_iff hbdd hS_ne).mp hlt
      have hanti := antitoneOn_weightSuperlevelMass hr_nonneg hdom
      exact lt_of_lt_of_le hs.2 (hanti ht (ht.trans hts) hts.le)
  · intro hlt
    have hev : ∀ᶠ s in 𝓝[Ioi t] t, weightCumul r x < weightSuperlevelMass r φ s :=
      hcont.tendsto.eventually (Ioi_mem_nhds hlt)
    obtain ⟨s, hs, hts⟩ := (hev.and self_mem_nhdsWithin).exists
    have hs_mem : s ∈ S := ⟨(ht.trans hts).le, hs⟩
    exact lt_of_lt_of_le hts (le_csSup hbdd hs_mem)

/-- **Weighted equimeasurability of superlevel sets (`may2602`)**:
for any $t > 0$, $\int_{\{\varphi^* > t\}} r(x)\,dx = \int_{\{\varphi > t\}} r(x)\,dx$. -/
theorem weightSuperlevelMass_weightedDecreasingRearr_eq {r φ : ℝ → ℝ} {r_pos : ℝ}
    (hr_nonneg : ∀ x, 0 ≤ r x) (hrc : Continuous r)
    (hr_top : Tendsto r atTop (𝓝 r_pos)) (hr_pos_gt : 0 < r_pos)
    (hr_int₀ : IntegrableOn r (Iic 0))
    (hφ_meas : Measurable φ) (hφ_bdd : BddAbove (range φ))
    (hdom : ∀ t > 0, IntegrableOn r {x : ℝ | t < φ x}) {t : ℝ} (ht : 0 < t) :
    weightSuperlevelMass r (weightedDecreasingRearr r φ) t = weightSuperlevelMass r φ t := by
  have hr_int : ∀ x, IntegrableOn r (Iic x) := integrableOn_Iic_of_continuous hrc hr_int₀
  have hR_cont : Continuous (weightCumul r) :=
    continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_weightCumul hrc hr_int y).continuousAt
  have hR_bot : Tendsto (weightCumul r) atBot (𝓝 0) := tendsto_weightCumul_atBot
  have hR_top : Tendsto (weightCumul r) atTop atTop :=
    tendsto_weightCumul_atTop hr_nonneg hr_int hr_top hr_pos_gt
  have hR_mono : Monotone (weightCumul r) := monotone_weightCumul hr_nonneg hr_int
  have heq_set : {x : ℝ | t < weightedDecreasingRearr r φ x} =
      {x : ℝ | weightCumul r x < weightSuperlevelMass r φ t} := by
    ext x
    exact lt_weightedDecreasingRearr_iff_of_pos hr_nonneg hrc.measurable hφ_meas hφ_bdd hdom ht
  rw [weightSuperlevelMass_apply, heq_set]
  set m : ℝ := weightSuperlevelMass r φ t
  have hm_nn : 0 ≤ m :=
    setIntegral_nonneg (measurableSet_lt measurable_const hφ_meas) fun y _ ↦ hr_nonneg y
  rcases eq_or_lt_of_le hm_nn with hm_zero | hm_pos
  · have hemp : {x : ℝ | weightCumul r x < m} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      rw [← hm_zero]
      exact weightCumul_nonneg hr_nonneg x
    rw [hemp, setIntegral_empty, ← hm_zero]
  · obtain ⟨a, ha⟩ := eventually_atBot.mp (hR_bot.eventually (Iio_mem_nhds hm_pos))
    obtain ⟨b, hb⟩ := eventually_atTop.mp (hR_top.eventually (Ici_mem_atTop m))
    have hab : a ≤ b := by
      by_contra hba
      have h1 : weightCumul r b ≤ weightCumul r a := hR_mono (lt_of_not_ge hba).le
      linarith [ha a le_rfl, hb b le_rfl]
    obtain ⟨x₀, _, hx₀⟩ := intermediate_value_Icc hab hR_cont.continuousOn
      ⟨(ha a le_rfl).le, hb b le_rfl⟩
    set S : Set ℝ := {x : ℝ | m ≤ weightCumul r x}
    have hS_ne : S.Nonempty := ⟨x₀, hx₀.ge⟩
    have hS_bdd : BddBelow S := ⟨a, fun x (hx : m ≤ weightCumul r x) ↦ by
      by_contra hxa
      have h1 : weightCumul r x < m := ha x (lt_of_not_ge hxa).le
      linarith⟩
    set c : ℝ := sInf S
    have hS_closed : IsClosed S := isClosed_Ici.preimage hR_cont
    have hc_mem : c ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hc_eq : weightCumul r c = m := by
      refine le_antisymm ?_ hc_mem
      by_contra hgt
      have hlt : m < weightCumul r c := lt_of_not_ge hgt
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hR_cont.continuousAt
        (weightCumul r c - m) (sub_pos.mpr hlt)
      have hc_sub : m ≤ weightCumul r (c - δ / 2) := by
        have hd : dist (c - δ / 2) c < δ := by
          rw [Real.dist_eq, show c - δ / 2 - c = -(δ / 2) by ring, abs_neg,
            abs_of_pos (by linarith)]
          linarith
        have hdist := hδ hd
        rw [Real.dist_eq, abs_lt] at hdist
        linarith
      have hcs : c ≤ c - δ / 2 := csInf_le hS_bdd hc_sub
      linarith
    have hset_Iio : {x : ℝ | weightCumul r x < m} = Iio c := by
      ext x
      simp only [mem_ofPred_eq, mem_Iio]
      constructor
      · intro hx
        by_contra hcx
        exact absurd (hc_mem.trans (hR_mono (not_lt.mp hcx))) hx.not_ge
      · intro hx
        by_contra hmx
        exact absurd (csInf_le hS_bdd (not_lt.mp hmx)) hx.not_ge
    rw [hset_Iio, setIntegral_congr_set Iio_ae_eq_Iic, ← weightCumul_apply, hc_eq]

/-- **Weighted $L^p$ equimeasurability (`e.c624`)**: for any $p > 0$ and nonnegative measurable
$\varphi$ bounded above with $\varphi^p r, (\varphi^*)^p r \in L^1(\mathbb{R})$,
$$\int_{\mathbb{R}} \varphi^*(x)^p r(x)\,dx = \int_{\mathbb{R}} \varphi(x)^p r(x)\,dx.$$ -/
theorem integral_rpow_weightedDecreasingRearr_eq {r φ : ℝ → ℝ} {r_pos p : ℝ}
    (hp : 0 < p) (hr_nonneg : ∀ x, 0 ≤ r x) (hrc : Continuous r)
    (hr_top : Tendsto r atTop (𝓝 r_pos)) (hr_pos_gt : 0 < r_pos)
    (hr_int₀ : IntegrableOn r (Iic 0))
    (hφ_nonneg : ∀ x, 0 ≤ φ x) (hφ_meas : Measurable φ) (hφ_bdd : BddAbove (range φ))
    (hφp_int : Integrable (fun x ↦ φ x ^ p * r x))
    (hφsp_int : Integrable (fun x ↦ weightedDecreasingRearr r φ x ^ p * r x)) :
    ∫ x, weightedDecreasingRearr r φ x ^ p * r x = ∫ x, φ x ^ p * r x := by
  have hr_int : ∀ x, IntegrableOn r (Iic x) := integrableOn_Iic_of_continuous hrc hr_int₀
  have hφs_anti : Antitone (weightedDecreasingRearr r φ) :=
    antitone_weightedDecreasingRearr hr_nonneg hr_int hφ_bdd
  have hφs_nn : ∀ x, 0 ≤ weightedDecreasingRearr r φ x := weightedDecreasingRearr_nonneg r φ
  have hdom : ∀ t > 0, IntegrableOn r {x : ℝ | t < φ x} := by
    intro t ht
    have hpt : ∀ x ∈ {x : ℝ | t < φ x}, ‖r x‖ ≤ t ^ (-p) * (φ x ^ p * r x) := by
      intro x (hx : t < φ x)
      rw [Real.norm_of_nonneg (hr_nonneg x)]
      have h1 : t ^ p ≤ φ x ^ p := Real.rpow_le_rpow ht.le hx.le hp.le
      calc r x = t ^ (-p) * (t ^ p * r x) := by
            rw [← mul_assoc, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, one_mul]
        _ ≤ t ^ (-p) * (φ x ^ p * r x) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (hr_nonneg x))
              (Real.rpow_nonneg ht.le _)
    exact (hφp_int.integrableOn.const_mul (t ^ (-p))).mono'
      hrc.measurable.aestronglyMeasurable
      ((ae_restrict_iff' (measurableSet_lt measurable_const hφ_meas)).mpr
        (Eventually.of_forall hpt))
  let μr : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (r x))
  have hr_nn_meas : Measurable (fun x ↦ ENNReal.ofReal (r x)) :=
    ENNReal.measurable_ofReal.comp hrc.measurable
  have hμr_φp : Integrable (fun x ↦ φ x ^ p) μr := by
    rw [integrable_withDensity_iff hr_nn_meas (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hφp_int.congr (Eventually.of_forall fun x ↦ ?_)
    simp [ENNReal.toReal_ofReal (hr_nonneg x), mul_comm]
  have hμr_φsp : Integrable (fun x ↦ weightedDecreasingRearr r φ x ^ p) μr := by
    rw [integrable_withDensity_iff hr_nn_meas (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hφsp_int.congr (Eventually.of_forall fun x ↦ ?_)
    simp [ENNReal.toReal_ofReal (hr_nonneg x), mul_comm]
  have heq_lhs : ∫ x, weightedDecreasingRearr r φ x ^ p * r x =
      ∫ x, weightedDecreasingRearr r φ x ^ p ∂μr := by
    rw [integral_withDensity_eq_integral_toReal_smul hr_nn_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [ENNReal.toReal_ofReal (hr_nonneg x), mul_comm]
  have heq_rhs : ∫ x, φ x ^ p * r x = ∫ x, φ x ^ p ∂μr := by
    rw [integral_withDensity_eq_integral_toReal_smul hr_nn_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [ENNReal.toReal_ofReal (hr_nonneg x), mul_comm]
  rw [heq_lhs, heq_rhs,
    hμr_φsp.integral_eq_integral_meas_lt
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hφs_nn x) _),
    hμr_φp.integral_eq_integral_meas_lt
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hφ_nonneg x) _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  have htp_pos : 0 < s ^ (1 / p) := Real.rpow_pos_of_pos hs _
  have heq_s1 : {x : ℝ | s < weightedDecreasingRearr r φ x ^ p} =
      {x : ℝ | s ^ (1 / p) < weightedDecreasingRearr r φ x} := by
    ext x
    simp only [mem_ofPred_eq]
    constructor
    · intro h
      have h1 := Real.rpow_lt_rpow hs.le h (one_div_pos.mpr hp)
      rwa [← Real.rpow_mul (hφs_nn x), mul_one_div_cancel hp.ne', Real.rpow_one] at h1
    · intro h
      have h1 := Real.rpow_lt_rpow htp_pos.le h hp
      rwa [← Real.rpow_mul hs.le, one_div_mul_cancel hp.ne', Real.rpow_one] at h1
  have heq_s2 : {x : ℝ | s < φ x ^ p} = {x : ℝ | s ^ (1 / p) < φ x} := by
    ext x
    simp only [mem_ofPred_eq]
    constructor
    · intro h
      have h1 := Real.rpow_lt_rpow hs.le h (one_div_pos.mpr hp)
      rwa [← Real.rpow_mul (hφ_nonneg x), mul_one_div_cancel hp.ne', Real.rpow_one] at h1
    · intro h
      have h1 := Real.rpow_lt_rpow htp_pos.le h hp
      rwa [← Real.rpow_mul hs.le, one_div_mul_cancel hp.ne', Real.rpow_one] at h1
  rw [heq_s1, heq_s2]
  have heq_mass := weightSuperlevelMass_weightedDecreasingRearr_eq hr_nonneg hrc hr_top hr_pos_gt
    hr_int₀ hφ_meas hφ_bdd hdom htp_pos
  have hset1 : MeasurableSet {x : ℝ | s ^ (1 / p) < weightedDecreasingRearr r φ x} :=
    measurableSet_lt measurable_const hφs_anti.measurable
  have hset2 : MeasurableSet {x : ℝ | s ^ (1 / p) < φ x} :=
    measurableSet_lt measurable_const hφ_meas
  have h1 : μr.real {x : ℝ | s ^ (1 / p) < weightedDecreasingRearr r φ x} =
      weightSuperlevelMass r (weightedDecreasingRearr r φ) (s ^ (1 / p)) := by
    rw [measureReal_def, withDensity_apply _ hset1, weightSuperlevelMass_apply]
    have hdom1 : IntegrableOn r {x : ℝ | s ^ (1 / p) < weightedDecreasingRearr r φ x} := by
      have hpt : ∀ x ∈ {x : ℝ | s ^ (1 / p) < weightedDecreasingRearr r φ x},
          ‖r x‖ ≤ s⁻¹ * (weightedDecreasingRearr r φ x ^ p * r x) := by
        intro x (hx : s ^ (1 / p) < weightedDecreasingRearr r φ x)
        rw [Real.norm_of_nonneg (hr_nonneg x)]
        have h1 : s < weightedDecreasingRearr r φ x ^ p := by
          have := Real.rpow_lt_rpow htp_pos.le hx hp
          rwa [← Real.rpow_mul hs.le, one_div_mul_cancel hp.ne', Real.rpow_one] at this
        calc r x = s⁻¹ * (s * r x) := by field_simp [hs.ne']
          _ ≤ s⁻¹ * (weightedDecreasingRearr r φ x ^ p * r x) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1.le (hr_nonneg x))
                (inv_nonneg.mpr hs.le)
      exact (hφsp_int.integrableOn.const_mul s⁻¹).mono'
        hrc.measurable.aestronglyMeasurable
        ((ae_restrict_iff' hset1).mpr (Eventually.of_forall hpt))
    have hlint := ofReal_integral_eq_lintegral_ofReal hdom1 (ae_of_all _ hr_nonneg)
    rw [← hlint, ENNReal.toReal_ofReal (setIntegral_nonneg hset1 fun x _ ↦ hr_nonneg x)]
  have h2 : μr.real {x : ℝ | s ^ (1 / p) < φ x} =
      weightSuperlevelMass r φ (s ^ (1 / p)) := by
    rw [measureReal_def, withDensity_apply _ hset2, weightSuperlevelMass_apply]
    have hlint := ofReal_integral_eq_lintegral_ofReal (hdom _ htp_pos) (ae_of_all _ hr_nonneg)
    rw [← hlint, ENNReal.toReal_ofReal (setIntegral_nonneg hset2 fun x _ ↦ hr_nonneg x)]
  rw [h1, h2, heq_mass]

/-- If $r \ge 0$ is monotone increasing and $\overline{r}(x) > 0$, then $r(x) > 0$. -/
theorem pos_of_weightCumul_pos {r : ℝ → ℝ} (hr_mono : Monotone r) (hr_nonneg : ∀ x, 0 ≤ r x)
    {x : ℝ} (hRx : 0 < weightCumul r x) : 0 < r x := by
  by_contra hle
  have hrx : r x = 0 := le_antisymm (not_lt.mp hle) (hr_nonneg x)
  have hzero : ∀ y ∈ Iic x, r y = 0 := fun y hy ↦
    le_antisymm ((hr_mono hy).trans_eq hrx) (hr_nonneg y)
  have hR0 : weightCumul r x = 0 := by
    rw [weightCumul_apply, setIntegral_eq_zero_of_forall_eq_zero hzero]
  linarith

/-- If $r \ge 0$ is monotone increasing, continuous, and integrable on $(-\infty, z]$, then
$\overline{r}(x) \le \overline{r}(z)$ implies $r(x) \le r(z)$. -/
theorem le_of_weightCumul_le {r : ℝ → ℝ} (hr_mono : Monotone r) (hrc : Continuous r)
    (hr_nonneg : ∀ x, 0 ≤ r x) (hr_int : ∀ x, IntegrableOn r (Iic x))
    {x z : ℝ} (hxz : weightCumul r x ≤ weightCumul r z) : r x ≤ r z := by
  rcases le_or_gt x z with hle | hgt
  · exact hr_mono hle
  · have hge : weightCumul r z ≤ weightCumul r x := monotone_weightCumul hr_nonneg hr_int hgt.le
    have heq : ∫ y in z..x, r y = 0 := by
      rw [← intervalIntegral.integral_Iic_sub_Iic (hr_int z) (hr_int x),
        ← weightCumul_apply, ← weightCumul_apply]
      linarith
    have hzero : r x = 0 := by
      by_contra hne
      have hpos : 0 < r x := lt_of_le_of_ne (hr_nonneg x) (Ne.symm hne)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hrc.continuousAt (r x / 2) (by linarith)
      set a : ℝ := max z (x - δ / 2)
      have hza : z ≤ a := le_max_left _ _
      have hax : a < x := max_lt hgt (by linarith)
      have hsub_ge : ∫ y in a..x, r y ≤ ∫ y in z..x, r y := by
        have h1 : 0 ≤ ∫ y in z..a, r y :=
          intervalIntegral.integral_nonneg hza fun y _ ↦ hr_nonneg y
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hrc.intervalIntegrable (μ := volume) z a) (hrc.intervalIntegrable (μ := volume) a x)
        linarith
      have hlow : ∫ y in a..x, (r x / 2) ≤ ∫ y in a..x, r y := by
        refine intervalIntegral.integral_mono_on hax.le
          (intervalIntegrable_const (μ := volume))
          (hrc.intervalIntegrable (μ := volume) a x) fun y hy ↦ ?_
        have hdist : dist y x < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hy.2)]
          have : x - δ / 2 ≤ y := (le_max_right z _).trans hy.1
          linarith
        have := hδ hdist
        rw [Real.dist_eq, abs_lt] at this
        linarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
      have hpos_int : 0 < (x - a) * (r x / 2) := mul_pos (sub_pos.mpr hax) (by linarith)
      linarith
    rw [hzero]
    exact hr_nonneg z

/-- Continuity of `weightedDecreasingRearr r φ` whenever the superlevel mass
`weightSuperlevelMass r φ` is strictly decreasing on `{t > 0 | 0 < weightSuperlevelMass r φ t}`. -/
theorem continuous_weightedDecreasingRearr_of_strictAntiOn {r φ : ℝ → ℝ}
    (hr_nonneg : ∀ x, 0 ≤ r x) (hrc : Continuous r)
    (hr_int : ∀ x, IntegrableOn r (Iic x))
    (hφ_meas : Measurable φ) (hφ_bdd : BddAbove (range φ))
    (hdom : ∀ t > 0, IntegrableOn r {x : ℝ | t < φ x})
    (hstrict : ∀ t₁ t₂, 0 < t₁ → t₁ < t₂ → 0 < weightSuperlevelMass r φ t₁ →
      weightSuperlevelMass r φ t₂ < weightSuperlevelMass r φ t₁) :
    Continuous (weightedDecreasingRearr r φ) := by
  have hanti : Antitone (weightedDecreasingRearr r φ) :=
    antitone_weightedDecreasingRearr hr_nonneg hr_int hφ_bdd
  have hR_cont : Continuous (weightCumul r) :=
    continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_weightCumul hrc hr_int y).continuousAt
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hright : ∃ δ₁ > 0, ∀ x, x₀ ≤ x → x < x₀ + δ₁ →
      weightedDecreasingRearr r φ x₀ - ε < weightedDecreasingRearr r φ x := by
    by_cases hval : weightedDecreasingRearr r φ x₀ - ε < 0
    · refine ⟨1, zero_lt_one, fun x _ _ ↦ hval.trans_le (weightedDecreasingRearr_nonneg r φ x)⟩
    · let t₂ : ℝ := weightedDecreasingRearr r φ x₀ - ε / 2
      have ht₂_pos : 0 < t₂ := by dsimp only [t₂]; linarith [not_lt.mp hval]
      have ht₂_lt : t₂ < weightedDecreasingRearr r φ x₀ := by dsimp only [t₂]; linarith
      have hRx₀ : weightCumul r x₀ < weightSuperlevelMass r φ t₂ :=
        (lt_weightedDecreasingRearr_iff_of_pos hr_nonneg hrc.measurable hφ_meas hφ_bdd hdom
          ht₂_pos).mp ht₂_lt
      obtain ⟨δ₁, hδ₁, hRδ₁⟩ := Metric.continuousAt_iff.mp hR_cont.continuousAt
        (weightSuperlevelMass r φ t₂ - weightCumul r x₀) (sub_pos.mpr hRx₀)
      refine ⟨δ₁, hδ₁, fun x hx_ge hx_lt ↦ ?_⟩
      have hRx_lt : weightCumul r x < weightSuperlevelMass r φ t₂ := by
        have hd : dist x x₀ < δ₁ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx_ge)]
          linarith
        have := hRδ₁ hd
        rw [Real.dist_eq, abs_lt] at this
        linarith
      have hlt := (lt_weightedDecreasingRearr_iff_of_pos hr_nonneg hrc.measurable hφ_meas hφ_bdd
        hdom ht₂_pos).mpr hRx_lt
      dsimp only [t₂] at hlt
      linarith
  have hleft : ∃ δ₂ > 0, ∀ x, x₀ - δ₂ < x → x ≤ x₀ →
      weightedDecreasingRearr r φ x < weightedDecreasingRearr r φ x₀ + ε := by
    let t₁ : ℝ := weightedDecreasingRearr r φ x₀ + ε / 4
    let t₂ : ℝ := weightedDecreasingRearr r φ x₀ + ε / 2
    have ht₁_pos : 0 < t₁ := by
      dsimp only [t₁]; linarith [weightedDecreasingRearr_nonneg r φ x₀]
    have ht₂_pos : 0 < t₂ := by
      dsimp only [t₂]; linarith [weightedDecreasingRearr_nonneg r φ x₀]
    have hm₁_le : weightSuperlevelMass r φ t₁ ≤ weightCumul r x₀ := by
      by_contra hgt
      have hlt := (lt_weightedDecreasingRearr_iff_of_pos hr_nonneg hrc.measurable hφ_meas hφ_bdd
        hdom ht₁_pos).mpr (not_le.mp hgt)
      dsimp only [t₁] at hlt
      linarith
    have hm₁_nn : 0 ≤ weightSuperlevelMass r φ t₁ :=
      setIntegral_nonneg (measurableSet_lt measurable_const hφ_meas) fun y _ ↦ hr_nonneg y
    rcases eq_or_lt_of_le hm₁_nn with hm₁_zero | hm₁_pos
    · refine ⟨1, zero_lt_one, fun x _ _ ↦ ?_⟩
      have hnot : ¬ t₁ < weightedDecreasingRearr r φ x := by
        rw [lt_weightedDecreasingRearr_iff_of_pos hr_nonneg hrc.measurable hφ_meas hφ_bdd hdom
          ht₁_pos, ← hm₁_zero]
        exact not_lt.mpr (weightCumul_nonneg hr_nonneg x)
      have hle : weightedDecreasingRearr r φ x ≤ t₁ := not_lt.mp hnot
      dsimp only [t₁] at hle
      linarith
    · have ht₁₂ : t₁ < t₂ := by dsimp only [t₁, t₂]; linarith
      have hm₂_lt : weightSuperlevelMass r φ t₂ < weightCumul r x₀ :=
        (hstrict t₁ t₂ ht₁_pos ht₁₂ hm₁_pos).trans_le hm₁_le
      obtain ⟨δ₂, hδ₂, hRδ₂⟩ := Metric.continuousAt_iff.mp hR_cont.continuousAt
        (weightCumul r x₀ - weightSuperlevelMass r φ t₂) (sub_pos.mpr hm₂_lt)
      refine ⟨δ₂, hδ₂, fun x hx_gt hx_le ↦ ?_⟩
      have hRx_gt : weightSuperlevelMass r φ t₂ < weightCumul r x := by
        have hd : dist x x₀ < δ₂ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx_le)]
          linarith
        have := hRδ₂ hd
        rw [Real.dist_eq, abs_lt] at this
        linarith
      have hnot : ¬ t₂ < weightedDecreasingRearr r φ x := by
        rw [lt_weightedDecreasingRearr_iff_of_pos hr_nonneg hrc.measurable hφ_meas hφ_bdd hdom
          ht₂_pos]
        exact not_lt.mpr hRx_gt.le
      have hle : weightedDecreasingRearr r φ x ≤ t₂ := not_lt.mp hnot
      dsimp only [t₂] at hle
      linarith
  obtain ⟨δ₁, hδ₁, hr⟩ := hright
  obtain ⟨δ₂, hδ₂, hl⟩ := hleft
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hx ⊢
  rcases le_total x x₀ with hle | hge
  · have h1 := hanti hle
    have h2 := hl x (by linarith [min_le_right δ₁ δ₂]) hle
    exact ⟨by linarith, by linarith⟩
  · have h1 := hanti hge
    have h2 := hr x hge (by linarith [min_le_left δ₁ δ₂])
    exact ⟨by linarith, by linarith⟩

/-- Strict monotonicity of `weightCumul r` wherever `weightCumul r` is positive. -/
theorem strictMono_weightCumul_of_pos {r : ℝ → ℝ} (hr_mono : Monotone r) (hrc : Continuous r)
    (hr_nonneg : ∀ x, 0 ≤ r x) (hr_int : ∀ x, IntegrableOn r (Iic x))
    {x y : ℝ} (hRx : 0 < weightCumul r x) (hxy : x < y) :
    weightCumul r x < weightCumul r y := by
  have hrx : 0 < r x := pos_of_weightCumul_pos hr_mono hr_nonneg hRx
  have hsub : weightCumul r y - weightCumul r x = ∫ z in x..y, r z := by
    rw [weightCumul_apply, weightCumul_apply]
    exact intervalIntegral.integral_Iic_sub_Iic (hr_int x) (hr_int y)
  have hlow : ∫ _ in x..y, r x ≤ ∫ z in x..y, r z :=
    intervalIntegral.integral_mono_on hxy.le (intervalIntegrable_const (μ := volume))
      (hrc.intervalIntegrable (μ := volume) x y) fun z hz ↦ hr_mono hz.1
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
  have hpos : 0 < (y - x) * r x := mul_pos (sub_pos.mpr hxy) hrx
  linarith

/-- For any finite set $B \subset \mathbb{R}$, there exists a finite set $F \subset \mathbb{R}$
such that every $z \notin F$ either satisfies $\overline{r}(z) \notin B$ and $\overline{r}(z) > 0$,
or satisfies $\overline{r} \equiv 0$ on a neighborhood of $z$. -/
theorem exists_finset_weightCumul_frontier {r : ℝ → ℝ} {r_pos : ℝ}
    (hr_mono : Monotone r) (hrc : Continuous r) (hr_nonneg : ∀ x, 0 ≤ r x)
    (hr_top : Tendsto r atTop (𝓝 r_pos)) (hr_pos_gt : 0 < r_pos)
    (hr_int : ∀ x, IntegrableOn r (Iic x)) (B : Finset ℝ) :
    ∃ F : Finset ℝ, ∀ z ∉ (F : Set ℝ),
      (0 < weightCumul r z ∧ weightCumul r z ∉ B) ∨
        (∀ᶠ y in 𝓝 z, weightCumul r y = 0) := by
  classical
  have hR_mono : Monotone (weightCumul r) := monotone_weightCumul hr_nonneg hr_int
  have hR_top : Tendsto (weightCumul r) atTop atTop :=
    tendsto_weightCumul_atTop hr_nonneg hr_int hr_top hr_pos_gt
  let S₀ : Set ℝ := {z : ℝ | weightCumul r z = 0}
  have hS₀_bdd : BddAbove S₀ := by
    obtain ⟨b, hb⟩ := eventually_atTop.mp (hR_top.eventually (Ici_mem_atTop (1 : ℝ)))
    refine ⟨b, fun z (hz : weightCumul r z = 0) ↦ ?_⟩
    by_contra hgt
    have : 1 ≤ weightCumul r z := (hb b le_rfl).trans (hR_mono (not_le.mp hgt).le)
    linarith
  let F_pos : Finset ℝ :=
    (B.filter (0 < ·)).image fun m ↦
      Classical.epsilon fun c ↦ weightCumul r c = m
  let F : Finset ℝ := if S₀.Nonempty then insert (sSup S₀) F_pos else F_pos
  refine ⟨F, fun z hzF ↦ ?_⟩
  rcases eq_or_lt_of_le (weightCumul_nonneg hr_nonneg z) with hRz0 | hRz_pos
  · right
    have hS₀_ne : S₀.Nonempty := ⟨z, hRz0.symm⟩
    have hz_le : z ≤ sSup S₀ := le_csSup hS₀_bdd hRz0.symm
    have hz_ne : z ≠ sSup S₀ := by
      intro heq
      apply hzF
      simp only [F, hS₀_ne, ↓reduceIte, Finset.coe_insert, mem_insert_iff, heq, true_or]
    have hz_lt : z < sSup S₀ := lt_of_le_of_ne hz_le hz_ne
    obtain ⟨w, hw, hzw⟩ := (lt_csSup_iff hS₀_bdd hS₀_ne).mp hz_lt
    filter_upwards [Iio_mem_nhds hzw] with y (hy : y < w)
    exact le_antisymm ((hR_mono hy.le).trans_eq hw) (weightCumul_nonneg hr_nonneg y)
  · left
    refine ⟨hRz_pos, fun hmB ↦ hzF ?_⟩
    have hm_mem : weightCumul r z ∈ B.filter (0 < ·) := Finset.mem_filter.mpr ⟨hmB, hRz_pos⟩
    have hex : ∃ c, weightCumul r c = weightCumul r z := ⟨z, rfl⟩
    have hspec : weightCumul r (Classical.epsilon fun c ↦ weightCumul r c = weightCumul r z) =
        weightCumul r z := Classical.epsilon_spec hex
    have huniq : Classical.epsilon (fun c ↦ weightCumul r c = weightCumul r z) = z := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpos' : 0 < weightCumul r
            (Classical.epsilon fun c ↦ weightCumul r c = weightCumul r z) := by
          rw [hspec]; exact hRz_pos
        have := strictMono_weightCumul_of_pos hr_mono hrc hr_nonneg hr_int hpos' hlt
        linarith
      · have := strictMono_weightCumul_of_pos hr_mono hrc hr_nonneg hr_int hRz_pos hgt
        linarith
    have hz_in_pos : z ∈ F_pos := by
      rw [Finset.mem_image]
      exact ⟨weightCumul r z, hm_mem, huniq⟩
    simp only [F]
    split_ifs
    · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hz_in_pos)
    · exact Finset.mem_coe.mpr hz_in_pos

private lemma exists_Icc_exhaustion_weightCumul_Ioo {r : ℝ → ℝ} {r_pos m₁ m₂ : ℝ}
    (hr_mono : Monotone r) (hrc : Continuous r) (hr_nonneg : ∀ x, 0 ≤ r x)
    (hr_top : Tendsto r atTop (𝓝 r_pos)) (hr_pos_gt : 0 < r_pos)
    (hr_int : ∀ x, IntegrableOn r (Iic x)) (hm₁ : 0 ≤ m₁) (hm₁₂ : m₁ < m₂) :
    let U : Set ℝ := {z : ℝ | m₁ < weightCumul r z ∧ weightCumul r z < m₂}
    ∃ (c d : ℕ → ℝ), (∀ n, c n ≤ d n) ∧ (∀ n, Icc (c n) (d n) ⊆ U) ∧
      Monotone (fun n ↦ Icc (c n) (d n)) ∧ (⋃ n, Icc (c n) (d n)) = U := by
  intro U
  have hR_cont : Continuous (weightCumul r) :=
    continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_weightCumul hrc hr_int y).continuousAt
  have hR_mono : Monotone (weightCumul r) := monotone_weightCumul hr_nonneg hr_int
  obtain ⟨b, hb⟩ := exists_weightCumul_eq hrc hr_nonneg hr_top hr_pos_gt hr_int (hm₁.trans_lt hm₁₂)
  have hlt_b : ∀ z, weightCumul r z < m₂ ↔ z < b := fun z ↦ by
    constructor
    · intro h; by_contra hge; linarith [hb ▸ hR_mono (not_lt.mp hge)]
    · intro h; by_contra hge
      have hRz : 0 < weightCumul r z := (hm₁.trans_lt hm₁₂).trans_le (not_lt.mp hge)
      linarith [strictMono_weightCumul_of_pos hr_mono hrc hr_nonneg hr_int hRz h, hb]
  by_cases hlow : ∃ z, weightCumul r z ≤ m₁
  · let S := {z : ℝ | weightCumul r z ≤ m₁}
    have hS_bdd : BddAbove S := ⟨b, fun z hz ↦ ((hlt_b z).mp (hz.trans_lt hm₁₂)).le⟩
    let a : ℝ := sSup S
    have ha_mem : weightCumul r a ≤ m₁ := (isClosed_Iic.preimage hR_cont).csSup_mem hlow hS_bdd
    have hab : a < b := (hlt_b a).mp (ha_mem.trans_lt hm₁₂)
    have hU_eq : U = Ioo a b := by
      ext z; simp only [U, mem_ofPred_eq, mem_Ioo, hlt_b]
      constructor
      · rintro ⟨h1, h2⟩; refine ⟨?_, h2⟩
        by_contra hle; exact h1.not_ge ((hR_mono (not_lt.mp hle)).trans ha_mem)
      · rintro ⟨h1, h2⟩; refine ⟨?_, h2⟩
        by_contra hle; exact h1.not_ge (le_csSup hS_bdd (not_lt.mp hle))
    refine ⟨fun n ↦ a + (b - a) / ((n : ℝ) + 3), fun n ↦ b - (b - a) / ((n : ℝ) + 3),
      fun n ↦ ?_, fun n z hz ↦ ?_, fun m n hmn z hz ↦ ?_, ?_⟩
    · have h3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : (b - a) / ((n : ℝ) + 3) ≤ (b - a) / 3 :=
        div_le_div_of_nonneg_left (sub_pos.mpr hab).le (by norm_num) h3
      dsimp only; linarith
    · rw [hU_eq]; dsimp only at hz
      have hpos : 0 < (b - a) / ((n : ℝ) + 3) := div_pos (sub_pos.mpr hab) (by positivity)
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    · dsimp only at hz ⊢
      have hle : (b - a) / ((n : ℝ) + 3) ≤ (b - a) / ((m : ℝ) + 3) :=
        div_le_div_of_nonneg_left (sub_pos.mpr hab).le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hmn 3)
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    · rw [hU_eq]; ext z; simp only [mem_iUnion, mem_Icc, mem_Ioo]
      constructor
      · rintro ⟨n, h1, h2⟩
        have hpos : 0 < (b - a) / ((n : ℝ) + 3) := div_pos (sub_pos.mpr hab) (by positivity)
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        set δ : ℝ := min (z - a) (b - z)
        have hδ : 0 < δ := lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)
        obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
        have hdiv : (b - a) / ((n : ℝ) + 3) < δ := by
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 3)]
          have hlt : (b - a) / δ < (n : ℝ) + 3 := by linarith
          exact ((div_lt_iff₀ hδ).mp hlt).trans_eq (mul_comm _ _)
        exact ⟨n, by linarith [min_le_left (z - a) (b - z)],
          by linarith [min_le_right (z - a) (b - z)]⟩
  · have hU_eq : U = Iio b := by
      ext z; simp only [U, mem_ofPred_eq, mem_Iio, hlt_b]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨not_le.mp fun hle ↦ hlow ⟨z, hle⟩, h⟩⟩
    refine ⟨fun n ↦ b - ((n : ℝ) + 1), fun n ↦ b - 1 / ((n : ℝ) + 2),
      fun n ↦ ?_, fun n z hz ↦ ?_, fun m n hmn z hz ↦ ?_, ?_⟩
    · dsimp only
      have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · rw [hU_eq]; dsimp only at hz
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      exact show z < b by linarith [hz.2]
    · dsimp only at hz ⊢
      have h1 : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      have h2 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    · rw [hU_eq]; ext z; simp only [mem_iUnion, mem_Icc, mem_Iio]
      constructor
      · rintro ⟨n, _, h2⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      · intro hz
        obtain ⟨n, hn⟩ := exists_nat_gt (max (b - z) (1 / (b - z)))
        have h1 : b - z < (n : ℝ) := (le_max_left _ _).trans_lt hn
        have h2 : 1 / ((n : ℝ) + 2) < b - z := by
          have h3 : 1 / (b - z) < (n : ℝ) + 2 := by
            linarith [le_max_right (b - z) (1 / (b - z))]
          rw [one_div_lt (by positivity) (sub_pos.mpr hz)]; exact h3
        exact ⟨n, by linarith, by linarith⟩

/-- Exhaustion integrability and upper bound on an open preimage
$U = \{z : m_1 < \overline{r}(z) < m_2\}$ from uniform bounds on compact subintervals
$[c, d] \subseteq U$. -/
theorem integrableOn_and_integral_le_of_weightCumul_Ioo {r g : ℝ → ℝ} {r_pos m₁ m₂ C : ℝ}
    (hr_mono : Monotone r) (hrc : Continuous r) (hr_nonneg : ∀ x, 0 ≤ r x)
    (hr_top : Tendsto r atTop (𝓝 r_pos)) (hr_pos_gt : 0 < r_pos)
    (hr_int : ∀ x, IntegrableOn r (Iic x))
    (hm₁ : 0 ≤ m₁) (hm₁₂ : m₁ < m₂) (hC : 0 ≤ C)
    (hg_nn : ∀ z, 0 ≤ g z) (hg_meas : Measurable g)
    (hbound : ∀ c d, c ≤ d → Icc c d ⊆ {z : ℝ | m₁ < weightCumul r z ∧ weightCumul r z < m₂} →
      IntegrableOn g (Icc c d) ∧ ∫ z in Icc c d, g z ≤ C) :
    let U : Set ℝ := {z : ℝ | m₁ < weightCumul r z ∧ weightCumul r z < m₂}
    IntegrableOn g U ∧ ∫ z in U, g z ≤ C := by
  intro U
  have hR_cont : Continuous (weightCumul r) :=
    continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_weightCumul hrc hr_int y).continuousAt
  obtain ⟨c, d, hcd, hsub, hmono, hunion⟩ :=
    exists_Icc_exhaustion_weightCumul_Ioo hr_mono hrc hr_nonneg hr_top hr_pos_gt hr_int hm₁ hm₁₂
  have hU_meas : MeasurableSet U :=
    (measurableSet_lt measurable_const hR_cont.measurable).inter
      (measurableSet_lt hR_cont.measurable measurable_const)
  have hlint_eq : ∫⁻ z in U, ENNReal.ofReal (g z) =
      ⨆ n : ℕ, ∫⁻ z in Icc (c n) (d n), ENNReal.ofReal (g z) := by
    have hpt : U.indicator (fun z ↦ ENNReal.ofReal (g z)) =
        fun z ↦ ⨆ n : ℕ, (Icc (c n) (d n)).indicator (fun z ↦ ENNReal.ofReal (g z)) z := by
      ext z
      by_cases hz : z ∈ U
      · rw [indicator_of_mem hz]
        have hz' : z ∈ ⋃ n, Icc (c n) (d n) := hunion.symm ▸ hz
        rw [mem_iUnion] at hz'
        obtain ⟨n₀, hn₀⟩ := hz'
        refine le_antisymm ?_ (iSup_le fun n ↦ indicator_le_self _ _ z)
        exact le_iSup_of_le n₀ (by rw [indicator_of_mem hn₀])
      · rw [indicator_of_notMem hz]
        symm
        exact le_antisymm
          (iSup_le fun n ↦ by rw [indicator_of_notMem (fun h ↦ hz (hsub n h))]) zero_le
    rw [← lintegral_indicator hU_meas, hpt, lintegral_iSup]
    · exact iSup_congr fun n ↦ lintegral_indicator measurableSet_Icc _
    · exact fun n ↦ (ENNReal.measurable_ofReal.comp hg_meas).indicator measurableSet_Icc
    · intro m n hmn z
      dsimp only
      by_cases hz : z ∈ Icc (c m) (d m)
      · rw [indicator_of_mem hz, indicator_of_mem (hmono hmn hz)]
      · rw [indicator_of_notMem hz]; exact zero_le
  have hlint_le : ∫⁻ z in U, ENNReal.ofReal (g z) ≤ ENNReal.ofReal C := by
    rw [hlint_eq]
    refine iSup_le fun n ↦ ?_
    obtain ⟨hint_n, hle_n⟩ := hbound (c n) (d n) (hcd n) (hsub n)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n (ae_of_all _ hg_nn)]
    exact ENNReal.ofReal_le_ofReal hle_n
  have hint_U : IntegrableOn g U := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ z in U, ‖g z‖ₑ = ∫⁻ z in U, ENNReal.ofReal (g z) :=
      lintegral_congr fun z ↦ Real.eNorm_eq_ofReal (hg_nn z)
    rw [heq]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hint_U, ?_⟩
  have h1 := ofReal_integral_eq_lintegral_ofReal hint_U (ae_of_all _ hg_nn)
  rw [← h1] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hlint_le

/-- Implicit differentiation in 1D: if $M(\psi(y)) = R(y)$ near $z$, $\psi$ is continuous at $z$,
$R'(z) \ne 0$, and $M'(\psi(z)) \ne 0$, then $\psi'(z) = R'(z) / M'(\psi(z))$. -/
theorem hasDerivAt_of_comp_eq {R M ψ : ℝ → ℝ} {z r' d : ℝ}
    (hR : HasDerivAt R r' z) (hr' : r' ≠ 0)
    (hM : HasDerivAt M d (ψ z)) (hd : d ≠ 0)
    (hψ_cont : ContinuousAt ψ z)
    (hcomp : ∀ᶠ y in 𝓝 z, M (ψ y) = R y) :
    HasDerivAt ψ (r' / d) z := by
  rw [hasDerivAt_iff_tendsto_slope] at hR hM ⊢
  have hR_ne : ∀ᶠ y in 𝓝[≠] z, R y ≠ R z := by
    have hslope_ne : ∀ᶠ y in 𝓝[≠] z, slope R z y ≠ 0 :=
      hR.eventually (isOpen_ne.mem_nhds hr')
    filter_upwards [hslope_ne, self_mem_nhdsWithin] with y hy (hyz : y ≠ z) hEq
    apply hy
    rw [slope_def_field, hEq, sub_self, zero_div]
  have hψ_ne : ∀ᶠ y in 𝓝[≠] z, ψ y ≠ ψ z := by
    filter_upwards [nhdsWithin_le_nhds hcomp, hR_ne] with y hMy hRy hEq
    have h0 : M (ψ z) = R z := hcomp.self_of_nhds
    exact hRy (by rw [← hMy, hEq, h0])
  have hψ_tend : Tendsto ψ (𝓝[≠] z) (𝓝[≠] (ψ z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hψ_cont.tendsto.mono_left nhdsWithin_le_nhds, hψ_ne⟩
  have hM_comp : Tendsto (fun y ↦ slope M (ψ z) (ψ y)) (𝓝[≠] z) (𝓝 d) :=
    hM.comp hψ_tend
  have hdiv : Tendsto (fun y ↦ slope R z y / slope M (ψ z) (ψ y)) (𝓝[≠] z) (𝓝 (r' / d)) :=
    hR.div hM_comp hd
  refine hdiv.congr' ?_
  have h0 : M (ψ z) = R z := hcomp.self_of_nhds
  filter_upwards [nhdsWithin_le_nhds hcomp, hR_ne, hψ_ne, self_mem_nhdsWithin] with
    y hMy hRy hψy (hyz : y ≠ z)
  have h1 : y - z ≠ 0 := sub_ne_zero.mpr hyz
  have h2 : ψ y - ψ z ≠ 0 := sub_ne_zero.mpr hψy
  have h3 : R y - R z ≠ 0 := sub_ne_zero.mpr hRy
  rw [slope_def_field, slope_def_field, slope_def_field, hMy, h0]
  field_simp [h1, h2, h3]

end WeightedRearrangement

end TauCeti.PDE


