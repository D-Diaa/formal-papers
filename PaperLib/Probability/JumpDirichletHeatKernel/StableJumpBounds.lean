module

public import PaperLib.Probability.JumpDirichletHeatKernel.KilledSemigroupSpectrum

import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Small-Time Stable Jump Bounds and Discrete Potential Telescoping

Small-time jump lower/upper bounds and iterated killed-semigroup telescoping for isotropic
$\alpha$-stable processes with $0 < \alpha < 2$:

* Small-time lower bound $p(h, x, y) \ge c_{\mathrm{jump}}\,h$ on bounded sets and jump tail
  $\int_{\|y - x\| \ge \rho} p(t, x, y)\,dy \le C_{\mathrm{tail}}(\rho)\,t$ from Bochner
  subordination.
* Double-jump Ottaviani estimate giving $\int_B p_D(h, z, y)\,dy \ge c_B\,h$ on compactly
  contained open subsets $V \Subset D \setminus B$.
* Iterated operator `iterOp` and discrete telescoping bound `iterOp_sum_le_groundState`.
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory

section StableJumpBounds

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
variable {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
variable {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}

/-- Every inhabited predicate on `Fin N` has a least witness. -/
theorem exists_least_fin {N : ℕ} {P : Fin N → Prop} (h : ∃ j : Fin N, P j) :
    ∃ j : Fin N, (∀ i : Fin j.1, ¬ P ⟨i.1, i.2.trans j.2⟩) ∧ P j := by
  obtain ⟨j₀, hj₀⟩ := h
  induction hval : j₀.1 using Nat.strong_induction_on generalizing j₀ with
  | ind k ih =>
    by_cases hlt : ∃ i : Fin j₀.1, P ⟨i.1, i.2.trans j₀.2⟩
    · obtain ⟨i, hi⟩ := hlt
      exact ih i.1 (hval ▸ i.2) ⟨i.1, i.2.trans j₀.2⟩ hi rfl
    · exact ⟨j₀, fun i hi ↦ hlt ⟨i, hi⟩, hj₀⟩

/-! ### Elementary Exponential Inequalities -/

private lemma half_mul_le_one_sub_exp_neg {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    z / 2 ≤ 1 - Real.exp (-z) := by
  have h1 : 1 + z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  have h2 : Real.exp (-z) ≤ (1 + z)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) h1
  have h3 : z / 2 ≤ 1 - (1 + z)⁻¹ := by
    have hpos : 0 < 1 + z := by linarith
    have h4 : 1 - (1 + z)⁻¹ = z / (1 + z) := by field_simp [hpos.ne']; ring
    rw [h4, div_le_div_iff₀ two_pos hpos]
    nlinarith
  linarith

private lemma one_sub_exp_neg_le {z : ℝ} : 1 - Real.exp (-z) ≤ z := by
  linarith [Real.add_one_le_exp (-z)]

private lemma half_le_one_sub_exp_neg {z : ℝ} (hz1 : 1 ≤ z) :
    1 / 2 ≤ 1 - Real.exp (-z) := by
  have h1 : 2 ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  have h2 : Real.exp (-z) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos h1
  linarith

private lemma exp_neg_inv_le_two_mul_one_sub_exp_neg {z : ℝ} (hz : 0 < z) :
    Real.exp (-z⁻¹) ≤ 2 * (1 - Real.exp (-z)) := by
  rcases le_or_gt 1 z with hge | hlt
  · have h1 : Real.exp (-z⁻¹) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr hz.le))
    linarith [half_le_one_sub_exp_neg hge]
  · have h1 : 1 + z⁻¹ ≤ Real.exp (z⁻¹) := by linarith [Real.add_one_le_exp (z⁻¹)]
    have h2 : Real.exp (-z⁻¹) ≤ (1 + z⁻¹)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) h1
    have h3 : (1 + z⁻¹)⁻¹ ≤ z := by
      have hpos : 0 < 1 + z⁻¹ := by positivity
      rw [inv_le_comm₀ hpos hz]
      have h4 : z⁻¹ ≤ 1 + z⁻¹ := by linarith
      exact h4
    linarith [half_mul_le_one_sub_exp_neg hz.le hlt.le]

/-! ### Subordinator Mass Window and Ambient Jump Bounds ($0 < \alpha < 2$) -/

private lemma stable_subordinator_one_sub_exp
    {η : ℝ → ℝ} (hη_meas : Measurable η) (hη_nn : ∀ s, 0 ≤ η s)
    (hη_int : IntegrableOn η (Ioi 0) volume) (hη_one : ∫ s in Ioi 0, η s = 1)
    {t β u : ℝ} (hu : 0 ≤ u)
    (hlap : ∫ s in Ioi 0, Real.exp (-(u * s)) * η s = Real.exp (-(t * u ^ β))) :
    ∫ s in Ioi 0, (1 - Real.exp (-(u * s))) * η s = 1 - Real.exp (-(t * u ^ β)) := by
  have hexp_int : IntegrableOn (fun s ↦ Real.exp (-(u * s)) * η s) (Ioi 0) volume := by
    refine hη_int.mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
        hη_meas).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hnn : 0 ≤ Real.exp (-(u * s)) * η s := mul_nonneg (Real.exp_pos _).le (hη_nn s)
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_of_le_one_left (hη_nn s)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu hs.le)))
  have hsub : (fun s ↦ (1 - Real.exp (-(u * s))) * η s) =
      fun s ↦ η s - Real.exp (-(u * s)) * η s := by
    ext s; ring
  rw [hsub, integral_sub hη_int hexp_int, hη_one, hlap]

/-- Small-time uniform lower bound $p(h, x, y) \ge c\,h$ on bounded sets for $0 < \alpha < 2$. -/
theorem exists_stable_smallTime_lower
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    (hα : α < 2) (R : ℝ) (_hR : 0 < R) :
    ∃ c_jump > 0, ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          c_jump * h ≤ p h x y := by
  obtain ⟨hα2, _, _⟩ | ⟨_, _, _, hsub_all⟩ := hsys.bochner_or_brownian
  · linarith
  let β : ℝ := α / 2
  have hβ_pos : 0 < β := half_pos hsys.alpha_pos
  have hβ_lt1 : β < 1 := by dsimp only [β]; linarith
  have h1mβ_pos : 0 < 1 - β := sub_pos.mpr hβ_lt1
  let a : ℝ := ((1 : ℝ) / 16) ^ (1 / (1 - β))
  let b : ℝ := (16 : ℝ) ^ (1 / β)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have ha_lt1 : a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hb_gt1 : 1 < b := Real.one_lt_rpow (by norm_num) (by positivity)
  have hab : a < b := ha_lt1.trans hb_gt1
  have hb_pos : 0 < b := zero_lt_one.trans hb_gt1
  have ha_pow : a ^ (1 - β) = 1 / 16 := by
    dsimp only [a]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 16), one_div_mul_cancel h1mβ_pos.ne',
      Real.rpow_one]
  have hb_pow : b ^ (-β) = 1 / 16 := by
    dsimp only [b]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16),
      show (1 / β) * (-β) = -1 by field_simp [hβ_pos.ne'], Real.rpow_neg_one]
    norm_num
  let cG : ℝ := (4 * Real.pi * b) ^ (-(d : ℝ) / 2) * Real.exp (-(2 * R) ^ 2 / (4 * a))
  have hcG_pos : 0 < cG := by positivity
  refine ⟨cG / 4, by positivity, fun {h} hh_pos hh_le1 x hx y hy ↦ ?_⟩
  obtain ⟨hη_meas, hη_nn, hη_int, hη_one, hlap, hrep⟩ := hsub_all h hh_pos
  have hmass_window : h / 4 ≤ ∫ s in Ioc a b, subDensity h s := by
    have hf_int : IntegrableOn (fun s ↦ (1 - Real.exp (-s)) * subDensity h s) (Ioi 0) volume := by
      refine hη_int.mono'
        (((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).measurable.mul
          hη_meas).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hle1 : 1 - Real.exp (-s) ≤ 1 := by linarith [Real.exp_pos (-s)]
      have hnn0 : 0 ≤ 1 - Real.exp (-s) := by
        linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)]
      rw [Real.norm_of_nonneg (mul_nonneg hnn0 (hη_nn s))]
      exact mul_le_of_le_one_left (hη_nn s) hle1
    have htotal : h / 2 ≤ ∫ s in Ioi 0, (1 - Real.exp (-s)) * subDensity h s := by
      have h1 := stable_subordinator_one_sub_exp hη_meas hη_nn hη_int hη_one (t := h) (β := β)
        (u := 1) zero_le_one (by simpa [one_mul, β] using hlap 1 zero_le_one)
      simp only [one_mul, Real.one_rpow, mul_one] at h1
      rw [h1]
      exact half_mul_le_one_sub_exp_neg hh_pos.le hh_le1
    have hsplit : (∫ s in Ioi 0, (1 - Real.exp (-s)) * subDensity h s) =
        (∫ s in Ioc 0 a, (1 - Real.exp (-s)) * subDensity h s) +
          (∫ s in Ioc a b, (1 - Real.exp (-s)) * subDensity h s) +
          (∫ s in Ioi b, (1 - Real.exp (-s)) * subDensity h s) := by
      have hU1 : Ioc (0 : ℝ) a ∪ Ioc a b = Ioc 0 b := Ioc_union_Ioc_eq_Ioc ha_pos.le hab.le
      have hU2 : Ioc (0 : ℝ) b ∪ Ioi b = Ioi 0 := Ioc_union_Ioi_eq_Ioi hb_pos.le
      rw [← hU2, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          (hf_int.mono_set Ioc_subset_Ioi_self)
          (hf_int.mono_set (Ioi_subset_Ioi hb_pos.le)),
        ← hU1, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hf_int.mono_set Ioc_subset_Ioi_self)
          (hf_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha_pos.le)))]
    have hsmall : ∫ s in Ioc 0 a, (1 - Real.exp (-s)) * subDensity h s ≤ h / 8 := by
      have haux_int : IntegrableOn
          (fun s ↦ (2 * a) * ((1 - Real.exp (-(a⁻¹ * s))) * subDensity h s))
          (Ioi 0) volume := by
        refine (hη_int.const_mul (2 * a)).mono'
          ((measurable_const.mul (((continuous_const.sub (Real.continuous_exp.comp
            (continuous_const.mul continuous_id).neg)).measurable).mul
            hη_meas)).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hnn0 : 0 ≤ 1 - Real.exp (-(a⁻¹ * s)) := by
          linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr ha_pos.le)
            hs.le))]
        have hle1 : 1 - Real.exp (-(a⁻¹ * s)) ≤ 1 := by linarith [Real.exp_pos (-(a⁻¹ * s))]
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg hnn0 (hη_nn s)))]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hη_nn s) hle1) (by positivity)
      calc ∫ s in Ioc 0 a, (1 - Real.exp (-s)) * subDensity h s
          ≤ ∫ s in Ioc 0 a, (2 * a) * ((1 - Real.exp (-(a⁻¹ * s))) * subDensity h s) := by
            refine setIntegral_mono_on (hf_int.mono_set Ioc_subset_Ioi_self)
              (haux_int.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun s hs ↦ ?_
            have h1 : 1 - Real.exp (-s) ≤ s := one_sub_exp_neg_le
            have h2 : (a⁻¹ * s) / 2 ≤ 1 - Real.exp (-(a⁻¹ * s)) :=
              half_mul_le_one_sub_exp_neg (by positivity [hs.1.le])
                (by rw [inv_mul_le_iff₀ ha_pos, mul_one]; exact hs.2)
            have h3 : s ≤ 2 * a * (1 - Real.exp (-(a⁻¹ * s))) := by
              have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * a)
              have h5 : 2 * a * (a⁻¹ * s / 2) = s := by field_simp [ha_pos.ne']
              linarith
            have h6 : 1 - Real.exp (-s) ≤ 2 * a * (1 - Real.exp (-(a⁻¹ * s))) := h1.trans h3
            simpa [mul_assoc] using mul_le_mul_of_nonneg_right h6 (hη_nn s)
        _ ≤ ∫ s in Ioi 0, (2 * a) * ((1 - Real.exp (-(a⁻¹ * s))) * subDensity h s) :=
            setIntegral_mono_set haux_int (by
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
              have hnn0 : 0 ≤ 1 - Real.exp (-(a⁻¹ * s)) := by
                linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr
                  (mul_nonneg (inv_nonneg.mpr ha_pos.le) hs.le))]
              exact mul_nonneg (by positivity) (mul_nonneg hnn0 (hη_nn s)))
              Ioc_subset_Ioi_self.eventuallySubset
        _ = (2 * a) * (1 - Real.exp (-(h * (a⁻¹) ^ β))) := by
            rw [integral_const_mul,
              stable_subordinator_one_sub_exp hη_meas hη_nn hη_int hη_one (t := h) (β := β)
                (u := a⁻¹) (inv_nonneg.mpr ha_pos.le) (hlap a⁻¹ (inv_nonneg.mpr ha_pos.le))]
        _ ≤ (2 * a) * (h * (a⁻¹) ^ β) :=
            mul_le_mul_of_nonneg_left one_sub_exp_neg_le (by positivity)
        _ = 2 * a ^ (1 - β) * h := by
            rw [Real.inv_rpow ha_pos.le, ← Real.rpow_neg ha_pos.le,
              Real.rpow_sub ha_pos, Real.rpow_one, Real.rpow_neg ha_pos.le]
            ring
        _ = h / 8 := by rw [ha_pow]; ring
    have hlarge : ∫ s in Ioi b, (1 - Real.exp (-s)) * subDensity h s ≤ h / 8 := by
      have haux_int : IntegrableOn
          (fun s ↦ 2 * ((1 - Real.exp (-(b⁻¹ * s))) * subDensity h s)) (Ioi 0) volume := by
        refine (hη_int.const_mul 2).mono'
          ((measurable_const.mul (((continuous_const.sub (Real.continuous_exp.comp
            (continuous_const.mul continuous_id).neg)).measurable).mul
            hη_meas)).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hnn0 : 0 ≤ 1 - Real.exp (-(b⁻¹ * s)) := by
          linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr hb_pos.le)
            hs.le))]
        have hle1 : 1 - Real.exp (-(b⁻¹ * s)) ≤ 1 := by linarith [Real.exp_pos (-(b⁻¹ * s))]
        rw [Real.norm_of_nonneg (mul_nonneg zero_le_two (mul_nonneg hnn0 (hη_nn s)))]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hη_nn s) hle1) zero_le_two
      calc ∫ s in Ioi b, (1 - Real.exp (-s)) * subDensity h s
          ≤ ∫ s in Ioi b, 2 * ((1 - Real.exp (-(b⁻¹ * s))) * subDensity h s) := by
            refine setIntegral_mono_on (hf_int.mono_set (Ioi_subset_Ioi hb_pos.le))
              (haux_int.mono_set (Ioi_subset_Ioi hb_pos.le)) measurableSet_Ioi fun s hs ↦ ?_
            have hge1 : 1 ≤ b⁻¹ * s := by rw [le_inv_mul_iff₀ hb_pos, mul_one]; exact hs.le
            have h1 : 1 - Real.exp (-s) ≤ 2 * (1 - Real.exp (-(b⁻¹ * s))) := by
              linarith [Real.exp_pos (-s), half_le_one_sub_exp_neg hge1]
            simpa [mul_assoc] using mul_le_mul_of_nonneg_right h1 (hη_nn s)
        _ ≤ ∫ s in Ioi 0, 2 * ((1 - Real.exp (-(b⁻¹ * s))) * subDensity h s) :=
            setIntegral_mono_set haux_int (by
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
              have hnn0 : 0 ≤ 1 - Real.exp (-(b⁻¹ * s)) := by
                linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr
                  (mul_nonneg (inv_nonneg.mpr hb_pos.le) hs.le))]
              exact mul_nonneg zero_le_two (mul_nonneg hnn0 (hη_nn s)))
              (Ioi_subset_Ioi hb_pos.le).eventuallySubset
        _ = 2 * (1 - Real.exp (-(h * (b⁻¹) ^ β))) := by
            rw [integral_const_mul,
              stable_subordinator_one_sub_exp hη_meas hη_nn hη_int hη_one (t := h) (β := β)
                (u := b⁻¹) (inv_nonneg.mpr hb_pos.le) (hlap b⁻¹ (inv_nonneg.mpr hb_pos.le))]
        _ ≤ 2 * (h * (b⁻¹) ^ β) := mul_le_mul_of_nonneg_left one_sub_exp_neg_le zero_le_two
        _ = 2 * b ^ (-β) * h := by
            rw [Real.inv_rpow hb_pos.le, ← Real.rpow_neg hb_pos.le]; ring
        _ = h / 8 := by rw [hb_pow]; ring
    have hmid : ∫ s in Ioc a b, (1 - Real.exp (-s)) * subDensity h s ≤
        ∫ s in Ioc a b, subDensity h s :=
      setIntegral_mono_on (hf_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha_pos.le)))
        (hη_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha_pos.le)))
        measurableSet_Ioc fun s _ ↦
        mul_le_of_le_one_left (hη_nn s) (by linarith [Real.exp_pos (-s)])
    linarith
  have hxy_norm : ‖x - y‖ ≤ 2 * R := by
    rw [mem_closedBall, dist_zero_right] at hx hy
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ R + R := add_le_add hx hy
      _ = 2 * R := by ring
  have hgauss_lb : ∀ s ∈ Ioc a b, cG ≤ gaussianWholeSpaceKernel (2 * s) x y := fun s hs ↦ by
    have hs_pos : 0 < s := ha_pos.trans hs.1
    rw [gaussianWholeSpaceKernel_of_pos (by positivity : 0 < 2 * s),
      show 2 * s / 2 = s by ring, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
    have h1 : (4 * Real.pi * b) ^ (-(d : ℝ) / 2) ≤ (4 * Real.pi * s) ^ (-(d : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (mul_le_mul_of_nonneg_left hs.2 (by positivity))
        (by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity])
    have h2 : Real.exp (-(2 * R) ^ 2 / (4 * a)) ≤ Real.exp (-‖x - y‖ ^ 2 / (4 * s)) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : ‖x - y‖ ^ 2 ≤ (2 * R) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hxy_norm 2
      have hdiv : ‖x - y‖ ^ 2 / (4 * s) ≤ (2 * R) ^ 2 / (4 * a) := by
        calc ‖x - y‖ ^ 2 / (4 * s)
            ≤ (2 * R) ^ 2 / (4 * s) := div_le_div_of_nonneg_right hsq (by positivity)
          _ ≤ (2 * R) ^ 2 / (4 * a) :=
              div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
                (mul_le_mul_of_nonneg_left hs.1.le (by norm_num))
      rw [neg_div, neg_div]
      exact neg_le_neg hdiv
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
  have hprod_int_Ioc : IntegrableOn (fun s ↦ gaussianWholeSpaceKernel (2 * s) x y *
      subDensity h s) (Ioc a b) volume := by
    have hM_top : ∀ s ∈ Ioc a b, gaussianWholeSpaceKernel (2 * s) x y ≤
        (4 * Real.pi * a) ^ (-(d : ℝ) / 2) := fun s hs ↦ by
      have hs_pos : 0 < s := ha_pos.trans hs.1
      rw [gaussianWholeSpaceKernel_of_pos (by positivity : 0 < 2 * s),
        show 2 * s / 2 = s by ring]
      exact (TauCeti.heatKernel_le hs_pos (x - y)).trans <| by
        rw [finrank_euclideanSpace_fin]
        exact Real.rpow_le_rpow_of_nonpos (by positivity)
          (mul_le_mul_of_nonneg_left hs.1.le (by positivity))
          (by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity])
    have hm_g : Measurable (fun s ↦ gaussianWholeSpaceKernel (2 * s) x y) :=
      ((isConservativeKilledHeatKernelFamily_gaussian hsys.one_le_dim
        |>.isSymmetricSubMarkovDensity_ambient.measurable).comp
        ((measurable_const.mul measurable_id).prodMk
          (measurable_const.prodMk measurable_const)))
    refine ((hη_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha_pos.le))).const_mul
      ((4 * Real.pi * a) ^ (-(d : ℝ) / 2))).mono'
      (hm_g.mul hη_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _) (hη_nn s))]
    exact mul_le_mul_of_nonneg_right (hM_top s hs) (hη_nn s)
  have hsub_int_Ioi : IntegrableOn (fun s ↦ gaussianWholeSpaceKernel (2 * s) x y *
      subDensity h s) (Ioi 0) volume := by
    by_contra hnot
    have hp0 : p h x y = 0 := by rw [hrep x y, integral_undef hnot]
    have hp_pos : 0 < p h x y := by
      have hpos := pD_pos_of_isConnected hsys isOpen_univ isConnected_univ hh_pos (mem_univ x)
        (mem_univ y)
      rwa [hsys.killedFamily.pD_univ] at hpos
    linarith
  rw [hrep x y]
  calc cG / 4 * h = cG * (h / 4) := by ring
    _ ≤ cG * ∫ s in Ioc a b, subDensity h s := mul_le_mul_of_nonneg_left hmass_window hcG_pos.le
    _ = ∫ s in Ioc a b, cG * subDensity h s := (integral_const_mul _ _).symm
    _ ≤ ∫ s in Ioc a b, gaussianWholeSpaceKernel (2 * s) x y * subDensity h s :=
        setIntegral_mono_on
          ((hη_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha_pos.le))).const_mul cG)
          hprod_int_Ioc measurableSet_Ioc fun s hs ↦
          mul_le_mul_of_nonneg_right (hgauss_lb s hs) (hη_nn s)
    _ ≤ ∫ s in Ioi 0, gaussianWholeSpaceKernel (2 * s) x y * subDensity h s :=
        setIntegral_mono_set hsub_int_Ioi
          (ae_of_all _ fun s ↦ mul_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _) (hη_nn s))
          (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha_pos.le)).eventuallySubset

private lemma gaussian_far_le_const (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ M > 0, ∀ {s : ℝ}, 0 < s → ∀ {x y : EuclideanSpace ℝ (Fin d)},
      ρ ≤ ‖y - x‖ → gaussianWholeSpaceKernel (2 * s) x y ≤ M := by
  let M1 : ℝ := (4 * Real.pi) ^ (-(d : ℝ) / 2)
  let M2 : ℝ := (4 * Real.pi) ^ (-(d : ℝ) / 2) * (Nat.factorial d : ℝ) * (4 / ρ ^ 2) ^ d
  refine ⟨max M1 M2, lt_of_lt_of_le (by positivity : 0 < M1) (le_max_left _ _),
    fun {s} hs x y hdist ↦ ?_⟩
  rw [gaussianWholeSpaceKernel_of_pos (by positivity : 0 < 2 * s),
    show 2 * s / 2 = s by ring, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
  rcases le_or_gt 1 s with hs1 | hs1
  · refine le_trans ?_ (le_max_left M1 M2)
    have h1 : (4 * Real.pi * s) ^ (-(d : ℝ) / 2) ≤ M1 := by
      dsimp only [M1]
      exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (by nlinarith [Real.pi_pos]) (by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity])
    have h2 : Real.exp (-‖x - y‖ ^ 2 / (4 * s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    exact mul_le_of_le_one_right (by positivity) h2 |>.trans h1
  · refine le_trans ?_ (le_max_right M1 M2)
    have hnorm : ρ ≤ ‖x - y‖ := by rwa [norm_sub_rev]
    have hsq : ρ ^ 2 ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ hρ.le hnorm 2
    have hu_pos : 0 < ρ ^ 2 / (4 * s) := by positivity
    have hexp1 : Real.exp (-‖x - y‖ ^ 2 / (4 * s)) ≤ Real.exp (-(ρ ^ 2 / (4 * s))) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 4 * s))
    have hfact := Real.pow_div_factorial_le_exp (ρ ^ 2 / (4 * s)) hu_pos.le d
    have hexp2 : Real.exp (-(ρ ^ 2 / (4 * s))) ≤
        (Nat.factorial d : ℝ) * (4 * s / ρ ^ 2) ^ d := by
      rw [Real.exp_neg]
      have hpos_lhs : 0 < (ρ ^ 2 / (4 * s)) ^ d / (Nat.factorial d : ℝ) := by positivity
      have hinv := inv_anti₀ hpos_lhs hfact
      refine hinv.trans_eq ?_
      rw [inv_div, div_eq_mul_inv, ← inv_pow, inv_div]
    have hpow_s : s ^ (-(d : ℝ) / 2) * s ^ d ≤ 1 := by
      rw [← Real.rpow_natCast s d, ← Real.rpow_add hs,
        show -(d : ℝ) / 2 + (d : ℝ) = (d : ℝ) / 2 by ring]
      exact Real.rpow_le_one hs.le hs1.le (by positivity)
    have hsplit_pow : (4 * Real.pi * s) ^ (-(d : ℝ) / 2) =
        (4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) :=
      Real.mul_rpow (by positivity) hs.le
    calc (4 * Real.pi * s) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (4 * s))
        ≤ (4 * Real.pi * s) ^ (-(d : ℝ) / 2) *
          ((Nat.factorial d : ℝ) * (4 * s / ρ ^ 2) ^ d) :=
          mul_le_mul_of_nonneg_left (hexp1.trans hexp2) (by positivity)
      _ = M2 * (s ^ (-(d : ℝ) / 2) * s ^ d) := by
          rw [hsplit_pow, show (4 * s / ρ ^ 2) ^ d = (4 / ρ ^ 2) ^ d * s ^ d by
            rw [← mul_pow]; congr 1; ring]
          dsimp only [M2]; ring
      _ ≤ M2 * 1 := mul_le_mul_of_nonneg_left hpow_s (by positivity)
      _ = M2 := mul_one _

/-- Small-time jump tail bound $\int_{\|y - x\| \ge \rho} p(t, x, y)\,dy \le C\,t$ for
$0 < \alpha < 2$. -/
theorem stable_jump_tail_bound
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    (hα : α < 2) {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y in {y | ρ ≤ ‖y - x‖}, p t x y ≤
      (2 : ℝ) ^ ((d : ℝ) / 2 + 1) * (8 / ρ ^ 2) ^ (α / 2) * t := by
  obtain ⟨hα2, _, _⟩ | ⟨_, _, _, hsub_all⟩ := hsys.bochner_or_brownian
  · linarith
  obtain ⟨hη_meas, hη_nn, hη_int, hη_one, hlap, hrep⟩ := hsub_all t ht
  have hp_amb := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hgauss_meas :=
    (isConservativeKilledHeatKernelFamily_gaussian
      hsys.one_le_dim).isSymmetricSubMarkovDensity_ambient.measurable
  let A : Set (EuclideanSpace ℝ (Fin d)) := {y | ρ ≤ ‖y - x‖}
  have hA_meas : MeasurableSet A :=
    isClosed_le continuous_const (continuous_id.sub continuous_const).norm |>.measurableSet
  obtain ⟨M, hM_pos, hM_bd⟩ := gaussian_far_le_const (d := d) ρ hρ
  have hprod_meas : Measurable (fun sy : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (gaussianWholeSpaceKernel (2 * sy.1) x sy.2 * subDensity t sy.1)) :=
    ((hgauss_meas.comp ((measurable_const.mul measurable_fst).prodMk
      (measurable_const.prodMk measurable_snd))).mul (hη_meas.comp measurable_fst)).ennreal_ofReal
  have hslice_int : ∀ y ∈ A, IntegrableOn
      (fun s ↦ gaussianWholeSpaceKernel (2 * s) x y * subDensity t s) (Ioi 0) volume :=
    fun y hy ↦ by
      have hm : Measurable (fun s ↦ gaussianWholeSpaceKernel (2 * s) x y * subDensity t s) :=
        (hgauss_meas.comp
          ((measurable_const.mul measurable_id).prodMk
            (measurable_const.prodMk measurable_const))).mul hη_meas
      refine (hη_int.const_mul M).mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_of_nonneg (mul_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _) (hη_nn s))]
      exact mul_le_mul_of_nonneg_right (hM_bd hs hy) (hη_nn s)
  have hgauss_tail : ∀ {s : ℝ}, 0 < s →
      ∫ y in A, gaussianWholeSpaceKernel (2 * s) x y ≤
        (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-ρ ^ 2 / (8 * s)) := fun {s} hs ↦ by
    have hpt : ∀ y ∈ A, gaussianWholeSpaceKernel (2 * s) x y ≤
        (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-ρ ^ 2 / (8 * s)) *
          gaussianWholeSpaceKernel (4 * s) x y := fun y hy ↦ by
      rw [gaussianWholeSpaceKernel_of_pos (by positivity : 0 < 2 * s),
        gaussianWholeSpaceKernel_of_pos (by positivity : 0 < 4 * s),
        show 2 * s / 2 = s by ring, show 4 * s / 2 = 2 * s by ring,
        TauCeti.heatKernel_apply, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
      have hpow : (4 * Real.pi * s) ^ (-(d : ℝ) / 2) =
          (2 : ℝ) ^ ((d : ℝ) / 2) * (4 * Real.pi * (2 * s)) ^ (-(d : ℝ) / 2) := by
        rw [show 4 * Real.pi * (2 * s) = 2 * (4 * Real.pi * s) by ring,
          Real.mul_rpow zero_le_two (by positivity), ← mul_assoc, ← Real.rpow_add two_pos,
          show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
      have hnorm : ρ ≤ ‖x - y‖ := by rwa [norm_sub_rev]
      have hsq : ρ ^ 2 ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ hρ.le hnorm 2
      have hexp : Real.exp (-‖x - y‖ ^ 2 / (4 * s)) ≤
          Real.exp (-ρ ^ 2 / (8 * s)) * Real.exp (-‖x - y‖ ^ 2 / (4 * (2 * s))) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 : -‖x - y‖ ^ 2 / (4 * s) =
            -‖x - y‖ ^ 2 / (8 * s) + -‖x - y‖ ^ 2 / (8 * s) := by
          ring
        have h2 : -‖x - y‖ ^ 2 / (8 * s) ≤ -ρ ^ 2 / (8 * s) := by
          rw [neg_div, neg_div]
          exact neg_le_neg (div_le_div_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 8 * s))
        have h3 : -‖x - y‖ ^ 2 / (4 * (2 * s)) = -‖x - y‖ ^ 2 / (8 * s) := by ring
        linarith
      rw [hpow]
      calc (2 : ℝ) ^ ((d : ℝ) / 2) * (4 * Real.pi * (2 * s)) ^ (-(d : ℝ) / 2) *
            Real.exp (-‖x - y‖ ^ 2 / (4 * s))
          ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (4 * Real.pi * (2 * s)) ^ (-(d : ℝ) / 2) *
              (Real.exp (-ρ ^ 2 / (8 * s)) * Real.exp (-‖x - y‖ ^ 2 / (4 * (2 * s)))) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-ρ ^ 2 / (8 * s)) *
              ((4 * Real.pi * (2 * s)) ^ (-(d : ℝ) / 2) *
                Real.exp (-‖x - y‖ ^ 2 / (4 * (2 * s)))) := by ring
    have hg2 := (isConservativeKilledHeatKernelFamily_gaussian hsys.one_le_dim
      |>.isSymmetricSubMarkovDensity_ambient.integrable (by positivity : 0 < 2 * s) x)
    have hg4 := (isConservativeKilledHeatKernelFamily_gaussian hsys.one_le_dim
      |>.isSymmetricSubMarkovDensity_ambient.integrable (by positivity : 0 < 4 * s) x)
    calc ∫ y in A, gaussianWholeSpaceKernel (2 * s) x y
        ≤ ∫ y in A, (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-ρ ^ 2 / (8 * s)) *
            gaussianWholeSpaceKernel (4 * s) x y :=
          setIntegral_mono_on hg2.integrableOn (hg4.const_mul _).integrableOn hA_meas hpt
      _ = (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-ρ ^ 2 / (8 * s)) *
            ∫ y in A, gaussianWholeSpaceKernel (4 * s) x y := integral_const_mul _ _
      _ ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-ρ ^ 2 / (8 * s)) *
            ∫ y, gaussianWholeSpaceKernel (4 * s) x y :=
          mul_le_mul_of_nonneg_left (setIntegral_le_integral hg4
            (ae_of_all _ fun y ↦ gaussianWholeSpaceKernel_nonneg _ _ _)) (by positivity)
      _ = (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-ρ ^ 2 / (8 * s)) := by
          rw [integral_gaussianWholeSpaceKernel_eq_one (by positivity : 0 < 4 * s) x, mul_one]
  have hRHS_nn : 0 ≤ (2 : ℝ) ^ ((d : ℝ) / 2 + 1) * (8 / ρ ^ 2) ^ (α / 2) * t := by
    positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hRHS_nn,
    ofReal_integral_eq_lintegral_ofReal (hp_amb.integrable ht x).integrableOn
      (ae_of_all _ fun y ↦ hp_amb.nonneg ht x y)]
  have hlhs_swap : (∫⁻ y in A, ENNReal.ofReal (p t x y)) =
      ∫⁻ s in Ioi 0, ENNReal.ofReal (subDensity t s) *
        ∫⁻ y in A, ENNReal.ofReal (gaussianWholeSpaceKernel (2 * s) x y) := by
    have h1 : (∫⁻ y in A, ENNReal.ofReal (p t x y)) =
        ∫⁻ y in A, ∫⁻ s in Ioi 0,
          ENNReal.ofReal (gaussianWholeSpaceKernel (2 * s) x y * subDensity t s) := by
      refine setLIntegral_congr_fun hA_meas fun y hy ↦ ?_
      rw [hrep x y, ofReal_integral_eq_lintegral_ofReal (hslice_int y hy)
        (ae_of_all _ fun s ↦ mul_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _) (hη_nn s))]
    rw [h1, ← lintegral_lintegral_swap hprod_meas.aemeasurable]
    refine lintegral_congr fun s ↦ ?_
    have h2 : (fun y ↦ ENNReal.ofReal (gaussianWholeSpaceKernel (2 * s) x y * subDensity t s)) =
        fun y ↦ ENNReal.ofReal (subDensity t s) *
          ENNReal.ofReal (gaussianWholeSpaceKernel (2 * s) x y) := by
      ext y; rw [mul_comm, ENNReal.ofReal_mul (hη_nn s)]
    rw [h2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hbound_int : IntegrableOn
      (fun s ↦ (2 : ℝ) ^ ((d : ℝ) / 2 + 1) * ((1 - Real.exp (-(8 / ρ ^ 2 * s))) *
        subDensity t s)) (Ioi 0) volume := by
    refine (hη_int.const_mul ((2 : ℝ) ^ ((d : ℝ) / 2 + 1))).mono'
      ((measurable_const.mul (((continuous_const.sub (Real.continuous_exp.comp
        (continuous_const.mul continuous_id).neg)).measurable).mul hη_meas)).aestronglyMeasurable)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs_pos : 0 < s := hs
    have hnn0 : 0 ≤ 1 - Real.exp (-(8 / ρ ^ 2 * s)) := by
      have harg : 0 ≤ 8 / ρ ^ 2 * s := by positivity
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr harg)]
    have hle1 : 1 - Real.exp (-(8 / ρ ^ 2 * s)) ≤ 1 := by
      linarith [Real.exp_pos (-(8 / ρ ^ 2 * s))]
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg hnn0 (hη_nn s)))]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hη_nn s) hle1) (by positivity)
  rw [hlhs_swap]
  calc ∫⁻ s in Ioi 0, ENNReal.ofReal (subDensity t s) *
          ∫⁻ y in A, ENNReal.ofReal (gaussianWholeSpaceKernel (2 * s) x y)
      ≤ ∫⁻ s in Ioi 0, ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2 + 1) *
          ((1 - Real.exp (-(8 / ρ ^ 2 * s))) * subDensity t s)) := by
        refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun s hs ↦ ?_)
        have hs_pos : 0 < s := hs
        have hg2 := (isConservativeKilledHeatKernelFamily_gaussian hsys.one_le_dim
          |>.isSymmetricSubMarkovDensity_ambient.integrable (by positivity : 0 < 2 * s) x)
        rw [← ofReal_integral_eq_lintegral_ofReal hg2.integrableOn
          (ae_of_all _ fun y ↦ gaussianWholeSpaceKernel_nonneg _ _ _),
          ← ENNReal.ofReal_mul (hη_nn s)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hstep1 := mul_le_mul_of_nonneg_left (hgauss_tail hs) (hη_nn s)
        have hstep2 : Real.exp (-ρ ^ 2 / (8 * s)) ≤ 2 * (1 - Real.exp (-(8 / ρ ^ 2 * s))) := by
          have hz : 0 < 8 / ρ ^ 2 * s := by positivity
          have heq : -ρ ^ 2 / (8 * s) = -(8 / ρ ^ 2 * s)⁻¹ := by
            field_simp [hρ.ne', hs.ne']
          rw [heq]
          exact exp_neg_inv_le_two_mul_one_sub_exp_neg hz
        have h2pow : (2 : ℝ) ^ ((d : ℝ) / 2 + 1) = (2 : ℝ) ^ ((d : ℝ) / 2) * 2 := by
          rw [Real.rpow_add two_pos, Real.rpow_one]
        calc subDensity t s * ∫ y in A, gaussianWholeSpaceKernel (2 * s) x y
            ≤ subDensity t s *
              ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-ρ ^ 2 / (8 * s))) := hstep1
          _ ≤ subDensity t s *
                ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 * (1 - Real.exp (-(8 / ρ ^ 2 * s))))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hstep2 (by positivity)) (hη_nn s)
          _ = (2 : ℝ) ^ ((d : ℝ) / 2 + 1) *
                ((1 - Real.exp (-(8 / ρ ^ 2 * s))) * subDensity t s) := by
              rw [h2pow]; ring
    _ = ENNReal.ofReal (∫ s in Ioi 0, (2 : ℝ) ^ ((d : ℝ) / 2 + 1) *
          ((1 - Real.exp (-(8 / ρ ^ 2 * s))) * subDensity t s)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hbound_int]
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hs_pos : 0 < s := hs
        have hnn0 : 0 ≤ 1 - Real.exp (-(8 / ρ ^ 2 * s)) := by
          have harg : 0 ≤ 8 / ρ ^ 2 * s := by positivity
          linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr harg)]
        exact mul_nonneg (by positivity) (mul_nonneg hnn0 (hη_nn s))
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2 + 1) * (8 / ρ ^ 2) ^ (α / 2) * t) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul,
          stable_subordinator_one_sub_exp hη_meas hη_nn hη_int hη_one (t := t) (β := α / 2)
            (u := 8 / ρ ^ 2) (by positivity) (hlap (8 / ρ ^ 2) (by positivity))]
        calc (2 : ℝ) ^ ((d : ℝ) / 2 + 1) * (1 - Real.exp (-(t * (8 / ρ ^ 2) ^ (α / 2))))
            ≤ (2 : ℝ) ^ ((d : ℝ) / 2 + 1) * (t * (8 / ρ ^ 2) ^ (α / 2)) :=
              mul_le_mul_of_nonneg_left one_sub_exp_neg_le (by positivity)
          _ = (2 : ℝ) ^ ((d : ℝ) / 2 + 1) * (8 / ρ ^ 2) ^ (α / 2) * t := by ring

/-! ### Double-Jump Lower Bound for Killed Transition Density on Compactly Contained Sets -/

private lemma prob_X_mem_eq_integral
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    (prob z).real {ω | X t ω ∈ B} = ∫ y in B, p t z y := by
  have : IsProbabilityMeasure (prob z) := hsys.isProbabilityMeasure z
  have hcyl := hsys.markov_cylinder (m := 0) Fin.elim0 le_rfl ht
    (fun i ↦ Fin.elim0 i) (Fin.elim0 : Fin 0 → Set (EuclideanSpace ℝ (Fin d)))
    (fun i ↦ Fin.elim0 i) hB z
  let C0 : Fin 0 → Set (EuclideanSpace ℝ (Fin d)) := Fin.elim0
  have h1 :
      ({ω | (∀ i : Fin 0, X (Fin.elim0 i) ω ∈ C0 i) ∧ X (0 + t) ω ∈ B} : Set Ω) =
      {ω | X t ω ∈ B} := by
    ext ω; simp
  have h2 : ({ω | ∀ i : Fin 0, X (Fin.elim0 i) ω ∈ C0 i} : Set Ω) = univ := by
    ext ω; simp
  rw [h1, h2, Measure.restrict_univ] at hcyl
  rw [hcyl]
  have hae : (fun ω ↦ ∫ y in B, p t (X 0 ω) y) =ᵐ[prob z]
      fun _ ↦ ∫ y in B, p t z y := by
    filter_upwards [hsys.ae_start_rightCont z] with ω ⟨hX0, _⟩
    simp [hX0]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- Small-time killed-process lower bound for jumping into an interior closed ball. -/
theorem exists_killed_ball_jump_lower
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    (hα : α < 2) {D V : Set (EuclideanSpace ℝ (Fin d))}
    (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hball3 : closedBall x₀ (3 * r) ⊆ D)
    (_hV_open : IsOpen V) (hV_cl : closure V ⊆ D \ closedBall x₀ r)
    {c_jump : ℝ} (hcj_pos : 0 < c_jump)
    (hcj : ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ z ∈ D, ∀ y ∈ D, c_jump * h ≤ p h z y) :
    ∃ h₀ > 0, ∀ {h : ℝ}, 0 < h → h ≤ h₀ → ∀ z ∈ V,
      (c_jump * volume.real (closedBall x₀ r) / 2) * h ≤
        ∫ y in closedBall x₀ r, pD D h z y := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := closedBall x₀ r
  have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
  have hB_sub_D : B ⊆ D := (closedBall_subset_closedBall (by linarith)).trans hball3
  have hvolB_pos : 0 < volume.real B := by
    have hball_pos : 0 < volume (ball x₀ r) := Metric.measure_ball_pos volume x₀ hr
    have hfin : volume B < ⊤ := measure_closedBall_lt_top
    exact ENNReal.toReal_pos (lt_of_lt_of_le hball_pos (measure_mono ball_subset_closedBall)).ne'
      hfin.ne
  by_cases hV_empty : V = ∅
  · exact ⟨1, one_pos, fun _ _ z hz ↦ (hV_empty ▸ hz).elim⟩
  have hV_ne : V.Nonempty := nonempty_iff_ne_empty.mpr hV_empty
  have hDc : Dᶜ.Nonempty := compl_nonempty_of_isBounded_euclidean hsys.one_le_dim hD_bdd
  have hclV_sub_D : closure V ⊆ D := hV_cl.trans sdiff_subset
  have hclV_comp : IsCompact (closure V) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure (hD_bdd.subset hclV_sub_D)
  obtain ⟨z₀, hz₀_cl, hz₀_min⟩ :=
    hclV_comp.exists_isMinOn hV_ne.closure (continuous_boundaryDist D).continuousOn
  have hmV_pos : 0 < boundaryDist D z₀ :=
    (boundaryDist_pos_iff hD_open hDc).mpr (hclV_sub_D hz₀_cl)
  let ρ : ℝ := min (2 * r) (boundaryDist D z₀)
  have hρ_pos : 0 < ρ := lt_min (by positivity) hmV_pos
  have hB_dist : ∀ y ∈ B, 2 * r ≤ boundaryDist D y := fun y hy ↦ by
    have hnot : ∀ w ∈ Dᶜ, 2 * r ≤ dist y w := fun w hw ↦ by
      have hw3 : 3 * r < dist w x₀ := by
        by_contra hle; push Not at hle
        exact hw (hball3 (mem_closedBall.mpr hle))
      have hyr : dist y x₀ ≤ r := mem_closedBall.mp hy
      have htri := dist_triangle w y x₀
      rw [dist_comm w y] at htri
      linarith
    exact Metric.le_infDist hDc |>.mpr hnot
  let G : Set (EuclideanSpace ℝ (Fin d)) := {w | boundaryDist D w < ρ / 2}
  have hG_open : IsOpen G := isOpen_lt (continuous_boundaryDist D) continuous_const
  have hG_meas : MeasurableSet G := hG_open.measurableSet
  have hDc_sub_G : Dᶜ ⊆ G := fun w hw ↦ by
    change boundaryDist D w < ρ / 2
    rw [boundaryDist_eq_zero_of_notMem hw]; exact half_pos hρ_pos
  have hG_B_far : ∀ w ∈ G, ∀ y ∈ B, ρ / 2 ≤ ‖y - w‖ := fun w hw y hy ↦ by
    have h1 : ρ ≤ boundaryDist D y := (min_le_left _ _).trans (hB_dist y hy)
    have h2 : boundaryDist D w < ρ / 2 := hw
    have hlip := abs_boundaryDist_sub_le D y w
    rw [dist_eq_norm] at hlip
    linarith [(abs_le.mp hlip).2]
  have hG_V_far : ∀ z ∈ V, ∀ w ∈ G, ρ / 2 ≤ ‖w - z‖ := fun z hz w hw ↦ by
    have h1 : ρ ≤ boundaryDist D z :=
      (min_le_right _ _).trans (hz₀_min (subset_closure hz))
    have h2 : boundaryDist D w < ρ / 2 := hw
    have hlip := abs_boundaryDist_sub_le D z w
    rw [dist_eq_norm, norm_sub_rev] at hlip
    linarith [(abs_le.mp hlip).2]
  let C₂ : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2 + 1) * (8 / (ρ / 2) ^ 2) ^ (α / 2)
  let C₄ : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2 + 1) * (8 / (ρ / 4) ^ 2) ^ (α / 2)
  have hC₂_pos : 0 < C₂ := by positivity
  have hC₄_pos : 0 < C₄ := by positivity
  let h₀ : ℝ := min 1 (min (1 / (2 * C₄)) (c_jump * volume.real B / (4 * C₂ * C₄)))
  have hh₀_pos : 0 < h₀ := lt_min one_pos (lt_min (by positivity) (by positivity))
  refine ⟨h₀, hh₀_pos, fun {h} hh_pos hh_le z hz ↦ ?_⟩
  have : IsProbabilityMeasure (prob z) := hsys.isProbabilityMeasure z
  have hh_le1 : h ≤ 1 := hh_le.trans (min_le_left _ _)
  have hh_C4 : C₄ * h ≤ 1 / 2 := by
    have h1 : h ≤ 1 / (2 * C₄) := hh_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := mul_le_mul_of_nonneg_left h1 hC₄_pos.le
    have h3 : C₄ * (1 / (2 * C₄)) = 1 / 2 := by field_simp [hC₄_pos.ne']
    linarith
  have hh_quad : 2 * C₂ * C₄ * h ^ 2 ≤ (c_jump * volume.real B / 2) * h := by
    have h1 : h ≤ c_jump * volume.real B / (4 * C₂ * C₄) :=
      hh_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * C₂ * C₄ * h)
    have h3 : 2 * C₂ * C₄ * h * (c_jump * volume.real B / (4 * C₂ * C₄)) =
        (c_jump * volume.real B / 2) * h := by field_simp [hC₂_pos.ne', hC₄_pos.ne']; ring
    nlinarith
  let A_far : Set (EuclideanSpace ℝ (Fin d)) := {y | ρ / 4 ≤ ‖y - z‖}
  have hA_far_meas : MeasurableSet A_far :=
    isClosed_le continuous_const (continuous_id.sub continuous_const).norm |>.measurableSet
  have hdouble_n : ∀ n : ℕ, 1 ≤ n →
      (prob z).real ({ω | (∃ j : Fin (2 ^ n - 1),
          X (((j.1 + 1 : ℕ) : ℝ) * (h / (2 : ℝ) ^ n)) ω ∈ G) ∧ X h ω ∈ B}) ≤
        2 * C₂ * C₄ * h ^ 2 := by
    intro n hn
    let dt : ℝ := h / (2 : ℝ) ^ n
    have hdt_pos : 0 < dt := div_pos hh_pos (by positivity)
    let N : ℕ := 2 ^ n - 1
    have hN_lt : ∀ j : Fin N, ((j.1 + 1 : ℕ) : ℝ) * dt < h := fun j ↦ by
      have hj : j.1 + 1 < 2 ^ n := by omega
      have hcast : ((j.1 + 1 : ℕ) : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast hj
      calc ((j.1 + 1 : ℕ) : ℝ) * dt
          < (2 : ℝ) ^ n * dt := mul_lt_mul_of_pos_right hcast hdt_pos
        _ = h := by dsimp only [dt]; field_simp [(by positivity : (2 : ℝ) ^ n ≠ 0)]
    let H : Fin N → Set Ω := fun j ↦
      {ω | (∀ i : Fin j.1, X (((i.1 + 1 : ℕ) : ℝ) * dt) ω ∈ Gᶜ) ∧
        X (((j.1 + 1 : ℕ) : ℝ) * dt) ω ∈ G}
    have hH_meas : ∀ j : Fin N, MeasurableSet (H j) := fun j ↦ by
      have heq : H j = (⋂ i : Fin j.1, X (((i.1 + 1 : ℕ) : ℝ) * dt) ⁻¹' Gᶜ) ∩
          X (((j.1 + 1 : ℕ) : ℝ) * dt) ⁻¹' G := by ext ω; simp [H]
      rw [heq]
      exact (MeasurableSet.iInter fun i : Fin j.1 ↦
        hsys.measurable_X (mul_nonneg (Nat.cast_nonneg _) hdt_pos.le) hG_meas.compl).inter
        (hsys.measurable_X (mul_nonneg (Nat.cast_nonneg _) hdt_pos.le) hG_meas)
    have hH_disj : Pairwise (Function.onFun Disjoint H) := fun j₁ j₂ hne ↦ by
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact h2.1 ⟨j₁.1, hlt⟩ h1.2
      · exact h1.1 ⟨j₂.1, hgt⟩ h2.2
    have hH_union : (⋃ j : Fin N, H j) =
        {ω | ∃ j : Fin N, X (((j.1 + 1 : ℕ) : ℝ) * dt) ω ∈ G} := by
      ext ω
      simp only [mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨j, _, hj⟩; exact ⟨j, hj⟩
      · intro h
        exact exists_least_fin h
    have hcyl_H : ∀ (j : Fin N) {S : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet S →
        (prob z).real (H j ∩ {ω | X h ω ∈ S}) =
          ∫ ω in H j, (∫ y in S, p (h - ((j.1 + 1 : ℕ) : ℝ) * dt)
            (X (((j.1 + 1 : ℕ) : ℝ) * dt) ω) y) ∂(prob z) := by
      intro j S hS
      let sj : ℝ := ((j.1 + 1 : ℕ) : ℝ) * dt
      let tj : ℝ := h - sj
      have hsj_nn : 0 ≤ sj := by positivity
      have htj_pos : 0 < tj := sub_pos.mpr (hN_lt j)
      let r_vec : Fin (j.1 + 1) → ℝ := fun i ↦ ((i.1 + 1 : ℕ) : ℝ) * dt
      let A_vec : Fin (j.1 + 1) → Set (EuclideanSpace ℝ (Fin d)) :=
        fun i ↦ if i.1 < j.1 then Gᶜ else G
      have hH_eq : H j = {ω | ∀ i : Fin (j.1 + 1), X (r_vec i) ω ∈ A_vec i} := by
        ext ω
        simp only [H, mem_ofPred_eq, r_vec, A_vec]
        constructor
        · rintro ⟨h1, h2⟩ i
          by_cases hi : i.1 < j.1
          · simpa [hi] using h1 ⟨i.1, hi⟩
          · have heq : i.1 = j.1 := by omega
            simpa [hi, heq] using h2
        · intro hall
          refine ⟨fun i ↦ ?_, ?_⟩
          · have := hall ⟨i.1, Nat.lt_succ_of_lt i.2⟩
            simpa [i.2] using this
          · have := hall ⟨j.1, Nat.lt_succ_self j.1⟩
            simpa using this
      have hA_m : ∀ i, MeasurableSet (A_vec i) := fun i ↦ by
        dsimp only [A_vec]; split_ifs <;> [exact hG_meas.compl; exact hG_meas]
      have hr_bd : ∀ i : Fin (j.1 + 1), 0 ≤ r_vec i ∧ r_vec i ≤ sj := fun i ↦
        ⟨by positivity, mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) hdt_pos.le⟩
      have hmc := hsys.markov_cylinder r_vec hsj_nn htj_pos hr_bd A_vec hA_m hS z
      rw [show sj + tj = h by dsimp only [tj]; ring] at hmc
      have hset_eq : {ω | (∀ i : Fin (j.1 + 1), X (r_vec i) ω ∈ A_vec i) ∧ X h ω ∈ S} =
          H j ∩ {ω | X h ω ∈ S} := by rw [hH_eq]; rfl
      rw [hset_eq, ← hH_eq] at hmc
      exact hmc
    have hp_amb := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
    have hH_sum : ∑ j : Fin N, (prob z).real (H j) ≤ 2 * C₄ * h := by
      have hterm : ∀ j : Fin N, (1 / 2) * (prob z).real (H j) ≤
          (prob z).real (H j ∩ {ω | X h ω ∈ A_far}) := fun j ↦ by
        rw [hcyl_H j hA_far_meas]
        let sj : ℝ := ((j.1 + 1 : ℕ) : ℝ) * dt
        let tj : ℝ := h - sj
        have htj_pos : 0 < tj := sub_pos.mpr (hN_lt j)
        have htj_le : tj ≤ h := by dsimp only [tj, sj]; linarith [show 0 ≤ sj by positivity]
        have hinner_ge : ∀ ω ∈ H j, (1 / 2 : ℝ) ≤ ∫ y in A_far, p tj (X sj ω) y :=
          fun ω hω ↦ by
          have hwG : X sj ω ∈ G := hω.2
          have hcompl_sub : A_farᶜ ⊆ {y | ρ / 4 ≤ ‖y - X sj ω‖} := fun y hy ↦ by
            have hyz : ‖y - z‖ < ρ / 4 := by
              change ¬(ρ / 4 ≤ ‖y - z‖) at hy; linarith
            have hwz : ρ / 2 ≤ ‖X sj ω - z‖ := hG_V_far z hz (X sj ω) hwG
            have htri : ‖X sj ω - z‖ ≤ ‖X sj ω - y‖ + ‖y - z‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (X sj ω - y) (y - z)
            rw [norm_sub_rev (X sj ω) y] at htri
            change ρ / 4 ≤ ‖y - X sj ω‖
            linarith
          have hcompl_le : ∫ y in A_farᶜ, p tj (X sj ω) y ≤ 1 / 2 := by
            calc ∫ y in A_farᶜ, p tj (X sj ω) y
                ≤ ∫ y in {y | ρ / 4 ≤ ‖y - X sj ω‖}, p tj (X sj ω) y :=
                  setIntegral_mono_set (hp_amb.integrable htj_pos _).integrableOn
                    (ae_of_all _ fun y ↦ hp_amb.nonneg htj_pos _ _) hcompl_sub.eventuallySubset
              _ ≤ C₄ * tj := stable_jump_tail_bound hsys hα (by positivity) htj_pos (X sj ω)
              _ ≤ C₄ * h := mul_le_mul_of_nonneg_left htj_le hC₄_pos.le
              _ ≤ 1 / 2 := hh_C4
          have hsplit := integral_add_compl hA_far_meas (hp_amb.integrable htj_pos (X sj ω))
          have hone : ∫ y, p tj (X sj ω) y = 1 := by
            simpa [survivalProb_apply] using hsys.killedFamily.conservative htj_pos (X sj ω)
          linarith
        have hint_rhs :
            IntegrableOn (fun ω ↦ ∫ y in A_far, p tj (X sj ω) y) (H j) (prob z) := by
          have hm : Measurable (fun ω ↦ ∫ y in A_far, p tj (X sj ω) y) :=
            (hp_amb.measurable.comp (measurable_const.prodMk
              (((hsys.measurable_X (by positivity)).comp measurable_fst).prodMk
                measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
          refine (integrableOn_const (C := (1 : ℝ)) (measure_ne_top (prob z) (H j))).mono'
            hm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
          rw [Real.norm_of_nonneg (integral_nonneg fun y ↦ hp_amb.nonneg htj_pos _ _)]
          exact (setIntegral_le_integral (hp_amb.integrable htj_pos _)
            (ae_of_all _ fun y ↦ hp_amb.nonneg htj_pos _ _)).trans_eq
            (by simpa [survivalProb_apply] using hsys.killedFamily.conservative htj_pos _)
        have hmon := setIntegral_mono_on
          (integrableOn_const (C := (1 / 2 : ℝ)) (measure_ne_top (prob z) (H j)))
          hint_rhs (hH_meas j) hinner_ge
        rwa [setIntegral_const, smul_eq_mul, mul_comm] at hmon
      have hdisj_far :
          Pairwise (Function.onFun Disjoint fun j : Fin N ↦ H j ∩ {ω | X h ω ∈ A_far}) :=
        fun j₁ j₂ hne ↦ (hH_disj hne).mono inter_subset_left inter_subset_left
      have hsum_le : (1 / 2) * ∑ j : Fin N, (prob z).real (H j) ≤
          (prob z).real {ω | X h ω ∈ A_far} := by
        rw [Finset.mul_sum]
        calc ∑ j : Fin N, (1 / 2) * (prob z).real (H j)
            ≤ ∑ j : Fin N, (prob z).real (H j ∩ {ω | X h ω ∈ A_far}) :=
              Finset.sum_le_sum fun j _ ↦ hterm j
          _ = (prob z).real (⋃ j : Fin N, (H j ∩ {ω | X h ω ∈ A_far})) := by
              rw [measureReal_iUnion_fintype hdisj_far
                (fun j ↦ (hH_meas j).inter (hsys.measurable_X hh_pos.le hA_far_meas))]
          _ ≤ (prob z).real {ω | X h ω ∈ A_far} :=
              measureReal_mono (iUnion_subset fun _ ↦ inter_subset_right)
      have hfar_le : (prob z).real {ω | X h ω ∈ A_far} ≤ C₄ * h := by
        rw [prob_X_mem_eq_integral hsys hA_far_meas hh_pos z]
        exact stable_jump_tail_bound hsys hα (by positivity) hh_pos z
      linarith
    have hdisj_B :
        Pairwise (Function.onFun Disjoint fun j : Fin N ↦ H j ∩ {ω | X h ω ∈ B}) :=
      fun j₁ j₂ hne ↦ (hH_disj hne).mono inter_subset_left inter_subset_left
    have hset_eq :
        {ω | (∃ j : Fin N, X (((j.1 + 1 : ℕ) : ℝ) * dt) ω ∈ G) ∧ X h ω ∈ B} =
        ⋃ j : Fin N, (H j ∩ {ω | X h ω ∈ B}) := by
      rw [← iUnion_inter, hH_union]; rfl
    rw [hset_eq, measureReal_iUnion_fintype hdisj_B
      (fun j ↦ (hH_meas j).inter (hsys.measurable_X hh_pos.le hB_meas))]
    have htermB : ∀ j : Fin N, (prob z).real (H j ∩ {ω | X h ω ∈ B}) ≤
        C₂ * h * (prob z).real (H j) := fun j ↦ by
      rw [hcyl_H j hB_meas]
      let sj : ℝ := ((j.1 + 1 : ℕ) : ℝ) * dt
      let tj : ℝ := h - sj
      have htj_pos : 0 < tj := sub_pos.mpr (hN_lt j)
      have htj_le : tj ≤ h := by dsimp only [tj, sj]; linarith [show 0 ≤ sj by positivity]
      have hinner_le : ∀ ω ∈ H j, ∫ y in B, p tj (X sj ω) y ≤ C₂ * h :=
        fun ω hω ↦ by
        have hsub : B ⊆ {y | ρ / 2 ≤ ‖y - X sj ω‖} :=
          fun y hy ↦ hG_B_far (X sj ω) hω.2 y hy
        calc ∫ y in B, p tj (X sj ω) y
            ≤ ∫ y in {y | ρ / 2 ≤ ‖y - X sj ω‖}, p tj (X sj ω) y :=
              setIntegral_mono_set (hp_amb.integrable htj_pos _).integrableOn
                (ae_of_all _ fun y ↦ hp_amb.nonneg htj_pos _ _) hsub.eventuallySubset
          _ ≤ C₂ * tj := stable_jump_tail_bound hsys hα (by positivity) htj_pos (X sj ω)
          _ ≤ C₂ * h := mul_le_mul_of_nonneg_left htj_le hC₂_pos.le
      have hint_lhs : IntegrableOn (fun ω ↦ ∫ y in B, p tj (X sj ω) y) (H j) (prob z) := by
        have hm : Measurable (fun ω ↦ ∫ y in B, p tj (X sj ω) y) :=
          (hp_amb.measurable.comp (measurable_const.prodMk
            (((hsys.measurable_X (by positivity)).comp measurable_fst).prodMk
              measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
        refine (integrableOn_const (C := (1 : ℝ)) (measure_ne_top (prob z) (H j))).mono'
          hm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun y ↦ hp_amb.nonneg htj_pos _ _)]
        exact (setIntegral_le_integral (hp_amb.integrable htj_pos _)
          (ae_of_all _ fun y ↦ hp_amb.nonneg htj_pos _ _)).trans_eq
          (by simpa [survivalProb_apply] using hsys.killedFamily.conservative htj_pos _)
      have hmon := setIntegral_mono_on hint_lhs
        (integrableOn_const (C := C₂ * h) (measure_ne_top (prob z) (H j))) (hH_meas j) hinner_le
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at hmon
    calc ∑ j : Fin N, (prob z).real (H j ∩ {ω | X h ω ∈ B})
        ≤ ∑ j : Fin N, C₂ * h * (prob z).real (H j) := Finset.sum_le_sum fun j _ ↦ htermB j
      _ = C₂ * h * ∑ j : Fin N, (prob z).real (H j) := (Finset.mul_sum _ _ _).symm
      _ ≤ C₂ * h * (2 * C₄ * h) := mul_le_mul_of_nonneg_left hH_sum (by positivity)
      _ = 2 * C₂ * C₄ * h ^ 2 := by ring
  let E : ℕ → Set Ω := fun k ↦
    {ω | (∃ j : Fin (2 ^ (k + 1) - 1),
      X (((j.1 + 1 : ℕ) : ℝ) * (h / (2 : ℝ) ^ (k + 1))) ω ∈ G) ∧ X h ω ∈ B}
  have hE_mono : Monotone E := fun k₁ k₂ hk ↦ by
    refine monotone_nat_of_le_succ (fun k ω hω ↦ ⟨?_, hω.2⟩) hk
    obtain ⟨j, hj⟩ := hω.1
    refine ⟨⟨2 * j.1 + 1, by
      have : j.1 + 1 < 2 ^ (k + 1) := by have := j.2; omega
      have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
      omega⟩, ?_⟩
    have heq : (((2 * j.1 + 1 + 1 : ℕ) : ℝ) * (h / (2 : ℝ) ^ (k + 2))) =
        ((j.1 + 1 : ℕ) : ℝ) * (h / (2 : ℝ) ^ (k + 1)) := by
      rw [show (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) by ring]; push_cast; ring
    rwa [heq]
  have hae_sub : ∀ᵐ ω ∂(prob z),
      (exitTime D ω ≤ ENNReal.ofReal h ∧ X h ω ∈ B) → ω ∈ ⋃ k, E k := by
    filter_upwards [hsys.ae_start_rightCont z, hsys.ae_exitTime_eq_sInf hD_open z] with
      ω ⟨_, hrc⟩ hτ ⟨hτ_le, hXhB⟩
    have hex_s : ∃ s ∈ Ico (0 : ℝ) h, X s ω ∉ D := by
      by_contra hall
      push Not at hall
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
        Metric.isOpen_iff.mp hD_open (X h ω) (hB_sub_D hXhB)
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
        Metric.continuousWithinAt_iff.mp (hrc h hh_pos.le) δ₁ hδ₁_pos
      have hstay : ∀ s ∈ Ico (0 : ℝ) (h + δ₂), X s ω ∈ D := fun s hs ↦ by
        rcases lt_or_ge s h with hlt | hge
        · exact hall s ⟨hs.1, hlt⟩
        · exact hδ₁ (hδ₂ hge
            (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [hs.2]))
      have hge_inf : ENNReal.ofReal (h + δ₂) ≤ exitTime D ω := by
        rw [hτ]
        refine le_sInf ?_
        rintro r ⟨s, hs0, rfl, hnot⟩
        refine ENNReal.ofReal_le_ofReal ?_
        by_contra hlt; push Not at hlt
        exact hnot (hstay s ⟨hs0, hlt⟩)
      have hlt_ofReal : ENNReal.ofReal h < ENNReal.ofReal (h + δ₂) :=
        ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith)
      exact not_le_of_gt hlt_ofReal (hge_inf.trans hτ_le)
    obtain ⟨s, ⟨hs0, hsh⟩, hsnot⟩ := hex_s
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
      Metric.isOpen_iff.mp hG_open (X s ω) (hDc_sub_G hsnot)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
      Metric.continuousWithinAt_iff.mp (hrc s hs0) δ₁ hδ₁_pos
    obtain ⟨k, hk⟩ := exists_nat_gt (h / min δ₂ (h - s))
    have h2k_gt : h / min δ₂ (h - s) < (2 : ℝ) ^ (k + 1) := by
      have hlt2 : (k : ℝ) < (2 : ℝ) ^ (k + 1) := by
        exact_mod_cast (Nat.lt_succ_self k).trans Nat.lt_two_pow_self
      linarith
    let dt : ℝ := h / (2 : ℝ) ^ (k + 1)
    have hdt_pos : 0 < dt := div_pos hh_pos (by positivity)
    have hdt_lt : dt < min δ₂ (h - s) := by
      dsimp only [dt]
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ (lt_min hδ₂_pos (sub_pos.mpr hsh))] at h2k_gt
      linarith
    let m : ℕ := Nat.floor (s / dt)
    have hm_le : (m : ℝ) * dt ≤ s := by
      have := Nat.floor_le (div_nonneg hs0 hdt_pos.le)
      exact (le_div_iff₀ hdt_pos).mp this
    have hs_lt : s < ((m + 1 : ℕ) : ℝ) * dt := by
      have := Nat.lt_floor_add_one (s / dt)
      have h1 := (div_lt_iff₀ hdt_pos).mp this
      push_cast; linarith
    have hu_lt_h : ((m + 1 : ℕ) : ℝ) * dt < h := by
      have : ((m + 1 : ℕ) : ℝ) * dt = (m : ℝ) * dt + dt := by push_cast; ring
      linarith [hdt_lt.trans_le (min_le_right _ _)]
    have hm_lt : m < 2 ^ (k + 1) - 1 := by
      have h1 : ((m + 1 : ℕ) : ℝ) * dt < (2 : ℝ) ^ (k + 1) * dt := by
        simpa [dt, mul_div_cancel₀ h (by positivity : (2 : ℝ) ^ (k + 1) ≠ 0)] using hu_lt_h
      have h2 : ((m + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (k + 1) :=
        (mul_lt_mul_iff_left₀ hdt_pos).mp h1
      have h3 : m + 1 < 2 ^ (k + 1) := by exact_mod_cast h2
      omega
    have hdist_u : dist (((m + 1 : ℕ) : ℝ) * dt) s < δ₂ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      have : ((m + 1 : ℕ) : ℝ) * dt = (m : ℝ) * dt + dt := by push_cast; ring
      linarith [hdt_lt.trans_le (min_le_left _ _)]
    refine mem_iUnion.mpr ⟨k, ⟨⟨m, hm_lt⟩, hδ₁ (hδ₂ hs_lt.le hdist_u)⟩, hXhB⟩
  have hbad_le : (prob z).real {ω | exitTime D ω ≤ ENNReal.ofReal h ∧ X h ω ∈ B} ≤
      2 * C₂ * C₄ * h ^ 2 := by
    have hprob_le : prob z {ω | exitTime D ω ≤ ENNReal.ofReal h ∧ X h ω ∈ B} ≤
        ENNReal.ofReal (2 * C₂ * C₄ * h ^ 2) := by
      calc prob z {ω | exitTime D ω ≤ ENNReal.ofReal h ∧ X h ω ∈ B}
          ≤ prob z (⋃ k, E k) := measure_mono_ae hae_sub
        _ = ⨆ k, prob z (E k) := hE_mono.measure_iUnion
        _ ≤ ENNReal.ofReal (2 * C₂ * C₄ * h ^ 2) := by
            refine iSup_le fun k ↦ ?_
            have hk := hdouble_n (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
            rw [measureReal_def] at hk
            rw [← ENNReal.ofReal_toReal (measure_ne_top (prob z) (E k))]
            exact ENNReal.ofReal_le_ofReal hk
    rw [measureReal_def]
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hprob_le)
  have hsplit_prob : (prob z).real {ω | X h ω ∈ B} =
      (prob z).real {ω | ENNReal.ofReal h < exitTime D ω ∧ X h ω ∈ B} +
        (prob z).real {ω | exitTime D ω ≤ ENNReal.ofReal h ∧ X h ω ∈ B} := by
    have h1 : {ω | X h ω ∈ B} =
        {ω | ENNReal.ofReal h < exitTime D ω ∧ X h ω ∈ B} ∪
          {ω | exitTime D ω ≤ ENNReal.ofReal h ∧ X h ω ∈ B} := by
      ext ω; simp only [mem_union, mem_ofPred_eq]
      constructor
      · intro hB; rcases lt_or_ge (ENNReal.ofReal h) (exitTime D ω) with hlt | hle
        exacts [Or.inl ⟨hlt, hB⟩, Or.inr ⟨hle, hB⟩]
      · rintro (⟨_, hB⟩ | ⟨_, hB⟩) <;> exact hB
    have hdisj : Disjoint {ω | ENNReal.ofReal h < exitTime D ω ∧ X h ω ∈ B}
        {ω | exitTime D ω ≤ ENNReal.ofReal h ∧ X h ω ∈ B} := by
      rw [Set.disjoint_left]; intro ω h1 h2; exact not_le_of_gt h1.1 h2.1
    have hm2 : MeasurableSet {ω | exitTime D ω ≤ ENNReal.ofReal h ∧ X h ω ∈ B} :=
      ((hsys.measurable_exitTime hD_open) measurableSet_Iic).inter
        (hsys.measurable_X hh_pos.le hB_meas)
    rw [h1, measureReal_union hdisj hm2]
  have hkilled_eq := hsys.killed_transition_law hD_open hB_meas hB_sub_D hh_pos z
  have hfree_eq := prob_X_mem_eq_integral hsys hB_meas hh_pos z
  have hfree_lb : c_jump * volume.real B * h ≤ ∫ y in B, p h z y := by
    have hzD : z ∈ D := hclV_sub_D (subset_closure hz)
    have hmon := setIntegral_mono_on
      (integrableOn_const (C := c_jump * h) (measure_closedBall_lt_top.ne))
      (hsys.killedFamily.isSymmetricSubMarkovDensity_ambient.integrable hh_pos z).integrableOn
      hB_meas (fun y hy ↦ hcj hh_pos hh_le1 z hzD y (hB_sub_D hy))
    rw [setIntegral_const, smul_eq_mul] at hmon
    linarith
  linarith

/-! ### Discrete Iterated Killed Operator and Telescoping Against $\varphi$ -/

/-- $k$-fold iteration of the restricted integral operator on $A$ with step size $h$. -/
noncomputable def iterOp
    (q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ) :
    ℕ → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ
  | 0, f, x => f x
  | k + 1, f, x => ∫ y in A, q h x y * iterOp q A h k f y

/-- Measurability of the iterated kernel operator `iterOp`. -/
theorem iterOp_measurable
    {q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : Measurable (fun w : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      q w.1 w.2.1 w.2.2))
    (A : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ) (k : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    Measurable (iterOp q A h k f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
      have hprod : Measurable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          q h xy.1 xy.2 * iterOp q A h k f xy.2) :=
        (hq.comp (measurable_const.prodMk measurable_id)).mul (ih.comp measurable_snd)
      exact hprod.stronglyMeasurable.integral_prod_right'.measurable

/-- Nonnegativity of the iterated kernel operator `iterOp`. -/
theorem iterOp_nonneg
    {q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {h : ℝ} (hq_nn : ∀ x y, 0 ≤ q h x y)
    (A : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∀ x, 0 ≤ iterOp q A h k f x := by
  induction k with
  | zero => exact hf
  | succ k ih =>
      intro x
      exact integral_nonneg fun y ↦ mul_nonneg (hq_nn x y) (ih y)

/-- Uniform upper bound for the iterated sub-Markov operator `iterOp`. -/
theorem iterOp_le_const
    {D A : Set (EuclideanSpace ℝ (Fin d))} {q : ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : IsSymmetricSubMarkovDensity D q volume) (hA_meas : MeasurableSet A) (hAD : A ⊆ D)
    {h : ℝ} (hh : 0 < h) (k : ℕ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_m : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) {M : ℝ} (hM : 0 ≤ M)
    (hf_le : ∀ x ∈ D, f x ≤ M) :
    ∀ x ∈ D, iterOp q A h k f x ≤ M := by
  induction k with
  | zero => exact hf_le
  | succ k ih =>
      intro x _
      have hm := iterOp_measurable hq.measurable A h k hf_m
      have hint : IntegrableOn (fun y ↦ q h x y * iterOp q A h k f y) A volume := by
        refine ((hq.integrableOn hh x).mono_set hAD |>.mul_const M).mono'
          ((hq.measurable.comp (measurable_const.prodMk
            (measurable_const.prodMk measurable_id))).mul hm).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem hA_meas] with y hy
        rw [Real.norm_of_nonneg (mul_nonneg (hq.nonneg hh x y)
            (iterOp_nonneg (hq.nonneg hh) A k hf_nn y))]
        exact mul_le_mul_of_nonneg_left (ih y (hAD hy)) (hq.nonneg hh x y)
      calc ∫ y in A, q h x y * iterOp q A h k f y
          ≤ ∫ y in A, q h x y * M :=
            setIntegral_mono_on hint ((hq.integrableOn hh x).mono_set hAD |>.mul_const M) hA_meas
              fun y hy ↦ mul_le_mul_of_nonneg_left (ih y (hAD hy)) (hq.nonneg hh x y)
        _ = (∫ y in A, q h x y) * M := integral_mul_const _ _
        _ ≤ (∫ y in D, q h x y) * M := mul_le_mul_of_nonneg_right
            (setIntegral_mono_set (hq.integrableOn hh x) (ae_of_all _ fun y ↦ hq.nonneg hh x y)
              hAD.eventuallySubset) hM
        _ ≤ 1 * M := mul_le_mul_of_nonneg_right
            (by simpa [survivalProb_apply] using hq.survivalProb_le_one hh x) hM
        _ = M := one_mul M

/-- Integrability of the one-step integrand in `iterOp`. -/
theorem iterOp_integrableOn
    {D A : Set (EuclideanSpace ℝ (Fin d))} {q : ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : IsSymmetricSubMarkovDensity D q volume) (hA_meas : MeasurableSet A) (hAD : A ⊆ D)
    {h : ℝ} (hh : 0 < h) (k : ℕ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_m : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) {M : ℝ} (hM : 0 ≤ M)
    (hf_le : ∀ x ∈ D, f x ≤ M) (x : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun y ↦ q h x y * iterOp q A h k f y) A volume := by
  have hm := iterOp_measurable hq.measurable A h k hf_m
  refine ((hq.integrableOn hh x).mono_set hAD |>.mul_const M).mono'
    ((hq.measurable.comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))).mul hm).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hA_meas] with y hy
  rw [Real.norm_of_nonneg (mul_nonneg (hq.nonneg hh x y)
      (iterOp_nonneg (hq.nonneg hh) A k hf_nn y))]
  exact mul_le_mul_of_nonneg_left
    (iterOp_le_const hq hA_meas hAD hh k hf_m hf_nn hM hf_le y (hAD hy)) (hq.nonneg hh x y)

/-- Discrete potential telescoping bound against a supermedian ground-state profile. -/
theorem iterOp_sum_le_groundState
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D A B_set : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    (hA_meas : MeasurableSet A) (hB_meas : MeasurableSet B_set)
    (hAD : A ⊆ D) (hBD : B_set ⊆ D) (hdisj : Disjoint A B_set)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {eig m₀ : ℝ}
    (heig_pos : 0 < eig) (hm₀_pos : 0 < m₀)
    (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ_bdd : ∃ M > 0, ∀ x ∈ D, φ x ≤ M)
    (hφ_lb : ∀ y ∈ B_set, m₀ ≤ φ y)
    (hφ_eigt : ∀ t > 0, ∀ x ∈ D, ∫ y in D, pD D t x y * φ y = Real.exp (-eig * t) * φ x)
    {h : ℝ} (hh : 0 < h) (N : ℕ) :
    ∀ x ∈ D, ∑ k ∈ Finset.range N,
      iterOp (pD D) A h k (fun u ↦ ∫ y in B_set, pD D h u y) x ≤ m₀⁻¹ * φ x := by
  have hk := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  obtain ⟨Mφ, hMφ_pos, hMφ_bd⟩ := hφ_bdd
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ ∫ y in B_set, pD D h u y
  have hg_meas : Measurable g :=
    (hk.measurable.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
      |>.integral_prod_right'.measurable
  have hg_nn : ∀ u, 0 ≤ g u := fun u ↦ integral_nonneg fun y ↦ hk.nonneg hh u y
  have hg_le1 : ∀ u ∈ D, g u ≤ 1 := fun u _ ↦
    (setIntegral_mono_set (hk.integrableOn hh u) (ae_of_all _ fun y ↦ hk.nonneg hh u y)
      hBD.eventuallySubset).trans (by simpa [survivalProb_apply] using hk.survivalProb_le_one hh u)
  have hone_step : ∀ x ∈ D, m₀ * g x + ∫ y in A, pD D h x y * φ y ≤ φ x :=
    fun x hx ↦ by
    have hmul_int : IntegrableOn (fun y ↦ pD D h x y * φ y) D volume :=
      iterOp_integrableOn hk hD_open.measurableSet Subset.rfl hh 0 hφ_meas hφ_nn hMφ_pos.le
        hMφ_bd x
    have hB_le : m₀ * g x ≤ ∫ y in B_set, pD D h x y * φ y := by
      dsimp only [g]
      rw [← integral_const_mul]
      exact setIntegral_mono_on ((hk.integrableOn hh x).mono_set hBD |>.const_mul m₀)
        (hmul_int.mono_set hBD) hB_meas fun y hy ↦ by
        rw [mul_comm m₀]
        exact mul_le_mul_of_nonneg_left (hφ_lb y hy) (hk.nonneg hh x y)
    have hunion : (∫ y in B_set, pD D h x y * φ y) + (∫ y in A, pD D h x y * φ y) =
        ∫ y in B_set ∪ A, pD D h x y * φ y :=
      (setIntegral_union hdisj.symm hA_meas (hmul_int.mono_set hBD) (hmul_int.mono_set hAD)).symm
    have hsubD : ∫ y in B_set ∪ A, pD D h x y * φ y ≤ ∫ y in D, pD D h x y * φ y :=
      setIntegral_mono_set hmul_int
        (ae_of_all _ fun y ↦ mul_nonneg (hk.nonneg hh x y) (hφ_nn y))
        (union_subset hBD hAD).eventuallySubset
    have hexp_le1 : Real.exp (-eig * h) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [heig_pos, hh])
    calc m₀ * g x + ∫ y in A, pD D h x y * φ y
        ≤ (∫ y in B_set, pD D h x y * φ y) + ∫ y in A, pD D h x y * φ y := by linarith
      _ = ∫ y in B_set ∪ A, pD D h x y * φ y := hunion
      _ ≤ ∫ y in D, pD D h x y * φ y := hsubD
      _ = Real.exp (-eig * h) * φ x := hφ_eigt h hh x hx
      _ ≤ 1 * φ x := mul_le_mul_of_nonneg_right hexp_le1 (hφ_nn x)
      _ = φ x := one_mul _
  have htelesc : ∀ n : ℕ, ∀ x ∈ D,
      m₀ * (∑ k ∈ Finset.range n, iterOp (pD D) A h k g x) +
        iterOp (pD D) A h n φ x ≤ φ x := by
    intro n
    induction n with
    | zero => intro x _; simp [iterOp]
    | succ n ih =>
        intro x hx
        rw [Finset.sum_range_succ']
        have hsum_int : IntegrableOn
            (fun y ↦ pD D h x y * (m₀ * ∑ k ∈ Finset.range n, iterOp (pD D) A h k g y +
              iterOp (pD D) A h n φ y)) A volume := by
          have h1 : IntegrableOn (fun y ↦ m₀ * ∑ k ∈ Finset.range n,
              pD D h x y * iterOp (pD D) A h k g y) A volume :=
            (integrable_finsetSum _ fun k _ ↦
              iterOp_integrableOn hk hA_meas hAD hh k hg_meas hg_nn zero_le_one hg_le1 x).const_mul
              m₀
          have h2 := iterOp_integrableOn hk hA_meas hAD hh n hφ_meas hφ_nn hMφ_pos.le hMφ_bd x
          exact (h1.add h2).congr (ae_of_all _ fun y ↦ by
            simp only [Pi.add_apply, mul_add, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun k _ ↦ by ring)
        have hpull : m₀ * (∑ k ∈ Finset.range n, iterOp (pD D) A h (k + 1) g x) +
            iterOp (pD D) A h (n + 1) φ x =
            ∫ y in A, pD D h x y * (m₀ * ∑ k ∈ Finset.range n, iterOp (pD D) A h k g y +
              iterOp (pD D) A h n φ y) := by
          have hsum_eq : ∑ k ∈ Finset.range n, iterOp (pD D) A h (k + 1) g x =
              ∫ y in A, ∑ k ∈ Finset.range n, pD D h x y * iterOp (pD D) A h k g y := by
            symm
            exact integral_finsetSum _ fun k _ ↦
              iterOp_integrableOn hk hA_meas hAD hh k hg_meas hg_nn zero_le_one hg_le1 x
          rw [hsum_eq, ← integral_const_mul, iterOp,
            ← integral_add ((integrable_finsetSum _ fun k _ ↦
              iterOp_integrableOn hk hA_meas hAD hh k hg_meas hg_nn zero_le_one hg_le1 x).const_mul
              m₀) (iterOp_integrableOn hk hA_meas hAD hh n hφ_meas hφ_nn hMφ_pos.le hMφ_bd x)]
          refine setIntegral_congr_fun hA_meas fun y _ ↦ ?_
          simp only [mul_add, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        have hstep_le : ∫ y in A, pD D h x y *
            (m₀ * ∑ k ∈ Finset.range n, iterOp (pD D) A h k g y +
              iterOp (pD D) A h n φ y) ≤
            ∫ y in A, pD D h x y * φ y :=
          setIntegral_mono_on hsum_int
            (iterOp_integrableOn hk hA_meas hAD hh 0 hφ_meas hφ_nn hMφ_pos.le hMφ_bd x) hA_meas
            fun y hy ↦ mul_le_mul_of_nonneg_left (ih y (hAD hy)) (hk.nonneg hh x y)
        have hlin : m₀ * (∑ k ∈ Finset.range n, iterOp (pD D) A h (k + 1) g x + g x) +
            iterOp (pD D) A h (n + 1) φ x =
            m₀ * g x + (m₀ * (∑ k ∈ Finset.range n, iterOp (pD D) A h (k + 1) g x) +
              iterOp (pD D) A h (n + 1) φ x) := by ring
        change m₀ * (∑ k ∈ Finset.range n, iterOp (pD D) A h (k + 1) g x + g x) +
            iterOp (pD D) A h (n + 1) φ x ≤ φ x
        rw [hlin, hpull]
        linarith [hstep_le, hone_step x hx]
  intro x hx
  have h1 := htelesc N x hx
  have h2 : 0 ≤ iterOp (pD D) A h N φ x := iterOp_nonneg (hk.nonneg hh) A N hφ_nn x
  have h3 : m₀ * ∑ k ∈ Finset.range N, iterOp (pD D) A h k g x ≤ φ x := by linarith
  calc ∑ k ∈ Finset.range N, iterOp (pD D) A h k g x
      = m₀⁻¹ * (m₀ * ∑ k ∈ Finset.range N, iterOp (pD D) A h k g x) := by
        field_simp [hm₀_pos.ne']
    _ ≤ m₀⁻¹ * φ x := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hm₀_pos.le)

end StableJumpBounds

end ProbabilityTheory
