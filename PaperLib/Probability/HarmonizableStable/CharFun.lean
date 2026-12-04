module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.PSeries
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Sum
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# LePage Series Characteristic Functions and Gaussian-Modulated Convergence

Under standard Lean axioms, probability theory for truncated LePage series characteristic
functions and almost sure
convergence of Gaussian-modulated LePage series.

## Main declarations

- `lepage_partialSum_charFun_eq`, `tendsto_lepage_partialSum_charFun`
- `ae_summable_lepage_sq_norm`, `ae_tendsto_gaussian_l2_series`
- `ae_tendsto_lepage_gaussian_series` (in `ProbabilityTheory`)

## Source correspondence

Layer 3 theory for LePage series (Samorodnitsky & Taqqu 1994, Theorem 1.4.2).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Part 1: Characteristic function of truncated LePage series -/

section LePageCharFun

private lemma integrable_cos_mul {ν_W : Measure ℝ} [IsProbabilityMeasure ν_W] (r : ℝ) :
    Integrable (fun w : ℝ ↦ Real.cos (r * w)) ν_W :=
  Integrable.of_mem_Icc (-1) 1 (by fun_prop)
    (ae_of_all _ fun _ ↦ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)

private lemma continuousOn_cos_integral {α : ℝ} {ν_W : Measure ℝ} [IsProbabilityMeasure ν_W] :
    ContinuousOn (fun v : ℝ ↦ ∫ w, Real.cos (v ^ (-1 / α) * w) ∂ν_W) (Ioi 0) := fun v hv ↦
  (continuousWithinAt_of_dominated (F := fun v w ↦ Real.cos (v ^ (-1 / α) * w)) (bound := 1)
    (.of_forall fun _ ↦ by fun_prop) (.of_forall fun _ ↦ .of_forall fun _ ↦ by
      simpa using Real.abs_cos_le_one _) (integrable_const 1) (.of_forall fun _ ↦
      (Real.continuous_cos.continuousAt.comp ((Real.continuousAt_rpow_const v (-1 / α)
        (Or.inl hv.ne')).mul continuousAt_const)).continuousWithinAt)).mono_of_mem_nhdsWithin
    self_mem_nhdsWithin

private lemma measurable_cos_integral {α : ℝ} {ν_W : Measure ℝ} [SFinite ν_W] :
    Measurable (fun v : ℝ ↦ ∫ w, Real.cos (v ^ (-1 / α) * w) ∂ν_W) :=
  ((Real.continuous_cos.measurable.comp ((measurable_fst.pow_const _).mul
    measurable_snd)).stronglyMeasurable.integral_prod_right').measurable

private lemma measurable_one_sub_cos_integral {α : ℝ} {ν_W : Measure ℝ} [SFinite ν_W] :
    Measurable (fun v : ℝ ↦ ∫ w, (1 - Real.cos (v ^ (-1 / α) * w)) ∂ν_W) :=
  ((measurable_const.sub (Real.continuous_cos.measurable.comp ((measurable_fst.pow_const _).mul
    measurable_snd))).stronglyMeasurable.integral_prod_right').measurable

private lemma abs_prod_le_one {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i, |f i| ≤ 1) :
    |∏ i ∈ s, f i| ≤ 1 := Finset.prod_induction f (fun x ↦ |x| ≤ 1) (fun _ _ ha hb ↦
  (abs_mul _ _).trans_le ((mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)))
  (by simp) fun i _ ↦ hf i

private lemma integral_cos_symm_eq {ν_W : Measure ℝ} [IsProbabilityMeasure ν_W]
    (hsym : ν_W.map Neg.neg = ν_W) (r : ℝ) :
    ∫ w : ℝ, Complex.exp (Complex.I * ((r * w : ℝ) : ℂ)) ∂ν_W =
      ((∫ w : ℝ, Real.cos (r * w) ∂ν_W : ℝ) : ℂ) := by
  have hsin : Integrable (fun w : ℝ ↦ Real.sin (r * w)) ν_W := Integrable.of_mem_Icc (-1) 1
    (by fun_prop) (ae_of_all _ fun _ ↦ ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)
  have hcos := integrable_cos_mul (ν_W := ν_W) r
  have h0 : ∫ w : ℝ, Real.sin (r * w) ∂ν_W = 0 := by
    have h1 : ∫ w : ℝ, Real.sin (r * w) ∂ν_W = ∫ w : ℝ, Real.sin (r * (-w)) ∂ν_W := by
      conv_lhs => rw [← hsym]
      exact integral_map measurable_neg.aemeasurable (by rw [hsym]; exact hsin.aestronglyMeasurable)
    simp_rw [mul_neg, Real.sin_neg, integral_neg] at h1; linarith
  rw [show (fun w : ℝ ↦ Complex.exp (Complex.I * ((r * w : ℝ) : ℂ))) = fun w ↦
      Complex.ofRealCLM (Real.cos (r * w)) + Complex.I * Complex.ofRealCLM (Real.sin (r * w)) from
    funext fun w ↦ by
      rw [mul_comm Complex.I _, Complex.exp_mul_I]; simp [Complex.ofRealCLM_apply]; ring,
    integral_add (Complex.ofRealCLM.integrable_comp hcos)
    ((Complex.ofRealCLM.integrable_comp hsin).const_mul Complex.I), integral_const_mul,
    Complex.ofRealCLM.integral_comp_comm hcos, Complex.ofRealCLM.integral_comp_comm hsin, h0]
  simp [Complex.ofRealCLM_apply]

private lemma setIntegral_Ioi_add_left {f : ℝ → ℝ} (s : ℝ) :
    ∫ u in Ioi (0 : ℝ), f (s + u) = ∫ x in Ioi s, f x := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self (fun x ↦ (Ioi s).indicator f x) s]
  congr 1 with u; by_cases hu : 0 < u <;> simp [hu, add_comm s u]

private lemma integrableOn_bounded_Ioo {h : ℝ → ℝ} (hm : Measurable h) {C : ℝ}
    (hbdd : ∀ v, |h v| ≤ C) {a b : ℝ} : IntegrableOn h (Ioo a b) :=
  Integrable.mono' (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := C))
    hm.aestronglyMeasurable (ae_of_all _ fun v ↦ by simpa [Real.norm_eq_abs] using hbdd v)

private lemma intervalIntegrable_bounded {h : ℝ → ℝ} (hm : Measurable h) (hbdd : ∀ v, |h v| ≤ 1)
    (a b : ℝ) : IntervalIntegrable h volume a b := intervalIntegrable_iff.mpr
  (Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))
    hm.aestronglyMeasurable (ae_of_all _ fun v ↦ by simpa [Real.norm_eq_abs] using hbdd v))

private lemma measurable_setIntegral_Ioo {h : ℝ → ℝ} (hm : Measurable h) :
    Measurable (fun p : ℝ × ℝ ↦ ∫ v in Ioo p.1 p.2, h v) := by
  rw [show (fun p : ℝ × ℝ ↦ ∫ v in Ioo p.1 p.2, h v) = fun p : ℝ × ℝ ↦
      ∫ v : ℝ, (if p.1 < v ∧ v < p.2 then h v else 0) from funext fun p ↦ by
    rw [← integral_indicator measurableSet_Ioo]; congr 1 with v; simp [indicator]]
  exact (StronglyMeasurable.ite ((measurableSet_lt (measurable_fst.comp measurable_fst)
    measurable_snd).inter (measurableSet_lt measurable_snd (measurable_snd.comp measurable_fst)))
    (hm.comp measurable_snd).stronglyMeasurable
    stronglyMeasurable_const).integral_prod_right.measurable

private lemma abs_mul_pow_factorial_le {h : ℝ → ℝ} (hm : Measurable h) (hbdd : ∀ v, |h v| ≤ 1)
    {k : ℕ} {s x t : ℝ} (hsx : s ≤ x) (hxt : x ≤ t) :
    |h x * ((∫ v in Ioo x t, h v) ^ k / (Nat.factorial k : ℝ))| ≤
      (t - s) ^ k / (Nat.factorial k : ℝ) := by
  have hGx : |∫ v in Ioo x t, h v| ≤ t - s := ((Real.norm_eq_abs _).symm.trans_le
    (norm_integral_le_integral_norm h (μ := volume.restrict (Ioo x t)))).trans
    ((integral_mono_ae (integrableOn_bounded_Ioo hm hbdd).norm (integrableOn_const
      (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))) (ae_of_all _ fun v ↦ by
        simpa [Real.norm_eq_abs] using hbdd v)).trans (by
      rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le hxt]; linarith))
  rw [abs_mul, abs_div, abs_pow, abs_of_nonneg (a := (Nat.factorial k : ℝ)) (Nat.cast_nonneg _)]
  exact (mul_le_mul (hbdd x) (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hGx _)
    (Nat.cast_nonneg _)) (by positivity) zero_le_one).trans_eq (one_mul _)

private lemma setIntegral_Ioo_pow_factorial (h : ℝ → ℝ) (hm : Measurable h)
    (hcont : ContinuousOn h (Ioi 0)) (hbdd : ∀ v, |h v| ≤ 1) (k : ℕ) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s < t) :
    ∫ x in Ioo s t, h x * ((∫ v in Ioo x t, h v) ^ k / (k.factorial : ℝ)) =
      (∫ v in Ioo s t, h v) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  let G : ℝ → ℝ := fun x ↦ ∫ v in x..t, h v
  have hG_eq : ∀ x ≤ t, G x = ∫ v in Ioo x t, h v := fun x hx ↦ by
    dsimp [G]; rw [intervalIntegral.integral_of_le hx, integral_Ioc_eq_integral_Ioo]
  have hIoo_step : ∀ a ∈ Ioo s t,
      ∫ x in Ioo a t, h x * ((∫ v in Ioo x t, h v) ^ k / (k.factorial : ℝ)) =
        (∫ v in Ioo a t, h v) ^ (k + 1) / ((k + 1).factorial : ℝ) := fun a ha ↦ by
    have hsub : G = fun x ↦ (∫ v in a..t, h v) - ∫ v in a..x, h v := funext fun x ↦ by
      dsimp [G]; rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_bounded hm hbdd a x) (intervalIntegrable_bounded hm hbdd x t)]; ring
    have hcont_G : ContinuousOn G (Icc a t) := hsub ▸ continuousOn_const.sub
      ((intervalIntegral.continuousOn_primitive_interval' (intervalIntegrable_bounded hm hbdd a t)
        left_mem_uIcc).mono (uIcc_of_le ha.2.le ▸ Subset.rfl))
    have hF_deriv : ∀ x ∈ Ioo a t, HasDerivAt (fun x ↦ -(G x ^ (k + 1) / ((k + 1).factorial : ℝ)))
        (h x * (G x ^ k / (k.factorial : ℝ))) x := fun x hx ↦ by
      have hd := intervalIntegral.integral_hasDerivAt_right
        (intervalIntegrable_bounded hm hbdd a x) hm.stronglyMeasurable.stronglyMeasurableAtFilter
        (hcont.continuousAt (isOpen_Ioi.mem_nhds (lt_trans (lt_of_le_of_lt hs ha.1) hx.1)))
      have hG' : HasDerivAt G (-h x) x := by
        rw [hsub]; convert (hasDerivAt_const x (∫ v in a..t, h v)).sub hd using 1; ring
      convert ((hG'.pow (k + 1)).div_const ((k + 1).factorial : ℝ)).neg using 1
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]
    have hint_d : IntervalIntegrable (fun x ↦ h x * (G x ^ k / (k.factorial : ℝ))) volume a t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.2.le]
      exact Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne)
        (C := (t - a) ^ k / (k.factorial : ℝ))) (hm.aestronglyMeasurable.mul
        (((hcont_G.pow k).div_const _).aestronglyMeasurable measurableSet_Icc |>.mono_set
          Ioc_subset_Icc_self)) (ae_restrict_mem measurableSet_Ioc |>.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, hG_eq x hx.2]; exact abs_mul_pow_factorial_le hm hbdd hx.1.le hx.2)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.2.le
      (((hcont_G.pow (k + 1)).div_const _).neg) hF_deriv hint_d
    rw [intervalIntegral.integral_of_le ha.2.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by rw [hG_eq x hx.2.le]] at hftc
    dsimp only [Pi.neg_apply, Pi.pow_apply] at hftc
    rw [hftc, show G t = 0 by simp [G], zero_pow (Nat.succ_ne_zero k), zero_div, neg_zero,
      zero_sub, neg_neg, hG_eq a ha.2.le]
  let a : ℕ → ℝ := fun n ↦ s + (t - s) / (n + 2 : ℝ)
  have ha_mem : ∀ n, a n ∈ Ioo s t := fun n ↦ have hn2 : (1 : ℝ) < n + 2 := by linarith
    ⟨by dsimp [a]; linarith [div_pos (sub_pos.mpr hst) (zero_lt_one.trans hn2)],
      by dsimp [a]; linarith [div_lt_self (sub_pos.mpr hst) hn2]⟩
  have ha_tend : Tendsto a atTop (𝓝 s) := by
    simpa [a] using tendsto_const_nhds.add ((tendsto_const_nhds (x := t - s)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have tend_Ioo : ∀ {φ : ℝ → ℝ}, Measurable φ → ∀ {M : ℝ}, 0 ≤ M → (∀ x ∈ Ioo s t, |φ x| ≤ M) →
      Tendsto (fun n ↦ ∫ x in Ioo (a n) t, φ x) atTop (𝓝 (∫ x in Ioo s t, φ x)) := by
    intro φ hφ_m M hM hφ_b; simp_rw [← integral_indicator measurableSet_Ioo]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (Ioo s t).indicator (fun _ ↦ M) x)
      (fun n ↦ hφ_m.aestronglyMeasurable.indicator measurableSet_Ioo) ((integrableOn_const
        (hs := measure_Ioo_lt_top.ne) (C := M)).integrable_indicator measurableSet_Ioo)
      (fun n ↦ .of_forall fun x ↦ by
        by_cases hx : x ∈ Ioo (a n) t
        · have hx' : x ∈ Ioo s t := ⟨lt_trans (ha_mem n).1 hx.1, hx.2⟩
          simpa [hx, hx', Real.norm_eq_abs] using hφ_b x hx'
        · simp [hx, indicator_nonneg (fun _ _ ↦ hM)])
      (.of_forall fun x ↦ by
        by_cases hx : x ∈ Ioo s t
        · rw [indicator_of_mem hx]; exact tendsto_const_nhds.congr' (ha_tend.eventually
            (gt_mem_nhds hx.1) |>.mono fun n hn ↦ (indicator_of_mem (Set.mem_Ioo.mpr
            ⟨hn, hx.2⟩) φ).symm)
        · rw [indicator_of_notMem hx]; exact tendsto_const_nhds.congr fun n ↦ (indicator_of_notMem
            (f := φ) fun (hxn : x ∈ Ioo (a n) t) ↦ hx ⟨lt_trans (ha_mem n).1 hxn.1, hxn.2⟩).symm)
  exact tendsto_nhds_unique ((tend_Ioo (hm.mul ((((measurable_setIntegral_Ioo hm).comp
    (measurable_id.prodMk measurable_const)).pow_const k).div_const _)) (by positivity)
    fun x hx ↦ abs_mul_pow_factorial_le hm hbdd hx.1.le hx.2.le).congr fun n ↦
      hIoo_step (a n) (ha_mem n)) (((tend_Ioo hm zero_le_one fun _ _ ↦ hbdd _).pow _).div_const _)

private lemma exp_order_stat_induction (h : ℝ → ℝ) (hm : Measurable h)
    (hcont : ContinuousOn h (Ioi 0)) (hbdd : ∀ v, |h v| ≤ 1) :
    ∀ (k : ℕ) (s : ℝ), 0 ≤ s →
      ∫ x : Fin k → ℝ, (∏ m : Fin k, h (s + ∑ j : Fin k, if j ≤ m then x j else 0))
        ∂(Measure.pi (fun _ : Fin k ↦ expMeasure 1)) =
      ∫ t in Ioi s, Real.exp (-(t - s)) * ((∫ v in Ioo s t, h v) ^ k / (k.factorial : ℝ)) := by
  let μ := expMeasure 1
  have instExp : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure one_pos
  intro k
  induction k with
  | zero =>
    intro s _; simp only [Finset.univ_eq_empty, Finset.prod_empty, integral_const, probReal_univ,
      smul_eq_mul, mul_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [← setIntegral_Ioi_add_left s]
    simpa [add_sub_cancel_left] using integral_exp_neg_Ioi_zero.symm
  | succ k ih =>
    intro s hs; let g (x t : ℝ) : ℝ := h x * ((∫ v in Ioo x t, h v) ^ k / (k.factorial : ℝ))
    let B (t : ℝ) : ℝ := Real.exp (-(t - s)) * ((t - s) ^ k / (k.factorial : ℝ))
    let F (p : ℝ × ℝ) : ℝ := if p.1 < p.2 then Real.exp (-(p.2 - s)) * g p.1 p.2 else 0
    have hsplit : ∫ x : Fin (k + 1) → ℝ, (∏ m : Fin (k + 1), h (s + ∑ j, if j ≤ m then x j else 0))
        ∂(Measure.pi (fun _ ↦ μ)) = ∫ p : ℝ × (Fin k → ℝ), h (s + p.1) *
        (∏ m : Fin k, h ((s + p.1) + ∑ j, if j ≤ m then p.2 j else 0))
        ∂(μ.prod (Measure.pi (fun _ ↦ μ))) := by
      rw [← ((measurePreserving_piFinSuccAbove (fun _ ↦ μ) 0).symm).integral_comp']
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.prod_univ_succ, Fin.insertNth_zero]
      exact congrArg₂ (· * ·) (by congr 1; rw [Fin.sum_univ_succ]; simp)
        (Finset.prod_congr rfl fun m _ ↦ by
          congr 1; rw [Fin.sum_univ_succ]; simp [Fin.succ_le_succ_iff, add_assoc])
    have hint_prod : Integrable (fun p : ℝ × (Fin k → ℝ) ↦ h (s + p.1) * (∏ m : Fin k,
        h ((s + p.1) + ∑ j, if j ≤ m then p.2 j else 0))) (μ.prod (Measure.pi (fun _ ↦ μ))) :=
      Integrable.of_mem_Icc (-1) 1 ((hm.comp (measurable_const.add measurable_fst)).mul
        (Finset.measurable_prod _ fun m _ ↦ hm.comp ((measurable_const.add measurable_fst).add
          (Finset.measurable_sum _ fun j _ ↦ by
            by_cases hjm : j ≤ m <;> simp only [hjm, ↓reduceIte] <;> fun_prop)))).aemeasurable
        (.of_forall fun _ ↦ abs_le.mp (by rw [abs_mul]; exact (mul_le_mul (hbdd _)
          (abs_prod_le_one _ fun _ ↦ hbdd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)))
    rw [hsplit, integral_prod _ hint_prod,
      TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos]
    have hstep1 : ∫ e₀ in Ioi (0 : ℝ), (1 * Real.exp (-(1 * e₀))) • (∫ e' : Fin k → ℝ, h (s + e₀) *
          (∏ m : Fin k, h ((s + e₀) + ∑ j, if j ≤ m then e' j else 0)) ∂(Measure.pi (fun _ ↦ μ)))
        = ∫ x in Ioi s, ∫ t in Ioi x, Real.exp (-(t - s)) * g x t := by
      rw [← setIntegral_Ioi_add_left s]
      refine setIntegral_congr_fun measurableSet_Ioi fun e₀ h0 ↦ ?_
      simp only [one_mul, smul_eq_mul]; rw [integral_const_mul, ih (s + e₀) (by linarith [h0.out]),
        ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp [g]; rw [show Real.exp (-e₀) * (h (s + e₀) * (Real.exp (-(t - (s + e₀))) * ((∫ v in
          Ioo (s + e₀) t, h v) ^ k / (k.factorial : ℝ)))) = (Real.exp (-e₀) * Real.exp
          (-(t - (s + e₀)))) * (h (s + e₀) * ((∫ v in Ioo (s + e₀) t, h v) ^ k / (k.factorial : ℝ)))
          by ring, ← Real.exp_add, show -e₀ + -(t - (s + e₀)) = -(t - s) by ring]
    have hF_meas : Measurable F := Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      ((Real.continuous_exp.measurable.comp (measurable_snd.sub measurable_const).neg).mul
        ((hm.comp measurable_fst).mul (((measurable_setIntegral_Ioo hm).pow_const k).div_const _)))
      measurable_const
    have hF_le : ∀ {x t : ℝ}, s < x → x < t → ‖F (x, t)‖ ≤ B t := fun hx hxt ↦ by
      simp only [F, B, g, hxt, ↓reduceIte, Real.norm_eq_abs]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (abs_mul_pow_factorial_le hm hbdd (k := k) hx.le hxt.le)
        (Real.exp_pos _).le
    have hF_int : Integrable F ((volume.restrict (Ioi s)).prod (volume.restrict (Ioi s))) := by
      rw [integrable_prod_iff' hF_meas.aestronglyMeasurable]; constructor
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        refine Integrable.mono' (((integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := B t)
          ).integrable_indicator (measurableSet_Ioo (a := s) (b := t))).mono_measure
          Measure.restrict_le_self) (hF_meas.comp (measurable_id.prodMk measurable_const)
          ).aestronglyMeasurable (ae_restrict_mem measurableSet_Ioi |>.mono fun x hx ↦ by
          by_cases hxt : x < t
          · rw [indicator_of_mem (Set.mem_Ioo.mpr ⟨hx, hxt⟩)]; exact hF_le hx hxt
          · simp [F, hxt])
      · have hu' : IntegrableOn (fun u ↦ Real.exp (-u) * (u ^ (k + 1) / (k.factorial : ℝ)))
            (Ioi 0) :=
          ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := ((k + 1 : ℕ) : ℝ)) (b := 1)
            (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]) one_pos one_pos).div_const _).congr
            (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu0 : 0 < u) ↦ by
              simp only [Real.rpow_one, one_mul, neg_mul, Nat.cast_add, Nat.cast_one,
                Real.rpow_add hu0, Real.rpow_natCast]; ring)
        have h_bnd : IntegrableOn (fun t ↦ B t * (t - s)) (Ioi s) :=
          ((hu'.integrable_indicator measurableSet_Ioi).comp_sub_right s).integrableOn.congr
            (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : s < t) ↦ by
              simp only [B, indicator_of_mem (Set.mem_Ioi.mpr (sub_pos.mpr ht))]; ring)
        refine Integrable.mono h_bnd
          hF_meas.stronglyMeasurable.norm.integral_prod_left.aestronglyMeasurable
          (ae_restrict_mem measurableSet_Ioi |>.mono fun t (ht : s < t) ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
          Real.norm_eq_abs, abs_of_nonneg (by dsimp [B]; positivity)]
        refine (show ∫ x in Ioi s, ‖F (x, t)‖ ≤ ∫ _ in Ioo s t, B t by
          rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ indicator_nonneg (fun _ _ ↦
            norm_nonneg _) _) ((integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := B t)
              ).integrable_indicator measurableSet_Ioo) (.of_forall fun x ↦ by
            by_cases hxs : s < x <;> by_cases hxt : x < t
            · rw [indicator_of_mem hxs, indicator_of_mem (Set.mem_Ioo.mpr ⟨hxs, hxt⟩)]
              exact hF_le hxs hxt
            all_goals simp [F, hxs, hxt])).trans_eq
          (by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le ht.le, mul_comm])
    have hL : ∫ x in Ioi s, ∫ t in Ioi x, Real.exp (-(t - s)) * g x t =
        ∫ x in Ioi s, ∫ t in Ioi s, F (x, t) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      congr 1 with t; dsimp [F]; by_cases hxt : x < t
      · simp [hxt, lt_trans hx hxt]
      · by_cases hst : s < t <;> simp [hxt, hst]
    rw [hstep1, hL, integral_integral_swap hF_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [show ∫ x in Ioi s, F (x, t) = ∫ x in Ioo s t, Real.exp (-(t - s)) * g x t by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
      congr 1 with x; dsimp [F]; by_cases hxs : s < x <;> by_cases hxt : x < t <;> simp [hxs, hxt],
      integral_const_mul]; exact congrArg _ (setIntegral_Ioo_pow_factorial h hm hcont hbdd k hs ht)

private noncomputable def finRangeEquiv (N : ℕ) : Fin N ≃ ↥(Finset.range N) where
  toFun i := ⟨i.1, Finset.mem_range.mpr i.2⟩; invFun i := ⟨i.1, Finset.mem_range.mp i.2⟩
  left_inv _ := rfl; right_inv _ := rfl

private lemma integrableOn_one_sub_cos_rpow {α : ℝ} (hα : α ∈ Ioo 0 2) :
    IntegrableOn (fun x : ℝ ↦ (1 - Real.cos x) * x ^ (-(α + 1))) (Ioi 0) := by
  rw [← Ioo_union_Ici_eq_Ioi (a := (0 : ℝ)) (b := 1) zero_lt_one, integrableOn_union]
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ (1 - Real.cos x) * x ^ (-(α + 1))) volume :=
    ((continuous_const.sub Real.continuous_cos).measurable.mul
      (measurable_id.pow_const _)).aestronglyMeasurable
  have h_ici : IntegrableOn (fun x : ℝ ↦ (2 : ℝ) * x ^ (-(α + 1))) (Ici 1) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr
      (((integrableOn_Ioi_rpow_iff (s := -(α + 1)) one_pos).mpr (by linarith [hα.1])).const_mul 2)
  refine ⟨Integrable.mono' (((intervalIntegral.integrableOn_Ioo_rpow_iff (s := 1 - α) one_pos).mpr
      (by linarith [hα.2])).const_mul (1 / 2)) hm.restrict ?_,
    Integrable.mono' h_ici hm.restrict ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (Real.cos_le_one x))
      (Real.rpow_nonneg hx.1.le _))]
    refine (show (1 - Real.cos x) * x ^ (-(α + 1)) ≤ (x ^ 2 / 2) * x ^ (-(α + 1)) from
      mul_le_mul_of_nonneg_right (by linarith [Real.one_sub_sq_div_two_le_cos (x := x)])
        (Real.rpow_nonneg hx.1.le _)).trans_eq ?_
    rw [← Real.rpow_natCast x 2, div_eq_mul_inv, mul_comm (x ^ ((2 : ℕ) : ℝ)), mul_assoc,
      ← Real.rpow_add hx.1, show ((2 : ℕ) : ℝ) + -(α + 1) = 1 - α by norm_num; ring]; norm_num
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : 1 ≤ x)
    have hxp : 0 < x := lt_of_lt_of_le zero_lt_one hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (Real.cos_le_one x))
      (Real.rpow_nonneg hxp.le _))]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.neg_one_le_cos x])
      (Real.rpow_nonneg hxp.le _)

private lemma one_sub_cos_mul_eq_abs {α : ℝ} (v w : ℝ) :
    1 - Real.cos (v ^ (-1 / α) * w) = 1 - Real.cos (|w| * v ^ (-1 / α)) := by
  rcases le_or_gt 0 w with h | h <;> [rw [abs_of_nonneg h, mul_comm];
    rw [abs_of_neg h, mul_comm (v ^ (-1 / α)) w, neg_mul, Real.cos_neg]]

private lemma integrableOn_one_sub_cos_rpow_mul {α : ℝ} (hα : α ∈ Ioo 0 2) (w : ℝ) :
    IntegrableOn (fun v : ℝ ↦ 1 - Real.cos (v ^ (-1 / α) * w)) (Ioi 0) := by
  by_cases hw : w = 0; · simp [hw]
  have hw_pos : 0 < |w| := abs_pos.mpr hw; simp_rw [one_sub_cos_mul_eq_abs (α := α) _ w]
  rw [← integrableOn_Ioi_comp_rpow_iff (fun v : ℝ ↦ 1 - Real.cos (|w| * v ^ (-1 / α)))
    (p := -α) (neg_ne_zero.mpr hα.1.ne')]
  have hrew : ∀ x ∈ Ioi (0 : ℝ), (|-α| * x ^ (-α - 1)) • (1 - Real.cos (|w| * (x ^ (-α)) ^
      (-1 / α))) = (|w| ^ (α + 1) * α) * ((1 - Real.cos (|w| * x)) * (|w| * x) ^ (-(α + 1))) :=
    fun x hx ↦ by
      rw [abs_neg, abs_of_pos hα.1, smul_eq_mul, ← Real.rpow_mul hx.le,
        show -α * (-1 / α) = 1 by field_simp [hα.1.ne'], Real.rpow_one, Real.mul_rpow hw_pos.le
        hx.le, Real.rpow_neg hw_pos.le, show -α - 1 = -(α + 1) by ring]
      field_simp [(Real.rpow_pos_of_pos hw_pos (α + 1)).ne']
  rw [integrableOn_congr_fun hrew measurableSet_Ioi]
  exact ((integrableOn_Ioi_comp_mul_left_iff (fun u ↦ (1 - Real.cos u) * u ^ (-(α + 1))) 0
    hw_pos).mpr (by simpa [mul_zero] using integrableOn_one_sub_cos_rpow hα)).const_mul _

private lemma integral_one_sub_cos_rpow_eq {α : ℝ} (hα : α ∈ Ioo 0 2) (w : ℝ) :
    ∫ v in Ioi (0 : ℝ), (1 - Real.cos (v ^ (-1 / α) * w)) =
      |w| ^ α * (α * ∫ x in Ioi (0 : ℝ), (1 - Real.cos x) * x ^ (-(α + 1))) := by
  by_cases hw : w = 0; · subst hw; simp [Real.zero_rpow hα.1.ne']
  have hw_pos : 0 < |w| := abs_pos.mpr hw; simp_rw [one_sub_cos_mul_eq_abs (α := α) _ w]
  have h1 : ∫ v in Ioi (0 : ℝ), (1 - Real.cos (|w| * v ^ (-1 / α))) =
      ∫ x in Ioi (0 : ℝ), α * x ^ (-(α + 1)) * (1 - Real.cos (|w| * x)) := by
    rw [← integral_comp_rpow_Ioi (fun v : ℝ ↦ 1 - Real.cos (|w| * v ^ (-1 / α)))
      (p := -α) (neg_ne_zero.mpr hα.1.ne')]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [abs_neg, abs_of_pos hα.1, smul_eq_mul, ← Real.rpow_mul hx.le, show -α * (-1 / α) = 1 by
      field_simp [hα.1.ne'], Real.rpow_one, show -α - 1 = -(α + 1) by ring]
  let f : ℝ → ℝ := fun u ↦ α * (|w|⁻¹ * u) ^ (-(α + 1)) * (1 - Real.cos u)
  rw [h1, show (∫ x in Ioi (0 : ℝ), α * x ^ (-(α + 1)) * (1 - Real.cos (|w| * x))) =
      ∫ x in Ioi (0 : ℝ), f (|w| * x) from setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      dsimp [f]; rw [inv_mul_cancel_left₀ hw_pos.ne'],
    integral_comp_mul_left_Ioi f 0 hw_pos, mul_zero, smul_eq_mul]
  have h3 : ∫ u in Ioi (0 : ℝ), f u =
      |w| ^ (α + 1) * (α * ∫ u in Ioi (0 : ℝ), (1 - Real.cos u) * u ^ (-(α + 1))) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    dsimp [f]; rw [Real.mul_rpow (inv_nonneg.mpr hw_pos.le) hu.le,
      Real.inv_rpow hw_pos.le, Real.rpow_neg hw_pos.le, inv_inv]; ring
  rw [h3, ← mul_assoc, ← Real.rpow_neg_one |w|, ← Real.rpow_add hw_pos]; congr 2; ring

private lemma integrableOn_one_sub_cos_integral {α : ℝ} (hα : α ∈ Ioo 0 2) {ν_W : Measure ℝ}
    [IsProbabilityMeasure ν_W] (hmom : Integrable (fun w : ℝ ↦ |w| ^ α) ν_W) :
    IntegrableOn (fun v : ℝ ↦ ∫ w, (1 - Real.cos (v ^ (-1 / α) * w)) ∂ν_W) (Ioi 0) ∧
      ∫ v in Ioi (0 : ℝ), ∫ w, (1 - Real.cos (v ^ (-1 / α) * w)) ∂ν_W =
        (∫ w, |w| ^ α ∂ν_W) * (α * ∫ x in Ioi (0 : ℝ), (1 - Real.cos x) * x ^ (-(α + 1))) := by
  let C_α : ℝ := α * ∫ x in Ioi (0 : ℝ), (1 - Real.cos x) * x ^ (-(α + 1))
  let F : ℝ × ℝ → ℝ := fun p ↦ 1 - Real.cos (p.1 ^ (-1 / α) * p.2)
  have hF_m : Measurable F := measurable_const.sub (Real.continuous_cos.measurable.comp
    ((measurable_fst.pow_const _).mul measurable_snd))
  have hF_nn : ∀ p, 0 ≤ F p := fun p ↦ sub_nonneg.mpr (Real.cos_le_one _)
  have h_lin : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (F p) ∂((volume.restrict (Ioi 0)).prod ν_W) < ⊤ := by
    rw [lintegral_prod_symm _ hF_m.ennreal_ofReal.aemeasurable]
    simp_rw [fun w : ℝ ↦ show ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (F (v, w)) =
        ENNReal.ofReal (|w| ^ α * C_α) by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_one_sub_cos_rpow_mul hα w)
        (.of_forall fun v ↦ hF_nn (v, w)), integral_one_sub_cos_rpow_eq hα w]]
    exact (hmom.mul_const C_α).hasFiniteIntegral.trans_le' (lintegral_mono fun w ↦ by
      rw [← ofReal_norm, Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _))
  have hF_int : Integrable F ((volume.restrict (Ioi 0)).prod ν_W) :=
    ⟨hF_m.aestronglyMeasurable, by simpa [hasFiniteIntegral_iff_ofReal (.of_forall hF_nn)]⟩
  refine ⟨hF_int.integral_prod_left, ?_⟩
  rw [← integral_prod _ hF_int, integral_prod_symm _ hF_int]
  dsimp only [F]; simp_rw [integral_one_sub_cos_rpow_eq hα]; exact integral_mul_const C_α _

/-- **Characteristic function of truncated LePage series**: for `α ∈ (0, 2)` and a symmetric
probability measure `ν_W` on `ℝ` with finite `α`-th moment, the characteristic function at `1`
of the `N`-term LePage partial sum `∑_{m < N} Γ_{m+1}^{-1/α} W_m` equals the Gamma-averaged
integral over `t ∈ (0, ∞)`. -/
theorem lepage_partialSum_charFun_eq {α : ℝ} (hα : α ∈ Ioo 0 2) {ν_W : Measure ℝ}
    [IsProbabilityMeasure ν_W] (hsym : ν_W.map Neg.neg = ν_W)
    (hmom : Integrable (fun w : ℝ ↦ |w| ^ α) ν_W) (N : ℕ) (hN : 1 ≤ N) :
    ∫ p : (ℕ → ℝ) × (ℕ → ℝ), Complex.exp (Complex.I * (∑ m ∈ Finset.range N,
      (∑ i ∈ Finset.range (m + 1), p.1 i) ^ (-1 / α) * p.2 m : ℝ))
      ∂((Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).prod
        (Measure.infinitePi (fun _ : ℕ ↦ ν_W))) =
    ((∫ t in Ioi (0 : ℝ), (1 - t⁻¹ * ∫ v in Ioo (0 : ℝ) t,
      ∫ w, (1 - Real.cos (v ^ (-1 / α) * w)) ∂ν_W) ^ N *
      (t ^ N * Real.exp (-t) / (Nat.factorial N : ℝ)) : ℝ) : ℂ) := by
  have hg_int := (integrableOn_one_sub_cos_integral hα hmom).1
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN) with ⟨N', rfl⟩
  let S := Finset.range (N' + 1); let μ_exp := expMeasure 1
  let μE : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ_exp)
  have instExp : IsProbabilityMeasure μ_exp := isProbabilityMeasure_expMeasure one_pos
  let gam (p1 : ℕ → ℝ) (m : ℕ) : ℝ := (∑ i ∈ Finset.range (m + 1), p1 i) ^ (-1 / α)
  let h : ℝ → ℝ := fun v ↦ ∫ w, Real.cos (v ^ (-1 / α) * w) ∂ν_W
  have hint_prod : Integrable (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ Complex.exp (Complex.I *
      (∑ m ∈ S, gam p.1 m * p.2 m : ℝ))) (μE.prod (Measure.infinitePi (fun _ : ℕ ↦ ν_W))) :=
    Integrable.of_bound (by fun_prop) 1 (.of_forall fun _ ↦ by
      rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I])
  have hinner : ∀ p1 : ℕ → ℝ, ∫ p2 : ℕ → ℝ, Complex.exp (Complex.I * (∑ m ∈ S, gam p1 m *
      p2 m : ℝ)) ∂(Measure.infinitePi (fun _ : ℕ ↦ ν_W)) =
      ((∏ m ∈ S, h (∑ i ∈ Finset.range (m + 1), p1 i) : ℝ) : ℂ) := fun p1 ↦ by
    simp_rw [show ∀ p2 : ℕ → ℝ, Complex.exp (Complex.I * (∑ m ∈ S, gam p1 m * p2 m : ℝ)) =
        ∏ m : ↥S, Complex.exp (Complex.I * ((gam p1 m.1 * (S.restrict p2 m) : ℝ) : ℂ)) from
      fun p2 ↦ by push_cast; rw [Finset.mul_sum, Complex.exp_sum, ← Finset.prod_coe_sort]; rfl]
    rw [integral_restrict_infinitePi (μ := fun _ : ℕ ↦ ν_W) (s := S)
      (f := fun y : ↥S → ℝ ↦ ∏ m : ↥S, Complex.exp (Complex.I * ((gam p1 m.1 * y m : ℝ) : ℂ)))
      (Finset.measurable_prod _ fun _ _ ↦ by fun_prop).aestronglyMeasurable,
      integral_fintype_prod_eq_prod fun m : ↥S ↦ fun w : ℝ ↦
        Complex.exp (Complex.I * ((gam p1 m.1 * w : ℝ) : ℂ))]
    simp_rw [integral_cos_symm_eq hsym, ← Complex.ofReal_prod]; dsimp only [h, gam]
    exact congrArg Complex.ofReal (Finset.prod_coe_sort S
      fun m ↦ ∫ w, Real.cos ((∑ i ∈ Finset.range (m + 1), p1 i) ^ (-1 / α) * w) ∂ν_W)
  rw [integral_prod _ hint_prod]; simp_rw [hinner]
  have hbdd_h : ∀ v, |h v| ≤ 1 := fun v ↦ ((Real.norm_eq_abs _).symm.trans_le
    (norm_integral_le_integral_norm (μ := ν_W) _)).trans ((integral_mono_ae
      (integrable_cos_mul _).norm (integrable_const 1) (ae_of_all _ fun _ ↦ by
        simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)).trans_eq (by simp))
  have hint_h : Integrable (fun p1 : ℕ → ℝ ↦ ∏ m ∈ S, h (∑ i ∈ Finset.range (m + 1), p1 i)) μE :=
    Integrable.of_mem_Icc (-1) 1 (Finset.measurable_prod _ fun _ _ ↦
      measurable_cos_integral.comp (by fun_prop)).aemeasurable
      (.of_forall fun _ ↦ abs_le.mp (abs_prod_le_one _ fun _ ↦ hbdd_h _))
  rw [show ∫ p1 : ℕ → ℝ, ((∏ m ∈ S, h (∑ i ∈ Finset.range (m + 1), p1 i) : ℝ) : ℂ) ∂μE =
      ((∫ p1 : ℕ → ℝ, ∏ m ∈ S, h (∑ i ∈ Finset.range (m + 1), p1 i) ∂μE : ℝ) : ℂ) from by
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_h]
  have hpi_eq : ∫ p1 : ℕ → ℝ, (∏ m ∈ S, h (∑ i ∈ Finset.range (m + 1), p1 i)) ∂μE =
      ∫ x : Fin (N' + 1) → ℝ, (∏ m : Fin (N' + 1), h (0 + ∑ j : Fin (N' + 1),
        if j ≤ m then x j else 0)) ∂(Measure.pi (fun _ : Fin (N' + 1) ↦ μ_exp)) := by
    let e := finRangeEquiv (N' + 1)
    simp_rw [show ∀ p1 : ℕ → ℝ, (∏ m ∈ S, h (∑ i ∈ Finset.range (m + 1), p1 i)) = ∏ m : ↥S,
        h (0 + ∑ j : ↥S, if j.1 ≤ m.1 then S.restrict p1 j else 0) from fun p1 ↦ by
      rw [← Finset.prod_coe_sort S]; refine Finset.prod_congr rfl fun m _ ↦ ?_
      dsimp only [Finset.restrict]; rw [zero_add, Finset.sum_coe_sort S
        (fun j ↦ if j ≤ m.1 then p1 j else 0), ← Finset.sum_filter, show S.filter (· ≤ m.1) =
        Finset.range (m.1 + 1) from by ext j; simp [S]; have := Finset.mem_range.mp m.2; omega]]
    rw [integral_restrict_infinitePi (μ := fun _ : ℕ ↦ μ_exp) (s := S)
      (f := fun y : ↥S → ℝ ↦ ∏ m : ↥S, h (0 + ∑ j : ↥S, if j.1 ≤ m.1 then y j else 0))
      (Finset.measurable_prod _ fun m _ ↦ measurable_cos_integral.comp (measurable_const.add
        (Finset.measurable_sum _ fun j _ ↦ by
          by_cases hjm : j.1 ≤ m.1 <;> simp only [hjm, ↓reduceIte] <;> fun_prop))
        ).aestronglyMeasurable,
      ← (measurePreserving_piCongrLeft (fun _ : ↥S ↦ μ_exp) e).integral_comp']
    refine integral_congr_ae (.of_forall fun x ↦ ?_); simp only [MeasurableEquiv.coe_piCongrLeft]
    refine Fintype.prod_equiv e.symm _ _ fun m ↦ congrArg h (congrArg (0 + ·)
      (Fintype.sum_equiv e.symm _ _ fun j ↦ by
        change (if (e.symm j).1 ≤ (e.symm m).1 then Equiv.piCongrLeft (fun _ ↦ ℝ) e x j else 0)
          = if e.symm j ≤ e.symm m then x (e.symm j) else 0
        rw [← Equiv.apply_symm_apply e j, Equiv.piCongrLeft_apply_apply]; rfl))
  rw [congrArg Complex.ofReal (hpi_eq.trans (exp_order_stat_induction h measurable_cos_integral
    continuousOn_cos_integral hbdd_h (N' + 1) 0 le_rfl))]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t (ht0 : 0 < t) ↦ ?_
  have h_eq : ∀ v, 1 - h v = ∫ w, (1 - Real.cos (v ^ (-1 / α) * w)) ∂ν_W := fun v ↦ by
    dsimp [h]; rw [integral_sub (integrable_const 1) (integrable_cos_mul _), integral_const]; simp
  have h1 : ∫ v in Ioo (0 : ℝ) t, (1 : ℝ) - h v = t - ∫ v in Ioo (0 : ℝ) t, h v := by
    rw [integral_sub (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      (((integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).sub
        (by simpa [h_eq] using hg_int.mono_set Ioo_subset_Ioi_self)).congr_fun
          (fun _ _ ↦ by simp only [Pi.sub_apply, ← h_eq]; ring) measurableSet_Ioo),
      setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le ht0.le, sub_zero]
  simp only [Nat.succ_eq_add_one]; rw [sub_zero, show ∫ v in Ioo (0 : ℝ) t, h v =
    t * (1 - t⁻¹ * ∫ v in Ioo (0 : ℝ) t, ∫ w, (1 - Real.cos (v ^ (-1 / α) * w)) ∂ν_W) by
    simp_rw [← h_eq, h1]; field_simp [ht0.ne']; ring, mul_pow]; ring

private lemma tendsto_lepage_inner_integral {α : ℝ} (hα : α ∈ Ioo 0 2) {ν_W : Measure ℝ}
    [IsProbabilityMeasure ν_W] (hmom : Integrable (fun w : ℝ ↦ |w| ^ α) ν_W) :
    Tendsto (fun t : ℝ ↦ ∫ v in Ioo (0 : ℝ) t, ∫ w, (1 - Real.cos (v ^ (-1 / α) * w)) ∂ν_W)
      atTop (𝓝 ((∫ w, |w| ^ α ∂ν_W) *
        (α * ∫ x in Ioi (0 : ℝ), (1 - Real.cos x) * x ^ (-(α + 1))))) := by
  let g : ℝ → ℝ := fun v ↦ ∫ w, (1 - Real.cos (v ^ (-1 / α) * w)) ∂ν_W
  obtain ⟨hg_int, hg_eq⟩ := integrableOn_one_sub_cos_integral hα hmom
  have hg_nn : ∀ v, 0 ≤ g v := fun v ↦ integral_nonneg fun _ ↦ sub_nonneg.mpr (Real.cos_le_one _)
  change Tendsto (fun t : ℝ ↦ ∫ v in Ioo (0 : ℝ) t, g v) atTop (𝓝 _); rw [← hg_eq]
  simp_rw [← integral_indicator measurableSet_Ioo]; rw [← integral_indicator measurableSet_Ioi]
  refine tendsto_integral_filter_of_dominated_convergence (fun v ↦ (Ioi 0).indicator g v)
    (.of_forall fun _ ↦ (measurable_one_sub_cos_integral (α := α)
      (ν_W := ν_W)).aestronglyMeasurable.indicator measurableSet_Ioo) (.of_forall fun t ↦
      .of_forall fun v ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun u _ ↦ hg_nn u) v)]
        by_cases hv : v ∈ Ioo (0 : ℝ) t
        · rw [indicator_of_mem hv, indicator_of_mem hv.1]
        · rw [indicator_of_notMem hv]; exact indicator_nonneg (fun u _ ↦ hg_nn u) v)
    (hg_int.integrable_indicator measurableSet_Ioi) (.of_forall fun v ↦ by
      by_cases hv : 0 < v
      · rw [indicator_of_mem hv]; exact tendsto_const_nhds.congr' (eventually_gt_atTop v |>.mono
          fun t ht ↦ (indicator_of_mem (Set.mem_Ioo.mpr ⟨hv, ht⟩) g).symm)
      · rw [indicator_of_notMem hv]; exact tendsto_const_nhds.congr fun t ↦ (indicator_of_notMem
          (f := g) fun (h : v ∈ Ioo 0 t) ↦ hv h.1).symm)

/-- **Asymptotic characteristic function of truncated LePage series**: for `α ∈ (0, 2)` and a
symmetric probability measure `ν_W` on `ℝ` with finite `α`-th moment, the characteristic functions
at `1` of the `N`-term LePage partial sums converge as `N → ∞` to the symmetric `α`-stable
characteristic value. -/
theorem tendsto_lepage_partialSum_charFun {α : ℝ} (hα : α ∈ Ioo 0 2) {ν_W : Measure ℝ}
    [IsProbabilityMeasure ν_W] (hsym : ν_W.map Neg.neg = ν_W)
    (hmom : Integrable (fun w : ℝ ↦ |w| ^ α) ν_W) :
    Tendsto (fun N : ℕ ↦ ∫ p : (ℕ → ℝ) × (ℕ → ℝ), Complex.exp (Complex.I * (∑ m ∈ Finset.range N,
        (∑ i ∈ Finset.range (m + 1), p.1 i) ^ (-1 / α) * p.2 m : ℝ))
      ∂((Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).prod
        (Measure.infinitePi (fun _ : ℕ ↦ ν_W)))) atTop (𝓝 ((Real.exp (-(∫ w, |w| ^ α ∂ν_W) *
        (α * ∫ x in Ioi (0 : ℝ), (1 - Real.cos x) * x ^ (-(α + 1)))) : ℝ) : ℂ)) := by
  let μ_exp := expMeasure 1; let μE : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ_exp)
  have instExp : IsProbabilityMeasure μ_exp := isProbabilityMeasure_expMeasure one_pos
  let g : ℝ → ℝ := fun v ↦ ∫ w, (1 - Real.cos (v ^ (-1 / α) * w)) ∂ν_W
  let I_fn : ℝ → ℝ := fun t ↦ ∫ v in Ioo (0 : ℝ) t, g v; let F : ℝ → ℝ := fun t ↦ 1 - t⁻¹ * I_fn t
  let I_lim : ℝ := (∫ w, |w| ^ α ∂ν_W) * (α * ∫ x in Ioi (0 : ℝ), (1 - Real.cos x) * x ^ (-(α + 1)))
  have hg_meas : Measurable g := measurable_one_sub_cos_integral
  have hF_meas : Measurable F := measurable_const.sub (measurable_inv.mul
    ((measurable_setIntegral_Ioo hg_meas).comp (measurable_const.prodMk measurable_id)))
  have hF_bdd : ∀ t > 0, |F t| ≤ 1 := fun t ht ↦ by
    have h_nn : ∀ v, 0 ≤ g v := fun v ↦ integral_nonneg fun _ ↦ sub_nonneg.mpr (Real.cos_le_one _)
    have h_le : ∀ v, g v ≤ 2 := fun v ↦ (integral_mono_ae ((integrable_const 1).sub
      (integrable_cos_mul _)) (integrable_const 2) (ae_of_all _ fun w ↦ by
        simp only [Pi.sub_apply]; linarith [Real.neg_one_le_cos (v ^ (-1 / α) * w)])).trans_eq
      (by simp)
    have hI_le : I_fn t ≤ 2 * t := (setIntegral_mono_on (integrableOn_bounded_Ioo hg_meas (C := 2)
      fun v ↦ by rw [abs_of_nonneg (h_nn v)]; exact h_le v) (integrableOn_const
      (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun v _ ↦ h_le v).trans_eq (by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le ht.le, sub_zero]; ring)
    have h1 : t⁻¹ * I_fn t ≤ 2 :=
      (mul_le_mul_of_nonneg_left hI_le (inv_nonneg.mpr ht.le)).trans_eq (by field_simp [ht.ne'])
    have h2 : 0 ≤ t⁻¹ * I_fn t :=
      mul_nonneg (inv_nonneg.mpr ht.le) (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ h_nn _)
    exact abs_le.mpr ⟨by dsimp [F]; linarith, by dsimp [F]; linarith⟩
  let S : ℕ → (ℕ → ℝ) → ℝ := fun N ω ↦ ∑ i ∈ Finset.range (N + 1), ω i
  have hS_law : ∀ N : ℕ, HasLaw (S N) (gammaMeasure (N + 1 : ℝ) 1) μE := fun N ↦ by
    simpa [S] using (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ ↦ μ_exp)).hasLaw_sum_gammaMeasure (s := Finset.range (N + 1)) (a := fun _ ↦ 1)
      one_pos ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ (fun _ _ ↦ one_pos) fun i _ ↦ by
        simpa [μ_exp, expMeasure] using (measurePreserving_eval_infinitePi (fun _ ↦ μ_exp) i).hasLaw
  have hJ_eq : ∀ N : ℕ, ∫ t in Ioi (0 : ℝ), F t ^ N *
      (t ^ N * Real.exp (-t) / (Nat.factorial N : ℝ)) = ∫ ω : ℕ → ℝ, (F (S N ω)) ^ N ∂μE :=
    fun N ↦ by
      symm; rw [← integral_map (by fun_prop) (hF_meas.pow_const N).aestronglyMeasurable,
        (hS_law N).map_eq, TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi (by positivity)
          one_pos]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [Real.one_rpow, Real.Gamma_nat_eq_factorial, add_sub_cancel_right,
        Real.rpow_natCast, one_mul, smul_eq_mul]; ring
  have hSLLN : ∀ᵐ ω ∂μE, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * S N ω) atTop (𝓝 1) := by
    have hint_id : Integrable id μ_exp :=
      (TauCeti.Probability.integrable_pow_expMeasure one_pos 1).congr (.of_forall fun _ ↦ by simp)
    filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi μ_exp hint_id] with ω hω
    change Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, ω i) atTop (𝓝 (∫ y, y ∂μ_exp))
      at hω
    simp only [μ_exp, TauCeti.Probability.integral_id_expMeasure one_pos, inv_one, smul_eq_mul]
      at hω
    have hadd : Tendsto (fun N : ℕ ↦ 1 + (N : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine (one_mul (1 : ℝ) ▸ hadd.mul (hω.comp (tendsto_add_atTop_nat 1))).congr'
      (eventually_ne_atTop 0 |>.mono fun N hN ↦ by
        dsimp [S]; simp only [Nat.cast_add, Nat.cast_one]
        field_simp [Nat.cast_ne_zero.mpr hN, (by positivity : (N : ℝ) + 1 ≠ 0)])
  have h_pos_all : ∀ᵐ ω ∂μE, ∀ N : ℕ, 0 < S N ω :=
    (ae_all_iff.mpr fun i ↦ ((measurePreserving_eval_infinitePi (fun _ ↦ μ_exp)
      i).hasLaw.ae_iff measurableSet_Ioi.mem).mpr (TauCeti.Probability.ae_pos_expMeasure 1)).mono
      fun _ hω N ↦ Finset.sum_pos (fun i _ ↦ hω i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  have h_ae_lim : ∀ᵐ ω ∂μE, Tendsto (fun N : ℕ ↦ (F (S N ω)) ^ N) atTop
      (𝓝 (Real.exp (-I_lim))) := by
    filter_upwards [hSLLN, h_pos_all] with ω hω hpos
    have hS_top : Tendsto (fun N : ℕ ↦ S N ω) atTop atTop :=
      (hω.pos_mul_atTop zero_lt_one tendsto_natCast_atTop_atTop).congr'
        (eventually_ne_atTop 0 |>.mono fun N hN ↦ by
          rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN), one_mul])
    have h_inv_ratio : Tendsto (fun N : ℕ ↦ (N : ℝ) / S N ω) atTop (𝓝 1) :=
      (inv_one (G := ℝ) ▸ (tendsto_inv₀ one_ne_zero).comp hω).congr'
        (eventually_ne_atTop 0 |>.mono fun N hN ↦ by
          dsimp [Function.comp_def]; field_simp [Nat.cast_ne_zero.mpr hN, (hpos N).ne'])
    have hg_lim : Tendsto (fun N : ℕ ↦ (N : ℝ) * (-(S N ω)⁻¹ * I_fn (S N ω))) atTop
        (𝓝 (-I_lim)) := by
      have hprod := (h_inv_ratio.neg).mul ((tendsto_lepage_inner_integral hα hmom).comp hS_top)
      rw [neg_mul, one_mul] at hprod; exact hprod.congr fun N ↦ by dsimp [Function.comp_def]; ring
    simpa [F, neg_mul, sub_eq_add_neg] using Real.tendsto_one_add_pow_exp_of_tendsto hg_lim
  have h_lim_real : Tendsto (fun N : ℕ ↦ ∫ t in Ioi (0 : ℝ),
      F t ^ N * (t ^ N * Real.exp (-t) / (Nat.factorial N : ℝ))) atTop
      (𝓝 (Real.exp (-I_lim))) := by
    simp_rw [hJ_eq]
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul, Function.comp_apply] using
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun N ↦ (hF_meas.comp (by fun_prop) |>.pow_const N).aestronglyMeasurable)
        (integrable_const 1) (fun N ↦ h_pos_all.mono fun ω hω ↦ by
          rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hF_bdd _ (hω N)))
        h_ae_lim
  have h_cexp := (Complex.continuous_ofReal.tendsto (Real.exp (-I_lim))).comp h_lim_real
  rw [show -I_lim = -(∫ w, |w| ^ α ∂ν_W) *
      (α * ∫ x in Ioi (0 : ℝ), (1 - Real.cos x) * x ^ (-(α + 1))) by dsimp [I_lim]; ring] at h_cexp
  refine h_cexp.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
  rw [Function.comp_apply, ← lepage_partialSum_charFun_eq hα hsym hmom N hN]

end LePageCharFun

/-! ### Part 2: Almost sure convergence of Gaussian-modulated LePage series -/

section LePageGaussianSeries

private lemma summable_succ_rpow {α : ℝ} (hα : α ∈ Ioo 0 2) :
    Summable (fun m : ℕ ↦ (m + 1 : ℝ) ^ (-2 / α)) :=
  ((Real.summable_nat_rpow (p := -2 / α)).mpr (by
    have := (one_lt_div hα.1).mpr hα.2; rw [neg_div]; linarith)).comp_injective
    Nat.succ_injective |>.congr fun m ↦ by simp [Nat.cast_succ]

private lemma sum_trunc_rpow_le {α : ℝ} (hα : α ∈ Ioo 0 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r →
      (∑' m : ℕ, if r ^ α < (m + 1 : ℝ) then (m + 1 : ℝ) ^ (-2 / α) * r ^ 2 else 0) ≤
        C + r ^ α / (2 / α - 1) := by
  let q : ℝ := 2 / α - 1; have hq : 0 < q := sub_pos.mpr (by rw [one_lt_div hα.1]; exact hα.2)
  have hsum_p := summable_succ_rpow hα
  let C : ℝ := (∑' m : ℕ, (m + 1 : ℝ) ^ (-2 / α)) + 1
  let term (r : ℝ) (m : ℕ) : ℝ :=
    if r ^ α < (m + 1 : ℝ) then (m + 1 : ℝ) ^ (-2 / α) * r ^ 2 else 0
  refine ⟨C, add_nonneg (tsum_nonneg fun _ ↦ by positivity) zero_le_one, fun r hr ↦ ?_⟩
  have hrp_sum : Summable (term r) := Summable.of_nonneg_of_le
    (fun _ ↦ by dsimp [term]; split_ifs <;> positivity)
    (fun _ ↦ by dsimp [term]; split_ifs <;> [exact le_rfl; positivity]) (hsum_p.mul_right (r ^ 2))
  rcases le_or_gt r 1 with hr1 | hr1
  · have h1 := hrp_sum.tsum_le_tsum (fun m ↦ by
      dsimp [term]; split_ifs <;>
        [exact mul_le_of_le_one_right (by positivity) (by nlinarith); positivity]) hsum_p
    dsimp [C] at *; linarith [div_nonneg (Real.rpow_nonneg hr α) hq.le]
  · have hr_pos : 0 < r := zero_lt_one.trans hr1; let K : ℕ := Nat.floor (r ^ α)
    have hK_le : (K : ℝ) ≤ r ^ α := Nat.floor_le (by positivity)
    have hlt_K : r ^ α < (K + 1 : ℝ) := Nat.lt_floor_add_one (r ^ α)
    have hneg2 : -2 / α ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hα.1.le
    let ψ : ℕ → ℝ := fun m ↦ (m : ℝ) ^ (-q) / q
    have hmvt : ∀ m : ℕ, 1 ≤ m → (m + 1 : ℝ) ^ (-2 / α) ≤ ψ m - ψ (m + 1) := fun m hm1 ↦ by
      have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun x ↦ -x ^ (-q) / q)
        (fun x ↦ x ^ (-2 / α)) (by linarith : (m : ℝ) < m + 1)
        (fun x hx ↦ (((Real.continuousAt_rpow_const x (-q)
          (Or.inl (lt_of_lt_of_le hm0 hx.1).ne')).neg).div_const q).continuousWithinAt)
        (fun x hx ↦ by
          convert ((Real.hasDerivAt_rpow_const (Or.inl (lt_trans hm0 hx.1).ne')
            (p := -q)).neg).div_const q using 1
          rw [show -q - 1 = -2 / α by dsimp [q]; ring]; field_simp [hq.ne'])
      have hcmp := Real.rpow_le_rpow_of_nonpos (lt_trans hm0 hc.1) hc.2.le hneg2
      rw [hce, show (m + 1 : ℝ) - m = 1 by ring, div_one] at hcmp; dsimp [ψ]; push_cast
      rwa [show -(m + 1 : ℝ) ^ (-q) / q - -(m : ℝ) ^ (-q) / q =
        (m : ℝ) ^ (-q) / q - (m + 1 : ℝ) ^ (-q) / q by ring] at hcmp
    have hzero : ∀ {M : ℕ}, M ≤ K → ∑ m ∈ Finset.range M, term r m = 0 := fun hMK ↦
      Finset.sum_eq_zero fun m hm ↦ by
        have hlt : (m + 1 : ℝ) ≤ K := by
          exact_mod_cast Nat.succ_le_of_lt ((Finset.mem_range.mp hm).trans_le hMK)
        dsimp [term]; exact ite_eq_right (not_lt.mpr (hlt.trans hK_le))
    have hpartial : ∀ N : ℕ, ∑ m ∈ Finset.range N, term r m ≤ 1 + r ^ α / q := fun N ↦ by
      rcases le_or_gt N K with hNK | hKN; · rw [hzero hNK]; positivity
      · have hsplit : ∑ m ∈ Finset.range N, term r m = term r K +
            ∑ m ∈ Finset.Ico (K + 1) N, term r m := by
          rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive (term r) (Nat.zero_le (K + 1))
            hKN, Nat.Ico_zero_eq_range, Finset.sum_range_succ, hzero le_rfl, zero_add]
        have hK_term : term r K ≤ 1 := by
          dsimp [term]; rw [ite_eq_left hlt_K]; refine (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos (by positivity) hlt_K.le hneg2) (sq_nonneg _)).trans_eq ?_
          rw [← Real.rpow_mul hr_pos.le, show α * (-2 / α) = -2 by field_simp [hα.1.ne'],
            ← Real.rpow_natCast r 2, ← Real.rpow_add hr_pos]; simp
        have htail : ∑ m ∈ Finset.Ico (K + 1) N, term r m ≤ r ^ 2 * ψ (K + 1) := by
          refine ((Finset.sum_le_sum fun m _ ↦ ?_).trans (by
            rw [← Finset.sum_mul, mul_comm _ (r ^ 2)])).trans
            (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun m hm ↦ hmvt m (le_trans
              (by omega : 1 ≤ K + 1) (Finset.mem_Ico.mp hm).1)).trans ?_) (sq_nonneg _))
          · dsimp [term]; split_ifs <;> [rw [mul_comm]; positivity]
          · rw [Finset.sum_Ico_eq_sub _ hKN, Finset.sum_range_sub', Finset.sum_range_sub']
            linarith [div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) (-q)) hq.le]
        have htail_mul : r ^ 2 * ψ (K + 1) ≤ r ^ α / q := by
          dsimp [ψ]; push_cast
          exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos
            (by positivity) hlt_K.le (neg_nonpos.mpr hq.le)) hq.le) (sq_nonneg _)).trans_eq (by
            rw [← Real.rpow_mul hr_pos.le, mul_div_assoc', ← Real.rpow_natCast r 2,
              ← Real.rpow_add hr_pos]; congr 2; dsimp [q]; field_simp [hα.1.ne']; ring)
        linarith
    have htsum := Real.tsum_le_of_sum_range_le
      (fun _ ↦ by dsimp [term]; split_ifs <;> positivity) hpartial
    have hts_nn : 0 ≤ ∑' m : ℕ, (m + 1 : ℝ) ^ (-2 / α) := tsum_nonneg fun _ ↦ by positivity
    dsimp [C, q] at *; linarith

/-- **Almost sure square-summability of LePage weights**: for `α ∈ (0, 2)`, identically
distributed `Y n : Ω → ℂ` with finite `α`-th moment and arrival times `Γ m` satisfying
`liminf Γ m / m > 0` almost surely, `∑ m, (Γ (m + 1) ω) ^ (-2 / α) * ‖Y m ω‖ ^ 2` is almost
surely summable. -/
theorem ae_summable_lepage_sq_norm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Ioo 0 2) {Y : ℕ → Ω → ℂ}
    (hY_meas : ∀ n, Measurable (Y n)) (hY_id : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hY_mom : Integrable (fun ω ↦ ‖Y 0 ω‖ ^ α) P) {Γ : ℕ → Ω → ℝ}
    (hΓ : ∀ᵐ ω ∂P, ∃ c > 0, ∀ m : ℕ, 1 ≤ m → c * (m : ℝ) ≤ Γ m ω) :
    ∀ᵐ ω ∂P, Summable (fun m : ℕ ↦ (Γ (m + 1) ω) ^ (-2 / α) * ‖Y m ω‖ ^ 2) := by
  let A : ℕ → Set Ω := fun m ↦ {ω | (m + 1 : ℝ) ≤ ‖Y m ω‖ ^ α}
  have hA_sum : (∑' m : ℕ, P (A m)) ≠ ⊤ := by
    have hA_eq : ∀ m, P (A m) = P {ω | (m + 1 : ℝ) ≤ ‖Y 0 ω‖ ^ α} := fun m ↦ by
      rw [show A m = (fun ω ↦ ‖Y m ω‖ ^ α) ⁻¹' Ici (m + 1 : ℝ) from rfl, ← Measure.map_apply
        (by fun_prop) measurableSet_Ici, show (fun ω ↦ ‖Y m ω‖ ^ α) = (fun x ↦ ‖x‖ ^ α) ∘ Y m
        from rfl, ((hY_id m).comp (measurable_norm.pow_const α)).map_eq,
        Measure.map_apply (by fun_prop) measurableSet_Ici]; rfl
    let ind : ℕ → Ω → ℝ≥0∞ := fun m ↦ ({ω' : Ω | (m + 1 : ℝ) ≤ ‖Y 0 ω'‖ ^ α}).indicator 1
    have hm_set : ∀ m : ℕ, MeasurableSet {ω' : Ω | (m + 1 : ℝ) ≤ ‖Y 0 ω'‖ ^ α} :=
      fun _ ↦ measurableSet_le measurable_const ((hY_meas 0).norm.pow_const α)
    simp_rw [hA_eq, ← lintegral_indicator_one (hm_set _)]
    rw [← lintegral_tsum (f := ind) fun m ↦ (measurable_const.indicator (hm_set m)).aemeasurable]
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hY_mom.hasFiniteIntegral)
    refine (tsum_eq_sum (s := Finset.range ⌊‖Y 0 ω‖ ^ α⌋₊) fun m hm ↦ indicator_of_notMem
      (fun hle ↦ hm (Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self m)
        (Nat.le_floor (by push_cast; exact hle))))) _).trans_le ((Finset.sum_le_sum fun _ _ ↦
      indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) ω).trans ?_)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_natCast, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le (by positivity))
  have hBC : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, ‖Y m ω‖ ^ α < (m + 1 : ℝ) :=
    (ae_eventually_notMem hA_sum).mono fun _ hω ↦ hω.mono fun _ hm ↦ not_le.mp hm
  obtain ⟨C, hC_nn, hC_bound⟩ := sum_trunc_rpow_le hα
  let term (m : ℕ) (r : ℝ) : ℝ :=
    if r ^ α < (m + 1 : ℝ) then (m + 1 : ℝ) ^ (-2 / α) * r ^ 2 else 0
  have hterm_m : ∀ m, Measurable (term m) := fun m ↦ Measurable.ite
    (measurableSet_lt (measurable_id.pow_const α) measurable_const) (by fun_prop) measurable_const
  let Z : ℕ → Ω → ℝ := fun m ω ↦ term m ‖Y m ω‖
  have hZ_meas : ∀ m, Measurable (Z m) := fun m ↦ (hterm_m m).comp (hY_meas m).norm
  have hZ_lint : ∫⁻ ω, (∑' m : ℕ, ENNReal.ofReal (Z m ω)) ∂P < ⊤ := by
    rw [lintegral_tsum fun m ↦ (hZ_meas m).ennreal_ofReal.aemeasurable]
    simp_rw [fun m ↦ show ∫⁻ ω, ENNReal.ofReal (Z m ω) ∂P =
        ∫⁻ ω, ENNReal.ofReal (term m ‖Y 0 ω‖) ∂P by
      rw [← lintegral_map (hterm_m m).ennreal_ofReal (hY_meas m).norm,
        show Measure.map (fun ω ↦ ‖Y m ω‖) P = Measure.map (fun ω ↦ ‖Y 0 ω‖) P from
          ((hY_id m).comp measurable_norm).map_eq,
        lintegral_map (hterm_m m).ennreal_ofReal (hY_meas 0).norm]]
    rw [← lintegral_tsum (f := fun m ω ↦ ENNReal.ofReal (term m ‖Y 0 ω‖))
      fun m ↦ ((hterm_m m).comp (hY_meas 0).norm).ennreal_ofReal.aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_)
      ((integrable_const C).add (hY_mom.div_const (2 / α - 1))).hasFiniteIntegral
    have hs : Summable (fun m : ℕ ↦ term m ‖Y 0 ω‖) := Summable.of_nonneg_of_le
      (fun _ ↦ by dsimp [term]; split_ifs <;> positivity) (fun _ ↦ by
        dsimp [term]; split_ifs <;> [exact le_rfl; positivity])
      ((summable_succ_rpow hα).mul_right (‖Y 0 ω‖ ^ 2))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by dsimp [term]; split_ifs <;> positivity) hs]
    have h2a : 0 < 2 / α - 1 := sub_pos.mpr (by rw [one_lt_div hα.1]; exact hα.2)
    refine (ENNReal.ofReal_le_ofReal (hC_bound ‖Y 0 ω‖ (norm_nonneg _))).trans_eq ?_
    dsimp only [Pi.add_apply]; rw [Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (add_nonneg hC_nn (div_nonneg (by positivity) h2a.le))]
  have hZ_sum : ∀ᵐ ω ∂P, Summable (fun m ↦ Z m ω) :=
    (ae_lt_top' (Measurable.tsum fun m ↦ (hZ_meas m).ennreal_ofReal).aemeasurable
      hZ_lint.ne).mono fun _ hω ↦ (ENNReal.summable_toReal hω.ne).congr fun m ↦
      ENNReal.toReal_ofReal (by dsimp [Z, term]; split_ifs <;> positivity)
  filter_upwards [hBC, hZ_sum, hΓ] with ω hω_bc hω_sum ⟨c, hc, hΓ_lb⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp hω_bc
  have h_nat : Summable (fun m : ℕ ↦ (m + 1 : ℝ) ^ (-2 / α) * ‖Y m ω‖ ^ 2) :=
    (summable_nat_add_iff M).mp (((summable_nat_add_iff M).mpr hω_sum).congr fun m ↦ by
      dsimp [Z, term]; rw [ite_eq_left (hM (m + M) (by omega))])
  refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (Real.rpow_nonneg
    (le_trans (by positivity) (hΓ_lb (m + 1) (by omega))) _) (sq_nonneg _)) (fun m ↦ ?_)
    (h_nat.mul_left (c ^ (-2 / α)))
  have hlb_m : c * (m + 1 : ℝ) ≤ Γ (m + 1) ω := by
    simpa [Nat.cast_add, Nat.cast_one] using hΓ_lb (m + 1) (by omega)
  have hrpow : (Γ (m + 1) ω) ^ (-2 / α) ≤ (c * (m + 1 : ℝ)) ^ (-2 / α) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hlb_m
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hα.1.le)
  rw [Real.mul_rpow hc.le (by positivity : (0 : ℝ) ≤ m + 1)] at hrpow
  exact (mul_le_mul_of_nonneg_right hrpow (sq_nonneg _)).trans_eq (mul_assoc _ _ _)

/-- **Almost sure convergence of centered Gaussian L² series**: for independent `g n` with law
`gaussianReal 0 v` and `∑ (c n)^2 < ∞`, the series `∑ c n * g n` converges almost surely. -/
theorem ae_tendsto_gaussian_l2_series {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : ℕ → Ω → ℝ} {v : ℝ≥0} (hind : iIndepFun g P)
    (hg : ∀ n, HasLaw (g n) (gaussianReal 0 v) P) {c : ℕ → ℝ}
    (hc : Summable (fun n ↦ (c n) ^ 2)) :
    ∀ᵐ ω ∂P, ∃ L : ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n * g n ω) atTop (𝓝 L) := by
  let g' : ℕ → Ω → ℝ := fun n ↦ (hg n).aemeasurable.mk (g n)
  have hg'_meas : ∀ n, Measurable (g' n) := fun n ↦ (hg n).aemeasurable.measurable_mk
  have hg'_eq : ∀ n, g n =ᵐ[P] g' n := fun n ↦ (hg n).aemeasurable.ae_eq_mk
  have hg'_ind : iIndepFun g' P := hind.congr hg'_eq
  have hg'_law : ∀ n, HasLaw (g' n) (gaussianReal 0 v) P := fun n ↦ (hg n).congr (hg'_eq n).symm
  let ℱ : Filtration ℕ ‹MeasurableSpace Ω› :=
    { seq := fun n ↦ ⨆ k ∈ {k : ℕ | k < n}, MeasurableSpace.comap (g' k) inferInstance
      mono' := fun _ _ hij ↦ biSup_mono fun _ (hk : _ < _) ↦ lt_of_lt_of_le hk hij
      le' := fun _ ↦ iSup₂_le fun k _ ↦ (hg'_meas k).comap_le }
  let M : ℕ → Ω → ℝ := fun n ↦ ∑ k ∈ Finset.range n, fun ω ↦ c k * g' k ω
  have hM_adp : StronglyAdapted ℱ M := fun n ↦ Finset.stronglyMeasurable_sum (Finset.range n)
    fun k hk ↦ ((comap_measurable (g' k)).stronglyMeasurable.const_mul (c k)).mono
      (le_biSup (fun j ↦ MeasurableSpace.comap (g' j) inferInstance) (Finset.mem_range.mp hk))
  have hg'_L2 : ∀ n, MemLp (g' n) 2 P := fun n ↦ (memLp_map_measure_iff aestronglyMeasurable_id
    (hg'_law n).aemeasurable).mp (by rw [(hg'_law n).map_eq]; exact memLp_id_gaussianReal 2)
  have hM_L2 : ∀ n, MemLp (M n) 2 P :=
    fun n ↦ memLp_finsetSum' (Finset.range n) fun k _ ↦ (hg'_L2 k).const_mul (c k)
  have hM_mart : Martingale M ℱ P := by
    refine martingale_of_condExp_sub_eq_zero_nat hM_adp (fun n ↦ (hM_L2 n).integrable one_le_two)
      fun n ↦ ?_
    rw [show M (n + 1) - M n = fun ω ↦ c n * g' n ω by ext ω; simp [M, Finset.sum_range_succ]]
    have h2 := indep_iSup_of_disjoint (fun k ↦ (hg'_meas k).comap_le) hg'_ind
      (S := {n}) (T := {k : ℕ | k < n}) (by simp); rw [iSup_singleton] at h2
    refine (condExp_indep_eq ((hg'_meas n).const_mul (c n)).comap_le (ℱ.le n)
      (comap_measurable (fun ω ↦ c n * g' n ω)).stronglyMeasurable (indep_of_indep_of_le_left h2
        fun s ⟨t, ht, hst⟩ ↦ ⟨(c n * ·) ⁻¹' t, measurable_const_mul (c n) ht, hst⟩)).trans
      (.of_forall fun _ ↦ ?_)
    rw [integral_const_mul, (hg'_law n).integral_eq, integral_id_gaussianReal, mul_zero]; rfl
  have hM_bdd : ∀ n, eLpNorm (M n) 1 P ≤ ENNReal.ofReal √((v : ℝ) * ∑' k : ℕ, (c k) ^ 2) := by
    intro n; refine (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans ?_
    have hvar : Var[M n; P] = ∑ k ∈ Finset.range n, (c k) ^ 2 * (v : ℝ) := by
      rw [IndepFun.variance_sum (fun k _ ↦ (hg'_L2 k).const_mul _) fun i _ j _ hij ↦
        (hg'_ind.indepFun hij).comp (measurable_const_mul _) (measurable_const_mul _)]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [variance_const_mul, (hg'_law k).variance_eq, variance_id_gaussianReal]
    have hmean0 : ∫ ω, M n ω ∂P = 0 := by
      simp [M, integral_finsetSum _ fun k _ ↦ ((hg'_L2 k).integrable one_le_two).const_mul _,
        integral_const_mul, (hg'_law _).integral_eq]
    have hsq_le : ∫ ω, M n ω ^ 2 ∂P ≤ (v : ℝ) * ∑' k : ℕ, (c k) ^ 2 := by
      have hve := variance_eq_sub (hM_L2 n)
      simp only [Pi.pow_apply, hmean0, zero_pow two_ne_zero, sub_zero] at hve
      rw [← hve, hvar, ← Finset.sum_mul, mul_comm _ (v : ℝ)]
      exact mul_le_mul_of_nonneg_left (hc.sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)) v.coe_nonneg
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hM_L2 n).aestronglyMeasurable, ENNReal.toReal_ofNat, one_div, show
      (∫⁻ ω, ‖M n ω‖ₑ ^ (2 : ℝ) ∂P) = ENNReal.ofReal (∫ ω, M n ω ^ 2 ∂P) from by
        rw [ofReal_integral_eq_lintegral_ofReal (hM_L2 n).integrable_sq (.of_forall fun _ ↦
          sq_nonneg _)]; congr 1 with ω; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          ENNReal.rpow_natCast, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
          sq_abs],
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity),
      ← one_div, ← Real.sqrt_eq_rpow]; exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hsq_le)
  filter_upwards [hM_mart.submartingale.exists_ae_tendsto_of_bdd
      ((iSup_le hM_bdd).trans_lt ENNReal.ofReal_lt_top), ae_all_iff.mpr hg'_eq]
    with ω ⟨L, hL⟩ heq; exact ⟨L, hL.congr fun N ↦ by simp only [M, Finset.sum_apply, heq]⟩

/-- **Almost sure convergence of Gaussian-modulated LePage series**: for `α ∈ (0, 2)`,
identically distributed `Y n : Ω → ℂ` with finite `α`-th moment, arrival times `Γ m` with
`liminf Γ m / m > 0` a.s., and an independent i.i.d. sequence `g n : Ω → ℂ` with centered Gaussian
real and imaginary parts, the series `∑ m, (Γ (m + 1) ω) ^ (-1 / α) * Y m ω * g m ω` converges
almost surely in `ℂ`. -/
theorem ae_tendsto_lepage_gaussian_series {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Ioo 0 2) {Γ : ℕ → Ω → ℝ} {Y : ℕ → Ω → ℂ}
    {g : ℕ → Ω → ℂ} {σ : ℝ≥0} (hΓ_meas : ∀ n, Measurable (Γ n))
    (hY_meas : ∀ n, Measurable (Y n)) (hg_meas : ∀ n, Measurable (g n))
    (hΓ : ∀ᵐ ω ∂P, ∃ c > 0, ∀ m : ℕ, 1 ≤ m → c * (m : ℝ) ≤ Γ m ω)
    (hY_id : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hY_mom : Integrable (fun ω ↦ ‖Y 0 ω‖ ^ α) P) (hg_ind : iIndepFun g P)
    (hg_re : ∀ n, HasLaw (fun ω ↦ (g n ω).re) (gaussianReal 0 (σ ^ 2)) P)
    (hg_im : ∀ n, HasLaw (fun ω ↦ (g n ω).im) (gaussianReal 0 (σ ^ 2)) P)
    (hpair_ind : IndepFun (fun ω ↦ (fun n ↦ Γ n ω, fun n ↦ Y n ω)) (fun ω n ↦ g n ω) P) :
    ∀ᵐ ω ∂P, ∃ L : ℂ, Tendsto (fun N ↦ ∑ m ∈ Finset.range N,
      (((Γ (m + 1) ω) ^ (-1 / α) : ℝ) : ℂ) * Y m ω * g m ω) atTop (𝓝 L) := by
  let Φ : Ω → (ℕ → ℝ) × (ℕ → ℂ) := fun ω ↦ (fun n ↦ Γ n ω, fun n ↦ Y n ω)
  let Ψ : Ω → ℕ → ℂ := fun ω n ↦ g n ω
  have hΦ_m : Measurable Φ := (measurable_pi_iff.mpr hΓ_meas).prodMk (measurable_pi_iff.mpr hY_meas)
  have hΨ_m : Measurable Ψ := measurable_pi_iff.mpr hg_meas
  let μ₁ := P.map Φ; let μ₂ := P.map Ψ
  have instμ₁ : IsProbabilityMeasure μ₁ := (Measure.isProbabilityMeasure_map_iff
    hΦ_m.aemeasurable).mpr inferInstance
  have instμ₂ : IsProbabilityMeasure μ₂ := (Measure.isProbabilityMeasure_map_iff
    hΨ_m.aemeasurable).mpr inferInstance
  let S_fn : ℕ → (((ℕ → ℝ) × (ℕ → ℂ)) × (ℕ → ℂ)) → ℂ := fun N z ↦
    ∑ m ∈ Finset.range N, (((z.1.1 (m + 1)) ^ (-1 / α) : ℝ) : ℂ) * z.1.2 m * z.2 m
  let E : Set (((ℕ → ℝ) × (ℕ → ℂ)) × (ℕ → ℂ)) := {z | ∃ L : ℂ, Tendsto (S_fn · z) atTop (𝓝 L)}
  have hE_meas : MeasurableSet E := measurableSet_exists_tendsto fun N ↦ by fun_prop
  have hμ₁_ae : ∀ᵐ x ∂μ₁, Summable (fun m : ℕ ↦ (x.1 (m + 1)) ^ (-2 / α) * ‖x.2 m‖ ^ 2) ∧
      ∀ m : ℕ, 0 < x.1 (m + 1) := by
    have hP_pos : ∀ᵐ ω ∂P, ∀ m : ℕ, 0 < Γ (m + 1) ω := hΓ.mono fun ω ⟨c, hc, hlb⟩ m ↦
      lt_of_lt_of_le (by positivity : 0 < c * (m + 1 : ℝ))
        (by simpa [Nat.cast_add, Nat.cast_one] using hlb (m + 1) (by omega))
    let E1 : Set ((ℕ → ℝ) × (ℕ → ℂ)) :=
      {x | Summable (fun m : ℕ ↦ (x.1 (m + 1)) ^ (-2 / α) * ‖x.2 m‖ ^ 2) ∧ ∀ m, 0 < x.1 (m + 1)}
    have hE1_m : MeasurableSet E1 := by
      rw [show E1 = (⋂ m : ℕ, {x : (ℕ → ℝ) × (ℕ → ℂ) | 0 < x.1 (m + 1)}) ∩ (⋃ N : ℕ, ⋂ K : ℕ,
          {x : (ℕ → ℝ) × (ℕ → ℂ) | ∑ m ∈ Finset.range K,
            (x.1 (m + 1)) ^ (-2 / α) * ‖x.2 m‖ ^ 2 ≤ (N : ℝ)}) from by
        ext x; simp only [E1, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion]
        refine ⟨fun ⟨hs, hp⟩ ↦ ?_, fun ⟨hp, N, hN⟩ ↦ ⟨summable_of_sum_range_le
          (fun m ↦ mul_nonneg (Real.rpow_nonneg (hp m).le _) (sq_nonneg _)) hN, hp⟩⟩
        obtain ⟨N, hN⟩ := exists_nat_ge (∑' m : ℕ, (x.1 (m + 1)) ^ (-2 / α) * ‖x.2 m‖ ^ 2)
        exact ⟨hp, N, fun K ↦ (hs.sum_le_tsum (Finset.range K) fun m _ ↦
          mul_nonneg (Real.rpow_nonneg (hp m).le _) (sq_nonneg _)).trans hN⟩]
      exact (MeasurableSet.iInter fun _ ↦ measurableSet_lt measurable_const (by fun_prop)).inter
        (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_le (by fun_prop) measurable_const)
    change μ₁ E1ᶜ = 0; rw [Measure.map_apply hΦ_m hE1_m.compl]
    exact ae_iff.mp ((ae_summable_lepage_sq_norm hα hY_meas hY_id hY_mom hΓ).and hP_pos)
  have hg_eval_ind : iIndepFun (fun n (w : ℕ → ℂ) ↦ w n) μ₂ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
    rw [Measure.map_apply hΨ_m (Finset.measurableSet_biInter S fun i hi ↦ (measurable_pi_apply i)
        (hsets i hi)), Finset.prod_congr rfl fun i hi ↦ Measure.map_apply hΨ_m
        ((measurable_pi_apply i) (hsets i hi))]
    simp only [Set.preimage_iInter, Set.preimage_preimage]
    exact iIndepFun_iff_measure_inter_preimage_eq_mul.mp hg_ind S hsets
  have hasLaw_proj : ∀ (f : ℂ → ℝ), Measurable f →
      (∀ n, HasLaw (fun ω ↦ f (g n ω)) (gaussianReal 0 (σ ^ 2)) P) →
      ∀ n, HasLaw (fun w : ℕ → ℂ ↦ f (w n)) (gaussianReal 0 (σ ^ 2)) μ₂ := fun f hf h n ↦
    ⟨(hf.comp (measurable_pi_apply n)).aemeasurable, by dsimp [μ₂]; rw [Measure.map_map
      (hf.comp (measurable_pi_apply n)) hΨ_m (g := fun w : ℕ → ℂ ↦ f (w n))]; exact (h n).map_eq⟩
  have hg_re_law := hasLaw_proj Complex.re Complex.continuous_re.measurable hg_re
  have hg_im_law := hasLaw_proj Complex.im Complex.continuous_im.measurable hg_im
  have hprod_ae : ∀ᵐ z ∂(μ₁.prod μ₂), z ∈ E := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem hE_meas]; filter_upwards [hμ₁_ae] with x ⟨hx_sum, hx_pos⟩
    let c_re m := (x.1 (m + 1)) ^ (-1 / α) * (x.2 m).re
    let c_im m := (x.1 (m + 1)) ^ (-1 / α) * (x.2 m).im
    have hc_p : ∀ f : ℂ → ℝ, (∀ z, |f z| ≤ ‖z‖) → Summable fun m ↦
        ((x.1 (m + 1)) ^ (-1 / α) * f (x.2 m)) ^ 2 := fun f hf ↦ by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_) hx_sum
      rw [mul_pow, show ((x.1 (m + 1)) ^ (-1 / α)) ^ 2 = (x.1 (m + 1)) ^ (-2 / α) by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hx_pos m).le]; congr 1; ring]
      refine mul_le_mul_of_nonneg_left (sq_le_sq.mpr ?_) (Real.rpow_nonneg (hx_pos m).le _)
      simpa [abs_norm] using hf (x.2 m)
    have hre_i := hg_eval_ind.comp (fun _ z ↦ z.re) (fun _ ↦ Complex.continuous_re.measurable)
    have him_i := hg_eval_ind.comp (fun _ z ↦ z.im) (fun _ ↦ Complex.continuous_im.measurable)
    filter_upwards [ae_tendsto_gaussian_l2_series hre_i hg_re_law (hc_p _ Complex.abs_re_le_norm),
      ae_tendsto_gaussian_l2_series him_i hg_im_law (hc_p _ Complex.abs_im_le_norm),
      ae_tendsto_gaussian_l2_series him_i hg_im_law (hc_p _ Complex.abs_re_le_norm),
      ae_tendsto_gaussian_l2_series hre_i hg_re_law (hc_p _ Complex.abs_im_le_norm)] with
      w ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩ ⟨L₃, hL₃⟩ ⟨L₄, hL₄⟩
    refine ⟨((L₁ - L₂ : ℝ) : ℂ) + Complex.I * ((L₃ + L₄ : ℝ) : ℂ), ?_⟩
    have h_eq : ∀ N, S_fn N (x, w) = ((∑ m ∈ Finset.range N, (c_re m * (w m).re -
        c_im m * (w m).im) : ℝ) : ℂ) + Complex.I * ((∑ m ∈ Finset.range N,
        (c_re m * (w m).im + c_im m * (w m).re) : ℝ) : ℂ) := fun N ↦ by
      dsimp [S_fn, c_re, c_im]; push_cast; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; apply Complex.ext <;> simp
    simp_rw [h_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    exact (Complex.continuous_ofReal.tendsto _ |>.comp (hL₁.sub hL₂)).add
      (tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto _ |>.comp (hL₃.add hL₄)))
  rw [ae_iff, show {a | a ∉ E} = Eᶜ from rfl,
    ← hpair_ind.map_prod_eq_prod_map_map hΦ_m.aemeasurable hΨ_m.aemeasurable,
    Measure.map_apply (hΦ_m.prodMk hΨ_m) hE_meas.compl] at hprod_ae; exact ae_iff.mpr hprod_ae

end LePageGaussianSeries

end ProbabilityTheory
