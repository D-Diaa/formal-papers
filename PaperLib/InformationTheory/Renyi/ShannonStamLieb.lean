module

public import PaperLib.InformationTheory.Renyi.Convolution

import PaperLib.InformationTheory.Renyi.OrderComparison
import PaperLib.MeasureTheory.Integral.SharpYoung.Tensor
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Multivariate Shannon–Stam–Lieb Entropy Power Inequality

Unconditional multivariate Shannon–Stam–Lieb entropy power inequality
$N_1(\mu \mathbin{\ast} \nu) \ge N_1(\mu) + N_1(\nu)$ on any finite-dimensional real inner product
space `E`, together with its finite-family (`piMeasureConv`) and mutually independent
random-vector (`ProbabilityTheory.iIndepFun`) extensions, proved by differentiating Beckner's
sharp Euclidean Young convolution inequality at $p = q = r = 1$ and passing from bounded compactly
regularized densities to arbitrary Borel probability measures via height truncation and dominated
convergence.

## Main declarations

- `diffRenyiEntropyPowerMeasure_one_add_le_conv`: unconditional binary Shannon–Stam–Lieb entropy
  power inequality $N_1(\mu) + N_1(\nu) \le N_1(\mu \mathbin{\ast} \nu)$.
- `sum_diffRenyiEntropyPowerMeasure_one_le_piMeasureConv`: finite-family entropy power inequality
  $\sum_{i \in \iota} N_1(\mu_i) \le N_1(\mathrm{piMeasureConv}\,\mu)$.
- `sum_diffRenyiEntropyPowerMeasure_one_le_of_iIndepFun`: mutually independent random-vector
  entropy power inequality $\sum_{i \in \iota} N_1(P.\mathrm{map}\,(X_i)) \le
  N_1(P.\mathrm{map}\,(\sum_{i \in \iota} X_i))$.
-/

@[expose] public section
open Filter MeasureTheory Real Set
open scoped Convolution ENNReal NNReal Pointwise RealInnerProductSpace Topology
noncomputable section
namespace InformationTheory

/-! ### Multivariate Shannon–Stam–Lieb Entropy Power Inequality ($\alpha = 1$) -/

section ShannonStamLiebEPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Pointwise integrable-majorant inequality $|u \log u| \le |v \log v| + v$ for $0 \le u \le v$,
valid without any finite-volume assumption on the ambient space. -/
private lemma abs_mul_log_le_of_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    |u * Real.log u| ≤ |v * Real.log v| + v := by
  have hv : 0 ≤ v := hu.trans huv
  rcases eq_or_lt_of_le hu with rfl | hupos
  · simp only [Real.log_zero, mul_zero, abs_zero]; positivity
  · have hvpos : 0 < v := hupos.trans_le huv
    by_cases hu1 : 1 ≤ u
    · have hv1 : 1 ≤ v := hu1.trans huv
      have hlog_u : 0 ≤ Real.log u := Real.log_nonneg hu1
      have hlog_v : 0 ≤ Real.log v := Real.log_nonneg hv1
      rw [abs_of_nonneg (mul_nonneg hupos.le hlog_u),
        abs_of_nonneg (mul_nonneg hvpos.le hlog_v)]
      have hmul : u * Real.log u ≤ v * Real.log v :=
        mul_le_mul huv (Real.log_le_log hupos huv) hlog_u hvpos.le
      linarith
    · rw [not_le] at hu1
      have hlog_u_neg : Real.log u < 0 := Real.log_neg hupos hu1
      rw [abs_of_neg (mul_neg_of_pos_of_neg hupos hlog_u_neg), neg_mul_eq_mul_neg]
      by_cases hulog : -1 ≤ Real.log u
      · have hle_u : u * (-Real.log u) ≤ u := by nlinarith
        linarith [abs_nonneg (v * Real.log v)]
      · rw [not_le] at hulog
        by_cases hvlog : Real.log v ≤ -1
        · have h1 := Real.log_le_sub_one_of_pos (div_pos hvpos hupos)
          rw [Real.log_div hvpos.ne' hupos.ne'] at h1
          have hmul := mul_le_mul_of_nonneg_left h1 hupos.le
          have hdiv : u * (v / u - 1) = v - u := by field_simp [hupos.ne']
          rw [hdiv] at hmul
          have hnonpos : (v - u) * (Real.log v + 1) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr huv) (by linarith)
          have hmono : u * (-Real.log u) ≤ v * (-Real.log v) := by nlinarith
          have hv_abs : v * (-Real.log v) ≤ |v * Real.log v| := by
            rw [← neg_mul_eq_mul_neg]
            exact neg_le_abs _
          linarith
        · rw [not_le] at hvlog
          have hexp_lt_v : Real.exp (-1) < v := by
            rw [← Real.exp_log hvpos]
            exact Real.exp_lt_exp.mpr hvlog
          have hu_le_exp : u * (-Real.log u) ≤ Real.exp (-1) := by
            have h1 := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-1)) hupos)
            rw [Real.log_div (Real.exp_pos (-1)).ne' hupos.ne', Real.log_exp] at h1
            have hmul := mul_le_mul_of_nonneg_left h1 hupos.le
            have hdiv : u * (Real.exp (-1) / u - 1) = Real.exp (-1) - u := by
              field_simp [hupos.ne']
            rw [hdiv] at hmul
            linarith
          linarith [abs_nonneg (v * Real.log v)]

private lemma integral_rpow_pos_of_prob {u : E → ℝ} (hu0 : ∀ x, 0 ≤ u x)
    (hu_one : ∫ x, u x = 1) {p : ℝ}
    (hu_p : Integrable (fun x ↦ (u x) ^ p) volume) :
    0 < ∫ x, (u x) ^ p := by
  have hnn : 0 ≤ ∫ x, (u x) ^ p := integral_nonneg fun x ↦ Real.rpow_nonneg (hu0 x) p
  rcases eq_or_lt_of_le hnn with hzero | hpos
  · exfalso
    have hae0 : (fun x ↦ (u x) ^ p) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ Real.rpow_nonneg (hu0 x) p) hu_p).mp hzero.symm
    have hu_ae0 : u =ᵐ[volume] 0 := hae0.mono fun x hx ↦ by
      dsimp only [Pi.zero_apply] at hx ⊢
      by_contra hne
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hu0 x) (Ne.symm hne)) p).ne' hx
    have hu_ae0' : u =ᵐ[volume] fun _ : E ↦ (0 : ℝ) := hu_ae0
    have h01 : (1 : ℝ) = 0 := by rw [← hu_one, integral_congr_ae hu_ae0', integral_zero]
    exact one_ne_zero h01
  · exact hpos

/-- Right-derivative limit $\lim_{p \to 1^+} \frac{\log \int u^p}{p - 1} = \int u \log u$ for any
bounded probability density $0 \le u \le M$ ($M \ge 1$) with $u \log u$ integrable. -/
private lemma tendsto_log_integral_rpow_div_sub_one {u : E → ℝ} {M : ℝ} (hM1 : 1 ≤ M)
    (hu_meas : Measurable u) (hu0 : ∀ x, 0 ≤ u x) (huM : ∀ x, u x ≤ M)
    (hu_int : Integrable u volume) (hu_one : ∫ x, u x = 1)
    (hu_log : Integrable (fun x ↦ u x * Real.log (u x)) volume) :
    Tendsto (fun p : ℝ ↦ Real.log (∫ x, (u x) ^ p) / (p - 1))
      (𝓝[>] 1) (𝓝 (∫ x, u x * Real.log (u x))) := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hdiff_tendsto : Tendsto (fun p : ℝ ↦ ((∫ x, (u x) ^ p) - 1) / (p - 1))
      (𝓝[>] 1) (𝓝 (∫ x, u x * Real.log (u x))) := by
    rw [tendsto_iff_seq_tendsto]
    intro ps hps
    have hps_mem : ∀ᶠ n in atTop, ps n ∈ Ioo (1 : ℝ) 2 := by
      have hgt1 : ∀ᶠ n in atTop, (1 : ℝ) < ps n := hps.eventually eventually_mem_nhdsWithin
      have hlt2 : ∀ᶠ n in atTop, ps n < 2 :=
        (hps.mono_right nhdsWithin_le_nhds).eventually (Iio_mem_nhds one_lt_two)
      exact hgt1.and hlt2
    let q : ℕ → ℝ := fun n ↦ if ps n ∈ Ioo (1 : ℝ) 2 then ps n else 3 / 2
    have hq_in : ∀ n, q n ∈ Ioo (1 : ℝ) 2 := fun n ↦ by
      dsimp only [q]; split_ifs with h
      · exact h
      · constructor <;> norm_num
    have hq_tendsto : Tendsto q atTop (𝓝 1) := by
      refine (hps.mono_right nhdsWithin_le_nhds).congr' ?_
      filter_upwards [hps_mem] with n hn
      dsimp only [q]
      exact (ite_eq_left hn).symm
    let F : ℕ → E → ℝ := fun n x ↦ ((u x) ^ (q n) - u x) / (q n - 1)
    let bound : E → ℝ := fun x ↦ ‖u x * Real.log (u x)‖ + M * u x
    have hbound_int : Integrable bound volume := hu_log.norm.add (hu_int.const_mul M)
    have hF_meas : ∀ n, AEStronglyMeasurable (F n) volume := fun n ↦
      (((hu_meas.pow_const (q n)).sub hu_meas).div_const (q n - 1)).aestronglyMeasurable
    have hlow_pt : ∀ n x, 0 < u x →
        u x * Real.log (u x) ≤ ((u x) ^ (q n) - u x) / (q n - 1) := fun n x hxpos ↦ by
      have hsub_pos : 0 < q n - 1 := sub_pos.mpr (hq_in n).1
      rw [le_div_iff₀ hsub_pos]
      have hexp := Real.add_one_le_exp ((q n - 1) * Real.log (u x))
      have hmul := mul_le_mul_of_nonneg_left hexp hxpos.le
      have hrpow : u x * Real.exp ((q n - 1) * Real.log (u x)) = (u x) ^ (q n) := by
        rw [Real.rpow_def_of_pos hxpos]
        calc u x * Real.exp ((q n - 1) * Real.log (u x))
            = Real.exp (Real.log (u x)) * Real.exp ((q n - 1) * Real.log (u x)) := by
                rw [Real.exp_log hxpos]
          _ = Real.exp (Real.log (u x) + (q n - 1) * Real.log (u x)) := (Real.exp_add _ _).symm
          _ = Real.exp (Real.log (u x) * q n) := by congr 1; ring
      linarith
    have hF_bound : ∀ n, ∀ᵐ x ∂volume, ‖F n x‖ ≤ bound x := fun n ↦
      Eventually.of_forall fun x ↦ by
        dsimp only [F, bound, Real.norm_eq_abs]
        have hq1 : 1 < q n := (hq_in n).1
        have hsub_pos : 0 < q n - 1 := sub_pos.mpr hq1
        rcases eq_or_lt_of_le (hu0 x) with hx0 | hxpos
        · simp [← hx0, (zero_lt_one.trans hq1).ne']
        · have hlow := hlow_pt n x hxpos
          have hupp : ((u x) ^ (q n) - u x) / (q n - 1) ≤ M * u x := by
            rw [div_le_iff₀ hsub_pos]
            set lam : ℝ := q n - 1
            have hlam0 : 0 ≤ lam := hsub_pos.le
            have hlam1 : 0 ≤ 1 - lam := by dsimp only [lam]; linarith [(hq_in n).2]
            have hgm := Real.geom_mean_le_arith_mean2_weighted hlam1 hlam0
              (hu0 x) (sq_nonneg (u x)) (by ring)
            have hlhs_gm : (u x) ^ (1 - lam) * ((u x) ^ 2) ^ lam = (u x) ^ (q n) := by
              rw [← Real.rpow_natCast (u x) 2, ← Real.rpow_mul (hu0 x), ← Real.rpow_add hxpos]
              congr 1; dsimp only [lam]; push_cast; ring
            rw [hlhs_gm] at hgm
            have hid : (1 - lam) * u x + lam * (u x) ^ 2 - u x = lam * (u x * u x - u x) := by
              ring
            have hle_M : u x * u x ≤ M * u x := mul_le_mul_of_nonneg_right (huM x) (hu0 x)
            have hmul_lam : lam * (u x * u x - u x) ≤ lam * (M * u x) :=
              mul_le_mul_of_nonneg_left (by linarith) hlam0
            linarith
          rw [abs_le]
          constructor
          · linarith [neg_abs_le (u x * Real.log (u x)), mul_nonneg hM0 (hu0 x)]
          · linarith [abs_nonneg (u x * Real.log (u x))]
    have hF_lim : ∀ᵐ x ∂volume, Tendsto (fun n ↦ F n x) atTop (𝓝 (u x * Real.log (u x))) :=
      Eventually.of_forall fun x ↦ by
        dsimp only [F]
        rcases eq_or_lt_of_le (hu0 x) with hx0 | hxpos
        · simp [← hx0, fun n ↦ (zero_lt_one.trans (hq_in n).1).ne']
        · have hdenom_lim : Tendsto (fun n ↦ 1 - (q n - 1) * Real.log (u x)) atTop (𝓝 1) := by
            have h0 : Tendsto (fun n ↦ (q n - 1) * Real.log (u x)) atTop (𝓝 0) := by
              simpa using (hq_tendsto.sub_const 1).mul_const (Real.log (u x))
            simpa using tendsto_const_nhds.sub h0
          have hdenom_pos : ∀ᶠ n in atTop, 0 < 1 - (q n - 1) * Real.log (u x) :=
            hdenom_lim.eventually (Ioi_mem_nhds zero_lt_one)
          have hupp_lim : Tendsto
              (fun n ↦ u x * Real.log (u x) / (1 - (q n - 1) * Real.log (u x)))
              atTop (𝓝 (u x * Real.log (u x))) := by
            have hdiv := Filter.Tendsto.div
              (tendsto_const_nhds (x := u x * Real.log (u x))) hdenom_lim one_ne_zero
            rwa [div_one] at hdiv
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp_lim
            (Eventually.of_forall fun n ↦ hlow_pt n x hxpos) ?_
          filter_upwards [hdenom_pos] with n hdp
          have hsub_pos : 0 < q n - 1 := sub_pos.mpr (hq_in n).1
          -- `1 - y ≤ exp (-y)` ⇒ `exp y ≤ (1 - y)⁻¹` ⇒ `exp y - 1 ≤ y / (1 - y)`
          set y : ℝ := (q n - 1) * Real.log (u x)
          have hy_le : Real.exp y - 1 ≤ y / (1 - y) := by
            have h1 := Real.add_one_le_exp (-y)
            have hexp_inv : Real.exp y ≤ (1 - y)⁻¹ := by
              rw [Real.exp_neg] at h1
              exact (le_inv_comm₀ (Real.exp_pos y) hdp).mpr (by linarith)
            have hdiv_id : (1 - y)⁻¹ - 1 = y / (1 - y) := by field_simp [hdp.ne']; ring
            linarith
          have hrpow : (u x) ^ (q n) - u x = u x * (Real.exp y - 1) := by
            rw [Real.rpow_def_of_pos hxpos]
            calc Real.exp (Real.log (u x) * q n) - u x
                = Real.exp (Real.log (u x) + y) - u x := by congr 2; dsimp only [y]; ring
              _ = u x * Real.exp y - u x := by rw [Real.exp_add, Real.exp_log hxpos]
              _ = u x * (Real.exp y - 1) := by ring
          rw [hrpow, div_le_iff₀ hsub_pos]
          have hmul := mul_le_mul_of_nonneg_left hy_le hxpos.le
          have hsimp : u x * (y / (1 - y)) =
              u x * Real.log (u x) / (1 - y) * (q n - 1) := by
            dsimp only [y]; field_simp [hdp.ne']
          linarith
    have hdct := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
    refine hdct.congr' ?_
    filter_upwards [hps_mem] with n hn
    have hqn : q n = ps n := ite_eq_left hn
    have hup_int : Integrable (fun x ↦ (u x) ^ (ps n)) volume := by
      refine ⟨(hu_meas.pow_const (ps n)).aestronglyMeasurable, ?_⟩
      refine HasFiniteIntegral.mono' (hu_int.const_mul (M ^ (ps n - 1))).hasFiniteIntegral
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hu0 x) _)]
      rcases eq_or_lt_of_le (hu0 x) with hx0 | hxpos
      · simp [← hx0, (zero_lt_one.trans hn.1).ne']
      · have h1 : (u x) ^ (ps n - 1) ≤ M ^ (ps n - 1) :=
          Real.rpow_le_rpow (hu0 x) (huM x) (sub_pos.mpr hn.1).le
        calc (u x) ^ (ps n) = (u x) ^ (ps n - 1) * u x := by
              rw [← Real.rpow_add_one hxpos.ne', sub_add_cancel]
          _ ≤ M ^ (ps n - 1) * u x := mul_le_mul_of_nonneg_right h1 (hu0 x)
    dsimp only [F, Function.comp_apply]
    rw [hqn, integral_div, integral_sub hup_int hu_int, hu_one]
  -- Squeeze `Real.log (z p) / (p - 1)` between `(z p)⁻¹ * ((z p - 1) / (p - 1))`
  -- and `(z p - 1) / (p - 1)`
  set z : ℝ → ℝ := fun p ↦ ∫ x, (u x) ^ p
  have hp_sub_zero : Tendsto (fun p : ℝ ↦ p - 1) (𝓝[>] 1) (𝓝 0) := by
    have hcont : Continuous fun p : ℝ ↦ p - 1 := continuous_id.sub continuous_const
    have h := hcont.tendsto 1
    rw [sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hz_tendsto : Tendsto z (𝓝[>] 1) (𝓝 1) := by
    have hprod := hp_sub_zero.mul hdiff_tendsto
    rw [zero_mul] at hprod
    have h1 := hprod.add (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with p hp
    have hne : p - 1 ≠ 0 := sub_ne_zero.mpr (mem_Ioi.mp hp).ne'
    dsimp only [z]
    field_simp [hne]; ring
  have hz_pos : ∀ᶠ p in 𝓝[>] (1 : ℝ), 0 < z p :=
    hz_tendsto.eventually (Ioi_mem_nhds zero_lt_one)
  have hlow_lim : Tendsto (fun p : ℝ ↦ (z p)⁻¹ * ((z p - 1) / (p - 1)))
      (𝓝[>] 1) (𝓝 (∫ x, u x * Real.log (u x))) := by
    simpa using (hz_tendsto.inv₀ one_ne_zero).mul hdiff_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hdiff_tendsto ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin, hz_pos] with p hp hzp
    have hsub_pos : 0 < p - 1 := sub_pos.mpr (mem_Ioi.mp hp)
    have h1 := Real.one_sub_inv_le_log_of_pos hzp
    have hdiv : 1 - (z p)⁻¹ = (z p)⁻¹ * (z p - 1) := by field_simp [hzp.ne']
    rw [hdiv] at h1
    have := div_le_div_of_nonneg_right h1 hsub_pos.le
    rwa [mul_div_assoc] at this
  · filter_upwards [eventually_mem_nhdsWithin, hz_pos] with p hp hzp
    have hsub_pos : 0 < p - 1 := sub_pos.mpr (mem_Ioi.mp hp)
    exact div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos hzp) hsub_pos.le

private lemma tendsto_one_sub_mul_nhdsGT_zero (s : ℝ) :
    Tendsto (fun ε : ℝ ↦ 1 - s * ε) (𝓝[>] 0) (𝓝 1) := by
  have hcont : Continuous fun ε : ℝ ↦ 1 - s * ε :=
    continuous_const.sub (continuous_const.mul continuous_id)
  simpa only [mul_zero, sub_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Squeeze limit $\lim_{\varepsilon \to 0^+} \frac{\log(1 - s\varepsilon)}{\varepsilon} = -s$. -/
private lemma tendsto_log_one_sub_mul_div (s : ℝ) :
    Tendsto (fun ε : ℝ ↦ Real.log (1 - s * ε) / ε) (𝓝[>] 0) (𝓝 (-s)) := by
  have h1_tendsto := tendsto_one_sub_mul_nhdsGT_zero s
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < 1 - s * ε :=
    h1_tendsto.eventually (Ioi_mem_nhds zero_lt_one)
  have hlow_lim : Tendsto (fun ε : ℝ ↦ -s / (1 - s * ε)) (𝓝[>] 0) (𝓝 (-s)) := by
    have hdiv := Filter.Tendsto.div (tendsto_const_nhds (x := -s)) h1_tendsto one_ne_zero
    rwa [div_one] at hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin, hpos] with ε hε h1pos
    have hε_pos : 0 < ε := mem_Ioi.mp hε
    have hlog := Real.one_sub_inv_le_log_of_pos h1pos
    have hsimp : 1 - (1 - s * ε)⁻¹ = -s * ε / (1 - s * ε) := by field_simp [h1pos.ne']; ring
    rw [hsimp] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hε_pos.le
    have hcancel : -s * ε / (1 - s * ε) / ε = -s / (1 - s * ε) := by
      field_simp [h1pos.ne', hε_pos.ne']
    rwa [hcancel] at hdiv
  · filter_upwards [eventually_mem_nhdsWithin, hpos] with ε hε h1pos
    have hε_pos : 0 < ε := mem_Ioi.mp hε
    have hlog := Real.log_le_sub_one_of_pos h1pos
    have hdiv := div_le_div_of_nonneg_right hlog hε_pos.le
    have hcancel : (1 - s * ε - 1) / ε = -s := by field_simp [hε_pos.ne']; ring
    rwa [hcancel] at hdiv

/-- Beckner constant limit as $\varepsilon \to 0^+$ along $(p(\varepsilon), q(\varepsilon),
r'(\varepsilon)) = ((1 - t\varepsilon)^{-1}, (1 - (1 - t)\varepsilon)^{-1}, \varepsilon^{-1})$ for
$t \in (0, 1)$:
$$\lim_{\varepsilon \to 0^+} -\frac{2}{\varepsilon}\bigl(\log C_{p(\varepsilon)} +
  \log C_{q(\varepsilon)} + \log C_{r'(\varepsilon)}\bigr) = -t \log t - (1 - t)\log(1 - t).$$ -/
private lemma tendsto_beckner_log_sum {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Tendsto (fun ε : ℝ ↦ -(2 / ε) *
      (Real.log (becknerYoungConst (1 / (1 - t * ε))) +
        Real.log (becknerYoungConst (1 / (1 - (1 - t) * ε))) +
        Real.log (becknerYoungConst (1 / ε))))
      (𝓝[>] 0) (𝓝 (-t * Real.log t - (1 - t) * Real.log (1 - t))) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hlog_beck : ∀ {c : ℝ}, 0 < c → c < 1 →
      Real.log (becknerYoungConst (1 / c)) =
        (1 / 2) * ((1 - c) * Real.log (1 - c) - c * Real.log c) := fun {c} hc0 hc1 ↦ by
    have h1c : 0 < 1 - c := sub_pos.mpr hc1
    rw [becknerYoungConst_one_div hc0 hc1,
      Real.log_sqrt (div_nonneg (Real.rpow_nonneg h1c.le _) (Real.rpow_nonneg hc0.le _)),
      Real.log_div (Real.rpow_pos_of_pos h1c _).ne' (Real.rpow_pos_of_pos hc0 _).ne',
      Real.log_rpow h1c, Real.log_rpow hc0]
    ring
  let R : ℝ → ℝ := fun ε ↦
    (1 - t * ε) * (Real.log (1 - t * ε) / ε) +
      (1 - (1 - t) * ε) * (Real.log (1 - (1 - t) * ε) / ε) -
      (1 - ε) * (Real.log (1 - 1 * ε) / ε)
  have hR_lim : Tendsto R (𝓝[>] 0) (𝓝 0) := by
    have h1 := (tendsto_one_sub_mul_nhdsGT_zero t).mul (tendsto_log_one_sub_mul_div t)
    have h2 := (tendsto_one_sub_mul_nhdsGT_zero (1 - t)).mul (tendsto_log_one_sub_mul_div (1 - t))
    have h3 := (tendsto_one_sub_mul_nhdsGT_zero 1).mul (tendsto_log_one_sub_mul_div 1)
    have hcomb := (h1.add h2).sub h3
    have hzero : 1 * (-t) + 1 * -(1 - t) - 1 * (-1) = (0 : ℝ) := by ring
    rw [hzero] at hcomb
    exact hcomb.congr fun ε ↦ by dsimp only [R]; ring
  have hmain_lim := tendsto_const_nhds (x := -t * Real.log t - (1 - t) * Real.log (1 - t)) |>.add
    hR_lim
  rw [add_zero] at hmain_lim
  refine hmain_lim.congr' ?_
  have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (1 / 2) :=
    eventually_mem_nhdsWithin.and
      (((continuous_id : Continuous fun ε : ℝ ↦ ε).tendsto 0
        |>.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds (by norm_num)))
  filter_upwards [hmem] with ε ⟨hε0, hε_half⟩
  have htε0 : 0 < t * ε := mul_pos ht0 hε0
  have htε1 : t * ε < 1 := by nlinarith
  have h1tε0 : 0 < (1 - t) * ε := mul_pos h1t hε0
  have h1tε1 : (1 - t) * ε < 1 := by nlinarith
  have hε1 : ε < 1 := by linarith
  rw [hlog_beck (sub_pos.mpr htε1) (by linarith),
    hlog_beck (sub_pos.mpr h1tε1) (by linarith),
    hlog_beck hε0 hε1]
  have hsub1 : 1 - (1 - t * ε) = t * ε := by ring
  have hsub2 : 1 - (1 - (1 - t) * ε) = (1 - t) * ε := by ring
  rw [hsub1, hsub2, Real.log_mul ht0.ne' hε0.ne', Real.log_mul h1t.ne' hε0.ne']
  dsimp only [R]
  rw [one_mul]
  field_simp [hε0.ne']
  ring

/-- **Bounded-density Shannon–Stam–Lieb EPI**: if $f, g : E \to \mathbb{R}$ are bounded
($0 \le f, g \le M$) measurable probability densities with $f \log f$ and $g \log g$ integrable,
then $N_1(f) + N_1(g) \le N_1(h)$ where
$h(z) = ((f_{\ge 0} \star_\ell g_{\ge 0})(z)).\mathrm{toReal}$. -/
private lemma varianceRenyiEntropyPower_one_add_le_bounded
    (hd : Module.finrank ℝ E ≠ 0) {M : ℝ} (hM1 : 1 ≤ M) {f g : E → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfM : ∀ x, f x ≤ M) (hgM : ∀ x, g x ≤ M)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    (hf_one : ∫ x, f x = 1) (hg_one : ∫ x, g x = 1)
    (hf_log : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    (hg_log : Integrable (fun x ↦ g x * Real.log (g x)) volume) :
    varianceRenyiEntropyPower 1 f + varianceRenyiEntropyPower 1 g ≤
      varianceRenyiEntropyPower 1
        (fun z ↦ (((fun x ↦ ENNReal.ofReal (f x)) ⋆ₗ[volume]
          fun y ↦ ENNReal.ofReal (g y)) z).toReal) := by
  have hd_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  set F₀ : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
  set G₀ : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (g y)
  have hF₀_meas : Measurable F₀ := hf_meas.ennreal_ofReal
  have hG₀_meas : Measurable G₀ := hg_meas.ennreal_ofReal
  set H : E → ℝ≥0∞ := F₀ ⋆ₗ[volume] G₀
  have hH_eq : ∀ z : E, H z = ∫⁻ y, F₀ y * G₀ (z - y) := fun z ↦ by
    dsimp only [H]; rw [lconvolution_def]; congr 1; ext y; rw [neg_add_eq_sub]
  have hH_meas : Measurable H := by
    have hm : Measurable fun z : E ↦ ∫⁻ y, F₀ y * G₀ (z - y) :=
      ((hF₀_meas.comp measurable_snd).mul
        (hG₀_meas.comp (measurable_fst.sub measurable_snd))).lintegral_prod_right'
    rwa [funext hH_eq]
  have hF₀_lint : ∫⁻ x, F₀ x = 1 := by
    dsimp only [F₀]
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf0), hf_one,
      ENNReal.ofReal_one]
  have hG₀_lint : ∫⁻ y, G₀ y = 1 := by
    dsimp only [G₀]
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg0), hg_one,
      ENNReal.ofReal_one]
  have hH_le_M : ∀ z : E, H z ≤ ENNReal.ofReal M := fun z ↦ by
    rw [hH_eq z]
    calc ∫⁻ y, F₀ y * G₀ (z - y)
        ≤ ∫⁻ y, F₀ y * ENNReal.ofReal M :=
          lintegral_mono fun y ↦ mul_le_mul_right (ENNReal.ofReal_le_ofReal (hgM (z - y))) _
      _ = (∫⁻ y, F₀ y) * ENNReal.ofReal M := lintegral_mul_const _ hF₀_meas
      _ = ENNReal.ofReal M := by rw [hF₀_lint, one_mul]
  set h : E → ℝ := fun z ↦ (H z).toReal
  have hh_meas : Measurable h := hH_meas.ennreal_toReal
  have hh0 : ∀ z, 0 ≤ h z := fun _ ↦ ENNReal.toReal_nonneg
  have hhM : ∀ z, h z ≤ M := fun z ↦ by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hH_le_M z)
    rwa [ENNReal.toReal_ofReal hM0] at this
  have hH_ofReal : ∀ z, ENNReal.ofReal (h z) = H z := fun z ↦
    ENNReal.ofReal_toReal (lt_of_le_of_lt (hH_le_M z) ENNReal.ofReal_lt_top).ne
  have hh_prob : IsProbabilityDensity h := by
    have hμ_prob : IsProbabilityMeasure (volume.withDensity F₀) := by
      refine ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hF₀_lint]⟩
    have hν_prob : IsProbabilityMeasure (volume.withDensity G₀) := by
      refine ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hG₀_lint]⟩
    have hconv_prob : IsProbabilityMeasure (volume.withDensity H) := by
      have hc : (volume.withDensity F₀) ∗ (volume.withDensity G₀) = volume.withDensity H :=
        conv_withDensity_eq_lconvolution hF₀_meas hG₀_meas
      rw [← hc]; infer_instance
    have hH_lint : ∫⁻ z, ENNReal.ofReal (h z) = 1 := by
      simp_rw [hH_ofReal]
      have hu : (volume.withDensity H) univ = 1 := measure_univ
      rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
    have hh_int : Integrable h volume := by
      refine ⟨hh_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hh0), hH_lint]
      exact ENNReal.one_lt_top
    refine ⟨hh0, hh_int, ?_⟩
    have hof := ofReal_integral_eq_lintegral_ofReal hh_int (Eventually.of_forall hh0)
    rw [hH_lint] at hof
    have := congrArg ENNReal.toReal hof
    simpa [ENNReal.toReal_ofReal (integral_nonneg hh0)] using this
  -- Evaluate `varianceRenyiEntropyPower 1 f` and `varianceRenyiEntropyPower 1 g` as positive reals
  set A : ℝ := Real.exp ((2 / (Module.finrank ℝ E : ℝ)) * shannonDiffEntropy f)
  set B : ℝ := Real.exp ((2 / (Module.finrank ℝ E : ℝ)) * shannonDiffEntropy g)
  have hA_pos : 0 < A := Real.exp_pos _
  have hB_pos : 0 < B := Real.exp_pos _
  have hNf_eq : varianceRenyiEntropyPower 1 f = ENNReal.ofReal A := by
    rw [varianceRenyiEntropyPower_def, ite_eq_right_iff.mpr fun hc ↦ absurd hc hd,
      extendedDiffRenyiEntropy_one_of_integrable (Eventually.of_forall hf0) hf_meas.aemeasurable
        hf_log, ← EReal.coe_mul, EReal.exp_coe]
  have hNg_eq : varianceRenyiEntropyPower 1 g = ENNReal.ofReal B := by
    rw [varianceRenyiEntropyPower_def, ite_eq_right_iff.mpr fun hc ↦ absurd hc hd,
      extendedDiffRenyiEntropy_one_of_integrable (Eventually.of_forall hg0) hg_meas.aemeasurable
        hg_log, ← EReal.coe_mul, EReal.exp_coe]
  rw [hNf_eq, hNg_eq, ← ENNReal.ofReal_add hA_pos.le hB_pos.le]
  set t : ℝ := A / (A + B)
  have ht0 : 0 < t := div_pos hA_pos (add_pos hA_pos hB_pos)
  have ht1 : t < 1 := (div_lt_one (add_pos hA_pos hB_pos)).mpr (by linarith)
  have h1t0 : 0 < 1 - t := sub_pos.mpr ht1
  -- Auxiliary: integrable bounded power `u^s` for `s > 1`
  have hpow_int : ∀ {u : E → ℝ}, Measurable u → (∀ x, 0 ≤ u x) → (∀ x, u x ≤ M) →
      Integrable u volume → ∀ {s : ℝ}, 1 < s → Integrable (fun x ↦ (u x) ^ s) volume :=
      fun {u} hum hu_nn hu_M hu_i {s} hs1 ↦ by
    refine ⟨(hum.pow_const s).aestronglyMeasurable, ?_⟩
    refine HasFiniteIntegral.mono' (hu_i.const_mul (M ^ (s - 1))).hasFiniteIntegral
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hu_nn x) _)]
    rcases eq_or_lt_of_le (hu_nn x) with hx0 | hxpos
    · simp [← hx0, (zero_lt_one.trans hs1).ne']
    · calc (u x) ^ s = (u x) ^ (s - 1) * u x := by
            rw [← Real.rpow_add_one hxpos.ne', sub_add_cancel]
        _ ≤ M ^ (s - 1) * u x :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (hu_nn x) (hu_M x) (sub_pos.mpr hs1).le) (hu_nn x)
  -- Define the `ε`-indexed lower bound in `ℝ`
  let Φ : ℝ → ℝ := fun ε ↦
    -(2 / ε) * (Real.log (becknerYoungConst (1 / (1 - t * ε))) +
        Real.log (becknerYoungConst (1 / (1 - (1 - t) * ε))) +
        Real.log (becknerYoungConst (1 / ε))) -
      t * (2 / (Module.finrank ℝ E : ℝ)) *
        (Real.log (∫ x, (f x) ^ (1 / (1 - t * ε))) / (1 / (1 - t * ε) - 1)) -
      (1 - t) * (2 / (Module.finrank ℝ E : ℝ)) *
        (Real.log (∫ y, (g y) ^ (1 / (1 - (1 - t) * ε))) / (1 / (1 - (1 - t) * ε) - 1))
  -- Pointwise bound: for every `ε ∈ (0, 1 / 2)`,
  -- `ENNReal.ofReal (Real.exp (Φ ε)) ≤ varianceRenyiEntropyPower 1 h`
  have hΦ_le : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2),
      ENNReal.ofReal (Real.exp (Φ ε)) ≤ varianceRenyiEntropyPower 1 h := by
    rintro ε ⟨hε0, hε_half⟩
    have htε_lt1 : t * ε < 1 := by nlinarith
    have h1tε_lt1 : (1 - t) * ε < 1 := by nlinarith
    have hε_lt1 : ε < 1 := by linarith
    set p : ℝ := 1 / (1 - t * ε)
    set q : ℝ := 1 / (1 - (1 - t) * ε)
    set r : ℝ := 1 / (1 - ε)
    set r' : ℝ := 1 / ε
    have hp1 : 1 < p := (one_lt_div (sub_pos.mpr htε_lt1)).mpr (by nlinarith)
    have hq1 : 1 < q := (one_lt_div (sub_pos.mpr h1tε_lt1)).mpr (by nlinarith)
    have hr1 : 1 < r := (one_lt_div (sub_pos.mpr hε_lt1)).mpr (by linarith)
    have hrr' : r.HolderConjugate r' := Real.holderConjugate_iff.mpr ⟨hr1, by
      dsimp only [r, r']
      field_simp [(sub_pos.mpr hε_lt1).ne', hε0.ne']
      ring⟩
    have hpqr : 1 / p + 1 / q = 1 + 1 / r := by
      dsimp only [p, q, r]
      rw [one_div_one_div, one_div_one_div, one_div_one_div]
      ring
    have hyoung := lintegral_rpow_conv_le_becknerYoungConst_of_isAddHaarMeasure (μ := volume)
      hp1 hq1 hr1 hrr' hpqr hF₀_meas hG₀_meas
    simp_rw [← hH_eq] at hyoung
    have hfp_int := hpow_int hf_meas hf0 hfM hf_int hp1
    have hgq_int := hpow_int hg_meas hg0 hgM hg_int hq1
    have hhr_int := hpow_int hh_meas hh0 hhM hh_prob.integrable hr1
    have hfp_pos : 0 < ∫ x, (f x) ^ p :=
      integral_rpow_pos_of_prob hf0 hf_one hfp_int
    have hgq_pos : 0 < ∫ y, (g y) ^ q :=
      integral_rpow_pos_of_prob hg0 hg_one hgq_int
    have hhr_pos : 0 < ∫ z, (h z) ^ r :=
      integral_rpow_pos_of_prob hh0 hh_prob.integral_eq_one hhr_int
    have hlint_conv : ∀ {u : E → ℝ} {s : ℝ}, (∀ x, 0 ≤ u x) → 0 < s →
        Integrable (fun x ↦ (u x) ^ s) volume →
        (∫⁻ x, ENNReal.ofReal (u x) ^ s) = ENNReal.ofReal (∫ x, (u x) ^ s) :=
        fun {u s} hu_nn hs0 hus_i ↦ by
      have hfun : (fun x ↦ ENNReal.ofReal (u x) ^ s) = fun x ↦ ENNReal.ofReal ((u x) ^ s) :=
        funext fun x ↦ ENNReal.ofReal_rpow_of_nonneg (hu_nn x) hs0.le
      rw [hfun, ← ofReal_integral_eq_lintegral_ofReal hus_i
        (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hu_nn x) s)]
    have hH_lint_r : (∫⁻ z, H z ^ r) = ENNReal.ofReal (∫ z, (h z) ^ r) := by
      simp_rw [← hH_ofReal]
      exact hlint_conv hh0 (zero_lt_one.trans hr1) hhr_int
    rw [hH_lint_r, hlint_conv hf0 (zero_lt_one.trans hp1) hfp_int,
      hlint_conv hg0 (zero_lt_one.trans hq1) hgq_int] at hyoung
    set C : ℝ := becknerYoungConst p * becknerYoungConst q * becknerYoungConst r'
    have hCp : 0 < becknerYoungConst p := becknerYoungConst_pos hp1
    have hCq : 0 < becknerYoungConst q := becknerYoungConst_pos hq1
    have hCr' : 0 < becknerYoungConst r' := becknerYoungConst_pos hrr'.symm.lt
    have hC_pos : 0 < C := mul_pos (mul_pos hCp hCq) hCr'
    rw [ENNReal.ofReal_rpow_of_pos hhr_pos, ENNReal.ofReal_rpow_of_pos hfp_pos,
      ENNReal.ofReal_rpow_of_pos hgq_pos,
      ← ENNReal.ofReal_mul (pow_nonneg hC_pos.le _),
      ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hC_pos.le _)
        (Real.rpow_nonneg hfp_pos.le _))] at hyoung
    have hyoung_real : (∫ z, (h z) ^ r) ^ (1 / r) ≤
        C ^ Module.finrank ℝ E * (∫ x, (f x) ^ p) ^ (1 / p) * (∫ y, (g y) ^ q) ^ (1 / q) :=
      (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (mul_nonneg (pow_nonneg hC_pos.le _) (Real.rpow_nonneg hfp_pos.le _))
          (Real.rpow_nonneg hgq_pos.le _))).mp hyoung
    have hlog_young := Real.log_le_log (Real.rpow_pos_of_pos hhr_pos _) hyoung_real
    rw [Real.log_rpow hhr_pos,
      Real.log_mul (mul_pos (pow_pos hC_pos _) (Real.rpow_pos_of_pos hfp_pos _)).ne'
        (Real.rpow_pos_of_pos hgq_pos _).ne',
      Real.log_mul (pow_pos hC_pos _).ne' (Real.rpow_pos_of_pos hfp_pos _).ne',
      Real.log_pow, Real.log_rpow hfp_pos, Real.log_rpow hgq_pos,
      Real.log_mul (mul_pos hCp hCq).ne' hCr'.ne', Real.log_mul hCp.ne' hCq.ne'] at hlog_young
    -- Multiply `hlog_young` by `-2 / (d * ε) < 0`
    have hmult_neg : -2 / ((Module.finrank ℝ E : ℝ) * ε) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_nonneg hd_pos.le hε0.le)
    have hscaled := mul_le_mul_of_nonpos_left hlog_young hmult_neg
    have hlhs_alg : -2 / ((Module.finrank ℝ E : ℝ) * ε) * ((1 / r) * Real.log (∫ z, (h z) ^ r)) =
        (2 / (Module.finrank ℝ E : ℝ)) * ((1 - r)⁻¹ * Real.log (∫ z, (h z) ^ r)) := by
      have hr_sub : 1 - r = -ε / (1 - ε) := by
        dsimp only [r]; field_simp [(sub_pos.mpr hε_lt1).ne']; ring
      have h1r : 1 / r = 1 - ε := by dsimp only [r]; rw [one_div_one_div]
      rw [hr_sub, h1r]
      field_simp [hd_pos.ne', hε0.ne', (sub_pos.mpr hε_lt1).ne']
    have hrhs_alg : -2 / ((Module.finrank ℝ E : ℝ) * ε) *
          ((Module.finrank ℝ E : ℝ) *
              (Real.log (becknerYoungConst p) + Real.log (becknerYoungConst q) +
                Real.log (becknerYoungConst r')) +
            1 / p * Real.log (∫ x, (f x) ^ p) + 1 / q * Real.log (∫ y, (g y) ^ q)) = Φ ε := by
      have hp_sub : p - 1 = t * ε / (1 - t * ε) := by
        dsimp only [p]; field_simp [(sub_pos.mpr htε_lt1).ne']; ring
      have hq_sub : q - 1 = (1 - t) * ε / (1 - (1 - t) * ε) := by
        dsimp only [q]; field_simp [(sub_pos.mpr h1tε_lt1).ne']; ring
      have h1p : 1 / p = 1 - t * ε := by dsimp only [p]; rw [one_div_one_div]
      have h1q : 1 / q = 1 - (1 - t) * ε := by dsimp only [q]; rw [one_div_one_div]
      dsimp only [Φ]
      change -2 / ((Module.finrank ℝ E : ℝ) * ε) *
            ((Module.finrank ℝ E : ℝ) *
                (Real.log (becknerYoungConst p) + Real.log (becknerYoungConst q) +
                  Real.log (becknerYoungConst r')) +
              1 / p * Real.log (∫ x, (f x) ^ p) + 1 / q * Real.log (∫ y, (g y) ^ q)) =
          -(2 / ε) * (Real.log (becknerYoungConst p) + Real.log (becknerYoungConst q) +
              Real.log (becknerYoungConst r')) -
            t * (2 / (Module.finrank ℝ E : ℝ)) * (Real.log (∫ x, (f x) ^ p) / (p - 1)) -
            (1 - t) * (2 / (Module.finrank ℝ E : ℝ)) * (Real.log (∫ y, (g y) ^ q) / (q - 1))
      rw [hp_sub, hq_sub, h1p, h1q]
      field_simp [hd_pos.ne', hε0.ne', ht0.ne', h1t0.ne',
        (sub_pos.mpr htε_lt1).ne', (sub_pos.mpr h1tε_lt1).ne']
      ring
    rw [hlhs_alg, hrhs_alg] at hscaled
    have hexp_le : ENNReal.ofReal (Real.exp (Φ ε)) ≤
        ENNReal.ofReal (Real.exp
          ((2 / (Module.finrank ℝ E : ℝ)) * ((1 - r)⁻¹ * Real.log (∫ z, (h z) ^ r)))) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hscaled)
    have hNr_eq : varianceRenyiEntropyPower (ENNReal.ofReal r) h =
        ENNReal.ofReal (Real.exp
          ((2 / (Module.finrank ℝ E : ℝ)) * ((1 - r)⁻¹ * Real.log (∫ z, (h z) ^ r)))) := by
      rw [varianceRenyiEntropyPower_def, ite_eq_right_iff.mpr fun hc ↦ absurd hc hd,
        extendedDiffRenyiEntropy_ofReal_eq_renyiDiffEntropy (zero_lt_one.trans hr1) hr1.ne' hh0
          hhr_int hhr_pos,
        renyiDiffEntropy_of_ne_one hr1.ne', ← EReal.coe_mul, EReal.exp_coe]
    have h1_le_r : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hr1.le
    exact hexp_le.trans (hNr_eq ▸ varianceRenyiEntropyPower_le_one_of_one_le h1_le_r hh_prob)
  -- Pass to the limit `ε → 0⁺`
  have hp_map : ∀ {s : ℝ}, 0 < s → s < 1 →
      Tendsto (fun ε : ℝ ↦ 1 / (1 - s * ε)) (𝓝[>] 0) (𝓝[>] 1) := fun {s} hs0 _ ↦ by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [one_div, inv_one] using (tendsto_one_sub_mul_nhdsGT_zero s).inv₀ one_ne_zero
    · have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (1 / s) :=
        eventually_mem_nhdsWithin.and
          ((continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds).eventually
            (Iio_mem_nhds (div_pos zero_lt_one hs0)))
      filter_upwards [hmem] with ε ⟨hε0, hεs⟩
      have hsε1 : s * ε < 1 := (lt_div_iff₀' hs0).mp hεs
      exact (one_lt_div (sub_pos.mpr hsε1)).mpr (by linarith [mul_pos hs0 hε0])
  have hf_lim := (tendsto_log_integral_rpow_div_sub_one hM1 hf_meas hf0 hfM hf_int hf_one
    hf_log).comp (hp_map ht0 ht1)
  have hg_lim := (tendsto_log_integral_rpow_div_sub_one hM1 hg_meas hg0 hgM hg_int hg_one
    hg_log).comp (hp_map h1t0 (by linarith))
  have hΦ_lim : Tendsto Φ (𝓝[>] 0) (𝓝 (Real.log (A + B))) := by
    have hcomb := ((tendsto_beckner_log_sum ht0 ht1).sub
      (hf_lim.const_mul (t * (2 / (Module.finrank ℝ E : ℝ))))).sub
      (hg_lim.const_mul ((1 - t) * (2 / (Module.finrank ℝ E : ℝ))))
    have htarget : -t * Real.log t - (1 - t) * Real.log (1 - t) -
          t * (2 / (Module.finrank ℝ E : ℝ)) * (∫ x, f x * Real.log (f x)) -
          (1 - t) * (2 / (Module.finrank ℝ E : ℝ)) * (∫ y, g y * Real.log (g y)) =
        Real.log (A + B) := by
      have h1t_eq : 1 - t = B / (A + B) := by
        dsimp only [t]; field_simp [(add_pos hA_pos hB_pos).ne']; ring
      have hlog_t : Real.log t = Real.log A - Real.log (A + B) :=
        Real.log_div hA_pos.ne' (add_pos hA_pos hB_pos).ne'
      have hlog_1t : Real.log (1 - t) = Real.log B - Real.log (A + B) := by
        rw [h1t_eq, Real.log_div hB_pos.ne' (add_pos hA_pos hB_pos).ne']
      have hlog_A : Real.log A = -(2 / (Module.finrank ℝ E : ℝ)) * ∫ x, f x * Real.log (f x) := by
        dsimp only [A]; rw [Real.log_exp, shannonDiffEntropy_def]; ring
      have hlog_B : Real.log B = -(2 / (Module.finrank ℝ E : ℝ)) * ∫ y, g y * Real.log (g y) := by
        dsimp only [B]; rw [Real.log_exp, shannonDiffEntropy_def]; ring
      rw [hlog_t, hlog_1t, hlog_A, hlog_B]
      ring
    rw [htarget] at hcomb
    exact hcomb.congr fun ε ↦ by dsimp only [Φ, Function.comp_apply]
  have hexp_lim : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (Real.exp (Φ ε)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (A + B))) := by
    have h1 := (Real.continuous_exp.tendsto (Real.log (A + B))).comp hΦ_lim
    rw [Real.exp_log (add_pos hA_pos hB_pos)] at h1
    exact (ENNReal.continuous_ofReal.tendsto (A + B)).comp h1
  have hFilterNeBot : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  refine le_of_tendsto hexp_lim ?_
  have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (1 / 2) :=
    eventually_mem_nhdsWithin.and
      (((continuous_id : Continuous fun ε : ℝ ↦ ε).tendsto 0
        |>.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds (by norm_num)))
  exact hmem.mono hΦ_le

/-- **Multivariate Shannon–Stam–Lieb entropy power inequality**: for all Borel probability measures
$\mu, \nu$ on a finite-dimensional real inner product space $E$,
$$N_1(\mu) + N_1(\nu) \le N_1(\mu \mathbin{\ast} \nu).$$ -/
theorem diffRenyiEntropyPowerMeasure_one_add_le_conv (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    diffRenyiEntropyPowerMeasure 1 μ + diffRenyiEntropyPowerMeasure 1 ν ≤
      diffRenyiEntropyPowerMeasure 1 (μ ∗ ν) := by
  by_cases hd : Module.finrank ℝ E = 0
  · simp [diffRenyiEntropyPowerMeasure_def, hd]
  have hd_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hc_pos : (0 : ℝ) < 2 / (Module.finrank ℝ E : ℝ) := div_pos two_pos hd_pos
  by_cases hconv_top : diffRenyiEntropyPowerMeasure 1 (μ ∗ ν) = ⊤
  · rw [hconv_top]; exact le_top
  by_cases hμ0 : diffRenyiEntropyPowerMeasure 1 μ = 0
  · rw [hμ0, zero_add]
    exact diffRenyiEntropyPowerMeasure_le_conv_left (Or.inr le_rfl) μ ν
  by_cases hν0 : diffRenyiEntropyPowerMeasure 1 ν = 0
  · rw [hν0, add_zero]
    exact diffRenyiEntropyPowerMeasure_le_conv_right (Or.inr le_rfl) μ ν
  -- Now `0 < N_1(μ), N_1(ν)` and `N_1(μ ∗ ν) < ⊤`
  have hac_μ : μ ≪ volume := by
    by_contra hnac; exact hμ0 (diffRenyiEntropyPowerMeasure_of_not_ac 1 hnac)
  have hac_ν : ν ≪ volume := by
    by_contra hnac; exact hν0 (diffRenyiEntropyPowerMeasure_of_not_ac 1 hnac)
  have hac_conv : μ ∗ ν ≪ volume := Measure.conv_absolutelyContinuous hac_ν
  have hμ_top : diffRenyiEntropyPowerMeasure 1 μ ≠ ⊤ :=
    ne_top_of_le_ne_top hconv_top (diffRenyiEntropyPowerMeasure_le_conv_right (Or.inr le_rfl) μ ν)
  have hν_top : diffRenyiEntropyPowerMeasure 1 ν ≠ ⊤ :=
    ne_top_of_le_ne_top hconv_top (diffRenyiEntropyPowerMeasure_le_conv_left (Or.inr le_rfl) μ ν)
  have hconv_0 : diffRenyiEntropyPowerMeasure 1 (μ ∗ ν) ≠ 0 :=
    pos_iff_ne_zero.mp ((pos_iff_ne_zero.mpr hμ0).trans_le
      (diffRenyiEntropyPowerMeasure_le_conv_right (Or.inr le_rfl) μ ν))
  -- Helper extracting `Integrable (ρ_real * log ρ_real)` from `N_1(ρ) ≠ 0` and `N_1(ρ) ≠ ⊤`
  have hfiniteness : ∀ {ρ : Measure E}, [IsProbabilityMeasure ρ] → (hρ_ac : ρ ≪ volume) →
      diffRenyiEntropyPowerMeasure 1 ρ ≠ 0 → diffRenyiEntropyPowerMeasure 1 ρ ≠ ⊤ →
      Integrable (fun x ↦ (ρ.rnDeriv volume x).toReal * Real.log (ρ.rnDeriv volume x).toReal)
        volume := fun {ρ} _ hρ_ac hne0 hnetop ↦ by
    rw [diffRenyiEntropyPowerMeasure_def, ite_eq_right_iff.mpr fun hc ↦ absurd hc hd,
      diffRenyiEntropyMeasure_of_ac 1 hρ_ac] at hne0 hnetop
    simp only [one_ne_zero, ↓reduceIte] at hne0 hnetop
    refine (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hρ_ac).mpr ⟨?_, ?_⟩
    · intro hbt
      rw [hbt, EReal.neg_top, EReal.coe_mul_bot_of_pos hc_pos, EReal.exp_bot] at hne0
      exact hne0 rfl
    · intro hbb
      rw [hbb, EReal.neg_bot, EReal.coe_mul_top_of_pos hc_pos, EReal.exp_top] at hnetop
      exact hnetop rfl
  have hf_log := hfiniteness hac_μ hμ0 hμ_top
  have hg_log := hfiniteness hac_ν hν0 hν_top
  have hh_rn_log := hfiniteness hac_conv hconv_0 hconv_top
  -- Concrete real probability densities `f, g, h`
  set f : E → ℝ := fun x ↦ (μ.rnDeriv volume x).toReal
  set g : E → ℝ := fun y ↦ (ν.rnDeriv volume y).toReal
  have hf_meas : Measurable f := (Measure.measurable_rnDeriv μ volume).ennreal_toReal
  have hg_meas : Measurable g := (Measure.measurable_rnDeriv ν volume).ennreal_toReal
  have hf0 : ∀ x, 0 ≤ f x := fun _ ↦ ENNReal.toReal_nonneg
  have hg0 : ∀ y, 0 ≤ g y := fun _ ↦ ENNReal.toReal_nonneg
  have hprob_dens : ∀ {ρ : Measure E}, [IsProbabilityMeasure ρ] → ρ ≪ volume →
      Integrable (fun x ↦ (ρ.rnDeriv volume x).toReal) volume ∧
        ∫ x, (ρ.rnDeriv volume x).toReal = 1 := fun {ρ} _ hρ_ac ↦ by
    have hlt : ∀ᵐ x ∂volume, ρ.rnDeriv volume x < ⊤ := Measure.rnDeriv_lt_top ρ volume
    have hae : (fun x ↦ ENNReal.ofReal (ρ.rnDeriv volume x).toReal) =ᵐ[volume] ρ.rnDeriv volume :=
      hlt.mono fun x hx ↦ ENNReal.ofReal_toReal hx.ne
    have hlint : ∫⁻ x, ENNReal.ofReal (ρ.rnDeriv volume x).toReal = 1 := by
      rw [lintegral_congr_ae hae, Measure.lintegral_rnDeriv hρ_ac, measure_univ]
    have hint : Integrable (fun x ↦ (ρ.rnDeriv volume x).toReal) volume := by
      refine ⟨(Measure.measurable_rnDeriv ρ volume).ennreal_toReal.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg), hlint]
      exact ENNReal.one_lt_top
    refine ⟨hint, ?_⟩
    have hof := ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    rw [hlint] at hof
    have := congrArg ENNReal.toReal hof
    simpa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)] using this
  obtain ⟨hf_int, hf_one⟩ := hprob_dens hac_μ
  obtain ⟨hg_int, hg_one⟩ := hprob_dens hac_ν
  set F₀ : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
  set G₀ : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (g y)
  have hF₀_ae : F₀ =ᵐ[volume] μ.rnDeriv volume :=
    (Measure.rnDeriv_lt_top μ volume).mono fun x hx ↦ ENNReal.ofReal_toReal hx.ne
  have hG₀_ae : G₀ =ᵐ[volume] ν.rnDeriv volume :=
    (Measure.rnDeriv_lt_top ν volume).mono fun y hy ↦ ENNReal.ofReal_toReal hy.ne
  have hconv_wd : μ ∗ ν = volume.withDensity (F₀ ⋆ₗ[volume] G₀) := by
    have hμ_wd : volume.withDensity F₀ = μ := by
      rw [withDensity_congr_ae hF₀_ae, Measure.withDensity_rnDeriv_eq μ volume hac_μ]
    have hν_wd : volume.withDensity G₀ = ν := by
      rw [withDensity_congr_ae hG₀_ae, Measure.withDensity_rnDeriv_eq ν volume hac_ν]
    rw [← hμ_wd, ← hν_wd]
    exact conv_withDensity_eq_lconvolution hf_meas.ennreal_ofReal hg_meas.ennreal_ofReal
  set H : E → ℝ≥0∞ := F₀ ⋆ₗ[volume] G₀
  have hH_meas : Measurable H := by
    have hm : Measurable fun z : E ↦ ∫⁻ y, F₀ y * G₀ (z - y) :=
      ((hf_meas.ennreal_ofReal.comp measurable_snd).mul
        (hg_meas.ennreal_ofReal.comp (measurable_fst.sub measurable_snd))).lintegral_prod_right'
    have hfun : H = fun z : E ↦ ∫⁻ y, F₀ y * G₀ (z - y) := by
      ext z; dsimp only [H]; rw [lconvolution_def]; congr 1; ext y; rw [neg_add_eq_sub]
    rwa [hfun]
  have hH_lint : ∫⁻ z, H z = 1 := by
    have hu : (volume.withDensity H) univ = 1 := by rw [← hconv_wd]; exact measure_univ
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
  have hH_lt_top : ∀ᵐ z ∂volume, H z < ⊤ :=
    ae_lt_top hH_meas (by rw [hH_lint]; exact ENNReal.one_ne_top)
  set h : E → ℝ := fun z ↦ (H z).toReal
  have hh_meas : Measurable h := hH_meas.ennreal_toReal
  have hh0 : ∀ z, 0 ≤ h z := fun _ ↦ ENNReal.toReal_nonneg
  have hrn_conv_ae : (μ ∗ ν).rnDeriv volume =ᵐ[volume] H := by
    rw [hconv_wd]; exact Measure.rnDeriv_withDensity volume hH_meas
  have hh_ae : (fun z ↦ ((μ ∗ ν).rnDeriv volume z).toReal) =ᵐ[volume] h :=
    hrn_conv_ae.mono fun z hz ↦ congrArg ENNReal.toReal hz
  have hh_int : Integrable h volume := (hprob_dens hac_conv).1.congr hh_ae
  have hh_log : Integrable (fun z ↦ h z * Real.log (h z)) volume :=
    hh_rn_log.congr (hh_ae.mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz])
  -- Rewrite `N_1(μ), N_1(ν), N_1(μ ∗ ν)` to `varianceRenyiEntropyPower 1 f, g, h`
  rw [diffRenyiEntropyPowerMeasure_eq_varianceRenyiEntropyPower_rnDeriv 1 hac_μ,
    diffRenyiEntropyPowerMeasure_eq_varianceRenyiEntropyPower_rnDeriv 1 hac_ν,
    diffRenyiEntropyPowerMeasure_eq_varianceRenyiEntropyPower_rnDeriv 1 hac_conv,
    varianceRenyiEntropyPower_congr_ae 1 hh_ae]
  -- Truncate `f, g` at height `k + 1`
  let f_tr : ℕ → E → ℝ := fun k x ↦ min (f x) ((k : ℝ) + 1)
  let g_tr : ℕ → E → ℝ := fun k y ↦ min (g y) ((k : ℝ) + 1)
  let Z : ℕ → ℝ := fun k ↦ ∫ x, f_tr k x
  let W : ℕ → ℝ := fun k ↦ ∫ y, g_tr k y
  have htr_tendsto : ∀ {u : E → ℝ}, Measurable u → (∀ x, 0 ≤ u x) → Integrable u volume →
      Tendsto (fun k : ℕ ↦ ∫ x, min (u x) ((k : ℝ) + 1)) atTop (𝓝 (∫ x, u x)) :=
      fun {u} hum hu_nn hu_i ↦ by
    refine tendsto_integral_of_dominated_convergence u
      (fun k ↦ (hum.min measurable_const).aestronglyMeasurable) hu_i
      (fun k ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (le_min (hu_nn x) (by positivity))]
      exact min_le_left _ _
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨K₀, hK₀⟩ := exists_nat_ge (u x)
      filter_upwards [eventually_ge_atTop K₀] with k hk
      have hle : u x ≤ (k : ℝ) + 1 := by linarith [hK₀, (Nat.cast_le.mpr hk : (K₀ : ℝ) ≤ k)]
      exact (min_eq_left hle).symm
  have hZ_lim : Tendsto Z atTop (𝓝 1) := hf_one ▸ htr_tendsto hf_meas hf0 hf_int
  have hW_lim : Tendsto W atTop (𝓝 1) := hg_one ▸ htr_tendsto hg_meas hg0 hg_int
  have hZW_half : ∀ᶠ k in atTop, (1 / 2 : ℝ) < Z k ∧ (1 / 2 : ℝ) < W k :=
    (hZ_lim.eventually (Ioi_mem_nhds (by norm_num))).and
      (hW_lim.eventually (Ioi_mem_nhds (by norm_num)))
  let fk : ℕ → E → ℝ := fun k x ↦ (Z k)⁻¹ * f_tr k x
  let gk : ℕ → E → ℝ := fun k y ↦ (W k)⁻¹ * g_tr k y
  let H_tr : ℕ → E → ℝ≥0∞ := fun k ↦
    (fun x ↦ ENNReal.ofReal (f_tr k x)) ⋆ₗ[volume] fun y ↦ ENNReal.ofReal (g_tr k y)
  let hk : ℕ → E → ℝ := fun k z ↦
    (((fun x ↦ ENNReal.ofReal (fk k x)) ⋆ₗ[volume] fun y ↦ ENNReal.ofReal (gk k y)) z).toReal
  -- Majorant DCT lemma for `uk k * log (uk k) → u * log u` when `0 ≤ uk k ≤ C * u` eventually
  have hlog_dct : ∀ {u : E → ℝ} {uk : ℕ → E → ℝ} {C : ℝ},
      0 < C → Measurable u → (∀ x, 0 ≤ u x) → Integrable u volume →
      Integrable (fun x ↦ u x * Real.log (u x)) volume →
      (∀ k, Measurable (uk k)) →
      (∀ᶠ k in atTop, ∀ᵐ x ∂volume, 0 ≤ uk k x ∧ uk k x ≤ C * u x) →
      (∀ᵐ x ∂volume, Tendsto (fun k ↦ uk k x) atTop (𝓝 (u x))) →
      Tendsto (fun k ↦ varianceRenyiEntropyPower 1 (uk k)) atTop
        (𝓝 (varianceRenyiEntropyPower 1 u)) :=
      fun {u uk C} hC_pos hum hu_nn hu_i hu_l huk_m hdom hpt_lim ↦ by
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hdom
    let vk : ℕ → E → ℝ := fun k ↦ if K₀ ≤ k then uk k else u
    have hvk_meas : ∀ k, Measurable (vk k) := fun k ↦ by
      dsimp only [vk]; split_ifs; exacts [huk_m k, hum]
    have hCu_log : Integrable (fun x ↦ C * u x * Real.log (C * u x)) volume := by
      have hfun : (fun x ↦ C * u x * Real.log (C * u x)) =
          fun x ↦ C * (u x * Real.log (u x)) + (C * Real.log C) * u x := by
        ext x
        rcases eq_or_lt_of_le (hu_nn x) with hx0 | hxpos
        · simp [← hx0]
        · rw [Real.log_mul hC_pos.ne' hxpos.ne']; ring
      rw [hfun]
      exact (hu_l.const_mul C).add (hu_i.const_mul _)
    set C' : ℝ := max C 1
    have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hC'u_log : Integrable (fun x ↦ C' * u x * Real.log (C' * u x)) volume := by
      have hfun : (fun x ↦ C' * u x * Real.log (C' * u x)) =
          fun x ↦ C' * (u x * Real.log (u x)) + (C' * Real.log C') * u x := by
        ext x
        rcases eq_or_lt_of_le (hu_nn x) with hx0 | hxpos
        · simp [← hx0]
        · rw [Real.log_mul hC'_pos.ne' hxpos.ne']; ring
      rw [hfun]
      exact (hu_l.const_mul C').add (hu_i.const_mul _)
    let maj : E → ℝ := fun x ↦ ‖C' * u x * Real.log (C' * u x)‖ + C' * u x
    have hmaj_int : Integrable maj volume := hC'u_log.norm.add (hu_i.const_mul C')
    have hvk_dom : ∀ k, ∀ᵐ x ∂volume, ‖vk k x * Real.log (vk k x)‖ ≤ maj x := fun k ↦ by
      dsimp only [vk, maj, Real.norm_eq_abs]
      split_ifs with hk
      · refine (hK₀ k hk).mono fun x ⟨hx0, hxu⟩ ↦ ?_
        have hxC' : uk k x ≤ C' * u x :=
          hxu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hu_nn x))
        exact abs_mul_log_le_of_le hx0 hxC'
      · refine Eventually.of_forall fun x ↦ ?_
        have hxC' : u x ≤ C' * u x := by
          simpa using mul_le_mul_of_nonneg_right (le_max_right C 1) (hu_nn x)
        exact abs_mul_log_le_of_le (hu_nn x) hxC'
    have hvk_lim : ∀ᵐ x ∂volume,
        Tendsto (fun k ↦ vk k x * Real.log (vk k x)) atTop (𝓝 (u x * Real.log (u x))) :=
      hpt_lim.mono fun x hx ↦ by
        have hvx : Tendsto (fun k ↦ vk k x) atTop (𝓝 (u x)) :=
          hx.congr' (by filter_upwards [eventually_ge_atTop K₀] with k hk; simp [vk, hk])
        exact Real.continuous_mul_log.continuousAt.tendsto.comp hvx
    have hdct := tendsto_integral_of_dominated_convergence maj
      (fun k ↦ ((hvk_meas k).mul (hvk_meas k).log).aestronglyMeasurable)
      hmaj_int hvk_dom hvk_lim
    have hN_lim : Tendsto
        (fun k ↦ ENNReal.ofReal
          (Real.exp ((2 / (Module.finrank ℝ E : ℝ)) * (-∫ x, vk k x * Real.log (vk k x)))))
        atTop
        (𝓝 (ENNReal.ofReal
          (Real.exp ((2 / (Module.finrank ℝ E : ℝ)) * (-∫ x, u x * Real.log (u x)))))) :=
      (ENNReal.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp
        (hdct.neg.const_mul (2 / (Module.finrank ℝ E : ℝ)))
    have hNu_eq : varianceRenyiEntropyPower 1 u =
        ENNReal.ofReal
          (Real.exp ((2 / (Module.finrank ℝ E : ℝ)) * (-∫ x, u x * Real.log (u x)))) := by
      rw [varianceRenyiEntropyPower_def, ite_eq_right_iff.mpr fun hc ↦ absurd hc hd,
        extendedDiffRenyiEntropy_one_of_integrable (Eventually.of_forall hu_nn) hum.aemeasurable
          hu_l, ← EReal.coe_mul, EReal.exp_coe, shannonDiffEntropy_def]
    rw [hNu_eq]
    refine hN_lim.congr' ?_
    filter_upwards [eventually_ge_atTop K₀, hdom] with k hk hae_k
    have hvk_eq : vk k = uk k := by simp [vk, hk]
    have huk_log : Integrable (fun x ↦ uk k x * Real.log (uk k x)) volume := by
      rw [← hvk_eq]
      exact ⟨((hvk_meas k).mul (hvk_meas k).log).aestronglyMeasurable,
        hmaj_int.hasFiniteIntegral.mono' (hvk_dom k)⟩
    have huk_nn : ∀ᵐ x ∂volume, 0 ≤ uk k x := hae_k.mono fun _ hx ↦ hx.1
    rw [hvk_eq, varianceRenyiEntropyPower_def, ite_eq_right_iff.mpr fun hc ↦ absurd hc hd,
      extendedDiffRenyiEntropy_one_of_integrable huk_nn (huk_m k).aemeasurable huk_log,
      ← EReal.coe_mul, EReal.exp_coe, shannonDiffEntropy_def]
  -- Apply `hlog_dct` to `fk → f`, `gk → g`, and `hk → h`
  have hfk_meas : ∀ k, Measurable (fk k) := fun k ↦
    measurable_const.mul (hf_meas.min measurable_const)
  have hgk_meas : ∀ k, Measurable (gk k) := fun k ↦
    measurable_const.mul (hg_meas.min measurable_const)
  have hfk_lim_pt : ∀ x, Tendsto (fun k ↦ fk k x) atTop (𝓝 (f x)) := fun x ↦ by
    have htr_x : Tendsto (fun k : ℕ ↦ f_tr k x) atTop (𝓝 (f x)) := by
      obtain ⟨K₀, hK₀⟩ := exists_nat_ge (f x)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop K₀] with k hk
      have hle : f x ≤ (k : ℝ) + 1 := by linarith [hK₀, (Nat.cast_le.mpr hk : (K₀ : ℝ) ≤ k)]
      exact (min_eq_left hle).symm
    simpa using (hZ_lim.inv₀ one_ne_zero).mul htr_x
  have hgk_lim_pt : ∀ y, Tendsto (fun k ↦ gk k y) atTop (𝓝 (g y)) := fun y ↦ by
    have htr_y : Tendsto (fun k : ℕ ↦ g_tr k y) atTop (𝓝 (g y)) := by
      obtain ⟨K₀, hK₀⟩ := exists_nat_ge (g y)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop K₀] with k hk
      have hle : g y ≤ (k : ℝ) + 1 := by linarith [hK₀, (Nat.cast_le.mpr hk : (K₀ : ℝ) ≤ k)]
      exact (min_eq_left hle).symm
    simpa using (hW_lim.inv₀ one_ne_zero).mul htr_y
  have hfk_dom : ∀ᶠ k in atTop, ∀ᵐ x ∂volume, 0 ≤ fk k x ∧ fk k x ≤ 2 * f x := by
    filter_upwards [hZW_half] with k ⟨hZk, _⟩
    refine Eventually.of_forall fun x ↦ ⟨mul_nonneg (inv_nonneg.mpr (by linarith))
      (le_min (hf0 x) (by positivity)), ?_⟩
    have hinv_le : (Z k)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    exact (mul_le_mul hinv_le (min_le_left _ _) (le_min (hf0 x) (by positivity)) two_pos.le)
  have hgk_dom : ∀ᶠ k in atTop, ∀ᵐ y ∂volume, 0 ≤ gk k y ∧ gk k y ≤ 2 * g y := by
    filter_upwards [hZW_half] with k ⟨_, hWk⟩
    refine Eventually.of_forall fun y ↦ ⟨mul_nonneg (inv_nonneg.mpr (by linarith))
      (le_min (hg0 y) (by positivity)), ?_⟩
    have hinv_le : (W k)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    exact (mul_le_mul hinv_le (min_le_left _ _) (le_min (hg0 y) (by positivity)) two_pos.le)
  -- Properties of `hk`
  have hhk_meas : ∀ k, Measurable (hk k) := fun k ↦ by
    have hm : Measurable fun z : E ↦
        ∫⁻ y, ENNReal.ofReal (fk k y) * ENNReal.ofReal (gk k (z - y)) :=
      (((hfk_meas k).ennreal_ofReal.comp measurable_snd).mul
        ((hgk_meas k).ennreal_ofReal.comp
          (measurable_fst.sub measurable_snd))).lintegral_prod_right'
    have hfun : hk k = fun z : E ↦
        (∫⁻ y, ENNReal.ofReal (fk k y) * ENNReal.ofReal (gk k (z - y))).toReal := by
      ext z; dsimp only [hk]; congr 1; rw [lconvolution_def]; congr 1; ext y; rw [neg_add_eq_sub]
    rw [hfun]
    exact hm.ennreal_toReal
  have hhk_scale : ∀ k, 0 ≤ Z k → 0 ≤ W k → ∀ z,
      hk k z = (Z k * W k)⁻¹ * (H_tr k z).toReal := fun k hZ0 hW0 z ↦ by
    dsimp only [hk, H_tr, fk, gk]
    rw [lconvolution_def, lconvolution_def]
    have htr_prod_meas : Measurable fun y : E ↦
        ENNReal.ofReal (f_tr k y) * ENNReal.ofReal (g_tr k (-y + z)) :=
      ((hf_meas.min measurable_const).ennreal_ofReal).mul
        (((hg_meas.min measurable_const).ennreal_ofReal).comp
          (measurable_id.neg.add measurable_const))
    have hpull : (∫⁻ y, ENNReal.ofReal ((Z k)⁻¹ * f_tr k y) *
          ENNReal.ofReal ((W k)⁻¹ * g_tr k (-y + z))) =
        ENNReal.ofReal ((Z k * W k)⁻¹) *
          ∫⁻ y, ENNReal.ofReal (f_tr k y) * ENNReal.ofReal (g_tr k (-y + z)) := by
      calc ∫⁻ y, ENNReal.ofReal ((Z k)⁻¹ * f_tr k y) *
              ENNReal.ofReal ((W k)⁻¹ * g_tr k (-y + z))
          = ∫⁻ y, ENNReal.ofReal ((Z k * W k)⁻¹) *
              (ENNReal.ofReal (f_tr k y) * ENNReal.ofReal (g_tr k (-y + z))) := by
            refine lintegral_congr fun y ↦ ?_
            rw [ENNReal.ofReal_mul (inv_nonneg.mpr hZ0), ENNReal.ofReal_mul (inv_nonneg.mpr hW0),
              mul_inv, ENNReal.ofReal_mul (inv_nonneg.mpr hZ0)]
            ring
        _ = ENNReal.ofReal ((Z k * W k)⁻¹) *
              ∫⁻ y, ENNReal.ofReal (f_tr k y) * ENNReal.ofReal (g_tr k (-y + z)) :=
            lintegral_const_mul _ htr_prod_meas
    rw [hpull, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (mul_nonneg hZ0 hW0))]
  have hH_tr_le : ∀ k z, H_tr k z ≤ H z := fun k z ↦ by
    dsimp only [H_tr, H, F₀, G₀]
    rw [lconvolution_def, lconvolution_def]
    exact lintegral_mono fun y ↦ mul_le_mul'
      (ENNReal.ofReal_le_ofReal (min_le_left _ _))
      (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hhk_dom : ∀ᶠ k in atTop, ∀ᵐ z ∂volume, 0 ≤ hk k z ∧ hk k z ≤ 4 * h z := by
    filter_upwards [hZW_half] with k ⟨hZk, hWk⟩
    filter_upwards [hH_lt_top] with z hHz
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    rw [hhk_scale k (by linarith) (by linarith) z]
    have hinv4 : (Z k * W k)⁻¹ ≤ 4 := by
      have h14 : (1 / 4 : ℝ) < Z k * W k := by nlinarith
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have htr_le : (H_tr k z).toReal ≤ h z :=
      ENNReal.toReal_mono hHz.ne (hH_tr_le k z)
    exact mul_le_mul hinv4 htr_le ENNReal.toReal_nonneg (by norm_num)
  have hhk_lim_ae : ∀ᵐ z ∂volume, Tendsto (fun k ↦ hk k z) atTop (𝓝 (h z)) := by
    filter_upwards [hH_lt_top] with z hHz
    have hmono : Monotone fun k : ℕ ↦ fun y : E ↦
        ENNReal.ofReal (f_tr k y) * ENNReal.ofReal (g_tr k (-y + z)) := by
      intro k₁ k₂ hle y
      exact mul_le_mul'
        (ENNReal.ofReal_le_ofReal
          (min_le_min_left _ (by exact_mod_cast Nat.add_le_add_right hle 1)))
        (ENNReal.ofReal_le_ofReal
          (min_le_min_left _ (by exact_mod_cast Nat.add_le_add_right hle 1)))
    have hsup_pt : ∀ y : E,
        (⨆ k : ℕ, ENNReal.ofReal (f_tr k y) * ENNReal.ofReal (g_tr k (-y + z))) =
          F₀ y * G₀ (-y + z) := fun y ↦ by
      refine le_antisymm (iSup_le fun k ↦ mul_le_mul'
        (ENNReal.ofReal_le_ofReal (min_le_left _ _))
        (ENNReal.ofReal_le_ofReal (min_le_left _ _))) ?_
      obtain ⟨K₁, hK₁⟩ := exists_nat_ge (f y)
      obtain ⟨K₂, hK₂⟩ := exists_nat_ge (g (-y + z))
      let K := max K₁ K₂
      refine le_iSup_of_le K ?_
      have hfK : f_tr K y = f y := min_eq_left (by
        linarith [hK₁, (Nat.cast_le.mpr (le_max_left K₁ K₂) : (K₁ : ℝ) ≤ K)])
      have hgK : g_tr K (-y + z) = g (-y + z) := min_eq_left (by
        linarith [hK₂, (Nat.cast_le.mpr (le_max_right K₁ K₂) : (K₂ : ℝ) ≤ K)])
      dsimp only [F₀, G₀]
      rw [hfK, hgK]
    have hiSup_H : (⨆ k : ℕ, H_tr k z) = H z := by
      dsimp only [H_tr, H]
      simp_rw [lconvolution_def]
      have hm_k : ∀ k : ℕ, Measurable fun y : E ↦
          ENNReal.ofReal (f_tr k y) * ENNReal.ofReal (g_tr k (-y + z)) := fun k ↦
        ((hf_meas.min measurable_const).ennreal_ofReal).mul
          (((hg_meas.min measurable_const).ennreal_ofReal).comp
            (measurable_id.neg.add measurable_const))
      rw [← lintegral_iSup hm_k hmono]
      exact lintegral_congr hsup_pt
    have hH_tr_tendsto : Tendsto (fun k ↦ H_tr k z) atTop (𝓝 (H z)) := by
      rw [← hiSup_H]
      exact tendsto_atTop_iSup fun k₁ k₂ hle ↦ lintegral_mono fun y ↦ hmono hle y
    have htoReal_tendsto : Tendsto (fun k ↦ (H_tr k z).toReal) atTop (𝓝 (h z)) :=
      (ENNReal.tendsto_toReal hHz.ne).comp hH_tr_tendsto
    have hZW_inv_lim : Tendsto (fun k ↦ (Z k * W k)⁻¹) atTop (𝓝 1) := by
      simpa using (hZ_lim.mul hW_lim).inv₀ (by norm_num)
    have hprod := hZW_inv_lim.mul htoReal_tendsto
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hZW_half] with k ⟨hZk, hWk⟩
    exact (hhk_scale k (by linarith) (by linarith) z).symm
  have hNf_lim := hlog_dct two_pos hf_meas hf0 hf_int hf_log hfk_meas hfk_dom
    (Eventually.of_forall hfk_lim_pt)
  have hNg_lim := hlog_dct two_pos hg_meas hg0 hg_int hg_log hgk_meas hgk_dom
    (Eventually.of_forall hgk_lim_pt)
  have hNh_lim := hlog_dct (by norm_num : (0 : ℝ) < 4) hh_meas hh0 hh_int hh_log hhk_meas hhk_dom
    hhk_lim_ae
  -- Combine via `le_of_tendsto_of_tendsto`
  refine le_of_tendsto_of_tendsto (hNf_lim.add hNg_lim) hNh_lim ?_
  filter_upwards [hZW_half, hfk_dom, hgk_dom] with k ⟨hZk, hWk⟩ hfk_d hgk_d
  set Mk : ℝ := max (2 * ((k : ℝ) + 1)) 1
  have hMk1 : 1 ≤ Mk := le_max_right _ _
  have hfk_M : ∀ x, fk k x ≤ Mk := fun x ↦ by
    have hinv_le : (Z k)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    have h1 : fk k x ≤ 2 * ((k : ℝ) + 1) :=
      mul_le_mul hinv_le (min_le_right _ _) (le_min (hf0 x) (by positivity)) two_pos.le
    exact h1.trans (le_max_left _ _)
  have hgk_M : ∀ y, gk k y ≤ Mk := fun y ↦ by
    have hinv_le : (W k)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    have h1 : gk k y ≤ 2 * ((k : ℝ) + 1) :=
      mul_le_mul hinv_le (min_le_right _ _) (le_min (hg0 y) (by positivity)) two_pos.le
    exact h1.trans (le_max_left _ _)
  have hfk_int : Integrable (fk k) volume :=
    ((hf_int.mono' (hf_meas.min measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (le_min (hf0 x) (by positivity))]
        exact min_le_left _ _)).const_mul (Z k)⁻¹)
  have hgk_int : Integrable (gk k) volume :=
    ((hg_int.mono' (hg_meas.min measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (le_min (hg0 y) (by positivity))]
        exact min_le_left _ _)).const_mul (W k)⁻¹)
  have hfk_one : ∫ x, fk k x = 1 := by
    dsimp only [fk]; rw [integral_const_mul]; exact inv_mul_cancel₀ (by linarith)
  have hgk_one : ∫ y, gk k y = 1 := by
    dsimp only [gk]; rw [integral_const_mul]; exact inv_mul_cancel₀ (by linarith)
  have hfk_log : Integrable (fun x ↦ fk k x * Real.log (fk k x)) volume := by
    have h2f_log : Integrable (fun x ↦ 2 * f x * Real.log (2 * f x)) volume := by
      have hfun : (fun x ↦ 2 * f x * Real.log (2 * f x)) =
          fun x ↦ 2 * (f x * Real.log (f x)) + (2 * Real.log 2) * f x := by
        ext x
        rcases eq_or_lt_of_le (hf0 x) with hx0 | hxpos
        · simp [← hx0]
        · rw [Real.log_mul two_ne_zero hxpos.ne']; ring
      rw [hfun]; exact (hf_log.const_mul 2).add (hf_int.const_mul _)
    exact (h2f_log.norm.add (hf_int.const_mul 2)).mono'
      ((hfk_meas k).mul (hfk_meas k).log).aestronglyMeasurable
      (hfk_d.mono fun x ⟨hx0, hxu⟩ ↦ abs_mul_log_le_of_le hx0 hxu)
  have hgk_log : Integrable (fun y ↦ gk k y * Real.log (gk k y)) volume := by
    have h2g_log : Integrable (fun y ↦ 2 * g y * Real.log (2 * g y)) volume := by
      have hfun : (fun y ↦ 2 * g y * Real.log (2 * g y)) =
          fun y ↦ 2 * (g y * Real.log (g y)) + (2 * Real.log 2) * g y := by
        ext y
        rcases eq_or_lt_of_le (hg0 y) with hy0 | hypos
        · simp [← hy0]
        · rw [Real.log_mul two_ne_zero hypos.ne']; ring
      rw [hfun]; exact (hg_log.const_mul 2).add (hg_int.const_mul _)
    exact (h2g_log.norm.add (hg_int.const_mul 2)).mono'
      ((hgk_meas k).mul (hgk_meas k).log).aestronglyMeasurable
      (hgk_d.mono fun y ⟨hy0, hyu⟩ ↦ abs_mul_log_le_of_le hy0 hyu)
  exact varianceRenyiEntropyPower_one_add_le_bounded hd hMk1 (hfk_meas k) (hgk_meas k)
    (fun x ↦ mul_nonneg (inv_nonneg.mpr (by linarith)) (le_min (hf0 x) (by positivity)))
    (fun y ↦ mul_nonneg (inv_nonneg.mpr (by linarith)) (le_min (hg0 y) (by positivity)))
    hfk_M hgk_M hfk_int hgk_int hfk_one hgk_one hfk_log hgk_log

/-- **Finite-family Shannon–Stam–Lieb entropy power inequality**: for any finite family of Borel
probability measures $(\mu_i)_{i \in \iota}$ on $E$,
$$\sum_{i \in \iota} N_1(\mu_i) \le N_1(\mathrm{piMeasureConv}\,\mu).$$ -/
theorem sum_diffRenyiEntropyPowerMeasure_one_le_piMeasureConv {ι : Type*} [Fintype ι]
    (μ : ι → Measure E) [∀ i, IsProbabilityMeasure (μ i)] :
    ∑ i, diffRenyiEntropyPowerMeasure 1 (μ i) ≤
      diffRenyiEntropyPowerMeasure 1 (piMeasureConv μ) := by
  have hfin : ∀ (n : ℕ) (ν : Fin n → Measure E) [∀ j, IsProbabilityMeasure (ν j)],
      ∑ j, diffRenyiEntropyPowerMeasure 1 (ν j) ≤
        diffRenyiEntropyPowerMeasure 1 (piMeasureConv ν) := by
    intro n
    induction n with
    | zero => intro ν _; simp
    | succ m ih =>
      intro ν hν
      cases m with
      | zero =>
        change ∑ j : Fin 1, diffRenyiEntropyPowerMeasure 1 (ν j) ≤
          diffRenyiEntropyPowerMeasure 1 (piMeasureConv (fun j : Fin 1 ↦ ν j))
        rw [Fin.sum_univ_one, piMeasureConv_unique]
        exact le_rfl
      | succ k =>
        have : ∀ j : Fin (k + 1), IsProbabilityMeasure (Fin.init ν j) :=
          fun j ↦ hν j.castSucc
        rw [Fin.sum_univ_castSucc, piMeasureConv_fin_succ_succ]
        exact (add_le_add_left (ih (Fin.init ν)) _).trans
          (diffRenyiEntropyPowerMeasure_one_add_le_conv _ _)
  classical
  obtain ⟨e⟩ := Fintype.truncEquivFin ι
  rw [← e.symm.sum_comp, ← piMeasureConv_equiv e.symm (μ := μ)]
  exact hfin (Fintype.card ι) (fun j ↦ μ (e.symm j))

/-- **Random-variable Shannon–Stam–Lieb entropy power inequality**: for mutually independent
$E$-valued random variables $(X_i)_{i \in \iota}$ on a probability space $(\Omega, P)$,
$$\sum_{i \in \iota} N_1(P.\mathrm{map}\,(X_i)) \le
  N_1\Bigl(P.\mathrm{map}\,\Bigl(\sum_{i \in \iota} X_i\Bigr)\Bigr).$$ -/
theorem sum_diffRenyiEntropyPowerMeasure_one_le_of_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] {X : ι → Ω → E}
    (hIndep : ProbabilityTheory.iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) :
    ∑ i, diffRenyiEntropyPowerMeasure 1 (P.map (X i)) ≤
      diffRenyiEntropyPowerMeasure 1 (P.map fun ω ↦ ∑ i, X i ω) := by
  have hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) (P.map (X i)) P :=
    fun i ↦ ⟨hX i, rfl⟩
  rw [(hasLaw_sum_of_iIndepFun hIndep hlaw).map_eq]
  exact sum_diffRenyiEntropyPowerMeasure_one_le_piMeasureConv _

end ShannonStamLiebEPI

end InformationTheory
