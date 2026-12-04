module

public import PaperLib.InformationTheory.ChannelCapacity.Identification.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Strong Converse for Identification via Discrete Memoryless Channels

Pointwise relative-entropy bound at capacity-achieving output distributions, uniform
likelihood-ratio concentration and empirical soft covering via random sub-codebooks, and the
Ahlswede–Dueck–Han–Verdú doubly-exponential strong converse for identification over
discrete memoryless channels:

1. **Pointwise relative-entropy bound at capacity-achieving output laws**:
   `klDiv_le_infoCapacity_of_mem_optimalInputSet` shows that for any capacity-achieving input
   distribution `p_star ∈ optimalInputSet W` with output law `r_star = channelOutputPMF p_star W`,
   every transition with `0 < (W x y).toReal` satisfies `0 < (r_star y).toReal`, and the
   row-wise base-$2$ Kullback–Leibler divergence satisfies
   $\sum_{y \in Y} W(y \mid x) \log_2(W(y \mid x) / r^*(y)) \le C(W)$ for every $x \in X$.
2. **Uniform likelihood-ratio concentration and empirical soft covering**:
   `exists_empirical_soft_covering` constructs a constant $B \ge 1$ depending only on $(W, p^*)$
   such that for every blocklength $n \ge 1$, sub-codebook size $M \ge 1$, and input law
   $Q \in \mathrm{PMF}(X^n)$, there exists an $M$-tuple $u \in (X^n)^M$ whose empirical $M$-type
   mixture approximates $Q W^n$ in $\ell_1$ distance within
   $\sqrt{2^{n(C(W) + \delta / 2)} / M} + 8 B^2 / (n \delta^2)$.
3. **Doubly-exponential strong converse and operational capacity bound**:
   `idCode_card_le_two_pow_two_pow`, `maxIDCodeSize_le_two_pow_two_pow`,
   `isAchievableIDRate_le_infoCapacity`, and `operationalIDCapacity_le_infoCapacity` prove that
   for any $\lambda_1, \lambda_2 > 0$ with $\lambda_1 + \lambda_2 < 1$ and any $\delta > 0$,
   every $(n, N, \lambda_1, \lambda_2)$ identification code satisfies
   $N \le 2^{2^{n(C(W) + \delta)}}$ for all sufficiently large $n$, whence $R \le C(W)$ for every
   achievable identification rate $R$ and $C_{\mathrm{ID}}(W) \le C(W)$.

## Main declarations

- `PaperLib.InformationTheory.klDiv_le_infoCapacity_of_mem_optimalInputSet`.
- `PaperLib.InformationTheory.exists_channelBlockProb_le_output_typical`,
  `PaperLib.InformationTheory.exists_empirical_soft_covering`.
- `PaperLib.InformationTheory.idCode_card_le_two_pow_two_pow`,
  `PaperLib.InformationTheory.maxIDCodeSize_le_two_pow_two_pow`,
  `PaperLib.InformationTheory.isAchievableIDRate_le_infoCapacity`,
  `PaperLib.InformationTheory.operationalIDCapacity_le_infoCapacity`,
  `PaperLib.InformationTheory.exists_binarySymmetricChannel_id_converse_strict`.

## References

- T. S. Han, *Information-Spectrum Methods in Information Theory*, Springer, 2003,
  DOI `10.1007/978-3-662-12066-8`.
- R. Ahlswede and A. Winter, *Strong converse for identification via quantum channels*,
  IEEE Transactions on Information Theory (2002), DOI `10.1109/18.985947`.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, Wiley-Interscience, 2006,
  ISBN `978-0-471-24195-9`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace PaperLib.InformationTheory

open _root_.InformationTheory

/-! ### Pointwise relative-entropy bound at capacity-achieving output laws -/

section TopsoePointwiseBound

private lemma sub_le_mul_log_div {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    u - v ≤ u * Real.log (u / v) := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp [hv.le]
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hv hu_pos)
    rw [Real.log_div hv.ne' hu_pos.ne'] at hlog
    have h1 : 1 - v / u ≤ Real.log (u / v) := by
      rw [Real.log_div hu_pos.ne' hv.ne']
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hu_pos.le
    rwa [mul_sub, mul_one, mul_div_cancel₀ _ hu_pos.ne'] at h2

private lemma klDiv_row_mix_le_infoCapacity {X Y : Type*} [Fintype X] [Fintype Y]
    {W : DiscreteChannel X Y} {p_star : PMF X} (hp : p_star ∈ optimalInputSet W)
    (x : X) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∑ y : Y, (W x y).toReal *
        Real.log ((W x y).toReal /
          ((1 - t) * (channelOutputPMF p_star W y).toReal + t * (W x y).toReal)) ≤
      infoCapacity W * Real.log 2 := by
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  let a : ℝ≥0 := Real.toNNReal (1 - t)
  let b : ℝ≥0 := Real.toNNReal t
  have ha_real : (a : ℝ) = 1 - t := Real.coe_toNNReal _ (sub_nonneg.mpr ht1.le)
  have hb_real : (b : ℝ) = t := Real.coe_toNNReal _ ht0.le
  have hab : a + b = 1 := by
    ext
    simp only [NNReal.coe_add, ha_real, hb_real, NNReal.coe_one, sub_add_cancel]
  have ha : 0 < a := by
    rw [← NNReal.coe_pos, ha_real]
    linarith
  have hb : 0 < b := by
    rw [← NNReal.coe_pos, hb_real]
    exact ht0
  let r_star : PMF Y := channelOutputPMF p_star W
  let m_t : PMF Y := r_star.mix hab (W x)
  let p_t : PMF X := p_star.mix hab (PMF.pure x)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcond_pt :
      (∑ x' : X, (p_t x').toReal * pmfShannonEntropyReal (W x')) =
        (a : ℝ) * (∑ x' : X, (p_star x').toReal * pmfShannonEntropyReal (W x')) +
          (b : ℝ) * pmfShannonEntropyReal (W x) := by
    have hterm : ∀ x' : X,
        (p_t x').toReal * pmfShannonEntropyReal (W x') =
          (a : ℝ) * ((p_star x').toReal * pmfShannonEntropyReal (W x')) +
            (PMF.pure x x').toReal * ((b : ℝ) * pmfShannonEntropyReal (W x')) := fun x' ↦ by
      rw [PMF.mix_apply,
        ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (p_star.apply_ne_top x'))
          (ENNReal.mul_ne_top ENNReal.coe_ne_top ((PMF.pure x).apply_ne_top x')),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
      ring
    have hpure_sum :
        (∑ x' : X, (PMF.pure x x').toReal * ((b : ℝ) * pmfShannonEntropyReal (W x'))) =
          (b : ℝ) * pmfShannonEntropyReal (W x) := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro x' _ hx'
        simp [PMF.pure_apply, hx']
      · intro hx
        exact False.elim (hx (Finset.mem_univ x))
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hpure_sum]
  have hmix_ent :
      pmfShannonEntropyReal m_t -
          ((a : ℝ) * pmfShannonEntropyReal r_star + (b : ℝ) * pmfShannonEntropyReal (W x)) =
        (a : ℝ) * (klDiv r_star.toMeasure m_t.toMeasure).toReal +
          (b : ℝ) * (klDiv (W x).toMeasure m_t.toMeasure).toReal :=
    pmfShannonEntropyReal_mix_sub_eq ha hb hab r_star (W x)
  have hmi_pt : channelMutualInfo p_t W * Real.log 2 =
      pmfShannonEntropyReal m_t - ∑ x' : X, (p_t x').toReal * pmfShannonEntropyReal (W x') := by
    rw [channelMutualInfo_def, div_mul_cancel₀ _ hlog2.ne',
      channelOutputPMF_mix_left hab p_star (PMF.pure x) W, channelOutputPMF_pure]
  have hmi_pstar : channelMutualInfo p_star W * Real.log 2 =
      pmfShannonEntropyReal r_star -
        ∑ x' : X, (p_star x').toReal * pmfShannonEntropyReal (W x') := by
    rw [channelMutualInfo_def, div_mul_cancel₀ _ hlog2.ne']
  have hle_cap : channelMutualInfo p_t W ≤ channelMutualInfo p_star W :=
    (channelMutualInfo_le_infoCapacity p_t W).trans_eq (mem_optimalInputSet_iff.mp hp).symm
  have hmul_cap : channelMutualInfo p_t W * Real.log 2 ≤ channelMutualInfo p_star W * Real.log 2 :=
    mul_le_mul_of_nonneg_right hle_cap hlog2.le
  have hab_real : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have hr_kl_nn : 0 ≤ (a : ℝ) * (klDiv r_star.toMeasure m_t.toMeasure).toReal :=
    mul_nonneg (NNReal.coe_nonneg a) ENNReal.toReal_nonneg
  have hsplit : (a : ℝ) * (channelMutualInfo p_star W * Real.log 2) +
      (b : ℝ) * (channelMutualInfo p_star W * Real.log 2) =
      channelMutualInfo p_star W * Real.log 2 := by
    rw [← add_mul, hab_real, one_mul]
  have hmul_a : (a : ℝ) * (channelMutualInfo p_star W * Real.log 2) =
      (a : ℝ) * (pmfShannonEntropyReal r_star -
        ∑ x' : X, (p_star x').toReal * pmfShannonEntropyReal (W x')) := by
    rw [hmi_pstar]
  have hb_kl_le : (b : ℝ) * (klDiv (W x).toMeasure m_t.toMeasure).toReal ≤
      (b : ℝ) * (infoCapacity W * Real.log 2) := by
    rw [← mem_optimalInputSet_iff.mp hp]
    linarith
  have hkl_le : (klDiv (W x).toMeasure m_t.toMeasure).toReal ≤ infoCapacity W * Real.log 2 :=
    le_of_mul_le_mul_left hb_kl_le (by exact_mod_cast hb)
  have hac : (W x).toMeasure ≪ m_t.toMeasure := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hy0 : m_t.toMeasure {y} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.2 ((Set.toFinite s).mem_toFinset.1 hy)) hs
    rw [m_t.toMeasure_apply_singleton y (measurableSet_singleton y)] at hy0
    dsimp only [m_t] at hy0
    simp only [PMF.mix_apply, add_eq_zero, mul_eq_zero, ENNReal.coe_eq_zero, hb.ne',
      false_or] at hy0
    rw [(W x).toMeasure_apply_singleton y (measurableSet_singleton y), hy0.2]
  have hm_t_toReal : ∀ y : Y,
      (m_t y).toReal = (1 - t) * (r_star y).toReal + t * (W x y).toReal := fun y ↦ by
    rw [PMF.mix_apply,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (r_star.apply_ne_top y))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top ((W x).apply_ne_top y)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
      ha_real, hb_real]
  have hkl_sum : (klDiv (W x).toMeasure m_t.toMeasure).toReal =
      ∑ y : Y, (W x y).toReal *
        Real.log ((W x y).toReal / ((1 - t) * (r_star y).toReal + t * (W x y).toReal)) := by
    rw [toReal_klDiv_of_measure_eq hac (by simp), PMF.integral_eq_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [smul_eq_mul]
    by_cases hwy : W x y = 0
    · simp [hwy]
    · have hm_ne : m_t.toMeasure {y} ≠ 0 := by
        rw [m_t.toMeasure_apply_singleton y (measurableSet_singleton y), PMF.mix_apply]
        simp [hb.ne', hwy]
      rw [Measure.llr_eq_log_real_div_real_singleton (W x).toMeasure m_t.toMeasure y
        hm_ne (measure_ne_top _ _), measureReal_def, measureReal_def,
        (W x).toMeasure_apply_singleton y (measurableSet_singleton y),
        m_t.toMeasure_apply_singleton y (measurableSet_singleton y), hm_t_toReal y]
  exact hkl_sum ▸ hkl_le

/-- **Pointwise relative-entropy bound at a capacity-achieving output distribution**: for any
capacity-achieving input distribution `p_star ∈ optimalInputSet W` with output distribution
`r_star = channelOutputPMF p_star W`, every positive transition `0 < (W x y).toReal` satisfies
`0 < (r_star y).toReal`, and the row-wise base-$2$ Kullback–Leibler divergence from `W x` to
`r_star` is at most `infoCapacity W`. -/
theorem klDiv_le_infoCapacity_of_mem_optimalInputSet {X Y : Type*} [Fintype X]
    [Fintype Y] {W : DiscreteChannel X Y} {p_star : PMF X} (hp : p_star ∈ optimalInputSet W) :
    (∀ (x : X) (y : Y), 0 < (W x y).toReal → 0 < (channelOutputPMF p_star W y).toReal) ∧
      (∀ x : X, ∑ y : Y, (W x y).toReal *
        Real.logb 2 ((W x y).toReal / (channelOutputPMF p_star W y).toReal) ≤
        infoCapacity W) := by
  classical
  let r_star : PMF Y := channelOutputPMF p_star W
  have hpos : ∀ (x : X) (y : Y), 0 < (W x y).toReal → 0 < (r_star y).toReal := by
    intro x y₀ hw₀
    by_contra hnot
    have hr₀ : (r_star y₀).toReal = 0 :=
      le_antisymm (not_lt.mp hnot) ENNReal.toReal_nonneg
    let K : ℝ := max 0 ((infoCapacity W * Real.log 2 + 2) / (W x y₀).toReal) + 1
    have hK_gt : (infoCapacity W * Real.log 2 + 2) / (W x y₀).toReal < K := by
      dsimp [K]
      linarith [le_max_right (0 : ℝ) ((infoCapacity W * Real.log 2 + 2) / (W x y₀).toReal)]
    have hK_pos : 0 < K := by
      dsimp [K]
      linarith [le_max_left (0 : ℝ) ((infoCapacity W * Real.log 2 + 2) / (W x y₀).toReal)]
    let t : ℝ := Real.exp (-K)
    have ht0 : 0 < t := Real.exp_pos (-K)
    have ht1 : t < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hmix := klDiv_row_mix_le_infoCapacity hp x ht0 ht1
    let v : Y → ℝ := fun y ↦ (1 - t) * (r_star y).toReal + t * (W x y).toReal
    have hy₀_term : (W x y₀).toReal * Real.log ((W x y₀).toReal / v y₀) =
        (W x y₀).toReal * K := by
      have hv₀ : v y₀ = t * (W x y₀).toReal := by
        dsimp [v]
        rw [hr₀, mul_zero, zero_add]
      have hdiv : (W x y₀).toReal / v y₀ = t⁻¹ := by
        rw [hv₀]
        field_simp [hw₀.ne', ht0.ne']
      rw [hdiv, Real.log_inv]
      dsimp [t]
      rw [Real.log_exp]
      ring
    have hrest_ge :
        ∑ y ∈ Finset.univ.erase y₀, ((W x y).toReal - v y) ≤
          ∑ y ∈ Finset.univ.erase y₀, (W x y).toReal * Real.log ((W x y).toReal / v y) := by
      refine Finset.sum_le_sum fun y _ ↦ ?_
      have hv_nn : 0 ≤ v y := add_nonneg (mul_nonneg (sub_nonneg.mpr ht1.le) ENNReal.toReal_nonneg)
        (mul_nonneg ht0.le ENNReal.toReal_nonneg)
      rcases (ENNReal.toReal_nonneg (a := W x y)).eq_or_lt with hwy0 | hwy_pos
      · rw [← hwy0]
        simp [hv_nn]
      · have hv_pos : 0 < v y := add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.mpr ht1.le) ENNReal.toReal_nonneg) (mul_pos ht0 hwy_pos)
        exact sub_le_mul_log_div hwy_pos.le hv_pos
    have hv_sum : ∑ y : Y, v y = 1 := by
      dsimp [v]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, r_star.sum_toReal_eq_one,
        (W x).sum_toReal_eq_one]
      ring
    have hdiff_ge : -1 ≤ ∑ y ∈ Finset.univ.erase y₀, ((W x y).toReal - v y) := by
      have hw_nn : 0 ≤ ∑ y ∈ Finset.univ.erase y₀, (W x y).toReal :=
        Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
      have hv_le1 : ∑ y ∈ Finset.univ.erase y₀, v y ≤ 1 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset y₀ Finset.univ)
          fun y _ _ ↦ ?_).trans_eq hv_sum
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1.le) ENNReal.toReal_nonneg)
          (mul_nonneg ht0.le ENNReal.toReal_nonneg)
      rw [Finset.sum_sub_distrib]
      linarith
    have hsplit_sum :
        (∑ y : Y, (W x y).toReal * Real.log ((W x y).toReal / v y)) =
          (W x y₀).toReal * Real.log ((W x y₀).toReal / v y₀) +
            ∑ y ∈ Finset.univ.erase y₀, (W x y).toReal * Real.log ((W x y).toReal / v y) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y₀)]
    have hprod_gt : infoCapacity W * Real.log 2 + 2 < (W x y₀).toReal * K := by
      have h := (div_lt_iff₀ hw₀).mp hK_gt
      linarith
    linarith [hmix]
  refine ⟨hpos, fun x ↦ ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
  have ht_lim : Tendsto t atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hbound_n : ∀ n : ℕ,
      (∑ y : Y, (W x y).toReal *
        Real.log ((W x y).toReal / ((1 - t n) * (r_star y).toReal + t n * (W x y).toReal))) ≤
      infoCapacity W * Real.log 2 := fun n ↦ by
    have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact klDiv_row_mix_le_infoCapacity hp x (inv_pos.mpr (zero_lt_one.trans hn2))
      (inv_lt_one_of_one_lt₀ hn2)
  have hterm_lim : ∀ y : Y,
      Tendsto (fun n : ℕ ↦ (W x y).toReal *
        Real.log ((W x y).toReal / ((1 - t n) * (r_star y).toReal + t n * (W x y).toReal)))
        atTop (nhds ((W x y).toReal * Real.log ((W x y).toReal / (r_star y).toReal))) := fun y ↦ by
    rcases (ENNReal.toReal_nonneg (a := W x y)).eq_or_lt with hwy0 | hwy_pos
    · simp [← hwy0]
    · have hry_pos : 0 < (r_star y).toReal := hpos x y hwy_pos
      have hv_lim : Tendsto (fun n : ℕ ↦
          (1 - t n) * (r_star y).toReal + t n * (W x y).toReal) atTop
          (nhds ((r_star y).toReal)) := by
        have h1 := ((tendsto_const_nhds (x := (1 : ℝ)).sub ht_lim).mul_const
          (r_star y).toReal).add (ht_lim.mul_const (W x y).toReal)
        simpa only [sub_zero, one_mul, zero_mul, add_zero] using h1
      have hdiv_lim : Tendsto (fun n : ℕ ↦
          (W x y).toReal / ((1 - t n) * (r_star y).toReal + t n * (W x y).toReal)) atTop
          (nhds ((W x y).toReal / (r_star y).toReal)) :=
        tendsto_const_nhds.div hv_lim hry_pos.ne'
      have hlog_lim : Tendsto (fun n : ℕ ↦
          Real.log ((W x y).toReal / ((1 - t n) * (r_star y).toReal + t n * (W x y).toReal)))
          atTop (nhds (Real.log ((W x y).toReal / (r_star y).toReal))) :=
        (Real.continuousAt_log (div_pos hwy_pos hry_pos).ne').tendsto.comp hdiv_lim
      exact hlog_lim.const_mul (W x y).toReal
  have hsum_lim :
      Tendsto (fun n : ℕ ↦ ∑ y : Y, (W x y).toReal *
        Real.log ((W x y).toReal / ((1 - t n) * (r_star y).toReal + t n * (W x y).toReal)))
        atTop
        (nhds (∑ y : Y, (W x y).toReal * Real.log ((W x y).toReal / (r_star y).toReal))) := by
    suffices ∀ s : Finset Y,
        Tendsto (fun n : ℕ ↦ ∑ y ∈ s, (W x y).toReal *
          Real.log ((W x y).toReal / ((1 - t n) * (r_star y).toReal + t n * (W x y).toReal)))
          atTop
          (nhds (∑ y ∈ s, (W x y).toReal * Real.log ((W x y).toReal / (r_star y).toReal))) from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hterm_lim a).add ih
  have hlim_le : (∑ y : Y, (W x y).toReal * Real.log ((W x y).toReal / (r_star y).toReal)) ≤
      infoCapacity W * Real.log 2 :=
    le_of_tendsto' hsum_lim hbound_n
  have hlogb_eq :
      (∑ y : Y, (W x y).toReal * Real.logb 2 ((W x y).toReal / (r_star y).toReal)) =
        (∑ y : Y, (W x y).toReal * Real.log ((W x y).toReal / (r_star y).toReal)) / Real.log 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Real.logb, mul_div_assoc]
  rw [hlogb_eq]
  exact (div_le_iff₀ hlog2).mpr hlim_le

end TopsoePointwiseBound

/-! ### Uniform likelihood-ratio concentration and empirical soft covering -/

section SoftCovering

private def finSuccEquiv (n : ℕ) (Y : Type*) : Y × (Fin n → Y) ≃ (Fin (n + 1) → Y) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun j ↦ f j.succ)
  left_inv _ := rfl
  right_inv f := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp

private lemma sum_pi_eval_mul_eq_zero {Y : Type*} [Fintype Y] :
    ∀ (n : ℕ) (μ : Fin n → PMF Y) (g : Fin n → Y → ℝ),
      (∀ i : Fin n, ∑ y : Y, (μ i y).toReal * g i y = 0) →
        ∑ y : Fin n → Y, (PMF.pi μ y).toReal * (∑ i : Fin n, g i (y i)) = 0
  | 0, _, _, _ => by simp [Finset.univ_eq_empty]
  | n + 1, μ, g, hmean => by
      let e := finSuccEquiv n Y
      let μ' : Fin n → PMF Y := fun j ↦ μ j.succ
      let g' : Fin n → Y → ℝ := fun j ↦ g j.succ
      rw [← e.sum_comp, Fintype.sum_prod_type]
      have hterm : ∀ (y₀ : Y) (rest : Fin n → Y),
          (PMF.pi μ (e (y₀, rest))).toReal * (∑ i : Fin (n + 1), g i (e (y₀, rest) i)) =
            ((μ 0 y₀).toReal * g 0 y₀) * (PMF.pi μ' rest).toReal +
              (μ 0 y₀).toReal * ((PMF.pi μ' rest).toReal * (∑ j : Fin n, g' j (rest j))) := by
        intro y₀ rest
        have hpi : (PMF.pi μ (e (y₀, rest))).toReal =
            (μ 0 y₀).toReal * (PMF.pi μ' rest).toReal := by
          rw [PMF.pi_apply, Fin.prod_univ_succ, PMF.pi_apply, ENNReal.toReal_mul,
            ENNReal.toReal_prod, ENNReal.toReal_prod]
          rfl
        have hsum : (∑ i : Fin (n + 1), g i (e (y₀, rest) i)) =
            g 0 y₀ + ∑ j : Fin n, g' j (rest j) := by
          rw [Fin.sum_univ_succ]
          rfl
        rw [hpi, hsum]
        ring
      have hrest0 :
          ∑ rest : Fin n → Y, (PMF.pi μ' rest).toReal * (∑ j : Fin n, g' j (rest j)) = 0 :=
        sum_pi_eval_mul_eq_zero n μ' g' fun j ↦ hmean j.succ
      have hpi1 : ∑ rest : Fin n → Y, (PMF.pi μ' rest).toReal = 1 :=
        (PMF.pi μ').sum_toReal_eq_one
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [hpi1, mul_one, hrest0, mul_zero, Finset.sum_const_zero, add_zero]
      exact hmean 0

private lemma sum_pi_centered_sq_eq {Y : Type*} [Fintype Y] :
    ∀ (n : ℕ) (μ : Fin n → PMF Y) (g : Fin n → Y → ℝ),
      (∀ i : Fin n, ∑ y : Y, (μ i y).toReal * g i y = 0) →
        ∑ y : Fin n → Y, (PMF.pi μ y).toReal * (∑ i : Fin n, g i (y i)) ^ 2 =
          ∑ i : Fin n, ∑ y : Y, (μ i y).toReal * (g i y) ^ 2
  | 0, _, _, _ => by simp [Finset.univ_eq_empty]
  | n + 1, μ, g, hmean => by
      let e := finSuccEquiv n Y
      let μ' : Fin n → PMF Y := fun j ↦ μ j.succ
      let g' : Fin n → Y → ℝ := fun j ↦ g j.succ
      rw [← e.sum_comp, Fintype.sum_prod_type]
      have hterm : ∀ (y₀ : Y) (rest : Fin n → Y),
          (PMF.pi μ (e (y₀, rest))).toReal * (∑ i : Fin (n + 1), g i (e (y₀, rest) i)) ^ 2 =
            ((μ 0 y₀).toReal * (g 0 y₀) ^ 2) * (PMF.pi μ' rest).toReal +
              2 * ((μ 0 y₀).toReal * g 0 y₀) *
                ((PMF.pi μ' rest).toReal * (∑ j : Fin n, g' j (rest j))) +
              (μ 0 y₀).toReal *
                ((PMF.pi μ' rest).toReal * (∑ j : Fin n, g' j (rest j)) ^ 2) := by
        intro y₀ rest
        have hpi : (PMF.pi μ (e (y₀, rest))).toReal =
            (μ 0 y₀).toReal * (PMF.pi μ' rest).toReal := by
          rw [PMF.pi_apply, Fin.prod_univ_succ, PMF.pi_apply, ENNReal.toReal_mul,
            ENNReal.toReal_prod, ENNReal.toReal_prod]
          rfl
        have hsum : (∑ i : Fin (n + 1), g i (e (y₀, rest) i)) =
            g 0 y₀ + ∑ j : Fin n, g' j (rest j) := by
          rw [Fin.sum_univ_succ]
          rfl
        rw [hpi, hsum]
        ring
      have hrest0 :
          ∑ rest : Fin n → Y, (PMF.pi μ' rest).toReal * (∑ j : Fin n, g' j (rest j)) = 0 :=
        sum_pi_eval_mul_eq_zero n μ' g' fun j ↦ hmean j.succ
      have hrest_sq :
          ∑ rest : Fin n → Y, (PMF.pi μ' rest).toReal * (∑ j : Fin n, g' j (rest j)) ^ 2 =
            ∑ j : Fin n, ∑ y : Y, (μ' j y).toReal * (g' j y) ^ 2 :=
        sum_pi_centered_sq_eq n μ' g' fun j ↦ hmean j.succ
      have hpi1 : ∑ rest : Fin n → Y, (PMF.pi μ' rest).toReal = 1 :=
        (PMF.pi μ').sum_toReal_eq_one
      have hμ0 : ∑ y₀ : Y, (μ 0 y₀).toReal = 1 := (μ 0).sum_toReal_eq_one
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [hpi1, mul_one, hrest0, mul_zero, hrest_sq, Finset.sum_const_zero, add_zero]
      rw [Fin.sum_univ_succ]
      simp only [μ', g']
      rw [← Finset.sum_mul, hμ0, one_mul]

private def llrTrunc {X Y : Type*}
    (W : DiscreteChannel X Y) (p_star : PMF X) (x : X) (y : Y) : ℝ :=
  if 0 < (W x y).toReal then
    Real.logb 2 ((W x y).toReal / (channelOutputPMF p_star W y).toReal)
  else 0

private def llrBound {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (p_star : PMF X) : ℝ :=
  1 + ∑ x : X, ∑ y : Y, |llrTrunc W p_star x y|

private lemma one_le_llrBound {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (p_star : PMF X) :
    1 ≤ llrBound W p_star := by
  dsimp [llrBound]
  linarith [Finset.sum_nonneg (s := Finset.univ)
    (f := fun x : X ↦ ∑ y : Y, |llrTrunc W p_star x y|)
    fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _]

private lemma abs_llrTrunc_le_llrBound {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (p_star : PMF X) (x : X) (y : Y) :
    |llrTrunc W p_star x y| ≤ llrBound W p_star := by
  have hy : |llrTrunc W p_star x y| ≤ ∑ y' : Y, |llrTrunc W p_star x y'| :=
    Finset.single_le_sum (f := fun y' : Y ↦ |llrTrunc W p_star x y'|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ y)
  have hx : (∑ y' : Y, |llrTrunc W p_star x y'|) ≤
      ∑ x' : X, ∑ y' : Y, |llrTrunc W p_star x' y'| :=
    Finset.single_le_sum (f := fun x' : X ↦ ∑ y' : Y, |llrTrunc W p_star x' y'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x)
  dsimp [llrBound]
  linarith

private lemma pos_of_prod_pos_fin {n : ℕ} {u : Fin n → ℝ} (hu : ∀ j, 0 ≤ u j)
    (hprod : 0 < ∏ j : Fin n, u j) (i : Fin n) : 0 < u i :=
  lt_of_le_of_ne (hu i) (Ne.symm fun h0 ↦ hprod.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h0))

private lemma dmcExtend_nontypical_sum_le {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {p_star : PMF X} (hp : p_star ∈ optimalInputSet W)
    {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n) (x : Fin n → X) :
    (∑ y : Fin n → Y,
      if (dmcExtend n W x y).toReal ≤
          (2 : ℝ) ^ ((n : ℝ) * (infoCapacity W + δ / 2)) *
            (PMF.pi (fun _ : Fin n ↦ channelOutputPMF p_star W) y).toReal
      then 0 else (dmcExtend n W x y).toReal) ≤
      4 * llrBound W p_star ^ 2 / ((n : ℝ) * δ ^ 2) := by
  classical
  obtain ⟨hpos, hkl⟩ := klDiv_le_infoCapacity_of_mem_optimalInputSet hp
  let r_star : PMF Y := channelOutputPMF p_star W
  let Z : X → Y → ℝ := llrTrunc W p_star
  let B : ℝ := llrBound W p_star
  let μ : X → ℝ := fun a ↦ ∑ y : Y, (W a y).toReal * Z a y
  let g : X → Y → ℝ := fun a y ↦ Z a y - μ a
  have hμ_le : ∀ a : X, μ a ≤ infoCapacity W := fun a ↦ by
    dsimp [μ, Z, llrTrunc]
    refine (Finset.sum_congr rfl fun y _ ↦ ?_).trans_le (hkl a)
    split_ifs with hwy
    · rfl
    · have h0 : (W a y).toReal = 0 := le_antisymm (not_lt.mp hwy) ENNReal.toReal_nonneg
      simp [h0]
  have hg_mean : ∀ a : X, ∑ y : Y, (W a y).toReal * g a y = 0 := fun a ↦ by
    dsimp [g, μ]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      (W a).sum_toReal_eq_one, one_mul, sub_self]
  have hg_var : ∀ a : X, ∑ y : Y, (W a y).toReal * (g a y) ^ 2 ≤ B ^ 2 := fun a ↦ by
    have hvar_eq :
        (∑ y : Y, (W a y).toReal * (g a y) ^ 2) =
          (∑ y : Y, (W a y).toReal * (Z a y) ^ 2) - (μ a) ^ 2 := by
      have hterm : ∀ y : Y,
          (W a y).toReal * (g a y) ^ 2 =
            (W a y).toReal * (Z a y) ^ 2 - 2 * μ a * ((W a y).toReal * Z a y) +
              (μ a) ^ 2 * (W a y).toReal := fun y ↦ by
        dsimp [g]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        (W a).sum_toReal_eq_one, mul_one]
      dsimp [μ]
      ring
    have hz_le : (∑ y : Y, (W a y).toReal * (Z a y) ^ 2) ≤ B ^ 2 := by
      calc ∑ y : Y, (W a y).toReal * (Z a y) ^ 2
          ≤ ∑ y : Y, (W a y).toReal * B ^ 2 := by
            refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_llrTrunc_le_llrBound W p_star a y) 2
        _ = B ^ 2 := by rw [← Finset.sum_mul, (W a).sum_toReal_eq_one, one_mul]
    linarith [sq_nonneg (μ a)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnd_pos : 0 < (n : ℝ) * (δ / 2) := mul_pos hn_pos (half_pos hδ)
  have hpoint : ∀ y : Fin n → Y,
      (if (dmcExtend n W x y).toReal ≤
          (2 : ℝ) ^ ((n : ℝ) * (infoCapacity W + δ / 2)) *
            (PMF.pi (fun _ : Fin n ↦ r_star) y).toReal
        then 0 else (dmcExtend n W x y).toReal) * ((n : ℝ) * (δ / 2)) ^ 2 ≤
        (dmcExtend n W x y).toReal * (∑ i : Fin n, g (x i) (y i)) ^ 2 := fun y ↦ by
    split_ifs with htyp
    · rw [zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    · push Not at htyp
      have hwn_pos : 0 < (dmcExtend n W x y).toReal :=
        lt_of_le_of_lt (mul_nonneg (Real.rpow_nonneg (by norm_num) _) ENNReal.toReal_nonneg) htyp
      have hprod_w : 0 < ∏ i : Fin n, (W (x i) (y i)).toReal := by
        simpa [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod] using hwn_pos
      have hw_pos : ∀ i : Fin n, 0 < (W (x i) (y i)).toReal :=
        pos_of_prod_pos_fin (fun _ ↦ ENNReal.toReal_nonneg) hprod_w
      have hr_pos : ∀ i : Fin n, 0 < (r_star (y i)).toReal := fun i ↦ hpos (x i) (y i) (hw_pos i)
      have hrn_pos : 0 < (PMF.pi (fun _ : Fin n ↦ r_star) y).toReal := by
        rw [PMF.pi_apply, ENNReal.toReal_prod]
        exact Finset.prod_pos fun i _ ↦ hr_pos i
      have hratio_gt : (2 : ℝ) ^ ((n : ℝ) * (infoCapacity W + δ / 2)) <
          (dmcExtend n W x y).toReal / (PMF.pi (fun _ : Fin n ↦ r_star) y).toReal :=
        (lt_div_iff₀ hrn_pos).mpr htyp
      have hsum_z_eq : (∑ i : Fin n, Z (x i) (y i)) =
          Real.logb 2 ((dmcExtend n W x y).toReal /
            (PMF.pi (fun _ : Fin n ↦ r_star) y).toReal) := by
        rw [dmcExtend_apply, PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
          ← Finset.prod_div_distrib, Real.logb,
          Real.log_prod fun i _ ↦ (div_pos (hw_pos i) (hr_pos i)).ne', Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [Z, llrTrunc]
        split_ifs with h0
        · rw [Real.logb]
        · exact absurd (hw_pos i) h0
      have hlogb_gt : (n : ℝ) * (infoCapacity W + δ / 2) < ∑ i : Fin n, Z (x i) (y i) := by
        rw [hsum_z_eq]
        have hlt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
          (Real.rpow_pos_of_pos (by norm_num) _) hratio_gt
        rwa [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hlt
      have hsum_μ_le : (∑ i : Fin n, μ (x i)) ≤ (n : ℝ) * infoCapacity W := by
        calc ∑ i : Fin n, μ (x i)
            ≤ ∑ _i : Fin n, infoCapacity W := Finset.sum_le_sum fun i _ ↦ hμ_le (x i)
          _ = (n : ℝ) * infoCapacity W := by simp
      have hg_gt : (n : ℝ) * (δ / 2) < ∑ i : Fin n, g (x i) (y i) := by
        have hsub : (∑ i : Fin n, g (x i) (y i)) =
            (∑ i : Fin n, Z (x i) (y i)) - ∑ i : Fin n, μ (x i) := by
          dsimp [g]
          rw [Finset.sum_sub_distrib]
        linarith
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnd_pos.le hg_gt.le 2) hwn_pos.le
  have hvar_sum :
      (∑ y : Fin n → Y, (dmcExtend n W x y).toReal * (∑ i : Fin n, g (x i) (y i)) ^ 2) ≤
        (n : ℝ) * B ^ 2 := by
    rw [dmcExtend_apply,
      sum_pi_centered_sq_eq n (fun i ↦ W (x i)) (fun i y ↦ g (x i) y) fun i ↦ hg_mean (x i)]
    calc ∑ i : Fin n, ∑ y : Y, (W (x i) y).toReal * (g (x i) y) ^ 2
        ≤ ∑ _i : Fin n, B ^ 2 := Finset.sum_le_sum fun i _ ↦ hg_var (x i)
      _ = (n : ℝ) * B ^ 2 := by simp
  have htot := (Finset.sum_le_sum fun y _ ↦ hpoint y).trans hvar_sum
  rw [← Finset.sum_mul] at htot
  have hdiv := (le_div_iff₀ (sq_pos_of_pos hnd_pos)).mpr htot
  refine hdiv.trans_eq ?_
  field_simp [hn_pos.ne', hδ.ne']
  ring

private lemma exists_le_of_pmf_expectation_le {α : Type*} [Fintype α] (μ : PMF α) {f : α → ℝ}
    {B : ℝ} (hle : ∑ a : α, (μ a).toReal * f a ≤ B) : ∃ a : α, f a ≤ B := by
  by_contra hall
  push Not at hall
  obtain ⟨a₀, ha₀⟩ := μ.support_nonempty
  have ha₀_pos : 0 < (μ a₀).toReal :=
    ENNReal.toReal_pos ((μ.mem_support_iff a₀).mp ha₀) (μ.apply_ne_top a₀)
  have hstrict : ∑ a : α, (μ a).toReal * B < ∑ a : α, (μ a).toReal * f a :=
    Finset.sum_lt_sum (fun a _ ↦ mul_le_mul_of_nonneg_left (hall a).le ENNReal.toReal_nonneg)
      ⟨a₀, Finset.mem_univ a₀, mul_lt_mul_of_pos_left (hall a₀) ha₀_pos⟩
  rw [← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul] at hstrict
  linarith

/-- **Output typical-set majorization bound**: for any capacity-achieving input distribution
`p_star ∈ optimalInputSet W` and `0 < δ`, there exists `B ≥ 1` (depending only on `W` and
`p_star`) such that for every `1 ≤ n`, every input distribution `Q : PMF (Fin n → X)`, and
every output event `E : Finset (Fin n → Y)`, `channelBlockProb W Q E` is bounded above by
$2^{n(C(W) + \delta / 2)} (p^* W)^{\otimes n}(E) + 4 B^2 / (n \delta^2)$. -/
theorem exists_channelBlockProb_le_output_typical {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {p_star : PMF X} (hp : p_star ∈ optimalInputSet W)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (n : ℕ), 1 ≤ n →
      ∀ (Q : PMF (Fin n → X)) (E : Finset (Fin n → Y)),
        channelBlockProb W Q E ≤
          (2 : ℝ) ^ ((n : ℝ) * (infoCapacity W + δ / 2)) *
            (∑ y ∈ E, (PMF.pi (fun _ : Fin n ↦ channelOutputPMF p_star W) y).toReal) +
            4 * B ^ 2 / ((n : ℝ) * δ ^ 2) := by
  classical
  refine ⟨llrBound W p_star, one_le_llrBound W p_star, fun n hn Q E ↦ ?_⟩
  let r_n : PMF (Fin n → Y) := PMF.pi fun _ : Fin n ↦ channelOutputPMF p_star W
  let C_th : ℝ := (2 : ℝ) ^ ((n : ℝ) * (infoCapacity W + δ / 2))
  have hC_pos : 0 < C_th := Real.rpow_pos_of_pos (by norm_num) _
  have hx_bound : ∀ x : Fin n → X,
      (∑ y ∈ E, (dmcExtend n W x y).toReal) ≤
        C_th * (∑ y ∈ E, (r_n y).toReal) + 4 * llrBound W p_star ^ 2 / ((n : ℝ) * δ ^ 2) := by
    intro x
    let g₂ : (Fin n → Y) → ℝ := fun y ↦
      if (dmcExtend n W x y).toReal ≤ C_th * (r_n y).toReal then 0 else (dmcExtend n W x y).toReal
    have hg₂_nn : ∀ y : Fin n → Y, 0 ≤ g₂ y := fun y ↦ by
      by_cases h : (dmcExtend n W x y).toReal ≤ C_th * (r_n y).toReal
      · simp only [g₂, h, ↓reduceIte, le_rfl]
      · simp only [g₂, h, ↓reduceIte]; exact ENNReal.toReal_nonneg
    have hpt : ∀ y ∈ E, (dmcExtend n W x y).toReal ≤ C_th * (r_n y).toReal + g₂ y := fun y _ ↦ by
      by_cases h : (dmcExtend n W x y).toReal ≤ C_th * (r_n y).toReal
      · simp only [g₂, h, ↓reduceIte]; linarith
      · simp only [g₂, h, ↓reduceIte]
        linarith [mul_nonneg hC_pos.le (ENNReal.toReal_nonneg (a := r_n y))]
    calc ∑ y ∈ E, (dmcExtend n W x y).toReal
        ≤ ∑ y ∈ E, (C_th * (r_n y).toReal + g₂ y) := Finset.sum_le_sum hpt
      _ = C_th * (∑ y ∈ E, (r_n y).toReal) + ∑ y ∈ E, g₂ y := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ C_th * (∑ y ∈ E, (r_n y).toReal) + ∑ y : Fin n → Y, g₂ y :=
          add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
            fun y _ _ ↦ hg₂_nn y) _
      _ ≤ C_th * (∑ y ∈ E, (r_n y).toReal) + 4 * llrBound W p_star ^ 2 / ((n : ℝ) * δ ^ 2) :=
          add_le_add_right (dmcExtend_nontypical_sum_le W hp hδ hn x) _
  rw [channelBlockProb_eq_sum]
  calc ∑ x : Fin n → X, (Q x).toReal * ∑ y ∈ E, (dmcExtend n W x y).toReal
      ≤ ∑ x : Fin n → X, (Q x).toReal *
          (C_th * (∑ y ∈ E, (r_n y).toReal) + 4 * llrBound W p_star ^ 2 / ((n : ℝ) * δ ^ 2)) :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hx_bound x) ENNReal.toReal_nonneg
    _ = C_th * (∑ y ∈ E, (r_n y).toReal) + 4 * llrBound W p_star ^ 2 / ((n : ℝ) * δ ^ 2) := by
        rw [← Finset.sum_mul, Q.sum_toReal_eq_one, one_mul]

/-- **Empirical soft-covering lemma**: for any capacity-achieving input distribution
`p_star ∈ optimalInputSet W` and `0 < δ`, there exists `B ≥ 1` (depending only on `W` and
`p_star`) such that for every `1 ≤ n`, `1 ≤ M`, and `Q : PMF (Fin n → X)`, some `M`-tuple
`u : Fin M → (Fin n → X)` has empirical output distribution within $\ell_1$ distance
$\sqrt{2^{n(C(W) + \delta / 2)} / M} + 8 B^2 / (n \delta^2)$ of
`channelOutputPMF Q (dmcExtend n W)`. -/
theorem exists_empirical_soft_covering {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {p_star : PMF X} (hp : p_star ∈ optimalInputSet W)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (n M : ℕ), 1 ≤ n → ∀ (hM : 1 ≤ M), ∀ Q : PMF (Fin n → X),
      ∃ u : Fin M → (Fin n → X),
        pmfL1Dist
          (channelOutputPMF
            ((uniformFinsetPMF Finset.univ ⟨⟨0, hM⟩, Finset.mem_univ _⟩).map u)
            (dmcExtend n W))
          (channelOutputPMF Q (dmcExtend n W)) ≤
          Real.sqrt ((2 : ℝ) ^ ((n : ℝ) * (infoCapacity W + δ / 2)) / (M : ℝ)) +
            8 * B ^ 2 / ((n : ℝ) * δ ^ 2) := by
  classical
  refine ⟨llrBound W p_star, one_le_llrBound W p_star, fun n M hn hM Q ↦ ?_⟩
  have hM_pos_nat : 0 < M := hM
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM_pos_nat
  let r_star : PMF Y := channelOutputPMF p_star W
  let r_n : PMF (Fin n → Y) := PMF.pi fun _ : Fin n ↦ r_star
  let B : ℝ := llrBound W p_star
  let C_th : ℝ := (2 : ℝ) ^ ((n : ℝ) * (infoCapacity W + δ / 2))
  have hC_pos : 0 < C_th := Real.rpow_pos_of_pos (by norm_num) _
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos_nat
  let g₁ : (Fin n → X) → (Fin n → Y) → ℝ := fun x y ↦
    if (dmcExtend n W x y).toReal ≤ C_th * (r_n y).toReal then (dmcExtend n W x y).toReal else 0
  let g₂ : (Fin n → X) → (Fin n → Y) → ℝ := fun x y ↦
    if (dmcExtend n W x y).toReal ≤ C_th * (r_n y).toReal then 0 else (dmcExtend n W x y).toReal
  have hg_sum : ∀ x y, g₁ x y + g₂ x y = (dmcExtend n W x y).toReal := fun x y ↦ by
    by_cases h : (dmcExtend n W x y).toReal ≤ C_th * (r_n y).toReal
    · simp only [g₁, g₂, h, ↓reduceIte, add_zero]
    · simp only [g₁, g₂, h, ↓reduceIte, zero_add]
  have hg₁_nn : ∀ x y, 0 ≤ g₁ x y := fun x y ↦ by
    by_cases h : (dmcExtend n W x y).toReal ≤ C_th * (r_n y).toReal
    · simp only [g₁, h, ↓reduceIte]; exact ENNReal.toReal_nonneg
    · simp only [g₁, h, ↓reduceIte, le_rfl]
  have hg₁_le_w : ∀ x y, g₁ x y ≤ (dmcExtend n W x y).toReal := fun x y ↦ by
    by_cases h : (dmcExtend n W x y).toReal ≤ C_th * (r_n y).toReal
    · simp only [g₁, h, ↓reduceIte, le_refl]
    · simp only [g₁, h, ↓reduceIte]; exact ENNReal.toReal_nonneg
  have hg₁_le_r : ∀ x y, g₁ x y ≤ C_th * (r_n y).toReal := fun x y ↦ by
    by_cases h : (dmcExtend n W x y).toReal ≤ C_th * (r_n y).toReal
    · simp only [g₁, h, ↓reduceIte]
    · simp only [g₁, h, ↓reduceIte]; exact mul_nonneg hC_pos.le ENNReal.toReal_nonneg
  have hg₂_nn : ∀ x y, 0 ≤ g₂ x y := fun x y ↦ by
    by_cases h : (dmcExtend n W x y).toReal ≤ C_th * (r_n y).toReal
    · simp only [g₂, h, ↓reduceIte, le_rfl]
    · simp only [g₂, h, ↓reduceIte]; exact ENNReal.toReal_nonneg
  have hg₂_sum_le : ∀ x : Fin n → X,
      ∑ y : Fin n → Y, g₂ x y ≤ 4 * B ^ 2 / ((n : ℝ) * δ ^ 2) := fun x ↦
    dmcExtend_nontypical_sum_le W hp hδ hn x
  let Q_hat : (Fin M → (Fin n → X)) → PMF (Fin n → X) := fun u ↦
    (uniformFinsetPMF Finset.univ Finset.univ_nonempty).map u
  have hQ_hat_out : ∀ (u : Fin M → (Fin n → X)) (y : Fin n → Y),
      (channelOutputPMF (Q_hat u) (dmcExtend n W) y).toReal =
        (∑ m : Fin M, (dmcExtend n W (u m) y).toReal) / (M : ℝ) := fun u y ↦ by
    have hbind : channelOutputPMF (Q_hat u) (dmcExtend n W) y =
        ∑ m : Fin M, (M : ℝ≥0∞)⁻¹ * dmcExtend n W (u m) y := by
      dsimp only [Q_hat]
      rw [channelOutputPMF_def, PMF.bind_map, PMF.bind_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [uniformFinsetPMF_apply]
      simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin]
      rfl
    rw [hbind, ENNReal.toReal_sum fun m _ ↦
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hM_pos_nat.ne'))
        ((dmcExtend n W (u m)).apply_ne_top y)]
    simp_rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← div_eq_inv_mul]
    rw [← Finset.sum_div]
  let μ₁ : (Fin n → Y) → ℝ := fun y ↦ ∑ x : Fin n → X, (Q x).toReal * g₁ x y
  let Δ₁ : (Fin M → (Fin n → X)) → (Fin n → Y) → ℝ := fun u y ↦
    (∑ m : Fin M, g₁ (u m) y) / (M : ℝ) - μ₁ y
  let Δ₂ : (Fin M → (Fin n → X)) → (Fin n → Y) → ℝ := fun u y ↦
    (∑ m : Fin M, g₂ (u m) y) / (M : ℝ) - ∑ x : Fin n → X, (Q x).toReal * g₂ x y
  have hL1_split : ∀ u : Fin M → (Fin n → X),
      pmfL1Dist (channelOutputPMF (Q_hat u) (dmcExtend n W))
        (channelOutputPMF Q (dmcExtend n W)) ≤
        (∑ y : Fin n → Y, |Δ₁ u y|) + (∑ y : Fin n → Y, |Δ₂ u y|) := fun u ↦ by
    rw [pmfL1Dist_def, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [hQ_hat_out u y, toReal_channelOutputPMF_apply]
    have hsum_m : (∑ m : Fin M, (dmcExtend n W (u m) y).toReal) =
        (∑ m : Fin M, g₁ (u m) y) + ∑ m : Fin M, g₂ (u m) y := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ (hg_sum (u m) y).symm
    have hsum_x : (∑ x : Fin n → X, (Q x).toReal * (dmcExtend n W x y).toReal) =
        (∑ x : Fin n → X, (Q x).toReal * g₁ x y) +
          ∑ x : Fin n → X, (Q x).toReal * g₂ x y := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [← mul_add, hg_sum x y]
    have hdiff :
        (∑ m : Fin M, (dmcExtend n W (u m) y).toReal) / (M : ℝ) -
          ∑ x : Fin n → X, (Q x).toReal * (dmcExtend n W x y).toReal =
          Δ₁ u y + Δ₂ u y := by
      dsimp only [Δ₁, Δ₂, μ₁]
      rw [hsum_m, hsum_x, add_div]
      ring
    rw [hdiff]
    exact abs_add_le _ _
  have hΔ₂_bound : ∀ u : Fin M → (Fin n → X),
      ∑ y : Fin n → Y, |Δ₂ u y| ≤ 8 * B ^ 2 / ((n : ℝ) * δ ^ 2) := fun u ↦ by
    have hterm : ∀ y : Fin n → Y,
        |Δ₂ u y| ≤ (∑ m : Fin M, g₂ (u m) y) / (M : ℝ) + ∑ x : Fin n → X, (Q x).toReal * g₂ x y :=
      fun y ↦ by
        dsimp [Δ₂]
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun m _ ↦ hg₂_nn (u m) y) hM_pos.le),
          abs_of_nonneg (Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hg₂_nn x y))]
    have hs1 : (∑ y : Fin n → Y, (∑ m : Fin M, g₂ (u m) y) / (M : ℝ)) ≤
        4 * B ^ 2 / ((n : ℝ) * δ ^ 2) := by
      rw [← Finset.sum_div, Finset.sum_comm]
      calc (∑ m : Fin M, ∑ y : Fin n → Y, g₂ (u m) y) / (M : ℝ)
          ≤ (∑ _m : Fin M, (4 * B ^ 2 / ((n : ℝ) * δ ^ 2))) / (M : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ ↦ hg₂_sum_le (u m)) hM_pos.le
        _ = 4 * B ^ 2 / ((n : ℝ) * δ ^ 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact mul_div_cancel_left₀ _ hM_pos.ne'
    have hs2 : (∑ y : Fin n → Y, ∑ x : Fin n → X, (Q x).toReal * g₂ x y) ≤
        4 * B ^ 2 / ((n : ℝ) * δ ^ 2) := by
      rw [Finset.sum_comm]
      calc ∑ x : Fin n → X, ∑ y : Fin n → Y, (Q x).toReal * g₂ x y
          = ∑ x : Fin n → X, (Q x).toReal * (∑ y : Fin n → Y, g₂ x y) :=
            Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ x : Fin n → X, (Q x).toReal * (4 * B ^ 2 / ((n : ℝ) * δ ^ 2)) :=
            Finset.sum_le_sum fun x _ ↦
              mul_le_mul_of_nonneg_left (hg₂_sum_le x) ENNReal.toReal_nonneg
        _ = 4 * B ^ 2 / ((n : ℝ) * δ ^ 2) := by
            rw [← Finset.sum_mul, Q.sum_toReal_eq_one, one_mul]
    calc ∑ y : Fin n → Y, |Δ₂ u y|
        ≤ ∑ y : Fin n → Y,
            ((∑ m : Fin M, g₂ (u m) y) / (M : ℝ) + ∑ x : Fin n → X, (Q x).toReal * g₂ x y) :=
          Finset.sum_le_sum fun y _ ↦ hterm y
      _ = (∑ y : Fin n → Y, (∑ m : Fin M, g₂ (u m) y) / (M : ℝ)) +
            (∑ y : Fin n → Y, ∑ x : Fin n → X, (Q x).toReal * g₂ x y) := Finset.sum_add_distrib
      _ ≤ 4 * B ^ 2 / ((n : ℝ) * δ ^ 2) + 4 * B ^ 2 / ((n : ℝ) * δ ^ 2) := add_le_add hs1 hs2
      _ = 8 * B ^ 2 / ((n : ℝ) * δ ^ 2) := by ring
  let S_pos : Finset (Fin n → Y) := Finset.univ.filter fun y ↦ 0 < (r_n y).toReal
  have hS_sum : ∑ y ∈ S_pos, (r_n y).toReal = 1 := by
    rw [← r_n.sum_toReal_eq_one]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy ↦ ?_
    rw [Finset.mem_filter] at hy
    exact le_antisymm (not_lt.mp fun hlt ↦ hy ⟨Finset.mem_univ y, hlt⟩) ENNReal.toReal_nonneg
  have hΔ₁_supp : ∀ u : Fin M → (Fin n → X),
      ∑ y : Fin n → Y, |Δ₁ u y| = ∑ y ∈ S_pos, |Δ₁ u y| := fun u ↦ by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy ↦ ?_
    rw [Finset.mem_filter] at hy
    have hr0 : (r_n y).toReal = 0 :=
      le_antisymm (not_lt.mp fun hlt ↦ hy ⟨Finset.mem_univ y, hlt⟩) ENNReal.toReal_nonneg
    have hg0 : ∀ x : Fin n → X, g₁ x y = 0 := fun x ↦
      le_antisymm ((hg₁_le_r x y).trans_eq (by rw [hr0, mul_zero])) (hg₁_nn x y)
    dsimp only [Δ₁, μ₁]
    simp_rw [hg0]
    simp
  have hcs : ∀ u : Fin M → (Fin n → X),
      (∑ y ∈ S_pos, |Δ₁ u y|) ^ 2 ≤ ∑ y ∈ S_pos, (Δ₁ u y) ^ 2 / (r_n y).toReal := fun u ↦ by
    have h := Finset.sq_sum_div_le_sum_sq_div S_pos (fun y ↦ |Δ₁ u y|)
      (fun y hy ↦ (Finset.mem_filter.mp hy).2)
    rw [hS_sum, div_one] at h
    simpa only [sq_abs] using h
  let codePMF : PMF (Fin M → (Fin n → X)) := PMF.pi fun _ : Fin M ↦ Q
  have hvar_y : ∀ y : Fin n → Y,
      (∑ u : Fin M → (Fin n → X), (codePMF u).toReal * (Δ₁ u y) ^ 2) ≤
        C_th * (r_n y).toReal * (channelOutputPMF Q (dmcExtend n W) y).toReal / (M : ℝ) :=
    fun y ↦ by
    let h_y : (Fin n → X) → ℝ := fun x ↦ g₁ x y - μ₁ y
    have hh_mean : ∑ x : Fin n → X, (Q x).toReal * h_y x = 0 := by
      dsimp [h_y, μ₁]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Q.sum_toReal_eq_one,
        one_mul, sub_self]
    have hΔ_eq : ∀ u : Fin M → (Fin n → X),
        (Δ₁ u y) ^ 2 = (∑ m : Fin M, h_y (u m)) ^ 2 / (M : ℝ) ^ 2 := fun u ↦ by
      have hlin : (∑ m : Fin M, g₁ (u m) y) / (M : ℝ) - μ₁ y =
          (∑ m : Fin M, h_y (u m)) / (M : ℝ) := by
        dsimp [h_y]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hM_pos.ne']
      dsimp [Δ₁]
      rw [hlin, div_pow]
    have hexp_sq :
        (∑ u : Fin M → (Fin n → X), (codePMF u).toReal * (Δ₁ u y) ^ 2) =
          (∑ x : Fin n → X, (Q x).toReal * (h_y x) ^ 2) / (M : ℝ) := by
      simp_rw [hΔ_eq, ← mul_div_assoc, ← Finset.sum_div]
      rw [sum_pi_centered_sq_eq M (fun _ ↦ Q) (fun _ x ↦ h_y x) (fun _ ↦ hh_mean)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [sq, mul_div_mul_left _ _ hM_pos.ne']
    have hvar_le : (∑ x : Fin n → X, (Q x).toReal * (h_y x) ^ 2) ≤
        ∑ x : Fin n → X, (Q x).toReal * g₁ x y ^ 2 := by
      have hvar_id :
          (∑ x : Fin n → X, (Q x).toReal * (h_y x) ^ 2) =
            (∑ x : Fin n → X, (Q x).toReal * g₁ x y ^ 2) - (μ₁ y) ^ 2 := by
        have ht : ∀ x : Fin n → X,
            (Q x).toReal * (h_y x) ^ 2 =
              (Q x).toReal * g₁ x y ^ 2 - 2 * μ₁ y * ((Q x).toReal * g₁ x y) +
                (μ₁ y) ^ 2 * (Q x).toReal := fun x ↦ by
          dsimp [h_y]
          ring
        simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Q.sum_toReal_eq_one, mul_one]
        dsimp [μ₁]
        ring
      linarith [sq_nonneg (μ₁ y)]
    have hg1_sq : (∑ x : Fin n → X, (Q x).toReal * g₁ x y ^ 2) ≤
        C_th * (r_n y).toReal * (channelOutputPMF Q (dmcExtend n W) y).toReal := by
      rw [toReal_channelOutputPMF_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hsq : g₁ x y ^ 2 ≤ C_th * (r_n y).toReal * (dmcExtend n W x y).toReal := by
        rw [sq]
        exact mul_le_mul (hg₁_le_r x y) (hg₁_le_w x y) (hg₁_nn x y)
          (mul_nonneg hC_pos.le ENNReal.toReal_nonneg)
      calc (Q x).toReal * g₁ x y ^ 2
          ≤ (Q x).toReal * (C_th * (r_n y).toReal * (dmcExtend n W x y).toReal) :=
            mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
        _ = C_th * (r_n y).toReal * ((Q x).toReal * (dmcExtend n W x y).toReal) := by ring
    rw [hexp_sq]
    exact div_le_div_of_nonneg_right (hvar_le.trans hg1_sq) hM_pos.le
  have hexp_sq_le :
      (∑ u : Fin M → (Fin n → X), (codePMF u).toReal * (∑ y ∈ S_pos, |Δ₁ u y|) ^ 2) ≤
        C_th / (M : ℝ) := by
    calc ∑ u : Fin M → (Fin n → X), (codePMF u).toReal * (∑ y ∈ S_pos, |Δ₁ u y|) ^ 2
        ≤ ∑ u : Fin M → (Fin n → X),
            (codePMF u).toReal * (∑ y ∈ S_pos, (Δ₁ u y) ^ 2 / (r_n y).toReal) :=
          Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hcs u) ENNReal.toReal_nonneg
      _ = ∑ y ∈ S_pos,
            (∑ u : Fin M → (Fin n → X), (codePMF u).toReal * (Δ₁ u y) ^ 2) / (r_n y).toReal := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          simp_rw [← mul_div_assoc]
          rw [← Finset.sum_div]
      _ ≤ ∑ y ∈ S_pos,
            (C_th * (r_n y).toReal * (channelOutputPMF Q (dmcExtend n W) y).toReal / (M : ℝ)) /
              (r_n y).toReal := by
          refine Finset.sum_le_sum fun y hy ↦ div_le_div_of_nonneg_right (hvar_y y)
            (Finset.mem_filter.mp hy).2.le
      _ = ∑ y ∈ S_pos, C_th * (channelOutputPMF Q (dmcExtend n W) y).toReal / (M : ℝ) := by
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          have hr_ne : (r_n y).toReal ≠ 0 := (Finset.mem_filter.mp hy).2.ne'
          field_simp [hr_ne, hM_pos.ne']
      _ ≤ ∑ y : Fin n → Y, C_th * (channelOutputPMF Q (dmcExtend n W) y).toReal / (M : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
            div_nonneg (mul_nonneg hC_pos.le ENNReal.toReal_nonneg) hM_pos.le
      _ = C_th / (M : ℝ) := by
          rw [← Finset.sum_div, ← Finset.mul_sum,
            (channelOutputPMF Q (dmcExtend n W)).sum_toReal_eq_one, mul_one]
  have hjensen :
      (∑ u : Fin M → (Fin n → X), (codePMF u).toReal * (∑ y : Fin n → Y, |Δ₁ u y|)) ^ 2 ≤
        C_th / (M : ℝ) := by
    simp_rw [hΔ₁_supp]
    have hcs_j := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M → (Fin n → X)))
      (fun u ↦ Real.sqrt (codePMF u).toReal)
      (fun u ↦ Real.sqrt (codePMF u).toReal * ∑ y ∈ S_pos, |Δ₁ u y|)
    have h1 : ∀ u : Fin M → (Fin n → X),
        Real.sqrt (codePMF u).toReal * (Real.sqrt (codePMF u).toReal * ∑ y ∈ S_pos, |Δ₁ u y|) =
          (codePMF u).toReal * ∑ y ∈ S_pos, |Δ₁ u y| := fun u ↦ by
      rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
    have h2 : (∑ u : Fin M → (Fin n → X), Real.sqrt (codePMF u).toReal ^ 2) = 1 := by
      simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg, codePMF.sum_toReal_eq_one]
    have h3 : ∀ u : Fin M → (Fin n → X),
        (Real.sqrt (codePMF u).toReal * ∑ y ∈ S_pos, |Δ₁ u y|) ^ 2 =
          (codePMF u).toReal * (∑ y ∈ S_pos, |Δ₁ u y|) ^ 2 := fun u ↦ by
      rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    simp_rw [h1, h2, one_mul, h3] at hcs_j
    exact hcs_j.trans hexp_sq_le
  have hexp_l1 :
      (∑ u : Fin M → (Fin n → X), (codePMF u).toReal * (∑ y : Fin n → Y, |Δ₁ u y|)) ≤
        Real.sqrt (C_th / (M : ℝ)) :=
    Real.le_sqrt_of_sq_le hjensen
  obtain ⟨u, hu⟩ := exists_le_of_pmf_expectation_le codePMF hexp_l1
  exact ⟨u, (hL1_split u).trans (add_le_add hu (hΔ₂_bound u))⟩

end SoftCovering

/-! ### Strong converse for identification via discrete memoryless channels -/

section StrongConverse

private lemma nat_mul_succ_le_two_pow : ∀ A q : ℕ, A + 3 ≤ q → A * (q + 1) ≤ 2 ^ q := by
  have hbase : ∀ A : ℕ, A * (A + 4) ≤ 2 ^ (A + 3) := by
    intro A
    induction A with
    | zero => norm_num
    | succ A ih =>
        have hlin : 2 * A + 5 ≤ 2 ^ (A + 3) := by
          clear ih
          induction A with
          | zero => norm_num
          | succ A ih2 =>
              have hpow : 2 ≤ 2 ^ (A + 3) := by
                simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 1 ≤ A + 3)
              rw [show A + 1 + 3 = (A + 3) + 1 by omega, pow_succ]
              linarith [ih2, hpow]
        rw [show A + 1 + 3 = (A + 3) + 1 by omega, pow_succ]
        nlinarith
  intro A q hq
  induction q, hq using Nat.le_induction with
  | base =>
      simpa only [show A + 3 + 1 = A + 4 by omega] using hbase A
  | succ q hq ih =>
      rw [pow_succ]
      nlinarith

private lemma exists_two_mul_card_mul_le_rpow (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 2 * (K : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (δ / 4)) := by
  let k : ℕ := ⌈4 / δ⌉₊
  have hk_pos : 1 ≤ k := Nat.ceil_pos.mpr (div_pos (by norm_num) hδ)
  have hk_bound : 1 ≤ (k : ℝ) * (δ / 4) := by
    have h1 : 4 / δ ≤ (k : ℝ) := Nat.le_ceil _
    have h2 : 4 ≤ (k : ℝ) * δ := (div_le_iff₀ hδ).mp h1
    linarith
  let A : ℕ := 2 * K * k
  refine ⟨k * (A + 3), fun n hn ↦ ?_⟩
  let q : ℕ := n / k
  have hq_ge : A + 3 ≤ q := (Nat.le_div_iff_mul_le hk_pos).mpr (by simpa [Nat.mul_comm] using hn)
  have hn_lt : n < k * (q + 1) := Nat.lt_mul_div_succ n hk_pos
  have hkq_le : k * q ≤ n := Nat.mul_div_le n k
  have hnat : 2 * K * n ≤ 2 ^ q := by
    calc 2 * K * n
        ≤ 2 * K * (k * (q + 1)) := Nat.mul_le_mul_left _ hn_lt.le
      _ = A * (q + 1) := by dsimp [A]; ring
      _ ≤ 2 ^ q := nat_mul_succ_le_two_pow A q hq_ge
  have hreal : 2 * (K : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ (q : ℝ) := by
    have hcast : ((2 * K * n : ℕ) : ℝ) ≤ ((2 ^ q : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [← Real.rpow_natCast] using hcast
  have hexp : (q : ℝ) ≤ (n : ℝ) * (δ / 4) := by
    calc (q : ℝ)
        = (q : ℝ) * 1 := (mul_one _).symm
      _ ≤ (q : ℝ) * ((k : ℝ) * (δ / 4)) :=
          mul_le_mul_of_nonneg_left hk_bound (Nat.cast_nonneg q)
      _ = ((k * q : ℕ) : ℝ) * (δ / 4) := by push_cast; ring
      _ ≤ (n : ℝ) * (δ / 4) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hkq_le) (by positivity)
  exact hreal.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp)

private lemma exists_rpow_neg_lt {γ₀ δ : ℝ} (hγ₀ : 0 < γ₀) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (2 : ℝ) ^ (-(n : ℝ) * (δ / 8)) < γ₀ / 4 := by
  let m₁ : ℕ := ⌈4 / γ₀⌉₊ + 1
  let k₁ : ℕ := ⌈8 / δ⌉₊
  have hm₁_gt : 4 / γ₀ < (m₁ : ℝ) := by
    have h1 : 4 / γ₀ ≤ (⌈4 / γ₀⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈4 / γ₀⌉₊ : ℝ) < (m₁ : ℝ) := by exact_mod_cast Nat.lt_succ_self _
    linarith
  have hm₁_pow : (m₁ : ℝ) < (2 : ℝ) ^ (m₁ : ℝ) := by
    have h1 : (m₁ : ℝ) < ((2 ^ m₁ : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
    simpa [← Real.rpow_natCast] using h1
  have hk₁_bound : 1 ≤ (k₁ : ℝ) * (δ / 8) := by
    have h1 : 8 / δ ≤ (k₁ : ℝ) := Nat.le_ceil _
    have h2 : 8 ≤ (k₁ : ℝ) * δ := (div_le_iff₀ hδ).mp h1
    linarith
  refine ⟨k₁ * m₁, fun n hn ↦ ?_⟩
  have hexp : (m₁ : ℝ) ≤ (n : ℝ) * (δ / 8) := by
    calc (m₁ : ℝ)
        = (m₁ : ℝ) * 1 := (mul_one _).symm
      _ ≤ (m₁ : ℝ) * ((k₁ : ℝ) * (δ / 8)) :=
          mul_le_mul_of_nonneg_left hk₁_bound (Nat.cast_nonneg m₁)
      _ = ((k₁ * m₁ : ℕ) : ℝ) * (δ / 8) := by push_cast; ring
      _ ≤ (n : ℝ) * (δ / 8) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  have hpow_gt : 4 / γ₀ < (2 : ℝ) ^ ((n : ℝ) * (δ / 8)) :=
    hm₁_gt.trans (hm₁_pow.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      hexp))
  have hprod_one : (2 : ℝ) ^ (-(n : ℝ) * (δ / 8)) * (2 : ℝ) ^ ((n : ℝ) * (δ / 8)) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp
  have hγ₄_pos : 0 < γ₀ / 4 := by linarith
  have hmul : 1 < (2 : ℝ) ^ ((n : ℝ) * (δ / 8)) * (γ₀ / 4) := by
    have h := mul_lt_mul_of_pos_right hpow_gt hγ₄_pos
    rwa [div_mul_div_cancel₀ hγ₀.ne', div_self (by norm_num : (4 : ℝ) ≠ 0)] at h
  have hpos_neg : 0 < (2 : ℝ) ^ (-(n : ℝ) * (δ / 8)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  nlinarith

private lemma idCode_card_le_of_softCovering {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {n N M : ℕ} (hM : 1 ≤ M) (C : IDCode X Y n N)
    {lam₁ lam₂ ε : ℝ} (hC : IsIDCode W C lam₁ lam₂)
    (hcov : ∀ Q : PMF (Fin n → X), ∃ u : Fin M → (Fin n → X),
      pmfL1Dist
        (channelOutputPMF
          ((uniformFinsetPMF Finset.univ ⟨⟨0, hM⟩, Finset.mem_univ _⟩).map u)
          (dmcExtend n W))
        (channelOutputPMF Q (dmcExtend n W)) ≤ ε)
    (hsep : 2 * ε < 1 - lam₁ - lam₂) :
    N ≤ Fintype.card X ^ (n * M) := by
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  choose u hu using fun i : Fin N ↦ hcov (C.encoder i)
  have hu_inj : Function.Injective u := by
    intro i j hij
    by_contra hne
    let Qi : PMF (Fin n → X) := (uniformFinsetPMF Finset.univ Finset.univ_nonempty).map (u i)
    let Qj : PMF (Fin n → X) := (uniformFinsetPMF Finset.univ Finset.univ_nonempty).map (u j)
    have hQ_eq : Qi = Qj := by dsimp [Qi, Qj]; rw [hij]
    have h1 : |channelBlockProb W (C.encoder i) (C.decoder i) -
        channelBlockProb W Qi (C.decoder i)| ≤ ε := by
      refine (abs_channelBlockProb_sub_le_pmfL1Dist W (C.encoder i) Qi (C.decoder i)).trans ?_
      rw [pmfL1Dist_comm]
      exact hu i
    have h2 : |channelBlockProb W Qj (C.decoder i) -
        channelBlockProb W (C.encoder j) (C.decoder i)| ≤ ε :=
      (abs_channelBlockProb_sub_le_pmfL1Dist W Qj (C.encoder j) (C.decoder i)).trans (hu j)
    have h1_ub := (abs_le.mp h1).2
    have h2_ub := (abs_le.mp h2).2
    rw [← hQ_eq] at h2_ub
    have hlow := hC.one_sub_sub_le_channelBlockProb_sub hne
    linarith
  have hcard := Fintype.card_le_of_injective u hu_inj
  simpa only [Fintype.card_fin, Fintype.card_fun, ← pow_mul, Nat.mul_comm] using hcard

/-- **Strong converse for identification via discrete memoryless channels (code-size bound)**:
for any error thresholds `0 < lam₁`, `0 < lam₂` with `lam₁ + lam₂ < 1` and any `0 < δ`, there
exists `n₀ : ℕ` such that for all `n ≥ n₀`, every `(n, N, lam₁, lam₂)` identification code `C`
for `W` satisfies `(N : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) * (infoCapacity W + δ)))`. -/
theorem idCode_card_le_two_pow_two_pow {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) {lam₁ lam₂ δ : ℝ}
    (_hlam₁ : 0 < lam₁) (_hlam₂ : 0 < lam₂) (hlam : lam₁ + lam₂ < 1) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ {N : ℕ} (C : IDCode X Y n N),
      IsIDCode W C lam₁ lam₂ →
        (N : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) * (infoCapacity W + δ))) := by
  obtain ⟨p_star, hp_opt⟩ := optimalInputSet_nonempty W
  obtain ⟨B, hB1, hcov⟩ := exists_empirical_soft_covering W hp_opt hδ
  let γ₀ : ℝ := 1 - lam₁ - lam₂
  have hγ₀_pos : 0 < γ₀ := by dsimp [γ₀]; linarith
  let δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'_le : δ' ≤ δ := min_le_left δ 1
  obtain ⟨n₁, hn₁⟩ := exists_rpow_neg_lt hγ₀_pos hδ
  obtain ⟨n₃, hn₃⟩ := exists_two_mul_card_mul_le_rpow (Fintype.card X) hδ
  let n₂ : ℕ := ⌈32 * B ^ 2 / (γ₀ * δ' ^ 2)⌉₊
  have hn₂_pos : 1 ≤ n₂ := by
    refine Nat.ceil_pos.mpr ?_
    exact div_pos (by positivity) (mul_pos hγ₀_pos (sq_pos_of_pos hδ'_pos))
  refine ⟨max n₁ (max n₂ n₃), fun n hn N C hC ↦ ?_⟩
  have hn_n₁ : n₁ ≤ n := (le_max_left n₁ _).trans hn
  have hn_n₂ : n₂ ≤ n := ((le_max_left n₂ n₃).trans (le_max_right n₁ _)).trans hn
  have hn_n₃ : n₃ ≤ n := ((le_max_right n₂ n₃).trans (le_max_right n₁ _)).trans hn
  have hn_one : 1 ≤ n := hn₂_pos.trans hn_n₂
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_one
  let C_cap : ℝ := infoCapacity W
  have hC_nn : 0 ≤ C_cap := infoCapacity_nonneg W
  let M : ℕ := ⌈(2 : ℝ) ^ ((n : ℝ) * (C_cap + 3 * δ / 4))⌉₊
  have hM_one : 1 ≤ M := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
  have hM_ge : (2 : ℝ) ^ ((n : ℝ) * (C_cap + 3 * δ / 4)) ≤ (M : ℝ) := Nat.le_ceil _
  have hsqrt_le :
      Real.sqrt ((2 : ℝ) ^ ((n : ℝ) * (C_cap + δ / 2)) / (M : ℝ)) ≤
        (2 : ℝ) ^ (-(n : ℝ) * (δ / 8)) := by
    have hdiv_le :
        (2 : ℝ) ^ ((n : ℝ) * (C_cap + δ / 2)) / (M : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) * (δ / 4)) := by
      calc (2 : ℝ) ^ ((n : ℝ) * (C_cap + δ / 2)) / (M : ℝ)
          ≤ (2 : ℝ) ^ ((n : ℝ) * (C_cap + δ / 2)) /
              (2 : ℝ) ^ ((n : ℝ) * (C_cap + 3 * δ / 4)) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg (by norm_num) _)
              (Real.rpow_pos_of_pos (by norm_num) _) hM_ge
        _ = (2 : ℝ) ^ ((n : ℝ) * (C_cap + δ / 2) - (n : ℝ) * (C_cap + 3 * δ / 4)) :=
            (Real.rpow_sub (by norm_num : (0 : ℝ) < 2) _ _).symm
        _ = (2 : ℝ) ^ (-(n : ℝ) * (δ / 4)) := by congr 1; ring
    have hsq_eq : ((2 : ℝ) ^ (-(n : ℝ) * (δ / 8))) ^ 2 = (2 : ℝ) ^ (-(n : ℝ) * (δ / 4)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
    exact Real.sqrt_le_iff.mpr ⟨Real.rpow_nonneg (by norm_num) _, hdiv_le.trans_eq hsq_eq.symm⟩
  have htail_le : 8 * B ^ 2 / ((n : ℝ) * δ ^ 2) ≤ γ₀ / 4 := by
    have h1 : 32 * B ^ 2 / (γ₀ * δ' ^ 2) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hn_n₂)
    have h2 : 32 * B ^ 2 ≤ (n : ℝ) * (γ₀ * δ' ^ 2) :=
      (div_le_iff₀ (mul_pos hγ₀_pos (sq_pos_of_pos hδ'_pos))).mp h1
    have h3 : 8 * B ^ 2 / ((n : ℝ) * δ' ^ 2) ≤ γ₀ / 4 := by
      rw [div_le_div_iff₀ (mul_pos hn_pos (sq_pos_of_pos hδ'_pos)) (by norm_num : (0 : ℝ) < 4)]
      linarith
    have hδ_sq : δ' ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hδ'_pos.le hδ'_le 2
    have h4 : 8 * B ^ 2 / ((n : ℝ) * δ ^ 2) ≤ 8 * B ^ 2 / ((n : ℝ) * δ' ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hn_pos (sq_pos_of_pos hδ'_pos))
        (mul_le_mul_of_nonneg_left hδ_sq hn_pos.le)
    exact h4.trans h3
  let ε : ℝ := Real.sqrt ((2 : ℝ) ^ ((n : ℝ) * (C_cap + δ / 2)) / (M : ℝ)) +
    8 * B ^ 2 / ((n : ℝ) * δ ^ 2)
  have hsep : 2 * ε < 1 - lam₁ - lam₂ := by
    have hlt1 := hn₁ n hn_n₁
    dsimp [ε]
    change 2 * (Real.sqrt ((2 : ℝ) ^ ((n : ℝ) * (C_cap + δ / 2)) / (M : ℝ)) +
      8 * B ^ 2 / ((n : ℝ) * δ ^ 2)) < γ₀
    linarith
  have hN_nat : N ≤ 2 ^ (Fintype.card X * (n * M)) := by
    have h1 := idCode_card_le_of_softCovering W hM_one C hC (hcov n M hn_one hM_one) hsep
    have h2 : Fintype.card X ^ (n * M) ≤ 2 ^ (Fintype.card X * (n * M)) :=
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le (n * M)).trans_eq
        (pow_mul 2 (Fintype.card X) (n * M)).symm
    exact h1.trans h2
  have hM_le : (M : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * (C_cap + 3 * δ / 4)) := by
    have hceil_lt : (M : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (C_cap + 3 * δ / 4)) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg (by norm_num) _)
    have hpow_ge1 : 1 ≤ (2 : ℝ) ^ ((n : ℝ) * (C_cap + 3 * δ / 4)) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg hn_pos.le (by positivity))
    linarith
  have hcard_exp :
      (Fintype.card X : ℝ) * (n : ℝ) * (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (C_cap + δ)) := by
    have hlin := hn₃ n hn_n₃
    calc (Fintype.card X : ℝ) * (n : ℝ) * (M : ℝ)
        ≤ (Fintype.card X : ℝ) * (n : ℝ) * (2 * (2 : ℝ) ^ ((n : ℝ) * (C_cap + 3 * δ / 4))) :=
          mul_le_mul_of_nonneg_left hM_le (by positivity)
      _ = (2 * (Fintype.card X : ℝ) * (n : ℝ)) *
            (2 : ℝ) ^ ((n : ℝ) * (C_cap + 3 * δ / 4)) := by ring
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * (δ / 4)) * (2 : ℝ) ^ ((n : ℝ) * (C_cap + 3 * δ / 4)) :=
          mul_le_mul_of_nonneg_right hlin (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ ((n : ℝ) * (δ / 4) + (n : ℝ) * (C_cap + 3 * δ / 4)) :=
          (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
      _ = (2 : ℝ) ^ ((n : ℝ) * (C_cap + δ)) := by congr 1; ring
  have hN_real : (N : ℝ) ≤ (2 : ℝ) ^ ((Fintype.card X : ℝ) * (n : ℝ) * (M : ℝ)) := by
    have hcast : (N : ℝ) ≤ ((2 ^ (Fintype.card X * (n * M)) : ℕ) : ℝ) :=
      by exact_mod_cast hN_nat
    simpa [← Real.rpow_natCast, mul_assoc] using hcast
  exact hN_real.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hcard_exp)

/-- **Strong converse for maximum identification code size**: for `0 < lam₁`, `0 < lam₂` with
`lam₁ + lam₂ < 1` and `0 < δ`, eventually `(maxIDCodeSize W n lam₁ lam₂ : ℝ) ≤
(2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) * (infoCapacity W + δ)))`. -/
theorem maxIDCodeSize_le_two_pow_two_pow {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) {lam₁ lam₂ δ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam : lam₁ + lam₂ < 1) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (maxIDCodeSize W n lam₁ lam₂ : ℝ) ≤
        (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) * (infoCapacity W + δ))) := by
  obtain ⟨n₀, hn₀⟩ := idCode_card_le_two_pow_two_pow W hlam₁ hlam₂ hlam hδ
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨C, hC⟩ := exists_idCode_maxIDCodeSize W n hlam₁.le hlam₂.le hlam
  exact hn₀ n hn C hC

/-- **Strong converse for achievable identification rates**: every achievable identification rate
`R` for `W` satisfies `R ≤ infoCapacity W`. -/
theorem isAchievableIDRate_le_infoCapacity {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) {R : ℝ} (hR : IsAchievableIDRate W R) :
    R ≤ infoCapacity W :=
  le_of_isAchievableIDRate hR fun δ hδ ↦ by
    obtain ⟨n₀, hn₀⟩ :=
      idCode_card_le_two_pow_two_pow W (lam₁ := 1 / 4) (lam₂ := 1 / 4)
        (by norm_num) (by norm_num) (by norm_num) hδ
    exact ⟨1 / 4, 1 / 4, n₀, by norm_num, by norm_num, hn₀⟩

/-- **Strong converse for operational identification capacity**:
`operationalIDCapacity W ≤ infoCapacity W`. -/
theorem operationalIDCapacity_le_infoCapacity {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    operationalIDCapacity W ≤ infoCapacity W :=
  operationalIDCapacity_le_of_forall_idCode_le (infoCapacity_nonneg W) fun δ hδ ↦ by
    obtain ⟨n₀, hn₀⟩ :=
      idCode_card_le_two_pow_two_pow W (lam₁ := 1 / 4) (lam₂ := 1 / 4)
        (by norm_num) (by norm_num) (by norm_num) hδ
    exact ⟨1 / 4, 1 / 4, n₀, by norm_num, by norm_num, hn₀⟩

/-- **Non-vacuous strong-converse witness on the binary symmetric channel**: on
$\mathrm{BSC}(1/4)$ with strictly interior crossover probability $\varepsilon = 1/4 \in (0, 1/2)$,
both `infoCapacity` and `operationalIDCapacity` are strictly below $1$, and rate $R = 1$ is not
identification-achievable. -/
theorem exists_binarySymmetricChannel_id_converse_strict :
    ∃ (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1),
      0 < ε ∧ ε < 1 / 2 ∧
        0 < infoCapacity (binarySymmetricChannel ε hε0 hε1) ∧
        infoCapacity (binarySymmetricChannel ε hε0 hε1) < 1 ∧
        operationalIDCapacity (binarySymmetricChannel ε hε0 hε1) < 1 ∧
        ¬ IsAchievableIDRate (binarySymmetricChannel ε hε0 hε1) 1 := by
  have h0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have h1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
  refine ⟨1 / 4, h0, h1, by norm_num, by norm_num, ?_, ?_, ?_, fun hach ↦ ?_⟩
  · have hcap := infoCapacity_binarySymmetricChannel (1 / 4) h0 h1
    have hent_lt : Real.qaryEntropyBase 2 (1 / 4) < 1 :=
      Real.qaryEntropyBase_lt_one (by decide) h0 h1 (by norm_num)
    linarith
  · have hcap := infoCapacity_binarySymmetricChannel (1 / 4) h0 h1
    have hent_pos : 0 < Real.qaryEntropyBase 2 (1 / 4) :=
      Real.qaryEntropyBase_pos (by decide) (by norm_num) (by norm_num)
    linarith
  · have hcap := infoCapacity_binarySymmetricChannel (1 / 4) h0 h1
    have hent_pos : 0 < Real.qaryEntropyBase 2 (1 / 4) :=
      Real.qaryEntropyBase_pos (by decide) (by norm_num) (by norm_num)
    have hop := operationalIDCapacity_le_infoCapacity (binarySymmetricChannel (1 / 4) h0 h1)
    linarith
  · have hcap := infoCapacity_binarySymmetricChannel (1 / 4) h0 h1
    have hent_pos : 0 < Real.qaryEntropyBase 2 (1 / 4) :=
      Real.qaryEntropyBase_pos (by decide) (by norm_num) (by norm_num)
    linarith [isAchievableIDRate_le_infoCapacity (binarySymmetricChannel (1 / 4) h0 h1) hach]

end StrongConverse

end PaperLib.InformationTheory

end
