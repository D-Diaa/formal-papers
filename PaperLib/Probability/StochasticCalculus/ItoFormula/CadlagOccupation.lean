module

public import PaperLib.Probability.StochasticCalculus.ItoFormula.CadlagIto

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Process.Progressive

/-!
# Zero `σ²`-Weighted Occupation Time at Finite Sets for Càdlàg Semimartingales `R = X - D`

Establishes that for any càdlàg semimartingale decomposition `R = X - D` (`X` continuous Brownian
semimartingale, `D` monotone càdlàg adapted process) over a raw filtration `ℱ`, the `σ²`-weighted
occupation time of any finite set `K : Finset ℝ` on `[0, T]` vanishes `P`-almost surely.

## Main declarations

* `TauCeti.Probability.IsFilteredPreBrownianReal`
  `.ae_integral_mem_finset_mul_sq_eq_zero_of_sub_monotoneCadlag`
* `ProbabilityTheory.exists_zero_occupation_sub_monotoneCadlag_witness`

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### Section 1: Zero `σ²`-Weighted Occupation Time at Finite Points -/

section ZeroOccupation

private abbrev ll (f : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ := Function.leftLim f s

private abbrev stMeas (d : ℝ≥0 → ℝ) (hm : Monotone d) (hc : IsCadlag d) : Measure ℝ≥0 :=
  (stieltjesOfCadlagMono d hm hc).measure

private lemma nnvIic (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Set.Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma intIic {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in Set.Ioc 0 t, f s ∂nnvolume := by rw [nnvIic]

private lemma intOnIic {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    IntegrableOn f (Iic t) nnvolume ↔ IntegrableOn f (Set.Ioc 0 t) nnvolume := by
  simp only [IntegrableOn, nnvIic]

private lemma stM_Ioc_ne_top {d : ℝ≥0 → ℝ} (hm : Monotone d) (hc : IsCadlag d) (t : ℝ≥0) :
    stMeas d hm hc (Set.Ioc 0 t) ≠ ∞ := by
  rw [StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_ne_top

private lemma stM_Ioc_real {d : ℝ≥0 → ℝ} (hm : Monotone d) (hc : IsCadlag d) (t : ℝ≥0) :
    (stMeas d hm hc).real (Set.Ioc 0 t) = d t - d 0 := by
  rw [Measure.real, StieltjesFunction.measure_Ioc, stieltjesOfCadlagMono_apply,
    stieltjesOfCadlagMono_apply, ENNReal.toReal_ofReal (sub_nonneg.mpr (hm zero_le))]

private lemma msContLoc {d : ℝ≥0 → ℝ} (hd : IsCadlag d) :
    MeasurableSet {s : ℝ≥0 | d s = ll d s} :=
  measurableSet_eq_fun (measurable_of_isRightContinuous hd.isRightContinuous)
    (measurable_leftLim_of_isCadlag hd)

private lemma llLe {d : ℝ≥0 → ℝ} (hd : Monotone d) {s : ℝ≥0} (hs : 0 < s) : ll d s ≤ d s :=
  let : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩; hd.leftLim_le le_rfl

private def tentBump (u : ℝ) : ℝ := max 0 (1 - |u|)

private lemma tentBump_nonneg (u : ℝ) : 0 ≤ tentBump u := le_max_left _ _

private lemma tentBump_le_one (u : ℝ) : tentBump u ≤ 1 :=
  max_le zero_le_one (by linarith [abs_nonneg u])

private lemma tentBump_zero : tentBump 0 = 1 := by simp [tentBump]

private lemma tentBump_of_one_le {u : ℝ} (hu : 1 ≤ |u|) : tentBump u = 0 :=
  max_eq_left (by linarith)

private lemma continuous_tentBump : Continuous tentBump :=
  continuous_const.max (continuous_const.sub continuous_abs)

private def tentInt1 (u : ℝ) : ℝ := ∫ t in (0 : ℝ)..u, tentBump t

private lemma hasDerivAt_tentInt1 (u : ℝ) : HasDerivAt tentInt1 (tentBump u) u :=
  (continuous_tentBump.integral_hasStrictDerivAt 0 u).hasDerivAt

private lemma continuous_tentInt1 : Continuous tentInt1 :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_tentInt1 u).continuousAt

private lemma abs_tentInt1_le_one (u : ℝ) : |tentInt1 u| ≤ 1 := by
  have hint (a b : ℝ) : IntervalIntegrable tentBump volume a b :=
    continuous_tentBump.intervalIntegrable a b
  have hb_nonneg (a b : ℝ) (hab : a ≤ b) : 0 ≤ ∫ t in a..b, tentBump t :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ tentBump_nonneg _
  have hb_le1 (a b : ℝ) (hab : a ≤ b) : ∫ t in a..b, tentBump t ≤ b - a := by
    have h1 := intervalIntegral.integral_mono_on hab (hint a b) intervalIntegrable_const
      fun t _ ↦ tentBump_le_one t
    simpa [intervalIntegral.integral_const] using h1
  rcases le_total 0 u with hu | hu
  · dsimp only [tentInt1]; rw [abs_of_nonneg (hb_nonneg 0 u hu)]
    rcases le_total u 1 with hu1 | hu1
    · exact (hb_le1 0 u hu).trans (by linarith)
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 u)]
      have h0 : ∫ t in (1 : ℝ)..u, tentBump t = 0 :=
        (intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le hu1] at ht
          exact tentBump_of_one_le (by rw [abs_of_pos (zero_lt_one.trans_le ht.1)]; exact ht.1))
          |>.trans intervalIntegral.integral_zero
      rw [h0, add_zero]; exact (hb_le1 0 1 zero_le_one).trans (by norm_num)
  · have hneg : tentInt1 u ≤ 0 := by
      dsimp only [tentInt1]; rw [intervalIntegral.integral_symm u 0]
      exact neg_nonpos.mpr (hb_nonneg u 0 hu)
    rw [abs_of_nonpos hneg]; dsimp only [tentInt1]; rw [intervalIntegral.integral_symm u 0, neg_neg]
    rcases le_total (-1) u with hu1 | hu1
    · exact (hb_le1 u 0 hu).trans (by linarith)
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hint u (-1)) (hint (-1) 0)]
      have h0 : ∫ t in u..(-1 : ℝ), tentBump t = 0 :=
        (intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le hu1] at ht
          exact tentBump_of_one_le (by
            rw [abs_of_neg (ht.2.trans_lt (by norm_num))]; linarith [ht.2]))
          |>.trans intervalIntegral.integral_zero
      rw [h0, zero_add]; exact (hb_le1 (-1) 0 (by norm_num)).trans (by norm_num)

private def tentInt2 (u : ℝ) : ℝ := ∫ t in (0 : ℝ)..u, tentInt1 t

private lemma hasDerivAt_tentInt2 (u : ℝ) : HasDerivAt tentInt2 (tentInt1 u) u :=
  (continuous_tentInt1.integral_hasStrictDerivAt 0 u).hasDerivAt

private lemma contDiff_two_tentInt2 : ContDiff ℝ 2 tentInt2 := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_tentInt2 u).differentiableAt, ?_, ?_⟩
  · simp
  · have hd : deriv tentInt2 = tentInt1 := funext fun u ↦ (hasDerivAt_tentInt2 u).deriv
    rw [hd, show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiff_succ_iff_deriv, contDiff_zero]
    exact ⟨fun u ↦ (hasDerivAt_tentInt1 u).differentiableAt, by simp, by
      rw [show deriv tentInt1 = tentBump from funext fun u ↦ (hasDerivAt_tentInt1 u).deriv]
      exact continuous_tentBump⟩

private lemma abs_tentInt2_le (u : ℝ) : |tentInt2 u| ≤ |u| := by
  dsimp only [tentInt2]; rw [← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun t _ ↦ by
    simpa using abs_tentInt1_le_one t).trans_eq (by simp)

private def zeroOccFn (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (1 / ((n : ℝ) + 1)) ^ 2 * tentInt2 ((x - a) * ((n : ℝ) + 1))

private lemma hasDerivAt_zeroOccFn (a : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (zeroOccFn a n) ((1 / ((n : ℝ) + 1)) * tentInt1 ((x - a) * ((n : ℝ) + 1))) x := by
  have h1 : HasDerivAt (fun y ↦ (y - a) * ((n : ℝ) + 1)) ((n : ℝ) + 1) x := by
    simpa using ((hasDerivAt_id' x).sub_const a).mul_const ((n : ℝ) + 1)
  have h2 := ((hasDerivAt_tentInt2 ((x - a) * ((n : ℝ) + 1))).comp x h1).const_mul
    ((1 / ((n : ℝ) + 1)) ^ 2)
  refine h2.congr_deriv ?_; have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn]

private lemma deriv_zeroOccFn (a : ℝ) (n : ℕ) (x : ℝ) :
    deriv (zeroOccFn a n) x = (1 / ((n : ℝ) + 1)) * tentInt1 ((x - a) * ((n : ℝ) + 1)) :=
  (hasDerivAt_zeroOccFn a n x).deriv

private lemma continuous_deriv_zeroOccFn (a : ℝ) (n : ℕ) : Continuous (deriv (zeroOccFn a n)) := by
  rw [show deriv (zeroOccFn a n) = fun y ↦
      (1 / ((n : ℝ) + 1)) * tentInt1 ((y - a) * ((n : ℝ) + 1)) from funext (deriv_zeroOccFn a n)]
  exact continuous_const.mul
    (continuous_tentInt1.comp ((continuous_id.sub continuous_const).mul continuous_const))

private lemma hasDerivAt_deriv_zeroOccFn (a : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (deriv (zeroOccFn a n)) (tentBump ((x - a) * ((n : ℝ) + 1))) x := by
  rw [show deriv (zeroOccFn a n) = fun y ↦
      (1 / ((n : ℝ) + 1)) * tentInt1 ((y - a) * ((n : ℝ) + 1)) from
    funext (deriv_zeroOccFn a n)]
  have h1 : HasDerivAt (fun y ↦ (y - a) * ((n : ℝ) + 1)) ((n : ℝ) + 1) x := by
    simpa using ((hasDerivAt_id' x).sub_const a).mul_const ((n : ℝ) + 1)
  have h2 := ((hasDerivAt_tentInt1 ((x - a) * ((n : ℝ) + 1))).comp x h1).const_mul
    (1 / ((n : ℝ) + 1))
  refine h2.congr_deriv ?_; have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn]

private lemma deriv_deriv_zeroOccFn (a : ℝ) (n : ℕ) (x : ℝ) :
    deriv (deriv (zeroOccFn a n)) x = tentBump ((x - a) * ((n : ℝ) + 1)) :=
  (hasDerivAt_deriv_zeroOccFn a n x).deriv

private lemma contDiff_two_zeroOccFn (a : ℝ) (n : ℕ) : ContDiff ℝ 2 (zeroOccFn a n) :=
  contDiff_const.mul (contDiff_two_tentInt2.comp
    ((contDiff_id.sub contDiff_const).mul contDiff_const))

private lemma abs_zeroOccFn_le (a : ℝ) (n : ℕ) (x : ℝ) :
    |zeroOccFn a n x| ≤ (1 / ((n : ℝ) + 1)) * |x - a| := by
  dsimp only [zeroOccFn]
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), sq]
  refine (mul_le_mul_of_nonneg_left (abs_tentInt2_le _) (by positivity)).trans_eq ?_
  rw [abs_mul, abs_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity)]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn]

private lemma abs_deriv_zeroOccFn_le (a : ℝ) (n : ℕ) (x : ℝ) :
    |deriv (zeroOccFn a n) x| ≤ 1 / ((n : ℝ) + 1) := by
  rw [deriv_zeroOccFn, abs_mul, abs_of_nonneg (by positivity)]
  simpa using mul_le_mul_of_nonneg_left (abs_tentInt1_le_one _) (by positivity)

private lemma tendsto_deriv_deriv_zeroOccFn (a x : ℝ) :
    Tendsto (fun n ↦ deriv (deriv (zeroOccFn a n)) x) atTop
      (𝓝 (if x = a then (1 : ℝ) else 0)) := by
  simp_rw [deriv_deriv_zeroOccFn]
  by_cases h : x = a
  · subst h; simp [tentBump_zero]
  · rw [ite_eq_right h]
    have hpos : 0 < |x - a| := abs_pos.mpr (sub_ne_zero.mpr h)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / |x - a|)
    refine tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨N, fun n hn ↦ (tentBump_of_one_le ?_).symm⟩)
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity)]
    have hn' : 1 / |x - a| ≤ (n : ℝ) + 1 := by
      linarith [hN.le, show (N : ℝ) ≤ n from Nat.cast_le.mpr hn]
    calc (1 : ℝ) = |x - a| * (1 / |x - a|) := by field_simp [hpos.ne']
      _ ≤ |x - a| * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left hn' hpos.le

private lemma tendsto_zero_of_tsum_ofReal_lt_top {u : ℕ → ℝ} (hu_nn : ∀ n, 0 ≤ u n)
    (hsum : ∑' n, ENNReal.ofReal (u n) < ∞) : Tendsto u atTop (𝓝 0) := by
  refine Summable.tendsto_atTop_zero (summable_of_sum_le (c := (∑' n, ENNReal.ofReal (u n)).toReal)
    hu_nn fun F ↦ ?_)
  have hle : ∑ n ∈ F, ENNReal.ofReal (u n) ≤ ∑' n, ENNReal.ofReal (u n) := sum_le_tsum F
  rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hu_nn n)] at hle
  exact (ENNReal.ofReal_le_iff_le_toReal hsum.ne).mp hle

private lemma ae_integral_eq_mul_sq_eq_zero_of_sub_monotoneCadlag
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X D R σ b : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (a : ℝ) {T : ℝ≥0}
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hD_mono : ∀ ω, Monotone (fun t ↦ D t ω)) (hD_cad : ∀ ω, IsCadlag (fun t ↦ D t ω))
    (hR_sa : StronglyAdapted ℱ R) (hR_cad : ∀ ω, IsCadlag (fun t ↦ R t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hR : ∀ᵐ ω ∂P, ∀ t ≤ T, R t ω = X t ω - D t ω)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + hW.localItoIntegral σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∫ s in Iic T, (if R s ω = a then (σ s ω) ^ 2 else 0) ∂nnvolume = 0 := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let r0 : ℝ≥0 → Ω → ℝ := 0
  have hr0_prog : IsStronglyProgressive ℱ r0 := fun _ ↦ stronglyMeasurable_const
  have hr0_int : ∀ᵐ ω ∂P, ∀ S : ℝ≥0, IntegrableOn (fun s ↦ r0 s ω) (Iic S) nnvolume :=
    .of_forall fun _ _ ↦ integrableOn_zero
  have hdisc0 (s : ℝ≥0) (ω : Ω) : disc r0 s ω = 1 := by
    rw [disc_apply]; simp [r0]
  have hito (n : ℕ) := hW.discounted_ito_formula_contDiff_sub_monotoneCadlag hc
    (contDiff_two_zeroOccFn a n) (T := T) hX_cont hD_mono hD_cad hR_sa hR_cad hr0_prog hr0_int
    hσ hb hR hX
  obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ := hσ.exists_isLocalizingSequence_brownianIntegrable
  let σ_k (k : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ τ k ω then σ s ω else 0
  let H_n (n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
    disc r0 s ω * deriv (zeroOccFn a n) (leftLimProcess R s ω) * σ s ω
  let H_nk (n k : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
    deriv (zeroOccFn a n) (predictableLeftSample R s ω) * σ_k k s ω
  have hH_loc (n : ℕ) : LocallyBrownianIntegrable ℱ P (H_n n) :=
    locallyBrownianIntegrable_disc_mul_leftLim_comp
      ((contDiff_two_zeroOccFn a n).of_le (by norm_num)) hr0_prog hr0_int hR_sa hR_cad hσ
  have hH_nk_bi (n k : ℕ) : BrownianIntegrable ℱ P (H_nk n k) := by
    have hsm : IsStronglyPredictable ℱ (H_nk n k) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact ((continuous_deriv_zeroOccFn a n).stronglyMeasurable.comp_measurable
        (isStronglyPredictable_predictableLeftSample hR_sa).measurable).mul
        (hτ_bi k).isStronglyPredictable
    refine ⟨hsm, fun S ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    have hm := (hτ_bi k).memLp S
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] at hm
    refine (hm.const_mul (1 / ((n : ℝ) + 1))).mono
      ((hsm.mono ℱ.predictable_le_prod).aestronglyMeasurable) (.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, H_nk]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
    exact mul_le_mul_of_nonneg_right (abs_deriv_zeroOccFn_le a n _) (abs_nonneg _)
  have hM_nk_lim (k : ℕ) :
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ hW.itoIntegral (H_nk n k) T ω) atTop (𝓝 0) := by
    have hE_int : Integrable (fun p : ℝ≥0 × Ω ↦ (σ_k k p.1 p.2) ^ 2) ((timeMeasure T).prod P) :=
      ((hτ_bi k).memLp_timeMeasure T).integrable_sq
    let Ck : ℝ := ∫ p : ℝ≥0 × Ω, (σ_k k p.1 p.2) ^ 2 ∂((timeMeasure T).prod P)
    have hle_n (n : ℕ) : ∫⁻ ω, ENNReal.ofReal ((hW.itoIntegral (H_nk n k) T ω) ^ 2) ∂P ≤
        ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ 2 * Ck) := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((hW.memLp_itoIntegral hc (hH_nk_bi n k) T).integrable_sq) (.of_forall fun _ ↦ sq_nonneg _),
        hW.integral_sq_itoIntegral hc (hH_nk_bi n k) T]
      refine ENNReal.ofReal_le_ofReal ?_; rw [← integral_const_mul]
      refine integral_mono (((hH_nk_bi n k).memLp_timeMeasure T).integrable_sq)
        (hE_int.const_mul _) fun p ↦ ?_
      dsimp only [H_nk]; rw [mul_pow, ← sq_abs (deriv (zeroOccFn a n) _)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (abs_deriv_zeroOccFn_le a n _) 2) (sq_nonneg _)
    have hsum_R : Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ 2 * Ck) := by
      have hs := (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective
      simpa only [Function.comp_def, Nat.cast_succ, one_div, inv_pow] using hs.mul_right Ck
    have hsum_lt : ∫⁻ ω, (∑' n : ℕ, ENNReal.ofReal ((hW.itoIntegral (H_nk n k) T ω) ^ 2)) ∂P <
        ∞ := by
      rw [lintegral_tsum fun n ↦
        (((((hW.isStronglyPredictable_itoIntegral hc (hH_nk_bi n k)).stronglyAdapted T).mono
          (ℱ.le T)).measurable.pow_const 2).ennreal_ofReal).aemeasurable]
      refine (tsum_le_tsum hle_n).trans_lt ?_
      have hle_tot : ∑' n : ℕ, ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ 2 * Ck) ≤
          ENNReal.ofReal (∑' n : ℕ, (1 / ((n : ℝ) + 1)) ^ 2 * Ck) := by
        rw [tsum_eq_iSup_sum]; refine iSup_le fun F ↦ ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
        exact ENNReal.ofReal_le_ofReal (hsum_R.sum_le_tsum F fun _ _ ↦ by positivity)
      exact hle_tot.trans_lt ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top (Measurable.tsum fun n ↦
      ((((hW.isStronglyPredictable_itoIntegral hc (hH_nk_bi n k)).stronglyAdapted T).mono
        (ℱ.le T)).measurable.pow_const 2).ennreal_ofReal) hsum_lt.ne] with ω hω
    have hsq := tendsto_zero_of_tsum_ofReal_lt_top (fun _ ↦ sq_nonneg _) hω
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsq.sqrt)
  have hM_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ hW.localItoIntegral (H_n n) T ω) atTop (𝓝 0) := by
    filter_upwards [hτ_loc.tendsto_top, ae_all_iff.mpr hM_nk_lim,
      ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun n ↦
        hW.localItoIntegral_eq_itoIntegral_on_event_ae hc (hH_loc n) (hH_nk_bi n k) T]
      with ω htop hlim heq
    obtain ⟨k, hk⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top T))).exists
    refine (hlim k).congr fun n ↦ (heq k n fun s hs ↦ ?_).symm
    dsimp only [H_n, H_nk, σ_k]
    rw [hdisc0 s ω, one_mul, ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans hk.le),
      predictableLeftSample_eq_leftLimProcess_of_isCadlag (hR_cad ω) s]
  filter_upwards [ae_all_iff.mpr hito, hM_lim, hb, hσ.ae_integrableOn_sq, hX_cont, hR]
    with ω hitoω hMω hbω hσsq hcX hRω
  have h_eq (n : ℕ) := hitoω n T le_rfl
  have hL : Tendsto (fun n ↦ zeroOccFn a n (R T ω) - zeroOccFn a n (R 0 ω)) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun n ↦ zeroOccFn a n (R T ω)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ Real.norm_eq_abs _ ▸ abs_zeroOccFn_le a n (R T ω))
        (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const |R T ω - a|))
    have ht2 : Tendsto (fun n ↦ zeroOccFn a n (R 0 ω)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ Real.norm_eq_abs _ ▸ abs_zeroOccFn_le a n (R 0 ω))
        (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const |R 0 ω - a|))
    simpa using ht1.sub ht2
  have hRm : Measurable (fun s ↦ R s ω) :=
    measurable_of_isRightContinuous (hR_cad ω).isRightContinuous
  have hσ_iic : IntegrableOn (fun s ↦ (σ s ω) ^ 2) (Iic T) nnvolume := (intOnIic T).mpr (hσsq T)
  have h_int_dr (n : ℕ) :
      IntegrableOn (fun s ↦ deriv (zeroOccFn a n) (R s ω) * b s ω) (Iic T) nnvolume :=
    (hbω.norm.const_mul (1 / ((n : ℝ) + 1))).mono'
      (((continuous_deriv_zeroOccFn a n).measurable.comp hRm).aestronglyMeasurable.mul
        hbω.aestronglyMeasurable)
      (.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_deriv_zeroOccFn_le a n _) (abs_nonneg _))
  have h_int_qv (n : ℕ) :
      IntegrableOn (fun s ↦ (1 / 2 : ℝ) * deriv (deriv (zeroOccFn a n)) (R s ω) * (σ s ω) ^ 2)
        (Iic T) nnvolume := by
    have hm_tent : Measurable fun s ↦ deriv (deriv (zeroOccFn a n)) (R s ω) := by
      rw [funext (deriv_deriv_zeroOccFn a n)]
      exact (continuous_tentBump.comp
        ((continuous_id.sub continuous_const).mul continuous_const)).measurable.comp hRm
    refine (hσ_iic.const_mul (1 / 2 : ℝ)).mono'
      ((hm_tent.aestronglyMeasurable.const_mul (1 / 2 : ℝ)).mul hσ_iic.aestronglyMeasurable)
      (.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, deriv_deriv_zeroOccFn,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (tentBump_nonneg _),
          abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (by norm_num) (tentBump_le_one _))
          (sq_nonneg _))
  have hDrift : Tendsto (fun n ↦ ∫ s in Iic T, deriv (zeroOccFn a n) (R s ω) * b s ω ∂nnvolume)
      atTop (𝓝 0) := by
    let c_b : ℝ := ∫ s in Iic T, |b s ω| ∂nnvolume
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_)
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const c_b))
    refine (norm_integral_le_integral_norm _).trans ?_
    dsimp only [c_b]; rw [← one_div, ← integral_const_mul]
    exact setIntegral_mono_on (h_int_dr n).norm (hbω.norm.const_mul (1 / ((n : ℝ) + 1)))
      measurableSet_Iic fun s _ ↦ by
        simp only [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_deriv_zeroOccFn_le a n _) (abs_nonneg _)
  have hSt : Tendsto (fun n ↦
      ∫ s in {s ∈ Set.Ioc 0 T | D s ω = ll (fun u ↦ D u ω) s},
        deriv (zeroOccFn a n) (R s ω) ∂stMeas _ (hD_mono ω) (hD_cad ω)) atTop (𝓝 0) := by
    let c_d : ℝ := D T ω - D 0 ω
    let μD := stMeas _ (hD_mono ω) (hD_cad ω)
    let Cset : Set ℝ≥0 := {s ∈ Set.Ioc 0 T | D s ω = ll (fun u ↦ D u ω) s}
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_)
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const c_d))
    have hfin := stM_Ioc_ne_top (hD_mono ω) (hD_cad ω) T
    have hset : Cset ⊆ Set.Ioc 0 T := fun _ h ↦ h.1
    have hC : IntegrableOn (fun _ : ℝ≥0 ↦ 1 / ((n : ℝ) + 1)) Cset μD :=
      integrableOn_const (μ := μD) (s := Cset) (C := 1 / ((n : ℝ) + 1))
        ((measure_mono hset).trans_lt hfin.lt_top).ne
    have hderiv_int : IntegrableOn (fun s ↦ deriv (zeroOccFn a n) (R s ω)) Cset μD :=
      hC.mono' (((continuous_deriv_zeroOccFn a n).measurable.comp hRm).aestronglyMeasurable)
        (.of_forall fun s ↦ by simpa [Real.norm_eq_abs] using abs_deriv_zeroOccFn_le a n _)
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hderiv_int.norm hC
      (measurableSet_Ioc.inter (msContLoc (hD_cad ω))) fun s _ ↦ by
        simpa [Real.norm_eq_abs] using abs_deriv_zeroOccFn_le a n _).trans ?_)
    rw [setIntegral_const, smul_eq_mul, mul_comm, ← one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1))
    dsimp only [c_d]; rw [← stM_Ioc_real (hD_mono ω) (hD_cad ω) T]
    exact ENNReal.toReal_mono hfin (measure_mono hset)
  have hJump : Tendsto (fun n ↦ ∑' s : Set.Ioc (0 : ℝ≥0) T,
      (zeroOccFn a n (R s.1 ω) - zeroOccFn a n (leftLimProcess R s.1 ω))) atTop (𝓝 0) := by
    let c_d : ℝ := D T ω - D 0 ω
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_)
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const c_d))
    have hterm (s : Set.Ioc (0 : ℝ≥0) T) :
        ‖zeroOccFn a n (R s.1 ω) - zeroOccFn a n (leftLimProcess R s.1 ω)‖ ≤
          (1 / ((n : ℝ) + 1)) * (D s.1 ω - ll (fun u ↦ D u ω) s.1) := by
      have hmvt : |zeroOccFn a n (R s.1 ω) - zeroOccFn a n (leftLimProcess R s.1 ω)| ≤
          (1 / ((n : ℝ) + 1)) * |R s.1 ω - leftLimProcess R s.1 ω| :=
        Convex.norm_image_sub_le_of_norm_deriv_le
          (fun y _ ↦ (hasDerivAt_zeroOccFn a n y).differentiableAt)
          (fun y _ ↦ by simpa [Real.norm_eq_abs] using abs_deriv_zeroOccFn_le a n y)
          convex_univ trivial trivial
      have hll_R : leftLimProcess R s.1 ω = X s.1 ω - ll (fun u ↦ D u ω) s.1 := by
        have : (𝓝[<] s.1).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, s.2.1⟩
        rw [leftLimProcess_apply]
        refine leftLim_eq_of_tendsto (((hcX.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub
          ((hD_cad ω).tendsto_nhdsLT_leftLim s.1)).congr' ?_)
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds s.2.1), self_mem_nhdsWithin] with u _ hus
        exact (hRω u (hus.le.trans s.2.2)).symm
      have hΔ : |R s.1 ω - leftLimProcess R s.1 ω| = D s.1 ω - ll (fun u ↦ D u ω) s.1 := by
        rw [hRω s.1 s.2.2, hll_R, show X s.1 ω - D s.1 ω - (X s.1 ω - ll (fun u ↦ D u ω) s.1) =
          -(D s.1 ω - ll (fun u ↦ D u ω) s.1) by ring, abs_neg,
          abs_of_nonneg (sub_nonneg.mpr (llLe (hD_mono ω) s.2.1))]
      rw [hΔ] at hmvt; rw [Real.norm_eq_abs]; exact hmvt
    have hsum_j : Summable (fun s : Set.Ioc (0 : ℝ≥0) T ↦
        (1 / ((n : ℝ) + 1)) * (D s.1 ω - ll (fun u ↦ D u ω) s.1)) :=
      (summable_jump_of_monotone (hD_mono ω) T).mul_left _
    have hsum_f : Summable (fun s : Set.Ioc (0 : ℝ≥0) T ↦
        ‖zeroOccFn a n (R s.1 ω) - zeroOccFn a n (leftLimProcess R s.1 ω)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum_j
    have hj_le : ∑' s : Set.Ioc (0 : ℝ≥0) T, (D s.1 ω - ll (fun u ↦ D u ω) s.1) ≤
        D T ω - D 0 ω := by
      have h1 := integral_stieltjes_sub_jump_tsum (hD_mono ω) (hD_cad ω) T (φ := 1)
        (integrableOn_const (stM_Ioc_ne_top (hD_mono ω) (hD_cad ω) T))
      simp only [Pi.one_apply, one_mul, setIntegral_const, smul_eq_mul, mul_one] at h1
      rw [stM_Ioc_real (hD_mono ω) (hD_cad ω) T] at h1
      linarith [measureReal_nonneg (μ := stMeas _ (hD_mono ω) (hD_cad ω))
        (s := {s ∈ Set.Ioc 0 T | D s ω = ll (fun u ↦ D u ω) s})]
    refine (norm_tsum_le_tsum_norm hsum_f).trans ((hsum_f.tsum_le_tsum hterm hsum_j).trans ?_)
    rw [tsum_mul_left, ← one_div]
    exact mul_le_mul_of_nonneg_left hj_le (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1))
  have hQV : Tendsto (fun n ↦ ∫ s in Iic T,
      (1 / 2 : ℝ) * deriv (deriv (zeroOccFn a n)) (R s ω) * (σ s ω) ^ 2 ∂nnvolume) atTop
      (𝓝 ((1 / 2 : ℝ) * ∫ s in Iic T, (if R s ω = a then (σ s ω) ^ 2 else 0) ∂nnvolume)) := by
    have hlim := tendsto_integral_of_dominated_convergence (μ := nnvolume.restrict (Iic T))
      (F := fun n s ↦ (1 / 2 : ℝ) * deriv (deriv (zeroOccFn a n)) (R s ω) * (σ s ω) ^ 2)
      (f := fun s ↦ (1 / 2 : ℝ) * (if R s ω = a then (σ s ω) ^ 2 else 0))
      (bound := fun s ↦ (1 / 2 : ℝ) * (σ s ω) ^ 2)
      (fun n ↦ (h_int_qv n).aestronglyMeasurable) (hσ_iic.const_mul (1 / 2 : ℝ))
      (fun n ↦ .of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, deriv_deriv_zeroOccFn,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (tentBump_nonneg _),
          abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (by norm_num) (tentBump_le_one _))
          (sq_nonneg _))
      (.of_forall fun s ↦ by
        have ht := (tendsto_deriv_deriv_zeroOccFn a (R s ω)).const_mul (1 / 2 : ℝ) |>.mul_const
          ((σ s ω) ^ 2)
        refine ht.congr (fun _ ↦ rfl) |>.trans_eq ?_
        by_cases h : R s ω = a <;> simp [h])
    rw [← integral_const_mul]; exact hlim
  have hRHS : Tendsto (fun n ↦
      hW.localItoIntegral (H_n n) T ω +
      (∫ s in Iic T, deriv (zeroOccFn a n) (R s ω) * b s ω ∂nnvolume +
        ∫ s in Iic T, (1 / 2 : ℝ) * deriv (deriv (zeroOccFn a n)) (R s ω) * (σ s ω) ^ 2
          ∂nnvolume) -
      ∫ s in {s ∈ Set.Ioc 0 T | D s ω = ll (fun u ↦ D u ω) s},
        deriv (zeroOccFn a n) (R s ω) ∂stMeas _ (hD_mono ω) (hD_cad ω) +
      ∑' s : Set.Ioc (0 : ℝ≥0) T,
        (zeroOccFn a n (R s.1 ω) - zeroOccFn a n (leftLimProcess R s.1 ω))) atTop
      (𝓝 ((1 / 2 : ℝ) * ∫ s in Iic T, (if R s ω = a then (σ s ω) ^ 2 else 0) ∂nnvolume)) := by
    simpa using (((hMω.add (hDrift.add hQV)).sub hSt).add hJump)
  have hRHS' : Tendsto (fun n ↦ zeroOccFn a n (R T ω) - zeroOccFn a n (R 0 ω)) atTop
      (𝓝 ((1 / 2 : ℝ) * ∫ s in Iic T, (if R s ω = a then (σ s ω) ^ 2 else 0) ∂nnvolume)) :=
    hRHS.congr fun n ↦ by
      have hn := h_eq n
      simp only [hdisc0, one_mul, r0, Pi.zero_apply, zero_mul, sub_zero] at hn
      dsimp only [H_n, stMeas, ll]
      simp_rw [hdisc0, one_mul]
      rw [integral_add (h_int_dr n) (h_int_qv n)] at hn
      exact hn.symm
  have hval := tendsto_nhds_unique hL hRHS'
  linarith

namespace TauCeti.Probability.IsFilteredPreBrownianReal

/-- **Zero `σ²`-weighted occupation time at finite sets**: for `R = X - D` (`X` continuous
Brownian semimartingale, `D` monotone càdlàg) and any finite set `K : Finset ℝ`, the
`σ²`-weighted occupation time of `{R_s ∈ K}` on `[0, T]` vanishes `P`-almost surely. -/
theorem ae_integral_mem_finset_mul_sq_eq_zero_of_sub_monotoneCadlag
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X D R σ b : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (K : Finset ℝ) {T : ℝ≥0}
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hD_mono : ∀ ω, Monotone (fun t ↦ D t ω)) (hD_cad : ∀ ω, IsCadlag (fun t ↦ D t ω))
    (hR_sa : StronglyAdapted ℱ R) (hR_cad : ∀ ω, IsCadlag (fun t ↦ R t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hR : ∀ᵐ ω ∂P, ∀ t ≤ T, R t ω = X t ω - D t ω)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + hW.localItoIntegral σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∫ s in Iic T, (if R s ω ∈ (K : Set ℝ) then (σ s ω) ^ 2 else 0) ∂nnvolume = 0 := by
  have hall : ∀ᵐ ω ∂P, ∀ a ∈ K,
      ∫ s in Iic T, (if R s ω = a then (σ s ω) ^ 2 else 0) ∂nnvolume = 0 :=
    (ae_ball_iff K.countable_toSet).mpr fun a _ ↦
      ae_integral_eq_mul_sq_eq_zero_of_sub_monotoneCadlag hW hc a hX_cont hD_mono hD_cad
        hR_sa hR_cad hσ hb hR hX
  filter_upwards [hall, hσ.ae_integrableOn_sq] with ω hω hσsq
  have hRm : Measurable (fun s ↦ R s ω) :=
    measurable_of_isRightContinuous (hR_cad ω).isRightContinuous
  have hσ_iic : IntegrableOn (fun s ↦ (σ s ω) ^ 2) (Iic T) nnvolume := (intOnIic T).mpr (hσsq T)
  have hK_int : IntegrableOn (fun s ↦ if R s ω ∈ (K : Set ℝ) then (σ s ω) ^ 2 else 0)
      (Iic T) nnvolume := by
    rw [show (fun s ↦ if R s ω ∈ (K : Set ℝ) then (σ s ω) ^ 2 else 0) =
        ((fun s ↦ R s ω) ⁻¹' (K : Set ℝ)).indicator (fun s ↦ (σ s ω) ^ 2) from
      funext fun s ↦ by simp [Set.indicator]]
    exact hσ_iic.indicator (hRm K.measurableSet)
  have ha_int (a : ℝ) : IntegrableOn (fun s ↦ if R s ω = a then (σ s ω) ^ 2 else 0)
      (Iic T) nnvolume := by
    rw [show (fun s ↦ if R s ω = a then (σ s ω) ^ 2 else 0) =
        ((fun s ↦ R s ω) ⁻¹' {a}).indicator (fun s ↦ (σ s ω) ^ 2) from
      funext fun s ↦ by simp [Set.indicator]]
    exact hσ_iic.indicator (hRm (measurableSet_singleton a))
  have hle : ∫ s in Iic T, (if R s ω ∈ (K : Set ℝ) then (σ s ω) ^ 2 else 0) ∂nnvolume ≤
      ∫ s in Iic T, ∑ a ∈ K, (if R s ω = a then (σ s ω) ^ 2 else 0) ∂nnvolume := by
    refine setIntegral_mono_on hK_int (integrable_finsetSum K fun a _ ↦ ha_int a)
      measurableSet_Iic fun s _ ↦ ?_
    by_cases hs : R s ω ∈ (K : Set ℝ)
    · rw [ite_eq_left hs]
      exact Finset.single_le_sum (fun _ _ ↦ by split_ifs <;> positivity) hs |>.trans_eq' (by simp)
    · rw [ite_eq_right hs]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hge : 0 ≤ ∫ s in Iic T, (if R s ω ∈ (K : Set ℝ) then (σ s ω) ^ 2 else 0) ∂nnvolume :=
    setIntegral_nonneg measurableSet_Iic fun _ _ ↦ by split_ifs <;> positivity
  have hsum : ∫ s in Iic T, (∑ a ∈ K, if R s ω = a then (σ s ω) ^ 2 else 0) ∂nnvolume = 0 := by
    rw [integral_finsetSum _ fun a _ ↦ ha_int a]
    exact Finset.sum_eq_zero fun a ha ↦ hω a ha
  linarith

end TauCeti.Probability.IsFilteredPreBrownianReal

end ZeroOccupation

/-! ### Section 2: Domain-Authentic Wiener-Space Witness -/

section Witness

private def stepHalf (t : ℝ≥0) : ℝ := (t : ℝ) + if (1 / 2 : ℝ≥0) ≤ t then (1 : ℝ) else 0

private lemma monotone_stepHalf : Monotone stepHalf := fun a b hab ↦ add_le_add
  (NNReal.coe_le_coe.mpr hab) (by
    by_cases ha : (1 / 2 : ℝ≥0) ≤ a
    · rw [ite_eq_left ha, ite_eq_left (ha.trans hab)]
    · rw [ite_eq_right ha]; split_ifs <;> norm_num)

private lemma tendsto_stepHalf_left (s : ℝ≥0) :
    Tendsto (fun t : ℝ≥0 ↦ if (1 / 2 : ℝ≥0) ≤ t then (1 : ℝ) else 0) (𝓝[<] s)
      (𝓝 (if (1 / 2 : ℝ≥0) < s then (1 : ℝ) else 0)) := by
  by_cases hs : (1 / 2 : ℝ≥0) < s
  · have hmem : ∀ᶠ t : ℝ≥0 in 𝓝[<] s, (1 / 2 : ℝ≥0) < t := nhdsWithin_le_nhds (Ioi_mem_nhds hs)
    exact tendsto_const_nhds.congr' (hmem.mono fun t ht ↦ by
      dsimp only; rw [ite_eq_left hs, ite_eq_left ht.le])
  · have hmem : ∀ᶠ t : ℝ≥0 in 𝓝[<] s, t < s := self_mem_nhdsWithin
    exact tendsto_const_nhds.congr' (hmem.mono fun t ht ↦ by
      dsimp only
      rw [ite_eq_right hs, ite_eq_right fun h : (1 / 2 : ℝ≥0) ≤ t ↦ hs (h.trans_lt ht)])

private lemma isCadlag_stepHalf : IsCadlag stepHalf := by
  refine ⟨fun t ↦ NNReal.continuous_coe.continuousAt.continuousWithinAt.add ?_, fun t ↦
    ⟨_, (NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add
      (tendsto_stepHalf_left t)⟩⟩
  by_cases ht : (1 / 2 : ℝ≥0) ≤ t
  · exact continuousWithinAt_const.congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun _ (hs : t < _) ↦ ite_eq_left (ht.trans hs.le))
      (ite_eq_left ht)
  · exact continuousWithinAt_const.congr_of_eventuallyEq (Filter.Eventually.mono
      (nhdsWithin_le_nhds (Iio_mem_nhds (lt_of_not_ge ht)))
      fun _ (hs : _ < 1 / 2) ↦ ite_eq_right hs.not_ge) (ite_eq_right ht)

/-- **Domain-authentic Wiener-space witness for
`ae_integral_mem_finset_mul_sq_eq_zero_of_sub_monotoneCadlag`**:
on `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)`, `R_t = (W_t + t) - (t + 1_{t ≥ 1/2})`
starts at `0 ∈ {0}` and has `σ = 1` (`∫₀¹ σ² ds = 1 > 0`), yet the `σ²`-weighted occupation time
of `{0}` vanishes `stdWienerInfinitePi`-almost surely. -/
theorem ProbabilityTheory.exists_zero_occupation_sub_monotoneCadlag_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : Filtration ℝ≥0 mΩ) (W X D R σ b : ℝ≥0 → Ω → ℝ) (K : Finset ℝ) (T : ℝ≥0)
      (hW : IsFilteredPreBrownianReal ℱ W P),
      Nontrivial Ω ∧ (∀ ω, Continuous (fun t ↦ W t ω)) ∧ (∀ ω, Continuous (fun t ↦ X t ω)) ∧
      (∀ ω, Monotone (fun t ↦ D t ω)) ∧ (∀ ω, IsCadlag (fun t ↦ D t ω)) ∧
      StronglyAdapted ℱ R ∧ (∀ ω, IsCadlag (fun t ↦ R t ω)) ∧
      LocallyBrownianIntegrable ℱ P σ ∧ (∀ ω, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume) ∧
      (∀ ω t, R t ω = X t ω - D t ω) ∧ (∀ᵐ ω ∂P, ∀ t ≤ T,
        X t ω = X 0 ω + hW.localItoIntegral σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) ∧
      (∀ ω, R 0 ω ∈ (K : Set ℝ)) ∧ (∀ ω, ∫ s in Iic T, (σ s ω) ^ 2 ∂nnvolume = 1) ∧
      (∀ᵐ ω ∂P, ∫ s in Iic T, (if R s ω ∈ (K : Set ℝ) then (σ s ω) ^ 2 else 0) ∂nnvolume = 0) :=
  by
  let wΩ := ℕ → C(unitInterval, ℝ)
  let wHm : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let wℱ := Filtration.natural gluedWienerProcess wHm
  let wH := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural wHm
  let wX (t : ℝ≥0) (ω : wΩ) : ℝ := gluedWienerProcess t ω + t
  let wD (t : ℝ≥0) (_ : wΩ) : ℝ := stepHalf t
  let wR (t : ℝ≥0) (ω : wΩ) : ℝ := wX t ω - wD t ω
  have hwX_cont (ω : wΩ) : Continuous (fun t ↦ wX t ω) :=
    (continuous_gluedWienerProcess ω).add NNReal.continuous_coe
  have hwD_mono : ∀ ω, Monotone (fun t ↦ wD t ω) := fun _ ↦ monotone_stepHalf
  have hwD_cad : ∀ ω, IsCadlag (fun t ↦ wD t ω) := fun _ ↦ isCadlag_stepHalf
  have hwR_sa : StronglyAdapted wℱ wR := fun t ↦
    ((Filtration.stronglyAdapted_natural wHm t).add stronglyMeasurable_const).sub
      stronglyMeasurable_const
  have hwR_cad (ω : wΩ) : IsCadlag (fun t ↦ wR t ω) := (hwX_cont ω).isCadlag.sub (hwD_cad ω)
  have hw_σ : LocallyBrownianIntegrable wℱ stdWienerInfinitePi 1 :=
    ((brownianIntegrable_const_iff (P := stdWienerInfinitePi)).mpr
      ⟨stronglyMeasurable_const, memLp_const 1⟩).locallyBrownianIntegrable
  have hw_b (ω : wΩ) : IntegrableOn (fun _ ↦ (1 : ℝ)) (Iic (1 : ℝ≥0)) nnvolume := by
    rw [intOnIic]; exact integrableOn_const (by simp)
  have hw_ito : ∀ᵐ ω ∂stdWienerInfinitePi, ∀ t ≤ (1 : ℝ≥0),
      wX t ω = wX 0 ω + wH.localItoIntegral 1 t ω + ∫ _ in Iic t, (1 : ℝ) ∂nnvolume := by
    filter_upwards [wH.localItoIntegral_one_indist (.of_forall continuous_gluedWienerProcess)]
      with ω h1 t _
    have hI : ∫ _ in Iic t, (1 : ℝ) ∂nnvolume = (t : ℝ) := by
      rw [intIic, setIntegral_const, smul_eq_mul, mul_one, measureReal_def, nnvolume_Ioc,
        tsub_zero, ENNReal.coe_toReal]
    dsimp only [wX]; rw [gluedWienerProcess_zero, NNReal.coe_zero, add_zero, zero_add, h1 t, hI]
  refine ⟨wΩ, inferInstance, stdWienerInfinitePi, inferInstance, wℱ, gluedWienerProcess, wX, wD,
    wR, 1, 1, {0}, 1, wH, ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun g : wΩ ↦ g 0 0) h)⟩,
    continuous_gluedWienerProcess, hwX_cont, hwD_mono, hwD_cad, hwR_sa, hwR_cad, hw_σ, hw_b,
    fun _ _ ↦ rfl, hw_ito, fun ω ↦ by
      simp [wR, wX, wD, stepHalf, gluedWienerProcess_zero],
    fun ω ↦ by
      simp only [Pi.one_apply, one_pow]
      rw [intIic, setIntegral_const, smul_eq_mul, mul_one, measureReal_def, nnvolume_Ioc,
        tsub_zero, ENNReal.coe_toReal, NNReal.coe_one],
    wH.ae_integral_mem_finset_mul_sq_eq_zero_of_sub_monotoneCadlag
      (.of_forall continuous_gluedWienerProcess) {0} (.of_forall hwX_cont) hwD_mono hwD_cad
      hwR_sa hwR_cad hw_σ (.of_forall hw_b) (.of_forall fun _ _ _ ↦ rfl) hw_ito⟩

end Witness

end
end
