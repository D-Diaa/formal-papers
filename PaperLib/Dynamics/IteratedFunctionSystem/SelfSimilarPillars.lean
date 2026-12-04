module

public import PaperLib.Dynamics.IteratedFunctionSystem.FourierDecay
public import PaperLib.Dynamics.IteratedFunctionSystem.SignedSimilarity
public import PaperLib.Meta.Megatheorem
import PaperLib.Dynamics.IteratedFunctionSystem.ErdosKahane

/-!
# Dimension, $L^q$-Spectrum, and Fourier Decay Pillars for 1D Self-Similar Systems

This module records Shmerkin's canonical published $L^q$-dimension literature pillar for
one-dimensional self-similar iterated function systems and measures in
`namespace PaperLib.Dynamics` together with its `@[megatheorem_corollary]` consequences (including
Hochman's exact Hausdorff dimension formulas for self-similar measures and attractors, recovered in
the limit $q \to 1^+$), and proves the homogeneous Erdős–Kahane polynomial Fourier decay theorem
together with single-branch base cases and hypothesis-sharpness witnesses unconditionally under
standard Lean axioms:

1. **Shmerkin's $L^q$-dimension formula**: under `SatisfiesESC r t` for signed contractions
   $0 < |r_i| < 1$ and any $q > 1$, any affine self-similar probability measure $\mu$ satisfies
   `lqDim μ q = ENNReal.ofReal (min 1 (shmerkinTau |r| p q / (q - 1)))`
   (`PaperLib.Dynamics.shmerkin_selfSimilar_lqDim`) and the matching integral $L^q$-dimension
   identity (`PaperLib.Dynamics.shmerkin_selfSimilar_integralLqDim`).
2. **Hochman's self-similar measure and attractor dimension formulas** (deduced as
   `@[megatheorem_corollary]` consequences of `PaperLib.Dynamics.shmerkin_selfSimilar_lqDim` via
   $D_q(\mu) \le \underline{\dim}_{\mathrm{H}}(\mu)$ and
   $\lim_{q \to 1^+} \tau(|r|, p, q) / (q - 1) = h_p / \chi_p$): under `SatisfiesESC r t` for
   signed contractions $0 < |r_i| < 1$, any affine self-similar probability measure $\mu$ has exact
   Hausdorff dimension $\min(1, h_p / \chi_p)$
   (`PaperLib.Dynamics.hochman_selfSimilar_measure_dim`), and the attractor $\mathrm{range}(\pi)$
   has Hausdorff dimension $\min(1, s(|r|))$
   (`PaperLib.Dynamics.hochman_selfSimilar_attractor_dim`).
3. **Homogeneous Erdős–Kahane / Mosquera–Shmerkin / Solomyak polynomial Fourier decay** (proved
   unconditionally under standard Lean axioms via `PaperLib.Dynamics.erdosKahaneExceptionalSet`):
   outside a set $E \subseteq (0, 1)$ of Hausdorff dimension zero, every homogeneous contraction
   ratio $\rho \in (0, 1) \setminus E$, every finite alphabet, every non-constant translation
   vector, and every positive probability vector yield polynomial Fourier decay
   (`PaperLib.Dynamics.erdosKahane_homogeneous_fourierDecay`,
   `PaperLib.Dynamics.erdosKahane_homogeneous_fourierDecay_fintype`).
4. **Unconditional single-branch base cases and hypothesis-sharpness witnesses**: proved under
   standard Lean axioms (`PaperLib.Dynamics.hasMeasureHausdorffDim_zero_of_card_eq_one`,
   `PaperLib.Dynamics.lqDim_eq_zero_of_card_eq_one`,
   `PaperLib.Dynamics.dimH_range_lt_of_exactOverlap`,
   `PaperLib.Dynamics.measureDim_and_lqDim_lt_of_exactOverlap`,
   `PaperLib.Dynamics.bernoulliSelfSimilarMeasure_const_trans_eq_dirac`,
   `PaperLib.Dynamics.not_hasPolynomialFourierDecay_bernoulliSelfSimilarMeasure_const_trans`).

## Main results

- Published `megatheorem` pillar:
  `PaperLib.Dynamics.shmerkin_selfSimilar_lqDim`.
- `@[megatheorem_corollary]` consequences:
  `PaperLib.Dynamics.hochman_selfSimilar_measure_dim`,
  `PaperLib.Dynamics.hochman_selfSimilar_attractor_dim`,
  `PaperLib.Dynamics.shmerkin_selfSimilar_integralLqDim`.
- Unconditional theorems under standard Lean axioms:
  `PaperLib.Dynamics.erdosKahane_homogeneous_fourierDecay`,
  `PaperLib.Dynamics.erdosKahane_homogeneous_fourierDecay_fintype`,
  `PaperLib.Dynamics.hasMeasureHausdorffDim_zero_of_card_eq_one`,
  `PaperLib.Dynamics.lqDim_eq_zero_of_card_eq_one`,
  `PaperLib.Dynamics.dimH_range_lt_of_exactOverlap`,
  `PaperLib.Dynamics.measureDim_and_lqDim_lt_of_exactOverlap`,
  `PaperLib.Dynamics.bernoulliSelfSimilarMeasure_const_trans_eq_dirac`,
  `PaperLib.Dynamics.not_hasPolynomialFourierDecay_bernoulliSelfSimilarMeasure_const_trans`.

## References

- P. Shmerkin, *On Furstenberg's intersection conjecture, self-similar measures, and the $L^q$
  norms of convolutions*, Ann. of Math. **189**(2) (2019), 319–391.
- M. Hochman, *On self-similar sets with overlaps and inverse theorems for entropy*,
  Ann. of Math. **180**(2) (2014), 773–822.
- B. Bárány, K. Simon, and B. Solomyak, *Self-Similar and Self-Affine Sets and Measures*,
  AMS Math. Surveys Monogr. **276**, 2023.
- P. Erdős, *On the smoothness properties of a family of Bernoulli convolutions*,
  Amer. J. Math. **62** (1940), 180–186; J.-P. Kahane, Colloq. Math. **22** (1971), 107–114;
  C. Mosquera and P. Shmerkin, Math. Proc. Cambridge Philos. Soc. **164**(2) (2018), 217–238;
  B. Solomyak, Proc. Amer. Math. Soc. **149**(8) (2021), 3277–3291.
-/

public section

open Dynamics Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace PaperLib.Dynamics

/-! ### Section 1: Published Literature `megatheorem` Pillar -/

section Megatheorems

/-- **Shmerkin's exact $L^q$-dimension formula for 1D self-similar measures**: for a finite
nonempty 1D affine similarity IFS $f_i(x) = r_i x + t_i$ with signed contractions $0 < |r_i| < 1$
satisfying Hochman's Exponential Separation Condition (`Dynamics.SatisfiesESC`), every affine
self-similar probability measure $\mu$ with positive weights $p_i > 0$, $\sum_i p_i = 1$ and every
exponent $q > 1$ satisfy $D_q(\mu) = \min\bigl(1,\, \tau(|r|, p, q) / (q - 1)\bigr)$
(Shmerkin, *Ann. of Math.* 189(2), 2019, 319–391). -/
megatheorem shmerkin_selfSimilar_lqDim {ι : Type*} [Fintype ι] [Nonempty ι]
    {r t p : ι → ℝ} (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1)
    (hesc : SatisfiesESC r t) {μ : Measure ℝ} (hμ : IsAffineSelfSimilarMeasure r t p μ)
    {q : ℝ} (hq : 1 < q) :
    MeasureTheory.lqDim μ q =
      ENNReal.ofReal (min 1 (shmerkinTau (fun i ↦ |r i|) p q / (q - 1)))

end Megatheorems

/-! ### Section 2: `@[megatheorem_corollary]` Consequences -/

section MegatheoremCorollaries

private lemma measurable_measure_closedBall_ssp (μ : Measure ℝ) [IsFiniteMeasure μ] (r : ℝ) :
    Measurable (fun x : ℝ ↦ μ (Metric.closedBall x r)) := by
  have heq : (fun x : ℝ ↦ μ (Metric.closedBall x r)) =
      fun x : ℝ ↦ ⨅ n : ℕ, μ (Metric.ball x (r + 1 / ((n : ℝ) + 1))) := funext fun x ↦ by
    have hcb : Metric.closedBall x r = ⋂ n : ℕ, Metric.ball x (r + 1 / ((n : ℝ) + 1)) :=
      Set.ext fun y ↦ ⟨fun h ↦ mem_iInter.mpr fun n ↦ (mem_closedBall.mp h).trans_lt
        (lt_add_of_pos_right r (one_div_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))),
        fun h ↦ mem_closedBall.mpr <| by
          by_contra! hlt; obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
          linarith [mem_ball.mp (mem_iInter.mp h n)]⟩
    have hanti : Antitone (fun n : ℕ ↦ Metric.ball x (r + 1 / ((n : ℝ) + 1))) := fun m n hmn ↦
      Metric.ball_subset_ball (add_le_add le_rfl (one_div_le_one_div_of_le
        (by linarith [Nat.cast_nonneg (α := ℝ) m]) (add_le_add (Nat.cast_le.mpr hmn) le_rfl)))
    rw [hcb]; exact tendsto_nhds_unique
      (tendsto_measure_iInter_atTop (fun _ ↦ Metric.isOpen_ball.measurableSet.nullMeasurableSet)
        hanti ⟨0, measure_ne_top μ _⟩)
      (tendsto_atTop_ciInf (fun _ _ hmn ↦ measure_mono (hanti hmn)) ⟨0, fun _ ⟨_, h⟩ ↦ h ▸ zero_le⟩)
  exact heq ▸ Measurable.iInf fun n ↦ measurable_measure_ball μ (r + 1 / ((n : ℝ) + 1))

private lemma integrable_closedBall_rpow_ssp (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {q : ℝ} (hq : 1 < q) (r : ℝ) :
    Integrable (fun x : ℝ ↦ (μ (Metric.closedBall x r)).toReal ^ (q - 1)) μ :=
  Integrable.mono' (integrable_const (1 : ℝ))
    ((ENNReal.measurable_toReal.comp (measurable_measure_closedBall_ssp μ r)).pow_const
      (q - 1)).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
      exact (Real.rpow_le_rpow ENNReal.toReal_nonneg
        (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
        (by linarith)).trans_eq (Real.one_rpow _))

private lemma lqDim_le_lowerMeasureHausdorffDim_ssp (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {q : ℝ} (hq : 1 < q) :
    MeasureTheory.lqDim μ q ≤ MeasureTheory.lowerMeasureHausdorffDim μ := by
  rw [← MeasureTheory.integralLqDim_eq_lqDim μ hq]
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  by_cases ha0 : a = 0
  · rw [ha0]; exact zero_le
  have hatop : a ≠ ⊤ := ne_top_of_lt ha
  set s : ℝ := a.toReal
  have hs0 : 0 < s := ENNReal.toReal_pos ha0 hatop
  have hs_lt : ENNReal.ofReal s < integralLqDim μ q := by
    rwa [ENNReal.ofReal_toReal hatop]
  rw [← ENNReal.ofReal_toReal hatop]
  obtain ⟨u, hsu, hu_lt⟩ : ∃ u : ℝ, s < u ∧ ENNReal.ofReal u < integralLqDim μ q := by
    by_cases htop : integralLqDim μ q = ⊤
    · exact ⟨s + 1, by linarith, htop ▸ ENNReal.ofReal_lt_top⟩
    set d : ℝ := (integralLqDim μ q).toReal
    have hslt : s < d := by
      simpa [ENNReal.toReal_ofReal hs0.le] using
        (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top htop).mpr hs_lt
    refine ⟨(s + d) / 2, by linarith, ?_⟩
    rw [← ENNReal.ofReal_toReal htop]
    exact (ENNReal.ofReal_lt_ofReal_iff (hs0.trans hslt)).mpr (by linarith)
  rw [integralLqDim_def] at hu_lt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp <| eventually_nhdsWithin_iff.mp <|
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun _ h ↦ h).and
      (eventually_lt_of_lt_liminf hu_lt)
  have hmom : ∀ r : ℝ, 0 < r → r < δ → lqMomentIntegral μ q r ≤ r ^ ((q - 1) * u) :=
    fun r hr0 hrδ ↦ by
      obtain ⟨hr_Ioo, hr_lt⟩ := hδ (by rwa [Real.dist_eq, sub_zero, abs_of_pos hr0]) hr0
      by_cases h0 : lqMomentIntegral μ q r = 0
      · exact h0.trans_le (Real.rpow_pos_of_pos hr0 _).le
      rw [ite_eq_right h0] at hr_lt
      have hdenom : (q - 1) * Real.log r < 0 :=
        mul_neg_of_pos_of_neg (sub_pos.mpr hq) (Real.log_neg hr_Ioo.1 hr_Ioo.2)
      have hlog : Real.log (lqMomentIntegral μ q r) < Real.log (r ^ ((q - 1) * u)) := by
        rw [Real.log_rpow hr0]
        linarith [(lt_div_iff_of_neg hdenom).mp
          ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hs0.trans hsu).le).mp hr_lt)]
      exact ((Real.log_lt_log_iff
        (lt_of_le_of_ne (lqMomentIntegral_nonneg μ q r) (Ne.symm h0))
        (Real.rpow_pos_of_pos hr0 _)).mp hlog).le
  let rseq : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ n
  have hrseq_pos : ∀ n : ℕ, 0 < rseq n := fun n ↦ by positivity
  let A : ℕ → Set ℝ := fun n ↦ {x : ℝ | (rseq n) ^ s < (μ (Metric.closedBall x (rseq n))).toReal}
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦
    measurableSet_lt measurable_const
      (ENNReal.measurable_toReal.comp (measurable_measure_closedBall_ssp μ (rseq n)))
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, rseq n < δ := by
    have ht : Tendsto rseq atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact eventually_atTop.mp (ht.eventually (gt_mem_nhds hδ_pos))
  set ρ : ℝ := (2 : ℝ)⁻¹ ^ ((q - 1) * (u - s))
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt1 : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num)
    (mul_pos (sub_pos.mpr hq) (sub_pos.mpr hsu))
  have hμA_le : ∀ n ≥ N, μ (A n) ≤ ENNReal.ofReal (ρ ^ n) := fun n hn ↦ by
    have hq1 : 0 < q - 1 := sub_pos.mpr hq
    have hmarkov : (μ (A n)).toReal * (rseq n) ^ ((q - 1) * s) ≤
        lqMomentIntegral μ q (rseq n) := by
      calc (μ (A n)).toReal * (rseq n) ^ ((q - 1) * s)
          = ∫ _ in A n, (rseq n) ^ ((q - 1) * s) ∂μ := by
              rw [setIntegral_const, Measure.real, smul_eq_mul]
        _ ≤ ∫ x in A n, (μ (Metric.closedBall x (rseq n))).toReal ^ (q - 1) ∂μ := by
              refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
                (integrable_closedBall_rpow_ssp μ hq (rseq n)).integrableOn (hA_meas n)
                fun x hx ↦ ?_
              rw [mul_comm (q - 1) s, Real.rpow_mul (hrseq_pos n).le]
              exact Real.rpow_le_rpow (Real.rpow_pos_of_pos (hrseq_pos n) s).le hx.le hq1.le
        _ ≤ lqMomentIntegral μ q (rseq n) := by
              rw [lqMomentIntegral_def]
              exact setIntegral_le_integral (integrable_closedBall_rpow_ssp μ hq (rseq n))
                (ae_of_all _ fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)
    have hbd : (μ (A n)).toReal ≤ ρ ^ n := by
      have hdiv := hmarkov.trans (hmom (rseq n) (hrseq_pos n) (hN n hn))
      have hpow_pos : 0 < (rseq n) ^ ((q - 1) * s) := Real.rpow_pos_of_pos (hrseq_pos n) _
      have hr_id : (rseq n) ^ ((q - 1) * u) / (rseq n) ^ ((q - 1) * s) = ρ ^ n := by
        rw [← Real.rpow_sub (hrseq_pos n), show (q - 1) * u - (q - 1) * s =
            (q - 1) * (u - s) by ring]
        dsimp [rseq, ρ]
        rw [← Real.rpow_natCast (2⁻¹ : ℝ) n, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ)⁻¹ ^ ((q - 1) * (u - s))) n,
          ← Real.rpow_mul (by norm_num), mul_comm]
      exact ((le_div_iff₀ hpow_pos).mpr hdiv).trans_eq hr_id
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (A n))]
    exact ENNReal.ofReal_le_ofReal hbd
  have hsum_ne_top : (∑' n : ℕ, μ (A n)) ≠ ⊤ := by
    let B : ℕ → ℝ≥0∞ := fun n ↦ if n < N then 1 else ENNReal.ofReal (ρ ^ n)
    have hle : ∑' n : ℕ, μ (A n) ≤ ∑' n : ℕ, B n := tsum_le_tsum fun n ↦ by
      dsimp [B]; split_ifs with hlt
      · exact prob_le_one
      · exact hμA_le n (Nat.le_of_not_lt hlt)
    have hB_le : ∑' n : ℕ, B n ≤ (∑ n ∈ Finset.range N, (1 : ℝ≥0∞)) +
        ∑' n : ℕ, ENNReal.ofReal (ρ ^ n) := by
      calc ∑' n : ℕ, B n
          ≤ ∑' n : ℕ, ((if n < N then (1 : ℝ≥0∞) else 0) + ENNReal.ofReal (ρ ^ n)) :=
              tsum_le_tsum fun n ↦ by dsimp [B]; split_ifs <;> simp
        _ = (∑' n : ℕ, if n < N then (1 : ℝ≥0∞) else 0) + ∑' n : ℕ, ENNReal.ofReal (ρ ^ n) :=
              tsum_add
        _ = (∑ n ∈ Finset.range N, (1 : ℝ≥0∞)) + ∑' n : ℕ, ENNReal.ofReal (ρ ^ n) := by
              congr 1; rw [tsum_eq_sum (s := Finset.range N) fun n hn ↦ by
                simp [Finset.mem_range.not.mp hn]]
              exact Finset.sum_congr rfl fun n hn ↦ by simp [Finset.mem_range.mp hn]
    have hgeo_ne_top : (∑' n : ℕ, ENNReal.ofReal (ρ ^ n)) ≠ ⊤ := by
      have hsumm := summable_geometric_of_lt_one hρ_pos.le hρ_lt1
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ pow_nonneg hρ_pos.le n) hsumm]
      exact ENNReal.ofReal_ne_top
    have hfin_ne_top : (∑ n ∈ Finset.range N, (1 : ℝ≥0∞)) ≠ ⊤ := by simp
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin_ne_top, hgeo_ne_top⟩)
      (hle.trans hB_le)
  have hae : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop,
      (μ (Metric.closedBall x (rseq n))).toReal ≤ (rseq n) ^ s := by
    have hbc := MeasureTheory.measure_limsup_atTop_eq_zero hsum_ne_top
    have hnot : ∀ᵐ x ∂μ, x ∉ Filter.limsup A atTop := ae_iff.mpr (by simpa using hbc)
    refine hnot.mono fun x hx ↦ ?_
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.not_frequently] at hx
    exact hx.mono fun n hn ↦ not_lt.mp hn
  refine MeasureTheory.ofReal_le_lowerMeasureHausdorffDim_of_ae_le_lowerPointwiseDim ?_
  refine hae.mono fun x hx ↦ ?_
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hx
  refine ofReal_le_lowerPointwiseDim_of_eventually_le_mul_rpow (C := (2 : ℝ) ^ s) ?_
  filter_upwards [Ioo_mem_nhdsGT (hrseq_pos N₀)] with r ⟨hr0, hrN₀⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set y : ℝ := Real.log (r⁻¹) / Real.log 2
  have hN₀_lt_y : (N₀ : ℝ) < y := by
    have h2 : (2 : ℝ) ^ N₀ < r⁻¹ := by
      have hinv : (rseq N₀)⁻¹ = (2 : ℝ) ^ N₀ := by
        dsimp [rseq]; rw [inv_pow, inv_inv]
      rw [← hinv]; exact (inv_lt_inv₀ (hrseq_pos N₀) hr0).mpr hrN₀
    rw [lt_div_iff₀ hlog2, ← Real.log_pow]
    exact Real.log_lt_log (by positivity) h2
  have hy_nonneg : 0 ≤ y := (Nat.cast_nonneg N₀).trans hN₀_lt_y.le
  set n : ℕ := Nat.floor y
  have hN₀_le_n : N₀ ≤ n := Nat.le_floor hN₀_lt_y.le
  have hr_le_rseq : r ≤ rseq n := by
    have hny : (n : ℝ) ≤ y := Nat.floor_le hy_nonneg
    have hpow : (2 : ℝ) ^ n ≤ r⁻¹ := by
      rw [← Real.log_le_log_iff (by positivity) (inv_pos.mpr hr0), Real.log_pow]
      exact (le_div_iff₀ hlog2).mp hny
    calc r = (r⁻¹)⁻¹ := (inv_inv r).symm
      _ ≤ ((2 : ℝ) ^ n)⁻¹ := inv_anti₀ (by positivity) hpow
      _ = rseq n := by dsimp [rseq]; rw [inv_pow]
  have hrseq_le_2r : rseq n ≤ 2 * r := by
    have hyn : y < (n : ℝ) + 1 := Nat.lt_floor_add_one y
    have hpow : r⁻¹ < (2 : ℝ) ^ (n + 1) := by
      rw [← Real.log_lt_log_iff (inv_pos.mpr hr0) (by positivity), Real.log_pow, Nat.cast_add,
        Nat.cast_one]
      exact (div_lt_iff₀ hlog2).mp hyn
    have hle : ((2 : ℝ) ^ (n + 1))⁻¹ ≤ r := by
      rw [← inv_inv r]; exact (inv_lt_inv₀ (by positivity) (inv_pos.mpr hr0) |>.mpr hpow).le
    have h2eq : rseq n = 2 * ((2 : ℝ) ^ (n + 1))⁻¹ := by
      dsimp [rseq]; rw [pow_succ, mul_inv, ← mul_assoc, inv_pow]; ring
    linarith
  calc μ (Metric.ball x r)
      ≤ μ (Metric.closedBall x (rseq n)) :=
          measure_mono fun z hz ↦ (mem_ball.mp hz).le.trans hr_le_rseq
    _ = ENNReal.ofReal (μ (Metric.closedBall x (rseq n))).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
    _ ≤ ENNReal.ofReal ((rseq n) ^ s) := ENNReal.ofReal_le_ofReal (hN₀ n hN₀_le_n)
    _ ≤ ENNReal.ofReal ((2 * r) ^ s) :=
          ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hrseq_pos n).le hrseq_le_2r hs0.le)
    _ = ENNReal.ofReal ((2 : ℝ) ^ s * r ^ s) := by
          rw [Real.mul_rpow zero_le_two hr0.le]

private lemma exists_gt_one_lt_shmerkinTau_div_ssp {ι : Type*} [Fintype ι] [Nonempty ι]
    {r p : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    {s : ℝ} (hs : s < (-∑ i, p i * Real.log (p i)) / (-∑ i, p i * Real.log (r i))) :
    ∃ q : ℝ, 1 < q ∧ s < shmerkinTau r p q / (q - 1) := by
  have hχ_pos : 0 < -∑ i, p i * Real.log (r i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_pos (fun i _ ↦ by nlinarith [hp0 i, Real.log_neg (hr0 i) (hr1 i)])
      Finset.univ_nonempty
  have hderiv_neg : ∑ i : ι, p i * (Real.log (p i) - s * Real.log (r i)) < 0 := by
    have hmul : s * (-∑ i, p i * Real.log (r i)) < -∑ i, p i * Real.log (p i) :=
      (lt_div_iff₀ hχ_pos).mp hs
    have hsum : ∑ i : ι, p i * (Real.log (p i) - s * Real.log (r i)) =
        (∑ i, p i * Real.log (p i)) - s * (∑ i, p i * Real.log (r i)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, mul_comm (p _) s, mul_assoc,
        ← Finset.mul_sum]
    linarith
  let F : ℝ → ℝ := fun t ↦ ∑ i : ι, p i * Real.exp (t * (Real.log (p i) - s * Real.log (r i)))
  have hF0 : F 0 = 1 := by simp [F, hp1]
  have hFderiv : HasDerivAt F (∑ i : ι, p i * (Real.log (p i) - s * Real.log (r i))) 0 := by
    have hterm : ∀ i ∈ (Finset.univ : Finset ι),
        HasDerivAt (fun t : ℝ ↦ p i * Real.exp (t * (Real.log (p i) - s * Real.log (r i))))
          (p i * (Real.log (p i) - s * Real.log (r i))) 0 := fun i _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ t * (Real.log (p i) - s * Real.log (r i)))
          (Real.log (p i) - s * Real.log (r i)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (Real.log (p i) - s * Real.log (r i))
      simpa using (h1.exp).const_mul (p i)
    simpa [F] using HasDerivAt.fun_sum hterm
  have hslope : Tendsto (fun t : ℝ ↦ (F t - F 0) / t) (𝓝[>] 0)
      (𝓝 (∑ i : ι, p i * (Real.log (p i) - s * Real.log (r i)))) := by
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ ht ↦ ne_of_gt ht
    have h := (hasDerivAt_iff_tendsto_slope.mp hFderiv).mono_left (nhdsWithin_mono 0 hsub)
    refine h.congr fun t ↦ ?_
    rw [slope_def_field, sub_zero]
  obtain ⟨t, ht_pos, ht_neg⟩ : ∃ t : ℝ, 0 < t ∧ (F t - 1) / t < 0 := by
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (F t - 1) / t < 0 := by
      simpa [hF0] using hslope.eventually (gt_mem_nhds hderiv_neg)
    obtain ⟨t, ht⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨t, ht.2, ht.1⟩
  have hFt_lt1 : F t < 1 := by
    have hsub : F t - 1 < 0 := by simpa using (div_lt_iff₀ ht_pos).mp ht_neg
    linarith
  refine ⟨1 + t, by linarith, ?_⟩
  have hq : 1 < 1 + t := by linarith
  have hsum_eq : ∑ i : ι, (p i) ^ (1 + t) * (r i) ^ (-(s * (1 + t - 1))) = F t := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.rpow_def_of_pos (hp0 i), Real.rpow_def_of_pos (hr0 i)]
    conv_rhs => arg 1; rw [← Real.exp_log (hp0 i)]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hlt_tau : s * (1 + t - 1) < shmerkinTau r p (1 + t) := by
    by_contra! hle
    have h1 := sum_rpow_shmerkinTau_eq_one hr0 hr1 hp0 hp1 hq
    have hmono : ∑ i : ι, (p i) ^ (1 + t) * (r i) ^ (-shmerkinTau r p (1 + t)) ≤
        ∑ i : ι, (p i) ^ (1 + t) * (r i) ^ (-(s * (1 + t - 1))) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge (hr0 i) (hr1 i).le (neg_le_neg hle))
        (Real.rpow_pos_of_pos (hp0 i) _).le
    linarith
  exact (lt_div_iff₀ (by linarith : 0 < 1 + t - 1)).mpr hlt_tau

/-- **Hochman's exact Hausdorff dimension formula for 1D self-similar measures**: for a finite
nonempty 1D affine similarity IFS $f_i(x) = r_i x + t_i$ with signed contractions $0 < |r_i| < 1$
satisfying Hochman's Exponential Separation Condition (`Dynamics.SatisfiesESC`), every affine
self-similar probability measure $\mu$ with positive weights $p_i > 0$, $\sum_i p_i = 1$ has exact
Hausdorff dimension $\min\bigl(1,\, (-\sum_i p_i \log p_i) / (-\sum_i p_i \log |r_i|)\bigr)$
(Hochman, *Ann. of Math.* 180(2), 2014, 773–822; recovered from Shmerkin, *Ann. of Math.* 189(2),
2019, 319–391; Bárány, Simon, and Solomyak, *Self-Similar and Self-Affine Sets and Measures*, AMS
Math. Surveys Monogr. 276, 2023). -/
@[megatheorem_corollary]
theorem hochman_selfSimilar_measure_dim {ι : Type*} [Fintype ι] [Nonempty ι]
    {r t p : ι → ℝ} (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1)
    (hesc : SatisfiesESC r t) {μ : Measure ℝ} (hμ : IsAffineSelfSimilarMeasure r t p μ) :
    MeasureTheory.HasMeasureHausdorffDim μ
      (ENNReal.ofReal (min 1 ((-∑ i, p i * Real.log (p i)) / (-∑ i, p i * Real.log |r i|)))) := by
  have _ := hμ.isProbabilityMeasure
  set d : ℝ := min 1 ((-∑ i, p i * Real.log (p i)) / (-∑ i, p i * Real.log |r i|))
  have hhi : MeasureTheory.upperMeasureHausdorffDim μ ≤ ENNReal.ofReal d :=
    (MeasureTheory.upperMeasureHausdorffDim_eq_measureHausdorffDim μ).trans_le
      (measureHausdorffDim_le_min_entropy_div_lyapunov_abs hr0 hr1 hμ)
  have hlo : ENNReal.ofReal d ≤ MeasureTheory.lowerMeasureHausdorffDim μ := by
    refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
    by_cases ha0 : a = 0
    · rw [ha0]; exact zero_le
    have hatop : a ≠ ⊤ := ne_top_of_lt ha
    set s : ℝ := a.toReal
    have hs0 : 0 < s := ENNReal.toReal_pos ha0 hatop
    have hd_pos : 0 < d := ENNReal.ofReal_pos.mp (zero_le.trans_lt ha)
    have hsd : s < d := by
      simpa [ENNReal.toReal_ofReal hd_pos.le] using
        (ENNReal.toReal_lt_toReal hatop ENNReal.ofReal_ne_top).mpr ha
    obtain ⟨q, hq, hsq⟩ := exists_gt_one_lt_shmerkinTau_div_ssp hr0 hr1 hμ.pos hμ.sum_eq_one
      (hsd.trans_le (min_le_right _ _))
    have hs_min : s ≤ min 1 (shmerkinTau (fun i ↦ |r i|) p q / (q - 1)) :=
      le_min (hsd.trans_le (min_le_left _ _)).le hsq.le
    calc a = ENNReal.ofReal s := (ENNReal.ofReal_toReal hatop).symm
      _ ≤ ENNReal.ofReal (min 1 (shmerkinTau (fun i ↦ |r i|) p q / (q - 1))) :=
          ENNReal.ofReal_le_ofReal hs_min
      _ = MeasureTheory.lqDim μ q := (shmerkin_selfSimilar_lqDim hr0 hr1 hesc hμ hq).symm
      _ ≤ MeasureTheory.lowerMeasureHausdorffDim μ :=
          lqDim_le_lowerMeasureHausdorffDim_ssp μ hq
  have hmid : MeasureTheory.lowerMeasureHausdorffDim μ ≤
      MeasureTheory.upperMeasureHausdorffDim μ :=
    MeasureTheory.lowerMeasureHausdorffDim_le_upperMeasureHausdorffDim
      (IsProbabilityMeasure.ne_zero μ)
  exact ⟨le_antisymm (hmid.trans hhi) hlo, le_antisymm hhi (hlo.trans hmid)⟩

/-- **Hochman's exact Hausdorff dimension formula for 1D self-similar attractors**: for a finite
nonempty 1D affine similarity IFS $f_i(x) = r_i x + t_i$ with signed contractions $0 < |r_i| < 1$
satisfying `Dynamics.SatisfiesESC`, the compact self-similar attractor
$K = \mathrm{range}(\pi_{r, t})$ satisfies $\dim_{\mathrm{H}}(K) = \min\bigl(1,\, s(|r|)\bigr)$. -/
@[megatheorem_corollary]
theorem hochman_selfSimilar_attractor_dim {ι : Type*} [Fintype ι] [Nonempty ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1)
    (hesc : SatisfiesESC r t) :
    dimH (Set.range (affineSimCodingMap r t)) =
      ENNReal.ofReal (min 1 (similarityDim (fun i ↦ |r i|))) := by
  set K := Set.range (affineSimCodingMap r t)
  set s := similarityDim (fun i ↦ |r i|)
  have hs_le : dimH K ≤ ENNReal.ofReal s :=
    dimH_range_affineSimCodingMap_le_similarityDim_abs hr0 hr1
  have h1_le : dimH K ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]
    exact (dimH_mono (subset_univ K)).trans_eq
      (by simpa using Real.dimH_of_nonempty_interior (s := (Set.univ : Set ℝ)) (by simp))
  have hupper : dimH K ≤ ENNReal.ofReal (min 1 s) := by
    rcases le_total 1 s with h | h
    · simpa [min_eq_left h] using h1_le
    · simpa [min_eq_right h] using hs_le
  let _ : MeasurableSpace ι := ⊤
  have _ : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  let p : ι → ℝ := fun i ↦ |r i| ^ s
  have hp0 : ∀ i, 0 < p i := fun i ↦ Real.rpow_pos_of_pos (hr0 i) s
  have hp1 : ∑ i, p i = 1 := sum_rpow_similarityDim_eq_one hr0 hr1
  let μ : Measure ℝ := bernoulliSelfSimilarMeasure r t p
  have hμ : IsAffineSelfSimilarMeasure r t p μ :=
    isAffineSelfSimilarMeasure_bernoulliSelfSimilarMeasure_abs hr0 hr1 hp0 hp1
  have hsupp : μ Kᶜ = 0 := bernoulliSelfSimilarMeasure_support_abs hr0 hr1
  have hdim_μ := (hochman_selfSimilar_measure_dim hr0 hr1 hesc hμ).2
  have hχ_pos : 0 < -∑ i, p i * Real.log |r i| := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_pos (fun i _ ↦ by nlinarith [hp0 i, Real.log_neg (hr0 i) (hr1 i)])
      Finset.univ_nonempty
  have hent_eq : (-∑ i, p i * Real.log (p i)) / (-∑ i, p i * Real.log |r i|) = s := by
    have hnum : -∑ i, p i * Real.log (p i) = s * (-∑ i, p i * Real.log |r i|) := by
      have hterm : ∀ i : ι, p i * Real.log (p i) = s * (p i * Real.log |r i|) := fun i ↦ by
        dsimp [p]; rw [Real.log_rpow (hr0 i)]; ring
      simp_rw [hterm, ← Finset.mul_sum]; ring
    rw [hnum, mul_div_cancel_right₀ s hχ_pos.ne']
  rw [hent_eq] at hdim_μ
  exact le_antisymm hupper
    (hdim_μ ▸ MeasureTheory.upperMeasureHausdorffDim_le_of_compl_eq_zero hsupp)

/-- **Shmerkin's exact integral $L^q$-dimension formula for 1D self-similar measures**: under
`Dynamics.SatisfiesESC` for signed contractions $0 < |r_i| < 1$ and any $q > 1$, every affine
self-similar probability measure $\mu$ satisfies
`integralLqDim μ q = ENNReal.ofReal (min 1 (shmerkinTau |r| p q / (q - 1)))`. -/
@[megatheorem_corollary]
theorem shmerkin_selfSimilar_integralLqDim {ι : Type*} [Fintype ι] [Nonempty ι]
    {r t p : ι → ℝ} (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1)
    (hesc : SatisfiesESC r t) {μ : Measure ℝ} (hμ : IsAffineSelfSimilarMeasure r t p μ)
    {q : ℝ} (hq : 1 < q) :
    MeasureTheory.integralLqDim μ q =
      ENNReal.ofReal (min 1 (shmerkinTau (fun i ↦ |r i|) p q / (q - 1))) := by
  have _ := hμ.isProbabilityMeasure
  rw [MeasureTheory.integralLqDim_eq_lqDim μ hq, shmerkin_selfSimilar_lqDim hr0 hr1 hesc hμ hq]

end MegatheoremCorollaries

/-! ### Section 3: Unconditional Homogeneous Erdős–Kahane Polynomial Fourier Decay -/

section ErdosKahaneFourierDecay

/-- **Erdős–Kahane / Mosquera–Shmerkin / Solomyak polynomial Fourier decay for homogeneous
self-similar measures** (proved unconditionally under standard Lean axioms): there exists an
exceptional set $E \subseteq (0, 1)$ with $\dim_{\mathrm{H}}(E) = 0$ such that for every
contraction ratio $\rho \in (0, 1) \setminus E$, every $m \in \mathbb{N}$, every translation vector
$t : \mathrm{Fin}\, m \to \mathbb{R}$ with at least two distinct entries, and every positive
probability vector $p : \mathrm{Fin}\, m \to (0, \infty)$ with $\sum_i p_i = 1$, the homogeneous
self-similar measure `bernoulliSelfSimilarMeasure (fun _ ↦ ρ) t p` satisfies
`MeasureTheory.HasPolynomialFourierDecay` (Erdős, *Amer. J. Math.* 62, 1940, 180–186; Kahane,
*Colloq. Math.* 22, 1971, 107–114; Mosquera and Shmerkin, *Math. Proc. Cambridge Philos. Soc.*
164(2), 2018, 217–238; Solomyak, *Proc. Amer. Math. Soc.* 149(8), 2021, 3277–3291). -/
theorem erdosKahane_homogeneous_fourierDecay :
    ∃ E : Set ℝ, E ⊆ Set.Ioo 0 1 ∧ dimH E = 0 ∧
      ∀ ρ ∈ Set.Ioo (0 : ℝ) 1 \ E,
      ∀ (m : ℕ) (t p : Fin m → ℝ),
        (∃ i j : Fin m, t i ≠ t j) →
        (∀ i, 0 < p i) → (∑ i, p i = 1) →
        MeasureTheory.HasPolynomialFourierDecay
          (bernoulliSelfSimilarMeasure (fun _ : Fin m ↦ ρ) t p) := by
  refine ⟨PaperLib.Dynamics.erdosKahaneExceptionalSet,
    PaperLib.Dynamics.erdosKahaneExceptionalSet_subset_Ioo,
    PaperLib.Dynamics.dimH_erdosKahaneExceptionalSet, fun ρ hρ m t p ht hp0 hp1 ↦ ?_⟩
  have hek : PaperLib.Dynamics.HasErdosKahaneDiophantineProperty ρ⁻¹ := by
    by_contra hnot
    exact hρ.2 (PaperLib.Dynamics.mem_erdosKahaneExceptionalSet hρ.1.1 hρ.1.2 hnot)
  exact PaperLib.Dynamics.hasPolynomialFourierDecay_of_hasErdosKahaneDiophantineProperty
    hρ.1.1 hρ.1.2 hek ht hp0 hp1

universe u

/-- Universe-polymorphic finite-alphabet form of
`PaperLib.Dynamics.erdosKahane_homogeneous_fourierDecay` (proved unconditionally under standard
Lean axioms): there exists a universal set $E \subseteq (0, 1)$ with $\dim_{\mathrm{H}}(E) = 0$
such that for every $\rho \in (0, 1) \setminus E$, every finite discrete measurable alphabet
$\iota : \mathrm{Type}\, u$, every translation vector $t : \iota \to \mathbb{R}$ with at least two
distinct values, and every positive probability vector $p : \iota \to \mathbb{R}$, the homogeneous
self-similar measure `bernoulliSelfSimilarMeasure (fun _ : ι ↦ ρ) t p` has polynomial Fourier
decay. -/
theorem erdosKahane_homogeneous_fourierDecay_fintype :
    ∃ E : Set ℝ, E ⊆ Set.Ioo 0 1 ∧ dimH E = 0 ∧
      ∀ ρ ∈ Set.Ioo (0 : ℝ) 1 \ E,
      ∀ {ι : Type u} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
        (t p : ι → ℝ),
        (∃ i j : ι, t i ≠ t j) →
        (∀ i, 0 < p i) → (∑ i, p i = 1) →
        MeasureTheory.HasPolynomialFourierDecay
          (bernoulliSelfSimilarMeasure (fun _ : ι ↦ ρ) t p) := by
  refine ⟨PaperLib.Dynamics.erdosKahaneExceptionalSet,
    PaperLib.Dynamics.erdosKahaneExceptionalSet_subset_Ioo,
    PaperLib.Dynamics.dimH_erdosKahaneExceptionalSet, fun ρ hρ {ι} _ _ _ t p ht hp0 hp1 ↦ ?_⟩
  have hek : PaperLib.Dynamics.HasErdosKahaneDiophantineProperty ρ⁻¹ := by
    by_contra hnot
    exact hρ.2 (PaperLib.Dynamics.mem_erdosKahaneExceptionalSet hρ.1.1 hρ.1.2 hnot)
  exact PaperLib.Dynamics.hasPolynomialFourierDecay_of_hasErdosKahaneDiophantineProperty
    hρ.1.1 hρ.1.2 hek ht hp0 hp1

end ErdosKahaneFourierDecay

/-! ### Section 4: Unmarked Base Cases and Sharpness Witnesses Under Standard Lean Axioms -/

section BaseCasesAndSharpness

private lemma finset_sum_measure_apply_ssp {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    (f : ι → Measure Ω) (A : Set Ω) : (∑ i ∈ s, f i) A = ∑ i ∈ s, f i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma isAffineSelfSimilarMeasure_dirac_of_forall_fixed {ι : Type*} [Fintype ι]
    {r t p : ι → ℝ} (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) {x₀ : ℝ}
    (hfix : ∀ i, affineSimIFS r t i x₀ = x₀) :
    IsAffineSelfSimilarMeasure r t p (Measure.dirac x₀) := by
  refine isAffineSelfSimilarMeasure_iff.mpr ⟨inferInstance, hp0, hp1, ?_⟩
  ext s hs
  rw [finset_sum_measure_apply_ssp]
  have hterm : ∀ i : ι,
      (ENNReal.ofReal (p i) • (Measure.dirac x₀).map (affineSimIFS r t i)) s =
        ENNReal.ofReal (p i) * Measure.dirac x₀ s := fun i ↦ by
    have hm : Measurable (affineSimIFS r t i) := by
      rw [affineSimIFS_def]; fun_prop
    have hpre : x₀ ∈ affineSimIFS r t i ⁻¹' s ↔ x₀ ∈ s := by rw [Set.mem_preimage, hfix i]
    rw [smul_apply, smul_eq_mul, Measure.map_apply hm hs]
    congr 1
    by_cases hxs : x₀ ∈ s <;>
      simp [Measure.dirac_apply' x₀ (hm hs), Measure.dirac_apply' x₀ hs, hpre.mpr,
        mt hpre.mp, hxs]
  simp_rw [hterm, ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hp0 i).le, hp1,
    ENNReal.ofReal_one, one_mul]

private lemma eq_dirac_of_isAffineSelfSimilarMeasure_of_forall_fixed {ι : Type*} [Fintype ι]
    {r t p : ι → ℝ} (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1)
    {μ : Measure ℝ} (hμ : IsAffineSelfSimilarMeasure r t p μ) {x₀ : ℝ}
    (hfix : ∀ i, affineSimIFS r t i x₀ = x₀) :
    μ = Measure.dirac x₀ := by
  let _ : MeasurableSpace ι := ⊤
  have _ : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  have hdir := isAffineSelfSimilarMeasure_dirac_of_forall_fixed hμ.pos hμ.sum_eq_one hfix
  exact (eq_bernoulliSelfSimilarMeasure_of_isAffineSelfSimilarMeasure_abs hr0 hr1 hμ).trans
    (eq_bernoulliSelfSimilarMeasure_of_isAffineSelfSimilarMeasure_abs hr0 hr1 hdir).symm

private lemma range_affineSimCodingMap_eq_singleton_of_forall_fixed {ι : Type*} [Finite ι]
    [Nonempty ι] {r t : ι → ℝ} (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) {x₀ : ℝ}
    (hfix : ∀ i, affineSimIFS r t i x₀ = x₀) :
    Set.range (affineSimCodingMap r t) = {x₀} := by
  symm
  refine eq_range_affineSimCodingMap_of_iUnion_eq_abs hr0 hr1 isCompact_singleton
    (singleton_nonempty x₀) ?_
  ext y
  simp only [mem_iUnion, mem_image, mem_singleton_iff, exists_eq_left, hfix, exists_const]
  exact eq_comm

private lemma dyadicLqSum_dirac (x₀ : ℝ) {q : ℝ} (hq : 0 < q) (m : ℕ) :
    dyadicLqSum (Measure.dirac x₀) q m = 1 := by
  have huniv : x₀ ∈ ⋃ k : ℤ, dyadicInterval m k := by
    rw [iUnion_dyadicInterval]; exact mem_univ x₀
  obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp huniv
  rw [dyadicLqSum_def, tsum_eq_single k₀]
  · simp [Measure.dirac_apply' x₀ (measurableSet_dyadicInterval m k₀), hk₀]
  · intro k hk
    have hnot : x₀ ∉ dyadicInterval m k := fun hmem ↦
      Set.disjoint_left.mp (pairwise_disjoint_dyadicInterval m hk) hmem hk₀
    simp [Measure.dirac_apply' x₀ (measurableSet_dyadicInterval m k), hnot,
      ENNReal.zero_rpow_of_pos hq]

private lemma lqDim_dirac (x₀ : ℝ) {q : ℝ} (hq : 1 < q) :
    MeasureTheory.lqDim (Measure.dirac x₀) q = 0 := by
  rw [lqDim_def]
  have h0 : (fun m : ℕ ↦ ENNReal.ofReal
      (-Real.log (dyadicLqSum (Measure.dirac x₀) q m).toReal /
        ((q - 1) * (m : ℝ) * Real.log 2))) = fun _ ↦ (0 : ℝ≥0∞) := by
    ext m; rw [dyadicLqSum_dirac x₀ (zero_lt_one.trans hq) m]; simp
  rw [h0, liminf_const]

/-- **Single-branch unconditional base case for Hausdorff dimension**: when `Fintype.card ι = 1`,
every affine self-similar probability measure $\mu$ for signed contractions $0 < |r_i| < 1$ is a
Dirac mass at the unique fixed point and satisfies `HasMeasureHausdorffDim μ 0` unconditionally
under standard Lean axioms. -/
theorem hasMeasureHausdorffDim_zero_of_card_eq_one {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι = 1) {r t p : ι → ℝ}
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1)
    {μ : Measure ℝ} (hμ : IsAffineSelfSimilarMeasure r t p μ) :
    MeasureTheory.HasMeasureHausdorffDim μ 0 := by
  obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hcard
  let x₀ : ℝ := t i₀ / (1 - r i₀)
  have h1r : 1 - r i₀ ≠ 0 := by
    have hlt : r i₀ < 1 := (le_abs_self _).trans_lt (hr1 i₀)
    linarith
  have hfix : ∀ i : ι, affineSimIFS r t i x₀ = x₀ := fun i ↦ by
    rw [hi₀ i, affineSimIFS_apply]; dsimp [x₀]; field_simp [h1r]; ring
  rw [eq_dirac_of_isAffineSelfSimilarMeasure_of_forall_fixed hr0 hr1 hμ hfix]
  exact MeasureTheory.hasMeasureHausdorffDim_dirac x₀

/-- **Single-branch unconditional base case for $L^q$-dimension**: when `Fintype.card ι = 1`,
every affine self-similar probability measure $\mu$ for signed contractions $0 < |r_i| < 1$ and
every $q > 1$ satisfy `lqDim μ q = 0` unconditionally under standard Lean axioms. -/
theorem lqDim_eq_zero_of_card_eq_one {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι = 1) {r t p : ι → ℝ}
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1)
    {μ : Measure ℝ} (hμ : IsAffineSelfSimilarMeasure r t p μ)
    {q : ℝ} (hq : 1 < q) :
    MeasureTheory.lqDim μ q = 0 := by
  obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hcard
  let x₀ : ℝ := t i₀ / (1 - r i₀)
  have h1r : 1 - r i₀ ≠ 0 := by
    have hlt : r i₀ < 1 := (le_abs_self _).trans_lt (hr1 i₀)
    linarith
  have hfix : ∀ i : ι, affineSimIFS r t i x₀ = x₀ := fun i ↦ by
    rw [hi₀ i, affineSimIFS_apply]; dsimp [x₀]; field_simp [h1r]; ring
  rw [eq_dirac_of_isAffineSelfSimilarMeasure_of_forall_fixed hr0 hr1 hμ hfix]
  exact lqDim_dirac x₀ hq

/-- **Sharpness of `SatisfiesESC` in Hochman's attractor dimension formula**: for the two-branch
overlapping IFS $f_0(x) = \frac{1}{3} x$, $f_1(x) = \frac{1}{3} x$ (`HasExactOverlap`), the
attractor has Hausdorff dimension $0$, strictly smaller than $\min\bigl(1,\, s(|r|)\bigr) > 0$. -/
theorem dimH_range_lt_of_exactOverlap :
    let r : Fin 2 → ℝ := fun _ ↦ 1 / 3
    let t : Fin 2 → ℝ := fun _ ↦ 0
    HasExactOverlap r t ∧
      dimH (Set.range (affineSimCodingMap r t)) = 0 ∧
      0 < ENNReal.ofReal (min 1 (similarityDim (fun i ↦ |r i|))) := by
  intro r t
  have hr0 : ∀ i : Fin 2, 0 < |r i| := fun _ ↦ by norm_num [r]
  have hr1 : ∀ i : Fin 2, |r i| < 1 := fun _ ↦ by norm_num [r]
  have hover : HasExactOverlap r t :=
    hasExactOverlap_iff.mpr ⟨1, [0], [1], le_rfl, rfl, rfl, by decide, rfl, rfl⟩
  have hrange : Set.range (affineSimCodingMap r t) = {0} :=
    range_affineSimCodingMap_eq_singleton_of_forall_fixed hr0 hr1 fun i ↦ by
      simp [affineSimIFS_apply, r, t]
  have hs_pos : 0 < similarityDim (fun i : Fin 2 ↦ |r i|) :=
    similarityDim_pos (by simp) hr0 hr1
  exact ⟨hover, by rw [hrange, dimH_singleton],
    ENNReal.ofReal_pos.mpr (lt_min zero_lt_one hs_pos)⟩

/-- **Sharpness of `SatisfiesESC` in Hochman's measure formula and Shmerkin's $L^q$-dimension
formula**: for the two-branch overlapping IFS $f_0(x) = \frac{1}{3} x$, $f_1(x) = \frac{1}{3} x$
with uniform weights $p_0 = p_1 = \frac{1}{2}$, the self-similar measure $\mu$ satisfies
`HasMeasureHausdorffDim μ 0` and `lqDim μ 2 = 0`, whereas both the Hochman entropy/Lyapunov bound
and the Shmerkin $\tau(2)/(2 - 1)$ bound are strictly positive. -/
theorem measureDim_and_lqDim_lt_of_exactOverlap :
    let r : Fin 2 → ℝ := fun _ ↦ 1 / 3
    let t : Fin 2 → ℝ := fun _ ↦ 0
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let μ : Measure ℝ := bernoulliSelfSimilarMeasure r t p
    HasExactOverlap r t ∧
      IsAffineSelfSimilarMeasure r t p μ ∧
      MeasureTheory.HasMeasureHausdorffDim μ 0 ∧
      0 < ENNReal.ofReal
        (min 1 ((-∑ i, p i * Real.log (p i)) / (-∑ i, p i * Real.log |r i|))) ∧
      MeasureTheory.lqDim μ 2 = 0 ∧
      0 < ENNReal.ofReal (min 1 (shmerkinTau (fun i ↦ |r i|) p 2 / (2 - 1))) := by
  intro r t p μ
  have hr0 : ∀ i : Fin 2, 0 < |r i| := fun _ ↦ by norm_num [r]
  have hr1 : ∀ i : Fin 2, |r i| < 1 := fun _ ↦ by norm_num [r]
  have hp0 : ∀ i : Fin 2, 0 < p i := fun _ ↦ by norm_num [p]
  have hp1 : ∑ i : Fin 2, p i = 1 := by simp [p]
  have hover : HasExactOverlap r t :=
    hasExactOverlap_iff.mpr ⟨1, [0], [1], le_rfl, rfl, rfl, by decide, rfl, rfl⟩
  have hμ : IsAffineSelfSimilarMeasure r t p μ :=
    isAffineSelfSimilarMeasure_bernoulliSelfSimilarMeasure_abs hr0 hr1 hp0 hp1
  have hμ_dir : μ = Measure.dirac 0 :=
    eq_dirac_of_isAffineSelfSimilarMeasure_of_forall_fixed hr0 hr1 hμ fun i ↦ by
      simp [affineSimIFS_apply, r, t]
  have hent_pos :
      0 < (-∑ i : Fin 2, p i * Real.log (p i)) / (-∑ i : Fin 2, p i * Real.log |r i|) := by
    refine div_pos ?_ ?_
    · rw [← Finset.sum_neg_distrib]
      exact Finset.sum_pos (fun i _ ↦ by
        nlinarith [hp0 i, Real.log_neg (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)])
        Finset.univ_nonempty
    · rw [← Finset.sum_neg_distrib]
      exact Finset.sum_pos (fun i _ ↦ by
        nlinarith [hp0 i, Real.log_neg (hr0 i) (hr1 i)]) Finset.univ_nonempty
  have htau_pos : 0 < shmerkinTau (fun i : Fin 2 ↦ |r i|) p 2 / (2 - 1) :=
    div_pos (shmerkinTau_pos (by simp) hr0 hr1 hp0 hp1 one_lt_two) (by norm_num)
  exact ⟨hover, hμ, hμ_dir ▸ MeasureTheory.hasMeasureHausdorffDim_dirac 0,
    ENNReal.ofReal_pos.mpr (lt_min zero_lt_one hent_pos),
    hμ_dir ▸ lqDim_dirac 0 one_lt_two,
    ENNReal.ofReal_pos.mpr (lt_min zero_lt_one htau_pos)⟩

/-- When all translations of a homogeneous contraction IFS $f_i(x) = \rho x + c$ ($\rho \in (0, 1)$)
coincide, `bernoulliSelfSimilarMeasure (fun _ ↦ ρ) t p` collapses to `Measure.dirac (c / (1 - ρ))`
for every $\rho \in (0, 1)$. -/
theorem bernoulliSelfSimilarMeasure_const_trans_eq_dirac {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {ρ c : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {t p : ι → ℝ} (ht : ∀ i, t i = c)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    bernoulliSelfSimilarMeasure (fun _ : ι ↦ ρ) t p = Measure.dirac (c / (1 - ρ)) := by
  have hr0 : ∀ _ : ι, 0 < |ρ| := fun _ ↦ abs_pos.mpr hρ0.ne'
  have hr1 : ∀ _ : ι, |ρ| < 1 := fun _ ↦ by rwa [abs_of_pos hρ0]
  have hμ : IsAffineSelfSimilarMeasure (fun _ : ι ↦ ρ) t p
      (bernoulliSelfSimilarMeasure (fun _ : ι ↦ ρ) t p) :=
    isAffineSelfSimilarMeasure_bernoulliSelfSimilarMeasure_abs hr0 hr1 hp0 hp1
  have h1ρ : 1 - ρ ≠ 0 := by linarith
  refine eq_dirac_of_isAffineSelfSimilarMeasure_of_forall_fixed hr0 hr1 hμ fun i ↦ ?_
  rw [affineSimIFS_apply, ht i]; field_simp [h1ρ]; ring

/-- **Sharpness of the distinct-translation hypothesis `∃ i j, t i ≠ t j` in
`PaperLib.Dynamics.erdosKahane_homogeneous_fourierDecay`**: when all translations equal a constant
$c$, `bernoulliSelfSimilarMeasure (fun _ ↦ ρ) t p` fails `MeasureTheory.HasPolynomialFourierDecay`
for every $\rho \in (0, 1)$ (with no exceptional set). -/
theorem not_hasPolynomialFourierDecay_bernoulliSelfSimilarMeasure_const_trans
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {ρ c : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {t p : ι → ℝ} (ht : ∀ i, t i = c)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    ¬ MeasureTheory.HasPolynomialFourierDecay
      (bernoulliSelfSimilarMeasure (fun _ : ι ↦ ρ) t p) := by
  rw [bernoulliSelfSimilarMeasure_const_trans_eq_dirac hρ0 hρ1 ht hp0 hp1]
  exact MeasureTheory.not_hasPolynomialFourierDecay_dirac (c / (1 - ρ))

example :
    (∀ E : Set ℝ, dimH E = 0 → (Set.Ioo (0 : ℝ) 1 \ E).Nonempty) ∧
    (let t : Fin 2 → ℝ := ![0, 1]
     let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
     (∃ i j : Fin 2, t i ≠ t j) ∧ (∀ i, 0 < p i) ∧ ∑ i, p i = 1) ∧
    (let r : Fin 2 → ℝ := fun _ ↦ -1 / 3
     let t : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 3 else 1
     let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
     let μ : Measure ℝ := bernoulliSelfSimilarMeasure r t p
     (∀ i, 0 < |r i|) ∧ (∀ i, |r i| < 1) ∧ SatisfiesESC r t ∧
       IsAffineSelfSimilarMeasure r t p μ ∧ (1 : ℝ) < 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro E hE
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
    have hdim_Ioo : dimH (Set.Ioo (0 : ℝ) 1) = 1 := by
      have hint : (interior (Set.Ioo (0 : ℝ) 1)).Nonempty := by
        rw [isOpen_Ioo.interior_eq]
        exact Set.nonempty_Ioo.mpr zero_lt_one
      have h := Real.dimH_of_nonempty_interior hint
      rw [Module.finrank_self, Nat.cast_one] at h
      exact h
    have hle : (1 : ℝ≥0∞) ≤ 0 := by
      rw [← hdim_Ioo, ← hE]
      exact dimH_mono hne
    exact one_ne_zero (le_antisymm hle zero_le)
  · intro t p
    have ht : t 0 ≠ t 1 := by
      change (0 : ℝ) ≠ 1
      exact zero_ne_one
    exact ⟨⟨0, 1, ht⟩, fun _ ↦ by norm_num [p], by simp [p]⟩
  · intro r t p μ
    have hr0 : ∀ i : Fin 2, 0 < |r i| := fun _ ↦ by norm_num [r]
    have hr1 : ∀ i : Fin 2, |r i| < 1 := fun _ ↦ by norm_num [r]
    have hp0 : ∀ i : Fin 2, 0 < p i := fun _ ↦ by norm_num [p]
    have hp1 : ∑ i : Fin 2, p i = 1 := by simp [p]
    have hesc : SatisfiesESC r t :=
      IsStronglyExpSeparated.satisfiesESC isStronglyExpSeparated_signedCantorIFS
    have hμ : IsAffineSelfSimilarMeasure r t p μ :=
      isAffineSelfSimilarMeasure_bernoulliSelfSimilarMeasure_abs hr0 hr1 hp0 hp1
    exact ⟨hr0, hr1, hesc, hμ, one_lt_two⟩

end BaseCasesAndSharpness

end PaperLib.Dynamics

end
