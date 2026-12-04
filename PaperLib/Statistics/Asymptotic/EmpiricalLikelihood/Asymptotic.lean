module

public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import PaperLib.Statistics.Asymptotic.EmpiricalLikelihood.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Quantile

import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Triangular-Array Wilks Asymptotics for Empirical, Adjusted, and Transformed Empirical Likelihood

This module establishes the triangular-array Wilks $\chi^2_1$ asymptotic theory for Owen's profile
empirical likelihood (EL), Chen–Variyath–Abraham's adjusted empirical likelihood (AEL),
Jing–Tsao–Zhou's transformed empirical likelihood (TEL), and Stewart–Ning's transformed adjusted
empirical likelihood (TAEL), together with Lagrange multiplier consistency, Studentized scale-ratio
transfer, and asymptotic $(1 - \alpha)$ confidence-region coverage under standard Lean axioms.

1. **Extended-real modified log-likelihood ratios (`aelLogLikRatioEReal`, `telLogLikRatioEReal`,
   `taelLogLikRatioEReal`)**: `ℝ≥0∞`-valued statistics taking value `⊤` when the underlying
   profile likelihood vanishes (and `γ < 1` for TEL), preventing the `ENNReal.toReal ⊤ = 0`
   default from spuriously admitting infeasible parameter values into confidence regions.
2. **Triangular-array multiplier consistency and scaled Owen Wilks theorem
   (`tendsto_measureReal_empLikLambda_ge`, `tendstoInDistribution_empLikWilksStat_scaled`)**:
   if $W_{n,i}$ ($i \in \mathrm{Fin}(m_n)$ with $m_n \to \infty$) satisfies
   $m_n^{-1} \sum_i W_{n,i}^2 \xrightarrow{p} \sigma_p^2 > 0$,
   $m_n^{-1/2} \sum_i W_{n,i} \xrightarrow{d} \mathcal{N}(0, \sigma_v^2)$, and
   $m_n^{-1/2} \max_i |W_{n,i}| \xrightarrow{p} 0$, then the convex-hull infeasibility probability
   vanishes, the Lagrange multiplier $\lambda(W_{n,\cdot}) \xrightarrow{p} 0$, and via
   `abs_empLikWilksStat_sub_empLikSelfNormSq_le`,
   $(\sigma_p^2 / \sigma_v^2)\,\mathrm{empLikWilksStat}(W_{n,\cdot}) \xrightarrow{d} \chi^2_1$.
3. **AEL, TEL, and TAEL Wilks asymptotics (`tendstoInDistribution_aelLogLikRatio_chiSquared`,
   `tendstoInDistribution_telLogLikRatio_chiSquared`,
   `tendstoInDistribution_taelLogLikRatio_chiSquared`)**: preservation of the scaled $\chi^2_1$
   limit under random or deterministic AEL augmentation $a_n / (n + 1) \xrightarrow{p} 0$ (in
   particular $a_n = o_p(n^{2/3})$ or $a_n = \max\{1, \frac{1}{2}\log(n + 1)\}$) and under the
   Jing–Tsao–Zhou calibration $T_{n+1, \gamma}$ for $\gamma \in [0, 1]$.
4. **Studentized scale-ratio Slutsky transfer and $(1 - \alpha)$ coverage**: replacing the unknown
   scale factor $\sigma_p^2 / \sigma_v^2$ by consistent plug-in estimators
   $\widehat{\sigma}_p^2 / \widehat{\sigma}_v^2$ preserves the $\chi^2_1$ limit and yields
   asymptotic $(1 - \alpha)$ coverage at level $\chi^2_{1, 1 - \alpha}$.

## Main declarations

- Extended-real statistics: `PaperLib.ProbabilityTheory.aelLogLikRatioEReal`,
  `PaperLib.ProbabilityTheory.aelLogLikRatioEReal_def`,
  `PaperLib.ProbabilityTheory.telLogLikRatioEReal`,
  `PaperLib.ProbabilityTheory.telLogLikRatioEReal_def`,
  `PaperLib.ProbabilityTheory.taelLogLikRatioEReal`,
  `PaperLib.ProbabilityTheory.taelLogLikRatioEReal_def`,
  `PaperLib.ProbabilityTheory.aelLogLikRatioEReal_of_pos`,
  `PaperLib.ProbabilityTheory.aelLogLikRatioEReal_le_ofReal_iff`,
  `PaperLib.ProbabilityTheory.telLogLikRatioEReal_of_pos`,
  `PaperLib.ProbabilityTheory.telLogLikRatioEReal_le_ofReal_iff`,
  `PaperLib.ProbabilityTheory.taelLogLikRatioEReal_of_pos`,
  `PaperLib.ProbabilityTheory.taelLogLikRatioEReal_le_ofReal_iff`.
- Triangular-array feasibility, multiplier consistency, and Wilks $\chi^2_1$ theorems:
  `PaperLib.ProbabilityTheory.tendsto_measureReal_empLikProfile_eq_zero`,
  `PaperLib.ProbabilityTheory.tendsto_measureReal_empLikLambda_ge`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_empLikWilksStat_scaled`,
  `PaperLib.ProbabilityTheory.tendsto_measureReal_aelLambda_ge`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_aelLogLikRatio_chiSquared`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_telLogLikRatio_chiSquared`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_taelLogLikRatio_chiSquared`.
- Studentized scale-ratio transfer and coverage:
  `PaperLib.ProbabilityTheory.tendstoInDistribution_div_mul_chiSquared`,
  `PaperLib.ProbabilityTheory.tendsto_measureReal_empLogLikRatioEReal_le_quantile`,
  `PaperLib.ProbabilityTheory.tendsto_measureReal_aelLogLikRatioEReal_le_quantile`,
  `PaperLib.ProbabilityTheory.tendsto_measureReal_telLogLikRatioEReal_le_quantile`,
  `PaperLib.ProbabilityTheory.tendsto_measureReal_taelLogLikRatioEReal_le_quantile`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Extended-Real Modified Log-Likelihood Ratios -/

/-- The extended-real adjusted empirical log-likelihood ratio in `ℝ≥0∞`. -/
def aelLogLikRatioEReal {n : ℕ} (a : ℝ) (w : Fin n → ℝ) : ℝ≥0∞ :=
  empLogLikRatioEReal (aelAugment a w)

/-- Definitional unfolding of `aelLogLikRatioEReal`. -/
lemma aelLogLikRatioEReal_def {n : ℕ} (a : ℝ) (w : Fin n → ℝ) :
    aelLogLikRatioEReal a w = empLogLikRatioEReal (aelAugment a w) := by rfl

/-- When `0 < n` and `0 < a`, `aelLogLikRatioEReal a w` is finite and equals
`ENNReal.ofReal (aelLogLikRatio a w)`. -/
@[simp]
lemma aelLogLikRatioEReal_of_pos {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) (w : Fin n → ℝ) :
    aelLogLikRatioEReal a w = ENNReal.ofReal (aelLogLikRatio a w) := by
  have hpos := aelProfile_pos hn ha w
  rw [aelProfile_def] at hpos
  rw [aelLogLikRatioEReal_def, aelLogLikRatio_def, empLogLikRatioEReal_of_pos hpos]

/-- Threshold comparison `aelLogLikRatioEReal a w ≤ ENNReal.ofReal c` for `0 < n`, `0 < a`, and
`0 ≤ c`. -/
lemma aelLogLikRatioEReal_le_ofReal_iff {n : ℕ} (hn : 0 < n) {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (w : Fin n → ℝ) :
    aelLogLikRatioEReal a w ≤ ENNReal.ofReal c ↔ aelLogLikRatio a w ≤ c := by
  rw [aelLogLikRatioEReal_of_pos hn ha w, ENNReal.ofReal_le_ofReal_iff hc]

/-- The extended-real transformed empirical log-likelihood ratio in `ℝ≥0∞`, taking value `⊤` when
`empLikProfile w = 0` and `γ < 1` so infeasible configurations are excluded from sublevel sets. -/
def telLogLikRatioEReal {n : ℕ} (γ : ℝ) (w : Fin n → ℝ) : ℝ≥0∞ :=
  if empLikProfile w = 0 ∧ γ < 1 then ⊤ else ENNReal.ofReal (telLogLikRatio γ w)

/-- Definitional unfolding of `telLogLikRatioEReal`. -/
lemma telLogLikRatioEReal_def {n : ℕ} (γ : ℝ) (w : Fin n → ℝ) :
    telLogLikRatioEReal γ w =
      if empLikProfile w = 0 ∧ γ < 1 then ⊤ else ENNReal.ofReal (telLogLikRatio γ w) := by rfl

/-- When `0 < empLikProfile w`, `telLogLikRatioEReal γ w` equals
`ENNReal.ofReal (telLogLikRatio γ w)`. -/
@[simp]
lemma telLogLikRatioEReal_of_pos {n : ℕ} {γ : ℝ} {w : Fin n → ℝ} (hw : 0 < empLikProfile w) :
    telLogLikRatioEReal γ w = ENNReal.ofReal (telLogLikRatio γ w) := by
  rw [telLogLikRatioEReal_def, ite_eq_right_iff.mpr fun h => absurd h.1 hw.ne']

/-- For `γ < 1` and `0 ≤ c`, `telLogLikRatioEReal γ w ≤ ENNReal.ofReal c` holds if and only if
`0 < empLikProfile w` and `telLogLikRatio γ w ≤ c`. -/
lemma telLogLikRatioEReal_le_ofReal_iff {n : ℕ} {γ c : ℝ} (hγ : γ < 1) (hc : 0 ≤ c)
    (w : Fin n → ℝ) :
    telLogLikRatioEReal γ w ≤ ENNReal.ofReal c ↔
      0 < empLikProfile w ∧ telLogLikRatio γ w ≤ c := by
  rw [telLogLikRatioEReal_def]
  split_ifs with h
  · simp [h.1]
  · push Not at h
    have hpos : 0 < empLikProfile w :=
      lt_of_le_of_ne (empLikProfile_nonneg w) (Ne.symm fun h0 => not_lt_of_ge (h h0) hγ)
    simp [hpos, ENNReal.ofReal_le_ofReal_iff hc]

/-- The extended-real transformed adjusted empirical log-likelihood ratio in `ℝ≥0∞`. -/
def taelLogLikRatioEReal {n : ℕ} (a γ : ℝ) (w : Fin n → ℝ) : ℝ≥0∞ :=
  if aelProfile a w = 0 ∧ γ < 1 then ⊤ else ENNReal.ofReal (taelLogLikRatio a γ w)

/-- Definitional unfolding of `taelLogLikRatioEReal`. -/
lemma taelLogLikRatioEReal_def {n : ℕ} (a γ : ℝ) (w : Fin n → ℝ) :
    taelLogLikRatioEReal a γ w =
      if aelProfile a w = 0 ∧ γ < 1 then ⊤ else ENNReal.ofReal (taelLogLikRatio a γ w) := by rfl

/-- When `0 < n` and `0 < a`, `taelLogLikRatioEReal a γ w` equals
`ENNReal.ofReal (taelLogLikRatio a γ w)`. -/
@[simp]
lemma taelLogLikRatioEReal_of_pos {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) (γ : ℝ)
    (w : Fin n → ℝ) :
    taelLogLikRatioEReal a γ w = ENNReal.ofReal (taelLogLikRatio a γ w) := by
  have hpos := aelProfile_pos hn ha w
  rw [taelLogLikRatioEReal_def, ite_eq_right_iff.mpr fun h => absurd h.1 hpos.ne']

/-- For `0 < n`, `0 < a`, and `0 ≤ c`, `taelLogLikRatioEReal a γ w ≤ ENNReal.ofReal c` holds if and
only if `taelLogLikRatio a γ w ≤ c`. -/
lemma taelLogLikRatioEReal_le_ofReal_iff {n : ℕ} (hn : 0 < n) {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (γ : ℝ) (w : Fin n → ℝ) :
    taelLogLikRatioEReal a γ w ≤ ENNReal.ofReal c ↔ taelLogLikRatio a γ w ≤ c := by
  rw [taelLogLikRatioEReal_of_pos hn ha γ w, ENNReal.ofReal_le_ofReal_iff hc]

/-! ### 2. Triangular-Array Probability Helpers -/

section TriangularArrayHelpers

private def TendstoInProbZero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (Y : (n : ℕ) → Ω n → ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun n => (P n).real {ω | ε ≤ |Y n ω|}) atTop (𝓝 0)

private lemma tendstoInProbZero_of_abs_le {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {Y B : (n : ℕ) → Ω n → ℝ}
    (hle : ∀ n ω, |Y n ω| ≤ B n ω) (hB : TendstoInProbZero P B) :
    TendstoInProbZero P Y := fun ε hε =>
  squeeze_zero (fun _ => measureReal_nonneg)
    (fun n => measureReal_mono (fun ω hω => by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact hω.trans ((hle n ω).trans (le_abs_self _))) (measure_ne_top (P n) _))
    (hB ε hε)

private lemma tendstoInProbZero_add {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Y Z : (n : ℕ) → Ω n → ℝ} (hY : TendstoInProbZero P Y) (hZ : TendstoInProbZero P Z) :
    TendstoInProbZero P (fun n ω => Y n ω + Z n ω) := fun ε hε =>
  squeeze_zero (fun _ => measureReal_nonneg)
    (fun n => (measureReal_mono
      (s₁ := {ω | ε ≤ |Y n ω + Z n ω|})
      (s₂ := {ω | ε / 2 ≤ |Y n ω|} ∪ {ω | ε / 2 ≤ |Z n ω|})
      (fun ω hω => by
        by_contra hnot
        rw [Set.mem_union, not_or] at hnot
        simp only [Set.mem_ofPred_eq] at hω hnot
        linarith [abs_add_le (Y n ω) (Z n ω), not_le.mp hnot.1, not_le.mp hnot.2])
      (measure_ne_top (P n) _)).trans (measureReal_union_le _ _))
    (by simpa using (hY (ε / 2) (half_pos hε)).add (hZ (ε / 2) (half_pos hε)))

private lemma tendstoInProbZero_const_mul {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} (c : ℝ) {Y : (n : ℕ) → Ω n → ℝ}
    (hY : TendstoInProbZero P Y) :
    TendstoInProbZero P (fun n ω => c * Y n ω) := fun ε hε => by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [not_le_of_gt hε]
  · refine ((hY (ε / |c|) (div_pos hε (abs_pos.mpr hc))).congr fun n => ?_)
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, abs_mul]
    rw [div_le_iff₀ (abs_pos.mpr hc), mul_comm]

private lemma tendstoInProbZero_mul_of_bddInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Y B : (n : ℕ) → Ω n → ℝ} (hY : TendstoInProbZero P Y)
    (hB_nn : ∀ n ω, 0 ≤ B n ω)
    (hB : ∀ η > 0, ∃ K > 0, ∀ᶠ n in atTop, (P n).real {ω | K < B n ω} < η) :
    TendstoInProbZero P (fun n ω => Y n ω * B n ω) := fun ε hε => by
  rw [Metric.tendsto_atTop]; intro η hη
  obtain ⟨K, hK_pos, hK⟩ := hB (η / 2) (half_pos hη)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hK
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((hY (ε / K) (div_pos hε hK_pos)).eventually (Iio_mem_nhds (half_pos hη)))
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsub : {ω | ε ≤ |Y n ω * B n ω|} ⊆ {ω | K < B n ω} ∪ {ω | ε / K ≤ |Y n ω|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, abs_mul, abs_of_nonneg (hB_nn n ω)] at hω
    by_contra hnot
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_or] at hnot
    have hmul : B n ω * |Y n ω| < K * (ε / K) :=
      mul_lt_mul_of_nonneg_of_pos' (not_lt.mp hnot.1) (not_le.mp hnot.2) (abs_nonneg _) hK_pos
    rw [mul_comm (B n ω), mul_div_cancel₀ ε hK_pos.ne'] at hmul; linarith
  exact (measureReal_mono hsub (measure_ne_top (P n) _)).trans_lt
    ((measureReal_union_le _ _).trans_lt
      ((add_lt_add (hN₁ n ((le_max_left _ _).trans hn))
        (by simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using
          hN₂ n ((le_max_right _ _).trans hn))).trans_eq (add_halves η)))

private lemma bddInProb_of_tendstoInDistribution_gaussian {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {S : (n : ℕ) → Ω n → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hS : TendstoInDistribution S atTop Z P P')
    (hZ : HasLaw Z (gaussianReal 0 v) P') :
    ∀ η > 0, ∃ K > 0, ∀ᶠ n in atTop, (P n).real {ω | K < |S n ω|} < η := by
  intro η hη
  have hη8 : 0 < η / 8 := by positivity
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    ((tendsto_cdf_atTop (gaussianReal 0 v)).eventually
      (Ioi_mem_nhds (by linarith : 1 - η / 8 < 1)))
  obtain ⟨K₂, hK₂⟩ := eventually_atBot.mp
    ((tendsto_cdf_atBot (gaussianReal 0 v)).eventually (Iio_mem_nhds hη8))
  let K : ℝ := max (max K₁ (-K₂)) 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_ge1 : K₁ ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK_ge2 : -K ≤ K₂ := neg_le.mp ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨K, hK_pos, ?_⟩
  have hnull_Z : NullSingletonClass (P'.map Z) :=
    hZ.map_eq ▸ nullSingletonClass_gaussianReal hv
  have hlim_hi : Tendsto (fun n => (P n).real {ω | S n ω ≤ K}) atTop
      (𝓝 ((gaussianReal 0 v).real (Set.Iic K))) := by
    have hc := (@tendstoInDistribution_iff_tendsto_cdf _ _ _ _ _ _ _ _ _ _ _ _ _ hnull_Z
      hS.forall_aemeasurable hZ.aemeasurable).mp hS K
    rw [cdf_eq_real, hZ.map_eq] at hc
    refine hc.congr' (Eventually.of_forall fun n => ?_)
    simp only [cdf_eq_real, Measure.real,
      Measure.map_apply_of_aemeasurable (hS.forall_aemeasurable n) measurableSet_Iic]
    rfl
  have hlim_lo : Tendsto (fun n => (P n).real {ω | S n ω ≤ -K}) atTop
      (𝓝 ((gaussianReal 0 v).real (Set.Iic (-K)))) := by
    have hc := (@tendstoInDistribution_iff_tendsto_cdf _ _ _ _ _ _ _ _ _ _ _ _ _ hnull_Z
      hS.forall_aemeasurable hZ.aemeasurable).mp hS (-K)
    rw [cdf_eq_real, hZ.map_eq] at hc
    refine hc.congr' (Eventually.of_forall fun n => ?_)
    simp only [cdf_eq_real, Measure.real,
      Measure.map_apply_of_aemeasurable (hS.forall_aemeasurable n) measurableSet_Iic]
    rfl
  filter_upwards [hlim_hi.eventually (Ioi_mem_nhds (by linarith :
      (gaussianReal 0 v).real (Set.Iic K) - η / 8 < (gaussianReal 0 v).real (Set.Iic K))),
    hlim_lo.eventually (Iio_mem_nhds (by linarith :
      (gaussianReal 0 v).real (Set.Iic (-K)) < (gaussianReal 0 v).real (Set.Iic (-K)) + η / 8))]
    with n hhi hlo
  have hcomp : (P n).real {ω | K < |S n ω|} ≤
      (1 - (P n).real {ω | S n ω ≤ K}) + (P n).real {ω | S n ω ≤ -K} := by
    have hsub : {ω | K < |S n ω|} ⊆ {ω | S n ω ≤ K}ᶜ ∪ {ω | S n ω ≤ -K} := by
      intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff] at hω ⊢
      rcases lt_abs.mp hω with hgt | hlt
      · exact Or.inl (not_le.mpr hgt)
      · exact Or.inr (by linarith)
    have hm1 : NullMeasurableSet {ω | S n ω ≤ K} (P n) :=
      nullMeasurableSet_le (hS.forall_aemeasurable n) aemeasurable_const
    rw [← probReal_compl_eq_one_sub₀ hm1]
    exact (measureReal_mono hsub (measure_ne_top (P n) _)).trans (measureReal_union_le _ _)
  have hcdf_hi : 1 - η / 8 < (gaussianReal 0 v).real (Set.Iic K) := by
    rw [← cdf_eq_real]; exact (hK₁ K₁ le_rfl).trans_le (monotone_cdf (gaussianReal 0 v) hK_ge1)
  have hcdf_lo : (gaussianReal 0 v).real (Set.Iic (-K)) < η / 8 := by
    rw [← cdf_eq_real]; exact (monotone_cdf (gaussianReal 0 v) hK_ge2).trans_lt (hK₂ K₂ le_rfl)
  linarith

private lemma bddInProb_of_tendstoInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Y : (n : ℕ) → Ω n → ℝ} {c : ℝ}
    (hY : ∀ ε > 0, Tendsto (fun n => (P n).real {ω | ε ≤ |Y n ω - c|}) atTop (𝓝 0)) :
    ∀ η > 0, ∃ K > 0, ∀ᶠ n in atTop, (P n).real {ω | K < |Y n ω|} < η := by
  intro η hη
  refine ⟨|c| + 2, by positivity, ?_⟩
  filter_upwards [(hY 1 zero_lt_one).eventually (Iio_mem_nhds hη)] with n hn
  refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top (P n) _)).trans_lt hn
  simp only [Set.mem_ofPred_eq] at hω ⊢
  linarith [abs_sub_abs_le_abs_sub (Y n ω) c]

private lemma tendstoInDistribution_telTransform_of_tendstoInDistribution_chiSquared
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {L : (n : ℕ) → Ω n → ℝ} (hL_meas : ∀ n, AEMeasurable (L n) (P n))
    (hL_nonneg : ∀ n ω, 0 ≤ L n ω) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {σpSq σvSq : ℝ} (hσp : 0 < σpSq) (hσv : 0 < σvSq)
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {C : Ω'' → ℝ} (hC : HasLaw C (chiSquaredMeasure 1) P'')
    (hL : TendstoInDistribution (fun n ω => (σpSq / σvSq) * L n ω) atTop C P P'') :
    TendstoInDistribution (fun n ω => (σpSq / σvSq) * telTransform (n + 1) γ (L n ω))
      atTop C P P'' := by
  have htel_meas : ∀ n,
      AEMeasurable (fun ω => (σpSq / σvSq) * telTransform (n + 1) γ (L n ω)) (P n) :=
    fun n => by
      have hc : Continuous (telTransform (n + 1) γ) := by
        rw [funext (telTransform_def (n + 1) γ)]
        fun_prop
      exact aemeasurable_const.mul (hc.measurable.comp_aemeasurable (hL_meas n))
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hL htel_meas ?_
  have hprob1 : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hnull_C : NullSingletonClass (P''.map C) :=
    hC.map_eq ▸ nullSingletonClass_chiSquaredMeasure zero_lt_one
  have hL_bdd : ∀ η > 0, ∃ K > 0, ∀ᶠ n in atTop, (P n).real {ω | K < L n ω} < η := by
    intro η hη
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
      ((tendsto_cdf_atTop (chiSquaredMeasure 1)).eventually
        (Ioi_mem_nhds (by linarith : 1 - η / 4 < 1)))
    let K : ℝ := max (K₁ * (σvSq / σpSq)) 1
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨K, hK_pos, ?_⟩
    have hlim : Tendsto (fun n => (P n).real {ω |
        (σpSq / σvSq) * L n ω ≤ (σpSq / σvSq) * K}) atTop
        (𝓝 ((chiSquaredMeasure 1).real (Set.Iic ((σpSq / σvSq) * K)))) := by
      have hc := (@tendstoInDistribution_iff_tendsto_cdf _ _ _ _ _ _ _ _ _ _ _ _ _ hnull_C
        hL.forall_aemeasurable hC.aemeasurable).mp hL ((σpSq / σvSq) * K)
      rw [cdf_eq_real, hC.map_eq] at hc
      refine hc.congr' (Eventually.of_forall fun n => ?_)
      simp only [cdf_eq_real, Measure.real,
        Measure.map_apply_of_aemeasurable (hL.forall_aemeasurable n) measurableSet_Iic]
      rfl
    filter_upwards [hlim.eventually (Ioi_mem_nhds (by linarith :
        (chiSquaredMeasure 1).real (Set.Iic ((σpSq / σvSq) * K)) - η / 4 <
          (chiSquaredMeasure 1).real (Set.Iic ((σpSq / σvSq) * K))))] with n hn
    have hsc_pos : 0 < σpSq / σvSq := div_pos hσp hσv
    have hsub : {ω | K < L n ω} = {ω | (σpSq / σvSq) * L n ω ≤ (σpSq / σvSq) * K}ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
      exact (mul_lt_mul_iff_of_pos_left hsc_pos).symm
    have hm : NullMeasurableSet {ω | (σpSq / σvSq) * L n ω ≤ (σpSq / σvSq) * K} (P n) :=
      nullMeasurableSet_le (hL.forall_aemeasurable n) aemeasurable_const
    rw [hsub, probReal_compl_eq_one_sub₀ hm]
    have hK_ge : K₁ ≤ (σpSq / σvSq) * K := by
      have h1 : K₁ * (σvSq / σpSq) ≤ K := le_max_left _ _
      calc K₁ = (σpSq / σvSq) * (K₁ * (σvSq / σpSq)) := by field_simp [hσp.ne', hσv.ne']
        _ ≤ (σpSq / σvSq) * K := mul_le_mul_of_nonneg_left h1 hsc_pos.le
    have hcdf : 1 - η / 4 < (chiSquaredMeasure 1).real (Set.Iic ((σpSq / σvSq) * K)) := by
      rw [← cdf_eq_real]; exact (hK₁ K₁ le_rfl).trans_le (monotone_cdf (chiSquaredMeasure 1) hK_ge)
    linarith
  have hL_div_zero : TendstoInProbZero P (fun n ω => L n ω / ((n + 1 : ℕ) : ℝ)) := by
    have hinv_zero : TendstoInProbZero P (fun n (_ : Ω n) => ((n + 1 : ℕ) : ℝ)⁻¹) := by
      intro ε hε
      rw [Metric.tendsto_atTop]; intro _ _
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
        ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
          (tendsto_add_atTop_nat 1))).eventually (gt_mem_nhds hε))
      refine ⟨N₀, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
      have hinv_nn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg (n + 1))
      have hmt : {_ω : Ω n | ε ≤ |((n + 1 : ℕ) : ℝ)⁻¹|} = ∅ := by
        ext _ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
          abs_of_nonneg hinv_nn]
        simpa only [Function.comp_def] using hN₀ n hn
      rw [hmt, measureReal_empty]; positivity
    have hmul_zero := tendstoInProbZero_mul_of_bddInProb hinv_zero (fun n ω => hL_nonneg n ω) hL_bdd
    intro ε hε
    refine (hmul_zero ε hε).congr fun n => ?_; congr 1; ext ω
    simp only [Set.mem_ofPred_eq, div_eq_inv_mul]
  have hdiff : TendstoInProbZero P (fun n ω =>
      (σpSq / σvSq) * telTransform (n + 1) γ (L n ω) - (σpSq / σvSq) * L n ω) := by
    have hle : ∀ n ω,
        |(σpSq / σvSq) * telTransform (n + 1) γ (L n ω) - (σpSq / σvSq) * L n ω| ≤
          (σpSq / σvSq) * (L n ω / ((n + 1 : ℕ) : ℝ) * L n ω) := fun n ω => by
      rw [← mul_sub, abs_mul, abs_of_pos (div_pos hσp hσv)]
      exact mul_le_mul_of_nonneg_left
        ((abs_telTransform_sub_le (Nat.succ_pos n) hγ₀ hγ₁ (hL_nonneg n ω)).trans_eq
          (by rw [sq, div_mul_eq_mul_div]))
        (div_nonneg hσp.le hσv.le)
    exact tendstoInProbZero_of_abs_le hle
      (tendstoInProbZero_const_mul (σpSq / σvSq)
        (tendstoInProbZero_mul_of_bddInProb
          (Y := fun n ω => L n ω / ((n + 1 : ℕ) : ℝ)) (B := L) hL_div_zero hL_nonneg hL_bdd))
  intro ε hε; simpa only [Real.dist_eq] using hdiff ε hε

private lemma real_dist_zero_measureReal_lt {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} {η : ℝ} (h : μ.real s < η) :
    dist (μ.real s) 0 < η := by
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]

private lemma triangularArray_good_bounds {m : ℕ} (hm_pos : 0 < m)
    {w : Fin m → ℝ} {σpSq K r_max : ℝ} (hσp : 0 < σpSq) (hK_pos : 0 < K)
    (hr : r_max ≤ σpSq / (8 * K))
    (hK : ¬ K < |(√(m : ℝ))⁻¹ * ∑ i, w i|)
    (hA1 : ¬ σpSq / 2 ≤ |((m : ℝ))⁻¹ * ∑ i, w i ^ 2 - σpSq|)
    (hmax : ¬ ∃ i : Fin m, r_max ≤ (√(m : ℝ))⁻¹ * |w i|) :
    let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
    (∀ i : Fin m, |w i| ≤ √(m : ℝ) * r_max) ∧
    σpSq / 2 < empLikSecondMoment w ∧
    |empLikMean w| = (√(m : ℝ))⁻¹ * |(√(m : ℝ))⁻¹ * ∑ i, w i| ∧
    (√(m : ℝ) * r_max) * |empLikMean w| ≤ empLikSecondMoment w / 4 := by
  let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hsqrt_pos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hm_real_pos
  have hnot_K := not_lt.mp hK
  have hnot_A1 := not_le.mp hA1
  rw [not_exists] at hmax
  have hM : ∀ i : Fin m, |w i| ≤ √(m : ℝ) * r_max := fun i => by
    have hi := not_le.mp (hmax i)
    exact le_of_lt (by rwa [inv_mul_eq_div, div_lt_iff₀ hsqrt_pos, mul_comm] at hi)
  have hs₂_lb : σpSq / 2 < empLikSecondMoment w := by
    rw [empLikSecondMoment_def, Fintype.card_fin]
    linarith [(abs_lt.mp hnot_A1).1]
  have hmean_eq : |empLikMean w| = (√(m : ℝ))⁻¹ * |(√(m : ℝ))⁻¹ * ∑ i, w i| := by
    rw [empLikMean_def, Fintype.card_fin, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hm_real_pos),
      abs_of_pos (inv_pos.mpr hsqrt_pos), ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hm_real_pos.le]
  have hbound : (√(m : ℝ) * r_max) * |empLikMean w| ≤ empLikSecondMoment w / 4 := by
    rw [hmean_eq]
    calc √(m : ℝ) * r_max * ((√(m : ℝ))⁻¹ * |(√(m : ℝ))⁻¹ * ∑ i, w i|)
        = r_max * |(√(m : ℝ))⁻¹ * ∑ i, w i| := by
          rw [mul_assoc (√(m : ℝ)), mul_left_comm r_max, ← mul_assoc (√(m : ℝ)),
            mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
      _ ≤ (σpSq / (8 * K)) * K := mul_le_mul hr hnot_K (abs_nonneg _) (by positivity)
      _ = σpSq / 8 := by field_simp [hK_pos.ne']
      _ ≤ empLikSecondMoment w / 4 := by linarith
  exact ⟨hM, hs₂_lb, hmean_eq, hbound⟩

end TriangularArrayHelpers

/-! ### 3. Triangular-Array Wilks Theorems for EL, AEL, TEL, and TAEL -/

/-- Vanishing probability of convex-hull infeasibility (`empLikProfile (W n ω) = 0`) for any
triangular array `W n : Ω n → Fin (m n) → ℝ` with `m n → ∞`, positive limiting second moment
`σpSq > 0`, asymptotically Gaussian standardized sum, and asymptotically negligible maximum. -/
theorem tendsto_measureReal_empLikProfile_eq_zero
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {W : (n : ℕ) → Ω n → Fin (m n) → ℝ}
    {σpSq σvSq : ℝ} (hσp : 0 < σpSq) (hσv : 0 < σvSq)
    (hA1 : ∀ ε > 0, Tendsto (fun n => (P n).real {ω |
      ε ≤ |((m n : ℝ))⁻¹ * ∑ i, (W n ω i) ^ 2 - σpSq|}) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 ⟨σvSq, hσv.le⟩) P')
    (hA2 : TendstoInDistribution (fun n ω => (√(m n : ℝ))⁻¹ * ∑ i, W n ω i) atTop Z P P')
    (hmax : ∀ ε > 0, Tendsto (fun n => (P n).real {ω |
      ∃ i : Fin (m n), ε ≤ (√(m n : ℝ))⁻¹ * |W n ω i|}) atTop (𝓝 0)) :
    Tendsto (fun n => (P n).real {ω | empLikProfile (W n ω) = 0}) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro η hη
  obtain ⟨K, hK_pos, hK⟩ := bddInProb_of_tendstoInDistribution_gaussian
    (by exact Subtype.coe_ne_coe.mp hσv.ne' : (⟨σvSq, hσv.le⟩ : ℝ≥0) ≠ 0) hA2 hZ (η / 3)
    (by positivity)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hm.eventually (eventually_ge_atTop 1))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hK
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp
    ((hA1 (σpSq / 2) (half_pos hσp)).eventually (gt_mem_nhds (by positivity : 0 < η / 3)))
  obtain ⟨N₄, hN₄⟩ := eventually_atTop.mp
    ((hmax (σpSq / (8 * K)) (by positivity)).eventually (gt_mem_nhds (by positivity : 0 < η / 3)))
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun n hn => real_dist_zero_measureReal_lt ?_⟩
  have hm_pos : 0 < m n := lt_of_lt_of_le zero_lt_one (hN₁ n ((le_max_left _ _).trans
    ((le_max_left _ _).trans hn)))
  have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp hm_pos
  let S_K := {ω | K < |(√(m n : ℝ))⁻¹ * ∑ i, W n ω i|}
  let S_A1 := {ω | σpSq / 2 ≤ |((m n : ℝ))⁻¹ * ∑ i, (W n ω i) ^ 2 - σpSq|}
  let S_max := {ω | ∃ i : Fin (m n), σpSq / (8 * K) ≤ (√(m n : ℝ))⁻¹ * |W n ω i|}
  have hsub : {ω | empLikProfile (W n ω) = 0} ⊆ (S_K ∪ S_A1) ∪ S_max := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union, S_K, S_A1, S_max] at hω ⊢
    by_contra hnot; rw [not_or, not_or] at hnot
    obtain ⟨hM, hs₂_lb, -, hbound⟩ := triangularArray_good_bounds hm_pos hσp hK_pos le_rfl
      hnot.1.1 hnot.1.2 hnot.2
    have hpos := empLikProfile_pos_of_mean_lt_sq hM le_rfl (by linarith)
    linarith
  exact (measureReal_mono hsub (measure_ne_top (P n) _)).trans_lt
    (((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)).trans_lt
      (by linarith [hN₂ n ((le_max_right _ _).trans ((le_max_left _ _).trans hn)),
        hN₃ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)),
        hN₄ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))]))

/-- **Triangular-array Lagrange multiplier consistency**: under the moment, CLT, and maximal-term
negligibility conditions of Owen's Wilks theorem on `W n : Ω n → Fin (m n) → ℝ` (`m n → ∞`),
the empirical likelihood Lagrange multiplier converges in probability to `0`:
`empLikLambda (W n ω) →_p 0`. -/
theorem tendsto_measureReal_empLikLambda_ge
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {W : (n : ℕ) → Ω n → Fin (m n) → ℝ}
    {σpSq σvSq : ℝ} (hσp : 0 < σpSq) (hσv : 0 < σvSq)
    (hA1 : ∀ ε > 0, Tendsto (fun n => (P n).real {ω |
      ε ≤ |((m n : ℝ))⁻¹ * ∑ i, (W n ω i) ^ 2 - σpSq|}) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 ⟨σvSq, hσv.le⟩) P')
    (hA2 : TendstoInDistribution (fun n ω => (√(m n : ℝ))⁻¹ * ∑ i, W n ω i) atTop Z P P')
    (hmax : ∀ ε > 0, Tendsto (fun n => (P n).real {ω |
      ∃ i : Fin (m n), ε ≤ (√(m n : ℝ))⁻¹ * |W n ω i|}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n => (P n).real {ω | ε ≤ |empLikLambda (W n ω)|}) atTop (𝓝 0) := by
  intro ε hε
  rw [Metric.tendsto_atTop]; intro η hη
  obtain ⟨K, hK_pos, hK⟩ := bddInProb_of_tendstoInDistribution_gaussian
    (by exact Subtype.coe_ne_coe.mp hσv.ne' : (⟨σvSq, hσv.le⟩ : ℝ≥0) ≠ 0) hA2 hZ (η / 4)
    (by positivity)
  let r_max : ℝ := σpSq / (8 * K)
  have hr_max_pos : 0 < r_max := by positivity
  have hlim_bd : Tendsto (fun n : ℕ => (4 * K / σpSq) * (√(m n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.comp hm)))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hm.eventually (eventually_ge_atTop 1))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hK
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp
    ((hA1 (σpSq / 2) (half_pos hσp)).eventually (gt_mem_nhds (by positivity : 0 < η / 4)))
  obtain ⟨N₄, hN₄⟩ := eventually_atTop.mp
    ((hmax r_max hr_max_pos).eventually (gt_mem_nhds (by positivity : 0 < η / 4)))
  obtain ⟨N₅, hN₅⟩ := eventually_atTop.mp (hlim_bd.eventually (gt_mem_nhds hε))
  refine ⟨max (max N₁ N₂) (max N₃ (max N₄ N₅)), fun n hn => real_dist_zero_measureReal_lt ?_⟩
  have hm_pos : 0 < m n := lt_of_lt_of_le zero_lt_one (hN₁ n ((le_max_left _ _).trans
    ((le_max_left _ _).trans hn)))
  have hsqrt_pos : 0 < √(m n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm_pos)
  have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp hm_pos
  let S : Ω n → ℝ := fun ω => (√(m n : ℝ))⁻¹ * ∑ i, W n ω i
  let s2 : Ω n → ℝ := fun ω => ((m n : ℝ))⁻¹ * ∑ i, (W n ω i) ^ 2
  let S_K := {ω | K < |S ω|}
  let S_A1 := {ω | σpSq / 2 ≤ |s2 ω - σpSq|}
  let S_max := {ω | ∃ i : Fin (m n), r_max ≤ (√(m n : ℝ))⁻¹ * |W n ω i|}
  have hsub : {ω | ε ≤ |empLikLambda (W n ω)|} ⊆ (S_K ∪ S_A1) ∪ S_max := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union, S_K, S_A1, S_max] at hω ⊢
    by_contra hnot; rw [not_or, not_or] at hnot
    obtain ⟨hM, hs₂_lb, hmean_eq, hbound⟩ := triangularArray_good_bounds hm_pos hσp hK_pos le_rfl
      hnot.1.1 hnot.1.2 hnot.2
    have hnot_K := not_lt.mp hnot.1.1
    have hS_pos : 0 < empLikSecondMoment (W n ω) := (half_pos hσp).trans hs₂_lb
    obtain ⟨t, ht_mult, ht_abs, -, -⟩ := exists_isEmpLikMultiplier_of_bound hS_pos hM hbound
    rw [ht_mult.empLikLambda_eq hS_pos] at hω
    have hlam_lt : |t| < ε := by
      calc |t| ≤ 2 * |empLikMean (W n ω)| / empLikSecondMoment (W n ω) := ht_abs
        _ ≤ 2 * (K * (√(m n : ℝ))⁻¹) / (σpSq / 2) := by
            refine div_le_div₀ (by positivity) ?_ (half_pos hσp) hs₂_lb.le
            rw [hmean_eq, mul_comm (√(m n : ℝ))⁻¹]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hnot_K (inv_nonneg.mpr hsqrt_pos.le)) zero_le_two
        _ = (4 * K / σpSq) * (√(m n : ℝ))⁻¹ := by field_simp [hσp.ne']; ring
        _ < ε := hN₅ n ((le_max_right _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans hn)))
    linarith
  have h2 := hN₂ n ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  have h3 := hN₃ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have h4 := hN₄ n
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  dsimp only [S_K, S_A1, S_max, S, s2] at hsub
  exact (measureReal_mono hsub (measure_ne_top (P n) _)).trans_lt
    (((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)).trans_lt
      (by linarith))

/-- **Triangular-array two-variance Owen Wilks theorem**: if $W_{n,i}$ ($i \in \mathrm{Fin}(m_n)$,
$m_n \to \infty$) satisfies $m_n^{-1} \sum_i W_{n,i}^2 \xrightarrow{p} \sigma_p^2 > 0$,
$m_n^{-1/2} \sum_i W_{n,i} \xrightarrow{d} \mathcal{N}(0, \sigma_v^2)$ with $\sigma_v^2 > 0$, and
$m_n^{-1/2} \max_i |W_{n,i}| \xrightarrow{p} 0$, then via
`abs_empLikWilksStat_sub_empLikSelfNormSq_le`,
$(\sigma_p^2 / \sigma_v^2)\,\mathrm{empLikWilksStat}(W_{n,\cdot}) \xrightarrow{d} \chi^2_1$. -/
theorem tendstoInDistribution_empLikWilksStat_scaled
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {W : (n : ℕ) → Ω n → Fin (m n) → ℝ} (hW : ∀ n, AEMeasurable (W n) (P n))
    {σpSq σvSq : ℝ} (hσp : 0 < σpSq) (hσv : 0 < σvSq)
    (hA1 : ∀ ε > 0, Tendsto (fun n => (P n).real {ω |
      ε ≤ |((m n : ℝ))⁻¹ * ∑ i, (W n ω i) ^ 2 - σpSq|}) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 ⟨σvSq, hσv.le⟩) P')
    (hA2 : TendstoInDistribution (fun n ω => (√(m n : ℝ))⁻¹ * ∑ i, W n ω i) atTop Z P P')
    (hmax : ∀ ε > 0, Tendsto (fun n => (P n).real {ω |
      ∃ i : Fin (m n), ε ≤ (√(m n : ℝ))⁻¹ * |W n ω i|}) atTop (𝓝 0))
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {C : Ω'' → ℝ} (hC : HasLaw C (chiSquaredMeasure 1) P'') :
    TendstoInDistribution (fun n ω => (σpSq / σvSq) * empLikWilksStat (W n ω)) atTop C P P'' := by
  let S : (n : ℕ) → Ω n → ℝ := fun n ω => (√(m n : ℝ))⁻¹ * ∑ i, W n ω i
  let s2 : (n : ℕ) → Ω n → ℝ := fun n ω => ((m n : ℝ))⁻¹ * ∑ i, (W n ω i) ^ 2
  have hs2_aem : ∀ n, AEMeasurable (s2 n) (P n) := fun n =>
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
      (measurable_pi_apply i).pow_const 2)).comp_aemeasurable (hW n)
  have hS_sq_law : HasLaw (fun ω' => (Z ω' / √σvSq) ^ 2) (chiSquaredMeasure 1) P' := by
    have hv : (⟨σvSq, hσv.le⟩ : ℝ≥0) = NNReal.mk σvSq hσv.le := by ext; rfl
    have hdiv := gaussianReal_div_const (hv ▸ hZ) √σvSq
    have hmean0 : (0 : ℝ) / √σvSq = 0 := zero_div _
    have hvar1 : NNReal.mk σvSq hσv.le / NNReal.mk ((√σvSq) ^ 2) (sq_nonneg _) = 1 := by
      ext; simp [Real.sq_sqrt hσv.le, div_self hσv.ne']
    rw [hmean0, hvar1] at hdiv
    exact (⟨by fun_prop, gaussianReal_map_sq⟩ :
      HasLaw (fun x : ℝ => x ^ 2) (chiSquaredMeasure 1) (gaussianReal 0 1)).comp hdiv
  have hS_sq_lim : TendstoInDistribution (fun n ω => (S n ω) ^ 2 / σvSq) atTop C P P'' := by
    have hcont : TendstoInDistribution (fun n ω => (S n ω / √σvSq) ^ 2) atTop
        (fun ω' => (Z ω' / √σvSq) ^ 2) P P' :=
      hA2.continuous_comp (g := fun x : ℝ => (x / √σvSq) ^ 2) (by fun_prop)
    have hlim_eq :
        (⟨P'.map (fun ω' => (Z ω' / √σvSq) ^ 2), inferInstance⟩ : ProbabilityMeasure ℝ) =
          ⟨P''.map C, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (hS_sq_law.map_eq.trans hC.map_eq.symm)
    have hcont' : TendstoInDistribution (fun n ω => (S n ω / √σvSq) ^ 2) atTop C P P'' :=
      ⟨hcont.forall_aemeasurable, hC.aemeasurable, hlim_eq ▸ hcont.tendsto⟩
    exact hcont'.congr
      (fun n => Eventually.of_forall fun ω => by rw [div_pow, Real.sq_sqrt hσv.le])
      (Eventually.of_forall fun _ => rfl)
  have hquad_lim : TendstoInDistribution (fun n ω => (σpSq / σvSq) * ((S n ω) ^ 2 / s2 n ω))
      atTop C P P'' := by
    have hdiv := hS_sq_lim.div_of_tendsto_measure_abs_sub_ge (s := fun n ω => s2 n ω / σpSq)
      (c := 1) one_ne_zero
      (fun n => (hs2_aem n).div_const σpSq)
      (fun ε hε => by
        simpa only [div_one] using
          (tendstoInProbZero_const_mul σpSq⁻¹ (fun δ hδ => by
            simpa only [s2] using hA1 δ hδ) ε hε).congr fun n => by
          congr 1; ext ω; simp only [Set.mem_ofPred_eq, div_eq_inv_mul, mul_sub]
          rw [mul_comm σpSq⁻¹, inv_mul_cancel₀ hσp.ne'])
    exact hdiv.congr
      (fun n => Eventually.of_forall fun ω => by dsimp only; field_simp [hσp.ne', hσv.ne'])
      (Eventually.of_forall fun ω => div_one (C ω))
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hquad_lim
    (fun n => aemeasurable_const.mul (measurable_empLikWilksStat.comp_aemeasurable (hW n))) ?_
  suffices hdiff0 : TendstoInProbZero P (fun n ω =>
      empLikWilksStat (W n ω) - (S n ω) ^ 2 / s2 n ω) by
    intro ε hε
    simpa only [Real.dist_eq, mul_sub] using tendstoInProbZero_const_mul (σpSq / σvSq) hdiff0 ε hε
  intro ε hε
  rw [Metric.tendsto_atTop]; intro η hη
  obtain ⟨K, hK_pos, hK⟩ := bddInProb_of_tendstoInDistribution_gaussian
    (by exact Subtype.coe_ne_coe.mp hσv.ne' : (⟨σvSq, hσv.le⟩ : ℝ≥0) ≠ 0) hA2 hZ (η / 5)
    (by positivity)
  let r_max : ℝ := min (σpSq / (8 * K)) (ε * σpSq ^ 2 / (256 * K ^ 3))
  have hr_max_pos : 0 < r_max := lt_min (by positivity) (by positivity)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hm.eventually (eventually_ge_atTop 1))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hK
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp
    ((hA1 (σpSq / 2) (half_pos hσp)).eventually (gt_mem_nhds (by positivity : 0 < η / 5)))
  obtain ⟨N₄, hN₄⟩ := eventually_atTop.mp
    ((hmax r_max hr_max_pos).eventually (gt_mem_nhds (by positivity : 0 < η / 5)))
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun n hn => real_dist_zero_measureReal_lt ?_⟩
  have hm_pos : 0 < m n := lt_of_lt_of_le zero_lt_one (hN₁ n ((le_max_left _ _).trans
    ((le_max_left _ _).trans hn)))
  have hm_real_pos : (0 : ℝ) < m n := Nat.cast_pos.mpr hm_pos
  have hsqrt_pos : 0 < √(m n : ℝ) := Real.sqrt_pos.mpr hm_real_pos
  have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp hm_pos
  let S_K := {ω | K < |S n ω|}
  let S_A1 := {ω | σpSq / 2 ≤ |s2 n ω - σpSq|}
  let S_max := {ω | ∃ i : Fin (m n), r_max ≤ (√(m n : ℝ))⁻¹ * |W n ω i|}
  have hsub : {ω | ε ≤ |empLikWilksStat (W n ω) - (S n ω) ^ 2 / s2 n ω|} ⊆
      (S_K ∪ S_A1) ∪ S_max := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union, S_K, S_A1, S_max] at hω ⊢
    by_contra hnot; rw [not_or, not_or] at hnot
    obtain ⟨hM, hs₂_lb, hmean_eq, hbound⟩ := triangularArray_good_bounds hm_pos hσp hK_pos
      (min_le_left _ _) hnot.1.1 hnot.1.2 hnot.2
    have hnot_K := not_lt.mp hnot.1.1
    have hS_pos : 0 < empLikSecondMoment (W n ω) := (half_pos hσp).trans hs₂_lb
    let M : ℝ := √(m n : ℝ) * r_max
    have hrem := abs_empLikWilksStat_sub_empLikSelfNormSq_le hS_pos hM hbound
    have hself_eq : empLikSelfNormSq (W n ω) = (S n ω) ^ 2 / s2 n ω := by
      rw [empLikSelfNormSq_def, empLikMean_def, empLikSecondMoment_def, Fintype.card_fin]
      dsimp only [S, s2]
      have hsq : (√(m n : ℝ)) ^ 2 = (m n : ℝ) := Real.sq_sqrt hm_real_pos.le
      have hs0 : ((m n : ℝ))⁻¹ * ∑ i, (W n ω i) ^ 2 ≠ 0 := by
        simpa only [empLikSecondMoment_def, Fintype.card_fin] using hS_pos.ne'
      field_simp [hm_real_pos.ne', hsqrt_pos.ne', hs0]
      rw [hsq]; ring
    rw [hself_eq, Fintype.card_fin] at hrem
    have hmu_ub : |empLikMean (W n ω)| ≤ K * (√(m n : ℝ))⁻¹ := by
      rw [hmean_eq, mul_comm]
      exact mul_le_mul_of_nonneg_right hnot_K (inv_nonneg.mpr hsqrt_pos.le)
    have hr_ub1 : r_max ≤ σpSq / (8 * K) := min_le_left _ _
    have hr_ub2 : r_max ≤ ε * σpSq ^ 2 / (256 * K ^ 3) := min_le_right _ _
    have hsqrt_sq : (√(m n : ℝ)) ^ 2 = (m n : ℝ) := Real.sq_sqrt hm_real_pos.le
    have hsq_rt4 : (m n : ℝ) * (√(m n : ℝ)) ^ 2 * ((√(m n : ℝ))⁻¹) ^ 4 = 1 := by
      nth_rw 1 [← hsqrt_sq]; rw [inv_pow]; field_simp [hsqrt_pos.ne']
    have hsq_rt3 : (m n : ℝ) * √(m n : ℝ) * ((√(m n : ℝ))⁻¹) ^ 3 = 1 := by
      nth_rw 1 [← hsqrt_sq]; rw [inv_pow]; field_simp [hsqrt_pos.ne']
    have hterm1 : (m n : ℝ) * (64 * M ^ 2 * (empLikMean (W n ω)) ^ 4 /
        (empLikSecondMoment (W n ω)) ^ 3) ≤ ε / 4 := by
      have hmu4 : (empLikMean (W n ω)) ^ 4 ≤ (K * (√(m n : ℝ))⁻¹) ^ 4 := by
        rw [← (by decide : Even 4).pow_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hmu_ub 4
      calc (m n : ℝ) * (64 * M ^ 2 * (empLikMean (W n ω)) ^ 4 /
            (empLikSecondMoment (W n ω)) ^ 3)
          ≤ (m n : ℝ) * (64 * (√(m n : ℝ) * r_max) ^ 2 * (K * (√(m n : ℝ))⁻¹) ^ 4 /
              (σpSq / 2) ^ 3) :=
            mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
              (mul_le_mul (mul_le_mul_of_nonneg_left le_rfl (by positivity)) hmu4
                (by positivity) (by positivity))
              (pow_pos (half_pos hσp) 3) (pow_le_pow_left₀ (half_pos hσp).le hs₂_lb.le 3))
              hm_real_pos.le
        _ = (512 * r_max ^ 2 * K ^ 4 / σpSq ^ 3) *
              ((m n : ℝ) * (√(m n : ℝ)) ^ 2 * ((√(m n : ℝ))⁻¹) ^ 4) := by
            rw [mul_pow, mul_pow]; ring
        _ = 512 * r_max * r_max * K * K ^ 3 / σpSq ^ 3 := by rw [hsq_rt4]; ring
        _ ≤ 512 * (ε * σpSq ^ 2 / (256 * K ^ 3)) * (σpSq / (8 * K)) * K * K ^ 3 / σpSq ^ 3 := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul
              (mul_le_mul_of_nonneg_left hr_ub2 (by norm_num)) hr_ub1 hr_max_pos.le
              (by positivity)) hK_pos.le) (by positivity)
        _ = ε / 4 := by field_simp [hσp.ne', hK_pos.ne']; norm_num
    have hterm2 : (m n : ℝ) * (16 * M * |empLikMean (W n ω)| ^ 3 /
        (empLikSecondMoment (W n ω)) ^ 2) ≤ ε / 4 := by
      have hmu3 : |empLikMean (W n ω)| ^ 3 ≤ (K * (√(m n : ℝ))⁻¹) ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) hmu_ub 3
      calc (m n : ℝ) * (16 * M * |empLikMean (W n ω)| ^ 3 /
            (empLikSecondMoment (W n ω)) ^ 2)
          ≤ (m n : ℝ) * (16 * (√(m n : ℝ) * r_max) * (K * (√(m n : ℝ))⁻¹) ^ 3 /
              (σpSq / 2) ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
              (mul_le_mul (mul_le_mul_of_nonneg_left le_rfl (by positivity)) hmu3
                (by positivity) (by positivity))
              (pow_pos (half_pos hσp) 2) (pow_le_pow_left₀ (half_pos hσp).le hs₂_lb.le 2))
              hm_real_pos.le
        _ = (64 * r_max * K ^ 3 / σpSq ^ 2) *
              ((m n : ℝ) * √(m n : ℝ) * ((√(m n : ℝ))⁻¹) ^ 3) := by
            rw [mul_pow]; ring
        _ = 64 * r_max * K ^ 3 / σpSq ^ 2 := by rw [hsq_rt3, mul_one]
        _ ≤ 64 * (ε * σpSq ^ 2 / (256 * K ^ 3)) * K ^ 3 / σpSq ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hr_ub2 (by norm_num)) (by positivity)
        _ = ε / 4 := by field_simp [hσp.ne', hK_pos.ne']; norm_num
    rw [mul_add] at hrem
    linarith
  have h2 := hN₂ n ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  have h3 := hN₃ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have h4 := hN₄ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  dsimp only [S_K, S_A1, S_max] at hsub
  exact (measureReal_mono hsub (measure_ne_top (P n) _)).trans_lt
    (((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)).trans_lt
      (by linarith))

private lemma aelAugment_conditions
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {W : (n : ℕ) → Ω n → Fin (n + 1) → ℝ} (hW : ∀ n, AEMeasurable (W n) (P n))
    {a : (n : ℕ) → Ω n → ℝ} (ha : ∀ n, AEMeasurable (a n) (P n))
    (ha_rate : ∀ ε > 0, Tendsto (fun n => (P n).real {ω |
      ε ≤ |a n ω| / ((n + 1 : ℕ) : ℝ)}) atTop (𝓝 0))
    {σpSq σvSq : ℝ} (hσv : 0 < σvSq)
    (hA1 : ∀ ε > 0, Tendsto (fun n => (P n).real {ω |
      ε ≤ |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i, (W n ω i) ^ 2 - σpSq|}) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 ⟨σvSq, hσv.le⟩) P')
    (hA2 : TendstoInDistribution (fun n ω => (√((n + 1 : ℕ) : ℝ))⁻¹ * ∑ i, W n ω i) atTop Z P P')
    (hmax : ∀ ε > 0, Tendsto (fun n => (P n).real {ω |
      ∃ i : Fin (n + 1), ε ≤ (√((n + 1 : ℕ) : ℝ))⁻¹ * |W n ω i|}) atTop (𝓝 0)) :
    let W_aug : (n : ℕ) → Ω n → Fin (n + 2) → ℝ := fun n ω => aelAugment (a n ω) (W n ω)
    (∀ n, AEMeasurable (W_aug n) (P n)) ∧
    (∀ ε > 0, Tendsto (fun n => (P n).real {ω |
      ε ≤ |((n + 2 : ℕ) : ℝ)⁻¹ * ∑ j, (W_aug n ω j) ^ 2 - σpSq|}) atTop (𝓝 0)) ∧
    TendstoInDistribution (fun n ω => (√((n + 2 : ℕ) : ℝ))⁻¹ * ∑ j, W_aug n ω j) atTop Z P P' ∧
    (∀ ε > 0, Tendsto (fun n => (P n).real {ω |
      ∃ j : Fin (n + 2), ε ≤ (√((n + 2 : ℕ) : ℝ))⁻¹ * |W_aug n ω j|}) atTop (𝓝 0)) := by
  dsimp only
  let W_aug : (n : ℕ) → Ω n → Fin (n + 2) → ℝ := fun n ω => aelAugment (a n ω) (W n ω)
  have hW_aug_aem : ∀ n, AEMeasurable (W_aug n) (P n) := fun n => by
    rw [aemeasurable_pi_iff]; intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [W_aug, aelAugment_last]
      exact ((ha n).neg).mul (aemeasurable_const.mul
        (Finset.aemeasurable_fun_sum Finset.univ fun i _ =>
          (measurable_pi_apply i).comp_aemeasurable (hW n)))
    · simp only [W_aug, aelAugment_castSucc]
      exact (measurable_pi_apply i).comp_aemeasurable (hW n)
  let S : (n : ℕ) → Ω n → ℝ := fun n ω => (√((n + 1 : ℕ) : ℝ))⁻¹ * ∑ i, W n ω i
  have hS_bdd : ∀ η > 0, ∃ K > 0, ∀ᶠ n in atTop, (P n).real {ω | K < |S n ω|} < η :=
    bddInProb_of_tendstoInDistribution_gaussian
      (by exact Subtype.coe_ne_coe.mp hσv.ne' : (⟨σvSq, hσv.le⟩ : ℝ≥0) ≠ 0) hA2 hZ
  have ha_zero : TendstoInProbZero P (fun n ω => a n ω / ((n + 1 : ℕ) : ℝ)) := fun ε hε => by
    refine (ha_rate ε hε).congr fun n => ?_; congr 1; ext ω
    have hN1_nn : (0 : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_nonneg (n + 1)
    simp only [Set.mem_ofPred_eq, abs_div, abs_of_nonneg hN1_nn]
  have hA1_aug : ∀ ε > 0, Tendsto (fun n => (P n).real {ω |
      ε ≤ |((n + 2 : ℕ) : ℝ)⁻¹ * ∑ j, (W_aug n ω j) ^ 2 - σpSq|}) atTop (𝓝 0) := by
    suffices hdiff : TendstoInProbZero P (fun n ω =>
        ((n + 2 : ℕ) : ℝ)⁻¹ * ∑ j, (W_aug n ω j) ^ 2 -
          ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i, (W n ω i) ^ 2) by
      intro ε hε
      have htot := tendstoInProbZero_add hdiff (fun δ hδ => hA1 δ hδ) ε hε
      refine htot.congr fun n => ?_; congr 1; ext ω
      simp only [Set.mem_ofPred_eq, sub_add_sub_cancel]
    have h1 : TendstoInProbZero P (fun n ω =>
        -((n + 2 : ℕ) : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i, (W n ω i) ^ 2)) :=
      tendstoInProbZero_mul_of_bddInProb
        (fun ε hε => by
          rw [Metric.tendsto_atTop]; intro η _
          obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
            ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
              (tendsto_add_atTop_nat 2))).eventually (Iio_mem_nhds hε))
          refine ⟨N₀, fun n hn => ?_⟩
          rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
          have hN2_nn : (0 : ℝ) ≤ (n + 2 : ℕ) := Nat.cast_nonneg (n + 2)
          have hinv_nn : (0 : ℝ) ≤ (((n + 2 : ℕ) : ℝ))⁻¹ := inv_nonneg.mpr hN2_nn
          have hmt : {_ω : Ω n | ε ≤ |-((n + 2 : ℕ) : ℝ)⁻¹|} = ∅ := by
            ext _ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
              abs_neg, abs_of_nonneg hinv_nn]
            exact hN₀ n hn
          rw [hmt, measureReal_empty]; positivity)
        (fun _ _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        (fun η hη => by
          obtain ⟨K, hK_pos, hK⟩ := bddInProb_of_tendstoInProb (c := σpSq)
            (fun δ hδ => hA1 δ hδ) η hη
          refine ⟨K, hK_pos, hK.mono fun n hn => ?_⟩
          refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top (P n) _)).trans_lt hn
          simp only [Set.mem_ofPred_eq] at hω ⊢
          exact hω.trans_le (le_abs_self _))
    have h2 : TendstoInProbZero P (fun n ω =>
        ((n + 2 : ℕ) : ℝ)⁻¹ * (aelAugment (a n ω) (W n ω) (Fin.last (n + 1))) ^ 2) := by
      have hid : ∀ n ω, ((n + 2 : ℕ) : ℝ)⁻¹ * (aelAugment (a n ω) (W n ω) (Fin.last (n + 1))) ^ 2 =
          ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) *
            ((a n ω / ((n + 1 : ℕ) : ℝ)) ^ 2 * (S n ω) ^ 2) := fun n ω => by
        have hN_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        have hsq : (√((n + 1 : ℕ) : ℝ)) ^ 2 = ((n + 1 : ℕ) : ℝ) := Real.sq_sqrt hN_pos.le
        rw [aelAugment_last]; dsimp only [S]
        field_simp [hN_pos.ne', (Real.sqrt_pos.mpr hN_pos).ne']
        rw [hsq]; ring
      have hprod_zero : TendstoInProbZero P (fun n ω =>
          (a n ω / ((n + 1 : ℕ) : ℝ)) * |S n ω|) :=
        tendstoInProbZero_mul_of_bddInProb (B := fun n ω => |S n ω|)
          ha_zero (fun _ _ => abs_nonneg _) hS_bdd
      have hsq_zero : TendstoInProbZero P (fun n ω =>
          (a n ω / ((n + 1 : ℕ) : ℝ)) ^ 2 * (S n ω) ^ 2) := by
        intro ε hε
        refine (hprod_zero (√ε) (Real.sqrt_pos.mpr hε)).congr fun n => ?_; congr 1; ext ω
        have hsq_nn : 0 ≤ (a n ω / ((n + 1 : ℕ) : ℝ)) ^ 2 * (S n ω) ^ 2 := by positivity
        simp only [Set.mem_ofPred_eq, abs_of_nonneg hsq_nn]
        have hsq_id : (a n ω / ((n + 1 : ℕ) : ℝ)) ^ 2 * (S n ω) ^ 2 =
            ((a n ω / ((n + 1 : ℕ) : ℝ)) * abs (S n ω)) ^ 2 := by
          calc (a n ω / ((n + 1 : ℕ) : ℝ)) ^ 2 * (S n ω) ^ 2
              = (a n ω / ((n + 1 : ℕ) : ℝ)) ^ 2 * (abs (S n ω)) ^ 2 := by rw [sq_abs]
            _ = ((a n ω / ((n + 1 : ℕ) : ℝ)) * abs (S n ω)) ^ 2 := (mul_pow _ _ 2).symm
        rw [hsq_id]
        constructor
        · intro h
          calc ε = (√ε) ^ 2 := (Real.sq_sqrt hε.le).symm
            _ ≤ |(a n ω / ((n + 1 : ℕ) : ℝ)) * abs (S n ω)| ^ 2 :=
                pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
            _ = ((a n ω / ((n + 1 : ℕ) : ℝ)) * abs (S n ω)) ^ 2 := sq_abs _
        · intro h
          calc √ε ≤ √(((a n ω / ((n + 1 : ℕ) : ℝ)) * abs (S n ω)) ^ 2) :=
                Real.sqrt_le_sqrt h
            _ = |(a n ω / ((n + 1 : ℕ) : ℝ)) * abs (S n ω)| := Real.sqrt_sq_eq_abs _
      refine tendstoInProbZero_of_abs_le (fun n ω => by
        have hsq_nn : 0 ≤ (a n ω / ((n + 1 : ℕ) : ℝ)) ^ 2 * (S n ω) ^ 2 :=
          mul_nonneg (sq_nonneg _) (sq_nonneg _)
        rw [hid, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hsq_nn]
        exact mul_le_of_le_one_left hsq_nn
          ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_succ (n + 1)))) hsq_zero
    intro ε hε
    refine (tendstoInProbZero_add h1 h2 ε hε).congr fun n => ?_; congr 1; ext ω
    simp only [Set.mem_ofPred_eq]
    dsimp only [W_aug]; rw [Fin.sum_univ_castSucc (n := n + 1)]
    simp only [aelAugment_castSucc, aelAugment_last]
    push_cast
    have hN1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hN2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hN1_ne, hN2_ne]; ring_nf
  have hA2_aug : TendstoInDistribution
      (fun n ω => (√((n + 2 : ℕ) : ℝ))⁻¹ * ∑ j, W_aug n ω j) atTop Z P P' := by
    have hratio : Tendsto (fun n : ℕ => √((n + 1 : ℕ) : ℝ) / √((n + 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
        have hsub : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) =
            1 - ((n + 2 : ℕ) : ℝ)⁻¹ := fun n => by
          rw [inv_eq_one_div, one_sub_div (by positivity : ((n + 2 : ℕ) : ℝ) ≠ 0),
            Nat.cast_add, Nat.cast_one, Nat.cast_add]
          norm_num; ring
        simp_rw [hsub]
        have hinv : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
      have h2 : Tendsto (fun n : ℕ => √(((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ))) atTop (𝓝 1) := by
        simpa only [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp h1
      exact h2.congr fun n => Real.sqrt_div (Nat.cast_nonneg (n + 1)) _
    have hscaled : TendstoInDistribution (fun n ω =>
        (√((n + 1 : ℕ) : ℝ) / √((n + 2 : ℕ) : ℝ)) * S n ω) atTop Z P P' := by
      simpa only [one_mul] using hA2.continuous_comp_prodMk_of_tendsto_measure_dist_ge
        (W := fun n (_ : Ω n) => √((n + 1 : ℕ) : ℝ) / √((n + 2 : ℕ) : ℝ)) (c := (1 : ℝ))
        (g := fun p : ℝ × ℝ => p.2 * p.1) (continuous_snd.mul continuous_fst)
        (fun _ => aemeasurable_const) fun ε hε =>
          tendsto_const_nhds.congr' ((hratio.eventually (Metric.ball_mem_nhds 1 hε)).mono
            fun n hn => by
              dsimp only
              have hmt : {_ω : Ω n | ε ≤ dist (√((n + 1 : ℕ) : ℝ) / √((n + 2 : ℕ) : ℝ)) 1} = ∅ :=
                Set.eq_empty_of_forall_notMem fun _ hge => not_lt_of_ge hge hn
              rw [hmt, measureReal_empty])
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hscaled
      (fun n => (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ =>
        measurable_pi_apply j)).comp_aemeasurable (hW_aug_aem n)) ?_
    have hdiff_zero : TendstoInProbZero P (fun n ω =>
        (√((n + 2 : ℕ) : ℝ))⁻¹ * ∑ j, W_aug n ω j -
          (√((n + 1 : ℕ) : ℝ) / √((n + 2 : ℕ) : ℝ)) * S n ω) := by
      have hid : ∀ n ω, (√((n + 2 : ℕ) : ℝ))⁻¹ * ∑ j, W_aug n ω j -
          (√((n + 1 : ℕ) : ℝ) / √((n + 2 : ℕ) : ℝ)) * S n ω =
          -(√((n + 1 : ℕ) : ℝ) / √((n + 2 : ℕ) : ℝ)) *
            ((a n ω / ((n + 1 : ℕ) : ℝ)) * S n ω) := fun n ω => by
        have hN1_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        have hN2_pos : (0 : ℝ) < (n + 2 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos (n + 1))
        dsimp only [W_aug, S]; rw [Fin.sum_univ_castSucc]; simp only [aelAugment_castSucc,
          aelAugment_last]
        field_simp [(Real.sqrt_pos.mpr hN1_pos).ne', (Real.sqrt_pos.mpr hN2_pos).ne', hN1_pos.ne']
        ring
      refine tendstoInProbZero_of_abs_le (fun n ω => by
        have hN1_nn : (0 : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_nonneg (n + 1)
        rw [hid, abs_mul, abs_neg, abs_of_nonneg (by positivity),
          abs_mul, abs_div, abs_of_nonneg hN1_nn]
        have hrat1 : √((n + 1 : ℕ) : ℝ) / √((n + 2 : ℕ) : ℝ) ≤ 1 :=
          (div_le_one (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos (n + 1))))).mpr
            (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ (n + 1)))
        exact mul_le_of_le_one_left (mul_nonneg (div_nonneg (abs_nonneg (a n ω)) hN1_nn)
          (abs_nonneg (S n ω))) hrat1)
        (tendstoInProbZero_mul_of_bddInProb
          (fun δ hδ => by
            refine (ha_rate δ hδ).congr fun n => ?_; congr 1; ext ω
            have hN1_nn : (0 : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_nonneg (n + 1)
            simp only [Set.mem_ofPred_eq, abs_div, abs_of_nonneg hN1_nn, abs_abs])
          (fun _ _ => abs_nonneg _) hS_bdd)
    intro ε hε; simpa only [Real.dist_eq] using hdiff_zero ε hε
  have hmax_aug : ∀ ε > 0, Tendsto (fun n => (P n).real {ω |
      ∃ j : Fin (n + 2), ε ≤ (√((n + 2 : ℕ) : ℝ))⁻¹ * |W_aug n ω j|}) atTop (𝓝 0) := by
    intro ε hε
    have hlast : TendstoInProbZero P (fun n ω =>
        (√((n + 2 : ℕ) : ℝ))⁻¹ * |W_aug n ω (Fin.last (n + 1))|) := by
      refine tendstoInProbZero_of_abs_le (fun n ω => by
        have hN1_nonneg : (0 : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_nonneg (n + 1)
        have hinv_nn : (0 : ℝ) ≤ (((n + 1 : ℕ) : ℝ))⁻¹ := inv_nonneg.mpr hN1_nonneg
        rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (abs_nonneg _))]
        dsimp only [W_aug]; rw [aelAugment_last, abs_mul, abs_neg, abs_mul, abs_of_nonneg hinv_nn]
        have hN1_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        have hinv_le : (√((n + 2 : ℕ) : ℝ))⁻¹ ≤ (√((n + 1 : ℕ) : ℝ))⁻¹ :=
          inv_anti₀ (Real.sqrt_pos.mpr hN1_pos)
            (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ (n + 1)))
        calc (√((n + 2 : ℕ) : ℝ))⁻¹ * (|a n ω| * (((n + 1 : ℕ) : ℝ)⁻¹ * |∑ i, W n ω i|))
            ≤ (√((n + 1 : ℕ) : ℝ))⁻¹ * (|a n ω| * (((n + 1 : ℕ) : ℝ)⁻¹ * |∑ i, W n ω i|)) :=
              mul_le_mul_of_nonneg_right hinv_le (by positivity)
          _ = (|a n ω| / ((n + 1 : ℕ) : ℝ)) * |S n ω| := by
              dsimp only [S]; rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
              ring)
        (tendstoInProbZero_mul_of_bddInProb
          (fun δ hδ => by
            refine (ha_rate δ hδ).congr fun n => ?_; congr 1; ext ω
            have hN1_nn : (0 : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_nonneg (n + 1)
            simp only [Set.mem_ofPred_eq, abs_div, abs_of_nonneg hN1_nn, abs_abs])
          (fun _ _ => abs_nonneg _) hS_bdd)
    have hlast' : Tendsto (fun n => (P n).real {ω |
        ε ≤ (√((n + 2 : ℕ) : ℝ))⁻¹ * |W_aug n ω (Fin.last (n + 1))|}) atTop (𝓝 0) := by
      refine (hlast ε hε).congr fun n => ?_; congr 1; ext ω
      simp only [Set.mem_ofPred_eq, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (abs_nonneg _))]
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_)
      (by simpa only [add_zero] using (hmax ε hε).add hlast')
    have hsub : {ω | ∃ j : Fin (n + 2), ε ≤ (√((n + 2 : ℕ) : ℝ))⁻¹ * |W_aug n ω j|} ⊆
        {ω : Ω n | ∃ i : Fin (n + 1), ε ≤ (√((n + 1 : ℕ) : ℝ))⁻¹ * |W n ω i|} ∪
        {ω : Ω n | ε ≤ (√((n + 2 : ℕ) : ℝ))⁻¹ * |W_aug n ω (Fin.last (n + 1))|} := by
      intro ω ⟨j, hj⟩
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      revert hj
      refine Fin.lastCases ?_ (fun i => ?_) j
      · intro hj; exact Or.inr hj
      · intro hj; refine Or.inl ⟨i, hj.trans ?_⟩
        dsimp only [W_aug]; simp only [aelAugment_castSucc]
        have hN1_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        have hN_le : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_succ (n + 1)
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (Real.sqrt_pos.mpr hN1_pos) (Real.sqrt_le_sqrt hN_le)) (abs_nonneg _)
    exact (measureReal_mono hsub (measure_ne_top (P n) _)).trans (measureReal_union_le _ _)
  exact ⟨hW_aug_aem, hA1_aug, hA2_aug, hmax_aug⟩

/-- **Triangular-array AEL Lagrange multiplier consistency**: under the hypotheses of AEL Wilks
convergence (`a_n / (n + 1) →_p 0`), the AEL Lagrange multiplier satisfies
`empLikLambda (aelAugment (a n ω) (W n ω)) →_p 0`. -/
theorem tendsto_measureReal_aelLambda_ge
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {W : (n : ℕ) → Ω n → Fin (n + 1) → ℝ} (hW : ∀ n, AEMeasurable (W n) (P n))
    {a : (n : ℕ) → Ω n → ℝ} (ha : ∀ n, AEMeasurable (a n) (P n))
    (ha_rate : ∀ ε > 0, Tendsto (fun n => (P n).real {ω |
      ε ≤ |a n ω| / ((n + 1 : ℕ) : ℝ)}) atTop (𝓝 0))
    {σpSq σvSq : ℝ} (hσp : 0 < σpSq) (hσv : 0 < σvSq)
    (hA1 : ∀ ε > 0, Tendsto (fun n => (P n).real {ω |
      ε ≤ |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i, (W n ω i) ^ 2 - σpSq|}) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 ⟨σvSq, hσv.le⟩) P')
    (hA2 : TendstoInDistribution (fun n ω => (√((n + 1 : ℕ) : ℝ))⁻¹ * ∑ i, W n ω i) atTop Z P P')
    (hmax : ∀ ε > 0, Tendsto (fun n => (P n).real {ω |
      ∃ i : Fin (n + 1), ε ≤ (√((n + 1 : ℕ) : ℝ))⁻¹ * |W n ω i|}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n => (P n).real {ω |
      ε ≤ |empLikLambda (aelAugment (a n ω) (W n ω))|}) atTop (𝓝 0) := by
  obtain ⟨-, hA1_aug, hA2_aug, hmax_aug⟩ :=
    aelAugment_conditions hW ha ha_rate hσv hA1 hZ hA2 hmax
  exact tendsto_measureReal_empLikLambda_ge (m := fun n => n + 2) (tendsto_add_atTop_nat 2)
    hσp hσv hA1_aug hZ hA2_aug hmax_aug

/-- **Triangular-array Chen–Variyath–Abraham AEL Wilks theorem**: if $W_{n,i}$
($i \in \mathrm{Fin}(n + 1)$) satisfies Conditions A1, A2, and maximal-term negligibility and the
AEL tuning sequence $a_n$ satisfies $a_n / (n + 1) \xrightarrow{p} 0$ (in particular
$a_n = o_p((n + 1)^{2/3})$ or $a_n = \max\{1, \frac{1}{2}\log(n + 1)\}$), then
$(\sigma_p^2 / \sigma_v^2)\,\ell^*(W_{n,\cdot}; a_n) \xrightarrow{d} \chi^2_1$. -/
theorem tendstoInDistribution_aelLogLikRatio_chiSquared
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {W : (n : ℕ) → Ω n → Fin (n + 1) → ℝ} (hW : ∀ n, AEMeasurable (W n) (P n))
    {a : (n : ℕ) → Ω n → ℝ} (ha : ∀ n, AEMeasurable (a n) (P n))
    (ha_rate : ∀ ε > 0, Tendsto (fun n => (P n).real {ω |
      ε ≤ |a n ω| / ((n + 1 : ℕ) : ℝ)}) atTop (𝓝 0))
    {σpSq σvSq : ℝ} (hσp : 0 < σpSq) (hσv : 0 < σvSq)
    (hA1 : ∀ ε > 0, Tendsto (fun n => (P n).real {ω |
      ε ≤ |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i, (W n ω i) ^ 2 - σpSq|}) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 ⟨σvSq, hσv.le⟩) P')
    (hA2 : TendstoInDistribution (fun n ω => (√((n + 1 : ℕ) : ℝ))⁻¹ * ∑ i, W n ω i) atTop Z P P')
    (hmax : ∀ ε > 0, Tendsto (fun n => (P n).real {ω |
      ∃ i : Fin (n + 1), ε ≤ (√((n + 1 : ℕ) : ℝ))⁻¹ * |W n ω i|}) atTop (𝓝 0))
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {C : Ω'' → ℝ} (hC : HasLaw C (chiSquaredMeasure 1) P'') :
    TendstoInDistribution (fun n ω => (σpSq / σvSq) * aelLogLikRatio (a n ω) (W n ω))
      atTop C P P'' := by
  obtain ⟨hW_aug_aem, hA1_aug, hA2_aug, hmax_aug⟩ :=
    aelAugment_conditions hW ha ha_rate hσv hA1 hZ hA2 hmax
  simpa only [aelLogLikRatio_def] using tendstoInDistribution_empLikWilksStat_scaled
    (m := fun n => n + 2) (tendsto_add_atTop_nat 2) hW_aug_aem hσp hσv
    hA1_aug hZ hA2_aug hmax_aug hC

/-- **Triangular-array Jing–Tsao–Zhou TEL Wilks theorem**: under the hypotheses of
`PaperLib.ProbabilityTheory.tendstoInDistribution_empLikWilksStat_scaled` on `Fin (n + 1)`, for
every `γ ∈ [0, 1]`, the transformed empirical log-likelihood ratio
`(σpSq / σvSq) * telLogLikRatio γ (W n ω)` converges in distribution to `chiSquaredMeasure 1`. -/
theorem tendstoInDistribution_telLogLikRatio_chiSquared
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {W : (n : ℕ) → Ω n → Fin (n + 1) → ℝ} (hW : ∀ n, AEMeasurable (W n) (P n))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {σpSq σvSq : ℝ} (hσp : 0 < σpSq) (hσv : 0 < σvSq)
    (hA1 : ∀ ε > 0, Tendsto (fun n => (P n).real {ω |
      ε ≤ |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i, (W n ω i) ^ 2 - σpSq|}) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 ⟨σvSq, hσv.le⟩) P')
    (hA2 : TendstoInDistribution (fun n ω => (√((n + 1 : ℕ) : ℝ))⁻¹ * ∑ i, W n ω i) atTop Z P P')
    (hmax : ∀ ε > 0, Tendsto (fun n => (P n).real {ω |
      ∃ i : Fin (n + 1), ε ≤ (√((n + 1 : ℕ) : ℝ))⁻¹ * |W n ω i|}) atTop (𝓝 0))
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {C : Ω'' → ℝ} (hC : HasLaw C (chiSquaredMeasure 1) P'') :
    TendstoInDistribution (fun n ω => (σpSq / σvSq) * telLogLikRatio γ (W n ω)) atTop C P P'' := by
  simp_rw [telLogLikRatio_def]
  exact tendstoInDistribution_telTransform_of_tendstoInDistribution_chiSquared
    (fun n => measurable_empLikWilksStat.comp_aemeasurable (hW n))
    (fun _ _ => empLikWilksStat_nonneg _) hγ₀ hγ₁ hσp hσv hC
    (tendstoInDistribution_empLikWilksStat_scaled
      (m := fun n => n + 1) (tendsto_add_atTop_nat 1) hW hσp hσv hA1 hZ hA2 hmax hC)

/-- **Triangular-array Stewart–Ning TAEL Wilks theorem**: under the hypotheses of
`PaperLib.ProbabilityTheory.tendstoInDistribution_aelLogLikRatio_chiSquared`, for every
`γ ∈ [0, 1]`, the transformed adjusted empirical log-likelihood ratio
`(σpSq / σvSq) * taelLogLikRatio (a n ω) γ (W n ω)` converges in distribution to
`chiSquaredMeasure 1`. -/
theorem tendstoInDistribution_taelLogLikRatio_chiSquared
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {W : (n : ℕ) → Ω n → Fin (n + 1) → ℝ} (hW : ∀ n, AEMeasurable (W n) (P n))
    {a : (n : ℕ) → Ω n → ℝ} (ha : ∀ n, AEMeasurable (a n) (P n))
    (ha_rate : ∀ ε > 0, Tendsto (fun n => (P n).real {ω |
      ε ≤ |a n ω| / ((n + 1 : ℕ) : ℝ)}) atTop (𝓝 0))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {σpSq σvSq : ℝ} (hσp : 0 < σpSq) (hσv : 0 < σvSq)
    (hA1 : ∀ ε > 0, Tendsto (fun n => (P n).real {ω |
      ε ≤ |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i, (W n ω i) ^ 2 - σpSq|}) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 ⟨σvSq, hσv.le⟩) P')
    (hA2 : TendstoInDistribution (fun n ω => (√((n + 1 : ℕ) : ℝ))⁻¹ * ∑ i, W n ω i) atTop Z P P')
    (hmax : ∀ ε > 0, Tendsto (fun n => (P n).real {ω |
      ∃ i : Fin (n + 1), ε ≤ (√((n + 1 : ℕ) : ℝ))⁻¹ * |W n ω i|}) atTop (𝓝 0))
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {C : Ω'' → ℝ} (hC : HasLaw C (chiSquaredMeasure 1) P'') :
    TendstoInDistribution (fun n ω => (σpSq / σvSq) * taelLogLikRatio (a n ω) γ (W n ω))
      atTop C P P'' := by
  have hael_meas : ∀ n, AEMeasurable (fun ω => aelLogLikRatio (a n ω) (W n ω)) (P n) := fun n => by
    simp_rw [aelLogLikRatio_def]
    have haug : AEMeasurable (fun ω => aelAugment (a n ω) (W n ω)) (P n) := by
      rw [aemeasurable_pi_iff]; intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [aelAugment_last]
        exact ((ha n).neg).mul (aemeasurable_const.mul
          (Finset.aemeasurable_fun_sum Finset.univ fun i _ =>
            (measurable_pi_apply i).comp_aemeasurable (hW n)))
      · simp only [aelAugment_castSucc]
        exact (measurable_pi_apply i).comp_aemeasurable (hW n)
    exact measurable_empLikWilksStat.comp_aemeasurable haug
  simp_rw [taelLogLikRatio_def]
  exact tendstoInDistribution_telTransform_of_tendstoInDistribution_chiSquared
    hael_meas (fun n ω => aelLogLikRatio_nonneg (a n ω) (W n ω)) hγ₀ hγ₁ hσp hσv hC
    (tendstoInDistribution_aelLogLikRatio_chiSquared
      hW ha ha_rate hσp hσv hA1 hZ hA2 hmax hC)

/-! ### 4. Studentized Scale-Ratio Transfer and Asymptotic $(1 - \alpha)$ Coverage -/

/-- **Studentized scale-ratio Slutsky transfer**: if `(σpSq / σvSq) * L n ω` converges in
distribution to `chiSquaredMeasure 1` with `σpSq > 0`, `σvSq > 0`, and consistent scale estimators
`σpSqHat n → σpSq` and `σvSqHat n → σvSq` in probability, then the Studentized statistic
`(σpSqHat n ω / σvSqHat n ω) * L n ω` converges in distribution to `chiSquaredMeasure 1`. -/
theorem tendstoInDistribution_div_mul_chiSquared
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {L σpSqHat σvSqHat : (n : ℕ) → Ω n → ℝ}
    (hL_meas : ∀ n, AEMeasurable (L n) (P n))
    (hσpHat_meas : ∀ n, AEMeasurable (σpSqHat n) (P n))
    (hσvHat_meas : ∀ n, AEMeasurable (σvSqHat n) (P n))
    {σpSq σvSq : ℝ} (hσp : 0 < σpSq) (hσv : 0 < σvSq)
    (hσp_cons : ∀ ε > 0, Tendsto (fun n => (P n).real {ω | ε ≤ |σpSqHat n ω - σpSq|}) atTop (𝓝 0))
    (hσv_cons : ∀ ε > 0, Tendsto (fun n => (P n).real {ω | ε ≤ |σvSqHat n ω - σvSq|}) atTop (𝓝 0))
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {C : Ω'' → ℝ}
    (hL : TendstoInDistribution (fun n ω => (σpSq / σvSq) * L n ω) atTop C P P'') :
    TendstoInDistribution (fun n ω => (σpSqHat n ω / σvSqHat n ω) * L n ω) atTop C P P'' := by
  let s : (n : ℕ) → Ω n → ℝ := fun n ω => (σpSqHat n ω / σpSq) / (σvSqHat n ω / σvSq)
  have hs_aem : ∀ n, AEMeasurable (s n) (P n) := fun n =>
    ((hσpHat_meas n).div_const σpSq).div ((hσvHat_meas n).div_const σvSq)
  have hs_lim : ∀ ε > 0, Tendsto (fun n => (P n).real {ω | ε ≤ |s n ω - 1|}) atTop (𝓝 0) := by
    intro ε hε
    let δ : ℝ := min (σvSq / 2) (min (ε * σpSq / 4) (ε * σvSq / 4))
    have hδ_pos : 0 < δ := lt_min (half_pos hσv) (lt_min (by positivity) (by positivity))
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_)
      (by simpa using (hσp_cons δ hδ_pos).add (hσv_cons δ hδ_pos))
    have hsub : {ω | ε ≤ |s n ω - 1|} ⊆
        {ω | δ ≤ |σpSqHat n ω - σpSq|} ∪ {ω | δ ≤ |σvSqHat n ω - σvSq|} := by
      intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra hnot; rw [not_or, not_le, not_le] at hnot
      obtain ⟨hp, hv⟩ := hnot
      have hv_lt_half : |σvSqHat n ω - σvSq| < σvSq / 2 := lt_of_lt_of_le hv (min_le_left _ _)
      have hv_pos : σvSq / 2 < σvSqHat n ω := by linarith [(abs_lt.mp hv_lt_half).1]
      have hp_lt : |σpSqHat n ω - σpSq| < ε * σpSq / 4 :=
        lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_left _ _))
      have hv_lt : |σvSqHat n ω - σvSq| < ε * σvSq / 4 :=
        lt_of_lt_of_le hv ((min_le_right _ _).trans (min_le_right _ _))
      have hs_eq : s n ω - 1 =
          ((σpSqHat n ω - σpSq) / σpSq - (σvSqHat n ω - σvSq) / σvSq) / (σvSqHat n ω / σvSq) := by
        have hv_ne : σvSqHat n ω ≠ 0 := by linarith
        dsimp only [s]; field_simp [hσp.ne', hσv.ne', hv_ne]; ring
      have hnum_lt : |(σpSqHat n ω - σpSq) / σpSq - (σvSqHat n ω - σvSq) / σvSq| < ε / 2 := by
        calc |(σpSqHat n ω - σpSq) / σpSq - (σvSqHat n ω - σvSq) / σvSq|
            ≤ |(σpSqHat n ω - σpSq) / σpSq| + |(σvSqHat n ω - σvSq) / σvSq| := abs_sub _ _
          _ = |σpSqHat n ω - σpSq| / σpSq + |σvSqHat n ω - σvSq| / σvSq := by
              rw [abs_div, abs_div, abs_of_pos hσp, abs_of_pos hσv]
          _ < (ε * σpSq / 4) / σpSq + (ε * σvSq / 4) / σvSq :=
              add_lt_add ((div_lt_div_iff_of_pos_right hσp).mpr hp_lt)
                ((div_lt_div_iff_of_pos_right hσv).mpr hv_lt)
          _ = ε / 2 := by field_simp [hσp.ne', hσv.ne']; ring
      have hden_ge : 1 / 2 ≤ |σvSqHat n ω / σvSq| := by
        rw [abs_div, abs_of_pos hσv, le_div_iff₀ hσv]
        have : σvSq / 2 ≤ |σvSqHat n ω| := hv_pos.le.trans (le_abs_self _)
        linarith
      have hden_pos : 0 < |σvSqHat n ω / σvSq| := lt_of_lt_of_le (by norm_num) hden_ge
      have hdiv_lt : |s n ω - 1| < ε := by
        rw [hs_eq, abs_div, div_lt_iff₀ hden_pos]
        calc |(σpSqHat n ω - σpSq) / σpSq - (σvSqHat n ω - σvSq) / σvSq|
            < ε / 2 := hnum_lt
          _ = ε * (1 / 2) := by ring
          _ ≤ ε * |σvSqHat n ω / σvSq| := mul_le_mul_of_nonneg_left hden_ge hε.le
      linarith
    exact (measureReal_mono hsub (measure_ne_top (P n) _)).trans (measureReal_union_le _ _)
  have hprod := hL.continuous_comp_prodMk_of_tendsto_measure_dist_ge (W := s) (c := (1 : ℝ))
    (g := fun p : ℝ × ℝ => p.2 * p.1) (continuous_snd.mul continuous_fst) hs_aem
    (fun ε hε => by simpa only [Real.dist_eq] using hs_lim ε hε)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge (by simpa only [one_mul] using hprod)
    (fun n => ((hσpHat_meas n).div (hσvHat_meas n)).mul (hL_meas n)) fun ε hε =>
      tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  have hmt : {ω : Ω n | ε ≤ dist ((σpSqHat n ω / σvSqHat n ω) * L n ω)
      (s n ω * ((σpSq / σvSq) * L n ω))} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have hid : (σpSqHat n ω / σvSqHat n ω) * L n ω = s n ω * ((σpSq / σvSq) * L n ω) := by
      dsimp only [s]; field_simp [hσp.ne', hσv.ne']
    rw [hid, dist_self]; exact hε
  rw [hmt, measureReal_empty]

private lemma chiSquared_one_quantile_nonneg {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    0 ≤ (chiSquaredMeasure 1).quantile (1 - α) := by
  rw [quantile_chiSquaredMeasure zero_le_one ⟨by linarith, by linarith⟩]
  exact mul_nonneg zero_le_two (TauCeti.inverseRegularizedGamma_nonneg _ _)

private lemma tendsto_measureReal_le_quantile_of_tendstoInDistribution_chiSquared
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {T : (n : ℕ) → Ω n → ℝ}
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {C : Ω'' → ℝ} (hC : HasLaw C (chiSquaredMeasure 1) P'')
    (hT : TendstoInDistribution T atTop C P P'')
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Tendsto (fun n => (P n).real {ω | T n ω ≤ (chiSquaredMeasure 1).quantile (1 - α)})
      atTop (𝓝 (1 - α)) := by
  let q : ℝ := (chiSquaredMeasure 1).quantile (1 - α)
  have hprob : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hnull : NullSingletonClass (chiSquaredMeasure 1) :=
    nullSingletonClass_chiSquaredMeasure zero_lt_one
  have hnull_map : NullSingletonClass (P''.map C) := hC.map_eq ▸ hnull
  have hcdf_q : cdf (chiSquaredMeasure 1) q = 1 - α :=
    Measure.cdf_quantile_of_noAtoms (chiSquaredMeasure 1) (by linarith) (by linarith)
  have hc := hT.tendsto_cdf q
  rw [hC.map_eq, hcdf_q] at hc
  refine hc.congr' (Eventually.of_forall fun n => ?_)
  simp only [cdf_eq_real, Measure.real,
    Measure.map_apply_of_aemeasurable (hT.forall_aemeasurable n) measurableSet_Iic]
  rfl

/-- **Asymptotic $(1 - \alpha)$ coverage for extended-real empirical likelihood**: whenever
`scale n ω * empLikWilksStat (W n ω) → χ²_1` in distribution with `scale n ω > 0` and
`(P n).real {ω | empLikProfile (W n ω) = 0} → 0`, the extended-real confidence region
`{ω | ENNReal.ofReal (scale n ω) * empLogLikRatioEReal (W n ω) ≤ ENNReal.ofReal (χ²_{1, 1 - α})}`
has asymptotic probability `1 - α`. -/
theorem tendsto_measureReal_empLogLikRatioEReal_le_quantile
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {m : ℕ → ℕ} {W : (n : ℕ) → Ω n → Fin (m n) → ℝ}
    {scale : (n : ℕ) → Ω n → ℝ} (hscale_pos : ∀ n ω, 0 < scale n ω)
    (hprof0 : Tendsto (fun n => (P n).real {ω | empLikProfile (W n ω) = 0}) atTop (𝓝 0))
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {C : Ω'' → ℝ} (hC : HasLaw C (chiSquaredMeasure 1) P'')
    (hL : TendstoInDistribution (fun n ω => scale n ω * empLikWilksStat (W n ω)) atTop C P P'')
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    let q : ℝ := (chiSquaredMeasure 1).quantile (1 - α)
    Tendsto (fun n => (P n).real {ω |
      ENNReal.ofReal (scale n ω) * empLogLikRatioEReal (W n ω) ≤ ENNReal.ofReal q})
      atTop (𝓝 (1 - α)) := by
  dsimp only; let q : ℝ := (chiSquaredMeasure 1).quantile (1 - α)
  have hq_nonneg : 0 ≤ q := chiSquared_one_quantile_nonneg hα₀ hα₁
  have hreal_lim := tendsto_measureReal_le_quantile_of_tendstoInDistribution_chiSquared
    hC hL hα₀ hα₁
  rw [Metric.tendsto_atTop] at hreal_lim hprof0 ⊢; intro ε hε
  obtain ⟨N₁, hN₁⟩ := hreal_lim (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hprof0 (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  let A := {ω | ENNReal.ofReal (scale n ω) * empLogLikRatioEReal (W n ω) ≤ ENNReal.ofReal q}
  let B := {ω | scale n ω * empLikWilksStat (W n ω) ≤ q}
  let E0 := {ω | empLikProfile (W n ω) = 0}
  have hAB : A ⊆ B := by
    intro ω hω; simp only [Set.mem_ofPred_eq, A, B] at hω ⊢
    by_cases hp0 : empLikProfile (W n ω) = 0
    · rw [empLogLikRatioEReal_of_eq_zero hp0,
        ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (hscale_pos n ω)), top_le_iff] at hω
      exact absurd hω ENNReal.ofReal_ne_top
    · have hpos : 0 < empLikProfile (W n ω) :=
        lt_of_le_of_ne (empLikProfile_nonneg _) (Ne.symm hp0)
      rw [empLogLikRatioEReal_of_pos hpos, ← ENNReal.ofReal_mul (hscale_pos n ω).le,
        ENNReal.ofReal_le_ofReal_iff hq_nonneg] at hω
      exact hω
  have hBA : B ⊆ A ∪ E0 := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union, A, B, E0] at hω ⊢
    by_cases hp0 : empLikProfile (W n ω) = 0
    · exact Or.inr hp0
    · left
      have hpos : 0 < empLikProfile (W n ω) :=
        lt_of_le_of_ne (empLikProfile_nonneg _) (Ne.symm hp0)
      rw [empLogLikRatioEReal_of_pos hpos, ← ENNReal.ofReal_mul (hscale_pos n ω).le,
        ENNReal.ofReal_le_ofReal_iff hq_nonneg]
      exact hω
  have hle1 : (P n).real A ≤ (P n).real B := measureReal_mono hAB (measure_ne_top (P n) _)
  have hle2 : (P n).real B ≤ (P n).real A + (P n).real E0 :=
    (measureReal_mono hBA (measure_ne_top (P n) _)).trans (measureReal_union_le _ _)
  have hd1 := hN₁ n ((le_max_left _ _).trans hn)
  have hd2 := hN₂ n ((le_max_right _ _).trans hn)
  rw [Real.dist_eq] at hd1 ⊢
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hd2
  rw [abs_lt] at hd1 ⊢; constructor <;> linarith


/-- **Asymptotic $(1 - \alpha)$ coverage for adjusted empirical likelihood (AEL)**: whenever
`scale n ω * aelLogLikRatio (a n ω) (W n ω) → χ²_1` in distribution with `scale n ω > 0` and
`a n ω > 0`, the extended-real AEL confidence region has asymptotic probability `1 - α`. -/
theorem tendsto_measureReal_aelLogLikRatioEReal_le_quantile
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {W : (n : ℕ) → Ω n → Fin (n + 1) → ℝ}
    {a scale : (n : ℕ) → Ω n → ℝ}
    (ha_pos : ∀ n ω, 0 < a n ω) (hscale_pos : ∀ n ω, 0 < scale n ω)
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {C : Ω'' → ℝ} (hC : HasLaw C (chiSquaredMeasure 1) P'')
    (hL : TendstoInDistribution (fun n ω => scale n ω * aelLogLikRatio (a n ω) (W n ω))
      atTop C P P'')
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    let q : ℝ := (chiSquaredMeasure 1).quantile (1 - α)
    Tendsto (fun n => (P n).real {ω |
      ENNReal.ofReal (scale n ω) * aelLogLikRatioEReal (a n ω) (W n ω) ≤ ENNReal.ofReal q})
      atTop (𝓝 (1 - α)) := by
  dsimp only; let q : ℝ := (chiSquaredMeasure 1).quantile (1 - α)
  have hq_nonneg : 0 ≤ q := chiSquared_one_quantile_nonneg hα₀ hα₁
  refine (tendsto_measureReal_le_quantile_of_tendstoInDistribution_chiSquared hC hL hα₀ hα₁).congr
    fun n => ?_
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]
  rw [aelLogLikRatioEReal_of_pos (Nat.succ_pos n) (ha_pos n ω),
    ← ENNReal.ofReal_mul (hscale_pos n ω).le, ENNReal.ofReal_le_ofReal_iff hq_nonneg]

/-- **Asymptotic $(1 - \alpha)$ coverage for extended-real transformed empirical likelihood (TEL)**:
whenever `scale n ω * telLogLikRatio γ (W n ω) → χ²_1` in distribution with `scale n ω > 0` and
`(P n).real {ω | empLikProfile (W n ω) = 0} → 0`, the extended-real TEL confidence region has
asymptotic probability `1 - α`. -/
theorem tendsto_measureReal_telLogLikRatioEReal_le_quantile
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {W : (n : ℕ) → Ω n → Fin (n + 1) → ℝ} (γ : ℝ)
    {scale : (n : ℕ) → Ω n → ℝ} (hscale_pos : ∀ n ω, 0 < scale n ω)
    (hprof0 : Tendsto (fun n => (P n).real {ω | empLikProfile (W n ω) = 0}) atTop (𝓝 0))
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {C : Ω'' → ℝ} (hC : HasLaw C (chiSquaredMeasure 1) P'')
    (hL : TendstoInDistribution (fun n ω => scale n ω * telLogLikRatio γ (W n ω)) atTop C P P'')
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    let q : ℝ := (chiSquaredMeasure 1).quantile (1 - α)
    Tendsto (fun n => (P n).real {ω |
      ENNReal.ofReal (scale n ω) * telLogLikRatioEReal γ (W n ω) ≤ ENNReal.ofReal q})
      atTop (𝓝 (1 - α)) := by
  dsimp only; let q : ℝ := (chiSquaredMeasure 1).quantile (1 - α)
  have hq_nonneg : 0 ≤ q := chiSquared_one_quantile_nonneg hα₀ hα₁
  have hreal_lim := tendsto_measureReal_le_quantile_of_tendstoInDistribution_chiSquared
    hC hL hα₀ hα₁
  rw [Metric.tendsto_atTop] at hreal_lim hprof0 ⊢; intro ε hε
  obtain ⟨N₁, hN₁⟩ := hreal_lim (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hprof0 (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  let A := {ω | ENNReal.ofReal (scale n ω) * telLogLikRatioEReal γ (W n ω) ≤ ENNReal.ofReal q}
  let B := {ω | scale n ω * telLogLikRatio γ (W n ω) ≤ q}
  let E0 := {ω | empLikProfile (W n ω) = 0}
  have hAB : A ⊆ B := by
    intro ω hω; simp only [Set.mem_ofPred_eq, A, B] at hω ⊢
    rw [telLogLikRatioEReal_def] at hω; split_ifs at hω with hp0
    · rw [ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (hscale_pos n ω)), top_le_iff] at hω
      exact absurd hω ENNReal.ofReal_ne_top
    · rw [← ENNReal.ofReal_mul (hscale_pos n ω).le,
        ENNReal.ofReal_le_ofReal_iff hq_nonneg] at hω
      exact hω
  have hBA : B ⊆ A ∪ E0 := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union, A, B, E0] at hω ⊢
    by_cases hp0 : empLikProfile (W n ω) = 0
    · exact Or.inr hp0
    · left; rw [telLogLikRatioEReal_def, ite_eq_right_iff.mpr (fun h => absurd h.1 hp0),
        ← ENNReal.ofReal_mul (hscale_pos n ω).le, ENNReal.ofReal_le_ofReal_iff hq_nonneg]
      exact hω
  have hle1 : (P n).real A ≤ (P n).real B := measureReal_mono hAB (measure_ne_top (P n) _)
  have hle2 : (P n).real B ≤ (P n).real A + (P n).real E0 :=
    (measureReal_mono hBA (measure_ne_top (P n) _)).trans (measureReal_union_le _ _)
  have hd1 := hN₁ n ((le_max_left _ _).trans hn)
  have hd2 := hN₂ n ((le_max_right _ _).trans hn)
  rw [Real.dist_eq] at hd1 ⊢
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hd2
  rw [abs_lt] at hd1 ⊢; constructor <;> linarith

/-- **Asymptotic $(1 - \alpha)$ coverage for transformed adjusted empirical likelihood (TAEL)**:
whenever `scale n ω * taelLogLikRatio (a n ω) γ (W n ω) → χ²_1` in distribution with
`scale n ω > 0` and `a n ω > 0`, the extended-real TAEL confidence region has asymptotic
probability `1 - α`. -/
theorem tendsto_measureReal_taelLogLikRatioEReal_le_quantile
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {W : (n : ℕ) → Ω n → Fin (n + 1) → ℝ}
    {a scale : (n : ℕ) → Ω n → ℝ}
    (ha_pos : ∀ n ω, 0 < a n ω) (hscale_pos : ∀ n ω, 0 < scale n ω)
    (γ : ℝ)
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {C : Ω'' → ℝ} (hC : HasLaw C (chiSquaredMeasure 1) P'')
    (hL : TendstoInDistribution (fun n ω => scale n ω * taelLogLikRatio (a n ω) γ (W n ω))
      atTop C P P'')
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    let q : ℝ := (chiSquaredMeasure 1).quantile (1 - α)
    Tendsto (fun n => (P n).real {ω |
      ENNReal.ofReal (scale n ω) * taelLogLikRatioEReal (a n ω) γ (W n ω) ≤ ENNReal.ofReal q})
      atTop (𝓝 (1 - α)) := by
  dsimp only; let q : ℝ := (chiSquaredMeasure 1).quantile (1 - α)
  have hq_nonneg : 0 ≤ q := chiSquared_one_quantile_nonneg hα₀ hα₁
  refine (tendsto_measureReal_le_quantile_of_tendstoInDistribution_chiSquared hC hL hα₀ hα₁).congr
    fun n => ?_
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]
  rw [taelLogLikRatioEReal_of_pos (Nat.succ_pos n) (ha_pos n ω),
    ← ENNReal.ofReal_mul (hscale_pos n ω).le, ENNReal.ofReal_le_ofReal_iff hq_nonneg]

end PaperLib.ProbabilityTheory
