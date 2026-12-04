module

public import PaperLib.Probability.Martingale.HardySpace.Inequalities

import PaperLib.Probability.Martingale.SteinDualDoob
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# Davis Decompositions and Predictable Conditional-Expectation Maximal Bounds

This module develops extended conditional expectations on measurable functions, Weisz's predictable
conditional-expectation maximal bounds, and the quadratic-variation and maximal Davis
decompositions for discrete-time real-valued martingales on a filtered finite measure space
$(\Omega, \mathcal{F}, \mu)$ with $(\mathcal{F}_n)_{n \in \mathbb{N}}$ in Lean with standard
axioms:

1. Extended conditional expectation identity on measurable functions
   (`extCondExp_of_measurable`) and Weisz's predictable conditional-expectation maximal bound
   for $|f_{n+1}|^p$ and $S_{n+1}(f)^p$ ($0 < p < \infty$).
2. Davis decompositions for quadratic variation (`davisQuadDecompBig`, `davisQuadDecompPred`) and
   maximal functions (`davisMaxDecompBig`, `davisMaxDecompPred`) with $\mathcal{G}_p$ and
   $\mathcal{Q}_p / \mathcal{P}_p$ norm bounds for all $1 \le p < \infty$.

## Main declarations

* `MeasureTheory.extCondExp_of_measurable_eq`, `MeasureTheory.extCondExp_of_measurable`,
  `MeasureTheory.StronglyAdapted.lintegral_iSup_extCondExp_norm_rpow_le`,
  `MeasureTheory.StronglyAdapted.lintegral_iSup_extCondExp_quadVar_rpow_le`.
* `MeasureTheory.davisQuadDecompBig`, `MeasureTheory.davisQuadDecompPred`,
  `MeasureTheory.davisQuadDecompBig_add_davisQuadDecompPred`,
  `MeasureTheory.martingale_davisQuadDecompBig`, `MeasureTheory.martingale_davisQuadDecompPred`,
  `MeasureTheory.Martingale.eMartingaleGarsiaNorm_davisQuadDecompBig_le`,
  `MeasureTheory.Martingale.eMartingaleHardyQNorm_davisQuadDecompPred_le`.
* `MeasureTheory.davisMaxDecompBig`, `MeasureTheory.davisMaxDecompPred`,
  `MeasureTheory.davisMaxDecompBig_add_davisMaxDecompPred`,
  `MeasureTheory.martingale_davisMaxDecompBig`, `MeasureTheory.martingale_davisMaxDecompPred`,
  `MeasureTheory.Martingale.eMartingaleGarsiaNorm_davisMaxDecompBig_le`,
  `MeasureTheory.Martingale.eMartingaleHardyPNorm_davisMaxDecompPred_le`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory Topology

namespace MeasureTheory

/-! ### 1. Measurable `extCondExp` identity and Weisz's predictable maximal bound -/

section WeiszMaximalBound

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

private lemma iSup_min_nat_eq_self (x : ℝ≥0∞) : ⨆ M : ℕ, min x (M : ℝ≥0∞) = x := by
  refine le_antisymm (iSup_le fun _ ↦ min_le_left _ _) ?_
  rcases eq_top_or_lt_top x with rfl | hlt
  · rw [top_le_iff, iSup_eq_top]
    intro b hb; obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hb.ne; exact ⟨M, by simp [hM]⟩
  · obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hlt.ne
    exact le_iSup_of_le M (le_of_eq (min_eq_left hM.le).symm)

/-- On an `m`-measurable extended-nonnegative function `X`, `extCondExp m μ X` agrees
pointwise with `X`. -/
theorem extCondExp_of_measurable_eq {m : MeasurableSpace Ω} (hm : m ≤ m0) {μ : Measure[m0] Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ≥0∞} (hX : Measurable[m] X) (ω : Ω) :
    extCondExp m μ X ω = X ω := by
  rw [extCondExp_def]
  have hM : ∀ M : ℕ, ENNReal.ofReal (μ[fun ω' ↦ (min (X ω') (M : ℝ≥0∞)).toReal | m] ω) =
      min (X ω) (M : ℝ≥0∞) := fun M ↦ by
    let g : Ω → ℝ := fun ω' ↦ (min (X ω') (M : ℝ≥0∞)).toReal
    have hg_meas : Measurable[m] g := ENNReal.measurable_toReal.comp (hX.min measurable_const)
    have hg_int : Integrable g μ :=
      (MemLp.of_bound ((hg_meas.mono hm le_rfl).stronglyMeasurable.aestronglyMeasurable) (M : ℝ)
        (.of_forall fun ω' ↦ by
          dsimp only [g]
          rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
          exact (ENNReal.toReal_mono (ENNReal.natCast_ne_top M) (min_le_right _ _)).trans_eq
            (by simp))).integrable one_le_two
    rw [condExp_of_stronglyMeasurable hm hg_meas.stronglyMeasurable hg_int]
    exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (min_le_right _ _))
  simp_rw [hM]
  exact iSup_min_nat_eq_self (X ω)

/-- On an `m`-measurable extended-nonnegative function `X`, `extCondExp m μ X =ᵐ[μ] X`. -/
theorem extCondExp_of_measurable {m : MeasurableSpace Ω} (hm : m ≤ m0) {μ : Measure[m0] Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ≥0∞} (hX : Measurable[m] X) :
    extCondExp m μ X =ᵐ[μ] X :=
  .of_forall (extCondExp_of_measurable_eq hm hX)

private lemma lintegral_iSup_extCondExp_le_two_mul [IsFiniteMeasure μ]
    {U : ℕ → Ω → ℝ≥0∞} (hU_meas : ∀ n, Measurable[ℱ n] (U n))
    (hU_mono : ∀ ω, Monotone (fun n ↦ U n ω)) :
    ∫⁻ ω, ⨆ n : ℕ, extCondExp (ℱ n) μ (U (n + 1)) ω ∂μ ≤
      2 * ∫⁻ ω, ⨆ n : ℕ, U n ω ∂μ := by
  let D : ℕ → Ω → ℝ≥0∞ := fun j ↦ extCondExp (ℱ j) μ (fun ω' ↦ U (j + 1) ω' - U j ω')
  have hU_m0 : ∀ n, Measurable (U n) := fun n ↦ (hU_meas n).mono (ℱ.le n) le_rfl
  have hD_m0 : ∀ j, Measurable (D j) := fun j ↦
    (measurable_extCondExp (ℱ j) μ _).mono (ℱ.le j) le_rfl
  have hstep : ∀ n : ℕ, extCondExp (ℱ n) μ (U (n + 1)) ≤ᵐ[μ] fun ω ↦ U n ω + D n ω := by
    intro n
    have hsplit : U (n + 1) = U n + (U (n + 1) - U n) := funext fun ω' ↦
      (add_tsub_cancel_of_le (hU_mono ω' (Nat.le_succ n))).symm
    rw [hsplit]
    filter_upwards [extCondExp_add_ae_eq (ℱ n) (hU_m0 n).aemeasurable
      ((hU_m0 (n + 1)).sub (hU_m0 n)).aemeasurable] with ω hadd
    rw [hadd, Pi.add_apply, extCondExp_of_measurable_eq (ℱ.le n) (hU_meas n) ω]
    change U n ω + D n ω ≤ U n ω + D n ω
    exact le_rfl
  let W : ℕ → Ω → ℝ≥0∞ := fun N ω ↦ ⨆ n ∈ Finset.range N, extCondExp (ℱ n) μ (U (n + 1)) ω
  have hW_meas : ∀ N, Measurable (W N) := fun N ↦
    Measurable.iSup fun n ↦ Measurable.iSup fun _ ↦
      (measurable_extCondExp (ℱ n) μ _).mono (ℱ.le n) le_rfl
  have hW_mono : ∀ ω, Monotone (fun N ↦ W N ω) := fun ω _ _ hMN ↦
    iSup₂_le fun n hn ↦ le_iSup₂ (f := fun k _ ↦ extCondExp (ℱ k) μ (U (k + 1)) ω) n
      (Finset.range_mono hMN hn)
  have hW_sup : ∀ ω, (⨆ n : ℕ, extCondExp (ℱ n) μ (U (n + 1)) ω) = ⨆ N : ℕ, W N ω :=
    fun ω ↦ le_antisymm
      (iSup_le fun n ↦ le_iSup_of_le (n + 1) (le_iSup₂
        (f := fun k _ ↦ extCondExp (ℱ k) μ (U (k + 1)) ω) n
        (Finset.mem_range.mpr (Nat.lt_succ_self n))))
      (iSup_le fun N ↦ iSup₂_le fun n _ ↦
        le_iSup (fun k ↦ extCondExp (ℱ k) μ (U (k + 1)) ω) n)
  have hN_le : ∀ N : ℕ, ∫⁻ ω, W N ω ∂μ ≤ 2 * ∫⁻ ω, ⨆ n : ℕ, U n ω ∂μ := fun N ↦ by
    have hae : W N ≤ᵐ[μ] fun ω ↦ U N ω + ∑ j ∈ Finset.range N, D j ω := by
      filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range N))).mpr
        fun n _ ↦ hstep n] with ω hω
      refine iSup₂_le fun n hn ↦ (hω n hn).trans (add_le_add
        (hU_mono ω (Finset.mem_range.mp hn).le)
        (Finset.single_le_sum (f := fun j ↦ D j ω) (fun _ _ ↦ zero_le) hn))
    have hD_int : ∫⁻ ω, ∑ j ∈ Finset.range N, D j ω ∂μ ≤ ∫⁻ ω, U N ω ∂μ := by
      rw [lintegral_finsetSum' _ fun j _ ↦ (hD_m0 j).aemeasurable]
      have hDj : ∀ j ∈ Finset.range N,
          ∫⁻ ω, D j ω ∂μ = ∫⁻ ω, (U (j + 1) - U j) ω ∂μ :=
        fun j _ ↦ lintegral_extCondExp (ℱ.le j) ((hU_m0 (j + 1)).sub (hU_m0 j)).aemeasurable
      rw [Finset.sum_congr rfl hDj, ← lintegral_finsetSum' _ fun j _ ↦
        ((hU_m0 (j + 1)).sub (hU_m0 j)).aemeasurable]
      refine lintegral_mono fun ω ↦ ?_
      have htele : ∀ k : ℕ, U 0 ω + ∑ j ∈ Finset.range k, (U (j + 1) ω - U j ω) = U k ω := by
        intro k; induction k with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ← add_assoc, ih,
            add_tsub_cancel_of_le (hU_mono ω (Nat.le_succ m))]
      change ∑ j ∈ Finset.range N, (U (j + 1) ω - U j ω) ≤ U N ω
      exact le_add_self.trans_eq (htele N)
    calc ∫⁻ ω, W N ω ∂μ
        ≤ ∫⁻ ω, (U N ω + ∑ j ∈ Finset.range N, D j ω) ∂μ := lintegral_mono_ae hae
      _ = ∫⁻ ω, U N ω ∂μ + ∫⁻ ω, ∑ j ∈ Finset.range N, D j ω ∂μ :=
          lintegral_add_left (hU_m0 N) _
      _ ≤ ∫⁻ ω, U N ω ∂μ + ∫⁻ ω, U N ω ∂μ := by gcongr
      _ = 2 * ∫⁻ ω, U N ω ∂μ := (two_mul _).symm
      _ ≤ 2 * ∫⁻ ω, ⨆ n : ℕ, U n ω ∂μ :=
          mul_le_mul_right (lintegral_mono fun ω ↦ le_iSup (fun n ↦ U n ω) N) 2
  rw [show (fun ω ↦ ⨆ n : ℕ, extCondExp (ℱ n) μ (U (n + 1)) ω) = fun ω ↦ ⨆ N : ℕ, W N ω
    from funext hW_sup, lintegral_iSup hW_meas fun _ _ hmn ω ↦ hW_mono ω hmn]
  exact iSup_le hN_le

/-- **Weisz's predictable conditional-expectation maximal bound** for adapted processes
($0 < p < \infty$):
$\int_\Omega \sup_{n \in \mathbb{N}} \mathbb{E}_\mu[|f_{n+1}|^p \mid \mathcal{F}_n]\, d\mu \le
2 \int_\Omega (f^*)^p\, d\mu$. -/
theorem StronglyAdapted.lintegral_iSup_extCondExp_norm_rpow_le [IsFiniteMeasure μ]
    {f : ℕ → Ω → ℝ} (hf : StronglyAdapted ℱ f) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ⨆ n : ℕ, extCondExp (ℱ n) μ (fun ω' ↦ ‖f (n + 1) ω'‖ₑ ^ p) ω ∂μ ≤
      2 * ∫⁻ ω, martingaleMaximal f ω ^ p ∂μ := by
  let U : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ martingaleMaximalUpTo f n ω ^ p
  have hU_meas : ∀ n, Measurable[ℱ n] (U n) := fun n ↦
    (hf.measurable_martingaleMaximalUpTo n).pow_const p
  have hU_mono : ∀ ω, Monotone (fun n ↦ U n ω) := fun ω _ _ hmn ↦
    ENNReal.rpow_le_rpow (monotone_martingaleMaximalUpTo f ω hmn) hp.le
  have hpt : ∀ n : ℕ, extCondExp (ℱ n) μ (fun ω' ↦ ‖f (n + 1) ω'‖ₑ ^ p) ≤ᵐ[μ]
      extCondExp (ℱ n) μ (U (n + 1)) := fun n ↦
    extCondExp_mono_ae (ℱ n)
      ((((hf (n + 1)).mono (ℱ.le (n + 1))).measurable.eNorm).pow_const p).aemeasurable
      ((hU_meas (n + 1)).mono (ℱ.le (n + 1)) le_rfl).aemeasurable
      (.of_forall fun ω' ↦ ENNReal.rpow_le_rpow
        (le_iSup₂ (f := fun i _ ↦ ‖f i ω'‖ₑ) (n + 1) le_rfl) hp.le)
  have hsup_le : (fun ω ↦ ⨆ n : ℕ, extCondExp (ℱ n) μ (fun ω' ↦ ‖f (n + 1) ω'‖ₑ ^ p) ω)
      ≤ᵐ[μ] fun ω ↦ ⨆ n : ℕ, extCondExp (ℱ n) μ (U (n + 1)) ω :=
    (ae_all_iff.mpr hpt).mono fun _ hω ↦ iSup_mono hω
  refine (lintegral_mono_ae hsup_le).trans
    ((lintegral_iSup_extCondExp_le_two_mul hU_meas hU_mono).trans_eq ?_)
  congr 1; refine lintegral_congr fun ω ↦ ?_
  rw [martingaleMaximal_eq_iSup_upTo, ENNReal.iSup_rpow_of_nonneg hp.le]

/-- **Weisz's predictable conditional-expectation maximal bound** for quadratic variations
($0 < p < \infty$):
$\int_\Omega \sup_{n \in \mathbb{N}} \mathbb{E}_\mu[S_{n+1}(f)^p \mid \mathcal{F}_n]\, d\mu
\le 2 \int_\Omega S(f)^p\, d\mu$. -/
theorem StronglyAdapted.lintegral_iSup_extCondExp_quadVar_rpow_le [IsFiniteMeasure μ]
    {f : ℕ → Ω → ℝ} (hf : StronglyAdapted ℱ f) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ⨆ n : ℕ,
        extCondExp (ℱ n) μ (fun ω' ↦ martingaleQuadVarUpTo f (n + 1) ω' ^ p) ω ∂μ ≤
      2 * ∫⁻ ω, martingaleQuadVar f ω ^ p ∂μ := by
  let U : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ martingaleQuadVarUpTo f n ω ^ p
  have hU_meas : ∀ n, Measurable[ℱ n] (U n) := fun n ↦
    (hf.measurable_martingaleQuadVarUpTo n).pow_const p
  have hU_mono : ∀ ω, Monotone (fun n ↦ U n ω) := fun ω _ _ hmn ↦
    ENNReal.rpow_le_rpow (monotone_martingaleQuadVarUpTo f ω hmn) hp.le
  refine (lintegral_iSup_extCondExp_le_two_mul hU_meas hU_mono).trans_eq ?_
  congr 1; refine lintegral_congr fun ω ↦ ?_
  rw [martingaleQuadVar_def, ENNReal.iSup_rpow_of_nonneg hp.le]

end WeiszMaximalBound

/-! ### 2. Davis decompositions for quadratic variation and maximal functions -/

section DavisDecompositions

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

private def davisDeltaPrime (f : ℕ → Ω → ℝ) (E : ℕ → Set Ω) (k : ℕ) (ω : Ω) : ℝ :=
  (E k).indicator (fun ω' ↦ f (k + 1) ω' - f k ω') ω

private def davisDeltaDoublePrime (f : ℕ → Ω → ℝ) (E : ℕ → Set Ω) (k : ℕ) (ω : Ω) : ℝ :=
  (E k)ᶜ.indicator (fun ω' ↦ f (k + 1) ω' - f k ω') ω

private lemma davisDelta_split (f : ℕ → Ω → ℝ) (E : ℕ → Set Ω) (k : ℕ) (ω : Ω) :
    davisDeltaPrime f E k ω + davisDeltaDoublePrime f E k ω = f (k + 1) ω - f k ω := by
  dsimp only [davisDeltaPrime, davisDeltaDoublePrime]
  by_cases h : ω ∈ E k <;> simp [h]

private lemma davisDelta_sm_int {f : ℕ → Ω → ℝ} (hf : Martingale f ℱ μ)
    {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet[ℱ (k + 1)] (E k)) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)] (davisDeltaPrime f E k) ∧
      StronglyMeasurable[ℱ (k + 1)] (davisDeltaDoublePrime f E k) ∧
      Integrable (davisDeltaPrime f E k) μ ∧
      Integrable (davisDeltaDoublePrime f E k) μ := by
  have hΔ_sm : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ f (k + 1) ω - f k ω) :=
    (hf.stronglyMeasurable (k + 1)).sub ((hf.stronglyMeasurable k).mono (ℱ.mono (Nat.le_succ k)))
  have hΔ_int : Integrable (fun ω ↦ f (k + 1) ω - f k ω) μ :=
    (hf.integrable (k + 1)).sub (hf.integrable k)
  exact ⟨hΔ_sm.indicator (hE k), hΔ_sm.indicator (hE k).compl,
    hΔ_int.indicator (ℱ.le (k + 1) _ (hE k)), hΔ_int.indicator (ℱ.le (k + 1) _ (hE k).compl)⟩

private lemma martingale_decompBig_of_set [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ}
    (hf : Martingale f ℱ μ) {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet[ℱ (k + 1)] (E k)) :
    Martingale (fun n ω ↦ ∑ k ∈ Finset.range n,
      (davisDeltaDoublePrime f E k ω - μ[davisDeltaDoublePrime f E k | ℱ k] ω)) ℱ μ := by
  let h : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n,
    (davisDeltaDoublePrime f E k ω - μ[davisDeltaDoublePrime f E k | ℱ k] ω)
  have hinfo := fun k ↦ davisDelta_sm_int hf hE k
  have hadp : StronglyAdapted ℱ h := fun n ↦ by
    rw [show h n = ∑ k ∈ Finset.range n,
      (davisDeltaDoublePrime f E k - μ[davisDeltaDoublePrime f E k | ℱ k]) by ext ω; simp [h]]
    refine Finset.stronglyMeasurable_sum _ fun k hk ↦ ?_
    exact ((hinfo k).2.1.mono (ℱ.mono (Finset.mem_range.mp hk))).sub
      (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_of_succ_le (Finset.mem_range.mp hk))))
  have hint : ∀ n, Integrable (h n) μ := fun n ↦ by
    rw [show h n = ∑ k ∈ Finset.range n,
      (davisDeltaDoublePrime f E k - μ[davisDeltaDoublePrime f E k | ℱ k]) by ext ω; simp [h]]
    exact integrable_finsetSum' _ fun k _ ↦ (hinfo k).2.2.2.sub integrable_condExp
  have hce_step : ∀ k, μ[davisDeltaDoublePrime f E k - μ[davisDeltaDoublePrime f E k | ℱ k] |
      ℱ k] =ᵐ[μ] 0 := fun k ↦ by
    have hce_c : μ[μ[davisDeltaDoublePrime f E k | ℱ k] | ℱ k] =
        μ[davisDeltaDoublePrime f E k | ℱ k] :=
      condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp integrable_condExp
    filter_upwards [condExp_sub (hinfo k).2.2.2
      (integrable_condExp (m := ℱ k) (f := davisDeltaDoublePrime f E k)) (ℱ k)] with ω hsub
    simp only [Pi.zero_apply, hsub, Pi.sub_apply, hce_c, sub_self]
  refine ⟨hadp, fun s t hst ↦ ?_⟩
  induction t, hst using Nat.le_induction with
  | base => exact (condExp_of_stronglyMeasurable (ℱ.le s) (hadp s) (hint s)).eventuallyEq
  | succ k hsk ih =>
    change μ[h (k + 1) | ℱ s] =ᵐ[μ] h s
    have hsucc : h (k + 1) = h k +
        (davisDeltaDoublePrime f E k - μ[davisDeltaDoublePrime f E k | ℱ k]) := by
      ext ω; simp [h, Finset.sum_range_succ, sub_eq_add_neg]
    rw [hsucc]
    have htower : μ[davisDeltaDoublePrime f E k - μ[davisDeltaDoublePrime f E k | ℱ k] |
        ℱ s] =ᵐ[μ] 0 :=
      (ℱ.condExp_condExp _ hsk).symm.trans
        ((condExp_congr_ae (hce_step k)).trans (by simp only [condExp_zero]; rfl))
    filter_upwards [condExp_add (hint k) ((hinfo k).2.2.2.sub integrable_condExp) (ℱ s),
      ih, htower] with ω hadd hih htw
    simp only [Pi.add_apply, Pi.zero_apply] at hadd hih htw; rw [hadd, hih, htw, add_zero]

private lemma martingale_decompPred_of_set [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ}
    (hf : Martingale f ℱ μ) {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet[ℱ (k + 1)] (E k)) :
    Martingale (fun n ω ↦ ∑ k ∈ Finset.range n,
      (davisDeltaPrime f E k ω + μ[davisDeltaDoublePrime f E k | ℱ k] ω)) ℱ μ := by
  have hsub_zero : Martingale (fun n ω ↦ f n ω - f 0 ω) ℱ μ :=
    hf.sub ⟨fun n ↦ (hf.stronglyMeasurable 0).mono (ℱ.mono (Nat.zero_le n)), fun s _ _ ↦
      (condExp_of_stronglyMeasurable (ℱ.le s)
        ((hf.stronglyMeasurable 0).mono (ℱ.mono (Nat.zero_le s))) (hf.integrable 0)).eventuallyEq⟩
  have heq : (fun n ω ↦ ∑ k ∈ Finset.range n,
      (davisDeltaPrime f E k ω + μ[davisDeltaDoublePrime f E k | ℱ k] ω)) =
      fun n ω ↦ (f n ω - f 0 ω) - ∑ k ∈ Finset.range n,
        (davisDeltaDoublePrime f E k ω - μ[davisDeltaDoublePrime f E k | ℱ k] ω) := by
    ext n ω
    rw [← Finset.sum_range_sub (fun k ↦ f k ω) n, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← davisDelta_split f E k ω]; ring
  rw [heq]
  exact hsub_zero.sub (martingale_decompBig_of_set hf hE)

private lemma lintegral_tsum_extCondExp_abs_le [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ}
    (hf : Martingale f ℱ μ) {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet[ℱ (k + 1)] (E k))
    {W : Ω → ℝ≥0∞} (C p : ℝ) (hW_lt : ∫⁻ ω, W ω ^ p ∂μ < ⊤) (hp : 1 ≤ p)
    (hsum_le : ∀ N ω, ENNReal.ofReal (∑ k ∈ Finset.range N, |davisDeltaDoublePrime f E k ω|) ≤
      ENNReal.ofReal C * W ω) :
    ∫⁻ ω, (∑' k : ℕ, extCondExp (ℱ k) μ (fun ω' ↦ ‖davisDeltaDoublePrime f E k ω'‖ₑ) ω) ^ p
      ∂μ ≤ ENNReal.ofReal (C * p) ^ p * ∫⁻ ω, W ω ^ p ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hinfo := fun k ↦ davisDelta_sm_int hf hE k
  have hce_eq : ∀ k, extCondExp (ℱ k) μ (fun ω' ↦ ‖davisDeltaDoublePrime f E k ω'‖ₑ) =ᵐ[μ]
      fun ω ↦ ENNReal.ofReal (μ[fun ω' ↦ |davisDeltaDoublePrime f E k ω'| | ℱ k] ω) := by
    intro k
    have heq : (fun ω' ↦ ‖davisDeltaDoublePrime f E k ω'‖ₑ) =
        fun ω' ↦ ENNReal.ofReal |davisDeltaDoublePrime f E k ω'| := funext fun ω' ↦
      Real.eNorm_eq_ofReal_abs _
    rw [heq]
    exact extCondExp_ofReal_ae_eq (ℱ.le k) (.of_forall fun _ ↦ abs_nonneg _)
      (hinfo k).2.2.2.abs
  have hce_nn : ∀ k, 0 ≤ᵐ[μ] μ[fun ω' ↦ |davisDeltaDoublePrime f E k ω'| | ℱ k] := fun k ↦
    condExp_nonneg (.of_forall fun _ ↦ abs_nonneg _)
  let sN : ℕ → Ω → ℝ≥0∞ := fun N ω ↦ ∑ k ∈ Finset.range N,
    extCondExp (ℱ k) μ (fun ω' ↦ ‖davisDeltaDoublePrime f E k ω'‖ₑ) ω
  have hsN_meas : ∀ N, Measurable (sN N) := fun N ↦
    Finset.measurable_sum _ fun k _ ↦ (measurable_extCondExp (ℱ k) μ _).mono (ℱ.le k) le_rfl
  have hsN_mono : ∀ ω, Monotone (fun N ↦ sN N ω) := fun ω _ _ hMN ↦
    Finset.sum_le_sum_of_subset (Finset.range_mono hMN)
  have htsum_eq : (fun ω ↦ (∑' k : ℕ, extCondExp (ℱ k) μ
      (fun ω' ↦ ‖davisDeltaDoublePrime f E k ω'‖ₑ) ω) ^ p) =
      fun ω ↦ ⨆ N : ℕ, sN N ω ^ p := funext fun ω ↦ by
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_rpow_of_nonneg hp0.le]
  rw [htsum_eq, lintegral_iSup (fun N ↦ (hsN_meas N).pow_const p)
    fun _ _ hMN ω ↦ ENNReal.rpow_le_rpow (hsN_mono ω hMN) hp0.le]
  refine iSup_le fun N ↦ ?_
  have hS_meas : ∀ k, StronglyMeasurable (fun ω ↦ |davisDeltaDoublePrime f E k ω|) := fun k ↦
    continuous_abs.comp_stronglyMeasurable ((hinfo k).2.1.mono (ℱ.le (k + 1)))
  have hsum_int : Integrable (fun ω ↦
      (∑ k ∈ Finset.range N, |davisDeltaDoublePrime f E k ω|) ^ p) μ := by
    have hsm : StronglyMeasurable (fun ω ↦ ∑ k ∈ Finset.range N, |davisDeltaDoublePrime f E k ω|) :=
      by
        rw [show (fun ω ↦ ∑ k ∈ Finset.range N, |davisDeltaDoublePrime f E k ω|) =
          ∑ k ∈ Finset.range N, fun ω ↦ |davisDeltaDoublePrime f E k ω| by ext ω; simp]
        exact Finset.stronglyMeasurable_sum _ fun k _ ↦ hS_meas k
    refine ⟨(hsm.measurable.pow_const p).aestronglyMeasurable, ?_⟩
    simp only [hasFiniteIntegral_iff_eNorm,
      Real.eNorm_eq_ofReal (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) _)]
    calc ∫⁻ ω, ENNReal.ofReal ((∑ k ∈ Finset.range N, |davisDeltaDoublePrime f E k ω|) ^ p) ∂μ
        = ∫⁻ ω, ENNReal.ofReal (∑ k ∈ Finset.range N, |davisDeltaDoublePrime f E k ω|) ^ p ∂μ :=
          lintegral_congr fun ω ↦ by
            rw [ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hp0.le]
      _ ≤ ∫⁻ ω, (ENNReal.ofReal C * W ω) ^ p ∂μ :=
          lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (hsum_le N ω) hp0.le
      _ = ENNReal.ofReal C ^ p * ∫⁻ ω, W ω ^ p ∂μ := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
          exact lintegral_const_mul' _ _
            (ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top).ne
      _ < ⊤ :=
          ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top) hW_lt
  have hstein := integral_sum_condExp_rpow_le (ℱ := ℱ)
    (X := fun k ω ↦ |davisDeltaDoublePrime f E k ω|) hp N
    (fun k _ ↦ (hS_meas k).aestronglyMeasurable) (fun _ _ ↦ .of_forall fun _ ↦ abs_nonneg _)
    hsum_int
  have hLHS_ae : (fun ω ↦ sN N ω ^ p) =ᵐ[μ] fun ω ↦ ENNReal.ofReal
      ((∑ k ∈ Finset.range N, μ[fun ω' ↦ |davisDeltaDoublePrime f E k ω'| | ℱ k] ω) ^ p) := by
    filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range N))).mpr fun k _ ↦ hce_eq k,
      (ae_ball_iff (Finset.countable_toSet (Finset.range N))).mpr fun k _ ↦ hce_nn k]
      with ω heq hnn
    dsimp only [sN]
    rw [Finset.sum_congr rfl fun k hk ↦ heq k hk, ← ENNReal.ofReal_sum_of_nonneg hnn,
      ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg hnn) hp0.le]
  rw [lintegral_congr_ae hLHS_ae, ← ofReal_integral_eq_lintegral_ofReal ?_ ?_]
  · refine (ENNReal.ofReal_le_ofReal hstein).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hsum_int
      (.of_forall fun _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) _)]
    calc ENNReal.ofReal (p ^ p) *
            ∫⁻ ω, ENNReal.ofReal ((∑ k ∈ Finset.range N, |davisDeltaDoublePrime f E k ω|) ^ p) ∂μ
        = ENNReal.ofReal p ^ p *
            ∫⁻ ω, ENNReal.ofReal (∑ k ∈ Finset.range N,
              |davisDeltaDoublePrime f E k ω|) ^ p ∂μ := by
          rw [ENNReal.ofReal_rpow_of_nonneg hp0.le hp0.le]
          congr 1; exact lintegral_congr fun ω ↦ by
            rw [ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hp0.le]
      _ ≤ ENNReal.ofReal p ^ p * ∫⁻ ω, (ENNReal.ofReal C * W ω) ^ p ∂μ :=
          mul_le_mul_right (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (hsum_le N ω) hp0.le) _
      _ = ENNReal.ofReal (C * p) ^ p * ∫⁻ ω, W ω ^ p ∂μ := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hp0.le
              ENNReal.ofReal_ne_top).ne,
            ← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
            ← ENNReal.ofReal_mul hp0.le, mul_comm p C]
  · have hS_Lp : MemLp (fun ω ↦ ∑ k ∈ Finset.range N, |davisDeltaDoublePrime f E k ω|)
        (ENNReal.ofReal p) μ :=
      (integrable_norm_rpow_iff (by
          rw [show (fun ω ↦ ∑ k ∈ Finset.range N, |davisDeltaDoublePrime f E k ω|) =
            ∑ k ∈ Finset.range N, fun ω ↦ |davisDeltaDoublePrime f E k ω| by ext ω; simp]
          exact Finset.aestronglyMeasurable_sum _ fun k _ ↦
            (hS_meas k).aestronglyMeasurable)
        (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top).mp (by
          rw [ENNReal.toReal_ofReal hp0.le]
          exact hsum_int.congr (.of_forall fun ω ↦ by
            dsimp only; rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]))
    have hZ_Lp : MemLp (fun ω ↦ ∑ k ∈ Finset.range N,
        μ[fun ω' ↦ |davisDeltaDoublePrime f E k ω'| | ℱ k] ω) (ENNReal.ofReal p) μ :=
      memLp_finsetSum (Finset.range N) fun k hk ↦
        (hS_Lp.mono' (hS_meas k).aestronglyMeasurable (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          exact Finset.single_le_sum (f := fun j ↦ |davisDeltaDoublePrime f E j ω|)
            (fun _ _ ↦ abs_nonneg _) hk)).condExp
          (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
    have h1 := (integrable_norm_rpow_iff hZ_Lp.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top).mpr hZ_Lp
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    exact h1.congr (((ae_ball_iff (Finset.countable_toSet (Finset.range N))).mpr
      fun k _ ↦ hce_nn k).mono fun ω hω ↦ by
        simp only [Real.norm_of_nonneg (Finset.sum_nonneg hω)])
  · exact ((ae_ball_iff (Finset.countable_toSet (Finset.range N))).mpr fun k _ ↦
      hce_nn k).mono fun ω hω ↦ Real.rpow_nonneg (Finset.sum_nonneg hω) p

private lemma eLpNorm_tsum_extCondExp_abs_le [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ}
    (hf : Martingale f ℱ μ) {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet[ℱ (k + 1)] (E k))
    {W : Ω → ℝ≥0∞} (hW_meas : Measurable W) (C p : ℝ) (hC : 0 ≤ C) (hp : 1 ≤ p)
    (hsum_le : ∀ N ω, ENNReal.ofReal (∑ k ∈ Finset.range N, |davisDeltaDoublePrime f E k ω|) ≤
      ENNReal.ofReal C * W ω) :
    eLpNorm (fun ω ↦ ∑' k : ℕ, extCondExp (ℱ k) μ
      (fun ω' ↦ ‖davisDeltaDoublePrime f E k ω'‖ₑ) ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (C * p) * eLpNorm W (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  rcases eq_top_or_lt_top (eLpNorm W (ENNReal.ofReal p) μ) with htop | hlt
  · by_cases hC0 : C = 0
    · subst hC0; simp only [zero_mul, ENNReal.ofReal_zero]
      have hzero : ∀ k ω, davisDeltaDoublePrime f E k ω = 0 := fun k ω ↦ by
        have h1 := hsum_le (k + 1) ω
        simp only [ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
        exact abs_eq_zero.mp (le_antisymm ((Finset.single_le_sum
          (f := fun j ↦ |davisDeltaDoublePrime f E j ω|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans h1) (abs_nonneg _))
      have hB0 : (fun ω ↦ ∑' k : ℕ, extCondExp (ℱ k) μ
          (fun ω' ↦ ‖davisDeltaDoublePrime f E k ω'‖ₑ) ω) = 0 := by
        ext ω; simp only [Pi.zero_apply]
        simp_rw [hzero, eNorm_zero]
        exact tsum_eq_zero_iff.mpr fun k ↦ extCondExp_zero (ℱ k) μ ω
      rw [hB0]; simp
    · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  have hW_lt : ∫⁻ ω, W ω ^ p ∂μ < ⊤ := by
    have h1 := ENNReal.rpow_lt_top_of_nonneg hp0.le hlt.ne
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
      hW_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at h1
    simp_rw [eNorm_eq_self] at h1
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h1
  let B : Ω → ℝ≥0∞ := fun ω ↦ ∑' k : ℕ,
    extCondExp (ℱ k) μ (fun ω' ↦ ‖davisDeltaDoublePrime f E k ω'‖ₑ) ω
  have hB_meas : Measurable B := by
    have heq : B = fun ω ↦ ⨆ N : ℕ, ∑ k ∈ Finset.range N,
        extCondExp (ℱ k) μ (fun ω' ↦ ‖davisDeltaDoublePrime f E k ω'‖ₑ) ω :=
      funext fun ω ↦ ENNReal.tsum_eq_iSup_nat
    rw [heq]
    exact Measurable.iSup fun N ↦ Finset.measurable_sum _ fun k _ ↦
      (measurable_extCondExp (ℱ k) μ _).mono (ℱ.le k) le_rfl
  have hB_int := lintegral_tsum_extCondExp_abs_le hf hE C p hW_lt hp hsum_le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
      hB_meas.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
      hW_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  simp only [eNorm_eq_self]
  refine (ENNReal.rpow_le_rpow hB_int (one_div_nonneg.mpr hp0.le)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

private lemma norm_condExp_davisDeltaDoublePrime_ae [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ}
    (hf : Martingale f ℱ μ) {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet[ℱ (k + 1)] (E k)) (k : ℕ) :
    (fun ω ↦ ‖μ[davisDeltaDoublePrime f E k | ℱ k] ω‖ₑ) ≤ᵐ[μ]
      extCondExp (ℱ k) μ (fun ω' ↦ ‖davisDeltaDoublePrime f E k ω'‖ₑ) := by
  have hinfo := davisDelta_sm_int hf hE k
  have hpos := condExp_mono hinfo.2.2.2 hinfo.2.2.2.abs
    (.of_forall fun ω' ↦ le_abs_self _) (m := ℱ k)
  have hneg := (condExp_neg (davisDeltaDoublePrime f E k) (ℱ k)).symm.le.trans
    (condExp_mono hinfo.2.2.2.neg hinfo.2.2.2.abs
      (.of_forall fun ω' ↦ neg_le_abs _) (m := ℱ k))
  have h2 := extCondExp_ofReal_ae_eq (ℱ.le k) (.of_forall fun _ ↦ abs_nonneg _)
    hinfo.2.2.2.abs
  filter_upwards [hpos, hneg, h2] with ω hp hn hω2
  have h1 : |μ[davisDeltaDoublePrime f E k | ℱ k] ω| ≤
      μ[fun ω' ↦ |davisDeltaDoublePrime f E k ω'| | ℱ k] ω :=
    abs_le.mpr ⟨by simpa only [Pi.neg_apply, neg_le] using hn, hp⟩
  have h3 : ENNReal.ofReal |μ[davisDeltaDoublePrime f E k | ℱ k] ω| ≤
      ENNReal.ofReal (μ[fun ω' ↦ |davisDeltaDoublePrime f E k ω'| | ℱ k] ω) :=
    ENNReal.ofReal_le_ofReal h1
  simpa only [Real.eNorm_eq_ofReal_abs, hω2] using h3

private lemma eMartingaleGarsiaNorm_decompBig_le [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ}
    (hf : Martingale f ℱ μ) {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet[ℱ (k + 1)] (E k))
    {W : Ω → ℝ≥0∞} (hW_meas : Measurable W) (C p : ℝ) (hC : 0 ≤ C) (hp : 1 ≤ p)
    (hsum_le : ∀ N ω, ENNReal.ofReal (∑ k ∈ Finset.range N, |davisDeltaDoublePrime f E k ω|) ≤
      ENNReal.ofReal C * W ω) :
    eMartingaleGarsiaNorm (fun n ω ↦ ∑ k ∈ Finset.range n,
      (davisDeltaDoublePrime f E k ω - μ[davisDeltaDoublePrime f E k | ℱ k] ω))
      (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (C + C * p) * eLpNorm W (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  let h : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n,
    (davisDeltaDoublePrime f E k ω - μ[davisDeltaDoublePrime f E k | ℱ k] ω)
  have hmg : Martingale h ℱ μ := martingale_decompBig_of_set hf hE
  let A : Ω → ℝ≥0∞ := fun ω ↦ ∑' k : ℕ, ‖davisDeltaDoublePrime f E k ω‖ₑ
  let B : Ω → ℝ≥0∞ := fun ω ↦ ∑' k : ℕ,
    extCondExp (ℱ k) μ (fun ω' ↦ ‖davisDeltaDoublePrime f E k ω'‖ₑ) ω
  have hinfo := fun k ↦ davisDelta_sm_int hf hE k
  have hA_meas : Measurable A := by
    have heq : A = fun ω ↦ ⨆ N : ℕ, ∑ k ∈ Finset.range N, ‖davisDeltaDoublePrime f E k ω‖ₑ :=
      funext fun ω ↦ ENNReal.tsum_eq_iSup_nat
    rw [heq]
    exact Measurable.iSup fun N ↦ Finset.measurable_sum _ fun k _ ↦
      ((hinfo k).2.1.mono (ℱ.le (k + 1))).measurable.eNorm
  have hB_meas : Measurable B := by
    have heq : B = fun ω ↦ ⨆ N : ℕ, ∑ k ∈ Finset.range N,
        extCondExp (ℱ k) μ (fun ω' ↦ ‖davisDeltaDoublePrime f E k ω'‖ₑ) ω :=
      funext fun ω ↦ ENNReal.tsum_eq_iSup_nat
    rw [heq]
    exact Measurable.iSup fun N ↦ Finset.measurable_sum _ fun k _ ↦
      (measurable_extCondExp (ℱ k) μ _).mono (ℱ.le k) le_rfl
  have htot_le : martingaleTotalVar h ≤ᵐ[μ] A + B := by
    filter_upwards [ae_all_iff.mpr (norm_condExp_davisDeltaDoublePrime_ae hf hE)] with ω hω
    rw [Pi.add_apply, martingaleTotalVar_def,
      tsum_eq_zero_add' (f := fun n ↦ ‖MeasureTheory.martingaleDiff h n ω‖ₑ)
        CompleteLattice.summable]
    have h0 : ‖MeasureTheory.martingaleDiff h 0 ω‖ₑ = 0 := by simp
    rw [h0, zero_add]
    calc ∑' k : ℕ, ‖MeasureTheory.martingaleDiff h (k + 1) ω‖ₑ
        ≤ ∑' k : ℕ, (‖davisDeltaDoublePrime f E k ω‖ₑ +
            extCondExp (ℱ k) μ (fun ω' ↦ ‖davisDeltaDoublePrime f E k ω'‖ₑ) ω) := by
          refine tsum_le_tsum fun k ↦ ?_
          have hinc : MeasureTheory.martingaleDiff h (k + 1) ω =
              davisDeltaDoublePrime f E k ω - μ[davisDeltaDoublePrime f E k | ℱ k] ω := by
            simp only [h, martingaleDiff_succ, Pi.sub_apply, Finset.sum_range_succ,
              Finset.sum_sub_distrib]
            ring
          rw [hinc]; exact eNorm_sub_le.trans (add_le_add_right (hω k) _)
      _ = A ω + B ω := tsum_add
  have hA_lp : eLpNorm A (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal C * eLpNorm W (ENNReal.ofReal p) μ := by
    rw [← eLpNorm_const_mul_ennreal hW_meas.aestronglyMeasurable]
    refine eLpNorm_mono_eNorm hA_meas.aestronglyMeasurable fun ω ↦ ?_
    rw [eNorm_eq_self, eNorm_eq_self]
    dsimp only [A]; rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N ↦ ?_
    calc ∑ k ∈ Finset.range N, ‖davisDeltaDoublePrime f E k ω‖ₑ
        = ENNReal.ofReal (∑ k ∈ Finset.range N, |davisDeltaDoublePrime f E k ω|) := by
          simp_rw [Real.eNorm_eq_ofReal_abs]
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
      _ ≤ ENNReal.ofReal C * W ω := hsum_le N ω
  have hB_lp : eLpNorm B (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (C * p) * eLpNorm W (ENNReal.ofReal p) μ :=
    eLpNorm_tsum_extCondExp_abs_le hf hE hW_meas C p hC hp hsum_le
  rw [eMartingaleGarsiaNorm_def]
  calc eLpNorm (martingaleTotalVar h) (ENNReal.ofReal p) μ
      ≤ eLpNorm (A + B) (ENNReal.ofReal p) μ :=
        eLpNorm_mono_eNorm_ae hmg.stronglyAdapted.aestronglyMeasurable_martingaleTotalVar
          (htot_le.mono fun ω hω ↦ by rwa [eNorm_eq_self, eNorm_eq_self])
    _ ≤ eLpNorm A (ENNReal.ofReal p) μ + eLpNorm B (ENNReal.ofReal p) μ :=
        eLpNorm_add_le hp_one
    _ ≤ ENNReal.ofReal C * eLpNorm W (ENNReal.ofReal p) μ +
          ENNReal.ofReal (C * p) * eLpNorm W (ENNReal.ofReal p) μ := add_le_add hA_lp hB_lp
    _ = ENNReal.ofReal (C + C * p) * eLpNorm W (ENNReal.ofReal p) μ := by
        rw [← add_mul, ENNReal.ofReal_add hC (mul_nonneg hC hp0.le)]

private lemma eLpNorm_predDecomp_le [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ} (hf : Martingale f ℱ μ)
    {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet[ℱ (k + 1)] (E k))
    {U : ℕ → Ω → ℝ≥0∞} {W : Ω → ℝ≥0∞} (hW_meas : Measurable W)
    (hUW : ∀ n ω, U n ω ≤ W ω) {ϱ : ℕ → Ω → ℝ≥0∞} (hϱ_pred : IsPredictableControl ℱ ϱ)
    (c1 C p : ℝ) (hc1 : 0 ≤ c1) (hC : 0 ≤ C) (hp : 1 ≤ p)
    (hϱ_eq : ∀ n ω, ϱ n ω = ENNReal.ofReal c1 * U n ω + ∑ k ∈ Finset.range (n + 1),
      extCondExp (ℱ k) μ (fun ω' ↦ ‖davisDeltaDoublePrime f E k ω'‖ₑ) ω)
    (hsum_le : ∀ N ω, ENNReal.ofReal (∑ k ∈ Finset.range N, |davisDeltaDoublePrime f E k ω|) ≤
      ENNReal.ofReal C * W ω) :
    eLpNorm (predictableControlLim ϱ) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (c1 + C * p) * eLpNorm W (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  let B_inf : Ω → ℝ≥0∞ := fun ω ↦ ∑' k : ℕ,
    extCondExp (ℱ k) μ (fun ω' ↦ ‖davisDeltaDoublePrime f E k ω'‖ₑ) ω
  have hB_meas : Measurable B_inf := by
    have heq : B_inf = fun ω ↦ ⨆ N : ℕ, ∑ k ∈ Finset.range N,
        extCondExp (ℱ k) μ (fun ω' ↦ ‖davisDeltaDoublePrime f E k ω'‖ₑ) ω :=
      funext fun ω ↦ ENNReal.tsum_eq_iSup_nat
    rw [heq]
    exact Measurable.iSup fun N ↦ Finset.measurable_sum _ fun k _ ↦
      (measurable_extCondExp (ℱ k) μ _).mono (ℱ.le k) le_rfl
  have hlim_le : ∀ ω, predictableControlLim ϱ ω ≤ ENNReal.ofReal c1 * W ω + B_inf ω := fun ω ↦ by
    rw [predictableControlLim_def]
    refine iSup_le fun n ↦ (hϱ_eq n ω).le.trans (add_le_add (mul_le_mul_right (hUW n ω) _) ?_)
    dsimp only [B_inf]; rw [ENNReal.tsum_eq_iSup_nat]
    exact le_iSup (fun m ↦ ∑ k ∈ Finset.range m, extCondExp (ℱ k) μ
      (fun ω' ↦ ‖davisDeltaDoublePrime f E k ω'‖ₑ) ω) (n + 1)
  have hB_lp := eLpNorm_tsum_extCondExp_abs_le hf hE hW_meas C p hC hp hsum_le
  calc eLpNorm (predictableControlLim ϱ) (ENNReal.ofReal p) μ
      ≤ eLpNorm (fun ω ↦ ENNReal.ofReal c1 * W ω + B_inf ω) (ENNReal.ofReal p) μ :=
        eLpNorm_mono_eNorm hϱ_pred.aestronglyMeasurable_lim fun ω ↦ by
          rw [eNorm_eq_self, eNorm_eq_self]; exact hlim_le ω
    _ ≤ eLpNorm (fun ω ↦ ENNReal.ofReal c1 * W ω) (ENNReal.ofReal p) μ +
          eLpNorm B_inf (ENNReal.ofReal p) μ :=
        eLpNorm_add_le hp_one
    _ = ENNReal.ofReal c1 * eLpNorm W (ENNReal.ofReal p) μ +
          eLpNorm B_inf (ENNReal.ofReal p) μ := by
        rw [eLpNorm_const_mul_ennreal hW_meas.aestronglyMeasurable]
    _ ≤ ENNReal.ofReal c1 * eLpNorm W (ENNReal.ofReal p) μ +
          ENNReal.ofReal (C * p) * eLpNorm W (ENNReal.ofReal p) μ := by gcongr
    _ = ENNReal.ofReal (c1 + C * p) * eLpNorm W (ENNReal.ofReal p) μ := by
        rw [← add_mul, ENNReal.ofReal_add hc1 (mul_nonneg hC hp0.le)]

private lemma stronglyMeasurable_partialSups_fn_local {g : ℕ → Ω → ℝ}
    (hg : ∀ n, StronglyMeasurable[ℱ n] (g n)) (N : ℕ) :
    StronglyMeasurable[ℱ N] (partialSups g N) := by
  let _ : MeasurableSpace Ω := ℱ N; rw [partialSups_apply]
  exact Finset.sup'_induction _ _ (fun _ h1 _ h2 ↦ h1.sup h2)
    fun k hk ↦ (hg k).mono (ℱ.mono (Finset.mem_Iic.mp hk))

private def davisQuadSet (f : ℕ → Ω → ℝ) (k : ℕ) : Set Ω :=
  {ω | |f (k + 1) ω - f k ω| ≤ 2 *
    partialSups (fun j ω' ↦ |MeasureTheory.martingaleDiff f j ω'|) k ω}

private lemma measurableSet_davisQuadSet {f : ℕ → Ω → ℝ} (hf : StronglyAdapted ℱ f) (k : ℕ) :
    MeasurableSet[ℱ (k + 1)] (davisQuadSet f k) := by
  have hΔ : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ f (k + 1) ω - f k ω) :=
    (hf (k + 1)).sub ((hf k).mono (ℱ.mono (Nat.le_succ k)))
  have hjm : StronglyMeasurable[ℱ k]
      (partialSups (fun j ω' ↦ |MeasureTheory.martingaleDiff f j ω'|) k) :=
    stronglyMeasurable_partialSups_fn_local
      (fun j ↦ continuous_abs.comp_stronglyMeasurable (hf.martingaleDiff j)) k
  exact measurableSet_le (continuous_abs.comp_stronglyMeasurable hΔ).measurable
    (measurable_const.mul (hjm.mono (ℱ.mono (Nat.le_succ k))).measurable)

/-- Big-jump part $h_n = \sum_{k < n} (\Delta''_k - \mathbb{E}_\mu[\Delta''_k \mid \mathcal{F}_k])$
of the quadratic-variation Davis decomposition, using cutoff $|d_{k+1} f| \le 2 d^*_k(f)$. -/
@[expose] def davisQuadDecompBig (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n,
    ({ω' | |f (k + 1) ω' - f k ω'| ≤ 2 * partialSups
        (fun j ω'' ↦ |MeasureTheory.martingaleDiff f j ω''|) k ω'}ᶜ.indicator
        (fun ω' ↦ f (k + 1) ω' - f k ω') ω -
      μ[{ω' | |f (k + 1) ω' - f k ω'| ≤ 2 * partialSups
        (fun j ω'' ↦ |MeasureTheory.martingaleDiff f j ω''|) k ω'}ᶜ.indicator
        (fun ω' ↦ f (k + 1) ω' - f k ω') | ℱ k] ω)

/-- Predictably controlled part
$g_n = \sum_{k < n} (\Delta'_k + \mathbb{E}_\mu[\Delta''_k \mid \mathcal{F}_k])$
of the quadratic-variation Davis decomposition. -/
@[expose] def davisQuadDecompPred (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n,
    ({ω' | |f (k + 1) ω' - f k ω'| ≤ 2 * partialSups
        (fun j ω'' ↦ |MeasureTheory.martingaleDiff f j ω''|) k ω'}.indicator
        (fun ω' ↦ f (k + 1) ω' - f k ω') ω +
      μ[{ω' | |f (k + 1) ω' - f k ω'| ≤ 2 * partialSups
        (fun j ω'' ↦ |MeasureTheory.martingaleDiff f j ω''|) k ω'}ᶜ.indicator
        (fun ω' ↦ f (k + 1) ω' - f k ω') | ℱ k] ω)

theorem davisQuadDecompBig_def (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (n : ℕ) (ω : Ω) :
    davisQuadDecompBig f ℱ μ n ω = ∑ k ∈ Finset.range n,
      ({ω' | |f (k + 1) ω' - f k ω'| ≤ 2 * partialSups
          (fun j ω'' ↦ |MeasureTheory.martingaleDiff f j ω''|) k ω'}ᶜ.indicator
          (fun ω' ↦ f (k + 1) ω' - f k ω') ω -
        μ[{ω' | |f (k + 1) ω' - f k ω'| ≤ 2 * partialSups
          (fun j ω'' ↦ |MeasureTheory.martingaleDiff f j ω''|) k ω'}ᶜ.indicator
          (fun ω' ↦ f (k + 1) ω' - f k ω') | ℱ k] ω) := rfl

theorem davisQuadDecompPred_def (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (n : ℕ) (ω : Ω) :
    davisQuadDecompPred f ℱ μ n ω = ∑ k ∈ Finset.range n,
      ({ω' | |f (k + 1) ω' - f k ω'| ≤ 2 * partialSups
          (fun j ω'' ↦ |MeasureTheory.martingaleDiff f j ω''|) k ω'}.indicator
          (fun ω' ↦ f (k + 1) ω' - f k ω') ω +
        μ[{ω' | |f (k + 1) ω' - f k ω'| ≤ 2 * partialSups
          (fun j ω'' ↦ |MeasureTheory.martingaleDiff f j ω''|) k ω'}ᶜ.indicator
          (fun ω' ↦ f (k + 1) ω' - f k ω') | ℱ k] ω) := rfl

@[simp, grind =] theorem davisQuadDecompBig_zero (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) (ω : Ω) : davisQuadDecompBig f ℱ μ 0 ω = 0 := by
  simp [davisQuadDecompBig]

@[simp, grind =] theorem davisQuadDecompPred_zero (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) (ω : Ω) : davisQuadDecompPred f ℱ μ 0 ω = 0 := by
  simp [davisQuadDecompPred]

private lemma davisQuadDecompBig_eq (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (n : ℕ) (ω : Ω) :
    davisQuadDecompBig f ℱ μ n ω = ∑ k ∈ Finset.range n,
      (davisDeltaDoublePrime f (davisQuadSet f) k ω -
        μ[davisDeltaDoublePrime f (davisQuadSet f) k | ℱ k] ω) := rfl

private lemma davisQuadDecompPred_eq (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (n : ℕ) (ω : Ω) :
    davisQuadDecompPred f ℱ μ n ω = ∑ k ∈ Finset.range n,
      (davisDeltaPrime f (davisQuadSet f) k ω +
        μ[davisDeltaDoublePrime f (davisQuadSet f) k | ℱ k] ω) := rfl

theorem davisQuadDecompBig_add_davisQuadDecompPred (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) (n : ℕ) (ω : Ω) :
    davisQuadDecompBig f ℱ μ n ω + davisQuadDecompPred f ℱ μ n ω = f n ω - f 0 ω := by
  rw [davisQuadDecompBig_eq, davisQuadDecompPred_eq, ← Finset.sum_add_distrib,
    ← Finset.sum_range_sub (fun k ↦ f k ω) n]
  exact Finset.sum_congr rfl fun k _ ↦ by
    have hsp := davisDelta_split f (davisQuadSet f) k ω; linarith

theorem martingale_davisQuadDecompBig [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ}
    (hf : Martingale f ℱ μ) : Martingale (davisQuadDecompBig f ℱ μ) ℱ μ :=
  martingale_decompBig_of_set hf (measurableSet_davisQuadSet hf.stronglyAdapted)

theorem martingale_davisQuadDecompPred [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ}
    (hf : Martingale f ℱ μ) : Martingale (davisQuadDecompPred f ℱ μ) ℱ μ :=
  martingale_decompPred_of_set hf (measurableSet_davisQuadSet hf.stronglyAdapted)

private lemma jumpMax_le_sqrt_qv (f : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    partialSups (fun j ω' ↦ |MeasureTheory.martingaleDiff f j ω'|) k ω ≤
      Real.sqrt (quadraticVariation f k ω) := by
  rw [Pi.partialSups_apply, partialSups_apply]
  refine Finset.sup'_le _ _ fun j hj ↦ ?_
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp [Real.sqrt_nonneg]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
    rw [martingaleDiff_succ, Pi.sub_apply, ← Real.sqrt_sq (abs_nonneg _), ← Real.norm_eq_abs,
      quadraticVariation_def]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum
      (f := fun q ↦ ‖f (q + 1) ω - f q ω‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_range.mpr (Finset.mem_Iic.mp hj)))

private lemma sum_davisQuadDoublePrime_le (f : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    ENNReal.ofReal (∑ k ∈ Finset.range N,
      |davisDeltaDoublePrime f (davisQuadSet f) k ω|) ≤
      ENNReal.ofReal 2 * martingaleQuadVar f ω := by
  let jmax : ℕ → ℝ := fun k ↦
    partialSups (fun j ω' ↦ |MeasureTheory.martingaleDiff f j ω'|) k ω
  have hjmax_nn : ∀ k, 0 ≤ jmax k := fun k ↦ by
    dsimp only [jmax]; rw [Pi.partialSups_apply, partialSups_apply]
    exact (abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |MeasureTheory.martingaleDiff f j ω|)
      (Finset.mem_Iic.mpr (Nat.zero_le k)))
  have hjmax0 : jmax 0 = 0 := by simp [jmax]
  have hjmax_succ : ∀ k, jmax (k + 1) = max (jmax k) |f (k + 1) ω - f k ω| := fun k ↦ by
    simp [jmax]
  have hsum : ∑ k ∈ Finset.range N, |davisDeltaDoublePrime f (davisQuadSet f) k ω| ≤
      2 * jmax N := by
    calc ∑ k ∈ Finset.range N, |davisDeltaDoublePrime f (davisQuadSet f) k ω|
        ≤ ∑ k ∈ Finset.range N, 2 * (jmax (k + 1) - jmax k) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          dsimp only [davisDeltaDoublePrime]
          by_cases hmem : ω ∈ davisQuadSet f k
          · simp only [Set.mem_compl_iff, hmem, not_true_eq_false, not_false_eq_true,
              Set.indicator_of_notMem, abs_zero]
            have hle : jmax k ≤ jmax (k + 1) := by rw [hjmax_succ]; exact le_max_left _ _
            linarith
          · simp only [Set.mem_compl_iff, hmem, not_false_eq_true, Set.indicator_of_mem]
            have hgt : 2 * jmax k < |f (k + 1) ω - f k ω| := by
              simpa [davisQuadSet, jmax] using hmem
            rw [hjmax_succ, max_eq_right (by linarith [hjmax_nn k])]; linarith
      _ = 2 * jmax N := by
          rw [← Finset.mul_sum, Finset.sum_range_sub jmax N, hjmax0, sub_zero]
  calc ENNReal.ofReal (∑ k ∈ Finset.range N, |davisDeltaDoublePrime f (davisQuadSet f) k ω|)
      ≤ ENNReal.ofReal (2 * Real.sqrt (quadraticVariation f N ω)) :=
        ENNReal.ofReal_le_ofReal (hsum.trans (mul_le_mul_of_nonneg_left
          (jumpMax_le_sqrt_qv f N ω) zero_le_two))
    _ = ENNReal.ofReal 2 * martingaleQuadVarUpTo f N ω := by
        rw [ENNReal.ofReal_mul zero_le_two, martingaleQuadVarUpTo_def]
    _ ≤ ENNReal.ofReal 2 * martingaleQuadVar f ω :=
        mul_le_mul_right (martingaleQuadVarUpTo_le_martingaleQuadVar f N ω) _

/-- Garsia norm bound for the big-jump component of the quadratic-variation Davis decomposition
($1 \le p < \infty$): $\|h\|_{\mathcal{G}_p} \le (2 + 2p)\, \|S(f)\|_p$. -/
theorem Martingale.eMartingaleGarsiaNorm_davisQuadDecompBig_le [IsFiniteMeasure μ]
    {f : ℕ → Ω → ℝ} (hf : Martingale f ℱ μ) {p : ℝ} (hp : 1 ≤ p) :
    eMartingaleGarsiaNorm (davisQuadDecompBig f ℱ μ) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (2 + 2 * p) * eMartingaleHardySNorm f (ENNReal.ofReal p) μ := by
  rw [eMartingaleHardySNorm_def]
  exact eMartingaleGarsiaNorm_decompBig_le hf (measurableSet_davisQuadSet hf.stronglyAdapted)
    hf.stronglyAdapted.measurable_martingaleQuadVar 2 p (by norm_num) hp
    (sum_davisQuadDoublePrime_le f)

private lemma sqrt_sum_add_sq_le {n : ℕ} (a b : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) :
    Real.sqrt (∑ k ∈ Finset.range n, (a k + b k) ^ 2) ≤
      Real.sqrt (∑ k ∈ Finset.range n, a k ^ 2) + ∑ k ∈ Finset.range n, b k := by
  have h2 : Real.sqrt (∑ k ∈ Finset.range n, b k ^ 2) ≤ ∑ k ∈ Finset.range n, b k := by
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun k _ ↦ hb k)]
    refine Real.sqrt_le_sqrt ?_
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, add_sq]
      have hprod : 0 ≤ 2 * (∑ k ∈ Finset.range m, b k) * b m :=
        mul_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun k _ ↦ hb k)) (hb m)
      linarith
  have h1 : Real.sqrt (∑ k ∈ Finset.range n, (a k + b k) ^ 2) ≤
      Real.sqrt (∑ k ∈ Finset.range n, a k ^ 2) + Real.sqrt (∑ k ∈ Finset.range n, b k ^ 2) := by
    rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    refine Real.sqrt_le_sqrt ?_
    have hcs : ∑ k ∈ Finset.range n, a k * b k ≤
        Real.sqrt (∑ k ∈ Finset.range n, a k ^ 2) * Real.sqrt (∑ k ∈ Finset.range n, b k ^ 2) := by
      rw [← Real.sqrt_sq (Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha k) (hb k)),
        ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) a b)
    have hexp : ∑ k ∈ Finset.range n, (a k + b k) ^ 2 =
        (∑ k ∈ Finset.range n, a k ^ 2) + 2 * (∑ k ∈ Finset.range n, a k * b k) +
          ∑ k ∈ Finset.range n, b k ^ 2 := by
      simp_rw [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hexp, add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    linarith
  linarith

/-- Predictable quadratic-variation norm bound for `davisQuadDecompPred` ($1 \le p < \infty$):
$\|g\|_{\mathcal{Q}_p} \le (7 + 2p)\, \|S(f)\|_p$. -/
theorem Martingale.eMartingaleHardyQNorm_davisQuadDecompPred_le [IsFiniteMeasure μ]
    {f : ℕ → Ω → ℝ} (hf : Martingale f ℱ μ) {p : ℝ} (hp : 1 ≤ p) :
    eMartingaleHardyQNorm (davisQuadDecompPred f ℱ μ) ℱ μ (ENNReal.ofReal p) ≤
      ENNReal.ofReal (7 + 2 * p) * eMartingaleHardySNorm f (ENNReal.ofReal p) μ := by
  let B : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ∑ k ∈ Finset.range (n + 1),
    extCondExp (ℱ k) μ (fun ω' ↦ ‖davisDeltaDoublePrime f (davisQuadSet f) k ω'‖ₑ) ω
  let ϱ : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal 3 * martingaleQuadVarUpTo f n ω + B n ω
  have hϱ_pred : IsPredictableControl ℱ ϱ :=
    ⟨fun n ↦ (measurable_const.mul (hf.stronglyAdapted.measurable_martingaleQuadVarUpTo n)).add
        (Finset.measurable_sum _ fun k hk ↦ (measurable_extCondExp (ℱ k) μ _).mono
          (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) le_rfl),
      fun ω _ _ hmn ↦ add_le_add (mul_le_mul_right (monotone_martingaleQuadVarUpTo f ω hmn) _)
        (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hmn)))⟩
  have hE := measurableSet_davisQuadSet hf.stronglyAdapted
  have hctrl : IsPredQuadControl (davisQuadDecompPred f ℱ μ) ℱ μ ϱ := by
    refine ⟨hϱ_pred, fun n ↦ ?_⟩
    filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range (n + 1)))).mpr fun k _ ↦
      norm_condExp_davisDeltaDoublePrime_ae hf hE k] with ω hω
    let a : ℕ → ℝ := fun k ↦ |davisDeltaPrime f (davisQuadSet f) k ω|
    let b : ℕ → ℝ := fun k ↦ |μ[davisDeltaDoublePrime f (davisQuadSet f) k | ℱ k] ω|
    have hqv_g : quadraticVariation (davisQuadDecompPred f ℱ μ) (n + 1) ω ≤
        ∑ k ∈ Finset.range (n + 1), (a k + b k) ^ 2 := by
      rw [quadraticVariation_def]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hinc : davisQuadDecompPred f ℱ μ (k + 1) ω - davisQuadDecompPred f ℱ μ k ω =
          davisDeltaPrime f (davisQuadSet f) k ω +
            μ[davisDeltaDoublePrime f (davisQuadSet f) k | ℱ k] ω := by
        simp [davisQuadDecompPred_eq, Finset.sum_range_succ]
      rw [hinc, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) 2
    have ha_sum : Real.sqrt (∑ k ∈ Finset.range (n + 1), a k ^ 2) ≤
        3 * Real.sqrt (quadraticVariation f n ω) := by
      have hsq_le : ∑ k ∈ Finset.range (n + 1), a k ^ 2 ≤
          quadraticVariation f n ω + a n ^ 2 := by
        rw [Finset.sum_range_succ, quadraticVariation_def]
        refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) le_rfl
        dsimp only [a, davisDeltaPrime]
        by_cases hm : ω ∈ davisQuadSet f k
        · rw [Set.indicator_of_mem hm, Real.norm_eq_abs]
        · rw [Set.indicator_of_notMem hm, abs_zero, sq, mul_zero]; exact sq_nonneg _
      have han_le : a n ≤ 2 * Real.sqrt (quadraticVariation f n ω) := by
        dsimp only [a, davisDeltaPrime]
        by_cases hm : ω ∈ davisQuadSet f n
        · rw [Set.indicator_of_mem hm]
          have hm' : |f (n + 1) ω - f n ω| ≤
              2 * partialSups (fun j ω' ↦ |MeasureTheory.martingaleDiff f j ω'|) n ω := hm
          exact hm'.trans (mul_le_mul_of_nonneg_left (jumpMax_le_sqrt_qv f n ω) zero_le_two)
        · rw [Set.indicator_of_notMem hm, abs_zero]; positivity
      have hadd_sq : Real.sqrt (quadraticVariation f n ω + a n ^ 2) ≤
          Real.sqrt (quadraticVariation f n ω) + a n := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        have han_nn : 0 ≤ a n := abs_nonneg _
        rw [add_sq, Real.sq_sqrt (quadraticVariation_nonneg f n ω)]
        nlinarith [Real.sqrt_nonneg (quadraticVariation f n ω), han_nn]
      have hsqrt_le := (Real.sqrt_le_sqrt hsq_le).trans hadd_sq
      linarith
    have hpt := (Real.sqrt_le_sqrt hqv_g).trans
      (sqrt_sum_add_sq_le a b (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _))
    calc martingaleQuadVarUpTo (davisQuadDecompPred f ℱ μ) (n + 1) ω
        ≤ ENNReal.ofReal (3 * Real.sqrt (quadraticVariation f n ω) +
            ∑ k ∈ Finset.range (n + 1), b k) := by
          rw [martingaleQuadVarUpTo_def]
          exact ENNReal.ofReal_le_ofReal (hpt.trans (by gcongr))
      _ = ENNReal.ofReal 3 * martingaleQuadVarUpTo f n ω + ∑ k ∈ Finset.range (n + 1),
            ‖μ[davisDeltaDoublePrime f (davisQuadSet f) k | ℱ k] ω‖ₑ := by
          rw [ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
            ENNReal.ofReal_mul (by norm_num), martingaleQuadVarUpTo_def]
          congr 1
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
          simp_rw [Real.eNorm_eq_ofReal_abs]
      _ ≤ ϱ n ω := by
          dsimp only [ϱ, B]; refine add_le_add le_rfl (Finset.sum_le_sum fun k hk ↦ hω k hk)
  rw [eMartingaleHardyQNorm_def, eMartingaleHardySNorm_def]
  refine (iInf₂_le ϱ hctrl).trans ((eLpNorm_predDecomp_le hf hE
    hf.stronglyAdapted.measurable_martingaleQuadVar (fun n ω ↦
      martingaleQuadVarUpTo_le_martingaleQuadVar f n ω) hϱ_pred 3 2 p (by norm_num) (by norm_num)
      hp (fun _ _ ↦ rfl) (sum_davisQuadDoublePrime_le f)).trans ?_)
  gcongr; norm_num

private def davisMaxSet (f : ℕ → Ω → ℝ) (k : ℕ) : Set Ω :=
  {ω | |f (k + 1) ω| ≤ 2 * partialSups (fun j ω' ↦ |f j ω'|) k ω}

private lemma measurableSet_davisMaxSet {f : ℕ → Ω → ℝ} (hf : StronglyAdapted ℱ f) (k : ℕ) :
    MeasurableSet[ℱ (k + 1)] (davisMaxSet f k) := by
  have hmax : StronglyMeasurable[ℱ k] (partialSups (fun j ω' ↦ |f j ω'|) k) :=
    stronglyMeasurable_partialSups_fn_local
      (fun j ↦ continuous_abs.comp_stronglyMeasurable (hf j)) k
  exact measurableSet_le (continuous_abs.comp_stronglyMeasurable (hf (k + 1))).measurable
    (measurable_const.mul (hmax.mono (ℱ.mono (Nat.le_succ k))).measurable)

/-- Big-jump part $h_n = \sum_{k < n} (\Delta''_k - \mathbb{E}_\mu[\Delta''_k \mid \mathcal{F}_k])$
of the maximal Davis decomposition, using cutoff $|f_{k+1}| \le 2 f^*_k$. -/
@[expose] def davisMaxDecompBig (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n,
    ({ω' | |f (k + 1) ω'| ≤ 2 * partialSups (fun j ω'' ↦ |f j ω''|) k ω'}ᶜ.indicator
        (fun ω' ↦ f (k + 1) ω' - f k ω') ω -
      μ[{ω' | |f (k + 1) ω'| ≤ 2 * partialSups (fun j ω'' ↦ |f j ω''|) k ω'}ᶜ.indicator
        (fun ω' ↦ f (k + 1) ω' - f k ω') | ℱ k] ω)

/-- Predictably controlled part
$g_n = \sum_{k < n} (\Delta'_k + \mathbb{E}_\mu[\Delta''_k \mid \mathcal{F}_k])$
of the maximal Davis decomposition. -/
@[expose] def davisMaxDecompPred (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n,
    ({ω' | |f (k + 1) ω'| ≤ 2 * partialSups (fun j ω'' ↦ |f j ω''|) k ω'}.indicator
        (fun ω' ↦ f (k + 1) ω' - f k ω') ω +
      μ[{ω' | |f (k + 1) ω'| ≤ 2 * partialSups (fun j ω'' ↦ |f j ω''|) k ω'}ᶜ.indicator
        (fun ω' ↦ f (k + 1) ω' - f k ω') | ℱ k] ω)

theorem davisMaxDecompBig_def (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (n : ℕ) (ω : Ω) :
    davisMaxDecompBig f ℱ μ n ω = ∑ k ∈ Finset.range n,
      ({ω' | |f (k + 1) ω'| ≤ 2 * partialSups (fun j ω'' ↦ |f j ω''|) k ω'}ᶜ.indicator
          (fun ω' ↦ f (k + 1) ω' - f k ω') ω -
        μ[{ω' | |f (k + 1) ω'| ≤ 2 * partialSups (fun j ω'' ↦ |f j ω''|) k ω'}ᶜ.indicator
          (fun ω' ↦ f (k + 1) ω' - f k ω') | ℱ k] ω) := rfl

theorem davisMaxDecompPred_def (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (n : ℕ) (ω : Ω) :
    davisMaxDecompPred f ℱ μ n ω = ∑ k ∈ Finset.range n,
      ({ω' | |f (k + 1) ω'| ≤ 2 * partialSups (fun j ω'' ↦ |f j ω''|) k ω'}.indicator
          (fun ω' ↦ f (k + 1) ω' - f k ω') ω +
        μ[{ω' | |f (k + 1) ω'| ≤ 2 * partialSups (fun j ω'' ↦ |f j ω''|) k ω'}ᶜ.indicator
          (fun ω' ↦ f (k + 1) ω' - f k ω') | ℱ k] ω) := rfl

@[simp, grind =] theorem davisMaxDecompBig_zero (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) (ω : Ω) : davisMaxDecompBig f ℱ μ 0 ω = 0 := by
  simp [davisMaxDecompBig]

@[simp, grind =] theorem davisMaxDecompPred_zero (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) (ω : Ω) : davisMaxDecompPred f ℱ μ 0 ω = 0 := by
  simp [davisMaxDecompPred]

private lemma davisMaxDecompBig_eq (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (n : ℕ) (ω : Ω) :
    davisMaxDecompBig f ℱ μ n ω = ∑ k ∈ Finset.range n,
      (davisDeltaDoublePrime f (davisMaxSet f) k ω -
        μ[davisDeltaDoublePrime f (davisMaxSet f) k | ℱ k] ω) := rfl

private lemma davisMaxDecompPred_eq (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (n : ℕ) (ω : Ω) :
    davisMaxDecompPred f ℱ μ n ω = ∑ k ∈ Finset.range n,
      (davisDeltaPrime f (davisMaxSet f) k ω +
        μ[davisDeltaDoublePrime f (davisMaxSet f) k | ℱ k] ω) := rfl

theorem davisMaxDecompBig_add_davisMaxDecompPred (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) (n : ℕ) (ω : Ω) :
    davisMaxDecompBig f ℱ μ n ω + davisMaxDecompPred f ℱ μ n ω = f n ω - f 0 ω := by
  rw [davisMaxDecompBig_eq, davisMaxDecompPred_eq, ← Finset.sum_add_distrib,
    ← Finset.sum_range_sub (fun k ↦ f k ω) n]
  exact Finset.sum_congr rfl fun k _ ↦ by
    have hsp := davisDelta_split f (davisMaxSet f) k ω; linarith

theorem martingale_davisMaxDecompBig [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ}
    (hf : Martingale f ℱ μ) : Martingale (davisMaxDecompBig f ℱ μ) ℱ μ :=
  martingale_decompBig_of_set hf (measurableSet_davisMaxSet hf.stronglyAdapted)

theorem martingale_davisMaxDecompPred [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ}
    (hf : Martingale f ℱ μ) : Martingale (davisMaxDecompPred f ℱ μ) ℱ μ :=
  martingale_decompPred_of_set hf (measurableSet_davisMaxSet hf.stronglyAdapted)

private lemma sum_davisMaxDoublePrime_le_upTo (f : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    ENNReal.ofReal (∑ k ∈ Finset.range N, |davisDeltaDoublePrime f (davisMaxSet f) k ω|) ≤
      4 * martingaleMaximalUpTo f N ω := by
  let fstar : ℕ → ℝ := fun k ↦ partialSups (fun j ω' ↦ |f j ω'|) k ω
  have hfstar_nn : ∀ k, 0 ≤ fstar k := fun k ↦ by
    dsimp only [fstar]; rw [Pi.partialSups_apply, partialSups_apply]
    exact (abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |f j ω|)
      (Finset.mem_Iic.mpr (Nat.zero_le k)))
  have hfstar_succ : ∀ k, fstar (k + 1) = max (fstar k) |f (k + 1) ω| := fun k ↦ by
    simp [fstar]
  have hfstar_le : ∀ k, |f k ω| ≤ fstar k := fun k ↦
    le_partialSups_of_le (fun j ω' ↦ |f j ω'|) le_rfl ω
  have hsum : ∑ k ∈ Finset.range N, |davisDeltaDoublePrime f (davisMaxSet f) k ω| ≤
      4 * (fstar N - fstar 0) := by
    rw [← Finset.sum_range_sub fstar N, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    dsimp only [davisDeltaDoublePrime]
    by_cases hm : ω ∈ davisMaxSet f k
    · simp only [Set.mem_compl_iff, hm, not_true_eq_false, not_false_eq_true,
        Set.indicator_of_notMem, abs_zero]
      have hle : fstar k ≤ fstar (k + 1) := by rw [hfstar_succ]; exact le_max_left _ _
      linarith
    · simp only [Set.mem_compl_iff, hm, not_false_eq_true, Set.indicator_of_mem]
      have hgt : 2 * fstar k < |f (k + 1) ω| := by simpa [davisMaxSet, fstar] using hm
      rw [hfstar_succ, max_eq_right (by linarith [hfstar_nn k])]
      have htri : |f (k + 1) ω - f k ω| ≤ |f (k + 1) ω| + fstar k :=
        (abs_sub _ _).trans (by gcongr; exact hfstar_le k)
      linarith [hfstar_nn k]
  calc ENNReal.ofReal (∑ k ∈ Finset.range N, |davisDeltaDoublePrime f (davisMaxSet f) k ω|)
      ≤ ENNReal.ofReal (4 * fstar N) :=
        ENNReal.ofReal_le_ofReal (hsum.trans (by linarith [hfstar_nn 0]))
    _ = 4 * martingaleMaximalUpTo f N ω := by
        rw [ENNReal.ofReal_mul (by norm_num), martingaleMaximalUpTo_eq_ofReal_partialSups]
        norm_num; rfl

private lemma sum_davisMaxDoublePrime_le (f : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    ENNReal.ofReal (∑ k ∈ Finset.range N, |davisDeltaDoublePrime f (davisMaxSet f) k ω|) ≤
      ENNReal.ofReal 4 * martingaleMaximal f ω :=
  (sum_davisMaxDoublePrime_le_upTo f N ω).trans (by
    rw [show ENNReal.ofReal 4 = 4 by norm_num]
    exact mul_le_mul_right (martingaleMaximalUpTo_le_martingaleMaximal f N ω) 4)

/-- Garsia norm bound for the big-jump component of the maximal Davis decomposition
($1 \le p < \infty$): $\|h\|_{\mathcal{G}_p} \le (4 + 4p)\, \|f^*\|_p$. -/
theorem Martingale.eMartingaleGarsiaNorm_davisMaxDecompBig_le [IsFiniteMeasure μ]
    {f : ℕ → Ω → ℝ} (hf : Martingale f ℱ μ) {p : ℝ} (hp : 1 ≤ p) :
    eMartingaleGarsiaNorm (davisMaxDecompBig f ℱ μ) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (4 + 4 * p) * eMartingaleHardyMaxNorm f (ENNReal.ofReal p) μ := by
  rw [eMartingaleHardyMaxNorm_def]
  exact eMartingaleGarsiaNorm_decompBig_le hf (measurableSet_davisMaxSet hf.stronglyAdapted)
    hf.stronglyAdapted.measurable_martingaleMaximal 4 p (by norm_num) hp
    (sum_davisMaxDoublePrime_le f)

/-- Predictable maximal-control norm bound for `davisMaxDecompPred` ($1 \le p < \infty$):
$\|g\|_{\mathcal{P}_p} \le (13 + 4p)\, \|f^*\|_p$. -/
theorem Martingale.eMartingaleHardyPNorm_davisMaxDecompPred_le [IsFiniteMeasure μ]
    {f : ℕ → Ω → ℝ} (hf : Martingale f ℱ μ) {p : ℝ} (hp : 1 ≤ p) :
    eMartingaleHardyPNorm (davisMaxDecompPred f ℱ μ) ℱ μ (ENNReal.ofReal p) ≤
      ENNReal.ofReal (13 + 4 * p) * eMartingaleHardyMaxNorm f (ENNReal.ofReal p) μ := by
  let B : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ∑ k ∈ Finset.range (n + 1),
    extCondExp (ℱ k) μ (fun ω' ↦ ‖davisDeltaDoublePrime f (davisMaxSet f) k ω'‖ₑ) ω
  let ϱ : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal 7 * martingaleMaximalUpTo f n ω + B n ω
  have hϱ_pred : IsPredictableControl ℱ ϱ :=
    ⟨fun n ↦ (measurable_const.mul (hf.stronglyAdapted.measurable_martingaleMaximalUpTo n)).add
        (Finset.measurable_sum _ fun k hk ↦ (measurable_extCondExp (ℱ k) μ _).mono
          (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) le_rfl),
      fun ω _ _ hmn ↦ add_le_add (mul_le_mul_right (monotone_martingaleMaximalUpTo f ω hmn) _)
        (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hmn)))⟩
  have hE := measurableSet_davisMaxSet hf.stronglyAdapted
  have hctrl : IsPredMaxControl (davisMaxDecompPred f ℱ μ) ℱ μ ϱ := by
    refine ⟨hϱ_pred, fun n ↦ ?_⟩
    filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range (n + 1)))).mpr fun k _ ↦
      norm_condExp_davisDeltaDoublePrime_ae hf hE k] with ω hω
    let δ'' : ℕ → ℝ := fun k ↦ davisDeltaDoublePrime f (davisMaxSet f) k ω
    let c : ℕ → ℝ := fun k ↦ μ[davisDeltaDoublePrime f (davisMaxSet f) k | ℱ k] ω
    have hsum_g : davisMaxDecompPred f ℱ μ (n + 1) ω =
        (f (n + 1) ω - δ'' n) - f 0 ω - (∑ k ∈ Finset.range n, δ'' k) +
          ∑ k ∈ Finset.range (n + 1), c k := by
      have htot := davisMaxDecompBig_add_davisMaxDecompPred f ℱ μ (n + 1) ω
      rw [davisMaxDecompBig_eq, davisMaxDecompPred_eq] at htot
      change (∑ k ∈ Finset.range (n + 1), (δ'' k - c k)) +
        davisMaxDecompPred f ℱ μ (n + 1) ω = f (n + 1) ω - f 0 ω at htot
      rw [Finset.sum_sub_distrib, Finset.sum_range_succ] at htot
      linarith
    have hhead : ‖f (n + 1) ω - δ'' n‖ₑ ≤ 2 * martingaleMaximalUpTo f n ω := by
      rw [Real.eNorm_eq_ofReal_abs, martingaleMaximalUpTo_eq_ofReal_partialSups,
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [δ'', davisDeltaDoublePrime]
      by_cases hm : ω ∈ davisMaxSet f n
      · rw [Set.indicator_of_notMem (not_notMem.mpr hm), sub_zero]; exact hm
      · rw [Set.indicator_of_mem hm, sub_sub_cancel]
        exact (le_partialSups_of_le (fun j ω' ↦ |f j ω'|) le_rfl ω).trans
          (le_mul_of_one_le_left ((abs_nonneg _).trans
            (le_partialSups_of_le (fun j ω' ↦ |f j ω'|) (Nat.zero_le n) ω)) (by norm_num))
    have hf0_le : ‖f 0 ω‖ₑ ≤ martingaleMaximalUpTo f n ω :=
      le_iSup₂ (f := fun i _ ↦ ‖f i ω‖ₑ) 0 (Nat.zero_le n)
    have hsum_dd : ‖∑ k ∈ Finset.range n, δ'' k‖ₑ ≤ 4 * martingaleMaximalUpTo f n ω := by
      rw [Real.eNorm_eq_ofReal_abs]
      exact (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans
        (sum_davisMaxDoublePrime_le_upTo f n ω)
    have hce_sum : ‖∑ k ∈ Finset.range (n + 1), c k‖ₑ ≤ B n ω :=
      (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ hω k hk)
    calc ‖davisMaxDecompPred f ℱ μ (n + 1) ω‖ₑ
        ≤ ‖(f (n + 1) ω - δ'' n) - f 0 ω - ∑ k ∈ Finset.range n, δ'' k‖ₑ +
            ‖∑ k ∈ Finset.range (n + 1), c k‖ₑ := by rw [hsum_g]; exact eNorm_add_le _ _
      _ ≤ (‖f (n + 1) ω - δ'' n‖ₑ + ‖f 0 ω‖ₑ + ‖∑ k ∈ Finset.range n, δ'' k‖ₑ) + B n ω :=
          add_le_add (eNorm_sub_le.trans (add_le_add eNorm_sub_le le_rfl)) hce_sum
      _ ≤ (2 * martingaleMaximalUpTo f n ω + martingaleMaximalUpTo f n ω +
            4 * martingaleMaximalUpTo f n ω) + B n ω := by gcongr
      _ = ϱ n ω := by
          dsimp only [ϱ]; congr 1
          calc (2 : ℝ≥0∞) * martingaleMaximalUpTo f n ω + martingaleMaximalUpTo f n ω +
                4 * martingaleMaximalUpTo f n ω
              = (2 + 1 + 4) * martingaleMaximalUpTo f n ω := by
                rw [add_mul, add_mul, one_mul]
            _ = ENNReal.ofReal 7 * martingaleMaximalUpTo f n ω := by norm_num
  rw [eMartingaleHardyPNorm_def, eMartingaleHardyMaxNorm_def]
  refine (iInf₂_le ϱ hctrl).trans ((eLpNorm_predDecomp_le hf hE
    hf.stronglyAdapted.measurable_martingaleMaximal (fun n ω ↦
      martingaleMaximalUpTo_le_martingaleMaximal f n ω) hϱ_pred 7 4 p (by norm_num) (by norm_num)
      hp (fun _ _ ↦ rfl) (sum_davisMaxDoublePrime_le f)).trans ?_)
  gcongr; norm_num

end DavisDecompositions

end MeasureTheory

