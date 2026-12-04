module

public import PaperLib.Probability.Malliavin.Rademacher.Divergence
public import PaperLib.Probability.SteinMethod.NormalEquation.LipschitzRemainder

/-!
# Rademacher Malliavin–Stein Indicator Decomposition and Berry–Esseen Transfers

Malliavin–Stein indicator decomposition, Stein-weight integrability and expectation identity, and
uniform, tail-concentration, and polynomial-moment Kolmogorov Berry–Esseen transfer bounds on
`(ℕ → ℝ, rademacherSeqLaw p)`, following Eichelsbacher, Rednoß, Thäle, and Zheng (2023),
*Ann. Inst. H. Poincaré Probab. Stat.* 59(1), 271–302. All declarations in this module are proved
under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.ae_summable_abs_rademacherSteinWeight`,
  `ProbabilityTheory.aestronglyMeasurable_rademacherSteinWeight`,
  `ProbabilityTheory.integrable_rademacherSteinWeight`,
  `ProbabilityTheory.integral_rademacherSteinWeight_of_integral_eq_zero`:
  almost-everywhere absolute summability, measurability, `L¹`-integrability, and variance
  expectation identity for `rademacherSteinWeight`.
* `ProbabilityTheory.abs_measureReal_le_sub_cdf_le_rademacher_stein_decomp`,
  `ProbabilityTheory.abs_measureReal_le_sub_cdf_le_rademacher_uniform`,
  `ProbabilityTheory.HasLaw.abs_measureReal_comp_le_sub_cdf_le_rademacher_uniform`,
  `ProbabilityTheory.abs_measureReal_le_sub_cdf_le_rademacher_of_tail_le`,
  `ProbabilityTheory.abs_measureReal_le_sub_cdf_le_rademacher_of_integral_pow_le`:
  exact indicator Malliavin–Stein decomposition (with ramp mollification and Fatou passage avoiding
  redundant Sobolev assumptions on indicator jumps), uniform Kolmogorov bound, law transfer, and
  non-uniform tail-concentration and `(1 + |z|)⁻ᵏ` moment transfers.
* `ProbabilityTheory.exists_nontrivial_rademacher_stein_decomp`,
  `ProbabilityTheory.not_abs_measureReal_le_sub_cdf_le_without_div_remainder`:
  positive and sharpness witnesses on `(ℕ → ℝ, rademacherSeqLaw p)`.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Rademacher Stein Weight Integrability and Malliavin–Stein Decomposition -/

section SteinDecomposition

private lemma sobolev_memLp {p : ℕ → ℝ} {F : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F) :
    MemLp F 2 (rademacherSeqLaw p) := ((inRademacherSobolev_iff p F).mp hF).1

private lemma sobolev_sum {p : ℕ → ℝ} {F : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F) :
    Summable (fun k : ℕ ↦ ∫ x, (rademacherGrad p k F x) ^ 2 ∂(rademacherSeqLaw p)) :=
  ((inRademacherSobolev_iff p F).mp hF).2

private lemma div_memLp_u {p : ℕ → ℝ} {u : ℕ → (ℕ → ℝ) → ℝ} {K : (ℕ → ℝ) → ℝ}
    (h : HasRademacherDiv p u K) (k : ℕ) : MemLp (u k) 2 (rademacherSeqLaw p) :=
  ((hasRademacherDiv_iff p u K).mp h).1 k

private lemma div_sum_u {p : ℕ → ℝ} {u : ℕ → (ℕ → ℝ) → ℝ} {K : (ℕ → ℝ) → ℝ}
    (h : HasRademacherDiv p u K) :
    Summable (fun k : ℕ ↦ ∫ x, (u k x) ^ 2 ∂(rademacherSeqLaw p)) :=
  ((hasRademacherDiv_iff p u K).mp h).2.1

private lemma div_memLp_K {p : ℕ → ℝ} {u : ℕ → (ℕ → ℝ) → ℝ} {K : (ℕ → ℝ) → ℝ}
    (h : HasRademacherDiv p u K) : MemLp K 2 (rademacherSeqLaw p) :=
  ((hasRademacherDiv_iff p u K).mp h).2.2.1

private lemma div_eq {p : ℕ → ℝ} {u : ℕ → (ℕ → ℝ) → ℝ} {K : (ℕ → ℝ) → ℝ}
    (h : HasRademacherDiv p u K) {G : (ℕ → ℝ) → ℝ} (hG : InRademacherSobolev p G) :
    ∫ x, (∑' k : ℕ, rademacherGrad p k G x * u k x) ∂(rademacherSeqLaw p) =
      ∫ x, G x * K x ∂(rademacherSeqLaw p) :=
  ((hasRademacherDiv_iff p u K).mp h).2.2.2 G hG

private lemma abs_tsum_le {f : ℕ → ℝ} (hf : Summable (fun k ↦ |f k|)) :
    |∑' k, f k| ≤ ∑' k, |f k| := by
  simpa only [Real.norm_eq_abs] using
    norm_tsum_le_tsum_norm (f := f) (by simpa only [Real.norm_eq_abs] using hf)

private lemma aemeasurable_rademacherGrad {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F : (ℕ → ℝ) → ℝ} (hF : AEMeasurable F (rademacherSeqLaw p)) (k : ℕ) :
    AEMeasurable (rademacherGrad p k F) (rademacherSeqLaw p) := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have h1 : AEMeasurable (rademacherFlipPos k F) (rademacherSeqLaw p) :=
    rademacherFlipPos_def k F ▸ hF.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_update_rademacherSeqMeasure hpIcc (Or.inl ⟨rfl, (hp k).1⟩))
  have h2 : AEMeasurable (rademacherFlipNeg k F) (rademacherSeqLaw p) :=
    rademacherFlipNeg_def k F ▸ hF.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_update_rademacherSeqMeasure hpIcc (Or.inr ⟨rfl, (hp k).2⟩))
  rw [rademacherGrad_def]; exact aemeasurable_const.mul (h1.sub h2)

private lemma aestronglyMeasurable_tsum_of_ae_summable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ} (hf : ∀ k, AEStronglyMeasurable (f k) μ)
    (hsum : ∀ᵐ x ∂μ, Summable (fun k ↦ f k x)) :
    AEStronglyMeasurable (fun x ↦ ∑' k : ℕ, f k x) μ := by
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
    (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦ hf k) ?_
  filter_upwards [hsum] with x hx; exact hx.hasSum.tendsto_sum_nat

private lemma summable_of_tsum_ofReal_ne_top {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (htop : (∑' k : ℕ, ENNReal.ofReal (f k)) ≠ ∞) :
    Summable f ∧ ∑' k : ℕ, f k = (∑' k : ℕ, ENNReal.ofReal (f k)).toReal := by
  have hsum : Summable f := summable_of_sum_le hf
    (c := (∑' k : ℕ, ENNReal.ofReal (f k)).toReal) fun s ↦ by
      have hle : ∑ k ∈ s, ENNReal.ofReal (f k) ≤ ∑' k : ℕ, ENNReal.ofReal (f k) := sum_le_tsum s
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hf k)] at hle
      exact (ENNReal.ofReal_le_iff_le_toReal htop).mp hle
  exact ⟨hsum, by
    rw [← ENNReal.ofReal_tsum_of_nonneg hf hsum, ENNReal.toReal_ofReal (tsum_nonneg hf)]⟩

private lemma summable_integral_of_tsum_enorm_ne_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : ℕ → α → ℝ} (hg : ∀ k, Integrable (g k) μ)
    (htop : (∑' k : ℕ, ∫⁻ x, ‖g k x‖ₑ ∂μ) ≠ ∞) :
    Summable (fun k : ℕ ↦ ∫ x, ‖g k x‖ ∂μ) ∧ Summable (fun k : ℕ ↦ ∫ x, g k x ∂μ) := by
  have hnorm (k : ℕ) : ENNReal.ofReal (∫ x, ‖g k x‖ ∂μ) = ∫⁻ x, ‖g k x‖ₑ ∂μ :=
    (ofReal_integral_eq_lintegral_ofReal (hg k).norm
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)).trans
      (lintegral_congr fun x ↦ by rw [Real.norm_eq_abs, Real.eNorm_eq_ofReal_abs])
  have htsum : (∑' k : ℕ, ENNReal.ofReal (∫ x, ‖g k x‖ ∂μ)) = ∑' k : ℕ, ∫⁻ x, ‖g k x‖ₑ ∂μ :=
    tsum_congr hnorm
  have hs := (summable_of_tsum_ofReal_ne_top (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (htsum.symm ▸ htop)).1
  exact ⟨hs, Summable.of_norm_bounded hs fun k ↦ norm_integral_le_integral_norm _⟩

private lemma summable_abs_mul_of_l2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {v u : ℕ → α → ℝ} (hv_m : ∀ k, MemLp (v k) 2 μ)
    (hv_s : Summable (fun k ↦ ∫ x, (v k x) ^ 2 ∂μ)) (hu_m : ∀ k, MemLp (u k) 2 μ)
    (hu_s : Summable (fun k ↦ ∫ x, (u k x) ^ 2 ∂μ)) :
    (∑' k : ℕ, ∫⁻ x, ‖v k x * u k x‖ₑ ∂μ) ≠ ∞ ∧
      (∀ᵐ x ∂μ, Summable (fun k : ℕ ↦ |v k x * u k x|)) ∧
      Integrable (fun x ↦ ∑' k : ℕ, v k x * u k x) μ ∧
      ∫ x, (∑' k : ℕ, v k x * u k x) ∂μ = ∑' k : ℕ, ∫ x, v k x * u k x ∂μ := by
  have hi_vu (k : ℕ) : Integrable (fun x ↦ v k x * u k x) μ := (hv_m k).integrable_mul (hu_m k)
  have hterm_le (k : ℕ) : ∫⁻ x, ‖v k x * u k x‖ₑ ∂μ ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * ((∫ x, (v k x) ^ 2 ∂μ) + ∫ x, (u k x) ^ 2 ∂μ)) := by
    refine (lintegral_mono
      (g := fun x ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ((v k x) ^ 2 + (u k x) ^ 2)))
      fun x ↦ ?_).trans_eq ?_
    · rw [Real.eNorm_eq_ofReal_abs]; refine ENNReal.ofReal_le_ofReal ?_; rw [abs_mul]
      nlinarith [sq_nonneg (|v k x| - |u k x|), sq_abs (v k x), sq_abs (u k x)]
    · have hint : Integrable (fun x ↦ (1 / 2 : ℝ) * ((v k x) ^ 2 + (u k x) ^ 2)) μ :=
        ((hv_m k).integrable_sq.add (hu_m k).integrable_sq).const_mul (1 / 2)
      rw [← ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun _ ↦ by positivity),
        integral_const_mul, integral_add (hv_m k).integrable_sq (hu_m k).integrable_sq]
  have htsum_ne_top : (∑' k : ℕ, ∫⁻ x, ‖v k x * u k x‖ₑ ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((tsum_le_tsum hterm_le).trans_eq
      (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (by norm_num) (add_nonneg
        (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)))
        ((hv_s.add hu_s).mul_left (1 / 2))).symm)
  have hlint_lt : ∫⁻ x, (∑' k : ℕ, ‖v k x * u k x‖ₑ) ∂μ < ⊤ := by
    rw [lintegral_tsum fun k ↦ (hi_vu k).aestronglyMeasurable.eNorm]
    exact lt_top_iff_ne_top.mpr htsum_ne_top
  have hae_sum_abs : ∀ᵐ x ∂μ, Summable (fun k : ℕ ↦ |v k x * u k x|) := by
    filter_upwards [ae_lt_top'
      (AEMeasurable.tsum fun k ↦ (hi_vu k).aestronglyMeasurable.eNorm) hlint_lt.ne] with x hx
    exact (summable_of_tsum_ofReal_ne_top (fun _ ↦ abs_nonneg _)
      (by simpa only [Real.eNorm_eq_ofReal_abs] using hx.ne)).1
  have hasm : AEStronglyMeasurable (fun x ↦ ∑' k : ℕ, v k x * u k x) μ :=
    aestronglyMeasurable_tsum_of_ae_summable (fun k ↦ (hi_vu k).aestronglyMeasurable)
      (hae_sum_abs.mono fun _ hx ↦ Summable.of_abs hx)
  have hfin : HasFiniteIntegral (fun x ↦ ∑' k : ℕ, v k x * u k x) μ := by
    refine lt_of_le_of_lt (lintegral_mono_ae (hae_sum_abs.mono fun x hx ↦ ?_)) hlint_lt
    rw [Real.eNorm_eq_ofReal_abs]
    refine (ENNReal.ofReal_le_ofReal (abs_tsum_le hx)).trans_eq ?_
    simp_rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hx
  exact ⟨htsum_ne_top, hae_sum_abs, ⟨hasm, hfin⟩,
    integral_tsum (fun k ↦ (hi_vu k).aestronglyMeasurable) htsum_ne_top⟩

private lemma summable_abs_steinWeight_terms {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F) :
    let v : ℕ → (ℕ → ℝ) → ℝ := fun k x ↦ rademacherGrad p k F x
    let w : ℕ → (ℕ → ℝ) → ℝ := fun k x ↦ -rademacherGrad p k (rademacherPseudoInvOU p F) x
    (∑' k : ℕ, ∫⁻ x, ‖v k x * w k x‖ₑ ∂(rademacherSeqLaw p)) ≠ ∞ ∧
      (∀ᵐ x ∂(rademacherSeqLaw p), Summable (fun k : ℕ ↦ |v k x * w k x|)) ∧
      Integrable (fun x ↦ ∑' k : ℕ, v k x * w k x) (rademacherSeqLaw p) ∧
      ∫ x, (∑' k : ℕ, v k x * w k x) ∂(rademacherSeqLaw p) =
        ∑' k : ℕ, ∫ x, v k x * w k x ∂(rademacherSeqLaw p) := by
  have hL := inRademacherSobolev_rademacherPseudoInvOU hp (sobolev_memLp hF)
  exact summable_abs_mul_of_l2 (fun k ↦ memLp_rademacherGrad hp k (sobolev_memLp hF))
    (sobolev_sum hF) (fun k ↦ (memLp_rademacherGrad hp k (sobolev_memLp hL)).neg)
    ((sobolev_sum hL).congr fun k ↦ integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      simp))

/-- Under `∀ k, p k ∈ (0, 1)` and `F ∈ 𝔻^{1,2}(rademacherSeqLaw p)`, the series defining
`rademacherSteinWeight p F` is almost everywhere absolutely summable. -/
theorem ae_summable_abs_rademacherSteinWeight {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F) :
    ∀ᵐ x ∂(rademacherSeqLaw p),
      Summable (fun k : ℕ ↦
        |rademacherGrad p k F x * (-rademacherGrad p k (rademacherPseudoInvOU p F) x)|) :=
  (summable_abs_steinWeight_terms hp hF).2.1

/-- Under `∀ k, p k ∈ (0, 1)` and `F ∈ 𝔻^{1,2}(rademacherSeqLaw p)`,
`rademacherSteinWeight p F` is `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_rademacherSteinWeight {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F) :
    AEStronglyMeasurable (rademacherSteinWeight p F) (rademacherSeqLaw p) := by
  rw [rademacherSteinWeight_def]
  exact (summable_abs_steinWeight_terms hp hF).2.2.1.aestronglyMeasurable

/-- Under `∀ k, p k ∈ (0, 1)` and `F ∈ 𝔻^{1,2}(rademacherSeqLaw p)`,
`rademacherSteinWeight p F` is integrable with respect to `rademacherSeqLaw p`. -/
theorem integrable_rademacherSteinWeight {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F) :
    Integrable (rademacherSteinWeight p F) (rademacherSeqLaw p) := by
  rw [rademacherSteinWeight_def]; exact (summable_abs_steinWeight_terms hp hF).2.2.1

/-- For centered `F ∈ 𝔻^{1,2}(rademacherSeqLaw p)` under `∀ k, p k ∈ (0, 1)`, the
expectation of `rademacherSteinWeight p F` equals `Var[F; rademacherSeqLaw p]`. -/
theorem integral_rademacherSteinWeight_of_integral_eq_zero {p : ℕ → ℝ}
    (hp : ∀ k, p k ∈ Set.Ioo 0 1) {F : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F)
    (hF0 : ∫ x, F x ∂(rademacherSeqLaw p) = 0) :
    ∫ x, rademacherSteinWeight p F x ∂(rademacherSeqLaw p) =
      Var[F; rademacherSeqLaw p] := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  rw [rademacherSteinWeight_def, (summable_abs_steinWeight_terms hp hF).2.2.2,
    ← integral_mul_eq_tsum_rademacherPseudoInvOU hp (sobolev_memLp hF) hF0 hF,
    variance_eq_sub (sobolev_memLp hF), hF0, zero_pow two_ne_zero, sub_zero]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    simp only [Pi.pow_apply, sq])

private lemma aestronglyMeasurable_steinIndicatorDeriv_comp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : α → ℝ} (hF : AEMeasurable F μ) (z : ℝ) :
    AEStronglyMeasurable (fun x ↦ steinIndicatorDeriv z (F x)) μ :=
  ((measurable_steinIndicatorDeriv z).comp_aemeasurable hF).aestronglyMeasurable

private lemma integrable_steinIndicatorDeriv_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F g : α → ℝ} (hF : AEMeasurable F μ) (hg : Integrable g μ) (z : ℝ) :
    Integrable (fun x ↦ steinIndicatorDeriv z (F x) * g x) μ :=
  hg.abs.mono' ((aestronglyMeasurable_steinIndicatorDeriv_comp hF z).mul hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_right (abs_steinIndicatorDeriv_le_one z (F x))
        (abs_nonneg _)).trans_eq (one_mul _))

private lemma enorm_steinIndicatorDeriv_mul_le (z w a : ℝ) :
    ‖steinIndicatorDeriv z w * a‖ₑ ≤ ‖a‖ₑ := by
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_mul]
  exact ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_right (abs_steinIndicatorDeriv_le_one z w) (abs_nonneg _)).trans_eq
      (one_mul _))

private lemma abs_mul_steinIndicatorSol_sub_le (z a b : ℝ) :
    |a * steinIndicatorSol z a - b * steinIndicatorSol z b| ≤
      (Real.sqrt (Real.pi / 2) + |z|) * |a - b| := by
  set C : ℝ := Real.sqrt (Real.pi / 2) + |z|
  let g : ℝ → ℝ := fun w ↦ w * steinIndicatorSol z w
  have hmul_le (w : ℝ) : steinIndicatorSol z w + w * steinIndicatorDeriv z w ≤ C := by
    rcases le_or_gt |w| |z| with hwz | hwz
    · have := mul_le_mul hwz (abs_steinIndicatorDeriv_le_one z w) (abs_nonneg _) (abs_nonneg _)
      linarith [steinIndicatorSol_le_sqrt_pi_div_two z w,
        le_abs_self (w * steinIndicatorDeriv z w), abs_mul w (steinIndicatorDeriv z w)]
    · have hc0 := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z
      have hc1 := (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z).le
      rcases lt_trichotomy w 0 with hw0 | rfl | hw0
      · have hwz' : w ≤ z := by rw [abs_of_neg hw0] at hwz; linarith [neg_abs_le z]
        rw [steinIndicatorSol_eq_one_sub_cdf_mul_millsRatio hwz', steinIndicatorDeriv_of_le hwz',
          show (1 - cdf (gaussianReal 0 1) z) * millsRatio (-w) +
            w * ((1 - cdf (gaussianReal 0 1) z) * (1 + w * millsRatio (-w))) =
            (1 - cdf (gaussianReal 0 1) z) *
              (millsRatio (-w) - (-w) * (1 - (-w) * millsRatio (-w))) by ring]
        have hsub := mul_pos (neg_pos.mpr hw0) (sub_pos.mpr (mul_millsRatio_lt_one (-w)))
        have hm : millsRatio (-w) ≤ Real.sqrt (Real.pi / 2) := by
          simpa [millsRatio_zero] using antitone_millsRatio (neg_nonneg.mpr hw0.le)
        nlinarith [abs_nonneg z, millsRatio_nonneg (-w)]
      · exfalso; simp at hwz; linarith [abs_nonneg z]
      · have hwz' : z < w := by rw [abs_of_pos hw0] at hwz; linarith [le_abs_self z]
        rw [steinIndicatorSol_eq_cdf_mul_millsRatio hwz'.le, steinIndicatorDeriv_of_gt hwz',
          show cdf (gaussianReal 0 1) z * millsRatio w +
            w * (cdf (gaussianReal 0 1) z * (w * millsRatio w - 1)) =
            cdf (gaussianReal 0 1) z * (millsRatio w - w * (1 - w * millsRatio w)) by ring]
        have hsub := mul_pos hw0 (sub_pos.mpr (mul_millsRatio_lt_one w))
        have hm : millsRatio w ≤ Real.sqrt (Real.pi / 2) := by
          simpa [millsRatio_zero] using antitone_millsRatio hw0.le
        nlinarith [abs_nonneg z, millsRatio_nonneg w]
  have hpiece (u v : ℝ) (huv : u ≤ v) (hnoz : ∀ t ∈ Ioo u v, t ≠ z) : g v - g u ≤ C * (v - u) :=
    (convex_Icc u v).image_sub_le_mul_sub_of_deriv_le
      (show Continuous g from continuous_id.mul (continuous_steinIndicatorSol z)).continuousOn
      (fun t ht ↦ (hasDerivAt_mul_steinIndicatorSol_of_ne
        (hnoz t (by rwa [interior_Icc] at ht))).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        change deriv (fun w ↦ w * steinIndicatorSol z w) t ≤ C
        rw [(hasDerivAt_mul_steinIndicatorSol_of_ne (hnoz t (by rwa [interior_Icc] at ht))).deriv]
        exact hmul_le t)
      u (left_mem_Icc.mpr huv) v (right_mem_Icc.mpr huv) huv
  have hseg (u v : ℝ) (huv : u ≤ v) : |g v - g u| ≤ C * (v - u) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (monotone_mul_steinIndicatorSol z huv))]
    rcases le_or_gt v z with hvz | hzv
    · exact hpiece u v huv fun t ht ↦ (ht.2.trans_le hvz).ne
    · rcases le_or_gt z u with hzu | huz
      · exact hpiece u v huv fun t ht ↦ (hzu.trans_lt ht.1).ne'
      · linarith [hpiece z v hzv.le fun t ht ↦ ht.1.ne', hpiece u z huz.le fun t ht ↦ ht.2.ne]
  change |g a - g b| ≤ C * |a - b|
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm (g a) (g b), abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hseg a b hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hseg b a hba

private lemma inRademacherSobolev_steinIndicatorSol {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F) (z : ℝ) :
    InRademacherSobolev p (fun x ↦ steinIndicatorSol z (F x)) := by
  refine hF.comp_lipschitz hp (L := 1) zero_le_one fun a b ↦ ?_
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (f := steinIndicatorDeriv z)
    (a := b) (b := a) (C := 1) fun t _ ↦ by
      rw [Real.norm_eq_abs]; exact abs_steinIndicatorDeriv_le_one z t
  rwa [intervalIntegral_steinIndicatorDeriv, Real.norm_eq_abs] at hb

private lemma inRademacherSobolev_mul_steinIndicatorSol {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F) (z : ℝ) :
    InRademacherSobolev p (fun x ↦ F x * steinIndicatorSol z (F x)) :=
  hF.comp_lipschitz hp (L := Real.sqrt (Real.pi / 2) + |z|) (by positivity)
    (abs_mul_steinIndicatorSol_sub_le z)

private lemma ramp_lipschitz (z : ℝ) (n : ℕ) (a b : ℝ) :
    |max (0 : ℝ) (min 1 (((n : ℝ) + 1) * (a - z))) -
        max (0 : ℝ) (min 1 (((n : ℝ) + 1) * (b - z)))| ≤ ((n : ℝ) + 1) * |a - b| := by
  let f : ℝ → ℝ := fun w ↦ ((n : ℝ) + 1) * (w - z)
  have hmax : |max (0 : ℝ) (min 1 (f a)) - max (0 : ℝ) (min 1 (f b))| ≤
      |min 1 (f a) - min 1 (f b)| := by
    rw [max_comm 0 (min 1 (f a)), max_comm 0 (min 1 (f b))]; exact abs_max_sub_max_le_abs _ _ 0
  have hmin : |min 1 (f a) - min 1 (f b)| ≤ |f a - f b| := by
    rw [abs_le]; constructor <;> cases le_total 1 (f a) <;> cases le_total 1 (f b) <;>
      simp_all <;> linarith [le_abs_self (f a - f b), neg_le_abs (f a - f b)]
  refine hmax.trans (hmin.trans_eq ?_); dsimp only [f]
  rw [show ((n : ℝ) + 1) * (a - z) - ((n : ℝ) + 1) * (b - z) = ((n : ℝ) + 1) * (a - b) by ring,
    abs_mul, abs_of_pos (by positivity)]

private lemma eventually_ramp_eq_indicator_Ioi (z w : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      max (0 : ℝ) (min 1 (((n : ℝ) + 1) * (w - z))) = (Ioi z).indicator (1 : ℝ → ℝ) w := by
  rcases le_or_gt w z with hw | hw
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    have hnp : ((n : ℝ) + 1) * (w - z) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hw)
    rw [indicator_of_notMem (by simp [hw]), min_eq_right (hnp.trans zero_le_one), max_eq_left hnp]
  · have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (w - z)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const (sub_pos.mpr hw)
    filter_upwards [ht.eventually_ge_atTop 1] with n hn
    rw [indicator_of_mem (Set.mem_Ioi.mpr hw), Pi.one_apply, min_eq_left hn,
      max_eq_right zero_le_one]

private lemma rademacherGrad_comp_monotone_mul_nonneg {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {ψ : ℝ → ℝ} (hψ : Monotone ψ) (F : (ℕ → ℝ) → ℝ) (W : ℕ → (ℕ → ℝ) → ℝ) (k : ℕ)
    (x : ℕ → ℝ) :
    0 ≤ rademacherGrad p k (fun y ↦ ψ (F y)) x *
      ((Real.sqrt (p k * (1 - p k)))⁻¹ * rademacherGrad p k F x * |W k x|) := by
  have hc : 0 < Real.sqrt (p k * (1 - p k)) :=
    Real.sqrt_pos.mpr (mul_pos (hp k).1 (sub_pos.mpr (hp k).2))
  simp only [rademacherGrad_apply, rademacherFlipPos_apply, rademacherFlipNeg_apply]
  have hmono : 0 ≤ (ψ (F (Function.update x k 1)) - ψ (F (Function.update x k (-1)))) *
      (F (Function.update x k 1) - F (Function.update x k (-1))) := by
    rcases le_total (F (Function.update x k (-1))) (F (Function.update x k 1)) with h | h
    · exact mul_nonneg (sub_nonneg.mpr (hψ h)) (sub_nonneg.mpr h)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hψ h)) (sub_nonpos.mpr h)
  calc 0 ≤ Real.sqrt (p k * (1 - p k)) *
        ((ψ (F (Function.update x k 1)) - ψ (F (Function.update x k (-1)))) *
          (F (Function.update x k 1) - F (Function.update x k (-1)))) * |W k x| :=
        mul_nonneg (mul_nonneg hc.le hmono) (abs_nonneg _)
    _ = _ := by field_simp [hc.ne']

private lemma rademacherSteinRemainder_pt_le {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    (F : (ℕ → ℝ) → ℝ) (W : ℕ → (ℕ → ℝ) → ℝ) (z : ℝ) (k : ℕ) {x : ℕ → ℝ}
    (hxk : x k = 1 ∨ x k = -1) :
    |(steinIndicatorDeriv z (F x) * rademacherGrad p k F x -
        rademacherGrad p k (fun y ↦ steinIndicatorSol z (F y)) x) * (-W k x)| ≤
      rademacherGrad p k (fun y ↦ steinUpperFactor z (F y)) x *
        ((Real.sqrt (p k * (1 - p k)))⁻¹ * rademacherGrad p k F x * |W k x|) := by
  have hc : 0 < Real.sqrt (p k * (1 - p k)) :=
    Real.sqrt_pos.mpr (mul_pos (hp k).1 (sub_pos.mpr (hp k).2))
  set F1 := rademacherFlipPos k F x
  set F0 := rademacherFlipNeg k F x
  have hrem : |steinIndicatorDeriv z (F x) * (F1 - F0) -
      (steinIndicatorSol z F1 - steinIndicatorSol z F0)| ≤
      (steinUpperFactor z F1 - steinUpperFactor z F0) * (F1 - F0) := by
    rcases hxk with h1 | hm1
    · have hFx : F x = F1 := by
        simpa [F1, rademacherFlipPos_apply] using congrArg F
          (show x = Function.update x k 1 by ext i; by_cases hi : i = k <;> simp [hi, h1])
      rw [hFx, show |steinIndicatorDeriv z F1 * (F1 - F0) -
          (steinIndicatorSol z F1 - steinIndicatorSol z F0)| =
          |steinIndicatorSol z F0 - steinIndicatorSol z F1 -
            steinIndicatorDeriv z F1 * (F0 - F1)| by congr 1; ring]
      exact (abs_steinIndicatorSol_sub_steinIndicatorDeriv_mul_le z F0 F1).trans_eq (by ring)
    · have hFx : F x = F0 := by
        simpa [F0, rademacherFlipNeg_apply] using congrArg F
          (show x = Function.update x k (-1) by ext i; by_cases hi : i = k <;> simp [hi, hm1])
      rw [hFx, ← abs_neg, show -(steinIndicatorDeriv z F0 * (F1 - F0) -
          (steinIndicatorSol z F1 - steinIndicatorSol z F0)) =
          steinIndicatorSol z F1 - steinIndicatorSol z F0 -
            steinIndicatorDeriv z F0 * (F1 - F0) by ring]
      exact abs_steinIndicatorSol_sub_steinIndicatorDeriv_mul_le z F1 F0
  have hL : |(steinIndicatorDeriv z (F x) * rademacherGrad p k F x -
      rademacherGrad p k (fun y ↦ steinIndicatorSol z (F y)) x) * (-W k x)| =
      Real.sqrt (p k * (1 - p k)) * |steinIndicatorDeriv z (F x) * (F1 - F0) -
        (steinIndicatorSol z F1 - steinIndicatorSol z F0)| * |W k x| := by
    have hgF : rademacherGrad p k F x = Real.sqrt (p k * (1 - p k)) * (F1 - F0) := by
      simp only [rademacherGrad_apply, F1, F0]
    have hgf : rademacherGrad p k (fun y ↦ steinIndicatorSol z (F y)) x =
        Real.sqrt (p k * (1 - p k)) * (steinIndicatorSol z F1 - steinIndicatorSol z F0) := by
      simp only [rademacherGrad_apply, rademacherFlipPos_apply, rademacherFlipNeg_apply, F1, F0]
    rw [hgF, hgf, show (steinIndicatorDeriv z (F x) * (Real.sqrt (p k * (1 - p k)) * (F1 - F0)) -
          Real.sqrt (p k * (1 - p k)) * (steinIndicatorSol z F1 - steinIndicatorSol z F0)) *
            (-W k x) =
        (Real.sqrt (p k * (1 - p k)) * (steinIndicatorDeriv z (F x) * (F1 - F0) -
          (steinIndicatorSol z F1 - steinIndicatorSol z F0))) * (-W k x) by ring,
      abs_mul, abs_mul, abs_neg, abs_of_nonneg hc.le]
  have hR : rademacherGrad p k (fun y ↦ steinUpperFactor z (F y)) x *
      ((Real.sqrt (p k * (1 - p k)))⁻¹ * rademacherGrad p k F x * |W k x|) =
      Real.sqrt (p k * (1 - p k)) *
        ((steinUpperFactor z F1 - steinUpperFactor z F0) * (F1 - F0)) * |W k x| := by
    simp only [rademacherGrad_apply, rademacherFlipPos_apply, rademacherFlipNeg_apply, F1, F0]
    field_simp [hc.ne']
  rw [hL, hR]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrem hc.le) (abs_nonneg _)

private lemma integrable_steinUpperFactor_mul {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F K : (ℕ → ℝ) → ℝ} (hFm : AEMeasurable F (rademacherSeqLaw p))
    (hK : MemLp K 2 (rademacherSeqLaw p)) (z : ℝ) :
    Integrable (fun x ↦ steinUpperFactor z (F x) * K x) (rademacherSeqLaw p) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  refine ((hK.integrable one_le_two).abs.const_mul 2).mono'
    (((measurable_steinUpperFactor z).comp_aemeasurable hFm).aestronglyMeasurable.mul
      hK.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_steinUpperFactor_le_two z (F x)) (abs_nonneg _))

private lemma integral_abs_steinRemainder_le {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F K : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F)
    (hdiv : HasRademacherDiv p
      (fun k x ↦ (Real.sqrt (p k * (1 - p k)))⁻¹ * rademacherGrad p k F x *
        |rademacherGrad p k (rademacherPseudoInvOU p F) x|) K) (z : ℝ) :
    ∑' k : ℕ, ∫ x,
        |(steinIndicatorDeriv z (F x) * rademacherGrad p k F x -
            rademacherGrad p k (fun y ↦ steinIndicatorSol z (F y)) x) *
          (-rademacherGrad p k (rademacherPseudoInvOU p F) x)| ∂(rademacherSeqLaw p) ≤
      ∫ x, steinUpperFactor z (F x) * K x ∂(rademacherSeqLaw p) := by
  let μ := rademacherSeqLaw p
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  let W : ℕ → (ℕ → ℝ) → ℝ := fun k x ↦ rademacherGrad p k (rademacherPseudoInvOU p F) x
  let u : ℕ → (ℕ → ℝ) → ℝ := fun k x ↦
    (Real.sqrt (p k * (1 - p k)))⁻¹ * rademacherGrad p k F x * |W k x|
  let R : ℕ → (ℕ → ℝ) → ℝ := fun k x ↦
    |(steinIndicatorDeriv z (F x) * rademacherGrad p k F x -
        rademacherGrad p k (fun y ↦ steinIndicatorSol z (F y)) x) * (-W k x)|
  let G1 : (ℕ → ℝ) → ℝ := fun x ↦ F x * steinIndicatorSol z (F x)
  let G2 : (ℕ → ℝ) → ℝ := fun x ↦ (Ioi z).indicator (1 : ℝ → ℝ) (F x)
  let A : ℕ → (ℕ → ℝ) → ℝ := fun k x ↦ rademacherGrad p k G1 x * u k x
  let B : ℕ → (ℕ → ℝ) → ℝ := fun k x ↦ rademacherGrad p k G2 x * u k x
  have hF_m := sobolev_memLp hF
  have hF_ae : AEMeasurable F μ := hF_m.aestronglyMeasurable.aemeasurable
  have hL_m := sobolev_memLp (inRademacherSobolev_rademacherPseudoInvOU hp hF_m)
  have hGz_m := sobolev_memLp (inRademacherSobolev_steinIndicatorSol hp hF z)
  have hG1 := inRademacherSobolev_mul_steinIndicatorSol hp hF z
  have hG1_m := sobolev_memLp hG1
  have hR_int (k : ℕ) : Integrable (R k) μ := by
    have h1 : Integrable (fun x ↦ steinIndicatorDeriv z (F x) *
        (rademacherGrad p k F x * (-W k x))) μ :=
      (integrable_steinIndicatorDeriv_mul hF_ae
        ((memLp_rademacherGrad hp k hF_m).integrable_mul
          (memLp_rademacherGrad hp k hL_m).neg) z).congr
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have h2 : Integrable (fun x ↦ rademacherGrad p k (fun y ↦ steinIndicatorSol z (F y)) x *
        (-W k x)) μ :=
      ((memLp_rademacherGrad hp k hGz_m).integrable_mul
        (memLp_rademacherGrad hp k hL_m).neg).congr
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact (h1.sub h2).abs.congr (Filter.Eventually.of_forall fun x ↦ by
      simp only [R, Pi.sub_apply]; congr 1; ring)
  have hA_sum := summable_abs_mul_of_l2 (fun k ↦ memLp_rademacherGrad hp k hG1_m) (sobolev_sum hG1)
    (div_memLp_u hdiv) (div_sum_u hdiv)
  have hA_int_eq : ∑' k : ℕ, ∫ x, A k x ∂μ = ∫ x, G1 x * K x ∂μ := by
    rw [← hA_sum.2.2.2]; exact div_eq hdiv hG1
  have hB_nonneg (k : ℕ) (x : ℕ → ℝ) : 0 ≤ B k x :=
    rademacherGrad_comp_monotone_mul_nonneg hp (fun a b hab ↦ by
      by_cases ha : z < a
      · simp [Set.mem_Ioi.mpr ha, Set.mem_Ioi.mpr (ha.trans_le hab)]
      · by_cases hb : z < b <;> simp [ha, hb]) F W k x
  have hR_le_ae (k : ℕ) : R k ≤ᵐ[μ] fun x ↦ A k x + B k x := by
    filter_upwards [ae_coord_eq_one_or_neg_one_rademacherSeqMeasure hpIcc k] with x hxk
    refine (rademacherSteinRemainder_pt_le hp F W z k hxk).trans_eq ?_
    change rademacherGrad p k (fun y ↦ steinUpperFactor z (F y)) x * u k x = A k x + B k x
    simp only [A, B, G1, G2, rademacherGrad_apply, rademacherFlipPos_apply,
      rademacherFlipNeg_apply, steinUpperFactor_apply]
    ring
  let φ : ℕ → ℝ → ℝ := fun n w ↦ max (0 : ℝ) (min 1 (((n : ℝ) + 1) * (w - z)))
  let Bn : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun n k x ↦ rademacherGrad p k (fun y ↦ φ n (F y)) x * u k x
  have hφ_sob (n : ℕ) : InRademacherSobolev p (fun y ↦ φ n (F y)) :=
    hF.comp_lipschitz hp (L := (n : ℝ) + 1) (by positivity) (ramp_lipschitz z n)
  have hBn_sum (n : ℕ) := summable_abs_mul_of_l2
    (fun k ↦ memLp_rademacherGrad hp k (sobolev_memLp (hφ_sob n)))
    (sobolev_sum (hφ_sob n)) (div_memLp_u hdiv) (div_sum_u hdiv)
  have hBn_nonneg (n k : ℕ) (x : ℕ → ℝ) : 0 ≤ Bn n k x :=
    rademacherGrad_comp_monotone_mul_nonneg hp (fun _ _ hab ↦ max_le_max_left 0
      (min_le_min_left 1 (mul_le_mul_of_nonneg_left (sub_le_sub_right hab z) (by positivity))))
      F W k x
  have hK_int : Integrable K μ := (div_memLp_K hdiv).integrable one_le_two
  have hdct : Tendsto (fun n ↦ ∫ x, φ n (F x) * K x ∂μ) atTop (nhds (∫ x, G2 x * K x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |K x|)
      (fun n ↦ ((sobolev_memLp (hφ_sob n)).aestronglyMeasurable.aemeasurable.mul
        hK_int.aemeasurable).aestronglyMeasurable) hK_int.abs
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_left _ _)]
        exact (mul_le_mul_of_nonneg_right (max_le zero_le_one (min_le_left _ _))
          (abs_nonneg _)).trans_eq (one_mul _))
      (Filter.Eventually.of_forall fun x ↦ ?_)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eventually_ramp_eq_indicator_Ioi z (F x))
    exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by
      dsimp only [G2, φ]; rw [hN n hn]
  have hG2_ae : AEMeasurable G2 μ :=
    ((measurable_const (a := (1 : ℝ))).indicator measurableSet_Ioi).comp_aemeasurable hF_ae
  have hB_ae (k : ℕ) : AEMeasurable (B k) μ :=
    (aemeasurable_rademacherGrad hp hG2_ae k).mul
      (div_memLp_u hdiv k).aestronglyMeasurable.aemeasurable
  have hl_fatou : (∑' k : ℕ, ∫⁻ x, ENNReal.ofReal (B k x) ∂μ) ≤
      ENNReal.ofReal (∫ x, G2 x * K x ∂μ) := by
    have hstep (k : ℕ) : ∫⁻ x, ENNReal.ofReal (B k x) ∂μ ≤
        liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (Bn n k x) ∂μ) atTop := by
      have hlim (x : ℕ → ℝ) : ENNReal.ofReal (B k x) =
          liminf (fun n ↦ ENNReal.ofReal (Bn n k x)) atTop := by
        have hev : ∀ᶠ n in atTop, ENNReal.ofReal (Bn n k x) = ENNReal.ofReal (B k x) := by
          filter_upwards [eventually_ramp_eq_indicator_Ioi z (rademacherFlipPos k F x),
            eventually_ramp_eq_indicator_Ioi z (rademacherFlipNeg k F x)] with n hn1 hn2
          simp only [Bn, B, G2, φ, rademacherGrad_apply, rademacherFlipPos_apply,
            rademacherFlipNeg_apply] at hn1 hn2 ⊢; rw [hn1, hn2]
        exact ((Filter.liminf_congr hev).trans (liminf_const _)).symm
      simp_rw [hlim]
      exact lintegral_liminf_le' fun n ↦ ((memLp_rademacherGrad hp k
        (sobolev_memLp (hφ_sob n))).aestronglyMeasurable.aemeasurable.mul
        (div_memLp_u hdiv k).aestronglyMeasurable.aemeasurable).ennreal_ofReal
    have hBn_lint_sum (n : ℕ) : (∑' k : ℕ, ∫⁻ x, ENNReal.ofReal (Bn n k x) ∂μ) =
        ENNReal.ofReal (∫ x, φ n (F x) * K x ∂μ) := by
      have hterm (k : ℕ) :
          ∫⁻ x, ENNReal.ofReal (Bn n k x) ∂μ = ENNReal.ofReal (∫ x, Bn n k x ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal ((memLp_rademacherGrad hp k
          (sobolev_memLp (hφ_sob n))).integrable_mul (div_memLp_u hdiv k))
          (Filter.Eventually.of_forall (hBn_nonneg n k))).symm
      have hsum_int := (summable_integral_of_tsum_enorm_ne_top (fun k ↦ (memLp_rademacherGrad hp k
        (sobolev_memLp (hφ_sob n))).integrable_mul (div_memLp_u hdiv k)) (hBn_sum n).1).2
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg (hBn_nonneg n k)) hsum_int,
        ← (hBn_sum n).2.2.2, div_eq hdiv (hφ_sob n)]
    have hcount : ∑' k : ℕ, liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (Bn n k x) ∂μ) atTop ≤
        liminf (fun n ↦ ∑' k : ℕ, ∫⁻ x, ENNReal.ofReal (Bn n k x) ∂μ) atTop := by
      simp_rw [← lintegral_count]; exact lintegral_liminf_le fun _ ↦ measurable_from_top
    refine (tsum_le_tsum hstep).trans (hcount.trans_eq ?_)
    simp_rw [hBn_lint_sum]; exact ((ENNReal.continuous_ofReal.tendsto _).comp hdct).liminf_eq
  have hB_int (k : ℕ) : Integrable (B k) μ :=
    ⟨(hB_ae k).aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hB_nonneg k x)])
      ((le_tsum (fun k ↦ ∫⁻ x, ENNReal.ofReal (B k x) ∂μ) k).trans_lt
        (hl_fatou.trans_lt ENNReal.ofReal_lt_top))⟩
  have hB_sum_pair : Summable (fun k : ℕ ↦ ∫ x, B k x ∂μ) ∧
      ∑' k : ℕ, ∫ x, B k x ∂μ ≤ ∫ x, G2 x * K x ∂μ := by
    have heq (k : ℕ) : ENNReal.ofReal (∫ x, B k x ∂μ) = ∫⁻ x, ENNReal.ofReal (B k x) ∂μ :=
      ofReal_integral_eq_lintegral_ofReal (hB_int k) (Filter.Eventually.of_forall (hB_nonneg k))
    have hne : (∑' k : ℕ, ENNReal.ofReal (∫ x, B k x ∂μ)) ≠ ∞ := by
      simp_rw [heq]; exact (hl_fatou.trans_lt ENNReal.ofReal_lt_top).ne
    have hs := summable_of_tsum_ofReal_ne_top (fun k ↦ integral_nonneg (hB_nonneg k)) hne
    have hnn : 0 ≤ ∫ x, G2 x * K x ∂μ := ge_of_tendsto' hdct fun n ↦ by
      rw [← div_eq hdiv (hφ_sob n), (hBn_sum n).2.2.2]
      exact tsum_nonneg fun k ↦ integral_nonneg (hBn_nonneg n k)
    exact ⟨hs.1, hs.2 ▸ ENNReal.toReal_le_of_le_ofReal hnn (by simpa only [heq] using hl_fatou)⟩
  have hA_int_sum := (summable_integral_of_tsum_enorm_ne_top
    (fun k ↦ (memLp_rademacherGrad hp k hG1_m).integrable_mul (div_memLp_u hdiv k)) hA_sum.1).2
  have hmono_k (k : ℕ) : ∫ x, R k x ∂μ ≤ ∫ x, A k x ∂μ + ∫ x, B k x ∂μ :=
    (integral_mono_ae (hR_int k)
      (((memLp_rademacherGrad hp k hG1_m).integrable_mul (div_memLp_u hdiv k)).add (hB_int k))
      (hR_le_ae k)).trans_eq (integral_add
        ((memLp_rademacherGrad hp k hG1_m).integrable_mul (div_memLp_u hdiv k)) (hB_int k))
  have hR_sum : Summable (fun k : ℕ ↦ ∫ x, R k x ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hmono_k
      (hA_int_sum.add hB_sum_pair.1)
  have hG2_int : Integrable (fun x ↦ G2 x * K x) μ :=
    hK_int.abs.mono' (hG2_ae.mul hK_int.aemeasurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]; by_cases hx : z < F x <;> simp [G2, Set.mem_Ioi, hx])
  have hG1K_int : Integrable (fun x ↦ G1 x * K x) μ :=
    (hG1_m.integrable_mul (div_memLp_K hdiv)).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  calc ∑' k : ℕ, ∫ x, R k x ∂μ
      ≤ (∑' k : ℕ, ∫ x, A k x ∂μ) + ∑' k : ℕ, ∫ x, B k x ∂μ :=
        (hR_sum.tsum_le_tsum hmono_k (hA_int_sum.add hB_sum_pair.1)).trans_eq
          (hA_int_sum.tsum_add hB_sum_pair.1)
    _ ≤ (∫ x, G1 x * K x ∂μ) + ∫ x, G2 x * K x ∂μ := add_le_add hA_int_eq.le hB_sum_pair.2
    _ = ∫ x, steinUpperFactor z (F x) * K x ∂μ := by
        rw [← integral_add hG1K_int hG2_int]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          simp only [G1, G2, steinUpperFactor_apply]; ring)

/-- **Exact Rademacher Malliavin–Stein Decomposition**:
for every centered `F ∈ 𝔻^{1,2}(rademacherSeqLaw p)` under `∀ k, p k ∈ (0, 1)` and any
adjoint divergence `K` of `k x ↦ (√(p_k (1 - p_k)))⁻¹ D_k F(x) |D_k L⁻¹ F(x)|`, the normal
Kolmogorov discrepancy at any threshold `z : ℝ` is bounded in terms of `1 - W_p(F)` and both
the upper-tail factor `steinUpperFactor z ∘ F` and its zero-mean-shifted lower-tail counterpart. -/
theorem abs_measureReal_le_sub_cdf_le_rademacher_stein_decomp {p : ℕ → ℝ}
    (hp : ∀ k, p k ∈ Set.Ioo 0 1) {F K : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F)
    (hF0 : ∫ x, F x ∂(rademacherSeqLaw p) = 0)
    (hdiv : HasRademacherDiv p
      (fun k x ↦ (Real.sqrt (p k * (1 - p k)))⁻¹ * rademacherGrad p k F x *
        |rademacherGrad p k (rademacherPseudoInvOU p F) x|) K) (z : ℝ) :
    |(rademacherSeqLaw p).real {x | F x ≤ z} - cdf (gaussianReal 0 1) z| ≤
        (∫ x, |steinIndicatorDeriv z (F x) * (1 - rademacherSteinWeight p F x)|
          ∂(rademacherSeqLaw p)) +
          ∫ x, steinUpperFactor z (F x) * K x ∂(rademacherSeqLaw p) ∧
      |(rademacherSeqLaw p).real {x | F x ≤ z} - cdf (gaussianReal 0 1) z| ≤
        (∫ x, |steinIndicatorDeriv z (F x) * (1 - rademacherSteinWeight p F x)|
          ∂(rademacherSeqLaw p)) +
          ∫ x, (F x * steinIndicatorSol z (F x) -
            (Set.Iic z).indicator (1 : ℝ → ℝ) (F x)) * K x ∂(rademacherSeqLaw p) := by
  let μ := rademacherSeqLaw p
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have hF_m := sobolev_memLp hF
  have hF_ae : AEMeasurable F μ := hF_m.aestronglyMeasurable.aemeasurable
  have hGz := inRademacherSobolev_steinIndicatorSol hp hF z
  have hGz_m := sobolev_memLp hGz
  have hFf_eq : ∫ x, F x * steinIndicatorSol z (F x) ∂μ =
      ∑' k : ℕ, ∫ x, rademacherGrad p k (fun y ↦ steinIndicatorSol z (F y)) x *
        (-rademacherGrad p k (rademacherPseudoInvOU p F) x) ∂μ := by
    rw [show (fun x ↦ F x * steinIndicatorSol z (F x)) =
        fun x ↦ steinIndicatorSol z (F x) * F x from funext fun _ ↦ mul_comm _ _]
    exact integral_mul_eq_tsum_rademacherPseudoInvOU hp hF_m hF0 hGz
  have hL_m := sobolev_memLp (inRademacherSobolev_rademacherPseudoInvOU hp hF_m)
  have hd_int : Integrable (fun x ↦ steinIndicatorDeriv z (F x)) μ :=
    Integrable.of_bound (aestronglyMeasurable_steinIndicatorDeriv_comp hF_ae z) 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_steinIndicatorDeriv_le_one z (F x))
  have hdw_int := integrable_steinIndicatorDeriv_mul hF_ae
    (integrable_rademacherSteinWeight hp hF) z
  let f : ℕ → (ℕ → ℝ) → ℝ := fun k x ↦
    rademacherGrad p k F x * (-rademacherGrad p k (rademacherPseudoInvOU p F) x)
  have hf_sum := summable_abs_steinWeight_terms hp hF
  have hi1 (k : ℕ) : Integrable (fun x ↦ steinIndicatorDeriv z (F x) * f k x) μ :=
    integrable_steinIndicatorDeriv_mul hF_ae
      ((memLp_rademacherGrad hp k hF_m).integrable_mul (memLp_rademacherGrad hp k hL_m).neg) z
  have hdw_enorm : (∑' k : ℕ, ∫⁻ x, ‖steinIndicatorDeriv z (F x) * f k x‖ₑ ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top hf_sum.1 (tsum_le_tsum fun k ↦ lintegral_mono fun x ↦
      enorm_steinIndicatorDeriv_mul_le z (F x) (f k x))
  have hdw_tsum : ∫ x, steinIndicatorDeriv z (F x) * rademacherSteinWeight p F x ∂μ =
      ∑' k : ℕ, ∫ x, steinIndicatorDeriv z (F x) * f k x ∂μ := by
    have hae : (fun x ↦ steinIndicatorDeriv z (F x) * rademacherSteinWeight p F x) =ᵐ[μ]
        fun x ↦ ∑' k : ℕ, steinIndicatorDeriv z (F x) * f k x := by
      filter_upwards [hf_sum.2.1] with x hx
      rw [rademacherSteinWeight_apply]
      exact ((Summable.of_abs hx).tsum_mul_left (steinIndicatorDeriv z (F x))).symm
    rw [integral_congr_ae hae]
    exact integral_tsum (fun k ↦ (hi1 k).aestronglyMeasurable) hdw_enorm
  have hsub_1w : ∫ x, steinIndicatorDeriv z (F x) * (1 - rademacherSteinWeight p F x) ∂μ =
      (∫ x, steinIndicatorDeriv z (F x) ∂μ) -
        ∑' k : ℕ, ∫ x, steinIndicatorDeriv z (F x) * f k x ∂μ := by
    rw [← hdw_tsum, ← integral_sub hd_int hdw_int]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  have hi2 (k : ℕ) : Integrable (fun x ↦ rademacherGrad p k (fun y ↦ steinIndicatorSol z (F y)) x *
      (-rademacherGrad p k (rademacherPseudoInvOU p F) x)) μ :=
    (memLp_rademacherGrad hp k hGz_m).integrable_mul (memLp_rademacherGrad hp k hL_m).neg
  have hg1_sum := (summable_integral_of_tsum_enorm_ne_top hi1 hdw_enorm).2
  have hg2_sum := summable_integral_rademacherGrad_mul_neg_rademacherPseudoInvOU hp hF_m hGz
  let r : ℕ → ℝ := fun k ↦ ∫ x,
    (steinIndicatorDeriv z (F x) * rademacherGrad p k F x -
      rademacherGrad p k (fun y ↦ steinIndicatorSol z (F y)) x) *
      (-rademacherGrad p k (rademacherPseudoInvOU p F) x) ∂μ
  let rabs : ℕ → ℝ := fun k ↦ ∫ x,
    |(steinIndicatorDeriv z (F x) * rademacherGrad p k F x -
      rademacherGrad p k (fun y ↦ steinIndicatorSol z (F y)) x) *
      (-rademacherGrad p k (rademacherPseudoInvOU p F) x)| ∂μ
  have hid : μ.real {x | F x ≤ z} - cdf (gaussianReal 0 1) z =
      (∫ x, steinIndicatorDeriv z (F x) * (1 - rademacherSteinWeight p F x) ∂μ) +
        ∑' k : ℕ, r k := by
    have hdiff : (∑' k : ℕ, ∫ x, steinIndicatorDeriv z (F x) * f k x ∂μ) -
        (∑' k : ℕ, ∫ x, rademacherGrad p k (fun y ↦ steinIndicatorSol z (F y)) x *
          (-rademacherGrad p k (rademacherPseudoInvOU p F) x) ∂μ) = ∑' k : ℕ, r k := by
      rw [← hg1_sum.tsum_sub hg2_sum]; refine tsum_congr fun k ↦ ?_
      rw [← integral_sub (hi1 k) (hi2 k)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only [f, r]; ring)
    rw [integral_steinIndicatorDeriv_sub_mul_steinIndicatorSol (P := μ) hF_ae z, hFf_eq,
      hsub_1w, ← hdiff]; ring
  have hgz_sum := summable_abs_mul_of_l2 (fun k ↦ memLp_rademacherGrad hp k hGz_m) (sobolev_sum hGz)
    (fun k ↦ (memLp_rademacherGrad hp k hL_m).neg)
    ((sobolev_sum (inRademacherSobolev_rademacherPseudoInvOU hp hF_m)).congr fun k ↦
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp))
  have hrabs_sum : Summable rabs := by
    have hs1 := (summable_integral_of_tsum_enorm_ne_top
      (fun k ↦ (memLp_rademacherGrad hp k hF_m).integrable_mul
        (memLp_rademacherGrad hp k hL_m).neg) hf_sum.1).1
    have hs2 := (summable_integral_of_tsum_enorm_ne_top hi2 hgz_sum.1).1
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
      (hs1.add hs2)
    have hrk_int : Integrable (fun x ↦ |(steinIndicatorDeriv z (F x) * rademacherGrad p k F x -
        rademacherGrad p k (fun y ↦ steinIndicatorSol z (F y)) x) *
        (-rademacherGrad p k (rademacherPseudoInvOU p F) x)|) μ :=
      ((hi1 k).sub (hi2 k)).abs.congr (Filter.Eventually.of_forall fun x ↦ by
        simp only [f, Pi.sub_apply]; rw [sub_mul, mul_assoc])
    have hpt (x : ℕ → ℝ) : |(steinIndicatorDeriv z (F x) * rademacherGrad p k F x -
        rademacherGrad p k (fun y ↦ steinIndicatorSol z (F y)) x) *
        (-rademacherGrad p k (rademacherPseudoInvOU p F) x)| ≤
        ‖f k x‖ + ‖rademacherGrad p k (fun y ↦ steinIndicatorSol z (F y)) x *
          (-rademacherGrad p k (rademacherPseudoInvOU p F) x)‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_mul, mul_assoc]
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      rw [show rademacherGrad p k F x * (-rademacherGrad p k (rademacherPseudoInvOU p F) x) =
          f k x from rfl, abs_mul]
      exact (mul_le_mul_of_nonneg_right (abs_steinIndicatorDeriv_le_one z (F x))
        (abs_nonneg _)).trans_eq (one_mul _)
    exact (integral_mono hrk_int
      (((memLp_rademacherGrad hp k hF_m).integrable_mul
        (memLp_rademacherGrad hp k hL_m).neg).norm.add (hi2 k).norm) hpt).trans_eq
      (integral_add ((memLp_rademacherGrad hp k hF_m).integrable_mul
        (memLp_rademacherGrad hp k hL_m).neg).norm (hi2 k).norm)
  have hr_sum : Summable r := Summable.of_norm_bounded hrabs_sum fun k ↦
    (Real.norm_eq_abs _).trans_le abs_integral_le_integral_abs
  have hb1 : |μ.real {x | F x ≤ z} - cdf (gaussianReal 0 1) z| ≤
      (∫ x, |steinIndicatorDeriv z (F x) * (1 - rademacherSteinWeight p F x)| ∂μ) +
        ∫ x, steinUpperFactor z (F x) * K x ∂μ := by
    rw [hid]
    exact (abs_add_le _ _).trans (add_le_add abs_integral_le_integral_abs
      ((abs_tsum_le hr_sum.abs).trans
        ((hr_sum.abs.tsum_le_tsum (fun _ ↦ abs_integral_le_integral_abs) hrabs_sum).trans
          (integral_abs_steinRemainder_le hp hF hdiv z))))
  have hK_zero : ∫ x, K x ∂μ = 0 := by
    simpa [rademacherGrad_const] using (div_eq hdiv (InRademacherSobolev.const hpIcc 1)).symm
  have hshift : ∫ x, steinUpperFactor z (F x) * K x ∂μ =
      ∫ x, (F x * steinIndicatorSol z (F x) - (Iic z).indicator (1 : ℝ → ℝ) (F x)) * K x ∂μ := by
    rw [show (fun x ↦ (F x * steinIndicatorSol z (F x) -
          (Iic z).indicator (1 : ℝ → ℝ) (F x)) * K x) =
        fun x ↦ steinUpperFactor z (F x) * K x - K x by
      ext x; rw [steinUpperFactor_eq_sub_indicator_Iic]; ring,
      integral_sub (integrable_steinUpperFactor_mul hp hF_ae (div_memLp_K hdiv) z)
        ((div_memLp_K hdiv).integrable one_le_two), hK_zero, sub_zero]
  exact ⟨hb1, hshift ▸ hb1⟩

/-- **Uniform Rademacher Malliavin–Stein Berry–Esseen Bound**:
for every centered `F ∈ 𝔻^{1,2}(rademacherSeqLaw p)` under `∀ k, p k ∈ (0, 1)` and any
adjoint divergence `K` of `k x ↦ (√(p_k (1 - p_k)))⁻¹ D_k F(x) |D_k L⁻¹ F(x)|`,
`|μ_p({F ≤ z}) - Φ(z)| ≤ ∫ |1 - W_p(F)| dμ_p + 2 ∫ |K| dμ_p`. -/
theorem abs_measureReal_le_sub_cdf_le_rademacher_uniform {p : ℕ → ℝ}
    (hp : ∀ k, p k ∈ Set.Ioo 0 1) {F K : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F)
    (hF0 : ∫ x, F x ∂(rademacherSeqLaw p) = 0)
    (hdiv : HasRademacherDiv p
      (fun k x ↦ (Real.sqrt (p k * (1 - p k)))⁻¹ * rademacherGrad p k F x *
        |rademacherGrad p k (rademacherPseudoInvOU p F) x|) K) (z : ℝ) :
    |(rademacherSeqLaw p).real {x | F x ≤ z} - cdf (gaussianReal 0 1) z| ≤
      (∫ x, |1 - rademacherSteinWeight p F x| ∂(rademacherSeqLaw p)) +
        2 * ∫ x, |K x| ∂(rademacherSeqLaw p) := by
  let μ := rademacherSeqLaw p
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  have hF_ae : AEMeasurable F μ := (sobolev_memLp hF).aestronglyMeasurable.aemeasurable
  have hK_m := div_memLp_K hdiv
  have hb := (abs_measureReal_le_sub_cdf_le_rademacher_stein_decomp hp hF hF0 hdiv z).1
  have h1w : Integrable (fun x ↦ |1 - rademacherSteinWeight p F x|) μ :=
    ((integrable_const 1).sub (integrable_rademacherSteinWeight hp hF)).abs
  have hm_lhs : AEStronglyMeasurable
      (fun x ↦ |steinIndicatorDeriv z (F x) * (1 - rademacherSteinWeight p F x)|) μ :=
    continuous_abs.comp_aestronglyMeasurable
      ((aestronglyMeasurable_steinIndicatorDeriv_comp hF_ae z).mul
        (aestronglyMeasurable_const.sub (aestronglyMeasurable_rademacherSteinWeight hp hF)))
  have hd1 : ∫ x, |steinIndicatorDeriv z (F x) * (1 - rademacherSteinWeight p F x)| ∂μ ≤
      ∫ x, |1 - rademacherSteinWeight p F x| ∂μ := by
    refine integral_mono (h1w.mono' hm_lhs (Filter.Eventually.of_forall fun x ↦ ?_)) h1w
      fun x ↦ ?_
    · rw [Real.norm_eq_abs, abs_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_right (abs_steinIndicatorDeriv_le_one z (F x))
        (abs_nonneg _)).trans_eq (one_mul _)
    · rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (abs_steinIndicatorDeriv_le_one z (F x))
        (abs_nonneg _)).trans_eq (one_mul _)
  have hd2 : ∫ x, steinUpperFactor z (F x) * K x ∂μ ≤ 2 * ∫ x, |K x| ∂μ :=
    (integral_mono (integrable_steinUpperFactor_mul hp hF_ae hK_m z)
      ((hK_m.integrable one_le_two).abs.const_mul 2) fun x ↦ (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_steinUpperFactor_le_two z (F x))
          (abs_nonneg _))).trans_eq (integral_const_mul 2 _)
  exact hb.trans (add_le_add hd1 hd2)

/-- Law-transfer form of `abs_measureReal_le_sub_cdf_le_rademacher_uniform` for any random
sequence `X : Ω → ℕ → ℝ` with law `rademacherSeqLaw p`. -/
theorem HasLaw.abs_measureReal_comp_le_sub_cdf_le_rademacher_uniform {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {X : Ω → ℕ → ℝ} (hX : HasLaw X (rademacherSeqLaw p) P) {F K : (ℕ → ℝ) → ℝ}
    (hF : InRademacherSobolev p F) (hF0 : ∫ x, F x ∂(rademacherSeqLaw p) = 0)
    (hdiv : HasRademacherDiv p
      (fun k x ↦ (Real.sqrt (p k * (1 - p k)))⁻¹ * rademacherGrad p k F x *
        |rademacherGrad p k (rademacherPseudoInvOU p F) x|) K) (z : ℝ) :
    |P.real {ω | F (X ω) ≤ z} - cdf (gaussianReal 0 1) z| ≤
      (∫ x, |1 - rademacherSteinWeight p F x| ∂(rademacherSeqLaw p)) +
        2 * ∫ x, |K x| ∂(rademacherSeqLaw p) := by
  let μ := rademacherSeqLaw p
  have hF_ae : AEMeasurable F μ := (sobolev_memLp hF).aestronglyMeasurable.aemeasurable
  let F' : (ℕ → ℝ) → ℝ := hF_ae.mk F
  have hFF' : F =ᵐ[μ] F' := hF_ae.ae_eq_mk
  obtain ⟨s, hs_sub, hs_meas, hs_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hFF')
  have hPnull : P (X ⁻¹' s) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable hs_meas, hX.map_eq, hs_null]
  have hFF'_comp : (fun ω ↦ F (X ω)) =ᵐ[P] fun ω ↦ F' (X ω) := by
    change ∀ᵐ ω ∂P, F (X ω) = F' (X ω)
    rw [ae_iff]; exact measure_mono_null (fun ω hω ↦ hs_sub hω) hPnull
  have hsetP : ({ω | F (X ω) ≤ z} : Set Ω) =ᵐ[P] {ω | F' (X ω) ≤ z} :=
    hFF'_comp.mono fun _ hω ↦ by simp [hω]
  have hsetμ : ({x | F x ≤ z} : Set (ℕ → ℝ)) =ᵐ[μ] {x | F' x ≤ z} :=
    hFF'.mono fun _ hx ↦ by simp [hx]
  have hlaw : P.real {ω | F (X ω) ≤ z} = μ.real {x | F x ≤ z} := by
    rw [measureReal_congr hsetP, measureReal_congr hsetμ]
    change (P (X ⁻¹' (F' ⁻¹' Iic z))).toReal = (μ (F' ⁻¹' Iic z)).toReal
    rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable
      (hF_ae.measurable_mk measurableSet_Iic), hX.map_eq]
  rw [hlaw]; exact abs_measureReal_le_sub_cdf_le_rademacher_uniform hp hF hF0 hdiv z

private lemma rademacher_nonuniform_split {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F K : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F)
    (hF0 : ∫ x, F x ∂(rademacherSeqLaw p) = 0)
    (hdiv : HasRademacherDiv p
      (fun k x ↦ (Real.sqrt (p k * (1 - p k)))⁻¹ * rademacherGrad p k F x *
        |rademacherGrad p k (rademacherPseudoInvOU p F) x|) K) {c1 c2 : ℝ} (z : ℝ)
    (hd1 : ∫ x, |steinIndicatorDeriv z (F x) * (1 - rademacherSteinWeight p F x)|
        ∂(rademacherSeqLaw p) ≤ c1)
    (hd_pos : 0 ≤ z → ∫ x, |steinIndicatorFactor z (F x) * K x| ∂(rademacherSeqLaw p) ≤ c2)
    (hd_neg : z ≤ 0 → ∫ x, |(F x * steinIndicatorSol z (F x) -
        (Set.Iic z).indicator (1 : ℝ → ℝ) (F x)) * K x| ∂(rademacherSeqLaw p) ≤ c2) :
    |(rademacherSeqLaw p).real {x | F x ≤ z} - cdf (gaussianReal 0 1) z| ≤ c1 + c2 := by
  let μ := rademacherSeqLaw p
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  have hF_ae : AEMeasurable F μ := (sobolev_memLp hF).aestronglyMeasurable.aemeasurable
  have hK_m := div_memLp_K hdiv
  have hdecomp := abs_measureReal_le_sub_cdf_le_rademacher_stein_decomp hp hF hF0 hdiv z
  rcases le_or_gt 0 z with hz | hz
  · have hm : Integrable (fun x ↦ |steinIndicatorFactor z (F x) * K x|) μ :=
      ((hK_m.integrable one_le_two).abs.const_mul 2).mono' (continuous_abs.comp_aestronglyMeasurable
        (((measurable_steinIndicatorFactor z).comp_aemeasurable hF_ae).aestronglyMeasurable.mul
          hK_m.aestronglyMeasurable)) (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right
              (abs_steinIndicatorFactor_le_two z (F x)) (abs_nonneg _))
    exact hdecomp.1.trans (add_le_add hd1
      ((integral_mono (integrable_steinUpperFactor_mul hp hF_ae hK_m z) hm fun x ↦ by
        rw [steinUpperFactor_eq_steinIndicatorFactor_of_nonneg hz]; exact le_abs_self _).trans
          (hd_pos hz)))
  · have hK_int : Integrable (fun x ↦ (F x * steinIndicatorSol z (F x) -
        (Set.Iic z).indicator (1 : ℝ → ℝ) (F x)) * K x) μ := by
      rw [show (fun x ↦ (F x * steinIndicatorSol z (F x) -
            (Set.Iic z).indicator (1 : ℝ → ℝ) (F x)) * K x) =
          fun x ↦ steinUpperFactor z (F x) * K x - K x by
        ext x; rw [steinUpperFactor_eq_sub_indicator_Iic]; ring]
      exact (integrable_steinUpperFactor_mul hp hF_ae hK_m z).sub (hK_m.integrable one_le_two)
    have hm_abs : Integrable (fun x ↦ |(F x * steinIndicatorSol z (F x) -
        (Set.Iic z).indicator (1 : ℝ → ℝ) (F x)) * K x|) μ := by
      have hm : Measurable fun w ↦
          w * steinIndicatorSol z w - (Set.Iic z).indicator (1 : ℝ → ℝ) w :=
        (measurable_id.mul (measurable_steinIndicatorSol z)).sub
          (measurable_const.indicator measurableSet_Iic)
      refine ((hK_m.integrable one_le_two).abs.const_mul 2).mono'
        (continuous_abs.comp_aestronglyMeasurable
          ((hm.comp_aemeasurable hF_ae).aestronglyMeasurable.mul hK_m.aestronglyMeasurable))
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (abs_nonneg _)
      have hind : |(Set.Iic z).indicator (1 : ℝ → ℝ) (F x)| ≤ 1 := by
        by_cases h : F x ≤ z <;> simp [h]
      linarith [abs_mul_steinIndicatorSol_le_one z (F x)]
    exact hdecomp.2.trans (add_le_add hd1
      ((integral_mono hK_int hm_abs fun _ ↦ le_abs_self _).trans (hd_neg hz.le)))

/-- Non-uniform tail-concentration Rademacher Berry–Esseen transfer (under standard Lean axioms):
given `MemLp (1 - W_p(F)) 2 μ_p` and a half-threshold tail bound
`μ_p({|z| / 2 ≤ |F|}) ≤ B`, bounds `|μ_p({F ≤ z}) - Φ(z)|` via the `L²` norms of `1 - W_p(F)`
and `K`. -/
theorem abs_measureReal_le_sub_cdf_le_rademacher_of_tail_le {p : ℕ → ℝ}
    (hp : ∀ k, p k ∈ Set.Ioo 0 1) {F K : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F)
    (hF0 : ∫ x, F x ∂(rademacherSeqLaw p) = 0)
    (hW : MemLp (fun x ↦ 1 - rademacherSteinWeight p F x) 2 (rademacherSeqLaw p))
    (hdiv : HasRademacherDiv p
      (fun k x ↦ (Real.sqrt (p k * (1 - p k)))⁻¹ * rademacherGrad p k F x *
        |rademacherGrad p k (rademacherPseudoInvOU p F) x|) K)
    {B : ℝ} (z : ℝ) (htail : (rademacherSeqLaw p).real {x | |z| / 2 ≤ |F x|} ≤ B) :
    |(rademacherSeqLaw p).real {x | F x ≤ z} - cdf (gaussianReal 0 1) z| ≤
      (2 * Real.exp (-z ^ 2 / 4) + Real.sqrt B) *
          Real.sqrt (∫ x, (1 - rademacherSteinWeight p F x) ^ 2 ∂(rademacherSeqLaw p)) +
        (3 * Real.exp (-z ^ 2 / 4) + 3 * Real.sqrt B) *
          Real.sqrt (∫ x, K x ^ 2 ∂(rademacherSeqLaw p)) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  have hF_ae : AEMeasurable F (rademacherSeqLaw p) :=
    (sobolev_memLp hF).aestronglyMeasurable.aemeasurable
  exact rademacher_nonuniform_split hp hF hF0 hdiv z
    (integral_abs_steinIndicatorDeriv_mul_le_of_tail_le hF_ae hW z htail)
    (fun _ ↦ integral_abs_steinIndicatorFactor_mul_le_of_tail_le hF_ae (div_memLp_K hdiv) z htail)
    (fun hz ↦ integral_abs_mul_steinIndicatorSol_sub_indicator_Iic_mul_le_of_tail_le
      hF_ae (div_memLp_K hdiv) hz htail)

/-- Non-uniform moment-to-polynomial Rademacher Berry–Esseen transfer (under standard Lean axioms):
given `MemLp (1 - W_p(F)) 2 μ_p` and `∫ F ^ (2 * k) ∂μ_p ≤ M`, bounds
`|μ_p({F ≤ z}) - Φ(z)|` with `(1 + |z|)⁻ᵏ` decay. -/
theorem abs_measureReal_le_sub_cdf_le_rademacher_of_integral_pow_le {p : ℕ → ℝ}
    (hp : ∀ k, p k ∈ Set.Ioo 0 1) {F K : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F)
    (hF0 : ∫ x, F x ∂(rademacherSeqLaw p) = 0)
    (hW : MemLp (fun x ↦ 1 - rademacherSteinWeight p F x) 2 (rademacherSeqLaw p))
    (hdiv : HasRademacherDiv p
      (fun k x ↦ (Real.sqrt (p k * (1 - p k)))⁻¹ * rademacherGrad p k F x *
        |rademacherGrad p k (rademacherPseudoInvOU p F) x|) K)
    {k : ℕ} {M : ℝ} (hint : Integrable (fun x ↦ F x ^ (2 * k)) (rademacherSeqLaw p))
    (hM : ∫ x, F x ^ (2 * k) ∂(rademacherSeqLaw p) ≤ M) (z : ℝ) :
    |(rademacherSeqLaw p).real {x | F x ≤ z} - cdf (gaussianReal 0 1) z| ≤
      (steinIndicatorDerivMomentConst k M / (1 + |z|) ^ k) *
          Real.sqrt (∫ x, (1 - rademacherSteinWeight p F x) ^ 2 ∂(rademacherSeqLaw p)) +
        (steinIndicatorFactorMomentConst k M / (1 + |z|) ^ k) *
          Real.sqrt (∫ x, K x ^ 2 ∂(rademacherSeqLaw p)) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  have hF_ae : AEMeasurable F (rademacherSeqLaw p) :=
    (sobolev_memLp hF).aestronglyMeasurable.aemeasurable
  exact rademacher_nonuniform_split hp hF hF0 hdiv z
    (integral_abs_steinIndicatorDeriv_mul_le_of_integral_pow_le hF_ae hW hint hM z)
    (fun _ ↦ integral_abs_steinIndicatorFactor_mul_le_of_integral_pow_le
      hF_ae (div_memLp_K hdiv) hint hM z)
    (fun hz ↦ integral_abs_mul_steinIndicatorSol_sub_indicator_Iic_mul_le_of_integral_pow_le
      hF_ae (div_memLp_K hdiv) hint hM hz)

end SteinDecomposition

/-! ### 2. Positive and Sharpness Witnesses -/

section Witnesses

/-- Positive witness on `(ℕ → ℝ, rademacherSeqLaw (fun _ ↦ 1 / 2))`:
for `F = rademacherStdCoord p 0`, `∫ W_p(F) = Var[F] = 1`, `K = 2 F` a.e., and the uniform
Kolmogorov discrepancy bound holds for all `z : ℝ`. -/
theorem exists_nontrivial_rademacher_stein_decomp :
    let p : ℕ → ℝ := fun _ ↦ 1 / 2
    let F : (ℕ → ℝ) → ℝ := rademacherStdCoord p 0
    let u : ℕ → (ℕ → ℝ) → ℝ := fun k x ↦
      (Real.sqrt (p k * (1 - p k)))⁻¹ * rademacherGrad p k F x *
        |rademacherGrad p k (rademacherPseudoInvOU p F) x|
    let K : (ℕ → ℝ) → ℝ := rademacherDiv p u
    (∀ k, p k ∈ Set.Ioo 0 1) ∧ InRademacherSobolev p F ∧
      ∫ x, rademacherSteinWeight p F x ∂(rademacherSeqLaw p) = 1 ∧
      HasRademacherDiv p u K ∧
      (∀ z : ℝ,
        |(rademacherSeqLaw p).real {x | F x ≤ z} - cdf (gaussianReal 0 1) z| ≤
          (∫ x, |1 - rademacherSteinWeight p F x| ∂(rademacherSeqLaw p)) +
            2 * ∫ x, |K x| ∂(rademacherSeqLaw p)) := by
  dsimp only
  rcases exists_nontrivial_rademacher_stein_and_div with ⟨hp, hF, _, hdom, _⟩
  have hmean := integral_rademacherStdCoord_eq_zero hp 0
  have hvar := variance_rademacherStdCoord_eq_one hp 0
  have hW_int : ∫ x, rademacherSteinWeight (fun _ ↦ 1 / 2)
      (rademacherStdCoord (fun _ ↦ 1 / 2) 0) x ∂(rademacherSeqLaw (fun _ ↦ 1 / 2)) = 1 := by
    rw [integral_rademacherSteinWeight_of_integral_eq_zero hp hF hmean, hvar]
  exact ⟨hp, hF, hW_int, hdom.hasRademacherDiv,
    abs_measureReal_le_sub_cdf_le_rademacher_uniform hp hF hmean hdom.hasRademacherDiv⟩

/-- Sharpness of the discrete divergence remainder `2 ∫ |K| dμ_p` in
`abs_measureReal_le_sub_cdf_le_rademacher_uniform`: for `p ≡ 1 / 2` and `F = rademacherStdCoord p 0`
at `z = -2`, `W_p(F) = 1` almost everywhere so `∫ |1 - W_p(F)| dμ_p = 0`, whereas `{F ≤ -2}` is a
null event and `Φ(-2) > 0`, refuting the Gaussian-only bound without the divergence term. -/
theorem not_abs_measureReal_le_sub_cdf_le_without_div_remainder :
    ¬ ∀ (p : ℕ → ℝ), (∀ k, p k ∈ Set.Ioo 0 1) → ∀ (F : (ℕ → ℝ) → ℝ),
      InRademacherSobolev p F → ∫ x, F x ∂(rademacherSeqLaw p) = 0 → ∀ (z : ℝ),
      |(rademacherSeqLaw p).real {x | F x ≤ z} - cdf (gaussianReal 0 1) z| ≤
        ∫ x, |1 - rademacherSteinWeight p F x| ∂(rademacherSeqLaw p) := by
  intro hall
  let p : ℕ → ℝ := fun _ ↦ 1 / 2
  let F : (ℕ → ℝ) → ℝ := rademacherStdCoord p 0
  rcases exists_nontrivial_rademacher_stein_and_div with ⟨hp, hF, hW, _, _⟩
  have hpIcc : ∀ i : ℕ, p i ∈ Set.Icc 0 1 := fun _ ↦ ⟨by norm_num [p], by norm_num [p]⟩
  have hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0 := integral_rademacherStdCoord_eq_zero hp 0
  have hbd := hall p hp F hF hmean (-2)
  have h1 : ∫ x, |1 - rademacherSteinWeight p F x| ∂(rademacherSeqLaw p) = 0 := by
    have hae : (fun x ↦ |1 - rademacherSteinWeight p F x|) =ᵐ[rademacherSeqLaw p]
        fun _ ↦ 0 := by
      filter_upwards [hW] with x hx
      have hx' : rademacherSteinWeight p F x = 1 := hx
      rw [hx', sub_self, abs_zero]
    rw [integral_congr_ae hae, integral_zero]
  have hnull : (rademacherSeqLaw p).real {x | F x ≤ -2} = 0 := by
    have hae_empty : ({x : ℕ → ℝ | F x ≤ -2} : Set (ℕ → ℝ)) =ᵐ[rademacherSeqLaw p]
        (∅ : Set (ℕ → ℝ)) := by
      filter_upwards [ae_coord_eq_one_or_neg_one_rademacherSeqMeasure hpIcc 0] with x hx
      have hval : F x = x 0 := by
        simp only [F, rademacherStdCoord_apply, p]
        rw [show (1 - 1 / 2 : ℝ) * (1 / 2) = (1 / 2) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
        ring
      simp only [Set.mem_empty_iff_false, iff_false, not_le]
      rw [hval]
      rcases hx with h0 | h0 <;> linarith
    rw [measureReal_congr hae_empty, measureReal_empty]
  have hcdf_pos : 0 < cdf (gaussianReal 0 1) (-2) :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-2)
  rw [hnull, zero_sub, abs_neg, abs_of_pos hcdf_pos, h1] at hbd
  linarith

end Witnesses

end ProbabilityTheory

end
