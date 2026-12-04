module

public import PaperLib.Analysis.MetricMeasure.RieszPotential
public import PaperLib.MeasureTheory.Function.MorreySpace.Defs
public import TauCeti.MeasureTheory.Integral.RieszPotential

/-!
# Non-Doubling Maximal Operator, Riesz Potentials, and Hedberg–Kato Morrey Estimates

Building on `PaperLib.MeasureTheory.Function.MorreySpace.Defs`, `TauCeti.maximalFunction`,
`TauCeti.rieszPotential`, and `MeasureTheory.metricRieszPotential`, this module develops the
non-doubling potential-theoretic estimates in generalized Morrey spaces $\mathcal{M}^{p,\phi}(\mu)$
under upper $n$-dimensional ball growth alone:

1. **Centered ball maximal and metric Riesz potential bridges**: explicit ball-integral supremum
   characterizations of `TauCeti.maximalFunction`, vanishing measure of zero-distance pseudometric
   spheres under `PaperLib.MeasureTheory.HasBallGrowth`, and the Euclidean dimension-specialization
   `@[simp]` bridge identifying `MeasureTheory.metricRieszPotential` with `TauCeti.rieszPotential`.
2. **Hedberg's pointwise inequality in generalized Morrey spaces**: for $\phi \in \mathcal{G}_{n,p}$
   with power-tail bound $\int_r^\infty \phi(t)\,dt \le C_\phi r^{\lambda + 1 - n}$
   ($0 \le \lambda < n - 1$), both the measurability-free `lintegral` tail formulation and the
   Bochner tail formulation (together with the signed `metricRieszBochner` bound and classical
   power-weight instantiations) bound $I_{n,1,\mu} f(x)$ pointwise by
   $C (M_\mu f(x))^{1 - 1 / (n - \lambda)} \|f\|_{\mathcal{M}^{p,\phi}(\mu)}^{1 / (n - \lambda)}$.
3. **Local Kato–Morrey small-ball Riesz bound and small-scale vanishing**: uniform pointwise and
   supremum bounds on $\int_{B(x_0, R)} \|V(y)\|\,d(x, y)^{1-n}\,d\mu(y)$ in terms of
   $\|V\|_{\mathcal{M}^{p,\phi}(\mu)} \int_0^{2R} \phi(t)\,dt$, together with dominated-convergence
   small-scale vanishing as $R \to 0^+$ under local Dini integrability of $\phi$.

## Main results

* `PaperLib.MeasureTheory.maximalFunction_eq_iSup_inv_measure_mul_setLIntegral`,
  `PaperLib.MeasureTheory.maximalFunction_eq_iSup_div_measure`,
  `PaperLib.MeasureTheory.HasBallGrowth.setLIntegral_ball_le_maximalFunction`,
  `PaperLib.MeasureTheory.HasBallGrowth.measure_closedBall_zero_eq_zero`,
  `PaperLib.MeasureTheory.HasBallGrowth.measure_dist_eq_zero`,
  `PaperLib.MeasureTheory.metricRieszPotential_finrank_eq_rieszPotential`: bridges connecting
  `TauCeti.maximalFunction`, `PaperLib.MeasureTheory.HasBallGrowth`,
  `MeasureTheory.metricRieszPotential`, and `TauCeti.rieszPotential`.
* `PaperLib.MeasureTheory.exists_metricRieszPotential_one_le_genMorrey_hedberg_lintegral`,
  `PaperLib.MeasureTheory.exists_metricRieszPotential_one_le_genMorrey_hedberg`,
  `PaperLib.MeasureTheory.exists_metricRieszBochner_one_le_genMorrey_hedberg`: Hedberg's pointwise
  inequality in generalized Morrey spaces in extended-real, Bochner-tail, and signed Bochner
  potential forms.
* `PaperLib.MeasureTheory.isMorreyWeight_and_tail_rpow`,
  `PaperLib.MeasureTheory.isMorreyWeight_and_tail_classical_rpow`,
  `PaperLib.MeasureTheory.exists_metricRieszPotential_one_le_classical_morrey_hedberg`: power-weight
  and classical Morrey space instantiations of Hedberg's inequality.
* `PaperLib.MeasureTheory.exists_setLIntegral_ball_rieszOne_le_genMorrey_kato`,
  `PaperLib.MeasureTheory.exists_iSup_setLIntegral_ball_rieszOne_le_genMorrey_kato`,
  `PaperLib.MeasureTheory.exists_setIntegral_ball_rieszOne_le_genMorrey_kato`,
  `PaperLib.MeasureTheory.tendsto_setIntegral_Ioo_two_mul_zero`,
  `PaperLib.MeasureTheory.tendsto_iSup_setIntegral_ball_rieszOne_zero`: local Kato–Morrey small-ball
  Riesz bounds and small-scale Dini vanishing as $R \to 0^+$.

## References

* L. I. Hedberg, *On Certain Convolution Inequalities*, Proc. Amer. Math. Soc. 36 (1972), 505–510,
  `doi:10.1090/s0002-9939-1972-0312232-4`.
* D. R. Adams, *A note on Riesz potentials*, Duke Math. J. 42 (1975), 765–778,
  `doi:10.1215/s0012-7094-75-04265-9`.
* E. Nakai, *Hardy–Littlewood Maximal Operator, Singular Integral Operators and the Riesz
  Potentials on Generalized Morrey Spaces*, Math. Nachr. 166 (1994), 95–103,
  `doi:10.1002/mana.19941660108`.
* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge University Press,
  1995, `doi:10.1017/cbo9780511623813`.
* Y. Sawano, G. Di Fazio, and D. I. Hakim, *Morrey Spaces*, CRC Press, 2020,
  `doi:10.1201/9780429085925`.
-/

public noncomputable section

open Filter Metric Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### 1. Centered Ball Maximal Operator and Metric Riesz Potential Bridges -/

section Bridges

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Representation of `TauCeti.maximalFunction` as the supremum over `r > 0` of
`(μ (Metric.ball x r))⁻¹ * ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂μ`. -/
theorem maximalFunction_eq_iSup_inv_measure_mul_setLIntegral [ENorm E] (μ : Measure X)
    (f : X → E) (x : X) :
    TauCeti.maximalFunction μ f x =
      ⨆ r > 0, (μ (Metric.ball x r))⁻¹ * ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂μ := by
  rw [TauCeti.maximalFunction_def]
  exact iSup_congr fun _ ↦ iSup_congr fun _ ↦ by rw [setLAverage_eq, div_eq_mul_inv, mul_comm]

/-- Quotient-form representation of `TauCeti.maximalFunction` over centered open metric balls. -/
theorem maximalFunction_eq_iSup_div_measure [ENorm E] (μ : Measure X) (f : X → E) (x : X) :
    TauCeti.maximalFunction μ f x =
      ⨆ r > 0, (∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂μ) / μ (Metric.ball x r) := by
  rw [TauCeti.maximalFunction_def]
  exact iSup_congr fun _ ↦ iSup_congr fun _ ↦ by rw [setLAverage_eq]

/-- Under `HasBallGrowth μ n`, every centered ball integral of `‖f‖ₑ` is bounded by the ball measure
times `TauCeti.maximalFunction μ f x`. -/
theorem HasBallGrowth.setLIntegral_ball_le_maximalFunction [ENorm E] {μ : Measure X} {n : ℝ}
    (hμ : HasBallGrowth μ n) (f : X → E) (x : X) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂μ ≤
      μ (Metric.ball x r) * TauCeti.maximalFunction μ f x :=
  TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction hr (hμ.measure_ball_lt_top x r).ne

/-- Under `HasBallGrowth μ n`, the zero-distance locus `{y | dist x y = 0}` around any `x : X` has
`μ`-measure zero. -/
theorem HasBallGrowth.measure_dist_eq_zero {μ : Measure X} {n : ℝ} (hμ : HasBallGrowth μ n)
    (x : X) : μ {y : X | dist x y = 0} = 0 := by
  obtain ⟨Cμ, hCμ, hball⟩ := hμ.exists_bound
  have hsub : ∀ {r : ℝ}, 0 < r → {y : X | dist x y = 0} ⊆ Metric.ball x r :=
    fun hr _ hy ↦ mem_ball.mpr (by rw [dist_comm, hy]; exact hr)
  have hfin : μ {y : X | dist x y = 0} ≠ ⊤ :=
    (((measure_mono (hsub zero_lt_one)).trans (hball x zero_lt_one)).trans_lt
      ENNReal.ofReal_lt_top).ne
  by_contra h0
  have hm : 0 < (μ {y : X | dist x y = 0}).toReal := ENNReal.toReal_pos h0 hfin
  let r : ℝ := ((μ {y : X | dist x y = 0}).toReal / (2 * Cμ)) ^ (1 / n)
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hm (by positivity)) _
  have hle := (measure_mono (hsub hr)).trans (hball x hr)
  have hcalc : Cμ * r ^ n = (μ {y : X | dist x y = 0}).toReal / 2 := by
    rw [← Real.rpow_mul (div_pos hm (by positivity)).le, one_div_mul_cancel hμ.n_pos.ne',
      Real.rpow_one]
    field_simp
  rw [hcalc] at hle
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  linarith

/-- Under `HasBallGrowth μ n`, every zero-radius closed ball `Metric.closedBall x 0` has `μ`-measure
zero. -/
theorem HasBallGrowth.measure_closedBall_zero_eq_zero {μ : Measure X} {n : ℝ}
    (hμ : HasBallGrowth μ n) (x : X) : μ (Metric.closedBall x 0) = 0 := by
  have heq : Metric.closedBall x 0 = {y : X | dist x y = 0} := by
    ext y; simp only [mem_closedBall, mem_ofPred_eq, dist_comm]
    exact ⟨fun h ↦ le_antisymm h dist_nonneg, fun h ↦ h.le⟩
  rw [heq]; exact hμ.measure_dist_eq_zero x

end Bridges

section FinrankBridge

/-- On any real normed vector space `E`, `MeasureTheory.metricRieszPotential` at homogeneous
dimension `Module.finrank ℝ E` coincides definitionally up to `dist_eq_norm` with
`TauCeti.rieszPotential`. -/
@[simp, grind =]
theorem metricRieszPotential_finrank_eq_rieszPotential {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [ENorm F]
    (μ : Measure E) (α : ℝ) (f : E → F) (x : E) :
    metricRieszPotential μ (Module.finrank ℝ E : ℝ) α f x = TauCeti.rieszPotential μ α f x := by
  rw [metricRieszPotential_apply, TauCeti.rieszPotential_def]
  exact lintegral_congr fun _ ↦ by rw [dist_eq_norm, ofReal_norm]

end FinrankBridge

/-! ### 2. Private Dyadic Decomposition and Ball $L^1$ Helpers -/

section PrivateHelpers

private lemma enorm_dist_rpow_one_sub_mul_le {X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] {n : ℝ} (hn : 1 < n) (f : X → E) (x y : X) :
    ‖dist x y ^ (1 - n) * ‖f y‖‖ₑ ≤ ENNReal.ofReal (dist x y) ^ (1 - n) * ‖f y‖ₑ := by
  rw [eNorm_mul, eNorm_norm]
  refine mul_le_mul_left ?_ _
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | hpos
  · rw [← h0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith)]; exact le_top
  · rw [Real.eNorm_of_nonneg (Real.rpow_nonneg dist_nonneg _), ENNReal.ofReal_rpow_of_pos hpos]

private lemma setLIntegral_enorm_ball_le_eGenMorreySeminorm {X E : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [SeminormedAddCommGroup E]
    {μ : Measure X} {n p Cμ : ℝ} {φ : ℝ → ℝ} (hp : 1 ≤ p) (hCμ : 0 < Cμ)
    {a : X} {R : ℝ} (hR : 0 < R) (hφR : 0 < φ R)
    (hball : μ (Metric.ball a R) ≤ ENNReal.ofReal (Cμ * R ^ n))
    {f : X → E} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ y in Metric.ball a R, ‖f y‖ₑ ∂μ ≤
      ENNReal.ofReal (Cμ ^ (1 - 1 / p) * R ^ n * φ R) * eGenMorreySeminorm n p φ μ f := by
  rcases hp.eq_or_lt with rfl | hp_lt
  · simpa [div_one, sub_self, Real.rpow_zero, one_mul] using
      rpow_setLIntegral_enorm_ball_le_eGenMorreySeminorm (n := n) (φ := φ) (μ := μ)
        zero_lt_one f a hR hφR
  · have hp_pos : 0 < p := zero_lt_one.trans hp_lt
    let ν := μ.restrict (Metric.ball a R)
    let q : ℝ := Real.conjExponent p
    have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp_lt
    have h1q : 1 / q = 1 - 1 / p := by linarith [hpq.inv_add_inv_eq_one, one_div p, one_div q]
    have hexp_nn : 0 ≤ 1 - 1 / p := sub_nonneg.mpr ((div_le_one hp_pos).mpr hp_lt.le)
    have hholder : ∫⁻ y, ‖f y‖ₑ ∂ν ≤
        (∫⁻ y, ‖f y‖ₑ ^ p ∂ν) ^ (1 / p) * (ν Set.univ) ^ (1 - 1 / p) := by
      simpa [h1q] using ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq hf.eNorm.restrict
        (aemeasurable_const : AEMeasurable (fun _ : X ↦ (1 : ℝ≥0∞)) ν)
    have hball_pow : (ν Set.univ) ^ (1 - 1 / p) ≤
        ENNReal.ofReal (Cμ ^ (1 - 1 / p) * R ^ (n * (1 - 1 / p))) := by
      rw [Measure.restrict_apply_univ]
      refine (ENNReal.rpow_le_rpow hball hexp_nn).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_pos (mul_pos hCμ (Real.rpow_pos_of_pos hR n)),
        Real.mul_rpow hCμ.le (Real.rpow_pos_of_pos hR n).le, ← Real.rpow_mul hR.le]
    calc ∫⁻ y in Metric.ball a R, ‖f y‖ₑ ∂μ
        ≤ (ENNReal.ofReal (R ^ (n / p) * φ R) * eGenMorreySeminorm n p φ μ f) *
            ENNReal.ofReal (Cμ ^ (1 - 1 / p) * R ^ (n * (1 - 1 / p))) :=
          hholder.trans (mul_le_mul'
            (rpow_setLIntegral_enorm_ball_le_eGenMorreySeminorm hp_pos f a hR hφR) hball_pow)
      _ = ENNReal.ofReal (Cμ ^ (1 - 1 / p) * R ^ n * φ R) * eGenMorreySeminorm n p φ μ f := by
          rw [mul_right_comm, ← ENNReal.ofReal_mul (mul_pos (Real.rpow_pos_of_pos hR _) hφR).le]
          congr 2
          have hR_comb : R ^ (n / p) * R ^ (n * (1 - 1 / p)) = R ^ n := by
            rw [← Real.rpow_add hR]; congr 1; ring
          calc (R ^ (n / p) * φ R) * (Cμ ^ (1 - 1 / p) * R ^ (n * (1 - 1 / p)))
              = Cμ ^ (1 - 1 / p) * (R ^ (n / p) * R ^ (n * (1 - 1 / p))) * φ R := by ring
            _ = Cμ ^ (1 - 1 / p) * R ^ n * φ R := by rw [hR_comb]

private lemma setLIntegral_annulus_rieszOne_le {X E : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [ENorm E]
    {μ : Measure X} {n R : ℝ} (hn : 1 ≤ n) (hR : 0 < R) (f : X → E) (x : X) :
    ∫⁻ y in Metric.ball x R \ Metric.ball x (R / 2),
        ENNReal.ofReal (dist x y) ^ (1 - n) * ‖f y‖ₑ ∂μ ≤
      ENNReal.ofReal ((2 : ℝ) ^ (n - 1) * R ^ (1 - n)) *
        ∫⁻ y in Metric.ball x R, ‖f y‖ₑ ∂μ := by
  have hR2 : 0 < R / 2 := half_pos hR
  calc ∫⁻ y in Metric.ball x R \ Metric.ball x (R / 2),
        ENNReal.ofReal (dist x y) ^ (1 - n) * ‖f y‖ₑ ∂μ
      ≤ ∫⁻ y in Metric.ball x R \ Metric.ball x (R / 2),
          ENNReal.ofReal ((2 : ℝ) ^ (n - 1) * R ^ (1 - n)) * ‖f y‖ₑ ∂μ := by
        refine setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun y hy ↦ ?_
        have hdist : R / 2 ≤ dist x y := by rw [dist_comm]; exact not_lt.mp hy.2
        refine mul_le_mul_left ?_ _
        rw [ENNReal.ofReal_rpow_of_pos (hR2.trans_le hdist)]
        refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow_of_nonpos hR2 hdist
          (sub_nonpos.mpr hn)).trans_eq ?_)
        rw [Real.div_rpow hR.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
          neg_sub, mul_comm]
    _ = ENNReal.ofReal ((2 : ℝ) ^ (n - 1) * R ^ (1 - n)) *
          ∫⁻ y in Metric.ball x R \ Metric.ball x (R / 2), ‖f y‖ₑ ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (n - 1) * R ^ (1 - n)) *
          ∫⁻ y in Metric.ball x R, ‖f y‖ₑ ∂μ :=
        mul_le_mul_right (lintegral_mono_set sdiff_subset) _

private lemma setLIntegral_annulus_rieszOne_le_morrey_term {X E : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [SeminormedAddCommGroup E]
    {μ : Measure X} {n p Cμ R : ℝ} {φ : ℝ → ℝ} {a : X} (hn : 1 ≤ n) (hp : 1 ≤ p) (hCμ : 0 < Cμ)
    (hR : 0 < R) (hφR : 0 < φ R) (hball : μ (Metric.ball a R) ≤ ENNReal.ofReal (Cμ * R ^ n))
    {f : X → E} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ y in Metric.ball a R \ Metric.ball a (R / 2),
        ENNReal.ofReal (dist a y) ^ (1 - n) * ‖f y‖ₑ ∂μ ≤
      ENNReal.ofReal ((2 : ℝ) ^ n * Cμ ^ (1 - 1 / p)) * eGenMorreySeminorm n p φ μ f *
        ENNReal.ofReal (R / 2 * φ R) := by
  calc ∫⁻ y in Metric.ball a R \ Metric.ball a (R / 2),
          ENNReal.ofReal (dist a y) ^ (1 - n) * ‖f y‖ₑ ∂μ
      ≤ ENNReal.ofReal ((2 : ℝ) ^ (n - 1) * R ^ (1 - n)) *
          (ENNReal.ofReal (Cμ ^ (1 - 1 / p) * R ^ n * φ R) * eGenMorreySeminorm n p φ μ f) :=
        (setLIntegral_annulus_rieszOne_le hn hR f a).trans
          (mul_le_mul_right
            (setLIntegral_enorm_ball_le_eGenMorreySeminorm hp hCμ hR hφR hball hf) _)
    _ = ENNReal.ofReal ((2 : ℝ) ^ n * Cμ ^ (1 - 1 / p)) * eGenMorreySeminorm n p φ μ f *
          ENNReal.ofReal (R / 2 * φ R) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          mul_right_comm _ (eGenMorreySeminorm n p φ μ f), ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have h2n : (2 : ℝ) ^ (n - 1) * 2 = (2 : ℝ) ^ n := by
          rw [← Real.rpow_add_one two_ne_zero, sub_add_cancel]
        have hR_comb : R ^ (1 - n) * R ^ n = R := by
          rw [← Real.rpow_add hR, sub_add_cancel, Real.rpow_one]
        calc (2 : ℝ) ^ (n - 1) * R ^ (1 - n) * (Cμ ^ (1 - 1 / p) * R ^ n * φ R)
            = ((2 : ℝ) ^ (n - 1) * 2) * Cμ ^ (1 - 1 / p) * ((R ^ (1 - n) * R ^ n) / 2 * φ R) := by
                ring
          _ = (2 : ℝ) ^ n * Cμ ^ (1 - 1 / p) * (R / 2 * φ R) := by rw [h2n, hR_comb]

private lemma ball_diff_dist_zero_eq_iUnion {X : Type*} [PseudoMetricSpace X]
    (x : X) {δ : ℝ} (hδ : 0 < δ) :
    Metric.ball x δ \ {y : X | dist x y = 0} =
      ⋃ k : ℕ, Metric.ball x ((2 : ℝ) ^ (-(k : ℤ)) * δ) \
        Metric.ball x ((2 : ℝ) ^ (-(k : ℤ)) * δ / 2) := by
  ext y; simp only [Set.mem_sdiff, Metric.mem_ball, mem_ofPred_eq, mem_iUnion, not_lt]
  constructor
  · rintro ⟨hyδ, hy0⟩
    have hy_pos : 0 < dist y x := by rw [dist_comm]; exact lt_of_le_of_ne dist_nonneg (Ne.symm hy0)
    have hgt : 1 < δ / dist y x := (one_lt_div hy_pos).mpr hyδ
    have hex : ∃ m : ℕ, δ / dist y x ≤ (2 : ℝ) ^ m :=
      let ⟨m, hm⟩ := pow_unbounded_of_one_lt (δ / dist y x) one_lt_two; ⟨m, hm.le⟩
    classical
    let m := Nat.find hex
    have hm_spec : δ / dist y x ≤ (2 : ℝ) ^ m := Nat.find_spec hex
    have hm_ne : m ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hm_spec; linarith
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    have hmin : (2 : ℝ) ^ k < δ / dist y x := not_le.mp (Nat.find_min hex (by omega : k < m))
    rw [hk] at hm_spec
    refine ⟨k, ?_, ?_⟩
    · rw [zpow_neg, zpow_natCast, inv_mul_eq_div, lt_div_iff₀ (pow_pos (zero_lt_two' ℝ) k)]
      rwa [lt_div_iff₀ hy_pos, mul_comm] at hmin
    · rw [zpow_neg, zpow_natCast, inv_mul_eq_div, div_div, ← pow_succ,
        div_le_iff₀ (pow_pos (zero_lt_two' ℝ) (k + 1))]
      rwa [div_le_iff₀ hy_pos, mul_comm] at hm_spec
  · rintro ⟨k, hlt, hge⟩
    have hpow_le : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    refine ⟨hlt.trans_le (mul_le_of_le_one_left hδ.le hpow_le), ?_⟩
    rw [dist_comm]; exact ((half_pos (mul_pos (zpow_pos zero_lt_two _) hδ)).trans_le hge).ne'

private lemma compl_ball_eq_iUnion {X : Type*} [PseudoMetricSpace X]
    (x : X) {δ : ℝ} (hδ : 0 < δ) :
    (Metric.ball x δ)ᶜ =
      ⋃ k : ℕ, Metric.ball x ((2 : ℝ) ^ (k + 1) * δ) \
        Metric.ball x ((2 : ℝ) ^ (k + 1) * δ / 2) := by
  ext y; simp only [mem_compl_iff, Metric.mem_ball, mem_iUnion, Set.mem_sdiff, not_lt]
  constructor
  · intro hyδ
    have hge1 : 1 ≤ dist y x / δ := (one_le_div hδ).mpr hyδ
    have hex : ∃ m : ℕ, dist y x / δ < (2 : ℝ) ^ m := pow_unbounded_of_one_lt _ one_lt_two
    classical
    let m := Nat.find hex
    have hm_spec : dist y x / δ < (2 : ℝ) ^ m := Nat.find_spec hex
    have hm_ne : m ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hm_spec; linarith
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    have hmin : (2 : ℝ) ^ k ≤ dist y x / δ := not_lt.mp (Nat.find_min hex (by omega : k < m))
    rw [hk] at hm_spec
    refine ⟨k, (div_lt_iff₀ hδ).mp hm_spec, ?_⟩
    rw [show (2 : ℝ) ^ (k + 1) * δ / 2 = (2 : ℝ) ^ k * δ by rw [pow_succ]; ring]
    exact (le_div_iff₀ hδ).mp hmin
  · rintro ⟨k, -, hge⟩
    rw [show (2 : ℝ) ^ (k + 1) * δ / 2 = (2 : ℝ) ^ k * δ by rw [pow_succ]; ring] at hge
    exact (le_mul_of_one_le_left hδ.le (one_le_pow₀ one_le_two)).trans hge

private lemma iUnion_Ioc_dyadic_eq_Ioi {δ : ℝ} (hδ : 0 < δ) :
    (⋃ k : ℕ, Set.Ioc ((2 : ℝ) ^ k * δ) ((2 : ℝ) ^ (k + 1) * δ)) = Set.Ioi δ := by
  ext t; simp only [mem_iUnion, mem_Ioc, mem_Ioi]
  constructor
  · rintro ⟨k, hgt, -⟩; exact (le_mul_of_one_le_left hδ.le (one_le_pow₀ one_le_two)).trans_lt hgt
  · intro ht
    have hex : ∃ m : ℕ, t / δ ≤ (2 : ℝ) ^ m :=
      let ⟨m, hm⟩ := pow_unbounded_of_one_lt (t / δ) one_lt_two; ⟨m, hm.le⟩
    classical
    let m := Nat.find hex
    have hm_spec : t / δ ≤ (2 : ℝ) ^ m := Nat.find_spec hex
    have hgt1 : 1 < t / δ := (one_lt_div hδ).mpr ht
    have hm_ne : m ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hm_spec; linarith
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    have hmin : (2 : ℝ) ^ k < t / δ := not_le.mp (Nat.find_min hex (by omega : k < m))
    rw [hk] at hm_spec
    exact ⟨k, (lt_div_iff₀ hδ).mp hmin, (div_le_iff₀ hδ).mp hm_spec⟩

private lemma pairwise_disjoint_Ioc_dyadic {δ : ℝ} (hδ : 0 < δ) :
    Pairwise (Function.onFun Disjoint
      (fun k : ℕ ↦ Set.Ioc ((2 : ℝ) ^ k * δ) ((2 : ℝ) ^ (k + 1) * δ))) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  refine disjoint_left.mpr fun t hti htj ↦ ?_
  have hpow : (2 : ℝ) ^ (i + 1) * δ ≤ (2 : ℝ) ^ j * δ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) hδ.le
  linarith [hti.2, htj.1]

private lemma iUnion_Ico_dyadic_eq_Ioo {R : ℝ} (hR : 0 < R) :
    (⋃ k : ℕ, Set.Ico ((2 : ℝ) ^ (-(k : ℤ)) * R) ((2 : ℝ) ^ (1 - (k : ℤ)) * R)) =
      Set.Ioo 0 (2 * R) := by
  ext t; simp only [mem_iUnion, mem_Ico, mem_Ioo]
  constructor
  · rintro ⟨k, hge, hlt⟩
    have hpos : 0 < (2 : ℝ) ^ (-(k : ℤ)) * R := mul_pos (zpow_pos zero_lt_two _) hR
    have hpow_le : (2 : ℝ) ^ (1 - (k : ℤ)) ≤ 2 := by
      simpa using zpow_le_zpow_right₀ one_le_two (by omega : 1 - (k : ℤ) ≤ 1)
    exact ⟨hpos.trans_le hge, hlt.trans_le (mul_le_mul_of_nonneg_right hpow_le hR.le)⟩
  · rintro ⟨ht0, ht2R⟩
    have hex : ∃ k : ℕ, R / t ≤ (2 : ℝ) ^ k :=
      let ⟨k, hk⟩ := pow_unbounded_of_one_lt (R / t) one_lt_two; ⟨k, hk.le⟩
    classical
    let k := Nat.find hex
    have hk_spec : R / t ≤ (2 : ℝ) ^ k := Nat.find_spec hex
    refine ⟨k, ?_, ?_⟩
    · rw [zpow_neg, zpow_natCast, inv_mul_eq_div, div_le_iff₀ (by positivity)]
      rwa [div_le_iff₀ ht0, mul_comm] at hk_spec
    · rcases eq_or_ne k 0 with h0 | hne
      · simpa [h0] using ht2R
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
        have hmin : (2 : ℝ) ^ j < R / t := not_le.mp (Nat.find_min hex (by omega : j < k))
        rw [hj, Nat.cast_add_one, show (1 : ℤ) - ((j : ℤ) + 1) = -(j : ℤ) by ring,
          zpow_neg, zpow_natCast, inv_mul_eq_div, lt_div_iff₀ (by positivity)]
        rwa [lt_div_iff₀ ht0, mul_comm] at hmin

private lemma pairwise_disjoint_Ico_dyadic {R : ℝ} (hR : 0 < R) :
    Pairwise (Function.onFun Disjoint
      (fun k : ℕ ↦ Set.Ico ((2 : ℝ) ^ (-(k : ℤ)) * R) ((2 : ℝ) ^ (1 - (k : ℤ)) * R))) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  refine disjoint_left.mpr fun t hti htj ↦ ?_
  have hpow : (2 : ℝ) ^ (1 - (j : ℤ)) * R ≤ (2 : ℝ) ^ (-(i : ℤ)) * R :=
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two (by omega)) hR.le
  linarith [hti.1, htj.2]

private lemma setLIntegral_ball_rieszOne_le_maximalFunction {X E : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [ENorm E]
    {μ : Measure X} {n Cμ δ : ℝ} (hμ : HasBallGrowth μ n) (hn : 1 ≤ n) (hCμ : 0 < Cμ)
    (hball : ∀ (a : X) ⦃r : ℝ⦄, 0 < r → μ (Metric.ball a r) ≤ ENNReal.ofReal (Cμ * r ^ n))
    (hδ : 0 < δ) (f : X → E) (x : X) :
    ∫⁻ y in Metric.ball x δ, ENNReal.ofReal (dist x y) ^ (1 - n) * ‖f y‖ₑ ∂μ ≤
      ENNReal.ofReal ((2 : ℝ) ^ n * Cμ * δ) * TauCeti.maximalFunction μ f x := by
  have hnull : (Metric.ball x δ \ {y : X | dist x y = 0} : Set X) =ᵐ[μ] Metric.ball x δ :=
    sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (hμ.measure_dist_eq_zero x))
  have hshell : ∀ k : ℕ,
      ∫⁻ y in Metric.ball x ((2 : ℝ) ^ (-(k : ℤ)) * δ) \
          Metric.ball x ((2 : ℝ) ^ (-(k : ℤ)) * δ / 2),
        ENNReal.ofReal (dist x y) ^ (1 - n) * ‖f y‖ₑ ∂μ ≤
      (ENNReal.ofReal ((2 : ℝ) ^ (n - 1) * Cμ * δ) * TauCeti.maximalFunction μ f x) *
        ENNReal.ofReal (1 / 2) ^ k := by
    intro k
    set rk : ℝ := (2 : ℝ) ^ (-(k : ℤ)) * δ with hrk_def
    have hrk : 0 < rk := mul_pos (zpow_pos zero_lt_two _) hδ
    calc ∫⁻ y in Metric.ball x rk \ Metric.ball x (rk / 2),
            ENNReal.ofReal (dist x y) ^ (1 - n) * ‖f y‖ₑ ∂μ
        ≤ ENNReal.ofReal ((2 : ℝ) ^ (n - 1) * rk ^ (1 - n)) *
            (ENNReal.ofReal (Cμ * rk ^ n) * TauCeti.maximalFunction μ f x) :=
          (setLIntegral_annulus_rieszOne_le hn hrk f x).trans (mul_le_mul_right
            ((hμ.setLIntegral_ball_le_maximalFunction f x hrk).trans
              (mul_le_mul_left (hball x hrk) _)) _)
      _ = (ENNReal.ofReal ((2 : ℝ) ^ (n - 1) * Cμ * δ) * TauCeti.maximalFunction μ f x) *
            ENNReal.ofReal (1 / 2) ^ k := by
          have hrk_pow : (2 : ℝ) ^ (-(k : ℤ)) = (1 / 2 : ℝ) ^ k := by
            rw [zpow_neg, zpow_natCast, one_div, inv_pow]
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            mul_right_comm _ (TauCeti.maximalFunction μ f x),
            ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          have hrk_comb : rk ^ (1 - n) * rk ^ n = rk := by
            rw [← Real.rpow_add hrk, sub_add_cancel, Real.rpow_one]
          calc (2 : ℝ) ^ (n - 1) * rk ^ (1 - n) * (Cμ * rk ^ n)
              = (2 : ℝ) ^ (n - 1) * Cμ * (rk ^ (1 - n) * rk ^ n) := by ring
            _ = (2 : ℝ) ^ (n - 1) * Cμ * δ * (1 / 2 : ℝ) ^ k := by
                rw [hrk_comb, hrk_def, hrk_pow]; ring
  have hgeom : (1 - ENNReal.ofReal (1 / 2))⁻¹ = ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num),
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  calc ∫⁻ y in Metric.ball x δ, ENNReal.ofReal (dist x y) ^ (1 - n) * ‖f y‖ₑ ∂μ
      = ∫⁻ y in ⋃ k : ℕ, Metric.ball x ((2 : ℝ) ^ (-(k : ℤ)) * δ) \
            Metric.ball x ((2 : ℝ) ^ (-(k : ℤ)) * δ / 2),
          ENNReal.ofReal (dist x y) ^ (1 - n) * ‖f y‖ₑ ∂μ := by
        rw [← setLIntegral_congr hnull, ball_diff_dist_zero_eq_iUnion x hδ]
    _ ≤ ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (n - 1) * Cμ * δ) *
          TauCeti.maximalFunction μ f x) * ENNReal.ofReal (1 / 2) ^ k :=
        (lintegral_iUnion_le _ _).trans (tsum_le_tsum hshell)
    _ = ENNReal.ofReal ((2 : ℝ) ^ n * Cμ * δ) * TauCeti.maximalFunction μ f x := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hgeom,
          mul_right_comm _ (TauCeti.maximalFunction μ f x), ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have h2n : (2 : ℝ) ^ (n - 1) * 2 = (2 : ℝ) ^ n := by
          rw [← Real.rpow_add_one two_ne_zero, sub_add_cancel]
        calc (2 : ℝ) ^ (n - 1) * Cμ * δ * 2 = ((2 : ℝ) ^ (n - 1) * 2) * Cμ * δ := by ring
          _ = (2 : ℝ) ^ n * Cμ * δ := by rw [h2n]

private lemma ofReal_half_mul_le_setLIntegral_Ioc {φ : ℝ → ℝ} {C₁ a b : ℝ}
    (hC₁ : 0 < C₁) (ha : 0 < a) (hφb : 0 < φ b)
    (hdec : ∀ ⦃r s : ℝ⦄, 0 < r → r ≤ s → φ s ≤ C₁ * φ r) :
    ENNReal.ofReal ((b - a) * φ b) ≤
      ENNReal.ofReal C₁ * ∫⁻ t in Set.Ioc a b, ENNReal.ofReal (φ t) ∂volume := by
  calc ENNReal.ofReal ((b - a) * φ b)
      = ∫⁻ _ in Set.Ioc a b, ENNReal.ofReal (φ b) ∂volume := by
        rw [setLIntegral_const, Real.volume_Ioc, mul_comm, ENNReal.ofReal_mul hφb.le]
    _ ≤ ∫⁻ t in Set.Ioc a b, ENNReal.ofReal C₁ * ENNReal.ofReal (φ t) ∂volume :=
        setLIntegral_mono' measurableSet_Ioc fun _ ht ↦ by
          rw [← ENNReal.ofReal_mul hC₁.le]
          exact ENNReal.ofReal_le_ofReal (hdec (ha.trans ht.1) ht.2)
    _ = ENNReal.ofReal C₁ * ∫⁻ t in Set.Ioc a b, ENNReal.ofReal (φ t) ∂volume :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private lemma setLIntegral_compl_ball_rieszOne_le_eGenMorreySeminorm {X E : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SeminormedAddCommGroup E] {μ : Measure X} {n p Cμ C₁ δ : ℝ} {φ : ℝ → ℝ}
    (hn : 1 ≤ n) (hφ : IsMorreyWeight n p φ) (hCμ : 0 < Cμ) (hC₁ : 0 < C₁)
    (hball : ∀ (a : X) ⦃r : ℝ⦄, 0 < r → μ (Metric.ball a r) ≤ ENNReal.ofReal (Cμ * r ^ n))
    (hdec : ∀ ⦃r s : ℝ⦄, 0 < r → r ≤ s → φ s ≤ C₁ * φ r)
    (hδ : 0 < δ) {f : X → E} (hf : AEStronglyMeasurable f μ) (x : X) :
    ∫⁻ y in (Metric.ball x δ)ᶜ, ENNReal.ofReal (dist x y) ^ (1 - n) * ‖f y‖ₑ ∂μ ≤
      ENNReal.ofReal ((2 : ℝ) ^ n * C₁ * Cμ ^ (1 - 1 / p)) * eGenMorreySeminorm n p φ μ f *
        ∫⁻ t in Set.Ioi δ, ENNReal.ofReal (φ t) ∂volume := by
  have hshell : ∀ k : ℕ,
      ∫⁻ y in Metric.ball x ((2 : ℝ) ^ (k + 1) * δ) \
          Metric.ball x ((2 : ℝ) ^ (k + 1) * δ / 2),
        ENNReal.ofReal (dist x y) ^ (1 - n) * ‖f y‖ₑ ∂μ ≤
      (ENNReal.ofReal ((2 : ℝ) ^ n * C₁ * Cμ ^ (1 - 1 / p)) * eGenMorreySeminorm n p φ μ f) *
        ∫⁻ t in Set.Ioc ((2 : ℝ) ^ k * δ) ((2 : ℝ) ^ (k + 1) * δ),
          ENNReal.ofReal (φ t) ∂volume := by
    intro k
    set Rk : ℝ := (2 : ℝ) ^ (k + 1) * δ with hRk_def
    have hRk : 0 < Rk := mul_pos (by positivity) hδ
    have hak : 0 < (2 : ℝ) ^ k * δ := mul_pos (by positivity) hδ
    have hdiff : Rk - (2 : ℝ) ^ k * δ = Rk / 2 := by rw [hRk_def, pow_succ]; ring
    have hφ_int := ofReal_half_mul_le_setLIntegral_Ioc hC₁ hak (hφ.pos hRk) hdec
    rw [hdiff] at hφ_int
    refine (setLIntegral_annulus_rieszOne_le_morrey_term hn hφ.one_le_p hCμ hRk (hφ.pos hRk)
      (hball x hRk) hf).trans ((mul_le_mul_right hφ_int _).trans_eq ?_)
    rw [← mul_assoc, mul_right_comm _ (eGenMorreySeminorm n p φ μ f) (ENNReal.ofReal C₁),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 3; ring
  calc ∫⁻ y in (Metric.ball x δ)ᶜ, ENNReal.ofReal (dist x y) ^ (1 - n) * ‖f y‖ₑ ∂μ
      = ∫⁻ y in ⋃ k : ℕ, Metric.ball x ((2 : ℝ) ^ (k + 1) * δ) \
            Metric.ball x ((2 : ℝ) ^ (k + 1) * δ / 2),
          ENNReal.ofReal (dist x y) ^ (1 - n) * ‖f y‖ₑ ∂μ := by rw [compl_ball_eq_iUnion x hδ]
    _ ≤ ∑' k : ℕ,
          (ENNReal.ofReal ((2 : ℝ) ^ n * C₁ * Cμ ^ (1 - 1 / p)) * eGenMorreySeminorm n p φ μ f) *
            ∫⁻ t in Set.Ioc ((2 : ℝ) ^ k * δ) ((2 : ℝ) ^ (k + 1) * δ),
              ENNReal.ofReal (φ t) ∂volume :=
        (lintegral_iUnion_le _ _).trans (tsum_le_tsum hshell)
    _ = ENNReal.ofReal ((2 : ℝ) ^ n * C₁ * Cμ ^ (1 - 1 / p)) * eGenMorreySeminorm n p φ μ f *
          ∫⁻ t in Set.Ioi δ, ENNReal.ofReal (φ t) ∂volume := by
        rw [ENNReal.tsum_mul_left,
          ← lintegral_iUnion (fun _ ↦ measurableSet_Ioc) (pairwise_disjoint_Ioc_dyadic hδ),
          iUnion_Ioc_dyadic_eq_Ioi hδ]

private lemma metricRieszPotential_one_eq_zero_of_forall_ball_eq_zero {X E : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [ENorm E]
    {μ : Measure X} {n : ℝ} (hμ : HasBallGrowth μ n) (hn : 1 ≤ n) {f : X → E} {x : X}
    (hzero : ∀ r > 0, ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂μ = 0) :
    metricRieszPotential μ n 1 f x = 0 := by
  have hnull : (Metric.ball x 1 \ {y : X | dist x y = 0} : Set X) =ᵐ[μ] Metric.ball x 1 :=
    sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (hμ.measure_dist_eq_zero x))
  have hin : ∫⁻ y in Metric.ball x 1, ENNReal.ofReal (dist x y) ^ (1 - n) * ‖f y‖ₑ ∂μ = 0 := by
    refine le_antisymm ?_ zero_le
    rw [← setLIntegral_congr hnull, ball_diff_dist_zero_eq_iUnion x zero_lt_one]
    refine (lintegral_iUnion_le _ _).trans (tsum_eq_zero_iff.mpr fun k ↦ ?_).le
    refine le_antisymm ((setLIntegral_annulus_rieszOne_le hn (by positivity) f x).trans ?_) zero_le
    rw [hzero _ (by positivity), mul_zero]
  have hout : ∫⁻ y in (Metric.ball x 1)ᶜ,
      ENNReal.ofReal (dist x y) ^ (1 - n) * ‖f y‖ₑ ∂μ = 0 := by
    refine le_antisymm ?_ zero_le
    rw [compl_ball_eq_iUnion x zero_lt_one]
    refine (lintegral_iUnion_le _ _).trans (tsum_eq_zero_iff.mpr fun k ↦ ?_).le
    refine le_antisymm ((setLIntegral_annulus_rieszOne_le hn (by positivity) f x).trans ?_) zero_le
    rw [hzero _ (by positivity), mul_zero]
  rw [metricRieszPotential_apply, ← lintegral_add_compl _ measurableSet_ball, hin, hout, add_zero]

end PrivateHelpers

/-! ### 3. Hedberg's Pointwise Inequality in Generalized Morrey Spaces -/

section Hedberg

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SeminormedAddCommGroup E]

/-- **Hedberg's pointwise inequality in generalized Morrey spaces (extended-real tail form)**:
under upper $n$-ball growth `HasBallGrowth μ n`, $\phi \in \mathcal{G}_{n,p}$, `0 ≤ lam < n - 1`,
and the measurability-free extended-real tail bound
`∫⁻ t in Set.Ioi r, ENNReal.ofReal (φ t) ∂volume ≤ ENNReal.ofReal (Cφ * r ^ (lam + 1 - n))`,
there exists `C > 0` such that every `μ`-a.e. strongly measurable `f : X → E` satisfies
`metricRieszPotential μ n 1 f x ≤ ENNReal.ofReal C * (maximalFunction μ f x) ^ (1 - 1 / (n - lam)) *
(eGenMorreySeminorm n p φ μ f) ^ (1 / (n - lam))` at every `x : X`. -/
theorem exists_metricRieszPotential_one_le_genMorrey_hedberg_lintegral
    {μ : Measure X} {n p lam : ℝ} {φ : ℝ → ℝ}
    (hμ : HasBallGrowth μ n) (hφ : IsMorreyWeight n p φ)
    (hlam₀ : 0 ≤ lam) (hlam : lam < n - 1)
    (htail : ∃ Cφ > 0, ∀ r > 0,
      ∫⁻ t in Set.Ioi r, ENNReal.ofReal (φ t) ∂volume ≤
        ENNReal.ofReal (Cφ * r ^ (lam + 1 - n))) :
    ∃ C > 0, ∀ (f : X → E), AEStronglyMeasurable f μ → ∀ x : X,
      metricRieszPotential μ n 1 f x ≤
        ENNReal.ofReal C * (TauCeti.maximalFunction μ f x) ^ (1 - 1 / (n - lam)) *
          (eGenMorreySeminorm n p φ μ f) ^ (1 / (n - lam)) := by
  obtain ⟨Cμ, hCμ, hball⟩ := hμ.exists_bound
  obtain ⟨C₁, hC₁, hdec⟩ := hφ.almostDecreasing
  obtain ⟨Cφ, _, hφ_tail⟩ := htail
  have hn1 : 1 < n := by linarith
  have hnlam : 1 < n - lam := by linarith
  have hnlam0 : 0 < n - lam := zero_lt_one.trans hnlam
  set θ : ℝ := 1 / (n - lam) with hθ_def
  have hθ0 : 0 < θ := one_div_pos.mpr hnlam0
  have hθ1 : 0 < 1 - θ := sub_pos.mpr (by rw [hθ_def]; exact (div_lt_one hnlam0).mpr hnlam)
  let K : ℝ := (2 : ℝ) ^ n * max Cμ (C₁ * Cμ ^ (1 - 1 / p) * Cφ)
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos zero_lt_two n) (lt_max_of_lt_left hCμ)
  let C : ℝ := 2 * K
  have hC : 0 < C := mul_pos zero_lt_two hK
  have hC_ne : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  refine ⟨C, hC, fun f hf x ↦ ?_⟩
  set M : ℝ≥0∞ := TauCeti.maximalFunction μ f x
  set N : ℝ≥0∞ := eGenMorreySeminorm n p φ μ f
  rcases eq_or_ne M 0 with hM0 | hM0
  · rw [metricRieszPotential_one_eq_zero_of_forall_ball_eq_zero hμ hn1.le fun r hr ↦
      le_antisymm ((hμ.setLIntegral_ball_le_maximalFunction f x hr).trans_eq
        (by rw [show TauCeti.maximalFunction μ f x = 0 from hM0, mul_zero])) zero_le]
    exact zero_le
  have hMθ : M ^ (1 - θ) ≠ 0 := by
    rw [Ne, ENNReal.rpow_eq_zero_iff]; rintro (⟨hm, _⟩ | ⟨_, hneg⟩) <;> [exact hM0 hm; linarith]
  rcases eq_or_ne N ⊤ with hNtop | hNtop
  · rw [hNtop, ENNReal.top_rpow_of_pos hθ0, ENNReal.mul_top (mul_ne_zero hC_ne hMθ)]; exact le_top
  rcases eq_or_ne N 0 with hN0 | hN0
  · rw [metricRieszPotential_one_eq_zero_of_forall_ball_eq_zero hμ hn1.le fun r hr ↦
      le_antisymm ((setLIntegral_enorm_ball_le_eGenMorreySeminorm hφ.one_le_p hCμ hr (hφ.pos hr)
        (hball x hr) hf).trans_eq
        (by rw [show eGenMorreySeminorm n p φ μ f = 0 from hN0, mul_zero])) zero_le]
    exact zero_le
  rcases eq_or_ne M ⊤ with hMtop | hMtop
  · have hNθ : N ^ θ ≠ 0 := by
      rw [Ne, ENNReal.rpow_eq_zero_iff]; rintro (⟨hn, _⟩ | ⟨_, hneg⟩) <;> [exact hN0 hn; linarith]
    rw [hMtop, ENNReal.top_rpow_of_pos hθ1, ENNReal.mul_top hC_ne, ENNReal.top_mul hNθ]
    exact le_top
  have hm : 0 < M.toReal := ENNReal.toReal_pos hM0 hMtop
  have hv : 0 < N.toReal := ENNReal.toReal_pos hN0 hNtop
  set δ : ℝ := (N.toReal / M.toReal) ^ θ with hδ_def
  have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos hv hm) _
  have hin : ∫⁻ y in Metric.ball x δ, ENNReal.ofReal (dist x y) ^ (1 - n) * ‖f y‖ₑ ∂μ ≤
      ENNReal.ofReal (K * (δ * M.toReal)) := by
    refine (setLIntegral_ball_rieszOne_le_maximalFunction hμ hn1.le hCμ hball hδ f x).trans ?_
    rw [show TauCeti.maximalFunction μ f x = ENNReal.ofReal M.toReal from
      (ENNReal.ofReal_toReal hMtop).symm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc ((2 : ℝ) ^ n * Cμ)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) (by positivity)
  have hout : ∫⁻ y in (Metric.ball x δ)ᶜ, ENNReal.ofReal (dist x y) ^ (1 - n) * ‖f y‖ₑ ∂μ ≤
      ENNReal.ofReal (K * (δ ^ (lam + 1 - n) * N.toReal)) := by
    refine (setLIntegral_compl_ball_rieszOne_le_eGenMorreySeminorm hn1.le hφ hCμ hC₁ hball hdec hδ
      hf x).trans ((mul_le_mul_right (hφ_tail δ hδ) _).trans ?_)
    rw [show eGenMorreySeminorm n p φ μ f = ENNReal.ofReal N.toReal from
      (ENNReal.ofReal_toReal hNtop).symm,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (2 : ℝ) ^ n * C₁ * Cμ ^ (1 - 1 / p) * N.toReal * (Cφ * δ ^ (lam + 1 - n))
        = (2 : ℝ) ^ n * (C₁ * Cμ ^ (1 - 1 / p) * Cφ) * (δ ^ (lam + 1 - n) * N.toReal) := by ring
      _ ≤ K * (δ ^ (lam + 1 - n) * N.toReal) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) (by positivity)
  have hbal1 : δ * M.toReal = M.toReal ^ (1 - θ) * N.toReal ^ θ := by
    rw [hδ_def, Real.div_rpow hv.le hm.le, Real.rpow_sub hm, Real.rpow_one]
    field_simp [hm.ne']
  have hbal2 : δ ^ (lam + 1 - n) * N.toReal = M.toReal ^ (1 - θ) * N.toReal ^ θ := by
    have hexp : θ * (lam + 1 - n) = θ - 1 := by
      rw [hθ_def, show lam + 1 - n = 1 - (n - lam) by ring]; field_simp [hnlam0.ne']
    rw [← hbal1]; nth_rw 1 [hδ_def]
    rw [← Real.rpow_mul (div_nonneg hv.le hm.le), hexp,
      Real.rpow_sub_one (div_pos hv hm).ne', ← hδ_def]
    field_simp [hm.ne', hv.ne']
  calc metricRieszPotential μ n 1 f x
      = (∫⁻ y in Metric.ball x δ, ENNReal.ofReal (dist x y) ^ (1 - n) * ‖f y‖ₑ ∂μ) +
          ∫⁻ y in (Metric.ball x δ)ᶜ, ENNReal.ofReal (dist x y) ^ (1 - n) * ‖f y‖ₑ ∂μ := by
        rw [metricRieszPotential_apply, ← lintegral_add_compl _ measurableSet_ball]
    _ ≤ ENNReal.ofReal (K * (δ * M.toReal)) +
          ENNReal.ofReal (K * (δ ^ (lam + 1 - n) * N.toReal)) := add_le_add hin hout
    _ = ENNReal.ofReal (C * M.toReal ^ (1 - θ) * N.toReal ^ θ) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), hbal1, hbal2]
        congr 1; dsimp only [C]; ring
    _ = ENNReal.ofReal C * M ^ (1 - θ) * N ^ θ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC.le,
          ← ENNReal.ofReal_rpow_of_pos hm, ← ENNReal.ofReal_rpow_of_pos hv,
          ENNReal.ofReal_toReal hMtop, ENNReal.ofReal_toReal hNtop]

/-- **Hedberg's pointwise inequality in generalized Morrey spaces (Bochner tail form)**:
under `HasBallGrowth μ n`, `IsMorreyWeight n p φ`, `0 ≤ lam < n - 1`, and Bochner tail decay
`∫ t in Set.Ioi r, φ t ∂volume ≤ Cφ * r ^ (lam + 1 - n)`, there exists `C > 0` such that every
`f` in `MemGenMorrey n p φ μ` satisfies
`metricRieszPotential μ n 1 f x ≤ ENNReal.ofReal C * (maximalFunction μ f x) ^ (1 - 1 / (n - lam)) *
(ENNReal.ofReal (genMorreySeminorm n p φ μ f)) ^ (1 / (n - lam))`. -/
theorem exists_metricRieszPotential_one_le_genMorrey_hedberg
    {μ : Measure X} {n p lam : ℝ} {φ : ℝ → ℝ}
    (hμ : HasBallGrowth μ n) (hφ : IsMorreyWeight n p φ)
    (hlam₀ : 0 ≤ lam) (hlam : lam < n - 1)
    (htail : ∃ Cφ > 0, ∀ r > 0,
      IntegrableOn φ (Set.Ioi r) volume ∧
        ∫ t in Set.Ioi r, φ t ∂volume ≤ Cφ * r ^ (lam + 1 - n)) :
    ∃ C > 0, ∀ (f : X → E), MemGenMorrey n p φ μ f → ∀ x : X,
      metricRieszPotential μ n 1 f x ≤
        ENNReal.ofReal C * (TauCeti.maximalFunction μ f x) ^ (1 - 1 / (n - lam)) *
          (ENNReal.ofReal (genMorreySeminorm n p φ μ f)) ^ (1 / (n - lam)) := by
  obtain ⟨Cφ, hCφ, hφ_tail⟩ := htail
  have htail_lin : ∃ Cφ > 0, ∀ r > 0,
      ∫⁻ t in Set.Ioi r, ENNReal.ofReal (φ t) ∂volume ≤
        ENNReal.ofReal (Cφ * r ^ (lam + 1 - n)) :=
    ⟨Cφ, hCφ, fun r hr ↦ by
      obtain ⟨hint, hle⟩ := hφ_tail r hr
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht ↦ (hφ.pos (hr.trans ht)).le)]
      exact ENNReal.ofReal_le_ofReal hle⟩
  obtain ⟨C, hC, hhed⟩ :=
    exists_metricRieszPotential_one_le_genMorrey_hedberg_lintegral
      (E := E) hμ hφ hlam₀ hlam htail_lin
  refine ⟨C, hC, fun f hf x ↦ ?_⟩
  rw [genMorreySeminorm_def, ENNReal.ofReal_toReal (memGenMorrey_iff.mp hf).2.ne]
  exact hhed f (memGenMorrey_iff.mp hf).1 x

end Hedberg

section BochnerHedberg

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- **Signed Bochner Riesz-1 Hedberg inequality in generalized Morrey spaces**: for `f : X → ℝ` in
`MemGenMorrey n p φ μ` at any point `x : X` with `TauCeti.maximalFunction μ f x < ⊤`, the Riesz-1
integrand `y ↦ dist x y ^ (1 - n) * f y` is `μ`-integrable and `|metricRieszBochner μ n 1 f x|`
satisfies Hedberg's geometric-mean bound. -/
theorem exists_metricRieszBochner_one_le_genMorrey_hedberg
    {μ : Measure X} {n p lam : ℝ} {φ : ℝ → ℝ}
    (hμ : HasBallGrowth μ n) (hφ : IsMorreyWeight n p φ)
    (hlam₀ : 0 ≤ lam) (hlam : lam < n - 1)
    (htail : ∃ Cφ > 0, ∀ r > 0,
      IntegrableOn φ (Set.Ioi r) volume ∧
        ∫ t in Set.Ioi r, φ t ∂volume ≤ Cφ * r ^ (lam + 1 - n)) :
    ∃ C > 0, ∀ (f : X → ℝ), MemGenMorrey n p φ μ f → ∀ x : X,
      TauCeti.maximalFunction μ f x < ⊤ →
        Integrable (fun y ↦ dist x y ^ (1 - n) * f y) μ ∧
          |metricRieszBochner μ n 1 f x| ≤
            C * (TauCeti.maximalFunction μ f x).toReal ^ (1 - 1 / (n - lam)) *
              genMorreySeminorm n p φ μ f ^ (1 / (n - lam)) := by
  obtain ⟨C, hC, hhed⟩ :=
    exists_metricRieszPotential_one_le_genMorrey_hedberg (E := ℝ) hμ hφ hlam₀ hlam htail
  have hn1 : 1 < n := by linarith
  have hnlam : 1 < n - lam := by linarith
  have hnlam0 : 0 < n - lam := zero_lt_one.trans hnlam
  have hθ0 : 0 ≤ 1 / (n - lam) := (one_div_pos.mpr hnlam0).le
  have hθ1 : 0 ≤ 1 - 1 / (n - lam) := (sub_pos.mpr ((div_lt_one hnlam0).mpr hnlam)).le
  refine ⟨C, hC, fun f hf x hM ↦ ?_⟩
  have hRHS_nonneg :
      0 ≤ C * (TauCeti.maximalFunction μ f x).toReal ^ (1 - 1 / (n - lam)) *
        genMorreySeminorm n p φ μ f ^ (1 / (n - lam)) :=
    mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg ENNReal.toReal_nonneg _))
      (Real.rpow_nonneg (genMorreySeminorm_nonneg n p φ μ f) _)
  have hRHS_eq :
      ENNReal.ofReal C * (TauCeti.maximalFunction μ f x) ^ (1 - 1 / (n - lam)) *
        (ENNReal.ofReal (genMorreySeminorm n p φ μ f)) ^ (1 / (n - lam)) =
      ENNReal.ofReal (C * (TauCeti.maximalFunction μ f x).toReal ^ (1 - 1 / (n - lam)) *
        genMorreySeminorm n p φ μ f ^ (1 / (n - lam))) := by
    nth_rw 1 [← ENNReal.ofReal_toReal hM.ne]
    rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hθ1,
      ENNReal.ofReal_rpow_of_nonneg (genMorreySeminorm_nonneg n p φ μ f) hθ0,
      ← ENNReal.ofReal_mul hC.le,
      ← ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg ENNReal.toReal_nonneg _))]
  have hpot_le : metricRieszPotential μ n 1 f x ≤
      ENNReal.ofReal (C * (TauCeti.maximalFunction μ f x).toReal ^ (1 - 1 / (n - lam)) *
        genMorreySeminorm n p φ μ f ^ (1 / (n - lam))) := (hhed f hf x).trans_eq hRHS_eq
  have hker_le : ∀ y : X,
      ‖dist x y ^ (1 - n) * f y‖ₑ ≤ ENNReal.ofReal (dist x y) ^ (1 - n) * ‖f y‖ₑ := fun y ↦ by
    simpa [eNorm_mul] using enorm_dist_rpow_one_sub_mul_le hn1 f x y
  have hint : Integrable (fun y ↦ dist x y ^ (1 - n) * f y) μ :=
    ⟨((continuous_const.dist continuous_id).measurable.pow_const (1 - n)).aestronglyMeasurable.mul
      (memGenMorrey_iff.mp hf).1, hasFiniteIntegral_iff_eNorm.mpr <|
        (lintegral_mono hker_le).trans_lt (hpot_le.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff hRHS_nonneg).mp ?_⟩
  rw [← Real.eNorm_eq_ofReal_abs]
  exact (enorm_metricRieszBochner_le μ n 1 f x).trans hpot_le

end BochnerHedberg

/-! ### 4. Power-Weight and Classical Morrey Space Instantiations -/

section PowerWeight

/-- **Power-weight instantiation for Hedberg's Morrey inequality**: for `0 < n`, `1 ≤ p`, and
`-n / p ≤ β < -1`, the power profile `r ↦ r ^ β` belongs to `IsMorreyWeight n p` and satisfies
exact Bochner tail decay with scale parameter `lam = n + β ∈ [0, n - 1)`. -/
theorem isMorreyWeight_and_tail_rpow {n p β : ℝ} (hn : 0 < n) (hp : 1 ≤ p)
    (hβ_lo : -n / p ≤ β) (hβ_hi : β < -1) :
    0 ≤ n + β ∧ n + β < n - 1 ∧
      IsMorreyWeight n p (fun r ↦ r ^ β) ∧
      ∀ r : ℝ, 0 < r → IntegrableOn (fun t ↦ t ^ β) (Set.Ioi r) volume ∧
        ∫ t in Set.Ioi r, t ^ β ∂volume = (-(β + 1))⁻¹ * r ^ ((n + β) + 1 - n) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hpβ_lo : -n ≤ p * β := by rwa [div_le_iff₀ hp_pos, mul_comm] at hβ_lo
  have hβ_lo_n : -n ≤ β :=
    (show -n ≤ -n / p by rw [neg_div, neg_le_neg_iff]; exact div_le_self hn.le hp).trans hβ_lo
  have hweight : IsMorreyWeight n p (fun r ↦ r ^ β) := by
    have hw := isMorreyWeight_rpow hn hp (lam := n + p * β) (by linarith) (by nlinarith)
    have hfun : (fun r : ℝ ↦ r ^ ((n + p * β - n) / p)) = (fun r : ℝ ↦ r ^ β) := by
      ext r; congr 1; field_simp [hp_pos.ne']; ring
    rwa [hfun] at hw
  refine ⟨by linarith, by linarith, hweight, fun r hr ↦ ⟨integrableOn_Ioi_rpow_of_lt hβ_hi hr, ?_⟩⟩
  rw [integral_Ioi_rpow_of_lt hβ_hi hr, show (n + β) + 1 - n = β + 1 by ring]
  have hne : β + 1 ≠ 0 := by linarith
  field_simp [hne]

/-- **Classical Morrey power-weight instantiation**: for `0 < n`, `1 ≤ p`, `0 ≤ μ_exp`, and
`μ_exp < n - p`, the classical Morrey profile `φ r = r ^ ((μ_exp - n) / p)` satisfies
`IsMorreyWeight n p φ` and the Bochner tail bound with `lam = n + (μ_exp - n) / p ∈ [0, n - 1)`. -/
theorem isMorreyWeight_and_tail_classical_rpow {n p μ_exp : ℝ} (hn : 0 < n) (hp : 1 ≤ p)
    (hμ₀ : 0 ≤ μ_exp) (hμ_hi : μ_exp < n - p) :
    let β := (μ_exp - n) / p
    0 ≤ n + β ∧ n + β < n - 1 ∧
      IsMorreyWeight n p (fun r ↦ r ^ β) ∧
      ∃ Cφ : ℝ, 0 < Cφ ∧ ∀ r : ℝ, 0 < r →
        IntegrableOn (fun t ↦ t ^ β) (Set.Ioi r) volume ∧
          ∫ t in Set.Ioi r, t ^ β ∂volume ≤ Cφ * r ^ ((n + β) + 1 - n) := by
  intro β
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hβ_lo : -n / p ≤ β := div_le_div_of_nonneg_right (by linarith) hp_pos.le
  have hβ_hi : β < -1 := (div_lt_iff₀ hp_pos).mpr (by linarith)
  obtain ⟨hlam0, hlam1, hw, htail⟩ := isMorreyWeight_and_tail_rpow hn hp hβ_lo hβ_hi
  exact ⟨hlam0, hlam1, hw, (-(β + 1))⁻¹, inv_pos.mpr (by linarith), fun r hr ↦
    ⟨(htail r hr).1, (htail r hr).2.le⟩⟩

/-- **Adams–Hedberg pointwise inequality in classical Morrey spaces**: under `HasBallGrowth μ n`,
`1 ≤ p`, `0 ≤ μ_exp`, and `μ_exp < n - p`, there exists `C > 0` such that for every `μ`-a.e.
strongly measurable `f : X → E` and `x : X`,
`metricRieszPotential μ n 1 f x ≤ ENNReal.ofReal C *
  (maximalFunction μ f x) ^ (1 - p / (n - μ_exp)) *
  (eGenMorreySeminorm n p (fun r ↦ r ^ ((μ_exp - n) / p)) μ f) ^ (p / (n - μ_exp))`. -/
theorem exists_metricRieszPotential_one_le_classical_morrey_hedberg
    {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SeminormedAddCommGroup E] {μ : Measure X} {n p μ_exp : ℝ}
    (hμ : HasBallGrowth μ n) (hp : 1 ≤ p) (hμ₀ : 0 ≤ μ_exp) (hμ_hi : μ_exp < n - p) :
    ∃ C > 0, ∀ (f : X → E), AEStronglyMeasurable f μ → ∀ x : X,
      metricRieszPotential μ n 1 f x ≤
        ENNReal.ofReal C * (TauCeti.maximalFunction μ f x) ^ (1 - p / (n - μ_exp)) *
          (eGenMorreySeminorm n p (fun r ↦ r ^ ((μ_exp - n) / p)) μ f) ^ (p / (n - μ_exp)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hsub_pos : 0 < n - μ_exp := by linarith
  obtain ⟨hlam0, hlam1, hw, Cφ, hCφ, htail⟩ :=
    isMorreyWeight_and_tail_classical_rpow hμ.n_pos hp hμ₀ hμ_hi
  have htail_lin : ∃ Cφ > 0, ∀ r > 0,
      ∫⁻ t in Set.Ioi r, ENNReal.ofReal (t ^ ((μ_exp - n) / p)) ∂volume ≤
        ENNReal.ofReal (Cφ * r ^ ((n + (μ_exp - n) / p) + 1 - n)) :=
    ⟨Cφ, hCφ, fun r hr ↦ by
      obtain ⟨hint, hle⟩ := htail r hr
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht ↦
          (Real.rpow_pos_of_pos (hr.trans ht) _).le)]
      exact ENNReal.ofReal_le_ofReal hle⟩
  obtain ⟨C, hC, hhed⟩ :=
    exists_metricRieszPotential_one_le_genMorrey_hedberg_lintegral
      (E := E) hμ hw hlam0 hlam1 htail_lin
  have hexp : 1 / (n - (n + (μ_exp - n) / p)) = p / (n - μ_exp) := by
    field_simp [hp_pos.ne', hsub_pos.ne']; ring
  exact ⟨C, hC, fun f hf x ↦ by simpa only [hexp] using hhed f hf x⟩

end PowerWeight

/-! ### 5. Local Kato–Morrey Small-Ball Riesz Bound and Small-Scale Vanishing -/

section KatoGenMorrey

private lemma ofReal_mul_le_setLIntegral_Ico {φ : ℝ → ℝ} {C₁ a b : ℝ}
    (hC₁ : 0 < C₁) (ha : 0 < a) (hφb : 0 < φ b)
    (hdec : ∀ ⦃r s : ℝ⦄, 0 < r → r ≤ s → φ s ≤ C₁ * φ r) :
    ENNReal.ofReal ((b - a) * φ b) ≤
      ENNReal.ofReal C₁ * ∫⁻ t in Set.Ico a b, ENNReal.ofReal (φ t) ∂volume := by
  calc ENNReal.ofReal ((b - a) * φ b)
      = ∫⁻ _ in Set.Ico a b, ENNReal.ofReal (φ b) ∂volume := by
        rw [setLIntegral_const, Real.volume_Ico, mul_comm, ENNReal.ofReal_mul hφb.le]
    _ ≤ ∫⁻ t in Set.Ico a b, ENNReal.ofReal C₁ * ENNReal.ofReal (φ t) ∂volume :=
        setLIntegral_mono' measurableSet_Ico fun _ ht ↦ by
          rw [← ENNReal.ofReal_mul hC₁.le]
          exact ENNReal.ofReal_le_ofReal (hdec (ha.trans_le ht.1) ht.2.le)
    _ = ENNReal.ofReal C₁ * ∫⁻ t in Set.Ico a b, ENNReal.ofReal (φ t) ∂volume :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SeminormedAddCommGroup E]

/-- **Local Kato–Morrey small-ball Riesz bound (extended-real form)**: under `HasBallGrowth μ n`,
`1 < n`, and `IsMorreyWeight n p φ`, there exists `C > 0` (independent of `R`, `V`, `x₀`, `x`) such
that for every `R > 0`, `μ`-a.e. strongly measurable `V : X → E`, and `x₀, x : X`,
`∫⁻ y in Metric.ball x₀ R, ENNReal.ofReal (dist x y) ^ (1 - n) * ‖V y‖ₑ ∂μ ≤
  ENNReal.ofReal C * eGenMorreySeminorm n p φ μ V *
    ∫⁻ t in Set.Ioo 0 (2 * R), ENNReal.ofReal (φ t) ∂volume`. -/
theorem exists_setLIntegral_ball_rieszOne_le_genMorrey_kato
    {μ : Measure X} {n p : ℝ} {φ : ℝ → ℝ}
    (hμ : HasBallGrowth μ n) (hn : 1 < n) (hφ : IsMorreyWeight n p φ) :
    ∃ C > 0, ∀ ⦃R : ℝ⦄, 0 < R → ∀ (V : X → E), AEStronglyMeasurable V μ →
      ∀ x₀ x : X,
        ∫⁻ y in Metric.ball x₀ R, ENNReal.ofReal (dist x y) ^ (1 - n) * ‖V y‖ₑ ∂μ ≤
          ENNReal.ofReal C * eGenMorreySeminorm n p φ μ V *
            ∫⁻ t in Set.Ioo 0 (2 * R), ENNReal.ofReal (φ t) ∂volume := by
  obtain ⟨Cμ, hCμ, hball⟩ := hμ.exists_bound
  obtain ⟨C₁, hC₁, hdec⟩ := hφ.almostDecreasing
  let C : ℝ := ((2 : ℝ) ^ n + 1) * C₁ * Cμ ^ (1 - 1 / p)
  refine ⟨C, by positivity, fun R hR V hV x₀ x ↦ ?_⟩
  have h2R : 0 < 2 * R := mul_pos two_pos hR
  have hnull : (Metric.ball x (2 * R) \ {y : X | dist x y = 0} : Set X) =ᵐ[μ]
      Metric.ball x (2 * R) :=
    sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (hμ.measure_dist_eq_zero x))
  have hin : ∫⁻ y in Metric.ball x₀ R ∩ Metric.ball x (2 * R),
      ENNReal.ofReal (dist x y) ^ (1 - n) * ‖V y‖ₑ ∂μ ≤
      ENNReal.ofReal ((2 : ℝ) ^ n * C₁ * Cμ ^ (1 - 1 / p)) * eGenMorreySeminorm n p φ μ V *
        ∫⁻ t in Set.Ioo 0 (2 * R), ENNReal.ofReal (φ t) ∂volume := by
    have hshell : ∀ k : ℕ,
        ∫⁻ y in Metric.ball x ((2 : ℝ) ^ (-(k : ℤ)) * (2 * R)) \
            Metric.ball x ((2 : ℝ) ^ (-(k : ℤ)) * (2 * R) / 2),
          ENNReal.ofReal (dist x y) ^ (1 - n) * ‖V y‖ₑ ∂μ ≤
        (ENNReal.ofReal ((2 : ℝ) ^ n * C₁ * Cμ ^ (1 - 1 / p)) * eGenMorreySeminorm n p φ μ V) *
          ∫⁻ t in Set.Ico ((2 : ℝ) ^ (-(k : ℤ)) * R) ((2 : ℝ) ^ (1 - (k : ℤ)) * R),
            ENNReal.ofReal (φ t) ∂volume := by
      intro k
      set rk : ℝ := (2 : ℝ) ^ (-(k : ℤ)) * (2 * R) with hrk_def
      have hrk : 0 < rk := mul_pos (zpow_pos zero_lt_two _) h2R
      have hak : 0 < (2 : ℝ) ^ (-(k : ℤ)) * R := mul_pos (zpow_pos zero_lt_two _) hR
      have hrk_eq : rk = (2 : ℝ) ^ (1 - (k : ℤ)) * R := by
        rw [hrk_def, sub_eq_add_neg, zpow_add₀ two_ne_zero, zpow_one]; ring
      have hdiff : (2 : ℝ) ^ (1 - (k : ℤ)) * R - (2 : ℝ) ^ (-(k : ℤ)) * R = rk / 2 := by
        rw [← hrk_eq, hrk_def]; ring
      have hφ_int : ENNReal.ofReal (rk / 2 * φ rk) ≤
          ENNReal.ofReal C₁ *
            ∫⁻ t in Set.Ico ((2 : ℝ) ^ (-(k : ℤ)) * R) ((2 : ℝ) ^ (1 - (k : ℤ)) * R),
              ENNReal.ofReal (φ t) ∂volume := by
        have h := ofReal_mul_le_setLIntegral_Ico hC₁ hak (hφ.pos (hrk_eq ▸ hrk)) hdec
        rw [hdiff] at h; nth_rw 1 [← hrk_eq] at h; exact h
      refine (setLIntegral_annulus_rieszOne_le_morrey_term hn.le hφ.one_le_p hCμ hrk (hφ.pos hrk)
        (hball x hrk) hV).trans ((mul_le_mul_right hφ_int _).trans_eq ?_)
      rw [← mul_assoc, mul_right_comm _ (eGenMorreySeminorm n p φ μ V) (ENNReal.ofReal C₁),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 3; ring
    calc ∫⁻ y in Metric.ball x₀ R ∩ Metric.ball x (2 * R),
            ENNReal.ofReal (dist x y) ^ (1 - n) * ‖V y‖ₑ ∂μ
        ≤ ∫⁻ y in Metric.ball x (2 * R), ENNReal.ofReal (dist x y) ^ (1 - n) * ‖V y‖ₑ ∂μ :=
          lintegral_mono_set inter_subset_right
      _ = ∫⁻ y in ⋃ k : ℕ, Metric.ball x ((2 : ℝ) ^ (-(k : ℤ)) * (2 * R)) \
              Metric.ball x ((2 : ℝ) ^ (-(k : ℤ)) * (2 * R) / 2),
            ENNReal.ofReal (dist x y) ^ (1 - n) * ‖V y‖ₑ ∂μ := by
          rw [← setLIntegral_congr hnull, ball_diff_dist_zero_eq_iUnion x h2R]
      _ ≤ ∑' k : ℕ,
            (ENNReal.ofReal ((2 : ℝ) ^ n * C₁ * Cμ ^ (1 - 1 / p)) * eGenMorreySeminorm n p φ μ V) *
              ∫⁻ t in Set.Ico ((2 : ℝ) ^ (-(k : ℤ)) * R) ((2 : ℝ) ^ (1 - (k : ℤ)) * R),
                ENNReal.ofReal (φ t) ∂volume :=
          (lintegral_iUnion_le _ _).trans (tsum_le_tsum hshell)
      _ = ENNReal.ofReal ((2 : ℝ) ^ n * C₁ * Cμ ^ (1 - 1 / p)) * eGenMorreySeminorm n p φ μ V *
            ∫⁻ t in Set.Ioo 0 (2 * R), ENNReal.ofReal (φ t) ∂volume := by
          rw [ENNReal.tsum_mul_left,
            ← lintegral_iUnion (fun _ ↦ measurableSet_Ico) (pairwise_disjoint_Ico_dyadic hR),
            iUnion_Ico_dyadic_eq_Ioo hR]
  have hout : ∫⁻ y in Metric.ball x₀ R \ Metric.ball x (2 * R),
      ENNReal.ofReal (dist x y) ^ (1 - n) * ‖V y‖ₑ ∂μ ≤
      ENNReal.ofReal (C₁ * Cμ ^ (1 - 1 / p)) * eGenMorreySeminorm n p φ μ V *
        ∫⁻ t in Set.Ioo 0 (2 * R), ENNReal.ofReal (φ t) ∂volume := by
    have hRφ : ENNReal.ofReal (R * φ R) ≤
        ENNReal.ofReal C₁ * ∫⁻ t in Set.Ioo 0 (2 * R), ENNReal.ofReal (φ t) ∂volume := by
      calc ENNReal.ofReal (R * φ R)
          = ∫⁻ _ in Set.Ioo 0 R, ENNReal.ofReal (φ R) ∂volume := by
            rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm,
              ENNReal.ofReal_mul (hφ.pos hR).le]
        _ ≤ ∫⁻ t in Set.Ioo 0 R, ENNReal.ofReal C₁ * ENNReal.ofReal (φ t) ∂volume :=
            setLIntegral_mono' measurableSet_Ioo fun _ ht ↦ by
              rw [← ENNReal.ofReal_mul hC₁.le]; exact ENNReal.ofReal_le_ofReal (hdec ht.1 ht.2.le)
        _ = ENNReal.ofReal C₁ * ∫⁻ t in Set.Ioo 0 R, ENNReal.ofReal (φ t) ∂volume :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal C₁ * ∫⁻ t in Set.Ioo 0 (2 * R), ENNReal.ofReal (φ t) ∂volume :=
            mul_le_mul_right (lintegral_mono_set (Ioo_subset_Ioo_right (by linarith))) _
    calc ∫⁻ y in Metric.ball x₀ R \ Metric.ball x (2 * R),
            ENNReal.ofReal (dist x y) ^ (1 - n) * ‖V y‖ₑ ∂μ
        ≤ ∫⁻ y in Metric.ball x₀ R \ Metric.ball x (2 * R),
            ENNReal.ofReal (R ^ (1 - n)) * ‖V y‖ₑ ∂μ := by
          refine setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun y hy ↦ ?_
          have hdist : R ≤ dist x y := by
            rw [dist_comm]; linarith [not_lt.mp (Metric.mem_ball.not.mp hy.2)]
          refine mul_le_mul_left ?_ _
          rw [ENNReal.ofReal_rpow_of_pos (hR.trans_le hdist)]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hR hdist (by linarith))
      _ ≤ ENNReal.ofReal (R ^ (1 - n)) *
            (ENNReal.ofReal (Cμ ^ (1 - 1 / p) * R ^ n * φ R) * eGenMorreySeminorm n p φ μ V) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_right ((lintegral_mono_set sdiff_subset).trans
            (setLIntegral_enorm_ball_le_eGenMorreySeminorm hφ.one_le_p hCμ hR (hφ.pos hR)
              (hball x₀ hR) hV)) _
      _ = ENNReal.ofReal (Cμ ^ (1 - 1 / p)) * eGenMorreySeminorm n p φ μ V *
            ENNReal.ofReal (R * φ R) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            mul_right_comm _ (eGenMorreySeminorm n p φ μ V), ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          have hR_comb : R ^ (1 - n) * R ^ n = R := by
            rw [← Real.rpow_add hR, sub_add_cancel, Real.rpow_one]
          calc R ^ (1 - n) * (Cμ ^ (1 - 1 / p) * R ^ n * φ R)
              = Cμ ^ (1 - 1 / p) * (R ^ (1 - n) * R ^ n * φ R) := by ring
            _ = Cμ ^ (1 - 1 / p) * (R * φ R) := by rw [hR_comb]
      _ ≤ ENNReal.ofReal (C₁ * Cμ ^ (1 - 1 / p)) * eGenMorreySeminorm n p φ μ V *
            ∫⁻ t in Set.Ioo 0 (2 * R), ENNReal.ofReal (φ t) ∂volume :=
          (mul_le_mul_right hRφ _).trans_eq (by
            rw [← mul_assoc, mul_right_comm _ (eGenMorreySeminorm n p φ μ V) (ENNReal.ofReal C₁),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 3; ring)
  calc ∫⁻ y in Metric.ball x₀ R, ENNReal.ofReal (dist x y) ^ (1 - n) * ‖V y‖ₑ ∂μ
      = (∫⁻ y in Metric.ball x₀ R ∩ Metric.ball x (2 * R),
            ENNReal.ofReal (dist x y) ^ (1 - n) * ‖V y‖ₑ ∂μ) +
          ∫⁻ y in Metric.ball x₀ R \ Metric.ball x (2 * R),
            ENNReal.ofReal (dist x y) ^ (1 - n) * ‖V y‖ₑ ∂μ :=
        (lintegral_inter_add_sdiff _ (Metric.ball x₀ R) measurableSet_ball).symm
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n * C₁ * Cμ ^ (1 - 1 / p)) * eGenMorreySeminorm n p φ μ V *
            (∫⁻ t in Set.Ioo 0 (2 * R), ENNReal.ofReal (φ t) ∂volume) +
          ENNReal.ofReal (C₁ * Cμ ^ (1 - 1 / p)) * eGenMorreySeminorm n p φ μ V *
            ∫⁻ t in Set.Ioo 0 (2 * R), ENNReal.ofReal (φ t) ∂volume := add_le_add hin hout
    _ = ENNReal.ofReal C * eGenMorreySeminorm n p φ μ V *
          ∫⁻ t in Set.Ioo 0 (2 * R), ENNReal.ofReal (φ t) ∂volume := by
        rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 3; dsimp only [C]; ring

/-- Uniform extended-real supremum form of the local Kato–Morrey small-ball Riesz bound over all
poles `x : X`. -/
theorem exists_iSup_setLIntegral_ball_rieszOne_le_genMorrey_kato
    {μ : Measure X} {n p : ℝ} {φ : ℝ → ℝ}
    (hμ : HasBallGrowth μ n) (hn : 1 < n) (hφ : IsMorreyWeight n p φ) :
    ∃ C > 0, ∀ ⦃R : ℝ⦄, 0 < R → ∀ (V : X → E), AEStronglyMeasurable V μ →
      ∀ x₀ : X,
        (⨆ x : X, ∫⁻ y in Metric.ball x₀ R, ENNReal.ofReal (dist x y) ^ (1 - n) * ‖V y‖ₑ ∂μ) ≤
          ENNReal.ofReal C * eGenMorreySeminorm n p φ μ V *
            ∫⁻ t in Set.Ioo 0 (2 * R), ENNReal.ofReal (φ t) ∂volume := by
  obtain ⟨C, hC, hbd⟩ := exists_setLIntegral_ball_rieszOne_le_genMorrey_kato (E := E) hμ hn hφ
  exact ⟨C, hC, fun _ hR V hV x₀ ↦ iSup_le fun x ↦ hbd hR V hV x₀ x⟩

/-- **Local Kato–Morrey small-ball Riesz bound (Bochner / real form)**: under `HasBallGrowth μ n`,
`1 < n`, and `IsMorreyWeight n p φ`, there exists `C > 0` such that whenever `R > 0`, `φ` is
Lebesgue integrable on `(0, 2 * R)`, and `MemGenMorrey n p φ μ V`, the small-ball Riesz integrand
`y ↦ ‖V y‖ * dist x y ^ (1 - n)` is integrable on `Metric.ball x₀ R` for every `x₀, x : X`, and
both its pointwise values and `⨆ x : X` are bounded by
`C * genMorreySeminorm n p φ μ V * ∫ t in Set.Ioo 0 (2 * R), φ t ∂volume`. -/
theorem exists_setIntegral_ball_rieszOne_le_genMorrey_kato
    {μ : Measure X} {n p : ℝ} {φ : ℝ → ℝ}
    (hμ : HasBallGrowth μ n) (hn : 1 < n) (hφ : IsMorreyWeight n p φ) :
    ∃ C > 0, ∀ ⦃R : ℝ⦄, 0 < R → IntegrableOn φ (Set.Ioo 0 (2 * R)) volume →
      ∀ (V : X → E), MemGenMorrey n p φ μ V → ∀ x₀ : X,
        (∀ x : X, IntegrableOn (fun y ↦ ‖V y‖ * dist x y ^ (1 - n)) (Metric.ball x₀ R) μ) ∧
        (∀ x : X, ∫ y in Metric.ball x₀ R, ‖V y‖ * dist x y ^ (1 - n) ∂μ ≤
          C * genMorreySeminorm n p φ μ V * ∫ t in Set.Ioo 0 (2 * R), φ t ∂volume) ∧
        BddAbove (Set.range fun x : X ↦
          ∫ y in Metric.ball x₀ R, ‖V y‖ * dist x y ^ (1 - n) ∂μ) ∧
        (⨆ x : X, ∫ y in Metric.ball x₀ R, ‖V y‖ * dist x y ^ (1 - n) ∂μ) ≤
          C * genMorreySeminorm n p φ μ V * ∫ t in Set.Ioo 0 (2 * R), φ t ∂volume := by
  obtain ⟨C, hC, hbd⟩ := exists_setLIntegral_ball_rieszOne_le_genMorrey_kato (E := E) hμ hn hφ
  refine ⟨C, hC, fun R hR hφ_int V hV x₀ ↦ ?_⟩
  have hφ_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 (2 * R))] φ :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun _ ht ↦ (hφ.pos ht.1).le
  have hint_φ_nn : 0 ≤ ∫ t in Set.Ioo 0 (2 * R), φ t ∂volume := integral_nonneg_of_ae hφ_nn
  have hRHS_eq :
      ENNReal.ofReal C * eGenMorreySeminorm n p φ μ V *
        (∫⁻ t in Set.Ioo 0 (2 * R), ENNReal.ofReal (φ t) ∂volume) =
      ENNReal.ofReal (C * genMorreySeminorm n p φ μ V *
        ∫ t in Set.Ioo 0 (2 * R), φ t ∂volume) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hφ_int hφ_nn,
      ← ENNReal.ofReal_toReal (memGenMorrey_iff.mp hV).2.ne, ← genMorreySeminorm_def,
      ← ENNReal.ofReal_mul hC.le,
      ← ENNReal.ofReal_mul (mul_nonneg hC.le (genMorreySeminorm_nonneg n p φ μ V))]
  have hker_le : ∀ x y : X,
      ‖‖V y‖ * dist x y ^ (1 - n)‖ₑ ≤ ENNReal.ofReal (dist x y) ^ (1 - n) * ‖V y‖ₑ :=
    fun x y ↦ by rw [mul_comm]; exact enorm_dist_rpow_one_sub_mul_le hn V x y
  have hpt_int : ∀ x : X,
      IntegrableOn (fun y ↦ ‖V y‖ * dist x y ^ (1 - n)) (Metric.ball x₀ R) μ := fun x ↦
    ⟨(memGenMorrey_iff.mp hV).1.norm.restrict.mul
      ((continuous_const.dist continuous_id).measurable.pow_const (1 - n)).aestronglyMeasurable,
      hasFiniteIntegral_iff_eNorm.mpr <| (lintegral_mono (hker_le x)).trans_lt
        (((hbd hR V (memGenMorrey_iff.mp hV).1 x₀ x).trans_eq hRHS_eq).trans_lt
          ENNReal.ofReal_lt_top)⟩
  have hpt_le : ∀ x : X, ∫ y in Metric.ball x₀ R, ‖V y‖ * dist x y ^ (1 - n) ∂μ ≤
      C * genMorreySeminorm n p φ μ V * ∫ t in Set.Ioo 0 (2 * R), φ t ∂volume := fun x ↦ by
    refine (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg hC.le (genMorreySeminorm_nonneg n p φ μ V)) hint_φ_nn)).mp ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hpt_int x)
      (.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg _))]
    refine (lintegral_mono fun y ↦ ?_).trans
      ((hbd hR V (memGenMorrey_iff.mp hV).1 x₀ x).trans_eq hRHS_eq)
    rw [← Real.eNorm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg _))]
    exact hker_le x y
  have hbdd : BddAbove (Set.range fun x : X ↦
      ∫ y in Metric.ball x₀ R, ‖V y‖ * dist x y ^ (1 - n) ∂μ) :=
    ⟨C * genMorreySeminorm n p φ μ V * ∫ t in Set.Ioo 0 (2 * R), φ t ∂volume, by
      rintro _ ⟨x, rfl⟩; exact hpt_le x⟩
  have _ : Nonempty X := ⟨x₀⟩
  exact ⟨hpt_int, hpt_le, hbdd, ciSup_le hpt_le⟩

/-- **Small-scale Dini vanishing**: if `φ : ℝ → ℝ` is Lebesgue integrable on `Set.Ioo 0 R₀` for
some `R₀ > 0`, then `∫ t in Set.Ioo 0 (2 * R), φ t ∂volume → 0` as `R → 0⁺`. -/
theorem tendsto_setIntegral_Ioo_two_mul_zero {φ : ℝ → ℝ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hφ : IntegrableOn φ (Set.Ioo 0 R₀) volume) :
    Filter.Tendsto (fun R ↦ ∫ t in Set.Ioo 0 (2 * R), φ t ∂volume) (𝓝[>] 0) (𝓝 0) := by
  simp_rw [← integral_indicator measurableSet_Ioo]
  have hev : ∀ᶠ R : ℝ in 𝓝[>] 0, R ∈ Set.Ioo 0 (R₀ / 2) := Ioo_mem_nhdsGT (half_pos hR₀)
  have hlim : Filter.Tendsto
      (fun R ↦ ∫ t, (Set.Ioo 0 (2 * R)).indicator φ t ∂volume)
      (𝓝[>] 0) (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂volume)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      ((Set.Ioo 0 R₀).indicator (fun t ↦ ‖φ t‖)) ?_ ?_ ?_ ?_
    · filter_upwards [hev] with R hR
      rw [aestronglyMeasurable_indicator_iff measurableSet_Ioo]
      exact (hφ.mono_set (Ioo_subset_Ioo_right (by linarith [hR.2]))).aestronglyMeasurable
    · filter_upwards [hev] with R hR
      refine .of_forall fun t ↦ ?_
      rw [norm_indicator_eq_indicator_norm]
      exact indicator_le_indicator_of_subset (Ioo_subset_Ioo_right (by linarith [hR.2]))
        (fun u ↦ norm_nonneg (φ u)) t
    · exact (integrable_indicator_iff measurableSet_Ioo).mpr hφ.norm
    · refine .of_forall fun t ↦ ?_
      rcases le_or_gt t 0 with ht | ht
      · exact tendsto_const_nhds.congr fun R ↦ by
          have hnot : t ∉ Set.Ioo 0 (2 * R) := fun htR ↦ ht.not_gt htR.1
          simp [Set.indicator_of_notMem hnot]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (half_pos ht)] with R hR
        have hnot : t ∉ Set.Ioo 0 (2 * R) := fun htR ↦ by linarith [hR.2, htR.2]
        simp [Set.indicator_of_notMem hnot]
  simpa using hlim

/-- **Small-scale Kato–Morrey Riesz vanishing**: under `HasBallGrowth μ n` (`1 < n`),
`IsMorreyWeight n p φ`, local Dini integrability `IntegrableOn φ (Set.Ioo 0 R₀) volume` (`R₀ > 0`),
and `MemGenMorrey n p φ μ V`, the uniform small-ball Riesz modulus
`⨆ x : X, ∫ y in Metric.ball x₀ R, ‖V y‖ * dist x y ^ (1 - n) ∂μ` tends to `0` as `R → 0⁺`. -/
theorem tendsto_iSup_setIntegral_ball_rieszOne_zero
    {μ : Measure X} {n p R₀ : ℝ} {φ : ℝ → ℝ}
    (hμ : HasBallGrowth μ n) (hn : 1 < n) (hφ : IsMorreyWeight n p φ)
    (hR₀ : 0 < R₀) (hφ_int : IntegrableOn φ (Set.Ioo 0 R₀) volume)
    {V : X → E} (hV : MemGenMorrey n p φ μ V) (x₀ : X) :
    Filter.Tendsto
      (fun R ↦ ⨆ x : X, ∫ y in Metric.ball x₀ R, ‖V y‖ * dist x y ^ (1 - n) ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := exists_setIntegral_ball_rieszOne_le_genMorrey_kato (E := E) hμ hn hφ
  have hlim : Filter.Tendsto
      (fun R ↦ C * genMorreySeminorm n p φ μ V * ∫ t in Set.Ioo 0 (2 * R), φ t ∂volume)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_setIntegral_Ioo_two_mul_zero hR₀ hφ_int).const_mul (C * genMorreySeminorm n p φ μ V)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (half_pos hR₀)] with R hR
    have hsub : IntegrableOn φ (Set.Ioo 0 (2 * R)) volume :=
      hφ_int.mono_set (Ioo_subset_Ioo_right (by linarith [hR.2]))
    obtain ⟨_, _, hbdd, _⟩ := hbd hR.1 hsub V hV x₀
    exact (integral_nonneg fun _ ↦
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg _)).trans (le_ciSup hbdd x₀)
  · filter_upwards [Ioo_mem_nhdsGT (half_pos hR₀)] with R hR
    exact (hbd hR.1 (hφ_int.mono_set (Ioo_subset_Ioo_right (by linarith [hR.2]))) V hV x₀).2.2.2

end KatoGenMorrey

end PaperLib.MeasureTheory
