module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Statistics.Bayesian.TiltedChannel
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Process.Filtration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.InfinitePi

/-!
# Expected Squared Gaussian Maxima and Shifted Gaussian Sequence Measures

This module develops non-asymptotic maximal inequalities for squared Gaussian random variables and
sets up the measurable extended $\ell^2$ inner product and infinite shifted Gaussian sequence
measures for statistical and high-dimensional sequence models:

1. **Expected maximum of squared Gaussian random variables** (no independence assumed):
   `integrable_sup'_sq_of_hasLaw_gaussianReal`, `integral_sup'_sq_le_of_hasLaw_gaussianReal`, and
   `Fin k` (`[NeZero k]`) specializations showing
   $$\mathbb{E}\Bigl[\max_{j \in s} \varepsilon_j^2\Bigr] \le 2 v \log(e |s|)$$
   whenever each $\varepsilon_j$ has law $\mathcal{N}(0, v)$ via layer-cake integration, a union
   bound, and `ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two`.
2. **Measurable extended $\ell^2$ inner product**:
   `ProbabilityTheory.seqInner` defined as
   $\lim_{s \to \infty} \sum_{t = 0}^s u_t v_t$ when convergent and $0$ otherwise, with joint
   measurability `measurable_seqInner` and agreement `seqInner_eq_inner_of_memℓp` with `⟪u, v⟫_ℝ`
   on `lp (fun _ : ℕ ↦ ℝ) 2`.
3. **Infinite shifted Gaussian sequence measures and product maximal inequalities**:
   `ProbabilityTheory.shiftedGaussianSeq`, martingale almost-sure convergence
   `ae_tendsto_sum_shiftedGaussianSeq` via `MeasureTheory.Martingale` and
   `MeasureTheory.Submartingale.exists_ae_tendsto_of_bdd`, exact Gaussian projection law
   `hasLaw_seqInner_shiftedGaussianSeq`, convolution/semigroup identities
   `lintegral_shiftedGaussianSeq_add` and `integral_shiftedGaussianSeq_add`, and the `Fin k`
   product measure `ProbabilityTheory.shiftedGaussianSeqProd` with linear and squared maximal
   inequalities plus nontrivial $k = 1, 2$ witnesses.

## Main declarations

- `ProbabilityTheory.integrable_sup'_sq_of_hasLaw_gaussianReal`,
  `ProbabilityTheory.integral_sup'_sq_le_of_hasLaw_gaussianReal`,
  `ProbabilityTheory.integrable_sup'_sq_fin_of_hasLaw_gaussianReal`,
  `ProbabilityTheory.integral_sup'_sq_fin_le_of_hasLaw_gaussianReal`: expected squared Gaussian
  maximal bounds without independence.
- `ProbabilityTheory.seqInner`, `ProbabilityTheory.seqInner_def`,
  `ProbabilityTheory.measurable_seqInner`, `ProbabilityTheory.seqInner_eq_inner_of_memℓp`:
  measurable extended $\ell^2$ inner product on `ℕ → ℝ`.
- `ProbabilityTheory.shiftedGaussianSeq`, `ProbabilityTheory.shiftedGaussianSeq_def`,
  `ProbabilityTheory.isProbabilityMeasure_shiftedGaussianSeq`,
  `ProbabilityTheory.ae_tendsto_sum_shiftedGaussianSeq`,
  `ProbabilityTheory.hasLaw_seqInner_shiftedGaussianSeq`,
  `ProbabilityTheory.lintegral_shiftedGaussianSeq_add`,
  `ProbabilityTheory.integral_shiftedGaussianSeq_add`: infinite shifted Gaussian sequence measures,
  martingale series convergence, linear functional law, and additive semigroup/convolution laws.
- `ProbabilityTheory.shiftedGaussianSeqProd`, `ProbabilityTheory.shiftedGaussianSeqProd_def`,
  `ProbabilityTheory.isProbabilityMeasure_shiftedGaussianSeqProd`,
  `ProbabilityTheory.integral_sup'_seqInner_sub_le_shiftedGaussianSeqProd`,
  `ProbabilityTheory.integral_sup'_seqInner_sub_sq_le_shiftedGaussianSeqProd`: finite product of
  shifted Gaussian sequence measures, maximal inequalities, and $k = 1, 2$ witnesses.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped ENNReal NNReal Topology BigOperators InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Expected Maximum of Squared Gaussian Random Variables -/

section SquaredGaussianMax

private lemma aestronglyMeasurable_sup' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} (hs : s.Nonempty) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) μ := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    have heq :
        (fun ω ↦ (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) (fun i ↦ f i ω)) =
          fun ω ↦ f a ω ⊔ t.sup' hne (fun i ↦ f i ω) :=
      funext fun _ ↦ Finset.sup'_cons hne _
    rw [heq]
    exact (hf a (Finset.mem_cons_self a t)).sup (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma hasSubgaussianMGF_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) μ) :
    HasSubgaussianMGF X v μ := by
  rw [← HasSubgaussianMGF.id_map_iff hX.aemeasurable, hX.map_eq]
  exact hasSubgaussianMGF_id_gaussianReal v

/-- Pointwise finite maximum $\omega \mapsto \max_{j \in s} \varepsilon_j(\omega)^2$ of centered
Gaussian random variables (without independence) is $\mu$-integrable. -/
theorem integrable_sup'_sq_of_hasLaw_gaussianReal {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {s : Finset ι} (hs : s.Nonempty) {v : ℝ≥0} {ε : ι → Ω → ℝ}
    (hε : ∀ j ∈ s, HasLaw (ε j) (gaussianReal 0 v) μ) :
    Integrable (fun ω ↦ s.sup' hs (fun j ↦ ε j ω ^ 2)) μ := by
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
  have h_each : ∀ j ∈ s, Integrable (fun ω ↦ ε j ω ^ 2) μ :=
    fun j hj ↦ (hε j hj).integrable_fun_comp hsq_int
  have hm : AEStronglyMeasurable (fun ω ↦ s.sup' hs (fun j ↦ ε j ω ^ 2)) μ :=
    aestronglyMeasurable_sup' hs fun j hj ↦ (h_each j hj).aestronglyMeasurable
  refine Integrable.mono' (integrable_finsetSum s fun j hj ↦ (h_each j hj).norm) hm
    (ae_of_all _ fun ω ↦ ?_)
  obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.exists_mem_eq_sup' hs (fun j ↦ ε j ω ^ 2)
  have hsup_nn : 0 ≤ s.sup' hs (fun j ↦ ε j ω ^ 2) :=
    (sq_nonneg (ε j₀ ω)).trans (Finset.le_sup' (fun j ↦ ε j ω ^ 2) hj₀)
  rw [Real.norm_of_nonneg hsup_nn, hj₀_eq, ← Real.norm_of_nonneg (sq_nonneg (ε j₀ ω))]
  exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (ε j ω ^ 2)) hj₀

private lemma setOf_lt_sup'_sq_subset_biUnion {Ω ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {ε : ι → Ω → ℝ} {v : ℝ} (hv : 0 < v) {t : ℝ} (ht : 0 < t) :
    {ω | t < s.sup' hs (fun j ↦ ε j ω ^ 2)} ⊆
      ⋃ j ∈ s,
        ({ω | Real.sqrt (t / v) < ε j ω / Real.sqrt v} ∪
          {ω | Real.sqrt (t / v) < -(ε j ω / Real.sqrt v)}) := by
  intro ω hω
  rw [Set.mem_ofPred_eq, Finset.lt_sup'_iff] at hω
  obtain ⟨j, hj, hj_gt⟩ := hω
  refine Set.mem_iUnion₂.mpr ⟨j, hj, ?_⟩
  have hsq_lt : Real.sqrt (t / v) ^ 2 < (ε j ω / Real.sqrt v) ^ 2 := by
    rw [Real.sq_sqrt (div_nonneg ht.le hv.le), div_pow, Real.sq_sqrt hv.le]
    exact div_lt_div_of_pos_right hj_gt hv
  have habs_lt : Real.sqrt (t / v) < |ε j ω / Real.sqrt v| := by
    rw [← Real.sqrt_sq (Real.sqrt_nonneg _), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  rcases le_or_gt 0 (ε j ω / Real.sqrt v) with hpos | hneg
  · exact Or.inl (by rwa [abs_of_nonneg hpos] at habs_lt)
  · exact Or.inr (by rwa [abs_of_neg hneg] at habs_lt)

private lemma measureReal_lt_sup'_sq_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Finset ι} (hs : s.Nonempty) {v : ℝ≥0} (hv : 0 < v)
    {ε : ι → Ω → ℝ} (hε : ∀ j ∈ s, HasLaw (ε j) (gaussianReal 0 v) μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t < s.sup' hs (fun j ↦ ε j ω ^ 2)} ≤
      s.card * Real.exp (-t / (2 * (v : ℝ))) := by
  have hv' : (0 : ℝ) < v := mod_cast hv
  have hv_eq : v / NNReal.mk (Real.sqrt v ^ 2) (sq_nonneg _) = 1 :=
    NNReal.coe_injective <| by
      rw [NNReal.coe_div, NNReal.coe_mk, Real.sq_sqrt hv'.le, div_self hv'.ne', NNReal.coe_one]
  have h_sub := setOf_lt_sup'_sq_subset_biUnion hs hv' ht (ε := ε)
  refine (measureReal_mono h_sub (measure_ne_top μ _)).trans ?_
  refine (measureReal_biUnion_finset_le s _).trans ?_
  calc ∑ j ∈ s, μ.real ({ω | Real.sqrt (t / v) < ε j ω / Real.sqrt v} ∪
        {ω | Real.sqrt (t / v) < -(ε j ω / Real.sqrt v)})
      ≤ ∑ j ∈ s, (μ.real {ω | Real.sqrt (t / v) < ε j ω / Real.sqrt v} +
          μ.real {ω | Real.sqrt (t / v) < -(ε j ω / Real.sqrt v)}) :=
        Finset.sum_le_sum fun j _ ↦ measureReal_union_le _ _
    _ = ∑ _j ∈ s, 2 * gaussianQ (Real.sqrt (t / v)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hZ : HasLaw (fun ω ↦ ε j ω / Real.sqrt v) (gaussianReal 0 1) μ := by
          have hdiv := gaussianReal_div_const (hε j hj) (Real.sqrt v)
          rwa [zero_div, hv_eq] at hdiv
        have hnegZ : HasLaw (fun ω ↦ -(ε j ω / Real.sqrt v)) (gaussianReal 0 1) μ := by
          simpa only [Pi.neg_def, neg_zero] using gaussianReal_neg hZ
        have h1 : μ.real {ω | Real.sqrt (t / v) < ε j ω / Real.sqrt v} =
            gaussianQ (Real.sqrt (t / v)) := by
          rw [gaussianQ_eq_measureReal_Ioi]
          exact hZ.measureReal_eq measurableSet_Ioi
        have h2 : μ.real {ω | Real.sqrt (t / v) < -(ε j ω / Real.sqrt v)} =
            gaussianQ (Real.sqrt (t / v)) := by
          rw [gaussianQ_eq_measureReal_Ioi]
          exact hnegZ.measureReal_eq measurableSet_Ioi
        rw [h1, h2, two_mul]
    _ ≤ ∑ _j ∈ s, Real.exp (-t / (2 * (v : ℝ))) := by
        refine Finset.sum_le_sum fun _ _ ↦ ?_
        have hq := gaussianQ_le_half_mul_exp_neg_sq_div_two (Real.sqrt_nonneg (t / v))
        rw [Real.sq_sqrt (div_nonneg ht.le hv'.le), show -(t / v) / 2 = -t / (2 * v) by ring] at hq
        linarith
    _ = s.card * Real.exp (-t / (2 * (v : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma setIntegral_Ioi_exp_neg_div {a c : ℝ} (hc : 0 < c) :
    ∫ t in Set.Ioi a, Real.exp (-t / c) = c * Real.exp (-a / c) := by
  have hderiv : ∀ t ∈ Set.Ici a,
      HasDerivAt (fun x : ℝ ↦ -c * Real.exp (-x / c)) (Real.exp (-t / c)) t := fun t _ ↦ by
    have hinner : HasDerivAt (fun x : ℝ ↦ -x / c) (-1 / c) t :=
      (hasDerivAt_neg t).div_const c
    convert (hinner.exp.const_mul (-c)) using 1
    field_simp [hc.ne']
  have htop : Tendsto (fun x : ℝ ↦ -c * Real.exp (-x / c)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ -c⁻¹ * x) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (inv_pos.mpr hc))
    have h2 : Tendsto (fun x : ℝ ↦ Real.exp (-x / c)) atTop (𝓝 0) :=
      (tendsto_exp_atBot.comp h1).congr fun x ↦ by
        dsimp only [Function.comp_def]
        ring_nf
    simpa only [mul_zero] using h2.const_mul (-c)
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-x / c)) (Set.Ioi a) := by
    have h := exp_neg_integrableOn_Ioi a (inv_pos.mpr hc)
    exact h.congr_fun (fun x _ ↦ by ring_nf) measurableSet_Ioi
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop
  rw [hftc]
  ring

/-- **Expected maximum of squared Gaussian random variables (no independence assumed)**: for any
measure $\mu$, nonempty finite index set $s$, $v \ge 0$, and family $(\varepsilon_j)_{j \in s}$
with `HasLaw (ε j) (gaussianReal 0 v) μ` for all $j \in s$,
$$\mathbb{E}\Bigl[\max_{j \in s} \varepsilon_j^2\Bigr] \le 2 v \log(e \cdot |s|).$$ -/
theorem integral_sup'_sq_le_of_hasLaw_gaussianReal {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {s : Finset ι} (hs : s.Nonempty) {v : ℝ≥0} {ε : ι → Ω → ℝ}
    (hε : ∀ j ∈ s, HasLaw (ε j) (gaussianReal 0 v) μ) :
    ∫ ω, s.sup' hs (fun j ↦ ε j ω ^ 2) ∂μ ≤ 2 * (v : ℝ) * Real.log (Real.exp 1 * s.card) := by
  have hs' : s.Nonempty := hs
  obtain ⟨j₀, hj₀⟩ := hs'
  have hprob : IsProbabilityMeasure μ := (hε j₀ hj₀).isProbabilityMeasure
  rcases eq_zero_or_pos v with rfl | hv_pos
  · have hae_zero : ∀ j ∈ s, ε j =ᵐ[μ] 0 := fun j hj ↦ by
      have hdirac := hε j hj
      rw [gaussianReal_zero_var] at hdirac
      exact hdirac.ae_eq_of_dirac
    have hae_all : ∀ᵐ ω ∂μ, ∀ j ∈ s, ε j ω = 0 :=
      (ae_ball_iff s.countable_toSet).mpr hae_zero
    have hae_sup : (fun ω ↦ s.sup' hs (fun j ↦ ε j ω ^ 2)) =ᵐ[μ] 0 := by
      filter_upwards [hae_all] with ω hω
      obtain ⟨j₁, hj₁, hj₁_eq⟩ := Finset.exists_mem_eq_sup' hs (fun j ↦ ε j ω ^ 2)
      change s.sup' hs (fun j ↦ ε j ω ^ 2) = 0
      rw [hj₁_eq, hω j₁ hj₁]
      ring
    rw [integral_congr_ae hae_sup]
    simp
  · have hv' : (0 : ℝ) < v := mod_cast hv_pos
    have hM_int : Integrable (fun ω ↦ s.sup' hs (fun j ↦ ε j ω ^ 2)) μ :=
      integrable_sup'_sq_of_hasLaw_gaussianReal hs hε
    have hM_nn : 0 ≤ᵐ[μ] fun ω ↦ s.sup' hs (fun j ↦ ε j ω ^ 2) :=
      ae_of_all _ fun ω ↦
        (sq_nonneg (ε j₀ ω)).trans (Finset.le_sup' (fun j ↦ ε j ω ^ 2) hj₀)
    rw [hM_int.integral_eq_integral_meas_lt hM_nn]
    set t₀ : ℝ := 2 * (v : ℝ) * Real.log s.card
    have hcard_ge : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
    have hcard_pos : (0 : ℝ) < s.card := by linarith
    have ht₀_nn : 0 ≤ t₀ := mul_nonneg (by positivity) (Real.log_nonneg hcard_ge)
    let g : ℝ → ℝ := fun t ↦ if t ≤ t₀ then 1 else s.card * Real.exp (-t / (2 * (v : ℝ)))
    have hg_Ioc : IntegrableOn g (Set.Ioc 0 t₀) :=
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun
        (fun t ht ↦ (ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h).symm) measurableSet_Ioc
    have hg_Ioi : IntegrableOn g (Set.Ioi t₀) := by
      have hexp : IntegrableOn (fun t ↦ (s.card : ℝ) * Real.exp (-(2 * (v : ℝ))⁻¹ * t))
          (Set.Ioi t₀) :=
        (exp_neg_integrableOn_Ioi t₀ (by positivity : 0 < (2 * (v : ℝ))⁻¹)).const_mul
          (s.card : ℝ)
      exact hexp.congr_fun (fun t ht ↦ by
        have hnot : ¬ t ≤ t₀ := not_le.mpr (Set.mem_Ioi.mp ht)
        dsimp only [g]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
        congr 2
        ring) measurableSet_Ioi
    have hg_int : IntegrableOn g (Set.Ioi 0) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi ht₀_nn]
      exact hg_Ioc.union hg_Ioi
    have htail_anti : Antitone (fun t : ℝ ↦ μ.real {ω | t < s.sup' hs (fun j ↦ ε j ω ^ 2)}) :=
      fun _ _ hst ↦ measureReal_mono (fun _ hω ↦ hst.trans_lt hω) (measure_ne_top μ _)
    have htail_le : ∀ t ∈ Set.Ioi 0,
        μ.real {ω | t < s.sup' hs (fun j ↦ ε j ω ^ 2)} ≤ g t := fun t ht ↦ by
      dsimp only [g]
      split_ifs with hle
      · exact measureReal_le_one
      · exact measureReal_lt_sup'_sq_le hs hv_pos hε (Set.mem_Ioi.mp ht)
    have htail_int :
        IntegrableOn (fun t : ℝ ↦ μ.real {ω | t < s.sup' hs (fun j ↦ ε j ω ^ 2)}) (Set.Ioi 0) := by
      refine Integrable.mono' hg_int htail_anti.measurable.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact htail_le t ht
    have hmono := setIntegral_mono_on htail_int hg_int measurableSet_Ioi htail_le
    have hg_eval : ∫ t in Set.Ioi 0, g t = 2 * (v : ℝ) * Real.log (Real.exp 1 * s.card) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi ht₀_nn,
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hg_Ioc hg_Ioi]
      have hIoc : ∫ t in Set.Ioc 0 t₀, g t = t₀ := by
        rw [setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
          ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]
        simp [ht₀_nn]
      have hIoi : ∫ t in Set.Ioi t₀, g t = 2 * (v : ℝ) := by
        have hcongr : ∫ t in Set.Ioi t₀, g t =
            ∫ t in Set.Ioi t₀, (s.card : ℝ) * Real.exp (-t / (2 * (v : ℝ))) :=
          setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
            have hnot : ¬ t ≤ t₀ := not_le.mpr (Set.mem_Ioi.mp ht)
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
        have hexp_t₀ : Real.exp (-t₀ / (2 * (v : ℝ))) = (s.card : ℝ)⁻¹ := by
          rw [show -t₀ / (2 * (v : ℝ)) = -Real.log s.card by
            dsimp only [t₀]; field_simp [hv'.ne']]
          rw [Real.exp_neg, Real.exp_log hcard_pos]
        rw [hcongr, integral_const_mul,
          setIntegral_Ioi_exp_neg_div (by positivity : 0 < 2 * (v : ℝ)), hexp_t₀]
        calc (s.card : ℝ) * (2 * (v : ℝ) * (s.card : ℝ)⁻¹)
            = ((s.card : ℝ) * (s.card : ℝ)⁻¹) * (2 * (v : ℝ)) := by ring
          _ = 2 * (v : ℝ) := by rw [mul_inv_cancel₀ hcard_pos.ne', one_mul]
      rw [hIoc, hIoi, Real.log_mul (Real.exp_pos 1).ne' hcard_pos.ne', Real.log_exp]
      dsimp only [t₀]
      ring
    exact hmono.trans_eq hg_eval

/-- `Fin k` (`[NeZero k]`) specialization of `integrable_sup'_sq_of_hasLaw_gaussianReal`. -/
theorem integrable_sup'_sq_fin_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (k : ℕ) [NeZero k] {v : ℝ≥0} {ε : Fin k → Ω → ℝ}
    (hε : ∀ j : Fin k, HasLaw (ε j) (gaussianReal 0 v) μ) :
    Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ε j ω ^ 2)) μ :=
  integrable_sup'_sq_of_hasLaw_gaussianReal Finset.univ_nonempty fun j _ ↦ hε j

/-- `Fin k` (`[NeZero k]`) specialization of `integral_sup'_sq_le_of_hasLaw_gaussianReal`:
$$\mathbb{E}\Bigl[\max_{j < k} \varepsilon_j^2\Bigr] \le 2 v \log(e \cdot k).$$ -/
theorem integral_sup'_sq_fin_le_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (k : ℕ) [NeZero k] {v : ℝ≥0} {ε : Fin k → Ω → ℝ}
    (hε : ∀ j : Fin k, HasLaw (ε j) (gaussianReal 0 v) μ) :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ε j ω ^ 2) ∂μ ≤
      2 * (v : ℝ) * Real.log (Real.exp 1 * k) := by
  simpa [Finset.card_univ, Fintype.card_fin] using
    integral_sup'_sq_le_of_hasLaw_gaussianReal Finset.univ_nonempty (ε := ε) fun j _ ↦ hε j

end SquaredGaussianMax

/-! ### 2. Measurable Extended $\ell^2$ Inner Product -/

section SeqInner

/-- Extended $\ell^2$ inner product on $\mathbb{R}^\mathbb{N}$, defined as
$\lim_{s \to \infty} \sum_{t = 0}^s u_t v_t$ when the partial sums converge in $\mathbb{R}$ and
$0$ otherwise. -/
noncomputable def seqInner (u v : ℕ → ℝ) : ℝ := by
  classical
  exact if ∃ l : ℝ, Tendsto (fun s ↦ ∑ t ∈ Finset.range (s + 1), u t * v t) atTop (𝓝 l) then
    limUnder atTop (fun s ↦ ∑ t ∈ Finset.range (s + 1), u t * v t)
  else 0

/-- Definitional unfolding of `ProbabilityTheory.seqInner`. -/
theorem seqInner_def (u v : ℕ → ℝ) :
    seqInner u v =
      let _ := Classical.propDecidable
      if ∃ l : ℝ, Tendsto (fun s ↦ ∑ t ∈ Finset.range (s + 1), u t * v t) atTop (𝓝 l) then
        limUnder atTop (fun s ↦ ∑ t ∈ Finset.range (s + 1), u t * v t)
      else 0 := rfl

/-- When the partial sums $\sum_{t = 0}^s u_t v_t$ converge to $l$, `seqInner u v = l`. -/
theorem seqInner_eq_of_tendsto {u v : ℕ → ℝ} {l : ℝ}
    (h : Tendsto (fun s ↦ ∑ t ∈ Finset.range (s + 1), u t * v t) atTop (𝓝 l)) :
    seqInner u v = l := by
  classical
  rw [seqInner_def, ite_eq_left_iff.mpr (fun hno ↦ (hno ⟨l, h⟩).elim)]
  exact h.limUnder_eq

/-- When the partial sums $\sum_{t = 0}^s u_t v_t$ fail to converge, `seqInner u v = 0`. -/
theorem seqInner_eq_zero_of_not_tendsto {u v : ℕ → ℝ}
    (h : ¬ ∃ l : ℝ, Tendsto (fun s ↦ ∑ t ∈ Finset.range (s + 1), u t * v t) atTop (𝓝 l)) :
    seqInner u v = 0 := by
  classical
  exact ite_eq_right_iff.mpr fun hex ↦ (h hex).elim

/-- Joint measurability of `ProbabilityTheory.seqInner` on `(ℕ → ℝ) × (ℕ → ℝ)`. -/
@[fun_prop]
theorem measurable_seqInner : Measurable (Function.uncurry seqInner) := by
  classical
  let F : ℕ → (ℕ → ℝ) × (ℕ → ℝ) → ℝ :=
    fun s p ↦ ∑ t ∈ Finset.range (s + 1), p.1 t * p.2 t
  have hF_meas : ∀ s : ℕ, Measurable (F s) := fun s ↦
    Finset.measurable_sum (Finset.range (s + 1)) fun t _ ↦
      ((measurable_pi_apply t).comp measurable_fst).mul
        ((measurable_pi_apply t).comp measurable_snd)
  have hF_sm : ∀ s : ℕ, StronglyMeasurable (F s) := fun s ↦ (hF_meas s).stronglyMeasurable
  have hconv : MeasurableSet {p : (ℕ → ℝ) × (ℕ → ℝ) | ∃ l : ℝ, Tendsto (F · p) atTop (𝓝 l)} :=
    StronglyMeasurable.measurableSet_exists_tendsto hF_sm
  have hlim : Measurable (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ limUnder atTop (F · p)) :=
    (StronglyMeasurable.limUnder hF_sm).measurable
  have huncurry : Function.uncurry seqInner =
      fun p ↦ if p ∈ {p : (ℕ → ℝ) × (ℕ → ℝ) | ∃ l : ℝ, Tendsto (F · p) atTop (𝓝 l)} then
        limUnder atTop (F · p) else 0 := by
    ext p
    by_cases hp : ∃ l : ℝ, Tendsto (F · p) atTop (𝓝 l)
    · have hp' : p ∈ {p : (ℕ → ℝ) × (ℕ → ℝ) | ∃ l : ℝ, Tendsto (F · p) atTop (𝓝 l)} := hp
      simp [Function.uncurry, seqInner_def, F, hp, hp']
    · have hp' : p ∉ {p : (ℕ → ℝ) × (ℕ → ℝ) | ∃ l : ℝ, Tendsto (F · p) atTop (𝓝 l)} := hp
      simp [Function.uncurry, seqInner_def, F, hp, hp']
  rw [huncurry]
  exact Measurable.ite hconv hlim measurable_const

/-- Left partial application of `seqInner` is measurable. -/
@[fun_prop]
theorem measurable_seqInner_left (v : ℕ → ℝ) : Measurable (fun u ↦ seqInner u v) :=
  measurable_seqInner.comp (measurable_id.prodMk (measurable_const (a := v)))

/-- Right partial application of `seqInner` is measurable. -/
@[fun_prop]
theorem measurable_seqInner_right (u : ℕ → ℝ) : Measurable (fun v ↦ seqInner u v) :=
  measurable_seqInner.comp ((measurable_const (a := u)).prodMk measurable_id)

/-- Symmetry of `ProbabilityTheory.seqInner`. -/
theorem seqInner_comm (u v : ℕ → ℝ) : seqInner u v = seqInner v u := by
  classical
  have heq : (fun s ↦ ∑ t ∈ Finset.range (s + 1), u t * v t) =
      fun s ↦ ∑ t ∈ Finset.range (s + 1), v t * u t :=
    funext fun s ↦ Finset.sum_congr rfl fun t _ ↦ mul_comm (u t) (v t)
  simp only [seqInner_def, heq]

/-- Vanishing of `seqInner` on zero left argument. -/
@[simp, grind =]
theorem seqInner_zero_left (v : ℕ → ℝ) : seqInner 0 v = 0 :=
  seqInner_eq_of_tendsto (by simp)

/-- Vanishing of `seqInner` on zero right argument. -/
@[simp, grind =]
theorem seqInner_zero_right (u : ℕ → ℝ) : seqInner u 0 = 0 :=
  seqInner_eq_of_tendsto (by simp)

/-- Scalar multiplication in the left argument of `seqInner`. -/
theorem seqInner_smul_left (c : ℝ) (u v : ℕ → ℝ) :
    seqInner (c • u) v = c * seqInner u v := by
  by_cases hc : c = 0
  · subst hc; simp [show (0 : ℝ) • u = 0 by ext; simp]
  · have heq : (fun s ↦ ∑ t ∈ Finset.range (s + 1), (c • u) t * v t) =
        fun s ↦ c * ∑ t ∈ Finset.range (s + 1), u t * v t := by
      ext s; simp [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
    by_cases h : ∃ l : ℝ, Tendsto (fun s ↦ ∑ t ∈ Finset.range (s + 1), u t * v t) atTop (𝓝 l)
    · obtain ⟨l, hl⟩ := h
      rw [seqInner_eq_of_tendsto hl]
      exact seqInner_eq_of_tendsto (by rw [heq]; exact hl.const_mul c)
    · have hnot : ¬ ∃ l : ℝ,
          Tendsto (fun s ↦ ∑ t ∈ Finset.range (s + 1), (c • u) t * v t) atTop (𝓝 l) := by
        rintro ⟨l, hl⟩
        rw [heq] at hl
        exact h ⟨c⁻¹ * l, by simpa [hc] using hl.const_mul c⁻¹⟩
      rw [seqInner_eq_zero_of_not_tendsto h, seqInner_eq_zero_of_not_tendsto hnot, mul_zero]

/-- Negation in the left argument of `seqInner`. -/
theorem seqInner_neg_left (u v : ℕ → ℝ) : seqInner (-u) v = -seqInner u v := by
  simpa using seqInner_smul_left (-1) u v

/-- Additivity of `seqInner` in the left argument when both partial-sum sequences converge. -/
theorem seqInner_add_left_of_tendsto {u₁ u₂ v : ℕ → ℝ} {l₁ l₂ : ℝ}
    (h₁ : Tendsto (fun s ↦ ∑ t ∈ Finset.range (s + 1), u₁ t * v t) atTop (𝓝 l₁))
    (h₂ : Tendsto (fun s ↦ ∑ t ∈ Finset.range (s + 1), u₂ t * v t) atTop (𝓝 l₂)) :
    seqInner (u₁ + u₂) v = seqInner u₁ v + seqInner u₂ v := by
  rw [seqInner_eq_of_tendsto h₁, seqInner_eq_of_tendsto h₂]
  refine seqInner_eq_of_tendsto ?_
  have hsum : (fun s ↦ ∑ t ∈ Finset.range (s + 1), (u₁ + u₂) t * v t) =
      fun s ↦ (∑ t ∈ Finset.range (s + 1), u₁ t * v t) +
        (∑ t ∈ Finset.range (s + 1), u₂ t * v t) := by
    ext s; simp [add_mul, Finset.sum_add_distrib]
  rw [hsum]
  exact h₁.add h₂

/-- Subtractivity of `seqInner` in the left argument when both partial-sum sequences converge. -/
theorem seqInner_sub_left_of_tendsto {u₁ u₂ v : ℕ → ℝ} {l₁ l₂ : ℝ}
    (h₁ : Tendsto (fun s ↦ ∑ t ∈ Finset.range (s + 1), u₁ t * v t) atTop (𝓝 l₁))
    (h₂ : Tendsto (fun s ↦ ∑ t ∈ Finset.range (s + 1), u₂ t * v t) atTop (𝓝 l₂)) :
    seqInner (u₁ - u₂) v = seqInner u₁ v - seqInner u₂ v := by
  rw [sub_eq_add_neg]
  have h₂neg : Tendsto (fun s ↦ ∑ t ∈ Finset.range (s + 1), (-u₂) t * v t) atTop (𝓝 (-l₂)) := by
    have heq : (fun s ↦ ∑ t ∈ Finset.range (s + 1), (-u₂) t * v t) =
        fun s ↦ -(∑ t ∈ Finset.range (s + 1), u₂ t * v t) := by
      ext s; simp [Finset.sum_neg_distrib]
    rw [heq]; exact h₂.neg
  rw [seqInner_add_left_of_tendsto h₁ h₂neg, seqInner_neg_left, sub_eq_add_neg]

private lemma tendsto_sum_range_succ_inner (u v : lp (fun _ : ℕ ↦ ℝ) 2) :
    Tendsto (fun s ↦ ∑ t ∈ Finset.range (s + 1), u t * v t) atTop (𝓝 ⟪u, v⟫_ℝ) := by
  have hsum : HasSum (fun t : ℕ ↦ u t * v t) ⟪u, v⟫_ℝ := by
    simpa only [RCLike.inner_apply (𝕜 := ℝ), conj_trivial, mul_comm] using
      lp.hasSum_inner (𝕜 := ℝ) u v
  exact hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- On `lp (fun _ : ℕ ↦ ℝ) 2`, `ProbabilityTheory.seqInner` agrees with the Hilbert space inner
product `⟪u, v⟫_ℝ`. -/
theorem seqInner_eq_inner_of_memℓp (u v : lp (fun _ : ℕ ↦ ℝ) 2) :
    seqInner u v = ⟪u, v⟫_ℝ :=
  seqInner_eq_of_tendsto (tendsto_sum_range_succ_inner u v)

/-- On square-summable sequences `Memℓp u 2` and `Memℓp v 2`, `seqInner u v` equals
`∑' t, u t * v t`. -/
theorem seqInner_eq_tsum_of_memℓp {u v : ℕ → ℝ} (hu : Memℓp u 2) (hv : Memℓp v 2) :
    seqInner u v = ∑' t, u t * v t := by
  let u' : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨u, hu⟩
  let v' : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨v, hv⟩
  rw [show seqInner u v = seqInner u' v' from rfl, seqInner_eq_inner_of_memℓp u' v',
    lp.inner_eq_tsum]
  refine tsum_congr fun t ↦ ?_
  simp [u', v', mul_comm]

end SeqInner

/-! ### 3. Infinite Shifted Gaussian Sequence Measures -/

section ShiftedGaussianSeq

/-- Infinite product Gaussian sequence measure
$\bigotimes_{i \in \mathbb{N}} \mathcal{N}(\theta_i, v)$ on $\mathbb{R}^\mathbb{N}$. -/
noncomputable def shiftedGaussianSeq (v : ℝ≥0) (θ : ℕ → ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun i ↦ gaussianReal (θ i) v

/-- Definitional unfolding of `ProbabilityTheory.shiftedGaussianSeq`. -/
theorem shiftedGaussianSeq_def (v : ℝ≥0) (θ : ℕ → ℝ) :
    shiftedGaussianSeq v θ = Measure.infinitePi fun i ↦ gaussianReal (θ i) v := rfl

/-- `ProbabilityTheory.shiftedGaussianSeq v θ` is a probability measure for all `v` and `θ`. -/
instance isProbabilityMeasure_shiftedGaussianSeq (v : ℝ≥0) (θ : ℕ → ℝ) :
    IsProbabilityMeasure (shiftedGaussianSeq v θ) := by
  rw [shiftedGaussianSeq_def]; infer_instance

/-- Every coordinate projection of `shiftedGaussianSeq v θ` has marginal law
`gaussianReal (θ i) v`. -/
@[simp]
theorem shiftedGaussianSeq_map_eval (v : ℝ≥0) (θ : ℕ → ℝ) (i : ℕ) :
    (shiftedGaussianSeq v θ).map (fun u ↦ u i) = gaussianReal (θ i) v := by
  rw [shiftedGaussianSeq_def, Measure.infinitePi_map_eval]

/-- Coordinate evaluation `u ↦ u i` has law `gaussianReal (θ i) v` under
`shiftedGaussianSeq v θ`. -/
theorem hasLaw_eval_shiftedGaussianSeq (v : ℝ≥0) (θ : ℕ → ℝ) (i : ℕ) :
    HasLaw (fun u : ℕ → ℝ ↦ u i) (gaussianReal (θ i) v) (shiftedGaussianSeq v θ) where
  aemeasurable := (measurable_pi_apply i).aemeasurable
  map_eq := shiftedGaussianSeq_map_eval v θ i

/-- Coordinates of `shiftedGaussianSeq v θ` are mutually independent. -/
theorem iIndepFun_eval_shiftedGaussianSeq (v : ℝ≥0) (θ : ℕ → ℝ) :
    iIndepFun (fun i (u : ℕ → ℝ) ↦ u i) (shiftedGaussianSeq v θ) := by
  rw [shiftedGaussianSeq_def]
  exact TauCeti.Probability.iIndepFun_eval_infinitePi fun i ↦ gaussianReal (θ i) v

/-- Coordinatewise translation shifts the mean sequence of `shiftedGaussianSeq`. -/
@[simp]
theorem shiftedGaussianSeq_map_add (v : ℝ≥0) (θ η : ℕ → ℝ) :
    (shiftedGaussianSeq v θ).map (fun u i ↦ u i + η i) = shiftedGaussianSeq v (θ + η) := by
  rw [shiftedGaussianSeq_def, shiftedGaussianSeq_def,
    Measure.infinitePi_map_pi (f := fun i (x : ℝ) ↦ x + η i) _
      fun i ↦ measurable_id.add_const (η i)]
  congr 1
  funext i
  exact gaussianReal_map_add_const (η i)

/-- Coordinatewise subtraction shifts the mean sequence of `shiftedGaussianSeq`. -/
@[simp]
theorem shiftedGaussianSeq_map_sub (v : ℝ≥0) (θ η : ℕ → ℝ) :
    (shiftedGaussianSeq v θ).map (fun u i ↦ u i - η i) = shiftedGaussianSeq v (θ - η) := by
  rw [shiftedGaussianSeq_def, shiftedGaussianSeq_def,
    Measure.infinitePi_map_pi (f := fun i (x : ℝ) ↦ x - η i) _
      fun i ↦ measurable_id.sub_const (η i)]
  congr 1
  funext i
  exact gaussianReal_map_sub_const (η i)

private lemma hasLaw_sum_range_sub_shiftedGaussianSeq (v : ℝ≥0) (θ : ℕ → ℝ)
    (w : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    HasLaw (fun u : ℕ → ℝ ↦ ∑ t ∈ Finset.range n, (u t - θ t) * w t)
      (gaussianReal 0 (v * ∑ t ∈ Finset.range n, NNReal.mk (w t ^ 2) (sq_nonneg _)))
      (shiftedGaussianSeq v θ) := by
  let μ := shiftedGaussianSeq v θ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun t u ↦ (u t - θ t) * w t
  have hX_meas : ∀ t, Measurable (X t) := fun t ↦
    ((measurable_pi_apply t).sub measurable_const).mul measurable_const
  have hX_indep : iIndepFun X μ :=
    (iIndepFun_eval_shiftedGaussianSeq v θ).comp (fun t x ↦ (x - θ t) * w t)
      fun t ↦ (measurable_id.sub measurable_const).mul measurable_const
  have hX_law : ∀ t, HasLaw (X t) (gaussianReal 0 (v * NNReal.mk (w t ^ 2) (sq_nonneg _))) μ :=
    fun t ↦ by
      have hsub := gaussianReal_sub_const (hasLaw_eval_shiftedGaussianSeq v θ t) (θ t)
      rw [sub_self] at hsub
      have hmul := gaussianReal_mul_const hsub (w t)
      simpa only [X, mul_zero, mul_comm _ v] using hmul
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, gaussianReal_zero_var]
    exact hasLaw_dirac_of_ae_eq (ae_of_all μ fun _ ↦ rfl)
  | succ k ih =>
    have hind : IndepFun (fun u ↦ ∑ t ∈ Finset.range k, X t u) (X k) μ := by
      have h := hX_indep.indepFun_finsetSum_of_notMem₀ (fun t ↦ (hX_meas t).aemeasurable)
        (Finset.notMem_range_self (n := k))
      simpa only [Finset.sum_fn] using h
    have hsum := IndepFun.hasLaw_add ih (hX_law k) hind
    rw [gaussianReal_conv_gaussianReal, zero_add] at hsum
    have hvar : v * ∑ t ∈ Finset.range (k + 1), NNReal.mk (w t ^ 2) (sq_nonneg _) =
        v * ∑ t ∈ Finset.range k, NNReal.mk (w t ^ 2) (sq_nonneg _) +
          v * NNReal.mk (w k ^ 2) (sq_nonneg _) := by
      rw [Finset.sum_range_succ, mul_add]
    rw [hvar]
    exact hsum.congr (ae_of_all μ fun u ↦ by
      dsimp only [Pi.add_apply, X]
      exact Finset.sum_range_succ (fun t ↦ (u t - θ t) * w t) k)

private lemma martingale_sum_range_sub_shiftedGaussianSeq (v : ℝ≥0) (θ : ℕ → ℝ)
    (w : lp (fun _ : ℕ ↦ ℝ) 2) :
    Martingale (fun s u ↦ ∑ t ∈ Finset.range (s + 1), (u t - θ t) * w t)
      (Filtration.piLE (X := fun _ : ℕ ↦ ℝ)) (shiftedGaussianSeq v θ) := by
  let μ := shiftedGaussianSeq v θ
  let ℱ := Filtration.piLE (X := fun _ : ℕ ↦ ℝ)
  let M : ℕ → (ℕ → ℝ) → ℝ := fun s u ↦ ∑ t ∈ Finset.range (s + 1), (u t - θ t) * w t
  change Martingale M ℱ μ
  have hM_adapted : StronglyAdapted ℱ M := fun s ↦ by
    refine Finset.stronglyMeasurable_fun_sum (Finset.range (s + 1)) fun t ht ↦ ?_
    have hts : t ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hcoord : Measurable[ℱ s] (fun u : ℕ → ℝ ↦ u t) :=
      (@measurable_pi_apply (Set.Iic s) (fun _ ↦ ℝ) (fun _ ↦ inferInstance) ⟨t, hts⟩).comp
        (@comap_measurable (ℕ → ℝ) (Set.Iic s → ℝ) MeasurableSpace.pi (Preorder.restrictLe s))
    exact (((hcoord.sub measurable_const).mul measurable_const).stronglyMeasurable)
  refine ⟨hM_adapted, fun i j hij ↦ ?_⟩
  have hsplit : M j = M i + fun u ↦ ∑ t ∈ Finset.Ico (i + 1) (j + 1), (u t - θ t) * w t := by
    ext u
    dsimp only [M, Pi.add_apply]
    exact (Finset.sum_range_add_sum_Ico (fun t ↦ (u t - θ t) * w t) (Nat.succ_le_succ hij)).symm
  have hInt_X : ∀ t : ℕ, Integrable (fun u : ℕ → ℝ ↦ (u t - θ t) * w t) μ := fun t ↦
    (((hasLaw_eval_shiftedGaussianSeq v θ t).integrable
      ((memLp_id_gaussianReal (μ := θ t) (v := v) 1).integrable le_rfl)).sub
      (integrable_const (θ t))).mul_const (w t)
  have hInt_Mi : Integrable (M i) μ :=
    integrable_finsetSum (Finset.range (i + 1)) fun t _ ↦ hInt_X t
  have hInt_tail : Integrable (fun u ↦ ∑ t ∈ Finset.Ico (i + 1) (j + 1), (u t - θ t) * w t) μ :=
    integrable_finsetSum (Finset.Ico (i + 1) (j + 1)) fun t _ ↦ hInt_X t
  rw [hsplit]
  refine (condExp_add hInt_Mi hInt_tail (ℱ i)).trans ?_
  have hcond_Mi : μ[M i | ℱ i] = M i :=
    condExp_of_stronglyMeasurable (ℱ.le i) (hM_adapted i) hInt_Mi
  have hcond_tail :
      μ[fun u ↦ ∑ t ∈ Finset.Ico (i + 1) (j + 1), (u t - θ t) * w t | ℱ i] =ᵐ[μ] 0 := by
    have hsum_cond :
        μ[fun u ↦ ∑ t ∈ Finset.Ico (i + 1) (j + 1), (u t - θ t) * w t | ℱ i] =ᵐ[μ]
          ∑ t ∈ Finset.Ico (i + 1) (j + 1), μ[fun u ↦ (u t - θ t) * w t | ℱ i] := by
      simpa only [Finset.sum_fn] using
        condExp_finsetSum (s := Finset.Ico (i + 1) (j + 1)) (fun t _ ↦ hInt_X t) (ℱ i)
    have hterm_zero : ∀ t ∈ Finset.Ico (i + 1) (j + 1),
        μ[fun u : ℕ → ℝ ↦ (u t - θ t) * w t | ℱ i] =ᵐ[μ] 0 := fun t ht ↦ by
      have hit : i < t := Nat.lt_of_succ_le (Finset.mem_Ico.mp ht).1
      have hdisj : Disjoint ({t} : Set ℕ) (Set.Iic i) := by
        rw [Set.disjoint_singleton_left]
        exact not_le_of_gt hit
      have hind_dom : IndepFun (fun u : ℕ → ℝ ↦ ({t} : Set ℕ).domRestrict u)
          (fun u : ℕ → ℝ ↦ (Set.Iic i).domRestrict u) μ := by
        rw [show μ = Measure.infinitePi fun k ↦ gaussianReal (θ k) v from rfl]
        exact TauCeti.Probability.indepFun_domRestrict_infinitePi
          (fun k ↦ gaussianReal (θ k) v) hdisj
      let φ : (({t} : Set ℕ) → ℝ) → ℝ := fun y ↦ (y ⟨t, rfl⟩ - θ t) * w t
      have hφ : Measurable φ :=
        ((@measurable_pi_apply ({t} : Set ℕ) (fun _ ↦ ℝ) _ ⟨t, rfl⟩).sub
          measurable_const).mul measurable_const
      have hXt_meas : Measurable (fun u : ℕ → ℝ ↦ (u t - θ t) * w t) :=
        ((measurable_pi_apply t).sub measurable_const).mul measurable_const
      have hind : IndepFun (fun u : ℕ → ℝ ↦ (u t - θ t) * w t) (Preorder.restrictLe i) μ :=
        hind_dom.comp hφ measurable_id
      have hsm_comap : StronglyMeasurable[MeasurableSpace.comap
          (fun u : ℕ → ℝ ↦ (u t - θ t) * w t) inferInstance]
          (fun u : ℕ → ℝ ↦ (u t - θ t) * w t) :=
        (@comap_measurable (ℕ → ℝ) ℝ inferInstance
          (fun u : ℕ → ℝ ↦ (u t - θ t) * w t)).stronglyMeasurable
      have hce := condExp_indep_eq hXt_meas.comap_le (ℱ.le i) hsm_comap hind
      have hint_zero : ∫ u : ℕ → ℝ, (u t - θ t) * w t ∂μ = 0 := by
        rw [integral_mul_const, integral_sub
          ((hasLaw_eval_shiftedGaussianSeq v θ t).integrable
            ((memLp_id_gaussianReal (μ := θ t) (v := v) 1).integrable le_rfl))
          (integrable_const (θ t)),
          (hasLaw_eval_shiftedGaussianSeq v θ t).integral_eq, integral_id_gaussianReal,
          integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, zero_mul]
      exact hce.trans (ae_of_all _ fun _ ↦ hint_zero)
    refine hsum_cond.trans ?_
    filter_upwards [(Finset.eventually_all _).mpr hterm_zero] with u hu
    simpa only [Finset.sum_apply, Pi.zero_apply] using Finset.sum_eq_zero hu
  filter_upwards [hcond_tail] with u hu
  simp [hcond_Mi, hu]

private lemma sum_range_sq_le_norm_sq (w : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    ∑ t ∈ Finset.range n, w t ^ 2 ≤ ‖w‖ ^ 2 := by
  have htsum : ∑' t : ℕ, w t ^ 2 = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq w, lp.inner_eq_tsum]
    refine tsum_congr fun t ↦ ?_
    simp [sq]
  rw [← htsum]
  have hsum : Summable (fun t : ℕ ↦ w t ^ 2) := by
    simpa only [RCLike.inner_apply (𝕜 := ℝ), conj_trivial, ← sq] using
      lp.summable_inner (𝕜 := ℝ) w w
  exact hsum.sum_le_tsum (Finset.range n) (fun _ _ ↦ sq_nonneg _)

/-- Under `shiftedGaussianSeq v θ`, the centered partial sums
$\sum_{t = 0}^s (u_t - \theta_t) w_t$ converge almost surely for every
$\theta : \mathbb{N} \to \mathbb{R}$ and $w \in \ell^2(\mathbb{N}, \mathbb{R})$, proved via
martingale convergence. -/
theorem ae_tendsto_sum_sub_shiftedGaussianSeq (v : ℝ≥0) (θ : ℕ → ℝ)
    (w : lp (fun _ : ℕ ↦ ℝ) 2) :
    ∀ᵐ u ∂shiftedGaussianSeq v θ,
      Tendsto (fun s ↦ ∑ t ∈ Finset.range (s + 1), (u t - θ t) * w t) atTop
        (𝓝 (seqInner (fun t ↦ u t - θ t) w)) := by
  let μ := shiftedGaussianSeq v θ
  let M : ℕ → (ℕ → ℝ) → ℝ := fun s u ↦ ∑ t ∈ Finset.range (s + 1), (u t - θ t) * w t
  let R : ℝ≥0 := NNReal.mk (Real.sqrt ((v : ℝ) * ‖w‖ ^ 2)) (Real.sqrt_nonneg _)
  have hM := martingale_sum_range_sub_shiftedGaussianSeq v θ w
  have hbdd : ∀ s : ℕ, eLpNorm (M s) 1 μ ≤ R := fun s ↦ by
    let v_s : ℝ≥0 := v * ∑ t ∈ Finset.range (s + 1), NNReal.mk (w t ^ 2) (sq_nonneg _)
    have hlaw := hasLaw_sum_range_sub_shiftedGaussianSeq v θ w (s + 1)
    have heLp : eLpNorm (M s) 1 μ = ENNReal.ofReal (Real.sqrt (2 * (v_s : ℝ) / Real.pi)) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hlaw.aemeasurable.aestronglyMeasurable]
      simp_rw [Real.eNorm_eq_ofReal_abs]
      rw [hlaw.lintegral_comp (continuous_abs.measurable.ennreal_ofReal).aemeasurable]
      rw [← ofReal_integral_eq_lintegral_ofReal
        (TauCeti.Probability.integrable_abs_gaussianReal 0 v_s) (ae_of_all _ fun _ ↦ abs_nonneg _)]
      rw [TauCeti.Probability.integral_abs_gaussianReal v_s]
    have hle_vs : 2 * (v_s : ℝ) / Real.pi ≤ (v : ℝ) * ‖w‖ ^ 2 := by
      have h2pi : 2 * (v_s : ℝ) / Real.pi ≤ (v_s : ℝ) := by
        rw [show 2 * (v_s : ℝ) / Real.pi = (v_s : ℝ) * (2 / Real.pi) by ring]
        exact mul_le_of_le_one_right v_s.coe_nonneg ((div_le_one Real.pi_pos).mpr Real.two_le_pi)
      have hvs_le : (v_s : ℝ) ≤ (v : ℝ) * ‖w‖ ^ 2 := by
        dsimp only [v_s]
        push_cast
        exact mul_le_mul_of_nonneg_left (sum_range_sq_le_norm_sq w (s + 1)) v.coe_nonneg
      exact h2pi.trans hvs_le
    rw [heLp, show (R : ℝ≥0∞) = ENNReal.ofReal (R : ℝ) from ENNReal.ofReal_coe_nnreal.symm]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hle_vs)
  filter_upwards [hM.submartingale.exists_ae_tendsto_of_bdd
    ((iSup_le hbdd).trans_lt ENNReal.coe_lt_top)] with u ⟨c, hc⟩
  rwa [seqInner_eq_of_tendsto hc]

/-- Under `shiftedGaussianSeq v θ` with $\theta, w \in \ell^2(\mathbb{N}, \mathbb{R})$, the partial
sums $\sum_{t = 0}^s u_t w_t$ converge almost surely to `seqInner u w`. -/
theorem ae_tendsto_sum_shiftedGaussianSeq (v : ℝ≥0) (θ w : lp (fun _ : ℕ ↦ ℝ) 2) :
    ∀ᵐ u ∂shiftedGaussianSeq v θ,
      Tendsto (fun s ↦ ∑ t ∈ Finset.range (s + 1), u t * w t) atTop (𝓝 (seqInner u w)) := by
  have hθw := tendsto_sum_range_succ_inner θ w
  filter_upwards [ae_tendsto_sum_sub_shiftedGaussianSeq v θ w] with u hu
  have hadd : Tendsto (fun s ↦ ∑ t ∈ Finset.range (s + 1), u t * w t) atTop
      (𝓝 (seqInner (fun t ↦ u t - θ t) w + ⟪θ, w⟫_ℝ)) := by
    have heq : (fun s ↦ ∑ t ∈ Finset.range (s + 1), u t * w t) =
        fun s ↦ (∑ t ∈ Finset.range (s + 1), (u t - θ t) * w t) +
          (∑ t ∈ Finset.range (s + 1), θ t * w t) := by
      ext s
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [heq]
    exact hu.add hθw
  rwa [seqInner_eq_of_tendsto hadd]

/-- For $\theta, w \in \ell^2(\mathbb{N}, \mathbb{R})$ and $v \ge 0$, the measurable extended inner
product `u ↦ seqInner u w` has exact Gaussian law
`gaussianReal ⟪θ, w⟫_ℝ (v * ‖w‖₊ ^ 2)` under `shiftedGaussianSeq v θ`. -/
theorem hasLaw_seqInner_shiftedGaussianSeq (v : ℝ≥0) (θ w : lp (fun _ : ℕ ↦ ℝ) 2) :
    HasLaw (fun u ↦ seqInner u w) (gaussianReal ⟪θ, w⟫_ℝ (v * ‖w‖₊ ^ 2))
      (shiftedGaussianSeq v θ) := by
  let μ := shiftedGaussianSeq v θ
  have hmeas : Measurable (fun u ↦ seqInner u w) := measurable_seqInner_left w
  refine ⟨hmeas.aemeasurable, ?_⟩
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  have hS_law : ∀ s : ℕ,
      HasLaw (fun u : ℕ → ℝ ↦ ∑ t ∈ Finset.range (s + 1), u t * w t)
        (gaussianReal (∑ t ∈ Finset.range (s + 1), θ t * w t)
          (v * ∑ t ∈ Finset.range (s + 1), NNReal.mk (w t ^ 2) (sq_nonneg _))) μ := fun s ↦ by
    have hsub := gaussianReal_add_const (hasLaw_sum_range_sub_shiftedGaussianSeq v θ w (s + 1))
      (∑ t ∈ Finset.range (s + 1), θ t * w t)
    rw [zero_add] at hsub
    refine hsub.congr (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hchar_s : ∀ s : ℕ,
      ∫ u, Complex.exp (ξ * (∑ t ∈ Finset.range (s + 1), u t * w t) * Complex.I) ∂μ =
        Complex.exp (ξ * (∑ t ∈ Finset.range (s + 1), θ t * w t) * Complex.I -
          ((v * ∑ t ∈ Finset.range (s + 1), NNReal.mk (w t ^ 2) (sq_nonneg _) : ℝ≥0) : ℝ) *
            ξ ^ 2 / 2) := fun s ↦ by
    have h1 : charFun (μ.map fun u ↦ ∑ t ∈ Finset.range (s + 1), u t * w t) ξ =
        ∫ u, Complex.exp (ξ * (∑ t ∈ Finset.range (s + 1), u t * w t) * Complex.I) ∂μ := by
      rw [charFun_apply_real, integral_map (hS_law s).aemeasurable (by fun_prop)]
    rw [← h1, (hS_law s).map_eq, charFun_gaussianReal]
  have hLHS :
      Tendsto (fun s ↦ ∫ u, Complex.exp (ξ * (∑ t ∈ Finset.range (s + 1), u t * w t) *
        Complex.I) ∂μ) atTop (𝓝 (charFun (μ.map (fun u ↦ seqInner u w)) ξ)) := by
    rw [charFun_apply_real, integral_map hmeas.aemeasurable (by fun_prop)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun s ↦ ?_) (integrable_const 1) (fun s ↦ ae_of_all _ fun u ↦ ?_) ?_
    · exact (Complex.continuous_exp.measurable.comp ((measurable_const.mul
        (Complex.measurable_ofReal.comp (Finset.measurable_sum (Finset.range (s + 1))
          fun t _ ↦ (measurable_pi_apply t).mul measurable_const))).mul
        measurable_const)).aestronglyMeasurable
    · rw [show (ξ : ℂ) * ↑(∑ t ∈ Finset.range (s + 1), u t * w t) * Complex.I =
          ↑(ξ * ∑ t ∈ Finset.range (s + 1), u t * w t) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [ae_tendsto_sum_shiftedGaussianSeq v θ w] with u hu
      exact Complex.continuous_exp.continuousAt.tendsto.comp
        (((tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hu)).mul
          tendsto_const_nhds))
  have hRHS :
      Tendsto (fun s ↦ Complex.exp (ξ * (∑ t ∈ Finset.range (s + 1), θ t * w t) * Complex.I -
          ((v * ∑ t ∈ Finset.range (s + 1), NNReal.mk (w t ^ 2) (sq_nonneg _) : ℝ≥0) : ℝ) *
            ξ ^ 2 / 2))
        atTop (𝓝 (charFun (gaussianReal ⟪θ, w⟫_ℝ (v * ‖w‖₊ ^ 2)) ξ)) := by
    rw [charFun_gaussianReal]
    have hmean := tendsto_sum_range_succ_inner θ w
    have hvar : Tendsto (fun s ↦
        ((v * ∑ t ∈ Finset.range (s + 1), NNReal.mk (w t ^ 2) (sq_nonneg _) : ℝ≥0) : ℝ))
        atTop (𝓝 (((v * ‖w‖₊ ^ 2 : ℝ≥0) : ℝ))) := by
      have htsum : HasSum (fun t : ℕ ↦ w t ^ 2) (‖w‖ ^ 2) := by
        simpa only [RCLike.inner_apply (𝕜 := ℝ), conj_trivial, ← sq, real_inner_self_eq_norm_sq]
          using lp.hasSum_inner (𝕜 := ℝ) w w
      have hw : Tendsto (fun s ↦ ∑ t ∈ Finset.range (s + 1), w t ^ 2) atTop (𝓝 (‖w‖ ^ 2)) :=
        htsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      have heq : (fun s ↦ ((v * ∑ t ∈ Finset.range (s + 1),
            NNReal.mk (w t ^ 2) (sq_nonneg _) : ℝ≥0) : ℝ)) =
          fun s ↦ (v : ℝ) * ∑ t ∈ Finset.range (s + 1), w t ^ 2 := by
        ext s; push_cast; rfl
      rw [heq, NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm]
      exact tendsto_const_nhds.mul hw
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      ((((tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hmean)).mul
        tendsto_const_nhds).sub
        (((Complex.continuous_ofReal.continuousAt.tendsto.comp hvar).mul
          tendsto_const_nhds).div_const 2)))
  exact tendsto_nhds_unique (hLHS.congr fun s ↦ hchar_s s) hRHS

private lemma measurable_add_seq : Measurable (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ p.1 + p.2) :=
  measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).add ((measurable_pi_apply i).comp measurable_snd)

private def pairGaussianSeqFactor (v₁ v₂ : ℝ≥0) (θ₁ θ₂ : ℕ → ℝ) (b : Bool) (i : ℕ) :
    Measure ℝ :=
  if b then gaussianReal (θ₁ i) v₁ else gaussianReal (θ₂ i) v₂

private instance isProbabilityMeasure_pairGaussianSeqFactor (v₁ v₂ : ℝ≥0) (θ₁ θ₂ : ℕ → ℝ)
    (b : Bool) (i : ℕ) : IsProbabilityMeasure (pairGaussianSeqFactor v₁ v₂ θ₁ θ₂ b i) := by
  cases b <;> dsimp [pairGaussianSeqFactor] <;> infer_instance

/-- Additive convolution / semigroup identity for `shiftedGaussianSeq`: the sum of independent
samples from `shiftedGaussianSeq v₁ θ₁` and `shiftedGaussianSeq v₂ θ₂` has law
`shiftedGaussianSeq (v₁ + v₂) (θ₁ + θ₂)`. -/
theorem map_add_prod_shiftedGaussianSeq (v₁ v₂ : ℝ≥0) (θ₁ θ₂ : ℕ → ℝ) :
    ((shiftedGaussianSeq v₁ θ₁).prod (shiftedGaussianSeq v₂ θ₂)).map
        (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ p.1 + p.2) =
      shiftedGaussianSeq (v₁ + v₂) (θ₁ + θ₂) := by
  let μ := pairGaussianSeqFactor v₁ v₂ θ₁ θ₂
  let Q₁ : Measure (Bool → ℕ → ℝ) := Measure.infinitePi fun b : Bool ↦ Measure.infinitePi (μ b)
  let Q₂ : Measure (ℕ → Bool → ℝ) :=
    Measure.infinitePi fun i : ℕ ↦ Measure.infinitePi fun b ↦ μ b i
  have hQ₁_prod : Q₁.map (fun h : Bool → ℕ → ℝ ↦ (h true, h false)) =
      (shiftedGaussianSeq v₁ θ₁).prod (shiftedGaussianSeq v₂ θ₂) := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    have hm : Measurable (fun h : Bool → ℕ → ℝ ↦ (h true, h false)) :=
      (measurable_pi_apply true).prodMk (measurable_pi_apply false)
    rw [Measure.map_apply hm (hs.prod ht)]
    have hpre : (fun h : Bool → ℕ → ℝ ↦ (h true, h false)) ⁻¹' (s ×ˢ t) =
        ((Finset.univ : Finset Bool) : Set Bool).pi (fun b ↦ if b then s else t) := by
      ext h
      simp only [Set.mem_preimage, Set.mem_prod, Finset.coe_univ, Set.mem_univ_pi,
        Bool.forall_bool]
      tauto
    rw [hpre]
    have hpi : Q₁ (((Finset.univ : Finset Bool) : Set Bool).pi (fun b ↦ if b then s else t)) =
        ∏ b ∈ (Finset.univ : Finset Bool),
          (Measure.infinitePi (μ b)) (if b then s else t) := by
      refine Measure.infinitePi_pi (fun b ↦ Measure.infinitePi (μ b)) fun b _ ↦ ?_
      cases b <;> simpa using ‹_›
    rw [hpi]
    have hT : pairGaussianSeqFactor v₁ v₂ θ₁ θ₂ true = fun i ↦ gaussianReal (θ₁ i) v₁ := rfl
    have hF : pairGaussianSeqFactor v₁ v₂ θ₁ θ₂ false = fun i ↦ gaussianReal (θ₂ i) v₂ := rfl
    simp [shiftedGaussianSeq_def, μ, hT, hF]
  let swapB : (Bool × ℕ → ℝ) ≃ᵐ (ℕ × Bool → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (Equiv.prodComm ℕ Bool)).symm
  let e : (Bool → ℕ → ℝ) ≃ᵐ (ℕ → Bool → ℝ) :=
    ((MeasurableEquiv.curry Bool ℕ ℝ).symm.trans swapB).trans
      (MeasurableEquiv.curry ℕ Bool ℝ)
  have hQ₁_swap : Q₁.map e = Q₂ := by
    have h1 : (Measure.infinitePi fun p : Bool × ℕ ↦ μ p.1 p.2).map
        (MeasurableEquiv.curry Bool ℕ ℝ) = Q₁ :=
      Measure.infinitePi_map_curry μ
    have h2 : (Measure.infinitePi fun p : Bool × ℕ ↦ μ p.1 p.2).map swapB =
        Measure.infinitePi fun p : ℕ × Bool ↦ μ p.2 p.1 := by
      rw [MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq]
      exact (Measure.infinitePi_map_piCongrLeft (X := fun _ ↦ ℝ)
        (fun p : Bool × ℕ ↦ μ p.1 p.2) (Equiv.prodComm ℕ Bool)).symm
    have h3 : (Measure.infinitePi fun p : ℕ × Bool ↦ μ p.2 p.1).map
        (MeasurableEquiv.curry ℕ Bool ℝ) = Q₂ :=
      Measure.infinitePi_map_curry (fun i b ↦ μ b i)
    rw [← h1, Measure.map_map e.measurable (MeasurableEquiv.curry Bool ℕ ℝ).measurable]
    have hcomp : (e : (Bool → ℕ → ℝ) → (ℕ → Bool → ℝ)) ∘
        (MeasurableEquiv.curry Bool ℕ ℝ) =
        (MeasurableEquiv.curry ℕ Bool ℝ) ∘ swapB := by
      ext f i b
      simp [e]
    rw [hcomp, ← Measure.map_map (MeasurableEquiv.curry ℕ Bool ℝ).measurable swapB.measurable,
      h2, h3]
  have hQ₂_add : Q₂.map (fun q : ℕ → Bool → ℝ ↦ fun i ↦ q i true + q i false) =
      shiftedGaussianSeq (v₁ + v₂) (θ₁ + θ₂) := by
    have hadd_meas : ∀ i : ℕ, Measurable (fun r : Bool → ℝ ↦ r true + r false) := fun _ ↦
      (measurable_pi_apply true).add (measurable_pi_apply false)
    rw [show Q₂ = Measure.infinitePi fun i ↦ Measure.infinitePi fun b ↦ μ b i from rfl,
      Measure.infinitePi_map_pi _ hadd_meas, shiftedGaussianSeq_def]
    congr 1
    funext i
    have hind : IndepFun (fun r : Bool → ℝ ↦ r true) (fun r : Bool → ℝ ↦ r false)
        (Measure.infinitePi fun b ↦ μ b i) :=
      (TauCeti.Probability.iIndepFun_eval_infinitePi (fun b ↦ μ b i)).indepFun (by decide)
    have htrue : HasLaw (fun r : Bool → ℝ ↦ r true) (gaussianReal (θ₁ i) v₁)
        (Measure.infinitePi fun b ↦ μ b i) :=
      ⟨(measurable_pi_apply true).aemeasurable, by
        simpa [μ, pairGaussianSeqFactor] using Measure.infinitePi_map_eval (fun b ↦ μ b i) true⟩
    have hfalse : HasLaw (fun r : Bool → ℝ ↦ r false) (gaussianReal (θ₂ i) v₂)
        (Measure.infinitePi fun b ↦ μ b i) :=
      ⟨(measurable_pi_apply false).aemeasurable, by
        simpa [μ, pairGaussianSeqFactor] using Measure.infinitePi_map_eval (fun b ↦ μ b i) false⟩
    exact gaussianReal_add_gaussianReal_of_indepFun hind htrue hfalse
  have hadd_q2 : Measurable (fun q : ℕ → Bool → ℝ ↦ fun i ↦ q i true + q i false) :=
    measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply true).comp
          (@measurable_pi_apply ℕ (fun _ ↦ Bool → ℝ) (fun _ ↦ inferInstance) i)).add
        ((measurable_pi_apply false).comp
          (@measurable_pi_apply ℕ (fun _ ↦ Bool → ℝ) (fun _ ↦ inferInstance) i))
  have heq_map : (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ p.1 + p.2) ∘
      (fun h : Bool → ℕ → ℝ ↦ (h true, h false)) =
      (fun q : ℕ → Bool → ℝ ↦ fun i ↦ q i true + q i false) ∘ e := by
    ext h i
    simp [e, swapB, MeasurableEquiv.coe_curry_symm, MeasurableEquiv.piCongrLeft]
  have hmap_lhs : Q₁.map ((fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ p.1 + p.2) ∘
      (fun h : Bool → ℕ → ℝ ↦ (h true, h false))) =
      ((shiftedGaussianSeq v₁ θ₁).prod (shiftedGaussianSeq v₂ θ₂)).map
        (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ p.1 + p.2) := by
    rw [← hQ₁_prod, Measure.map_map measurable_add_seq
      ((measurable_pi_apply true).prodMk (measurable_pi_apply false))]
  have hmap_rhs : Q₁.map ((fun q : ℕ → Bool → ℝ ↦ fun i ↦ q i true + q i false) ∘ e) =
      shiftedGaussianSeq (v₁ + v₂) (θ₁ + θ₂) := by
    rw [← Measure.map_map hadd_q2 e.measurable, hQ₁_swap, hQ₂_add]
  rw [← hmap_lhs, heq_map, hmap_rhs]

/-- Lebesgue-integral convolution/semigroup identity for `shiftedGaussianSeq`:
$$\int^- f(u)\,dP_{v_1 + v_2, \theta_1 + \theta_2}(u)
  = \int^- \int^- f(u_1 + u_2)\,dP_{v_2, \theta_2}(u_2)\,dP_{v_1, \theta_1}(u_1).$$ -/
theorem lintegral_shiftedGaussianSeq_add (v₁ v₂ : ℝ≥0) (θ₁ θ₂ : ℕ → ℝ)
    {f : (ℕ → ℝ) → ℝ≥0∞} (hf : AEMeasurable f (shiftedGaussianSeq (v₁ + v₂) (θ₁ + θ₂))) :
    ∫⁻ u, f u ∂shiftedGaussianSeq (v₁ + v₂) (θ₁ + θ₂) =
      ∫⁻ u₁, ∫⁻ u₂, f (u₁ + u₂) ∂shiftedGaussianSeq v₂ θ₂ ∂shiftedGaussianSeq v₁ θ₁ := by
  have hconv := map_add_prod_shiftedGaussianSeq v₁ v₂ θ₁ θ₂
  rw [← hconv, lintegral_map' (by rwa [hconv]) measurable_add_seq.aemeasurable]
  refine lintegral_prod _ ?_
  exact (by rwa [hconv] : AEMeasurable f _).comp_aemeasurable measurable_add_seq.aemeasurable

/-- Bochner-integral convolution/semigroup identity for `shiftedGaussianSeq`:
$$\int f(u)\,dP_{v_1 + v_2, \theta_1 + \theta_2}(u)
  = \int \int f(u_1 + u_2)\,dP_{v_2, \theta_2}(u_2)\,dP_{v_1, \theta_1}(u_1).$$ -/
theorem integral_shiftedGaussianSeq_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v₁ v₂ : ℝ≥0) (θ₁ θ₂ : ℕ → ℝ) {f : (ℕ → ℝ) → E}
    (hf : Integrable f (shiftedGaussianSeq (v₁ + v₂) (θ₁ + θ₂))) :
    ∫ u, f u ∂shiftedGaussianSeq (v₁ + v₂) (θ₁ + θ₂) =
      ∫ u₁, ∫ u₂, f (u₁ + u₂) ∂shiftedGaussianSeq v₂ θ₂ ∂shiftedGaussianSeq v₁ θ₁ := by
  have hconv := map_add_prod_shiftedGaussianSeq v₁ v₂ θ₁ θ₂
  rw [← hconv] at hf ⊢
  rw [integral_map measurable_add_seq.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ ((integrable_map_measure hf.aestronglyMeasurable
    measurable_add_seq.aemeasurable).mp hf)

end ShiftedGaussianSeq

/-! ### 4. Finite Products of Shifted Gaussian Sequences and Maximal Inequalities -/

section ShiftedGaussianSeqProd

/-- Finite product of $k$ independent shifted Gaussian sequence measures on `Fin k → ℕ → ℝ`. -/
noncomputable def shiftedGaussianSeqProd (k : ℕ) (v : ℝ≥0) (θ : Fin k → ℕ → ℝ) :
    Measure (Fin k → ℕ → ℝ) :=
  Measure.pi fun j ↦ shiftedGaussianSeq v (θ j)

/-- Definitional unfolding of `ProbabilityTheory.shiftedGaussianSeqProd`. -/
theorem shiftedGaussianSeqProd_def (k : ℕ) (v : ℝ≥0) (θ : Fin k → ℕ → ℝ) :
    shiftedGaussianSeqProd k v θ = Measure.pi fun j ↦ shiftedGaussianSeq v (θ j) := rfl

/-- `ProbabilityTheory.shiftedGaussianSeqProd k v θ` is a probability measure. -/
instance isProbabilityMeasure_shiftedGaussianSeqProd (k : ℕ) (v : ℝ≥0) (θ : Fin k → ℕ → ℝ) :
    IsProbabilityMeasure (shiftedGaussianSeqProd k v θ) := by
  rw [shiftedGaussianSeqProd_def]; infer_instance

/-- Marginal law of coordinate `j : Fin k` under `shiftedGaussianSeqProd k v θ`. -/
@[simp]
theorem shiftedGaussianSeqProd_map_eval (k : ℕ) (v : ℝ≥0) (θ : Fin k → ℕ → ℝ) (j : Fin k) :
    (shiftedGaussianSeqProd k v θ).map (fun u ↦ u j) = shiftedGaussianSeq v (θ j) := by
  rw [shiftedGaussianSeqProd_def,
    (measurePreserving_eval (fun i ↦ shiftedGaussianSeq v (θ i)) j).map_eq]

/-- Coordinate `u ↦ u j` has law `shiftedGaussianSeq v (θ j)` under
`shiftedGaussianSeqProd k v θ`. -/
theorem hasLaw_eval_shiftedGaussianSeqProd (k : ℕ) (v : ℝ≥0) (θ : Fin k → ℕ → ℝ) (j : Fin k) :
    HasLaw (fun u : Fin k → ℕ → ℝ ↦ u j) (shiftedGaussianSeq v (θ j))
      (shiftedGaussianSeqProd k v θ) where
  aemeasurable := (measurable_pi_apply j).aemeasurable
  map_eq := shiftedGaussianSeqProd_map_eval k v θ j

/-- Coordinates of `shiftedGaussianSeqProd k v θ` are mutually independent. -/
theorem iIndepFun_eval_shiftedGaussianSeqProd (k : ℕ) (v : ℝ≥0) (θ : Fin k → ℕ → ℝ) :
    iIndepFun (fun j (u : Fin k → ℕ → ℝ) ↦ u j) (shiftedGaussianSeqProd k v θ) := by
  rw [shiftedGaussianSeqProd_def]
  exact iIndepFun_pi fun _ ↦ aemeasurable_id

/-- Under `shiftedGaussianSeqProd k v (fun i ↦ θ i)`, each centered linear functional
`u ↦ seqInner (u j) w - ⟪θ j, w⟫_ℝ` has centered Gaussian law `gaussianReal 0 (v * ‖w‖₊ ^ 2)`. -/
theorem hasLaw_seqInner_sub_shiftedGaussianSeqProd (k : ℕ) (v : ℝ≥0)
    (θ : Fin k → lp (fun _ : ℕ ↦ ℝ) 2) (w : lp (fun _ : ℕ ↦ ℝ) 2) (j : Fin k) :
    HasLaw (fun u : Fin k → ℕ → ℝ ↦ seqInner (u j) w - ⟪θ j, w⟫_ℝ)
      (gaussianReal 0 (v * ‖w‖₊ ^ 2)) (shiftedGaussianSeqProd k v (fun i ↦ θ i)) := by
  have h1 : HasLaw (fun u : Fin k → ℕ → ℝ ↦ seqInner (u j) w)
      (gaussianReal ⟪θ j, w⟫_ℝ (v * ‖w‖₊ ^ 2))
      (shiftedGaussianSeqProd k v (fun i ↦ θ i)) :=
    (hasLaw_seqInner_shiftedGaussianSeq v (θ j) w).fun_comp
      (hasLaw_eval_shiftedGaussianSeqProd k v (fun i ↦ θ i) j)
  simpa only [sub_self] using gaussianReal_sub_const h1 ⟪θ j, w⟫_ℝ

/-- Integrability of the finite maximum $\max_{j < k} (\mathrm{seqInner}(u_j, w) -
\langle \theta_j, w \rangle)$ under `shiftedGaussianSeqProd`. -/
theorem integrable_sup'_seqInner_sub_shiftedGaussianSeqProd (k : ℕ) [NeZero k] (v : ℝ≥0)
    (θ : Fin k → lp (fun _ : ℕ ↦ ℝ) 2) (w : lp (fun _ : ℕ ↦ ℝ) 2) :
    Integrable (fun u : Fin k → ℕ → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
      fun j ↦ seqInner (u j) w - ⟪θ j, w⟫_ℝ)
      (shiftedGaussianSeqProd k v (fun i ↦ θ i)) :=
  integrable_sup'_of_hasSubgaussianMGF Finset.univ_nonempty fun j _ ↦
    hasSubgaussianMGF_of_hasLaw_gaussianReal
      (hasLaw_seqInner_sub_shiftedGaussianSeqProd k v θ w j)

/-- **Linear maximal inequality for shifted Gaussian sequence products**:
$$\mathbb{E}\Bigl[\max_{j < k} \bigl(\mathrm{seqInner}(u_j, w) - \langle \theta_j, w \rangle\bigr)
  \Bigr] \le \sqrt{2 v \|w\|^2 \log k}.$$ -/
theorem integral_sup'_seqInner_sub_le_shiftedGaussianSeqProd (k : ℕ) [NeZero k] (v : ℝ≥0)
    (θ : Fin k → lp (fun _ : ℕ ↦ ℝ) 2) (w : lp (fun _ : ℕ ↦ ℝ) 2) :
    ∫ u, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ seqInner (u j) w - ⟪θ j, w⟫_ℝ)
        ∂shiftedGaussianSeqProd k v (fun i ↦ θ i) ≤
      Real.sqrt (2 * (v : ℝ) * ‖w‖ ^ 2 * Real.log k) := by
  have hbound := integral_sup'_le_sqrt_of_hasSubgaussianMGF Finset.univ_nonempty fun j _ ↦
    hasSubgaussianMGF_of_hasLaw_gaussianReal
      (hasLaw_seqInner_sub_shiftedGaussianSeqProd k v θ w j)
  simpa [Finset.card_univ, Fintype.card_fin, mul_assoc] using hbound

/-- Integrability of the finite squared maximum $\max_{j < k} (\mathrm{seqInner}(u_j, w) -
\langle \theta_j, w \rangle)^2$ under `shiftedGaussianSeqProd`. -/
theorem integrable_sup'_seqInner_sub_sq_shiftedGaussianSeqProd (k : ℕ) [NeZero k] (v : ℝ≥0)
    (θ : Fin k → lp (fun _ : ℕ ↦ ℝ) 2) (w : lp (fun _ : ℕ ↦ ℝ) 2) :
    Integrable (fun u : Fin k → ℕ → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
      fun j ↦ (seqInner (u j) w - ⟪θ j, w⟫_ℝ) ^ 2)
      (shiftedGaussianSeqProd k v (fun i ↦ θ i)) :=
  integrable_sup'_sq_fin_of_hasLaw_gaussianReal k
    (hasLaw_seqInner_sub_shiftedGaussianSeqProd k v θ w)

/-- **Squared maximal inequality for shifted Gaussian sequence products**:
$$\mathbb{E}\Bigl[\max_{j < k} \bigl(\mathrm{seqInner}(u_j, w) - \langle \theta_j, w \rangle\bigr)^2
  \Bigr] \le 2 v \|w\|^2 \log(e \cdot k).$$ -/
theorem integral_sup'_seqInner_sub_sq_le_shiftedGaussianSeqProd (k : ℕ) [NeZero k] (v : ℝ≥0)
    (θ : Fin k → lp (fun _ : ℕ ↦ ℝ) 2) (w : lp (fun _ : ℕ ↦ ℝ) 2) :
    ∫ u, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (seqInner (u j) w - ⟪θ j, w⟫_ℝ) ^ 2)
        ∂shiftedGaussianSeqProd k v (fun i ↦ θ i) ≤
      2 * (v : ℝ) * ‖w‖ ^ 2 * Real.log (Real.exp 1 * k) := by
  have hbound := integral_sup'_sq_fin_le_of_hasLaw_gaussianReal k
    (hasLaw_seqInner_sub_shiftedGaussianSeqProd k v θ w)
  simpa [mul_assoc] using hbound

end ShiftedGaussianSeqProd

/-! ### 5. Nontrivial $k = 1, 2$ and Convergence Separation Witnesses -/

section Witnesses

/-- **Nontrivial `seqInner` positive and divergence-default witness**:
`seqInner e₀ e₀ = 1` on the first standard basis vector $e_0 \in \ell^2(\mathbb{N}, \mathbb{R})$,
whereas for the non-convergent alternating sequence `t ↦ (-1) ^ t` paired with `fun _ ↦ 1`,
`seqInner` evaluates to the default `0`. -/
theorem exists_seqInner_separation_witness :
    seqInner (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1)
        (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1) = 1 ∧
      seqInner (fun _ : ℕ ↦ (1 : ℝ)) (fun t : ℕ ↦ (-1 : ℝ) ^ t) = 0 := by
  refine ⟨?_, ?_⟩
  · let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    rw [seqInner_eq_inner_of_memℓp e₀ e₀, lp.inner_single_left]
    simp [e₀]
  · refine seqInner_eq_zero_of_not_tendsto ?_
    rintro ⟨l, hl⟩
    have h2 : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
    have h2' : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
    have heven : Tendsto (fun m : ℕ ↦ ∑ t ∈ Finset.range (2 * m + 1), (1 : ℝ) * (-1 : ℝ) ^ t)
        atTop (𝓝 l) :=
      hl.comp h2
    have hodd : Tendsto (fun m : ℕ ↦ ∑ t ∈ Finset.range (2 * m + 1 + 1), (1 : ℝ) * (-1 : ℝ) ^ t)
        atTop (𝓝 l) :=
      hl.comp h2'
    have heven_val : (fun m : ℕ ↦ ∑ t ∈ Finset.range (2 * m + 1), (1 : ℝ) * (-1 : ℝ) ^ t) =
        fun _ ↦ (1 : ℝ) := by
      ext m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, ih]
        simp [pow_add, pow_mul]
    have hodd_val : (fun m : ℕ ↦ ∑ t ∈ Finset.range (2 * m + 1 + 1), (1 : ℝ) * (-1 : ℝ) ^ t) =
        fun _ ↦ (0 : ℝ) := by
      ext m
      rw [Finset.sum_range_succ,
        show ∑ t ∈ Finset.range (2 * m + 1), (1 : ℝ) * (-1 : ℝ) ^ t = 1 from congrFun heven_val m]
      simp [pow_add, pow_mul]
    rw [heven_val] at heven
    rw [hodd_val] at hodd
    have hl1 : l = 1 := tendsto_nhds_unique heven tendsto_const_nhds
    have hl0 : l = 0 := tendsto_nhds_unique hodd tendsto_const_nhds
    linarith

/-- **Nontrivial `k = 1` witness**: for $k = 1$, $v = 1$, $w = e_0$, and $\theta_0 = e_0$, the
expected centered maximum vanishes while the expected centered squared maximum equals $1$ (strictly
positive and strictly below the upper bound $2 \log e = 2$). -/
theorem witness_shiftedGaussianSeqProd_one :
    let w : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    let θ : Fin 1 → lp (fun _ : ℕ ↦ ℝ) 2 := fun _ ↦ lp.single 2 0 (1 : ℝ)
    (∫ u, Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 1 ↦ seqInner (u j) w - ⟪θ j, w⟫_ℝ)
        ∂shiftedGaussianSeqProd 1 1 (fun i ↦ θ i) = 0) ∧
      (∫ u, Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin 1 ↦ (seqInner (u j) w - ⟪θ j, w⟫_ℝ) ^ 2)
        ∂shiftedGaussianSeqProd 1 1 (fun i ↦ θ i) = 1) ∧
      (1 : ℝ) ≤ 2 * (1 : ℝ) * ‖w‖ ^ 2 * Real.log (Real.exp 1 * 1) := by
  intro w θ
  have hw_norm : ‖w‖ = 1 := by simp [w]
  have hw_nnnorm : ‖w‖₊ = 1 := NNReal.eq (by simpa [coe_nnNorm] using hw_norm)
  have hlaw0 := hasLaw_seqInner_sub_shiftedGaussianSeqProd 1 1 θ w 0
  rw [hw_nnnorm, one_pow, mul_one] at hlaw0
  have hsup1 : (fun u : Fin 1 → ℕ → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 1 ↦ seqInner (u j) w - ⟪θ j, w⟫_ℝ)) =
      fun u ↦ seqInner (u 0) w - ⟪θ 0, w⟫_ℝ := by
    ext u
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_)
      (Finset.le_sup' (f := fun j : Fin 1 ↦ seqInner (u j) w - ⟪θ j, w⟫_ℝ) (Finset.mem_univ 0))
    rw [Fin.eq_zero j]
  have hsup2 : (fun u : Fin 1 → ℕ → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin 1 ↦ (seqInner (u j) w - ⟪θ j, w⟫_ℝ) ^ 2)) =
      fun u ↦ (seqInner (u 0) w - ⟪θ 0, w⟫_ℝ) ^ 2 := by
    ext u
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_)
      (Finset.le_sup' (f := fun j : Fin 1 ↦ (seqInner (u j) w - ⟪θ j, w⟫_ℝ) ^ 2)
        (Finset.mem_univ 0))
    rw [Fin.eq_zero j]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsup1, hlaw0.integral_eq, integral_id_gaussianReal]
  · rw [hsup2,
      show (fun u : Fin 1 → ℕ → ℝ ↦ (seqInner (u 0) w - ⟪θ 0, w⟫_ℝ) ^ 2) =
        (fun x : ℝ ↦ x ^ 2) ∘ (fun u : Fin 1 → ℕ → ℝ ↦ seqInner (u 0) w - ⟪θ 0, w⟫_ℝ) from rfl,
      hlaw0.integral_comp (f := fun x : ℝ ↦ x ^ 2) (measurable_id.pow_const 2).aestronglyMeasurable,
      TauCeti.Probability.integral_sq_gaussianReal]
    norm_num
  · rw [hw_norm]; norm_num

/-- **Nontrivial `k = 2` witness**: for $k = 2$, $v = 1$, $w = e_0$, and distinct shifts
$\theta_0 = e_0$, $\theta_1 = e_1$, both the expected centered maximum and expected centered squared
maximum are strictly positive while obeying the upper bounds $\sqrt{2 \log 2}$ and
$2 \log(2 e)$. -/
theorem witness_shiftedGaussianSeqProd_two :
    let w : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    let θ : Fin 2 → lp (fun _ : ℕ ↦ ℝ) 2 := fun j ↦ lp.single 2 j.1 (1 : ℝ)
    (0 < ∫ u, Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin 2 ↦ seqInner (u j) w - ⟪θ j, w⟫_ℝ)
      ∂shiftedGaussianSeqProd 2 1 (fun i ↦ θ i)) ∧
      (∫ u, Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin 2 ↦ seqInner (u j) w - ⟪θ j, w⟫_ℝ)
        ∂shiftedGaussianSeqProd 2 1 (fun i ↦ θ i) ≤
        Real.sqrt (2 * (1 : ℝ) * ‖w‖ ^ 2 * Real.log 2)) ∧
      (0 < ∫ u, Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin 2 ↦ (seqInner (u j) w - ⟪θ j, w⟫_ℝ) ^ 2)
        ∂shiftedGaussianSeqProd 2 1 (fun i ↦ θ i)) ∧
      (∫ u, Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin 2 ↦ (seqInner (u j) w - ⟪θ j, w⟫_ℝ) ^ 2)
        ∂shiftedGaussianSeqProd 2 1 (fun i ↦ θ i) ≤
        2 * (1 : ℝ) * ‖w‖ ^ 2 * Real.log (Real.exp 1 * 2)) := by
  intro w θ
  let P := shiftedGaussianSeqProd 2 1 (fun i ↦ θ i)
  let X : Fin 2 → (Fin 2 → ℕ → ℝ) → ℝ := fun j u ↦ seqInner (u j) w - ⟪θ j, w⟫_ℝ
  have hw_norm : ‖w‖ = 1 := by simp [w]
  have hw_nnnorm : ‖w‖₊ = 1 := NNReal.eq (by simpa [coe_nnNorm] using hw_norm)
  have hlaw : ∀ j : Fin 2, HasLaw (X j) (gaussianReal 0 1) P := fun j ↦ by
    simpa [X, P, hw_nnnorm] using hasLaw_seqInner_sub_shiftedGaussianSeqProd 2 1 θ w j
  have hind : IndepFun (X 0) (X 1) P :=
    ((iIndepFun_eval_shiftedGaussianSeqProd 2 1 (fun i ↦ θ i)).comp
      (fun j x ↦ seqInner x w - ⟪θ j, w⟫_ℝ)
      (fun _ ↦ (measurable_seqInner_left w).sub measurable_const)).indepFun (by decide)
  have hdiff_law : HasLaw (fun u ↦ X 0 u - X 1 u) (gaussianReal 0 2) P := by
    have hneg := gaussianReal_neg (hlaw 1)
    rw [neg_zero] at hneg
    have hsum := IndepFun.hasLaw_add (hlaw 0) hneg hind.neg_right
    rw [gaussianReal_conv_gaussianReal, zero_add, one_add_one_eq_two] at hsum
    exact hsum.congr (ae_of_all P fun _ ↦ rfl)
  have hInt0 : Integrable (X 0) P :=
    (hlaw 0).integrable ((memLp_id_gaussianReal 1).integrable le_rfl)
  have hInt1 : Integrable (X 1) P :=
    (hlaw 1).integrable ((memLp_id_gaussianReal 1).integrable le_rfl)
  have hIntAbs : Integrable (fun u ↦ |X 0 u - X 1 u|) P := (hInt0.sub hInt1).abs
  have hmax_eq : (fun u : Fin 2 → ℕ → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 2 ↦ X j u)) =
      fun u ↦ (1 / 2 : ℝ) * (X 0 u + X 1 u + |X 0 u - X 1 u|) := by
    ext u
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 2 ↦ X j u) =
        max (X 0 u) (X 1 u) := by
      refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) (max_le ?_ ?_)
      · fin_cases j
        · exact le_max_left _ _
        · exact le_max_right _ _
      · exact Finset.le_sup' (f := fun j : Fin 2 ↦ X j u) (Finset.mem_univ 0)
      · exact Finset.le_sup' (f := fun j : Fin 2 ↦ X j u) (Finset.mem_univ 1)
    rw [hsup]
    rcases le_total (X 0 u) (X 1 u) with hle | hle
    · rw [max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
    · rw [max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
      ring
  have hint_pos1 : 0 < ∫ u, Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin 2 ↦ X j u) ∂P := by
    have hInt01 : Integrable (fun u ↦ X 0 u + X 1 u) P := hInt0.add hInt1
    rw [hmax_eq, integral_const_mul,
      integral_add hInt01 hIntAbs,
      integral_add hInt0 hInt1,
      (hlaw 0).integral_eq, (hlaw 1).integral_eq, integral_id_gaussianReal,
      zero_add, zero_add,
      show (fun u : Fin 2 → ℕ → ℝ ↦ |X 0 u - X 1 u|) = abs ∘ (fun u ↦ X 0 u - X 1 u) from rfl,
      hdiff_law.integral_comp (f := abs) continuous_abs.measurable.aestronglyMeasurable,
      TauCeti.Probability.integral_abs_gaussianReal]
    positivity
  have hint_pos2 : 0 < ∫ u, Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin 2 ↦ (X j u) ^ 2) ∂P := by
    have hsq_int : Integrable (fun u ↦ X 0 u ^ 2) P :=
      (hlaw 0).integrable_fun_comp ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq)
    have hsup_int := integrable_sup'_seqInner_sub_sq_shiftedGaussianSeqProd 2 1 θ w
    have h1 : ∫ u, X 0 u ^ 2 ∂P = 1 := by
      rw [show (fun u : Fin 2 → ℕ → ℝ ↦ X 0 u ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ X 0 from rfl,
        (hlaw 0).integral_comp (f := fun x : ℝ ↦ x ^ 2)
          (measurable_id.pow_const 2).aestronglyMeasurable,
        TauCeti.Probability.integral_sq_gaussianReal]
      norm_num
    have hle := integral_mono hsq_int hsup_int fun u ↦
      Finset.le_sup' (f := fun j : Fin 2 ↦ (X j u) ^ 2) (Finset.mem_univ 0)
    linarith
  exact ⟨hint_pos1,
    by simpa [P, X] using integral_sup'_seqInner_sub_le_shiftedGaussianSeqProd 2 1 θ w,
    hint_pos2,
    by simpa [P, X] using integral_sup'_seqInner_sub_sq_le_shiftedGaussianSeqProd 2 1 θ w⟩

end Witnesses

end ProbabilityTheory

end
