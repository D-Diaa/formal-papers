module

public import PaperLib.Probability.LevyProcess.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Process.TimeMeasure

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Finance.SimpleStrategy.Refinement

/-!
# Deterministic $L^2$ Stochastic Integrals and Linear Moments for Lévy Processes

This module develops $L^q$-moment propagation and linearity of mean and variance for càdlàg
Lévy processes, constructs the deterministic $L^2(\mathrm{timeMeasure}\;T)$ stochastic integral
`IsLevyProcess.detIntegralL2` together with its centered $L^2$-isometric part
`IsLevyProcess.centeredDetIntegralL2`, proves preservation of mutual independence of Lévy processes
under deterministic integration, and instantiates the theory on `unitPoissonProcess`.

## Main declarations

* `ProbabilityTheory.IsLevyProcess.memLp_eval`,
  `ProbabilityTheory.IsLevyProcess.memLp_sub_eval`,
  `ProbabilityTheory.IsLevyProcess.integrable_eval`,
  `ProbabilityTheory.IsLevyProcess.toL2`,
  `ProbabilityTheory.IsLevyProcess.integral_eval`,
  `ProbabilityTheory.IsLevyProcess.integral_sub_eval`,
  `ProbabilityTheory.IsLevyProcess.variance_eval`,
  `ProbabilityTheory.IsLevyProcess.variance_sub_eval`: moment propagation, `L²` embeddings, and
  linear mean and variance formulas.
* `ProbabilityTheory.IsLevyProcess.centeredDetIntegralL2`,
  `ProbabilityTheory.IsLevyProcess.detIntegralL2`,
  `ProbabilityTheory.IsLevyProcess.detIntegralL2_indicatorConstLp_Ioc`,
  `ProbabilityTheory.IsLevyProcess.eq_detIntegralL2_of_indicatorConstLp_Ioc`,
  `ProbabilityTheory.IsLevyProcess.integral_centeredDetIntegralL2_eq_zero`,
  `ProbabilityTheory.IsLevyProcess.integral_detIntegralL2`,
  `ProbabilityTheory.IsLevyProcess.norm_centeredDetIntegralL2`,
  `ProbabilityTheory.IsLevyProcess.inner_centeredDetIntegralL2`,
  `ProbabilityTheory.IsLevyProcess.variance_detIntegralL2`,
  `ProbabilityTheory.IsLevyProcess.integral_sq_detIntegralL2`,
  `ProbabilityTheory.IsLevyProcess.indepFun_detIntegralL2_of_iIndepFun`: deterministic $L^2$
  stochastic integral, moments, isometry, and independence transfer.
* `ProbabilityTheory.isLevyProcess_unitPoissonProcess`,
  `ProbabilityTheory.unitPoissonProcess_memLp_two`,
  `ProbabilityTheory.integral_unitPoissonProcess_one`,
  `ProbabilityTheory.variance_unitPoissonProcess_one`,
  `ProbabilityTheory.integral_sq_detIntegralL2_unitPoissonProcess_Ioc_one`: concrete witness on
  the unit-rate Poisson process.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability TauCeti.Finance
open scoped ENNReal NNReal Topology InnerProductSpace

namespace ProbabilityTheory

namespace IsLevyProcess

/-! ### Linear moments, `MemLp` propagation, and `L²` embeddings -/

section

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {P : Measure Ω} {X : ℝ → Ω → E}

private lemma memLp_nat (h : IsLevyProcess P X) {q : ℝ≥0∞} (hX1 : MemLp (X 1) q P) :
    ∀ n : ℕ, MemLp (X (n : ℝ)) q P
  | 0 => by
    rw [Nat.cast_zero, show X 0 = 0 from funext h.zero_apply]
    exact MemLp.zero
  | n + 1 => by
    have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have hid : IdentDistrib (fun ω ↦ X ((n + 1 : ℕ) : ℝ) ω - X (n : ℝ) ω) (X 1) P P := by
      simpa [Nat.cast_add, add_sub_cancel_left] using
        h.identDistrib_sub (Nat.cast_nonneg n) hle
    exact ((hid.symm.memLp_snd hX1).add (memLp_nat h hX1 n)).ae_eq
      (Filter.Eventually.of_forall fun ω ↦ sub_add_cancel _ _)

/-- If `X 1 ∈ L^q(P)` for a càdlàg Lévy process `X`, then `X t ∈ L^q(P)` for every `t ≥ 0`. -/
theorem memLp_eval (h : IsLevyProcess P X) {t : ℝ} (ht : 0 ≤ t) {q : ℝ≥0∞}
    (hX1 : MemLp (X 1) q P) : MemLp (X t) q P := by
  have := h.isProbabilityMeasure
  by_cases hq0 : q = 0
  · subst hq0
    exact memLp_zero_iff_aestronglyMeasurable.mpr (h.measurable_eval ht).aestronglyMeasurable
  obtain ⟨N, hN⟩ := exists_nat_ge t
  let U : Ω → E := X t
  let V : Ω → E := fun ω ↦ X (N : ℝ) ω - X t ω
  have hU : Measurable U := h.measurable_eval ht
  have hV : Measurable V := (h.measurable_eval (Nat.cast_nonneg N)).sub hU
  have hUV : U ⟂ᵢ[P] V := h.hasIndepIncrements.indepFun_eval_sub (r := 0) (s := ⟨t, ht⟩)
    (t := ⟨N, Nat.cast_nonneg N⟩) bot_le (by exact_mod_cast hN) (ae_of_all _ h.zero_apply)
  have hsum : MemLp (fun ω ↦ U ω + V ω) q P := by
    simpa [U, V, add_sub_cancel] using memLp_nat h hX1 N
  have hprod : Measure.map (fun ω ↦ (U ω, V ω)) P = (P.map U).prod (P.map V) :=
    hUV.map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable
  have hVprob : IsProbabilityMeasure (P.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  rcases eq_or_ne q ⊤ with rfl | hq_top
  · let R : ℝ := (eLpNorm (fun ω ↦ U ω + V ω) ⊤ P).toReal
    have hae_le : ∀ᵐ ω ∂P, ‖U ω + V ω‖ ≤ R := by
      filter_upwards [eNorm_ae_le_eLpNormEssSup (fun ω ↦ U ω + V ω) P] with ω hω
      rw [← eLpNorm_exponent_top hsum.aestronglyMeasurable] at hω
      exact (ENNReal.ofReal_le_iff_le_toReal hsum.eLpNorm_ne_top).mp
        (by simpa [Real.eNorm_eq_ofReal_abs] using hω)
    let f : E × E → ℝ≥0∞ := fun p ↦ if R < ‖p.1 + p.2‖ then 1 else 0
    have hf : Measurable f := measurable_const.ite
      (measurableSet_lt measurable_const (measurable_fst.add measurable_snd).norm) measurable_const
    have hlint_zero : ∫⁻ p : E × E, f p ∂((P.map U).prod (P.map V)) = 0 := by
      rw [← hprod, lintegral_map hf (hU.prodMk hV)]
      refine (lintegral_eq_zero_iff (hf.comp (hU.prodMk hV))).mpr ?_
      filter_upwards [hae_le] with ω hω
      simp [f, not_lt.mpr hω]
    rw [lintegral_prod_symm _ hf.aemeasurable] at hlint_zero
    obtain ⟨v₀, hv₀⟩ :=
      ((lintegral_eq_zero_iff (Measurable.lintegral_prod_left' hf)).mp hlint_zero).exists
    dsimp only [Pi.zero_apply] at hv₀
    have hfv₀ : Measurable (fun x : E ↦ f (x, v₀)) :=
      hf.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_map hfv₀ hU] at hv₀
    have hae_u := (lintegral_eq_zero_iff (hfv₀.comp hU)).mp hv₀
    refine memLp_top_of_bound hU.aestronglyMeasurable (R + ‖v₀‖) ?_
    filter_upwards [hae_u] with ω hω
    have hle : ‖U ω + v₀‖ ≤ R := by by_contra hgt; simp [f, not_le.mp hgt] at hω
    exact (norm_le_add_norm_add (U ω) v₀).trans (add_le_add_left hle ‖v₀‖)
  · let r : ℝ := q.toReal
    have hr : 0 < r := ENNReal.toReal_pos hq0 hq_top
    have hlint_lt : ∫⁻ ω, ‖U ω + V ω‖ₑ ^ r ∂P < ∞ := by
      have h' := hsum.eLpNorm_lt_top
      rwa [eLpNorm_eq_eLpNorm' hq0 hq_top hsum.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm,
        ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hr)] at h'
    have hf : Measurable (fun p : E × E ↦ ‖p.1 + p.2‖ₑ ^ r) :=
      (measurable_fst.add measurable_snd).eNorm.pow_const r
    have hlint_prod : ∫⁻ p : E × E, ‖p.1 + p.2‖ₑ ^ r ∂((P.map U).prod (P.map V)) < ∞ := by
      rwa [← hprod, lintegral_map hf (hU.prodMk hV)]
    rw [lintegral_prod_symm _ hf.aemeasurable] at hlint_prod
    obtain ⟨v₀, hv₀⟩ := (ae_lt_top (Measurable.lintegral_prod_left' hf) hlint_prod.ne).exists
    dsimp only at hv₀
    have hfv₀ : Measurable (fun x : E ↦ ‖x + v₀‖ₑ ^ r) :=
      (measurable_id.add_const v₀).eNorm.pow_const r
    have hv₀' : ∫⁻ ω, ‖U ω + v₀‖ₑ ^ r ∂P < ∞ := by
      rwa [← lintegral_map hfv₀ hU]
    have hUv₀ : MemLp (fun ω ↦ U ω + v₀) q P := by
      rw [memLp_iff, eLpNorm_eq_eLpNorm' hq0 hq_top (hU.add_const v₀).aestronglyMeasurable,
        eLpNorm'_eq_lintegral_eNorm]
      exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hr.le) hv₀'.ne
    exact (hUv₀.sub (memLp_const v₀)).ae_eq
      (Filter.Eventually.of_forall fun ω ↦ add_sub_cancel_right (U ω) v₀)

/-- If `X 1 ∈ L^q(P)` for a càdlàg Lévy process `X`, then every increment `X t - X s` with
`0 ≤ s ≤ t` belongs to `L^q(P)`. -/
theorem memLp_sub_eval (h : IsLevyProcess P X) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {q : ℝ≥0∞} (hX1 : MemLp (X 1) q P) : MemLp (fun ω ↦ X t ω - X s ω) q P :=
  (h.memLp_eval (hs.trans hst) hX1).sub (h.memLp_eval hs hX1)

/-- If `X 1` is integrable under `P`, then `X t` is integrable under `P` for every `t ≥ 0`. -/
theorem integrable_eval (h : IsLevyProcess P X) {t : ℝ} (ht : 0 ≤ t) (hX1 : Integrable (X 1) P) :
    Integrable (X t) P :=
  memLp_one_iff_integrable.mp (h.memLp_eval ht (memLp_one_iff_integrable.mpr hX1))

/-- Canonical `L²(P)` evaluation class of a square-integrable càdlàg Lévy process at time `t`
(truncated to `0` for `t ≤ 0`). -/
def toL2 (h : IsLevyProcess P X) (h2 : MemLp (X 1) 2 P) (t : ℝ) : Lp E 2 P :=
  (h.memLp_eval (le_max_right t 0) h2).toLp (X (max t 0))

/-- Definitional unfolding of `IsLevyProcess.toL2`. -/
theorem toL2_def (h : IsLevyProcess P X) (h2 : MemLp (X 1) 2 P) (t : ℝ) :
    h.toL2 h2 t = (h.memLp_eval (le_max_right t 0) h2).toLp (X (max t 0)) := by rfl

/-- For `t ≥ 0`, `h.toL2 h2 t` represents `X t` almost surely under `P`. -/
theorem coeFn_toL2 (h : IsLevyProcess P X) (h2 : MemLp (X 1) 2 P) {t : ℝ} (ht : 0 ≤ t) :
    ⇑(h.toL2 h2 t) =ᵐ[P] X t := by
  rw [toL2_def]
  filter_upwards [(h.memLp_eval (le_max_right t 0) h2).coeFn_toLp] with ω hω
  simpa [max_eq_left ht] using hω

/-- For `t ≤ 0`, `h.toL2 h2 t = 0`. -/
theorem toL2_of_nonpos (h : IsLevyProcess P X) (h2 : MemLp (X 1) 2 P) {t : ℝ} (ht : t ≤ 0) :
    h.toL2 h2 t = 0 := by
  rw [toL2_def]; apply Lp.ext
  filter_upwards [(h.memLp_eval (le_max_right t 0) h2).coeFn_toLp,
    Lp.coeFn_zero E 2 P] with ω h1 h2'
  rw [h1, max_eq_right ht, h.zero_apply ω, h2', Pi.zero_apply]

/-- At time `0`, `h.toL2 h2 0 = 0`. -/
@[simp, grind =]
theorem toL2_zero (h : IsLevyProcess P X) (h2 : MemLp (X 1) 2 P) : h.toL2 h2 0 = 0 :=
  h.toL2_of_nonpos h2 le_rfl

section

variable [NormedSpace ℝ E]

private lemma integral_add_eval (h : IsLevyProcess P X) (hX1 : Integrable (X 1) P)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∫ ω, X (s + t) ω ∂P = ∫ ω, X s ω ∂P + ∫ ω, X t ω ∂P := by
  have h1 := h.integrable_eval (add_nonneg hs ht) hX1
  have h2 := h.integrable_eval hs hX1
  have hinc : ∫ ω, (X (s + t) ω - X s ω) ∂P = ∫ ω, X t ω ∂P := by
    simpa [add_sub_cancel_left] using
      (h.identDistrib_sub hs (le_add_of_nonneg_right ht)).integral_eq
  calc ∫ ω, X (s + t) ω ∂P = ∫ ω, ((X (s + t) ω - X s ω) + X s ω) ∂P := by simp
    _ = ∫ ω, (X (s + t) ω - X s ω) ∂P + ∫ ω, X s ω ∂P := integral_add (h1.sub h2) h2
    _ = ∫ ω, X s ω ∂P + ∫ ω, X t ω ∂P := by rw [hinc, add_comm]

private lemma integral_nsmul_eval (h : IsLevyProcess P X) (hX1 : Integrable (X 1) P)
    {t : ℝ} (ht : 0 ≤ t) : ∀ n : ℕ, ∫ ω, X ((n : ℝ) * t) ω ∂P = n • ∫ ω, X t ω ∂P
  | 0 => by simp [h.zero_apply]
  | n + 1 => by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      integral_add_eval h hX1 (mul_nonneg (Nat.cast_nonneg n) ht) ht,
      integral_nsmul_eval h hX1 ht n, add_smul, one_smul]

private lemma norm_integral_eval_bdd_near_zero (h : IsLevyProcess P X)
    (hX1 : Integrable (X 1) P) :
    ∃ δ > 0, ∃ B : ℝ, ∀ s ∈ Icc (0 : ℝ) δ, ‖∫ ω, X s ω ∂P‖ ≤ B := by
  have := h.isProbabilityMeasure
  let C₀ : ℝ := ∫ ω, ‖X 1 ω‖ ∂P; let R : ℝ := 4 * C₀ + 1
  have hC₀ : 0 ≤ C₀ := integral_nonneg fun _ ↦ norm_nonneg _
  have hR_pos : 0 < R := by positivity
  have hmarkov1 : P.real {ω | R < ‖X 1 ω‖} < 1 / 4 := by
    have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hX1.norm R
    have hmono : P.real {ω | R < ‖X 1 ω‖} ≤ P.real {ω | R ≤ ‖X 1 ω‖} :=
      measureReal_mono fun _ (hω : R < _) ↦ le_of_lt hω
    exact ((le_div_iff₀' hR_pos).mpr
      ((mul_le_mul_of_nonneg_left hmono hR_pos.le).trans hm)).trans_lt
      ((div_lt_iff₀ hR_pos).mpr (by dsimp [R]; linarith))
  have hsc_real : Tendsto (fun s ↦ P.real {ω | 1 < ‖X s ω‖}) (𝓝[Ici 0] 0) (𝓝 0) := by
    have h0 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (h.tendsto_measure_norm_sub_gt le_rfl one_pos)
    rw [ENNReal.toReal_zero] at h0
    exact h0.congr fun s ↦ by simp [measureReal_def, h.zero_apply]
  obtain ⟨δ₀, hδ₀, hδ₀_ball⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hsc_real (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  refine ⟨min (δ₀ / 2) 1, lt_min (half_pos hδ₀) one_pos, 2 * R + 1, fun s hs ↦ ?_⟩
  have hs_ball : s ∈ Metric.ball (0 : ℝ) δ₀ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀))
  have hs_small : P.real {ω | 1 < ‖X s ω‖} < 1 / 4 := hδ₀_ball ⟨hs_ball, hs.1⟩
  let U : Ω → E := X s; let V : Ω → E := fun ω ↦ X 1 ω - X s ω
  have hU : Measurable U := h.measurable_eval hs.1
  have hV : Measurable V := (h.measurable_eval zero_le_one).sub hU
  have hUV : U ⟂ᵢ[P] V := h.hasIndepIncrements.indepFun_eval_sub (r := 0) (s := ⟨s, hs.1⟩)
    (t := ⟨1, zero_le_one⟩) bot_le (by exact_mod_cast hs.2.trans (min_le_right _ _))
    (ae_of_all _ h.zero_apply)
  have hprod : Measure.map (fun ω ↦ (U ω, V ω)) P = (P.map U).prod (P.map V) :=
    hUV.map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable
  have hnorm_prod_int : Integrable (fun p : E × E ↦ ‖p.1 + p.2‖) ((P.map U).prod (P.map V)) := by
    rw [← hprod, integrable_map_measure (by fun_prop) (hU.prodMk hV).aemeasurable]
    simpa [Function.comp_def, U, V, add_sub_cancel] using hX1.norm
  let g : E → ℝ := fun v ↦ ∫ u, ‖u + v‖ ∂(P.map U)
  have hg_int : Integrable g (P.map V) := hnorm_prod_int.integral_prod_right
  have hg_integral : ∫ v, g v ∂(P.map V) = C₀ := by
    rw [← integral_prod_symm _ hnorm_prod_int, ← hprod,
      integral_map (hU.prodMk hV).aemeasurable (by fun_prop)]; simp [U, V, C₀]
  have hVprob : IsProbabilityMeasure (P.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  have hmarkov2 : (P.map V).real {v | R ≤ g v} < 1 / 4 := by
    have hm := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hg_int R
    rw [hg_integral] at hm
    exact ((le_div_iff₀' hR_pos).mpr hm).trans_lt
      ((div_lt_iff₀ hR_pos).mpr (by dsimp [R]; linarith))
  have hV_tail : (P.map V).real {v | R + 1 < ‖v‖} < 1 / 2 := by
    have hsub : {ω | R + 1 < ‖V ω‖} ⊆ {ω | R < ‖X 1 ω‖} ∪ {ω | 1 < ‖U ω‖} := fun ω hω ↦ by
      by_contra hnot; simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
      exact (lt_of_lt_of_le hω (norm_sub_le (X 1 ω) (X s ω))).not_ge (add_le_add hnot.1 hnot.2)
    have hVeq : (P.map V).real {v | R + 1 < ‖v‖} = P.real {ω | R + 1 < ‖V ω‖} := by
      simp only [measureReal_def]
      rw [Measure.map_apply hV (measurableSet_lt measurable_const measurable_norm)]; rfl
    rw [hVeq]
    exact (measureReal_mono hsub).trans_lt ((measureReal_union_le _ _).trans_lt
      (by linarith [hmarkov1, hs_small]))
  have : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  have hg_meas : Measurable g :=
    ((continuous_snd.add continuous_fst).norm.stronglyMeasurable.integral_prod_right'
      (ν := P.map U)).measurable
  have hcompl_pos : 0 < (P.map V).real ({v | R + 1 < ‖v‖} ∪ {v | R ≤ g v})ᶜ := by
    rw [measureReal_compl ((measurableSet_lt measurable_const measurable_norm).union
      (measurableSet_le measurable_const hg_meas)), probReal_univ]
    linarith [measureReal_union_le (μ := P.map V) {v | R + 1 < ‖v‖} {v | R ≤ g v}]
  obtain ⟨v₀, hv₀⟩ := nonempty_of_measureReal_ne_zero hcompl_pos.ne'
  simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_lt, not_le] at hv₀
  have hU_int : Integrable U P := h.integrable_eval hs.1 hX1
  have hUv₀_int : Integrable (fun ω ↦ ‖U ω + v₀‖) P := (hU_int.add (integrable_const v₀)).norm
  have hg_v₀ : ∫ ω, ‖U ω + v₀‖ ∂P = g v₀ :=
    (integral_map hU.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun u ↦ ‖u + v₀‖) (P.map U))).symm
  calc ‖∫ ω, X s ω ∂P‖ ≤ ∫ ω, ‖U ω‖ ∂P := norm_integral_le_integral_norm U
    _ ≤ ∫ ω, (‖U ω + v₀‖ + ‖v₀‖) ∂P := integral_mono hU_int.norm
        (hUv₀_int.add (integrable_const ‖v₀‖)) fun ω ↦ norm_le_add_norm_add (U ω) v₀
    _ = g v₀ + ‖v₀‖ := by
        rw [integral_add hUv₀_int (integrable_const ‖v₀‖), integral_const, probReal_univ,
          one_smul, hg_v₀]
    _ ≤ 2 * R + 1 := by linarith [hv₀.1, hv₀.2]

/-- Linearity of expectation for a càdlàg Lévy process with `X 1 ∈ L¹(P)`:
`∫ ω, X t ω ∂P = t • ∫ ω, X 1 ω ∂P` for every `t ≥ 0`. -/
theorem integral_eval (h : IsLevyProcess P X) {t : ℝ} (ht : 0 ≤ t) (hX1 : Integrable (X 1) P) :
    ∫ ω, X t ω ∂P = t • ∫ ω, X 1 ω ∂P := by
  let f (u : ℝ) : E := ∫ ω, X u ω ∂P
  obtain ⟨δ, hδ_pos, B, hB⟩ := norm_integral_eval_bdd_near_zero h hX1
  have h_rat (k N : ℕ) (hN : N ≠ 0) : f ((k : ℝ) / (N : ℝ)) = ((k : ℝ) / (N : ℝ)) • f 1 := by
    have h1 := integral_nsmul_eval h hX1 (by positivity : 0 ≤ (k : ℝ) / (N : ℝ)) N
    have hmul : (N : ℝ) * ((k : ℝ) / (N : ℝ)) = (k : ℝ) * 1 := by
      field_simp [Nat.cast_ne_zero.mpr hN]
    rw [hmul, integral_nsmul_eval h hX1 zero_le_one k, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Nat.cast_smul_eq_nsmul ℝ] at h1
    dsimp only [f]
    simpa [smul_smul, div_eq_inv_mul, mul_comm, Nat.cast_ne_zero.mpr hN] using
      (congrArg (((N : ℝ)⁻¹) • ·) h1).symm
  have h_small (K : ℕ) (hK : 1 ≤ K) {r : ℝ} (hr0 : 0 ≤ r) (hrK : r ≤ δ / (K : ℝ)) :
      ‖f r‖ ≤ B / (K : ℝ) := by
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
    have h1 := integral_nsmul_eval h hX1 hr0 K
    rw [← Nat.cast_smul_eq_nsmul ℝ] at h1
    refine (le_div_iff₀' hK_pos).mpr ?_
    calc (K : ℝ) * ‖f r‖ = ‖f ((K : ℝ) * r)‖ := by
          dsimp only [f]; rw [h1, norm_smul, Real.norm_of_nonneg hK_pos.le]
      _ ≤ B := hB ((K : ℝ) * r) ⟨mul_nonneg hK_pos.le hr0, (le_div_iff₀' hK_pos).mp hrK⟩
  apply eq_of_dist_eq_zero; rw [dist_eq_norm]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
  rw [zero_add]
  have hB_nn : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hδ_pos.le⟩)
  let K : ℕ := ⌊(B + δ * ‖f 1‖) / ε⌋₊ + 1
  have hK_pos : (0 : ℝ) < K := by positivity
  have hK : (B + δ * ‖f 1‖) / ε < K := by
    simpa [K, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((B + δ * ‖f 1‖) / ε)
  let N : ℕ := ⌊(K : ℝ) / δ⌋₊ + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN : (K : ℝ) / δ < N := by
    simpa [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((K : ℝ) / δ)
  have hN_inv : (N : ℝ)⁻¹ ≤ δ / (K : ℝ) := by
    rw [inv_le_iff_one_le_mul₀ hN_pos,
      ← div_le_iff₀' (by positivity : 0 < δ / (K : ℝ)), one_div_div]
    exact hN.le
  let k : ℕ := ⌊(N : ℝ) * t⌋₊; let q : ℝ := (k : ℝ) / (N : ℝ); let r : ℝ := t - q
  have hq0 : 0 ≤ q := by positivity
  have hr0 : 0 ≤ r := sub_nonneg.mpr ((div_le_iff₀ hN_pos).mpr
    (by rw [mul_comm]; exact Nat.floor_le (by positivity)))
  have hr_le : r ≤ δ / (K : ℝ) := (sub_lt_iff_lt_add.mpr (by
    rw [← one_div, add_comm, ← add_div, lt_div_iff₀ hN_pos]
    linarith [Nat.lt_floor_add_one ((N : ℝ) * t)])).le.trans hN_inv
  have hadd : f t = f q + f r := by
    conv_lhs => rw [show t = q + r by ring]
    exact integral_add_eval h hX1 hq0 hr0
  have hdiff : f t - t • f 1 = f r - r • f 1 := by
    rw [hadd, h_rat k N (by omega), show t = q + r by ring, add_smul]; abel
  calc ‖f t - t • f 1‖ = ‖f r - r • f 1‖ := by rw [hdiff]
    _ ≤ ‖f r‖ + r * ‖f 1‖ :=
        (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hr0])
    _ ≤ B / (K : ℝ) + (δ / (K : ℝ)) * ‖f 1‖ :=
        add_le_add (h_small K (Nat.succ_le_of_lt (Nat.cast_pos.mp hK_pos)) hr0 hr_le)
          (mul_le_mul_of_nonneg_right hr_le (norm_nonneg _))
    _ = (B + δ * ‖f 1‖) / (K : ℝ) := by ring
    _ ≤ ε := (div_le_iff₀ hK_pos).mpr (by linarith [(div_lt_iff₀ hε).mp hK])

/-- Linearity of increment expectations for a càdlàg Lévy process with `X 1 ∈ L¹(P)`:
`∫ ω, (X t ω - X s ω) ∂P = (t - s) • ∫ ω, X 1 ω ∂P` for `0 ≤ s ≤ t`. -/
theorem integral_sub_eval (h : IsLevyProcess P X) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hX1 : Integrable (X 1) P) :
    ∫ ω, (X t ω - X s ω) ∂P = (t - s) • ∫ ω, X 1 ω ∂P := by
  rw [(h.identDistrib_sub hs hst).integral_eq, h.integral_eval (sub_nonneg.mpr hst) hX1]

end

section

variable {P : Measure Ω} {X : ℝ → Ω → ℝ}

private lemma variance_add_eval (h : IsLevyProcess P X) (hX1 : MemLp (X 1) 2 P)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Var[X (s + t); P] = Var[X s; P] + Var[X t; P] := by
  have hind : X s ⟂ᵢ[P] (fun ω ↦ X (s + t) ω - X s ω) :=
    h.hasIndepIncrements.indepFun_eval_sub (r := 0) (s := ⟨s, hs⟩)
      (t := ⟨s + t, add_nonneg hs ht⟩) bot_le (by exact_mod_cast le_add_of_nonneg_right ht)
      (ae_of_all _ h.zero_apply)
  have hvar := hind.variance_fun_add (h.memLp_eval hs hX1)
    (h.memLp_sub_eval hs (le_add_of_nonneg_right ht) hX1)
  have hsum : (fun ω ↦ X s ω + (X (s + t) ω - X s ω)) = X (s + t) := by ext ω; ring
  rw [hsum, (h.identDistrib_sub hs (le_add_of_nonneg_right ht)).variance_eq,
    add_sub_cancel_left] at hvar
  exact hvar

private lemma variance_nsmul_eval (h : IsLevyProcess P X) (hX1 : MemLp (X 1) 2 P)
    {t : ℝ} (ht : 0 ≤ t) : ∀ n : ℕ, Var[X ((n : ℝ) * t); P] = (n : ℝ) * Var[X t; P]
  | 0 => by simp [show X 0 = 0 from funext (h.zero_apply)]
  | n + 1 => by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      variance_add_eval h hX1 (mul_nonneg (Nat.cast_nonneg n) ht) ht,
      variance_nsmul_eval h hX1 ht n, add_mul, one_mul]

/-- Linearity of variance for a real càdlàg Lévy process with `X 1 ∈ L²(P)`:
`Var[X t; P] = t * Var[X 1; P]` for every `t ≥ 0`. -/
theorem variance_eval (h : IsLevyProcess P X) (hX1 : MemLp (X 1) 2 P) {t : ℝ} (ht : 0 ≤ t) :
    Var[X t; P] = t * Var[X 1; P] := by
  let v (u : ℝ) : ℝ := Var[X u; P]
  have hmono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : v a ≤ v b :=
    (le_add_of_nonneg_right (variance_nonneg _ _)).trans_eq
      (by rw [← variance_add_eval h hX1 ha (sub_nonneg.mpr hab), add_sub_cancel])
  have h_rat (k N : ℕ) (hN : N ≠ 0) : v ((k : ℝ) / (N : ℝ)) = ((k : ℝ) / (N : ℝ)) * v 1 := by
    have h1 := variance_nsmul_eval h hX1 (by positivity : 0 ≤ (k : ℝ) / (N : ℝ)) N
    have hmul : (N : ℝ) * ((k : ℝ) / (N : ℝ)) = (k : ℝ) * 1 := by
      field_simp [Nat.cast_ne_zero.mpr hN]
    rw [hmul, variance_nsmul_eval h hX1 zero_le_one k] at h1
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    calc v ((k : ℝ) / (N : ℝ)) = (N : ℝ) * v ((k : ℝ) / (N : ℝ)) / (N : ℝ) := by
          field_simp [hN_pos.ne']
      _ = ((k : ℝ) / (N : ℝ)) * v 1 := by rw [← h1]; ring
  have hbound (ε : ℝ) (hε : 0 < ε) :
      v t ≤ t * v 1 + ε ∧ t * v 1 ≤ v t + ε := by
    let N : ℕ := ⌊v 1 / ε⌋₊ + 1
    have hN_pos : (0 : ℝ) < N := by positivity
    have hN : v 1 / ε < N := by
      simpa [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (v 1 / ε)
    have hNε : v 1 / (N : ℝ) ≤ ε :=
      (div_le_iff₀ hN_pos).mpr (((div_lt_iff₀ hε).mp hN).le.trans_eq (mul_comm _ _))
    let k : ℕ := ⌊(N : ℝ) * t⌋₊
    have hle_mul : (k : ℝ) ≤ (N : ℝ) * t := Nat.floor_le (by positivity)
    have hlt_mul : (N : ℝ) * t ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one ((N : ℝ) * t)).le
    have hle : (k : ℝ) / (N : ℝ) ≤ t := by
      rw [div_le_iff₀ hN_pos, mul_comm]; exact hle_mul
    have hlt : t ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hN_pos, mul_comm]
      exact hlt_mul.trans_eq (by push_cast; rfl)
    refine ⟨?_, ?_⟩
    · calc v t ≤ v (((k + 1 : ℕ) : ℝ) / (N : ℝ)) := hmono ht hlt
        _ = (((k + 1 : ℕ) : ℝ) / (N : ℝ)) * v 1 := h_rat (k + 1) N (by omega)
        _ ≤ (t + (N : ℝ)⁻¹) * v 1 := by
            gcongr
            · exact variance_nonneg _ _
            · rw [div_le_iff₀ hN_pos, add_mul, inv_mul_cancel₀ hN_pos.ne']
              rw [Nat.cast_add k 1, Nat.cast_one, mul_comm t (N : ℝ)]
              linarith
        _ = t * v 1 + v 1 / (N : ℝ) := by ring
        _ ≤ t * v 1 + ε := by linarith
    · calc t * v 1 ≤ ((k : ℝ) / (N : ℝ) + (N : ℝ)⁻¹) * v 1 := by
            gcongr
            · exact variance_nonneg _ _
            · rw [← one_div, ← add_div, le_div_iff₀ hN_pos]
              linarith
        _ = v ((k : ℝ) / (N : ℝ)) + v 1 / (N : ℝ) := by rw [h_rat k N (by omega)]; ring
        _ ≤ v t + ε := add_le_add (hmono (by positivity) hle) hNε
  exact le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ (hbound ε hε).1)
    (le_of_forall_pos_le_add fun ε hε ↦ (hbound ε hε).2)

/-- Linearity of increment variances for a real càdlàg Lévy process with `X 1 ∈ L²(P)`:
`Var[fun ω ↦ X t ω - X s ω; P] = (t - s) * Var[X 1; P]` for `0 ≤ s ≤ t`. -/
theorem variance_sub_eval (h : IsLevyProcess P X) (hX1 : MemLp (X 1) 2 P)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Var[fun ω ↦ X t ω - X s ω; P] = (t - s) * Var[X 1; P] := by
  rw [(h.identDistrib_sub hs hst).variance_eq, h.variance_eval hX1 (sub_nonneg.mpr hst)]

end

end

/-! ### Deterministic $L^2$ stochastic integral -/

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℝ → Ω → ℝ}

private def centeredProc (P : Measure Ω) (M : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  M t ω - t * (∫ ω', M 1 ω' ∂P)

private lemma centeredProc_isLevyProcess (hM : IsLevyProcess P M) :
    IsLevyProcess P (centeredProc P M) := by
  convert isLevyProcess_add_mul_const hM (-(∫ ω', M 1 ω' ∂P)) using 2
  ext ω; simp [centeredProc, sub_eq_add_neg]

private lemma centeredProc_memLp (hM : IsLevyProcess P M) {q : ℝ≥0∞} (hMq : MemLp (M 1) q P) :
    MemLp (centeredProc P M 1) q P := by
  have := hM.isProbabilityMeasure
  rw [show centeredProc P M 1 = fun ω ↦ M 1 ω - ∫ ω', M 1 ω' ∂P from
    funext fun ω ↦ by simp [centeredProc]]
  exact hMq.sub (memLp_const _)

private lemma centeredProc_integral_eval (hM : IsLevyProcess P M) (hM1 : Integrable (M 1) P)
    {t : ℝ} (ht : 0 ≤ t) : ∫ ω, centeredProc P M t ω ∂P = 0 := by
  have := hM.isProbabilityMeasure
  simp only [centeredProc]
  rw [integral_sub (hM.integrable_eval ht hM1) (integrable_const _), integral_const,
    probReal_univ, one_smul, hM.integral_eval ht hM1, smul_eq_mul, sub_self]

private lemma centeredProc_integral_sub_eval (hM : IsLevyProcess P M) (hM1 : Integrable (M 1) P)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ ω, (centeredProc P M t ω - centeredProc P M s ω) ∂P = 0 := by
  have := hM.isProbabilityMeasure
  rw [integral_sub (hM.centeredProc_isLevyProcess.integrable_eval (hs.trans hst)
      (hM1.sub (integrable_const _)))
      (hM.centeredProc_isLevyProcess.integrable_eval hs (hM1.sub (integrable_const _))),
    centeredProc_integral_eval hM hM1 (hs.trans hst),
    centeredProc_integral_eval hM hM1 hs, sub_zero]

private lemma centeredProc_toL2_eq (hM : IsLevyProcess P M) (hM2 : MemLp (M 1) 2 P)
    {t : ℝ} (ht : 0 ≤ t) :
    have := hM.isProbabilityMeasure
    (hM.centeredProc_isLevyProcess).toL2 (centeredProc_memLp hM hM2) t =
      hM.toL2 hM2 t - Lp.const 2 P (t * ∫ ω', M 1 ω' ∂P) := by
  have := hM.isProbabilityMeasure
  apply Lp.ext
  filter_upwards [(hM.centeredProc_isLevyProcess).coeFn_toL2 (centeredProc_memLp hM hM2) ht,
    Lp.coeFn_sub (hM.toL2 hM2 t) (Lp.const 2 P (t * ∫ ω', M 1 ω' ∂P)),
    hM.coeFn_toL2 hM2 ht, Lp.coeFn_const 2 P (t * ∫ ω', M 1 ω' ∂P)] with ω h1 h2 h3 h4
  rw [h1, h2, Pi.sub_apply, h3, h4, Function.const_apply]; rfl

private lemma inner_centeredProc_toL2_sub_eq_zero (hM : IsLevyProcess P M) (hM2 : MemLp (M 1) 2 P)
    {a b c d : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    ⟪(hM.centeredProc_isLevyProcess).toL2 (centeredProc_memLp hM hM2) b -
        (hM.centeredProc_isLevyProcess).toL2 (centeredProc_memLp hM hM2) a,
      (hM.centeredProc_isLevyProcess).toL2 (centeredProc_memLp hM hM2) d -
        (hM.centeredProc_isLevyProcess).toL2 (centeredProc_memLp hM hM2) c⟫_ℝ = 0 := by
  have := hM.isProbabilityMeasure
  let hM₀ := hM.centeredProc_isLevyProcess
  let hM₀2 : MemLp (centeredProc P M 1) 2 P := centeredProc_memLp hM hM2
  let τ : ℕ → ℝ≥0
    | 0 => a | 1 => b | 2 => c | _ => d
  have hτ : Monotone τ := fun i j hij ↦ by
    rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;>
      first | exact absurd hij (by omega) | exact le_rfl | exact hab | exact hbc | exact hcd |
        exact hab.trans hbc | exact hbc.trans hcd | exact hab.trans (hbc.trans hcd)
  have hind := (hM₀.hasIndepIncrements.nat (t := τ) hτ).indepFun (by decide : (0 : ℕ) ≠ 2)
  change (fun ω ↦ centeredProc P M b ω - centeredProc P M a ω) ⟂ᵢ[P]
    (fun ω ↦ centeredProc P M d ω - centeredProc P M c ω) at hind
  have h1 := hM₀.memLp_sub_eval (s := (a : ℝ)) (t := (b : ℝ))
    (NNReal.coe_nonneg a) (NNReal.coe_le_coe.mpr hab) hM₀2
  have h2 := hM₀.memLp_sub_eval (s := (c : ℝ)) (t := (d : ℝ))
    (NNReal.coe_nonneg c) (NNReal.coe_le_coe.mpr hcd) hM₀2
  have hcov := hind.covariance_eq_zero h1 h2
  rw [covariance_eq_sub h1 h2,
    centeredProc_integral_sub_eval hM (hM2.integrable one_le_two) (NNReal.coe_nonneg a)
      (NNReal.coe_le_coe.mpr hab),
    centeredProc_integral_sub_eval hM (hM2.integrable one_le_two) (NNReal.coe_nonneg c)
      (NNReal.coe_le_coe.mpr hcd),
    mul_zero, sub_zero] at hcov
  rw [L2.inner_def]
  refine (integral_congr_ae ?_).trans hcov
  filter_upwards [Lp.coeFn_sub (hM₀.toL2 hM₀2 b) (hM₀.toL2 hM₀2 a),
    Lp.coeFn_sub (hM₀.toL2 hM₀2 d) (hM₀.toL2 hM₀2 c),
    hM₀.coeFn_toL2 hM₀2 (NNReal.coe_nonneg b), hM₀.coeFn_toL2 hM₀2 (NNReal.coe_nonneg a),
    hM₀.coeFn_toL2 hM₀2 (NNReal.coe_nonneg d), hM₀.coeFn_toL2 hM₀2 (NNReal.coe_nonneg c)] with
      ω hs1 hs2 ha1 ha2 ha3 ha4
  rw [hs1, hs2, Pi.sub_apply, Pi.sub_apply, ha1, ha2, ha3, ha4]; simp [mul_comm]

private lemma centeredProc_variance_eval_one (hM : IsLevyProcess P M) :
    Var[centeredProc P M 1; P] = Var[M 1; P] := by
  have := hM.isProbabilityMeasure
  rw [show centeredProc P M 1 = fun ω ↦ M 1 ω - ∫ ω', M 1 ω' ∂P from
    funext fun ω ↦ by simp [centeredProc]]
  exact variance_sub_const (hM.measurable_eval zero_le_one).aestronglyMeasurable _

private lemma norm_centeredProc_toL2_sub_sq (hM : IsLevyProcess P M) (hM2 : MemLp (M 1) 2 P)
    {a b : ℝ≥0} (hab : a ≤ b) :
    ‖(hM.centeredProc_isLevyProcess).toL2 (centeredProc_memLp hM hM2) b -
        (hM.centeredProc_isLevyProcess).toL2 (centeredProc_memLp hM hM2) a‖ ^ 2 =
      Var[M 1; P] * ((b : ℝ) - a) := by
  have := hM.isProbabilityMeasure
  let hM₀ := hM.centeredProc_isLevyProcess
  let hM₀2 : MemLp (centeredProc P M 1) 2 P := centeredProc_memLp hM hM2
  have hsub := hM₀.memLp_sub_eval (NNReal.coe_nonneg a) (by exact_mod_cast hab) hM₀2
  have hsq : ∫ ω, (centeredProc P M b ω - centeredProc P M a ω) ^ 2 ∂P =
      Var[M 1; P] * ((b : ℝ) - a) := by
    rw [← variance_of_integral_eq_zero (X := fun ω ↦ centeredProc P M b ω - centeredProc P M a ω)
        hsub.aemeasurable (centeredProc_integral_sub_eval hM (hM2.integrable one_le_two)
          (NNReal.coe_nonneg a) (by exact_mod_cast hab)),
      hM₀.variance_sub_eval hM₀2 (NNReal.coe_nonneg a) (by exact_mod_cast hab),
      centeredProc_variance_eval_one hM, mul_comm]
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine (integral_congr_ae ?_).trans hsq
  filter_upwards [Lp.coeFn_sub (hM₀.toL2 hM₀2 b) (hM₀.toL2 hM₀2 a),
    hM₀.coeFn_toL2 hM₀2 (NNReal.coe_nonneg b),
    hM₀.coeFn_toL2 hM₀2 (NNReal.coe_nonneg a)] with ω hs hb ha
  rw [hs, Pi.sub_apply, hb, ha]; simp [sq]

private lemma smul_indicatorConstLp_one (T : ℝ≥0) {s : Set ℝ≥0} (hs : MeasurableSet s) (c : ℝ) :
    c • indicatorConstLp (μ := timeMeasure T) 2 hs (measure_ne_top _ _) (1 : ℝ) =
      indicatorConstLp (μ := timeMeasure T) 2 hs (measure_ne_top _ _) c := by
  apply Lp.ext
  filter_upwards [
    Lp.coeFn_smul c (indicatorConstLp (μ := timeMeasure T) 2 hs (measure_ne_top _ _) (1 : ℝ)),
    indicatorConstLp_coeFn (μ := timeMeasure T) (p := 2) (hs := hs) (hμs := measure_ne_top _ _)
      (c := (1 : ℝ)),
    indicatorConstLp_coeFn (μ := timeMeasure T) (p := 2) (hs := hs) (hμs := measure_ne_top _ _)
      (c := c)] with x hx1 hx2 hx3
  rw [hx1, hx3, Pi.smul_apply, smul_eq_mul, hx2]; by_cases hxs : x ∈ s <;> simp [hxs]

private lemma timeMeasure_generator :
    NNReal.measurableSpace =
        MeasurableSpace.generateFrom (insert {0} {s | ∃ a b : ℝ≥0, s = Ioc a b}) ∧
    IsPiSystem (insert {0} {s | ∃ a b : ℝ≥0, s = Ioc a b} : Set (Set ℝ≥0)) ∧
    IsCountablySpanning (insert {0} {s | ∃ a b : ℝ≥0, s = Ioc a b} : Set (Set ℝ≥0)) := by
  refine ⟨le_antisymm ?_ ?_, ?_, ?_⟩
  · rw [BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Ioc_le ℝ≥0]
    exact MeasurableSpace.generateFrom_le fun s ⟨a, b, _, hs⟩ ↦
      hs ▸ MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨a, b, rfl⟩)
  · exact MeasurableSpace.generateFrom_le fun s hs ↦ by
      rcases hs with rfl | ⟨a, b, rfl⟩
      · exact measurableSet_singleton 0
      · exact measurableSet_Ioc
  · rintro u (rfl | ⟨a, b, rfl⟩) v (rfl | ⟨c, d, rfl⟩) hne
    · exact Or.inl (inter_self {0})
    · obtain ⟨x, hx0, hx⟩ := hne; simp [mem_singleton_iff.mp hx0] at hx
    · obtain ⟨x, hx, hx0⟩ := hne; simp [mem_singleton_iff.mp hx0] at hx
    · exact Or.inr ⟨max a c, min b d, Ioc_inter_Ioc⟩
  · refine ⟨fun n ↦ match n with | 0 => {0} | m + 1 => Ioc 0 (m + 1), ?_, ?_⟩
    · rintro (_ | m) <;> [exact Or.inl rfl; exact Or.inr ⟨0, m + 1, rfl⟩]
    · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hx : x = 0
      · exact ⟨0, hx⟩
      · obtain ⟨m, hm⟩ := exists_nat_ge x
        exact ⟨m + 1, pos_iff_ne_zero.mpr hx, hm.trans (by exact_mod_cast Nat.le_succ m)⟩

private lemma dense_span_indicatorConstLp_Ioc (T : ℝ≥0) :
    (Submodule.span ℝ {g : Lp ℝ 2 (timeMeasure T) | ∃ a b : ℝ≥0,
      g = indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc
        (measure_ne_top _ _) 1}).topologicalClosure = ⊤ := by
  obtain ⟨hgen, hpi, hcover⟩ := timeMeasure_generator
  have hfin : ∀ s ∈ insert {0} {s | ∃ a b : ℝ≥0, s = Ioc a b}, timeMeasure T s ≠ ∞ :=
    fun _ _ ↦ measure_ne_top _ _
  have hd := TauCeti.topologicalClosure_span_indicatorConstLp_eq_top_of_isPiSystem
    hgen hpi hcover hfin
  apply top_unique; rw [← hd]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
  rintro g ⟨s, (rfl | ⟨a, b, rfl⟩), rfl⟩
  · have hz : indicatorConstLp (μ := timeMeasure T) 2 (s := {0})
        (measurableSet_singleton 0) (hfin {0} (Or.inl rfl)) (1 : ℝ) = 0 :=
      norm_eq_zero.mp (by simp [norm_indicatorConstLp, measureReal_def])
    rw [hz]; exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨a, b, rfl⟩

private noncomputable def stepToLp (T : ℝ≥0) :
    ((ℝ≥0 × ℝ≥0) →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 (timeMeasure T) :=
  Finsupp.linearCombination ℝ fun p : ℝ≥0 × ℝ≥0 ↦
    indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc p.1 p.2)
      measurableSet_Ioc (measure_ne_top _ _) 1

private lemma denseRange_stepToLp (T : ℝ≥0) : DenseRange (stepToLp T) := by
  change Dense (Set.range (stepToLp T))
  have hset : Set.range (fun p : ℝ≥0 × ℝ≥0 ↦
      indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc p.1 p.2)
        measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)) =
      {g : Lp ℝ 2 (timeMeasure T) | ∃ a b : ℝ≥0,
        g = indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) 1} := by
    ext g; exact ⟨fun ⟨⟨a, b⟩, h⟩ ↦ ⟨a, b, h.symm⟩, fun ⟨a, b, h⟩ ↦ ⟨(a, b), h.symm⟩⟩
  rw [← LinearMap.coe_range, stepToLp, Finsupp.range_linearCombination, hset,
    dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, dense_span_indicatorConstLp_Ioc T,
    Submodule.top_coe]

private lemma stepToLp_eq_sum (T : ℝ≥0) (v : (ℝ≥0 × ℝ≥0) →₀ ℝ) :
    stepToLp T v = v.sum fun p c ↦ indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc p.1 p.2)
      measurableSet_Ioc (measure_ne_top _ _) c := by
  rw [stepToLp, Finsupp.linearCombination_apply]
  exact Finset.sum_congr rfl fun p _ ↦ smul_indicatorConstLp_one T measurableSet_Ioc (v p)

private lemma real_min_sub_min (T : ℝ≥0) {a b : ℝ≥0} (hab : a ≤ b) :
    (timeMeasure T).real (Ioc a b) = ((min b T : ℝ≥0) : ℝ) - ((min a T : ℝ≥0) : ℝ) := by
  rw [measureReal_def, timeMeasure_Ioc]
  rcases le_or_gt a T with haT | haT
  · have hnn : 0 ≤ ((min b T : ℝ≥0) : ℝ) - (a : ℝ) := by
      simpa [min_eq_left haT] using NNReal.coe_le_coe.mpr (min_le_min_right T hab)
    rw [ENNReal.toReal_ofReal hnn, min_eq_left haT]
  · have hnp : ((min b T : ℝ≥0) : ℝ) - (a : ℝ) ≤ 0 := by
      rw [min_eq_right (haT.le.trans hab)]; exact sub_nonpos.mpr (by exact_mod_cast haT.le)
    rw [ENNReal.ofReal_of_nonpos hnp, ENNReal.toReal_zero, min_eq_right haT.le,
      min_eq_right (haT.le.trans hab), sub_self]

private lemma norm_sum_indicatorConstLp_sq (T : ℝ≥0) {τ : ℕ → ℝ≥0} {n : ℕ}
    (hτ : MonotoneOn τ (Iic n)) (c : ℕ → ℝ) :
    ‖∑ j ∈ Finset.range n, indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc (τ j) (τ (j + 1)))
      measurableSet_Ioc (measure_ne_top _ _) (c j)‖ ^ 2 =
      ∑ j ∈ Finset.range n,
        c j ^ 2 * (((min (τ (j + 1)) T : ℝ≥0) : ℝ) - ((min (τ j) T : ℝ≥0) : ℝ)) := by
  let w : ℕ → Lp ℝ 2 (timeMeasure T) := fun j ↦
    if j < n then indicatorConstLp 2 (s := Ioc (τ j) (τ (j + 1)))
      measurableSet_Ioc (measure_ne_top _ _) (c j) else 0
  have hw_sum : (∑ j ∈ Finset.range n, indicatorConstLp (μ := timeMeasure T) 2
      (s := Ioc (τ j) (τ (j + 1))) measurableSet_Ioc (measure_ne_top _ _) (c j)) =
      ∑ j ∈ Finset.range n, w j := Finset.sum_congr rfl fun j hj ↦ by
        simp [w, Finset.mem_range.mp hj]
  have horth : Pairwise fun i j ↦ ⟪w i, w j⟫_ℝ = 0 := fun i j hij ↦ by
    by_cases hi : i < n
    · by_cases hj : j < n
      · simp only [w, hi, hj, ↓reduceIte]
        have hdisj : Disjoint (Ioc (τ i) (τ (i + 1))) (Ioc (τ j) (τ (j + 1))) := by
          rcases lt_or_gt_of_ne hij with hlt | hlt
          · exact Set.disjoint_left.mpr fun _ hsi hsj ↦
              hsj.1.not_ge (hsi.2.trans (hτ (Nat.succ_le_of_lt hi) hj.le (Nat.succ_le_of_lt hlt)))
          · exact Set.disjoint_left.mpr fun _ hsi hsj ↦
              hsi.1.not_ge (hsj.2.trans (hτ (Nat.succ_le_of_lt hj) hi.le (Nat.succ_le_of_lt hlt)))
        rw [L2.inner_indicatorConstLp_indicatorConstLp measurableSet_Ioc measurableSet_Ioc,
          hdisj.inter_eq, measureReal_empty, zero_smul]
      · simp [w, hj]
    · simp [w, hi]
  rw [hw_sum, TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (horth.set_pairwise _)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j < n := Finset.mem_range.mp hj
  simp only [w, hjn, ↓reduceIte]
  rw [← real_inner_self_eq_norm_sq,
    L2.inner_indicatorConstLp_indicatorConstLp measurableSet_Ioc measurableSet_Ioc,
    inter_self, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, smul_eq_mul, mul_comm,
    real_min_sub_min T (hτ hjn.le (Nat.succ_le_of_lt hjn) (Nat.le_succ j))]

private lemma norm_sum_smul_centeredToL2_sub_sq (hM : IsLevyProcess P M) (hM2 : MemLp (M 1) 2 P)
    (T : ℝ≥0) {τ : ℕ → ℝ≥0} {n : ℕ} (hτ : MonotoneOn τ (Iic n)) (c : ℕ → ℝ) :
    ‖∑ j ∈ Finset.range n, c j •
        ((hM.centeredProc_isLevyProcess).toL2 (centeredProc_memLp hM hM2) (min (τ (j + 1)) T : ℝ≥0)
          - (hM.centeredProc_isLevyProcess).toL2 (centeredProc_memLp hM hM2)
            (min (τ j) T : ℝ≥0))‖ ^ 2 =
      Var[M 1; P] * ∑ j ∈ Finset.range n,
        c j ^ 2 * (((min (τ (j + 1)) T : ℝ≥0) : ℝ) - ((min (τ j) T : ℝ≥0) : ℝ)) := by
  let hM₀ := hM.centeredProc_isLevyProcess
  let hM₀2 : MemLp (centeredProc P M 1) 2 P := centeredProc_memLp hM hM2
  have hstep (j : ℕ) (hj : j < n) : min (τ j) T ≤ min (τ (j + 1)) T :=
    min_le_min_right T (hτ hj.le (Nat.succ_le_of_lt hj) (Nat.le_succ j))
  let v : ℕ → Lp ℝ 2 P := fun j ↦
    if j < n then
      c j • (hM₀.toL2 hM₀2 (min (τ (j + 1)) T : ℝ≥0) - hM₀.toL2 hM₀2 (min (τ j) T : ℝ≥0))
    else 0
  have hsum : (∑ j ∈ Finset.range n, c j •
      (hM₀.toL2 hM₀2 (min (τ (j + 1)) T : ℝ≥0) - hM₀.toL2 hM₀2 (min (τ j) T : ℝ≥0))) =
      ∑ j ∈ Finset.range n, v j := Finset.sum_congr rfl fun j hj ↦ by
        simp [v, Finset.mem_range.mp hj]
  have horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℝ = 0 := fun i j hij ↦ by
    by_cases hi : i < n
    · by_cases hj : j < n
      · simp only [v, hi, hj, ↓reduceIte, inner_smul_left, inner_smul_right, starRingEnd_apply,
          star_trivial]
        rcases lt_or_gt_of_ne hij with hlt | hlt
        · rw [inner_centeredProc_toL2_sub_eq_zero hM hM2 (hstep i hi)
            (min_le_min_right T (hτ (Nat.succ_le_of_lt hi) hj.le (Nat.succ_le_of_lt hlt)))
            (hstep j hj), mul_zero, mul_zero]
        · rw [real_inner_comm, inner_centeredProc_toL2_sub_eq_zero hM hM2 (hstep j hj)
            (min_le_min_right T (hτ (Nat.succ_le_of_lt hj) hi.le (Nat.succ_le_of_lt hlt)))
            (hstep i hi), mul_zero, mul_zero]
      · simp [v, hj]
    · simp [v, hi]
  rw [hsum, TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (horth.set_pairwise _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j < n := Finset.mem_range.mp hj
  simp only [v, hjn, ↓reduceIte, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    norm_centeredProc_toL2_sub_sq hM hM2 (hstep j hjn)]; ring

private lemma finsupp_sum_eq_common_grid (hM : IsLevyProcess P M) (hM2 : MemLp (M 1) 2 P)
    (T : ℝ≥0) (v : (ℝ≥0 × ℝ≥0) →₀ ℝ) :
    ∃ (n : ℕ) (τ : ℕ → ℝ≥0) (b : ℕ → ℝ), StrictMonoOn τ (Iic n) ∧
      v.sum (fun p c ↦ if p.1 ≤ p.2 then
        c • ((hM.centeredProc_isLevyProcess).toL2 (centeredProc_memLp hM hM2) (min p.2 T : ℝ≥0) -
          (hM.centeredProc_isLevyProcess).toL2 (centeredProc_memLp hM hM2) (min p.1 T : ℝ≥0))
        else 0) =
        ∑ j ∈ Finset.range n,
          b j • ((hM.centeredProc_isLevyProcess).toL2 (centeredProc_memLp hM hM2)
              (min (τ (j + 1)) T : ℝ≥0) -
            (hM.centeredProc_isLevyProcess).toL2 (centeredProc_memLp hM hM2)
              (min (τ j) T : ℝ≥0)) ∧
      v.sum (fun p c ↦ indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc p.1 p.2)
        measurableSet_Ioc (measure_ne_top _ _) c) =
        ∑ j ∈ Finset.range n, indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc (τ j) (τ (j + 1)))
          measurableSet_Ioc (measure_ne_top _ _) (b j) := by
  classical
  let hM₀ := hM.centeredProc_isLevyProcess
  let hM₀2 : MemLp (centeredProc P M 1) 2 P := centeredProc_memLp hM hM2
  let d : Finset ℝ≥0 := insert 0 (v.support.image Prod.fst ∪ v.support.image Prod.snd)
  obtain ⟨τ, -, hτ, -, himage, -⟩ := d.exists_strictMonoOn_Iic_surj ⟨0, Finset.mem_insert_self _ _⟩
  let n := d.card - 1
  have hsurj (x : ℝ≥0) (hx : x ∈ d) : ∃ j ≤ n, τ j = x := show x ∈ τ '' Iic n from himage ▸ hx
  have hleft (p : ℝ≥0 × ℝ≥0) : ∃ j ≤ n, p ∈ v.support → τ j = p.1 := by
    by_cases hp : p ∈ v.support
    · obtain ⟨j, hj, heq⟩ := hsurj p.1
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)))
      exact ⟨j, hj, fun _ ↦ heq⟩
    · exact ⟨0, Nat.zero_le n, fun h ↦ absurd h hp⟩
  have hright (p : ℝ≥0 × ℝ≥0) : ∃ j ≤ n, p ∈ v.support → τ j = p.2 := by
    by_cases hp : p ∈ v.support
    · obtain ⟨j, hj, heq⟩ := hsurj p.2
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)))
      exact ⟨j, hj, fun _ ↦ heq⟩
    · exact ⟨0, Nat.zero_le n, fun h ↦ absurd h hp⟩
  let L (p : ℝ≥0 × ℝ≥0) : ℕ := (hleft p).choose
  let U (p : ℝ≥0 × ℝ≥0) : ℕ := (hright p).choose
  have hL (p : ℝ≥0 × ℝ≥0) (hp : p ∈ v.support) : L p ≤ n ∧ τ (L p) = p.1 :=
    ⟨(hleft p).choose_spec.1, (hleft p).choose_spec.2 hp⟩
  have hU (p : ℝ≥0 × ℝ≥0) (hp : p ∈ v.support) : U p ≤ n ∧ τ (U p) = p.2 :=
    ⟨(hright p).choose_spec.1, (hright p).choose_spec.2 hp⟩
  let b (j : ℕ) : ℝ := ∑ p ∈ v.support, if L p ≤ j ∧ j < U p then v p else 0
  have htel (p : ℝ≥0 × ℝ≥0) (hp : p ∈ v.support) :
      (if p.1 ≤ p.2 then
        v p • (hM₀.toL2 hM₀2 (min p.2 T : ℝ≥0) - hM₀.toL2 hM₀2 (min p.1 T : ℝ≥0)) else 0) =
        ∑ j ∈ Finset.range n, (if L p ≤ j ∧ j < U p then v p else 0) •
          (hM₀.toL2 hM₀2 (min (τ (j + 1)) T : ℝ≥0) - hM₀.toL2 hM₀2 (min (τ j) T : ℝ≥0)) := by
    rcases le_or_gt p.1 p.2 with hp12 | hp12
    · have hLU : L p ≤ U p := by
        by_contra hgt
        have hτlt : τ (U p) < τ (L p) := hτ (hU p hp).1 (hL p hp).1 (Nat.lt_of_not_ge hgt)
        rw [(hU p hp).2, (hL p hp).2] at hτlt; exact hτlt.not_ge hp12
      have hsub : Finset.Ico (L p) (U p) ⊆ Finset.range n := fun _ hj ↦
        Finset.mem_range.mpr ((Finset.mem_Ico.mp hj).2.trans_le (hU p hp).1)
      have hsum_ico : (∑ j ∈ Finset.range n, (if L p ≤ j ∧ j < U p then v p else 0) •
          (hM₀.toL2 hM₀2 (min (τ (j + 1)) T : ℝ≥0) - hM₀.toL2 hM₀2 (min (τ j) T : ℝ≥0))) =
          ∑ j ∈ Finset.Ico (L p) (U p), v p • (hM₀.toL2 hM₀2 (min (τ (j + 1)) T : ℝ≥0) -
            hM₀.toL2 hM₀2 (min (τ j) T : ℝ≥0)) := by
        rw [← Finset.sum_subset hsub]
        · exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_Ico.mp hj]
        · intro j _ hj; rw [Finset.mem_Ico] at hj; simp [hj]
      simp only [hp12, ↓reduceIte]
      rw [hsum_ico, ← Finset.smul_sum,
        Finset.sum_Ico_sub (fun j ↦ hM₀.toL2 hM₀2 (min (τ j) T : ℝ≥0)) hLU,
        (hU p hp).2, (hL p hp).2]
    · have hUL : U p < L p := by
        by_contra hge
        have hτle : τ (L p) ≤ τ (U p) :=
          hτ.monotoneOn (hL p hp).1 (hU p hp).1 (Nat.le_of_not_lt hge)
        rw [(hL p hp).2, (hU p hp).2] at hτle; exact hp12.not_ge hτle
      simp only [hp12.not_ge, ↓reduceIte]
      exact (Finset.sum_eq_zero fun j _ ↦ by
        simp [show ¬(L p ≤ j ∧ j < U p) from fun h ↦ (h.1.trans_lt h.2).not_gt hUL]).symm
  refine ⟨n, τ, b, hτ, ?_, ?_⟩
  · rw [Finsupp.sum, Finset.sum_congr rfl htel, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [b, Finset.sum_smul]
  · apply Lp.ext
    filter_upwards [
      Lp.coeFn_finsetSum (s := v.support) (fun p ↦ indicatorConstLp (μ := timeMeasure T) 2
        (s := Ioc p.1 p.2) measurableSet_Ioc (measure_ne_top _ _) (v p)),
      Lp.coeFn_finsetSum (s := Finset.range n) (fun j ↦ indicatorConstLp (μ := timeMeasure T) 2
        (s := Ioc (τ j) (τ (j + 1))) measurableSet_Ioc (measure_ne_top _ _) (b j)),
      (eventually_all_finset v.support).mpr fun p _ ↦
        indicatorConstLp_coeFn (μ := timeMeasure T) (p := 2) (s := Ioc p.1 p.2)
          (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := v p),
      (eventually_all_finset (Finset.range n)).mpr fun j _ ↦
        indicatorConstLp_coeFn (μ := timeMeasure T) (p := 2) (s := Ioc (τ j) (τ (j + 1)))
          (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := b j)] with s hs1 hs2 h1 h2
    rw [Finsupp.sum, hs1, hs2]; simp only [Finset.sum_apply]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
    have hsh := simpleHolding_eq_sum_indicator_Ioc (Ω := Unit) v.support hτ.monotoneOn L U
      (fun p hp ↦ (hL p hp).1) (fun p hp ↦ (hU p hp).1) (fun p _ ↦ v p) s ()
    rw [simpleHolding_def] at hsh
    exact (Finset.sum_congr rfl fun p hp ↦ by rw [(hL p hp).2, (hU p hp).2]).trans hsh.symm

private noncomputable def stepCentered (hM : IsLevyProcess P M) (hM2 : MemLp (M 1) 2 P)
    (T : ℝ≥0) : ((ℝ≥0 × ℝ≥0) →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 P :=
  let hM₀ := hM.centeredProc_isLevyProcess
  let hM₀2 : MemLp (centeredProc P M 1) 2 P := centeredProc_memLp hM hM2
  Finsupp.linearCombination ℝ fun p : ℝ≥0 × ℝ≥0 ↦
    if p.1 ≤ p.2 then hM₀.toL2 hM₀2 (min p.2 T : ℝ≥0) - hM₀.toL2 hM₀2 (min p.1 T : ℝ≥0) else 0

private lemma stepCentered_eq_sum (hM : IsLevyProcess P M) (hM2 : MemLp (M 1) 2 P)
    (T : ℝ≥0) (v : (ℝ≥0 × ℝ≥0) →₀ ℝ) :
    stepCentered hM hM2 T v = v.sum fun p c ↦ if p.1 ≤ p.2 then
      c • ((hM.centeredProc_isLevyProcess).toL2 (centeredProc_memLp hM hM2) (min p.2 T : ℝ≥0) -
        (hM.centeredProc_isLevyProcess).toL2 (centeredProc_memLp hM hM2) (min p.1 T : ℝ≥0))
      else 0 := by
  rw [stepCentered, Finsupp.linearCombination_apply]
  exact Finset.sum_congr rfl fun p _ ↦ by dsimp only; split_ifs <;> simp

private lemma norm_stepCentered_eq (hM : IsLevyProcess P M) (hM2 : MemLp (M 1) 2 P) (T : ℝ≥0)
    (v : (ℝ≥0 × ℝ≥0) →₀ ℝ) :
    ‖stepCentered hM hM2 T v‖ = Real.sqrt (Var[M 1; P]) * ‖stepToLp T v‖ := by
  obtain ⟨n, τ, b, hτ, hlhs, hrhs⟩ := finsupp_sum_eq_common_grid hM hM2 T v
  have hsq : ‖stepCentered hM hM2 T v‖ ^ 2 = (Real.sqrt (Var[M 1; P]) * ‖stepToLp T v‖) ^ 2 := by
    rw [stepCentered_eq_sum, stepToLp_eq_sum, hlhs, hrhs,
      norm_sum_smul_centeredToL2_sub_sq hM hM2 T hτ.monotoneOn b,
      mul_pow, Real.sq_sqrt (variance_nonneg _ _), norm_sum_indicatorConstLp_sq T hτ.monotoneOn b]
  nlinarith [norm_nonneg (stepCentered hM hM2 T v), mul_nonneg (Real.sqrt_nonneg Var[M 1; P])
    (norm_nonneg (stepToLp T v))]

/-- Centered deterministic `L²` stochastic integral of a square-integrable real càdlàg Lévy
process `M` on `(0, T]`, defined as the continuous linear map `Lp ℝ 2 (timeMeasure T) →L[ℝ]
Lp ℝ 2 P` extending `(1_{(a, b]}) ↦ (M₀(min b T) - M₀(min a T))` where
`M₀(t) = M(t) - t * ∫ M(1)`. -/
def centeredDetIntegralL2 (hM : IsLevyProcess P M) (hM2 : MemLp (M 1) 2 P) (T : ℝ≥0) :
    Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 P :=
  (stepCentered hM hM2 T).extendOfNorm (stepToLp T)

private lemma centeredDetIntegralL2_stepToLp (hM : IsLevyProcess P M) (hM2 : MemLp (M 1) 2 P)
    (T : ℝ≥0) (v : (ℝ≥0 × ℝ≥0) →₀ ℝ) :
    hM.centeredDetIntegralL2 hM2 T (stepToLp T v) = stepCentered hM hM2 T v :=
  LinearMap.extendOfNorm_eq (denseRange_stepToLp T)
    ⟨Real.sqrt (Var[M 1; P]), fun u ↦ (hM.norm_stepCentered_eq hM2 T u).le⟩ v

/-- Norm scaling identity for the centered deterministic `L²` integral:
`‖hM.centeredDetIntegralL2 hM2 T f‖ = √(Var[M 1; P]) * ‖f‖`. -/
@[grind =]
theorem norm_centeredDetIntegralL2 (hM : IsLevyProcess P M) (hM2 : MemLp (M 1) 2 P) (T : ℝ≥0)
    (f : Lp ℝ 2 (timeMeasure T)) :
    ‖hM.centeredDetIntegralL2 hM2 T f‖ = Real.sqrt (Var[M 1; P]) * ‖f‖ :=
  congrFun ((denseRange_stepToLp T).equalizer
    (continuous_norm.comp (hM.centeredDetIntegralL2 hM2 T).continuous)
    (continuous_const.mul continuous_norm)
    (funext fun v ↦ by
      simpa [centeredDetIntegralL2_stepToLp] using norm_stepCentered_eq hM hM2 T v)) f

/-- Inner product identity for the centered deterministic `L²` integral:
`⟪centeredDetIntegralL2 f, centeredDetIntegralL2 g⟫ = Var[M 1; P] * ⟪f, g⟫`. -/
@[grind =]
theorem inner_centeredDetIntegralL2 (hM : IsLevyProcess P M) (hM2 : MemLp (M 1) 2 P) (T : ℝ≥0)
    (f g : Lp ℝ 2 (timeMeasure T)) :
    ⟪hM.centeredDetIntegralL2 hM2 T f, hM.centeredDetIntegralL2 hM2 T g⟫_ℝ =
      Var[M 1; P] * ⟪f, g⟫_ℝ := by
  have h1 := hM.norm_centeredDetIntegralL2 hM2 T (f + g)
  have h2 := hM.norm_centeredDetIntegralL2 hM2 T (f - g)
  rw [map_add] at h1; rw [map_sub] at h2
  have hpol1 : ‖hM.centeredDetIntegralL2 hM2 T f + hM.centeredDetIntegralL2 hM2 T g‖ ^ 2 -
      ‖hM.centeredDetIntegralL2 hM2 T f - hM.centeredDetIntegralL2 hM2 T g‖ ^ 2 =
      4 * ⟪hM.centeredDetIntegralL2 hM2 T f, hM.centeredDetIntegralL2 hM2 T g⟫_ℝ := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have hpol2 : ‖f + g‖ ^ 2 - ‖f - g‖ ^ 2 = 4 * ⟪f, g⟫_ℝ := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  rw [h1, h2, mul_pow, mul_pow, Real.sq_sqrt (variance_nonneg _ _), ← mul_sub, hpol2] at hpol1
  linarith

private lemma lpConst_eq_smul_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (c : ℝ) : Lp.const 2 μ c = c • Lp.const 2 μ (1 : ℝ) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_const 2 μ c, Lp.coeFn_smul c (Lp.const 2 μ (1 : ℝ)),
    Lp.coeFn_const 2 μ (1 : ℝ)] with x hx1 hx2 hx3
  rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, hx3]; simp

private lemma lpConst_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (a b : ℝ) :
    Lp.const 2 μ a - Lp.const 2 μ b = Lp.const 2 μ (a - b) := by
  rw [lpConst_eq_smul_one a, lpConst_eq_smul_one b, lpConst_eq_smul_one (a - b), sub_smul]

private lemma inner_lpConst_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) :
    ⟪Lp.const 2 μ (1 : ℝ), f⟫_ℝ = ∫ x, f x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with x hx
  rw [hx]; simp

/-- **Deterministic `L²` stochastic integral** of `f : Lp ℝ 2 (timeMeasure T)` against a
square-integrable real càdlàg Lévy process `M`:
`detIntegralL2 hM hM2 T f = centeredDetIntegralL2 hM hM2 T f + (∫ M 1) * (∫ f dt)`. -/
def detIntegralL2 (hM : IsLevyProcess P M) (hM2 : MemLp (M 1) 2 P) (T : ℝ≥0) :
    Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 P :=
  have := hM.isProbabilityMeasure
  hM.centeredDetIntegralL2 hM2 T +
    ((∫ ω, M 1 ω ∂P) • (ContinuousLinearMap.id ℝ ℝ).smulRight (Lp.const 2 P (1 : ℝ))).comp
      (innerSL ℝ (Lp.const 2 (timeMeasure T) (1 : ℝ)))

/-- Definitional formula for `detIntegralL2`: the centered `L²` integral plus the constant mean
drift `(∫ ω, M 1 ω ∂P) * ∫ s, f s ∂timeMeasure T`. -/
theorem detIntegralL2_def (hM : IsLevyProcess P M) (hM2 : MemLp (M 1) 2 P) (T : ℝ≥0)
    (f : Lp ℝ 2 (timeMeasure T)) :
    have := hM.isProbabilityMeasure
    hM.detIntegralL2 hM2 T f = hM.centeredDetIntegralL2 hM2 T f +
      Lp.const 2 P ((∫ ω, M 1 ω ∂P) * ∫ s, f s ∂timeMeasure T) := by
  have := hM.isProbabilityMeasure
  rw [detIntegralL2, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    inner_lpConst_one, smul_smul, ← lpConst_eq_smul_one ((∫ ω, M 1 ω ∂P) * ∫ s, f s ∂timeMeasure T)]

/-- Evaluation of `centeredDetIntegralL2` on a half-open interval indicator. -/
theorem centeredDetIntegralL2_indicatorConstLp_Ioc (hM : IsLevyProcess P M)
    (hM2 : MemLp (M 1) 2 P) (T a b : ℝ≥0) (c : ℝ) :
    have := hM.isProbabilityMeasure
    hM.centeredDetIntegralL2 hM2 T
      (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) c) =
      if a ≤ b then
        c • (hM.toL2 hM2 (min b T : ℝ≥0) - hM.toL2 hM2 (min a T : ℝ≥0) -
          Lp.const 2 P ((((min b T : ℝ≥0) : ℝ) - ((min a T : ℝ≥0) : ℝ)) * ∫ ω', M 1 ω' ∂P))
      else 0 := by
  have := hM.isProbabilityMeasure
  have heq : indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc a b)
      measurableSet_Ioc (measure_ne_top _ _) c = stepToLp T (Finsupp.single (a, b) c) := by
    rw [stepToLp, Finsupp.linearCombination_single, smul_indicatorConstLp_one]
  rw [heq, centeredDetIntegralL2_stepToLp, stepCentered, Finsupp.linearCombination_single]
  dsimp only
  split_ifs with hab
  · congr 1
    rw [centeredProc_toL2_eq hM hM2 (NNReal.coe_nonneg _),
      centeredProc_toL2_eq hM hM2 (NNReal.coe_nonneg _), sub_sub_sub_comm, lpConst_sub, ← sub_mul]
  · simp

/-- For `a ≤ b`, `centeredDetIntegralL2 T` sends `c · 1_{(a, b]}` to the centered increment
`c • (M₀(min b T) - M₀(min a T))`. -/
theorem centeredDetIntegralL2_indicatorConstLp_Ioc_of_le (hM : IsLevyProcess P M)
    (hM2 : MemLp (M 1) 2 P) (T : ℝ≥0) {a b : ℝ≥0} (hab : a ≤ b) (c : ℝ) :
    have := hM.isProbabilityMeasure
    hM.centeredDetIntegralL2 hM2 T
      (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) c) =
      c • (hM.toL2 hM2 (min b T : ℝ≥0) - hM.toL2 hM2 (min a T : ℝ≥0) -
        Lp.const 2 P ((((min b T : ℝ≥0) : ℝ) - ((min a T : ℝ≥0) : ℝ)) * ∫ ω', M 1 ω' ∂P)) := by
  have := hM.isProbabilityMeasure
  rw [hM.centeredDetIntegralL2_indicatorConstLp_Ioc hM2, ite_eq_left_iff.mpr fun h ↦ absurd hab h]

private lemma integral_indicatorConstLp_Ioc (T a b : ℝ≥0) (hab : a ≤ b) (c : ℝ) :
    ∫ s, (indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc a b) measurableSet_Ioc
        (measure_ne_top _ _) c) s ∂timeMeasure T =
      c * (((min b T : ℝ≥0) : ℝ) - ((min a T : ℝ≥0) : ℝ)) := by
  rw [integral_congr_ae indicatorConstLp_coeFn, integral_indicator measurableSet_Ioc,
    integral_const, measureReal_restrict_apply_univ, real_min_sub_min T hab, smul_eq_mul, mul_comm]

/-- Evaluation of `detIntegralL2` on an arbitrary half-open interval indicator
`indicatorConstLp 2 measurableSet_Ioc _ c` (vanishing when `b < a`). -/
@[simp, grind =]
theorem detIntegralL2_indicatorConstLp_Ioc (hM : IsLevyProcess P M) (hM2 : MemLp (M 1) 2 P)
    (T a b : ℝ≥0) (c : ℝ) :
    hM.detIntegralL2 hM2 T
      (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) c) =
      if a ≤ b then
        c • (hM.toL2 hM2 (min b T : ℝ≥0) - hM.toL2 hM2 (min a T : ℝ≥0))
      else 0 := by
  have := hM.isProbabilityMeasure
  rcases le_or_gt a b with hab | hab
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hab h, detIntegralL2_def,
      hM.centeredDetIntegralL2_indicatorConstLp_Ioc_of_le hM2 T hab c,
      integral_indicatorConstLp_Ioc T a b hab c, smul_sub,
      lpConst_eq_smul_one ((((min b T : ℝ≥0) : ℝ) - ((min a T : ℝ≥0) : ℝ)) * ∫ ω', M 1 ω' ∂P),
      lpConst_eq_smul_one ((∫ ω', M 1 ω' ∂P) *
        (c * (((min b T : ℝ≥0) : ℝ) - ((min a T : ℝ≥0) : ℝ)))),
      smul_smul, show c * ((((min b T : ℝ≥0) : ℝ) - ((min a T : ℝ≥0) : ℝ)) * ∫ ω', M 1 ω' ∂P) =
        (∫ ω', M 1 ω' ∂P) * (c * (((min b T : ℝ≥0) : ℝ) - ((min a T : ℝ≥0) : ℝ))) by ring,
      sub_add_cancel]
  · have hz : indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc a b)
        measurableSet_Ioc (measure_ne_top _ _) c = 0 :=
      norm_eq_zero.mp (by rw [norm_indicatorConstLp (by norm_num) (by norm_num),
        Set.Ioc_eq_empty hab.not_gt, measureReal_empty]; norm_num)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab.not_ge, hz, map_zero]

/-- For `a ≤ b` in `ℝ≥0`, `detIntegralL2 hM hM2 T` sends `c · 1_{(a, b]}` to
`c • (hM.toL2 (min b T) - hM.toL2 (min a T))`. -/
theorem detIntegralL2_indicatorConstLp_Ioc_of_le (hM : IsLevyProcess P M)
    (hM2 : MemLp (M 1) 2 P) (T : ℝ≥0) {a b : ℝ≥0} (hab : a ≤ b) (c : ℝ) :
    hM.detIntegralL2 hM2 T
      (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) c) =
      c • (hM.toL2 hM2 (min b T : ℝ≥0) - hM.toL2 hM2 (min a T : ℝ≥0)) := by
  rw [hM.detIntegralL2_indicatorConstLp_Ioc hM2, ite_eq_left_iff.mpr fun h ↦ absurd hab h]

/-- **Uniqueness of the deterministic `L²` integral**: any continuous linear map
`L : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 P` matching `hM.toL2 hM2 (min b T) - hM.toL2 hM2 (min a T)`
on every ordered half-open interval indicator `1_{(a, b]}` (`a ≤ b`) coincides with
`hM.detIntegralL2 hM2 T`. -/
theorem eq_detIntegralL2_of_indicatorConstLp_Ioc (hM : IsLevyProcess P M)
    (hM2 : MemLp (M 1) 2 P) (T : ℝ≥0) (L : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 P)
    (hL : ∀ ⦃a b : ℝ≥0⦄, a ≤ b →
      L (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) 1) =
        hM.toL2 hM2 (min b T : ℝ≥0) - hM.toL2 hM2 (min a T : ℝ≥0)) :
    L = hM.detIntegralL2 hM2 T := by
  have hstep (v : (ℝ≥0 × ℝ≥0) →₀ ℝ) : L (stepToLp T v) = hM.detIntegralL2 hM2 T (stepToLp T v) := by
    rw [stepToLp_eq_sum, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← smul_indicatorConstLp_one T measurableSet_Ioc (v p), map_smul, map_smul]
    congr 1
    rcases le_or_gt p.1 p.2 with hp | hp
    · rw [hL hp, hM.detIntegralL2_indicatorConstLp_Ioc_of_le hM2 T hp 1, one_smul]
    · have hz : indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc p.1 p.2)
          measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) = 0 :=
        norm_eq_zero.mp (by rw [norm_indicatorConstLp (by norm_num) (by norm_num),
          Set.Ioc_eq_empty hp.not_gt, measureReal_empty]; norm_num)
      rw [hz, map_zero, map_zero]
  exact ContinuousLinearMap.ext fun f ↦ congrFun ((denseRange_stepToLp T).equalizer L.continuous
    (hM.detIntegralL2 hM2 T).continuous (funext hstep)) f

/-- Every centered deterministic `L²` integral has expectation zero under `P`. -/
@[simp, grind =]
theorem integral_centeredDetIntegralL2_eq_zero (hM : IsLevyProcess P M)
    (hM2 : MemLp (M 1) 2 P) (T : ℝ≥0) (f : Lp ℝ 2 (timeMeasure T)) :
    ∫ ω, hM.centeredDetIntegralL2 hM2 T f ω ∂P = 0 := by
  have := hM.isProbabilityMeasure
  let Φ : Lp ℝ 2 (timeMeasure T) →L[ℝ] ℝ :=
    (innerSL ℝ (Lp.const 2 P (1 : ℝ))).comp (hM.centeredDetIntegralL2 hM2 T)
  have hΦ_eq (g : Lp ℝ 2 (timeMeasure T)) : Φ g = ∫ ω, hM.centeredDetIntegralL2 hM2 T g ω ∂P := by
    simpa [Φ, innerSL_apply_apply] using inner_lpConst_one (hM.centeredDetIntegralL2 hM2 T g)
  rw [← hΦ_eq f]
  refine (denseRange_stepToLp T).induction ?_ (isClosed_eq Φ.continuous continuous_const) f
  rintro _ ⟨v, rfl⟩
  rw [stepToLp_eq_sum, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [hΦ_eq]
  have heq : indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc p.1 p.2)
      measurableSet_Ioc (measure_ne_top _ _) (v p) = stepToLp T (Finsupp.single p (v p)) := by
    rw [stepToLp, Finsupp.linearCombination_single, smul_indicatorConstLp_one]
  rw [heq, centeredDetIntegralL2_stepToLp, stepCentered, Finsupp.linearCombination_single]
  rcases le_or_gt p.1 p.2 with hp | hp
  · simp only [hp, ↓reduceIte]
    let hM₀ := hM.centeredProc_isLevyProcess
    let hM₀2 : MemLp (centeredProc P M 1) 2 P := centeredProc_memLp hM hM2
    have hsub : ∫ ω, (v p • (hM₀.toL2 hM₀2 (min p.2 T : ℝ≥0) -
        hM₀.toL2 hM₀2 (min p.1 T : ℝ≥0)) : Lp ℝ 2 P) ω ∂P =
        ∫ ω, v p * (centeredProc P M (min p.2 T : ℝ≥0) ω -
          centeredProc P M (min p.1 T : ℝ≥0) ω) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (v p) (hM₀.toL2 hM₀2 (min p.2 T : ℝ≥0) -
          hM₀.toL2 hM₀2 (min p.1 T : ℝ≥0)),
        Lp.coeFn_sub (hM₀.toL2 hM₀2 (min p.2 T : ℝ≥0)) (hM₀.toL2 hM₀2 (min p.1 T : ℝ≥0)),
        hM₀.coeFn_toL2 hM₀2 (NNReal.coe_nonneg _), hM₀.coeFn_toL2 hM₀2 (NNReal.coe_nonneg _)]
        with ω h0 h1 h2 h3
      rw [h0, Pi.smul_apply, smul_eq_mul, h1, Pi.sub_apply, h2, h3]
    rw [hsub, integral_const_mul,
      centeredProc_integral_sub_eval hM (hM2.integrable one_le_two) (NNReal.coe_nonneg _)
        (by exact_mod_cast min_le_min_right T hp), mul_zero]
  · simp only [hp.not_ge, ↓reduceIte, smul_zero]
    exact (integral_congr_ae (Lp.coeFn_zero ℝ 2 P)).trans (by simp)

private lemma coeFn_detIntegralL2_eq_add (hM : IsLevyProcess P M) (hM2 : MemLp (M 1) 2 P)
    (T : ℝ≥0) (f : Lp ℝ 2 (timeMeasure T)) :
    ⇑(hM.detIntegralL2 hM2 T f) =ᵐ[P] fun ω ↦
      hM.centeredDetIntegralL2 hM2 T f ω + (∫ ω', M 1 ω' ∂P) * ∫ s, f s ∂timeMeasure T := by
  have := hM.isProbabilityMeasure
  let c : ℝ := (∫ ω', M 1 ω' ∂P) * ∫ s, f s ∂timeMeasure T
  rw [detIntegralL2_def]
  filter_upwards [Lp.coeFn_add (hM.centeredDetIntegralL2 hM2 T f) (Lp.const 2 P c),
    Lp.coeFn_const 2 P c] with ω h1 h2
  rw [h1, Pi.add_apply, h2, Function.const_apply]

/-- Expectation of `detIntegralL2`:
`∫ ω, hM.detIntegralL2 hM2 T f ω ∂P = (∫ ω, M 1 ω ∂P) * ∫ s, f s ∂timeMeasure T`. -/
@[simp, grind =]
theorem integral_detIntegralL2 (hM : IsLevyProcess P M) (hM2 : MemLp (M 1) 2 P) (T : ℝ≥0)
    (f : Lp ℝ 2 (timeMeasure T)) :
    ∫ ω, hM.detIntegralL2 hM2 T f ω ∂P = (∫ ω, M 1 ω ∂P) * ∫ s, f s ∂timeMeasure T := by
  have := hM.isProbabilityMeasure
  rw [integral_congr_ae (coeFn_detIntegralL2_eq_add hM hM2 T f),
    integral_add ((Lp.memLp _).integrable one_le_two) (integrable_const _),
    hM.integral_centeredDetIntegralL2_eq_zero, zero_add, integral_const, probReal_univ, one_smul]

/-- Variance of a deterministic `L²` integral equals `Var[M 1; P] * ‖f‖ ^ 2`. -/
@[simp, grind =]
theorem variance_detIntegralL2 (hM : IsLevyProcess P M) (hM2 : MemLp (M 1) 2 P) (T : ℝ≥0)
    (f : Lp ℝ 2 (timeMeasure T)) :
    Var[hM.detIntegralL2 hM2 T f; P] = Var[M 1; P] * ‖f‖ ^ 2 := by
  have := hM.isProbabilityMeasure
  rw [variance_congr (coeFn_detIntegralL2_eq_add hM hM2 T f),
    variance_add_const (Lp.stronglyMeasurable _).aestronglyMeasurable _,
    variance_of_integral_eq_zero (Lp.stronglyMeasurable _).aemeasurable
      (hM.integral_centeredDetIntegralL2_eq_zero hM2 T f)]
  have hsq : ∫ ω, hM.centeredDetIntegralL2 hM2 T f ω ^ 2 ∂P =
      ‖hM.centeredDetIntegralL2 hM2 T f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [sq])
  rw [hsq, hM.norm_centeredDetIntegralL2 hM2 T f, mul_pow, Real.sq_sqrt (variance_nonneg _ _)]

/-- Second raw moment of `detIntegralL2`:
`∫ ω, (hM.detIntegralL2 hM2 T f ω) ^ 2 ∂P = Var[M 1; P] * ‖f‖ ^ 2 +
((∫ ω, M 1 ω ∂P) * ∫ s, f s ∂timeMeasure T) ^ 2`. -/
theorem integral_sq_detIntegralL2 (hM : IsLevyProcess P M) (hM2 : MemLp (M 1) 2 P) (T : ℝ≥0)
    (f : Lp ℝ 2 (timeMeasure T)) :
    ∫ ω, (hM.detIntegralL2 hM2 T f ω) ^ 2 ∂P =
      Var[M 1; P] * ‖f‖ ^ 2 + ((∫ ω, M 1 ω ∂P) * ∫ s, f s ∂timeMeasure T) ^ 2 := by
  have := hM.isProbabilityMeasure
  have hvar := variance_eq_sub (Lp.memLp (hM.detIntegralL2 hM2 T f))
  rw [hM.variance_detIntegralL2, hM.integral_detIntegralL2] at hvar
  simp only [Pi.pow_apply] at hvar; linarith

/-- At horizon `T = 0`, `centeredDetIntegralL2` vanishes identically. -/
@[simp]
theorem centeredDetIntegralL2_zero (hM : IsLevyProcess P M) (hM2 : MemLp (M 1) 2 P)
    (f : Lp ℝ 2 (timeMeasure 0)) :
    hM.centeredDetIntegralL2 hM2 0 f = 0 := by
  apply norm_eq_zero.mp; rw [hM.norm_centeredDetIntegralL2, Lp.norm_def]; simp [timeMeasure_zero]

/-- At horizon `T = 0`, `detIntegralL2` vanishes identically. -/
@[simp]
theorem detIntegralL2_zero (hM : IsLevyProcess P M) (hM2 : MemLp (M 1) 2 P)
    (f : Lp ℝ 2 (timeMeasure 0)) :
    hM.detIntegralL2 hM2 0 f = 0 := by
  have := hM.isProbabilityMeasure
  rw [detIntegralL2_def, hM.centeredDetIntegralL2_zero, zero_add]
  have h0 : ∫ s, f s ∂timeMeasure 0 = 0 := by simp [timeMeasure_zero]
  rw [h0, mul_zero]; apply Lp.ext
  filter_upwards [Lp.coeFn_const 2 P (0 : ℝ), Lp.coeFn_zero ℝ 2 P] with ω h1 h2
  rw [h1, h2]; rfl

private lemma detIntegralL2_stepToLp_ae_eq (hM : IsLevyProcess P M) (hM2 : MemLp (M 1) 2 P)
    (T : ℝ≥0) (v : (ℝ≥0 × ℝ≥0) →₀ ℝ) :
    ⇑(hM.detIntegralL2 hM2 T (stepToLp T v)) =ᵐ[P]
      fun ω ↦ v.sum fun p c ↦
        if p.1 ≤ p.2 then c * (M (min p.2 T : ℝ≥0) ω - M (min p.1 T : ℝ≥0) ω) else 0 := by
  rw [stepToLp_eq_sum, Finsupp.sum, map_sum]
  have hcoe_sum := Lp.coeFn_finsetSum (s := v.support) (fun p ↦
    hM.detIntegralL2 hM2 T (indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc p.1 p.2)
      measurableSet_Ioc (measure_ne_top _ _) (v p)))
  have hcoe_terms : ∀ᶠ ω in ae P, ∀ p ∈ v.support,
      (hM.detIntegralL2 hM2 T (indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc p.1 p.2)
        measurableSet_Ioc (measure_ne_top _ _) (v p)) : Lp ℝ 2 P) ω =
        if p.1 ≤ p.2 then v p * (M (min p.2 T : ℝ≥0) ω - M (min p.1 T : ℝ≥0) ω) else 0 := by
    refine (eventually_all_finset v.support).mpr fun p _ ↦ ?_
    rw [hM.detIntegralL2_indicatorConstLp_Ioc hM2]
    rcases le_or_gt p.1 p.2 with hp | hp
    · simp only [hp, ↓reduceIte]
      filter_upwards [Lp.coeFn_smul (v p) (hM.toL2 hM2 (min p.2 T : ℝ≥0) -
          hM.toL2 hM2 (min p.1 T : ℝ≥0)),
        Lp.coeFn_sub (hM.toL2 hM2 (min p.2 T : ℝ≥0)) (hM.toL2 hM2 (min p.1 T : ℝ≥0)),
        hM.coeFn_toL2 hM2 (NNReal.coe_nonneg _), hM.coeFn_toL2 hM2 (NNReal.coe_nonneg _)] with
          ω h0 h1 h2 h3
      rw [h0, Pi.smul_apply, smul_eq_mul, h1, Pi.sub_apply, h2, h3]
    · simp only [hp.not_ge, ↓reduceIte]; exact Lp.coeFn_zero ℝ 2 P
  filter_upwards [hcoe_sum, hcoe_terms] with ω hsum hterms
  rw [hsum, Finset.sum_apply, Finsupp.sum, Finset.sum_congr rfl hterms]

private lemma tendsto_charFun_of_ae {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : ℕ → Ω → E} {Flim : Ω → E} (hF : ∀ k, Measurable (F k)) (hFlim : Measurable Flim)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ F k ω) atTop (𝓝 (Flim ω))) (t : E) :
    Tendsto (fun k ↦ charFun (P.map (F k)) t) atTop (𝓝 (charFun (P.map Flim) t)) := by
  have hmap_k (k : ℕ) :
      charFun (P.map (F k)) t = ∫ ω, Complex.exp ((⟪F k ω, t⟫_ℝ : ℂ) * Complex.I) ∂P := by
    rw [charFun_apply, integral_map (hF k).aemeasurable (by fun_prop)]
  have hmap_lim :
      charFun (P.map Flim) t = ∫ ω, Complex.exp ((⟪Flim ω, t⟫_ℝ : ℂ) * Complex.I) ∂P := by
    rw [charFun_apply, integral_map hFlim.aemeasurable (by fun_prop)]
  simp_rw [hmap_k, hmap_lim]
  have hae_k (k : ℕ) : AEStronglyMeasurable
      (fun ω ↦ Complex.exp ((⟪F k ω, t⟫_ℝ : ℂ) * Complex.I)) P :=
    (Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
      ((continuous_id.inner continuous_const).measurable.comp (hF k))).mul_const _))
      |>.aestronglyMeasurable
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hae_k
    (integrable_const (1 : ℝ)) (fun _ ↦ Eventually.of_forall fun _ ↦
      (Complex.norm_exp_ofReal_mul_I _).le) ?_
  filter_upwards [hae] with ω hω
  exact Complex.continuous_exp.continuousAt.tendsto.comp
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((continuous_id.inner continuous_const).continuousAt.tendsto.comp hω)).mul_const Complex.I)

/-- **Independence transfer for deterministic `L²` integrals**: if a family of real càdlàg
Lévy processes `(M i)` is mutually independent as processes on `ℝ≥0`, then for any family of
integrands `f i : Lp ℝ 2 (timeMeasure T)`, the integrals `detIntegralL2 (hM i) (hM2 i) T (f i)`
are mutually independent under `P`. -/
theorem indepFun_detIntegralL2_of_iIndepFun {ι : Type*}
    {M : ι → ℝ → Ω → ℝ} (hM : ∀ i, IsLevyProcess P (M i)) (hM2 : ∀ i, MemLp (M i 1) 2 P)
    (h_indep : iIndepFun (fun i ω (t : ℝ≥0) ↦ M i t ω) P)
    (T : ℝ≥0) (f : ι → Lp ℝ 2 (timeMeasure T)) :
    iIndepFun (fun i ↦ ⇑((hM i).detIntegralL2 (hM2 i) T (f i))) P := by
  have := h_indep.isProbabilityMeasure
  rw [iIndepFun_iff_finset]; intro s
  have happrox : ∀ i : s, ∃ v : ℕ → ((ℝ≥0 × ℝ≥0) →₀ ℝ),
      Tendsto (fun n ↦ stepToLp T (v n)) atTop (𝓝 (f i.1)) := fun i ↦ by
    obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp ((denseRange_stepToLp T) (f i.1))
    choose v hv using hu_mem; exact ⟨v, by simpa only [hv] using hu_tend⟩
  choose v hv using happrox
  let Ylp : s → Lp ℝ 2 P := fun i ↦ (hM i.1).detIntegralL2 (hM2 i.1) T (f i.1)
  let Y : s → Ω → ℝ := fun i ↦ ⇑(Ylp i)
  let Yn : ℕ → s → Ω → ℝ := fun n i ↦ ⇑((hM i.1).detIntegralL2 (hM2 i.1) T (stepToLp T (v i n)))
  let G : ℕ → Ω → PiLp 2 (fun _ : s ↦ ℝ) := fun n ω ↦ WithLp.toLp 2 (fun i ↦ Yn n i ω)
  let Glim : Ω → PiLp 2 (fun _ : s ↦ ℝ) := fun ω ↦ WithLp.toLp 2 (fun i ↦ Y i ω)
  have hG_meas (n : ℕ) : Measurable (G n) :=
    (PiLp.continuous_toLp 2 (fun _ : s ↦ ℝ)).measurable.comp
      (Measurable.of_eval fun i ↦ (Lp.stronglyMeasurable _).measurable)
  have hGlim_meas : Measurable Glim :=
    (PiLp.continuous_toLp 2 (fun _ : s ↦ ℝ)).measurable.comp
      (Measurable.of_eval fun i ↦ (Lp.stronglyMeasurable _).measurable)
  have heLp_tend : Tendsto (fun n ↦ eLpNorm (G n - Glim) 2 P) atTop (𝓝 0) := by
    have hnorm_sum (n : ℕ) (ω : Ω) : ‖G n ω - Glim ω‖ ≤ ∑ i : s, ‖Yn n i ω - Y i ω‖ := by
      have hsq : ‖G n ω - Glim ω‖ ^ 2 = ∑ i : s, ‖Yn n i ω - Y i ω‖ ^ 2 := by
        simpa [G, Glim, Real.norm_eq_abs] using
          PiLp.norm_sq_eq_of_L2 (fun _ : s ↦ ℝ) (G n ω - Glim ω)
      have hsq_le : ‖G n ω - Glim ω‖ ^ 2 ≤ (∑ i : s, ‖Yn n i ω - Y i ω‖) ^ 2 :=
        hsq.trans_le (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _)
      nlinarith [norm_nonneg (G n ω - Glim ω),
        Finset.sum_nonneg (s := Finset.univ) fun (i : s) _ ↦ norm_nonneg (Yn n i ω - Y i ω)]
    have hbound (n : ℕ) : eLpNorm (G n - Glim) 2 P ≤ ∑ i : s, eLpNorm (Yn n i - Y i) 2 P := by
      calc eLpNorm (G n - Glim) 2 P
          ≤ eLpNorm (∑ i : s, fun ω ↦ ‖Yn n i ω - Y i ω‖) 2 P := by
            refine eLpNorm_mono_ae ((hG_meas n).sub hGlim_meas).aestronglyMeasurable
              (Eventually.of_forall fun ω ↦ ?_)
            simpa only [Pi.sub_apply, Finset.sum_apply, Real.norm_of_nonneg
              (Finset.sum_nonneg (s := Finset.univ) fun (i : s) _ ↦
                norm_nonneg (Yn n i ω - Y i ω))] using hnorm_sum n ω
        _ ≤ ∑ i : s, eLpNorm (fun ω ↦ ‖Yn n i ω - Y i ω‖) 2 P := eLpNorm_sum_le one_le_two
        _ = ∑ i : s, eLpNorm (Yn n i - Y i) 2 P := Finset.sum_congr rfl fun i _ ↦
            eLpNorm_norm (Yn n i - Y i)
              ((Lp.stronglyMeasurable _).sub (Lp.stronglyMeasurable _)).aestronglyMeasurable
    have hterm_tend (i : s) : Tendsto (fun n ↦ eLpNorm (Yn n i - Y i) 2 P) atTop (𝓝 0) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp
        (((hM i.1).detIntegralL2 (hM2 i.1) T).continuous.tendsto (f i.1) |>.comp (hv i))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_finsetSum Finset.univ fun i _ ↦ hterm_tend i) (fun _ ↦ zero_le) hbound
  obtain ⟨ns, -, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) heLp_tend).exists_seq_tendsto_ae
  have hYn_indep (n : ℕ) : iIndepFun (Yn n) P := by
    let Φ (i : s) (path : ℝ≥0 → ℝ) : ℝ :=
      (v i n).sum fun p c ↦ if p.1 ≤ p.2 then c * (path (min p.2 T) - path (min p.1 T)) else 0
    have hΦ_meas (i : s) : Measurable (Φ i) := Finset.measurable_fun_sum _ fun p _ ↦ by
      by_cases hp : p.1 ≤ p.2
      · simp only [hp, ↓reduceIte]
        exact measurable_const.mul ((measurable_pi_apply _).sub (measurable_pi_apply _))
      · simp [hp]
    exact ((h_indep.precomp Subtype.val_injective).comp Φ hΦ_meas).congr fun i ↦
      ((detIntegralL2_stepToLp_ae_eq (hM i.1) (hM2 i.1) T (v i n)).symm).mono fun _ hω ↦ hω
  refine (iIndepFun_iff_charFun_pi
    fun i ↦ (Lp.stronglyMeasurable (Ylp i)).aemeasurable).mpr fun t ↦ ?_
  have hcf_step (k : ℕ) :
      charFun (P.map (G (ns k))) t = ∏ i : s, charFun (P.map (Yn (ns k) i)) (t i) := by
    simpa [G] using (iIndepFun_iff_charFun_pi fun i ↦
      (Lp.stronglyMeasurable _).aemeasurable).mp (hYn_indep (ns k)) t
  have hcf_lhs := tendsto_charFun_of_ae (fun k ↦ hG_meas (ns k)) hGlim_meas hns_ae t
  have hcf_rhs : Tendsto (fun k ↦ ∏ i : s, charFun (P.map (Yn (ns k) i)) (t i)) atTop
      (𝓝 (∏ i : s, charFun (P.map (Y i)) (t i))) :=
    tendsto_finsetProd Finset.univ fun i _ ↦ tendsto_charFun_of_ae
      (fun k ↦ (Lp.stronglyMeasurable _).measurable) (Lp.stronglyMeasurable (Ylp i)).measurable
      (hns_ae.mono fun ω hω ↦
        (PiLp.continuous_apply 2 (fun _ : s ↦ ℝ) i).continuousAt.tendsto.comp hω)
      (t i)
  exact tendsto_nhds_unique (hcf_lhs.congr' (Filter.Eventually.of_forall hcf_step)) hcf_rhs

end

end IsLevyProcess

/-! ### Unit-rate Poisson process witness -/

section

/-- `unitPoissonProcess` is a càdlàg Lévy process under the canonical Poisson point process law. -/
theorem isLevyProcess_unitPoissonProcess :
    IsLevyProcess (((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw)
      unitPoissonProcess := by
  rw [unitPoissonProcess_def]
  exact (isSubordinator_prmSubordinator isSubordinatorLevyMeasure_dirac_one).isLevyProcess

/-- At time `1`, `unitPoissonProcess 1` is square-integrable under the canonical Poisson point
process law. -/
theorem unitPoissonProcess_memLp_two :
    MemLp (unitPoissonProcess 1) 2
      (((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw) := by
  let P₀ := ((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw
  have hlaw : HasLaw (unitPoissonProcess 1) ((poissonMeasure 1).map (Nat.cast : ℕ → ℝ)) P₀ := by
    simpa [P₀] using hasLaw_unitPoissonProcess zero_le_one
  have hm : MemLp id (2 : ℝ≥0) (Measure.map (unitPoissonProcess 1) P₀) := by
    rw [hlaw.map_eq]
    exact TauCeti.Probability.memLp_id_map_cast_poissonMeasure 1 2
  simpa using (memLp_map_measure_iff aestronglyMeasurable_id hlaw.aemeasurable).mp hm

/-- The unit-rate Poisson process has expectation `1` at time `1`. -/
@[simp, grind =]
theorem integral_unitPoissonProcess_one :
    ∫ ω, unitPoissonProcess 1 ω
      ∂(((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw) = 1 := by
  have hlaw : HasLaw (unitPoissonProcess 1) ((poissonMeasure 1).map (Nat.cast : ℕ → ℝ))
      (((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw) := by
    simpa using hasLaw_unitPoissonProcess zero_le_one
  simpa using TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure hlaw

/-- The unit-rate Poisson process has variance `1` at time `1`. -/
@[simp, grind =]
theorem variance_unitPoissonProcess_one :
    Var[unitPoissonProcess 1;
      ((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw] = 1 := by
  have hlaw : HasLaw (unitPoissonProcess 1) ((poissonMeasure 1).map (Nat.cast : ℕ → ℝ))
      (((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw) := by
    simpa using hasLaw_unitPoissonProcess zero_le_one
  simpa using TauCeti.Probability.variance_of_hasLaw_map_cast_poissonMeasure hlaw

/-- Concrete second-moment witness for `detIntegralL2` on the unit-rate Poisson process over
`(0, 1]`: `𝔼[(∫₀¹ 1 dN_s)²] = Var(N_1) * 1 + (𝔼[N_1] * 1)² = 2`. -/
theorem integral_sq_detIntegralL2_unitPoissonProcess_Ioc_one :
    ∫ ω, (isLevyProcess_unitPoissonProcess.detIntegralL2 unitPoissonProcess_memLp_two 1
      (indicatorConstLp 2 (s := Ioc 0 1) measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)) ω) ^ 2
      ∂(((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw) = 2 := by
  rw [IsLevyProcess.integral_sq_detIntegralL2, variance_unitPoissonProcess_one,
    integral_unitPoissonProcess_one,
    IsLevyProcess.integral_indicatorConstLp_Ioc 1 0 1 zero_le_one 1,
    norm_indicatorConstLp (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num),
    IsLevyProcess.real_min_sub_min 1 zero_le_one]
  simp
  norm_num

end

end ProbabilityTheory
