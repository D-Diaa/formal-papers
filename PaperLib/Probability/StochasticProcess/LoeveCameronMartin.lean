module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Loève's Linear Isometry and the Cameron–Martin Theorem on Continuous Path Spaces

This module develops the reproducing-kernel evaluation embedding, measurable continuous-path
reconstruction, Banach-space Gaussian realization, Loève's linear isometry into $L^2$, and the
infinite-dimensional Cameron–Martin Radon–Nikodym and Kullback–Leibler divergence theorems for
centered Gaussian measures on $C(T, \mathbb{R})$.

## Main declarations

* `ProbabilityTheory.kolmogorovToContinuousMap`,
  `ProbabilityTheory.kolmogorovToContinuousMap_injective`: injective linear evaluation map from
  the Kolmogorov space of a continuous positive-semidefinite kernel into $C(T, \mathbb{R})$.
* `ProbabilityTheory.continuousExtensionMap`,
  `ProbabilityTheory.isGaussian_map_continuousExtensionMap`: deterministic measurable retraction
  $(T \to \mathbb{R}) \to C(T, \mathbb{R})$ and Banach Gaussianity of continuous processes.
* `ProbabilityTheory.loeveIsometry`, `ProbabilityTheory.map_add_eq_withDensity_loeveIsometry`,
  `ProbabilityTheory.klDiv_map_add_eq_half_norm_sq`: Loève's linear isometry and the
  infinite-dimensional Cameron–Martin Radon–Nikodym and Kullback–Leibler divergence theorems.
* `ProbabilityTheory.exists_gaussian_unitInterval_klDiv_pos_and_not_absolutelyContinuous`:
  centered Gaussian witness on $C([0, 1], \mathbb{R})$ with positive finite relative entropy on a
  reproducing-kernel shift and non-absolute continuity outside the reproducing-kernel space.
-/

public section

open Complex Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Continuous evaluation embedding of the Kolmogorov Hilbert space -/

section KolmogorovEmbedding

variable {T : Type*} [TopologicalSpace T] {K : Matrix T T ℝ} (hK : K.PosSemidef)
  (hK_cont : Continuous (Function.uncurry K))

/-- Linear evaluation map sending `μ : hK.KolmogorovSpace` to `t ↦ ⟪hK.kolmogorovFeature t, μ⟫_ℝ`
in `C(T, ℝ)` for a jointly continuous positive-semidefinite kernel `K`. -/
noncomputable def kolmogorovToContinuousMap : hK.KolmogorovSpace →ₗ[ℝ] C(T, ℝ) where
  toFun μ := ⟨fun t ↦ ⟪hK.kolmogorovFeature t, μ⟫_ℝ,
    (hK.continuous_kolmogorovFeature hK_cont).inner continuous_const⟩
  map_add' μ ν := by ext t; exact inner_add_right (hK.kolmogorovFeature t) μ ν
  map_smul' c μ := by ext t; exact real_inner_smul_right (hK.kolmogorovFeature t) μ c

/-- Explicit continuous-map expansion of `kolmogorovToContinuousMap`. -/
theorem kolmogorovToContinuousMap_def (μ : hK.KolmogorovSpace) :
    kolmogorovToContinuousMap hK hK_cont μ = ⟨fun t ↦ ⟪hK.kolmogorovFeature t, μ⟫_ℝ,
      (hK.continuous_kolmogorovFeature hK_cont).inner continuous_const⟩ := by rfl

@[simp, grind =]
theorem kolmogorovToContinuousMap_apply (μ : hK.KolmogorovSpace) (t : T) :
    kolmogorovToContinuousMap hK hK_cont μ t = ⟪hK.kolmogorovFeature t, μ⟫_ℝ := by rfl

@[grind =]
theorem kolmogorovToContinuousMap_kolmogorovFeature (s t : T) :
    kolmogorovToContinuousMap hK hK_cont (hK.kolmogorovFeature s) t = K t s :=
  hK.inner_kolmogorovFeature t s

/-- Pointwise evaluation of `kolmogorovToContinuousMap` on a finite sum. -/
theorem kolmogorovToContinuousMap_sum {ι : Type*} (s : Finset ι) (f : ι → hK.KolmogorovSpace)
    (t : T) : kolmogorovToContinuousMap hK hK_cont (∑ i ∈ s, f i) t =
      ∑ i ∈ s, kolmogorovToContinuousMap hK hK_cont (f i) t := by simp [map_sum]

/-- Injectivity of `kolmogorovToContinuousMap`, proved via density of canonical feature spans. -/
theorem kolmogorovToContinuousMap_injective :
    Function.Injective (kolmogorovToContinuousMap hK hK_cont) := by
  rw [injective_iff_map_eq_zero]; intro μ hμ
  have hdense := Submodule.dense_iff_topologicalClosure_eq_top.mpr hK.kolmogorovFeature_dense
  have hclm : innerSL ℝ μ = 0 := ContinuousLinearMap.ext_on hdense fun _ ⟨t, ht⟩ ↦ by
    subst ht; simpa [kolmogorovToContinuousMap_apply, real_inner_comm] using
      DFunLike.congr_fun hμ t
  exact inner_self_eq_zero.mp
    (by simpa only [innerSL_apply_apply, zero_apply] using DFunLike.congr_fun hclm μ)

@[simp]
theorem kolmogorovToContinuousMap_eq_zero_iff (μ : hK.KolmogorovSpace) :
    kolmogorovToContinuousMap hK hK_cont μ = 0 ↔ μ = 0 :=
  map_eq_zero_iff _ (kolmogorovToContinuousMap_injective hK hK_cont)

end KolmogorovEmbedding

/-! ### Measurable continuous-path reconstruction and Banach Gaussian realization -/

section ContinuousPathGaussian

variable {T : Type*} [PseudoMetricSpace T] [CompactSpace T]

private lemma secondCountable_continuousMap : SecondCountableTopology C(T, ℝ) := by
  have : SecondCountableTopology T := UniformSpace.secondCountable_of_separable T; infer_instance

private lemma exists_cover (m : ℕ) :
    ∃ F : Finset T, (univ : Set T) ⊆ ⋃ s ∈ F, Metric.ball s (1 / ((m : ℝ) + 1)) :=
  isCompact_univ.elim_finite_subcover (fun s : T ↦ Metric.ball s (1 / ((m : ℝ) + 1)))
    (fun _ ↦ Metric.isOpen_ball) fun t _ ↦ mem_iUnion.mpr ⟨t, Metric.mem_ball_self (by positivity)⟩

private noncomputable def coverFinset (m : ℕ) : Finset T := (exists_cover m).choose

private noncomputable def rawTent (m : ℕ) (s : T) : C(T, ℝ) :=
  ⟨fun t ↦ max 0 (2 / ((m : ℝ) + 1) - dist t s),
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))⟩

private lemma sum_rawTent_pos (m : ℕ) (t : T) : 0 < ∑ s ∈ coverFinset m, rawTent m s t := by
  obtain ⟨s₀, hs₀, hdist⟩ : ∃ s ∈ coverFinset m, dist t s < 1 / ((m : ℝ) + 1) := by
    simpa [coverFinset, Metric.mem_ball] using (exists_cover m).choose_spec (mem_univ t)
  have h12 : 1 / ((m : ℝ) + 1) < 2 / ((m : ℝ) + 1) :=
    div_lt_div_of_pos_right one_lt_two (by positivity)
  refine lt_of_lt_of_le ?_
    (Finset.single_le_sum (f := fun s ↦ rawTent m s t) (fun s _ ↦ by simp [rawTent]) hs₀)
  simp only [rawTent, ContinuousMap.coe_mk, lt_max_iff]; right; linarith

private noncomputable def partitionTent (m : ℕ) (s : T) : C(T, ℝ) :=
  ⟨fun t ↦ rawTent m s t / ∑ s' ∈ coverFinset m, rawTent m s' t,
    (rawTent m s).continuous.div (by fun_prop) fun t ↦ (sum_rawTent_pos m t).ne'⟩

private lemma partitionTent_nonneg (m : ℕ) (s t : T) : 0 ≤ partitionTent m s t :=
  div_nonneg (le_max_left 0 _) (sum_rawTent_pos m t).le

private lemma sum_partitionTent_eq_one (m : ℕ) (t : T) :
    ∑ s ∈ coverFinset m, partitionTent m s t = 1 := by
  simp only [partitionTent, ContinuousMap.coe_mk, ← Finset.sum_div]
  exact div_self (sum_rawTent_pos m t).ne'

private noncomputable def approxMap (m : ℕ) (g : T → ℝ) : C(T, ℝ) :=
  ∑ s ∈ coverFinset m, g s • partitionTent m s

private lemma norm_approxMap_le (m : ℕ) (f : C(T, ℝ)) : ‖approxMap m f‖ ≤ ‖f‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg f)]; intro t
  simp only [approxMap, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul,
    Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun s ↦ ‖f‖ * partitionTent m s t) fun s _ ↦ ?_).trans_eq ?_)
  · rw [abs_mul, abs_of_nonneg (partitionTent_nonneg m s t)]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm s) (partitionTent_nonneg m s t)
  · rw [← Finset.mul_sum, sum_partitionTent_eq_one, mul_one]

private lemma tendsto_approxMap (f : C(T, ℝ)) : Tendsto (fun m ↦ approxMap m f) atTop (𝓝 f) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  refine ⟨N, fun m hm ↦ lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).mpr fun t ↦ ?_)
    (half_lt_self hε)⟩
  have hsub : approxMap m f t - f t = ∑ s ∈ coverFinset m, (f s - f t) * partitionTent m s t := by
    simp only [approxMap, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    nth_rw 1 [← mul_one (f t), ← sum_partitionTent_eq_one m t, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Real.dist_eq, hsub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun s ↦ (ε / 2) * partitionTent m s t) fun s _ ↦ ?_).trans_eq
      (by rw [← Finset.mul_sum, sum_partitionTent_eq_one, mul_one]))
  rw [abs_mul, abs_of_nonneg (partitionTent_nonneg m s t)]
  by_cases hne : partitionTent m s t = 0
  · simp [hne]
  · have hdist : dist t s ≤ 2 / ((m : ℝ) + 1) := by
      by_contra hlt; push Not at hlt
      exact hne (by simp [partitionTent, rawTent, max_eq_left (by linarith :
        2 / ((m : ℝ) + 1) - dist t s ≤ 0)])
    have hposN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hltδ : 2 / ((m : ℝ) + 1) < δ := (div_le_div_of_nonneg_left (by norm_num) hposN
      (by exact_mod_cast Nat.succ_le_succ hm)).trans_lt
        ((div_lt_iff₀ hposN).mpr (by linarith [(div_lt_iff₀ hδ).mp hN]))
    exact mul_le_mul_of_nonneg_right
      (hmod (by simpa [dist_comm] using hdist.trans_lt hltδ)).le (partitionTent_nonneg m s t)

private lemma measurable_approxMap (m : ℕ) : Measurable (approxMap (T := T) m) := by
  have := secondCountable_continuousMap (T := T)
  exact Finset.measurable_sum _ fun s _ ↦ (measurable_pi_apply s).smul_const (partitionTent m s)

/-- Deterministic measurable retraction from arbitrary paths `T → ℝ` onto `C(T, ℝ)`. -/
noncomputable def continuousExtensionMap (g : T → ℝ) : C(T, ℝ) := by
  classical
  exact if CauchySeq (fun m ↦ approxMap m g) then limUnder atTop (fun m ↦ approxMap m g) else 0

/-- Product-to-Borel measurability of `continuousExtensionMap : (T → ℝ) → C(T, ℝ)`. -/
theorem measurable_continuousExtensionMap : Measurable (continuousExtensionMap (T := T)) := by
  classical
  have := secondCountable_continuousMap (T := T)
  have hgood_eq : {g : T → ℝ | CauchySeq (fun m ↦ approxMap m g)} =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ (m : ℕ) (_ : N ≤ m) (n : ℕ) (_ : N ≤ n),
        {g : T → ℝ | dist (approxMap m g) (approxMap n g) < 1 / ((k : ℝ) + 1)} := by
    ext g; simp only [Set.mem_ofPred_eq, mem_iInter, mem_iUnion, Metric.cauchySeq_iff]
    refine ⟨fun hg k ↦ hg (1 / ((k : ℝ) + 1)) (by positivity), fun hg ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; obtain ⟨N, hN⟩ := hg k
    exact ⟨N, fun m hm n hn ↦ (hN m hm n hn).trans hk⟩
  have hgood : MeasurableSet {g : T → ℝ | CauchySeq (fun m ↦ approxMap m g)} := hgood_eq ▸
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun m ↦
      MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt ((measurable_approxMap m).dist (measurable_approxMap n)) measurable_const
  refine measurable_of_tendsto_metrizable (f := fun m g ↦
      if CauchySeq (fun n ↦ approxMap n g) then approxMap m g else 0)
    (fun m ↦ Measurable.ite hgood (measurable_approxMap m) measurable_const)
    (tendsto_pi_nhds.mpr fun g ↦ ?_)
  by_cases hg : CauchySeq (fun n ↦ approxMap n g)
  · obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hg
    simpa [continuousExtensionMap, hg, hf.limUnder_eq] using hf
  · simp [continuousExtensionMap, hg]

@[simp]
theorem continuousExtensionMap_coe (f : C(T, ℝ)) : continuousExtensionMap (f : T → ℝ) = f := by
  have hf := tendsto_approxMap f; simp [continuousExtensionMap, hf.cauchySeq, hf.limUnder_eq]

/-- On every continuous function `g : T → ℝ`, `continuousExtensionMap g` agrees with `g`. -/
theorem continuousExtensionMap_of_continuous {g : T → ℝ} (hg : Continuous g) (t : T) :
    continuousExtensionMap g t = g t :=
  DFunLike.congr_fun (continuousExtensionMap_coe ⟨g, hg⟩) t

private lemma tendsto_charFun_of_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z_seq : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hZm : ∀ m, AEMeasurable (Z_seq m) P) (hZ : AEMeasurable Z P)
    (htend : ∀ᵐ ω ∂P, Tendsto (fun m ↦ Z_seq m ω) atTop (𝓝 (Z ω))) (ξ : ℝ) :
    Tendsto (fun m ↦ charFun (P.map (Z_seq m)) ξ) atTop (𝓝 (charFun (P.map Z) ξ)) := by
  have heq : ∀ {W : Ω → ℝ}, AEMeasurable W P →
      charFun (P.map W) ξ = ∫ ω, cexp (ξ * W ω * I) ∂P := fun hW ↦ by
    rw [charFun_apply_real, integral_map hW (Continuous.aestronglyMeasurable (by fun_prop))]
  simp_rw [fun m ↦ heq (hZm m), heq hZ]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun m ↦ (Continuous.aestronglyMeasurable (f := fun r : ℝ ↦ cexp (ξ * r * I))
      (by fun_prop)).comp_aemeasurable (hZm m)) (integrable_const 1)
    (fun m ↦ Eventually.of_forall fun ω ↦ by
      simpa [mul_assoc] using (Complex.norm_exp_ofReal_mul_I (ξ * Z_seq m ω)).le)
    (htend.mono fun ω hω ↦
      (Continuous.tendsto (f := fun r : ℝ ↦ cexp (ξ * r * I)) (by fun_prop) (Z ω)).comp hω)

private lemma isGaussian_map_of_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z_seq : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hZ_gauss : ∀ m, HasGaussianLaw (Z_seq m) P) (hZ_meas : Measurable Z)
    (htend : ∀ᵐ ω ∂P, Tendsto (fun m ↦ Z_seq m ω) atTop (𝓝 (Z ω))) :
    IsGaussian (P.map Z) := by
  let μ_seq : ℕ → ℝ := fun m ↦ P[Z_seq m]
  let v_seq : ℕ → ℝ≥0 := fun m ↦ Var[Z_seq m; P].toNNReal
  have hlaw : ∀ m, P.map (Z_seq m) = gaussianReal (μ_seq m) (v_seq m) :=
    fun m ↦ (hZ_gauss m).map_eq_gaussianReal
  have hcf_tend : ∀ ξ : ℝ, Tendsto (fun m ↦ charFun (gaussianReal (μ_seq m) (v_seq m)) ξ)
      atTop (𝓝 (charFun (P.map Z) ξ)) := fun ξ ↦ by
    simpa [hlaw] using tendsto_charFun_of_tendsto_ae
      (fun m ↦ (hZ_gauss m).aemeasurable) hZ_meas.aemeasurable htend ξ
  have : IsProbabilityMeasure (P.map Z) :=
    ⟨by rw [Measure.map_apply hZ_meas .univ, preimage_univ, measure_univ]⟩
  have hcf_cont : Continuous (fun ξ : ℝ ↦ charFun (P.map Z) ξ) := by
    simp_rw [charFun_apply_real]
    exact continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
      (fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
      (fun ξ ↦ Eventually.of_forall fun x ↦ by
        simpa [mul_assoc] using (Complex.norm_exp_ofReal_mul_I (ξ * x)).le)
      (integrable_const 1) (Eventually.of_forall fun _ ↦ by fun_prop)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcf_cont.continuousAt (1 / 2) (by norm_num)
  let ξ₀ : ℝ := δ / 2; have hξ₀_pos : 0 < ξ₀ := half_pos hδ
  have hnorm_ge : (1 / 2 : ℝ) ≤ ‖charFun (P.map Z) ξ₀‖ := by
    have hb := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hξ₀_pos]; exact half_lt_self hδ)
    rw [charFun_zero, probReal_univ, ofReal_one, dist_eq_norm, norm_sub_rev] at hb
    have htri := norm_sub_norm_le (1 : ℂ) (charFun (P.map Z) ξ₀); norm_num at htri; linarith
  have hnorm_tend : Tendsto (fun m ↦ Real.exp (-(v_seq m : ℝ) * ξ₀ ^ 2 / 2))
      atTop (𝓝 ‖charFun (P.map Z) ξ₀‖) :=
    ((continuous_norm.tendsto _).comp (hcf_tend ξ₀)).congr fun m ↦ by
      rw [Function.comp_apply, charFun_gaussianReal, Complex.norm_exp]; congr 1
      simp only [sub_re, mul_re, mul_im, I_re, mul_zero, ofReal_re, ofReal_im, I_im, mul_one,
        zero_sub, div_ofNat_re, ← Complex.ofReal_pow]; ring
  let v₀ : ℝ := -2 * Real.log ‖charFun (P.map Z) ξ₀‖ / ξ₀ ^ 2
  have hv_tend : Tendsto (fun m ↦ (v_seq m : ℝ)) atTop (𝓝 v₀) :=
    ((((Real.continuousAt_log (by linarith)).tendsto.comp hnorm_tend).const_mul (-2)).div_const
      (ξ₀ ^ 2)).congr fun m ↦ by
      have := sq_pos_of_pos hξ₀_pos; rw [Function.comp_apply, Real.log_exp]; field_simp
  have hv₀_nn : 0 ≤ v₀ := ge_of_tendsto' hv_tend fun _ ↦ NNReal.coe_nonneg _
  let q : ℝ → ℝ := fun x ↦ 1 / (1 + x ^ 2)
  have hq_cont : Continuous q :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2)) fun _ ↦ by positivity
  have hq_pos : ∀ x, 0 < q x := fun _ ↦ by dsimp [q]; positivity
  have hq_le : ∀ x, ‖q x‖ ≤ 1 := fun x ↦ (Real.norm_of_nonneg (hq_pos x).le).trans_le
    (div_le_one_of_le₀ (by linarith [sq_nonneg x]) (by positivity))
  have hc_pos : 0 < ∫ ω, q (Z ω) ∂P := by
    rw [integral_pos_iff_support_of_nonneg (fun ω ↦ (hq_pos (Z ω)).le)
      (Integrable.mono' (integrable_const 1) (hq_cont.measurable.comp hZ_meas).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ hq_le (Z ω))),
      show (Function.support fun ω ↦ q (Z ω)) = univ from ext fun _ ↦ by simp [(hq_pos _).ne']]
    simp
  have hq_tend : Tendsto (fun m ↦ ∫ x, q x ∂gaussianReal (μ_seq m) (v_seq m))
      atTop (𝓝 (∫ ω, q (Z ω) ∂P)) := by
    simp_rw [(show ∀ m, ∫ x, q x ∂gaussianReal (μ_seq m) (v_seq m) = ∫ ω, q (Z_seq m ω) ∂P from
      fun m ↦ by
        rw [← hlaw m, integral_map (hZ_gauss m).aemeasurable hq_cont.aestronglyMeasurable])]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ hq_cont.aestronglyMeasurable.comp_aemeasurable (hZ_gauss m).aemeasurable)
      (integrable_const 1) (fun _ ↦ Eventually.of_forall fun _ ↦ hq_le _)
      (htend.mono fun _ hω ↦ (hq_cont.tendsto _).comp hω)
  let M_sq : ℝ := max 0 (4 * (1 + 2 * (v₀ + 1)) / (∫ ω, q (Z ω) ∂P))
  have hμ_ev : ∀ᶠ m in atTop, |μ_seq m| ≤ Real.sqrt M_sq := by
    filter_upwards [(tendsto_order.mp hq_tend).1 ((∫ ω, q (Z ω) ∂P) / 2) (half_lt_self hc_pos),
      hv_tend.eventually (ge_mem_nhds (lt_add_one v₀))] with m hm hvm
    have hsq_int : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal 0 (v_seq m)) :=
      ((memLp_id_gaussianReal 2).integrable_norm_pow two_ne_zero).congr
        (Eventually.of_forall fun y ↦ by simp)
    have hsq_val : ∫ y, y ^ 2 ∂gaussianReal 0 (v_seq m) = (v_seq m : ℝ) := by
      simpa using (variance_eq_integral measurable_id'.aemeasurable).symm.trans
        (variance_fun_id_gaussianReal (μ := 0) (v := v_seq m))
    have hq_gauss : ∫ x, q x ∂gaussianReal (μ_seq m) (v_seq m) ≤
        (1 + 2 * (v_seq m : ℝ)) / (1 + (μ_seq m) ^ 2 / 2) := by
      rw [show gaussianReal (μ_seq m) (v_seq m) = (gaussianReal 0 (v_seq m)).map
          (fun y : ℝ ↦ y + μ_seq m) by simp [gaussianReal_map_add_const],
        integral_map (measurable_id'.add_const _).aemeasurable hq_cont.aestronglyMeasurable]
      refine (integral_mono (Integrable.mono' (integrable_const 1)
          (hq_cont.comp (continuous_id.add continuous_const)).aestronglyMeasurable
          (Eventually.of_forall fun _ ↦ hq_le _))
        (((integrable_const 1).fun_add (hsq_int.const_mul 2)).div_const
          (1 + (μ_seq m) ^ 2 / 2)) fun y ↦ ?_).trans_eq ?_
      · change 1 / (1 + (y + μ_seq m) ^ 2) ≤ (1 + 2 * y ^ 2) / (1 + (μ_seq m) ^ 2 / 2)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (2 * y + μ_seq m), sq_nonneg (y * (y + μ_seq m))]
      · rw [integral_div, integral_add (integrable_const 1) (hsq_int.const_mul 2), integral_const,
          probReal_univ, one_smul, integral_const_mul, hsq_val]
    have hmul := (lt_div_iff₀ (by positivity : 0 < 1 + (μ_seq m) ^ 2 / 2)).mp (hm.trans_le hq_gauss)
    refine (Real.sqrt_sq_eq_abs (μ_seq m)) ▸ Real.sqrt_le_sqrt (le_trans ?_ (le_max_right 0 _))
    rw [le_div_iff₀ hc_pos]; nlinarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp hμ_ev
  obtain ⟨μ₀, -, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n ↦ μ_seq (n + N)) fun n ↦ abs_le.mp (hN (n + N) (Nat.le_add_left N n))
  have hφN : Tendsto (fun k ↦ φ k + N) atTop atTop := tendsto_atTop.mpr fun b ↦
    (tendsto_atTop.mp hφ_mono.tendsto_atTop b).mono fun _ hk ↦ hk.trans (Nat.le_add_right _ _)
  have hv_sub : Tendsto (fun k ↦ (v_seq (φ k + N) : ℝ)) atTop (𝓝 (v₀.toNNReal : ℝ)) := by
    rw [Real.coe_toNNReal v₀ hv₀_nn]; exact hv_tend.comp hφN
  have hmap_eq : P.map Z = gaussianReal μ₀ v₀.toNNReal := by
    refine Measure.ext_of_charFun (funext fun ξ ↦ tendsto_nhds_unique ((hcf_tend ξ).comp hφN) ?_)
    simp_rw [charFun_gaussianReal]
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      (((tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
        hφ_tend)).mul tendsto_const_nhds).sub
          (((Complex.continuous_ofReal.continuousAt.tendsto.comp hv_sub).mul
            tendsto_const_nhds).div_const 2))
  rw [hmap_eq]; infer_instance

private lemma continuous_cov_eval_isGaussian (P₀ : Measure C(T, ℝ)) [IsGaussian P₀] :
    Continuous (Function.uncurry fun t s : T ↦
      cov[fun x : C(T, ℝ) ↦ x t, fun x : C(T, ℝ) ↦ x s; P₀]) := by
  have := secondCountable_continuousMap (T := T)
  have heq : (Function.uncurry fun t s : T ↦
      cov[fun x : C(T, ℝ) ↦ x t, fun x : C(T, ℝ) ↦ x s; P₀]) = fun p : T × T ↦
        (∫ x : C(T, ℝ), x p.1 * x p.2 ∂P₀) - (∫ x, x ∂P₀) p.1 * (∫ x, x ∂P₀) p.2 := by
    ext ⟨t, s⟩; change cov[ContinuousMap.evalCLM ℝ t, ContinuousMap.evalCLM ℝ s; P₀] = _
    rw [covariance_eq_sub (IsGaussian.memLp_dual P₀ _ 2 (by simp))
        (IsGaussian.memLp_dual P₀ _ 2 (by simp)), IsGaussian.integral_dual,
      IsGaussian.integral_dual]; rfl
  rw [heq]
  exact (continuous_of_dominated (F := fun (p : T × T) (x : C(T, ℝ)) ↦ x p.1 * x p.2)
    (bound := fun x : C(T, ℝ) ↦ ‖x‖ ^ 2)
    (fun p ↦ ((ContinuousMap.measurable_eval p.1).mul
      (ContinuousMap.measurable_eval p.2)).aestronglyMeasurable)
    (fun p ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul (x.norm_coe_le_norm p.1) (x.norm_coe_le_norm p.2)
        (abs_nonneg _) (norm_nonneg _))
    ((IsGaussian.memLp_two_id (μ := P₀)).integrable_norm_pow two_ne_zero)
    (Eventually.of_forall fun x ↦
      (x.continuous.comp continuous_fst).mul (x.continuous.comp continuous_snd))).sub
    (((∫ x, x ∂P₀).continuous.comp continuous_fst).mul
      ((∫ x, x ∂P₀).continuous.comp continuous_snd))

section ProcessRealization

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : T → Ω → ℝ}

/-- Almost-sure uniform agreement of `continuousExtensionMap (X · ω)` with continuous paths `X`. -/
theorem ae_continuousExtensionMap_eq (hcont : ∀ᵐ ω ∂P, Continuous (X · ω)) :
    ∀ᵐ ω ∂P, ∀ t : T, continuousExtensionMap (X · ω) t = X t ω :=
  hcont.mono fun _ hω t ↦ continuousExtensionMap_of_continuous hω t

/-- **Banach-space Gaussianity on `C(T, ℝ)`** for an a.s.-continuous Gaussian process on `T`. -/
theorem isGaussian_map_continuousExtensionMap (hX_meas : ∀ t, Measurable (X t))
    (hGP : IsGaussianProcess X P) (hcont : ∀ᵐ ω ∂P, Continuous (X · ω)) :
    IsGaussian (P.map (fun ω ↦ continuousExtensionMap (X · ω))) := by
  have := hGP.isProbabilityMeasure
  have hY_meas : Measurable (fun ω ↦ continuousExtensionMap (X · ω)) :=
    measurable_continuousExtensionMap.comp (measurable_pi_iff.mpr hX_meas)
  refine isGaussian_of_isGaussian_map fun L ↦ ?_
  rw [Measure.map_map L.measurable hY_meas]
  refine isGaussian_map_of_tendsto_ae (Z_seq := fun m ω ↦
      ∑ s ∈ coverFinset m, L (partitionTent m s) • X s ω)
    (fun m ↦ (hGP.smul fun s ↦ L (partitionTent m s)).hasGaussianLaw_fun_sum)
    (L.measurable.comp hY_meas) (hcont.mono fun ω hω ↦ ?_)
  let f : C(T, ℝ) := ⟨fun t ↦ X t ω, hω⟩
  have hZω : ∀ m, (∑ s ∈ coverFinset m, L (partitionTent m s) • X s ω) = L (approxMap m f) :=
    fun m ↦ by
      simp only [approxMap, map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simp_rw [Function.comp_apply, show continuousExtensionMap (X · ω) = f from
    continuousExtensionMap_coe f, hZω]
  exact (L.continuous.tendsto f).comp (tendsto_approxMap f)

/-- Mean continuity of an almost-surely continuous Gaussian process on compact `T`. -/
theorem continuous_mean_of_isGaussianProcess (hX_meas : ∀ t, Measurable (X t))
    (hGP : IsGaussianProcess X P) (hcont : ∀ᵐ ω ∂P, Continuous (X · ω)) :
    Continuous (fun t : T ↦ ∫ ω, X t ω ∂P) := by
  have := secondCountable_continuousMap (T := T)
  let Y : Ω → C(T, ℝ) := fun ω ↦ continuousExtensionMap (X · ω)
  have hY_meas : Measurable Y :=
    measurable_continuousExtensionMap.comp (measurable_pi_iff.mpr hX_meas)
  have : IsGaussian (P.map Y) := isGaussian_map_continuousExtensionMap hX_meas hGP hcont
  rw [show (fun t : T ↦ ∫ ω, X t ω ∂P) = fun t : T ↦ (∫ x, x ∂P.map Y) t from funext fun t ↦ by
    rw [integral_congr_ae ((ae_continuousExtensionMap_eq hcont).mono fun _ hω ↦ (hω t).symm),
      ← integral_map hY_meas.aemeasurable (ContinuousMap.measurable_eval t).aestronglyMeasurable]
    exact IsGaussian.integral_dual (μ := P.map Y) (ContinuousMap.evalCLM ℝ t)]
  exact (∫ x, x ∂P.map Y).continuous

/-- Joint covariance continuity of an almost-surely continuous Gaussian process on compact `T`. -/
theorem continuous_cov_of_isGaussianProcess (hX_meas : ∀ t, Measurable (X t))
    (hGP : IsGaussianProcess X P) (hcont : ∀ᵐ ω ∂P, Continuous (X · ω)) :
    Continuous (Function.uncurry fun t s : T ↦ cov[X t, X s; P]) := by
  let Y : Ω → C(T, ℝ) := fun ω ↦ continuousExtensionMap (X · ω)
  have hY_meas : Measurable Y :=
    measurable_continuousExtensionMap.comp (measurable_pi_iff.mpr hX_meas)
  have : IsGaussian (P.map Y) := isGaussian_map_continuousExtensionMap hX_meas hGP hcont
  have hae := ae_continuousExtensionMap_eq hcont
  rw [show (Function.uncurry fun t s : T ↦ cov[X t, X s; P]) = Function.uncurry fun t s : T ↦
      cov[fun x : C(T, ℝ) ↦ x t, fun x : C(T, ℝ) ↦ x s; P.map Y] from by
    ext ⟨t, s⟩
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair,
      covariance_map_fun (ContinuousMap.measurable_eval t).aestronglyMeasurable
        (ContinuousMap.measurable_eval s).aestronglyMeasurable hY_meas.aemeasurable]
    have ht : X t =ᵐ[P] fun ω ↦ Y ω t := hae.mono fun _ hω ↦ (hω t).symm
    have hs : X s =ᵐ[P] fun ω ↦ Y ω s := hae.mono fun _ hω ↦ (hω s).symm
    simp only [covariance, integral_congr_ae ht, integral_congr_ae hs]
    exact integral_congr_ae ((ht.sub .rfl).mul (hs.sub .rfl))]
  exact continuous_cov_eval_isGaussian (P.map Y)

end ProcessRealization

end ContinuousPathGaussian

/-! ### Loève's linear isometry and infinite-dimensional Cameron–Martin theorem -/

section LoeveCameronMartin

variable {T : Type*} [PseudoMetricSpace T] [CompactSpace T]

/-- Joint continuity of the evaluation covariance kernel `K` of a Gaussian measure on `C(T, ℝ)`. -/
theorem continuous_uncurry_of_cov_isGaussian (P₀ : Measure C(T, ℝ)) [IsGaussian P₀]
    {K : Matrix T T ℝ}
    (hcov : ∀ t s, cov[fun x : C(T, ℝ) ↦ x t, fun x : C(T, ℝ) ↦ x s; P₀] = K t s) :
    Continuous (Function.uncurry K) := by
  rw [show Function.uncurry K = Function.uncurry fun t s : T ↦
    cov[fun x : C(T, ℝ) ↦ x t, fun x : C(T, ℝ) ↦ x s; P₀] from funext fun ⟨t, s⟩ ↦ (hcov t s).symm]
  exact continuous_cov_eval_isGaussian P₀

private noncomputable def dualToL2 (P₀ : Measure C(T, ℝ)) [IsGaussian P₀] :
    StrongDual ℝ C(T, ℝ) →ₗ[ℝ] Lp ℝ 2 P₀ where
  toFun L := (IsGaussian.memLp_dual P₀ L 2 (by simp)).toLp L
  map_add' _ _ := MemLp.toLp_add _ _
  map_smul' c L := by simpa using MemLp.toLp_const_smul c (IsGaussian.memLp_dual P₀ L 2 (by simp))

private lemma dualToL2_coeFn (P₀ : Measure C(T, ℝ)) [IsGaussian P₀]
    (L : StrongDual ℝ C(T, ℝ)) : (dualToL2 P₀ L : C(T, ℝ) → ℝ) =ᵐ[P₀] L :=
  MemLp.coeFn_toLp (IsGaussian.memLp_dual P₀ L 2 (by simp))

private lemma inner_dualToL2_eq_cov (P₀ : Measure C(T, ℝ)) [IsGaussian P₀]
    (hmean : ∫ x, x ∂P₀ = 0) (L₁ L₂ : StrongDual ℝ C(T, ℝ)) :
    ⟪dualToL2 P₀ L₁, dualToL2 P₀ L₂⟫_ℝ = cov[L₁, L₂; P₀] := by
  have := secondCountable_continuousMap (T := T)
  rw [L2.inner_def, covariance_eq_sub (IsGaussian.memLp_dual P₀ L₁ 2 (by simp))
    (IsGaussian.memLp_dual P₀ L₂ 2 (by simp)), IsGaussian.integral_dual L₁,
    IsGaussian.integral_dual L₂, hmean, map_zero, map_zero, mul_zero, sub_zero]
  refine integral_congr_ae ?_
  filter_upwards [dualToL2_coeFn P₀ L₁, dualToL2_coeFn P₀ L₂] with x hx1 hx2
  rw [Pi.mul_apply, RCLike.inner_apply, conj_trivial, hx1, hx2, mul_comm]

omit [CompactSpace T] in
private lemma isClosed_hasLaw_gaussianReal_zero (P₀ : Measure C(T, ℝ)) [IsProbabilityMeasure P₀] :
    IsClosed {U : Lp ℝ 2 P₀ | HasLaw U (gaussianReal 0 (‖U‖ ^ 2).toNNReal) P₀} := by
  refine IsSeqClosed.isClosed fun U_seq U hU_law htend ↦ ?_
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp htend).exists_seq_tendsto_ae
  refine ⟨(Lp.aestronglyMeasurable U).aemeasurable, Measure.ext_of_charFun (funext fun ξ ↦ ?_)⟩
  have hcf1 := tendsto_charFun_of_tendsto_ae
    (fun i ↦ (Lp.aestronglyMeasurable (U_seq (ns i))).aemeasurable)
    (Lp.aestronglyMeasurable U).aemeasurable hae ξ
  have heq : ∀ i, charFun (P₀.map (U_seq (ns i))) ξ =
      cexp (-(((‖U_seq (ns i)‖ ^ 2 : ℝ) : ℂ) * ξ ^ 2 / 2)) := fun i ↦ by
    rw [(hU_law (ns i)).map_eq, charFun_gaussianReal, Real.coe_toNNReal _ (sq_nonneg _)]
    simp [sub_eq_add_neg]
  have hgoal : charFun (gaussianReal 0 (‖U‖ ^ 2).toNNReal) ξ =
      cexp (-(((‖U‖ ^ 2 : ℝ) : ℂ) * ξ ^ 2 / 2)) := by
    rw [charFun_gaussianReal, Real.coe_toNNReal _ (sq_nonneg _)]; simp [sub_eq_add_neg]
  have hnorm_sq : Tendsto (fun i ↦ ((‖U_seq (ns i)‖ ^ 2 : ℝ) : ℂ))
      atTop (𝓝 ((‖U‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (((continuous_norm.tendsto U).comp (htend.comp hns.tendsto_atTop)).pow 2)
  simp_rw [heq, hgoal] at hcf1 ⊢
  exact tendsto_nhds_unique hcf1 (Complex.continuous_exp.continuousAt.tendsto.comp
    (((hnorm_sq.mul tendsto_const_nhds).div_const 2).neg))

private noncomputable def gaussianSpace (P₀ : Measure C(T, ℝ)) [IsGaussian P₀] :
    Submodule ℝ (Lp ℝ 2 P₀) := (LinearMap.range (dualToL2 P₀)).topologicalClosure

private lemma hasLaw_of_mem_gaussianSpace (P₀ : Measure C(T, ℝ)) [IsGaussian P₀]
    (hmean : ∫ x, x ∂P₀ = 0) {U : Lp ℝ 2 P₀} (hU : U ∈ gaussianSpace P₀) :
    HasLaw U (gaussianReal 0 (‖U‖ ^ 2).toNNReal) P₀ := by
  refine closure_minimal ?_ (isClosed_hasLaw_gaussianReal_zero P₀) hU
  rintro _ ⟨L, rfl⟩; refine ⟨(Lp.aestronglyMeasurable _).aemeasurable, ?_⟩
  have := secondCountable_continuousMap (T := T)
  rw [Measure.map_congr (dualToL2_coeFn P₀ L), IsGaussian.map_eq_gaussianReal L,
    IsGaussian.integral_dual L, hmean, map_zero, ← covariance_self L.measurable.aemeasurable,
    ← inner_dualToL2_eq_cov P₀ hmean L L, real_inner_self_eq_norm_sq]

private lemma integral_gaussianSpace_eq_zero (P₀ : Measure C(T, ℝ)) [IsGaussian P₀]
    (hmean : ∫ x, x ∂P₀ = 0) {U : Lp ℝ 2 P₀} (hU : U ∈ gaussianSpace P₀) :
    ∫ x, U x ∂P₀ = 0 := by
  have hlaw := hasLaw_of_mem_gaussianSpace P₀ hmean hU
  rw [show (fun x : C(T, ℝ) ↦ U x) = fun x ↦ id (U x) from rfl,
    ← integral_map hlaw.aemeasurable aestronglyMeasurable_id, hlaw.map_eq]
  simp [id_eq]

section KernelGaussian

variable {K : Matrix T T ℝ} (hK : K.PosSemidef) (P₀ : Measure C(T, ℝ)) [IsGaussian P₀]
  (hmean : ∫ x, x ∂P₀ = 0)
  (hcov : ∀ t s, cov[fun x : C(T, ℝ) ↦ x t, fun x : C(T, ℝ) ↦ x s; P₀] = K t s)

/-- **Loève's linear isometry** embedding `hK.KolmogorovSpace` isometrically into `Lp ℝ 2 P₀`. -/
noncomputable def loeveIsometry : hK.KolmogorovSpace →ₗᵢ[ℝ] Lp ℝ 2 P₀ :=
  hK.kolmogorovIsometry (fun t ↦ dualToL2 P₀ (ContinuousMap.evalCLM ℝ t)) fun t s ↦
    (inner_dualToL2_eq_cov P₀ hmean (ContinuousMap.evalCLM ℝ t)
      (ContinuousMap.evalCLM ℝ s)).trans (hcov t s)

private lemma loeveIsometry_kolmogorovFeature (t : T) :
    loeveIsometry hK P₀ hmean hcov (hK.kolmogorovFeature t) =
      dualToL2 P₀ (ContinuousMap.evalCLM ℝ t) := hK.kolmogorovIsometry_apply _ _ t

/-- On `hK.kolmogorovFeature t`, `loeveIsometry` agrees `P₀`-a.e. with evaluation `x ↦ x t`. -/
theorem loeveIsometry_kolmogorovFeature_ae (t : T) :
    (loeveIsometry hK P₀ hmean hcov (hK.kolmogorovFeature t) : C(T, ℝ) → ℝ) =ᵐ[P₀]
      fun x ↦ x t := by
  rw [loeveIsometry_kolmogorovFeature]; exact dualToL2_coeFn P₀ (ContinuousMap.evalCLM ℝ t)

/-- On `∑ j, b j • hK.kolmogorovFeature (τ j)`, `loeveIsometry` agrees `P₀`-a.e. with
`x ↦ ∑ j, b j * x (τ j)`. -/
theorem loeveIsometry_sum_ae {ι : Type*} [Fintype ι] (b : ι → ℝ) (τ : ι → T) :
    (loeveIsometry hK P₀ hmean hcov (∑ j, b j • hK.kolmogorovFeature (τ j)) :
      C(T, ℝ) → ℝ) =ᵐ[P₀] fun x ↦ ∑ j, b j * x (τ j) := by
  let L : StrongDual ℝ C(T, ℝ) := ∑ j, b j • ContinuousMap.evalCLM ℝ (τ j)
  rw [show loeveIsometry hK P₀ hmean hcov (∑ j, b j • hK.kolmogorovFeature (τ j)) =
    dualToL2 P₀ L by simp [L, map_sum, map_smul, loeveIsometry_kolmogorovFeature]]
  exact (dualToL2_coeFn P₀ L).mono fun x hx ↦ by
    simp only [hx, L, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousMap.evalCLM_apply, smul_eq_mul]

private lemma loeveIsometry_mem_gaussianSpace (μ : hK.KolmogorovSpace) :
    loeveIsometry hK P₀ hmean hcov μ ∈ gaussianSpace P₀ := by
  let M : Submodule ℝ hK.KolmogorovSpace :=
    (gaussianSpace P₀).comap (loeveIsometry hK P₀ hmean hcov).toLinearMap
  have hspan : Submodule.span ℝ (Set.range hK.kolmogorovFeature) ≤ M := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨t, rfl⟩
    change loeveIsometry hK P₀ hmean hcov (hK.kolmogorovFeature t) ∈ gaussianSpace P₀
    rw [loeveIsometry_kolmogorovFeature]; exact subset_closure ⟨ContinuousMap.evalCLM ℝ t, rfl⟩
  have htop : (⊤ : Submodule ℝ hK.KolmogorovSpace) ≤ M := hK.kolmogorovFeature_dense ▸
    closure_minimal (s := (Submodule.span ℝ (Set.range hK.kolmogorovFeature) :
      Set hK.KolmogorovSpace)) (t := (M : Set hK.KolmogorovSpace)) hspan
      ((Submodule.isClosed_topologicalClosure _).preimage
        (loeveIsometry hK P₀ hmean hcov).continuous)
  exact htop Submodule.mem_top

/-- Every `μ : hK.KolmogorovSpace` has centered Gaussian law `N(0, ‖μ‖ ^ 2)` under `P₀`. -/
theorem hasLaw_loeveIsometry (μ : hK.KolmogorovSpace) :
    HasLaw (loeveIsometry hK P₀ hmean hcov μ) (gaussianReal 0 (‖μ‖ ^ 2).toNNReal) P₀ := by
  have h := hasLaw_of_mem_gaussianSpace P₀ hmean
    (loeveIsometry_mem_gaussianSpace hK P₀ hmean hcov μ)
  rwa [(loeveIsometry hK P₀ hmean hcov).norm_map μ] at h

private lemma inner_dualToL2_loeveIsometry (L : StrongDual ℝ C(T, ℝ)) (μ : hK.KolmogorovSpace) :
    ⟪dualToL2 P₀ L, loeveIsometry hK P₀ hmean hcov μ⟫_ℝ =
      L (kolmogorovToContinuousMap hK (continuous_uncurry_of_cov_isGaussian P₀ hcov) μ) := by
  have := secondCountable_continuousMap (T := T)
  let μ_C := kolmogorovToContinuousMap hK (continuous_uncurry_of_cov_isGaussian P₀ hcov) μ
  let V := loeveIsometry hK P₀ hmean hcov μ
  let L_seq : ℕ → StrongDual ℝ C(T, ℝ) := fun m ↦
    ∑ s ∈ coverFinset m, L (partitionTent m s) • ContinuousMap.evalCLM ℝ s
  have hL_seq : ∀ (m : ℕ) (f : C(T, ℝ)), L_seq m f = L (approxMap m f) := fun m f ↦ by
    simp only [L_seq, approxMap, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousMap.evalCLM_apply, smul_eq_mul, map_sum, map_smul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hinner_m : ∀ m, ⟪dualToL2 P₀ (L_seq m), V⟫_ℝ = L (approxMap m μ_C) := fun m ↦ by
    simp only [L_seq, map_sum, map_smul, sum_inner, real_inner_smul_left]
    have heval : ∀ s : T, ⟪dualToL2 P₀ (ContinuousMap.evalCLM ℝ s), V⟫_ℝ = μ_C s := fun s ↦ by
      rw [← loeveIsometry_kolmogorovFeature hK P₀ hmean hcov s,
        (loeveIsometry hK P₀ hmean hcov).inner_map_map]; rfl
    simp_rw [heval]; rw [← hL_seq m μ_C]; simp [L_seq]
  have hsq_tend : Tendsto (fun m ↦ ‖dualToL2 P₀ (L_seq m) - dualToL2 P₀ L‖ ^ 2) atTop (𝓝 0) := by
    have heq : ∀ m, ‖dualToL2 P₀ (L_seq m) - dualToL2 P₀ L‖ ^ 2 =
        ∫ x : C(T, ℝ), (L (approxMap m x) - L x) ^ 2 ∂P₀ := fun m ↦ by
      rw [← map_sub, ← real_inner_self_eq_norm_sq, inner_dualToL2_eq_cov P₀ hmean,
        covariance_eq_sub (IsGaussian.memLp_dual P₀ (L_seq m - L) 2 (by simp))
          (IsGaussian.memLp_dual P₀ (L_seq m - L) 2 (by simp)),
        IsGaussian.integral_dual (L_seq m - L), hmean, map_zero, mul_zero, sub_zero]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [hL_seq, sq])
    simp_rw [heq]; rw [show (0 : ℝ) = ∫ _ : C(T, ℝ), (0 : ℝ) ∂P₀ by simp]
    exact tendsto_integral_of_dominated_convergence (fun x : C(T, ℝ) ↦ (2 * ‖L‖) ^ 2 * ‖x‖ ^ 2)
      (fun m ↦ (Continuous.aestronglyMeasurable
        (f := fun x : C(T, ℝ) ↦ (L_seq m x - L x) ^ 2) (by fun_prop)).congr
        (Eventually.of_forall fun x ↦ by simp [hL_seq]))
      (((IsGaussian.memLp_two_id (μ := P₀)).integrable_norm_pow two_ne_zero).const_mul _)
      (fun m ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← map_sub]
        have h1 : |L (approxMap m x - x)| ≤ 2 * ‖L‖ * ‖x‖ :=
          (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
            ((norm_sub_le _ _).trans (add_le_add (norm_approxMap_le m x) le_rfl))
            (norm_nonneg L)).trans_eq (by ring))
        simpa [sq_abs, mul_pow, mul_assoc] using pow_le_pow_left₀ (abs_nonneg _) h1 2)
      (Eventually.of_forall fun x ↦ by
        have hsub : Tendsto (fun m ↦ L (approxMap m x) - L x) atTop (𝓝 (L x - L x)) :=
          ((L.continuous.tendsto x).comp (tendsto_approxMap x)).sub tendsto_const_nhds
        rw [sub_self] at hsub; simpa using hsub.pow 2)
  have htend_l2 : Tendsto (fun m ↦ dualToL2 P₀ (L_seq m)) atTop (𝓝 (dualToL2 P₀ L)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_tend.sqrt
  exact tendsto_nhds_unique ((((Continuous.inner (𝕜 := ℝ) continuous_id
    (continuous_const (y := V))).tendsto (dualToL2 P₀ L)).comp htend_l2).congr hinner_m)
    ((L.continuous.tendsto μ_C).comp (tendsto_approxMap μ_C))

/-- **Infinite-dimensional Cameron–Martin Radon–Nikodym theorem on `C(T, ℝ)`.** -/
theorem map_add_eq_withDensity_loeveIsometry (μ : hK.KolmogorovSpace) :
    P₀.map (fun x ↦ x +
      kolmogorovToContinuousMap hK (continuous_uncurry_of_cov_isGaussian P₀ hcov) μ) =
      P₀.withDensity (fun x ↦
        ENNReal.ofReal (Real.exp (loeveIsometry hK P₀ hmean hcov μ x - ‖μ‖ ^ 2 / 2))) := by
  have := secondCountable_continuousMap (T := T)
  let μ_C := kolmogorovToContinuousMap hK (continuous_uncurry_of_cov_isGaussian P₀ hcov) μ
  let V := loeveIsometry hK P₀ hmean hcov μ
  let ρ : C(T, ℝ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (V x - ‖μ‖ ^ 2 / 2))
  have hV_law : HasLaw V (gaussianReal 0 (‖μ‖ ^ 2).toNNReal) P₀ :=
    hasLaw_loeveIsometry hK P₀ hmean hcov μ
  have hρ_aem : AEMeasurable ρ P₀ :=
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_id.sub_const _))).comp_aemeasurable hV_law.aemeasurable
  have hexp_int : Integrable (fun x ↦ Real.exp (V x - ‖μ‖ ^ 2 / 2)) P₀ := by
    have h1 : Integrable ((fun u : ℝ ↦ Real.exp (1 * u)) ∘ V) P₀ :=
      (integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
        hV_law.aemeasurable).mp (hV_law.map_eq.symm ▸ integrable_exp_mul_gaussianReal 1)
    exact (h1.mul_const (Real.exp (-(‖μ‖ ^ 2 / 2)))).congr
      (Eventually.of_forall fun _ ↦ by simp [Function.comp_apply, sub_eq_add_neg, Real.exp_add])
  have : IsFiniteMeasure (P₀.withDensity ρ) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hexp_int
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top⟩
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  have hvarL : Var[L; P₀] = ‖dualToL2 P₀ L‖ ^ 2 := by
    rw [← covariance_self L.measurable.aemeasurable, ← inner_dualToL2_eq_cov P₀ hmean L L,
      real_inner_self_eq_norm_sq]
  rw [charFunDual_map_add_const, IsGaussian.charFunDual_eq_of_integral_eq_zero hmean L,
    ← Complex.exp_add, hvarL, charFunDual_apply,
    integral_withDensity_eq_integral_toReal_smul₀ hρ_aem
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp [ρ, ENNReal.toReal_ofReal (Real.exp_pos _).le] :
      (fun x ↦ (ρ x).toReal • cexp (L x * I)) =ᵐ[P₀]
        fun x ↦ Real.exp (V x - ‖μ‖ ^ 2 / 2) • cexp (L x * I))]
  have hV_norm : ‖V‖ = ‖μ‖ := (loeveIsometry hK P₀ hmean hcov).norm_map μ
  let U := dualToL2 P₀ L
  let c : ℝ := ⟪U, V⟫_ℝ / ‖V‖ ^ 2
  let W : Lp ℝ 2 P₀ := U - c • V
  have hW_mem : W ∈ gaussianSpace P₀ :=
    (gaussianSpace P₀).sub_mem (subset_closure ⟨L, rfl⟩)
      ((gaussianSpace P₀).smul_mem c (loeveIsometry_mem_gaussianSpace hK P₀ hmean hcov μ))
  have hW_law : HasLaw W (gaussianReal 0 (‖W‖ ^ 2).toNNReal) P₀ :=
    hasLaw_of_mem_gaussianSpace P₀ hmean hW_mem
  have hWV_orth : ⟪W, V⟫_ℝ = 0 := by
    by_cases hμ0 : μ = 0
    · simp [V, hμ0]
    · simp [W, c, inner_sub_left, real_inner_smul_left,
        div_mul_cancel₀ _ (pow_ne_zero 2 (hV_norm.symm ▸ norm_ne_zero_iff.mpr hμ0))]
  have hU_norm : ‖dualToL2 P₀ L‖ ^ 2 = ‖W‖ ^ 2 + c ^ 2 * ‖μ‖ ^ 2 := by
    rw [show dualToL2 P₀ L = W + c • V by simp [W, U], norm_add_sq_real, inner_smul_right,
      hWV_orth, mul_zero, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hV_norm]
  have hc_mu : c * ‖μ‖ ^ 2 = L μ_C := by
    by_cases hμ0 : μ = 0
    · simp [μ_C, hμ0]
    · simp only [c, U, hV_norm, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hμ0))]
      exact inner_dualToL2_loeveIsometry hK P₀ hmean hcov L μ
  have hWV_gauss : HasGaussianLaw (fun x ↦ (W x, V x)) P₀ := by
    have hae_pair := hW_law.aemeasurable.prodMk hV_law.aemeasurable
    refine ⟨hae_pair, isGaussian_of_isGaussian_map fun L' ↦ ?_⟩
    rw [L'.measurable.aemeasurable.map_map_of_aemeasurable hae_pair]
    let a : ℝ := L' (1, 0); let b : ℝ := L' (0, 1)
    have hZ_law := hasLaw_of_mem_gaussianSpace P₀ hmean
      ((gaussianSpace P₀).add_mem ((gaussianSpace P₀).smul_mem a hW_mem)
        ((gaussianSpace P₀).smul_mem b (loeveIsometry_mem_gaussianSpace hK P₀ hmean hcov μ)))
    have hae_Z : (L' ∘ fun x ↦ (W x, V x)) =ᵐ[P₀] (a • W + b • V : Lp ℝ 2 P₀) := by
      filter_upwards [Lp.coeFn_add (a • W) (b • V), Lp.coeFn_smul a W,
        Lp.coeFn_smul b V] with x hx_add hxW hxV
      have hdecomp : (W x, V x) = W x • ((1 : ℝ), (0 : ℝ)) + V x • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      dsimp only [Function.comp_apply]
      rw [hx_add, Pi.add_apply, hxW, hxV, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [a, b]; ring
    rw [Measure.map_congr hae_Z, hZ_law.map_eq]; infer_instance
  have hindep : W ⟂ᵢ[P₀] V := hWV_gauss.indepFun_of_covariance_eq_zero (by
    rw [covariance_eq_sub (Lp.memLp W) (Lp.memLp V), integral_gaussianSpace_eq_zero P₀ hmean hW_mem,
      integral_gaussianSpace_eq_zero P₀ hmean (loeveIsometry_mem_gaussianSpace hK P₀ hmean hcov μ),
      mul_zero, sub_zero]
    exact (integral_congr_ae (Eventually.of_forall fun x ↦ by
      rw [Pi.mul_apply, RCLike.inner_apply, conj_trivial, mul_comm])).symm.trans
        ((L2.inner_def W V).symm.trans hWV_orth))
  have hint_ae : (fun x ↦ Real.exp (V x - ‖μ‖ ^ 2 / 2) • cexp (L x * I)) =ᵐ[P₀]
      fun x ↦ cexp (W x * I) * (cexp ((1 + c * I) * V x) * cexp (-((‖μ‖ ^ 2 : ℂ) / 2))) := by
    have hUW : dualToL2 P₀ L = W + c • V := by simp [W, U]
    filter_upwards [(dualToL2_coeFn P₀ L).symm, hUW ▸ Lp.coeFn_add W (c • V),
      Lp.coeFn_smul c V] with x hxL hx_add hx_smul
    rw [Complex.real_smul, Complex.ofReal_exp, show L x = W x + c * V x by
      simp [hxL, hx_add, hx_smul], ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [integral_congr_ae hint_ae, hindep.integral_fun_comp_mul_comp (f := fun u : ℝ ↦ cexp (u * I))
    (g := fun v : ℝ ↦ cexp ((1 + c * I) * v) * cexp (-((‖μ‖ ^ 2 : ℂ) / 2)))
    hW_law.aemeasurable hV_law.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))
    (Continuous.aestronglyMeasurable (by fun_prop)), integral_mul_const]
  have hI_W : ∫ x, cexp (W x * I) ∂P₀ = cexp (-((‖W‖ ^ 2 : ℂ) / 2)) := by
    rw [show ∫ x, cexp (W x * I) ∂P₀ = charFun (P₀.map W) 1 by
      rw [charFun_apply_real, integral_map hW_law.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]; simp,
      hW_law.map_eq, charFun_gaussianReal, Real.coe_toNNReal _ (sq_nonneg _)]
    simp [sub_eq_add_neg]
  have hI_V : ∫ x, cexp ((1 + c * I) * V x) ∂P₀ = cexp ((‖μ‖ ^ 2 : ℂ) * (1 + c * I) ^ 2 / 2) := by
    have h1 := complexMGF_gaussianReal hV_law (1 + c * I)
    rw [Real.coe_toNNReal _ (sq_nonneg _)] at h1; simpa [complexMGF] using h1
  rw [hI_W, hI_V, ← Complex.exp_add, ← Complex.exp_add]; congr 1
  rw [hU_norm, ← hc_mu]; push_cast
  rw [show (1 + (c : ℂ) * I) ^ 2 = 1 + 2 * (c : ℂ) * I + (c : ℂ) ^ 2 * I ^ 2 by ring, I_sq]; ring

include hmean in
/-- **Finite-section Cameron–Martin formula** for `μ = ∑ j, b j • hK.kolmogorovFeature (τ j)`. -/
theorem map_add_sum_kolmogorovFeature_eq_withDensity {ι : Type*} [Fintype ι]
    (b : ι → ℝ) (τ : ι → T) :
    P₀.map (fun x ↦ x + kolmogorovToContinuousMap hK
      (continuous_uncurry_of_cov_isGaussian P₀ hcov)
      (∑ j, b j • hK.kolmogorovFeature (τ j))) =
      P₀.withDensity (fun x ↦ ENNReal.ofReal (Real.exp
        ((∑ j, b j * x (τ j)) - (∑ j, ∑ k, b j * b k * K (τ j) (τ k)) / 2))) := by
  let μ := ∑ j, b j • hK.kolmogorovFeature (τ j)
  rw [map_add_eq_withDensity_loeveIsometry hK P₀ hmean hcov μ]
  have hnorm_sq : ‖μ‖ ^ 2 = ∑ j, ∑ k, b j * b k * K (τ j) (τ k) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [μ, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      hK.inner_kolmogorovFeature]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hsymm : K (τ k) (τ j) = K (τ j) (τ k) := by simpa using hK.isHermitian.apply (τ j) (τ k)
    rw [hsymm]; ring
  exact withDensity_congr_ae
    ((loeveIsometry_sum_ae hK P₀ hmean hcov b τ).mono fun _ hx ↦ by
      dsimp only [μ] at hnorm_sq ⊢; rw [hx, hnorm_sq])

include hmean in
/-- Translation of `P₀` by `kolmogorovToContinuousMap hK _ μ` is absolutely continuous relative to
`P₀`. -/
theorem absolutelyContinuous_map_add_kolmogorovToContinuousMap (μ : hK.KolmogorovSpace) :
    P₀.map (fun x ↦ x +
      kolmogorovToContinuousMap hK (continuous_uncurry_of_cov_isGaussian P₀ hcov) μ) ≪ P₀ := by
  rw [map_add_eq_withDensity_loeveIsometry hK P₀ hmean hcov μ]
  exact withDensity_absolutelyContinuous P₀ _

include hmean in
/-- Any centered Gaussian measure `P₀` on `C(T, ℝ)` is absolutely continuous with respect to its
translation by `kolmogorovToContinuousMap hK _ μ`. -/
theorem absolutelyContinuous_of_map_add_kolmogorovToContinuousMap (μ : hK.KolmogorovSpace) :
    P₀ ≪ P₀.map (fun x ↦ x +
      kolmogorovToContinuousMap hK (continuous_uncurry_of_cov_isGaussian P₀ hcov) μ) := by
  rw [map_add_eq_withDensity_loeveIsometry hK P₀ hmean hcov μ]
  exact withDensity_absolutelyContinuous'
    ((ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_id.sub_const _))).comp_aemeasurable
      (hasLaw_loeveIsometry hK P₀ hmean hcov μ).aemeasurable)
    (Eventually.of_forall fun _ ↦ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')

include hmean in
/-- **Cameron–Martin Kullback–Leibler divergence identity.** -/
theorem klDiv_map_add_eq_half_norm_sq (μ : hK.KolmogorovSpace) :
    InformationTheory.klDiv
      (P₀.map (fun x ↦ x +
        kolmogorovToContinuousMap hK (continuous_uncurry_of_cov_isGaussian P₀ hcov) μ)) P₀ =
      ENNReal.ofReal (‖μ‖ ^ 2 / 2) := by
  let μ_C := kolmogorovToContinuousMap hK (continuous_uncurry_of_cov_isGaussian P₀ hcov) μ
  let P_μ := P₀.map (fun x ↦ x + μ_C)
  have : IsGaussian P_μ := by dsimp [P_μ]; infer_instance
  let V := loeveIsometry hK P₀ hmean hcov μ
  let v : ℝ≥0 := (‖μ‖ ^ 2).toNNReal
  have hv_coe : (v : ℝ) = ‖μ‖ ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  have hV_law : HasLaw V (gaussianReal 0 v) P₀ := hasLaw_loeveIsometry hK P₀ hmean hcov μ
  let ρ : C(T, ℝ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (V x - (v : ℝ) / 2))
  have hρ_aem : AEMeasurable ρ P₀ :=
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_id.sub_const _))).comp_aemeasurable hV_law.aemeasurable
  have hP_eq : P_μ = P₀.withDensity ρ := by
    simpa [P_μ, μ_C, ρ, V, hv_coe] using map_add_eq_withDensity_loeveIsometry hK P₀ hmean hcov μ
  change InformationTheory.klDiv P_μ P₀ = ENNReal.ofReal (‖μ‖ ^ 2 / 2)
  rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac
    (hP_eq ▸ withDensity_absolutelyContinuous P₀ ρ)]
  have hrn : ∀ᵐ x ∂P₀, ENNReal.ofReal (InformationTheory.klFun (P_μ.rnDeriv P₀ x).toReal) =
      ENNReal.ofReal (InformationTheory.klFun (Real.exp (V x - (v : ℝ) / 2))) := by
    rw [hP_eq]; filter_upwards [P₀.rnDeriv_withDensity₀ hρ_aem] with x hx
    rw [hx]; simp [ρ, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  let g : ℝ → ℝ := fun u ↦ InformationTheory.klFun (Real.exp (u - (v : ℝ) / 2))
  have hg_meas : Measurable (fun u ↦ ENNReal.ofReal (g u)) := by dsimp [g]; fun_prop
  rw [lintegral_congr_ae hrn, ← lintegral_map' hg_meas.aemeasurable hV_law.aemeasurable,
    hV_law.map_eq]
  have h1_mem : (1 : ℝ) ∈ interior (integrableExpSet (fun u : ℝ ↦ u) (gaussianReal 0 v)) := by simp
  have hu_int : Integrable (fun u : ℝ ↦ u * Real.exp u) (gaussianReal 0 v) := by
    simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet h1_mem 1
  have hexp_int : Integrable (fun u : ℝ ↦ Real.exp u) (gaussianReal 0 v) := by
    simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := v) 1
  let c₀ : ℝ := Real.exp (-((v : ℝ) / 2))
  have hlin_int : Integrable
      (fun u ↦ c₀ * (u * Real.exp u) - c₀ * ((v : ℝ) / 2 + 1) * Real.exp u) (gaussianReal 0 v) :=
    (hu_int.const_mul c₀).sub (hexp_int.const_mul _)
  have hg_eq : ∀ u, g u =
      (c₀ * (u * Real.exp u) - c₀ * ((v : ℝ) / 2 + 1) * Real.exp u) + 1 := fun u ↦ by
    have hexp_sub : Real.exp (u - (v : ℝ) / 2) = c₀ * Real.exp u := by
      simp [c₀, sub_eq_add_neg, Real.exp_add, mul_comm]
    dsimp only [g, InformationTheory.klFun]; rw [Real.log_exp, hexp_sub]; ring
  have hg_int : Integrable g (gaussianReal 0 v) :=
    (hlin_int.fun_add (integrable_const 1)).congr (Eventually.of_forall fun u ↦ (hg_eq u).symm)
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int
    (Eventually.of_forall fun _ ↦ InformationTheory.klFun_nonneg (Real.exp_pos _).le)]
  congr 1
  have hexp_val : ∫ u, Real.exp u ∂gaussianReal 0 v = Real.exp ((v : ℝ) / 2) := by
    simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) 1
  have hu_val : ∫ u, u * Real.exp u ∂gaussianReal 0 v = (v : ℝ) * Real.exp ((v : ℝ) / 2) := by
    have hd := (deriv_mgf h1_mem).symm
    simp only [one_mul, mgf_fun_id_gaussianReal, zero_mul, zero_add] at hd
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp ((v : ℝ) * t ^ 2 / 2))
        ((v : ℝ) * Real.exp ((v : ℝ) / 2)) 1 := by
      convert (((hasDerivAt_pow 2 (1 : ℝ)).const_mul (v : ℝ)).div_const 2).exp using 1
      norm_num; ring
    exact hd.trans hd2.deriv
  simp_rw [hg_eq]
  rw [integral_add hlin_int (integrable_const 1),
    integral_sub (hu_int.const_mul c₀) (hexp_int.const_mul _),
    integral_const_mul, integral_const_mul, hu_val, hexp_val, integral_const, probReal_univ,
    one_smul, ← hv_coe]
  have hc₀ : c₀ * Real.exp ((v : ℝ) / 2) = 1 := by simp [c₀, ← Real.exp_add]
  linear_combination ((v : ℝ) - ((v : ℝ) / 2 + 1)) * hc₀

end KernelGaussian

end LoeveCameronMartin

/-! ### Nontrivial witness and reproducing-kernel sharpness on `unitInterval` -/

section UnitIntervalWitness

/-- Centered Gaussian witness on `C(unitInterval, ℝ)` with positive finite relative entropy on a
reproducing-kernel shift and non-absolute continuity outside the reproducing-kernel space. -/
theorem exists_gaussian_unitInterval_klDiv_pos_and_not_absolutelyContinuous :
    ∃ (P₀ : Measure C(unitInterval, ℝ)) (K : Matrix unitInterval unitInterval ℝ)
      (hK : K.PosSemidef) (hK_cont : Continuous (Function.uncurry K))
      (μ : hK.KolmogorovSpace) (f : C(unitInterval, ℝ)),
      IsGaussian P₀ ∧ ∫ x, x ∂P₀ = 0 ∧
      (∀ t s, cov[fun x : C(unitInterval, ℝ) ↦ x t, fun x : C(unitInterval, ℝ) ↦ x s; P₀] =
        K t s) ∧ 0 < ‖μ‖ ∧
      InformationTheory.klDiv (P₀.map (fun x ↦ x + kolmogorovToContinuousMap hK hK_cont μ)) P₀ =
        ENNReal.ofReal (‖μ‖ ^ 2 / 2) ∧
      f ∉ Set.range (kolmogorovToContinuousMap hK hK_cont) ∧
      ¬ P₀.map (fun x ↦ x + f) ≪ P₀ := by
  let idMap : C(unitInterval, ℝ) := ⟨fun t : unitInterval ↦ (t : ℝ), continuous_subtype_val⟩
  let Ψ : ℝ →L[ℝ] C(unitInterval, ℝ) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) idMap
  let P₀ : Measure C(unitInterval, ℝ) := (gaussianReal 0 1).map Ψ
  have hP0_gauss : IsGaussian P₀ := by dsimp [P₀]; infer_instance
  let K : Matrix unitInterval unitInterval ℝ := Matrix.of fun t s ↦ (t : ℝ) * (s : ℝ)
  have hK : K.PosSemidef := ⟨Matrix.IsHermitian.ext fun t s ↦ by simp [K, mul_comm], fun w ↦ by
    rw [show w.sum (fun t a ↦ w.sum fun s b ↦ star a * K t s * b) =
        (w.sum fun t a ↦ a * (t : ℝ)) ^ 2 by
      simp only [K, Matrix.of_apply, RCLike.star_def, conj_trivial, sq, Finsupp.sum_mul,
        Finsupp.mul_sum]
      exact Finsupp.sum_congr fun _ _ ↦ Finsupp.sum_congr fun _ _ ↦ by ring]
    exact sq_nonneg _⟩
  have hmean : ∫ x, x ∂P₀ = 0 := by
    rw [show (fun x : C(unitInterval, ℝ) ↦ x) = id from rfl,
      integral_map Ψ.measurable.aemeasurable aestronglyMeasurable_id,
      show (fun z : ℝ ↦ id (Ψ z)) = fun z ↦ Ψ (id z) from rfl,
      ContinuousLinearMap.integral_comp_comm Ψ ((memLp_id_gaussianReal 1).integrable le_rfl)]
    change Ψ (∫ z, z ∂gaussianReal 0 1) = 0; simp
  have hcov : ∀ t s : unitInterval,
      cov[fun x : C(unitInterval, ℝ) ↦ x t, fun x : C(unitInterval, ℝ) ↦ x s; P₀] = K t s := by
    intro t s
    rw [covariance_map_fun (ContinuousMap.measurable_eval t).aestronglyMeasurable
      (ContinuousMap.measurable_eval s).aestronglyMeasurable Ψ.measurable.aemeasurable,
      show (fun z : ℝ ↦ (Ψ z) t) = fun z ↦ (t : ℝ) * z by ext z; simp [Ψ, idMap, mul_comm],
      show (fun z : ℝ ↦ (Ψ z) s) = fun z ↦ (s : ℝ) * z by ext z; simp [Ψ, idMap, mul_comm],
      covariance_const_mul_left, covariance_const_mul_right,
      show (fun z : ℝ ↦ z) = id from rfl, covariance_self measurable_id.aemeasurable,
      variance_id_gaussianReal]
    simp [K]
  let hK_cont := continuous_uncurry_of_cov_isGaussian P₀ hcov
  let μ : hK.KolmogorovSpace := hK.kolmogorovFeature 1
  have hμ_pos : 0 < ‖μ‖ := by
    have hsq : ‖μ‖ ^ 2 = 1 := by dsimp only [μ]; rw [hK.norm_kolmogorovFeature_sq 1]; simp [K]
    nlinarith [norm_nonneg μ]
  let f : C(unitInterval, ℝ) := 1
  have hf_not_mem : f ∉ Set.range (kolmogorovToContinuousMap hK hK_cont) := by
    rintro ⟨ν, hν⟩
    have hfeat0 : hK.kolmogorovFeature 0 = 0 := norm_eq_zero.mp (by
      have h0 : ‖hK.kolmogorovFeature 0‖ ^ 2 = 0 := by
        rw [hK.norm_kolmogorovFeature_sq 0]; simp [K]
      nlinarith [norm_nonneg (hK.kolmogorovFeature 0)])
    have hval := DFunLike.congr_fun hν 0; simp [kolmogorovToContinuousMap_apply, hfeat0, f] at hval
  have hnot_ac : ¬ P₀.map (fun x ↦ x + f) ≪ P₀ := by
    intro hac
    let S : Set C(unitInterval, ℝ) := {x | x 0 ≠ 0}
    have hS_meas : MeasurableSet S := (isClosed_singleton.preimage
      (ContinuousMap.evalCLM ℝ (0 : unitInterval)).continuous).measurableSet.compl
    have hP0_S : P₀ S = 0 := by
      rw [Measure.map_apply Ψ.measurable hS_meas, show Ψ ⁻¹' S = ∅ by ext z; simp [S, Ψ, idMap]]
      simp
    have hadd_meas : Measurable (fun x : C(unitInterval, ℝ) ↦ x + f) :=
      (continuous_id.add continuous_const).measurable
    have hshift_S : (P₀.map (fun x ↦ x + f)) S = 1 := by
      rw [Measure.map_apply hadd_meas hS_meas, Measure.map_apply Ψ.measurable (hadd_meas hS_meas),
        show Ψ ⁻¹' ((fun x ↦ x + f) ⁻¹' S) = univ by ext z; simp [S, Ψ, idMap, f]]
      simp
    exact one_ne_zero (hshift_S ▸ hac hP0_S)
  exact ⟨P₀, K, hK, hK_cont, μ, f, hP0_gauss, hmean, hcov, hμ_pos,
    klDiv_map_add_eq_half_norm_sq hK P₀ hmean hcov μ, hf_not_mem, hnot_ac⟩

end UnitIntervalWitness

end ProbabilityTheory
