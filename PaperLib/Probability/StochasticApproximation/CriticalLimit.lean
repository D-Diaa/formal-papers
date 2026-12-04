module

public import PaperLib.Probability.StochasticApproximation.CentralLimit
public import PaperLib.Probability.StochasticApproximation.HarmonicProduct
public import PaperLib.Probability.StochasticApproximation.HarmonicRegimes
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import PaperLib.Probability.StochasticApproximation.StableConvergence

import PaperLib.Analysis.SpecificLimits.StolzCesaro
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Critical-Regime Stochastic Approximation Central Limit Theorems

This module develops mixing central limit theorems with respect to the full filtration supremum
`⨆ n, ℱ n` in the critical harmonic stochastic approximation regime (`λ_i ≥ 1 / 2` with
`n / log n` variance normalization) under standard Lean axioms, building on
`PaperLib.Probability.StochasticApproximation.CentralLimit` and
`PaperLib.Probability.StochasticApproximation.HarmonicRegimes`.

## Main declarations

* `ProbabilityTheory.sa_critical_cov_prob_of_ae`, `ProbabilityTheory.sa_critical_cov_prob_of_l1`,
  `ProbabilityTheory.sa_critical_rem_prob`: convergence in `P`-probability of critical predictable
  covariances (from a.s. or `L¹` Cesàro convergence) and remainder terms.
* `ProbabilityTheory.sa_critical_condLindeberg_of_cesaro`: dyadic reduction from the Cesàro
  Lindeberg condition (a.s. or `L¹`) to the norm-level conditional Lindeberg array condition.
* `ProbabilityTheory.tendstoMixing_sa_critical_of_condLindeberg`,
  `ProbabilityTheory.tendstoMixing_sa_critical`,
  `ProbabilityTheory.tendstoMixing_sa_critical_of_cesaro`,
  `ProbabilityTheory.tendstoMixing_sa_critical_of_affine`,
  `ProbabilityTheory.tendstoMixing_sa_critical_linear`: critical-regime mixing central limit
  theorems under conditional-Lindeberg, conditional `(2 + δ₀)`-moment, Cesàro Lindeberg, affine,
  and linear drift hypotheses.
* `ProbabilityTheory.exists_sa_critical_witness`: concrete Rademacher-product witness in the
  critical (`λ = 1 / 2`) regime.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Private helpers -/

section CriticalHelpers

private lemma sa_choose_k0 {d : ℕ} (lam : Fin d → ℝ) :
    ∃ k₀ : ℕ, ∀ i : Fin d, 2 * |lam i| ≤ (k₀ : ℝ) + 1 := by
  classical
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (Finset.sum Finset.univ fun i : Fin d ↦ 2 * |lam i|)
  exact ⟨k₀, fun i ↦ (Finset.single_le_sum (f := fun j : Fin d ↦ 2 * |lam j|)
    (fun _ _ ↦ by positivity) (Finset.mem_univ i)).trans (hk₀.trans (by linarith))⟩

private lemma sa_harmonicProd_pos {k₀ : ℕ} (lam : ℝ) (hk₀ : 2 * |lam| ≤ (k₀ : ℝ) + 1)
    {k : ℕ} (hk : k₀ ≤ k) (n : ℕ) : 0 < harmonicProd lam k n :=
  harmonicProd_pos fun j hj ↦ by
    have : (k₀ : ℝ) + 1 ≤ (j : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (hk.trans (Finset.mem_Ico.mp hj).1) 1
    linarith [le_abs_self lam]

private lemma tendsto_finsetSum_zero {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) {f : ι → ℕ → M} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert a t hat ih =>
    simpa only [Finset.sum_insert hat, zero_add] using
      (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_measureReal_norm_toLp_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {d : ℕ} {v : Fin d → ℕ → Ω → ℝ}
    (hv : ∀ i : Fin d, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ |v i n ω|}) atTop (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ P.real {ω | δ ≤ ‖WithLp.toLp 2 fun i ↦ v i n ω‖}) atTop (𝓝 0) := by
  intro δ hδ
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [show {ω : Ω | δ ≤ ‖WithLp.toLp 2 fun i : Fin 0 ↦ v i n ω‖} = ∅ by
      ext ω; simp [PiLp.norm_eq_of_L2, not_le_of_gt hδ], measureReal_empty]
  · have hsub (n : ℕ) : {ω | δ ≤ ‖WithLp.toLp 2 fun i ↦ v i n ω‖} ⊆
        ⋃ i : Fin d, {ω | δ / (d : ℝ) ≤ |v i n ω|} := fun ω hω ↦ by
      by_contra hnot; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
      have hsq : ‖WithLp.toLp 2 fun i ↦ v i n ω‖ ^ 2 < δ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs]
        refine (Finset.sum_lt_sum (fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hnot i).le 2)
          ⟨⟨0, hd⟩, Finset.mem_univ _, pow_lt_pow_left₀ (hnot ⟨0, hd⟩) (abs_nonneg _)
            (by omega)⟩).trans_le ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
          ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos (by positivity))]
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
        nlinarith [mul_le_mul_of_nonneg_left hd1 (sq_nonneg δ)]
      nlinarith [norm_nonneg (WithLp.toLp 2 fun i ↦ v i n ω),
        show δ ≤ ‖WithLp.toLp 2 fun i ↦ v i n ω‖ from hω]
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ (measureReal_mono (hsub n)
      (measure_ne_top P _)).trans (measureReal_iUnion_fintype_le _)) ?_
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum_zero Finset.univ fun i _ ↦ hv i (δ / (d : ℝ)) (by positivity)

private lemma sa_tendsto_sqrt_div_log_mul_add_one :
    Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) *
      (((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)))) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ (Real.sqrt (Real.log (n : ℝ)))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
    ((eventually_ge_atTop 2).mono fun n hn ↦ ?_) hlog
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [Real.sqrt_div hn0.le, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  have h1 : Real.sqrt (n : ℝ) / Real.sqrt ((n : ℝ) + 1) ≤ 1 :=
    (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr (Real.sqrt_le_sqrt (by linarith))
  calc Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) * (Real.sqrt ((n : ℝ) + 1))⁻¹
      = (Real.sqrt (Real.log (n : ℝ)))⁻¹ * (Real.sqrt (n : ℝ) / Real.sqrt ((n : ℝ) + 1)) := by
          ring
    _ ≤ (Real.sqrt (Real.log (n : ℝ)))⁻¹ := mul_le_of_le_one_right (by positivity) h1

private lemma integrable_norm_sq_mul_indicator_lt {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup F] {f : Ω → F} (hf : MemLp f 2 P)
    (c : ℝ) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2 * Set.indicator {ω' | c < ‖f ω'‖} 1 ω) P := by
  have hs : NullMeasurableSet {ω' | c < ‖f ω'‖} P :=
    nullMeasurableSet_lt aemeasurable_const hf.aestronglyMeasurable.norm.aemeasurable
  refine ((hf.integrable_norm_pow (by norm_num)).bdd_mul (c := (1 : ℝ))
    ((integrable_const (1 : ℝ)).integrableOn.integrable_indicator₀ hs).1
    (.of_forall fun ω ↦ ?_)).congr (.of_forall fun ω ↦ mul_comm _ _)
  rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
  by_cases hω : c < ‖f ω‖ <;> simp [hω]

private lemma integrable_norm_sq_mul_indicator_le {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup F] {f : Ω → F} (hf : MemLp f 2 P)
    (c : ℝ) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2 * Set.indicator {ω' | c ≤ ‖f ω'‖} 1 ω) P := by
  have hs : NullMeasurableSet {ω' | c ≤ ‖f ω'‖} P :=
    nullMeasurableSet_le aemeasurable_const hf.aestronglyMeasurable.norm.aemeasurable
  refine ((hf.integrable_norm_pow (by norm_num)).bdd_mul (c := (1 : ℝ))
    ((integrable_const (1 : ℝ)).integrableOn.integrable_indicator₀ hs).1
    (.of_forall fun ω ↦ ?_)).congr (.of_forall fun ω ↦ mul_comm _ _)
  rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
  by_cases hω : c ≤ ‖f ω‖ <;> simp [hω]

private lemma sa_critical_coord_linearRec {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {A : E →L[ℝ] E} {lam : Fin d → ℝ}
    (hdiag : ∀ (x : E) (i : Fin d), T (A x) i = (-lam i) * T x i)
    {h : E → E} {xStar : E} {θ ξ r : ℕ → Ω → E} {ω : Ω}
    (hrec : ∀ n, θ (n + 1) ω = θ n ω + (1 / ((n : ℝ) + 1)) • (h (θ n ω) + ξ n ω + r n ω))
    {k₀ n : ℕ} (hkn : k₀ ≤ n) (i : Fin d) :
    T (θ n ω - xStar) i = harmonicProd (lam i) k₀ n * T (θ k₀ ω - xStar) i +
      ∑ k ∈ Finset.Ico k₀ n, harmonicProd (lam i) (k + 1) n *
        ((T (ξ k ω) i + T (r k ω + (h (θ k ω) - A (θ k ω - xStar))) i) / ((k : ℝ) + 1)) := by
  refine harmonicLinearRec_eq (lam := lam i) (z := fun k ↦ T (θ k ω - xStar) i)
    (ζ := fun k ↦ T (ξ k ω) i + T (r k ω + (h (θ k ω) - A (θ k ω - xStar))) i) hkn fun k _ ↦ ?_
  have hdiff : θ (k + 1) ω - xStar = (θ k ω - xStar) + (1 / ((k : ℝ) + 1)) •
      (A (θ k ω - xStar) + ξ k ω + (r k ω + (h (θ k ω) - A (θ k ω - xStar)))) := by
    rw [hrec k]; module
  rw [hdiff, map_add, map_smul, map_add, map_add, PiLp.add_apply, PiLp.smul_apply,
    PiLp.add_apply, PiLp.add_apply, hdiag (θ k ω - xStar) i, smul_eq_mul, one_div]; ring

private noncomputable def saCriticalStepCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) (w : Fin d → ℝ) :
    E →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap).comp
    ((ContinuousLinearMap.pi fun i ↦ w i • (EuclideanSpace.proj (𝕜 := ℝ) i)).comp
      T.toContinuousLinearMap)

private lemma saCriticalStepCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) (w : Fin d → ℝ) (x : E) (i : Fin d) :
    saCriticalStepCLM T w x i = w i * T x i := by simp [saCriticalStepCLM]

private lemma sa_critical_sqrt_mul_harmonicProd_zero {lam : ℝ} {k : ℕ}
    (hlam : 1 / 2 ≤ lam) (hk : 2 * |lam| ≤ (k : ℝ) + 1) :
    Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) * harmonicProd lam k n)
      atTop (𝓝 0) := by
  obtain ⟨C₀, _, hb⟩ := exists_harmonicProd_le_div_rpow hk
  refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg (Real.sqrt_nonneg _)
      (sa_harmonicProd_pos lam hk le_rfl n).le)
    ((eventually_ge_atTop (k + 1)).mono fun n hkn ↦ ?_)
    (by simpa only [mul_zero] using
      sa_tendsto_sqrt_div_log_mul_add_one.const_mul (C₀ * Real.sqrt ((k : ℝ) + 1)))
  have hkn' : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right (k.le_succ.trans hkn) 1
  have hdiv_le : (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ lam ≤
      Real.sqrt ((k : ℝ) + 1) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
    have h1 : (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ lam ≤
        (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one (by positivity)).mpr hkn') hlam
    refine h1.trans_eq ?_
    rw [Real.div_rpow (by positivity) (by positivity), ← Real.sqrt_eq_rpow, div_eq_mul_inv,
      Real.rpow_neg (by positivity)]
  have hb0 : harmonicProd lam k n ≤ C₀ * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ lam := by
    rw [← harmonicProd_mul lam k.le_succ hkn,
      harmonicProd_succ_right lam le_rfl, harmonicProd_self, one_mul]
    have hdiv_pos : 0 < lam / ((k : ℝ) + 1) := div_pos (by linarith) (by positivity)
    exact (mul_le_of_le_one_left (sa_harmonicProd_pos lam hk k.le_succ n).le
      (by linarith)).trans (hb k le_rfl n (k.le_succ.trans hkn))
  calc Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) * harmonicProd lam k n
      ≤ Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) *
          (C₀ * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ lam) :=
        mul_le_mul_of_nonneg_left hb0 (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) *
          (C₀ * (Real.sqrt ((k : ℝ) + 1) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv_le (by positivity))
          (Real.sqrt_nonneg _)
    _ = C₀ * Real.sqrt ((k : ℝ) + 1) *
          (Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by ring

private lemma cesaro_avg_tendsto_zero {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, u k) atTop (𝓝 0) :=
  (Filter.IsRegularMatrix.tendsto_toeplitzTransform (W := Filter.cesaroKernel) hu).congr
    fun m ↦ by rw [Filter.toeplitzTransform_cesaroKernel, smul_eq_mul]

end CriticalHelpers

/-! ### 2. Covariance convergence, remainder vanishing, and Cesàro Lindeberg reduction -/

section CriticalIngredients

/-- **Critical-regime predictable covariance convergence (a.e. Cesàro form)**: if
`1 / 2 ≤ lam₁, lam₂` and the Cesàro averages of `v j ω` converge `P`-a.e. to `γ`, then the
`(n / log n)`-scaled bilinear harmonic sum converges in `P`-probability to
`if lam₁ = 1 / 2 ∧ lam₂ = 1 / 2 then γ else 0`. -/
theorem sa_critical_cov_prob_of_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {k₀ : ℕ} {lam₁ lam₂ γ : ℝ} (hlam₁ : 1 / 2 ≤ lam₁)
    (hlam₂ : 1 / 2 ≤ lam₂) (hk₁ : 2 * |lam₁| ≤ (k₀ : ℝ) + 1) (hk₂ : 2 * |lam₂| ≤ (k₀ : ℝ) + 1)
    {v : ℕ → Ω → ℝ} (hv_meas : ∀ j, AEStronglyMeasurable (v j) P)
    (hv_cesaro : ∀ᵐ ω ∂P,
      Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (m + 1), v k ω) atTop (𝓝 γ)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |((n : ℝ) / Real.log (n : ℝ)) * ∑ j ∈ Finset.Ico k₀ n,
        (harmonicProd lam₁ (j + 1) n / ((j : ℝ) + 1)) *
          (harmonicProd lam₂ (j + 1) n / ((j : ℝ) + 1)) * v j ω -
        (if lam₁ = 1 / 2 ∧ lam₂ = 1 / 2 then γ else 0)|}) atTop (𝓝 0) := by
  let L : ℝ := if lam₁ = 1 / 2 ∧ lam₂ = 1 / 2 then γ else 0
  let X : ℕ → Ω → ℝ := fun n ω ↦ ((n : ℝ) / Real.log (n : ℝ)) * ∑ j ∈ Finset.Ico k₀ n,
    (harmonicProd lam₁ (j + 1) n / ((j : ℝ) + 1)) *
      (harmonicProd lam₂ (j + 1) n / ((j : ℝ) + 1)) * v j ω - L
  have hX_meas (n : ℕ) : AEStronglyMeasurable (X n) P :=
    ((Finset.aestronglyMeasurable_fun_sum (Finset.Ico k₀ n) fun j _ ↦
      (hv_meas j).const_mul _).const_mul _).sub aestronglyMeasurable_const
  have hX_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 0) := by
    filter_upwards [hv_cesaro] with ω hω
    have hlim' : Tendsto (fun n ↦ X n ω) atTop (𝓝 (L - L)) :=
      ((tendsto_critical_harmonicProd_sum_of_cesaro hlam₁ hlam₂ hk₁ hk₂ hω).sub_const L).congr
        fun n ↦ by dsimp only [X]; rw [div_eq_inv_mul, mul_comm (Real.log (n : ℝ))⁻¹ (n : ℝ)]
    simpa only [sub_self] using hlim'
  intro ε hε
  exact ((tendstoInMeasure_iff_measureReal_norm.mp
    (tendstoInMeasure_of_tendsto_ae hX_meas hX_ae)) ε hε).congr fun n ↦ by
    simp [X, L, Real.norm_eq_abs]

/-- **Critical-regime predictable covariance convergence (`L¹` Cesàro form)**: replaces the a.e.
Cesàro hypothesis in `ProbabilityTheory.sa_critical_cov_prob_of_ae` by `L¹` convergence of the
Cesàro averages `((m + 1)⁻¹ * ∑_{k = 0}^m v k) → γ`. -/
theorem sa_critical_cov_prob_of_l1 {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {k₀ : ℕ} {lam₁ lam₂ γ : ℝ} (hlam₁ : 1 / 2 ≤ lam₁)
    (hlam₂ : 1 / 2 ≤ lam₂) (hk₁ : 2 * |lam₁| ≤ (k₀ : ℝ) + 1) (hk₂ : 2 * |lam₂| ≤ (k₀ : ℝ) + 1)
    {v : ℕ → Ω → ℝ} (hv_int : ∀ j, Integrable (v j) P)
    (hv_cesaro : Tendsto (fun m : ℕ ↦
      ∫ ω, |((m : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (m + 1), v k ω - γ| ∂P) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |((n : ℝ) / Real.log (n : ℝ)) * ∑ j ∈ Finset.Ico k₀ n,
        (harmonicProd lam₁ (j + 1) n / ((j : ℝ) + 1)) *
          (harmonicProd lam₂ (j + 1) n / ((j : ℝ) + 1)) * v j ω -
        (if lam₁ = 1 / 2 ∧ lam₂ = 1 / 2 then γ else 0)|}) atTop (𝓝 0) := by
  obtain ⟨C, a, _, ha, hbound⟩ := exists_abs_critical_harmonicProd_sum_sub_le (γ := γ)
    hlam₁ hlam₂ hk₁ hk₂
  let L : ℝ := if lam₁ = 1 / 2 ∧ lam₂ = 1 / 2 then γ else 0
  let d : ℕ → Ω → ℝ := fun m ω ↦ |((m : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (m + 1), v k ω - γ|
  let err : ℕ → Ω → ℝ := fun n ω ↦
    |((n : ℝ) / Real.log (n : ℝ)) * ∑ j ∈ Finset.Ico k₀ n,
      (harmonicProd lam₁ (j + 1) n / ((j : ℝ) + 1)) *
        (harmonicProd lam₂ (j + 1) n / ((j : ℝ) + 1)) * v j ω - L|
  have hd_int (m : ℕ) : Integrable (d m) P :=
    (((integrable_finsetSum _ fun k _ ↦ hv_int k).const_mul ((m : ℝ) + 1)⁻¹).sub
      (integrable_const γ)).abs
  have herr_int (n : ℕ) : Integrable (err n) P :=
    (((integrable_finsetSum (Finset.Ico k₀ n) fun j _ ↦
      (hv_int j).const_mul _).const_mul _).sub (integrable_const L)).abs
  have hd_eq (m : ℕ) (ω : Ω) :
      |((m : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.range (m + 1), (v j ω - γ)| = d m ω := by
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    dsimp [d]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
    push_cast
    rw [← mul_assoc ((m : ℝ) + 1)⁻¹, inv_mul_cancel₀ hm1.ne', one_mul]
  let e : ℕ → ℝ := fun m ↦ ∫ ω, d m ω ∂P
  have hup_lim : Tendsto (fun n : ℕ ↦ a n + C * ((Real.log (n : ℝ))⁻¹ *
      (e (n - 1) + ∑ k ∈ Finset.range n, e k / ((k : ℝ) + 1)))) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      ha.add ((tendsto_inv_log_mul_add_sum_div_of_tendsto_zero hv_cesaro).const_mul C)
  have hint_lim : Tendsto (fun n : ℕ ↦ ∫ ω, err n ω ∂P) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      ((eventually_ge_atTop (max k₀ 2)).mono fun n hn ↦ ?_) hup_lim
    have h2 : 2 ≤ n := (le_max_right k₀ 2).trans hn
    let rhs : Ω → ℝ := fun ω ↦ a n + C * ((Real.log (n : ℝ))⁻¹ *
      (d (n - 1) ω + ∑ k ∈ Finset.range n, d k ω / ((k : ℝ) + 1)))
    have hrhs2_int : Integrable (fun ω ↦ C * ((Real.log (n : ℝ))⁻¹ *
        (d (n - 1) ω + ∑ k ∈ Finset.range n, d k ω / ((k : ℝ) + 1)))) P :=
      (((hd_int (n - 1)).add (integrable_finsetSum (Finset.range n) fun k _ ↦
        (hd_int k).div_const _)).const_mul (Real.log (n : ℝ))⁻¹).const_mul C
    have hrhs_int : Integrable rhs P := (integrable_const (a n)).add hrhs2_int
    have hle : ∀ ω, err n ω ≤ rhs ω := fun ω ↦ by
      have h0 := hbound (fun k ↦ v k ω) n hn
      have hdiv_eq : ((n : ℝ) / Real.log (n : ℝ)) * ∑ j ∈ Finset.Ico k₀ n,
          (harmonicProd lam₁ (j + 1) n / ((j : ℝ) + 1)) *
            (harmonicProd lam₂ (j + 1) n / ((j : ℝ) + 1)) * v j ω =
          (Real.log (n : ℝ))⁻¹ * (n : ℝ) * ∑ j ∈ Finset.Ico k₀ n,
            (harmonicProd lam₁ (j + 1) n / ((j : ℝ) + 1)) *
              (harmonicProd lam₂ (j + 1) n / ((j : ℝ) + 1)) * v j ω := by ring
      dsimp [err, rhs, L]; rw [hdiv_eq]
      refine h0.trans_eq ?_; congr 4
      · convert hd_eq (n - 1) ω using 3; rw [Nat.sub_add_cancel (by omega)]
      · exact Finset.sum_congr rfl fun k _ ↦ by rw [hd_eq k ω]
    refine (integral_mono (herr_int n) hrhs_int hle).trans_eq ?_
    dsimp [rhs, e]
    rw [integral_add (integrable_const (a n)) hrhs2_int, integral_const (a n), probReal_univ,
      smul_eq_mul, one_mul, integral_const_mul, integral_const_mul,
      integral_add (hd_int (n - 1)) (integrable_finsetSum (Finset.range n) fun k _ ↦
        (hd_int k).div_const _),
      integral_finsetSum (Finset.range n) fun k _ ↦ (hd_int k).div_const _]
    simp_rw [div_eq_mul_inv, integral_mul_const]
  intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa only [zero_div] using hint_lim.div_const ε)
  have hm := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) (herr_int n) ε
  exact (le_div_iff₀' hε).mpr hm

/-- **Critical-regime remainder vanishing in probability**: if `1 / 2 ≤ lam i` and
`∑_{k < m} r_eff k ω = o(√(m / log m))` `P`-a.e., then the `√(n / log n)`-scaled harmonic
integrating-factor initial and remainder term vanishes in `P`-probability. -/
theorem sa_critical_rem_prob {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {d k₀ : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {lam : Fin d → ℝ}
    (hlam : ∀ i, 1 / 2 ≤ lam i) (hk₀ : ∀ i, 2 * |lam i| ≤ (k₀ : ℝ) + 1)
    {xStar : E} {θ r_eff : ℕ → Ω → E} (hθ_meas : AEMeasurable (θ k₀) P)
    (hr_meas : ∀ n, AEStronglyMeasurable (r_eff n) P)
    (hr_lim : ∀ᵐ ω ∂P,
      (fun m : ℕ ↦ ∑ k ∈ Finset.range m, r_eff k ω) =o[atTop]
        fun m : ℕ ↦ Real.sqrt ((m : ℝ) / Real.log (m : ℝ))) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤
      ‖WithLp.toLp 2 fun i : Fin d ↦ Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) *
        (harmonicProd (lam i) k₀ n * T (θ k₀ ω - xStar) i +
          ∑ k ∈ Finset.Ico k₀ n, harmonicProd (lam i) (k + 1) n * (T (r_eff k ω) i /
            ((k : ℝ) + 1)))‖}) atTop (𝓝 0) := by
  refine tendsto_measureReal_norm_toLp_zero fun i δ hδ ↦ ?_
  let L_i : E →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).comp T.toContinuousLinearMap
  let R : ℕ → Ω → ℝ := fun n ω ↦ Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) *
    (harmonicProd (lam i) k₀ n * T (θ k₀ ω - xStar) i +
      ∑ k ∈ Finset.Ico k₀ n, harmonicProd (lam i) (k + 1) n * (T (r_eff k ω) i / ((k : ℝ) + 1)))
  have hR_meas (n : ℕ) : AEStronglyMeasurable (R n) P := by
    have hterm (k : ℕ) : AEStronglyMeasurable
        (fun ω ↦ harmonicProd (lam i) (k + 1) n * (T (r_eff k ω) i / ((k : ℝ) + 1))) P := by
      have h1 : AEStronglyMeasurable (fun ω ↦ ((k : ℝ) + 1)⁻¹ * L_i (r_eff k ω)) P :=
        (L_i.continuous.comp_aestronglyMeasurable (hr_meas k)).const_mul _
      exact (h1.const_mul (harmonicProd (lam i) (k + 1) n)).congr (.of_forall fun ω ↦ by
        simp [L_i, div_eq_inv_mul])
    exact (((L_i.continuous.measurable.comp_aemeasurable
        (hθ_meas.sub_const xStar)).aestronglyMeasurable.const_mul _).add
      (Finset.aestronglyMeasurable_fun_sum (Finset.Ico k₀ n) fun k _ ↦ hterm k)).const_mul _
  have hinit_sc : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) *
      harmonicProd (lam i) k₀ n) atTop (𝓝 0) :=
    sa_critical_sqrt_mul_harmonicProd_zero (hlam i) (hk₀ i)
  have hR_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ R n ω) atTop (𝓝 0) := by
    filter_upwards [hr_lim] with ω hω
    have hr_i : (fun m : ℕ ↦ ∑ k ∈ Finset.range m, T (r_eff k ω) i) =o[atTop]
        fun m : ℕ ↦ Real.sqrt ((m : ℝ) / Real.log (m : ℝ)) := by
      have hO : (fun m : ℕ ↦ ∑ k ∈ Finset.range m, T (r_eff k ω) i) =O[atTop]
          fun m : ℕ ↦ ∑ k ∈ Finset.range m, r_eff k ω :=
        Asymptotics.IsBigO.of_bound ‖L_i‖ (Eventually.of_forall fun m ↦ by
          rw [show (∑ k ∈ Finset.range m, T (r_eff k ω) i) =
            L_i (∑ k ∈ Finset.range m, r_eff k ω) from
              (map_sum L_i (fun k ↦ r_eff k ω) _).symm]
          exact L_i.le_opNorm _)
      exact hO.trans_isLittleO hω
    have h1 := hinit_sc.mul_const (T (θ k₀ ω - xStar) i)
    have h2 := tendsto_critical_harmonicProd_rem_zero (hlam i) (hk₀ i) hr_i
    simpa only [R, mul_add, mul_assoc, zero_mul, add_zero] using h1.add h2
  exact ((tendstoInMeasure_iff_measureReal_norm.mp
    (tendstoInMeasure_of_tendsto_ae hR_meas hR_ae)) δ hδ).congr fun n ↦ by
    dsimp only [R]; congr 2; ext ω; simp only [Real.norm_eq_abs, sub_zero, map_sub]

/-- **Zhang's critical Cesàro Lindeberg reduction**: if `1 / 2 ≤ lam i` and the martingale
difference increments `ξ` satisfy the Cesàro truncated second-moment condition
`((m + 1)⁻¹ * ∑_{j ≤ m} E[‖ξ j‖^2 1_{δ √(m+1) ≤ ‖ξ j‖} | ℱ j]) → 0` either `P`-a.e. or in `L¹(P)`
for every `δ > 0`, then the critical-regime `√(n / log n)`-scaled martingale difference array
satisfies the norm-level conditional Lindeberg condition. -/
theorem sa_critical_condLindeberg_of_cesaro {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → E} (hξ_L2 : ∀ n, MemLp (ξ n) 2 P)
    {d k₀ : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {lam : Fin d → ℝ}
    (hlam : ∀ i, 1 / 2 ≤ lam i) (hk₀ : ∀ i, 2 * |lam i| ≤ (k₀ : ℝ) + 1)
    (hlind :
      (∀ δ : ℝ, 0 < δ → ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ *
        ∑ j ∈ Finset.range (m + 1), (P[fun ω' ↦ ‖ξ j ω'‖ ^ 2 *
          Set.indicator {ω'' | δ * Real.sqrt ((m : ℝ) + 1) ≤ ‖ξ j ω''‖} 1 ω' | ℱ j]) ω)
        atTop (𝓝 0)) ∨
      (∀ δ : ℝ, 0 < δ → Tendsto (fun m : ℕ ↦ ∫ ω, |((m : ℝ) + 1)⁻¹ *
        ∑ j ∈ Finset.range (m + 1), (P[fun ω' ↦ ‖ξ j ω'‖ ^ 2 *
          Set.indicator {ω'' | δ * Real.sqrt ((m : ℝ) + 1) ≤ ‖ξ j ω''‖} 1 ω' | ℱ j]) ω| ∂P)
        atTop (𝓝 0))) :
    let Ξ : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n j ω ↦ if _ : k₀ ≤ j then
      WithLp.toLp 2 fun i ↦ Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) *
        (harmonicProd (lam i) (j + 1) n / ((j : ℝ) + 1)) * T (ξ j ω) i else 0
    ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P.real {ω | η ≤ ∑ j ∈ Finset.range n,
      (P[fun ω' ↦ ‖Ξ n j ω'‖ ^ 2 * Set.indicator {ω'' | ε < ‖Ξ n j ω''‖} 1 ω' | ℱ j]) ω})
      atTop (𝓝 0) := by
  intro Ξ ε hε η hη
  classical
  let LT := T.toContinuousLinearMap
  have hC : ∀ i : Fin d, ∃ C₀ > 0, ∀ k ≥ k₀, ∀ n ≥ k,
      harmonicProd (lam i) (k + 1) n ≤ C₀ * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ lam i :=
    fun i ↦ exists_harmonicProd_le_div_rpow (hk₀ i)
  choose Ci hCi_pos hCi_bd using hC
  let Cw : ℝ := Real.sqrt (2 * (∑ i : Fin d, Ci i ^ 2) * ‖LT‖ ^ 2 + 1)
  have hCw_pos : 0 < Cw := Real.sqrt_pos.mpr (by positivity)
  have hCw_sq : 2 * (∑ i : Fin d, Ci i ^ 2) * ‖LT‖ ^ 2 ≤ Cw ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; linarith
  have hΞ_sq_le : ∀ n ≥ max k₀ 2, ∀ j ∈ Finset.Ico k₀ n, ∀ ω' : Ω,
      ‖Ξ n j ω'‖ ^ 2 ≤ (Cw ^ 2 / (Real.log (n : ℝ) * ((j : ℝ) + 1))) * ‖ξ j ω'‖ ^ 2 := by
    intro n hn j hj ω'
    obtain ⟨hkj, hjn⟩ := Finset.mem_Ico.mp hj
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hj1 : 0 < (j : ℝ) + 1 := by positivity
    have hn1 : 0 < (n : ℝ) + 1 := by positivity
    have hlog_div : (Real.sqrt ((n : ℝ) / Real.log (n : ℝ))) ^ 2 = (n : ℝ) / Real.log (n : ℝ) :=
      Real.sq_sqrt (div_nonneg (Nat.cast_nonneg n) hlog_pos.le)
    simp only [Ξ, hkj, ↓reduceDIte, PiLp.norm_sq_eq_of_L2]
    have hcoord (i : Fin d) :
        ‖Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) *
          (harmonicProd (lam i) (j + 1) n / ((j : ℝ) + 1)) * T (ξ j ω') i‖ ^ 2 ≤
        (2 * Ci i ^ 2 / (Real.log (n : ℝ) * ((j : ℝ) + 1))) * ‖T (ξ j ω') i‖ ^ 2 := by
      simp only [Real.norm_eq_abs, abs_mul, mul_pow, sq_abs, hlog_div]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hrat_le : ((j : ℝ) + 1) / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hn1]; exact_mod_cast (show j + 1 ≤ n + 1 by omega)
      have hpow_le : (((j : ℝ) + 1) / ((n : ℝ) + 1)) ^ lam i ≤
          Real.sqrt ((j : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1) := by
        refine (Real.rpow_le_rpow_of_exponent_ge (by positivity) hrat_le (hlam i)).trans_eq ?_
        rw [Real.div_rpow hj1.le hn1.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      have hw0 : harmonicProd (lam i) (j + 1) n / ((j : ℝ) + 1) ≤
          Ci i * (Real.sqrt ((j : ℝ) + 1) / (((j : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1))) := by
        refine (div_le_div_of_nonneg_right ((hCi_bd i j hkj n hjn.le).trans
          (mul_le_mul_of_nonneg_left hpow_le (hCi_pos i).le)) hj1.le).trans_eq ?_
        field_simp
      have hwt_sq : (harmonicProd (lam i) (j + 1) n / ((j : ℝ) + 1)) ^ 2 ≤
          Ci i ^ 2 * (((j : ℝ) + 1) / (((j : ℝ) + 1) ^ 2 * ((n : ℝ) + 1))) := by
        refine (pow_le_pow_left₀ (div_nonneg (sa_harmonicProd_pos (lam i) (hk₀ i)
          (hkj.trans j.le_succ) n).le hj1.le) hw0 2).trans_eq ?_
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hj1.le, Real.sq_sqrt hn1.le]
      refine (mul_le_mul_of_nonneg_left hwt_sq (div_nonneg (Nat.cast_nonneg n)
        hlog_pos.le)).trans ?_
      rw [← mul_div_assoc (Ci i ^ 2), div_mul_div_comm,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hj2 : (n : ℝ) * ((j : ℝ) + 1) ≤ 2 * (((j : ℝ) + 1) * ((n : ℝ) + 1)) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      calc (n : ℝ) * (Ci i ^ 2 * ((j : ℝ) + 1)) * (Real.log (n : ℝ) * ((j : ℝ) + 1))
          = Ci i ^ 2 * Real.log (n : ℝ) * ((j : ℝ) + 1) * ((n : ℝ) * ((j : ℝ) + 1)) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hj2 (by positivity)).trans_eq (by ring)
    have hnorm (m : Fin d) : ‖T (ξ j ω') m‖ ^ 2 ≤ ‖LT (ξ j ω')‖ ^ 2 :=
      (show ‖LT (ξ j ω')‖ ^ 2 = ∑ k : Fin d, ‖T (ξ j ω') k‖ ^ 2 by
        simp [LT, PiLp.norm_sq_eq_of_L2]) ▸
      Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖T (ξ j ω') k‖) (Finset.mem_univ m)
    refine (Finset.sum_le_sum fun i _ ↦ (hcoord i).trans
      (mul_le_mul_of_nonneg_left (hnorm i) (by positivity))).trans ?_
    rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum]
    have hLT_sq : ‖LT (ξ j ω')‖ ^ 2 ≤ ‖LT‖ ^ 2 * ‖ξ j ω'‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (LT.le_opNorm _) 2).trans_eq (mul_pow _ _ 2)
    refine (mul_le_mul_of_nonneg_left hLT_sq (by positivity)).trans ?_
    rw [← mul_assoc, div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCw_sq (by positivity))
      (sq_nonneg _)
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlog_top.eventually_ge_atTop (2 * Cw ^ 2 / ε ^ 2))
  let N₀ : ℕ := max k₀ (max N₁ 2)
  let L : ℕ → Ω → ℝ := fun m ω ↦ ((m : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.range (m + 1),
    (P[fun ω' ↦ ‖ξ j ω'‖ ^ 2 *
      Set.indicator {ω'' | 1 * Real.sqrt ((m : ℝ) + 1) ≤ ‖ξ j ω''‖} 1 ω' | ℱ j]) ω
  have hΞ_mem (n j : ℕ) : MemLp (Ξ n j) 2 P := by
    by_cases hkj : k₀ ≤ j
    · let sL := saCriticalStepCLM T fun i ↦
        Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) * (harmonicProd (lam i) (j + 1) n / ((j : ℝ) + 1))
      exact (show Ξ n j = sL ∘ ξ j by
        ext ω' i; simp [Ξ, hkj, sL, saCriticalStepCLM_apply, mul_assoc]) ▸ sL.comp_memLp' (hξ_L2 j)
    · simp only [show Ξ n j = 0 by ext ω' i; simp [Ξ, hkj]]; exact MemLp.zero
  let f : ℕ → ℕ → Ω → ℝ := fun n j ω ↦ (P[fun ω' ↦ ‖Ξ n j ω'‖ ^ 2 *
    Set.indicator {ω'' | ε < ‖Ξ n j ω''‖} 1 ω' | ℱ j]) ω
  have hf_zero : ∀ n : ℕ, ∀ j < k₀, f n j =ᵐ[P] 0 := fun n j hjk ↦ by
    have hpt : (fun ω' ↦ ‖Ξ n j ω'‖ ^ 2 * Set.indicator {ω'' | ε < ‖Ξ n j ω''‖} 1 ω') = 0 := by
      ext ω'; simp [Ξ, not_le.mpr hjk]
    change P[fun ω' ↦ ‖Ξ n j ω'‖ ^ 2 * Set.indicator {ω'' | ε < ‖Ξ n j ω''‖} 1 ω' | ℱ j] =ᵐ[P] 0
    rw [hpt]; exact EventuallyEq.of_eq condExp_zero
  have hf0_bd : ∀ n ≥ max k₀ 2, ∀ᵐ ω ∂P,
      f n 0 ω ≤ (Cw ^ 2 / Real.log (n : ℝ)) * (P[fun ω' ↦ ‖ξ 0 ω'‖ ^ 2 | ℱ 0]) ω := by
    intro n hn
    by_cases hk0 : k₀ = 0
    · have h0_mem : 0 ∈ Finset.Ico k₀ n := Finset.mem_Ico.mpr
        ⟨hk0 ▸ le_rfl, (by omega : 0 < n)⟩
      have hpt : (fun ω' ↦ ‖Ξ n 0 ω'‖ ^ 2 * Set.indicator {ω'' | ε < ‖Ξ n 0 ω''‖} 1 ω') ≤ᵐ[P]
          fun ω' ↦ (Cw ^ 2 / Real.log (n : ℝ)) * ‖ξ 0 ω'‖ ^ 2 := .of_forall fun ω' ↦ by
        have hsq := hΞ_sq_le n hn 0 h0_mem ω'
        simp only [Nat.cast_zero, zero_add, mul_one] at hsq
        have hind : Set.indicator {ω'' | ε < ‖Ξ n 0 ω''‖} (1 : Ω → ℝ) ω' ≤ 1 := by
          by_cases hω' : ε < ‖Ξ n 0 ω'‖ <;> simp [hω']
        exact (mul_le_of_le_one_right (sq_nonneg _) hind).trans hsq
      filter_upwards [condExp_mono (integrable_norm_sq_mul_indicator_lt (hΞ_mem n 0) ε)
          (((hξ_L2 0).integrable_norm_pow (by norm_num)).const_mul _) hpt,
        condExp_smul (Cw ^ 2 / Real.log (n : ℝ)) (fun ω' ↦ ‖ξ 0 ω'‖ ^ 2) (ℱ 0)] with ω h1 h2
      simpa only [f, Pi.smul_apply, smul_eq_mul] using h1.trans_eq h2
    · have hn0 : 0 < k₀ := Nat.pos_of_ne_zero hk0
      have h0nn : 0 ≤ᵐ[P] (Cw ^ 2 / Real.log (n : ℝ)) • P[fun ω' ↦ ‖ξ 0 ω'‖ ^ 2 | ℱ 0] := by
        have hlog_pos : 0 ≤ Cw ^ 2 / Real.log (n : ℝ) := by
          have : 2 ≤ n := (le_max_right k₀ 2).trans hn
          exact div_nonneg (sq_nonneg _)
            (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
        exact (condExp_nonneg (.of_forall fun _ ↦ sq_nonneg _)).mono fun ω hω ↦
          mul_nonneg hlog_pos hω
      filter_upwards [hf_zero n 0 hn0, h0nn] with ω h0 hnn
      simpa only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] using h0.le.trans hnn
  have hdyad_bd : ∀ n ≥ N₀, ∀ j : ℕ, max k₀ 1 ≤ j → j < n → ∀ᵐ ω ∂P,
      f n j ω ≤ (2 * Cw ^ 2 / Real.log (n : ℝ)) * (((2 ^ (Nat.log 2 j + 1) : ℕ) : ℝ)⁻¹ *
        (P[fun ω' ↦ ‖ξ j ω'‖ ^ 2 * Set.indicator {ω'' |
          1 * Real.sqrt (((2 ^ (Nat.log 2 j + 1) - 1 : ℕ) : ℝ) + 1) ≤ ‖ξ j ω''‖} 1 ω' |
          ℱ j]) ω) := by
    intro n hn j hj_lo hjn
    have hn_ge : max k₀ 2 ≤ n := (max_le_max_left k₀ (le_max_right N₁ 2)).trans hn
    have hlog_ge : 2 * Cw ^ 2 / ε ^ 2 ≤ Real.log (n : ℝ) :=
      hN₁ n ((le_max_left N₁ 2).trans ((le_max_right k₀ _).trans hn))
    have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by positivity) hlog_ge
    let M : ℕ := 2 ^ (Nat.log 2 j + 1)
    have hpow_le : (M : ℝ) ≤ 2 * ((j : ℝ) + 1) := by
      have h1 : 2 ^ Nat.log 2 j ≤ j := Nat.pow_log_le_self 2 (by omega)
      have h2 : M = 2 * 2 ^ Nat.log 2 j := by simp [M, pow_succ']
      exact_mod_cast (by omega : M ≤ 2 * (j + 1))
    have hM_sub : (((M - 1 : ℕ) : ℝ) + 1) = (M : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (Nat.one_le_two_pow : 1 ≤ M)
    let c : ℝ := (2 * Cw ^ 2 / Real.log (n : ℝ)) * (M : ℝ)⁻¹
    have hpt : (fun ω' ↦ ‖Ξ n j ω'‖ ^ 2 * Set.indicator {ω'' | ε < ‖Ξ n j ω''‖} 1 ω') ≤ᵐ[P]
        fun ω' ↦ c * (‖ξ j ω'‖ ^ 2 * Set.indicator
          {ω'' | 1 * Real.sqrt (((M - 1 : ℕ) : ℝ) + 1) ≤ ‖ξ j ω''‖} 1 ω') := .of_forall fun ω' ↦ by
      by_cases hω' : ε < ‖Ξ n j ω'‖
      · have hsq := hΞ_sq_le n hn_ge j (Finset.mem_Ico.mpr ⟨(le_max_left k₀ 1).trans hj_lo, hjn⟩) ω'
        have hsq_M : ‖Ξ n j ω'‖ ^ 2 ≤ c * ‖ξ j ω'‖ ^ 2 := by
          refine hsq.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
          dsimp only [c]; rw [← div_eq_mul_inv, div_div,
            div_le_div_iff₀ (by positivity) (by positivity)]
          have hmul := mul_le_mul_of_nonneg_left hpow_le
            (a := Cw ^ 2 * Real.log (n : ℝ)) (by positivity)
          rw [← mul_assoc]; exact hmul.trans_eq (by ring)
        have hc_le : c ≤ ε ^ 2 / (M : ℝ) := by
          dsimp only [c]; rw [← div_eq_mul_inv, div_div,
            div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : 2 * Cw ^ 2 ≤ Real.log (n : ℝ) * ε ^ 2 :=
            (div_le_iff₀ (sq_pos_of_pos hε)).mp hlog_ge
          exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg M)).trans_eq (by ring)
        have hε_sq : ε ^ 2 < (ε ^ 2 / (M : ℝ)) * ‖ξ j ω'‖ ^ 2 :=
          (pow_lt_pow_left₀ hω' hε.le (by norm_num)).trans_le
            (hsq_M.trans (mul_le_mul_of_nonneg_right hc_le (sq_nonneg _)))
        have hM_lt : (M : ℝ) < ‖ξ j ω'‖ ^ 2 := by
          rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hε_sq
          nlinarith [sq_pos_of_pos hε]
        have hsqrt_le : 1 * Real.sqrt (((M - 1 : ℕ) : ℝ) + 1) ≤ ‖ξ j ω'‖ := by
          rw [one_mul, hM_sub, Real.sqrt_le_iff]; exact ⟨norm_nonneg _, hM_lt.le⟩
        simp only [Set.mem_ofPred_eq, hω', Set.indicator_of_mem, Pi.one_apply, mul_one,
          hsqrt_le]; exact hsq_M
      · simp only [Set.mem_ofPred_eq, hω', not_false_eq_true, Set.indicator_of_notMem, mul_zero]
        exact mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
    have hint_rhs := (integrable_norm_sq_mul_indicator_le (hξ_L2 j)
      (1 * Real.sqrt (((M - 1 : ℕ) : ℝ) + 1))).const_mul c
    filter_upwards [condExp_mono (integrable_norm_sq_mul_indicator_lt (hΞ_mem n j) ε) hint_rhs hpt,
      condExp_smul c (fun ω' ↦ ‖ξ j ω'‖ ^ 2 * Set.indicator
        {ω'' | 1 * Real.sqrt (((M - 1 : ℕ) : ℝ) + 1) ≤ ‖ξ j ω''‖} 1 ω') (ℱ j)] with ω h1 h2
    simpa only [f, c, M, Pi.smul_apply, smul_eq_mul, mul_assoc] using h1.trans_eq h2
  have hf_nn : ∀ n j : ℕ, 0 ≤ᵐ[P] f n j := fun n j ↦
    condExp_nonneg (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
  have hce_nn : ∀ m j : ℕ, 0 ≤ᵐ[P] fun ω ↦ (P[fun ω' ↦ ‖ξ j ω'‖ ^ 2 *
      Set.indicator {ω'' | 1 * Real.sqrt ((m : ℝ) + 1) ≤ ‖ξ j ω''‖} 1 ω' | ℱ j]) ω := fun m j ↦
    condExp_nonneg (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
  have hL_nn (m : ℕ) : 0 ≤ᵐ[P] L m :=
    (ae_all_iff.mpr fun j : Fin (m + 1) ↦ hce_nn m j.1).mono fun _ hω ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩)
  let R : ℕ → ℕ := fun n ↦ Nat.log 2 n + 1
  let B : ℝ := 4 * Cw ^ 2 / Real.log 2
  have hR_bd : ∀ n : ℕ, 2 ≤ n → 2 * Cw ^ 2 / Real.log (n : ℝ) ≤ B * (R n : ℝ)⁻¹ := fun n hn ↦ by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_n : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log zero_lt_two (by exact_mod_cast hn)
    have hlog_pow : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have h1 : Real.log ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
      simpa only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] using h1
    have hlog_ge1 : (1 : ℝ) ≤ Nat.log 2 n := by
      exact_mod_cast Nat.le_log_of_pow_le one_lt_two (by simpa using hn)
    have hR_le : (R n : ℝ) * Real.log 2 ≤ 2 * Real.log (n : ℝ) := by
      have h0 : (R n : ℝ) ≤ 2 * (Nat.log 2 n : ℝ) := by
        simp only [R, Nat.cast_add, Nat.cast_one]; linarith
      have h1 : (R n : ℝ) * Real.log 2 ≤ 2 * ((Nat.log 2 n : ℝ) * Real.log 2) :=
        (mul_le_mul_of_nonneg_right h0 hlog2.le).trans_eq (by ring)
      exact h1.trans (mul_le_mul_of_nonneg_left hlog_pow zero_le_two)
    dsimp [B]
    rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (lt_of_lt_of_le hlog2 hlog_n) (by positivity)]
    calc 2 * Cw ^ 2 * (Real.log 2 * (R n : ℝ))
        = 2 * Cw ^ 2 * ((R n : ℝ) * Real.log 2) := by ring
      _ ≤ 2 * Cw ^ 2 * (2 * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left hR_le (by positivity)
      _ = 4 * Cw ^ 2 * Real.log (n : ℝ) := by ring
  have hall_ae : ∀ᵐ ω ∂P, ∀ n ≥ N₀, ∑ j ∈ Finset.range n, f n j ω ≤
      (Cw ^ 2 / Real.log (n : ℝ)) * (P[fun ω' ↦ ‖ξ 0 ω'‖ ^ 2 | ℱ 0]) ω +
      B * ((R n : ℝ)⁻¹ * ∑ r ∈ Finset.range (R n), L (2 ^ (r + 1) - 1) ω) := by
    filter_upwards [ae_all_iff.mpr fun p : ℕ × ℕ ↦ hf_nn p.1 p.2,
      ae_all_iff.mpr fun p : ℕ × ℕ ↦ hce_nn p.1 p.2,
      ae_all_iff.mpr fun n : {m : ℕ // max k₀ 2 ≤ m} ↦ hf0_bd n.1 n.2,
      ae_all_iff.mpr fun p : {q : ℕ × ℕ // N₀ ≤ q.1 ∧ max k₀ 1 ≤ q.2 ∧ q.2 < q.1} ↦
        hdyad_bd p.1.1 p.2.1 p.1.2 p.2.2.1 p.2.2.2,
      ae_all_iff.mpr fun p : ℕ × Fin k₀ ↦ hf_zero p.1 p.2.1 p.2.2] with
      ω hf_nnω hce_nnω hf0ω hdyadω hf_zω n hn
    have hn_ge2 : max k₀ 2 ≤ n := (max_le_max_left k₀ (le_max_right N₁ 2)).trans hn
    have hn2 : 2 ≤ n := (le_max_right k₀ 2).trans hn_ge2
    have hsplit : ∑ j ∈ Finset.range n, f n j ω ≤
        f n 0 ω + ∑ j ∈ Finset.Ico (max k₀ 1) n, f n j ω := by
      have hfil := (Finset.sum_filter_add_sum_filter_not (Finset.range n)
        (fun j ↦ max k₀ 1 ≤ j) (fun j ↦ f n j ω)).symm
      rw [show (Finset.range n).filter (fun j ↦ max k₀ 1 ≤ j) = Finset.Ico (max k₀ 1) n from by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega] at hfil
      have hsub : (Finset.range n).filter (fun j ↦ ¬max k₀ 1 ≤ j) ⊆ insert 0 (Finset.range k₀) :=
        fun j hj ↦ by
          have hjn := (Finset.mem_filter.mp hj).2
          rcases eq_or_ne j 0 with rfl | hj0
          · exact Finset.mem_insert_self 0 _
          · exact Finset.mem_insert_of_mem (Finset.mem_range.mpr (by omega))
      have hlo : ∑ j ∈ (Finset.range n).filter (fun j ↦ ¬max k₀ 1 ≤ j), f n j ω ≤ f n 0 ω := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hf_nnω (n, j)).trans ?_
        by_cases hk0 : 0 ∈ Finset.range k₀
        · rw [Finset.insert_eq_of_mem hk0]
          exact le_of_eq (Finset.sum_eq_single 0 (fun j hj _ ↦
            hf_zω (n, ⟨j, Finset.mem_range.mp hj⟩)) (fun h0 ↦ absurd hk0 h0))
        · rw [Finset.sum_insert hk0, Finset.sum_eq_zero fun j hj ↦
            hf_zω (n, ⟨j, Finset.mem_range.mp hj⟩), add_zero]
      linarith
    have hblock : ∀ r ∈ Finset.range (R n),
        ∑ j ∈ Finset.Ico (max k₀ 1) n with Nat.log 2 j = r, f n j ω ≤
          (2 * Cw ^ 2 / Real.log (n : ℝ)) * L (2 ^ (r + 1) - 1) ω := fun r _ ↦ by
      let m : ℕ := 2 ^ (r + 1) - 1
      have hsum_step : ∑ j ∈ Finset.Ico (max k₀ 1) n with Nat.log 2 j = r, f n j ω ≤
          ∑ j ∈ Finset.Ico (max k₀ 1) n with Nat.log 2 j = r,
            (2 * Cw ^ 2 / Real.log (n : ℝ)) * (((2 ^ (r + 1) : ℕ) : ℝ)⁻¹ *
              (P[fun ω' ↦ ‖ξ j ω'‖ ^ 2 * Set.indicator {ω'' |
                1 * Real.sqrt ((m : ℝ) + 1) ≤ ‖ξ j ω''‖} 1 ω' | ℱ j]) ω) :=
        Finset.sum_le_sum fun j hj ↦ by
          obtain ⟨hj_mem, hrj⟩ := Finset.mem_filter.mp hj
          obtain ⟨hj_lo, hjn⟩ := Finset.mem_Ico.mp hj_mem
          simpa only [m, hrj] using hdyadω ⟨(n, j), ⟨hn, hj_lo, hjn⟩⟩
      refine hsum_step.trans ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by positivity)
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))))
      have hsub : (Finset.Ico (max k₀ 1) n).filter (fun j ↦ Nat.log 2 j = r) ⊆
          Finset.range (2 ^ (r + 1)) := fun j hj ↦ by
        rw [Finset.mem_range, ← (Finset.mem_filter.mp hj).2]
        exact Nat.lt_pow_succ_log_self one_lt_two j
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
        hce_nnω (m, j)) (by positivity)).trans_eq ?_
      dsimp only [L, m]
      rw [← Nat.cast_add_one (2 ^ (r + 1) - 1), Nat.sub_add_cancel Nat.one_le_two_pow]
    have hfib : ∑ j ∈ Finset.Ico (max k₀ 1) n, f n j ω =
        ∑ r ∈ Finset.range (R n), ∑ j ∈ Finset.Ico (max k₀ 1) n with Nat.log 2 j = r, f n j ω :=
      (Finset.sum_fiberwise_of_maps_to (fun j hj ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.log_mono_right (Finset.mem_Ico.mp hj).2.le))) _).symm
    have hdyad_tot : ∑ j ∈ Finset.Ico (max k₀ 1) n, f n j ω ≤
        B * ((R n : ℝ)⁻¹ * ∑ r ∈ Finset.range (R n), L (2 ^ (r + 1) - 1) ω) := by
      have h1 : ∑ j ∈ Finset.Ico (max k₀ 1) n, f n j ω ≤
          (2 * Cw ^ 2 / Real.log (n : ℝ)) * ∑ r ∈ Finset.range (R n), L (2 ^ (r + 1) - 1) ω := by
        rw [hfib, Finset.mul_sum]; exact Finset.sum_le_sum hblock
      have hL_sum_nn : 0 ≤ ∑ r ∈ Finset.range (R n), L (2 ^ (r + 1) - 1) ω :=
        Finset.sum_nonneg fun r _ ↦ mul_nonneg (by positivity)
          (Finset.sum_nonneg fun j _ ↦ hce_nnω (2 ^ (r + 1) - 1, j))
      exact h1.trans
        ((mul_le_mul_of_nonneg_right (hR_bd n hn2) hL_sum_nn).trans_eq (mul_assoc _ _ _))
    linarith [hf0ω ⟨n, hn_ge2⟩]
  have hR_top : Tendsto R atTop atTop := tendsto_atTop_atTop.mpr fun K ↦
    ⟨2 ^ K, fun n hn ↦ (Nat.le_log_of_pow_le one_lt_two hn).trans (Nat.le_succ _)⟩
  have hdyad_top : Tendsto (fun r : ℕ ↦ 2 ^ (r + 1) - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun K ↦ ⟨K, fun r hr ↦ by
      have h1 : r + 1 ≤ 2 ^ (r + 1) := Nat.lt_pow_self one_lt_two |>.le
      omega⟩
  rcases hlind with h_ae | h_l1
  · have hsum_ae : ∀ᵐ ω ∂P,
        Tendsto (fun n ↦ ∑ j ∈ Finset.range n, f n j ω) atTop (𝓝 0) := by
      filter_upwards [hall_ae, h_ae 1 zero_lt_one,
        ae_all_iff.mpr fun p : ℕ × ℕ ↦ hf_nn p.1 p.2] with ω hbd hLω hfω
      have hterm0 : Tendsto (fun n : ℕ ↦ (Cw ^ 2 / Real.log (n : ℝ)) *
          (P[fun ω' ↦ ‖ξ 0 ω'‖ ^ 2 | ℱ 0]) ω) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_mul] using (hlog_top.inv_tendsto_atTop.const_mul (Cw ^ 2)).congr
          (fun n : ℕ ↦ (div_eq_mul_inv _ _).symm) |>.mul_const
            ((P[fun ω' ↦ ‖ξ 0 ω'‖ ^ 2 | ℱ 0]) ω)
      have hces : Tendsto (fun n : ℕ ↦ B * ((R n : ℝ)⁻¹ *
          ∑ r ∈ Finset.range (R n), L (2 ^ (r + 1) - 1) ω)) atTop (𝓝 0) := by
        have h := ((cesaro_avg_tendsto_zero (hLω.comp hdyad_top)).comp hR_top).const_mul B
        rw [mul_zero] at h
        exact h
      exact squeeze_zero' (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun j _ ↦ hfω (n, j))
        (eventually_ge_atTop N₀ |>.mono fun n hn ↦ hbd n hn)
        (by simpa only [add_zero] using hterm0.add hces)
    have hprob := tendstoInMeasure_of_tendsto_ae (fun n ↦ Finset.aestronglyMeasurable_fun_sum
      (Finset.range n) fun j _ ↦ stronglyMeasurable_condExp.aestronglyMeasurable.mono (ℱ.le j))
      hsum_ae
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
      ((tendstoInMeasure_iff_measureReal_norm.mp hprob) η hη)
    exact (show η ≤ _ from hω).trans (le_abs_self _ |>.trans_eq (by simp [f, Real.norm_eq_abs]))
  · have hL_int (m : ℕ) : Integrable (L m) P :=
      (integrable_finsetSum (Finset.range (m + 1)) fun _ _ ↦ integrable_condExp).const_mul _
    have hL_int_lim : Tendsto (fun m ↦ ∫ ω, L m ω ∂P) atTop (𝓝 0) :=
      (h_l1 1 zero_lt_one).congr fun m ↦
        integral_congr_ae ((hL_nn m).mono fun _ h ↦ abs_of_nonneg h)
    have hint_ces : Tendsto (fun n : ℕ ↦ B * ((R n : ℝ)⁻¹ *
        ∑ r ∈ Finset.range (R n), ∫ ω, L (2 ^ (r + 1) - 1) ω ∂P)) atTop (𝓝 0) := by
      have h := ((cesaro_avg_tendsto_zero (hL_int_lim.comp hdyad_top)).comp hR_top).const_mul B
      rw [mul_zero] at h
      exact h
    have hint0 : Tendsto (fun n : ℕ ↦ (Cw ^ 2 / Real.log (n : ℝ)) *
        ∫ ω, (P[fun ω' ↦ ‖ξ 0 ω'‖ ^ 2 | ℱ 0]) ω ∂P) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using (hlog_top.inv_tendsto_atTop.const_mul (Cw ^ 2)).congr
        (fun n : ℕ ↦ (div_eq_mul_inv _ _).symm) |>.mul_const
          (∫ ω, (P[fun ω' ↦ ‖ξ 0 ω'‖ ^ 2 | ℱ 0]) ω ∂P)
    have hf_sum_nn (n : ℕ) : ∀ᵐ ω ∂P, 0 ≤ ∑ j ∈ Finset.range n, f n j ω :=
      (ae_all_iff.mpr fun j : Fin n ↦ hf_nn n j.1).mono fun _ hω ↦
        Finset.sum_nonneg fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
    have hf_sum_int (n : ℕ) : Integrable (fun ω ↦ ∑ j ∈ Finset.range n, f n j ω) P :=
      integrable_finsetSum (Finset.range n) fun _ _ ↦ integrable_condExp
    have hint_sum_zero : Tendsto (fun n : ℕ ↦ ∫ ω, ∑ j ∈ Finset.range n, f n j ω ∂P) atTop
        (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun n ↦ integral_nonneg_of_ae (hf_sum_nn n))
        ((eventually_ge_atTop N₀).mono fun n hn ↦ ?_)
        (by simpa only [add_zero] using hint0.add hint_ces)
      have h1_int : Integrable (fun ω ↦ (Cw ^ 2 / Real.log (n : ℝ)) *
          (P[fun ω' ↦ ‖ξ 0 ω'‖ ^ 2 | ℱ 0]) ω) P := integrable_condExp.const_mul _
      have h2_int : Integrable (fun ω ↦ B * ((R n : ℝ)⁻¹ *
          ∑ r ∈ Finset.range (R n), L (2 ^ (r + 1) - 1) ω)) P :=
        ((integrable_finsetSum (Finset.range (R n)) fun r _ ↦
          hL_int (2 ^ (r + 1) - 1)).const_mul _).const_mul B
      refine (integral_mono_ae (hf_sum_int n) (h1_int.add h2_int)
        (hall_ae.mono fun ω hω ↦ hω n hn)).trans_eq ?_
      dsimp only [Pi.add_apply]
      rw [integral_add h1_int h2_int, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_finsetSum (Finset.range (R n)) fun r _ ↦ hL_int (2 ^ (r + 1) - 1)]
    exact squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ (le_div_iff₀' hη).mpr
      (mul_meas_ge_le_integral_of_nonneg (hf_sum_nn n) (hf_sum_int n) η))
      (by simpa only [zero_div] using hint_sum_zero.div_const η)

end CriticalIngredients

/-! ### 3. Critical-regime mixing central limit theorems -/

section CriticalCLTs

private lemma sa_critical_ae_split_tail {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d k₀ K₁ : ℕ} (hk₀K₁ : k₀ ≤ K₁) (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {A : E →L[ℝ] E} {lam : Fin d → ℝ} {h : E → E} {xStar : E} {θ ξ r : ℕ → Ω → E}
    (hdiag : ∀ (x : E) (i : Fin d), T (A x) i = (-lam i) * T x i)
    (hrec : ∀ᵐ ω ∂P, ∀ n,
      θ (n + 1) ω = θ n ω + (1 / ((n : ℝ) + 1)) • (h (θ n ω) + ξ n ω + r n ω)) :
    let sc : ℕ → ℝ := fun n ↦ Real.sqrt ((n : ℝ) / Real.log (n : ℝ))
    let Ξ : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n j ω ↦ if _ : k₀ ≤ j then
      WithLp.toLp 2 fun i ↦ sc n * (harmonicProd (lam i) (j + 1) n / ((j : ℝ) + 1)) * T (ξ j ω) i
      else 0
    ∀ᶠ n : ℕ in atTop, (fun ω ↦ sc n • T (θ n ω - xStar)) =ᵐ[P] fun ω ↦
      ((∑ j ∈ Finset.range n, if K₁ ≤ j then Ξ n j ω else 0) +
        (∑ j ∈ Finset.Ico k₀ K₁, Ξ n j ω)) +
      (WithLp.toLp 2 fun i : Fin d ↦ sc n * (harmonicProd (lam i) k₀ n * T (θ k₀ ω - xStar) i +
        ∑ j ∈ Finset.Ico k₀ n, harmonicProd (lam i) (j + 1) n *
          (T (r j ω + (h (θ j ω) - A (θ j ω - xStar))) i / ((j : ℝ) + 1)))) := by
  intro sc Ξ
  refine (eventually_ge_atTop K₁).mono fun n hn ↦ hrec.mono fun ω hω ↦ ?_
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hsum_tail : (∑ j ∈ Finset.range n, if K₁ ≤ j then Ξ n j ω else 0) i =
      ∑ j ∈ Finset.Ico K₁ n,
        sc n * (harmonicProd (lam i) (j + 1) n / ((j : ℝ) + 1)) * T (ξ j ω) i := by
    change (EuclideanSpace.proj (𝕜 := ℝ) i) _ = _
    rw [map_sum, ← Finset.sum_range_add_sum_Ico _ hn, Finset.sum_eq_zero (s := Finset.range K₁)
      fun j hj ↦ by simp [not_le.mpr (Finset.mem_range.mp hj)], zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ by
      have hjk : K₁ ≤ j := (Finset.mem_Ico.mp hj).1; simp [Ξ, hjk, hk₀K₁.trans hjk]
  have hsum_head : (∑ j ∈ Finset.Ico k₀ K₁, Ξ n j ω) i =
      ∑ j ∈ Finset.Ico k₀ K₁,
        sc n * (harmonicProd (lam i) (j + 1) n / ((j : ℝ) + 1)) * T (ξ j ω) i := by
    change (EuclideanSpace.proj (𝕜 := ℝ) i) _ = _
    rw [map_sum]; exact Finset.sum_congr rfl fun j hj ↦ by simp [Ξ, (Finset.mem_Ico.mp hj).1]
  have hsum_mda : (∑ j ∈ Finset.range n, if K₁ ≤ j then Ξ n j ω else 0) i +
      (∑ j ∈ Finset.Ico k₀ K₁, Ξ n j ω) i =
      ∑ j ∈ Finset.Ico k₀ n,
        sc n * (harmonicProd (lam i) (j + 1) n / ((j : ℝ) + 1)) * T (ξ j ω) i := by
    rw [hsum_tail, hsum_head, add_comm, Finset.sum_Ico_consecutive _ hk₀K₁ hn]
  rw [hsum_mda, sa_critical_coord_linearRec T hdiag hω (hk₀K₁.trans hn) i, mul_add,
    Finset.mul_sum, PiLp.toLp_apply]
  have hsplit : ∑ j ∈ Finset.Ico k₀ n, sc n * (harmonicProd (lam i) (j + 1) n *
        ((T (ξ j ω) i + T (r j ω + (h (θ j ω) - A (θ j ω - xStar))) i) / ((j : ℝ) + 1))) =
      ∑ j ∈ Finset.Ico k₀ n,
        sc n * (harmonicProd (lam i) (j + 1) n / ((j : ℝ) + 1)) * T (ξ j ω) i +
      ∑ j ∈ Finset.Ico k₀ n, sc n * (harmonicProd (lam i) (j + 1) n *
        (T (r j ω + (h (θ j ω) - A (θ j ω - xStar))) i / ((j : ℝ) + 1))) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, mul_add, Finset.mul_sum]; ring

private lemma sa_critical_cesaro_lind_of_moment {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E]
    {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → E} (hξ_L2 : ∀ n, MemLp (ξ n) 2 P)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hξ_mom : ∀ᵐ ω ∂P, ∃ M : ℝ, ∀ n, P[fun ω' ↦ ‖ξ n ω'‖ ^ (2 + δ₀) | ℱ n] ω ≤ M)
    (hξ_mom_int : ∀ n, Integrable (fun ω' ↦ ‖ξ n ω'‖ ^ (2 + δ₀)) P) :
    ∀ δ : ℝ, 0 < δ → ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ *
      ∑ j ∈ Finset.range (m + 1), (P[fun ω' ↦ ‖ξ j ω'‖ ^ 2 *
        Set.indicator {ω'' | δ * Real.sqrt ((m : ℝ) + 1) ≤ ‖ξ j ω''‖} 1 ω' | ℱ j]) ω)
      atTop (𝓝 0) := by
  intro δ hδ
  have hbd_mj : ∀ p : ℕ × ℕ, ∀ᵐ ω ∂P,
      (P[fun ω' ↦ ‖ξ p.2 ω'‖ ^ 2 *
        Set.indicator {ω'' | δ * Real.sqrt ((p.1 : ℝ) + 1) ≤ ‖ξ p.2 ω''‖} 1 ω' | ℱ p.2]) ω ≤
      (δ * Real.sqrt ((p.1 : ℝ) + 1)) ^ (-δ₀) *
        P[fun ω' ↦ ‖ξ p.2 ω'‖ ^ (2 + δ₀) | ℱ p.2] ω := fun ⟨m, j⟩ ↦ by
    let c : ℝ := (δ * Real.sqrt ((m : ℝ) + 1)) ^ (-δ₀)
    have hc_pos : 0 < δ * Real.sqrt ((m : ℝ) + 1) := mul_pos hδ (Real.sqrt_pos.mpr (by positivity))
    have hpt : (fun ω' ↦ ‖ξ j ω'‖ ^ 2 *
        Set.indicator {ω'' | δ * Real.sqrt ((m : ℝ) + 1) ≤ ‖ξ j ω''‖} 1 ω') ≤ᵐ[P]
        fun ω' ↦ c * ‖ξ j ω'‖ ^ (2 + δ₀) := .of_forall fun ω' ↦ by
      by_cases hω' : δ * Real.sqrt ((m : ℝ) + 1) ≤ ‖ξ j ω'‖
      · simp only [Set.mem_ofPred_eq, hω', Set.indicator_of_mem, Pi.one_apply, mul_one]
        have h1 : 1 ≤ c * ‖ξ j ω'‖ ^ δ₀ := by
          dsimp [c]
          rw [Real.rpow_neg hc_pos.le, ← div_eq_inv_mul,
            one_le_div (Real.rpow_pos_of_pos hc_pos δ₀)]
          exact Real.rpow_le_rpow hc_pos.le hω' hδ₀.le
        have hpow : ‖ξ j ω'‖ ^ 2 * ‖ξ j ω'‖ ^ δ₀ = ‖ξ j ω'‖ ^ (2 + δ₀) := by
          rw [← Real.rpow_natCast ‖ξ j ω'‖ 2, ← Real.rpow_add' (norm_nonneg _) (by positivity)]
          norm_num
        calc ‖ξ j ω'‖ ^ 2 ≤ ‖ξ j ω'‖ ^ 2 * (c * ‖ξ j ω'‖ ^ δ₀) :=
              (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
          _ = c * ‖ξ j ω'‖ ^ (2 + δ₀) := by rw [← hpow]; ring
      · simp only [Set.mem_ofPred_eq, hω', not_false_eq_true, Set.indicator_of_notMem, mul_zero]
        exact mul_nonneg (Real.rpow_nonneg hc_pos.le _) (Real.rpow_nonneg (norm_nonneg _) _)
    filter_upwards [condExp_mono (integrable_norm_sq_mul_indicator_le (hξ_L2 j) _)
        ((hξ_mom_int j).const_mul c) hpt,
      condExp_smul c (fun ω' ↦ ‖ξ j ω'‖ ^ (2 + δ₀)) (ℱ j)] with ω h1 h2
    simpa only [c, Pi.smul_apply, smul_eq_mul] using h1.trans_eq h2
  have hnn_mj : ∀ p : ℕ × ℕ, ∀ᵐ ω ∂P, 0 ≤ (P[fun ω' ↦ ‖ξ p.2 ω'‖ ^ 2 *
      Set.indicator {ω'' | δ * Real.sqrt ((p.1 : ℝ) + 1) ≤ ‖ξ p.2 ω''‖} 1 ω' | ℱ p.2]) ω :=
    fun _ ↦ condExp_nonneg (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
  filter_upwards [hξ_mom, ae_all_iff.mpr hbd_mj, ae_all_iff.mpr hnn_mj] with ω ⟨M, hM⟩ hle hnn
  have hlim : Tendsto (fun m : ℕ ↦ (δ * Real.sqrt ((m : ℝ) + 1)) ^ (-δ₀) * max M 0)
      atTop (𝓝 0) := by
    have htop : Tendsto (fun m : ℕ ↦ δ * Real.sqrt ((m : ℝ) + 1)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)).const_mul_atTop hδ
    simpa only [Function.comp_apply, zero_mul] using
      ((tendsto_rpow_neg_atTop hδ₀).comp htop).mul_const (max M 0)
  refine squeeze_zero (fun m ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hnn (m, j)))
    (fun m ↦ ?_) hlim
  have hm1 : 0 < (m : ℝ) + 1 := by positivity
  calc ((m : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.range (m + 1), (P[fun ω' ↦ ‖ξ j ω'‖ ^ 2 *
          Set.indicator {ω'' | δ * Real.sqrt ((m : ℝ) + 1) ≤ ‖ξ j ω''‖} 1 ω' | ℱ j]) ω
      ≤ ((m : ℝ) + 1)⁻¹ * ∑ _j ∈ Finset.range (m + 1),
          ((δ * Real.sqrt ((m : ℝ) + 1)) ^ (-δ₀) * max M 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ (hle (m, j)).trans
          (mul_le_mul_of_nonneg_left ((hM j).trans (le_max_left M 0)) (by positivity)))
          (by positivity)
    _ = (δ * Real.sqrt ((m : ℝ) + 1)) ^ (-δ₀) * max M 0 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        rw [← mul_assoc, inv_mul_cancel₀ hm1.ne', one_mul]

/-- **Critical-regime mixing stochastic approximation CLT (conditional-Lindeberg form)**: for a
harmonic-step recursion `θ (n + 1) = θ n + (n + 1)⁻¹ • (h (θ n) + ξ n + r n)` where `T`
diagonalizes `A` with eigenvalues `-lam i ≤ -1 / 2`, if the `(n / log n)`-rescaled predictable
covariance sums converge in `P`-probability to `criticalCovMatrix lam Γ`, the scaled array `Ξ`
satisfies the norm-level conditional Lindeberg condition, and the effective remainder has
`∑_{k < m} (r k + h (θ k) - A (θ k - xStar)) = o(√(m / log m))` a.e., then
`√(n / log n) • T (θ n - xStar)` converges mixing with respect to `m ≤ ⨆ n, ℱ n` to
`multivariateGaussian 0 (criticalCovMatrix lam Γ)`. -/
theorem tendstoMixing_sa_critical_of_condLindeberg {Ω Ω' E : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {d k₀ : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {A : E →L[ℝ] E} {lam : Fin d → ℝ} (hlam : ∀ i, 1 / 2 ≤ lam i)
    (hk₀ : ∀ i, 2 * |lam i| ≤ (k₀ : ℝ) + 1) {h : E → E} {xStar : E}
    {ℱ : Filtration ℕ mΩ} (hm : m ≤ ⨆ n, ℱ n) {θ ξ r : ℕ → Ω → E}
    {Γ : Matrix (Fin d) (Fin d) ℝ} {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hdiag : ∀ (x : E) (i : Fin d), T (A x) i = (-lam i) * T x i)
    (hrec : ∀ᵐ ω ∂P, ∀ n,
      θ (n + 1) ω = θ n ω + (1 / ((n : ℝ) + 1)) • (h (θ n ω) + ξ n ω + r n ω))
    (hθ_meas : ∀ n, AEMeasurable (θ n) P)
    (hξ_md : IsMartingaleDifference ξ ℱ P) (hξ_L2 : ∀ n, MemLp (ξ n) 2 P)
    (hΓ : Γ.PosSemidef)
    (hcov_prob : ∀ a b : Fin d, ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |((n : ℝ) / Real.log (n : ℝ)) * ∑ j ∈ Finset.Ico k₀ n,
        (harmonicProd (lam a) (j + 1) n / ((j : ℝ) + 1)) *
          (harmonicProd (lam b) (j + 1) n / ((j : ℝ) + 1)) *
            (P[fun ω' ↦ T (ξ j ω') a * T (ξ j ω') b | ℱ j]) ω -
        criticalCovMatrix lam Γ a b|}) atTop (𝓝 0))
    (hL : let Ξ : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n j ω ↦ if _ : k₀ ≤ j then
        WithLp.toLp 2 fun i ↦ Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) *
          (harmonicProd (lam i) (j + 1) n / ((j : ℝ) + 1)) * T (ξ j ω) i else 0
      ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P.real {ω | η ≤ ∑ j ∈ Finset.range n,
        (P[fun ω' ↦ ‖Ξ n j ω'‖ ^ 2 * Set.indicator {ω'' | ε < ‖Ξ n j ω''‖} 1 ω' | ℱ j]) ω})
        atTop (𝓝 0))
    (hr_meas : ∀ n, AEStronglyMeasurable (fun ω ↦ r n ω + (h (θ n ω) - A (θ n ω - xStar))) P)
    (hr_lim : ∀ᵐ ω ∂P,
      (fun m : ℕ ↦ ∑ k ∈ Finset.range m, (r k ω + (h (θ k ω) - A (θ k ω - xStar)))) =o[atTop]
        fun m : ℕ ↦ Real.sqrt ((m : ℝ) / Real.log (m : ℝ)))
    (hZ : HasLaw Z (multivariateGaussian 0 (criticalCovMatrix lam Γ)) P') :
    MeasureTheory.TendstoMixing
      (fun (n : ℕ) ω ↦ Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) • T (θ n ω - xStar))
      atTop Z m P P' := by
  classical
  have _ : FiniteDimensional ℝ E := T.toLinearEquiv.symm.finiteDimensional
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have _ : SecondCountableTopology E := T.toHomeomorph.isInducing.secondCountableTopology
  let sc : ℕ → ℝ := fun n ↦ Real.sqrt ((n : ℝ) / Real.log (n : ℝ))
  let Ξ : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n j ω ↦ if _ : k₀ ≤ j then
    WithLp.toLp 2 fun i ↦ sc n * (harmonicProd (lam i) (j + 1) n / ((j : ℝ) + 1)) * T (ξ j ω) i
    else 0
  suffices hK : ∀ K : ℕ, MeasureTheory.TendstoMixing
      (fun (n : ℕ) ω ↦ sc n • T (θ n ω - xStar)) atTop Z (ℱ K) P P' from
    (TendstoMixing.of_iSup_filtration hK).mono hm
  intro K
  let K₁ : ℕ := max k₀ K
  have hk₀K₁ : k₀ ≤ K₁ := le_max_left k₀ K
  let Ξ_tail : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n j ω ↦
    if K₁ ≤ j then Ξ n j ω else 0
  have hmda_tail : IsMartingaleDiffArray Ξ_tail (fun _ ↦ ℱ) (fun n ↦ n) (fun _ ↦ P) :=
    isMartingaleDiffArray_iff.mpr fun n j _ ↦ by
      by_cases hjk : K₁ ≤ j
      · have hkj : k₀ ≤ j := hk₀K₁.trans hjk
        let L := saCriticalStepCLM T fun i ↦ sc n * (harmonicProd (lam i) (j + 1) n / ((j : ℝ) + 1))
        rw [show Ξ_tail n j = L ∘ ξ j by
          ext ω i; simp [Ξ_tail, Ξ, hjk, hkj, L, saCriticalStepCLM_apply, mul_assoc]]
        exact ⟨L.continuous.comp_stronglyMeasurable (hξ_md.stronglyMeasurable_succ j),
          L.comp_memLp' (hξ_L2 j), L.integrable_comp (hξ_md.integrable j),
          (L.comp_condExp_comm (hξ_md.integrable j) (m := ℱ j)).symm.trans
            ((hξ_md.condExp_ae_eq_zero j).mono fun ω hω ↦ by simp [hω])⟩
      · rw [show Ξ_tail n j = 0 by ext ω; simp [Ξ_tail, hjk]]
        exact ⟨stronglyMeasurable_zero, MemLp.zero, integrable_zero _ _ _, by
          change P[(0 : Ω → EuclideanSpace ℝ (Fin d)) | ℱ j] =ᵐ[P] 0; rw [condExp_zero]⟩
  have hΞ_tail_zero : ∀ n, ∀ j < K₁, Ξ_tail n j = 0 := fun n j hj ↦ by
    ext ω; simp [Ξ_tail, not_le.mpr hj]
  have hwt_zero (i : Fin d) {j : ℕ} (hj : k₀ ≤ j) :
      Tendsto (fun n : ℕ ↦ sc n * (harmonicProd (lam i) (j + 1) n / ((j : ℝ) + 1)))
        atTop (𝓝 0) := by
    have hkj : 2 * |lam i| ≤ ((j + 1 : ℕ) : ℝ) + 1 :=
      (hk₀ i).trans (by exact_mod_cast (by omega : k₀ + 1 ≤ (j + 1) + 1))
    have h0 : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) *
        harmonicProd (lam i) (j + 1) n * ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (sa_critical_sqrt_mul_harmonicProd_zero (hlam i) hkj).mul_const ((j : ℝ) + 1)⁻¹
    exact h0.congr fun n ↦ by simp only [sc]; ring
  have hV_tail : ∀ a b : Fin d, ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤
      |∑ j ∈ Finset.range n,
        (P[fun ω' ↦ Ξ_tail n j ω' a * Ξ_tail n j ω' b | ℱ j]) ω -
        criticalCovMatrix lam Γ a b|}) atTop (𝓝 0) := by
    intro a b ε hε
    let headCov : ℕ → Ω → ℝ := fun n ω ↦ ∑ j ∈ Finset.Ico k₀ K₁,
      (sc n * (harmonicProd (lam a) (j + 1) n / ((j : ℝ) + 1))) *
        (sc n * (harmonicProd (lam b) (j + 1) n / ((j : ℝ) + 1))) *
          (P[fun ω' ↦ T (ξ j ω') a * T (ξ j ω') b | ℱ j]) ω
    have hheadCov_meas (n : ℕ) : AEStronglyMeasurable (headCov n) P :=
      Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
        (stronglyMeasurable_condExp.aestronglyMeasurable.mono (ℱ.le j)).const_mul _
    have hheadCov_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ headCov n ω) atTop (𝓝 0) := .of_forall fun ω ↦
      tendsto_finsetSum_zero (Finset.Ico k₀ K₁) fun j hj ↦ by
        simpa only [zero_mul] using
          ((hwt_zero a (Finset.mem_Ico.mp hj).1).mul
            (hwt_zero b (Finset.mem_Ico.mp hj).1)).mul_const _
    have hheadCov_prob : Tendsto (fun n ↦ P.real {ω | ε / 2 ≤ |headCov n ω|}) atTop (𝓝 0) :=
      ((tendstoInMeasure_iff_measureReal_norm.mp
        (tendstoInMeasure_of_tendsto_ae hheadCov_meas hheadCov_ae)) (ε / 2) (half_pos hε)).congr
        fun n ↦ by simp [Real.norm_eq_abs]
    let V_orig : ℕ → Ω → ℝ := fun n ω ↦ ((n : ℝ) / Real.log (n : ℝ)) * ∑ j ∈ Finset.Ico k₀ n,
      (harmonicProd (lam a) (j + 1) n / ((j : ℝ) + 1)) *
        (harmonicProd (lam b) (j + 1) n / ((j : ℝ) + 1)) *
          (P[fun ω' ↦ T (ξ j ω') a * T (ξ j ω') b | ℱ j]) ω
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      ((eventually_ge_atTop (max K₁ 2)).mono fun n hn ↦ ?_)
      (by simpa only [add_zero] using (hcov_prob a b (ε / 2) (half_pos hε)).add hheadCov_prob)
    have hK₁n : K₁ ≤ n := (le_max_left K₁ 2).trans hn
    have hn2 : 2 ≤ n := (le_max_right K₁ 2).trans hn
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hsq : sc n * sc n = (n : ℝ) / Real.log (n : ℝ) :=
      Real.mul_self_sqrt (div_nonneg (Nat.cast_nonneg n) hlog_nn)
    have hterm : ∀ j : Fin n,
        (P[fun ω' ↦ Ξ_tail n j.1 ω' a * Ξ_tail n j.1 ω' b | ℱ j.1]) =ᵐ[P]
        fun ω ↦ if K₁ ≤ j.1 then
          (sc n * (harmonicProd (lam a) (j.1 + 1) n / ((j.1 : ℝ) + 1))) *
            (sc n * (harmonicProd (lam b) (j.1 + 1) n / ((j.1 : ℝ) + 1))) *
              (P[fun ω' ↦ T (ξ j.1 ω') a * T (ξ j.1 ω') b | ℱ j.1]) ω else 0 := fun j ↦ by
      by_cases hjk : K₁ ≤ j.1
      · have hkj : k₀ ≤ j.1 := hk₀K₁.trans hjk
        let g := (sc n * (harmonicProd (lam a) (j.1 + 1) n / ((j.1 : ℝ) + 1))) *
          (sc n * (harmonicProd (lam b) (j.1 + 1) n / ((j.1 : ℝ) + 1)))
        rw [show (fun ω' ↦ Ξ_tail n j.1 ω' a * Ξ_tail n j.1 ω' b) =
            g • fun ω' ↦ T (ξ j.1 ω') a * T (ξ j.1 ω') b by
          ext ω'; simp [Ξ_tail, Ξ, hjk, hkj, g]; ring]
        filter_upwards [condExp_smul g (fun ω' ↦ T (ξ j.1 ω') a * T (ξ j.1 ω') b) (ℱ j.1)]
          with ω hω
        simpa [g, hjk] using hω
      · rw [show (fun ω' ↦ Ξ_tail n j.1 ω' a * Ξ_tail n j.1 ω' b) = 0 by
          ext ω'; simp [Ξ_tail, hjk], condExp_zero]
        exact .of_forall fun ω ↦ by simp [hjk]
    have hae : (fun ω ↦ ∑ j ∈ Finset.range n,
        (P[fun ω' ↦ Ξ_tail n j ω' a * Ξ_tail n j ω' b | ℱ j]) ω) =ᵐ[P]
        fun ω ↦ V_orig n ω - headCov n ω := by
      filter_upwards [eventually_all.mpr hterm] with ω hω
      have h1 : ∑ j ∈ Finset.range n,
          (P[fun ω' ↦ Ξ_tail n j ω' a * Ξ_tail n j ω' b | ℱ j]) ω =
          ∑ j ∈ Finset.Ico K₁ n,
            (sc n * (harmonicProd (lam a) (j + 1) n / ((j : ℝ) + 1))) *
              (sc n * (harmonicProd (lam b) (j + 1) n / ((j : ℝ) + 1))) *
                (P[fun ω' ↦ T (ξ j ω') a * T (ξ j ω') b | ℱ j]) ω := by
        have h1_eq : ∑ j ∈ Finset.range n,
            (P[fun ω' ↦ Ξ_tail n j ω' a * Ξ_tail n j ω' b | ℱ j]) ω =
            ∑ j ∈ Finset.range n, if K₁ ≤ j then
              (sc n * (harmonicProd (lam a) (j + 1) n / ((j : ℝ) + 1))) *
                (sc n * (harmonicProd (lam b) (j + 1) n / ((j : ℝ) + 1))) *
                  (P[fun ω' ↦ T (ξ j ω') a * T (ξ j ω') b | ℱ j]) ω else 0 :=
          Finset.sum_congr rfl fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
        rw [h1_eq, ← Finset.sum_range_add_sum_Ico _ hK₁n,
          Finset.sum_eq_zero (s := Finset.range K₁) fun j hj ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (Finset.mem_range.mp hj)),
          zero_add]
        exact Finset.sum_congr rfl fun j hj ↦
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mp hj).1 h
      have h2 : V_orig n ω = headCov n ω +
          ∑ j ∈ Finset.Ico K₁ n,
            (sc n * (harmonicProd (lam a) (j + 1) n / ((j : ℝ) + 1))) *
              (sc n * (harmonicProd (lam b) (j + 1) n / ((j : ℝ) + 1))) *
                (P[fun ω' ↦ T (ξ j ω') a * T (ξ j ω') b | ℱ j]) ω := by
        dsimp only [V_orig, headCov]
        rw [Finset.mul_sum, ← Finset.sum_Ico_consecutive _ hk₀K₁ hK₁n]
        congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ by rw [← hsq]; ring
      linarith
    have hsub : {ω | ε ≤ |∑ j ∈ Finset.range n,
        (P[fun ω' ↦ Ξ_tail n j ω' a * Ξ_tail n j ω' b | ℱ j]) ω -
          criticalCovMatrix lam Γ a b|} ≤ᵐ[P]
        ({ω | ε / 2 ≤ |V_orig n ω - criticalCovMatrix lam Γ a b|} ∪
          {ω | ε / 2 ≤ |headCov n ω|}) := by
      filter_upwards [hae] with ω hω hle
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      have htri : |V_orig n ω - headCov n ω - criticalCovMatrix lam Γ a b| ≤
          |V_orig n ω - criticalCovMatrix lam Γ a b| + |headCov n ω| :=
        (show V_orig n ω - headCov n ω - criticalCovMatrix lam Γ a b =
          (V_orig n ω - criticalCovMatrix lam Γ a b) - headCov n ω by ring) ▸ abs_sub _ _
      rw [hω] at hle
      linarith [hnot.1, hnot.2]
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
      (measureReal_union_le _ _)
  have hL_tail : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P.real {ω | η ≤
      ∑ j ∈ Finset.range n, (P[fun ω' ↦ ‖Ξ_tail n j ω'‖ ^ 2 *
        Set.indicator {ω'' | ε < ‖Ξ_tail n j ω''‖} 1 ω' | ℱ j]) ω}) atTop (𝓝 0) := by
    intro ε hε η hη
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (hL ε hε η hη)
    have hterm : ∀ j : Fin n,
        (P[fun ω' ↦ ‖Ξ_tail n j.1 ω'‖ ^ 2 *
          Set.indicator {ω'' | ε < ‖Ξ_tail n j.1 ω''‖} 1 ω' | ℱ j.1]) ≤ᵐ[P]
        P[fun ω' ↦ ‖Ξ n j.1 ω'‖ ^ 2 *
          Set.indicator {ω'' | ε < ‖Ξ n j.1 ω''‖} 1 ω' | ℱ j.1] := fun j ↦ by
      by_cases hjk : K₁ ≤ j.1
      · exact Eventually.of_forall fun ω ↦ by simp [Ξ_tail, hjk]
      · have h0 : (fun ω' ↦ ‖Ξ_tail n j.1 ω'‖ ^ 2 *
            Set.indicator {ω'' | ε < ‖Ξ_tail n j.1 ω''‖} 1 ω') = 0 := by
          ext ω'; simp [Ξ_tail, hjk]
        rw [h0, condExp_zero]
        exact condExp_nonneg (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
    have hsub : {ω | η ≤ ∑ j ∈ Finset.range n, (P[fun ω' ↦ ‖Ξ_tail n j ω'‖ ^ 2 *
        Set.indicator {ω'' | ε < ‖Ξ_tail n j ω''‖} 1 ω' | ℱ j]) ω} ≤ᵐ[P]
        {ω | η ≤ ∑ j ∈ Finset.range n, (P[fun ω' ↦ ‖Ξ n j ω'‖ ^ 2 *
        Set.indicator {ω'' | ε < ‖Ξ n j ω''‖} 1 ω' | ℱ j]) ω} :=
      (eventually_all.mpr hterm).mono fun ω hω hle ↦ by
        simp only [Set.mem_ofPred_eq] at hle ⊢
        exact hle.trans (Finset.sum_le_sum fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩)
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have hclt := hmda_tail.tendstoMixing_sum_multivariate_of_condLindeberg_from hΞ_tail_zero
    (fun _ ↦ ℱ.mono (le_max_right k₀ K)) (criticalCovMatrix_posSemidef lam hΓ) hV_tail hL_tail hZ
  let headFn : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω ↦ ∑ j ∈ Finset.Ico k₀ K₁, Ξ n j ω
  have hhead_meas (n : ℕ) : AEMeasurable (headFn n) P :=
    Finset.aemeasurable_fun_sum (Finset.Ico k₀ K₁) fun j hj ↦ by
      have hkj : k₀ ≤ j := (Finset.mem_Ico.mp hj).1
      let L := saCriticalStepCLM T fun i ↦ sc n * (harmonicProd (lam i) (j + 1) n / ((j : ℝ) + 1))
      rw [show Ξ n j = L ∘ ξ j by ext ω i; simp [Ξ, hkj, L, saCriticalStepCLM_apply, mul_assoc]]
      exact (L.comp_memLp' (hξ_L2 j)).aestronglyMeasurable.aemeasurable
  have hhead_prob : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P.real {ω | δ ≤ ‖headFn n ω‖}) atTop (𝓝 0) :=
    fun δ hδ ↦ by
      have hhead_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ headFn n ω) atTop (𝓝 0) := .of_forall fun ω ↦
        tendsto_finsetSum_zero (Finset.Ico k₀ K₁) fun j hj ↦ by
          have hkj : k₀ ≤ j := (Finset.mem_Ico.mp hj).1
          have hpi : Tendsto (fun n : ℕ ↦ fun i : Fin d ↦
              sc n * (harmonicProd (lam i) (j + 1) n / ((j : ℝ) + 1)) * T (ξ j ω) i)
              atTop (𝓝 0) := tendsto_pi_nhds.mpr fun i ↦ by
            simpa only [zero_mul, Pi.zero_apply] using (hwt_zero i hkj).mul_const (T (ξ j ω) i)
          exact ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).continuousAt.tendsto.comp hpi).congr
            fun n ↦ by ext i; simp [Ξ, hkj]
      exact ((tendstoInMeasure_iff_measureReal_norm.mp
        (tendstoInMeasure_of_tendsto_ae (fun n ↦ (hhead_meas n).aestronglyMeasurable)
          hhead_ae)) δ hδ).congr fun n ↦ by simp
  let remFn : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω ↦ WithLp.toLp 2 fun i : Fin d ↦
    sc n * (harmonicProd (lam i) k₀ n * T (θ k₀ ω - xStar) i + ∑ j ∈ Finset.Ico k₀ n,
      harmonicProd (lam i) (j + 1) n * (T (r j ω + (h (θ j ω) - A (θ j ω - xStar))) i /
        ((j : ℝ) + 1)))
  have hrem_meas (n : ℕ) : AEMeasurable (remFn n) P := by
    refine (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ ?_)
    have hp := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp T.continuous
    exact ((hp.measurable.comp_aemeasurable ((hθ_meas k₀).sub_const xStar)).const_mul _ |>.add
      (Finset.aemeasurable_fun_sum (Finset.Ico k₀ n) fun j _ ↦
        (((hp.comp_aestronglyMeasurable (hr_meas j)).aemeasurable).div_const _).const_mul
          _)).const_mul _
  have hsplit := sa_critical_ae_split_tail hk₀K₁ (xStar := xStar) T hdiag hrec
  exact ((hclt.add_of_tendstoInMeasure_zero hhead_meas hhead_prob).add_of_tendstoInMeasure_zero
    hrem_meas (sa_critical_rem_prob T hlam hk₀ (hθ_meas k₀) hr_meas hr_lim)).congr_ae
    (hsplit.mono fun n hn ↦ hn.symm) fun n ↦
      (T.continuous.measurable.comp_aemeasurable ((hθ_meas n).sub_const xStar)).const_smul (sc n)

private lemma sa_critical_hw_of_cesaro {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d k₀ : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {lam : Fin d → ℝ}
    (hlam : ∀ i, 1 / 2 ≤ lam i) (hk₀ : ∀ i, 2 * |lam i| ≤ (k₀ : ℝ) + 1)
    {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → E}
    {Γ : Matrix (Fin d) (Fin d) ℝ}
    (hcov :
      (∀ a b : Fin d, ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ *
        ∑ j ∈ Finset.range (m + 1), (P[fun ω' ↦ T (ξ j ω') a * T (ξ j ω') b | ℱ j]) ω)
        atTop (𝓝 (Γ a b))) ∨
      (∀ a b : Fin d, Tendsto (fun m : ℕ ↦ ∫ ω, |((m : ℝ) + 1)⁻¹ *
        ∑ j ∈ Finset.range (m + 1), (P[fun ω' ↦ T (ξ j ω') a * T (ξ j ω') b | ℱ j]) ω -
          Γ a b| ∂P) atTop (𝓝 0))) :
    ∀ a b : Fin d, ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |((n : ℝ) / Real.log (n : ℝ)) * ∑ j ∈ Finset.Ico k₀ n,
        (harmonicProd (lam a) (j + 1) n / ((j : ℝ) + 1)) *
          (harmonicProd (lam b) (j + 1) n / ((j : ℝ) + 1)) *
            (P[fun ω' ↦ T (ξ j ω') a * T (ξ j ω') b | ℱ j]) ω -
        criticalCovMatrix lam Γ a b|}) atTop (𝓝 0) := by
  intro a b
  rw [criticalCovMatrix_apply]
  rcases hcov with h_ae | h_l1
  · exact sa_critical_cov_prob_of_ae (hlam a) (hlam b) (hk₀ a) (hk₀ b)
      (fun j ↦ stronglyMeasurable_condExp.aestronglyMeasurable.mono (ℱ.le j)) (h_ae a b)
  · exact sa_critical_cov_prob_of_l1 (hlam a) (hlam b) (hk₀ a) (hk₀ b)
      (fun _ ↦ integrable_condExp) (h_l1 a b)

/-- **Critical-regime mixing stochastic approximation CLT (Cesàro Lindeberg form)**: combines
`ProbabilityTheory.sa_critical_condLindeberg_of_cesaro`,
`ProbabilityTheory.sa_critical_cov_prob_of_ae`/`l1`, and
`ProbabilityTheory.tendstoMixing_sa_critical_of_condLindeberg`. -/
theorem tendstoMixing_sa_critical_of_cesaro {Ω Ω' E : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {d : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {A : E →L[ℝ] E} {lam : Fin d → ℝ} (hlam : ∀ i, 1 / 2 ≤ lam i) {h : E → E} {xStar : E}
    {ℱ : Filtration ℕ mΩ} (hm : m ≤ ⨆ n, ℱ n) {θ ξ r : ℕ → Ω → E}
    {Γ : Matrix (Fin d) (Fin d) ℝ} {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hdiag : ∀ (x : E) (i : Fin d), T (A x) i = (-lam i) * T x i)
    (hrec : ∀ᵐ ω ∂P, ∀ n,
      θ (n + 1) ω = θ n ω + (1 / ((n : ℝ) + 1)) • (h (θ n ω) + ξ n ω + r n ω))
    (hθ_meas : ∀ n, AEMeasurable (θ n) P)
    (hξ_md : IsMartingaleDifference ξ ℱ P) (hξ_L2 : ∀ n, MemLp (ξ n) 2 P)
    (hlind :
      (∀ δ : ℝ, 0 < δ → ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ *
        ∑ j ∈ Finset.range (m + 1), (P[fun ω' ↦ ‖ξ j ω'‖ ^ 2 *
          Set.indicator {ω'' | δ * Real.sqrt ((m : ℝ) + 1) ≤ ‖ξ j ω''‖} 1 ω' | ℱ j]) ω)
        atTop (𝓝 0)) ∨
      (∀ δ : ℝ, 0 < δ → Tendsto (fun m : ℕ ↦ ∫ ω, |((m : ℝ) + 1)⁻¹ *
        ∑ j ∈ Finset.range (m + 1), (P[fun ω' ↦ ‖ξ j ω'‖ ^ 2 *
          Set.indicator {ω'' | δ * Real.sqrt ((m : ℝ) + 1) ≤ ‖ξ j ω''‖} 1 ω' | ℱ j]) ω| ∂P)
        atTop (𝓝 0)))
    (hΓ : Γ.PosSemidef)
    (hcov :
      (∀ a b : Fin d, ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ *
        ∑ j ∈ Finset.range (m + 1), (P[fun ω' ↦ T (ξ j ω') a * T (ξ j ω') b | ℱ j]) ω)
        atTop (𝓝 (Γ a b))) ∨
      (∀ a b : Fin d, Tendsto (fun m : ℕ ↦ ∫ ω, |((m : ℝ) + 1)⁻¹ *
        ∑ j ∈ Finset.range (m + 1), (P[fun ω' ↦ T (ξ j ω') a * T (ξ j ω') b | ℱ j]) ω -
          Γ a b| ∂P) atTop (𝓝 0)))
    (hr_meas : ∀ n, AEStronglyMeasurable (fun ω ↦ r n ω + (h (θ n ω) - A (θ n ω - xStar))) P)
    (hr_lim : ∀ᵐ ω ∂P,
      (fun m : ℕ ↦ ∑ k ∈ Finset.range m, (r k ω + (h (θ k ω) - A (θ k ω - xStar)))) =o[atTop]
        fun m : ℕ ↦ Real.sqrt ((m : ℝ) / Real.log (m : ℝ)))
    (hZ : HasLaw Z (multivariateGaussian 0 (criticalCovMatrix lam Γ)) P') :
    MeasureTheory.TendstoMixing
      (fun (n : ℕ) ω ↦ Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) • T (θ n ω - xStar))
      atTop Z m P P' := by
  obtain ⟨k₀, hk₀⟩ := sa_choose_k0 lam
  exact tendstoMixing_sa_critical_of_condLindeberg T hlam hk₀ hm hdiag hrec hθ_meas hξ_md hξ_L2
    hΓ (sa_critical_hw_of_cesaro T hlam hk₀ hcov)
    (sa_critical_condLindeberg_of_cesaro hξ_L2 T hlam hk₀ hlind) hr_meas hr_lim hZ

/-- **Critical-regime mixing stochastic approximation CLT (`(2 + δ₀)`-moment form)**: under
`1 / 2 ≤ lam i`, bounded conditional `(2 + δ₀)`-th moments, a.s. or `L¹` Cesàro conditional
covariance convergence to `Γ`, and `∑_{k < m} r_eff k = o(√(m / log m))` a.e.,
`√(n / log n) • T (θ n - xStar)` converges mixing with respect to `m ≤ ⨆ n, ℱ n` to
`multivariateGaussian 0 (criticalCovMatrix lam Γ)`. -/
theorem tendstoMixing_sa_critical {Ω Ω' E : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {d : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {A : E →L[ℝ] E} {lam : Fin d → ℝ} (hlam : ∀ i, 1 / 2 ≤ lam i) {h : E → E} {xStar : E}
    {ℱ : Filtration ℕ mΩ} (hm : m ≤ ⨆ n, ℱ n) {θ ξ r : ℕ → Ω → E}
    {Γ : Matrix (Fin d) (Fin d) ℝ} {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hdiag : ∀ (x : E) (i : Fin d), T (A x) i = (-lam i) * T x i)
    (hrec : ∀ᵐ ω ∂P, ∀ n,
      θ (n + 1) ω = θ n ω + (1 / ((n : ℝ) + 1)) • (h (θ n ω) + ξ n ω + r n ω))
    (hθ_meas : ∀ n, AEMeasurable (θ n) P)
    (hξ_md : IsMartingaleDifference ξ ℱ P) (hξ_L2 : ∀ n, MemLp (ξ n) 2 P)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hξ_mom : ∀ᵐ ω ∂P, ∃ M : ℝ, ∀ n, P[fun ω' ↦ ‖ξ n ω'‖ ^ (2 + δ₀) | ℱ n] ω ≤ M)
    (hξ_mom_int : ∀ n, Integrable (fun ω' ↦ ‖ξ n ω'‖ ^ (2 + δ₀)) P)
    (hΓ : Γ.PosSemidef)
    (hcov :
      (∀ a b : Fin d, ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ *
        ∑ j ∈ Finset.range (m + 1), (P[fun ω' ↦ T (ξ j ω') a * T (ξ j ω') b | ℱ j]) ω)
        atTop (𝓝 (Γ a b))) ∨
      (∀ a b : Fin d, Tendsto (fun m : ℕ ↦ ∫ ω, |((m : ℝ) + 1)⁻¹ *
        ∑ j ∈ Finset.range (m + 1), (P[fun ω' ↦ T (ξ j ω') a * T (ξ j ω') b | ℱ j]) ω -
          Γ a b| ∂P) atTop (𝓝 0)))
    (hr_meas : ∀ n, AEStronglyMeasurable (fun ω ↦ r n ω + (h (θ n ω) - A (θ n ω - xStar))) P)
    (hr_lim : ∀ᵐ ω ∂P,
      (fun m : ℕ ↦ ∑ k ∈ Finset.range m, (r k ω + (h (θ k ω) - A (θ k ω - xStar)))) =o[atTop]
        fun m : ℕ ↦ Real.sqrt ((m : ℝ) / Real.log (m : ℝ)))
    (hZ : HasLaw Z (multivariateGaussian 0 (criticalCovMatrix lam Γ)) P') :
    MeasureTheory.TendstoMixing
      (fun (n : ℕ) ω ↦ Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) • T (θ n ω - xStar))
      atTop Z m P P' :=
  tendstoMixing_sa_critical_of_cesaro T hlam hm hdiag hrec hθ_meas hξ_md hξ_L2
    (Or.inl (sa_critical_cesaro_lind_of_moment hξ_L2 hδ₀ hξ_mom hξ_mom_int)) hΓ hcov hr_meas
    hr_lim hZ

/-- **Affine critical-regime mixing stochastic approximation CLT**: specialization of
`ProbabilityTheory.tendstoMixing_sa_critical_of_cesaro` to affine drift `h x = A x + b` with
`A xStar + b = 0`. -/
theorem tendstoMixing_sa_critical_of_affine {Ω Ω' E : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {d : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {A : E →L[ℝ] E} {lam : Fin d → ℝ} (hlam : ∀ i, 1 / 2 ≤ lam i) {h : E → E} {b xStar : E}
    (hh : ∀ x, h x = A x + b) (hxStar : A xStar + b = 0)
    {ℱ : Filtration ℕ mΩ} (hm : m ≤ ⨆ n, ℱ n) {θ ξ r : ℕ → Ω → E}
    {Γ : Matrix (Fin d) (Fin d) ℝ} {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hdiag : ∀ (x : E) (i : Fin d), T (A x) i = (-lam i) * T x i)
    (hrec : ∀ᵐ ω ∂P, ∀ n,
      θ (n + 1) ω = θ n ω + (1 / ((n : ℝ) + 1)) • (h (θ n ω) + ξ n ω + r n ω))
    (hθ_meas : ∀ n, AEMeasurable (θ n) P)
    (hξ_md : IsMartingaleDifference ξ ℱ P) (hξ_L2 : ∀ n, MemLp (ξ n) 2 P)
    (hlind :
      (∀ δ : ℝ, 0 < δ → ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ *
        ∑ j ∈ Finset.range (m + 1), (P[fun ω' ↦ ‖ξ j ω'‖ ^ 2 *
          Set.indicator {ω'' | δ * Real.sqrt ((m : ℝ) + 1) ≤ ‖ξ j ω''‖} 1 ω' | ℱ j]) ω)
        atTop (𝓝 0)) ∨
      (∀ δ : ℝ, 0 < δ → Tendsto (fun m : ℕ ↦ ∫ ω, |((m : ℝ) + 1)⁻¹ *
        ∑ j ∈ Finset.range (m + 1), (P[fun ω' ↦ ‖ξ j ω'‖ ^ 2 *
          Set.indicator {ω'' | δ * Real.sqrt ((m : ℝ) + 1) ≤ ‖ξ j ω''‖} 1 ω' | ℱ j]) ω| ∂P)
        atTop (𝓝 0)))
    (hΓ : Γ.PosSemidef)
    (hcov :
      (∀ a b : Fin d, ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ *
        ∑ j ∈ Finset.range (m + 1), (P[fun ω' ↦ T (ξ j ω') a * T (ξ j ω') b | ℱ j]) ω)
        atTop (𝓝 (Γ a b))) ∨
      (∀ a b : Fin d, Tendsto (fun m : ℕ ↦ ∫ ω, |((m : ℝ) + 1)⁻¹ *
        ∑ j ∈ Finset.range (m + 1), (P[fun ω' ↦ T (ξ j ω') a * T (ξ j ω') b | ℱ j]) ω -
          Γ a b| ∂P) atTop (𝓝 0)))
    (hr_meas : ∀ n, AEStronglyMeasurable (r n) P)
    (hr_lim : ∀ᵐ ω ∂P, (fun m : ℕ ↦ ∑ k ∈ Finset.range m, r k ω) =o[atTop]
      fun m : ℕ ↦ Real.sqrt ((m : ℝ) / Real.log (m : ℝ)))
    (hZ : HasLaw Z (multivariateGaussian 0 (criticalCovMatrix lam Γ)) P') :
    MeasureTheory.TendstoMixing
      (fun (n : ℕ) ω ↦ Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) • T (θ n ω - xStar))
      atTop Z m P P' := by
  have heff (n : ℕ) (ω : Ω) : r n ω + (h (θ n ω) - A (θ n ω - xStar)) = r n ω := by
    have h0 : h (θ n ω) - A (θ n ω - xStar) = 0 := by
      calc h (θ n ω) - A (θ n ω - xStar) = (A (θ n ω) + b) - (A (θ n ω) - A xStar) := by
            rw [hh, map_sub]
        _ = A xStar + b := by abel
        _ = 0 := hxStar
    rw [h0, add_zero]
  exact tendstoMixing_sa_critical_of_cesaro T hlam hm hdiag hrec hθ_meas hξ_md hξ_L2 hlind hΓ
    hcov (fun n ↦ by simpa only [heff] using hr_meas n)
    (hr_lim.mono fun ω hω ↦ by simpa only [heff] using hω) hZ

/-- **Linear critical-regime mixing stochastic approximation CLT**: specialization of
`ProbabilityTheory.tendstoMixing_sa_critical_of_affine` to `h = A` and `xStar = 0`. -/
theorem tendstoMixing_sa_critical_linear {Ω Ω' E : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {d : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {A : E →L[ℝ] E} {lam : Fin d → ℝ} (hlam : ∀ i, 1 / 2 ≤ lam i) {h : E → E}
    (hh : ∀ x, h x = A x) {ℱ : Filtration ℕ mΩ} (hm : m ≤ ⨆ n, ℱ n) {θ ξ r : ℕ → Ω → E}
    {Γ : Matrix (Fin d) (Fin d) ℝ} {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hdiag : ∀ (x : E) (i : Fin d), T (A x) i = (-lam i) * T x i)
    (hrec : ∀ᵐ ω ∂P, ∀ n,
      θ (n + 1) ω = θ n ω + (1 / ((n : ℝ) + 1)) • (h (θ n ω) + ξ n ω + r n ω))
    (hθ_meas : ∀ n, AEMeasurable (θ n) P)
    (hξ_md : IsMartingaleDifference ξ ℱ P) (hξ_L2 : ∀ n, MemLp (ξ n) 2 P)
    (hlind :
      (∀ δ : ℝ, 0 < δ → ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ *
        ∑ j ∈ Finset.range (m + 1), (P[fun ω' ↦ ‖ξ j ω'‖ ^ 2 *
          Set.indicator {ω'' | δ * Real.sqrt ((m : ℝ) + 1) ≤ ‖ξ j ω''‖} 1 ω' | ℱ j]) ω)
        atTop (𝓝 0)) ∨
      (∀ δ : ℝ, 0 < δ → Tendsto (fun m : ℕ ↦ ∫ ω, |((m : ℝ) + 1)⁻¹ *
        ∑ j ∈ Finset.range (m + 1), (P[fun ω' ↦ ‖ξ j ω'‖ ^ 2 *
          Set.indicator {ω'' | δ * Real.sqrt ((m : ℝ) + 1) ≤ ‖ξ j ω''‖} 1 ω' | ℱ j]) ω| ∂P)
        atTop (𝓝 0)))
    (hΓ : Γ.PosSemidef)
    (hcov :
      (∀ a b : Fin d, ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ *
        ∑ j ∈ Finset.range (m + 1), (P[fun ω' ↦ T (ξ j ω') a * T (ξ j ω') b | ℱ j]) ω)
        atTop (𝓝 (Γ a b))) ∨
      (∀ a b : Fin d, Tendsto (fun m : ℕ ↦ ∫ ω, |((m : ℝ) + 1)⁻¹ *
        ∑ j ∈ Finset.range (m + 1), (P[fun ω' ↦ T (ξ j ω') a * T (ξ j ω') b | ℱ j]) ω -
          Γ a b| ∂P) atTop (𝓝 0)))
    (hr_meas : ∀ n, AEStronglyMeasurable (r n) P)
    (hr_lim : ∀ᵐ ω ∂P, (fun m : ℕ ↦ ∑ k ∈ Finset.range m, r k ω) =o[atTop]
      fun m : ℕ ↦ Real.sqrt ((m : ℝ) / Real.log (m : ℝ)))
    (hZ : HasLaw Z (multivariateGaussian 0 (criticalCovMatrix lam Γ)) P') :
    MeasureTheory.TendstoMixing
      (fun (n : ℕ) ω ↦ Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) • T (θ n ω))
      atTop Z m P P' := by
  simpa only [sub_zero] using tendstoMixing_sa_critical_of_affine T hlam
    (b := 0) (xStar := 0) (fun x ↦ by simp [hh x]) (by simp) hm hdiag hrec hθ_meas hξ_md hξ_L2
    hlind hΓ hcov hr_meas hr_lim hZ

end CriticalCLTs

/-! ### 4. Concrete critical-regime Rademacher witness -/

/-- **Concrete one-dimensional critical Rademacher witness (`λ = 1 / 2`)**: on the infinite
Rademacher product probability space `(ℕ → ℝ, P)`, the harmonic linear recursion
`θ (n + 1) ω = θ n ω + (n + 1)⁻¹ • (-(1 / 2) * θ n ω + ω n)` starting from `θ 0 ω = 1`
converges mixing with respect to `⨆ n, ℱ n` under `√(n / log n)` scaling to `N(0, I₁)`. -/
theorem exists_sa_critical_witness :
    ∃ (P : ProbabilityMeasure (ℕ → ℝ)) (ℱ : Filtration ℕ inferInstance)
      (θ ξ : ℕ → (ℕ → ℝ) → ℝ),
      IsMartingaleDifference ξ ℱ (P : Measure (ℕ → ℝ)) ∧
      (∀ n, MemLp (ξ n) 2 (P : Measure (ℕ → ℝ))) ∧
      (∀ ω, θ 0 ω = 1) ∧
      (∀ n ω, θ (n + 1) ω =
        θ n ω + (1 / ((n : ℝ) + 1)) • (-(1 / 2 : ℝ) * θ n ω + ξ n ω)) ∧
      MeasureTheory.TendstoMixing
        (fun (n : ℕ) ω ↦ Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) •
          ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
            (EuclideanSpace.equiv (Fin 1) ℝ).symm) (θ n ω))
        atTop (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        (⨆ n, ℱ n) (P : Measure (ℕ → ℝ))
        (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  let P0 : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
    { seq := fun n ↦ cylinderEvents (Set.Iio n)
      mono' := fun _ _ hij ↦ cylinderEvents_mono (Set.Iio_subset_Iio hij)
      le' := fun _ ↦ cylinderEvents_le_pi }
  let ξ : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  let θ : ℕ → (ℕ → ℝ) → ℝ := Nat.rec (fun _ ↦ (1 : ℝ))
    fun n prev ω ↦ prev ω + (1 / ((n : ℝ) + 1)) • (-(1 / 2 : ℝ) * prev ω + ξ n ω)
  have hξ_pm : ∀ n, ∀ᵐ ω ∂P0, ξ n ω = 1 ∨ ξ n ω = -1 := fun n ↦
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (Measure.infinitePi_map_eval (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) n)
  have hξ_norm : ∀ n, ∀ᵐ ω ∂P0, ‖ξ n ω‖ = 1 := fun n ↦
    (hξ_pm n).mono fun ω hω ↦ by rcases hω with h | h <;> simp [h]
  have hξ_L2 : ∀ n, MemLp (ξ n) 2 P0 := fun n ↦
    MemLp.of_bound (measurable_pi_apply n).aestronglyMeasurable 1
      ((hξ_norm n).mono fun ω hω ↦ hω.le)
  have hξ_int0 : ∀ n, ∫ ω, ξ n ω ∂P0 = 0 := fun n ↦ by
    have hmap : Measure.map (ξ n) P0 = TauCeti.Probability.rademacherMeasure :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) n
    have hint := integral_map (μ := P0) (φ := ξ n) (measurable_pi_apply n).aemeasurable
      measurable_id.aestronglyMeasurable
    simp only [id_eq, hmap, TauCeti.Probability.integral_id_rademacherMeasure] at hint
    exact hint.symm
  have hξ_md : IsMartingaleDifference ξ ℱ P0 := by
    refine isMartingaleDifference_iff.mpr
      ⟨fun n ↦ (measurable_cylinderEvent_apply (X := fun _ : ℕ ↦ ℝ)
        (Set.mem_Iio.mpr (Nat.lt_succ_self n))).stronglyMeasurable,
      fun n ↦ (hξ_L2 n).integrable one_le_two, fun n ↦ ?_⟩
    have hind_all : iIndep (fun i ↦ (inferInstance : MeasurableSpace ℝ).comap (ξ i)) P0 :=
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
        fun _ ↦ measurable_id).iIndep
    have hind : Indep ((inferInstance : MeasurableSpace ℝ).comap (ξ n)) (ℱ n) P0 := by
      have hdisj : Disjoint ({n} : Set ℕ) (Set.Iio n) :=
        Set.disjoint_singleton_left.mpr (lt_irrefl n)
      have hsup := indep_iSup_of_disjoint
        (m := fun i ↦ (inferInstance : MeasurableSpace ℝ).comap (ξ i))
        (fun i ↦ (measurable_pi_apply i : Measurable (ξ i)).comap_le) hind_all hdisj
      rwa [_root_.iSup_singleton] at hsup
    have hm1 := (measurable_pi_apply n : Measurable (ξ n)).comap_le
    have hmeas1 : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ).comap (ξ n)] (ξ n) :=
      (Measurable.of_comap_le (m₁ := (inferInstance : MeasurableSpace ℝ).comap (ξ n))
        le_rfl).stronglyMeasurable
    filter_upwards [condExp_indep_eq hm1 (ℱ.le n) hmeas1 hind] with ω hω
    simpa [hξ_int0 n] using hω
  have hθ_meas : ∀ n, AEMeasurable (θ n) P0 := fun n ↦ by
    have hm : ∀ k, Measurable (θ k) := fun k ↦ by
      induction k with
      | zero => exact measurable_const
      | succ m ih =>
        exact ih.add (((ih.const_mul (-(1 / 2 : ℝ))).add (measurable_pi_apply m)).const_smul
          (1 / ((m : ℝ) + 1)))
    exact (hm n).aemeasurable
  let T : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
      (EuclideanSpace.equiv (Fin 1) ℝ).symm
  let A : ℝ →L[ℝ] ℝ := -(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let lam : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let Γ : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hcov_mat : criticalCovMatrix lam Γ = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [criticalCovMatrix_apply, lam, Γ, Matrix.one_apply_eq, and_self, ↓reduceIte]
  have hmom_ae : ∀ n, (fun ω' ↦ ‖ξ n ω'‖ ^ (2 + (1 : ℝ))) =ᵐ[P0] fun _ ↦ (1 : ℝ) := fun n ↦
    (hξ_norm n).mono fun ω hω ↦ by simp [hω]
  have hmom_ce : ∀ᵐ ω ∂P0, ∃ M : ℝ, ∀ n, P0[fun ω' ↦ ‖ξ n ω'‖ ^ (2 + (1 : ℝ)) | ℱ n] ω ≤ M := by
    have hce : ∀ n, P0[fun ω' ↦ ‖ξ n ω'‖ ^ (2 + (1 : ℝ)) | ℱ n] =ᵐ[P0] fun _ ↦ (1 : ℝ) :=
      fun n ↦ (condExp_congr_ae (hmom_ae n)).trans (by rw [condExp_const (ℱ.le n) (1 : ℝ)])
    exact (ae_all_iff.mpr hce).mono fun ω hω ↦ ⟨1, fun n ↦ (hω n).le⟩
  have hcov_ae : ∀ a b : Fin 1, ∀ᵐ ω ∂P0, Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ *
      ∑ j ∈ Finset.range (m + 1), (P0[fun ω' ↦ T (ξ j ω') a * T (ξ j ω') b | ℱ j]) ω)
      atTop (𝓝 (Γ a b)) := by
    intro a b; obtain rfl : a = 0 := Subsingleton.elim a 0
    obtain rfl : b = 0 := Subsingleton.elim b 0
    have hsq1 : ∀ n, (fun ω' ↦ T (ξ n ω') 0 * T (ξ n ω') 0) =ᵐ[P0] fun _ ↦ (1 : ℝ) := fun n ↦
      (hξ_pm n).mono fun ω hω ↦ by
        dsimp only; rw [show T (ξ n ω) 0 = ξ n ω by simp [T]]
        rcases hω with h | h <;> norm_num [h]
    have hce : ∀ n, P0[fun ω' ↦ T (ξ n ω') 0 * T (ξ n ω') 0 | ℱ n] =ᵐ[P0] fun _ ↦ (1 : ℝ) :=
      fun n ↦ (condExp_congr_ae (hsq1 n)).trans (by rw [condExp_const (ℱ.le n) (1 : ℝ)])
    filter_upwards [ae_all_iff.mpr hce] with ω hω
    refine tendsto_const_nhds.congr fun m ↦ ?_
    have hsum1 : ∑ j ∈ Finset.range (m + 1),
        (P0[fun ω' ↦ T (ξ j ω') 0 * T (ξ j ω') 0 | ℱ j]) ω = ((m : ℝ) + 1) := by
      simp [Finset.sum_congr rfl fun j _ ↦ hω j]
    rw [hsum1, inv_mul_cancel₀ (by positivity)]
    simp [Γ]
  have hlaw_id : HasLaw (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (multivariateGaussian 0 (criticalCovMatrix lam Γ))
      (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [hcov_mat]; exact ⟨aemeasurable_id, Measure.map_id⟩
  refine ⟨⟨P0, inferInstance⟩, ℱ, θ, ξ, hξ_md, hξ_L2, fun _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩
  have hΓ_psd : Γ.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    Matrix.isHermitian_one fun x ↦ by
      simpa [Γ, dotProduct, Matrix.mulVec] using mul_self_nonneg (x 0)
  change MeasureTheory.TendstoMixing
    (fun (n : ℕ) ω ↦ Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) • T (θ n ω))
    atTop (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (⨆ n, ℱ n) P0 (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
  simpa only [sub_zero] using tendstoMixing_sa_critical T (A := A) (lam := lam)
    (fun _ ↦ le_rfl : ∀ _ : Fin 1, 1 / 2 ≤ (1 / 2 : ℝ)) (h := A) (xStar := 0) le_rfl
    (r := fun _ _ ↦ 0) (fun x i ↦ by simp [T, A, lam, neg_mul])
    (ae_of_all _ fun ω n ↦ by simp [θ, A])
    hθ_meas hξ_md hξ_L2 zero_lt_one hmom_ce
    (fun n ↦ (integrable_const (1 : ℝ)).congr (hmom_ae n).symm)
    hΓ_psd (Or.inl hcov_ae)
    (fun _ ↦ by simp only [zero_add, sub_zero, sub_self]; exact aestronglyMeasurable_zero)
    (ae_of_all _ fun _ ↦ by simp) hlaw_id

end ProbabilityTheory
