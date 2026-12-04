module

public import PaperLib.Dynamics.Billiard.CorrelationDecay.Basic
public import Mathlib.Probability.Independence.InfinitePi

import PaperLib.Dynamics.Billiard.CorrelationDecay.BernoulliShift

/-!
# Gaussian Shift Central Limit Theorem and Non-Vacuity Witnesses

This module constructs the stationary one-sided Gaussian shift model on $\mathbb{N} \to \mathbb{R}$
and establishes `[Nontrivial]` positive (non-vacuity) and negative (non-tautology) existential
witnesses for all statistical correlation-decay and Central Limit Theorem predicates:

- The product Gaussian probability measure `Dynamics.iidGaussianMeasure`, the one-sided shift
  `Dynamics.gaussianShift` (`Dynamics.measurePreserving_gaussianShift`,
  `Dynamics.not_gaussianShift_ae_eq_id`), and the zero-coordinate observable
  `Dynamics.gaussianCoordZero`, proving `Dynamics.hasCentralLimitTheorem_gaussianShift` for every
  asymptotic standard deviation $\sigma > 0$.
- Non-vacuity and non-tautology existential witnesses
  (`Dynamics.exists_nontrivial_isHolderObservable`,
  `Dynamics.not_isHolderObservable_gaussianReal_id`,
  `Dynamics.exists_nontrivial_not_isHolderObservable`,
  `Dynamics.exists_nontrivial_hasPairCorrelationDecay`,
  `Dynamics.exists_nontrivial_not_hasPairCorrelationDecay`,
  `Dynamics.exists_nontrivial_hasExponentialDecayOfCorrelations`,
  `Dynamics.exists_nontrivial_not_hasExponentialDecayOfCorrelations`,
  `Dynamics.exists_nontrivial_hasCentralLimitTheorem`,
  `Dynamics.exists_nontrivial_not_hasCentralLimitTheorem`).

## Main declarations

- `Dynamics.iidGaussianMeasure`, `Dynamics.gaussianShift`,
  `Dynamics.measurePreserving_gaussianShift`, `Dynamics.not_gaussianShift_ae_eq_id`,
  `Dynamics.gaussianCoordZero`, `Dynamics.hasCentralLimitTheorem_gaussianShift`: stationary i.i.d.
  Gaussian shift model satisfying the Central Limit Theorem for every $\sigma > 0$.
- `Dynamics.not_isHolderObservable_gaussianReal_id`,
  `Dynamics.exists_nontrivial_isHolderObservable`,
  `Dynamics.exists_nontrivial_not_isHolderObservable`,
  `Dynamics.exists_nontrivial_hasPairCorrelationDecay`,
  `Dynamics.exists_nontrivial_not_hasPairCorrelationDecay`,
  `Dynamics.exists_nontrivial_hasExponentialDecayOfCorrelations`,
  `Dynamics.exists_nontrivial_not_hasExponentialDecayOfCorrelations`,
  `Dynamics.exists_nontrivial_hasCentralLimitTheorem`,
  `Dynamics.exists_nontrivial_not_hasCentralLimitTheorem`: `[Nontrivial]` non-vacuity and
  non-tautology witnesses for all correlation-decay and Central Limit Theorem predicates.
-/

@[expose] public section

namespace Dynamics

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Dynamics

section GaussianShiftWitness

/-- Product Gaussian probability measure $\bigotimes_{k \in \mathbb{N}} \mathcal{N}(0, v)$ on
$\mathbb{N} \to \mathbb{R}$. -/
noncomputable def iidGaussianMeasure (v : ℝ≥0) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 v

/-- Definitional product-measure formula for `Dynamics.iidGaussianMeasure`. -/
lemma iidGaussianMeasure_def (v : ℝ≥0) :
    iidGaussianMeasure v = Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 v := rfl

/-- For every variance parameter $v \in \mathbb{R}_{\ge 0}$, `Dynamics.iidGaussianMeasure` at $v$
is a probability measure on $\mathbb{N} \to \mathbb{R}$. -/
scoped instance instIsProbabilityMeasureIidGaussianMeasure (v : ℝ≥0) :
    IsProbabilityMeasure (iidGaussianMeasure v) := by
  rw [iidGaussianMeasure_def]
  infer_instance

/-- One-sided shift $\sigma(\omega)_k = \omega_{k+1}$ on the real sequence space
$\mathbb{N} \to \mathbb{R}$. -/
def gaussianShift (ω : ℕ → ℝ) : ℕ → ℝ := fun k ↦ ω (k + 1)

/-- Definitional function formula for `Dynamics.gaussianShift`. -/
lemma gaussianShift_def (ω : ℕ → ℝ) : gaussianShift ω = fun k ↦ ω (k + 1) := rfl

/-- Coordinatewise evaluation of `Dynamics.gaussianShift`. -/
@[simp, grind =]
lemma gaussianShift_apply (ω : ℕ → ℝ) (k : ℕ) : gaussianShift ω k = ω (k + 1) := rfl

/-- Coordinatewise evaluation of the $n$-th iterate of `Dynamics.gaussianShift`. -/
@[simp, grind =]
lemma gaussianShift_iterate_apply (n : ℕ) (ω : ℕ → ℝ) (k : ℕ) :
    gaussianShift^[n] ω k = ω (k + n) := by
  induction n generalizing ω with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih]
    simp [gaussianShift_apply, Nat.add_assoc]

/-- The one-sided shift `Dynamics.gaussianShift` preserves `Dynamics.iidGaussianMeasure` at $v$ for
every $v \ge 0$. -/
theorem measurePreserving_gaussianShift (v : ℝ≥0) :
    MeasurePreserving gaussianShift (iidGaussianMeasure v) (iidGaussianMeasure v) where
  measurable := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1)
  map_eq := by
    rw [iidGaussianMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective

/-- For any positive variance $v \ne 0$, `Dynamics.gaussianShift` is not almost everywhere equal to
the identity under `Dynamics.iidGaussianMeasure` at $v$. -/
theorem not_gaussianShift_ae_eq_id {v : ℝ≥0} (hv : v ≠ 0) :
    ¬ (gaussianShift =ᵐ[iidGaussianMeasure v] (id : (ℕ → ℝ) → ℕ → ℝ)) := by
  intro hae
  let t : ℕ → Set ℝ := fun i ↦ if i = 0 then Set.Iic 0 else Set.Ici 1
  let S : Set (ℕ → ℝ) := (({0, 1} : Finset ℕ) : Set ℕ).pi t
  have hsub : S ⊆ {ω : ℕ → ℝ | ¬ gaussianShift ω = id ω} := by
    intro ω hω heq
    have h0 : ω 0 ∈ Set.Iic (0 : ℝ) := by simpa [S, t] using hω 0 (by simp)
    have h1 : ω 1 ∈ Set.Ici (1 : ℝ) := by simpa [S, t] using hω 1 (by simp)
    have hshift : ω 1 = ω 0 := congr_fun heq 0
    linarith [mem_Iic.mp h0, mem_Ici.mp h1]
  have hnull : iidGaussianMeasure v S = 0 := measure_mono_null hsub (ae_iff.mp hae)
  have ht : ∀ i, MeasurableSet (t i) := fun i ↦ by
    dsimp only [t]
    split_ifs
    · exact measurableSet_Iic
    · exact measurableSet_Ici
  rw [iidGaussianMeasure_def, Measure.infinitePi_pi _ (fun i _ ↦ ht i)] at hnull
  simp only [Finset.prod_pair zero_ne_one, t, ↓reduceIte, one_ne_zero, mul_eq_zero] at hnull
  exact hnull.elim
    (fun h ↦ (by simp : volume (Set.Iic (0 : ℝ)) ≠ 0) (gaussianReal_absolutelyContinuous' 0 hv h))
    (fun h ↦ (by simp : volume (Set.Ici (1 : ℝ)) ≠ 0) (gaussianReal_absolutelyContinuous' 0 hv h))

/-- Zero-coordinate projection observable $\omega \mapsto \omega_0$ on
$\mathbb{N} \to \mathbb{R}$. -/
def gaussianCoordZero (ω : ℕ → ℝ) : ℝ := ω 0

/-- Pointwise evaluation of `Dynamics.gaussianCoordZero`. -/
@[simp, grind =]
lemma gaussianCoordZero_apply (ω : ℕ → ℝ) : gaussianCoordZero ω = ω 0 := rfl

private lemma integrable_gaussianCoordZero (v : ℝ≥0) :
    Integrable gaussianCoordZero (iidGaussianMeasure v) := by
  have hmap := Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 v) 0
  have hid : Integrable (id : ℝ → ℝ) ((iidGaussianMeasure v).map (fun ω : ℕ → ℝ ↦ ω 0)) := by
    rw [iidGaussianMeasure_def, hmap]
    exact (memLp_id_gaussianReal 1).integrable le_rfl
  exact hid.comp_measurable (measurable_pi_apply 0)

private lemma integral_gaussianCoordZero_eq_zero (v : ℝ≥0) :
    ∫ ω, gaussianCoordZero ω ∂iidGaussianMeasure v = 0 := by
  have hmap := Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 v) 0
  have hid : AEStronglyMeasurable (fun x : ℝ ↦ x)
      ((iidGaussianMeasure v).map (fun ω : ℕ → ℝ ↦ ω 0)) := by
    rw [iidGaussianMeasure_def, hmap]; exact measurable_id.aestronglyMeasurable
  have heq : ∫ ω, gaussianCoordZero ω ∂iidGaussianMeasure v =
      ∫ x, x ∂((iidGaussianMeasure v).map (fun ω : ℕ → ℝ ↦ ω 0)) := by
    rw [integral_map (measurable_pi_apply 0).aemeasurable hid]; rfl
  rw [heq, iidGaussianMeasure_def, hmap, integral_id_gaussianReal]

private lemma hasLaw_sum_iidGaussianMeasure (v : ℝ≥0) (n : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.range n, ω k)
      (gaussianReal 0 (n • v)) (iidGaussianMeasure v) := by
  induction n with
  | zero => exact ⟨by fun_prop, by simp⟩
  | succ m ih =>
    have hind : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) (iidGaussianMeasure v) :=
      iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
    have hfin := hind.indepFun_finset (Finset.range m) {m} (by simp) fun i ↦ measurable_pi_apply i
    have hcomp : IndepFun (fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.range m, ω k) (fun ω ↦ ω m)
        (iidGaussianMeasure v) := by
      have h1 : (fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.range m, ω k) =
          (fun f : (i : Finset.range m) → ℝ ↦ ∑ i, f i) ∘
            (fun (ω : ℕ → ℝ) (i : Finset.range m) ↦ ω i) := by
        ext ω; simp [Finset.univ_eq_attach, Finset.sum_attach]
      have h2 : (fun ω : ℕ → ℝ ↦ ω m) =
          (fun f : (i : ({m} : Finset ℕ)) → ℝ ↦ f ⟨m, by simp⟩) ∘
            (fun (ω : ℕ → ℝ) (i : ({m} : Finset ℕ)) ↦ ω i) := rfl
      rw [h1, h2]
      exact hfin.comp (by fun_prop) (measurable_pi_apply _)
    have hm : HasLaw (fun ω : ℕ → ℝ ↦ ω m) (gaussianReal 0 v) (iidGaussianMeasure v) :=
      ⟨(measurable_pi_apply m).aemeasurable,
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 v) m⟩
    refine ⟨by fun_prop, ?_⟩
    have hadd := gaussianReal_add_gaussianReal_of_indepFun hcomp ih hm
    have hfun : (fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.range (m + 1), ω k) =
        (fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.range m, ω k) + (fun ω : ℕ → ℝ ↦ ω m) := by
      ext ω; simp [Finset.sum_range_succ]
    rw [hfun, hadd, zero_add, succ_nsmul]

private lemma map_standardizedBirkhoffSum_iidGaussianMeasure {σ : ℝ} (hσ : 0 < σ) {n : ℕ}
    (hn : 1 ≤ n) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    (iidGaussianMeasure v).map
      (fun ω : ℕ → ℝ ↦
        centeredBirkhoffSum gaussianShift (iidGaussianMeasure v)
          gaussianCoordZero n ω / (σ * Real.sqrt n)) = gaussianReal 0 1 := by
  intro v
  have hbirk : (fun ω : ℕ → ℝ ↦
      centeredBirkhoffSum gaussianShift (iidGaussianMeasure v) gaussianCoordZero n ω /
        (σ * Real.sqrt n)) =
      (fun x : ℝ ↦ (σ * Real.sqrt n)⁻¹ * x) ∘ (fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.range n, ω k) := by
    ext ω
    rw [Function.comp_apply, centeredBirkhoffSum_def, integral_gaussianCoordZero_eq_zero v,
      div_eq_inv_mul]
    simp [birkhoffSum]
  have hm_sum : Measurable (fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.range n, ω k) := by fun_prop
  rw [hbirk, ← Measure.map_map (by fun_prop) hm_sum,
    (hasLaw_sum_iidGaussianMeasure v n).map_eq, gaussianReal_map_const_mul]
  congr 1
  · ring
  · ext
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hv_coe : (v : ℝ) = σ ^ 2 := rfl
    have hnsmul : ((n • v : ℝ≥0) : ℝ) = (n : ℝ) * σ ^ 2 := by
      rw [NNReal.coe_nsmul, hv_coe, nsmul_eq_mul]
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, hnsmul, mul_pow, inv_pow,
      Real.sq_sqrt hn_pos.le]
    have hne : σ ^ 2 * (n : ℝ) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hσ.ne') hn_pos.ne'
    rw [mul_comm (n : ℝ) (σ ^ 2), inv_mul_cancel₀ hne]

/-- For every $\sigma > 0$, the stationary one-sided Gaussian shift on $(\mathbb{N} \to
\mathbb{R}, \bigotimes_{k \in \mathbb{N}} \mathcal{N}(0, \sigma^2))$ with coordinate observable
`Dynamics.gaussianCoordZero` satisfies `Dynamics.HasCentralLimitTheorem` with asymptotic standard
deviation $\sigma$. -/
theorem hasCentralLimitTheorem_gaussianShift {σ : ℝ} (hσ : 0 < σ) :
    HasCentralLimitTheorem gaussianShift
      (iidGaussianMeasure ⟨σ ^ 2, sq_nonneg σ⟩) gaussianCoordZero σ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  refine ⟨instIsProbabilityMeasureIidGaussianMeasure v, measurePreserving_gaussianShift v, hσ,
    integrable_gaussianCoordZero v, fun z ↦ ?_⟩
  have hev : (fun _ : ℕ ↦ cdf (gaussianReal 0 1) z) =ᶠ[atTop]
      fun n : ℕ ↦ (iidGaussianMeasure v).real
        {ω : ℕ → ℝ |
          centeredBirkhoffSum gaussianShift (iidGaussianMeasure v) gaussianCoordZero n ω /
            (σ * Real.sqrt n) ≤ z} := by
    rw [EventuallyEq, eventually_atTop]
    refine ⟨1, fun n hn ↦ ?_⟩
    have hm_norm : Measurable (fun ω : ℕ → ℝ ↦
        centeredBirkhoffSum gaussianShift (iidGaussianMeasure v) gaussianCoordZero n ω /
          (σ * Real.sqrt n)) := by
      have hfn : (fun ω : ℕ → ℝ ↦
          centeredBirkhoffSum gaussianShift (iidGaussianMeasure v) gaussianCoordZero n ω /
            (σ * Real.sqrt n)) =
          fun ω ↦ (∑ k ∈ Finset.range n,
            (ω k - ∫ y, gaussianCoordZero y ∂iidGaussianMeasure v)) / (σ * Real.sqrt n) := by
        ext ω; simp [birkhoffSum]
      rw [hfn]
      exact (Finset.measurable_sum (Finset.range n) fun k _ ↦
        (measurable_pi_apply k).sub measurable_const).div measurable_const
    have hpre : {ω : ℕ → ℝ |
        centeredBirkhoffSum gaussianShift (iidGaussianMeasure v) gaussianCoordZero n ω /
          (σ * Real.sqrt n) ≤ z} =
        (fun ω : ℕ → ℝ ↦
          centeredBirkhoffSum gaussianShift (iidGaussianMeasure v) gaussianCoordZero n ω /
            (σ * Real.sqrt n)) ⁻¹' Set.Iic z := rfl
    symm
    rw [hpre, measureReal_def, ← Measure.map_apply hm_norm measurableSet_Iic,
      map_standardizedBirkhoffSum_iidGaussianMeasure hσ hn, ← measureReal_def, ← cdf_eq_real]
  exact tendsto_const_nhds.congr' hev

end GaussianShiftWitness

section ExistentialWitnesses

open scoped PiCountable

attribute [local instance] cantorMetricSpace

/-- Non-vacuity witness: on a nontrivial metric probability space, there exists a non-constant,
non-a.e.-zero observable satisfying `Dynamics.IsHolderObservable`. -/
theorem exists_nontrivial_isHolderObservable :
    ∃ (X : Type) (_ : Nontrivial X) (_ : MeasurableSpace X) (_ : PseudoMetricSpace X)
      (ν : Measure X) (_ : IsProbabilityMeasure ν) (f : X → ℝ),
      (∃ x y : X, f x ≠ f y) ∧ ¬ (f =ᵐ[ν] 0) ∧ IsHolderObservable ν 1 f := by
  refine ⟨ℕ → Fin 2, inferInstance, inferInstance, inferInstance, fairBernoulliMeasure,
    inferInstance, spinObservable, ⟨fun _ ↦ 0, fun _ ↦ 1, by norm_num [spinObservable_apply]⟩, ?_,
    isHolderObservable_spinObservable zero_lt_one⟩
  intro hae
  have hsq : (fun ω ↦ spinObservable ω * spinObservable ω) =ᵐ[fairBernoulliMeasure]
      (fun _ : ℕ → Fin 2 ↦ (0 : ℝ)) := by
    filter_upwards [hae] with ω hω
    have h0 : spinObservable ω = 0 := hω
    rw [h0, mul_zero]
  have hmul : ∀ ω : ℕ → Fin 2, spinObservable ω * spinObservable ω = 1 := fun ω ↦ by
    rw [spinObservable_apply]; split_ifs <;> norm_num
  have hint1 : ∫ ω, spinObservable ω * spinObservable ω ∂fairBernoulliMeasure = 1 := by
    simp_rw [hmul]
    rw [integral_const, probReal_univ, one_smul]
  have hint0 : ∫ ω, spinObservable ω * spinObservable ω ∂fairBernoulliMeasure = 0 := by
    rw [integral_congr_ae hsq]; simp
  linarith

/-- On $\mathbb{R}$ equipped with `ProbabilityTheory.gaussianReal 0 1`, the unbounded identity map
does not satisfy `Dynamics.IsHolderObservable` at exponent $1$. -/
theorem not_isHolderObservable_gaussianReal_id :
    ¬ IsHolderObservable (gaussianReal 0 1) 1 (id : ℝ → ℝ) := by
  intro hf
  obtain ⟨B, hB0, hB⟩ := hf.exists_abs_le
  have hlt : B < |id (B + 1)| := by
    simp only [id_eq, abs_of_pos (by linarith : 0 < B + 1)]
    linarith
  linarith [hB (B + 1)]

/-- Non-tautology witness: on a nontrivial metric probability space ($\mathbb{R}$ with standard
Gaussian measure), there exists a measurable function not satisfying
`Dynamics.IsHolderObservable`. -/
theorem exists_nontrivial_not_isHolderObservable :
    ∃ (X : Type) (_ : Nontrivial X) (_ : MeasurableSpace X) (_ : PseudoMetricSpace X)
      (ν : Measure X) (_ : IsProbabilityMeasure ν) (f : X → ℝ),
      ¬ IsHolderObservable ν 1 f :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, gaussianReal 0 1, inferInstance, id,
    not_isHolderObservable_gaussianReal_id⟩

/-- Non-vacuity witness: on a nontrivial metric probability space, there exist a
measure-preserving, non-a.e.-identity map and non-constant $1$-Hölder observables satisfying
`Dynamics.HasPairCorrelationDecay` at rate $1 / 2 \in (0, 1)$. -/
theorem exists_nontrivial_hasPairCorrelationDecay :
    ∃ (X : Type) (_ : Nontrivial X) (_ : MeasurableSpace X) (_ : PseudoMetricSpace X)
      (F : X → X) (ν : Measure X) (_ : IsProbabilityMeasure ν)
      (_ : MeasurePreserving F ν ν) (_ : ¬ (F =ᵐ[ν] id)) (f g : X → ℝ),
      IsHolderObservable ν 1 f ∧ IsHolderObservable ν 1 g ∧
        (∃ x y : X, f x ≠ f y) ∧ HasPairCorrelationDecay F ν (1 / 2) f g := by
  have hspin : IsHolderObservable fairBernoulliMeasure 1 spinObservable :=
    isHolderObservable_spinObservable zero_lt_one
  obtain ⟨Bf, hBf0, hfB⟩ := hspin.exists_abs_le
  obtain ⟨Hg, hHg0, hgH⟩ := hspin.exists_holder_bound
  refine ⟨ℕ → Fin 2, inferInstance, inferInstance, inferInstance, bernoulliShift,
    fairBernoulliMeasure, inferInstance, measurePreserving_bernoulliShift,
    not_bernoulliShift_ae_eq_id, spinObservable, spinObservable, hspin, hspin,
    ⟨fun _ ↦ 0, fun _ ↦ 1, by norm_num [spinObservable_apply]⟩,
    inferInstance, measurePreserving_bernoulliShift, Bf * Hg, mul_nonneg hBf0 hHg0, fun n ↦ ?_⟩
  simpa using billiardCorrelation_bernoulliShift_le zero_lt_one hBf0 hHg0
    hspin.aestronglyMeasurable hspin.aestronglyMeasurable hfB hgH n

/-- Non-tautology witness: on a nontrivial metric probability space, there exist a
measure-preserving, non-a.e.-identity map and $1$-Hölder observables not satisfying
`Dynamics.HasPairCorrelationDecay` at rate $1 / 2$. -/
theorem exists_nontrivial_not_hasPairCorrelationDecay :
    ∃ (X : Type) (_ : Nontrivial X) (_ : MeasurableSpace X) (_ : PseudoMetricSpace X)
      (F : X → X) (ν : Measure X) (_ : IsProbabilityMeasure ν)
      (_ : MeasurePreserving F ν ν) (_ : ¬ (F =ᵐ[ν] id)) (f g : X → ℝ),
      IsHolderObservable ν 1 f ∧ IsHolderObservable ν 1 g ∧
        ¬ HasPairCorrelationDecay F ν (1 / 2) f g :=
  ⟨ℕ → Fin 2, inferInstance, inferInstance, inferInstance, cantorBitFlip, fairBernoulliMeasure,
    inferInstance, measurePreserving_cantorBitFlip, not_cantorBitFlip_ae_eq_id,
    spinObservable, spinObservable, isHolderObservable_spinObservable zero_lt_one,
    isHolderObservable_spinObservable zero_lt_one,
    not_hasPairCorrelationDecay_cantorBitFlip (by norm_num) (by norm_num)⟩

/-- Non-vacuity witness: there exists a nontrivial metric probability space with a
measure-preserving, non-a.e.-identity transformation satisfying
`Dynamics.HasExponentialDecayOfCorrelations`. -/
theorem exists_nontrivial_hasExponentialDecayOfCorrelations :
    ∃ (X : Type) (_ : Nontrivial X) (_ : MeasurableSpace X) (_ : PseudoMetricSpace X)
      (F : X → X) (ν : Measure X) (_ : IsProbabilityMeasure ν)
      (_ : MeasurePreserving F ν ν) (_ : ¬ (F =ᵐ[ν] id)),
      HasExponentialDecayOfCorrelations F ν :=
  ⟨ℕ → Fin 2, inferInstance, inferInstance, inferInstance, bernoulliShift, fairBernoulliMeasure,
    inferInstance, measurePreserving_bernoulliShift, not_bernoulliShift_ae_eq_id,
    hasExponentialDecayOfCorrelations_bernoulliShift⟩

/-- Non-tautology witness: there exists a nontrivial metric probability space with a
measure-preserving, non-a.e.-identity transformation not satisfying
`Dynamics.HasExponentialDecayOfCorrelations`. -/
theorem exists_nontrivial_not_hasExponentialDecayOfCorrelations :
    ∃ (X : Type) (_ : Nontrivial X) (_ : MeasurableSpace X) (_ : PseudoMetricSpace X)
      (F : X → X) (ν : Measure X) (_ : IsProbabilityMeasure ν)
      (_ : MeasurePreserving F ν ν) (_ : ¬ (F =ᵐ[ν] id)),
      ¬ HasExponentialDecayOfCorrelations F ν :=
  ⟨ℕ → Fin 2, inferInstance, inferInstance, inferInstance, cantorBitFlip, fairBernoulliMeasure,
    inferInstance, measurePreserving_cantorBitFlip, not_cantorBitFlip_ae_eq_id,
    not_hasExponentialDecayOfCorrelations_cantorBitFlip⟩

/-- Non-vacuity witness: there exists a nontrivial metric probability space with a
measure-preserving, non-a.e.-identity transformation and integrable observable satisfying
`Dynamics.HasCentralLimitTheorem` with standard deviation $\sigma = 1 > 0$. -/
theorem exists_nontrivial_hasCentralLimitTheorem :
    ∃ (X : Type) (_ : Nontrivial X) (_ : MeasurableSpace X) (_ : PseudoMetricSpace X)
      (F : X → X) (ν : Measure X) (_ : IsProbabilityMeasure ν)
      (_ : MeasurePreserving F ν ν) (_ : ¬ (F =ᵐ[ν] id)) (f : X → ℝ) (σ : ℝ),
      HasCentralLimitTheorem F ν f σ := by
  let v1 : ℝ≥0 := ⟨1 ^ 2, sq_nonneg 1⟩
  have hv1 : v1 ≠ 0 := by
    intro h
    have : (1 : ℝ) ^ 2 = 0 := congrArg NNReal.toReal h
    norm_num at this
  exact ⟨ℕ → ℝ, inferInstance, inferInstance, inferInstance, gaussianShift,
    iidGaussianMeasure v1, inferInstance, measurePreserving_gaussianShift v1,
    not_gaussianShift_ae_eq_id hv1, gaussianCoordZero, 1,
    hasCentralLimitTheorem_gaussianShift zero_lt_one⟩

/-- Non-tautology witness: there exists a nontrivial metric probability space with a
measure-preserving, non-a.e.-identity transformation, $1$-Hölder integrable observable, and
$\sigma = 1 > 0$ not satisfying `Dynamics.HasCentralLimitTheorem`. -/
theorem exists_nontrivial_not_hasCentralLimitTheorem :
    ∃ (X : Type) (_ : Nontrivial X) (_ : MeasurableSpace X) (_ : PseudoMetricSpace X)
      (F : X → X) (ν : Measure X) (_ : IsProbabilityMeasure ν)
      (_ : MeasurePreserving F ν ν) (_ : ¬ (F =ᵐ[ν] id)) (f : X → ℝ) (σ : ℝ),
      0 < σ ∧ IsHolderObservable ν 1 f ∧ Integrable f ν ∧ ¬ HasCentralLimitTheorem F ν f σ := by
  have hspin : IsHolderObservable fairBernoulliMeasure 1 spinObservable :=
    isHolderObservable_spinObservable zero_lt_one
  exact ⟨ℕ → Fin 2, inferInstance, inferInstance, inferInstance, cantorBitFlip,
    fairBernoulliMeasure, inferInstance, measurePreserving_cantorBitFlip,
    not_cantorBitFlip_ae_eq_id, spinObservable, 1, zero_lt_one, hspin, hspin.integrable,
    not_hasCentralLimitTheorem_cantorBitFlip 1⟩

end ExistentialWitnesses

end Dynamics
