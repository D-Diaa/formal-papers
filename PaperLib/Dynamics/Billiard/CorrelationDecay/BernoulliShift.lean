module

public import PaperLib.Dynamics.Billiard.CorrelationDecay.Basic
public import Mathlib.Probability.Independence.InfinitePi

import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Bernoulli Shift Correlation Decay and Cantor Bit-Flip Counterexamples

This module constructs genuine stationary probability-preserving dynamical models on Cantor space
$\mathbb{N} \to \mathrm{Fin}\,2$ equipped with the fair Bernoulli product probability measure
`Dynamics.fairBernoulliMeasure` and symbolic metric `Dynamics.cantorMetricSpace`:

- The one-sided Bernoulli shift `Dynamics.bernoulliShift`, proved measure-preserving
  (`Dynamics.measurePreserving_bernoulliShift`), non-a.e.-identity
  (`Dynamics.not_bernoulliShift_ae_eq_id`), and satisfying an explicit $n$-step Hölder correlation
  bound (`Dynamics.billiardCorrelation_bernoulliShift_le`) and uniform exponential decay of
  correlations (`Dynamics.hasExponentialDecayOfCorrelations_bernoulliShift`).
- The zero-coordinate spin observable `Dynamics.spinObservable`
  (`Dynamics.isHolderObservable_spinObservable`) and the stationary period-$2$ bit-flip involution
  `Dynamics.cantorBitFlip` (`Dynamics.measurePreserving_cantorBitFlip`,
  `Dynamics.not_cantorBitFlip_ae_eq_id`), providing sharp counterexamples to pairwise correlation
  decay (`Dynamics.billiardCorrelation_cantorBitFlip_spinObservable_eq_one`,
  `Dynamics.not_hasPairCorrelationDecay_cantorBitFlip`), uniform exponential correlation decay
  (`Dynamics.not_hasExponentialDecayOfCorrelations_cantorBitFlip`), and the Central Limit Theorem
  (`Dynamics.not_hasCentralLimitTheorem_cantorBitFlip`).

## Main declarations

- `Dynamics.cantorMetricSpace`, `Dynamics.fairBernoulliMeasure`, `Dynamics.bernoulliShift`,
  `Dynamics.measurePreserving_bernoulliShift`, `Dynamics.not_bernoulliShift_ae_eq_id`:
  Cantor symbolic metric space, fair Bernoulli product measure, and one-sided shift.
- `Dynamics.billiardCorrelation_bernoulliShift_le`,
  `Dynamics.hasExponentialDecayOfCorrelations_bernoulliShift`: explicit $2^{-\alpha n}$ correlation
  decay bound and uniform exponential decay of correlations for Hölder observables.
- `Dynamics.spinObservable`, `Dynamics.isHolderObservable_spinObservable`,
  `Dynamics.cantorBitFlip`, `Dynamics.measurePreserving_cantorBitFlip`,
  `Dynamics.not_cantorBitFlip_ae_eq_id`,
  `Dynamics.billiardCorrelation_cantorBitFlip_spinObservable_eq_one`,
  `Dynamics.not_hasPairCorrelationDecay_cantorBitFlip`,
  `Dynamics.not_hasExponentialDecayOfCorrelations_cantorBitFlip`,
  `Dynamics.not_hasCentralLimitTheorem_cantorBitFlip`: stationary period-$2$ involution
  counterexamples on Cantor space.
-/

@[expose] public section

namespace Dynamics

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

section ShiftHelpers

private def natShift {α : Type*} (ω : ℕ → α) (k : ℕ) : α := ω (k + 1)

private lemma measurable_natShift {α : Type*} [MeasurableSpace α] :
    Measurable (natShift (α := α)) :=
  measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1)

private lemma natShift_iterate_apply {α : Type*} (n : ℕ) (ω : ℕ → α) (k : ℕ) :
    (natShift (α := α))^[n] ω k = ω (k + n) := by
  induction n generalizing ω with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih]
    simp [natShift, Nat.add_assoc]

private lemma measurePreserving_natShift {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] :
    MeasurePreserving (natShift (α := α))
      (Measure.infinitePi fun _ : ℕ ↦ μ) (Measure.infinitePi fun _ : ℕ ↦ μ) where
  measurable := measurable_natShift
  map_eq := Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective

private lemma not_natShift_ae_eq_id {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hdisj : Disjoint A B) (hμA : μ A ≠ 0) (hμB : μ B ≠ 0) :
    ¬ ((natShift (α := α)) =ᵐ[Measure.infinitePi fun _ : ℕ ↦ μ] id) := by
  intro hae
  let t : ℕ → Set α := fun i ↦ if i = 0 then A else B
  let S : Set (ℕ → α) := (({0, 1} : Finset ℕ) : Set ℕ).pi t
  have hsub : S ⊆ {ω : ℕ → α | ¬ natShift ω = id ω} := by
    intro ω hω heq
    have h0 : ω 0 ∈ A := by simpa [S, t] using hω 0 (by simp)
    have h1 : ω 1 ∈ B := by simpa [S, t] using hω 1 (by simp)
    have hshift : ω 1 = ω 0 := congr_fun heq 0
    exact Set.disjoint_left.mp hdisj h0 (hshift ▸ h1)
  have hnull : (Measure.infinitePi fun _ : ℕ ↦ μ) S = 0 := measure_mono_null hsub (ae_iff.mp hae)
  have ht : ∀ i, MeasurableSet (t i) := fun i ↦ by dsimp only [t]; split_ifs <;> assumption
  rw [Measure.infinitePi_pi _ (fun i _ ↦ ht i)] at hnull
  simp only [Finset.prod_pair zero_ne_one, t, ↓reduceIte, one_ne_zero, mul_eq_zero] at hnull
  exact hnull.elim hμA hμB

end ShiftHelpers

section CantorBernoulliWitnesses

/-- Cantor symbolic metric space structure on $\mathbb{N} \to \mathrm{Fin}\,2$ with distance
$2^{-k}$ at the first differing coordinate $k$, whose induced topology coincides definitionally
with the product topology. -/
@[instance_reducible]
noncomputable def cantorMetricSpace : MetricSpace (ℕ → Fin 2) := PiNat.metricSpace

attribute [local instance] cantorMetricSpace

private noncomputable def cantorCoinMeasure : Measure (Fin 2) :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)

private lemma cantorCoinMeasure_singleton (i : Fin 2) : cantorCoinMeasure {i} = 2⁻¹ := by
  fin_cases i <;> simp [cantorCoinMeasure]

private instance instIsProbabilityMeasureFairCoinSmul :
    IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • (Measure.dirac (0 : Fin 2) + Measure.dirac 1)) where
  measure_univ := by
    simp only [smul_apply, add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by simp)]

private instance instIsProbabilityMeasureCantorCoinMeasure :
    IsProbabilityMeasure cantorCoinMeasure := by
  dsimp [cantorCoinMeasure]; infer_instance

/-- Stationary one-sided fair Bernoulli product probability measure
$\bigotimes_{k \in \mathbb{N}} \mathrm{Unif}(\mathrm{Fin}\,2)$ on Cantor space
$\mathbb{N} \to \mathrm{Fin}\,2$. -/
noncomputable def fairBernoulliMeasure : Measure (ℕ → Fin 2) :=
  Measure.infinitePi fun _ : ℕ ↦ (2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)

/-- Definitional product-measure formula for `Dynamics.fairBernoulliMeasure`. -/
lemma fairBernoulliMeasure_def :
    fairBernoulliMeasure =
      Measure.infinitePi fun _ : ℕ ↦ (2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1) := rfl

/-- The fair Bernoulli product measure on $\mathbb{N} \to \mathrm{Fin}\,2$ is a probability
measure. -/
scoped instance instIsProbabilityMeasureFairBernoulliMeasure :
    IsProbabilityMeasure fairBernoulliMeasure := by
  rw [fairBernoulliMeasure_def]
  infer_instance

/-- One-sided Bernoulli shift $\sigma(\omega)_k = \omega_{k+1}$ on Cantor space
$\mathbb{N} \to \mathrm{Fin}\,2$. -/
def bernoulliShift (ω : ℕ → Fin 2) : ℕ → Fin 2 := fun k ↦ ω (k + 1)

/-- Definitional function formula for `Dynamics.bernoulliShift`. -/
lemma bernoulliShift_def (ω : ℕ → Fin 2) : bernoulliShift ω = fun k ↦ ω (k + 1) := rfl

/-- Coordinatewise evaluation of `Dynamics.bernoulliShift`. -/
@[simp, grind =]
lemma bernoulliShift_apply (ω : ℕ → Fin 2) (k : ℕ) : bernoulliShift ω k = ω (k + 1) := rfl

/-- Coordinatewise evaluation of the $n$-th iterate of `Dynamics.bernoulliShift`. -/
@[simp, grind =]
lemma bernoulliShift_iterate_apply (n : ℕ) (ω : ℕ → Fin 2) (k : ℕ) :
    bernoulliShift^[n] ω k = ω (k + n) := by
  change (natShift (α := Fin 2))^[n] ω k = ω (k + n)
  exact natShift_iterate_apply n ω k

/-- The one-sided Bernoulli shift preserves the fair Bernoulli product probability measure on
$\mathbb{N} \to \mathrm{Fin}\,2$. -/
theorem measurePreserving_bernoulliShift :
    MeasurePreserving bernoulliShift fairBernoulliMeasure fairBernoulliMeasure := by
  rw [fairBernoulliMeasure_def]
  exact measurePreserving_natShift cantorCoinMeasure

/-- The one-sided Bernoulli shift does not coincide almost everywhere with the identity under
`Dynamics.fairBernoulliMeasure`. -/
theorem not_bernoulliShift_ae_eq_id :
    ¬ (bernoulliShift =ᵐ[fairBernoulliMeasure] (id : (ℕ → Fin 2) → ℕ → Fin 2)) := by
  rw [fairBernoulliMeasure_def]
  exact not_natShift_ae_eq_id (μ := cantorCoinMeasure) (.singleton 0) (.singleton 1)
    (Set.disjoint_singleton.mpr zero_ne_one)
    (by rw [cantorCoinMeasure_singleton]; norm_num)
    (by rw [cantorCoinMeasure_singleton]; norm_num)

private def spliceSeq (n : ℕ) (p : (ℕ → Fin 2) × (ℕ → Fin 2)) (k : ℕ) : Fin 2 :=
  if k < n then p.2 k else p.1 (k - n)

private lemma measurable_spliceSeq (n : ℕ) : Measurable (spliceSeq n) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  dsimp only [spliceSeq]
  by_cases hk : k < n
  · simp only [hk, ↓reduceIte]; exact (measurable_pi_apply k).comp measurable_snd
  · simp only [hk, ↓reduceIte]; exact (measurable_pi_apply (k - n)).comp measurable_fst

private lemma map_spliceSeq_fairBernoulliMeasure (n : ℕ) :
    (fairBernoulliMeasure.prod fairBernoulliMeasure).map (spliceSeq n) = fairBernoulliMeasure := by
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply (measurable_spliceSeq n) (.pi s.countable_toSet fun i _ ↦ ht i)]
  let s1 : Finset ℕ := (s.filter fun i ↦ ¬ i < n).image (· - n)
  let s2 : Finset ℕ := s.filter (· < n)
  let t1 : ℕ → Set (Fin 2) := fun j ↦ t (j + n)
  have hpre : spliceSeq n ⁻¹' ((s : Set ℕ).pi t) =
      ((s1 : Set ℕ).pi t1) ×ˢ ((s2 : Set ℕ).pi t) := by
    ext ⟨ω1, ω2⟩
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, s1, s2, t1]
    refine ⟨fun h ↦ ⟨fun j hj ↦ ?_, fun i hi ↦ ?_⟩, fun ⟨h1, h2⟩ i his ↦ ?_⟩
    · rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
      rw [Finset.mem_filter] at hi
      simpa [spliceSeq, hi.2, Nat.sub_add_cancel (le_of_not_gt hi.2)] using h i hi.1
    · rw [Finset.mem_filter] at hi
      simpa [spliceSeq, hi.2] using h i hi.1
    · by_cases hin : i < n
      · simpa [spliceSeq, hin] using h2 i (Finset.mem_filter.mpr ⟨his, hin⟩)
      · have hj : i - n ∈ s1 :=
          Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨his, hin⟩, rfl⟩
        simpa [spliceSeq, hin, Nat.sub_add_cancel (le_of_not_gt hin)] using h1 (i - n) hj
  rw [hpre, Measure.prod_prod, fairBernoulliMeasure_def,
    Measure.infinitePi_pi _ (fun j _ ↦ ht (j + n)),
    Measure.infinitePi_pi _ (fun i _ ↦ ht i)]
  have hinj : Set.InjOn (· - n) (s.filter (fun i ↦ ¬ i < n) : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
    dsimp only at hab
    omega
  rw [Finset.prod_image hinj]
  have hprod1 : ∏ x ∈ s.filter (fun i ↦ ¬ i < n), cantorCoinMeasure (t1 (x - n)) =
      ∏ x ∈ s.filter (fun i ↦ ¬ i < n), cantorCoinMeasure (t x) :=
    Finset.prod_congr rfl fun x hx ↦ by
      simp only [Finset.mem_filter] at hx
      simp [t1, Nat.sub_add_cancel (le_of_not_gt hx.2)]
  have hdisj : Disjoint s2 (s.filter fun i ↦ ¬ i < n) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  change (∏ x ∈ s.filter (fun i ↦ ¬ i < n), cantorCoinMeasure (t1 (x - n))) *
      (∏ i ∈ s2, cantorCoinMeasure (t i)) = ∏ i ∈ s, cantorCoinMeasure (t i)
  rw [hprod1, mul_comm, ← Finset.prod_union hdisj, Finset.filter_union_filter_not_eq]

private lemma integral_bernoulliShift_mul_eq_spliceSeq {f g : (ℕ → Fin 2) → ℝ}
    (hf_meas : AEStronglyMeasurable f fairBernoulliMeasure)
    (hg_meas : AEStronglyMeasurable g fairBernoulliMeasure) (n : ℕ) :
    ∫ ω, f (bernoulliShift^[n] ω) * g ω ∂fairBernoulliMeasure =
      ∫ p, f p.1 * g (spliceSeq n p) ∂(fairBernoulliMeasure.prod fairBernoulliMeasure) := by
  have hfn : AEStronglyMeasurable (fun ω ↦ f (bernoulliShift^[n] ω)) fairBernoulliMeasure :=
    hf_meas.comp_quasiMeasurePreserving
      (measurePreserving_bernoulliShift.iterate n).quasiMeasurePreserving
  have hfg_map : AEStronglyMeasurable (fun ω ↦ f (bernoulliShift^[n] ω) * g ω)
      ((fairBernoulliMeasure.prod fairBernoulliMeasure).map (spliceSeq n)) := by
    rw [map_spliceSeq_fairBernoulliMeasure n]
    exact hfn.mul hg_meas
  conv_lhs => rw [← map_spliceSeq_fairBernoulliMeasure n]
  rw [integral_map (measurable_spliceSeq n).aemeasurable hfg_map]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  have htail : bernoulliShift^[n] (spliceSeq n p) = p.1 := by
    ext k; simp [bernoulliShift_iterate_apply, spliceSeq]
  dsimp only
  rw [htail]

/-- Explicit $n$-step Hölder correlation bound for the one-sided Bernoulli shift on Cantor space:
if $|f| \le B_f$ and $g$ is $\alpha$-Hölder with seminorm $H_g \ge 0$ ($\alpha > 0$), then
$\mathcal{C}_n(\sigma, \nu, f, g) \le B_f H_g (2^{-\alpha})^n$ for all $n \in \mathbb{N}$. -/
theorem billiardCorrelation_bernoulliShift_le {α Bf Hg : ℝ} (hα : 0 < α)
    (hBf0 : 0 ≤ Bf) (hHg0 : 0 ≤ Hg) {f g : (ℕ → Fin 2) → ℝ}
    (hf_meas : AEStronglyMeasurable f fairBernoulliMeasure)
    (hg_meas : AEStronglyMeasurable g fairBernoulliMeasure)
    (hfB : ∀ ω, |f ω| ≤ Bf) (hgH : ∀ ω ω', |g ω - g ω'| ≤ Hg * dist ω ω' ^ α) (n : ℕ) :
    billiardCorrelation bernoulliShift fairBernoulliMeasure f g n ≤
      (Bf * Hg) * ((1 / 2 : ℝ) ^ α) ^ n := by
  let μ := fairBernoulliMeasure.prod fairBernoulliMeasure
  have hf_int : Integrable f fairBernoulliMeasure := Integrable.of_bound hf_meas Bf
    (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hfB ω)
  let Bg : ℝ := |g 0| + Hg * 1 ^ α
  have hBg : ∀ ω, |g ω| ≤ Bg := fun ω ↦ by
    have hmem0 : ω ∈ PiNat.cylinder (0 : ℕ → Fin 2) 0 :=
      PiNat.cylinder_zero (0 : ℕ → Fin 2) ▸ mem_univ ω
    have hd : dist ω 0 ≤ 1 := by simpa using PiNat.mem_cylinder_iff_dist_le.mp hmem0
    have hr : dist ω 0 ^ α ≤ 1 ^ α := Real.rpow_le_rpow dist_nonneg hd hα.le
    linarith [abs_sub_abs_le_abs_sub (g ω) (g 0), hgH ω 0, mul_le_mul_of_nonneg_left hr hHg0]
  have hg_int : Integrable g fairBernoulliMeasure := Integrable.of_bound hg_meas Bg
    (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hBg ω)
  have h1 : Integrable (fun p : (ℕ → Fin 2) × (ℕ → Fin 2) ↦ f p.1 * g (spliceSeq n p)) μ := by
    have hg' : AEStronglyMeasurable g (μ.map (spliceSeq n)) := by
      rwa [map_spliceSeq_fairBernoulliMeasure n]
    have hgs := hg'.comp_measurable (measurable_spliceSeq n)
    exact Integrable.of_bound (hf_meas.comp_fst.mul hgs) (Bf * max 0 Bg)
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hfB p.1) ((hBg _).trans (le_max_right 0 Bg)) (abs_nonneg _) hBf0)
  rw [billiardCorrelation_def, integral_bernoulliShift_mul_eq_spliceSeq hf_meas hg_meas n,
    ← integral_prod_mul f g, ← integral_sub h1 (hf_int.mul_prod hg_int), ← Real.norm_eq_abs]
  have hpt : ∀ p : (ℕ → Fin 2) × (ℕ → Fin 2),
      ‖f p.1 * g (spliceSeq n p) - f p.1 * g p.2‖ ≤ Bf * Hg * ((1 / 2 : ℝ) ^ α) ^ n := fun p ↦ by
    have hdist : dist (spliceSeq n p) p.2 ≤ (1 / 2 : ℝ) ^ n :=
      PiNat.mem_cylinder_iff_dist_le.mp fun k hk ↦ by simp [spliceSeq, hk]
    have hrpow : dist (spliceSeq n p) p.2 ^ α ≤ ((1 / 2 : ℝ) ^ α) ^ n := by
      calc dist (spliceSeq n p) p.2 ^ α ≤ ((1 / 2 : ℝ) ^ n) ^ α :=
            Real.rpow_le_rpow dist_nonneg hdist hα.le
        _ = ((1 / 2 : ℝ) ^ α) ^ n := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
              Real.rpow_mul (by positivity), Real.rpow_natCast]
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul (hfB p.1) ((hgH _ _).trans (mul_le_mul_of_nonneg_left hrpow hHg0))
      (abs_nonneg _) hBf0
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrable_const _) (Eventually.of_forall hpt)).trans (by simp [μ, probReal_univ]))

/-- The one-sided Bernoulli shift on Cantor space $(\mathbb{N} \to \mathrm{Fin}\,2,
\mathrm{fairBernoulliMeasure})$ satisfies exponential decay of correlations for all
$\alpha$-Hölder observables ($\alpha \in (0, 1]$) with decay rate $\vartheta = 2^{-\alpha} \in
(0, 1)$. -/
theorem hasExponentialDecayOfCorrelations_bernoulliShift :
    HasExponentialDecayOfCorrelations bernoulliShift fairBernoulliMeasure := by
  refine ⟨inferInstance, measurePreserving_bernoulliShift, fun α hα0 _ ↦ ?_⟩
  refine ⟨(1 / 2 : ℝ) ^ α, ⟨by positivity, Real.rpow_lt_one (by positivity) (by norm_num) hα0⟩,
    fun f g hf hg ↦ ?_⟩
  obtain ⟨Bf, hBf0, hfB⟩ := hf.exists_abs_le
  obtain ⟨Hg, hHg0, hgH⟩ := hg.exists_holder_bound
  exact ⟨Bf * Hg, mul_nonneg hBf0 hHg0,
    billiardCorrelation_bernoulliShift_le hα0 hBf0 hHg0
      hf.aestronglyMeasurable hg.aestronglyMeasurable hfB hgH⟩

/-- Spin observable $\omega \mapsto \pm 1$ on Cantor space $\mathbb{N} \to \mathrm{Fin}\,2$,
taking value $-1$ when $\omega_0 = 0$ and $+1$ when $\omega_0 = 1$. -/
def spinObservable (ω : ℕ → Fin 2) : ℝ := if ω 0 = 0 then -1 else 1

/-- Pointwise evaluation of `Dynamics.spinObservable`. -/
@[simp, grind =]
lemma spinObservable_apply (ω : ℕ → Fin 2) : spinObservable ω = if ω 0 = 0 then -1 else 1 := rfl

private lemma spinObservable_mul_self (ω : ℕ → Fin 2) :
    spinObservable ω * spinObservable ω = 1 := by
  rw [spinObservable_apply]; split_ifs <;> norm_num

/-- For every $\alpha > 0$, the zero-coordinate spin observable `Dynamics.spinObservable` is an
$\alpha$-Hölder observable on $(\mathbb{N} \to \mathrm{Fin}\,2, \mathrm{fairBernoulliMeasure})$. -/
theorem isHolderObservable_spinObservable {α : ℝ} (hα : 0 < α) :
    IsHolderObservable fairBernoulliMeasure α spinObservable := by
  have hcont : Continuous spinObservable :=
    (continuous_of_discreteTopology (f := fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else 1)).comp
      (continuous_apply 0)
  refine ⟨hα, hcont.aestronglyMeasurable, ⟨1, zero_le_one, fun ω ↦ ?_⟩,
    ⟨2 * 2 ^ α, by positivity, fun ω ω' ↦ ?_⟩⟩
  · rw [spinObservable_apply]; split_ifs <;> norm_num
  · by_cases h0 : ω 0 = ω' 0
    · simp only [spinObservable_apply, h0, sub_self, abs_zero]
      positivity
    · have hncyl : ω ∉ PiNat.cylinder ω' 1 := fun hmem ↦ h0 (hmem 0 Nat.zero_lt_one)
      have hdist : (1 / 2 : ℝ) ≤ dist ω ω' := by
        linarith [not_le.mp (mt PiNat.mem_cylinder_iff_dist_le.mpr hncyl), pow_one (1 / 2 : ℝ)]
      have hrpow : (1 / 2 : ℝ) ^ α ≤ dist ω ω' ^ α :=
        Real.rpow_le_rpow (by positivity) hdist hα.le
      have hdiff : |spinObservable ω - spinObservable ω'| ≤ 2 := by
        rw [spinObservable_apply, spinObservable_apply]; split_ifs <;> norm_num
      have hmul : (2 : ℝ) = (2 * 2 ^ α) * (1 / 2 : ℝ) ^ α := by
        rw [one_div, Real.inv_rpow zero_le_two, mul_assoc,
          mul_inv_cancel₀ (Real.rpow_pos_of_pos zero_lt_two α).ne', mul_one]
      exact hdiff.trans (hmul.trans_le (mul_le_mul_of_nonneg_left hrpow (by positivity)))

private lemma integral_spinObservable_eq_zero :
    ∫ ω, spinObservable ω ∂fairBernoulliMeasure = 0 := by
  let g : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 1
  have hmap_eq : fairBernoulliMeasure.map (fun ω : ℕ → Fin 2 ↦ ω 0) = cantorCoinMeasure :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ cantorCoinMeasure) 0
  have hmap : ∫ ω, spinObservable ω ∂fairBernoulliMeasure = ∫ i, g i ∂cantorCoinMeasure := by
    have hg : AEStronglyMeasurable g (fairBernoulliMeasure.map (fun ω : ℕ → Fin 2 ↦ ω 0)) := by
      rw [hmap_eq]; exact continuous_of_discreteTopology.aestronglyMeasurable
    rw [← hmap_eq, integral_map (measurable_pi_apply 0).aemeasurable hg]
    rfl
  rw [hmap, integral_fintype Integrable.of_finite, Fin.sum_univ_two]
  simp [g, measureReal_def, cantorCoinMeasure_singleton]

/-- Coordinatewise bit-flip involution $\tau(\omega)_k = 1 - \omega_k$ on Cantor space
$\mathbb{N} \to \mathrm{Fin}\,2$. -/
def cantorBitFlip (ω : ℕ → Fin 2) : ℕ → Fin 2 := fun k ↦ Fin.rev (ω k)

/-- Definitional function formula for `Dynamics.cantorBitFlip`. -/
lemma cantorBitFlip_def (ω : ℕ → Fin 2) : cantorBitFlip ω = fun k ↦ Fin.rev (ω k) := rfl

/-- Coordinatewise evaluation of `Dynamics.cantorBitFlip`. -/
@[simp, grind =]
lemma cantorBitFlip_apply (ω : ℕ → Fin 2) (k : ℕ) : cantorBitFlip ω k = Fin.rev (ω k) := rfl

private lemma spinObservable_cantorBitFlip_iterate (n : ℕ) (ω : ℕ → Fin 2) :
    spinObservable (cantorBitFlip^[n] ω) = (-1 : ℝ) ^ n * spinObservable ω := by
  induction n generalizing ω with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, pow_succ']
    have hstep : spinObservable (cantorBitFlip ω) = -spinObservable ω := by
      have hc : ω 0 = 0 ∨ ω 0 = 1 := by omega
      rcases hc with h0 | h1
      · simp [spinObservable_apply, cantorBitFlip_apply, h0]
      · simp [spinObservable_apply, cantorBitFlip_apply, h1]
    rw [hstep]
    ring

/-- The coordinatewise bit-flip involution preserves `Dynamics.fairBernoulliMeasure`. -/
theorem measurePreserving_cantorBitFlip :
    MeasurePreserving cantorBitFlip fairBernoulliMeasure fairBernoulliMeasure where
  measurable := measurable_pi_iff.mpr fun k ↦
    (measurable_of_finite Fin.rev).comp (measurable_pi_apply k)
  map_eq := by
    have hcoin : cantorCoinMeasure.map Fin.rev = cantorCoinMeasure := by
      refine Measure.ext_of_singleton fun a ↦ ?_
      rw [Measure.map_apply (measurable_of_finite Fin.rev) (.singleton a)]
      have hpre : Fin.rev ⁻¹' {a} = {Fin.rev a} := by ext x; simp [Fin.rev_eq_iff]
      rw [hpre, cantorCoinMeasure_singleton, cantorCoinMeasure_singleton]
    change (Measure.infinitePi fun _ : ℕ ↦ cantorCoinMeasure).map (fun ω k ↦ Fin.rev (ω k)) =
      Measure.infinitePi fun _ : ℕ ↦ cantorCoinMeasure
    rw [Measure.infinitePi_map_pi (fun _ : ℕ ↦ cantorCoinMeasure)
      (f := fun _ ↦ Fin.rev) (fun _ ↦ measurable_of_finite Fin.rev)]
    simp_rw [hcoin]

/-- The coordinatewise bit-flip involution has no fixed points, hence is not almost everywhere
equal to the identity under `Dynamics.fairBernoulliMeasure`. -/
theorem not_cantorBitFlip_ae_eq_id :
    ¬ (cantorBitFlip =ᵐ[fairBernoulliMeasure] (id : (ℕ → Fin 2) → ℕ → Fin 2)) := by
  intro hae
  have huniv : {ω : ℕ → Fin 2 | ¬ cantorBitFlip ω = id ω} = Set.univ := by
    ext ω
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    intro heq
    have h0 : Fin.rev (ω 0) = ω 0 := congr_fun heq 0
    generalize ω 0 = c at h0
    fin_cases c <;> exact absurd h0 (by decide)
  have hnull : fairBernoulliMeasure Set.univ = 0 := huniv ▸ ae_iff.mp hae
  simp at hnull

/-- Under the stationary bit-flip involution `Dynamics.cantorBitFlip`, the $n$-step correlation
defect of `Dynamics.spinObservable` with itself equals $1$ for every $n \in \mathbb{N}$. -/
theorem billiardCorrelation_cantorBitFlip_spinObservable_eq_one (n : ℕ) :
    billiardCorrelation cantorBitFlip fairBernoulliMeasure spinObservable spinObservable n = 1 := by
  have hprod : (fun ω : ℕ → Fin 2 ↦
      spinObservable (cantorBitFlip^[n] ω) * spinObservable ω) = fun _ ↦ (-1 : ℝ) ^ n := by
    ext ω
    rw [spinObservable_cantorBitFlip_iterate, mul_assoc, spinObservable_mul_self, mul_one]
  rw [billiardCorrelation_def, hprod, integral_const, probReal_univ, one_smul,
    integral_spinObservable_eq_zero, zero_mul, sub_zero, abs_pow, abs_neg, abs_one, one_pow]

/-- For every rate $\vartheta \in [0, 1)$, `Dynamics.spinObservable` fails
`Dynamics.HasPairCorrelationDecay` under `Dynamics.cantorBitFlip`. -/
theorem not_hasPairCorrelationDecay_cantorBitFlip {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) :
    ¬ HasPairCorrelationDecay cantorBitFlip fairBernoulliMeasure ϑ
        spinObservable spinObservable := by
  rintro ⟨_, _, C, _, hC⟩
  have htend : Tendsto (fun n : ℕ ↦ C * ϑ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hϑ0 hϑ1).const_mul C
  have htend1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ zero_le_one)
      (fun n ↦ by simpa [billiardCorrelation_cantorBitFlip_spinObservable_eq_one] using hC n) htend
  linarith [tendsto_nhds_unique tendsto_const_nhds htend1]

/-- The stationary bit-flip involution on Cantor space does not satisfy
`Dynamics.HasExponentialDecayOfCorrelations`. -/
theorem not_hasExponentialDecayOfCorrelations_cantorBitFlip :
    ¬ HasExponentialDecayOfCorrelations cantorBitFlip fairBernoulliMeasure := by
  intro hdec
  obtain ⟨ϑ, ⟨hϑ0, hϑ1⟩, hfg⟩ := hdec.hasPairCorrelationDecay zero_lt_one le_rfl
  exact not_hasPairCorrelationDecay_cantorBitFlip hϑ0.le hϑ1
    (hfg spinObservable spinObservable
      (isHolderObservable_spinObservable zero_lt_one)
      (isHolderObservable_spinObservable zero_lt_one))

/-- For every $\sigma \in \mathbb{R}$, `Dynamics.spinObservable` under `Dynamics.cantorBitFlip`
fails `Dynamics.HasCentralLimitTheorem` because all even centered Birkhoff sums vanish
identically. -/
theorem not_hasCentralLimitTheorem_cantorBitFlip (σ : ℝ) :
    ¬ HasCentralLimitTheorem cantorBitFlip fairBernoulliMeasure spinObservable σ := by
  rintro ⟨_, _, _, _, hclt⟩
  have heven : ∀ (m : ℕ) (ω : ℕ → Fin 2),
      centeredBirkhoffSum cantorBitFlip fairBernoulliMeasure spinObservable (2 * m) ω = 0 := by
    intro m ω
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, centeredBirkhoffSum_succ, centeredBirkhoffSum_succ, ih, zero_add,
        integral_spinObservable_eq_zero, sub_zero, sub_zero,
        spinObservable_cantorBitFlip_iterate, spinObservable_cantorBitFlip_iterate]
      have hp1 : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]
      have hp2 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_add, pow_mul]
      rw [hp1, hp2]
      ring
  have hsubseq : Tendsto (fun m : ℕ ↦ 2 * (m + 1)) atTop atTop :=
    tendsto_atTop_mono (fun m : ℕ ↦ (by omega : m ≤ 2 * (m + 1))) tendsto_id
  have htend0 := (hclt 0).comp hsubseq
  have hev1 : (fun m : ℕ ↦ fairBernoulliMeasure.real
      {ω : ℕ → Fin 2 |
        centeredBirkhoffSum cantorBitFlip fairBernoulliMeasure spinObservable
          (2 * (m + 1)) ω / (σ * Real.sqrt (2 * (m + 1) : ℕ)) ≤ 0}) =
      fun _ : ℕ ↦ (1 : ℝ) := by
    ext m
    have huniv : {ω : ℕ → Fin 2 |
        centeredBirkhoffSum cantorBitFlip fairBernoulliMeasure spinObservable
          (2 * (m + 1)) ω / (σ * Real.sqrt (2 * (m + 1) : ℕ)) ≤ 0} = Set.univ := by
      ext ω
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      rw [heven (m + 1) ω, zero_div]
    rw [huniv, probReal_univ]
  rw [Function.comp_def, hev1] at htend0
  have heq : (1 : ℝ) = cdf (gaussianReal 0 1) 0 := tendsto_nhds_unique tendsto_const_nhds htend0
  linarith [TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero 0]

end CantorBernoulliWitnesses

end Dynamics
