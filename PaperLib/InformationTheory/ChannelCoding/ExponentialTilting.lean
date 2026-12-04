module

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.ChannelCoding.Basic
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity

import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Exponential Tilting, Jensen–Shannon Yield, and Feinstein Random Coding

Reusable information-theoretic infrastructure for exponential tilting on finite alphabets,
exact Kullback–Leibler divergence formulas and intermediate-value target-divergence existence,
quadratic $\chi^2$-style relative-entropy upper bounds and Jensen–Shannon reverse-Pinsker lower
bounds under uniform positivity, and Feinstein's single-shot threshold random-coding error bound
for arbitrary discrete channels.

## Main declarations

* `InformationTheory.tiltPartition`, `InformationTheory.tiltPartition_def`,
  `InformationTheory.tiltPartition_nonneg`, `InformationTheory.tiltPartition_pos`,
  `InformationTheory.tiltPartition_zero`: exponential-tilt normalizing partition function.
* `InformationTheory.expTilt`, `InformationTheory.expTilt_def`,
  `InformationTheory.expTilt_apply`, `InformationTheory.toReal_expTilt_apply`,
  `InformationTheory.expTilt_zero`, `InformationTheory.support_expTilt`,
  `InformationTheory.klDiv_expTilt_ne_top`, `InformationTheory.toReal_klDiv_expTilt`:
  exponentially tilted probability mass functions and exact Kullback–Leibler identity.
* `InformationTheory.exists_expTilt_indicator_klDiv_eq`,
  `InformationTheory.exists_pmf_klDiv_eq_of_card_ge_two`: intermediate-value existence of
  target-divergence exponential tilts along single-atom indicators and universal minimum-atom
  solvability.
* `InformationTheory.klFun_le_sq_sub_one`, `InformationTheory.toReal_klDiv_le_inv_mul_tvSq`,
  `InformationTheory.jensenShannonDiv_ge_mul_klDiv`: quadratic upper bound on `klFun`,
  minimum-atom $\ell_1^2$ bound on `klDiv`, and Jensen–Shannon Pinsker comparison bound.
* `InformationTheory.exists_code_avgDecoderErrProb_le_of_threshold`: Feinstein's threshold
  random-coding bound on `InformationTheory.avgDecoderErrProb` for arbitrary non-memoryless
  discrete channels.

## Source correspondence

* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer,
  1998, §2.2 (exponential tilting and Legendre–Fenchel relative-entropy identity).
* A. Feinstein, "A new basic theorem of information theory," *IRE Transactions on Information
  Theory*, vol. 4, no. 4, pp. 2–22, 1954 (threshold random-coding error bound).
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Finset

namespace InformationTheory

/-! ### Exponential tilting on finite alphabets -/

section ExponentialTilt

variable {α : Type*} [Fintype α]

/-- Partition function $Z(\theta) = \sum_{x \in \alpha} p(x) \exp(\theta \varphi(x))$ of the
exponential tilt of `p : PMF α` along potential `φ : α → ℝ` at parameter `θ : ℝ`. -/
@[expose] public noncomputable def tiltPartition (p : PMF α) (φ : α → ℝ) (θ : ℝ) : ℝ :=
  ∑ x : α, (p x).toReal * Real.exp (θ * φ x)

/-- Definitional unfolding of `tiltPartition`. -/
public theorem tiltPartition_def (p : PMF α) (φ : α → ℝ) (θ : ℝ) :
    tiltPartition p φ θ = ∑ x : α, (p x).toReal * Real.exp (θ * φ x) :=
  rfl

/-- Nonnegativity of `tiltPartition p φ θ`. -/
public theorem tiltPartition_nonneg (p : PMF α) (φ : α → ℝ) (θ : ℝ) :
    0 ≤ tiltPartition p φ θ :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le

/-- Strict positivity of `tiltPartition p φ θ` for any `p : PMF α` on a finite alphabet `α`. -/
public theorem tiltPartition_pos (p : PMF α) (φ : α → ℝ) (θ : ℝ) :
    0 < tiltPartition p φ θ := by
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  have hx₀_pos : 0 < (p x₀).toReal * Real.exp (θ * φ x₀) :=
    mul_pos (ENNReal.toReal_pos ((p.mem_support_iff x₀).mp hx₀) (p.apply_ne_top x₀))
      (Real.exp_pos _)
  exact hx₀_pos.trans_le (Finset.single_le_sum
    (f := fun x : α ↦ (p x).toReal * Real.exp (θ * φ x))
    (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) (Finset.mem_univ x₀))

/-- At `θ = 0`, `tiltPartition p φ 0` equals `1`. -/
@[simp, grind =]
public theorem tiltPartition_zero (p : PMF α) (φ : α → ℝ) : tiltPartition p φ 0 = 1 := by
  simp [tiltPartition_def]

/-- Exponentially tilted probability mass function
$p_\theta(x) = p(x) \exp(\theta \varphi(x)) / Z(\theta)$ on a finite alphabet `α`. -/
@[expose] public noncomputable def expTilt (p : PMF α) (φ : α → ℝ) (θ : ℝ) : PMF α :=
  PMF.ofFintype
    (fun x ↦ ENNReal.ofReal ((p x).toReal * Real.exp (θ * φ x) / tiltPartition p φ θ))
    (by
      have hZ : 0 < tiltPartition p φ θ := tiltPartition_pos p φ θ
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
        div_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) hZ.le),
        ← Finset.sum_div, ← tiltPartition_def, div_self hZ.ne', ENNReal.ofReal_one])

/-- Definitional unfolding of `expTilt`. -/
public theorem expTilt_def (p : PMF α) (φ : α → ℝ) (θ : ℝ) :
    expTilt p φ θ = PMF.ofFintype
      (fun x ↦ ENNReal.ofReal ((p x).toReal * Real.exp (θ * φ x) / tiltPartition p φ θ))
      (by
        have hZ : 0 < tiltPartition p φ θ := tiltPartition_pos p φ θ
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
          div_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) hZ.le),
          ← Finset.sum_div, ← tiltPartition_def, div_self hZ.ne', ENNReal.ofReal_one]) :=
  rfl

/-- Pointwise `ℝ≥0∞` evaluation of `expTilt p φ θ x`. -/
@[simp, grind =]
public theorem expTilt_apply (p : PMF α) (φ : α → ℝ) (θ : ℝ) (x : α) :
    expTilt p φ θ x =
      ENNReal.ofReal ((p x).toReal * Real.exp (θ * φ x) / tiltPartition p φ θ) :=
  rfl

/-- Pointwise real-valued evaluation of `(expTilt p φ θ x).toReal`. -/
public theorem toReal_expTilt_apply (p : PMF α) (φ : α → ℝ) (θ : ℝ) (x : α) :
    (expTilt p φ θ x).toReal = (p x).toReal * Real.exp (θ * φ x) / tiltPartition p φ θ := by
  rw [expTilt_apply, ENNReal.toReal_ofReal
    (div_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
      (tiltPartition_pos p φ θ).le)]

/-- Tilting at parameter `θ = 0` recovers the original distribution `p`. -/
@[simp]
public theorem expTilt_zero (p : PMF α) (φ : α → ℝ) : expTilt p φ 0 = p := by
  ext x; simp [expTilt_apply, p.apply_ne_top]

/-- Exponential tilting preserves the support of `p`. -/
@[simp]
public theorem support_expTilt (p : PMF α) (φ : α → ℝ) (θ : ℝ) :
    (expTilt p φ θ).support = p.support := by
  ext x
  rw [PMF.mem_support_iff, PMF.mem_support_iff, expTilt_apply, ne_eq, ENNReal.ofReal_eq_zero,
    not_le, div_pos_iff_of_pos_right (tiltPartition_pos p φ θ),
    mul_pos_iff_of_pos_right (Real.exp_pos _), ENNReal.toReal_pos_iff, pos_iff_ne_zero]
  simp [p.apply_lt_top x]

private lemma expTilt_toMeasure_ac [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) (φ : α → ℝ) (θ : ℝ) :
    (expTilt p φ θ).toMeasure ≪ p.toMeasure := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hp0 ↦ ?_
  have _ : DiscreteMeasurableSpace α := ⟨fun t ↦ t.toFinite.measurableSet⟩
  rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hpx0 : p x = 0 := by
    have hp_sing := measure_mono_null
      (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hx)) hp0
    simpa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)] using hp_sing
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), expTilt_apply, hpx0]; simp

/-- The relative entropy `klDiv (expTilt p φ θ).toMeasure p.toMeasure` is always finite. -/
public theorem klDiv_expTilt_ne_top [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) (φ : α → ℝ) (θ : ℝ) :
    klDiv (expTilt p φ θ).toMeasure p.toMeasure ≠ ⊤ := by
  have _ : DiscreteMeasurableSpace α := ⟨fun t ↦ t.toFinite.measurableSet⟩
  exact klDiv_ne_top (expTilt_toMeasure_ac p φ θ) Integrable.of_finite

/-- Exact Legendre–Fenchel relative-entropy identity for exponential tilting:
$D(p_\theta \Vert p) = \theta \sum_{x \in \alpha} p_\theta(x) \varphi(x) - \log Z(\theta)$. -/
public theorem toReal_klDiv_expTilt [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) (φ : α → ℝ) (θ : ℝ) :
    (klDiv (expTilt p φ θ).toMeasure p.toMeasure).toReal =
      θ * (∑ x : α, (expTilt p φ θ x).toReal * φ x) - Real.log (tiltPartition p φ θ) := by
  have _ : DiscreteMeasurableSpace α := ⟨fun t ↦ t.toFinite.measurableSet⟩
  rw [toReal_klDiv (expTilt_toMeasure_ac p φ θ) Integrable.of_finite, probReal_univ,
    probReal_univ, add_sub_cancel_right, integral_fintype Integrable.of_finite]
  have hZ_pos : 0 < tiltPartition p φ θ := tiltPartition_pos p φ θ
  have hterm : ∀ x : α,
      (expTilt p φ θ).toMeasure.real {x} • llr (expTilt p φ θ).toMeasure p.toMeasure x =
        θ * ((expTilt p φ θ x).toReal * φ x) -
          (expTilt p φ θ x).toReal * Real.log (tiltPartition p φ θ) := fun x ↦ by
    have hq_sing : (expTilt p φ θ).toMeasure.real {x} = (expTilt p φ θ x).toReal := by
      rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
    rw [hq_sing, smul_eq_mul]
    by_cases hpx : p x = 0
    · have hqx : (expTilt p φ θ x).toReal = 0 := by rw [toReal_expTilt_apply, hpx]; simp
      rw [hqx]; simp
    · have hpx_sing : p.toMeasure {x} ≠ 0 := by
        rwa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
      have hpx_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
      rw [Measure.llr_eq_log_real_div_real_singleton (expTilt p φ θ).toMeasure p.toMeasure x
        hpx_sing (measure_ne_top p.toMeasure _), hq_sing,
        measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
        toReal_expTilt_apply, div_right_comm, mul_div_cancel_left₀ _ hpx_pos.ne',
        Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    (expTilt p φ θ).sum_toReal_eq_one, one_mul]

end ExponentialTilt

/-! ### Intermediate-value existence of target-divergence exponential tilts -/

section TargetKLExistence

/-- **Intermediate-value existence of target-KL exponential tilt**: for any atom `a : α` with
$0 < p(a) < 1$ and any target divergence $0 \le \Delta < -\log p(a)$, there exists $\theta \ge 0$
such that the exponential tilt of `p` along `fun x ↦ if x = a then 1 else 0` achieves
$D(p_\theta \Vert p) = \Delta$. -/
public theorem exists_expTilt_indicator_klDiv_eq {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) (a : α) (ha_pos : 0 < (p a).toReal) (ha_lt : (p a).toReal < 1)
    {Δ : ℝ} (hΔ_nonneg : 0 ≤ Δ) (hΔ_lt : Δ < -Real.log (p a).toReal) :
    ∃ θ : ℝ, 0 ≤ θ ∧
      (klDiv
        (expTilt p (fun x ↦ @ite ℝ (x = a) (Classical.propDecidable _) 1 0) θ).toMeasure
        p.toMeasure).toReal = Δ ∧
      klDiv
        (expTilt p (fun x ↦ @ite ℝ (x = a) (Classical.propDecidable _) 1 0) θ).toMeasure
        p.toMeasure ≠ ⊤ := by
  have _ : DecidableEq α := Classical.decEq α
  let φ : α → ℝ := fun x ↦ @ite ℝ (x = a) (Classical.propDecidable _) 1 0
  let pₐ : ℝ := (p a).toReal
  have h1pa_pos : 0 < 1 - pₐ := sub_pos.mpr ha_lt
  have hZ_eq : ∀ θ : ℝ, tiltPartition p φ θ = pₐ * Real.exp θ + (1 - pₐ) := fun θ ↦ by
    rw [tiltPartition_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    have ha_term : (p a).toReal * Real.exp (θ * φ a) = pₐ * Real.exp θ := by
      dsimp [φ, pₐ]; rw [ite_eq_left rfl, mul_one]
    have hcongr : ∑ x ∈ Finset.univ.erase a, (p x).toReal * Real.exp (θ * φ x) =
        ∑ x ∈ Finset.univ.erase a, (p x).toReal :=
      Finset.sum_congr rfl fun x hx ↦ by
        dsimp [φ]; rw [ite_eq_right (Finset.ne_of_mem_erase hx), mul_zero, Real.exp_zero, mul_one]
    have hsum := Finset.add_sum_erase Finset.univ (fun x : α ↦ (p x).toReal) (Finset.mem_univ a)
    rw [p.sum_toReal_eq_one] at hsum; rw [ha_term, hcongr]; linarith
  have hexp_sum : ∀ θ : ℝ, (∑ x : α, (expTilt p φ θ x).toReal * φ x) =
      pₐ * Real.exp θ / (pₐ * Real.exp θ + (1 - pₐ)) := fun θ ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    have hrest : ∑ x ∈ Finset.univ.erase a, (expTilt p φ θ x).toReal * φ x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        dsimp [φ]; rw [ite_eq_right (Finset.ne_of_mem_erase hx), mul_zero]
    rw [hrest, add_zero, toReal_expTilt_apply, hZ_eq θ]
    dsimp [φ, pₐ]; rw [ite_eq_left rfl, mul_one, mul_one]
  let f : ℝ → ℝ := fun θ ↦
    θ * (pₐ * Real.exp θ / (pₐ * Real.exp θ + (1 - pₐ))) - Real.log (pₐ * Real.exp θ + (1 - pₐ))
  have hf_eq : ∀ θ : ℝ, (klDiv (expTilt p φ θ).toMeasure p.toMeasure).toReal = f θ :=
    fun θ ↦ by rw [toReal_klDiv_expTilt, hexp_sum θ, hZ_eq θ]
  have hdenom_pos : ∀ θ : ℝ, 0 < pₐ * Real.exp θ + (1 - pₐ) := fun θ ↦
    add_pos (mul_pos ha_pos (Real.exp_pos θ)) h1pa_pos
  have hf_cont : Continuous f :=
    (continuous_id.mul (Continuous.div (continuous_const.mul Real.continuous_exp)
      ((continuous_const.mul Real.continuous_exp).add continuous_const)
      fun θ ↦ (hdenom_pos θ).ne')).sub
      (Continuous.log ((continuous_const.mul Real.continuous_exp).add continuous_const)
        fun θ ↦ (hdenom_pos θ).ne')
  have hf_zero : f 0 = 0 := by dsimp [f]; simp [pₐ]
  have hf_tendsto : Filter.Tendsto f Filter.atTop (nhds (-Real.log pₐ)) := by
    have h_rewrite : ∀ θ : ℝ,
        f θ = -((1 - pₐ) * (θ * Real.exp (-θ)) / (pₐ + (1 - pₐ) * Real.exp (-θ))) -
          Real.log (pₐ + (1 - pₐ) * Real.exp (-θ)) := fun θ ↦ by
      have hexp_ne : Real.exp θ ≠ 0 := (Real.exp_pos θ).ne'
      have hden1 : pₐ * Real.exp θ + (1 - pₐ) ≠ 0 := (hdenom_pos θ).ne'
      have hden2 : pₐ + (1 - pₐ) * Real.exp (-θ) ≠ 0 :=
        (add_pos ha_pos (mul_pos h1pa_pos (Real.exp_pos (-θ)))).ne'
      have hprod : pₐ * Real.exp θ + (1 - pₐ) =
          Real.exp θ * (pₐ + (1 - pₐ) * Real.exp (-θ)) := by
        rw [mul_add, mul_left_comm (Real.exp θ) (1 - pₐ), ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, mul_one, mul_comm pₐ]
      dsimp [f]; rw [hprod, Real.log_mul hexp_ne hden2, Real.log_exp, ← hprod]
      have hrat : θ * (pₐ * Real.exp θ / (pₐ * Real.exp θ + (1 - pₐ))) - θ =
          -((1 - pₐ) * (θ * Real.exp (-θ)) / (pₐ + (1 - pₐ) * Real.exp (-θ))) := by
        rw [Real.exp_neg θ]; field_simp; ring
      linarith
    rw [show f = fun θ : ℝ ↦
        -((1 - pₐ) * (θ * Real.exp (-θ)) / (pₐ + (1 - pₐ) * Real.exp (-θ))) -
          Real.log (pₐ + (1 - pₐ) * Real.exp (-θ)) from funext h_rewrite]
    have hmul_exp : Filter.Tendsto (fun θ : ℝ ↦ θ * Real.exp (-θ)) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hden_lim : Filter.Tendsto (fun θ : ℝ ↦ pₐ + (1 - pₐ) * Real.exp (-θ))
        Filter.atTop (nhds pₐ) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero)
    have hfirst : Filter.Tendsto
        (fun θ : ℝ ↦ -((1 - pₐ) * (θ * Real.exp (-θ)) / (pₐ + (1 - pₐ) * Real.exp (-θ))))
        Filter.atTop (nhds 0) := by
      simpa only [Pi.div_apply, mul_zero, zero_div, neg_zero] using
        (((tendsto_const_nhds (x := 1 - pₐ)).mul hmul_exp).div hden_lim ha_pos.ne').neg
    have hsecond : Filter.Tendsto (fun θ : ℝ ↦ Real.log (pₐ + (1 - pₐ) * Real.exp (-θ)))
        Filter.atTop (nhds (Real.log pₐ)) :=
      (Real.continuousAt_log ha_pos.ne').tendsto.comp hden_lim
    simpa only [zero_sub] using hfirst.sub hsecond
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 hf_tendsto).1 Δ hΔ_lt)
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := intermediate_value_Icc (le_max_right M 0) hf_cont.continuousOn
    ⟨by rw [hf_zero]; exact hΔ_nonneg, (hM (max M 0) (le_max_left M 0)).le⟩
  exact ⟨θ, hθ_mem.1, (hf_eq θ).trans hθ_eq, klDiv_expTilt_ne_top p φ θ⟩

/-- **Universal minimum-atom target-KL existence**: on any finite measurable singleton space `α`
with `2 ≤ Fintype.card α`, for every full-support `p : PMF α` and every `0 ≤ Δ < log |α|`,
there exists `q : PMF α` with `klDiv q.toMeasure p.toMeasure ≠ ⊤` and
`(klDiv q.toMeasure p.toMeasure).toReal = Δ`. -/
theorem exists_pmf_klDiv_eq_of_card_ge_two {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (hcard : 2 ≤ Fintype.card α) (p : PMF α) (hp : ∀ x, 0 < p x)
    {Δ : ℝ} (hΔ_nonneg : 0 ≤ Δ) (hΔ_lt : Δ < Real.log (Fintype.card α)) :
    ∃ q : PMF α,
      (klDiv q.toMeasure p.toMeasure).toReal = Δ ∧ klDiv q.toMeasure p.toMeasure ≠ ⊤ := by
  classical
  have _ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a, _, ha_min⟩ := Finset.exists_min_image Finset.univ (fun x : α ↦ (p x).toReal)
    Finset.univ_nonempty
  have ha_pos : 0 < (p a).toReal := ENNReal.toReal_pos (hp a).ne' (p.apply_ne_top a)
  have hcard_pos : (0 : ℝ) < Fintype.card α := by exact_mod_cast (by omega : 0 < Fintype.card α)
  have hcard_mul_le : (Fintype.card α : ℝ) * (p a).toReal ≤ 1 :=
    calc (Fintype.card α : ℝ) * (p a).toReal
        = ∑ _x : α, (p a).toReal := by simp
      _ ≤ ∑ x : α, (p x).toReal := Finset.sum_le_sum fun x _ ↦ ha_min x (Finset.mem_univ x)
      _ = 1 := p.sum_toReal_eq_one
  have ha_le_inv : (p a).toReal ≤ 1 / (Fintype.card α : ℝ) :=
    (le_div_iff₀ hcard_pos).mpr (by simpa [mul_comm] using hcard_mul_le)
  have ha_lt : (p a).toReal < 1 := ha_le_inv.trans_lt
    ((div_lt_one hcard_pos).mpr (by exact_mod_cast (by omega : 1 < Fintype.card α)))
  have hlog_le : Real.log (Fintype.card α) ≤ -Real.log (p a).toReal := by
    rw [← neg_neg (Real.log (Fintype.card α)), ← Real.log_inv, ← one_div]
    exact neg_le_neg (Real.log_le_log ha_pos ha_le_inv)
  obtain ⟨θ, _, hkl_eq, hkl_ne⟩ :=
    exists_expTilt_indicator_klDiv_eq p a ha_pos ha_lt hΔ_nonneg (hΔ_lt.trans_le hlog_le)
  exact ⟨expTilt p (fun x ↦ @ite ℝ (x = a) (Classical.propDecidable _) 1 0) θ, hkl_eq, hkl_ne⟩

end TargetKLExistence

/-! ### Quadratic KL bound and Jensen–Shannon Pinsker comparison -/

section JensenShannonYield

/-- Quadratic upper bound on the relative-entropy generator: `klFun u ≤ (u - 1) ^ 2` for all
`u ≥ 0`. -/
theorem klFun_le_sq_sub_one {u : ℝ} (hu : 0 ≤ u) : klFun u ≤ (u - 1) ^ 2 := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · rw [klFun_zero]; norm_num
  · rw [klFun_apply]
    have hlog : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    nlinarith

private lemma sum_sq_le_sq_sum_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hfs
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq']
    linarith [ih hfs, mul_nonneg (mul_nonneg zero_le_two hfa) hsum]

/-- Minimum-atom $\ell_1^2$ upper bound on relative entropy: if `p x ≥ p₀ > 0` for all `x : α`,
then
`(klDiv q.toMeasure p.toMeasure).toReal ≤ (1 / p₀) * (∑ x, |(q x).toReal - (p x).toReal|) ^ 2`. -/
theorem toReal_klDiv_le_inv_mul_tvSq {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {q p : PMF α} {p₀ : ℝ} (hp₀ : 0 < p₀) (hp : ∀ x, p₀ ≤ (p x).toReal) :
    (klDiv q.toMeasure p.toMeasure).toReal ≤
      (1 / p₀) * (∑ x : α, |(q x).toReal - (p x).toReal|) ^ 2 := by
  have hp_ne : ∀ x : α, p.toMeasure {x} ≠ 0 := fun x ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
    intro h0; have hle := hp x; rw [h0, ENNReal.toReal_zero] at hle; linarith
  rw [TauCeti.klDiv_eq_sum_klFun_singleton hp_ne]
  have hfin : ∀ x ∈ (Finset.univ : Finset α),
      ENNReal.ofReal (klFun ((q.toMeasure {x} / p.toMeasure {x}).toReal)) *
        p.toMeasure {x} ≠ ⊤ := fun x _ ↦
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [ENNReal.toReal_sum hfin]
  have hterm : ∀ x : α,
      (ENNReal.ofReal (klFun ((q.toMeasure {x} / p.toMeasure {x}).toReal)) *
        p.toMeasure {x}).toReal ≤
        (1 / p₀) * |(q x).toReal - (p x).toReal| ^ 2 := fun x ↦ by
    have hpx_pos : 0 < (p x).toReal := hp₀.trans_le (hp x)
    have hratio_nn : 0 ≤ (q x).toReal / (p x).toReal :=
      div_nonneg ENNReal.toReal_nonneg hpx_pos.le
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      ENNReal.toReal_div, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (klFun_nonneg hratio_nn)]
    have hkl_le : klFun ((q x).toReal / (p x).toReal) * (p x).toReal ≤
        ((q x).toReal - (p x).toReal) ^ 2 / (p x).toReal :=
      (mul_le_mul_of_nonneg_right (klFun_le_sq_sub_one hratio_nn) hpx_pos.le).trans_eq
        (by field_simp)
    have hdiv_le : ((q x).toReal - (p x).toReal) ^ 2 / (p x).toReal ≤
        (1 / p₀) * |(q x).toReal - (p x).toReal| ^ 2 := by
      rw [one_div_mul_eq_div, sq_abs]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hp₀ (hp x)
    exact hkl_le.trans hdiv_le
  calc ∑ x : α,
        (ENNReal.ofReal (klFun ((q.toMeasure {x} / p.toMeasure {x}).toReal)) *
          p.toMeasure {x}).toReal
      ≤ ∑ x : α, (1 / p₀) * |(q x).toReal - (p x).toReal| ^ 2 :=
        Finset.sum_le_sum fun x _ ↦ hterm x
    _ = (1 / p₀) * ∑ x : α, |(q x).toReal - (p x).toReal| ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ (1 / p₀) * (∑ x : α, |(q x).toReal - (p x).toReal|) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (sum_sq_le_sq_sum_nonneg Finset.univ fun _ _ ↦ abs_nonneg _)
          (one_div_nonneg.mpr hp₀.le)

private lemma ofReal_sum_sub_eq_measure_sub {α : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ ν : PMF α) (s : Finset α) (hs : ∀ x ∈ s, (ν x).toReal ≤ (μ x).toReal) :
    ENNReal.ofReal (∑ x ∈ s, ((μ x).toReal - (ν x).toReal)) =
      μ.toMeasure (s : Set α) - ν.toMeasure (s : Set α) := by
  have _ : DiscreteMeasurableSpace α := ⟨fun t ↦ t.toFinite.measurableSet⟩
  have hmeas_sum : ∀ (ρ : PMF α), ρ.toMeasure (s : Set α) = ∑ x ∈ s, ρ.toMeasure {x} :=
    fun ρ ↦ by rw [← sum_measure_singleton]
  have hle : ν.toMeasure (s : Set α) ≤ μ.toMeasure (s : Set α) := by
    rw [hmeas_sum, hmeas_sum]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
    exact (ENNReal.toReal_le_toReal (ν.apply_ne_top x) (μ.apply_ne_top x)).mp (hs x hx)
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ.toMeasure _),
    ← ENNReal.ofReal_toReal (measure_ne_top ν.toMeasure _),
    ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
  congr 1
  rw [hmeas_sum, hmeas_sum,
    ENNReal.toReal_sum (fun x _ ↦ measure_ne_top μ.toMeasure _),
    ENNReal.toReal_sum (fun x _ ↦ measure_ne_top ν.toMeasure _),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]

private lemma ofReal_sum_abs_sub_le_etvDist {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (q p : PMF α) :
    ENNReal.ofReal (∑ x : α, |(q x).toReal - (p x).toReal|) ≤
      etvDist q.toMeasure p.toMeasure := by
  classical
  have _ : DiscreteMeasurableSpace α := ⟨fun t ↦ t.toFinite.measurableSet⟩
  let sPos : Finset α := Finset.univ.filter fun x ↦ (p x).toReal ≤ (q x).toReal
  let sNeg : Finset α := Finset.univ.filter fun x ↦ ¬ (p x).toReal ≤ (q x).toReal
  have hsplit : (∑ x : α, |(q x).toReal - (p x).toReal|) =
      (∑ x ∈ sPos, ((q x).toReal - (p x).toReal)) +
        ∑ x ∈ sNeg, ((p x).toReal - (q x).toReal) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ (p x).toReal ≤ (q x).toReal)]
    congr 1
    · exact Finset.sum_congr rfl fun x hx ↦
        abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hx).2)
    · refine Finset.sum_congr rfl fun x hx ↦ ?_; rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge (Finset.mem_filter.mp hx).2))
  have hpos_eq := ofReal_sum_sub_eq_measure_sub q p sPos fun _ hx ↦ (Finset.mem_filter.mp hx).2
  have hneg_eq := ofReal_sum_sub_eq_measure_sub p q sNeg fun _ hx ↦
    le_of_not_ge (Finset.mem_filter.mp hx).2
  rw [hsplit, ENNReal.ofReal_add
    (Finset.sum_nonneg fun x hx ↦ sub_nonneg.mpr (Finset.mem_filter.mp hx).2)
    (Finset.sum_nonneg fun x hx ↦ sub_nonneg.mpr (le_of_not_ge (Finset.mem_filter.mp hx).2)),
    hpos_eq, hneg_eq, etvDist_eq_iSup_sub_add_iSup_sub]
  exact add_le_add
    (le_iSup₂ (f := fun s (_ : MeasurableSet s) ↦ q.toMeasure s - p.toMeasure s)
      (sPos : Set α) MeasurableSet.of_discrete)
    (le_iSup₂ (f := fun s (_ : MeasurableSet s) ↦ p.toMeasure s - q.toMeasure s)
      (sNeg : Set α) MeasurableSet.of_discrete)

/-- **Jensen–Shannon Pinsker comparison bound**: on any finite measurable singleton space `α`,
if `p x ≥ p₀ > 0` for all `x : α`, then
`(p₀ / 8) * (klDiv q.toMeasure p.toMeasure).toReal ≤`
`(jensenShannonDiv q.toMeasure p.toMeasure).toReal`. -/
theorem jensenShannonDiv_ge_mul_klDiv {α : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {q p : PMF α} {p₀ : ℝ} (hp₀ : 0 < p₀) (hp : ∀ x, p₀ ≤ (p x).toReal) :
    (p₀ / 8) * (klDiv q.toMeasure p.toMeasure).toReal ≤
      (jensenShannonDiv q.toMeasure p.toMeasure).toReal := by
  let _ : Fintype α := Fintype.ofFinite α
  have hsum_nn : 0 ≤ ∑ x : α, |(q x).toReal - (p x).toReal| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have htv_sq : ENNReal.ofReal ((∑ x : α, |(q x).toReal - (p x).toReal|) ^ 2) ≤
      8 * jensenShannonDiv q.toMeasure p.toMeasure := by
    rw [ENNReal.ofReal_pow hsum_nn]
    exact (pow_le_pow_left' (ofReal_sum_abs_sub_le_etvDist q p) 2).trans
      etvDist_sq_le_eight_mul_jensenShannonDiv
  have htv_sq_real : (∑ x : α, |(q x).toReal - (p x).toReal|) ^ 2 ≤
      8 * (jensenShannonDiv q.toMeasure p.toMeasure).toReal := by
    have htop : (8 : ℝ≥0∞) * jensenShannonDiv q.toMeasure p.toMeasure ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top jensenShannonDiv_ne_top
    have hle := ENNReal.toReal_mono htop htv_sq
    rwa [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hle
  have hmul : (klDiv q.toMeasure p.toMeasure).toReal ≤
      (1 / p₀) * (8 * (jensenShannonDiv q.toMeasure p.toMeasure).toReal) :=
    (toReal_klDiv_le_inv_mul_tvSq (q := q) hp₀ hp).trans
      (mul_le_mul_of_nonneg_left htv_sq_real (one_div_nonneg.mpr hp₀.le))
  have hp₀_ne : p₀ ≠ 0 := hp₀.ne'
  calc (p₀ / 8) * (klDiv q.toMeasure p.toMeasure).toReal
      ≤ (p₀ / 8) * ((1 / p₀) * (8 * (jensenShannonDiv q.toMeasure p.toMeasure).toReal)) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = (jensenShannonDiv q.toMeasure p.toMeasure).toReal := by field_simp

end JensenShannonYield

/-! ### Feinstein's threshold random-coding bound for general discrete channels -/

section NonDMCFeinstein

private lemma piSplit_toReal_coord {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (μ : PMF α) (i : ι) (a : α) (rest : {k // k ≠ i} → α) :
    (PMF.pi (fun _ : ι ↦ μ) ((Equiv.piSplitAt i (fun _ ↦ α)).symm (a, rest))).toReal =
      (μ a).toReal * (PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest).toReal := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ α)).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : eqv (a, rest) i = a := by simp [eqv]
  rw [hi]; congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {k : ι // k ≠ i} :=
    { toFun := fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
      invFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]; refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : eqv (a, rest) k.1 = rest k := by simp [eqv, k.2]
  change (μ (eqv (a, rest) k.1)).toReal = (μ (rest k)).toReal; rw [hk]

private lemma sum_pi_eval_mul_coord {α : Type*} [Fintype α] (M : ℕ) (μ : PMF α)
    (g : α → ℝ) (m : Fin M) :
    (∑ c : Fin M → α, (PMF.pi (fun _ : Fin M ↦ μ) c).toReal * g (c m)) =
      ∑ a : α, (μ a).toReal * g a := by
  let eqv := (Equiv.piSplitAt m (fun _ : Fin M ↦ α)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : α) (rest : {k : Fin M // k ≠ m} → α),
      (PMF.pi (fun _ : Fin M ↦ μ) (eqv (a, rest))).toReal * g (eqv (a, rest) m) =
        ((μ a).toReal * g a) * (PMF.pi (fun _ : {k // k ≠ m} ↦ μ) rest).toReal :=
    fun a rest ↦ by
      have hm : eqv (a, rest) m = a := by simp [eqv]
      rw [hm, piSplit_toReal_coord μ m a rest]; ring
  simp_rw [hterm, ← Finset.mul_sum, (PMF.pi (fun _ : {k // k ≠ m} ↦ μ)).sum_toReal_eq_one,
    mul_one]

private lemma sum_pi_pair_mul_coord {α : Type*} [Fintype α] {M : ℕ} (μ : PMF α)
    {m m' : Fin M} (hne : m' ≠ m) (G : α → α → ℝ) :
    (∑ c : Fin M → α, (PMF.pi (fun _ : Fin M ↦ μ) c).toReal * G (c m) (c m')) =
      ∑ a : α, ∑ b : α, (μ a).toReal * (μ b).toReal * G a b := by
  let eqv1 := (Equiv.piSplitAt m (fun _ : Fin M ↦ α)).symm
  let j₀ : {j : Fin M // j ≠ m} := ⟨m', hne⟩
  rw [← eqv1.sum_comp, Fintype.sum_prod_type]
  have hs1 : ∀ (a : α) (rest : {j : Fin M // j ≠ m} → α),
      (PMF.pi (fun _ : Fin M ↦ μ) (eqv1 (a, rest))).toReal *
          G (eqv1 (a, rest) m) (eqv1 (a, rest) m') =
        (μ a).toReal * ((PMF.pi (fun _ : {j // j ≠ m} ↦ μ) rest).toReal * G a (rest j₀)) :=
    fun a rest ↦ by
      have h1 : eqv1 (a, rest) m = a := by simp [eqv1]
      have h2 : eqv1 (a, rest) m' = rest j₀ := by simp [eqv1, j₀, hne]
      rw [h1, h2, piSplit_toReal_coord μ m a rest]; ring
  simp_rw [hs1, ← Finset.mul_sum]
  let eqv2 := (Equiv.piSplitAt j₀ (fun _ : {j : Fin M // j ≠ m} ↦ α)).symm
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h2 : (∑ rest : {j : Fin M // j ≠ m} → α,
      (PMF.pi (fun _ : {j // j ≠ m} ↦ μ) rest).toReal * G a (rest j₀)) =
      ∑ b : α, (μ b).toReal * G a b := by
    rw [← eqv2.sum_comp, Fintype.sum_prod_type]
    have hs2 : ∀ (b : α) (rest2 : {k // k ≠ j₀} → α),
        (PMF.pi (fun _ : {j // j ≠ m} ↦ μ) (eqv2 (b, rest2))).toReal *
            G a (eqv2 (b, rest2) j₀) =
          ((μ b).toReal * G a b) * (PMF.pi (fun _ : {k // k ≠ j₀} ↦ μ) rest2).toReal :=
      fun b rest2 ↦ by
        have hj0 : eqv2 (b, rest2) j₀ = b := by simp [eqv2]
        rw [hj0, piSplit_toReal_coord μ j₀ b rest2]; ring
    simp_rw [hs2, ← Finset.mul_sum, (PMF.pi (fun _ : {k // k ≠ j₀} ↦ μ)).sum_toReal_eq_one,
      mul_one]
  rw [h2, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma exists_le_of_pmf_expectation_le_coord {α : Type*} [Fintype α] (μ : PMF α)
    {f : α → ℝ} {B : ℝ} (hle : ∑ a : α, (μ a).toReal * f a ≤ B) :
    ∃ a : α, f a ≤ B := by
  by_contra hall; push Not at hall
  obtain ⟨a₀, ha₀⟩ := μ.support_nonempty
  have ha₀_pos : 0 < (μ a₀).toReal :=
    ENNReal.toReal_pos ((μ.mem_support_iff a₀).mp ha₀) (μ.apply_ne_top a₀)
  have hstrict : ∑ a : α, (μ a).toReal * B < ∑ a : α, (μ a).toReal * f a :=
    Finset.sum_lt_sum (fun a _ ↦ mul_le_mul_of_nonneg_left (hall a).le ENNReal.toReal_nonneg)
      ⟨a₀, Finset.mem_univ a₀, mul_lt_mul_of_pos_left (hall a₀) ha₀_pos⟩
  rw [← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul] at hstrict; linarith

private lemma channel_threshold_false_alarm_le {X Y : Type*} [Fintype X] [Fintype Y]
    (pX : PMF X) (W : X → PMF Y) (τ : ℝ) :
    (∑ x' : X, ∑ y : Y,
      if Real.exp τ * (channelOutputPMF pX W y).toReal < (W x' y).toReal
        then (pX x').toReal * (channelOutputPMF pX W y).toReal else 0) ≤ Real.exp (-τ) := by
  set qY : PMF Y := channelOutputPMF pX W
  have hpt : ∀ (x' : X) (y : Y),
      (if Real.exp τ * (qY y).toReal < (W x' y).toReal
        then (pX x').toReal * (qY y).toReal else 0) ≤
        Real.exp (-τ) * ((pX x').toReal * (W x' y).toReal) := fun x' y ↦ by
    split_ifs with hlt
    · have hle : (qY y).toReal ≤ Real.exp (-τ) * (W x' y).toReal := by
        have hmul := mul_le_mul_of_nonneg_left hlt.le (Real.exp_pos (-τ)).le
        rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
      calc (pX x').toReal * (qY y).toReal
          ≤ (pX x').toReal * (Real.exp (-τ) * (W x' y).toReal) :=
            mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg
        _ = Real.exp (-τ) * ((pX x').toReal * (W x' y).toReal) := by ring
    · exact mul_nonneg (Real.exp_pos (-τ)).le
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hmul_eq :
      Real.exp (-τ) * ∑ x' : X, (pX x').toReal * ∑ y : Y, (W x' y).toReal =
        ∑ x' : X, ∑ y : Y, Real.exp (-τ) * ((pX x').toReal * (W x' y).toReal) := by
    simp_rw [Finset.mul_sum]
  calc (∑ x' : X, ∑ y : Y,
        if Real.exp τ * (qY y).toReal < (W x' y).toReal
          then (pX x').toReal * (qY y).toReal else 0)
      ≤ ∑ x' : X, ∑ y : Y, Real.exp (-τ) * ((pX x').toReal * (W x' y).toReal) :=
        Finset.sum_le_sum fun x' _ ↦ Finset.sum_le_sum fun y _ ↦ hpt x' y
    _ = Real.exp (-τ) * ∑ x' : X, (pX x').toReal * ∑ y : Y, (W x' y).toReal := hmul_eq.symm
    _ = Real.exp (-τ) := by
        simp_rw [(W _).sum_toReal_eq_one, mul_one, pX.sum_toReal_eq_one, mul_one]

private lemma thresholdDecoder_union_bound {X Y : Type*} {M : ℕ} (hM : 0 < M)
    (W : X → PMF Y) (qY : PMF Y) (τ : ℝ) (c : Fin M → X) (m : Fin M) (y : Y) :
    let dec : Y → Fin M := fun y' ↦
      if h : ∃ k : Fin M, Real.exp τ * (qY y').toReal < (W (c k) y').toReal
        then h.choose else ⟨0, hM⟩
    (if dec y = m then (0 : ℝ) else 1) ≤
      (if (W (c m) y).toReal ≤ Real.exp τ * (qY y).toReal then 1 else 0) +
        ∑ m' ∈ Finset.univ.erase m,
          (if Real.exp τ * (qY y).toReal < (W (c m') y).toReal then 1 else 0) := by
  intro dec
  have hsum_nn : 0 ≤ ∑ m' ∈ Finset.univ.erase m,
      if Real.exp τ * (qY y).toReal < (W (c m') y).toReal then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact zero_le_one; exact le_rfl]
  have hmiss_nn : 0 ≤ if (W (c m) y).toReal ≤ Real.exp τ * (qY y).toReal
      then (1 : ℝ) else 0 := by split_ifs <;> [exact zero_le_one; exact le_rfl]
  by_cases hgm : dec y = m
  · rw [ite_eq_left hgm]; exact add_nonneg hmiss_nn hsum_nn
  · rw [ite_eq_right hgm]
    by_cases hle : (W (c m) y).toReal ≤ Real.exp τ * (qY y).toReal
    · rw [ite_eq_left hle]; linarith
    · have hex : ∃ k : Fin M, Real.exp τ * (qY y).toReal < (W (c k) y).toReal :=
        ⟨m, not_le.mp hle⟩
      have hdec_eq : dec y = hex.choose := dite_eq_left hex
      have hmem : hex.choose ∈ Finset.univ.erase m :=
        Finset.mem_erase.mpr ⟨hdec_eq ▸ hgm, Finset.mem_univ _⟩
      have h1 : (1 : ℝ) ≤ ∑ m' ∈ Finset.univ.erase m,
          if Real.exp τ * (qY y).toReal < (W (c m') y).toReal then 1 else 0 :=
        (ite_eq_left hex.choose_spec).symm.trans_le (Finset.single_le_sum
          (f := fun m' : Fin M ↦
            if Real.exp τ * (qY y).toReal < (W (c m') y).toReal then (1 : ℝ) else 0)
          (fun _ _ ↦ by split_ifs <;> [exact zero_le_one; exact le_rfl]) hmem)
      linarith

/-- **Feinstein's Non-Memoryless Random-Coding Bound**: for any finite alphabets `X` and `Y`,
message count `1 ≤ M`, input distribution `pX : PMF X`, arbitrary transition kernel
`W : X → PMF Y`, and real threshold `τ : ℝ`, there exist an encoder `enc : Fin M → X` and decoder
`dec : Y → Fin M` whose average decoding error probability `avgDecoderErrProb W enc dec` satisfies
`avgDecoderErrProb W enc dec ≤
  (∑ x, ∑ y, if (W x y).toReal ≤ Real.exp τ * (channelOutputPMF pX W y).toReal
    then (pX x).toReal * (W x y).toReal else 0) + ((M : ℝ) - 1) * Real.exp (-τ)`. -/
theorem exists_code_avgDecoderErrProb_le_of_threshold {X Y : Type*} [Fintype X] [Fintype Y]
    {M : ℕ} (hM : 1 ≤ M) (pX : PMF X) (W : X → PMF Y) (τ : ℝ) :
    ∃ (enc : Fin M → X) (dec : Y → Fin M),
      avgDecoderErrProb W enc dec ≤
        (∑ x : X, ∑ y : Y,
          if (W x y).toReal ≤ Real.exp τ * (channelOutputPMF pX W y).toReal
            then (pX x).toReal * (W x y).toReal else 0) +
          ((M : ℝ) - 1) * Real.exp (-τ) := by
  classical
  obtain ⟨x₀, _⟩ := pX.support_nonempty
  have _ : Nonempty X := ⟨x₀⟩
  have hM_pos : 0 < M := hM
  set qY : PMF Y := channelOutputPMF pX W
  set codePMF : PMF (Fin M → X) := PMF.pi fun _ : Fin M ↦ pX
  set Pmiss : ℝ := ∑ x : X, ∑ y : Y,
    if (W x y).toReal ≤ Real.exp τ * (qY y).toReal then (pX x).toReal * (W x y).toReal else 0
  let dec : (Fin M → X) → Y → Fin M := fun c y ↦
    if h : ∃ k : Fin M, Real.exp τ * (qY y).toReal < (W (c k) y).toReal
      then h.choose else ⟨0, hM_pos⟩
  have hcode_exp : ∀ m : Fin M,
      (∑ c : Fin M → X, (codePMF c).toReal * decoderErrProb W c (dec c) m) ≤
        Pmiss + ((M : ℝ) - 1) * Real.exp (-τ) := fun m ↦ by
    have hpt_c : ∀ c : Fin M → X,
        decoderErrProb W c (dec c) m ≤
          (∑ y : Y, if (W (c m) y).toReal ≤ Real.exp τ * (qY y).toReal
            then (W (c m) y).toReal else 0) +
          ∑ m' ∈ Finset.univ.erase m, ∑ y : Y,
            if Real.exp τ * (qY y).toReal < (W (c m') y).toReal
              then (W (c m) y).toReal else 0 := fun c ↦ by
      rw [decoderErrProb_def]
      calc (∑ y : Y, if dec c y = m then 0 else (W (c m) y).toReal)
          ≤ ∑ y : Y, (W (c m) y).toReal *
              ((if (W (c m) y).toReal ≤ Real.exp τ * (qY y).toReal then 1 else 0) +
                ∑ m' ∈ Finset.univ.erase m,
                  if Real.exp τ * (qY y).toReal < (W (c m') y).toReal then 1 else 0) :=
            Finset.sum_le_sum fun y _ ↦ by
              have hmul := mul_le_mul_of_nonneg_left
                (thresholdDecoder_union_bound hM_pos W qY τ c m y)
                (ENNReal.toReal_nonneg (a := W (c m) y))
              split_ifs at hmul ⊢ <;> linarith
        _ = _ := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1
            · exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
            · rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun m' _ ↦ Finset.sum_congr rfl fun y _ ↦ by
                split_ifs <;> simp
    have hexp_split :
        (∑ c : Fin M → X, (codePMF c).toReal * decoderErrProb W c (dec c) m) ≤
        (∑ c : Fin M → X, (codePMF c).toReal *
          ∑ y : Y, if (W (c m) y).toReal ≤ Real.exp τ * (qY y).toReal
            then (W (c m) y).toReal else 0) +
        ∑ m' ∈ Finset.univ.erase m, ∑ c : Fin M → X, (codePMF c).toReal *
          ∑ y : Y, if Real.exp τ * (qY y).toReal < (W (c m') y).toReal
            then (W (c m) y).toReal else 0 := by
      refine (Finset.sum_le_sum fun c _ ↦
        mul_le_mul_of_nonneg_left (hpt_c c) ENNReal.toReal_nonneg).trans_eq ?_
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
    have hterm1 :
        (∑ c : Fin M → X, (codePMF c).toReal *
          ∑ y : Y, if (W (c m) y).toReal ≤ Real.exp τ * (qY y).toReal
            then (W (c m) y).toReal else 0) = Pmiss := by
      rw [show codePMF = PMF.pi (fun _ : Fin M ↦ pX) from rfl,
        sum_pi_eval_mul_coord M pX
          (fun x ↦ ∑ y : Y, if (W x y).toReal ≤ Real.exp τ * (qY y).toReal
            then (W x y).toReal else 0) m]
      refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
    have hterm2 : ∀ m' ∈ Finset.univ.erase m,
        (∑ c : Fin M → X, (codePMF c).toReal *
          ∑ y : Y, if Real.exp τ * (qY y).toReal < (W (c m') y).toReal
            then (W (c m) y).toReal else 0) ≤ Real.exp (-τ) := fun m' hm' ↦ by
      rw [show codePMF = PMF.pi (fun _ : Fin M ↦ pX) from rfl,
        sum_pi_pair_mul_coord pX (Finset.mem_erase.mp hm').1
          (fun xm xm' ↦ ∑ y : Y, if Real.exp τ * (qY y).toReal < (W xm' y).toReal
            then (W xm y).toReal else 0),
        Finset.sum_comm]
      have hpair_eq :
          (∑ xm' : X, ∑ xm : X, (pX xm).toReal * (pX xm').toReal *
            ∑ y : Y, if Real.exp τ * (qY y).toReal < (W xm' y).toReal
              then (W xm y).toReal else 0) =
          ∑ x' : X, ∑ y : Y, if Real.exp τ * (qY y).toReal < (W x' y).toReal
            then (pX x').toReal * (qY y).toReal else 0 := by
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs with hlt
        · rw [← (toReal_channelOutputPMF_apply pX W y).symm, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · simp
      rw [hpair_eq]; exact channel_threshold_false_alarm_le pX W τ
    have hsum2 :
        (∑ m' ∈ Finset.univ.erase m, ∑ c : Fin M → X, (codePMF c).toReal *
          ∑ y : Y, if Real.exp τ * (qY y).toReal < (W (c m') y).toReal
            then (W (c m) y).toReal else 0) ≤ ((M : ℝ) - 1) * Real.exp (-τ) := by
      refine (Finset.sum_le_sum fun m' hm' ↦ hterm2 m' hm').trans_eq ?_
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hM, Nat.cast_one]
    linarith
  have havg_exp :
      (∑ c : Fin M → X, (codePMF c).toReal * avgDecoderErrProb W c (dec c)) ≤
        Pmiss + ((M : ℝ) - 1) * Real.exp (-τ) := by
    have hc : ∀ c : Fin M → X,
        (codePMF c).toReal * avgDecoderErrProb W c (dec c) =
          (∑ m : Fin M, (codePMF c).toReal * decoderErrProb W c (dec c) m) / (M : ℝ) :=
      fun c ↦ by rw [avgDecoderErrProb_def, ← mul_div_assoc, Finset.mul_sum]
    simp_rw [hc, ← Finset.sum_div]
    rw [Finset.sum_comm, div_le_iff₀ (Nat.cast_pos.mpr hM_pos)]
    refine (Finset.sum_le_sum fun m _ ↦ hcode_exp m).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  obtain ⟨c₀, hc₀⟩ := exists_le_of_pmf_expectation_le_coord codePMF havg_exp
  exact ⟨c₀, dec c₀, hc₀⟩

end NonDMCFeinstein

/-! ### Concrete Bernoulli tilting and channel-coding witnesses -/

section Witnesses

/-- Concrete witness on `Bool` evaluating `expTilt` at `θ = Real.log 3` on
`PMF.uniformFintype Bool` with indicator `fun b ↦ if b then 1 else 0`, verifying tilted weights
`(3 / 4, 1 / 4)` and `jensenShannonDiv_ge_mul_klDiv` (`p₀ = 1 / 2`). -/
theorem bernoulliTiltWitness :
    let p : PMF Bool := PMF.uniformFintype Bool
    let φ : Bool → ℝ := fun b ↦ if b then 1 else 0
    let q : PMF Bool := expTilt p φ (Real.log 3)
    tiltPartition p φ (Real.log 3) = 2 ∧
      (q true).toReal = 3 / 4 ∧
      (q false).toReal = 1 / 4 ∧
      (klDiv q.toMeasure p.toMeasure).toReal = (3 / 4 : ℝ) * Real.log 3 - Real.log 2 ∧
      ((1 / 2 : ℝ) / 8) * (klDiv q.toMeasure p.toMeasure).toReal ≤
        (jensenShannonDiv q.toMeasure p.toMeasure).toReal := by
  intro p φ q
  have hp_val : ∀ b : Bool, (p b).toReal = 1 / 2 := fun b ↦ by simp [p, PMF.uniformFintype_apply]
  have hZ : tiltPartition p φ (Real.log 3) = 2 := by
    rw [tiltPartition_def, Fintype.sum_bool]
    simp only [φ, hp_val, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, Real.exp_zero,
      Real.exp_log (by norm_num : (0 : ℝ) < 3)]; norm_num
  have hqt : (q true).toReal = 3 / 4 := by
    rw [toReal_expTilt_apply, hZ]
    simp only [φ, hp_val, ↓reduceIte, mul_one, Real.exp_log (by norm_num : (0 : ℝ) < 3)]; norm_num
  have hqf : (q false).toReal = 1 / 4 := by
    rw [toReal_expTilt_apply, hZ]
    simp only [φ, hp_val, Bool.false_eq_true, ↓reduceIte, mul_zero, Real.exp_zero]; norm_num
  have hkl : (klDiv q.toMeasure p.toMeasure).toReal = (3 / 4 : ℝ) * Real.log 3 - Real.log 2 := by
    rw [toReal_klDiv_expTilt, hZ, Fintype.sum_bool]
    change Real.log 3 * ((q true).toReal * φ true + (q false).toReal * φ false) - Real.log 2 = _
    rw [hqt, hqf]
    simp only [φ, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero]; ring
  exact ⟨hZ, hqt, hqf, hkl, jensenShannonDiv_ge_mul_klDiv (by norm_num) fun b ↦ (hp_val b).ge⟩

/-- Concrete witness on `Bool` exercising `exists_pmf_klDiv_eq_of_card_ge_two` at
`Δ = 1 / 4 < Real.log 2` against `PMF.uniformFintype Bool` and
`exists_code_avgDecoderErrProb_le_of_threshold` for `M = 2` messages across
`binarySymmetricChannel (1 / 10)` at threshold `τ = Real.log (3 / 2)`, achieving non-vacuous
average decoding error `≤ 23 / 30 < 1`. -/
theorem bernoulliCodeAndTargetKLWitness :
    (∃ q : PMF Bool,
      (klDiv q.toMeasure (PMF.uniformFintype Bool).toMeasure).toReal = 1 / 4 ∧
      klDiv q.toMeasure (PMF.uniformFintype Bool).toMeasure ≠ ⊤) ∧
    (∃ (enc : Fin 2 → Bool) (dec : Bool → Fin 2),
      avgDecoderErrProb
        (binarySymmetricChannel (1 / 10) (by norm_num) (by norm_num)) enc dec ≤ 23 / 30) := by
  refine ⟨?_, ?_⟩
  · have hp : ∀ b : Bool, 0 < PMF.uniformFintype Bool b := fun b ↦ by
      simp [PMF.uniformFintype_apply]
    have hjs_dirac := etvDist_sq_le_eight_mul_jensenShannonDiv
      (μ := Measure.dirac false) (ν := Measure.dirac true)
    rw [etvDist_dirac_left, Measure.dirac_apply' _ (measurableSet_singleton false),
      Set.indicator_of_notMem (by simp), tsub_zero, mul_one,
      jensenShannonDiv_dirac_bool_false_true] at hjs_dirac
    have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have htop : (8 : ℝ≥0∞) * ENNReal.ofReal (Real.log 2) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top
      have hle := ENNReal.toReal_mono htop hjs_dirac
      rw [ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
        ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))] at hle
      linarith
    exact exists_pmf_klDiv_eq_of_card_ge_two (by decide) (PMF.uniformFintype Bool) hp
      (by norm_num) (by rw [Fintype.card_bool, Nat.cast_ofNat]; linarith)
  · let pX : PMF Bool := PMF.uniformFintype Bool
    let W := binarySymmetricChannel (1 / 10) (by norm_num) (by norm_num)
    let τ : ℝ := Real.log (3 / 2)
    obtain ⟨enc, dec, herr⟩ :=
      exists_code_avgDecoderErrProb_le_of_threshold (M := 2) (by decide) pX W τ
    have hpX : ∀ x : Bool, (pX x).toReal = 1 / 2 := fun x ↦ by simp [pX, PMF.uniformFintype_apply]
    have hexp_τ : Real.exp τ = 3 / 2 := Real.exp_log (by norm_num)
    have hexp_neg_τ : Real.exp (-τ) = 2 / 3 := by rw [Real.exp_neg, hexp_τ]; norm_num
    have hout : ∀ y : Bool, (channelOutputPMF pX W y).toReal = 1 / 2 := fun y ↦ by
      rw [toReal_channelOutputPMF_apply, Fintype.sum_bool, hpX, hpX]
      dsimp only [W]; simp_rw [toReal_binarySymmetricChannel_apply]; cases y <;> norm_num
    have hmiss : (∑ x : Bool, ∑ y : Bool,
        if (W x y).toReal ≤ Real.exp τ * (channelOutputPMF pX W y).toReal
          then (pX x).toReal * (W x y).toReal else 0) = 1 / 10 := by
      simp_rw [hout, hexp_τ, hpX]; dsimp only [W]; simp_rw [toReal_binarySymmetricChannel_apply]
      rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]; norm_num
    exact ⟨enc, dec, herr.trans_eq (by rw [hmiss, hexp_neg_τ]; norm_num)⟩

end Witnesses

end InformationTheory
