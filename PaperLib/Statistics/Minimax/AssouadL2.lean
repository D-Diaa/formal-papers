module

public import PaperLib.Analysis.Holder.IntervalHolder
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod

import PaperLib.Probability.Coupling.DoeblinMinorization
import PaperLib.Statistics.Asymptotic.MinimaxLowerBounds
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Hellinger Tensorization and $L^2$ Assouad Hypercube Minimax Lower Bounds

This module provides non-asymptotic tools for minimax lower bounds under $L^2(\nu)$ loss:

1. **Hellinger tensorization and total-variation comparison** (`namespace InformationTheory`):
   - `InformationTheory.hellingerAffinity_prod`: multiplicativity of Hellinger affinity under
     binary product measures on general measurable spaces;
   - `InformationTheory.hellingerAffinity_pi_const`: $n$-fold i.i.d. tensorization
     $\rho(P^{\otimes n}, Q^{\otimes n}) = \rho(P, Q)^n$;
   - `InformationTheory.hellingerSq_pi_const_le`: subadditivity
     $H^2(P^{\otimes n}, Q^{\otimes n}) \le n\, H^2(P, Q)$;
   - `InformationTheory.tvDist_le_two_sqrt_hellingerSq`: total-variation bound
     $\mathrm{TV}(P, Q) \le 2 \sqrt{H^2(P, Q)}$.
2. **$L^2(\nu)$ Assouad hypercube minimax lower bounds** (`namespace ProbabilityTheory`):
   - `ProbabilityTheory.l2SqDist`, `ProbabilityTheory.l2SqDist_def`,
     `ProbabilityTheory.l2SqDist_apply`, `ProbabilityTheory.l2SqDist_eq_ofReal_integral`:
     extended-nonnegative squared $L^2(\nu)$ discrepancy;
   - `ProbabilityTheory.assouad_l2_minimax_ennreal`, `ProbabilityTheory.assouad_l2_minimax`,
     `ProbabilityTheory.assouad_l2_minimax_randomized_ennreal`, and
     `ProbabilityTheory.assouad_l2_minimax_randomized`: deterministic and randomized hypercube
     minimax lower bounds under $L^2(\nu)$ separation.
-/

public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Hellinger tensorization and total-variation bounds -/

section HellingerTensorization

private lemma hellingerAffinity_map_measurableEquiv {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (e : α ≃ᵐ β) (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    hellingerAffinity (μ.map e) (ν.map e) = hellingerAffinity μ ν := by
  set ξ := μ + ν
  have hμ : μ ≪ ξ := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hν : ν ≪ ξ := Measure.AbsolutelyContinuous.rfl.add_right' μ
  rw [hellingerAffinity_eq_integral_of_ac (hμ.map e.measurable) (hν.map e.measurable),
    e.measurableEmbedding.integral_map]
  have hrnμ := e.measurableEmbedding.rnDeriv_map μ ξ
  have hrnν := e.measurableEmbedding.rnDeriv_map ν ξ
  have hcongr : (fun x ↦
      √(((μ.map e).rnDeriv (ξ.map e) (e x)).toReal *
        ((ν.map e).rnDeriv (ξ.map e) (e x)).toReal)) =ᵐ[ξ]
      fun x ↦ √((μ.rnDeriv ξ x).toReal * (ν.rnDeriv ξ x).toReal) := by
    filter_upwards [hrnμ, hrnν] with x hxμ hxν
    rw [hxμ, hxν]
  rw [integral_congr_ae hcongr, ← hellingerAffinity_eq_integral_of_ac hμ hν]

/-- **Multiplicativity of Hellinger affinity under product measures** on general measurable
spaces:
`hellingerAffinity (μ₁.prod μ₂) (ν₁.prod ν₂) =
  hellingerAffinity μ₁ ν₁ * hellingerAffinity μ₂ ν₂`. -/
private theorem hellingerAffinity_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ ν₁ : Measure α) (μ₂ ν₂ : Measure β)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₁]
    [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₂] :
    hellingerAffinity (μ₁.prod μ₂) (ν₁.prod ν₂) =
      hellingerAffinity μ₁ ν₁ * hellingerAffinity μ₂ ν₂ := by
  set ξ₁ := μ₁ + ν₁
  set ξ₂ := μ₂ + ν₂
  have hμ₁ : μ₁ ≪ ξ₁ := Measure.AbsolutelyContinuous.rfl.add_right ν₁
  have hν₁ : ν₁ ≪ ξ₁ := Measure.AbsolutelyContinuous.rfl.add_right' μ₁
  have hμ₂ : μ₂ ≪ ξ₂ := Measure.AbsolutelyContinuous.rfl.add_right ν₂
  have hν₂ : ν₂ ≪ ξ₂ := Measure.AbsolutelyContinuous.rfl.add_right' μ₂
  let wμ : α × β → ℝ≥0∞ := fun z ↦ μ₁.rnDeriv ξ₁ z.1 * μ₂.rnDeriv ξ₂ z.2
  let wν : α × β → ℝ≥0∞ := fun z ↦ ν₁.rnDeriv ξ₁ z.1 * ν₂.rnDeriv ξ₂ z.2
  have hwμ_meas : Measurable wμ :=
    ((Measure.measurable_rnDeriv μ₁ ξ₁).comp measurable_fst).mul
      ((Measure.measurable_rnDeriv μ₂ ξ₂).comp measurable_snd)
  have hwν_meas : Measurable wν :=
    ((Measure.measurable_rnDeriv ν₁ ξ₁).comp measurable_fst).mul
      ((Measure.measurable_rnDeriv ν₂ ξ₂).comp measurable_snd)
  have hprod_μ : μ₁.prod μ₂ = (ξ₁.prod ξ₂).withDensity wμ := by
    calc μ₁.prod μ₂
        = (ξ₁.withDensity (μ₁.rnDeriv ξ₁)).prod (ξ₂.withDensity (μ₂.rnDeriv ξ₂)) := by
            rw [Measure.withDensity_rnDeriv_eq μ₁ ξ₁ hμ₁,
              Measure.withDensity_rnDeriv_eq μ₂ ξ₂ hμ₂]
      _ = (ξ₁.prod ξ₂).withDensity wμ :=
            prod_withDensity (Measure.measurable_rnDeriv μ₁ ξ₁)
              (Measure.measurable_rnDeriv μ₂ ξ₂)
  have hprod_ν : ν₁.prod ν₂ = (ξ₁.prod ξ₂).withDensity wν := by
    calc ν₁.prod ν₂
        = (ξ₁.withDensity (ν₁.rnDeriv ξ₁)).prod (ξ₂.withDensity (ν₂.rnDeriv ξ₂)) := by
            rw [Measure.withDensity_rnDeriv_eq ν₁ ξ₁ hν₁,
              Measure.withDensity_rnDeriv_eq ν₂ ξ₂ hν₂]
      _ = (ξ₁.prod ξ₂).withDensity wν :=
            prod_withDensity (Measure.measurable_rnDeriv ν₁ ξ₁)
              (Measure.measurable_rnDeriv ν₂ ξ₂)
  have hμ_ac : μ₁.prod μ₂ ≪ ξ₁.prod ξ₂ := hprod_μ ▸ withDensity_absolutelyContinuous _ _
  have hν_ac : ν₁.prod ν₂ ≪ ξ₁.prod ξ₂ := hprod_ν ▸ withDensity_absolutelyContinuous _ _
  have hrn_μ : (μ₁.prod μ₂).rnDeriv (ξ₁.prod ξ₂) =ᵐ[ξ₁.prod ξ₂] wμ :=
    hprod_μ ▸ Measure.rnDeriv_withDensity (ξ₁.prod ξ₂) hwμ_meas
  have hrn_ν : (ν₁.prod ν₂).rnDeriv (ξ₁.prod ξ₂) =ᵐ[ξ₁.prod ξ₂] wν :=
    hprod_ν ▸ Measure.rnDeriv_withDensity (ξ₁.prod ξ₂) hwν_meas
  rw [hellingerAffinity_eq_integral_of_ac hμ_ac hν_ac]
  have hcongr : (fun z : α × β ↦
      √(((μ₁.prod μ₂).rnDeriv (ξ₁.prod ξ₂) z).toReal *
        ((ν₁.prod ν₂).rnDeriv (ξ₁.prod ξ₂) z).toReal)) =ᵐ[ξ₁.prod ξ₂]
      fun z : α × β ↦
        √((μ₁.rnDeriv ξ₁ z.1).toReal * (ν₁.rnDeriv ξ₁ z.1).toReal) *
          √((μ₂.rnDeriv ξ₂ z.2).toReal * (ν₂.rnDeriv ξ₂ z.2).toReal) := by
    filter_upwards [hrn_μ, hrn_ν] with z hzμ hzν
    rw [hzμ, hzν]
    dsimp [wμ, wν]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
    have h1 : 0 ≤ (μ₁.rnDeriv ξ₁ z.1).toReal * (ν₁.rnDeriv ξ₁ z.1).toReal :=
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    calc √(((μ₁.rnDeriv ξ₁ z.1).toReal * (μ₂.rnDeriv ξ₂ z.2).toReal) *
            ((ν₁.rnDeriv ξ₁ z.1).toReal * (ν₂.rnDeriv ξ₂ z.2).toReal))
        = √(((μ₁.rnDeriv ξ₁ z.1).toReal * (ν₁.rnDeriv ξ₁ z.1).toReal) *
            ((μ₂.rnDeriv ξ₂ z.2).toReal * (ν₂.rnDeriv ξ₂ z.2).toReal)) := by
            congr 1; ring
      _ = √((μ₁.rnDeriv ξ₁ z.1).toReal * (ν₁.rnDeriv ξ₁ z.1).toReal) *
            √((μ₂.rnDeriv ξ₂ z.2).toReal * (ν₂.rnDeriv ξ₂ z.2).toReal) :=
            Real.sqrt_mul h1 _
  rw [integral_congr_ae hcongr,
    integral_prod_mul (fun x ↦ √((μ₁.rnDeriv ξ₁ x).toReal * (ν₁.rnDeriv ξ₁ x).toReal))
      (fun y ↦ √((μ₂.rnDeriv ξ₂ y).toReal * (ν₂.rnDeriv ξ₂ y).toReal)),
    ← hellingerAffinity_eq_integral_of_ac hμ₁ hν₁,
    ← hellingerAffinity_eq_integral_of_ac hμ₂ hν₂]

/-- **Tensorization of Hellinger affinity on `n`-fold i.i.d. product spaces**:
`hellingerAffinity (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ ν) =
  hellingerAffinity μ ν ^ n`. -/
theorem hellingerAffinity_pi_const {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    hellingerAffinity (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ ν) =
      hellingerAffinity μ ν ^ n := by
  induction n with
  | zero =>
    have hpi : (Measure.pi fun _ : Fin 0 ↦ μ) = Measure.pi fun _ : Fin 0 ↦ ν := by
      refine Measure.pi_eq fun s _ ↦ ?_
      simp
    rw [hpi, hellingerAffinity_self, probReal_univ, pow_zero]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
    have hμ : (Measure.pi fun _ : Fin (n + 1) ↦ μ).map e =
        μ.prod (Measure.pi fun _ : Fin n ↦ μ) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).map_eq
    have hν : (Measure.pi fun _ : Fin (n + 1) ↦ ν).map e =
        ν.prod (Measure.pi fun _ : Fin n ↦ ν) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0).map_eq
    rw [← hellingerAffinity_map_measurableEquiv e, hμ, hν, hellingerAffinity_prod, ih, pow_succ']

private lemma one_sub_pow_le_mul_one_sub {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    1 - a ^ n ≤ (n : ℝ) * (1 - a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 - a ^ (n + 1) = (1 - a ^ n) + a ^ n * (1 - a) := by ring
    have h2 : a ^ n * (1 - a) ≤ 1 * (1 - a) :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ ha0 ha1) (sub_nonneg.mpr ha1)
    push_cast
    linarith

/-- **Subadditivity of squared Hellinger distance on `n`-fold i.i.d. product spaces**:
`hellingerSq (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ ν) ≤
  (n : ℝ) * hellingerSq μ ν`. -/
theorem hellingerSq_pi_const_le {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    hellingerSq (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ ν) ≤
      (n : ℝ) * hellingerSq μ ν := by
  rw [hellingerSq_eq_two_mul_one_sub_hellingerAffinity,
    hellingerSq_eq_two_mul_one_sub_hellingerAffinity, hellingerAffinity_pi_const]
  have hpow := one_sub_pow_le_mul_one_sub
    (hellingerAffinity_nonneg μ ν) (hellingerAffinity_le_one μ ν) n
  linarith

/-- **Upper bound on total variation distance via squared Hellinger distance**:
`MeasureTheory.tvDist μ ν ≤ 2 * Real.sqrt (hellingerSq μ ν)`. -/
theorem tvDist_le_two_sqrt_hellingerSq {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasureTheory.tvDist μ ν ≤ 2 * Real.sqrt (hellingerSq μ ν) := by
  have h0 := hellingerSq_nonneg μ ν
  have hsq : MeasureTheory.tvDist μ ν ^ 2 ≤ (2 * Real.sqrt (hellingerSq μ ν)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h0]
    exact (tvDist_sq_le_hellingerSq_mul_four_sub μ ν).trans (by nlinarith)
  exact le_of_sq_le_sq hsq (mul_nonneg zero_le_two (Real.sqrt_nonneg _))

end HellingerTensorization

end InformationTheory

namespace ProbabilityTheory

/-! ### $L^2(\nu)$ Assouad hypercube minimax lower bounds -/

section AssouadL2

/-- Extended-nonnegative squared `L²(ν)` distance `∫⁻ y, ENNReal.ofReal ((g y - h y) ^ 2) ∂ν`.
Using `ℝ≥0∞` ensures that non-square-integrable discrepancies evaluate to `⊤` rather than a
totalized Bochner integral `0`. -/
def l2SqDist {𝓨 : Type*} [MeasurableSpace 𝓨] (g h : 𝓨 → ℝ) (ν : Measure 𝓨) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal ((g y - h y) ^ 2) ∂ν

/-- Definitional unfolding of `ProbabilityTheory.l2SqDist`. -/
theorem l2SqDist_def {𝓨 : Type*} [MeasurableSpace 𝓨] :
    (l2SqDist : (𝓨 → ℝ) → (𝓨 → ℝ) → Measure 𝓨 → ℝ≥0∞) =
      fun g h ν ↦ ∫⁻ y, ENNReal.ofReal ((g y - h y) ^ 2) ∂ν := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.l2SqDist`. -/
@[simp, grind =]
theorem l2SqDist_apply {𝓨 : Type*} [MeasurableSpace 𝓨]
    (g h : 𝓨 → ℝ) (ν : Measure 𝓨) :
    l2SqDist g h ν = ∫⁻ y, ENNReal.ofReal ((g y - h y) ^ 2) ∂ν := by
  rfl

/-- When `g` and `h` belong to `L²(ν)`, `l2SqDist g h ν` equals `ENNReal.ofReal` of the Bochner
integral `∫ y, (g y - h y) ^ 2 ∂ν`. -/
theorem l2SqDist_eq_ofReal_integral {𝓨 : Type*} [MeasurableSpace 𝓨]
    {g h : 𝓨 → ℝ} {ν : Measure 𝓨} (hg : MemLp g 2 ν) (hh : MemLp h 2 ν) :
    l2SqDist g h ν = ENNReal.ofReal (∫ y, (g y - h y) ^ 2 ∂ν) := by
  rw [l2SqDist_apply]
  exact (ofReal_integral_eq_lintegral_ofReal (hg.sub hh).integrable_sq
    (ae_of_all _ fun _ ↦ sq_nonneg _)).symm

private lemma l2SqDist_triangle_sq {𝓨 : Type*} [MeasurableSpace 𝓨]
    {g h k : 𝓨 → ℝ} (hg : Measurable g) (hh : Measurable h) (hk : Measurable k)
    (ν : Measure 𝓨) :
    l2SqDist g k ν ≤ 2 * l2SqDist h g ν + 2 * l2SqDist h k ν := by
  have hpoint : ∀ y : 𝓨,
      ENNReal.ofReal ((g y - k y) ^ 2) ≤
        2 * ENNReal.ofReal ((h y - g y) ^ 2) + 2 * ENNReal.ofReal ((h y - k y) ^ 2) := by
    intro y
    have hreal : (g y - k y) ^ 2 ≤ 2 * (h y - g y) ^ 2 + 2 * (h y - k y) ^ 2 := by
      nlinarith [sq_nonneg ((h y - g y) + (h y - k y))]
    calc ENNReal.ofReal ((g y - k y) ^ 2)
        ≤ ENNReal.ofReal (2 * (h y - g y) ^ 2 + 2 * (h y - k y) ^ 2) :=
            ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (2 * (h y - g y) ^ 2) + ENNReal.ofReal (2 * (h y - k y) ^ 2) :=
            ENNReal.ofReal_add (by positivity) (by positivity)
      _ = 2 * ENNReal.ofReal ((h y - g y) ^ 2) + 2 * ENNReal.ofReal ((h y - k y) ^ 2) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_ofNat]
  have hm1 : Measurable fun y ↦ 2 * ENNReal.ofReal ((h y - g y) ^ 2) :=
    ((hh.sub hg).pow_const 2).ennreal_ofReal.const_mul 2
  have hm2 : Measurable fun y ↦ ENNReal.ofReal ((h y - g y) ^ 2) :=
    ((hh.sub hg).pow_const 2).ennreal_ofReal
  have hm3 : Measurable fun y ↦ ENNReal.ofReal ((h y - k y) ^ 2) :=
    ((hh.sub hk).pow_const 2).ennreal_ofReal
  calc l2SqDist g k ν
      ≤ ∫⁻ y, (2 * ENNReal.ofReal ((h y - g y) ^ 2) +
          2 * ENNReal.ofReal ((h y - k y) ^ 2)) ∂ν := lintegral_mono hpoint
    _ = (∫⁻ y, 2 * ENNReal.ofReal ((h y - g y) ^ 2) ∂ν) +
          (∫⁻ y, 2 * ENNReal.ofReal ((h y - k y) ^ 2) ∂ν) :=
          lintegral_add_left hm1 _
    _ = 2 * l2SqDist h g ν + 2 * l2SqDist h k ν := by
          rw [lintegral_const_mul 2 hm2, lintegral_const_mul 2 hm3]
          rfl

private lemma sum_hypercube_update_pair_l2 {J M : Type*} [Fintype J] [DecidableEq J]
    [AddCommMonoid M] (g : (J → Bool) → M) (r : J) :
    ∑ v : J → Bool, (g (Function.update v r false) + g (Function.update v r true)) =
      2 • ∑ v : J → Bool, g v := by
  let equiv_swap : (J → Bool) ≃ (J → Bool) :=
    { toFun := fun v ↦ Function.update v r (¬ v r)
      invFun := fun v ↦ Function.update v r (¬ v r)
      left_inv := fun v ↦ by ext s; by_cases hs : s = r <;> simp [hs]
      right_inv := fun v ↦ by ext s; by_cases hs : s = r <;> simp [hs] }
  have hsplit : ∑ v : J → Bool, (g (Function.update v r false) + g (Function.update v r true)) =
      ∑ v : J → Bool, (g v + g (equiv_swap v)) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    cases hv : v r
    · have hF : Function.update v r false = v := by
        ext s; by_cases hs : s = r <;> simp [hs, hv]
      have hT : Function.update v r true = equiv_swap v := by
        ext s; by_cases hs : s = r <;> simp [equiv_swap, hs, hv]
      rw [hF, hT]
    · have hF : Function.update v r false = equiv_swap v := by
        ext s; by_cases hs : s = r <;> simp [equiv_swap, hs, hv]
      have hT : Function.update v r true = v := by
        ext s; by_cases hs : s = r <;> simp [hs, hv]
      rw [hF, hT, add_comm]
  rw [hsplit, Finset.sum_add_distrib, Equiv.sum_comp equiv_swap g, two_nsmul]

private lemma tvDist_le_two_of_prob {𝓧 : Type*} [MeasurableSpace 𝓧]
    (μ₀ μ₁ : Measure 𝓧) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] :
    MeasureTheory.tvDist μ₀ μ₁ ≤ 2 := by
  have hsq : MeasureTheory.tvDist μ₀ μ₁ ^ 2 ≤ 2 ^ 2 := by
    have h0 := sq_nonneg (hellingerAffinity μ₀ μ₁)
    linarith [tvDist_sq_le_four_mul_one_sub_sq_hellingerAffinity μ₀ μ₁]
  exact le_of_sq_le_sq hsq (by norm_num)

private lemma one_sub_iSup_tvDist_nonneg {J 𝓧 : Type*} [DecidableEq J]
    [MeasurableSpace 𝓧] (P : (J → Bool) → Measure 𝓧) [∀ θ, IsProbabilityMeasure (P θ)]
    (r : J) :
    0 ≤ 1 - ⨆ θ : {θ : J → Bool // θ r = false},
      MeasureTheory.tvDist (P θ.1) (P (Function.update θ.1 r true)) / 2 := by
  have : Nonempty {θ : J → Bool // θ r = false} := ⟨⟨fun _ ↦ false, rfl⟩⟩
  have hle : (⨆ θ : {θ : J → Bool // θ r = false},
      MeasureTheory.tvDist (P θ.1) (P (Function.update θ.1 r true)) / 2) ≤ 1 := by
    refine ciSup_le fun θ ↦ ?_
    linarith [tvDist_le_two_of_prob (P θ.1) (P (Function.update θ.1 r true))]
  linarith

private lemma exists_measurable_argmin_hypercube
    {J 𝓧 𝓨 : Type*} [Finite J] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    {ν : Measure 𝓨} [SigmaFinite ν]
    (f : (J → Bool) → 𝓨 → ℝ) (hf_meas : ∀ θ, Measurable (f θ))
    (fHat : 𝓧 → 𝓨 → ℝ) (hfHat : Measurable (Function.uncurry fHat)) :
    ∃ θHat : 𝓧 → (J → Bool), Measurable θHat ∧
      ∀ x (θ : J → Bool), l2SqDist (fHat x) (f (θHat x)) ν ≤ l2SqDist (fHat x) (f θ) ν := by
  classical
  have := Fintype.ofFinite J
  have hd_meas : ∀ θ : J → Bool, Measurable fun x ↦ l2SqDist (fHat x) (f θ) ν := by
    intro θ
    have hjoint : Measurable fun p : 𝓧 × 𝓨 ↦ ENNReal.ofReal ((fHat p.1 p.2 - f θ p.2) ^ 2) :=
      ((hfHat.sub ((hf_meas θ).comp measurable_snd)).pow_const 2).ennreal_ofReal
    exact hjoint.lintegral_prod_right
  let m : 𝓧 → ℝ≥0∞ := fun x ↦
    Finset.univ.inf' Finset.univ_nonempty (fun θ ↦ l2SqDist (fHat x) (f θ) ν)
  have hm_meas : Measurable m := by
    refine measurable_of_Iio fun c ↦ ?_
    have hpre : m ⁻¹' Set.Iio c =
        ⋃ θ : J → Bool, {x | l2SqDist (fHat x) (f θ) ν < c} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iio, m, Finset.inf'_lt_iff, Finset.mem_univ,
        true_and, Set.mem_iUnion, Set.mem_ofPred_eq]
    rw [hpre]
    exact MeasurableSet.iUnion fun θ ↦ measurableSet_lt (hd_meas θ) measurable_const
  let e : (J → Bool) ≃ Fin (Fintype.card (J → Bool)) := Fintype.equivFin (J → Bool)
  let S_filt : 𝓧 → Finset (Fin (Fintype.card (J → Bool))) := fun x ↦
    Finset.univ.filter fun k ↦ l2SqDist (fHat x) (f (e.symm k)) ν = m x
  have hS_ne : ∀ x, (S_filt x).Nonempty := by
    intro x
    obtain ⟨θ₀, _, hθ₀⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun θ ↦ l2SqDist (fHat x) (f θ) ν)
    refine ⟨e θ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [e, m] using hθ₀.symm
  let kHat : 𝓧 → Fin (Fintype.card (J → Bool)) := fun x ↦ (S_filt x).min' (hS_ne x)
  let θHat : 𝓧 → (J → Bool) := fun x ↦ e.symm (kHat x)
  refine ⟨θHat, ?_, ?_⟩
  · refine fun s _ ↦ ?_
    rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
    refine MeasurableSet.biUnion s.toFinite.countable fun θ _ ↦ ?_
    have hpre : θHat ⁻¹' {θ} = {x | kHat x = e θ} := by
      ext x; simp [θHat, e.symm_apply_eq]
    rw [hpre]
    have hset : {x | kHat x = e θ} =
        {x | l2SqDist (fHat x) (f θ) ν = m x} ∩
          ⋂ j ∈ Finset.univ.filter (· < e θ),
            {x | l2SqDist (fHat x) (f (e.symm j)) ν ≠ m x} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hk
        have hmem : e θ ∈ S_filt x := hk ▸ Finset.min'_mem (S_filt x) (hS_ne x)
        have heq : l2SqDist (fHat x) (f θ) ν = m x := by
          simpa [S_filt] using (Finset.mem_filter.mp hmem).2
        refine ⟨heq, fun j hj hjm ↦ ?_⟩
        have hle := Finset.min'_le (S_filt x) j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm⟩)
        change kHat x ≤ j at hle
        omega
      · rintro ⟨heq, hlt⟩
        have hle : kHat x ≤ e θ := Finset.min'_le (S_filt x) (e θ)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [S_filt] using heq⟩)
        rcases lt_or_eq_of_le hle with hklt | hkeq
        · exfalso
          exact hlt (kHat x) hklt (Finset.mem_filter.mp (Finset.min'_mem (S_filt x) (hS_ne x))).2
        · exact hkeq
    rw [hset]
    exact MeasurableSet.inter (measurableSet_eq_fun (hd_meas θ) hm_meas)
      (Finset.measurableSet_biInter _ fun j _ ↦
        (measurableSet_eq_fun (hd_meas (e.symm j)) hm_meas).compl)
  · intro x θ
    have hmem := (Finset.mem_filter.mp (Finset.min'_mem (S_filt x) (hS_ne x))).2
    change l2SqDist (fHat x) (f (θHat x)) ν = m x at hmem
    exact hmem.symm ▸ Finset.inf'_le (fun θ' ↦ l2SqDist (fHat x) (f θ') ν) (Finset.mem_univ θ)

/-- **Assouad's `L²(ν)` hypercube minimax lower bound** (`ℝ≥0∞` form, valid for every jointly
measurable estimator `fHat` without assuming `L²(ν)` integrability of `fHat x`). Both the uniform
hypercube average risk and the worst-case hypercube risk are bounded below by
`(1 / 8) * ∑ r, (ρ r)^2 * (1 - sup_{θ : θ r = false} tvDist(P θ, P (update θ r true)) / 2)`. -/
theorem assouad_l2_minimax_ennreal
    {J 𝓧 𝓨 : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    {ν : Measure 𝓨} [SigmaFinite ν]
    (f : (J → Bool) → 𝓨 → ℝ) (hf_meas : ∀ θ, Measurable (f θ)) (hf_mem : ∀ θ, MemLp (f θ) 2 ν)
    (P : (J → Bool) → Measure 𝓧) [∀ θ, IsProbabilityMeasure (P θ)]
    (ρ : J → ℝ)
    (hsep : ∀ θ θ' : J → Bool,
      ∑ r : J, (if θ r ≠ θ' r then (ρ r) ^ 2 else 0) ≤ ∫ y, (f θ y - f θ' y) ^ 2 ∂ν)
    (fHat : 𝓧 → 𝓨 → ℝ) (hfHat : Measurable (Function.uncurry fHat)) :
    ENNReal.ofReal ((1 / 8 : ℝ) * ∑ r : J, (ρ r) ^ 2 *
        (1 - ⨆ θ : {θ : J → Bool // θ r = false},
          MeasureTheory.tvDist (P θ.1) (P (Function.update θ.1 r true)) / 2)) ≤
      (2 ^ Fintype.card J : ℝ≥0∞)⁻¹ *
        ∑ θ : J → Bool, ∫⁻ x, l2SqDist (fHat x) (f θ) ν ∂(P θ) ∧
    ENNReal.ofReal ((1 / 8 : ℝ) * ∑ r : J, (ρ r) ^ 2 *
        (1 - ⨆ θ : {θ : J → Bool // θ r = false},
          MeasureTheory.tvDist (P θ.1) (P (Function.update θ.1 r true)) / 2)) ≤
      ⨆ θ : J → Bool, ∫⁻ x, l2SqDist (fHat x) (f θ) ν ∂(P θ) := by
  obtain ⟨θHat, hθHat_meas, hθHat_min⟩ :=
    exists_measurable_argmin_hypercube (ν := ν) f hf_meas fHat hfHat
  let τ : J → ℝ := fun r ↦ ⨆ θ : {θ : J → Bool // θ r = false},
    MeasureTheory.tvDist (P θ.1) (P (Function.update θ.1 r true)) / 2
  have hτ_nonneg : ∀ r : J, 0 ≤ 1 - τ r := fun r ↦ one_sub_iSup_tvDist_nonneg P r
  have hpoint_decomp : ∀ x : 𝓧, ∀ θ : J → Bool,
      ∑ r : J, (if θHat x r ≠ θ r then ENNReal.ofReal ((ρ r) ^ 2 / 4) else 0) ≤
        l2SqDist (fHat x) (f θ) ν := by
    intro x θ
    have htri := l2SqDist_triangle_sq
      (hf_meas (θHat x)) (hfHat.comp (measurable_prodMk_left (x := x))) (hf_meas θ) ν
    have hle4 : l2SqDist (f (θHat x)) (f θ) ν ≤ 4 * l2SqDist (fHat x) (f θ) ν := by
      calc l2SqDist (f (θHat x)) (f θ) ν
          ≤ 2 * l2SqDist (fHat x) (f (θHat x)) ν + 2 * l2SqDist (fHat x) (f θ) ν := htri
        _ ≤ 2 * l2SqDist (fHat x) (f θ) ν + 2 * l2SqDist (fHat x) (f θ) ν := by
            gcongr; exact hθHat_min x θ
        _ = 4 * l2SqDist (fHat x) (f θ) ν := by ring
    have hsep_enn : ∑ r : J, (if θHat x r ≠ θ r then ENNReal.ofReal ((ρ r) ^ 2) else 0) ≤
        l2SqDist (f (θHat x)) (f θ) ν := by
      have hite_eq : ∀ r : J,
          (if θHat x r ≠ θ r then ENNReal.ofReal ((ρ r) ^ 2) else 0) =
            ENNReal.ofReal (if θHat x r ≠ θ r then (ρ r) ^ 2 else 0) := by
        intro r; split_ifs <;> simp
      simp_rw [hite_eq]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ ↦ by split_ifs <;> positivity),
        l2SqDist_eq_ofReal_integral (hf_mem (θHat x)) (hf_mem θ)]
      exact ENNReal.ofReal_le_ofReal (hsep (θHat x) θ)
    have hmul4 : 4 * ∑ r : J, (if θHat x r ≠ θ r then ENNReal.ofReal ((ρ r) ^ 2 / 4) else 0) ≤
        4 * l2SqDist (fHat x) (f θ) ν := by
      rw [Finset.mul_sum]
      have hterm4 : ∀ r : J,
          4 * (if θHat x r ≠ θ r then ENNReal.ofReal ((ρ r) ^ 2 / 4) else 0) =
            if θHat x r ≠ θ r then ENNReal.ofReal ((ρ r) ^ 2) else 0 := by
        intro r; split_ifs
        · rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
        · simp
      simp_rw [hterm4]
      exact hsep_enn.trans hle4
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) ENNReal.ofNat_ne_top).mp hmul4
  let N : ℝ≥0∞ := (2 ^ Fintype.card J : ℝ≥0∞)
  have hN0 : N ≠ 0 := by simp [N]
  have hN_top : N ≠ (⊤ : ℝ≥0∞) := ENNReal.pow_ne_top (by simp)
  have hcard_Θ : (Fintype.card (J → Bool) : ℝ≥0∞) = N := by simp [N]
  let c_loss : J → Bool → 𝓧 → ℝ≥0∞ := fun r b x ↦
    if θHat x r = b then 0 else ENNReal.ofReal ((ρ r) ^ 2 / 4)
  have hc_meas : ∀ r b, Measurable (c_loss r b) := fun r b ↦
    Measurable.ite (measurableSet_eq_fun ((measurable_pi_apply r).comp hθHat_meas) measurable_const)
      measurable_const measurable_const
  have hr_lb : ∀ r : J,
      ENNReal.ofReal ((ρ r) ^ 2 / 8) * ENNReal.ofReal (1 - τ r) ≤
        N⁻¹ * ∑ θ : J → Bool, ∫⁻ x, c_loss r (θ r) x ∂(P θ) := by
    intro r
    let A : Set 𝓧 := {x | θHat x r = false}
    have hA : MeasurableSet A :=
      measurableSet_eq_fun ((measurable_pi_apply r).comp hθHat_meas) measurable_const
    have hpair_term : ∀ v : J → Bool,
        ENNReal.ofReal ((ρ r) ^ 2 / 4) * ENNReal.ofReal (1 - τ r) ≤
          (∫⁻ x, c_loss r false x ∂(P (Function.update v r false))) +
            (∫⁻ x, c_loss r true x ∂(P (Function.update v r true))) := by
      intro v
      set vF := Function.update v r false
      set vT := Function.update v r true
      have hvF : vF r = false := Function.update_self r false v
      have hvFT : Function.update vF r true = vT := by
        ext s; by_cases hs : s = r <;> simp [vF, vT, hs]
      have htv_le : MeasureTheory.tvDist (P vF) (P vT) / 2 ≤ τ r := by
        let S_r := {θ : J → Bool // θ r = false}
        have : Nonempty S_r := ⟨⟨vF, hvF⟩⟩
        rw [← hvFT]
        exact le_ciSup (f := fun θ : S_r ↦
          MeasureTheory.tvDist (P θ.1) (P (Function.update θ.1 r true)) / 2)
          (Set.finite_range _).bddAbove (⟨vF, hvF⟩ : S_r)
      have htest := leCam_twoPoint_testing (P vF) (P vT) hA
      have hmass : ENNReal.ofReal (1 - τ r) ≤ (P vF) Aᶜ + (P vT) A := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top (P vF) Aᶜ),
          ← ENNReal.ofReal_toReal (measure_ne_top (P vT) A),
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_le_ofReal (by
          linarith [show ((P vF) Aᶜ).toReal = (P vF).real Aᶜ from rfl,
            show ((P vT) A).toReal = (P vT).real A from rfl])
      have h0 : ENNReal.ofReal ((ρ r) ^ 2 / 4) * (P vF) Aᶜ ≤
          ∫⁻ x, c_loss r false x ∂(P vF) := by
        refine (setLIntegral_const Aᶜ _).symm.le.trans ?_
        refine (setLIntegral_mono_ae' hA.compl (ae_of_all _ fun x hx ↦ ?_)).trans
          (setLIntegral_le_lintegral Aᶜ _)
        have hne : θHat x r ≠ false := hx
        simp [c_loss, hne]
      have h1 : ENNReal.ofReal ((ρ r) ^ 2 / 4) * (P vT) A ≤
          ∫⁻ x, c_loss r true x ∂(P vT) := by
        refine (setLIntegral_const A _).symm.le.trans ?_
        refine (setLIntegral_mono_ae' hA (ae_of_all _ fun x hx ↦ ?_)).trans
          (setLIntegral_le_lintegral A _)
        have hxF : θHat x r = false := hx
        simp [c_loss, hxF]
      calc ENNReal.ofReal ((ρ r) ^ 2 / 4) * ENNReal.ofReal (1 - τ r)
          ≤ ENNReal.ofReal ((ρ r) ^ 2 / 4) * ((P vF) Aᶜ + (P vT) A) := by gcongr
        _ = ENNReal.ofReal ((ρ r) ^ 2 / 4) * (P vF) Aᶜ +
              ENNReal.ofReal ((ρ r) ^ 2 / 4) * (P vT) A := mul_add _ _ _
        _ ≤ (∫⁻ x, c_loss r false x ∂(P vF)) + (∫⁻ x, c_loss r true x ∂(P vT)) :=
              add_le_add h0 h1
    have hpair_sum :
        ∑ v : J → Bool,
            ((∫⁻ x, c_loss r false x ∂(P (Function.update v r false))) +
              (∫⁻ x, c_loss r true x ∂(P (Function.update v r true)))) =
          2 * ∑ θ : J → Bool, ∫⁻ x, c_loss r (θ r) x ∂(P θ) := by
      have hp := sum_hypercube_update_pair_l2
        (fun θ : J → Bool ↦ ∫⁻ x, c_loss r (θ r) x ∂(P θ)) r
      rw [two_nsmul, ← two_mul] at hp
      refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans hp
      simp [Function.update_self]
    have hsum_v :
        N * (ENNReal.ofReal ((ρ r) ^ 2 / 4) * ENNReal.ofReal (1 - τ r)) ≤
          2 * ∑ θ : J → Bool, ∫⁻ x, c_loss r (θ r) x ∂(P θ) := by
      rw [← hpair_sum]
      calc N * (ENNReal.ofReal ((ρ r) ^ 2 / 4) * ENNReal.ofReal (1 - τ r))
          = ∑ _ : J → Bool, ENNReal.ofReal ((ρ r) ^ 2 / 4) * ENNReal.ofReal (1 - τ r) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_Θ]
        _ ≤ ∑ v : J → Bool,
              ((∫⁻ x, c_loss r false x ∂(P (Function.update v r false))) +
                (∫⁻ x, c_loss r true x ∂(P (Function.update v r true)))) :=
              Finset.sum_le_sum fun v _ ↦ hpair_term v
    have hmul :
        (2 * N)⁻¹ * (N * (ENNReal.ofReal ((ρ r) ^ 2 / 4) * ENNReal.ofReal (1 - τ r))) ≤
          (2 * N)⁻¹ * (2 * ∑ θ : J → Bool, ∫⁻ x, c_loss r (θ r) x ∂(P θ)) := by
      gcongr
    have hcancel_l :
        (2 * N)⁻¹ * (N * (ENNReal.ofReal ((ρ r) ^ 2 / 4) * ENNReal.ofReal (1 - τ r))) =
          ENNReal.ofReal ((ρ r) ^ 2 / 8) * ENNReal.ofReal (1 - τ r) := by
      have hhalf : (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((ρ r) ^ 2 / 4) =
          ENNReal.ofReal ((ρ r) ^ 2 / 8) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
      calc 2⁻¹ * N⁻¹ * (N * (ENNReal.ofReal ((ρ r) ^ 2 / 4) * ENNReal.ofReal (1 - τ r)))
          = (N⁻¹ * N) * ((2⁻¹ * ENNReal.ofReal ((ρ r) ^ 2 / 4)) * ENNReal.ofReal (1 - τ r)) := by
              ring
        _ = ENNReal.ofReal ((ρ r) ^ 2 / 8) * ENNReal.ofReal (1 - τ r) := by
              rw [ENNReal.inv_mul_cancel hN0 hN_top, one_mul, hhalf]
    have hcancel_r :
        (2 * N)⁻¹ * (2 * ∑ θ : J → Bool, ∫⁻ x, c_loss r (θ r) x ∂(P θ)) =
          N⁻¹ * ∑ θ : J → Bool, ∫⁻ x, c_loss r (θ r) x ∂(P θ) := by
      rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
      calc 2⁻¹ * N⁻¹ * (2 * ∑ θ : J → Bool, ∫⁻ x, c_loss r (θ r) x ∂(P θ))
          = N⁻¹ * (2⁻¹ * 2) * ∑ θ : J → Bool, ∫⁻ x, c_loss r (θ r) x ∂(P θ) := by ring
        _ = N⁻¹ * ∑ θ : J → Bool, ∫⁻ x, c_loss r (θ r) x ∂(P θ) := by
              rw [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
    rwa [hcancel_l, hcancel_r] at hmul
  have hlhs_eq :
      ENNReal.ofReal ((1 / 8 : ℝ) * ∑ r : J, (ρ r) ^ 2 * (1 - τ r)) =
        ∑ r : J, ENNReal.ofReal ((ρ r) ^ 2 / 8) * ENNReal.ofReal (1 - τ r) := by
    rw [ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_sum_of_nonneg (fun r _ ↦ mul_nonneg (sq_nonneg _) (hτ_nonneg r)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have havg :
      ENNReal.ofReal ((1 / 8 : ℝ) * ∑ r : J, (ρ r) ^ 2 * (1 - τ r)) ≤
        N⁻¹ * ∑ θ : J → Bool, ∫⁻ x, l2SqDist (fHat x) (f θ) ν ∂(P θ) := by
    calc ENNReal.ofReal ((1 / 8 : ℝ) * ∑ r : J, (ρ r) ^ 2 * (1 - τ r))
        = ∑ r : J, ENNReal.ofReal ((ρ r) ^ 2 / 8) * ENNReal.ofReal (1 - τ r) := hlhs_eq
      _ ≤ ∑ r : J, N⁻¹ * ∑ θ : J → Bool, ∫⁻ x, c_loss r (θ r) x ∂(P θ) :=
            Finset.sum_le_sum fun r _ ↦ hr_lb r
      _ = N⁻¹ * ∑ θ : J → Bool, ∑ r : J, ∫⁻ x, c_loss r (θ r) x ∂(P θ) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
      _ = N⁻¹ * ∑ θ : J → Bool, ∫⁻ x, (∑ r : J, c_loss r (θ r) x) ∂(P θ) := by
            congr 1
            refine Finset.sum_congr rfl fun θ _ ↦ ?_
            exact (lintegral_finsetSum Finset.univ fun r _ ↦ hc_meas r (θ r)).symm
      _ ≤ N⁻¹ * ∑ θ : J → Bool, ∫⁻ x, l2SqDist (fHat x) (f θ) ν ∂(P θ) := by
            gcongr with θ _ x
            refine (Finset.sum_le_sum fun r _ ↦ ?_).trans (hpoint_decomp x θ)
            by_cases h : θHat x r = θ r <;> simp [c_loss, h]
  have hsup :
      N⁻¹ * ∑ θ : J → Bool, ∫⁻ x, l2SqDist (fHat x) (f θ) ν ∂(P θ) ≤
        ⨆ θ : J → Bool, ∫⁻ x, l2SqDist (fHat x) (f θ) ν ∂(P θ) := by
    set R := ⨆ θ : J → Bool, ∫⁻ x, l2SqDist (fHat x) (f θ) ν ∂(P θ)
    calc N⁻¹ * ∑ θ : J → Bool, ∫⁻ x, l2SqDist (fHat x) (f θ) ν ∂(P θ)
        ≤ N⁻¹ * ∑ _ : J → Bool, R := by
            gcongr with θ _
            exact le_iSup (fun θ' ↦ ∫⁻ x, l2SqDist (fHat x) (f θ') ν ∂(P θ')) θ
      _ = N⁻¹ * (N * R) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_Θ]
      _ = R := by rw [← mul_assoc, ENNReal.inv_mul_cancel hN0 hN_top, one_mul]
  exact ⟨havg, havg.trans hsup⟩

/-- **Assouad's `L²(ν)` hypercube minimax lower bound** (`ℝ`-valued form for `L²(ν)`-valued
integrable estimators). -/
theorem assouad_l2_minimax
    {J 𝓧 𝓨 : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    {ν : Measure 𝓨} [SigmaFinite ν]
    (f : (J → Bool) → 𝓨 → ℝ) (hf_meas : ∀ θ, Measurable (f θ)) (hf_mem : ∀ θ, MemLp (f θ) 2 ν)
    (P : (J → Bool) → Measure 𝓧) [∀ θ, IsProbabilityMeasure (P θ)]
    (ρ : J → ℝ)
    (hsep : ∀ θ θ' : J → Bool,
      ∑ r : J, (if θ r ≠ θ' r then (ρ r) ^ 2 else 0) ≤ ∫ y, (f θ y - f θ' y) ^ 2 ∂ν)
    (fHat : 𝓧 → 𝓨 → ℝ) (hfHat : Measurable (Function.uncurry fHat))
    (hfHat_mem : ∀ x, MemLp (fHat x) 2 ν)
    (hfHat_int : ∀ θ, Integrable (fun x ↦ ∫ y, (fHat x y - f θ y) ^ 2 ∂ν) (P θ)) :
    (1 / 8 : ℝ) * ∑ r : J, (ρ r) ^ 2 *
        (1 - ⨆ θ : {θ : J → Bool // θ r = false},
          MeasureTheory.tvDist (P θ.1) (P (Function.update θ.1 r true)) / 2) ≤
      (2 ^ Fintype.card J : ℝ)⁻¹ *
        ∑ θ : J → Bool, ∫ x, (∫ y, (fHat x y - f θ y) ^ 2 ∂ν) ∂(P θ) ∧
    (1 / 8 : ℝ) * ∑ r : J, (ρ r) ^ 2 *
        (1 - ⨆ θ : {θ : J → Bool // θ r = false},
          MeasureTheory.tvDist (P θ.1) (P (Function.update θ.1 r true)) / 2) ≤
      ⨆ θ : J → Bool, ∫ x, (∫ y, (fHat x y - f θ y) ^ 2 ∂ν) ∂(P θ) := by
  obtain ⟨havg_enn, hsup_enn⟩ :=
    assouad_l2_minimax_ennreal f hf_meas hf_mem P ρ hsep fHat hfHat
  have hrisk_eq : ∀ θ : J → Bool,
      ∫⁻ x, l2SqDist (fHat x) (f θ) ν ∂(P θ) =
        ENNReal.ofReal (∫ x, (∫ y, (fHat x y - f θ y) ^ 2 ∂ν) ∂(P θ)) := by
    intro θ
    have hcongr : (fun x ↦ l2SqDist (fHat x) (f θ) ν) =
        fun x ↦ ENNReal.ofReal (∫ y, (fHat x y - f θ y) ^ 2 ∂ν) :=
      funext fun x ↦ l2SqDist_eq_ofReal_integral (hfHat_mem x) (hf_mem θ)
    rw [hcongr]
    exact (ofReal_integral_eq_lintegral_ofReal (hfHat_int θ)
      (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)).symm
  have hrisk_nn : ∀ θ : J → Bool, 0 ≤ ∫ x, (∫ y, (fHat x y - f θ y) ^ 2 ∂ν) ∂(P θ) :=
    fun θ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have havg_nn : 0 ≤ (2 ^ Fintype.card J : ℝ)⁻¹ *
      ∑ θ : J → Bool, ∫ x, (∫ y, (fHat x y - f θ y) ^ 2 ∂ν) ∂(P θ) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun θ _ ↦ hrisk_nn θ)
  have havg_real :
      (2 ^ Fintype.card J : ℝ≥0∞)⁻¹ *
          ∑ θ : J → Bool, ∫⁻ x, l2SqDist (fHat x) (f θ) ν ∂(P θ) =
        ENNReal.ofReal ((2 ^ Fintype.card J : ℝ)⁻¹ *
          ∑ θ : J → Bool, ∫ x, (∫ y, (fHat x y - f θ y) ^ 2 ∂ν) ∂(P θ)) := by
    simp_rw [hrisk_eq]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun θ _ ↦ hrisk_nn θ),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have hbdd : BddAbove (Set.range fun θ : J → Bool ↦
      ∫ x, (∫ y, (fHat x y - f θ y) ^ 2 ∂ν) ∂(P θ)) :=
    (Set.finite_range _).bddAbove
  let θ₀ : J → Bool := fun _ ↦ false
  have hsup_nn : 0 ≤ ⨆ θ : J → Bool, ∫ x, (∫ y, (fHat x y - f θ y) ^ 2 ∂ν) ∂(P θ) :=
    (hrisk_nn θ₀).trans (le_ciSup hbdd θ₀)
  have hsup_real :
      (⨆ θ : J → Bool, ∫⁻ x, l2SqDist (fHat x) (f θ) ν ∂(P θ)) ≤
        ENNReal.ofReal (⨆ θ : J → Bool, ∫ x, (∫ y, (fHat x y - f θ y) ^ 2 ∂ν) ∂(P θ)) := by
    refine iSup_le fun θ ↦ ?_
    rw [hrisk_eq θ]
    exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd θ)
  refine ⟨(ENNReal.ofReal_le_ofReal_iff havg_nn).mp (havg_real ▸ havg_enn),
    (ENNReal.ofReal_le_ofReal_iff hsup_nn).mp (hsup_enn.trans hsup_real)⟩

private lemma tvDist_prod_left_le {Ω_aux 𝓧 : Type*}
    [MeasurableSpace Ω_aux] [MeasurableSpace 𝓧]
    (μ_aux : Measure Ω_aux) [IsProbabilityMeasure μ_aux]
    (Q₀ Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁] :
    MeasureTheory.tvDist (μ_aux.prod Q₀) (μ_aux.prod Q₁) ≤ MeasureTheory.tvDist Q₀ Q₁ := by
  let κ : Kernel 𝓧 (Ω_aux × 𝓧) :=
    Kernel.mk (fun x ↦ μ_aux.prod (Measure.dirac x)) (by
      refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
      have h_eq : (fun x ↦ (μ_aux.prod (Measure.dirac x)) s) =
          fun x ↦ ∫⁻ z, s.indicator (fun _ ↦ 1) (z, x) ∂μ_aux := by
        ext x
        rw [Measure.prod_apply hs]
        refine lintegral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        have hpre : MeasurableSet (Prod.mk z ⁻¹' s) := hs.preimage measurable_prodMk_left
        rw [Measure.dirac_apply' _ hpre]
        rfl
      rw [h_eq]
      exact (measurable_one.indicator hs).lintegral_prod_left')
  have : IsMarkovKernel κ := ⟨fun x ↦ by dsimp [κ]; infer_instance⟩
  have hcomp : ∀ Q : Measure 𝓧, [IsProbabilityMeasure Q] → κ ∘ₘ Q = μ_aux.prod Q := by
    intro Q _
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.bind_apply hs κ.aemeasurable, Measure.prod_apply hs]
    have h_eq : (fun x ↦ κ x s) = fun x ↦ ∫⁻ z, s.indicator (fun _ ↦ 1) (z, x) ∂μ_aux := by
      ext x
      dsimp [κ]
      rw [Measure.prod_apply hs]
      refine lintegral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      have hpre : MeasurableSet (Prod.mk z ⁻¹' s) := hs.preimage measurable_prodMk_left
      rw [Measure.dirac_apply' _ hpre]
      rfl
    calc ∫⁻ x, κ x s ∂Q
        = ∫⁻ x, ∫⁻ z, s.indicator (fun _ ↦ 1) (z, x) ∂μ_aux ∂Q := by rw [h_eq]
      _ = ∫⁻ p, s.indicator 1 p ∂(μ_aux.prod Q) :=
          (lintegral_prod_symm (s.indicator 1)
            (measurable_one.indicator hs).aemeasurable).symm
      _ = ∫⁻ z, ∫⁻ x, s.indicator (fun _ ↦ 1) (z, x) ∂Q ∂μ_aux :=
          lintegral_prod (s.indicator 1)
            (measurable_one.indicator hs).aemeasurable
      _ = ∫⁻ z, Q (Prod.mk z ⁻¹' s) ∂μ_aux := by
          refine lintegral_congr_ae (ae_of_all _ fun z ↦ ?_)
          have hpre : MeasurableSet (Prod.mk z ⁻¹' s) := hs.preimage measurable_prodMk_left
          exact lintegral_indicator_one hpre
  rw [← hcomp Q₀, ← hcomp Q₁]
  exact tvDist_comp_le κ (by simp)

private lemma assouad_l2_lhs_prod_le {J Ω_aux 𝓧 : Type*} [Fintype J] [DecidableEq J]
    [MeasurableSpace Ω_aux] [MeasurableSpace 𝓧]
    (μ_aux : Measure Ω_aux) [IsProbabilityMeasure μ_aux]
    (P : (J → Bool) → Measure 𝓧) [∀ θ, IsProbabilityMeasure (P θ)] (ρ : J → ℝ) :
    (1 / 8 : ℝ) * ∑ r : J, (ρ r) ^ 2 *
        (1 - ⨆ θ : {θ : J → Bool // θ r = false},
          MeasureTheory.tvDist (P θ.1) (P (Function.update θ.1 r true)) / 2) ≤
      (1 / 8 : ℝ) * ∑ r : J, (ρ r) ^ 2 *
        (1 - ⨆ θ : {θ : J → Bool // θ r = false},
          MeasureTheory.tvDist (μ_aux.prod (P θ.1))
            (μ_aux.prod (P (Function.update θ.1 r true))) / 2) := by
  refine mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun r _ ↦
      mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) (sq_nonneg _))
    (by norm_num)
  have : Nonempty {θ : J → Bool // θ r = false} := ⟨⟨fun _ ↦ false, rfl⟩⟩
  refine ciSup_mono (Set.finite_range _).bddAbove fun θ ↦ ?_
  exact div_le_div_of_nonneg_right
    (tvDist_prod_left_le μ_aux (P θ.1) (P (Function.update θ.1 r true))) (by norm_num)

/-- **Assouad's `L²(ν)` hypercube minimax lower bound for randomized estimators** (`ℝ≥0∞` form)
with an independent auxiliary probability space `(Ω_aux, μ_aux)`. -/
theorem assouad_l2_minimax_randomized_ennreal
    {J Ω_aux 𝓧 𝓨 : Type*} [Fintype J] [DecidableEq J]
    [MeasurableSpace Ω_aux] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    (μ_aux : Measure Ω_aux) [IsProbabilityMeasure μ_aux]
    {ν : Measure 𝓨} [SigmaFinite ν]
    (f : (J → Bool) → 𝓨 → ℝ) (hf_meas : ∀ θ, Measurable (f θ)) (hf_mem : ∀ θ, MemLp (f θ) 2 ν)
    (P : (J → Bool) → Measure 𝓧) [∀ θ, IsProbabilityMeasure (P θ)]
    (ρ : J → ℝ)
    (hsep : ∀ θ θ' : J → Bool,
      ∑ r : J, (if θ r ≠ θ' r then (ρ r) ^ 2 else 0) ≤ ∫ y, (f θ y - f θ' y) ^ 2 ∂ν)
    (fHat : Ω_aux → 𝓧 → 𝓨 → ℝ)
    (hfHat : Measurable (Function.uncurry (Function.uncurry fHat))) :
    ENNReal.ofReal ((1 / 8 : ℝ) * ∑ r : J, (ρ r) ^ 2 *
        (1 - ⨆ θ : {θ : J → Bool // θ r = false},
          MeasureTheory.tvDist (P θ.1) (P (Function.update θ.1 r true)) / 2)) ≤
      (2 ^ Fintype.card J : ℝ≥0∞)⁻¹ *
        ∑ θ : J → Bool, ∫⁻ x, (∫⁻ z, l2SqDist (fHat z x) (f θ) ν ∂μ_aux) ∂(P θ) ∧
    ENNReal.ofReal ((1 / 8 : ℝ) * ∑ r : J, (ρ r) ^ 2 *
        (1 - ⨆ θ : {θ : J → Bool // θ r = false},
          MeasureTheory.tvDist (P θ.1) (P (Function.update θ.1 r true)) / 2)) ≤
      ⨆ θ : J → Bool, ∫⁻ x, (∫⁻ z, l2SqDist (fHat z x) (f θ) ν ∂μ_aux) ∂(P θ) := by
  let P' : (J → Bool) → Measure (Ω_aux × 𝓧) := fun θ ↦ μ_aux.prod (P θ)
  have : ∀ θ, IsProbabilityMeasure (P' θ) := fun θ ↦ by dsimp [P']; infer_instance
  obtain ⟨havg_p, hsup_p⟩ :=
    assouad_l2_minimax_ennreal f hf_meas hf_mem P' ρ hsep (Function.uncurry fHat) hfHat
  have hprod_eq : ∀ θ : J → Bool,
      ∫⁻ p : Ω_aux × 𝓧, l2SqDist (Function.uncurry fHat p) (f θ) ν ∂(P' θ) =
        ∫⁻ x, (∫⁻ z, l2SqDist (fHat z x) (f θ) ν ∂μ_aux) ∂(P θ) := by
    intro θ
    have hmeas_p : Measurable fun p : (Ω_aux × 𝓧) × 𝓨 ↦
        ENNReal.ofReal ((Function.uncurry fHat p.1 p.2 - f θ p.2) ^ 2) :=
      ((hfHat.sub ((hf_meas θ).comp measurable_snd)).pow_const 2).ennreal_ofReal
    exact lintegral_prod_symm _ hmeas_p.lintegral_prod_right.aemeasurable
  have hlhs_le := ENNReal.ofReal_le_ofReal (assouad_l2_lhs_prod_le μ_aux P ρ)
  simp_rw [hprod_eq] at havg_p hsup_p
  exact ⟨hlhs_le.trans havg_p, hlhs_le.trans hsup_p⟩

/-- **Assouad's `L²(ν)` hypercube minimax lower bound for randomized estimators** (`ℝ`-valued form)
with an independent auxiliary probability space `(Ω_aux, μ_aux)`. -/
theorem assouad_l2_minimax_randomized
    {J Ω_aux 𝓧 𝓨 : Type*} [Fintype J] [DecidableEq J]
    [MeasurableSpace Ω_aux] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    (μ_aux : Measure Ω_aux) [IsProbabilityMeasure μ_aux]
    {ν : Measure 𝓨} [SigmaFinite ν]
    (f : (J → Bool) → 𝓨 → ℝ) (hf_meas : ∀ θ, Measurable (f θ)) (hf_mem : ∀ θ, MemLp (f θ) 2 ν)
    (P : (J → Bool) → Measure 𝓧) [∀ θ, IsProbabilityMeasure (P θ)]
    (ρ : J → ℝ)
    (hsep : ∀ θ θ' : J → Bool,
      ∑ r : J, (if θ r ≠ θ' r then (ρ r) ^ 2 else 0) ≤ ∫ y, (f θ y - f θ' y) ^ 2 ∂ν)
    (fHat : Ω_aux → 𝓧 → 𝓨 → ℝ)
    (hfHat : Measurable (Function.uncurry (Function.uncurry fHat)))
    (hfHat_mem : ∀ z x, MemLp (fHat z x) 2 ν)
    (hfHat_int : ∀ θ,
      Integrable (fun p : Ω_aux × 𝓧 ↦ ∫ y, (fHat p.1 p.2 y - f θ y) ^ 2 ∂ν)
        (μ_aux.prod (P θ))) :
    (1 / 8 : ℝ) * ∑ r : J, (ρ r) ^ 2 *
        (1 - ⨆ θ : {θ : J → Bool // θ r = false},
          MeasureTheory.tvDist (P θ.1) (P (Function.update θ.1 r true)) / 2) ≤
      (2 ^ Fintype.card J : ℝ)⁻¹ *
        ∑ θ : J → Bool, ∫ x, (∫ z, (∫ y, (fHat z x y - f θ y) ^ 2 ∂ν) ∂μ_aux) ∂(P θ) ∧
    (1 / 8 : ℝ) * ∑ r : J, (ρ r) ^ 2 *
        (1 - ⨆ θ : {θ : J → Bool // θ r = false},
          MeasureTheory.tvDist (P θ.1) (P (Function.update θ.1 r true)) / 2) ≤
      ⨆ θ : J → Bool, ∫ x, (∫ z, (∫ y, (fHat z x y - f θ y) ^ 2 ∂ν) ∂μ_aux) ∂(P θ) := by
  let P' : (J → Bool) → Measure (Ω_aux × 𝓧) := fun θ ↦ μ_aux.prod (P θ)
  have : ∀ θ, IsProbabilityMeasure (P' θ) := fun θ ↦ by dsimp [P']; infer_instance
  obtain ⟨havg_p, hsup_p⟩ :=
    assouad_l2_minimax f hf_meas hf_mem P' ρ hsep (Function.uncurry fHat) hfHat
      (fun p ↦ hfHat_mem p.1 p.2) hfHat_int
  have hprod_eq : ∀ θ : J → Bool,
      ∫ p : Ω_aux × 𝓧, (∫ y, (Function.uncurry fHat p y - f θ y) ^ 2 ∂ν) ∂(P' θ) =
        ∫ x, (∫ z, (∫ y, (fHat z x y - f θ y) ^ 2 ∂ν) ∂μ_aux) ∂(P θ) :=
    fun θ ↦ integral_prod_symm _ (hfHat_int θ)
  have hlhs_le := assouad_l2_lhs_prod_le μ_aux P ρ
  simp_rw [hprod_eq] at havg_p hsup_p
  exact ⟨hlhs_le.trans havg_p, hlhs_le.trans hsup_p⟩

end AssouadL2

end ProbabilityTheory
