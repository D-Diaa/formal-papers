module

public import PaperLib.Probability.ParabolicSPDE.BesselKernel
public import PaperLib.Probability.ParabolicSPDE.NullExtension
public import PaperLib.Probability.ParabolicSPDE.OrthogonalSeries

import PaperLib.Probability.StochasticCalculus.LevyCharacterization.Basic
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.BrownianMotion.Martingale

/-!
# Cylindrical Lévy Characterization and Predictable Wiener Integrals

This module bridges continuous $L^2$-martingale calculus on null-augmented filtrations with
cylindrical Brownian motions and scalar cylindrical Wiener integrals:

1. `ProbabilityTheory.isCylindricalPreBrownian_of_martingale_covariation`: multidimensional
   cylindrical Lévy characterization from pairwise quadratic covariations `⟨B j, B k⟩_t = δ_{jk} t`.
2. `ProbabilityTheory.exists_cylindricalBrownian_extend_past_horizon`: extends a stopped
   orthogonal family `B₀` on `[0, T]` past `T` using an auxiliary cylindrical Brownian motion `W`,
   yielding an everywhere-continuous cylindrical pre-Brownian family agreeing with `B₀` on `[0, T]`.
3. `ProbabilityTheory.exists_frozenCylindricalBrownian`: freezes a cylindrical pre-Brownian family
   at horizon `T` into clean continuous `HasBracketDensity` martingales with orthogonal cross-modes.
4. `ProbabilityTheory.exists_isCylindricalWienerIntegral_of_predictable`: constructs a scalar
   cylindrical Wiener integral `I` from predictable `ℓ²`-integrable coefficients `Φ`, together with
   its bracket density and universal cross-variation law.
5. `ProbabilityTheory.IsCylindricalWienerIntegral.congr_ae_integrand`: transfers
   `IsCylindricalWienerIntegral` across `(timeMeasure T × P)`-a.e. equal integrands.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

section CylindricalLevy

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω}

private lemma isStronglyPredictable_indicator_Iic {ℱ : Filtration ℝ≥0 mΩ} (T : ℝ≥0) :
    IsStronglyPredictable ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ if s ≤ T then (1 : ℝ) else 0) := by
  have hS : MeasurableSet[ℱ.predictable] (Set.Iic T ×ˢ (Set.univ : Set Ω)) := by
    have hEq : (Set.Iic T ×ˢ (Set.univ : Set Ω)) =
        ({(0 : ℝ≥0)} ×ˢ (Set.univ : Set Ω)) ∪ (Set.Ioc 0 T ×ˢ (Set.univ : Set Ω)) := by
      ext ⟨s, ω⟩
      simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_Ioc]
      constructor
      · intro hs
        rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ s) with h0 | hpos
        · exact Or.inl h0.symm
        · exact Or.inr ⟨hpos, hs⟩
      · rintro (rfl | ⟨_, hs⟩)
        · exact bot_le
        · exact hs
    rw [hEq]
    have h0 : MeasurableSet[ℱ.predictable] ({(0 : ℝ≥0)} ×ˢ (Set.univ : Set Ω)) := by
      simpa only [NNReal.bot_eq_zero] using
        measurableSet_predictable_singleton_bot_prod (𝓕 := ℱ) MeasurableSet.univ
    have h1 : MeasurableSet[ℱ.predictable] (Set.Ioc 0 T ×ˢ (Set.univ : Set Ω)) :=
      measurableSet_predictable_Ioc_prod (𝓕 := ℱ) 0 T MeasurableSet.univ
    exact h0.union h1
  have hfn : (Function.uncurry fun (s : ℝ≥0) (_ : Ω) ↦ if s ≤ T then (1 : ℝ) else 0) =
      (Set.Iic T ×ˢ (Set.univ : Set Ω)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ⟨s, ω⟩
    by_cases hs : s ≤ T <;> simp [hs]
  change StronglyMeasurable[ℱ.predictable] _
  rw [hfn]
  exact stronglyMeasurable_const.indicator hS

private lemma integral_Ioc_indicator_Iic (T t : ℝ≥0) :
    ∫ r in Set.Ioc 0 t, (if r ≤ T then (1 : ℝ) else 0) ∂nnvolume = ((min t T : ℝ≥0) : ℝ) := by
  have h0 : ∀ (s : ℝ≥0) (_ : Unit), T < s → (if s ≤ T then (1 : ℝ) else 0) = 0 :=
    fun s _ hs ↦ by simp [not_le.mpr hs]
  rw [integral_Ioc_eq_of_eq_zero_gt (c := fun s (_ : Unit) ↦ if s ≤ T then (1 : ℝ) else 0) h0 t ()]
  have hcongr : Set.EqOn (fun r : ℝ≥0 ↦ if r ≤ T then (1 : ℝ) else 0) (fun _ ↦ (1 : ℝ))
      (Set.Ioc 0 (min t T)) := fun r hr ↦ by simp [hr.2.trans (min_le_right t T)]
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const, Measure.real_def,
    TauCeti.nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, smul_eq_mul, mul_one]

private lemma martingale_frozen_of_martingale {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X ℱ P) (T : ℝ≥0) :
    Martingale (fun t ω ↦ X (min t T) ω) ℱ P := by
  refine ⟨fun t ↦ (hX.stronglyAdapted (min t T)).mono (ℱ.mono (min_le_left t T)),
    fun s t hst ↦ ?_⟩
  dsimp only
  by_cases hsT : s ≤ T
  · have hmin_s : min s T = s := min_eq_left hsT
    have hle : s ≤ min t T := le_min hst hsT
    rw [hmin_s]
    exact hX.condExp_ae_eq hle
  · have hTs : T ≤ s := le_of_not_ge hsT
    have hmin_s : min s T = T := min_eq_right hTs
    have hmin_t : min t T = T := min_eq_right (hTs.trans hst)
    rw [hmin_s, hmin_t]
    exact (condExp_of_stronglyMeasurable (ℱ.le s)
      ((hX.stronglyAdapted T).mono (ℱ.mono hTs)) (hX.integrable T)).eventuallyEq

private lemma integral_sub_mul_sub_of_cylindrical [DecidableEq κ]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : κ → ℝ≥0 → Ω → ℝ} (hB : IsCylindricalPreBrownian ℱ B P)
    {j k : κ} {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (B j t ω - B j s ω) * (B k t ω - B k s ω) ∂P =
      if j = k then (t : ℝ) - (s : ℝ) else 0 := by
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    have hBj := hB.isFilteredPreBrownianReal j
    have hlaw := hBj.hasLaw_sub_of_le hst
    have hsq : ∫ ω, (B j t ω - B j s ω) * (B j t ω - B j s ω) ∂P =
        ∫ x, x ^ 2 ∂(gaussianReal 0 (t - s)) := by
      have hmeas : Measurable (B j t - B j s) :=
        ((hB.adapted j t).mono (ℱ.le t) le_rfl).sub ((hB.adapted j s).mono (ℱ.le s) le_rfl)
      have heq : (fun ω ↦ (B j t ω - B j s ω) * (B j t ω - B j s ω)) =
          fun ω ↦ (B j t - B j s) ω ^ 2 := by ext ω; simp [sq]
      rw [heq, ← hlaw.map_eq, integral_map hmeas.aemeasurable (by fun_prop)]
    rw [hsq]
    have hvar := variance_id_gaussianReal (μ := (0 : ℝ)) (v := t - s)
    rw [variance_eq_integral aemeasurable_id] at hvar
    simp only [id_eq, integral_id_gaussianReal, sub_zero, NNReal.coe_sub hst] at hvar
    exact hvar
  · simp only [hjk, ↓reduceIte]
    have hind : IndepFun (B j t - B j s) (B k t - B k s) P := hB.indepFun_sub_of_ne hjk hst
    have hBj := hB.isFilteredPreBrownianReal j
    have hm1 : AEStronglyMeasurable (B j t - B j s) P :=
      (((hB.adapted j t).mono (ℱ.le t) le_rfl).sub
        ((hB.adapted j s).mono (ℱ.le s) le_rfl)).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (B k t - B k s) P :=
      (((hB.adapted k t).mono (ℱ.le t) le_rfl).sub
        ((hB.adapted k s).mono (ℱ.le s) le_rfl)).aestronglyMeasurable
    have hmul : ∫ ω, (B j t ω - B j s ω) * (B k t ω - B k s ω) ∂P =
        (∫ ω, (B j t - B j s) ω ∂P) * ∫ ω, (B k t - B k s) ω ∂P :=
      hind.integral_fun_mul_eq_mul_integral hm1 hm2
    have hzero : ∫ ω, (B j t - B j s) ω ∂P = 0 := by
      have hmeas : Measurable (B j t - B j s) :=
        ((hB.adapted j t).mono (ℱ.le t) le_rfl).sub ((hB.adapted j s).mono (ℱ.le s) le_rfl)
      rw [show ∫ ω, (B j t - B j s) ω ∂P = ∫ x, x ∂(P.map (B j t - B j s)) from
        (integral_map hmeas.aemeasurable aemeasurable_id.aestronglyMeasurable).symm,
        (hBj.hasLaw_sub_of_le hst).map_eq, integral_id_gaussianReal]
    rw [hmul, hzero, zero_mul]

private lemma condExp_sub_mul_sub_of_cylindrical [DecidableEq κ]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : κ → ℝ≥0 → Ω → ℝ} (hB : IsCylindricalPreBrownian ℱ B P)
    {j k : κ} {s t : ℝ≥0} (hst : s ≤ t) :
    P[fun ω ↦ (B j t ω - B j s ω) * (B k t ω - B k s ω) | ℱ s] =ᵐ[P]
      fun _ ↦ if j = k then (t : ℝ) - (s : ℝ) else 0 := by
  let Δ : Ω → (κ → ℝ) := fun ω i ↦ B i t ω - B i s ω
  have hΔ : Measurable Δ := Measurable.of_eval fun i ↦
    ((hB.adapted i t).mono (ℱ.le t) le_rfl).sub ((hB.adapted i s).mono (ℱ.le s) le_rfl)
  let φ : (κ → ℝ) → ℝ := fun v ↦ v j * v k
  have hφ : Measurable φ := (measurable_pi_apply j).mul (measurable_pi_apply k)
  have hcomp_meas : StronglyMeasurable[.comap Δ inferInstance] (φ ∘ Δ) :=
    (hφ.comp (comap_measurable Δ)).stronglyMeasurable
  have hcond := condExp_indep_eq hΔ.comap_le (ℱ.le s) hcomp_meas (hB.indep_pi_sub hst)
  simpa only [φ, Δ, Function.comp_def, integral_sub_mul_sub_of_cylindrical hB hst] using hcond

private lemma martingale_mul_of_cylindrical_ne {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : κ → ℝ≥0 → Ω → ℝ} (hB : IsCylindricalPreBrownian ℱ B P)
    {j k : κ} (hjk : j ≠ k) :
    Martingale (fun t ω ↦ B j t ω * B k t ω) ℱ P := by
  classical
  have hBj := hB.isFilteredPreBrownianReal j
  have hBk := hB.isFilteredPreBrownianReal k
  refine ⟨fun t ↦ (hB.stronglyAdapted j t).mul (hB.stronglyAdapted k t), fun s t hst ↦ ?_⟩
  change P[fun ω ↦ B j t ω * B k t ω | ℱ s] =ᵐ[P] fun ω ↦ B j s ω * B k s ω
  let f1 : Ω → ℝ := fun ω ↦ B j s ω * B k s ω
  let f2 : Ω → ℝ := fun ω ↦ B j s ω * (B k t ω - B k s ω)
  let f3 : Ω → ℝ := fun ω ↦ (B j t ω - B j s ω) * B k s ω
  let f4 : Ω → ℝ := fun ω ↦ (B j t ω - B j s ω) * (B k t ω - B k s ω)
  have hsplit : (fun ω ↦ B j t ω * B k t ω) = ((f1 + f2) + f3) + f4 := by
    ext ω; simp only [Pi.add_apply, f1, f2, f3, f4]; ring
  have hL2_j (r : ℝ≥0) : MemLp (B j r) 2 P := hBj.toIsPreBrownianReal.memLp_eval r (by simp)
  have hL2_k (r : ℝ≥0) : MemLp (B k r) 2 P := hBk.toIsPreBrownianReal.memLp_eval r (by simp)
  have hi1 : Integrable f1 P := (hL2_j s).integrable_mul (hL2_k s)
  have hi2 : Integrable f2 P := (hL2_j s).integrable_mul ((hL2_k t).sub (hL2_k s))
  have hi3 : Integrable f3 P := ((hL2_j t).sub (hL2_j s)).integrable_mul (hL2_k s)
  have hi4 : Integrable f4 P := ((hL2_j t).sub (hL2_j s)).integrable_mul ((hL2_k t).sub (hL2_k s))
  have hc1 : P[f1 | ℱ s] =ᵐ[P] f1 :=
    (condExp_of_stronglyMeasurable (ℱ.le s)
      ((hB.stronglyAdapted j s).mul (hB.stronglyAdapted k s)) hi1).eventuallyEq
  have hinc_k : P[B k t - B k s | ℱ s] =ᵐ[P] 0 := by
    have h1 := condExp_sub (hBk.martingale.integrable t) (hBk.martingale.integrable s) (ℱ s)
    filter_upwards [h1, hBk.martingale.condExp_ae_eq hst,
      (condExp_of_stronglyMeasurable (ℱ.le s) (hB.stronglyAdapted k s)
        (hBk.martingale.integrable s)).eventuallyEq] with ω e1 e2 e3
    rw [e1, Pi.sub_apply, e2, e3, sub_self]; rfl
  have hinc_j : P[B j t - B j s | ℱ s] =ᵐ[P] 0 := by
    have h1 := condExp_sub (hBj.martingale.integrable t) (hBj.martingale.integrable s) (ℱ s)
    filter_upwards [h1, hBj.martingale.condExp_ae_eq hst,
      (condExp_of_stronglyMeasurable (ℱ.le s) (hB.stronglyAdapted j s)
        (hBj.martingale.integrable s)).eventuallyEq] with ω e1 e2 e3
    rw [e1, Pi.sub_apply, e2, e3, sub_self]; rfl
  have hc2 : P[f2 | ℱ s] =ᵐ[P] 0 := by
    have hpull := condExp_mul_of_stronglyMeasurable_left (hB.stronglyAdapted j s) hi2
      ((hBk.martingale.integrable t).sub (hBk.martingale.integrable s))
    filter_upwards [hpull, hinc_k] with ω e1 e2
    change P[B j s * fun ω ↦ B k t ω - B k s ω | ℱ s] ω = 0
    rw [e1, Pi.mul_apply]
    change B j s ω * P[B k t - B k s | ℱ s] ω = 0
    rw [e2, Pi.zero_apply, mul_zero]
  have hc3 : P[f3 | ℱ s] =ᵐ[P] 0 := by
    have hpull := condExp_mul_of_stronglyMeasurable_right (hB.stronglyAdapted k s) hi3
      ((hBj.martingale.integrable t).sub (hBj.martingale.integrable s))
    filter_upwards [hpull, hinc_j] with ω e1 e2
    change P[(fun ω ↦ B j t ω - B j s ω) * B k s | ℱ s] ω = 0
    rw [e1, Pi.mul_apply]
    change P[B j t - B j s | ℱ s] ω * B k s ω = 0
    rw [e2, Pi.zero_apply, zero_mul]
  have hc4 : P[f4 | ℱ s] =ᵐ[P] 0 := by
    have h := condExp_sub_mul_sub_of_cylindrical (j := j) (k := k) hB hst
    filter_upwards [h] with ω hω
    simpa only [f4, hjk, ↓reduceIte, Pi.zero_apply] using hω
  rw [hsplit]
  have hadd1 := condExp_add ((hi1.add hi2).add hi3) hi4 (ℱ s)
  have hadd2 := condExp_add (hi1.add hi2) hi3 (ℱ s)
  have hadd3 := condExp_add hi1 hi2 (ℱ s)
  filter_upwards [hadd1, hadd2, hadd3, hc1, hc2, hc3, hc4] with ω e1 e2 e3 a1 a2 a3 a4
  simp only [Pi.add_apply, Pi.zero_apply] at e1 e2 e3 a1 a2 a3 a4
  rw [e1, e2, e3, a1, a2, a3, a4]; dsimp only [f1]; ring

/-- **Cylindrical Lévy Martingale Characterization**: an arbitrary family `B : κ → ℝ≥0 → Ω → ℝ` of
a.s. continuous, square-integrable `ℱ`-martingales starting a.s. at `0` whose pairwise compensated
products `B j t * B k t - δ_{jk} t` are `ℱ`-martingales is a cylindrical filtered pre-Brownian
family relative to `ℱ` under `P`. -/
theorem isCylindricalPreBrownian_of_martingale_covariation [DecidableEq κ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}
    (hM : ∀ k, Martingale (B k) ℱ P)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (h0 : ∀ k, B k 0 =ᵐ[P] 0)
    (hL2 : ∀ k t, MemLp (B k t) 2 P)
    (hcov : ∀ j k, Martingale
      (fun t ω ↦ B j t ω * B k t ω - if j = k then (t : ℝ) else 0) ℱ P) :
    IsCylindricalPreBrownian ℱ B P := by
  have hadp (k : κ) : Adapted ℱ (B k) := fun t ↦ ((hM k).stronglyAdapted t).measurable
  have hcoord (k : κ) : IsFilteredPreBrownianReal ℱ (B k) P := by
    refine (isFilteredPreBrownianReal_iff_martingale_and_sq_sub (hadp k) (hc k) (h0 k)).mpr
      ⟨hM k, hL2 k, ?_⟩
    have heq : (fun t ω ↦ B k t ω ^ 2 - (t : ℝ)) =
        fun t ω ↦ B k t ω * B k t ω - if k = k then (t : ℝ) else 0 := by
      ext t ω; simp [sq]
    rw [heq]; exact hcov k k
  have hfin_law : ∀ (F : Finset κ) {s t : ℝ≥0}, s ≤ t → ∀ {A : Set Ω}, MeasurableSet[ℱ s] A →
      (P.restrict A).map (fun ω (i : ↥F) ↦ B i.1 t ω - B i.1 s ω) =
        (P A) • Measure.pi (fun _ : ↥F ↦ gaussianReal 0 (t - s)) := by
    intro F s t hst A hA
    let Δ : Ω → (↥F → ℝ) := fun ω i ↦ B i.1 t ω - B i.1 s ω
    have hΔ : Measurable Δ := Measurable.of_eval fun i : ↥F ↦
      ((hadp i.1 t).mono (ℱ.le t) le_rfl).sub ((hadp i.1 s).mono (ℱ.le s) le_rfl)
    have : IsFiniteMeasure ((P.restrict A).map Δ) := Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure ((P A) • Measure.pi (fun _ : ↥F ↦ gaussianReal 0 (t - s))) :=
      ⟨by simp [measure_univ]⟩
    apply Measure.ext_of_charFunDual
    funext L
    let θ : ↥F → ℝ := fun i ↦ L (Pi.single i 1)
    have hL_eq (v : ↥F → ℝ) : L v = ∑ i : ↥F, θ i * v i := by
      have hv : v = ∑ i : ↥F, v i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      simp only [map_sum, map_smul, smul_eq_mul, θ, mul_comm]
    have hrhs : charFunDual ((P A) • Measure.pi (fun _ : ↥F ↦ gaussianReal 0 (t - s))) L =
        (P.real A : ℂ) * Complex.exp (-(∑ i : ↥F, (θ i : ℂ) ^ 2) * ((t - s : ℝ≥0) : ℂ) / 2) := by
      rw [charFunDual_apply, integral_smul_measure, ← charFunDual_apply, charFunDual_pi]
      have hterm (i : ↥F) :
          charFunDual (gaussianReal 0 (t - s))
            (L.comp (ContinuousLinearMap.single ℝ (fun _ : ↥F ↦ ℝ) i)) =
          Complex.exp (-((θ i : ℂ) ^ 2) * ((t - s : ℝ≥0) : ℂ) / 2) := by
        rw [charFunDual_apply]
        have hcomp (x : ℝ) :
            (L.comp (ContinuousLinearMap.single ℝ (fun _ : ↥F ↦ ℝ) i)) x = θ i * x := by
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
            hL_eq, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte]
        simp_rw [hcomp]
        have hcf : ∫ x, Complex.exp (((θ i * x : ℝ) : ℂ) * Complex.I)
            ∂(gaussianReal 0 (t - s)) = charFun (gaussianReal 0 (t - s)) (θ i) := by
          rw [charFun_apply_real]
          congr 1; ext x; push_cast; ring
        rw [hcf, charFun_gaussianReal]
        simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
        congr 1; ring
      simp_rw [hterm, ← Complex.exp_sum, Measure.real_def, Complex.real_smul]
      congr 2
      rw [← Finset.sum_div, ← Finset.sum_mul, Finset.sum_neg_distrib]
    have hlhs : charFunDual ((P.restrict A).map Δ) L =
        ∫ ω in A, Complex.exp (((L (Δ ω) : ℝ) : ℂ) * Complex.I) ∂P := by
      rw [charFunDual_apply, integral_map hΔ.aemeasurable (by fun_prop)]
    rw [hlhs, hrhs]
    let S : ℝ := ∑ i : ↥F, θ i ^ 2
    by_cases hS : S = 0
    · have hθ0 (i : ↥F) : θ i = 0 := by
        have hsq : θ i ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (θ j))).mp hS i (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp hsq
      have hL0 (ω : Ω) : L (Δ ω) = 0 := by simp [hL_eq, hθ0]
      simp [hL0, hθ0, Complex.real_smul]
    · have hS_pos : 0 < S :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg (θ i)) (Ne.symm hS)
      let R : ℝ := Real.sqrt S
      have hR_pos : 0 < R := Real.sqrt_pos.mpr hS_pos
      have hR_ne : R ≠ 0 := hR_pos.ne'
      have hR_sq : R ^ 2 = S := Real.sq_sqrt hS_pos.le
      let W : ℝ≥0 → Ω → ℝ := fun r ω ↦ R⁻¹ * ∑ i : ↥F, θ i * B i.1 r ω
      have hadpW : Adapted ℱ W := fun r ↦
        (Finset.measurable_fun_sum Finset.univ fun i _ ↦
          (hadp i.1 r).const_mul (θ i)).const_mul R⁻¹
      have hcW : ∀ᵐ ω ∂P, Continuous (fun r ↦ W r ω) := by
        have hall : ∀ᵐ ω ∂P, ∀ i : ↥F, Continuous (fun r ↦ B i.1 r ω) :=
          ae_all_iff.mpr fun i ↦ hc i.1
        filter_upwards [hall] with ω hω
        dsimp only [W]
        fun_prop
      have h0W : W 0 =ᵐ[P] 0 := by
        have hall : ∀ᵐ ω ∂P, ∀ i : ↥F, B i.1 0 ω = 0 := ae_all_iff.mpr fun i ↦ h0 i.1
        filter_upwards [hall] with ω hω
        simp [W, hω]
      have hMW : Martingale W ℱ P := by
        have hsum : Martingale (fun r ω ↦ ∑ i : ↥F, θ i * B i.1 r ω) ℱ P :=
          martingale_finset_sum Finset.univ fun i _ ↦ (hM i.1).smul (θ i)
        exact hsum.smul R⁻¹
      have hL2W (r : ℝ≥0) : MemLp (W r) 2 P := by
        have hsum : MemLp (fun ω ↦ ∑ i : ↥F, θ i * B i.1 r ω) 2 P :=
          memLp_finsetSum Finset.univ fun i _ ↦ (hL2 i.1 r).const_mul (θ i)
        exact hsum.const_mul R⁻¹
      have hMsqW : Martingale (fun r ω ↦ W r ω ^ 2 - (r : ℝ)) ℱ P := by
        have hrep : (fun r ω ↦ W r ω ^ 2 - (r : ℝ)) = fun r ω ↦
            (R ^ 2)⁻¹ * ∑ i : ↥F, ∑ j : ↥F, (θ i * θ j) *
              (B i.1 r ω * B j.1 r ω - if i.1 = j.1 then (r : ℝ) else 0) := by
          ext r ω
          have hdiag : ∑ i : ↥F, ∑ j : ↥F,
              (θ i * θ j) * (if i.1 = j.1 then (r : ℝ) else 0) = R ^ 2 * (r : ℝ) := by
            have hinner (i : ↥F) :
                ∑ j : ↥F, (θ i * θ j) * (if i.1 = j.1 then (r : ℝ) else 0) =
                  θ i ^ 2 * (r : ℝ) := by
              rw [Finset.sum_eq_single i]
              · simp [sq]
              · intro j _ hji
                have hne : i.1 ≠ j.1 := fun h ↦ hji (Subtype.ext h.symm)
                simp [hne]
              · intro hi; exact absurd (Finset.mem_univ i) hi
            simp_rw [hinner, ← Finset.sum_mul, hR_sq]
            rfl
          have hquad : ∑ i : ↥F, ∑ j : ↥F, (θ i * θ j) * (B i.1 r ω * B j.1 r ω) =
              (∑ i : ↥F, θ i * B i.1 r ω) ^ 2 := by
            rw [sq, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          have hsub : ∑ i : ↥F, ∑ j : ↥F, (θ i * θ j) *
                (B i.1 r ω * B j.1 r ω - if i.1 = j.1 then (r : ℝ) else 0) =
              (∑ i : ↥F, θ i * B i.1 r ω) ^ 2 - R ^ 2 * (r : ℝ) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, hquad, hdiag]
          rw [hsub]
          dsimp only [W]
          field_simp [hR_ne]
        rw [hrep]
        have houter : Martingale (fun r ω ↦ ∑ i : ↥F, ∑ j : ↥F, (θ i * θ j) *
            (B i.1 r ω * B j.1 r ω - if i.1 = j.1 then (r : ℝ) else 0)) ℱ P :=
          martingale_finset_sum Finset.univ fun i _ ↦
            martingale_finset_sum Finset.univ fun j _ ↦ (hcov i.1 j.1).smul (θ i * θ j)
        exact houter.smul (R ^ 2)⁻¹
      have hW : IsFilteredPreBrownianReal ℱ W P :=
        (isFilteredPreBrownianReal_iff_martingale_and_sq_sub hadpW hcW h0W).mpr ⟨hMW, hL2W, hMsqW⟩
      have hLΔ (ω : Ω) : L (Δ ω) = R * (W t ω - W s ω) := by
        rw [hL_eq]
        dsimp only [Δ, W]
        rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_assoc, mul_inv_cancel₀ hR_ne, one_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      let g : Ω → ℂ := fun ω ↦ Complex.exp (((R * (W t ω - W s ω) : ℝ) : ℂ) * Complex.I)
      have hD : Measurable (W t - W s) :=
        ((hadpW t).mono (ℱ.le t) le_rfl).sub ((hadpW s).mono (ℱ.le s) le_rfl)
      have hg_meas : StronglyMeasurable[.comap (W t - W s) inferInstance] g := by
        have hφ : Measurable (fun x : ℝ ↦ Complex.exp (((R * x : ℝ) : ℂ) * Complex.I)) := by
          fun_prop
        exact (hφ.comp (comap_measurable (W t - W s))).stronglyMeasurable
      have hg_int : Integrable g P :=
        Integrable.of_bound (hg_meas.mono hD.comap_le).aestronglyMeasurable 1
          (.of_forall fun ω ↦ le_of_eq (Complex.norm_exp_ofReal_mul_I (R * (W t ω - W s ω))))
      have hcond : P[g | ℱ s] =ᵐ[P] fun _ ↦ ∫ ω, g ω ∂P :=
        condExp_indep_eq hD.comap_le (ℱ.le s) hg_meas (hW.indep_sub hst)
      have hint_g : ∫ ω, g ω ∂P =
          Complex.exp (-(∑ i : ↥F, (θ i : ℂ) ^ 2) * ((t - s : ℝ≥0) : ℂ) / 2) := by
        have hcf : ∫ ω, g ω ∂P = charFun (gaussianReal 0 (t - s)) R := by
          rw [← (hW.hasLaw_sub_of_le hst).map_eq, charFun_apply_real,
            integral_map hD.aemeasurable (by fun_prop)]
          congr 1; ext ω; simp [g]
        rw [hcf, charFun_gaussianReal]
        simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
        have hRS : (R : ℂ) ^ 2 = ∑ i : ↥F, (θ i : ℂ) ^ 2 := by
          rw [← Complex.ofReal_pow, hR_sq]
          simp [S]
        rw [hRS]; congr 1; ring
      simp_rw [hLΔ]
      rw [← setIntegral_condExp (ℱ.le s) hg_int hA,
        setIntegral_congr_ae (ℱ.le s A hA) (hcond.mono fun ω hω _ ↦ hω),
        setIntegral_const, Complex.real_smul, hint_g]
  refine ⟨fun k ↦ (hcoord k).toIsPreBrownianReal, hadp, ?_, ?_⟩
  · intro s t hst
    let Δ_all : Ω → (κ → ℝ) := fun ω k ↦ B k t ω - B k s ω
    have hΔ_all : Measurable Δ_all := Measurable.of_eval fun k ↦
      ((hadp k t).mono (ℱ.le t) le_rfl).sub ((hadp k s).mono (ℱ.le s) le_rfl)
    let p1 : Set (Set Ω) := (Δ_all ⁻¹' ·) '' measurableCylinders (fun _ : κ ↦ ℝ)
    let p2 : Set (Set Ω) := {A | MeasurableSet[ℱ s] A}
    have hp1 : IsPiSystem p1 := isPiSystem_measurableCylinders.comap Δ_all
    have hp2 : IsPiSystem p2 := fun _ hA _ hB _ ↦ hA.inter hB
    have hm1 : MeasurableSpace.comap Δ_all MeasurableSpace.pi =
        MeasurableSpace.generateFrom p1 := by
      rw [← generateFrom_measurableCylinders, MeasurableSpace.comap_generateFrom]
    have hm2 : ℱ s = MeasurableSpace.generateFrom p2 :=
      (@MeasurableSpace.generateFrom_measurableSet Ω (ℱ s)).symm
    refine IndepSets.indep hΔ_all.comap_le (ℱ.le s) hp1 hp2 hm1 hm2 ?_
    rw [IndepSets_iff]
    rintro _ A ⟨C, hC, rfl⟩ hA
    obtain ⟨F, S, hS, rfl⟩ := (mem_measurableCylinders C).mp hC
    let ΔF : Ω → (↥F → ℝ) := fun ω i ↦ B i.1 t ω - B i.1 s ω
    have hΔF : Measurable ΔF := Measurable.of_eval fun i : ↥F ↦
      ((hadp i.1 t).mono (ℱ.le t) le_rfl).sub ((hadp i.1 s).mono (ℱ.le s) le_rfl)
    have hpre : Δ_all ⁻¹' cylinder F S = ΔF ⁻¹' S := rfl
    dsimp only
    rw [hpre]
    have h1 : P (ΔF ⁻¹' S ∩ A) =
        P A * Measure.pi (fun _ : ↥F ↦ gaussianReal 0 (t - s)) S := by
      rw [← Measure.restrict_apply (hΔF hS), ← Measure.map_apply hΔF hS,
        hfin_law F hst hA, smul_apply, smul_eq_mul]
    have h2 : P (ΔF ⁻¹' S) = Measure.pi (fun _ : ↥F ↦ gaussianReal 0 (t - s)) S := by
      have h := hfin_law F hst MeasurableSet.univ
      rw [Measure.restrict_univ, measure_univ, one_smul] at h
      rw [← Measure.map_apply hΔF hS, h]
    rw [h1, h2, mul_comm]
  · intro k l hkl s t hst
    have hDk : Measurable (B k t - B k s) :=
      ((hadp k t).mono (ℱ.le t) le_rfl).sub ((hadp k s).mono (ℱ.le s) le_rfl)
    have hDl : Measurable (B l t - B l s) :=
      ((hadp l t).mono (ℱ.le t) le_rfl).sub ((hadp l s).mono (ℱ.le s) le_rfl)
    rw [indepFun_iff_map_prod_eq_prod_map_map hDk.aemeasurable hDl.aemeasurable]
    let F : Finset κ := {k, l}
    have hkF : k ∈ F := by simp [F]
    have hlF : l ∈ F := by simp [F]
    let ΔF : Ω → (↥F → ℝ) := fun ω i ↦ B i.1 t ω - B i.1 s ω
    have hΔF : Measurable ΔF := Measurable.of_eval fun i : ↥F ↦
      ((hadp i.1 t).mono (ℱ.le t) le_rfl).sub ((hadp i.1 s).mono (ℱ.le s) le_rfl)
    let e : (↥F → ℝ) → ℝ × ℝ := fun v ↦ (v ⟨k, hkF⟩, v ⟨l, hlF⟩)
    have he : Measurable e := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have hlawF : P.map ΔF = Measure.pi (fun _ : ↥F ↦ gaussianReal 0 (t - s)) := by
      have h := hfin_law F hst MeasurableSet.univ
      simpa only [Measure.restrict_univ, measure_univ, one_smul] using h
    have hcomp : (fun ω ↦ ((B k t - B k s) ω, (B l t - B l s) ω)) = e ∘ ΔF := rfl
    rw [hcomp, ← Measure.map_map he hΔF, hlawF,
      ((hcoord k).hasLaw_sub_of_le hst).map_eq, ((hcoord l).hasLaw_sub_of_le hst).map_eq]
    refine (Measure.prod_eq fun U V hU hV ↦ ?_).symm
    rw [Measure.map_apply he (hU.prod hV)]
    have hpre : e ⁻¹' (U ×ˢ V) =
        Set.univ.pi (fun i : ↥F ↦ if i.1 = k then U else V) := by
      ext v
      simp only [e, Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
      constructor
      · rintro ⟨hvU, hvV⟩ ⟨i, hi⟩
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · simpa only [↓reduceIte] using hvU
        · rcases Finset.mem_singleton.mp hi' with rfl
          simpa only [hkl.symm, ↓reduceIte] using hvV
      · intro h
        exact ⟨by simpa only [↓reduceIte] using h ⟨k, hkF⟩,
          by simpa only [hkl.symm, ↓reduceIte] using h ⟨l, hlF⟩⟩
    rw [hpre, Measure.pi_pi]
    have hF_univ : (Finset.univ : Finset ↥F) = {⟨k, hkF⟩, ⟨l, hlF⟩} := by
      ext ⟨i, hi⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff]
      simpa only [F, Finset.mem_insert, Finset.mem_singleton] using hi
    have hne : (⟨k, hkF⟩ : ↥F) ≠ ⟨l, hlF⟩ := fun h ↦ hkl (congrArg Subtype.val h)
    rw [hF_univ, Finset.prod_pair hne]
    simp [hkl.symm]

/-- Null-augmented filtration viewed directly on `NullMeasurableSpace Ω₀ P₀`. -/
def nullFiltration {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    (ℱ₀ : Filtration ℝ≥0 mΩ₀) (P₀ : Measure Ω₀) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω₀ P₀)) :=
  ℱ₀.nullAugment P₀

/-- Completed measure viewed directly on `NullMeasurableSpace Ω₀ P₀`. -/
def nullMeasure {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} (P₀ : Measure Ω₀) :
    Measure (NullMeasurableSpace Ω₀ P₀) :=
  P₀.completion

/-- `nullMeasure P₀` is a probability measure whenever `P₀` is. -/
instance instIsProbabilityMeasureNullMeasure {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] :
    IsProbabilityMeasure (nullMeasure P₀) :=
  ⟨(P₀.completion_apply Set.univ).trans measure_univ⟩

/-- Extending a stopped orthogonal family of continuous bracket-density-`1` martingales `B₀` on
`[0, T]` past `T` using an auxiliary cylindrical pre-Brownian family `W` yields an
everywhere-continuous cylindrical filtered pre-Brownian family `B` agreeing a.s. with `B₀` on
`[0, T]`. -/
theorem exists_cylindricalBrownian_extend_past_horizon
    {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {T : ℝ≥0}
    {B₀ W : κ → ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ}
    (hB₀ : ∀ k, HasBracketDensity (nullFiltration ℱ₀ P₀) (nullMeasure P₀) T (B₀ k)
      (fun s _ ↦ if s ≤ T then 1 else 0))
    (horth : ∀ j k, j ≠ k → Martingale (fun t ω ↦ B₀ j t ω * B₀ k t ω)
      (nullFiltration ℱ₀ P₀) (nullMeasure P₀))
    (hW : IsCylindricalPreBrownian (nullFiltration ℱ₀ P₀) W (nullMeasure P₀))
    (hW_cont : ∀ k, ∀ᵐ ω ∂(nullMeasure P₀), Continuous (fun t ↦ W k t ω)) :
    ∃ B : κ → ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ,
      IsCylindricalPreBrownian (nullFiltration ℱ₀ P₀) B (nullMeasure P₀) ∧
      (∀ k ω, Continuous (fun t ↦ B k t ω)) ∧
      (∀ k ω, B k 0 ω = 0) ∧
      (∀ k, ∀ᵐ ω ∂(nullMeasure P₀), ∀ t ≤ T, B k t ω = B₀ k t ω) := by
  classical
  let ℱ := nullFiltration ℱ₀ P₀
  let P := nullMeasure P₀
  let Δ : κ → ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ := fun k t ω ↦ W k t ω - W k (min t T) ω
  let Braw : κ → ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ := fun k t ω ↦ B₀ k t ω + Δ k t ω
  have hW_mart (k : κ) : Martingale (W k) ℱ P :=
    (hW.isFilteredPreBrownianReal k).martingale
  have hW_L2 (k : κ) (t : ℝ≥0) : MemLp (W k t) 2 P :=
    (hW.isFilteredPreBrownianReal k).toIsPreBrownianReal.memLp_eval t (by norm_num)
  have hΔ_mart (k : κ) : Martingale (Δ k) ℱ P :=
    (hW_mart k).sub (martingale_frozen_of_martingale (hW_mart k) T)
  have hΔ_L2 (k : κ) (t : ℝ≥0) : MemLp (Δ k t) 2 P :=
    (hW_L2 k t).sub (hW_L2 k (min t T))
  have hBraw_mart (k : κ) : Martingale (Braw k) ℱ P :=
    (hB₀ k).1.add (hΔ_mart k)
  have hBraw_L2 (k : κ) (t : ℝ≥0) : MemLp (Braw k t) 2 P :=
    ((hB₀ k).2.2.2.1 t).add (hΔ_L2 k t)
  have hBraw_cont (k : κ) : ∀ᵐ ω ∂P, Continuous (fun t ↦ Braw k t ω) := by
    filter_upwards [(hB₀ k).2.2.1, hW_cont k] with ω h1 h2
    exact h1.add (h2.sub (h2.comp (continuous_id.min continuous_const)))
  have hBraw_0 (k : κ) : Braw k 0 =ᵐ[P] 0 := .of_forall fun ω ↦ by
    simp [Braw, Δ, (hB₀ k).2.1 ω]
  have hcross (j k : κ) : Martingale (fun t ω ↦ B₀ j t ω * Δ k t ω) ℱ P := by
    refine ⟨fun t ↦ ((hB₀ j).1.stronglyAdapted t).mul ((hΔ_mart k).stronglyAdapted t),
      fun s t hst ↦ ?_⟩
    change P[fun ω ↦ B₀ j t ω * Δ k t ω | ℱ s] =ᵐ[P] fun ω ↦ B₀ j s ω * Δ k s ω
    by_cases htT : t ≤ T
    · have hsT : s ≤ T := hst.trans htT
      have h0t : (fun ω ↦ B₀ j t ω * Δ k t ω) = 0 := by
        ext ω; simp [Δ, min_eq_left htT]
      have h0s : (fun ω ↦ B₀ j s ω * Δ k s ω) = 0 := by
        ext ω; simp [Δ, min_eq_left hsT]
      rw [h0t, h0s]; exact condExp_zero.eventuallyEq
    · have hTt : T ≤ t := le_of_not_ge htT
      by_cases hsT : s ≤ T
      · have h0s : (fun ω ↦ B₀ j s ω * Δ k s ω) = 0 := by
          ext ω; simp [Δ, min_eq_left hsT]
        rw [h0s]
        have htower := (condExp_condExp_of_le (ℱ.mono hsT) (ℱ.le T) (μ := P)
          (f := fun ω ↦ B₀ j t ω * Δ k t ω)).symm
        have hfroz : (fun ω ↦ B₀ j t ω * Δ k t ω) = fun ω ↦ B₀ j T ω * Δ k t ω := by
          ext ω; rw [congrFun ((hB₀ j).2.2.2.2.1 t) ω, min_eq_right hTt]
        have hinner : P[fun ω ↦ B₀ j T ω * Δ k t ω | ℱ T] =ᵐ[P] 0 := by
          have hint_prod : Integrable (fun ω ↦ B₀ j T ω * Δ k t ω) P :=
            ((hB₀ j).2.2.2.1 T).integrable_mul (hΔ_L2 k t)
          have hpull := condExp_mul_of_stronglyMeasurable_left ((hB₀ j).1.stronglyAdapted T)
            hint_prod ((hΔ_mart k).integrable t)
          have hΔ0 : P[Δ k t | ℱ T] =ᵐ[P] 0 := by
            have h := (hΔ_mart k).condExp_ae_eq hTt
            filter_upwards [h] with ω hω
            simpa only [Δ, min_self, sub_self, Pi.zero_apply] using hω
          filter_upwards [hpull, hΔ0] with ω e1 e2
          change P[B₀ j T * Δ k t | ℱ T] ω = 0
          rw [e1, Pi.mul_apply, e2, Pi.zero_apply, mul_zero]
        exact htower.trans ((condExp_congr_ae (hfroz ▸ hinner)).trans condExp_zero.eventuallyEq)
      · have hTs : T ≤ s := le_of_not_ge hsT
        have hfroz_t : (fun ω ↦ B₀ j t ω * Δ k t ω) = fun ω ↦ B₀ j s ω * Δ k t ω := by
          ext ω
          rw [congrFun ((hB₀ j).2.2.2.2.1 t) ω, congrFun ((hB₀ j).2.2.2.2.1 s) ω,
            min_eq_right hTt, min_eq_right hTs]
        rw [hfroz_t]
        have hint_prod : Integrable (fun ω ↦ B₀ j s ω * Δ k t ω) P :=
          ((hB₀ j).2.2.2.1 s).integrable_mul (hΔ_L2 k t)
        have hpull := condExp_mul_of_stronglyMeasurable_left ((hB₀ j).1.stronglyAdapted s)
          hint_prod ((hΔ_mart k).integrable t)
        filter_upwards [hpull, (hΔ_mart k).condExp_ae_eq hst] with ω e1 e2
        change P[B₀ j s * Δ k t | ℱ s] ω = B₀ j s ω * Δ k s ω
        rw [e1, Pi.mul_apply, e2]
  have hΔΔ (j k : κ) : Martingale
      (fun t ω ↦ Δ j t ω * Δ k t ω - if j = k then (t : ℝ) - ((min t T : ℝ≥0) : ℝ) else 0)
      ℱ P := by
    refine ⟨fun t ↦ (((hΔ_mart j).stronglyAdapted t).mul ((hΔ_mart k).stronglyAdapted t)).sub
        stronglyMeasurable_const, fun s t hst ↦ ?_⟩
    change P[fun ω ↦ Δ j t ω * Δ k t ω -
        if j = k then (t : ℝ) - ((min t T : ℝ≥0) : ℝ) else 0 | ℱ s]
      =ᵐ[P] fun ω ↦ Δ j s ω * Δ k s ω - if j = k then (s : ℝ) - ((min s T : ℝ≥0) : ℝ) else 0
    by_cases htT : t ≤ T
    · have hsT : s ≤ T := hst.trans htT
      have h0t : (fun ω ↦ Δ j t ω * Δ k t ω -
          if j = k then (t : ℝ) - ((min t T : ℝ≥0) : ℝ) else 0) = 0 := by
        ext ω; simp [Δ, min_eq_left htT]
      have h0s : (fun ω ↦ Δ j s ω * Δ k s ω -
          if j = k then (s : ℝ) - ((min s T : ℝ≥0) : ℝ) else 0) = 0 := by
        ext ω; simp [Δ, min_eq_left hsT]
      rw [h0t, h0s]; exact condExp_zero.eventuallyEq
    · have hTt : T ≤ t := le_of_not_ge htT
      by_cases hsT : s ≤ T
      · have h0s : (fun ω ↦ Δ j s ω * Δ k s ω -
            if j = k then (s : ℝ) - ((min s T : ℝ≥0) : ℝ) else 0) = 0 := by
          ext ω; simp [Δ, min_eq_left hsT]
        rw [h0s]
        have htower := (condExp_condExp_of_le (ℱ.mono hsT) (ℱ.le T) (μ := P)
          (f := fun ω ↦ Δ j t ω * Δ k t ω -
            if j = k then (t : ℝ) - ((min t T : ℝ≥0) : ℝ) else 0)).symm
        have hinner : P[fun ω ↦ Δ j t ω * Δ k t ω -
            if j = k then (t : ℝ) - ((min t T : ℝ≥0) : ℝ) else 0 | ℱ T] =ᵐ[P] 0 := by
          have heq : (fun ω ↦ Δ j t ω * Δ k t ω) =
              fun ω ↦ (W j t ω - W j T ω) * (W k t ω - W k T ω) := by
            ext ω; simp [Δ, min_eq_right hTt]
          have hint : Integrable (fun ω ↦ Δ j t ω * Δ k t ω) P :=
            (hΔ_L2 j t).integrable_mul (hΔ_L2 k t)
          have hsub := condExp_sub hint
            (integrable_const (if j = k then (t : ℝ) - ((min t T : ℝ≥0) : ℝ) else 0)) (ℱ T)
          have hcond := condExp_sub_mul_sub_of_cylindrical (j := j) (k := k) hW hTt
          rw [← heq] at hcond
          filter_upwards [hsub, hcond] with ω e1 e2
          change P[(fun ω ↦ Δ j t ω * Δ k t ω) -
              fun _ ↦ if j = k then (t : ℝ) - ((min t T : ℝ≥0) : ℝ) else 0 | ℱ T] ω = 0
          rw [e1, Pi.sub_apply]
          change (nullMeasure P₀)[fun ω ↦ Δ j t ω * Δ k t ω | nullFiltration ℱ₀ P₀ T] ω -
              P[fun _ ↦ if j = k then (t : ℝ) - ((min t T : ℝ≥0) : ℝ) else 0 | ℱ T] ω = 0
          rw [e2, condExp_const (ℱ.le T), min_eq_right hTt, sub_self]
        exact htower.trans ((condExp_congr_ae hinner).trans condExp_zero.eventuallyEq)
      · have hTs : T ≤ s := le_of_not_ge hsT
        let f1 : NullMeasurableSpace Ω₀ P₀ → ℝ := fun ω ↦ Δ j s ω * Δ k s ω
        let f2 : NullMeasurableSpace Ω₀ P₀ → ℝ := fun ω ↦ Δ j s ω * (W k t ω - W k s ω)
        let f3 : NullMeasurableSpace Ω₀ P₀ → ℝ := fun ω ↦ (W j t ω - W j s ω) * Δ k s ω
        let f4 : NullMeasurableSpace Ω₀ P₀ → ℝ :=
          fun ω ↦ (W j t ω - W j s ω) * (W k t ω - W k s ω)
        have hsplit : (fun ω ↦ Δ j t ω * Δ k t ω) = ((f1 + f2) + f3) + f4 := by
          ext ω; simp only [Pi.add_apply, f1, f2, f3, f4, Δ, min_eq_right hTt, min_eq_right hTs]
          ring
        have hi1 : Integrable f1 P := (hΔ_L2 j s).integrable_mul (hΔ_L2 k s)
        have hi2 : Integrable f2 P := (hΔ_L2 j s).integrable_mul ((hW_L2 k t).sub (hW_L2 k s))
        have hi3 : Integrable f3 P := ((hW_L2 j t).sub (hW_L2 j s)).integrable_mul (hΔ_L2 k s)
        have hi4 : Integrable f4 P :=
          ((hW_L2 j t).sub (hW_L2 j s)).integrable_mul ((hW_L2 k t).sub (hW_L2 k s))
        have hinc_k : P[W k t - W k s | ℱ s] =ᵐ[P] 0 := by
          have h1 := condExp_sub ((hW_mart k).integrable t) ((hW_mart k).integrable s) (ℱ s)
          filter_upwards [h1, (hW_mart k).condExp_ae_eq hst,
            (condExp_of_stronglyMeasurable (ℱ.le s) (hW.stronglyAdapted k s)
              ((hW_mart k).integrable s)).eventuallyEq] with ω e1 e2 e3
          rw [e1, Pi.sub_apply, e2, e3, sub_self]; rfl
        have hinc_j : P[W j t - W j s | ℱ s] =ᵐ[P] 0 := by
          have h1 := condExp_sub ((hW_mart j).integrable t) ((hW_mart j).integrable s) (ℱ s)
          filter_upwards [h1, (hW_mart j).condExp_ae_eq hst,
            (condExp_of_stronglyMeasurable (ℱ.le s) (hW.stronglyAdapted j s)
              ((hW_mart j).integrable s)).eventuallyEq] with ω e1 e2 e3
          rw [e1, Pi.sub_apply, e2, e3, sub_self]; rfl
        have hc1 : P[f1 | ℱ s] =ᵐ[P] f1 :=
          (condExp_of_stronglyMeasurable (ℱ.le s)
            (((hΔ_mart j).stronglyAdapted s).mul ((hΔ_mart k).stronglyAdapted s)) hi1).eventuallyEq
        have hc2 : P[f2 | ℱ s] =ᵐ[P] 0 := by
          have hpull := condExp_mul_of_stronglyMeasurable_left ((hΔ_mart j).stronglyAdapted s) hi2
            (((hW_mart k).integrable t).sub ((hW_mart k).integrable s))
          filter_upwards [hpull, hinc_k] with ω e1 e2
          change P[Δ j s * fun ω ↦ W k t ω - W k s ω | ℱ s] ω = 0
          rw [e1, Pi.mul_apply]
          change Δ j s ω * P[W k t - W k s | ℱ s] ω = 0
          rw [e2, Pi.zero_apply, mul_zero]
        have hc3 : P[f3 | ℱ s] =ᵐ[P] 0 := by
          have hpull := condExp_mul_of_stronglyMeasurable_right ((hΔ_mart k).stronglyAdapted s) hi3
            (((hW_mart j).integrable t).sub ((hW_mart j).integrable s))
          filter_upwards [hpull, hinc_j] with ω e1 e2
          change P[(fun ω ↦ W j t ω - W j s ω) * Δ k s | ℱ s] ω = 0
          rw [e1, Pi.mul_apply]
          change P[W j t - W j s | ℱ s] ω * Δ k s ω = 0
          rw [e2, Pi.zero_apply, zero_mul]
        have hc4 : P[f4 | ℱ s] =ᵐ[P] fun _ ↦ if j = k then (t : ℝ) - (s : ℝ) else 0 :=
          condExp_sub_mul_sub_of_cylindrical hW hst
        have hsub := condExp_sub ((hΔ_L2 j t).integrable_mul (hΔ_L2 k t))
          (integrable_const (if j = k then (t : ℝ) - ((min t T : ℝ≥0) : ℝ) else 0)) (ℱ s)
        have hadd1 := condExp_add ((hi1.add hi2).add hi3) hi4 (ℱ s)
        have hadd2 := condExp_add (hi1.add hi2) hi3 (ℱ s)
        have hadd3 := condExp_add hi1 hi2 (ℱ s)
        filter_upwards [hsub, (hsplit ▸ hadd1), hadd2, hadd3, hc1, hc2, hc3, hc4] with
          ω e0 e1 e2 e3 a1 a2 a3 a4
        simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at e0 e1 e2 e3 a1 a2 a3 a4 ⊢
        change P[Δ j t * Δ k t -
            fun _ ↦ if j = k then (t : ℝ) - ((min t T : ℝ≥0) : ℝ) else 0 | ℱ s] ω = _
        rw [e0]
        change P[fun ω ↦ Δ j t ω * Δ k t ω | ℱ s] ω -
            P[fun _ ↦ if j = k then (t : ℝ) - ((min t T : ℝ≥0) : ℝ) else 0 | ℱ s] ω = _
        rw [e1, e2, e3, a1, a2, a3, a4, condExp_const (ℱ.le s),
          min_eq_right hTt, min_eq_right hTs]
        dsimp only [f1]
        by_cases hjk : j = k <;> simp [hjk]; ring
  have hBraw_cov (j k : κ) : Martingale
      (fun t ω ↦ Braw j t ω * Braw k t ω - if j = k then (t : ℝ) else 0) ℱ P := by
    have hbase : Martingale
        (fun t ω ↦ B₀ j t ω * B₀ k t ω - if j = k then ((min t T : ℝ≥0) : ℝ) else 0) ℱ P := by
      by_cases hjk : j = k
      · subst hjk
        have heq : (fun t ω ↦ B₀ j t ω * B₀ j t ω - if j = j then ((min t T : ℝ≥0) : ℝ) else 0) =
            fun t ω ↦ B₀ j t ω ^ 2 -
              ∫ r in Set.Ioc 0 t, (if r ≤ T then (1 : ℝ) else 0) ∂nnvolume := by
          ext t ω; rw [integral_Ioc_indicator_Iic]; simp [sq]
        rw [heq]; exact (hB₀ j).2.2.2.2.2.2.2.2.2
      · simpa only [hjk, ↓reduceIte, sub_zero] using horth j k hjk
    have hcross' : Martingale (fun t ω ↦ Δ j t ω * B₀ k t ω) ℱ P := by
      have heq : (fun t ω ↦ Δ j t ω * B₀ k t ω) = fun t ω ↦ B₀ k t ω * Δ j t ω := by
        ext t ω; ring
      rw [heq]; exact hcross k j
    have hsum := ((hbase.add (hcross j k)).add hcross').add (hΔΔ j k)
    have heq : (fun t ω ↦ Braw j t ω * Braw k t ω - if j = k then (t : ℝ) else 0) =
        fun t ω ↦
          (((B₀ j t ω * B₀ k t ω - if j = k then ((min t T : ℝ≥0) : ℝ) else 0) +
            B₀ j t ω * Δ k t ω) + Δ j t ω * B₀ k t ω) +
          (Δ j t ω * Δ k t ω - if j = k then (t : ℝ) - ((min t T : ℝ≥0) : ℝ) else 0) := by
      ext t ω; dsimp only [Braw]; by_cases hjk : j = k <;> simp [hjk] <;> ring
    rw [heq]; exact hsum
  have hclean (k : κ) := cleanContinuousZeroProcess
    (ℱ₀ := ℱ₀) (P₀ := P₀) (X := Braw k)
    (fun t ↦ ⟨Braw k t, (hBraw_mart k).stronglyAdapted t, EventuallyEq.rfl⟩)
    (hBraw_cont k) (hBraw_0 k)
  choose B hB_cont hB_zero hB_sa _ hB_indist using hclean
  have hB_ae (k : κ) (t : ℝ≥0) : B k t =ᵐ[P] Braw k t :=
    (hB_indist k).mono fun ω hω ↦ hω t
  have hB_mart (k : κ) : Martingale (B k) ℱ P :=
    (hBraw_mart k).congr (hB_sa k) fun t ↦ (hB_ae k t).symm
  have hB_L2 (k : κ) (t : ℝ≥0) : MemLp (B k t) 2 P :=
    (hBraw_L2 k t).ae_eq (hB_ae k t).symm
  have hB_cov (j k : κ) : Martingale
      (fun t ω ↦ B j t ω * B k t ω - if j = k then (t : ℝ) else 0) ℱ P := by
    refine (hBraw_cov j k).congr
      (fun t ↦ ((hB_sa j t).mul (hB_sa k t)).sub stronglyMeasurable_const) fun t ↦ ?_
    filter_upwards [hB_ae j t, hB_ae k t] with ω h1 h2
    rw [h1, h2]
  refine ⟨B, isCylindricalPreBrownian_of_martingale_covariation hB_mart
      (fun k ↦ .of_forall (hB_cont k)) (fun k ↦ .of_forall (hB_zero k)) hB_L2 hB_cov,
    hB_cont, hB_zero, fun k ↦ (hB_indist k).mono fun ω hω t ht ↦ ?_⟩
  rw [hω t]; simp [Braw, Δ, min_eq_left ht]

/-- Freezes a cylindrical filtered pre-Brownian family `β` at horizon `T` into clean everywhere-
continuous `HasBracketDensity` martingales with orthogonal distinct modes. -/
theorem exists_frozenCylindricalBrownian
    {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {T : ℝ≥0}
    {β : κ → ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ}
    (hβ : IsCylindricalPreBrownian (nullFiltration ℱ₀ P₀) β (nullMeasure P₀))
    (hβ_cont : ∀ k, ∀ᵐ ω ∂(nullMeasure P₀), Continuous (fun t ↦ β k t ω)) :
    ∃ βf : κ → ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ,
      (∀ k, HasBracketDensity (nullFiltration ℱ₀ P₀) (nullMeasure P₀) T (βf k)
        (fun s _ ↦ if s ≤ T then 1 else 0)) ∧
      (∀ k ω, Continuous (fun t ↦ βf k t ω)) ∧
      (∀ k t, βf k t =ᵐ[nullMeasure P₀] β k (min t T)) ∧
      (∀ j k, j ≠ k → Martingale (fun t ω ↦ βf j t ω * βf k t ω)
        (nullFiltration ℱ₀ P₀) (nullMeasure P₀)) := by
  let ℱ := nullFiltration ℱ₀ P₀
  let P := nullMeasure P₀
  let q1 : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ := fun s _ ↦ if s ≤ T then 1 else 0
  have hq1_sp : IsStronglyPredictable ℱ q1 :=
    isStronglyPredictable_indicator_Iic T
  have hq1_nn : ∀ s ω, 0 ≤ q1 s ω := fun s _ ↦ by dsimp only [q1]; split_ifs <;> norm_num
  have hq1_0 : ∀ s ω, T < s → q1 s ω = 0 := fun s _ hs ↦ by simp [q1, not_le.mpr hs]
  have hq1_int : Integrable (Function.uncurry q1) ((timeMeasure T).prod P) := by
    have hsm : StronglyMeasurable (Function.uncurry q1) :=
      hq1_sp.mono ℱ.predictable_le_prod
    refine Integrable.of_bound hsm.aestronglyMeasurable 1 (.of_forall fun ⟨s, _⟩ ↦ ?_)
    dsimp only [Function.uncurry_apply_pair, q1]; split_ifs <;> norm_num
  have hstep (k : κ) := by
    let X : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ := fun t ω ↦ β k (min t T) ω
    have hβk := hβ.isFilteredPreBrownianReal k
    have hX_mart : Martingale X ℱ P :=
      martingale_frozen_of_martingale hβk.martingale T
    have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) :=
      (hβ_cont k).mono fun ω hω ↦ hω.comp (continuous_id.min continuous_const)
    have hX_zero : X 0 =ᵐ[P] 0 := by
      have h0 : X 0 = β k 0 := by ext ω; simp [X]
      rw [h0]; exact hβk.toIsPreBrownianReal.eval_zero_ae_eq_zero
    have hX_mem (t : ℝ≥0) : MemLp (X t) 2 P :=
      hβk.toIsPreBrownianReal.memLp_eval (min t T) (by norm_num)
    have hX_froz (t : ℝ≥0) : X t =ᵐ[P] X (min t T) := .of_forall fun ω ↦ by simp [X]
    have hX_sq : Martingale
        (fun t ω ↦ X t ω ^ 2 - ∫ r in Set.Ioc 0 t, q1 r ω ∂nnvolume) ℱ P := by
      have heq : (fun t ω ↦ X t ω ^ 2 - ∫ r in Set.Ioc 0 t, q1 r ω ∂nnvolume) =
          fun t ω ↦ β k (min t T) ω ^ 2 - ((min t T : ℝ≥0) : ℝ) := by
        ext t ω; rw [integral_Ioc_indicator_Iic]
      rw [heq]
      exact martingale_frozen_of_martingale hβk.martingale_sq_sub T
    exact cleanBracketMartingale hX_mart hX_cont hX_zero hX_mem hX_froz
      hq1_sp hq1_nn hq1_0 hq1_int hX_sq
  choose βf hβf_bd hβf_cont _ hβf_ae using hstep
  refine ⟨βf, hβf_bd, hβf_cont, hβf_ae, fun j k hjk ↦ ?_⟩
  have hraw : Martingale (fun t ω ↦ β j (min t T) ω * β k (min t T) ω) ℱ P :=
    martingale_frozen_of_martingale (martingale_mul_of_cylindrical_ne hβ hjk) T
  refine hraw.congr (fun t ↦ ((hβf_bd j).1.stronglyAdapted t).mul ((hβf_bd k).1.stronglyAdapted t))
    fun t ↦ ?_
  filter_upwards [hβf_ae j t, hβf_ae k t] with ω h1 h2
  rw [h1, h2]

/-- **Constructive Cylindrical Wiener Integral from Predictable Coefficients**: given a pathwise
a.s. continuous cylindrical filtered pre-Brownian family `β` on a null-augmented probability space
and strongly predictable `ℓ²`-integrable coefficients `Φ` vanishing after `T`, there exists a clean
everywhere-continuous process `I` satisfying `IsCylindricalWienerIntegral`, `HasBracketDensity`
with density `∑' k, (Φ s ω k)^2`, and the universal cross-variation density law against any $L^2$
martingale `K`. -/
theorem exists_isCylindricalWienerIntegral_of_predictable
    {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {T : ℝ≥0}
    {β : ℕ → ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ}
    (hβ : IsCylindricalPreBrownian (nullFiltration ℱ₀ P₀) β (nullMeasure P₀))
    (hβ_cont : ∀ k, ∀ᵐ ω ∂(nullMeasure P₀), Continuous (fun t ↦ β k t ω))
    {Φ : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℕ → ℝ}
    (hΦ_sp : ∀ k, IsStronglyPredictable (nullFiltration ℱ₀ P₀) (fun s ω ↦ Φ s ω k))
    (hΦ_0 : ∀ k s ω, T < s → Φ s ω k = 0)
    (hΦ_int : ∀ k, Integrable (fun p : ℝ≥0 × NullMeasurableSpace Ω₀ P₀ ↦ Φ p.1 p.2 k ^ 2)
      ((timeMeasure T).prod (nullMeasure P₀)))
    (hΦ_sum : Summable fun k ↦
      ∫ p : ℝ≥0 × NullMeasurableSpace Ω₀ P₀, Φ p.1 p.2 k ^ 2
        ∂((timeMeasure T).prod (nullMeasure P₀))) :
    ∃ I : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ,
      IsCylindricalWienerIntegral (nullFiltration ℱ₀ P₀) (nullMeasure P₀) T β Φ I ∧
      HasBracketDensity (nullFiltration ℱ₀ P₀) (nullMeasure P₀) T I
        (fun s ω ↦ ∑' k : ℕ, Φ s ω k ^ 2) ∧
      (∀ ω, Continuous (fun t ↦ I t ω)) ∧
      ∀ (K : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ)
        (c : ℕ → ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ)
        (q' : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ)
        (c_tot : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ),
        Martingale K (nullFiltration ℱ₀ P₀) (nullMeasure P₀) →
        (∀ t : ℝ≥0, MemLp (K t) 2 (nullMeasure P₀)) →
        (∀ k, HasCovariationDensity (nullFiltration ℱ₀ P₀) (nullMeasure P₀) T
          (fun t ω ↦ β k (min t T) ω) K (c k)) →
        (∀ s ω, 0 ≤ q' s ω) →
        Integrable (Function.uncurry q') ((timeMeasure T).prod (nullMeasure P₀)) →
        (∀ k s ω, c k s ω ^ 2 ≤ (if s ≤ T then 1 else 0) * q' s ω) →
        Summable (fun k ↦ ∫ p : ℝ≥0 × NullMeasurableSpace Ω₀ P₀,
          |Φ p.1 p.2 k * c k p.1 p.2| ∂((timeMeasure T).prod (nullMeasure P₀))) →
        IsStronglyPredictable (nullFiltration ℱ₀ P₀) c_tot →
        (∀ s ω, T < s → c_tot s ω = 0) →
        (∀ᵐ p ∂((timeMeasure T).prod (nullMeasure P₀)),
          HasSum (fun k ↦ Φ p.1 p.2 k * c k p.1 p.2) (c_tot p.1 p.2)) →
        HasCovariationDensity (nullFiltration ℱ₀ P₀) (nullMeasure P₀) T I K c_tot := by
  let ℱ := nullFiltration ℱ₀ P₀
  let P := nullMeasure P₀
  let q1 : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ := fun s _ ↦ if s ≤ T then 1 else 0
  obtain ⟨βf, hβf_bd, _, hβf_ae, hβf_orth⟩ := exists_frozenCylindricalBrownian hβ hβ_cont
  have hmode (k : ℕ) : ∃ X : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ,
      HasBracketDensity ℱ P T X (fun s ω ↦ Φ s ω k ^ 2) ∧
      ∀ (K c q' : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ),
        Martingale K ℱ P → (∀ t, MemLp (K t) 2 P) →
        HasCovariationDensity ℱ P T (βf k) K c →
        (∀ s ω, 0 ≤ q' s ω) →
        Integrable (Function.uncurry q') ((timeMeasure T).prod P) →
        (∀ s ω, c s ω ^ 2 ≤ q1 s ω * q' s ω) →
        HasCovariationDensity ℱ P T X K (fun s ω ↦ Φ s ω k * c s ω) := by
    have hmul_eq (s : ℝ≥0) (ω : NullMeasurableSpace Ω₀ P₀) :
        Φ s ω k ^ 2 * (if s ≤ T then (1 : ℝ) else 0) = Φ s ω k ^ 2 := by
      by_cases hs : s ≤ T
      · simp [hs]
      · rw [hΦ_0 k s ω (lt_of_not_ge hs)]; simp
    have hHq_int : Integrable
        (fun p : ℝ≥0 × NullMeasurableSpace Ω₀ P₀ ↦ Φ p.1 p.2 k ^ 2 * q1 p.1 p.2)
        ((timeMeasure T).prod P) := by
      simpa only [q1, hmul_eq] using hΦ_int k
    obtain ⟨I₀, hI₀_mart, _, hI₀_cont, hI₀_0, hI₀_mem, hI₀_froz, hI₀_sq, hI₀_cov⟩ :=
      exists_martingaleIntegral (hβf_bd k) (hΦ_sp k) (hΦ_0 k) hHq_int
    have hI₀_sq' : Martingale
        (fun t ω ↦ I₀ t ω ^ 2 - ∫ r in Set.Ioc 0 t, Φ r ω k ^ 2 ∂nnvolume) ℱ P := by
      simpa only [hmul_eq] using hI₀_sq
    have hΦsq_sp : IsStronglyPredictable ℱ (fun s ω ↦ Φ s ω k ^ 2) := by
      have h := (hΦ_sp k).mul (hΦ_sp k)
      have heq : (Function.uncurry fun s ω ↦ Φ s ω k ^ 2) =
          Function.uncurry (fun s ω ↦ Φ s ω k) * Function.uncurry (fun s ω ↦ Φ s ω k) := by
        ext ⟨s, ω⟩; simp [sq]
      change StronglyMeasurable[ℱ.predictable] (Function.uncurry fun s ω ↦ Φ s ω k ^ 2)
      rw [heq]; exact h
    obtain ⟨X, hX_bd, _, _, hX_ae⟩ := cleanBracketMartingale
      hI₀_mart hI₀_cont hI₀_0 hI₀_mem hI₀_froz hΦsq_sp
      (fun s ω ↦ sq_nonneg _)
      (fun s ω hs ↦ by rw [hΦ_0 k s ω hs, zero_pow two_ne_zero])
      (hΦ_int k) hI₀_sq'
    refine ⟨X, hX_bd, fun K c q' hK hK₂ hcov hq'_nn hq'_int hcs ↦ ?_⟩
    have hraw := hI₀_cov K c q' hK hK₂ hcov hq'_nn hq'_int hcs
    exact hraw.congr_ae hX_bd.1.stronglyAdapted hK.stronglyAdapted
      (fun t ↦ (hX_ae t).symm) (fun _ ↦ EventuallyEq.rfl)
      ((hΦ_sp k).mul hcov.1) (fun s ω hs ↦ by rw [hΦ_0 k s ω hs, zero_mul]) EventuallyEq.rfl
  choose X hX_bd hX_cov using hmode
  have hq1_int : Integrable (Function.uncurry q1) ((timeMeasure T).prod P) :=
    (hβf_bd 0).2.2.2.2.2.2.2.2.1
  have hX_βf (m k : ℕ) : HasCovariationDensity ℱ P T (X m) (βf k)
      (fun s ω ↦ if m = k then Φ s ω m else 0) := by
    by_cases hmk : m = k
    · subst hmk
      have hcov_self : HasCovariationDensity ℱ P T (βf m) (βf m) q1 :=
        ⟨(hβf_bd m).2.2.2.2.2.1, (hβf_bd m).2.2.2.2.2.2.2.1, hq1_int, by
          simpa only [sq] using (hβf_bd m).2.2.2.2.2.2.2.2.2⟩
      have h := hX_cov m (βf m) q1 q1 (hβf_bd m).1 (hβf_bd m).2.2.2.1 hcov_self
        (fun s _ ↦ by dsimp only [q1]; split_ifs <;> norm_num) hq1_int
        (fun s _ ↦ by dsimp only [q1]; split_ifs <;> norm_num)
      have heq : (fun s ω ↦ Φ s ω m * q1 s ω) = fun s ω ↦ if m = m then Φ s ω m else 0 := by
        ext s ω; by_cases hs : s ≤ T
        · simp [q1, hs]
        · simp [hΦ_0 m s ω (lt_of_not_ge hs)]
      rwa [heq] at h
    · have hcov0 : HasCovariationDensity ℱ P T (βf m) (βf k) 0 :=
        ⟨stronglyMeasurable_const, fun _ _ _ ↦ rfl, integrable_zero _ _ _, by
          simpa only [Pi.zero_apply, integral_zero, sub_zero] using hβf_orth m k hmk⟩
      have h := hX_cov m (βf k) 0 q1 (hβf_bd k).1 (hβf_bd k).2.2.2.1 hcov0
        (fun s _ ↦ by dsimp only [q1]; split_ifs <;> norm_num) hq1_int
        (fun s _ ↦ by dsimp only [Pi.zero_apply, q1]; split_ifs <;> norm_num)
      have heq : (fun s ω ↦ Φ s ω m * (0 : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ) s ω) =
          fun s ω ↦ if m = k then Φ s ω m else 0 := by
        ext s ω; simp [hmk]
      rwa [heq] at h
  have hX_orth (m k : ℕ) (hmk : m ≠ k) : Martingale (fun t ω ↦ X m t ω * X k t ω) ℱ P := by
    have hcov_swap : HasCovariationDensity ℱ P T (βf k) (X m) 0 := by
      have h0 := hX_βf m k
      have heq : (fun s ω ↦ if m = k then Φ s ω m else 0) =
          (0 : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ) := by
        ext s ω; simp [hmk]
      rw [heq] at h0
      refine ⟨h0.1, h0.2.1, h0.2.2.1, ?_⟩
      have hcomm : (fun t ω ↦ βf k t ω * X m t ω -
            ∫ r in Set.Ioc 0 t, (0 : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ) r ω ∂nnvolume) =
          fun t ω ↦ X m t ω * βf k t ω -
            ∫ r in Set.Ioc 0 t, (0 : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ) r ω ∂nnvolume := by
        ext t ω; ring
      rw [hcomm]; exact h0.2.2.2
    have hcov_km := hX_cov k (X m) 0 (fun s ω ↦ Φ s ω m ^ 2)
      (hX_bd m).1 (hX_bd m).2.2.2.1 hcov_swap
      (fun s ω ↦ sq_nonneg _) (hΦ_int m)
      (fun s ω ↦ by
        simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact mul_nonneg (by dsimp only [q1]; split_ifs <;> norm_num) (sq_nonneg _))
    have hcomm : (fun t ω ↦ X m t ω * X k t ω) =
        fun t ω ↦ X k t ω * X m t ω -
          ∫ r in Set.Ioc 0 t,
            Φ r ω k * (0 : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ) r ω ∂nnvolume := by
      ext t ω; simp [mul_comm]
    rw [hcomm]; exact hcov_km.2.2.2
  obtain ⟨S, hS_mart, _, hS_cont, hS_0, hS_mem, hS_froz, hqtot_sp, hqtot_int, hS_sq, hS_cov⟩ :=
    exists_orthogonalMartingaleSeries hX_bd hX_orth hΦ_sum
  obtain ⟨I, hI_bd, hI_cont, _, hI_ae⟩ := cleanBracketMartingale
    hS_mart hS_cont hS_0 hS_mem hS_froz hqtot_sp
    (fun s ω ↦ tsum_nonneg fun k ↦ sq_nonneg _)
    (fun s ω hs ↦ by simp [fun k ↦ hΦ_0 k s ω hs])
    hqtot_int hS_sq
  have hΦ_l1 (k : ℕ) : Integrable (fun p : ℝ≥0 × NullMeasurableSpace Ω₀ P₀ ↦ Φ p.1 p.2 k)
      ((timeMeasure T).prod P) := by
    have hsm : StronglyMeasurable (fun p : ℝ≥0 × NullMeasurableSpace Ω₀ P₀ ↦ Φ p.1 p.2 k) :=
      (hΦ_sp k).mono ℱ.predictable_le_prod
    have hdom : Integrable (fun p : ℝ≥0 × NullMeasurableSpace Ω₀ P₀ ↦ (1 + Φ p.1 p.2 k ^ 2) / 2)
        ((timeMeasure T).prod P) :=
      ((integrable_const (1 : ℝ)).add (hΦ_int k)).div_const 2
    refine hdom.mono' hsm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|Φ p.1 p.2 k| - 1), sq_abs (Φ p.1 p.2 k)]
  have hI_cov_βf (k : ℕ) : HasCovariationDensity ℱ P T I (βf k) (fun s ω ↦ Φ s ω k) := by
    have hsum_k : Summable (fun m ↦ ∫ p : ℝ≥0 × NullMeasurableSpace Ω₀ P₀,
        |(if m = k then Φ p.1 p.2 m else 0)| ∂((timeMeasure T).prod P)) := by
      refine summable_of_ne_finset_zero (s := {k}) fun m hm ↦ ?_
      have hne : m ≠ k := Finset.notMem_singleton.mp hm
      simp [hne]
    have hS_cov_k := hS_cov (βf k) (fun m s ω ↦ if m = k then Φ s ω m else 0)
      (fun s ω ↦ Φ s ω k) (hβf_bd k).1 (hβf_bd k).2.2.2.1 (fun m ↦ hX_βf m k)
      hsum_k (hΦ_sp k) (hΦ_0 k) (.of_forall fun p ↦ by
        have h := hasSum_ite_eq k (Φ p.1 p.2 k)
        refine h.congr_fun fun m ↦ ?_
        by_cases hmk : m = k <;> simp [hmk])
    exact hS_cov_k.congr_ae hI_bd.1.stronglyAdapted (hβf_bd k).1.stronglyAdapted
      (fun t ↦ (hI_ae t).symm) (fun _ ↦ EventuallyEq.rfl)
      (hΦ_sp k) (hΦ_0 k) EventuallyEq.rfl
  have hI_wiener : IsCylindricalWienerIntegral ℱ P T β Φ I := by
    have hton := integrable_tsum_nonneg_of_summable_integral hΦ_int
      (fun k p ↦ sq_nonneg (Φ p.1 p.2 k)) hΦ_sum
    refine ⟨funext hI_bd.2.1, .of_forall fun ω ↦ (hI_cont ω).continuousOn,
      fun t _ ↦ ⟨hI_bd.1.stronglyAdapted t, hI_bd.2.2.2.1 t⟩,
      fun s t hst _ ↦ hI_bd.1.condExp_ae_eq hst, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have hswap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hton.2.1
      have hae := Measure.ae_ae_of_ae_prod hswap
      exact hae.mono fun ω hω ↦ by rwa [timeMeasure_eq_nnvolume_restrict] at hω
    · filter_upwards [(hqtot_int.swap).prod_right_ae] with ω hω
      rw [timeMeasure_eq_nnvolume_restrict] at hω
      exact hω
    · intro k
      filter_upwards [((hΦ_l1 k).swap).prod_right_ae] with ω hω
      rw [timeMeasure_eq_nnvolume_restrict] at hω
      exact hω
    · intro t _
      exact integrable_Ioc_of_integrable_prod
        (fun s ω hs ↦ by simp [fun k ↦ hΦ_0 k s ω hs]) hqtot_int t
    · intro s t hst _
      exact hI_bd.2.2.2.2.2.2.2.2.2.condExp_ae_eq hst
    · intro k t _
      refine ⟨(hI_bd.2.2.2.1 t).integrable_mul
          ((hβ.isFilteredPreBrownianReal k).toIsPreBrownianReal.memLp_eval (p := 2) t
            (by norm_num)),
        integrable_Ioc_of_integrable_prod (hΦ_0 k) (hΦ_l1 k) t⟩
    · intro k s t hst htT
      have hsT : s ≤ T := hst.trans htT
      have hβt : βf k t =ᵐ[P] β k t := by
        simpa only [min_eq_left htT] using hβf_ae k t
      have hβs : βf k s =ᵐ[P] β k s := by
        simpa only [min_eq_left hsT] using hβf_ae k s
      have h1 : (fun ω ↦ I t ω * β k t ω - ∫ r in Set.Ioc 0 t, Φ r ω k ∂nnvolume) =ᵐ[P]
          fun ω ↦ I t ω * βf k t ω - ∫ r in Set.Ioc 0 t, Φ r ω k ∂nnvolume :=
        hβt.mono fun ω hω ↦ by dsimp only; rw [hω]
      have h2 : (fun ω ↦ I s ω * βf k s ω - ∫ r in Set.Ioc 0 s, Φ r ω k ∂nnvolume) =ᵐ[P]
          fun ω ↦ I s ω * β k s ω - ∫ r in Set.Ioc 0 s, Φ r ω k ∂nnvolume :=
        hβs.mono fun ω hω ↦ by dsimp only; rw [hω]
      exact (condExp_congr_ae h1).trans (((hI_cov_βf k).2.2.2.condExp_ae_eq hst).trans h2)
  refine ⟨I, hI_wiener, hI_bd, hI_cont, ?_⟩
  intro K c q' c_tot hK hK₂ hcov hq'_nn hq'_int hcs hcsum hctot_sp hctot_0 hctot_sum
  have hcov_f (k : ℕ) : HasCovariationDensity ℱ P T (βf k) K (c k) :=
    (hcov k).congr_ae (hβf_bd k).1.stronglyAdapted hK.stronglyAdapted
      (fun t ↦ (hβf_ae k t).symm) (fun _ ↦ EventuallyEq.rfl)
      (hcov k).1 (hcov k).2.1 EventuallyEq.rfl
  have hX_K (k : ℕ) :
      HasCovariationDensity ℱ P T (X k) K (fun s ω ↦ Φ s ω k * c k s ω) :=
    hX_cov k K (c k) q' hK hK₂ (hcov_f k) hq'_nn hq'_int (hcs k)
  have hS_K := hS_cov K (fun k s ω ↦ Φ s ω k * c k s ω) c_tot
    hK hK₂ hX_K hcsum hctot_sp hctot_0 hctot_sum
  exact hS_K.congr_ae hI_bd.1.stronglyAdapted hK.stronglyAdapted
    (fun t ↦ (hI_ae t).symm) (fun _ ↦ EventuallyEq.rfl) hctot_sp hctot_0 EventuallyEq.rfl

/-- Congruence of `IsCylindricalWienerIntegral` when two integrands agree
`(timeMeasure T × P)`-a.e. and the replacement integrand satisfies the pathwise summability and
integrability regularity clauses. -/
theorem IsCylindricalWienerIntegral.congr_ae_integrand {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0}
    {β : ℕ → ℝ≥0 → Ω → ℝ} {Φ Φ' : ℝ≥0 → Ω → ℕ → ℝ} {I : ℝ≥0 → Ω → ℝ}
    (hI : IsCylindricalWienerIntegral ℱ P T β Φ I)
    (hae : ∀ k : ℕ, (fun p : ℝ≥0 × Ω ↦ Φ p.1 p.2 k) =ᵐ[(timeMeasure T).prod P]
      fun p : ℝ≥0 × Ω ↦ Φ' p.1 p.2 k)
    (hreg : (∀ᵐ ω ∂P, ∀ᵐ r ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)),
        Summable (fun k : ℕ ↦ (Φ' r ω k) ^ 2)) ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun r ↦ ∑' k : ℕ, (Φ' r ω k) ^ 2)
        (Set.Ioc (0 : ℝ≥0) T) nnvolume) ∧
      (∀ k : ℕ, ∀ᵐ ω ∂P, IntegrableOn (fun r ↦ Φ' r ω k) (Set.Ioc (0 : ℝ≥0) T) nnvolume)) :
    IsCylindricalWienerIntegral ℱ P T β Φ' I := by
  have hall :
      ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), ∀ k : ℕ, Φ p.1 p.2 k = Φ' p.1 p.2 k :=
    ae_all_iff.mpr hae
  have hswap :
      ∀ᵐ p : Ω × ℝ≥0 ∂(P.prod (timeMeasure T)), ∀ k : ℕ, Φ p.2 p.1 k = Φ' p.2 p.1 k :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hall
  have hωr : ∀ᵐ ω ∂P, ∀ᵐ r ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)),
      ∀ k : ℕ, Φ r ω k = Φ' r ω k := by
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with ω hω
    rwa [timeMeasure_eq_nnvolume_restrict] at hω
  have hbr (t : ℝ≥0) (ht : t ≤ T) :
      cylindricalBracket Φ t =ᵐ[P] cylindricalBracket Φ' t := by
    filter_upwards [hωr] with ω hω
    simp only [cylindricalBracket_apply]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp
      (ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right ht) hω)] with r hr hrt
    simp [hr hrt]
  have hmode (k : ℕ) (t : ℝ≥0) (ht : t ≤ T) :
      (fun ω ↦ ∫ r in Set.Ioc (0 : ℝ≥0) t, Φ r ω k ∂nnvolume) =ᵐ[P]
        fun ω ↦ ∫ r in Set.Ioc (0 : ℝ≥0) t, Φ' r ω k ∂nnvolume := by
    filter_upwards [hωr] with ω hω
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp
      (ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right ht) hω)] with r hr hrt
    exact hr hrt k
  refine ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hreg,
    ⟨fun t ht ↦ (hI.2.2.2.2.2.1.1 t ht).congr (hbr t ht), fun s t hst ht ↦ ?_⟩,
    ⟨fun k t ht ↦ ⟨(hI.2.2.2.2.2.2.1 k t ht).1,
        (hI.2.2.2.2.2.2.1 k t ht).2.congr (hmode k t ht)⟩,
      fun k s t hst ht ↦ ?_⟩⟩
  · have hs : s ≤ T := hst.trans ht
    have h1 : (fun ω ↦ I t ω ^ 2 - cylindricalBracket Φ' t ω) =ᵐ[P]
        fun ω ↦ I t ω ^ 2 - cylindricalBracket Φ t ω :=
      (hbr t ht).mono fun ω hω ↦ by dsimp only; rw [hω]
    have h2 : (fun ω ↦ I s ω ^ 2 - cylindricalBracket Φ s ω) =ᵐ[P]
        fun ω ↦ I s ω ^ 2 - cylindricalBracket Φ' s ω :=
      (hbr s hs).mono fun ω hω ↦ by dsimp only; rw [hω]
    exact (condExp_congr_ae h1).trans ((hI.2.2.2.2.2.1.2 hst ht).trans h2)
  · have hs : s ≤ T := hst.trans ht
    have h1 :
        (fun ω ↦ I t ω * β k t ω - ∫ r in Set.Ioc (0 : ℝ≥0) t, Φ' r ω k ∂nnvolume) =ᵐ[P]
          fun ω ↦ I t ω * β k t ω - ∫ r in Set.Ioc (0 : ℝ≥0) t, Φ r ω k ∂nnvolume :=
      (hmode k t ht).mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω]
    have h2 :
        (fun ω ↦ I s ω * β k s ω - ∫ r in Set.Ioc (0 : ℝ≥0) s, Φ r ω k ∂nnvolume) =ᵐ[P]
          fun ω ↦ I s ω * β k s ω - ∫ r in Set.Ioc (0 : ℝ≥0) s, Φ' r ω k ∂nnvolume :=
      (hmode k s hs).mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω]
    exact (condExp_congr_ae h1).trans ((hI.2.2.2.2.2.2.2 k hst ht).trans h2)

end CylindricalLevy

end ProbabilityTheory
