module

public import PaperLib.Probability.BranchingProcess.BranchingRandomWalk.Basic
public import PaperLib.Probability.LargeDeviations.CramerRate

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Moments.Tilted
import TauCeti.Data.EReal.Operations
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Tilted Random Walks, Many-to-One Formula, and Legendre Duality for Branching Random Walks

Builds on `PaperLib.Probability.BranchingProcess.BranchingRandomWalk.Basic`: exponentially tilted
step laws (`PaperLib.ProbabilityTheory.brwTiltedStepLaw`), pathwise and endpoint Many-to-One
formulas (`PaperLib.ProbabilityTheory.lintegral_brwPosSeq_manyToOne`,
`PaperLib.ProbabilityTheory.lintegral_brwCountMeasure_manyToOne`), additive martingale mean and
intensity convolution-power identity (`PaperLib.ProbabilityTheory.lintegral_exp_brwCountMeasure`,
`PaperLib.ProbabilityTheory.lintegral_brwCountMeasure_eq_convolutionPower`), exponential-moment
maximizer attainment (`PaperLib.ProbabilityTheory.exists_brwPos_eq_brwMax_of_lintegral_exp_lt_top`,
`PaperLib.ProbabilityTheory.brwCountMeasure_singleton_brwMax_lt_top`), one-sided Legendre transform
`PaperLib.ProbabilityTheory.brwLegendre` with Cramér bridge and Markov tail
(`PaperLib.ProbabilityTheory.brwLegendre_eq_cramerRatePos`,
`PaperLib.ProbabilityTheory.brwMeasure_brwMax_ge_le`), and dead/binary/subcritical witnesses
(`PaperLib.ProbabilityTheory.deadBRWLaw`, `PaperLib.ProbabilityTheory.binaryBRWLaw`,
`PaperLib.ProbabilityTheory.subcritBRWLaw`).

## Main declarations

- `PaperLib.ProbabilityTheory.brwTiltedStepLaw`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_brwTiltedStepLaw`,
  `PaperLib.ProbabilityTheory.lintegral_brwTiltedStepLaw`,
  `PaperLib.ProbabilityTheory.integral_brwTiltedStepLaw`.
- `PaperLib.ProbabilityTheory.lintegral_brwPosSeq_manyToOne`,
  `PaperLib.ProbabilityTheory.lintegral_brwCountMeasure_manyToOne`,
  `PaperLib.ProbabilityTheory.lintegral_exp_brwCountMeasure`,
  `PaperLib.ProbabilityTheory.lintegral_brwCountMeasure_eq_convolutionPower`,
  `PaperLib.ProbabilityTheory.lintegral_brwCountMeasure_apply_eq_convolutionPower`.
- `PaperLib.ProbabilityTheory.exists_brwPos_eq_brwMax_of_lintegral_exp_lt_top`,
  `PaperLib.ProbabilityTheory.brwCountMeasure_singleton_brwMax_lt_top`,
  `PaperLib.ProbabilityTheory.brwLegendre`,
  `PaperLib.ProbabilityTheory.brwLegendre_eq_cramerRatePos`,
  `PaperLib.ProbabilityTheory.brwMeasure_brwMax_ge_le`.
- `PaperLib.ProbabilityTheory.deadBRWLaw`, `PaperLib.ProbabilityTheory.binaryBRWLaw`,
  `PaperLib.ProbabilityTheory.subcritBRWLaw`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory Topology PaperLib.WithBot

namespace PaperLib.ProbabilityTheory

/-! ### 1. Exponentially tilted random-walk step law -/

section TiltedStepLaw

/-- Exponentially tilted random-walk step measure on $\mathbb{R}$ at parameter $\theta$:
$\Lambda_\mu^{\mathrm{Lap}}(\theta)^{-1} e^{\theta x}\,\mathrm{d}\Lambda_\mu(x)$. -/
def brwTiltedStepLaw (μ : Measure (ℕ → WithBot ℝ)) (θ : ℝ) : Measure ℝ :=
  (brwLaplace μ θ)⁻¹ • (brwIntensity μ).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (θ * x)))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.brwTiltedStepLaw`. -/
theorem brwTiltedStepLaw_def (μ : Measure (ℕ → WithBot ℝ)) (θ : ℝ) :
    brwTiltedStepLaw μ θ = (brwLaplace μ θ)⁻¹ •
      (brwIntensity μ).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (θ * x))) := by rfl

/-- When $0 < \Lambda_\mu^{\mathrm{Lap}}(\theta) < \infty$, `brwTiltedStepLaw μ θ` is a
probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_brwTiltedStepLaw {μ : Measure (ℕ → WithBot ℝ)} {θ : ℝ}
    (h0 : brwLaplace μ θ ≠ 0) (htop : brwLaplace μ θ ≠ ⊤) :
    IsProbabilityMeasure (brwTiltedStepLaw μ θ) where
  measure_univ := by
    rw [brwTiltedStepLaw_def, smul_apply, smul_eq_mul,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← brwLaplace_def]
    exact ENNReal.inv_mul_cancel h0 htop

/-- Lebesgue integration against `PaperLib.ProbabilityTheory.brwTiltedStepLaw`. -/
theorem lintegral_brwTiltedStepLaw (μ : Measure (ℕ → WithBot ℝ)) (θ : ℝ) {h : ℝ → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ x, h x ∂(brwTiltedStepLaw μ θ) =
      (brwLaplace μ θ)⁻¹ * ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) * h x ∂(brwIntensity μ) := by
  rw [brwTiltedStepLaw_def, lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ ((measurable_const_mul θ).exp.ennreal_ofReal) hh]; rfl

/-- Bochner integration against `PaperLib.ProbabilityTheory.brwTiltedStepLaw`. -/
theorem integral_brwTiltedStepLaw (μ : Measure (ℕ → WithBot ℝ)) (θ : ℝ) (h : ℝ → ℝ) :
    ∫ x, h x ∂(brwTiltedStepLaw μ θ) =
      (brwLaplace μ θ).toReal⁻¹ * ∫ x, Real.exp (θ * x) * h x ∂(brwIntensity μ) := by
  rw [brwTiltedStepLaw_def, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul ((measurable_const_mul θ).exp.ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

end TiltedStepLaw

/-! ### 2. Many-to-One formulas, martingale mean, and intensity convolution powers -/

section ManyToOne

private lemma measurable_rwPath_step {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hg : Measurable g)
    (x₀ : ℝ) : Measurable (fun y : Fin n → ℝ ↦ g (Fin.cons x₀ (fun j ↦ x₀ + y j))) :=
  hg.comp (measurable_pi_iff.mpr fun k ↦ by
    induction k using Fin.cases with
    | zero => simp
    | succ j =>
      have hadd : (fun y : Fin n → ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) x₀ (fun j ↦ x₀ + y j) j.succ) =
          (fun _ ↦ x₀) + fun y : Fin n → ℝ ↦ y j := by rfl
      rw [hadd]; exact measurable_const.add (measurable_pi_apply j))

private lemma measurable_rwPath_prod {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun p : ℝ × (Fin n → ℝ) ↦
      g (Fin.cons (α := fun _ ↦ ℝ) p.1 (fun j ↦ p.1 + ∑ r ∈ Finset.Iic j, p.2 r))) :=
  hg.comp (measurable_pi_iff.mpr fun k ↦ by
    induction k using Fin.cases with
    | zero => simpa using measurable_fst
    | succ j =>
      have hadd : (fun p : ℝ × (Fin n → ℝ) ↦
          Fin.cons (α := fun _ ↦ ℝ) p.1 (fun j ↦ p.1 + ∑ r ∈ Finset.Iic j, p.2 r) j.succ) =
          Prod.fst + fun p : ℝ × (Fin n → ℝ) ↦ ∑ r ∈ Finset.Iic j, p.2 r := by rfl
      rw [hadd]; exact measurable_fst.add ((Finset.measurable_sum (Finset.Iic j) fun r _ ↦
        measurable_pi_apply r).comp measurable_snd))

private lemma lintegral_root_shift_brwMeasure (μ : Measure (ℕ → WithBot ℝ)) [IsProbabilityMeasure μ]
    {G : ℝ × (List ℕ → ℕ → WithBot ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, ∑' i : ℕ, WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
        (fun x₀ ↦ G (x₀, brwShift [i] ω)) (ω [] i) ∂(brwMeasure μ) =
      ∫⁻ x₀, (∫⁻ ω', G (x₀, ω') ∂(brwMeasure μ)) ∂(brwIntensity μ) := by
  let H : ℝ → ℝ≥0∞ := fun x₀ ↦ ∫⁻ ω', G (x₀, ω') ∂(brwMeasure μ)
  have hH_meas : Measurable H := hG.lintegral_prod_right'
  let F : ℕ → (ℕ → WithBot ℝ) × (List ℕ → ℕ → WithBot ℝ) → ℝ≥0∞ := fun i p ↦
    WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0 (fun x₀ ↦ G (x₀, p.2)) (p.1 i)
  have hF_meas : ∀ i : ℕ, Measurable (F i) := fun i ↦ by
    have hZ : Measurable (fun p : (ℕ → WithBot ℝ) × (List ℕ → ℕ → WithBot ℝ) ↦ p.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    have hset : MeasurableSet {p : (ℕ → WithBot ℝ) × (List ℕ → ℕ → WithBot ℝ) | p.1 i = ⊥} := by
      change MeasurableSet ((fun p : (ℕ → WithBot ℝ) × (List ℕ → ℕ → WithBot ℝ) ↦ p.1 i) ⁻¹' {⊥})
      exact hZ WithBot.measurableSet_bot
    have hite : Measurable (fun p : (ℕ → WithBot ℝ) × (List ℕ → ℕ → WithBot ℝ) ↦
        if p.1 i = ⊥ then 0 else G (WithBot.unbotD 0 (p.1 i), p.2)) :=
      Measurable.ite hset measurable_const
        (hG.comp (((WithBot.measurable_recBotCoe measurable_id).comp hZ).prodMk measurable_snd))
    convert hite using 1; ext ⟨z, ω'⟩; cases h : z i using WithBot.recBotCoe <;> simp [F, h]
  have hm_Fi : ∀ i : ℕ, Measurable (fun ω : List ℕ → ℕ → WithBot ℝ ↦ F i (ω [], brwShift [i] ω)) :=
    fun i ↦ (hF_meas i).comp ((measurable_pi_apply []).prodMk (measurable_brwShift [i]))
  change (∫⁻ ω, ∑' i : ℕ, F i (ω [], brwShift [i] ω) ∂(brwMeasure μ)) = _
  rw [lintegral_tsum (fun i ↦ (hm_Fi i).aemeasurable)]
  have hterm : ∀ i : ℕ, ∫⁻ ω, F i (ω [], brwShift [i] ω) ∂(brwMeasure μ) =
      ∫⁻ z, WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0 H (z i) ∂μ := fun i ↦ by
    have hm_pair : Measurable (fun ω : List ℕ → ℕ → WithBot ℝ ↦ (ω [], brwShift [i] ω)) :=
      (measurable_pi_apply []).prodMk (measurable_brwShift [i])
    rw [← lintegral_map (hF_meas i) hm_pair, brwMeasure_map_root_shift_single μ i,
      lintegral_prod _ (hF_meas i).aemeasurable]
    exact lintegral_congr fun z ↦ by cases hz : z i using WithBot.recBotCoe <;> simp [F, H, hz]
  simp_rw [hterm]
  have hm_H : ∀ i : ℕ, Measurable (fun z : ℕ → WithBot ℝ ↦
      WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0 H (z i)) := fun i ↦
    (WithBot.measurable_recBotCoe hH_meas).comp (measurable_pi_apply i)
  rw [← lintegral_tsum (fun i ↦ (hm_H i).aemeasurable), lintegral_brwIntensity μ hH_meas]
  exact lintegral_congr fun z ↦ (lintegral_brwOffspringMeasure z H).symm

/-- **Pathwise Many-to-One formula**: for any $n \in \mathbb{N}$ and measurable
$g : (\mathrm{Fin}\;n \to \mathbb{R}) \to [0, \infty]$,
$\mathbb{E}\bigl[\sum_{|u|=n} g(V(u_1), \dots, V(u_n))\bigr] =
\Lambda_\mu^{\mathrm{Lap}}(\theta)^n\,\mathbb{E}\bigl[e^{-\theta S_n}\,g(S_1, \dots, S_n)\bigr]$
for the tilted walk $(S_k)_{k=1}^n$ with step law `brwTiltedStepLaw μ θ`. -/
theorem lintegral_brwPosSeq_manyToOne (μ : Measure (ℕ → WithBot ℝ)) [IsProbabilityMeasure μ]
    {θ : ℝ} (h0 : brwLaplace μ θ ≠ 0) (htop : brwLaplace μ θ ≠ ⊤) (n : ℕ)
    {g : (Fin n → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, ∑' u : Fin n → ℕ, (brwPosSeq ω u).elim 0 g ∂(brwMeasure μ) =
      (brwLaplace μ θ) ^ n *
        ∫⁻ ξ : Fin n → ℝ,
          ENNReal.ofReal (Real.exp (-(θ * ∑ j : Fin n, ξ j))) *
            g (fun k ↦ ∑ j ∈ Finset.Iic k, ξ j)
          ∂(Measure.pi fun _ : Fin n ↦ brwTiltedStepLaw μ θ) := by
  have : IsProbabilityMeasure (brwTiltedStepLaw μ θ) :=
    isProbabilityMeasure_brwTiltedStepLaw h0 htop
  induction n with
  | zero =>
    have htsum : ∀ ω : List ℕ → ℕ → WithBot ℝ,
        (∑' u : Fin 0 → ℕ, (brwPosSeq ω u).elim 0 g) = g Fin.elim0 := fun ω ↦ by
      rw [tsum_eq_single (Fin.elim0 : Fin 0 → ℕ)]
      · simp
      · intro u hu; exact (hu (Subsingleton.elim u Fin.elim0)).elim
    simp only [htsum, lintegral_const, measure_univ, mul_one, pow_zero, one_mul]
    rw [lintegral_unique]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, neg_zero, Real.exp_zero,
      ENNReal.ofReal_one, one_mul, measure_univ, mul_one]
    congr 1; ext k; exact k.elim0
  | succ n ih =>
    let e : ℕ × (Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun u ↦ (u 0, Fin.tail u),
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun u ↦ Fin.cons_self_tail u }
    let gShift : ℝ → (Fin n → ℝ) → ℝ≥0∞ := fun x₀ y ↦ g (Fin.cons x₀ (fun j ↦ x₀ + y j))
    let H : ℝ → ℝ≥0∞ := fun x₀ ↦
      ∫⁻ ω', ∑' v : Fin n → ℕ, (brwPosSeq ω' v).elim 0 (gShift x₀) ∂(brwMeasure μ)
    have hH_eq : H = fun x₀ : ℝ ↦ (brwLaplace μ θ) ^ n *
        ∫⁻ ξ : Fin n → ℝ, ENNReal.ofReal (Real.exp (-(θ * ∑ j : Fin n, ξ j))) *
          g (Fin.cons x₀ (fun j ↦ x₀ + ∑ r ∈ Finset.Iic j, ξ r))
          ∂(Measure.pi fun _ : Fin n ↦ brwTiltedStepLaw μ θ) :=
      funext fun x₀ ↦ ih (measurable_rwPath_step hg x₀)
    have hm_integrand : Measurable (fun p : ℝ × (Fin n → ℝ) ↦
        ENNReal.ofReal (Real.exp (-(θ * ∑ j : Fin n, p.2 j))) *
          g (Fin.cons p.1 (fun j ↦ p.1 + ∑ r ∈ Finset.Iic j, p.2 r))) :=
      ((measurable_const_mul θ).comp (Finset.measurable_sum _ fun j _ ↦
        (measurable_pi_apply j).comp measurable_snd)).neg.exp.ennreal_ofReal.mul
        (measurable_rwPath_prod hg)
    have hH_meas : Measurable H := by
      rw [hH_eq]; exact Measurable.const_mul (Measurable.lintegral_prod_right' hm_integrand) _
    let G : ℝ × (List ℕ → ℕ → WithBot ℝ) → ℝ≥0∞ := fun q ↦
      ∑' v : Fin n → ℕ, (brwPosSeq q.2 v).elim 0 (gShift q.1)
    have hG_meas : Measurable G := by
      refine Measurable.tsum fun v ↦ ?_
      have hY : Measurable (fun q : ℝ × (List ℕ → ℕ → WithBot ℝ) ↦ brwPosSeq q.2 v) :=
        (measurable_brwPosSeq v).comp measurable_snd
      let gY : ℝ × (List ℕ → ℕ → WithBot ℝ) → Fin n → ℝ := fun q ↦
        (brwPosSeq q.2 v).elim (fun _ : Fin n ↦ (0 : ℝ)) id
      have hcons : Measurable (fun p : ℝ × (Fin n → ℝ) ↦
          g (Fin.cons (α := fun _ ↦ ℝ) p.1 (fun j ↦ p.1 + p.2 j))) :=
        hg.comp (measurable_pi_iff.mpr fun k ↦ by
          induction k using Fin.cases with
          | zero => simpa using measurable_fst
          | succ j =>
            have hadd : (fun p : ℝ × (Fin n → ℝ) ↦
                Fin.cons (α := fun _ ↦ ℝ) p.1 (fun j ↦ p.1 + p.2 j) j.succ) =
                Prod.fst + fun p : ℝ × (Fin n → ℝ) ↦ p.2 j := by rfl
            rw [hadd]; exact measurable_fst.add ((measurable_pi_apply j).comp measurable_snd))
      have hset : MeasurableSet {q : ℝ × (List ℕ → ℕ → WithBot ℝ) | brwPosSeq q.2 v = none} :=
        hY Option.measurableSet_none
      have hite : Measurable (fun q : ℝ × (List ℕ → ℕ → WithBot ℝ) ↦
          if brwPosSeq q.2 v = none then 0 else g (Fin.cons q.1 (fun j ↦ q.1 + gY q j))) :=
        Measurable.ite hset measurable_const (hcons.comp (measurable_fst.prodMk
          ((Option.measurable_elim (fun _ : Fin n ↦ (0 : ℝ)) measurable_id).comp hY)))
      convert hite using 1; ext ⟨x₀, ω'⟩; cases h : brwPosSeq ω' v <;> simp [gY, gShift, h]
    have hsum_eq : (fun ω : List ℕ → ℕ → WithBot ℝ ↦
        ∑' u : Fin (n + 1) → ℕ, (brwPosSeq ω u).elim 0 g) = fun ω ↦ ∑' i : ℕ,
          WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0 (fun x₀ ↦ G (x₀, brwShift [i] ω)) (ω [] i) := by
      ext ω; rw [← e.tsum_eq, tsum_prod']; refine tsum_congr fun i ↦ ?_
      cases h0 : ω [] i using WithBot.recBotCoe with
      | bot =>
        simp only [WithBot.recBotCoe_bot]
        exact tsum_eq_zero_iff.mpr fun v ↦ by simp [e, brwPosSeq_succ, h0]
      | coe x₀ =>
        simp only [WithBot.recBotCoe_coe, G]; refine tsum_congr fun v ↦ ?_
        rw [show e (i, v) = Fin.cons i v from rfl, brwPosSeq_succ]
        simp only [Fin.cons_zero, Fin.tail_cons, h0, WithBot.recBotCoe_coe]
        cases brwPosSeq (brwShift [i] ω) v <;> rfl
    have hlhs : ∫⁻ ω, ∑' u : Fin (n + 1) → ℕ, (brwPosSeq ω u).elim 0 g ∂(brwMeasure μ) =
        ∫⁻ x₀, H x₀ ∂(brwIntensity μ) := by
      rw [hsum_eq]; exact lintegral_root_shift_brwMeasure μ hG_meas
    have hK_meas : Measurable (fun x₀ : ℝ ↦ ENNReal.ofReal (Real.exp (-(θ * x₀))) * H x₀) :=
      (measurable_const_mul θ).neg.exp.ennreal_ofReal.mul hH_meas
    have h_tilt : ∫⁻ x₀, H x₀ ∂(brwIntensity μ) =
        brwLaplace μ θ *
          ∫⁻ x₀, ENNReal.ofReal (Real.exp (-(θ * x₀))) * H x₀ ∂(brwTiltedStepLaw μ θ) := by
      rw [lintegral_brwTiltedStepLaw μ θ hK_meas, ← mul_assoc, ENNReal.mul_inv_cancel h0 htop,
        one_mul]
      exact lintegral_congr fun x₀ ↦ by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
    rw [hlhs, h_tilt, hH_eq]
    have hmul_pull : ∀ x₀ : ℝ, ENNReal.ofReal (Real.exp (-(θ * x₀))) *
        ((brwLaplace μ θ) ^ n * ∫⁻ ξ : Fin n → ℝ,
          ENNReal.ofReal (Real.exp (-(θ * ∑ j : Fin n, ξ j))) *
            g (Fin.cons x₀ (fun j ↦ x₀ + ∑ r ∈ Finset.Iic j, ξ r))
          ∂(Measure.pi fun _ : Fin n ↦ brwTiltedStepLaw μ θ)) =
        (brwLaplace μ θ) ^ n * (ENNReal.ofReal (Real.exp (-(θ * x₀))) *
          ∫⁻ ξ : Fin n → ℝ, ENNReal.ofReal (Real.exp (-(θ * ∑ j : Fin n, ξ j))) *
            g (Fin.cons x₀ (fun j ↦ x₀ + ∑ r ∈ Finset.Iic j, ξ r))
          ∂(Measure.pi fun _ : Fin n ↦ brwTiltedStepLaw μ θ)) := fun _ ↦ mul_left_comm _ _ _
    simp_rw [hmul_pull]
    have hm_inner : Measurable (fun x₀ : ℝ ↦ ENNReal.ofReal (Real.exp (-(θ * x₀))) *
        ∫⁻ ξ : Fin n → ℝ, ENNReal.ofReal (Real.exp (-(θ * ∑ j : Fin n, ξ j))) *
          g (Fin.cons x₀ (fun j ↦ x₀ + ∑ r ∈ Finset.Iic j, ξ r))
          ∂(Measure.pi fun _ : Fin n ↦ brwTiltedStepLaw μ θ)) :=
      ((measurable_const_mul θ).neg.exp.ennreal_ofReal).mul
        (Measurable.lintegral_prod_right' hm_integrand)
    rw [lintegral_const_mul _ hm_inner, ← mul_assoc,
      mul_comm (brwLaplace μ θ) ((brwLaplace μ θ) ^ n), ← pow_succ]
    congr 1
    have h_inner : ∀ x₀ : ℝ, ENNReal.ofReal (Real.exp (-(θ * x₀))) *
        ∫⁻ ξ : Fin n → ℝ, ENNReal.ofReal (Real.exp (-(θ * ∑ j : Fin n, ξ j))) *
          g (Fin.cons x₀ (fun j ↦ x₀ + ∑ r ∈ Finset.Iic j, ξ r))
          ∂(Measure.pi fun _ : Fin n ↦ brwTiltedStepLaw μ θ) =
        ∫⁻ ξ : Fin n → ℝ,
          ENNReal.ofReal (Real.exp (-(θ * ∑ j : Fin (n + 1), Fin.cons (α := fun _ ↦ ℝ) x₀ ξ j))) *
            g (fun k ↦ ∑ j ∈ Finset.Iic k, Fin.cons (α := fun _ ↦ ℝ) x₀ ξ j)
          ∂(Measure.pi fun _ : Fin n ↦ brwTiltedStepLaw μ θ) := fun x₀ ↦ by
      have hm_ξ : Measurable (fun ξ : Fin n → ℝ ↦
          ENNReal.ofReal (Real.exp (-(θ * ∑ j : Fin n, ξ j))) *
            g (Fin.cons x₀ (fun j ↦ x₀ + ∑ r ∈ Finset.Iic j, ξ r))) :=
        ((measurable_const_mul θ).comp (Finset.measurable_sum _ fun j _ ↦
          measurable_pi_apply j)).neg.exp.ennreal_ofReal.mul
          ((measurable_rwPath_step hg x₀).comp (measurable_pi_iff.mpr fun j ↦
            Finset.measurable_sum (Finset.Iic j) fun r _ ↦ measurable_pi_apply r))
      rw [← lintegral_const_mul _ hm_ξ]
      refine lintegral_congr fun ξ ↦ ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, Fin.sum_cons,
        mul_add, neg_add]
      congr 2; ext k
      induction k using Fin.cases with
      | zero =>
        rw [Fin.cons_zero, show Finset.Iic (0 : Fin (n + 1)) = {0} from by ext r; simp]; simp
      | succ j =>
        rw [Fin.cons_succ]
        have hIic : Finset.Iic j.succ = insert 0 ((Finset.Iic j).map (Fin.succEmb n)) := by
          ext r; induction r using Fin.cases <;> simp [Fin.succ_le_succ_iff]
        rw [hIic, Finset.sum_insert (by simp), Finset.sum_map]; simp
    simp_rw [h_inner]
    have hmp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ brwTiltedStepLaw μ θ) 0).symm
    have hm_pi : Measurable (fun ξ : Fin (n + 1) → ℝ ↦
        ENNReal.ofReal (Real.exp (-(θ * ∑ j : Fin (n + 1), ξ j))) *
          g (fun k ↦ ∑ j ∈ Finset.Iic k, ξ j)) :=
      ((measurable_const_mul θ).comp (Finset.measurable_sum _ fun j _ ↦
        measurable_pi_apply j)).neg.exp.ennreal_ofReal.mul
        (hg.comp (measurable_pi_iff.mpr fun k ↦
          Finset.measurable_sum (Finset.Iic k) fun j _ ↦ measurable_pi_apply j))
    rw [← hmp.map_eq, lintegral_map hm_pi hmp.measurable, lintegral_prod]
    · simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.insertNth_zero, cast_eq]
    · exact (hm_pi.comp hmp.measurable).aemeasurable

/-- **Endpoint Many-to-One formula**: under $0 < \Lambda_\mu^{\mathrm{Lap}}(\theta) < \infty$,
for any measurable $h : \mathbb{R} \to [0, \infty]$ and $n \in \mathbb{N}$,
$\mathbb{E}\bigl[\int h\,\mathrm{d}Z_n\bigr] = \Lambda_\mu^{\mathrm{Lap}}(\theta)^n
\int e^{-\theta x} h(x)\,\mathrm{d}\nu_{\mu, \theta}^{\ast n}(x)$. -/
theorem lintegral_brwCountMeasure_manyToOne (μ : Measure (ℕ → WithBot ℝ)) [IsProbabilityMeasure μ]
    {θ : ℝ} (h0 : brwLaplace μ θ ≠ 0) (htop : brwLaplace μ θ ≠ ⊤) (n : ℕ)
    {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, (∫⁻ x, h x ∂(brwCountMeasure ω n)) ∂(brwMeasure μ) =
      (brwLaplace μ θ) ^ n *
        ∫⁻ x, ENNReal.ofReal (Real.exp (-(θ * x))) * h x
          ∂((brwTiltedStepLaw μ θ).convolutionPower n) := by
  have : IsProbabilityMeasure (brwTiltedStepLaw μ θ) :=
    isProbabilityMeasure_brwTiltedStepLaw h0 htop
  cases n with
  | zero => simp [brwCountMeasure_zero]
  | succ n =>
    have hg : Measurable (fun y : Fin (n + 1) → ℝ ↦ h (y (Fin.last n))) :=
      hh.comp (measurable_pi_apply (Fin.last n))
    have hpath := lintegral_brwPosSeq_manyToOne μ h0 htop (n + 1) hg
    have hlhs : (∫⁻ ω, ∑' u : Fin (n + 1) → ℕ,
        (brwPosSeq ω u).elim 0 (fun y ↦ h (y (Fin.last n))) ∂(brwMeasure μ)) =
        ∫⁻ ω, (∫⁻ x, h x ∂(brwCountMeasure ω (n + 1))) ∂(brwMeasure μ) :=
      lintegral_congr fun ω ↦ lintegral_brwPosSeq_last_eq_brwCountMeasure ω n h
    rw [← hlhs, hpath]; congr 1
    have hlast : ∀ ξ : Fin (n + 1) → ℝ,
        (∑ j ∈ Finset.Iic (Fin.last n), ξ j) = ∑ j : Fin (n + 1), ξ j := fun ξ ↦ by
      rw [show Finset.Iic (Fin.last n) = Finset.univ from by ext k; simp [Fin.le_last]]
    simp_rw [hlast]
    have hlaw := Measure.hasLaw_sum_pi_convolutionPower (brwTiltedStepLaw μ θ) (n + 1)
    have hm_end : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-(θ * x))) * h x) :=
      ((measurable_const_mul θ).neg.exp.ennreal_ofReal).mul hh
    rw [← hlaw.map_eq, lintegral_map hm_end
      (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)]

private lemma lintegral_brwCountMeasure_succ_expect (μ : Measure (ℕ → WithBot ℝ))
    [IsProbabilityMeasure μ] (n : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (∫⁻ y, f y ∂(brwCountMeasure ω (n + 1))) ∂(brwMeasure μ) =
      ∫⁻ x₀, (∫⁻ ω', (∫⁻ y, f (x₀ + y) ∂(brwCountMeasure ω' n)) ∂(brwMeasure μ))
        ∂(brwIntensity μ) := by
  have hG : Measurable (fun q : ℝ × (List ℕ → ℕ → WithBot ℝ) ↦
      ∫⁻ y, f (q.1 + y) ∂(brwCountMeasure q.2 n)) := by
    simp_rw [lintegral_brwCountMeasure]; refine Measurable.tsum fun u ↦ ?_
    have hpos : Measurable (fun q : ℝ × (List ℕ → ℕ → WithBot ℝ) ↦ brwPos q.2 (List.ofFn u)) :=
      (measurable_brwPos (List.ofFn u)).comp measurable_snd
    have hset : MeasurableSet
        {q : ℝ × (List ℕ → ℕ → WithBot ℝ) | brwPos q.2 (List.ofFn u) = ⊥} := by
      change MeasurableSet
        ((fun q : ℝ × (List ℕ → ℕ → WithBot ℝ) ↦ brwPos q.2 (List.ofFn u)) ⁻¹' {⊥})
      exact hpos WithBot.measurableSet_bot
    have hite : Measurable (fun q : ℝ × (List ℕ → ℕ → WithBot ℝ) ↦
        if brwPos q.2 (List.ofFn u) = ⊥ then 0
        else f (q.1 + WithBot.unbotD 0 (brwPos q.2 (List.ofFn u)))) :=
      Measurable.ite hset measurable_const
        (hf.comp (measurable_fst.add ((WithBot.measurable_recBotCoe measurable_id).comp hpos)))
    convert hite using 1; ext ⟨x₀, ω'⟩
    cases brwPos ω' (List.ofFn u) using WithBot.recBotCoe <;> simp
  simp_rw [lintegral_brwCountMeasure_succ _ n hf]
  exact lintegral_root_shift_brwMeasure μ hG

/-- **Additive martingale mean** (unconditional for all $\theta \in \mathbb{R}$ and $n \in
\mathbb{N}$): $\mathbb{E}\bigl[\int e^{\theta x}\,\mathrm{d}Z_n(x)\bigr] =
\Lambda_\mu^{\mathrm{Lap}}(\theta)^n$. -/
theorem lintegral_exp_brwCountMeasure (μ : Measure (ℕ → WithBot ℝ)) [IsProbabilityMeasure μ]
    (θ : ℝ) (n : ℕ) :
    ∫⁻ ω, (∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂(brwCountMeasure ω n)) ∂(brwMeasure μ) =
      (brwLaplace μ θ) ^ n := by
  induction n with
  | zero => simp [brwCountMeasure_zero, lintegral_dirac]
  | succ n ih =>
    rw [lintegral_brwCountMeasure_succ_expect μ n ((measurable_const_mul θ).exp.ennreal_ofReal)]
    have hm_cnt : Measurable (fun ω' : List ℕ → ℕ → WithBot ℝ ↦
        ∫⁻ y, ENNReal.ofReal (Real.exp (θ * y)) ∂(brwCountMeasure ω' n)) :=
      (Measure.measurable_lintegral ((measurable_const_mul θ).exp.ennreal_ofReal)).comp
        (measurable_brwCountMeasure n)
    have hinner : ∀ x₀ : ℝ,
        (∫⁻ ω', (∫⁻ y, ENNReal.ofReal (Real.exp (θ * (x₀ + y))) ∂(brwCountMeasure ω' n))
            ∂(brwMeasure μ)) =
          ENNReal.ofReal (Real.exp (θ * x₀)) * (brwLaplace μ θ) ^ n := fun x₀ ↦ by
      have hrw : (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (θ * (x₀ + y)))) =
          fun y ↦ ENNReal.ofReal (Real.exp (θ * x₀)) * ENNReal.ofReal (Real.exp (θ * y)) := by
        ext y; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; ring_nf
      simp_rw [hrw, lintegral_const_mul _ ((measurable_const_mul θ).exp.ennreal_ofReal)]
      rw [lintegral_const_mul _ hm_cnt, ih]
    simp_rw [hinner, lintegral_mul_const _ ((measurable_const_mul θ).exp.ennreal_ofReal),
      ← brwLaplace_def, pow_succ']

/-- **Intensity convolution-power formula (functional form)**: for every $n \in \mathbb{N}$ and
measurable $f : \mathbb{R} \to [0, \infty]$,
$\mathbb{E}\bigl[\int f\,\mathrm{d}Z_n\bigr] = \int f\,\mathrm{d}\Lambda_\mu^{\ast n}$. -/
theorem lintegral_brwCountMeasure_eq_convolutionPower (μ : Measure (ℕ → WithBot ℝ))
    [IsProbabilityMeasure μ] (n : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (∫⁻ x, f x ∂(brwCountMeasure ω n)) ∂(brwMeasure μ) =
      ∫⁻ x, f x ∂((brwIntensity μ).convolutionPower n) := by
  induction n generalizing f with
  | zero => simp [brwCountMeasure_zero, lintegral_dirac]
  | succ n ih =>
    rw [lintegral_brwCountMeasure_succ_expect μ n hf]
    have hih : ∀ x₀ : ℝ,
        ∫⁻ ω', (∫⁻ y, f (x₀ + y) ∂(brwCountMeasure ω' n)) ∂(brwMeasure μ) =
          ∫⁻ y, f (x₀ + y) ∂((brwIntensity μ).convolutionPower n) :=
      fun x₀ ↦ ih (hf.comp (measurable_const_add x₀))
    simp_rw [hih]; rw [← Measure.lintegral_conv hf, ← Measure.convolutionPower_succ']

/-- **Intensity convolution-power formula (set form)**: for every $n \in \mathbb{N}$ and
measurable $A \subseteq \mathbb{R}$, $\mathbb{E}[Z_n(A)] = \Lambda_\mu^{\ast n}(A)$. -/
theorem lintegral_brwCountMeasure_apply_eq_convolutionPower (μ : Measure (ℕ → WithBot ℝ))
    [IsProbabilityMeasure μ] (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    ∫⁻ ω, brwCountMeasure ω n A ∂(brwMeasure μ) = (brwIntensity μ).convolutionPower n A := by
  simpa only [lintegral_indicator_one hA] using
    lintegral_brwCountMeasure_eq_convolutionPower μ n (measurable_one.indicator hA)

end ManyToOne

/-! ### 3. Exponential-moment maximizer attainment and finiteness -/

section MaximizerAttainment

/-- Under $\int e^{\theta x}\,\mathrm{d}Z_n(x) < \infty$ ($\theta > 0$), only finitely many
generation-$n$ particles lie in $[a, \infty)$. -/
theorem finite_brwPos_Ici_of_lintegral_exp_lt_top {ω : List ℕ → ℕ → WithBot ℝ} {n : ℕ} {θ : ℝ}
    (hθ : 0 < θ) (hfin : ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂(brwCountMeasure ω n) < ⊤)
    (a : ℝ) : {u : Fin n → ℕ | (a : WithBot ℝ) ≤ brwPos ω (List.ofFn u)}.Finite := by
  rw [lintegral_brwCountMeasure] at hfin
  refine (ENNReal.finite_const_le_of_tsum_ne_top hfin.ne
    (ENNReal.ofReal_pos.mpr (Real.exp_pos (θ * a))).ne').subset fun u hu ↦ ?_
  cases hpos : brwPos ω (List.ofFn u) using WithBot.recBotCoe with
  | bot => simp [hpos] at hu
  | coe x =>
    have hax : a ≤ x := by simpa [hpos] using hu
    simpa [hpos] using ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hax hθ.le))

/-- Under $\int e^{\theta x}\,\mathrm{d}Z_n(x) < \infty$ ($\theta > 0$), $M_n(\omega) < +\infty$. -/
theorem brwMax_lt_top_of_lintegral_exp_lt_top {ω : List ℕ → ℕ → WithBot ℝ} {n : ℕ} {θ : ℝ}
    (hθ : 0 < θ) (hfin : ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂(brwCountMeasure ω n) < ⊤) :
    brwMax ω n < ⊤ := by
  set I := ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂(brwCountMeasure ω n)
  let B : ℝ := θ⁻¹ * Real.log (I.toReal + 1)
  rw [brwMax_def]
  refine (iSup_le fun u ↦ ?_ : _ ≤ (B : EReal)).trans_lt (EReal.coe_lt_top B)
  cases hpos : brwPos ω (List.ofFn u) using WithBot.recBotCoe with
  | bot => simp
  | coe x =>
    have hterm : ENNReal.ofReal (Real.exp (θ * x)) ≤ I := by
      have hle := le_tsum (fun v : Fin n → ℕ ↦ WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
        (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (θ * y))) (brwPos ω (List.ofFn v))) u
      rw [← lintegral_brwCountMeasure] at hle; simpa [hpos] using hle
    have hreal : Real.exp (θ * x) ≤ I.toReal + 1 := by
      have hle := ENNReal.toReal_mono hfin.ne hterm
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hle; linarith
    have hx : x ≤ B := by
      rw [← Real.log_le_log_iff (Real.exp_pos _)
        (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one), Real.log_exp] at hreal
      exact (le_inv_mul_iff₀ hθ).mpr hreal
    simpa [hpos] using EReal.coe_le_coe_iff.mpr hx

/-- Attainment of `PaperLib.ProbabilityTheory.brwMax` under
$\int e^{\theta x}\,\mathrm{d}Z_n(x) < \infty$
($\theta > 0$) when $M_n(\omega) \ne -\infty$. -/
theorem exists_brwPos_eq_brwMax_of_lintegral_exp_lt_top {ω : List ℕ → ℕ → WithBot ℝ} {n : ℕ}
    {θ : ℝ} (hθ : 0 < θ)
    (hfin : ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂(brwCountMeasure ω n) < ⊤)
    (hne : brwMax ω n ≠ ⊥) :
    ∃ u : Fin n → ℕ, WithBot.recBotCoe (C := fun _ ↦ EReal) ⊥ ((↑) : ℝ → EReal)
      (brwPos ω (List.ofFn u)) = brwMax ω n := by
  have hex : ∃ u₀ : Fin n → ℕ, brwPos ω (List.ofFn u₀) ≠ ⊥ := by
    by_contra! hbot; exact hne ((brwMax_eq_bot_iff ω n).mpr (by
      rw [brwCountMeasure_apply ω n MeasurableSet.univ, tsum_eq_zero_iff]; intro u; simp [hbot u]))
  obtain ⟨u₀, hu₀⟩ := hex
  cases h0 : brwPos ω (List.ofFn u₀) using WithBot.recBotCoe with
  | bot => exact (hu₀ h0).elim
  | coe a =>
    let S : Set (Fin n → ℕ) := {u | (a : WithBot ℝ) ≤ brwPos ω (List.ofFn u)}
    have hSfin : S.Finite := finite_brwPos_Ici_of_lintegral_exp_lt_top hθ hfin a
    let f : (Fin n → ℕ) → EReal := fun u ↦
      WithBot.recBotCoe (C := fun _ ↦ EReal) ⊥ ((↑) : ℝ → EReal) (brwPos ω (List.ofFn u))
    obtain ⟨umax, _, humax⟩ := hSfin.toFinset.exists_max_image f
      ⟨u₀, hSfin.mem_toFinset.mpr (by simp [S, h0])⟩
    rw [brwMax_def]
    refine ⟨umax, le_antisymm (le_iSup f umax) (iSup_le fun u ↦ ?_)⟩
    by_cases huS : u ∈ S
    · exact humax u (hSfin.mem_toFinset.mpr huS)
    · have hu_lt : brwPos ω (List.ofFn u) < (a : WithBot ℝ) := lt_of_not_ge huS
      have hfu_le : f u ≤ f u₀ := by
        cases hpu : brwPos ω (List.ofFn u) using WithBot.recBotCoe with
        | bot => simp [f, hpu]
        | coe x => rw [hpu, WithBot.coe_lt_coe] at hu_lt; simp [f, hpu, h0, hu_lt.le]
      exact hfu_le.trans (humax u₀ (hSfin.mem_toFinset.mpr (by simp [S, h0])))

/-- Under $\int e^{\theta x}\,\mathrm{d}Z_n(x) < \infty$ ($\theta > 0$), $Z_n(\{M_n(\omega)\}) <
\infty$. -/
theorem brwCountMeasure_singleton_brwMax_lt_top {ω : List ℕ → ℕ → WithBot ℝ} {n : ℕ} {θ : ℝ}
    (hθ : 0 < θ) (hfin : ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂(brwCountMeasure ω n) < ⊤) :
    brwCountMeasure ω n {x : ℝ | (x : EReal) = brwMax ω n} < ⊤ := by
  by_cases hbot : brwMax ω n = ⊥
  · simp [hbot]
  · obtain ⟨umax, humax⟩ := exists_brwPos_eq_brwMax_of_lintegral_exp_lt_top hθ hfin hbot
    cases hpos : brwPos ω (List.ofFn umax) using WithBot.recBotCoe with
    | bot => rw [hpos, WithBot.recBotCoe_bot] at humax; exact (hbot humax.symm).elim
    | coe m =>
      have hm_eq : (m : EReal) = brwMax ω n := by simpa [hpos] using humax
      have hmeas : MeasurableSet {x : ℝ | (x : EReal) = brwMax ω n} := by
        change MeasurableSet (Real.toEReal ⁻¹' {brwMax ω n})
        exact continuous_coe_real_ereal.measurable (measurableSet_singleton _)
      rw [brwCountMeasure_apply ω n hmeas, lt_top_iff_ne_top]
      have hsupp : {u : Fin n → ℕ | brwPos ω (List.ofFn u) = (m : WithBot ℝ)}.Finite :=
        (finite_brwPos_Ici_of_lintegral_exp_lt_top hθ hfin m).subset fun u (hu : _ = _) ↦ by
          simp [hu]
      rw [tsum_eq_sum (s := hsupp.toFinset) fun u hu ↦ by
        cases hpu : brwPos ω (List.ofFn u) using WithBot.recBotCoe with
        | bot => simp
        | coe x =>
          have hx_ne : x ≠ m := fun hxm ↦ hu (hsupp.mem_toFinset.mpr (by simp [hpu, hxm]))
          have hx_ne' : (x : EReal) ≠ brwMax ω n := by rwa [← hm_eq, ne_eq, EReal.coe_eq_coe_iff]
          simp [hx_ne']]
      exact (ENNReal.sum_lt_top.mpr fun _ _ ↦ by
        cases brwPos ω (List.ofFn _) using WithBot.recBotCoe with
        | bot => simp
        | coe x =>
          rw [WithBot.recBotCoe_coe]; by_cases hx : (x : EReal) = brwMax ω n <;> simp [hx]).ne

end MaximizerAttainment

/-! ### 4. Legendre transform, Cramér bridge, and non-asymptotic Markov tail -/

section LegendreAndCramer

/-- One-sided Legendre transform $\psi_\mu^*(x) = \sup_{\theta \ge 0} (\theta x - \psi_\mu(\theta))
\in [-\infty, +\infty]$ (`EReal`) of the BRW log-Laplace function. -/
def brwLegendre (μ : Measure (ℕ → WithBot ℝ)) (x : ℝ) : EReal :=
  sSup ((fun θ : ℝ ↦ (θ : EReal) * (x : EReal) - brwLogLaplace μ θ) '' Ici 0)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.brwLegendre`. -/
theorem brwLegendre_def (μ : Measure (ℕ → WithBot ℝ)) (x : ℝ) :
    brwLegendre μ x =
      sSup ((fun θ : ℝ ↦ (θ : EReal) * (x : EReal) - brwLogLaplace μ θ) '' Ici 0) := by rfl

/-- Pointwise Legendre lower bound for any $\theta \ge 0$. -/
theorem le_brwLegendre {μ : Measure (ℕ → WithBot ℝ)} {θ : ℝ} (hθ : 0 ≤ θ) (x : ℝ) :
    (θ : EReal) * (x : EReal) - brwLogLaplace μ θ ≤ brwLegendre μ x := le_sSup ⟨θ, hθ, rfl⟩

/-- `PaperLib.ProbabilityTheory.brwLegendre` $\mu$ is monotone nondecreasing on $\mathbb{R}$. -/
theorem monotone_brwLegendre (μ : Measure (ℕ → WithBot ℝ)) : Monotone (brwLegendre μ) := by
  intro x y hxy; rw [brwLegendre_def]; refine sSup_le ?_; rintro _ ⟨θ, hθ, rfl⟩; dsimp only
  exact (EReal.sub_le_sub (mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mpr hxy)
    (EReal.coe_nonneg.mpr hθ)) le_rfl).trans (le_brwLegendre hθ y)

/-- `PaperLib.ProbabilityTheory.brwLegendre` $\mu$ is lower semicontinuous on $\mathbb{R}$. -/
theorem lowerSemicontinuous_brwLegendre (μ : Measure (ℕ → WithBot ℝ)) :
    LowerSemicontinuous (brwLegendre μ) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro α
  have h_eq : (brwLegendre μ ⁻¹' Iic α) = ⋂ θ ∈ Ici (0 : ℝ),
      (fun x : ℝ ↦ (θ : EReal) * (x : EReal) - brwLogLaplace μ θ) ⁻¹' Iic α := by
    ext x; simp [brwLegendre_def, sSup_le_iff]
  rw [h_eq]; refine isClosed_biInter fun θ _ ↦ isClosed_Iic.preimage ?_
  cases h : brwLogLaplace μ θ using EReal.rec with
  | bot =>
    rw [show (fun x : ℝ ↦ (θ : EReal) * (x : EReal) - ⊥) = fun _ ↦ ⊤ from funext fun x ↦ by
      rw [sub_eq_add_neg, EReal.neg_bot, ← EReal.coe_mul, EReal.coe_add_top]]
    exact continuous_const
  | top =>
    rw [show (fun x : ℝ ↦ (θ : EReal) * (x : EReal) - ⊤) = fun _ ↦ ⊥ from funext fun x ↦ by
      rw [sub_eq_add_neg, EReal.neg_top, EReal.add_bot]]; exact continuous_const
  | coe c =>
    rw [show (fun x : ℝ ↦ (θ : EReal) * (x : EReal) - (c : EReal)) =
        fun x ↦ ((θ * x - c : ℝ) : EReal) from funext fun x ↦ by
      simp [← EReal.coe_mul, ← EReal.coe_sub]]
    exact continuous_coe_real_ereal.comp ((continuous_const.mul continuous_id).sub continuous_const)

/-- Convexity combination inequality for `PaperLib.ProbabilityTheory.brwLegendre` (`a + b = 1`). -/
theorem brwLegendre_combo_le (μ : Measure (ℕ → WithBot ℝ)) {x y : ℝ} {a b : ℝ≥0} (hab : a + b = 1) :
    brwLegendre μ ((a : ℝ) * x + (b : ℝ) * y) ≤
      ((a : ℝ) : EReal) * brwLegendre μ x + ((b : ℝ) : EReal) * brwLegendre μ y := by
  have habR : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  rw [brwLegendre_def]; refine sSup_le ?_; rintro _ ⟨θ, hθ, rfl⟩; dsimp only
  cases hψ : brwLogLaplace μ θ using EReal.rec with
  | top => rw [sub_eq_add_neg, EReal.neg_top, EReal.add_bot]; exact bot_le
  | bot =>
    have htop : ∀ z : ℝ, brwLegendre μ z = ⊤ := fun z ↦ eq_top_iff.mpr (by
      have h := le_brwLegendre (μ := μ) hθ z
      rwa [hψ, sub_eq_add_neg, EReal.neg_bot, ← EReal.coe_mul, EReal.coe_add_top] at h)
    rcases (lt_or_eq_of_le a.coe_nonneg).symm with ha0 | ha_pos
    · have hb_pos : 0 < (b : ℝ) := by linarith
      rw [htop x, htop y, ← ha0]; simp [EReal.coe_mul_top_of_pos hb_pos]
    · rw [htop x, htop y, EReal.coe_mul_top_of_pos ha_pos]
      have hnb : ((b : ℝ) : EReal) * ⊤ ≠ ⊥ := by
        rcases (lt_or_eq_of_le b.coe_nonneg).symm with hb0 | hb_pos
        · rw [← hb0, EReal.coe_zero, zero_mul]; simp
        · rw [EReal.coe_mul_top_of_pos hb_pos]; simp
      rw [EReal.top_add_of_ne_bot hnb]; exact le_top
  | coe c =>
    have hsplit : ((θ : ℝ) : EReal) * (((a : ℝ) * x + (b : ℝ) * y : ℝ) : EReal) - (c : EReal) =
        ((a : ℝ) : EReal) * (((θ : ℝ) : EReal) * (x : EReal) - (c : EReal)) +
          ((b : ℝ) : EReal) * (((θ : ℝ) : EReal) * (y : EReal) - (c : EReal)) := by
      simp only [← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      calc θ * ((a : ℝ) * x + (b : ℝ) * y) - c
        _ = θ * ((a : ℝ) * x + (b : ℝ) * y) - ((a : ℝ) + (b : ℝ)) * c := by rw [habR, one_mul]
        _ = (a : ℝ) * (θ * x - c) + (b : ℝ) * (θ * y - c) := by ring
    rw [hsplit]; exact add_le_add
      (mul_le_mul_of_nonneg_left (by simpa [hψ] using le_brwLegendre (μ := μ) hθ x)
        (EReal.coe_nonneg.mpr a.coe_nonneg))
      (mul_le_mul_of_nonneg_left (by simpa [hψ] using le_brwLegendre (μ := μ) hθ y)
        (EReal.coe_nonneg.mpr b.coe_nonneg))

/-- The real epigraph `{(x, r) : brwLegendre μ x ≤ (r : EReal)}` is convex over `ℝ`. -/
theorem convex_real_epigraph_brwLegendre (μ : Measure (ℕ → WithBot ℝ)) :
    Convex ℝ {p : ℝ × ℝ | brwLegendre μ p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq] at hx₁ hx₂ ⊢
  let a' : ℝ≥0 := ⟨a, ha⟩; let b' : ℝ≥0 := ⟨b, hb⟩
  refine (brwLegendre_combo_le μ (a := a') (b := b') (NNReal.eq hab)).trans ?_
  calc (a : EReal) * brwLegendre μ x₁ + (b : EReal) * brwLegendre μ x₂
    _ ≤ (a : EReal) * (r₁ : EReal) + (b : EReal) * (r₂ : EReal) :=
        add_le_add (mul_le_mul_of_nonneg_left hx₁ (EReal.coe_nonneg.mpr ha))
          (mul_le_mul_of_nonneg_left hx₂ (EReal.coe_nonneg.mpr hb))
    _ = ((a * r₁ + b * r₂ : ℝ) : EReal) := by norm_cast

/-- When $\Lambda_\mu(\mathbb{R}) \le 1$, `brwLegendre μ x ≥ 0` everywhere on $\mathbb{R}$. -/
theorem brwLegendre_nonneg_of_brwLaplace_zero_le_one {μ : Measure (ℕ → WithBot ℝ)}
    (hle : brwLaplace μ 0 ≤ 1) (x : ℝ) : 0 ≤ brwLegendre μ x := by
  have h0 : (0 : EReal) ≤ -brwLogLaplace μ 0 := by
    rw [brwLogLaplace_def, EReal.neg_nonneg]; exact ENNReal.log_le_zero_iff.mpr hle
  exact h0.trans (by simpa using le_brwLegendre le_rfl x)

private lemma mgf_id_brwIntensity (μ : Measure (ℕ → WithBot ℝ)) (θ : ℝ) :
    mgf id (brwIntensity μ) θ = (brwLaplace μ θ).toReal := by
  rw [mgf]; simp only [id_eq]
  by_cases htop : brwLaplace μ θ = ⊤
  · have hnot : ¬ Integrable (fun y : ℝ ↦ Real.exp (θ * y)) (brwIntensity μ) := by
      intro hint
      have hlt : brwLaplace μ θ < ⊤ := by
        rw [brwLaplace_def, ← ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
        exact ENNReal.ofReal_lt_top
      exact hlt.ne htop
    rw [htop, ENNReal.toReal_top, integral_undef hnot]
  · have hint : Integrable (fun y : ℝ ↦ Real.exp (θ * y)) (brwIntensity μ) :=
      (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).mp (by simpa [brwLaplace_def] using htop)
    rw [brwLaplace_def, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]

private lemma mem_integrableExpSet_brwIntensity_iff (μ : Measure (ℕ → WithBot ℝ)) (θ : ℝ) :
    θ ∈ integrableExpSet id (brwIntensity μ) ↔ brwLaplace μ θ ≠ ⊤ := by
  rw [integrableExpSet, mem_ofPred_eq, ← lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), brwLaplace_def]
  rfl

private lemma coe_cramerRatePos_le_of_forall {ν : Measure ℝ} {x : ℝ} {B : EReal} (hB0 : 0 ≤ B)
    (h : ∀ θ ∈ integrableExpSet id ν, 0 ≤ θ → ((θ * x - cgf id ν θ : ℝ) : EReal) ≤ B) :
    (cramerRatePos id ν x : EReal) ≤ B := by
  cases hB : B using EReal.rec with
  | bot => rw [hB] at hB0; exact absurd hB0 (by simp)
  | top => exact le_top
  | coe b =>
    have hb0 : 0 ≤ b := by rwa [hB, EReal.coe_nonneg] at hB0
    rw [show (b : EReal) = ((ENNReal.ofReal b : ℝ≥0∞) : EReal) by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hb0],
      EReal.coe_ennreal_le_coe_ennreal_iff, cramerRatePos_def]
    refine sSup_le ?_; rintro _ ⟨θ, ⟨hθ_mem, hθ⟩, rfl⟩
    exact ENNReal.ofReal_le_ofReal (EReal.coe_le_coe_iff.mp (hB ▸ h θ hθ_mem hθ))

/-- **Shifted Cramér identification**: whenever $0 < \Lambda_\mu(\mathbb{R}) < \infty$,
$\psi_\mu^*(x) = I^+_{\nu_{\mu, 0}}(x) - \psi_\mu(0)$ for every $x \in \mathbb{R}$. -/
theorem brwLegendre_eq_cramerRatePos_tilted_zero {μ : Measure (ℕ → WithBot ℝ)}
    (h0 : 0 < brwLaplace μ 0) (htop : brwLaplace μ 0 ≠ ⊤) (x : ℝ) :
    brwLegendre μ x = (cramerRatePos id (brwTiltedStepLaw μ 0) x : EReal) - brwLogLaplace μ 0 := by
  let ν := brwTiltedStepLaw μ 0
  have h0' : brwLaplace μ 0 ≠ 0 := h0.ne'
  have : IsProbabilityMeasure ν := isProbabilityMeasure_brwTiltedStepLaw h0' htop
  have hmgf_eq : ∀ θ : ℝ, mgf id ν θ = (brwLaplace μ θ).toReal / (brwLaplace μ 0).toReal :=
    fun θ ↦ by
      simp only [mgf, id_eq, ν]
      rw [integral_brwTiltedStepLaw μ 0 (fun y ↦ Real.exp (θ * y))]
      simp only [zero_mul, Real.exp_zero, one_mul, inv_mul_eq_div]
      rw [← mgf_id_brwIntensity μ θ]; rfl
  have hmem_iff : ∀ θ : ℝ, θ ∈ integrableExpSet id ν ↔ brwLaplace μ θ ≠ ⊤ := fun θ ↦ by
    simp only [integrableExpSet, mem_ofPred_eq, id_eq]; constructor
    · intro hint hθ_top
      have hpos : 0 < mgf id ν θ := mgf_pos hint
      rw [hmgf_eq θ, hθ_top, ENNReal.toReal_top, zero_div] at hpos; linarith
    · intro hθ_top
      have hInt : Integrable (fun y : ℝ ↦ Real.exp (θ * y)) (brwIntensity μ) :=
        (mem_integrableExpSet_brwIntensity_iff μ θ).mpr hθ_top
      have hwd : Integrable (fun y : ℝ ↦ Real.exp (θ * y))
          ((brwIntensity μ).withDensity (fun y ↦ ENNReal.ofReal (Real.exp (0 * y)))) := by
        simpa using hInt
      exact hwd.smul_measure (ENNReal.inv_ne_top.mpr h0')
  have hcgf_eq : ∀ {θ : ℝ}, brwLaplace μ θ ≠ ⊤ →
      cgf id ν θ = Real.log (brwLaplace μ θ).toReal - Real.log (brwLaplace μ 0).toReal :=
    fun {θ} hθ_top ↦ by
      have hθ_pos : 0 < (brwLaplace μ θ).toReal := ENNReal.toReal_pos
        ((brwLaplace_pos_iff μ θ).mpr ((brwLaplace_pos_iff μ 0).mp h0)).ne' hθ_top
      rw [cgf, hmgf_eq θ, Real.log_div hθ_pos.ne' (ENNReal.toReal_pos h0' htop).ne']
  rw [brwLogLaplace_eq_coe h0' htop]; refine le_antisymm ?_ ?_
  · rw [brwLegendre_def]; refine sSup_le ?_; rintro _ ⟨θ, hθ, rfl⟩; dsimp only
    by_cases hθ_top : brwLaplace μ θ = ⊤
    · simp [brwLogLaplace_def, hθ_top]
    · have hθ_ne : brwLaplace μ θ ≠ 0 :=
        ((brwLaplace_pos_iff μ θ).mpr ((brwLaplace_pos_iff μ 0).mp h0)).ne'
      rw [brwLogLaplace_eq_coe hθ_ne hθ_top, ← EReal.coe_mul, ← EReal.coe_sub]
      have hreal : ((θ * x - Real.log (brwLaplace μ θ).toReal : ℝ) : EReal) =
          ((θ * x - cgf id ν θ : ℝ) : EReal) - (Real.log (brwLaplace μ 0).toReal : EReal) := by
        rw [hcgf_eq hθ_top]; norm_cast; ring
      rw [hreal]
      exact EReal.sub_le_sub (EReal.coe_le_coe_ennreal_of_ofReal_le
        (le_cramerRatePos_of_mem ((hmem_iff θ).mpr hθ_top) hθ x)) le_rfl
  · rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
    have hnonneg : (0 : EReal) ≤ brwLegendre μ x + (Real.log (brwLaplace μ 0).toReal : EReal) := by
      have h0_le := le_brwLegendre (μ := μ) le_rfl x
      rw [brwLogLaplace_eq_coe h0' htop, EReal.coe_zero, zero_mul, zero_sub] at h0_le
      calc (0 : EReal) = -(Real.log (brwLaplace μ 0).toReal : EReal) +
            (Real.log (brwLaplace μ 0).toReal : EReal) := by norm_cast; ring
        _ ≤ brwLegendre μ x + (Real.log (brwLaplace μ 0).toReal : EReal) := add_le_add h0_le le_rfl
    refine coe_cramerRatePos_le_of_forall hnonneg fun θ hθ_mem hθ ↦ ?_
    have hθ_top : brwLaplace μ θ ≠ ⊤ := (hmem_iff θ).mp hθ_mem
    have hθ_ne : brwLaplace μ θ ≠ 0 :=
      ((brwLaplace_pos_iff μ θ).mpr ((brwLaplace_pos_iff μ 0).mp h0)).ne'
    rw [hcgf_eq hθ_top, show ((θ * x - (Real.log (brwLaplace μ θ).toReal -
        Real.log (brwLaplace μ 0).toReal) : ℝ) : EReal) =
        ((θ : EReal) * (x : EReal) - brwLogLaplace μ θ) +
          (Real.log (brwLaplace μ 0).toReal : EReal) by
      rw [brwLogLaplace_eq_coe hθ_ne hθ_top]; norm_cast; ring]
    exact add_le_add (le_brwLegendre hθ x) le_rfl

/-- **Cramér bridge**: when $0 < \Lambda_\mu(\mathbb{R}) \le 1$, `brwLegendre μ x` agrees with
`(cramerRatePos id (brwIntensity μ) x : EReal)`. -/
theorem brwLegendre_eq_cramerRatePos {μ : Measure (ℕ → WithBot ℝ)}
    (h0 : 0 < brwLaplace μ 0) (hle : brwLaplace μ 0 ≤ 1) (x : ℝ) :
    brwLegendre μ x = (cramerRatePos id (brwIntensity μ) x : EReal) := by
  have hcgf_eq : ∀ {θ : ℝ}, brwLaplace μ θ ≠ ⊤ →
      cgf id (brwIntensity μ) θ = Real.log (brwLaplace μ θ).toReal := fun _ ↦ by
    rw [cgf, mgf_id_brwIntensity]
  refine le_antisymm ?_ ?_
  · rw [brwLegendre_def]; refine sSup_le ?_; rintro _ ⟨θ, hθ, rfl⟩; dsimp only
    by_cases hθ_top : brwLaplace μ θ = ⊤
    · simp [brwLogLaplace_def, hθ_top]
    · have hθ_ne : brwLaplace μ θ ≠ 0 :=
        ((brwLaplace_pos_iff μ θ).mpr ((brwLaplace_pos_iff μ 0).mp h0)).ne'
      rw [brwLogLaplace_eq_coe hθ_ne hθ_top, ← EReal.coe_mul, ← EReal.coe_sub, ← hcgf_eq hθ_top]
      exact EReal.coe_le_coe_ennreal_of_ofReal_le
        (le_cramerRatePos_of_mem ((mem_integrableExpSet_brwIntensity_iff μ θ).mpr hθ_top) hθ x)
  · refine coe_cramerRatePos_le_of_forall (brwLegendre_nonneg_of_brwLaplace_zero_le_one hle x)
      fun θ hθ_mem hθ ↦ ?_
    have hθ_top : brwLaplace μ θ ≠ ⊤ := (mem_integrableExpSet_brwIntensity_iff μ θ).mp hθ_mem
    have hθ_ne : brwLaplace μ θ ≠ 0 :=
      ((brwLaplace_pos_iff μ θ).mpr ((brwLaplace_pos_iff μ 0).mp h0)).ne'
    rw [hcgf_eq hθ_top, EReal.coe_sub, EReal.coe_mul, ← brwLogLaplace_eq_coe hθ_ne hθ_top]
    exact le_brwLegendre hθ x

/-- **Non-asymptotic Markov tail for generation counting measures**:
$\mathbb{P}_\mu(Z_n([nx, \infty)) > 0) \le \exp(-n\,\psi_\mu^*(x))$. -/
theorem brwMeasure_brwCountMeasure_Ici_ne_zero_le (μ : Measure (ℕ → WithBot ℝ))
    [IsProbabilityMeasure μ] (n : ℕ) (x : ℝ) :
    brwMeasure μ {ω | brwCountMeasure ω n (Set.Ici ((n : ℝ) * x)) ≠ 0} ≤
      EReal.exp (-((n : ℝ) : EReal) * brwLegendre μ x) := by
  set E : Set (List ℕ → ℕ → WithBot ℝ) := {ω | brwCountMeasure ω n (Set.Ici ((n : ℝ) * x)) ≠ 0}
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using prob_le_one (μ := brwMeasure μ) (s := E)
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  by_cases hE0 : brwMeasure μ E = 0
  · simp [hE0]
  have hmarkov : ∀ θ : ℝ, 0 ≤ θ →
      ENNReal.ofReal (Real.exp (θ * ((n : ℝ) * x))) * brwMeasure μ E ≤ (brwLaplace μ θ) ^ n := by
    intro θ hθ
    let f : (List ℕ → ℕ → WithBot ℝ) → ℝ≥0∞ := fun ω ↦
      ∫⁻ y, ENNReal.ofReal (Real.exp (θ * y)) ∂(brwCountMeasure ω n)
    have hf : Measurable f := (Measure.measurable_lintegral
      ((measurable_const_mul θ).exp.ennreal_ofReal)).comp (measurable_brwCountMeasure n)
    have hsub : E ⊆ {ω | ENNReal.ofReal (Real.exp (θ * ((n : ℝ) * x))) ≤ f ω} := by
      intro ω hω
      rw [mem_ofPred_eq, brwCountMeasure_apply ω n measurableSet_Ici, ne_eq, tsum_eq_zero_iff] at hω
      push Not at hω; obtain ⟨u, hu⟩ := hω
      cases hpos : brwPos ω (List.ofFn u) using WithBot.recBotCoe with
      | bot => simp [hpos] at hu
      | coe y =>
        have hny : (n : ℝ) * x ≤ y := by by_contra hlt; simp [hpos, hlt] at hu
        have hle2 := le_tsum (fun v : Fin n → ℕ ↦ WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
          (fun z : ℝ ↦ ENNReal.ofReal (Real.exp (θ * z))) (brwPos ω (List.ofFn v))) u
        rw [← lintegral_brwCountMeasure] at hle2
        exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hny hθ))).trans (by simpa [hpos, f] using hle2)
    calc ENNReal.ofReal (Real.exp (θ * ((n : ℝ) * x))) * brwMeasure μ E
      _ ≤ ENNReal.ofReal (Real.exp (θ * ((n : ℝ) * x))) *
            brwMeasure μ {ω | ENNReal.ofReal (Real.exp (θ * ((n : ℝ) * x))) ≤ f ω} := by gcongr
      _ ≤ ∫⁻ ω, f ω ∂(brwMeasure μ) := mul_meas_ge_le_lintegral hf _
      _ = (brwLaplace μ θ) ^ n := lintegral_exp_brwCountMeasure μ θ n
  have hlogE_eq : ENNReal.log (brwMeasure μ E) = (Real.log (brwMeasure μ E).toReal : EReal) :=
    ENNReal.log_pos_real hE0 (measure_ne_top _ _)
  have hle_sup : brwLegendre μ x ≤ ((-Real.log (brwMeasure μ E).toReal / (n : ℝ) : ℝ) : EReal) := by
    rw [brwLegendre_def]; refine sSup_le ?_; rintro _ ⟨θ, hθ, rfl⟩; dsimp only
    by_cases hθ_top : brwLaplace μ θ = ⊤
    · simp [brwLogLaplace_def, hθ_top]
    by_cases hθ_zero : brwLaplace μ θ = 0
    · have hm0 := hmarkov θ hθ; rw [hθ_zero, zero_pow hn.ne'] at hm0
      exact (hE0 ((mul_eq_zero.mp (nonpos_iff_eq_zero.mp hm0)).resolve_left
        (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')).elim
    · have hlog := ENNReal.log_le_log (hmarkov θ hθ)
      rw [ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
        ENNReal.log_pow, hlogE_eq, ← brwLogLaplace_def, brwLogLaplace_eq_coe hθ_zero hθ_top] at hlog
      have hreal : θ * ((n : ℝ) * x) + Real.log (brwMeasure μ E).toReal ≤
          (n : ℝ) * Real.log (brwLaplace μ θ).toReal := by exact_mod_cast hlog
      rw [brwLogLaplace_eq_coe hθ_zero hθ_top, ← EReal.coe_mul, ← EReal.coe_sub,
        EReal.coe_le_coe_iff, le_div_iff₀ hnR]; linarith
  rw [← ENNReal.exp_log (brwMeasure μ E)]; refine EReal.exp_monotone ?_; rw [hlogE_eq]
  calc (Real.log (brwMeasure μ E).toReal : EReal)
    _ = -((n : ℝ) : EReal) * ((-Real.log (brwMeasure μ E).toReal / (n : ℝ) : ℝ) : EReal) := by
        rw [← EReal.coe_neg, ← EReal.coe_mul, EReal.coe_eq_coe_iff]; field_simp [hnR.ne']
    _ ≤ -((n : ℝ) : EReal) * brwLegendre μ x := by
        rw [EReal.neg_mul, EReal.neg_mul, EReal.neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_left hle_sup (EReal.coe_nonneg.mpr hnR.le)

/-- **Non-asymptotic Markov tail for the maximal displacement**: when
$\Lambda_\mu^{\mathrm{Lap}}(\theta_0) < \infty$ for some $\theta_0 > 0$,
$\mathbb{P}_\mu(M_n \ge n x) \le \exp(-n\,\psi_\mu^*(x))$. -/
theorem brwMeasure_brwMax_ge_le (μ : Measure (ℕ → WithBot ℝ)) [IsProbabilityMeasure μ]
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (hfin : brwLaplace μ θ₀ ≠ ⊤) (n : ℕ) (x : ℝ) :
    brwMeasure μ {ω | (((n : ℝ) * x : ℝ) : EReal) ≤ brwMax ω n} ≤
      EReal.exp (-((n : ℝ) : EReal) * brwLegendre μ x) := by
  have hae_fin : ∀ᵐ ω ∂(brwMeasure μ),
      ∫⁻ y, ENNReal.ofReal (Real.exp (θ₀ * y)) ∂(brwCountMeasure ω n) < ⊤ :=
    ae_lt_top ((Measure.measurable_lintegral
      ((measurable_const_mul θ₀).exp.ennreal_ofReal)).comp (measurable_brwCountMeasure n))
      (by rw [lintegral_exp_brwCountMeasure]; exact ENNReal.pow_ne_top hfin)
  have hsub_ae : ({ω : List ℕ → ℕ → WithBot ℝ | (((n : ℝ) * x : ℝ) : EReal) ≤ brwMax ω n} :
      Set _) ≤ᵐ[brwMeasure μ] {ω | brwCountMeasure ω n (Set.Ici ((n : ℝ) * x)) ≠ 0} := by
    filter_upwards [hae_fin] with ω hω hle
    have hne : brwMax ω n ≠ ⊥ := fun hbot ↦ by
      rw [hbot] at hle; exact not_le_of_gt (EReal.bot_lt_coe _) hle
    obtain ⟨u, hu⟩ := exists_brwPos_eq_brwMax_of_lintegral_exp_lt_top hθ₀ hω hne
    cases hpos : brwPos ω (List.ofFn u) using WithBot.recBotCoe with
    | bot => rw [hpos, WithBot.recBotCoe_bot] at hu; exact (hne hu.symm).elim
    | coe m =>
      have hmx : (n : ℝ) * x ≤ m := EReal.coe_le_coe_iff.mp
        (hle.trans_eq (by simpa [hpos] using hu.symm))
      rw [brwCountMeasure_apply ω n measurableSet_Ici, ne_eq, tsum_eq_zero_iff]
      push Not; exact ⟨u, by simp [hpos, hmx]⟩
  exact (measure_mono_ae hsub_ae).trans (brwMeasure_brwCountMeasure_Ici_ne_zero_le μ n x)

end LegendreAndCramer

/-! ### 5. Non-vacuity and separation witnesses -/

section Witnesses

/-- Dead offspring displacement law $\delta_{(\perp, \perp, \dots)}$ on `ℕ → WithBot ℝ`. -/
def deadBRWLaw : Measure (ℕ → WithBot ℝ) := Measure.dirac (fun _ ↦ ⊥)

instance instIsProbabilityMeasureDeadBRWLaw : IsProbabilityMeasure deadBRWLaw := by
  rw [deadBRWLaw]; infer_instance

/-- The dead BRW law has zero intensity measure. -/
@[simp, grind =] theorem brwIntensity_deadBRWLaw : brwIntensity deadBRWLaw = 0 := by
  ext A hA; rw [brwIntensity_apply _ hA, deadBRWLaw, lintegral_dirac,
    brwOffspringMeasure_apply _ hA]; simp

/-- The dead BRW law has Laplace transform `0`. -/
@[simp, grind =] theorem brwLaplace_deadBRWLaw (θ : ℝ) : brwLaplace deadBRWLaw θ = 0 := by
  rw [brwLaplace_def, brwIntensity_deadBRWLaw]; simp

/-- The dead BRW law has log-Laplace transform `⊥` ($-\infty$). -/
@[simp, grind =] theorem brwLogLaplace_deadBRWLaw (θ : ℝ) : brwLogLaplace deadBRWLaw θ = ⊥ := by
  rw [brwLogLaplace_def, brwLaplace_deadBRWLaw, ENNReal.log_zero]

/-- The dead BRW law induces offspring count law $\delta_0$. -/
@[simp, grind =] theorem brwOffspringCountLaw_deadBRWLaw :
    brwOffspringCountLaw deadBRWLaw = Measure.dirac 0 := by
  have hm : Measurable (fun z : ℕ → WithBot ℝ ↦ ⌊(brwOffspringMeasure z Set.univ).toReal⌋₊) :=
    (ENNReal.measurable_toReal.comp ((Measure.measurable_coe MeasurableSet.univ).comp
      measurable_brwOffspringMeasure)).nat_floor
  rw [brwOffspringCountLaw_def, deadBRWLaw, Measure.map_dirac' hm]
  have h0 : brwOffspringMeasure (fun _ : ℕ ↦ (⊥ : WithBot ℝ)) Set.univ = 0 := by
    rw [brwOffspringMeasure_apply _ MeasurableSet.univ]; simp
  simp [h0]

/-- The dead BRW law has Legendre transform `⊤` ($+\infty$) everywhere. -/
@[simp, grind =] theorem brwLegendre_deadBRWLaw (x : ℝ) : brwLegendre deadBRWLaw x = ⊤ := by
  have h0 := le_brwLegendre (μ := deadBRWLaw) le_rfl x
  rw [brwLogLaplace_deadBRWLaw, EReal.coe_zero, zero_mul, sub_eq_add_neg, EReal.neg_bot,
    zero_add] at h0
  exact eq_top_iff.mpr h0

/-- On the all-dead configuration, `brwMax` equals `⊥` ($-\infty$) for every $n \ge 1$. -/
theorem brwMax_dead_config {n : ℕ} (hn : 0 < n) : brwMax (fun _ _ ↦ (⊥ : WithBot ℝ)) n = ⊥ := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ _ => rw [brwMax_def, iSup_eq_bot]; intro u; simp [List.ofFn_succ, brwPos_cons]

/-- Deterministic binary offspring displacements `(a, b, ⊥, ⊥, ...)` on `ℕ → WithBot ℝ`. -/
def binaryBRWSteps (a b : ℝ) : ℕ → WithBot ℝ
  | 0 => (a : WithBot ℝ) | 1 => (b : WithBot ℝ) | _ + 2 => ⊥

/-- Deterministic binary branching random walk law $\delta_{(a, b, \perp, \dots)}$. -/
def binaryBRWLaw (a b : ℝ) : Measure (ℕ → WithBot ℝ) := Measure.dirac (binaryBRWSteps a b)

instance instIsProbabilityMeasureBinaryBRWLaw (a b : ℝ) :
    IsProbabilityMeasure (binaryBRWLaw a b) := by rw [binaryBRWLaw]; infer_instance

/-- The offspring measure of `binaryBRWSteps a b` is $\delta_a + \delta_b$. -/
@[simp, grind =] theorem brwOffspringMeasure_binaryBRWSteps (a b : ℝ) :
    brwOffspringMeasure (binaryBRWSteps a b) = Measure.dirac a + Measure.dirac b := by
  ext A hA
  rw [brwOffspringMeasure_apply _ hA, add_apply, Measure.dirac_apply' _ hA,
    Measure.dirac_apply' _ hA, tsum_eq_sum (s := ({0, 1} : Finset ℕ)) fun k hk ↦ by
      have h2 : k ≠ 0 ∧ k ≠ 1 := by simpa using hk
      rcases k with _ | _ | k
      · exact (h2.1 rfl).elim
      · exact (h2.2 rfl).elim
      · simp [binaryBRWSteps]]
  simp [binaryBRWSteps]

/-- The offspring count law of `binaryBRWLaw a b` is $\delta_2$. -/
@[simp, grind =] theorem brwOffspringCountLaw_binaryBRWLaw (a b : ℝ) :
    brwOffspringCountLaw (binaryBRWLaw a b) = Measure.dirac 2 := by
  have hm : Measurable (fun z : ℕ → WithBot ℝ ↦ ⌊(brwOffspringMeasure z Set.univ).toReal⌋₊) :=
    (ENNReal.measurable_toReal.comp ((Measure.measurable_coe MeasurableSet.univ).comp
      measurable_brwOffspringMeasure)).nat_floor
  rw [brwOffspringCountLaw_def, binaryBRWLaw, Measure.map_dirac' hm,
    brwOffspringMeasure_binaryBRWSteps]; norm_num

/-- Intensity measure of `binaryBRWLaw a b` is $\delta_a + \delta_b$. -/
@[simp, grind =] theorem brwIntensity_binaryBRWLaw (a b : ℝ) :
    brwIntensity (binaryBRWLaw a b) = Measure.dirac a + Measure.dirac b := by
  ext A hA; rw [brwIntensity_apply _ hA, binaryBRWLaw, lintegral_dirac,
    brwOffspringMeasure_binaryBRWSteps]

/-- Laplace transform of `binaryBRWLaw a b` is $e^{\theta a} + e^{\theta b}$. -/
@[simp, grind =] theorem brwLaplace_binaryBRWLaw (a b θ : ℝ) :
    brwLaplace (binaryBRWLaw a b) θ = ENNReal.ofReal (Real.exp (θ * a) + Real.exp (θ * b)) := by
  rw [brwLaplace_def, brwIntensity_binaryBRWLaw, lintegral_add_measure, lintegral_dirac,
    lintegral_dirac, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]

/-- Log-Laplace transform of `binaryBRWLaw a b` is $\log(e^{\theta a} + e^{\theta b})$. -/
@[simp, grind =] theorem brwLogLaplace_binaryBRWLaw (a b θ : ℝ) :
    brwLogLaplace (binaryBRWLaw a b) θ =
      (Real.log (Real.exp (θ * a) + Real.exp (θ * b)) : EReal) := by
  rw [brwLogLaplace_def, brwLaplace_binaryBRWLaw,
    ENNReal.log_ofReal_of_pos (add_pos (Real.exp_pos _) (Real.exp_pos _))]

/-- At $\theta = 0$, the tilted step law of `binaryBRWLaw a b` is $\frac{1}{2}\delta_a +
\frac{1}{2}\delta_b$. -/
@[simp, grind =] theorem brwTiltedStepLaw_binaryBRWLaw_zero (a b : ℝ) :
    brwTiltedStepLaw (binaryBRWLaw a b) 0 =
      (1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b := by
  have h2 : brwLaplace (binaryBRWLaw a b) 0 = 2 := by rw [brwLaplace_binaryBRWLaw]; norm_num
  ext A hA; rw [brwTiltedStepLaw_def, h2, smul_apply, smul_eq_mul, withDensity_apply _ hA,
    brwIntensity_binaryBRWLaw]; simp [Measure.dirac_apply' _ hA, mul_add, one_div]

/-- Explicit Many-to-One additive martingale mean witness on `binaryBRWLaw a b`. -/
theorem lintegral_exp_brwCountMeasure_binaryBRWLaw (a b θ : ℝ) (n : ℕ) :
    ∫⁻ ω, (∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂(brwCountMeasure ω n))
        ∂(brwMeasure (binaryBRWLaw a b)) =
      ENNReal.ofReal ((Real.exp (θ * a) + Real.exp (θ * b)) ^ n) := by
  rw [lintegral_exp_brwCountMeasure, brwLaplace_binaryBRWLaw,
    ENNReal.ofReal_pow (add_pos (Real.exp_pos _) (Real.exp_pos _)).le]

/-- Supercritical separation witness: for `binaryBRWLaw 1 (-1)`, `brwLegendre` takes a strictly
negative value $-\log 2 < 0$ at $x = -2$. -/
theorem brwLegendre_binaryBRWLaw_symm_neg :
    brwLegendre (binaryBRWLaw 1 (-1)) (-2) = ((-Real.log 2 : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · rw [brwLegendre_def]; refine sSup_le ?_; rintro _ ⟨θ, hθ, rfl⟩; dsimp only
    have hθ0 : 0 ≤ θ := hθ
    rw [brwLogLaplace_binaryBRWLaw, ← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hge2 : (2 : ℝ) ≤ Real.exp (θ * 1) + Real.exp (θ * -1) := by
      have h1 := Real.add_one_le_exp θ; have h2 := Real.add_one_le_exp (-θ)
      simp only [mul_one, mul_neg]; linarith
    have hlog := Real.log_le_log (by norm_num) hge2; linarith
  · have h0 := le_brwLegendre (μ := binaryBRWLaw 1 (-1)) le_rfl (-2)
    rw [brwLogLaplace_binaryBRWLaw] at h0; simpa [one_add_one_eq_two] using h0

/-- Subcritical half-branching law $\frac{1}{2}\delta_{(\perp, \dots)} +
\frac{1}{2}\delta_{(1, \perp, \dots)}$. -/
def subcritBRWLaw : Measure (ℕ → WithBot ℝ) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ ⊥) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (fun k ↦ if k = 0 then (1 : WithBot ℝ) else ⊥)

instance instIsProbabilityMeasureSubcritBRWLaw : IsProbabilityMeasure subcritBRWLaw where
  measure_univ := by simp [subcritBRWLaw, ENNReal.inv_two_add_inv_two]

/-- Intensity measure of `subcritBRWLaw` is $\frac{1}{2}\delta_1$. -/
@[simp, grind =] theorem brwIntensity_subcritBRWLaw :
    brwIntensity subcritBRWLaw = (1 / 2 : ℝ≥0∞) • Measure.dirac 1 := by
  ext A hA; rw [brwIntensity_apply _ hA, subcritBRWLaw, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
    brwOffspringMeasure_apply _ hA, brwOffspringMeasure_apply _ hA]
  have h1 : (∑' k : ℕ, WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0 (A.indicator 1)
      (if k = 0 then (1 : WithBot ℝ) else ⊥)) = A.indicator 1 1 := by
    rw [tsum_eq_single 0 fun k hk ↦ by simp [hk]]; simp [← WithBot.coe_one]
  simp [h1, Measure.dirac_apply' _ hA]

/-- Subcritical Cramér-bridge witness: `brwLaplace subcritBRWLaw 0 = 1 / 2 ≤ 1`. -/
theorem brwLegendre_subcritBRWLaw (x : ℝ) :
    brwLegendre subcritBRWLaw x = (cramerRatePos id (brwIntensity subcritBRWLaw) x : EReal) := by
  have hval : brwLaplace subcritBRWLaw 0 = 1 / 2 := by
    rw [brwLaplace_zero, brwIntensity_subcritBRWLaw]; simp
  exact brwLegendre_eq_cramerRatePos (by rw [hval]; norm_num) (by rw [hval]; norm_num) x
end Witnesses
end PaperLib.ProbabilityTheory
