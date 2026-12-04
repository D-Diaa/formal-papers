module

public import PaperLib.Analysis.InnerProductSpace.Tikhonov
public import PaperLib.NumericalAnalysis.InverseProblem.Core.TikhonovMorozovLandweber
public import PaperLib.Statistics.Bayesian.HilbertInverse

import PaperLib.InformationTheory.KullbackLeibler.GibbsVariational
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Stuart Bayesian Inverse Well-Posedness and Cameron–Martin MAP Equivalence

Foundational theorems for Bayesian inverse problems built directly on the canonical carriers
`ProbabilityTheory.gibbsPartition`, `ProbabilityTheory.gibbsPosterior`,
`ProbabilityTheory.gaussianMisfitPotential`, `ContinuousLinearMap.tikhonovBilin`, and
`PaperLib.NumericalAnalysis.InverseRegularization.tikhonovSolution`, using standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

1. **Gibbs/Bayesian expectation & Stuart well-posedness**: `integral_gibbsPosterior_eq`,
   `abs_gibbsPartition_sub_le_of_bddBelow`, `hellingerSq_gibbsPosterior_le`,
   `stuartBayesianPosterior_hellingerLipschitz`,
   `stuartBayesianPosterior_hellingerLipschitz_of_bddAbove_set`,
   `tvDist_le_two_mul_sqrt_hellingerSq`, and `tvDist_gibbsPosterior_le`.
2. **Gaussian misfit & Cameron–Martin MAP equivalence**:
   `gaussianMisfitPotential_localLip_normed`, `gaussianMisfitPotential_add_eq_tikhonovFunctional`,
   `isMinOn_gaussianMap_tikhonovSolution`, `existsUnique_isMinOn_gaussianMap`,
   `existsUnique_tikhonovBilin_eq_inner`, and `eq_tikhonovSolution_iff_forall_tikhonovBilin`.
3. **Concrete non-degenerate witnesses**: `witness_stuartBayes_bool` via `bernoulliMeasure` and
   `witness_gaussianMap_2d` on `EuclideanSpace ℝ (Fin 2)`.
-/

universe u v
namespace PaperLib.NumericalAnalysis.BrezziFETIBayesInv
open InformationTheory MeasureTheory ProbabilityTheory
open PaperLib.NumericalAnalysis.InverseRegularization
open scoped ENNReal InnerProductSpace NNReal
public section
noncomputable section

/-! ### 1. Gibbs Posterior Expectations and Stuart Local Lipschitz Well-Posedness -/

section StuartWellPosedness
variable {X : Type u} {Y : Type v} [MeasurableSpace X]

/-- Expectation under `gibbsPosterior μ₀ Φ` reduces to prior expectation weighted by
`exp (-Φ u) / gibbsPartition μ₀ Φ`. -/
theorem integral_gibbsPosterior_eq {μ₀ : Measure X} {Φ : X → ℝ} (g : X → ℝ)
    (hΦ_meas : AEMeasurable Φ μ₀) (hZ_pos : 0 < gibbsPartition μ₀ Φ) :
    ∫ u, g u ∂(gibbsPosterior μ₀ Φ) =
      ∫ u, (Real.exp (-Φ u) / gibbsPartition μ₀ Φ) * g u ∂μ₀ := by
  have hp_m : AEMeasurable (fun u ↦ ENNReal.ofReal (gibbsDensity μ₀ Φ u)) μ₀ :=
    ((Real.continuous_exp.measurable.comp_aemeasurable hΦ_meas.neg).const_mul
      (gibbsPartition μ₀ Φ)⁻¹).congr
      (ae_of_all _ fun u ↦ (gibbsDensity_apply μ₀ Φ u).symm) |>.ennreal_ofReal
  rw [gibbsPosterior_def, weightedGibbsPosterior_def]
  simp_rw [← gibbsDensity_def]
  rw [integral_withDensity_eq_integral_toReal_smul₀ hp_m
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun u ↦ by
    dsimp only; rw [gibbsDensity_apply, ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hZ_pos.le)
      (Real.exp_nonneg _)), smul_eq_mul, div_eq_mul_inv, mul_comm (Real.exp _)])

private lemma abs_exp_neg_sub_le_of_le {c a b : ℝ} (ha : c ≤ a) (hb : c ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ Real.exp (-c) * |a - b| := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := fun t ↦ by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
  simpa [Real.norm_eq_abs] using (convex_Ici c).norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hd t).differentiableAt) (fun t ht ↦ by
      rw [(hd t).deriv, norm_neg, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (neg_le_neg ht)) hb ha

private lemma abs_exp_neg_half_sub_le_of_le {c a b : ℝ} (ha : c ≤ a) (hb : c ≤ b) :
    |Real.exp (-a / 2) - Real.exp (-b / 2)| ≤ (Real.exp (-c / 2) / 2) * |a - b| := by
  have h := abs_exp_neg_sub_le_of_le (c := c / 2) (a := a / 2) (b := b / 2)
    (by linarith) (by linarith)
  rw [show -(a / 2) = -a / 2 by ring, show -(b / 2) = -b / 2 by ring,
    show -(c / 2) = -c / 2 by ring, ← sub_div, abs_div, abs_two] at h; linarith

private lemma abs_integral_mul_le_of_memLp {μ : Measure X} {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ u, f u * g u ∂μ| ≤ √(∫ u, f u ^ 2 ∂μ) * √(∫ u, g u ^ 2 ∂μ) := by
  have h := Real.sqrt_le_sqrt (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf hg)
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at h

/-- **Lipschitz continuity of the Gibbs partition function** on `[IsFiniteMeasure μ₀]` with
arbitrary lower potential bound `c ∈ ℝ`. -/
theorem abs_gibbsPartition_sub_le_of_bddBelow [PseudoMetricSpace Y] {μ₀ : Measure X}
    [IsFiniteMeasure μ₀] {Φ : X → Y → ℝ} {L : X → ℝ} {c : ℝ} {y y' : Y}
    (hΦ_meas : AEStronglyMeasurable (fun u ↦ Φ u y) μ₀)
    (hΦ'_meas : AEStronglyMeasurable (fun u ↦ Φ u y') μ₀)
    (hc : ∀ᵐ u ∂μ₀, c ≤ Φ u y) (hc' : ∀ᵐ u ∂μ₀, c ≤ Φ u y')
    (hLip : ∀ᵐ u ∂μ₀, |Φ u y - Φ u y'| ≤ L u * dist y y')
    (hL_meas : AEStronglyMeasurable L μ₀) (hL2 : Integrable (fun u ↦ L u ^ 2) μ₀) :
    |gibbsPartition μ₀ (fun u ↦ Φ u y) - gibbsPartition μ₀ (fun u ↦ Φ u y')| ≤
      Real.exp (-c) * √(μ₀.real Set.univ) * √(∫ u, L u ^ 2 ∂μ₀) * dist y y' := by
  have hInt := integrable_exp_neg_of_bddBelow hΦ_meas.aemeasurable ⟨c, hc⟩
  have hInt' := integrable_exp_neg_of_bddBelow hΦ'_meas.aemeasurable ⟨c, hc'⟩
  have hL_mem : MemLp L 2 μ₀ := (memLp_two_iff_integrable_sq hL_meas).mpr hL2
  have h1_mem : MemLp (fun _ : X ↦ (1 : ℝ)) 2 μ₀ := memLp_const (1 : ℝ)
  have hL_int : Integrable (fun u ↦ |L u|) μ₀ :=
    (h1_mem.integrable_mul hL_mem).norm.congr (ae_of_all _ fun _ ↦ by simp)
  have hcs := abs_integral_mul_le_of_memLp h1_mem hL_mem.norm
  simp only [one_mul, Real.norm_eq_abs, one_pow, integral_const, smul_eq_mul, mul_one,
    sq_abs] at hcs
  rw [abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hcs
  rw [gibbsPartition_eq_integral, gibbsPartition_eq_integral, ← integral_sub hInt hInt']
  refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans <|
    (integral_mono_ae (hInt.sub hInt').norm (hL_int.const_mul (Real.exp (-c) * dist y y')) <| by
      filter_upwards [hc, hc', hLip] with u hcu hcu' hlu; rw [Real.norm_eq_abs]
      exact (abs_exp_neg_sub_le_of_le hcu hcu').trans ((mul_le_mul_of_nonneg_left
        (hlu.trans (mul_le_mul_of_nonneg_right (le_abs_self _) dist_nonneg))
        (Real.exp_nonneg _)).trans_eq (by ring))).trans ?_
  rw [integral_const_mul]; exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by ring)

private lemma hellingerSq_gibbsPosterior_eq {μ₀ : Measure X} [IsFiniteMeasure μ₀] [NeZero μ₀]
    {Φ : X → Y → ℝ} {y y' : Y} (hΦ_meas : AEMeasurable (fun u ↦ Φ u y) μ₀)
    (hΦ'_meas : AEMeasurable (fun u ↦ Φ u y') μ₀)
    (hInt : Integrable (fun u ↦ Real.exp (-Φ u y)) μ₀)
    (hInt' : Integrable (fun u ↦ Real.exp (-Φ u y')) μ₀) :
    hellingerSq (gibbsPosterior μ₀ (fun u ↦ Φ u y)) (gibbsPosterior μ₀ (fun u ↦ Φ u y')) =
      ∫ u, (√(Real.exp (-Φ u y) / gibbsPartition μ₀ (fun u ↦ Φ u y)) -
        √(Real.exp (-Φ u y') / gibbsPartition μ₀ (fun u ↦ Φ u y'))) ^ 2 ∂μ₀ := by
  have hZ := gibbsPartition_pos hInt; have hZ' := gibbsPartition_pos hInt'
  have hp_m : AEMeasurable (gibbsDensity μ₀ (fun u ↦ Φ u y)) μ₀ :=
    ((Real.continuous_exp.measurable.comp_aemeasurable hΦ_meas.neg).const_mul _).congr
      (ae_of_all _ fun u ↦ (gibbsDensity_apply _ _ u).symm)
  have hp'_m : AEMeasurable (gibbsDensity μ₀ (fun u ↦ Φ u y')) μ₀ :=
    ((Real.continuous_exp.measurable.comp_aemeasurable hΦ'_meas.neg).const_mul _).congr
      (ae_of_all _ fun u ↦ (gibbsDensity_apply _ _ u).symm)
  have hp_nn : 0 ≤ᵐ[μ₀] gibbsDensity μ₀ (fun u ↦ Φ u y) := ae_of_all _ fun u ↦ by
    rw [gibbsDensity_apply]; exact mul_nonneg (inv_nonneg.mpr hZ.le) (Real.exp_nonneg _)
  have hp'_nn : 0 ≤ᵐ[μ₀] gibbsDensity μ₀ (fun u ↦ Φ u y') := ae_of_all _ fun u ↦ by
    rw [gibbsDensity_apply]; exact mul_nonneg (inv_nonneg.mpr hZ'.le) (Real.exp_nonneg _)
  rw [gibbsPosterior_def, weightedGibbsPosterior_def, gibbsPosterior_def,
    weightedGibbsPosterior_def]
  simp_rw [← gibbsDensity_def]
  rw [hellingerSq_withDensity_ofReal hp_m hp'_m hp_nn hp'_nn]
  exact integral_congr_ae (ae_of_all _ fun u ↦ by
    dsimp only
    rw [gibbsDensity_apply, gibbsDensity_apply, div_eq_mul_inv, div_eq_mul_inv,
      mul_comm (Real.exp _), mul_comm (Real.exp _)])

private lemma inv_sqrt_sub_mul_le {Z Z' : ℝ} (hZ : 0 < Z) (hZ' : 0 < Z') :
    (1 / √Z - 1 / √Z') ^ 2 * Z' ≤ (|Z - Z'| / Z) ^ 2 := by
  have hsZ := Real.sqrt_pos.mpr hZ; have hsZ' := Real.sqrt_pos.mpr hZ'
  rw [show (1 / √Z - 1 / √Z') ^ 2 * Z' = ((√Z' - √Z) / √Z) ^ 2 by
    calc (1 / √Z - 1 / √Z') ^ 2 * Z' = (1 / √Z - 1 / √Z') ^ 2 * √Z' ^ 2 := by
          rw [Real.sq_sqrt hZ'.le]
      _ = ((√Z' - √Z) / √Z) ^ 2 := by field_simp [hsZ.ne', hsZ'.ne']]
  have hdiv : |√Z' - √Z| / √Z ≤ |Z - Z'| / Z := by
    rw [div_le_div_iff₀ hsZ hZ, abs_sub_comm Z Z']
    calc |√Z' - √Z| * Z = |√Z' - √Z| * (√Z * √Z) := by rw [Real.mul_self_sqrt hZ.le]
      _ ≤ |√Z' - √Z| * ((√Z' + √Z) * √Z) := by gcongr; linarith
      _ = |Z' - Z| * √Z := by
          rw [← abs_of_pos (add_pos hsZ' hsZ), ← mul_assoc, ← abs_mul]
          congr 2; nlinarith [Real.sq_sqrt hZ.le, Real.sq_sqrt hZ'.le]
  have h := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hsZ.le) hdiv 2
  rwa [div_pow, sq_abs, ← div_pow] at h

/-- **Pairwise squared Hellinger stability bound** for Gibbs posteriors with arbitrary lower
potential bound `c ∈ ℝ` and `[IsFiniteMeasure μ₀]`. -/
theorem hellingerSq_gibbsPosterior_le [PseudoMetricSpace Y] {μ₀ : Measure X}
    [IsFiniteMeasure μ₀] [NeZero μ₀] {Φ : X → Y → ℝ} {L : X → ℝ} {c : ℝ} {y y' : Y}
    (hΦ_meas : AEStronglyMeasurable (fun u ↦ Φ u y) μ₀)
    (hΦ'_meas : AEStronglyMeasurable (fun u ↦ Φ u y') μ₀)
    (hc : ∀ᵐ u ∂μ₀, c ≤ Φ u y) (hc' : ∀ᵐ u ∂μ₀, c ≤ Φ u y')
    (hLip : ∀ᵐ u ∂μ₀, |Φ u y - Φ u y'| ≤ L u * dist y y')
    (hL_meas : AEStronglyMeasurable L μ₀) (hL2 : Integrable (fun u ↦ L u ^ 2) μ₀) :
    let Z := gibbsPartition μ₀ (fun u ↦ Φ u y)
    hellingerSq (gibbsPosterior μ₀ (fun u ↦ Φ u y)) (gibbsPosterior μ₀ (fun u ↦ Φ u y')) ≤
      (Real.exp (-c) / (2 * Z) + 2 * μ₀.real Set.univ * Real.exp (-2 * c) / Z ^ 2) *
        (∫ u, L u ^ 2 ∂μ₀) * dist y y' ^ 2 := by
  intro Z; let Z' := gibbsPartition μ₀ (fun u ↦ Φ u y')
  have hInt := integrable_exp_neg_of_bddBelow hΦ_meas.aemeasurable ⟨c, hc⟩
  have hInt' := integrable_exp_neg_of_bddBelow hΦ'_meas.aemeasurable ⟨c, hc'⟩
  have hZ := gibbsPartition_pos hInt; have hZ' := gibbsPartition_pos hInt'
  rw [hellingerSq_gibbsPosterior_eq hΦ_meas.aemeasurable hΦ'_meas.aemeasurable hInt hInt']
  let f₁ : X → ℝ := fun u ↦ (Real.exp (-Φ u y / 2) - Real.exp (-Φ u y' / 2)) / √Z
  let f₂ : X → ℝ := fun u ↦ (1 / √Z - 1 / √Z') * Real.exp (-Φ u y' / 2)
  have hf_eq : (fun u ↦ (√(Real.exp (-Φ u y) / Z) - √(Real.exp (-Φ u y') / Z')) ^ 2) =
      fun u ↦ (f₁ u + f₂ u) ^ 2 := funext fun u ↦ by
    have hsq : ∀ a W : ℝ, √(Real.exp (-a) / W) = Real.exp (-a / 2) / √W := fun a W ↦ by
      rw [Real.sqrt_div (Real.exp_nonneg _), ← Real.sqrt_sq (Real.exp_nonneg (-a / 2)),
        ← Real.exp_nat_mul, show (2 : ℕ) * (-a / 2) = -a by ring]
    rw [hsq, hsq]; dsimp [f₁, f₂]; ring
  have hcm : ∀ {g : X → ℝ}, AEStronglyMeasurable g μ₀ →
      AEStronglyMeasurable (fun u ↦ Real.exp (-g u / 2)) μ₀ := fun hg ↦
    Continuous.comp_aestronglyMeasurable (g := fun t : ℝ ↦ Real.exp (-t / 2)) (by fun_prop) hg
  have hf₁_m : AEStronglyMeasurable f₁ μ₀ := ((hcm hΦ_meas).sub (hcm hΦ'_meas)).mul_const (√Z)⁻¹
  have hf₂_m : AEStronglyMeasurable f₂ μ₀ := (hcm hΦ'_meas).const_mul _
  have hf₁_bd : ∀ᵐ u ∂μ₀, f₁ u ^ 2 ≤ (Real.exp (-c) / (4 * Z) * dist y y' ^ 2) * L u ^ 2 := by
    filter_upwards [hc, hc', hLip] with u hcu hcu' hlu
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_exp_neg_half_sub_le_of_le hcu hcu') 2
    rw [sq_abs, mul_pow, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, ← Real.exp_nat_mul,
      show (2 : ℕ) * (-c / 2) = -c by ring, sq_abs] at hsq
    have hL_sq : (Φ u y - Φ u y') ^ 2 ≤ L u ^ 2 * dist y y' ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hlu 2; rwa [sq_abs, mul_pow] at h1
    dsimp [f₁]; rw [div_pow, Real.sq_sqrt hZ.le]
    exact (div_le_div_of_nonneg_right (hsq.trans (mul_le_mul_of_nonneg_left hL_sq
      (by positivity))) hZ.le).trans_eq (by ring)
  have hf₁_i : Integrable (fun u ↦ f₁ u ^ 2) μ₀ := (hL2.const_mul _).mono' (hf₁_m.pow 2)
    (hf₁_bd.mono fun _ hu ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  have hf₂_eq : (fun u ↦ f₂ u ^ 2) = fun u ↦ (1 / √Z - 1 / √Z') ^ 2 * Real.exp (-Φ u y') :=
    funext fun u ↦ by dsimp [f₂]; rw [mul_pow, ← Real.exp_nat_mul,
      show (2 : ℕ) * (-Φ u y' / 2) = -Φ u y' by ring]
  have hf₂_i : Integrable (fun u ↦ f₂ u ^ 2) μ₀ := hf₂_eq ▸ hInt'.const_mul _
  have hI1 : ∫ u, f₁ u ^ 2 ∂μ₀ ≤ (Real.exp (-c) / (4 * Z)) * (∫ u, L u ^ 2 ∂μ₀) * dist y y' ^ 2 :=
    (integral_mono_ae hf₁_i (hL2.const_mul _) hf₁_bd).trans_eq (by rw [integral_const_mul]; ring)
  have hI2 : ∫ u, f₂ u ^ 2 ∂μ₀ ≤
      (μ₀.real Set.univ * Real.exp (-2 * c) / Z ^ 2) * (∫ u, L u ^ 2 ∂μ₀) * dist y y' ^ 2 := by
    rw [hf₂_eq, integral_const_mul, ← gibbsPartition_eq_integral]
    have hZ2 := pow_le_pow_left₀ (abs_nonneg _)
      (abs_gibbsPartition_sub_le_of_bddBelow hΦ_meas hΦ'_meas hc hc' hLip hL_meas hL2) 2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt measureReal_nonneg,
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
      show Real.exp (-c) ^ 2 = Real.exp (-2 * c) by rw [← Real.exp_nat_mul]; congr 1; ring] at hZ2
    refine (inv_sqrt_sub_mul_le hZ hZ').trans ?_; rw [div_pow]
    exact (div_le_div_of_nonneg_right hZ2 (sq_nonneg Z)).trans_eq (by ring)
  have hsum_le : ∀ u : X, (f₁ u + f₂ u) ^ 2 ≤ 2 * f₁ u ^ 2 + 2 * f₂ u ^ 2 :=
    fun u ↦ by nlinarith [sq_nonneg (f₁ u - f₂ u)]
  have h2_i : Integrable (fun u ↦ 2 * f₁ u ^ 2 + 2 * f₂ u ^ 2) μ₀ :=
    (hf₁_i.const_mul 2).add (hf₂_i.const_mul 2)
  have hsum_i : Integrable (fun u ↦ (f₁ u + f₂ u) ^ 2) μ₀ := h2_i.mono' ((hf₁_m.add hf₂_m).pow 2)
    (ae_of_all _ fun u ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsum_le u)
  rw [hf_eq]; refine (integral_mono hsum_i h2_i hsum_le).trans ?_
  rw [integral_add (hf₁_i.const_mul 2) (hf₂_i.const_mul 2), integral_const_mul, integral_const_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hI1 zero_le_two)
    (mul_le_mul_of_nonneg_left hI2 zero_le_two)).trans_eq (by ring)

/-- **Stuart's local Lipschitz Hellinger well-posedness** on `B : Set Y` for `gibbsPosterior`. -/
theorem stuartBayesianPosterior_hellingerLipschitz [PseudoMetricSpace Y] {μ₀ : Measure X}
    [IsFiniteMeasure μ₀] [NeZero μ₀] {Φ : X → Y → ℝ} {L : X → ℝ} {B : Set Y} {c Zmin : ℝ}
    (hZmin : 0 < Zmin) (hΦ_meas : ∀ y ∈ B, AEStronglyMeasurable (fun u ↦ Φ u y) μ₀)
    (hc : ∀ y ∈ B, ∀ᵐ u ∂μ₀, c ≤ Φ u y)
    (hZ_lb : ∀ y ∈ B, Zmin ≤ gibbsPartition μ₀ (fun u ↦ Φ u y))
    (hLip : ∀ y ∈ B, ∀ y' ∈ B, ∀ᵐ u ∂μ₀, |Φ u y - Φ u y'| ≤ L u * dist y y')
    (hL_meas : AEStronglyMeasurable L μ₀) (hL2 : Integrable (fun u ↦ L u ^ 2) μ₀) :
    let C_H := (Real.exp (-c) / (2 * Zmin) +
      2 * μ₀.real Set.univ * Real.exp (-2 * c) / Zmin ^ 2) * ∫ u, L u ^ 2 ∂μ₀
    ∀ y ∈ B, ∀ y' ∈ B,
      hellingerSq (gibbsPosterior μ₀ (fun u ↦ Φ u y)) (gibbsPosterior μ₀ (fun u ↦ Φ u y')) ≤
        C_H * dist y y' ^ 2 := by
  intro C_H y hy y' hy'
  exact (hellingerSq_gibbsPosterior_le (hΦ_meas y hy) (hΦ_meas y' hy') (hc y hy) (hc y' hy')
    (hLip y hy y' hy') hL_meas hL2).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add (div_le_div_of_nonneg_left (Real.exp_nonneg (-c)) (by positivity)
          (mul_le_mul_of_nonneg_left (hZ_lb y hy) zero_le_two))
        (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * μ₀.real Set.univ * Real.exp (-2 * c))
          (sq_pos_of_pos hZmin) (pow_le_pow_left₀ hZmin.le (hZ_lb y hy) 2)))
      (integral_nonneg fun _ ↦ sq_nonneg _)) (sq_nonneg _))

/-- Variant of `stuartBayesianPosterior_hellingerLipschitz` deriving `Zmin > 0` from `Φ u y ≤ M`
on a positive-measure measurable set `s`. -/
theorem stuartBayesianPosterior_hellingerLipschitz_of_bddAbove_set [PseudoMetricSpace Y]
    {μ₀ : Measure X} [IsFiniteMeasure μ₀] [NeZero μ₀] {Φ : X → Y → ℝ} {L : X → ℝ} {B : Set Y}
    {s : Set X} {c M : ℝ} (hs : MeasurableSet s) (hs_pos : 0 < μ₀.real s)
    (hΦ_meas : ∀ y ∈ B, AEStronglyMeasurable (fun u ↦ Φ u y) μ₀)
    (hc : ∀ y ∈ B, ∀ᵐ u ∂μ₀, c ≤ Φ u y) (hM : ∀ y ∈ B, ∀ u ∈ s, Φ u y ≤ M)
    (hLip : ∀ y ∈ B, ∀ y' ∈ B, ∀ᵐ u ∂μ₀, |Φ u y - Φ u y'| ≤ L u * dist y y')
    (hL_meas : AEStronglyMeasurable L μ₀) (hL2 : Integrable (fun u ↦ L u ^ 2) μ₀) :
    let Zmin := μ₀.real s * Real.exp (-M)
    let C_H := (Real.exp (-c) / (2 * Zmin) +
      2 * μ₀.real Set.univ * Real.exp (-2 * c) / Zmin ^ 2) * ∫ u, L u ^ 2 ∂μ₀
    ∀ y ∈ B, ∀ y' ∈ B,
      hellingerSq (gibbsPosterior μ₀ (fun u ↦ Φ u y)) (gibbsPosterior μ₀ (fun u ↦ Φ u y')) ≤
        C_H * dist y y' ^ 2 :=
  fun y hy y' hy' ↦ stuartBayesianPosterior_hellingerLipschitz (mul_pos hs_pos (Real.exp_pos _))
    hΦ_meas hc (fun z hz ↦ measureReal_mul_exp_neg_le_gibbsPartition
      (integrable_exp_neg_of_bddBelow (hΦ_meas z hz).aemeasurable ⟨c, hc z hz⟩) hs (hM z hz))
    hLip hL_meas hL2 y hy y' hy'

/-- **Le Cam total-variation bound**: `tvDist μ ν ≤ 2 * √(hellingerSq μ ν)`. -/
theorem tvDist_le_two_mul_sqrt_hellingerSq (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : tvDist μ ν ≤ 2 * √(hellingerSq μ ν) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (hellingerSq_nonneg μ ν), show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact (tvDist_sq_le_hellingerSq_mul_four_sub μ ν).trans (by nlinarith [hellingerSq_nonneg μ ν])

/-- **Total-variation stability of Gibbs posteriors** under Stuart's hypotheses. -/
theorem tvDist_gibbsPosterior_le [PseudoMetricSpace Y] {μ₀ : Measure X}
    [IsFiniteMeasure μ₀] [NeZero μ₀] {Φ : X → Y → ℝ} {L : X → ℝ} {B : Set Y} {c Zmin : ℝ}
    (hZmin : 0 < Zmin) (hΦ_meas : ∀ y ∈ B, AEStronglyMeasurable (fun u ↦ Φ u y) μ₀)
    (hc : ∀ y ∈ B, ∀ᵐ u ∂μ₀, c ≤ Φ u y)
    (hZ_lb : ∀ y ∈ B, Zmin ≤ gibbsPartition μ₀ (fun u ↦ Φ u y))
    (hLip : ∀ y ∈ B, ∀ y' ∈ B, ∀ᵐ u ∂μ₀, |Φ u y - Φ u y'| ≤ L u * dist y y')
    (hL_meas : AEStronglyMeasurable L μ₀) (hL2 : Integrable (fun u ↦ L u ^ 2) μ₀) :
    let C_H := (Real.exp (-c) / (2 * Zmin) +
      2 * μ₀.real Set.univ * Real.exp (-2 * c) / Zmin ^ 2) * ∫ u, L u ^ 2 ∂μ₀
    ∀ y ∈ B, ∀ y' ∈ B,
      tvDist (gibbsPosterior μ₀ (fun u ↦ Φ u y)) (gibbsPosterior μ₀ (fun u ↦ Φ u y')) ≤
        (2 * √C_H) * dist y y' := by
  intro C_H y hy y' hy'
  have : IsProbabilityMeasure (gibbsPosterior μ₀ (fun u ↦ Φ u y)) :=
    isProbabilityMeasure_gibbsPosterior_of_bddBelow (hΦ_meas y hy).aemeasurable ⟨c, hc y hy⟩
  have : IsProbabilityMeasure (gibbsPosterior μ₀ (fun u ↦ Φ u y')) :=
    isProbabilityMeasure_gibbsPosterior_of_bddBelow (hΦ_meas y' hy').aemeasurable ⟨c, hc y' hy'⟩
  have hC_nn : 0 ≤ C_H := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  refine (tvDist_le_two_mul_sqrt_hellingerSq _ _).trans ?_
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt
    (stuartBayesianPosterior_hellingerLipschitz hZmin hΦ_meas hc hZ_lb hLip hL_meas hL2
      y hy y' hy')).trans_eq (by rw [Real.sqrt_mul hC_nn, Real.sqrt_sq dist_nonneg])) zero_le_two

end StuartWellPosedness

/-! ### 2. Gaussian Misfit Potential and Cameron–Martin MAP Equivalence -/

section GaussianMAPEquivalence
variable {H₁ : Type u} {H₂ : Type v}

/-- Local data-Lipschitz bound in `y` for the canonical `gaussianMisfitPotential σ T y u` on
`closedBall 0 r` over normed spaces. -/
theorem gaussianMisfitPotential_localLip_normed
    [SeminormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [SeminormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    (T : H₁ →L[ℝ] H₂) {σ r : ℝ} (hσ : σ ≠ 0) {u : H₁} {y y' : H₂}
    (hy : ‖y‖ ≤ r) (hy' : ‖y'‖ ≤ r) :
    |gaussianMisfitPotential σ T y u - gaussianMisfitPotential σ T y' u| ≤
      ((‖T‖ * ‖u‖ + r) / σ ^ 2) * dist y y' := by
  rw [gaussianMisfitPotential_apply, gaussianMisfitPotential_apply, ← sub_div, abs_div,
    abs_of_pos (by positivity : 0 < 2 * σ ^ 2), sq_sub_sq, abs_mul]
  have h1 : ‖y - T u‖ - ‖y' - T u‖ ≤ dist y y' :=
    (norm_sub_norm_le _ _).trans_eq (by rw [dist_eq_norm]; congr 1; abel)
  have h2 : ‖y' - T u‖ - ‖y - T u‖ ≤ dist y y' :=
    (norm_sub_norm_le _ _).trans_eq (by rw [dist_comm, dist_eq_norm]; congr 1; abel)
  have hdiff : |‖y - T u‖ - ‖y' - T u‖| ≤ dist y y' := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum : |‖y - T u‖ + ‖y' - T u‖| ≤ 2 * ‖T‖ * ‖u‖ + 2 * r := by
    rw [abs_of_nonneg (by positivity)]
    linarith [T.le_opNorm u, norm_sub_le y (T u), norm_sub_le y' (T u), hy, hy']
  have hprod : |‖y - T u‖ + ‖y' - T u‖| * |‖y - T u‖ - ‖y' - T u‖| ≤
      (2 * ‖T‖ * ‖u‖ + 2 * r) * dist y y' :=
    mul_le_mul hsum hdiff (abs_nonneg _)
      (by linarith [norm_nonneg y, hy, mul_nonneg (norm_nonneg T) (norm_nonneg u)])
  exact (div_le_div_of_nonneg_right hprod (by positivity)).trans_eq (by field_simp [hσ])

variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Cameron–Martin / Gaussian MAP equivalence bridging `ProbabilityTheory.gaussianMisfitPotential`
to `tikhonovFunctional`. -/
theorem gaussianMisfitPotential_add_eq_tikhonovFunctional
    (T : H₁ →L[ℝ] H₂) {σ : ℝ} (hσ : σ ≠ 0) (α : ℝ) (y : H₂) (u : H₁) :
    gaussianMisfitPotential σ T y u + α * ‖u‖ ^ 2 =
      (2 * σ ^ 2)⁻¹ * tikhonovFunctional T (2 * σ ^ 2 * α) y u := by
  rw [gaussianMisfitPotential_apply, tikhonovFunctional_apply, norm_sub_rev y (T u)]
  have hσ2 : (2 * σ ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [hσ2]

variable [CompleteSpace H₁] [CompleteSpace H₂]

/-- Global optimality of `tikhonovSolution T (2 * σ ^ 2 * α) y` as the Gaussian/Cameron–Martin
MAP estimator. -/
theorem isMinOn_gaussianMap_tikhonovSolution (T : H₁ →L[ℝ] H₂) {σ α : ℝ}
    (hσ : σ ≠ 0) (hα : 0 < α) (y : H₂) :
    IsMinOn (fun u ↦ gaussianMisfitPotential σ T y u + α * ‖u‖ ^ 2) Set.univ
      (tikhonovSolution T (2 * σ ^ 2 * α) y) := fun z _ ↦ by
  rw [Set.mem_ofPred_eq]
  dsimp only
  rw [gaussianMisfitPotential_add_eq_tikhonovFunctional T hσ α y,
    gaussianMisfitPotential_add_eq_tikhonovFunctional T hσ α y]
  exact mul_le_mul_of_nonneg_left
    (isMinOn_tikhonovFunctional T (by positivity) y (Set.mem_univ z)) (by positivity)

/-- Existence and uniqueness of the Gaussian/Cameron–Martin MAP estimator for `σ ≠ 0` and
`α > 0`. -/
theorem existsUnique_isMinOn_gaussianMap (T : H₁ →L[ℝ] H₂) {σ α : ℝ}
    (hσ : σ ≠ 0) (hα : 0 < α) (y : H₂) :
    ∃! u : H₁, IsMinOn (fun z ↦ gaussianMisfitPotential σ T y z + α * ‖z‖ ^ 2) Set.univ u := by
  have hpos : (0 : ℝ) < (2 * σ ^ 2)⁻¹ := by positivity
  have hiff : ∀ u : H₁,
      IsMinOn (fun z ↦ gaussianMisfitPotential σ T y z + α * ‖z‖ ^ 2) Set.univ u ↔
        IsMinOn (tikhonovFunctional T (2 * σ ^ 2 * α) y) Set.univ u := fun u ↦ by
    simp only [isMinOn_iff, Set.mem_univ, forall_true_left,
      gaussianMisfitPotential_add_eq_tikhonovFunctional T hσ α y]
    exact ⟨fun h z ↦ (mul_le_mul_iff_right₀ hpos).mp (h z),
      fun h z ↦ mul_le_mul_of_nonneg_left (h z) hpos.le⟩
  simpa only [hiff] using existsUnique_isMinOn_tikhonovFunctional T (by positivity) y

/-- Lax–Milgram variational characterization using canonical `ContinuousLinearMap.tikhonovBilin`. -/
theorem existsUnique_tikhonovBilin_eq_inner (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) (y : H₂) :
    ∃! u : H₁, ∀ v : H₁, T.tikhonovBilin α u v = ⟪T.adjoint y, v⟫_ℝ :=
  IsCoercive.existsUnique_forall_eq_inner (T.isCoercive_tikhonovBilin hα) (T.adjoint y)

/-- Equivalence between solving the Lax–Milgram equation for `ContinuousLinearMap.tikhonovBilin`
and `tikhonovSolution T α y`. -/
theorem eq_tikhonovSolution_iff_forall_tikhonovBilin (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α)
    (y : H₂) (u : H₁) :
    (∀ v : H₁, T.tikhonovBilin α u v = ⟪T.adjoint y, v⟫_ℝ) ↔ u = tikhonovSolution T α y := by
  have hB := T.isCoercive_tikhonovBilin hα
  have hsol : ∀ v : H₁, T.tikhonovBilin α (tikhonovSolution T α y) v = ⟪T.adjoint y, v⟫_ℝ :=
    fun v ↦ by
      rw [ContinuousLinearMap.tikhonovBilin_apply, ← T.adjoint_inner_left, ← real_inner_smul_left,
        ← inner_add_left]
      congr 1; simpa [normalOp_apply] using normalOp_add_smul_tikhonovSolution T hα y
  exact ⟨fun hu ↦ (hB.eq_solutionOfInner hu).trans (hB.eq_solutionOfInner hsol).symm,
    fun hu v ↦ hu ▸ hsol v⟩

end GaussianMAPEquivalence

/-! ### 3. Concrete Non-Degenerate Witnesses -/

section ConcreteWitnesses

/-- **Witness 1 (`Bool` Bayesian posterior)** via `bernoulliMeasure` and canonical
`ProbabilityTheory.gibbsPosterior`. -/
private theorem witness_stuartBayes_bool :
    let μ₀ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
    let Φ : Bool → ℝ → ℝ := fun b y ↦ if b then y else 0
    let g : Bool → ℝ := fun b ↦ if b then 1 else 0
    IsProbabilityMeasure (gibbsPosterior μ₀ (fun u ↦ Φ u 0)) ∧
    IsProbabilityMeasure (gibbsPosterior μ₀ (fun u ↦ Φ u 1)) ∧
    0 < hellingerSq (gibbsPosterior μ₀ (fun u ↦ Φ u 0)) (gibbsPosterior μ₀ (fun u ↦ Φ u 1)) ∧
    0 < tvDist (gibbsPosterior μ₀ (fun u ↦ Φ u 0)) (gibbsPosterior μ₀ (fun u ↦ Φ u 1)) ∧
    (∃ C_H C_TV : ℝ, 0 < C_H ∧ 0 < C_TV ∧
      (∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ y' ∈ Set.Icc (0 : ℝ) 1,
        hellingerSq (gibbsPosterior μ₀ (fun u ↦ Φ u y)) (gibbsPosterior μ₀ (fun u ↦ Φ u y')) ≤
          C_H * dist y y' ^ 2 ∧
        tvDist (gibbsPosterior μ₀ (fun u ↦ Φ u y)) (gibbsPosterior μ₀ (fun u ↦ Φ u y')) ≤
          C_TV * dist y y') ∧
      |∫ u, g u ∂(gibbsPosterior μ₀ (fun u ↦ Φ u 0)) -
          ∫ u, g u ∂(gibbsPosterior μ₀ (fun u ↦ Φ u 1))| ≤
        2 * √(hellingerSq (gibbsPosterior μ₀ (fun u ↦ Φ u 0))
          (gibbsPosterior μ₀ (fun u ↦ Φ u 1)))) := by
  intro μ₀ Φ g; let B := Set.Icc (0 : ℝ) 1
  have h0B : (0 : ℝ) ∈ B := ⟨le_rfl, zero_le_one⟩; have h1B : (1 : ℝ) ∈ B := ⟨zero_le_one, le_rfl⟩
  have hΦ_m : ∀ y ∈ B, AEStronglyMeasurable (fun u ↦ Φ u y) μ₀ :=
    fun _ _ ↦ (Measurable.of_discrete).aestronglyMeasurable
  have hc : ∀ y ∈ B, ∀ᵐ u ∂μ₀, (0 : ℝ) ≤ Φ u y := fun y hy ↦
    ae_of_all _ fun b ↦ by dsimp [Φ]; split_ifs <;> linarith [hy.1]
  have hZ_eval : ∀ y : ℝ, gibbsPartition μ₀ (fun u ↦ Φ u y) = (1 / 2 : ℝ) * Real.exp (-y) + 1 / 2 :=
    fun y ↦ by rw [gibbsPartition_eq_integral, integral_bernoulliMeasure]; simp [Φ]; ring
  have hZ_lb : ∀ y ∈ B, (1 / 2 : ℝ) ≤ gibbsPartition μ₀ (fun u ↦ Φ u y) :=
    fun y _ ↦ by rw [hZ_eval]; linarith [Real.exp_pos (-y)]
  have hLip : ∀ y ∈ B, ∀ y' ∈ B, ∀ᵐ u ∂μ₀, |Φ u y - Φ u y'| ≤ (1 : ℝ) * dist y y' :=
    fun _ _ _ _ ↦ ae_of_all _ fun b ↦ by dsimp [Φ]; split_ifs <;> simp [Real.dist_eq, abs_nonneg]
  have hInt0 := integrable_exp_neg_of_bddBelow (hΦ_m 0 h0B).aemeasurable ⟨0, hc 0 h0B⟩
  have hInt1 := integrable_exp_neg_of_bddBelow (hΦ_m 1 h1B).aemeasurable ⟨0, hc 1 h1B⟩
  have : IsProbabilityMeasure (gibbsPosterior μ₀ (fun u ↦ Φ u 0)) :=
    isProbabilityMeasure_gibbsPosterior hInt0
  have : IsProbabilityMeasure (gibbsPosterior μ₀ (fun u ↦ Φ u 1)) :=
    isProbabilityMeasure_gibbsPosterior hInt1
  have hne : gibbsPosterior μ₀ (fun u ↦ Φ u 0) ≠ gibbsPosterior μ₀ (fun u ↦ Φ u 1) :=
    fun heq ↦ by
      have hg0 : ∫ u, g u ∂(gibbsPosterior μ₀ (fun u ↦ Φ u 0)) = 1 / 2 := by
        rw [integral_gibbsPosterior_eq g (hΦ_m 0 h0B).aemeasurable (gibbsPartition_pos hInt0),
          integral_bernoulliMeasure, hZ_eval 0]; simp [Φ, g]; norm_num
      have hg1 : ∫ u, g u ∂(gibbsPosterior μ₀ (fun u ↦ Φ u 1)) =
          Real.exp (-1) / (Real.exp (-1) + 1) := by
        rw [integral_gibbsPosterior_eq g (hΦ_m 1 h1B).aemeasurable (gibbsPartition_pos hInt1),
          integral_bernoulliMeasure, hZ_eval 1]; simp [Φ, g]
        field_simp [(by positivity : (0 : ℝ) < Real.exp (-1) + 1).ne']
      have hlt : Real.exp (-1) / (Real.exp (-1) + 1) < 1 / 2 :=
        (div_lt_div_iff₀ (by positivity) zero_lt_two).mpr
          (by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)])
      rw [heq, hg1] at hg0; linarith
  have htv_pos : 0 < tvDist (gibbsPosterior μ₀ (fun u ↦ Φ u 0))
      (gibbsPosterior μ₀ (fun u ↦ Φ u 1)) :=
    lt_of_le_of_ne tvDist_nonneg fun h ↦ hne (tvDist_eq_zero_iff.mp h.symm)
  have hH_pos : 0 < hellingerSq (gibbsPosterior μ₀ (fun u ↦ Φ u 0))
      (gibbsPosterior μ₀ (fun u ↦ Φ u 1)) := by
    by_contra hle; push Not at hle
    have htv0 := tvDist_le_two_mul_sqrt_hellingerSq (gibbsPosterior μ₀ (fun u ↦ Φ u 0))
      (gibbsPosterior μ₀ (fun u ↦ Φ u 1))
    rw [le_antisymm hle (hellingerSq_nonneg _ _), Real.sqrt_zero, mul_zero] at htv0; linarith
  let C_H := (Real.exp (-0) / (2 * (1 / 2 : ℝ)) +
    2 * μ₀.real Set.univ * Real.exp (-2 * 0) / (1 / 2 : ℝ) ^ 2) * ∫ _ : Bool, (1 : ℝ) ^ 2 ∂μ₀
  have hC_H : C_H = 9 := by
    dsimp [C_H]; simp only [neg_zero, Real.exp_zero, integral_const, smul_eq_mul, one_pow, mul_one,
      probReal_univ]; norm_num
  have hbdd := norm_integral_sub_integral_le_two_mul_hellingerDist
    (π := gibbsPosterior μ₀ (fun u ↦ Φ u 0)) (π' := gibbsPosterior μ₀ (fun u ↦ Φ u 1))
    (f := g) (M := 1) (Measurable.of_discrete).aestronglyMeasurable
    (Measurable.of_discrete).aestronglyMeasurable
    (fun b ↦ by dsimp [g]; split_ifs <;> norm_num)
  rw [Real.norm_eq_abs, hellingerDist_def] at hbdd
  refine ⟨isProbabilityMeasure_gibbsPosterior hInt0, isProbabilityMeasure_gibbsPosterior hInt1,
    hH_pos, htv_pos, C_H, 2 * √C_H, by rw [hC_H]; norm_num, by rw [hC_H]; positivity,
    fun y hy y' hy' ↦
      ⟨stuartBayesianPosterior_hellingerLipschitz (by norm_num) hΦ_m hc hZ_lb hLip
          aestronglyMeasurable_const (integrable_const _) y hy y' hy',
        tvDist_gibbsPosterior_le (by norm_num) hΦ_m hc hZ_lb hLip aestronglyMeasurable_const
          (integrable_const _) y hy y' hy'⟩, by simpa using hbdd⟩

/-- **Witness 2 (2D Gaussian MAP equivalence)** via `diagTwo 1 (1 / 2)` and
`ContinuousLinearMap.tikhonovBilin`. -/
private theorem witness_gaussianMap_2d (y : EuclideanSpace ℝ (Fin 2)) :
    let T := diagTwo 1 (1 / 2); let u := tikhonovSolution T 1 y
    IsMinOn (fun z ↦ gaussianMisfitPotential 1 T y z + (1 / 2 : ℝ) * ‖z‖ ^ 2) Set.univ u ∧
      (∀ v : EuclideanSpace ℝ (Fin 2), T.tikhonovBilin 1 u v = ⟪T.adjoint y, v⟫_ℝ) ∧
      (∃! z : EuclideanSpace ℝ (Fin 2), ∀ v : EuclideanSpace ℝ (Fin 2),
        T.tikhonovBilin 1 z v = ⟪T.adjoint y, v⟫_ℝ) := by
  intro T u
  refine ⟨?_,
    (eq_tikhonovSolution_iff_forall_tikhonovBilin T zero_lt_one y _).mpr rfl,
    existsUnique_tikhonovBilin_eq_inner T zero_lt_one y⟩
  simpa [u] using isMinOn_gaussianMap_tikhonovSolution T one_ne_zero
    (by norm_num : (0 : ℝ) < 1 / 2) y

end ConcreteWitnesses

end
end
end PaperLib.NumericalAnalysis.BrezziFETIBayesInv
