/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import PaperLib.Probability.SPDE.FeedbackMildBounds
public import PaperLib.Probability.SPDE.LipschitzMildPillar
public import PaperLib.Probability.StochasticPartialDifferentialEquation.MildSolution

import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.InformationTheory.KullbackLeibler.WeakLowerSemicontinuity
import PaperLib.Meta.Megatheorem
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.CylindricalGirsanovExp
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.CylindricalGirsanovKL
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.SingularMildBdg
import PaperLib.Probability.SPDE.CylindricalGirsanovBrownian
import PaperLib.Probability.SPDE.CylindricalGirsanovShift
import PaperLib.Probability.SPDE.FeedbackMildStability
import PaperLib.Probability.SPDE.MildMomentGronwall
import PaperLib.Probability.StochasticPartialDifferentialEquation.ConvolutionCompactness
import PaperLib.Probability.VariationalSPDE.CylindricalStop
import PaperLib.Probability.VariationalSPDE.CylindricalWiener

/-!
# Cylindrical Girsanov Relative-Entropy Reduction for Globally Lipschitz SPDEs

Proves the Da Prato–Zabczyk cylindrical Girsanov relative-entropy theorem for globally
state-Lipschitz Burgers-type semilinear SPDEs as a corollary of
`PaperLib.ProbabilityTheory.daPratoZabczyk_lipschitz_strong_wellPosedness`:

1. `PaperLib.ProbabilityTheory.isBurgersWeakMildSolution_girsanov_of_bounded_feedback`:
   any bounded `[0, T]`-supported feedback Burgers mild solution `Y_N` becomes an unperturbed
   Burgers weak mild solution under the Girsanov measure `Q_N` and shifted cylindrical Brownian
   motion `W_N`, with path-law relative entropy bounded by the quadratic feedback energy.
2. `PaperLib.ProbabilityTheory.cylindrical_girsanov_klDiv_of_strong_wellPosedness`:
   combines strong existence of truncated-feedback solutions `Y_N`, path-law uniqueness
   (`lipschitz_pathLaw_unique_of_strong_wellPosedness`), weak convergence `Y_N → Y` on
   `C([0, T], H)` (`tendsto_integral_bcf_pathLawOn_hilbertTruncFeedback`), and weak lower
   semicontinuity of KL divergence (`PaperLib.InformationTheory.klDiv_le_of_tendsto_integral_bcf`)
   to derive the full cylindrical Girsanov entropy bound.

## References

- G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge
  University Press, 2014, Chapter 10, Theorem 10.14, ISBN `978-1-107-05584-1`,
  DOI `10.1017/CBO9781107295513`.
-/

public section

noncomputable section

universe u v

open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Bounded-Feedback Mild Solutions under Girsanov Change of Measure -/

section BoundedFeedbackGirsanov

variable {H H₀ : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
  {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}

omit [CompleteSpace H] [MeasurableSpace H] in
private lemma inner_spectralSemigroupOp_basis (hev : ∀ k, 0 ≤ ev k) (k : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (x : H) :
    ⟪b.spectralSemigroupOp ev hev r x, b k⟫_ℝ = Real.exp (-ev k * r) * ⟪b k, x⟫_ℝ := by
  have h1 := b.repr_spectralSemigroupOp ev hev r x k
  rw [b.repr_apply_apply, b.repr_apply_apply, max_eq_left hr] at h1
  rw [real_inner_comm (b k) (b.spectralSemigroupOp ev hev r x)]
  exact h1

omit [CompleteSpace H] [MeasurableSpace H] in
private lemma stronglyAdapted_spectralSemigroup_integral_of_bounded {Ω : Type v}
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} (hev : ∀ k, 0 ≤ ev k)
    {g : ℝ≥0 → Ω → H} (hg_prog : ∀ R : ℝ≥0, IsStronglyProgressiveOn ℱ R g) :
    StronglyAdapted ℱ (fun t ω ↦ ∫ s in Ioo (0 : ℝ) (t : ℝ),
      b.spectralSemigroupOp ev hev ((t : ℝ) - s) (g s.toNNReal ω)) := fun t ↦ by
  have : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  let mP : MeasurableSpace (ℝ × Ω) := (inferInstance : MeasurableSpace ℝ).prod (ℱ t)
  have hg_sm : StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ t)]
      (fun p : Iic t × Ω ↦ g p.1.1 p.2) := hg_prog t t le_rfl
  let clamp : ℝ × Ω → Iic t × Ω := fun q ↦ (⟨min q.1.toNNReal t, min_le_right _ _⟩, q.2)
  have hclamp_m : @Measurable (ℝ × Ω) (Iic t × Ω) mP
      (Subtype.instMeasurableSpace.prod (ℱ t)) clamp := by
    refine Measurable.prodMk ?_ (@measurable_snd ℝ Ω _ (ℱ t))
    exact ((continuous_real_toNNReal.measurable.comp
      (@measurable_fst ℝ Ω _ (ℱ t))).min measurable_const).subtype_mk
  have hg_clamped : StronglyMeasurable[mP] (fun q : ℝ × Ω ↦ g (min q.1.toNNReal t) q.2) :=
    hg_sm.comp_measurable hclamp_m
  let f : ℝ × Ω → H := fun q ↦
    if q.1 ∈ Ioo (0 : ℝ) (t : ℝ) then
      b.spectralSemigroupOp ev hev ((t : ℝ) - q.1) (g (min q.1.toNNReal t) q.2)
    else 0
  have hf_sm : StronglyMeasurable[mP] f := by
    have hcont : Continuous (fun p : ℝ × H ↦ b.spectralSemigroupOp ev hev ((t : ℝ) - p.1) p.2) :=
      (continuous_spectralSemigroupOp_joint b ev hev).comp
        ((continuous_const.sub continuous_fst).prodMk continuous_snd)
    have hpair_sm : StronglyMeasurable[mP] (fun q : ℝ × Ω ↦ (q.1, g (min q.1.toNNReal t) q.2)) :=
      (@measurable_fst ℝ Ω _ (ℱ t)).stronglyMeasurable.prodMk hg_clamped
    have hset : @MeasurableSet (ℝ × Ω) mP {q | q.1 ∈ Ioo (0 : ℝ) (t : ℝ)} :=
      @measurable_fst ℝ Ω _ (ℱ t) _ measurableSet_Ioo
    exact StronglyMeasurable.ite hset (hcont.comp_stronglyMeasurable hpair_sm)
      stronglyMeasurable_const
  have heq : (fun ω ↦ ∫ s in Ioo (0 : ℝ) (t : ℝ),
        b.spectralSemigroupOp ev hev ((t : ℝ) - s) (g s.toNNReal ω)) =
      fun ω ↦ ∫ s, f (s, ω) ∂(volume.restrict (Ioo (0 : ℝ) (t : ℝ))) := funext fun ω ↦
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      dsimp only [f]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hs hnot,
        min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2.le)]
  change StronglyMeasurable[ℱ t] (fun ω ↦ ∫ s in Ioo (0 : ℝ) (t : ℝ),
    b.spectralSemigroupOp ev hev ((t : ℝ) - s) (g s.toNNReal ω))
  rw [heq]
  let _ : MeasurableSpace Ω := ℱ t
  exact hf_sm.integral_prod_left' (μ := volume.restrict (Ioo (0 : ℝ) (t : ℝ)))

omit [MeasurableSpace H] in
private lemma continuous_spectralSemigroup_integral_of_bounded {Ω : Type v}
    (hgap : HasSpectralSummabilityGap ev c η₀) {N : ℝ} {g : ℝ≥0 → Ω → H}
    (hg_meas : ∀ R : ℝ, 0 < R → ∀ ω,
      AEStronglyMeasurable (fun s : ℝ ↦ g s.toNNReal ω) (volume.restrict (Ioo 0 R)))
    (hg_bd : ∀ s : ℝ≥0, ∀ ω, ‖g s ω‖ ≤ N) (ω : Ω) :
    Continuous (fun t : ℝ≥0 ↦ ∫ s in Ioo (0 : ℝ) (t : ℝ),
      b.spectralSemigroupOp ev hgap.nonneg_at ((t : ℝ) - s) (g s.toNNReal ω)) := by
  have hreal_cont : ∀ R : ℝ, 0 < R → ContinuousOn (fun r : ℝ ↦ ∫ s in Ioo (0 : ℝ) r,
      b.spectralSemigroupOp ev hgap.nonneg_at (r - s) (g s.toNNReal ω)) (Icc 0 R) := fun R hR ↦ by
    have hint2 : IntegrableOn (fun s : ℝ ↦ ‖g s.toNNReal ω‖ ^ (2 : ℝ)) (Ioo 0 R) volume :=
      (integrableOn_const (C := N ^ (2 : ℝ)) (by simp)).mono'
        (rpow_aestronglyMeasurable (hg_meas R hR ω).norm 2)
        (Eventually.of_forall fun s ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact Real.rpow_le_rpow (norm_nonneg _) (hg_bd s.toNNReal ω) (by norm_num))
    have hfac := continuousOn_factorizationOp b hgap.nonneg_at hgap.tendsto_atTop (p := 2) (η := 1)
      (T := R) (lam := 0) (by norm_num) (by norm_num) le_rfl hR le_rfl (hg_meas R hR ω) hint2
    refine hfac.congr fun r _ ↦ ?_
    rw [factorizationOp_apply]; exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by simp
  rw [continuous_iff_continuousAt]
  intro t
  let R : ℝ := (t : ℝ) + 1
  have hR : 0 < R := by positivity
  have hcomp : ContinuousOn (fun u : ℝ≥0 ↦ ∫ s in Ioo (0 : ℝ) (u : ℝ),
      b.spectralSemigroupOp ev hgap.nonneg_at ((u : ℝ) - s) (g s.toNNReal ω))
      (Iio (t + 1)) := by
    refine (hreal_cont R hR).comp NNReal.continuous_coe.continuousOn fun u hu ↦ ?_
    refine ⟨u.coe_nonneg, ?_⟩
    have hu' : (u : ℝ) < (t : ℝ) + 1 := by exact_mod_cast (mem_Iio.mp hu)
    exact hu'.le
  exact hcomp.continuousAt (isOpen_Iio.mem_nhds (lt_add_one t))

/-- Under a bounded `[0, T]`-supported feedback drift `h_N := hilbertTruncFeedback T N h`, any
feedback Burgers mild solution `Y_N` becomes an unperturbed Burgers weak mild solution under the
Girsanov measure `Q_N` and shifted cylindrical Brownian motion `W_N`, with finite-horizon relative
entropy `klDiv (pathLawOn T P Y_N) (pathLawOn T Q_N Y_N)` bounded by
`(1 / 2) * C_inv ^ 2 * ∫ ω, ∫ s in Ioo 0 T, ‖h s.toNNReal ω‖ ^ 2 ∂P`. -/
theorem isBurgersWeakMildSolution_girsanov_of_bounded_feedback [BorelSpace H]
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ M_g L C_inv T : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g) (hL : 0 ≤ L) (hT : 0 < T)
    {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (e₀ j)))
    (hb : HasLinearGrowth M_g bDrift) (hF : HasLinearGrowth M_g FDrift)
    (hσ : HasLinearGrowth M_g σ)
    (hbL : IsGloballyLipschitzInState L bDrift) (hFL : IsGloballyLipschitzInState L FDrift)
    (hσL : IsGloballyLipschitzInState L σ)
    (hsymm : ∀ t > 0, ∀ x, IsSymmetricOnBasis b e₀ (σ t x))
    (hinv : IsRightInvertibleDiffusion ι σ C_inv)
    {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : ℕ → ℝ≥0 → Ω → ℝ} {x₀ : H} {X Y_N h : ℝ≥0 → Ω → H} (N : ℕ)
    (hX : IsBurgersWeakMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
      e₀ ϑ bDrift FDrift σ x₀ X)
    (hY_N : IsFeedbackBurgersMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
      e₀ ϑ bDrift FDrift σ (hilbertTruncFeedback T N h) x₀ Y_N)
    (hh_prog : IsStronglyProgressiveOn ℱ T.toNNReal h)
    (hh_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume)
    (hh_int : Integrable (fun ω ↦ ∫ s in Ioo 0 T, ‖h s.toNNReal ω‖ ^ 2) P) :
    ∃ (Q : Measure Ω) (W : ℕ → ℝ≥0 → Ω → ℝ),
      IsBurgersWeakMildSolution ℱ Q W b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
        e₀ ϑ bDrift FDrift σ x₀ Y_N ∧
      klDiv (pathLawOn T P Y_N (isFeedbackBurgersMildSolution_iff.mp hY_N).2.2.1)
        (pathLawOn T Q Y_N (isFeedbackBurgersMildSolution_iff.mp hY_N).2.2.1) ≤
        ENNReal.ofReal ((1 / 2) * C_inv ^ 2 * ∫ ω, (∫ s in Ioo 0 T, ‖h s.toNNReal ω‖ ^ 2) ∂P) := by
  have : SecondCountableTopology H := secondCountableTopology_of_hilbertBasis b
  have hgap : HasSpectralSummabilityGap ev c η₀ := (isSpectralEmbedding_iff.mp hemb).1
  let hev := hgap.nonneg_at
  have he₀_eq : ∀ k, ι (e₀ k) = b k := (isSpectralEmbedding_iff.mp hemb).2.2.2.1
  have hT_coe : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT.le
  rcases isFeedbackBurgersMildSolution_iff.mp hY_N with
    ⟨hβ, hYN_ad, hYN_cont, I_β, hIβ_conv, hmild_YN⟩
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let h_N : ℝ≥0 → Ω → H := hilbertTruncFeedback T N h
  have hN_prog_all : ∀ R : ℝ≥0, IsStronglyProgressiveOn ℱ R h_N := fun R ↦
    isStronglyProgressiveOn_hilbertTruncFeedback hT N hh_prog R
  have hN_bd_all : ∀ s : ℝ≥0, ∀ ω, ‖h_N s ω‖ ≤ (N : ℝ) := norm_hilbertTruncFeedback_le T N h
  obtain ⟨_, c_bound, σ_inv, hc0, hc1, hσ_inv_meas, hσ_inv_prop⟩ :=
    isRightInvertibleDiffusion_iff.mp hinv
  have hC_inv_nn : 0 ≤ C_inv := (hc0.trans hc1).le
  let T₀ : ℝ≥0 := T.toNNReal
  have hYN_prog : IsStronglyProgressiveOn ℱ T₀ Y_N :=
    isStronglyProgressiveOn_of_continuousOn (fun t _ ↦ hYN_ad t)
      (fun ω ↦ (hYN_cont ω).continuousOn)
  obtain ⟨hvpos_prog, hvpos_hs, hvpos_sq, hvpos_bd⟩ :=
    isStronglyProgressiveOn_rightInverse_shift hc0.le hc1.le hσ_inv_meas
      (fun t ht x ↦ (hσ_inv_prop t ht x).1) hYN_prog (hN_prog_all T₀)
      (fun s _ ω ↦ hN_bd_all s ω)
  let v_pos : ℝ≥0 → Ω → (H →L[ℝ] ℝ) := fun s ω ↦
    if 0 < s then innerSL ℝ (σ_inv (s : ℝ) (Y_N s ω) (h_N s ω)) else 0
  let v : ℝ≥0 → Ω → (H →L[ℝ] ℝ) := fun s ω ↦ -v_pos s ω
  let R_v : ℝ := C_inv * (N : ℝ)
  have hRv_nn : 0 ≤ R_v := mul_nonneg hC_inv_nn (Nat.cast_nonneg N)
  have hv_prog : IsStronglyProgressiveOn ℱ T₀ v := fun t ht ↦ (hvpos_prog t ht).neg
  have hv_hs : ∀ s ≤ T₀, ∀ ω, (v s ω).IsHilbertSchmidt := fun s hs ω ↦ (hvpos_hs s hs ω).neg
  have hv_norm_eq : ∀ s ω, (v s ω).hilbertSchmidtNorm = (v_pos s ω).hilbertSchmidtNorm :=
    fun s ω ↦ by
      dsimp only [v]
      rw [show -v_pos s ω = (-1 : ℝ) • v_pos s ω by simp,
        ContinuousLinearMap.hilbertSchmidtNorm_smul]
      simp
  have hv_bd : ∀ s ≤ T₀, ∀ ω, (v s ω).hilbertSchmidtNorm ≤ R_v := fun s hs ω ↦ by
    rw [hv_norm_eq]; exact hvpos_bd s hs ω
  have hv_sq : ∀ s ≤ T₀, ∀ ω, (v s ω).hilbertSchmidtNorm ^ 2 ≤ C_inv ^ 2 * ‖h_N s ω‖ ^ 2 :=
    fun s hs ω ↦ by
      rw [hv_norm_eq]; exact hvpos_sq s hs ω
  have hv_ioo_int : ∀ ω, IntegrableOn (fun s : ℝ ↦ (v s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Ioo (0 : ℝ) (T₀ : ℝ)) volume := fun ω ↦ by
    have hsq_prog := isStronglyProgressiveOn_hilbertSchmidtNorm_sq b hv_prog hv_hs
    have hsm : AEStronglyMeasurable (fun s : ℝ ↦ (v s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (volume.restrict (Ioo (0 : ℝ) (T₀ : ℝ))) := by
      rw [hT_coe]
      exact (isStronglyProgressiveOn_aestronglyMeasurable_prod (P := P) hsq_prog).2 ω
    refine (integrableOn_const (C := R_v ^ 2) (by simp)).mono' hsm
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
      (hv_bd s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2.le) ω) 2
  have hv_ae_int : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (v s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Icc (0 : ℝ) (T₀ : ℝ)) volume :=
    Eventually.of_forall fun ω ↦ (hv_ioo_int ω).congr_set_ae Ioo_ae_eq_Icc.symm
  have hqv_int_P : Integrable (cylindricalQuadVar v T₀ T₀) P := by
    have hsm : StronglyMeasurable (cylindricalQuadVar v T₀ T₀) :=
      (stronglyAdapted_cylindricalQuadVar b hv_prog hv_hs T₀).mono (ℱ.le T₀)
    refine Integrable.of_bound hsm.aestronglyMeasurable (R_v ^ 2 * (T₀ : ℝ))
      (Eventually.of_forall fun ω ↦ ?_)
    rw [cylindricalQuadVar_apply, min_self]
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)]
    have hmono := setIntegral_mono_on (hv_ioo_int ω)
      (integrableOn_const (C := R_v ^ 2) (by simp)) measurableSet_Ioo fun s hs ↦
        pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
          (hv_bd s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2.le) ω) 2
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal T₀.coe_nonneg, mul_comm] at hmono
    exact hmono
  have hv_int_P : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) (T₀ : ℝ),
      (v s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
    have heq : (fun ω ↦ ∫ s in Icc (0 : ℝ) (T₀ : ℝ), (v s.toNNReal ω).hilbertSchmidtNorm ^ 2) =
        cylindricalQuadVar v T₀ T₀ := funext fun ω ↦ by
      rw [cylindricalQuadVar_apply, min_self, Measure.restrict_congr_set Ioo_ae_eq_Icc]
    rw [heq]; exact hqv_int_P
  obtain ⟨M_v, hMv, _, _, hMv_stop⟩ :=
    hβ.exists_isCylindricalHSWienerIntegral b T₀ hv_prog hv_hs hv_ae_int hv_int_P
  let E := cylindricalStochasticExp M_v v T₀
  let Q := P.withDensity (fun ω ↦ ENNReal.ofReal (E T₀ ω))
  let W : ℕ → ℝ≥0 → Ω → ℝ := fun k t ω ↦
    β k t ω - ∫ s in Ioc 0 (min t T₀), v s ω (b k) ∂nnvolume
  obtain ⟨hW, hQP, _⟩ :=
    isNormalCylindricalBrownian_girsanovDrift_of_hsNorm_le hβ b T₀ hRv_nn hv_bd hMv hMv_stop
  let _ : IsProbabilityMeasure Q := hW.isProbabilityMeasure
  obtain ⟨hE_int, _, _, hE_lp⟩ :=
    martingale_cylindricalStochasticExp_of_hsNorm_le hβ b T₀ hRv_nn hv_bd hMv hMv_stop
  have hE_memLp2 : MemLp (E T₀) 2 P := by
    have h2 := (hE_lp (p := 2) (by norm_num) T₀).1
    rwa [ENNReal.ofReal_ofNat] at h2
  have hE_pos : ∀ ω, 0 < E T₀ ω := fun ω ↦ cylindricalStochasticExp_pos _ _ _ _ _
  have hE_aem : AEMeasurable (fun ω ↦ ENNReal.ofReal (E T₀ ω)) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hE_int T₀).aestronglyMeasurable.aemeasurable
  have hE_ne_top : ∀ᵐ ω ∂P, ENNReal.ofReal (E T₀ ω) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  -- Shifted stochastic convolution I_W = I_β + ∫₀^t S(t - s) h_N(s) ds
  let D_h : ℝ≥0 → Ω → H := fun t ω ↦ ∫ s in Ioo (0 : ℝ) (t : ℝ),
    b.spectralSemigroupOp ev hev ((t : ℝ) - s) (h_N s.toNNReal ω)
  let I_W : ℝ≥0 → Ω → H := fun t ω ↦ I_β t ω + D_h t ω
  have hDh_ad : StronglyAdapted ℱ D_h :=
    stronglyAdapted_spectralSemigroup_integral_of_bounded hev hN_prog_all
  have hDh_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ D_h t ω) :=
    continuous_spectralSemigroup_integral_of_bounded hgap
      (fun R _ ω ↦ (isStronglyProgressiveOn_aestronglyMeasurable_prod (P := P)
        (hN_prog_all R.toNNReal)).2 ω) hN_bd_all
  have hIW_ad : StronglyAdapted ℱ I_W := fun t ↦
    ((isMildStochasticConv_iff.mp hIβ_conv).1 t).add (hDh_ad t)
  have hIW_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ I_W t ω) := fun ω ↦
    ((isMildStochasticConv_iff.mp hIβ_conv).2.1 ω).add (hDh_cont ω)
  have hIW_zero : ∀ ω, I_W 0 ω = 0 := fun ω ↦ by
    dsimp only [I_W, D_h]
    rw [(isMildStochasticConv_iff.mp hIβ_conv).2.2.1 ω, NNReal.coe_zero, Ioo_self,
      Measure.restrict_empty, integral_zero_measure, add_zero]
  -- Check coordinatewise Girsanov shift for I_W
  have hIW_coord : ∀ (u : ℝ≥0) (k : ℕ), ∃ JW : ℝ≥0 → Ω → ℝ,
      IsCylindricalHSWienerIntegral ℱ Q W b u
        (fun s ω ↦ Real.exp (-(ev k + 0) * ((u : ℝ) - (s : ℝ))) •
          innerSL ℝ (σ (s : ℝ) (Y_N s ω) (e₀ k))) JW ∧
      (∀ᵐ ω ∂Q, ⟪I_W u ω, b k⟫_ℝ = JW u ω) := fun u k ↦ by
    obtain ⟨Jβ, hJβ, hIβ_eq⟩ := (isMildStochasticConv_iff.mp hIβ_conv).2.2.2 u k
    let A : ℝ≥0 → Ω → (H →L[ℝ] ℝ) := fun s ω ↦
      Real.exp (-(ev k + 0) * ((u : ℝ) - (s : ℝ))) • innerSL ℝ (σ (s : ℝ) (Y_N s ω) (e₀ k))
    -- Q-integrability of ∫_0^u ‖A s ω‖_HS^2 via L^4 moment of Y_N and L^2 of E T₀
    have hA_intQ : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) (u : ℝ),
        (A s.toNNReal ω).hilbertSchmidtNorm ^ 2) Q := by
      rw [integrable_withDensity_iff_integrable_smul₀' hE_aem hE_ne_top]
      let Tu : ℝ := max (u : ℝ) T
      have hTu_pos : 0 < Tu := hT.trans_le (le_max_right _ _)
      have hu_le_Tu : (u : ℝ) ≤ Tu := le_max_left _ _
      have hTu_coe : (Tu.toNNReal : ℝ) = Tu := Real.coe_toNNReal Tu hTu_pos.le
      let p : ℝ := max 4 (max (2 / η₀) (1 / (1 - ϑ)) + 1)
      have hp_gt : max (2 / η₀) (1 / (1 - ϑ)) < p :=
        lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hp_ge4 : 4 ≤ p := le_max_left _ _
      have hYN_p := integrable_sup_rpow_of_bounded_feedback hemb hϑ hM hL hTu_pos hp_gt
        (Nat.cast_nonneg N) hb_meas hF_meas hσ_meas hb hF hσ hbL hFL hσL hsymm hX hY_N
        (hN_prog_all Tu.toNNReal) (fun s _ ω ↦ hN_bd_all s ω)
      let S_u : Ω → ℝ := fun ω ↦ sSup ((fun r : ℝ≥0 ↦ ‖Y_N r ω‖) '' Iic Tu.toNNReal)
      have hS_nn : ∀ ω, 0 ≤ S_u ω := fun ω ↦ (norm_nonneg (Y_N 0 ω)).trans (le_csSup
        (((isCompact_Iic_nnreal _).image (hYN_cont ω).norm).bddAbove) ⟨0, mem_Iic.mpr bot_le, rfl⟩)
      have hS4_int : Integrable (fun ω ↦ S_u ω ^ (4 : ℝ)) P := by
        refine ((integrable_const (1 : ℝ)).add hYN_p).mono'
          ((rpow_aestronglyMeasurable hYN_p.aestronglyMeasurable (4 / p)).congr
            (Eventually.of_forall fun ω ↦ by
              dsimp only
              rw [← Real.rpow_mul (hS_nn ω), mul_div_cancel₀ 4 (by linarith : p ≠ 0)]))
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hS_nn ω) 4)]
        by_cases h1 : S_u ω ≤ 1
        · have hle1 : S_u ω ^ (4 : ℝ) ≤ 1 := Real.rpow_le_one (hS_nn ω) h1 (by norm_num)
          have hnn : 0 ≤ S_u ω ^ p := Real.rpow_nonneg (hS_nn ω) p
          dsimp only [Pi.add_apply]; linarith
        · push Not at h1
          have hle : S_u ω ^ (4 : ℝ) ≤ S_u ω ^ p := Real.rpow_le_rpow_of_exponent_le h1.le hp_ge4
          dsimp only [Pi.add_apply]; linarith
      let K_A : ℝ := (u : ℝ) * (2 * (M_g * ‖e₀ k‖) ^ 2)
      have hKA_nn : 0 ≤ K_A := by positivity
      have hA_sm : StronglyMeasurable (fun ω ↦ ∫ s in Icc (0 : ℝ) (u : ℝ),
          (A s.toNNReal ω).hilbertSchmidtNorm ^ 2) := by
        have heq : (fun ω ↦ ∫ s in Icc (0 : ℝ) (u : ℝ), (A s.toNNReal ω).hilbertSchmidtNorm ^ 2) =
            cylindricalQuadVar A u u := funext fun ω ↦ by
          rw [cylindricalQuadVar_apply, min_self, Measure.restrict_congr_set Ioo_ae_eq_Icc]
        rw [heq]
        exact (stronglyAdapted_cylindricalQuadVar b hJβ.isStronglyProgressiveOn
          (fun _ hs ↦ hJβ.isHilbertSchmidt hs) u).mono (ℱ.le u)
      have hA_bound : ∀ᵐ ω ∂P, ‖∫ s in Icc (0 : ℝ) (u : ℝ),
          (A s.toNNReal ω).hilbertSchmidtNorm ^ 2‖ ≤ K_A * (1 + S_u ω ^ 2) :=
        hJβ.ae_integrableOn_hilbertSchmidtNorm_sq.mono fun ω hω_int ↦ by
          have hω_ioo := hω_int.congr_set_ae Ioo_ae_eq_Icc
          rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
          rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)]
          have hpt : ∀ s ∈ Ioo (0 : ℝ) (u : ℝ),
              (A s.toNNReal ω).hilbertSchmidtNorm ^ 2 ≤
                2 * (M_g * ‖e₀ k‖) ^ 2 * (1 + S_u ω ^ 2) := fun s hs ↦ by
            have hsc : (A s.toNNReal ω).hilbertSchmidtNorm ≤
                M_g * ‖e₀ k‖ * (1 + S_u ω) := by
              dsimp only [A]
              rw [ContinuousLinearMap.hilbertSchmidtNorm_smul,
                Real.norm_of_nonneg (Real.exp_nonneg _), hilbertSchmidtNorm_innerSL]
              have hexp : Real.exp (-(ev k + 0) * ((u : ℝ) - (s.toNNReal : ℝ))) ≤ 1 := by
                rw [Real.exp_le_one_iff, add_zero]
                have hle : (s.toNNReal : ℝ) ≤ (u : ℝ) := by
                  rw [Real.coe_toNNReal s hs.1.le]; exact hs.2.le
                nlinarith [hev k]
              have hsig : ‖σ (s.toNNReal : ℝ) (Y_N s.toNNReal ω) (e₀ k)‖ ≤
                  M_g * (1 + S_u ω) * ‖e₀ k‖ := by
                have h1 := ContinuousLinearMap.le_opNorm (σ (s.toNNReal : ℝ) (Y_N s.toNNReal ω))
                  (e₀ k)
                have hs0 : 0 < (s.toNNReal : ℝ) := by
                  rw [Real.coe_toNNReal s hs.1.le]; exact hs.1
                have h2 : ‖σ (s.toNNReal : ℝ) (Y_N s.toNNReal ω)‖ ≤
                    M_g * (1 + ‖Y_N s.toNNReal ω‖) :=
                  (hasLinearGrowth_iff.mp hσ).2 _ hs0 _
                have h3 : ‖Y_N s.toNNReal ω‖ ≤ S_u ω := by
                  refine le_csSup (((isCompact_Iic_nnreal _).image (hYN_cont ω).norm).bddAbove)
                    ⟨s.toNNReal, mem_Iic.mpr (Real.toNNReal_le_iff_le_coe.mpr
                      (by rw [hTu_coe]; exact hs.2.le.trans hu_le_Tu)), rfl⟩
                exact h1.trans (mul_le_mul_of_nonneg_right
                  (h2.trans (mul_le_mul_of_nonneg_left (add_le_add_right h3 1) hM.le))
                  (norm_nonneg _))
              calc Real.exp (-(ev k + 0) * ((u : ℝ) - (s.toNNReal : ℝ))) *
                    ‖σ (s.toNNReal : ℝ) (Y_N s.toNNReal ω) (e₀ k)‖
                  ≤ 1 * (M_g * (1 + S_u ω) * ‖e₀ k‖) :=
                    mul_le_mul hexp hsig (norm_nonneg _) zero_le_one
                _ = M_g * ‖e₀ k‖ * (1 + S_u ω) := by ring
            have hsq := pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) hsc 2
            calc (A s.toNNReal ω).hilbertSchmidtNorm ^ 2
                ≤ (M_g * ‖e₀ k‖ * (1 + S_u ω)) ^ 2 := hsq
              _ = (M_g * ‖e₀ k‖) ^ 2 * (1 + S_u ω) ^ 2 := by ring
              _ ≤ (M_g * ‖e₀ k‖) ^ 2 * (2 * (1 + S_u ω ^ 2)) :=
                  mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (S_u ω - 1)]) (sq_nonneg _)
              _ = 2 * (M_g * ‖e₀ k‖) ^ 2 * (1 + S_u ω ^ 2) := by ring
          have hmono := setIntegral_mono_on hω_ioo
            (integrableOn_const (C := 2 * (M_g * ‖e₀ k‖) ^ 2 * (1 + S_u ω ^ 2))
              (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo hpt
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal u.coe_nonneg] at hmono
          exact hmono.trans_eq (by dsimp [K_A]; ring)
      have hA_memLp2 : MemLp (fun ω ↦ ∫ s in Icc (0 : ℝ) (u : ℝ),
          (A s.toNNReal ω).hilbertSchmidtNorm ^ 2) 2 P := by
        rw [memLp_two_iff_integrable_sq hA_sm.aestronglyMeasurable]
        have hdom : Integrable (fun ω ↦ K_A ^ 2 * (2 * (1 + S_u ω ^ (4 : ℝ)))) P :=
          (((integrable_const (1 : ℝ)).add hS4_int).const_mul 2).const_mul (K_A ^ 2)
        refine hdom.mono' (hA_sm.aestronglyMeasurable.pow 2) (hA_bound.mono fun ω hω ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hsq : (∫ s in Icc (0 : ℝ) (u : ℝ), (A s.toNNReal ω).hilbertSchmidtNorm ^ 2) ^ 2 ≤
            (K_A * (1 + S_u ω ^ 2)) ^ 2 := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) hω 2
          simpa only [Real.norm_eq_abs, sq_abs] using h1
        have hpow4 : (S_u ω ^ 2) ^ 2 = S_u ω ^ (4 : ℝ) := by
          rw [← Real.rpow_natCast (S_u ω) 2, ← Real.rpow_natCast _ 2,
            ← Real.rpow_mul (hS_nn ω)]; norm_num
        calc (∫ s in Icc (0 : ℝ) (u : ℝ), (A s.toNNReal ω).hilbertSchmidtNorm ^ 2) ^ 2
            ≤ (K_A * (1 + S_u ω ^ 2)) ^ 2 := hsq
          _ = K_A ^ 2 * (1 + S_u ω ^ 2) ^ 2 := by ring
          _ ≤ K_A ^ 2 * (2 * (1 + (S_u ω ^ 2) ^ 2)) :=
              mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (S_u ω ^ 2 - 1)]) (sq_nonneg _)
          _ = K_A ^ 2 * (2 * (1 + S_u ω ^ (4 : ℝ))) := by rw [hpow4]
      refine (hE_memLp2.integrable_mul hA_memLp2).congr (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [Pi.mul_apply, smul_eq_mul, ENNReal.toReal_ofReal (hE_pos ω).le]
    obtain ⟨JW, hJW, hJW_shift⟩ := exists_isCylindricalHSWienerIntegral_girsanov_shift hβ b T₀ u
      hRv_nn hv_bd hMv hMv_stop hJβ hA_intQ
    refine ⟨JW, hJW, ?_⟩
    filter_upwards [hQP hIβ_eq, hJW_shift] with ω hIβ_ω hsh_ω
    rw [hsh_ω, ← hIβ_ω]
    dsimp only [I_W]
    rw [inner_add_left]
    -- Show -∫_{Icc 0 (min u T₀)} ⟨A_s, v_s⟩_HS = ⟪D_h u ω, b k⟫_ℝ
    have hDh_int : IntegrableOn (fun s : ℝ ↦
        b.spectralSemigroupOp ev hev ((u : ℝ) - s) (h_N s.toNNReal ω))
        (Ioo (0 : ℝ) (u : ℝ)) volume := by
      have hsm_u : AEStronglyMeasurable (fun s : ℝ ↦ h_N s.toNNReal ω)
          (volume.restrict (Ioo (0 : ℝ) (u : ℝ))) :=
        (isStronglyProgressiveOn_aestronglyMeasurable_prod (P := P) (T := (u : ℝ))
          (by simpa only [Real.toNNReal_coe] using hN_prog_all u)).2 ω
      have hcont : Continuous (fun p : ℝ × H ↦
          b.spectralSemigroupOp ev hev ((u : ℝ) - p.1) p.2) :=
        (continuous_spectralSemigroupOp_joint b ev hev).comp
          ((continuous_const.sub continuous_fst).prodMk continuous_snd)
      have hsm_sg : AEStronglyMeasurable (fun s : ℝ ↦
          b.spectralSemigroupOp ev hev ((u : ℝ) - s) (h_N s.toNNReal ω))
          (volume.restrict (Ioo (0 : ℝ) (u : ℝ))) :=
        hcont.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hsm_u)
      refine (integrableOn_const (C := (N : ℝ)) (by simp)).mono' hsm_sg
        ((ae_restrict_mem measurableSet_Ioo).mono fun s _ ↦ ?_)
      exact (((b.spectralSemigroupOp ev hev ((u : ℝ) - s)).le_opNorm (h_N s.toNNReal ω)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (b.norm_spectralSemigroupOp_le_one ev hev _))).trans
        (hN_bd_all s.toNNReal ω)
    have hDh_inner : ⟪D_h u ω, b k⟫_ℝ = ∫ s in Ioo (0 : ℝ) (u : ℝ),
        ⟪b.spectralSemigroupOp ev hev ((u : ℝ) - s) (h_N s.toNNReal ω), b k⟫_ℝ := by
      have h := (innerSL ℝ (b k)).integral_comp_comm hDh_int
      have h1 : ⟪b k, D_h u ω⟫_ℝ = ∫ s in Ioo (0 : ℝ) (u : ℝ),
          ⟪b k, b.spectralSemigroupOp ev hev ((u : ℝ) - s) (h_N s.toNNReal ω)⟫_ℝ := by
        simpa only [innerSL_apply_apply] using h.symm
      rw [real_inner_comm (b k) (D_h u ω), h1]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ real_inner_comm _ _
    have hDh_cut : ∫ s in Ioo (0 : ℝ) (u : ℝ),
        ⟪b.spectralSemigroupOp ev hev ((u : ℝ) - s) (h_N s.toNNReal ω), b k⟫_ℝ =
        ∫ s in Ioo (0 : ℝ) ((min u T₀ : ℝ≥0) : ℝ),
        ⟪b.spectralSemigroupOp ev hev ((u : ℝ) - s) (h_N s.toNNReal ω), b k⟫_ℝ := by
      have hsub : Ioo (0 : ℝ) ((min u T₀ : ℝ≥0) : ℝ) ⊆ Ioo (0 : ℝ) (u : ℝ) :=
        Ioo_subset_Ioo_right (NNReal.coe_le_coe.mpr (min_le_left u T₀))
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet
        hsub ?_
      have hne : ∀ᵐ s : ℝ ∂volume, s ≠ T := by
        rw [ae_iff]; simp
      filter_upwards [hne] with s hs_ne hs
      have hnot : ¬ s < ((min u T₀ : ℝ≥0) : ℝ) := fun hlt ↦ hs.2 ⟨hs.1.1, hlt⟩
      have hmin_le : min (u : ℝ) T ≤ s := by
        rw [← hT_coe, ← NNReal.coe_min]; exact not_lt.mp hnot
      have hT_le_s : T ≤ s := by
        rcases min_cases (u : ℝ) T with ⟨h1, _⟩ | ⟨h2, _⟩
        · linarith [hs.1.2]
        · linarith
      have hs_gt : T < (s.toNNReal : ℝ) := by
        rw [Real.coe_toNNReal s hs.1.1.le]
        exact lt_of_le_of_ne hT_le_s hs_ne.symm
      dsimp only [h_N]
      rw [hilbertTruncFeedback_eq_zero_of_gt T N h hs_gt ω, map_zero, inner_zero_left]
    have hdrift_eq : -∫ s in Icc (0 : ℝ) ((min u T₀ : ℝ≥0) : ℝ),
        (A s.toNNReal ω).hilbertSchmidtInner (v s.toNNReal ω) =
        ∫ s in Ioo (0 : ℝ) ((min u T₀ : ℝ≥0) : ℝ),
          ⟪b.spectralSemigroupOp ev hev ((u : ℝ) - s) (h_N s.toNNReal ω), b k⟫_ℝ := by
      rw [← integral_neg, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hs_pos : 0 < s := hs.1
      have hs_le_u : (s.toNNReal : ℝ) ≤ (u : ℝ) := by
        rw [Real.coe_toNNReal s hs_pos.le]
        exact hs.2.le.trans (NNReal.coe_le_coe.mpr (min_le_left u T₀))
      have hs_le_T₀ : s.toNNReal ≤ T₀ :=
        (Real.toNNReal_le_iff_le_coe.mpr hs.2.le).trans (min_le_right u T₀)
      have hs_nn_pos : (0 : ℝ≥0) < s.toNNReal := Real.toNNReal_pos.mpr hs_pos
      have hs_coe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs_pos.le
      rw [ContinuousLinearMap.hilbertSchmidtInner_eq_tsum
        (hJβ.isHilbertSchmidt
          ((Real.toNNReal_le_iff_le_coe.mpr hs.2.le).trans (min_le_left u T₀)) ω)
        (hv_hs s.toNNReal hs_le_T₀ ω) b]
      have hterm : (fun j : ℕ ↦ ⟪(A s.toNNReal ω) (b j), (v s.toNNReal ω) (b j)⟫_ℝ) =
          fun j : ℕ ↦ -(Real.exp (-ev k * ((u : ℝ) - s)) *
            (⟪σ s (Y_N s.toNNReal ω) (e₀ j), b k⟫_ℝ *
              (innerSL ℝ (σ_inv s (Y_N s.toNNReal ω) (h_N s.toNNReal ω))) (b j))) := by
        ext j
        dsimp only [A, v, v_pos]
        rw [RCLike.inner_apply, conj_trivial,
          ite_eq_left_iff.mpr (fun hnot ↦ absurd hs_nn_pos hnot),
          hs_coe, add_zero, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          FunLike.coe_neg, Pi.neg_apply, innerSL_apply_apply, innerSL_apply_apply,
          real_inner_comm (b j) (σ s (Y_N s.toNNReal ω) (e₀ k)),
          (isSymmetricOnBasis_iff.mp (hsymm s hs_pos (Y_N s.toNNReal ω))) j k]
        ring
      change -∑' j : ℕ, ⟪(A s.toNNReal ω) (b j), (v s.toNNReal ω) (b j)⟫_ℝ = _
      rw [hterm, tsum_neg, neg_neg, tsum_mul_left,
        isRightInvertibleDiffusion_tsum_inner_eq b he₀_eq
          (hsymm s hs_pos (Y_N s.toNNReal ω)) (hσ_inv_prop s hs_pos (Y_N s.toNNReal ω)).2 k,
        ← inner_spectralSemigroupOp_basis hev k (sub_nonneg.mpr (hs_coe ▸ hs_le_u))]
    rw [hDh_inner, hDh_cut, ← hdrift_eq, sub_eq_add_neg]
  have hIW_conv : IsMildStochasticConv ℱ Q W b ev e₀ 0 (fun s ω ↦ σ (s : ℝ) (Y_N s ω)) I_W :=
    isMildStochasticConv_iff.mpr ⟨hIW_ad, hIW_cont, hIW_zero, hIW_coord⟩
  -- Verify Y_N is a Burgers weak mild solution under (ℱ, Q, W)
  have hYN_weak : IsBurgersWeakMildSolution ℱ Q W b ev hev e₀ ϑ bDrift FDrift σ x₀ Y_N := by
    rw [isBurgersWeakMildSolution_iff]
    refine ⟨hW, hYN_ad, hYN_cont, I_W, hIW_conv, fun t ↦ ?_⟩
    filter_upwards [hQP (hmild_YN t)] with ω hω
    have hb_int : IntegrableOn (fun s : ℝ ↦
        b.spectralSemigroupOp ev hev ((t : ℝ) - s) (bDrift s (Y_N s.toNNReal ω)))
        (Ioo (0 : ℝ) (t : ℝ)) volume := by
      obtain ⟨R₀, hR₀⟩ := ((isCompact_Iic_nnreal t).image (hYN_cont ω).norm).bddAbove
      let R : ℝ := max R₀ 0
      have hY_meas_s : Measurable (fun s : ℝ ↦ Y_N s.toNNReal ω) :=
        (hYN_cont ω).measurable.comp continuous_real_toNNReal.measurable
      have hb_m : AEStronglyMeasurable (fun s : ℝ ↦ bDrift s (Y_N s.toNNReal ω))
          (volume.restrict (Ioo (0 : ℝ) (t : ℝ))) :=
        (hb_meas.comp (measurable_id.prodMk hY_meas_s)).aestronglyMeasurable
      have hcont : Continuous (fun p : ℝ × H ↦
          b.spectralSemigroupOp ev hev ((t : ℝ) - p.1) p.2) :=
        (continuous_spectralSemigroupOp_joint b ev hev).comp
          ((continuous_const.sub continuous_fst).prodMk continuous_snd)
      refine (integrableOn_const (C := M_g * (1 + R)) (by simp)).mono'
        (hcont.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hb_m))
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
      have hY_le : ‖Y_N s.toNNReal ω‖ ≤ R := (hR₀ ⟨s.toNNReal, mem_Iic.mpr
        (Real.toNNReal_le_iff_le_coe.mpr hs.2.le), rfl⟩).trans (le_max_left _ _)
      exact (((b.spectralSemigroupOp ev hev ((t : ℝ) - s)).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (b.norm_spectralSemigroupOp_le_one ev hev _))).trans
        (((hasLinearGrowth_iff.mp hb).2 s hs.1 _).trans
          (mul_le_mul_of_nonneg_left (add_le_add_right hY_le 1) hM.le))
    have hh_int_t : IntegrableOn (fun s : ℝ ↦
        b.spectralSemigroupOp ev hev ((t : ℝ) - s) (h_N s.toNNReal ω))
        (Ioo (0 : ℝ) (t : ℝ)) volume := by
      have hsm_h := (isStronglyProgressiveOn_aestronglyMeasurable_prod (P := P) (T := (t : ℝ))
        (by simpa only [Real.toNNReal_coe] using hN_prog_all t)).2 ω
      have hcont : Continuous (fun p : ℝ × H ↦
          b.spectralSemigroupOp ev hev ((t : ℝ) - p.1) p.2) :=
        (continuous_spectralSemigroupOp_joint b ev hev).comp
          ((continuous_const.sub continuous_fst).prodMk continuous_snd)
      refine (integrableOn_const (C := (N : ℝ)) (by simp)).mono'
        (hcont.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hsm_h))
        ((ae_restrict_mem measurableSet_Ioo).mono fun s _ ↦
          (((b.spectralSemigroupOp ev hev ((t : ℝ) - s)).le_opNorm _).trans
            (mul_le_of_le_one_left (norm_nonneg _)
              (b.norm_spectralSemigroupOp_le_one ev hev _))).trans (hN_bd_all s.toNNReal ω))
    have hsplit : (∫ s in Ioo (0 : ℝ) (t : ℝ),
        b.spectralSemigroupOp ev hev ((t : ℝ) - s)
          (bDrift s (Y_N s.toNNReal ω) + h_N s.toNNReal ω)) =
        (∫ s in Ioo (0 : ℝ) (t : ℝ),
          b.spectralSemigroupOp ev hev ((t : ℝ) - s) (bDrift s (Y_N s.toNNReal ω))) +
        D_h t ω := by
      dsimp only [D_h]
      simp_rw [map_add]
      exact integral_add hb_int hh_int_t
    rw [hω, hsplit]
    dsimp only [I_W]
    abel
  -- Relative entropy bound via data processing
  have hdpi : klDiv (pathLawOn T P Y_N hYN_cont) (pathLawOn T Q Y_N hYN_cont) ≤ klDiv P Q := by
    have hY_path : Measurable (fun ω ↦ (⟨fun t ↦ Y_N t ω, hYN_cont ω⟩ : C(ℝ≥0, H))) :=
      ContinuousMap.measurable_iff_eval.mpr fun t ↦ ((hYN_ad t).mono (ℱ.le t)).measurable
    let _ : IsProbabilityMeasure (P.map (fun ω ↦ (⟨fun t ↦ Y_N t ω, hYN_cont ω⟩ : C(ℝ≥0, H)))) :=
      (Measure.isProbabilityMeasure_map_iff hY_path.aemeasurable).mpr inferInstance
    let _ : IsProbabilityMeasure (Q.map (fun ω ↦ (⟨fun t ↦ Y_N t ω, hYN_cont ω⟩ : C(ℝ≥0, H)))) :=
      (Measure.isProbabilityMeasure_map_iff hY_path.aemeasurable).mpr inferInstance
    rw [pathLawOn_def, pathLawOn_def, pathLaw_def, pathLaw_def]
    exact (InformationTheory.klDiv_map_le _ _ (continuous_pathRestrict T).measurable).trans
      (InformationTheory.klDiv_map_le P Q hY_path)
  have hkl_eq := (klDiv_self_girsanovMeasure_eq hβ b T₀ hRv_nn hv_bd hMv hMv_stop).2
  have hqv_le : ∫ ω, cylindricalQuadVar v T₀ T₀ ω ∂P ≤
      C_inv ^ 2 * ∫ ω, (∫ s in Ioo (0 : ℝ) T, ‖h s.toNNReal ω‖ ^ 2) ∂P := by
    have hN_sq := integrable_hilbertTruncFeedback_sq (P := P) hT N hh_prog
    rw [← integral_const_mul]
    refine integral_mono_ae hqv_int_P (hh_int.const_mul (C_inv ^ 2)) ?_
    filter_upwards [hN_sq.1, hh_ae] with ω hωN hω_int
    rw [cylindricalQuadVar_apply, min_self, hT_coe]
    have hqv_le_N : ∫ s in Ioo (0 : ℝ) T, (v s.toNNReal ω).hilbertSchmidtNorm ^ 2 ≤
        C_inv ^ 2 * ∫ s in Ioo (0 : ℝ) T, ‖h_N s.toNNReal ω‖ ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hT_coe ▸ hv_ioo_int ω)
        (hωN.const_mul (C_inv ^ 2)) measurableSet_Ioo fun s hs ↦
          hv_sq s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (by rw [hT_coe]; exact hs.2.le)) ω
    exact hqv_le_N.trans (mul_le_mul_of_nonneg_left
      (setIntegral_mono_on hωN hω_int measurableSet_Ioo fun s _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_hilbertTruncFeedback_le_norm T N h _ _) 2)
      (sq_nonneg C_inv))
  refine ⟨Q, W, hYN_weak, hdpi.trans (hkl_eq.le.trans (ENNReal.ofReal_le_ofReal ?_))⟩
  linarith [mul_le_mul_of_nonneg_left hqv_le (show (0 : ℝ) ≤ 1 / 2 by norm_num)]

end BoundedFeedbackGirsanov

/-! ### 3. Cylindrical Girsanov Relative-Entropy Corollary -/

section CylindricalGirsanovCorollary

variable {H H₀ : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
  {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}

/-- **Da Prato–Zabczyk Cylindrical Girsanov Relative-Entropy Theorem** (Da Prato & Zabczyk,
*Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge Univ. Press, 2014, Thm. 10.14,
DOI `10.1017/CBO9781107295513`), proved as a corollary of
`daPratoZabczyk_lipschitz_strong_wellPosedness`. -/
@[megatheorem_corollary]
theorem cylindrical_girsanov_klDiv_of_strong_wellPosedness [BorelSpace H] [CompleteSpace H₀]
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ M_g L C_inv : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g) (hL : 0 ≤ L)
    {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (e₀ j)))
    (hb : HasLinearGrowth M_g bDrift) (hF : HasLinearGrowth M_g FDrift)
    (hσ : HasLinearGrowth M_g σ)
    (hbL : IsGloballyLipschitzInState L bDrift) (hFL : IsGloballyLipschitzInState L FDrift)
    (hσL : IsGloballyLipschitzInState L σ)
    (hsymm : ∀ t > 0, ∀ x, IsSymmetricOnBasis b e₀ (σ t x))
    (hinv : IsRightInvertibleDiffusion ι σ C_inv)
    {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : ℕ → ℝ≥0 → Ω → ℝ} {x₀ : H} {X Y h : ℝ≥0 → Ω → H} {T : ℝ} (hT : 0 < T)
    (hX : IsBurgersWeakMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
      e₀ ϑ bDrift FDrift σ x₀ X)
    (hY : IsFeedbackBurgersMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
      e₀ ϑ bDrift FDrift σ h x₀ Y)
    (hh_prog : IsStronglyProgressiveOn ℱ T.toNNReal h)
    (hh_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume)
    (hh_int : Integrable (fun ω ↦ ∫ s in Ioo 0 T, ‖h s.toNNReal ω‖ ^ 2) P) :
    klDiv (pathLawOn T P Y (isFeedbackBurgersMildSolution_iff.mp hY).2.2.1)
      (pathLawOn T P X (isBurgersWeakMildSolution_iff.mp hX).2.2.1) ≤
      ENNReal.ofReal ((1 / 2) * C_inv ^ 2 * ∫ ω, (∫ s in Ioo 0 T, ‖h s.toNNReal ω‖ ^ 2) ∂P) := by
  have : SecondCountableTopology H := secondCountableTopology_of_hilbertBasis b
  have hβ := (isBurgersWeakMildSolution_iff.mp hX).1
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  -- Construct truncated-feedback solutions Y_N via daPratoZabczyk_lipschitz_strong_wellPosedness
  obtain ⟨_, _, hswp⟩ := daPratoZabczyk_lipschitz_strong_wellPosedness.{u, v} hemb hϑ hM hL
    hb_meas hF_meas hσ_meas hb hF hσ hbL hFL hσL hsymm x₀
  let p_ex : ℝ := max (2 / η₀) (1 / (1 - ϑ)) + 1
  have hp_ex : max (2 / η₀) (1 / (1 - ϑ)) < p_ex := lt_add_one _
  have hex_YN : ∀ N : ℕ, ∃ Y_N : ℝ≥0 → Ω → H,
      IsFeedbackBurgersMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
        e₀ ϑ bDrift FDrift σ (hilbertTruncFeedback T N h) x₀ Y_N := fun N ↦
    (hswp hβ).2 (L_g := 0) (p := p_ex) le_rfl hp_ex
      (g := fun s ω _ ↦ hilbertTruncFeedback T N h s ω)
      (fun _ R ↦ isStronglyProgressiveOn_hilbertTruncFeedback hT N hh_prog R)
      (fun _ _ _ _ ↦ by simp)
      ⟨fun _ _ ↦ (N : ℝ),
        fun s ω _ ↦ by simpa using norm_hilbertTruncFeedback_le T N h s ω,
        fun _ _ ↦ ⟨fun _ ↦ (N : ℝ), fun _ ↦ Nat.cast_nonneg N,
          integrable_const ((N : ℝ) ^ p_ex), Eventually.of_forall fun _ _ _ ↦ le_rfl⟩⟩
  choose Y_N hY_N using hex_YN
  have hB_nn : 0 ≤ (1 / 2) * C_inv ^ 2 * ∫ ω, (∫ s in Ioo 0 T, ‖h s.toNNReal ω‖ ^ 2) ∂P :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg C_inv))
      (integral_nonneg fun ω ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
  have hkl_N : ∀ N : ℕ,
      klDiv (pathLawOn T P (Y_N N) (isFeedbackBurgersMildSolution_iff.mp (hY_N N)).2.2.1)
        (pathLawOn T P X (isBurgersWeakMildSolution_iff.mp hX).2.2.1) ≤
        ENNReal.ofReal ((1 / 2) * C_inv ^ 2 *
          ∫ ω, (∫ s in Ioo 0 T, ‖h s.toNNReal ω‖ ^ 2) ∂P) := fun N ↦ by
    obtain ⟨Q_N, W_N, hYN_weak, hkl_QN⟩ :=
      isBurgersWeakMildSolution_girsanov_of_bounded_feedback hemb hϑ hM hL hT
        hb_meas hF_meas hσ_meas hb hF hσ hbL hFL hσL hsymm hinv N hX (hY_N N)
        hh_prog hh_ae hh_int
    have hsame := lipschitz_pathLaw_unique_of_strong_wellPosedness.{u, v, v} hemb hϑ hM hL
      hb_meas hF_meas hσ_meas hb hF hσ hbL hFL hσL hsymm hYN_weak hX
    have hlaw_eq : pathLawOn T Q_N (Y_N N) (isFeedbackBurgersMildSolution_iff.mp (hY_N N)).2.2.1 =
        pathLawOn T P X (isBurgersWeakMildSolution_iff.mp hX).2.2.1 := by
      rw [pathLawOn_def, pathLawOn_def, hasSamePathLaw_iff.mp hsame]
    rwa [hlaw_eq] at hkl_QN
  have htend := tendsto_integral_bcf_pathLawOn_hilbertTruncFeedback hemb hϑ hM hL hT
    hb_meas hF_meas hσ_meas hb hF hbL hFL hσL hsymm hh_prog hh_ae hY hY_N
  have hprob_N : ∀ N : ℕ, IsProbabilityMeasure
      (pathLawOn T P (Y_N N) (isFeedbackBurgersMildSolution_iff.mp (hY_N N)).2.2.1) := fun N ↦ by
    have hmeas : Measurable (fun ω ↦ (⟨fun t ↦ Y_N N t ω,
        (isFeedbackBurgersMildSolution_iff.mp (hY_N N)).2.2.1 ω⟩ : C(ℝ≥0, H))) := by
      rw [ContinuousMap.measurable_iff_eval]
      exact fun t ↦
        (((isFeedbackBurgersMildSolution_iff.mp (hY_N N)).2.1 t).mono (ℱ.le t)).measurable
    rw [pathLawOn_def, pathLaw_def]
    let _ : IsProbabilityMeasure (P.map (fun ω ↦ (⟨fun t ↦ Y_N N t ω,
        (isFeedbackBurgersMildSolution_iff.mp (hY_N N)).2.2.1 ω⟩ : C(ℝ≥0, H)))) :=
      (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
    exact (Measure.isProbabilityMeasure_map_iff (measurable_pathRestrict T).aemeasurable).mpr
      inferInstance
  have hprob_Y : IsProbabilityMeasure
      (pathLawOn T P Y (isFeedbackBurgersMildSolution_iff.mp hY).2.2.1) := by
    have hmeas : Measurable (fun ω ↦ (⟨fun t ↦ Y t ω,
        (isFeedbackBurgersMildSolution_iff.mp hY).2.2.1 ω⟩ : C(ℝ≥0, H))) := by
      rw [ContinuousMap.measurable_iff_eval]
      exact fun t ↦ (((isFeedbackBurgersMildSolution_iff.mp hY).2.1 t).mono (ℱ.le t)).measurable
    rw [pathLawOn_def, pathLaw_def]
    let _ : IsProbabilityMeasure (P.map (fun ω ↦ (⟨fun t ↦ Y t ω,
        (isFeedbackBurgersMildSolution_iff.mp hY).2.2.1 ω⟩ : C(ℝ≥0, H)))) :=
      (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
    exact (Measure.isProbabilityMeasure_map_iff (measurable_pathRestrict T).aemeasurable).mpr
      inferInstance
  have hprob_X : IsProbabilityMeasure
      (pathLawOn T P X (isBurgersWeakMildSolution_iff.mp hX).2.2.1) := by
    have hmeas : Measurable (fun ω ↦ (⟨fun t ↦ X t ω,
        (isBurgersWeakMildSolution_iff.mp hX).2.2.1 ω⟩ : C(ℝ≥0, H))) := by
      rw [ContinuousMap.measurable_iff_eval]
      exact fun t ↦ (((isBurgersWeakMildSolution_iff.mp hX).2.1 t).mono (ℱ.le t)).measurable
    rw [pathLawOn_def, pathLaw_def]
    let _ : IsProbabilityMeasure (P.map (fun ω ↦ (⟨fun t ↦ X t ω,
        (isBurgersWeakMildSolution_iff.mp hX).2.2.1 ω⟩ : C(ℝ≥0, H)))) :=
      (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
    exact (Measure.isProbabilityMeasure_map_iff (measurable_pathRestrict T).aemeasurable).mpr
      inferInstance
  exact PaperLib.InformationTheory.klDiv_le_of_tendsto_integral_bcf
    (fun N ↦ pathLawOn T P (Y_N N) (isFeedbackBurgersMildSolution_iff.mp (hY_N N)).2.2.1)
    (pathLawOn T P Y (isFeedbackBurgersMildSolution_iff.mp hY).2.2.1)
    (pathLawOn T P X (isBurgersWeakMildSolution_iff.mp hX).2.2.1)
    hB_nn htend hkl_N

end CylindricalGirsanovCorollary

end PaperLib.ProbabilityTheory
