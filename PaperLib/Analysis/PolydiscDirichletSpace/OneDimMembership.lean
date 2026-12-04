/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergman
public import PaperLib.Analysis.PolydiscDirichletSpace.Interpolation

import PaperLib.Analysis.Complex.AnalyticBesov.Parseval
import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
import PaperLib.Analysis.SpecialFunctions.ShiftedGammaRatio
import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCore
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# One-Dimensional Weighted Area Characterizations of Dirichlet Spaces

This module proves the one-dimensional weighted area derivative characterizations of
`Complex.PolydiscDirichletSpace (fun _ : Fin 1 ↦ a)` for $a \le 2$:

1. **Weighted Bergman derivative characterization ($a < 2$)**:
   `Complex.satisfiesPolydiscDirichletBound_fin1_iff_integrable_of_lt_two` and
   `Complex.exists_const_dirichlet1D_norm_sq_equiv` establish
   $f \in \mathcal{D}_a(\mathbb{D}) \iff f' \in A^2_{1-a}(\mathbb{D})$ with two-sided norm
   comparability.
2. **Exact unweighted case ($a = 1$)**:
   `Complex.integrable_norm_deriv_sq_diskAreaMeasure_iff`,
   `Complex.integral_norm_deriv_sq_diskAreaMeasure_eq_tsum`, and
   `Complex.tsum_dirichlet1_eq_sum_sq_add_integral` establish
   $\|f\|_{\mathcal{D}_1}^2 = \|f\|_{H^2}^2 + \int_{\mathbb{D}} |f'|^2 \, dA$.
3. **Boundary endpoint ($a = 2$)**:
   `Complex.satisfiesPolydiscDirichletBound_two_fin1_iff` proves
   $f \in \mathcal{D}_2(\mathbb{D}) \iff f' \in H^2(\mathbb{D})$.

## Main declarations

* `Complex.satisfiesPolydiscDirichletBound_fin1_iff`
* `Complex.lintegral_weightedDiskAreaMeasure_eq_polar`
* `Complex.lintegral_norm_deriv_sq_weightedDiskAreaMeasure_eq_tsum`
* `Complex.satisfiesPolydiscDirichletBound_fin1_iff_integrable_of_lt_two`
* `Complex.exists_const_dirichlet1D_norm_sq_equiv`
* `Complex.integrable_norm_deriv_sq_diskAreaMeasure_iff`
* `Complex.integral_norm_deriv_sq_diskAreaMeasure_eq_tsum`
* `Complex.tsum_dirichlet1_eq_sum_sq_add_integral`
* `Complex.satisfiesPolydiscDirichletBound_two_fin1_iff`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex

private lemma tsum_ofReal_lt_top_iff_summable {u : ℕ → ℝ} (hu : ∀ m : ℕ, 0 ≤ u m) :
    (∑' m : ℕ, ENNReal.ofReal (u m)) < ⊤ ↔ Summable u := by
  constructor
  · intro hlt
    refine summable_of_sum_le (c := (∑' m : ℕ, ENNReal.ofReal (u m)).toReal) hu fun s ↦ ?_
    rw [← ENNReal.ofReal_le_iff_le_toReal hlt.ne,
      ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hu m]
    exact sum_le_tsum s
  · intro hs
    rw [← ENNReal.ofReal_tsum_of_nonneg hu hs]
    exact ENNReal.ofReal_lt_top

/-- Cauchy Taylor-coefficient estimate on a closed subdisc of `ball 0 R`. -/
theorem norm_iteratedDeriv_div_factorial_le_ball {g : ℂ → ℂ} {R ρ : ℝ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) R)) (hρ0 : 0 < ρ) (hρR : ρ < R)
    {M : ℝ} (hM : ∀ w ∈ closedBall (0 : ℂ) ρ, ‖g w‖ ≤ M) (m : ℕ) :
    ‖iteratedDeriv m g 0 / ((m.factorial : ℕ) : ℂ)‖ ≤ M / ρ ^ m := by
  have hdiff : DifferentiableOn ℂ g (closedBall (0 : ℂ) ρ) := hg.mono (closedBall_subset_ball hρR)
  have hci := hdiff.circleIntegral_one_div_sub_pow_smul m (mem_ball_self hρ0)
  have hbound : ∀ w ∈ sphere (0 : ℂ) ρ,
      ‖(1 / (w - 0) ^ (m + 1)) • g w‖ ≤ ρ⁻¹ ^ (m + 1) * M := fun w hw ↦ by
    have hwr : ‖w‖ = ρ := mem_sphere_zero_iff_norm.mp hw
    rw [smul_eq_mul, norm_mul, one_div, sub_zero, norm_inv, norm_pow, hwr, ← inv_pow]
    exact mul_le_mul_of_nonneg_left (hM w (sphere_subset_closedBall hw))
      (pow_nonneg (inv_nonneg.mpr hρ0.le) _)
  have hci_norm := circleIntegral.norm_integral_le_of_norm_le_const hρ0.le hbound
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hfac : iteratedDeriv m g 0 / ((m.factorial : ℕ) : ℂ) =
      (2 * Real.pi * Complex.I)⁻¹ * ∮ w in C(0, ρ), (1 / (w - 0) ^ (m + 1)) • g w := by
    rw [show ∮ w in C(0, ρ), (1 / (w - 0) ^ (m + 1)) • g w =
      ((2 * (Real.pi : ℂ) * Complex.I) / (m.factorial : ℂ)) * iteratedDeriv m g 0 by
      simpa [smul_eq_mul] using hci]
    field_simp [h2piI]
  rw [hfac, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  calc (2 * Real.pi)⁻¹ * ‖∮ w in C(0, ρ), (1 / (w - 0) ^ (m + 1)) • g w‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * ρ * (ρ⁻¹ ^ (m + 1) * M)) :=
        mul_le_mul_of_nonneg_left hci_norm (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = M / ρ ^ m := by
        rw [pow_succ, inv_pow]; field_simp [Real.two_pi_pos.ne', hρ0.ne']

private lemma liftFin1_holomorphicTaylorCoeff (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (k : Fin 1 → ℕ) :
    holomorphicTaylorCoeff (fun z : Fin 1 → ℂ ↦ f (z 0)) 0 k =
      iteratedDeriv (k 0) f 0 / (((k 0).factorial : ℕ) : ℂ) := by
  let L : (Fin 1 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0
  have hfun : (fun z : Fin 1 → ℂ ↦ f (z 0)) = f ∘ L := rfl
  have hsum_k : ∑ j : Fin 1, k j = k 0 := by simp
  have hfilt : (Finset.univ.filter (fun a : Fin (k 0) → Fin 1 ↦
      ∀ j : Fin 1, Fintype.card {m // a m = j} = k j)) = {fun _ ↦ 0} := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ ↦ funext fun m ↦ Fin.eq_zero (a m), fun h j ↦ by subst h; fin_cases j; simp⟩
  have hf_cd : ContDiffOn ℂ ⊤ f (ball (0 : ℂ) 1) :=
    (hf.analyticOnNhd isOpen_ball).contDiffOn isOpen_ball.uniqueDiffOn
  have hpre : L ⁻¹' ball (0 : ℂ) 1 = unitPolydisc 1 := by ext z; simp [L, mem_unitPolydisc_iff]
  have hcomp_eq : iteratedFDeriv ℂ (k 0) (f ∘ L) 0 =
      (iteratedFDeriv ℂ (k 0) f 0).compContinuousLinearMap fun _ ↦ L := by
    rw [← iteratedFDerivWithin_of_isOpen (k 0) (isOpen_unitPolydisc 1) (zero_mem_unitPolydisc 1),
      ← iteratedFDerivWithin_of_isOpen (k 0) isOpen_ball (mem_ball_self zero_lt_one)]
    have hu : UniqueDiffOn ℂ (L ⁻¹' ball (0 : ℂ) 1) := hpre ▸ (isOpen_unitPolydisc 1).uniqueDiffOn
    have h0 : (0 : Fin 1 → ℂ) ∈ L ⁻¹' ball (0 : ℂ) 1 := hpre ▸ zero_mem_unitPolydisc 1
    simpa only [hpre, L.map_zero] using
      (L.iteratedFDerivWithin_comp_right hf_cd isOpen_ball.uniqueDiffOn hu h0 le_top)
  rw [holomorphicTaylorCoeff_def, hsum_k, hfilt, Finset.sum_singleton, hfun, hcomp_eq,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [L, ContinuousLinearMap.proj_apply, Pi.single_eq_same]
  rw [← iteratedDeriv_eq_iteratedFDeriv, smul_eq_mul, div_eq_inv_mul]

/-- One-dimensional weighted membership in `PolydiscDirichletSpace (fun _ : Fin 1 ↦ a)` via
1D Taylor coefficients. -/
theorem satisfiesPolydiscDirichletBound_fin1_iff (a : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    PaperLib.Analysis.PolydiscDirichletSpace.SatisfiesPolydiscDirichletBound (fun _ : Fin 1 ↦ a)
        (fun z ↦ f (z 0)) ↔
      Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ a *
        ‖iteratedDeriv k f 0 / ((k.factorial : ℕ) : ℂ)‖ ^ 2 := by
  let e : (Fin 1 → ℕ) ≃ ℕ := Equiv.funUnique (Fin 1) ℕ
  change (Summable _) ↔ _
  rw [← e.summable_iff]
  refine summable_congr fun k ↦ ?_
  dsimp only [Function.comp_def, e]
  rw [liftFin1_holomorphicTaylorCoeff f hf, polydiscDirichletWeight_def]
  simp

private lemma measurable_indicator_ball_of_continuousOn {g : ℂ → ℝ}
    (hg : ContinuousOn g (ball (0 : ℂ) 1)) :
    Measurable ((ball (0 : ℂ) 1).indicator g) := by
  refine measurable_of_isOpen fun U hU ↦ ?_
  have h1 : IsOpen ((ball (0 : ℂ) 1) ∩ g ⁻¹' U) := hg.isOpen_inter_preimage isOpen_ball hU
  by_cases h0 : (0 : ℝ) ∈ U
  · have heq : (ball (0 : ℂ) 1).indicator g ⁻¹' U =
        ((ball (0 : ℂ) 1) ∩ g ⁻¹' U) ∪ (ball (0 : ℂ) 1)ᶜ := by
      ext z; simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      by_cases hz : z ∈ ball (0 : ℂ) 1 <;> simp [hz, h0]
    rw [heq]; exact h1.measurableSet.union isOpen_ball.measurableSet.compl
  · have heq : (ball (0 : ℂ) 1).indicator g ⁻¹' U = (ball (0 : ℂ) 1) ∩ g ⁻¹' U := by
      ext z; simp only [Set.mem_preimage, Set.mem_inter_iff]
      by_cases hz : z ∈ ball (0 : ℂ) 1 <;> simp [hz, h0]
    rw [heq]; exact h1.measurableSet

/-- Weighted polar-coordinate `ℝ≥0∞` integral formula on `weightedDiskAreaMeasure β`. -/
theorem lintegral_weightedDiskAreaMeasure_eq_polar (β : ℝ) {g : ℂ → ℝ}
    (hg_cont : ContinuousOn g (ball (0 : ℂ) 1)) (hg_nn : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ g z) :
    ∫⁻ z, ENNReal.ofReal (g z) ∂weightedDiskAreaMeasure β =
      ∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ β * Real.circleAverage g 0 r) := by
  let g0 : ℂ → ℝ := (ball (0 : ℂ) 1).indicator g
  have hg0_meas : Measurable g0 := measurable_indicator_ball_of_continuousOn hg_cont
  let G : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ β * g0 z)
  have hG_meas : Measurable G :=
    (ENNReal.measurable_ofReal.comp
      (((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const β).mul hg0_meas))
  have hdens_meas : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ β)) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const β)
  have hlhs : ∫⁻ z, ENNReal.ofReal (g z) ∂weightedDiskAreaMeasure β =
      ∫⁻ z, G z ∂diskAreaMeasure := by
    rw [weightedDiskAreaMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
      hdens_meas.aemeasurable
      (aestronglyMeasurable_diskAreaMeasure_of_continuousOn hg_cont).aemeasurable.ennreal_ofReal]
    refine lintegral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
    have h1z : 0 ≤ (1 - ‖z‖ ^ 2) ^ β :=
      Real.rpow_nonneg (by have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]) _
    dsimp only [Pi.mul_apply, G, g0]
    rw [indicator_of_mem hz, ENNReal.ofReal_mul h1z]
  have hG_eq := lintegral_diskAreaMeasure_eq_polar G hG_meas
  have hmeas_in : Measurable fun r : ℝ ↦
      ENNReal.ofReal r * ∫⁻ θ in Ioo (-Real.pi) Real.pi, G (circleMap 0 r θ) :=
    ENNReal.measurable_ofReal.mul
      (Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ ↦ G (circleMap 0 p.1 p.2))
        (hG_meas.comp (by unfold circleMap; fun_prop)))
  rw [hlhs, hG_eq, ← lintegral_const_mul _ hmeas_in]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r ⟨hr0, hr1⟩ ↦ ?_
  have hr_ball : ∀ θ : ℝ, circleMap 0 r θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, circleMap_zero, norm_mul, Complex.norm_of_nonneg hr0.le,
      norm_exp_ofReal_mul_I, mul_one]; exact hr1
  have hnorm_r : ∀ θ : ℝ, ‖circleMap 0 r θ‖ = r := fun θ ↦ by
    rw [circleMap_zero, norm_mul, Complex.norm_of_nonneg hr0.le, norm_exp_ofReal_mul_I, mul_one]
  have h1r_nn : 0 ≤ (1 - r ^ 2) ^ β := Real.rpow_nonneg (by nlinarith) _
  have hcont_θ : Continuous (fun θ : ℝ ↦ g (circleMap 0 r θ)) :=
    hg_cont.comp_continuous (continuous_circleMap 0 r) hr_ball
  have havg_eq : Real.circleAverage g 0 r =
      (2 * Real.pi)⁻¹ * ∫ θ in Ioo (-Real.pi) Real.pi, g (circleMap 0 r θ) := by
    rw [Real.circleAverage_def, smul_eq_mul]
    have hper : Function.Periodic (fun θ : ℝ ↦ g (circleMap 0 r θ)) (2 * Real.pi) := fun θ ↦ by
      simp only [circleMap, zero_add, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
        add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hsh : ∫ θ in (0 : ℝ)..2 * Real.pi, g (circleMap 0 r θ) =
        ∫ θ in (-Real.pi)..Real.pi, g (circleMap 0 r θ) := by
      simpa [sub_neg_eq_add, two_mul] using (hper.intervalIntegral_add_eq (-Real.pi) 0).symm
    rw [hsh, intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
      integral_Ioc_eq_integral_Ioo]
  have hint_θ : ∫⁻ θ in Ioo (-Real.pi) Real.pi, G (circleMap 0 r θ) =
      ENNReal.ofReal ((1 - r ^ 2) ^ β * (2 * Real.pi * Real.circleAverage g 0 r)) := by
    have hcongr : ∀ θ ∈ Ioo (-Real.pi) Real.pi, G (circleMap 0 r θ) =
        ENNReal.ofReal ((1 - r ^ 2) ^ β * g (circleMap 0 r θ)) := fun θ _ ↦ by
      dsimp only [G, g0]; rw [indicator_of_mem (hr_ball θ), hnorm_r θ]
    have hcont_prod : Continuous (fun θ : ℝ ↦ (1 - r ^ 2) ^ β * g (circleMap 0 r θ)) :=
      continuous_const.mul hcont_θ
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr,
      ← ofReal_integral_eq_lintegral_ofReal
        (hcont_prod.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun θ _ ↦
          mul_nonneg h1r_nn (hg_nn _ (hr_ball θ)))]
    congr 1; rw [integral_const_mul, havg_eq]; field_simp [Real.two_pi_pos.ne']
  rw [hint_θ, ← ENNReal.ofReal_mul hr0.le, ← ENNReal.ofReal_mul (inv_pos.mpr Real.pi_pos).le]
  congr 1; field_simp [Real.pi_ne_zero]

private lemma setLIntegral_two_mul_r_mul_pow_mul_one_sub_sq {β : ℝ} (hβ : -1 < β) (m : ℕ) :
    ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * r ^ (2 * m) * (1 - r ^ 2) ^ β) =
      ENNReal.ofReal
        (Real.Gamma ((m : ℝ) + 1) * Real.Gamma (β + 1) / Real.Gamma ((m : ℝ) + β + 2)) := by
  let _ : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩
  let _ : Fact (-1 < β) := ⟨hβ⟩
  have hnorm := DiskWeightedBergmanSpace.norm_monomial_rpow (p := 2) (α := β) m
  have hint :=
    DiskWeightedBergmanSpace.norm_rpow_eq_integral (DiskWeightedBergmanSpace.monomial 2 β m)
  rw [Complex.integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real
    (DiskWeightedBergmanSpace.monomial 2 β m).integrable_norm_rpow] at hint
  have havg_eq (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
      Real.circleAverage (fun z ↦ ‖DiskWeightedBergmanSpace.monomial 2 β m z‖ ^ (2 : ℝ)) 0 r =
        r ^ (2 * m) := by
    have hcongr : Real.circleAverage
        (fun z ↦ ‖DiskWeightedBergmanSpace.monomial 2 β m z‖ ^ (2 : ℝ)) 0 r =
        Real.circleAverage (fun _ : ℂ ↦ r ^ (2 * m)) 0 r := by
      refine Real.circleAverage_congr_sphere fun w hw ↦ ?_
      have hwn : ‖w‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr0] using hw
      have hwm : w ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hwn]; exact hr1
      rw [DiskWeightedBergmanSpace.monomial_apply_of_mem 2 β m hwm, norm_pow, hwn, Real.rpow_two,
        ← pow_mul, mul_comm m 2]
    rw [hcongr, Real.circleAverage_const]
  have heq : ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ β *
        Real.circleAverage (fun z ↦ ‖DiskWeightedBergmanSpace.monomial 2 β m z‖ ^ (2 : ℝ)) 0 r =
      ∫ r in Ioo (0 : ℝ) 1, 2 * r * r ^ (2 * m) * (1 - r ^ 2) ^ β :=
    setIntegral_congr_fun measurableSet_Ioo fun r ⟨hr0, hr1⟩ ↦ by rw [havg_eq r hr0 hr1]; ring
  rw [heq] at hint
  have hGamma_eq : Real.Gamma ((m : ℝ) * 2 / 2 + 1) * Real.Gamma (β + 1) /
      Real.Gamma ((m : ℝ) * 2 / 2 + β + 2) =
      Real.Gamma ((m : ℝ) + 1) * Real.Gamma (β + 1) / Real.Gamma ((m : ℝ) + β + 2) := by
    rw [show (m : ℝ) * 2 / 2 = m by ring]
  rw [← hGamma_eq, ← hnorm, hint]
  have hint_on : IntegrableOn (fun r : ℝ ↦ 2 * r * r ^ (2 * m) * (1 - r ^ 2) ^ β)
      (Ioo (0 : ℝ) 1) volume :=
    (Complex.integrableOn_radial_circleAverage_weighted
      (DiskWeightedBergmanSpace.monomial 2 β m).integrable_norm_rpow).congr_fun
      (fun r ⟨hr0, hr1⟩ ↦ by dsimp only; rw [havg_eq r hr0 hr1]; ring) measurableSet_Ioo
  rw [ofReal_integral_eq_lintegral_ofReal hint_on
    (ae_restrict_of_forall_mem measurableSet_Ioo fun r ⟨hr0, hr1⟩ ↦
      mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hr0.le _))
        (Real.rpow_nonneg (by nlinarith) _))]

/-- Taylor-coefficient shift for univariate derivatives:
`(m + 1) * c_{m+1}(f) = c_m(deriv f)`. -/
theorem deriv_taylorCoeff_eq {f : ℂ → ℂ} (m : ℕ) :
    ((m : ℂ) + 1) * (iteratedDeriv (m + 1) f 0 / (((m + 1).factorial : ℕ) : ℂ)) =
      iteratedDeriv m (deriv f) 0 / ((m.factorial : ℕ) : ℂ) := by
  rw [iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]; push_cast
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
    Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)]

private lemma radialMean_two_deriv_oneDim_eq_tsum {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    DiskHardySpace.radialMean 2 (deriv f) r =
      ∑' m : ℕ, ((m : ℝ) + 1) ^ 2 * r ^ (2 * m) *
        ‖iteratedDeriv (m + 1) f 0 / (((m + 1).factorial : ℕ) : ℂ)‖ ^ 2 := by
  let c : ℕ → ℂ := fun m ↦
    ((m : ℂ) + 1) * (iteratedDeriv (m + 1) f 0 / (((m + 1).factorial : ℕ) : ℂ))
  have hderiv_diff : DifferentiableOn ℂ (deriv f) (ball (0 : ℂ) 1) := hf.deriv isOpen_ball
  let ρ : ℝ := (r + 1) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn
    (hderiv_diff.continuousOn.mono (closedBall_subset_ball hρ1))
  have hc_bd : ∀ m : ℕ, ‖c m‖ ≤ M * (ρ⁻¹) ^ m := fun m ↦ by
    dsimp [c]; rw [deriv_taylorCoeff_eq]
    exact (norm_iteratedDeriv_div_factorial_le_ball hderiv_diff hρ0 hρ1 hM m).trans_eq
      (by rw [div_eq_mul_inv, inv_pow])
  have hsum_c : Summable fun m : ℕ ↦ ‖c m‖ * r ^ m := by
    refine ((summable_geometric_of_lt_one (mul_nonneg hr0 (inv_nonneg.mpr hρ0.le)) (by
      rw [← div_eq_mul_inv, div_lt_one hρ0]; dsimp [ρ]; linarith)).mul_left M).of_nonneg_of_le
      (fun m ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 m)) fun m ↦ ?_
    calc ‖c m‖ * r ^ m ≤ (M * (ρ⁻¹) ^ m) * r ^ m :=
          mul_le_mul_of_nonneg_right (hc_bd m) (pow_nonneg hr0 m)
      _ = M * (r * ρ⁻¹) ^ m := by rw [mul_pow]; ring
  have hrep : ∀ θ : AddCircle (1 : ℝ),
      HasSum (fun m : ℕ ↦ c m * ((r : ℂ) * PolydiscHardyCore.circleChar θ) ^ m)
        (deriv f ((r : ℂ) * PolydiscHardyCore.circleChar θ)) := fun θ ↦ by
    have hz : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0,
        PolydiscHardyCore.norm_circleChar, mul_one]; exact hr1
    refine (hasSum_taylorSeries_on_ball hderiv_diff hz).congr_fun fun m ↦ ?_
    dsimp [c]; rw [deriv_taylorCoeff_eq, sub_zero]; ring
  rw [radialMean_two_eq_tsum_of_hasSum hr0 hsum_c hrep]
  refine tsum_congr fun m ↦ ?_
  dsimp [c]
  rw [norm_mul, show ‖(m : ℂ) + 1‖ = (m : ℝ) + 1 by exact_mod_cast Complex.norm_natCast (m + 1),
    mul_pow]; ring

private lemma summable_oneDim_deriv_coeff_sq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ 2 * r ^ (2 * m) *
      ‖iteratedDeriv (m + 1) f 0 / (((m + 1).factorial : ℕ) : ℂ)‖ ^ 2 := by
  have hderiv_diff : DifferentiableOn ℂ (deriv f) (ball (0 : ℂ) 1) := hf.deriv isOpen_ball
  let ρ : ℝ := (r + 1) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn
    (hderiv_diff.continuousOn.mono (closedBall_subset_ball hρ1))
  have hbd : ∀ m : ℕ,
      ((m : ℝ) + 1) * ‖iteratedDeriv (m + 1) f 0 / (((m + 1).factorial : ℕ) : ℂ)‖ ≤
        M * (ρ⁻¹) ^ m := fun m ↦ by
    rw [show (m : ℝ) + 1 = ‖(m : ℂ) + 1‖ by exact_mod_cast (Complex.norm_natCast (m + 1)).symm,
      ← norm_mul, deriv_taylorCoeff_eq]
    exact (norm_iteratedDeriv_div_factorial_le_ball hderiv_diff hρ0 hρ1 hM m).trans_eq
      (by rw [div_eq_mul_inv, inv_pow])
  refine ((summable_geometric_of_lt_one (sq_nonneg (r * ρ⁻¹)) (by
    have hlt : r * ρ⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one hρ0]; dsimp [ρ]; linarith
    have hnn : 0 ≤ r * ρ⁻¹ := mul_nonneg hr0 (inv_nonneg.mpr hρ0.le)
    nlinarith)).mul_left (M ^ 2)).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
  have hsq := pow_le_pow_left₀ (by positivity) (hbd m) 2
  calc ((m : ℝ) + 1) ^ 2 * r ^ (2 * m) *
        ‖iteratedDeriv (m + 1) f 0 / (((m + 1).factorial : ℕ) : ℂ)‖ ^ 2
      = (((m : ℝ) + 1) *
          ‖iteratedDeriv (m + 1) f 0 / (((m + 1).factorial : ℕ) : ℂ)‖) ^ 2 * r ^ (2 * m) := by
        ring
    _ ≤ (M * (ρ⁻¹) ^ m) ^ 2 * r ^ (2 * m) := mul_le_mul_of_nonneg_right hsq (pow_nonneg hr0 _)
    _ = M ^ 2 * ((r * ρ⁻¹) ^ 2) ^ m := by
        simp only [mul_pow, ← pow_mul, mul_comm m 2]; ring

/-- Exact `ℝ≥0∞` weighted Bergman derivative formula for `a < 2`. -/
theorem lintegral_norm_deriv_sq_weightedDiskAreaMeasure_eq_tsum {a : ℝ} (ha : a < 2) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    ∫⁻ z, ENNReal.ofReal (‖deriv f z‖ ^ 2) ∂weightedDiskAreaMeasure (1 - a) =
      ∑' m : ℕ, ENNReal.ofReal
        ((Real.Gamma ((m : ℝ) + 1) * Real.Gamma (2 - a) / Real.Gamma ((m : ℝ) + 3 - a)) *
          ((m : ℝ) + 1) ^ 2 *
          ‖iteratedDeriv (m + 1) f 0 / (((m + 1).factorial : ℕ) : ℂ)‖ ^ 2) := by
  have hβ : -1 < 1 - a := by linarith
  let c : ℕ → ℂ := fun m ↦ iteratedDeriv m f 0 / ((m.factorial : ℕ) : ℂ)
  have hcont_df : ContinuousOn (fun z : ℂ ↦ ‖deriv f z‖ ^ 2) (ball (0 : ℂ) 1) :=
    ((hf.deriv isOpen_ball).continuousOn.norm.pow 2)
  rw [lintegral_weightedDiskAreaMeasure_eq_polar (1 - a) hcont_df fun _ _ ↦ sq_nonneg _]
  have hcongr : ∀ r ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ (1 - a) *
        Real.circleAverage (fun z ↦ ‖deriv f z‖ ^ 2) 0 r) =
      ∑' m : ℕ, ENNReal.ofReal (2 * r * r ^ (2 * m) * (1 - r ^ 2) ^ (1 - a)) *
        ENNReal.ofReal (((m : ℝ) + 1) ^ 2 * ‖c (m + 1)‖ ^ 2) := fun r ⟨hr0, hr1⟩ ↦ by
    have havg : Real.circleAverage (fun z ↦ ‖deriv f z‖ ^ 2) 0 r =
        DiskHardySpace.radialMean 2 (deriv f) r := by
      rw [DiskHardySpace.radialMean_eq_intervalIntegral, Real.circleAverage_def]
      congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [Real.rpow_two, circleMap_zero, mul_comm (θ : ℂ) Complex.I]
    rw [havg, radialMean_two_deriv_oneDim_eq_tsum hf hr0.le hr1]
    have hsumm := summable_oneDim_deriv_coeff_sq hf hr0.le hr1
    have hnn : 0 ≤ 2 * r * (1 - r ^ 2) ^ (1 - a) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (by nlinarith) _)
    rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
      (fun m ↦ mul_nonneg hnn (by positivity)) (hsumm.mul_left _)]
    refine tsum_congr fun m ↦ ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hr0.le _))
      (Real.rpow_nonneg (by nlinarith) _))]
    congr 1; ring
  have hmeas_term (m : ℕ) : AEMeasurable (fun r : ℝ ↦
      ENNReal.ofReal (2 * r * r ^ (2 * m) * (1 - r ^ 2) ^ (1 - a)) *
        ENNReal.ofReal (((m : ℝ) + 1) ^ 2 * ‖c (m + 1)‖ ^ 2)) (volume.restrict (Ioo 0 1)) :=
    ((ENNReal.measurable_ofReal.comp (by fun_prop)).mul_const _).aemeasurable
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, lintegral_tsum hmeas_term]
  refine tsum_congr fun m ↦ ?_
  have hmeas_r : Measurable fun r : ℝ ↦
      ENNReal.ofReal (2 * r * r ^ (2 * m) * (1 - r ^ 2) ^ (1 - a)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [lintegral_mul_const _ hmeas_r,
    setLIntegral_two_mul_r_mul_pow_mul_one_sub_sq hβ m,
    ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
      (Real.Gamma_pos_of_pos (by linarith)).le) (Real.Gamma_pos_of_pos (by linarith)).le)]
  congr 1
  rw [show (1 - a : ℝ) + 1 = 2 - a by ring,
    show (m : ℝ) + (1 - a) + 2 = (m : ℝ) + 3 - a by ring]
  ring

private lemma exists_shiftedGammaRatio_bounds_oneDim {a : ℝ} (ha : a < 2) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ ∀ m : ℕ,
      c₁ * ((m : ℝ) + 2) ^ a ≤
        (Real.Gamma ((m : ℝ) + 1) * Real.Gamma (2 - a) / Real.Gamma ((m : ℝ) + 3 - a)) *
          ((m : ℝ) + 1) ^ 2 ∧
      (Real.Gamma ((m : ℝ) + 1) * Real.Gamma (2 - a) / Real.Gamma ((m : ℝ) + 3 - a)) *
          ((m : ℝ) + 1) ^ 2 ≤
        C₁ * ((m : ℝ) + 2) ^ a := by
  obtain ⟨c₀, hc₀, hlow⟩ :=
    Real.exists_mul_rpow_le_shiftedGammaRatio zero_lt_one (by linarith : (1 : ℝ) < 3 - a)
  obtain ⟨C₀, hC₀, hup⟩ :=
    Real.exists_shiftedGammaRatio_le_mul_rpow zero_lt_one (by linarith : (1 : ℝ) < 3 - a)
  have hG2a : 0 < Real.Gamma (2 - a) := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨Real.Gamma (2 - a) / C₀ * min 1 ((2 : ℝ) ^ (-a)),
    Real.Gamma (2 - a) / c₀ * max 1 ((2 : ℝ) ^ (-a)), by positivity, by positivity, fun m ↦ ?_⟩
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hsr_pos : 0 < Real.shiftedGammaRatio (3 - a) 1 m :=
    Real.shiftedGammaRatio_pos (by linarith) (by positivity)
  have hsr_eq : Real.Gamma ((m : ℝ) + 1) * Real.Gamma (2 - a) / Real.Gamma ((m : ℝ) + 3 - a) =
      Real.Gamma (2 - a) * (Real.shiftedGammaRatio (3 - a) 1 m)⁻¹ := by
    rw [Real.shiftedGammaRatio_def, show (3 - a) + (m : ℝ) = (m : ℝ) + 3 - a by ring,
      show (1 : ℝ) + (m : ℝ) = (m : ℝ) + 1 by ring, inv_div]; ring
  have hlow_m := hlow m (Nat.cast_nonneg m)
  have hup_m := hup m (Nat.cast_nonneg m)
  rw [show (3 - a : ℝ) - 1 = 2 - a by ring] at hlow_m hup_m
  have hinv_up : (Real.shiftedGammaRatio (3 - a) 1 m)⁻¹ ≤ c₀⁻¹ * ((m : ℝ) + 1) ^ (a - 2) :=
    (inv_anti₀ (by positivity) hlow_m).trans_eq (by
      rw [mul_inv, ← Real.rpow_neg hm1_pos.le, neg_sub, mul_comm])
  have hinv_low : C₀⁻¹ * ((m : ℝ) + 1) ^ (a - 2) ≤ (Real.shiftedGammaRatio (3 - a) 1 m)⁻¹ :=
    (by rw [mul_inv, ← Real.rpow_neg hm1_pos.le, neg_sub, mul_comm] :
      C₀⁻¹ * ((m : ℝ) + 1) ^ (a - 2) = (C₀ * ((m : ℝ) + 1) ^ (2 - a))⁻¹).trans_le
      (inv_anti₀ hsr_pos hup_m)
  have hpow_m : ((m : ℝ) + 1) ^ (a - 2) * ((m : ℝ) + 1) ^ 2 = ((m : ℝ) + 1) ^ a := by
    rw [← Real.rpow_natCast ((m : ℝ) + 1) 2, ← Real.rpow_add hm1_pos, Nat.cast_ofNat]
    congr 1; ring
  have hq_lo : 1 / 2 ≤ ((m : ℝ) + 1) / ((m : ℝ) + 2) := by
    rw [div_le_div_iff₀ two_pos hm2_pos]; linarith
  have hq_hi : ((m : ℝ) + 1) / ((m : ℝ) + 2) ≤ 1 := (div_le_one hm2_pos).mpr (by linarith)
  have hcmp1 : min 1 ((2 : ℝ) ^ (-a)) * ((m : ℝ) + 2) ^ a ≤ ((m : ℝ) + 1) ^ a := by
    rw [← le_div_iff₀ (Real.rpow_pos_of_pos hm2_pos _), ← Real.div_rpow hm1_pos.le hm2_pos.le]
    rcases le_total 0 a with ha0 | ha0
    · exact (min_le_right _ _).trans_eq (by
        rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]) |>.trans
        (Real.rpow_le_rpow (by positivity) hq_lo ha0)
    · exact (min_le_left _ _).trans_eq (Real.one_rpow a).symm |>.trans
        (Real.rpow_le_rpow_of_nonpos (div_pos hm1_pos hm2_pos) hq_hi ha0)
  have hcmp2 : ((m : ℝ) + 1) ^ a ≤ max 1 ((2 : ℝ) ^ (-a)) * ((m : ℝ) + 2) ^ a := by
    rw [← div_le_iff₀ (Real.rpow_pos_of_pos hm2_pos _), ← Real.div_rpow hm1_pos.le hm2_pos.le]
    rcases le_total 0 a with ha0 | ha0
    · exact (Real.rpow_le_rpow (div_nonneg hm1_pos.le hm2_pos.le) hq_hi ha0).trans
        ((Real.one_rpow a).symm ▸ le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (by positivity) hq_lo ha0).trans
        ((by rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two] :
          (1 / 2 : ℝ) ^ a = (2 : ℝ) ^ (-a)) ▸ le_max_right _ _)
  rw [hsr_eq]
  refine ⟨?_, ?_⟩
  · calc Real.Gamma (2 - a) / C₀ * min 1 ((2 : ℝ) ^ (-a)) * ((m : ℝ) + 2) ^ a
        = (Real.Gamma (2 - a) * C₀⁻¹) * (min 1 ((2 : ℝ) ^ (-a)) * ((m : ℝ) + 2) ^ a) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ (Real.Gamma (2 - a) * C₀⁻¹) * ((m : ℝ) + 1) ^ a :=
          mul_le_mul_of_nonneg_left hcmp1 (by positivity)
      _ = Real.Gamma (2 - a) * (C₀⁻¹ * ((m : ℝ) + 1) ^ (a - 2)) * ((m : ℝ) + 1) ^ 2 := by
          rw [← hpow_m]; ring
      _ ≤ _ := by gcongr
  · calc Real.Gamma (2 - a) * (Real.shiftedGammaRatio (3 - a) 1 m)⁻¹ * ((m : ℝ) + 1) ^ 2
        ≤ Real.Gamma (2 - a) * (c₀⁻¹ * ((m : ℝ) + 1) ^ (a - 2)) * ((m : ℝ) + 1) ^ 2 := by gcongr
      _ = (Real.Gamma (2 - a) * c₀⁻¹) * ((m : ℝ) + 1) ^ a := by rw [← hpow_m]; ring
      _ ≤ (Real.Gamma (2 - a) * c₀⁻¹) * (max 1 ((2 : ℝ) ^ (-a)) * ((m : ℝ) + 2) ^ a) :=
          mul_le_mul_of_nonneg_left hcmp2 (by positivity)
      _ = Real.Gamma (2 - a) / c₀ * max 1 ((2 : ℝ) ^ (-a)) * ((m : ℝ) + 2) ^ a := by
          rw [div_eq_mul_inv]; ring

/-- One-dimensional weighted membership for `a < 2`: a holomorphic function `f` on `ball 0 1`
belongs to `PolydiscDirichletSpace (fun _ : Fin 1 ↦ a)` iff `deriv f` belongs to
$L^2(\mathbb{D}, \mathrm{d}A_{1 - a})$. -/
theorem satisfiesPolydiscDirichletBound_fin1_iff_integrable_of_lt_two {a : ℝ} (ha : a < 2)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    PaperLib.Analysis.PolydiscDirichletSpace.SatisfiesPolydiscDirichletBound (fun _ : Fin 1 ↦ a)
        (fun z ↦ f (z 0)) ↔
      Integrable (fun z ↦ ‖deriv f z‖ ^ 2) (weightedDiskAreaMeasure (1 - a)) := by
  rw [satisfiesPolydiscDirichletBound_fin1_iff a hf]
  let c : ℕ → ℂ := fun m ↦ iteratedDeriv m f 0 / ((m.factorial : ℕ) : ℂ)
  let w : ℕ → ℝ := fun m ↦
    (Real.Gamma ((m : ℝ) + 1) * Real.Gamma (2 - a) / Real.Gamma ((m : ℝ) + 3 - a)) *
      ((m : ℝ) + 1) ^ 2
  have hmeas : AEStronglyMeasurable (fun z ↦ ‖deriv f z‖ ^ 2) (weightedDiskAreaMeasure (1 - a)) :=
    aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
      ((hf.deriv isOpen_ball).continuousOn.norm.pow 2)
  rw [← lintegral_ofReal_ne_top_iff_integrable hmeas (Eventually.of_forall fun _ ↦ sq_nonneg _),
    ← lt_top_iff_ne_top, lintegral_norm_deriv_sq_weightedDiskAreaMeasure_eq_tsum ha hf]
  have hw_nn : ∀ m : ℕ, 0 ≤ w m * ‖c (m + 1)‖ ^ 2 := fun m ↦ by
    dsimp [w]
    exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
      (Real.Gamma_pos_of_pos (by linarith)).le) (Real.Gamma_pos_of_pos (by linarith)).le)
      (sq_nonneg _)) (sq_nonneg _)
  rw [tsum_ofReal_lt_top_iff_summable hw_nn]
  obtain ⟨c₁, C₁, hc₁, hC₁, hcmp⟩ := exists_shiftedGammaRatio_bounds_oneDim ha
  have hshift : (Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ a * ‖c k‖ ^ 2) ↔
      Summable fun m : ℕ ↦ ((m : ℝ) + 2) ^ a * ‖c (m + 1)‖ ^ 2 := by
    rw [← summable_nat_add_iff 1]
    exact summable_congr fun m ↦ by rw [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
  rw [hshift]
  refine ⟨fun hs ↦ (hs.mul_left C₁).of_nonneg_of_le hw_nn fun m ↦ ?_,
    fun hs ↦ (hs.mul_left c₁⁻¹).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_⟩
  · calc w m * ‖c (m + 1)‖ ^ 2 ≤ (C₁ * ((m : ℝ) + 2) ^ a) * ‖c (m + 1)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hcmp m).2 (sq_nonneg _)
      _ = C₁ * (((m : ℝ) + 2) ^ a * ‖c (m + 1)‖ ^ 2) := by ring
  · calc ((m : ℝ) + 2) ^ a * ‖c (m + 1)‖ ^ 2
        = c₁⁻¹ * (c₁ * ((m : ℝ) + 2) ^ a) * ‖c (m + 1)‖ ^ 2 := by field_simp [hc₁.ne']
      _ ≤ c₁⁻¹ * (w m * ‖c (m + 1)‖ ^ 2) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hcmp m).1 (sq_nonneg _)) (inv_nonneg.mpr hc₁.le)

/-- Two-sided norm comparison for 1D weighted Dirichlet spaces when `a < 2`. -/
theorem exists_const_dirichlet1D_norm_sq_equiv {a : ℝ} (ha : a < 2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f (ball (0 : ℂ) 1) →
      Integrable (fun z ↦ ‖deriv f z‖ ^ 2) (weightedDiskAreaMeasure (1 - a)) →
        c * (‖f 0‖ ^ 2 + ∫ z, ‖deriv f z‖ ^ 2 ∂weightedDiskAreaMeasure (1 - a)) ≤
          (∑' k : ℕ, ((k : ℝ) + 1) ^ a *
            ‖iteratedDeriv k f 0 / ((k.factorial : ℕ) : ℂ)‖ ^ 2) ∧
        (∑' k : ℕ, ((k : ℝ) + 1) ^ a *
            ‖iteratedDeriv k f 0 / ((k.factorial : ℕ) : ℂ)‖ ^ 2) ≤
          C * (‖f 0‖ ^ 2 + ∫ z, ‖deriv f z‖ ^ 2 ∂weightedDiskAreaMeasure (1 - a)) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hcmp⟩ := exists_shiftedGammaRatio_bounds_oneDim ha
  refine ⟨min 1 C₁⁻¹, max 1 c₁⁻¹, lt_min zero_lt_one (inv_pos.mpr hC₁),
    lt_max_of_lt_left zero_lt_one, fun f hf hint ↦ ?_⟩
  let c : ℕ → ℂ := fun m ↦ iteratedDeriv m f 0 / ((m.factorial : ℕ) : ℂ)
  have hsum_dir : Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ a * ‖c k‖ ^ 2 :=
    (satisfiesPolydiscDirichletBound_fin1_iff a hf).mp
      ((satisfiesPolydiscDirichletBound_fin1_iff_integrable_of_lt_two ha hf).mpr hint)
  let w : ℕ → ℝ := fun m ↦
    (Real.Gamma ((m : ℝ) + 1) * Real.Gamma (2 - a) / Real.Gamma ((m : ℝ) + 3 - a)) *
      ((m : ℝ) + 1) ^ 2
  have hw_nn : ∀ m : ℕ, 0 ≤ w m * ‖c (m + 1)‖ ^ 2 := fun m ↦ by
    dsimp [w]
    exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
      (Real.Gamma_pos_of_pos (by linarith)).le) (Real.Gamma_pos_of_pos (by linarith)).le)
      (sq_nonneg _)) (sq_nonneg _)
  have hint_eq : ENNReal.ofReal (∫ z, ‖deriv f z‖ ^ 2 ∂weightedDiskAreaMeasure (1 - a)) =
      ∑' m : ℕ, ENNReal.ofReal (w m * ‖c (m + 1)‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_norm_deriv_sq_weightedDiskAreaMeasure_eq_tsum ha hf
  have hsum_w : Summable fun m : ℕ ↦ w m * ‖c (m + 1)‖ ^ 2 :=
    (tsum_ofReal_lt_top_iff_summable hw_nn).mp (hint_eq ▸ ENNReal.ofReal_lt_top)
  have hint_tsum : ∫ z, ‖deriv f z‖ ^ 2 ∂weightedDiskAreaMeasure (1 - a) =
      ∑' m : ℕ, w m * ‖c (m + 1)‖ ^ 2 := by
    have h1 := hint_eq; rw [← ENNReal.ofReal_tsum_of_nonneg hw_nn hsum_w] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
      (tsum_nonneg hw_nn)).mp h1
  have hsplit : ∑' k : ℕ, ((k : ℝ) + 1) ^ a * ‖c k‖ ^ 2 =
      ‖f 0‖ ^ 2 + ∑' m : ℕ, ((m : ℝ) + 2) ^ a * ‖c (m + 1)‖ ^ 2 := by
    rw [hsum_dir.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, one_mul, c, Nat.factorial_zero,
      Nat.cast_one, iteratedDeriv_zero, div_one]
    congr 1; exact tsum_congr fun m ↦ by
      rw [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
  have hsum_shift : Summable fun m : ℕ ↦ ((m : ℝ) + 2) ^ a * ‖c (m + 1)‖ ^ 2 :=
    ((summable_nat_add_iff 1).mpr hsum_dir).congr fun m ↦ by
      rw [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
  have hw_nn_sum : 0 ≤ ∑' m : ℕ, w m * ‖c (m + 1)‖ ^ 2 := tsum_nonneg hw_nn
  rw [hint_tsum, hsplit]
  have hlow : C₁⁻¹ * ∑' m : ℕ, w m * ‖c (m + 1)‖ ^ 2 ≤
      ∑' m : ℕ, ((m : ℝ) + 2) ^ a * ‖c (m + 1)‖ ^ 2 := by
    rw [← tsum_mul_left]
    exact (hsum_w.mul_left C₁⁻¹).tsum_le_tsum (fun m ↦ by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((inv_mul_le_iff₀ hC₁).mpr (hcmp m).2)
        (sq_nonneg _)) hsum_shift
  have hup : ∑' m : ℕ, ((m : ℝ) + 2) ^ a * ‖c (m + 1)‖ ^ 2 ≤
      c₁⁻¹ * ∑' m : ℕ, w m * ‖c (m + 1)‖ ^ 2 := by
    rw [← tsum_mul_left]
    exact hsum_shift.tsum_le_tsum (fun m ↦ by
      calc ((m : ℝ) + 2) ^ a * ‖c (m + 1)‖ ^ 2 ≤ (c₁⁻¹ * w m) * ‖c (m + 1)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ hc₁).mpr (hcmp m).1) (sq_nonneg _)
        _ = c₁⁻¹ * (w m * ‖c (m + 1)‖ ^ 2) := by ring) (hsum_w.mul_left c₁⁻¹)
  refine ⟨?_, ?_⟩
  · have h1 : min 1 C₁⁻¹ * ‖f 0‖ ^ 2 ≤ 1 * ‖f 0‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h2 : min 1 C₁⁻¹ * ∑' m, w m * ‖c (m + 1)‖ ^ 2 ≤ C₁⁻¹ * ∑' m, w m * ‖c (m + 1)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hw_nn_sum
    linarith
  · have h1 : 1 * ‖f 0‖ ^ 2 ≤ max 1 c₁⁻¹ * ‖f 0‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h2 : c₁⁻¹ * ∑' m, w m * ‖c (m + 1)‖ ^ 2 ≤ max 1 c₁⁻¹ * ∑' m, w m * ‖c (m + 1)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hw_nn_sum
    linarith

private lemma weightedDiskAreaMeasure_zero_eq :
    weightedDiskAreaMeasure (0 : ℝ) = diskAreaMeasure := by
  rw [weightedDiskAreaMeasure_def]
  simp only [Real.rpow_zero, ENNReal.ofReal_one]
  exact withDensity_one

/-- Exact unweighted derivative integrability equivalence at `a = 1`:
`∫ z, ‖deriv f z‖^2 dA(z)` is finite iff `∑' m, (m + 1) * ‖c (m + 1)‖^2` converges. -/
theorem integrable_norm_deriv_sq_diskAreaMeasure_iff {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    Integrable (fun z ↦ ‖deriv f z‖ ^ 2) diskAreaMeasure ↔
      Summable fun m : ℕ ↦ ((m : ℝ) + 1) *
        ‖iteratedDeriv (m + 1) f 0 / (((m + 1).factorial : ℕ) : ℂ)‖ ^ 2 := by
  have h1 := satisfiesPolydiscDirichletBound_fin1_iff_integrable_of_lt_two (a := 1) (by norm_num) hf
  rw [show (1 - (1 : ℝ)) = 0 by ring, weightedDiskAreaMeasure_zero_eq,
    satisfiesPolydiscDirichletBound_fin1_iff 1 hf] at h1
  simp_rw [Real.rpow_one] at h1
  rw [← h1, ← summable_nat_add_iff 1]
  simp_rw [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
  constructor
  · intro hs; exact hs.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ by
      have : (m : ℝ) + 1 ≤ (m : ℝ) + 2 := by linarith
      gcongr
  · intro hs; refine (hs.mul_left 2).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    have hle : (m : ℝ) + 2 ≤ 2 * ((m : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    calc ((m : ℝ) + 2) * _ ≤ (2 * ((m : ℝ) + 1)) * _ := by gcongr
      _ = 2 * (((m : ℝ) + 1) * _) := by ring

/-- Exact `a = 1` derivative area identity: `∫ ‖deriv f‖^2 dA = ∑' m, (m + 1) * ‖c (m + 1)‖^2`. -/
theorem integral_norm_deriv_sq_diskAreaMeasure_eq_tsum {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hint : Integrable (fun z ↦ ‖deriv f z‖ ^ 2) diskAreaMeasure) :
    ∫ z, ‖deriv f z‖ ^ 2 ∂diskAreaMeasure =
      ∑' m : ℕ, ((m : ℝ) + 1) *
        ‖iteratedDeriv (m + 1) f 0 / (((m + 1).factorial : ℕ) : ℂ)‖ ^ 2 := by
  have hs := (integrable_norm_deriv_sq_diskAreaMeasure_iff hf).mp hint
  have hlin := lintegral_norm_deriv_sq_weightedDiskAreaMeasure_eq_tsum (a := 1) (by norm_num) hf
  rw [show (1 - (1 : ℝ)) = 0 by ring, weightedDiskAreaMeasure_zero_eq] at hlin
  have hw (m : ℕ) :
      Real.Gamma ((m : ℝ) + 1) * Real.Gamma (2 - 1) / Real.Gamma ((m : ℝ) + 3 - 1) *
          ((m : ℝ) + 1) ^ 2 = (m : ℝ) + 1 := by
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [show (2 - (1 : ℝ)) = 1 by norm_num, Real.Gamma_one, mul_one,
      show (m : ℝ) + 3 - 1 = ((m : ℝ) + 1) + 1 by ring, Real.Gamma_add_one hm1.ne']
    have hgm : Real.Gamma ((m : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos hm1).ne'
    field_simp [hgm, hm1.ne']
  simp_rw [hw] at hlin
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _),
    ← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hs] at hlin
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
    (tsum_nonneg fun _ ↦ by positivity)).mp hlin

/-- Exact `a = 1` Dirichlet decomposition: `∑' k, (k + 1) * ‖c k‖^2 = ∑' k, ‖c k‖^2 + ∫ |f'|^2`. -/
theorem tsum_dirichlet1_eq_sum_sq_add_integral {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hs : Summable fun k : ℕ ↦ ((k : ℝ) + 1) *
      ‖iteratedDeriv k f 0 / ((k.factorial : ℕ) : ℂ)‖ ^ 2) :
    (∑' k : ℕ, ((k : ℝ) + 1) * ‖iteratedDeriv k f 0 / ((k.factorial : ℕ) : ℂ)‖ ^ 2) =
      (∑' k : ℕ, ‖iteratedDeriv k f 0 / ((k.factorial : ℕ) : ℂ)‖ ^ 2) +
        ∫ z, ‖deriv f z‖ ^ 2 ∂diskAreaMeasure := by
  let c : ℕ → ℂ := fun m ↦ iteratedDeriv m f 0 / ((m.factorial : ℕ) : ℂ)
  have h1 := satisfiesPolydiscDirichletBound_fin1_iff_integrable_of_lt_two (a := 1) (by norm_num) hf
  rw [show (1 - (1 : ℝ)) = 0 by ring, weightedDiskAreaMeasure_zero_eq,
    satisfiesPolydiscDirichletBound_fin1_iff 1 hf] at h1
  simp_rw [Real.rpow_one] at h1
  have hint := h1.mp hs
  have hs0 : Summable fun k : ℕ ↦ ‖c k‖ ^ 2 :=
    hs.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦
      le_mul_of_one_le_left (sq_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hsm : Summable fun k : ℕ ↦ (k : ℝ) * ‖c k‖ ^ 2 :=
    hs.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have heq : (fun k : ℕ ↦ ((k : ℝ) + 1) * ‖c k‖ ^ 2) =
      fun k ↦ ‖c k‖ ^ 2 + (k : ℝ) * ‖c k‖ ^ 2 := funext fun k ↦ by ring
  rw [heq, Summable.tsum_add hs0 hsm, integral_norm_deriv_sq_diskAreaMeasure_eq_tsum hf hint]
  congr 1
  rw [hsm.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_add]
  exact tsum_congr fun m ↦ by rw [Nat.cast_add, Nat.cast_one]

private lemma continuous_finset_sum_local {X ι E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) (f : ι → X → E) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- One-dimensional endpoint `a = 2`: `f ∈ D₂(𝔻)` iff `deriv f ∈ H²(𝔻)`. -/
theorem satisfiesPolydiscDirichletBound_two_fin1_iff {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    PaperLib.Analysis.PolydiscDirichletSpace.SatisfiesPolydiscDirichletBound (fun _ : Fin 1 ↦ 2)
        (fun z ↦ f (z 0)) ↔
      DiskHardySpace.SatisfiesHardyBound 2 (deriv f) := by
  let c : ℕ → ℂ := fun m ↦ iteratedDeriv m f 0 / ((m.factorial : ℕ) : ℂ)
  rw [satisfiesPolydiscDirichletBound_fin1_iff 2 hf, DiskHardySpace.satisfiesHardyBound_iff]
  have hshift : (Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ (2 : ℝ) * ‖c k‖ ^ 2) ↔
      Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ 2 * ‖c (m + 1)‖ ^ 2 := by
    rw [← summable_nat_add_iff 1]
    simp_rw [Real.rpow_two, Nat.cast_add, Nat.cast_one]
    refine ⟨fun hs ↦ hs.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_,
      fun hs ↦ (hs.mul_left 4).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_⟩
    · have : (m : ℝ) + 1 ≤ (m : ℝ) + 1 + 1 := by linarith
      gcongr
    · have hle : (m : ℝ) + 1 + 1 ≤ 2 * ((m : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) m]
      calc ((m : ℝ) + 1 + 1) ^ 2 * ‖c (m + 1)‖ ^ 2 ≤ (2 * ((m : ℝ) + 1)) ^ 2 * ‖c (m + 1)‖ ^ 2 := by
            gcongr
        _ = 4 * (((m : ℝ) + 1) ^ 2 * ‖c (m + 1)‖ ^ 2) := by ring
  rw [hshift]
  constructor
  · intro hs
    refine ⟨∑' m : ℕ, ((m : ℝ) + 1) ^ 2 * ‖c (m + 1)‖ ^ 2, fun r hr ↦ ?_⟩
    rw [radialMean_two_deriv_oneDim_eq_tsum hf hr.1 hr.2]
    have hle (m : ℕ) : ((m : ℝ) + 1) ^ 2 * r ^ (2 * m) * ‖c (m + 1)‖ ^ 2 ≤
        ((m : ℝ) + 1) ^ 2 * ‖c (m + 1)‖ ^ 2 := by
      have hrp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 (by linarith [hr.2])
      rw [mul_assoc, mul_comm (r ^ (2 * m)), ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hrp (by positivity) |>.trans_eq (mul_one _)
    exact (hs.of_nonneg_of_le (fun _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _)
      (pow_nonneg hr.1 _)) (sq_nonneg _)) hle).tsum_le_tsum hle hs
  · rintro ⟨M, hM⟩
    refine summable_of_sum_le (c := M) (fun _ ↦ by positivity) fun s ↦ ?_
    by_cases hne : s.Nonempty
    · have hcont : Continuous fun r : ℝ ↦
          ∑ m ∈ s, ((m : ℝ) + 1) ^ 2 * r ^ (2 * m) * ‖c (m + 1)‖ ^ 2 :=
        continuous_finset_sum_local s _ fun m _ ↦
          (continuous_const.mul (continuous_pow (2 * m))).mul continuous_const
      have htend : Tendsto (fun r : ℝ ↦
          ∑ m ∈ s, ((m : ℝ) + 1) ^ 2 * r ^ (2 * m) * ‖c (m + 1)‖ ^ 2)
          (𝓝[<] (1 : ℝ)) (𝓝 (∑ m ∈ s, ((m : ℝ) + 1) ^ 2 * ‖c (m + 1)‖ ^ 2)) := by
        simpa using (hcont.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto htend ?_
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      calc ∑ m ∈ s, ((m : ℝ) + 1) ^ 2 * r ^ (2 * m) * ‖c (m + 1)‖ ^ 2
          ≤ ∑' m : ℕ, ((m : ℝ) + 1) ^ 2 * r ^ (2 * m) * ‖c (m + 1)‖ ^ 2 :=
            (summable_oneDim_deriv_coeff_sq hf hr.1 hr.2).sum_le_tsum s fun _ _ ↦
              mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hr.1 _)) (sq_nonneg _)
        _ = DiskHardySpace.radialMean 2 (deriv f) r :=
            (radialMean_two_deriv_oneDim_eq_tsum hf hr.1 hr.2).symm
        _ ≤ M := hM r hr
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact (DiskHardySpace.radialMean_def 2 (deriv f) 0 ▸ integral_nonneg fun _ ↦
        Real.rpow_nonneg (norm_nonneg _) 2).trans (hM 0 ⟨le_rfl, zero_lt_one⟩)

end Complex
