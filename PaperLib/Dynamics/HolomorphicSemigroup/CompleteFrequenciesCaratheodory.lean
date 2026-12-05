module

public import PaperLib.Dynamics.HolomorphicSemigroup.CaratheodoryKoenigsTopology

import PaperLib.Analysis.Complex.PolydiskHardy.Basic
import PaperLib.Analysis.Complex.RationalApproximation
import PaperLib.Analysis.Fourier.Summability.Convergence
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Montel.Basic
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Topology.ConnectedComponents

/-!
# Complete Exponential Frequencies on Carathéodory Koenigs Domains

This module proves unconditionally in Lean with standard axioms that every Carathéodory Koenigs
domain `Ω ⊆ ℂ` (`interior (closure Ω) = Ω`) with bounded imaginary projection and at most two
complementary components in `closure Ωᶜ` satisfies `Complex.HasWeakStarCompleteFrequencies Ω`
(Bracci–Gallardo-Gutiérrez–Yakubovich, *J. Eur. Math. Soc.*, 2024, Theorem 1.1) and hence
norm-density of bounded exponential pullbacks in `Complex.DiskHardySpace p` (`1 ≤ p < ∞`):

1. **Bounded Pointwise Weak-Star Convergence
   (`Complex.tendsto_boundaryPairing_of_uniform_bdd_of_tendsto_pointwise`)**:
   uniformly bounded holomorphic functions on `Metric.ball (0 : ℂ) 1` converging pointwise on the
   disc converge in the weak-star pairing against every `ψ ∈ L^1(𝕋)`, proved via Fejér–Cesàro
   `L^1` approximation and Cauchy-integral convergence of Taylor coefficients.
2. **Carathéodory–Farrell Bounded Pointwise Polynomial Approximation
   (`Complex.caratheodory_farrell_polynomial_approx`)**:
   for every bounded, nonempty, open, simply connected Carathéodory domain `D ⊆ ℂ` with
   `interior (closure D) = D` and connected `(closure D)ᶜ`, every bounded holomorphic function on
   `D` is the pointwise limit on `D` of a uniformly bounded sequence of complex polynomials, proved
   via decreasing simply connected outer neighborhoods `D_n ⊇ closure D`, Montel + Hurwitz
   subsequential convergence of normalized Riemann maps, and Runge polynomial approximation.
3. **Complete Frequencies on Carathéodory Koenigs Domains
   (`Complex.IsKoenigsDomain.hasWeakStarCompleteFrequencies_of_bdd_im`,
   `Complex.IsKoenigsDomain.dense_span_exp_diskHardySpace_of_bdd_im`)**:
   combines affine sub-strip rescaling (`Complex.exists_affine_koenigsDomain_subset_piDivFour`),
   the horizontal-strip resolvent annihilation `Complex.boundaryPairing_sechMulTanhHalfPow_eq_zero`,
   Carathéodory–Farrell polynomial approximation on `tanhHalf '' Ω₀`, and Hardy pullback duality.

## Main declarations

- `Complex.tendsto_boundaryPairing_of_uniform_bdd_of_tendsto_pointwise`
- `Complex.caratheodory_farrell_polynomial_approx`
- `Complex.IsKoenigsDomain.hasWeakStarCompleteFrequencies_of_bdd_im`
- `Complex.IsKoenigsDomain.dense_span_exp_diskHardySpace_of_bdd_im`
-/

public section

noncomputable section

open AddCircle Bornology Filter MeasureTheory Metric PolydiscHardyCore Polynomial Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal Interval NNReal Real

namespace Complex

/-! ### Section 1: Bounded Pointwise Weak-Star Convergence on the Unit Disc -/

section WeakStarPointwiseLimit

private instance instFactZeroLtOneCar : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private instance instFactOneLeOneCar : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩

private lemma integrable_mul_of_ae_norm_le'' {a u : AddCircle (1 : ℝ) → ℂ} {B : ℝ}
    (ha : Integrable a unitCircleMeasure) (hu_m : AEStronglyMeasurable u unitCircleMeasure)
    (hu_bd : ∀ᵐ θ ∂unitCircleMeasure, ‖u θ‖ ≤ B) :
    Integrable (fun θ ↦ a θ * u θ) unitCircleMeasure :=
  Integrable.mono' (ha.norm.const_mul (max B 0)) (ha.aestronglyMeasurable.mul hu_m)
    (hu_bd.mono fun θ hθ ↦ by
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hθ.trans (le_max_left B 0)) (norm_nonneg _))

private lemma norm_integral_sub_mul_le'' {a b u : AddCircle (1 : ℝ) → ℂ} {B : ℝ}
    (ha : Integrable a unitCircleMeasure) (hb : Integrable b unitCircleMeasure)
    (hu_m : AEStronglyMeasurable u unitCircleMeasure)
    (hu_bd : ∀ᵐ θ ∂unitCircleMeasure, ‖u θ‖ ≤ B) :
    ‖∫ θ, a θ * u θ ∂unitCircleMeasure - ∫ θ, b θ * u θ ∂unitCircleMeasure‖ ≤
      (∫ θ, ‖a θ - b θ‖ ∂unitCircleMeasure) * B := by
  have hint_a := integrable_mul_of_ae_norm_le'' ha hu_m hu_bd
  have hint_b := integrable_mul_of_ae_norm_le'' hb hu_m hu_bd
  rw [← integral_sub hint_a hint_b, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (hint_a.sub hint_b).norm ((ha.sub hb).norm.mul_const B) ?_)
  filter_upwards [hu_bd] with θ hθ
  change ‖a θ * u θ - b θ * u θ‖ ≤ ‖a θ - b θ‖ * B
  rw [← sub_mul, norm_mul]; exact mul_le_mul_of_nonneg_left hθ (norm_nonneg _)

private lemma taylorCoeffCLM_ofBoundedHolomorphic_eq_circleIntegral
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hbd : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M) (m : ℕ) :
    DiskHardySpace.taylorCoeffCLM 2 m (DiskHardySpace.ofBoundedHolomorphic 2 hf hbd) =
      (2 * Real.pi * I)⁻¹ *
        ∮ z in C(0, (1 / 2 : ℝ)), (1 / (z - 0) ^ (m + 1)) • f z := by
  let h : DiskHardySpace 2 := DiskHardySpace.ofBoundedHolomorphic 2 hf hbd
  have hdiff : DifferentiableOn ℂ h (closedBall (0 : ℂ) (1 / 2)) :=
    h.differentiableOn.mono (closedBall_subset_ball (by norm_num))
  have hci := hdiff.circleIntegral_one_div_sub_pow_smul m
    (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
  have hci_eq : ∮ z in C(0, (1 / 2 : ℝ)), (1 / (z - 0) ^ (m + 1)) • h z =
      ∮ z in C(0, (1 / 2 : ℝ)), (1 / (z - 0) ^ (m + 1)) • f z := by
    refine circleIntegral.integral_congr (by norm_num : (0 : ℝ) ≤ 1 / 2) fun z hz ↦ ?_
    have hz_ball : z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; norm_num
    rw [DiskHardySpace.ofBoundedHolomorphic_apply_of_mem 2 hf hbd hz_ball]
  rw [← hci_eq, DiskHardySpace.taylorCoeffCLM_eq_iteratedDeriv, hci, smul_eq_mul]
  have h2piI : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hm_fac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  change (m.factorial : ℂ)⁻¹ * iteratedDeriv m h 0 =
    (2 * Real.pi * I)⁻¹ * (2 * Real.pi * I / m.factorial * iteratedDeriv m h 0)
  field_simp [h2piI, hm_fac]

private lemma tendsto_taylorCoeffCLM_of_uniform_bdd_of_tendsto_pointwise
    {F : ℕ → ℂ → ℂ} (hF : ∀ n, DifferentiableOn ℂ (F n) (ball (0 : ℂ) 1))
    {M : ℝ} (hbd : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, ‖F n z‖ ≤ M)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_bd : ∃ M_g : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M_g)
    (htend : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n : ℕ ↦ F n z) atTop (𝓝 (g z)))
    (m : ℕ) :
    Tendsto (fun n : ℕ ↦ DiskHardySpace.taylorCoeffCLM 2 m
        (DiskHardySpace.ofBoundedHolomorphic 2 (hF n) ⟨M, hbd n⟩))
      atTop
      (𝓝 (DiskHardySpace.taylorCoeffCLM 2 m (DiskHardySpace.ofBoundedHolomorphic 2 hg hg_bd))) := by
  simp_rw [taylorCoeffCLM_ofBoundedHolomorphic_eq_circleIntegral]
  refine tendsto_const_nhds.mul ?_
  simp_rw [circleIntegral_def_Icc]
  have hder_cont : Continuous (fun θ : ℝ ↦ deriv (circleMap 0 (1 / 2)) θ) := by
    simp_rw [deriv_circleMap]; fun_prop
  have hcont_g : ContinuousOn (fun θ : ℝ ↦ deriv (circleMap 0 (1 / 2)) θ •
      ((1 / (circleMap 0 (1 / 2) θ - 0) ^ (m + 1)) • g (circleMap 0 (1 / 2) θ)))
      (Icc 0 (2 * Real.pi)) := by
    have hmaps : MapsTo (circleMap 0 (1 / 2)) (Icc 0 (2 * Real.pi)) (ball (0 : ℂ) 1) :=
      fun θ _ ↦ by rw [mem_ball_zero_iff, norm_circleMap_zero]; norm_num
    have hne : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), (circleMap 0 (1 / 2) θ - 0) ^ (m + 1) ≠ 0 :=
      fun _ _ ↦ pow_ne_zero _ (sub_ne_zero.mpr (circleMap_ne_center (by norm_num)))
    exact hder_cont.continuousOn.smul
      ((continuousOn_const.div ((Continuous.continuousOn (by fun_prop)).pow _) hne).smul
        (hg.continuousOn.comp (Continuous.continuousOn (by fun_prop)) hmaps))
  have hmeas_F : ∀ n : ℕ, AEStronglyMeasurable (fun θ : ℝ ↦ deriv (circleMap 0 (1 / 2)) θ •
      ((1 / (circleMap 0 (1 / 2) θ - 0) ^ (m + 1)) • F n (circleMap 0 (1 / 2) θ)))
      (volume.restrict (Icc 0 (2 * Real.pi))) := fun n ↦ by
    have hmaps : MapsTo (circleMap 0 (1 / 2)) (Icc 0 (2 * Real.pi)) (ball (0 : ℂ) 1) :=
      fun θ _ ↦ by rw [mem_ball_zero_iff, norm_circleMap_zero]; norm_num
    have hne : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), (circleMap 0 (1 / 2) θ - 0) ^ (m + 1) ≠ 0 :=
      fun _ _ ↦ pow_ne_zero _ (sub_ne_zero.mpr (circleMap_ne_center (by norm_num)))
    exact (hder_cont.continuousOn.smul
      ((continuousOn_const.div ((Continuous.continuousOn (by fun_prop)).pow _) hne).smul
        ((hF n).continuousOn.comp (Continuous.continuousOn (by fun_prop)) hmaps))
      ).aestronglyMeasurable measurableSet_Icc
  set Kbound : ℝ := (1 / 2 : ℝ) * ((2 : ℝ) ^ (m + 1) * max M 0)
  have hK_int : Integrable (fun _ : ℝ ↦ Kbound) (volume.restrict (Icc 0 (2 * Real.pi))) :=
    (integrableOn_const (C := Kbound) (hs := isCompact_Icc.measure_lt_top.ne))
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ Kbound)
    hmeas_F hK_int (fun n ↦ ?_) (Eventually.of_forall fun θ ↦ ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with θ _
    have hz_ball : circleMap 0 (1 / 2) θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_circleMap_zero]; norm_num
    have hnorm_cm : ‖circleMap 0 (1 / 2) θ‖ = 1 / 2 := by rw [norm_circleMap_zero]; norm_num
    rw [smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, deriv_circleMap, norm_mul,
      norm_circleMap_zero, Complex.norm_I, mul_one, norm_div, norm_one, sub_zero, norm_pow,
      hnorm_cm]
    have hpow_eq : (1 : ℝ) / (1 / 2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (m + 1) := by
      rw [one_div, one_div, inv_pow, inv_inv]
    rw [hpow_eq, abs_of_pos (by positivity)]
    dsimp [Kbound]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((hbd n _ hz_ball).trans (le_max_left M 0)) (by positivity))
      (by positivity)
  · have hz_ball : circleMap 0 (1 / 2) θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_circleMap_zero]; norm_num
    exact tendsto_const_nhds.smul (tendsto_const_nhds.smul (htend _ hz_ball))

/-- **Bounded Pointwise Weak-Star Convergence on the Unit Disc**: if `(F n)` are uniformly bounded
holomorphic functions on `Metric.ball (0 : ℂ) 1` converging pointwise on `ball 0 1` to a bounded
holomorphic function `g`, then the boundary pairings against every `ψ ∈ L^1(𝕋, unitCircleMeasure)`
converge to the boundary pairing of `g`. -/
theorem tendsto_boundaryPairing_of_uniform_bdd_of_tendsto_pointwise
    {ψ : AddCircle (1 : ℝ) → ℂ} (hψ : Integrable ψ unitCircleMeasure)
    {F : ℕ → ℂ → ℂ} (hF : ∀ n, DifferentiableOn ℂ (F n) (ball (0 : ℂ) 1))
    {M : ℝ} (hbd : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, ‖F n z‖ ≤ M)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_bd : ∃ M_g : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M_g)
    (htend : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n : ℕ ↦ F n z) atTop (𝓝 (g z))) :
    Tendsto (fun n : ℕ ↦ ∫ θ, ψ θ *
      (DiskHardySpace.boundaryLp 2 (DiskHardySpace.ofBoundedHolomorphic 2 (hF n) ⟨M, hbd n⟩) :
        AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure)
      atTop
      (𝓝 (∫ θ, ψ θ *
        (DiskHardySpace.boundaryLp 2 (DiskHardySpace.ofBoundedHolomorphic 2 hg hg_bd) :
          AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure)) := by
  rcases hg_bd with ⟨M_g, hM_g⟩
  set B : ℝ := max (max M 0) (max M_g 0) + 1
  have hB_pos : 0 < B := by dsimp [B]; positivity
  set bv_F : ℕ → Lp ℂ (ENNReal.ofReal 2) unitCircleMeasure := fun n ↦
    DiskHardySpace.boundaryLp 2 (DiskHardySpace.ofBoundedHolomorphic 2 (hF n) ⟨M, hbd n⟩)
  set bv_g : Lp ℂ (ENNReal.ofReal 2) unitCircleMeasure :=
    DiskHardySpace.boundaryLp 2 (DiskHardySpace.ofBoundedHolomorphic 2 hg ⟨M_g, hM_g⟩)
  have hbv_F_le : ∀ n : ℕ, ∀ᵐ θ ∂unitCircleMeasure,
      ‖(bv_F n : AddCircle (1 : ℝ) → ℂ) θ‖ ≤ B := fun n ↦
    (ae_norm_boundaryLp_ofBoundedHolomorphic_le (hF n) ⟨M, hbd n⟩ (hbd n)).mono fun _ hθ ↦ by
      dsimp [B]; linarith [le_max_left (max M 0) (max M_g 0)]
  have hbv_g_le : ∀ᵐ θ ∂unitCircleMeasure, ‖(bv_g : AddCircle (1 : ℝ) → ℂ) θ‖ ≤ B :=
    (ae_norm_boundaryLp_ofBoundedHolomorphic_le hg ⟨M_g, hM_g⟩ hM_g).mono fun _ hθ ↦ by
      dsimp [B]; linarith [le_max_right (max M 0) (max M_g 0)]
  have hces : Tendsto (fun N : ℕ ↦
      ∫ θ, ‖ψ θ - AddCircle.circleCesaroMean (T := (1 : ℝ)) N ψ θ‖ ∂unitCircleMeasure)
      atTop (𝓝 0) := by
    have hel := AddCircle.tendsto_eLpNorm_circleCesaroMean_sub (T := (1 : ℝ)) (p := (1 : ℝ≥0∞))
      le_rfl ENNReal.one_ne_top
      (memLp_one_iff_integrable.mpr (by simpa [unitCircleMeasure_def] using hψ))
    have hsub_eq : ∀ N : ℕ, ENNReal.ofReal
        (∫ θ, ‖ψ θ - AddCircle.circleCesaroMean (T := (1 : ℝ)) N ψ θ‖ ∂unitCircleMeasure) =
        eLpNorm (AddCircle.circleCesaroMean (T := (1 : ℝ)) N ψ - ψ) 1 haarAddCircle := fun N ↦ by
      have hint_ces :
          Integrable (AddCircle.circleCesaroMean (T := (1 : ℝ)) N ψ) unitCircleMeasure :=
        (AddCircle.continuous_circleCesaroMean N ψ).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have hint_diff : Integrable
          (AddCircle.circleCesaroMean (T := (1 : ℝ)) N ψ - ψ) unitCircleMeasure := hint_ces.sub hψ
      rw [← unitCircleMeasure_def, eLpNorm_one_eq_lintegral_eNorm hint_diff.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hint_diff]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      dsimp only; rw [Pi.sub_apply, norm_sub_rev]
    have hto := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hel
    rw [ENNReal.toReal_zero] at hto
    refine hto.congr fun N ↦ ?_
    simp only [Function.comp_apply]
    rw [← hsub_eq N, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hces) (ε / (3 * B)) (by positivity)
  have hN_sp := hN N le_rfl
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hN_sp
  set P : AddCircle (1 : ℝ) → ℂ := AddCircle.circleCesaroMean (T := (1 : ℝ)) N ψ
  have hP_int : Integrable P unitCircleMeasure :=
    (AddCircle.continuous_circleCesaroMean N ψ).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hP_sum_pairing : ∀ (u : AddCircle (1 : ℝ) → ℂ),
      AEStronglyMeasurable u unitCircleMeasure → (∀ᵐ θ ∂unitCircleMeasure, ‖u θ‖ ≤ B) →
      ∫ θ, P θ * u θ ∂unitCircleMeasure =
        ∑ k ∈ Finset.Ioo (-(N : ℤ)) N,
          (((1 - |(k : ℝ)| / N : ℝ) : ℂ) * fourierCoeff ψ k) *
            ∫ θ, (fourier (T := (1 : ℝ)) k θ : ℂ) * u θ ∂unitCircleMeasure :=
    fun u hu_m hu_bd ↦ by
      have hterm_int : ∀ k ∈ Finset.Ioo (-(N : ℤ)) N,
          Integrable (fun θ : AddCircle (1 : ℝ) ↦
            (((1 - |(k : ℝ)| / N : ℝ) : ℂ) * fourierCoeff ψ k) *
              ((fourier (T := (1 : ℝ)) k θ : ℂ) * u θ)) unitCircleMeasure := fun k _ ↦ by
        refine (integrable_mul_of_ae_norm_le''
          ((fourier (T := (1 : ℝ)) k).continuous.integrable_of_hasCompactSupport
            (.of_compactSpace _)) hu_m hu_bd).const_mul _
      have hsum_eq : (fun θ : AddCircle (1 : ℝ) ↦ P θ * u θ) = fun θ ↦
          ∑ k ∈ Finset.Ioo (-(N : ℤ)) N,
            (((1 - |(k : ℝ)| / N : ℝ) : ℂ) * fourierCoeff ψ k) *
              ((fourier (T := (1 : ℝ)) k θ : ℂ) * u θ) := funext fun θ ↦ by
        dsimp [P]; rw [AddCircle.circleCesaroMean_eq_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_eq_mul, smul_eq_mul, fourier_apply]; ring
      rw [hsum_eq, integral_finsetSum _ hterm_int]
      exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  have hmode_eq : ∀ (f : DiskHardySpace 2) (k : ℤ),
      ∫ θ, (fourier (T := (1 : ℝ)) k θ : ℂ) *
          (DiskHardySpace.boundaryLp 2 f : AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure =
        if 0 ≤ -k then DiskHardySpace.taylorCoeffCLM 2 (-k).toNat f else 0 := fun f k ↦ by
    have hfc : fourierCoeff (DiskHardySpace.boundaryLp 2 f : AddCircle (1 : ℝ) → ℂ) (-k) =
        if 0 ≤ -k then DiskHardySpace.taylorCoeffCLM 2 (-k).toNat f else 0 := by
      by_cases hk : 0 ≤ -k
      · simp only [hk, ↓reduceIte]
        rw [← DiskHardySpace.fourierCoeff_boundaryLp_nat 2 (-k).toNat f, Int.toNat_of_nonneg hk]
      · simp only [hk, ↓reduceIte]
        exact DiskHardySpace.fourierCoeff_boundaryLp_neg 2 (not_le.mp hk) f
    rw [← hfc, fourierCoeff, unitCircleMeasure_def.symm]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only; rw [smul_eq_mul, neg_neg]
  have hP_tendsto : Tendsto (fun n : ℕ ↦ ∫ θ, P θ * (bv_F n : AddCircle (1 : ℝ) → ℂ) θ
      ∂unitCircleMeasure) atTop
      (𝓝 (∫ θ, P θ * (bv_g : AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure)) := by
    have h1 : (fun n : ℕ ↦ ∫ θ, P θ * (bv_F n : AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure) =
        fun n ↦ ∑ k ∈ Finset.Ioo (-(N : ℤ)) N,
          (((1 - |(k : ℝ)| / N : ℝ) : ℂ) * fourierCoeff ψ k) *
            (if 0 ≤ -k then DiskHardySpace.taylorCoeffCLM 2 (-k).toNat
              (DiskHardySpace.ofBoundedHolomorphic 2 (hF n) ⟨M, hbd n⟩) else 0) :=
      funext fun n ↦ by
        rw [hP_sum_pairing _ (Lp.aestronglyMeasurable _) (hbv_F_le n)]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hmode_eq _ k]
    have h2 : ∫ θ, P θ * (bv_g : AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure =
        ∑ k ∈ Finset.Ioo (-(N : ℤ)) N,
          (((1 - |(k : ℝ)| / N : ℝ) : ℂ) * fourierCoeff ψ k) *
            (if 0 ≤ -k then DiskHardySpace.taylorCoeffCLM 2 (-k).toNat
              (DiskHardySpace.ofBoundedHolomorphic 2 hg ⟨M_g, hM_g⟩) else 0) := by
      rw [hP_sum_pairing _ (Lp.aestronglyMeasurable _) hbv_g_le]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hmode_eq _ k]
    rw [h1, h2]
    let term : ℤ → ℕ → ℂ := fun k n ↦
      (((1 - |(k : ℝ)| / N : ℝ) : ℂ) * fourierCoeff ψ k) *
        (if 0 ≤ -k then DiskHardySpace.taylorCoeffCLM 2 (-k).toNat
          (DiskHardySpace.ofBoundedHolomorphic 2 (hF n) ⟨M, hbd n⟩) else 0)
    let lim : ℤ → ℂ := fun k ↦
      (((1 - |(k : ℝ)| / N : ℝ) : ℂ) * fourierCoeff ψ k) *
        (if 0 ≤ -k then DiskHardySpace.taylorCoeffCLM 2 (-k).toNat
          (DiskHardySpace.ofBoundedHolomorphic 2 hg ⟨M_g, hM_g⟩) else 0)
    have hterm_lim : ∀ k : ℤ, Tendsto (term k) atTop (𝓝 (lim k)) := fun k ↦ by
      dsimp only [term, lim]
      refine tendsto_const_nhds.mul ?_
      by_cases hk : 0 ≤ -k
      · simp only [hk, ↓reduceIte]
        exact tendsto_taylorCoeffCLM_of_uniform_bdd_of_tendsto_pointwise hF hbd hg ⟨M_g, hM_g⟩
          htend (-k).toNat
      · simp only [hk, ↓reduceIte]; exact tendsto_const_nhds
    change Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Ioo (-(N : ℤ)) N, term k n) atTop
      (𝓝 (∑ k ∈ Finset.Ioo (-(N : ℤ)) N, lim k))
    have hsum_lim : ∀ s : Finset ℤ, Tendsto (fun n : ℕ ↦ ∑ k ∈ s, term k n) atTop
        (𝓝 (∑ k ∈ s, lim k)) := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons k s hk ih =>
        simp only [Finset.sum_cons]
        exact (hterm_lim k).add ih
    exact hsum_lim _
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hP_tendsto) (ε / 3) (by positivity)
  refine ⟨M₀, fun n hn ↦ ?_⟩
  have hprod_lt : (∫ θ, ‖ψ θ - P θ‖ ∂unitCircleMeasure) * B < ε / 3 :=
    (mul_lt_mul_of_pos_right hN_sp hB_pos).trans_eq (by field_simp [hB_pos.ne'])
  have hb1 := (norm_integral_sub_mul_le'' hψ hP_int (Lp.aestronglyMeasurable (bv_F n))
    (hbv_F_le n)).trans_lt hprod_lt
  have hb3 : ‖∫ θ, P θ * (bv_g : AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure -
      ∫ θ, ψ θ * (bv_g : AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure‖ < ε / 3 := by
    rw [norm_sub_rev]
    exact (norm_integral_sub_mul_le'' hψ hP_int (Lp.aestronglyMeasurable bv_g)
      hbv_g_le).trans_lt hprod_lt
  have hb2 : ‖∫ θ, P θ * (bv_F n : AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure -
      ∫ θ, P θ * (bv_g : AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure‖ < ε / 3 := by
    simpa [dist_eq_norm] using hM₀ n hn
  rw [dist_eq_norm]
  set A₁ := ∫ θ, ψ θ * (bv_F n : AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure -
    ∫ θ, P θ * (bv_F n : AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure
  set A₂ := ∫ θ, P θ * (bv_F n : AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure -
    ∫ θ, P θ * (bv_g : AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure
  set A₃ := ∫ θ, P θ * (bv_g : AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure -
    ∫ θ, ψ θ * (bv_g : AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure
  calc ‖∫ θ, ψ θ * (bv_F n : AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure -
          ∫ θ, ψ θ * (bv_g : AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure‖
      = ‖(A₁ + A₂) + A₃‖ := congrArg norm (by dsimp [A₁, A₂, A₃]; ring)
    _ ≤ ‖A₁ + A₂‖ + ‖A₃‖ := norm_add_le _ _
    _ ≤ (‖A₁‖ + ‖A₂‖) + ‖A₃‖ := add_le_add (norm_add_le _ _) le_rfl
    _ < ε := by linarith

end WeakStarPointwiseLimit

/-! ### Section 2: Carathéodory–Farrell Bounded Pointwise Polynomial Approximation -/

section CaratheodoryFarrell

private lemma isConnected_norm_ge {S : ℝ} (hS : 0 < S) :
    IsConnected {z : ℂ | S ≤ ‖z‖} := by
  have hne : ((S : ℂ) ∈ {z : ℂ | S ≤ ‖z‖}) := by
    change S ≤ ‖(S : ℂ)‖; rw [Complex.norm_real, Real.norm_of_nonneg hS.le]
  have hpc : IsPathConnected {z : ℂ | S ≤ ‖z‖} := by
    refine ⟨(S : ℂ), hne, fun {z} hz ↦ ?_⟩
    have hz_ge : S ≤ ‖z‖ := hz
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hS hz_ge
    have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
    set w : ℂ := ((S / ‖z‖ : ℝ) : ℂ) * z
    have hw_norm : ‖w‖ = S := by
      dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hz_pos.ne']
    have hj1 : JoinedIn {z : ℂ | S ≤ ‖z‖} (S : ℂ) w := by
      refine ⟨⟨⟨fun t ↦ (S : ℂ) * Complex.exp (((t : ℝ) * Complex.arg w : ℝ) * I),
        by fun_prop⟩, by simp, ?_⟩, fun t ↦ ?_⟩
      · change (S : ℂ) * Complex.exp (((1 : ℝ) * Complex.arg w : ℝ) * I) = w
        rw [one_mul, ← hw_norm]; exact Complex.norm_mul_exp_arg_mul_I w
      · change S ≤ ‖(S : ℂ) * Complex.exp (((t : ℝ) * Complex.arg w : ℝ) * I)‖
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hS.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
    have hj2 : JoinedIn {z : ℂ | S ≤ ‖z‖} w z := by
      refine ⟨⟨⟨fun t ↦ (((1 - (t : ℝ)) * (S / ‖z‖) + (t : ℝ) : ℝ) : ℂ) * z, by fun_prop⟩,
        by simp [w], by simp⟩, fun t ↦ ?_⟩
      have hcoef : 0 < (1 - (t : ℝ)) * (S / ‖z‖) + (t : ℝ) := by
        rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
        · rw [← ht0]; simp [div_pos hS hz_pos]
        · linarith [mul_nonneg (sub_nonneg.mpr t.2.2) (div_pos hS hz_pos).le]
      change S ≤ ‖(((1 - (t : ℝ)) * (S / ‖z‖) + (t : ℝ) : ℝ) : ℂ) * z‖
      have hscal : ((1 - (t : ℝ)) * (S / ‖z‖) + (t : ℝ)) * ‖z‖ =
          (1 - (t : ℝ)) * S + (t : ℝ) * ‖z‖ := by field_simp [hz_pos.ne']
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoef.le, hscal]
      calc S = (1 - (t : ℝ)) * S + (t : ℝ) * S := by ring
        _ ≤ (1 - (t : ℝ)) * S + (t : ℝ) * ‖z‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hz_ge t.2.1)
    exact hj1.trans hj2
  exact hpc.isConnected

private lemma nonempty_frontier_of_bounded_open {W : Set ℂ}
    (hWo : IsOpen W) (hWne : W.Nonempty) (hW_bdd : Bornology.IsBounded W) :
    (frontier W).Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  have hW_closed : IsClosed W := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    have hnot : x ∉ frontier W := hemp ▸ notMem_empty x
    rw [frontier_eq_closure_inter_closure] at hnot
    exact by_contra fun hxW ↦ hnot ⟨hx, subset_closure hxW⟩
  obtain ⟨r, hr⟩ := hW_bdd.subset_closedBall 0
  have huniv : W = univ := IsClopen.eq_univ ⟨hW_closed, hWo⟩ hWne
  have hmem : ((max r 0 + 1 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) r := hr (huniv ▸ mem_univ _)
  rw [mem_closedBall_zero_iff, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ max r 0 + 1)] at hmem
  linarith [le_max_left r 0]

private lemma caratheodory_exhaustion {D : Set ℂ}
    (hD_ne : D.Nonempty) (hD_sc : IsSimplyConnected D)
    (hD_bdd : Bornology.IsBounded D) (hD_conn : IsConnected (closure D)ᶜ) :
    ∃ (w₀ : ℂ) (R : ℝ) (D_seq : ℕ → Set ℂ),
      w₀ ∈ D ∧ (1 : ℝ) ≤ R ∧ D ⊆ ball (0 : ℂ) R ∧
      (∀ n, IsOpen (D_seq n)) ∧ (∀ n, IsConnected (D_seq n)) ∧
      (∀ n, IsSimplyConnected (D_seq n)) ∧
      (∀ n, closure D ⊆ D_seq n) ∧ (∀ n, D_seq n ⊆ ball (0 : ℂ) (R + 1)) ∧
      (∀ n, D_seq (n + 1) ⊆ D_seq n) ∧
      (∀ w, w ∉ closure D → ∃ m, w ∉ closure (D_seq m)) := by
  obtain ⟨w₀, hw₀⟩ := hD_ne
  obtain ⟨R₀, hR₀⟩ := hD_bdd.subset_closedBall 0
  set R : ℝ := max R₀ 1 + 1
  have hR_ge : 1 ≤ R := by dsimp [R]; linarith [le_max_right R₀ 1]
  have hD_ball : D ⊆ ball (0 : ℂ) R := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    exact (mem_closedBall_zero_iff.mp (hR₀ hz)).trans_lt (by dsimp [R]; linarith [le_max_left R₀ 1])
  have hclD_ball : closure D ⊆ closedBall (0 : ℂ) R :=
    closure_minimal (hD_ball.trans ball_subset_closedBall) isClosed_closedBall
  let U : ℕ → Set ℂ := fun n ↦ {z : ℂ | Metric.infDist z (closure D) < ((n : ℝ) + 2)⁻¹}
  let C : ℕ → Set ℂ := fun n ↦ connectedComponentIn (U n)ᶜ ((R + 1 : ℝ) : ℂ)
  let G : ℕ → Set ℂ := fun n ↦ (C n)ᶜ
  let D_seq : ℕ → Set ℂ := fun n ↦ connectedComponentIn (G n) w₀
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦
    isOpen_lt (Metric.continuous_infDist_pt (closure D)) continuous_const
  have hclD_ne : (closure D).Nonempty := ⟨w₀, subset_closure hw₀⟩
  have hclD_sub_U : ∀ n, closure D ⊆ U n := fun n z hz ↦ by
    change Metric.infDist z (closure D) < ((n : ℝ) + 2)⁻¹
    rw [Metric.infDist_zero_of_mem hz]; positivity
  have hray_sub_Uc : ∀ n, {z : ℂ | R + 1 ≤ ‖z‖} ⊆ (U n)ᶜ := fun n z hz hU ↦ by
    have hle : 1 ≤ Metric.infDist z (closure D) :=
      (Metric.le_infDist hclD_ne).mpr fun y hy ↦ by
        have hyR : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp (hclD_ball hy)
        have hsub : ‖z‖ - ‖y‖ ≤ dist z y := by
          rw [dist_eq_norm]; exact norm_sub_norm_le z y
        have hz_ge : R + 1 ≤ ‖z‖ := hz
        linarith
    have hlt : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    change Metric.infDist z (closure D) < ((n : ℝ) + 2)⁻¹ at hU
    linarith
  have hray_conn : IsConnected {z : ℂ | R + 1 ≤ ‖z‖} := isConnected_norm_ge (by linarith)
  have hray_mem : ((R + 1 : ℝ) : ℂ) ∈ {z : ℂ | R + 1 ≤ ‖z‖} := by
    change R + 1 ≤ ‖((R + 1 : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hray_sub_C : ∀ n, {z : ℂ | R + 1 ≤ ‖z‖} ⊆ C n := fun n ↦
    hray_conn.isPreconnected.subset_connectedComponentIn hray_mem (hray_sub_Uc n)
  have hC_closed : ∀ n, IsClosed (C n) := fun n ↦ (hU_open n).isClosed_compl.connectedComponentIn
  have hC_conn : ∀ n, IsConnected (C n) := fun n ↦
    isConnected_connectedComponentIn_iff.mpr (hray_sub_Uc n hray_mem)
  have hC_unbdd : ∀ n, ¬ Bornology.IsBounded (C n) := fun n hbdd ↦ by
    obtain ⟨M, hM⟩ := hbdd.subset_closedBall 0
    have hmem : ((max M (R + 1) + 1 : ℝ) : ℂ) ∈ {z : ℂ | R + 1 ≤ ‖z‖} := by
      change R + 1 ≤ ‖((max M (R + 1) + 1 : ℝ) : ℂ)‖
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith [le_max_right M (R + 1)]
    have hle := mem_closedBall_zero_iff.mp (hM (hray_sub_C n hmem))
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
    linarith [le_max_left M (R + 1)]
  have hG_open : ∀ n, IsOpen (G n) := fun n ↦ (hC_closed n).isOpen_compl
  have hU_sub_G : ∀ n, U n ⊆ G n := fun n z hz hC ↦
    connectedComponentIn_subset (U n)ᶜ _ hC hz
  have hG_ball : ∀ n, G n ⊆ ball (0 : ℂ) (R + 1) := fun n z hz ↦ by
    by_contra hnot
    rw [mem_ball_zero_iff, not_lt] at hnot
    exact hz (hray_sub_C n hnot)
  have hG_fill : ∀ n, TauCeti.filledHull (G n) = G n := fun n ↦
    TauCeti.filledHull_eq_self (compl_compl (C n) ▸ (hC_conn n).isPreconnected)
      (compl_compl (C n) ▸ hC_unbdd n)
  have hclD_conn : IsConnected (closure D) := by
    have hD_pre : IsPreconnected D := by
      let _ : SimplyConnectedSpace D := hD_sc
      exact isPreconnected_iff_preconnectedSpace.mpr inferInstance
    have hD_conn_D : IsConnected D := ⟨⟨w₀, hw₀⟩, hD_pre⟩
    exact hD_conn_D.closure
  have hclD_sub_D : ∀ n, closure D ⊆ D_seq n := fun n ↦
    hclD_conn.isPreconnected.subset_connectedComponentIn (subset_closure hw₀)
      ((hclD_sub_U n).trans (hU_sub_G n))
  have hD_open' : ∀ n, IsOpen (D_seq n) := fun n ↦ (hG_open n).connectedComponentIn
  have hD_conn' : ∀ n, IsConnected (D_seq n) := fun n ↦
    isConnected_connectedComponentIn_iff.mpr (hU_sub_G n (hclD_sub_U n (subset_closure hw₀)))
  have hD_ball' : ∀ n, D_seq n ⊆ ball (0 : ℂ) (R + 1) := fun n ↦
    (connectedComponentIn_subset _ _).trans (hG_ball n)
  have hD_sc' : ∀ n, IsSimplyConnected (D_seq n) := fun n ↦ by
    refine TauCeti.isSimplyConnected_of_filledHull_subset (hD_open' n) (hD_conn' n) fun x hx ↦ ?_
    have hxG : x ∈ G n := by
      have hm := TauCeti.filledHull_mono (connectedComponentIn_subset (G n) w₀) hx
      rwa [hG_fill n] at hm
    by_contra hxD
    let W : Set ℂ := connectedComponentIn (G n) x
    have hWo : IsOpen W := (hG_open n).connectedComponentIn
    have hWne : W.Nonempty := ⟨x, mem_connectedComponentIn hxG⟩
    have hW_bdd : Bornology.IsBounded W :=
      isBounded_ball.subset ((connectedComponentIn_subset _ _).trans (hG_ball n))
    obtain ⟨p, hp_fr⟩ := nonempty_frontier_of_bounded_open hWo hWne hW_bdd
    have hp_Cn : p ∈ C n := by
      have := TauCeti.frontier_connectedComponentIn_subset_compl (hG_open n) x hp_fr
      simpa [G] using this
    have hW_conn : IsConnected W := isConnected_connectedComponentIn_iff.mpr hxG
    have hWp_conn : IsPreconnected (insert p W) :=
      hW_conn.isPreconnected.subset_closure (subset_insert p W)
        (insert_subset_iff.mpr ⟨frontier_subset_closure hp_fr, subset_closure⟩)
    have hWC_conn : IsPreconnected (insert p W ∪ C n) :=
      hWp_conn.union' ⟨p, mem_insert p W, hp_Cn⟩ (hC_conn n).isPreconnected
    have hW_disj : ∀ y ∈ W, y ∉ D_seq n := fun y hy hyD ↦ by
      have heq : connectedComponentIn (G n) y = connectedComponentIn (G n) x :=
        (connectedComponentIn_eq hy).symm
      have heq' : connectedComponentIn (G n) y = D_seq n := (connectedComponentIn_eq hyD).symm
      rw [heq'] at heq
      exact hxD (heq ▸ mem_connectedComponentIn hxG)
    have hWC_sub : insert p W ∪ C n ⊆ (D_seq n)ᶜ := by
      rintro y ((rfl | hyW) | hyC)
      · exact fun hyD ↦ connectedComponentIn_subset (G n) w₀ hyD hp_Cn
      · exact hW_disj y hyW
      · exact fun hyD ↦ connectedComponentIn_subset (G n) w₀ hyD hyC
    have hx_in : x ∈ insert p W ∪ C n := Or.inl (Or.inr (mem_connectedComponentIn hxG))
    have hsub_comp : insert p W ∪ C n ⊆ connectedComponentIn (D_seq n)ᶜ x :=
      hWC_conn.subset_connectedComponentIn hx_in hWC_sub
    have hbdd_comp : Bornology.IsBounded (connectedComponentIn (D_seq n)ᶜ x) :=
      TauCeti.mem_filledHull_iff.mp hx
    exact hC_unbdd n (hbdd_comp.subset (subset_union_right.trans hsub_comp))
  have hD_mono : ∀ n, D_seq (n + 1) ⊆ D_seq n := fun n ↦ by
    have hU_sub : U (n + 1) ⊆ U n := fun z (hz : Metric.infDist z (closure D) < _) ↦
      lt_of_lt_of_le hz (inv_anti₀ (by positivity) (by push_cast; linarith))
    have hC_sub : C n ⊆ C (n + 1) :=
      (hC_conn n).isPreconnected.subset_connectedComponentIn
        (mem_connectedComponentIn (hray_sub_Uc n hray_mem))
        ((connectedComponentIn_subset _ _).trans (compl_subset_compl.mpr hU_sub))
    have hG_sub : G (n + 1) ⊆ G n := compl_subset_compl.mpr hC_sub
    exact (hD_conn' (n + 1)).isPreconnected.subset_connectedComponentIn
      (mem_connectedComponentIn (hU_sub_G (n + 1) (hclD_sub_U (n + 1) (subset_closure hw₀))))
      ((connectedComponentIn_subset _ _).trans hG_sub)
  have hD_shrink : ∀ w, w ∉ closure D → ∃ m, w ∉ closure (D_seq m) := fun w hw ↦ by
    have hw_compl : w ∈ (closure D)ᶜ := hw
    have hR1_compl : ((R + 1 : ℝ) : ℂ) ∈ (closure D)ᶜ := fun hcl ↦ by
      have := mem_closedBall_zero_iff.mp (hclD_ball hcl)
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this; linarith
    have hjoined : JoinedIn (closure D)ᶜ ((R + 1 : ℝ) : ℂ) w := by
      have hcomp_eq : connectedComponentIn (closure D)ᶜ ((R + 1 : ℝ) : ℂ) = (closure D)ᶜ :=
        hD_conn.isPreconnected.connectedComponentIn hR1_compl
      have hj := isClosed_closure.isOpen_compl.joinedIn_of_mem_connectedComponentIn
        (hcomp_eq ▸ hw_compl)
      rwa [hcomp_eq] at hj
    obtain ⟨γ, hγ⟩ := hjoined
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl w hw_compl
    have hcont_dist : Continuous (fun t : ℝ ↦ Metric.infDist (γ.extend t) (closure D)) :=
      (Metric.continuous_infDist_pt (closure D)).comp γ.continuous_extend
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
      hcont_dist.continuousOn
    set δ₀ : ℝ := Metric.infDist (γ.extend t₀) (closure D)
    have hδ₀_pos : 0 < δ₀ := by
      have hmem_compl : γ.extend t₀ ∈ (closure D)ᶜ := by
        simpa [γ.extend_apply ht₀] using hγ ⟨t₀, ht₀⟩
      rw [← isClosed_closure.notMem_iff_infDist_pos hclD_ne]
      exact hmem_compl
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min (half_pos hr_pos) hδ₀_pos)
    have hrm_lt : ((m : ℝ) + 2)⁻¹ < min (r / 2) δ₀ := by
      refine lt_of_le_of_lt ?_ hm
      rw [one_div]; exact inv_anti₀ (by positivity) (by linarith)
    have hγ_sub_Umc : γ.extend '' Icc (0 : ℝ) 1 ⊆ (U m)ᶜ := by
      rintro _ ⟨t, ht, rfl⟩ hU
      have hle : δ₀ ≤ Metric.infDist (γ.extend t) (closure D) := hmin ht
      have hlt : Metric.infDist (γ.extend t) (closure D) < ((m : ℝ) + 2)⁻¹ := hU
      linarith [min_le_right (r / 2) δ₀]
    have hball_sub_Umc : ball w (r / 2) ⊆ (U m)ᶜ := fun u hu hU ↦ by
      have hle : r / 2 ≤ Metric.infDist u (closure D) :=
        (Metric.le_infDist hclD_ne).mpr fun y hy ↦ by
          have hy_out : y ∉ ball w r := fun hby ↦ hr_ball hby hy
          rw [mem_ball, dist_comm, not_lt] at hy_out
          have hu' : dist w u < r / 2 := mem_ball.mp (by simpa [mem_ball, dist_comm] using hu)
          linarith [dist_triangle w u y]
      have hlt : Metric.infDist u (closure D) < ((m : ℝ) + 2)⁻¹ := hU
      linarith [min_le_left (r / 2) δ₀]
    have hγ_conn : IsPreconnected (γ.extend '' Icc (0 : ℝ) 1) :=
      (isConnected_Icc zero_le_one).isPreconnected.image γ.extend γ.continuous_extend.continuousOn
    have hw_mem_γ : w ∈ γ.extend '' Icc (0 : ℝ) 1 :=
      ⟨1, right_mem_Icc.mpr zero_le_one, γ.extend_one⟩
    have hR1_mem_γ : ((R + 1 : ℝ) : ℂ) ∈ γ.extend '' Icc (0 : ℝ) 1 :=
      ⟨0, left_mem_Icc.mpr zero_le_one, γ.extend_zero⟩
    have hunion_conn : IsPreconnected (ball w (r / 2) ∪ γ.extend '' Icc (0 : ℝ) 1) :=
      (convex_ball w (r / 2)).isPreconnected.union'
        ⟨w, mem_ball_self (half_pos hr_pos), hw_mem_γ⟩ hγ_conn
    have hball_sub_C : ball w (r / 2) ⊆ C m := subset_union_left.trans
      (hunion_conn.subset_connectedComponentIn (Or.inr hR1_mem_γ)
        (union_subset hball_sub_Umc hγ_sub_Umc))
    refine ⟨m, fun hw_cl ↦ ?_⟩
    obtain ⟨u, hu_Dm, hu_ball⟩ := Metric.mem_closure_iff.mp hw_cl (r / 2) (half_pos hr_pos)
    exact (connectedComponentIn_subset (G m) w₀ hu_Dm)
      (hball_sub_C (by simpa [mem_ball, dist_comm] using hu_ball))
  exact ⟨w₀, R, D_seq, hw₀, hR_ge, hD_ball, hD_open', hD_conn', hD_sc', hclD_sub_D, hD_ball',
    hD_mono, hD_shrink⟩

private lemma exists_norm_deriv_pos_limit_of_tendstoLocallyUniformlyOn
    {φ : ℕ → ℂ → ℂ} {Φ : ℂ → ℂ} {D : Set ℂ} {w₀ : ℂ} {c : ℝ}
    (hDo : IsOpen D) (hw₀ : w₀ ∈ D)
    (hφ_diff : ∀ n, DifferentiableOn ℂ (φ n) D)
    (hconv : TendstoLocallyUniformlyOn φ Φ atTop D)
    (hpos : ∀ n, 0 < deriv (φ n) w₀) (hc : ∀ n, c ≤ (deriv (φ n) w₀).re) (hc0 : 0 < c) :
    0 < deriv Φ w₀ := by
  have hder := (hconv.deriv (Eventually.of_forall hφ_diff) hDo).tendsto_at hw₀
  have him_lim : (deriv Φ w₀).im = 0 := by
    have ht : Tendsto (fun n ↦ (deriv (φ n) w₀).im) atTop (𝓝 (deriv Φ w₀).im) :=
      (Complex.continuous_im.tendsto _).comp hder
    have h0 : (fun n ↦ (deriv (φ n) w₀).im) = fun _ ↦ (0 : ℝ) := funext fun n ↦ by
      have him : (0 : ℂ).im = (deriv (φ n) w₀).im := (Complex.lt_def.mp (hpos n)).2
      simpa using him.symm
    rw [h0] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hre_lim : c ≤ (deriv Φ w₀).re := by
    have ht : Tendsto (fun n ↦ (deriv (φ n) w₀).re) atTop (𝓝 (deriv Φ w₀).re) :=
      (Complex.continuous_re.tendsto _).comp hder
    exact ge_of_tendsto ht (Eventually.of_forall hc)
  rw [Complex.lt_def, Complex.zero_re, Complex.zero_im]
  exact ⟨by linarith, him_lim.symm⟩

/-- **Carathéodory–Farrell Bounded Pointwise Polynomial Approximation**: if `D ⊆ ℂ` is a bounded,
nonempty, open, simply connected Carathéodory domain (`interior (closure D) = D` and
`IsConnected (closure D)ᶜ`), then every bounded holomorphic function `f` on `D` (`‖f z‖ ≤ M`) is
the pointwise limit on `D` of a uniformly bounded sequence of complex polynomials
`(Q k : ℂ[X])` satisfying `∀ k, ∀ z ∈ D, ‖(Q k).eval z‖ ≤ max M 0 + 1`. -/
theorem caratheodory_farrell_polynomial_approx {D : Set ℂ}
    (hD_open : IsOpen D) (hD_ne : D.Nonempty) (hD_sc : IsSimplyConnected D)
    (hD_bdd : Bornology.IsBounded D) (hD_int : interior (closure D) = D)
    (hD_conn : IsConnected (closure D)ᶜ)
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f D)
    {M : ℝ} (hf_bd : ∀ z ∈ D, ‖f z‖ ≤ M) :
    ∃ Q : ℕ → ℂ[X],
      (∀ k : ℕ, ∀ z ∈ D, ‖(Q k).eval z‖ ≤ max M 0 + 1) ∧
      ∀ z ∈ D, Tendsto (fun k : ℕ ↦ (Q k).eval z) atTop (𝓝 (f z)) := by
  obtain ⟨w₀, R, D_seq, hw₀, hR_ge, hD_ball, hDn_open, hDn_conn, hDn_sc, hclD_sub_Dn, hDn_ball,
      hDn_mono, hDn_shrink⟩ :=
    caratheodory_exhaustion hD_ne hD_sc hD_bdd hD_conn
  have hD_ne_univ : D ≠ univ := fun huniv ↦ by
    have hmem : ((R + 1 : ℝ) : ℂ) ∈ ball (0 : ℂ) R := hD_ball (huniv ▸ mem_univ _)
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hmem
    linarith
  have hDn_ne_univ : ∀ n, D_seq n ≠ univ := fun n huniv ↦ by
    have hmem : ((R + 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) (R + 1) := hDn_ball n (huniv ▸ mem_univ _)
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hmem
    linarith
  obtain ⟨ψ, hψ⟩ := TauCeti.exists_isNormalizedRiemannMapOn hD_open hD_sc hD_ne_univ hw₀
  let ψinv : ℂ → ℂ := Function.invFunOn ψ D
  have hψinv_diff : DifferentiableOn ℂ ψinv (ball (0 : ℂ) 1) := by
    have h := DifferentiableOn.invFunOn hψ.differentiableOn hD_open hψ.injOn
    rwa [hψ.image_eq] at h
  have hψinv_maps : MapsTo ψinv (ball (0 : ℂ) 1) D := fun ζ hζ ↦
    Function.invFunOn_mem (hψ.surjOn hζ)
  have hψinv_right : RightInvOn ψinv ψ (ball (0 : ℂ) 1) := fun ζ hζ ↦
    Function.invFunOn_eq (hψ.surjOn hζ)
  have hψinv_left : LeftInvOn ψinv ψ D := fun z hz ↦ hψ.injOn.leftInvOn_invFunOn hz
  have hψinv_0 : ψinv 0 = w₀ := by
    calc ψinv 0 = ψinv (ψ w₀) := by rw [hψ.map_base]
      _ = w₀ := hψinv_left hw₀
  have hφ_exists : ∀ n : ℕ, ∃ φn : ℂ → ℂ, TauCeti.IsNormalizedRiemannMapOn φn (D_seq n) w₀ :=
    fun n ↦ TauCeti.exists_isNormalizedRiemannMapOn (hDn_open n) (hDn_sc n) (hDn_ne_univ n)
      (hclD_sub_Dn n (subset_closure hw₀))
  choose φ hφ using hφ_exists
  let g : ℕ → ℂ → ℂ := fun n ↦ Function.invFunOn (φ n) (D_seq n)
  have hg_diff : ∀ n, DifferentiableOn ℂ (g n) (ball (0 : ℂ) 1) := fun n ↦ by
    have h := DifferentiableOn.invFunOn (hφ n).differentiableOn (hDn_open n) (hφ n).injOn
    rwa [(hφ n).image_eq] at h
  have hg_maps : ∀ n, MapsTo (g n) (ball (0 : ℂ) 1) (D_seq n) := fun n _ hζ ↦
    Function.invFunOn_mem ((hφ n).surjOn hζ)
  have hg_right : ∀ n, RightInvOn (g n) (φ n) (ball (0 : ℂ) 1) := fun n _ hζ ↦
    Function.invFunOn_eq ((hφ n).surjOn hζ)
  have hg_inj : ∀ n, InjOn (g n) (ball (0 : ℂ) 1) := fun n ζ₁ hζ₁ ζ₂ hζ₂ heq ↦ by
    calc ζ₁ = φ n (g n ζ₁) := (hg_right n hζ₁).symm
      _ = φ n (g n ζ₂) := congrArg (φ n) heq
      _ = ζ₂ := hg_right n hζ₂
  have hφ_lb : TauCeti.IsLocallyBoundedOn φ D :=
    TauCeti.isLocallyBoundedOn_of_forall_norm_le (C := 1) fun n z hz ↦
      (mem_ball_zero_iff.mp ((hφ n).mapsTo (hclD_sub_Dn n (subset_closure hz)))).le
  have hg_lb : TauCeti.IsLocallyBoundedOn g (ball (0 : ℂ) 1) :=
    TauCeti.isLocallyBoundedOn_of_forall_norm_le (C := R + 1) fun n ζ hζ ↦
      (mem_ball_zero_iff.mp (hDn_ball n (hg_maps n hζ))).le
  have hφ_diff_D : ∀ n, DifferentiableOn ℂ (φ n) D := fun n ↦
    (hφ n).differentiableOn.mono (fun _ hz ↦ hclD_sub_Dn n (subset_closure hz))
  obtain ⟨σ₁, Φ, hσ₁_mono, hΦ_diff, hφ_conv⟩ := TauCeti.montel hD_open hφ_diff_D hφ_lb
  have hg_lb_sub : TauCeti.IsLocallyBoundedOn (fun k ↦ g (σ₁ k)) (ball (0 : ℂ) 1) :=
    TauCeti.isLocallyBoundedOn_of_forall_norm_le (C := R + 1) fun k ζ hζ ↦
      (mem_ball_zero_iff.mp (hDn_ball (σ₁ k) (hg_maps (σ₁ k) hζ))).le
  obtain ⟨σ₂, G, hσ₂_mono, hG_diff, hg_conv⟩ :=
    TauCeti.montel isOpen_ball (fun k ↦ hg_diff (σ₁ k)) hg_lb_sub
  set σ : ℕ → ℕ := fun k ↦ σ₁ (σ₂ k)
  have hσ_mono : StrictMono σ := hσ₁_mono.comp hσ₂_mono
  have hφ_sub_conv : TendstoLocallyUniformlyOn (fun k ↦ φ (σ k)) Φ atTop D :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hD_open).mpr fun K hK hKc ↦ by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp
        ((tendstoLocallyUniformlyOn_iff_forall_isCompact hD_open).mp hφ_conv K hK hKc)) ε hε)
      exact eventually_atTop.mpr ⟨N, fun k hk ↦ hN (σ₂ k) (hk.trans (hσ₂_mono.id_le k))⟩
  have hc_pos : 0 < (2 * R + 2)⁻¹ := by positivity
  have hderiv_φ_lb : ∀ n : ℕ, (2 * R + 2)⁻¹ ≤ (deriv (φ n) w₀).re := fun n ↦ by
    let q : ℂ → ℂ := fun ζ ↦ (g n ζ - w₀) / ((2 * R + 2 : ℝ) : ℂ)
    have hq_diff : DifferentiableOn ℂ q (ball (0 : ℂ) 1) :=
      ((hg_diff n).sub (differentiableOn_const w₀)).div_const _
    have hq_maps : MapsTo q (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun ζ hζ ↦ by
      rw [mem_ball_zero_iff]; dsimp [q]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_lt_one (by positivity)]
      have h1 : ‖g n ζ‖ < R + 1 := mem_ball_zero_iff.mp (hDn_ball n (hg_maps n hζ))
      have h2 : ‖w₀‖ < R := mem_ball_zero_iff.mp (hD_ball hw₀)
      calc ‖g n ζ - w₀‖ ≤ ‖g n ζ‖ + ‖w₀‖ := norm_sub_le _ _
        _ < (R + 1) + R := add_lt_add h1 h2
        _ < 2 * R + 2 := by linarith
    have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hq_diff hq_maps
      (mem_ball_self zero_lt_one)
    have hq0 : q 0 = 0 := by
      dsimp [q]
      have hg0 : g n 0 = w₀ := by
        calc g n 0 = g n (φ n w₀) := by rw [(hφ n).map_base]
          _ = w₀ := (hφ n).injOn.leftInvOn_invFunOn (hclD_sub_Dn n (subset_closure hw₀))
      simp [hg0]
    rw [hq0, norm_zero, zero_pow two_ne_zero, sub_zero, div_one, div_one] at hsp
    have hderiv_q0 : deriv q 0 = deriv (g n) 0 / ((2 * R + 2 : ℝ) : ℂ) := by
      have hg_at0 : DifferentiableAt ℂ (g n) 0 :=
        (hg_diff n).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
      have hhd : HasDerivAt q (deriv (g n) 0 / ((2 * R + 2 : ℝ) : ℂ)) 0 :=
        (hg_at0.hasDerivAt.sub_const w₀).div_const _
      exact hhd.deriv
    rw [hderiv_q0, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_le_one (by positivity)] at hsp
    have hinv_hd := TauCeti.hasDerivAt_invFunOn (hφ n).differentiableOn (hDn_open n)
      (hφ n).injOn (hclD_sub_Dn n (subset_closure hw₀))
    rw [(hφ n).map_base] at hinv_hd
    have hdg0 : deriv (g n) 0 = (deriv (φ n) w₀)⁻¹ := hinv_hd.deriv
    rw [hdg0, norm_inv] at hsp
    have hnorm_pos : 0 < ‖deriv (φ n) w₀‖ := norm_pos_iff.mpr (hφ n).deriv_ne_zero_base
    have hinv_le : (2 * R + 2)⁻¹ ≤ ‖deriv (φ n) w₀‖ := by
      rw [inv_le_comm₀ (by positivity) hnorm_pos]; exact hsp
    have hcoe := (hφ n).coe_norm_deriv
    have hre_eq : ‖deriv (φ n) w₀‖ = (deriv (φ n) w₀).re := by
      have := congrArg Complex.re hcoe
      simpa using this
    exact hre_eq ▸ hinv_le
  have hΦ_deriv_pos : 0 < deriv Φ w₀ := exists_norm_deriv_pos_limit_of_tendstoLocallyUniformlyOn
    hD_open hw₀ (fun k ↦ hφ_diff_D (σ k)) hφ_sub_conv (fun k ↦ (hφ (σ k)).deriv_pos)
    (fun k ↦ hderiv_φ_lb (σ k)) hc_pos
  have hΦ_inj : InjOn Φ D := by
    have hD_pre : IsPreconnected D := by
      let _ : SimplyConnectedSpace D := hD_sc
      exact isPreconnected_iff_preconnectedSpace.mpr inferInstance
    have h := TauCeti.hurwitz_injOn hD_open hD_pre (Eventually.of_forall fun k ↦ hφ_diff_D (σ k))
      hφ_sub_conv (Frequently.of_forall fun k ↦ (hφ (σ k)).injOn.mono
        (fun _ hz ↦ hclD_sub_Dn (σ k) (subset_closure hz)))
    refine h.resolve_right ?_
    rintro ⟨v, hv⟩
    have hder0 : deriv Φ w₀ = 0 := by
      have hev : Φ =ᶠ[𝓝 w₀] fun _ ↦ v := by
        filter_upwards [hD_open.mem_nhds hw₀] with z hz; exact hv z hz
      rw [hev.deriv_eq, deriv_const]
    have := hΦ_deriv_pos; rw [hder0] at this; exact lt_irrefl _ this
  have hΦ_maps : MapsTo Φ D (ball (0 : ℂ) 1) := fun z hz ↦ by
    have hΦ_open : IsOpen (Φ '' D) :=
      TauCeti.isOpen_image_of_differentiableOn_of_injOn hD_open hΦ_diff hΦ_inj
    have hΦ_sub_cl : Φ '' D ⊆ closedBall (0 : ℂ) 1 := by
      rintro _ ⟨u, hu, rfl⟩
      rw [mem_closedBall_zero_iff]
      have ht := hφ_sub_conv.tendsto_at hu
      exact le_of_tendsto ht.norm (Eventually.of_forall fun k ↦
        (mem_ball_zero_iff.mp ((hφ (σ k)).mapsTo (hclD_sub_Dn (σ k) (subset_closure hu)))).le)
    have hΦ_int : Φ '' D ⊆ interior (closedBall (0 : ℂ) 1) :=
      interior_maximal hΦ_sub_cl hΦ_open
    rw [interior_closedBall 0 one_ne_zero] at hΦ_int
    exact hΦ_int ⟨z, hz, rfl⟩
  have hderiv_g_lb : ∀ n : ℕ, ‖deriv ψ w₀‖⁻¹ ≤ ‖deriv (g n) 0‖ := fun n ↦ by
    have hcomp_diff : DifferentiableOn ℂ (φ n ∘ ψinv) (ball (0 : ℂ) 1) :=
      (hφ n).differentiableOn.comp hψinv_diff
        (fun ζ hζ ↦ hclD_sub_Dn n (subset_closure (hψinv_maps hζ)))
    have hcomp_maps : MapsTo (φ n ∘ ψinv) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun ζ hζ ↦
      (hφ n).mapsTo (hclD_sub_Dn n (subset_closure (hψinv_maps hζ)))
    have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hcomp_diff hcomp_maps
      (mem_ball_self zero_lt_one)
    have hc0' : (φ n ∘ ψinv) 0 = 0 := by simp [hψinv_0, (hφ n).map_base]
    rw [hc0', norm_zero, zero_pow two_ne_zero, sub_zero, div_one, div_one] at hsp
    have hhd_ψ : HasDerivAt ψinv (deriv ψ w₀)⁻¹ 0 := by
      simpa [hψ.map_base] using TauCeti.hasDerivAt_invFunOn hψ.differentiableOn hD_open hψ.injOn hw₀
    have hhd_φ : HasDerivAt (φ n) (deriv (φ n) w₀) (ψinv 0) := by
      rw [hψinv_0]
      exact ((hφ n).differentiableOn.differentiableAt ((hDn_open n).mem_nhds
        (hclD_sub_Dn n (subset_closure hw₀)))).hasDerivAt
    have hcomp_deriv : deriv (φ n ∘ ψinv) 0 = deriv (φ n) w₀ * (deriv ψ w₀)⁻¹ := by
      have h := (hhd_φ.comp 0 hhd_ψ).deriv
      simpa [hψinv_0] using h
    rw [hcomp_deriv, norm_mul, norm_inv] at hsp
    have hinv_hd := TauCeti.hasDerivAt_invFunOn (hφ n).differentiableOn (hDn_open n)
      (hφ n).injOn (hclD_sub_Dn n (subset_closure hw₀))
    rw [(hφ n).map_base] at hinv_hd
    rw [hinv_hd.deriv, norm_inv]
    have hψ_ne : ‖deriv ψ w₀‖ ≠ 0 := norm_ne_zero_iff.mpr hψ.deriv_ne_zero_base
    have hφ_ne : ‖deriv (φ n) w₀‖ ≠ 0 := norm_ne_zero_iff.mpr (hφ n).deriv_ne_zero_base
    rw [← div_eq_mul_inv, div_le_one (norm_pos_iff.mpr hψ.deriv_ne_zero_base)] at hsp
    exact inv_anti₀ (norm_pos_iff.mpr (hφ n).deriv_ne_zero_base) hsp
  have hG_inj : InjOn G (ball (0 : ℂ) 1) := by
    have h := TauCeti.hurwitz_injOn isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
      (Eventually.of_forall fun k ↦ hg_diff (σ k)) hg_conv
      (Frequently.of_forall fun k ↦ hg_inj (σ k))
    refine h.resolve_right ?_
    rintro ⟨v, hv⟩
    have hder0 : deriv G 0 = 0 := by
      have hev : G =ᶠ[𝓝 0] fun _ ↦ v := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with ζ hζ; exact hv ζ hζ
      rw [hev.deriv_eq, deriv_const]
    have hder_lim := (hg_conv.deriv (Eventually.of_forall fun k ↦ hg_diff (σ k))
      isOpen_ball).tendsto_at (mem_ball_self zero_lt_one)
    have hle : ‖deriv ψ w₀‖⁻¹ ≤ ‖deriv G 0‖ :=
      ge_of_tendsto hder_lim.norm (Eventually.of_forall fun k ↦ hderiv_g_lb (σ k))
    rw [hder0, norm_zero] at hle
    have hpos : 0 < ‖deriv ψ w₀‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hψ.deriv_ne_zero_base)
    linarith
  have hG_maps : MapsTo G (ball (0 : ℂ) 1) D := fun ζ hζ ↦ by
    have hG_open : IsOpen (G '' ball (0 : ℂ) 1) :=
      TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hG_diff hG_inj
    have hG_sub_cl : G '' ball (0 : ℂ) 1 ⊆ closure D := by
      rintro _ ⟨η, hη, rfl⟩
      by_contra hnot
      obtain ⟨m, hm⟩ := hDn_shrink (G η) hnot
      have hsub_Dm : ∀ k, m ≤ k → g (σ k) η ∈ D_seq m := fun k hk ↦ by
        have hmono : ∀ a b : ℕ, a ≤ b → D_seq b ⊆ D_seq a := fun a b hab ↦ by
          induction hab with
          | refl => exact Subset.rfl
          | step hle ih => exact (hDn_mono _).trans ih
        exact hmono m (σ k) (hk.trans (hσ_mono.id_le k)) (hg_maps (σ k) hη)
      have hG_cl_Dm : G η ∈ closure (D_seq m) := by
        have ht : Tendsto (fun k ↦ g (σ (k + m)) η) atTop (𝓝 (G η)) :=
          (hg_conv.tendsto_at hη).comp (tendsto_add_atTop_nat m)
        exact mem_closure_of_tendsto ht (Eventually.of_forall fun k ↦
          hsub_Dm (k + m) (Nat.le_add_left m k))
      exact hm hG_cl_Dm
    have hG_int : G '' ball (0 : ℂ) 1 ⊆ interior (closure D) :=
      interior_maximal hG_sub_cl hG_open
    rw [hD_int] at hG_int
    exact hG_int ⟨ζ, hζ, rfl⟩
  have hΦ_G : ∀ ζ ∈ ball (0 : ℂ) 1, Φ (G ζ) = ζ := fun ζ hζ ↦ by
    have hGζ : G ζ ∈ D := hG_maps hζ
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hD_open (G ζ) hGζ
    have hcp : IsCompact (closedBall (G ζ) (δ / 2)) := isCompact_closedBall _ _
    have hcp_sub : closedBall (G ζ) (δ / 2) ⊆ D :=
      (closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_sub
    have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hD_open).mp hφ_sub_conv
      (closedBall (G ζ) (δ / 2)) hcp_sub hcp
    have hΦ_cont : ContinuousAt Φ (G ζ) :=
      hΦ_diff.continuousOn.continuousAt (hD_open.mem_nhds hGζ)
    have htend_const : Tendsto (fun _ : ℕ ↦ ζ) atTop (𝓝 (Φ (G ζ))) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₁, hN₁⟩ :=
        (Metric.tendsto_atTop.mp (hg_conv.tendsto_at hζ)) (δ / 2) (half_pos hδ_pos)
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp
        (hΦ_cont.tendsto.comp (hg_conv.tendsto_at hζ))) (ε / 2) (half_pos hε)
      obtain ⟨N₃, hN₃⟩ :=
        eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hunif) (ε / 2) (half_pos hε))
      refine ⟨max N₁ (max N₂ N₃), fun k hk ↦ ?_⟩
      have h1 : g (σ k) ζ ∈ closedBall (G ζ) (δ / 2) := by
        rw [mem_closedBall]; exact (hN₁ k (le_trans (le_max_left _ _) hk)).le
      have h2 : dist (Φ (g (σ k) ζ)) (Φ (G ζ)) < ε / 2 :=
        hN₂ k (le_trans (le_max_left _ _ |>.trans (le_max_right _ _)) hk)
      have h3 := hN₃ k (le_trans (le_max_right _ _ |>.trans (le_max_right _ _)) hk)
        (g (σ k) ζ) h1
      rw [hg_right (σ k) hζ] at h3
      rw [dist_comm] at h3
      calc dist ζ (Φ (G ζ)) ≤ dist ζ (Φ (g (σ k) ζ)) + dist (Φ (g (σ k) ζ)) (Φ (G ζ)) :=
            dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add h3 h2
        _ = ε := add_halves ε
    exact tendsto_nhds_unique htend_const tendsto_const_nhds
  have hΦ_surj : SurjOn Φ D (ball (0 : ℂ) 1) := fun ζ hζ ↦ ⟨G ζ, hG_maps hζ, hΦ_G ζ hζ⟩
  have hΦ_w0 : Φ w₀ = 0 := by
    have ht := hφ_sub_conv.tendsto_at hw₀
    have h0 : (fun k ↦ φ (σ k) w₀) = fun _ ↦ 0 := funext fun k ↦ (hφ (σ k)).map_base
    rw [h0] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hΦ_norm : TauCeti.IsNormalizedRiemannMapOn Φ D w₀ :=
    { base_mem := hw₀
      differentiableOn := hΦ_diff
      bijOn := ⟨hΦ_maps, hΦ_inj, hΦ_surj⟩
      map_base := hΦ_w0
      deriv_pos := hΦ_deriv_pos }
  have hΦ_eq_ψ : EqOn Φ ψ D := hΦ_norm.eqOn hψ hD_open
  have hF_approx : ∀ k : ℕ, ∃ Qk : ℂ[X], ∀ z ∈ closure D,
      ‖(f ∘ ψinv ∘ φ (σ k)) z - Qk.eval z‖ < ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    let Fk : ℂ → ℂ := f ∘ ψinv ∘ φ (σ k)
    have hFk_diff : DifferentiableOn ℂ Fk (D_seq (σ k)) :=
      (hf_diff.comp hψinv_diff hψinv_maps).comp (hφ (σ k)).differentiableOn (hφ (σ k)).mapsTo
    have hclD_cpt : IsCompact (closure D) := hD_bdd.isCompact_closure
    have hclD_fill : TauCeti.filledHull (closure D) = closure D :=
      TauCeti.filledHull_eq_self hD_conn.isPreconnected fun hbdd ↦ by
        obtain ⟨r, hr⟩ := hbdd.subset_closedBall 0
        have hclD_ball : closure D ⊆ closedBall (0 : ℂ) R :=
          closure_minimal (hD_ball.trans ball_subset_closedBall) isClosed_closedBall
        have hz_compl : ((max r R + 1 : ℝ) : ℂ) ∈ (closure D)ᶜ := fun hcl ↦ by
          have h1 := mem_closedBall_zero_iff.mp (hclD_ball hcl)
          have h2 : ‖((max r R + 1 : ℝ) : ℂ)‖ = max r R + 1 := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          linarith [le_max_right r R]
        have hmem := mem_closedBall_zero_iff.mp (hr hz_compl)
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hmem
        linarith [le_max_left r R]
    exact runge_polynomial_approx hclD_cpt hclD_fill (hDn_open (σ k)) (hclD_sub_Dn (σ k))
      hFk_diff (inv_pos.mpr (by positivity))
  choose Q hQ_approx using hF_approx
  refine ⟨Q, fun k z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hlt := hQ_approx k z (subset_closure hz)
    have hFk_bd : ‖(f ∘ ψinv ∘ φ (σ k)) z‖ ≤ M :=
      hf_bd _ (hψinv_maps ((hφ (σ k)).mapsTo (hclD_sub_Dn (σ k) (subset_closure hz))))
    have hinv_le : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    calc ‖(Q k).eval z‖ = ‖(f ∘ ψinv ∘ φ (σ k)) z - ((f ∘ ψinv ∘ φ (σ k)) z - (Q k).eval z)‖ :=
          by ring_nf
      _ ≤ ‖(f ∘ ψinv ∘ φ (σ k)) z‖ + ‖(f ∘ ψinv ∘ φ (σ k)) z - (Q k).eval z‖ := norm_sub_le _ _
      _ ≤ max M 0 + 1 := add_le_add (hFk_bd.trans (le_max_left M 0)) (hlt.le.trans hinv_le)
  · have hlim_F : Tendsto (fun k : ℕ ↦ (f ∘ ψinv ∘ φ (σ k)) z) atTop (𝓝 (f z)) := by
      have hψz : ψ z ∈ ball (0 : ℂ) 1 := hψ.mapsTo hz
      have hcont_fψ : ContinuousAt (f ∘ ψinv) (ψ z) :=
        ((hf_diff.comp hψinv_diff hψinv_maps).continuousOn.continuousAt
          (isOpen_ball.mem_nhds hψz))
      have ht_φ : Tendsto (fun k ↦ φ (σ k) z) atTop (𝓝 (ψ z)) := by
        rw [← hΦ_eq_ψ hz]; exact hφ_sub_conv.tendsto_at hz
      have ht : Tendsto (fun k ↦ (f ∘ ψinv) (φ (σ k) z)) atTop (𝓝 ((f ∘ ψinv) (ψ z))) :=
        hcont_fψ.tendsto.comp ht_φ
      simpa only [Function.comp_apply, hψinv_left hz] using ht
    have hlim_diff : Tendsto (fun k : ℕ ↦ (Q k).eval z - (f ∘ ψinv ∘ φ (σ k)) z) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      intro ε hε
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hinv) ε hε
      refine ⟨K, fun k hk ↦ ?_⟩
      have h1 := hK k hk
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
      rw [dist_zero_right, norm_sub_rev]
      exact (hQ_approx k z (subset_closure hz)).trans h1
    simpa using hlim_diff.add hlim_F

end CaratheodoryFarrell

/-! ### Section 3: Complete Frequencies on Carathéodory Koenigs Domains (BGY Theorem 1.1) -/

section BGYTheorem

private lemma boundaryPairing_polynomial_comp_eq_zero
    {ψ : AddCircle (1 : ℝ) → ℂ} (hψ : Integrable ψ unitCircleMeasure)
    {Γ : ℂ → ℂ} (hΓ_diff : DifferentiableOn ℂ Γ (ball (0 : ℂ) 1))
    (hΓ_maps : MapsTo Γ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (h_pow : ∀ n : ℕ, ∀ hbd : (∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖Γ z ^ n‖ ≤ M),
      ∫ θ, ψ θ * (DiskHardySpace.boundaryLp 2 (DiskHardySpace.ofBoundedHolomorphic 2
        (hΓ_diff.pow n) hbd) : AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure = 0)
    (Q : ℂ[X]) (hbdQ : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖Q.eval (Γ z)‖ ≤ M) :
    ∫ θ, ψ θ * (DiskHardySpace.boundaryLp 2 (DiskHardySpace.ofBoundedHolomorphic 2
      (Q.differentiable.comp_differentiableOn hΓ_diff) hbdQ) : AddCircle (1 : ℝ) → ℂ) θ
      ∂unitCircleMeasure = 0 := by
  have hb_pow : ∀ n : ℕ, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖Γ z ^ n‖ ≤ M := fun n ↦
    ⟨1, fun z hz ↦ by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp (hΓ_maps hz)).le⟩
  let fQ : DiskHardySpace 2 := DiskHardySpace.ofBoundedHolomorphic 2
    (Q.differentiable.comp_differentiableOn hΓ_diff) hbdQ
  have hfQ_sum : fQ = ∑ n ∈ Q.support,
      Q.coeff n • DiskHardySpace.ofBoundedHolomorphic 2 (hΓ_diff.pow n) (hb_pow n) := by
    refine DiskHardySpace.ext fun z hz ↦ ?_
    rw [DiskHardySpace.ofBoundedHolomorphic_apply_of_mem _ _ _ hz]
    have hsum_eval : ∀ s : Finset ℕ,
        (∑ n ∈ s, Q.coeff n •
          DiskHardySpace.ofBoundedHolomorphic 2 (hΓ_diff.pow n) (hb_pow n)) z =
        ∑ n ∈ s, Q.coeff n * Γ z ^ n := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih =>
        rw [Finset.sum_cons, Finset.sum_cons, DiskHardySpace.add_apply,
          DiskHardySpace.smul_apply,
          DiskHardySpace.ofBoundedHolomorphic_apply_of_mem _ _ _ hz, Pi.pow_apply, ih]
    dsimp only [Function.comp_def]
    rw [hsum_eval, Polynomial.eval_eq_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hbv_eq : DiskHardySpace.boundaryLp 2 fQ = ∑ n ∈ Q.support,
      Q.coeff n • DiskHardySpace.boundaryLp 2
        (DiskHardySpace.ofBoundedHolomorphic 2 (hΓ_diff.pow n) (hb_pow n)) := by
    rw [hfQ_sum, map_sum]
    exact Finset.sum_congr rfl fun n _ ↦ map_smul _ _ _
  change ∫ θ, ψ θ * (DiskHardySpace.boundaryLp 2 fQ : AddCircle (1 : ℝ) → ℂ) θ
      ∂unitCircleMeasure = 0
  rw [hbv_eq]
  have hint_term : ∀ n ∈ Q.support, Integrable (fun θ : AddCircle (1 : ℝ) ↦ ψ θ *
      (Q.coeff n * (DiskHardySpace.boundaryLp 2
        (DiskHardySpace.ofBoundedHolomorphic 2 (hΓ_diff.pow n) (hb_pow n)) :
        AddCircle (1 : ℝ) → ℂ) θ)) unitCircleMeasure := fun n _ ↦
    (integrable_mul_of_ae_norm_le'' (hψ.const_mul (Q.coeff n)) (Lp.aestronglyMeasurable _)
      (ae_norm_boundaryLp_ofBoundedHolomorphic_le (hΓ_diff.pow n) (hb_pow n)
        (hb_pow n).choose_spec)).congr (Eventually.of_forall fun θ ↦ by dsimp only; ring)
  have hsum_ae : (fun θ : AddCircle (1 : ℝ) ↦ ψ θ * ((∑ n ∈ Q.support, Q.coeff n •
      DiskHardySpace.boundaryLp 2
        (DiskHardySpace.ofBoundedHolomorphic 2 (hΓ_diff.pow n) (hb_pow n)) :
        Lp ℂ (ENNReal.ofReal 2) unitCircleMeasure) : AddCircle (1 : ℝ) → ℂ) θ) =ᵐ[
      unitCircleMeasure] fun θ ↦ ∑ n ∈ Q.support, ψ θ * (Q.coeff n *
        (DiskHardySpace.boundaryLp 2
          (DiskHardySpace.ofBoundedHolomorphic 2 (hΓ_diff.pow n) (hb_pow n)) :
          AddCircle (1 : ℝ) → ℂ) θ) := by
    have hs_ae : ∀ s : Finset ℕ,
        ((∑ n ∈ s, Q.coeff n • DiskHardySpace.boundaryLp 2
          (DiskHardySpace.ofBoundedHolomorphic 2 (hΓ_diff.pow n) (hb_pow n)) :
          Lp ℂ (ENNReal.ofReal 2) unitCircleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[
          unitCircleMeasure] fun θ ↦ ∑ n ∈ s, Q.coeff n *
            (DiskHardySpace.boundaryLp 2
              (DiskHardySpace.ofBoundedHolomorphic 2 (hΓ_diff.pow n) (hb_pow n)) :
              AddCircle (1 : ℝ) → ℂ) θ := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty =>
        filter_upwards [Lp.coeFn_zero (ℂ) (ENNReal.ofReal 2) unitCircleMeasure] with θ hθ
        simp only [Finset.sum_empty]; rw [hθ]; simp
      | cons a s _ ih =>
        rw [Finset.sum_cons]
        filter_upwards [Lp.coeFn_add (Q.coeff a • DiskHardySpace.boundaryLp 2
            (DiskHardySpace.ofBoundedHolomorphic 2 (hΓ_diff.pow a) (hb_pow a)))
            (∑ n ∈ s, Q.coeff n • DiskHardySpace.boundaryLp 2
              (DiskHardySpace.ofBoundedHolomorphic 2 (hΓ_diff.pow n) (hb_pow n))),
          Lp.coeFn_smul (Q.coeff a) (DiskHardySpace.boundaryLp 2
            (DiskHardySpace.ofBoundedHolomorphic 2 (hΓ_diff.pow a) (hb_pow a))),
          ih] with θ h1 h2 h3
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Finset.sum_cons]
    filter_upwards [hs_ae Q.support] with θ hθ
    rw [hθ, Finset.mul_sum]
  rw [integral_congr_ae hsum_ae, integral_finsetSum _ hint_term]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [show (fun θ ↦ ψ θ * (Q.coeff n * (DiskHardySpace.boundaryLp 2
      (DiskHardySpace.ofBoundedHolomorphic 2 (hΓ_diff.pow n) (hb_pow n)) :
      AddCircle (1 : ℝ) → ℂ) θ)) = fun θ ↦ Q.coeff n * (ψ θ * (DiskHardySpace.boundaryLp 2
      (DiskHardySpace.ofBoundedHolomorphic 2 (hΓ_diff.pow n) (hb_pow n)) :
      AddCircle (1 : ℝ) → ℂ) θ) from funext fun _ ↦ by ring,
    integral_const_mul, h_pow n (hb_pow n), mul_zero]

private lemma hasWeakStarCompleteFrequencies_of_subset_piDivFour {Ω₀ : Set ℂ}
    (hΩ₀ : IsKoenigsDomain Ω₀) (hsub : Ω₀ ⊆ {w : ℂ | |w.im| ≤ Real.pi / 4})
    (hint : interior (closure Ω₀) = Ω₀) (hcomp : HasAtMostTwoComplComponents (closure Ω₀)) :
    HasWeakStarCompleteFrequencies Ω₀ := by
  intro h₀ hh₀_diff hh₀_bij ψ hψ h_ann g hg_diff hg_bd
  obtain ⟨hD_open, hD_ne, hD_sc, hD_sub, _, hD_int, hD_conn, _⟩ :=
    caratheodory_tanhHalf_domain_properties hΩ₀ hsub hint hcomp
  have hΩ₀_sub_S0 : Ω₀ ⊆ {w : ℂ | |w.im| < Real.pi / 2} := fun w hw ↦
    (show |w.im| ≤ Real.pi / 4 from hsub hw).trans_lt (by linarith [Real.pi_pos])
  have hh₀_im : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → |(h₀ z).im| < Real.pi / 2 := fun hz ↦
    hΩ₀_sub_S0 (hh₀_bij.mapsTo hz)
  have hbdd_Ω₀ : BddBelow (koenigsImRange Ω₀) ∧ BddAbove (koenigsImRange Ω₀) :=
    ⟨⟨-(Real.pi / 4), by rintro _ ⟨w, hw, rfl⟩; exact (abs_le.mp (hsub hw)).1⟩,
      ⟨Real.pi / 4, by rintro _ ⟨w, hw, rfl⟩; exact (abs_le.mp (hsub hw)).2⟩⟩
  have h_ann_h₀ : ∀ t : ℝ, ∀ hbd : (∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
      ‖Complex.exp ((t : ℂ) * I * h₀ z)‖ ≤ M),
      ∫ θ, ψ θ * (DiskHardySpace.boundaryLp 2 (DiskHardySpace.ofBoundedHolomorphic 2
        (Complex.differentiable_exp.comp_differentiableOn
          ((differentiableOn_const ((t : ℂ) * I)).mul hh₀_diff)) hbd) :
          AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure = 0 := fun t hbd ↦
    h_ann ((t : ℂ) * I) (imag_mem_koenigsBoundedExpSet_of_bdd_im hbdd_Ω₀ t) hbd
  let Γ : ℂ → ℂ := tanhHalf ∘ h₀
  have hS0_sub_wide : {w : ℂ | |w.im| < Real.pi / 2} ⊆ {w : ℂ | |w.im| < 2 * Real.pi / 3} :=
    fun _ (hw : |_| < Real.pi / 2) ↦ hw.trans (by linarith [Real.pi_pos])
  have hΓ_diff : DifferentiableOn ℂ Γ (ball (0 : ℂ) 1) :=
    (differentiableOn_tanhHalf_wide.mono hS0_sub_wide).comp hh₀_diff
      fun _ hz ↦ hΩ₀_sub_S0 (hh₀_bij.mapsTo hz)
  have hΓ_bij : BijOn Γ (ball (0 : ℂ) 1) (tanhHalf '' Ω₀) := by
    refine ⟨fun z hz ↦ ⟨h₀ z, hh₀_bij.mapsTo hz, rfl⟩,
      fun z₁ hz₁ z₂ hz₂ heq ↦ hh₀_bij.injOn hz₁ hz₂
        (bijOn_tanhHalf_canonStrip.1.injOn (hΩ₀_sub_S0 (hh₀_bij.mapsTo hz₁))
          (hΩ₀_sub_S0 (hh₀_bij.mapsTo hz₂)) heq),
      ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hh₀_bij.surjOn hw
    exact ⟨z, hz, rfl⟩
  have h_pow : ∀ n : ℕ, ∀ hbd : (∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖Γ z ^ n‖ ≤ M),
      ∫ θ, ψ θ * (DiskHardySpace.boundaryLp 2 (DiskHardySpace.ofBoundedHolomorphic 2
        (hΓ_diff.pow n) hbd) : AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure = 0 := fun n hbd ↦ by
    let εk : ℕ → ℝ := fun k ↦ ((k : ℝ) + 4)⁻¹
    have hεk_pos : ∀ k : ℕ, 0 < εk k := fun k ↦ by dsimp [εk]; positivity
    have hεk_le : ∀ k : ℕ, εk k ≤ 1 / 3 := fun k ↦ by
      dsimp [εk]; rw [inv_le_comm₀ (by positivity) (by positivity)]; linarith
    let Fk : ℕ → ℂ → ℂ := fun k z ↦
      ((2 : ℂ) / (Complex.exp ((εk k : ℂ) * h₀ z) +
        Complex.exp (-((εk k : ℂ) * h₀ z)))) * Γ z ^ n
    have hFk_diff : ∀ k : ℕ, DifferentiableOn ℂ (Fk k) (ball (0 : ℂ) 1) := fun k ↦ by
      refine DifferentiableOn.mul ?_ (hΓ_diff.pow n)
      intro z hz
      exact ((differentiableOn_const 2).div
        ((Complex.differentiable_exp.comp_differentiableOn
          ((differentiableOn_const _).mul hh₀_diff)).add
          (Complex.differentiable_exp.comp_differentiableOn
            (((differentiableOn_const _).mul hh₀_diff).neg)))
        (fun _ hu ↦ (norm_sechEps_bounds (hεk_pos k) (hεk_le k)
          ((hh₀_im hu).le.trans (by linarith [Real.pi_pos]))).1)) z hz
    have hFk_bd : ∀ k : ℕ, ∀ z ∈ ball (0 : ℂ) 1, ‖Fk k z‖ ≤ 2 := fun k z hz ↦ by
      dsimp [Fk]; rw [norm_mul, norm_pow]
      have hw : |(h₀ z).im| ≤ 2 * Real.pi / 3 := (hh₀_im hz).le.trans (by linarith [Real.pi_pos])
      calc ‖(2 : ℂ) / _‖ * ‖Γ z‖ ^ n
          ≤ 2 * 1 ^ n := mul_le_mul (norm_sechEps_bounds (hεk_pos k) (hεk_le k) hw).2.1
            (pow_le_pow_left₀ (norm_nonneg _)
              (mem_ball_zero_iff.mp (hD_sub (hΓ_bij.mapsTo hz))).le n)
            (by positivity) zero_le_two
        _ = 2 := by simp
    have hFk_ann : ∀ k : ℕ,
        ∫ θ, ψ θ * (DiskHardySpace.boundaryLp 2 (DiskHardySpace.ofBoundedHolomorphic 2
          (hFk_diff k) ⟨2, hFk_bd k⟩) : AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure = 0 :=
      fun k ↦ boundaryPairing_sechMulTanhHalfPow_eq_zero hh₀_diff hh₀_im hψ h_ann_h₀ n
        (hεk_pos k) (hεk_le k) (hFk_diff k) ⟨2, hFk_bd k⟩
    have hFk_lim : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k : ℕ ↦ Fk k z) atTop (𝓝 (Γ z ^ n)) :=
      fun z _ ↦ by
        have hε_zero : Tendsto (fun k : ℕ ↦ (εk k : ℂ) * h₀ z) atTop (𝓝 0) := by
          have hinv : Tendsto εk atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using ((Complex.continuous_ofReal.tendsto 0).comp hinv).mul_const _
        have hsech0 : Tendsto (fun k : ℕ ↦
            (2 : ℂ) / (Complex.exp ((εk k : ℂ) * h₀ z) +
              Complex.exp (-((εk k : ℂ) * h₀ z))))
            atTop (𝓝 ((2 : ℂ) / (Complex.exp 0 + Complex.exp (-0)))) :=
          tendsto_const_nhds.div
            ((Complex.continuous_exp.tendsto 0).comp hε_zero |>.add
              ((Complex.continuous_exp.tendsto (-0)).comp hε_zero.neg))
            (by norm_num [Complex.exp_zero])
        rw [neg_zero, Complex.exp_zero, show (2 : ℂ) / (1 + 1) = 1 by norm_num] at hsech0
        simpa [Fk] using hsech0.mul_const (Γ z ^ n)
    have ht_lim := tendsto_boundaryPairing_of_uniform_bdd_of_tendsto_pointwise
      hψ hFk_diff hFk_bd (hΓ_diff.pow n) hbd hFk_lim
    have hconst : (fun k : ℕ ↦ ∫ θ, ψ θ * (DiskHardySpace.boundaryLp 2
        (DiskHardySpace.ofBoundedHolomorphic 2 (hFk_diff k) ⟨2, hFk_bd k⟩) :
        AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure) = fun _ ↦ 0 := funext hFk_ann
    rw [hconst] at ht_lim
    exact tendsto_nhds_unique ht_lim tendsto_const_nhds
  let Γinv : ℂ → ℂ := Function.invFunOn h₀ (ball (0 : ℂ) 1) ∘ artanhLog
  have hΓinv_diff : DifferentiableOn ℂ Γinv (tanhHalf '' Ω₀) := by
    have hh₀_inv : DifferentiableOn ℂ (Function.invFunOn h₀ (ball (0 : ℂ) 1)) Ω₀ := by
      have h := DifferentiableOn.invFunOn hh₀_diff isOpen_ball hh₀_bij.injOn
      rwa [hh₀_bij.image_eq] at h
    refine hh₀_inv.comp (bijOn_tanhHalf_canonStrip.2.2.1.mono hD_sub) ?_
    rintro _ ⟨w, hw, rfl⟩
    rwa [bijOn_tanhHalf_canonStrip.2.2.2.1 (hΩ₀_sub_S0 hw)]
  have hΓinv_maps : MapsTo Γinv (tanhHalf '' Ω₀) (ball (0 : ℂ) 1) := by
    rintro _ ⟨w, hw, rfl⟩
    dsimp [Γinv]
    rw [bijOn_tanhHalf_canonStrip.2.2.2.1 (hΩ₀_sub_S0 hw)]
    exact Function.invFunOn_mem (hh₀_bij.surjOn hw)
  have hΓinv_left : LeftInvOn Γinv Γ (ball (0 : ℂ) 1) := fun z hz ↦ by
    dsimp [Γ, Γinv]
    rw [bijOn_tanhHalf_canonStrip.2.2.2.1 (hΩ₀_sub_S0 (hh₀_bij.mapsTo hz))]
    exact hh₀_bij.injOn.leftInvOn_invFunOn hz
  rcases hg_bd with ⟨M, hM⟩
  let f : ℂ → ℂ := g ∘ Γinv
  have hf_diff : DifferentiableOn ℂ f (tanhHalf '' Ω₀) := hg_diff.comp hΓinv_diff hΓinv_maps
  have hf_bd : ∀ u ∈ tanhHalf '' Ω₀, ‖f u‖ ≤ M := fun u hu ↦ hM _ (hΓinv_maps hu)
  obtain ⟨Q, hQ_bd, hQ_lim⟩ := caratheodory_farrell_polynomial_approx
    hD_open hD_ne hD_sc (isBounded_ball.subset hD_sub) hD_int hD_conn hf_diff hf_bd
  let QΓ : ℕ → ℂ → ℂ := fun k z ↦ (Q k).eval (Γ z)
  have hQΓ_diff : ∀ k : ℕ, DifferentiableOn ℂ (QΓ k) (ball (0 : ℂ) 1) := fun k ↦
    (Q k).differentiable.comp_differentiableOn hΓ_diff
  have hQΓ_bd : ∀ k : ℕ, ∀ z ∈ ball (0 : ℂ) 1, ‖QΓ k z‖ ≤ max M 0 + 1 := fun k z hz ↦
    hQ_bd k (Γ z) (hΓ_bij.mapsTo hz)
  have hQΓ_ann : ∀ k : ℕ,
      ∫ θ, ψ θ * (DiskHardySpace.boundaryLp 2 (DiskHardySpace.ofBoundedHolomorphic 2
        (hQΓ_diff k) ⟨max M 0 + 1, hQΓ_bd k⟩) : AddCircle (1 : ℝ) → ℂ) θ
        ∂unitCircleMeasure = 0 := fun k ↦
    boundaryPairing_polynomial_comp_eq_zero hψ hΓ_diff
      (fun z hz ↦ hD_sub (hΓ_bij.mapsTo hz)) h_pow (Q k) ⟨max M 0 + 1, hQΓ_bd k⟩
  have hQΓ_lim : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k : ℕ ↦ QΓ k z) atTop (𝓝 (g z)) :=
    fun z hz ↦ by
      have hgz : g z = f (Γ z) := by dsimp [f]; rw [hΓinv_left hz]
      rw [hgz]
      exact hQ_lim (Γ z) (hΓ_bij.mapsTo hz)
  have ht_lim := tendsto_boundaryPairing_of_uniform_bdd_of_tendsto_pointwise
    hψ hQΓ_diff hQΓ_bd hg_diff ⟨M, hM⟩ hQΓ_lim
  have hconst : (fun k : ℕ ↦ ∫ θ, ψ θ * (DiskHardySpace.boundaryLp 2
      (DiskHardySpace.ofBoundedHolomorphic 2 (hQΓ_diff k) ⟨max M 0 + 1, hQΓ_bd k⟩) :
      AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure) = fun _ ↦ 0 := funext hQΓ_ann
  rw [hconst] at ht_lim
  exact tendsto_nhds_unique ht_lim tendsto_const_nhds

/-- **Weak-star completeness of bounded exponential frequencies on Carathéodory Koenigs domains**
(Bracci–Gallardo-Gutiérrez–Yakubovich, *J. Eur. Math. Soc.*, 2024, Theorem 1.1): every Koenigs
domain `Ω ⊆ ℂ` with bounded imaginary projection `koenigsImRange Ω`, `interior (closure Ω) = Ω`,
and `HasAtMostTwoComplComponents (closure Ω)` satisfies `HasWeakStarCompleteFrequencies Ω`
in Lean with standard axioms. -/
theorem IsKoenigsDomain.hasWeakStarCompleteFrequencies_of_bdd_im {Ω : Set ℂ}
    (hΩ : IsKoenigsDomain Ω) (hbdd : BddBelow (koenigsImRange Ω) ∧ BddAbove (koenigsImRange Ω))
    (hint : interior (closure Ω) = Ω) (hcomp : HasAtMostTwoComplComponents (closure Ω)) :
    HasWeakStarCompleteFrequencies Ω := by
  obtain ⟨scale, mid, hscale_pos, hΩ₀, hsub, hint₀, hcomp₀⟩ :=
    exists_affine_koenigsDomain_subset_piDivFour hΩ hbdd hint hcomp
  let Ω₀ : Set ℂ := (fun w : ℂ ↦ (scale : ℂ) * (w - (mid : ℂ) * I)) '' Ω
  change IsKoenigsDomain Ω₀ at hΩ₀
  change Ω₀ ⊆ {w : ℂ | |w.im| ≤ Real.pi / 4} at hsub
  change interior (closure Ω₀) = Ω₀ at hint₀
  change HasAtMostTwoComplComponents (closure Ω₀) at hcomp₀
  intro h hh_diff hh_bij ψ hψ h_ann g hg_diff hg_bd
  let h₀ : ℂ → ℂ := fun z ↦ (scale : ℂ) * (h z - (mid : ℂ) * I)
  have hh₀_diff : DifferentiableOn ℂ h₀ (ball (0 : ℂ) 1) :=
    (hh_diff.sub (differentiableOn_const _)).const_mul _
  have hscale_c : (scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hscale_pos.ne'
  have hh₀_bij : BijOn h₀ (ball (0 : ℂ) 1) Ω₀ := by
    refine ⟨fun z hz ↦ ⟨h z, hh_bij.mapsTo hz, rfl⟩,
      fun z₁ hz₁ z₂ hz₂ heq ↦ hh_bij.injOn hz₁ hz₂ (by
        have h1 := mul_left_cancel₀ hscale_c heq; linear_combination h1),
      ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hh_bij.surjOn hw
    exact ⟨z, hz, rfl⟩
  refine hasWeakStarCompleteFrequencies_of_subset_piDivFour hΩ₀ hsub hint₀ hcomp₀
    h₀ hh₀_diff hh₀_bij ψ hψ ?_ g hg_diff hg_bd
  intro lam hlam hbd
  set lam' : ℂ := (scale : ℂ) * lam
  have hlam' : lam' ∈ koenigsBoundedExpSet Ω := by
    obtain ⟨B, hB⟩ := hlam
    refine ⟨B + (lam * (scale : ℂ) * (mid : ℂ) * I).re, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have h1 : lam' * w = lam * ((scale : ℂ) * (w - (mid : ℂ) * I)) +
        lam * (scale : ℂ) * (mid : ℂ) * I := by dsimp [lam']; ring
    have hle : (lam * ((scale : ℂ) * (w - (mid : ℂ) * I))).re ≤ B :=
      hB ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    dsimp only
    rw [h1, Complex.add_re]
    exact add_le_add hle le_rfl
  set c_f : ℂ := Complex.exp (-(lam * (scale : ℂ) * (mid : ℂ) * I))
  have hsplit : ∀ z : ℂ, Complex.exp (lam * h₀ z) = c_f * Complex.exp (lam' * h z) := fun z ↦ by
    dsimp [h₀, lam', c_f]; rw [← Complex.exp_add]; congr 1; ring
  obtain ⟨Mlam, hMlam⟩ := mem_koenigsBoundedExpSet_iff_exists_norm_exp_le.mp hlam'
  have hbd_lam : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖Complex.exp (lam' * h z)‖ ≤ M :=
    ⟨Mlam, fun z hz ↦ hMlam _ (hh_bij.mapsTo hz)⟩
  have hd1 := Complex.differentiable_exp.comp_differentiableOn
    ((differentiableOn_const lam).mul hh₀_diff)
  have hd2 := Complex.differentiable_exp.comp_differentiableOn
    ((differentiableOn_const lam').mul hh_diff)
  have hf_eq : DiskHardySpace.ofBoundedHolomorphic 2 hd1 hbd =
      c_f • DiskHardySpace.ofBoundedHolomorphic 2 hd2 hbd_lam :=
    DiskHardySpace.ext fun z hz ↦ by
      rw [DiskHardySpace.ofBoundedHolomorphic_apply_of_mem _ _ _ hz, DiskHardySpace.smul_apply,
        DiskHardySpace.ofBoundedHolomorphic_apply_of_mem _ _ _ hz]
      exact hsplit z
  rw [hf_eq, map_smul]
  have hae := Lp.coeFn_smul c_f
    (DiskHardySpace.boundaryLp 2 (DiskHardySpace.ofBoundedHolomorphic 2 hd2 hbd_lam))
  have hmul_eq : ∫ θ, ψ θ * ((c_f • DiskHardySpace.boundaryLp 2
        (DiskHardySpace.ofBoundedHolomorphic 2 hd2 hbd_lam) : Lp ℂ _ _) :
        AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure =
      ∫ θ, c_f * (ψ θ * (DiskHardySpace.boundaryLp 2
        (DiskHardySpace.ofBoundedHolomorphic 2 hd2 hbd_lam) : AddCircle (1 : ℝ) → ℂ) θ)
        ∂unitCircleMeasure :=
    integral_congr_ae (hae.mono fun θ hθ ↦ by
      change ψ θ * _ = _; rw [hθ, Pi.smul_apply, smul_eq_mul]; ring)
  rw [hmul_eq, integral_const_mul, h_ann lam' hlam' hbd_lam, mul_zero]

/-- **`H^p` density of bounded exponential pullbacks on Carathéodory Koenigs domains**: for every
Koenigs domain `Ω ⊆ ℂ` with bounded imaginary projection, `interior (closure Ω) = Ω`, and
`HasAtMostTwoComplComponents (closure Ω)`, every `1 ≤ p < ∞`, and every conformal bijection
`h : ball 0 1 → Ω`, the complex linear span of
`{z ↦ exp (lam * h z) | lam ∈ koenigsBoundedExpSet Ω}`
is norm-dense in `Complex.DiskHardySpace p`. -/
theorem IsKoenigsDomain.dense_span_exp_diskHardySpace_of_bdd_im {Ω : Set ℂ}
    (hΩ : IsKoenigsDomain Ω) (hbdd : BddBelow (koenigsImRange Ω) ∧ BddAbove (koenigsImRange Ω))
    (hint : interior (closure Ω) = Ω) (hcomp : HasAtMostTwoComplComponents (closure Ω))
    (p : ℝ) [Fact (1 ≤ p)] {h : ℂ → ℂ} (hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hh_bij : BijOn h (ball (0 : ℂ) 1) Ω) :
    Dense (Submodule.span ℂ
      {f : DiskHardySpace p | ∃ lam ∈ koenigsBoundedExpSet Ω,
        ∀ z ∈ ball (0 : ℂ) 1, f z = Complex.exp (lam * h z)} :
      Set (DiskHardySpace p)) :=
  (hΩ.hasWeakStarCompleteFrequencies_of_bdd_im hbdd hint hcomp).dense_span_exp_diskHardySpace
    p hh_diff hh_bij

end BGYTheorem

end Complex

