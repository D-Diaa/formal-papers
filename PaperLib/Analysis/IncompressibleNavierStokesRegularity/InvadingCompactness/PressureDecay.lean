module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Basic.Interpolation
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.InvadingCompactness.CZRieszExtension
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.InvadingCompactness.PressurePoissonBall
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.ParabolicScaling
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.ScaledEnergy.LocalEnergy
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.ScaledEnergy.PressureDecay
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.SuitabilityScaling
import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.InnerProductSpace.Harmonic.InteriorLp

/-!
# Unconditional and Mean-Free Scaled Pressure Decay Estimates

This module proves the unconditional two-radius decay estimates for the scaled $L^{3/2}$ pressure
functional `scaledPressureD` and the slicewise mean-free pressure functional `meanFreePressureD`
of any three-dimensional Caffarelli–Kohn–Nirenberg suitable weak solution on an arbitrary open
space-time cylinder, with no auxiliary $L^4$ Gagliardo–Nirenberg hypothesis:

1. **Unconditional two-radius pressure decay (`scaledPressureD_decay_unconditional`)**:
   combining parabolic translation/rescaling (`IsSuitableWeakSolutionOn.translate`,
   `IsSuitableWeakSolutionOn.rescale`) with the unit-ball slicewise pressure Poisson identity
   (`ae_slice_pressure_poisson_unitBall`), the Calderón–Zygmund $L^{3/2}$ Riesz–Hessian pressure
   decomposition (`exists_pressure_decomp_ball_l32`), and harmonic $L^{3/2}$ ball decay
   (`setIntegral_ball_rpow_three_halves_le_of_weaklyHarmonicOn`) gives, for $0 < r \le \rho/2$,
   $D(\pi; z_0, r) \le 64 (r / \rho) D(\pi; z_0, \rho) +
     c_{\mathrm{uncond}} (\rho / r)^2 C(u; z_0, \rho)$.
2. **Mean-free pressure functional (`meanFreePressureD`)**:
   defines $D_{\mathrm{mf}}(\pi; z_0, r) = r^{-2} \iint_{Q(z_0, r)}
     |\pi(x, t) - \fint_{B(x_0, r)} \pi(\cdot, t)|^{3/2}\,dx\,dt$, proves nonnegativity,
   constant/time-shift invariance, parabolic translation and dilation invariances, and exhibits
   nontrivial positive and constant-vanishing witnesses.
3. **Harmonic $L^{3/2}$ mean-oscillation decay and drift-invariant mean-free pressure decay
   (`meanFreePressure_decay`)**:
   using Weyl's lemma (`TauCeti.WeaklyHarmonicOn.exists_harmonicOnNhd_ae_eq`), interior harmonic
   gradient bounds (`TauCeti.exists_norm_and_norm_fderiv_le_integral_norm_of_harmonicOnNhd`),
   the mean-value theorem, and constant-drift cancellation in the convective Hessian
   (`convective_hessian_sub_const_eq`), establishes for every $0 < r \le \rho/2$ and every
   constant drift $a \in \mathbb{R}^3$:
   $D_{\mathrm{mf}}(\pi; z_0, r) \le c_1 (r / \rho)^{5/2} D_{\mathrm{mf}}(\pi; z_0, \rho) +
     c_2 (\rho / r)^2 C(u - a; z_0, \rho)$.

## Main declarations

* `IncompressibleNavierStokes.uncondPressureDecayConst`
* `IncompressibleNavierStokes.uncondPressureDecayConst_pos`
* `IncompressibleNavierStokes.uncondPressureDecayConst_nonneg`
* `IncompressibleNavierStokes.scaledPressureD_decay_unconditional`
* `IncompressibleNavierStokes.meanFreePressureD`
* `IncompressibleNavierStokes.meanFreePressureD_def`
* `IncompressibleNavierStokes.meanFreePressureD_apply`
* `IncompressibleNavierStokes.meanFreePressureD_nonneg`
* `IncompressibleNavierStokes.meanFreePressureD_zero_right`
* `IncompressibleNavierStokes.meanFreePressureD_zero_left`
* `IncompressibleNavierStokes.meanFreePressureD_const`
* `IncompressibleNavierStokes.meanFreePressureD_add_timeFun`
* `IncompressibleNavierStokes.meanFreePressureD_translate`
* `IncompressibleNavierStokes.meanFreePressureD_rescalePress`
* `IncompressibleNavierStokes.exists_meanFreePressureD_pos`
* `IncompressibleNavierStokes.meanFreePressureConst₁`
* `IncompressibleNavierStokes.meanFreePressureConst₁_pos`
* `IncompressibleNavierStokes.meanFreePressureConst₂`
* `IncompressibleNavierStokes.meanFreePressureConst₂_pos`
* `IncompressibleNavierStokes.div_mul_scaledL3VelC_eq`
* `IncompressibleNavierStokes.meanFreePressure_decay`

## Source correspondence

* Unconditional Calderón–Zygmund $L^{3/2}$ pressure decay and slicewise mean-free pressure
  oscillation decay with constant-drift cancellation for three-dimensional suitable weak
  solutions (Caffarelli–Kohn–Nirenberg / Ladyzhenskaya–Seregin / Seregin–Šverák–Zhou
  $\varepsilon$-regularity framework).
-/

public section
noncomputable section

namespace IncompressibleNavierStokes

open EuclideanSpace MeasureTheory Metric Set Filter InnerProductSpace
open scoped ContDiff Distributions ENNReal Laplacian LineDeriv NNReal RealInnerProductSpace

/-! ### Elementary $L^{3/2}$ inequalities and unit-ball reduction helpers -/

private lemma abs_add_rpow_three_halves_le (a b : ℝ) :
    |a + b| ^ (3 / 2 : ℝ) ≤
      2 ^ (3 / 2 : ℝ) * (|a| ^ (3 / 2 : ℝ) + |b| ^ (3 / 2 : ℝ)) := by
  have h1 : |a + b| ≤ 2 * max |a| |b| := by
    calc |a + b| ≤ |a| + |b| := abs_add_le a b
      _ ≤ max |a| |b| + max |a| |b| := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max |a| |b| := by ring
  have hmax_nn : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
  have h2 : |a + b| ^ (3 / 2 : ℝ) ≤ 2 ^ (3 / 2 : ℝ) * (max |a| |b|) ^ (3 / 2 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) hmax_nn]
    exact Real.rpow_le_rpow (abs_nonneg _) h1 (by norm_num)
  have h3 : (max |a| |b|) ^ (3 / 2 : ℝ) ≤ |a| ^ (3 / 2 : ℝ) + |b| ^ (3 / 2 : ℝ) := by
    rcases le_total |a| |b| with hle | hle
    · rw [max_eq_right hle]; linarith [Real.rpow_nonneg (abs_nonneg a) (3 / 2 : ℝ)]
    · rw [max_eq_left hle]; linarith [Real.rpow_nonneg (abs_nonneg b) (3 / 2 : ℝ)]
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))

private lemma abs_sub_rpow_three_halves_le (a b : ℝ) :
    |a - b| ^ (3 / 2 : ℝ) ≤
      2 ^ (3 / 2 : ℝ) * (|a| ^ (3 / 2 : ℝ) + |b| ^ (3 / 2 : ℝ)) := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_rpow_three_halves_le a (-b)

private lemma two_rpow_three_halves_mul_self :
    (2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
  rw [← Real.rpow_add two_pos]; norm_num

private lemma two_rpow_three_halves_le_four : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (by norm_num : (3 / 2 : ℝ) ≤ 2)
  norm_num at h; exact h

private lemma norm_sub_pow_three_le (x y : Vec3) :
    ‖x - y‖ ^ 3 ≤ 8 * (‖x‖ ^ 3 + ‖y‖ ^ 3) := by
  have htri : ‖x - y‖ ≤ 2 * max ‖x‖ ‖y‖ := by
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ max ‖x‖ ‖y‖ + max ‖x‖ ‖y‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max ‖x‖ ‖y‖ := by ring
  have hmax3 : (max ‖x‖ ‖y‖) ^ 3 ≤ ‖x‖ ^ 3 + ‖y‖ ^ 3 := by
    rcases le_total ‖x‖ ‖y‖ with hle | hle
    · rw [max_eq_right hle]; linarith [pow_nonneg (norm_nonneg x) 3]
    · rw [max_eq_left hle]; linarith [pow_nonneg (norm_nonneg y) 3]
  calc ‖x - y‖ ^ 3 ≤ (2 * max ‖x‖ ‖y‖) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) htri 3
    _ = 8 * (max ‖x‖ ‖y‖) ^ 3 := by ring
    _ ≤ 8 * (‖x‖ ^ 3 + ‖y‖ ^ 3) := by linarith

private lemma holder_abs_ball_l32 {s : ℝ} {f : Vec3 → ℝ}
    (hf_m : AEStronglyMeasurable f (volume.restrict (ball (0 : Vec3) s)))
    (hf_int : IntegrableOn (fun x ↦ |f x| ^ (3 / 2 : ℝ)) (ball (0 : Vec3) s) volume) :
    IntegrableOn f (ball (0 : Vec3) s) volume ∧
      (∫ x in ball (0 : Vec3) s, |f x|) ≤
        volume.real (ball (0 : Vec3) s) ^ (1 / 3 : ℝ) *
          (∫ x in ball (0 : Vec3) s, |f x| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec3) s)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hf_mem : MemLp (fun x ↦ |f x|) (ENNReal.ofReal (3 / 2))
      (volume.restrict (ball (0 : Vec3) s)) := by
    rw [← integrable_norm_rpow_iff (continuous_abs.comp_aestronglyMeasurable hf_m)
      (by norm_num) ENNReal.ofReal_ne_top]
    refine hf_int.congr (Eventually.of_forall fun x ↦ ?_)
    simp only [Real.norm_eq_abs, abs_abs,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  have hf_abs_int : IntegrableOn (fun x ↦ |f x|) (ball (0 : Vec3) s) volume :=
    hf_mem.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))
  refine ⟨hf_abs_int.mono' hf_m (Eventually.of_forall fun _ ↦ le_rfl), ?_⟩
  have hpq : Real.HolderConjugate (3 / 2 : ℝ) 3 :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun _ ↦ zero_le_one)
    hf_mem (memLp_const 1)
  have hmeas : (volume.restrict (ball (0 : Vec3) s)).real Set.univ =
      volume.real (ball (0 : Vec3) s) := by
    rw [Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def]
  simp only [mul_one, Real.one_rpow, integral_const, smul_eq_mul, hmeas,
    show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num] at hhold
  simpa [mul_comm] using hhold

private lemma setIntegral_ball_abs_sub_setAverage_rpow_le {s : ℝ} (hs : 0 < s) {f : Vec3 → ℝ}
    (hf_m : AEStronglyMeasurable f (volume.restrict (ball (0 : Vec3) s)))
    (hf_int : IntegrableOn (fun x ↦ |f x| ^ (3 / 2 : ℝ)) (ball (0 : Vec3) s) volume) :
    IntegrableOn (fun x ↦ |f x - ⨍ y in ball (0 : Vec3) s, f y| ^ (3 / 2 : ℝ))
        (ball (0 : Vec3) s) volume ∧
      (∫ x in ball (0 : Vec3) s, |f x - ⨍ y in ball (0 : Vec3) s, f y| ^ (3 / 2 : ℝ)) ≤
        8 * ∫ x in ball (0 : Vec3) s, |f x| ^ (3 / 2 : ℝ) := by
  set c : ℝ := ⨍ y in ball (0 : Vec3) s, f y
  set V : ℝ := volume.real (ball (0 : Vec3) s)
  set I : ℝ := ∫ x in ball (0 : Vec3) s, |f x| ^ (3 / 2 : ℝ)
  have hV_pos : 0 < V := by
    dsimp only [V]; rw [volume_real_ball_vec3 hs.le]
    exact mul_pos (pow_pos hs 3) volume_real_unitBall_pos
  have hc_int : IntegrableOn (fun _ : Vec3 ↦ |c| ^ (3 / 2 : ℝ)) (ball (0 : Vec3) s) volume :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  have hsub_int : IntegrableOn (fun x ↦ |f x - c| ^ (3 / 2 : ℝ)) (ball (0 : Vec3) s) volume := by
    have hm : AEStronglyMeasurable (fun x ↦ |f x - c| ^ (3 / 2 : ℝ))
        (volume.restrict (ball (0 : Vec3) s)) :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).comp_aestronglyMeasurable
        (continuous_abs.comp_aestronglyMeasurable (hf_m.sub aestronglyMeasurable_const))
    refine ((hf_int.add hc_int).const_mul (2 ^ (3 / 2 : ℝ))).mono' hm
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact abs_sub_rpow_three_halves_le (f x) c
  refine ⟨hsub_int, ?_⟩
  have hI_nn : 0 ≤ I := setIntegral_nonneg measurableSet_ball
    fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hc_abs : |c| ≤ V⁻¹ * (V ^ (1 / 3 : ℝ) * I ^ (2 / 3 : ℝ)) := by
    rw [show c = V⁻¹ * ∫ y in ball (0 : Vec3) s, f y by
      simp only [c, V, setAverage_eq, smul_eq_mul], abs_mul,
      abs_of_pos (inv_pos.mpr hV_pos)]
    exact mul_le_mul_of_nonneg_left
      (abs_integral_le_integral_abs.trans (holder_abs_ball_l32 hf_m hf_int).2)
      (inv_nonneg.mpr hV_pos.le)
  have hc_rpow : V * |c| ^ (3 / 2 : ℝ) ≤ I := by
    have hr := Real.rpow_le_rpow (abs_nonneg c) hc_abs (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have hV_simp : (V⁻¹ * (V ^ (1 / 3 : ℝ) * I ^ (2 / 3 : ℝ))) ^ (3 / 2 : ℝ) = V⁻¹ * I := by
      rw [Real.mul_rpow (inv_nonneg.mpr hV_pos.le) (by positivity),
        Real.mul_rpow (Real.rpow_nonneg hV_pos.le _) (Real.rpow_nonneg hI_nn _),
        ← Real.rpow_mul hV_pos.le, ← Real.rpow_mul hI_nn,
        show (1 / 3 : ℝ) * (3 / 2) = 1 / 2 by norm_num,
        show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one, Real.inv_rpow hV_pos.le,
        show V ^ (3 / 2 : ℝ) = V * V ^ (1 / 2 : ℝ) by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hV_pos, Real.rpow_one]]
      have hV12 : V ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hV_pos _).ne'
      field_simp [hV_pos.ne', hV12]
    rw [hV_simp] at hr
    exact (mul_le_mul_of_nonneg_left hr hV_pos.le).trans_eq (mul_inv_cancel_left₀ hV_pos.ne' I)
  have h1 : (∫ x in ball (0 : Vec3) s, |f x - c| ^ (3 / 2 : ℝ)) ≤
      2 ^ (3 / 2 : ℝ) * (I + V * |c| ^ (3 / 2 : ℝ)) := by
    calc ∫ x in ball (0 : Vec3) s, |f x - c| ^ (3 / 2 : ℝ)
        ≤ ∫ x in ball (0 : Vec3) s, 2 ^ (3 / 2 : ℝ) * (|f x| ^ (3 / 2 : ℝ) + |c| ^ (3 / 2 : ℝ)) :=
          setIntegral_mono hsub_int ((hf_int.add hc_int).const_mul _)
            fun x ↦ abs_sub_rpow_three_halves_le (f x) c
      _ = 2 ^ (3 / 2 : ℝ) * (I + V * |c| ^ (3 / 2 : ℝ)) := by
          rw [integral_const_mul, integral_add hf_int hc_int, setIntegral_const, smul_eq_mul]
  have h2 : 2 ^ (3 / 2 : ℝ) * (I + V * |c| ^ (3 / 2 : ℝ)) ≤ 8 * I := by
    have hsum : I + V * |c| ^ (3 / 2 : ℝ) ≤ 2 * I := by linarith
    have hsum_nn : 0 ≤ I + V * |c| ^ (3 / 2 : ℝ) := by positivity
    exact (mul_le_mul two_rpow_three_halves_le_four hsum hsum_nn (by norm_num)).trans_eq (by ring)
  exact h1.trans h2

lemma suitable_unitBall_of_parabolicCyl_subset {Ω : Set Vec3} {t₁ t₂ ρ : ℝ}
    {z₀ : Spacetime3} {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (hsw : IsSuitableWeakSolutionOn Ω t₁ t₂ u π) (hρ : 0 < ρ)
    (hsub : parabolicCyl z₀ ρ ⊆ Ω ×ˢ Ioo t₁ t₂) :
    IsSuitableWeakSolutionOn (euclidBall 0 1) (-1) 0
      (rescaleVel ρ (fun z ↦ u (translateSpacetime z₀ z)))
      (rescalePress ρ (fun z ↦ π (translateSpacetime z₀ z))) := by
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  have hball_sub : euclidBall z₀.1 ρ ⊆ Ω := fun x hx ↦
    (hsub (mem_parabolicCyl_iff.mpr
      ⟨mem_euclidBall_iff.mp hx, by linarith, by linarith⟩ :
        (x, z₀.2 - ρ ^ 2 / 2) ∈ parabolicCyl z₀ ρ)).1
  have hIoo_sub : Ioo (z₀.2 - ρ ^ 2) z₀.2 ⊆ Ioo t₁ t₂ := fun t ht ↦
    (hsub (mem_parabolicCyl_iff.mpr
      ⟨by rw [dist_self]; exact hρ, ht.1, ht.2⟩ : (z₀.1, t) ∈ parabolicCyl z₀ ρ)).2
  have ht1_le : t₁ ≤ z₀.2 - ρ ^ 2 := by
    by_contra hlt
    push Not at hlt
    have hlt' : z₀.2 - ρ ^ 2 < min t₁ z₀.2 := lt_min hlt (by linarith)
    set mid : ℝ := (z₀.2 - ρ ^ 2 + min t₁ z₀.2) / 2
    have hmid : mid ∈ Ioo (z₀.2 - ρ ^ 2) z₀.2 := by
      refine ⟨by dsimp only [mid]; linarith, ?_⟩
      have hm : min t₁ z₀.2 ≤ z₀.2 := min_le_right _ _
      dsimp only [mid]; linarith
    have hmem := hIoo_sub hmid
    have hm1 : min t₁ z₀.2 ≤ t₁ := min_le_left _ _
    have h1 : t₁ < mid := hmem.1
    dsimp only [mid] at h1
    linarith
  have ht2_le : z₀.2 ≤ t₂ := by
    by_contra hlt
    push Not at hlt
    have h1 : max (z₀.2 - ρ ^ 2) t₂ < z₀.2 := max_lt (by linarith) hlt
    have hmid : (max (z₀.2 - ρ ^ 2) t₂ + z₀.2) / 2 ∈ Ioo (z₀.2 - ρ ^ 2) z₀.2 :=
      ⟨by linarith [le_max_left (z₀.2 - ρ ^ 2) t₂], by linarith⟩
    linarith [(hIoo_sub hmid).2, le_max_right (z₀.2 - ρ ^ 2) t₂]
  have hsubΩ : euclidBall (0 : Vec3) 1 ⊆
      (fun x : Vec3 ↦ ρ • x) ⁻¹' ((fun x ↦ x + z₀.1) ⁻¹' Ω) := fun x hx ↦ by
    rw [mem_preimage, mem_preimage]
    refine hball_sub (mem_euclidBall_iff.mpr ?_)
    rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hρ.le]
    rw [mem_euclidBall_iff, dist_zero_right] at hx
    exact (mul_lt_mul_of_pos_left hx hρ).trans_eq (mul_one ρ)
  exact ((hsw.translate z₀).rescale hρ).mono isOpen_ball hsubΩ (by norm_num)
    ((inv_mul_le_iff₀ hρ2).mpr (by linarith))
    (mul_nonneg (inv_nonneg.mpr hρ2.le) (sub_nonneg.mpr ht2_le))

lemma integrableOn_unitParabolicCyl_norm_pow_three_unitBall
    {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (hsw : IsSuitableWeakSolutionOn (euclidBall 0 1) (-1) 0 u π) :
    IntegrableOn (fun z ↦ ‖u z‖ ^ 3) (unitParabolicCyl 1) volume := by
  obtain ⟨_, _, hu_m, _, _, _, _, _, E₀, H, hE₀, hslice, _, hH_int, _, _⟩ :=
    isSuitableWeakSolutionOn_iff.mp hsw
  have hQ_eq : parabolicCyl (0, 0) 1 = euclidBall (0 : Vec3) 1 ×ˢ Ioo (-1 : ℝ) 0 := by
    rw [parabolicCyl_def, euclidBall_def, zero_sub, one_pow]
  have hbddA : HasSliceL2BoundOn u (0, 0) 1 := by
    refine hasSliceL2BoundOn_iff.mpr ⟨E₀, hE₀, ?_⟩
    rw [zero_sub, one_pow]; exact hslice.mono fun _ ht ↦ ⟨ht.1, ht.2.1⟩
  have h103 := integrableOn_parabolicCyl_norm_rpow_ten_div_three zero_lt_one
    (hQ_eq ▸ hu_m) hbddA (hQ_eq ▸ hH_int)
    (by rw [zero_sub, one_pow]; exact hslice.mono fun _ ht ↦ ht.2.2)
  have : IsFiniteMeasure (volume.restrict (parabolicCyl (0, 0) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_parabolicCyl_lt_top _ _⟩
  have hm103 : MemLp u (ENNReal.ofReal (10 / 3)) (volume.restrict (parabolicCyl (0, 0) 1)) :=
    (integrable_norm_rpow_iff (hQ_eq ▸ hu_m) (by norm_num) ENNReal.ofReal_ne_top).mp
      (by rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 10 / 3)]; exact h103)
  simpa [unitParabolicCyl_def, IntegrableOn, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3),
    Real.rpow_ofNat] using (hm103.mono_exponent
      (ENNReal.ofReal_le_ofReal (by norm_num : (3 : ℝ) ≤ 10 / 3))).integrable_norm_rpow
      (by norm_num) ENNReal.ofReal_ne_top

/-! ### Unconditional two-radius scaled pressure decay -/

/-- Universal positive constant for the unconditional two-radius scaled pressure decay estimate
`scaledPressureD_decay_unconditional`. -/
def uncondPressureDecayConst : ℝ :=
  68 * czHessianL32Const

private lemma uncondPressureDecayConst_eq :
    uncondPressureDecayConst = 68 * czHessianL32Const := rfl

/-- Positivity of `uncondPressureDecayConst`. -/
theorem uncondPressureDecayConst_pos : 0 < uncondPressureDecayConst := by
  rw [uncondPressureDecayConst_eq]
  have hcz := czHessianL32Const_pos
  positivity

/-- Nonnegativity of `uncondPressureDecayConst`. -/
@[simp]
theorem uncondPressureDecayConst_nonneg : 0 ≤ uncondPressureDecayConst :=
  uncondPressureDecayConst_pos.le

private lemma slice_uncond_pressure_decay {s : ℝ} (hs : 0 < s) (hs_half : s ≤ 1 / 2)
    {w : Vec3 → Vec3} {p : Vec3 → ℝ}
    (hw_m : AEStronglyMeasurable w (volume.restrict (ball (0 : Vec3) 1)))
    (hw3 : IntegrableOn (fun x ↦ ‖w x‖ ^ 3) (ball (0 : Vec3) 1) volume)
    (hp_loc : LocallyIntegrableOn p (ball (0 : Vec3) 1) volume)
    (hp_int : IntegrableOn (fun x ↦ |p x| ^ (3 / 2 : ℝ)) (ball (0 : Vec3) 1) volume)
    (hpois : ∀ φ : 𝓓(⟨ball (0 : Vec3) 1, isOpen_ball⟩, ℝ),
      (∫ x, Δ (φ : Vec3 → ℝ) x * p x) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
            (w x i * w x j) = 0) :
    (∫ x in ball (0 : Vec3) s, |p x| ^ (3 / 2 : ℝ)) ≤
      64 * s ^ 3 * (∫ x in ball (0 : Vec3) 1, |p x| ^ (3 / 2 : ℝ)) +
        uncondPressureDecayConst * ∫ x in ball (0 : Vec3) 1, ‖w x‖ ^ 3 := by
  have hs1 : s ≤ 1 := by linarith
  obtain ⟨π₁, hπ₁_lp, hπ₁_l32, hh_harm⟩ :=
    exists_pressure_decomp_ball_l32 zero_lt_one hw_m hw3 hp_loc hpois
  have hπ₁_int_all : Integrable (fun x ↦ |π₁ x| ^ (3 / 2 : ℝ)) volume := by
    have hint := hπ₁_lp.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top
    simpa only [Real.norm_eq_abs,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2)] using hint
  have hπ₁_le_all : ∀ {r : ℝ},
      (∫ x in ball (0 : Vec3) r, |π₁ x| ^ (3 / 2 : ℝ)) ≤
        czHessianL32Const * ∫ x in ball (0 : Vec3) 1, ‖w x‖ ^ 3 := fun {r} ↦
    (setIntegral_le_integral hπ₁_int_all
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).trans hπ₁_l32
  let h : Vec3 → ℝ := fun x ↦ p x - π₁ x
  have hh_int_1 : IntegrableOn (fun x ↦ |h x| ^ (3 / 2 : ℝ)) (ball (0 : Vec3) 1) volume := by
    have hm_h : AEStronglyMeasurable h (volume.restrict (ball (0 : Vec3) 1)) :=
      hp_loc.aestronglyMeasurable.sub
        (hπ₁_lp.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
    refine ((hp_int.add hπ₁_int_all.integrableOn).const_mul (2 ^ (3 / 2 : ℝ))).mono'
      ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).comp_aestronglyMeasurable
        (continuous_abs.comp_aestronglyMeasurable hm_h))
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact abs_sub_rpow_three_halves_le (p x) (π₁ x)
  have hh_le_1 : (∫ x in ball (0 : Vec3) 1, |h x| ^ (3 / 2 : ℝ)) ≤
      2 ^ (3 / 2 : ℝ) *
        ((∫ x in ball (0 : Vec3) 1, |p x| ^ (3 / 2 : ℝ)) +
          ∫ x in ball (0 : Vec3) 1, |π₁ x| ^ (3 / 2 : ℝ)) := by
    calc ∫ x in ball (0 : Vec3) 1, |h x| ^ (3 / 2 : ℝ)
        ≤ ∫ x in ball (0 : Vec3) 1,
            2 ^ (3 / 2 : ℝ) * (|p x| ^ (3 / 2 : ℝ) + |π₁ x| ^ (3 / 2 : ℝ)) :=
          setIntegral_mono hh_int_1 ((hp_int.add hπ₁_int_all.integrableOn).const_mul _)
            fun x ↦ abs_sub_rpow_three_halves_le (p x) (π₁ x)
      _ = 2 ^ (3 / 2 : ℝ) *
            ((∫ x in ball (0 : Vec3) 1, |p x| ^ (3 / 2 : ℝ)) +
              ∫ x in ball (0 : Vec3) 1, |π₁ x| ^ (3 / 2 : ℝ)) := by
          rw [integral_const_mul, integral_add hp_int hπ₁_int_all.integrableOn]
  have hh_decay : (∫ x in ball (0 : Vec3) s, |h x| ^ (3 / 2 : ℝ)) ≤
      8 * s ^ 3 * ∫ x in ball (0 : Vec3) 1, |h x| ^ (3 / 2 : ℝ) := by
    simpa only [div_one] using
      setIntegral_ball_rpow_three_halves_le_of_weaklyHarmonicOn hs hs_half hh_harm hh_int_1
  have hp_le_s : (∫ x in ball (0 : Vec3) s, |p x| ^ (3 / 2 : ℝ)) ≤
      2 ^ (3 / 2 : ℝ) *
        ((∫ x in ball (0 : Vec3) s, |h x| ^ (3 / 2 : ℝ)) +
          ∫ x in ball (0 : Vec3) s, |π₁ x| ^ (3 / 2 : ℝ)) := by
    have hh_int_s := hh_int_1.mono_set (ball_subset_ball hs1)
    calc ∫ x in ball (0 : Vec3) s, |p x| ^ (3 / 2 : ℝ)
        ≤ ∫ x in ball (0 : Vec3) s,
            2 ^ (3 / 2 : ℝ) * (|h x| ^ (3 / 2 : ℝ) + |π₁ x| ^ (3 / 2 : ℝ)) := by
          refine setIntegral_mono (hp_int.mono_set (ball_subset_ball hs1))
            ((hh_int_s.add hπ₁_int_all.integrableOn).const_mul _) fun x ↦ ?_
          have hadd : p x = h x + π₁ x := by simp [h]
          conv_lhs => rw [hadd]
          exact abs_add_rpow_three_halves_le (h x) (π₁ x)
      _ = 2 ^ (3 / 2 : ℝ) *
            ((∫ x in ball (0 : Vec3) s, |h x| ^ (3 / 2 : ℝ)) +
              ∫ x in ball (0 : Vec3) s, |π₁ x| ^ (3 / 2 : ℝ)) := by
          rw [integral_const_mul, integral_add hh_int_s hπ₁_int_all.integrableOn]
  have hcomb : (∫ x in ball (0 : Vec3) s, |p x| ^ (3 / 2 : ℝ)) ≤
      64 * s ^ 3 * (∫ x in ball (0 : Vec3) 1, |p x| ^ (3 / 2 : ℝ)) +
        64 * s ^ 3 * (∫ x in ball (0 : Vec3) 1, |π₁ x| ^ (3 / 2 : ℝ)) +
        2 ^ (3 / 2 : ℝ) * (∫ x in ball (0 : Vec3) s, |π₁ x| ^ (3 / 2 : ℝ)) := by
    have hstep1 := hh_decay.trans (mul_le_mul_of_nonneg_left hh_le_1 (by positivity))
    refine (hp_le_s.trans (mul_le_mul_of_nonneg_left (add_le_add hstep1 le_rfl)
      (by positivity))).trans_eq ?_
    calc (2 : ℝ) ^ (3 / 2 : ℝ) *
            (8 * s ^ 3 * ((2 : ℝ) ^ (3 / 2 : ℝ) *
              ((∫ x in ball (0 : Vec3) 1, |p x| ^ (3 / 2 : ℝ)) +
                ∫ x in ball (0 : Vec3) 1, |π₁ x| ^ (3 / 2 : ℝ))) +
              ∫ x in ball (0 : Vec3) s, |π₁ x| ^ (3 / 2 : ℝ))
        = 8 * ((2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ)) * s ^ 3 *
            ((∫ x in ball (0 : Vec3) 1, |p x| ^ (3 / 2 : ℝ)) +
              ∫ x in ball (0 : Vec3) 1, |π₁ x| ^ (3 / 2 : ℝ)) +
            (2 : ℝ) ^ (3 / 2 : ℝ) * ∫ x in ball (0 : Vec3) s, |π₁ x| ^ (3 / 2 : ℝ) := by ring
      _ = _ := by rw [two_rpow_three_halves_mul_self]; ring
  have hs3_le1 : s ^ 3 ≤ 1 := by nlinarith [sq_nonneg s]
  have hw3_nn : 0 ≤ czHessianL32Const * ∫ x in ball (0 : Vec3) 1, ‖w x‖ ^ 3 :=
    mul_nonneg czHessianL32Const_nonneg
      (setIntegral_nonneg measurableSet_ball fun _ _ ↦ pow_nonneg (norm_nonneg _) 3)
  have ht1 : 64 * s ^ 3 * (∫ x in ball (0 : Vec3) 1, |π₁ x| ^ (3 / 2 : ℝ)) ≤
      64 * (czHessianL32Const * ∫ x in ball (0 : Vec3) 1, ‖w x‖ ^ 3) := by
    calc 64 * s ^ 3 * (∫ x in ball (0 : Vec3) 1, |π₁ x| ^ (3 / 2 : ℝ))
        ≤ 64 * s ^ 3 * (czHessianL32Const * ∫ x in ball (0 : Vec3) 1, ‖w x‖ ^ 3) :=
          mul_le_mul_of_nonneg_left hπ₁_le_all (by positivity)
      _ ≤ 64 * 1 * (czHessianL32Const * ∫ x in ball (0 : Vec3) 1, ‖w x‖ ^ 3) :=
          mul_le_mul_of_nonneg_right (by linarith) hw3_nn
      _ = _ := by ring
  have ht2 : 2 ^ (3 / 2 : ℝ) * (∫ x in ball (0 : Vec3) s, |π₁ x| ^ (3 / 2 : ℝ)) ≤
      4 * (czHessianL32Const * ∫ x in ball (0 : Vec3) 1, ‖w x‖ ^ 3) :=
    mul_le_mul two_rpow_three_halves_le_four hπ₁_le_all
      (setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (by norm_num)
  rw [uncondPressureDecayConst_eq]
  linarith

private lemma scaledPressureD_decay_unconditional_unitBall {u : Spacetime3 → Vec3}
    {π : Spacetime3 → ℝ} (hsw : IsSuitableWeakSolutionOn (euclidBall 0 1) (-1) 0 u π)
    {s : ℝ} (hs : 0 < s) (hs_half : s ≤ 1 / 2) :
    scaledPressureD π (0, 0) s ≤
      64 * s * scaledPressureD π (0, 0) 1 +
        uncondPressureDecayConst * (1 / s) ^ 2 * scaledL3VelC u (0, 0) 1 := by
  have hs1 : s ≤ 1 := by linarith
  have hsubI : Ioo (-(s ^ 2)) 0 ⊆ Ioo (-1 : ℝ) 0 :=
    Ioo_subset_Ioo (neg_le_neg (by nlinarith)) le_rfl
  obtain ⟨_, _, _, _, hπ_int, _, _, _, _, _, _, hslice, _, _, _, _⟩ :=
    isSuitableWeakSolutionOn_iff.mp hsw
  have hu3_int := integrableOn_unitParabolicCyl_norm_pow_three_unitBall hsw
  have hprod_cyl : ∀ r : ℝ,
      (volume : Measure Spacetime3).restrict (unitParabolicCyl r) =
        (volume.restrict (ball (0 : Vec3) r)).prod (volume.restrict (Ioo (-(r ^ 2)) 0)) :=
    fun r ↦ by
      rw [unitParabolicCyl_def, parabolicCyl_def, zero_sub, Measure.volume_eq_prod,
        ← Measure.prod_restrict]
  have hQ1_eq : unitParabolicCyl 1 = euclidBall (0 : Vec3) 1 ×ˢ Ioo (-1 : ℝ) 0 := by
    rw [unitParabolicCyl_def, parabolicCyl_def, euclidBall_def, zero_sub, one_pow]
  have hπ_prod_1 : Integrable (fun z ↦ |π z| ^ (3 / 2 : ℝ))
      ((volume.restrict (ball (0 : Vec3) 1)).prod (volume.restrict (Ioo (-1 : ℝ) 0))) := by
    have := hQ1_eq ▸ hπ_int; rwa [IntegrableOn, hprod_cyl 1, one_pow] at this
  have hπ_prod_s : Integrable (fun z ↦ |π z| ^ (3 / 2 : ℝ))
      ((volume.restrict (ball (0 : Vec3) s)).prod (volume.restrict (Ioo (-(s ^ 2)) 0))) := by
    have hsubQ : unitParabolicCyl s ⊆ euclidBall (0 : Vec3) 1 ×ˢ Ioo (-1 : ℝ) 0 := by
      rw [← hQ1_eq, unitParabolicCyl_def, unitParabolicCyl_def]
      exact parabolicCyl_mono (0, 0) hs.le hs1
    have := hπ_int.mono_set hsubQ; rwa [IntegrableOn, hprod_cyl s] at this
  have hu3_prod_1 : Integrable (fun z ↦ ‖u z‖ ^ 3)
      ((volume.restrict (ball (0 : Vec3) 1)).prod (volume.restrict (Ioo (-1 : ℝ) 0))) := by
    rwa [IntegrableOn, hprod_cyl 1, one_pow] at hu3_int
  have hπ_sl := ae_restrict_of_ae_restrict_of_subset hsubI
    (((integrable_prod_iff' hπ_prod_1.aestronglyMeasurable).mp hπ_prod_1).1)
  have hu3_sl := ae_restrict_of_ae_restrict_of_subset hsubI
    (((integrable_prod_iff' hu3_prod_1.aestronglyMeasurable).mp hu3_prod_1).1)
  have hpois := ae_restrict_of_ae_restrict_of_subset hsubI
    (ae_slice_pressure_poisson_unitBall hsw zero_lt_one le_rfl)
  have hsl := ae_restrict_of_ae_restrict_of_subset hsubI hslice
  have hslice_ineq : ∀ᵐ t ∂volume.restrict (Ioo (-(s ^ 2)) 0),
      (∫ x in ball (0 : Vec3) s, |π (x, t)| ^ (3 / 2 : ℝ)) ≤
        64 * s ^ 3 * (∫ x in ball (0 : Vec3) 1, |π (x, t)| ^ (3 / 2 : ℝ)) +
          uncondPressureDecayConst * (∫ x in ball (0 : Vec3) 1, ‖u (x, t)‖ ^ 3) := by
    filter_upwards [hsl, hπ_sl, hu3_sl, hpois] with t hst hπt hu3t hpt
    exact slice_uncond_pressure_decay hs hs_half hst.1.aestronglyMeasurable hu3t hpt.1 hπt hpt.2
  have hπ_t_s : Integrable (fun t ↦ ∫ x in ball (0 : Vec3) 1, |π (x, t)| ^ (3 / 2 : ℝ))
      (volume.restrict (Ioo (-(s ^ 2)) 0)) :=
    IntegrableOn.mono_set hπ_prod_1.integral_prod_right hsubI
  have hu_t_s : Integrable (fun t ↦ ∫ x in ball (0 : Vec3) 1, ‖u (x, t)‖ ^ 3)
      (volume.restrict (Ioo (-(s ^ 2)) 0)) :=
    IntegrableOn.mono_set hu3_prod_1.integral_prod_right hsubI
  have hrhs_int : Integrable (fun t ↦
      64 * s ^ 3 * (∫ x in ball (0 : Vec3) 1, |π (x, t)| ^ (3 / 2 : ℝ)) +
        uncondPressureDecayConst * (∫ x in ball (0 : Vec3) 1, ‖u (x, t)‖ ^ 3))
      (volume.restrict (Ioo (-(s ^ 2)) 0)) :=
    (hπ_t_s.const_mul _).add (hu_t_s.const_mul _)
  have hint_t := integral_mono_ae hπ_prod_s.integral_prod_right hrhs_int hslice_ineq
  rw [integral_add (hπ_t_s.const_mul _) (hu_t_s.const_mul _),
    integral_const_mul, integral_const_mul] at hint_t
  have hQs_eq : (∫ z in unitParabolicCyl s, |π z| ^ (3 / 2 : ℝ)) =
      ∫ t in Ioo (-(s ^ 2)) 0, ∫ x in ball (0 : Vec3) s, |π (x, t)| ^ (3 / 2 : ℝ) := by
    rw [hprod_cyl s, integral_prod_symm _ hπ_prod_s]
  have hπ_mono :
      (∫ t in Ioo (-(s ^ 2)) 0, ∫ x in ball (0 : Vec3) 1, |π (x, t)| ^ (3 / 2 : ℝ)) ≤
        ∫ z in unitParabolicCyl 1, |π z| ^ (3 / 2 : ℝ) := by
    rw [hprod_cyl 1, one_pow, integral_prod_symm _ hπ_prod_1]
    exact setIntegral_mono_set hπ_prod_1.integral_prod_right
      (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_ball
        fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsubI.eventuallySubset
  have hu_mono :
      (∫ t in Ioo (-(s ^ 2)) 0, ∫ x in ball (0 : Vec3) 1, ‖u (x, t)‖ ^ 3) ≤
        ∫ z in unitParabolicCyl 1, ‖u z‖ ^ 3 := by
    rw [hprod_cyl 1, one_pow, integral_prod_symm _ hu3_prod_1]
    exact setIntegral_mono_set hu3_prod_1.integral_prod_right
      (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_ball
        fun _ _ ↦ pow_nonneg (norm_nonneg _) 3) hsubI.eventuallySubset
  have hcomb : (∫ z in unitParabolicCyl s, |π z| ^ (3 / 2 : ℝ)) ≤
      64 * s ^ 3 * (∫ z in unitParabolicCyl 1, |π z| ^ (3 / 2 : ℝ)) +
        uncondPressureDecayConst * ∫ z in unitParabolicCyl 1, ‖u z‖ ^ 3 := by
    rw [hQs_eq]
    exact hint_t.trans (add_le_add (mul_le_mul_of_nonneg_left hπ_mono (by positivity))
      (mul_le_mul_of_nonneg_left hu_mono uncondPressureDecayConst_nonneg))
  rw [scaledPressureD_apply, scaledPressureD_apply, scaledL3VelC_apply]
  simp only [← unitParabolicCyl_def, one_pow, inv_one, one_mul]
  refine (mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr (sq_nonneg s))).trans_eq ?_
  field_simp [hs.ne']

/-- **Unconditional two-radius scaled pressure decay**: for any suitable weak solution $(u, \pi)$
on $\Omega \times (t_1, t_2)$ with $Q(z_0, \rho) \subseteq \Omega \times (t_1, t_2)$ and any
$0 < r \le \rho / 2$ (with no auxiliary $L^4$ Gagliardo–Nirenberg assumption),
$$D(\pi; z_0, r) \le 64 (r / \rho)\, D(\pi; z_0, \rho) +
  \mathrm{uncondPressureDecayConst} \cdot (\rho / r)^2 \, C(u; z_0, \rho).$$ -/
theorem scaledPressureD_decay_unconditional {Ω : Set Vec3} {t₁ t₂ : ℝ}
    {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ} {z₀ : Spacetime3} {ρ r : ℝ}
    (hsw : IsSuitableWeakSolutionOn Ω t₁ t₂ u π)
    (hsub : parabolicCyl z₀ ρ ⊆ Ω ×ˢ Ioo t₁ t₂) (hr : 0 < r) (hrρ : r ≤ ρ / 2) :
    scaledPressureD π z₀ r ≤
      64 * (r / ρ) * scaledPressureD π z₀ ρ +
        uncondPressureDecayConst * (ρ / r) ^ 2 * scaledL3VelC u z₀ ρ := by
  have hρ : 0 < ρ := by linarith
  have hs : 0 < r / ρ := div_pos hr hρ
  have hs_half : r / ρ ≤ 1 / 2 := (div_le_iff₀ hρ).mpr (by linarith)
  let u' := rescaleVel ρ (fun z ↦ u (translateSpacetime z₀ z))
  let π' := rescalePress ρ (fun z ↦ π (translateSpacetime z₀ z))
  have hsw' := suitable_unitBall_of_parabolicCyl_subset hsw hρ hsub
  have h0_sc : parabolicPointScale ρ (0, 0) = (0, 0) := by ext <;> simp [parabolicPointScale_def]
  have h0_tr : translateSpacetime z₀ (0, 0) = z₀ := by ext <;> simp [translateSpacetime_def]
  have hDr : scaledPressureD π' (0, 0) (r / ρ) = scaledPressureD π z₀ r := by
    rw [scaledPressureD_rescalePress hρ, h0_sc, mul_div_cancel₀ r hρ.ne',
      scaledPressureD_translate, h0_tr]
  have hDρ : scaledPressureD π' (0, 0) 1 = scaledPressureD π z₀ ρ := by
    rw [scaledPressureD_rescalePress hρ, h0_sc, mul_one, scaledPressureD_translate, h0_tr]
  have hCρ : scaledL3VelC u' (0, 0) 1 = scaledL3VelC u z₀ ρ := by
    rw [scaledL3VelC_rescaleVel hρ, h0_sc, mul_one, scaledL3VelC_translate, h0_tr]
  have hdec := scaledPressureD_decay_unconditional_unitBall hsw' hs hs_half
  rw [hDr, hDρ, hCρ, one_div_div] at hdec
  exact hdec

/-! ### Slicewise mean-free pressure functional `meanFreePressureD` and its API -/

/-- Scale-invariant slicewise mean-free $L^{3/2}$ pressure functional
$D_{\mathrm{mf}}(\pi; z_0, r) = r^{-2} \iint_{Q(z_0, r)}
  |\pi(x, t) - \fint_{B(x_0, r)} \pi(\cdot, t)|^{3/2}\,dx\,dt$. -/
@[expose] def meanFreePressureD (π : Spacetime3 → ℝ) (z₀ : Spacetime3) (r : ℝ) : ℝ :=
  (r ^ 2)⁻¹ * ∫ z in parabolicCyl z₀ r,
    |π z - ⨍ x in euclidBall z₀.1 r, π (x, z.2)| ^ (3 / 2 : ℝ)

lemma meanFreePressureD_def (π : Spacetime3 → ℝ) (z₀ : Spacetime3) (r : ℝ) :
    meanFreePressureD π z₀ r =
      (r ^ 2)⁻¹ * ∫ z in parabolicCyl z₀ r,
        |π z - ⨍ x in euclidBall z₀.1 r, π (x, z.2)| ^ (3 / 2 : ℝ) := rfl

@[simp, grind =]
lemma meanFreePressureD_apply (π : Spacetime3 → ℝ) (z₀ : Spacetime3) (r : ℝ) :
    meanFreePressureD π z₀ r =
      (r ^ 2)⁻¹ * ∫ z in parabolicCyl z₀ r,
        |π z - ⨍ x in euclidBall z₀.1 r, π (x, z.2)| ^ (3 / 2 : ℝ) := rfl

/-- Nonnegativity of `meanFreePressureD`. -/
theorem meanFreePressureD_nonneg (π : Spacetime3 → ℝ) (z₀ : Spacetime3) (r : ℝ) :
    0 ≤ meanFreePressureD π z₀ r := by
  rw [meanFreePressureD_apply]
  exact mul_nonneg (inv_nonneg.mpr (sq_nonneg r))
    (setIntegral_nonneg (measurableSet_parabolicCyl z₀ r)
      fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)

lemma meanFreePressureD_zero_right (π : Spacetime3 → ℝ) (z₀ : Spacetime3) :
    meanFreePressureD π z₀ 0 = 0 := by
  simp [meanFreePressureD_apply]

lemma meanFreePressureD_zero_left (z₀ : Spacetime3) (r : ℝ) :
    meanFreePressureD 0 z₀ r = 0 := by
  simp [meanFreePressureD_apply]

/-- Constant functions have zero `meanFreePressureD` on every cylinder. -/
theorem meanFreePressureD_const (c : ℝ) (z₀ : Spacetime3) (r : ℝ) :
    meanFreePressureD (fun _ ↦ c) z₀ r = 0 := by
  rw [meanFreePressureD_apply]
  by_cases hr : 0 < r
  · have hpos : volume (euclidBall z₀.1 r) ≠ 0 := by
      rw [euclidBall_def]; exact (measure_ball_pos volume z₀.1 hr).ne'
    have hfin : volume (euclidBall z₀.1 r) ≠ (⊤ : ℝ≥0∞) := by
      rw [euclidBall_def]; exact measure_ball_lt_top.ne
    simp [setAverage_const hpos hfin]
  · have hemp : parabolicCyl z₀ r = ∅ := by
      rw [parabolicCyl_def, ball_eq_empty.mpr (not_lt.mp hr), empty_prod]
    simp [hemp]

/-- Invariance of `meanFreePressureD` under adding a purely time-dependent function $c(t)$,
whenever spatial slices $\pi(\cdot, t)$ are integrable on $B(x_0, r)$ for a.e.
$t \in (t_0 - r^2, t_0)$. -/
theorem meanFreePressureD_add_timeFun {π : Spacetime3 → ℝ} {c : ℝ → ℝ}
    {z₀ : Spacetime3} {r : ℝ}
    (hπ_sl : ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - r ^ 2) z₀.2),
      IntegrableOn (fun x ↦ π (x, t)) (euclidBall z₀.1 r) volume) :
    meanFreePressureD (fun z ↦ π z + c z.2) z₀ r = meanFreePressureD π z₀ r := by
  rw [meanFreePressureD_apply, meanFreePressureD_apply]
  by_cases hr : 0 < r
  · congr 1
    have hpos : volume (euclidBall z₀.1 r) ≠ 0 := by
      rw [euclidBall_def]; exact (measure_ball_pos volume z₀.1 hr).ne'
    have hfin : volume (euclidBall z₀.1 r) ≠ (⊤ : ℝ≥0∞) := by
      rw [euclidBall_def]; exact measure_ball_lt_top.ne
    have hprod : (volume : Measure Spacetime3).restrict (parabolicCyl z₀ r) =
        (volume.restrict (euclidBall z₀.1 r)).prod (volume.restrict (Ioo (z₀.2 - r ^ 2) z₀.2)) := by
      rw [parabolicCyl_def, euclidBall_def, Measure.volume_eq_prod, Measure.prod_restrict]
    have hae : ∀ᵐ z ∂volume.restrict (parabolicCyl z₀ r),
        IntegrableOn (fun x ↦ π (x, z.2)) (euclidBall z₀.1 r) volume := by
      rw [hprod]
      exact Measure.quasiMeasurePreserving_snd.ae hπ_sl
    refine integral_congr_ae (hae.mono fun z hz ↦ ?_)
    dsimp only
    have havg : (⨍ x in euclidBall z₀.1 r, (π (x, z.2) + c z.2)) =
        (⨍ x in euclidBall z₀.1 r, π (x, z.2)) + c z.2 := by
      rw [setAverage_fun_add hz (integrableOn_const (hs := hfin)), setAverage_const hpos hfin]
    rw [havg, add_sub_add_right_eq_sub]
  · have hemp : parabolicCyl z₀ r = ∅ := by
      rw [parabolicCyl_def, ball_eq_empty.mpr (not_lt.mp hr), empty_prod]
    simp [hemp]

private lemma setAverage_euclidBall_translate (x₀ y₀ : Vec3) (r : ℝ) (f : Vec3 → ℝ) :
    (⨍ x in euclidBall y₀ r, f (x + x₀)) = ⨍ y in euclidBall (y₀ + x₀) r, f y := by
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have hvol : volume.real (euclidBall y₀ r) = volume.real (euclidBall (y₀ + x₀) r) := by
    rw [euclidBall_def, euclidBall_def, Measure.addHaar_real_ball_center volume y₀ r,
      Measure.addHaar_real_ball_center volume (y₀ + x₀) r]
  have hint : (∫ x in euclidBall y₀ r, f (x + x₀)) = ∫ y in euclidBall (y₀ + x₀) r, f y := by
    let e := (Homeomorph.addRight x₀).toMeasurableEquiv
    have hmap : Measure.map e volume = volume := map_add_right_eq_self volume x₀
    have hpre : e ⁻¹' euclidBall (y₀ + x₀) r = euclidBall y₀ r := by
      ext x; simp [e, mem_euclidBall_iff]
    have heq := setIntegral_map_equiv (μ := volume) e f (euclidBall (y₀ + x₀) r)
    rw [hmap, hpre] at heq
    exact heq.symm
  rw [hvol, hint]

/-- Space-time translation invariance of `meanFreePressureD`:
$D_{\mathrm{mf}}(\pi \circ \tau_{z_0}; w_0, r) = D_{\mathrm{mf}}(\pi; \tau_{z_0}(w_0), r)$. -/
theorem meanFreePressureD_translate (π : Spacetime3 → ℝ) (z₀ w₀ : Spacetime3) (r : ℝ) :
    meanFreePressureD (fun z ↦ π (translateSpacetime z₀ z)) w₀ r =
      meanFreePressureD π (translateSpacetime z₀ w₀) r := by
  rw [meanFreePressureD_apply, meanFreePressureD_apply]
  congr 1
  have hpt : (fun z ↦ |π (translateSpacetime z₀ z) -
        ⨍ x in euclidBall w₀.1 r, π (translateSpacetime z₀ (x, z.2))| ^ (3 / 2 : ℝ)) =
      fun z ↦ |π (translateSpacetime z₀ z) -
        ⨍ y in euclidBall (translateSpacetime z₀ w₀).1 r,
          π (y, (translateSpacetime z₀ z).2)| ^ (3 / 2 : ℝ) := by
    funext z
    simp only [translateSpacetime_def]
    rw [setAverage_euclidBall_translate z₀.1 w₀.1 r (fun y ↦ π (y, z.2 + z₀.2))]
  rw [hpt, ← preimage_translateSpacetime_parabolicCyl z₀ w₀ r,
    setIntegral_translateSpacetime z₀ _
      (fun w ↦ |π w - ⨍ y in euclidBall (translateSpacetime z₀ w₀).1 r, π (y, w.2)| ^ (3 / 2 : ℝ))]

private lemma setAverage_euclidBall_smul {lam : ℝ} (hlam : 0 < lam) (x₀ : Vec3) (r : ℝ)
    (f : Vec3 → ℝ) :
    (⨍ x in euclidBall x₀ r, f (lam • x)) =
      ⨍ y in euclidBall (lam • x₀) (lam * r), f y := by
  by_cases hr : 0 < r
  · rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
    have hvol : volume.real (euclidBall (lam • x₀) (lam * r)) =
        lam ^ 3 * volume.real (euclidBall x₀ r) := by
      rw [euclidBall_def, euclidBall_def, Measure.addHaar_real_ball_center volume (lam • x₀),
        Measure.addHaar_real_ball_center volume x₀,
        volume_real_ball_vec3 (mul_pos hlam hr).le, volume_real_ball_vec3 hr.le]
      ring
    have hint : (∫ x in euclidBall x₀ r, f (lam • x)) =
        (lam ^ 3)⁻¹ * ∫ y in euclidBall (lam • x₀) (lam * r), f y := by
      let ex : Vec3 ≃ᵐ Vec3 := (Homeomorph.smul (Units.mk0 lam hlam.ne')).toMeasurableEquiv
      have hex : ∀ x : Vec3, ex x = lam • x := fun _ ↦ rfl
      have hpre : ex ⁻¹' euclidBall (lam • x₀) (lam * r) = euclidBall x₀ r := by
        ext x
        rw [mem_preimage, hex, mem_euclidBall_iff, mem_euclidBall_iff, dist_eq_norm, dist_eq_norm,
          ← smul_sub, norm_smul, Real.norm_of_nonneg hlam.le]
        exact ⟨fun h1 ↦ lt_of_mul_lt_mul_left h1 hlam.le, fun h1 ↦ mul_lt_mul_of_pos_left h1 hlam⟩
      have heq := setIntegral_map_equiv (μ := volume) ex f (euclidBall (lam • x₀) (lam * r))
      rw [map_smul_vec3_volume hlam, hpre, Measure.restrict_smul, integral_smul_measure,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at heq
      exact heq.symm
    have hv_pos : 0 < volume.real (euclidBall x₀ r) := by
      rw [euclidBall_def, Measure.addHaar_real_ball_center volume x₀ r,
        volume_real_ball_vec3 hr.le]
      exact mul_pos (pow_pos hr 3) volume_real_unitBall_pos
    rw [hvol, hint]
    field_simp [hlam.ne', hv_pos.ne']
  · have hle : r ≤ 0 := not_lt.mp hr
    have hemp1 : euclidBall x₀ r = ∅ := by rw [euclidBall_def]; exact ball_eq_empty.mpr hle
    have hemp2 : euclidBall (lam • x₀) (lam * r) = ∅ := by
      rw [euclidBall_def]; exact ball_eq_empty.mpr (mul_nonpos_of_nonneg_of_nonpos hlam.le hle)
    simp [hemp1, hemp2]

/-- Parabolic Navier–Stokes scaling invariance of `meanFreePressureD` ($\lambda > 0$):
$D_{\mathrm{mf}}(\pi_\lambda; z_0, r) = D_{\mathrm{mf}}(\pi; S_\lambda(z_0), \lambda r)$. -/
theorem meanFreePressureD_rescalePress {lam : ℝ} (hlam : 0 < lam)
    (π : Spacetime3 → ℝ) (z₀ : Spacetime3) (r : ℝ) :
    meanFreePressureD (rescalePress lam π) z₀ r =
      meanFreePressureD π (parabolicPointScale lam z₀) (lam * r) := by
  rw [meanFreePressureD_apply, meanFreePressureD_apply]
  have havg : ∀ z : Spacetime3,
      (⨍ x in euclidBall z₀.1 r, rescalePress lam π (x, z.2)) =
        lam ^ 2 * ⨍ y in euclidBall (parabolicPointScale lam z₀).1 (lam * r),
          π (y, (parabolicPointScale lam z).2) := fun z ↦ by
    simp only [rescalePress_apply, parabolicPointScale_def]
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, integral_const_mul,
      ← mul_assoc, mul_comm _ (lam ^ 2), mul_assoc, ← smul_eq_mul (volume.real _)⁻¹,
      ← setAverage_eq, setAverage_euclidBall_smul hlam z₀.1 r (fun y ↦ π (y, lam ^ 2 * z.2)),
      setAverage_eq, smul_eq_mul]
  have hpt : (fun z ↦ |rescalePress lam π z -
        ⨍ x in euclidBall z₀.1 r, rescalePress lam π (x, z.2)| ^ (3 / 2 : ℝ)) =
      fun z ↦ lam ^ 3 * |π (parabolicPointScale lam z) -
        ⨍ y in euclidBall (parabolicPointScale lam z₀).1 (lam * r),
          π (y, (parabolicPointScale lam z).2)| ^ (3 / 2 : ℝ) := funext fun z ↦ by
    rw [havg z, rescalePress_apply, ← mul_sub, abs_mul, abs_of_pos (sq_pos_of_pos hlam),
      Real.mul_rpow (sq_nonneg lam) (abs_nonneg _), ← Real.rpow_natCast lam 2,
      ← Real.rpow_mul hlam.le, show (2 : ℕ) * (3 / 2 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  rw [hpt, integral_const_mul, ← preimage_parabolicPointScale_parabolicCyl hlam z₀ r,
    setIntegral_parabolicPointScale hlam _
      (fun w ↦ |π w - ⨍ y in euclidBall (parabolicPointScale lam z₀).1 (lam * r),
        π (y, w.2)| ^ (3 / 2 : ℝ)), smul_eq_mul]
  by_cases hr : r = 0
  · subst hr; simp
  · field_simp [hlam.ne', hr]

/-- Non-degeneracy witness for `meanFreePressureD`: the linear coordinate pressure
$\pi_0(x, t) = x_0$ has strictly positive `meanFreePressureD` on the unit cylinder $Q_1$. -/
theorem exists_meanFreePressureD_pos :
    ∃ π₀ : Spacetime3 → ℝ, 0 < meanFreePressureD π₀ (0, 0) 1 := by
  refine ⟨fun z ↦ z.1 0, ?_⟩
  rw [meanFreePressureD_apply, one_pow, inv_one, one_mul]
  have hodd : (∫ x in euclidBall (0 : Vec3) 1, x 0) = 0 := by
    let e : Vec3 ≃ᵐ Vec3 := (Homeomorph.neg Vec3).toMeasurableEquiv
    have hmap : Measure.map e volume = volume := Measure.map_neg_eq_self (volume : Measure Vec3)
    have hpre : e ⁻¹' euclidBall (0 : Vec3) 1 = euclidBall (0 : Vec3) 1 := by
      ext x; simp [e, mem_euclidBall_iff, dist_zero_right]
    have heq := setIntegral_map_equiv (μ := volume) e (fun x : Vec3 ↦ x 0) (euclidBall (0 : Vec3) 1)
    rw [hmap, hpre] at heq
    have hneg : (∫ x in euclidBall (0 : Vec3) 1, (e x) 0) =
        -(∫ x in euclidBall (0 : Vec3) 1, x 0) := by
      change (∫ x in euclidBall (0 : Vec3) 1, (-x : Vec3) 0) = _
      simp_rw [PiLp.neg_apply, integral_neg]
    linarith
  have havg0 : (⨍ x in euclidBall (0 : Vec3) 1, x 0) = 0 := by
    rw [setAverage_eq, hodd, smul_zero]
  simp_rw [havg0, sub_zero]
  have hcont : Continuous (fun z : Spacetime3 ↦ |z.1 0| ^ (3 / 2 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).comp
      (continuous_abs.comp ((proj 0 : Vec3 →L[ℝ] ℝ).continuous.comp continuous_fst))
  have hint : IntegrableOn (fun z : Spacetime3 ↦ |z.1 0| ^ (3 / 2 : ℝ))
      (parabolicCyl (0, 0) 1) volume := by
    refine ContinuousOn.integrableOn_compact
      ((isCompact_closedBall (0 : Vec3) 1).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 0)))
      hcont.continuousOn |>.mono_set ?_
    rw [parabolicCyl_def, zero_sub, one_pow]
    exact Set.prod_mono ball_subset_closedBall Ioo_subset_Icc_self
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hint]
  let w : Spacetime3 := (single 0 (1 / 2 : ℝ), -(1 / 2 : ℝ))
  have hw_mem : w ∈ Function.support (fun z : Spacetime3 ↦ |z.1 0| ^ (3 / 2 : ℝ)) ∩
      parabolicCyl (0, 0) 1 := by
    refine ⟨?_, mem_parabolicCyl_iff.mpr ?_⟩
    · simp only [Function.mem_support, ne_eq, w]
      have hval : |(single (0 : Fin 3) (1 / 2 : ℝ) : Vec3) 0| = 1 / 2 := by simp
      rw [hval]
      exact (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) _).ne'
    · refine ⟨?_, by norm_num, by norm_num⟩
      rw [dist_zero_right]
      simp only [w, PiLp.norm_single, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
  exact ((isOpen_ne_fun hcont continuous_const).inter (isOpen_parabolicCyl (0, 0) 1)).measure_pos
    volume ⟨w, hw_mem⟩

/-! ### Harmonic $L^{3/2}$ mean-oscillation decay -/

private def harmGradL1Const : ℝ≥0 :=
  (TauCeti.exists_norm_and_norm_fderiv_le_integral_norm_of_harmonicOnNhd
    (E := Vec3) (F := ℝ) (μ := volume) (0 : Vec3) (by norm_num : (1 / 2 : ℝ) < 1)).choose

private lemma harmGradL1Const_spec {v : Vec3 → ℝ}
    (hv : HarmonicOnNhd v (ball (0 : Vec3) 1))
    (hv_int : IntegrableOn v (ball (0 : Vec3) 1) volume)
    {x : Vec3} (hx : x ∈ closedBall (0 : Vec3) (1 / 2)) :
    ‖fderiv ℝ v x‖ ≤ harmGradL1Const * ∫ y in ball (0 : Vec3) 1, ‖v y‖ :=
  ((TauCeti.exists_norm_and_norm_fderiv_le_integral_norm_of_harmonicOnNhd
    (E := Vec3) (F := ℝ) (μ := volume) (0 : Vec3) (by norm_num : (1 / 2 : ℝ) < 1)).choose_spec
      hv hv_int x hx).2

private def harmOscL32Const : ℝ :=
  volume.real (ball (0 : Vec3) 1) ^ (3 / 2 : ℝ) *
    (2 * ((harmGradL1Const : ℝ) + 1)) ^ (3 / 2 : ℝ)

private lemma harmOscL32Const_pos : 0 < harmOscL32Const := by
  dsimp only [harmOscL32Const]
  have hvol := volume_real_unitBall_pos
  have hc : (0 : ℝ) ≤ (harmGradL1Const : ℝ) := NNReal.coe_nonneg _
  positivity

private lemma setIntegral_ball_sub_setAverage_rpow_three_halves_le_of_weaklyHarmonicOn
    {s : ℝ} (hs : 0 < s) (hs_half : s ≤ 1 / 2) {h : Vec3 → ℝ}
    (hh : TauCeti.WeaklyHarmonicOn volume ⟨ball (0 : Vec3) 1, isOpen_ball⟩ h)
    (hh_int : IntegrableOn (fun x ↦ |h x| ^ (3 / 2 : ℝ)) (ball (0 : Vec3) 1) volume) :
    (∫ x in ball (0 : Vec3) s, |h x - ⨍ y in ball (0 : Vec3) s, h y| ^ (3 / 2 : ℝ)) ≤
      harmOscL32Const * s ^ (9 / 2 : ℝ) *
        ∫ x in ball (0 : Vec3) 1, |h x| ^ (3 / 2 : ℝ) := by
  have hs1 : s ≤ 1 := by linarith
  obtain ⟨v, hv_harm, hhv⟩ := hh.exists_harmonicOnNhd_ae_eq
  have hhv_s : h =ᵐ[volume.restrict (ball (0 : Vec3) s)] v :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hs1) hhv
  have havg_eq : (⨍ y in ball (0 : Vec3) s, h y) = ⨍ y in ball (0 : Vec3) s, v y :=
    setAverage_congr_fun measurableSet_ball ((ae_restrict_iff' measurableSet_ball).mp hhv_s)
  have hlhs : (∫ x in ball (0 : Vec3) s, |h x - ⨍ y in ball (0 : Vec3) s, h y| ^ (3 / 2 : ℝ)) =
      ∫ x in ball (0 : Vec3) s, |v x - ⨍ y in ball (0 : Vec3) s, v y| ^ (3 / 2 : ℝ) := by
    rw [havg_eq]
    exact setIntegral_congr_ae measurableSet_ball
      ((ae_restrict_iff' measurableSet_ball).mp hhv_s |>.mono fun x hx hm ↦ by rw [hx hm])
  have hrhs : (∫ x in ball (0 : Vec3) 1, |h x| ^ (3 / 2 : ℝ)) =
      ∫ x in ball (0 : Vec3) 1, |v x| ^ (3 / 2 : ℝ) :=
    setIntegral_congr_ae measurableSet_ball
      ((ae_restrict_iff' measurableSet_ball).mp hhv |>.mono fun x hx hm ↦ by rw [hx hm])
  have hv_int32 : IntegrableOn (fun x ↦ |v x| ^ (3 / 2 : ℝ)) (ball (0 : Vec3) 1) volume :=
    hh_int.congr_fun_ae (hhv.mono fun x hx ↦ by dsimp only; rw [hx])
  have hv_m1 : AEStronglyMeasurable v (volume.restrict (ball (0 : Vec3) 1)) :=
    hv_harm.continuousOn.aestronglyMeasurable measurableSet_ball
  obtain ⟨hv_int1, hv_l1_le⟩ := holder_abs_ball_l32 hv_m1 hv_int32
  rw [hlhs, hrhs]
  set C₀ : ℝ := (harmGradL1Const : ℝ) + 1
  set I1 : ℝ := ∫ y in ball (0 : Vec3) 1, |v y|
  set I32 : ℝ := ∫ y in ball (0 : Vec3) 1, |v y| ^ (3 / 2 : ℝ)
  have hC₀_pos : 0 < C₀ := by
    have hc : (0 : ℝ) ≤ (harmGradL1Const : ℝ) := NNReal.coe_nonneg _
    dsimp only [C₀]; positivity
  have hI1_nn : 0 ≤ I1 := setIntegral_nonneg measurableSet_ball fun _ _ ↦ abs_nonneg _
  have hI32_nn : 0 ≤ I32 := setIntegral_nonneg measurableSet_ball
    fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hgrad_bd : ∀ x ∈ ball (0 : Vec3) s, ‖fderiv ℝ v x‖ ≤ C₀ * I1 := fun x hx ↦ by
    have hx_cl : x ∈ closedBall (0 : Vec3) (1 / 2) :=
      closedBall_subset_closedBall hs_half (ball_subset_closedBall hx)
    have h1 := harmGradL1Const_spec hv_harm hv_int1 hx_cl
    simp only [Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp only [C₀]; linarith) hI1_nn)
  have hdiff_s : ∀ x ∈ ball (0 : Vec3) s, DifferentiableAt ℝ v x := fun x hx ↦
    (hv_harm.contDiffOn.contDiffAt
      (isOpen_ball.mem_nhds (ball_subset_ball hs1 hx))).differentiableAt (by simp)
  have hosc : ∀ x ∈ ball (0 : Vec3) s, ∀ y ∈ ball (0 : Vec3) s, |v x - v y| ≤ 2 * s * C₀ * I1 := by
    intro x hx y hy
    have hmvt := (convex_ball (0 : Vec3) s).norm_image_sub_le_of_norm_fderiv_le
      hdiff_s hgrad_bd hy hx
    rw [Real.norm_eq_abs] at hmvt
    have hxy : ‖x - y‖ ≤ 2 * s := by
      have h1 : ‖x‖ < s := mem_ball_zero_iff.mp hx
      have h2 : ‖y‖ < s := mem_ball_zero_iff.mp hy
      linarith [norm_sub_le x y]
    calc |v x - v y| ≤ C₀ * I1 * ‖x - y‖ := hmvt
      _ ≤ C₀ * I1 * (2 * s) := mul_le_mul_of_nonneg_left hxy (mul_nonneg hC₀_pos.le hI1_nn)
      _ = 2 * s * C₀ * I1 := by ring
  have hv_int_s : IntegrableOn v (ball (0 : Vec3) s) volume :=
    hv_int1.mono_set (ball_subset_ball hs1)
  have hdev : ∀ x ∈ ball (0 : Vec3) s,
      |v x - ⨍ y in ball (0 : Vec3) s, v y| ≤ 2 * s * C₀ * I1 := fun x hx ↦ by
    have hmem := Convex.set_average_mem (convex_closedBall (v x) (2 * s * C₀ * I1))
      isClosed_closedBall (measure_ball_pos volume (0 : Vec3) hs).ne' measure_ball_lt_top.ne
      ((ae_restrict_mem measurableSet_ball).mono fun y hy ↦ by
        rw [mem_closedBall, Real.dist_eq, abs_sub_comm]
        exact hosc x hx y hy) hv_int_s
    rwa [mem_closedBall, Real.dist_eq, abs_sub_comm] at hmem
  set L : ℝ := 2 * s * C₀ * I1
  have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
  have hint_le : (∫ x in ball (0 : Vec3) s, |v x - ⨍ y in ball (0 : Vec3) s, v y| ^ (3 / 2 : ℝ)) ≤
      volume.real (ball (0 : Vec3) s) * L ^ (3 / 2 : ℝ) := by
    have h1 : (∫ x in ball (0 : Vec3) s, |v x - ⨍ y in ball (0 : Vec3) s, v y| ^ (3 / 2 : ℝ)) ≤
        ∫ _ in ball (0 : Vec3) s, L ^ (3 / 2 : ℝ) :=
      setIntegral_mono_on
        (setIntegral_ball_abs_sub_setAverage_rpow_le hs
          (hv_m1.mono_measure (Measure.restrict_mono (ball_subset_ball hs1) le_rfl))
          (hv_int32.mono_set (ball_subset_ball hs1))).1
        (integrableOn_const (hs := measure_ball_lt_top.ne)) measurableSet_ball
        (fun x hx ↦ Real.rpow_le_rpow (abs_nonneg _) (hdev x hx) (by norm_num))
    simpa only [setIntegral_const, smul_eq_mul] using h1
  have hL_bd :
      L ≤ 2 * s * C₀ * (volume.real (ball (0 : Vec3) 1) ^ (1 / 3 : ℝ) * I32 ^ (2 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_left hv_l1_le (by positivity)
  have hLr : L ^ (3 / 2 : ℝ) ≤
      (2 * C₀) ^ (3 / 2 : ℝ) * s ^ (3 / 2 : ℝ) *
        volume.real (ball (0 : Vec3) 1) ^ (1 / 2 : ℝ) * I32 := by
    calc L ^ (3 / 2 : ℝ)
        ≤ (2 * s * C₀ *
            (volume.real (ball (0 : Vec3) 1) ^ (1 / 3 : ℝ) * I32 ^ (2 / 3 : ℝ))) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow hL_nn hL_bd (by norm_num)
      _ = ((2 * C₀) * s *
            (volume.real (ball (0 : Vec3) 1) ^ (1 / 3 : ℝ) * I32 ^ (2 / 3 : ℝ))) ^ (3 / 2 : ℝ) := by
          ring_nf
      _ = (2 * C₀) ^ (3 / 2 : ℝ) * s ^ (3 / 2 : ℝ) *
            ((volume.real (ball (0 : Vec3) 1) ^ (1 / 3 : ℝ)) ^ (3 / 2 : ℝ) *
              (I32 ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) hs.le,
            Real.mul_rpow (Real.rpow_nonneg volume_real_unitBall_pos.le _)
              (Real.rpow_nonneg hI32_nn _)]
      _ = (2 * C₀) ^ (3 / 2 : ℝ) * s ^ (3 / 2 : ℝ) *
            volume.real (ball (0 : Vec3) 1) ^ (1 / 2 : ℝ) * I32 := by
          rw [← Real.rpow_mul volume_real_unitBall_pos.le, ← Real.rpow_mul hI32_nn,
            show (1 / 3 : ℝ) * (3 / 2) = 1 / 2 by norm_num,
            show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one]
          ring
  refine hint_le.trans ((mul_le_mul_of_nonneg_left hLr measureReal_nonneg).trans_eq ?_)
  rw [volume_real_ball_vec3 hs.le]
  have hs_exp : s ^ 3 * s ^ (3 / 2 : ℝ) = s ^ (9 / 2 : ℝ) := by
    rw [← Real.rpow_natCast s 3, ← Real.rpow_add hs]; norm_num
  have hV_exp : volume.real (ball (0 : Vec3) 1) * volume.real (ball (0 : Vec3) 1) ^ (1 / 2 : ℝ) =
      volume.real (ball (0 : Vec3) 1) ^ (3 / 2 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one (volume.real (ball (0 : Vec3) 1))]
    rw [← Real.rpow_add volume_real_unitBall_pos]; norm_num
  dsimp only [harmOscL32Const, C₀]
  calc s ^ 3 * volume.real (ball (0 : Vec3) 1) *
        ((2 * ((harmGradL1Const : ℝ) + 1)) ^ (3 / 2 : ℝ) * s ^ (3 / 2 : ℝ) *
          volume.real (ball (0 : Vec3) 1) ^ (1 / 2 : ℝ) * I32)
      = (volume.real (ball (0 : Vec3) 1) * volume.real (ball (0 : Vec3) 1) ^ (1 / 2 : ℝ)) *
          (2 * ((harmGradL1Const : ℝ) + 1)) ^ (3 / 2 : ℝ) *
          (s ^ 3 * s ^ (3 / 2 : ℝ)) * I32 := by ring
    _ = volume.real (ball (0 : Vec3) 1) ^ (3 / 2 : ℝ) *
          (2 * ((harmGradL1Const : ℝ) + 1)) ^ (3 / 2 : ℝ) * s ^ (9 / 2 : ℝ) * I32 := by
        rw [hV_exp, hs_exp]

/-! ### Drift-invariant mean-free pressure decay -/

/-- Universal positive constant multiplying $(r / \rho)^{5/2} D_{\mathrm{mf}}(\pi; z_0, \rho)$ in
`meanFreePressure_decay`. -/
def meanFreePressureConst₁ : ℝ :=
  8 * harmOscL32Const

private lemma meanFreePressureConst₁_eq : meanFreePressureConst₁ = 8 * harmOscL32Const := rfl

/-- Positivity of `meanFreePressureConst₁`. -/
theorem meanFreePressureConst₁_pos : 0 < meanFreePressureConst₁ := by
  rw [meanFreePressureConst₁_eq]
  have h := harmOscL32Const_pos
  positivity

/-- Universal positive constant multiplying $(\rho / r)^2 C(u - a; z_0, \rho)$ in
`meanFreePressure_decay`. -/
def meanFreePressureConst₂ : ℝ :=
  (8 * harmOscL32Const + 32) * czHessianL32Const

private lemma meanFreePressureConst₂_eq :
    meanFreePressureConst₂ = (8 * harmOscL32Const + 32) * czHessianL32Const := rfl

/-- Positivity of `meanFreePressureConst₂`. -/
theorem meanFreePressureConst₂_pos : 0 < meanFreePressureConst₂ := by
  rw [meanFreePressureConst₂_eq]
  have h1 := harmOscL32Const_pos
  have h2 := czHessianL32Const_pos
  positivity

/-- Algebraic identity rewriting the convective error term in `meanFreePressure_decay`:
$(\rho / r)^2 C(w; z_0, \rho) = r^{-2} \iint_{Q(z_0, \rho)} \|w\|^3$ whenever $\rho \ne 0$. -/
theorem div_mul_scaledL3VelC_eq (w : Spacetime3 → Vec3) (z₀ : Spacetime3) {ρ r : ℝ}
    (hρ : ρ ≠ 0) :
    (ρ / r) ^ 2 * scaledL3VelC w z₀ ρ = (r ^ 2)⁻¹ * ∫ z in parabolicCyl z₀ ρ, ‖w z‖ ^ 3 := by
  rw [scaledL3VelC_apply]
  by_cases hr : r = 0
  · subst hr; simp
  · field_simp [hρ, hr]

lemma slice_meanFree_pressure_decay {s : ℝ} (hs : 0 < s) (hs_half : s ≤ 1 / 2)
    {w : Vec3 → Vec3} {p : Vec3 → ℝ} (a : Vec3)
    (hdiv : IsDistributionalDivFreeOn (ball (0 : Vec3) 1) w)
    (hw3 : IntegrableOn (fun x ↦ ‖w x‖ ^ 3) (ball (0 : Vec3) 1) volume)
    (hp_loc : LocallyIntegrableOn p (ball (0 : Vec3) 1) volume)
    (hp_int : IntegrableOn (fun x ↦ |p x| ^ (3 / 2 : ℝ)) (ball (0 : Vec3) 1) volume)
    (hpois : ∀ φ : 𝓓(⟨ball (0 : Vec3) 1, isOpen_ball⟩, ℝ),
      (∫ x, Δ (φ : Vec3 → ℝ) x * p x) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
            (w x i * w x j) = 0) :
    (∫ x in ball (0 : Vec3) s, |p x - ⨍ y in ball (0 : Vec3) s, p y| ^ (3 / 2 : ℝ)) ≤
      meanFreePressureConst₁ * s ^ (9 / 2 : ℝ) *
        (∫ x in ball (0 : Vec3) 1, |p x - ⨍ y in ball (0 : Vec3) 1, p y| ^ (3 / 2 : ℝ)) +
      meanFreePressureConst₂ * ∫ x in ball (0 : Vec3) 1, ‖w x - a‖ ^ 3 := by
  have hs1 : s ≤ 1 := by linarith
  have hw_m : AEStronglyMeasurable w (volume.restrict (ball (0 : Vec3) 1)) :=
    hdiv.1.aestronglyMeasurable
  have hw2 : IntegrableOn (fun x ↦ ‖w x‖ ^ 2) (ball (0 : Vec3) 1) volume :=
    integrableOn_norm_sq_of_cube hw_m hw3
  let wa : Vec3 → Vec3 := fun x ↦ w x - a
  have hwa_m : AEStronglyMeasurable wa (volume.restrict (ball (0 : Vec3) 1)) :=
    hw_m.sub aestronglyMeasurable_const
  have hwa3 : IntegrableOn (fun x ↦ ‖wa x‖ ^ 3) (ball (0 : Vec3) 1) volume := by
    have hconst : IntegrableOn (fun _ : Vec3 ↦ ‖a‖ ^ 3) (ball (0 : Vec3) 1) volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    refine ((hw3.add hconst).const_mul 8).mono' (hwa_m.norm.pow 3)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
    exact norm_sub_pow_three_le (w x) a
  have hpois_a : ∀ φ : 𝓓(⟨ball (0 : Vec3) 1, isOpen_ball⟩, ℝ),
      (∫ x, Δ (φ : Vec3 → ℝ) x * p x) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
            (wa x i * wa x j) = 0 := fun φ ↦ by
    have hcanc := convective_hessian_sub_const_eq hdiv hw2 a φ
    simpa only [wa, PiLp.sub_apply, hcanc] using hpois φ
  obtain ⟨π₁, hπ₁_lp, hπ₁_l32, hh_harm⟩ :=
    exists_pressure_decomp_ball_l32 zero_lt_one hwa_m hwa3 hp_loc hpois_a
  have hπ₁_int_all : Integrable (fun x ↦ |π₁ x| ^ (3 / 2 : ℝ)) volume := by
    have hint := hπ₁_lp.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top
    simpa only [Real.norm_eq_abs,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2)] using hint
  have hπ₁_le_all : ∀ {r : ℝ},
      (∫ x in ball (0 : Vec3) r, |π₁ x| ^ (3 / 2 : ℝ)) ≤
        czHessianL32Const * ∫ x in ball (0 : Vec3) 1, ‖wa x‖ ^ 3 := fun {r} ↦
    (setIntegral_le_integral hπ₁_int_all
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).trans hπ₁_l32
  set c₁ : ℝ := ⨍ y in ball (0 : Vec3) 1, p y
  let h : Vec3 → ℝ := fun x ↦ (p x - π₁ x) - c₁
  have hh_harm' : TauCeti.WeaklyHarmonicOn volume ⟨ball (0 : Vec3) 1, isOpen_ball⟩ h :=
    hh_harm.sub (InnerProductSpace.harmonicOnNhd_const c₁).weaklyHarmonicOn
  have hp_m1 : AEStronglyMeasurable p (volume.restrict (ball (0 : Vec3) 1)) :=
    hp_loc.aestronglyMeasurable
  have hp_sub_int1 : IntegrableOn (fun x ↦ |p x - c₁| ^ (3 / 2 : ℝ)) (ball (0 : Vec3) 1) volume :=
    (setIntegral_ball_abs_sub_setAverage_rpow_le zero_lt_one hp_m1 hp_int).1
  have hh_int_1 : IntegrableOn (fun x ↦ |h x| ^ (3 / 2 : ℝ)) (ball (0 : Vec3) 1) volume := by
    have hm_h : AEStronglyMeasurable h (volume.restrict (ball (0 : Vec3) 1)) :=
      (hp_m1.sub (hπ₁_lp.aestronglyMeasurable.mono_measure Measure.restrict_le_self)).sub
        aestronglyMeasurable_const
    refine ((hp_sub_int1.add hπ₁_int_all.integrableOn).const_mul (2 ^ (3 / 2 : ℝ))).mono'
      ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).comp_aestronglyMeasurable
        (continuous_abs.comp_aestronglyMeasurable hm_h))
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have heq : h x = (p x - c₁) - π₁ x := by dsimp only [h]; ring
    rw [heq]; exact abs_sub_rpow_three_halves_le (p x - c₁) (π₁ x)
  have hh_le_1 : (∫ x in ball (0 : Vec3) 1, |h x| ^ (3 / 2 : ℝ)) ≤
      2 ^ (3 / 2 : ℝ) *
        ((∫ x in ball (0 : Vec3) 1, |p x - c₁| ^ (3 / 2 : ℝ)) +
          ∫ x in ball (0 : Vec3) 1, |π₁ x| ^ (3 / 2 : ℝ)) := by
    calc ∫ x in ball (0 : Vec3) 1, |h x| ^ (3 / 2 : ℝ)
        ≤ ∫ x in ball (0 : Vec3) 1,
            2 ^ (3 / 2 : ℝ) * (|p x - c₁| ^ (3 / 2 : ℝ) + |π₁ x| ^ (3 / 2 : ℝ)) := by
          refine setIntegral_mono hh_int_1 ((hp_sub_int1.add hπ₁_int_all.integrableOn).const_mul _)
            fun x ↦ ?_
          have heq : h x = (p x - c₁) - π₁ x := by dsimp only [h]; ring
          rw [heq]; exact abs_sub_rpow_three_halves_le (p x - c₁) (π₁ x)
      _ = 2 ^ (3 / 2 : ℝ) *
            ((∫ x in ball (0 : Vec3) 1, |p x - c₁| ^ (3 / 2 : ℝ)) +
              ∫ x in ball (0 : Vec3) 1, |π₁ x| ^ (3 / 2 : ℝ)) := by
          rw [integral_const_mul, integral_add hp_sub_int1 hπ₁_int_all.integrableOn]
  have hh_osc := setIntegral_ball_sub_setAverage_rpow_three_halves_le_of_weaklyHarmonicOn
    hs hs_half hh_harm' hh_int_1
  have hπ₁_ms : AEStronglyMeasurable π₁ (volume.restrict (ball (0 : Vec3) s)) :=
    hπ₁_lp.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  obtain ⟨hπ₁_osc_int, hπ₁_osc_le⟩ :=
    setIntegral_ball_abs_sub_setAverage_rpow_le hs hπ₁_ms hπ₁_int_all.integrableOn
  have hh_ms : AEStronglyMeasurable h (volume.restrict (ball (0 : Vec3) s)) :=
    hh_harm'.locallyIntegrableOn.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (ball_subset_ball hs1) le_rfl)
  have hh_osc_int :
      IntegrableOn (fun x ↦ |h x - ⨍ y in ball (0 : Vec3) s, h y| ^ (3 / 2 : ℝ))
        (ball (0 : Vec3) s) volume :=
    (setIntegral_ball_abs_sub_setAverage_rpow_le hs hh_ms
      (hh_int_1.mono_set (ball_subset_ball hs1))).1
  have hp_ms : AEStronglyMeasurable p (volume.restrict (ball (0 : Vec3) s)) :=
    hp_m1.mono_measure (Measure.restrict_mono (ball_subset_ball hs1) le_rfl)
  have hp_osc_int :
      IntegrableOn (fun x ↦ |p x - ⨍ y in ball (0 : Vec3) s, p y| ^ (3 / 2 : ℝ))
        (ball (0 : Vec3) s) volume :=
    (setIntegral_ball_abs_sub_setAverage_rpow_le hs hp_ms
      (hp_int.mono_set (ball_subset_ball hs1))).1
  have havg_split : (⨍ y in ball (0 : Vec3) s, p y) =
      (⨍ y in ball (0 : Vec3) s, h y) + (⨍ y in ball (0 : Vec3) s, π₁ y) + c₁ := by
    have hh_int_s1 : IntegrableOn h (ball (0 : Vec3) s) volume :=
      (holder_abs_ball_l32 hh_ms (hh_int_1.mono_set (ball_subset_ball hs1))).1
    have hπ₁_int_s1 : IntegrableOn π₁ (ball (0 : Vec3) s) volume :=
      (holder_abs_ball_l32 hπ₁_ms hπ₁_int_all.integrableOn).1
    have hfin : volume (ball (0 : Vec3) s) ≠ (⊤ : ℝ≥0∞) := measure_ball_lt_top.ne
    have hpos : volume (ball (0 : Vec3) s) ≠ 0 := (measure_ball_pos volume (0 : Vec3) hs).ne'
    have havg1 := setAverage_add (hh_int_s1.add hπ₁_int_s1)
      (integrableOn_const (hs := hfin) :
        IntegrableOn (fun _ : Vec3 ↦ c₁) (ball (0 : Vec3) s) volume)
    have havg2 := setAverage_add hh_int_s1 hπ₁_int_s1
    have hpeq : (⨍ y in ball (0 : Vec3) s, p y) =
        ⨍ y in ball (0 : Vec3) s, (fun z ↦ h z + π₁ z + c₁) y :=
      setAverage_congr_fun measurableSet_ball
        (Eventually.of_forall fun y _ ↦ by dsimp only [h]; ring)
    rw [hpeq]
    simp only [Pi.add_apply] at havg1 havg2
    rw [havg1, havg2, setAverage_const hpos hfin]
  have hp_le_s : (∫ x in ball (0 : Vec3) s, |p x - ⨍ y in ball (0 : Vec3) s, p y| ^ (3 / 2 : ℝ)) ≤
      2 ^ (3 / 2 : ℝ) *
        ((∫ x in ball (0 : Vec3) s, |h x - ⨍ y in ball (0 : Vec3) s, h y| ^ (3 / 2 : ℝ)) +
          ∫ x in ball (0 : Vec3) s, |π₁ x - ⨍ y in ball (0 : Vec3) s, π₁ y| ^ (3 / 2 : ℝ)) := by
    calc ∫ x in ball (0 : Vec3) s, |p x - ⨍ y in ball (0 : Vec3) s, p y| ^ (3 / 2 : ℝ)
        ≤ ∫ x in ball (0 : Vec3) s, 2 ^ (3 / 2 : ℝ) *
            (|h x - ⨍ y in ball (0 : Vec3) s, h y| ^ (3 / 2 : ℝ) +
              |π₁ x - ⨍ y in ball (0 : Vec3) s, π₁ y| ^ (3 / 2 : ℝ)) := by
          refine setIntegral_mono hp_osc_int ((hh_osc_int.add hπ₁_osc_int).const_mul _) fun x ↦ ?_
          have hdecomp : p x - ⨍ y in ball (0 : Vec3) s, p y =
              (h x - ⨍ y in ball (0 : Vec3) s, h y) +
                (π₁ x - ⨍ y in ball (0 : Vec3) s, π₁ y) := by
            rw [havg_split]; dsimp only [h]; ring
          rw [hdecomp]; exact abs_add_rpow_three_halves_le _ _
      _ = 2 ^ (3 / 2 : ℝ) *
            ((∫ x in ball (0 : Vec3) s, |h x - ⨍ y in ball (0 : Vec3) s, h y| ^ (3 / 2 : ℝ)) +
              ∫ x in ball (0 : Vec3) s, |π₁ x - ⨍ y in ball (0 : Vec3) s, π₁ y| ^ (3 / 2 : ℝ)) := by
          rw [integral_const_mul, integral_add hh_osc_int hπ₁_osc_int]
  have hs92_le1 : s ^ (9 / 2 : ℝ) ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow hs.le hs1 (by norm_num : (0 : ℝ) ≤ 9 / 2)
  have hwa_nn : 0 ≤ czHessianL32Const * ∫ x in ball (0 : Vec3) 1, ‖wa x‖ ^ 3 :=
    mul_nonneg czHessianL32Const_nonneg
      (setIntegral_nonneg measurableSet_ball fun _ _ ↦ pow_nonneg (norm_nonneg _) 3)
  have hcomb : (∫ x in ball (0 : Vec3) s, |p x - ⨍ y in ball (0 : Vec3) s, p y| ^ (3 / 2 : ℝ)) ≤
      8 * harmOscL32Const * s ^ (9 / 2 : ℝ) *
        (∫ x in ball (0 : Vec3) 1, |p x - c₁| ^ (3 / 2 : ℝ)) +
      8 * harmOscL32Const * s ^ (9 / 2 : ℝ) *
        (∫ x in ball (0 : Vec3) 1, |π₁ x| ^ (3 / 2 : ℝ)) +
      2 ^ (3 / 2 : ℝ) * (8 * ∫ x in ball (0 : Vec3) s, |π₁ x| ^ (3 / 2 : ℝ)) := by
    have hstep1 := hh_osc.trans (mul_le_mul_of_nonneg_left hh_le_1
      (mul_nonneg harmOscL32Const_pos.le (Real.rpow_nonneg hs.le _)))
    refine (hp_le_s.trans (mul_le_mul_of_nonneg_left (add_le_add hstep1 hπ₁_osc_le)
      (by positivity))).trans_eq ?_
    calc (2 : ℝ) ^ (3 / 2 : ℝ) *
            (harmOscL32Const * s ^ (9 / 2 : ℝ) * ((2 : ℝ) ^ (3 / 2 : ℝ) *
              ((∫ x in ball (0 : Vec3) 1, |p x - c₁| ^ (3 / 2 : ℝ)) +
                ∫ x in ball (0 : Vec3) 1, |π₁ x| ^ (3 / 2 : ℝ))) +
              8 * ∫ x in ball (0 : Vec3) s, |π₁ x| ^ (3 / 2 : ℝ))
        = ((2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ)) * harmOscL32Const * s ^ (9 / 2 : ℝ) *
            ((∫ x in ball (0 : Vec3) 1, |p x - c₁| ^ (3 / 2 : ℝ)) +
              ∫ x in ball (0 : Vec3) 1, |π₁ x| ^ (3 / 2 : ℝ)) +
            (2 : ℝ) ^ (3 / 2 : ℝ) * (8 * ∫ x in ball (0 : Vec3) s, |π₁ x| ^ (3 / 2 : ℝ)) := by
          ring
      _ = _ := by rw [two_rpow_three_halves_mul_self]; ring
  have ht1 : 8 * harmOscL32Const * s ^ (9 / 2 : ℝ) *
        (∫ x in ball (0 : Vec3) 1, |π₁ x| ^ (3 / 2 : ℝ)) ≤
      8 * harmOscL32Const * (czHessianL32Const * ∫ x in ball (0 : Vec3) 1, ‖wa x‖ ^ 3) := by
    have hch := harmOscL32Const_pos.le
    calc 8 * harmOscL32Const * s ^ (9 / 2 : ℝ) * (∫ x in ball (0 : Vec3) 1, |π₁ x| ^ (3 / 2 : ℝ))
        ≤ 8 * harmOscL32Const * s ^ (9 / 2 : ℝ) *
            (czHessianL32Const * ∫ x in ball (0 : Vec3) 1, ‖wa x‖ ^ 3) :=
          mul_le_mul_of_nonneg_left hπ₁_le_all (by positivity)
      _ ≤ 8 * harmOscL32Const * 1 *
            (czHessianL32Const * ∫ x in ball (0 : Vec3) 1, ‖wa x‖ ^ 3) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hs92_le1 (by positivity)) hwa_nn
      _ = _ := by ring
  have ht2 : 2 ^ (3 / 2 : ℝ) * (8 * ∫ x in ball (0 : Vec3) s, |π₁ x| ^ (3 / 2 : ℝ)) ≤
      32 * (czHessianL32Const * ∫ x in ball (0 : Vec3) 1, ‖wa x‖ ^ 3) := by
    calc 2 ^ (3 / 2 : ℝ) * (8 * ∫ x in ball (0 : Vec3) s, |π₁ x| ^ (3 / 2 : ℝ))
        ≤ 4 * (8 * (czHessianL32Const * ∫ x in ball (0 : Vec3) 1, ‖wa x‖ ^ 3)) :=
          mul_le_mul two_rpow_three_halves_le_four
            (mul_le_mul_of_nonneg_left hπ₁_le_all (by norm_num))
            (mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_ball
              fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)) (by norm_num)
      _ = _ := by ring
  rw [meanFreePressureConst₁_eq, meanFreePressureConst₂_eq]
  linarith

lemma integrable_meanFree_slice {π : Spacetime3 → ℝ} {r : ℝ} (hr : 0 < r)
    (hπ_m : AEStronglyMeasurable π (volume.restrict (unitParabolicCyl r)))
    (hπ_int : IntegrableOn (fun z ↦ |π z| ^ (3 / 2 : ℝ)) (unitParabolicCyl r) volume) :
    Integrable (fun z : Spacetime3 ↦
        |π z - ⨍ x in ball (0 : Vec3) r, π (x, z.2)| ^ (3 / 2 : ℝ))
      ((volume.restrict (ball (0 : Vec3) r)).prod (volume.restrict (Ioo (-(r ^ 2)) 0))) := by
  have hprod : (volume : Measure Spacetime3).restrict (unitParabolicCyl r) =
      (volume.restrict (ball (0 : Vec3) r)).prod (volume.restrict (Ioo (-(r ^ 2)) 0)) := by
    rw [unitParabolicCyl_def, parabolicCyl_def, zero_sub, Measure.volume_eq_prod,
      ← Measure.prod_restrict]
  have hπ_m' : AEStronglyMeasurable π
      ((volume.restrict (ball (0 : Vec3) r)).prod (volume.restrict (Ioo (-(r ^ 2)) 0))) :=
    hprod ▸ hπ_m
  have hπ_int' : Integrable (fun z ↦ |π z| ^ (3 / 2 : ℝ))
      ((volume.restrict (ball (0 : Vec3) r)).prod (volume.restrict (Ioo (-(r ^ 2)) 0))) :=
    hprod ▸ hπ_int.integrable
  have havg_m : AEStronglyMeasurable (fun t : ℝ ↦ ⨍ x in ball (0 : Vec3) r, π (x, t))
      (volume.restrict (Ioo (-(r ^ 2)) 0)) := by
    have heq : (fun t : ℝ ↦ ⨍ x in ball (0 : Vec3) r, π (x, t)) =
        (volume.real (ball (0 : Vec3) r))⁻¹ • fun t ↦ ∫ x in ball (0 : Vec3) r, π (x, t) :=
      funext fun t ↦ setAverage_eq (μ := volume) (f := fun x ↦ π (x, t)) (ball (0 : Vec3) r)
    rw [heq]
    exact hπ_m'.prod_swap.integral_prod_right'.const_smul _
  have hdiff_m : AEStronglyMeasurable
      (fun z : Spacetime3 ↦ |π z - ⨍ x in ball (0 : Vec3) r, π (x, z.2)| ^ (3 / 2 : ℝ))
      ((volume.restrict (ball (0 : Vec3) r)).prod (volume.restrict (Ioo (-(r ^ 2)) 0))) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).comp_aestronglyMeasurable
      (continuous_abs.comp_aestronglyMeasurable (hπ_m'.sub havg_m.comp_snd))
  have hπ_sl := ((integrable_prod_iff' hπ_int'.aestronglyMeasurable).mp hπ_int').1
  have hπ_msl : ∀ᵐ t ∂volume.restrict (Ioo (-(r ^ 2)) 0),
      AEStronglyMeasurable (fun x ↦ π (x, t)) (volume.restrict (ball (0 : Vec3) r)) :=
    hπ_m'.prod_swap.prodMk_left
  rw [integrable_prod_iff' hdiff_m]
  refine ⟨(hπ_msl.and hπ_sl).mono fun t ⟨hmt, hint_t⟩ ↦
      (setIntegral_ball_abs_sub_setAverage_rpow_le hr hmt hint_t).1, ?_⟩
  refine (hπ_int'.integral_prod_right.const_mul 8).mono'
    hdiff_m.prod_swap.norm.integral_prod_right' ((hπ_msl.and hπ_sl).mono fun t ⟨hmt, hint_t⟩ ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hnorm_eq : (∫ x in ball (0 : Vec3) r,
        ‖|π (x, t) - ⨍ y in ball (0 : Vec3) r, π (y, t)| ^ (3 / 2 : ℝ)‖) =
      ∫ x in ball (0 : Vec3) r, |π (x, t) - ⨍ y in ball (0 : Vec3) r, π (y, t)| ^ (3 / 2 : ℝ) :=
    integral_congr_ae (Eventually.of_forall fun _ ↦
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _))
  rw [hnorm_eq]
  exact (setIntegral_ball_abs_sub_setAverage_rpow_le hr hmt hint_t).2

private lemma meanFreePressure_decay_unitBall {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (hsw : IsSuitableWeakSolutionOn (euclidBall 0 1) (-1) 0 u π)
    {s : ℝ} (hs : 0 < s) (hs_half : s ≤ 1 / 2) (a : Vec3) :
    meanFreePressureD π (0, 0) s ≤
      meanFreePressureConst₁ * s ^ (5 / 2 : ℝ) * meanFreePressureD π (0, 0) 1 +
        meanFreePressureConst₂ * (1 / s) ^ 2 * scaledL3VelC (fun z ↦ u z - a) (0, 0) 1 := by
  have hs1 : s ≤ 1 := by linarith
  have hsubI : Ioo (-(s ^ 2)) 0 ⊆ Ioo (-1 : ℝ) 0 :=
    Ioo_subset_Ioo (neg_le_neg (by nlinarith)) le_rfl
  obtain ⟨_, _, hu_m, hπ_m, hπ_int, _, _, hdiv, _, _, _, _, _, _, _, _⟩ :=
    isSuitableWeakSolutionOn_iff.mp hsw
  have hu3_int := integrableOn_unitParabolicCyl_norm_pow_three_unitBall hsw
  have hprod_cyl : ∀ r : ℝ,
      (volume : Measure Spacetime3).restrict (unitParabolicCyl r) =
        (volume.restrict (ball (0 : Vec3) r)).prod (volume.restrict (Ioo (-(r ^ 2)) 0)) :=
    fun r ↦ by
      rw [unitParabolicCyl_def, parabolicCyl_def, zero_sub, Measure.volume_eq_prod,
        ← Measure.prod_restrict]
  have hQ1_eq : unitParabolicCyl 1 = euclidBall (0 : Vec3) 1 ×ˢ Ioo (-1 : ℝ) 0 := by
    rw [unitParabolicCyl_def, parabolicCyl_def, euclidBall_def, zero_sub, one_pow]
  have hsubQ_s : unitParabolicCyl s ⊆ euclidBall (0 : Vec3) 1 ×ˢ Ioo (-1 : ℝ) 0 := by
    rw [← hQ1_eq, unitParabolicCyl_def, unitParabolicCyl_def]
    exact parabolicCyl_mono (0, 0) hs.le hs1
  have hπ_mf_1 := integrable_meanFree_slice zero_lt_one (hQ1_eq ▸ hπ_m) (hQ1_eq ▸ hπ_int)
  rw [one_pow] at hπ_mf_1
  have hπ_mf_s := integrable_meanFree_slice hs
    (hπ_m.mono_measure (Measure.restrict_mono hsubQ_s le_rfl)) (hπ_int.mono_set hsubQ_s)
  have hπ_prod_1 : Integrable (fun z ↦ |π z| ^ (3 / 2 : ℝ))
      ((volume.restrict (ball (0 : Vec3) 1)).prod (volume.restrict (Ioo (-1 : ℝ) 0))) := by
    have := hQ1_eq ▸ hπ_int; rwa [IntegrableOn, hprod_cyl 1, one_pow] at this
  have hu3_prod_1 : Integrable (fun z ↦ ‖u z‖ ^ 3)
      ((volume.restrict (ball (0 : Vec3) 1)).prod (volume.restrict (Ioo (-1 : ℝ) 0))) := by
    rwa [IntegrableOn, hprod_cyl 1, one_pow] at hu3_int
  have hua3_int : IntegrableOn (fun z ↦ ‖u z - a‖ ^ 3) (unitParabolicCyl 1) volume := by
    have hconst : IntegrableOn (fun _ : Spacetime3 ↦ ‖a‖ ^ 3) (unitParabolicCyl 1) volume :=
      integrableOn_const (hs := by
        rw [unitParabolicCyl_def]; exact (volume_parabolicCyl_lt_top _ _).ne)
    refine ((hu3_int.add hconst).const_mul 8).mono'
      (((hQ1_eq ▸ hu_m).sub aestronglyMeasurable_const).norm.pow 3)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
    exact norm_sub_pow_three_le (u z) a
  have hua3_prod_1 : Integrable (fun z ↦ ‖u z - a‖ ^ 3)
      ((volume.restrict (ball (0 : Vec3) 1)).prod (volume.restrict (Ioo (-1 : ℝ) 0))) := by
    rwa [IntegrableOn, hprod_cyl 1, one_pow] at hua3_int
  have hπ_sl := ae_restrict_of_ae_restrict_of_subset hsubI
    (((integrable_prod_iff' hπ_prod_1.aestronglyMeasurable).mp hπ_prod_1).1)
  have hu3_sl := ae_restrict_of_ae_restrict_of_subset hsubI
    (((integrable_prod_iff' hu3_prod_1.aestronglyMeasurable).mp hu3_prod_1).1)
  have hpois := ae_restrict_of_ae_restrict_of_subset hsubI
    (ae_slice_pressure_poisson_unitBall hsw zero_lt_one le_rfl)
  have hdiv_s := ae_restrict_of_ae_restrict_of_subset hsubI hdiv
  have hslice_ineq : ∀ᵐ t ∂volume.restrict (Ioo (-(s ^ 2)) 0),
      (∫ x in ball (0 : Vec3) s, |π (x, t) - ⨍ y in ball (0 : Vec3) s, π (y, t)| ^ (3 / 2 : ℝ)) ≤
        meanFreePressureConst₁ * s ^ (9 / 2 : ℝ) *
          (∫ x in ball (0 : Vec3) 1,
            |π (x, t) - ⨍ y in ball (0 : Vec3) 1, π (y, t)| ^ (3 / 2 : ℝ)) +
        meanFreePressureConst₂ * (∫ x in ball (0 : Vec3) 1, ‖u (x, t) - a‖ ^ 3) := by
    filter_upwards [hdiv_s, hπ_sl, hu3_sl, hpois] with t hdt hπt hu3t hpt
    exact slice_meanFree_pressure_decay hs hs_half a
      (by rwa [← euclidBall_def]) hu3t hpt.1 hπt hpt.2
  have hπ_mf_t : Integrable (fun t ↦ ∫ x in ball (0 : Vec3) 1,
        |π (x, t) - ⨍ y in ball (0 : Vec3) 1, π (y, t)| ^ (3 / 2 : ℝ))
      (volume.restrict (Ioo (-(s ^ 2)) 0)) :=
    IntegrableOn.mono_set hπ_mf_1.integral_prod_right hsubI
  have hua_t : Integrable (fun t ↦ ∫ x in ball (0 : Vec3) 1, ‖u (x, t) - a‖ ^ 3)
      (volume.restrict (Ioo (-(s ^ 2)) 0)) :=
    IntegrableOn.mono_set hua3_prod_1.integral_prod_right hsubI
  have hrhs_int : Integrable (fun t ↦
      meanFreePressureConst₁ * s ^ (9 / 2 : ℝ) *
        (∫ x in ball (0 : Vec3) 1,
          |π (x, t) - ⨍ y in ball (0 : Vec3) 1, π (y, t)| ^ (3 / 2 : ℝ)) +
      meanFreePressureConst₂ * (∫ x in ball (0 : Vec3) 1, ‖u (x, t) - a‖ ^ 3))
      (volume.restrict (Ioo (-(s ^ 2)) 0)) :=
    (hπ_mf_t.const_mul _).add (hua_t.const_mul _)
  have hint_t := integral_mono_ae hπ_mf_s.integral_prod_right hrhs_int hslice_ineq
  rw [integral_add (hπ_mf_t.const_mul _) (hua_t.const_mul _),
    integral_const_mul, integral_const_mul] at hint_t
  have hQs_eq : (∫ z in unitParabolicCyl s,
        |π z - ⨍ x in ball (0 : Vec3) s, π (x, z.2)| ^ (3 / 2 : ℝ)) =
      ∫ t in Ioo (-(s ^ 2)) 0,
        ∫ x in ball (0 : Vec3) s,
          |π (x, t) - ⨍ y in ball (0 : Vec3) s, π (y, t)| ^ (3 / 2 : ℝ) := by
    rw [hprod_cyl s, integral_prod_symm _ hπ_mf_s]
  have hπ_mono :
      (∫ t in Ioo (-(s ^ 2)) 0,
        ∫ x in ball (0 : Vec3) 1, |π (x, t) - ⨍ y in ball (0 : Vec3) 1, π (y, t)| ^ (3 / 2 : ℝ)) ≤
        ∫ z in unitParabolicCyl 1,
          |π z - ⨍ x in ball (0 : Vec3) 1, π (x, z.2)| ^ (3 / 2 : ℝ) := by
    rw [hprod_cyl 1, one_pow, integral_prod_symm _ hπ_mf_1]
    exact setIntegral_mono_set hπ_mf_1.integral_prod_right
      (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_ball
        fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsubI.eventuallySubset
  have hua_mono :
      (∫ t in Ioo (-(s ^ 2)) 0, ∫ x in ball (0 : Vec3) 1, ‖u (x, t) - a‖ ^ 3) ≤
        ∫ z in unitParabolicCyl 1, ‖u z - a‖ ^ 3 := by
    rw [hprod_cyl 1, one_pow, integral_prod_symm _ hua3_prod_1]
    exact setIntegral_mono_set hua3_prod_1.integral_prod_right
      (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_ball
        fun _ _ ↦ pow_nonneg (norm_nonneg _) 3) hsubI.eventuallySubset
  have hcomb : (∫ z in unitParabolicCyl s,
        |π z - ⨍ x in ball (0 : Vec3) s, π (x, z.2)| ^ (3 / 2 : ℝ)) ≤
      meanFreePressureConst₁ * s ^ (9 / 2 : ℝ) *
        (∫ z in unitParabolicCyl 1,
          |π z - ⨍ x in ball (0 : Vec3) 1, π (x, z.2)| ^ (3 / 2 : ℝ)) +
      meanFreePressureConst₂ * ∫ z in unitParabolicCyl 1, ‖u z - a‖ ^ 3 := by
    rw [hQs_eq]
    exact hint_t.trans (add_le_add
      (mul_le_mul_of_nonneg_left hπ_mono
        (mul_nonneg meanFreePressureConst₁_pos.le (Real.rpow_nonneg hs.le _)))
      (mul_le_mul_of_nonneg_left hua_mono meanFreePressureConst₂_pos.le))
  rw [meanFreePressureD_apply, meanFreePressureD_apply, scaledL3VelC_apply]
  simp only [← unitParabolicCyl_def, euclidBall_def, one_pow, inv_one, one_mul]
  refine (mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr (sq_nonneg s))).trans_eq ?_
  have hs_exp : (s ^ 2)⁻¹ * s ^ (9 / 2 : ℝ) = s ^ (5 / 2 : ℝ) := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_neg hs.le, ← Real.rpow_add hs]; norm_num
  rw [mul_add]
  congr 1
  · calc (s ^ 2)⁻¹ * (meanFreePressureConst₁ * s ^ (9 / 2 : ℝ) *
            ∫ z in unitParabolicCyl 1,
              |π z - ⨍ x in ball (0 : Vec3) 1, π (x, z.2)| ^ (3 / 2 : ℝ))
        = meanFreePressureConst₁ * ((s ^ 2)⁻¹ * s ^ (9 / 2 : ℝ)) *
            ∫ z in unitParabolicCyl 1,
              |π z - ⨍ x in ball (0 : Vec3) 1, π (x, z.2)| ^ (3 / 2 : ℝ) := by ring
      _ = _ := by rw [hs_exp]
  · field_simp [hs.ne']

/-- **Drift-invariant mean-free scaled pressure decay**: for any suitable weak solution $(u, \pi)$
on $\Omega \times (t_1, t_2)$ with $Q(z_0, \rho) \subseteq \Omega \times (t_1, t_2)$, any
$0 < r \le \rho / 2$, and any constant velocity drift $a \in \mathbb{R}^3$,
$$D_{\mathrm{mf}}(\pi; z_0, r) \le
  \mathrm{meanFreePressureConst}_1 \cdot (r / \rho)^{5/2} \, D_{\mathrm{mf}}(\pi; z_0, \rho) +
  \mathrm{meanFreePressureConst}_2 \cdot (\rho / r)^2 \, C(u - a; z_0, \rho).$$ -/
theorem meanFreePressure_decay {Ω : Set Vec3} {t₁ t₂ : ℝ}
    {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ} {z₀ : Spacetime3} {ρ r : ℝ}
    (hsw : IsSuitableWeakSolutionOn Ω t₁ t₂ u π)
    (hsub : parabolicCyl z₀ ρ ⊆ Ω ×ˢ Ioo t₁ t₂) (hr : 0 < r) (hrρ : r ≤ ρ / 2) (a : Vec3) :
    meanFreePressureD π z₀ r ≤
      meanFreePressureConst₁ * (r / ρ) ^ (5 / 2 : ℝ) * meanFreePressureD π z₀ ρ +
        meanFreePressureConst₂ * (ρ / r) ^ 2 * scaledL3VelC (fun z ↦ u z - a) z₀ ρ := by
  have hρ : 0 < ρ := by linarith
  have hs : 0 < r / ρ := div_pos hr hρ
  have hs_half : r / ρ ≤ 1 / 2 := (div_le_iff₀ hρ).mpr (by linarith)
  let u' := rescaleVel ρ (fun z ↦ u (translateSpacetime z₀ z))
  let π' := rescalePress ρ (fun z ↦ π (translateSpacetime z₀ z))
  have hsw' := suitable_unitBall_of_parabolicCyl_subset hsw hρ hsub
  have h0_sc : parabolicPointScale ρ (0, 0) = (0, 0) := by ext <;> simp [parabolicPointScale_def]
  have h0_tr : translateSpacetime z₀ (0, 0) = z₀ := by ext <;> simp [translateSpacetime_def]
  have hDr : meanFreePressureD π' (0, 0) (r / ρ) = meanFreePressureD π z₀ r := by
    rw [meanFreePressureD_rescalePress hρ, h0_sc, mul_div_cancel₀ r hρ.ne',
      meanFreePressureD_translate, h0_tr]
  have hDρ : meanFreePressureD π' (0, 0) 1 = meanFreePressureD π z₀ ρ := by
    rw [meanFreePressureD_rescalePress hρ, h0_sc, mul_one, meanFreePressureD_translate, h0_tr]
  have hCa : scaledL3VelC (fun z ↦ u' z - ρ • a) (0, 0) 1 =
      scaledL3VelC (fun z ↦ u z - a) z₀ ρ := by
    have hfun : (fun z ↦ u' z - ρ • a) =
        rescaleVel ρ (fun z ↦ u (translateSpacetime z₀ z) - a) := by
      funext z
      simp only [u', rescaleVel_apply, smul_sub]
    rw [hfun, scaledL3VelC_rescaleVel hρ, h0_sc, mul_one,
      scaledL3VelC_translate (fun z ↦ u z - a) z₀ (0, 0) ρ, h0_tr]
  have hdec := meanFreePressure_decay_unitBall hsw' hs hs_half (ρ • a)
  rw [hDr, hDρ, hCa, one_div_div] at hdec
  exact hdec

end IncompressibleNavierStokes
end
