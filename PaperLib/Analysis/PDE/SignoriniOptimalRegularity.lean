module

public import PaperLib.Analysis.PDE.AlmgrenWeissMonotonicity
public import Mathlib.Topology.MetricSpace.Holder

import PaperLib.Analysis.PDE.SignoriniEnergyGrowth
import PaperLib.Analysis.SemilinearEllipticSplitting.RadialDivergence
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Optimal `C^{1,1/2}` Regularity for the Signorini Thin-Obstacle Problem

This module proves the Athanasopoulos–Caffarelli optimal `C^{1,1/2}` regularity estimate for
localized Signorini thin-obstacle solutions (`a = 0`, zero obstacle) from the minimal Almgren
frequency lower bound `N(ρ, v(· + (x₀', 0)); 0) ≥ 3/2` at every thin free-boundary point, entirely
under standard Lean axioms (`{propext, Classical.choice, Quot.sound}`).

## Main results

* `PaperLib.Analysis.PDE.solvesLocalizedThinObstacle_translate_thinEmbed`: horizontal translation
  invariance of localized zero-obstacle Signorini solutions on Euclidean balls.
* `PaperLib.Analysis.PDE.signorini_c1_half_of_frequency_lower_bound`: given a localized Signorini
  solution `v` on `ball 0 R` (`N ≥ 1`, `0 < r < R`) whose Almgren frequency is at least `3/2` at
  every thin free-boundary point, there exists a `C¹` extension `vPos` on `ball 0 r` agreeing with
  `v` on `{x_{N+1} ≥ 0}` whose gradient is `(1/2)`-Hölder continuous on `closedBall 0 (r / 2)`.

## References

* I. Athanasopoulos, L. A. Caffarelli, *Optimal regularity of lower dimensional obstacle problems*,
  Zap. Nauchn. Sem. POMI **310** (2004), 10–26; J. Math. Sci. **132** (2006), 274–284
  (`10.1007/s10958-005-0496-1`).
* I. Athanasopoulos, L. A. Caffarelli, S. Salsa, *The structure of the free boundary for lower
  dimensional obstacle problems*, Amer. J. Math. **130** (2008), 485–498 (`10.1353/ajm.2008.0016`).
* A. Petrosyan, H. Shahgholian, N. Uraltseva, *Regularity of Free Boundaries in Obstacle-Type
  Problems*, AMS GSM **136**, 2012 (`10.1090/gsm/136`), Chapter 9 (Theorem 9.13).
-/

public section
noncomputable section
namespace PaperLib.Analysis.PDE

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped _root_.ContDiff ENNReal Gradient NNReal RealInnerProductSpace

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-! ### 1. Horizontal Translation of Localized Signorini Solutions -/
section HorizontalTranslation

private lemma isDistributionalLaSupersol_mono {N : ℕ} {a : ℝ} {U V : Set (𝔼[N + 1])}
    {u : 𝔼[N + 1] → ℝ} (hu : CaffarelliSilvestre.IsNeumannDistributionalLaSupersol a V u)
    (hUV : U ⊆ V) :
    CaffarelliSilvestre.IsNeumannDistributionalLaSupersol a U u := fun φ hφ hnn ↦
  hu φ ⟨hφ.1, hφ.2.1, hφ.2.2.1.trans hUV, hφ.2.2.2⟩ hnn

private lemma isDistributionalLaHarmonic_mono {N : ℕ} {a : ℝ} {U V : Set (𝔼[N + 1])}
    {u : 𝔼[N + 1] → ℝ} (hu : CaffarelliSilvestre.IsNeumannDistributionalLaHarmonic a V u)
    (hUV : U ⊆ V) :
    CaffarelliSilvestre.IsNeumannDistributionalLaHarmonic a U u := fun φ hφ ↦
  hu φ ⟨hφ.1, hφ.2.1, hφ.2.2.1.trans hUV, hφ.2.2.2⟩

/-- Horizontal translation invariance of localized zero-obstacle Signorini solutions on balls:
if `v` solves the `a = 0` thin-obstacle problem on `ball 0 R` and `x' ∈ ball 0 R`, then
`z ↦ v (z + thinEmbed x')` solves the same problem on `ball 0 (R - ‖x'‖)`. -/
theorem solvesLocalizedThinObstacle_translate_thinEmbed {N : ℕ} {R : ℝ} {v : 𝔼[N + 1] → ℝ}
    (hv : CaffarelliSilvestre.SolvesLocalizedThinObstacle 0 (ball 0 R) 0 v)
    {x' : 𝔼[N]} (hx' : x' ∈ ball (0 : 𝔼[N]) R) :
    CaffarelliSilvestre.SolvesLocalizedThinObstacle 0 (ball 0 (R - ‖x'‖)) 0
      (fun z ↦ v (z + CaffarelliSilvestre.thinEmbed x')) := by
  have hx'_lt : ‖x'‖ < R := by simpa using hx'
  have hR₁ : 0 < R - ‖x'‖ := sub_pos.mpr hx'_lt
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg x') hx'_lt
  set h : 𝔼[N + 1] := CaffarelliSilvestre.thinEmbed x'
  have hh_mem : h ∈ CaffarelliSilvestre.thinHyperplane N :=
    CaffarelliSilvestre.thinEmbed_mem_thinHyperplane x'
  have hh_norm : ‖h‖ = ‖x'‖ := CaffarelliSilvestre.norm_thinEmbed x'
  have hsub : ball (0 : 𝔼[N + 1]) (R - ‖x'‖) ⊆ (· + h) ⁻¹' ball (0 : 𝔼[N + 1]) R := fun z hz ↦ by
    rw [mem_preimage, mem_ball_zero_iff]
    rw [mem_ball_zero_iff] at hz
    calc ‖z + h‖ ≤ ‖z‖ + ‖h‖ := norm_add_le z h
      _ < (R - ‖x'‖) + ‖x'‖ := by linarith
      _ = R := by ring
  have hsub_cl : closure (ball (0 : 𝔼[N + 1]) (R - ‖x'‖)) ⊆
      (· + h) ⁻¹' closure (ball (0 : 𝔼[N + 1]) R) := fun z hz ↦ by
    rw [closure_ball (0 : 𝔼[N + 1]) hR₁.ne', mem_closedBall_zero_iff] at hz
    rw [mem_preimage, closure_ball (0 : 𝔼[N + 1]) hR.ne', mem_closedBall_zero_iff]
    calc ‖z + h‖ ≤ ‖z‖ + ‖h‖ := norm_add_le z h
      _ ≤ (R - ‖x'‖) + ‖x'‖ := by linarith
      _ = R := by ring
  refine ⟨⟨hv.1.1.comp (continuous_id.add continuous_const).continuousOn hsub_cl,
    fun z ⟨hzb, hzh⟩ ↦ ?_, fun z hzb ↦ ?_,
    isDistributionalLaSupersol_mono (hv.1.2.2.2.translate_horizontal hh_mem) hsub⟩, ?_⟩
  · have hzh' : z + h ∈ CaffarelliSilvestre.thinHyperplane N := by
      rw [CaffarelliSilvestre.mem_thinHyperplane_iff] at hzh ⊢
      rw [CaffarelliSilvestre.verticalCoord_add, hzh, CaffarelliSilvestre.verticalCoord_thinEmbed,
        add_zero]
    exact hv.1.2.1 (z + h) ⟨hsub hzb, hzh'⟩
  · have href : CaffarelliSilvestre.reflectVertical z + h =
        CaffarelliSilvestre.reflectVertical (z + h) := by
      rw [CaffarelliSilvestre.reflectVertical_add, CaffarelliSilvestre.reflectVertical_thinEmbed]
    dsimp only
    rw [href]
    exact hv.1.2.2.1 (z + h) (hsub hzb)
  · have hsub_off : ball (0 : 𝔼[N + 1]) (R - ‖x'‖) \
        CaffarelliSilvestre.thinCoincidenceSet 0 (fun z ↦ v (z + h)) ⊆
        (· + h) ⁻¹' (ball (0 : 𝔼[N + 1]) R \ CaffarelliSilvestre.thinCoincidenceSet 0 v) := by
      intro z ⟨hzb, hznc⟩
      refine ⟨hsub hzb, fun hc ↦ hznc ?_⟩
      rw [CaffarelliSilvestre.mem_thinCoincidenceSet_iff] at hc ⊢
      refine ⟨hc.1, ?_⟩
      have hv0 := hc.2
      dsimp only at hv0
      rw [CaffarelliSilvestre.verticalCoord_add, CaffarelliSilvestre.verticalCoord_thinEmbed,
        add_zero] at hv0
      exact hv0
    exact isDistributionalLaHarmonic_mono (hv.2.translate_horizontal hh_mem) hsub_off

end HorizontalTranslation

/-! ### 2. Uniform `3/2`-Growth, Local Harmonic Extensions, and Hestenes Reflection -/
section OptimalRegularity

/-- Elementary Cauchy–Schwarz inequality for set averages of `|w|` on a finite-measure set. -/
private lemma sq_setAverage_abs_le_setAverage_sq {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {s : Set E} {w : E → ℝ} (hw1 : IntegrableOn (fun x ↦ |w x|) s μ)
    (hw2 : IntegrableOn (fun x ↦ w x ^ 2) s μ) (hs_pos : 0 < μ.real s) :
    (⨍ x in s, |w x| ∂μ) ^ 2 ≤ ⨍ x in s, w x ^ 2 ∂μ := by
  set t : ℝ := ⨍ x in s, |w x| ∂μ
  have hfin : μ s ≠ ⊤ := by
    intro htop; simp [Measure.real_def, htop] at hs_pos
  have hint_const : IntegrableOn (fun _ : E ↦ t ^ 2) s μ :=
    integrableOn_const (hs := hfin)
  have hint_mid : IntegrableOn (fun x ↦ 2 * t * |w x|) s μ := hw1.const_mul (2 * t)
  have hint_sub : IntegrableOn (fun x ↦ w x ^ 2 - 2 * t * |w x|) s μ := hw2.sub hint_mid
  have hnn : 0 ≤ ∫ x in s, ((|w x| - t) ^ 2) ∂μ :=
    setIntegral_nonneg_of_ae (Eventually.of_forall fun x ↦ sq_nonneg _)
  have hexp : ∀ x, (|w x| - t) ^ 2 = w x ^ 2 - 2 * t * |w x| + t ^ 2 := fun x ↦ by
    rw [sub_sq, sq_abs]; ring
  simp_rw [hexp] at hnn
  rw [integral_add hint_sub hint_const, integral_sub hw2 hint_mid,
    integral_const_mul, setIntegral_const, smul_eq_mul] at hnn
  have havg : ∫ x in s, |w x| ∂μ = μ.real s * t := by
    dsimp only [t]
    rw [setAverage_eq, smul_eq_mul]
    field_simp [hs_pos.ne']
  rw [havg] at hnn
  rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hs_pos]
  nlinarith

/-- Uniform `3/2`-growth at the origin for a localized Signorini solution with frequency `≥ 3/2`. -/
private lemma abs_le_rpow_three_halves_of_frequency_ge {N : ℕ} {R₁ M : ℝ} (hR₁ : 0 < R₁)
    (_hM : 0 ≤ M) {w : 𝔼[N + 1] → ℝ}
    (hw : CaffarelliSilvestre.SolvesLocalizedThinObstacle 0 (ball 0 R₁) 0 w)
    (hw_bd : ∀ x ∈ ball (0 : 𝔼[N + 1]) R₁, |w x| ≤ M)
    (hfreq : ∀ ρ ∈ Ioo 0 R₁, (3 / 2 : ℝ) ≤ almgrenFrequency w 0 ρ)
    (hw0 : w 0 = 0) :
    ∀ z ∈ ball (0 : 𝔼[N + 1]) (R₁ / 4),
      |w z| ≤ Real.sqrt (M ^ 2 * ((volume : Measure (𝔼[N + 1])).toSphere univ).toReal /
          (R₁ / 2) ^ 3 * 2 ^ (2 * N + 5) /
          (((N : ℝ) + 4) * volume.real (ball (0 : 𝔼[N + 1]) 1))) *
        ‖z‖ ^ (3 / 2 : ℝ) := by
  set σ : ℝ := ((volume : Measure (𝔼[N + 1])).toSphere univ).toReal
  set ω₀ : ℝ := volume.real (ball (0 : 𝔼[N + 1]) 1)
  have hσ_nn : 0 ≤ σ := ENNReal.toReal_nonneg
  have hω_pos : 0 < ω₀ :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : 𝔼[N + 1]) zero_lt_one).ne'
      measure_ball_lt_top.ne
  have hρ₀_pos : 0 < R₁ / 2 := half_pos hR₁
  have hρ₀_mem : R₁ / 2 ∈ Ioo 0 R₁ := ⟨hρ₀_pos, half_lt_self hR₁⟩
  set C_H : ℝ := M ^ 2 * σ / (R₁ / 2) ^ 3
  have hCH_nn : 0 ≤ C_H := by positivity
  have hH_top : sphereHeightEnergy w 0 (R₁ / 2) / (R₁ / 2) ^ (N + 3) ≤ C_H := by
    rw [sphereHeightEnergy_def, setIntegral_sphere_zero_eq_toSphere (Nat.succ_pos N) hρ₀_pos,
      Nat.succ_sub_one]
    have hint_le : ∫ θ : sphere (0 : 𝔼[N + 1]) 1, w ((R₁ / 2) • θ.1) ^ 2 ∂volume.toSphere ≤
        M ^ 2 * σ := by
      have hw_cont : ContinuousOn w (ball 0 R₁) := hw.1.1.mono subset_closure
      have hray : Continuous (fun θ : sphere (0 : 𝔼[N + 1]) 1 ↦ (R₁ / 2) • θ.1) :=
        (continuous_const_smul (R₁ / 2)).comp continuous_subtype_val
      have hray_mem : ∀ θ : sphere (0 : 𝔼[N + 1]) 1, (R₁ / 2) • θ.1 ∈ ball (0 : 𝔼[N + 1]) R₁ :=
        fun θ ↦ by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ₀_pos.le,
            mem_sphere_zero_iff_norm.mp θ.2, mul_one]; exact hρ₀_mem.2
      have hint_w2 : Integrable (fun θ : sphere (0 : 𝔼[N + 1]) 1 ↦ w ((R₁ / 2) • θ.1) ^ 2)
          volume.toSphere :=
        ((hw_cont.pow 2).comp_continuous hray hray_mem).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc ∫ θ : sphere (0 : 𝔼[N + 1]) 1, w ((R₁ / 2) • θ.1) ^ 2 ∂volume.toSphere
          ≤ ∫ _ : sphere (0 : 𝔼[N + 1]) 1, M ^ 2 ∂volume.toSphere :=
            integral_mono hint_w2 (integrable_const _) fun θ ↦ by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hw_bd _ (hray_mem θ)) 2
        _ = M ^ 2 * σ := by
            rw [MeasureTheory.integral_const, smul_eq_mul, measureReal_def]; ring
    have hpow : (R₁ / 2) ^ (N + 3) = (R₁ / 2) ^ N * (R₁ / 2) ^ 3 := pow_add (R₁ / 2) N 3
    rw [hpow, mul_div_mul_left _ _ (pow_pos hρ₀_pos N).ne']
    exact div_le_div_of_nonneg_right hint_le (pow_pos hρ₀_pos 3).le
  have hmono := monotoneOn_sphereHeightEnergy_div_pow_of_frequency_ge hR₁ hw hfreq
  intro z hz
  rw [mem_ball_zero_iff] at hz
  by_cases hz0 : z = 0
  · subst hz0; simp [hw0]
  have hρ : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  set ρ : ℝ := ‖z‖
  have h2ρ_lt : 2 * ρ < R₁ / 2 := by linarith
  have h2ρ_R : 2 * ρ < R₁ := lt_trans h2ρ_lt (half_lt_self hR₁)
  have hH_le : ∀ s ∈ Ioo 0 (2 * ρ), sphereHeightEnergy w 0 s ≤ C_H * s ^ (N + 3) := fun s hs ↦ by
    have hs_mem : s ∈ Ioo 0 R₁ := ⟨hs.1, lt_trans hs.2 h2ρ_R⟩
    have hle := (hmono hs_mem hρ₀_mem (lt_trans hs.2 h2ρ_lt).le).trans hH_top
    exact (div_le_iff₀ (pow_pos hs.1 (N + 3))).mp hle
  have hw_cont : ContinuousOn w (ball 0 R₁) := hw.1.1.mono subset_closure
  have hw2_int_2ρ : IntegrableOn (fun x ↦ w x ^ 2) (ball (0 : 𝔼[N + 1]) (2 * ρ)) volume :=
    ((hw_cont.pow 2).mono (closedBall_subset_ball h2ρ_R)).integrableOn_compact
      (isCompact_closedBall 0 (2 * ρ)) |>.mono_set ball_subset_closedBall
  have hL2_ball : ∫ x in ball (0 : 𝔼[N + 1]) (2 * ρ), w x ^ 2 ≤
      C_H * (2 * ρ) ^ (N + 4) / ((N : ℝ) + 4) := by
    have hpol := TauCeti.setIntegral_ball_eq_polar (Nat.succ_pos N) hw2_int_2ρ
    rw [Nat.succ_sub_one] at hpol
    rw [hpol]
    have hcongr : EqOn (fun t : ℝ ↦ t ^ N *
          ∫ θ : sphere (0 : 𝔼[N + 1]) 1, w (t • θ.1) ^ 2 ∂volume.toSphere)
        (fun t : ℝ ↦ sphereHeightEnergy w 0 t) (Ioo 0 (2 * ρ)) := fun t ht ↦ by
      dsimp only
      rw [sphereHeightEnergy_def, setIntegral_sphere_zero_eq_toSphere (Nat.succ_pos N) ht.1,
        Nat.succ_sub_one]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
    have hpol_int : IntegrableOn (fun t : ℝ ↦ sphereHeightEnergy w 0 t) (Ioo 0 (2 * ρ)) volume := by
      have hi := TauCeti.integrableOn_polar_Ioo (Nat.succ_pos N) hw2_int_2ρ
      rw [Nat.succ_sub_one] at hi
      exact hi.congr_fun hcongr measurableSet_Ioo
    have hpow_int : IntegrableOn (fun t : ℝ ↦ C_H * t ^ (N + 3)) (Ioo 0 (2 * ρ)) volume :=
      ((continuous_const.mul (continuous_pow (N + 3))).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    calc ∫ t in Ioo 0 (2 * ρ), sphereHeightEnergy w 0 t
        ≤ ∫ t in Ioo 0 (2 * ρ), C_H * t ^ (N + 3) :=
          setIntegral_mono_on hpol_int hpow_int measurableSet_Ioo hH_le
      _ = ∫ t in (0 : ℝ)..(2 * ρ), C_H * t ^ (N + 3) := by
          rw [intervalIntegral.integral_of_le (by linarith),
            MeasureTheory.integral_Ioc_eq_integral_Ioo]
      _ = C_H * (2 * ρ) ^ (N + 4) / ((N : ℝ) + 4) := by
          rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero]
          push_cast; ring
  have hcb_sub : closedBall z (ρ / 2) ⊆ ball (0 : 𝔼[N + 1]) (2 * ρ) := fun y hy ↦ by
    rw [mem_ball_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hy
    calc ‖y‖ = ‖(y - z) + z‖ := by abel_nf
      _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ ρ / 2 + ρ := by linarith
      _ < 2 * ρ := by linarith
  have hcb_sub_R : closedBall z (ρ / 2) ⊆ ball (0 : 𝔼[N + 1]) R₁ :=
    hcb_sub.trans (ball_subset_ball h2ρ_R.le)
  have havg := abs_le_setAverage_ball_of_solvesLocalizedThinObstacle hw (half_pos hρ) hcb_sub_R
  have hw1_int_z : IntegrableOn (fun x ↦ |w x|) (ball z (ρ / 2)) volume :=
    (hw_cont.abs.mono hcb_sub_R).integrableOn_compact (isCompact_closedBall z (ρ / 2))
      |>.mono_set ball_subset_closedBall
  have hw2_int_z : IntegrableOn (fun x ↦ w x ^ 2) (ball z (ρ / 2)) volume :=
    hw2_int_2ρ.mono_set (ball_subset_closedBall.trans hcb_sub)
  have hvol_z : volume.real (ball z (ρ / 2)) = (ρ / 2) ^ (N + 1) * ω₀ := by
    rw [Measure.real_def, Measure.addHaar_ball volume z (half_pos hρ).le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      finrank_euclideanSpace_fin]
    rfl
  have hvol_pos : 0 < volume.real (ball z (ρ / 2)) :=
    ENNReal.toReal_pos (measure_ball_pos volume z (half_pos hρ)).ne' measure_ball_lt_top.ne
  have hsq : w z ^ 2 ≤ (C_H * 2 ^ (2 * N + 5) / (((N : ℝ) + 4) * ω₀)) * ρ ^ 3 := by
    have h1 : w z ^ 2 ≤ (⨍ x in ball z (ρ / 2), |w x|) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) havg 2
    have h2 : (⨍ x in ball z (ρ / 2), |w x|) ^ 2 ≤ ⨍ x in ball z (ρ / 2), w x ^ 2 :=
      sq_setAverage_abs_le_setAverage_sq hw1_int_z hw2_int_z hvol_pos
    have h3 : ∫ x in ball z (ρ / 2), w x ^ 2 ≤ ∫ x in ball (0 : 𝔼[N + 1]) (2 * ρ), w x ^ 2 :=
      setIntegral_mono_set hw2_int_2ρ (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (ball_subset_closedBall.trans hcb_sub))
    calc w z ^ 2 ≤ ⨍ x in ball z (ρ / 2), w x ^ 2 := h1.trans h2
      _ = (∫ x in ball z (ρ / 2), w x ^ 2) / volume.real (ball z (ρ / 2)) := by
          rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div]
      _ ≤ (C_H * (2 * ρ) ^ (N + 4) / ((N : ℝ) + 4)) / ((ρ / 2) ^ (N + 1) * ω₀) := by
          rw [hvol_z]
          exact div_le_div_of_nonneg_right (h3.trans hL2_ball) (by positivity)
      _ = (C_H * 2 ^ (2 * N + 5) / (((N : ℝ) + 4) * ω₀)) * ρ ^ 3 := by
          have hpow1 : (2 * ρ) ^ (N + 4) = 2 ^ (N + 4) * ρ ^ (N + 4) := mul_pow 2 ρ (N + 4)
          have hpow2 : (ρ / 2) ^ (N + 1) = ρ ^ (N + 1) / 2 ^ (N + 1) := div_pow ρ 2 (N + 1)
          have hpow3 : ρ ^ (N + 4) = ρ ^ (N + 1) * ρ ^ 3 := by rw [← pow_add]
          have hpow4 : (2 : ℝ) ^ (2 * N + 5) = 2 ^ (N + 4) * 2 ^ (N + 1) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow1, hpow2, hpow3, hpow4]
          have hN4 : (N : ℝ) + 4 ≠ 0 := by positivity
          field_simp [hN4, hω_pos.ne', (pow_pos hρ (N + 1)).ne']
  have h32 : Real.sqrt (ρ ^ 3) = ρ ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]; norm_num
  have hconst_nn : 0 ≤ C_H * 2 ^ (2 * N + 5) / (((N : ℝ) + 4) * ω₀) := by positivity
  calc |w z| = Real.sqrt (w z ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((C_H * 2 ^ (2 * N + 5) / (((N : ℝ) + 4) * ω₀)) * ρ ^ 3) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (C_H * 2 ^ (2 * N + 5) / (((N : ℝ) + 4) * ω₀)) * ρ ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_mul hconst_nn, h32]

/-- If `x` lies in the upper half-space (`0 ≤ verticalCoord x`), vertical reflection cannot
increase the distance to `x`. -/
private lemma dist_reflectVertical_le_of_verticalCoord_nonneg {N : ℕ} {x z : 𝔼[N + 1]}
    (hx : 0 ≤ CaffarelliSilvestre.verticalCoord x) (hz : CaffarelliSilvestre.verticalCoord z ≤ 0) :
    dist (CaffarelliSilvestre.reflectVertical z) x ≤ dist z x := by
  have hsq : ‖CaffarelliSilvestre.reflectVertical z - x‖ ^ 2 ≤ ‖z - x‖ ^ 2 := by
    have hdiff : ‖z - x‖ ^ 2 - ‖CaffarelliSilvestre.reflectVertical z - x‖ ^ 2 =
        -4 * CaffarelliSilvestre.verticalCoord z * CaffarelliSilvestre.verticalCoord x := by
      simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hcast : ∀ i : Fin N,
          ((CaffarelliSilvestre.reflectVertical z - x).ofLp i.castSucc) ^ 2 =
            ((z - x).ofLp i.castSucc) ^ 2 := fun i ↦ by
        simp [CaffarelliSilvestre.reflectVertical_def, CaffarelliSilvestre.splitVec_castSucc,
          CaffarelliSilvestre.horizontalProj_def]
      simp_rw [hcast]
      have hlast1 : (z - x).ofLp (Fin.last N) =
          CaffarelliSilvestre.verticalCoord z - CaffarelliSilvestre.verticalCoord x := rfl
      have hlast2 : (CaffarelliSilvestre.reflectVertical z - x).ofLp (Fin.last N) =
          -CaffarelliSilvestre.verticalCoord z - CaffarelliSilvestre.verticalCoord x := by
        change (CaffarelliSilvestre.reflectVertical z).ofLp (Fin.last N) - x.ofLp (Fin.last N) = _
        rw [← CaffarelliSilvestre.verticalCoord_def,
          CaffarelliSilvestre.verticalCoord_reflectVertical,
          ← CaffarelliSilvestre.verticalCoord_def]
      rw [hlast1, hlast2]; ring
    nlinarith
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [norm_nonneg (CaffarelliSilvestre.reflectVertical z - x), norm_nonneg (z - x)]

/-- Uniqueness of the upper-half-space gradient: if two `C¹` functions on an open set containing
`z` (`0 ≤ verticalCoord z`) agree on the upper half-space inside that open set, then they have the
same gradient at `z`. -/
private lemma gradient_eq_of_eqOn_upperHalfSpace {N : ℕ} {U : Set (𝔼[N + 1])} (hU : IsOpen U)
    {w₁ w₂ : 𝔼[N + 1] → ℝ} (hw₁ : ContDiffOn ℝ 1 w₁ U) (hw₂ : ContDiffOn ℝ 1 w₂ U)
    {z : 𝔼[N + 1]} (hzU : z ∈ U) (hz : 0 ≤ CaffarelliSilvestre.verticalCoord z)
    (heq : ∀ y ∈ U, 0 ≤ CaffarelliSilvestre.verticalCoord y → w₁ y = w₂ y) :
    ∇ w₁ z = ∇ w₂ z := by
  have hfd_eq : fderiv ℝ w₁ z = fderiv ℝ w₂ z := by
    let eN : 𝔼[N + 1] := EuclideanSpace.single (Fin.last N) (1 : ℝ)
    have htend_pt : Tendsto (fun t : ℝ ↦ z + t • eN) (𝓝[>] 0) (𝓝 z) := by
      have h0 : Tendsto (fun t : ℝ ↦ z + t • eN) (𝓝 0) (𝓝 (z + (0 : ℝ) • eN)) :=
        tendsto_const_nhds.add (tendsto_id.smul_const eN)
      simpa using h0.mono_left nhdsWithin_le_nhds
    have hcont1 : ContinuousAt (fderiv ℝ w₁) z :=
      (hw₁.contDiffAt (hU.mem_nhds hzU)).continuousAt_fderiv one_ne_zero
    have hcont2 : ContinuousAt (fderiv ℝ w₂) z :=
      (hw₂.contDiffAt (hU.mem_nhds hzU)).continuousAt_fderiv one_ne_zero
    have hev : (fun t : ℝ ↦ fderiv ℝ w₁ (z + t • eN)) =ᶠ[𝓝[>] 0]
        fun t : ℝ ↦ fderiv ℝ w₂ (z + t • eN) := by
      filter_upwards [htend_pt.eventually (hU.mem_nhds hzU), self_mem_nhdsWithin] with t htU htpos
      have ht0 : 0 < t := htpos
      have hpos : 0 < CaffarelliSilvestre.verticalCoord (z + t • eN) := by
        rw [CaffarelliSilvestre.verticalCoord_add, CaffarelliSilvestre.verticalCoord_smul]
        have heN : CaffarelliSilvestre.verticalCoord eN = 1 := by
          simp [eN, CaffarelliSilvestre.verticalCoord_def]
        rw [heN]; linarith
      have hopen : IsOpen (U ∩ {y : 𝔼[N + 1] | 0 < CaffarelliSilvestre.verticalCoord y}) :=
        hU.inter (isOpen_lt continuous_const CaffarelliSilvestre.continuous_verticalCoord)
      have hev_y : w₁ =ᶠ[𝓝 (z + t • eN)] w₂ := by
        filter_upwards [hopen.mem_nhds ⟨htU, hpos⟩] with y ⟨hyU, hypos⟩
        exact heq y hyU hypos.le
      exact hev_y.fderiv_eq
    exact tendsto_nhds_unique (hcont1.tendsto.comp htend_pt)
      ((hcont2.tendsto.comp htend_pt).congr' hev.symm)
  simp only [gradient, hfd_eq]

/-- Vertical orthogonal projection `P(x', y) = (0, y)` on `𝔼[N + 1]`. -/
private def vertProjCLM (N : ℕ) : 𝔼[N + 1] →L[ℝ] 𝔼[N + 1] :=
  (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last N)).smulRight
    (EuclideanSpace.single (Fin.last N) (1 : ℝ))

/-- First Hestenes reflection map `T₁(x', y) = (x', -y / 2)` on `𝔼[N + 1]`. -/
private def hestenesT1 (N : ℕ) : 𝔼[N + 1] →L[ℝ] 𝔼[N + 1] :=
  ContinuousLinearMap.id ℝ 𝔼[N + 1] - (3 / 2 : ℝ) • vertProjCLM N

/-- Second Hestenes reflection map `T₂(x', y) = (x', -y)` on `𝔼[N + 1]`. -/
private def hestenesT2 (N : ℕ) : 𝔼[N + 1] →L[ℝ] 𝔼[N + 1] :=
  ContinuousLinearMap.id ℝ 𝔼[N + 1] - (2 : ℝ) • vertProjCLM N

private lemma vertProjCLM_apply_castSucc (N : ℕ) (x : 𝔼[N + 1]) (i : Fin N) :
    (vertProjCLM N x).ofLp i.castSucc = 0 := by
  simp [vertProjCLM, Fin.castSucc_ne_last]

private lemma vertProjCLM_verticalCoord (N : ℕ) (x : 𝔼[N + 1]) :
    CaffarelliSilvestre.verticalCoord (vertProjCLM N x) = CaffarelliSilvestre.verticalCoord x := by
  simp [vertProjCLM, CaffarelliSilvestre.verticalCoord_def]

private lemma hestenesT1_verticalCoord (N : ℕ) (x : 𝔼[N + 1]) :
    CaffarelliSilvestre.verticalCoord (hestenesT1 N x) =
      -(1 / 2 : ℝ) * CaffarelliSilvestre.verticalCoord x := by
  simp only [hestenesT1, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    CaffarelliSilvestre.verticalCoord_sub, CaffarelliSilvestre.verticalCoord_smul,
    vertProjCLM_verticalCoord]
  ring

private lemma hestenesT2_verticalCoord (N : ℕ) (x : 𝔼[N + 1]) :
    CaffarelliSilvestre.verticalCoord (hestenesT2 N x) = -CaffarelliSilvestre.verticalCoord x := by
  simp only [hestenesT2, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    CaffarelliSilvestre.verticalCoord_sub, CaffarelliSilvestre.verticalCoord_smul,
    vertProjCLM_verticalCoord]
  ring

private lemma four_hestenesT1_sub_three_hestenesT2 (N : ℕ) :
    (4 : ℝ) • hestenesT1 N - (3 : ℝ) • hestenesT2 N = ContinuousLinearMap.id ℝ 𝔼[N + 1] := by
  ext x i
  simp only [hestenesT1, hestenesT2, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma hestenesT1_eq_self_of_verticalCoord_zero {N : ℕ} {x : 𝔼[N + 1]}
    (hx : CaffarelliSilvestre.verticalCoord x = 0) : hestenesT1 N x = x := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · change CaffarelliSilvestre.verticalCoord (hestenesT1 N x) =
      CaffarelliSilvestre.verticalCoord x
    rw [hestenesT1_verticalCoord, hx]; ring
  · simp [hestenesT1, vertProjCLM_apply_castSucc]

private lemma hestenesT2_eq_self_of_verticalCoord_zero {N : ℕ} {x : 𝔼[N + 1]}
    (hx : CaffarelliSilvestre.verticalCoord x = 0) : hestenesT2 N x = x := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · change CaffarelliSilvestre.verticalCoord (hestenesT2 N x) =
      CaffarelliSilvestre.verticalCoord x
    rw [hestenesT2_verticalCoord, hx]; ring
  · simp [hestenesT2, vertProjCLM_apply_castSucc]

private lemma norm_hestenesT1_le (N : ℕ) (x : 𝔼[N + 1]) : ‖hestenesT1 N x‖ ≤ ‖x‖ := by
  have hsq : ‖hestenesT1 N x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_castSucc]
    have hcast : ∀ i : Fin N, ((hestenesT1 N x).ofLp i.castSucc) ^ 2 = (x.ofLp i.castSucc) ^ 2 :=
      fun i ↦ by simp [hestenesT1, vertProjCLM_apply_castSucc]
    simp_rw [hcast]
    have hlast : (hestenesT1 N x).ofLp (Fin.last N) = -(1 / 2 : ℝ) * x.ofLp (Fin.last N) :=
      hestenesT1_verticalCoord N x
    rw [hlast]; nlinarith [sq_nonneg (x.ofLp (Fin.last N))]
  nlinarith [norm_nonneg (hestenesT1 N x), norm_nonneg x]

private lemma norm_hestenesT2_le (N : ℕ) (x : 𝔼[N + 1]) : ‖hestenesT2 N x‖ ≤ ‖x‖ := by
  have hsq : ‖hestenesT2 N x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_castSucc]
    have hcast : ∀ i : Fin N, ((hestenesT2 N x).ofLp i.castSucc) ^ 2 = (x.ofLp i.castSucc) ^ 2 :=
      fun i ↦ by simp [hestenesT2, vertProjCLM_apply_castSucc]
    simp_rw [hcast]
    have hlast : (hestenesT2 N x).ofLp (Fin.last N) = -x.ofLp (Fin.last N) :=
      hestenesT2_verticalCoord N x
    rw [hlast]; ring
  nlinarith [norm_nonneg (hestenesT2 N x), norm_nonneg x]

private lemma inner_vertProjCLM (N : ℕ) (u v : 𝔼[N + 1]) :
    ⟪vertProjCLM N u, v⟫_ℝ = ⟪u, vertProjCLM N v⟫_ℝ := by
  simp only [vertProjCLM, ContinuousLinearMap.smulRight_apply, real_inner_smul_left,
    real_inner_smul_right, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    conj_trivial, one_mul]
  exact mul_comm (u.ofLp (Fin.last N)) (v.ofLp (Fin.last N))

private lemma inner_hestenesT1 (N : ℕ) (u v : 𝔼[N + 1]) :
    ⟪hestenesT1 N u, v⟫_ℝ = ⟪u, hestenesT1 N v⟫_ℝ := by
  simp only [hestenesT1, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, inner_vertProjCLM]

private lemma inner_hestenesT2 (N : ℕ) (u v : 𝔼[N + 1]) :
    ⟪hestenesT2 N u, v⟫_ℝ = ⟪u, hestenesT2 N v⟫_ℝ := by
  simp only [hestenesT2, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, inner_vertProjCLM]

/-- Interior gradient and gradient-difference bounds for a harmonic function on `ball x ρ` with
`‖w‖ ≤ C_tot * ρ ^ (3 / 2)`. -/
private lemma harmonicOnNhd_gradient_bounds {N : ℕ} {x : 𝔼[N + 1]} {ρ C_tot : ℝ}
    (hρ : 0 < ρ) (hC : 0 ≤ C_tot) {w : 𝔼[N + 1] → ℝ} (hw : HarmonicOnNhd w (ball x ρ))
    (hbd : ∀ z ∈ ball x ρ, |w z| ≤ C_tot * ρ ^ (3 / 2 : ℝ)) :
    let A : ℝ := 2 ^ (N + 1) * ((N : ℝ) + 1)
    ‖∇ w x‖ ≤ (2 * A * C_tot) * ρ ^ (1 / 2 : ℝ) ∧
      ∀ z ∈ ball x (ρ / 2), ‖∇ w x - ∇ w z‖ ≤ (64 * A ^ 2 * C_tot) * dist x z ^ (1 / 2 : ℝ) := by
  intro A
  have hfin : (Module.finrank ℝ (𝔼[N + 1]) : ℝ) = (N : ℝ) + 1 := by
    rw [finrank_euclideanSpace_fin]; push_cast; rfl
  have hfin_nat : Module.finrank ℝ (𝔼[N + 1]) = N + 1 := finrank_euclideanSpace_fin
  have hnorm_w : ∀ y ∈ ball x ρ, ‖w y‖ ≤ C_tot * ρ ^ (3 / 2 : ℝ) := fun y hy ↦ by
    simpa [Real.norm_eq_abs] using hbd y hy
  have hrpow_div : ρ ^ (3 / 2 : ℝ) / ρ = ρ ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.rpow_add hρ, Real.rpow_one,
      mul_div_cancel_right₀ _ hρ.ne']
  have hA_eq : (2 : ℝ) ^ Module.finrank ℝ (𝔼[N + 1]) * Module.finrank ℝ (𝔼[N + 1]) = A := by
    rw [hfin_nat]; push_cast; rfl
  have hgrad_norm : ∀ y, ‖∇ w y‖ = ‖fderiv ℝ w y‖ := fun y ↦ by
    simp only [gradient, LinearIsometryEquiv.norm_map]
  refine ⟨?_, ?_⟩
  · have h2 : HarmonicOnNhd w (ball x (2 * (ρ / 2))) := by
      rwa [show 2 * (ρ / 2) = ρ by ring]
    have hbd2 : ∀ y ∈ ball x (2 * (ρ / 2)), ‖w y‖ ≤ C_tot * ρ ^ (3 / 2 : ℝ) := by
      rwa [show 2 * (ρ / 2) = ρ by ring]
    have hf := h2.norm_fderiv_le_of_norm_le hbd2 (half_pos hρ)
    rw [hA_eq] at hf
    rw [hgrad_norm]
    calc ‖fderiv ℝ w x‖ ≤ A / (ρ / 2) * (C_tot * ρ ^ (3 / 2 : ℝ)) := hf
      _ = 2 * A * C_tot * (ρ ^ (3 / 2 : ℝ) / ρ) := by field_simp [hρ.ne']
      _ = (2 * A * C_tot) * ρ ^ (1 / 2 : ℝ) := by rw [hrpow_div]
  · intro z hz
    have hgrad_bd : ∀ y ∈ ball x (3 * ρ / 4), ‖∇ w y‖ ≤ (8 * A * C_tot) * ρ ^ (1 / 2 : ℝ) :=
      fun y hy ↦ by
        have hy' : y ∈ ball x (ρ - 2 * (ρ / 8)) := by
          rwa [show ρ - 2 * (ρ / 8) = 3 * ρ / 4 by ring]
        have hf := hw.norm_fderiv_le_of_norm_le_of_mem_ball hnorm_w (by positivity : 0 < ρ / 8) hy'
        rw [hA_eq] at hf
        rw [hgrad_norm]
        calc ‖fderiv ℝ w y‖ ≤ A / (ρ / 8) * (C_tot * ρ ^ (3 / 2 : ℝ)) := hf
          _ = 8 * A * C_tot * (ρ ^ (3 / 2 : ℝ) / ρ) := by field_simp [hρ.ne']
          _ = (8 * A * C_tot) * ρ ^ (1 / 2 : ℝ) := by rw [hrpow_div]
    have hsub_x : closedBall x (ρ / 8) ⊆ ball x (3 * ρ / 4) :=
      closedBall_subset_ball (by linarith)
    have hsub_z : closedBall z (ρ / 8) ⊆ ball x (3 * ρ / 4) := fun y hy ↦ by
      rw [mem_ball] at hz ⊢
      rw [mem_closedBall] at hy
      linarith [dist_triangle y z x, dist_comm z x]
    have hsub_ball : ball x (3 * ρ / 4) ⊆ ball x ρ := ball_subset_ball (by linarith)
    have hdiff := (hw.gradient.mono (hsub_x.trans hsub_ball)).norm_sub_le_of_norm_le
      (hw.gradient.mono (hsub_z.trans hsub_ball))
      (fun y hy ↦ hy.elim (fun h ↦ hgrad_bd y (hsub_x (ball_subset_closedBall h)))
        (fun h ↦ hgrad_bd y (hsub_z (ball_subset_closedBall h))))
      (by positivity : 0 < ρ / 8)
    rw [hA_eq] at hdiff
    have hdist_lt : dist x z < ρ := lt_trans (by rwa [mem_ball, dist_comm] at hz) (half_lt_self hρ)
    have hrpow_le : ρ ^ (1 / 2 : ℝ) * dist x z / ρ ≤ dist x z ^ (1 / 2 : ℝ) := by
      rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := z)) with h0 | hpos
      · rw [← h0]; simp
      · have h1 : dist x z = dist x z ^ (1 / 2 : ℝ) * dist x z ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hpos]; norm_num
        have h2 : dist x z ^ (1 / 2 : ℝ) ≤ ρ ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hpos.le hdist_lt.le (by norm_num)
        have h3 : ρ = ρ ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hρ]; norm_num
        rw [div_le_iff₀ hρ]
        calc ρ ^ (1 / 2 : ℝ) * dist x z
            = ρ ^ (1 / 2 : ℝ) * (dist x z ^ (1 / 2 : ℝ) * dist x z ^ (1 / 2 : ℝ)) := by rw [← h1]
          _ ≤ ρ ^ (1 / 2 : ℝ) * (ρ ^ (1 / 2 : ℝ) * dist x z ^ (1 / 2 : ℝ)) := by
              gcongr
          _ = dist x z ^ (1 / 2 : ℝ) * ρ := by rw [← mul_assoc, ← h3, mul_comm]
    have hA_nn : 0 ≤ A := by positivity
    calc ‖∇ w x - ∇ w z‖
        ≤ A * (8 * A * C_tot * ρ ^ (1 / 2 : ℝ)) * dist x z / (ρ / 8) := hdiff
      _ = (64 * A ^ 2 * C_tot) * (ρ ^ (1 / 2 : ℝ) * dist x z / ρ) := by
          field_simp [hρ.ne']; ring
      _ ≤ (64 * A ^ 2 * C_tot) * dist x z ^ (1 / 2 : ℝ) := by gcongr

/-- Hestenes `C¹` reflection across `{x_{N+1} = 0}`: given a function `v` on `ball 0 r` with
`(3/2)`-growth at a thin set `K`, local harmonic upper-half extensions off `K`, and a `(1/2)`-Hölder
upper-half gradient field `gPos`, the Hestenes extension `vPos` is `C¹` on `ball 0 r` with
`(1/2)`-Hölder gradient on `closedBall 0 (r / 2)`. -/
private lemma hestenes_c1_holder_of_upperHalf_gradient {N : ℕ} {r R₁ C₀ K_half : ℝ}
    (hr : 0 < r) (hR₁ : 0 < R₁) (hC₀_nn : 0 ≤ C₀) (hK_half_nn : 0 ≤ K_half)
    {v : 𝔼[N + 1] → ℝ} {K : Set (𝔼[N + 1])} {d : 𝔼[N + 1] → ℝ} {gPos : 𝔼[N + 1] → 𝔼[N + 1]}
    (hK_thin : ∀ x₀ ∈ K, CaffarelliSilvestre.verticalCoord x₀ = 0)
    (hK_vzero : ∀ x₀ ∈ K, v x₀ = 0)
    (hgrowth_K : ∀ x₀ ∈ K, ∀ z : 𝔼[N + 1], ‖z - x₀‖ < R₁ / 4 →
      |v z| ≤ C₀ * ‖z - x₀‖ ^ (3 / 2 : ℝ))
    (hd_pos : ∀ {x}, x ∉ K → 0 < d x)
    (hexists_harm : ∀ {x : 𝔼[N + 1]}, x ∈ ball 0 r → 0 ≤ CaffarelliSilvestre.verticalCoord x →
      x ∉ K → ∃ w : 𝔼[N + 1] → ℝ, HarmonicOnNhd w (ball x (d x)) ∧
        (∀ z ∈ ball x (d x), 0 ≤ CaffarelliSilvestre.verticalCoord z → w z = v z) ∧
        gPos x = ∇ w x)
    (hgPos_zero_of_mem_K : ∀ {x}, x ∈ K → gPos x = 0)
    (hgPos_holder : ∀ x ∈ ball (0 : 𝔼[N + 1]) r, 0 ≤ CaffarelliSilvestre.verticalCoord x →
      ∀ z ∈ ball (0 : 𝔼[N + 1]) r, 0 ≤ CaffarelliSilvestre.verticalCoord z →
      ‖gPos x - gPos z‖ ≤ K_half * dist x z ^ (1 / 2 : ℝ)) :
    ∃ (vPos : 𝔼[N + 1] → ℝ) (C : ℝ≥0), ContDiffOn ℝ 1 vPos (ball 0 r) ∧
      (∀ x ∈ ball 0 r, 0 ≤ CaffarelliSilvestre.verticalCoord x → vPos x = v x) ∧
      HolderOnWith C (1 / 2 : ℝ≥0) (∇ vPos) (closedBall 0 (r / 2)) := by
  let T₁ := hestenesT1 N
  let T₂ := hestenesT2 N
  let vPos : 𝔼[N + 1] → ℝ := fun x ↦
    if 0 ≤ CaffarelliSilvestre.verticalCoord x then v x else 4 * v (T₁ x) - 3 * v (T₂ x)
  let g : 𝔼[N + 1] → 𝔼[N + 1] := fun x ↦
    if 0 ≤ CaffarelliSilvestre.verticalCoord x then gPos x
    else (4 : ℝ) • T₁ (gPos (T₁ x)) - (3 : ℝ) • T₂ (gPos (T₂ x))
  have hT₁_ball : ∀ {x}, x ∈ ball (0 : 𝔼[N + 1]) r → T₁ x ∈ ball 0 r := fun {x} hx ↦ by
    rw [mem_ball_zero_iff] at hx ⊢
    exact (norm_hestenesT1_le N x).trans_lt hx
  have hT₂_ball : ∀ {x}, x ∈ ball (0 : 𝔼[N + 1]) r → T₂ x ∈ ball 0 r := fun {x} hx ↦ by
    rw [mem_ball_zero_iff] at hx ⊢
    exact (norm_hestenesT2_le N x).trans_lt hx
  have hg_neg_eq : ∀ {x}, CaffarelliSilvestre.verticalCoord x ≤ 0 →
      g x = (4 : ℝ) • T₁ (gPos (T₁ x)) - (3 : ℝ) • T₂ (gPos (T₂ x)) := fun {x} hx_le ↦ by
    rcases hx_le.eq_or_lt with h0 | hlt
    · simp only [g, h0, le_refl, ↓reduceIte]
      rw [show T₁ x = x from hestenesT1_eq_self_of_verticalCoord_zero h0,
        show T₂ x = x from hestenesT2_eq_self_of_verticalCoord_zero h0]
      have hid := ContinuousLinearMap.ext_iff.mp (four_hestenesT1_sub_three_hestenesT2 N) (gPos x)
      simpa [T₁, T₂] using hid.symm
    · simp only [g, hlt.not_ge, ↓reduceIte]
  have hg_holder_lower : ∀ x ∈ ball (0 : 𝔼[N + 1]) r, CaffarelliSilvestre.verticalCoord x ≤ 0 →
      ∀ z ∈ ball (0 : 𝔼[N + 1]) r, CaffarelliSilvestre.verticalCoord z ≤ 0 →
      ‖g x - g z‖ ≤ (7 * K_half) * dist x z ^ (1 / 2 : ℝ) := by
    intro x hx hx_le z hz hz_le
    rw [hg_neg_eq hx_le, hg_neg_eq hz_le]
    have hT₁_nn : ∀ {y}, CaffarelliSilvestre.verticalCoord y ≤ 0 →
        0 ≤ CaffarelliSilvestre.verticalCoord (T₁ y) := fun {y} hy ↦ by
      rw [show CaffarelliSilvestre.verticalCoord (T₁ y) =
        -(1 / 2 : ℝ) * CaffarelliSilvestre.verticalCoord y from hestenesT1_verticalCoord N y]
      linarith
    have hT₂_nn : ∀ {y}, CaffarelliSilvestre.verticalCoord y ≤ 0 →
        0 ≤ CaffarelliSilvestre.verticalCoord (T₂ y) := fun {y} hy ↦ by
      rw [show CaffarelliSilvestre.verticalCoord (T₂ y) =
        -CaffarelliSilvestre.verticalCoord y from hestenesT2_verticalCoord N y]
      linarith
    have hdist1 : dist (T₁ x) (T₁ z) ≤ dist x z := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact norm_hestenesT1_le N (x - z)
    have hdist2 : dist (T₂ x) (T₂ z) ≤ dist x z := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact norm_hestenesT2_le N (x - z)
    have hrew : ((4 : ℝ) • T₁ (gPos (T₁ x)) - (3 : ℝ) • T₂ (gPos (T₂ x))) -
        ((4 : ℝ) • T₁ (gPos (T₁ z)) - (3 : ℝ) • T₂ (gPos (T₂ z))) =
        (4 : ℝ) • T₁ (gPos (T₁ x) - gPos (T₁ z)) - (3 : ℝ) • T₂ (gPos (T₂ x) - gPos (T₂ z)) := by
      rw [map_sub, map_sub, smul_sub, smul_sub]; abel
    rw [hrew]
    calc ‖(4 : ℝ) • T₁ (gPos (T₁ x) - gPos (T₁ z)) - (3 : ℝ) • T₂ (gPos (T₂ x) - gPos (T₂ z))‖
        ≤ ‖(4 : ℝ) • T₁ (gPos (T₁ x) - gPos (T₁ z))‖ +
            ‖(3 : ℝ) • T₂ (gPos (T₂ x) - gPos (T₂ z))‖ := norm_sub_le _ _
      _ = 4 * ‖T₁ (gPos (T₁ x) - gPos (T₁ z))‖ + 3 * ‖T₂ (gPos (T₂ x) - gPos (T₂ z))‖ := by
          rw [norm_smul, norm_smul]; norm_num
      _ ≤ 4 * ‖gPos (T₁ x) - gPos (T₁ z)‖ + 3 * ‖gPos (T₂ x) - gPos (T₂ z)‖ := by
          gcongr
          · exact norm_hestenesT1_le N _
          · exact norm_hestenesT2_le N _
      _ ≤ 4 * (K_half * dist (T₁ x) (T₁ z) ^ (1 / 2 : ℝ)) +
            3 * (K_half * dist (T₂ x) (T₂ z) ^ (1 / 2 : ℝ)) := by
          gcongr
          · exact hgPos_holder _ (hT₁_ball hx) (hT₁_nn hx_le) _ (hT₁_ball hz) (hT₁_nn hz_le)
          · exact hgPos_holder _ (hT₂_ball hx) (hT₂_nn hx_le) _ (hT₂_ball hz) (hT₂_nn hz_le)
      _ ≤ 4 * (K_half * dist x z ^ (1 / 2 : ℝ)) + 3 * (K_half * dist x z ^ (1 / 2 : ℝ)) := by
          gcongr
      _ = (7 * K_half) * dist x z ^ (1 / 2 : ℝ) := by ring
  have hg_holder : ∀ x ∈ ball (0 : 𝔼[N + 1]) r, ∀ z ∈ ball (0 : 𝔼[N + 1]) r,
      ‖g x - g z‖ ≤ (8 * K_half) * dist x z ^ (1 / 2 : ℝ) := by
    have hcross : ∀ {p q : 𝔼[N + 1]}, p ∈ ball 0 r → 0 ≤ CaffarelliSilvestre.verticalCoord p →
        q ∈ ball 0 r → CaffarelliSilvestre.verticalCoord q < 0 →
        ‖g p - g q‖ ≤ (8 * K_half) * dist p q ^ (1 / 2 : ℝ) := by
      intro p q hp hp_nn hq hq_neg
      set yp : ℝ := CaffarelliSilvestre.verticalCoord p
      set yq : ℝ := CaffarelliSilvestre.verticalCoord q
      have hden : 0 < yp - yq := by linarith
      set t : ℝ := yp / (yp - yq)
      have ht0 : 0 ≤ t := div_nonneg hp_nn hden.le
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
      set m : 𝔼[N + 1] := (1 - t) • p + t • q
      have hm_ball : m ∈ ball (0 : 𝔼[N + 1]) r :=
        (convex_ball (0 : 𝔼[N + 1]) r) hp hq (sub_nonneg.mpr ht1) ht0 (by ring)
      have hm_zero : CaffarelliSilvestre.verticalCoord m = 0 := by
        dsimp only [m]
        rw [CaffarelliSilvestre.verticalCoord_add, CaffarelliSilvestre.verticalCoord_smul,
          CaffarelliSilvestre.verticalCoord_smul]
        change (1 - t) * yp + t * yq = 0
        dsimp only [t]; field_simp [hden.ne']; ring
      have hdist_pm : dist p m ≤ dist p q := by
        rw [dist_eq_norm, dist_eq_norm]
        have heq : p - m = t • (p - q) := by dsimp only [m]; module
        rw [heq, norm_smul, Real.norm_of_nonneg ht0]
        exact mul_le_of_le_one_left (norm_nonneg _) ht1
      have hdist_mq : dist m q ≤ dist p q := by
        rw [dist_eq_norm, dist_eq_norm]
        have heq : m - q = (1 - t) • (p - q) := by dsimp only [m]; module
        rw [heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      calc ‖g p - g q‖ = ‖(g p - g m) + (g m - g q)‖ := by abel_nf
        _ ≤ ‖g p - g m‖ + ‖g m - g q‖ := norm_add_le _ _
        _ ≤ K_half * dist p m ^ (1 / 2 : ℝ) + (7 * K_half) * dist m q ^ (1 / 2 : ℝ) := by
            have h1 : ‖g p - g m‖ ≤ K_half * dist p m ^ (1 / 2 : ℝ) := by
              have hgp : g p = gPos p := by
                simp only [g, show 0 ≤ CaffarelliSilvestre.verticalCoord p from hp_nn, ↓reduceIte]
              have hgm : g m = gPos m := by simp only [g, hm_zero, le_refl, ↓reduceIte]
              rw [hgp, hgm]
              exact hgPos_holder p hp hp_nn m hm_ball hm_zero.ge
            have h2 : ‖g m - g q‖ ≤ (7 * K_half) * dist m q ^ (1 / 2 : ℝ) :=
              hg_holder_lower m hm_ball hm_zero.le q hq hq_neg.le
            exact add_le_add h1 h2
        _ ≤ K_half * dist p q ^ (1 / 2 : ℝ) + (7 * K_half) * dist p q ^ (1 / 2 : ℝ) := by
            gcongr
        _ = (8 * K_half) * dist p q ^ (1 / 2 : ℝ) := by ring
    intro x hx z hz
    by_cases hx_nn : 0 ≤ CaffarelliSilvestre.verticalCoord x
    · by_cases hz_nn : 0 ≤ CaffarelliSilvestre.verticalCoord z
      · simp only [g, hx_nn, hz_nn, ↓reduceIte]
        exact (hgPos_holder x hx hx_nn z hz hz_nn).trans (by
          have : 0 ≤ K_half * dist x z ^ (1 / 2 : ℝ) :=
            mul_nonneg hK_half_nn (Real.rpow_nonneg dist_nonneg _)
          linarith)
      · exact hcross hx hx_nn hz (lt_of_not_ge hz_nn)
    · by_cases hz_nn : 0 ≤ CaffarelliSilvestre.verticalCoord z
      · rw [norm_sub_rev, dist_comm]
        exact hcross hz hz_nn hx (lt_of_not_ge hx_nn)
      · exact (hg_holder_lower x hx (le_of_not_ge hx_nn) z hz (le_of_not_ge hz_nn)).trans (by
          have : 0 ≤ K_half * dist x z ^ (1 / 2 : ℝ) :=
            mul_nonneg hK_half_nn (Real.rpow_nonneg dist_nonneg _)
          linarith)
  have hvPos_fderiv : ∀ x ∈ ball (0 : 𝔼[N + 1]) r, HasFDerivAt vPos (innerSL ℝ (g x)) x := by
    intro x hx
    rcases lt_trichotomy (CaffarelliSilvestre.verticalCoord x) 0 with hneg | hzero | hpos
    · have hT₁_pos : 0 < CaffarelliSilvestre.verticalCoord (T₁ x) := by
        rw [show CaffarelliSilvestre.verticalCoord (T₁ x) =
          -(1 / 2 : ℝ) * CaffarelliSilvestre.verticalCoord x from hestenesT1_verticalCoord N x]
        linarith
      have hT₂_pos : 0 < CaffarelliSilvestre.verticalCoord (T₂ x) := by
        rw [show CaffarelliSilvestre.verticalCoord (T₂ x) =
          -CaffarelliSilvestre.verticalCoord x from hestenesT2_verticalCoord N x]
        linarith
      have hT₁_notK : T₁ x ∉ K := fun hmem ↦ hT₁_pos.ne' (hK_thin _ hmem)
      have hT₂_notK : T₂ x ∉ K := fun hmem ↦ hT₂_pos.ne' (hK_thin _ hmem)
      obtain ⟨w₁, hw₁_h, hw₁_eq, hg₁⟩ := hexists_harm (hT₁_ball hx) hT₁_pos.le hT₁_notK
      obtain ⟨w₂, hw₂_h, hw₂_eq, hg₂⟩ := hexists_harm (hT₂_ball hx) hT₂_pos.le hT₂_notK
      have hd₁ : HasFDerivAt (fun y ↦ w₁ (T₁ y)) ((innerSL ℝ (∇ w₁ (T₁ x))).comp T₁) x := by
        have hw₁_at : HasFDerivAt w₁ (innerSL ℝ (∇ w₁ (T₁ x))) (T₁ x) := by
          have hd := ((hw₁_h (T₁ x) (mem_ball_self (hd_pos hT₁_notK))).1.differentiableAt
            (by norm_num)).hasFDerivAt
          exact hd.congr_fderiv (by ext u; simp [inner_gradient_left])
        exact hw₁_at.comp x T₁.hasFDerivAt
      have hd₂ : HasFDerivAt (fun y ↦ w₂ (T₂ y)) ((innerSL ℝ (∇ w₂ (T₂ x))).comp T₂) x := by
        have hw₂_at : HasFDerivAt w₂ (innerSL ℝ (∇ w₂ (T₂ x))) (T₂ x) := by
          have hd := ((hw₂_h (T₂ x) (mem_ball_self (hd_pos hT₂_notK))).1.differentiableAt
            (by norm_num)).hasFDerivAt
          exact hd.congr_fderiv (by ext u; simp [inner_gradient_left])
        exact hw₂_at.comp x T₂.hasFDerivAt
      have hcomb := (hd₁.const_mul 4).sub (hd₂.const_mul 3)
      have hev : vPos =ᶠ[𝓝 x] fun y ↦ 4 * w₁ (T₁ y) - 3 * w₂ (T₂ y) := by
        have hopen_neg : IsOpen {y : 𝔼[N + 1] | CaffarelliSilvestre.verticalCoord y < 0} :=
          isOpen_lt CaffarelliSilvestre.continuous_verticalCoord continuous_const
        have h1 : ∀ᶠ y in 𝓝 x, T₁ y ∈ ball (T₁ x) (d (T₁ x)) :=
          T₁.continuous.continuousAt.eventually
            (isOpen_ball.mem_nhds (mem_ball_self (hd_pos hT₁_notK)))
        have h2 : ∀ᶠ y in 𝓝 x, T₂ y ∈ ball (T₂ x) (d (T₂ x)) :=
          T₂.continuous.continuousAt.eventually
            (isOpen_ball.mem_nhds (mem_ball_self (hd_pos hT₂_notK)))
        filter_upwards [hopen_neg.mem_nhds hneg, h1, h2] with y hy_neg hy1 hy2
        have hT₁y : 0 ≤ CaffarelliSilvestre.verticalCoord (T₁ y) := by
          rw [show CaffarelliSilvestre.verticalCoord (T₁ y) =
            -(1 / 2 : ℝ) * CaffarelliSilvestre.verticalCoord y from hestenesT1_verticalCoord N y]
          linarith
        have hT₂y : 0 ≤ CaffarelliSilvestre.verticalCoord (T₂ y) := by
          rw [show CaffarelliSilvestre.verticalCoord (T₂ y) =
            -CaffarelliSilvestre.verticalCoord y from hestenesT2_verticalCoord N y]
          linarith
        simp only [vPos, hy_neg.not_ge, ↓reduceIte, hw₁_eq _ hy1 hT₁y, hw₂_eq _ hy2 hT₂y]
      refine (hcomb.congr_of_eventuallyEq hev).congr_fderiv ?_
      ext u
      simp only [g, hneg.not_ge, ↓reduceIte, hg₁, hg₂, sub_apply, smul_apply,
        ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_sub_left,
        real_inner_smul_left, smul_eq_mul]
      rw [inner_hestenesT1, inner_hestenesT2]
    · by_cases hxK : x ∈ K
      · have hvx0 : v x = 0 := hK_vzero x hxK
        have hvPos_x : vPos x = 0 := by simp [vPos, hzero, hvx0]
        have hgx0 : g x = 0 := by simp [g, hzero, hgPos_zero_of_mem_K hxK]
        rw [hgx0, map_zero, hasFDerivAt_iff_isLittleO_nhds_zero]
        simp only [hvPos_x, sub_zero, zero_apply]
        rw [Asymptotics.isLittleO_iff]
        intro c hc
        set ε : ℝ := min (R₁ / 4) ((c / (7 * C₀ + 1)) ^ 2)
        have hε_pos : 0 < ε := lt_min (by positivity) (sq_pos_of_pos (by positivity))
        filter_upwards [Metric.ball_mem_nhds (0 : 𝔼[N + 1]) hε_pos] with h hh
        rw [mem_ball_zero_iff] at hh
        have hh_R₁ : ‖h‖ < R₁ / 4 := lt_of_lt_of_le hh (min_le_left _ _)
        have hT₁_eq : T₁ (x + h) = x + T₁ h := by
          rw [map_add, hestenesT1_eq_self_of_verticalCoord_zero hzero]
        have hT₂_eq : T₂ (x + h) = x + T₂ h := by
          rw [map_add, hestenesT2_eq_self_of_verticalCoord_zero hzero]
        have hbound : |vPos (x + h)| ≤ 7 * C₀ * ‖h‖ ^ (3 / 2 : ℝ) := by
          by_cases hy : 0 ≤ CaffarelliSilvestre.verticalCoord (x + h)
          · simp only [vPos, hy, ↓reduceIte]
            have h1 := hgrowth_K x hxK (x + h) (by simpa using hh_R₁)
            simp only [add_sub_cancel_left] at h1
            have hnn : 0 ≤ C₀ * ‖h‖ ^ (3 / 2 : ℝ) :=
              mul_nonneg hC₀_nn (Real.rpow_nonneg (norm_nonneg _) _)
            linarith
          · simp only [vPos, hy, ↓reduceIte]
            have h1 := hgrowth_K x hxK (T₁ (x + h)) (by
              rw [hT₁_eq, add_sub_cancel_left]
              exact (norm_hestenesT1_le N h).trans_lt hh_R₁)
            have h2 := hgrowth_K x hxK (T₂ (x + h)) (by
              rw [hT₂_eq, add_sub_cancel_left]
              exact (norm_hestenesT2_le N h).trans_lt hh_R₁)
            rw [hT₁_eq, add_sub_cancel_left] at h1
            rw [hT₂_eq, add_sub_cancel_left] at h2
            rw [hT₁_eq, hT₂_eq]
            calc |4 * v (x + T₁ h) - 3 * v (x + T₂ h)|
                ≤ |4 * v (x + T₁ h)| + |3 * v (x + T₂ h)| := abs_sub _ _
              _ = 4 * |v (x + T₁ h)| + 3 * |v (x + T₂ h)| := by
                  rw [abs_mul, abs_mul]; norm_num
              _ ≤ 4 * (C₀ * ‖T₁ h‖ ^ (3 / 2 : ℝ)) + 3 * (C₀ * ‖T₂ h‖ ^ (3 / 2 : ℝ)) := by gcongr
              _ ≤ 4 * (C₀ * ‖h‖ ^ (3 / 2 : ℝ)) + 3 * (C₀ * ‖h‖ ^ (3 / 2 : ℝ)) := by
                  gcongr
                  · exact norm_hestenesT1_le N h
                  · exact norm_hestenesT2_le N h
              _ = 7 * C₀ * ‖h‖ ^ (3 / 2 : ℝ) := by ring
        rw [Real.norm_eq_abs]
        by_cases hh0 : h = 0
        · subst hh0; simp [hvPos_x]
        have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
        have hsqrt_le : ‖h‖ ^ (1 / 2 : ℝ) ≤ c / (7 * C₀ + 1) := by
          have h1 : ‖h‖ ≤ (c / (7 * C₀ + 1)) ^ 2 := le_trans hh.le (min_le_right _ _)
          rw [← Real.sqrt_eq_rpow]
          exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
        have h32_split : ‖h‖ ^ (3 / 2 : ℝ) = ‖h‖ ^ (1 / 2 : ℝ) * ‖h‖ := by
          rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.rpow_add hh_pos, Real.rpow_one]
        calc |vPos (x + h)| ≤ 7 * C₀ * (‖h‖ ^ (1 / 2 : ℝ) * ‖h‖) := h32_split ▸ hbound
          _ ≤ (7 * C₀ + 1) * (c / (7 * C₀ + 1)) * ‖h‖ := by
              have h7_le : 7 * C₀ * ‖h‖ ^ (1 / 2 : ℝ) ≤ (7 * C₀ + 1) * (c / (7 * C₀ + 1)) := by
                calc 7 * C₀ * ‖h‖ ^ (1 / 2 : ℝ)
                    ≤ 7 * C₀ * (c / (7 * C₀ + 1)) := by gcongr
                  _ ≤ (7 * C₀ + 1) * (c / (7 * C₀ + 1)) := by gcongr; linarith
              nlinarith
          _ = c * ‖h‖ := by field_simp [(by positivity : 7 * C₀ + 1 ≠ 0)]
      · -- Regular thin point `x ∉ K`: `vPos` agrees with `w` on `{y ≥ 0}` and Hestenes below.
        obtain ⟨w, hw_h, hw_eq, hgx_pos⟩ := hexists_harm hx hzero.ge hxK
        have hgx : g x = ∇ w x := by simp only [g, hzero, le_refl, ↓reduceIte, hgx_pos]
        rw [hgx, hasFDerivAt_iff_isLittleO_nhds_zero]
        have hw_fd : HasFDerivAt w (innerSL ℝ (∇ w x)) x := by
          have hd := ((hw_h x (mem_ball_self (hd_pos hxK))).1.differentiableAt
            (by norm_num)).hasFDerivAt
          exact hd.congr_fderiv (by ext u; simp [inner_gradient_left])
        have hw_o := hasFDerivAt_iff_isLittleO_nhds_zero.mp hw_fd
        rw [Asymptotics.isLittleO_iff] at hw_o ⊢
        intro c hc
        have hsmall := hw_o (c := c / 7) (by positivity)
        rw [Metric.eventually_nhds_iff] at hsmall
        obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := hsmall
        filter_upwards [Metric.ball_mem_nhds (0 : 𝔼[N + 1]) (lt_min hδ₁ (hd_pos hxK))] with h hh
        rw [mem_ball_zero_iff] at hh
        have hh_δ₁ : ‖h‖ < δ₁ := lt_of_lt_of_le hh (min_le_left _ _)
        have hh_dx : ‖h‖ < d x := lt_of_lt_of_le hh (min_le_right _ _)
        have hvPos_x : vPos x = w x := by
          simp only [vPos, hzero, le_refl, ↓reduceIte]
          exact (hw_eq x (mem_ball_self (hd_pos hxK)) hzero.ge).symm
        by_cases hy : 0 ≤ CaffarelliSilvestre.verticalCoord (x + h)
        · have hvPos_xh : vPos (x + h) = w (x + h) := by
            simp only [vPos, hy, ↓reduceIte]
            exact (hw_eq (x + h) (by simpa [mem_ball, dist_eq_norm] using hh_dx) hy).symm
          rw [hvPos_xh, hvPos_x]
          have h1 := hδ₁_prop (by simpa [dist_zero_right] using hh_δ₁)
          nlinarith [norm_nonneg h]
        · have hT₁_eq : T₁ (x + h) = x + T₁ h := by
            rw [map_add, hestenesT1_eq_self_of_verticalCoord_zero hzero]
          have hT₂_eq : T₂ (x + h) = x + T₂ h := by
            rw [map_add, hestenesT2_eq_self_of_verticalCoord_zero hzero]
          have hT₁_nn : 0 ≤ CaffarelliSilvestre.verticalCoord (T₁ (x + h)) := by
            rw [show CaffarelliSilvestre.verticalCoord (T₁ (x + h)) =
              -(1 / 2 : ℝ) * CaffarelliSilvestre.verticalCoord (x + h) from
                hestenesT1_verticalCoord N (x + h)]
            linarith [lt_of_not_ge hy]
          have hT₂_nn : 0 ≤ CaffarelliSilvestre.verticalCoord (T₂ (x + h)) := by
            rw [show CaffarelliSilvestre.verticalCoord (T₂ (x + h)) =
              -CaffarelliSilvestre.verticalCoord (x + h) from hestenesT2_verticalCoord N (x + h)]
            linarith [lt_of_not_ge hy]
          have hT₁_mem : T₁ (x + h) ∈ ball x (d x) := by
            rw [mem_ball, dist_eq_norm, hT₁_eq, add_sub_cancel_left]
            exact (norm_hestenesT1_le N h).trans_lt hh_dx
          have hT₂_mem : T₂ (x + h) ∈ ball x (d x) := by
            rw [mem_ball, dist_eq_norm, hT₂_eq, add_sub_cancel_left]
            exact (norm_hestenesT2_le N h).trans_lt hh_dx
          have hvPos_xh : vPos (x + h) = 4 * w (x + T₁ h) - 3 * w (x + T₂ h) := by
            simp only [vPos, hy, ↓reduceIte]
            rw [← hw_eq _ hT₁_mem hT₁_nn, ← hw_eq _ hT₂_mem hT₂_nn, hT₁_eq, hT₂_eq]
          have hlin : (innerSL ℝ (∇ w x)) h =
              4 * (innerSL ℝ (∇ w x)) (T₁ h) - 3 * (innerSL ℝ (∇ w x)) (T₂ h) := by
            have hid := ContinuousLinearMap.ext_iff.mp (four_hestenesT1_sub_three_hestenesT2 N) h
            have heq : h = (4 : ℝ) • T₁ h - (3 : ℝ) • T₂ h := by simpa [T₁, T₂] using hid.symm
            conv_lhs => rw [heq]
            simp [map_sub, map_smul, smul_eq_mul]
          have hrew : vPos (x + h) - vPos x - (innerSL ℝ (∇ w x)) h =
              4 * (w (x + T₁ h) - w x - (innerSL ℝ (∇ w x)) (T₁ h)) -
                3 * (w (x + T₂ h) - w x - (innerSL ℝ (∇ w x)) (T₂ h)) := by
            rw [hvPos_xh, hvPos_x, hlin]; ring
          rw [hrew, Real.norm_eq_abs]
          have h1 := hδ₁_prop (by
            rw [dist_zero_right]; exact (norm_hestenesT1_le N h).trans_lt hh_δ₁)
          have h2 := hδ₁_prop (by
            rw [dist_zero_right]; exact (norm_hestenesT2_le N h).trans_lt hh_δ₁)
          rw [Real.norm_eq_abs] at h1 h2
          calc |4 * (w (x + T₁ h) - w x - (innerSL ℝ (∇ w x)) (T₁ h)) -
                  3 * (w (x + T₂ h) - w x - (innerSL ℝ (∇ w x)) (T₂ h))|
              ≤ 4 * |w (x + T₁ h) - w x - (innerSL ℝ (∇ w x)) (T₁ h)| +
                  3 * |w (x + T₂ h) - w x - (innerSL ℝ (∇ w x)) (T₂ h)| := by
                have := abs_sub (4 * (w (x + T₁ h) - w x - (innerSL ℝ (∇ w x)) (T₁ h)))
                  (3 * (w (x + T₂ h) - w x - (innerSL ℝ (∇ w x)) (T₂ h)))
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
                  abs_of_pos (by norm_num : (0 : ℝ) < 3)] at this
                exact this
            _ ≤ 4 * (c / 7 * ‖T₁ h‖) + 3 * (c / 7 * ‖T₂ h‖) := by gcongr
            _ ≤ 4 * (c / 7 * ‖h‖) + 3 * (c / 7 * ‖h‖) := by
                gcongr
                · exact norm_hestenesT1_le N h
                · exact norm_hestenesT2_le N h
            _ = c * ‖h‖ := by ring
    · have hxK : x ∉ K := fun hmem ↦ hpos.ne' (hK_thin _ hmem)
      obtain ⟨w, hw_h, hw_eq, hgx_pos⟩ := hexists_harm hx hpos.le hxK
      have hgx : g x = ∇ w x := by simp only [g, hpos.le, ↓reduceIte, hgx_pos]
      have hw_fd : HasFDerivAt w (innerSL ℝ (∇ w x)) x := by
        have hd := ((hw_h x (mem_ball_self (hd_pos hxK))).1.differentiableAt
          (by norm_num)).hasFDerivAt
        exact hd.congr_fderiv (by ext u; simp [inner_gradient_left])
      have hev : vPos =ᶠ[𝓝 x] w := by
        have hopen_pos : IsOpen {y : 𝔼[N + 1] | 0 < CaffarelliSilvestre.verticalCoord y} :=
          isOpen_lt continuous_const CaffarelliSilvestre.continuous_verticalCoord
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (hd_pos hxK)),
          hopen_pos.mem_nhds hpos] with y hyb hyp
        simp only [vPos, hyp.le, ↓reduceIte]
        exact (hw_eq y hyb hyp.le).symm
      rw [hgx]
      exact hw_fd.congr_of_eventuallyEq hev
  have hgrad_vPos : ∀ x ∈ ball (0 : 𝔼[N + 1]) r, ∇ vPos x = g x := fun x hx ↦ by
    have hfd : fderiv ℝ vPos x = innerSL ℝ (g x) := (hvPos_fderiv x hx).fderiv
    simp only [gradient, hfd]
    exact (InnerProductSpace.toDual ℝ (𝔼[N + 1])).symm_apply_apply (g x)
  have hg_cont : ContinuousOn g (ball (0 : 𝔼[N + 1]) r) := fun x hx ↦ by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    set δ : ℝ := (ε / (8 * K_half + 1)) ^ 2
    refine ⟨δ, sq_pos_of_pos (by positivity), fun z hz hdist ↦ ?_⟩
    rw [dist_eq_norm] at hdist ⊢
    calc ‖g z - g x‖ ≤ (8 * K_half) * dist z x ^ (1 / 2 : ℝ) := hg_holder z hz x hx
      _ = (8 * K_half) * Real.sqrt (dist z x) := by rw [← Real.sqrt_eq_rpow]
      _ ≤ (8 * K_half) * (ε / (8 * K_half + 1)) := by
          gcongr
          rw [dist_eq_norm]
          exact (Real.sqrt_le_sqrt hdist.le).trans_eq (Real.sqrt_sq (by positivity))
      _ < ε := by
          have hpos : 0 < 8 * K_half + 1 := by positivity
          have hrew : 8 * K_half * (ε / (8 * K_half + 1)) =
              ε * (8 * K_half / (8 * K_half + 1)) := by ring
          rw [hrew]
          have hlt1 : 8 * K_half / (8 * K_half + 1) < 1 := (div_lt_one hpos).mpr (by linarith)
          nlinarith
  have hvPos_c1 : ContDiffOn ℝ 1 vPos (ball (0 : 𝔼[N + 1]) r) := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun x hx ↦ (hvPos_fderiv x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact ((InnerProductSpace.toDual ℝ (𝔼[N + 1])).continuous.comp_continuousOn hg_cont).congr
      fun x hx ↦ (hvPos_fderiv x hx).fderiv
  refine ⟨vPos, (8 * K_half).toNNReal, hvPos_c1, fun x _ hx_nn ↦ by simp [vPos, hx_nn], ?_⟩
  intro x hx z hz
  have hx_ball : x ∈ ball (0 : 𝔼[N + 1]) r := closedBall_subset_ball (half_lt_self hr) hx
  have hz_ball : z ∈ ball (0 : 𝔼[N + 1]) r := closedBall_subset_ball (half_lt_self hr) hz
  rw [edist_dist, edist_dist, hgrad_vPos x hx_ball, hgrad_vPos z hz_ball, dist_eq_norm]
  have hle := hg_holder x hx_ball z hz_ball
  rw [show (↑((1 / 2 : ℝ≥0)) : ℝ) = (1 / 2 : ℝ) by norm_num,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num),
    ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hle

/-- **Athanasopoulos–Caffarelli Optimal `C^{1,1/2}` Regularity from the Minimal Almgren Frequency
Lower Bound**: if `v` is a localized zero-obstacle Signorini solution on `ball 0 R` (`N ≥ 1`,
`0 < r < R`) whose Almgren frequency at every thin free-boundary point is at least `3/2`, then
there exists a `C¹` function `vPos` on `ball 0 r` agreeing with `v` on `{x_{N+1} ≥ 0}` whose
gradient is `(1/2)`-Hölder continuous on `closedBall 0 (r / 2)`. -/
theorem signorini_c1_half_of_frequency_lower_bound {N : ℕ} (_hN : 1 ≤ N)
    {R r : ℝ} (hr : 0 < r) (hrR : r < R) {v : 𝔼[N + 1] → ℝ}
    (hv : CaffarelliSilvestre.SolvesLocalizedThinObstacle 0 (ball 0 R) 0 v)
    (hfreq : ∀ x' ∈ ball (0 : 𝔼[N]) R,
      v (CaffarelliSilvestre.thinEmbed x') = 0 →
      x' ∈ closure {y' ∈ ball (0 : 𝔼[N]) R | 0 < v (CaffarelliSilvestre.thinEmbed y')} →
      ∀ ρ ∈ Ioo 0 (R - ‖x'‖),
        (3 / 2 : ℝ) ≤ almgrenFrequency (fun z ↦ v (z + CaffarelliSilvestre.thinEmbed x')) 0 ρ) :
    ∃ (vPos : 𝔼[N + 1] → ℝ) (C : ℝ≥0), ContDiffOn ℝ 1 vPos (ball 0 r) ∧
      (∀ x ∈ ball 0 r, 0 ≤ CaffarelliSilvestre.verticalCoord x → vPos x = v x) ∧
      HolderOnWith C (1 / 2 : ℝ≥0) (∇ vPos) (closedBall 0 (r / 2)) := by
  classical
  have hR : 0 < R := lt_trans hr hrR
  have hv_cont : ContinuousOn v (ball 0 R) := hv.1.1.mono subset_closure
  -- Radii and compact free-boundary set `K`.
  set r₁ : ℝ := r + (R - r) / 10
  set R₁ : ℝ := R - r₁
  set δ₀ : ℝ := (r₁ - r) / 4
  have hr_r₁ : r < r₁ := by dsimp [r₁]; linarith
  have hr₁_R : r₁ < R := by dsimp [r₁]; linarith
  have hR₁ : 0 < R₁ := by dsimp [R₁]; linarith
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; linarith
  have h2δ_lt : 2 * δ₀ < R₁ / 4 := by dsimp [δ₀, R₁, r₁]; linarith
  have hr_add_δ : r + δ₀ < r₁ := by dsimp [δ₀]; linarith
  set posThin : Set (𝔼[N]) :=
    {y' ∈ ball (0 : 𝔼[N]) R | 0 < v (CaffarelliSilvestre.thinEmbed y')}
  set Γ : Set (𝔼[N]) :=
    {x' ∈ ball (0 : 𝔼[N]) R | v (CaffarelliSilvestre.thinEmbed x') = 0 ∧ x' ∈ closure posThin}
  set K : Set (𝔼[N + 1]) := CaffarelliSilvestre.thinEmbed '' (Γ ∩ closedBall 0 r₁)
  have hK_compact : IsCompact K := by
    have hcomp_base : IsCompact (Γ ∩ closedBall 0 r₁) := by
      have heq : Γ ∩ closedBall 0 r₁ =
          (closedBall (0 : 𝔼[N]) r₁ ∩ closure posThin) ∩
            (fun x' : 𝔼[N] ↦ v (CaffarelliSilvestre.thinEmbed x')) ⁻¹' {(0 : ℝ)} := by
        ext x'
        simp only [Γ, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
        refine ⟨fun ⟨⟨_, hv0, hcl⟩, hcb⟩ ↦ ⟨⟨hcb, hcl⟩, hv0⟩,
          fun ⟨⟨hcb, hcl⟩, hv0⟩ ↦ ⟨⟨closedBall_subset_ball hr₁_R hcb, hv0, hcl⟩, hcb⟩⟩
      rw [heq]
      have hcont_thin : ContinuousOn (fun x' : 𝔼[N] ↦ v (CaffarelliSilvestre.thinEmbed x'))
          (closedBall (0 : 𝔼[N]) r₁ ∩ closure posThin) :=
        hv_cont.comp CaffarelliSilvestre.continuous_thinEmbed.continuousOn fun x' hx' ↦ by
          rw [mem_ball_zero_iff, CaffarelliSilvestre.norm_thinEmbed]
          exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp hx'.1) hr₁_R
      have hclosed_in : IsClosed ((closedBall (0 : 𝔼[N]) r₁ ∩ closure posThin) ∩
            (fun x' : 𝔼[N] ↦ v (CaffarelliSilvestre.thinEmbed x')) ⁻¹' {(0 : ℝ)}) :=
        hcont_thin.preimage_isClosed_of_isClosed
          ((isCompact_closedBall (0 : 𝔼[N]) r₁).isClosed.inter isClosed_closure)
          (isClosed_singleton (x := (0 : ℝ)))
      exact ((isCompact_closedBall (0 : 𝔼[N]) r₁).inter_right isClosed_closure).of_isClosed_subset
        hclosed_in inter_subset_left
    exact hcomp_base.image CaffarelliSilvestre.continuous_thinEmbed
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hK_thin : ∀ x₀ ∈ K, CaffarelliSilvestre.verticalCoord x₀ = 0 := by
    rintro x₀ ⟨x', _, rfl⟩; exact CaffarelliSilvestre.verticalCoord_thinEmbed x'
  have hK_vzero : ∀ x₀ ∈ K, v x₀ = 0 := by
    rintro x₀ ⟨x', ⟨⟨_, hv0, _⟩, _⟩, rfl⟩; exact hv0
  -- Uniform `L^∞` bound `M` on `closedBall 0 R = closure (ball 0 R)`.
  have hv_cl : ContinuousOn v (closedBall (0 : 𝔼[N + 1]) R) := by
    simpa [closure_ball (0 : 𝔼[N + 1]) hR.ne'] using hv.1.1
  obtain ⟨M_v, hMv⟩ := (isCompact_closedBall (0 : 𝔼[N + 1]) R).exists_bound_of_continuousOn hv_cl
  set M : ℝ := max M_v 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hv_bd_R : ∀ z ∈ closedBall (0 : 𝔼[N + 1]) R, |v z| ≤ M := fun z hz ↦
    le_trans (by simpa [Real.norm_eq_abs] using hMv z hz) (le_max_left _ _)
  -- Step B: Uniform `3/2`-growth around every point `x₀ ∈ K`.
  set C₀ : ℝ := Real.sqrt (M ^ 2 * ((volume : Measure (𝔼[N + 1])).toSphere univ).toReal /
      (R₁ / 2) ^ 3 * 2 ^ (2 * N + 5) /
      (((N : ℝ) + 4) * volume.real (ball (0 : 𝔼[N + 1]) 1)))
  have hC₀_nn : 0 ≤ C₀ := Real.sqrt_nonneg _
  have hgrowth_K : ∀ x₀ ∈ K, ∀ z : 𝔼[N + 1], ‖z - x₀‖ < R₁ / 4 →
      |v z| ≤ C₀ * ‖z - x₀‖ ^ (3 / 2 : ℝ) := by
    rintro x₀ ⟨x', ⟨⟨hx'_ball, hvx', hx'_cl⟩, hx'_cb⟩, rfl⟩ z hz
    have hx'_le : ‖x'‖ ≤ r₁ := mem_closedBall_zero_iff.mp hx'_cb
    have hR₁_le : R₁ ≤ R - ‖x'‖ := by dsimp [R₁]; linarith
    have hw_big := solvesLocalizedThinObstacle_translate_thinEmbed hv hx'_ball
    have hsub_R₁ : ball (0 : 𝔼[N + 1]) R₁ ⊆ ball (0 : 𝔼[N + 1]) (R - ‖x'‖) :=
      ball_subset_ball hR₁_le
    have hsub_cl_R₁ : closure (ball (0 : 𝔼[N + 1]) R₁) ⊆
        closure (ball (0 : 𝔼[N + 1]) (R - ‖x'‖)) := closure_mono hsub_R₁
    have hw : CaffarelliSilvestre.SolvesLocalizedThinObstacle 0 (ball 0 R₁) 0
        (fun y ↦ v (y + CaffarelliSilvestre.thinEmbed x')) :=
      ⟨⟨hw_big.1.1.mono hsub_cl_R₁,
        fun y ⟨hyb, hyh⟩ ↦ hw_big.1.2.1 y ⟨hsub_R₁ hyb, hyh⟩,
        fun y hyb ↦ hw_big.1.2.2.1 y (hsub_R₁ hyb),
        isDistributionalLaSupersol_mono hw_big.1.2.2.2 hsub_R₁⟩,
        isDistributionalLaHarmonic_mono hw_big.2 (sdiff_subset_sdiff hsub_R₁ Subset.rfl)⟩
    have hw_bd : ∀ y ∈ ball (0 : 𝔼[N + 1]) R₁,
        |v (y + CaffarelliSilvestre.thinEmbed x')| ≤ M := fun y hy ↦ by
      rw [mem_ball_zero_iff] at hy
      refine hv_bd_R _ ?_
      rw [mem_closedBall_zero_iff]
      calc ‖y + CaffarelliSilvestre.thinEmbed x'‖
          ≤ ‖y‖ + ‖CaffarelliSilvestre.thinEmbed x'‖ := norm_add_le _ _
        _ = ‖y‖ + ‖x'‖ := by rw [CaffarelliSilvestre.norm_thinEmbed]
        _ ≤ R₁ + r₁ := by linarith
        _ = R := by dsimp [R₁]; ring
    have hfreq_w : ∀ ρ ∈ Ioo 0 R₁,
        (3 / 2 : ℝ) ≤ almgrenFrequency (fun y ↦ v (y + CaffarelliSilvestre.thinEmbed x')) 0 ρ :=
      fun ρ hρ ↦ hfreq x' hx'_ball hvx' hx'_cl ρ ⟨hρ.1, lt_of_lt_of_le hρ.2 hR₁_le⟩
    have hres := abs_le_rpow_three_halves_of_frequency_ge hR₁ hM_nn hw hw_bd hfreq_w
      (by simpa using hvx') (z - CaffarelliSilvestre.thinEmbed x') (by rwa [mem_ball_zero_iff])
    rw [sub_add_cancel] at hres
    exact hres
  -- Step C: Distance function `d` and local harmonic extensions on `ball x (d x)`.
  let d : 𝔼[N + 1] → ℝ := fun x ↦ if K.Nonempty then min (Metric.infDist x K) δ₀ else δ₀
  have hd_le : ∀ x, d x ≤ δ₀ := fun x ↦ by
    dsimp only [d]; split_ifs
    · exact min_le_right _ _
    · exact le_rfl
  have hd_pos : ∀ {x}, x ∉ K → 0 < d x := fun {x} hx ↦ by
    dsimp only [d]; split_ifs with hne
    · exact lt_min ((hK_closed.notMem_iff_infDist_pos hne).mp hx) hδ₀
    · exact hδ₀
  have hd_le_dist : ∀ {x x₀}, x₀ ∈ K → d x ≤ dist x x₀ := fun {x x₀} hx₀ ↦ by
    have hne : K.Nonempty := ⟨x₀, hx₀⟩
    dsimp only [d]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h]
    exact (min_le_left _ _).trans (Metric.infDist_le_dist_of_mem hx₀)
  have hball_sub_r₁ : ∀ {x}, x ∈ ball (0 : 𝔼[N + 1]) r → ball x (d x) ⊆ ball 0 r₁ :=
    fun {x} hx y hy ↦ by
      rw [mem_ball_zero_iff] at hx ⊢
      rw [mem_ball, dist_eq_norm] at hy
      calc ‖y‖ = ‖(y - x) + x‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        _ < d x + r := by linarith
        _ ≤ δ₀ + r := by linarith [hd_le x]
        _ < r₁ := by linarith
  set C_tot : ℝ := max (C₀ * (2 : ℝ) ^ (3 / 2 : ℝ)) (M / δ₀ ^ (3 / 2 : ℝ))
  have hC_tot_nn : 0 ≤ C_tot := le_trans (by positivity) (le_max_left _ _)
  have hv_ball_bd : ∀ {x}, x ∈ ball (0 : 𝔼[N + 1]) r → x ∉ K →
      ∀ z ∈ ball x (d x), |v z| ≤ C_tot * d x ^ (3 / 2 : ℝ) := fun {x} hx hxK z hz ↦ by
    by_cases hcase : K.Nonempty ∧ Metric.infDist x K ≤ δ₀
    · have hdx_eq : d x = Metric.infDist x K := by
        dsimp only [d]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hcase.1 h, min_eq_left hcase.2]
      obtain ⟨x₀, hx₀K, hx₀_eq⟩ := hK_compact.exists_infDist_eq_dist hcase.1 x
      have hdist_zx₀ : ‖z - x₀‖ < 2 * d x := by
        rw [← dist_eq_norm]
        calc dist z x₀ ≤ dist z x + dist x x₀ := dist_triangle z x x₀
          _ < d x + d x := by rw [← hx₀_eq, ← hdx_eq]; linarith [mem_ball.mp hz]
          _ = 2 * d x := by ring
      have hdist_R₁ : ‖z - x₀‖ < R₁ / 4 :=
        lt_of_lt_of_le hdist_zx₀ (by linarith [hd_le x])
      have hdx_pos : 0 < d x := hd_pos hxK
      calc |v z| ≤ C₀ * ‖z - x₀‖ ^ (3 / 2 : ℝ) := hgrowth_K x₀ hx₀K z hdist_R₁
        _ ≤ C₀ * (2 * d x) ^ (3 / 2 : ℝ) := by gcongr
        _ = (C₀ * (2 : ℝ) ^ (3 / 2 : ℝ)) * d x ^ (3 / 2 : ℝ) := by
            rw [Real.mul_rpow zero_le_two hdx_pos.le]; ring
        _ ≤ C_tot * d x ^ (3 / 2 : ℝ) := by gcongr; exact le_max_left _ _
    · have hdx_eq : d x = δ₀ := by
        dsimp only [d]; split_ifs with hne
        · exact min_eq_right (le_of_not_ge fun hle ↦ hcase ⟨hne, hle⟩)
        · rfl
      have hz_R : z ∈ closedBall (0 : 𝔼[N + 1]) R :=
        ball_subset_closedBall (ball_subset_ball hr₁_R.le (hball_sub_r₁ hx hz))
      rw [hdx_eq]
      calc |v z| ≤ M := hv_bd_R z hz_R
        _ = (M / δ₀ ^ (3 / 2 : ℝ)) * δ₀ ^ (3 / 2 : ℝ) := by
            field_simp [(Real.rpow_pos_of_pos hδ₀ (3 / 2 : ℝ)).ne']
        _ ≤ C_tot * δ₀ ^ (3 / 2 : ℝ) := by gcongr; exact le_max_right _ _
  have hexists_harm : ∀ {x : 𝔼[N + 1]}, x ∈ ball 0 r → 0 ≤ CaffarelliSilvestre.verticalCoord x →
      x ∉ K → ∃ w : 𝔼[N + 1] → ℝ, HarmonicOnNhd w (ball x (d x)) ∧
        (∀ z ∈ ball x (d x), 0 ≤ CaffarelliSilvestre.verticalCoord z → w z = v z) ∧
        (∀ z ∈ ball x (d x), |w z| ≤ C_tot * d x ^ (3 / 2 : ℝ)) := by
    intro x hx hx_nn hxK
    have hdx_pos : 0 < d x := hd_pos hxK
    have hball_R : ball x (d x) ⊆ ball 0 R :=
      (hball_sub_r₁ hx).trans (ball_subset_ball hr₁_R.le)
    by_cases hall_zero : ∀ z ∈ ball x (d x), CaffarelliSilvestre.verticalCoord z = 0 → v z = 0
    · refine ⟨fun z ↦ if 0 ≤ CaffarelliSilvestre.verticalCoord z then v z
          else -v (CaffarelliSilvestre.reflectVertical z),
        harmonicOnNhd_oddReflect_ball hx_nn (hv_cont.mono hball_R)
          ((harmonicOnNhd_sdiff_thinCoincidenceSet hv).mono fun z ⟨hzb, hzh⟩ ↦
            ⟨hball_R hzb, fun hc ↦ hzh (CaffarelliSilvestre.mem_thinHyperplane_iff.mpr
              (CaffarelliSilvestre.mem_thinCoincidenceSet_iff.mp hc).2)⟩)
          hall_zero,
        fun z _ hz ↦ by simp [hz], fun z hz ↦ ?_⟩
      by_cases hz_nn : 0 ≤ CaffarelliSilvestre.verticalCoord z
      · simp only [hz_nn, ↓reduceIte]; exact hv_ball_bd hx hxK z hz
      · simp only [hz_nn, ↓reduceIte, abs_neg]
        have href_mem : CaffarelliSilvestre.reflectVertical z ∈ ball x (d x) := by
          rw [mem_ball] at hz ⊢
          exact (dist_reflectVertical_le_of_verticalCoord_nonneg hx_nn
            (le_of_not_ge hz_nn)).trans_lt hz
        exact hv_ball_bd hx hxK _ href_mem
    · push Not at hall_zero
      obtain ⟨z₀, hz₀_mem, hz₀_thin, hz₀_ne⟩ := hall_zero
      have hz₀_pos : 0 < v z₀ := lt_of_le_of_ne
        (hv.1.2.1 z₀ ⟨hball_R hz₀_mem, CaffarelliSilvestre.mem_thinHyperplane_iff.mpr hz₀_thin⟩)
        (Ne.symm hz₀_ne)
      let S : Set (𝔼[N]) := {z' : 𝔼[N] | CaffarelliSilvestre.thinEmbed z' ∈ ball x (d x)}
      have hSq : ∀ z' : 𝔼[N], ‖CaffarelliSilvestre.thinEmbed z' - x‖ ^ 2 =
          ‖z' - CaffarelliSilvestre.horizontalProj x‖ ^ 2 +
            CaffarelliSilvestre.verticalCoord x ^ 2 := fun z' ↦ by
        have hrew : CaffarelliSilvestre.thinEmbed z' - x =
            CaffarelliSilvestre.splitVec (z' - CaffarelliSilvestre.horizontalProj x)
              (-CaffarelliSilvestre.verticalCoord x) := by
          conv_lhs =>
            rw [CaffarelliSilvestre.thinEmbed_def,
              ← CaffarelliSilvestre.splitVec_horizontalProj_verticalCoord x,
              ← CaffarelliSilvestre.splitVec_sub, zero_sub]
        rw [hrew, CaffarelliSilvestre.norm_splitVec_sq, neg_sq]
      have hvert_lt : CaffarelliSilvestre.verticalCoord x ^ 2 < d x ^ 2 := by
        have h1 : ‖z₀ - x‖ ^ 2 < d x ^ 2 :=
          pow_lt_pow_left₀ (by simpa [dist_eq_norm] using mem_ball.mp hz₀_mem)
            (norm_nonneg _) two_ne_zero
        have hz₀_eq : z₀ = CaffarelliSilvestre.thinEmbed (CaffarelliSilvestre.horizontalProj z₀) :=
          (CaffarelliSilvestre.thinEmbed_horizontalProj_of_mem_thinHyperplane
            (CaffarelliSilvestre.mem_thinHyperplane_iff.mpr hz₀_thin)).symm
        rw [hz₀_eq, hSq] at h1
        linarith [sq_nonneg ‖CaffarelliSilvestre.horizontalProj z₀ -
          CaffarelliSilvestre.horizontalProj x‖]
      set ρ' : ℝ := Real.sqrt (d x ^ 2 - CaffarelliSilvestre.verticalCoord x ^ 2)
      have hρ'_pos : 0 < ρ' := Real.sqrt_pos.mpr (sub_pos.mpr hvert_lt)
      have hS_eq : S = ball (CaffarelliSilvestre.horizontalProj x) ρ' := by
        ext z'
        simp only [S, mem_ofPred_eq, mem_ball, dist_eq_norm]
        constructor
        · intro hlt
          have h1 : ‖CaffarelliSilvestre.thinEmbed z' - x‖ ^ 2 < d x ^ 2 :=
            pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
          rw [hSq] at h1
          have h2 : ‖z' - CaffarelliSilvestre.horizontalProj x‖ ^ 2 < ρ' ^ 2 := by
            rw [Real.sq_sqrt (sub_pos.mpr hvert_lt).le]; linarith
          nlinarith [norm_nonneg (z' - CaffarelliSilvestre.horizontalProj x), hρ'_pos]
        · intro hlt
          have h1 : ‖z' - CaffarelliSilvestre.horizontalProj x‖ ^ 2 < ρ' ^ 2 :=
            pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
          rw [Real.sq_sqrt (sub_pos.mpr hvert_lt).le] at h1
          have h2 : ‖CaffarelliSilvestre.thinEmbed z' - x‖ ^ 2 < d x ^ 2 := by
            rw [hSq]; linarith
          nlinarith [norm_nonneg (CaffarelliSilvestre.thinEmbed z' - x), hdx_pos]
      have hS_open : IsOpen S := hS_eq ▸ isOpen_ball
      have hS_conn : IsPreconnected S := hS_eq ▸ (convex_ball _ _).isPreconnected
      have hS_sub_r₁ : S ⊆ ball (0 : 𝔼[N]) r₁ := fun z' hz' ↦ by
        rw [mem_ball_zero_iff, ← CaffarelliSilvestre.norm_thinEmbed]
        exact mem_ball_zero_iff.mp (hball_sub_r₁ hx hz')
      -- Split `S` into open sets `{v > 0}` and `S ∩ (closure posThin)ᶜ`;
      -- connectedness forces `v > 0`.
      let A_open : Set (𝔼[N]) := S ∩ (fun z' ↦ v (CaffarelliSilvestre.thinEmbed z')) ⁻¹' Ioi 0
      let B_open : Set (𝔼[N]) := S ∩ (closure posThin)ᶜ
      have hA_open : IsOpen A_open :=
        (hv_cont.comp CaffarelliSilvestre.continuous_thinEmbed.continuousOn
          (fun z' hz' ↦ hball_R hz')).isOpen_inter_preimage hS_open isOpen_Ioi
      have hB_open : IsOpen B_open := hS_open.inter isClosed_closure.isOpen_compl
      have hS_sub_AB : S ⊆ A_open ∪ B_open := fun z' hz' ↦ by
        by_cases hpos : 0 < v (CaffarelliSilvestre.thinEmbed z')
        · exact Or.inl ⟨hz', hpos⟩
        · refine Or.inr ⟨hz', fun hcl ↦ ?_⟩
          have hv0 : v (CaffarelliSilvestre.thinEmbed z') = 0 :=
            le_antisymm (le_of_not_gt hpos) (hv.1.2.1 _
              ⟨hball_R hz', CaffarelliSilvestre.thinEmbed_mem_thinHyperplane z'⟩)
          have hmemK : CaffarelliSilvestre.thinEmbed z' ∈ K :=
            ⟨z', ⟨⟨ball_subset_ball hr₁_R.le (hS_sub_r₁ hz'), hv0, hcl⟩,
              ball_subset_closedBall (hS_sub_r₁ hz')⟩, rfl⟩
          have hdist_lt : dist x (CaffarelliSilvestre.thinEmbed z') < d x := by
            rw [dist_comm]; exact mem_ball.mp hz'
          linarith [hd_le_dist (x := x) hmemK]
      have hAB_disj : S ∩ (A_open ∩ B_open) = ∅ := by
        ext z'; simp only [A_open, B_open, mem_inter_iff, mem_preimage, mem_Ioi, mem_compl_iff,
          mem_empty_iff_false, iff_false]
        rintro ⟨hz', ⟨_, hpos⟩, ⟨_, hnotcl⟩⟩
        exact hnotcl (subset_closure ⟨ball_subset_ball hr₁_R.le (hS_sub_r₁ hz'), hpos⟩)
      have hz₀'_mem : CaffarelliSilvestre.horizontalProj z₀ ∈ S ∩ A_open := by
        have hte : CaffarelliSilvestre.thinEmbed (CaffarelliSilvestre.horizontalProj z₀) = z₀ :=
          CaffarelliSilvestre.thinEmbed_horizontalProj_of_mem_thinHyperplane
            (CaffarelliSilvestre.mem_thinHyperplane_iff.mpr hz₀_thin)
        exact ⟨by simpa [S, hte] using hz₀_mem, by simpa [A_open, S, hte] using hz₀_mem,
          by simpa [hte] using hz₀_pos⟩
      have hS_disj_B : S ∩ B_open = ∅ := by
        by_contra hne
        have h1 := hS_conn A_open B_open hA_open hB_open hS_sub_AB
          ⟨_, hz₀'_mem⟩ (nonempty_iff_ne_empty.mpr hne)
        rw [hAB_disj] at h1
        exact not_nonempty_empty h1
      have hball_off : ball x (d x) ⊆ ball 0 R \ CaffarelliSilvestre.thinCoincidenceSet 0 v := by
        intro z hz
        refine ⟨hball_R hz, fun hc ↦ ?_⟩
        rw [CaffarelliSilvestre.mem_thinCoincidenceSet_iff] at hc
        set z' : 𝔼[N] := CaffarelliSilvestre.horizontalProj z
        have hte : CaffarelliSilvestre.thinEmbed z' = z :=
          CaffarelliSilvestre.thinEmbed_horizontalProj_of_mem_thinHyperplane
            (CaffarelliSilvestre.mem_thinHyperplane_iff.mpr hc.2)
        have hz'S : z' ∈ S := by simpa [S, hte] using hz
        rcases hS_sub_AB hz'S with hA | hB
        · have hvpos : 0 < v z := by simpa [A_open, hte] using hA.2
          have hvzero : v z = 0 := hc.1
          linarith
        · have : z' ∈ (∅ : Set (𝔼[N])) := hS_disj_B ▸ ⟨hz'S, hB⟩
          exact this
      exact ⟨v, (harmonicOnNhd_sdiff_thinCoincidenceSet hv).mono hball_off,
        fun _ _ _ ↦ rfl, hv_ball_bd hx hxK⟩
  -- Step D: Upper-half-space gradient field `gPos` and its `C^{0,1/2}` estimate.
  set A_dim : ℝ := 2 ^ (N + 1) * ((N : ℝ) + 1)
  have hA_dim_nn : 0 ≤ A_dim := by positivity
  set K_half : ℝ := max (64 * A_dim ^ 2 * C_tot) (4 * Real.sqrt 2 * A_dim * C_tot)
  have hK_half_nn : 0 ≤ K_half := le_trans (by positivity) (le_max_left _ _)
  let gPos : 𝔼[N + 1] → 𝔼[N + 1] := fun x ↦
    if hx : x ∈ ball 0 r ∧ 0 ≤ CaffarelliSilvestre.verticalCoord x ∧ x ∉ K then
      ∇ (Classical.choose (hexists_harm hx.1 hx.2.1 hx.2.2)) x
    else 0
  have hgPos_eq_of_harm : ∀ {x : 𝔼[N + 1]}, x ∈ ball 0 r →
      0 ≤ CaffarelliSilvestre.verticalCoord x → x ∉ K →
      ∀ {U : Set (𝔼[N + 1])}, IsOpen U → x ∈ U → ∀ {w : 𝔼[N + 1] → ℝ},
      HarmonicOnNhd w U → (∀ y ∈ U, 0 ≤ CaffarelliSilvestre.verticalCoord y → w y = v y) →
      gPos x = ∇ w x := by
    intro x hx hx_nn hxK U hU hxU w hw hweq
    have hg_def : gPos x = ∇ (Classical.choose (hexists_harm hx hx_nn hxK)) x := by
      dsimp only [gPos]
      split_ifs with h
      · rfl
      · exact absurd ⟨hx, hx_nn, hxK⟩ h
    rw [hg_def]
    have hspec := Classical.choose_spec (hexists_harm hx hx_nn hxK)
    refine gradient_eq_of_eqOn_upperHalfSpace (isOpen_ball.inter hU)
      ((hspec.1.contDiffOn.of_le one_le_two).mono inter_subset_left)
      ((hw.contDiffOn.of_le one_le_two).mono inter_subset_right)
      ⟨mem_ball_self (hd_pos hxK), hxU⟩ hx_nn fun y ⟨hy1, hy2⟩ hy_nn ↦ ?_
    rw [hspec.2.1 y hy1 hy_nn, hweq y hy2 hy_nn]
  have hgPos_zero_of_mem_K : ∀ {x}, x ∈ K → gPos x = 0 := fun {x} hxK ↦ by
    dsimp only [gPos]
    exact dite_eq_right_iff.mpr fun h ↦ absurd hxK h.2.2
  have hgPos_norm_le : ∀ {x}, x ∈ ball 0 r → 0 ≤ CaffarelliSilvestre.verticalCoord x → x ∉ K →
      ‖gPos x‖ ≤ (2 * A_dim * C_tot) * d x ^ (1 / 2 : ℝ) := by
    intro x hx hx_nn hxK
    have hspec := Classical.choose_spec (hexists_harm hx hx_nn hxK)
    rw [hgPos_eq_of_harm hx hx_nn hxK isOpen_ball (mem_ball_self (hd_pos hxK)) hspec.1 hspec.2.1]
    exact (harmonicOnNhd_gradient_bounds (hd_pos hxK) hC_tot_nn hspec.1 hspec.2.2).1
  have hgPos_holder : ∀ x ∈ ball (0 : 𝔼[N + 1]) r, 0 ≤ CaffarelliSilvestre.verticalCoord x →
      ∀ z ∈ ball (0 : 𝔼[N + 1]) r, 0 ≤ CaffarelliSilvestre.verticalCoord z →
      ‖gPos x - gPos z‖ ≤ K_half * dist x z ^ (1 / 2 : ℝ) := by
    have htwo_le : 2 * A_dim * C_tot ≤ K_half := by
      have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      refine le_trans ?_ (le_max_right _ _)
      nlinarith [mul_nonneg hA_dim_nn hC_tot_nn]
    intro x hx hx_nn z hz hz_nn
    by_cases hxK : x ∈ K
    · by_cases hzK : z ∈ K
      · rw [hgPos_zero_of_mem_K hxK, hgPos_zero_of_mem_K hzK, sub_self, norm_zero]
        exact mul_nonneg hK_half_nn (Real.rpow_nonneg dist_nonneg _)
      · rw [hgPos_zero_of_mem_K hxK, zero_sub, norm_neg]
        calc ‖gPos z‖ ≤ (2 * A_dim * C_tot) * d z ^ (1 / 2 : ℝ) := hgPos_norm_le hz hz_nn hzK
          _ ≤ (2 * A_dim * C_tot) * dist x z ^ (1 / 2 : ℝ) := by
              rw [dist_comm]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (hd_pos hzK).le (hd_le_dist hxK) (by norm_num)) (by positivity)
          _ ≤ K_half * dist x z ^ (1 / 2 : ℝ) := by gcongr
    · by_cases hzK : z ∈ K
      · rw [hgPos_zero_of_mem_K hzK, sub_zero]
        calc ‖gPos x‖ ≤ (2 * A_dim * C_tot) * d x ^ (1 / 2 : ℝ) := hgPos_norm_le hx hx_nn hxK
          _ ≤ (2 * A_dim * C_tot) * dist x z ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (hd_pos hxK).le (hd_le_dist hzK) (by norm_num)) (by positivity)
          _ ≤ K_half * dist x z ^ (1 / 2 : ℝ) := by gcongr
      · have hstep : ∀ {p q : 𝔼[N + 1]}, p ∈ ball 0 r → 0 ≤ CaffarelliSilvestre.verticalCoord p →
            p ∉ K → q ∈ ball 0 r → 0 ≤ CaffarelliSilvestre.verticalCoord q → q ∉ K →
            d q ≤ d p → ‖gPos p - gPos q‖ ≤ K_half * dist p q ^ (1 / 2 : ℝ) := by
          intro p q hp hp_nn hpK hq hq_nn hqK hdpq
          by_cases hfar : d p / 2 ≤ dist p q
          · have hdp_le : d p ^ (1 / 2 : ℝ) ≤ Real.sqrt 2 * dist p q ^ (1 / 2 : ℝ) := by
              have h1 : d p ≤ 2 * dist p q := by linarith
              calc d p ^ (1 / 2 : ℝ) ≤ (2 * dist p q) ^ (1 / 2 : ℝ) :=
                    Real.rpow_le_rpow (hd_pos hpK).le h1 (by norm_num)
                _ = (2 : ℝ) ^ (1 / 2 : ℝ) * dist p q ^ (1 / 2 : ℝ) :=
                    Real.mul_rpow zero_le_two dist_nonneg
                _ = Real.sqrt 2 * dist p q ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow]
            calc ‖gPos p - gPos q‖ ≤ ‖gPos p‖ + ‖gPos q‖ := norm_sub_le _ _
              _ ≤ (2 * A_dim * C_tot) * d p ^ (1 / 2 : ℝ) +
                    (2 * A_dim * C_tot) * d q ^ (1 / 2 : ℝ) :=
                  add_le_add (hgPos_norm_le hp hp_nn hpK) (hgPos_norm_le hq hq_nn hqK)
              _ ≤ (2 * A_dim * C_tot) * d p ^ (1 / 2 : ℝ) +
                    (2 * A_dim * C_tot) * d p ^ (1 / 2 : ℝ) := by
                  gcongr; exact (hd_pos hqK).le
              _ = (4 * A_dim * C_tot) * d p ^ (1 / 2 : ℝ) := by ring
              _ ≤ (4 * A_dim * C_tot) * (Real.sqrt 2 * dist p q ^ (1 / 2 : ℝ)) := by gcongr
              _ = (4 * Real.sqrt 2 * A_dim * C_tot) * dist p q ^ (1 / 2 : ℝ) := by ring
              _ ≤ K_half * dist p q ^ (1 / 2 : ℝ) := by gcongr; exact le_max_right _ _
          · push Not at hfar
            have hq_mem_half : q ∈ ball p (d p / 2) := by rwa [mem_ball, dist_comm]
            have hq_mem : q ∈ ball p (d p) :=
              ball_subset_ball (half_lt_self (hd_pos hpK)).le hq_mem_half
            have hspec := Classical.choose_spec (hexists_harm hp hp_nn hpK)
            rw [hgPos_eq_of_harm hp hp_nn hpK isOpen_ball (mem_ball_self (hd_pos hpK))
                hspec.1 hspec.2.1,
              hgPos_eq_of_harm hq hq_nn hqK isOpen_ball hq_mem hspec.1 hspec.2.1]
            exact ((harmonicOnNhd_gradient_bounds (hd_pos hpK) hC_tot_nn hspec.1
              hspec.2.2).2 q hq_mem_half).trans (by gcongr; exact le_max_left _ _)
        rcases le_total (d z) (d x) with hle | hle
        · exact hstep hx hx_nn hxK hz hz_nn hzK hle
        · rw [norm_sub_rev, dist_comm]
          exact hstep hz hz_nn hzK hx hx_nn hxK hle
  -- Step E: Apply Hestenes `C¹` reflection.
  refine hestenes_c1_holder_of_upperHalf_gradient hr hR₁ hC₀_nn hK_half_nn hK_thin hK_vzero
    hgrowth_K hd_pos ?_ hgPos_zero_of_mem_K hgPos_holder
  intro x hx hx_nn hxK
  obtain ⟨w, hw_h, hw_eq, _⟩ := hexists_harm hx hx_nn hxK
  exact ⟨w, hw_h, hw_eq, hgPos_eq_of_harm hx hx_nn hxK isOpen_ball (mem_ball_self (hd_pos hxK))
    hw_h hw_eq⟩

end OptimalRegularity

end PaperLib.Analysis.PDE
