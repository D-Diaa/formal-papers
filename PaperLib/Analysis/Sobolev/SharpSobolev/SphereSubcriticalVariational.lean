/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.SharpSobolev.Sphere

import PaperLib.Analysis.Sobolev.SharpSobolev.SphereRegularity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Trudinger
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Subcritical Spherical Sobolev Compactness, Minimization, and `L^q` Integrability (`2 ≤ m`)

Establishes subcritical `H¹(Sᵐ) → L^{p+1}(Sᵐ)` compactness, existence of a nonnegative variational
minimizer `u₀ ∈ H¹(Sᵐ)` solving the Euler–Lagrange equation
`D(u₀, φ) + s ∫ u₀ φ dV = λ₀ ∫ u₀^p φ dV` (`0 < λ₀`), and all-`L^q` integrability (`q < ∞`)
of weak solutions on `Sᵐ` (`2 ≤ m`, `1 < p`, `(m - 2) * p < m + 2`), together with stereographic
`L^q` pullback bounds on Euclidean balls.

## Main declarations

* `TauCeti.Yamabe.exists_minimizer_subcritical_sphere`
* `TauCeti.Yamabe.memLp_forall_of_subcritical_weak_pde_sphere`
* `TauCeti.Yamabe.map_restrict_ball_equatorialStereoInv_le`,
  `TauCeti.Yamabe.memLp_comp_equatorialStereoInv_ball`
-/

public section

noncomputable section

open Bundle Filter InnerProductSpace MeasureTheory Metric Module Set
open TopologicalSpace TauCeti.Manifold TauCeti.PDE
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal Topology

namespace TauCeti.Yamabe

/-! ### Section 1: Subcritical Compactness and Variational Minimization (`2 ≤ m`) -/

/-- Uniform `L^r(S²)` bound on `H¹`-bounded sets in dimension `n = 2` via Trudinger's inequality. -/
private theorem exists_bound_eLpNorm_dim_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fact (finrank ℝ E = 2 + 1)] {r : ℝ} (hr : 1 ≤ r) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : SobolevH1 (𝓡 2) (sphere (0 : E) 1), ‖w‖ ≤ R →
      MemLp (SobolevH1.toLp w) (ENNReal.ofReal r) (riemannianVolume (𝓡 2) (sphere (0 : E) 1)) ∧
      (eLpNorm (SobolevH1.toLp w) (ENNReal.ofReal r)
        (riemannianVolume (𝓡 2) (sphere (0 : E) 1))).toReal ≤ C := by
  have := nonempty_unitSphere 2 E
  set μ := riemannianVolume (𝓡 2) (sphere (0 : E) 1)
  obtain ⟨A, hA, C₀, hC₀⟩ := SobolevH1.exists_lintegral_exp_mul_le
    (I := 𝓡 2) (M := sphere (0 : E) 1) (finrank_euclideanSpace_fin (n := 2))
  set m : ℕ := Nat.ceil r
  have hm_ge : r ≤ (m : ℝ) := Nat.le_ceil r
  have hr0 : 0 < r := by linarith
  set B : ℝ := riemannianTotalVolume (𝓡 2) (sphere (0 : E) 1) +
    (Nat.factorial m : ℝ) * (2 * (C₀ : ℝ) * Real.exp (A * (1 + max R 0) ^ 2))
  have hB0 : 0 ≤ B := add_nonneg riemannianTotalVolume_pos.le (by positivity)
  refine ⟨B ^ (1 / r), by positivity, fun w hwR ↦ ?_⟩
  have hle_exp (t : ℝ) : |t| ^ r ≤ 1 + (Nat.factorial m : ℝ) * (Real.exp t + Real.exp (-t)) := by
    have hpow : |t| ^ r ≤ 1 + |t| ^ m := by
      rcases le_or_gt |t| 1 with ht1 | ht1
      · linarith [pow_nonneg (abs_nonneg t) m, Real.rpow_le_one (abs_nonneg t) ht1 hr0.le]
      · have h1 := Real.rpow_le_rpow_of_exponent_le ht1.le hm_ge
        rw [Real.rpow_natCast] at h1; linarith
    have hfac : |t| ^ m ≤ (Nat.factorial m : ℝ) * Real.exp |t| := by
      have hdiv := Real.pow_div_factorial_le_exp |t| (abs_nonneg t) m
      rwa [div_le_iff₀ (by positivity : (0 : ℝ) < Nat.factorial m), mul_comm] at hdiv
    have hexp : Real.exp |t| ≤ Real.exp t + Real.exp (-t) := by
      rcases abs_choice t with h | h <;> rw [h]
      · linarith [Real.exp_pos (-t)]
      · linarith [Real.exp_pos t]
    have : (0 : ℝ) ≤ Nat.factorial m := by positivity
    nlinarith
  have hlint_le : ∫⁻ x, ENNReal.ofReal (|SobolevH1.toLp w x| ^ r) ∂μ ≤ ENNReal.ofReal B := by
    have h_ae (t : ℝ) : ∫⁻ x, ENNReal.ofReal (Real.exp (t * SobolevH1.toLp w x)) ∂μ ≤
        (C₀ : ℝ≥0∞) * ENNReal.ofReal (Real.exp (A * t ^ 2 * (1 + max R 0) ^ 2)) := by
      refine (hC₀ w t).trans (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.2 ?_)) zero_le)
      have h2 : (1 + ‖w‖) ^ 2 ≤ (1 + max R 0) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith [le_max_left R 0]) 2
      gcongr
    have hpos_int : ∫⁻ x, ENNReal.ofReal (Real.exp (SobolevH1.toLp w x)) ∂μ ≤
        (C₀ : ℝ≥0∞) * ENNReal.ofReal (Real.exp (A * (1 + max R 0) ^ 2)) := by
      simpa only [one_mul, one_pow, mul_one] using h_ae 1
    have hneg_int : ∫⁻ x, ENNReal.ofReal (Real.exp (-SobolevH1.toLp w x)) ∂μ ≤
        (C₀ : ℝ≥0∞) * ENNReal.ofReal (Real.exp (A * (1 + max R 0) ^ 2)) := by
      simpa only [neg_one_mul, neg_sq, one_pow, mul_one] using h_ae (-1)
    have hm1 : AEMeasurable (fun x ↦ ENNReal.ofReal (Real.exp (SobolevH1.toLp w x))) μ :=
      (Lp.aestronglyMeasurable _).aemeasurable.exp.ennreal_ofReal
    have hm2 : AEMeasurable (fun x ↦ ENNReal.ofReal (Real.exp (-SobolevH1.toLp w x))) μ :=
      (Lp.aestronglyMeasurable _).aemeasurable.neg.exp.ennreal_ofReal
    refine (lintegral_mono (g := fun x ↦ ENNReal.ofReal (1 : ℝ) +
        ENNReal.ofReal (Nat.factorial m : ℝ) *
          (ENNReal.ofReal (Real.exp (SobolevH1.toLp w x)) +
            ENNReal.ofReal (Real.exp (-SobolevH1.toLp w x)))) fun x ↦ ?_).trans ?_
    · dsimp only
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add zero_le_one (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hle_exp _)
    · have hm12 : AEMeasurable (fun x ↦ ENNReal.ofReal (Real.exp (SobolevH1.toLp w x)) +
          ENNReal.ofReal (Real.exp (-SobolevH1.toLp w x))) μ := hm1.add hm2
      rw [lintegral_add_left measurable_const, lintegral_const_mul'' _ hm12,
        lintegral_add_left' hm1, lintegral_const,
        ENNReal.ofReal_one, one_mul, ← ofReal_riemannianTotalVolume]
      have hsum : ∫⁻ x, ENNReal.ofReal (Real.exp (SobolevH1.toLp w x)) ∂μ +
            ∫⁻ x, ENNReal.ofReal (Real.exp (-SobolevH1.toLp w x)) ∂μ ≤
          2 * ((C₀ : ℝ≥0∞) * ENNReal.ofReal (Real.exp (A * (1 + max R 0) ^ 2))) := by
        rw [two_mul]; exact add_le_add hpos_int hneg_int
      refine (add_le_add_right (mul_le_mul_of_nonneg_left hsum zero_le) _).trans_eq ?_
      dsimp only [B]
      rw [ENNReal.ofReal_add riemannianTotalVolume_pos.le (by positivity),
        ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (mul_nonneg zero_le_two (NNReal.coe_nonneg C₀)),
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat,
        mul_assoc (2 : ℝ≥0∞)]
  have hqp : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr0).ne'
  have heq : (∫⁻ x, ‖SobolevH1.toLp w x‖ₑ ^ r ∂μ) =
      ∫⁻ x, ENNReal.ofReal (|SobolevH1.toLp w x| ^ r) ∂μ := lintegral_congr fun x ↦ by
    rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le]
  have hmem : MemLp (SobolevH1.toLp w) (ENNReal.ofReal r) μ := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hqp ENNReal.ofReal_ne_top
      (Lp.aestronglyMeasurable _), ENNReal.toReal_ofReal hr0.le, heq]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (hlint_le.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hmem, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqp ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable _),
    ENNReal.toReal_ofReal hr0.le, heq]
  have hrpow : (∫⁻ x, ENNReal.ofReal (|SobolevH1.toLp w x| ^ r) ∂μ) ^ (1 / r) ≤
      ENNReal.ofReal (B ^ (1 / r)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hB0 (by positivity)]
    exact ENNReal.rpow_le_rpow hlint_le (by positivity)
  exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hrpow).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Subcritical `L^{p+2}` Sobolev bound on `H¹(S²)` via Trudinger's inequality. -/
private theorem exists_subcritical_sobolev_bound_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fact (finrank ℝ E = 2 + 1)] {p : ℝ} (hp1 : 1 < p) :
    ∃ r C : ℝ, max (p + 1) 2 < r ∧ 0 < C ∧
      (∀ v : SobolevH1 (𝓡 2) (sphere (0 : E) 1),
        MemLp (SobolevH1.toLp v) (ENNReal.ofReal r) (riemannianVolume (𝓡 2) (sphere (0 : E) 1)) ∧
          (∫ x, |SobolevH1.toLp v x| ^ r ∂riemannianVolume (𝓡 2) (sphere (0 : E) 1)) ^ (2 / r) ≤
            C * (∫ x, (SobolevH1.toLp v x) ^ 2 ∂riemannianVolume (𝓡 2) (sphere (0 : E) 1) +
              SobolevH1.dirichletForm v v)) ∧
      (∀ R : ℝ, 0 ≤ R → ∀ v : SobolevH1 (𝓡 2) (sphere (0 : E) 1), ‖v‖ ≤ R →
        (eLpNorm (SobolevH1.toLp v) (ENNReal.ofReal r)
          (riemannianVolume (𝓡 2) (sphere (0 : E) 1))).toReal ≤ Real.sqrt C * R) := by
  set μ := riemannianVolume (𝓡 2) (sphere (0 : E) 1)
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_bound_eLpNorm_dim_two (E := E) (by linarith : 1 ≤ p + 2) 1
  have hr0 : 0 < p + 2 := by linarith
  have hscale (v : SobolevH1 (𝓡 2) (sphere (0 : E) 1)) :
      MemLp (SobolevH1.toLp v) (ENNReal.ofReal (p + 2)) μ ∧
        (eLpNorm (SobolevH1.toLp v) (ENNReal.ofReal (p + 2)) μ).toReal ≤ (C₁ + 1) * ‖v‖ := by
    by_cases hv0 : v = 0
    · subst hv0
      refine ⟨(MemLp.zero : MemLp (0 : sphere (0 : E) 1 → ℝ) _ _).ae_eq
        (by rw [map_zero]; exact (Lp.coeFn_zero ℝ 2 μ).symm), ?_⟩
      rw [map_zero, eLpNorm_congr_ae (Lp.coeFn_zero ℝ 2 μ), eLpNorm_zero, ENNReal.toReal_zero,
        norm_zero, mul_zero]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let w : SobolevH1 (𝓡 2) (sphere (0 : E) 1) := ‖v‖⁻¹ • v
      obtain ⟨hwm, hwe⟩ := hC₁ w (by simp [w, norm_smul, hnv.ne'])
      have hv_ae : ‖v‖ • (SobolevH1.toLp w : sphere (0 : E) 1 → ℝ) =ᵐ[μ] SobolevH1.toLp v := by
        rw [show SobolevH1.toLp v = ‖v‖ • SobolevH1.toLp w from by
          rw [← map_smul, show ‖v‖ • w = v from smul_inv_smul₀ hnv.ne' v]]
        exact (Lp.coeFn_smul ‖v‖ (SobolevH1.toLp w)).symm
      refine ⟨(hwm.const_smul ‖v‖).ae_eq hv_ae, ?_⟩
      rw [← eLpNorm_congr_ae hv_ae, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg hnv.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal hnv.le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hwe.trans (by linarith)) hnv.le
  refine ⟨p + 2, (C₁ + 1) ^ 2, max_lt (by linarith) (by linarith), by positivity, fun v ↦ ?_,
    fun R _ v hvR ↦ (hscale v).2.trans
      (by rw [Real.sqrt_sq (by linarith)]; exact mul_le_mul_of_nonneg_left hvR (by linarith))⟩
  obtain ⟨hvm, hve⟩ := hscale v
  refine ⟨hvm, ?_⟩
  have heLp := hvm.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hr0).ne'
    ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr0.le] at heLp
  have hnn : 0 ≤ ∫ x, |SobolevH1.toLp v x| ^ (p + 2) ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have htoReal : (eLpNorm (SobolevH1.toLp v) (ENNReal.ofReal (p + 2)) μ).toReal =
      (∫ x, |SobolevH1.toLp v x| ^ (p + 2) ∂μ) ^ (p + 2)⁻¹ := by
    rw [heLp, ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)]
    exact congrArg (· ^ (p + 2)⁻¹)
      (integral_congr_ae (.of_forall fun _ ↦ by simp only [Real.norm_eq_abs]))
  rw [htoReal] at hve
  have hL2 : ‖SobolevH1.toLp v‖ ^ 2 = ∫ x, (SobolevH1.toLp v x) ^ 2 ∂μ := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (SobolevH1.toLp v)]
    exact integral_congr_ae (.of_forall fun _ ↦ by simp only [Real.norm_eq_abs, sq_abs])
  calc (∫ x, |SobolevH1.toLp v x| ^ (p + 2) ∂μ) ^ (2 / (p + 2))
      = ((∫ x, |SobolevH1.toLp v x| ^ (p + 2) ∂μ) ^ (p + 2)⁻¹) ^ 2 := by
          rw [← Real.rpow_two, ← Real.rpow_mul hnn]; congr 1; ring
    _ ≤ ((C₁ + 1) * ‖v‖) ^ 2 := pow_le_pow_left₀ (Real.rpow_nonneg hnn _) hve 2
    _ = (C₁ + 1) ^ 2 * (∫ x, (SobolevH1.toLp v x) ^ 2 ∂μ + SobolevH1.dirichletForm v v) := by
        rw [mul_pow, SobolevH1.norm_sq_eq_dirichletForm_add, hL2]; ring

/-- Unified subcritical `L^r` (`r > max (p + 1) 2`) Sobolev bound on `H¹(Sⁿ)` for `2 ≤ n` and
`(n - 2 : ℝ) * p < n + 2`. -/
private theorem exists_subcritical_sobolev_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} [Fact (finrank ℝ E = n + 1)] (hn : 2 ≤ n) {p : ℝ} (hp1 : 1 < p)
    (hp_sub : (n - 2 : ℝ) * p < n + 2) :
    ∃ r C : ℝ, max (p + 1) 2 < r ∧ 0 < C ∧
      (∀ v : SobolevH1 (𝓡 n) (sphere (0 : E) 1),
        MemLp (SobolevH1.toLp v) (ENNReal.ofReal r) (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ∧
          (∫ x, |SobolevH1.toLp v x| ^ r ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ^ (2 / r) ≤
            C * (∫ x, (SobolevH1.toLp v x) ^ 2 ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) +
              SobolevH1.dirichletForm v v)) ∧
      (∀ R : ℝ, 0 ≤ R → ∀ v : SobolevH1 (𝓡 n) (sphere (0 : E) 1), ‖v‖ ≤ R →
        (eLpNorm (SobolevH1.toLp v) (ENNReal.ofReal r)
          (riemannianVolume (𝓡 n) (sphere (0 : E) 1))).toReal ≤ Real.sqrt C * R) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact exists_subcritical_sobolev_bound_two hp1
  · let μ := riemannianVolume (𝓡 n) (sphere (0 : E) 1)
    let r := criticalExponent n
    have hn2p : 0 < (n : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast hn2)
    have hrp : max (p + 1) 2 < r := max_lt
      (by dsimp only [r]; rw [criticalExponent_def, lt_div_iff₀ hn2p]; nlinarith)
      (two_lt_criticalExponent hn2)
    let α : ℝ := ((n : ℝ) * (n - 2) / 4) * roundSphereVolume n ^ (2 / (n : ℝ))
    have hα : 0 < α := by have := roundSphereVolume_pos n; positivity
    let C : ℝ := α⁻¹ * max 1 ((n : ℝ) * (n - 2) / 4)
    refine ⟨r, C, hrp, by positivity, fun v ↦ ⟨memLp_criticalExponent_toLp_sphere hn2 v, ?_⟩,
      fun R _ v hvR ↦ ?_⟩
    · have hle : α * (∫ x, |SobolevH1.toLp v x| ^ r ∂μ) ^ (2 / r) ≤
          max 1 ((n : ℝ) * (n - 2) / 4) * (∫ x, (SobolevH1.toLp v x) ^ 2 ∂μ +
            SobolevH1.dirichletForm v v) := by
        refine (sharpSobolev_sphere_H1_volume hn2 v).trans ?_
        rw [mul_add]
        linarith [le_mul_of_one_le_left (SobolevH1.dirichletForm_self_nonneg v)
          (le_max_left 1 ((n : ℝ) * (n - 2) / 4)),
          mul_le_mul_of_nonneg_right (le_max_right 1 ((n : ℝ) * (n - 2) / 4))
            (integral_nonneg (μ := μ) fun x ↦ sq_nonneg (SobolevH1.toLp v x))]
      rw [show C * (∫ x, (SobolevH1.toLp v x) ^ 2 ∂μ + SobolevH1.dirichletForm v v) =
          α⁻¹ * (max 1 ((n : ℝ) * (n - 2) / 4) * (∫ x, (SobolevH1.toLp v x) ^ 2 ∂μ +
            SobolevH1.dirichletForm v v)) from by dsimp only [C]; ring]
      rwa [← div_eq_inv_mul, le_div_iff₀' hα]
    · have hsub := eLpNorm_criticalExponent_toLp_sub_le hn2 v 0
      rw [map_zero, sub_zero] at hsub
      have hae0 : (fun x ↦ SobolevH1.toLp v x - (0 : Lp ℝ 2 μ) x) =ᵐ[μ] SobolevH1.toLp v :=
        (Lp.coeFn_zero ℝ 2 μ).mono fun x hx ↦ by
          dsimp only; rw [show (0 : Lp ℝ 2 μ) x = 0 from hx, sub_zero]
      rw [eLpNorm_congr_ae hae0] at hsub
      exact hsub.trans (mul_le_mul_of_nonneg_left hvR (Real.sqrt_nonneg _))

/-- Strong `L²` convergence combined with uniform `L^r` (`2 < q < r`) bounds implies strong `L^q`
norm convergence by Hölder interpolation. -/
private theorem tendsto_integral_abs_rpow_of_tendsto_L2_of_bounded {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {q r M : ℝ} (hq : 2 < q) (hqr : q < r) (hM : 0 ≤ M)
    {f : ℕ → α → ℝ} {f₀ : α → ℝ}
    (hf_mem : ∀ k, MemLp (f k) (ENNReal.ofReal r) μ) (hf₀_mem : MemLp f₀ (ENNReal.ofReal r) μ)
    (hf_L2 : ∀ k, MemLp (f k) 2 μ) (hf₀_L2 : MemLp f₀ 2 μ)
    (hf_bdd : ∀ k, (eLpNorm (f k) (ENNReal.ofReal r) μ).toReal ≤ M)
    (htend2 : Tendsto (fun k ↦ (eLpNorm (fun x ↦ f k x - f₀ x) 2 μ).toReal) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x, |f k x| ^ q ∂μ) atTop (𝓝 (∫ x, |f₀ x| ^ q ∂μ)) := by
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  have hq1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.2 (by linarith)
  have hqr_le : ENNReal.ofReal q ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hqr.le
  have hq_ne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  have hr_ne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr0).ne'
  set θ : ℝ := (q⁻¹ - r⁻¹) / ((2 : ℝ)⁻¹ - r⁻¹)
  have hden_pos : (0 : ℝ) < (2 : ℝ)⁻¹ - r⁻¹ :=
    sub_pos.2 (inv_strictAnti₀ two_pos (by linarith : 2 < r))
  have hθ0 : 0 < θ := div_pos (sub_pos.2 (inv_strictAnti₀ hq0 hqr)) hden_pos
  have hθ1 : θ < 1 := (div_lt_one hden_pos).2 (by linarith [inv_strictAnti₀ two_pos hq])
  set P₁ : ℝ := 2 / (θ * q)
  set P₂ : ℝ := r / ((1 - θ) * q)
  have hP₁ : 1 < P₁ := by
    rw [one_lt_div (mul_pos hθ0 hq0)]
    have hθq : θ * q = 2 * (1 - q / r) / (1 - 2 / r) := by
      dsimp only [θ]; field_simp [hq0.ne', hr0.ne']
    have h2r : 2 / r < 1 := (div_lt_one hr0).2 (by linarith)
    have hdiv : 2 / r < q / r := div_lt_div_of_pos_right hq hr0
    rw [hθq, div_lt_iff₀ (by linarith)]; linarith
  have hconj : P₁.HolderConjugate P₂ := Real.holderConjugate_iff.2 ⟨hP₁, by
    have h1 : P₁⁻¹ + P₂⁻¹ = θ * q / 2 + (1 - θ) * q / r := by
      dsimp only [P₁, P₂]; rw [inv_div, inv_div]
    have h2 : θ * ((2 : ℝ)⁻¹ - r⁻¹) = q⁻¹ - r⁻¹ := div_mul_cancel₀ _ hden_pos.ne'
    calc P₁⁻¹ + P₂⁻¹ = q * (θ * ((2 : ℝ)⁻¹ - r⁻¹) + r⁻¹) := by rw [h1]; ring
      _ = q * q⁻¹ := by rw [h2]; ring
      _ = 1 := mul_inv_cancel₀ hq0.ne'⟩
  have htoReal_eq (h : α → ℝ) {s : ℝ} (hs0 : 0 < s) (hs_ne : ENNReal.ofReal s ≠ 0)
      (hm : MemLp h (ENNReal.ofReal s) μ) :
      (∫ x, |h x| ^ s ∂μ) ^ (1 / s) = (eLpNorm h (ENNReal.ofReal s) μ).toReal := by
    have he := hm.eLpNorm_eq_integral_rpow_norm hs_ne ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hs0.le] at he
    rw [he, ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)]
    simp only [Real.norm_eq_abs, one_div]
  have hdiff_tend : Tendsto (fun k ↦ (eLpNorm (fun x ↦ f k x - f₀ x) (ENNReal.ofReal q) μ).toReal)
      atTop (𝓝 0) := by
    set M₀ : ℝ := M + (eLpNorm f₀ (ENNReal.ofReal r) μ).toReal
    have hM₀ : 0 ≤ M₀ := add_nonneg hM ENNReal.toReal_nonneg
    have hbound (k : ℕ) : (eLpNorm (fun x ↦ f k x - f₀ x) (ENNReal.ofReal q) μ).toReal ≤
        ((eLpNorm (fun x ↦ f k x - f₀ x) 2 μ).toReal) ^ θ * M₀ ^ (1 - θ) := by
      set g : α → ℝ := fun x ↦ f k x - f₀ x
      have hg2 : MemLp g 2 μ := (hf_L2 k).sub hf₀_L2
      have hgr : MemLp g (ENNReal.ofReal r) μ := (hf_mem k).sub hf₀_mem
      have hgq : MemLp g (ENNReal.ofReal q) μ := hgr.mono_exponent hqr_le
      have hg_r_le : (eLpNorm g (ENNReal.ofReal r) μ).toReal ≤ M₀ := by
        have htri : eLpNorm g (ENNReal.ofReal r) μ ≤
            eLpNorm (f k) (ENNReal.ofReal r) μ + eLpNorm f₀ (ENNReal.ofReal r) μ :=
          eLpNorm_sub_le (f := f k) (g := f₀) (ENNReal.one_le_ofReal.2 (by linarith))
        have htr := ENNReal.toReal_mono
          (ENNReal.add_ne_top.2 ⟨(hf_mem k).eLpNorm_ne_top, hf₀_mem.eLpNorm_ne_top⟩) htri
        rw [ENNReal.toReal_add (hf_mem k).eLpNorm_ne_top hf₀_mem.eLpNorm_ne_top] at htr
        exact htr.trans (add_le_add (hf_bdd k) le_rfl)
      let g₁ : α → ℝ := fun x ↦ |g x| ^ (θ * q)
      let g₂ : α → ℝ := fun x ↦ |g x| ^ ((1 - θ) * q)
      have hg₁_mem : MemLp g₁ (ENNReal.ofReal P₁) μ := by
        rw [memLp_iff]
        have heq := eLpNorm_norm_rpow g hg2.aestronglyMeasurable (mul_pos hθ0 hq0)
          (p := ENNReal.ofReal P₁) (μ := μ)
        have hprod : ENNReal.ofReal P₁ * ENNReal.ofReal (θ * q) = 2 := by
          rw [← ENNReal.ofReal_mul (by positivity), show P₁ * (θ * q) = 2 by
            dsimp only [P₁]; field_simp [(mul_pos hθ0 hq0).ne']]
          norm_num
        rw [hprod] at heq
        exact lt_of_eq_of_lt (by congr 1)
          (heq.trans_lt (ENNReal.rpow_lt_top_of_nonneg (mul_pos hθ0 hq0).le hg2.eLpNorm_ne_top))
      have hg₂_mem : MemLp g₂ (ENNReal.ofReal P₂) μ := by
        rw [memLp_iff]
        have heq := eLpNorm_norm_rpow g hgr.aestronglyMeasurable (mul_pos (sub_pos.2 hθ1) hq0)
          (p := ENNReal.ofReal P₂) (μ := μ)
        have hprod : ENNReal.ofReal P₂ * ENNReal.ofReal ((1 - θ) * q) = ENNReal.ofReal r := by
          rw [← ENNReal.ofReal_mul (by positivity), show P₂ * ((1 - θ) * q) = r by
            dsimp only [P₂]; field_simp [(mul_pos (sub_pos.2 hθ1) hq0).ne']]
        rw [hprod] at heq
        exact lt_of_eq_of_lt (by congr 1) (heq.trans_lt (ENNReal.rpow_lt_top_of_nonneg
          (mul_pos (sub_pos.2 hθ1) hq0).le hgr.eLpNorm_ne_top))
      have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
        (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hg₁_mem hg₂_mem
      have hmul_eq : (fun x ↦ g₁ x * g₂ x) = fun x ↦ |g x| ^ q := funext fun x ↦ by
        dsimp only [g₁, g₂]; rw [← Real.rpow_add' (abs_nonneg _) (by positivity)]; congr 1; ring
      have hg1_pow : (fun x ↦ g₁ x ^ P₁) = fun x ↦ |g x| ^ 2 := funext fun x ↦ by
        dsimp only [g₁]; rw [← Real.rpow_mul (abs_nonneg _),
          show θ * q * P₁ = 2 by dsimp only [P₁]; field_simp [(mul_pos hθ0 hq0).ne'], Real.rpow_two]
      have hg2_pow : (fun x ↦ g₂ x ^ P₂) = fun x ↦ |g x| ^ r := funext fun x ↦ by
        dsimp only [g₂]; rw [← Real.rpow_mul (abs_nonneg _),
          show (1 - θ) * q * P₂ = r by
            dsimp only [P₂]; field_simp [(mul_pos (sub_pos.2 hθ1) hq0).ne']]
      rw [hmul_eq, hg1_pow, hg2_pow] at hhold
      have hLq_int : (eLpNorm g (ENNReal.ofReal q) μ).toReal ^ q = ∫ x, |g x| ^ q ∂μ := by
        rw [← htoReal_eq g hq0 hq_ne hgq,
          ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          one_div_mul_cancel hq0.ne', Real.rpow_one]
      have hL2_int : (∫ x, |g x| ^ 2 ∂μ) ^ (1 / P₁) = ((eLpNorm g 2 μ).toReal) ^ (θ * q) := by
        have h1 : (∫ x, |g x| ^ 2 ∂μ) ^ (1 / (2 : ℝ)) = (eLpNorm g 2 μ).toReal := by
          simpa only [Real.rpow_two, ENNReal.ofReal_ofNat] using
            htoReal_eq g two_pos (by norm_num) (by simpa using hg2)
        rw [← h1, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
        congr 1; dsimp only [P₁]; field_simp
      have hLr_int : (∫ x, |g x| ^ r ∂μ) ^ (1 / P₂) =
          ((eLpNorm g (ENNReal.ofReal r) μ).toReal) ^ ((1 - θ) * q) := by
        rw [← htoReal_eq g hr0 hr_ne hgr,
          ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
        congr 1; dsimp only [P₂]; field_simp
      rw [← hLq_int, hL2_int, hLr_int] at hhold
      refine (Real.rpow_le_rpow_iff ENNReal.toReal_nonneg (mul_nonneg (Real.rpow_nonneg
        ENNReal.toReal_nonneg _) (Real.rpow_nonneg hM₀ _)) hq0).1 ?_
      rw [Real.mul_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg hM₀ _),
        ← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_mul hM₀]
      exact hhold.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg
        hg_r_le (mul_nonneg (sub_nonneg.2 hθ1.le) hq0.le))
        (Real.rpow_nonneg ENNReal.toReal_nonneg _))
    have htop_lim : Tendsto (fun k ↦
        ((eLpNorm (fun x ↦ f k x - f₀ x) 2 μ).toReal) ^ θ * M₀ ^ (1 - θ)) atTop (𝓝 0) := by
      have h1 := ((Real.continuous_rpow_const hθ0.le).tendsto 0).comp htend2
      simp only [Function.comp_def, Real.zero_rpow hθ0.ne'] at h1
      simpa only [zero_mul] using h1.mul_const (M₀ ^ (1 - θ))
    exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) hbound htop_lim
  have hnorm_lim : Tendsto (fun k ↦ (eLpNorm (f k) (ENNReal.ofReal q) μ).toReal) atTop
      (𝓝 ((eLpNorm f₀ (ENNReal.ofReal q) μ).toReal)) := by
    have htri (k : ℕ) : |(eLpNorm (f k) (ENNReal.ofReal q) μ).toReal -
        (eLpNorm f₀ (ENNReal.ofReal q) μ).toReal| ≤
        (eLpNorm (fun x ↦ f k x - f₀ x) (ENNReal.ofReal q) μ).toReal := by
      have hfk : MemLp (f k) (ENNReal.ofReal q) μ := (hf_mem k).mono_exponent hqr_le
      have hf0q : MemLp f₀ (ENNReal.ofReal q) μ := hf₀_mem.mono_exponent hqr_le
      have hsub_q : MemLp (fun x ↦ f k x - f₀ x) (ENNReal.ofReal q) μ := hfk.sub hf0q
      have h1 : eLpNorm (f k) (ENNReal.ofReal q) μ ≤
          eLpNorm f₀ (ENNReal.ofReal q) μ +
            eLpNorm (fun x ↦ f k x - f₀ x) (ENNReal.ofReal q) μ := by
        conv_lhs => rw [show f k = f₀ + fun x ↦ f k x - f₀ x from funext fun _ ↦ by dsimp; ring]
        exact eLpNorm_add_le hq1
      have h2 : eLpNorm f₀ (ENNReal.ofReal q) μ ≤
          eLpNorm (f k) (ENNReal.ofReal q) μ +
            eLpNorm (fun x ↦ f k x - f₀ x) (ENNReal.ofReal q) μ := by
        conv_lhs => rw [show f₀ = f k - fun x ↦ f k x - f₀ x from funext fun _ ↦ by dsimp; ring]
        exact eLpNorm_sub_le hq1
      have h1r := ENNReal.toReal_mono
        (ENNReal.add_ne_top.2 ⟨hf0q.eLpNorm_ne_top, hsub_q.eLpNorm_ne_top⟩) h1
      have h2r := ENNReal.toReal_mono
        (ENNReal.add_ne_top.2 ⟨hfk.eLpNorm_ne_top, hsub_q.eLpNorm_ne_top⟩) h2
      rw [ENNReal.toReal_add hf0q.eLpNorm_ne_top hsub_q.eLpNorm_ne_top] at h1r
      rw [ENNReal.toReal_add hfk.eLpNorm_ne_top hsub_q.eLpNorm_ne_top] at h2r
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hdiff_tend) ε hε
    refine ⟨N, fun k hk ↦ (Real.dist_eq _ _).trans_lt ((htri k).trans_lt ?_)⟩
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] using hN k hk
  have hpow_lim := ((Real.continuous_rpow_const hq0.le).tendsto _).comp hnorm_lim
  refine (hpow_lim.congr' (.of_forall fun k ↦ ?_)).trans_eq ?_
  · dsimp only [Function.comp_def]
    rw [← htoReal_eq (f k) hq0 hq_ne ((hf_mem k).mono_exponent hqr_le),
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel hq0.ne', Real.rpow_one]
  · rw [← htoReal_eq f₀ hq0 hq_ne (hf₀_mem.mono_exponent hqr_le),
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel hq0.ne', Real.rpow_one]

/-- Derivative of `t ↦ ∫ |toLp u + t * toLp φ| ^ (p + 1)` at `t = 0` for `u ≥ 0` a.e. -/
private theorem hasDerivAt_integral_abs_rpow_add_smul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ} (hp1 : 1 < p) {f g : α → ℝ}
    (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) (hf : MemLp f (ENNReal.ofReal (p + 1)) μ)
    (hg : MemLp g (ENNReal.ofReal (p + 1)) μ) :
    HasDerivAt (fun t : ℝ ↦ ∫ x, |f x + t * g x| ^ (p + 1) ∂μ)
      ((p + 1) * ∫ x, (f x) ^ p * g x ∂μ) 0 := by
  have hp0 : 0 < p + 1 := by linarith
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < (p + 1) / p := div_pos hp0 hp_pos
  have htriple :
      ENNReal.HolderTriple (ENNReal.ofReal ((p + 1) / p)) (ENNReal.ofReal (p + 1)) 1 := ⟨by
    rw [inv_one, ← ENNReal.ofReal_inv_of_pos hq_pos, ← ENNReal.ofReal_inv_of_pos hp0,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hq_pos.le) (inv_nonneg.mpr hp0.le),
      show ((p + 1) / p)⁻¹ + (p + 1)⁻¹ = 1 by field_simp [hp_pos.ne', hp0.ne'], ENNReal.ofReal_one]⟩
  have hdom_mem1 : MemLp (fun x ↦ (|f x| + |g x|) ^ p) (ENNReal.ofReal ((p + 1) / p)) μ := by
    have hsum : MemLp (fun x ↦ |f x| + |g x|) (ENNReal.ofReal (p + 1)) μ := hf.abs.add hg.abs
    rw [← integrable_norm_rpow_iff
      ((hsum.aestronglyMeasurable.aemeasurable.pow_const p).aestronglyMeasurable)
      (ENNReal.ofReal_pos.2 hq_pos).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq_pos.le]
    have hi := hsum.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at hi
    refine hi.congr (.of_forall fun x ↦ ?_)
    have hnn : 0 ≤ |f x| + |g x| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    dsimp only
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn _), Real.norm_of_nonneg hnn,
      ← Real.rpow_mul hnn, mul_div_cancel₀ _ hp_pos.ne']
  have hdom : Integrable (fun x ↦ (p + 1) * (|f x| + |g x|) ^ p * |g x|) μ :=
    ((hdom_mem1.integrable_mul hg.abs).const_mul (p + 1)).congr (.of_forall fun x ↦ by
      simp only [Pi.abs_apply, Pi.mul_apply]; ring)
  let F (t : ℝ) (x : α) : ℝ := |f x + t * g x| ^ (p + 1)
  have hF_meas (t : ℝ) : AEStronglyMeasurable (F t) μ :=
    (((hf.aestronglyMeasurable.add
      (hg.aestronglyMeasurable.const_smul t)).norm.aemeasurable.pow_const
        (p + 1)).aestronglyMeasurable)
  have hF_int (t : ℝ) : Integrable (F t) μ := by
    have hi := (hf.add (hg.const_smul t)).integrable_norm_rpow
      (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at hi
    exact hi.congr (.of_forall fun x ↦ by
      simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs])
  let F' (t : ℝ) (x : α) : ℝ := (p + 1) * |f x + t * g x| ^ (p - 1) * (f x + t * g x) * g x
  have hder_ae : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (fun s ↦ F s x) (F' t x) t := by
    refine .of_forall fun x t _ ↦ ?_
    have h1 : HasDerivAt (fun s : ℝ ↦ f x + s * g x) (g x) t := by
      simpa using ((hasDerivAt_id t).mul_const (g x)).const_add (f x)
    have hbase : HasDerivAt (fun s : ℝ ↦ (f x + s * g x) ^ 2) (2 * (f x + t * g x) * g x) t := by
      simpa [mul_assoc] using h1.fun_pow 2
    have hcomp := (Real.hasDerivAt_rpow_const
      (Or.inr (by linarith : 1 ≤ (p + 1) / 2))).comp t hbase
    have hfn : (fun s : ℝ ↦ ((f x + s * g x) ^ 2) ^ ((p + 1) / 2)) = fun s ↦ F s x :=
      funext fun s ↦ by
        dsimp only [F]; rw [← Real.sqrt_sq_eq_abs, Real.sqrt_eq_rpow,
          ← Real.rpow_mul (sq_nonneg _)]; congr 1; ring
    change HasDerivAt (fun s ↦ ((f x + s * g x) ^ 2) ^ ((p + 1) / 2)) _ t at hcomp
    rw [hfn] at hcomp
    refine hcomp.congr_deriv ?_
    dsimp only [F']
    rw [← Real.sqrt_sq_eq_abs, Real.sqrt_eq_rpow, ← Real.rpow_mul (sq_nonneg _),
      show (1 / 2 : ℝ) * (p - 1) = (p + 1) / 2 - 1 by ring]; ring
  have hbound : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      ‖F' t x‖ ≤ (p + 1) * (|f x| + |g x|) ^ p * |g x| := by
    refine .of_forall fun x t ht ↦ ?_
    have ht1 : |t| ≤ 1 := (mem_ball_zero_iff.1 ht).le.trans (by norm_num)
    have htri : |f x + t * g x| ≤ |f x| + |g x| :=
      (abs_add_le _ _).trans (by rw [abs_mul]; nlinarith [abs_nonneg (g x)])
    have hp_abs : |f x + t * g x| ^ (p - 1) * |f x + t * g x| = |f x + t * g x| ^ p := by
      rcases eq_or_lt_of_le (abs_nonneg (f x + t * g x)) with hz | hpos
      · rw [← hz, mul_zero, Real.zero_rpow (by linarith)]
      · rw [← Real.rpow_add_one hpos.ne' (p - 1)]; congr 1; ring
    dsimp only [F']
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Real.norm_eq_abs,
      Real.norm_eq_abs, mul_assoc (p + 1), hp_abs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) htri (by linarith)) (by positivity)) (abs_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' 0) μ := by
    rw [← show (fun x ↦ (p + 1) * ‖f x‖ ^ (p - 1) * f x * g x) = F' 0 from funext fun x ↦ by
      simp only [F', zero_mul, add_zero, Real.norm_eq_abs]]
    exact (((hf.aestronglyMeasurable.norm.aemeasurable.pow_const
      (p - 1)).aestronglyMeasurable.const_mul (p + 1)).mul hf.aestronglyMeasurable).mul
      hg.aestronglyMeasurable
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (Metric.ball_mem_nhds 0 zero_lt_one) (.of_forall hF_meas) (hF_int 0)
    hF'_meas hbound hdom hder_ae).2
  have heq_int : ∫ x, F' 0 x ∂μ = (p + 1) * ∫ x, (f x) ^ p * g x ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hf0.mono fun x hx ↦ ?_)
    dsimp only [F']; rw [zero_mul, add_zero, abs_of_nonneg hx]
    rcases eq_or_lt_of_le hx with hx0 | hx_pos
    · rw [← hx0, mul_zero, zero_mul, Real.zero_rpow (by linarith), zero_mul, mul_zero]
    · rw [mul_assoc (p + 1), mul_assoc (p + 1), show (f x) ^ (p - 1) * f x = (f x) ^ p by
        rw [← Real.rpow_add_one hx_pos.ne' (p - 1)]; congr 1; ring]
  rwa [heq_int] at hderiv

private theorem integral_Lp_add_smul_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u φ : Lp ℝ 2 μ) (t : ℝ) :
    ∫ x, ((u + t • φ : Lp ℝ 2 μ) x) ^ 2 ∂μ =
      ∫ x, (u x) ^ 2 ∂μ + 2 * t * ∫ x, u x * φ x ∂μ + t ^ 2 * ∫ x, (φ x) ^ 2 ∂μ := by
  have hu_int : Integrable (fun x ↦ (u x) ^ 2) μ := (Lp.memLp u).integrable_sq
  have hφ_int : Integrable (fun x ↦ (φ x) ^ 2) μ := (Lp.memLp φ).integrable_sq
  have huφ_int : Integrable (fun x ↦ u x * φ x) μ := (Lp.memLp u).integrable_mul (Lp.memLp φ)
  have hae : (fun x ↦ ((u + t • φ : Lp ℝ 2 μ) x) ^ 2) =ᵐ[μ]
      fun x ↦ ((u x) ^ 2 + 2 * t * (u x * φ x)) + t ^ 2 * (φ x) ^ 2 := by
    filter_upwards [Lp.coeFn_add u (t • φ), Lp.coeFn_smul t φ] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul]; ring
  rw [integral_congr_ae hae,
    integral_add (f := fun x ↦ (u x) ^ 2 + 2 * t * (u x * φ x)) (g := fun x ↦ t ^ 2 * (φ x) ^ 2)
      (hu_int.add (huφ_int.const_mul (2 * t))) (hφ_int.const_mul (t ^ 2)),
    integral_add (f := fun x ↦ (u x) ^ 2) (g := fun x ↦ 2 * t * (u x * φ x))
      hu_int (huφ_int.const_mul (2 * t)),
    integral_const_mul, integral_const_mul]

private theorem integral_abs_Lp_add_smul_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u v : Lp ℝ 2 μ) (t q : ℝ) :
    ∫ x, |u x + t * v x| ^ q ∂μ = ∫ x, |(u + t • v : Lp ℝ 2 μ) x| ^ q ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add u (t • v), Lp.coeFn_smul t v] with x hx1 hx2
  rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul]

/-- First-variation Euler–Lagrange equation for a nonnegative global minimizer of
`J(v) / (∫ |v|^(p+1))^(2/(p+1))` on `H¹(Sᵐ)`. -/
private theorem euler_lagrange_of_subcritical_minimizer {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} [Fact (finrank ℝ E = m + 1)] {p s lam : ℝ} (hp1 : 1 < p)
    {u₀ : SobolevH1 (𝓡 m) (sphere (0 : E) 1)}
    (hu₀_nn : ∀ᵐ x ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1), 0 ≤ SobolevH1.toLp u₀ x)
    (hu₀_norm : ∫ x, |SobolevH1.toLp u₀ x| ^ (p + 1)
      ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) = 1)
    (hJ_u₀ : SobolevH1.dirichletForm u₀ u₀ + s * ∫ x, (SobolevH1.toLp u₀ x) ^ 2
      ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) = lam)
    (hmin_all : ∀ v : SobolevH1 (𝓡 m) (sphere (0 : E) 1),
      lam * (∫ x, |SobolevH1.toLp v x| ^ (p + 1)
          ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) ^ (2 / (p + 1)) ≤
        SobolevH1.dirichletForm v v + s * ∫ x, (SobolevH1.toLp v x) ^ 2
          ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1))
    (hLp_all : ∀ v : SobolevH1 (𝓡 m) (sphere (0 : E) 1),
      MemLp (SobolevH1.toLp v) (ENNReal.ofReal (p + 1))
        (riemannianVolume (𝓡 m) (sphere (0 : E) 1)))
    (φ : SobolevH1 (𝓡 m) (sphere (0 : E) 1)) :
    SobolevH1.dirichletForm u₀ φ + s * ∫ x, SobolevH1.toLp u₀ x * SobolevH1.toLp φ x
        ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) =
      lam * ∫ x, (SobolevH1.toLp u₀ x) ^ p * SobolevH1.toLp φ x
        ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) := by
  let F (t : ℝ) : ℝ := ∫ x, |SobolevH1.toLp u₀ x + t * SobolevH1.toLp φ x| ^ (p + 1)
    ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)
  have hF_der : HasDerivAt F ((p + 1) * ∫ x, (SobolevH1.toLp u₀ x) ^ p * SobolevH1.toLp φ x
      ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) 0 :=
    hasDerivAt_integral_abs_rpow_add_smul hp1 hu₀_nn (hLp_all u₀) (hLp_all φ)
  have hF0 : F 0 = 1 := by simpa only [F, zero_mul, add_zero] using hu₀_norm
  have hF_min := HasDerivAt.rpow_const hF_der (p := 2 / (p + 1))
    (Or.inl (by rw [hF0]; exact one_ne_zero))
  let J (v : SobolevH1 (𝓡 m) (sphere (0 : E) 1)) : ℝ := SobolevH1.dirichletForm v v +
    s * ∫ x, (SobolevH1.toLp v x) ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)
  have hJ_der : HasDerivAt (fun t : ℝ ↦ J (u₀ + t • φ)) (2 * (SobolevH1.dirichletForm u₀ φ +
      s * ∫ x, SobolevH1.toLp u₀ x * SobolevH1.toLp φ x
        ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1))) 0 := by
    have hpoly (t : ℝ) : J (u₀ + t • φ) = J u₀ + t * (2 * (SobolevH1.dirichletForm u₀ φ +
        s * ∫ x, SobolevH1.toLp u₀ x * SobolevH1.toLp φ x
          ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1))) + t ^ 2 * J φ := by
      dsimp only [J]
      rw [map_add SobolevH1.toLp, map_smul SobolevH1.toLp,
        integral_Lp_add_smul_sq (SobolevH1.toLp u₀) (SobolevH1.toLp φ) t]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
        SobolevH1.dirichletForm_comm φ u₀]; ring
    simp_rw [hpoly]
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (2 * (SobolevH1.dirichletForm u₀ φ +
      s * ∫ x, SobolevH1.toLp u₀ x * SobolevH1.toLp φ x
        ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)))).const_add (J u₀)).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (J φ))
  have hmin0 : IsLocalMin (fun t : ℝ ↦ J (u₀ + t • φ) - lam * (F t) ^ (2 / (p + 1))) 0 := by
    refine .of_forall fun t ↦ ?_
    change J (u₀ + (0 : ℝ) • φ) - lam * (F 0) ^ (2 / (p + 1)) ≤
      J (u₀ + t • φ) - lam * (F t) ^ (2 / (p + 1))
    rw [zero_smul, add_zero, show J u₀ = lam from hJ_u₀, hF0, Real.one_rpow, mul_one, sub_self,
      sub_nonneg]
    dsimp only [F]
    rw [integral_abs_Lp_add_smul_rpow (SobolevH1.toLp u₀) (SobolevH1.toLp φ) t (p + 1),
      ← map_smul, ← map_add]
    exact hmin_all (u₀ + t • φ)
  have hzero := hmin0.hasDerivAt_eq_zero (hJ_der.sub (hF_min.const_mul lam))
  rw [hF0, Real.one_rpow, mul_one] at hzero
  have hp1_ne : p + 1 ≠ 0 := by linarith
  have hsimp : lam * (((p + 1) * ∫ x, (SobolevH1.toLp u₀ x) ^ p * SobolevH1.toLp φ x
        ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) * (2 / (p + 1))) =
      2 * (lam * ∫ x, (SobolevH1.toLp u₀ x) ^ p * SobolevH1.toLp φ x
        ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) := by field_simp
  rw [hsimp] at hzero; linarith

/-- Homogeneous rescaling from the unit `L^{p+1}` sphere to all of `H¹(Sᵐ)`. -/
private theorem homogeneous_bound_of_unit_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} [Fact (finrank ℝ E = m + 1)] {p s lam : ℝ} (hp1 : 1 < p) (hs : 0 < s)
    (hunit : ∀ w : SobolevH1 (𝓡 m) (sphere (0 : E) 1),
      (∫ x, |SobolevH1.toLp w x| ^ (p + 1) ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) = 1) →
      lam ≤ SobolevH1.dirichletForm w w +
        s * ∫ x, (SobolevH1.toLp w x) ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1))
    (v : SobolevH1 (𝓡 m) (sphere (0 : E) 1)) :
    lam * (∫ x, |SobolevH1.toLp v x| ^ (p + 1)
        ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) ^ (2 / (p + 1)) ≤
      SobolevH1.dirichletForm v v +
        s * ∫ x, (SobolevH1.toLp v x) ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) := by
  let μ := riemannianVolume (𝓡 m) (sphere (0 : E) 1)
  let J (w : SobolevH1 (𝓡 m) (sphere (0 : E) 1)) : ℝ :=
    SobolevH1.dirichletForm w w + s * ∫ x, (SobolevH1.toLp w x) ^ 2 ∂μ
  set I_v := ∫ x, |SobolevH1.toLp v x| ^ (p + 1) ∂μ
  rcases (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _ : 0 ≤ I_v).eq_or_lt with
    hI0 | hI_pos
  · change lam * I_v ^ (2 / (p + 1)) ≤ J v
    rw [show I_v = 0 from hI0.symm, Real.zero_rpow (by positivity), mul_zero]
    exact add_nonneg (SobolevH1.dirichletForm_self_nonneg v)
      (mul_nonneg hs.le (integral_nonneg fun _ ↦ sq_nonneg _))
  · let c : ℝ := I_v ^ (-(1 / (p + 1)))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hI_pos _
    have hcv_norm : ∫ x, |SobolevH1.toLp (c • v) x| ^ (p + 1) ∂μ = 1 := by
      have hae : (fun x ↦ |SobolevH1.toLp (c • v) x| ^ (p + 1)) =ᵐ[μ]
          fun x ↦ c ^ (p + 1) * |SobolevH1.toLp v x| ^ (p + 1) := by
        rw [map_smul]
        filter_upwards [Lp.coeFn_smul c (SobolevH1.toLp v)] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc_pos,
          Real.mul_rpow hc_pos.le (abs_nonneg _)]
      rw [integral_congr_ae hae, integral_const_mul]
      dsimp only [c]; rw [← Real.rpow_mul hI_pos.le,
        show -(1 / (p + 1)) * (p + 1) = -1 by field_simp [(by linarith : p + 1 ≠ 0)],
        Real.rpow_neg_one]
      exact inv_mul_cancel₀ hI_pos.ne'
    have hlam_le : lam ≤ J (c • v) := hunit (c • v) hcv_norm
    have hJ_scale : J (c • v) = c ^ 2 * J v := by
      dsimp only [J]; simp only [map_smul, smul_apply, smul_eq_mul]
      have hae2 : (fun x ↦ ((c • SobolevH1.toLp v) x) ^ 2) =ᵐ[μ]
          fun x ↦ c ^ 2 * (SobolevH1.toLp v x) ^ 2 := by
        filter_upwards [Lp.coeFn_smul c (SobolevH1.toLp v)] with x hx
        rw [show (c • SobolevH1.toLp v) x = c * SobolevH1.toLp v x from hx, mul_pow]
      rw [integral_congr_ae hae2, integral_const_mul]; ring
    rw [hJ_scale] at hlam_le
    have hc_inv : (c ^ 2)⁻¹ = I_v ^ (2 / (p + 1)) := by
      dsimp only [c]; rw [← Real.rpow_two, ← Real.rpow_mul hI_pos.le,
        ← Real.rpow_neg hI_pos.le]; congr 1; ring
    change lam * I_v ^ (2 / (p + 1)) ≤ J v
    calc lam * I_v ^ (2 / (p + 1)) = lam * (c ^ 2)⁻¹ := by rw [hc_inv]
      _ ≤ (c ^ 2 * J v) * (c ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hlam_le (by positivity)
      _ = J v := by field_simp [hc_pos.ne']

/-- Direct-method existence of a minimizer `u_lim ∈ H¹(Sᵐ)` on `{∫ |v|^(p+1) dV = 1}`. -/
private theorem exists_raw_minimizer_subcritical_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} [Fact (finrank ℝ E = m + 1)] (hm : 2 ≤ m) {p s : ℝ} (hp1 : 1 < p)
    (hp_sub : (m - 2 : ℝ) * p < m + 2) (hs : 0 < s) :
    ∃ (u_lim : SobolevH1 (𝓡 m) (sphere (0 : E) 1)) (lam : ℝ),
      (∫ x, |SobolevH1.toLp u_lim x| ^ (p + 1)
        ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) = 1) ∧
      (SobolevH1.dirichletForm u_lim u_lim +
        s * ∫ x, (SobolevH1.toLp u_lim x) ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) = lam) ∧
      (∀ w : SobolevH1 (𝓡 m) (sphere (0 : E) 1),
        (∫ x, |SobolevH1.toLp w x| ^ (p + 1) ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) = 1) →
        lam ≤ SobolevH1.dirichletForm w w +
          s * ∫ x, (SobolevH1.toLp w x) ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) ∧
      (∀ v : SobolevH1 (𝓡 m) (sphere (0 : E) 1),
        MemLp (SobolevH1.toLp v) (ENNReal.ofReal (p + 1))
          (riemannianVolume (𝓡 m) (sphere (0 : E) 1))) := by
  have := nonempty_unitSphere m E
  let μ := riemannianVolume (𝓡 m) (sphere (0 : E) 1)
  have : IsFiniteMeasure μ := ⟨by rw [← ofReal_riemannianTotalVolume]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨r, C_sob, hr_gt, -, hSob, hBdd_Lr⟩ :=
    exists_subcritical_sobolev_bound (E := E) hm hp1 hp_sub
  have hp1_gt2 : 2 < p + 1 := by linarith
  have hqr : p + 1 < r := lt_of_le_of_lt (le_max_left _ _) hr_gt
  have hqr_le : ENNReal.ofReal (p + 1) ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hqr.le
  let J (v : SobolevH1 (𝓡 m) (sphere (0 : E) 1)) : ℝ :=
    SobolevH1.dirichletForm v v + s * ∫ x, (SobolevH1.toLp v x) ^ 2 ∂μ
  have hJ_nn (v : SobolevH1 (𝓡 m) (sphere (0 : E) 1)) : 0 ≤ J v :=
    add_nonneg (SobolevH1.dirichletForm_self_nonneg v)
      (mul_nonneg hs.le (integral_nonneg fun _ ↦ sq_nonneg _))
  let S_unit : Set ℝ := {val : ℝ | ∃ v : SobolevH1 (𝓡 m) (sphere (0 : E) 1),
    (∫ x, |SobolevH1.toLp v x| ^ (p + 1) ∂μ = 1) ∧ J v = val}
  have hV_pos : 0 < riemannianTotalVolume (𝓡 m) (sphere (0 : E) 1) := riemannianTotalVolume_pos
  have hS_ne : S_unit.Nonempty := by
    let c₀ : ℝ := (riemannianTotalVolume (𝓡 m) (sphere (0 : E) 1)) ^ (-(1 / (p + 1)))
    have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos hV_pos _
    let v₀ : SobolevH1 (𝓡 m) (sphere (0 : E) 1) := SobolevH1.ofSmooth (ContMDiffMap.const c₀)
    have hv₀_int : ∫ x, |SobolevH1.toLp v₀ x| ^ (p + 1) ∂μ = 1 := by
      have hae : (fun x ↦ |SobolevH1.toLp v₀ x| ^ (p + 1)) =ᵐ[μ] fun _ ↦ c₀ ^ (p + 1) :=
        (SobolevH1.toLp_ofSmooth_ae_eq (ContMDiffMap.const c₀)).mono fun x hx ↦ by
          dsimp only; rw [hx]; change |c₀| ^ (p + 1) = _; rw [abs_of_pos hc₀_pos]
      rw [integral_congr_ae hae, integral_const, smul_eq_mul, Measure.real_def,
        ← ofReal_riemannianTotalVolume, ENNReal.toReal_ofReal hV_pos.le]
      dsimp only [c₀]
      rw [← Real.rpow_mul hV_pos.le,
        show -(1 / (p + 1)) * (p + 1) = -1 by field_simp [(by linarith : p + 1 ≠ 0)],
        Real.rpow_neg_one]
      exact mul_inv_cancel₀ hV_pos.ne'
    exact ⟨J v₀, v₀, hv₀_int, rfl⟩
  have hS_bdd : BddBelow S_unit := ⟨0, fun _ ⟨v, _, hv⟩ ↦ by rw [← hv]; exact hJ_nn v⟩
  let lam : ℝ := sInf S_unit
  have hseq : ∀ k : ℕ, ∃ v : SobolevH1 (𝓡 m) (sphere (0 : E) 1),
      (∫ x, |SobolevH1.toLp v x| ^ (p + 1) ∂μ = 1) ∧ J v < lam + 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨_, ⟨v, hv1, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hS_ne
      (lt_add_of_pos_right lam (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
    exact ⟨v, hv1, hlt⟩
  choose u_seq hu_norm hu_J using hseq
  have hL2_sq (w : SobolevH1 (𝓡 m) (sphere (0 : E) 1)) :
      ‖SobolevH1.toLp w‖ ^ 2 = ∫ x, (SobolevH1.toLp w x) ^ 2 ∂μ := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (SobolevH1.toLp w)]
    exact integral_congr_ae (.of_forall fun _ ↦ by simp only [Real.norm_eq_abs, sq_abs])
  have hbdd_H1 : ∃ R : ℝ, ∀ k, ‖u_seq k‖ ≤ R := by
    refine ⟨Real.sqrt (max (max 1 s⁻¹ * (lam + 1)) 0), fun k ↦ Real.le_sqrt_of_sq_le ?_⟩
    have hJk : J (u_seq k) ≤ lam + 1 :=
      (hu_J k).le.trans (by linarith [div_le_self zero_le_one (by linarith : (1 : ℝ) ≤ k + 1)])
    rw [SobolevH1.norm_sq_eq_dirichletForm_add, hL2_sq]
    have h1 := le_mul_of_one_le_left (SobolevH1.dirichletForm_self_nonneg (u_seq k))
      (le_max_left 1 s⁻¹)
    have h2 : ∫ x, (SobolevH1.toLp (u_seq k) x) ^ 2 ∂μ ≤
        max 1 s⁻¹ * (s * ∫ x, (SobolevH1.toLp (u_seq k) x) ^ 2 ∂μ) := by
      calc ∫ x, (SobolevH1.toLp (u_seq k) x) ^ 2 ∂μ
          = s⁻¹ * (s * ∫ x, (SobolevH1.toLp (u_seq k) x) ^ 2 ∂μ) := by field_simp
        _ ≤ max 1 s⁻¹ * (s * ∫ x, (SobolevH1.toLp (u_seq k) x) ^ 2 ∂μ) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _)
              (mul_nonneg hs.le (integral_nonneg fun _ ↦ sq_nonneg _))
    exact (by dsimp only [J]; linarith : _ ≤ max 1 s⁻¹ * J (u_seq k)).trans
       ((mul_le_mul_of_nonneg_left hJk (le_trans zero_le_one (le_max_left _ _))).trans
        (le_max_left _ _))
  obtain ⟨R₀, hR₀⟩ := hbdd_H1
  obtain ⟨u_lim, φ, hφ, hweak, hL2_lim, -⟩ :=
    SobolevH1.exists_subseq_tendsto_weak_and_toLp_of_bounded hR₀
  have hhtend2 : Tendsto (fun k ↦ (eLpNorm (fun x ↦ SobolevH1.toLp (u_seq (φ k)) x -
      SobolevH1.toLp u_lim x) 2 μ).toReal) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hL2_lim).congr fun k ↦ by
      rw [Lp.norm_def]; exact congrArg ENNReal.toReal (eLpNorm_congr_ae (Lp.coeFn_sub _ _))
  have hLp_lim := tendsto_integral_abs_rpow_of_tendsto_L2_of_bounded hp1_gt2 hqr
    (mul_nonneg (Real.sqrt_nonneg _) (le_max_right R₀ 0))
    (fun k ↦ (hSob (u_seq (φ k))).1) (hSob u_lim).1 (fun k ↦ Lp.memLp _) (Lp.memLp _)
    (fun k ↦ hBdd_Lr (max R₀ 0) (le_max_right R₀ 0) (u_seq (φ k))
      ((hR₀ _).trans (le_max_left _ _))) hhtend2
  have hu_lim_norm : ∫ x, |SobolevH1.toLp u_lim x| ^ (p + 1) ∂μ = 1 :=
    (tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hu_norm (φ k)).symm) hLp_lim).symm
  have hL2_sq_lim : Tendsto (fun k ↦ ∫ x, (SobolevH1.toLp (u_seq (φ k)) x) ^ 2 ∂μ)
      atTop (𝓝 (∫ x, (SobolevH1.toLp u_lim x) ^ 2 ∂μ)) := by
    simpa only [hL2_sq] using (hL2_lim.norm).pow 2
  have hJ_lim_le : J u_lim ≤ lam := by
    have hJ_lim_add : Tendsto (fun k : ℕ ↦ lam + 1 / ((k : ℝ) + 1)) atTop (𝓝 lam) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := lam)).add tendsto_one_div_add_atTop_nhds_zero_nat
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.1 hL2_sq_lim) (ε / (2 * s)) (by positivity)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.1 hJ_lim_add) (ε / 2) (by positivity)
    let N : ℕ := max N₁ N₂
    have hD_tail (k : ℕ) : SobolevH1.dirichletForm (u_seq (φ (k + N))) (u_seq (φ (k + N))) ≤
        lam - s * ∫ x, (SobolevH1.toLp u_lim x) ^ 2 ∂μ + ε := by
      have hk1 : ∫ x, (SobolevH1.toLp u_lim x) ^ 2 ∂μ ≤
          ∫ x, (SobolevH1.toLp (u_seq (φ (k + N))) x) ^ 2 ∂μ + ε / (2 * s) := by
        have h := hN₁ (k + N) (le_trans (le_max_left _ _) (Nat.le_add_left _ _))
        rw [Real.dist_eq] at h; linarith [(abs_lt.1 h).1]
      have hk2 : J (u_seq (φ (k + N))) ≤ lam + ε / 2 := by
        have h := hN₂ (k + N) (le_trans (le_max_right _ _) (Nat.le_add_left _ _))
        rw [Real.dist_eq] at h
        have hle_phi : (((k + N : ℕ) : ℝ) + 1) ≤ ((φ (k + N) : ℝ) + 1) :=
          add_le_add_left (Nat.cast_le.mpr (StrictMono.id_le hφ (k + N))) 1
        exact ((hu_J (φ (k + N))).le.trans (add_le_add_right
          (one_div_le_one_div_of_le (by positivity) hle_phi) lam)).trans
          (by linarith [(abs_lt.1 h).2])
      have hsL2 : s * ∫ x, (SobolevH1.toLp u_lim x) ^ 2 ∂μ ≤
          s * ∫ x, (SobolevH1.toLp (u_seq (φ (k + N))) x) ^ 2 ∂μ + ε / 2 := by
        calc s * ∫ x, (SobolevH1.toLp u_lim x) ^ 2 ∂μ
            ≤ s * (∫ x, (SobolevH1.toLp (u_seq (φ (k + N))) x) ^ 2 ∂μ + ε / (2 * s)) :=
              mul_le_mul_of_nonneg_left hk1 hs.le
          _ = s * ∫ x, (SobolevH1.toLp (u_seq (φ (k + N))) x) ^ 2 ∂μ + ε / 2 := by field_simp
      dsimp only [J] at hk2; linarith
    have hD_le := SobolevH1.dirichletForm_le_of_tendsto_weak
      (hweak.comp (tendsto_add_atTop_nat N)) hD_tail
    dsimp only [J]; linarith
  exact ⟨u_lim, lam, hu_lim_norm, le_antisymm hJ_lim_le (csInf_le hS_bdd ⟨u_lim, hu_lim_norm, rfl⟩),
    fun w hw ↦ csInf_le hS_bdd ⟨w, hw, rfl⟩, fun v ↦ (hSob v).1.mono_exponent hqr_le⟩

/-- Existence of a nonnegative, normalized variational minimizer `u₀ ∈ H¹(Sᵐ)` solving the weak
subcritical Euler–Lagrange equation `D(u₀, φ) + s ∫ u₀ φ dV = λ₀ ∫ u₀^p φ dV` (`0 < λ₀`). -/
theorem exists_minimizer_subcritical_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} [Fact (finrank ℝ E = m + 1)] (hm : 2 ≤ m) {p s : ℝ} (hp1 : 1 < p)
    (hp_sub : (m - 2 : ℝ) * p < m + 2) (hs : 0 < s) :
    ∃ (u₀ : SobolevH1 (𝓡 m) (sphere (0 : E) 1)) (lam : ℝ),
      0 < lam ∧
      (∀ᵐ x ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1), 0 ≤ SobolevH1.toLp u₀ x) ∧
      (∫ x, |SobolevH1.toLp u₀ x| ^ (p + 1)
        ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) = 1) ∧
      (SobolevH1.dirichletForm u₀ u₀ +
        s * ∫ x, (SobolevH1.toLp u₀ x) ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) = lam) ∧
      (∀ v : SobolevH1 (𝓡 m) (sphere (0 : E) 1),
        lam * (∫ x, |SobolevH1.toLp v x| ^ (p + 1)
            ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) ^ (2 / (p + 1)) ≤
          SobolevH1.dirichletForm v v +
            s * ∫ x, (SobolevH1.toLp v x) ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) ∧
      (∀ φ : SobolevH1 (𝓡 m) (sphere (0 : E) 1),
        SobolevH1.dirichletForm u₀ φ +
            s * ∫ x, SobolevH1.toLp u₀ x * SobolevH1.toLp φ x
              ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) =
          lam * ∫ x, (SobolevH1.toLp u₀ x) ^ p * SobolevH1.toLp φ x
            ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) := by
  obtain ⟨u_lim, lam, hu_lim_norm, hJ_lim_eq, hunit, hLp_all⟩ :=
    exists_raw_minimizer_subcritical_sphere (E := E) hm hp1 hp_sub hs
  let μ := riemannianVolume (𝓡 m) (sphere (0 : E) 1)
  let u₀ := SobolevH1.absH1 u_lim
  have hu₀_ae : SobolevH1.toLp u₀ =ᵐ[μ] fun x ↦ |SobolevH1.toLp u_lim x| :=
    SobolevH1.toLp_absH1_ae u_lim
  have hu₀_nn : ∀ᵐ x ∂μ, 0 ≤ SobolevH1.toLp u₀ x :=
    hu₀_ae.mono fun _ hx ↦ by rw [hx]; exact abs_nonneg _
  have hu₀_norm : ∫ x, |SobolevH1.toLp u₀ x| ^ (p + 1) ∂μ = 1 :=
    (integral_congr_ae (hu₀_ae.mono fun x hx ↦ by simp only [hx, abs_abs])).trans hu_lim_norm
  have hu₀_L2 : ∫ x, (SobolevH1.toLp u₀ x) ^ 2 ∂μ = ∫ x, (SobolevH1.toLp u_lim x) ^ 2 ∂μ :=
    integral_congr_ae (hu₀_ae.mono fun x hx ↦ by simp only [hx, sq_abs])
  have hJ_u₀_le : SobolevH1.dirichletForm u₀ u₀ + s * ∫ x, (SobolevH1.toLp u₀ x) ^ 2 ∂μ ≤ lam := by
    rw [hu₀_L2, ← hJ_lim_eq]
    exact add_le_add_left (SobolevH1.dirichletForm_absH1_le u_lim) _
  have hJ_u₀_eq : SobolevH1.dirichletForm u₀ u₀ + s * ∫ x, (SobolevH1.toLp u₀ x) ^ 2 ∂μ = lam :=
    le_antisymm hJ_u₀_le (hunit u₀ hu₀_norm)
  have hlam_pos : 0 < lam := by
    have hne : u₀ ≠ 0 := fun h ↦ by
      have h0 : SobolevH1.toLp u₀ =ᵐ[μ] (0 : sphere (0 : E) 1 → ℝ) := by
        rw [h, map_zero]; exact Lp.coeFn_zero ℝ 2 μ
      have hae : (fun x ↦ |SobolevH1.toLp u₀ x| ^ (p + 1)) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
        h0.mono fun x hx ↦ by
          dsimp only; rw [show SobolevH1.toLp u₀ x = 0 from hx, abs_zero,
            Real.zero_rpow (by linarith)]
      rw [integral_congr_ae hae, integral_zero] at hu₀_norm; linarith
    have hL2_pos : 0 < ‖SobolevH1.toLp u₀‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.2 fun h ↦
        hne (SobolevH1.toLp_injective (h.trans (map_zero SobolevH1.toLp).symm)))
    have hL2_eq : ‖SobolevH1.toLp u₀‖ ^ 2 = ∫ x, (SobolevH1.toLp u₀ x) ^ 2 ∂μ := by
      rw [← Lp.integral_norm_sq_eq_norm_sq (SobolevH1.toLp u₀)]
      exact integral_congr_ae (.of_forall fun _ ↦ by simp only [Real.norm_eq_abs, sq_abs])
    rw [← hJ_u₀_eq, ← hL2_eq]; nlinarith [SobolevH1.dirichletForm_self_nonneg u₀]
  have hmin_all := homogeneous_bound_of_unit_sphere (E := E) (m := m) (lam := lam) hp1 hs hunit
  exact ⟨u₀, lam, hlam_pos, hu₀_nn, hu₀_norm, hJ_u₀_eq, hmin_all,
    euler_lagrange_of_subcritical_minimizer hp1 hu₀_nn hu₀_norm hJ_u₀_eq hmin_all hLp_all⟩

/-! ### Section 2: Elliptic Regularity, Strong Minimum Principle, and `C^∞` Bootstrap (`2 ≤ m`) -/

section SubcriticalRegularity

private instance instIsManifoldOneSphere' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} [Fact (finrank ℝ E = m + 1)] :
    IsManifold (𝓡 m) 1 (sphere (0 : E) 1) :=
  IsManifold.of_le (n := ω) (by simp)

private instance instIsManifoldTopSphere' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} [Fact (finrank ℝ E = m + 1)] :
    IsManifold (𝓡 m) ∞ (sphere (0 : E) 1) :=
  IsManifold.of_le (n := ω) (by simp)

/-- Every nonnegative weak solution `u ∈ H¹(Sᵐ)` (`2 ≤ m`) of
`D(u, φ) + s ∫ u φ dV = λ₀ ∫ u^p φ dV` with `1 < p` and `(m - 2) * p < m + 2` belongs to `L^q(Sᵐ)`
for all finite `q ≠ ⊤` (by Trudinger when `m = 2` and Moser iteration when `2 < m`). -/
theorem memLp_forall_of_subcritical_weak_pde_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} [Fact (finrank ℝ E = m + 1)] (hm : 2 ≤ m) {p s lam : ℝ} (hp1 : 1 < p)
    (hp_sub : (m - 2 : ℝ) * p < m + 2) (hlam : 0 < lam)
    {u : SobolevH1 (𝓡 m) (sphere (0 : E) 1)}
    (hu0 : ∀ᵐ x ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1), 0 ≤ SobolevH1.toLp u x)
    (hPDE : ∀ φ : SobolevH1 (𝓡 m) (sphere (0 : E) 1),
      SobolevH1.dirichletForm u φ +
          s * ∫ x, SobolevH1.toLp u x * SobolevH1.toLp φ x
            ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) =
        lam * ∫ x, (SobolevH1.toLp u x) ^ p * SobolevH1.toLp φ x
          ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1))
    (q : ℝ≥0∞) (hq : q ≠ ⊤) :
    MemLp (SobolevH1.toLp u) q (riemannianVolume (𝓡 m) (sphere (0 : E) 1)) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · obtain ⟨_, _, hu_mem⟩ := exists_bound_eLpNorm_dim_two (E := E) (r := max q.toReal 1)
      (le_max_right _ _) ‖u‖
    refine (hu_mem u le_rfl).1.mono_exponent ?_
    calc q = ENNReal.ofReal q.toReal := (ENNReal.ofReal_toReal hq).symm
      _ ≤ ENNReal.ofReal (max q.toReal 1) := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · obtain ⟨r, C, hr_gt, hC_pos, hSob, -⟩ := exists_subcritical_sobolev_bound (E := E) hm hp1 hp_sub
    have hr2 : 2 < r := lt_of_le_of_lt (le_max_right _ _) hr_gt
    have hpr : p < r - 1 := by linarith [lt_of_le_of_lt (le_max_left (p + 1) 2) hr_gt]
    refine SobolevH1.memLp_forall_of_subsolution (p := r) (β := 1) (a := |s| + lam) (M₀ := lam)
      hr2 one_pos (by positivity) hlam.le ⟨C, hC_pos, hSob⟩ hu0 (fun φ hφ0 hint ↦ ?_) q hq
    rw [one_mul]
    have huφ_int : Integrable (fun x ↦ s * SobolevH1.toLp u x * SobolevH1.toLp φ x)
        (riemannianVolume (𝓡 m) (sphere (0 : E) 1)) :=
      (((Lp.memLp (SobolevH1.toLp u)).integrable_mul (Lp.memLp (SobolevH1.toLp φ))).const_mul s
        |>.congr (.of_forall fun _ ↦ by simp only [Pi.mul_apply, mul_assoc]))
    have hp_le (t : ℝ) (ht : 0 ≤ t) : t ^ p ≤ t + t ^ (r - 1) := by
      rcases le_or_gt t 1 with ht1 | ht1
      · rcases eq_or_lt_of_le ht with rfl | htp
        · simp [Real.zero_rpow (by linarith : p ≠ 0), Real.zero_rpow (by linarith : r - 1 ≠ 0)]
        · have h1 : t ^ p ≤ t := by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge htp ht1 hp1.le
          linarith [Real.rpow_nonneg ht (r - 1)]
      · linarith [ht, Real.rpow_le_rpow_of_exponent_le ht1.le hpr.le]
    have hup_int : Integrable (fun x ↦ lam * (SobolevH1.toLp u x) ^ p * SobolevH1.toLp φ x)
        (riemannianVolume (𝓡 m) (sphere (0 : E) 1)) := by
      have hm_up : AEStronglyMeasurable
          (fun x ↦ lam * (SobolevH1.toLp u x) ^ p * SobolevH1.toLp φ x)
          (riemannianVolume (𝓡 m) (sphere (0 : E) 1)) :=
        (((Lp.aestronglyMeasurable (SobolevH1.toLp u)).aemeasurable.pow_const
          p).aestronglyMeasurable.const_mul lam).mul (Lp.aestronglyMeasurable (SobolevH1.toLp φ))
      refine hint.mono' hm_up ?_
      filter_upwards [hu0, hφ0] with x hux hφx
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hlam.le (Real.rpow_nonneg hux _)) hφx)]
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hp_le _ hux) hlam.le) hφx
      nlinarith [mul_nonneg (mul_nonneg (abs_nonneg s) hux) hφx]
    have h1 : ∫ x, s * (SobolevH1.toLp u x * SobolevH1.toLp φ x)
          ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) =
        ∫ x, s * SobolevH1.toLp u x * SobolevH1.toLp φ x
          ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) :=
      integral_congr_ae (.of_forall fun _ ↦ by ring)
    have h2 : ∫ x, lam * ((SobolevH1.toLp u x) ^ p * SobolevH1.toLp φ x)
          ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) =
        ∫ x, lam * (SobolevH1.toLp u x) ^ p * SobolevH1.toLp φ x
          ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) :=
      integral_congr_ae (.of_forall fun _ ↦ by ring)
    have hdiff : SobolevH1.dirichletForm u φ =
        ∫ x, (lam * (SobolevH1.toLp u x) ^ p * SobolevH1.toLp φ x -
          s * SobolevH1.toLp u x * SobolevH1.toLp φ x)
          ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) := by
      rw [integral_sub hup_int huφ_int, ← h2, ← h1, integral_const_mul, integral_const_mul]
      linarith [hPDE φ]
    rw [hdiff]
    refine integral_mono_ae (hup_int.sub huφ_int) hint ?_
    filter_upwards [hu0, hφ0] with x hux hφx
    have hle1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hp_le _ hux) hlam.le) hφx
    have hle2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_abs s) hux) hφx
    linarith

/-- Pushforward bound for Lebesgue measure on `ball 0 R` under `equatorialStereoInv v` (`0 < m`). -/
theorem map_restrict_ball_equatorialStereoInv_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} [Fact (finrank ℝ E = m + 1)] (hm : 0 < m) (v : sphere (0 : E) 1) (R : ℝ) :
    ((volume : Measure (EuclideanSpace ℝ (Fin m))).restrict (ball 0 R)).map
      (equatorialStereoInv v) ≤
      ENNReal.ofReal (((2 / (1 + max R 0 ^ 2)) ^ m)⁻¹) •
        riemannianVolume (𝓡 m) (sphere (0 : E) 1) := by
  have hΦ : Measurable (equatorialStereoInv (n := m) v) :=
    (contMDiff_equatorialStereoInv (m := 0) v).continuous.measurable
  have hm₀ : 0 < (2 / (1 + max R 0 ^ 2)) ^ m := by positivity
  rw [Measure.le_iff]; intro s hs
  rw [Measure.map_apply hΦ hs, smul_apply, smul_eq_mul, ← lintegral_indicator_one hs,
    ← lintegral_indicator_one (hΦ hs), lintegral_comp_equatorialStereoInv hm v]
  refine (?_ : _ ≤ ENNReal.ofReal (((2 / (1 + max R 0 ^ 2)) ^ m)⁻¹) *
      ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin m)) R,
        ENNReal.ofReal ((2 / (1 + ‖y‖ ^ 2)) ^ m) * s.indicator 1 (equatorialStereoInv v y)).trans
    (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' isOpen_ball.measurableSet fun y hy ↦ ?_
  have hyR : ‖y‖ ≤ max R 0 := (mem_ball_zero_iff.1 hy).le.trans (le_max_left R 0)
  have h1 : 1 + ‖y‖ ^ 2 ≤ 1 + max R 0 ^ 2 :=
    add_le_add_right (pow_le_pow_left₀ (norm_nonneg y) hyR 2) 1
  have hmul : 1 ≤ ((2 / (1 + max R 0 ^ 2)) ^ m)⁻¹ * (2 / (1 + ‖y‖ ^ 2)) ^ m := by
    rw [inv_mul_eq_div, one_le_div hm₀]
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left zero_le_two (by positivity) h1) m
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hm₀.le)]
  by_cases hys : equatorialStereoInv v y ∈ s
  · simp only [Set.indicator, Set.mem_preimage, hys, ite_true, Pi.one_apply, mul_one]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hmul
  · simp [Set.indicator, Set.mem_preimage, hys]

/-- Pullback of `L^q(Sᵐ)` (`q ≥ 1`) to `L^q(ball 0 R)` along `equatorialStereoInv v`. -/
theorem memLp_comp_equatorialStereoInv_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} [Fact (finrank ℝ E = m + 1)] (hm : 0 < m) (v : sphere (0 : E) 1) {R q : ℝ}
    (hq : 1 ≤ q) {f : sphere (0 : E) 1 → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) (riemannianVolume (𝓡 m) (sphere (0 : E) 1))) :
    MemLp (fun y ↦ f (equatorialStereoInv v y)) (ENNReal.ofReal q)
      ((volume : Measure (EuclideanSpace ℝ (Fin m))).restrict (ball 0 R)) := by
  have hq0 : 0 < q := by linarith
  have hqp : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  have hΦ : Measurable (equatorialStereoInv (n := m) v) :=
    (contMDiff_equatorialStereoInv (m := 0) v).continuous.measurable
  have hmap := map_restrict_ball_equatorialStereoInv_le hm v R
  have hfm : AEStronglyMeasurable (fun y ↦ f (equatorialStereoInv v y))
      ((volume : Measure (EuclideanSpace ℝ (Fin m))).restrict (ball 0 R)) :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (QuasiMeasurePreserving.of_map_le_smul hΦ hmap)
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hqp ENNReal.ofReal_ne_top hfm,
    ENNReal.toReal_ofReal hq0.le]
  have hm_rpow : AEMeasurable (fun x ↦ ‖f x‖ₑ ^ q)
      (((volume : Measure (EuclideanSpace ℝ (Fin m))).restrict (ball 0 R)).map
        (equatorialStereoInv v)) :=
    (hf.aestronglyMeasurable.eNorm.pow_const q).mono_ac
      (QuasiMeasurePreserving.of_map_le_smul hΦ hmap).absolutelyContinuous
  have hlint_map : (∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin m)) R,
        ‖f (equatorialStereoInv v y)‖ₑ ^ q) ≤
      ENNReal.ofReal (((2 / (1 + max R 0 ^ 2)) ^ m)⁻¹) *
        ∫⁻ x, ‖f x‖ₑ ^ q ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) := by
    calc ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin m)) R, ‖f (equatorialStereoInv v y)‖ₑ ^ q
        = ∫⁻ x, ‖f x‖ₑ ^ q ∂(((volume : Measure (EuclideanSpace ℝ (Fin m))).restrict
            (ball 0 R)).map (equatorialStereoInv v)) :=
          (lintegral_map' hm_rpow hΦ.aemeasurable).symm
      _ ≤ _ := (lintegral_mono' hmap le_rfl).trans_eq (lintegral_smul_measure _ _)
  have hlint_nu : ∫⁻ x, ‖f x‖ₑ ^ q ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) < ⊤ := by
    have h2 : eLpNorm f (ENNReal.ofReal q) (riemannianVolume (𝓡 m) (sphere (0 : E) 1)) < ⊤ := hf
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqp ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le] at h2
    exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hq0)).1 h2
  exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hq0)).2
    (hlint_map.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlint_nu))


end SubcriticalRegularity

end TauCeti.Yamabe

end
