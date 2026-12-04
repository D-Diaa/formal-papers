/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.PDE.Regularity.KrylovSafonov.PowerDecay
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Euclidean

/-!
# Krylov–Safonov Density-to-Infimum Lemma and Finite Direction Decomposition

Under standard Lean axioms, building blocks for interior Evans–Krylov and Krylov boundary
$C^{1,\gamma}$ regularity:

1. **Krylov–Safonov density-to-infimum lemma on balls** (`exists_density_inf_bound_ball`):
   affine-rescaled contrapositive of
   `TauCeti.PDE.exists_volume_setOf_le_inter_dyadicCube_le_rpow_mul` requiring no layer-cake
   integration.
2. **Krylov finite direction decomposition** (`exists_krylov_direction_decomp`): constructs a
   finite family of unit directions $\{\gamma_l\}_{l=1}^L$ depending only on $n, \lambda, \Lambda$
   that decomposes every symmetric uniformly elliptic matrix as
   $\sum_l c_l \gamma_l \otimes \gamma_l$ with uniform positive bounds
   $\lambda_* \le c_l \le \Lambda_*$, and recovers arbitrary symmetric bilinear forms from their
   diagonal evaluations.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
local notation "Bilin" => (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
  EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)

/-! ### 1. Affine-Rescaled Krylov–Safonov Density-to-Infimum Lemma on Balls -/

private theorem fderiv_fderiv_comp_affine_scale {u : E → ℝ} {x₀ c₀ y : E} {s : ℝ}
    {U : Set E} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hy : x₀ + s • (y - c₀) ∈ U) (v w : E) :
    _root_.fderiv ℝ (_root_.fderiv ℝ (fun z : E => u (x₀ + s • (z - c₀)))) y v w =
      s ^ 2 * _root_.fderiv ℝ (_root_.fderiv ℝ u) (x₀ + s • (y - c₀)) v w := by
  let Φ : E → E := fun z => x₀ + s • (z - c₀)
  have hΦ_deriv : ∀ z : E, HasFDerivAt Φ (s • ContinuousLinearMap.id ℝ E) z := fun z => by
    have h1 : HasFDerivAt (fun t : E => t - c₀) (ContinuousLinearMap.id ℝ E) z :=
      (hasFDerivAt_id z).sub_const c₀
    have h2 := h1.const_smul s
    exact h2.const_add x₀
  have hΦ_cont : Continuous Φ := by fun_prop
  have hopen : IsOpen (Φ ⁻¹' U) := hU.preimage hΦ_cont
  have hmem : y ∈ Φ ⁻¹' U := hy
  have hf1 : ∀ z ∈ Φ ⁻¹' U,
      _root_.fderiv ℝ (fun t => u (Φ t)) z = s • _root_.fderiv ℝ u (Φ z) := fun z hz => by
    have hu_diff : DifferentiableAt ℝ u (Φ z) :=
      (hu.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)
    have hc := hu_diff.hasFDerivAt.comp z (hΦ_deriv z)
    change _root_.fderiv ℝ (u ∘ Φ) z = s • _root_.fderiv ℝ u (Φ z)
    rw [hc.fderiv]
    ext a
    simp
  have hf1_ev : _root_.fderiv ℝ (fun t => u (Φ t)) =ᶠ[𝓝 y]
      fun z => s • _root_.fderiv ℝ u (Φ z) :=
    Filter.eventually_of_mem (hopen.mem_nhds hmem) hf1
  have hu2_diff : DifferentiableAt ℝ (_root_.fderiv ℝ u) (Φ y) :=
    ((hu.contDiffAt (hU.mem_nhds hy)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  have hc2 := (hu2_diff.hasFDerivAt.comp y (hΦ_deriv y)).const_smul s
  have hf2 : _root_.fderiv ℝ (_root_.fderiv ℝ (fun t => u (Φ t))) y =
      s • ((_root_.fderiv ℝ (_root_.fderiv ℝ u) (Φ y)).comp (s • ContinuousLinearMap.id ℝ E)) := by
    rw [hf1_ev.fderiv_eq]
    exact hc2.fderiv
  rw [hf2]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  ring

/-- **Density-to-infimum lemma on Euclidean balls** (affine-rescaled contrapositive of
`exists_volume_setOf_le_inter_dyadicCube_le_rpow_mul`). If `u ≥ 0` is a `C²` supersolution of
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ u ≤ K` (`K ≥ 0`) on `B(x₀, R)` with ellipticity ratio `Λ ≤ κ λ` and
`u ≥ δ` on at least a `μ`-fraction of `B(x₀, R / (8 √(n + 1)))`, then
`u ≥ c_dens * δ - C_rhs * (R² K / λ)` throughout `B(x₀, R / 2)`. -/
theorem exists_density_inf_bound_ball {κ μ : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) :
    ∃ cDens cRhs : ℝ, 0 < cDens ∧ 0 < cRhs ∧
      ∀ ⦃lam Lam R K δ : ℝ⦄ ⦃x₀ : E⦄
        ⦃a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ⦄ ⦃u : E → ℝ⦄,
        0 < R → 0 ≤ K → 0 ≤ δ →
        UniformlyEllipticOn (ball x₀ R) a lam Lam → Lam ≤ κ * lam →
        ContinuousOn u (closedBall x₀ R) → ContDiffOn ℝ 2 u (ball x₀ R) →
        (∀ x ∈ closedBall x₀ R, 0 ≤ u x) →
        (∀ x ∈ ball x₀ R, ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          a x i j * _root_.fderiv ℝ (_root_.fderiv ℝ u) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ K) →
        ENNReal.ofReal μ * volume (ball x₀ (R / (8 * √(n + 1 : ℝ)))) ≤
          volume ({x | δ ≤ u x} ∩ ball x₀ (R / (8 * √(n + 1 : ℝ)))) →
        ∀ x ∈ ball x₀ (R / 2), cDens * δ - cRhs * (R ^ 2 * K / lam) ≤ u x := by
  obtain ⟨Cpd, εpd, ε₀pd, hCpd, hεpd, hε₀pd, Hpd⟩ :=
    exists_volume_setOf_le_inter_dyadicCube_le_rpow_mul (ι := Fin (n + 1)) hκ
  set d : ℝ := (n + 1 : ℝ)
  have hd_pos : 0 < d := by positivity
  set R₀ : ℝ := 4 * √d
  have hR₀_pos : 0 < R₀ := by positivity
  have hv₀_pos : 0 < volume (ball (0 : E) (1 / 2)) :=
    Metric.measure_ball_pos volume 0 (by norm_num)
  have hv₀_lt : volume (ball (0 : E) (1 / 2)) < ⊤ := measure_ball_lt_top
  set v₀ : ℝ := (volume (ball (0 : E) (1 / 2))).toReal
  have hv₀_real_pos : 0 < v₀ := ENNReal.toReal_pos hv₀_pos.ne' hv₀_lt.ne
  have hvR_pos : 0 < volume (ball (0 : E) R₀) := Metric.measure_ball_pos volume 0 hR₀_pos
  have hvR_lt : volume (ball (0 : E) R₀) < ⊤ := measure_ball_lt_top
  set vR : ℝ := (volume (ball (0 : E) R₀)).toReal
  have hvR_real_pos : 0 < vR := ENNReal.toReal_pos hvR_pos.ne' hvR_lt.ne
  set B₀ : ℝ := R₀ * vR ^ (1 / d)
  have hB₀_pos : 0 < B₀ := mul_pos hR₀_pos (Real.rpow_pos_of_pos hvR_real_pos _)
  set t₀ : ℝ := (2 * Cpd / (μ * v₀)) ^ (1 / εpd)
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos (by positivity) _
  have hCt₀ : Cpd * t₀ ^ (-εpd) = μ * v₀ / 2 := by
    have hpow : t₀ ^ (-εpd) = (2 * Cpd / (μ * v₀))⁻¹ := by
      simp only [t₀]
      rw [← Real.rpow_mul (by positivity)]
      have hmul : 1 / εpd * (-εpd) = -1 := by field_simp [hεpd.ne']
      rw [hmul, Real.rpow_neg_one]
    rw [hpow]
    field_simp [hCpd.ne', hμ.ne', hv₀_real_pos.ne']
  set cDens : ℝ := 1 / t₀
  set cRhs : ℝ := B₀ / (ε₀pd * R₀ ^ 2)
  refine ⟨cDens, cRhs, by positivity, by positivity, ?_⟩
  intro lam Lam R K δ x₀ a u hR hK _hδ ha hLam hcont hu hnonneg hsuper hdens x₁ hx₁
  have hlam : 0 < lam := ha.pos
  by_contra hlt
  rw [not_le] at hlt
  have hx₁_nn : 0 ≤ u x₁ := hnonneg x₁ (ball_subset_closedBall (ball_subset_ball (by linarith) hx₁))
  have hterm_nn : 0 ≤ cRhs * (R ^ 2 * K / lam) := by positivity
  set σ : ℝ := (u x₁ + cRhs * (R ^ 2 * K / lam) + cDens * δ) / 2
  have hσ_pos : 0 < σ := by simp only [σ]; linarith
  have hu₁_le_σ : u x₁ ≤ σ := by simp only [σ]; linarith
  have hterm_le_σ : cRhs * (R ^ 2 * K / lam) ≤ σ := by simp only [σ]; linarith
  have hσ_lt : σ < cDens * δ := by simp only [σ]; linarith
  set c₀ : E := WithLp.toLp 2 (fun _ : Fin (n + 1) => (2⁻¹ : ℝ))
  set s : ℝ := R / R₀
  have hs_pos : 0 < s := div_pos hR hR₀_pos
  let Φ : E → E := fun y => x₀ + s • (y - c₀)
  have hΦ_dist : ∀ y : E, dist (Φ y) x₀ = s * dist y c₀ := fun y => by
    simp only [Φ, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le]
  have hΦ_ball : ∀ r > 0, Φ ⁻¹' ball x₀ (s * r) = ball c₀ r := fun r _ => by
    ext y; simp only [mem_preimage, mem_ball, hΦ_dist]
    exact mul_lt_mul_iff_right₀ hs_pos
  have hΦ_ballR : ∀ y ∈ ball c₀ R₀, Φ y ∈ ball x₀ R := fun y hy => by
    rw [mem_ball, hΦ_dist]; rw [mem_ball] at hy
    calc s * dist y c₀ < s * R₀ := mul_lt_mul_of_pos_left hy hs_pos
      _ = R := by simp [s, div_mul_cancel₀ _ hR₀_pos.ne']
  have hΦ_clR : ∀ y ∈ closedBall c₀ R₀, Φ y ∈ closedBall x₀ R := fun y hy => by
    rw [mem_closedBall, hΦ_dist]; rw [mem_closedBall] at hy
    calc s * dist y c₀ ≤ s * R₀ := mul_le_mul_of_nonneg_left hy hs_pos.le
      _ = R := by simp [s, div_mul_cancel₀ _ hR₀_pos.ne']
  let v : E → ℝ := fun y => u (Φ y) / σ
  let a' : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun y => a (Φ y)
  have hΦ_pre_vol : ∀ S : Set E,
      volume (Φ ⁻¹' S) = ENNReal.ofReal (|s ^ Module.finrank ℝ E|⁻¹) * volume S := fun S => by
    have hcomp : Φ ⁻¹' S =
        (fun y => y + (-c₀)) ⁻¹' ((s • ·) ⁻¹' ((fun z => x₀ + z) ⁻¹' S)) := by
      ext y; simp [Φ, sub_eq_add_neg]
    rw [hcomp, measure_preimage_add_right, Measure.addHaar_preimage_smul volume hs_pos.ne',
      measure_preimage_add, abs_inv]
  have hsr : s * (1 / 2) = R / (8 * √(n + 1 : ℝ)) := by
    simp only [s, R₀, d]; ring
  set Q₀ : Set E := WithLp.ofLp ⁻¹' dyadicCube (0 : ℤ) (fun _ : Fin (n + 1) => (0 : ℤ))
  have hball_sub_Q₀ : ball c₀ (1 / 2) ⊆ Q₀ := by
    intro y hy
    have h := toLp_preimage_ball_subset_dyadicCube (ι := Fin (n + 1)) (0 : ℤ) 0
    have hy' : y.ofLp ∈ WithLp.toLp 2 ⁻¹' ball
        (WithLp.toLp 2 fun _ : Fin (n + 1) => ((0 : ℤ) + 2⁻¹ : ℝ) * 2 ^ (0 : ℤ))
        (2 ^ (0 : ℤ) / 2) := by
      simpa [c₀] using hy
    exact h hy'
  have hvol_Q₀ : volume Q₀ = 1 := by
    have hp := (PiLp.volume_preserving_ofLp (Fin (n + 1))).measure_preimage
      (measurableSet_dyadicCube (0 : ℤ) (0 : Fin (n + 1) → ℤ)).nullMeasurableSet
    rw [show Q₀ = WithLp.ofLp ⁻¹' dyadicCube (0 : ℤ) 0 from rfl, hp, volume_dyadicCube]
    simp
  have hvol_ball_half : volume (ball c₀ (1 / 2)) = ENNReal.ofReal v₀ := by
    have htr : ball c₀ (1 / 2) = (fun y => y + (-c₀)) ⁻¹' ball (0 : E) (1 / 2) := by
      ext y; simp [mem_ball, dist_eq_norm, sub_eq_add_neg]
    rw [htr, measure_preimage_add_right, ENNReal.ofReal_toReal hv₀_lt.ne]
  have hdens_v : ENNReal.ofReal (μ * v₀) ≤ volume ({y | t₀ ≤ v y} ∩ Q₀) := by
    have hmul := mul_le_mul' (le_refl (ENNReal.ofReal (|s ^ Module.finrank ℝ E|⁻¹))) hdens
    rw [mul_left_comm, ← hΦ_pre_vol, ← hΦ_pre_vol] at hmul
    rw [← hsr, hΦ_ball (1 / 2) (by norm_num), hvol_ball_half,
      ← ENNReal.ofReal_mul hμ.le] at hmul
    refine hmul.trans (measure_mono ?_)
    rintro y ⟨hδu, hyb⟩
    have ht₀_le_v : t₀ ≤ v y := by
      have hδ_lt : t₀ * σ < δ := by
        have h1 := mul_lt_mul_of_pos_left hσ_lt ht₀_pos
        simpa [cDens, mul_inv_cancel_left₀ ht₀_pos.ne'] using h1
      exact (le_div_iff₀ hσ_pos).2 (hδ_lt.le.trans hδu)
    have hyc : y ∈ ball c₀ (1 / 2) := by
      rwa [← hΦ_ball (1 / 2) (by norm_num)]
    exact ⟨ht₀_le_v, hball_sub_Q₀ hyc⟩
  have hR₀_eq : 4 * (2 : ℝ) ^ (0 : ℤ) * √(Fintype.card (Fin (n + 1))) ≤ R₀ := by
    simp [R₀, d]
  have hc₀_eq : c₀ = WithLp.toLp 2
      (fun _ : Fin (n + 1) => (((0 : ℤ) : ℝ) + 2⁻¹) * 2 ^ (0 : ℤ)) := by
    ext i; simp [c₀]
  have ha' : UniformlyEllipticOn (ball c₀ R₀) a' lam Lam := by
    rw [uniformlyEllipticOn_iff] at ha ⊢
    exact ⟨ha.1, ha.2.1, fun y hy => ha.2.2 (hΦ_ballR y hy)⟩
  have hcont_v : ContinuousOn v (closedBall c₀ R₀) :=
    (hcont.comp (by fun_prop : Continuous Φ).continuousOn hΦ_clR).div_const σ
  have hv_c2 : ContDiffOn ℝ 2 v (ball c₀ R₀) := by
    have hΦ_c2 : ContDiff ℝ 2 Φ :=
      contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul s)
    exact (hu.comp hΦ_c2.contDiffOn hΦ_ballR).div_const σ
  have hv_nn : ∀ y ∈ closedBall c₀ R₀, 0 ≤ v y := fun y hy =>
    div_nonneg (hnonneg (Φ y) (hΦ_clR y hy)) hσ_pos.le
  set Kv : ℝ := s ^ 2 * K / σ
  have hKv_nn : 0 ≤ Kv := by positivity
  have hv_super : ∀ y ∈ ball c₀ R₀,
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        a' y i j * _root_.fderiv ℝ (_root_.fderiv ℝ v) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ Kv := fun y hy => by
    have hD2 : ∀ i j : Fin (n + 1),
        _root_.fderiv ℝ (_root_.fderiv ℝ v) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        (s ^ 2 / σ) * _root_.fderiv ℝ (_root_.fderiv ℝ u) (Φ y)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun i j => by
      have hΦ_c2 : ContDiff ℝ 2 Φ :=
        contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul s)
      have huΦ_c2 : ContDiffOn ℝ 2 (fun t => u (Φ t)) (ball c₀ R₀) :=
        hu.comp hΦ_c2.contDiffOn hΦ_ballR
      have h1 : _root_.fderiv ℝ v =ᶠ[𝓝 y]
          fun z => σ⁻¹ • _root_.fderiv ℝ (fun t => u (Φ t)) z := by
        filter_upwards [isOpen_ball.mem_nhds hy] with z hz
        have hd : DifferentiableAt ℝ (fun t => u (Φ t)) z :=
          (huΦ_c2.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
        have hveq : v = fun t => σ⁻¹ * u (Φ t) := by funext t; simp [v, div_eq_inv_mul]
        rw [hveq]
        exact fderiv_const_mul hd σ⁻¹
      have hd2 : DifferentiableAt ℝ (_root_.fderiv ℝ (fun t => u (Φ t))) y :=
        ((huΦ_c2.contDiffAt (isOpen_ball.mem_nhds hy)).fderiv_right (m := 1)
          (by norm_num)).differentiableAt one_ne_zero
      have h2 : _root_.fderiv ℝ (_root_.fderiv ℝ v) y =
          σ⁻¹ • _root_.fderiv ℝ (_root_.fderiv ℝ (fun t => u (Φ t))) y := by
        rw [h1.fderiv_eq]
        exact fderiv_const_smul hd2 σ⁻¹
      rw [h2, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul,
        fderiv_fderiv_comp_affine_scale isOpen_ball hu (hΦ_ballR y hy)]
      ring
    calc ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          a' y i j * _root_.fderiv ℝ (_root_.fderiv ℝ v) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
        = (s ^ 2 / σ) * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            a (Φ y) i j * _root_.fderiv ℝ (_root_.fderiv ℝ u) (Φ y)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
          simp_rw [hD2, a', Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (s ^ 2 / σ) * K :=
          mul_le_mul_of_nonneg_left (hsuper (Φ y) (hΦ_ballR y hy)) (by positivity)
      _ = Kv := by simp only [Kv]; ring
  have hLp : ENNReal.ofReal R₀ *
      eLpNorm (fun _ : E => (Kv)⁺) (Fintype.card (Fin (n + 1)))
        (volume.restrict (ball c₀ R₀)) ≤ ENNReal.ofReal (ε₀pd * lam) := by
    have hp0 : (Fintype.card (Fin (n + 1)) : ℝ≥0∞) ≠ 0 := by simp
    have hptop : (Fintype.card (Fin (n + 1)) : ℝ≥0∞) ≠ ∞ := by simp
    rw [posPart_eq_self.2 hKv_nn, eLpNorm_const' Kv hp0 hptop]
    have hmu : (volume.restrict (ball c₀ R₀)) univ = ENNReal.ofReal vR := by
      rw [Measure.restrict_apply_univ]
      have htr : ball c₀ R₀ = (fun y => y + (-c₀)) ⁻¹' ball (0 : E) R₀ := by
        ext y; simp [mem_ball, dist_eq_norm, sub_eq_add_neg]
      rw [htr, measure_preimage_add_right, ENNReal.ofReal_toReal hvR_lt.ne]
    have hcard_toReal : ((Fintype.card (Fin (n + 1)) : ℝ≥0∞)).toReal = d := by
      rw [Fintype.card_fin, ENNReal.toReal_natCast]
      simp [d]
    rw [hmu, Real.eNorm_eq_ofReal hKv_nn, one_div]
    have hpow_eq : (ENNReal.ofReal vR) ^ ((Fintype.card (Fin (n + 1)) : ℝ≥0∞)).toReal⁻¹ =
        ENNReal.ofReal (vR ^ (1 / d)) := by
      rw [hcard_toReal, ← one_div, ENNReal.ofReal_rpow_of_pos hvR_real_pos]
    rw [hpow_eq, ← ENNReal.ofReal_mul hKv_nn, ← ENNReal.ofReal_mul hR₀_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcalc : R₀ * (Kv * vR ^ (1 / d)) = B₀ * (s ^ 2 * K / σ) := by
      simp only [B₀, Kv]; ring
    rw [hcalc]
    have hle1 : B₀ * (s ^ 2 * K) = (ε₀pd * lam) * (cRhs * (R ^ 2 * K / lam)) := by
      simp only [cRhs, s]
      field_simp [hε₀pd.ne', hR₀_pos.ne', hlam.ne']
    rw [mul_div_assoc', hle1]
    exact (div_le_iff₀ hσ_pos).2 (mul_le_mul_of_nonneg_left hterm_le_σ (by positivity))
  have hex_v : ∃ y ∈ ball c₀ (2 * (2 : ℝ) ^ (0 : ℤ) * √(Fintype.card (Fin (n + 1)))), v y ≤ 1 := by
    let y₁ : E := c₀ + s⁻¹ • (x₁ - x₀)
    have hΦy₁ : Φ y₁ = x₁ := by
      simp [Φ, y₁, smul_smul, mul_inv_cancel₀ hs_pos.ne']
    have hy₁_mem : y₁ ∈ ball c₀ (2 * (2 : ℝ) ^ (0 : ℤ) * √(Fintype.card (Fin (n + 1)))) := by
      rw [mem_ball, dist_eq_norm]
      rw [mem_ball, dist_eq_norm] at hx₁
      have hsub : y₁ - c₀ = s⁻¹ • (x₁ - x₀) := by simp [y₁]
      rw [hsub, norm_smul, Real.norm_of_nonneg (inv_pos.2 hs_pos).le]
      have hrhs : 2 * (2 : ℝ) ^ (0 : ℤ) * √(Fintype.card (Fin (n + 1))) = s⁻¹ * (R / 2) := by
        simp only [zpow_zero, mul_one, Fintype.card_fin, s, R₀, d]
        field_simp [hR.ne', hR₀_pos.ne']
        norm_num
      rw [hrhs]
      exact mul_lt_mul_of_pos_left hx₁ (inv_pos.2 hs_pos)
    refine ⟨y₁, hy₁_mem, ?_⟩
    simp only [v, hΦy₁]
    exact (div_le_one hσ_pos).2 hu₁_le_σ
  have hpd := Hpd hc₀_eq hR₀_eq ha' hLam hcont_v hv_c2 hv_nn hv_super hLp hex_v ht₀_pos
  rw [show WithLp.ofLp ⁻¹' dyadicCube (0 : ℤ) (fun _ : Fin (n + 1) => (0 : ℤ)) = Q₀ from rfl,
    hvol_Q₀, mul_one, hCt₀] at hpd
  have hcontra := hdens_v.trans hpd
  have hle_real := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hcontra
  linarith [mul_pos hμ hv₀_real_pos]

/-! ### 2. Krylov Finite Direction Decomposition of Symmetric Elliptic Matrices -/

private lemma rankOne_symm_basis_decomp (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hMsym : Mᵀ = M) (c : ℝ) (i j : Fin (n + 1)) :
    M i j =
      (∑ k : Fin (n + 1), (M k k - (n : ℝ) * c) *
        ((EuclideanSpace.single k (1 : ℝ) : E) i * (EuclideanSpace.single k (1 : ℝ) : E) j)) +
      (∑ p : {q : Fin (n + 1) × Fin (n + 1) // q.1 < q.2},
        (c + M p.1.1 p.1.2) *
          ((((√2)⁻¹ • (EuclideanSpace.single p.1.1 (1 : ℝ) +
              EuclideanSpace.single p.1.2 (1 : ℝ)) : E) i) *
           (((√2)⁻¹ • (EuclideanSpace.single p.1.1 (1 : ℝ) +
              EuclideanSpace.single p.1.2 (1 : ℝ)) : E) j))) +
      (∑ p : {q : Fin (n + 1) × Fin (n + 1) // q.1 < q.2},
        (c - M p.1.1 p.1.2) *
          ((((√2)⁻¹ • (EuclideanSpace.single p.1.1 (1 : ℝ) -
              EuclideanSpace.single p.1.2 (1 : ℝ)) : E) i) *
           (((√2)⁻¹ • (EuclideanSpace.single p.1.1 (1 : ℝ) -
              EuclideanSpace.single p.1.2 (1 : ℝ)) : E) j))) := by
  have hsqrt : (√(2 : ℝ))⁻¹ * (√(2 : ℝ))⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hpair : ∀ p : {q : Fin (n + 1) × Fin (n + 1) // q.1 < q.2},
      (c + M p.1.1 p.1.2) *
          ((((√2)⁻¹ • (EuclideanSpace.single p.1.1 (1 : ℝ) +
              EuclideanSpace.single p.1.2 (1 : ℝ)) : E) i) *
           (((√2)⁻¹ • (EuclideanSpace.single p.1.1 (1 : ℝ) +
              EuclideanSpace.single p.1.2 (1 : ℝ)) : E) j)) +
      (c - M p.1.1 p.1.2) *
          ((((√2)⁻¹ • (EuclideanSpace.single p.1.1 (1 : ℝ) -
              EuclideanSpace.single p.1.2 (1 : ℝ)) : E) i) *
           (((√2)⁻¹ • (EuclideanSpace.single p.1.1 (1 : ℝ) -
              EuclideanSpace.single p.1.2 (1 : ℝ)) : E) j)) =
      c * ((if p.1.1 = i then (1 : ℝ) else 0) * (if p.1.1 = j then 1 else 0) +
           (if p.1.2 = i then 1 else 0) * (if p.1.2 = j then 1 else 0)) +
      M p.1.1 p.1.2 * ((if p.1.1 = i then 1 else 0) * (if p.1.2 = j then 1 else 0) +
           (if p.1.2 = i then 1 else 0) * (if p.1.1 = j then 1 else 0)) := fun p => by
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.ofLp_single,
      Pi.single_apply, smul_eq_mul]
    set a₁ : ℝ := if i = p.1.1 then 1 else 0
    set a₂ : ℝ := if i = p.1.2 then 1 else 0
    set b₁ : ℝ := if j = p.1.1 then 1 else 0
    set b₂ : ℝ := if j = p.1.2 then 1 else 0
    have ha₁ : (if p.1.1 = i then (1 : ℝ) else 0) = a₁ := by simp [a₁, eq_comm]
    have ha₂ : (if p.1.2 = i then (1 : ℝ) else 0) = a₂ := by simp [a₂, eq_comm]
    have hb₁ : (if p.1.1 = j then (1 : ℝ) else 0) = b₁ := by simp [b₁, eq_comm]
    have hb₂ : (if p.1.2 = j then (1 : ℝ) else 0) = b₂ := by simp [b₂, eq_comm]
    rw [ha₁, ha₂, hb₁, hb₂]
    calc (c + M p.1.1 p.1.2) * ((√2)⁻¹ * (a₁ + a₂) * ((√2)⁻¹ * (b₁ + b₂))) +
          (c - M p.1.1 p.1.2) * ((√2)⁻¹ * (a₁ - a₂) * ((√2)⁻¹ * (b₁ - b₂)))
        = ((√2)⁻¹ * (√2)⁻¹) * ((c + M p.1.1 p.1.2) * ((a₁ + a₂) * (b₁ + b₂)) +
            (c - M p.1.1 p.1.2) * ((a₁ - a₂) * (b₁ - b₂))) := by ring
      _ = (2 : ℝ)⁻¹ * (2 * c * (a₁ * b₁ + a₂ * b₂) + 2 * M p.1.1 p.1.2 * (a₁ * b₂ + a₂ * b₁)) := by
          rw [hsqrt]; ring
      _ = c * (a₁ * b₁ + a₂ * b₂) + M p.1.1 p.1.2 * (a₁ * b₂ + a₂ * b₁) := by ring
  rw [add_assoc, ← Finset.sum_add_distrib]
  simp_rw [hpair, Finset.sum_add_distrib]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hdiag : ∑ k : Fin (n + 1), (M k k - (n : ℝ) * c) *
        ((EuclideanSpace.single k (1 : ℝ) : E) i * (EuclideanSpace.single k (1 : ℝ) : E) j) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        simp only [PiLp.ofLp_single, Pi.single_apply]
        by_cases hki : i = k
        · subst hki; simp [hij.ne']
        · simp [hki]
    have hc_sum : ∑ p : {q : Fin (n + 1) × Fin (n + 1) // q.1 < q.2},
        c * ((if p.1.1 = i then (1 : ℝ) else 0) * (if p.1.1 = j then 1 else 0) +
             (if p.1.2 = i then 1 else 0) * (if p.1.2 = j then 1 else 0)) = 0 :=
      Finset.sum_eq_zero fun p _ => by
        have h1 : (if p.1.1 = i then (1 : ℝ) else 0) * (if p.1.1 = j then 1 else 0) = 0 := by
          split_ifs with h1 h2
          · exact absurd (h1.symm.trans h2) hij.ne
          · ring
          · ring
          · ring
        have h2 : (if p.1.2 = i then (1 : ℝ) else 0) * (if p.1.2 = j then 1 else 0) = 0 := by
          split_ifs with h1 h2
          · exact absurd (h1.symm.trans h2) hij.ne
          · ring
          · ring
          · ring
        rw [h1, h2, add_zero, mul_zero]
    have hm_sum : ∑ p : {q : Fin (n + 1) × Fin (n + 1) // q.1 < q.2},
        M p.1.1 p.1.2 * ((if p.1.1 = i then (1 : ℝ) else 0) * (if p.1.2 = j then 1 else 0) +
             (if p.1.2 = i then 1 else 0) * (if p.1.1 = j then 1 else 0)) = M i j := by
      rw [Finset.sum_eq_single (⟨(i, j), hij⟩ : {q : Fin (n + 1) × Fin (n + 1) // q.1 < q.2})]
      · simp [hij.ne, hij.ne']
      · intro p _ hne
        have hp_lt : p.1.1 < p.1.2 := p.2
        have h1 : (if p.1.1 = i then (1 : ℝ) else 0) * (if p.1.2 = j then 1 else 0) = 0 := by
          split_ifs with h1 h2
          · exfalso; exact hne (Subtype.ext (Prod.ext h1 h2))
          · ring
          · ring
          · ring
        have h2 : (if p.1.2 = i then (1 : ℝ) else 0) * (if p.1.1 = j then 1 else 0) = 0 := by
          split_ifs with h1 h2
          · exfalso; subst h1; subst h2; exact absurd (lt_trans hp_lt hij) (lt_irrefl _)
          · ring
          · ring
          · ring
        rw [h1, h2, add_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdiag, hc_sum, hm_sum, zero_add, zero_add]
  · have hdiag : ∑ k : Fin (n + 1), (M k k - (n : ℝ) * c) *
        ((EuclideanSpace.single k (1 : ℝ) : E) i * (EuclideanSpace.single k (1 : ℝ) : E) i) =
        M i i - (n : ℝ) * c := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hm_sum : ∑ p : {q : Fin (n + 1) × Fin (n + 1) // q.1 < q.2},
        M p.1.1 p.1.2 * ((if p.1.1 = i then (1 : ℝ) else 0) * (if p.1.2 = i then 1 else 0) +
             (if p.1.2 = i then 1 else 0) * (if p.1.1 = i then 1 else 0)) = 0 :=
      Finset.sum_eq_zero fun p _ => by
        have hne : p.1.1 ≠ p.1.2 := p.2.ne
        split_ifs with h1 h2
        · exact absurd (h1.trans h2.symm) hne
        · ring
        · ring
        · ring
    have hc_sum : ∑ p : {q : Fin (n + 1) × Fin (n + 1) // q.1 < q.2},
        c * ((if p.1.1 = i then (1 : ℝ) else 0) * (if p.1.1 = i then 1 else 0) +
             (if p.1.2 = i then 1 else 0) * (if p.1.2 = i then 1 else 0)) = (n : ℝ) * c := by
      rw [← Finset.mul_sum]
      have hterm : ∀ p : {q : Fin (n + 1) × Fin (n + 1) // q.1 < q.2},
          (if p.1.1 = i then (1 : ℝ) else 0) * (if p.1.1 = i then 1 else 0) +
          (if p.1.2 = i then 1 else 0) * (if p.1.2 = i then 1 else 0) =
          (if p.1.1 = i then (1 : ℝ) else 0) + (if p.1.2 = i then 1 else 0) := fun p => by
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_boole]
      have hcard1 : (Finset.univ.filter (fun p : {q : Fin (n + 1) × Fin (n + 1) // q.1 < q.2} =>
          p.1.1 = i)).card = (Finset.univ.filter (fun k : Fin (n + 1) => i < k)).card := by
        refine Finset.card_bij (fun p _ => p.1.2) ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rw [← hp]; exact p.2
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          exact Subtype.ext (Prod.ext (hp₁.trans hp₂.symm) heq)
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact ⟨⟨(i, k), hk⟩, by simp, rfl⟩
      have hcard2 : (Finset.univ.filter (fun p : {q : Fin (n + 1) × Fin (n + 1) // q.1 < q.2} =>
          p.1.2 = i)).card = (Finset.univ.filter (fun k : Fin (n + 1) => k < i)).card := by
        refine Finset.card_bij (fun p _ => p.1.1) ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rw [← hp]; exact p.2
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          exact Subtype.ext (Prod.ext heq (hp₁.trans hp₂.symm))
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact ⟨⟨(k, i), hk⟩, by simp, rfl⟩
      have htot : (Finset.univ.filter (fun k : Fin (n + 1) => i < k)).card +
          (Finset.univ.filter (fun k : Fin (n + 1) => k < i)).card = n := by
        have hdisj : Disjoint (Finset.univ.filter (fun k : Fin (n + 1) => i < k))
            (Finset.univ.filter (fun k : Fin (n + 1) => k < i)) :=
          Finset.disjoint_filter.2 fun k _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _)
        have hunion : Finset.univ.filter (fun k : Fin (n + 1) => i < k) ∪
            Finset.univ.filter (fun k : Fin (n + 1) => k < i) = Finset.univ.erase i := by
          ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase, and_true]
          exact ⟨fun h => h.elim (fun h => h.ne') (fun h => h.ne),
            fun h => (ne_iff_lt_or_gt.1 h).symm⟩
        rw [← Finset.card_union_of_disjoint hdisj, hunion,
          Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_fin]
        omega
      rw [hcard1, hcard2]
      have hcast : ((Finset.univ.filter (fun k : Fin (n + 1) => i < k)).card : ℝ) +
          ((Finset.univ.filter (fun k : Fin (n + 1) => k < i)).card : ℝ) = (n : ℝ) := by
        exact_mod_cast htot
      rw [hcast, mul_comm]
    rw [hdiag, hc_sum, hm_sum]; ring
  · have hdiag : ∑ k : Fin (n + 1), (M k k - (n : ℝ) * c) *
        ((EuclideanSpace.single k (1 : ℝ) : E) i * (EuclideanSpace.single k (1 : ℝ) : E) j) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        simp only [PiLp.ofLp_single, Pi.single_apply]
        by_cases hki : i = k
        · subst hki; simp [hji.ne]
        · simp [hki]
    have hc_sum : ∑ p : {q : Fin (n + 1) × Fin (n + 1) // q.1 < q.2},
        c * ((if p.1.1 = i then (1 : ℝ) else 0) * (if p.1.1 = j then 1 else 0) +
             (if p.1.2 = i then 1 else 0) * (if p.1.2 = j then 1 else 0)) = 0 :=
      Finset.sum_eq_zero fun p _ => by
        have h1 : (if p.1.1 = i then (1 : ℝ) else 0) * (if p.1.1 = j then 1 else 0) = 0 := by
          split_ifs with h1 h2
          · exact absurd (h1.symm.trans h2) hji.ne'
          · ring
          · ring
          · ring
        have h2 : (if p.1.2 = i then (1 : ℝ) else 0) * (if p.1.2 = j then 1 else 0) = 0 := by
          split_ifs with h1 h2
          · exact absurd (h1.symm.trans h2) hji.ne'
          · ring
          · ring
          · ring
        rw [h1, h2, add_zero, mul_zero]
    have hm_sum : ∑ p : {q : Fin (n + 1) × Fin (n + 1) // q.1 < q.2},
        M p.1.1 p.1.2 * ((if p.1.1 = i then (1 : ℝ) else 0) * (if p.1.2 = j then 1 else 0) +
             (if p.1.2 = i then 1 else 0) * (if p.1.1 = j then 1 else 0)) = M i j := by
      rw [Finset.sum_eq_single (⟨(j, i), hji⟩ : {q : Fin (n + 1) × Fin (n + 1) // q.1 < q.2})]
      · have hsym_ji : M j i = M i j := by
          have := congrFun (congrFun hMsym i) j; simpa [Matrix.transpose_apply] using this
        simp [hji.ne, hji.ne', hsym_ji]
      · intro p _ hne
        have hp_lt : p.1.1 < p.1.2 := p.2
        have h1 : (if p.1.1 = i then (1 : ℝ) else 0) * (if p.1.2 = j then 1 else 0) = 0 := by
          split_ifs with h1 h2
          · exfalso; subst h1; subst h2; exact absurd (lt_trans hp_lt hji) (lt_irrefl _)
          · ring
          · ring
          · ring
        have h2 : (if p.1.2 = i then (1 : ℝ) else 0) * (if p.1.1 = j then 1 else 0) = 0 := by
          split_ifs with h1 h2
          · exfalso; exact hne (Subtype.ext (Prod.ext h2 h1))
          · ring
          · ring
          · ring
        rw [h1, h2, add_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdiag, hc_sum, hm_sum, zero_add, zero_add]

private lemma norm_pair_dir_add {i j : Fin (n + 1)} (hij : i < j) :
    ‖((√2)⁻¹ • (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ)) : E)‖ = 1 := by
  have hsq : ‖((√2)⁻¹ • (EuclideanSpace.single i (1 : ℝ) +
      EuclideanSpace.single j (1 : ℝ)) : E)‖ ^ 2 = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq]
    have hsum : ∑ k : Fin (n + 1),
        ‖((EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ) : E) k)‖ ^ 2 = 2 := by
      have h1 : ∑ k : Fin (n + 1),
          ‖((EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ) : E) k)‖ ^ 2 =
          ∑ k ∈ ({i, j} : Finset (Fin (n + 1))),
            ‖((EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ) : E) k)‖ ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [PiLp.add_apply, hk.1, hk.2]
      rw [h1, Finset.sum_pair hij.ne]
      simp [PiLp.add_apply, hij.ne, hij.ne']
      norm_num
    rw [hsum]; norm_num
  nlinarith [norm_nonneg ((√2)⁻¹ • (EuclideanSpace.single i (1 : ℝ) +
    EuclideanSpace.single j (1 : ℝ)) : E)]

private lemma norm_pair_dir_sub {i j : Fin (n + 1)} (hij : i < j) :
    ‖((√2)⁻¹ • (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)) : E)‖ = 1 := by
  have hsq : ‖((√2)⁻¹ • (EuclideanSpace.single i (1 : ℝ) -
      EuclideanSpace.single j (1 : ℝ)) : E)‖ ^ 2 = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq]
    have hsum : ∑ k : Fin (n + 1),
        ‖((EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ) : E) k)‖ ^ 2 = 2 := by
      have h1 : ∑ k : Fin (n + 1),
          ‖((EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ) : E) k)‖ ^ 2 =
          ∑ k ∈ ({i, j} : Finset (Fin (n + 1))),
            ‖((EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ) : E) k)‖ ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [PiLp.sub_apply, hk.1, hk.2]
      rw [h1, Finset.sum_pair hij.ne]
      simp [PiLp.sub_apply, hij.ne, hij.ne']
      norm_num
    rw [hsum]; norm_num
  nlinarith [norm_nonneg ((√2)⁻¹ • (EuclideanSpace.single i (1 : ℝ) -
    EuclideanSpace.single j (1 : ℝ)) : E)]

/-- **Krylov finite direction decomposition**: for `0 < lam ≤ Lam`, there exists a finite set of
unit vectors `γ : Fin L → E` (`0 < L`) and constants `0 < lamS ≤ LamS` such that:
1. Every symmetric matrix `A` with ellipticity bounds `(lam, Lam)` decomposes as
   `A_{ij} = ∑ l, c l * (γ l i * γ l j)` with `c l ∈ [lamS, LamS]`.
2. Every symmetric bilinear form `B` satisfies `|B eᵢ eⱼ| ≤ ∑ l, |B (γ l) (γ l)|`. -/
theorem exists_krylov_direction_decomp {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ (L : ℕ) (γ : Fin L → E) (lamS LamS : ℝ),
      0 < L ∧ (∀ l, ‖γ l‖ = 1) ∧ 0 < lamS ∧ lamS ≤ LamS ∧
      (∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
        Aᵀ = A →
        (∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
        (∀ η ξ : E, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖) →
        ∃ c : Fin L → ℝ, (∀ l, lamS ≤ c l ∧ c l ≤ LamS) ∧
          ∀ i j : Fin (n + 1), A i j = ∑ l : Fin L, c l * (γ l i * γ l j)) ∧
      (∀ (B : Bilin), (∀ v w : E, B v w = B w v) →
        ∀ i j : Fin (n + 1),
          |B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
            ∑ l : Fin L, |B (γ l) (γ l)|) := by
  set ε : ℝ := lam / (16 * ((n + 1 : ℝ) ^ 2) * Lam)
  have hLam_pos : 0 < Lam := hlam.trans_le hlamLam
  have hε_pos : 0 < ε := by positivity
  have hcomp : IsCompact (sphere (0 : E) 1) := isCompact_sphere 0 1
  obtain ⟨Snet, hSnet_sub, hSnet_cov⟩ :=
    hcomp.elim_nhds_subcover (fun x => ball x ε) (fun x _ => ball_mem_nhds x hε_pos)
  let Pairs := {q : Fin (n + 1) × Fin (n + 1) // q.1 < q.2}
  let Idx := (Fin (n + 1) ⊕ Pairs) ⊕ (Pairs ⊕ Snet)
  let eIdx : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  set L : ℕ := Fintype.card Idx
  have hL_pos : 0 < L := by
    have : Nonempty Idx := ⟨Sum.inl (Sum.inl 0)⟩
    exact Fintype.card_pos
  let γIdx : Idx → E := fun idx =>
    match idx with
    | Sum.inl (Sum.inl i) => EuclideanSpace.single i 1
    | Sum.inl (Sum.inr p) =>
        (√2)⁻¹ • (EuclideanSpace.single p.1.1 1 + EuclideanSpace.single p.1.2 1)
    | Sum.inr (Sum.inl p) =>
        (√2)⁻¹ • (EuclideanSpace.single p.1.1 1 - EuclideanSpace.single p.1.2 1)
    | Sum.inr (Sum.inr s) => s.1
  let γ : Fin L → E := fun l => γIdx (eIdx.symm l)
  have hγ_norm : ∀ l : Fin L, ‖γ l‖ = 1 := fun l => by
    simp only [γ]
    rcases eIdx.symm l with (i | p) | (p | s)
    · simp [γIdx, PiLp.norm_single]
    · exact norm_pair_dir_add p.2
    · exact norm_pair_dir_sub p.2
    · have hs : s.1 ∈ sphere (0 : E) 1 := hSnet_sub s.1 s.2
      simpa [γIdx, mem_sphere_zero_iff_norm] using hs
  set η : ℝ := lam / (4 * (L : ℝ))
  have hη_pos : 0 < η := by positivity
  set lamS : ℝ := η
  set LamS : ℝ := η + ((n + 1 : ℝ) + 1) * Lam
  have hlamS_le : lamS ≤ LamS := by
    simp only [lamS, LamS]
    have : 0 ≤ ((n + 1 : ℝ) + 1) * Lam := by positivity
    linarith
  refine ⟨L, γ, lamS, LamS, hL_pos, hγ_norm, hη_pos, hlamS_le, ?_, ?_⟩
  · intro A hAsym hAlow hAup
    let Sbase : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun i j => ∑ l : Fin L, η * (γ l i * γ l j)
    have hSbase_sym : Sbaseᵀ = Sbase := by
      ext i j; simp only [Matrix.transpose_apply, Sbase, Matrix.of_apply]
      exact Finset.sum_congr rfl fun l _ => by ring
    have hSbase_qf : ∀ ξ : E, Sbase.toQuadraticForm' ξ ≤ (lam / 4) * ‖ξ‖ ^ 2 := fun ξ => by
      have hqf : Sbase.toQuadraticForm' ξ = ∑ l : Fin L, η * ⟪γ l, ξ⟫ ^ 2 := by
        simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Sbase, Matrix.of_apply,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
        have h1 : ∀ l : Fin L, η * (∑ i : Fin (n + 1), ξ i * γ l i) ^ 2 =
            ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), η * (γ l i * γ l j) * (ξ i * ξ j) := fun l => by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hqf]
      calc ∑ l : Fin L, η * ⟪γ l, ξ⟫ ^ 2
          ≤ ∑ _l : Fin L, η * ‖ξ‖ ^ 2 := by
            refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ hη_pos.le
            have hcs : |⟪γ l, ξ⟫| ≤ ‖ξ‖ := by
              have h := abs_real_inner_le_norm (γ l) ξ
              rwa [hγ_norm l, one_mul] at h
            calc ⟪γ l, ξ⟫ ^ 2 = |⟪γ l, ξ⟫| ^ 2 := (sq_abs _).symm
              _ ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
        _ = (L : ℝ) * (η * ‖ξ‖ ^ 2) := by simp
        _ = (lam / 4) * ‖ξ‖ ^ 2 := by
            simp only [η]; field_simp [(Nat.cast_pos.2 hL_pos).ne']
    have hSbase_nn : ∀ ξ : E, 0 ≤ Sbase.toQuadraticForm' ξ := fun ξ => by
      have hqf : Sbase.toQuadraticForm' ξ = ∑ l : Fin L, η * ⟪γ l, ξ⟫ ^ 2 := by
        simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Sbase, Matrix.of_apply,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
        have h1 : ∀ l : Fin L, η * (∑ i : Fin (n + 1), ξ i * γ l i) ^ 2 =
            ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), η * (γ l i * γ l j) * (ξ i * ξ j) := fun l => by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hqf]
      exact Finset.sum_nonneg fun l _ => mul_nonneg hη_pos.le (sq_nonneg _)
    let Atil : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := A - Sbase - (lam / 2) • 1
    have hAtil_sym : Atilᵀ = Atil := by
      simp [Atil, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hAsym,
        hSbase_sym]
    have hAtil_herm : Atil.IsHermitian := by
      rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hAtil_qf_eq : ∀ ξ : E,
        Atil.toQuadraticForm' ξ =
          A.toQuadraticForm' ξ - Sbase.toQuadraticForm' ξ - (lam / 2) * ‖ξ‖ ^ 2 := fun ξ => by
      simp only [Atil, Matrix.toQuadraticForm'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, Matrix.one_mulVec]
      have hnorm : ξ.ofLp ⬝ᵥ ξ.ofLp = ‖ξ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [dotProduct, Real.norm_eq_abs, sq]
      rw [hnorm]
    have hAtil_eig : ∀ m : Fin (n + 1),
        lam / 4 ≤ hAtil_herm.eigenvalues m ∧ hAtil_herm.eigenvalues m ≤ Lam := fun m => by
      set u : E := hAtil_herm.eigenvectorBasis m
      have hu_norm : ‖u‖ = 1 := hAtil_herm.eigenvectorBasis.orthonormal.1 m
      have hev : hAtil_herm.eigenvalues m = Atil.toQuadraticForm' u := by
        rw [hAtil_herm.eigenvalues_eq m]
        simp [u, Matrix.toQuadraticForm'_apply]
      rw [hev, hAtil_qf_eq u]
      have hlow := hAlow u
      have hsb_up := hSbase_qf u
      have hsb_nn := hSbase_nn u
      have hup : A.toQuadraticForm' u ≤ Lam * ‖u‖ ^ 2 := by
        have h := hAup u u
        rw [Matrix.toQuadraticForm'_apply, sq, ← mul_assoc]
        exact (le_abs_self _).trans h
      rw [hu_norm, one_pow, mul_one] at hlow hsb_up hup ⊢
      constructor <;> linarith
    have hsnap_ex : ∀ m : Fin (n + 1),
        ∃ s : Snet, ‖(hAtil_herm.eigenvectorBasis m : E) - s.1‖ < ε := fun m => by
      have hm_sph : (hAtil_herm.eigenvectorBasis m : E) ∈ sphere (0 : E) 1 := by
        simp [hAtil_herm.eigenvectorBasis.orthonormal.1 m]
      have hmem := hSnet_cov hm_sph
      simp only [mem_iUnion] at hmem
      obtain ⟨s, hs, hball⟩ := hmem
      exact ⟨⟨s, hs⟩, by simpa [mem_ball, dist_eq_norm] using hball⟩
    choose snap hsnap using hsnap_ex
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      (lam / 2) • 1 + (Atil - Matrix.of fun i j =>
        ∑ m : Fin (n + 1), hAtil_herm.eigenvalues m * ((snap m).1 i * (snap m).1 j))
    have hMsym : Mᵀ = M := by
      ext i j
      have hAtil_ji : Atil j i = Atil i j := by
        have := congrFun (congrFun hAtil_sym i) j
        simpa [Matrix.transpose_apply] using this
      have h1_ji : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) j i =
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j := by
        simp [Matrix.one_apply, eq_comm]
      simp only [M, Matrix.transpose_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.of_apply, hAtil_ji, h1_ji]
      congr 2
      exact Finset.sum_congr rfl fun m _ => by ring
    have hAtil_spec : ∀ i j : Fin (n + 1),
        Atil i j = ∑ m : Fin (n + 1), hAtil_herm.eigenvalues m *
          ((hAtil_herm.eigenvectorBasis m : E) i * (hAtil_herm.eigenvectorBasis m : E) j) := by
      intro i j
      conv_lhs => rw [hAtil_herm.spectral_theorem]
      simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial,
        Matrix.IsHermitian.eigenvectorUnitary_apply, Function.comp_apply, RCLike.ofReal_real_eq_id,
        id_eq, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact Finset.sum_congr rfl fun m _ => by ring
    have hR_bd : ∀ i j : Fin (n + 1),
        |Atil i j - ∑ m : Fin (n + 1), hAtil_herm.eigenvalues m *
          ((snap m).1 i * (snap m).1 j)| ≤ lam / (8 * (n + 1 : ℝ)) := fun i j => by
      rw [hAtil_spec i j, ← Finset.sum_sub_distrib]
      calc |∑ m : Fin (n + 1), (hAtil_herm.eigenvalues m *
              ((hAtil_herm.eigenvectorBasis m : E) i * (hAtil_herm.eigenvectorBasis m : E) j) -
            hAtil_herm.eigenvalues m * ((snap m).1 i * (snap m).1 j))|
          ≤ ∑ m : Fin (n + 1), |hAtil_herm.eigenvalues m *
              ((hAtil_herm.eigenvectorBasis m : E) i * (hAtil_herm.eigenvectorBasis m : E) j -
                (snap m).1 i * (snap m).1 j)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
            rw [mul_sub]
        _ ≤ ∑ _m : Fin (n + 1), Lam * (2 * ε) := by
            refine Finset.sum_le_sum fun m _ => ?_
            set u : E := hAtil_herm.eigenvectorBasis m
            set v : E := (snap m).1
            have hu1 : ‖u‖ = 1 := hAtil_herm.eigenvectorBasis.orthonormal.1 m
            have hv1 : ‖v‖ = 1 := by
              have h := hSnet_sub (snap m).1 (snap m).2
              simpa [mem_sphere_zero_iff_norm] using h
            have hμ_nn : 0 ≤ hAtil_herm.eigenvalues m := by linarith [(hAtil_eig m).1]
            rw [abs_mul, abs_of_nonneg hμ_nn]
            have hdiff : |u i * u j - v i * v j| ≤ 2 * ε := by
              have hsplit : u i * u j - v i * v j =
                  (u i - v i) * u j + v i * (u j - v j) := by ring
              rw [hsplit]
              have hui : |u i - v i| ≤ ε := by
                have h := PiLp.norm_apply_le (u - v) i
                rw [PiLp.sub_apply, Real.norm_eq_abs] at h
                exact h.trans (hsnap m).le
              have huj : |u j - v j| ≤ ε := by
                have h := PiLp.norm_apply_le (u - v) j
                rw [PiLp.sub_apply, Real.norm_eq_abs] at h
                exact h.trans (hsnap m).le
              have huj1 : |u j| ≤ 1 := by
                simpa [Real.norm_eq_abs, hu1] using PiLp.norm_apply_le u j
              have hvi1 : |v i| ≤ 1 := by
                simpa [Real.norm_eq_abs, hv1] using PiLp.norm_apply_le v i
              calc |(u i - v i) * u j + v i * (u j - v j)|
                  ≤ |(u i - v i) * u j| + |v i * (u j - v j)| := abs_add_le _ _
                _ = |u i - v i| * |u j| + |v i| * |u j - v j| := by rw [abs_mul, abs_mul]
                _ ≤ ε * 1 + 1 * ε := add_le_add
                    (mul_le_mul hui huj1 (abs_nonneg _) hε_pos.le)
                    (mul_le_mul hvi1 huj (abs_nonneg _) zero_le_one)
                _ = 2 * ε := by ring
            exact mul_le_mul (hAtil_eig m).2 hdiff (abs_nonneg _) hLam_pos.le
        _ = (n + 1 : ℝ) * (Lam * (2 * ε)) := by simp
        _ = lam / (8 * (n + 1 : ℝ)) := by
            simp only [ε]
            have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
            field_simp [hn1, hLam_pos.ne']
            ring
    set c₀ : ℝ := lam / (4 * (n + 1 : ℝ))
    let cIdx : Idx → ℝ := fun idx =>
      match idx with
      | Sum.inl (Sum.inl i) => η + (M i i - (n : ℝ) * c₀)
      | Sum.inl (Sum.inr p) => η + (c₀ + M p.1.1 p.1.2)
      | Sum.inr (Sum.inl p) => η + (c₀ - M p.1.1 p.1.2)
      | Sum.inr (Sum.inr s) =>
          η + ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) => snap m = s),
            hAtil_herm.eigenvalues m
    let c : Fin L → ℝ := fun l => cIdx (eIdx.symm l)
    refine ⟨c, fun l => ?_, fun i j => ?_⟩
    · simp only [c]
      rcases eIdx.symm l with (i | p) | (p | s)
      · simp only [cIdx, lamS, LamS]
        have hRii := abs_le.1 (hR_bd i i)
        have hMii : M i i = lam / 2 + (Atil i i - ∑ m : Fin (n + 1),
            hAtil_herm.eigenvalues m * ((snap m).1 i * (snap m).1 i)) := by
          simp [M]
        have hnc : (n : ℝ) * c₀ ≤ lam / 4 := by
          simp only [c₀]
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        have hRle : lam / (8 * (n + 1 : ℝ)) ≤ lam / 8 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        have hnc_nn : 0 ≤ (n : ℝ) * c₀ := by positivity
        have hLam_big : Lam ≤ ((n + 1 : ℝ) + 1) * Lam := by
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        constructor <;> linarith
      · simp only [cIdx, lamS, LamS]
        have hRij := abs_le.1 (hR_bd p.1.1 p.1.2)
        have hMij : M p.1.1 p.1.2 = Atil p.1.1 p.1.2 - ∑ m : Fin (n + 1),
            hAtil_herm.eigenvalues m * ((snap m).1 p.1.1 * (snap m).1 p.1.2) := by
          simp [M, Matrix.one_apply_ne p.2.ne]
        have hc₀_le : c₀ + lam / (8 * (n + 1 : ℝ)) ≤ Lam := by
          have h1 : c₀ + lam / (8 * (n + 1 : ℝ)) = 3 * lam / (8 * (n + 1 : ℝ)) := by
            simp only [c₀]; field_simp [(by positivity : (n + 1 : ℝ) ≠ 0)]; ring
          rw [h1, div_le_iff₀ (by positivity)]
          nlinarith
        have hc₀_low : lam / (8 * (n + 1 : ℝ)) ≤ c₀ := by
          simp only [c₀]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have hLam_big : Lam ≤ ((n + 1 : ℝ) + 1) * Lam := by
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        constructor <;> linarith
      · simp only [cIdx, lamS, LamS]
        have hRij := abs_le.1 (hR_bd p.1.1 p.1.2)
        have hMij : M p.1.1 p.1.2 = Atil p.1.1 p.1.2 - ∑ m : Fin (n + 1),
            hAtil_herm.eigenvalues m * ((snap m).1 p.1.1 * (snap m).1 p.1.2) := by
          simp [M, Matrix.one_apply_ne p.2.ne]
        have hc₀_le : c₀ + lam / (8 * (n + 1 : ℝ)) ≤ Lam := by
          have h1 : c₀ + lam / (8 * (n + 1 : ℝ)) = 3 * lam / (8 * (n + 1 : ℝ)) := by
            simp only [c₀]; field_simp [(by positivity : (n + 1 : ℝ) ≠ 0)]; ring
          rw [h1, div_le_iff₀ (by positivity)]
          nlinarith
        have hc₀_low : lam / (8 * (n + 1 : ℝ)) ≤ c₀ := by
          simp only [c₀]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have hLam_big : Lam ≤ ((n + 1 : ℝ) + 1) * Lam := by
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        constructor <;> linarith
      · simp only [cIdx, lamS, LamS]
        have hsum_nn : 0 ≤ ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) => snap m = s),
            hAtil_herm.eigenvalues m :=
          Finset.sum_nonneg fun m _ => by linarith [(hAtil_eig m).1]
        have hsum_le : ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) => snap m = s),
            hAtil_herm.eigenvalues m ≤ (n + 1 : ℝ) * Lam := by
          calc ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) => snap m = s),
                hAtil_herm.eigenvalues m
              ≤ ∑ m : Fin (n + 1), hAtil_herm.eigenvalues m :=
                Finset.sum_le_univ_sum_of_nonneg fun m => by linarith [(hAtil_eig m).1]
            _ ≤ ∑ _m : Fin (n + 1), Lam := Finset.sum_le_sum fun m _ => (hAtil_eig m).2
            _ = (n + 1 : ℝ) * Lam := by simp
        constructor <;> linarith
    · have hAeq : A i j = Sbase i j + M i j +
          ∑ m : Fin (n + 1), hAtil_herm.eigenvalues m * ((snap m).1 i * (snap m).1 j) := by
        simp only [M, Atil, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply]
        ring
      let cExtra : Idx → ℝ := fun idx =>
        match idx with
        | Sum.inl (Sum.inl k) => M k k - (n : ℝ) * c₀
        | Sum.inl (Sum.inr p) => c₀ + M p.1.1 p.1.2
        | Sum.inr (Sum.inl p) => c₀ - M p.1.1 p.1.2
        | Sum.inr (Sum.inr s) =>
            ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) => snap m = s),
              hAtil_herm.eigenvalues m
      have hcIdx_eq : ∀ idx : Idx, cIdx idx = η + cExtra idx := fun idx => by
        rcases idx with (k | p) | (p | s) <;> rfl
      have hreind : ∑ l : Fin L, c l * (γ l i * γ l j) =
          Sbase i j + ∑ idx : Idx, cExtra idx * (γIdx idx i * γIdx idx j) := by
        have h1 : ∑ l : Fin L, c l * (γ l i * γ l j) =
            ∑ idx : Idx, cIdx idx * (γIdx idx i * γIdx idx j) :=
          Fintype.sum_equiv eIdx.symm _ _ fun _ => rfl
        have h2 : Sbase i j = ∑ idx : Idx, η * (γIdx idx i * γIdx idx j) := by
          simp only [Sbase, Matrix.of_apply]
          exact Fintype.sum_equiv eIdx.symm _ _ fun _ => rfl
        rw [h1, h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [hcIdx_eq idx, add_mul]
      have hExtra_eq : ∑ idx : Idx, cExtra idx * (γIdx idx i * γIdx idx j) =
          M i j + ∑ m : Fin (n + 1), hAtil_herm.eigenvalues m * ((snap m).1 i * (snap m).1 j) := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [cExtra, γIdx]
        have hM_eq := rankOne_symm_basis_decomp M hMsym c₀ i j
        have hsnap_sum : ∑ s : Snet,
            (∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) => snap m = s),
              hAtil_herm.eigenvalues m) * (s.1 i * s.1 j) =
            ∑ m : Fin (n + 1), hAtil_herm.eigenvalues m * ((snap m).1 i * (snap m).1 j) := by
          have h1 : ∀ s : Snet,
              (∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) => snap m = s),
                hAtil_herm.eigenvalues m) * (s.1 i * s.1 j) =
              ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) => snap m = s),
                hAtil_herm.eigenvalues m * ((snap m).1 i * (snap m).1 j) := fun s => by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m hm => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
            rw [hm]
          simp_rw [h1]
          exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
        rw [hsnap_sum]
        linarith
      rw [hreind, hExtra_eq, hAeq]
      ring
  · intro B hBsym i j
    classical
    have hreind : ∑ l : Fin L, |B (γ l) (γ l)| = ∑ idx : Idx, |B (γIdx idx) (γIdx idx)| :=
      Fintype.sum_equiv eIdx.symm _ _ fun _ => rfl
    rw [hreind]
    rcases lt_trichotomy i j with hij | rfl | hji
    · set p : Pairs := ⟨(i, j), hij⟩
      have hident : B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          (2 : ℝ)⁻¹ * (B (γIdx (Sum.inl (Sum.inr p))) (γIdx (Sum.inl (Sum.inr p))) -
            B (γIdx (Sum.inr (Sum.inl p))) (γIdx (Sum.inr (Sum.inl p)))) := by
        simp only [γIdx, p, map_smul, map_add, map_sub, FunLike.coe_smul,
          Pi.smul_apply, FunLike.coe_add, Pi.add_apply,
          FunLike.coe_sub, Pi.sub_apply, smul_eq_mul]
        rw [hBsym (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)]
        have hsqrt : (√(2 : ℝ))⁻¹ * (√(2 : ℝ))⁻¹ = (2 : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
        calc B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
            = (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ * (4 * B (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1))) := by ring
          _ = (2 : ℝ)⁻¹ * (((√2)⁻¹ * (√2)⁻¹) * (4 * B (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1))) := by rw [hsqrt]
          _ = _ := by ring
      have hle1 : |B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
          |B (γIdx (Sum.inl (Sum.inr p))) (γIdx (Sum.inl (Sum.inr p)))| +
          |B (γIdx (Sum.inr (Sum.inl p))) (γIdx (Sum.inr (Sum.inl p)))| := by
        rw [hident, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
        have htri := abs_sub (B (γIdx (Sum.inl (Sum.inr p))) (γIdx (Sum.inl (Sum.inr p))))
          (B (γIdx (Sum.inr (Sum.inl p))) (γIdx (Sum.inr (Sum.inl p))))
        linarith [abs_nonneg (B (γIdx (Sum.inl (Sum.inr p))) (γIdx (Sum.inl (Sum.inr p)))),
          abs_nonneg (B (γIdx (Sum.inr (Sum.inl p))) (γIdx (Sum.inr (Sum.inl p))))]
      have hne : (Sum.inl (Sum.inr p) : Idx) ≠ Sum.inr (Sum.inl p) := by simp
      have hsub : ({Sum.inl (Sum.inr p), Sum.inr (Sum.inl p)} : Finset Idx) ⊆ Finset.univ :=
        Finset.subset_univ _
      calc |B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)|
          ≤ ∑ idx ∈ ({Sum.inl (Sum.inr p), Sum.inr (Sum.inl p)} : Finset Idx),
              |B (γIdx idx) (γIdx idx)| := by rw [Finset.sum_pair hne]; exact hle1
        _ ≤ ∑ idx : Idx, |B (γIdx idx) (γIdx idx)| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
    · exact Finset.single_le_sum (f := fun idx : Idx => |B (γIdx idx) (γIdx idx)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ (Sum.inl (Sum.inl i)))
    · rw [hBsym]
      set p : Pairs := ⟨(j, i), hji⟩
      have hident : B (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) =
          (2 : ℝ)⁻¹ * (B (γIdx (Sum.inl (Sum.inr p))) (γIdx (Sum.inl (Sum.inr p))) -
            B (γIdx (Sum.inr (Sum.inl p))) (γIdx (Sum.inr (Sum.inl p)))) := by
        simp only [γIdx, p, map_smul, map_add, map_sub, FunLike.coe_smul,
          Pi.smul_apply, FunLike.coe_add, Pi.add_apply,
          FunLike.coe_sub, Pi.sub_apply, smul_eq_mul]
        rw [hBsym (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)]
        have hsqrt : (√(2 : ℝ))⁻¹ * (√(2 : ℝ))⁻¹ = (2 : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
        calc B (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
            = (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ * (4 * B (EuclideanSpace.single j 1)
                (EuclideanSpace.single i 1))) := by ring
          _ = (2 : ℝ)⁻¹ * (((√2)⁻¹ * (√2)⁻¹) * (4 * B (EuclideanSpace.single j 1)
                (EuclideanSpace.single i 1))) := by rw [hsqrt]
          _ = _ := by ring
      have hle1 : |B (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)| ≤
          |B (γIdx (Sum.inl (Sum.inr p))) (γIdx (Sum.inl (Sum.inr p)))| +
          |B (γIdx (Sum.inr (Sum.inl p))) (γIdx (Sum.inr (Sum.inl p)))| := by
        rw [hident, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
        have htri := abs_sub (B (γIdx (Sum.inl (Sum.inr p))) (γIdx (Sum.inl (Sum.inr p))))
          (B (γIdx (Sum.inr (Sum.inl p))) (γIdx (Sum.inr (Sum.inl p))))
        linarith [abs_nonneg (B (γIdx (Sum.inl (Sum.inr p))) (γIdx (Sum.inl (Sum.inr p)))),
          abs_nonneg (B (γIdx (Sum.inr (Sum.inl p))) (γIdx (Sum.inr (Sum.inl p))))]
      have hne : (Sum.inl (Sum.inr p) : Idx) ≠ Sum.inr (Sum.inl p) := by simp
      have hsub : ({Sum.inl (Sum.inr p), Sum.inr (Sum.inl p)} : Finset Idx) ⊆ Finset.univ :=
        Finset.subset_univ _
      calc |B (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)|
          ≤ ∑ idx ∈ ({Sum.inl (Sum.inr p), Sum.inr (Sum.inl p)} : Finset Idx),
              |B (γIdx idx) (γIdx idx)| := by rw [Finset.sum_pair hne]; exact hle1
        _ ≤ ∑ idx : Idx, |B (γIdx idx) (γIdx idx)| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _


end TauCeti.PDE
