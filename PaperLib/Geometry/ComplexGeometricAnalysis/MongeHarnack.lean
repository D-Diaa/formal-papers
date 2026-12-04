/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeAlgebra
public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeCharts
public import TauCeti.Analysis.PDE.Regularity.KrylovSafonov.PowerDecay
import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Euclidean

/-!
# Krylov–Safonov Ball Estimate and Oscillation-to-Hölder Iteration

This module provides two reusable analytical building blocks needed for the Evans–Krylov
`C^{2, α}` estimate in complex Monge–Ampère equations:

1. **Ball-form Krylov–Safonov `L^ε` distribution decay** (`exists_ball_krylovSafonov_decay`):
   derived by translation and dyadic-scale selection from
   `TauCeti.PDE.exists_volume_setOf_le_inter_dyadicCube_le_rpow_mul`.
2. **Oscillation-decay-to-Hölder iteration** (`exists_holderOnWith_of_oscillation_decay`):
   standard geometric iteration turning `ω(ρ) ≤ (1 - θ) ω(S ρ) + A ρ^β` into a uniform `C^{0, α}`
   estimate on an interior closed ball, together with its immediate application to bounded
   Laplacians (`exists_holderOnWith_of_abs_laplacian_le`).
-/

noncomputable section

public section

open Filter Metric MeasureTheory Set
open scoped ContDiff ENNReal Matrix NNReal Topology

namespace TauCeti.MongeAmpere

/-! ### Part 1: Ball-form Krylov–Safonov Distribution Decay -/

section BallKrylovSafonov

/-- Scaling ratio `16 √d` mapping a target ball `B(x₀, r)` into the Krylov–Safonov ambient ball
containing a dyadic cube of side `∈ [2 r, 4 r)`. -/
def ksRadiusRatio (d : ℕ) : ℝ := 16 * Real.sqrt d

@[simp]
theorem ksRadiusRatio_pos {d : ℕ} (hd : 0 < d) : 0 < ksRadiusRatio d := by
  unfold ksRadiusRatio
  have h : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  positivity

theorem ksRadiusRatio_gt_two {d : ℕ} (hd : 0 < d) : 2 < ksRadiusRatio d := by
  unfold ksRadiusRatio
  have h1 : (1 : ℝ) ≤ Real.sqrt d := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hd)
  linarith

/-- Translation invariance of the second Fréchet derivative for `v(y) = u(y + h)`. -/
private theorem fderiv_fderiv_comp_add_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {h x : E} :
    fderiv ℝ (fderiv ℝ (fun y ↦ u (y + h))) x = fderiv ℝ (fderiv ℝ u) (x + h) := by
  have h1 : fderiv ℝ (fun y ↦ u (y + h)) = fun y ↦ fderiv ℝ u (y + h) := by
    funext y
    exact fderiv_comp_add_right (f := u) (x := y) h
  rw [h1]
  exact fderiv_comp_add_right (f := fderiv ℝ u) (x := x) h

/-- **Ball-form Krylov–Safonov `L^ε` distribution decay.** For every finite nonempty index type `ι`
and ellipticity ratio `κ > 0`, there exist constants `C₁, ε, C_f > 0` depending only on `ι` and `κ`
such that any nonnegative classical `C²` supersolution `u` of `∑ aᵢⱼ ∂ᵢ∂ⱼ u ≤ K_rhs` on
`B(x₀, ksRadiusRatio d * r)` with `Lam ≤ κ * lam` satisfies: whenever `u ≤ s` somewhere in
`B(x₀, r)` and `C_f * r^2 * K_rhs / lam ≤ s` with `s > 0`, for all `t > 0`,
`volume ({x | t * s ≤ u x} ∩ B(x₀, r)) ≤ C₁ * t^(-ε) * volume (B(x₀, r))`. -/
theorem exists_ball_krylovSafonov_decay {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ C₁ ε C_f : ℝ, 0 < C₁ ∧ 0 < ε ∧ 0 < C_f ∧
      ∀ ⦃lam Lam r K_rhs : ℝ⦄ ⦃x₀ : EuclideanSpace ℝ ι⦄
        ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄ ⦃u : EuclideanSpace ℝ ι → ℝ⦄,
        0 < r → 0 ≤ K_rhs →
        TauCeti.PDE.UniformlyEllipticOn
          (ball x₀ (ksRadiusRatio (Fintype.card ι) * r)) a lam Lam →
        Lam ≤ κ * lam →
        ContinuousOn u (closedBall x₀ (ksRadiusRatio (Fintype.card ι) * r)) →
        ContDiffOn ℝ 2 u (ball x₀ (ksRadiusRatio (Fintype.card ι) * r)) →
        (∀ x ∈ closedBall x₀ (ksRadiusRatio (Fintype.card ι) * r), 0 ≤ u x) →
        (∀ x ∈ ball x₀ (ksRadiusRatio (Fintype.card ι) * r),
          ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ K_rhs) →
        ∀ ⦃s : ℝ⦄, 0 < s →
        (∃ x ∈ ball x₀ r, u x ≤ s) →
        C_f * r ^ 2 * K_rhs / lam ≤ s →
        ∀ ⦃t : ℝ⦄, 0 < t →
          volume ({x | t * s ≤ u x} ∩ ball x₀ r) ≤
            ENNReal.ofReal (C₁ * t ^ (-ε)) * volume (ball x₀ r) := by
  set d := Fintype.card ι
  have hd_pos : 0 < d := Fintype.card_pos
  have hS_pos : 0 < ksRadiusRatio d := ksRadiusRatio_pos hd_pos
  obtain ⟨C₀, ε, ε₀, hC₀, hε, hε₀, hKS⟩ :=
    TauCeti.PDE.exists_volume_setOf_le_inter_dyadicCube_le_rpow_mul (ι := ι) hκ
  set ω₁ : ℝ := (volume (ball (0 : EuclideanSpace ℝ ι) 1)).toReal
  have hω₁_pos : 0 < ω₁ :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hω₁_eq : ENNReal.ofReal ω₁ = volume (ball (0 : EuclideanSpace ℝ ι) 1) :=
    ENNReal.ofReal_toReal measure_ball_lt_top.ne
  set C₁ : ℝ := C₀ * ((4 : ℝ) ^ d / ω₁)
  set C_f : ℝ := (ksRadiusRatio d) ^ 2 * ω₁ ^ ((d : ℝ)⁻¹) / ε₀
  have hC₁ : 0 < C₁ := by positivity
  have hCf : 0 < C_f := by positivity
  refine ⟨C₁, ε, C_f, hC₁, hε, hCf, ?_⟩
  intro lam Lam r K_rhs x₀ a u hr hK ha hLam hcont hu hnonneg hsuper s hs hx_ex hCf_le t ht
  have hlam : 0 < lam := ha.pos
  -- Choose integer dyadic level `k` such that `2 * r ≤ 2^k < 4 * r`.
  set k : ℤ := ⌈Real.logb 2 (2 * r)⌉
  have h2r_pos : 0 < 2 * r := by linarith
  have hk_lo : 2 * r ≤ (2 : ℝ) ^ k := by
    have h1 : Real.logb 2 (2 * r) ≤ (k : ℝ) := Int.le_ceil _
    have h2 : (2 : ℝ) ^ Real.logb 2 (2 * r) ≤ (2 : ℝ) ^ (k : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two h1
    rw [Real.rpow_logb two_pos (by norm_num) h2r_pos, Real.rpow_intCast] at h2
    exact h2
  have hk_hi : (2 : ℝ) ^ k < 4 * r := by
    have h1 : (k : ℝ) < Real.logb 2 (2 * r) + 1 := Int.ceil_lt_add_one _
    have h2 : (2 : ℝ) ^ (k : ℝ) < (2 : ℝ) ^ (Real.logb 2 (2 * r) + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two h1
    rw [Real.rpow_add two_pos, Real.rpow_one, Real.rpow_logb two_pos (by norm_num) h2r_pos,
      Real.rpow_intCast] at h2
    linarith
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  -- Dyadic cube `Q₀ = dyadicCube k 0` with center `c`.
  set m₀ : ι → ℤ := fun _ ↦ 0
  set c : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ ((m₀ i : ℝ) + 2⁻¹) * (2 : ℝ) ^ k)
  set R : ℝ := 4 * (2 : ℝ) ^ k * Real.sqrt d
  have hR_pos : 0 < R := by
    have hsq : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)
    positivity
  have hR_le : R ≤ ksRadiusRatio d * r := by
    have hsq : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
    dsimp only [R, ksRadiusRatio]
    nlinarith [hk_hi]
  -- Translate by `h = x₀ - c` and rescale by `s⁻¹`.
  set h : EuclideanSpace ℝ ι := x₀ - c
  set a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ := fun y ↦ a (y + h)
  set u' : EuclideanSpace ℝ ι → ℝ := fun y ↦ s⁻¹ * u (y + h)
  set f' : EuclideanSpace ℝ ι → ℝ := fun _ ↦ s⁻¹ * K_rhs
  have hmap_ball : ∀ y ∈ ball c R, y + h ∈ ball x₀ (ksRadiusRatio d * r) := by
    intro y hy
    rw [mem_ball] at hy ⊢
    have hdist : dist (y + h) x₀ = dist y c := by
      simp only [h, dist_eq_norm]
      congr 1; abel
    rw [hdist]
    exact lt_of_lt_of_le hy hR_le
  have hmap_cball : ∀ y ∈ closedBall c R, y + h ∈ closedBall x₀ (ksRadiusRatio d * r) := by
    intro y hy
    rw [mem_closedBall] at hy ⊢
    have hdist : dist (y + h) x₀ = dist y c := by
      simp only [h, dist_eq_norm]
      congr 1; abel
    rw [hdist]
    exact hy.trans hR_le
  have ha' : TauCeti.PDE.UniformlyEllipticOn (ball c R) a' lam Lam := by
    obtain ⟨ha1, ha2, ha3⟩ := TauCeti.PDE.uniformlyEllipticOn_iff.mp ha
    exact TauCeti.PDE.uniformlyEllipticOn_iff.mpr ⟨ha1, ha2, fun y hy ↦ ha3 (hmap_ball y hy)⟩
  have hcont' : ContinuousOn u' (closedBall c R) :=
    continuousOn_const.mul (hcont.comp (continuous_id.add continuous_const).continuousOn hmap_cball)
  have hu' : ContDiffOn ℝ 2 u' (ball c R) :=
    contDiffOn_const.mul
      (hu.comp (contDiff_id.add contDiff_const).contDiffOn hmap_ball)
  have hnonneg' : ∀ y ∈ closedBall c R, 0 ≤ u' y := fun y hy ↦
    mul_nonneg (inv_nonneg.mpr hs.le) (hnonneg _ (hmap_cball y hy))
  have hsuper' : ∀ y ∈ ball c R,
      ∑ i, ∑ j, a' y i j * fderiv ℝ (fderiv ℝ u') y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ f' y := by
    intro y hy
    have hfd_smul : fderiv ℝ (fderiv ℝ u') y =
        s⁻¹ • fderiv ℝ (fderiv ℝ (fun z ↦ u (z + h))) y := by
      have h1 : fderiv ℝ u' = fun z ↦ s⁻¹ • fderiv ℝ (fun w ↦ u (w + h)) z := by
        funext z
        change fderiv ℝ (s⁻¹ • fun w ↦ u (w + h)) z = _
        exact congrFun (fderiv_const_smul_field (f := fun w ↦ u (w + h)) s⁻¹) z
      rw [h1]
      exact congrFun (fderiv_const_smul_field (f := fderiv ℝ fun z ↦ u (z + h)) s⁻¹) y
    rw [hfd_smul, fderiv_fderiv_comp_add_right]
    have hsum_eq :
        ∑ i, ∑ j, a' y i j *
            (s⁻¹ • fderiv ℝ (fderiv ℝ u) (y + h))
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          s⁻¹ * ∑ i, ∑ j, a (y + h) i j *
            fderiv ℝ (fderiv ℝ u) (y + h)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      simp only [smul_apply, smul_eq_mul, Finset.mul_sum, a']
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_left (hsuper (y + h) (hmap_ball y hy)) (inv_nonneg.mpr hs.le)
  -- `L^d` norm of `f'⁺` on `ball c R` satisfies `R ‖f'⁺‖_{L^d} ≤ ε₀ * lam`.
  have hf'_bound :
      ENNReal.ofReal R * eLpNorm (fun y ↦ (f' y)⁺) d (volume.restrict (ball c R)) ≤
        ENNReal.ofReal (ε₀ * lam) := by
    have hpos_f : (fun y ↦ (f' y)⁺) = fun _ ↦ s⁻¹ * K_rhs := by
      funext y
      exact posPart_eq_self.mpr (mul_nonneg (inv_nonneg.mpr hs.le) hK)
    rw [hpos_f]
    have hd_ne : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have hd_top : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
    rw [eLpNorm_const' (c := s⁻¹ * K_rhs) hd_ne hd_top]
    simp only [Measure.restrict_apply_univ]
    have hball_vol : volume (ball c R) = ENNReal.ofReal (R ^ d * ω₁) := by
      rw [Measure.addHaar_ball volume c hR_pos.le, ← hω₁_eq, finrank_euclideanSpace,
        ← ENNReal.ofReal_mul (pow_nonneg hR_pos.le d)]
    rw [hball_vol, ENNReal.toReal_natCast, Real.eNorm_eq_ofReal (by positivity), one_div,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (pow_nonneg hR_pos.le d) hω₁_pos.le)
        (inv_nonneg.mpr (Nat.cast_nonneg d)),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hR_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrpow : (R ^ d * ω₁) ^ ((d : ℝ)⁻¹) = R * ω₁ ^ ((d : ℝ)⁻¹) := by
      rw [Real.mul_rpow (pow_nonneg hR_pos.le d) hω₁_pos.le,
        ← Real.rpow_natCast R d, ← Real.rpow_mul hR_pos.le,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd_pos.ne'), Real.rpow_one]
    rw [hrpow]
    have hR2 : R ^ 2 ≤ (ksRadiusRatio d * r) ^ 2 :=
      pow_le_pow_left₀ hR_pos.le hR_le 2
    have hcalc : R * (s⁻¹ * K_rhs * (R * ω₁ ^ ((d : ℝ)⁻¹))) =
        R ^ 2 * ω₁ ^ ((d : ℝ)⁻¹) * K_rhs / s := by ring
    rw [hcalc, div_le_iff₀ hs]
    have hCf_mul : (ksRadiusRatio d) ^ 2 * ω₁ ^ ((d : ℝ)⁻¹) * r ^ 2 * K_rhs ≤
        (ε₀ * lam) * s := by
      have h1 := (div_le_iff₀ hlam).mp hCf_le
      have h2 := mul_le_mul_of_nonneg_left h1 hε₀.le
      have h3 : ε₀ * (C_f * r ^ 2 * K_rhs) =
          (ksRadiusRatio d) ^ 2 * ω₁ ^ ((d : ℝ)⁻¹) * r ^ 2 * K_rhs := by
        dsimp only [C_f]; field_simp [hε₀.ne']
      linarith
    have hstep : R ^ 2 * ω₁ ^ ((d : ℝ)⁻¹) * K_rhs ≤
        (ksRadiusRatio d) ^ 2 * ω₁ ^ ((d : ℝ)⁻¹) * r ^ 2 * K_rhs := by
      have hR2' : R ^ 2 ≤ (ksRadiusRatio d) ^ 2 * r ^ 2 := by
        simpa [mul_pow] using hR2
      have hnn : 0 ≤ ω₁ ^ ((d : ℝ)⁻¹) * K_rhs := by positivity
      calc R ^ 2 * ω₁ ^ ((d : ℝ)⁻¹) * K_rhs
          = R ^ 2 * (ω₁ ^ ((d : ℝ)⁻¹) * K_rhs) := by ring
        _ ≤ ((ksRadiusRatio d) ^ 2 * r ^ 2) * (ω₁ ^ ((d : ℝ)⁻¹) * K_rhs) :=
            mul_le_mul_of_nonneg_right hR2' hnn
        _ = (ksRadiusRatio d) ^ 2 * ω₁ ^ ((d : ℝ)⁻¹) * r ^ 2 * K_rhs := by ring
    exact hstep.trans hCf_mul
  -- Witness `y₁ ∈ ball c (2 * 2^k * √d)` with `u' y₁ ≤ 1`.
  obtain ⟨x₁, hx₁_ball, hux₁⟩ := hx_ex
  have hy₁_ex : ∃ y ∈ ball c (2 * (2 : ℝ) ^ k * Real.sqrt d), u' y ≤ 1 := by
    refine ⟨x₁ - h, ?_, ?_⟩
    · rw [mem_ball] at hx₁_ball ⊢
      have hdist : dist (x₁ - h) c = dist x₁ x₀ := by
        simp only [h, dist_eq_norm]
        congr 1; abel
      rw [hdist]
      have hsq1 : (1 : ℝ) ≤ Real.sqrt d := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hd_pos)
      have hr_le : r ≤ 2 * (2 : ℝ) ^ k * Real.sqrt d := by nlinarith
      exact lt_of_lt_of_le hx₁_ball hr_le
    · have hadd : (x₁ - h) + h = x₁ := sub_add_cancel x₁ h
      simp only [u', hadd]
      rw [inv_mul_le_iff₀ hs, mul_one]
      exact hux₁
  -- Apply TauCeti's dyadic-cube power decay theorem.
  have hdec := hKS (lam := lam) (Lam := Lam) (R := R) (k := k) (m := m₀) (c := c)
    (a := a') (u := u') (f := f') rfl le_rfl ha' hLam hcont' hu' hnonneg' hsuper' hf'_bound
    hy₁_ex ht
  -- Translate `{t * s ≤ u} ∩ ball x₀ r` back to `{t ≤ u'} ∩ ball c r ⊆ {t ≤ u'} ∩ Q₀`.
  have hvol_eq : volume ({x | t * s ≤ u x} ∩ ball x₀ r) =
      volume ({y | t ≤ u' y} ∩ ball c r) := by
    have hpre : (fun y ↦ y + h) ⁻¹' ({x | t * s ≤ u x} ∩ ball x₀ r) =
        {y | t ≤ u' y} ∩ ball c r := by
      ext y
      simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_ball, u']
      have hdist : dist (y + h) x₀ = dist y c := by
        simp only [h, dist_eq_norm]; congr 1; abel
      rw [hdist, le_inv_mul_iff₀ hs, mul_comm s t]
    rw [← hpre, MeasureTheory.measure_preimage_add_right volume h]
  have hball_sub_cube : ball c r ⊆ WithLp.ofLp ⁻¹' TauCeti.dyadicCube k m₀ := by
    intro y hy
    have hy' : y ∈ ball c ((2 : ℝ) ^ k / 2) := ball_subset_ball (by linarith) hy
    exact TauCeti.toLp_preimage_ball_subset_dyadicCube k m₀ hy'
  have hmono : volume ({y | t ≤ u' y} ∩ ball c r) ≤
      volume ({y | t ≤ u' y} ∩ WithLp.ofLp ⁻¹' TauCeti.dyadicCube k m₀) :=
    measure_mono (inter_subset_inter_right _ hball_sub_cube)
  -- Compare `volume (Q₀)` with `volume (ball x₀ r)`.
  have hvol_cube : volume (WithLp.ofLp ⁻¹' TauCeti.dyadicCube k m₀ :
      Set (EuclideanSpace ℝ ι)) ≤ ENNReal.ofReal ((4 : ℝ) ^ d / ω₁) * volume (ball x₀ r) := by
    rw [(PiLp.volume_preserving_ofLp ι).measure_preimage
        (TauCeti.measurableSet_dyadicCube k m₀).nullMeasurableSet,
      TauCeti.volume_dyadicCube, Measure.addHaar_ball volume x₀ hr.le, ← hω₁_eq,
      finrank_euclideanSpace, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : ((2 : ℝ) ^ k) ^ d ≤ (4 * r) ^ d := pow_le_pow_left₀ h2k_pos.le hk_hi.le d
    calc ((2 : ℝ) ^ k) ^ d ≤ (4 * r) ^ d := hpow
      _ = (4 : ℝ) ^ d / ω₁ * (r ^ d * ω₁) := by
          rw [mul_pow]; field_simp [hω₁_pos.ne']
  rw [hvol_eq]
  calc volume ({y | t ≤ u' y} ∩ ball c r)
      ≤ ENNReal.ofReal (C₀ * t ^ (-ε)) *
          volume (WithLp.ofLp ⁻¹' TauCeti.dyadicCube k m₀ : Set (EuclideanSpace ℝ ι)) :=
        hmono.trans hdec
    _ ≤ ENNReal.ofReal (C₀ * t ^ (-ε)) *
          (ENNReal.ofReal ((4 : ℝ) ^ d / ω₁) * volume (ball x₀ r)) :=
        mul_le_mul_right hvol_cube _
    _ = ENNReal.ofReal (C₁ * t ^ (-ε)) * volume (ball x₀ r) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        dsimp only [C₁]; ring

end BallKrylovSafonov

/-! ### Part 2: Oscillation-Decay-to-Hölder Iteration & Bounded-Laplacian Hölder Estimate -/

section OscillationIteration

/-- **Geometric oscillation-decay-to-Hölder iteration.** Suppose a finite family of continuous
functions `f : Fin K → X → ℝ` bounded by `M₀` on `closedBall 0 R₂` satisfies the geometric
oscillation decay `ω(x₀, ρ) ≤ (1 - θ) ω(x₀, S ρ) + A ρ^β` on every `x₀ ∈ closedBall 0 R₁` and
`0 < ρ ≤ R₀ / S` (where `R₁ + R₀ ≤ R₂`, `S > 1`, `0 < θ < 1`, `0 < β ≤ 1`). Then there exist
`α₀ ∈ (0, β)` and `C_H ≥ 0` depending only on `S, θ, β, R₀, K, M₀, A` such that every `f m` is
`α₀`-Hölder on `closedBall 0 R₁` with constant `C_H`. -/
theorem exists_holderOnWith_of_oscillation_decay {X : Type*} [PseudoMetricSpace X] [Zero X]
    {K : ℕ} (hK : 1 ≤ K) {S θ β R₀ R₁ R₂ M₀ A : ℝ}
    (hS : 1 < S) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hβ0 : 0 < β) (_hβ1 : β ≤ 1)
    (hR₀ : 0 < R₀) (hR12 : R₁ + R₀ ≤ R₂) (hM₀ : 0 ≤ M₀) (hA : 0 ≤ A) :
    ∃ (α₀ : ℝ≥0) (C_H : ℝ≥0), 0 < α₀ ∧ (α₀ : ℝ) < β ∧
      ∀ (f : Fin K → X → ℝ),
        (∀ m, ContinuousOn (f m) (closedBall (0 : X) R₂)) →
        (∀ m, ∀ x ∈ closedBall (0 : X) R₂, |f m x| ≤ M₀) →
        (∀ x₀ ∈ closedBall (0 : X) R₁, ∀ ρ : ℝ, 0 < ρ → ρ ≤ R₀ / S →
          (∑ m : Fin K,
            (sSup (f m '' closedBall x₀ ρ) - sInf (f m '' closedBall x₀ ρ))) ≤
            (1 - θ) * (∑ m : Fin K,
              (sSup (f m '' closedBall x₀ (S * ρ)) - sInf (f m '' closedBall x₀ (S * ρ)))) +
            A * ρ ^ β) →
        ∀ m : Fin K, HolderOnWith C_H α₀ (f m) (closedBall (0 : X) R₁) := by
  set η : ℝ := 1 - θ
  have hη0 : 0 < η := by dsimp only [η]; linarith
  have hη1 : η < 1 := by dsimp only [η]; linarith
  have hlogS : 0 < Real.log S := Real.log_pos hS
  have hlogη : Real.log η < 0 := Real.log_neg hη0 hη1
  set α_real : ℝ := min (β / 2) (-Real.log η / (2 * Real.log S))
  have hα_pos : 0 < α_real := lt_min (by positivity) (div_pos (neg_pos.mpr hlogη) (by positivity))
  have hα_lt_β : α_real < β := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hα_le_log : α_real ≤ -Real.log η / (2 * Real.log S) := min_le_right _ _
  set α₀ : ℝ≥0 := ⟨α_real, hα_pos.le⟩
  have hS_pos : 0 < S := zero_lt_one.trans hS
  -- Show `γ_step := η * S ^ α_real < 1`.
  set γ_step : ℝ := η * S ^ α_real
  have hγ_lt1 : γ_step < 1 := by
    have hlog_le : Real.log γ_step ≤ Real.log η / 2 := by
      rw [Real.log_mul hη0.ne' (Real.rpow_pos_of_pos hS_pos _).ne', Real.log_rpow hS_pos]
      have hmul : α_real * Real.log S ≤ -Real.log η / 2 := by
        have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log S)).mp hα_le_log
        linarith
      linarith
    have hlog_neg : Real.log γ_step < 0 := lt_of_le_of_lt hlog_le (by linarith)
    have hγ_pos : 0 < γ_step := by positivity
    rw [← Real.exp_log hγ_pos, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr hlog_neg
  have h1mγ : 0 < 1 - γ_step := sub_pos.mpr hγ_lt1
  set C_it : ℝ := max (2 * (K : ℝ) * M₀ / R₀ ^ α_real)
    (A * R₀ ^ (β - α_real) / (1 - γ_step))
  have hCit_nn : 0 ≤ C_it := le_trans (by positivity) (le_max_left _ _)
  set C_H_real : ℝ := max (C_it * S ^ α_real) (2 * M₀ / (R₀ / S) ^ α_real)
  have hCH_nn : 0 ≤ C_H_real := le_trans (by positivity) (le_max_left _ _)
  set C_H : ℝ≥0 := ⟨C_H_real, hCH_nn⟩
  refine ⟨α₀, C_H, hα_pos, hα_lt_β, ?_⟩
  intro f _ hf_bdd hdecay m
  -- First, bound `ω(x₀, R₀ / S^k) ≤ C_it * (R₀ / S^k) ^ α_real` by induction on `k`.
  have hω_step (x₀ : X) (hx₀ : x₀ ∈ closedBall (0 : X) R₁) :
      ∀ k : ℕ,
        let ρ := R₀ / S ^ k
        ∑ j : Fin K, (sSup (f j '' closedBall x₀ ρ) - sInf (f j '' closedBall x₀ ρ)) ≤
          C_it * ρ ^ α_real := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, div_one]
      have hsub : closedBall x₀ R₀ ⊆ closedBall (0 : X) R₂ := by
        intro z hz
        rw [mem_closedBall] at hx₀ hz ⊢
        calc dist z 0 ≤ dist z x₀ + dist x₀ 0 := dist_triangle z x₀ 0
          _ ≤ R₀ + R₁ := add_le_add hz hx₀
          _ ≤ R₂ := by linarith
      have hterm (j : Fin K) :
          sSup (f j '' closedBall x₀ R₀) - sInf (f j '' closedBall x₀ R₀) ≤ 2 * M₀ := by
        have hne : (f j '' closedBall x₀ R₀).Nonempty :=
          ⟨f j x₀, x₀, mem_closedBall_self hR₀.le, rfl⟩
        have hsup : sSup (f j '' closedBall x₀ R₀) ≤ M₀ :=
          csSup_le hne fun _ ⟨z, hz, hfz⟩ ↦ hfz ▸ (abs_le.mp (hf_bdd j z (hsub hz))).2
        have hinf : -M₀ ≤ sInf (f j '' closedBall x₀ R₀) :=
          le_csInf hne fun _ ⟨z, hz, hfz⟩ ↦ hfz ▸ (abs_le.mp (hf_bdd j z (hsub hz))).1
        linarith
      have hsum : ∑ j : Fin K,
          (sSup (f j '' closedBall x₀ R₀) - sInf (f j '' closedBall x₀ R₀)) ≤
            2 * (K : ℝ) * M₀ := by
        calc _ ≤ ∑ _j : Fin K, (2 * M₀) := Finset.sum_le_sum fun j _ ↦ hterm j
          _ = 2 * (K : ℝ) * M₀ := by simp; ring
      have hC1 : 2 * (K : ℝ) * M₀ ≤ C_it * R₀ ^ α_real :=
        (div_le_iff₀ (Real.rpow_pos_of_pos hR₀ α_real)).mp (le_max_left _ _)
      exact hsum.trans hC1
    | succ k ih =>
      set ρk : ℝ := R₀ / S ^ k
      set ρ : ℝ := R₀ / S ^ (k + 1)
      have hρ_pos : 0 < ρ := by positivity
      have hSρ : S * ρ = ρk := by
        dsimp only [ρ, ρk]
        rw [pow_succ']
        field_simp [hS_pos.ne']
      have hρ_le_R₀S : ρ ≤ R₀ / S := by
        dsimp only [ρ]
        refine div_le_div_of_nonneg_left hR₀.le hS_pos ?_
        calc S = S ^ 1 := (pow_one S).symm
          _ ≤ S ^ (k + 1) := pow_le_pow_right₀ hS.le (Nat.succ_le_succ (Nat.zero_le k))
      have hρ_le_R₀ : ρ ≤ R₀ := by
        have h1 : (1 : ℝ) ≤ S ^ (k + 1) := one_le_pow₀ hS.le
        exact div_le_self hR₀.le h1
      have hd := hdecay x₀ hx₀ ρ hρ_pos hρ_le_R₀S
      rw [hSρ] at hd
      have hρk_pow : ρk ^ α_real = S ^ α_real * ρ ^ α_real := by
        rw [← hSρ, Real.mul_rpow hS_pos.le hρ_pos.le]
      have hρ_β : ρ ^ β = ρ ^ (β - α_real) * ρ ^ α_real := by
        rw [← Real.rpow_add hρ_pos, sub_add_cancel]
      have hρ_β_le : ρ ^ (β - α_real) ≤ R₀ ^ (β - α_real) :=
        Real.rpow_le_rpow hρ_pos.le hρ_le_R₀ (sub_nonneg.mpr hα_lt_β.le)
      have hC2 : A * R₀ ^ (β - α_real) ≤ (1 - γ_step) * C_it := by
        have h : A * R₀ ^ (β - α_real) / (1 - γ_step) ≤ C_it := le_max_right _ _
        have h' := (div_le_iff₀ h1mγ).mp h
        linarith
      calc ∑ j : Fin K, (sSup (f j '' closedBall x₀ ρ) - sInf (f j '' closedBall x₀ ρ))
          ≤ η * (∑ j : Fin K, (sSup (f j '' closedBall x₀ ρk) -
              sInf (f j '' closedBall x₀ ρk))) + A * ρ ^ β := hd
        _ ≤ η * (C_it * ρk ^ α_real) + A * ρ ^ β :=
            add_le_add (mul_le_mul_of_nonneg_left ih hη0.le) le_rfl
        _ = (γ_step * C_it + A * ρ ^ (β - α_real)) * ρ ^ α_real := by
            rw [hρk_pow, hρ_β]; dsimp only [γ_step]; ring
        _ ≤ (γ_step * C_it + A * R₀ ^ (β - α_real)) * ρ ^ α_real := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hρ_pos α_real).le
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hρ_β_le hA)
        _ ≤ C_it * ρ ^ α_real := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hρ_pos α_real).le
            linarith
  -- Deduce `HolderOnWith C_H α₀ (f m) (closedBall 0 R₁)`.
  rw [holderOnWith_iff_dist_le]
  intro x hx y hy
  change |f m x - f m y| ≤ C_H_real * dist x y ^ α_real
  by_cases hxy0 : dist x y = 0
  · rw [hxy0, Real.zero_rpow hα_pos.ne', mul_zero]
    -- `dist x y = 0` gives `y ∈ closedBall x ρ` for every `ρ > 0`.
    have hle_eps : ∀ ε > 0, |f m x - f m y| ≤ ε := by
      intro ε hε
      have htend : Tendsto (fun k : ℕ ↦ C_it * (R₀ / S ^ k) ^ α_real) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ (S⁻¹) ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hS_pos.le)
            (inv_lt_one_of_one_lt₀ hS)
        have h2 : Tendsto (fun k : ℕ ↦ R₀ / S ^ k) atTop (𝓝 0) := by
          have heq : (fun k : ℕ ↦ R₀ / S ^ k) = fun k ↦ R₀ * (S⁻¹) ^ k := by
            funext k; rw [div_eq_mul_inv, inv_pow]
          rw [heq]
          simpa using h1.const_mul R₀
        have h3 : Tendsto (fun k : ℕ ↦ (R₀ / S ^ k) ^ α_real) atTop (𝓝 0) := by
          simpa [Function.comp_def, Real.zero_rpow hα_pos.ne'] using
            (Real.continuous_rpow_const hα_pos.le).continuousAt.tendsto.comp h2
        simpa using h3.const_mul C_it
      obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hε)).exists
      have hρ_pos : 0 < R₀ / S ^ k := by positivity
      have hy_in : y ∈ closedBall x (R₀ / S ^ k) := by
        rw [mem_closedBall, dist_comm, hxy0]; exact hρ_pos.le
      have hx_in : x ∈ closedBall x (R₀ / S ^ k) := mem_closedBall_self hρ_pos.le
      have hsub : closedBall x (R₀ / S ^ k) ⊆ closedBall (0 : X) R₂ := by
        intro z hz
        rw [mem_closedBall] at hx hz ⊢
        have hρle : R₀ / S ^ k ≤ R₀ := div_le_self hR₀.le (one_le_pow₀ hS.le)
        calc dist z 0 ≤ dist z x + dist x 0 := dist_triangle z x 0
          _ ≤ R₀ / S ^ k + R₁ := add_le_add hz hx
          _ ≤ R₂ := by linarith
      have hbdd_above (j : Fin K) : BddAbove (f j '' closedBall x (R₀ / S ^ k)) :=
        ⟨M₀, fun _ ⟨z, hz, hfz⟩ ↦ hfz ▸ (abs_le.mp (hf_bdd j z (hsub hz))).2⟩
      have hbdd_below (j : Fin K) : BddBelow (f j '' closedBall x (R₀ / S ^ k)) :=
        ⟨-M₀, fun _ ⟨z, hz, hfz⟩ ↦ hfz ▸ (abs_le.mp (hf_bdd j z (hsub hz))).1⟩
      have hterm_nn (j : Fin K) :
          0 ≤ sSup (f j '' closedBall x (R₀ / S ^ k)) -
            sInf (f j '' closedBall x (R₀ / S ^ k)) := by
        have h1 : f j x ≤ sSup (f j '' closedBall x (R₀ / S ^ k)) :=
          le_csSup (hbdd_above j) ⟨x, hx_in, rfl⟩
        have h2 : sInf (f j '' closedBall x (R₀ / S ^ k)) ≤ f j x :=
          csInf_le (hbdd_below j) ⟨x, hx_in, rfl⟩
        linarith
      have hosc : |f m x - f m y| ≤
          sSup (f m '' closedBall x (R₀ / S ^ k)) - sInf (f m '' closedBall x (R₀ / S ^ k)) := by
        have hx_le := le_csSup (hbdd_above m) ⟨x, hx_in, rfl⟩
        have hy_le := le_csSup (hbdd_above m) ⟨y, hy_in, rfl⟩
        have hx_ge := csInf_le (hbdd_below m) ⟨x, hx_in, rfl⟩
        have hy_ge := csInf_le (hbdd_below m) ⟨y, hy_in, rfl⟩
        rw [abs_le]; constructor <;> linarith
      have hsingle : sSup (f m '' closedBall x (R₀ / S ^ k)) -
            sInf (f m '' closedBall x (R₀ / S ^ k)) ≤
          ∑ j : Fin K, (sSup (f j '' closedBall x (R₀ / S ^ k)) -
            sInf (f j '' closedBall x (R₀ / S ^ k))) :=
        Finset.single_le_sum (fun j _ ↦ hterm_nn j) (Finset.mem_univ m)
      exact (hosc.trans (hsingle.trans (hω_step x hx k))).trans hk.le
    exact le_of_forall_pos_le_add fun ε hε ↦ by simpa using hle_eps ε hε
  have hxy_pos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy0)
  by_cases hfar : R₀ / S ≤ dist x y
  · have hsub1 : x ∈ closedBall (0 : X) R₂ := closedBall_subset_closedBall (by linarith) hx
    have hsub2 : y ∈ closedBall (0 : X) R₂ := closedBall_subset_closedBall (by linarith) hy
    have hdiff : |f m x - f m y| ≤ 2 * M₀ := by
      have hx' := abs_le.mp (hf_bdd m x hsub1)
      have hy' := abs_le.mp (hf_bdd m y hsub2)
      rw [abs_le]; constructor <;> linarith
    have hpow : (R₀ / S) ^ α_real ≤ dist x y ^ α_real :=
      Real.rpow_le_rpow (by positivity) hfar hα_pos.le
    have hCfar : 2 * M₀ / (R₀ / S) ^ α_real ≤ C_H_real := le_max_right _ _
    calc |f m x - f m y| ≤ 2 * M₀ := hdiff
      _ = (2 * M₀ / (R₀ / S) ^ α_real) * (R₀ / S) ^ α_real := by
          field_simp [(Real.rpow_pos_of_pos (div_pos hR₀ hS_pos) α_real).ne']
      _ ≤ C_H_real * dist x y ^ α_real :=
          mul_le_mul hCfar hpow (Real.rpow_pos_of_pos (div_pos hR₀ hS_pos) α_real).le hCH_nn
  · push Not at hfar
    -- Choose `k : ℕ` with `R₀ / S ^ (k + 1) ≤ dist x y < R₀ / S ^ k`.
    have hratio : S < R₀ / dist x y := (lt_div_iff₀ hxy_pos).mpr (by
      have := (lt_div_iff₀ hS_pos).mp hfar; linarith)
    have hlog_pos : 0 < Real.logb S (R₀ / dist x y) :=
      Real.logb_pos hS (hS.trans hratio)
    set k : ℕ := ⌊Real.logb S (R₀ / dist x y)⌋₊
    have hk_lo : S ^ k ≤ R₀ / dist x y := by
      have h1 : (k : ℝ) ≤ Real.logb S (R₀ / dist x y) := Nat.floor_le hlog_pos.le
      have h2 := Real.rpow_le_rpow_of_exponent_le hS.le h1
      rw [Real.rpow_logb hS_pos hS.ne' (div_pos hR₀ hxy_pos), Real.rpow_natCast] at h2
      exact h2
    have hk_hi : R₀ / dist x y < S ^ (k + 1) := by
      have h1 : Real.logb S (R₀ / dist x y) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 := Real.rpow_lt_rpow_of_exponent_lt hS h1
      rw [Real.rpow_logb hS_pos hS.ne' (div_pos hR₀ hxy_pos),
        show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast] at h2
      exact h2
    have hd_le_ρk : dist x y ≤ R₀ / S ^ k := by
      rw [le_div_iff₀ (pow_pos hS_pos k)]
      have h1 := (le_div_iff₀ hxy_pos).mp hk_lo
      linarith
    have hρk1_le_d : R₀ / S ^ (k + 1) ≤ dist x y := by
      rw [div_le_iff₀ (pow_pos hS_pos (k + 1))]
      have h1 := (div_lt_iff₀ hxy_pos).mp hk_hi
      linarith
    have hy_in : y ∈ closedBall x (R₀ / S ^ k) := by
      rw [mem_closedBall, dist_comm]; exact hd_le_ρk
    have hx_in : x ∈ closedBall x (R₀ / S ^ k) := mem_closedBall_self (by positivity)
    have hsub : closedBall x (R₀ / S ^ k) ⊆ closedBall (0 : X) R₂ := by
      intro z hz
      rw [mem_closedBall] at hx hz ⊢
      have hρle : R₀ / S ^ k ≤ R₀ := div_le_self hR₀.le (one_le_pow₀ hS.le)
      calc dist z 0 ≤ dist z x + dist x 0 := dist_triangle z x 0
        _ ≤ R₀ / S ^ k + R₁ := add_le_add hz hx
        _ ≤ R₂ := by linarith
    have hbdd_above (j : Fin K) : BddAbove (f j '' closedBall x (R₀ / S ^ k)) :=
      ⟨M₀, fun _ ⟨z, hz, hfz⟩ ↦ hfz ▸ (abs_le.mp (hf_bdd j z (hsub hz))).2⟩
    have hbdd_below (j : Fin K) : BddBelow (f j '' closedBall x (R₀ / S ^ k)) :=
      ⟨-M₀, fun _ ⟨z, hz, hfz⟩ ↦ hfz ▸ (abs_le.mp (hf_bdd j z (hsub hz))).1⟩
    have hterm_nn (j : Fin K) :
        0 ≤ sSup (f j '' closedBall x (R₀ / S ^ k)) -
          sInf (f j '' closedBall x (R₀ / S ^ k)) := by
      have h1 : f j x ≤ sSup (f j '' closedBall x (R₀ / S ^ k)) :=
        le_csSup (hbdd_above j) ⟨x, hx_in, rfl⟩
      have h2 : sInf (f j '' closedBall x (R₀ / S ^ k)) ≤ f j x :=
        csInf_le (hbdd_below j) ⟨x, hx_in, rfl⟩
      linarith
    have hosc : |f m x - f m y| ≤
        sSup (f m '' closedBall x (R₀ / S ^ k)) - sInf (f m '' closedBall x (R₀ / S ^ k)) := by
      have hx_le := le_csSup (hbdd_above m) ⟨x, hx_in, rfl⟩
      have hy_le := le_csSup (hbdd_above m) ⟨y, hy_in, rfl⟩
      have hx_ge := csInf_le (hbdd_below m) ⟨x, hx_in, rfl⟩
      have hy_ge := csInf_le (hbdd_below m) ⟨y, hy_in, rfl⟩
      rw [abs_le]; constructor <;> linarith
    have hsingle : sSup (f m '' closedBall x (R₀ / S ^ k)) -
          sInf (f m '' closedBall x (R₀ / S ^ k)) ≤
        ∑ j : Fin K, (sSup (f j '' closedBall x (R₀ / S ^ k)) -
          sInf (f j '' closedBall x (R₀ / S ^ k))) :=
      Finset.single_le_sum (fun j _ ↦ hterm_nn j) (Finset.mem_univ m)
    have hρ_eq : R₀ / S ^ k = S * (R₀ / S ^ (k + 1)) := by
      rw [pow_succ']; field_simp [hS_pos.ne']
    calc |f m x - f m y| ≤ C_it * (R₀ / S ^ k) ^ α_real :=
          hosc.trans (hsingle.trans (hω_step x hx k))
      _ = (C_it * S ^ α_real) * (R₀ / S ^ (k + 1)) ^ α_real := by
          rw [hρ_eq, Real.mul_rpow hS_pos.le (by positivity)]; ring
      _ ≤ C_H_real * dist x y ^ α_real :=
          mul_le_mul (le_max_left _ _)
            (Real.rpow_le_rpow (by positivity) hρk1_le_d hα_pos.le)
            (by positivity) hCH_nn

/-- **Interior Krylov–Safonov Hölder regularity for functions with bounded Laplacian.**
If `u` is `C²` on `ball 0 (4 * r)` and continuous on `closedBall 0 (4 * r)` with `|u| ≤ M₀` and
`|Δ u| ≤ K_lap`, then `u` is uniformly `β`-Hölder on `closedBall 0 (3 * r)` with exponent
`β ∈ (0, 1)` and constant depending only on the dimension, `r`, `M₀`, and `K_lap`. -/
theorem exists_holderOnWith_of_abs_laplacian_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {r M₀ K_lap : ℝ} (hr : 0 < r) (hM₀ : 0 ≤ M₀) (hK : 0 ≤ K_lap) :
    ∃ (β : ℝ≥0) (C_H : ℝ≥0), 0 < β ∧ β < 1 ∧
      ∀ u : EuclideanSpace ℝ ι → ℝ,
        ContinuousOn u (closedBall 0 (4 * r)) →
        ContDiffOn ℝ 2 u (ball 0 (4 * r)) →
        (∀ x ∈ closedBall 0 (4 * r), |u x| ≤ M₀) →
        (∀ x ∈ ball 0 (4 * r),
          |∑ i : ι, fderiv ℝ (fderiv ℝ u) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)| ≤ K_lap) →
        HolderOnWith C_H β u (closedBall 0 (3 * r)) := by
  set d := Fintype.card ι
  have hd_pos : 0 < d := Fintype.card_pos
  set S : ℝ := ksRadiusRatio d
  have hS : 1 < S := by linarith [ksRadiusRatio_gt_two hd_pos]
  obtain ⟨C₁, ε, C_f, hC₁, hε, hCf, hKS⟩ :=
    exists_ball_krylovSafonov_decay (ι := ι) (κ := 1) one_pos
  -- Choose `t_mid > 0` such that `C₁ * t_mid ^ (-ε) < 1 / 2`.
  set t_mid : ℝ := (4 * C₁) ^ (ε⁻¹)
  have ht_pos : 0 < t_mid := Real.rpow_pos_of_pos (by positivity) _
  have ht_pow : C₁ * t_mid ^ (-ε) = 1 / 4 := by
    dsimp only [t_mid]
    rw [← Real.rpow_mul (by positivity), mul_neg, inv_mul_cancel₀ hε.ne', Real.rpow_neg_one]
    field_simp [hC₁.ne']
  set T_m : ℝ := max t_mid 1
  have hTm_ge1 : 1 ≤ T_m := le_max_right _ _
  have hTm_ge : t_mid ≤ T_m := le_max_left _ _
  have hTm_pos : 0 < T_m := by linarith
  set θ₀ : ℝ := (4 * T_m)⁻¹
  have hθ₀0 : 0 < θ₀ := by positivity
  have hθ₀1 : θ₀ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  set A_lap : ℝ := C_f * K_lap * r
  have hA_nn : 0 ≤ A_lap := by positivity
  obtain ⟨β, C_H, hβ0, hβ1, hiter⟩ := exists_holderOnWith_of_oscillation_decay
    (X := EuclideanSpace ℝ ι) (K := 1) le_rfl hS hθ₀0 hθ₀1 one_pos le_rfl hr
    (by linarith : 3 * r + r ≤ 4 * r) hM₀ hA_nn
  refine ⟨β, C_H, hβ0, hβ1, fun u hcont hu hbdd hlap ↦ ?_⟩
  have hdecay : ∀ x₀ ∈ closedBall (0 : EuclideanSpace ℝ ι) (3 * r),
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ r / S →
      (∑ _m : Fin 1, (sSup (u '' closedBall x₀ ρ) - sInf (u '' closedBall x₀ ρ))) ≤
        (1 - θ₀) * (∑ _m : Fin 1,
          (sSup (u '' closedBall x₀ (S * ρ)) - sInf (u '' closedBall x₀ (S * ρ)))) +
        A_lap * ρ ^ (1 : ℝ) := by
    intro x₀ hx₀ ρ hρ hρ_le
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.rpow_one]
    have hSρ_le : S * ρ ≤ r := by
      have := (le_div_iff₀ (zero_lt_one.trans hS)).mp hρ_le; linarith
    have hsub_big : closedBall x₀ (S * ρ) ⊆ closedBall (0 : EuclideanSpace ℝ ι) (4 * r) := by
      intro z hz
      rw [mem_closedBall] at hx₀ hz ⊢
      calc dist z 0 ≤ dist z x₀ + dist x₀ 0 := dist_triangle z x₀ 0
        _ ≤ S * ρ + 3 * r := add_le_add hz hx₀
        _ ≤ 4 * r := by linarith
    have hball_big : ball x₀ (S * ρ) ⊆ ball (0 : EuclideanSpace ℝ ι) (4 * r) := by
      intro z hz
      rw [mem_ball] at hz ⊢
      rw [mem_closedBall] at hx₀
      calc dist z 0 ≤ dist z x₀ + dist x₀ 0 := dist_triangle z x₀ 0
        _ < S * ρ + 3 * r := add_lt_add_of_lt_of_le hz hx₀
        _ ≤ 4 * r := by linarith
    set M := sSup (u '' closedBall x₀ (S * ρ))
    set m := sInf (u '' closedBall x₀ (S * ρ))
    set M' := sSup (u '' closedBall x₀ ρ)
    set m' := sInf (u '' closedBall x₀ ρ)
    have hne_big : (u '' closedBall x₀ (S * ρ)).Nonempty :=
      ⟨u x₀, x₀, mem_closedBall_self (by positivity), rfl⟩
    have hne_sm : (u '' closedBall x₀ ρ).Nonempty :=
      ⟨u x₀, x₀, mem_closedBall_self hρ.le, rfl⟩
    have hbddA_big : BddAbove (u '' closedBall x₀ (S * ρ)) :=
      ⟨M₀, fun _ ⟨z, hz, huz⟩ ↦ huz ▸ (abs_le.mp (hbdd z (hsub_big hz))).2⟩
    have hbddB_big : BddBelow (u '' closedBall x₀ (S * ρ)) :=
      ⟨-M₀, fun _ ⟨z, hz, huz⟩ ↦ huz ▸ (abs_le.mp (hbdd z (hsub_big hz))).1⟩
    have hsub_sm : closedBall x₀ ρ ⊆ closedBall x₀ (S * ρ) :=
      closedBall_subset_closedBall (by nlinarith)
    have hM'_le_M : M' ≤ M := csSup_le_csSup hbddA_big hne_sm (image_mono hsub_sm)
    have hm_le_m' : m ≤ m' := csInf_le_csInf hbddB_big hne_sm (image_mono hsub_sm)
    have hm_le_M : m ≤ M :=
      le_trans (csInf_le hbddB_big ⟨x₀, mem_closedBall_self (by positivity), rfl⟩)
        (le_csSup hbddA_big ⟨x₀, mem_closedBall_self (by positivity), rfl⟩)
    set osc : ℝ := M - m
    have hosc_nn : 0 ≤ osc := sub_nonneg.mpr hm_le_M
    -- Apply `hKS` to a nonnegative supersolution `v` with `|{v ≥ osc/2} ∩ B_ρ| ≥ (1/2) |B_ρ|`.
    have hks_branch (v : EuclideanSpace ℝ ι → ℝ) (hvc : ContinuousOn v (closedBall x₀ (S * ρ)))
        (hvcd : ContDiffOn ℝ 2 v (ball x₀ (S * ρ)))
        (hv_nn : ∀ z ∈ closedBall x₀ (S * ρ), 0 ≤ v z)
        (hv_lap : ∀ z ∈ ball x₀ (S * ρ),
          ∑ i : ι, ∑ j : ι, (1 : Matrix ι ι ℝ) i j * fderiv ℝ (fderiv ℝ v) z
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ K_lap)
        (hmeas : ENNReal.ofReal (1 / 2) * volume (ball x₀ ρ) ≤
          volume ({z | osc / 2 ≤ v z} ∩ ball x₀ ρ))
        {inf_v : ℝ} (hinf_witness : ∀ δ > 0, ∃ z ∈ ball x₀ ρ, v z ≤ inf_v + δ) :
        osc / (2 * T_m) - C_f * ρ ^ 2 * K_lap ≤ inf_v := by
      have hUE : TauCeti.PDE.UniformlyEllipticOn (ball x₀ (S * ρ))
          (fun _ ↦ (1 : Matrix ι ι ℝ)) 1 1 :=
        TauCeti.PDE.uniformlyEllipticOn_const_one_one _
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      by_contra hlt
      push Not at hlt
      set s : ℝ := max (inf_v + δ) (C_f * ρ ^ 2 * K_lap)
      have hCf_nn : 0 ≤ C_f * ρ ^ 2 * K_lap := by positivity
      have hinf_nn : 0 ≤ inf_v := by
        by_contra hn; push Not at hn
        obtain ⟨z, hz, hvz⟩ := hinf_witness (-inf_v / 2) (by linarith)
        have hnn := hv_nn z (hsub_sm (ball_subset_closedBall hz))
        linarith
      have hs_pos : 0 < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hs_le : s ≤ osc / (2 * T_m) := max_le (by linarith) (by linarith)
      obtain ⟨z₁, hz₁, hvz₁⟩ := hinf_witness δ hδ
      have hdec := hKS (lam := 1) (Lam := 1) (r := ρ) (K_rhs := K_lap) (x₀ := x₀)
        (a := fun _ ↦ (1 : Matrix ι ι ℝ)) (u := v) hρ hK hUE (by norm_num) hvc hvcd hv_nn hv_lap
        hs_pos ⟨z₁, hz₁, hvz₁.trans (le_max_left _ _)⟩ (by rw [div_one]; exact le_max_right _ _)
        ht_pos
      have hts_le : t_mid * s ≤ osc / 2 := by
        calc t_mid * s ≤ T_m * s := mul_le_mul_of_nonneg_right hTm_ge hs_pos.le
          _ ≤ T_m * (osc / (2 * T_m)) := mul_le_mul_of_nonneg_left hs_le hTm_pos.le
          _ = osc / 2 := by field_simp [hTm_pos.ne']
      have hsub_set : {z | osc / 2 ≤ v z} ∩ ball x₀ ρ ⊆ {z | t_mid * s ≤ v z} ∩ ball x₀ ρ :=
        inter_subset_inter_left _ fun _ hz ↦ hts_le.trans hz
      have hvol_le : ENNReal.ofReal (1 / 2) * volume (ball x₀ ρ) ≤
          ENNReal.ofReal (1 / 4) * volume (ball x₀ ρ) := by
        calc ENNReal.ofReal (1 / 2) * volume (ball x₀ ρ)
            ≤ volume ({z | osc / 2 ≤ v z} ∩ ball x₀ ρ) := hmeas
          _ ≤ volume ({z | t_mid * s ≤ v z} ∩ ball x₀ ρ) := measure_mono hsub_set
          _ ≤ ENNReal.ofReal (C₁ * t_mid ^ (-ε)) * volume (ball x₀ ρ) := hdec
          _ = ENNReal.ofReal (1 / 4) * volume (ball x₀ ρ) := by rw [ht_pow]
      have hball_pos : volume (ball x₀ ρ) ≠ 0 := (measure_ball_pos volume x₀ hρ).ne'
      have hball_top : volume (ball x₀ ρ) ≠ ⊤ := measure_ball_lt_top.ne
      have hhalf : ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (1 / 4) :=
        (ENNReal.mul_le_mul_iff_left hball_pos hball_top).mp hvol_le
      have h12 : (1 / 2 : ℝ) ≤ 1 / 4 :=
        (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hhalf
      linarith
    -- Dichotomy on `B_ρ`: at least one of `{u - m ≥ osc/2}` or `{M - u ≥ osc/2}` has half measure.
    set E₁ : Set (EuclideanSpace ℝ ι) := {z | osc / 2 ≤ u z - m} ∩ ball x₀ ρ
    set E₂ : Set (EuclideanSpace ℝ ι) := {z | osc / 2 ≤ M - u z} ∩ ball x₀ ρ
    have hunion : ball x₀ ρ ⊆ E₁ ∪ E₂ := by
      intro z hz
      by_cases hmid : (m + M) / 2 ≤ u z
      · exact Or.inl ⟨by change osc / 2 ≤ u z - m; dsimp only [osc]; linarith, hz⟩
      · exact Or.inr ⟨by change osc / 2 ≤ M - u z; dsimp only [osc]; linarith, hz⟩
    have hadd_meas : volume (ball x₀ ρ) ≤ volume E₁ + volume E₂ :=
      (measure_mono hunion).trans (measure_union_le E₁ E₂)
    have hdich : ENNReal.ofReal (1 / 2) * volume (ball x₀ ρ) ≤ volume E₁ ∨
        ENNReal.ofReal (1 / 2) * volume (ball x₀ ρ) ≤ volume E₂ := by
      by_contra hboth
      push Not at hboth
      have hsum : volume E₁ + volume E₂ <
          ENNReal.ofReal (1 / 2) * volume (ball x₀ ρ) +
            ENNReal.ofReal (1 / 2) * volume (ball x₀ ρ) :=
        ENNReal.add_lt_add hboth.1 hboth.2
      have h1 : ENNReal.ofReal (1 / 2) * volume (ball x₀ ρ) +
          ENNReal.ofReal (1 / 2) * volume (ball x₀ ρ) = volume (ball x₀ ρ) := by
        rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      rw [h1] at hsum
      exact not_le_of_gt hsum hadd_meas
    have hdiag_eq (f0 : EuclideanSpace ℝ ι → ℝ) (z : EuclideanSpace ℝ ι) :
        ∑ i : ι, ∑ j : ι, (1 : Matrix ι ι ℝ) i j * fderiv ℝ (fderiv ℝ f0) z
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          ∑ i : ι, fderiv ℝ (fderiv ℝ f0) z
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Matrix.one_apply_ne hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hρ2_le : C_f * ρ ^ 2 * K_lap ≤ A_lap * ρ := by
      have hρ_le_r : ρ ≤ r := hρ_le.trans (div_le_self hr.le hS.le)
      dsimp only [A_lap]
      have hnn : 0 ≤ C_f * K_lap * ρ := by positivity
      nlinarith
    have hθ_eq : osc / (2 * T_m) = 2 * θ₀ * osc := by
      dsimp only [θ₀]; field_simp [hTm_pos.ne']; ring
    rcases hdich with hE₁ | hE₂
    · -- Case 1: `u - m` is ≥ `osc/2` on half of `B_ρ`, so `m' - m` is bounded below.
      have hinf1 : ∀ δ > 0, ∃ z ∈ ball x₀ ρ, u z - m ≤ (m' - m) + δ := by
        intro δ hδ
        obtain ⟨y, hy_cb, huy⟩ : ∃ y ∈ closedBall x₀ ρ, u y < m' + δ / 2 := by
          obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ :=
            exists_lt_of_csInf_lt hne_sm (by linarith : m' < m' + δ / 2)
          exact ⟨y, hy, hlt⟩
        have hcont_y : ContinuousWithinAt u (closedBall x₀ ρ) y :=
          (hcont.mono (hsub_sm.trans hsub_big)).continuousWithinAt hy_cb
        have hy_cl : y ∈ closure (ball x₀ ρ) := by
          rw [closure_ball x₀ hρ.ne']; exact hy_cb
        have hnhds : ∀ᶠ z in 𝓝[closedBall x₀ ρ] y, u z < m' + δ :=
          hcont_y.eventually (Iio_mem_nhds (by linarith))
        have hmem_nhds : ∀ᶠ z in 𝓝[ball x₀ ρ] y, u z < m' + δ :=
          nhdsWithin_mono y ball_subset_closedBall hnhds
        have hne_nhds : (𝓝[ball x₀ ρ] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy_cl
        obtain ⟨z, hz_lt, hz_ball⟩ := (hmem_nhds.and self_mem_nhdsWithin).exists
        exact ⟨z, hz_ball, by linarith⟩
      have hv_lap : ∀ z ∈ ball x₀ (S * ρ),
          ∑ i : ι, ∑ j : ι, (1 : Matrix ι ι ℝ) i j * fderiv ℝ (fderiv ℝ (fun y ↦ u y - m)) z
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ K_lap := by
        intro z hz
        rw [hdiag_eq]
        have hfd : fderiv ℝ (fderiv ℝ (fun y ↦ u y - m)) z = fderiv ℝ (fderiv ℝ u) z := by
          have h1 : fderiv ℝ (fun y ↦ u y - m) = fderiv ℝ u := by
            funext y; exact fderiv_sub_const m
          rw [h1]
        rw [hfd]
        exact (abs_le.mp (hlap z (hball_big hz))).2
      have hres := hks_branch (fun y ↦ u y - m)
        ((hcont.mono hsub_big).sub continuousOn_const)
        ((hu.mono hball_big).sub contDiffOn_const)
        (fun z hz ↦ sub_nonneg.mpr (csInf_le hbddB_big ⟨z, hz, rfl⟩))
        hv_lap hE₁ hinf1
      linarith [hM'_le_M, hρ2_le, hθ_eq, mul_nonneg hθ₀0.le hosc_nn]
    · -- Case 2: `M - u` is ≥ `osc/2` on half of `B_ρ`, so `M - M'` is bounded below.
      have hinf2 : ∀ δ > 0, ∃ z ∈ ball x₀ ρ, M - u z ≤ (M - M') + δ := by
        intro δ hδ
        obtain ⟨y, hy_cb, huy⟩ : ∃ y ∈ closedBall x₀ ρ, M' - δ / 2 < u y := by
          obtain ⟨_, ⟨y, hy, rfl⟩, hgt⟩ :=
            exists_lt_of_lt_csSup hne_sm (by linarith : M' - δ / 2 < M')
          exact ⟨y, hy, hgt⟩
        have hcont_y : ContinuousWithinAt u (closedBall x₀ ρ) y :=
          (hcont.mono (hsub_sm.trans hsub_big)).continuousWithinAt hy_cb
        have hy_cl : y ∈ closure (ball x₀ ρ) := by
          rw [closure_ball x₀ hρ.ne']; exact hy_cb
        have hnhds : ∀ᶠ z in 𝓝[closedBall x₀ ρ] y, M' - δ < u z :=
          hcont_y.eventually (Ioi_mem_nhds (by linarith))
        have hmem_nhds : ∀ᶠ z in 𝓝[ball x₀ ρ] y, M' - δ < u z :=
          nhdsWithin_mono y ball_subset_closedBall hnhds
        have hne_nhds : (𝓝[ball x₀ ρ] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy_cl
        obtain ⟨z, hz_gt, hz_ball⟩ := (hmem_nhds.and self_mem_nhdsWithin).exists
        exact ⟨z, hz_ball, by linarith⟩
      have hv_lap : ∀ z ∈ ball x₀ (S * ρ),
          ∑ i : ι, ∑ j : ι, (1 : Matrix ι ι ℝ) i j * fderiv ℝ (fderiv ℝ (fun y ↦ M - u y)) z
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ K_lap := by
        intro z hz
        rw [hdiag_eq]
        have hfd : fderiv ℝ (fderiv ℝ (fun y ↦ M - u y)) z = -fderiv ℝ (fderiv ℝ u) z := by
          have h1 : fderiv ℝ (fun y ↦ M - u y) = fun y ↦ -fderiv ℝ u y := by
            funext y; exact fderiv_const_sub M
          rw [h1]
          exact fderiv_neg
        rw [hfd]
        simp only [neg_apply, Finset.sum_neg_distrib]
        linarith [(abs_le.mp (hlap z (hball_big hz))).1]
      have hres := hks_branch (fun y ↦ M - u y)
        (continuousOn_const.sub (hcont.mono hsub_big))
        (contDiffOn_const.sub (hu.mono hball_big))
        (fun z hz ↦ sub_nonneg.mpr (le_csSup hbddA_big ⟨z, hz, rfl⟩))
        hv_lap hE₂ hinf2
      linarith [hm_le_m', hρ2_le, hθ_eq, mul_nonneg hθ₀0.le hosc_nn]
  exact hiter (fun _ ↦ u) (fun _ ↦ hcont) (fun _ ↦ hbdd) hdecay 0

end OscillationIteration

end TauCeti.MongeAmpere

end
