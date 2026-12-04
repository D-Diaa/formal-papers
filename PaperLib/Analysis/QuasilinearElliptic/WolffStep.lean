module

public import PaperLib.Analysis.NonlinearPotentialPDE.WolffUpperTest
public import PaperLib.Analysis.QuasilinearElliptic.LogCrossover

import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.MeasureTheory.Function.Holder

/-!
# Scale-Invariant Kilpeläinen–Malý Step for Quasilinear Elliptic Solutions

This module establishes the scale-invariant Kilpeläinen–Malý Caccioppoli–Sobolev step for
nonnegative weak solutions of divergence-form quasilinear elliptic equations
$-\mathrm{div}\, A(x, u, \nabla u) = f$: testing `IsWeakQuasilinearSol.integral_eq_of_w1p0_bounded`
on $B(x_0, r)$ against $\eta^n \psi_{l, d, \delta}(u)$, absorbing the cutoff gradient via Young's
inequality, and applying the scale-invariant ball Sobolev composition inequality
`PDE.qe_exists_sobolev_ball_smul_comp` to $\eta^n G_{l, d, \gamma}(u)$.

## Main declarations

* `PDE.exists_km_quasilinear_step_const`: scale-invariant single-step Kilpeläinen–Malý inequality
  for weak quasilinear solutions $-\mathrm{div}\, A(x, u, \nabla u) = f$.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace PDE

open TauCeti TauCeti.PDE


/-! ### 1. Scale-Invariant Kilpeläinen–Malý Step for Quasilinear Equations -/

section KilpelainenMalyStep

variable {N : ℕ}

private lemma two_le_ceil_of_one_lt {p : ℝ} (hp1 : 1 < p) : 2 ≤ Nat.ceil p := by
  have : 1 < Nat.ceil p := by exact_mod_cast (hp1.trans_le (Nat.le_ceil p))
  omega

private lemma gradient_pow_norm_le {n : ℕ} {B : ℝ}
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη_cd : ContDiff ℝ 1 η)
    (hη_01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hη_grad : ∀ x, ‖gradient η x‖ ≤ B)
    (x : EuclideanSpace ℝ (Fin N)) :
    ‖gradient (fun y ↦ η y ^ n) x‖ ≤ (n : ℝ) * B := by
  rw [gradient_pow_apply hη_cd n x, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (hη_01 x).1 _))]
  calc (n : ℝ) * η x ^ (n - 1) * ‖gradient η x‖
      ≤ (n : ℝ) * 1 * B :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_one₀ (hη_01 x).1 (hη_01 x).2) (Nat.cast_nonneg n))
          (hη_grad x) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg n) zero_le_one)
    _ = (n : ℝ) * B := by ring

private def kmStepCpsi (N : ℕ) (p : ℝ) : ℝ :=
  let δ := kmDelta N p
  max (δ / 2 ^ p) (δ ^ (1 - p)) * 2 ^ ((δ / 2 + 1) * (p - 1))

private def kmStepCy (N : ℕ) (p C₁ C₂ : ℝ) : ℝ :=
  (2 * (p - 1)) ^ (p - 1) * (C₂ * (Nat.ceil p : ℝ) / p) ^ p * kmStepCpsi N p / C₁ ^ (p - 1)

private lemma kmStepCpsi_pos [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    0 < kmStepCpsi N p := by
  have hδ : 0 < kmDelta N p := kmDelta_pos hp1 hpN
  dsimp only [kmStepCpsi]
  exact mul_pos (lt_of_lt_of_le (by positivity) (le_max_left _ _)) (by positivity)

private lemma kmStepCy_pos [NeZero N] {p C₁ C₂ : ℝ}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) (hC1 : 0 < C₁) (hC2 : 0 < C₂) :
    0 < kmStepCy N p C₁ C₂ := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hn_pos : (0 : ℝ) < (Nat.ceil p : ℝ) := by positivity
  have hCψ := kmStepCpsi_pos (N := N) hp1 hpN
  dsimp only [kmStepCy]
  positivity

private lemma km_caccioppoli_young_pointwise [NeZero N] {p C₁ C₂ : ℝ}
    (hp1 : 1 < p) (hpN : p < (N : ℝ)) (hC1 : 0 < C₁) (hC2 : 0 < C₂)
    {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη_cd : ContDiff ℝ 1 η)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    {l d : ℝ} (hd : 0 < d) (u_x : ℝ) (gu_x : EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N))
    (hxA : ∀ s ξ, C₁ * ‖ξ‖ ^ p ≤ ⟪ξ, A x s ξ⟫_ℝ ∧ ‖A x s ξ‖ ≤ C₂ * ‖ξ‖ ^ (p - 1)) :
    let δ : ℝ := kmDelta N p
    let s : ℝ := kmExpS N p
    let n : ℕ := Nat.ceil p
    let C_y : ℝ := kmStepCy N p C₁ C₂
    (C₁ / 2) * ((η x ^ n) * kmPsiDeriv l d δ u_x * ‖gu_x‖ ^ p) -
        (C_y * d ^ (p - 1) * max ((u_x - l) / d) 0 ^ s * ‖gradient η x‖ ^ p) ≤
      ⟪A x u_x gu_x,
        (η x ^ n * deriv (kmPsi l d δ) u_x) • gu_x +
          kmPsi l d δ u_x • gradient (fun y ↦ η y ^ n) x⟫_ℝ := by
  intro δ s n C_y
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hδ : 0 < δ := kmDelta_pos hp1 hpN.le
  have hn0 : n ≠ 0 := by have := two_le_ceil_of_one_lt hp1; omega
  have hηn_01 : 0 ≤ η x ^ n ∧ η x ^ n ≤ 1 :=
    ⟨pow_nonneg (hη01 x).1 n, pow_le_one₀ (hη01 x).1 (hη01 x).2⟩
  set Cψ : ℝ := kmStepCpsi N p
  have hCψ_nn : 0 ≤ Cψ := by
    dsimp only [Cψ, kmStepCpsi]
    exact mul_nonneg (le_max_of_le_left (by positivity)) (by positivity)
  set term1_x : ℝ := (η x ^ n) * kmPsiDeriv l d δ u_x * ‖gu_x‖ ^ p
  set term2_x : ℝ := C_y * d ^ (p - 1) * max ((u_x - l) / d) 0 ^ s * ‖gradient η x‖ ^ p
  rw [gradient_pow_apply hη_cd n x, smul_smul, inner_add_right,
    inner_smul_right, inner_smul_right]
  have hcoerc : C₁ * term1_x ≤ (η x ^ n * kmPsiDeriv l d δ u_x) * ⟪A x u_x gu_x, gu_x⟫_ℝ := by
    dsimp only [term1_x]
    rw [real_inner_comm]
    calc C₁ * ((η x ^ n) * kmPsiDeriv l d δ u_x * ‖gu_x‖ ^ p)
        = ((η x ^ n) * kmPsiDeriv l d δ u_x) * (C₁ * ‖gu_x‖ ^ p) := by ring
      _ ≤ ((η x ^ n) * kmPsiDeriv l d δ u_x) * ⟪gu_x, A x u_x gu_x⟫_ℝ :=
          mul_le_mul_of_nonneg_left (hxA u_x gu_x).1
            (mul_nonneg hηn_01.1 (kmPsiDeriv_nonneg hd hδ _))
  have habs : |kmPsi l d δ u_x * ((n : ℝ) * η x ^ (n - 1)) *
      ⟪A x u_x gu_x, gradient η x⟫_ℝ| ≤ (C₁ / 2) * term1_x + term2_x := by
    by_cases hw : u_x ≤ l
    · have hψ0 : kmPsi l d δ u_x = 0 := kmPsi_eq_zero_of_le hw
      rw [hψ0, zero_mul, zero_mul, abs_zero]
      have ht1_nn : 0 ≤ term1_x :=
        mul_nonneg (mul_nonneg hηn_01.1 (kmPsiDeriv_nonneg hd hδ _))
          (Real.rpow_nonneg (norm_nonneg _) _)
      have ht2_nn : 0 ≤ term2_x := by
        have hCy_nn : 0 ≤ C_y := by
          dsimp only [C_y, kmStepCy]
          exact div_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (Real.rpow_nonneg (by positivity) _)) hCψ_nn) (Real.rpow_nonneg hC1.le _)
        dsimp only [term2_x]
        exact mul_nonneg (mul_nonneg (mul_nonneg hCy_nn (Real.rpow_nonneg hd.le _))
          (Real.rpow_nonneg (le_max_right _ _) _)) (Real.rpow_nonneg (norm_nonneg _) _)
      exact add_nonneg (mul_nonneg (half_pos hC1).le ht1_nn) ht2_nn
    · push Not at hw
      have hψ'_pos : 0 < kmPsiDeriv l d δ u_x := kmPsiDeriv_pos_of_gt hd hδ hw
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      set A_y : ℝ := C₁ ^ (1 / p) * η x ^ ((n : ℝ) / p) *
        kmPsiDeriv l d δ u_x ^ (1 / p) * ‖gu_x‖
      set B_y : ℝ := ((n : ℝ) / p) * (C₂ / C₁ ^ ((p - 1) / p)) *
        (kmPsi l d δ u_x / kmPsiDeriv l d δ u_x ^ ((p - 1) / p)) * ‖gradient η x‖
      have hA_nn : 0 ≤ A_y := by
        dsimp only [A_y]
        exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hC1.le _)
          (Real.rpow_nonneg (hη01 x).1 _)) (Real.rpow_nonneg hψ'_pos.le _)) (norm_nonneg _)
      have hB_nn : 0 ≤ B_y := by
        dsimp only [B_y]
        exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hn_pos.le hp0.le)
          (div_nonneg hC2.le (Real.rpow_nonneg hC1.le _)))
          (div_nonneg (kmPsi_nonneg (l := l) (d := d) hδ u_x) (Real.rpow_nonneg hψ'_pos.le _)))
          (norm_nonneg _)
      have hY := young_p_absorb hp1 hA_nn hB_nn one_pos
      have hAp_y : A_y ^ p = C₁ * term1_x := by
        dsimp only [A_y, term1_x]
        rw [Real.mul_rpow (mul_nonneg (mul_nonneg (by positivity)
              (Real.rpow_nonneg (hη01 x).1 _)) (Real.rpow_nonneg hψ'_pos.le _)) (norm_nonneg _),
          Real.mul_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg (hη01 x).1 _))
            (Real.rpow_nonneg hψ'_pos.le _),
          Real.mul_rpow (by positivity) (Real.rpow_nonneg (hη01 x).1 _),
          ← Real.rpow_mul hC1.le, ← Real.rpow_mul (hη01 x).1, ← Real.rpow_mul hψ'_pos.le,
          div_mul_cancel₀ _ hp0.ne', div_mul_cancel₀ _ hp0.ne',
          Real.rpow_one, Real.rpow_one, Real.rpow_natCast]
        ring
      have hBp_y : (2 * (p - 1) / 1) ^ (p - 1) * B_y ^ p ≤ term2_x := by
        rw [div_one]
        have hψ_ratio := kmPsi_rpow_le_kmPsiDeriv (N := N) (l := l) (d := d) hp1 hpN.le hd u_x
        have hdiv_le : kmPsi l d δ u_x ^ p / kmPsiDeriv l d δ u_x ^ (p - 1) ≤
            Cψ * d ^ (p - 1) * max ((u_x - l) / d) 0 ^ s :=
          (div_le_iff₀ (Real.rpow_pos_of_pos hψ'_pos _)).mpr hψ_ratio
        have hcn : C₂ ^ p * ((n : ℝ) / p) ^ p = (C₂ * (Nat.ceil p : ℝ) / p) ^ p := by
          dsimp only [n]
          rw [← Real.mul_rpow hC2.le (by positivity), mul_div_assoc]
        dsimp only [B_y, term2_x, C_y, kmStepCy]
        rw [Real.mul_rpow (mul_nonneg (mul_nonneg (by positivity)
              (div_nonneg hC2.le (Real.rpow_nonneg hC1.le _)))
              (div_nonneg (kmPsi_nonneg hδ _) (Real.rpow_nonneg hψ'_pos.le _))) (norm_nonneg _),
          Real.mul_rpow (mul_nonneg (by positivity)
              (div_nonneg hC2.le (Real.rpow_nonneg hC1.le _)))
              (div_nonneg (kmPsi_nonneg hδ _) (Real.rpow_nonneg hψ'_pos.le _)),
          Real.mul_rpow (by positivity) (div_nonneg hC2.le (Real.rpow_nonneg hC1.le _)),
          Real.div_rpow hC2.le (Real.rpow_nonneg hC1.le _),
          ← Real.rpow_mul hC1.le, div_mul_cancel₀ _ hp0.ne',
          Real.div_rpow (kmPsi_nonneg hδ _) (Real.rpow_nonneg hψ'_pos.le _),
          ← Real.rpow_mul hψ'_pos.le, div_mul_cancel₀ _ hp0.ne']
        calc (2 * (p - 1)) ^ (p - 1) * (((n : ℝ) / p) ^ p * (C₂ ^ p / C₁ ^ (p - 1)) *
              (kmPsi l d δ u_x ^ p / kmPsiDeriv l d δ u_x ^ (p - 1)) *
              ‖gradient η x‖ ^ p)
            ≤ (2 * (p - 1)) ^ (p - 1) * (((n : ℝ) / p) ^ p * (C₂ ^ p / C₁ ^ (p - 1)) *
                (Cψ * d ^ (p - 1) * max ((u_x - l) / d) 0 ^ s) *
                ‖gradient η x‖ ^ p) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hdiv_le (by positivity))
                (Real.rpow_nonneg (norm_nonneg _) _)) (by positivity)
          _ = (2 * (p - 1)) ^ (p - 1) * (C₂ ^ p * ((n : ℝ) / p) ^ p) * Cψ / C₁ ^ (p - 1) *
                d ^ (p - 1) * max ((u_x - l) / d) 0 ^ s * ‖gradient η x‖ ^ p := by ring
          _ = _ := by rw [hcn]
      have hAB_ge : |kmPsi l d δ u_x * ((n : ℝ) * η x ^ (n - 1)) *
          ⟪A x u_x gu_x, gradient η x⟫_ℝ| ≤ p * A_y ^ (p - 1) * B_y := by
        have hη_pow := rpow_nat_pred_le_ceil_div hp1 (hη01 x).1 (hη01 x).2
        have hAp1 : A_y ^ (p - 1) = C₁ ^ ((p - 1) / p) * (η x ^ ((n : ℝ) / p)) ^ (p - 1) *
            kmPsiDeriv l d δ u_x ^ ((p - 1) / p) * ‖gu_x‖ ^ (p - 1) := by
          dsimp only [A_y]
          rw [Real.mul_rpow (mul_nonneg (mul_nonneg (by positivity)
                (Real.rpow_nonneg (hη01 x).1 _)) (Real.rpow_nonneg hψ'_pos.le _)) (norm_nonneg _),
            Real.mul_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg (hη01 x).1 _))
              (Real.rpow_nonneg hψ'_pos.le _),
            Real.mul_rpow (by positivity) (Real.rpow_nonneg (hη01 x).1 _),
            ← Real.rpow_mul hC1.le, ← Real.rpow_mul hψ'_pos.le,
            one_div_mul_eq_div]
        have hprod_eq : p * A_y ^ (p - 1) * B_y =
            kmPsi l d δ u_x * ((n : ℝ) * (η x ^ ((n : ℝ) / p)) ^ (p - 1)) *
              ((C₂ * ‖gu_x‖ ^ (p - 1)) * ‖gradient η x‖) := by
          rw [hAp1]; dsimp only [B_y]
          have hC1_ne : C₁ ^ ((p - 1) / p) ≠ 0 := (Real.rpow_pos_of_pos hC1 _).ne'
          have hψ_ne : kmPsiDeriv l d δ u_x ^ ((p - 1) / p) ≠ 0 :=
            (Real.rpow_pos_of_pos hψ'_pos _).ne'
          calc p * (C₁ ^ ((p - 1) / p) * (η x ^ ((n : ℝ) / p)) ^ (p - 1) *
                  kmPsiDeriv l d δ u_x ^ ((p - 1) / p) * ‖gu_x‖ ^ (p - 1)) *
                ((n : ℝ) / p * (C₂ / C₁ ^ ((p - 1) / p)) *
                  (kmPsi l d δ u_x / kmPsiDeriv l d δ u_x ^ ((p - 1) / p)) * ‖gradient η x‖)
              = (p * ((n : ℝ) / p)) * (C₁ ^ ((p - 1) / p) * (C₂ / C₁ ^ ((p - 1) / p))) *
                  (kmPsiDeriv l d δ u_x ^ ((p - 1) / p) *
                    (kmPsi l d δ u_x / kmPsiDeriv l d δ u_x ^ ((p - 1) / p))) *
                  ((η x ^ ((n : ℝ) / p)) ^ (p - 1) * ‖gu_x‖ ^ (p - 1) * ‖gradient η x‖) := by ring
            _ = (n : ℝ) * C₂ * kmPsi l d δ u_x *
                  ((η x ^ ((n : ℝ) / p)) ^ (p - 1) * ‖gu_x‖ ^ (p - 1) * ‖gradient η x‖) := by
                rw [mul_div_cancel₀ _ hp0.ne', mul_div_cancel₀ _ hC1_ne, mul_div_cancel₀ _ hψ_ne]
            _ = _ := by ring
        rw [hprod_eq, abs_mul,
          abs_of_nonneg (mul_nonneg (kmPsi_nonneg hδ _)
            (mul_nonneg hn_pos.le (pow_nonneg (hη01 x).1 _)))]
        calc kmPsi l d δ u_x * ((n : ℝ) * η x ^ (n - 1)) *
                |⟪A x u_x gu_x, gradient η x⟫_ℝ|
            ≤ kmPsi l d δ u_x * ((n : ℝ) * (η x ^ ((n : ℝ) / p)) ^ (p - 1)) *
                (‖A x u_x gu_x‖ * ‖gradient η x‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hη_pow hn_pos.le) (kmPsi_nonneg hδ _))
                (abs_real_inner_le_norm _ _) (abs_nonneg _)
                (mul_nonneg (kmPsi_nonneg hδ _)
                  (mul_nonneg hn_pos.le (Real.rpow_nonneg (Real.rpow_nonneg (hη01 x).1 _) _)))
          _ ≤ kmPsi l d δ u_x * ((n : ℝ) * (η x ^ ((n : ℝ) / p)) ^ (p - 1)) *
                ((C₂ * ‖gu_x‖ ^ (p - 1)) * ‖gradient η x‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (hxA u_x gu_x).2 (norm_nonneg _))
                (mul_nonneg (kmPsi_nonneg hδ _)
                  (mul_nonneg hn_pos.le (Real.rpow_nonneg (Real.rpow_nonneg (hη01 x).1 _) _)))
      have hY' : p * A_y ^ (p - 1) * B_y ≤ (C₁ / 2) * term1_x + term2_x := by
        linarith [hY, hAp_y, hBp_y]
      exact hAB_ge.trans hY'
  rw [deriv_kmPsi hd]
  linarith [(abs_le.mp habs).1]

private lemma km_caccioppoli_term2_integrable [NeZero N] {p C₁ C₂ c_η : ℝ}
    (hp1 : 1 < p) (hpN : p < (N : ℝ)) (hC1 : 0 < C₁) (hC2 : 0 < C₂)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {r l d : ℝ}
    (hl : 0 ≤ l) (hd : 0 < d)
    (hu_lp : MemLp u (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ r)))
    (hu_nn : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ r), 0 ≤ u x)
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη_cd : ContDiff ℝ 1 η)
    (hη_grad_r : ∀ x, ‖gradient η x‖ ≤ 2 * c_η / r) :
    IntegrableOn (fun x ↦ max ((u x - l) / d) 0 ^ kmExpS N p) (Metric.ball x₀ r) volume ∧
    IntegrableOn (fun x ↦ kmStepCy N p C₁ C₂ * d ^ (p - 1) *
      max ((u x - l) / d) 0 ^ kmExpS N p * ‖gradient η x‖ ^ p) (Metric.ball x₀ r) volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  set s : ℝ := kmExpS N p
  set C_y : ℝ := kmStepCy N p C₁ C₂
  have hs : 0 < s := kmExpS_pos hp1 hpN.le
  have hs_le_p : s ≤ p := by
    dsimp only [s]
    rw [kmExpS_def]
    have h1 := kmDelta_mul_sub_one_le_one (N := N) hp1
    linarith
  have : IsFiniteMeasure (volume.restrict (Metric.ball x₀ r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hu_m : AEStronglyMeasurable u (volume.restrict (Metric.ball x₀ r)) :=
    hu_lp.aestronglyMeasurable
  have hu_p_int : IntegrableOn (fun x ↦ ‖u x‖ ^ p) (Metric.ball x₀ r) volume := by
    change Integrable _ (volume.restrict (Metric.ball x₀ r))
    simpa [ENNReal.toReal_ofReal hp0.le] using
      hu_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hCy : 0 < C_y := kmStepCy_pos hp1 hpN.le hC1 hC2
  have hmax_s_int : IntegrableOn (fun x ↦ max ((u x - l) / d) 0 ^ s) (Metric.ball x₀ r) volume := by
    have hcont_s : Continuous (fun t : ℝ ↦ max ((t - l) / d) 0 ^ s) :=
      (((continuous_id.sub continuous_const).div_const d).max continuous_const).rpow_const
        (fun _ ↦ Or.inr hs.le)
    have hmeas : AEStronglyMeasurable (fun x ↦ max ((u x - l) / d) 0 ^ s)
        (volume.restrict (Metric.ball x₀ r)) :=
      hcont_s.comp_aestronglyMeasurable hu_m
    refine ((integrableOn_const (C := 1 + d ^ (-p)) measure_ball_lt_top.ne).add
      (hu_p_int.const_mul (d ^ (-p)))).mono' hmeas ?_
    filter_upwards [hu_nn] with x hux
    have hnn : 0 ≤ max ((u x - l) / d) 0 := le_max_right _ _
    have hnu : ‖u x‖ = u x := Real.norm_of_nonneg hux
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnn s), hnu]
    have hbase_le : max ((u x - l) / d) 0 ≤ u x / d :=
      max_le (div_le_div_of_nonneg_right (by linarith) hd.le) (div_nonneg hux hd.le)
    have hsp : max ((u x - l) / d) 0 ^ s ≤ 1 + (u x / d) ^ p := by
      rcases le_or_gt (max ((u x - l) / d) 0) 1 with hle1 | hgt1
      · linarith [Real.rpow_le_one hnn hle1 hs.le, Real.rpow_nonneg (div_nonneg hux hd.le) p]
      · calc max ((u x - l) / d) 0 ^ s
            ≤ max ((u x - l) / d) 0 ^ p :=
              Real.rpow_le_rpow_of_exponent_le hgt1.le hs_le_p
          _ ≤ (u x / d) ^ p := Real.rpow_le_rpow hnn hbase_le hp0.le
          _ ≤ 1 + (u x / d) ^ p := by linarith
    rw [Real.div_rpow hux hd.le, div_eq_mul_inv (u x ^ p), ← Real.rpow_neg hd.le,
      mul_comm (u x ^ p)] at hsp
    linarith [Real.rpow_nonneg hd.le (-p)]
  have hgη_cont : Continuous (gradient η) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hη_cd.continuous_fderiv one_ne_zero)
  have ht2_int : IntegrableOn (fun x ↦ C_y * d ^ (p - 1) *
      max ((u x - l) / d) 0 ^ s * ‖gradient η x‖ ^ p) (Metric.ball x₀ r) volume := by
    refine (hmax_s_int.const_mul (C_y * d ^ (p - 1) * (2 * c_η / r) ^ p)).mono'
      (((hmax_s_int.aestronglyMeasurable.const_mul _).mul
        (hgη_cont.norm.rpow_const (fun _ ↦ Or.inr hp0.le)).aestronglyMeasurable.restrict))
      (Eventually.of_forall fun x ↦ ?_)
    have hnn : 0 ≤ C_y * d ^ (p - 1) * max ((u x - l) / d) 0 ^ s * ‖gradient η x‖ ^ p := by
      have : 0 ≤ max ((u x - l) / d) 0 := le_max_right _ _; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hgr_le : ‖gradient η x‖ ^ p ≤ (2 * c_η / r) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) (hη_grad_r x) hp0.le
    calc C_y * d ^ (p - 1) * max ((u x - l) / d) 0 ^ s * ‖gradient η x‖ ^ p
        ≤ C_y * d ^ (p - 1) * max ((u x - l) / d) 0 ^ s * (2 * c_η / r) ^ p :=
          mul_le_mul_of_nonneg_left hgr_le (by
            have : 0 ≤ max ((u x - l) / d) 0 := le_max_right _ _; positivity)
      _ = _ := by ring
  exact ⟨hmax_s_int, ht2_int⟩

private lemma km_caccioppoli_integral_bound {p C₁ C_y c_η r d : ℝ}
    (hC1 : 0 < C₁) (hCy : 0 < C_y) (hc_η : 0 < c_η) (hr : 0 < r) (hd : 0 < d)
    {N : ℕ} {x₀ : EuclideanSpace ℝ (Fin N)}
    {f term1 maxTerm gnorm : EuclideanSpace ℝ (Fin N) → ℝ}
    (ht1_int : IntegrableOn term1 (Metric.ball x₀ r) volume)
    (hmax_int : IntegrableOn maxTerm (Metric.ball x₀ r) volume)
    (ht2_int : IntegrableOn (fun x ↦ C_y * d ^ (p - 1) * maxTerm x * gnorm x ^ p)
      (Metric.ball x₀ r) volume)
    (hmax_nn : ∀ x, 0 ≤ maxTerm x)
    (hint_sub : ∫ x in Metric.ball x₀ r,
      ((C₁ / 2) * term1 x - C_y * d ^ (p - 1) * maxTerm x * gnorm x ^ p) ∂volume ≤
      ∫ x in Metric.ball x₀ r, f x ∂volume)
    (hgnorm_le : ∀ x, gnorm x ^ p ≤ (2 * c_η / r) ^ p) :
    ∫ x in Metric.ball x₀ r, term1 x ∂volume ≤
      (2 / C₁) * ∫ x in Metric.ball x₀ r, f x ∂volume +
      (2 / C₁) * C_y * (2 * c_η) ^ p * (d ^ (p - 1) / r ^ p) *
        ∫ x in Metric.ball x₀ r, maxTerm x ∂volume := by
  rw [integral_sub (ht1_int.const_mul (C₁ / 2)) ht2_int, integral_const_mul] at hint_sub
  have ht2_bd : ∫ x in Metric.ball x₀ r, C_y * d ^ (p - 1) * maxTerm x * gnorm x ^ p ∂volume ≤
      (C_y * d ^ (p - 1) * (2 * c_η) ^ p / r ^ p) *
        ∫ x in Metric.ball x₀ r, maxTerm x ∂volume := by
    have h1 : ∫ x in Metric.ball x₀ r, C_y * d ^ (p - 1) * maxTerm x * gnorm x ^ p ∂volume ≤
        ∫ x in Metric.ball x₀ r, (C_y * d ^ (p - 1) * (2 * c_η / r) ^ p) * maxTerm x ∂volume := by
      refine integral_mono ht2_int (hmax_int.const_mul _) fun x ↦ ?_
      have hsub : (C_y * d ^ (p - 1) * (2 * c_η / r) ^ p) * maxTerm x -
          C_y * d ^ (p - 1) * maxTerm x * gnorm x ^ p =
          C_y * d ^ (p - 1) * maxTerm x * ((2 * c_η / r) ^ p - gnorm x ^ p) := by ring
      have hdiff_nn : 0 ≤ C_y * d ^ (p - 1) * maxTerm x * ((2 * c_η / r) ^ p - gnorm x ^ p) :=
        mul_nonneg (mul_nonneg (mul_nonneg hCy.le (Real.rpow_nonneg hd.le _)) (hmax_nn x))
          (sub_nonneg.mpr (hgnorm_le x))
      linarith
    rw [integral_const_mul] at h1
    have hrew : C_y * d ^ (p - 1) * (2 * c_η / r) ^ p =
        C_y * d ^ (p - 1) * (2 * c_η) ^ p / r ^ p := by
      rw [Real.div_rpow (by positivity) hr.le]; ring
    rwa [hrew] at h1
  have h1 : (C₁ / 2) * ∫ x in Metric.ball x₀ r, term1 x ∂volume ≤
      ∫ x in Metric.ball x₀ r, f x ∂volume +
      (C_y * d ^ (p - 1) * (2 * c_η) ^ p / r ^ p) *
        ∫ x in Metric.ball x₀ r, maxTerm x ∂volume := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 / C₁ by positivity)
  have hcancel : (2 / C₁) * ((C₁ / 2) * ∫ x in Metric.ball x₀ r, term1 x ∂volume) =
      ∫ x in Metric.ball x₀ r, term1 x ∂volume := by field_simp [hC1.ne']
  rw [hcancel] at h2
  calc ∫ x in Metric.ball x₀ r, term1 x ∂volume
      ≤ (2 / C₁) * (∫ x in Metric.ball x₀ r, f x ∂volume +
          (C_y * d ^ (p - 1) * (2 * c_η) ^ p / r ^ p) *
            ∫ x in Metric.ball x₀ r, maxTerm x ∂volume) := h2
    _ = _ := by ring

private lemma km_caccioppoli_weak_eq [NeZero N] {p C₁ C₂ : ℝ}
    (hp1 : 1 < p) (hpN : p < (N : ℝ))
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    {f u : EuclideanSpace ℝ (Fin N) → ℝ} {gu : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hsol : IsWeakQuasilinearSol p Ω A f u) (hgu : HasWeakGradLoc p Ω u gu)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r l d : ℝ}
    (hd : 0 < d) (hcbΩ : Metric.closedBall x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hf_nn : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ r), 0 ≤ f x)
    {η : EuclideanSpace ℝ (Fin N) → ℝ}
    (hη_sm : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hηB : tsupport η ⊆ Metric.ball x₀ r) :
    IntegrableOn
      (fun x ↦ ⟪A x (u x) (gu x),
        (η x ^ Nat.ceil p * kmPsiDeriv l d (kmDelta N p) (u x)) • gu x +
          kmPsi l d (kmDelta N p) (u x) • gradient (fun y ↦ η y ^ Nat.ceil p) x⟫_ℝ)
      (Metric.ball x₀ r) volume ∧
    ∫ x in Metric.ball x₀ r,
        ⟪A x (u x) (gu x),
          (η x ^ Nat.ceil p * kmPsiDeriv l d (kmDelta N p) (u x)) • gu x +
            kmPsi l d (kmDelta N p) (u x) • gradient (fun y ↦ η y ^ Nat.ceil p) x⟫_ℝ ∂volume ≤
      ∫ x in Metric.ball x₀ r, f x ∂volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set δ : ℝ := kmDelta N p
  have hδ : 0 < δ := kmDelta_pos hp1 hpN.le
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1.le⟩
  set n : ℕ := Nat.ceil p
  have hn2 : 2 ≤ n := two_le_ceil_of_one_lt hp1
  have hn0 : n ≠ 0 := by omega
  rcases hsol with ⟨gu₀, hgu₀, hf_loc, heq⟩
  have hsol' : IsWeakQuasilinearSol p Ω A f u := ⟨gu₀, hgu₀, hf_loc, heq⟩
  let V : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  have hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin N)))) :=
    (isCompact_closedBall x₀ r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hVO : closure (V : Set (EuclideanSpace ℝ (Fin N))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
    closure_ball_subset_closedBall.trans hcbΩ
  obtain ⟨W, hWv, hWg⟩ := hgu.exists_w1p hVc hVO
  let ηn : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ η x ^ n
  have hηn_B : tsupport ηn ⊆ Metric.ball x₀ r := (tsupport_pow_le hn0).trans hηB
  have hηn_01 : ∀ x, 0 ≤ ηn x ∧ ηn x ≤ 1 := fun x ↦
    ⟨pow_nonneg (hη01 x).1 n, pow_le_one₀ (hη01 x).1 (hη01 x).2⟩
  let ηn_tf : 𝓓(V, ℝ) :=
    ⟨ηn, hη_sm.pow n, hasCompactSupport_pow_of_ne_zero hηc hn0, hηn_B⟩
  let L_ψ : ℝ≥0 := ⟨δ / d, by positivity⟩
  have hL_ψ : ∀ t, ‖deriv (kmPsi l d δ) t‖₊ ≤ L_ψ := fun t ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    exact abs_deriv_kmPsi_le hd hδ t
  let w_test :=
    TauCeti.W1p.testFunctionSMulComp ENNReal.ofReal_ne_top ηn_tf (contDiff_kmPsi hd) hL_ψ W
  have hw_mem :=
    TauCeti.W1p.testFunctionSMulComp_mem_w1p0Submodule ENNReal.ofReal_ne_top ηn_tf
      (contDiff_kmPsi hd) hL_ψ W
  let w₀ : TauCeti.W1p0 volume V (ENNReal.ofReal p) := ⟨w_test, hw_mem⟩
  have hw_val_ae : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ r),
      TauCeti.W1p.value w_test x = ηn x * kmPsi l d δ (u x) := by
    filter_upwards [TauCeti.W1p.value_testFunctionSMulComp_ae ENNReal.ofReal_ne_top ηn_tf
      (contDiff_kmPsi hd) hL_ψ W, hWv] with x hx1 hx2
    rw [hx1, hx2]; rfl
  have hw_grad_ae : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ r),
      TauCeti.W1p.gradient w_test x =
        (ηn x * kmPsiDeriv l d δ (u x)) • gu x + kmPsi l d δ (u x) • gradient ηn x := by
    filter_upwards [TauCeti.W1p.gradient_testFunctionSMulComp_ae ENNReal.ofReal_ne_top ηn_tf
      (contDiff_kmPsi hd) hL_ψ W, hWv, hWg] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3, deriv_kmPsi hd]; rfl
  have hw_bdd : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ r),
      |TauCeti.W1p.value w_test x| ≤ 1 := by
    filter_upwards [hw_val_ae] with x hx
    rw [hx, abs_of_nonneg (mul_nonneg (hηn_01 x).1 (kmPsi_nonneg hδ _))]
    exact (mul_le_of_le_one_right (hηn_01 x).1 (kmPsi_le_one _)).trans (hηn_01 x).2
  obtain ⟨gu', hgu', hweak_eq⟩ :=
    IsWeakQuasilinearSol.integral_eq_of_w1p0_bounded hAc hAp hsol' hVc hVO zero_le_one w₀ hw_bdd
  have hgu_eq : gu' =ᵐ[volume.restrict (Metric.ball x₀ r)] gu :=
    ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVO) (hgu'.ae_eq hgu)
  have hf_int : IntegrableOn f (Metric.ball x₀ r) volume :=
    (hf_loc.integrableOn_compact_subset hVO hVc).mono_set subset_closure
  have hrhs_le : ∫ x in Metric.ball x₀ r, f x * TauCeti.W1p.value w_test x ∂volume ≤
      ∫ x in Metric.ball x₀ r, f x ∂volume := by
    refine integral_mono_ae ((hf_int.bdd_mul
      ((Lp.aestronglyMeasurable _).congr hw_val_ae) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hηn_01 x).1 (kmPsi_nonneg hδ _))]
        exact (mul_le_of_le_one_right (hηn_01 x).1 (kmPsi_le_one _)).trans (hηn_01 x).2)).congr
      (hw_val_ae.mono fun x hwx ↦ by dsimp only; rw [← hwx, mul_comm]))
      hf_int ?_
    filter_upwards [hf_nn, hw_val_ae] with x hfx hwx
    rw [hwx]
    exact mul_le_of_le_one_right hfx
      ((mul_le_of_le_one_right (hηn_01 x).1 (kmPsi_le_one _)).trans (hηn_01 x).2)
  have hinner_w : IntegrableOn
      (fun x ↦ ⟪A x (u x) (gu x), TauCeti.W1p.gradient w_test x⟫_ℝ) (Metric.ball x₀ r) volume :=
    hAp.integrable_inner_comp hAc
      (hgu.memLp_ball hcbΩ).1.aestronglyMeasurable (hgu.memLp_ball hcbΩ).2
      (TauCeti.W1p.gradient w_test).2
  have hinner_int : IntegrableOn
      (fun x ↦ ⟪A x (u x) (gu x),
        (ηn x * kmPsiDeriv l d δ (u x)) • gu x + kmPsi l d δ (u x) • gradient ηn x⟫_ℝ)
      (Metric.ball x₀ r) volume :=
    hinner_w.congr_fun_ae (hw_grad_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hcongr_lhs : ∫ x in Metric.ball x₀ r,
      ⟪A x (u x) (gu' x), TauCeti.W1p.gradient w_test x⟫_ℝ ∂volume =
    ∫ x in Metric.ball x₀ r,
      ⟪A x (u x) (gu x),
        (ηn x * kmPsiDeriv l d δ (u x)) • gu x + kmPsi l d δ (u x) • gradient ηn x⟫_ℝ ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [hgu_eq, hw_grad_ae] with x hgx hgwx
    rw [hgx, hgwx]
  have hweak_ball : ∫ x in Metric.ball x₀ r,
      ⟪A x (u x) (gu' x), TauCeti.W1p.gradient w_test x⟫_ℝ ∂volume =
    ∫ x in Metric.ball x₀ r, f x * TauCeti.W1p.value w_test x ∂volume := hweak_eq
  refine ⟨hinner_int, ?_⟩
  linarith [hcongr_lhs, hweak_ball, hrhs_le]

private lemma km_quasilinear_caccioppoli [NeZero N] {p C₁ C₂ c_η : ℝ}
    (hp1 : 1 < p) (hpN : p < (N : ℝ)) (hC1 : 0 < C₁) (hC2 : 0 < C₂) (hc_η : 0 < c_η)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    {f u : EuclideanSpace ℝ (Fin N) → ℝ} {gu : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hsol : IsWeakQuasilinearSol p Ω A f u) (hgu : HasWeakGradLoc p Ω u gu)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r l d : ℝ}
    (hr : 0 < r) (hl : 0 ≤ l) (hd : 0 < d)
    (hcbΩ : Metric.closedBall x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hf_nn : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ r), 0 ≤ f x)
    (hu_nn : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ r), 0 ≤ u x)
    {η : EuclideanSpace ℝ (Fin N) → ℝ}
    (hη_sm : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hηB : tsupport η ⊆ Metric.ball x₀ r)
    (hη_grad_r : ∀ x, ‖gradient η x‖ ≤ 2 * c_η / r) :
    IntegrableOn (fun x ↦ η x ^ Nat.ceil p * kmPsiDeriv l d (kmDelta N p) (u x) * ‖gu x‖ ^ p)
      (Metric.ball x₀ r) volume ∧
    IntegrableOn (fun x ↦ max ((u x - l) / d) 0 ^ kmExpS N p) (Metric.ball x₀ r) volume ∧
    ∫ x in Metric.ball x₀ r,
        η x ^ Nat.ceil p * kmPsiDeriv l d (kmDelta N p) (u x) * ‖gu x‖ ^ p ∂volume ≤
      (2 / C₁) * ∫ x in Metric.ball x₀ r, f x ∂volume +
      (2 / C₁) * kmStepCy N p C₁ C₂ * (2 * c_η) ^ p * (d ^ (p - 1) / r ^ p) *
        ∫ x in Metric.ball x₀ r, max ((u x - l) / d) 0 ^ kmExpS N p ∂volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set δ : ℝ := kmDelta N p
  set s : ℝ := kmExpS N p
  have hδ : 0 < δ := kmDelta_pos hp1 hpN.le
  set n : ℕ := Nat.ceil p
  set C_y : ℝ := kmStepCy N p C₁ C₂
  have hCy : 0 < C_y := kmStepCy_pos hp1 hpN.le hC1 hC2
  have hη_cd : ContDiff ℝ 1 η := hη_sm.of_le (by simp)
  have hηn_cd : ContDiff ℝ 1 (fun x ↦ η x ^ n) := hη_sm.pow n |>.of_le (by simp)
  have hηn_01 : ∀ x, 0 ≤ η x ^ n ∧ η x ^ n ≤ 1 := fun x ↦
    ⟨pow_nonneg (hη01 x).1 n, pow_le_one₀ (hη01 x).1 (hη01 x).2⟩
  obtain ⟨hinner_int, hweak_le⟩ :=
    km_caccioppoli_weak_eq (l := l) hp1 hpN hAc hAp hsol hgu hd hcbΩ hf_nn hη_sm hηc hη01 hηB
  let term1 : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    η x ^ n * kmPsiDeriv l d δ (u x) * ‖gu x‖ ^ p
  let term2 : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    C_y * d ^ (p - 1) * max ((u x - l) / d) 0 ^ s * ‖gradient η x‖ ^ p
  have hgu_lp : MemLp gu (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ r)) :=
    (hgu.memLp_ball hcbΩ).2
  have hgu_int : IntegrableOn (fun x ↦ ‖gu x‖ ^ p) (Metric.ball x₀ r) volume := by
    change Integrable _ (volume.restrict (Metric.ball x₀ r))
    simpa [ENNReal.toReal_ofReal hp0.le] using
      hgu_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hu_lp : MemLp u (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ r)) :=
    (hgu.memLp_ball hcbΩ).1
  have hu_m : AEStronglyMeasurable u (volume.restrict (Metric.ball x₀ r)) :=
    hu_lp.aestronglyMeasurable
  have ht1_int : IntegrableOn term1 (Metric.ball x₀ r) volume := by
    have hψ'_cont : Continuous (kmPsiDeriv l d δ) := by
      have heq : kmPsiDeriv l d δ = deriv (kmPsi l d δ) := funext fun t ↦ (deriv_kmPsi hd t).symm
      rw [heq]; exact (contDiff_kmPsi hd).continuous_deriv le_rfl
    have hmeas : AEStronglyMeasurable term1 (volume.restrict (Metric.ball x₀ r)) :=
      (((hηn_cd.continuous.aestronglyMeasurable.restrict).mul
        (hψ'_cont.comp_aestronglyMeasurable hu_m))).mul hgu_int.aestronglyMeasurable
    refine (hgu_int.const_mul (δ / d)).mono' hmeas (Eventually.of_forall fun x ↦ ?_)
    dsimp only [term1]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (mul_nonneg (hηn_01 x).1 (kmPsiDeriv_nonneg hd hδ _)) (Real.rpow_nonneg (norm_nonneg _) p))]
    have hderiv_le : kmPsiDeriv l d δ (u x) ≤ δ / d := by
      have h1 := abs_deriv_kmPsi_le (l := l) hd hδ (u x)
      rw [deriv_kmPsi hd, abs_of_nonneg (kmPsiDeriv_nonneg hd hδ _)] at h1
      exact h1
    calc η x ^ n * kmPsiDeriv l d δ (u x) * ‖gu x‖ ^ p
        ≤ 1 * (δ / d) * ‖gu x‖ ^ p :=
          mul_le_mul_of_nonneg_right (mul_le_mul (hηn_01 x).2 hderiv_le
            (kmPsiDeriv_nonneg hd hδ _) zero_le_one) (Real.rpow_nonneg (norm_nonneg _) p)
      _ = (δ / d) * ‖gu x‖ ^ p := by ring
  obtain ⟨hmax_s_int, ht2_int⟩ :=
    km_caccioppoli_term2_integrable hp1 hpN hC1 hC2 hl hd hu_lp hu_nn hη_cd hη_grad_r
  have hae_young : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ r),
      (C₁ / 2) * term1 x - term2 x ≤
        ⟪A x (u x) (gu x),
          (η x ^ n * kmPsiDeriv l d δ (u x)) • gu x +
            kmPsi l d δ (u x) • gradient (fun y ↦ η y ^ n) x⟫_ℝ := by
    filter_upwards [ae_restrict_of_ae hAp.2.2.2] with x hxA
    rw [← deriv_kmPsi hd (u x)]
    exact km_caccioppoli_young_pointwise hp1 hpN hC1 hC2 hη_cd hη01 hd (u x) (gu x) x hxA
  have hint_sub : ∫ x in Metric.ball x₀ r,
      ((C₁ / 2) * term1 x - C_y * d ^ (p - 1) * max ((u x - l) / d) 0 ^ s * ‖gradient η x‖ ^ p)
      ∂volume ≤ ∫ x in Metric.ball x₀ r, f x ∂volume :=
    (integral_mono_ae ((ht1_int.const_mul (C₁ / 2)).sub ht2_int) hinner_int hae_young).trans
      hweak_le
  have hcacc_real := km_caccioppoli_integral_bound hC1 hCy hc_η hr hd ht1_int hmax_s_int ht2_int
    (fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _) hint_sub
    (fun x ↦ Real.rpow_le_rpow (norm_nonneg _) (hη_grad_r x) hp0.le)
  exact ⟨ht1_int, hmax_s_int, hcacc_real⟩

private lemma km_quasilinear_lhs_bound [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p < (N : ℝ))
    {u v_w η : EuclideanSpace ℝ (Fin N) → ℝ} {n : ℕ} {x₀ : EuclideanSpace ℝ (Fin N)}
    {r l d : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hWv : v_w =ᵐ[volume.restrict (Metric.ball x₀ r)] u)
    (hη_one : ∀ x ∈ Metric.closedBall x₀ (r / 2), η x = 1) :
    (⨍⁻ x in Metric.ball x₀ (r / 2),
        ENNReal.ofReal (max ((u x - (l + d)) / d) 0) ^ kmExpQ N p ∂volume) ^
      (1 / sobolevGain N p) ≤
      ENNReal.ofReal ((((1 - (2 : ℝ) ^ (-kmGamma N p / 2))⁻¹) ^ p) * (2 : ℝ) ^ (N : ℝ)) *
        (⨍⁻ x in Metric.ball x₀ r,
          ‖(η x ^ n) * kmG l d (kmGamma N p) (v_w x)‖ₑ ^ (sobolevGain N p * p) ∂volume) ^
          (1 / sobolevGain N p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set γ : ℝ := kmGamma N p
  set κ : ℝ := sobolevGain N p
  set q_exp : ℝ := kmExpQ N p
  have hγ0 : 0 < γ := kmGamma_pos hp1 hpN.le
  have hκ1 : 1 < κ := one_lt_sobolevGain hp1 hpN.le
  have hκ0 : 0 < κ := zero_lt_one.trans hκ1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h1m_pos : 0 < 1 - (2 : ℝ) ^ (-γ / 2) := by
    have : (2 : ℝ) ^ (-γ / 2) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    linarith
  have hq_eq : q_exp = κ * γ * p := by
    dsimp only [q_exp]
    change sobolevGain N p * (p - 1 - kmDelta N p) = κ * γ * p
    rw [← kmGamma_mul_eq N hp1]; dsimp only [κ, γ]; ring
  have hpt_half : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ (r / 2)),
      ENNReal.ofReal (max ((u x - (l + d)) / d) 0) ^ q_exp ≤
        ENNReal.ofReal (((1 - (2 : ℝ) ^ (-γ / 2))⁻¹) ^ (κ * p)) *
          ‖(η x ^ n) * kmG l d γ (v_w x)‖ₑ ^ (κ * p) := by
    have hWv_half := ae_restrict_of_ae_restrict_of_subset
      (Metric.ball_subset_ball (by linarith : r / 2 ≤ r)) hWv
    filter_upwards [ae_restrict_mem measurableSet_ball, hWv_half] with x hxB hvx
    have hη1 : η x ^ n = 1 := by
      rw [hη_one x (Metric.ball_subset_closedBall hxB), one_pow]
    rw [hvx, hη1, one_mul, Real.eNorm_eq_ofReal (kmG_nonneg hγ0 _)]
    change ENNReal.ofReal (max ((u x - (l + d)) / d) 0) ^ kmExpQ N p ≤
      ENNReal.ofReal (((1 - (2 : ℝ) ^ (-γ / 2))⁻¹) ^ (κ * p)) *
        ENNReal.ofReal (kmG l d γ (u x)) ^ (κ * p)
    rw [ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) (kmExpQ_pos hp1 hpN.le).le,
      ENNReal.ofReal_rpow_of_nonneg (kmG_nonneg hγ0 _) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmax_le := max_sub_add_rpow_le_kmG (l := l) hd hγ0 (u x)
    have hmax_eq : max ((u x - (l + d)) / d) 0 = max (u x - (l + d)) 0 / d := by
      by_cases h : u x ≤ l + d
      · have h1 : (u x - (l + d)) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
        rw [max_eq_right h1, max_eq_right (by linarith), zero_div]
      · push Not at h
        have h1 : 0 ≤ (u x - (l + d)) / d := div_nonneg (by linarith) hd.le
        rw [max_eq_left h1, max_eq_left (by linarith)]
    rw [hmax_eq]
    have hp_le := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg (le_max_right _ _) hd.le) _)
      hmax_le (show 0 ≤ κ * p by positivity)
    rw [← Real.rpow_mul (div_nonneg (le_max_right _ _) hd.le),
      Real.mul_rpow (by positivity) (kmG_nonneg hγ0 _)] at hp_le
    have hexp_eq : γ * (κ * p) = kmExpQ N p := by change γ * (κ * p) = q_exp; rw [hq_eq]; ring
    rwa [hexp_eq] at hp_le
  have havg_half : ⨍⁻ x in Metric.ball x₀ (r / 2),
        ENNReal.ofReal (max ((u x - (l + d)) / d) 0) ^ q_exp ∂volume ≤
      ENNReal.ofReal (((1 - (2 : ℝ) ^ (-γ / 2))⁻¹) ^ (κ * p) * (2 : ℝ) ^ N) *
        ⨍⁻ x in Metric.ball x₀ r,
          ‖(η x ^ n) * kmG l d γ (v_w x)‖ₑ ^ (κ * p) ∂volume := by
    have h1 : ⨍⁻ x in Metric.ball x₀ (r / 2),
          ENNReal.ofReal (max ((u x - (l + d)) / d) 0) ^ q_exp ∂volume ≤
        ENNReal.ofReal (((1 - (2 : ℝ) ^ (-γ / 2))⁻¹) ^ (κ * p)) *
          ⨍⁻ x in Metric.ball x₀ (r / 2),
            ‖(η x ^ n) * kmG l d γ (v_w x)‖ₑ ^ (κ * p) ∂volume := by
      rw [setLAverage_eq, setLAverage_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
        mul_left_comm]
      refine mul_le_mul' le_rfl ?_
      calc ∫⁻ x in Metric.ball x₀ (r / 2),
              ENNReal.ofReal (max ((u x - (l + d)) / d) 0) ^ q_exp ∂volume
          ≤ ∫⁻ x in Metric.ball x₀ (r / 2),
              ENNReal.ofReal (((1 - (2 : ℝ) ^ (-γ / 2))⁻¹) ^ (κ * p)) *
                ‖(η x ^ n) * kmG l d γ (v_w x)‖ₑ ^ (κ * p) ∂volume :=
            lintegral_mono_ae hpt_half
        _ = ENNReal.ofReal (((1 - (2 : ℝ) ^ (-γ / 2))⁻¹) ^ (κ * p)) *
              ∫⁻ x in Metric.ball x₀ (r / 2),
                ‖(η x ^ n) * kmG l d γ (v_w x)‖ₑ ^ (κ * p) ∂volume :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have hmono := setLAverage_ball_mono_radius (x₀ := x₀)
      (show 0 < r / 2 by positivity) (by linarith : r / 2 ≤ r)
      (fun x ↦ ‖(η x ^ n) * kmG l d γ (v_w x)‖ₑ ^ (κ * p))
    have hdiv_r : r / (r / 2) = 2 := by field_simp [hr.ne']
    rw [hdiv_r] at hmono
    calc ⨍⁻ x in Metric.ball x₀ (r / 2),
            ENNReal.ofReal (max ((u x - (l + d)) / d) 0) ^ q_exp ∂volume
        ≤ ENNReal.ofReal (((1 - (2 : ℝ) ^ (-γ / 2))⁻¹) ^ (κ * p)) *
            ⨍⁻ x in Metric.ball x₀ (r / 2),
              ‖(η x ^ n) * kmG l d γ (v_w x)‖ₑ ^ (κ * p) ∂volume := h1
      _ ≤ ENNReal.ofReal (((1 - (2 : ℝ) ^ (-γ / 2))⁻¹) ^ (κ * p)) *
            (ENNReal.ofReal ((2 : ℝ) ^ N) *
              ⨍⁻ x in Metric.ball x₀ r,
                ‖(η x ^ n) * kmG l d γ (v_w x)‖ₑ ^ (κ * p) ∂volume) :=
          mul_le_mul' le_rfl hmono
      _ = ENNReal.ofReal (((1 - (2 : ℝ) ^ (-γ / 2))⁻¹) ^ (κ * p) * (2 : ℝ) ^ N) *
            ⨍⁻ x in Metric.ball x₀ r,
              ‖(η x ^ n) * kmG l d γ (v_w x)‖ₑ ^ (κ * p) ∂volume := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hbase_pos : 0 < ((1 - (2 : ℝ) ^ (-γ / 2))⁻¹) ^ (κ * p) :=
    Real.rpow_pos_of_pos (inv_pos.mpr h1m_pos) _
  have hrp := ENNReal.rpow_le_rpow havg_half (one_div_nonneg.mpr hκ0.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hκ0.le),
    ENNReal.ofReal_rpow_of_pos (mul_pos hbase_pos (pow_pos zero_lt_two N))] at hrp
  refine hrp.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  have hk1 : κ * (1 / κ) = 1 := mul_one_div_cancel hκ0.ne'
  rw [Real.mul_rpow hbase_pos.le (pow_nonneg zero_le_two N),
    ← Real.rpow_mul (inv_nonneg.mpr h1m_pos.le), ← Real.rpow_natCast (2 : ℝ) N,
    ← Real.rpow_mul zero_le_two, mul_right_comm κ p (1 / κ), hk1, one_mul]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    (Real.rpow_nonneg (inv_nonneg.mpr h1m_pos.le) p)
  exact mul_le_of_le_one_right hN_pos.le ((div_le_one hκ0).mpr hκ1.le)

private lemma km_quasilinear_rhs_bound [NeZero N] {p C₁ C₂ c_η C_S : ℝ}
    (hp1 : 1 < p) (hpN : p < (N : ℝ)) (hC1 : 0 < C₁)
    (hc_η : 0 < c_η) (hC_S : 0 < C_S)
    {f u : EuclideanSpace ℝ (Fin N) → ℝ} {gu : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x₀ : EuclideanSpace ℝ (Fin N)} {r l d : ℝ}
    (hr : 0 < r) (hd : 0 < d)
    (hf_nn : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ r), 0 ≤ f x)
    {v_w : EuclideanSpace ℝ (Fin N) → ℝ} {g_w : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hWv' : v_w =ᵐ[volume.restrict (Metric.ball x₀ r)] u)
    (hWg' : g_w =ᵐ[volume.restrict (Metric.ball x₀ r)] gu)
    {η : EuclideanSpace ℝ (Fin N) → ℝ}
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hηn_grad_le : ∀ x,
      ‖gradient (fun y ↦ η y ^ Nat.ceil p) x‖ ≤
        (Nat.ceil p : ℝ) * (2 * c_η / r))
    (ht1_int : IntegrableOn
      (fun x ↦ η x ^ Nat.ceil p * kmPsiDeriv l d (kmDelta N p) (u x) * ‖gu x‖ ^ p)
      (Metric.ball x₀ r) volume)
    (hmax_s_int :
      IntegrableOn (fun x ↦ max ((u x - l) / d) 0 ^ kmExpS N p) (Metric.ball x₀ r) volume)
    (hcacc_real :
      ∫ x in Metric.ball x₀ r,
          η x ^ Nat.ceil p * kmPsiDeriv l d (kmDelta N p) (u x) * ‖gu x‖ ^ p ∂volume ≤
        (2 / C₁) * ∫ x in Metric.ball x₀ r, f x ∂volume +
        (2 / C₁) * kmStepCy N p C₁ C₂ * (2 * c_η) ^ p * (d ^ (p - 1) / r ^ p) *
          ∫ x in Metric.ball x₀ r, max ((u x - l) / d) 0 ^ kmExpS N p ∂volume) :
    let δ : ℝ := kmDelta N p
    let s : ℝ := kmExpS N p
    let γ : ℝ := kmGamma N p
    let n : ℕ := Nat.ceil p
    let volU : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal
    let Cg : ℝ := max ((γ / 2) ^ p) (2 ^ (γ * p / 2))
    let C_m1 : ℝ := (2 ^ p * C_S ^ p) * (γ ^ p / δ) * ((2 / C₁) / volU)
    let C_s1 : ℝ := (2 ^ p * C_S ^ p) *
      ((γ ^ p / δ) * ((2 / C₁) * kmStepCy N p C₁ C₂ * (2 * c_η) ^ p) +
        Cg * ((n : ℝ) * (2 * c_η)) ^ p)
    ENNReal.ofReal (C_S ^ p * r ^ p) *
      (⨍⁻ x in Metric.ball x₀ r,
        ‖((η x ^ n) * deriv (kmG l d γ) (v_w x)) • g_w x +
          kmG l d γ (v_w x) • gradient (fun y ↦ η y ^ n) x‖ₑ ^ p ∂volume) ≤
    ENNReal.ofReal (max C_m1 C_s1) *
      (ENNReal.ofReal ((∫ x in Metric.ball x₀ r, f x ∂volume) *
        r ^ (p - (N : ℝ)) / d ^ (p - 1)) +
        ⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (max ((u x - l) / d) 0 ^ s) ∂volume) := by
  intro δ s γ n volU Cg C_m1 C_s1
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hδ : 0 < δ := kmDelta_pos hp1 hpN.le
  have hs : 0 < s := kmExpS_pos hp1 hpN.le
  have hγ0 : 0 < γ := kmGamma_pos hp1 hpN.le
  have hn0 : n ≠ 0 := by have := two_le_ceil_of_one_lt hp1; omega
  have hvolU : 0 < volU :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set C_y : ℝ := kmStepCy N p C₁ C₂
  have hCg : 0 < Cg := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set ηn : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ η x ^ n
  have hηn_01 : ∀ x, 0 ≤ ηn x ∧ ηn x ≤ 1 := fun x ↦
    ⟨pow_nonneg (hη01 x).1 n, pow_le_one₀ (hη01 x).1 (hη01 x).2⟩
  set term1 : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    ηn x * kmPsiDeriv l d δ (u x) * ‖gu x‖ ^ p
  have hpt_g : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ r),
      ‖(ηn x * deriv (kmG l d γ) (v_w x)) • g_w x +
        kmG l d γ (v_w x) • gradient ηn x‖ₑ ^ p ≤
      ENNReal.ofReal (2 ^ p *
        ((γ ^ p / (δ * d ^ (p - 1))) * term1 x +
          (Cg * ((n : ℝ) * (2 * c_η)) ^ p / r ^ p) * max ((u x - l) / d) 0 ^ s)) := by
    filter_upwards [hWv', hWg'] with x hvx hgx
    have hη_nn : 0 ≤ η x := (hη01 x).1
    have hηn_nn : 0 ≤ ηn x := (hηn_01 x).1
    have hmax_nn : 0 ≤ max ((u x - l) / d) 0 := le_max_right _ _
    have hG_nn : 0 ≤ kmG l d γ (u x) := kmG_nonneg hγ0 _
    have hG'_nn : 0 ≤ kmGDeriv l d γ (u x) := kmGDeriv_nonneg hd hγ0 _
    have htri : ‖(ηn x * deriv (kmG l d γ) (u x)) • gu x +
        kmG l d γ (u x) • gradient ηn x‖ ≤
        ηn x * |kmGDeriv l d γ (u x)| * ‖gu x‖ +
          kmG l d γ (u x) * ((n : ℝ) * (2 * c_η / r)) := by
      calc _ ≤ ‖(ηn x * deriv (kmG l d γ) (u x)) • gu x‖ +
              ‖kmG l d γ (u x) • gradient ηn x‖ := norm_add_le _ _
        _ = ηn x * |kmGDeriv l d γ (u x)| * ‖gu x‖ +
              kmG l d γ (u x) * ‖gradient ηn x‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_mul, abs_of_nonneg hηn_nn, deriv_kmG hd, abs_of_nonneg hG_nn]
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (hηn_grad_le x) hG_nn)
    have hterm_a : (ηn x * |kmGDeriv l d γ (u x)| * ‖gu x‖) ^ p ≤
        (γ ^ p / (δ * d ^ (p - 1))) * term1 x := by
      have hηnp : ηn x ^ p ≤ ηn x := by
        dsimp only [ηn]
        rcases eq_or_lt_of_le hη_nn with h0 | hpos
        · rw [← h0, zero_pow hn0, Real.zero_rpow hp0.ne']
        · rw [← Real.rpow_natCast (η x) n, ← Real.rpow_mul hη_nn]
          exact Real.rpow_le_rpow_of_exponent_ge hpos (hη01 x).2
            (by nlinarith [Nat.le_ceil p])
      have hG'_bd := kmGDeriv_rpow_le_kmPsiDeriv (N := N) (l := l) (d := d) hp1 hpN.le hd (u x)
      rw [Real.mul_rpow (by positivity) (norm_nonneg _),
        Real.mul_rpow hηn_nn (abs_nonneg _)]
      dsimp only [term1]
      calc ηn x ^ p * |kmGDeriv l d γ (u x)| ^ p * ‖gu x‖ ^ p
          ≤ ηn x * ((γ ^ p / (δ * d ^ (p - 1))) * kmPsiDeriv l d δ (u x)) * ‖gu x‖ ^ p :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hηnp hG'_bd (Real.rpow_nonneg (abs_nonneg _) _) hηn_nn)
              (Real.rpow_nonneg (norm_nonneg _) _)
        _ = (γ ^ p / (δ * d ^ (p - 1))) * (ηn x * kmPsiDeriv l d δ (u x) * ‖gu x‖ ^ p) := by ring
    have hterm_b : (kmG l d γ (u x) * ((n : ℝ) * (2 * c_η / r))) ^ p ≤
        (Cg * ((n : ℝ) * (2 * c_η)) ^ p / r ^ p) * max ((u x - l) / d) 0 ^ s := by
      rw [Real.mul_rpow hG_nn (by positivity)]
      have hG_bd : kmG l d γ (u x) ^ p ≤ Cg * max ((u x - l) / d) 0 ^ s :=
        kmG_rpow_le_max_rpow hp1 hpN.le hd (u x)
      have hgr_pow : ((n : ℝ) * (2 * c_η / r)) ^ p = ((n : ℝ) * (2 * c_η)) ^ p / r ^ p := by
        rw [show (n : ℝ) * (2 * c_η / r) = ((n : ℝ) * (2 * c_η)) / r by ring,
          Real.div_rpow (by positivity) hr.le]
      rw [hgr_pow]
      calc kmG l d γ (u x) ^ p * (((n : ℝ) * (2 * c_η)) ^ p / r ^ p)
          ≤ (Cg * max ((u x - l) / d) 0 ^ s) * (((n : ℝ) * (2 * c_η)) ^ p / r ^ p) :=
            mul_le_mul_of_nonneg_right hG_bd (by positivity)
        _ = (Cg * ((n : ℝ) * (2 * c_η)) ^ p / r ^ p) * max ((u x - l) / d) 0 ^ s := by ring
    have hsum_bd : ‖(ηn x * deriv (kmG l d γ) (v_w x)) • g_w x +
        kmG l d γ (v_w x) • gradient ηn x‖ ^ p ≤
        2 ^ p * ((γ ^ p / (δ * d ^ (p - 1))) * term1 x +
          (Cg * ((n : ℝ) * (2 * c_η)) ^ p / r ^ p) * max ((u x - l) / d) 0 ^ s) := by
      have h1 : ‖(ηn x * deriv (kmG l d γ) (v_w x)) • g_w x +
          kmG l d γ (v_w x) • gradient ηn x‖ ^ p ≤
          (ηn x * |kmGDeriv l d γ (u x)| * ‖gu x‖ +
            kmG l d γ (u x) * ((n : ℝ) * (2 * c_η / r))) ^ p := by
        rw [hvx, hgx]; exact Real.rpow_le_rpow (norm_nonneg _) htri hp0.le
      have h2 : (ηn x * |kmGDeriv l d γ (u x)| * ‖gu x‖ +
            kmG l d γ (u x) * ((n : ℝ) * (2 * c_η / r))) ^ p ≤
          2 ^ p * ((ηn x * |kmGDeriv l d γ (u x)| * ‖gu x‖) ^ p +
            (kmG l d γ (u x) * ((n : ℝ) * (2 * c_η / r))) ^ p) := by
        set a := ηn x * |kmGDeriv l d γ (u x)| * ‖gu x‖
        set b := kmG l d γ (u x) * ((n : ℝ) * (2 * c_η / r))
        have ha : 0 ≤ a := by positivity
        have hb : 0 ≤ b := by positivity
        calc (a + b) ^ p ≤ (2 * max a b) ^ p :=
              Real.rpow_le_rpow (add_nonneg ha hb)
                (by linarith [le_max_left a b, le_max_right a b]) hp0.le
          _ = 2 ^ p * max a b ^ p := Real.mul_rpow zero_le_two (le_max_of_le_left ha)
          _ ≤ 2 ^ p * (a ^ p + b ^ p) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rcases le_total a b with hab | hba
              · rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha p]
              · rw [max_eq_left hba]; linarith [Real.rpow_nonneg hb p]
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (add_le_add hterm_a hterm_b)
        (by positivity)))
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    exact ENNReal.ofReal_le_ofReal hsum_bd
  have hvol_eq : volume (Metric.ball x₀ r) = ENNReal.ofReal (volU * r ^ N) := by
    rw [volume_ball_eq_ofReal_pow x₀ hr, ENNReal.ofReal_mul hvolU.le]
    dsimp only [volU]; rw [ENNReal.ofReal_toReal measure_ball_lt_top.ne, mul_comm]
  have hcoeff1_nn : 0 ≤ γ ^ p / (δ * d ^ (p - 1)) := by positivity
  have hsum_nn : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ r),
      0 ≤ 2 ^ p * ((γ ^ p / (δ * d ^ (p - 1))) * term1 x +
        (Cg * ((n : ℝ) * (2 * c_η)) ^ p / r ^ p) * max ((u x - l) / d) 0 ^ s) := by
    filter_upwards with x
    have ht1_nn : 0 ≤ term1 x :=
      mul_nonneg (mul_nonneg (hηn_01 x).1 (kmPsiDeriv_nonneg hd hδ _))
        (Real.rpow_nonneg (norm_nonneg _) _)
    have hm_nn : 0 ≤ max ((u x - l) / d) 0 ^ s := Real.rpow_nonneg (le_max_right _ _) _
    positivity
  have ht1_int' : IntegrableOn term1 (Metric.ball x₀ r) volume := ht1_int
  have hmax_s_int' : IntegrableOn (fun x ↦ max ((u x - l) / d) 0 ^ s) (Metric.ball x₀ r) volume :=
    hmax_s_int
  have hint_sum : IntegrableOn
      (fun x ↦ (γ ^ p / (δ * d ^ (p - 1))) * term1 x +
        (Cg * ((n : ℝ) * (2 * c_η)) ^ p / r ^ p) * max ((u x - l) / d) 0 ^ s)
      (Metric.ball x₀ r) volume :=
    (ht1_int'.const_mul _).add (hmax_s_int'.const_mul _)
  have hint_le : ∫⁻ x in Metric.ball x₀ r,
      ‖(ηn x * deriv (kmG l d γ) (v_w x)) • g_w x +
        kmG l d γ (v_w x) • gradient ηn x‖ₑ ^ p ∂volume ≤
      ENNReal.ofReal (2 ^ p * ((γ ^ p / (δ * d ^ (p - 1))) *
        ∫ x in Metric.ball x₀ r, term1 x ∂volume +
        (Cg * ((n : ℝ) * (2 * c_η)) ^ p / r ^ p) *
          ∫ x in Metric.ball x₀ r, max ((u x - l) / d) 0 ^ s ∂volume)) := by
    have hlin : ∫ x in Metric.ball x₀ r,
        2 ^ p * ((γ ^ p / (δ * d ^ (p - 1))) * term1 x +
          (Cg * ((n : ℝ) * (2 * c_η)) ^ p / r ^ p) * max ((u x - l) / d) 0 ^ s) ∂volume =
        2 ^ p * ((γ ^ p / (δ * d ^ (p - 1))) *
          ∫ x in Metric.ball x₀ r, term1 x ∂volume +
          (Cg * ((n : ℝ) * (2 * c_η)) ^ p / r ^ p) *
            ∫ x in Metric.ball x₀ r, max ((u x - l) / d) 0 ^ s ∂volume) := by
      rw [integral_const_mul, integral_add (ht1_int'.const_mul _) (hmax_s_int'.const_mul _),
        integral_const_mul, integral_const_mul]
    rw [← hlin, ofReal_integral_eq_lintegral_ofReal (hint_sum.const_mul _) hsum_nn]
    exact lintegral_mono_ae hpt_g
  have hreal_comb : C_S ^ p * r ^ p * (2 ^ p * ((γ ^ p / (δ * d ^ (p - 1))) *
        ∫ x in Metric.ball x₀ r, term1 x ∂volume +
        (Cg * ((n : ℝ) * (2 * c_η)) ^ p / r ^ p) *
          ∫ x in Metric.ball x₀ r, max ((u x - l) / d) 0 ^ s ∂volume)) / (volU * r ^ N) ≤
      max C_m1 C_s1 * ((∫ x in Metric.ball x₀ r, f x ∂volume) * r ^ (p - (N : ℝ)) / d ^ (p - 1) +
        (∫ x in Metric.ball x₀ r, max ((u x - l) / d) 0 ^ s ∂volume) / (volU * r ^ N)) := by
    have hf_int_nn : 0 ≤ ∫ x in Metric.ball x₀ r, f x ∂volume := by
      have := integral_nonneg_of_ae hf_nn
      simpa using this
    have hm_int_nn : 0 ≤ ∫ x in Metric.ball x₀ r, max ((u x - l) / d) 0 ^ s ∂volume :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _
    have hsub1 : C_S ^ p * r ^ p * (2 ^ p * ((γ ^ p / (δ * d ^ (p - 1))) *
          ((2 / C₁) * ∫ x in Metric.ball x₀ r, f x ∂volume))) / (volU * r ^ N) =
        C_m1 * ((∫ x in Metric.ball x₀ r, f x ∂volume) * r ^ (p - (N : ℝ)) / d ^ (p - 1)) := by
      have hr_pow : r ^ p / r ^ N = r ^ (p - (N : ℝ)) := by
        rw [← Real.rpow_natCast r N, ← Real.rpow_sub hr]
      dsimp only [C_m1]
      calc C_S ^ p * r ^ p * (2 ^ p * ((γ ^ p / (δ * d ^ (p - 1))) *
              ((2 / C₁) * ∫ x in Metric.ball x₀ r, f x ∂volume))) / (volU * r ^ N)
          = ((2 ^ p * C_S ^ p) * (γ ^ p / δ) * ((2 / C₁) / volU)) *
              ((∫ x in Metric.ball x₀ r, f x ∂volume) * (r ^ p / r ^ N) / d ^ (p - 1)) := by
            ring
        _ = _ := by rw [hr_pow]
    have hsub2 : C_S ^ p * r ^ p * (2 ^ p * ((γ ^ p / (δ * d ^ (p - 1))) *
          ((2 / C₁) * C_y * (2 * c_η) ^ p * (d ^ (p - 1) / r ^ p) *
            ∫ x in Metric.ball x₀ r, max ((u x - l) / d) 0 ^ s ∂volume) +
          (Cg * ((n : ℝ) * (2 * c_η)) ^ p / r ^ p) *
            ∫ x in Metric.ball x₀ r, max ((u x - l) / d) 0 ^ s ∂volume)) / (volU * r ^ N) =
        C_s1 * ((∫ x in Metric.ball x₀ r, max ((u x - l) / d) 0 ^ s ∂volume) / (volU * r ^ N)) := by
      dsimp only [C_s1, C_y]
      field_simp [hr.ne', (Real.rpow_pos_of_pos hd (p - 1)).ne',
        (Real.rpow_pos_of_pos hr p).ne', hvolU.ne', (pow_pos hr N).ne', hδ.ne', hC1.ne']
    have h1 := mul_le_mul_of_nonneg_left hcacc_real hcoeff1_nn
    calc C_S ^ p * r ^ p * (2 ^ p * ((γ ^ p / (δ * d ^ (p - 1))) *
            ∫ x in Metric.ball x₀ r, term1 x ∂volume +
            (Cg * ((n : ℝ) * (2 * c_η)) ^ p / r ^ p) *
              ∫ x in Metric.ball x₀ r, max ((u x - l) / d) 0 ^ s ∂volume)) / (volU * r ^ N)
        ≤ C_S ^ p * r ^ p * (2 ^ p * ((γ ^ p / (δ * d ^ (p - 1))) *
            ((2 / C₁) * ∫ x in Metric.ball x₀ r, f x ∂volume +
              (2 / C₁) * C_y * (2 * c_η) ^ p * (d ^ (p - 1) / r ^ p) *
                ∫ x in Metric.ball x₀ r, max ((u x - l) / d) 0 ^ s ∂volume) +
            (Cg * ((n : ℝ) * (2 * c_η)) ^ p / r ^ p) *
              ∫ x in Metric.ball x₀ r, max ((u x - l) / d) 0 ^ s ∂volume)) / (volU * r ^ N) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) (by positivity))
              (by positivity)) (by positivity)
      _ = C_m1 * ((∫ x in Metric.ball x₀ r, f x ∂volume) * r ^ (p - (N : ℝ)) / d ^ (p - 1)) +
            C_s1 * ((∫ x in Metric.ball x₀ r, max ((u x - l) / d) 0 ^ s ∂volume) /
              (volU * r ^ N)) := by
          rw [← hsub1, ← hsub2]; ring
      _ ≤ max C_m1 C_s1 * ((∫ x in Metric.ball x₀ r, f x ∂volume) * r ^ (p - (N : ℝ)) /
            d ^ (p - 1)) +
            max C_m1 C_s1 * ((∫ x in Metric.ball x₀ r, max ((u x - l) / d) 0 ^ s ∂volume) /
              (volU * r ^ N)) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      _ = _ := by ring
  rw [setLAverage_eq, hvol_eq]
  calc ENNReal.ofReal (C_S ^ p * r ^ p) *
          ((∫⁻ x in Metric.ball x₀ r,
            ‖(ηn x * deriv (kmG l d γ) (v_w x)) • g_w x +
              kmG l d γ (v_w x) • gradient ηn x‖ₑ ^ p ∂volume) /
            ENNReal.ofReal (volU * r ^ N))
      ≤ ENNReal.ofReal (C_S ^ p * r ^ p) *
          (ENNReal.ofReal (2 ^ p * ((γ ^ p / (δ * d ^ (p - 1))) *
            ∫ x in Metric.ball x₀ r, term1 x ∂volume +
            (Cg * ((n : ℝ) * (2 * c_η)) ^ p / r ^ p) *
              ∫ x in Metric.ball x₀ r, max ((u x - l) / d) 0 ^ s ∂volume)) /
            ENNReal.ofReal (volU * r ^ N)) :=
        mul_le_mul' le_rfl (ENNReal.div_le_div_right hint_le _)
    _ = ENNReal.ofReal (C_S ^ p * r ^ p * (2 ^ p * ((γ ^ p / (δ * d ^ (p - 1))) *
            ∫ x in Metric.ball x₀ r, term1 x ∂volume +
            (Cg * ((n : ℝ) * (2 * c_η)) ^ p / r ^ p) *
              ∫ x in Metric.ball x₀ r, max ((u x - l) / d) 0 ^ s ∂volume)) / (volU * r ^ N)) := by
        rw [← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (max C_m1 C_s1 *
          ((∫ x in Metric.ball x₀ r, f x ∂volume) * r ^ (p - (N : ℝ)) / d ^ (p - 1) +
            (∫ x in Metric.ball x₀ r, max ((u x - l) / d) 0 ^ s ∂volume) / (volU * r ^ N))) :=
        ENNReal.ofReal_le_ofReal hreal_comb
    _ = ENNReal.ofReal (max C_m1 C_s1) *
          (ENNReal.ofReal ((∫ x in Metric.ball x₀ r, f x ∂volume) *
            r ^ (p - (N : ℝ)) / d ^ (p - 1)) +
            ⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (max ((u x - l) / d) 0 ^ s) ∂volume) := by
        have hf_int_nn : 0 ≤ ∫ x in Metric.ball x₀ r, f x ∂volume := by
          simpa using integral_nonneg_of_ae hf_nn
        have hm_int_nn : 0 ≤ ∫ x in Metric.ball x₀ r, max ((u x - l) / d) 0 ^ s ∂volume :=
          integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _
        have hCm1_nn : 0 ≤ C_m1 := by dsimp only [C_m1]; positivity
        rw [ENNReal.ofReal_mul (le_max_of_le_left hCm1_nn),
          ENNReal.ofReal_add
            (div_nonneg (mul_nonneg hf_int_nn (Real.rpow_nonneg hr.le _))
              (Real.rpow_nonneg hd.le _))
            (div_nonneg hm_int_nn (mul_nonneg hvolU.le (pow_nonneg hr.le _))),
          setLAverage_eq, hvol_eq,
          ← ofReal_integral_eq_lintegral_ofReal hmax_s_int'
            (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _),
          ENNReal.ofReal_div_of_pos (mul_pos hvolU (pow_pos hr N))]

/-- **Kilpeläinen–Malý Caccioppoli–Sobolev step**: for `N ≥ 1`, `1 < p < N`, and a Carathéodory
`p`-structure operator `A`, there exists `C_KM(N, p, C₁, C₂) > 0` such that every weak solution
`-div A(x, u, ∇u) = f` on `Ω` with `f ≥ 0` and `u ≥ 0` a.e. on `Metric.ball x₀ r`
(`Metric.closedBall x₀ r ⊆ Ω`, `r > 0`) satisfies the single-step dyadic inequality at every
level `l ≥ 0` and step `d > 0`. -/
theorem exists_km_quasilinear_step_const [NeZero N] {p C₁ C₂ : ℝ}
    (hp1 : 1 < p) (hpN : p < (N : ℝ)) (hC1 : 0 < C₁) (hC2 : 0 < C₂) :
    ∃ C_KM : ℝ, 0 < C_KM ∧
      let δ : ℝ := kmDelta N p
      let rem : ℝ := p - 1 - δ
      let s : ℝ := kmExpS N p
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))}
        {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)},
        IsCaratheodoryOp A → IsPStructure p C₁ C₂ A →
        ∀ {f u : EuclideanSpace ℝ (Fin N) → ℝ},
          IsWeakQuasilinearSol p Ω A f u →
          ∀ {x₀ : EuclideanSpace ℝ (Fin N)} {r l d : ℝ},
            0 < r → 0 ≤ l → 0 < d →
            Metric.closedBall x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) →
            (∀ᵐ x ∂volume.restrict (Metric.ball x₀ r), 0 ≤ f x) →
            (∀ᵐ x ∂volume.restrict (Metric.ball x₀ r), 0 ≤ u x) →
            (⨍⁻ x in Metric.ball x₀ (r / 2),
              ENNReal.ofReal (max ((u x - (l + d)) / d) 0) ^ s ∂volume) ^ (rem / s) ≤
              ENNReal.ofReal C_KM *
                (ENNReal.ofReal ((∫ x in Metric.ball x₀ r, f x ∂volume) *
                  r ^ (p - (N : ℝ)) / d ^ (p - 1)) +
                  (⨍⁻ x in Metric.ball x₀ r,
                    ENNReal.ofReal (max ((u x - l) / d) 0 ^ s) ∂volume)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  set δ : ℝ := kmDelta N p
  set rem : ℝ := p - 1 - δ
  set s : ℝ := kmExpS N p
  set γ : ℝ := kmGamma N p
  set κ : ℝ := sobolevGain N p
  have hκ_def : κ = (2 * (N : ℝ)) / (2 * (N : ℝ) - p) := sobolevGain_def N p
  have hδ : 0 < δ := kmDelta_pos hp1 hpN.le
  have hrem : 0 < rem := sub_one_sub_kmDelta_pos hp1 hpN.le
  have hs : 0 < s := kmExpS_pos hp1 hpN.le
  have hγ0 : 0 < γ := kmGamma_pos hp1 hpN.le
  have hγ1 : γ < 1 := kmGamma_lt_one hp1 hpN.le
  have hκ1 : 1 < κ := one_lt_sobolevGain hp1 hpN.le
  have hκ0 : 0 < κ := zero_lt_one.trans hκ1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hNp : 0 < (N : ℝ) - p := sub_pos.mpr hpN
  have hκ_le_S : κ ≤ (N : ℝ) / ((N : ℝ) - p) := by
    rw [hκ_def, div_le_div_iff₀ (by linarith) hNp]
    nlinarith
  obtain ⟨c_η, hc_η, hcut⟩ := exists_smooth_radial_cutoff N
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1.le⟩
  obtain ⟨C_S, hC_S, hsob⟩ := qe_exists_sobolev_ball_smul_comp (N := N) hp1 hpN
  set n : ℕ := Nat.ceil p
  have hn0 : n ≠ 0 := by have := two_le_ceil_of_one_lt hp1; omega
  set volU : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal
  have hvolU : 0 < volU :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set C_y : ℝ := kmStepCy N p C₁ C₂
  set Cg : ℝ := max ((γ / 2) ^ p) (2 ^ (γ * p / 2))
  set C_m1 : ℝ := (2 ^ p * C_S ^ p) * (γ ^ p / δ) * ((2 / C₁) / volU)
  set C_s1 : ℝ := (2 ^ p * C_S ^ p) *
    ((γ ^ p / δ) * ((2 / C₁) * C_y * (2 * c_η) ^ p) + Cg * ((n : ℝ) * (2 * c_η)) ^ p)
  have h1m_pos : 0 < 1 - (2 : ℝ) ^ (-γ / 2) := by
    have : (2 : ℝ) ^ (-γ / 2) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    linarith
  set C_g0 : ℝ := ((1 - (2 : ℝ) ^ (-γ / 2))⁻¹) ^ p
  set C_KM : ℝ := C_g0 * (2 : ℝ) ^ (N : ℝ) * max C_m1 C_s1
  have hCψ : 0 < kmStepCpsi N p := by
    dsimp only [kmStepCpsi]
    exact mul_pos (lt_of_lt_of_le (by positivity) (le_max_left _ _)) (by positivity)
  have hCg : 0 < Cg := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hCKM : 0 < C_KM := by positivity
  refine ⟨C_KM, hCKM, ?_⟩
  dsimp only
  intro Ω A hAc hAp f u hsol x₀ r l d hr hl hd hcbΩ hf_nn hu_nn
  rcases hsol with ⟨gu, hgu, hf_loc, heq⟩
  have hsol' : IsWeakQuasilinearSol p Ω A f u := ⟨gu, hgu, hf_loc, heq⟩
  let V : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  have hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin N)))) :=
    (isCompact_closedBall x₀ r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hVO : closure (V : Set (EuclideanSpace ℝ (Fin N))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
    closure_ball_subset_closedBall.trans hcbΩ
  obtain ⟨W, hWv, hWg⟩ := hgu.exists_w1p hVc hVO
  obtain ⟨η, hη_sm, hηc, hη01, hη_one, hηB, hη_grad⟩ :=
    hcut x₀ (show (0 : ℝ) ≤ r / 2 by positivity) (half_lt_self hr)
  have hη_cd : ContDiff ℝ 1 η := hη_sm.of_le (by simp)
  have hdiff_r : r - r / 2 = r / 2 := by ring
  have hη_grad_r : ∀ x, ‖gradient η x‖ ≤ 2 * c_η / r := fun x ↦ by
    have h1 := hη_grad x
    rw [hdiff_r, div_div_eq_mul_div, mul_comm c_η 2] at h1
    exact h1
  set ηn : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ η x ^ n
  have hηn_B : tsupport ηn ⊆ Metric.ball x₀ r := (tsupport_pow_le hn0).trans hηB
  have hηn_grad_le : ∀ x, ‖gradient ηn x‖ ≤ (n : ℝ) * (2 * c_η / r) :=
    gradient_pow_norm_le hη_cd hη01 hη_grad_r
  let ηn_tf : 𝓓(V, ℝ) :=
    ⟨ηn, hη_sm.pow n, hasCompactSupport_pow_of_ne_zero hηc hn0, hηn_B⟩
  obtain ⟨ht1_int, hmax_s_int, hcacc_real⟩ :=
    km_quasilinear_caccioppoli hp1 hpN hC1 hC2 hc_η hAc hAp hsol' hgu hr hl hd hcbΩ
      hf_nn hu_nn hη_sm hηc hη01 hηB hη_grad_r
  let L_G : ℝ≥0 := ⟨γ / d, by positivity⟩
  have hL_G : ∀ t, ‖deriv (kmG l d γ) t‖₊ ≤ L_G := fun t ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    exact abs_deriv_kmG_le hd hγ0 hγ1 t
  have hsob_G := hsob hr W ηn_tf (contDiff_kmG hd) (L := L_G) hL_G
  have hsob_hold :
      (⨍⁻ x in Metric.ball x₀ r,
        ‖ηn_tf x * kmG l d γ (TauCeti.W1p.value W x)‖ₑ ^ (κ * p) ∂volume) ^ (1 / (κ * p)) ≤
      (⨍⁻ x in Metric.ball x₀ r,
        ‖ηn_tf x * kmG l d γ (TauCeti.W1p.value W x)‖ₑ ^
          ((N : ℝ) / ((N : ℝ) - p) * p) ∂volume) ^ (1 / ((N : ℝ) / ((N : ℝ) - p) * p)) := by
    have hmeas_g : AEMeasurable
        (fun x ↦ ‖ηn_tf x * kmG l d γ (TauCeti.W1p.value W x)‖ₑ)
        (volume.restrict (Metric.ball x₀ r)) :=
      ((ηn_tf.contDiff.continuous.aemeasurable.mul
        ((contDiff_kmG hd).continuous.measurable.comp_aemeasurable
          (Lp.aestronglyMeasurable (TauCeti.W1p.value W)).aemeasurable)).eNorm)
    exact setLAverage_rpow_le_of_le (measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne
      hmeas_g (by positivity) (mul_le_mul_of_nonneg_right hκ_le_S hp0.le)
  have hsob_pow := ENNReal.rpow_le_rpow (hsob_hold.trans hsob_G) hp0.le
  rw [← ENNReal.rpow_mul, one_div_mul_eq_div, div_mul_cancel_right₀ hp0.ne',
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
    ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
    Real.mul_rpow hC_S.le hr.le] at hsob_pow
  have hrhs_ball : ENNReal.ofReal (C_S ^ p * r ^ p) *
      (⨍⁻ x in Metric.ball x₀ r,
        ‖(ηn_tf x * deriv (kmG l d γ) (TauCeti.W1p.value W x)) • TauCeti.W1p.gradient W x +
          kmG l d γ (TauCeti.W1p.value W x) • gradient (ηn_tf : _ → ℝ) x‖ₑ ^ p ∂volume) ≤
      ENNReal.ofReal (max C_m1 C_s1) *
        (ENNReal.ofReal ((∫ x in Metric.ball x₀ r, f x ∂volume) *
          r ^ (p - (N : ℝ)) / d ^ (p - 1)) +
          ⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (max ((u x - l) / d) 0 ^ s) ∂volume) :=
    km_quasilinear_rhs_bound hp1 hpN hC1 hc_η hC_S hr hd hf_nn hWv hWg hη01
      hηn_grad_le ht1_int hmax_s_int hcacc_real
  -- Step 3: Compare the LHS on `B(x₀, r/2)` to `(⨍⁻_{B(x₀, r)} |ηn kmG(u)|^{κp})^{1/κ}`.
  set q_exp : ℝ := kmExpQ N p
  have hs_le_q : s ≤ q_exp := (kmExpS_lt_kmExpQ hp1 hpN.le).le
  have hq_eq : q_exp = κ * γ * p := by
    dsimp only [q_exp]
    change sobolevGain N p * (p - 1 - kmDelta N p) = κ * γ * p
    rw [← kmGamma_mul_eq N hp1]; dsimp only [κ, γ]; ring
  have hrem_div_q : rem / q_exp = 1 / κ := by
    change (p - 1 - kmDelta N p) / q_exp = 1 / κ
    rw [hq_eq, ← kmGamma_mul_eq N hp1]
    dsimp only [γ]
    have hrew : κ * kmGamma N p * p = (kmGamma N p * p) * κ := by ring
    rw [hrew, div_mul_cancel_left₀ (mul_pos (kmGamma_pos hp1 hpN.le) hp0).ne']
    exact inv_eq_one_div κ
  have hlhs_hold : (⨍⁻ x in Metric.ball x₀ (r / 2),
        ENNReal.ofReal (max ((u x - (l + d)) / d) 0) ^ s ∂volume) ^ (rem / s) ≤
      (⨍⁻ x in Metric.ball x₀ (r / 2),
        ENNReal.ofReal (max ((u x - (l + d)) / d) 0) ^ q_exp ∂volume) ^ (1 / κ) := by
    have hu_am : AEMeasurable u (volume.restrict (Metric.ball x₀ r)) :=
      (hgu.memLp_ball hcbΩ).1.aemeasurable
    have hcont_m : Continuous (fun t : ℝ ↦ max ((t - (l + d)) / d) 0) :=
      ((continuous_id.sub continuous_const).div_const d).max continuous_const
    have hh := setLAverage_rpow_le_of_le (measure_ball_pos volume x₀ (by positivity)).ne'
      measure_ball_lt_top.ne
      ((ENNReal.measurable_ofReal.comp_aemeasurable
        (hcont_m.measurable.comp_aemeasurable hu_am)).mono_measure
        (Measure.restrict_mono (Metric.ball_subset_ball (half_le_self hr.le)) le_rfl))
      hs hs_le_q
    have hrp := ENNReal.rpow_le_rpow hh hrem.le
    rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_eq_div, one_div_mul_eq_div,
      hrem_div_q] at hrp
  have hlhs_kmG : (⨍⁻ x in Metric.ball x₀ (r / 2),
        ENNReal.ofReal (max ((u x - (l + d)) / d) 0) ^ q_exp ∂volume) ^ (1 / κ) ≤
      ENNReal.ofReal (C_g0 * (2 : ℝ) ^ (N : ℝ)) *
        (⨍⁻ x in Metric.ball x₀ r,
          ‖ηn_tf x * kmG l d γ (TauCeti.W1p.value W x)‖ₑ ^ (κ * p) ∂volume) ^ (1 / κ) :=
    km_quasilinear_lhs_bound hp1 hpN hr hd hWv hη_one
  have hmul_CKM : ENNReal.ofReal (C_g0 * (2 : ℝ) ^ (N : ℝ)) * ENNReal.ofReal (max C_m1 C_s1) =
      ENNReal.ofReal C_KM := by
    exact (ENNReal.ofReal_mul (by positivity)).symm
  calc (⨍⁻ x in Metric.ball x₀ (r / 2),
          ENNReal.ofReal (max ((u x - (l + d)) / d) 0) ^ s ∂volume) ^ (rem / s)
      ≤ (⨍⁻ x in Metric.ball x₀ (r / 2),
          ENNReal.ofReal (max ((u x - (l + d)) / d) 0) ^ q_exp ∂volume) ^ (1 / κ) := hlhs_hold
    _ ≤ ENNReal.ofReal (C_g0 * (2 : ℝ) ^ (N : ℝ)) *
          (⨍⁻ x in Metric.ball x₀ r,
            ‖ηn_tf x * kmG l d γ (TauCeti.W1p.value W x)‖ₑ ^ (κ * p) ∂volume) ^ (1 / κ) :=
          hlhs_kmG
    _ ≤ ENNReal.ofReal (C_g0 * (2 : ℝ) ^ (N : ℝ)) *
          (ENNReal.ofReal (max C_m1 C_s1) *
            (ENNReal.ofReal ((∫ x in Metric.ball x₀ r, f x ∂volume) *
              r ^ (p - (N : ℝ)) / d ^ (p - 1)) +
              ⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (max ((u x - l) / d) 0 ^ s) ∂volume)) :=
          mul_le_mul' le_rfl ((one_div κ ▸ hsob_pow).trans hrhs_ball)
    _ = ENNReal.ofReal C_KM *
          (ENNReal.ofReal ((∫ x in Metric.ball x₀ r, f x ∂volume) *
            r ^ (p - (N : ℝ)) / d ^ (p - 1)) +
            ⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (max ((u x - l) / d) 0 ^ s) ∂volume) := by
          rw [← mul_assoc, hmul_CKM]

end KilpelainenMalyStep


end PDE
