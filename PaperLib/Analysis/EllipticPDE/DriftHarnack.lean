/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.DriftEnergyForm
public import PaperLib.Analysis.EllipticPDE.DriftLocalBoundedness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fintype.EquivFin
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.JohnNirenberg
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Moser's Weak and Full Harnack Inequalities with Drift and Geometric Harnack Chains

This module establishes Moser's weak Harnack inequality and full Harnack inequality
(Gilbarg–Trudinger, Theorems 8.18 and 8.20) for second-order divergence-form uniformly elliptic
operators with both non-divergence drift `b` and divergence-form drift `d`
(`EllipticPDE.driftEnergyForm`), together with pointwise continuous-solution Harnack inequalities
on balls, finite ball chains, and Euclidean annuli:

* **John–Nirenberg crossover with drift**:
  `EllipticPDE.exists_setAverage_rpow_mul_setAverage_rpow_neg_le_drift` combines the BMO estimate
  for `log w` (`EllipticPDE.exists_setAverage_abs_log_sub_setAverage_le_drift`) with the
  John–Nirenberg exponential crossover inequality on balls to find an exponent `p₀ ∈ (0, 2]` and
  constant `K > 0` such that `(⨍_{B(x₀, r)} w^{p₀}) * (⨍_{B(x₀, r)} w^{-p₀}) ≤ K`.
* **Weak Harnack inequality at a small exponent with drift**:
  `EllipticPDE.exists_pos_ae_setAverage_rpow_rpow_inv_le_mul_value_drift` pairs the crossover
  estimate on `w = u + δ` with negative-power Moser iteration
  (`EllipticPDE.exists_ae_inv_value_le_mul_setAverage_inv_rpow_rpow_inv_drift`) and lets `δ → 0⁺`,
  proving `(⨍_{B(x₀, 2r)} u^{p₀})^{1/p₀} ≤ C u(x)` for almost every `x ∈ B(x₀, r)`.
* **Full Harnack inequality with drift**:
  `EllipticPDE.exists_ae_ae_value_le_mul_value_drift` combines the small-exponent weak Harnack
  inequality with $L^{p_0} \to L^\infty$ subsolution local boundedness
  (`EllipticPDE.exists_ae_value_le_mul_setAverage_rpow_rpow_inv_drift` at `α = p₀ ≤ 2`) to obtain
  `u(y) ≤ C u(x)` almost everywhere on `B(x₀, r)` whenever `B(x₀, 16√n r) ⊆ Ω`.
* **Pointwise continuous, ball-chain, and scale-invariant annulus Harnack inequalities**:
  `EllipticPDE.exists_value_le_mul_value_ball_drift_of_continuousOn`,
  `EllipticPDE.exists_value_le_mul_value_of_ball_chain_drift`, and
  `EllipticPDE.exists_annulus_harnack_drift` propagate the ball Harnack estimate across
  overlapping chains and along an explicit three-piece radial–great-circle–radial path in
  annuli of dimension `n ≥ 2`.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix Metric Set TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace NNReal Topology

namespace EllipticPDE

/-! ### John–Nirenberg crossover and weak Harnack inequality with drift -/

section CrossoverAndWeakHarnack

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **John–Nirenberg crossover estimate for shifted nonnegative weak supersolutions with drift.**
For uniformly elliptic `a` (`0 < λ ≤ Λ`), bounded measurable drifts `‖b‖ ≤ β`, `‖d‖ ≤ δ` with
`(β + δ) r / λ ≤ B`, there exist an exponent `p₀ ∈ (0, 2]` and constant `K > 0` depending only on
`n`, `λ`, `Λ`, and `B` such that on every ball with `B(x₀, 4√n r) ⊆ Ω`,
`(⨍_{B(x₀, r)} w^{p₀}) * (⨍_{B(x₀, r)} w^{-p₀}) ≤ K` for every shifted nonnegative weak
supersolution `w` (`0 ≤ u ≤ w`, `0 < ε ≤ w`, `∇w = ∇u`). -/
theorem exists_setAverage_rpow_mul_setAverage_rpow_neg_le_drift [Nonempty ι] {lam Lam B : ℝ}
    (hB : 0 ≤ B) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ ≤ 2 ∧ ∃ K : ℝ, 0 < K ∧
      ∀ (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
        {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {b d : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {beta delta : ℝ}
        {u w : W1p mu Omega 2} {ε : ℝ} {x₀ : EuclideanSpace ℝ ι} {r : ℝ},
        TauCeti.PDE.UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
        AEStronglyMeasurable a (mu.restrict Omega) →
        AEStronglyMeasurable b (mu.restrict Omega) →
        AEStronglyMeasurable d (mu.restrict Omega) →
        (∀ x ∈ Omega, ‖b x‖ ≤ beta) → (∀ x ∈ Omega, ‖d x‖ ≤ delta) →
        0 < r → (beta + delta) * r / lam ≤ B →
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x) →
        (∀ v : W1p0 mu Omega 2,
          (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
            0 ≤ driftEnergyForm a b d u (v : W1p mu Omega 2)) →
        0 < ε → (∀ᵐ x ∂mu.restrict Omega, ε ≤ W1p.value w x) →
        (∀ᵐ x ∂mu.restrict Omega, W1p.value u x ≤ W1p.value w x) →
        W1p.gradient w =ᵐ[mu.restrict Omega] W1p.gradient u →
        ball x₀ (4 * √(Fintype.card ι) * r) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
        (⨍ x in ball x₀ r, W1p.value w x ^ p₀ ∂mu) *
          (⨍ x in ball x₀ r, W1p.value w x ^ (-p₀) ∂mu) ≤ K := by
  by_cases hlL : 0 < lam ∧ lam ≤ Lam
  swap
  · refine ⟨1, one_pos, one_le_two, 1, one_pos, ?_⟩
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ h
    exact absurd ⟨h.pos, h.le⟩ hlL
  obtain ⟨C₀, hC₀, hC₀'⟩ := exists_setAverage_abs_log_sub_setAverage_le_drift (ι := ι)
  obtain ⟨A, hA, C_JN, hJN⟩ :=
    exists_setLIntegral_exp_mul_mul_setLIntegral_exp_neg_mul_ball_le (ι := ι)
  set s := √(Fintype.card ι : ℝ)
  have hs : 0 < s := EuclideanSpace.sqrt_card_pos
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 (Nat.one_le_cast.2 Fintype.card_pos)
  set M₀ : ℝ := C₀ * (Lam / lam + 2 * s * B)
  have hM₀ : 0 ≤ M₀ := mul_nonneg hC₀ (add_nonneg (div_nonneg (hlL.1.trans_le hlL.2).le hlL.1.le)
    (by positivity))
  set p₀ := min (A / (M₀ + 1)) 2
  have hp₀ : 0 < p₀ := lt_min (div_pos hA (by linarith)) two_pos
  have hp₀2 : p₀ ≤ 2 := min_le_right _ _
  refine ⟨p₀, hp₀, hp₀2, max C_JN 1, by positivity, ?_⟩
  intro mu _ Omega a b d beta delta u w ε x₀ r h ha hb hd hb_bound hd_bound hr hdrift
    hu_nonneg hu hε hεw huw hgw hball
  have hlam := h.pos
  have hx₀ : x₀ ∈ Omega := hball (mem_ball_self (by positivity))
  have hbeta0 : 0 ≤ beta := (norm_nonneg _).trans (hb_bound x₀ hx₀)
  have hdelta0 : 0 ≤ delta := (norm_nonneg _).trans (hd_bound x₀ hx₀)
  set R := 2 * s * r
  have hR : 0 < R := by positivity
  have hRr : R / (2 * s) = r := mul_div_cancel_left₀ r (by positivity)
  have hball' : ball x₀ (2 * R) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) :=
    (ball_subset_ball (by simp only [R]; linarith)).trans hball
  set f : EuclideanSpace ℝ ι → ℝ := fun x ↦ Real.log (W1p.value w x)
  set M : ℝ≥0 := M₀.toNNReal
  have hMc : (M : ℝ) = M₀ := Real.coe_toNNReal M₀ hM₀
  have hM : ∀ y ρ, ball y ρ ⊆ ball x₀ R →
      ⨍⁻ x in ball y ρ, ‖f x - ⨍ z in ball y ρ, f z ∂mu‖ₑ ∂mu ≤ M := by
    intro y ρ hsub
    rcases le_or_gt ρ 0 with hρ | hρ
    · simp [ball_eq_empty.2 hρ]
    have hsub_le := (ball_subset_ball_iff hρ).1 hsub
    have hρR : ρ ≤ R := by linarith [dist_nonneg (x := y) (y := x₀)]
    have h2 : ball y (2 * ρ) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) :=
      (ball_subset_ball' (by linarith)).trans hball'
    have hdrift_ρ : (beta + delta) * ρ / lam ≤ 2 * s * B := by
      have h1 : (beta + delta) * ρ ≤ 2 * s * ((beta + delta) * r) := by
        have hmul := mul_le_mul_of_nonneg_left hρR (add_nonneg hbeta0 hdelta0)
        simp only [R] at hmul; linarith only [hmul]
      calc (beta + delta) * ρ / lam
          ≤ 2 * s * ((beta + delta) * r) / lam := (div_le_div_iff_of_pos_right hlam).2 h1
        _ = 2 * s * ((beta + delta) * r / lam) := by ring
        _ ≤ 2 * s * B := mul_le_mul_of_nonneg_left hdrift (by positivity)
    have hosc := hC₀' mu h ha hb hd hb_bound hd_bound hu_nonneg hu hε hεw huw hgw hρ h2
    have hosc' : ⨍ x in ball y ρ, |f x - ⨍ z in ball y ρ, f z ∂mu| ∂mu ≤ M₀ :=
      hosc.trans (mul_le_mul_of_nonneg_left (add_le_add_right hdrift_ρ _) hC₀)
    refine (setLAverage_enorm_eq_ofReal_setAverage_norm
      (g := fun x ↦ f x - ⨍ z in ball y ρ, f z ∂mu)
      ((W1p.integrableOn_log_value (by simp) hε hεw
        ((ball_subset_ball (by linarith : ρ ≤ 2 * ρ)).trans h2)
        measure_ball_lt_top.ne).sub (integrableOn_const measure_ball_lt_top.ne))).trans_le ?_
    exact ENNReal.coe_le_coe.2
      (Real.toNNReal_le_toNNReal (by simpa only [Real.norm_eq_abs] using hosc'))
  have hσ : |p₀| * M ≤ A := by
    rw [hMc, abs_of_pos hp₀]
    calc p₀ * M₀ ≤ (A / (M₀ + 1)) * M₀ := mul_le_mul_of_nonneg_right (min_le_left _ _) hM₀
      _ = A * (M₀ / (M₀ + 1)) := by ring
      _ ≤ A * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by linarith)).2 (by linarith)) hA.le
      _ = A := mul_one A
  have hRΩ : ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) :=
    (ball_subset_ball (by linarith)).trans hball'
  have hBΩ : ball x₀ r ⊆ (Omega : Set (EuclideanSpace ℝ ι)) :=
    (ball_subset_ball (by nlinarith only [hR, hs1, hr])).trans hball'
  have hJ := hJN (W1p.integrableOn_log_value (by simp) hε hεw
    hRΩ measure_ball_lt_top.ne) hM hσ
  rw [hRr] at hJ
  have hpos : ∀ᵐ x ∂mu.restrict (ball x₀ r), 0 < W1p.value w x :=
    (ae_restrict_of_ae_restrict_of_subset hBΩ hεw).mono fun _ hx ↦ hε.trans_le hx
  have hexp (q : ℝ) : ∫⁻ x in ball x₀ r, ENNReal.ofReal (W1p.value w x ^ q) ∂mu =
      ∫⁻ x in ball x₀ r, ENNReal.ofReal (Real.exp (q * f x)) ∂mu :=
    lintegral_congr_ae (hpos.mono fun x hx ↦ by
      simp only [f]; rw [Real.rpow_def_of_pos hx, mul_comm])
  refine (setAverage_mul_setAverage_le_of_setLIntegral_mul_le
    (hpos.mono fun _ hx ↦ Real.rpow_nonneg hx.le p₀)
    (hpos.mono fun _ hx ↦ Real.rpow_nonneg hx.le (-p₀)) ?_).trans (le_max_left _ _)
  rw [hexp p₀, hexp (-p₀)]
  simpa only [neg_mul] using hJ

/-- **Moser's weak Harnack inequality at a small exponent with drift.** For uniformly elliptic `a`
(`0 < λ ≤ Λ`), bounded measurable drifts `‖b‖ ≤ β`, `‖d‖ ≤ δ` with `(β + δ) r / λ ≤ B`, there exist
an exponent `p₀ ∈ (0, 2]` and constant `C > 0` depending only on `n`, `λ`, `Λ`, `B`, and the Haar
unit-ball normalization such that for every nonnegative weak supersolution `u ∈ H¹(Ω)` of
`driftEnergyForm a b d` on `B(x₀, 8√n r) ⊆ Ω`,
`(⨍_{B(x₀, 2r)} u^{p₀})^{1/p₀} ≤ C u(x)` for almost every `x ∈ B(x₀, r)`. -/
theorem exists_pos_ae_setAverage_rpow_rpow_inv_le_mul_value_drift [Nonempty ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {lam Lam B : ℝ} (hB : 0 ≤ B) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ ≤ 2 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {b d : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {beta delta : ℝ}
        {u : W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {r : ℝ},
        TauCeti.PDE.UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
        AEStronglyMeasurable a (mu.restrict Omega) →
        AEStronglyMeasurable b (mu.restrict Omega) →
        AEStronglyMeasurable d (mu.restrict Omega) →
        (∀ x ∈ Omega, ‖b x‖ ≤ beta) → (∀ x ∈ Omega, ‖d x‖ ≤ delta) →
        0 < r → (beta + delta) * r / lam ≤ B →
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x) →
        (∀ v : W1p0 mu Omega 2,
          (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
            0 ≤ driftEnergyForm a b d u (v : W1p mu Omega 2)) →
        ball x₀ (8 * √(Fintype.card ι) * r) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
        ∀ᵐ x ∂mu.restrict (ball x₀ r),
          (⨍ y in ball x₀ (2 * r), W1p.value u y ^ p₀ ∂mu) ^ p₀⁻¹ ≤ C * W1p.value u x := by
  obtain ⟨p₀, hp₀, hp₀2, K, hK, hcross⟩ :=
    exists_setAverage_rpow_mul_setAverage_rpow_neg_le_drift (ι := ι) (lam := lam) (Lam := Lam)
      (by positivity : 0 ≤ 2 * B)
  obtain ⟨D, hD, hlower⟩ :=
    exists_ae_inv_value_le_mul_setAverage_inv_rpow_rpow_inv_drift (mu := mu)
      (lam := lam) (Lam := Lam) (by positivity : 0 ≤ 2 * B) hp₀
  set n : ℝ := (Fintype.card ι : ℝ)
  set s := √n
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 (Nat.one_le_cast.2 Fintype.card_pos)
  refine ⟨p₀, hp₀, hp₀2, K ^ p₀⁻¹ * D, by positivity, ?_⟩
  intro Omega a b d beta delta u x₀ r h ha hb hd hb_bound hd_bound hr hdrift hu0 hu hball
  have hlam := h.pos
  have hx₀ : x₀ ∈ Omega := hball (mem_ball_self (by positivity))
  have hbeta0 : 0 ≤ beta := (norm_nonneg _).trans (hb_bound x₀ hx₀)
  have hdelta0 : 0 ≤ delta := (norm_nonneg _).trans (hd_bound x₀ hx₀)
  have hdrift2 : (beta + delta) * (2 * r) / lam ≤ 2 * B := by
    calc (beta + delta) * (2 * r) / lam
        = 2 * ((beta + delta) * r / lam) := by ring
      _ ≤ 2 * B := mul_le_mul_of_nonneg_left hdrift zero_le_two
  let U : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ (8 * s * r), isOpen_ball⟩
  have hU : U ≤ Omega := hball
  have hmono : mu.restrict U ≤ mu.restrict Omega := Measure.restrict_mono hball le_rfl
  have h2U : ball x₀ (2 * r) ⊆ (U : Set (EuclideanSpace ℝ ι)) := ball_subset_ball (by nlinarith)
  have hrU : ball x₀ r ⊆ (U : Set (EuclideanSpace ℝ ι)) := ball_subset_ball (by nlinarith)
  have : IsFiniteMeasure (mu.restrict (U : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have : IsFiniteMeasure (mu.restrict (ball x₀ (2 * r))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  set uU := W1p.restrictL hU u
  have huU_val : W1p.value uU =ᵐ[mu.restrict U] W1p.value u := W1p.value_restrictL_ae hU u
  have huU0 : ∀ᵐ y ∂mu.restrict U, 0 ≤ W1p.value uU y := by
    filter_upwards [huU_val, ae_restrict_of_ae_restrict_of_subset hball hu0] with y h1 h2; rwa [h1]
  have hu02 : ∀ᵐ y ∂mu.restrict (ball x₀ (2 * r)), 0 ≤ W1p.value u y :=
    ae_restrict_of_ae_restrict_of_subset (h2U.trans hball) hu0
  have hmem2 : MemLp (W1p.value u) 2 (mu.restrict (ball x₀ (2 * r))) :=
    (Lp.memLp _).mono_measure (Measure.restrict_mono (h2U.trans hball) le_rfl)
  have hU_ell := h.mono_set hball
  have haU := ha.mono_measure hmono; have hbU := hb.mono_measure hmono
  have hdU := hd.mono_measure hmono
  have hbU' : ∀ x ∈ U, ‖b x‖ ≤ beta := fun x hx ↦ hb_bound x (hball hx)
  have hdU' : ∀ x ∈ U, ‖d x‖ ≤ delta := fun x hx ↦ hd_bound x (hball hx)
  have huU_sup := driftEnergyForm_restrictL_nonneg hU hu
  have hδ : ∀ k : ℕ, ∀ᵐ x ∂mu.restrict (ball x₀ r),
      (⨍ y in ball x₀ (2 * r), W1p.value u y ^ p₀ ∂mu) ^ p₀⁻¹ ≤
        K ^ p₀⁻¹ * D * (W1p.value u x + 1 / ((k : ℝ) + 1)) := fun k ↦ by
    set δ : ℝ := 1 / ((k : ℝ) + 1)
    have hδ0 : 0 < δ := Nat.one_div_pos_of_nat
    set w := uU + W1p.const δ
    have hwv : W1p.value w =ᵐ[mu.restrict U] fun y ↦ W1p.value u y + δ := by
      filter_upwards [W1p.value_add_const_ae uU δ, huU_val] with y h1 h2; rw [h1, h2]
    have hδw : ∀ᵐ y ∂mu.restrict U, δ ≤ W1p.value w y := by
      filter_upwards [hwv, ae_restrict_of_ae_restrict_of_subset hball hu0] with y h1 h2
      rw [h1]; linarith
    have huw : ∀ᵐ y ∂mu.restrict U, W1p.value uU y ≤ W1p.value w y := by
      filter_upwards [huU_val, hwv] with y h1 h2; rw [h1, h2]; linarith
    have hgw : W1p.gradient w =ᵐ[mu.restrict U] W1p.gradient uU := by rw [W1p.gradient_add_const]
    have hcross_w := hcross mu hU_ell haU hbU hdU hbU' hdU' (by positivity : 0 < 2 * r) hdrift2
      huU0 huU_sup hδ0 hδw huw hgw (x₀ := x₀) (r := 2 * r)
      (ball_subset_ball (by simp only [s, n]; nlinarith))
    have hlow_w := hlower hU_ell haU hbU hdU hbU' hdU' (by positivity : 0 < 2 * r) hdrift2
      hδ0 huU0 huw hδw hgw huU_sup h2U
    rw [mul_div_cancel_left₀ r two_ne_zero] at hlow_w
    have hwv2 := ae_restrict_of_ae_restrict_of_subset h2U hwv
    have hpos_w2 : ∀ᵐ y ∂mu.restrict (ball x₀ (2 * r)), 0 < W1p.value w y :=
      (ae_restrict_of_ae_restrict_of_subset h2U hδw).mono fun _ hy ↦ hδ0.trans_le hy
    set Ap := ⨍ y in ball x₀ (2 * r), W1p.value w y ^ p₀ ∂mu
    set An := ⨍ y in ball x₀ (2 * r), W1p.value w y ^ (-p₀) ∂mu
    have hAp : 0 ≤ Ap := average_nonneg_of_ae
      (hpos_w2.mono fun _ hy ↦ (Real.rpow_pos_of_pos hy _).le)
    have hAn : 0 ≤ An := average_nonneg_of_ae
      (hpos_w2.mono fun _ hy ↦ (Real.rpow_pos_of_pos hy _).le)
    have hAn_eq : (⨍ y in ball x₀ (2 * r), (W1p.value w y)⁻¹ ^ p₀ ∂mu) = An :=
      average_congr (hpos_w2.mono fun _ hy ↦ by
        simp only [Real.rpow_neg hy.le, Real.inv_rpow hy.le])
    rw [hAn_eq] at hlow_w
    have hmono_avg := average_rpow_le_average_add_const_rpow hp₀ (le_of_lt hδ0)
      (hmem2.mono_exponent ((ENNReal.ofReal_le_ofReal hp₀2).trans_eq (ENNReal.ofReal_ofNat 2)))
      hu02
    have hAp_eq : Ap = ⨍ y in ball x₀ (2 * r), (W1p.value u y + δ) ^ p₀ ∂mu :=
      average_congr (hwv2.mono fun _ hy ↦ congrArg (· ^ p₀) hy)
    filter_upwards [hlow_w, ae_restrict_of_ae_restrict_of_subset hrU hwv,
      ae_restrict_of_ae_restrict_of_subset hrU hδw] with x hx hwx hwx_pos
    have hcomb := Real.rpow_le_mul_of_mul_le_of_inv_le (inv_nonneg.2 hp₀.le) hAp hAn
      hcross_w hx (hδ0.trans_le hwx_pos)
    rw [hAp_eq, hwx] at hcomb
    exact (Real.rpow_le_rpow
      (average_nonneg_of_ae (hu02.mono fun _ hy ↦ Real.rpow_nonneg hy _))
      hmono_avg (inv_nonneg.2 hp₀.le)).trans hcomb
  filter_upwards [ae_all_iff.2 hδ] with x hx
  simpa using ge_of_tendsto'
    ((tendsto_one_div_add_atTop_nhds_zero_nat.const_add _).const_mul (K ^ p₀⁻¹ * D)) hx

end CrossoverAndWeakHarnack

/-! ### Full Harnack inequality on balls, continuous solutions, chains, and annuli -/

section FullHarnack

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Moser's Harnack inequality on balls with both drifts (almost-everywhere form).**
For uniformly elliptic `a` (`0 < λ ≤ Λ`), bounded measurable drifts `‖b‖ ≤ β`, `‖d‖ ≤ δ` with
`(β + δ) r / λ ≤ B`, there exists `C > 0` depending only on `n`, `λ`, `Λ`, `B`, and the Haar
unit-ball normalization such that for every nonnegative weak solution `u ∈ H¹(Ω)` of
`driftEnergyForm a b d u v = 0` on `B(x₀, 16√n r) ⊆ Ω`, `u(y) ≤ C u(x)` for almost every
`x, y ∈ B(x₀, r)`. -/
theorem exists_ae_ae_value_le_mul_value_drift [Nonempty ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {lam Lam B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {b d : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {beta delta : ℝ}
        {u : W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {r : ℝ},
        TauCeti.PDE.UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
        AEStronglyMeasurable a (mu.restrict Omega) →
        AEStronglyMeasurable b (mu.restrict Omega) →
        AEStronglyMeasurable d (mu.restrict Omega) →
        (∀ x ∈ Omega, ‖b x‖ ≤ beta) → (∀ x ∈ Omega, ‖d x‖ ≤ delta) →
        0 < r → (beta + delta) * r / lam ≤ B →
        (∀ v : W1p0 mu Omega 2, driftEnergyForm a b d u (v : W1p mu Omega 2) = 0) →
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x) →
        ball x₀ (16 * √(Fintype.card ι) * r) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
        ∀ᵐ x ∂mu.restrict (ball x₀ r), ∀ᵐ y ∂mu.restrict (ball x₀ r),
          W1p.value u y ≤ C * W1p.value u x := by
  obtain ⟨p₀, hp₀, hp₀2, C₁, hC₁, hweak⟩ :=
    exists_pos_ae_setAverage_rpow_rpow_inv_le_mul_value_drift (mu := mu)
      (lam := lam) (Lam := Lam) hB
  obtain ⟨D, hD, hbdd⟩ :=
    exists_ae_value_le_mul_setAverage_rpow_rpow_inv_drift (mu := mu)
      (lam := lam) (Lam := Lam) (by positivity : 0 ≤ 2 * B) hp₀ hp₀2
  refine ⟨D * C₁, by positivity, ?_⟩
  intro Omega a b d beta delta u x₀ r h ha hb hd hb_bound hd_bound hr hdrift hu hu0 hball
  have hlam := h.pos
  have hx₀ : x₀ ∈ Omega := hball (mem_ball_self (by positivity))
  have hbeta0 : 0 ≤ beta := (norm_nonneg _).trans (hb_bound x₀ hx₀)
  have hdelta0 : 0 ≤ delta := (norm_nonneg _).trans (hd_bound x₀ hx₀)
  have hsqrt : 1 ≤ √(Fintype.card ι : ℝ) :=
    Real.one_le_sqrt.2 (Nat.one_le_cast.2 Fintype.card_pos)
  have h8Ω : ball x₀ (8 * √(Fintype.card ι) * r) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) :=
    (ball_subset_ball (by nlinarith)).trans hball
  have h2Ω : ball x₀ (2 * r) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) :=
    (ball_subset_ball (by nlinarith)).trans hball
  have hdrift2 : (beta + delta) * (2 * r) / lam ≤ 2 * B := by
    calc (beta + delta) * (2 * r) / lam
        = 2 * ((beta + delta) * r / lam) := by ring
      _ ≤ 2 * B := mul_le_mul_of_nonneg_left hdrift zero_le_two
  have hw := hweak h ha hb hd hb_bound hd_bound hr hdrift hu0 (fun v _ ↦ (hu v).ge) h8Ω
  have hb := hbdd h ha hb hd hb_bound hd_bound (by positivity : 0 < 2 * r) hdrift2 hu0
    (fun v _ ↦ (hu v).le) h2Ω
  rw [mul_div_cancel_left₀ r two_ne_zero] at hb
  filter_upwards [hw] with x hx
  filter_upwards [hb] with y hy
  calc W1p.value u y
      ≤ D * (⨍ z in ball x₀ (2 * r), W1p.value u z ^ p₀ ∂mu) ^ p₀⁻¹ := hy
    _ ≤ D * (C₁ * W1p.value u x) := mul_le_mul_of_nonneg_left hx hD.le
    _ = D * C₁ * W1p.value u x := by ring

/-- **Pointwise Moser Harnack inequality on balls for continuous weak solutions with drift.**
If `f : E → ℝ` is continuous on `Ω` and agrees almost everywhere on `Ω` with a nonnegative weak
solution `u ∈ H¹(Ω)` of `driftEnergyForm a b d u v = 0`, then `f y ≤ C f x` for **all**
`x, y ∈ B(x₀, r)` whenever `B(x₀, 16√n r) ⊆ Ω`. -/
theorem exists_value_le_mul_value_ball_drift_of_continuousOn [Nonempty ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {lam Lam B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {b d : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {beta delta : ℝ}
        {u : W1p mu Omega 2} {f : EuclideanSpace ℝ ι → ℝ} {x₀ : EuclideanSpace ℝ ι} {r : ℝ},
        TauCeti.PDE.UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
        AEStronglyMeasurable a (mu.restrict Omega) →
        AEStronglyMeasurable b (mu.restrict Omega) →
        AEStronglyMeasurable d (mu.restrict Omega) →
        (∀ x ∈ Omega, ‖b x‖ ≤ beta) → (∀ x ∈ Omega, ‖d x‖ ≤ delta) →
        0 < r → (beta + delta) * r / lam ≤ B →
        (∀ v : W1p0 mu Omega 2, driftEnergyForm a b d u (v : W1p mu Omega 2) = 0) →
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x) →
        ContinuousOn f (Omega : Set (EuclideanSpace ℝ ι)) →
        W1p.value u =ᵐ[mu.restrict Omega] f →
        ball x₀ (16 * √(Fintype.card ι) * r) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
        ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r, f y ≤ C * f x := by
  obtain ⟨C, hC, hae⟩ := exists_ae_ae_value_le_mul_value_drift (mu := mu)
    (lam := lam) (Lam := Lam) hB
  refine ⟨C, hC, ?_⟩
  intro Omega a b d beta delta u f x₀ r h ha hb hd hb_bound hd_bound hr hdrift hu hu0
    hf_cont huf hball x hx y hy
  have hsqrt : 1 ≤ √(Fintype.card ι : ℝ) :=
    Real.one_le_sqrt.2 (Nat.one_le_cast.2 Fintype.card_pos)
  have hrΩ : ball x₀ r ⊆ (Omega : Set (EuclideanSpace ℝ ι)) :=
    (ball_subset_ball (by nlinarith)).trans hball
  have hufB : W1p.value u =ᵐ[mu.restrict (ball x₀ r)] f :=
    ae_restrict_of_ae_restrict_of_subset hrΩ huf
  have hae_f : ∀ᵐ x' ∂mu.restrict (ball x₀ r), ∀ᵐ y' ∂mu.restrict (ball x₀ r),
      f y' ≤ C * f x' := by
    filter_upwards [hae h ha hb hd hb_bound hd_bound hr hdrift hu hu0 hball, hufB] with x' hx' hfx'
    filter_upwards [hx', hufB] with y' hy' hfy'
    rwa [hfx', hfy'] at hy'
  by_contra hnot
  have hgt : C * f x < f y := lt_of_not_ge hnot
  set η := (f y - C * f x) / (2 * (C + 1))
  have hη : 0 < η := div_pos (sub_pos.2 hgt) (by positivity)
  have hfx_cont : ContinuousWithinAt f (ball x₀ r) x := (hf_cont x (hrΩ hx)).mono hrΩ
  have hfy_cont : ContinuousWithinAt f (ball x₀ r) y := (hf_cont y (hrΩ hy)).mono hrΩ
  obtain ⟨δx, hδx, hUx_sub⟩ :=
    Metric.nhdsWithin_basis_ball.mem_iff.1 (hfx_cont (Iio_mem_nhds (by linarith : f x < f x + η)))
  obtain ⟨δy, hδy, hUy_sub⟩ :=
    Metric.nhdsWithin_basis_ball.mem_iff.1 (hfy_cont (Ioi_mem_nhds (by linarith : f y - η < f y)))
  have hUx_inter_open : IsOpen (ball x₀ r ∩ ball x δx) := isOpen_ball.inter isOpen_ball
  have hUy_inter_open : IsOpen (ball x₀ r ∩ ball y δy) := isOpen_ball.inter isOpen_ball
  have hUx_pos : mu (ball x₀ r ∩ ball x δx) ≠ 0 :=
    (hUx_inter_open.measure_pos mu ⟨x, hx, mem_ball_self hδx⟩).ne'
  have hUy_pos : mu (ball x₀ r ∩ ball y δy) ≠ 0 :=
    (hUy_inter_open.measure_pos mu ⟨y, hy, mem_ball_self hδy⟩).ne'
  have hex_x : ∃ x' ∈ ball x₀ r ∩ ball x δx, ∀ᵐ y' ∂mu.restrict (ball x₀ r), f y' ≤ C * f x' := by
    by_contra hall
    have hsub : ball x₀ r ∩ ball x δx ⊆
        {x' | ¬ (x' ∈ ball x₀ r → ∀ᵐ y' ∂mu.restrict (ball x₀ r), f y' ≤ C * f x')} :=
      fun x' hx' himp ↦ hall ⟨x', hx', himp hx'.1⟩
    have hzero : mu {x' | ¬ (x' ∈ ball x₀ r →
        ∀ᵐ y' ∂mu.restrict (ball x₀ r), f y' ≤ C * f x')} = 0 := by
      rwa [ae_restrict_iff' measurableSet_ball, ae_iff] at hae_f
    exact hUx_pos (measure_mono_null hsub hzero)
  obtain ⟨x', hx', hy_ae⟩ := hex_x
  have hex_y : ∃ y' ∈ ball x₀ r ∩ ball y δy, f y' ≤ C * f x' := by
    by_contra hall
    have hsub : ball x₀ r ∩ ball y δy ⊆ {y' | ¬ (y' ∈ ball x₀ r → f y' ≤ C * f x')} :=
      fun y' hy' himp ↦ hall ⟨y', hy', himp hy'.1⟩
    have hzero : mu {y' | ¬ (y' ∈ ball x₀ r → f y' ≤ C * f x')} = 0 := by
      rwa [ae_restrict_iff' measurableSet_ball, ae_iff] at hy_ae
    exact hUy_pos (measure_mono_null hsub hzero)
  obtain ⟨y', hy', hle'⟩ := hex_y
  have hfx'_lt : f x' < f x + η := hUx_sub ⟨hx'.2, hx'.1⟩
  have hfy'_gt : f y - η < f y' := hUy_sub ⟨hy'.2, hy'.1⟩
  have hCfx' : C * f x' ≤ C * (f x + η) := mul_le_mul_of_nonneg_left hfx'_lt.le hC.le
  have hη_eq : (C + 1) * η = (f y - C * f x) / 2 := by
    simp only [η]; field_simp
  linarith only [hle', hfy'_gt, hCfx', hη_eq, hgt]

/-- **Finite ball-chain Harnack inequality with both drifts.**
If `p : Fin (k + 1) → E` is a finite chain of ball centers with consecutive distance
`dist (p i.castSucc) (p i.succ) < r` and every enlarged ball `B(p i, 16√n r) ⊆ Ω`, then for any
continuous nonnegative weak solution `f` of `driftEnergyForm a b d u v = 0`,
`f y ≤ C ^ (k + 1) * f x` for all `x ∈ B(p 0, r)` and `y ∈ B(p (Fin.last k), r)`. -/
theorem exists_value_le_mul_value_of_ball_chain_drift [Nonempty ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {lam Lam B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {b d : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {beta delta : ℝ}
        {u : W1p mu Omega 2} {f : EuclideanSpace ℝ ι → ℝ} {r : ℝ} {k : ℕ}
        {p : Fin (k + 1) → EuclideanSpace ℝ ι},
        TauCeti.PDE.UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
        AEStronglyMeasurable a (mu.restrict Omega) →
        AEStronglyMeasurable b (mu.restrict Omega) →
        AEStronglyMeasurable d (mu.restrict Omega) →
        (∀ x ∈ Omega, ‖b x‖ ≤ beta) → (∀ x ∈ Omega, ‖d x‖ ≤ delta) →
        0 < r → (beta + delta) * r / lam ≤ B →
        (∀ v : W1p0 mu Omega 2, driftEnergyForm a b d u (v : W1p mu Omega 2) = 0) →
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x) →
        ContinuousOn f (Omega : Set (EuclideanSpace ℝ ι)) →
        W1p.value u =ᵐ[mu.restrict Omega] f →
        (∀ i : Fin k, dist (p i.castSucc) (p i.succ) < r) →
        (∀ i : Fin (k + 1),
          ball (p i) (16 * √(Fintype.card ι) * r) ⊆ (Omega : Set (EuclideanSpace ℝ ι))) →
        ∀ x ∈ ball (p 0) r, ∀ y ∈ ball (p (Fin.last k)) r, f y ≤ C ^ (k + 1) * f x := by
  obtain ⟨C, hC, hball⟩ := exists_value_le_mul_value_ball_drift_of_continuousOn (mu := mu)
    (lam := lam) (Lam := Lam) hB
  refine ⟨C, hC, ?_⟩
  intro Omega a b d beta delta u f r k p h ha hb hd hb_bound hd_bound hr hdrift hu hu0
    hf_cont huf hstep hballs x hx y hy
  induction k generalizing y with
  | zero =>
    rw [pow_one]
    exact hball h ha hb hd hb_bound hd_bound hr hdrift hu hu0 hf_cont huf (hballs 0) x hx y hy
  | succ k ih =>
    let p' : Fin (k + 1) → EuclideanSpace ℝ ι := fun i ↦ p i.castSucc
    have hstep' : ∀ i : Fin k, dist (p' i.castSucc) (p' i.succ) < r := fun i ↦ hstep i.castSucc
    have hballs' : ∀ i : Fin (k + 1),
        ball (p' i) (16 * √(Fintype.card ι) * r) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) :=
      fun i ↦ hballs i.castSucc
    have hmid_mem : p (Fin.last (k + 1)) ∈ ball (p' (Fin.last k)) r := by
      rw [mem_ball, dist_comm]
      exact hstep (Fin.last k)
    have h1 : f (p (Fin.last (k + 1))) ≤ C ^ (k + 1) * f x :=
      ih hstep' hballs' hx (p (Fin.last (k + 1))) hmid_mem
    have h2 : f y ≤ C * f (p (Fin.last (k + 1))) :=
      hball h ha hb hd hb_bound hd_bound hr hdrift hu hu0 hf_cont huf (hballs (Fin.last (k + 1)))
        (p (Fin.last (k + 1))) (mem_ball_self hr) y hy
    calc f y ≤ C * f (p (Fin.last (k + 1))) := h2
      _ ≤ C * (C ^ (k + 1) * f x) := mul_le_mul_of_nonneg_left h1 hC.le
      _ = C ^ (k + 1 + 1) * f x := by rw [pow_succ']; ring

omit [DecidableEq ι] in
private lemma norm_cos_smul_add_sin_smul {e₁ e₂ : EuclideanSpace ℝ ι}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℝ = 0) (α : ℝ) :
    ‖Real.cos α • e₁ + Real.sin α • e₂‖ = 1 := by
  have horth' : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, horth]
  have hsq : ‖Real.cos α • e₁ + Real.sin α • e₂‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₁, he₂, horth, horth']
    have hsc := Real.sin_sq_add_cos_sq α
    nlinarith only [hsc]
  nlinarith [norm_nonneg (Real.cos α • e₁ + Real.sin α • e₂)]

omit [DecidableEq ι] in
private lemma norm_arc_chord_le {e₁ e₂ : EuclideanSpace ℝ ι}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℝ = 0) (α₁ α₂ : ℝ) :
    ‖(Real.cos α₂ • e₁ + Real.sin α₂ • e₂) - (Real.cos α₁ • e₁ + Real.sin α₁ • e₂)‖ ≤
      |α₂ - α₁| := by
  have horth' : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, horth]
  have hvec : (Real.cos α₂ • e₁ + Real.sin α₂ • e₂) - (Real.cos α₁ • e₁ + Real.sin α₁ • e₂) =
      (Real.cos α₂ - Real.cos α₁) • e₁ + (Real.sin α₂ - Real.sin α₁) • e₂ := by module
  have hsq : ‖(Real.cos α₂ - Real.cos α₁) • e₁ + (Real.sin α₂ - Real.sin α₁) • e₂‖ ^ 2 ≤
      |α₂ - α₁| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₁, he₂, horth, horth',
      sq_abs]
    have h1 := Real.sin_sq_add_cos_sq α₁
    have h2 := Real.sin_sq_add_cos_sq α₂
    have hcos_sub := Real.cos_sub α₂ α₁
    have hcos_half : Real.cos (α₂ - α₁) = 1 - 2 * Real.sin ((α₂ - α₁) / 2) ^ 2 := by
      have h2m := Real.cos_two_mul ((α₂ - α₁) / 2)
      have hsc := Real.sin_sq_add_cos_sq ((α₂ - α₁) / 2)
      rw [show 2 * ((α₂ - α₁) / 2) = α₂ - α₁ by ring] at h2m
      linarith only [h2m, hsc]
    have hsin_le : Real.sin ((α₂ - α₁) / 2) ^ 2 ≤ ((α₂ - α₁) / 2) ^ 2 := by
      have habs : |Real.sin ((α₂ - α₁) / 2)| ≤ |(α₂ - α₁) / 2| := Real.abs_sin_le_abs
      have hsq1 : |Real.sin ((α₂ - α₁) / 2)| ^ 2 = Real.sin ((α₂ - α₁) / 2) ^ 2 := sq_abs _
      have hsq2 : |(α₂ - α₁) / 2| ^ 2 = ((α₂ - α₁) / 2) ^ 2 := sq_abs _
      nlinarith only [habs, hsq1, hsq2, abs_nonneg ((α₂ - α₁) / 2),
        abs_nonneg (Real.sin ((α₂ - α₁) / 2))]
    linarith only [h1, h2, hcos_sub, hcos_half, hsin_le]
  rw [hvec]
  nlinarith [norm_nonneg ((Real.cos α₂ - Real.cos α₁) • e₁ + (Real.sin α₂ - Real.sin α₁) • e₂),
    abs_nonneg (α₂ - α₁)]

omit [DecidableEq ι] in
private lemma exists_orthonormal_plane_angle (hcard : 2 ≤ Fintype.card ι)
    {e₁ v₁ : EuclideanSpace ℝ ι} (he₁ : ‖e₁‖ = 1) (hv₁ : ‖v₁‖ = 1) :
    ∃ (e₂ : EuclideanSpace ℝ ι) (θ : ℝ),
      ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℝ = 0 ∧ 0 ≤ θ ∧ θ ≤ Real.pi ∧
        v₁ = Real.cos θ • e₁ + Real.sin θ • e₂ := by
  classical
  set c : ℝ := ⟪e₁, v₁⟫_ℝ
  have hc_abs : |c| ≤ 1 := by
    simpa only [c, he₁, hv₁, mul_one] using abs_real_inner_le_norm e₁ v₁
  have hc_ge : -1 ≤ c := (abs_le.1 hc_abs).1
  have hc_le : c ≤ 1 := (abs_le.1 hc_abs).2
  set θ : ℝ := Real.arccos c
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg c
  have hθpi : θ ≤ Real.pi := Real.arccos_le_pi c
  have hcos : Real.cos θ = c := Real.cos_arccos hc_ge hc_le
  have hsin : Real.sin θ = √(1 - c ^ 2) := Real.sin_arccos c
  have hsin0 : 0 ≤ Real.sin θ := by rw [hsin]; positivity
  set w : EuclideanSpace ℝ ι := v₁ - c • e₁
  have he₁_self : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have he₁w : ⟪e₁, w⟫_ℝ = 0 := by
    simp only [w, inner_sub_right, real_inner_smul_right, he₁_self, mul_one, c, sub_self]
  have hw_sq : ‖w‖ ^ 2 = Real.sin θ ^ 2 := by
    have hnn : 0 ≤ 1 - c ^ 2 := by nlinarith only [hc_ge, hc_le]
    have hcomm : ⟪v₁, e₁⟫_ℝ = ⟪e₁, v₁⟫_ℝ := real_inner_comm e₁ v₁
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₁, hv₁, hcomm,
      hsin, Real.sq_sqrt hnn]
    simp only [c]; ring
  have hw_norm : ‖w‖ = Real.sin θ := by
    nlinarith [norm_nonneg w, hsin0]
  by_cases hw0 : w = 0
  · have hsin_zero : Real.sin θ = 0 := by rw [← hw_norm, hw0, norm_zero]
    have hv₁_eq : v₁ = Real.cos θ • e₁ := by
      have : v₁ - c • e₁ = 0 := hw0
      rw [hcos]; exact sub_eq_zero.1 this
    obtain ⟨j₁, j₂, hj⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
    set u₁ : EuclideanSpace ℝ ι := EuclideanSpace.single j₁ (1 : ℝ)
    set u₂ : EuclideanSpace ℝ ι := EuclideanSpace.single j₂ (1 : ℝ)
    have hu₁ : ‖u₁‖ = 1 := by simp [u₁]
    have hu₂ : ‖u₂‖ = 1 := by simp [u₂]
    have hu₁₂ : ⟪u₁, u₂⟫_ℝ = 0 := by
      simp [u₁, u₂, hj]
    set w₁ : EuclideanSpace ℝ ι := u₁ - ⟪e₁, u₁⟫_ℝ • e₁
    set w₂ : EuclideanSpace ℝ ι := u₂ - ⟪e₁, u₂⟫_ℝ • e₁
    have hw₁_orth : ⟪e₁, w₁⟫_ℝ = 0 := by
      simp [w₁, inner_sub_right, real_inner_smul_right, he₁]
    have hw₂_orth : ⟪e₁, w₂⟫_ℝ = 0 := by
      simp [w₂, inner_sub_right, real_inner_smul_right, he₁]
    have hex_w' : ∃ w' : EuclideanSpace ℝ ι, w' ≠ 0 ∧ ⟪e₁, w'⟫_ℝ = 0 := by
      by_cases hw₁0 : w₁ = 0
      · refine ⟨w₂, fun hw₂0 ↦ ?_, hw₂_orth⟩
        have heq₁ : u₁ = ⟪e₁, u₁⟫_ℝ • e₁ := sub_eq_zero.1 hw₁0
        have heq₂ : u₂ = ⟪e₁, u₂⟫_ℝ • e₁ := sub_eq_zero.1 hw₂0
        have hprod : ⟪e₁, u₁⟫_ℝ * ⟪e₁, u₂⟫_ℝ = 0 := by
          have := hu₁₂
          rw [heq₁, heq₂, real_inner_smul_left, real_inner_smul_right, he₁_self] at this
          linarith only [this]
        rcases mul_eq_zero.1 hprod with h0 | h0
        · rw [h0, zero_smul] at heq₁; rw [heq₁, norm_zero] at hu₁; norm_num at hu₁
        · rw [h0, zero_smul] at heq₂; rw [heq₂, norm_zero] at hu₂; norm_num at hu₂
      · exact ⟨w₁, hw₁0, hw₁_orth⟩
    obtain ⟨w', hw'0, hw'_orth⟩ := hex_w'
    refine ⟨‖w'‖⁻¹ • w', θ, ?_, ?_, hθ0, hθpi, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (norm_pos_iff.2 hw'0)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hw'0)]
    · rw [real_inner_smul_right, hw'_orth, mul_zero]
    · rw [hsin_zero, zero_smul, add_zero]; exact hv₁_eq
  · refine ⟨‖w‖⁻¹ • w, θ, ?_, ?_, hθ0, hθpi, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (norm_pos_iff.2 hw0)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
    · rw [real_inner_smul_right, he₁w, mul_zero]
    · rw [← hw_norm, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw0), one_smul, hcos]
      simp only [w]; abel

/-- **Scale-invariant annulus Harnack inequality with both drifts (`n ≥ 2`).**
In any dimension `n = Fintype.card ι ≥ 2` and for fixed inner/outer annulus ratios
`0 < c₁ < c₂ ≤ c₃ < c₄`, there exists a uniform constant `C_ann > 0` depending only on
`n`, `λ`, `Λ`, `B`, `c₁`, `c₂`, `c₃`, `c₄`, and the Haar unit-ball normalization — independent
of the center `y` and radius `r > 0` — such that whenever `{x | c₁ r < ‖x - y‖ < c₄ r} ⊆ Ω`,
`(β + δ) r / λ ≤ B`, and `f` is continuous on `Ω` and agrees a.e. with a nonnegative weak
solution `u ∈ H¹(Ω)` of `driftEnergyForm a b d u v = 0`, we have `f x₁ ≤ C_ann * f x₂` for all
`x₁, x₂` in the closed annulus `{x | c₂ r ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ c₃ r}`. -/
theorem exists_annulus_harnack_drift
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {lam Lam B c₁ c₂ c₃ c₄ : ℝ} (hcard : 2 ≤ Fintype.card ι) (hc₁ : 0 < c₁)
    (hc₁₂ : c₁ < c₂) (hc₂₃ : c₂ ≤ c₃) (hc₃₄ : c₃ < c₄) (hB : 0 ≤ B) :
    ∃ C_ann : ℝ, 0 < C_ann ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {b d : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {beta delta : ℝ}
        {u : W1p mu Omega 2} {f : EuclideanSpace ℝ ι → ℝ} {y : EuclideanSpace ℝ ι} {r : ℝ},
        TauCeti.PDE.UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
        AEStronglyMeasurable a (mu.restrict Omega) →
        AEStronglyMeasurable b (mu.restrict Omega) →
        AEStronglyMeasurable d (mu.restrict Omega) →
        (∀ x ∈ Omega, ‖b x‖ ≤ beta) → (∀ x ∈ Omega, ‖d x‖ ≤ delta) →
        0 < r → (beta + delta) * r / lam ≤ B →
        (∀ v : W1p0 mu Omega 2, driftEnergyForm a b d u (v : W1p mu Omega 2) = 0) →
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x) →
        ContinuousOn f (Omega : Set (EuclideanSpace ℝ ι)) →
        W1p.value u =ᵐ[mu.restrict Omega] f →
        {x : EuclideanSpace ℝ ι | c₁ * r < ‖x - y‖ ∧ ‖x - y‖ < c₄ * r} ⊆
          (Omega : Set (EuclideanSpace ℝ ι)) →
        ∀ (x₁ x₂ : EuclideanSpace ℝ ι),
          c₂ * r ≤ ‖x₁ - y‖ → ‖x₁ - y‖ ≤ c₃ * r →
          c₂ * r ≤ ‖x₂ - y‖ → ‖x₂ - y‖ ≤ c₃ * r →
          f x₁ ≤ C_ann * f x₂ := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  set n : ℝ := (Fintype.card ι : ℝ)
  set s := √n
  have hs : 0 < s := EuclideanSpace.sqrt_card_pos
  set m : ℝ := min (c₂ - c₁) (c₄ - c₃)
  have hm : 0 < m := lt_min (sub_pos.2 hc₁₂) (sub_pos.2 hc₃₄)
  have hm₁ : m ≤ c₂ - c₁ := min_le_left _ _
  have hm₂ : m ≤ c₄ - c₃ := min_le_right _ _
  set κ : ℝ := m / (32 * s)
  have hκ : 0 < κ := by positivity
  obtain ⟨C, hC, hchain⟩ := exists_value_le_mul_value_of_ball_chain_drift (mu := mu)
    (lam := lam) (Lam := Lam) (by positivity : 0 ≤ κ * B)
  set N₁ : ℕ := ⌈(c₃ - c₂) / κ⌉₊ + 1
  set N₂ : ℕ := ⌈Real.pi * c₂ / κ⌉₊ + 1
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by positivity
  have hN₂_pos : (0 : ℝ) < (N₂ : ℝ) := by positivity
  have hN₁_gt : (c₃ - c₂) / κ < (N₁ : ℝ) := by
    have hle : (c₃ - c₂) / κ ≤ (⌈(c₃ - c₂) / κ⌉₊ : ℝ) := Nat.le_ceil _
    simp only [N₁, Nat.cast_add, Nat.cast_one]; linarith only [hle]
  have hN₂_gt : Real.pi * c₂ / κ < (N₂ : ℝ) := by
    have hle : Real.pi * c₂ / κ ≤ (⌈Real.pi * c₂ / κ⌉₊ : ℝ) := Nat.le_ceil _
    simp only [N₂, Nat.cast_add, Nat.cast_one]; linarith only [hle]
  refine ⟨C ^ (N₁ + 1) * (C ^ (N₂ + 1) * C ^ (N₁ + 1)), by positivity, ?_⟩
  intro Omega a b d beta delta u f y r h ha hb hd hb_bound hd_bound hr hdrift hu hu0
    hf_cont huf hann x₁ x₂ hx₁_lo hx₁_hi hx₂_lo hx₂_hi
  have hlam := h.pos
  set ρ : ℝ := κ * r
  have hρ : 0 < ρ := by positivity
  have h16ρ : 16 * s * ρ = (m / 2) * r := by
    simp only [ρ, κ]; field_simp; norm_num
  have hdrift_ρ : (beta + delta) * ρ / lam ≤ κ * B := by
    calc (beta + delta) * ρ / lam
        = κ * ((beta + delta) * r / lam) := by simp only [ρ]; ring
      _ ≤ κ * B := mul_le_mul_of_nonneg_left hdrift hκ.le
  have hball_ann : ∀ z : EuclideanSpace ℝ ι, c₂ * r ≤ ‖z - y‖ → ‖z - y‖ ≤ c₃ * r →
      ball z (16 * s * ρ) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) := fun z hz_lo hz_hi w hw ↦ by
    have hwz : ‖w - z‖ < (m / 2) * r := by
      rw [mem_ball, dist_eq_norm] at hw; linarith only [hw, h16ρ]
    have hmr1 : (m / 2) * r < (c₂ - c₁) * r := by nlinarith only [hm, hm₁, hr]
    have hmr2 : (m / 2) * r < (c₄ - c₃) * r := by nlinarith only [hm, hm₂, hr]
    have htri1 : ‖z - y‖ ≤ ‖z - w‖ + ‖w - y‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (z - w) (w - y)
    have hzw : ‖z - w‖ = ‖w - z‖ := norm_sub_rev z w
    have htri2 : ‖w - y‖ ≤ ‖w - z‖ + ‖z - y‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (w - z) (z - y)
    refine hann ⟨?_, ?_⟩ <;> linarith only [hz_lo, hz_hi, hwz, hmr1, hmr2, htri1, hzw, htri2]
  have hc₂ : 0 < c₂ := hc₁.trans hc₁₂
  set r₁ : ℝ := ‖x₁ - y‖
  set r₂ : ℝ := ‖x₂ - y‖
  have hr₁ : 0 < r₁ := lt_of_lt_of_le (by positivity) hx₁_lo
  have hr₂ : 0 < r₂ := lt_of_lt_of_le (by positivity) hx₂_lo
  set v₁ : EuclideanSpace ℝ ι := r₁⁻¹ • (x₁ - y)
  set v₂ : EuclideanSpace ℝ ι := r₂⁻¹ • (x₂ - y)
  have hv₁ : ‖v₁‖ = 1 := by
    simp only [v₁, r₁, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr₁)]
    exact inv_mul_cancel₀ hr₁.ne'
  have hv₂ : ‖v₂‖ = 1 := by
    simp only [v₂, r₂, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr₂)]
    exact inv_mul_cancel₀ hr₂.ne'
  have hx₁_eq : x₁ = y + r₁ • v₁ := by
    simp only [v₁, smul_smul, mul_inv_cancel₀ hr₁.ne', one_smul]; abel
  have hx₂_eq : x₂ = y + r₂ • v₂ := by
    simp only [v₂, smul_smul, mul_inv_cancel₀ hr₂.ne', one_smul]; abel
  set x₁' : EuclideanSpace ℝ ι := y + (c₂ * r) • v₁
  set x₂' : EuclideanSpace ℝ ι := y + (c₂ * r) • v₂
  -- Piece 1: radial chain from `x₂` to `x₂'`.
  let p₁ : Fin (N₁ + 1) → EuclideanSpace ℝ ι :=
    fun i ↦ y + (r₂ + (i : ℝ) / (N₁ : ℝ) * (c₂ * r - r₂)) • v₂
  have hp₁_0 : p₁ 0 = x₂ := by simp [p₁, hx₂_eq.symm]
  have hp₁_last : p₁ (Fin.last N₁) = x₂' := by
    simp only [p₁, x₂', Fin.val_last, div_self hN₁_pos.ne', one_mul]; ring_nf
  have hp₁_balls : ∀ i : Fin (N₁ + 1),
      ball (p₁ i) (16 * s * ρ) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) := fun i ↦ by
    set t := r₂ + (i : ℝ) / (N₁ : ℝ) * (c₂ * r - r₂)
    have hi0 : 0 ≤ (i : ℝ) / (N₁ : ℝ) := by positivity
    have hi1 : (i : ℝ) / (N₁ : ℝ) ≤ 1 :=
      (div_le_one hN₁_pos).2 (Nat.cast_le.2 (Nat.le_of_lt_succ i.2))
    have ht_lo : c₂ * r ≤ t := by nlinarith only [hx₂_lo, hi0, hi1]
    have ht_hi : t ≤ c₃ * r := by nlinarith only [hx₂_lo, hx₂_hi, hi0, hi1]
    have hnorm : ‖p₁ i - y‖ = t := by
      simp only [p₁, add_sub_cancel_left, norm_smul, hv₂, mul_one, Real.norm_eq_abs]
      exact abs_of_pos (lt_of_lt_of_le (by positivity) ht_lo)
    exact hball_ann (p₁ i) (hnorm ▸ ht_lo) (hnorm ▸ ht_hi)
  have hp₁_step : ∀ i : Fin N₁, dist (p₁ i.castSucc) (p₁ i.succ) < ρ := fun i ↦ by
    have hdiff : p₁ i.succ - p₁ i.castSucc = ((c₂ * r - r₂) / (N₁ : ℝ)) • v₂ := by
      simp only [p₁, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      module
    rw [dist_comm, dist_eq_norm, hdiff, norm_smul, hv₂, mul_one, Real.norm_eq_abs,
      abs_div, abs_of_pos hN₁_pos, abs_of_nonpos (sub_nonpos.2 hx₂_lo), neg_sub]
    have hnum : r₂ - c₂ * r ≤ (c₃ - c₂) * r := by linarith only [hx₂_hi]
    have hlt : (c₃ - c₂) / (N₁ : ℝ) < κ := (div_lt_comm₀ hN₁_pos hκ).2 hN₁_gt
    calc (r₂ - c₂ * r) / (N₁ : ℝ) ≤ (c₃ - c₂) * r / (N₁ : ℝ) :=
          div_le_div_of_nonneg_right hnum hN₁_pos.le
      _ = ((c₃ - c₂) / (N₁ : ℝ)) * r := by ring
      _ < κ * r := mul_lt_mul_of_pos_right hlt hr
  have hf_piece1 : f x₂' ≤ C ^ (N₁ + 1) * f x₂ :=
    hchain h ha hb hd hb_bound hd_bound hρ hdrift_ρ hu hu0 hf_cont huf hp₁_step hp₁_balls
      x₂ (hp₁_0 ▸ mem_ball_self hρ) x₂' (hp₁_last ▸ mem_ball_self hρ)
  -- Piece 2: great-circle arc chain from `x₂'` to `x₁'` on `S(y, c₂ * r)`.
  obtain ⟨e₂, θ, he₂, horth, hθ0, hθpi, hv₁_arc⟩ :=
    exists_orthonormal_plane_angle hcard hv₂ hv₁
  let p₂ : Fin (N₂ + 1) → EuclideanSpace ℝ ι := fun i ↦
    y + (c₂ * r) • (Real.cos ((i : ℝ) / (N₂ : ℝ) * θ) • v₂ +
      Real.sin ((i : ℝ) / (N₂ : ℝ) * θ) • e₂)
  have hp₂_0 : p₂ 0 = x₂' := by
    simp [p₂, x₂', Real.cos_zero, Real.sin_zero]
  have hp₂_last : p₂ (Fin.last N₂) = x₁' := by
    simp [p₂, x₁', hv₁_arc]
  have hp₂_balls : ∀ i : Fin (N₂ + 1),
      ball (p₂ i) (16 * s * ρ) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) := fun i ↦ by
    have hnorm : ‖p₂ i - y‖ = c₂ * r := by
      simp only [p₂, add_sub_cancel_left, norm_smul, norm_cos_smul_add_sin_smul hv₂ he₂ horth,
        mul_one, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < c₂ * r)]
    exact hball_ann (p₂ i) (by linarith only [hnorm]) (by nlinarith only [hnorm, hc₂₃, hr])
  have hp₂_step : ∀ i : Fin N₂, dist (p₂ i.castSucc) (p₂ i.succ) < ρ := fun i ↦ by
    set α₁ := (i : ℝ) / (N₂ : ℝ) * θ
    set α₂ := ((i : ℝ) + 1) / (N₂ : ℝ) * θ
    have hα_diff : α₂ - α₁ = θ / (N₂ : ℝ) := by simp only [α₁, α₂]; ring
    have hdiff : p₂ i.succ - p₂ i.castSucc =
        (c₂ * r) • ((Real.cos α₂ • v₂ + Real.sin α₂ • e₂) -
          (Real.cos α₁ • v₂ + Real.sin α₁ • e₂)) := by
      simp only [p₂, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, α₁, α₂]
      module
    rw [dist_comm, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < c₂ * r)]
    have hchord := norm_arc_chord_le hv₂ he₂ horth α₁ α₂
    rw [hα_diff, abs_of_nonneg (div_nonneg hθ0 hN₂_pos.le)] at hchord
    have hlt : Real.pi * c₂ / (N₂ : ℝ) < κ := (div_lt_comm₀ hN₂_pos hκ).2 hN₂_gt
    calc c₂ * r * ‖(Real.cos α₂ • v₂ + Real.sin α₂ • e₂) -
          (Real.cos α₁ • v₂ + Real.sin α₁ • e₂)‖
        ≤ c₂ * r * (θ / (N₂ : ℝ)) := mul_le_mul_of_nonneg_left hchord (by positivity)
      _ ≤ c₂ * r * (Real.pi / (N₂ : ℝ)) := by gcongr
      _ = (Real.pi * c₂ / (N₂ : ℝ)) * r := by ring
      _ < κ * r := mul_lt_mul_of_pos_right hlt hr
  have hf_piece2 : f x₁' ≤ C ^ (N₂ + 1) * f x₂' :=
    hchain h ha hb hd hb_bound hd_bound hρ hdrift_ρ hu hu0 hf_cont huf hp₂_step hp₂_balls
      x₂' (hp₂_0 ▸ mem_ball_self hρ) x₁' (hp₂_last ▸ mem_ball_self hρ)
  -- Piece 3: radial chain from `x₁'` to `x₁`.
  let p₃ : Fin (N₁ + 1) → EuclideanSpace ℝ ι :=
    fun i ↦ y + (c₂ * r + (i : ℝ) / (N₁ : ℝ) * (r₁ - c₂ * r)) • v₁
  have hp₃_0 : p₃ 0 = x₁' := by simp [p₃, x₁']
  have hp₃_last : p₃ (Fin.last N₁) = x₁ := by
    simp only [p₃, Fin.val_last, div_self hN₁_pos.ne', one_mul, add_sub_cancel]; exact hx₁_eq.symm
  have hp₃_balls : ∀ i : Fin (N₁ + 1),
      ball (p₃ i) (16 * s * ρ) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) := fun i ↦ by
    set t := c₂ * r + (i : ℝ) / (N₁ : ℝ) * (r₁ - c₂ * r)
    have hi0 : 0 ≤ (i : ℝ) / (N₁ : ℝ) := by positivity
    have hi1 : (i : ℝ) / (N₁ : ℝ) ≤ 1 :=
      (div_le_one hN₁_pos).2 (Nat.cast_le.2 (Nat.le_of_lt_succ i.2))
    have ht_lo : c₂ * r ≤ t := by nlinarith only [hx₁_lo, hi0, hi1]
    have ht_hi : t ≤ c₃ * r := by nlinarith only [hx₁_lo, hx₁_hi, hi0, hi1]
    have hnorm : ‖p₃ i - y‖ = t := by
      simp only [p₃, add_sub_cancel_left, norm_smul, hv₁, mul_one, Real.norm_eq_abs]
      exact abs_of_pos (lt_of_lt_of_le (by positivity) ht_lo)
    exact hball_ann (p₃ i) (hnorm ▸ ht_lo) (hnorm ▸ ht_hi)
  have hp₃_step : ∀ i : Fin N₁, dist (p₃ i.castSucc) (p₃ i.succ) < ρ := fun i ↦ by
    have hdiff : p₃ i.succ - p₃ i.castSucc = ((r₁ - c₂ * r) / (N₁ : ℝ)) • v₁ := by
      simp only [p₃, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      module
    rw [dist_comm, dist_eq_norm, hdiff, norm_smul, hv₁, mul_one, Real.norm_eq_abs,
      abs_div, abs_of_pos hN₁_pos, abs_of_nonneg (sub_nonneg.2 hx₁_lo)]
    have hnum : r₁ - c₂ * r ≤ (c₃ - c₂) * r := by linarith only [hx₁_hi]
    have hlt : (c₃ - c₂) / (N₁ : ℝ) < κ := (div_lt_comm₀ hN₁_pos hκ).2 hN₁_gt
    calc (r₁ - c₂ * r) / (N₁ : ℝ) ≤ (c₃ - c₂) * r / (N₁ : ℝ) :=
          div_le_div_of_nonneg_right hnum hN₁_pos.le
      _ = ((c₃ - c₂) / (N₁ : ℝ)) * r := by ring
      _ < κ * r := mul_lt_mul_of_pos_right hlt hr
  have hf_piece3 : f x₁ ≤ C ^ (N₁ + 1) * f x₁' :=
    hchain h ha hb hd hb_bound hd_bound hρ hdrift_ρ hu hu0 hf_cont huf hp₃_step hp₃_balls
      x₁' (hp₃_0 ▸ mem_ball_self hρ) x₁ (hp₃_last ▸ mem_ball_self hρ)
  calc f x₁ ≤ C ^ (N₁ + 1) * f x₁' := hf_piece3
    _ ≤ C ^ (N₁ + 1) * (C ^ (N₂ + 1) * f x₂') :=
          mul_le_mul_of_nonneg_left hf_piece2 (pow_nonneg hC.le _)
    _ ≤ C ^ (N₁ + 1) * (C ^ (N₂ + 1) * (C ^ (N₁ + 1) * f x₂)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hf_piece1 (pow_nonneg hC.le _)) (pow_nonneg hC.le _)
    _ = C ^ (N₁ + 1) * (C ^ (N₂ + 1) * C ^ (N₁ + 1)) * f x₂ := by ring

end FullHarnack

end EllipticPDE
