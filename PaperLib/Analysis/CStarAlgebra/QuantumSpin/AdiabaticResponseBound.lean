/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.QuantumSpin.AdiabaticSwitchingCalculus
public import PaperLib.Analysis.CStarAlgebra.QuantumSpin.MatrixExpDuhamel
public import PaperLib.Analysis.CStarAlgebra.QuantumSpin.StretchedLiebRobinson
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.Interaction

import PaperLib.Analysis.CStarAlgebra.QuantumSpin.UnitaryConjCommutator
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Superadiabatic NEASS Response Error Bound for Quantum Spin Systems

This module combines the adiabatic Duhamel trace bound, the volume-independent commutator bound for
unitary conjugations of time-evolved local observables, and the response Taylor truncation estimate
to prove the full adiabatic response error bound for superadiabatic NEASS paths on graphs of
polynomial volume growth under standard Lean axioms.

## Main results

* `PaperLib.QuantumSpin.inv_mul_rpow_neg_mul_pow_le`: scaling bound controlling
  `η⁻¹ * η ^ (-D / p) * ε ^ (N + 1)` by `ε ^ (n + 1)`.
* `PaperLib.QuantumSpin.inv_mul_rpow_neg_mul_rpow_le`: scaling bound controlling
  `η⁻¹ * η ^ (-D / p) * η ^ K` by `ε ^ (n + 1)`.
* `PaperLib.QuantumSpin.adiabatic_duhamel_interval_split_bound`: split of the adiabatic Duhamel
  trace error integral over `[-1, 0]` and `[0, t]`.
* `PaperLib.QuantumSpin.adiabatic_response_bound_of_superadiabatic`: uniform superadiabatic
  NEASS response error bound comparing the adiabatically evolved expectation value against the
  `n`-th order response polynomial.

## References

* J. Henheik and T. Wessel, *Response Theory for Locally Gapped Systems*,
  J. Stat. Phys. 193 (2026), no. 10, Article 151.
* S. Teufel, *Non-equilibrium almost-stationary states and linear response for gapped quantum
  systems*, Comm. Math. Phys. 373 (2020), 621–653.
* S. Bachmann, W. De Roeck, and M. Fraas, *The Adiabatic Theorem and Linear Response Theory for
  Extended Quantum Systems*, Comm. Math. Phys. 361 (2018), 997–1027.
-/

public section

noncomputable section

open Complex MeasureTheory NormedSpace QuantumSpin
open scoped Matrix Matrix.Norms.L2Operator

namespace PaperLib.QuantumSpin

/-! ### 1. Adiabatic Parameter Exponent Estimates -/

section ExponentEstimates

/-- Exponent estimate controlling the `ε ^ (N + 1)` switching-error term:
`η⁻¹ * η ^ (-D / p) * ε ^ (N + 1) ≤ ε ^ (n + 1)` when `ε ^ m ≤ η` and
`n + 1 + m * (1 + D / p) ≤ N + 1`. -/
theorem inv_mul_rpow_neg_mul_pow_le {n m D N : ℕ} {p ε η : ℝ} (hp : 0 < p)
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (hεη : ε ^ m ≤ η)
    (hN_deg : (n + 1 : ℝ) + (m : ℝ) * (1 + (D : ℝ) / p) ≤ (N : ℝ) + 1) :
    η⁻¹ * η ^ (-(D : ℝ) / p) * ε ^ (N + 1) ≤ ε ^ (n + 1) := by
  have hε_pos : 0 < ε := hε.1
  have hε_le1 : ε ≤ 1 := hε.2
  have hεm_pos : 0 < ε ^ m := pow_pos hε_pos m
  have hη_pos : 0 < η := hεm_pos.trans_le hεη
  let α : ℝ := 1 + (D : ℝ) / p
  have hα_nn : 0 ≤ α := by positivity
  have hη_lhs : η⁻¹ * η ^ (-(D : ℝ) / p) = η ^ (-α) := by
    rw [← Real.rpow_neg_one η, ← Real.rpow_add hη_pos]
    congr 1
    dsimp only [α]
    ring
  have hη_le : η ^ (-α) ≤ (ε ^ m) ^ (-α) := by
    rw [Real.rpow_neg hη_pos.le, Real.rpow_neg hεm_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hεm_pos α)
      (Real.rpow_le_rpow hεm_pos.le hεη hα_nn)
  have hεm_eq : (ε ^ m) ^ (-α) = ε ^ (-(m : ℝ) * α) := by
    rw [← Real.rpow_natCast ε m, ← Real.rpow_mul hε_pos.le]
    congr 1
    ring
  have hmul : (ε ^ m) ^ (-α) * ε ^ (N + 1) = ε ^ (((N : ℝ) + 1) - (m : ℝ) * α) := by
    rw [hεm_eq, ← Real.rpow_natCast ε (N + 1), ← Real.rpow_add hε_pos]
    congr 1
    push_cast
    ring
  have hexp_le : (n + 1 : ℝ) ≤ ((N : ℝ) + 1) - (m : ℝ) * α := by
    dsimp only [α] at *
    linarith
  have hpow_le : ε ^ (((N : ℝ) + 1) - (m : ℝ) * α) ≤ ε ^ (n + 1) := by
    calc ε ^ (((N : ℝ) + 1) - (m : ℝ) * α)
        ≤ ε ^ ((n + 1 : ℕ) : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le1 ?_
          push_cast
          exact hexp_le
      _ = ε ^ (n + 1) := Real.rpow_natCast ε (n + 1)
  calc η⁻¹ * η ^ (-(D : ℝ) / p) * ε ^ (N + 1)
      = η ^ (-α) * ε ^ (N + 1) := by rw [hη_lhs]
    _ ≤ (ε ^ m) ^ (-α) * ε ^ (N + 1) :=
        mul_le_mul_of_nonneg_right hη_le (pow_nonneg hε_pos.le _)
    _ = ε ^ (((N : ℝ) + 1) - (m : ℝ) * α) := hmul
    _ ≤ ε ^ (n + 1) := hpow_le

/-- Exponent estimate controlling the `η ^ K` adiabatic-error term:
`η⁻¹ * η ^ (-D / p) * η ^ K ≤ ε ^ (n + 1)` when `η ≤ ε ^ (1 / m)` and
`m * (n + 1) + (1 + D / p) ≤ K`. -/
theorem inv_mul_rpow_neg_mul_rpow_le {n m D K : ℕ} (hm : 1 ≤ m) {p ε η : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (hη_pos : 0 < η)
    (hη_ub : η ≤ ε ^ ((1 : ℝ) / (m : ℝ)))
    (hK_deg : (m : ℝ) * ((n : ℝ) + 1) + (1 + (D : ℝ) / p) ≤ (K : ℝ)) :
    η⁻¹ * η ^ (-(D : ℝ) / p) * η ^ K ≤ ε ^ (n + 1) := by
  have hη_le1 : η ≤ 1 :=
    hη_ub.trans (Real.rpow_le_one hε.1.le hε.2 (by positivity))
  have h_lhs : η⁻¹ * η ^ (-(D : ℝ) / p) * η ^ K = η ^ ((K : ℝ) - (1 + (D : ℝ) / p)) := by
    rw [← Real.rpow_neg_one η, ← Real.rpow_natCast η K, ← Real.rpow_add hη_pos,
      ← Real.rpow_add hη_pos]
    congr 1
    ring
  have h_exp : η ^ ((K : ℝ) - (1 + (D : ℝ) / p)) ≤ η ^ ((m : ℝ) * ((n : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_exponent_ge hη_pos hη_le1 (by linarith)
  have h_base :
      η ^ ((m : ℝ) * ((n : ℝ) + 1)) ≤ (ε ^ ((1 : ℝ) / (m : ℝ))) ^ ((m : ℝ) * ((n : ℝ) + 1)) :=
    Real.rpow_le_rpow hη_pos.le hη_ub (by positivity)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_rhs : (ε ^ ((1 : ℝ) / (m : ℝ))) ^ ((m : ℝ) * ((n : ℝ) + 1)) = ε ^ (n + 1) := by
    rw [← Real.rpow_mul hε.1.le]
    have hexp : (1 : ℝ) / (m : ℝ) * ((m : ℝ) * ((n : ℝ) + 1)) = ((n + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp [hm0]
    rw [hexp, Real.rpow_natCast]
  calc η⁻¹ * η ^ (-(D : ℝ) / p) * η ^ K
      = η ^ ((K : ℝ) - (1 + (D : ℝ) / p)) := h_lhs
    _ ≤ η ^ ((m : ℝ) * ((n : ℝ) + 1)) := h_exp
    _ ≤ (ε ^ ((1 : ℝ) / (m : ℝ))) ^ ((m : ℝ) * ((n : ℝ) + 1)) := h_base
    _ = ε ^ (n + 1) := h_rhs

private lemma one_add_mul_div_sub_div_le {v_H η t u : ℝ} (hvH : 0 ≤ v_H) (hη0 : 0 < η)
    (hη1 : η ≤ 1) (ht : 0 ≤ t) (hu1 : -1 ≤ u) :
    1 + v_H * (t / η - u / η) ≤ η⁻¹ * (1 + v_H) * (1 + t) := by
  have hη_inv : 1 ≤ η⁻¹ := (one_le_inv₀ hη0).mpr hη1
  have h1t : 1 ≤ 1 + t := le_add_of_nonneg_right ht
  have h1 : 1 ≤ η⁻¹ * (1 + t) := by
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ η⁻¹ * (1 + t) := mul_le_mul hη_inv h1t zero_le_one (inv_nonneg.mpr hη0.le)
  have h2 : v_H * (t / η - u / η) ≤ η⁻¹ * (v_H * (1 + t)) := by
    rw [show v_H * (t / η - u / η) = η⁻¹ * (v_H * (t - u)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hvH)
      (inv_nonneg.mpr hη0.le)
  calc 1 + v_H * (t / η - u / η)
      ≤ η⁻¹ * (1 + t) + η⁻¹ * (v_H * (1 + t)) := add_le_add h1 h2
    _ = η⁻¹ * (1 + v_H) * (1 + t) := by ring

end ExponentEstimates

/-! ### 2. Duhamel Integral Split over `[-1, 0]` and `[0, t]` -/

section DuhamelSplit

/-- Split of the adiabatic Duhamel trace error integral over `[-1, 0]` and `[0, t]` given
uniform commutator bounds `M₁` on `[-1, 0]` and `M₂` on `[0, t]`. -/
theorem adiabatic_duhamel_interval_split_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {H₀ V : Matrix ι ι ℂ} (hH₀ : H₀.IsHermitian) (hV : V.IsHermitian)
    {ε η : ℝ} (hη : 0 < η) {f : ℝ → ℝ} (hf_cont : Continuous f)
    {S S' R_rem : ℝ → Matrix ι ι ℂ} (hS_herm : ∀ u, (S u).IsHermitian)
    (hS_deriv : ∀ u, HasDerivAt S (S' u) u) (hS'_cont : Continuous S')
    (hS_neg1 : S (-1) = 0) (hR_cont : Continuous R_rem) {t : ℝ} (ht : 0 ≤ t)
    (O : Matrix ι ι ℂ) {M₁ M₂ : ℝ} :
    let H_base := fun u : ℝ => H₀ + (ε * f u) • V
    let H_s := fun u : ℝ => (η⁻¹ : ℝ) • H_base u
    let ρ₀ := spectralGroundProj hH₀
    let I_S := fun u : ℝ => ∫ τ in (0 : ℝ)..1,
      NormedSpace.exp (((-τ : ℂ) * Complex.I) • S u) * S' u *
        NormedSpace.exp (((τ : ℂ) * Complex.I) • S u)
    let R_exact := fun u : ℝ =>
      NormedSpace.exp (-Complex.I • S u) * H_base u * NormedSpace.exp (Complex.I • S u) +
        (η : ℂ) • I_S u
    let U_ad := timeDepUnitary H_s t (-1) * ρ₀ * (timeDepUnitary H_s t (-1))ᴴ
    let Pi_t := NormedSpace.exp (Complex.I • S t) * ρ₀ * NormedSpace.exp (-Complex.I • S t)
    (∀ u ∈ Set.Icc (-1 : ℝ) t, (R_exact u - R_rem u) * ρ₀ = ρ₀ * (R_exact u - R_rem u)) →
    (∀ u ∈ Set.Icc (-1 : ℝ) 0,
      ‖(NormedSpace.exp (-Complex.I • S u) * timeDepHeisenberg H_s t u O *
          NormedSpace.exp (Complex.I • S u)) * R_rem u -
        R_rem u * (NormedSpace.exp (-Complex.I • S u) * timeDepHeisenberg H_s t u O *
          NormedSpace.exp (Complex.I • S u))‖ ≤ M₁) →
    (∀ u ∈ Set.Icc (0 : ℝ) t,
      ‖(NormedSpace.exp (-Complex.I • S u) * timeDepHeisenberg H_s t u O *
          NormedSpace.exp (Complex.I • S u)) * R_rem u -
        R_rem u * (NormedSpace.exp (-Complex.I • S u) * timeDepHeisenberg H_s t u O *
          NormedSpace.exp (Complex.I • S u))‖ ≤ M₂) →
    ‖(O * U_ad).trace - (O * Pi_t).trace‖ ≤ η⁻¹ * (M₁ + t * M₂) := by
  intro H_base H_s ρ₀ I_S R_exact U_ad Pi_t hcomm hM1 hM2
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℝ _
  have hduh := adiabatic_duhamel_trace_bound hH₀ hV hη hf_cont hS_herm hS_deriv hS'_cont hS_neg1
    hR_cont (by linarith : (-1 : ℝ) ≤ t) O hcomm
  have hS_cont : Continuous S :=
    continuous_iff_continuousAt.2 fun u => (hS_deriv u).continuousAt
  have hH_base_cont : Continuous H_base :=
    continuous_const.add ((continuous_const.mul hf_cont).smul continuous_const)
  have hH_s_cont : Continuous H_s := hH_base_cont.const_smul η⁻¹
  have hU_cont : Continuous fun u => timeDepUnitary H_s t u := by
    have heq : (fun u => timeDepUnitary H_s t u) = fun u => (timeDepUnitary H_s u t)ᴴ :=
      funext fun u => (timeDepUnitary_conjTranspose H_s u t).symm
    rw [heq]
    exact (continuous_timeDepUnitary hH_s_cont t).matrix_conjTranspose
  have hHeis_cont : Continuous fun u => timeDepHeisenberg H_s t u O := by
    simp only [timeDepHeisenberg_def]
    exact (hU_cont.matrix_conjTranspose.mul continuous_const).mul hU_cont
  have hExp_neg : Continuous fun u => NormedSpace.exp (-Complex.I • S u) := by
    have heq : (fun u => NormedSpace.exp (-Complex.I • S u)) =
        fun u => NormedSpace.exp ((-Complex.I) • S u) := by
      funext u; rw [neg_smul]
    rw [heq]
    exact exp_continuous.comp (hS_cont.const_smul (-Complex.I))
  have hExp_pos : Continuous fun u => NormedSpace.exp (Complex.I • S u) :=
    exp_continuous.comp (hS_cont.const_smul Complex.I)
  let g : ℝ → ℝ := fun u =>
    ‖(NormedSpace.exp (-Complex.I • S u) * timeDepHeisenberg H_s t u O *
        NormedSpace.exp (Complex.I • S u)) * R_rem u -
      R_rem u * (NormedSpace.exp (-Complex.I • S u) * timeDepHeisenberg H_s t u O *
        NormedSpace.exp (Complex.I • S u))‖
  have hg_cont : Continuous g := by
    have hconj : Continuous fun u =>
        NormedSpace.exp (-Complex.I • S u) * timeDepHeisenberg H_s t u O *
          NormedSpace.exp (Complex.I • S u) :=
      (hExp_neg.mul hHeis_cont).mul hExp_pos
    exact ((hconj.mul hR_cont).sub (hR_cont.mul hconj)).norm
  have hsplit : ∫ u in (-1 : ℝ)..t, g u =
      (∫ u in (-1 : ℝ)..0, g u) + ∫ u in (0 : ℝ)..t, g u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-1) 0) (hg_cont.intervalIntegrable 0 t)).symm
  have hI1 : ∫ u in (-1 : ℝ)..0, g u ≤ M₁ := by
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 0)
      (hg_cont.intervalIntegrable (-1) 0) (intervalIntegrable_const (μ := volume)) hM1
    simpa [smul_eq_mul] using hmono
  have hI2 : ∫ u in (0 : ℝ)..t, g u ≤ t * M₂ := by
    have hmono := intervalIntegral.integral_mono_on ht
      (hg_cont.intervalIntegrable 0 t) (intervalIntegrable_const (μ := volume)) hM2
    simpa [sub_zero, smul_eq_mul] using hmono
  refine hduh.trans ?_
  change η⁻¹ * ∫ u in (-1 : ℝ)..t, g u ≤ η⁻¹ * (M₁ + t * M₂)
  rw [hsplit]
  exact mul_le_mul_of_nonneg_left (add_le_add hI1 hI2) (inv_nonneg.mpr hη.le)

end DuhamelSplit

/-! ### 3. Main Superadiabatic NEASS Response Error Bound -/

private lemma norm_sub_sub_le_of_split {a b c d : ℂ} {B₁ B₂ : ℝ}
    (h1 : ‖a - b‖ ≤ B₁) (h2 : ‖b - c - d‖ ≤ B₂) :
    ‖a - c - d‖ ≤ B₁ + B₂ := by
  have heq : a - c - d = (a - b) + (b - c - d) := by ring
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma rescaled_duhamel_bound
    {n m D N K : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D)
    {p b Cint C_comm C_R b_R p_R : ℝ}
    (hp0 : 0 < p) (hCcomm_pos : 0 < C_comm) (hCR : 0 ≤ C_R)
    (hN_deg : (n + 1 : ℝ) + (m : ℝ) * (1 + (D : ℝ) / p) ≤ (N : ℝ) + 1)
    (hK_deg : (m : ℝ) * ((n : ℝ) + 1) + (1 + (D : ℝ) / p) ≤ (K : ℝ))
    {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] [Nonempty S] (G : SimpleGraph L)
    (Φ₀ ΦV : TauCeti.QuantumSpin.Interaction ℂ L S)
    (hΦ₀ : sltInteractionNorm G b p Φ₀ ≤ Cint)
    (hΦV : sltInteractionNorm G b p ΦV ≤ Cint)
    {X : Finset L} (hX : X ⊆ Finset.univ) (hXne : X.Nonempty)
    (A : Matrix (X → S) (X → S) ℂ) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_ran : ∀ u : ℝ, f u ∈ Set.Icc (0 : ℝ) 1)
    {η : ℝ} (hη : η ∈ Set.Icc (ε ^ m) (ε ^ ((1 : ℝ) / (m : ℝ))))
    {t : ℝ} (ht : 0 ≤ t)
    {S_path S'_path R_rem : ℝ →
      Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ}
    {Φ_S Φ_R : ℝ → TauCeti.QuantumSpin.Interaction ℂ L S}
    (hS_herm : ∀ u : ℝ, (S_path u).IsHermitian)
    (hS_deriv : ∀ u : ℝ, HasDerivAt S_path (S'_path u) u)
    (hS'_cont : Continuous S'_path) (hS_neg1 : S_path (-1) = 0)
    (hR_cont : Continuous R_rem)
    (hS_eq : ∀ u : ℝ, S_path u = (Φ_S u).localHamiltonian Finset.univ)
    (hR_eq : ∀ u : ℝ, R_rem u = (Φ_R u).localHamiltonian Finset.univ)
    (hΦR_neg1 : ∀ u ∈ Set.Icc (-1 : ℝ) 0,
      sltInteractionNorm G b_R p_R (Φ_R u) ≤ C_R * (ε ^ (N + 1) + η ^ K))
    (hΦR_pos : ∀ u ∈ Set.Icc (0 : ℝ) t,
      sltInteractionNorm G b_R p_R (Φ_R u) ≤ C_R * ε ^ (N + 1))
    (v_H : ℝ) (hvH_pos : 0 < v_H)
    (hcomm_lr : ∀ (Φ_H : ℝ → TauCeti.QuantumSpin.Interaction ℂ L S),
      (∀ Z, Continuous fun s => Φ_H s Z) →
      ∀ {u' t' : ℝ}, u' ≤ t' →
      ∀ (W_H : Finset L → ℝ), (∀ Z, 0 ≤ W_H Z) →
      (∀ s ∈ Set.Icc u' t', ∀ Z, ‖Φ_H s Z‖ ≤ W_H Z) →
      (∀ x : L, ∑ Z ∈ Finset.univ.filter (fun Z : Finset L => x ∈ Z),
        W_H Z / stretchedExp b p (subsetDiam G Z) ≤ 2 * Cint) →
      ∀ u ∈ Set.Icc (-1 : ℝ) t,
      ‖NormedSpace.exp (-Complex.I • (Φ_S u).localHamiltonian Finset.univ) *
          timeDepHeisenberg (fun s => (Φ_H s).localHamiltonian Finset.univ) t' u'
            (TauCeti.QuantumSpin.inclusion hX A) *
          NormedSpace.exp (Complex.I • (Φ_S u).localHamiltonian Finset.univ) *
          (Φ_R u).localHamiltonian Finset.univ -
        (Φ_R u).localHamiltonian Finset.univ *
          (NormedSpace.exp (-Complex.I • (Φ_S u).localHamiltonian Finset.univ) *
            timeDepHeisenberg (fun s => (Φ_H s).localHamiltonian Finset.univ) t' u'
              (TauCeti.QuantumSpin.inclusion hX A) *
            NormedSpace.exp (Complex.I • (Φ_S u).localHamiltonian Finset.univ))‖ ≤
        C_comm * ‖A‖ * (X.card : ℝ) ^ 2 * (1 + v_H * (t' - u')) ^ ((D : ℝ) / p) *
          sltInteractionNorm G b_R p_R (Φ_R u))
    (hcomm :
      let H₀ := Φ₀.localHamiltonian Finset.univ
      let V := ΦV.localHamiltonian Finset.univ
      let hH₀ := Φ₀.isHermitian_localHamiltonian Finset.univ
      let ρ₀ := spectralGroundProj hH₀
      let I_S := fun u : ℝ => ∫ τ in (0 : ℝ)..1,
        NormedSpace.exp (((-τ : ℂ) * Complex.I) • S_path u) * S'_path u *
          NormedSpace.exp (((τ : ℂ) * Complex.I) • S_path u)
      let R_exact := fun u : ℝ =>
        NormedSpace.exp (-Complex.I • S_path u) * (H₀ + (ε * f u) • V) *
          NormedSpace.exp (Complex.I • S_path u) + (η : ℂ) • I_S u
      ∀ u ∈ Set.Icc (-1 : ℝ) t, (R_exact u - R_rem u) * ρ₀ = ρ₀ * (R_exact u - R_rem u)) :
    let H₀ := Φ₀.localHamiltonian Finset.univ
    let V := ΦV.localHamiltonian Finset.univ
    let hH₀ := Φ₀.isHermitian_localHamiltonian Finset.univ
    let ρ₀ := spectralGroundProj hH₀
    let H_s := fun u : ℝ => (η⁻¹ : ℝ) • (H₀ + (ε * f u) • V)
    let U_ad := QuantumSpin.timeDepUnitary H_s t (-1) * ρ₀ *
      (QuantumSpin.timeDepUnitary H_s t (-1))ᴴ
    let Pi_t := NormedSpace.exp (Complex.I • S_path t) * ρ₀ *
      NormedSpace.exp (-Complex.I • S_path t)
    ‖(TauCeti.QuantumSpin.inclusion hX A * U_ad).trace -
        (TauCeti.QuantumSpin.inclusion hX A * Pi_t).trace‖ ≤
      3 * C_comm * C_R * (1 + v_H) ^ ((D : ℝ) / p) * ε ^ (n + 1) * ‖A‖ *
        (X.card : ℝ) ^ ((3 + n) * D) * (1 + t) ^ (2 * (D : ℝ) / p + 1) := by
  intro H₀ V hH₀ ρ₀ H_s U_ad Pi_t
  have hV : V.IsHermitian := ΦV.isHermitian_localHamiltonian Finset.univ
  have hη_pos : 0 < η := (pow_pos hε.1 m).trans_le hη.1
  have hη_le1 : η ≤ 1 := hη.2.trans (Real.rpow_le_one hε.1.le hε.2 (by positivity))
  let H_base : ℝ → Matrix (↥(Finset.univ : Finset L) → S)
      (↥(Finset.univ : Finset L) → S) ℂ := fun u => H₀ + (ε * f u) • V
  have hH_base_cont : Continuous H_base :=
    continuous_const.add ((continuous_const.mul hf_cont).smul continuous_const)
  have hH_base_herm : ∀ u, (H_base u).IsHermitian := fun u =>
    hH₀.add (hV.smul (IsSelfAdjoint.all (ε * f u)))
  let Φ_H : ℝ → TauCeti.QuantumSpin.Interaction ℂ L S := fun r =>
    addInteraction Φ₀ (realSmulInteraction (ε * f (η * r)) ΦV)
  have hΦH_cont : ∀ Z, Continuous fun r => Φ_H r Z := fun Z => by
    simp only [Φ_H, addInteraction_apply, realSmulInteraction_apply]
    exact continuous_const.add
      ((continuous_const.mul (hf_cont.comp (continuous_const.mul continuous_id))).smul
        continuous_const)
  have hΦH_ham : ∀ r, (Φ_H r).localHamiltonian Finset.univ = H_base (η * r) := fun r => by
    simp only [Φ_H, H_base, H₀, V, localHamiltonian_addInteraction,
      localHamiltonian_realSmulInteraction]
  let W_H : Finset L → ℝ := fun Z => ‖Φ₀ Z‖ + ‖ΦV Z‖
  have hWH0 : ∀ Z, 0 ≤ W_H Z := fun Z => add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hΦHW : ∀ s : ℝ, ∀ Z, ‖Φ_H s Z‖ ≤ W_H Z := fun s Z => by
    simp only [Φ_H, addInteraction_apply, realSmulInteraction_apply, W_H]
    have hcoeff_nn : 0 ≤ ε * f (η * s) := mul_nonneg hε.1.le (hf_ran (η * s)).1
    have hcoeff_le : ε * f (η * s) ≤ 1 :=
      (mul_le_mul hε.2 (hf_ran (η * s)).2 (hf_ran (η * s)).1 zero_le_one).trans_eq (one_mul 1)
    have hsmul : ‖(ε * f (η * s)) • ΦV Z‖ ≤ ‖ΦV Z‖ := by
      rw [norm_smul, Real.norm_of_nonneg hcoeff_nn]
      exact mul_le_of_le_one_left (norm_nonneg _) hcoeff_le
    exact (norm_add_le _ _).trans (add_le_add_right hsmul _)
  have hWH_slt : ∀ x : L, ∑ Z ∈ Finset.univ.filter (fun Z : Finset L => x ∈ Z),
      W_H Z / stretchedExp b p (subsetDiam G Z) ≤ 2 * Cint := fun x => by
    simp only [W_H, add_div, Finset.sum_add_distrib]
    rw [← siteSltNorm_def, ← siteSltNorm_def]
    linarith [siteSltNorm_le_sltInteractionNorm G b p Φ₀ x,
      siteSltNorm_le_sltInteractionNorm G b p ΦV x]
  let O := TauCeti.QuantumSpin.inclusion hX A
  have hDp_nn : 0 ≤ (D : ℝ) / p := div_nonneg (Nat.cast_nonneg D) hp0.le
  have h1v_nn : 0 ≤ (1 + v_H) ^ ((D : ℝ) / p) := Real.rpow_nonneg (by linarith) _
  have h1t_ge1 : 1 ≤ 1 + t := le_add_of_nonneg_right ht
  have h1t_nn : 0 ≤ (1 + t) ^ ((D : ℝ) / p) := Real.rpow_nonneg (by linarith) _
  have hηr_nn : 0 ≤ η ^ (-(D : ℝ) / p) := Real.rpow_nonneg hη_pos.le _
  let B₀ : ℝ := C_comm * ‖A‖ * (X.card : ℝ) ^ 2 * (1 + v_H) ^ ((D : ℝ) / p) *
    (1 + t) ^ ((D : ℝ) / p) * η ^ (-(D : ℝ) / p)
  have hB₀_nn : 0 ≤ B₀ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCcomm_pos.le (norm_nonneg A))
      (sq_nonneg _)) h1v_nn) h1t_nn) hηr_nn
  have hcomm_u : ∀ u ∈ Set.Icc (-1 : ℝ) t,
      ‖(NormedSpace.exp (-Complex.I • S_path u) * timeDepHeisenberg H_s t u O *
          NormedSpace.exp (Complex.I • S_path u)) * R_rem u -
        R_rem u * (NormedSpace.exp (-Complex.I • S_path u) * timeDepHeisenberg H_s t u O *
          NormedSpace.exp (Complex.I • S_path u))‖ ≤
        B₀ * sltInteractionNorm G b_R p_R (Φ_R u) := fun u hu => by
    have hHeis : timeDepHeisenberg H_s t u O =
        timeDepHeisenberg (fun r => (Φ_H r).localHamiltonian Finset.univ) (t / η) (u / η) O := by
      calc timeDepHeisenberg H_s t u O
          = timeDepHeisenberg (fun r => H_base (η * r)) (t / η) (u / η) O :=
            timeDepHeisenberg_smul_eq_rescale H_base hH_base_cont hH_base_herm hη_pos t u O
        _ = timeDepHeisenberg (fun r => (Φ_H r).localHamiltonian Finset.univ) (t / η) (u / η)
              O := by
            congr 1; funext r; exact (hΦH_ham r).symm
    have hlr := hcomm_lr Φ_H hΦH_cont (div_le_div_of_nonneg_right hu.2 hη_pos.le)
      W_H hWH0 (fun s _ Z => hΦHW s Z) hWH_slt u hu
    rw [hHeis, hS_eq u, hR_eq u]
    have hcone : (1 + v_H * (t / η - u / η)) ^ ((D : ℝ) / p) ≤
        η ^ (-(D : ℝ) / p) * (1 + v_H) ^ ((D : ℝ) / p) * (1 + t) ^ ((D : ℝ) / p) := by
      have hlin := one_add_mul_div_sub_div_le hvH_pos.le hη_pos hη_le1 ht hu.1
      calc (1 + v_H * (t / η - u / η)) ^ ((D : ℝ) / p)
          ≤ (η⁻¹ * (1 + v_H) * (1 + t)) ^ ((D : ℝ) / p) :=
            Real.rpow_le_rpow (add_nonneg zero_le_one (mul_nonneg hvH_pos.le
              (sub_nonneg.mpr (div_le_div_of_nonneg_right hu.2 hη_pos.le)))) hlin hDp_nn
        _ = (η⁻¹ * (1 + v_H)) ^ ((D : ℝ) / p) * (1 + t) ^ ((D : ℝ) / p) :=
            Real.mul_rpow (mul_nonneg (inv_nonneg.mpr hη_pos.le) (by linarith)) (by linarith)
        _ = (η⁻¹) ^ ((D : ℝ) / p) * (1 + v_H) ^ ((D : ℝ) / p) * (1 + t) ^ ((D : ℝ) / p) := by
            rw [Real.mul_rpow (inv_nonneg.mpr hη_pos.le) (by linarith)]
        _ = η ^ (-(D : ℝ) / p) * (1 + v_H) ^ ((D : ℝ) / p) * (1 + t) ^ ((D : ℝ) / p) := by
            rw [Real.inv_rpow hη_pos.le, ← Real.rpow_neg hη_pos.le, neg_div]
    have hpref_nn : 0 ≤ C_comm * ‖A‖ * (X.card : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg hCcomm_pos.le (norm_nonneg A)) (sq_nonneg _)
    have hstep : C_comm * ‖A‖ * (X.card : ℝ) ^ 2 * (1 + v_H * (t / η - u / η)) ^ ((D : ℝ) / p) *
          sltInteractionNorm G b_R p_R (Φ_R u) ≤
        B₀ * sltInteractionNorm G b_R p_R (Φ_R u) := by
      have h1 := mul_le_mul_of_nonneg_left hcone hpref_nn
      have h2 := mul_le_mul_of_nonneg_right h1 (sltInteractionNorm_nonneg G b_R p_R (Φ_R u))
      exact h2.trans_eq (by dsimp only [B₀]; ring)
    exact hlr.trans hstep
  let M₁ : ℝ := B₀ * (C_R * (ε ^ (N + 1) + η ^ K))
  let M₂ : ℝ := B₀ * (C_R * ε ^ (N + 1))
  have hM1 : ∀ u ∈ Set.Icc (-1 : ℝ) 0,
      ‖(NormedSpace.exp (-Complex.I • S_path u) * timeDepHeisenberg H_s t u O *
          NormedSpace.exp (Complex.I • S_path u)) * R_rem u -
        R_rem u * (NormedSpace.exp (-Complex.I • S_path u) * timeDepHeisenberg H_s t u O *
          NormedSpace.exp (Complex.I • S_path u))‖ ≤ M₁ := fun u hu =>
    (hcomm_u u ⟨hu.1, hu.2.trans ht⟩).trans (mul_le_mul_of_nonneg_left (hΦR_neg1 u hu) hB₀_nn)
  have hM2 : ∀ u ∈ Set.Icc (0 : ℝ) t,
      ‖(NormedSpace.exp (-Complex.I • S_path u) * timeDepHeisenberg H_s t u O *
          NormedSpace.exp (Complex.I • S_path u)) * R_rem u -
        R_rem u * (NormedSpace.exp (-Complex.I • S_path u) * timeDepHeisenberg H_s t u O *
          NormedSpace.exp (Complex.I • S_path u))‖ ≤ M₂ := fun u hu =>
    (hcomm_u u ⟨(by linarith [hu.1] : (-1 : ℝ) ≤ u), hu.2⟩).trans
      (mul_le_mul_of_nonneg_left (hΦR_pos u hu) hB₀_nn)
  have hDuh := adiabatic_duhamel_interval_split_bound hH₀ hV hη_pos hf_cont hS_herm hS_deriv
    hS'_cont hS_neg1 hR_cont ht O (M₁ := M₁) (M₂ := M₂) hcomm hM1 hM2
  have hExp1 : η⁻¹ * η ^ (-(D : ℝ) / p) * ε ^ (N + 1) ≤ ε ^ (n + 1) :=
    inv_mul_rpow_neg_mul_pow_le hp0 hε hη.1 hN_deg
  have hExp2 : η⁻¹ * η ^ (-(D : ℝ) / p) * η ^ K ≤ ε ^ (n + 1) :=
    inv_mul_rpow_neg_mul_rpow_le hm hε hη_pos hη.2 hK_deg
  have h2Dp : 2 * (D : ℝ) / p = 2 * ((D : ℝ) / p) := mul_div_assoc 2 (D : ℝ) p
  have ht_pow1 : (1 + t) ^ ((D : ℝ) / p) ≤ (1 + t) ^ (2 * (D : ℝ) / p + 1) :=
    Real.rpow_le_rpow_of_exponent_le h1t_ge1 (by linarith)
  have ht_pow2 : (1 + t) ^ ((D : ℝ) / p) * t ≤ (1 + t) ^ (2 * (D : ℝ) / p + 1) := by
    calc (1 + t) ^ ((D : ℝ) / p) * t
        ≤ (1 + t) ^ ((D : ℝ) / p) * (1 + t) :=
          mul_le_mul_of_nonneg_left (by linarith) h1t_nn
      _ = (1 + t) ^ ((D : ℝ) / p) * (1 + t) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (1 + t) ^ ((D : ℝ) / p + 1) := (Real.rpow_add (by linarith : 0 < 1 + t) _ _).symm
      _ ≤ (1 + t) ^ (2 * (D : ℝ) / p + 1) :=
          Real.rpow_le_rpow_of_exponent_le h1t_ge1 (by linarith)
  have hX_ge1 : (1 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hXne.card_pos
  have hX2 : (X.card : ℝ) ^ 2 ≤ (X.card : ℝ) ^ ((3 + n) * D) :=
    pow_le_pow_right₀ hX_ge1 (by nlinarith)
  have hC_fac_nn : 0 ≤ C_comm * C_R * (1 + v_H) ^ ((D : ℝ) / p) :=
    mul_nonneg (mul_nonneg hCcomm_pos.le hCR) h1v_nn
  have hAX_nn : 0 ≤ ‖A‖ * (X.card : ℝ) ^ ((3 + n) * D) :=
    mul_nonneg (norm_nonneg A) (pow_nonneg (Nat.cast_nonneg _) _)
  have hsum_eps : η⁻¹ * η ^ (-(D : ℝ) / p) * (ε ^ (N + 1) + η ^ K) ≤ 2 * ε ^ (n + 1) := by
    rw [mul_add]
    exact (add_le_add hExp1 hExp2).trans_eq (two_mul _).symm
  have hM1_bd : η⁻¹ * M₁ ≤
      2 * C_comm * C_R * (1 + v_H) ^ ((D : ℝ) / p) * ε ^ (n + 1) * ‖A‖ *
        (X.card : ℝ) ^ ((3 + n) * D) * (1 + t) ^ (2 * (D : ℝ) / p + 1) := by
    have h1 : C_comm * C_R * (1 + v_H) ^ ((D : ℝ) / p) *
          (η⁻¹ * η ^ (-(D : ℝ) / p) * (ε ^ (N + 1) + η ^ K)) ≤
        2 * C_comm * C_R * (1 + v_H) ^ ((D : ℝ) / p) * ε ^ (n + 1) :=
      (mul_le_mul_of_nonneg_left hsum_eps hC_fac_nn).trans_eq (by ring)
    have h2 : ‖A‖ * (X.card : ℝ) ^ 2 ≤ ‖A‖ * (X.card : ℝ) ^ ((3 + n) * D) :=
      mul_le_mul_of_nonneg_left hX2 (norm_nonneg A)
    have h1_nn : 0 ≤ 2 * C_comm * C_R * (1 + v_H) ^ ((D : ℝ) / p) * ε ^ (n + 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCcomm_pos.le) hCR) h1v_nn)
        (pow_nonneg hε.1.le _)
    have h12 := mul_le_mul h1 h2 (mul_nonneg (norm_nonneg A) (sq_nonneg _)) h1_nn
    have h123 := mul_le_mul h12 ht_pow1 h1t_nn (mul_nonneg h1_nn hAX_nn)
    calc η⁻¹ * M₁
        = (C_comm * C_R * (1 + v_H) ^ ((D : ℝ) / p) *
            (η⁻¹ * η ^ (-(D : ℝ) / p) * (ε ^ (N + 1) + η ^ K))) *
            (‖A‖ * (X.card : ℝ) ^ 2) * (1 + t) ^ ((D : ℝ) / p) := by
          dsimp only [M₁, B₀]; ring
      _ ≤ (2 * C_comm * C_R * (1 + v_H) ^ ((D : ℝ) / p) * ε ^ (n + 1)) *
            (‖A‖ * (X.card : ℝ) ^ ((3 + n) * D)) * (1 + t) ^ (2 * (D : ℝ) / p + 1) := h123
      _ = 2 * C_comm * C_R * (1 + v_H) ^ ((D : ℝ) / p) * ε ^ (n + 1) * ‖A‖ *
            (X.card : ℝ) ^ ((3 + n) * D) * (1 + t) ^ (2 * (D : ℝ) / p + 1) := by ring
  have hM2_bd : η⁻¹ * (t * M₂) ≤
      C_comm * C_R * (1 + v_H) ^ ((D : ℝ) / p) * ε ^ (n + 1) * ‖A‖ *
        (X.card : ℝ) ^ ((3 + n) * D) * (1 + t) ^ (2 * (D : ℝ) / p + 1) := by
    have h1 : C_comm * C_R * (1 + v_H) ^ ((D : ℝ) / p) *
          (η⁻¹ * η ^ (-(D : ℝ) / p) * ε ^ (N + 1)) ≤
        C_comm * C_R * (1 + v_H) ^ ((D : ℝ) / p) * ε ^ (n + 1) :=
      mul_le_mul_of_nonneg_left hExp1 hC_fac_nn
    have h2 : ‖A‖ * (X.card : ℝ) ^ 2 ≤ ‖A‖ * (X.card : ℝ) ^ ((3 + n) * D) :=
      mul_le_mul_of_nonneg_left hX2 (norm_nonneg A)
    have h1_nn : 0 ≤ C_comm * C_R * (1 + v_H) ^ ((D : ℝ) / p) * ε ^ (n + 1) :=
      mul_nonneg hC_fac_nn (pow_nonneg hε.1.le _)
    have h12 := mul_le_mul h1 h2 (mul_nonneg (norm_nonneg A) (sq_nonneg _)) h1_nn
    have h123 := mul_le_mul h12 ht_pow2 (mul_nonneg h1t_nn ht) (mul_nonneg h1_nn hAX_nn)
    calc η⁻¹ * (t * M₂)
        = (C_comm * C_R * (1 + v_H) ^ ((D : ℝ) / p) *
            (η⁻¹ * η ^ (-(D : ℝ) / p) * ε ^ (N + 1))) *
            (‖A‖ * (X.card : ℝ) ^ 2) * ((1 + t) ^ ((D : ℝ) / p) * t) := by
          dsimp only [M₂, B₀]; ring
      _ ≤ (C_comm * C_R * (1 + v_H) ^ ((D : ℝ) / p) * ε ^ (n + 1)) *
            (‖A‖ * (X.card : ℝ) ^ ((3 + n) * D)) * (1 + t) ^ (2 * (D : ℝ) / p + 1) := h123
      _ = C_comm * C_R * (1 + v_H) ^ ((D : ℝ) / p) * ε ^ (n + 1) * ‖A‖ *
            (X.card : ℝ) ^ ((3 + n) * D) * (1 + t) ^ (2 * (D : ℝ) / p + 1) := by ring
  calc ‖(O * U_ad).trace - (O * Pi_t).trace‖
      ≤ η⁻¹ * (M₁ + t * M₂) := hDuh
    _ = η⁻¹ * M₁ + η⁻¹ * (t * M₂) := mul_add _ _ _
    _ ≤ _ := (add_le_add hM1_bd hM2_bd).trans_eq (by ring)

/-- **Adiabatic response error bound for superadiabatic NEASS paths**: compares the expectation
value of a local observable `A` supported on `X` in the adiabatically evolved state `U_ad`
against the `n`-th order NEASS response polynomial around `ρ₀ = spectralGroundProj hH₀`. -/
theorem adiabatic_response_bound_of_superadiabatic.{u, v}
    {n m D N K : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (hm : 1 ≤ m) (hD : 1 ≤ D)
    {p' p b Cvol Cint C_S C_A C_R b_R p_R : ℝ}
    (hp' : 0 < p') (hp'p : p' < p) (hp1 : p ≤ 1) (hb : 0 < b)
    (hCvol : 0 ≤ Cvol) (hCint : 0 < Cint)
    (hCS : 0 < C_S) (hCA : 0 ≤ C_A) (hCR : 0 ≤ C_R) (hbR : 0 < b_R) (hpR : 0 < p_R)
    (hN_deg : (n + 1 : ℝ) + (m : ℝ) * (1 + (D : ℝ) / p) ≤ (N : ℝ) + 1)
    (hK_deg : (m : ℝ) * ((n : ℝ) + 1) + (1 + (D : ℝ) / p) ≤ (K : ℝ)) :
    ∃ C > 0,
      ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L] [Nonempty L]
        [Fintype S] [DecidableEq S] [Nonempty S] (G : SimpleGraph L),
        G.Connected → IsVolumeGrowthGraph G D Cvol →
        ∀ (Φ₀ ΦV : TauCeti.QuantumSpin.Interaction ℂ L S),
          sltInteractionNorm G b p Φ₀ ≤ Cint → sltInteractionNorm G b p ΦV ≤ Cint →
          ∀ (Φ_gen : Fin N → TauCeti.QuantumSpin.Interaction ℂ L S),
            (∀ μ : Fin N, sltInteractionNorm G 1 p' (Φ_gen μ) ≤ C_A) →
            ∀ {X : Finset L} (hX : X ⊆ Finset.univ), X.Nonempty →
              ∀ (A : Matrix (X → S) (X → S) ℂ) (ε : ℝ), ε ∈ Set.Ioc (0 : ℝ) 1 →
                ∀ (f : ℝ → ℝ), Continuous f → (∀ u : ℝ, f u ∈ Set.Icc (0 : ℝ) 1) →
                  ∀ (η : ℝ), η ∈ Set.Icc (ε ^ m) (ε ^ ((1 : ℝ) / (m : ℝ))) →
                    ∀ (t : ℝ), 0 ≤ t →
                      ∀ (S_path S'_path R_rem : ℝ →
                          Matrix (↥(Finset.univ : Finset L) → S)
                            (↥(Finset.univ : Finset L) → S) ℂ)
                        (Φ_S Φ_R : ℝ → TauCeti.QuantumSpin.Interaction ℂ L S),
                        (∀ u : ℝ, (S_path u).IsHermitian) →
                        (∀ u : ℝ, HasDerivAt S_path (S'_path u) u) →
                        Continuous S'_path →
                        S_path (-1) = 0 →
                        Continuous R_rem →
                        S_path t = ∑ μ : Fin N, (ε ^ ((μ : ℕ) + 1) : ℂ) •
                          (Φ_gen μ).localHamiltonian Finset.univ →
                        (let H₀ := Φ₀.localHamiltonian Finset.univ
                         let V := ΦV.localHamiltonian Finset.univ
                         let hH₀ := Φ₀.isHermitian_localHamiltonian Finset.univ
                         let ρ₀ := spectralGroundProj hH₀
                         let I_S := fun u : ℝ => ∫ τ in (0 : ℝ)..1,
                           NormedSpace.exp (((-τ : ℂ) * Complex.I) • S_path u) * S'_path u *
                             NormedSpace.exp (((τ : ℂ) * Complex.I) • S_path u)
                         let R_exact := fun u : ℝ =>
                           NormedSpace.exp (-Complex.I • S_path u) *
                             (H₀ + (ε * f u) • V) * NormedSpace.exp (Complex.I • S_path u) +
                             (η : ℂ) • I_S u
                         ∀ u ∈ Set.Icc (-1 : ℝ) t,
                           (R_exact u - R_rem u) * ρ₀ = ρ₀ * (R_exact u - R_rem u)) →
                        (∀ u : ℝ, S_path u = (Φ_S u).localHamiltonian Finset.univ) →
                        (∀ u ∈ Set.Icc (-1 : ℝ) t,
                          sltInteractionNorm G 1 p' (Φ_S u) ≤ C_S) →
                        (∀ u : ℝ, R_rem u = (Φ_R u).localHamiltonian Finset.univ) →
                        (∀ u ∈ Set.Icc (-1 : ℝ) 0,
                          sltInteractionNorm G b_R p_R (Φ_R u) ≤ C_R * (ε ^ (N + 1) + η ^ K)) →
                        (∀ u ∈ Set.Icc (0 : ℝ) t,
                          sltInteractionNorm G b_R p_R (Φ_R u) ≤ C_R * ε ^ (N + 1)) →
                        let H₀ := Φ₀.localHamiltonian Finset.univ
                        let V := ΦV.localHamiltonian Finset.univ
                        let hH₀ := Φ₀.isHermitian_localHamiltonian Finset.univ
                        let ρ₀ := spectralGroundProj hH₀
                        let H_s := fun u : ℝ => (η⁻¹ : ℝ) • (H₀ + (ε * f u) • V)
                        let U_ad := QuantumSpin.timeDepUnitary H_s t (-1) * ρ₀ *
                          (QuantumSpin.timeDepUnitary H_s t (-1))ᴴ
                        ‖(TauCeti.QuantumSpin.inclusion hX A * U_ad).trace -
                          (TauCeti.QuantumSpin.inclusion hX A * ρ₀).trace -
                          ∑ j ∈ Finset.Icc 1 n, (ε ^ j : ℂ) *
                            ((∑ r ∈ Finset.Icc 1 j, ((-Complex.I) ^ r / (r.factorial : ℂ)) •
                              ∑ μ ∈ (Fintype.piFinset fun _ : Fin r =>
                                  (Finset.univ : Finset (Fin n))).filter
                                  (fun μ => ∑ l : Fin r, ((μ l : ℕ) + 1) = j),
                                iterCommMat (fun l => (Φ_gen ⟨(μ l : ℕ),
                                  lt_of_lt_of_le (μ l).isLt hnN⟩).localHamiltonian
                                  Finset.univ) (TauCeti.QuantumSpin.inclusion hX A)) *
                              ρ₀).trace‖ ≤
                          C * ε ^ (n + 1) * ‖A‖ * (X.card : ℝ) ^ ((3 + n) * D) *
                            (1 + t) ^ (2 * (D : ℝ) / p + 1) := by
  obtain ⟨C_tay, hCtay_pos, hCtay⟩ :=
    norm_trace_exp_conj_sub_response_poly_le.{u, v} (D := D) hn hnN hCvol zero_lt_one hp' hCA
  have hp0 : 0 < p := hp'.trans hp'p
  have hp'1 : p' ≤ 1 := hp'p.le.trans hp1
  obtain ⟨C_comm, hCcomm_pos, hCcomm⟩ :=
    norm_comm_unitaryConj_timeDepHeisenberg_interaction_le.{u, v} (D := D) hCvol hb hp0 hp1
      (by positivity : 0 < 2 * Cint) zero_lt_one hp' hp'1 hCS hbR hpR
  let v_H : ℝ := QuantumSpin.stretchedExpVelocity D Cvol b (b / 2) p p (2 * Cint)
  have hvH_pos : 0 < v_H :=
    QuantumSpin.stretchedExpVelocity_pos hCvol hb (Or.inr (half_lt_self hb)) (by positivity)
  let C : ℝ := C_tay + 3 * C_comm * C_R * (1 + v_H) ^ ((D : ℝ) / p)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {L S} _ _ _ _ _ _ G hG hvol Φ₀ ΦV hΦ₀ hΦV Φ_gen hΦ_gen {X} hX hXne
      A ε hε f hf_cont hf_ran η hη t ht S_path S'_path R_rem Φ_S Φ_R hS_herm hS_deriv hS'_cont
      hS_neg1 hR_cont hS_path_t hcomm hS_eq hΦS_bound hR_eq hΦR_neg1 hΦR_pos => ?_⟩
  intro H₀ V hH₀ ρ₀ H_s U_ad
  have hcomm_lr : ∀ (Φ_H : ℝ → TauCeti.QuantumSpin.Interaction ℂ L S),
      (∀ Z, Continuous fun s => Φ_H s Z) →
      ∀ {u' t' : ℝ}, u' ≤ t' →
      ∀ (W_H : Finset L → ℝ), (∀ Z, 0 ≤ W_H Z) →
      (∀ s ∈ Set.Icc u' t', ∀ Z, ‖Φ_H s Z‖ ≤ W_H Z) →
      (∀ x : L, ∑ Z ∈ Finset.univ.filter (fun Z : Finset L => x ∈ Z),
        W_H Z / stretchedExp b p (subsetDiam G Z) ≤ 2 * Cint) →
      ∀ u ∈ Set.Icc (-1 : ℝ) t,
      ‖NormedSpace.exp (-Complex.I • (Φ_S u).localHamiltonian Finset.univ) *
          timeDepHeisenberg (fun s => (Φ_H s).localHamiltonian Finset.univ) t' u'
            (TauCeti.QuantumSpin.inclusion hX A) *
          NormedSpace.exp (Complex.I • (Φ_S u).localHamiltonian Finset.univ) *
          (Φ_R u).localHamiltonian Finset.univ -
        (Φ_R u).localHamiltonian Finset.univ *
          (NormedSpace.exp (-Complex.I • (Φ_S u).localHamiltonian Finset.univ) *
            timeDepHeisenberg (fun s => (Φ_H s).localHamiltonian Finset.univ) t' u'
              (TauCeti.QuantumSpin.inclusion hX A) *
            NormedSpace.exp (Complex.I • (Φ_S u).localHamiltonian Finset.univ))‖ ≤
        C_comm * ‖A‖ * (X.card : ℝ) ^ 2 * (1 + v_H * (t' - u')) ^ ((D : ℝ) / p) *
          sltInteractionNorm G b_R p_R (Φ_R u) :=
    fun Φ_H hΦH {u' t'} hut W_H hWH0 hΦW hWH_slt u hu =>
      hCcomm G hG hvol Φ_H hΦH hut W_H hWH0 hΦW hWH_slt (Φ_S u) (Φ_R u)
        (hΦS_bound u hu) hX A
  have hDuh_bd := rescaled_duhamel_bound hm hD hp0 hCcomm_pos hCR hN_deg hK_deg G Φ₀ ΦV
    hΦ₀ hΦV hX hXne A hε hf_cont hf_ran hη ht hS_herm hS_deriv hS'_cont hS_neg1 hR_cont hS_eq
    hR_eq hΦR_neg1 hΦR_pos v_H hvH_pos hcomm_lr hcomm
  have hTay := hCtay G hG hvol Φ_gen hΦ_gen hH₀ ε hε hX hXne A
  dsimp only at hTay
  have hX_ge1 : (1 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hXne.card_pos
  have hXn1 : (X.card : ℝ) ^ (n + 1) ≤ (X.card : ℝ) ^ ((3 + n) * D) :=
    pow_le_pow_right₀ hX_ge1 (by nlinarith)
  have h1t_pow : 1 ≤ (1 + t) ^ (2 * (D : ℝ) / p + 1) :=
    Real.one_le_rpow (le_add_of_nonneg_right ht) (by positivity)
  have hTay_scale : C_tay * ε ^ (n + 1) * ‖A‖ * (X.card : ℝ) ^ (n + 1) ≤
      C_tay * ε ^ (n + 1) * ‖A‖ * (X.card : ℝ) ^ ((3 + n) * D) *
        (1 + t) ^ (2 * (D : ℝ) / p + 1) := by
    have hpre_nn : 0 ≤ C_tay * ε ^ (n + 1) * ‖A‖ :=
      mul_nonneg (mul_nonneg hCtay_pos.le (pow_nonneg hε.1.le _)) (norm_nonneg A)
    have h1 := mul_le_mul_of_nonneg_left hXn1 hpre_nn
    have h2 := mul_le_mul h1 h1t_pow zero_le_one
      (mul_nonneg hpre_nn (pow_nonneg (Nat.cast_nonneg _) _))
    simpa only [mul_one] using h2
  have hTay_bd := hTay.trans hTay_scale
  rw [← hS_path_t] at hTay_bd
  refine (norm_sub_sub_le_of_split hDuh_bd hTay_bd).trans_eq ?_
  dsimp only [C]
  ring

end PaperLib.QuantumSpin

end
