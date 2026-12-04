/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.EscapeRate.PuncturedTransfer

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Spectral Gap and Scale-`n` Punctured Contraction for Markov Shifts

Building on `PaperLib.Dynamics.EscapeRate.PuncturedTransfer`, this module establishes the
normalized transfer spectral gap, return-intersection cylinder bounds, punctured `L^1` mean-zero
integral estimates, scale-`n` punctured operator contraction, and completeness/closedness of
scale-`n` Hölder balls on finite-alphabet one-sided Markov shifts under standard Lean axioms:

## Main results

1. **Normalized transfer linearity, spectral gap, and kernel intersections**:
   - `PaperLib.Dynamics.normalizedTransferOp_iterate_add`,
     `PaperLib.Dynamics.normalizedTransferOp_iterate_smul`,
     `PaperLib.Dynamics.normalizedTransferOp_iterate_sub`: linearity of iterated normalized
     transfer.
   - `PaperLib.Dynamics.IsRuelleGibbsEquilibrium.exists_normalizedTransferOp_spectral_gap`:
     exponential sup-norm decay of `(normalizedTransferOp T ψ lam h)^[k] w` on `ker(ν)` for
     Hölder `w`.
   - `PaperLib.Dynamics.IsRuelleGibbsEquilibrium.measureReal_inter_preimage_shift_le`: uniform
     `r`-step return-intersection bound inside prefix cylinders.
   - `IsRuelleGibbsEquilibrium.abs_integral_puncturedTransferOp_iterate_le_of_integral_zero`
     (in `PaperLib.Dynamics`): `L^1` integral perturbation bound for mean-zero Hölder observables.

2. **Scale-`n` punctured contraction, completeness, and limit-preservation corollaries**:
   - `PaperLib.Dynamics.IsRuelleGibbsEquilibrium.punctured_iterate_scaleNorm_contraction`:
     contraction of `(puncturedTransferOp T ψ lam h H_set)^[3 * n + j]` on `ker(ν)` in
     `scaleNorm ρ n`.
   - `PaperLib.Dynamics.isOneSidedHolder_and_scaleNorm_le_of_tendsto`,
     `PaperLib.Dynamics.exists_holder_of_cauchy_scaleNorm`: pointwise closedness and
     geometric-Cauchy completeness of `{u | IsOneSidedHolder ρ u ∧ scaleNorm ρ n u ≤ R}` with
     arbitrary contraction factor `q ∈ [0, 1)` and step constant `C`.
   - `PaperLib.Dynamics.tendsto_integral_of_isOneSidedHolder_of_uniform`,
     `PaperLib.Dynamics.integral_eq_of_isOneSidedHolder_of_uniform`,
     `PaperLib.Dynamics.integral_eq_of_isOneSidedHolder_of_geom_bound`,
     `PaperLib.Dynamics.tendsto_apply_of_geom_bound`,
     `PaperLib.Dynamics.le_apply_of_geom_bound`,
     `PaperLib.Dynamics.apply_le_of_geom_bound`: uniform-limit preservation of integrals and
     pointwise bounds `c ≤ u` / `u ≤ c`.

## References

* R. Bowen, *Equilibrium States and the Ergodic Theory of Anosov Diffeomorphisms* (1975),
  Lecture Notes in Mathematics 470, Springer-Verlag, doi:10.1007/bfb0081279.
* G. Keller, *Equilibrium States in Ergodic Theory* (1998), London Mathematical Society Student
  Texts 42, Cambridge University Press, doi:10.1017/cbo9781107359987.
* G. Keller and C. Liverani, *Rare Events, Escape Rates and Quasistationarity: Some Exact
  Formulae* (2009), Journal of Statistical Physics 135, 519–534,
  doi:10.1007/s10955-009-9747-8.
* A. Ferguson and M. Pollicott, *Escape rates for Gibbs measures* (2012), Ergodic Theory and
  Dynamical Systems 32, 961–988, doi:10.1017/s0143385711000058.
-/

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace PaperLib.Dynamics

open _root_.Dynamics

section TransferLinearity

variable {β : Type*} [Fintype β]
  {T : β → β → Prop} {ψ h : OneSidedMarkovSpace T → ℝ} {lam : ℝ}

/-- Additivity of the `k`-th iterate of `normalizedTransferOp`. -/
public lemma normalizedTransferOp_iterate_add (hh_ne : ∀ x, h x ≠ 0)
    (f₁ f₂ : OneSidedMarkovSpace T → ℝ) (k : ℕ) (x : OneSidedMarkovSpace T) :
    (normalizedTransferOp T ψ lam h)^[k] (f₁ + f₂) x =
      (normalizedTransferOp T ψ lam h)^[k] f₁ x +
        (normalizedTransferOp T ψ lam h)^[k] f₂ x := by
  simp_rw [normalizedTransferOp_iterate_eq_sftBranchTransferOp hh_ne]
  exact sftBranchTransferOp_iterate_add T _ f₁ f₂ k x

/-- Scalar homogeneity of the `k`-th iterate of `normalizedTransferOp`. -/
public lemma normalizedTransferOp_iterate_smul (hh_ne : ∀ x, h x ≠ 0)
    (c : ℝ) (f : OneSidedMarkovSpace T → ℝ) (k : ℕ) (x : OneSidedMarkovSpace T) :
    (normalizedTransferOp T ψ lam h)^[k] (c • f) x =
      c * (normalizedTransferOp T ψ lam h)^[k] f x := by
  simp_rw [normalizedTransferOp_iterate_eq_sftBranchTransferOp hh_ne]
  exact sftBranchTransferOp_iterate_smul T _ c f k x

/-- Subtraction linearity of the `k`-th iterate of `normalizedTransferOp`. -/
public lemma normalizedTransferOp_iterate_sub (hh_ne : ∀ x, h x ≠ 0)
    (f₁ f₂ : OneSidedMarkovSpace T → ℝ) (k : ℕ) (x : OneSidedMarkovSpace T) :
    (normalizedTransferOp T ψ lam h)^[k] (f₁ - f₂) x =
      (normalizedTransferOp T ψ lam h)^[k] f₁ x -
        (normalizedTransferOp T ψ lam h)^[k] f₂ x := by
  simp_rw [normalizedTransferOp_iterate_eq_sftBranchTransferOp hh_ne]
  exact sftBranchTransferOp_iterate_sub T _ f₁ f₂ k x

end TransferLinearity

section SpectralGapAndKernelIntersections

variable {β : Type*} [Fintype β] [MeasurableSpace β] [TopologicalSpace β]
  [MeasurableSingletonClass β]
  {T : β → β → Prop} {ρ lam : ℝ} {ψ h : OneSidedMarkovSpace T → ℝ}
  {m ν : Measure (OneSidedMarkovSpace T)} {νHat : Measure (TwoSidedMarkovSpace T)}

namespace IsRuelleGibbsEquilibrium

/-- Exponential sup-norm spectral gap of `normalizedTransferOp T ψ lam h` on mean-zero one-sided
`ρ`-Hölder observables under `ν`. -/
public theorem exists_normalizedTransferOp_spectral_gap
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat) :
    ∃ C_rg ≥ 0, ∃ θ_rg ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {w : OneSidedMarkovSpace T → ℝ}, IsOneSidedHolder ρ w → ∫ x, w x ∂ν = 0 →
        ∀ k : ℕ, oneSidedSupNorm ((normalizedTransferOp T ψ lam h)^[k] w) ≤
            C_rg * θ_rg ^ k * oneSidedHolderNorm ρ w ∧
          ∀ x : OneSidedMarkovSpace T,
            |(normalizedTransferOp T ψ lam h)^[k] w x| ≤
              C_rg * θ_rg ^ k * oneSidedHolderNorm ρ w := by
  obtain ⟨c_h, hc_h, hlo_h⟩ :=
    exists_pos_le_of_isOneSidedHolder H.isOneSidedHolder_eigenfunc H.rho_lt_one H.eigenfunc_pos
  obtain ⟨C, hC0, θ, hθ, hgap⟩ := H.spectral_gap
  let C_rg := c_h⁻¹ * C * oneSidedHolderNorm ρ h
  have hC_rg : 0 ≤ C_rg :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr hc_h.le) hC0) (oneSidedHolderNorm_nonneg H.rho_pos h)
  refine ⟨C_rg, hC_rg, θ, hθ, fun {w} hw hw_int k ↦ ?_⟩
  let D : OneSidedMarkovSpace T → ℝ := fun z ↦
    lam⁻¹ ^ k * (sftTransferOp T ψ)^[k] (h * w) z - (∫ y, (h * w) y ∂m) * h z
  have hD_norm : oneSidedHolderNorm ρ D ≤
      C * θ ^ k * oneSidedHolderNorm ρ h * oneSidedHolderNorm ρ w := by
    calc oneSidedHolderNorm ρ D
        ≤ C * θ ^ k * oneSidedHolderNorm ρ (h * w) :=
          hgap (h * w) (H.isOneSidedHolder_eigenfunc.mul hw) k
      _ ≤ C * θ ^ k * (oneSidedHolderNorm ρ h * oneSidedHolderNorm ρ w) :=
          mul_le_mul_of_nonneg_left
            (oneSidedHolderNorm_mul_le H.isOneSidedHolder_eigenfunc hw)
            (mul_nonneg hC0 (pow_nonneg hθ.1.le k))
      _ = C * θ ^ k * oneSidedHolderNorm ρ h * oneSidedHolderNorm ρ w := by ring
  have hint_m : ∫ y, (h * w) y ∂m = 0 := by
    simpa [Pi.mul_apply, H.integral_nu_eq w] using hw_int
  have hLw_eq (z : OneSidedMarkovSpace T) :
      (normalizedTransferOp T ψ lam h)^[k] w z = (h z)⁻¹ * D z := by
    dsimp [D, Pi.mul_apply]
    change (normalizedTransferOp T ψ lam h)^[k] w z =
      (h z)⁻¹ * (lam⁻¹ ^ k * (sftTransferOp T ψ)^[k] (h * w) z - (∫ y, (h * w) y ∂m) * h z)
    rw [hint_m, zero_mul, sub_zero,
      normalizedTransferOp_iterate_eq (fun y ↦ (H.eigenfunc_pos y).ne')]
    have hz := (H.eigenfunc_pos z).ne'
    change lam⁻¹ ^ k * (h z)⁻¹ * (sftTransferOp T ψ)^[k] (fun y ↦ h y * w y) z = _
    field_simp [hz]
    rfl
  have hD_bdd : BddAbove (Set.range fun z ↦ |D z|) := by
    refine ⟨oneSidedSupNorm h * oneSidedSupNorm w, ?_⟩
    rintro _ ⟨z, rfl⟩
    dsimp only
    have h1 : D z = h z * (normalizedTransferOp T ψ lam h)^[k] w z := by
      rw [hLw_eq z, ← mul_assoc, mul_inv_cancel₀ (H.eigenfunc_pos z).ne', one_mul]
    rw [h1, abs_mul]
    exact mul_le_mul (abs_apply_le_oneSidedSupNorm H.isOneSidedHolder_eigenfunc z)
      (H.abs_normalizedTransferOp_iterate_le (abs_apply_le_oneSidedSupNorm hw) k z)
      (abs_nonneg _) (oneSidedSupNorm_nonneg h)
  have hpt (z : OneSidedMarkovSpace T) :
      |(normalizedTransferOp T ψ lam h)^[k] w z| ≤ C_rg * θ ^ k * oneSidedHolderNorm ρ w := by
    rw [hLw_eq z, abs_mul, abs_of_pos (inv_pos.mpr (H.eigenfunc_pos z))]
    have hDz : |D z| ≤ oneSidedHolderNorm ρ D :=
      (le_csSup hD_bdd ⟨z, rfl⟩).trans
        (le_add_of_nonneg_right (oneSidedHolderSeminorm_nonneg H.rho_pos D))
    calc (h z)⁻¹ * |D z|
        ≤ c_h⁻¹ * (C * θ ^ k * oneSidedHolderNorm ρ h * oneSidedHolderNorm ρ w) :=
          mul_le_mul (inv_anti₀ hc_h (hlo_h z)) (hDz.trans hD_norm) (abs_nonneg _)
            (inv_nonneg.mpr hc_h.le)
      _ = C_rg * θ ^ k * oneSidedHolderNorm ρ w := by dsimp [C_rg]; ring
  refine ⟨Real.sSup_le ?_ (mul_nonneg (mul_nonneg hC_rg (pow_nonneg hθ.1.le k))
      (oneSidedHolderNorm_nonneg H.rho_pos w)), hpt⟩
  rintro _ ⟨z, rfl⟩
  exact hpt z

/-- Return-intersection measure bound `ν.real (H_set ∩ σ^[r] ⁻¹' H_set) ≤
C_kern * ν.real [z]_{min r m_cyl} * ν.real H_set` when `H_set ⊆ [z]_{m_cyl}`. -/
public theorem measureReal_inter_preimage_shift_le
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    {C_kern : ℝ}
    (hkern : ∀ (k : ℕ) (w : Fin k → β) (y : OneSidedMarkovSpace T),
      (normalizedTransferOp T ψ lam h)^[k]
          ((oneSidedCylinder T w).indicator (fun _ ↦ 1)) y ≤
        C_kern * ν.real (oneSidedCylinder T w))
    {H_set : Set (OneSidedMarkovSpace T)} (hH_meas : MeasurableSet H_set)
    {z : OneSidedMarkovSpace T} {m_cyl : ℕ}
    (hsub : H_set ⊆ oneSidedCylinder T (fun j : Fin m_cyl ↦ z.1 j.1)) (r : ℕ) :
    ν.real (H_set ∩ (oneSidedMarkovShift T)^[r] ⁻¹' H_set) ≤
      C_kern * ν.real (oneSidedCylinder T (fun j : Fin (min r m_cyl) ↦ z.1 j.1)) *
        ν.real H_set := by
  have hprob_ν := H.isProbabilityMeasure_nu
  have hh_ne : ∀ x, h x ≠ 0 := fun x ↦ (H.eigenfunc_pos x).ne'
  set s := min r m_cyl
  let w : Fin s → β := fun j ↦ z.1 j.1
  let C_s := oneSidedCylinder T w
  have hsub_s : H_set ⊆ C_s := fun x hx j ↦ hsub hx ⟨j.1, lt_of_lt_of_le j.2 (min_le_right r m_cyl)⟩
  have hCs_meas : MeasurableSet C_s := measurableSet_oneSidedCylinder T w
  have hinter_meas : MeasurableSet (H_set ∩ (oneSidedMarkovShift T)^[r] ⁻¹' H_set) :=
    hH_meas.inter (((measurable_oneSidedMarkovShift T).iterate r) hH_meas)
  let ind_inter : OneSidedMarkovSpace T → ℝ :=
    (H_set ∩ (oneSidedMarkovShift T)^[r] ⁻¹' H_set).indicator (fun _ ↦ (1 : ℝ))
  let ind_Cs : OneSidedMarkovSpace T → ℝ := C_s.indicator (fun _ ↦ (1 : ℝ))
  let ind_H : OneSidedMarkovSpace T → ℝ := H_set.indicator (fun _ ↦ (1 : ℝ))
  have hind_le (x : OneSidedMarkovSpace T) :
      ind_inter x ≤ ind_Cs x * ind_H ((oneSidedMarkovShift T)^[r] x) := by
    by_cases hx : x ∈ H_set ∩ (oneSidedMarkovShift T)^[r] ⁻¹' H_set
    · have h1 : ind_inter x = 1 := indicator_of_mem hx (fun _ ↦ (1 : ℝ))
      have hxC : x ∈ C_s := hsub_s hx.1
      have hxH : (oneSidedMarkovShift T)^[r] x ∈ H_set := hx.2
      rw [h1]
      dsimp only [ind_Cs, ind_H]
      rw [indicator_of_mem hxC, indicator_of_mem hxH, mul_one]
    · have h0 : ind_inter x = 0 := indicator_of_notMem hx (fun _ ↦ (1 : ℝ))
      rw [h0]
      exact mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hint_inter : Integrable ind_inter ν :=
    (integrable_const (1 : ℝ)).indicator hinter_meas
  have hprod_m : Measurable (fun x ↦ ind_Cs x * ind_H ((oneSidedMarkovShift T)^[r] x)) :=
    (measurable_const.indicator hCs_meas).mul
      ((measurable_const.indicator hH_meas).comp ((measurable_oneSidedMarkovShift T).iterate r))
  have hint_prod : Integrable (fun x ↦ ind_Cs x * ind_H ((oneSidedMarkovShift T)^[r] x)) ν :=
    .of_bound hprod_m.aestronglyMeasurable 1 (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |ind_Cs x| ≤ 1 := by
        dsimp only [ind_Cs]
        by_cases hx : x ∈ C_s
        · rw [indicator_of_mem hx, abs_one]
        · rw [indicator_of_notMem hx, abs_zero]; exact zero_le_one
      have h2 : |ind_H ((oneSidedMarkovShift T)^[r] x)| ≤ 1 := by
        dsimp only [ind_H]
        by_cases hx : (oneSidedMarkovShift T)^[r] x ∈ H_set
        · rw [indicator_of_mem hx, abs_one]
        · rw [indicator_of_notMem hx, abs_zero]; exact zero_le_one
      exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1))
  have hL_r_bound (y : OneSidedMarkovSpace T) :
      (normalizedTransferOp T ψ lam h)^[r] ind_Cs y ≤ C_kern * ν.real C_s := by
    have hsplit : r = (r - s) + s := (Nat.sub_add_cancel (min_le_left r m_cyl)).symm
    conv_lhs => rw [hsplit, Function.iterate_add_apply]
    have hle := H.normalizedTransferOp_iterate_mono (hkern s w) (r - s) y
    have hconst : (normalizedTransferOp T ψ lam h)^[r - s]
        (fun _ ↦ C_kern * ν.real C_s) y = C_kern * ν.real C_s := by
      rw [normalizedTransferOp_iterate_eq_sftBranchTransferOp hh_ne,
        show (fun _ : OneSidedMarkovSpace T ↦ C_kern * ν.real C_s) =
          (C_kern * ν.real C_s) • (fun _ : OneSidedMarkovSpace T ↦ (1 : ℝ)) from
          funext fun _ ↦ by simp,
        sftBranchTransferOp_iterate_smul,
        ← normalizedTransferOp_iterate_eq_sftBranchTransferOp hh_ne,
        H.normalizedTransferOp_iterate_one, mul_one]
    exact hle.trans_eq hconst
  have hadj := H.integral_mul_comp_shift_eq (measurable_const.indicator hCs_meas)
    (measurable_const.indicator hH_meas)
    ⟨1, fun x ↦ by
      by_cases hx : x ∈ C_s
      · rw [indicator_of_mem hx, abs_one]
      · rw [indicator_of_notMem hx, abs_zero]; exact zero_le_one⟩
    ⟨1, fun x ↦ by
      by_cases hx : x ∈ H_set
      · rw [indicator_of_mem hx, abs_one]
      · rw [indicator_of_notMem hx, abs_zero]; exact zero_le_one⟩ r
  have hint_rhs : Integrable (fun y ↦ ind_H y * (C_kern * ν.real C_s)) ν :=
    ((integrable_const (1 : ℝ)).indicator hH_meas).mul_const _
  have hint_mid : Integrable (fun y ↦ ind_H y * (normalizedTransferOp T ψ lam h)^[r] ind_Cs y) ν :=
    .of_bound ((measurable_const.indicator hH_meas).mul
        (H.measurable_normalizedTransferOp_iterate (measurable_const.indicator hCs_meas) r)
      ).aestronglyMeasurable 1 (.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |ind_H y| ≤ 1 := by
        dsimp only [ind_H]
        by_cases hy : y ∈ H_set
        · rw [indicator_of_mem hy, abs_one]
        · rw [indicator_of_notMem hy, abs_zero]; exact zero_le_one
      have h2 : |(normalizedTransferOp T ψ lam h)^[r] ind_Cs y| ≤ 1 :=
        H.abs_normalizedTransferOp_iterate_le (φ := ind_Cs) (B := 1) (fun x ↦ by
          dsimp only [ind_Cs]
          by_cases hx : x ∈ C_s
          · rw [indicator_of_mem hx, abs_one]
          · rw [indicator_of_notMem hx, abs_zero]; exact zero_le_one) r y
      exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1))
  calc ν.real (H_set ∩ (oneSidedMarkovShift T)^[r] ⁻¹' H_set)
      = ∫ x, ind_inter x ∂ν := by
        simp [ind_inter, integral_indicator_const _ hinter_meas]
    _ ≤ ∫ x, ind_Cs x * ind_H ((oneSidedMarkovShift T)^[r] x) ∂ν :=
        integral_mono hint_inter hint_prod hind_le
    _ = ∫ y, ind_H y * (normalizedTransferOp T ψ lam h)^[r] ind_Cs y ∂ν := hadj
    _ ≤ ∫ y, ind_H y * (C_kern * ν.real C_s) ∂ν :=
        integral_mono hint_mid hint_rhs fun y ↦ mul_le_mul_of_nonneg_left (hL_r_bound y)
          (indicator_nonneg (fun _ _ ↦ zero_le_one) y)
    _ = C_kern * ν.real C_s * ν.real H_set := by
        rw [integral_mul_const, integral_indicator_const _ hH_meas, smul_eq_mul, mul_one]
        ring

/-- Mean-zero `L^1(ν)` integral perturbation bound `|∫ L_H^[K] w dν| ≤
K * ν.real H_set * oneSidedSupNorm w` for Hölder observables `w` with `∫ w dν = 0`. -/
public theorem abs_integral_puncturedTransferOp_iterate_le_of_integral_zero
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    {K : ℕ} {H_set : Set (OneSidedMarkovSpace T)} (hH_meas : MeasurableSet H_set)
    {w : OneSidedMarkovSpace T → ℝ} (hw : IsOneSidedHolder ρ w) (hw_int : ∫ x, w x ∂ν = 0) :
    |∫ x, (puncturedTransferOp T ψ lam h H_set)^[K] w x ∂ν| ≤
      (K : ℝ) * ν.real H_set * oneSidedSupNorm w := by
  have := H.isProbabilityMeasure_nu
  have hw_m := hw.measurable H.rho_lt_one
  have hnorm_int : Integrable ((normalizedTransferOp T ψ lam h)^[K] w) ν :=
    .of_bound (H.measurable_normalizedTransferOp_iterate hw_m K).aestronglyMeasurable
      (oneSidedSupNorm w)
      (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le
        (H.abs_normalizedTransferOp_iterate_le (abs_apply_le_oneSidedSupNorm hw) K x))
  have hpunc_int : Integrable ((puncturedTransferOp T ψ lam h H_set)^[K] w) ν :=
    .of_bound (H.measurable_puncturedTransferOp_iterate hH_meas hw_m K).aestronglyMeasurable
      (oneSidedSupNorm w)
      (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le
        (H.abs_puncturedTransferOp_iterate_le H_set (oneSidedSupNorm_nonneg w)
          (abs_apply_le_oneSidedSupNorm hw) K x))
  have h0 : ∫ x, (normalizedTransferOp T ψ lam h)^[K] w x ∂ν = 0 :=
    (H.integral_normalizedTransferOp_iterate_eq hw_m
      ⟨oneSidedSupNorm w, abs_apply_le_oneSidedSupNorm hw⟩ K).trans hw_int
  have hdiff_eq : ∫ x, (puncturedTransferOp T ψ lam h H_set)^[K] w x ∂ν =
      -(∫ x, ((normalizedTransferOp T ψ lam h)^[K] w x -
        (puncturedTransferOp T ψ lam h H_set)^[K] w x) ∂ν) := by
    rw [integral_sub hnorm_int hpunc_int, h0, zero_sub, neg_neg]
  rw [hdiff_eq, abs_neg]
  exact abs_integral_le_integral_abs.trans
    (H.integral_abs_sub_puncturedTransferOp_iterate_le hH_meas hw_m
      (oneSidedSupNorm_nonneg w) (abs_apply_le_oneSidedSupNorm hw) K)

end IsRuelleGibbsEquilibrium

end SpectralGapAndKernelIntersections

section ContractionOnKernel

variable {β : Type*} [Fintype β] [MeasurableSpace β] [TopologicalSpace β]
  [MeasurableSingletonClass β]
  {T : β → β → Prop} {ρ lam : ℝ} {ψ h : OneSidedMarkovSpace T → ℝ}
  {m ν : Measure (OneSidedMarkovSpace T)} {νHat : Measure (TwoSidedMarkovSpace T)}

namespace IsRuelleGibbsEquilibrium

/-- Contraction of `(puncturedTransferOp T ψ lam h H_set)^[3 * n + j]` on mean-zero one-sided
`ρ`-Hölder observables in `scaleNorm ρ n`. -/
public theorem punctured_iterate_scaleNorm_contraction [DecidableEq β]
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {C_kern : ℝ} (hC_kern : 0 < C_kern)
    (hkern : ∀ (k : ℕ) (w : Fin k → β) (y : OneSidedMarkovSpace T),
      (normalizedTransferOp T ψ lam h)^[k]
          ((oneSidedCylinder T w).indicator (fun _ ↦ 1)) y ≤
        C_kern * ν.real (oneSidedCylinder T w))
    {C_wt : ℝ} (hC_wt : 0 ≤ C_wt)
    (hwt : ∀ {k : ℕ}, 1 ≤ k → ∀ {x y : OneSidedMarkovSpace T}, OneSidedAgreesUpTo k x y →
      ∑ a : β, |branchWeight T (ruelleNormalizedWeight T ψ lam h) a x -
        branchWeight T (ruelleNormalizedWeight T ψ lam h) a y| ≤ C_wt * ρ ^ k)
    {C_rg : ℝ} (hC_rg : 0 ≤ C_rg) {θ_rg : ℝ} (hθ_rg0 : 0 < θ_rg)
    (hgap : ∀ {w : OneSidedMarkovSpace T → ℝ}, IsOneSidedHolder ρ w → ∫ x, w x ∂ν = 0 →
      ∀ k : ℕ, oneSidedSupNorm ((normalizedTransferOp T ψ lam h)^[k] w) ≤
          C_rg * θ_rg ^ k * oneSidedHolderNorm ρ w ∧
        ∀ x : OneSidedMarkovSpace T,
          |(normalizedTransferOp T ψ lam h)^[k] w x| ≤
            C_rg * θ_rg ^ k * oneSidedHolderNorm ρ w)
    {n : ℕ} (hn : 1 ≤ n) (j : ℕ) {H_set : Set (OneSidedMarkovSpace T)}
    (hH_meas : MeasurableSet H_set)
    (hH_inv : ∀ u v : OneSidedMarkovSpace T, OneSidedAgreesUpTo n u v → (u ∈ H_set ↔ v ∈ H_set))
    {w : OneSidedMarkovSpace T → ℝ} (hw : IsOneSidedHolder ρ w) (hw_int : ∫ x, w x ∂ν = 0) :
    let B_var := (C_wt + 2) / (1 - ρ)
    let η₁ := C_kern * ((j : ℝ) * ν.real H_set + C_rg * θ_rg ^ j * (ρ⁻¹) ^ n) +
      (ρ ^ n + (C_wt / (1 - ρ)) * ρ ^ n) * (1 + B_var)
    let η_tot := (1 + B_var) * η₁ + ρ ^ n * (1 + B_var)
    IsOneSidedHolder ρ ((puncturedTransferOp T ψ lam h H_set)^[3 * n + j] w) ∧
      scaleNorm ρ n ((puncturedTransferOp T ψ lam h H_set)^[3 * n + j] w) ≤
        η_tot * scaleNorm ρ n w := by
  classical
  intro B_var η₁ η_tot
  have hprob_ν := H.isProbabilityMeasure_nu
  have hB_var : 0 ≤ B_var := div_nonneg (by linarith) (sub_nonneg.mpr H.rho_lt_one.le)
  set L_H := puncturedTransferOp T ψ lam h H_set
  obtain ⟨hLY, _⟩ := H.lasota_yorke_and_var_punctured hC_wt hwt hn hH_inv
  set g₀ := L_H^[j] w
  obtain ⟨hg₀_hol, hg₀_sup, hg₀_semi⟩ := hLY hw j
  have hρ_pow_le : ρ ^ j ≤ 1 := pow_le_one₀ H.rho_pos.le H.rho_lt_one.le
  have hg₀_scale : scaleNorm ρ n g₀ ≤ (1 + B_var) * scaleNorm ρ n w := by
    rw [scaleNorm_def]
    calc oneSidedSupNorm g₀ + ρ ^ n * oneSidedHolderSeminorm ρ g₀
        ≤ oneSidedSupNorm w +
            (ρ ^ j * (ρ ^ n * oneSidedHolderSeminorm ρ w) + B_var * oneSidedSupNorm w) :=
          add_le_add hg₀_sup hg₀_semi
      _ ≤ (1 + B_var) * oneSidedSupNorm w + 1 * (ρ ^ n * oneSidedHolderSeminorm ρ w) := by
          have := mul_le_mul_of_nonneg_right hρ_pow_le
            (mul_nonneg (pow_nonneg H.rho_pos.le n) (oneSidedHolderSeminorm_nonneg H.rho_pos w))
          linarith
      _ ≤ (1 + B_var) * oneSidedSupNorm w +
            (1 + B_var) * (ρ ^ n * oneSidedHolderSeminorm ρ w) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith)
            (mul_nonneg (pow_nonneg H.rho_pos.le n) (oneSidedHolderSeminorm_nonneg H.rho_pos w)))
      _ = (1 + B_var) * scaleNorm ρ n w := by rw [scaleNorm_def]; ring
  have hg₀_L1 : ∫ x, |g₀ x| ∂ν ≤
      ((j : ℝ) * ν.real H_set + C_rg * θ_rg ^ j * (ρ⁻¹) ^ n) * scaleNorm ρ n w := by
    have hw_m := hw.measurable H.rho_lt_one
    have hg₀_int : Integrable (fun x ↦ |g₀ x|) ν := (hg₀_hol.integrable H.rho_lt_one ν).norm
    have hL_j_int : Integrable (fun x ↦ |(normalizedTransferOp T ψ lam h)^[j] w x|) ν :=
      .of_bound (continuous_abs.measurable.comp
          (H.measurable_normalizedTransferOp_iterate hw_m j)).aestronglyMeasurable
        (oneSidedSupNorm w) (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          exact H.abs_normalizedTransferOp_iterate_le (abs_apply_le_oneSidedSupNorm hw) j x)
    have hdiff_int : Integrable
        (fun x ↦ |(normalizedTransferOp T ψ lam h)^[j] w x - g₀ x|) ν :=
      .of_bound (continuous_abs.measurable.comp
          ((H.measurable_normalizedTransferOp_iterate hw_m j).sub
            (hg₀_hol.measurable H.rho_lt_one))).aestronglyMeasurable
        (2 * oneSidedSupNorm w) (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          linarith [abs_sub ((normalizedTransferOp T ψ lam h)^[j] w x) (g₀ x),
            H.abs_normalizedTransferOp_iterate_le (abs_apply_le_oneSidedSupNorm hw) j x,
            abs_apply_le_oneSidedSupNorm hg₀_hol x, hg₀_sup])
    have hpt (x : OneSidedMarkovSpace T) :
        |g₀ x| ≤ |(normalizedTransferOp T ψ lam h)^[j] w x - g₀ x| +
          |(normalizedTransferOp T ψ lam h)^[j] w x| := by
      simpa [sub_add_cancel] using
        (abs_add_le (g₀ x - (normalizedTransferOp T ψ lam h)^[j] w x)
          ((normalizedTransferOp T ψ lam h)^[j] w x)).trans_eq (by rw [abs_sub_comm])
    have hsub_le := H.integral_abs_sub_puncturedTransferOp_iterate_le hH_meas hw_m
      (oneSidedSupNorm_nonneg w) (abs_apply_le_oneSidedSupNorm hw) j
    have hgap_pt := (hgap hw hw_int j).2
    have hgap_int : ∫ x, |(normalizedTransferOp T ψ lam h)^[j] w x| ∂ν ≤
        C_rg * θ_rg ^ j * oneSidedHolderNorm ρ w := by
      have h1 := integral_mono hL_j_int
        (integrable_const (C_rg * θ_rg ^ j * oneSidedHolderNorm ρ w)) hgap_pt
      simpa using h1
    have hwn := oneSidedHolderNorm_le_inv_pow_mul_scaleNorm H.rho_pos H.rho_lt_one n w
    calc ∫ x, |g₀ x| ∂ν
        ≤ ∫ x, |(normalizedTransferOp T ψ lam h)^[j] w x - g₀ x| +
            |(normalizedTransferOp T ψ lam h)^[j] w x| ∂ν :=
          integral_mono hg₀_int (hdiff_int.add hL_j_int) hpt
      _ = ∫ x, |(normalizedTransferOp T ψ lam h)^[j] w x - g₀ x| ∂ν +
            ∫ x, |(normalizedTransferOp T ψ lam h)^[j] w x| ∂ν :=
          integral_add hdiff_int hL_j_int
      _ ≤ (j : ℝ) * ν.real H_set * oneSidedSupNorm w + C_rg * θ_rg ^ j * oneSidedHolderNorm ρ w :=
          add_le_add hsub_le hgap_int
      _ ≤ (j : ℝ) * ν.real H_set * scaleNorm ρ n w +
            C_rg * θ_rg ^ j * ((ρ⁻¹) ^ n * scaleNorm ρ n w) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (oneSidedSupNorm_le_scaleNorm H.rho_pos n w)
              (mul_nonneg (Nat.cast_nonneg j) measureReal_nonneg))
            (mul_le_mul_of_nonneg_left hwn (mul_nonneg hC_rg (pow_nonneg hθ_rg0.le j)))
      _ = ((j : ℝ) * ν.real H_set + C_rg * θ_rg ^ j * (ρ⁻¹) ^ n) * scaleNorm ρ n w := by ring
  set g₁ := L_H^[n + n] g₀
  have hg₁_eq : g₁ = L_H^[n + n + j] w := by
    dsimp [g₁, g₀]; rw [← Function.iterate_add_apply]
  have hg₁_sup : oneSidedSupNorm g₁ ≤ η₁ * scaleNorm ρ n w := by
    have hs := H.sup_smoothing_punctured hprim hC_kern hkern hC_wt hwt hn hH_meas hH_inv hg₀_hol n
    have hcoeff_nn : 0 ≤ ρ ^ n + (C_wt / (1 - ρ)) * ρ ^ n := by
      have := sub_nonneg.mpr H.rho_lt_one.le; positivity [H.rho_pos]
    calc oneSidedSupNorm g₁
        ≤ C_kern * (∫ x, |g₀ x| ∂ν) + (ρ ^ n + (C_wt / (1 - ρ)) * ρ ^ n) * scaleNorm ρ n g₀ := hs
      _ ≤ C_kern * (((j : ℝ) * ν.real H_set + C_rg * θ_rg ^ j * (ρ⁻¹) ^ n) * scaleNorm ρ n w) +
            (ρ ^ n + (C_wt / (1 - ρ)) * ρ ^ n) * ((1 + B_var) * scaleNorm ρ n w) :=
          add_le_add (mul_le_mul_of_nonneg_left hg₀_L1 hC_kern.le)
            (mul_le_mul_of_nonneg_left hg₀_scale hcoeff_nn)
      _ = η₁ * scaleNorm ρ n w := by dsimp [η₁]; ring
  obtain ⟨hg₁_hol, _, hg₁_semi⟩ := hLY hw (n + n + j)
  rw [← hg₁_eq] at hg₁_hol hg₁_semi
  have hρ_pow_nnj : ρ ^ (n + n + j) ≤ 1 := pow_le_one₀ H.rho_pos.le H.rho_lt_one.le
  have hg₁_semi_le : ρ ^ n * oneSidedHolderSeminorm ρ g₁ ≤ (1 + B_var) * scaleNorm ρ n w := by
    calc ρ ^ n * oneSidedHolderSeminorm ρ g₁
        ≤ ρ ^ (n + n + j) * (ρ ^ n * oneSidedHolderSeminorm ρ w) + B_var * oneSidedSupNorm w :=
          hg₁_semi
      _ ≤ 1 * (ρ ^ n * oneSidedHolderSeminorm ρ w) + B_var * oneSidedSupNorm w :=
          add_le_add (mul_le_mul_of_nonneg_right hρ_pow_nnj
            (mul_nonneg (pow_nonneg H.rho_pos.le n) (oneSidedHolderSeminorm_nonneg H.rho_pos w)))
            le_rfl
      _ ≤ (1 + B_var) * scaleNorm ρ n w := by
          have := mul_oneSidedHolderSeminorm_le_scaleNorm ρ n w
          have := oneSidedSupNorm_le_scaleNorm H.rho_pos n w
          nlinarith
  have hK_eq : L_H^[3 * n + j] w = L_H^[n] g₁ := by
    rw [show 3 * n + j = n + (n + n + j) by omega, Function.iterate_add_apply, ← hg₁_eq]
  obtain ⟨hg₂_hol, hg₂_sup, hg₂_semi⟩ := hLY hg₁_hol n
  rw [hK_eq]
  refine ⟨hg₂_hol, ?_⟩
  rw [scaleNorm_def]
  calc oneSidedSupNorm (L_H^[n] g₁) + ρ ^ n * oneSidedHolderSeminorm ρ (L_H^[n] g₁)
      ≤ oneSidedSupNorm g₁ +
          (ρ ^ n * (ρ ^ n * oneSidedHolderSeminorm ρ g₁) + B_var * oneSidedSupNorm g₁) :=
        add_le_add hg₂_sup hg₂_semi
    _ = (1 + B_var) * oneSidedSupNorm g₁ + ρ ^ n * (ρ ^ n * oneSidedHolderSeminorm ρ g₁) := by ring
    _ ≤ (1 + B_var) * (η₁ * scaleNorm ρ n w) + ρ ^ n * ((1 + B_var) * scaleNorm ρ n w) :=
        add_le_add (mul_le_mul_of_nonneg_left hg₁_sup (by linarith))
          (mul_le_mul_of_nonneg_left hg₁_semi_le (pow_nonneg H.rho_pos.le n))
    _ = η_tot * scaleNorm ρ n w := by dsimp [η_tot]; ring

end IsRuelleGibbsEquilibrium

end ContractionOnKernel

section ScaleNormCompleteness

/-- Pointwise closedness of the `scaleNorm ρ n` ball
`{u | IsOneSidedHolder ρ u ∧ scaleNorm ρ n u ≤ R}`. -/
public theorem isOneSidedHolder_and_scaleNorm_le_of_tendsto {β : Type*} {T : β → β → Prop}
    {ρ : ℝ} (hρ0 : 0 < ρ) (n : ℕ) {R : ℝ}
    (u : ℕ → OneSidedMarkovSpace T → ℝ) (uInf : OneSidedMarkovSpace T → ℝ)
    (hu_hol : ∀ k, IsOneSidedHolder ρ (u k))
    (hu_ball : ∀ k, scaleNorm ρ n (u k) ≤ R)
    (hu_lim : ∀ x, Tendsto (fun k ↦ u k x) atTop (𝓝 (uInf x))) :
    IsOneSidedHolder ρ uInf ∧ scaleNorm ρ n uInf ≤ R := by
  classical
  rcases isEmpty_or_nonempty (OneSidedMarkovSpace T) with hEmpty | hneX
  · have hsup0 : oneSidedSupNorm uInf = 0 := by
      rw [oneSidedSupNorm_def, Set.range_eq_empty_iff.mpr hEmpty, Real.sSup_empty]
    have hvar0 (m : ℕ) : oneSidedVar m uInf = 0 := by
      rw [oneSidedVar_def]
      have hemp : {r : ℝ | ∃ x y : OneSidedMarkovSpace T,
          OneSidedAgreesUpTo m x y ∧ r = |uInf x - uInf y|} = ∅ := by
        ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
        intro x; exact (hEmpty.false x).elim
      rw [hemp, Real.sSup_empty]
    have hsemi0 : oneSidedHolderSeminorm ρ uInf = 0 := by
      rw [oneSidedHolderSeminorm_def]
      have h0 : (fun m : ℕ ↦ oneSidedVar m uInf / ρ ^ m) = fun _ ↦ 0 := by
        funext m; simp [hvar0 m]
      rw [h0, Set.range_const, csSup_singleton]
    have huInf_hol : IsOneSidedHolder ρ uInf := by
      refine ⟨hρ0, ?_, ?_⟩
      · rw [Set.range_eq_empty_iff.mpr hEmpty]; exact bddAbove_empty
      · refine ⟨0, ?_⟩
        rintro _ ⟨m, rfl⟩
        simp [hvar0 m]
    refine ⟨huInf_hol, ?_⟩
    rw [scaleNorm_def, hsup0, hsemi0, mul_zero, add_zero]
    exact (scaleNorm_nonneg hρ0 n (u 0)).trans (hu_ball 0)
  · have hpt_comb (x : OneSidedMarkovSpace T) (m : ℕ) (x' y' : OneSidedMarkovSpace T)
        (hxy : OneSidedAgreesUpTo m x' y') :
        |uInf x| + ρ ^ n * (|uInf x' - uInf y'| / ρ ^ m) ≤ R := by
      refine le_of_tendsto (((hu_lim x).abs).add
        (tendsto_const_nhds.mul ((((hu_lim x').sub (hu_lim y')).abs).div_const _)))
        (Eventually.of_forall fun k ↦ ?_)
      have h1 : |u k x| ≤ oneSidedSupNorm (u k) := abs_apply_le_oneSidedSupNorm (hu_hol k) x
      have h2 : |u k x' - u k y'| / ρ ^ m ≤ oneSidedHolderSeminorm ρ (u k) :=
        (div_le_iff₀ (pow_pos hρ0 m)).mpr (abs_sub_le_oneSidedHolderSeminorm_mul_pow (hu_hol k) hxy)
      have h3 : |u k x| + ρ ^ n * (|u k x' - u k y'| / ρ ^ m) ≤ scaleNorm ρ n (u k) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left h2 (pow_nonneg hρ0.le n))
      exact h3.trans (hu_ball k)
    have hsup_pt (x : OneSidedMarkovSpace T) : |uInf x| ≤ R := by
      have h0 := hpt_comb x 0 x x (fun _ hk ↦ absurd hk (Nat.not_lt_zero _))
      simpa using h0
    have hdiv_le (x : OneSidedMarkovSpace T) (m : ℕ) :
        oneSidedVar m uInf / ρ ^ m ≤ (R - |uInf x|) / ρ ^ n := by
      have hρn : 0 < ρ ^ n := pow_pos hρ0 n
      have hρm : 0 < ρ ^ m := pow_pos hρ0 m
      have hRx : 0 ≤ R - |uInf x| := sub_nonneg.mpr (hsup_pt x)
      rw [div_le_iff₀ hρm]
      refine Real.sSup_le ?_ (mul_nonneg (div_nonneg hRx hρn.le) hρm.le)
      rintro _ ⟨x', y', hxy, rfl⟩
      have h1 := hpt_comb x m x' y' hxy
      have h2 : |uInf x' - uInf y'| / ρ ^ m ≤ (R - |uInf x|) / ρ ^ n :=
        (le_div_iff₀ hρn).mpr (by linarith)
      exact (div_le_iff₀ hρm).mp h2
    have huInf_hol : IsOneSidedHolder ρ uInf :=
      ⟨hρ0, ⟨R, by rintro _ ⟨x, rfl⟩; exact hsup_pt x⟩,
        ⟨(R - |uInf hneX.some|) / ρ ^ n, by rintro _ ⟨m, rfl⟩; exact hdiv_le hneX.some m⟩⟩
    have hsemi_le (x : OneSidedMarkovSpace T) :
        oneSidedHolderSeminorm ρ uInf ≤ (R - |uInf x|) / ρ ^ n :=
      Real.sSup_le (by rintro _ ⟨m, rfl⟩; exact hdiv_le x m)
        (div_nonneg (sub_nonneg.mpr (hsup_pt x)) (pow_nonneg hρ0.le n))
    have hcomb_semi (x : OneSidedMarkovSpace T) :
        |uInf x| ≤ R - ρ ^ n * oneSidedHolderSeminorm ρ uInf := by
      have h1 := (le_div_iff₀ (pow_pos hρ0 n)).mp (hsemi_le x)
      linarith
    have hscale : scaleNorm ρ n uInf ≤ R := by
      have hrhs_nn : 0 ≤ R - ρ ^ n * oneSidedHolderSeminorm ρ uInf :=
        (abs_nonneg (uInf hneX.some)).trans (hcomb_semi hneX.some)
      have hsup_le : oneSidedSupNorm uInf ≤ R - ρ ^ n * oneSidedHolderSeminorm ρ uInf :=
        Real.sSup_le (by rintro _ ⟨x, rfl⟩; exact hcomb_semi x) hrhs_nn
      rw [scaleNorm_def]; linarith
    exact ⟨huInf_hol, hscale⟩

/-- Completeness of `{u | IsOneSidedHolder ρ u ∧ scaleNorm ρ n u ≤ R}` under geometric Cauchy
step bounds `scaleNorm ρ n (u (k + 1) - u k) ≤ q ^ k * C` for `q ∈ [0, 1)`. -/
public theorem exists_holder_of_cauchy_scaleNorm {β : Type*} {T : β → β → Prop}
    {ρ : ℝ} (hρ0 : 0 < ρ) (n : ℕ) {R C q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (u : ℕ → OneSidedMarkovSpace T → ℝ)
    (hu_hol : ∀ k, IsOneSidedHolder ρ (u k))
    (hu_ball : ∀ k, scaleNorm ρ n (u k) ≤ R)
    (hu_step : ∀ k, scaleNorm ρ n (u (k + 1) - u k) ≤ q ^ k * C) :
    ∃ uInf : OneSidedMarkovSpace T → ℝ,
      IsOneSidedHolder ρ uInf ∧
        scaleNorm ρ n uInf ≤ R ∧
        (∀ k, scaleNorm ρ n (u k - uInf) ≤ (1 - q)⁻¹ * q ^ k * C) ∧
        ∀ k x, |u k x - uInf x| ≤ (1 - q)⁻¹ * q ^ k * C := by
  classical
  have hq_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hstep_pt (x : OneSidedMarkovSpace T) (k : ℕ) :
      dist (u k x) (u (k + 1) x) ≤ C * q ^ k := by
    rw [Real.dist_eq, abs_sub_comm]
    exact (abs_apply_le_oneSidedSupNorm ((hu_hol (k + 1)).sub (hu_hol k)) x).trans
      ((oneSidedSupNorm_le_scaleNorm hρ0 n _).trans ((hu_step k).trans_eq (mul_comm _ C)))
  have hconv (x : OneSidedMarkovSpace T) :
      ∃ l : ℝ, Tendsto (fun k ↦ u k x) atTop (𝓝 l) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q C hq1 (hstep_pt x))
  let uInf : OneSidedMarkovSpace T → ℝ := fun x ↦ Classical.choose (hconv x)
  have hu_lim (x : OneSidedMarkovSpace T) : Tendsto (fun k ↦ u k x) atTop (𝓝 (uInf x)) :=
    Classical.choose_spec (hconv x)
  have hdist (k : ℕ) (x : OneSidedMarkovSpace T) :
      |u k x - uInf x| ≤ (1 - q)⁻¹ * q ^ k * C := by
    have h1 := dist_le_of_le_geometric_of_tendsto q C hq1 (hstep_pt x) (hu_lim x) k
    rw [Real.dist_eq] at h1
    calc |u k x - uInf x| ≤ C * q ^ k / (1 - q) := h1
      _ = (1 - q)⁻¹ * q ^ k * C := by rw [div_eq_inv_mul]; ring
  obtain ⟨huInf_hol, hscale⟩ :=
    isOneSidedHolder_and_scaleNorm_le_of_tendsto hρ0 n u uInf hu_hol hu_ball hu_lim
  have hC0 : 0 ≤ C := by
    have h0 := (scaleNorm_nonneg hρ0 n (u 1 - u 0)).trans (hu_step 0)
    simpa using h0
  have hscale_tail (k : ℕ) : scaleNorm ρ n (u k - uInf) ≤ (1 - q)⁻¹ * q ^ k * C := by
    let v : ℕ → OneSidedMarkovSpace T → ℝ := fun j ↦ u (k + j) - u k
    have hv_hol (j : ℕ) : IsOneSidedHolder ρ (v j) := (hu_hol (k + j)).sub (hu_hol k)
    have hv_sum (j : ℕ) : scaleNorm ρ n (v j) ≤ ∑ i ∈ Finset.range j, q ^ (k + i) * C := by
      induction j with
      | zero =>
        simp [v, sub_self]
      | succ j ih =>
        have hstep_v : v (j + 1) = v j + (u (k + j + 1) - u (k + j)) := by
          ext x; dsimp [v]; simp only [← add_assoc]; ring
        rw [hstep_v, Finset.sum_range_succ]
        exact (scaleNorm_add_le (hv_hol j)
          ((hu_hol (k + j + 1)).sub (hu_hol (k + j))) n).trans
          (add_le_add ih (hu_step (k + j)))
    have hgeom_le (j : ℕ) : ∑ i ∈ Finset.range j, q ^ (k + i) * C ≤ (1 - q)⁻¹ * q ^ k * C := by
      have hsum_eq : ∑ i ∈ Finset.range j, q ^ (k + i) * C =
          q ^ k * C * ∑ i ∈ Finset.range j, q ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_add]; ring
      have hgeom : ∑ i ∈ Finset.range j, q ^ i ≤ (1 - q)⁻¹ := by
        rw [geom_sum_eq hq1.ne,
          show (q ^ j - 1) / (q - 1) = (1 - q ^ j) / (1 - q) by
            field_simp [hq_pos.ne', sub_ne_zero.mpr hq1.ne]; ring,
          div_le_iff₀ hq_pos, inv_mul_cancel₀ hq_pos.ne']
        exact sub_le_self 1 (pow_nonneg hq0 j)
      rw [hsum_eq]
      calc q ^ k * C * ∑ i ∈ Finset.range j, q ^ i
          ≤ q ^ k * C * (1 - q)⁻¹ :=
            mul_le_mul_of_nonneg_left hgeom (mul_nonneg (pow_nonneg hq0 k) hC0)
        _ = (1 - q)⁻¹ * q ^ k * C := by ring
    have hv_lim (x : OneSidedMarkovSpace T) :
        Tendsto (fun j ↦ v j x) atTop (𝓝 ((uInf - u k) x)) := by
      have hv_eq : (fun j ↦ v j x) = fun j ↦ u (j + k) x - u k x :=
        funext fun j ↦ by simp [v, add_comm]
      rw [hv_eq]
      exact ((hu_lim x).comp (tendsto_add_atTop_nat k)).sub tendsto_const_nhds
    have htail_symm :=
      (isOneSidedHolder_and_scaleNorm_le_of_tendsto hρ0 n v (uInf - u k) hv_hol
        (fun j ↦ (hv_sum j).trans (hgeom_le j)) hv_lim).2
    rw [show u k - uInf = (-1 : ℝ) • (uInf - u k) from funext fun x ↦ by simp]
    exact (scaleNorm_smul_le (-1 : ℝ) (huInf_hol.sub (hu_hol k)) n).trans
      (by simpa using htail_symm)
  exact ⟨uInf, huInf_hol, hscale, hscale_tail, hdist⟩

/-- Uniform convergence preserves `ν`-integrals for `ρ`-Hölder observables (`ρ < 1`) under any
finite measure `ν`. -/
public theorem tendsto_integral_of_isOneSidedHolder_of_uniform {β : Type*} [Finite β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {T : β → β → Prop}
    {ν : Measure (OneSidedMarkovSpace T)} [IsFiniteMeasure ν]
    {ρ : ℝ} (hρ1 : ρ < 1) (u : ℕ → OneSidedMarkovSpace T → ℝ)
    (uInf : OneSidedMarkovSpace T → ℝ)
    (hu_hol : ∀ k, IsOneSidedHolder ρ (u k)) (huInf_hol : IsOneSidedHolder ρ uInf)
    (hunif : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x, |u k x - uInf x| ≤ ε) :
    Tendsto (fun k ↦ ∫ x, u k x ∂ν) atTop (𝓝 (∫ x, uInf x ∂ν)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hden_pos : 0 < ν.real Set.univ + 1 := add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one
  set δ := ε / (ν.real Set.univ + 1)
  have hδ : 0 < δ := div_pos hε hden_pos
  have huInf_int : Integrable uInf ν := huInf_hol.integrable hρ1 ν
  filter_upwards [hunif δ hδ] with k hk
  rw [Real.dist_eq, ← integral_sub ((hu_hol k).integrable hρ1 ν) huInf_int]
  have hint_norm : Integrable (fun x ↦ |u k x - uInf x|) ν :=
    (((hu_hol k).integrable hρ1 ν).sub huInf_int).norm
  have hle : |∫ x, (u k x - uInf x) ∂ν| ≤ ν.real Set.univ * δ := by
    calc |∫ x, (u k x - uInf x) ∂ν|
        ≤ ∫ x, |u k x - uInf x| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _, δ ∂ν := integral_mono hint_norm (integrable_const δ) hk
      _ = ν.real Set.univ * δ := by simp [smul_eq_mul]
  have hlt : ν.real Set.univ * δ < ε := by
    dsimp [δ]
    calc ν.real Set.univ * (ε / (ν.real Set.univ + 1))
        = ε * (ν.real Set.univ / (ν.real Set.univ + 1)) := by ring
      _ < ε * 1 := mul_lt_mul_of_pos_left
          ((div_lt_one hden_pos).mpr (lt_add_one (ν.real Set.univ))) hε
      _ = ε := mul_one ε
  exact hle.trans_lt hlt

/-- Preservation of constant `ν`-integrals under uniform convergence of `ρ`-Hölder
observables (`ρ < 1`). -/
public theorem integral_eq_of_isOneSidedHolder_of_uniform {β : Type*} [Finite β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {T : β → β → Prop}
    {ν : Measure (OneSidedMarkovSpace T)} [IsFiniteMeasure ν]
    {ρ : ℝ} (hρ1 : ρ < 1) (u : ℕ → OneSidedMarkovSpace T → ℝ)
    (uInf : OneSidedMarkovSpace T → ℝ)
    (hu_hol : ∀ k, IsOneSidedHolder ρ (u k)) (huInf_hol : IsOneSidedHolder ρ uInf)
    (hunif : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x, |u k x - uInf x| ≤ ε)
    {I₀ : ℝ} (hu_int : ∀ k, ∫ x, u k x ∂ν = I₀) :
    ∫ x, uInf x ∂ν = I₀ := by
  have ht := tendsto_integral_of_isOneSidedHolder_of_uniform (ν := ν) hρ1 u uInf hu_hol huInf_hol
    hunif
  have hconst : Tendsto (fun k ↦ ∫ x, u k x ∂ν) atTop (𝓝 I₀) := by simp [hu_int]
  exact tendsto_nhds_unique ht hconst

/-- Pointwise convergence from geometric uniform tail bounds `|u k x - uInf x| ≤
(1 - q)⁻¹ * q ^ k * C` with `q ∈ [0, 1)`. -/
public lemma tendsto_apply_of_geom_bound {β : Type*} {T : β → β → Prop}
    {C q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {u : ℕ → OneSidedMarkovSpace T → ℝ} {uInf : OneSidedMarkovSpace T → ℝ}
    (hbound : ∀ k x, |u k x - uInf x| ≤ (1 - q)⁻¹ * q ^ k * C)
    (x : OneSidedMarkovSpace T) :
    Tendsto (fun k ↦ u k x) atTop (𝓝 (uInf x)) := by
  have hrate : Tendsto (fun k : ℕ ↦ (1 - q)⁻¹ * q ^ k * C) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (1 - q)⁻¹).mul_const C
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [(tendsto_order.mp hrate).2 ε hε] with k hk
  rw [Real.dist_eq]
  exact (hbound k x).trans_lt hk

/-- Preservation of constant `ν`-integrals under geometric uniform tail bounds
`|u k x - uInf x| ≤ (1 - q)⁻¹ * q ^ k * C` with `q ∈ [0, 1)`. -/
public theorem integral_eq_of_isOneSidedHolder_of_geom_bound {β : Type*} [Finite β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {T : β → β → Prop}
    {ν : Measure (OneSidedMarkovSpace T)} [IsFiniteMeasure ν]
    {ρ : ℝ} (hρ1 : ρ < 1) {C q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (u : ℕ → OneSidedMarkovSpace T → ℝ) (uInf : OneSidedMarkovSpace T → ℝ)
    (hu_hol : ∀ k, IsOneSidedHolder ρ (u k)) (huInf_hol : IsOneSidedHolder ρ uInf)
    (hbound : ∀ k x, |u k x - uInf x| ≤ (1 - q)⁻¹ * q ^ k * C)
    {I₀ : ℝ} (hu_int : ∀ k, ∫ x, u k x ∂ν = I₀) :
    ∫ x, uInf x ∂ν = I₀ := by
  refine integral_eq_of_isOneSidedHolder_of_uniform hρ1 u uInf hu_hol huInf_hol ?_ hu_int
  intro ε hε
  have hrate : Tendsto (fun k : ℕ ↦ (1 - q)⁻¹ * q ^ k * C) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (1 - q)⁻¹).mul_const C
  filter_upwards [(tendsto_order.mp hrate).2 ε hε] with k hk x
  exact (hbound k x).trans hk.le

/-- Preservation of general lower bounds `c ≤ u k x` under geometric tail bounds. -/
public lemma le_apply_of_geom_bound {β : Type*} {T : β → β → Prop}
    {C q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {u : ℕ → OneSidedMarkovSpace T → ℝ} {uInf : OneSidedMarkovSpace T → ℝ}
    (hbound : ∀ k x, |u k x - uInf x| ≤ (1 - q)⁻¹ * q ^ k * C)
    {c : ℝ} (hlo : ∀ k x, c ≤ u k x) (x : OneSidedMarkovSpace T) :
    c ≤ uInf x :=
  ge_of_tendsto (tendsto_apply_of_geom_bound hq0 hq1 hbound x)
    (Eventually.of_forall fun k ↦ hlo k x)

/-- Preservation of general upper bounds `u k x ≤ c` under geometric tail bounds. -/
public lemma apply_le_of_geom_bound {β : Type*} {T : β → β → Prop}
    {C q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {u : ℕ → OneSidedMarkovSpace T → ℝ} {uInf : OneSidedMarkovSpace T → ℝ}
    (hbound : ∀ k x, |u k x - uInf x| ≤ (1 - q)⁻¹ * q ^ k * C)
    {c : ℝ} (hhi : ∀ k x, u k x ≤ c) (x : OneSidedMarkovSpace T) :
    uInf x ≤ c :=
  le_of_tendsto (tendsto_apply_of_geom_bound hq0 hq1 hbound x)
    (Eventually.of_forall fun k ↦ hhi k x)

end ScaleNormCompleteness

end PaperLib.Dynamics
