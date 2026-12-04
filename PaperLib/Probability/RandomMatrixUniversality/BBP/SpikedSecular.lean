/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.SpikedSecularCore
public import PaperLib.Probability.RandomMatrixUniversality.BBP.SpikedAlignment

import TauCeti.Topology.Instances.Matrix

/-!
# Deterministic BBP Phase Transition & Rational Resolvent Lifting

This file re-exports `SpikedSecularCore` and `SpikedAlignment` and completes the deterministic
spiked-covariance toolkit with:

* `ProbabilityTheory.norm_entry_resolvent_sub_le` and
  `ProbabilityTheory.norm_entry_resolvent_sq_sub_div_le` — entrywise Lipschitz and
  difference-quotient spectral bounds for `Vᴴ (W - E I)⁻¹ V` and `Vᴴ (W - E I)⁻² V`.
* `ProbabilityTheory.tendsto_resolvent_along_seq_of_rat` and
  `ProbabilityTheory.tendsto_resolvent_sq_along_seq_of_rat` — automatic lifting of resolvent
  convergence at rational `q > a_+(γ)` to arbitrary real sequences `λ_n → E₀ > a_+(γ)` and their
  squared resolvents.
* `ProbabilityTheory.tendsto_spiked_eigenvalues₀_bbp` — master deterministic BBP eigenvalue
  convergence theorem (handling supercritical, critical, subcritical, zero, and negative spikes).
* `ProbabilityTheory.tendsto_spiked_eigenvector_alignment_bbp` — master deterministic BBP
  eigenvector alignment theorem across all regimes.
* `ProbabilityTheory.tendsto_anisotropicSampleCov_bbp_phase_transition` — direct specialization to
  `(multiSpikedCovariance 1 θ (V n)).anisotropicSampleCov (X n)`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace ProbabilityTheory

variable {p r n : ℕ}

/-! ### Part 1: Entrywise resolvent bounds & automatic lifting from rational points -/

private lemma col_unit_sum_sq {V : Matrix (Fin p) (Fin r) ℂ} (hV : Vᴴ * V = 1)
    {W : Matrix (Fin p) (Fin p) ℂ} (hW : W.IsHermitian) (k : Fin r) :
    let U : Matrix (Fin p) (Fin p) ℂ := hW.eigenvectorUnitary.val
    ∑ i : Fin p, ‖(Uᴴ *ᵥ (fun j ↦ V j k)) i‖ ^ 2 = 1 := by
  intro U
  set vk : Fin p → ℂ := fun j ↦ V j k
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hW.eigenvectorUnitary
  have hsw : star (Uᴴ *ᵥ vk) = star vk ᵥ* U := by
    ext i; simp [U, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  have h1 : star (Uᴴ *ᵥ vk) ⬝ᵥ (Uᴴ *ᵥ vk) = star vk ⬝ᵥ vk := by
    rw [hsw, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  have h2 : star vk ⬝ᵥ vk = 1 := by
    have h := congrFun (congrFun hV k) k
    simpa [vk, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply,
      Matrix.one_apply_eq] using h
  have hterm (i : Fin p) : (star ((Uᴴ *ᵥ vk) i) * (Uᴴ *ᵥ vk) i).re = ‖(Uᴴ *ᵥ vk) i‖ ^ 2 := by
    rw [Complex.star_def, RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  simpa only [dotProduct, Pi.star_apply, Complex.re_sum, hterm, Complex.one_re] using
    congrArg Complex.re (h1.trans h2)

/-- Entrywise Lipschitz bound for `E ↦ Vᴴ (W - E I)⁻¹ V` at distance `≥ δ` above `spectrum W`. -/
theorem norm_entry_resolvent_sub_le {V : Matrix (Fin p) (Fin r) ℂ} {W : Matrix (Fin p) (Fin p) ℂ}
    (hV : Vᴴ * V = 1) (hW : W.IsHermitian) {E₁ E₂ δ : ℝ} (hδ : 0 < δ)
    (hE₁ : ∀ i, hW.eigenvalues i ≤ E₁ - δ) (hE₂ : ∀ i, hW.eigenvalues i ≤ E₂ - δ) (k l : Fin r) :
    ‖(Vᴴ * (W - (E₁ : ℂ) • 1)⁻¹ * V - Vᴴ * (W - (E₂ : ℂ) • 1)⁻¹ * V) k l‖ ≤
      |E₁ - E₂| / δ ^ 2 := by
  have h1_not : (E₁ : ℂ) ∉ spectrum ℂ W :=
    notMem_spectrum_of_forall_eigenvalues_lt hW (E := E₁) fun i ↦ by linarith [hE₁ i]
  have h2_not : (E₂ : ℂ) ∉ spectrum ℂ W :=
    notMem_spectrum_of_forall_eigenvalues_lt hW (E := E₂) fun i ↦ by linarith [hE₂ i]
  set U : Matrix (Fin p) (Fin p) ℂ := hW.eigenvectorUnitary.val
  set vk : Fin p → ℂ := fun i ↦ V i k
  set vl : Fin p → ℂ := fun i ↦ V i l
  have hentry (E : ℝ) : (Vᴴ * (W - (E : ℂ) • 1)⁻¹ * V) k l =
      star vk ⬝ᵥ ((W - (E : ℂ) • 1)⁻¹ *ᵥ vl) := by
    simp only [vk, vl, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.star_apply,
      Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Matrix.sub_apply, hentry E₁, hentry E₂, quadratic_form_inv_sub_eq_sum hW h1_not vk vl,
    quadratic_form_inv_sub_eq_sum hW h2_not vk vl, ← Finset.sum_sub_distrib]
  have hterm (i : Fin p) : ‖star ((Uᴴ *ᵥ vk) i) * (((hW.eigenvalues i : ℂ) - E₁)⁻¹ * (Uᴴ *ᵥ vl) i) -
      star ((Uᴴ *ᵥ vk) i) * (((hW.eigenvalues i : ℂ) - E₂)⁻¹ * (Uᴴ *ᵥ vl) i)‖ ≤
      (|E₁ - E₂| / δ ^ 2) * ((‖(Uᴴ *ᵥ vk) i‖ ^ 2 + ‖(Uᴴ *ᵥ vl) i‖ ^ 2) / 2) := by
    have hfac : star ((Uᴴ *ᵥ vk) i) * (((hW.eigenvalues i : ℂ) - E₁)⁻¹ * (Uᴴ *ᵥ vl) i) -
        star ((Uᴴ *ᵥ vk) i) * (((hW.eigenvalues i : ℂ) - E₂)⁻¹ * (Uᴴ *ᵥ vl) i) =
        star ((Uᴴ *ᵥ vk) i) * ((((hW.eigenvalues i : ℂ) - E₁)⁻¹ -
          ((hW.eigenvalues i : ℂ) - E₂)⁻¹) * (Uᴴ *ᵥ vl) i) := by ring
    rw [hfac, norm_mul, norm_star, norm_mul]
    have hd1 : δ ≤ E₁ - hW.eigenvalues i := by linarith [hE₁ i]
    have hd2 : δ ≤ E₂ - hW.eigenvalues i := by linarith [hE₂ i]
    have hdiff : ‖((hW.eigenvalues i : ℂ) - E₁)⁻¹ - ((hW.eigenvalues i : ℂ) - E₂)⁻¹‖ ≤
        |E₁ - E₂| / δ ^ 2 := by
      have ha : (hW.eigenvalues i : ℂ) - E₁ ≠ 0 := by
        exact_mod_cast (by linarith : hW.eigenvalues i - E₁ ≠ 0)
      have hb : (hW.eigenvalues i : ℂ) - E₂ ≠ 0 := by
        exact_mod_cast (by linarith : hW.eigenvalues i - E₂ ≠ 0)
      have heq : ((hW.eigenvalues i : ℂ) - E₁)⁻¹ - ((hW.eigenvalues i : ℂ) - E₂)⁻¹ =
          (((E₁ - E₂) / ((E₁ - hW.eigenvalues i) * (E₂ - hW.eigenvalues i)) : ℝ) : ℂ) := by
        have ha' : (E₁ : ℂ) - hW.eigenvalues i ≠ 0 := by
          exact_mod_cast (by linarith : E₁ - hW.eigenvalues i ≠ 0)
        have hb' : (E₂ : ℂ) - hW.eigenvalues i ≠ 0 := by
          exact_mod_cast (by linarith : E₂ - hW.eigenvalues i ≠ 0)
        push_cast; field_simp [ha, hb, ha', hb']; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (mul_pos (hδ.trans_le hd1) (hδ.trans_le hd2))]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hδ) (by nlinarith)
    calc ‖(Uᴴ *ᵥ vk) i‖ *
          (‖((hW.eigenvalues i : ℂ) - E₁)⁻¹ - ((hW.eigenvalues i : ℂ) - E₂)⁻¹‖ * ‖(Uᴴ *ᵥ vl) i‖)
        ≤ ‖(Uᴴ *ᵥ vk) i‖ * ((|E₁ - E₂| / δ ^ 2) * ‖(Uᴴ *ᵥ vl) i‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _))
            (norm_nonneg _)
      _ = (|E₁ - E₂| / δ ^ 2) * (‖(Uᴴ *ᵥ vk) i‖ * ‖(Uᴴ *ᵥ vl) i‖) := by ring
      _ ≤ (|E₁ - E₂| / δ ^ 2) * ((‖(Uᴴ *ᵥ vk) i‖ ^ 2 + ‖(Uᴴ *ᵥ vl) i‖ ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖(Uᴴ *ᵥ vk) i‖ - ‖(Uᴴ *ᵥ vl) i‖)])
            (by positivity)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i : Fin p, ‖star ((Uᴴ *ᵥ vk) i) * (((hW.eigenvalues i : ℂ) - E₁)⁻¹ * (Uᴴ *ᵥ vl) i) -
          star ((Uᴴ *ᵥ vk) i) * (((hW.eigenvalues i : ℂ) - E₂)⁻¹ * (Uᴴ *ᵥ vl) i)‖
      ≤ ∑ i : Fin p, (|E₁ - E₂| / δ ^ 2) * ((‖(Uᴴ *ᵥ vk) i‖ ^ 2 + ‖(Uᴴ *ᵥ vl) i‖ ^ 2) / 2) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (|E₁ - E₂| / δ ^ 2) *
          ((∑ i : Fin p, ‖(Uᴴ *ᵥ vk) i‖ ^ 2 + ∑ i : Fin p, ‖(Uᴴ *ᵥ vl) i‖ ^ 2) / 2) := by
        rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
    _ = |E₁ - E₂| / δ ^ 2 := by
        rw [col_unit_sum_sq hV hW k, col_unit_sum_sq hV hW l]; ring

/-- Entrywise difference-quotient bound for `Vᴴ (W - E I)⁻² V` at distance `≥ δ` above
`spectrum W`. -/
theorem norm_entry_resolvent_sq_sub_div_le {V : Matrix (Fin p) (Fin r) ℂ}
    {W : Matrix (Fin p) (Fin p) ℂ} (hV : Vᴴ * V = 1) (hW : W.IsHermitian) {E h δ : ℝ}
    (hδ : 0 < δ) (hh : h ≠ 0) (hE : ∀ i, hW.eigenvalues i ≤ E - δ)
    (hEh : ∀ i, hW.eigenvalues i ≤ E + h - δ) (k l : Fin r) :
    ‖(Vᴴ * (W - (E : ℂ) • 1)⁻¹ * (W - (E : ℂ) • 1)⁻¹ * V -
      (h : ℂ)⁻¹ • (Vᴴ * (W - ((E + h : ℝ) : ℂ) • 1)⁻¹ * V -
        Vᴴ * (W - (E : ℂ) • 1)⁻¹ * V)) k l‖ ≤ |h| / δ ^ 3 := by
  have h1_not : (E : ℂ) ∉ spectrum ℂ W :=
    notMem_spectrum_of_forall_eigenvalues_lt hW (E := E) fun i ↦ by linarith [hE i]
  have h2_not : ((E + h : ℝ) : ℂ) ∉ spectrum ℂ W :=
    notMem_spectrum_of_forall_eigenvalues_lt hW (E := E + h) fun i ↦ by linarith [hEh i]
  set U : Matrix (Fin p) (Fin p) ℂ := hW.eigenvectorUnitary.val
  have hUHU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hW.eigenvectorUnitary
  set vk : Fin p → ℂ := fun i ↦ V i k
  set vl : Fin p → ℂ := fun i ↦ V i l
  have hentry1 (E' : ℝ) : (Vᴴ * (W - (E' : ℂ) • 1)⁻¹ * V) k l =
      star vk ⬝ᵥ ((W - (E' : ℂ) • 1)⁻¹ *ᵥ vl) := by
    simp only [vk, vl, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.star_apply,
      Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hentry2 : (Vᴴ * (W - (E : ℂ) • 1)⁻¹ * (W - (E : ℂ) • 1)⁻¹ * V) k l =
      ∑ i : Fin p, star ((Uᴴ *ᵥ vk) i) * ((((hW.eigenvalues i : ℂ) - E)⁻¹ ^ 2) * (Uᴴ *ᵥ vl) i) := by
    have hsq : (W - (E : ℂ) • 1)⁻¹ * (W - (E : ℂ) • 1)⁻¹ =
        U * Matrix.diagonal (fun i ↦ ((hW.eigenvalues i : ℂ) - E)⁻¹ ^ 2) * Uᴴ := by
      have hres : (W - (E : ℂ) • 1)⁻¹ =
          U * Matrix.diagonal (fun i ↦ ((hW.eigenvalues i : ℂ) - E)⁻¹) * Uᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_eq_complex_ofReal,
          Matrix.star_eq_conjTranspose] using
          hW.inv_sub_smul_one_eq_conjStarAlgAut_diagonal h1_not
      rw [hres]
      calc (U * Matrix.diagonal (fun i ↦ ((hW.eigenvalues i : ℂ) - E)⁻¹) * Uᴴ) *
              (U * Matrix.diagonal (fun i ↦ ((hW.eigenvalues i : ℂ) - E)⁻¹) * Uᴴ)
          = U * (Matrix.diagonal (fun i ↦ ((hW.eigenvalues i : ℂ) - E)⁻¹) *
              ((Uᴴ * U) * Matrix.diagonal (fun i ↦ ((hW.eigenvalues i : ℂ) - E)⁻¹))) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i ↦ ((hW.eigenvalues i : ℂ) - E)⁻¹ ^ 2) * Uᴴ := by
              rw [hUHU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
              congr 3; funext i; ring
    have hquad : (Vᴴ * (W - (E : ℂ) • 1)⁻¹ * (W - (E : ℂ) • 1)⁻¹ * V) k l =
        star vk ⬝ᵥ (((W - (E : ℂ) • 1)⁻¹ * (W - (E : ℂ) • 1)⁻¹) *ᵥ vl) := by
      rw [Matrix.mul_assoc Vᴴ (W - (E : ℂ) • 1)⁻¹ (W - (E : ℂ) • 1)⁻¹]
      simp only [vk, vl, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.star_apply,
        Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hquad, hsq]
    have hsw : star (Uᴴ *ᵥ vk) = star vk ᵥ* U := by
      ext i; simp [U, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
    calc star vk ⬝ᵥ
          ((U * Matrix.diagonal (fun i ↦ ((hW.eigenvalues i : ℂ) - E)⁻¹ ^ 2) * Uᴴ) *ᵥ vl)
        = (star vk ᵥ* U) ⬝ᵥ
            (Matrix.diagonal (fun i ↦ ((hW.eigenvalues i : ℂ) - E)⁻¹ ^ 2) *ᵥ (Uᴴ *ᵥ vl)) := by
            rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
              Matrix.mul_assoc]
      _ = ∑ i : Fin p, star ((Uᴴ *ᵥ vk) i) *
            ((((hW.eigenvalues i : ℂ) - E)⁻¹ ^ 2) * (Uᴴ *ᵥ vl) i) := by
            rw [← hsw]; simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, hentry2, hentry1 (E + h),
    hentry1 E, quadratic_form_inv_sub_eq_sum hW h2_not vk vl,
    quadratic_form_inv_sub_eq_sum hW h1_not vk vl, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  have hterm (i : Fin p) : ‖star ((Uᴴ *ᵥ vk) i) * ((((hW.eigenvalues i : ℂ) - E)⁻¹ ^ 2) *
      (Uᴴ *ᵥ vl) i) - (h : ℂ)⁻¹ * (star ((Uᴴ *ᵥ vk) i) *
        (((hW.eigenvalues i : ℂ) - ((E + h : ℝ) : ℂ))⁻¹ * (Uᴴ *ᵥ vl) i) -
        star ((Uᴴ *ᵥ vk) i) * (((hW.eigenvalues i : ℂ) - E)⁻¹ * (Uᴴ *ᵥ vl) i))‖ ≤
      (|h| / δ ^ 3) * ((‖(Uᴴ *ᵥ vk) i‖ ^ 2 + ‖(Uᴴ *ᵥ vl) i‖ ^ 2) / 2) := by
    have hfac : star ((Uᴴ *ᵥ vk) i) * ((((hW.eigenvalues i : ℂ) - E)⁻¹ ^ 2) * (Uᴴ *ᵥ vl) i) -
        (h : ℂ)⁻¹ * (star ((Uᴴ *ᵥ vk) i) *
          (((hW.eigenvalues i : ℂ) - ((E + h : ℝ) : ℂ))⁻¹ * (Uᴴ *ᵥ vl) i) -
          star ((Uᴴ *ᵥ vk) i) * (((hW.eigenvalues i : ℂ) - E)⁻¹ * (Uᴴ *ᵥ vl) i)) =
        star ((Uᴴ *ᵥ vk) i) * (((((hW.eigenvalues i : ℂ) - E)⁻¹ ^ 2 -
          (h : ℂ)⁻¹ * (((hW.eigenvalues i : ℂ) - ((E + h : ℝ) : ℂ))⁻¹ -
            ((hW.eigenvalues i : ℂ) - E)⁻¹))) * (Uᴴ *ᵥ vl) i) := by ring
    rw [hfac, norm_mul, norm_star, norm_mul]
    have hd1 : δ ≤ E - hW.eigenvalues i := by linarith [hE i]
    have hd2 : δ ≤ E + h - hW.eigenvalues i := by linarith [hEh i]
    have hdiff : ‖((hW.eigenvalues i : ℂ) - E)⁻¹ ^ 2 -
        (h : ℂ)⁻¹ * (((hW.eigenvalues i : ℂ) - ((E + h : ℝ) : ℂ))⁻¹ -
          ((hW.eigenvalues i : ℂ) - E)⁻¹)‖ ≤ |h| / δ ^ 3 := by
      have ha : (hW.eigenvalues i : ℂ) - E ≠ 0 := by
        exact_mod_cast (by linarith : hW.eigenvalues i - E ≠ 0)
      have hb : (hW.eigenvalues i : ℂ) - ((E : ℂ) + h) ≠ 0 := by
        exact_mod_cast (by linarith : hW.eigenvalues i - (E + h) ≠ 0)
      have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
      have heq : ((hW.eigenvalues i : ℂ) - E)⁻¹ ^ 2 -
          (h : ℂ)⁻¹ * (((hW.eigenvalues i : ℂ) - ((E + h : ℝ) : ℂ))⁻¹ -
            ((hW.eigenvalues i : ℂ) - E)⁻¹) =
          ((h / ((E - hW.eigenvalues i) ^ 2 * (E + h - hW.eigenvalues i)) : ℝ) : ℂ) := by
        have ha' : (E : ℂ) - hW.eigenvalues i ≠ 0 := by
          exact_mod_cast (by linarith : E - hW.eigenvalues i ≠ 0)
        have hb' : (E : ℂ) + h - hW.eigenvalues i ≠ 0 := by
          exact_mod_cast (by linarith : E + h - hW.eigenvalues i ≠ 0)
        push_cast; field_simp [ha, hb, hc, ha', hb']; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (mul_pos (sq_pos_of_pos (hδ.trans_le hd1)) (hδ.trans_le hd2))]
      refine div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hδ 3) ?_
      have hsq : δ ^ 2 ≤ (E - hW.eigenvalues i) ^ 2 := pow_le_pow_left₀ hδ.le hd1 2
      calc δ ^ 3 = δ ^ 2 * δ := by ring
        _ ≤ (E - hW.eigenvalues i) ^ 2 * (E + h - hW.eigenvalues i) :=
            mul_le_mul hsq hd2 hδ.le (sq_nonneg _)
    calc ‖(Uᴴ *ᵥ vk) i‖ *
          (‖((hW.eigenvalues i : ℂ) - E)⁻¹ ^ 2 - (h : ℂ)⁻¹ *
            (((hW.eigenvalues i : ℂ) - ((E + h : ℝ) : ℂ))⁻¹ -
              ((hW.eigenvalues i : ℂ) - E)⁻¹)‖ * ‖(Uᴴ *ᵥ vl) i‖)
        ≤ ‖(Uᴴ *ᵥ vk) i‖ * ((|h| / δ ^ 3) * ‖(Uᴴ *ᵥ vl) i‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _))
            (norm_nonneg _)
      _ = (|h| / δ ^ 3) * (‖(Uᴴ *ᵥ vk) i‖ * ‖(Uᴴ *ᵥ vl) i‖) := by ring
      _ ≤ (|h| / δ ^ 3) * ((‖(Uᴴ *ᵥ vk) i‖ ^ 2 + ‖(Uᴴ *ᵥ vl) i‖ ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖(Uᴴ *ᵥ vk) i‖ - ‖(Uᴴ *ᵥ vl) i‖)])
            (by positivity)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i : Fin p, ‖star ((Uᴴ *ᵥ vk) i) * ((((hW.eigenvalues i : ℂ) - E)⁻¹ ^ 2) *
          (Uᴴ *ᵥ vl) i) - (h : ℂ)⁻¹ * (star ((Uᴴ *ᵥ vk) i) *
            (((hW.eigenvalues i : ℂ) - ((E + h : ℝ) : ℂ))⁻¹ * (Uᴴ *ᵥ vl) i) -
            star ((Uᴴ *ᵥ vk) i) * (((hW.eigenvalues i : ℂ) - E)⁻¹ * (Uᴴ *ᵥ vl) i))‖
      ≤ ∑ i : Fin p, (|h| / δ ^ 3) * ((‖(Uᴴ *ᵥ vk) i‖ ^ 2 + ‖(Uᴴ *ᵥ vl) i‖ ^ 2) / 2) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (|h| / δ ^ 3) *
          ((∑ i : Fin p, ‖(Uᴴ *ᵥ vk) i‖ ^ 2 + ∑ i : Fin p, ‖(Uᴴ *ᵥ vl) i‖ ^ 2) / 2) := by
        rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
    _ = |h| / δ ^ 3 := by rw [col_unit_sum_sq hV hW k, col_unit_sum_sq hV hW l]; ring

/-- **Automatic resolvent lifting from rationals**: if `V_nᴴ (W_n - q I)⁻¹ V_n → m_γ(q) • 1` at
every rational `q > a_+(γ)` and `spectrum (W_n)` eventually stays strictly below `E₀`, then for any
real sequence `λ_n → E₀ > a_+(γ)`, `V_nᴴ (W_n - λ_n I)⁻¹ V_n → m_γ(E₀) • 1`. -/
theorem tendsto_resolvent_along_seq_of_rat
    {γ : ℝ} (hγ : 0 < γ)
    (pDim : ℕ → ℕ) (V : ∀ n, Matrix (Fin (pDim n)) (Fin r) ℂ)
    (W : ∀ n, Matrix (Fin (pDim n)) (Fin (pDim n)) ℂ) (hW : ∀ n, (W n).IsHermitian)
    (hV : ∀ᶠ n in atTop, (V n)ᴴ * V n = 1)
    {E₀ : ℝ} (hE₀ : marchenkoPasturUpperEdge γ < E₀)
    (hW_below : ∃ M < E₀, ∀ᶠ n in atTop, ∀ i, (hW n).eigenvalues i ≤ M)
    (hR_rat : ∀ q : ℚ, marchenkoPasturUpperEdge γ < (q : ℝ) →
      Tendsto (fun n ↦ (V n)ᴴ * (W n - ((q : ℝ) : ℂ) • 1)⁻¹ * V n) atTop
        (nhds ((marchenkoPasturStieltjes γ (q : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ))))
    (lam : ℕ → ℝ) (hlam : Tendsto lam atTop (nhds E₀)) :
    Tendsto (fun n ↦ (V n)ᴴ * (W n - (lam n : ℂ) • 1)⁻¹ * V n) atTop
      (nhds ((marchenkoPasturStieltjes γ E₀ : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ))) := by
  obtain ⟨M, hME₀, hWM⟩ := hW_below
  refine tendsto_pi_nhds.mpr fun k ↦ tendsto_pi_nhds.mpr fun l ↦ ?_
  rw [Metric.tendsto_nhds]; intro ε hε
  set δ : ℝ := min (E₀ - M) (E₀ - marchenkoPasturUpperEdge γ) / 2
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hcont : ContinuousAt (marchenkoPasturStieltjes γ) E₀ :=
    (hasDerivAt_marchenkoPasturStieltjes hγ.le hE₀).continuousAt
  obtain ⟨η, hη, hη_cont⟩ := Metric.continuousAt_iff.mp hcont (ε / 3) (by positivity)
  set ρ : ℝ := min (min (δ / 2) η) (ε * δ ^ 2 / 6)
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show E₀ - ρ < E₀ + ρ by linarith)
  have hq_dist : |(q : ℝ) - E₀| < ρ := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hq_gt : marchenkoPasturUpperEdge γ < (q : ℝ) := by
    have : (q : ℝ) - E₀ > -ρ := (abs_lt.mp hq_dist).1
    have hρ1 : ρ ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hδ1 : δ ≤ (E₀ - marchenkoPasturUpperEdge γ) / 2 := by
      dsimp only [δ]; linarith [min_le_right (E₀ - M) (E₀ - marchenkoPasturUpperEdge γ)]
    linarith
  have hm_close : |marchenkoPasturStieltjes γ (q : ℝ) - marchenkoPasturStieltjes γ E₀| < ε / 3 := by
    have hlt : dist (q : ℝ) E₀ < η := by
      rw [Real.dist_eq]; exact hq_dist.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    simpa [Real.dist_eq] using hη_cont hlt
  have hRq := ((continuous_apply_apply k l).tendsto _).comp (hR_rat q hq_gt)
  have hlam_ev : ∀ᶠ n in atTop, |lam n - E₀| < min (δ / 2) (ε * δ ^ 2 / 6) := by
    simpa [Real.dist_eq] using
      (Metric.tendsto_nhds.mp hlam) (min (δ / 2) (ε * δ ^ 2 / 6)) (by positivity)
  filter_upwards [hV, hWM, hlam_ev, (Metric.tendsto_nhds.mp hRq) (ε / 3) (by positivity)] with
    n hVn hWn hln hRqn
  have hρ1 : ρ ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ ε * δ ^ 2 / 6 := min_le_right _ _
  have hδM : δ ≤ (E₀ - M) / 2 := by
    dsimp only [δ]; linarith [min_le_left (E₀ - M) (E₀ - marchenkoPasturUpperEdge γ)]
  have hE1 : ∀ i, (hW n).eigenvalues i ≤ lam n - δ := fun i ↦ by
    have := (abs_lt.mp (hln.trans_le (min_le_left _ _))).1; linarith [hWn i]
  have hE2 : ∀ i, (hW n).eigenvalues i ≤ (q : ℝ) - δ := fun i ↦ by
    have := (abs_lt.mp hq_dist).1; linarith [hWn i]
  have hlip := norm_entry_resolvent_sub_le hVn (hW n) hδ hE1 hE2 k l
  have hdist_lq : |lam n - (q : ℝ)| < ε * δ ^ 2 / 3 := by
    calc |lam n - (q : ℝ)| = |(lam n - E₀) - ((q : ℝ) - E₀)| := by ring_nf
      _ ≤ |lam n - E₀| + |(q : ℝ) - E₀| := abs_sub _ _
      _ < ε * δ ^ 2 / 6 + ε * δ ^ 2 / 6 :=
          add_lt_add (hln.trans_le (min_le_right _ _)) (hq_dist.trans_le hρ2)
      _ = ε * δ ^ 2 / 3 := by ring
  have hlip_lt : ‖((V n)ᴴ * (W n - (lam n : ℂ) • 1)⁻¹ * V n) k l -
      ((V n)ᴴ * (W n - ((q : ℝ) : ℂ) • 1)⁻¹ * V n) k l‖ < ε / 3 := by
    rw [← Matrix.sub_apply]
    calc ‖((V n)ᴴ * (W n - (lam n : ℂ) • 1)⁻¹ * V n -
            (V n)ᴴ * (W n - ((q : ℝ) : ℂ) • 1)⁻¹ * V n) k l‖
        ≤ |lam n - (q : ℝ)| / δ ^ 2 := hlip
      _ < (ε * δ ^ 2 / 3) / δ ^ 2 := div_lt_div_of_pos_right hdist_lq (sq_pos_of_pos hδ)
      _ = ε / 3 := by field_simp [hδ.ne']
  have hlim_diff :
      ‖(((marchenkoPasturStieltjes γ (q : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)) k l) -
        (((marchenkoPasturStieltjes γ E₀ : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)) k l)‖ < ε / 3 := by
    by_cases hkl : k = l
    · subst hkl; simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hm_close
    · simp [hkl, hε]
  rw [dist_eq_norm] at hRqn ⊢
  calc ‖((V n)ᴴ * (W n - (lam n : ℂ) • 1)⁻¹ * V n) k l -
        ((marchenkoPasturStieltjes γ E₀ : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)) k l‖
      ≤ ‖((V n)ᴴ * (W n - (lam n : ℂ) • 1)⁻¹ * V n) k l -
          ((V n)ᴴ * (W n - ((q : ℝ) : ℂ) • 1)⁻¹ * V n) k l‖ +
        ‖((V n)ᴴ * (W n - ((q : ℝ) : ℂ) • 1)⁻¹ * V n) k l -
          ((marchenkoPasturStieltjes γ (q : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)) k l‖ +
        ‖((marchenkoPasturStieltjes γ (q : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)) k l -
          ((marchenkoPasturStieltjes γ E₀ : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)) k l‖ :=
        (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
          (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hlip_lt hRqn) hlim_diff
    _ = ε := by ring

/-- **Automatic squared-resolvent lifting from rationals**: under the same hypotheses as
`tendsto_resolvent_along_seq_of_rat`,
`V_nᴴ (W_n - λ_n I)⁻² V_n → deriv (marchenkoPasturStieltjes γ) E₀ • 1`. -/
theorem tendsto_resolvent_sq_along_seq_of_rat
    {γ : ℝ} (hγ : 0 < γ)
    (pDim : ℕ → ℕ) (V : ∀ n, Matrix (Fin (pDim n)) (Fin r) ℂ)
    (W : ∀ n, Matrix (Fin (pDim n)) (Fin (pDim n)) ℂ) (hW : ∀ n, (W n).IsHermitian)
    (hV : ∀ᶠ n in atTop, (V n)ᴴ * V n = 1)
    {E₀ : ℝ} (hE₀ : marchenkoPasturUpperEdge γ < E₀)
    (hW_below : ∃ M < E₀, ∀ᶠ n in atTop, ∀ i, (hW n).eigenvalues i ≤ M)
    (hR_rat : ∀ q : ℚ, marchenkoPasturUpperEdge γ < (q : ℝ) →
      Tendsto (fun n ↦ (V n)ᴴ * (W n - ((q : ℝ) : ℂ) • 1)⁻¹ * V n) atTop
        (nhds ((marchenkoPasturStieltjes γ (q : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ))))
    (lam : ℕ → ℝ) (hlam : Tendsto lam atTop (nhds E₀)) :
    Tendsto (fun n ↦ (V n)ᴴ * (W n - (lam n : ℂ) • 1)⁻¹ * (W n - (lam n : ℂ) • 1)⁻¹ * V n)
      atTop (nhds (((deriv (marchenkoPasturStieltjes γ) E₀ : ℝ) : ℂ) •
        (1 : Matrix (Fin r) (Fin r) ℂ))) := by
  obtain ⟨M, hME₀, hWM⟩ := hW_below
  refine tendsto_pi_nhds.mpr fun k ↦ tendsto_pi_nhds.mpr fun l ↦ ?_
  rw [Metric.tendsto_nhds]; intro ε hε
  set δ : ℝ := (E₀ - M) / 3
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hd := (hasDerivAt_marchenkoPasturStieltjes hγ.le hE₀).tendsto_slope_zero_right
  have hd' : Tendsto (fun h : ℝ ↦
      h⁻¹ * (marchenkoPasturStieltjes γ (E₀ + h) - marchenkoPasturStieltjes γ E₀))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv (marchenkoPasturStieltjes γ) E₀)) := by
    simpa [smul_eq_mul, (hasDerivAt_marchenkoPasturStieltjes hγ.le hE₀).deriv] using hd
  have hh_ev : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (0 < h ∧ h < ε * δ ^ 3 / 3) ∧
        h⁻¹ * (marchenkoPasturStieltjes γ (E₀ + h) - marchenkoPasturStieltjes γ E₀) ∈
          Metric.ball (deriv (marchenkoPasturStieltjes γ) E₀) (ε / 3) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show 0 < ε * δ ^ 3 / 3 by positivity)),
      hd'.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 3 by positivity))] with h h1 h2 h3
    exact ⟨⟨h1, h2⟩, h3⟩
  obtain ⟨h, ⟨hh_pos, hh_lt⟩, hh_slope⟩ := hh_ev.exists
  have hR_base := tendsto_resolvent_along_seq_of_rat hγ pDim V W hW hV hE₀ ⟨M, hME₀, hWM⟩ hR_rat
    lam hlam
  have hR_shift := tendsto_resolvent_along_seq_of_rat hγ pDim V W hW hV (by linarith)
    ⟨M, by linarith, hWM⟩ hR_rat (fun n ↦ lam n + h) (hlam.add tendsto_const_nhds)
  set dq : ℝ := h⁻¹ * (marchenkoPasturStieltjes γ (E₀ + h) - marchenkoPasturStieltjes γ E₀)
  have hquot_lim : Tendsto (fun n ↦ ((h : ℂ)⁻¹ •
      ((V n)ᴴ * (W n - ((lam n + h : ℝ) : ℂ) • 1)⁻¹ * V n -
        (V n)ᴴ * (W n - (lam n : ℂ) • 1)⁻¹ * V n)) k l) atTop
      (nhds (((dq : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)) k l)) := by
    have hmat := (hR_shift.sub hR_base).const_smul (h : ℂ)⁻¹
    have hlim_eq : (h : ℂ)⁻¹ •
        ((marchenkoPasturStieltjes γ (E₀ + h) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) -
          (marchenkoPasturStieltjes γ E₀ : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)) =
        (dq : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
      rw [← sub_smul, smul_smul]; congr 1; dsimp only [dq]; push_cast; ring
    rw [hlim_eq] at hmat
    exact ((continuous_apply_apply k l).tendsto _).comp hmat
  have hlam_ev : ∀ᶠ n in atTop, |lam n - E₀| < δ := by
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp hlam) δ hδ
  filter_upwards [hV, hWM, hlam_ev,
    (Metric.tendsto_nhds.mp hquot_lim) (ε / 3) (by positivity)] with n hVn hWn hln hqn
  have hE1 : ∀ i, (hW n).eigenvalues i ≤ lam n - δ := fun i ↦ by
    have h1 := (abs_lt.mp hln).1
    have hδ_eq : δ = (E₀ - M) / 3 := rfl
    linarith [hWn i, hδ_eq]
  have hE2 : ∀ i, (hW n).eigenvalues i ≤ lam n + h - δ := fun i ↦ by linarith [hE1 i]
  have hstep1 : ‖((V n)ᴴ * (W n - (lam n : ℂ) • 1)⁻¹ * (W n - (lam n : ℂ) • 1)⁻¹ * V n) k l -
      ((h : ℂ)⁻¹ • ((V n)ᴴ * (W n - ((lam n + h : ℝ) : ℂ) • 1)⁻¹ * V n -
        (V n)ᴴ * (W n - (lam n : ℂ) • 1)⁻¹ * V n)) k l‖ < ε / 3 := by
    rw [← Matrix.sub_apply]
    calc _ ≤ |h| / δ ^ 3 :=
          norm_entry_resolvent_sq_sub_div_le hVn (hW n) hδ hh_pos.ne' hE1 hE2 k l
      _ = h / δ ^ 3 := by rw [abs_of_pos hh_pos]
      _ < (ε * δ ^ 3 / 3) / δ ^ 3 := div_lt_div_of_pos_right hh_lt (pow_pos hδ 3)
      _ = ε / 3 := by field_simp [hδ.ne']
  have hstep3 : ‖(((dq : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)) k l) -
      (((deriv (marchenkoPasturStieltjes γ) E₀ : ℝ) : ℂ) •
        (1 : Matrix (Fin r) (Fin r) ℂ)) k l‖ < ε / 3 := by
    by_cases hkl : k = l
    · subst hkl
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      simpa [dq, Metric.mem_ball, Real.dist_eq] using hh_slope
    · simp [hkl, hε]
  rw [dist_eq_norm] at hqn ⊢
  calc ‖((V n)ᴴ * (W n - (lam n : ℂ) • 1)⁻¹ * (W n - (lam n : ℂ) • 1)⁻¹ * V n) k l -
        (((deriv (marchenkoPasturStieltjes γ) E₀ : ℝ) : ℂ) •
          (1 : Matrix (Fin r) (Fin r) ℂ)) k l‖
      ≤ ‖((V n)ᴴ * (W n - (lam n : ℂ) • 1)⁻¹ * (W n - (lam n : ℂ) • 1)⁻¹ * V n) k l -
          ((h : ℂ)⁻¹ • ((V n)ᴴ * (W n - ((lam n + h : ℝ) : ℂ) • 1)⁻¹ * V n -
            (V n)ᴴ * (W n - (lam n : ℂ) • 1)⁻¹ * V n)) k l‖ +
        ‖((h : ℂ)⁻¹ • ((V n)ᴴ * (W n - ((lam n + h : ℝ) : ℂ) • 1)⁻¹ * V n -
            (V n)ᴴ * (W n - (lam n : ℂ) • 1)⁻¹ * V n)) k l -
          ((dq : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)) k l‖ +
        ‖((dq : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)) k l -
          (((deriv (marchenkoPasturStieltjes γ) E₀ : ℝ) : ℂ) •
            (1 : Matrix (Fin r) (Fin r) ℂ)) k l‖ :=
        (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
          (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hstep1 hqn) hstep3
    _ = ε := by ring

/-! ### Part 2: Master deterministic BBP phase-transition sequence theorems -/

private lemma posSemidef_smul_one_sub_of_sum_norm_le {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hH : H.IsHermitian) {δ : ℝ} (hδ : ∑ i : Fin m, ∑ j : Fin m, ‖H i j‖ ≤ δ) :
    ((δ : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - H).PosSemidef := by
  set M := (δ : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - H
  have hM : M.IsHermitian :=
    ((Matrix.isHermitian_one (α := ℂ) (n := Fin m)).smul (Complex.conj_ofReal δ)).sub hH
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM fun x ↦ ?_
  have hre_nonneg : 0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re := by
    dsimp only [M]
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
    have h1 : (star x ⬝ᵥ (((δ : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ x)).re =
        δ * ∑ k : Fin m, ‖x k‖ ^ 2 := by
      have hterm (k : Fin m) : (star (x k) * ((δ : ℂ) * x k)).re = δ * ‖x k‖ ^ 2 := by
        rw [mul_left_comm, Complex.star_def, RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal,
          ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.star_apply, Pi.smul_apply,
        smul_eq_mul, Complex.re_sum, hterm, ← Finset.mul_sum]
    have h2 : |(star x ⬝ᵥ (H *ᵥ x)).re| ≤ δ * ∑ k : Fin m, ‖x k‖ ^ 2 := by
      have hnorm : ‖star x ⬝ᵥ (H *ᵥ x)‖ ≤ (∑ i, ∑ j, ‖H i j‖) * ∑ k, ‖x k‖ ^ 2 := by
        calc ‖star x ⬝ᵥ (H *ᵥ x)‖
            ≤ ∑ i, ‖star (x i) * ∑ j, H i j * x j‖ := norm_sum_le _ _
          _ ≤ ∑ i, ∑ j, ‖H i j‖ * (‖x i‖ * ‖x j‖) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [norm_mul, norm_star]
              calc ‖x i‖ * ‖∑ j, H i j * x j‖
                  ≤ ‖x i‖ * ∑ j, ‖H i j * x j‖ :=
                    mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
                _ = ∑ j, ‖H i j‖ * (‖x i‖ * ‖x j‖) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun j _ ↦ by rw [norm_mul]; ring
          _ ≤ ∑ i, ∑ j, ‖H i j‖ * ∑ k, ‖x k‖ ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              have hi : ‖x i‖ ^ 2 ≤ ∑ k, ‖x k‖ ^ 2 :=
                Finset.single_le_sum (f := fun k ↦ ‖x k‖ ^ 2)
                  (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
              have hj : ‖x j‖ ^ 2 ≤ ∑ k, ‖x k‖ ^ 2 :=
                Finset.single_le_sum (f := fun k ↦ ‖x k‖ ^ 2)
                  (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
              nlinarith [sq_nonneg (‖x i‖ - ‖x j‖)]
          _ = (∑ i, ∑ j, ‖H i j‖) * ∑ k, ‖x k‖ ^ 2 := by simp only [← Finset.sum_mul]
      exact (Complex.abs_re_le_norm _).trans
        (hnorm.trans (mul_le_mul_of_nonneg_right hδ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    rw [h1]; linarith [(abs_le.mp h2).2]
  have him_zero : (star x ⬝ᵥ (M *ᵥ x)).im = 0 := by
    have hconj : star (star x ⬝ᵥ (M *ᵥ x)) = star x ⬝ᵥ (M *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hMij : star (M j i) = M i j := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.eq i) j
      rw [hMij]; ring
    exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hconj)
  rw [Complex.le_def]; exact ⟨hre_nonneg, him_zero.symm⟩

private lemma card_eigenvalues₀_lt_zero_of_tendsto_diagonal {m : ℕ}
    {A : ℕ → Matrix (Fin m) (Fin m) ℂ} (hA : ∀ n, (A n).IsHermitian)
    {d : Fin m → ℝ} (hd : ∀ k, d k ≠ 0)
    (hlim : Tendsto A atTop (nhds (Matrix.diagonal (fun k ↦ (d k : ℂ))))) :
    ∀ᶠ n in atTop, #{k : Fin (Fintype.card (Fin m)) | (hA n).eigenvalues₀ k < 0} =
      #{k : Fin m | d k < 0} := by
  classical
  by_cases hm : m = 0
  · subst hm; exact Eventually.of_forall fun _ ↦ by simp
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
  set S_abs : Finset ℝ := Finset.univ.image (fun k : Fin m ↦ |d k|)
  set δ : ℝ := S_abs.min' (hne.image _) / 2
  have hδ_pos : 0 < δ := by
    obtain ⟨k₀, _, hk₀⟩ := Finset.mem_image.mp (Finset.min'_mem S_abs (hne.image _))
    dsimp only [δ]; rw [← hk₀]; exact half_pos (abs_pos.mpr (hd k₀))
  have hδ_lt (k : Fin m) : δ < |d k| := by
    have hle : S_abs.min' (hne.image _) ≤ |d k| :=
      Finset.min'_le S_abs _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    dsimp only [δ]; linarith [abs_pos.mpr (hd k)]
  set D : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal (fun k ↦ (d k : ℂ))
  have hD : D.IsHermitian := Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext k; simp)
  have hD_card : #{k : Fin (Fintype.card (Fin m)) | hD.eigenvalues₀ k < 0} =
      #{k : Fin m | d k < 0} := by
    have hroots : Multiset.map hD.eigenvalues Finset.univ.val =
        Multiset.map d Finset.univ.val := by
      apply Multiset.map_injective (RCLike.ofReal_injective (K := ℂ))
      rw [Multiset.map_map, Multiset.map_map, ← hD.roots_charpoly_eq_eigenvalues,
        Matrix.charpoly_diagonal]
      have hpr := Polynomial.roots_multiset_prod_X_sub_C
        (Finset.univ.val.map fun k : Fin m ↦ (d k : ℂ))
      simp only [RCLike.ofReal_eq_complex_ofReal]
      rw [show (∏ k : Fin m, (Polynomial.X - Polynomial.C (d k : ℂ))) =
          (Multiset.map (fun a : ℂ ↦ Polynomial.X - Polynomial.C a)
            (Finset.univ.val.map fun k : Fin m ↦ (d k : ℂ))).prod by
        rw [Multiset.map_map, Finset.prod_eq_multiset_prod]; rfl, hpr]
      rfl
    have hcount := congrArg (Multiset.countP (fun x : ℝ ↦ x < 0)) hroots
    rw [Multiset.countP_map, Multiset.countP_map] at hcount
    rw [card_filter_eigenvalues₀_eq hD (· < 0)]
    simpa only [Multiset.countP_eq_card_filter, Finset.card_def, Finset.filter_val,
      Function.comp_def] using hcount
  have hD_gap (k : Fin (Fintype.card (Fin m))) : δ < |hD.eigenvalues₀ k| := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
    have hmem : (hD.eigenvalues₀ k : ℂ) ∈ spectrum ℂ D := by
      rw [hD.spectrum_eq_image_range]
      exact ⟨hD.eigenvalues (e k), ⟨e k, rfl⟩, by
        rw [hD.eigenvalues_apply_equivOfCardEq]; rfl⟩
    have hspecD : spectrum ℂ D = Set.range (fun j : Fin m ↦ (d j : ℂ)) := by
      ext z; constructor
      · intro hz; by_contra hnot
        have hdet : IsUnit ((z • (1 : Matrix (Fin m) (Fin m) ℂ) - D).det) := by
          rw [show z • (1 : Matrix (Fin m) (Fin m) ℂ) - D =
              Matrix.diagonal (fun j ↦ z - (d j : ℂ)) by
            ext a b; by_cases hab : a = b <;> simp [D, hab],
            Matrix.det_diagonal, isUnit_iff_ne_zero]
          refine Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ hnot ⟨j, (sub_eq_zero.mp h0).symm⟩
        exact spectrum.notMem_iff.mpr
          (by simpa [Algebra.algebraMap_eq_smul_one] using
            (Matrix.isUnit_iff_isUnit_det _).mpr hdet) hz
      · rintro ⟨j, rfl⟩
        rw [spectrum.mem_iff]; intro hu
        have hdet0 : ((d j : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - D).det = 0 := by
          rw [show (d j : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - D =
              Matrix.diagonal (fun l ↦ (d j : ℂ) - (d l : ℂ)) by
            ext a b; by_cases hab : a = b <;> simp [D, hab], Matrix.det_diagonal]
          exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
        exact ((Matrix.isUnit_iff_isUnit_det _).mp
          (by simpa [Algebra.algebraMap_eq_smul_one] using hu)).ne_zero hdet0
    rw [hspecD] at hmem
    obtain ⟨j, hj⟩ := hmem
    rw [← Complex.ofReal_injective hj]; exact hδ_lt j
  have hsum_lim : Tendsto (fun n ↦ ∑ i : Fin m, ∑ j : Fin m, ‖(A n - D) i j‖) atTop (nhds 0) := by
    have h0 : (∑ _i : Fin m, ∑ _j : Fin m, (0 : ℝ)) = 0 := by simp
    rw [← h0]; refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
    have hij : Tendsto (fun n ↦ A n i j) atTop (nhds (D i j)) :=
      (continuous_apply_apply i j).tendsto D |>.comp hlim
    simpa [sub_self] using (hij.sub (tendsto_const_nhds (x := D i j))).norm
  have hshift (H : Matrix (Fin m) (Fin m) ℂ) (hH : H.IsHermitian) (c : ℝ) :
      (hH.add ((Matrix.isHermitian_one (α := ℂ) (n := Fin m)).smul
        (Complex.conj_ofReal c))).eigenvalues₀ = fun k ↦ hH.eigenvalues₀ k + c := by
    have h1 : H + (c : ℂ) • 1 = H - ((-c : ℝ) : ℂ) • 1 := by simp [sub_eq_add_neg]
    have h2 := Matrix.IsHermitian.bbp_eigs0_eq_of_charpoly_eq
      (hH.add ((Matrix.isHermitian_one (α := ℂ) (n := Fin m)).smul (Complex.conj_ofReal c)))
      (hH.sub ((Matrix.isHermitian_one (α := ℂ) (n := Fin m)).smul (Complex.conj_ofReal (-c))))
      (congrArg Matrix.charpoly h1)
    rw [h2, eigenvalues₀_sub_ofReal_smul_one hH (-c)]; funext k; ring
  filter_upwards [hsum_lim.eventually (ge_mem_nhds hδ_pos)] with n hn
  have hpsd1 : ((δ : ℂ) • 1 - (A n - D)).PosSemidef :=
    posSemidef_smul_one_sub_of_sum_norm_le ((hA n).sub hD) hn
  have hpsd2 : ((δ : ℂ) • 1 - (D - A n)).PosSemidef := by
    refine posSemidef_smul_one_sub_of_sum_norm_le (hD.sub (hA n)) ?_
    simpa [norm_sub_rev] using hn
  rw [← hD_card]; congr 1; ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hup : (hA n).eigenvalues₀ k ≤ hD.eigenvalues₀ k + δ := by
    have hle := Matrix.IsHermitian.eigenvalues₀_le_of_posSemidef_sub (hA n)
      (hD.add ((Matrix.isHermitian_one (α := ℂ) (n := Fin m)).smul (Complex.conj_ofReal δ)))
      (by convert hpsd1 using 1; abel) k
    rwa [hshift D hD δ] at hle
  have hlo : hD.eigenvalues₀ k ≤ (hA n).eigenvalues₀ k + δ := by
    have hle := Matrix.IsHermitian.eigenvalues₀_le_of_posSemidef_sub hD
      ((hA n).add ((Matrix.isHermitian_one (α := ℂ) (n := Fin m)).smul (Complex.conj_ofReal δ)))
      (by convert hpsd2 using 1; abel) k
    rwa [hshift (A n) (hA n) δ] at hle
  have hgap := hD_gap k
  constructor
  · intro hlt; by_contra hge; push Not at hge
    rw [abs_of_nonneg hge] at hgap; linarith
  · intro hlt; rw [abs_of_neg hlt] at hgap; linarith

private lemma card_fin_lt (j : Fin r) : #{m : Fin r | m < j} = (j : ℕ) := by
  rw [← Finset.card_range (j : ℕ)]
  refine Finset.card_bij (fun m _ ↦ (m : ℕ)) (fun m hm ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact Finset.mem_range.mpr hm
  · rw [Finset.mem_range] at hk
    refine ⟨⟨k, hk.trans j.isLt⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    exact hk

private lemma card_fin_le (j : Fin r) : #{m : Fin r | m ≤ j} = (j : ℕ) + 1 := by
  rw [← Finset.card_range ((j : ℕ) + 1)]
  refine Finset.card_bij (fun m _ ↦ (m : ℕ)) (fun m hm ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
  · rw [Finset.mem_range] at hk
    refine ⟨⟨k, lt_of_lt_of_le hk j.isLt⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    omega

/-- **Master deterministic BBP eigenvalue convergence theorem**: for any `γ > 0`, strictly
decreasing spikes `θ : Fin r → ℝ` with `∀ j, -1 < θ j` (allowing supercritical, critical,
subcritical, zero, and negative spikes), if `pDim n → ∞`, the top bulk eigenvalues `λ_k(W_n)`
converge to `a_+(γ)` for every fixed `k`, `V_nᴴ V_n = 1` eventually, and
`V_nᴴ (W_n - q I)⁻¹ V_n → m_γ(q) • 1` at every rational `q > a_+(γ)`, then for every `j : Fin r`,
`λ_j(Q_n) → bbpTopEigenvalue γ (θ j)`. -/
theorem tendsto_spiked_eigenvalues₀_bbp
    {γ : ℝ} (hγ : 0 < γ) {θ : Fin r → ℝ} (hanti : StrictAnti θ) (hθ_gt : ∀ j, -1 < θ j)
    (pDim : ℕ → ℕ) (hpDim : Tendsto pDim atTop atTop)
    (V : ∀ n, Matrix (Fin (pDim n)) (Fin r) ℂ)
    (W : ∀ n, Matrix (Fin (pDim n)) (Fin (pDim n)) ℂ) (hW : ∀ n, (W n).PosSemidef)
    (hV : ∀ᶠ n in atTop, (V n)ᴴ * V n = 1)
    (hW_edge : ∀ k : ℕ, Tendsto (fun n ↦
      if hk : k < pDim n then (hW n).isHermitian.eigenvalues₀ ⟨k, by simpa using hk⟩ else 0)
      atTop (nhds (marchenkoPasturUpperEdge γ)))
    (hR_rat : ∀ q : ℚ, marchenkoPasturUpperEdge γ < (q : ℝ) →
      Tendsto (fun n ↦ (V n)ᴴ * (W n - ((q : ℝ) : ℂ) • 1)⁻¹ * V n) atTop
        (nhds ((marchenkoPasturStieltjes γ (q : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ))))
    (j : Fin r) :
    Tendsto (fun n ↦
      if hj : (j : ℕ) < pDim n then
        (Matrix.isHermitian_sqrt_mul_mul_sqrt (Matrix.multiSpikedCovariance 1 θ (V n))
          (hW n).isHermitian).eigenvalues₀ ⟨j, by simpa using hj⟩
      else 0) atTop (nhds (bbpTopEigenvalue γ (θ j))) := by
  classical
  set S_nz : Finset (Fin r) := Finset.univ.filter fun m ↦ θ m ≠ 0
  set r' : ℕ := S_nz.card
  let e_nz : Fin r' ≃o S_nz := S_nz.orderIsoOfFin rfl
  let ι : Fin r' → Fin r := fun l ↦ (e_nz l).1
  have hι_mono : StrictMono ι := fun a b hab ↦ e_nz.strictMono hab
  set θ' : Fin r' → ℝ := fun l ↦ θ (ι l)
  set V' : ∀ n, Matrix (Fin (pDim n)) (Fin r') ℂ := fun n ↦ Matrix.of fun i l ↦ V n i (ι l)
  have hθ'_gt : ∀ l, -1 < θ' l := fun l ↦ hθ_gt (ι l)
  have hθ'_ne : ∀ l, θ' l ≠ 0 := fun l ↦ (Finset.mem_filter.mp (e_nz l).2).2
  have hV' : ∀ᶠ n in atTop, (V' n)ᴴ * V' n = 1 := by
    filter_upwards [hV] with n hVn
    ext a b
    have h := congrFun (congrFun hVn (ι a)) (ι b)
    by_cases hab : a = b
    · subst hab
      simpa [V', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] using h
    · have hne : ι a ≠ ι b := fun heq ↦ hab (hι_mono.injective heq)
      simpa [V', Matrix.mul_apply, Matrix.conjTranspose_apply, hab, hne] using h
  have hcov_eq (n : ℕ) :
      Matrix.multiSpikedCovariance 1 θ (V n) = Matrix.multiSpikedCovariance 1 θ' (V' n) := by
    rw [Matrix.multiSpikedCovariance_def, Matrix.multiSpikedCovariance_def]
    congr 1; ext a b
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      RCLike.ofReal_eq_complex_ofReal, V', θ', Matrix.of_apply]
    have himg : Finset.univ.image ι = S_nz := by
      ext m; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨l, hl⟩ ↦ hl ▸ (e_nz l).2, fun hm ↦ ⟨e_nz.symm ⟨m, hm⟩, by simp [ι]⟩⟩
    symm
    rw [← Finset.sum_image (f := fun m ↦ V n a m * (θ m : ℂ) * star (V n b m))
      (fun x _ y _ h ↦ hι_mono.injective h), himg]
    refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ ?_
    have h0 : θ m = 0 := by simpa [S_nz] using hm
    simp [h0]
  have hR'_rat : ∀ q : ℚ, marchenkoPasturUpperEdge γ < (q : ℝ) →
      Tendsto (fun n ↦ (V' n)ᴴ * (W n - ((q : ℝ) : ℂ) • 1)⁻¹ * V' n) atTop
        (nhds ((marchenkoPasturStieltjes γ (q : ℝ) : ℂ) • (1 : Matrix (Fin r') (Fin r') ℂ))) := by
    intro q hq
    refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
    have h : Tendsto (fun n ↦ ((V n)ᴴ * (W n - ((q : ℝ) : ℂ) • 1)⁻¹ * V n) (ι a) (ι b)) atTop
        (nhds (((marchenkoPasturStieltjes γ (q : ℝ) : ℂ) •
          (1 : Matrix (Fin r) (Fin r) ℂ)) (ι a) (ι b))) :=
      ((continuous_apply_apply (ι a) (ι b)).tendsto _).comp (hR_rat q hq)
    have hentry (n : ℕ) : ((V' n)ᴴ * (W n - ((q : ℝ) : ℂ) • 1)⁻¹ * V' n) a b =
        ((V n)ᴴ * (W n - ((q : ℝ) : ℂ) • 1)⁻¹ * V n) (ι a) (ι b) := by
      simp [V', Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp_rw [hentry]
    by_cases hab : a = b
    · subst hab; simpa using h
    · have hne : ι a ≠ ι b := fun heq ↦ hab (hι_mono.injective heq)
      simpa [hab, hne] using h
  have hW_below : ∀ E : ℝ, marchenkoPasturUpperEdge γ < E →
      ∃ M < E, ∀ᶠ n in atTop, ∀ i, (hW n).isHermitian.eigenvalues i ≤ M := by
    intro E hE
    refine ⟨(marchenkoPasturUpperEdge γ + E) / 2, by linarith, ?_⟩
    filter_upwards [hpDim.eventually (Filter.eventually_gt_atTop 0),
      (hW_edge 0).eventually (ge_mem_nhds (show marchenkoPasturUpperEdge γ <
        (marchenkoPasturUpperEdge γ + E) / 2 by linarith))] with n hp0 htop i
    have h0 : 0 < pDim n := hp0
    simp only [h0, dite_true] at htop
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (pDim n))))
    have hi : (hW n).isHermitian.eigenvalues i = (hW n).isHermitian.eigenvalues₀ (e.symm i) := by
      rw [← (hW n).isHermitian.eigenvalues_apply_equivOfCardEq (e.symm i), e.apply_symm_apply]
    rw [hi]; exact ((hW n).isHermitian.eigenvalues₀_antitone (Nat.zero_le _)).trans htop
  have hcount_at : ∀ E : ℝ, marchenkoPasturUpperEdge γ < E →
      (∀ m : Fin r, Real.sqrt γ < θ m → E ≠ bbpOutlier γ (θ m)) →
      ∀ᶠ n in atTop,
        #{i : Fin (Fintype.card (Fin (pDim n))) |
          E < (Matrix.isHermitian_sqrt_mul_mul_sqrt (Matrix.multiSpikedCovariance 1 θ (V n))
            (hW n).isHermitian).eigenvalues₀ i} =
        #{m : Fin r | Real.sqrt γ < θ m ∧ E < bbpOutlier γ (θ m)} := by
    intro E hE hE_avoid
    have hE_pos : 0 < E := (marchenkoPasturUpperEdge_pos γ).trans hE
    obtain ⟨M, hME, hWM⟩ := hW_below E hE
    have hR_E := tendsto_resolvent_along_seq_of_rat hγ pDim V' W (fun n ↦ (hW n).isHermitian)
      hV' hE ⟨M, hME, hWM⟩ hR'_rat (fun _ ↦ E) tendsto_const_nhds
    set d : Fin r' → ℝ := fun l ↦ (θ' l)⁻¹ + 1 - marchenkoPasturMasterFun γ E
    have hSec_lim : Tendsto (fun n ↦ bbpSecularMatrix θ' (V' n) (W n) (E : ℂ)) atTop
        (nhds (Matrix.diagonal (fun l ↦ (d l : ℂ)))) := by
      have hdiag : Matrix.diagonal (fun l : Fin r' ↦ (((θ' l)⁻¹ + 1 : ℝ) : ℂ)) +
          (E : ℂ) • ((marchenkoPasturStieltjes γ E : ℂ) • (1 : Matrix (Fin r') (Fin r') ℂ)) =
          Matrix.diagonal (fun l ↦ (d l : ℂ)) := by
        ext a b; by_cases hab : a = b
        · subst hab
          simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
            Matrix.one_apply_eq, smul_eq_mul, mul_one, d, marchenkoPasturMasterFun_def]
          push_cast; ring
        · simp [hab]
      simp_rw [bbpSecularMatrix_def]
      rw [← hdiag]
      exact tendsto_const_nhds.add (hR_E.const_smul (E : ℂ))
    have hmf_mem : marchenkoPasturMasterFun γ E ∈ Set.Ioo 1 (1 + (Real.sqrt γ)⁻¹) := by
      rw [← image_marchenkoPasturMasterFun_Ioi hγ]; exact ⟨E, hE, rfl⟩
    have hinv_lt_neg_one (l : Fin r') (hneg : θ' l < 0) : (θ' l)⁻¹ < -1 := by
      have hmul := mul_lt_mul_of_neg_left (hθ'_gt l) (inv_lt_zero.mpr hneg)
      rw [inv_mul_cancel₀ hneg.ne] at hmul; linarith
    have hd_ne (l : Fin r') : d l ≠ 0 := by
      dsimp only [d]
      by_cases hneg : θ' l < 0
      · linarith [hinv_lt_neg_one l hneg, hmf_mem.1]
      · push Not at hneg
        have hpos : 0 < θ' l := lt_of_le_of_ne hneg (hθ'_ne l).symm
        by_cases hsup : Real.sqrt γ < θ' l
        · intro h0
          have heq : marchenkoPasturMasterFun γ E =
              marchenkoPasturMasterFun γ (bbpOutlier γ (θ' l)) := by
            rw [marchenkoPasturMasterFun_bbpOutlier hγ.le hsup]; linarith
          exact hE_avoid (ι l) hsup
            ((strictAntiOn_Ici_marchenkoPasturMasterFun hγ).injOn hE.le
              (marchenkoPasturUpperEdge_lt_bbpOutlier hγ.le hsup).le heq)
        · push Not at hsup
          have hinv : (Real.sqrt γ)⁻¹ ≤ (θ' l)⁻¹ := inv_anti₀ hpos hsup
          linarith [hmf_mem.2]
    have hd_lt_iff (l : Fin r') : d l < 0 ↔
        θ' l < 0 ∨ (Real.sqrt γ < θ' l ∧ E < bbpOutlier γ (θ' l)) := by
      dsimp only [d]; constructor
      · intro hlt
        by_cases hneg : θ' l < 0
        · exact Or.inl hneg
        · right; push Not at hneg
          have hpos : 0 < θ' l := lt_of_le_of_ne hneg (hθ'_ne l).symm
          have hsup : Real.sqrt γ < θ' l := by
            by_contra hle; push Not at hle
            have := inv_anti₀ hpos hle; linarith [hmf_mem.2]
          refine ⟨hsup, ?_⟩
          by_contra hge; push Not at hge
          have hanti_mf := (strictAntiOn_Ici_marchenkoPasturMasterFun hγ).antitoneOn
            (marchenkoPasturUpperEdge_lt_bbpOutlier hγ.le hsup).le hE.le hge
          rw [marchenkoPasturMasterFun_bbpOutlier hγ.le hsup] at hanti_mf
          linarith
      · rintro (hneg | ⟨hsup, hElt⟩)
        · linarith [hinv_lt_neg_one l hneg, hmf_mem.1]
        · have hmf := strictAntiOn_Ici_marchenkoPasturMasterFun hγ hE.le
            (marchenkoPasturUpperEdge_lt_bbpOutlier hγ.le hsup).le hElt
          rw [marchenkoPasturMasterFun_bbpOutlier hγ.le hsup] at hmf; linarith
    have hcard_d : #{l : Fin r' | d l < 0} =
        #{m : Fin r | Real.sqrt γ < θ m ∧ E < bbpOutlier γ (θ m)} + #{l : Fin r' | θ' l < 0} := by
      have hdisj : Disjoint (Finset.univ.filter fun l : Fin r' ↦ θ' l < 0)
          (Finset.univ.filter fun l : Fin r' ↦ Real.sqrt γ < θ' l ∧ E < bbpOutlier γ (θ' l)) :=
        Finset.disjoint_filter.mpr fun l _ h1 h2 ↦ by linarith [Real.sqrt_nonneg γ, h2.1]
      have hunion : (Finset.univ.filter fun l : Fin r' ↦ d l < 0) =
          (Finset.univ.filter fun l : Fin r' ↦ θ' l < 0) ∪
          (Finset.univ.filter fun l : Fin r' ↦ Real.sqrt γ < θ' l ∧ E < bbpOutlier γ (θ' l)) := by
        ext l; simp [hd_lt_iff]
      rw [hunion, Finset.card_union_of_disjoint hdisj, add_comm]
      congr 1
      refine Finset.card_bij (fun l _ ↦ ι l) (fun l hl ↦ ?_)
        (fun _ _ _ _ h ↦ hι_mono.injective h) (fun m hm ↦ ?_)
      · simpa [θ'] using hl
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        have hm_nz : m ∈ S_nz := Finset.mem_filter.mpr
          ⟨Finset.mem_univ m, ((Real.sqrt_nonneg γ).trans_lt hm.1).ne'⟩
        refine ⟨e_nz.symm ⟨m, hm_nz⟩, ?_, by simp [ι]⟩
        simpa [θ', ι] using hm
    filter_upwards [hV', hWM,
      card_eigenvalues₀_lt_zero_of_tendsto_diagonal
        (fun n ↦ isHermitian_bbpSecularMatrix θ' (V' n) (hW n).isHermitian E) hd_ne hSec_lim] with
      n hV'n hWn hsec_cnt
    have hE_gt : ∀ i, (hW n).isHermitian.eigenvalues i < E := fun i ↦ (hWn i).trans_lt hME
    have hcnt := card_eigenvalues₀_gt_add_card_neg_eq_card_secular_lt hV'n hθ'_gt hθ'_ne
      (hW n).isHermitian hE_pos hE_gt
    have heig_eq : (Matrix.isHermitian_sqrt_mul_mul_sqrt (Matrix.multiSpikedCovariance 1 θ (V n))
        (hW n).isHermitian).eigenvalues₀ =
      (Matrix.isHermitian_sqrt_mul_mul_sqrt (Matrix.multiSpikedCovariance 1 θ' (V' n))
        (hW n).isHermitian).eigenvalues₀ :=
      Matrix.IsHermitian.bbp_eigs0_eq_of_charpoly_eq _ _ (by rw [hcov_eq n])
    rw [heig_eq]; omega
  rw [Metric.tendsto_nhds]; intro ε hε
  by_cases hj_sup : Real.sqrt γ < θ j
  · rw [bbpTopEigenvalue_of_gt hj_sup]
    set lamStar := bbpOutlier γ (θ j)
    have hlam_gt : marchenkoPasturUpperEdge γ < lamStar :=
      marchenkoPasturUpperEdge_lt_bbpOutlier hγ.le hj_sup
    have hsep : ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ marchenkoPasturUpperEdge γ < lamStar - δ ∧
        ∀ m : Fin r, Real.sqrt γ < θ m → m ≠ j → δ < |bbpOutlier γ (θ m) - lamStar| := by
      set S_other : Finset (Fin r) := Finset.univ.filter fun m ↦ Real.sqrt γ < θ m ∧ m ≠ j
      by_cases hne : S_other.Nonempty
      · set S_img : Finset ℝ := S_other.image fun m ↦ |bbpOutlier γ (θ m) - lamStar|
        set g := S_img.min' (hne.image _)
        have hg_pos : 0 < g := by
          obtain ⟨m, hm, hmg⟩ := Finset.mem_image.mp (Finset.min'_mem S_img (hne.image _))
          dsimp only [g]; rw [← hmg]; obtain ⟨_, hms, hmj⟩ := Finset.mem_filter.mp hm
          exact abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ hmj (hanti.injective
            (by have := congrArg (bbpInverseSpike γ) heq
                rwa [bbpInverseSpike_bbpOutlier hγ.le hms,
                  bbpInverseSpike_bbpOutlier hγ.le hj_sup] at this)))
        have hδ_le_half :
            min (min (ε / 2) ((lamStar - marchenkoPasturUpperEdge γ) / 2)) (g / 2) ≤
              (lamStar - marchenkoPasturUpperEdge γ) / 2 :=
          (min_le_left _ _).trans (min_le_right _ _)
        refine ⟨min (min (ε / 2) ((lamStar - marchenkoPasturUpperEdge γ) / 2)) (g / 2),
          by positivity,
          (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε)),
          by linarith, fun m hms hmj ↦ ?_⟩
        have hle : g ≤ |bbpOutlier γ (θ m) - lamStar| := Finset.min'_le S_img _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hms, hmj⟩))
        have hδ_le_g :=
          min_le_right (min (ε / 2) ((lamStar - marchenkoPasturUpperEdge γ) / 2)) (g / 2)
        linarith
      · refine ⟨min (ε / 2) ((lamStar - marchenkoPasturUpperEdge γ) / 2), by positivity,
          (min_le_left _ _).trans_lt (half_lt_self hε),
          by linarith [min_le_right (ε / 2) ((lamStar - marchenkoPasturUpperEdge γ) / 2)],
          fun m hms hmj ↦ False.elim (hne ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hms, hmj⟩⟩)⟩
    obtain ⟨δ, hδ_pos, hδ_lt, hElo_gt, hδ_sep⟩ := hsep
    set Elo := lamStar - δ
    set Ehi := lamStar + δ
    have hEhi_gt : marchenkoPasturUpperEdge γ < Ehi := by dsimp only [Ehi]; linarith
    have hout_mono : ∀ {a b : Fin r}, Real.sqrt γ < θ a → Real.sqrt γ < θ b →
        (bbpOutlier γ (θ b) < bbpOutlier γ (θ a) ↔ a < b) := by
      intro a b ha hb
      have h1 := (bbpOutlierOrderIso hγ.le).lt_iff_lt (x := ⟨θ b, hb⟩) (y := ⟨θ a, ha⟩)
      rw [Subtype.mk_lt_mk, ← Subtype.coe_lt_coe, bbpOutlierOrderIso_apply,
        bbpOutlierOrderIso_apply] at h1
      exact h1.trans hanti.lt_iff_gt
    have hcnt_lo := hcount_at Elo hElo_gt fun m hms h0 ↦ by
      by_cases hmj : m = j
      · subst hmj; dsimp only [Elo] at h0; linarith
      · have := hδ_sep m hms hmj; rw [← h0] at this
        dsimp only [Elo] at this
        rw [show lamStar - δ - lamStar = -δ by ring, abs_neg, abs_of_pos hδ_pos] at this
        exact lt_irrefl _ this
    have hcnt_hi := hcount_at Ehi hEhi_gt fun m hms h0 ↦ by
      by_cases hmj : m = j
      · subst hmj; dsimp only [Ehi] at h0; linarith
      · have := hδ_sep m hms hmj; rw [← h0] at this
        dsimp only [Ehi] at this
        rw [show lamStar + δ - lamStar = δ by ring, abs_of_pos hδ_pos] at this
        exact lt_irrefl _ this
    have hcard_lo : #{m : Fin r | Real.sqrt γ < θ m ∧ Elo < bbpOutlier γ (θ m)} = (j : ℕ) + 1 := by
      have hset :
          (Finset.univ.filter fun m : Fin r ↦ Real.sqrt γ < θ m ∧ Elo < bbpOutlier γ (θ m)) =
          Finset.univ.filter fun m : Fin r ↦ m ≤ j := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
        · rintro ⟨hms, hlt⟩
          by_contra hnot; push Not at hnot
          have hlt2 : bbpOutlier γ (θ m) < lamStar := (hout_mono hj_sup hms).mpr hnot
          have hsep' := hδ_sep m hms hnot.ne'
          rw [abs_of_neg (sub_neg.mpr hlt2)] at hsep'; dsimp only [Elo] at hlt; linarith
        · intro hle
          have hms : Real.sqrt γ < θ m := hj_sup.trans_le (hanti.antitone hle)
          refine ⟨hms, ?_⟩
          rcases hle.eq_or_lt with rfl | hlt
          · dsimp only [Elo]; linarith
          · have : lamStar < bbpOutlier γ (θ m) := (hout_mono hms hj_sup).mpr hlt
            dsimp only [Elo]; linarith
      rw [hset, card_fin_le]
    have hcard_hi : #{m : Fin r | Real.sqrt γ < θ m ∧ Ehi < bbpOutlier γ (θ m)} = (j : ℕ) := by
      have hset :
          (Finset.univ.filter fun m : Fin r ↦ Real.sqrt γ < θ m ∧ Ehi < bbpOutlier γ (θ m)) =
          Finset.univ.filter fun m : Fin r ↦ m < j := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
        · rintro ⟨hms, hlt⟩
          by_contra hnot; push Not at hnot
          rcases hnot.eq_or_lt with rfl | hgt
          · dsimp only [Ehi] at hlt; linarith
          · have : bbpOutlier γ (θ m) < lamStar := (hout_mono hj_sup hms).mpr hgt
            dsimp only [Ehi] at hlt; linarith
        · intro hlt
          have hms : Real.sqrt γ < θ m := hj_sup.trans (hanti hlt)
          have hgt : lamStar < bbpOutlier γ (θ m) := (hout_mono hms hj_sup).mpr hlt
          have hsep' := hδ_sep m hms hlt.ne
          rw [abs_of_pos (sub_pos.mpr hgt)] at hsep'
          exact ⟨hms, by dsimp only [Ehi]; linarith⟩
      rw [hset, card_fin_lt]
    filter_upwards [hpDim.eventually (Filter.eventually_gt_atTop (j : ℕ)), hcnt_lo, hcnt_hi] with
      n hpn hcm hcp
    have hjn : (j : ℕ) < pDim n := hpn
    simp only [hjn, dite_true]
    set hQn := Matrix.isHermitian_sqrt_mul_mul_sqrt (Matrix.multiSpikedCovariance 1 θ (V n))
      (hW n).isHermitian
    have hgt_lo : Elo < hQn.eigenvalues₀ ⟨j, by simpa using hjn⟩ := by
      refine (Tuple.lt_card_gt_iff_apply_gt_of_antitone hQn.eigenvalues₀_antitone).mp ?_
      rw [hcm, hcard_lo]; simp
    have hle_hi : hQn.eigenvalues₀ ⟨j, by simpa using hjn⟩ ≤ Ehi := by
      by_contra hlt; push Not at hlt
      have h := (Tuple.lt_card_gt_iff_apply_gt_of_antitone hQn.eigenvalues₀_antitone).mpr hlt
      rw [hcp, hcard_hi] at h; exact lt_irrefl _ h
    rw [Real.dist_eq, abs_lt]
    dsimp only [Elo, Ehi] at hgt_lo hle_hi
    exact ⟨by linarith, by linarith⟩
  · push Not at hj_sup
    rw [bbpTopEigenvalue_of_le hj_sup]
    set S_sup : Finset (Fin r) := Finset.univ.filter fun m ↦ Real.sqrt γ < θ m
    have hsep : ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧
        ∀ m : Fin r, Real.sqrt γ < θ m → marchenkoPasturUpperEdge γ + δ < bbpOutlier γ (θ m) := by
      by_cases hne : S_sup.Nonempty
      · set S_img : Finset ℝ :=
          S_sup.image fun m ↦ bbpOutlier γ (θ m) - marchenkoPasturUpperEdge γ
        set g := S_img.min' (hne.image _)
        have hg_pos : 0 < g := by
          obtain ⟨m, hm, hmg⟩ := Finset.mem_image.mp (Finset.min'_mem S_img (hne.image _))
          dsimp only [g]; rw [← hmg]; exact sub_pos.mpr
            (marchenkoPasturUpperEdge_lt_bbpOutlier hγ.le (Finset.mem_filter.mp hm).2)
        refine ⟨min (ε / 2) (g / 2), by positivity, (min_le_left _ _).trans_lt (half_lt_self hε),
          fun m hms ↦ ?_⟩
        have hle : g ≤ bbpOutlier γ (θ m) - marchenkoPasturUpperEdge γ := Finset.min'_le S_img _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hms⟩))
        linarith [min_le_right (ε / 2) (g / 2)]
      · refine ⟨ε / 2, by positivity, half_lt_self hε,
          fun m hms ↦ False.elim (hne ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hms⟩⟩)⟩
    obtain ⟨δ, hδ_pos, hδ_lt, hδ_sep⟩ := hsep
    set Ehi := marchenkoPasturUpperEdge γ + δ
    have hcnt_hi := hcount_at Ehi (by dsimp only [Ehi]; linarith) fun m hms h0 ↦
      (hδ_sep m hms).ne h0
    have hcard_le : #{m : Fin r | Real.sqrt γ < θ m ∧ Ehi < bbpOutlier γ (θ m)} ≤ (j : ℕ) := by
      have hsub :
          (Finset.univ.filter fun m : Fin r ↦ Real.sqrt γ < θ m ∧ Ehi < bbpOutlier γ (θ m)) ⊆
          Finset.univ.filter fun m : Fin r ↦ m < j := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        by_contra hnot; push Not at hnot
        linarith [hanti.antitone hnot, hm.1]
      exact (Finset.card_le_card hsub).trans_eq (card_fin_lt j)
    filter_upwards [hpDim.eventually (Filter.eventually_gt_atTop ((j : ℕ) + r)), hV, hcnt_hi,
      (Metric.tendsto_nhds.mp (hW_edge ((j : ℕ) + r))) ε hε] with n hpn hVn hcp hWed
    have hjn : (j : ℕ) < pDim n := lt_of_le_of_lt (Nat.le_add_right _ r) hpn
    have hkr : (j : ℕ) + r < pDim n := hpn
    simp only [hjn, hkr, dite_true] at hWed ⊢
    set hQn := Matrix.isHermitian_sqrt_mul_mul_sqrt (Matrix.multiSpikedCovariance 1 θ (V n))
      (hW n).isHermitian
    have hle_hi : hQn.eigenvalues₀ ⟨j, by simpa using hjn⟩ ≤ Ehi := by
      by_contra hlt; push Not at hlt
      have h := (Tuple.lt_card_gt_iff_apply_gt_of_antitone hQn.eigenvalues₀_antitone).mpr hlt
      rw [hcp] at h; exact not_lt_of_ge hcard_le h
    have hge_inter := Matrix.eigenvalues₀_le_multiSpiked_of_add_le
      (Matrix.posDef_multiSpikedCovariance hVn hθ_gt).posSemidef (hW n)
      (i := ⟨j, by simpa using hjn⟩) (k := ⟨(j : ℕ) + r, by simpa using hkr⟩) (by simp)
    rw [Real.dist_eq, abs_lt] at hWed ⊢
    dsimp only [Ehi] at hle_hi
    exact ⟨by linarith, by linarith⟩

/-- **Master deterministic BBP eigenvector alignment theorem**: under the hypotheses of
`tendsto_spiked_eigenvalues₀_bbp` plus edge resolvent convergence at `a_+(γ) + i / (m + 1)`
(used only when `θ j ≤ √γ`), any unit eigenvector sequence `u_n` for `λ_j(Q_n)` satisfies
`‖⟪u_n, v_j(n)⟫‖² → bbpAlignmentSq γ (θ j)`. -/
theorem tendsto_spiked_eigenvector_alignment_bbp
    {γ : ℝ} (hγ : 0 < γ) {θ : Fin r → ℝ} (hanti : StrictAnti θ)
    (hθ_gt : ∀ k, -1 < θ k) (hθ_ne : ∀ k, θ k ≠ 0)
    (pDim : ℕ → ℕ) (hpDim : Tendsto pDim atTop atTop)
    (V : ∀ n, Matrix (Fin (pDim n)) (Fin r) ℂ)
    (W : ∀ n, Matrix (Fin (pDim n)) (Fin (pDim n)) ℂ) (hW : ∀ n, (W n).PosSemidef)
    (hV : ∀ᶠ n in atTop, (V n)ᴴ * V n = 1)
    (hW_edge : ∀ k : ℕ, Tendsto (fun n ↦
      if hk : k < pDim n then (hW n).isHermitian.eigenvalues₀ ⟨k, by simpa using hk⟩ else 0)
      atTop (nhds (marchenkoPasturUpperEdge γ)))
    (hR_rat : ∀ q : ℚ, marchenkoPasturUpperEdge γ < (q : ℝ) →
      Tendsto (fun n ↦ (V n)ᴴ * (W n - ((q : ℝ) : ℂ) • 1)⁻¹ * V n) atTop
        (nhds ((marchenkoPasturStieltjes γ (q : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ))))
    (hR_edge : ∀ m : ℕ,
      let z : ℂ := (marchenkoPasturUpperEdge γ : ℂ) + ((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I
      Tendsto (fun n ↦ (V n)ᴴ * (W n - z • 1)⁻¹ * V n) atTop
        (nhds ((MeasureTheory.resolventTransform (marchenkoPasturMeasure γ) z) •
          (1 : Matrix (Fin r) (Fin r) ℂ))))
    (j : Fin r) (u : ∀ n, EuclideanSpace ℂ (Fin (pDim n)))
    (hu_norm : ∀ᶠ n in atTop, ‖u n‖ = 1)
    (hu_eig : ∀ᶠ n in atTop, (CFC.sqrt (Matrix.multiSpikedCovariance 1 θ (V n)) * W n *
      CFC.sqrt (Matrix.multiSpikedCovariance 1 θ (V n))) *ᵥ (u n).ofLp =
        ((if hj : (j : ℕ) < pDim n then
          (Matrix.isHermitian_sqrt_mul_mul_sqrt (Matrix.multiSpikedCovariance 1 θ (V n))
            (hW n).isHermitian).eigenvalues₀ ⟨j, by simpa using hj⟩
          else 0 : ℝ) : ℂ) • (u n).ofLp) :
    Tendsto (fun n ↦ ‖⟪u n, WithLp.toLp 2 (fun i ↦ V n i j)⟫_ℂ‖ ^ 2) atTop
      (nhds (bbpAlignmentSq γ (θ j))) := by
  set lam : ℕ → ℝ := fun n ↦ if hj : (j : ℕ) < pDim n then
    (Matrix.isHermitian_sqrt_mul_mul_sqrt (Matrix.multiSpikedCovariance 1 θ (V n))
      (hW n).isHermitian).eigenvalues₀ ⟨j, by simpa using hj⟩ else 0
  have hlam : Tendsto lam atTop (nhds (bbpTopEigenvalue γ (θ j))) :=
    tendsto_spiked_eigenvalues₀_bbp hγ hanti hθ_gt pDim hpDim V W hW hV hW_edge hR_rat j
  by_cases hj_sup : Real.sqrt γ < θ j
  · rw [bbpTopEigenvalue_of_gt hj_sup] at hlam
    have hE₀ : marchenkoPasturUpperEdge γ < bbpOutlier γ (θ j) :=
      marchenkoPasturUpperEdge_lt_bbpOutlier hγ.le hj_sup
    have hW_below : ∃ M < bbpOutlier γ (θ j),
        ∀ᶠ n in atTop, ∀ i, (hW n).isHermitian.eigenvalues i ≤ M := by
      refine ⟨(marchenkoPasturUpperEdge γ + bbpOutlier γ (θ j)) / 2, by linarith, ?_⟩
      filter_upwards [hpDim.eventually (Filter.eventually_gt_atTop 0),
        (hW_edge 0).eventually (ge_mem_nhds (show marchenkoPasturUpperEdge γ <
          (marchenkoPasturUpperEdge γ + bbpOutlier γ (θ j)) / 2 by linarith))] with n hp0 htop i
      have h0 : 0 < pDim n := hp0; simp only [h0, dite_true] at htop
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (pDim n))))
      have hi : (hW n).isHermitian.eigenvalues i = (hW n).isHermitian.eigenvalues₀ (e.symm i) := by
        rw [← (hW n).isHermitian.eigenvalues_apply_equivOfCardEq (e.symm i), e.apply_symm_apply]
      rw [hi]; exact ((hW n).isHermitian.eigenvalues₀_antitone (Nat.zero_le _)).trans htop
    obtain ⟨M, hME, hWM⟩ := hW_below
    have hlam_gt : ∀ᶠ n in atTop, ∀ i, (hW n).isHermitian.eigenvalues i < lam n := by
      filter_upwards [hWM, hlam.eventually (Ioi_mem_nhds hME)] with n hWn hln i
      exact (hWn i).trans_lt hln
    exact (tendsto_norm_inner_sq_supercritical hγ hanti hθ_gt hθ_ne pDim V W
      (fun n ↦ (hW n).isHermitian) hV hj_sup lam hlam hlam_gt
      (tendsto_resolvent_along_seq_of_rat hγ pDim V W (fun n ↦ (hW n).isHermitian) hV hE₀
        ⟨M, hME, hWM⟩ hR_rat lam hlam)
      (tendsto_resolvent_sq_along_seq_of_rat hγ pDim V W (fun n ↦ (hW n).isHermitian) hV hE₀
        ⟨M, hME, hWM⟩ hR_rat lam hlam)
      u hu_norm hu_eig).1
  · push Not at hj_sup
    rw [bbpTopEigenvalue_of_le hj_sup] at hlam
    rw [bbpAlignmentSq_of_le hj_sup]
    exact tendsto_norm_inner_sq_subcritical_zero hγ hθ_gt pDim V W (fun n ↦ (hW n).isHermitian)
      hV hj_sup lam hlam hR_edge u hu_norm hu_eig

/-- **Master deterministic BBP phase transition for `anisotropicSampleCov`**: direct specialization
of `tendsto_spiked_eigenvalues₀_bbp` and `tendsto_spiked_eigenvector_alignment_bbp` to
`Q_n = (multiSpikedCovariance 1 θ (V n)).anisotropicSampleCov (X n)` with `W_n = X_n * X_nᴴ`. -/
theorem tendsto_anisotropicSampleCov_bbp_phase_transition
    {γ : ℝ} (hγ : 0 < γ) {θ : Fin r → ℝ} (hanti : StrictAnti θ)
    (hθ_gt : ∀ k, -1 < θ k) (hθ_ne : ∀ k, θ k ≠ 0)
    (pDim nDim : ℕ → ℕ) (hpDim : Tendsto pDim atTop atTop)
    (V : ∀ n, Matrix (Fin (pDim n)) (Fin r) ℂ)
    (X : ∀ n, Matrix (Fin (pDim n)) (Fin (nDim n)) ℂ)
    (hV : ∀ᶠ n in atTop, (V n)ᴴ * V n = 1)
    (hW_edge : ∀ k : ℕ, Tendsto (fun n ↦
      if hk : k < pDim n then
        ((by simpa [Matrix.conjTranspose_conjTranspose] using
          Matrix.posSemidef_conjTranspose_mul_self (X n)ᴴ :
          (X n * (X n)ᴴ).PosSemidef).isHermitian).eigenvalues₀ ⟨k, by simpa using hk⟩
      else 0) atTop (nhds (marchenkoPasturUpperEdge γ)))
    (hR_rat : ∀ q : ℚ, marchenkoPasturUpperEdge γ < (q : ℝ) →
      Tendsto (fun n ↦ (V n)ᴴ * (X n * (X n)ᴴ - ((q : ℝ) : ℂ) • 1)⁻¹ * V n) atTop
        (nhds ((marchenkoPasturStieltjes γ (q : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ))))
    (hR_edge : ∀ m : ℕ,
      let z : ℂ := (marchenkoPasturUpperEdge γ : ℂ) + ((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I
      Tendsto (fun n ↦ (V n)ᴴ * (X n * (X n)ᴴ - z • 1)⁻¹ * V n) atTop
        (nhds ((MeasureTheory.resolventTransform (marchenkoPasturMeasure γ) z) •
          (1 : Matrix (Fin r) (Fin r) ℂ))))
    (j : Fin r) (u : ∀ n, EuclideanSpace ℂ (Fin (pDim n)))
    (hu_norm : ∀ᶠ n in atTop, ‖u n‖ = 1)
    (hu_eig : ∀ᶠ n in atTop,
      ((Matrix.multiSpikedCovariance 1 θ (V n)).anisotropicSampleCov (X n)) *ᵥ (u n).ofLp =
        ((if hj : (j : ℕ) < pDim n then
          (Matrix.isHermitian_anisotropicSampleCov
            (Matrix.multiSpikedCovariance 1 θ (V n)) (X n)).eigenvalues₀ ⟨j, by simpa using hj⟩
          else 0 : ℝ) : ℂ) • (u n).ofLp) :
    Tendsto (fun n ↦
      if hj : (j : ℕ) < pDim n then
        (Matrix.isHermitian_anisotropicSampleCov
          (Matrix.multiSpikedCovariance 1 θ (V n)) (X n)).eigenvalues₀ ⟨j, by simpa using hj⟩
      else 0) atTop (nhds (bbpTopEigenvalue γ (θ j))) ∧
    Tendsto (fun n ↦ ‖⟪u n, WithLp.toLp 2 (fun i ↦ V n i j)⟫_ℂ‖ ^ 2) atTop
      (nhds (bbpAlignmentSq γ (θ j))) := by
  set W : ∀ n, Matrix (Fin (pDim n)) (Fin (pDim n)) ℂ := fun n ↦ X n * (X n)ᴴ
  have hW : ∀ n, (W n).PosSemidef := fun n ↦ by
    simpa [W, Matrix.conjTranspose_conjTranspose] using
      Matrix.posSemidef_conjTranspose_mul_self (X n)ᴴ
  have heig_eq (n : ℕ) :
      (Matrix.isHermitian_anisotropicSampleCov
        (Matrix.multiSpikedCovariance 1 θ (V n)) (X n)).eigenvalues₀ =
      (Matrix.isHermitian_sqrt_mul_mul_sqrt (Matrix.multiSpikedCovariance 1 θ (V n))
        (hW n).isHermitian).eigenvalues₀ :=
    Matrix.IsHermitian.bbp_eigs0_eq_of_charpoly_eq _ _
      (congrArg Matrix.charpoly (Matrix.anisotropicSampleCov_eq_sqrt_mul_mul_sqrt _ _))
  refine ⟨?_, ?_⟩
  · simpa only [heig_eq] using
      tendsto_spiked_eigenvalues₀_bbp hγ hanti hθ_gt pDim hpDim V W hW hV hW_edge hR_rat j
  · refine tendsto_spiked_eigenvector_alignment_bbp hγ hanti hθ_gt hθ_ne pDim hpDim V W hW hV
      hW_edge hR_rat hR_edge j u hu_norm ?_
    filter_upwards [hu_eig] with n hne
    rw [heig_eq n] at hne
    rwa [Matrix.anisotropicSampleCov_eq_sqrt_mul_mul_sqrt] at hne

end ProbabilityTheory
