/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.CircularUnitary.Basic
public import PaperLib.Probability.RandomMatrix.CircularUnitary.DiaconisShahshahani

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.RepresentationTheory.Symmetric.ClassSize
import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

/-!
# Even Moments of the CUE Logarithmic Derivative

This module establishes sharp uniform upper bounds on all even moments
$\mathbb{E}_{U(N)}[|P_U'(z)/P_U(z)|^{2K}]$ of the logarithmic derivative of the characteristic
polynomial in the circular unitary ensemble (CUE) on the open unit disc $|z| < 1$.

## Main declarations

* **Power-series expansion and partial-sum remainder bound**:
  `ProbabilityTheory.unitaryLogDeriv_unitaryTorusDiag_hasSum`,
  `ProbabilityTheory.unitaryLogDeriv_hasSum`,
  `ProbabilityTheory.unitaryLogDeriv_unitaryTorusDiag_series_eq`,
  `ProbabilityTheory.unitaryLogDeriv_series_eq`,
  `ProbabilityTheory.norm_unitaryLogDeriv_sub_partialSum_le`.
* **Unconditional $L^2$ power-sum inequality**:
  `ProbabilityTheory.integral_unitaryWeylMeasure_psum_sq_le`.
* **Partition orbit-stabilizer counting**:
  `ProbabilityTheory.partition_orbit_stabilizer`.
* **Even-moment bounds for `unitaryLogDeriv`**:
  `ProbabilityTheory.integral_haarProb_norm_unitaryLogDeriv_pow_two_mul_eq_unitaryWeylMeasure`,
  `ProbabilityTheory.integral_unitaryWeylMeasure_norm_unitaryLogDeriv_pow_two_mul_le`,
  `ProbabilityTheory.integral_haarProb_norm_unitaryLogDeriv_pow_two_mul_le`.
* **Evaluation at $z_0 = 1 - 1/N$ and $N = 1, K = 1$ equality witness**:
  `ProbabilityTheory.integral_unitaryWeylMeasure_norm_unitaryLogDeriv_z0_pow_two_mul_le`,
  `ProbabilityTheory.integral_haarProb_norm_unitaryLogDeriv_z0_pow_two_mul_le`,
  `ProbabilityTheory.integral_haarProb_one_norm_unitaryLogDeriv_zero_sq`.
-/

public section

open MeasureTheory Filter Finset
open scoped Nat

namespace ProbabilityTheory

/-! ### 1. Power-Series Expansion and Partial-Sum Remainder Bound -/

section SeriesExpansion

private theorem hasSum_inv_sub_exp_I (t : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ -(z ^ k * starRingEnd ℂ (Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) *
        (t : ℂ)))))
      (z - Complex.exp (Complex.I * (t : ℂ)))⁻¹ := by
  set w : ℂ := Complex.exp (Complex.I * (t : ℂ))
  have hw_norm : ‖w‖ = 1 := Complex.norm_exp_I_mul_ofReal t
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw_norm]; exact one_ne_zero)
  have hzw_norm : ‖z * w⁻¹‖ < 1 := by
    rw [norm_mul, norm_inv, hw_norm, inv_one, mul_one]
    exact hz
  have hgeom : HasSum (fun k : ℕ ↦ (z * w⁻¹) ^ k) (1 - z * w⁻¹)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hzw_norm
  have hmul : HasSum (fun k : ℕ ↦ (-w⁻¹) * (z * w⁻¹) ^ k) ((-w⁻¹) * (1 - z * w⁻¹)⁻¹) :=
    hgeom.mul_left (-w⁻¹)
  have hsum_val : (-w⁻¹) * (1 - z * w⁻¹)⁻¹ = (z - w)⁻¹ := by
    have h1 : 1 - z * w⁻¹ = (w - z) * w⁻¹ := by
      rw [sub_mul, mul_inv_cancel₀ hw_ne]
    rw [h1, mul_inv, inv_inv, mul_left_comm (-w⁻¹), neg_mul, inv_mul_cancel₀ hw_ne,
      mul_neg_one, neg_inv, neg_sub]
  rw [hsum_val] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  have hw_inv : w⁻¹ = starRingEnd ℂ w := by
    have hmul_conj : w * starRingEnd ℂ w = 1 := by
      rw [Complex.mul_conj', hw_norm]
      norm_num
    exact inv_eq_of_mul_eq_one_right hmul_conj
  have hpow_conj : starRingEnd ℂ (Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * (t : ℂ))) =
      (w⁻¹) ^ (k + 1) := by
    rw [hw_inv, ← map_pow]
    congr 1
    simp only [w, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hpow_conj, mul_pow, pow_succ]
  ring

/-- **Power-series expansion on the diagonal torus**: for `θ : Fin N → ℝ` and `‖z‖ < 1`,
$P_{\mathrm{diag}(e^{i\theta})}'(z) / P_{\mathrm{diag}(e^{i\theta})}(z) =
-\sum_{k=0}^\infty z^k \overline{p_{k+1}(e^{i\theta})}$. -/
theorem unitaryLogDeriv_unitaryTorusDiag_hasSum {N : ℕ} (θ : Fin N → ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ -(z ^ k * starRingEnd ℂ (unitaryPowerSum N (k + 1) θ)))
      (unitaryLogDeriv (TauCeti.unitaryTorusDiag N θ) z) := by
  rw [unitaryLogDeriv_unitaryTorusDiag_of_norm_ne_one θ hz.ne]
  have hsum : HasSum (fun k : ℕ ↦ ∑ j : Fin N, -(z ^ k * starRingEnd ℂ
      (Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * (θ j : ℂ)))))
      (∑ j : Fin N, (z - Complex.exp (Complex.I * (θ j : ℂ)))⁻¹) :=
    hasSum_sum fun j _ ↦ hasSum_inv_sub_exp_I (θ j) hz
  refine hsum.congr_fun fun k ↦ ?_
  rw [unitaryPowerSum_def, map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2

private theorem trace_star_pow_isClassFunction (N k : ℕ) :
    TauCeti.IsClassFunction
      (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
        (((star U : Matrix (Fin N) (Fin N) ℂ)) ^ k).trace) :=
  TauCeti.isClassFunction_iff.mpr fun U V ↦ by
    have hV_star : (star (V : Matrix (Fin N) (Fin N) ℂ)) * (V : Matrix (Fin N) (Fin N) ℂ) = 1 :=
      Matrix.UnitaryGroup.star_mul_self V
    have hV_mul_star :
        (V : Matrix (Fin N) (Fin N) ℂ) * (star (V : Matrix (Fin N) (Fin N) ℂ)) = 1 := by
      rw [← Unitary.coe_star]
      exact Unitary.coe_mul_star_self V
    have hcoe_inv : ((V⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
        star (V : Matrix (Fin N) (Fin N) ℂ) := by
      rw [← Unitary.star_eq_inv, Unitary.coe_star]
    have hstar : star ((V * U * V⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
        (V : Matrix (Fin N) (Fin N) ℂ) * star (U : Matrix (Fin N) (Fin N) ℂ) *
          star (V : Matrix (Fin N) (Fin N) ℂ) := by
      rw [Submonoid.coe_mul, Submonoid.coe_mul, hcoe_inv, star_mul, star_mul, star_star, mul_assoc]
    have hpow : star ((V * U * V⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) ^
          k =
        (V : Matrix (Fin N) (Fin N) ℂ) * (star (U : Matrix (Fin N) (Fin N) ℂ) ^ k) *
          star (V : Matrix (Fin N) (Fin N) ℂ) := by
      rw [hstar]
      induction k with
      | zero =>
        simp only [pow_zero, mul_one, hV_mul_star]
      | succ k ih =>
        rw [pow_succ, ih, pow_succ]
        calc ((V : Matrix (Fin N) (Fin N) ℂ) * star (U : Matrix (Fin N) (Fin N) ℂ) ^ k *
              star (V : Matrix (Fin N) (Fin N) ℂ)) *
              ((V : Matrix (Fin N) (Fin N) ℂ) * star (U : Matrix (Fin N) (Fin N) ℂ) *
              star (V : Matrix (Fin N) (Fin N) ℂ))
            = (V : Matrix (Fin N) (Fin N) ℂ) * star (U : Matrix (Fin N) (Fin N) ℂ) ^ k *
                (star (V : Matrix (Fin N) (Fin N) ℂ) * (V : Matrix (Fin N) (Fin N) ℂ)) *
                star (U : Matrix (Fin N) (Fin N) ℂ) *
                star (V : Matrix (Fin N) (Fin N) ℂ) := by
              simp only [mul_assoc]
          _ = _ := by rw [hV_star, mul_one]; simp only [mul_assoc]
    rw [hpow, Matrix.trace_mul_comm, ← mul_assoc, hV_star, one_mul]

/-- **Power-series expansion on `U(N)`**: for every `U : Matrix.unitaryGroup (Fin N) ℂ` and
`z : ℂ` with `‖z‖ < 1`,
$P_U'(z) / P_U(z) = -\sum_{k=0}^\infty z^k \mathrm{tr}\bigl((U^*)^{k+1}\bigr)$. -/
theorem unitaryLogDeriv_hasSum {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ -(z ^ k * (((star U : Matrix (Fin N) (Fin N) ℂ)) ^ (k + 1)).trace))
      (unitaryLogDeriv U z) := by
  obtain ⟨w, hw⟩ := TauCeti.exists_isConj_unitaryTorusHom U
  let θ : Fin N → ℝ := fun j ↦ (w j : ℂ).arg
  have hdiag : TauCeti.unitaryTorusHom (Fin N) w = TauCeti.unitaryTorusDiag N θ := by
    rw [TauCeti.unitaryTorusDiag_def]
    congr 1
    funext j
    exact (Circle.exp_arg (w j)).symm
  rw [hdiag] at hw
  have hlog : unitaryLogDeriv U z = unitaryLogDeriv (TauCeti.unitaryTorusDiag N θ) z :=
    (isClassFunction_unitaryLogDeriv z).apply_eq_of_isConj hw
  have htr : ∀ k : ℕ, (((star U : Matrix (Fin N) (Fin N) ℂ)) ^ (k + 1)).trace =
      starRingEnd ℂ (unitaryPowerSum N (k + 1) θ) := fun k ↦ by
    rw [(trace_star_pow_isClassFunction N (k + 1)).apply_eq_of_isConj hw,
      Matrix.star_eq_conjTranspose, ← Matrix.conjTranspose_pow,
      Matrix.trace_conjTranspose, Complex.star_def,
      show unitaryPowerSum N ((k : ℤ) + 1) θ = unitaryPowerSum N ((k + 1 : ℕ) : ℤ) θ by
        push_cast; rfl,
      unitaryPowerSum_eq_trace_pow]
  rw [hlog]
  exact (unitaryLogDeriv_unitaryTorusDiag_hasSum θ hz).congr_fun fun k ↦ by rw [htr k]

/-- **`tsum` power-series identity on the diagonal torus**: for `θ : Fin N → ℝ` and `‖z‖ < 1`,
$P_{\mathrm{diag}(e^{i\theta})}'(z) / P_{\mathrm{diag}(e^{i\theta})}(z) =
-\sum_{k=0}^\infty z^k \overline{p_{k+1}(e^{i\theta})}$. -/
theorem unitaryLogDeriv_unitaryTorusDiag_series_eq {N : ℕ} (θ : Fin N → ℝ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    unitaryLogDeriv (TauCeti.unitaryTorusDiag N θ) z =
      -∑' k : ℕ, z ^ k * starRingEnd ℂ (unitaryPowerSum N (k + 1) θ) := by
  rw [(unitaryLogDeriv_unitaryTorusDiag_hasSum θ hz).tsum_eq.symm, tsum_neg]

/-- **`tsum` power-series identity on `U(N)`**: for `U : Matrix.unitaryGroup (Fin N) ℂ` and
`‖z‖ < 1`, $P_U'(z) / P_U(z) = -\sum_{k=0}^\infty z^k \mathrm{tr}\bigl((U^*)^{k+1}\bigr)$. -/
theorem unitaryLogDeriv_series_eq {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    unitaryLogDeriv U z =
      -∑' k : ℕ, z ^ k * (((star U : Matrix (Fin N) (Fin N) ℂ)) ^ (k + 1)).trace := by
  rw [(unitaryLogDeriv_hasSum U hz).tsum_eq.symm, tsum_neg]

/-- **Partial-sum remainder bound**: for `L : ℕ`, `θ : Fin N → ℝ`, and `‖z‖ < 1`,
$\bigl|P_{\mathrm{diag}(e^{i\theta})}'(z) / P_{\mathrm{diag}(e^{i\theta})}(z) +
\sum_{k=0}^{L-1} z^k \overline{p_{k+1}(e^{i\theta})}\bigr| \le
\frac{N |z|^L}{1 - |z|}$. -/
theorem norm_unitaryLogDeriv_sub_partialSum_le {N : ℕ} (θ : Fin N → ℝ) {z : ℂ} (hz : ‖z‖ < 1)
    (L : ℕ) :
    ‖unitaryLogDeriv (TauCeti.unitaryTorusDiag N θ) z -
        (-∑ k ∈ Finset.range L, z ^ k * starRingEnd ℂ (unitaryPowerSum N (k + 1) θ))‖ ≤
      (N : ℝ) * ‖z‖ ^ L / (1 - ‖z‖) := by
  let f : ℕ → ℂ := fun k ↦ -(z ^ k * starRingEnd ℂ (unitaryPowerSum N (k + 1) θ))
  have hsum : HasSum f (unitaryLogDeriv (TauCeti.unitaryTorusDiag N θ) z) :=
    unitaryLogDeriv_unitaryTorusDiag_hasSum θ hz
  have hf_sum : Summable f := hsum.summable
  have hsplit : unitaryLogDeriv (TauCeti.unitaryTorusDiag N θ) z -
      (-∑ k ∈ Finset.range L, z ^ k * starRingEnd ℂ (unitaryPowerSum N (k + 1) θ)) =
      ∑' k : ℕ, f (k + L) := by
    have h1 := hf_sum.sum_add_tsum_nat_add L
    rw [hsum.tsum_eq] at h1
    have hneg : -∑ k ∈ Finset.range L, z ^ k * starRingEnd ℂ (unitaryPowerSum N (k + 1) θ) =
        ∑ k ∈ Finset.range L, f k := by
      simp [f, Finset.sum_neg_distrib]
    rw [hneg]
    exact sub_eq_of_eq_add' h1.symm
  rw [hsplit]
  let g : ℕ → ℝ := fun k ↦ (N : ℝ) * ‖z‖ ^ L * ‖z‖ ^ k
  have hg_sum : HasSum g ((N : ℝ) * ‖z‖ ^ L * (1 - ‖z‖)⁻¹) :=
    (hasSum_geometric_of_lt_one (norm_nonneg z) hz).mul_left ((N : ℝ) * ‖z‖ ^ L)
  have hbound : ∀ k : ℕ, ‖f (k + L)‖ ≤ g k := fun k ↦ by
    simp only [f, g, norm_neg, norm_mul, norm_pow, Complex.norm_conj]
    calc ‖z‖ ^ (k + L) * ‖unitaryPowerSum N ((k + L : ℕ) + 1 : ℤ) θ‖
        ≤ ‖z‖ ^ (k + L) * (N : ℝ) :=
          mul_le_mul_of_nonneg_left (norm_unitaryPowerSum_le N _ θ) (pow_nonneg (norm_nonneg z) _)
      _ = (N : ℝ) * ‖z‖ ^ L * ‖z‖ ^ k := by rw [pow_add]; ring
  have hf_shift_norm : Summable (fun k : ℕ ↦ ‖f (k + L)‖) :=
    hg_sum.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
  calc ‖∑' k : ℕ, f (k + L)‖
      ≤ ∑' k : ℕ, ‖f (k + L)‖ := norm_tsum_le_tsum_norm hf_shift_norm
    _ ≤ ∑' k : ℕ, g k :=
        hf_shift_norm.tsum_le_tsum hbound hg_sum.summable
    _ = (N : ℝ) * ‖z‖ ^ L / (1 - ‖z‖) := by rw [hg_sum.tsum_eq, div_eq_mul_inv]

end SeriesExpansion

/-! ### 2. Unconditional $L^2$ Power-Sum Inequality on the Weyl Torus -/

section PowerSumL2

private theorem continuous_and_bounded_eval_schur (N m : ℕ) (l : m.Partition) :
    Continuous (fun θ : Fin N → ℝ ↦
        MvPolynomial.eval (fun j ↦ Complex.exp (Complex.I * (θ j : ℂ)))
          (TauCeti.schurPoly (Fin N) ℂ l)) ∧
      ∃ B : ℝ, ∀ θ : Fin N → ℝ,
        ‖MvPolynomial.eval (fun j ↦ Complex.exp (Complex.I * (θ j : ℂ)))
          (TauCeti.schurPoly (Fin N) ℂ l)‖ ≤ B := by
  suffices h : ∀ p : MvPolynomial (Fin N) ℂ,
      Continuous (fun θ : Fin N → ℝ ↦
        MvPolynomial.eval (fun j ↦ Complex.exp (Complex.I * (θ j : ℂ))) p) ∧
        ∃ B : ℝ, ∀ θ : Fin N → ℝ,
          ‖MvPolynomial.eval (fun j ↦ Complex.exp (Complex.I * (θ j : ℂ))) p‖ ≤ B from
    h (TauCeti.schurPoly (Fin N) ℂ l)
  intro p
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact ⟨by simp only [MvPolynomial.eval_C]; exact continuous_const, ‖a‖, fun _ ↦ by simp⟩
  | add p q hp hq =>
    obtain ⟨hcp, Bp, hBp⟩ := hp
    obtain ⟨hcq, Bq, hBq⟩ := hq
    exact ⟨by simp only [map_add]; exact hcp.add hcq, Bp + Bq, fun θ ↦ by
      simp only [map_add]
      exact (norm_add_le _ _).trans (add_le_add (hBp θ) (hBq θ))⟩
  | mul_X p i hp =>
    obtain ⟨hcp, Bp, hBp⟩ := hp
    refine ⟨by simp only [map_mul, MvPolynomial.eval_X]; exact hcp.mul (by fun_prop),
      Bp, fun θ ↦ ?_⟩
    simp only [map_mul, MvPolynomial.eval_X, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    exact hBp θ

/-- **Unconditional $L^2$ power-sum inequality on the Weyl torus**: for every $N \in \mathbb{N}$,
every finite set $M \subset \mathbb{N}$, and arbitrary coefficients $c_{m,\mu} \in \mathbb{C}$
(with **no** bound on $m$ relative to $N$),
$\int_{\mathbb{R}^N} \bigl|\sum_{m \in M} \sum_{\mu \vdash m}
c_{m,\mu} p_\mu(e^{i\theta})\bigr|^2\,\mathrm{d}\mu_{\mathrm{Weyl}, N}(\theta) \le
\sum_{m \in M} \sum_{\mu \vdash m} |c_{m,\mu}|^2 z_\mu$. -/
theorem integral_unitaryWeylMeasure_psum_sq_le (N : ℕ) (M : Finset ℕ)
    (c : (m : ℕ) → m.Partition → ℂ) :
    ∫ θ, ‖∑ m ∈ M, ∑ μ : m.Partition,
        c m μ * (μ.parts.map fun a : ℕ ↦ unitaryPowerSum N (a : ℤ) θ).prod‖ ^ 2
      ∂(TauCeti.unitaryWeylMeasure N) ≤
      ∑ m ∈ M, ∑ μ : m.Partition, ‖c m μ‖ ^ 2 * (TauCeti.zPart μ : ℝ) := by
  let s : ∀ {m : ℕ}, m.Partition → (Fin N → ℝ) → ℂ := fun l θ ↦
    MvPolynomial.eval (fun j ↦ Complex.exp (Complex.I * (θ j : ℂ)))
      (TauCeti.schurPoly (Fin N) ℂ l)
  let d : (m : ℕ) → m.Partition → ℂ := fun m l ↦
    ∑ μ : m.Partition, c m μ * (TauCeti.spechtCharValue l μ : ℂ)
  let F : (Fin N → ℝ) → ℂ := fun θ ↦
    ∑ m ∈ M, ∑ μ : m.Partition,
      c m μ * (μ.parts.map fun a : ℕ ↦ unitaryPowerSum N (a : ℤ) θ).prod
  have hF_eq : ∀ θ : Fin N → ℝ,
      F θ = ∑ m ∈ M, ∑ l : m.Partition with l.parts.card ≤ N, d m l * s l θ := fun θ ↦ by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hexp : ∀ μ : m.Partition,
        (μ.parts.map fun a : ℕ ↦ unitaryPowerSum N (a : ℤ) θ).prod =
          ∑ l : m.Partition, (TauCeti.spechtCharValue l μ : ℂ) * s l θ := fun μ ↦ by
      rw [← eval_psumPart_exp N μ θ,
        TauCeti.psumPart_eq_sum_spechtCharValue_smul_schurPoly (σ := Fin N) ℂ μ, map_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [map_zsmul, zsmul_eq_mul]
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hkill : ∀ l : m.Partition, ¬ l.parts.card ≤ N →
        (∑ μ : m.Partition, c m μ * ((TauCeti.spechtCharValue l μ : ℂ) * s l θ)) = 0 :=
      fun l hl ↦ by
        have hlt : Fintype.card (Fin N) < l.parts.card := by
          rw [Fintype.card_fin]; exact Nat.lt_of_not_le hl
        have hs0 : s l θ = 0 := by
          simp [s, TauCeti.schurPoly_eq_zero_of_card_lt l hlt]
        simp [hs0]
    rw [← Finset.sum_filter_of_ne (fun l _ hne ↦ by_contra fun hl ↦ hne (hkill l hl))]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [d, Finset.sum_mul, mul_assoc]
  have hint_schur : ∀ {m₁ m₂ : ℕ} (l₁ : m₁.Partition) (l₂ : m₂.Partition),
      Integrable (fun θ : Fin N → ℝ ↦
        (d m₁ l₁ * starRingEnd ℂ (d m₂ l₂)) * (s l₁ θ * starRingEnd ℂ (s l₂ θ)))
        (TauCeti.unitaryWeylMeasure N) := fun l₁ l₂ ↦ by
    obtain ⟨hc₁, B₁, hB₁⟩ := continuous_and_bounded_eval_schur N _ l₁
    obtain ⟨hc₂, B₂, hB₂⟩ := continuous_and_bounded_eval_schur N _ l₂
    exact (Integrable.of_bound (f := fun θ ↦ s l₁ θ * starRingEnd ℂ (s l₂ θ))
      (hc₁.mul (Complex.continuous_conj.comp hc₂)).aestronglyMeasurable
      (max B₁ 0 * max B₂ 0) (Eventually.of_forall fun θ ↦ by
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul ((hB₁ θ).trans (le_max_left _ _)) ((hB₂ θ).trans (le_max_left _ _))
          (norm_nonneg _) (le_max_right _ _))).const_mul _
  have hsq_eq : ((∫ θ, ‖F θ‖ ^ 2 ∂(TauCeti.unitaryWeylMeasure N) : ℝ) : ℂ) =
      ((∑ m ∈ M, ∑ l : m.Partition with l.parts.card ≤ N, ‖d m l‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    have hpt : (fun θ : Fin N → ℝ ↦ ((‖F θ‖ ^ 2 : ℝ) : ℂ)) =
        fun θ : Fin N → ℝ ↦
          ∑ m₁ ∈ M, ∑ l₁ : m₁.Partition with l₁.parts.card ≤ N,
            ∑ m₂ ∈ M, ∑ l₂ : m₂.Partition with l₂.parts.card ≤ N,
              (d m₁ l₁ * starRingEnd ℂ (d m₂ l₂)) * (s l₁ θ * starRingEnd ℂ (s l₂ θ)) := by
      funext θ
      rw [Complex.ofReal_pow, ← Complex.mul_conj', hF_eq θ, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
      rw [map_mul]
      ring
    rw [hpt, integral_finsetSum _ fun m₁ _ ↦ integrable_finsetSum _ fun l₁ _ ↦
      integrable_finsetSum _ fun m₂ _ ↦ integrable_finsetSum _ fun l₂ _ ↦ hint_schur l₁ l₂]
    push_cast
    refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
    rw [integral_finsetSum _ fun l₁ _ ↦ integrable_finsetSum _ fun m₂ _ ↦
      integrable_finsetSum _ fun l₂ _ ↦ hint_schur l₁ l₂]
    refine Finset.sum_congr rfl fun l₁ hl₁ ↦ ?_
    have hl₁_le : l₁.parts.card ≤ N := (Finset.mem_filter.mp hl₁).2
    rw [integral_finsetSum _ fun m₂ _ ↦ integrable_finsetSum _ fun l₂ _ ↦ hint_schur l₁ l₂]
    have hm₂_term : ∀ m₂ ∈ M,
        (∫ θ, ∑ l₂ : m₂.Partition with l₂.parts.card ≤ N,
            (d m₁ l₁ * starRingEnd ℂ (d m₂ l₂)) * (s l₁ θ * starRingEnd ℂ (s l₂ θ))
          ∂(TauCeti.unitaryWeylMeasure N)) =
          if m₁ = m₂ then ((‖d m₁ l₁‖ ^ 2 : ℝ) : ℂ) else 0 := fun m₂ _ ↦ by
      rw [integral_finsetSum _ fun l₂ _ ↦ hint_schur l₁ l₂]
      by_cases hm : m₁ = m₂
      · subst hm
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have hl₂_term : ∀ l₂ ∈ (Finset.univ : Finset m₁.Partition).filter (·.parts.card ≤ N),
            ∫ θ, (d m₁ l₁ * starRingEnd ℂ (d m₁ l₂)) * (s l₁ θ * starRingEnd ℂ (s l₂ θ))
              ∂(TauCeti.unitaryWeylMeasure N) =
              if l₁ = l₂ then ((‖d m₁ l₁‖ ^ 2 : ℝ) : ℂ) else 0 := fun l₂ hl₂ ↦ by
          have hl₂_le : l₂.parts.card ≤ N := (Finset.mem_filter.mp hl₂).2
          rw [integral_const_mul,
            integral_unitaryWeylMeasure_eval_schurPoly_mul_conj N l₁ l₂ hl₁_le hl₂_le]
          simp only [↓reduceDIte]
          split_ifs with hll
          · subst hll
            rw [mul_one, Complex.mul_conj', ← Complex.ofReal_pow]
          · rw [mul_zero]
        rw [Finset.sum_congr rfl hl₂_term, Finset.sum_ite_eq,
          ite_eq_left_iff.mpr fun h ↦ absurd hl₁ h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
        refine Finset.sum_eq_zero fun l₂ hl₂ ↦ ?_
        have hl₂_le : l₂.parts.card ≤ N := (Finset.mem_filter.mp hl₂).2
        rw [integral_const_mul,
          integral_unitaryWeylMeasure_eval_schurPoly_mul_conj N l₁ l₂ hl₁_le hl₂_le,
          dite_eq_right_iff.mpr fun h ↦ absurd h hm, mul_zero]
    rw [Finset.sum_congr rfl hm₂_term, Finset.sum_ite_eq,
      ite_eq_left_iff.mpr fun h ↦ absurd hm₁ h, Complex.ofReal_pow]
  have hreal_eq : ∫ θ, ‖F θ‖ ^ 2 ∂(TauCeti.unitaryWeylMeasure N) =
      ∑ m ∈ M, ∑ l : m.Partition with l.parts.card ≤ N, ‖d m l‖ ^ 2 :=
    Complex.ofReal_injective hsq_eq
  have hdrop : ∑ m ∈ M, ∑ l : m.Partition with l.parts.card ≤ N, ‖d m l‖ ^ 2 ≤
      ∑ m ∈ M, ∑ l : m.Partition, ‖d m l‖ ^ 2 :=
    Finset.sum_le_sum fun m _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  have hcol : ∀ m : ℕ, ∑ l : m.Partition, ‖d m l‖ ^ 2 =
      ∑ μ : m.Partition, ‖c m μ‖ ^ 2 * (TauCeti.zPart μ : ℝ) := fun m ↦ by
    refine Complex.ofReal_injective ?_
    push_cast
    have hnorm : ∀ l : m.Partition, ((‖d m l‖ ^ 2 : ℝ) : ℂ) =
        ∑ μ : m.Partition, ∑ ν : m.Partition,
          c m μ * starRingEnd ℂ (c m ν) *
            ((TauCeti.spechtCharValue l μ : ℂ) * (TauCeti.spechtCharValue l ν : ℂ)) :=
      fun l ↦ by
        rw [Complex.ofReal_pow, ← Complex.mul_conj']
        simp only [d, map_sum, map_mul, map_intCast]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        ring
    simp_rw [← Complex.ofReal_pow, hnorm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.sum_comm]
    have hμ_term : ∀ ν : m.Partition,
        (∑ l : m.Partition, c m μ * starRingEnd ℂ (c m ν) *
            ((TauCeti.spechtCharValue l μ : ℂ) * (TauCeti.spechtCharValue l ν : ℂ))) =
          if μ = ν then (‖c m μ‖ : ℂ) ^ 2 * (TauCeti.zPart μ : ℂ) else 0 := fun ν ↦ by
      rw [← Finset.mul_sum]
      have horth := congrArg (Int.cast : ℤ → ℂ)
        (TauCeti.symmetricCharacterTable_column_orthogonality μ ν)
      simp only [TauCeti.symmetricCharacterTable_apply, Int.cast_sum, Int.cast_mul,
        apply_ite (Int.cast : ℤ → ℂ), Int.cast_natCast, Int.cast_zero] at horth
      rw [horth]
      by_cases hμν : μ = ν
      · subst hμν
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Complex.mul_conj',
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hμν, mul_zero,
          ite_eq_right_iff.mpr fun h ↦ absurd h hμν]
    rw [Finset.sum_congr rfl fun ν _ ↦ hμ_term ν, Finset.sum_ite_eq,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ μ) h, Complex.ofReal_pow]
  calc ∫ θ, ‖F θ‖ ^ 2 ∂(TauCeti.unitaryWeylMeasure N)
      = ∑ m ∈ M, ∑ l : m.Partition with l.parts.card ≤ N, ‖d m l‖ ^ 2 := hreal_eq
    _ ≤ ∑ m ∈ M, ∑ l : m.Partition, ‖d m l‖ ^ 2 := hdrop
    _ = ∑ m ∈ M, ∑ μ : m.Partition, ‖c m μ‖ ^ 2 * (TauCeti.zPart μ : ℝ) :=
        Finset.sum_congr rfl fun m _ ↦ hcol m

end PowerSumL2

/-! ### 3. Orbit-Stabilizer Counting on Partitions -/

section PartitionOrbit

private def tupleStab {K L : ℕ} (k₀ : Fin K → Fin L) : Type :=
  {σ : Equiv.Perm (Fin K) // ∀ r : Fin K, k₀ (σ r) = k₀ r}

private noncomputable instance instFintypeTupleStab {K L : ℕ} (k₀ : Fin K → Fin L) :
    Fintype (tupleStab k₀) :=
  inferInstanceAs (Fintype {σ : Equiv.Perm (Fin K) // ∀ r : Fin K, k₀ (σ r) = k₀ r})

private def tupleStabEquivPi {K L : ℕ} (k₀ : Fin K → Fin L) :
    tupleStab k₀ ≃ ∀ a : Fin L, Equiv.Perm {r : Fin K // k₀ r = a} where
  toFun σ a :=
    { toFun := fun r ↦ ⟨σ.1 r.1, by rw [σ.2 r.1, r.2]⟩
      invFun := fun r ↦ ⟨σ.1.symm r.1, by
        have h := σ.2 (σ.1.symm r.1)
        simp only [Equiv.apply_symm_apply] at h
        rw [← h, r.2]⟩
      left_inv := fun r ↦ Subtype.ext (σ.1.symm_apply_apply r.1)
      right_inv := fun r ↦ Subtype.ext (σ.1.apply_symm_apply r.1) }
  invFun f :=
    { val :=
        { toFun := fun r ↦ (f (k₀ r) ⟨r, rfl⟩).1
          invFun := fun r ↦ ((f (k₀ r)).symm ⟨r, rfl⟩).1
          left_inv := fun r ↦ by
            dsimp only
            have key : ∀ {a b : Fin L} (hab : a = b) (x : Fin K) (hx : k₀ x = a),
                ((f a).symm ⟨x, hx⟩).1 = ((f b).symm ⟨x, hx.trans hab⟩).1 := by
              rintro a _ rfl x hx; rfl
            let y := f (k₀ r) ⟨r, rfl⟩
            rw [key y.2 y.1 rfl]
            change ((f (k₀ r)).symm (f (k₀ r) ⟨r, rfl⟩)).1 = r
            rw [Equiv.symm_apply_apply]
          right_inv := fun r ↦ by
            dsimp only
            have key : ∀ {a b : Fin L} (hab : a = b) (x : Fin K) (hx : k₀ x = a),
                (f a ⟨x, hx⟩).1 = (f b ⟨x, hx.trans hab⟩).1 := by
              rintro a _ rfl x hx; rfl
            let y := (f (k₀ r)).symm ⟨r, rfl⟩
            rw [key y.2 y.1 rfl]
            change (f (k₀ r) ((f (k₀ r)).symm ⟨r, rfl⟩)).1 = r
            rw [Equiv.apply_symm_apply] }
      property := fun r ↦ (f (k₀ r) ⟨r, rfl⟩).2 }
  left_inv σ := Subtype.ext (Equiv.ext fun _ ↦ rfl)
  right_inv f := by
    funext a
    ext ⟨r, hr⟩
    subst hr
    rfl

private theorem card_tuple_fiber_eq_of_map_eq {K L : ℕ} {k k₀ : Fin K → Fin L}
    (hmap : (Finset.univ.val.map fun r : Fin K ↦ (k r : ℕ) + 1) =
      (Finset.univ.val.map fun r : Fin K ↦ (k₀ r : ℕ) + 1)) (a : Fin L) :
    Fintype.card {r : Fin K // k r = a} = Fintype.card {r : Fin K // k₀ r = a} := by
  have hcnt := congrArg (Multiset.count ((a : ℕ) + 1)) hmap
  simp only [Multiset.count_map] at hcnt
  have hfilter : ∀ g : Fin K → Fin L,
      (Multiset.filter (fun r ↦ (a : ℕ) + 1 = (g r : ℕ) + 1) Finset.univ.val).card =
        Fintype.card {r : Fin K // g r = a} := fun g ↦ by
    rw [Fintype.card_subtype]
    change (Finset.univ.filter (fun r : Fin K ↦ (a : ℕ) + 1 = (g r : ℕ) + 1)).card =
      (Finset.univ.filter (fun r : Fin K ↦ g r = a)).card
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ Fin.val_injective (Nat.succ.inj h.symm), fun h ↦ by rw [h]⟩
  rw [← hfilter k, ← hfilter k₀]
  exact hcnt

private theorem exists_perm_comp_eq_of_map_eq {K L : ℕ} {k k₀ : Fin K → Fin L}
    (hmap : (Finset.univ.val.map fun r : Fin K ↦ (k r : ℕ) + 1) =
      (Finset.univ.val.map fun r : Fin K ↦ (k₀ r : ℕ) + 1)) :
    ∃ τ : Equiv.Perm (Fin K), ∀ r : Fin K, k₀ (τ r) = k r := by
  classical
  let e' : ∀ a : Fin L, {r : Fin K // k r = a} ≃ {r : Fin K // k₀ r = a} := fun a ↦
    Fintype.equivOfCardEq (card_tuple_fiber_eq_of_map_eq hmap a)
  refine ⟨{
    toFun := fun r ↦ (e' (k r) ⟨r, rfl⟩).1
    invFun := fun r ↦ ((e' (k₀ r)).symm ⟨r, rfl⟩).1
    left_inv := fun r ↦ by
      dsimp only
      have key : ∀ {a b : Fin L} (hab : a = b) (x : Fin K) (hx : k₀ x = a),
          ((e' a).symm ⟨x, hx⟩).1 = ((e' b).symm ⟨x, hx.trans hab⟩).1 := by
        rintro a _ rfl x hx; rfl
      let y := e' (k r) ⟨r, rfl⟩
      rw [key y.2 y.1 rfl]
      change ((e' (k r)).symm (e' (k r) ⟨r, rfl⟩)).1 = r
      rw [Equiv.symm_apply_apply]
    right_inv := fun r ↦ by
      dsimp only
      have key : ∀ {a b : Fin L} (hab : a = b) (x : Fin K) (hx : k x = a),
          (e' a ⟨x, hx⟩).1 = (e' b ⟨x, hx.trans hab⟩).1 := by
        rintro a _ rfl x hx; rfl
      let y := (e' (k₀ r)).symm ⟨r, rfl⟩
      rw [key y.2 y.1 rfl]
      change (e' (k₀ r) ((e' (k₀ r)).symm ⟨r, rfl⟩)).1 = r
      rw [Equiv.apply_symm_apply]
  }, fun r ↦ (e' (k r) ⟨r, rfl⟩).2⟩

private theorem card_partition_fiber_mul_prod_factorial {K m L : ℕ} (μ : m.Partition)
    (S : Finset (Fin K → Fin L))
    (hS_def : S = (Finset.univ : Finset (Fin K → Fin L)).filter
      (fun k ↦ (Finset.univ.val.map fun r : Fin K ↦ (k r : ℕ) + 1) = μ.parts))
    (hS_ne : S.Nonempty) :
    S.card * (∏ i ∈ μ.parts.toFinset, (μ.parts.count i)!) = K ! := by
  classical
  obtain ⟨k₀, hk₀⟩ := hS_ne
  rw [hS_def] at hk₀
  have hk₀_map : (Finset.univ.val.map fun r : Fin K ↦ (k₀ r : ℕ) + 1) = μ.parts :=
    (Finset.mem_filter.mp hk₀).2
  let orbMap : Equiv.Perm (Fin K) → {k : Fin K → Fin L // k ∈ S} := fun σ ↦
    ⟨fun r ↦ k₀ (σ r), by
      rw [hS_def, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hperm : (Finset.univ.val.map σ) = Finset.univ.val :=
        Finset.val_inj.mpr (Finset.map_univ_equiv σ)
      calc (Finset.univ.val.map fun r : Fin K ↦ (k₀ (σ r) : ℕ) + 1)
          = (Finset.univ.val.map σ).map (fun r : Fin K ↦ (k₀ r : ℕ) + 1) := by
            rw [Multiset.map_map]; rfl
        _ = Finset.univ.val.map (fun r : Fin K ↦ (k₀ r : ℕ) + 1) := by rw [hperm]
        _ = μ.parts := hk₀_map⟩
  have hfib : ∀ k : {k : Fin K → Fin L // k ∈ S},
      Fintype.card {σ : Equiv.Perm (Fin K) // orbMap σ = k} = Fintype.card (tupleStab k₀) := by
    rintro ⟨k, hk⟩
    rw [hS_def, Finset.mem_filter] at hk
    obtain ⟨τ, hτ⟩ := exists_perm_comp_eq_of_map_eq (hk.2.trans hk₀_map.symm)
    refine Fintype.card_congr
      { toFun := fun ⟨σ, hσ⟩ ↦ ⟨σ * τ⁻¹, fun r ↦ by
          have h1 : k₀ (σ (τ⁻¹ r)) = k (τ⁻¹ r) := congrFun (congrArg Subtype.val hσ) (τ⁻¹ r)
          change k₀ (σ (τ⁻¹ r)) = k₀ r
          rw [h1, ← hτ (τ⁻¹ r)]
          change k₀ (τ (τ.symm r)) = k₀ r
          rw [Equiv.apply_symm_apply]⟩
        invFun := fun ⟨π, hπ⟩ ↦ ⟨π * τ, Subtype.ext <| funext fun r ↦ by
          change k₀ (π (τ r)) = k r
          rw [hπ (τ r), hτ r]⟩
        left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext (inv_mul_cancel_right σ τ)
        right_inv := fun ⟨π, _⟩ ↦ Subtype.ext (mul_inv_cancel_right π τ) }
  have htotal : K ! = S.card * Fintype.card (tupleStab k₀) := by
    calc K ! = (Fintype.card (Fin K))! := by rw [Fintype.card_fin]
      _ = Fintype.card (Equiv.Perm (Fin K)) := (Fintype.card_perm).symm
      _ = Fintype.card ((k : {k : Fin K → Fin L // k ∈ S}) ×
            {σ : Equiv.Perm (Fin K) // orbMap σ = k}) :=
          Fintype.card_congr (Equiv.sigmaFiberEquiv orbMap).symm
      _ = ∑ k : {k : Fin K → Fin L // k ∈ S},
            Fintype.card {σ : Equiv.Perm (Fin K) // orbMap σ = k} := Fintype.card_sigma
      _ = ∑ _k : {k : Fin K → Fin L // k ∈ S}, Fintype.card (tupleStab k₀) :=
          Finset.sum_congr rfl fun k _ ↦ hfib k
      _ = S.card * Fintype.card (tupleStab k₀) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
  have hstab : Fintype.card (tupleStab k₀) =
      ∏ i ∈ μ.parts.toFinset, (μ.parts.count i)! := by
    rw [Fintype.card_congr (tupleStabEquivPi k₀), Fintype.card_pi]
    simp_rw [Fintype.card_perm]
    let f : Fin L → ℕ := fun a ↦ (a : ℕ) + 1
    have hf_inj : Function.Injective f := fun a b hab ↦ Fin.val_injective (Nat.succ.inj hab)
    have hcnt_a : ∀ a : Fin L, Fintype.card {r : Fin K // k₀ r = a} = μ.parts.count (f a) :=
      fun a ↦ by
        rw [← hk₀_map, Multiset.count_map, Fintype.card_subtype]
        change (Finset.univ.filter (fun r : Fin K ↦ k₀ r = a)).card =
          (Finset.univ.filter (fun r : Fin K ↦ f a = f (k₀ r))).card
        congr 1
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
        exact ⟨fun h ↦ by rw [h], fun h ↦ Fin.val_injective (Nat.succ.inj h.symm)⟩
    have hsub : μ.parts.toFinset ⊆ Finset.univ.image f := fun i hi ↦ by
      rw [Multiset.mem_toFinset, ← hk₀_map, Multiset.mem_map] at hi
      obtain ⟨r, _, rfl⟩ := hi
      exact Finset.mem_image_of_mem f (Finset.mem_univ (k₀ r))
    calc ∏ a : Fin L, (Fintype.card {r : Fin K // k₀ r = a})!
        = ∏ a : Fin L, (μ.parts.count (f a))! :=
          Finset.prod_congr rfl fun a _ ↦ congrArg Nat.factorial (hcnt_a a)
      _ = ∏ i ∈ Finset.univ.image f, (μ.parts.count i)! :=
          (Finset.prod_image (f := fun i ↦ (μ.parts.count i)!)
            (fun a _ b _ hab ↦ hf_inj hab)).symm
      _ = ∏ i ∈ μ.parts.toFinset, (μ.parts.count i)! :=
          (Finset.prod_subset hsub fun i _ hi ↦ by
            rw [Multiset.count_eq_zero_of_notMem (by simpa using hi), Nat.factorial_zero]).symm
  rw [htotal, hstab]

/-- **Orbit-stabilizer counting on partition fibers**: for $K, m, L \in \mathbb{N}$ and
$\mu \vdash m$, let
$S \coloneqq \{k \in [L]^K : (k_0 + 1, \dots, k_{K-1} + 1) = \mu \text{ as multisets}\}$.
Then $|S|^2 z_\mu = K! \sum_{k \in S} \prod_{r=0}^{K-1} (k_r + 1)$. -/
theorem partition_orbit_stabilizer (K m L : ℕ) (μ : m.Partition) :
    let S := (Finset.univ : Finset (Fin K → Fin L)).filter
      (fun k ↦ (Finset.univ.val.map fun r : Fin K ↦ (k r : ℕ) + 1) = μ.parts)
    (S.card : ℝ) ^ 2 * (TauCeti.zPart μ : ℝ) =
      (K.factorial : ℝ) * ∑ k ∈ S, ∏ r : Fin K, ((k r : ℝ) + 1) := by
  intro S
  by_cases hS : S.Nonempty
  · have hnat : S.card ^ 2 * TauCeti.zPart μ =
        K ! * ∑ k ∈ S, ∏ r : Fin K, ((k r : ℕ) + 1) := by
      have hcount := card_partition_fiber_mul_prod_factorial μ S rfl hS
      have hprod_k : ∀ k ∈ S,
          ∏ r : Fin K, ((k r : ℕ) + 1) = ∏ i ∈ μ.parts.toFinset, i ^ μ.parts.count i :=
        fun k hk ↦ by
          have hk_map : (Finset.univ.val.map fun r : Fin K ↦ (k r : ℕ) + 1) = μ.parts :=
            (Finset.mem_filter.mp hk).2
          have hmp : (Finset.univ.val.map fun r : Fin K ↦ (k r : ℕ) + 1).prod =
              ∏ r : Fin K, ((k r : ℕ) + 1) := rfl
          rw [← hmp, hk_map, Finset.prod_multiset_count]
      rw [Finset.sum_congr rfl hprod_k, Finset.sum_const, smul_eq_mul,
        TauCeti.zPart_def, Finset.prod_mul_distrib]
      simp only [TauCeti.partMultiplicity_eq_count]
      calc S.card ^ 2 *
            ((∏ i ∈ μ.parts.toFinset, i ^ μ.parts.count i) *
              (∏ i ∈ μ.parts.toFinset, (μ.parts.count i)!))
          = S.card * (S.card * ∏ i ∈ μ.parts.toFinset, (μ.parts.count i)!) *
              (∏ i ∈ μ.parts.toFinset, i ^ μ.parts.count i) := by ring
        _ = S.card * K ! * (∏ i ∈ μ.parts.toFinset, i ^ μ.parts.count i) := by rw [hcount]
        _ = K ! * (S.card * ∏ i ∈ μ.parts.toFinset, i ^ μ.parts.count i) := by ring
    exact_mod_cast hnat
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp

end PartitionOrbit

/-! ### 4. Even Moments of `unitaryLogDeriv` on the Open Unit Disc -/

section EvenMoments

private theorem sum_succ_mul_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (L : ℕ) :
    ∑ j ∈ Finset.range L, ((j : ℝ) + 1) * x ^ j ≤ (1 - x)⁻¹ ^ 2 := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hgeom : ∀ n : ℕ, (1 - x) * ∑ j ∈ Finset.range n, x ^ j = 1 - x ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hmul : ∀ n : ℕ, (1 - x) * ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * x ^ j =
      (∑ j ∈ Finset.range n, x ^ j) - (n : ℝ) * x ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
      push_cast
      ring
  have hle1 : (1 - x) * ∑ j ∈ Finset.range L, ((j : ℝ) + 1) * x ^ j ≤
      ∑ j ∈ Finset.range L, x ^ j := by
    rw [hmul L]
    exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg L) (pow_nonneg hx0 L))
  have hle2 : (1 - x) ^ 2 * ∑ j ∈ Finset.range L, ((j : ℝ) + 1) * x ^ j ≤ 1 := by
    calc (1 - x) ^ 2 * ∑ j ∈ Finset.range L, ((j : ℝ) + 1) * x ^ j
        = (1 - x) * ((1 - x) * ∑ j ∈ Finset.range L, ((j : ℝ) + 1) * x ^ j) := by ring
      _ ≤ (1 - x) * ∑ j ∈ Finset.range L, x ^ j := mul_le_mul_of_nonneg_left hle1 h1x.le
      _ = 1 - x ^ L := hgeom L
      _ ≤ 1 := sub_le_self _ (pow_nonneg hx0 L)
  have hsq : 0 < (1 - x) ^ 2 := pow_pos h1x 2
  calc ∑ j ∈ Finset.range L, ((j : ℝ) + 1) * x ^ j
      ≤ 1 / (1 - x) ^ 2 := (le_div_iff₀' hsq).mpr hle2
    _ = (1 - x)⁻¹ ^ 2 := by rw [one_div, inv_pow]

private def partOfTuple {K L : ℕ} (k : Fin K → Fin L) :
    (∑ r : Fin K, ((k r : ℕ) + 1)).Partition where
  parts := Finset.univ.val.map fun r : Fin K ↦ (k r : ℕ) + 1
  parts_pos := by
    intro i ha
    obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp ha
    exact Nat.succ_pos _
  parts_sum := rfl

private theorem sum_partition_fiber_eq_sum_univ {α : Type*} [AddCommMonoid α]
    (K L : ℕ) (g : (Fin K → Fin L) → α) :
    ∑ m ∈ Finset.range (K * L + 1), ∑ μ : m.Partition,
        ∑ k ∈ (Finset.univ : Finset (Fin K → Fin L)).filter
          (fun k ↦ (Finset.univ.val.map fun r : Fin K ↦ (k r : ℕ) + 1) = μ.parts), g k =
      ∑ k : Fin K → Fin L, g k := by
  simp_rw [Finset.sum_filter]
  have hinner : ∀ m : ℕ,
      (∑ μ : m.Partition, ∑ k : Fin K → Fin L,
        if (Finset.univ.val.map fun r : Fin K ↦ (k r : ℕ) + 1) = μ.parts then g k else 0) =
        ∑ k : Fin K → Fin L, ∑ μ : m.Partition,
          if (Finset.univ.val.map fun r : Fin K ↦ (k r : ℕ) + 1) = μ.parts then g k else 0 :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let m₀ : ℕ := ∑ r : Fin K, ((k r : ℕ) + 1)
  let μ₀ : m₀.Partition := partOfTuple k
  have hm₀_M : m₀ ∈ Finset.range (K * L + 1) := by
    rw [Finset.mem_range]
    have hle : m₀ ≤ ∑ _r : Fin K, L := Finset.sum_le_sum fun r _ ↦ (k r).isLt
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  rw [Finset.sum_eq_single m₀]
  · rw [Finset.sum_eq_single μ₀]
    · simp [μ₀, partOfTuple]
    · intro μ _ hμ
      exact ite_eq_right_iff.mpr fun heq ↦ absurd (Nat.Partition.ext heq.symm) hμ
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro m _ hm
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    refine ite_eq_right_iff.mpr fun heq ↦ False.elim <| hm ?_
    have h1 := congrArg Multiset.sum heq
    rw [μ.parts_sum] at h1
    exact h1.symm
  · intro h; exact False.elim (h hm₀_M)

private theorem integral_unitaryWeylMeasure_partialSum_pow_two_mul_le (N K L : ℕ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    ∫ θ, ‖-∑ j ∈ Finset.range L, z ^ j * starRingEnd ℂ (unitaryPowerSum N (j + 1) θ)‖ ^
          (2 * K) ∂(TauCeti.unitaryWeylMeasure N) ≤
      (K.factorial : ℝ) * (1 - ‖z‖ ^ 2)⁻¹ ^ (2 * K) := by
  let S_fib : (m : ℕ) → m.Partition → Finset (Fin K → Fin L) := fun _ μ ↦
    (Finset.univ : Finset (Fin K → Fin L)).filter
      (fun k ↦ (Finset.univ.val.map fun r : Fin K ↦ (k r : ℕ) + 1) = μ.parts)
  let M : Finset ℕ := Finset.range (K * L + 1)
  let c : (m : ℕ) → m.Partition → ℂ := fun m μ ↦
    ((S_fib m μ).card : ℂ) * starRingEnd ℂ z ^ (m - K)
  let T : (Fin N → ℝ) → ℂ := fun θ ↦
    ∑ j : Fin L, starRingEnd ℂ z ^ (j : ℕ) * unitaryPowerSum N ((j : ℕ) + 1 : ℤ) θ
  have hnorm_eq : ∀ θ : Fin N → ℝ,
      ‖-∑ j ∈ Finset.range L, z ^ j * starRingEnd ℂ (unitaryPowerSum N (j + 1) θ)‖ ^ (2 * K) =
        ‖T θ ^ K‖ ^ 2 := fun θ ↦ by
    have hconj : starRingEnd ℂ (T θ) =
        ∑ j ∈ Finset.range L, z ^ j * starRingEnd ℂ (unitaryPowerSum N (j + 1) θ) := by
      simp only [T, map_sum, map_mul, map_pow, RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [← Fin.sum_univ_eq_sum_range]
    rw [← hconj, norm_neg, Complex.norm_conj, norm_pow, mul_comm 2 K, pow_mul]
  have hT_pow : ∀ θ : Fin N → ℝ,
      T θ ^ K = ∑ m ∈ M, ∑ μ : m.Partition,
        c m μ * (μ.parts.map fun a : ℕ ↦ unitaryPowerSum N (a : ℤ) θ).prod := fun θ ↦ by
    let g : (Fin K → Fin L) → ℂ := fun k ↦
      ∏ r : Fin K, (starRingEnd ℂ z ^ (k r : ℕ) * unitaryPowerSum N ((k r : ℕ) + 1 : ℤ) θ)
    have hpow : T θ ^ K = ∑ k : Fin K → Fin L, g k := by
      rw [Finset.sum_pow', Fintype.piFinset_univ]
    have hterm : ∀ m ∈ M, ∀ μ : m.Partition,
        c m μ * (μ.parts.map fun a : ℕ ↦ unitaryPowerSum N (a : ℤ) θ).prod =
          ∑ k ∈ S_fib m μ, g k := fun m _ μ ↦ by
      have hg_eq : ∀ k ∈ S_fib m μ,
          g k = starRingEnd ℂ z ^ (m - K) *
            (μ.parts.map fun a : ℕ ↦ unitaryPowerSum N (a : ℤ) θ).prod := fun k hk ↦ by
        have hk_map : (Finset.univ.val.map fun r : Fin K ↦ (k r : ℕ) + 1) = μ.parts :=
          (Finset.mem_filter.mp hk).2
        have hm_sum : ∑ r : Fin K, (k r : ℕ) + K = m := by
          have h1 : (Finset.univ.val.map fun r : Fin K ↦ (k r : ℕ) + 1).sum = μ.parts.sum :=
            congrArg Multiset.sum hk_map
          rw [μ.parts_sum] at h1
          change ∑ r : Fin K, ((k r : ℕ) + 1) = m at h1
          rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one] at h1
        have hsub : ∑ r : Fin K, (k r : ℕ) = m - K := eq_tsub_of_add_eq hm_sum
        have hprod : ∏ r : Fin K, unitaryPowerSum N ((k r : ℕ) + 1 : ℤ) θ =
            (μ.parts.map fun a : ℕ ↦ unitaryPowerSum N (a : ℤ) θ).prod := by
          have hmap_prod : (Finset.univ.val.map fun r : Fin K ↦
                unitaryPowerSum N (((k r : ℕ) + 1 : ℕ) : ℤ) θ).prod =
              ((Finset.univ.val.map fun r : Fin K ↦ (k r : ℕ) + 1).map
                fun a : ℕ ↦ unitaryPowerSum N (a : ℤ) θ).prod := by
            rw [Multiset.map_map]; rfl
          rw [hk_map] at hmap_prod
          rw [← hmap_prod]
          rfl
        simp only [g, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsub, hprod]
      rw [Finset.sum_congr rfl hg_eq, Finset.sum_const, nsmul_eq_mul]
      simp only [c, mul_assoc]
    rw [hpow, Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun μ _ ↦ hterm m hm μ]
    exact (sum_partition_fiber_eq_sum_univ K L g).symm
  have hL2 : ∫ θ, ‖T θ ^ K‖ ^ 2 ∂(TauCeti.unitaryWeylMeasure N) ≤
      ∑ m ∈ M, ∑ μ : m.Partition, ‖c m μ‖ ^ 2 * (TauCeti.zPart μ : ℝ) := by
    simp_rw [hT_pow]
    exact integral_unitaryWeylMeasure_psum_sq_le N M c
  have hrhs_eq : ∑ m ∈ M, ∑ μ : m.Partition, ‖c m μ‖ ^ 2 * (TauCeti.zPart μ : ℝ) =
      (K.factorial : ℝ) * (∑ j ∈ Finset.range L, ((j : ℝ) + 1) * (‖z‖ ^ 2) ^ j) ^ K := by
    have hterm_r : ∀ m : ℕ, ∀ μ : m.Partition,
        ‖c m μ‖ ^ 2 * (TauCeti.zPart μ : ℝ) =
          (‖z‖ ^ 2) ^ (m - K) * (((S_fib m μ).card : ℝ) ^ 2 * (TauCeti.zPart μ : ℝ)) :=
      fun m μ ↦ by
        simp only [c, norm_mul, norm_pow, Complex.norm_conj, Complex.norm_natCast]
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (m - K) 2, pow_mul]
        ring
    let h : (Fin K → Fin L) → ℝ := fun k ↦
      ∏ r : Fin K, (((k r : ℝ) + 1) * (‖z‖ ^ 2) ^ (k r : ℕ))
    have hrecomb : ∀ m ∈ M, ∀ μ : m.Partition,
        ‖c m μ‖ ^ 2 * (TauCeti.zPart μ : ℝ) = (K.factorial : ℝ) * ∑ k ∈ S_fib m μ, h k :=
      fun m _ μ ↦ by
        rw [hterm_r m μ, partition_orbit_stabilizer K m L μ, mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_map : (Finset.univ.val.map fun r : Fin K ↦ (k r : ℕ) + 1) = μ.parts :=
          (Finset.mem_filter.mp hk).2
        have hm_sum : ∑ r : Fin K, (k r : ℕ) + K = m := by
          have h1 : (Finset.univ.val.map fun r : Fin K ↦ (k r : ℕ) + 1).sum = μ.parts.sum :=
            congrArg Multiset.sum hk_map
          rw [μ.parts_sum] at h1
          change ∑ r : Fin K, ((k r : ℕ) + 1) = m at h1
          rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one] at h1
        have hsub : m - K = ∑ r : Fin K, (k r : ℕ) := (eq_tsub_of_add_eq hm_sum).symm
        simp only [h, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsub]
        rw [mul_comm]
    rw [Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun μ _ ↦ hrecomb m hm μ]
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [sum_partition_fiber_eq_sum_univ K L h]
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ((j : ℝ) + 1) * (‖z‖ ^ 2) ^ j)]
    rw [Finset.sum_pow', Fintype.piFinset_univ]
  have hz2_lt : ‖z‖ ^ 2 < 1 := by
    have : ‖z‖ ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith [norm_nonneg z]) hz
    linarith
  have hsum_bd := sum_succ_mul_pow_le (sq_nonneg ‖z‖) hz2_lt L
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range L, ((j : ℝ) + 1) * (‖z‖ ^ 2) ^ j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (pow_nonneg (sq_nonneg _) j)
  have hpow_bd : (∑ j ∈ Finset.range L, ((j : ℝ) + 1) * (‖z‖ ^ 2) ^ j) ^ K ≤
      (1 - ‖z‖ ^ 2)⁻¹ ^ (2 * K) := by
    calc (∑ j ∈ Finset.range L, ((j : ℝ) + 1) * (‖z‖ ^ 2) ^ j) ^ K
        ≤ ((1 - ‖z‖ ^ 2)⁻¹ ^ 2) ^ K := pow_le_pow_left₀ hsum_nonneg hsum_bd K
      _ = (1 - ‖z‖ ^ 2)⁻¹ ^ (2 * K) := by rw [← pow_mul]
  simp_rw [hnorm_eq]
  calc ∫ θ, ‖T θ ^ K‖ ^ 2 ∂(TauCeti.unitaryWeylMeasure N)
      ≤ ∑ m ∈ M, ∑ μ : m.Partition, ‖c m μ‖ ^ 2 * (TauCeti.zPart μ : ℝ) := hL2
    _ = (K.factorial : ℝ) * (∑ j ∈ Finset.range L, ((j : ℝ) + 1) * (‖z‖ ^ 2) ^ j) ^ K := hrhs_eq
    _ ≤ (K.factorial : ℝ) * (1 - ‖z‖ ^ 2)⁻¹ ^ (2 * K) :=
        mul_le_mul_of_nonneg_left hpow_bd (Nat.cast_nonneg _)

/-- **Weyl integration equality for even powers of `unitaryLogDeriv`**: for any `N K : ℕ` and
any `z : ℂ` off the unit circle (`‖z‖ ≠ 1`),
$\int_{U(N)} |P_U'(z)/P_U(z)|^{2K}\,\mathrm{d}\mu_{U(N)}(U) =
\int_{\mathbb{R}^N} |P_{\mathrm{diag}(e^{i\theta})}'(z)/P_{\mathrm{diag}(e^{i\theta})}(z)|^{2K}
\,\mathrm{d}\mu_{\mathrm{Weyl}, N}(\theta)$. -/
theorem integral_haarProb_norm_unitaryLogDeriv_pow_two_mul_eq_unitaryWeylMeasure
    (N K : ℕ) {z : ℂ} (hz : ‖z‖ ≠ 1) :
    ∫ U, ‖unitaryLogDeriv U z‖ ^ (2 * K)
        ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)) =
      ∫ θ, ‖unitaryLogDeriv (TauCeti.unitaryTorusDiag N θ) z‖ ^ (2 * K)
        ∂(TauCeti.unitaryWeylMeasure N) :=
  TauCeti.integral_haarProb_unitaryGroup_eq_unitaryWeylMeasure_of_continuous_real
    ((continuous_unitaryLogDeriv_of_norm_ne_one hz).norm.pow (2 * K))
    ((isClassFunction_unitaryLogDeriv z).comp fun w : ℂ ↦ ‖w‖ ^ (2 * K))

/-- **Main even-moment upper bound on the Weyl torus**: for all `N K : ℕ` and every `z : ℂ`
with `‖z‖ < 1`,
$\int_{\mathbb{R}^N} |P_{\mathrm{diag}(e^{i\theta})}'(z)/P_{\mathrm{diag}(e^{i\theta})}(z)|^{2K}
\,\mathrm{d}\mu_{\mathrm{Weyl}, N}(\theta) \le K!\,(1 - |z|^2)^{-2K}$. -/
theorem integral_unitaryWeylMeasure_norm_unitaryLogDeriv_pow_two_mul_le
    (N K : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    ∫ θ, ‖unitaryLogDeriv (TauCeti.unitaryTorusDiag N θ) z‖ ^ (2 * K)
        ∂(TauCeti.unitaryWeylMeasure N) ≤
      (K.factorial : ℝ) * (1 - ‖z‖ ^ 2)⁻¹ ^ (2 * K) := by
  let f : (Fin N → ℝ) → ℂ := fun θ ↦ unitaryLogDeriv (TauCeti.unitaryTorusDiag N θ) z
  let S : ℕ → (Fin N → ℝ) → ℂ := fun L θ ↦
    -∑ k ∈ Finset.range L, z ^ k * starRingEnd ℂ (unitaryPowerSum N (k + 1) θ)
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz
  have hrem : ∀ L θ, ‖f θ - S L θ‖ ≤ (N : ℝ) * ‖z‖ ^ L / (1 - ‖z‖) := fun L θ ↦
    norm_unitaryLogDeriv_sub_partialSum_le θ hz L
  have hf_bound : ∀ θ, ‖f θ‖ ≤ (N : ℝ) / (1 - ‖z‖) := fun θ ↦ by
    have h0 := hrem 0 θ
    simp only [S, Finset.range_zero, Finset.sum_empty, neg_zero, sub_zero, pow_zero, mul_one] at h0
    exact h0
  have hS_bound : ∀ L θ, ‖S L θ‖ ≤ 2 * (N : ℝ) / (1 - ‖z‖) := fun L θ ↦ by
    have hpow1 : ‖z‖ ^ L ≤ 1 := pow_le_one₀ (norm_nonneg z) hz.le
    have hsub : ‖S L θ‖ ≤ ‖f θ‖ + ‖f θ - S L θ‖ := by
      calc ‖S L θ‖ = ‖f θ - (f θ - S L θ)‖ := by ring_nf
        _ ≤ ‖f θ‖ + ‖f θ - S L θ‖ := norm_sub_le _ _
    calc ‖S L θ‖ ≤ (N : ℝ) / (1 - ‖z‖) + (N : ℝ) * ‖z‖ ^ L / (1 - ‖z‖) :=
          hsub.trans (add_le_add (hf_bound θ) (hrem L θ))
      _ ≤ (N : ℝ) / (1 - ‖z‖) + (N : ℝ) * 1 / (1 - ‖z‖) := by
          gcongr
      _ = 2 * (N : ℝ) / (1 - ‖z‖) := by ring
  let C : ℝ := (2 * (N : ℝ) / (1 - ‖z‖)) ^ (2 * K)
  have hS_meas : ∀ L : ℕ, AEStronglyMeasurable (fun θ ↦ ‖S L θ‖ ^ (2 * K))
      (TauCeti.unitaryWeylMeasure N) := fun L ↦ by
    have hc : Continuous (S L) := Continuous.neg <| continuous_finsetSum _ fun k _ ↦
      continuous_const.mul (Complex.continuous_conj.comp (continuous_unitaryPowerSum N (k + 1)))
    exact (hc.norm.pow (2 * K)).aestronglyMeasurable
  have hS_dom : ∀ L : ℕ, ∀ᵐ θ ∂(TauCeti.unitaryWeylMeasure N), ‖‖S L θ‖ ^ (2 * K)‖ ≤ C :=
    fun L ↦ Eventually.of_forall fun θ ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hS_bound L θ) _
  have hS_lim : ∀ᵐ θ ∂(TauCeti.unitaryWeylMeasure N),
      Tendsto (fun L ↦ ‖S L θ‖ ^ (2 * K)) atTop (nhds (‖f θ‖ ^ (2 * K))) :=
    Eventually.of_forall fun θ ↦ by
      have ht0 : Tendsto (fun L : ℕ ↦ (N : ℝ) * ‖z‖ ^ L / (1 - ‖z‖)) atTop (nhds 0) := by
        have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz
        simpa [mul_zero, zero_div] using (hpow.const_mul (N : ℝ)).div_const (1 - ‖z‖)
      have hS_t : Tendsto (fun L ↦ S L θ) atTop (nhds (f θ)) :=
        tendsto_iff_norm_sub_tendsto_zero.mpr <|
          squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun L ↦ by rw [norm_sub_rev]; exact hrem L θ) ht0
      exact (hS_t.norm.pow (2 * K))
  have htend : Tendsto
      (fun L ↦ ∫ θ, ‖S L θ‖ ^ (2 * K) ∂(TauCeti.unitaryWeylMeasure N))
      atTop (nhds (∫ θ, ‖f θ‖ ^ (2 * K) ∂(TauCeti.unitaryWeylMeasure N))) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ C) hS_meas (integrable_const C)
      hS_dom hS_lim
  exact le_of_tendsto htend (Eventually.of_forall fun L ↦
    integral_unitaryWeylMeasure_partialSum_pow_two_mul_le N K L hz)

/-- **Main even-moment upper bound on `U(N)`**: for all `N K : ℕ` and every `z : ℂ` with
`‖z‖ < 1`,
$\int_{U(N)} |P_U'(z)/P_U(z)|^{2K}\,\mathrm{d}\mu_{U(N)}(U) \le K!\,(1 - |z|^2)^{-2K}$. -/
theorem integral_haarProb_norm_unitaryLogDeriv_pow_two_mul_le
    (N K : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    ∫ U, ‖unitaryLogDeriv U z‖ ^ (2 * K)
        ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)) ≤
      (K.factorial : ℝ) * (1 - ‖z‖ ^ 2)⁻¹ ^ (2 * K) := by
  rw [integral_haarProb_norm_unitaryLogDeriv_pow_two_mul_eq_unitaryWeylMeasure N K hz.ne]
  exact integral_unitaryWeylMeasure_norm_unitaryLogDeriv_pow_two_mul_le N K hz

end EvenMoments

/-! ### 5. Evaluation at $z_0 = 1 - 1/N$ and $N = 1, K = 1$ Equality Witness -/

section Z0Moments

private theorem norm_z0_lt_one {N : ℕ} (hN : 1 ≤ N) :
    ‖((1 - 1 / (N : ℝ) : ℝ) : ℂ)‖ < 1 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ge : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hdiv_pos : 0 < 1 / (N : ℝ) := div_pos one_pos hN_pos
  have hdiv_le : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ hN_ge hN_pos.le
  rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hdiv_le)]
  linarith

private theorem inv_one_sub_norm_z0_sq_le {N : ℕ} (hN : 1 ≤ N) :
    (1 - ‖((1 - 1 / (N : ℝ) : ℝ) : ℂ)‖ ^ 2)⁻¹ ≤ (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ge : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hdiv_le : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ hN_ge hN_pos.le
  rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hdiv_le)]
  have hinv_pos : 0 < 1 / (N : ℝ) := div_pos one_pos hN_pos
  have hid : 1 - (1 - 1 / (N : ℝ)) ^ 2 = (2 * (N : ℝ) - 1) / (N : ℝ) ^ 2 := by
    field_simp
    ring
  have hge : 1 / (N : ℝ) ≤ 1 - (1 - 1 / (N : ℝ)) ^ 2 := by
    rw [hid, div_le_div_iff₀ hN_pos (sq_pos_of_pos hN_pos)]
    nlinarith
  calc (1 - (1 - 1 / (N : ℝ)) ^ 2)⁻¹
      ≤ (1 / (N : ℝ))⁻¹ := inv_anti₀ hinv_pos hge
    _ = (N : ℝ) := by rw [one_div, inv_inv]

/-- **Evaluation at $z_0 = 1 - 1/N$ on the Weyl torus**: for $N \ge 1$ and $K \in \mathbb{N}$,
$\int_{\mathbb{R}^N} |P_{\mathrm{diag}(e^{i\theta})}'(z_0)/
P_{\mathrm{diag}(e^{i\theta})}(z_0)|^{2K}\,\mathrm{d}\mu_{\mathrm{Weyl}, N}(\theta) \le
K!\,N^{2K}$. -/
theorem integral_unitaryWeylMeasure_norm_unitaryLogDeriv_z0_pow_two_mul_le
    {N : ℕ} (hN : 1 ≤ N) (K : ℕ) :
    ∫ θ, ‖unitaryLogDeriv (TauCeti.unitaryTorusDiag N θ) ((1 - 1 / (N : ℝ) : ℝ) : ℂ)‖ ^
          (2 * K) ∂(TauCeti.unitaryWeylMeasure N) ≤
      (K.factorial : ℝ) * (N : ℝ) ^ (2 * K) := by
  have hz : ‖((1 - 1 / (N : ℝ) : ℝ) : ℂ)‖ < 1 := norm_z0_lt_one hN
  have h1 : (1 - ‖((1 - 1 / (N : ℝ) : ℝ) : ℂ)‖ ^ 2)⁻¹ ≤ (N : ℝ) :=
    inv_one_sub_norm_z0_sq_le hN
  have h0 : 0 ≤ (1 - ‖((1 - 1 / (N : ℝ) : ℝ) : ℂ)‖ ^ 2)⁻¹ := by
    have : 0 < 1 - ‖((1 - 1 / (N : ℝ) : ℝ) : ℂ)‖ ^ 2 := by
      have : ‖((1 - 1 / (N : ℝ) : ℝ) : ℂ)‖ ^ 2 < 1 := by
        nlinarith [norm_nonneg ((1 - 1 / (N : ℝ) : ℝ) : ℂ), hz]
      linarith
    exact inv_nonneg.mpr this.le
  calc ∫ θ, ‖unitaryLogDeriv (TauCeti.unitaryTorusDiag N θ)
          ((1 - 1 / (N : ℝ) : ℝ) : ℂ)‖ ^ (2 * K) ∂(TauCeti.unitaryWeylMeasure N)
      ≤ (K.factorial : ℝ) * (1 - ‖((1 - 1 / (N : ℝ) : ℝ) : ℂ)‖ ^ 2)⁻¹ ^ (2 * K) :=
        integral_unitaryWeylMeasure_norm_unitaryLogDeriv_pow_two_mul_le N K hz
    _ ≤ (K.factorial : ℝ) * (N : ℝ) ^ (2 * K) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 _) (Nat.cast_nonneg _)

/-- **Evaluation at $z_0 = 1 - 1/N$ on `U(N)`**: for $N \ge 1$ and $K \in \mathbb{N}$,
$\int_{U(N)} |P_U'(z_0)/P_U(z_0)|^{2K}\,\mathrm{d}\mu_{U(N)}(U) \le K!\,N^{2K}$. -/
theorem integral_haarProb_norm_unitaryLogDeriv_z0_pow_two_mul_le
    {N : ℕ} (hN : 1 ≤ N) (K : ℕ) :
    ∫ U, ‖unitaryLogDeriv U ((1 - 1 / (N : ℝ) : ℝ) : ℂ)‖ ^ (2 * K)
        ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)) ≤
      (K.factorial : ℝ) * (N : ℝ) ^ (2 * K) := by
  rw [integral_haarProb_norm_unitaryLogDeriv_pow_two_mul_eq_unitaryWeylMeasure N K
    (norm_z0_lt_one hN).ne]
  exact integral_unitaryWeylMeasure_norm_unitaryLogDeriv_z0_pow_two_mul_le hN K

/-- **Concrete $N = 1$, $K = 1$, $z = 0$ equality witness**: on $U(1)$,
$\int_{U(1)} |P_U'(0)/P_U(0)|^2\,\mathrm{d}\mu_{U(1)}(U) = 1$, showing equality in
`integral_haarProb_norm_unitaryLogDeriv_z0_pow_two_mul_le` at $N = 1, K = 1$. -/
theorem integral_haarProb_one_norm_unitaryLogDeriv_zero_sq :
    ∫ U : Matrix.unitaryGroup (Fin 1) ℂ, ‖unitaryLogDeriv U 0‖ ^ 2
      ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin 1) ℂ)) = 1 := by
  have h1 : ∫ U : Matrix.unitaryGroup (Fin 1) ℂ, ‖unitaryLogDeriv U 0‖ ^ 2
      ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin 1) ℂ)) =
      ∫ θ : Fin 1 → ℝ, ‖unitaryLogDeriv (TauCeti.unitaryTorusDiag 1 θ) 0‖ ^ 2
        ∂(TauCeti.unitaryWeylMeasure 1) := by
    simpa using integral_haarProb_norm_unitaryLogDeriv_pow_two_mul_eq_unitaryWeylMeasure 1 1
      (z := 0) (by simp)
  rw [h1]
  have hpt : (fun θ : Fin 1 → ℝ ↦ ‖unitaryLogDeriv (TauCeti.unitaryTorusDiag 1 θ) 0‖ ^ 2) =
      fun _ ↦ (1 : ℝ) := funext fun θ ↦ by
    rw [unitaryLogDeriv_unitaryTorusDiag_of_norm_ne_one θ (by simp), Fin.sum_univ_one, zero_sub,
      inv_neg, norm_neg, norm_inv, Complex.norm_exp_I_mul_ofReal, inv_one, one_pow]
  rw [hpt, integral_const, probReal_univ, one_smul]

end Z0Moments

end ProbabilityTheory
