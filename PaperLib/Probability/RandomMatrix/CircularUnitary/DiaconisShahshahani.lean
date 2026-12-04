/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.CentralLimitTheorem.JointCumulant
public import PaperLib.RepresentationTheory.ClassicalGroups.UnitaryWeylIntegration
public import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
public import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality

import PaperLib.Probability.RandomMatrix.CircularMorris
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Diaconis–Shahshahani Moment Formula and Gaussian Cumulant Vanishing on `U(N)`

This module develops the exact polynomial moment and cumulant theory of unitary trace power sums
`p_k(θ) = ∑_{j=0}^{N-1} exp(i k θ_j)` under the Weyl integration probability measure
`TauCeti.unitaryWeylMeasure N` on `Fin N → ℝ` (equivalently Haar measure on `U(N)`).

## Main declarations

* **Unitary power sums**: `ProbabilityTheory.unitaryPowerSum`,
  `ProbabilityTheory.unitaryPowerSum_def`, `ProbabilityTheory.unitaryPowerSum_zero`,
  `ProbabilityTheory.unitaryPowerSum_neg`, `ProbabilityTheory.norm_unitaryPowerSum_le`,
  `ProbabilityTheory.continuous_unitaryPowerSum`,
  `ProbabilityTheory.unitaryPowerSum_eq_trace_pow`, `ProbabilityTheory.eval_psumPart_exp`.
* **Schur orthogonality on the Weyl torus**:
  `ProbabilityTheory.integral_unitaryWeylMeasure_eval_schurPoly_mul_conj`.
* **Diaconis–Shahshahani moment theorem**:
  `ProbabilityTheory.integral_unitaryWeylMeasure_prod_unitaryPowerSum_eq_zero_of_sum_ne_zero`,
  `ProbabilityTheory.diaconisShahshahani_partition`,
  `ProbabilityTheory.complexGaussianPairMoment`,
  `ProbabilityTheory.complexGaussianPairMoment_def`,
  `ProbabilityTheory.integral_unitaryWeylMeasure_prod_unitaryPowerSum_eq_gaussian`.
* **Complex set/joint cumulants and exact Gaussian cumulant vanishing**:
  `ProbabilityTheory.setCumulantℂ`, `ProbabilityTheory.setCumulantℂ_def`,
  `ProbabilityTheory.setCumulantℂ_empty`, `ProbabilityTheory.setCumulantℂ_singleton`,
  `ProbabilityTheory.setCumulantℂ_pair`, `ProbabilityTheory.setCumulantℂ_congr`,
  `ProbabilityTheory.eq_sum_finpartition_prod_setCumulantℂ`,
  `ProbabilityTheory.setCumulantℂ_unique`,
  `ProbabilityTheory.jointCumulantℂ`, `ProbabilityTheory.jointCumulantℂ_def`,
  `ProbabilityTheory.jointCumulantℂ_ofReal`, `ProbabilityTheory.jointCumulantℂ_const_ofReal`,
  `ProbabilityTheory.jointCumulantℂ_eq_zero_of_const`,
  `ProbabilityTheory.setCumulantℂ_complexGaussianPairMoment_eq_zero`,
  `ProbabilityTheory.jointCumulantℂ_unitaryPowerSum_eq_zero_of_sum_ne_zero`,
  `ProbabilityTheory.jointCumulantℂ_unitaryPowerSum_eq_zero_of_sum_natAbs_le`.
* **Concrete `N = 2` witnesses**:
  `ProbabilityTheory.integral_unitaryWeylMeasure_two_powerSum_one_mul_conj`,
  `ProbabilityTheory.integral_unitaryWeylMeasure_two_powerSum_two_mul_conj`,
  `ProbabilityTheory.jointCumulantℂ_unitaryPowerSum_two_witness`.
-/

public section

open MeasureTheory Filter Finset
open scoped Nat

namespace ProbabilityTheory

/-! ### 1. Unitary Trace Power Sums -/

section UnitaryPowerSum

/-- The `k`-th unitary trace power sum `∑_{j : Fin N} exp (i * k * θ j)` on eigenangles
`θ : Fin N → ℝ`. -/
noncomputable def unitaryPowerSum (N : ℕ) (k : ℤ) (θ : Fin N → ℝ) : ℂ :=
  ∑ j : Fin N, Complex.exp (Complex.I * (k : ℂ) * (θ j : ℂ))

/-- Unfolding equation for `ProbabilityTheory.unitaryPowerSum`. -/
theorem unitaryPowerSum_def (N : ℕ) (k : ℤ) (θ : Fin N → ℝ) :
    unitaryPowerSum N k θ = ∑ j : Fin N, Complex.exp (Complex.I * (k : ℂ) * (θ j : ℂ)) := (rfl)

@[simp, grind =]
theorem unitaryPowerSum_zero (N : ℕ) (θ : Fin N → ℝ) : unitaryPowerSum N 0 θ = (N : ℂ) := by
  simp [unitaryPowerSum_def]

@[simp, grind =]
theorem unitaryPowerSum_neg (N : ℕ) (k : ℤ) (θ : Fin N → ℝ) :
    unitaryPowerSum N (-k) θ = starRingEnd ℂ (unitaryPowerSum N k θ) := by
  rw [unitaryPowerSum_def, unitaryPowerSum_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast, Int.cast_neg]; ring

/-- Uniform norm bound `‖unitaryPowerSum N k θ‖ ≤ N`. -/
theorem norm_unitaryPowerSum_le (N : ℕ) (k : ℤ) (θ : Fin N → ℝ) :
    ‖unitaryPowerSum N k θ‖ ≤ (N : ℝ) := by
  rw [unitaryPowerSum_def]
  calc ‖∑ j : Fin N, Complex.exp (Complex.I * (k : ℂ) * (θ j : ℂ))‖
      ≤ ∑ j : Fin N, ‖Complex.exp (Complex.I * (k : ℂ) * (θ j : ℂ))‖ := norm_sum_le _ _
    _ = ∑ _j : Fin N, (1 : ℝ) := Finset.sum_congr rfl fun j _ ↦ by
          rw [show Complex.I * (k : ℂ) * (θ j : ℂ) =
              Complex.I * (((k : ℝ) * θ j : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_exp_I_mul_ofReal]
    _ = (N : ℝ) := by simp

@[fun_prop]
theorem continuous_unitaryPowerSum (N : ℕ) (k : ℤ) : Continuous (unitaryPowerSum N k) := by
  rw [show unitaryPowerSum N k = fun θ ↦ ∑ j : Fin N, Complex.exp (Complex.I * (k : ℂ) * (θ j : ℂ))
    from funext (unitaryPowerSum_def N k)]
  fun_prop

/-- For `m : ℕ`, `unitaryPowerSum N m θ` equals the trace of the `m`-th power of the diagonal
unitary matrix `TauCeti.unitaryTorusDiag N θ`. -/
theorem unitaryPowerSum_eq_trace_pow (N : ℕ) (m : ℕ) (θ : Fin N → ℝ) :
    unitaryPowerSum N (m : ℤ) θ =
      ((TauCeti.unitaryTorusDiag N θ : Matrix (Fin N) (Fin N) ℂ) ^ m).trace := by
  rw [unitaryPowerSum_def, TauCeti.coe_unitaryTorusDiag, Matrix.diagonal_pow, Matrix.trace_diagonal]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Pi.pow_apply, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- Evaluation of the symmetric power-sum polynomial `MvPolynomial.psumPart (Fin N) ℂ μ` at the
eigenvalues `j ↦ exp (i * θ j)` equals the product of `unitaryPowerSum N a θ` over the parts `a`
of `μ`. -/
theorem eval_psumPart_exp (N : ℕ) {m : ℕ} (μ : m.Partition) (θ : Fin N → ℝ) :
    MvPolynomial.eval (fun j ↦ Complex.exp (Complex.I * (θ j : ℂ)))
        (MvPolynomial.psumPart (Fin N) ℂ μ) =
      (μ.parts.map fun a : ℕ ↦ unitaryPowerSum N (a : ℤ) θ).prod := by
  rw [MvPolynomial.psumPart, map_multiset_prod, Multiset.map_map]; congr 1
  refine Multiset.map_congr rfl fun a _ ↦ ?_
  simp only [Function.comp_apply, MvPolynomial.psum, map_sum, map_pow, MvPolynomial.eval_X,
    unitaryPowerSum_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

end UnitaryPowerSum

/-! ### 2. Torus Fourier Orthogonality and Schur Orthogonality under `unitaryWeylMeasure` -/

section SchurOrthogonality

private theorem integral_unitaryTorusMeasure_prod_exp {N : ℕ} (m : Fin N → ℤ) :
    ∫ θ : Fin N → ℝ, (∏ j : Fin N, Complex.exp (Complex.I * (m j : ℂ) * (θ j : ℂ)))
      ∂(TauCeti.unitaryTorusMeasure N) = if m = 0 then 1 else 0 := by
  rw [TauCeti.unitaryTorusMeasure_def, ← zeroTwoPiProbMeasure_def,
    MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ : Fin N ↦ ℝ)
      (fun j x ↦ Complex.exp (Complex.I * (m j : ℂ) * (x : ℂ)))]
  simp_rw [integral_exp_I_mul_zeroTwoPi]
  by_cases hm : m = 0
  · subst hm; simp
  · rw [ite_eq_right hm]
    obtain ⟨j, hj⟩ : ∃ j : Fin N, m j ≠ 0 := by
      by_contra h; push Not at h; exact hm (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

private theorem integrable_unitaryTorusMeasure_prod_exp {N : ℕ} (m : Fin N → ℤ) :
    Integrable (fun θ : Fin N → ℝ ↦
      ∏ j : Fin N, Complex.exp (Complex.I * (m j : ℂ) * (θ j : ℂ)))
      (TauCeti.unitaryTorusMeasure N) :=
  Integrable.of_bound
    (by fun_prop : Continuous fun θ : Fin N → ℝ ↦
      ∏ j : Fin N, Complex.exp (Complex.I * (m j : ℂ) * (θ j : ℂ))).aestronglyMeasurable
    1 (Eventually.of_forall fun θ ↦ by
      rw [norm_prod, Finset.prod_eq_one fun j _ ↦ by
        rw [show Complex.I * (m j : ℂ) * (θ j : ℂ) =
          Complex.I * (((m j : ℝ) * θ j : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp_I_mul_ofReal]])

private theorem strictAnti_comp_perm_eq_iff {N : ℕ} {f g : Fin N → ℤ}
    (hf : StrictAnti f) (hg : StrictAnti g) (σ τ : Equiv.Perm (Fin N)) :
    (∀ j : Fin N, f (σ j) = g (τ j)) ↔ f = g ∧ σ = τ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩ _; rfl⟩
  have hcomp (k : Fin N) : f ((σ * τ⁻¹) k) = g k := by
    simpa [Equiv.Perm.mul_apply] using h (τ⁻¹ k)
  have hmono : StrictMono (σ * τ⁻¹) := fun i j hij ↦ by
    have hgj : g j < g i := hg hij; rw [← hcomp i, ← hcomp j] at hgj; exact hf.lt_iff_gt.mp hgj
  have hge (π : Equiv.Perm (Fin N)) (hπ : StrictMono π) (i : Fin N) : (i : ℕ) ≤ π i := by
    cases N with
    | zero => exact Fin.elim0 i
    | succ n =>
      induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hlt : (π k.castSucc : ℕ) < π k.succ := hπ Fin.castSucc_lt_succ
        have hv : (k.castSucc : ℕ) = k := Fin.val_castSucc k
        simp only [Fin.val_succ]; omega
  have hmono_inv : StrictMono (σ * τ⁻¹).symm := fun i j hij ↦ by
    by_contra hle; push Not at hle; exact (not_le_of_gt hij) (by simpa using hmono.monotone hle)
  have h1 : σ * τ⁻¹ = 1 := Equiv.ext fun i ↦ by
    have h2 := hge (σ * τ⁻¹).symm hmono_inv ((σ * τ⁻¹) i)
    simp only [Equiv.symm_apply_apply] at h2
    exact le_antisymm h2 (hge _ hmono i)
  exact ⟨funext fun k ↦ by simpa [h1] using hcomp k, mul_inv_eq_one.mp h1⟩

private theorem eval_schurPoly_mul_glWeylDenom {N m : ℕ} (lam : m.Partition)
    (hlam : lam.parts.card ≤ N) (θ : Fin N → ℝ) :
    MvPolynomial.eval (fun j ↦ Complex.exp (Complex.I * (θ j : ℂ)))
        (TauCeti.schurPoly (Fin N) ℂ lam) *
      TauCeti.glWeylDenom N (fun j ↦ Circle.toUnits (Circle.exp (θ j))) =
      ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℂ) *
        ∏ j : Fin N, Complex.exp
          (Complex.I * (((YoungDiagram.ofPartition lam).betaNumber N (σ j) : ℕ) : ℂ) *
            (θ j : ℂ)) := by
  have hcol : (YoungDiagram.ofPartition lam).colLen 0 ≤ N := by
    rwa [YoungDiagram.colLen_zero_ofPartition]
  have hschur : TauCeti.schurPoly (Fin N) ℂ lam =
      TauCeti.diagramSchurPoly N ℂ (YoungDiagram.ofPartition lam) := by
    rw [TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly]
  have hden : TauCeti.glWeylDenom N (fun j ↦ Circle.toUnits (Circle.exp (θ j))) =
      MvPolynomial.eval (fun j ↦ Complex.exp (Complex.I * (θ j : ℂ)))
        (TauCeti.alternant (Fin N) ℂ (fun j ↦ N - 1 - (j : ℕ))) := by
    rw [TauCeti.glWeylDenom_eq_prod_sub, TauCeti.alternant_staircase_eq_prod_sub, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by
      simp [Circle.toUnits_apply, Units.val_mk0, Circle.coe_exp, mul_comm (Complex.I)]
  rw [hschur, hden, ← map_mul, TauCeti.diagramSchurPoly_mul_alternant N _ hcol,
    TauCeti.alternant_def, RingHom.map_det, ← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Units.smul_def, zsmul_eq_mul, RingHom.mapMatrix_apply, Matrix.transpose_apply,
    Matrix.map_apply, Matrix.of_apply, map_pow, MvPolynomial.eval_X]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [← Complex.exp_nat_mul]; congr 1; ring

private theorem conj_exp_I_mul_int (k : ℤ) (x : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      Complex.exp (Complex.I * ((-k : ℤ) : ℂ) * (x : ℂ)) := by
  rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast, Int.cast_neg]; ring

/-- **Schur orthogonality under `TauCeti.unitaryWeylMeasure N`**: for any partitions `lam₁` of `m₁`
and `lam₂` of `m₂` with at most `N` parts, the Schur polynomials `s_{lam₁}(e^{iθ})` and
`s_{lam₂}(e^{iθ})` are orthonormal with respect to `TauCeti.unitaryWeylMeasure N`. -/
theorem integral_unitaryWeylMeasure_eval_schurPoly_mul_conj (N : ℕ) {m₁ m₂ : ℕ}
    (lam₁ : m₁.Partition) (lam₂ : m₂.Partition)
    (h₁ : lam₁.parts.card ≤ N) (h₂ : lam₂.parts.card ≤ N) :
    ∫ θ, MvPolynomial.eval (fun j ↦ Complex.exp (Complex.I * (θ j : ℂ)))
          (TauCeti.schurPoly (Fin N) ℂ lam₁) *
        starRingEnd ℂ (MvPolynomial.eval (fun j ↦ Complex.exp (Complex.I * (θ j : ℂ)))
          (TauCeti.schurPoly (Fin N) ℂ lam₂)) ∂(TauCeti.unitaryWeylMeasure N) =
      if h : m₁ = m₂ then (if h ▸ lam₁ = lam₂ then 1 else 0) else 0 := by
  rw [TauCeti.integral_unitaryWeylMeasure_eq_torus, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast]
  set β₁ : Fin N → ℤ := fun j ↦ ((YoungDiagram.ofPartition lam₁).betaNumber N j : ℤ)
  set β₂ : Fin N → ℤ := fun j ↦ ((YoungDiagram.ofPartition lam₂).betaNumber N j : ℤ)
  have hpoint (θ : Fin N → ℝ) :
      TauCeti.unitaryWeylWeight N θ •
        (MvPolynomial.eval (fun j ↦ Complex.exp (Complex.I * (θ j : ℂ)))
            (TauCeti.schurPoly (Fin N) ℂ lam₁) *
          starRingEnd ℂ (MvPolynomial.eval (fun j ↦ Complex.exp (Complex.I * (θ j : ℂ)))
            (TauCeti.schurPoly (Fin N) ℂ lam₂))) =
        ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ)) *
            ∏ j : Fin N, Complex.exp (Complex.I * ((β₁ (σ j) - β₂ (τ j) : ℤ) : ℂ) * (θ j : ℂ)) := by
    rw [Complex.real_smul, TauCeti.ofReal_unitaryWeylWeight_eq_mul_conj,
      show ∀ a b c d : ℂ, (a * b) * (c * d) = (c * a) * (d * b) from fun _ _ _ _ ↦ by ring,
      ← map_mul, eval_schurPoly_mul_glWeylDenom lam₁ h₁ θ,
      eval_schurPoly_mul_glWeylDenom lam₂ h₂ θ, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hconjN (k : ℕ) (x : ℝ) : starRingEnd ℂ (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
        Complex.exp (Complex.I * ((-(k : ℤ) : ℤ) : ℂ) * (x : ℂ)) := by
      simpa using conj_exp_I_mul_int (k : ℤ) x
    simp only [map_mul, map_intCast, map_prod, hconjN]
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]; congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [← Complex.exp_add]; congr 1; push_cast [β₁, β₂]; ring
  simp_rw [hpoint]
  have hint (σ τ : Equiv.Perm (Fin N)) :
      Integrable (fun θ : Fin N → ℝ ↦ ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ)) *
        ∏ j : Fin N, Complex.exp (Complex.I * ((β₁ (σ j) - β₂ (τ j) : ℤ) : ℂ) * (θ j : ℂ)))
        (TauCeti.unitaryTorusMeasure N) := (integrable_unitaryTorusMeasure_prod_exp _).const_mul _
  rw [integral_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦ hint σ τ]
  have hstrict₁ : StrictAnti β₁ := fun _ _ hij ↦
    Int.ofNat_lt.mpr ((YoungDiagram.ofPartition lam₁).strictAnti_betaNumber N hij)
  have hstrict₂ : StrictAnti β₂ := fun _ _ hij ↦
    Int.ofNat_lt.mpr ((YoungDiagram.ofPartition lam₂).strictAnti_betaNumber N hij)
  have hβ_iff : β₁ = β₂ ↔ ∃ h : m₁ = m₂, h ▸ lam₁ = lam₂ := by
    refine ⟨fun hβ ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
    have hdiag : YoungDiagram.ofPartition lam₁ = YoungDiagram.ofPartition lam₂ :=
      YoungDiagram.eq_of_betaNumber_eq (by rwa [YoungDiagram.colLen_zero_ofPartition])
        (by rwa [YoungDiagram.colLen_zero_ofPartition]) fun i hi ↦
          Int.ofNat.inj (congrFun hβ ⟨i, hi⟩)
    have hm : m₁ = m₂ := by
      rw [← YoungDiagram.card_ofPartition lam₁, ← YoungDiagram.card_ofPartition lam₂, hdiag]
    subst hm; exact ⟨rfl, YoungDiagram.ofPartition_injective hdiag⟩
  have heval (σ : Equiv.Perm (Fin N)) :
      ∫ θ, (∑ τ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ)) *
            ∏ j : Fin N, Complex.exp (Complex.I * ((β₁ (σ j) - β₂ (τ j) : ℤ) : ℂ) * (θ j : ℂ)))
        ∂(TauCeti.unitaryTorusMeasure N) = if β₁ = β₂ then 1 else 0 := by
    rw [integral_finsetSum _ fun τ _ ↦ hint σ τ]
    have hterm (τ : Equiv.Perm (Fin N)) :
        ∫ θ, ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ)) *
            ∏ j : Fin N, Complex.exp (Complex.I * ((β₁ (σ j) - β₂ (τ j) : ℤ) : ℂ) * (θ j : ℂ))
          ∂(TauCeti.unitaryTorusMeasure N) = if β₁ = β₂ ∧ σ = τ then 1 else 0 := by
      rw [integral_const_mul, integral_unitaryTorusMeasure_prod_exp]
      have hiff : (fun j : Fin N ↦ β₁ (σ j) - β₂ (τ j)) = 0 ↔ β₁ = β₂ ∧ σ = τ := by
        rw [funext_iff]; simp only [Pi.zero_apply, sub_eq_zero]
        exact strictAnti_comp_perm_eq_iff hstrict₁ hstrict₂ σ τ
      by_cases hcond : β₁ = β₂ ∧ σ = τ
      · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond, mul_one, hcond.2]
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs]
      · rw [ite_eq_right (mt hiff.mp hcond), ite_eq_right hcond, mul_zero]
    simp_rw [hterm]; by_cases hβ : β₁ = β₂ <;> simp [hβ]
  simp_rw [heval]
  by_cases hβ : β₁ = β₂
  · obtain ⟨rfl, rfl⟩ := hβ_iff.mp hβ
    simp [hβ, Fintype.card_perm,
      inv_mul_cancel₀ ((Nat.cast_ne_zero (R := ℂ)).mpr (Nat.factorial_ne_zero N))]
  · have hnot : ¬ ∃ h : m₁ = m₂, h ▸ lam₁ = lam₂ := fun hex ↦ hβ (hβ_iff.mpr hex)
    by_cases hm : m₁ = m₂
    · subst hm; have hne : lam₁ ≠ lam₂ := fun h ↦ hnot ⟨rfl, h⟩; simp [hβ, hne]
    · simp [hβ, hm]

end SchurOrthogonality

/-! ### 3. Diaconis–Shahshahani Moment Formula -/

section DiaconisShahshahani

private theorem integral_unitaryWeylMeasure_prod_unitaryPowerSum_eq_zero_of_sum_ne_zero_finset
    {ι : Type*} (N : ℕ) (I : Finset ι) (k : ι → ℤ) (hk : ∑ i ∈ I, k i ≠ 0) :
    ∫ θ, ∏ i ∈ I, unitaryPowerSum N (k i) θ ∂(TauCeti.unitaryWeylMeasure N) = 0 := by
  rw [TauCeti.integral_unitaryWeylMeasure_eq_torus, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast]
  suffices h0 : ∫ θ, TauCeti.unitaryWeylWeight N θ • ∏ i ∈ I, unitaryPowerSum N (k i) θ
      ∂(TauCeti.unitaryTorusMeasure N) = 0 by rw [h0, mul_zero]
  have hW_exp (θ : Fin N → ℝ) : (TauCeti.unitaryWeylWeight N θ : ℂ) =
      ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
        ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ)) *
          ∏ j : Fin N, Complex.exp (Complex.I *
            ((TauCeti.glRho N (σ j) - TauCeti.glRho N (τ j) : ℤ) : ℂ) * (θ j : ℂ)) := by
    rw [TauCeti.ofReal_unitaryWeylWeight_eq_mul_conj, TauCeti.glWeylDenom_def,
      Matrix.det_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hpow (e : ℤ) (x : ℝ) : (((Circle.toUnits (Circle.exp x)) ^ e : ℂˣ) : ℂ) =
        Complex.exp (Complex.I * (e : ℂ) * (x : ℂ)) := by
      rw [Units.val_zpow_eq_zpow_val, Circle.toUnits_apply, Units.val_mk0, Circle.coe_exp,
        ← Complex.exp_int_mul]; congr 1; ring
    simp only [Units.smul_def, zsmul_eq_mul, map_mul, map_intCast, map_prod,
      TauCeti.glAlternantMatrix_apply, hpow, conj_exp_I_mul_int]
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]; congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by rw [← Complex.exp_add]; congr 1; push_cast; ring
  classical
  have hP_exp (θ : Fin N → ℝ) : ∏ i ∈ I, unitaryPowerSum N (k i) θ =
      ∑ f ∈ Fintype.piFinset (fun _ : I ↦ (Finset.univ : Finset (Fin N))),
        ∏ j : Fin N, Complex.exp
          (Complex.I * ((∑ i : I with f i = j, k i.1 : ℤ) : ℂ) * (θ j : ℂ)) := by
    rw [← Finset.prod_coe_sort I (fun i ↦ unitaryPowerSum N (k i) θ)]
    simp_rw [unitaryPowerSum_def]; rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := f) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Complex.exp_sum]; congr 1
    rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]]
    push_cast; rw [← Finset.sum_mul, ← Finset.mul_sum]
  have htot (θ : Fin N → ℝ) :
      TauCeti.unitaryWeylWeight N θ • ∏ i ∈ I, unitaryPowerSum N (k i) θ =
        ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
          ∑ f ∈ Fintype.piFinset (fun _ : I ↦ (Finset.univ : Finset (Fin N))),
            ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ)) *
              ∏ j : Fin N, Complex.exp (Complex.I *
                ((TauCeti.glRho N (σ j) - TauCeti.glRho N (τ j) +
                  ∑ i : I with f i = j, k i.1 : ℤ) : ℂ) * (θ j : ℂ)) := by
    rw [Complex.real_smul, hW_exp, hP_exp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]; congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [htot]
  have hint (σ τ : Equiv.Perm (Fin N)) (f : I → Fin N) :
      Integrable (fun θ : Fin N → ℝ ↦ ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ)) *
        ∏ j : Fin N, Complex.exp (Complex.I * ((TauCeti.glRho N (σ j) - TauCeti.glRho N (τ j) +
          ∑ i : I with f i = j, k i.1 : ℤ) : ℂ) * (θ j : ℂ)))
        (TauCeti.unitaryTorusMeasure N) := (integrable_unitaryTorusMeasure_prod_exp _).const_mul _
  rw [integral_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦
    integrable_finsetSum _ fun f _ ↦ hint σ τ f]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [integral_finsetSum _ fun τ _ ↦ integrable_finsetSum _ fun f _ ↦ hint σ τ f]
  refine Finset.sum_eq_zero fun τ _ ↦ ?_
  rw [integral_finsetSum _ fun f _ ↦ hint σ τ f]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  rw [integral_const_mul, integral_unitaryTorusMeasure_prod_exp]
  have hne0 : (fun j : Fin N ↦ TauCeti.glRho N (σ j) - TauCeti.glRho N (τ j) +
      ∑ i : I with f i = j, k i.1) ≠ 0 := fun h0 ↦ hk <| by
    have hsum0 : ∑ j : Fin N, (TauCeti.glRho N (σ j) - TauCeti.glRho N (τ j) +
        ∑ i : I with f i = j, k i.1) = 0 := Finset.sum_eq_zero fun j _ ↦ congrFun h0 j
    have hrho : ∑ j : Fin N, (TauCeti.glRho N (σ j) - TauCeti.glRho N (τ j)) = 0 := by
      rw [Finset.sum_sub_distrib, Equiv.sum_comp σ (TauCeti.glRho N),
        Equiv.sum_comp τ (TauCeti.glRho N), sub_self]
    have hfib : ∑ j : Fin N, ∑ i : I with f i = j, k i.1 = ∑ i ∈ I, k i := by
      rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := f) (fun _ _ ↦ Finset.mem_univ _), Finset.sum_coe_sort I k]
    rw [Finset.sum_add_distrib, hrho, zero_add, hfib] at hsum0; exact hsum0
  rw [ite_eq_right hne0, mul_zero]

/-- **Rotation-invariance vanishing**: if `∑ i : Fin r, k i ≠ 0`, then the integral of
`∏ i : Fin r, unitaryPowerSum N (k i) θ` against `TauCeti.unitaryWeylMeasure N` is `0`. -/
theorem integral_unitaryWeylMeasure_prod_unitaryPowerSum_eq_zero_of_sum_ne_zero
    (N r : ℕ) (k : Fin r → ℤ) (hk : ∑ i : Fin r, k i ≠ 0) :
    ∫ θ, ∏ i : Fin r, unitaryPowerSum N (k i) θ ∂(TauCeti.unitaryWeylMeasure N) = 0 :=
  integral_unitaryWeylMeasure_prod_unitaryPowerSum_eq_zero_of_sum_ne_zero_finset N Finset.univ k hk

private theorem continuous_and_bounded_eval_exp (N : ℕ) (p : MvPolynomial (Fin N) ℂ) :
    Continuous (fun θ : Fin N → ℝ ↦
        MvPolynomial.eval (fun j ↦ Complex.exp (Complex.I * (θ j : ℂ))) p) ∧
      ∃ M : ℝ, ∀ θ : Fin N → ℝ,
        ‖MvPolynomial.eval (fun j ↦ Complex.exp (Complex.I * (θ j : ℂ))) p‖ ≤ M := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨by simp only [MvPolynomial.eval_C]; exact continuous_const, ‖a‖, fun _ ↦ by simp⟩
  | add p q hp hq =>
    obtain ⟨hcp, Mp, hMp⟩ := hp; obtain ⟨hcq, Mq, hMq⟩ := hq
    exact ⟨by simp only [map_add]; exact hcp.add hcq, Mp + Mq, fun θ ↦ by
      simp only [map_add]; exact (norm_add_le _ _).trans (add_le_add (hMp θ) (hMq θ))⟩
  | mul_X p i hp =>
    obtain ⟨hcp, Mp, hMp⟩ := hp
    refine ⟨by simp only [map_mul, MvPolynomial.eval_X]; exact hcp.mul (by fun_prop),
      Mp, fun θ ↦ ?_⟩
    simp only [map_mul, MvPolynomial.eval_X, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    exact hMp θ

/-- **Diaconis–Shahshahani Theorem 2 (partition form)**: for `m ≤ N` and partitions `μ ν` of `m`,
the inner product of `p_μ(e^{iθ})` and `p_ν(e^{iθ})` under `TauCeti.unitaryWeylMeasure N` equals
`TauCeti.zPart μ` if `μ = ν` and `0` otherwise. -/
theorem diaconisShahshahani_partition (N : ℕ) {m : ℕ} (hm : m ≤ N) (μ ν : m.Partition) :
    ∫ θ, (μ.parts.map fun a : ℕ ↦ unitaryPowerSum N (a : ℤ) θ).prod *
        starRingEnd ℂ ((ν.parts.map fun b : ℕ ↦ unitaryPowerSum N (b : ℤ) θ).prod)
      ∂(TauCeti.unitaryWeylMeasure N) =
      if μ = ν then (TauCeti.zPart μ : ℂ) else 0 := by
  let s (l : m.Partition) (θ : Fin N → ℝ) : ℂ :=
    MvPolynomial.eval (fun j ↦ Complex.exp (Complex.I * (θ j : ℂ))) (TauCeti.schurPoly (Fin N) ℂ l)
  have heval_p (ρ : m.Partition) (θ : Fin N → ℝ) :
      (ρ.parts.map fun a : ℕ ↦ unitaryPowerSum N (a : ℤ) θ).prod =
        ∑ l : m.Partition, (TauCeti.spechtCharValue l ρ : ℂ) * s l θ := by
    rw [← eval_psumPart_exp N ρ θ,
      TauCeti.psumPart_eq_sum_spechtCharValue_smul_schurPoly (σ := Fin N) ℂ ρ, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [map_zsmul, zsmul_eq_mul]
  have hpoint (θ : Fin N → ℝ) :
      (μ.parts.map fun a : ℕ ↦ unitaryPowerSum N (a : ℤ) θ).prod *
        starRingEnd ℂ ((ν.parts.map fun b : ℕ ↦ unitaryPowerSum N (b : ℤ) θ).prod) =
        ∑ l₁ : m.Partition, ∑ l₂ : m.Partition,
          ((TauCeti.spechtCharValue l₁ μ : ℂ) * (TauCeti.spechtCharValue l₂ ν : ℂ)) *
            (s l₁ θ * starRingEnd ℂ (s l₂ θ)) := by
    rw [heval_p μ θ, heval_p ν θ, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l₂ _ ↦ by rw [map_mul, map_intCast]; ring
  simp_rw [hpoint]
  have hint_schur (l₁ l₂ : m.Partition) :
      Integrable (fun θ : Fin N → ℝ ↦
        ((TauCeti.spechtCharValue l₁ μ : ℂ) * (TauCeti.spechtCharValue l₂ ν : ℂ)) *
          (s l₁ θ * starRingEnd ℂ (s l₂ θ))) (TauCeti.unitaryWeylMeasure N) := by
    obtain ⟨hc₁, M₁, hM₁⟩ := continuous_and_bounded_eval_exp N (TauCeti.schurPoly (Fin N) ℂ l₁)
    obtain ⟨hc₂, M₂, hM₂⟩ := continuous_and_bounded_eval_exp N (TauCeti.schurPoly (Fin N) ℂ l₂)
    exact (Integrable.of_bound (f := fun θ ↦ s l₁ θ * starRingEnd ℂ (s l₂ θ))
      (hc₁.mul (Complex.continuous_conj.comp hc₂)).aestronglyMeasurable
      (max M₁ 0 * max M₂ 0) (Eventually.of_forall fun θ ↦ by
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul ((hM₁ θ).trans (le_max_left _ _)) ((hM₂ θ).trans (le_max_left _ _))
          (norm_nonneg _) (le_max_right _ _))).const_mul _
  rw [integral_finsetSum _ fun l₁ _ ↦ integrable_finsetSum _ fun l₂ _ ↦ hint_schur l₁ l₂]
  have hinner (l₁ : m.Partition) :
      ∫ θ, (∑ l₂ : m.Partition,
          ((TauCeti.spechtCharValue l₁ μ : ℂ) * (TauCeti.spechtCharValue l₂ ν : ℂ)) *
            (s l₁ θ * starRingEnd ℂ (s l₂ θ))) ∂(TauCeti.unitaryWeylMeasure N) =
        (TauCeti.spechtCharValue l₁ μ : ℂ) * (TauCeti.spechtCharValue l₁ ν : ℂ) := by
    rw [integral_finsetSum _ fun l₂ _ ↦ hint_schur l₁ l₂]
    have hterm (l₂ : m.Partition) :
        ∫ θ, ((TauCeti.spechtCharValue l₁ μ : ℂ) * (TauCeti.spechtCharValue l₂ ν : ℂ)) *
            (s l₁ θ * starRingEnd ℂ (s l₂ θ)) ∂(TauCeti.unitaryWeylMeasure N) =
          if l₁ = l₂ then (TauCeti.spechtCharValue l₁ μ : ℂ) * (TauCeti.spechtCharValue l₂ ν : ℂ)
          else 0 := by
      rw [integral_const_mul,
        integral_unitaryWeylMeasure_eval_schurPoly_mul_conj N l₁ l₂
          (l₁.card_parts_le.trans hm) (l₂.card_parts_le.trans hm)]
      simp only [↓reduceDIte]; split_ifs <;> simp
    simp_rw [hterm]; simp
  simp_rw [hinner]
  have hcol := congrArg (Int.cast : ℤ → ℂ)
    (TauCeti.symmetricCharacterTable_column_orthogonality μ ν)
  simpa only [TauCeti.symmetricCharacterTable_apply, Int.cast_sum, Int.cast_mul,
    apply_ite (Int.cast : ℤ → ℂ), Int.cast_natCast, Int.cast_zero] using hcol

/-- The complex Gaussian pair moment associated to a finite index set `I` and integer frequencies
`k : ι → ℤ` (with `k i ≠ 0` on `I`):
`∏_{m ∈ |k|(I)} (if #{i ∈ I | k i = m} = #{i ∈ I | k i = -m} then m^{c_m} · c_m! else 0)`. -/
noncomputable def complexGaussianPairMoment {ι : Type*} (I : Finset ι) (k : ι → ℤ) : ℂ :=
  ∏ m ∈ I.image (fun i ↦ (k i).natAbs),
    if (I.filter fun i ↦ k i = (m : ℤ)).card = (I.filter fun i ↦ k i = -(m : ℤ)).card then
      ((m : ℂ) ^ (I.filter fun i ↦ k i = (m : ℤ)).card *
        (((I.filter fun i ↦ k i = (m : ℤ)).card).factorial : ℂ))
    else 0

/-- Unfolding equation for `ProbabilityTheory.complexGaussianPairMoment`. -/
theorem complexGaussianPairMoment_def {ι : Type*} (I : Finset ι) (k : ι → ℤ) :
    complexGaussianPairMoment I k =
      ∏ m ∈ I.image (fun i ↦ (k i).natAbs),
        if (I.filter fun i ↦ k i = (m : ℤ)).card = (I.filter fun i ↦ k i = -(m : ℤ)).card then
          ((m : ℂ) ^ (I.filter fun i ↦ k i = (m : ℤ)).card *
            (((I.filter fun i ↦ k i = (m : ℤ)).card).factorial : ℂ))
        else 0 := (rfl)

private theorem sum_eq_zero_of_pos_eq_neg {ι : Type*} (I : Finset ι) (k : ι → ℤ)
    (hk0 : ∀ i ∈ I, k i ≠ 0)
    (hbal : ∀ m ∈ I.image (fun i ↦ (k i).natAbs),
      (I.filter fun i ↦ k i = (m : ℤ)).card = (I.filter fun i ↦ k i = -(m : ℤ)).card) :
    ∑ i ∈ I, k i = 0 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := I.image (fun i ↦ (k i).natAbs))
    (g := fun i ↦ (k i).natAbs) (fun i hi ↦ Finset.mem_image_of_mem _ hi)]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm0 : m ≠ 0 := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm; exact Int.natAbs_ne_zero.mpr (hk0 i hi)
  have hsplit : (I.filter fun i ↦ (k i).natAbs = m) =
      (I.filter fun i ↦ k i = (m : ℤ)) ∪ (I.filter fun i ↦ k i = -(m : ℤ)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨hi, habs⟩ ↦ (Int.natAbs_eq_iff.mp habs).elim
        (fun h ↦ Or.inl ⟨hi, h⟩) (fun h ↦ Or.inr ⟨hi, h⟩),
      fun h ↦ h.elim (fun ⟨hi, hk⟩ ↦ ⟨hi, by simp [hk]⟩) (fun ⟨hi, hk⟩ ↦ ⟨hi, by simp [hk]⟩)⟩
  have hdisj : Disjoint (I.filter fun i ↦ k i = (m : ℤ)) (I.filter fun i ↦ k i = -(m : ℤ)) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  rw [hsplit, Finset.sum_union hdisj,
    Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2,
    Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2,
    Finset.sum_const, Finset.sum_const, hbal m hm, nsmul_eq_mul, nsmul_eq_mul]; ring

/-- **Diaconis–Shahshahani Theorem 2 (signed-tuple form)**: for any finite index set `I`, integer
frequencies `k : ι → ℤ` with `k i ≠ 0` on `I` and `∑ i ∈ I, (k i).natAbs ≤ 2 * N`, the expectation
of `∏ i ∈ I, unitaryPowerSum N (k i) θ` under `TauCeti.unitaryWeylMeasure N` equals
`complexGaussianPairMoment I k`. -/
theorem integral_unitaryWeylMeasure_prod_unitaryPowerSum_eq_gaussian {ι : Type*}
    (N : ℕ) (I : Finset ι) (k : ι → ℤ) (hk0 : ∀ i ∈ I, k i ≠ 0)
    (hdeg : ∑ i ∈ I, (k i).natAbs ≤ 2 * N) :
    ∫ θ, ∏ i ∈ I, unitaryPowerSum N (k i) θ ∂(TauCeti.unitaryWeylMeasure N) =
      complexGaussianPairMoment I k := by
  classical
  by_cases hsum : ∑ i ∈ I, k i = 0
  · set Ipos : Finset ι := I.filter fun i ↦ 0 < k i
    set Ineg : Finset ι := I.filter fun i ↦ k i < 0
    have hdisj : Disjoint Ipos Ineg := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion : I = Ipos ∪ Ineg := by
      ext i; simp only [Ipos, Ineg, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hi ↦ (lt_or_gt_of_ne (hk0 i hi)).elim (fun h ↦ Or.inr ⟨hi, h⟩)
          (fun h ↦ Or.inl ⟨hi, h⟩), fun h ↦ h.elim And.left And.left⟩
    have hpos_sum_eq_neg : ∑ i ∈ Ipos, (k i).natAbs = ∑ i ∈ Ineg, (k i).natAbs := by
      have hposZ : ((∑ i ∈ Ipos, (k i).natAbs : ℕ) : ℤ) = ∑ i ∈ Ipos, k i := by
        rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun i hi ↦
          Int.natAbs_of_nonneg (Finset.mem_filter.mp hi).2.le
      have hnegZ : ((∑ i ∈ Ineg, (k i).natAbs : ℕ) : ℤ) = -∑ i ∈ Ineg, k i := by
        rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; omega
      have h0 : ∑ i ∈ Ipos, k i + ∑ i ∈ Ineg, k i = 0 := by
        rw [← Finset.sum_union hdisj, ← hunion]; exact hsum
      exact Nat.cast_injective (show ((∑ i ∈ Ipos, (k i).natAbs : ℕ) : ℤ) =
        ((∑ i ∈ Ineg, (k i).natAbs : ℕ) : ℤ) by linarith)
    set m : ℕ := ∑ i ∈ Ipos, (k i).natAbs
    have hm_le : m ≤ N := by
      have : ∑ i ∈ I, (k i).natAbs = m + m := by
        rw [hunion, Finset.sum_union hdisj, ← hpos_sum_eq_neg]
      omega
    let μ : m.Partition :=
      { parts := Ipos.val.map fun i ↦ (k i).natAbs
        parts_pos := by intro a ha; obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp ha
                        have := (Finset.mem_filter.mp hi).2; omega
        parts_sum := rfl }
    let ν : m.Partition :=
      { parts := Ineg.val.map fun i ↦ (k i).natAbs
        parts_pos := by intro a ha; obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp ha
                        have := (Finset.mem_filter.mp hi).2; omega
        parts_sum := hpos_sum_eq_neg.symm }
    have hprod_eq (θ : Fin N → ℝ) :
        ∏ i ∈ I, unitaryPowerSum N (k i) θ =
          (μ.parts.map fun a : ℕ ↦ unitaryPowerSum N (a : ℤ) θ).prod *
            starRingEnd ℂ ((ν.parts.map fun b : ℕ ↦ unitaryPowerSum N (b : ℤ) θ).prod) := by
      rw [hunion, Finset.prod_union hdisj]; congr 1
      · change ∏ i ∈ Ipos, unitaryPowerSum N (k i) θ =
          ((Ipos.val.map fun i ↦ (k i).natAbs).map fun a : ℕ ↦ unitaryPowerSum N (a : ℤ) θ).prod
        rw [Multiset.map_map, ← Finset.prod_eq_multiset_prod]
        exact Finset.prod_congr rfl fun i hi ↦ by
          simp only [Function.comp_apply, Int.natAbs_of_nonneg (Finset.mem_filter.mp hi).2.le]
      · change ∏ i ∈ Ineg, unitaryPowerSum N (k i) θ = starRingEnd ℂ
          (((Ineg.val.map fun i ↦ (k i).natAbs).map fun b : ℕ ↦ unitaryPowerSum N (b : ℤ) θ).prod)
        rw [Multiset.map_map, ← Finset.prod_eq_multiset_prod, map_prod]
        exact Finset.prod_congr rfl fun i hi ↦ by
          have := (Finset.mem_filter.mp hi).2
          simp only [Function.comp_apply, ← unitaryPowerSum_neg]; congr 1; omega
    simp_rw [hprod_eq]
    rw [diaconisShahshahani_partition N hm_le μ ν, complexGaussianPairMoment_def]
    have hcnt_pos (a : ℕ) (ha : 0 < a) :
        μ.parts.count a = (I.filter fun i ↦ k i = (a : ℤ)).card := by
      change (Ipos.val.map fun i ↦ (k i).natAbs).count a = _
      rw [Multiset.count_map]; change (Ipos.filter fun i ↦ a = (k i).natAbs).card = _
      congr 1; ext i; simp only [Ipos, Finset.mem_filter]
      exact ⟨fun ⟨⟨hi, hpos⟩, heq⟩ ↦ ⟨hi, by omega⟩, fun ⟨hi, heq⟩ ↦ ⟨⟨hi, by omega⟩, by omega⟩⟩
    have hcnt_neg (a : ℕ) (ha : 0 < a) :
        ν.parts.count a = (I.filter fun i ↦ k i = -(a : ℤ)).card := by
      change (Ineg.val.map fun i ↦ (k i).natAbs).count a = _
      rw [Multiset.count_map]; change (Ineg.filter fun i ↦ a = (k i).natAbs).card = _
      congr 1; ext i; simp only [Ineg, Finset.mem_filter]
      exact ⟨fun ⟨⟨hi, hneg⟩, heq⟩ ↦ ⟨hi, by omega⟩, fun ⟨hi, heq⟩ ↦ ⟨⟨hi, by omega⟩, by omega⟩⟩
    have hμν_iff : μ = ν ↔ ∀ a ∈ I.image (fun i ↦ (k i).natAbs),
        (I.filter fun i ↦ k i = (a : ℤ)).card = (I.filter fun i ↦ k i = -(a : ℤ)).card := by
      refine ⟨fun h a ha ↦ ?_, fun hall ↦ Nat.Partition.ext (Multiset.ext.mpr fun a ↦ ?_)⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        have ha0 : 0 < (k i).natAbs := Int.natAbs_pos.mpr (hk0 i hi)
        rw [← hcnt_pos _ ha0, ← hcnt_neg _ ha0, h]
      · by_cases ha0 : a = 0
        · subst ha0
          rw [Multiset.count_eq_zero_of_notMem (fun h ↦ (μ.parts_pos h).ne' rfl),
            Multiset.count_eq_zero_of_notMem (fun h ↦ (ν.parts_pos h).ne' rfl)]
        · rw [hcnt_pos a (Nat.pos_of_ne_zero ha0), hcnt_neg a (Nat.pos_of_ne_zero ha0)]
          by_cases ha : a ∈ I.image (fun i ↦ (k i).natAbs)
          · exact hall a ha
          · have h1 : (I.filter fun i ↦ k i = (a : ℤ)) = ∅ :=
              Finset.filter_eq_empty_iff.mpr fun i hi heq ↦
                ha (Finset.mem_image.mpr ⟨i, hi, by simp [heq]⟩)
            have h2 : (I.filter fun i ↦ k i = -(a : ℤ)) = ∅ :=
              Finset.filter_eq_empty_iff.mpr fun i hi heq ↦
                ha (Finset.mem_image.mpr ⟨i, hi, by simp [heq]⟩)
            rw [h1, h2]
    by_cases hμν : μ = ν
    · rw [ite_eq_left hμν]
      have hsub : μ.parts.toFinset ⊆ I.image (fun i ↦ (k i).natAbs) := fun a ha ↦ by
        obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp
          (Multiset.mem_toFinset.mp ha : a ∈ Ipos.val.map fun i ↦ (k i).natAbs)
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hi).1
      rw [TauCeti.zPart_eq_prod_of_subset μ hsub, Nat.cast_prod]
      refine Finset.prod_congr rfl fun a ha ↦ ?_
      have hapos : 0 < a := by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha; exact Int.natAbs_pos.mpr (hk0 i hi)
      rw [ite_eq_left (hμν_iff.mp hμν a ha), hcnt_pos a hapos]; push_cast; rfl
    · rw [ite_eq_right hμν]
      have hnot : ¬ ∀ a ∈ I.image (fun i ↦ (k i).natAbs),
          (I.filter fun i ↦ k i = (a : ℤ)).card = (I.filter fun i ↦ k i = -(a : ℤ)).card :=
        fun h ↦ hμν (hμν_iff.mpr h)
      push Not at hnot; obtain ⟨a, ha, hne⟩ := hnot
      exact (Finset.prod_eq_zero ha (ite_eq_right hne)).symm
  · rw [integral_unitaryWeylMeasure_prod_unitaryPowerSum_eq_zero_of_sum_ne_zero_finset N I k hsum,
      complexGaussianPairMoment_def]
    have hnot : ¬ ∀ a ∈ I.image (fun i ↦ (k i).natAbs),
        (I.filter fun i ↦ k i = (a : ℤ)).card = (I.filter fun i ↦ k i = -(a : ℤ)).card :=
      fun h ↦ hsum (sum_eq_zero_of_pos_eq_neg I k hk0 h)
    push Not at hnot; obtain ⟨a, ha, hne⟩ := hnot
    exact (Finset.prod_eq_zero ha (ite_eq_right hne)).symm

end DiaconisShahshahani

/-! ### 4. Complex Set/Joint Cumulants and Exact Gaussian Vanishing on `U(N)` -/

section ComplexCumulants

variable {α : Type*} [DecidableEq α]

/-- The complex combinatorial set cumulant of `ψ : Finset α → ℂ` on `S : Finset α`:
`∑ P : Finpartition S, (-1) ^ (P.parts.card - 1) * (P.parts.card - 1)! * ∏ I ∈ P.parts, ψ I`. -/
noncomputable def setCumulantℂ (S : Finset α) (ψ : Finset α → ℂ) : ℂ :=
  ∑ P : Finpartition S,
    (-1 : ℂ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℂ) * ∏ I ∈ P.parts, ψ I

/-- Unfolding equation for `ProbabilityTheory.setCumulantℂ`. -/
theorem setCumulantℂ_def (S : Finset α) (ψ : Finset α → ℂ) :
    setCumulantℂ S ψ = ∑ P : Finpartition S,
      (-1 : ℂ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℂ) * ∏ I ∈ P.parts, ψ I :=
  (rfl)

private theorem setCumulantℂ_ofReal (S : Finset α) (ψ : Finset α → ℝ) :
    setCumulantℂ S (fun I ↦ (ψ I : ℂ)) = (setCumulant S ψ : ℂ) := by
  rw [setCumulantℂ_def, setCumulant_eq_sum_finpartition, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun P _ ↦ by
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_prod]

private theorem finpartition_empty_eq (P : Finpartition (∅ : Finset α)) :
    P = Finpartition.empty (Finset α) := by
  ext I; simp [Finpartition.parts_eq_empty_iff.mpr rfl]

private theorem eq_indiscrete_of_mem {S : Finset α} (hS : S ≠ ⊥) {P : Finpartition S}
    (h : S ∈ P.parts) : P = Finpartition.indiscrete hS := by
  ext J; simp only [Finpartition.indiscrete_parts, Finset.mem_singleton]
  exact ⟨fun hJ ↦ by_contra fun hne ↦ (P.nonempty_of_mem_parts hJ).ne_empty
    (disjoint_self.mp ((P.disjoint hJ h hne).mono_right (P.le hJ))), fun hJ ↦ hJ ▸ h⟩

private theorem finpartition_heq {S T : Finset α} {P : Finpartition S} {Q : Finpartition T}
    (hST : S = T) (hp : P.parts = Q.parts) : HEq P Q := by
  subst hST; exact heq_of_eq (Finpartition.ext hp)

private theorem mvPoly_eq_of_eval_real {σ : Type*} {p q : MvPolynomial σ ℂ}
    (h : ∀ x : σ → ℝ, MvPolynomial.eval (fun i ↦ (x i : ℂ)) p =
      MvPolynomial.eval (fun i ↦ (x i : ℂ)) q) : p = q :=
  MvPolynomial.funext_set (s := fun _ ↦ Set.range Complex.ofReal)
    (fun _ ↦ Set.infinite_range_of_injective Complex.ofReal_injective) fun y hy ↦ by
      choose x hx using fun i ↦ hy i (Set.mem_univ i)
      rw [show y = fun i ↦ (x i : ℂ) from funext fun i ↦ (hx i).symm]; exact h x

private noncomputable def setCumulantPoly (S : Finset α) : MvPolynomial (Finset α) ℂ :=
  ∑ P : Finpartition S,
    MvPolynomial.C ((-1 : ℂ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℂ)) *
      ∏ I ∈ P.parts, MvPolynomial.X I

private theorem eval_setCumulantPoly (S : Finset α) (ψ : Finset α → ℂ) :
    MvPolynomial.eval ψ (setCumulantPoly S) = setCumulantℂ S ψ := by
  simp [setCumulantPoly, setCumulantℂ_def]

@[simp, grind =]
theorem setCumulantℂ_empty (ψ : Finset α → ℂ) : setCumulantℂ (∅ : Finset α) ψ = 1 := by
  have heq : setCumulantPoly (∅ : Finset α) = 1 := mvPoly_eq_of_eval_real fun x ↦ by
    rw [eval_setCumulantPoly, setCumulantℂ_ofReal, setCumulant_empty, map_one, Complex.ofReal_one]
  simpa [eval_setCumulantPoly] using congrArg (MvPolynomial.eval ψ) heq

@[simp, grind =]
theorem setCumulantℂ_singleton (a : α) (ψ : Finset α → ℂ) :
    setCumulantℂ ({a} : Finset α) ψ = ψ {a} := by
  have heq : setCumulantPoly ({a} : Finset α) = MvPolynomial.X {a} :=
    mvPoly_eq_of_eval_real fun x ↦ by
      rw [eval_setCumulantPoly, setCumulantℂ_ofReal, setCumulant_singleton, MvPolynomial.eval_X]
  simpa [eval_setCumulantPoly] using congrArg (MvPolynomial.eval ψ) heq

/-- The complex set cumulant of a two-element set `{a, b}` (`a ≠ b`) is
`ψ {a, b} - ψ {a} * ψ {b}`. -/
theorem setCumulantℂ_pair {a b : α} (hab : a ≠ b) (ψ : Finset α → ℂ) :
    setCumulantℂ ({a, b} : Finset α) ψ = ψ {a, b} - ψ {a} * ψ {b} := by
  have heq : setCumulantPoly ({a, b} : Finset α) =
      MvPolynomial.X {a, b} - MvPolynomial.X {a} * MvPolynomial.X {b} :=
    mvPoly_eq_of_eval_real fun x ↦ by
      rw [eval_setCumulantPoly, setCumulantℂ_ofReal, setCumulant_pair hab]; simp
  simpa [eval_setCumulantPoly] using congrArg (MvPolynomial.eval ψ) heq

/-- Congruence for `setCumulantℂ`: only values of `ψ` on nonempty subsets of `S` matter. -/
theorem setCumulantℂ_congr {S : Finset α} {ψ₁ ψ₂ : Finset α → ℂ}
    (h : ∀ I ⊆ S, I.Nonempty → ψ₁ I = ψ₂ I) : setCumulantℂ S ψ₁ = setCumulantℂ S ψ₂ :=
  Finset.sum_congr rfl fun P _ ↦ congrArg _ (Finset.prod_congr rfl fun I hI ↦
    h I (P.le hI) (P.nonempty_of_mem_parts hI))

/-- **Complex Möbius inversion on `Finpartition`**: for nonempty `S` and `ψ : Finset α → ℂ`,
`ψ S = ∑ P : Finpartition S, ∏ I ∈ P.parts, setCumulantℂ I ψ`. -/
theorem eq_sum_finpartition_prod_setCumulantℂ {S : Finset α} (hS : S.Nonempty)
    (ψ : Finset α → ℂ) : ψ S = ∑ P : Finpartition S, ∏ I ∈ P.parts, setCumulantℂ I ψ := by
  have hpeq : MvPolynomial.X S = ∑ P : Finpartition S, ∏ I ∈ P.parts, setCumulantPoly I :=
    mvPoly_eq_of_eval_real fun x ↦ by
      simp only [MvPolynomial.eval_X, map_sum, map_prod, eval_setCumulantPoly, setCumulantℂ_ofReal]
      simp_rw [← Complex.ofReal_prod]; rw [← Complex.ofReal_sum]
      exact congrArg Complex.ofReal (eq_sum_finpartition_prod_setCumulant hS x)
  simpa only [MvPolynomial.eval_X, map_sum, map_prod, eval_setCumulantPoly] using
    congrArg (MvPolynomial.eval ψ) hpeq

/-- **Uniqueness of complex set cumulants (Möbius inversion)**: if `g : Finset α → ℂ` satisfies
`ψ I = ∑ P : Finpartition I, ∏ B ∈ P.parts, g B` for every nonempty `I ⊆ S`, then
`setCumulantℂ S ψ = g S` (for `S.Nonempty`). -/
theorem setCumulantℂ_unique {S : Finset α} (hS : S.Nonempty) {ψ g : Finset α → ℂ}
    (h : ∀ I ⊆ S, I.Nonempty → ψ I = ∑ P : Finpartition I, ∏ B ∈ P.parts, g B) :
    setCumulantℂ S ψ = g S := by
  have hmain : ∀ n : ℕ, ∀ I : Finset α, I.card = n → I ⊆ S → I.Nonempty →
      setCumulantℂ I ψ = g I := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro I hcard hIS hIne
      have h1 := eq_sum_finpartition_prod_setCumulantℂ hIne ψ
      have h2 := h I hIS hIne
      have hsplit (f : Finset α → ℂ) :
          ∑ P : Finpartition I, ∏ B ∈ P.parts, f B =
            f I + ∑ P ∈ Finset.univ.erase (Finpartition.indiscrete hIne.ne_empty),
              ∏ B ∈ P.parts, f B := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Finpartition.indiscrete hIne.ne_empty))]
        simp
      rw [hsplit (fun B ↦ setCumulantℂ B ψ)] at h1; rw [hsplit g] at h2
      have hrest :
          ∑ P ∈ Finset.univ.erase (Finpartition.indiscrete hIne.ne_empty),
              ∏ B ∈ P.parts, setCumulantℂ B ψ =
            ∑ P ∈ Finset.univ.erase (Finpartition.indiscrete hIne.ne_empty),
              ∏ B ∈ P.parts, g B := by
        refine Finset.sum_congr rfl fun P hP ↦ Finset.prod_congr rfl fun B hB ↦ ?_
        have hPne : P ≠ Finpartition.indiscrete hIne.ne_empty := (Finset.mem_erase.mp hP).1
        have hBsub : B ⊆ I := P.le hB
        have hBcard : B.card < n := by
          have hle : B.card ≤ I.card := Finset.card_le_card hBsub
          have hne : B.card ≠ I.card := fun heq ↦
            hPne (eq_indiscrete_of_mem hIne.ne_empty
              ((Finset.eq_of_subset_of_card_le hBsub (by omega)) ▸ hB))
          omega
        exact ih B.card hBcard B rfl (hBsub.trans hIS) (P.nonempty_of_mem_parts hB)
      rw [h1, hrest] at h2; exact add_right_cancel h2
  exact hmain S.card S rfl Finset.Subset.rfl hS

private theorem setCumulantℂ_eq_zero_of_mul_disjoint {S M N : Finset α} (hdisj : Disjoint M N)
    (hM : M.Nonempty) (hN : N.Nonempty) (hS : M ∪ N = S) {g : Finset α → ℂ}
    (hg : ∀ I ⊆ M, ∀ J ⊆ N, g (I ∪ J) = g I * g J) : setCumulantℂ S g = 0 := by
  let sub (B : Finset α) : MvPolynomial (Finset α) ℂ :=
    if (B ∩ M).Nonempty ∧ (B ∩ N).Nonempty then
      MvPolynomial.X (B ∩ M) * MvPolynomial.X (B ∩ N)
    else MvPolynomial.X B
  let Ppoly : MvPolynomial (Finset α) ℂ :=
    ∑ P : Finpartition S,
      MvPolynomial.C ((-1 : ℂ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℂ)) *
        ∏ B ∈ P.parts, sub B
  have hP0 : Ppoly = 0 := mvPoly_eq_of_eval_real fun x ↦ by
    let gx : Finset α → ℝ := fun B ↦
      if B = ∅ then 1
      else if (B ∩ M).Nonempty ∧ (B ∩ N).Nonempty then x (B ∩ M) * x (B ∩ N) else x B
    have hgx : ∀ I ⊆ M, ∀ J ⊆ N, gx (I ∪ J) = gx I * gx J := fun I hI J hJ ↦ by
      by_cases hIe : I = ∅
      · subst hIe; simp [gx]
      · by_cases hJe : J = ∅
        · subst hJe; simp [gx]
        · have hIM : (I ∪ J) ∩ M = I := by
            rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hI,
              Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hJ), Finset.union_empty]
          have hJN : (I ∪ J) ∩ N = J := by
            rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hJ,
              Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hI), Finset.empty_union]
          have hIne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hIe
          have hJne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJe
          have hIM0 : ¬ (I ∩ N).Nonempty := Finset.not_nonempty_iff_eq_empty.mpr
            (Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hI))
          have hJN0 : ¬ (J ∩ M).Nonempty := Finset.not_nonempty_iff_eq_empty.mpr
            (Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hJ))
          simp [gx, hIe, hJe, hIM, hJN, hIne, hJne, hIM0, hJN0]
    have h0 := congrArg Complex.ofReal (setCumulant_eq_zero_of_mul_disjoint hdisj hM hN hS hgx)
    rw [← setCumulantℂ_ofReal, Complex.ofReal_zero] at h0
    rw [map_zero, ← h0, setCumulantℂ_def]; simp only [Ppoly, map_sum, map_mul, MvPolynomial.eval_C,
      map_prod]
    refine Finset.sum_congr rfl fun P _ ↦ congrArg _ (Finset.prod_congr rfl fun B hB ↦ ?_)
    have hBne : B ≠ ∅ := (P.nonempty_of_mem_parts hB).ne_empty
    simp only [sub, gx, hBne, ↓reduceIte]; split_ifs <;> simp
  have hev := congrArg (MvPolynomial.eval g) hP0
  rw [map_zero] at hev; rw [setCumulantℂ_def, ← hev]
  simp only [Ppoly, map_sum, map_mul, MvPolynomial.eval_C, map_prod]
  refine Finset.sum_congr rfl fun P _ ↦ congrArg _ (Finset.prod_congr rfl fun B hB ↦ ?_)
  have hBun : (B ∩ M) ∪ (B ∩ N) = B := by
    rw [← Finset.inter_union_distrib_left, hS, Finset.inter_eq_left.mpr (P.le hB)]
  simp only [sub]; split_ifs with h
  · rw [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X,
      ← hg (B ∩ M) Finset.inter_subset_right (B ∩ N) Finset.inter_subset_right, hBun]
  · simp

/-- Complex joint cumulant of a finite subset `S` of complex random variables `f : ι → Ω → ℂ`
under `μ`. -/
noncomputable def jointCumulantℂ {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    (S : Finset ι) (f : ι → Ω → ℂ) (μ : Measure Ω) : ℂ :=
  setCumulantℂ S (fun I ↦ ∫ ω, ∏ i ∈ I, f i ω ∂μ)

/-- Unfolding equation for `ProbabilityTheory.jointCumulantℂ`. -/
theorem jointCumulantℂ_def {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    (S : Finset ι) (f : ι → Ω → ℂ) (μ : Measure Ω) :
    jointCumulantℂ S f μ = setCumulantℂ S (fun I ↦ ∫ ω, ∏ i ∈ I, f i ω ∂μ) := (rfl)

/-- Bridge between `jointCumulantℂ` and real `ProbabilityTheory.jointCumulant`: for real-valued
random variables coerced to `ℂ`, `jointCumulantℂ` equals the coercion of `jointCumulant`. -/
theorem jointCumulantℂ_ofReal {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    (S : Finset ι) (g : ι → Ω → ℝ) (μ : Measure Ω) :
    jointCumulantℂ S (fun i ω ↦ (g i ω : ℂ)) μ = (jointCumulant S g μ : ℂ) := by
  rw [jointCumulantℂ_def, jointCumulant_def, ← setCumulantℂ_ofReal]
  exact setCumulantℂ_congr fun I _ _ ↦ by
    rw [jointMomentSetFun_def]; simp_rw [← Complex.ofReal_prod]
    exact integral_ofReal (𝕜 := ℂ) (f := fun ω ↦ ∏ i ∈ I, g i ω)

/-- Bridge between `jointCumulantℂ` and real `ProbabilityTheory.diagCumulant`. -/
theorem jointCumulantℂ_const_ofReal {Ω : Type*} [MeasurableSpace Ω]
    (r : ℕ) (g : Ω → ℝ) (μ : Measure Ω) :
    jointCumulantℂ (Finset.univ : Finset (Fin r)) (fun _ ω ↦ (g ω : ℂ)) μ =
      (diagCumulant r g μ : ℂ) := by
  rw [jointCumulantℂ_ofReal, diagCumulant_def]

/-- **Shift/constant invariance of `jointCumulantℂ`**: if `2 ≤ S.card` and some variable
`f i₀` (`i₀ ∈ S`) is identically equal to a constant `c`, with `[IsProbabilityMeasure μ]`, then
`jointCumulantℂ S f μ = 0`. -/
theorem jointCumulantℂ_eq_zero_of_const {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {S : Finset ι} (hS : 2 ≤ S.card) {f : ι → Ω → ℂ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {i₀ : ι} (hi₀ : i₀ ∈ S) (c : ℂ) (hc : ∀ ω, f i₀ ω = c) :
    jointCumulantℂ S f μ = 0 := by
  have hNe : (S.erase i₀).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi₀]; omega)
  refine setCumulantℂ_eq_zero_of_mul_disjoint
    (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i₀ S))
    (Finset.singleton_nonempty i₀) hNe (by simp [Finset.insert_erase hi₀]) fun I hI J hJ ↦ ?_
  rcases Finset.subset_singleton_iff.mp hI with rfl | rfl
  · simp
  · have hni : i₀ ∉ J := fun hm ↦ Finset.notMem_erase i₀ S (hJ hm)
    simp only [Finset.singleton_union, Finset.prod_insert hni, Finset.prod_singleton, hc,
      integral_const, probReal_univ, one_smul, integral_const_mul]

private def finpartitionInsertEquiv {S : Finset α} {a : α} (ha : a ∈ S) :
    Finpartition S ≃ (K : (S.erase a).powerset) × Finpartition (S.erase a \ K.1) where
  toFun P :=
    ⟨⟨(P.part a).erase a, Finset.mem_powerset.mpr
        (Finset.erase_subset_erase a (P.le (P.part_mem.mpr ha)))⟩,
     P.ofSubset (Finset.erase_subset (P.part a) P.parts) (by
       ext x; simp only [Finset.mem_sup, id_eq, Finset.mem_erase, Finset.mem_sdiff]
       exact ⟨fun ⟨I, ⟨hIA, hIP⟩, hxI⟩ ↦ ⟨⟨fun h ↦ hIA (P.eq_of_mem_parts hIP (P.part_mem.mpr ha)
           (h ▸ hxI) (P.mem_part_self.mpr ha)), P.le hIP hxI⟩,
           fun ⟨_, hxA⟩ ↦ hIA (P.eq_of_mem_parts hIP (P.part_mem.mpr ha) hxI hxA)⟩,
         fun ⟨⟨hxa, hxS⟩, hxnot⟩ ↦ ⟨P.part x, ⟨fun h ↦ hxnot ⟨hxa, h ▸ P.mem_part_self.mpr hxS⟩,
           P.part_mem.mpr hxS⟩, P.mem_part_self.mpr hxS⟩⟩)⟩
  invFun x := x.2.extend (Finset.insert_ne_empty a x.1.1)
    (Finset.disjoint_left.mpr fun _ hz hzi ↦ (Finset.mem_insert.mp hzi).elim
      (Finset.mem_erase.mp (Finset.mem_sdiff.mp hz).1).1 (Finset.mem_sdiff.mp hz).2)
    (by ext z; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun h ↦ h.elim (·.1.2) (·.elim (· ▸ ha)
            fun hzK ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp x.1.2 hzK)).2),
          fun hzS ↦ by by_cases hza : z = a <;> by_cases hzK : z ∈ x.1.1 <;> tauto⟩)
  left_inv P := by ext I; simp [Finset.insert_erase (P.mem_part_self.mpr ha),
    Finset.insert_erase (P.part_mem.mpr ha)]
  right_inv x := by
    set P : Finpartition S := x.2.extend (Finset.insert_ne_empty a x.1.1) _ _
    have haK : a ∉ x.1.1 := fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp x.1.2 h)).1 rfl
    have hPa : P.part a = insert a x.1.1 := P.eq_of_mem_parts (P.part_mem.mpr ha)
      (Finset.mem_insert_self _ _) (P.mem_part_self.mpr ha) (Finset.mem_insert_self a x.1.1)
    have hKval : (P.part a).erase a = x.1.1 := by rw [hPa, Finset.erase_insert haK]
    have hnot : insert a x.1.1 ∉ x.2.parts := fun h ↦ (Finset.mem_erase.mp
      (Finset.mem_sdiff.mp (x.2.le h (Finset.mem_insert_self a x.1.1))).1).1 rfl
    exact Sigma.ext (Subtype.ext hKval) (finpartition_heq
      (by change S.erase a \ (P.part a).erase a = S.erase a \ x.1.1; rw [hKval])
      (by change P.parts.erase (P.part a) = x.2.parts; rw [hPa]; exact Finset.erase_insert hnot))

private noncomputable def gaussianPairWeight {ι : Type*} (k : ι → ℤ) (B : Finset ι) : ℂ :=
  if B.card = 2 ∧ ∑ i ∈ B, k i = 0 then (((∑ i ∈ B, (k i).natAbs) / 2 : ℕ) : ℂ) else 0

private theorem card_filter_eq_of_erase_pair {ι : Type*} [DecidableEq ι] {I : Finset ι}
    {k : ι → ℤ} {a b : ι} (ha : a ∈ I) (v : ℤ) (h1 : k a = v) (h2 : k b ≠ v) :
    (I.filter fun i ↦ k i = v).card = (((I.erase a).erase b).filter fun i ↦ k i = v).card + 1 := by
  have hset : (I.filter fun i ↦ k i = v) =
      insert a (((I.erase a).erase b).filter fun i ↦ k i = v) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    refine ⟨fun ⟨hi, hki⟩ ↦ ?_, fun h ↦ h.elim (fun hia ↦ ⟨hia ▸ ha, hia ▸ h1⟩)
      (fun ⟨⟨_, _, hi⟩, hki⟩ ↦ ⟨hi, hki⟩)⟩
    by_cases hia : i = a
    · exact Or.inl hia
    · exact Or.inr ⟨⟨fun hib ↦ h2 (hib ▸ hki), hia, hi⟩, hki⟩
  rw [hset, Finset.card_insert_of_notMem (by simp)]

private theorem complexGaussianPairMoment_erase_pair {ι : Type*} [DecidableEq ι]
    {I : Finset ι} {k : ι → ℤ} {a b : ι} (ha : a ∈ I) (hb : b ∈ I) (hka0 : k a ≠ 0)
    (hkb : k b = -k a) :
    complexGaussianPairMoment ((I.erase a).erase b) k * ((k a).natAbs : ℂ) *
        ((I.filter fun i ↦ k i = -k a).card : ℂ) = complexGaussianPairMoment I k := by
  set J : Finset ι := (I.erase a).erase b
  set m₀ : ℕ := (k a).natAbs
  have hJ_sub : J.image (fun i ↦ (k i).natAbs) ⊆ I.image (fun i ↦ (k i).natAbs) :=
    Finset.image_subset_image ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have hcnt_other (m : ℕ) (hm : m ≠ m₀) :
      (J.filter fun i ↦ k i = (m : ℤ)).card = (I.filter fun i ↦ k i = (m : ℤ)).card ∧
      (J.filter fun i ↦ k i = -(m : ℤ)).card = (I.filter fun i ↦ k i = -(m : ℤ)).card := by
    have hfilt (v : ℤ) (hv : v.natAbs = m) :
        (J.filter fun i ↦ k i = v) = (I.filter fun i ↦ k i = v) := by
      ext i; simp only [J, Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun ⟨⟨_, _, hi⟩, hki⟩ ↦ ⟨hi, hki⟩, fun ⟨hi, hki⟩ ↦ ⟨⟨?_, ?_, hi⟩, hki⟩⟩
      · intro hib; apply hm; rw [← hv, ← hki, hib, hkb, Int.natAbs_neg]
      · intro hia; apply hm; rw [← hv, ← hki, hia]
    exact ⟨congrArg Finset.card (hfilt (m : ℤ) (Int.natAbs_natCast m)),
      congrArg Finset.card (hfilt (-(m : ℤ)) (by simp))⟩
  have hJ_comm : J = (I.erase b).erase a := Finset.erase_right_comm
  have hpos_m₀ : (I.filter fun i ↦ k i = (m₀ : ℤ)).card =
      (J.filter fun i ↦ k i = (m₀ : ℤ)).card + 1 := by
    by_cases hka : 0 < k a
    · exact card_filter_eq_of_erase_pair ha (m₀ : ℤ)
        (by simp [m₀, Int.natAbs_of_nonneg hka.le]) (by omega)
    · rw [hJ_comm]; exact card_filter_eq_of_erase_pair hb (m₀ : ℤ) (by omega) (by omega)
  have hneg_m₀ : (I.filter fun i ↦ k i = -(m₀ : ℤ)).card =
      (J.filter fun i ↦ k i = -(m₀ : ℤ)).card + 1 := by
    by_cases hka : 0 < k a
    · rw [hJ_comm]; exact card_filter_eq_of_erase_pair hb (-(m₀ : ℤ)) (by omega) (by omega)
    · exact card_filter_eq_of_erase_pair ha (-(m₀ : ℤ)) (by omega) (by omega)
  have hP_card : (I.filter fun i ↦ k i = -k a).card =
      if 0 < k a then (I.filter fun i ↦ k i = -(m₀ : ℤ)).card
      else (I.filter fun i ↦ k i = (m₀ : ℤ)).card := by
    by_cases hka : 0 < k a <;> [rw [ite_eq_left hka]; rw [ite_eq_right hka]] <;>
      (congr 1; ext i; simp only [Finset.mem_filter]; exact and_congr_right fun _ ↦ by omega)
  set S_img := I.image (fun i ↦ (k i).natAbs)
  have hm₀_S : m₀ ∈ S_img := Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have hJ_ext : complexGaussianPairMoment J k =
      ∏ m ∈ S_img, if (J.filter fun i ↦ k i = (m : ℤ)).card =
          (J.filter fun i ↦ k i = -(m : ℤ)).card then
        ((m : ℂ) ^ (J.filter fun i ↦ k i = (m : ℤ)).card *
          (((J.filter fun i ↦ k i = (m : ℤ)).card).factorial : ℂ)) else 0 := by
    rw [complexGaussianPairMoment_def]
    refine Finset.prod_subset hJ_sub fun m _ hmnot ↦ ?_
    have h1 : (J.filter fun i ↦ k i = (m : ℤ)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i hi heq ↦
        hmnot (Finset.mem_image.mpr ⟨i, hi, by simp [heq]⟩)
    have h2 : (J.filter fun i ↦ k i = -(m : ℤ)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i hi heq ↦
        hmnot (Finset.mem_image.mpr ⟨i, hi, by simp [heq]⟩)
    simp [h1, h2]
  rw [hJ_ext, complexGaussianPairMoment_def, ← Finset.mul_prod_erase S_img _ hm₀_S,
    ← Finset.mul_prod_erase S_img _ hm₀_S]
  have herase : ∏ m ∈ S_img.erase m₀,
        (if (J.filter fun i ↦ k i = (m : ℤ)).card = (J.filter fun i ↦ k i = -(m : ℤ)).card
          then ((m : ℂ) ^ (J.filter fun i ↦ k i = (m : ℤ)).card *
            (((J.filter fun i ↦ k i = (m : ℤ)).card).factorial : ℂ)) else 0) =
      ∏ m ∈ S_img.erase m₀,
        (if (I.filter fun i ↦ k i = (m : ℤ)).card = (I.filter fun i ↦ k i = -(m : ℤ)).card
          then ((m : ℂ) ^ (I.filter fun i ↦ k i = (m : ℤ)).card *
            (((I.filter fun i ↦ k i = (m : ℤ)).card).factorial : ℂ)) else 0) :=
    Finset.prod_congr rfl fun m hm ↦ by
      have ⟨h1, h2⟩ := hcnt_other m (Finset.mem_erase.mp hm).1; rw [h1, h2]
  rw [herase, hpos_m₀, hneg_m₀]
  set c := (J.filter fun i ↦ k i = (m₀ : ℤ)).card
  set d := (J.filter fun i ↦ k i = -(m₀ : ℤ)).card
  by_cases hcd : c = d
  · have hPeq : (I.filter fun i ↦ k i = -k a).card = c + 1 := by
      rw [hP_card, hpos_m₀, hneg_m₀, hcd]; split_ifs <;> rfl
    rw [ite_eq_left hcd, ite_eq_left (congrArg (· + 1) hcd), hPeq, pow_succ, Nat.factorial_succ]
    push_cast; ring
  · rw [ite_eq_right hcd, ite_eq_right (by omega : c + 1 ≠ d + 1)]; ring

private theorem sum_finpartition_prod_gaussianPairWeight {ι : Type*} [DecidableEq ι]
    (k : ι → ℤ) (I : Finset ι) (hk0 : ∀ i ∈ I, k i ≠ 0) :
    ∑ P : Finpartition I, ∏ B ∈ P.parts, gaussianPairWeight k B =
      complexGaussianPairMoment I k := by
  induction hn : I.card using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    by_cases hI : I = ∅
    · subst hI
      rw [show (Finset.univ : Finset (Finpartition (∅ : Finset ι))) = {Finpartition.empty _} by
        ext P; simp [finpartition_empty_eq P]]
      simp [complexGaussianPairMoment_def]
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hI
      rw [← Equiv.sum_comp (finpartitionInsertEquiv ha).symm, Fintype.sum_sigma]
      set T := I.erase a
      have hterm (K : T.powerset) :
          ∑ Q : Finpartition (T \ K.1),
              ∏ B ∈ ((finpartitionInsertEquiv ha).symm ⟨K, Q⟩).parts, gaussianPairWeight k B =
            gaussianPairWeight k (insert a K.1) * complexGaussianPairMoment (T \ K.1) k := by
        have hnot (Q : Finpartition (T \ K.1)) : insert a K.1 ∉ Q.parts := fun h ↦
          (Finset.mem_erase.mp (Finset.mem_sdiff.mp
            (Q.le h (Finset.mem_insert_self a K.1))).1).1 rfl
        have hprod (Q : Finpartition (T \ K.1)) :
            ∏ B ∈ ((finpartitionInsertEquiv ha).symm ⟨K, Q⟩).parts, gaussianPairWeight k B =
              gaussianPairWeight k (insert a K.1) * ∏ B ∈ Q.parts, gaussianPairWeight k B := by
          change ∏ B ∈ insert (insert a K.1) Q.parts, gaussianPairWeight k B = _
          rw [Finset.prod_insert (hnot Q)]
        simp_rw [hprod, ← Finset.mul_sum]; congr 1
        have hlt : (T \ K.1).card < n := by
          have h1 : (T \ K.1).card ≤ T.card := Finset.card_le_card Finset.sdiff_subset
          have h2 : T.card = n - 1 := by rw [Finset.card_erase_of_mem ha, hn]
          have h3 : 0 < n := by rw [← hn]; exact Finset.card_pos.mpr ⟨a, ha⟩
          omega
        exact ih (T \ K.1).card hlt (T \ K.1)
          (fun i hi ↦ hk0 i (Finset.erase_subset a I (Finset.sdiff_subset hi))) rfl
      rw [Finset.sum_congr rfl fun K _ ↦ hterm K, Finset.sum_coe_sort T.powerset
        (fun K ↦ gaussianPairWeight k (insert a K) * complexGaussianPairMoment (T \ K) k)]
      set Partners : Finset ι := I.filter fun b ↦ k b = -k a
      have ha_not_P : a ∉ Partners := fun h ↦ by
        have := (Finset.mem_filter.mp h).2; have := hk0 a ha; omega
      have hsurv : ∀ K ∈ T.powerset, K ∉ Partners.image (fun b ↦ ({b} : Finset ι)) →
          gaussianPairWeight k (insert a K) * complexGaussianPairMoment (T \ K) k = 0 := by
        intro K hKT hnot
        suffices hg0 : gaussianPairWeight k (insert a K) = 0 by rw [hg0, zero_mul]
        unfold gaussianPairWeight; refine ite_eq_right fun ⟨hcard, hsum⟩ ↦ ?_
        have haK : a ∉ K := fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hKT h)).1 rfl
        rw [Finset.card_insert_of_notMem haK] at hcard
        obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (by omega : K.card = 1)
        have hbI : b ∈ I := (Finset.mem_erase.mp
          (Finset.mem_powerset.mp hKT (Finset.mem_singleton_self b))).2
        rw [Finset.sum_insert haK, Finset.sum_singleton] at hsum
        exact hnot (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hbI, by omega⟩, rfl⟩)
      have hsub_pow : Partners.image (fun b ↦ ({b} : Finset ι)) ⊆ T.powerset := fun K hK ↦ by
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hK
        exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr
          (Finset.mem_erase.mpr ⟨fun h ↦ ha_not_P (h ▸ hb), (Finset.mem_filter.mp hb).1⟩))
      rw [← Finset.sum_subset hsub_pow hsurv,
        Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h)]
      set m₀ : ℕ := (k a).natAbs
      have hm₀_pos : 0 < m₀ := Int.natAbs_pos.mpr (hk0 a ha)
      have hpair_step (b : ι) (hb : b ∈ Partners) :
          gaussianPairWeight k (insert a {b}) * complexGaussianPairMoment (T \ {b}) k =
            (m₀ : ℂ) * complexGaussianPairMoment ((I.erase a).erase b) k := by
        have hab : a ≠ b := fun h ↦ ha_not_P (h ▸ hb)
        have hkb : k b = -k a := (Finset.mem_filter.mp hb).2
        have hgw : gaussianPairWeight k (insert a {b}) = (m₀ : ℂ) := by
          simp only [gaussianPairWeight, Finset.card_pair hab, Finset.sum_pair hab, hkb,
            add_neg_cancel, and_self, ↓reduceIte, Int.natAbs_neg, ← two_mul,
            Nat.mul_div_right _ (by omega : 0 < 2), m₀]
        rw [hgw, Finset.sdiff_singleton_eq_erase]
      rw [Finset.sum_congr rfl hpair_step, ← Finset.mul_sum]
      by_cases hP_empty : Partners = ∅
      · rw [hP_empty, Finset.sum_empty, mul_zero, complexGaussianPairMoment_def]
        refine (Finset.prod_eq_zero (Finset.mem_image.mpr ⟨a, ha, rfl⟩) (ite_eq_right ?_)).symm
        by_cases hka : 0 < k a
        · have hpos1 : 0 < (I.filter fun i ↦ k i = (m₀ : ℤ)).card :=
            Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr
              ⟨ha, by simp [m₀, Int.natAbs_of_nonneg hka.le]⟩⟩
          have hneg0 : (I.filter fun i ↦ k i = -(m₀ : ℤ)) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun i hi hki ↦
              Finset.notMem_empty i (hP_empty ▸ Finset.mem_filter.mpr ⟨hi, by omega⟩)
          rw [hneg0, Finset.card_empty]; exact hpos1.ne'
        · have hka_neg : k a < 0 := lt_of_le_of_ne (not_lt.mp hka) (hk0 a ha)
          have hneg1 : 0 < (I.filter fun i ↦ k i = -(m₀ : ℤ)).card :=
            Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, by omega⟩⟩
          have hpos0 : (I.filter fun i ↦ k i = (m₀ : ℤ)) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun i hi hki ↦
              Finset.notMem_empty i (hP_empty ▸ Finset.mem_filter.mpr ⟨hi, by omega⟩)
          rw [hpos0, Finset.card_empty]; exact hneg1.ne
      · obtain ⟨b₀, hb₀⟩ := Finset.nonempty_iff_ne_empty.mpr hP_empty
        have hP_pos : (Partners.card : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨b₀, hb₀⟩).ne'
        have hm₀C : (m₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm₀_pos.ne'
        have hconst (b : ι) (hb : b ∈ Partners) :
            complexGaussianPairMoment ((I.erase a).erase b) k * (m₀ : ℂ) * (Partners.card : ℂ) =
              complexGaussianPairMoment I k :=
          complexGaussianPairMoment_erase_pair ha (Finset.mem_filter.mp hb).1 (hk0 a ha)
            (Finset.mem_filter.mp hb).2
        have hsame (b : ι) (hb : b ∈ Partners) :
            complexGaussianPairMoment ((I.erase a).erase b) k =
              complexGaussianPairMoment ((I.erase a).erase b₀) k :=
          mul_right_cancel₀ hP_pos (mul_right_cancel₀ hm₀C
            (by linear_combination hconst b hb - hconst b₀ hb₀))
        rw [Finset.sum_congr rfl hsame, Finset.sum_const, nsmul_eq_mul]
        linear_combination hconst b₀ hb₀

/-- **Higher-order cumulant vanishing for complex Gaussian pair moments**: for any finite index set
`S` with `3 ≤ S.card` and frequencies `k : ι → ℤ` nonzero on `S`,
`setCumulantℂ S (fun I ↦ complexGaussianPairMoment I k) = 0`. -/
theorem setCumulantℂ_complexGaussianPairMoment_eq_zero {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (hS : 3 ≤ S.card) (k : ι → ℤ) (hk0 : ∀ i ∈ S, k i ≠ 0) :
    setCumulantℂ S (fun I ↦ complexGaussianPairMoment I k) = 0 := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hgS : gaussianPairWeight k S = 0 := by
    unfold gaussianPairWeight; exact ite_eq_right fun ⟨hcard, _⟩ ↦ by omega
  rw [← hgS]
  exact setCumulantℂ_unique hSne fun I hIS _ ↦
    (sum_finpartition_prod_gaussianPairWeight k I fun i hi ↦ hk0 i (hIS hi)).symm

/-- **Rotation-invariance cumulant vanishing**: if `∑ i ∈ S, k i ≠ 0`, then
`jointCumulantℂ S (fun i θ ↦ unitaryPowerSum N (k i) θ) (TauCeti.unitaryWeylMeasure N) = 0`. -/
theorem jointCumulantℂ_unitaryPowerSum_eq_zero_of_sum_ne_zero {ι : Type*} [DecidableEq ι]
    (N : ℕ) (S : Finset ι) (k : ι → ℤ) (hk : ∑ i ∈ S, k i ≠ 0) :
    jointCumulantℂ S (fun i θ ↦ unitaryPowerSum N (k i) θ) (TauCeti.unitaryWeylMeasure N) = 0 := by
  rw [jointCumulantℂ_def, setCumulantℂ_def]
  refine Finset.sum_eq_zero fun P _ ↦ ?_
  have hex : ∃ I ∈ P.parts, ∑ i ∈ I, k i ≠ 0 := by
    by_contra hall; push Not at hall; apply hk
    have hsup : P.parts.biUnion id = S := by rw [← Finset.sup_eq_biUnion]; exact P.sup_parts
    rw [← hsup, Finset.sum_biUnion (fun I hI J hJ hne ↦ P.disjoint hI hJ hne)]
    exact Finset.sum_eq_zero fun I hI ↦ hall I hI
  obtain ⟨I, hI, hI_ne⟩ := hex
  rw [Finset.prod_eq_zero hI
    (integral_unitaryWeylMeasure_prod_unitaryPowerSum_eq_zero_of_sum_ne_zero_finset N I k hI_ne),
    mul_zero]

/-- **Main exact Gaussian cumulant vanishing theorem on `U(N)`**: for any `N : ℕ`, finite index
set `S` with `3 ≤ S.card`, and integer frequencies `k : ι → ℤ` satisfying
`∑ i ∈ S, (k i).natAbs ≤ 2 * N`, the complex joint cumulant of `i ↦ unitaryPowerSum N (k i)` under
`TauCeti.unitaryWeylMeasure N` vanishes identically. -/
theorem jointCumulantℂ_unitaryPowerSum_eq_zero_of_sum_natAbs_le {ι : Type*} [DecidableEq ι]
    (N : ℕ) (S : Finset ι) (hS : 3 ≤ S.card) (k : ι → ℤ)
    (hdeg : ∑ i ∈ S, (k i).natAbs ≤ 2 * N) :
    jointCumulantℂ S (fun i θ ↦ unitaryPowerSum N (k i) θ) (TauCeti.unitaryWeylMeasure N) = 0 := by
  by_cases hk0 : ∀ i ∈ S, k i ≠ 0
  · rw [jointCumulantℂ_def, setCumulantℂ_congr fun I hIS _ ↦
        integral_unitaryWeylMeasure_prod_unitaryPowerSum_eq_gaussian N I k
          (fun i hi ↦ hk0 i (hIS hi))
          ((Finset.sum_le_sum_of_subset hIS).trans hdeg)]
    exact setCumulantℂ_complexGaussianPairMoment_eq_zero S hS k hk0
  · push Not at hk0
    obtain ⟨i₀, hi₀, hki₀⟩ := hk0
    exact jointCumulantℂ_eq_zero_of_const (by omega : 2 ≤ S.card) hi₀ (N : ℂ) fun θ ↦ by
      rw [hki₀, unitaryPowerSum_zero]

end ComplexCumulants

/-! ### 5. Concrete `N = 2` Witnesses -/

section Witnesses

/-- **`N = 2` witness**: $\int |\mathrm{tr}(U)|^2\,d\mu_{\mathrm{Weyl},2} = 1$. -/
theorem integral_unitaryWeylMeasure_two_powerSum_one_mul_conj :
    ∫ θ, unitaryPowerSum 2 1 θ * starRingEnd ℂ (unitaryPowerSum 2 1 θ)
      ∂(TauCeti.unitaryWeylMeasure 2) = 1 := by
  have h := diaconisShahshahani_partition 2 (by omega : 1 ≤ 2)
    (Nat.Partition.indiscrete 1) (Nat.Partition.indiscrete 1)
  simpa [Nat.Partition.indiscrete_parts (by decide : (1 : ℕ) ≠ 0),
    TauCeti.zPart_indiscrete (by decide : (1 : ℕ) ≠ 0)] using h

/-- **`N = 2` witness**: $\int |\mathrm{tr}(U^2)|^2\,d\mu_{\mathrm{Weyl},2} = 2$. -/
theorem integral_unitaryWeylMeasure_two_powerSum_two_mul_conj :
    ∫ θ, unitaryPowerSum 2 2 θ * starRingEnd ℂ (unitaryPowerSum 2 2 θ)
      ∂(TauCeti.unitaryWeylMeasure 2) = 2 := by
  have h := diaconisShahshahani_partition 2 (by omega : 2 ≤ 2)
    (Nat.Partition.indiscrete 2) (Nat.Partition.indiscrete 2)
  simpa [Nat.Partition.indiscrete_parts (by decide : (2 : ℕ) ≠ 0),
    TauCeti.zPart_indiscrete (by decide : (2 : ℕ) ≠ 0)] using h

/-- **`N = 2` third-cumulant vanishing witness**: for `k = ![1, 1, -2]` (total `|k|` sum `4 = 2·2`),
the `3`-variable complex joint cumulant of `p_{k i}` under `TauCeti.unitaryWeylMeasure 2` is `0`. -/
theorem jointCumulantℂ_unitaryPowerSum_two_witness :
    jointCumulantℂ (Finset.univ : Finset (Fin 3))
      (fun i θ ↦ unitaryPowerSum 2 (![(1 : ℤ), 1, -2] i) θ)
      (TauCeti.unitaryWeylMeasure 2) = 0 :=
  jointCumulantℂ_unitaryPowerSum_eq_zero_of_sum_natAbs_le 2 Finset.univ (by simp)
    ![(1 : ℤ), 1, -2] (by decide)

end Witnesses

end ProbabilityTheory
