/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KineticTransport.ModulatedEnergyIdentity
public import PaperLib.Analysis.KineticTransport.PeriodicBox
public import PaperLib.Analysis.KineticTransport.PeriodicElectricStress
public import PaperLib.Analysis.KineticTransport.PeriodicStrainEnergy
public import PaperLib.Analysis.KineticTransport.PeriodicVlasovPoisson
public import PaperLib.Analysis.KineticTransport.VlasovMoments
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Periodic Modulated Energy Grönwall Stability and Dimension Sharpness

Quantitative Grönwall stability theorems for Brenier's modulated energy functional,
dimension-sharp spectral bounds, and explicit smooth periodic examples on $[0, L]^d$:

1. **Symmetric matrix trace-shifted quadratic-form bounds**:
   * Frobenius-norm inequality $|w^\top A w - \frac{1}{2}\mathrm{tr}(A)\|w\|^2| \le
     \|A\|_{\mathrm{HS}}\|w\|^2$ for symmetric $A$ in dimension $d \le 4$.
   * Spectral/operator-norm inequality $|w^\top A w - \frac{1}{2}\mathrm{tr}(A)\|w\|^2| \le
     \frac{1}{2}\max(2, d)\|A\|_{\mathrm{op}}\|w\|^2$ in arbitrary dimension $d$.
2. **Modulated energy Grönwall stability and weak–strong uniqueness**:
   * `KineticTransport.periodicModulatedEnergy_le_exp_frob` ($d \le 4$):
     $\mathcal{H}(t) \le \mathcal{H}(0)\exp(\int_0^t \kappa(s)\, ds)$ for
     $\kappa(s) \ge 2\|d(u_e(s))\|_{L^\infty_x(\mathrm{HS})}$.
   * `KineticTransport.periodicModulatedEnergy_le_exp_opNorm` (all $d$):
     $\mathcal{H}(t) \le \mathcal{H}(0)\exp(\int_0^t \kappa(s)\, ds)$ for
     $\kappa(s) \ge \max(2, d)\|d(u_e(s))\|_{L^\infty_x(\mathrm{op})}$.
3. **Sharpness and explicit smooth examples**:
   * `KineticTransport.strainQuad_minus_half_div_witness_3d`: 3D diagonal strain example showing
     the operator-norm Grönwall prefactor $d = 3$ cannot be lowered to $2$.
   * `KineticTransport.periodicModulatedEnergy_nontrivial_witness_1d`: explicit smooth positive
     $2\pi$-periodic Vlasov–Poisson and pressureless Euler–Poisson pair with $\mathcal{H}(0) > 0$.

## Main declarations

* `KineticTransport.periodicModulatedEnergy_le_exp_frob`,
  `KineticTransport.periodicModulatedEnergy_le_exp_opNorm`.
* `KineticTransport.strainQuad_minus_half_div_witness_3d`,
  `KineticTransport.periodicModulatedEnergy_nontrivial_witness_1d`.
-/

noncomputable section

namespace KineticTransport

open Filter Function MeasureTheory Metric Module Set Topology
open PaperLib.Analysis.KineticTransport
open scoped ContDiff ENNReal InnerProductSpace Matrix RealInnerProductSpace

local notation "Ed(" d ")" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Symmetric Matrix Eigenvalue Bounds and Grönwall Stability -/

section GronwallStability

private lemma abs_strain_quad_minus_half_div_le_frob {d : ℕ} (hd : d ≤ 4)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) (w : Ed(d)) :
    |dotProduct (WithLp.ofLp w) (A *ᵥ WithLp.ofLp w) -
        (1 / 2 : ℝ) * A.trace * ‖w‖ ^ 2| ≤
      Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2) * ‖w‖ ^ 2 := by
  let b := hA.eigenvectorBasis
  let c : Fin d → ℝ := fun i ↦ ⟪b i, w⟫
  let μ : Fin d → ℝ := hA.eigenvalues
  have hw_sq : ‖w‖ ^ 2 = ∑ i : Fin d, (c i) ^ 2 := by
    have hparse := b.sum_sq_norm_inner_right w
    simp_rw [Real.norm_eq_abs, sq_abs] at hparse
    exact hparse.symm
  have hquad : dotProduct (WithLp.ofLp w) (A *ᵥ WithLp.ofLp w) =
      ∑ i : Fin d, μ i * (c i) ^ 2 := by
    let T := (Matrix.toEuclideanLin A).toContinuousLinearMap
    have hinner : dotProduct (WithLp.ofLp w) (A *ᵥ WithLp.ofLp w) = ⟪w, T w⟫ := by
      simpa [T, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using
        (Matrix.inner_toEuclideanCLM A w w).symm
    rw [hinner, ← b.sum_inner_mul_inner w (T w)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbi : T (b i) = μ i • b i := by
      change Matrix.toEuclideanLin A (b i) = μ i • b i
      ext j
      simpa [b, μ] using congrFun (hA.mulVec_eigenvectorBasis i) j
    have hsym : ⟪b i, T w⟫ = μ i * ⟪b i, w⟫ := by
      have hsa : (T : Ed(d) →ₗ[ℝ] Ed(d)).IsSymmetric := by
        simpa [T] using Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
      have hsym_apply := hsa (b i) w
      change ⟪T (b i), w⟫ = ⟪b i, T w⟫ at hsym_apply
      rw [← hsym_apply, hbi, inner_smul_left]
      simp only [conj_trivial]
    simp only [c, hsym, real_inner_comm w (b i)]
    ring
  have htr : A.trace = ∑ i : Fin d, μ i := hA.trace_eq_sum_eigenvalues
  have hfrob : ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 = ∑ i : Fin d, (μ i) ^ 2 := by
    have hspec := hA.spectral_theorem
    have h_frob_diag : (A * A).trace = ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 := by
      rw [Matrix.trace]
      simp_rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hsym : A j i = A i j := (hA.apply j i).symm
      rw [hsym, sq]
    have h_diag_tr : (A * A).trace = ∑ i : Fin d, (μ i) ^ 2 := by
      let U : Matrix (Fin d) (Fin d) ℝ := hA.eigenvectorUnitary
      have hU_mul : star U * U = 1 :=
        Unitary.coe_star_mul_self hA.eigenvectorUnitary
      have hA_eq : A = U * Matrix.diagonal μ * star U := by
        simpa [U, μ, Unitary.conjStarAlgAut_apply] using hspec
      have hAA : A * A = U * (Matrix.diagonal μ * Matrix.diagonal μ) * star U := by
        rw [hA_eq]
        calc (U * Matrix.diagonal μ * star U) * (U * Matrix.diagonal μ * star U)
            = U * Matrix.diagonal μ * (star U * U) * Matrix.diagonal μ * star U := by
              simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal μ * Matrix.diagonal μ) * star U := by
              rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hAA, Matrix.trace_mul_cycle, hU_mul, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
      simp only [Matrix.trace_diagonal, sq]
    rw [← h_frob_diag, h_diag_tr]
  have hdiff : dotProduct (WithLp.ofLp w) (A *ᵥ WithLp.ofLp w) - (1 / 2 : ℝ) * A.trace * ‖w‖ ^ 2 =
      ∑ i : Fin d, (μ i - (1 / 2 : ℝ) * ∑ k : Fin d, μ k) * (c i) ^ 2 := by
    rw [hquad, htr, hw_sq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hcoef : ∀ i : Fin d, |μ i - (1 / 2 : ℝ) * ∑ k : Fin d, μ k| ≤
      Real.sqrt (∑ k : Fin d, (μ k) ^ 2) := fun i ↦ by
    have hsq_le : (μ i - (1 / 2 : ℝ) * ∑ k : Fin d, μ k) ^ 2 ≤ ∑ k : Fin d, (μ k) ^ 2 := by
      let u : Fin d → ℝ := fun k ↦ if k = i then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
      have hid : μ i - (1 / 2 : ℝ) * ∑ k : Fin d, μ k = ∑ k : Fin d, u k * μ k := by
        have hsum_u := (Finset.add_sum_erase Finset.univ (fun k ↦ u k * μ k)
          (Finset.mem_univ i)).symm
        have h2 : ∑ k ∈ Finset.univ.erase i, u k * μ k =
            -(1 / 2 : ℝ) * ∑ k ∈ Finset.univ.erase i, μ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          simp [u, (Finset.mem_erase.mp hk).1]
        have h1 : ∑ k : Fin d, μ k = μ i + ∑ k ∈ Finset.univ.erase i, μ k :=
          (Finset.add_sum_erase Finset.univ μ (Finset.mem_univ i)).symm
        have hui : u i = 1 / 2 := by simp [u]
        rw [hsum_u, hui, h2, h1]
        ring
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u μ
      have hu_sq : ∑ k : Fin d, (u k) ^ 2 = (d : ℝ) / 4 := by
        have hconst : ∀ k ∈ Finset.univ, (u k) ^ 2 = (1 / 4 : ℝ) := fun k _ ↦ by
          dsimp [u]; split_ifs <;> norm_num
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
      have hd_le : (d : ℝ) / 4 ≤ 1 := by
        have : (d : ℝ) ≤ 4 := by exact_mod_cast hd
        linarith
      rw [hid]
      calc (∑ k : Fin d, u k * μ k) ^ 2
          ≤ (∑ k : Fin d, (u k) ^ 2) * ∑ k : Fin d, (μ k) ^ 2 := hcs
        _ = ((d : ℝ) / 4) * ∑ k : Fin d, (μ k) ^ 2 := by rw [hu_sq]
        _ ≤ 1 * ∑ k : Fin d, (μ k) ^ 2 :=
            mul_le_mul_of_nonneg_right hd_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ = ∑ k : Fin d, (μ k) ^ 2 := one_mul _
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq_le
  rw [hdiff, hfrob]
  calc |∑ i : Fin d, (μ i - (1 / 2 : ℝ) * ∑ k : Fin d, μ k) * (c i) ^ 2|
      ≤ ∑ i : Fin d, |(μ i - (1 / 2 : ℝ) * ∑ k : Fin d, μ k) * (c i) ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin d, |μ i - (1 / 2 : ℝ) * ∑ k : Fin d, μ k| * (c i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg (c i))]
    _ ≤ ∑ i : Fin d, Real.sqrt (∑ k : Fin d, (μ k) ^ 2) * (c i) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hcoef i) (sq_nonneg _)
    _ = Real.sqrt (∑ k : Fin d, (μ k) ^ 2) * ‖w‖ ^ 2 := by
        rw [← Finset.mul_sum, ← hw_sq]

private lemma abs_strain_quad_minus_half_div_le_opNorm {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) (w : Ed(d)) :
    |dotProduct (WithLp.ofLp w) (A *ᵥ WithLp.ofLp w) -
        (1 / 2 : ℝ) * A.trace * ‖w‖ ^ 2| ≤
      (1 / 2 : ℝ) * max 2 (d : ℝ) *
        ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ * ‖w‖ ^ 2 := by
  let b := hA.eigenvectorBasis
  let c : Fin d → ℝ := fun i ↦ ⟪b i, w⟫
  let μ : Fin d → ℝ := hA.eigenvalues
  let Λ := ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖
  have hΛ_nn : 0 ≤ Λ := norm_nonneg _
  have hμ_le : ∀ k : Fin d, |μ k| ≤ Λ := fun k ↦ by
    let T := (Matrix.toEuclideanLin A).toContinuousLinearMap
    have hbk : T (b k) = μ k • b k := by
      change Matrix.toEuclideanLin A (b k) = μ k • b k
      ext j
      simpa [b, μ] using congrFun (hA.mulVec_eigenvectorBasis k) j
    have hnorm : ‖b k‖ = 1 := b.orthonormal.1 k
    calc |μ k| = |μ k| * ‖b k‖ := by rw [hnorm, mul_one]
      _ = ‖μ k • b k‖ := (norm_smul (μ k) (b k)).symm
      _ = ‖T (b k)‖ := by rw [hbk]
      _ ≤ Λ * ‖b k‖ := T.le_opNorm (b k)
      _ = Λ := by rw [hnorm, mul_one]
  have hw_sq : ‖w‖ ^ 2 = ∑ i : Fin d, (c i) ^ 2 := by
    have hparse := b.sum_sq_norm_inner_right w
    simp_rw [Real.norm_eq_abs, sq_abs] at hparse
    exact hparse.symm
  have hquad : dotProduct (WithLp.ofLp w) (A *ᵥ WithLp.ofLp w) =
      ∑ i : Fin d, μ i * (c i) ^ 2 := by
    let T := (Matrix.toEuclideanLin A).toContinuousLinearMap
    have hinner : dotProduct (WithLp.ofLp w) (A *ᵥ WithLp.ofLp w) = ⟪w, T w⟫ := by
      simpa [T, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using
        (Matrix.inner_toEuclideanCLM A w w).symm
    rw [hinner, ← b.sum_inner_mul_inner w (T w)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbi : T (b i) = μ i • b i := by
      change Matrix.toEuclideanLin A (b i) = μ i • b i
      ext j
      simpa [b, μ] using congrFun (hA.mulVec_eigenvectorBasis i) j
    have hsym : ⟪b i, T w⟫ = μ i * ⟪b i, w⟫ := by
      have hsa : (T : Ed(d) →ₗ[ℝ] Ed(d)).IsSymmetric := by
        simpa [T] using Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
      have hsym_apply := hsa (b i) w
      change ⟪T (b i), w⟫ = ⟪b i, T w⟫ at hsym_apply
      rw [← hsym_apply, hbi, inner_smul_left]
      simp only [conj_trivial]
    simp only [c, hsym, real_inner_comm w (b i)]
    ring
  have htr : A.trace = ∑ i : Fin d, μ i := hA.trace_eq_sum_eigenvalues
  have hdiff : dotProduct (WithLp.ofLp w) (A *ᵥ WithLp.ofLp w) - (1 / 2 : ℝ) * A.trace * ‖w‖ ^ 2 =
      ∑ i : Fin d, (μ i - (1 / 2 : ℝ) * ∑ k : Fin d, μ k) * (c i) ^ 2 := by
    rw [hquad, htr, hw_sq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hcoef : ∀ i : Fin d, |μ i - (1 / 2 : ℝ) * ∑ k : Fin d, μ k| ≤
      (1 / 2 : ℝ) * max 2 (d : ℝ) * Λ := fun i ↦ by
    have h1 : μ i - (1 / 2 : ℝ) * ∑ k : Fin d, μ k =
        (1 / 2 : ℝ) * μ i - (1 / 2 : ℝ) * ∑ k ∈ Finset.univ.erase i, μ k := by
      have hsum := Finset.add_sum_erase Finset.univ μ (Finset.mem_univ i)
      linarith
    have htri : |μ i - (1 / 2 : ℝ) * ∑ k : Fin d, μ k| ≤
        (1 / 2 : ℝ) * |μ i| + (1 / 2 : ℝ) * ∑ k ∈ Finset.univ.erase i, |μ k| := by
      rw [h1]
      calc |(1 / 2 : ℝ) * μ i - (1 / 2 : ℝ) * ∑ k ∈ Finset.univ.erase i, μ k|
          ≤ |(1 / 2 : ℝ) * μ i| + |(1 / 2 : ℝ) * ∑ k ∈ Finset.univ.erase i, μ k| := abs_sub _ _
        _ = (1 / 2 : ℝ) * |μ i| + (1 / 2 : ℝ) * |∑ k ∈ Finset.univ.erase i, μ k| := by
            have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
            rw [abs_mul, abs_mul, hhalf]
        _ ≤ (1 / 2 : ℝ) * |μ i| + (1 / 2 : ℝ) * ∑ k ∈ Finset.univ.erase i, |μ k| :=
            add_le_add_right (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (by norm_num : (0 : ℝ) ≤ 1 / 2)) _
    have hcard : (Finset.univ.erase i).card = d - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hsum_er : ∑ k ∈ Finset.univ.erase i, |μ k| ≤ ((d - 1 : ℕ) : ℝ) * Λ := by
      calc ∑ k ∈ Finset.univ.erase i, |μ k|
          ≤ ∑ _k ∈ Finset.univ.erase i, Λ := Finset.sum_le_sum fun k _ ↦ hμ_le k
        _ = ((d - 1 : ℕ) : ℝ) * Λ := by simp [Finset.sum_const, hcard, nsmul_eq_mul]
    have hd_pos : 1 ≤ d := Fin.pos i
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub hd_pos, Nat.cast_one]
    have hbd : (1 / 2 : ℝ) * Λ + (1 / 2 : ℝ) * (((d - 1 : ℕ) : ℝ) * Λ) =
        (1 / 2 : ℝ) * (d : ℝ) * Λ := by
      rw [hcast]; ring
    have hle_max : (1 / 2 : ℝ) * (d : ℝ) * Λ ≤ (1 / 2 : ℝ) * max 2 (d : ℝ) * Λ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right 2 (d : ℝ)) (by positivity)) hΛ_nn
    calc |μ i - (1 / 2 : ℝ) * ∑ k : Fin d, μ k|
        ≤ (1 / 2 : ℝ) * |μ i| + (1 / 2 : ℝ) * ∑ k ∈ Finset.univ.erase i, |μ k| := htri
      _ ≤ (1 / 2 : ℝ) * Λ + (1 / 2 : ℝ) * (((d - 1 : ℕ) : ℝ) * Λ) :=
          add_le_add (mul_le_mul_of_nonneg_left (hμ_le i) (by positivity))
            (mul_le_mul_of_nonneg_left hsum_er (by positivity))
      _ = (1 / 2 : ℝ) * (d : ℝ) * Λ := hbd
      _ ≤ (1 / 2 : ℝ) * max 2 (d : ℝ) * Λ := hle_max
  rw [hdiff]
  calc |∑ i : Fin d, (μ i - (1 / 2 : ℝ) * ∑ k : Fin d, μ k) * (c i) ^ 2|
      ≤ ∑ i : Fin d, |(μ i - (1 / 2 : ℝ) * ∑ k : Fin d, μ k) * (c i) ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin d, |μ i - (1 / 2 : ℝ) * ∑ k : Fin d, μ k| * (c i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg (c i))]
    _ ≤ ∑ i : Fin d, ((1 / 2 : ℝ) * max 2 (d : ℝ) * Λ) * (c i) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hcoef i) (sq_nonneg _)
    _ = (1 / 2 : ℝ) * max 2 (d : ℝ) * Λ * ‖w‖ ^ 2 := by
        rw [← Finset.mul_sum, ← hw_sq]

private lemma abs_strain_quad_le_frob {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (w : Ed(d)) :
    |dotProduct (WithLp.ofLp w) (A *ᵥ WithLp.ofLp w)| ≤
      Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2) * ‖w‖ ^ 2 := by
  have hdot : dotProduct (WithLp.ofLp w) (A *ᵥ WithLp.ofLp w) =
      ∑ p : Fin d × Fin d, A p.1 p.2 * (w p.1 * w p.2) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change w i * (A i j * w j) = A i j * (w i * w j)
    ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
    (fun p ↦ A p.1 p.2) (fun p ↦ w p.1 * w p.2)
  have hw4 : ∑ p : Fin d × Fin d, (w p.1 * w p.2) ^ 2 = (‖w‖ ^ 2) ^ 2 := by
    rw [Fintype.sum_prod_type, EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [hdot]
  have hsq : (∑ p : Fin d × Fin d, A p.1 p.2 * (w p.1 * w p.2)) ^ 2 ≤
      (Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2) * ‖w‖ ^ 2) ^ 2 := by
    have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hA_prod : ∑ p : Fin d × Fin d, (A p.1 p.2) ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 := Fintype.sum_prod_type _
    rw [mul_pow, Real.sq_sqrt hnn, ← hA_prod, ← hw4]
    exact hcs
  rw [← Real.sqrt_sq_eq_abs]
  calc Real.sqrt ((∑ p : Fin d × Fin d, A p.1 p.2 * (w p.1 * w p.2)) ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2) * ‖w‖ ^ 2) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2) * ‖w‖ ^ 2 :=
        Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))

private lemma continuous_vel_sub_sq_of_vp {d : ℕ} {L : ℝ}
    {f : ℝ → Ed(d) → Ed(d) → ℝ} {φ : ℝ → Ed(d) → ℝ} {I : Set ℝ}
    (vp : IsPeriodicVlasovPoissonOn d L f φ I) {s : ℝ} (hsI : s ∈ I)
    {u : Ed(d) → Ed(d)} (hu : Continuous u) :
    Continuous (fun x ↦ ∫ v : Ed(d), ‖v - u x‖ ^ 2 * f s x v) := by
  have hm_s := contDiff_moments_of_vp vp hsI
  have h_eq : (fun x ↦ ∫ v : Ed(d), ‖v - u x‖ ^ 2 * f s x v) =
      fun x ↦ (∑ i : Fin d, vlasovMomentumFlux d f s x i i) -
        2 * ⟪vlasovMomentumDensity d f s x, u x⟫ +
        ‖u x‖ ^ 2 * vlasovMacroscopicDensity d f s x := funext fun x ↦ by
    have hv := integrable_vel_of_vp vp hsI x
    have htr : ∑ i : Fin d, vlasovMomentumFlux d f s x i i =
        ∫ v : Ed(d), ‖v‖ ^ 2 * f s x v := by
      simp_rw [vlasovMomentumFlux_apply]
      rw [← integral_finsetSum Finset.univ fun i _ ↦ hv.2.2.2.2 i i]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      dsimp only
      rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
      refine congrArg (· * f s x v) (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [Real.norm_eq_abs, sq_abs, pow_two]
    have hJ_in : ∫ v : Ed(d), 2 * ⟪v, u x⟫ * f s x v =
        2 * ⟪vlasovMomentumDensity d f s x, u x⟫ := by
      let T_L : Ed(d) →L[ℝ] ℝ := innerSL ℝ (u x)
      have hrew : (fun v : Ed(d) ↦ 2 * ⟪v, u x⟫ * f s x v) =
          fun v ↦ 2 * T_L (f s x v • v) := funext fun v ↦ by
        simp only [T_L, innerSL_apply_apply, real_inner_smul_right, real_inner_comm (u x)]
        ring
      rw [hrew, integral_const_mul, T_L.integral_comp_comm hv.2.1]
      simp [T_L, real_inner_comm, vlasovMomentumDensity_apply]
    have h_id : (fun v : Ed(d) ↦ ‖v - u x‖ ^ 2 * f s x v) =
        fun v ↦ (‖v‖ ^ 2 * f s x v - 2 * ⟪v, u x⟫ * f s x v) +
          ‖u x‖ ^ 2 * f s x v := funext fun v ↦ by
      rw [norm_sub_sq_real]; ring
    have hI_2 : Integrable (fun v : Ed(d) ↦ 2 * ⟪v, u x⟫ * f s x v) := by
      have h' := ((innerSL ℝ (u x)).integrable_comp hv.2.1).const_mul 2
      refine h'.congr (Eventually.of_forall fun v ↦ ?_)
      simp only [innerSL_apply_apply, real_inner_smul_right, real_inner_comm (u x)]
      ring
    have ha := integral_add (f := fun v ↦ ‖v‖ ^ 2 * f s x v - 2 * ⟪v, u x⟫ * f s x v)
      (g := fun v ↦ ‖u x‖ ^ 2 * f s x v) (hv.2.2.1.sub hI_2) (hv.1.const_mul _)
    have hs_sub := integral_sub hv.2.2.1 hI_2
    rw [h_id, ha, hs_sub, integral_const_mul, ← htr, hJ_in, vlasovMacroscopicDensity_apply]
  rw [h_eq]
  exact (((continuous_finsetSum Finset.univ fun i _ ↦ (hm_s.2.2.1 i i).continuous).sub
    (continuous_const.mul (hm_s.2.1.continuous.inner hu))).add
    ((continuous_pow 2 |>.comp hu.norm).mul hm_s.1.continuous))

private lemma gronwall_modulatedEnergy_core {d : ℕ} {L : ℝ}
    {f : ℝ → Ed(d) → Ed(d) → ℝ} {φ : ℝ → Ed(d) → ℝ} {I : Set ℝ}
    (vp : IsPeriodicVlasovPoissonOn d L f φ I)
    {ρ_e : ℝ → Ed(d) → ℝ} {u_e : ℝ → Ed(d) → Ed(d)} {ψ_e : ℝ → Ed(d) → ℝ}
    (hep : IsPeriodicPressurelessEPOn d L ρ_e u_e ψ_e I)
    (hc0 : (L ^ d)⁻¹ * ∫ y in periodicBox d L, ρ_e 0 y = periodicBackgroundDensity d L (f 0))
    (hf_nn : ∀ s ∈ I, ∀ x v, 0 ≤ f s x v)
    {κ : ℝ → ℝ} (hκ_cont : ContinuousOn κ I)
    (hkin_bd : ∀ s ∈ I, ∀ x w : Ed(d),
      |dotProduct (WithLp.ofLp w) (strainMatrix d (u_e s) x *ᵥ WithLp.ofLp w)| ≤
        (1 / 2 : ℝ) * κ s * ‖w‖ ^ 2)
    (hel_bd : ∀ s ∈ I, ∀ x w : Ed(d),
      |dotProduct (WithLp.ofLp w) (strainMatrix d (u_e s) x *ᵥ WithLp.ofLp w) -
          (1 / 2 : ℝ) * spatialDiv d (u_e s) x * ‖w‖ ^ 2| ≤
        (1 / 2 : ℝ) * κ s * ‖w‖ ^ 2)
    {t : ℝ} (ht : t ∈ I) (ht0 : 0 ≤ t) :
    periodicModulatedEnergy d L f φ u_e ψ_e t ≤
      periodicModulatedEnergy d L f φ u_e ψ_e 0 * Real.exp (∫ s in (0 : ℝ)..t, κ s) := by
  have hK := isCompact_periodicBox d L
  have hsub_I : Icc (0 : ℝ) t ⊆ I := fun s hs ↦ vp.hI_conv.ordConnected.out vp.h0 ht hs
  have hH_cont : ContinuousOn (periodicModulatedEnergy d L f φ u_e ψ_e) (Icc 0 t) := by
    intro s hs
    exact (hasDerivWithinAt_periodicModulatedEnergy vp hep hc0 (hsub_I hs)).continuousWithinAt.mono
      hsub_I
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  · have h_int_deriv : ∀ s ∈ Ioo (0 : ℝ) t,
        HasDerivAt (periodicModulatedEnergy d L f φ u_e ψ_e)
          ((-∫ x in periodicBox d L, ∫ v : Ed(d),
              dotProduct (WithLp.ofLp (v - u_e s x))
                (strainMatrix d (u_e s) x *ᵥ WithLp.ofLp (v - u_e s x)) * f s x v) +
            ∫ x in periodicBox d L,
              (dotProduct (WithLp.ofLp ((-spatialGrad d (φ s) x) - (-spatialGrad d (ψ_e s) x)))
                (strainMatrix d (u_e s) x *ᵥ
                  WithLp.ofLp ((-spatialGrad d (φ s) x) - (-spatialGrad d (ψ_e s) x))) -
              (1 / 2 : ℝ) * spatialDiv d (u_e s) x *
                ‖(-spatialGrad d (φ s) x) - (-spatialGrad d (ψ_e s) x)‖ ^ 2)) s := by
      intro s hs
      have hsI : s ∈ I := hsub_I (Ioo_subset_Icc_self hs)
      have hnhds : I ∈ 𝓝 s :=
        mem_of_superset (Ioo_mem_nhds hs.1 hs.2) (Ioo_subset_Icc_self.trans hsub_I)
      exact (hasDerivWithinAt_periodicModulatedEnergy vp hep hc0 hsI).hasDerivAt hnhds
    have h_deriv_le : ∀ s ∈ Ioo (0 : ℝ) t,
        (-∫ x in periodicBox d L, ∫ v : Ed(d),
            dotProduct (WithLp.ofLp (v - u_e s x))
              (strainMatrix d (u_e s) x *ᵥ WithLp.ofLp (v - u_e s x)) * f s x v) +
          ∫ x in periodicBox d L,
            (dotProduct (WithLp.ofLp ((-spatialGrad d (φ s) x) - (-spatialGrad d (ψ_e s) x)))
              (strainMatrix d (u_e s) x *ᵥ
                WithLp.ofLp ((-spatialGrad d (φ s) x) - (-spatialGrad d (ψ_e s) x))) -
            (1 / 2 : ℝ) * spatialDiv d (u_e s) x *
              ‖(-spatialGrad d (φ s) x) - (-spatialGrad d (ψ_e s) x)‖ ^ 2) ≤
          κ s * periodicModulatedEnergy d L f φ u_e ψ_e s := by
      intro s hs
      have hsI : s ∈ I := hsub_I (Ioo_subset_Icc_self hs)
      have hu_s : ContDiff ℝ 1 (u_e s) := by
        rw [← contDiffOn_univ]
        exact hep.hu_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨hsI, mem_univ _⟩
      have hφ_s : ContDiff ℝ 2 (φ s) := by
        rw [← contDiffOn_univ]
        exact vp.hφ_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨hsI, mem_univ _⟩
      have hψ_s : ContDiff ℝ 2 (ψ_e s) := by
        rw [← contDiffOn_univ]
        exact hep.hψ_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨hsI, mem_univ _⟩
      have hkin_int : IntegrableOn (fun x ↦ ∫ v : Ed(d), ‖v - u_e s x‖ ^ 2 * f s x v)
          (periodicBox d L) :=
        (continuous_vel_sub_sq_of_vp vp hsI hu_s.continuous).continuousOn.integrableOn_compact hK
      have hcont_q : Continuous (fun x ↦ ∫ v : Ed(d),
          dotProduct (WithLp.ofLp (v - u_e s x))
            (strainMatrix d (u_e s) x *ᵥ WithLp.ofLp (v - u_e s x)) * f s x v) := by
        have hf_c : Continuous (fun p : ℝ × Ed(d) × Ed(d) ↦ f s p.2.1 p.2.2) :=
          (vp.hf_cd.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
            fun _ ↦ ⟨hsI, mem_univ _⟩).comp continuous_snd
        have hw_c : Continuous (fun p : ℝ × Ed(d) × Ed(d) ↦ p.2.2 - u_e s p.2.1) :=
          (continuous_snd.comp continuous_snd).sub
            (hu_s.continuous.comp (continuous_fst.comp continuous_snd))
        have hmat_c : Continuous (fun p : ℝ × Ed(d) × Ed(d) ↦
            strainMatrix d (u_e s) p.2.1) :=
          (continuous_matrix fun i j ↦ continuous_strainMatrix_entry hu_s i j).comp
            (continuous_fst.comp continuous_snd)
        have hdot_c : Continuous (fun p : ℝ × Ed(d) × Ed(d) ↦
            dotProduct (WithLp.ofLp (p.2.2 - u_e s p.2.1))
              (strainMatrix d (u_e s) p.2.1 *ᵥ WithLp.ofLp (p.2.2 - u_e s p.2.1))) :=
          continuous_finsetSum Finset.univ fun i _ ↦
            ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hw_c).mul
              (continuous_finsetSum Finset.univ fun j _ ↦
                ((hmat_c.matrix_elem i j).mul
                  ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hw_c)))
        have hg := continuousOn_integral_vel_of_compactSupport
          (g := fun _ x v ↦ dotProduct (WithLp.ofLp (v - u_e s x))
            (strainMatrix d (u_e s) x *ᵥ WithLp.ofLp (v - u_e s x)) * f s x v) convex_univ
          ((hdot_c.mul hf_c).continuousOn)
          (fun K _ _ ↦ by
            obtain ⟨R, hR, hRs⟩ := vp.hf_supp {s} (singleton_subset_iff.mpr hsI) isCompact_singleton
            exact ⟨R, hR, fun _ _ x v hv ↦ by simp [hRs s rfl x v hv]⟩)
        exact hg.comp_continuous ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)
          fun x ↦ ⟨mem_univ (0 : ℝ), mem_univ x⟩
      have hkin_quad_int : IntegrableOn (fun x ↦ ∫ v : Ed(d),
          dotProduct (WithLp.ofLp (v - u_e s x))
            (strainMatrix d (u_e s) x *ᵥ WithLp.ofLp (v - u_e s x)) * f s x v)
          (periodicBox d L) :=
        hcont_q.continuousOn.integrableOn_compact hK
      have hel_int : IntegrableOn (fun x ↦
          ‖(-spatialGrad d (φ s) x) - (-spatialGrad d (ψ_e s) x)‖ ^ 2) (periodicBox d L) :=
        ((((contDiff_spatialGrad hφ_s (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous.neg.sub
          (contDiff_spatialGrad hψ_s
            (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous.neg).norm).pow
          2).continuousOn.integrableOn_compact hK
      have hel_quad_int : IntegrableOn (fun x ↦
          dotProduct (WithLp.ofLp ((-spatialGrad d (φ s) x) - (-spatialGrad d (ψ_e s) x)))
            (strainMatrix d (u_e s) x *ᵥ
              WithLp.ofLp ((-spatialGrad d (φ s) x) - (-spatialGrad d (ψ_e s) x))) -
          (1 / 2 : ℝ) * spatialDiv d (u_e s) x *
            ‖(-spatialGrad d (φ s) x) - (-spatialGrad d (ψ_e s) x)‖ ^ 2) (periodicBox d L) := by
        have he_c : Continuous (fun x ↦ (-spatialGrad d (φ s) x) - (-spatialGrad d (ψ_e s) x)) :=
          (contDiff_spatialGrad hφ_s (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous.neg.sub
            (contDiff_spatialGrad hψ_s (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous.neg
        have hmat_c : Continuous (strainMatrix d (u_e s)) :=
          continuous_matrix fun i j ↦ continuous_strainMatrix_entry hu_s i j
        have hdot_c : Continuous (fun x ↦
            dotProduct (WithLp.ofLp ((-spatialGrad d (φ s) x) - (-spatialGrad d (ψ_e s) x)))
              (strainMatrix d (u_e s) x *ᵥ
                WithLp.ofLp ((-spatialGrad d (φ s) x) - (-spatialGrad d (ψ_e s) x)))) :=
          continuous_finsetSum Finset.univ fun i _ ↦
            ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp he_c).mul
              (continuous_finsetSum Finset.univ fun j _ ↦
                ((hmat_c.matrix_elem i j).mul
                  ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp he_c)))
        exact (hdot_c.sub ((continuous_const.mul (contDiff_spatialDiv hu_s
          (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous).mul
          (he_c.norm.pow 2))).continuousOn.integrableOn_compact hK
      have h1 : (-∫ x in periodicBox d L, ∫ v : Ed(d),
            dotProduct (WithLp.ofLp (v - u_e s x))
              (strainMatrix d (u_e s) x *ᵥ WithLp.ofLp (v - u_e s x)) * f s x v) ≤
          κ s * periodicKineticModulatedEnergy d L f u_e s := by
        rw [periodicKineticModulatedEnergy_apply, ← mul_assoc, mul_comm (κ s) (1 / 2 : ℝ),
          ← integral_const_mul]
        calc (-∫ x in periodicBox d L, ∫ v : Ed(d),
                dotProduct (WithLp.ofLp (v - u_e s x))
                  (strainMatrix d (u_e s) x *ᵥ WithLp.ofLp (v - u_e s x)) * f s x v)
            ≤ |∫ x in periodicBox d L, ∫ v : Ed(d),
                dotProduct (WithLp.ofLp (v - u_e s x))
                  (strainMatrix d (u_e s) x *ᵥ WithLp.ofLp (v - u_e s x)) * f s x v| :=
              neg_le_abs _
          _ ≤ ∫ x in periodicBox d L, |∫ v : Ed(d),
                dotProduct (WithLp.ofLp (v - u_e s x))
                  (strainMatrix d (u_e s) x *ᵥ WithLp.ofLp (v - u_e s x)) * f s x v| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ x in periodicBox d L,
                ((1 / 2 : ℝ) * κ s) * ∫ v : Ed(d), ‖v - u_e s x‖ ^ 2 * f s x v := by
              refine setIntegral_mono_on hkin_quad_int.abs (hkin_int.const_mul _)
                (measurableSet_periodicBox d L) fun x _ ↦ ?_
              rw [← integral_const_mul]
              refine abs_integral_le_integral_abs.trans ?_
              obtain ⟨R, _, hR⟩ :=
                vp.hf_supp {s} (singleton_subset_iff.mpr hsI) isCompact_singleton
              have hft : ContDiff ℝ 1 (fun p : Ed(d) × Ed(d) ↦ f s p.1 p.2) := by
                rw [← contDiffOn_univ]
                exact vp.hf_cd.comp (contDiffOn_const.prodMk contDiffOn_id)
                  fun _ _ ↦ ⟨hsI, mem_univ _⟩
              have hft_c : Continuous (f s x) :=
                hft.continuous.comp (continuous_const.prodMk continuous_id)
              have hi_lhs : Integrable (fun v : Ed(d) ↦
                  |dotProduct (WithLp.ofLp (v - u_e s x))
                    (strainMatrix d (u_e s) x *ᵥ WithLp.ofLp (v - u_e s x)) * f s x v|) :=
                integrable_of_compact_vel ((((continuous_finsetSum Finset.univ fun i _ ↦
                  ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
                    (continuous_id.sub continuous_const)).mul
                  (continuous_finsetSum Finset.univ fun j _ ↦
                    continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
                      (continuous_id.sub continuous_const)))).mul hft_c).abs)) R
                  fun v hv ↦ by simp [hR s rfl x v hv]
              have hi_rhs : Integrable (fun v : Ed(d) ↦ (1 / 2 : ℝ) * κ s *
                  (‖v - u_e s x‖ ^ 2 * f s x v)) :=
                integrable_of_compact_vel ((continuous_const.mul
                  (((continuous_id.sub continuous_const).norm.pow 2).mul hft_c))) R
                  fun v hv ↦ by simp [hR s rfl x v hv]
              refine integral_mono hi_lhs hi_rhs fun v ↦ ?_
              change |dotProduct (WithLp.ofLp (v - u_e s x))
                  (strainMatrix d (u_e s) x *ᵥ WithLp.ofLp (v - u_e s x)) * f s x v| ≤ _
              rw [abs_mul, abs_of_nonneg (hf_nn s hsI x v)]
              calc |dotProduct (WithLp.ofLp (v - u_e s x))
                      (strainMatrix d (u_e s) x *ᵥ WithLp.ofLp (v - u_e s x))| * f s x v
                  ≤ ((1 / 2 : ℝ) * κ s * ‖v - u_e s x‖ ^ 2) * f s x v :=
                    mul_le_mul_of_nonneg_right (hkin_bd s hsI x (v - u_e s x)) (hf_nn s hsI x v)
                _ = (1 / 2 : ℝ) * κ s * (‖v - u_e s x‖ ^ 2 * f s x v) := by ring
      have h2 : (∫ x in periodicBox d L,
            (dotProduct (WithLp.ofLp ((-spatialGrad d (φ s) x) - (-spatialGrad d (ψ_e s) x)))
              (strainMatrix d (u_e s) x *ᵥ
                WithLp.ofLp ((-spatialGrad d (φ s) x) - (-spatialGrad d (ψ_e s) x))) -
            (1 / 2 : ℝ) * spatialDiv d (u_e s) x *
              ‖(-spatialGrad d (φ s) x) - (-spatialGrad d (ψ_e s) x)‖ ^ 2)) ≤
          κ s * periodicElectricModulatedEnergy d L φ ψ_e s := by
        rw [periodicElectricModulatedEnergy_apply, ← mul_assoc, mul_comm (κ s) (1 / 2 : ℝ),
          ← integral_const_mul]
        calc (∫ x in periodicBox d L, _)
            ≤ |∫ x in periodicBox d L, _| := le_abs_self _
          _ ≤ ∫ x in periodicBox d L, |_| := abs_integral_le_integral_abs
          _ ≤ ∫ x in periodicBox d L, ((1 / 2 : ℝ) * κ s) *
                ‖(-spatialGrad d (φ s) x) - (-spatialGrad d (ψ_e s) x)‖ ^ 2 :=
              setIntegral_mono_on hel_quad_int.abs (hel_int.const_mul _)
                (measurableSet_periodicBox d L) fun x _ ↦
                  hel_bd s hsI x ((-spatialGrad d (φ s) x) - (-spatialGrad d (ψ_e s) x))
      rw [periodicModulatedEnergy_apply, mul_add]
      linarith
    have hκ_sub : ContinuousOn κ (Icc 0 t) := hκ_cont.mono hsub_I
    have hκ_int : IntegrableOn κ (Icc 0 t) := hκ_sub.integrableOn_Icc
    let K : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, κ τ
    have hK_cont : ContinuousOn K (Icc 0 t) := by
      have h := intervalIntegral.continuousOn_primitive_interval (μ := volume)
        (by rwa [uIcc_of_le ht_pos.le] : IntegrableOn κ (uIcc 0 t))
      rwa [uIcc_of_le ht_pos.le] at h
    have hK_deriv : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt K (κ s) s := fun s hs ↦ by
      have hsub_s : uIcc 0 s ⊆ Icc 0 t := by
        rw [uIcc_of_le hs.1.le]
        exact Icc_subset_Icc_right hs.2.le
      have hcont_s : ContinuousAt κ s :=
        (hκ_sub s (Ioo_subset_Icc_self hs)).continuousAt (Icc_mem_nhds hs.1 hs.2)
      have hmeas_s : StronglyMeasurableAtFilter κ (𝓝 s) volume := by
        have hm := hκ_sub.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc s
        rwa [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hs.1 hs.2)] at hm
      exact intervalIntegral.integral_hasDerivAt_right (hκ_int.mono_set hsub_s).intervalIntegrable
        hmeas_s hcont_s
    let Φ : ℝ → ℝ := fun s ↦ periodicModulatedEnergy d L f φ u_e ψ_e s * Real.exp (-K s)
    have hΦ_cont : ContinuousOn Φ (Icc 0 t) :=
      hH_cont.mul (Real.continuous_exp.comp_continuousOn hK_cont.neg)
    have hΦ_hd : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt Φ
        ((((-∫ x in periodicBox d L, ∫ v : Ed(d),
              dotProduct (WithLp.ofLp (v - u_e s x))
                (strainMatrix d (u_e s) x *ᵥ WithLp.ofLp (v - u_e s x)) * f s x v) +
            ∫ x in periodicBox d L,
              (dotProduct (WithLp.ofLp ((-spatialGrad d (φ s) x) - (-spatialGrad d (ψ_e s) x)))
                (strainMatrix d (u_e s) x *ᵥ
                  WithLp.ofLp ((-spatialGrad d (φ s) x) - (-spatialGrad d (ψ_e s) x))) -
              (1 / 2 : ℝ) * spatialDiv d (u_e s) x *
                ‖(-spatialGrad d (φ s) x) - (-spatialGrad d (ψ_e s) x)‖ ^ 2)) -
          κ s * periodicModulatedEnergy d L f φ u_e ψ_e s) * Real.exp (-K s)) s := fun s hs ↦
      ((h_int_deriv s hs).mul (hK_deriv s hs).neg.exp).congr_deriv
        (by simp only [Pi.neg_apply]; ring)
    have hΦ_diff : DifferentiableOn ℝ Φ (interior (Icc 0 t)) := by
      rw [interior_Icc]
      exact fun s hs ↦ (hΦ_hd s hs).differentiableAt.differentiableWithinAt
    have hΦ_np : ∀ s ∈ interior (Icc 0 t), deriv Φ s ≤ 0 := by
      rw [interior_Icc]
      intro s hs
      rw [(hΦ_hd s hs).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h_deriv_le s hs)) (Real.exp_pos _).le
    have hant := antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hΦ_cont hΦ_diff hΦ_np
      (left_mem_Icc.mpr ht_pos.le) (right_mem_Icc.mpr ht_pos.le) ht_pos.le
    dsimp only [Φ, K] at hant
    rw [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at hant
    have hmul := mul_le_mul_of_nonneg_right hant (Real.exp_pos (∫ s in (0 : ℝ)..t, κ s)).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul

/-- **Frobenius-norm Grönwall stability** ($d \le 4$): along a classical Vlasov–Poisson solution
`vp` and pressureless Euler–Poisson solution `hep` on `I`, if
$\kappa(s) \ge 2 \|d(u_e(s))\|_{L^\infty_x(\mathrm{HS})}$, then
$\mathcal{H}(t) \le \mathcal{H}(0) \exp(\int_0^t \kappa(s)\, ds)$ for $t \in I, t \ge 0$.
In particular, $\mathcal{H}(0) = 0 \implies \mathcal{H}(t) = 0$ (weak–strong uniqueness). -/
public theorem periodicModulatedEnergy_le_exp_frob {d : ℕ} (hd : d ≤ 4) {L : ℝ}
    {f : ℝ → Ed(d) → Ed(d) → ℝ} {φ : ℝ → Ed(d) → ℝ} {I : Set ℝ}
    (vp : IsPeriodicVlasovPoissonOn d L f φ I)
    {ρ_e : ℝ → Ed(d) → ℝ} {u_e : ℝ → Ed(d) → Ed(d)} {ψ_e : ℝ → Ed(d) → ℝ}
    (hep : IsPeriodicPressurelessEPOn d L ρ_e u_e ψ_e I)
    (hc0 : (L ^ d)⁻¹ * ∫ y in periodicBox d L, ρ_e 0 y = periodicBackgroundDensity d L (f 0))
    {κ : ℝ → ℝ} (hκ_cont : ContinuousOn κ I)
    (hκ_ge : ∀ s ∈ I, 2 * strainFrobSup d L (u_e s) ≤ κ s)
    {t : ℝ} (ht : t ∈ I) (ht0 : 0 ≤ t) :
    periodicModulatedEnergy d L f φ u_e ψ_e t ≤
      periodicModulatedEnergy d L f φ u_e ψ_e 0 * Real.exp (∫ s in (0 : ℝ)..t, κ s) := by
  have hu_cd : ∀ s ∈ I, ContDiff ℝ 1 (u_e s) := fun s hs ↦ by
    rw [← contDiffOn_univ]
    exact hep.hu_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨hs, mem_univ _⟩
  refine gronwall_modulatedEnergy_core vp hep hc0 vp.hf_nonneg hκ_cont ?_ ?_ ht ht0
  · intro s hs x w
    have h1 := abs_strain_quad_le_frob (strainMatrix d (u_e s) x) w
    have h2 := strainFrobNorm_le_strainFrobSup vp.hL (hep.hu_per s hs) (hu_cd s hs) x
    have h3 := hκ_ge s hs
    calc |dotProduct (WithLp.ofLp w) (strainMatrix d (u_e s) x *ᵥ WithLp.ofLp w)|
        ≤ strainFrobNorm d (u_e s) x * ‖w‖ ^ 2 := by simpa only [strainFrobNorm_apply] using h1
      _ ≤ strainFrobSup d L (u_e s) * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ ≤ ((1 / 2 : ℝ) * κ s) * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · intro s hs x w
    have h1 := abs_strain_quad_minus_half_div_le_frob hd (strainMatrix d (u_e s) x)
      (isHermitian_strainMatrix d (u_e s) x) w
    rw [trace_strainMatrix_eq_spatialDiv] at h1
    have h2 := strainFrobNorm_le_strainFrobSup vp.hL (hep.hu_per s hs) (hu_cd s hs) x
    have h3 := hκ_ge s hs
    calc |dotProduct (WithLp.ofLp w) (strainMatrix d (u_e s) x *ᵥ WithLp.ofLp w) -
            (1 / 2 : ℝ) * spatialDiv d (u_e s) x * ‖w‖ ^ 2|
        ≤ strainFrobNorm d (u_e s) x * ‖w‖ ^ 2 := by simpa only [strainFrobNorm_apply] using h1
      _ ≤ strainFrobSup d L (u_e s) * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ ≤ ((1 / 2 : ℝ) * κ s) * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- **Spectral/operator-norm Grönwall stability** (all dimensions $d$): along a classical
Vlasov–Poisson solution `vp` and pressureless Euler–Poisson solution `hep` on `I`, if
$\kappa(s) \ge \max(2, d) \|d(u_e(s))\|_{L^\infty_x(\mathrm{op})}$, then
$\mathcal{H}(t) \le \mathcal{H}(0) \exp(\int_0^t \kappa(s)\, ds)$ for $t \in I, t \ge 0$.
Notice that for $d \le 2$ the factor is $2$, whereas for $d \ge 3$ the sharp factor is $d$. -/
public theorem periodicModulatedEnergy_le_exp_opNorm {d : ℕ} {L : ℝ}
    {f : ℝ → Ed(d) → Ed(d) → ℝ} {φ : ℝ → Ed(d) → ℝ} {I : Set ℝ}
    (vp : IsPeriodicVlasovPoissonOn d L f φ I)
    {ρ_e : ℝ → Ed(d) → ℝ} {u_e : ℝ → Ed(d) → Ed(d)} {ψ_e : ℝ → Ed(d) → ℝ}
    (hep : IsPeriodicPressurelessEPOn d L ρ_e u_e ψ_e I)
    (hc0 : (L ^ d)⁻¹ * ∫ y in periodicBox d L, ρ_e 0 y = periodicBackgroundDensity d L (f 0))
    {κ : ℝ → ℝ} (hκ_cont : ContinuousOn κ I)
    (hκ_ge : ∀ s ∈ I, (max 2 (d : ℝ)) * strainOpSup d L (u_e s) ≤ κ s)
    {t : ℝ} (ht : t ∈ I) (ht0 : 0 ≤ t) :
    periodicModulatedEnergy d L f φ u_e ψ_e t ≤
      periodicModulatedEnergy d L f φ u_e ψ_e 0 * Real.exp (∫ s in (0 : ℝ)..t, κ s) := by
  have hu_cd : ∀ s ∈ I, ContDiff ℝ 1 (u_e s) := fun s hs ↦ by
    rw [← contDiffOn_univ]
    exact hep.hu_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨hs, mem_univ _⟩
  refine gronwall_modulatedEnergy_core vp hep hc0 vp.hf_nonneg hκ_cont ?_ ?_ ht ht0
  · intro s hs x w
    have h1 := abs_dotProduct_strainMatrix_le_opNorm d (u_e s) x w
    have h2 := strainOpNorm_le_strainOpSup vp.hL (hep.hu_per s hs) (hu_cd s hs) x
    have h3 := hκ_ge s hs
    have hm2 : 2 * strainOpSup d L (u_e s) ≤ κ s := by
      have hsup : 0 ≤ strainOpSup d L (u_e s) :=
        (strainOpNorm_nonneg d (u_e s) x).trans h2
      calc 2 * strainOpSup d L (u_e s)
          ≤ max 2 (d : ℝ) * strainOpSup d L (u_e s) :=
            mul_le_mul_of_nonneg_right (le_max_left 2 (d : ℝ)) hsup
        _ ≤ κ s := h3
    calc |dotProduct (WithLp.ofLp w) (strainMatrix d (u_e s) x *ᵥ WithLp.ofLp w)|
        ≤ strainOpNorm d (u_e s) x * ‖w‖ ^ 2 := h1
      _ ≤ strainOpSup d L (u_e s) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ ≤ ((1 / 2 : ℝ) * κ s) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · intro s hs x w
    have h1 := abs_strain_quad_minus_half_div_le_opNorm (strainMatrix d (u_e s) x)
      (isHermitian_strainMatrix d (u_e s) x) w
    rw [trace_strainMatrix_eq_spatialDiv, ← strainOpNorm_apply] at h1
    have h2 := strainOpNorm_le_strainOpSup vp.hL (hep.hu_per s hs) (hu_cd s hs) x
    have h3 := hκ_ge s hs
    have hmax : (0 : ℝ) ≤ max 2 (d : ℝ) := le_trans zero_le_two (le_max_left 2 (d : ℝ))
    calc |dotProduct (WithLp.ofLp w) (strainMatrix d (u_e s) x *ᵥ WithLp.ofLp w) -
            (1 / 2 : ℝ) * spatialDiv d (u_e s) x * ‖w‖ ^ 2|
        ≤ (1 / 2 : ℝ) * max 2 (d : ℝ) * strainOpNorm d (u_e s) x * ‖w‖ ^ 2 := h1
      _ ≤ (1 / 2 : ℝ) * max 2 (d : ℝ) * strainOpSup d L (u_e s) * ‖w‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ ((1 / 2 : ℝ) * κ s) * ‖w‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          linarith

end GronwallStability

/-! ### 2. 3D Sharpness and Explicit Smooth Periodic Examples -/

section SharpnessAndWitnesses

/-- **3D sharpness of the operator-norm Grönwall constant**: for $A = \mathrm{diag}(-1, 1, 1)$
with $\|A\|_{\mathrm{op}} = 1$ and $\mathrm{tr}(A) = 1$, and $w = (1, 0, 0)$,
$|w^\top A w - \frac{1}{2} \mathrm{tr}(A) \|w\|^2| = \frac{3}{2} \|w\|^2 > \|A\|_{\mathrm{op}}
\|w\|^2$, so the operator-norm prefactor $d = 3$ cannot be reduced to $2$ in dimension $d = 3$. -/
public theorem strainQuad_minus_half_div_witness_3d :
    let u : Ed(3) → Ed(3) := fun x ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm
      (fun i ↦ if i = 0 then -x i else x i)
    let w : Ed(3) := EuclideanSpace.single 0 (1 : ℝ)
    strainOpNorm 3 u 0 = 1 ∧
      -(dotProduct (WithLp.ofLp w) (strainMatrix 3 u 0 *ᵥ WithLp.ofLp w) -
          (1 / 2 : ℝ) * spatialDiv 3 u 0 * ‖w‖ ^ 2) =
        (3 / 2 : ℝ) * ‖w‖ ^ 2 := by
  intro u w
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun i : Fin 3 ↦ if i = 0 then -1 else 1
  let L : Ed(3) →L[ℝ] Ed(3) := (Matrix.toEuclideanLin M).toContinuousLinearMap
  have hu_eq : u = L := funext fun x ↦ by
    ext i
    simp [u, L, M, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hu_da : ∀ x, fderiv ℝ u x = L := fun x ↦ by
    rw [hu_eq]
    exact L.hasFDerivAt.fderiv
  have hdiag : ∀ i j : Fin 3, strainMatrix 3 u 0 i j =
      if i = j then (if i = 0 then (-1 : ℝ) else 1) else 0 := fun i j ↦ by
    simp only [strainMatrix_apply]
    have hci : (fun y ↦ u y i) = (EuclideanSpace.proj (𝕜 := ℝ) i).comp L := by rw [hu_eq]; rfl
    have hcj : (fun y ↦ u y j) = (EuclideanSpace.proj (𝕜 := ℝ) j).comp L := by rw [hu_eq]; rfl
    rw [hci, hcj, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      L, Matrix.toLpLin_apply, PiLp.proj_apply]
    fin_cases i <;> fin_cases j <;> simp [M] <;> norm_num
  have hOp : strainOpNorm 3 u 0 = 1 := by
    rw [strainOpNorm_apply]
    let T := (Matrix.toEuclideanLin (strainMatrix 3 u 0)).toContinuousLinearMap
    have hT_norm_le : ‖T‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hTi : T v i = (if i = 0 then (-1 : ℝ) else 1) * v i := by
        change (Matrix.toEuclideanLin (strainMatrix 3 u 0) v) i = _
        rw [Matrix.toLpLin_apply]
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single i]
        · have hd : strainMatrix 3 u 0 i i = if i = 0 then (-1 : ℝ) else 1 := by
            simpa using hdiag i i
          rw [hd]
        · intro j _ hji
          have hd : strainMatrix 3 u 0 i j = 0 := by
            simpa [hji.symm] using hdiag i j
          rw [hd, zero_mul]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      rw [hTi, Real.norm_eq_abs, Real.norm_eq_abs]
      fin_cases i <;> simp
    have hw_norm : ‖w‖ = 1 := by simp [w]
    have hTw : T w = -w := by
      ext i
      change (Matrix.toEuclideanLin (strainMatrix 3 u 0) w) i = (-w) i
      rw [Matrix.toLpLin_apply]
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single (0 : Fin 3)]
      · rw [hdiag i 0]
        fin_cases i <;> simp [w]
      · intro j _ hj0
        simp [w, hj0]
      · intro hnot; exact absurd (Finset.mem_univ (0 : Fin 3)) hnot
    have hT_ge : 1 ≤ ‖T‖ := by
      have hle := T.le_opNorm w
      rw [hTw, norm_neg, hw_norm, mul_one] at hle
      exact hle
    exact le_antisymm hT_norm_le hT_ge
  refine ⟨hOp, ?_⟩
  have hdiv : spatialDiv 3 u 0 = 1 := by
    rw [← trace_strainMatrix_eq_spatialDiv, Matrix.trace]
    simp only [Matrix.diag_apply, hdiag, ite_true, Fin.sum_univ_three]
    norm_num
  have hquad : dotProduct (WithLp.ofLp w) (strainMatrix 3 u 0 *ᵥ WithLp.ofLp w) = -1 := by
    have hu_d : DifferentiableAt ℝ u 0 := by rw [hu_eq]; exact L.differentiableAt
    rw [dotProduct_strainMatrix_mulVec hu_d w, hu_da 0]
    simp only [w, L, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    simp [M]
  have hw_sq : ‖w‖ ^ 2 = 1 := by simp [w]
  rw [hquad, hdiv, hw_sq]
  norm_num

/-- Explicit $2\pi$-periodic smooth Vlasov–Poisson and pressureless Euler–Poisson pair on $I =
\mathbb{R}$: a spatially uniform Vlasov beam $f(t, x, v) = m^{-1} \beta(v - 2)$ with mean velocity
$u = 2$ and density $\rho = 1$, compared against a pressureless Euler–Poisson solution with
$\rho_e = 1$, velocity $u_e = 1$, and potential $\psi_e = 0$. Both solutions satisfy all
periodicity, regularity, Poisson, and PDE conditions identically with strictly positive modulated
energy $\mathcal{H}(0) > 0$ and satisfy the modulated-energy Grönwall bound with $\kappa = 0$. -/
public theorem periodicModulatedEnergy_nontrivial_witness_1d :
    let β : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let L : ℝ := 2 * Real.pi
    let m : ℝ := ∫ v : ℝ, β v
    let f : ℝ → Ed(1) → Ed(1) → ℝ := fun _ _ v ↦ (1 / m) * β (v 0 - 2)
    let φ : ℝ → Ed(1) → ℝ := fun _ _ ↦ 0
    let ρ_e : ℝ → Ed(1) → ℝ := fun _ _ ↦ 1
    let u_e : ℝ → Ed(1) → Ed(1) := fun _ _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    let ψ_e : ℝ → Ed(1) → ℝ := fun _ _ ↦ 0
    ∃ (_vp : IsPeriodicVlasovPoissonOn 1 L f φ univ)
      (_hep : IsPeriodicPressurelessEPOn 1 L ρ_e u_e ψ_e univ),
      0 < periodicModulatedEnergy 1 L f φ u_e ψ_e 0 ∧
        (∀ t ≥ 0, periodicModulatedEnergy 1 L f φ u_e ψ_e t ≤
          periodicModulatedEnergy 1 L f φ u_e ψ_e 0 * Real.exp (∫ _s in (0 : ℝ)..t, 0)) := by
  intro β L m f φ ρ_e u_e ψ_e
  have hL : 0 < L := by positivity
  have hm_pos : 0 < m := β.integral_pos
  have hf_cd :
      ContDiffOn ℝ 1 (fun p : ℝ × Ed(1) × Ed(1) ↦ f p.1 p.2.1 p.2.2) (univ ×ˢ univ) := by
    rw [univ_prod_univ, contDiffOn_univ]
    have hmap : ContDiff ℝ 1 (fun p : ℝ × Ed(1) × Ed(1) ↦ p.2.2 0 - 2) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp
        (contDiff_snd.comp contDiff_snd)).sub contDiff_const
    exact contDiff_const.mul ((β.contDiff (n := 1)).comp hmap)
  have hf_diff : ∀ t ∈ (univ : Set ℝ), ∀ x v,
      DifferentiableAt ℝ (fun p : ℝ × Ed(1) × Ed(1) ↦ f p.1 p.2.1 p.2.2) (t, x, v) :=
    fun t _ x v ↦ (contDiffOn_univ.mp (by rwa [univ_prod_univ] at hf_cd)).differentiable
      one_ne_zero (t, x, v)
  have hf_supp : ∀ K ⊆ (univ : Set ℝ), IsCompact K →
      ∃ R > 0, ∀ t ∈ K, ∀ x v : Ed(1), R ≤ ‖v‖ → f t x v = 0 := fun _ _ _ ↦ by
    refine ⟨4, by norm_num, fun _ _ _ v hv ↦ ?_⟩
    have hv0 : 2 ≤ ‖v 0 - 2‖ := by
      have h1d : ‖v‖ = |v 0| := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
        simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
      have habs : 4 ≤ |v 0| := h1d ▸ hv
      rw [Real.norm_eq_abs]
      rcases le_or_gt 0 (v 0) with hpos | hneg
      · rw [abs_of_nonneg hpos] at habs
        rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_neg hneg] at habs
        rw [abs_of_neg (by linarith)]; linarith
    have hzero : β (v 0 - 2) = 0 := by
      by_contra hne
      have hmem : v 0 - 2 ∈ ball (0 : ℝ) 2 := β.support_eq.symm ▸ Function.mem_support.mpr hne
      rw [mem_ball_zero_iff] at hmem
      linarith
    change (1 / m) * β (v 0 - 2) = 0
    rw [hzero, mul_zero]
  have hρ_eq : ∀ t x, vlasovMacroscopicDensity 1 f t x = 1 := fun t x ↦ by
    rw [vlasovMacroscopicDensity_apply]
    let eL : Ed(1) ≃ₗᵢ[ℝ] ℝ :=
      { toLinearEquiv := (EuclideanSpace.equiv (Fin 1) ℝ).toLinearEquiv.trans
          (LinearEquiv.funUnique (Fin 1) ℝ ℝ)
        norm_map' := fun v ↦ by
          simp only [LinearEquiv.trans_apply, LinearEquiv.funUnique_apply, Fin.default_eq_zero,
            Real.norm_eq_abs]
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
          change |v 0| = Real.sqrt (‖v 0‖ ^ 2)
          rw [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs] }
    have hmp : MeasurePreserving eL volume volume := eL.measurePreserving
    have hid : ∫ v : Ed(1), (1 / m) * β (v 0 - 2) = ∫ y : ℝ, (1 / m) * β (y - 2) :=
      hmp.integral_comp eL.toHomeomorph.measurableEmbedding (fun y : ℝ ↦ (1 / m) * β (y - 2))
    have hshift : ∫ y : ℝ, (1 / m) * β (y - 2) = ∫ y : ℝ, (1 / m) * β y := by
      rw [integral_sub_right_eq_self (fun y : ℝ ↦ (1 / m) * β y) 2]
    change ∫ v : Ed(1), (1 / m) * β (v 0 - 2) = 1
    rw [hid, hshift, integral_const_mul]
    exact one_div_mul_cancel hm_pos.ne'
  have hbg : periodicBackgroundDensity 1 L (f 0) = 1 := by
    rw [periodicBackgroundDensity_apply]
    have hcon : ∫ x in periodicBox 1 L, (∫ v : Ed(1), f 0 x v) =
        ∫ _x in periodicBox 1 L, (1 : ℝ) :=
      setIntegral_congr_fun (measurableSet_periodicBox 1 L) fun x _ ↦ hρ_eq 0 x
    rw [hcon, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      volume_periodicBox hL.le, pow_one, ENNReal.toReal_ofReal hL.le]
    exact inv_mul_cancel₀ hL.ne'
  have hvp : IsPeriodicVlasovPoissonOn 1 L f φ univ :=
    { hL := hL
      h0 := mem_univ 0
      hI_conv := convex_univ
      hf_cd := hf_cd
      hf_diff := hf_diff
      hf_nonneg := fun _ _ _ _ ↦ mul_nonneg (one_div_nonneg.mpr hm_pos.le) β.nonneg
      hf_per := fun _ _ _ _ _ ↦ rfl
      hf_supp := hf_supp
      hφ_cd := contDiffOn_const
      hφ_diff := fun _ _ _ ↦ differentiableAt_const 0
      hφ_per := fun _ _ _ _ ↦ rfl
      h_vlasov := fun t _ x v ↦ by
        have hdt : deriv (fun s ↦ f s x v) t = 0 := deriv_const t _
        have hdx : fderiv ℝ (fun y ↦ f t y v) x = 0 := fderiv_const_apply _
        have hdvφ : spatialGrad 1 (φ t) x = 0 := by
          ext i; simp [φ, spatialGrad_apply]
        simp [vlasovTransportEval_apply, hdt, hdx, hdvφ]
      h_poisson := fun t _ x ↦ by
        have hlap : spatialLaplacian 1 (φ t) x = 0 := by
          simp [φ, spatialLaplacian_apply]
        rw [hlap, neg_zero, hρ_eq t x, hbg, sub_self] }
  have hhep : IsPeriodicPressurelessEPOn 1 L ρ_e u_e ψ_e univ :=
    { hL := hL
      h0 := mem_univ 0
      hI_conv := convex_univ
      hρ_cd := contDiffOn_const
      hρ_diff := fun _ _ _ ↦ differentiableAt_const 1
      hρ_nonneg := fun _ _ _ ↦ zero_le_one
      hρ_per := fun _ _ _ _ ↦ rfl
      hu_cd := contDiffOn_const
      hu_diff := fun _ _ _ ↦ differentiableAt_const _
      hu_per := fun _ _ _ _ ↦ rfl
      hψ_cd := contDiffOn_const
      hψ_diff := fun _ _ _ ↦ differentiableAt_const 0
      hψ_per := fun _ _ _ _ ↦ rfl
      h_cont := fun t _ x ↦ by
        have hdt : deriv (fun s ↦ ρ_e s x) t = 0 := deriv_const t 1
        have hdiv : spatialDiv 1 (fun y ↦ ρ_e t y • u_e t y) x = 0 := by
          simp [ρ_e, u_e, spatialDiv_apply]
        rw [hdt, hdiv, add_zero]
      h_mom := fun t _ x i ↦ by
        have hdt : deriv (fun s ↦ u_e s x i) t = 0 := deriv_const t _
        have hdx : fderiv ℝ (fun y ↦ u_e t y i) x = 0 := fderiv_const_apply _
        have hgrad : spatialGrad 1 (ψ_e t) x i = 0 := by
          simp [ψ_e, spatialGrad_apply]
        rw [hdt, hdx, hgrad]
        simp
      h_poisson := fun t _ x ↦ by
        have hlap : spatialLaplacian 1 (ψ_e t) x = 0 := by
          simp [ψ_e, spatialLaplacian_apply]
        have hbox : (L ^ 1)⁻¹ * ∫ _y in periodicBox 1 L, (1 : ℝ) = 1 := by
          rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
            volume_periodicBox hL.le, pow_one, ENNReal.toReal_ofReal hL.le]
          exact inv_mul_cancel₀ hL.ne'
        rw [hlap, neg_zero]
        exact (sub_eq_zero.mpr hbox.symm).symm }
  have hce : (L ^ 1)⁻¹ * ∫ y in periodicBox 1 L, ρ_e 0 y = periodicBackgroundDensity 1 L (f 0) := by
    rw [hbg, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      volume_periodicBox hL.le, pow_one, ENNReal.toReal_ofReal hL.le]
    exact inv_mul_cancel₀ hL.ne'
  have hH_pos : 0 < periodicModulatedEnergy 1 L f φ u_e ψ_e 0 := by
    rw [periodicModulatedEnergy_apply, periodicElectricModulatedEnergy_apply]
    have h_el0 : (1 / 2 : ℝ) * ∫ x in periodicBox 1 L,
        ‖(-spatialGrad 1 (φ 0) x) - (-spatialGrad 1 (ψ_e 0) x)‖ ^ 2 = 0 := by
      have heq : ∀ x, ‖(-spatialGrad 1 (φ 0) x) - (-spatialGrad 1 (ψ_e 0) x)‖ ^ 2 = 0 :=
        fun x ↦ by
          have h1 : spatialGrad 1 (φ 0) x = 0 := by ext i; simp [φ, spatialGrad_apply]
          rw [h1]; simp
      have hcon : ∫ x in periodicBox 1 L,
          ‖(-spatialGrad 1 (φ 0) x) - (-spatialGrad 1 (ψ_e 0) x)‖ ^ 2 =
          ∫ _x in periodicBox 1 L, (0 : ℝ) :=
        setIntegral_congr_fun (measurableSet_periodicBox 1 L) fun x _ ↦ heq x
      rw [hcon, integral_zero, mul_zero]
    rw [h_el0, add_zero, periodicKineticModulatedEnergy_apply]
    have hv_in : ∀ x, (1 / m) ≤ ∫ v : Ed(1), ‖v - u_e 0 x‖ ^ 2 * f 0 x v := fun x ↦ by
      have hf_nn : ∀ v, 0 ≤ ‖v - u_e 0 x‖ ^ 2 * f 0 x v := fun v ↦
        mul_nonneg (sq_nonneg _) (mul_nonneg (one_div_nonneg.mpr hm_pos.le) β.nonneg)
      have hv_int : Integrable (fun v : Ed(1) ↦ ‖v - u_e 0 x‖ ^ 2 * f 0 x v) := by
        have hv0 := integrable_vel_of_vp hvp (mem_univ 0) x
        have hcon : (fun v : Ed(1) ↦ ‖v - u_e 0 x‖ ^ 2 * f 0 x v) =
            fun v ↦ ‖v‖ ^ 2 * f 0 x v - 2 * ⟪f 0 x v • v, u_e 0 x⟫ +
              ‖u_e 0 x‖ ^ 2 * f 0 x v := funext fun v ↦ by
          simp [norm_sub_sq_real, inner_smul_left]; ring
        rw [hcon]
        have h1 : Integrable (fun v : Ed(1) ↦ 2 * ⟪f 0 x v • v, u_e 0 x⟫) := by
          have h' := (innerSL ℝ (u_e 0 x)).integrable_comp hv0.2.1
          have heq : (fun v : Ed(1) ↦ 2 * ⟪f 0 x v • v, u_e 0 x⟫) =
              fun v ↦ 2 * (innerSL ℝ (u_e 0 x)) (f 0 x v • v) := funext fun v ↦ by
            simp only [innerSL_apply_apply]
            rw [real_inner_comm]
          rw [heq]
          exact h'.const_mul 2
        exact (hv0.2.2.1.sub h1).add ((hv0.1.const_mul (‖u_e 0 x‖ ^ 2)).congr
          (Eventually.of_forall fun _ ↦ rfl))
      let S : Set (Ed(1)) := {v | v 0 ∈ Icc (2 : ℝ) 3}
      have hS_meas : MeasurableSet S :=
        measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
      have hsub : ∫ v in S, ‖v - u_e 0 x‖ ^ 2 * f 0 x v ≤
          ∫ v : Ed(1), ‖v - u_e 0 x‖ ^ 2 * f 0 x v :=
        setIntegral_le_integral hv_int (Eventually.of_forall hf_nn)
      have hS_lb : (1 / m) ≤ ∫ v in S, ‖v - u_e 0 x‖ ^ 2 * f 0 x v := by
        let eL : Ed(1) ≃ₗᵢ[ℝ] ℝ :=
          { toLinearEquiv := (EuclideanSpace.equiv (Fin 1) ℝ).toLinearEquiv.trans
              (LinearEquiv.funUnique (Fin 1) ℝ ℝ)
            norm_map' := fun v ↦ by
              simp only [LinearEquiv.trans_apply, LinearEquiv.funUnique_apply, Fin.default_eq_zero,
                Real.norm_eq_abs]
              rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
              change |v 0| = Real.sqrt (‖v 0‖ ^ 2)
              rw [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs] }
        have hmp : MeasurePreserving eL volume volume := eL.measurePreserving
        have he_pre : eL ⁻¹' Icc (2 : ℝ) 3 = S := by ext v; rfl
        have h_eq_set : ∫ _v in S, (1 / m : ℝ) ≤ ∫ v in S, ‖v - u_e 0 x‖ ^ 2 * f 0 x v := by
          refine setIntegral_mono_on (integrableOn_const (hs := by
            rw [← he_pre, hmp.measure_preimage measurableSet_Icc.nullMeasurableSet]
            simp [Real.volume_Icc])) (hv_int.integrableOn) hS_meas fun v hv ↦ ?_
          have hv23 : 2 ≤ v 0 ∧ v 0 ≤ 3 := hv
          have hmem_cb : v 0 - 2 ∈ closedBall (0 : ℝ) 1 := by
            rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
            linarith
          have hβ1 : β (v 0 - 2) = 1 := β.one_of_mem_closedBall hmem_cb
          have hnorm_ge : 1 ≤ ‖v - u_e 0 x‖ := by
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
            have hsub0 : (v - u_e 0 x).ofLp 0 = v.ofLp 0 - 1 := by simp [u_e]
            change 1 ≤ Real.sqrt (‖(v - u_e 0 x).ofLp 0‖ ^ 2)
            rw [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, hsub0,
              abs_of_nonneg (by linarith [hv23.1])]
            linarith [hv23.1]
          have hsq : 1 ≤ ‖v - u_e 0 x‖ ^ 2 := by nlinarith
          have hf_eq : f 0 x v = 1 / m := by
            change (1 / m) * β (v 0 - 2) = 1 / m
            rw [hβ1, mul_one]
          rw [hf_eq]
          exact le_mul_of_one_le_left (one_div_nonneg.mpr hm_pos.le) hsq
        have h_val : ∫ _v in S, (1 / m : ℝ) = 1 / m := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, ← he_pre,
            hmp.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
          rw [show (3 : ℝ) - 2 = 1 by norm_num, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
        exact h_val ▸ h_eq_set
      exact hS_lb.trans hsub
    have hbox_lb : (1 / 2 : ℝ) * ∫ _x in periodicBox 1 L, (1 / m : ℝ) ≤
        (1 / 2 : ℝ) * ∫ x in periodicBox 1 L, ∫ v : Ed(1), ‖v - u_e 0 x‖ ^ 2 * f 0 x v := by
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_on ?_ ?_ (measurableSet_periodicBox 1 L)
        fun x _ ↦ hv_in x) (by positivity)
      · exact integrableOn_const (hs := (measure_periodicBox_lt_top 1 L).ne)
      · exact (continuous_vel_sub_sq_of_vp hvp (mem_univ 0)
          continuous_const).continuousOn.integrableOn_compact (isCompact_periodicBox 1 L)
    have hval_pos : 0 < (1 / 2 : ℝ) * ∫ _x in periodicBox 1 L, (1 / m : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_periodicBox hL.le, pow_one,
        ENNReal.toReal_ofReal hL.le]
      positivity
    exact lt_of_lt_of_le hval_pos hbox_lb
  refine ⟨hvp, hhep, hH_pos, fun t ht ↦ ?_⟩
  exact periodicModulatedEnergy_le_exp_frob (d := 1) (by omega) hvp hhep hce (κ := fun _ ↦ 0)
    continuousOn_const (fun s _ ↦ by
      have hst : strainFrobSup 1 L (u_e s) = 0 := by
        have hzero : ∀ x, strainFrobNorm 1 (u_e s) x = 0 := fun x ↦ by
          simp [strainFrobNorm_apply, strainMatrix_apply, u_e]
        rw [strainFrobSup_apply]
        have him : strainFrobNorm 1 (u_e s) '' periodicBox 1 L = {0} := by
          ext y
          simp only [Set.mem_image, Set.mem_singleton_iff]
          constructor
          · rintro ⟨x, _, rfl⟩; exact hzero x
          · intro hy; exact ⟨0, zero_mem_periodicBox hL.le, hy ▸ hzero 0⟩
        rw [him, csSup_singleton]
      rw [hst]; norm_num) (mem_univ t) ht

end SharpnessAndWitnesses

end KineticTransport
