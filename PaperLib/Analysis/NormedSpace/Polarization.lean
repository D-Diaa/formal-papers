/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Normed.Module.BanachMazur

import PaperLib.Analysis.BanachLocalTheory.Dvoretzky
import PaperLib.Geometry.Convex.Plank.BanachPlank
import PaperLib.Geometry.Convex.Plank.RealHilbertZone
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.InnerProductSpace.JohnEllipsoid

/-!
# Linear Polarization Constants and Real Polarization Problems

Linear polarization constants $c_n(X)$ and asymptotic constants $c(X)$ of normed spaces in
`ℝ≥0∞`, Ball's universal real Banach bound $c_n(X) \le n^n$ (sharp on $\ell_1^n$),
Banach–Mazur transfer and Euclidean bounds $c_n(\ell_2^n) \le c_n(X) \le n^{n/2} c_n(\ell_2^n)$
(together with infinite-dimensional divergence $c(X) = \top$), the real Hilbert polarization
conjecture and its inverse-square strengthening, Zhao's $\sin(\pi/(2n))^n$ bound, and concrete
witnesses, proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.NormedSpace.polarizationConst`: the `n`-th linear polarization constant `c_n(X)` in
  `ℝ≥0∞`.
* `PaperLib.NormedSpace.asymptoticPolarizationConst`: the asymptotic linear polarization constant
  `c(X) = limsup_{n → ∞} c_n(X)^{1/n}` in `ℝ≥0∞`.
* `PaperLib.InnerProductSpace.RealPolarizationConjectureAt`,
  `PaperLib.InnerProductSpace.RealPolarizationConjecture`: the `n`-th and global real Hilbert
  polarization conjectures.
* `PaperLib.InnerProductSpace.InverseSquarePolarizationConjectureAt`,
  `PaperLib.InnerProductSpace.InverseSquarePolarizationConjecture`: the `n`-th and global
  inverse-square real polarization conjectures.

## Main results

* `PaperLib.NormedSpace.polarizationConst_zero`,
  `PaperLib.NormedSpace.polarizationConst_eq_zero_of_subsingleton`,
  `PaperLib.NormedSpace.asymptoticPolarizationConst_eq_zero_of_subsingleton`,
  `PaperLib.NormedSpace.one_le_polarizationConst`,
  `PaperLib.NormedSpace.one_le_asymptoticPolarizationConst`,
  `PaperLib.NormedSpace.inv_polarizationConst_eq_iInf_iSup`,
  `PaperLib.LinearIsometryEquiv.polarizationConst_congr`: foundational bounds, unit-sphere
  characterization, and isometric invariance.
* `PaperLib.NormedSpace.polarizationConst_real_le_pow`,
  `PaperLib.NormedSpace.polarizationConst_real_ne_top`,
  `PaperLib.NormedSpace.polarizationConst_piLp_one`: Ball's universal real Banach bound
  `c_n(X) ≤ n ^ n` and sharpness on $\ell_1^n$.
* `PaperLib.NormedSpace.polarizationConst_le_iSup_finiteDimensional`,
  `PaperLib.InnerProductSpace.polarizationConst_submodule_le`,
  `PaperLib.InnerProductSpace.polarizationConst_eq_iSup_finiteDimensional`,
  `PaperLib.NormedSpace.polarizationConst_le_of_continuousLinearEquiv`,
  `PaperLib.NormedSpace.polarizationConst_le_banachMazurDist_mul`,
  `PaperLib.NormedSpace.polarizationConst_euclidean_le_of_not_finiteDimensional`,
  `PaperLib.NormedSpace.polarizationConst_le_rpow_mul_euclidean`: subspace reduction,
  Banach–Mazur transfer, Dvoretzky's lower bound, and John's ellipsoid upper comparison.
* `PaperLib.InnerProductSpace.exists_unit_sin_pi_div_two_mul_pow_le_prod_abs_inner`,
  `PaperLib.InnerProductSpace.realPolarizationConjectureAt_one`,
  `PaperLib.InnerProductSpace.realPolarizationConjectureAt_two`,
  `PaperLib.InnerProductSpace.inverseSquarePolarizationConjectureAt_one`,
  `PaperLib.InnerProductSpace.inverseSquarePolarizationConjectureAt_two`,
  `PaperLib.InnerProductSpace.inverseSquare_implies_realPolarization`,
  `PaperLib.InnerProductSpace.rpow_le_polarizationConst_euclidean`,
  `PaperLib.InnerProductSpace.polarizationConst_euclidean_le_of_realPolarizationConjectureAt`,
  `PaperLib.NormedSpace.asymptoticPolarizationConst_eq_top_of_not_finiteDimensional`: Zhao's bound,
  `n = 1, 2` base cases, AM–GM implication, Euclidean comparisons, and infinite-dimensional
  divergence `c(X) = ⊤`.
* `PaperLib.InnerProductSpace.prod_abs_inner_basisFun_le`,
  `PaperLib.InnerProductSpace.exists_unit_prod_abs_inner_basisFun_eq`,
  `PaperLib.InnerProductSpace.not_realPolarizationConjectureAt_zero`,
  `PaperLib.NormedSpace.polarizationConst_piLp_one_fin_two`,
  `PaperLib.NormedSpace.polarizationConst_euclidean_fin_two`,
  `PaperLib.NormedSpace.polarizationConst_euclidean_fin_two_lt_piLp_one_fin_two`: sharpness,
  `n = 0` refutation, and $\ell_2^2$ vs. $\ell_1^2$ separation witnesses.

## References

* C. Benítez, Y. Sarantopoulos, and A. Tonge, *Lower Bounds for Norms of Products of
  Polynomials*, Math. Proc. Cambridge Philos. Soc. 124 (1998), no. 3, 395–408,
  doi:10.1017/S030500419800259X.
* J. Arias-de-Reyna, *Gaussian variables, polynomials and permanents*, Linear Algebra Appl.
  285 (1998), no. 1–3, 107–114, doi:10.1016/S0024-3795(98)10125-8.
* K. M. Ball, *The complex plank problem*, Bull. London Math. Soc. 33 (2001), no. 4, 433–442,
  doi:10.1017/S002460930100813X.
* A. Pappas and Sz. Gy. Révész, *Linear polarization constants of Hilbert spaces*, J. Math.
  Anal. Appl. 300 (2004), no. 1, 129–146, doi:10.1016/j.jmaa.2004.06.031.
* S. Dineen, *Complex Analysis on Infinite Dimensional Spaces*, Springer Monographs in
  Mathematics, Springer, 1999, doi:10.1007/978-1-4471-0869-6.
* Y. Benyamini and J. Lindenstrauss, *Geometric Nonlinear Functional Analysis*, Amer. Math.
  Soc. Colloq. Publ., vol. 48, AMS, 1999, doi:10.1090/coll/048.

## Tags

linear polarization constant, real Hilbert polarization conjecture, plank problem, Banach–Mazur
distance, Dvoretzky theorem
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology
open InnerProductSpace (exists_unit_abs_inner_ge_sin_pi_div_two_mul toDual toDual_apply_apply
  toDual_symm_apply)
open NormedSpace (exists_mem_closedBall_abs_sub_gt_of_sum_lt_one inclusionInDoubleDualLi)

namespace PaperLib

/-! ### Private Helpers -/

private lemma tendsto_ennreal_ofReal_one_sub_pow (n : ℕ) :
    Tendsto (fun k : ℕ ↦ ENNReal.ofReal (((1 : ℝ) - 1 / ((k : ℝ) + 2)) ^ n)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).pow n; rw [sub_zero, one_pow] at h1
  simpa only [ENNReal.ofReal_one] using ENNReal.tendsto_ofReal h1

private lemma tendsto_ennreal_add_inv_pow_mul (a : ℝ) (n : ℕ) {b : ℝ≥0∞} (hb : b ≠ ⊤) :
    Tendsto (fun k : ℕ ↦ (ENNReal.ofReal (a + 1 / ((k : ℝ) + 1))) ^ n * b)
      atTop (𝓝 ((ENNReal.ofReal a) ^ n * b)) :=
  ENNReal.Tendsto.mul_const ((ENNReal.continuous_pow n).continuousAt.tendsto.comp
    (ENNReal.tendsto_ofReal <| by simpa only [add_zero] using
      (tendsto_const_nhds (x := a)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))))
    (Or.inr hb)

private lemma one_sub_div_add_two_mem (k : ℕ) :
    0 < (1 : ℝ) - 1 / ((k : ℝ) + 2) ∧ (1 : ℝ) - 1 / ((k : ℝ) + 2) < 1 := by
  have h1 : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  exact ⟨by linarith, by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]⟩

private lemma amgm_prod_pow_le {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i)
    {S : ℝ} (hsum : ∑ i, a i ≤ S) : ∏ i : Fin n, a i ≤ (S / n) ^ n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin n ↦ (1 : ℝ) / n)
    a (fun _ _ ↦ by positivity) (by simp [hn_pos.ne']) (fun i _ ↦ ha i)
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀
    (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (ha i) _)
    (hamgm.trans <| by rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
                       exact div_le_div_of_nonneg_right hsum hn_pos.le) n)
  rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun i _ ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ha i), one_div_mul_cancel hn_pos.ne', Real.rpow_one]

private lemma prod_abs_le_rpow_of_sum_sq_le_one {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx2 : ∑ i : Fin n, x i ^ 2 ≤ 1) : ∏ i : Fin n, |x i| ≤ (n : ℝ) ^ (-(n : ℝ) / 2) := by
  have hsq : (∏ i : Fin n, |x i|) ^ 2 ≤ (1 / (n : ℝ)) ^ n :=
    (le_of_eq (by rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun i _ ↦ sq_abs _)).trans
      (amgm_prod_pow_le hn (fun i ↦ sq_nonneg (x i)) hx2)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _), Real.sqrt_eq_rpow, one_div,
    inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (Nat.cast_nonneg n),
    ← Real.rpow_mul (Nat.cast_nonneg n), show -(n : ℝ) * (1 / 2) = -(n : ℝ) / 2 by ring] at hsqrt

private lemma ennreal_ofReal_rpow_neg_div_two {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal ((n : ℝ) ^ (-(n : ℝ) / 2)) = ((n : ℝ≥0∞) ^ ((n : ℝ) / 2))⁻¹ := by
  rw [show (-(n : ℝ)) / 2 = -((n : ℝ) / 2) by ring, Real.rpow_neg (Nat.cast_nonneg n),
    ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _),
    ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg n) (by positivity), ENNReal.ofReal_natCast]

private lemma smul_inv_norm_mem_sphere {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {x : X} (hx : x ≠ 0) : (‖x‖ : 𝕜)⁻¹ • x ∈ sphere (0 : X) 1 := by
  rw [mem_sphere, dist_zero_right, norm_smul, norm_inv, RCLike.norm_coe_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma continuousLinearEquiv_opNorm_pos {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F]
    (T : E ≃L[ℝ] F) : 0 < ‖(T : E →L[ℝ] F)‖ :=
  norm_pos_iff.mpr fun h0 ↦ let ⟨y, hy⟩ := exists_ne (0 : F)
    hy (by simpa using congrArg (fun L : E →L[ℝ] F ↦ L (T.symm y)) h0)

/-! ### 1. Linear Polarization Constants -/

namespace NormedSpace

section Definition

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] (n : ℕ) (X : Type*)
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The `n`-th linear polarization constant `c_n(X)` of a normed space `X` over `𝕜`. -/
noncomputable def polarizationConst : ℝ≥0∞ :=
  ⨅ (M : ℝ≥0∞) (_ : 0 < M) (_ : ∀ φ : Fin n → StrongDual 𝕜 X,
    ENNReal.ofReal (∏ i : Fin n, ‖φ i‖) ≤
      M * ⨆ x ∈ closedBall (0 : X) 1, ENNReal.ofReal (∏ i : Fin n, ‖φ i x‖)), M

/-- Defining infimum formula for `PaperLib.NormedSpace.polarizationConst`. -/
theorem polarizationConst_def :
    polarizationConst 𝕜 n X = ⨅ (M : ℝ≥0∞) (_ : 0 < M)
      (_ : ∀ φ : Fin n → StrongDual 𝕜 X, ENNReal.ofReal (∏ i : Fin n, ‖φ i‖) ≤
        M * ⨆ x ∈ closedBall (0 : X) 1, ENNReal.ofReal (∏ i : Fin n, ‖φ i x‖)), M := by rfl

/-- Asymptotic linear polarization constant `c(X) = limsup_{n → ∞} c_n(X)^{1/n}` in `ℝ≥0∞`. -/
noncomputable def asymptoticPolarizationConst : ℝ≥0∞ :=
  Filter.limsup (fun k : ℕ ↦ (polarizationConst 𝕜 k X) ^ (1 / (k : ℝ))) Filter.atTop

/-- Defining `limsup` formula for `PaperLib.NormedSpace.asymptoticPolarizationConst`. -/
theorem asymptoticPolarizationConst_def : asymptoticPolarizationConst 𝕜 X = Filter.limsup
    (fun k : ℕ ↦ (polarizationConst 𝕜 k X) ^ (1 / (k : ℝ))) Filter.atTop := by rfl

end Definition

section Basic

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma iSup_closedBall_prod_eq_one_zero (φ : Fin 0 → StrongDual 𝕜 X) :
    (⨆ x ∈ closedBall (0 : X) 1, ENNReal.ofReal (∏ i : Fin 0, ‖φ i x‖)) = 1 := by
  simp only [Finset.univ_eq_empty, Finset.prod_empty, ENNReal.ofReal_one]
  exact iSup_eq_of_forall_le_of_forall_lt_exists_gt
    (fun _ ↦ iSup_le fun _ ↦ le_rfl) fun w hw ↦ ⟨0, by simp [hw]⟩

private lemma iSup_closedBall_prod_le_prod_norm {n : ℕ} (φ : Fin n → StrongDual 𝕜 X) :
    (⨆ x ∈ closedBall (0 : X) 1, ENNReal.ofReal (∏ i : Fin n, ‖φ i x‖)) ≤
      ENNReal.ofReal (∏ i : Fin n, ‖φ i‖) :=
  iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal <| Finset.prod_le_prod₀
    (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ((φ i).le_opNorm x).trans
      (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hx))

/-- Upper bound criterion for `PaperLib.NormedSpace.polarizationConst`. -/
theorem polarizationConst_le_of_forall {n : ℕ} {M : ℝ≥0∞} (hM : 0 < M)
    (h : ∀ φ : Fin n → StrongDual 𝕜 X, ENNReal.ofReal (∏ i : Fin n, ‖φ i‖) ≤
      M * ⨆ x ∈ closedBall (0 : X) 1, ENNReal.ofReal (∏ i : Fin n, ‖φ i x‖)) :
    polarizationConst 𝕜 n X ≤ M := iInf₂_le_of_le M hM (iInf_le _ h)

/-- Lower bound criterion for `PaperLib.NormedSpace.polarizationConst`. -/
theorem le_polarizationConst_iff {n : ℕ} {C : ℝ≥0∞} :
    C ≤ polarizationConst 𝕜 n X ↔ ∀ M : ℝ≥0∞, 0 < M →
      (∀ φ : Fin n → StrongDual 𝕜 X, ENNReal.ofReal (∏ i : Fin n, ‖φ i‖) ≤
        M * ⨆ x ∈ closedBall (0 : X) 1, ENNReal.ofReal (∏ i : Fin n, ‖φ i x‖)) →
      C ≤ M := by simp only [polarizationConst_def, le_iInf_iff]

/-- The `0`-th linear polarization constant of every normed space equals `1`. -/
@[simp]
theorem polarizationConst_zero : polarizationConst 𝕜 0 X = 1 :=
  le_antisymm (polarizationConst_le_of_forall zero_lt_one fun φ ↦ by
      rw [iSup_closedBall_prod_eq_one_zero]; simp)
    (le_polarizationConst_iff.mpr fun M _ hM ↦ by
      have h := hM Fin.elim0; rw [iSup_closedBall_prod_eq_one_zero] at h; simpa using h)

/-- On a subsingleton normed space, `polarizationConst 𝕜 n X = 0` for every `n ≥ 1`. -/
theorem polarizationConst_eq_zero_of_subsingleton [Subsingleton X] {n : ℕ} (hn : 0 < n) :
    polarizationConst 𝕜 n X = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  rw [zero_add]; refine polarizationConst_le_of_forall (ENNReal.coe_pos.mpr hε) fun φ ↦ ?_
  have h0 : φ ⟨0, hn⟩ = 0 :=
    ContinuousLinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, zero_apply]
  rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) (by simp [h0]), ENNReal.ofReal_zero]
  exact bot_le

/-- On a subsingleton normed space, `asymptoticPolarizationConst 𝕜 X = 0`. -/
theorem asymptoticPolarizationConst_eq_zero_of_subsingleton [Subsingleton X] :
    asymptoticPolarizationConst 𝕜 X = 0 := by
  rw [asymptoticPolarizationConst_def]
  have hev : (fun k : ℕ ↦ (polarizationConst 𝕜 k X) ^ (1 / (k : ℝ))) =ᶠ[Filter.atTop]
      fun _ ↦ 0 :=
    (Filter.eventually_gt_atTop 0).mono fun k hk ↦ by
      dsimp only
      rw [polarizationConst_eq_zero_of_subsingleton hk, ENNReal.zero_rpow_of_pos (by positivity)]
  rw [Filter.limsup_congr hev, Filter.limsup_const]

/-- When `polarizationConst 𝕜 n X ≠ ⊤`, the defining polarization inequality holds with
`M = polarizationConst 𝕜 n X`. -/
theorem prod_norm_le_polarizationConst_mul_iSup {n : ℕ}
    (htop : polarizationConst 𝕜 n X ≠ ⊤) (φ : Fin n → StrongDual 𝕜 X) :
    ENNReal.ofReal (∏ i : Fin n, ‖φ i‖) ≤ polarizationConst 𝕜 n X *
      ⨆ x ∈ closedBall (0 : X) 1, ENNReal.ofReal (∏ i : Fin n, ‖φ i x‖) := by
  set B := ⨆ x ∈ closedBall (0 : X) 1, ENNReal.ofReal (∏ i : Fin n, ‖φ i x‖)
  rcases eq_or_ne B 0 with hB0 | hBne
  · suffices hA0 : ENNReal.ofReal (∏ i : Fin n, ‖φ i‖) = 0 by rw [hA0]; exact bot_le
    by_contra hAne; exact htop <| top_unique <| le_polarizationConst_iff.mpr fun M _ hM ↦ by
      have h := hM φ; simp only [B] at hB0; rw [hB0, mul_zero, nonpos_iff_eq_zero] at h
      exact absurd h hAne
  · have hBt : B ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_closedBall_prod_le_prod_norm φ)
    rw [← ENNReal.div_le_iff hBne hBt]
    exact le_polarizationConst_iff.mpr fun M _ hM ↦ (ENNReal.div_le_iff hBne hBt).mpr (hM φ)

end Basic

section RCLikeAndSphere

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma iSup_closedBall_eq_iSup_sphere [Nontrivial X] {n : ℕ}
    (φ : Fin n → StrongDual 𝕜 X) :
    (⨆ x ∈ closedBall (0 : X) 1, ENNReal.ofReal (∏ i : Fin n, ‖φ i x‖)) =
      ⨆ x ∈ sphere (0 : X) 1, ENNReal.ofReal (∏ i : Fin n, ‖φ i x‖) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X); rw [iSup_closedBall_prod_eq_one_zero]
    exact le_antisymm
      (le_iSup_of_le _ (le_iSup_of_le (smul_inv_norm_mem_sphere (𝕜 := 𝕜) hx₀) (by simp)))
      (iSup₂_le fun _ _ ↦ by simp)
  · refine le_antisymm (iSup₂_le fun x hx ↦ ?_) (iSup₂_le fun x hx ↦
      le_iSup₂ (f := fun y _ ↦ ENNReal.ofReal (∏ i : Fin n, ‖φ i y‖)) x
        (sphere_subset_closedBall hx))
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n)) (by simp)]; simp
    · refine le_trans (ENNReal.ofReal_le_ofReal (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        fun i _ ↦ ?_)) (le_iSup_of_le _ (le_iSup_of_le
          (smul_inv_norm_mem_sphere (𝕜 := 𝕜) hx0) le_rfl))
      rw [map_smul, norm_smul, norm_inv, RCLike.norm_coe_norm]
      exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hx0)).mpr
        (mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.mp hx))

private lemma forall_strongDual_iff_unit {n : ℕ} (M : ℝ≥0∞) :
    (∀ ψ : Fin n → StrongDual 𝕜 X, ENNReal.ofReal (∏ i : Fin n, ‖ψ i‖) ≤
      M * ⨆ x ∈ closedBall (0 : X) 1, ENNReal.ofReal (∏ i : Fin n, ‖ψ i x‖)) ↔
    (∀ φ : Fin n → StrongDual 𝕜 X, (∀ i, ‖φ i‖ = 1) →
      1 ≤ M * ⨆ x ∈ closedBall (0 : X) 1, ENNReal.ofReal (∏ i : Fin n, ‖φ i x‖)) := by
  refine ⟨fun h φ hφ ↦ by simpa [hφ] using h φ, fun h ψ ↦ ?_⟩
  by_cases hzero : ∃ i : Fin n, ψ i = 0
  · obtain ⟨i, hi⟩ := hzero
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), ENNReal.ofReal_zero]; exact bot_le
  · push Not at hzero
    let φ : Fin n → StrongDual 𝕜 X := fun i ↦ (‖ψ i‖ : 𝕜)⁻¹ • ψ i
    let c : ℝ := ∏ i : Fin n, ‖ψ i‖
    have hc_pos : 0 < c := Finset.prod_pos fun i _ ↦ norm_pos_iff.mpr (hzero i)
    have hsup_eq : (⨆ x ∈ closedBall (0 : X) 1, ENNReal.ofReal (∏ i : Fin n, ‖φ i x‖)) =
        (ENNReal.ofReal c)⁻¹ *
          ⨆ x ∈ closedBall (0 : X) 1, ENNReal.ofReal (∏ i : Fin n, ‖ψ i x‖) := by
      simp only [ENNReal.mul_iSup]; refine iSup_congr fun x ↦ iSup_congr fun _ ↦ ?_
      rw [← ENNReal.ofReal_inv_of_pos hc_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le)]
      congr 1; rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [φ, norm_inv]
    have hmul := (mul_le_mul_right (h φ fun i ↦ by
      simp [φ, norm_smul, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hzero i))])
      (ENNReal.ofReal c)).trans_eq' (mul_one _)
    rw [hsup_eq, mul_left_comm M (ENNReal.ofReal c)⁻¹, ← mul_assoc (ENNReal.ofReal c),
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top,
      one_mul] at hmul
    exact hmul

private lemma polarizationConst_le_of_forall_unit {n : ℕ} {M : ℝ≥0∞} (hM : 0 < M)
    (h : ∀ φ : Fin n → StrongDual 𝕜 X, (∀ i, ‖φ i‖ = 1) →
      1 ≤ M * ⨆ x ∈ closedBall (0 : X) 1, ENNReal.ofReal (∏ i : Fin n, ‖φ i x‖)) :
    polarizationConst 𝕜 n X ≤ M :=
  polarizationConst_le_of_forall hM ((forall_strongDual_iff_unit M).mpr h)

/-- For every nontrivial normed space over `ℝ` or `ℂ`, `1 ≤ polarizationConst 𝕜 n X`. -/
theorem one_le_polarizationConst [Nontrivial X] (n : ℕ) : 1 ≤ polarizationConst 𝕜 n X := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
    obtain ⟨φ₀, hφ₀_norm, _⟩ := exists_dual_vector 𝕜 x₀ (norm_ne_zero_iff.mpr hx₀)
    refine le_polarizationConst_iff.mpr fun M _ hM ↦ ?_
    have h := hM (fun _ ↦ φ₀)
    rw [show ENNReal.ofReal (∏ _i : Fin n, ‖φ₀‖) = 1 by simp [hφ₀_norm]] at h
    exact h.trans <| mul_le_of_le_one_right' <| by
      simpa [hφ₀_norm] using iSup_closedBall_prod_le_prod_norm (fun _ : Fin n ↦ φ₀)

/-- Unit-sphere formulation of `PaperLib.NormedSpace.polarizationConst` for nontrivial normed
spaces over `ℝ` or `ℂ`. -/
theorem polarizationConst_eq_iInf_sphere [Nontrivial X] (n : ℕ) :
    polarizationConst 𝕜 n X = ⨅ (M : ℝ≥0∞) (_ : 0 < M)
      (_ : ∀ φ : Fin n → StrongDual 𝕜 X, ENNReal.ofReal (∏ i : Fin n, ‖φ i‖) ≤
        M * ⨆ x ∈ sphere (0 : X) 1, ENNReal.ofReal (∏ i : Fin n, ‖φ i x‖)), M := by
  simp only [polarizationConst_def, iSup_closedBall_eq_iSup_sphere]

/-- Reciprocal unit-sphere characterization of `PaperLib.NormedSpace.polarizationConst` for
nontrivial normed spaces over `ℝ` or `ℂ`. -/
theorem inv_polarizationConst_eq_iInf_iSup [Nontrivial X] (n : ℕ) :
    (polarizationConst 𝕜 n X)⁻¹ = ⨅ φ : Fin n → sphere (0 : StrongDual 𝕜 X) 1,
      ⨆ x : sphere (0 : X) 1, ENNReal.ofReal (∏ i : Fin n, ‖(φ i).1 x.1‖) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Nonempty (sphere (0 : X) 1) :=
      ⟨⟨_, smul_inv_norm_mem_sphere (𝕜 := 𝕜) hx₀⟩⟩; simp
  · obtain ⟨φ₀, hφ₀_norm, _⟩ := exists_dual_vector 𝕜 x₀ (norm_ne_zero_iff.mpr hx₀)
    let S (φ : Fin n → sphere (0 : StrongDual 𝕜 X) 1) : ℝ≥0∞ :=
      ⨆ x : sphere (0 : X) 1, ENNReal.ofReal (∏ i : Fin n, ‖(φ i).1 x.1‖)
    have hS_le : ∀ φ, S φ ≤ 1 := fun φ ↦ iSup_le fun x ↦ ENNReal.ofReal_le_one.mpr <|
      Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
        ((φ i).1.le_opNorm x.1).trans_eq (by
          rw [mem_sphere_zero_iff_norm.mp (φ i).2, mem_sphere_zero_iff_norm.mp x.2, mul_one])
    have hiSup_sub : ∀ ψ : Fin n → StrongDual 𝕜 X,
        (⨆ x ∈ sphere (0 : X) 1, ENNReal.ofReal (∏ i : Fin n, ‖ψ i x‖)) =
          ⨆ x : sphere (0 : X) 1, ENNReal.ofReal (∏ i : Fin n, ‖ψ i x.1‖) :=
      fun ψ ↦ by simp [iSup_subtype]
    have hadm : ∀ M : ℝ≥0∞, (∀ ψ : Fin n → StrongDual 𝕜 X,
          ENNReal.ofReal (∏ i : Fin n, ‖ψ i‖) ≤
            M * ⨆ x ∈ closedBall (0 : X) 1, ENNReal.ofReal (∏ i : Fin n, ‖ψ i x‖)) ↔
        (∀ φ : Fin n → sphere (0 : StrongDual 𝕜 X) 1, 1 ≤ M * S φ) := fun M ↦ by
      rw [forall_strongDual_iff_unit]; refine ⟨fun h φ ↦ ?_, fun h ψ hψ ↦ ?_⟩
      · have h1 := h (fun i ↦ (φ i).1) fun i ↦ mem_sphere_zero_iff_norm.mp (φ i).2
        rwa [iSup_closedBall_eq_iSup_sphere, hiSup_sub] at h1
      · simpa only [S, iSup_closedBall_eq_iSup_sphere, hiSup_sub] using
          h fun i ↦ ⟨ψ i, mem_sphere_zero_iff_norm.mpr (hψ i)⟩
    by_cases hSzero : ∃ φ, S φ = 0
    · obtain ⟨φ, hφ0⟩ := hSzero
      rw [top_unique (le_polarizationConst_iff.mpr fun M _ hM ↦ by
        have h1 := (hadm M).mp hM φ; rw [hφ0, mul_zero] at h1; exact absurd h1 (by norm_num)),
        le_antisymm (iInf_le_of_le φ hφ0.le) bot_le, ENNReal.inv_top]
    · push Not at hSzero
      have hpol_eq : polarizationConst 𝕜 n X = ⨆ φ, (S φ)⁻¹ := by
        refine le_antisymm ?_ (iSup_le fun φ ↦ le_polarizationConst_iff.mpr fun M _ hM ↦ ?_)
        · refine polarizationConst_le_of_forall (lt_of_lt_of_le zero_lt_one
            ((ENNReal.one_le_inv.mpr (hS_le _)).trans (le_iSup (fun φ ↦ (S φ)⁻¹)
              (fun _ ↦ ⟨φ₀, mem_sphere_zero_iff_norm.mpr hφ₀_norm⟩))))
            ((hadm _).mpr fun φ ↦ ?_)
          have hc := ENNReal.inv_mul_cancel (hSzero φ)
            (ne_top_of_le_ne_top ENNReal.one_ne_top (hS_le φ))
          exact hc.symm.le.trans (mul_le_mul_left (le_iSup (fun ψ ↦ (S ψ)⁻¹) φ) _)
        · have h1 := mul_le_mul_right ((hadm M).mp hM φ) (S φ)⁻¹
          rwa [mul_one, mul_left_comm, ENNReal.inv_mul_cancel (hSzero φ)
            (ne_top_of_le_ne_top ENNReal.one_ne_top (hS_le φ)), mul_one] at h1
      rw [hpol_eq]; exact le_antisymm (le_iInf fun φ ↦
          (ENNReal.inv_le_inv.mpr (le_iSup (fun ψ ↦ (S ψ)⁻¹) φ)).trans_eq (inv_inv _))
        (ENNReal.le_inv_iff_le_inv.mpr (iSup_le fun φ ↦ ENNReal.inv_le_inv.mpr (iInf_le S φ)))

/-- For every nontrivial normed space over `ℝ` or `ℂ`, `1 ≤ asymptoticPolarizationConst 𝕜 X`. -/
theorem one_le_asymptoticPolarizationConst [Nontrivial X] :
    1 ≤ asymptoticPolarizationConst 𝕜 X := by
  rw [asymptoticPolarizationConst_def]
  refine Filter.le_limsup_of_frequently_le ?_
  exact (Filter.eventually_gt_atTop 0).frequently.mono fun k hk ↦
    ENNReal.one_le_rpow (one_le_polarizationConst k) (by positivity)

end RCLikeAndSphere

end NormedSpace

section IsometricInvariance

private lemma polarizationConst_le_of_lie {𝕜 A B : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup A] [NormedSpace 𝕜 A] [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    (f : A ≃ₗᵢ[𝕜] B) (n : ℕ) :
    NormedSpace.polarizationConst 𝕜 n B ≤ NormedSpace.polarizationConst 𝕜 n A := by
  refine NormedSpace.le_polarizationConst_iff.mpr fun M hM hM_adm ↦
    NormedSpace.polarizationConst_le_of_forall hM fun φ ↦ ?_
  let ψ : Fin n → StrongDual 𝕜 A := fun i ↦ (φ i).comp (f.toContinuousLinearEquiv : A →L[𝕜] B)
  have hnorm : ∏ i : Fin n, ‖φ i‖ ≤ ∏ i : Fin n, ‖ψ i‖ := Finset.prod_le_prod₀
    (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ContinuousLinearMap.opNorm_le_bound _
      (norm_nonneg (ψ i)) fun y ↦ by
        simpa [ψ, f.symm.norm_map y] using (ψ i).le_opNorm (f.symm y)
  have hsup : (⨆ x ∈ closedBall (0 : A) 1, ENNReal.ofReal (∏ i : Fin n, ‖ψ i x‖)) ≤
      ⨆ y ∈ closedBall (0 : B) 1, ENNReal.ofReal (∏ i : Fin n, ‖φ i y‖) :=
    iSup₂_le fun x hx ↦ le_iSup₂ (f := fun y _ ↦ ENNReal.ofReal (∏ i : Fin n, ‖φ i y‖))
      (f x) (by simpa [mem_closedBall_zero_iff, f.norm_map] using hx)
  exact (ENNReal.ofReal_le_ofReal hnorm).trans ((hM_adm ψ).trans (mul_le_mul_right hsup _))

namespace LinearIsometryEquiv

/-- `PaperLib.NormedSpace.polarizationConst` is invariant under surjective linear isometries. -/
theorem polarizationConst_congr {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃ₗᵢ[𝕜] F) (n : ℕ) :
    NormedSpace.polarizationConst 𝕜 n E = NormedSpace.polarizationConst 𝕜 n F :=
  le_antisymm (polarizationConst_le_of_lie e.symm n) (polarizationConst_le_of_lie e n)

end LinearIsometryEquiv

end IsometricInvariance

/-! ### 2. Universal Real Banach Bound and `ℓ_1^n` Sharpness -/

namespace NormedSpace

/-- **Ball's universal real Banach polarization bound**: for any real normed space `X` and
`n : ℕ`, `polarizationConst ℝ n X ≤ (n : ℝ≥0∞) ^ n`. -/
theorem polarizationConst_real_le_pow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (n : ℕ) : polarizationConst ℝ n X ≤ (n : ℝ≥0∞) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine polarizationConst_le_of_forall_unit (ENNReal.pow_pos (Nat.cast_pos.mpr hn) n)
        fun φ hφ ↦ le_of_tendsto (tendsto_ennreal_ofReal_one_sub_pow n)
          (Eventually.of_forall fun k ↦ ?_)
    let r : ℝ := 1 - 1 / ((k : ℝ) + 2); obtain ⟨hr0, hr1⟩ := one_sub_div_add_two_mem k
    obtain ⟨x, hx_ball, hx_sep⟩ :=
      exists_mem_closedBall_abs_sub_gt_of_sum_lt_one φ hφ (fun _ ↦ 0) (fun _ ↦ r / n)
        (fun _ ↦ by positivity) (by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rwa [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')])
    have hB : ENNReal.ofReal ((r / n) ^ n) ≤
        ⨆ x ∈ closedBall (0 : X) 1, ENNReal.ofReal (∏ i : Fin n, ‖φ i x‖) :=
      (ENNReal.ofReal_le_ofReal <| (by rw [Finset.prod_const, Finset.card_univ,
          Fintype.card_fin] : (r / n) ^ n = ∏ _ : Fin n, (r / n)).trans_le
        (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
          by simpa [Real.norm_eq_abs] using (hx_sep i).le)).trans
        (le_iSup₂ (f := fun y _ ↦ ENNReal.ofReal (∏ i : Fin n, ‖φ i y‖)) x hx_ball)
    rw [show r ^ n = (r / n) ^ n * (n : ℝ) ^ n by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n (Nat.cast_ne_zero.mpr hn.ne'))],
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg n),
      ENNReal.ofReal_natCast, mul_comm]
    exact mul_le_mul_right hB _

/-- For every real normed space `X` and `n : ℕ`, `polarizationConst ℝ n X ≠ ⊤`. -/
theorem polarizationConst_real_ne_top {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (n : ℕ) : polarizationConst ℝ n X ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top n))
    (polarizationConst_real_le_pow n)

private lemma le_polarizationConst_of_unit_iSup {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : ℕ} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (φ : Fin n → StrongDual ℝ X) (hφ : ∀ i, ‖φ i‖ = 1) (hsup :
      (⨆ x ∈ closedBall (0 : X) 1, ENNReal.ofReal (∏ i : Fin n, ‖φ i x‖)) ≤ c⁻¹) :
    c ≤ polarizationConst ℝ n X := by
  have hpol := (prod_norm_le_polarizationConst_mul_iSup (polarizationConst_real_ne_top n) φ).trans
    (mul_le_mul_right hsup _)
  rw [show ENNReal.ofReal (∏ i : Fin n, ‖φ i‖) = 1 by simp [hφ]] at hpol
  have hm := mul_le_mul_left hpol c
  rwa [one_mul, mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, mul_one] at hm

/-- Exact sharpness on $\ell_1^n$: `c_n(\ell_1^n) = n ^ n`. -/
theorem polarizationConst_piLp_one (n : ℕ) :
    polarizationConst ℝ n (PiLp 1 (fun _ : Fin n ↦ ℝ)) = (n : ℝ≥0∞) ^ n := by
  refine le_antisymm (polarizationConst_real_le_pow n) ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let φ : Fin n → StrongDual ℝ (PiLp 1 (fun _ : Fin n ↦ ℝ)) :=
      fun i ↦ PiLp.proj 1 (fun _ : Fin n ↦ ℝ) i
    refine le_polarizationConst_of_unit_iSup (pow_ne_zero n (Nat.cast_ne_zero.mpr hn.ne'))
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top n)) φ (fun i ↦ le_antisymm
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
          simpa [φ] using PiLp.norm_apply_le x i)
        (by simpa [φ, PiLp.norm_single, PiLp.single_apply] using
          (φ i).le_opNorm (PiLp.single 1 i (1 : ℝ)))) (iSup₂_le fun x hx ↦ ?_)
    have hsum : ∑ i : Fin n, |x.ofLp i| ≤ 1 := by
      have h := mem_closedBall_zero_iff.mp hx; rwa [PiLp.norm_eq_of_L1] at h
    have hprod : ∏ i : Fin n, ‖φ i x‖ ≤ (1 / (n : ℝ)) ^ n := by
      simpa [φ, PiLp.proj_apply, Real.norm_eq_abs] using
        amgm_prod_pow_le hn (fun i ↦ abs_nonneg (x.ofLp i)) hsum
    refine (ENNReal.ofReal_le_ofReal hprod).trans_eq ?_
    rw [one_div, inv_pow, ENNReal.ofReal_inv_of_pos (pow_pos (Nat.cast_pos.mpr hn) n),
      ENNReal.ofReal_pow (Nat.cast_nonneg n), ENNReal.ofReal_natCast]

end NormedSpace

/-! ### 3. Subspace Reduction, Banach–Mazur Transfer, and Euclidean Bounds -/

section SubspaceAndTransfer

open PaperLib.NormedSpace TauCeti

private lemma polarizationConst_le_mul_of_pullback {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hE_pos : 0 < polarizationConst ℝ n E)
    (h : ∀ φ : Fin n → StrongDual ℝ F, ∃ ψ : Fin n → StrongDual ℝ E,
      (∀ i, ‖φ i‖ ≤ C₁ * ‖ψ i‖) ∧ (⨆ x ∈ closedBall (0 : E) 1,
        ENNReal.ofReal (∏ i : Fin n, ‖ψ i x‖)) ≤ (ENNReal.ofReal C₂) ^ n *
          ⨆ y ∈ closedBall (0 : F) 1, ENNReal.ofReal (∏ i : Fin n, ‖φ i y‖)) :
    polarizationConst ℝ n F ≤
      (ENNReal.ofReal (C₁ * C₂)) ^ n * polarizationConst ℝ n E := by
  refine polarizationConst_le_of_forall (ENNReal.mul_pos
    (ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (mul_pos hC₁ hC₂)) n).ne' hE_pos.ne') fun φ ↦ ?_
  obtain ⟨ψ, hnorm_i, hsup⟩ := h φ
  have h1 : ENNReal.ofReal (∏ i : Fin n, ‖φ i‖) ≤
      ENNReal.ofReal C₁ ^ n * ENNReal.ofReal (∏ i : Fin n, ‖ψ i‖) := by
    rw [← ENNReal.ofReal_pow hC₁.le, ← ENNReal.ofReal_mul (pow_nonneg hC₁.le n)]
    exact ENNReal.ofReal_le_ofReal
      ((Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hnorm_i i).trans_eq
        (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]))
  refine h1.trans <| (mul_le_mul_right ((prod_norm_le_polarizationConst_mul_iSup
    (polarizationConst_real_ne_top n) ψ).trans (mul_le_mul_right hsup _)) _).trans_eq ?_
  rw [ENNReal.ofReal_mul hC₁.le, mul_pow]; ring

private lemma iSup_closedBall_prod_le_of_scaled {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (ψ : Fin n → E → ℝ)
    (φ : Fin n → F → ℝ) (h : ∀ x ∈ closedBall (0 : E) 1,
      ∃ y ∈ closedBall (0 : F) 1, ∀ i, ψ i x = C * φ i y) :
    (⨆ x ∈ closedBall (0 : E) 1, ENNReal.ofReal (∏ i : Fin n, ‖ψ i x‖)) ≤
      ENNReal.ofReal C ^ n *
        ⨆ y ∈ closedBall (0 : F) 1, ENNReal.ofReal (∏ i : Fin n, ‖φ i y‖) := by
  refine iSup₂_le fun x hx ↦ ?_; obtain ⟨y, hy, heval⟩ := h x hx
  rw [show ∏ i : Fin n, ‖ψ i x‖ = C ^ n * ∏ i : Fin n, ‖φ i y‖ from
    (Finset.prod_congr rfl fun i _ ↦ by rw [heval i, norm_mul, Real.norm_of_nonneg hC]).trans
      (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]),
    ENNReal.ofReal_mul (pow_nonneg hC n), ENNReal.ofReal_pow hC]
  exact mul_le_mul_right
    (le_iSup₂ (f := fun z _ ↦ ENNReal.ofReal (∏ i : Fin n, ‖φ i z‖)) y hy) _

/-- Finite-dimensional subspace reduction: `polarizationConst ℝ n X` is bounded above by the
supremum of `polarizationConst ℝ n S` over subspaces `S` of dimension at most `n`. -/
theorem NormedSpace.polarizationConst_le_iSup_finiteDimensional {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (n : ℕ) : polarizationConst ℝ n X ≤
      ⨆ S : {S : Submodule ℝ X // FiniteDimensional ℝ S ∧ Module.finrank ℝ S ≤ n},
        polarizationConst ℝ n S := by
  let FSub := {S : Submodule ℝ X // FiniteDimensional ℝ S ∧ Module.finrank ℝ S ≤ n}
  set U := ⨆ S : FSub, polarizationConst ℝ n S
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [polarizationConst_zero]
    exact le_trans (by simp) (le_iSup (fun S : FSub ↦ polarizationConst ℝ 0 S)
      ⟨⊥, inferInstance, by simp⟩)
  · rcases subsingleton_or_nontrivial X with hsub | hnontriv
    · rw [polarizationConst_eq_zero_of_subsingleton hn]; exact bot_le
    · have hU_pos : 0 < U := by
        obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
        let S₀ : Submodule ℝ X := Submodule.span ℝ {x₀}
        have : Nontrivial S₀ :=
          ⟨⟨⟨x₀, Submodule.subset_span (Set.mem_singleton x₀)⟩, 0, by simp [hx₀]⟩⟩
        exact lt_of_lt_of_le zero_lt_one
          ((one_le_polarizationConst (𝕜 := ℝ) (X := S₀) n).trans
            (le_iSup (fun S : FSub ↦ polarizationConst ℝ n S) ⟨S₀,
              FiniteDimensional.span_of_finite ℝ (Set.finite_singleton x₀),
              (finrank_span_le_card ({x₀} : Set X)).trans (by simp; omega)⟩))
      refine polarizationConst_le_of_forall_unit hU_pos fun φ hφ ↦ le_of_tendsto
        (tendsto_ennreal_ofReal_one_sub_pow n) (Eventually.of_forall fun k ↦ ?_)
      let r : ℝ := 1 - 1 / ((k : ℝ) + 2); obtain ⟨hr0, hr1⟩ := one_sub_div_add_two_mem k
      have hex : ∀ i : Fin n, ∃ x ∈ closedBall (0 : X) 1, r < ‖φ i x‖ := fun i ↦
        let ⟨_, ⟨x, hx, rfl⟩, hy⟩ := exists_lt_of_lt_csSup
          ((nonempty_closedBall.mpr zero_le_one).image fun y ↦ ‖φ i y‖)
          (by rw [(φ i).sSup_unitClosedBall_eq_norm, hφ i]; exact hr1)
        ⟨x, hx, hy⟩
      choose x hx_ball hx_val using hex
      let S : Submodule ℝ X := Submodule.span ℝ (Set.range x)
      let ψ : Fin n → StrongDual ℝ S := fun i ↦ (φ i).comp S.subtypeL
      have hψ_ge : ∀ i, r ≤ ‖ψ i‖ := fun i ↦ (hx_val i).le.trans
        (((ψ i).le_opNorm ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩).trans
          (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp (hx_ball i))))
      refine (ENNReal.ofReal_le_ofReal ((by simp : r ^ n = ∏ _ : Fin n, r).trans_le
        (Finset.prod_le_prod₀ (fun _ _ ↦ hr0.le) fun i _ ↦ hψ_ge i))).trans
        ((prod_norm_le_polarizationConst_mul_iSup (polarizationConst_real_ne_top (X := S) n)
          ψ).trans (mul_le_mul' (le_iSup (fun T : FSub ↦ polarizationConst ℝ n T.1)
            ⟨S, FiniteDimensional.span_of_finite ℝ (Set.finite_range x),
              (finrank_range_le_card x).trans (by simp)⟩)
            (iSup₂_le fun y hy ↦ le_iSup₂ (f := fun z _ ↦
              ENNReal.ofReal (∏ i : Fin n, ‖φ i z‖)) (y : X)
                (by simpa [mem_closedBall_zero_iff] using hy))))

/-- On a real inner product space `X`, every finite-dimensional subspace `S` satisfies
`polarizationConst ℝ n S ≤ polarizationConst ℝ n X`. -/
theorem InnerProductSpace.polarizationConst_submodule_le {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (S : Submodule ℝ X) [FiniteDimensional ℝ S] (n : ℕ) :
    polarizationConst ℝ n S ≤ polarizationConst ℝ n X := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rcases subsingleton_or_nontrivial X with hsub | hnontriv
    · have : Subsingleton S := ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
      rw [polarizationConst_eq_zero_of_subsingleton hn]; exact bot_le
    · refine (polarizationConst_le_mul_of_pullback zero_lt_one zero_lt_one
          (lt_of_lt_of_le zero_lt_one (one_le_polarizationConst (X := X) n)) fun φ ↦ ?_).trans_eq
          (by simp)
      let P : X →L[ℝ] S := S.orthogonalProjectionOnto
      refine ⟨fun i ↦ (φ i).comp P, fun i ↦ ?_, ?_⟩
      · rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
        simpa [P, S.orthogonalProjectionOnto_mem_subspace_eq_self y] using
          ((φ i).comp P).le_opNorm (y : X)
      · rw [ENNReal.ofReal_one, one_pow, one_mul]
        exact iSup₂_le fun x hx ↦ le_iSup₂ (f := fun y _ ↦ ENNReal.ofReal
          (∏ i : Fin n, ‖φ i y‖)) (P x) (by rw [mem_closedBall_zero_iff]; exact
            ((P.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x)
              S.orthogonalProjectionOnto_norm_le)).trans (mem_closedBall_zero_iff.mp hx))

/-- On a real inner product space `X`, `polarizationConst ℝ n X` equals the supremum of
`polarizationConst ℝ n S` over all subspaces `S` of dimension at most `n`. -/
theorem InnerProductSpace.polarizationConst_eq_iSup_finiteDimensional {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] (n : ℕ) : polarizationConst ℝ n X =
      ⨆ S : {S : Submodule ℝ X // FiniteDimensional ℝ S ∧ Module.finrank ℝ S ≤ n},
        polarizationConst ℝ n S :=
  le_antisymm (polarizationConst_le_iSup_finiteDimensional n)
    (iSup_le fun ⟨S, hS, _⟩ ↦ @InnerProductSpace.polarizationConst_submodule_le X _ _ S hS n)

/-- **Banach–Mazur transfer inequality**: if `T : E ≃L[ℝ] F` is a continuous linear
isomorphism, then
`polarizationConst ℝ n F ≤ (‖T‖ * ‖T⁻¹‖) ^ n * polarizationConst ℝ n E`. -/
theorem NormedSpace.polarizationConst_le_of_continuousLinearEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E ≃L[ℝ] F) (n : ℕ) : polarizationConst ℝ n F ≤
      (ENNReal.ofReal (‖(T : E →L[ℝ] F)‖ * ‖(T.symm : F →L[ℝ] E)‖)) ^ n *
        polarizationConst ℝ n E := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rcases subsingleton_or_nontrivial F with hsub | hnontriv
    · rw [polarizationConst_eq_zero_of_subsingleton hn]; exact bot_le
    · obtain ⟨y₀, hy₀⟩ := exists_ne (0 : F)
      have : Nontrivial E :=
        ⟨⟨T.symm y₀, 0, fun h ↦ hy₀ (by simpa using congrArg T h)⟩⟩
      have hT_pos := continuousLinearEquiv_opNorm_pos T
      refine (polarizationConst_le_mul_of_pullback (continuousLinearEquiv_opNorm_pos T.symm)
          hT_pos (lt_of_lt_of_le zero_lt_one (one_le_polarizationConst (X := E) n))
          fun φ ↦ ?_).trans_eq (by rw [mul_comm ‖(T.symm : F →L[ℝ] E)‖])
      let ψ : Fin n → StrongDual ℝ E := fun i ↦ (φ i).comp (T : E →L[ℝ] F)
      refine ⟨ψ, fun i ↦ ?_, iSup_closedBall_prod_le_of_scaled hT_pos.le
        (fun i x ↦ ψ i x) (fun i y ↦ φ i y) fun x hx ↦
          ⟨‖(T : E →L[ℝ] F)‖⁻¹ • T x, ?_, fun i ↦ ?_⟩⟩
      · rw [show φ i = (ψ i).comp (T.symm : F →L[ℝ] E) by ext y; simp [ψ], mul_comm]
        exact (ψ i).opNorm_comp_le _
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT_pos.le)]
        exact (mul_le_mul_of_nonneg_left (((T : E →L[ℝ] F).le_opNorm x).trans
          (mul_le_of_le_one_right hT_pos.le (mem_closedBall_zero_iff.mp hx)))
            (inv_nonneg.mpr hT_pos.le)).trans_eq (inv_mul_cancel₀ hT_pos.ne')
      · simp only [ψ, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, map_smul,
          smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hT_pos.ne', one_mul]

/-- Banach–Mazur distance transfer for `PaperLib.NormedSpace.polarizationConst` between isomorphic
real normed spaces. -/
theorem NormedSpace.polarizationConst_le_banachMazurDist_mul {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Nonempty (E ≃L[ℝ] F)) (n : ℕ) : polarizationConst ℝ n F ≤
      (ENNReal.ofReal (banachMazurDist ℝ E F)) ^ n * polarizationConst ℝ n E := by
  refine ge_of_tendsto (tendsto_ennreal_add_inv_pow_mul _ n (polarizationConst_real_ne_top n))
    (Eventually.of_forall fun k ↦ ?_)
  have : Nonempty (E ≃L[ℝ] F) := h
  obtain ⟨T, hT⟩ := (banachMazurDist_lt_iff (𝕜 := ℝ) (E := E) (F := F)).mp
    (lt_add_of_pos_right _ (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
  exact (polarizationConst_le_of_continuousLinearEquiv T n).trans
    (mul_le_mul_left (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hT.le) n) _)

/-- **Dvoretzky lower bound**: every infinite-dimensional real normed space `X` satisfies
`polarizationConst ℝ n (EuclideanSpace ℝ (Fin n)) ≤ polarizationConst ℝ n X`. -/
theorem NormedSpace.polarizationConst_euclidean_le_of_not_finiteDimensional {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (hX : ¬ FiniteDimensional ℝ X) (n : ℕ) :
    polarizationConst ℝ n (EuclideanSpace ℝ (Fin n)) ≤ polarizationConst ℝ n X := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let E₂ := EuclideanSpace ℝ (Fin n)
    have hXdual : ¬ FiniteDimensional ℝ (StrongDual ℝ X) := fun _ ↦
      hX (FiniteDimensional.of_injective (inclusionInDoubleDualLi ℝ (E := X)).toLinearMap
        (inclusionInDoubleDualLi ℝ (E := X)).injective)
    have : Nontrivial X := not_subsingleton_iff_nontrivial.mp fun _ ↦ hX inferInstance
    simpa only [ENNReal.ofReal_one, one_pow, one_mul] using ge_of_tendsto
      (tendsto_ennreal_add_inv_pow_mul 1 n (polarizationConst_real_ne_top n))
      (Eventually.of_forall fun k : ℕ ↦ by
        obtain ⟨G, _, hG_dim, hG_eq, hG_dist⟩ :=
          exists_submodule_banachMazurDist_lt_of_not_finiteDimensional
            hXdual n (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
        have : Nonempty (E₂ ≃L[ℝ] G) := hG_eq
        have : Nontrivial E₂ := ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0,
          fun h ↦ by simpa using congrArg (fun v ↦ v ⟨0, hn⟩) h⟩⟩
        have : Nontrivial G := by rw [← Module.finrank_pos_iff (R := ℝ), hG_dim]; exact hn
        obtain ⟨T, hT⟩ := (banachMazurDist_lt_iff (𝕜 := ℝ) (E := E₂) (F := G)).mp hG_dist
        have hT_pos := continuousLinearEquiv_opNorm_pos T
        refine (polarizationConst_le_mul_of_pullback (continuousLinearEquiv_opNorm_pos T.symm)
            hT_pos (lt_of_lt_of_le zero_lt_one (one_le_polarizationConst (X := X) n))
            fun φ ↦ ?_).trans ?_
        · let u : Fin n → E₂ := fun i ↦ (toDual ℝ E₂).symm (φ i)
          let ψ : Fin n → StrongDual ℝ X := fun i ↦ (T (u i)).1
          refine ⟨ψ, fun i ↦ (by simp [u] : ‖φ i‖ = ‖T.symm (T (u i))‖).trans_le
            ((T.symm : G →L[ℝ] E₂).le_opNorm _), iSup_closedBall_prod_le_of_scaled hT_pos.le
            (fun i x ↦ ψ i x) (fun i y ↦ φ i y) fun x hx ↦ ?_⟩
          let fx : StrongDual ℝ E₂ :=
            (ContinuousLinearMap.apply ℝ ℝ x).comp (G.subtypeL.comp (T : E₂ →L[ℝ] G))
          let wx := (toDual ℝ E₂).symm fx
          have hfx : ‖fx‖ ≤ ‖(T : E₂ →L[ℝ] G)‖ := ContinuousLinearMap.opNorm_le_bound _
            (norm_nonneg _) fun w ↦ ((T w).1.le_opNorm x).trans <| (mul_le_of_le_one_right
              (norm_nonneg _) (mem_closedBall_zero_iff.mp hx)).trans ((T : E₂ →L[ℝ] G).le_opNorm w)
          refine ⟨‖(T : E₂ →L[ℝ] G)‖⁻¹ • wx, ?_, fun i ↦ ?_⟩
          · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT_pos.le)]
            exact (mul_le_mul_of_nonneg_left (by simpa [wx] using hfx)
              (inv_nonneg.mpr hT_pos.le)).trans_eq (inv_mul_cancel₀ hT_pos.ne')
          · have h12 : ψ i x = φ i wx := by
              change fx (u i) = _
              rw [show fx (u i) = ⟪wx, u i⟫ from by
                  simp [wx, toDual_symm_apply], real_inner_comm]
              simp [u, toDual_symm_apply]
            rw [h12, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hT_pos.ne', one_mul]
        · rw [mul_comm ‖(T.symm : G →L[ℝ] E₂)‖]
          exact mul_le_mul_left (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hT.le) n) _)

private lemma polarizationConst_euclidean_fin_le_of_le {m n : ℕ} (hmn : m ≤ n) (k : ℕ) :
    polarizationConst ℝ k (EuclideanSpace ℝ (Fin m)) ≤
      polarizationConst ℝ k (EuclideanSpace ℝ (Fin n)) := by
  let ι : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun j : Fin n ↦ if h : j.1 < m then x ⟨j.1, h⟩ else 0
      map_add' := fun x y ↦ by ext j; dsimp; split_ifs <;> simp
      map_smul' := fun c x ↦ by ext j; dsimp; split_ifs <;> simp
      norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        simp only [EuclideanSpace.norm_sq_eq]
        have hs : (∑ j : Fin n, ‖if h : j.1 < m then x ⟨j.1, h⟩ else 0‖ ^ 2) =
            ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j.1 < m,
              ‖if h : j.1 < m then x ⟨j.1, h⟩ else 0‖ ^ 2 := by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
        refine hs.trans (Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ hab ↦ Fin.ext (Fin.mk.inj hab))
          (fun i _ ↦ ⟨Fin.castLE hmn i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
          (fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2])) }
  rw [LinearIsometryEquiv.polarizationConst_congr ι.equivRange k]
  exact @InnerProductSpace.polarizationConst_submodule_le (EuclideanSpace ℝ (Fin n)) _ _
    (LinearMap.range ι.toLinearMap) inferInstance k

private lemma polarizationConst_le_rpow_mul_euclidean_of_finrank_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {n : ℕ}
    (hdim : Module.finrank ℝ X ≤ n) : polarizationConst ℝ n X ≤
      (n : ℝ≥0∞) ^ ((n : ℝ) / 2) * polarizationConst ℝ n (EuclideanSpace ℝ (Fin n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · set m := Module.finrank ℝ X
    rcases Nat.eq_zero_or_pos m with hm0 | _
    · have : Subsingleton X := Module.finrank_zero_iff.mp hm0
      rw [polarizationConst_eq_zero_of_subsingleton hn]; exact bot_le
    · have hdist : banachMazurDist ℝ (EuclideanSpace ℝ (Fin m)) X ≤ √(m : ℝ) := by
        rw [banachMazurDist_comm]; exact banachMazurDist_euclideanSpace_le_sqrt_finrank
      have hrpow_eq : (ENNReal.ofReal √(n : ℝ)) ^ n = (n : ℝ≥0∞) ^ ((n : ℝ) / 2) := by
        rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg n), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
          ← Real.rpow_mul (Nat.cast_nonneg n), mul_comm (1 / 2 : ℝ), mul_one_div,
          ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg n) (by positivity),
          ENNReal.ofReal_natCast]
      exact ((polarizationConst_le_banachMazurDist_mul
          ⟨ContinuousLinearEquiv.ofFinrankEq (by simp [m])⟩ n).trans
        (mul_le_mul' (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hdist.trans
          (Real.sqrt_le_sqrt (Nat.cast_le.mpr hdim)))) n)
          (polarizationConst_euclidean_fin_le_of_le hdim n))).trans_eq (by rw [hrpow_eq])

/-- **John-ellipsoid Euclidean upper comparison**: for every real normed space `X` and `n : ℕ`,
`polarizationConst ℝ n X ≤ n ^ (n / 2) * polarizationConst ℝ n ℓ_2^n`. -/
theorem NormedSpace.polarizationConst_le_rpow_mul_euclidean {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (n : ℕ) : polarizationConst ℝ n X ≤
      (n : ℝ≥0∞) ^ ((n : ℝ) / 2) * polarizationConst ℝ n (EuclideanSpace ℝ (Fin n)) :=
  (polarizationConst_le_iSup_finiteDimensional n).trans <| iSup_le fun ⟨S, hS, hd⟩ ↦
    @polarizationConst_le_rpow_mul_euclidean_of_finrank_le S _ _ hS n hd

end SubspaceAndTransfer

/-! ### 4. Real Hilbert Polarization Conjectures and Zhao's Unconditional Bound -/

namespace InnerProductSpace

open PaperLib.NormedSpace

/-- The `n`-th real Hilbert polarization conjecture. -/
@[expose] def RealPolarizationConjectureAt (n : ℕ) : Prop :=
  ∀ u : Fin n → EuclideanSpace ℝ (Fin n), (∀ i, ‖u i‖ = 1) →
    ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧ (n : ℝ) ^ (-(n : ℝ) / 2) ≤ ∏ i, |⟪u i, v⟫|

/-- Unfolding lemma for `PaperLib.InnerProductSpace.RealPolarizationConjectureAt`. -/
theorem realPolarizationConjectureAt_def (n : ℕ) : RealPolarizationConjectureAt n ↔
    ∀ u : Fin n → EuclideanSpace ℝ (Fin n), (∀ i, ‖u i‖ = 1) → ∃ v : EuclideanSpace ℝ (Fin n),
      ‖v‖ = 1 ∧ (n : ℝ) ^ (-(n : ℝ) / 2) ≤ ∏ i, |⟪u i, v⟫| := Iff.rfl

/-- The global real Hilbert polarization conjecture across all positive dimensions `n ≥ 1`. -/
@[expose] def RealPolarizationConjecture : Prop := ∀ n : ℕ, 0 < n → RealPolarizationConjectureAt n

/-- Unfolding lemma for `PaperLib.InnerProductSpace.RealPolarizationConjecture`. -/
theorem realPolarizationConjecture_def :
    RealPolarizationConjecture ↔ ∀ n : ℕ, 0 < n → RealPolarizationConjectureAt n := Iff.rfl

/-- The `n`-th inverse-square real polarization conjecture. -/
@[expose] def InverseSquarePolarizationConjectureAt (n : ℕ) : Prop :=
  ∀ u : Fin n → EuclideanSpace ℝ (Fin n), (∀ i, ‖u i‖ = 1) →
    ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧ (∀ i, ⟪u i, v⟫ ≠ 0) ∧
      ∑ i, (⟪u i, v⟫ ^ 2)⁻¹ ≤ (n : ℝ) ^ 2

/-- Unfolding lemma for `PaperLib.InnerProductSpace.InverseSquarePolarizationConjectureAt`. -/
theorem inverseSquarePolarizationConjectureAt_def (n : ℕ) :
    InverseSquarePolarizationConjectureAt n ↔
      ∀ u : Fin n → EuclideanSpace ℝ (Fin n), (∀ i, ‖u i‖ = 1) →
        ∃ v : EuclideanSpace ℝ (Fin n),
          ‖v‖ = 1 ∧ (∀ i, ⟪u i, v⟫ ≠ 0) ∧ ∑ i, (⟪u i, v⟫ ^ 2)⁻¹ ≤ (n : ℝ) ^ 2 := Iff.rfl

/-- The global inverse-square real polarization conjecture across all dimensions `n ≥ 1`. -/
@[expose] def InverseSquarePolarizationConjecture : Prop :=
  ∀ n : ℕ, 0 < n → InverseSquarePolarizationConjectureAt n

/-- Unfolding lemma for `PaperLib.InnerProductSpace.InverseSquarePolarizationConjecture`. -/
theorem inverseSquarePolarizationConjecture_def : InverseSquarePolarizationConjecture ↔
    ∀ n : ℕ, 0 < n → InverseSquarePolarizationConjectureAt n := Iff.rfl

/-- **Zhao's unconditional real Hilbert polarization lower bound**. -/
theorem exists_unit_sin_pi_div_two_mul_pow_le_prod_abs_inner {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (hn : 0 < n) (u : Fin n → E)
    (hu : ∀ i, ‖u i‖ = 1) :
    ∃ v : E, ‖v‖ = 1 ∧ Real.sin (Real.pi / (2 * n)) ^ n ≤ ∏ i, |⟪u i, v⟫| := by
  obtain ⟨v, hv_norm, hv_ge⟩ := exists_unit_abs_inner_ge_sin_pi_div_two_mul hn u hu
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsin_nn : 0 ≤ Real.sin (Real.pi / (2 * n)) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by positivity) ((div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos]))
  exact ⟨v, hv_norm, (by simp : Real.sin (Real.pi / (2 * n)) ^ n =
      ∏ _ : Fin n, Real.sin (Real.pi / (2 * n))).trans_le
    (Finset.prod_le_prod₀ (fun _ _ ↦ hsin_nn) fun i _ ↦ hv_ge i)⟩

/-- Unconditional `n = 1` base case of `RealPolarizationConjectureAt`. -/
theorem realPolarizationConjectureAt_one : RealPolarizationConjectureAt 1 := fun u hu ↦
  ⟨u 0, hu 0, by simp [hu 0]⟩

/-- Unconditional `n = 2` base case of `RealPolarizationConjectureAt` from Zhao's zone bound. -/
theorem realPolarizationConjectureAt_two : RealPolarizationConjectureAt 2 := fun u hu ↦ by
  obtain ⟨v, hv_norm, hv_prod⟩ :=
    exists_unit_sin_pi_div_two_mul_pow_le_prod_abs_inner (by norm_num : 0 < 2) u hu
  refine ⟨v, hv_norm, le_trans ?_ hv_prod⟩
  norm_num [show Real.pi / (2 * (2 : ℝ)) = Real.pi / 4 by ring, Real.sin_pi_div_four,
    show (2 : ℝ) ^ (-(2 : ℝ) / 2) = 2⁻¹ by norm_num, div_pow]

/-- Unconditional `n = 1` base case of `InverseSquarePolarizationConjectureAt`. -/
theorem inverseSquarePolarizationConjectureAt_one : InverseSquarePolarizationConjectureAt 1 :=
  fun u hu ↦ ⟨u 0, hu 0,
    fun i ↦ by rw [Fin.eq_zero i, real_inner_self_eq_norm_sq, hu 0]; norm_num, by simp [hu 0]⟩

/-- Unconditional `n = 2` base case of `InverseSquarePolarizationConjectureAt`. -/
theorem inverseSquarePolarizationConjectureAt_two : InverseSquarePolarizationConjectureAt 2 :=
  fun u hu ↦ by
  obtain ⟨v, hv_norm, hv_ge⟩ :=
    exists_unit_abs_inner_ge_sin_pi_div_two_mul (by norm_num : 0 < 2) u hu
  have hsq : ∀ i : Fin 2, 1 / 2 ≤ ⟪u i, v⟫ ^ 2 := fun i ↦ by
    have hi := hv_ge i
    rw [show Real.pi / (2 * ((2 : ℕ) : ℝ)) = Real.pi / 4 by norm_num, Real.sin_pi_div_four] at hi
    have h2 := pow_le_pow_left₀ (by positivity) hi 2
    rw [sq_abs, div_pow, Real.sq_sqrt (by norm_num)] at h2; linarith
  exact ⟨v, hv_norm, fun i h0 ↦ by linarith [hsq i, show ⟪u i, v⟫ ^ 2 = 0 by simp [h0]],
    (Finset.sum_le_sum fun i _ ↦ inv_le_of_inv_le₀ (by norm_num : (0 : ℝ) < 2)
      (by linarith [hsq i] : (2 : ℝ)⁻¹ ≤ ⟪u i, v⟫ ^ 2)).trans (by norm_num)⟩

/-- **AM–GM implication**: the inverse-square polarization conjecture at `n > 0` implies
`RealPolarizationConjectureAt n`. -/
theorem inverseSquare_implies_realPolarization {n : ℕ} (hn : 0 < n)
    (h : InverseSquarePolarizationConjectureAt n) : RealPolarizationConjectureAt n := by
  intro u hu; obtain ⟨v, hv_norm, hv_ne, hv_sum⟩ := h u hu; refine ⟨v, hv_norm, ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hprod_inv : ((∏ i : Fin n, |⟪u i, v⟫|) ^ 2)⁻¹ ≤ (n : ℝ) ^ n := by
    have h1 := amgm_prod_pow_le hn (fun i ↦ inv_nonneg.mpr (sq_nonneg ⟪u i, v⟫)) hv_sum
    rw [show ((n : ℝ) ^ 2 / n) ^ n = (n : ℝ) ^ n by congr 1; field_simp [hn_pos.ne']] at h1
    refine le_trans (le_of_eq ?_) h1; rw [← Finset.prod_pow, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [sq_abs]
  have hprod_pos : 0 < ∏ i : Fin n, |⟪u i, v⟫| := Finset.prod_pos fun i _ ↦ abs_pos.mpr (hv_ne i)
  have hsqrt := Real.sqrt_le_sqrt <|
    show (n : ℝ) ^ (-(n : ℝ)) ≤ (∏ i : Fin n, |⟪u i, v⟫|) ^ 2 by
      rw [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_natCast]
      exact (inv_le_comm₀ (pow_pos hprod_pos 2) (pow_pos hn_pos n)).mp hprod_inv
  rwa [Real.sqrt_sq hprod_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n),
    show -(n : ℝ) * (1 / 2) = -(n : ℝ) / 2 by ring] at hsqrt

/-- Unconditional lower bound `n ^ (n / 2) ≤ polarizationConst ℝ n (EuclideanSpace ℝ (Fin n))`
witnessed by the standard orthonormal basis. -/
theorem rpow_le_polarizationConst_euclidean (n : ℕ) : (n : ℝ≥0∞) ^ ((n : ℝ) / 2) ≤
    polarizationConst ℝ n (EuclideanSpace ℝ (Fin n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let φ : Fin n → StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
      fun i ↦ toDual ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace.single i (1 : ℝ))
    refine le_polarizationConst_of_unit_iSup
      (ENNReal.rpow_pos (Nat.cast_pos.mpr hn) (ENNReal.natCast_ne_top n)).ne'
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.natCast_ne_top n))
      φ (fun i ↦ by simp [φ, PiLp.norm_single]) (iSup₂_le fun x hx ↦ ?_)
    refine (ENNReal.ofReal_le_ofReal ?_).trans_eq (ennreal_ofReal_rpow_neg_div_two hn)
    have hx2 : ∑ i : Fin n, x i ^ 2 ≤ 1 := by
      have h := pow_le_pow_left₀ (norm_nonneg x) (mem_closedBall_zero_iff.mp hx) 2
      rw [EuclideanSpace.norm_sq_eq] at h; simpa [Real.norm_eq_abs, sq_abs] using h
    refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans_le (prod_abs_le_rpow_of_sum_sq_le_one hn hx2)
    simp [φ, toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Pi.single_apply, Real.norm_eq_abs]

/-- Conditional upper bound: `RealPolarizationConjectureAt n` implies
`polarizationConst ℝ n (EuclideanSpace ℝ (Fin n)) ≤ n ^ (n / 2)` for `n > 0`. -/
theorem polarizationConst_euclidean_le_of_realPolarizationConjectureAt {n : ℕ} (hn : 0 < n)
    (h : RealPolarizationConjectureAt n) : polarizationConst ℝ n (EuclideanSpace ℝ (Fin n)) ≤
      (n : ℝ≥0∞) ^ ((n : ℝ) / 2) := by
  refine polarizationConst_le_of_forall_unit
    (ENNReal.rpow_pos (Nat.cast_pos.mpr hn) (ENNReal.natCast_ne_top n)) fun φ hφ ↦ ?_
  let u : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (φ i)
  obtain ⟨v, hv_norm, hv_prod⟩ := h u fun i ↦ by simpa [u] using hφ i
  have hprod_φ : (n : ℝ) ^ (-(n : ℝ) / 2) ≤ ∏ i : Fin n, ‖φ i v‖ := hv_prod.trans_eq
    (Finset.prod_congr rfl fun i _ ↦ by simp [u, toDual_symm_apply, Real.norm_eq_abs])
  have hB := (ENNReal.ofReal_le_ofReal hprod_φ).trans (le_iSup₂ (f := fun x _ ↦
    ENNReal.ofReal (∏ i : Fin n, ‖φ i x‖)) v (mem_closedBall_zero_iff.mpr hv_norm.le))
  rw [show (1 : ℝ≥0∞) = (n : ℝ≥0∞) ^ ((n : ℝ) / 2) *
      ENNReal.ofReal ((n : ℝ) ^ (-(n : ℝ) / 2)) by
    rw [ennreal_ofReal_rpow_neg_div_two hn, ENNReal.mul_inv_cancel
      (ENNReal.rpow_pos (Nat.cast_pos.mpr hn) (ENNReal.natCast_ne_top n)).ne'
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.natCast_ne_top n))]]
  exact mul_le_mul_right hB _

end InnerProductSpace

namespace NormedSpace

/-- For every infinite-dimensional real normed space `X`,
`asymptoticPolarizationConst ℝ X = ⊤`. -/
theorem asymptoticPolarizationConst_eq_top_of_not_finiteDimensional {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (hX : ¬ FiniteDimensional ℝ X) :
    asymptoticPolarizationConst ℝ X = ⊤ := by
  rw [asymptoticPolarizationConst_def]
  by_contra htop
  set L := Filter.limsup (fun k : ℕ ↦ (polarizationConst ℝ k X) ^ (1 / (k : ℝ))) Filter.atTop
  have hlt : L < L + 1 := ENNReal.lt_add_right htop one_ne_zero
  have hL1 : L + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨htop, ENNReal.one_ne_top⟩
  have hsq_top : (L + 1) ^ (2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hL1
  have hle : L + 1 ≤ L := by
    refine Filter.le_limsup_of_frequently_le ?_
    let N : ℕ := max 1 (Nat.ceil (((L + 1) ^ (2 : ℝ)).toReal))
    refine (Filter.eventually_ge_atTop N).frequently.mono fun k hk ↦ ?_
    have hk_pos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hk)
    have hceil : ((L + 1) ^ (2 : ℝ)).toReal ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hk))
    have h1 : L + 1 ≤ (k : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
      have hsq : (L + 1) ^ (2 : ℝ) ≤ (k : ℝ≥0∞) := by
        simpa only [ENNReal.ofReal_toReal hsq_top, ENNReal.ofReal_natCast] using
          ENNReal.ofReal_le_ofReal hceil
      have hhalf := ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
      simpa only [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
        ENNReal.rpow_one] using hhalf
    have h2 : (k : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤ (polarizationConst ℝ k X) ^ (1 / (k : ℝ)) := by
      have hpow : (k : ℝ≥0∞) ^ ((k : ℝ) / 2) ≤ polarizationConst ℝ k X :=
        (InnerProductSpace.rpow_le_polarizationConst_euclidean k).trans
          (polarizationConst_euclidean_le_of_not_finiteDimensional hX k)
      have hexp : (k : ℝ) / 2 * (1 / (k : ℝ)) = 1 / 2 := by
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
        field_simp [hk0]
      simpa only [← ENNReal.rpow_mul, hexp] using
        ENNReal.rpow_le_rpow hpow (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
    exact h1.trans h2
  exact absurd (hlt.trans_le hle) (lt_irrefl L)

end NormedSpace

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

open PaperLib.NormedSpace PaperLib.InnerProductSpace

/-- Equality sharpness for the real Hilbert polarization bound on an orthonormal basis. -/
theorem InnerProductSpace.prod_abs_inner_basisFun_le {n : ℕ} (hn : 0 < n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    ∏ i : Fin n, |⟪EuclideanSpace.basisFun (Fin n) ℝ i, v⟫| ≤ (n : ℝ) ^ (-(n : ℝ) / 2) := by
  have hv2 : ∑ i : Fin n, v i ^ 2 ≤ 1 := by
    have h := congrArg (· ^ 2) hv; rw [EuclideanSpace.norm_sq_eq] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.le
  exact (Finset.prod_congr rfl fun i _ ↦ by
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Pi.single_apply]).trans_le (prod_abs_le_rpow_of_sum_sq_le_one hn hv2)

/-- Equality witness for `RealPolarizationConjectureAt n` (`0 < n`): the diagonal unit vector
attains `∏ i, |⟪EuclideanSpace.basisFun (Fin n) ℝ i, v⟫| = n ^ (-n / 2)`. -/
theorem InnerProductSpace.exists_unit_prod_abs_inner_basisFun_eq {n : ℕ} (hn : 0 < n) :
    ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧
      ∏ i : Fin n, |⟪EuclideanSpace.basisFun (Fin n) ℝ i, v⟫| = (n : ℝ) ^ (-(n : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ : Fin n ↦ (√(n : ℝ))⁻¹
  have hsq : ‖v‖ ^ 2 = 1 := by
    simp [v, EuclideanSpace.norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg n), hn_pos.ne']
  refine ⟨v, by nlinarith [norm_nonneg v], ?_⟩
  have heval : ∀ i : Fin n, |⟪EuclideanSpace.basisFun (Fin n) ℝ i, v⟫| = (√(n : ℝ))⁻¹ :=
    fun i ↦ by
      rw [show ⟪EuclideanSpace.basisFun (Fin n) ℝ i, v⟫ = (√(n : ℝ))⁻¹ by
        simp [v, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct, Pi.single_apply], abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg n))]
  rw [Finset.prod_congr rfl fun i _ ↦ heval i, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_neg (Nat.cast_nonneg n), ← Real.rpow_mul (Nat.cast_nonneg n)]
  congr 1; ring

/-- Degenerate `n = 0` refutation showing sharpness of `0 < n` in `RealPolarizationConjecture`. -/
theorem InnerProductSpace.not_realPolarizationConjectureAt_zero :
    ¬ RealPolarizationConjectureAt 0 := fun h ↦ by
  obtain ⟨v, hv, _⟩ := h Fin.elim0 (fun i ↦ i.elim0)
  have h0 : ‖v‖ = 0 := by simp [Subsingleton.elim v 0]
  linarith

/-- Exact evaluation on $\ell_1^2$: `polarizationConst ℝ 2 (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) = 4`. -/
theorem NormedSpace.polarizationConst_piLp_one_fin_two :
    polarizationConst ℝ 2 (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) = 4 := by
  simpa [show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num] using polarizationConst_piLp_one 2

/-- Exact evaluation on $\ell_2^2$: `polarizationConst ℝ 2 (EuclideanSpace ℝ (Fin 2)) = 2`. -/
theorem NormedSpace.polarizationConst_euclidean_fin_two :
    polarizationConst ℝ 2 (EuclideanSpace ℝ (Fin 2)) = 2 := by
  refine le_antisymm ?_ (by simpa using rpow_le_polarizationConst_euclidean 2)
  simpa using polarizationConst_euclidean_le_of_realPolarizationConjectureAt
    (by norm_num : 0 < 2) realPolarizationConjectureAt_two

/-- Strict separation witness between $\ell_2^2$ and $\ell_1^2$. -/
theorem NormedSpace.polarizationConst_euclidean_fin_two_lt_piLp_one_fin_two :
    polarizationConst ℝ 2 (EuclideanSpace ℝ (Fin 2)) <
      polarizationConst ℝ 2 (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := by
  rw [polarizationConst_euclidean_fin_two, polarizationConst_piLp_one_fin_two]; norm_num

end Witnesses

end PaperLib
