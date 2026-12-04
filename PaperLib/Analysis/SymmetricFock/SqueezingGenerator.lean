/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.TwoModeSqueezing

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Squeezing Generator, Sobolev Norms, Strong Derivative, and Quadratic Bogoliubov Laws

Defines the shifted number operator `SymmetricFock.shiftNumberSchwartz` and Sobolev norms
`SymmetricFock.sobolevNorm` on `SymmetricFock.SchwartzFock H`, the anti-Hermitian two-mode
squeezing generator `SymmetricFock.squeezeGenSchwartz` ($\hat K = \hat a_0^\dagger \hat a_1^\dagger
- \hat a_0 \hat a_1$), proves strong differentiability of `SymmetricFock.twoModeSqueezeOp t` on
the Schwartz Fock core (`SymmetricFock.hasDerivAt_twoModeSqueezeOp_zero` and
`SymmetricFock.hasDerivAt_twoModeSqueezeOp`), and derives the quadratic Bogoliubov conjugation
formulas for `twoModeNumber` and two-mode Jordan--Schwinger bilinears.

## Main declarations

* `SymmetricFock.shiftNumberSchwartz`, `SymmetricFock.coe_shiftNumberSchwartz`,
  `SymmetricFock.sobolevNorm`, `SymmetricFock.sobolevNorm_nonneg`,
  `SymmetricFock.norm_coe_le_sobolevNorm`
* `SymmetricFock.squeezeGenSchwartz`, `SymmetricFock.inner_squeezeGenSchwartz_left`,
  `SymmetricFock.twoModeSqueezeSchwartz_conj_squeezeGenSchwartz`,
  `SymmetricFock.twoModeSqueezeSchwartz_comm_squeezeGenSchwartz`
* `SymmetricFock.hasDerivAt_twoModeSqueezeOp_zero`, `SymmetricFock.hasDerivAt_twoModeSqueezeOp`,
  `SymmetricFock.norm_twoModeSqueezeOp_sub_self_le`,
  `SymmetricFock.norm_twoModeSqueezeOp_sub_self_sub_smul_le`
* `SymmetricFock.twoModeSqueezeSchwartz_conj_create_zero_annihil_one`,
  `SymmetricFock.twoModeSqueezeSchwartz_conj_create_one_annihil_zero`,
  `SymmetricFock.twoModeSqueezeSchwartz_conj_number_diff`,
  `SymmetricFock.twoModeSqueezeSchwartz_conj_number_sum`
-/

public section

noncomputable section

open Complex Filter Metric Set Submodule
open scoped ComplexConjugate InnerProductSpace Real Topology

namespace SymmetricFock

open PaperLib.SymmetricFock

section SobolevNorm

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Polynomial growth bound for the shifted-number Fock weight `n ↦ ((n + 1 : ℕ) : ℂ) ^ m`. -/
theorem shiftNumberWeight_bound (m : ℕ) :
    ∃ C k, ∀ n : ℕ, ‖(((n + 1 : ℕ) : ℂ) ^ m)‖ ≤ C * (n + 1 : ℝ) ^ k :=
  ⟨1, m, fun n ↦ by
    rw [norm_pow, Complex.norm_natCast, Nat.cast_add, Nat.cast_one, one_mul]⟩

/-- Shifted number power operator $(N + I)^m$ on `SchwartzFock H`. -/
def shiftNumberSchwartz (m : ℕ) : SchwartzFock H →ₗ[ℂ] SchwartzFock H :=
  fockWeightSchwartz (fun n ↦ ((n + 1 : ℕ) : ℂ) ^ m) (shiftNumberWeight_bound m)

/-- Coercion formula for `shiftNumberSchwartz m` into `SymFock H`. -/
theorem coe_shiftNumberSchwartz (m : ℕ) (Ψ : SchwartzFock H) :
    (shiftNumberSchwartz (H := H) m Ψ : SymFock H) =
      fockWeightOp (H := H) (fun n ↦ ((n + 1 : ℕ) : ℂ) ^ m)
        ⟨Ψ.1, schwartzFock_le_fockWeightDomain _ (shiftNumberWeight_bound m) Ψ.2⟩ := by rfl

@[simp] theorem shiftNumberSchwartz_zero (Ψ : SchwartzFock H) :
    shiftNumberSchwartz 0 Ψ = Ψ := by
  apply Subtype.ext
  refine lp.ext (funext fun n ↦ ?_)
  change (shiftNumberSchwartz 0 Ψ : SymFock H) n = (Ψ : SymFock H) n
  rw [coe_shiftNumberSchwartz, fockWeightOp_apply]
  simp

/-- Sector-wise evaluation of `shiftNumberSchwartz m`. -/
theorem shiftNumberSchwartz_apply_sector (m : ℕ) (Ψ : SchwartzFock H) (n : ℕ) :
    (shiftNumberSchwartz (H := H) m Ψ : SymFock H) n = (((n + 1 : ℕ) : ℂ) ^ m) • Ψ.1 n := by
  rw [coe_shiftNumberSchwartz, fockWeightOp_apply]

/-- Order-$m$ Fock Sobolev norm `‖(N + I)^m Ψ‖` on `SchwartzFock H`. -/
def sobolevNorm (m : ℕ) (Ψ : SchwartzFock H) : ℝ :=
  ‖(shiftNumberSchwartz m Ψ : SymFock H)‖

/-- Unfolding lemma for `sobolevNorm`. -/
theorem sobolevNorm_def (m : ℕ) (Ψ : SchwartzFock H) :
    sobolevNorm m Ψ = ‖(shiftNumberSchwartz m Ψ : SymFock H)‖ := by rfl

theorem sobolevNorm_nonneg (m : ℕ) (Ψ : SchwartzFock H) : 0 ≤ sobolevNorm m Ψ := by
  rw [sobolevNorm_def]; exact norm_nonneg _

@[simp] theorem sobolevNorm_zero (m : ℕ) : sobolevNorm m (0 : SchwartzFock H) = 0 := by
  rw [sobolevNorm_def, map_zero, Submodule.coe_zero, norm_zero]

theorem sobolevNorm_add_le (m : ℕ) (Ψ Φ : SchwartzFock H) :
    sobolevNorm m (Ψ + Φ) ≤ sobolevNorm m Ψ + sobolevNorm m Φ := by
  rw [sobolevNorm_def, sobolevNorm_def, sobolevNorm_def, map_add, Submodule.coe_add]
  exact norm_add_le _ _

theorem sobolevNorm_smul (m : ℕ) (c : ℂ) (Ψ : SchwartzFock H) :
    sobolevNorm m (c • Ψ) = ‖c‖ * sobolevNorm m Ψ := by
  rw [sobolevNorm_def, sobolevNorm_def, map_smul, Submodule.coe_smul]; exact norm_smul c _

private lemma symFock_norm_sq_eq_tsum (Φ : SymFock H) : ‖Φ‖ ^ 2 = ∑' n : ℕ, ‖Φ n‖ ^ 2 := by
  have h := congrArg Complex.re (lp.inner_eq_tsum Φ Φ)
  have hl : (⟪Φ, Φ⟫_ℂ).re = ‖Φ‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; change (((‖Φ‖ : ℂ) ^ 2).re) = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hr : (∑' n : ℕ, ⟪Φ n, Φ n⟫_ℂ).re = ∑' n : ℕ, ‖Φ n‖ ^ 2 := by
    rw [Complex.re_tsum (lp.summable_inner Φ Φ)]
    refine tsum_congr fun n ↦ ?_
    rw [inner_self_eq_norm_sq_to_K]; change (((‖Φ n‖ : ℂ) ^ 2).re) = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  exact hl.symm.trans (h.trans hr)

/-- Comparison between the $L^2$ Fock norm and `sobolevNorm m`. -/
theorem norm_coe_le_sobolevNorm (m : ℕ) (Ψ : SchwartzFock H) :
    ‖(Ψ : SymFock H)‖ ≤ sobolevNorm m Ψ := by
  rw [sobolevNorm_def, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    symFock_norm_sq_eq_tsum, symFock_norm_sq_eq_tsum]
  have hs1 : Summable fun n : ℕ ↦ ‖(Ψ : SymFock H) n‖ ^ 2 := by
    simpa only [pow_zero, one_mul] using Ψ.2 0
  have hs2 : Summable fun n : ℕ ↦ ‖(shiftNumberSchwartz m Ψ : SymFock H) n‖ ^ 2 := by
    refine (summable_add_pow_mul_norm_sq_of_mem_schwartzFock Ψ.2 (2 * m)).congr fun n ↦ ?_
    rw [shiftNumberSchwartz_apply_sector, norm_smul, norm_pow, Complex.norm_natCast,
      Nat.cast_add, Nat.cast_one, mul_pow, ← pow_mul, mul_comm m 2]
  refine hasSum_le (fun n ↦ ?_) hs1.hasSum hs2.hasSum
  rw [shiftNumberSchwartz_apply_sector, norm_smul, norm_pow, Complex.norm_natCast, mul_pow]
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast Nat.succ_pos n)
  calc ‖Ψ.1 n‖ ^ 2 = 1 ^ 2 * ‖Ψ.1 n‖ ^ 2 := by ring
    _ ≤ (((n + 1 : ℕ) : ℝ) ^ m) ^ 2 * ‖Ψ.1 n‖ ^ 2 := by gcongr

end SobolevNorm

section SqueezingGenerator

/-- Anti-Hermitian two-mode squeezing generator
$\hat K = \hat a_0^\dagger \hat a_1^\dagger - \hat a_0 \hat a_1$ on
`SchwartzFock TwoModeOneParticle`. -/
def squeezeGenSchwartz :
    SchwartzFock TwoModeOneParticle →ₗ[ℂ] SchwartzFock TwoModeOneParticle :=
  twoModeCreate 0 ∘ₗ twoModeCreate 1 - twoModeAnnihil 0 ∘ₗ twoModeAnnihil 1

/-- Unfolding lemma for `squeezeGenSchwartz`. -/
theorem squeezeGenSchwartz_apply (Ψ : SchwartzFock TwoModeOneParticle) :
    squeezeGenSchwartz Ψ =
      twoModeCreate 0 (twoModeCreate 1 Ψ) - twoModeAnnihil 0 (twoModeAnnihil 1 Ψ) := by rfl

private lemma inner_twoModeCreate_left (j : Fin 2) (A B : SchwartzFock TwoModeOneParticle) :
    ⟪(twoModeCreate j A : SymFock TwoModeOneParticle), (B : SymFock TwoModeOneParticle)⟫_ℂ =
      ⟪(A : SymFock TwoModeOneParticle), (twoModeAnnihil j B : SymFock TwoModeOneParticle)⟫_ℂ :=
  ((@inner_conj_symm ℂ (SymFock TwoModeOneParticle) _ _ _ _ _).symm.trans
    (congrArg conj (inner_twoModeAnnihil_eq_inner_twoModeCreate j B A).symm)).trans
    (@inner_conj_symm ℂ (SymFock TwoModeOneParticle) _ _ _ _ _)

/-- Skew-symmetry of `squeezeGenSchwartz`:
`⟪K Ψ, Φ⟫_ℂ = -⟪Ψ, K Φ⟫_ℂ` on `SchwartzFock TwoModeOneParticle`. -/
theorem inner_squeezeGenSchwartz_left (Ψ Φ : SchwartzFock TwoModeOneParticle) :
    ⟪(squeezeGenSchwartz Ψ : SymFock TwoModeOneParticle), (Φ : SymFock TwoModeOneParticle)⟫_ℂ =
      -⟪(Ψ : SymFock TwoModeOneParticle),
        (squeezeGenSchwartz Φ : SymFock TwoModeOneParticle)⟫_ℂ := by
  have hcommA : twoModeAnnihil 1 (twoModeAnnihil 0 Φ) = twoModeAnnihil 0 (twoModeAnnihil 1 Φ) :=
    LinearMap.congr_fun (twoModeAnnihil_comm 1 0) Φ
  have hcommC : twoModeCreate 1 (twoModeCreate 0 Φ) = twoModeCreate 0 (twoModeCreate 1 Φ) :=
    LinearMap.congr_fun (twoModeCreate_comm 1 0) Φ
  have hc01 : ⟪(twoModeCreate 0 (twoModeCreate 1 Ψ) : SymFock TwoModeOneParticle),
        (Φ : SymFock TwoModeOneParticle)⟫_ℂ =
      ⟪(Ψ : SymFock TwoModeOneParticle),
        (twoModeAnnihil 0 (twoModeAnnihil 1 Φ) : SymFock TwoModeOneParticle)⟫_ℂ :=
    (inner_twoModeCreate_left 0 (twoModeCreate 1 Ψ) Φ).trans
      ((inner_twoModeCreate_left 1 Ψ (twoModeAnnihil 0 Φ)).trans
        (congrArg (fun v : SchwartzFock TwoModeOneParticle ↦
          ⟪(Ψ : SymFock TwoModeOneParticle), (v : SymFock TwoModeOneParticle)⟫_ℂ) hcommA))
  have ha01 : ⟪(twoModeAnnihil 0 (twoModeAnnihil 1 Ψ) : SymFock TwoModeOneParticle),
        (Φ : SymFock TwoModeOneParticle)⟫_ℂ =
      ⟪(Ψ : SymFock TwoModeOneParticle),
        (twoModeCreate 0 (twoModeCreate 1 Φ) : SymFock TwoModeOneParticle)⟫_ℂ :=
    (inner_twoModeAnnihil_eq_inner_twoModeCreate 0 (twoModeAnnihil 1 Ψ) Φ).trans
      ((inner_twoModeAnnihil_eq_inner_twoModeCreate 1 Ψ (twoModeCreate 0 Φ)).trans
        (congrArg (fun v : SchwartzFock TwoModeOneParticle ↦
          ⟪(Ψ : SymFock TwoModeOneParticle), (v : SymFock TwoModeOneParticle)⟫_ℂ) hcommC))
  rw [squeezeGenSchwartz_apply, squeezeGenSchwartz_apply, Submodule.coe_sub, Submodule.coe_sub,
    inner_sub_left, inner_sub_right, hc01, ha01]
  ring

private lemma twoModeSqueezeSchwartz_conj_comp
    (r : ℝ) (A B : SchwartzFock TwoModeOneParticle →ₗ[ℂ] SchwartzFock TwoModeOneParticle)
    (Ψ : SchwartzFock TwoModeOneParticle) :
    twoModeSqueezeSchwartz r (A (B (twoModeSqueezeSchwartz (-r) Ψ))) =
      twoModeSqueezeSchwartz r (A (twoModeSqueezeSchwartz (-r)
        (twoModeSqueezeSchwartz r (B (twoModeSqueezeSchwartz (-r) Ψ))))) := by
  rw [twoModeSqueezeSchwartz_comp, neg_add_cancel, twoModeSqueezeSchwartz_zero]

private lemma linearAlgebraicCancel_squeezeGen {M : Type*} [AddCommGroup M] [Module ℂ M]
    (u v : ℂ) (x₁ x₂ y₁ y₂ z₁ z₂ : M) :
    (u ^ 2 • x₁ - (u * v) • y₁ - (u * v) • z₁ + v ^ 2 • x₂) -
      (u ^ 2 • x₂ - (u * v) • y₂ - (u * v) • z₂ + v ^ 2 • x₁) =
      (u ^ 2 - v ^ 2) • x₁ - (u ^ 2 - v ^ 2) • x₂ +
        (u * v) • ((y₂ - y₁) - (z₁ - z₂)) := by
  simp only [sub_smul, smul_sub]
  abel

private lemma bilinear_expand_alg {M : Type*} [AddCommGroup M] [Module ℂ M]
    (a b : ℂ) (x₁ x₂ y₁ y₂ : M) :
    a • (a • x₁ - b • y₁) - b • (a • x₂ - b • y₂) =
      a ^ 2 • x₁ - (a * b) • x₂ - (a * b) • y₁ + b ^ 2 • y₂ := by
  rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, mul_comm b a, ← sq, ← sq]
  abel

private lemma conj_two_ops_expand
    (r : ℝ) (A₁ A₂ B₁ B₂ : SchwartzFock TwoModeOneParticle →ₗ[ℂ] SchwartzFock TwoModeOneParticle)
    (Ψ : SchwartzFock TwoModeOneParticle)
    (h1 : ∀ Φ, twoModeSqueezeSchwartz r (A₁ (twoModeSqueezeSchwartz (-r) Φ)) =
      (Real.cosh r : ℂ) • A₁ Φ - (Real.sinh r : ℂ) • B₁ Φ)
    (h2 : ∀ Φ, twoModeSqueezeSchwartz r (A₂ (twoModeSqueezeSchwartz (-r) Φ)) =
      (Real.cosh r : ℂ) • A₂ Φ - (Real.sinh r : ℂ) • B₂ Φ) :
    twoModeSqueezeSchwartz r (A₁ (A₂ (twoModeSqueezeSchwartz (-r) Ψ))) =
      (Real.cosh r : ℂ) ^ 2 • A₁ (A₂ Ψ) -
      ((Real.cosh r : ℂ) * (Real.sinh r : ℂ)) • A₁ (B₂ Ψ) -
      ((Real.cosh r : ℂ) * (Real.sinh r : ℂ)) • B₁ (A₂ Ψ) +
      (Real.sinh r : ℂ) ^ 2 • B₁ (B₂ Ψ) := by
  let u : ℂ := (Real.cosh r : ℂ)
  let v : ℂ := (Real.sinh r : ℂ)
  let L : SchwartzFock TwoModeOneParticle →ₗ[ℂ] SchwartzFock TwoModeOneParticle :=
    (twoModeSqueezeSchwartz r).toLinearMap ∘ₗ A₁ ∘ₗ (twoModeSqueezeSchwartz (-r)).toLinearMap
  have hL : ∀ w, L w = twoModeSqueezeSchwartz r (A₁ (twoModeSqueezeSchwartz (-r) w)) :=
    fun _ ↦ rfl
  have step1 := twoModeSqueezeSchwartz_conj_comp r A₁ A₂ Ψ
  have step2 : twoModeSqueezeSchwartz r (A₁ (twoModeSqueezeSchwartz (-r)
      (twoModeSqueezeSchwartz r (A₂ (twoModeSqueezeSchwartz (-r) Ψ))))) =
      L (u • A₂ Ψ - v • B₂ Ψ) :=
    (congrArg L (h2 Ψ))
  have step3 : L (u • A₂ Ψ - v • B₂ Ψ) = u • L (A₂ Ψ) - v • L (B₂ Ψ) := by
    rw [LinearMap.map_sub, LinearMap.map_smul, LinearMap.map_smul]
  have step4 : u • L (A₂ Ψ) - v • L (B₂ Ψ) =
      u • (u • A₁ (A₂ Ψ) - v • B₁ (A₂ Ψ)) - v • (u • A₁ (B₂ Ψ) - v • B₁ (B₂ Ψ)) :=
    congrArg₂ (· - ·) (congrArg (u • ·) (h1 (A₂ Ψ))) (congrArg (v • ·) (h1 (B₂ Ψ)))
  exact step1.trans (step2.trans (step3.trans (step4.trans
    (bilinear_expand_alg u v (A₁ (A₂ Ψ)) (A₁ (B₂ Ψ)) (B₁ (A₂ Ψ)) (B₁ (B₂ Ψ))))))

private lemma squeezeGen_cancel_alg {M : Type*} [AddCommGroup M] [Module ℂ M] (u v : ℂ)
    (x₁ x₁' x₂ x₂' y₁ y₂ z₁ z₂ w : M) (huv : u ^ 2 - v ^ 2 = 1) (hx₁ : x₁' = x₁)
    (hx₂ : x₂' = x₂) (hy : y₂ - y₁ = w) (hz : z₁ - z₂ = w) :
    (u ^ 2 • x₁ - (u * v) • y₁ - (u * v) • z₁ + v ^ 2 • x₂') -
      (u ^ 2 • x₂ - (u * v) • y₂ - (u * v) • z₂ + v ^ 2 • x₁') = x₁ - x₂ := by
  rw [hx₁, hx₂, linearAlgebraicCancel_squeezeGen u v x₁ x₂ y₁ y₂ z₁ z₂, huv, one_smul, one_smul,
    hy, hz, sub_self, smul_zero, add_zero]

/-- Conjugation of `squeezeGenSchwartz` by `twoModeSqueezeSchwartz r`:
$\hat U(r)\hat K\hat U(-r) = \hat K$. -/
theorem twoModeSqueezeSchwartz_conj_squeezeGenSchwartz (r : ℝ)
    (Ψ : SchwartzFock TwoModeOneParticle) :
    twoModeSqueezeSchwartz r (squeezeGenSchwartz (twoModeSqueezeSchwartz (-r) Ψ)) =
      squeezeGenSchwartz Ψ := by
  have hC := conj_two_ops_expand r (twoModeCreate 0) (twoModeCreate 1)
    (twoModeAnnihil 1) (twoModeAnnihil 0) Ψ
    (twoModeSqueezeSchwartz_conj_create_zero r) (twoModeSqueezeSchwartz_conj_create_one r)
  have hA := conj_two_ops_expand r (twoModeAnnihil 0) (twoModeAnnihil 1)
    (twoModeCreate 1) (twoModeCreate 0) Ψ
    (twoModeSqueezeSchwartz_conj_annihil_zero r) (twoModeSqueezeSchwartz_conj_annihil_one r)
  have hccr : ∀ j, twoModeAnnihil j (twoModeCreate j Ψ) - twoModeCreate j (twoModeAnnihil j Ψ) =
      Ψ := fun j ↦ by
    have h := LinearMap.congr_fun (twoModeAnnihil_comp_twoModeCreate_same j) Ψ
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply] at h
    exact sub_eq_iff_eq_add'.mpr h
  have hcommA : twoModeAnnihil 1 (twoModeAnnihil 0 Ψ) = twoModeAnnihil 0 (twoModeAnnihil 1 Ψ) :=
    LinearMap.congr_fun (twoModeAnnihil_comm 1 0) Ψ
  have hcommC : twoModeCreate 1 (twoModeCreate 0 Ψ) = twoModeCreate 0 (twoModeCreate 1 Ψ) :=
    LinearMap.congr_fun (twoModeCreate_comm 1 0) Ψ
  have hhyp : (Real.cosh r : ℂ) ^ 2 - (Real.sinh r : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq r
  have h1 : twoModeSqueezeSchwartz r (squeezeGenSchwartz (twoModeSqueezeSchwartz (-r) Ψ)) =
      twoModeSqueezeSchwartz r (twoModeCreate 0 (twoModeCreate 1 (twoModeSqueezeSchwartz (-r) Ψ))) -
      twoModeSqueezeSchwartz r
        (twoModeAnnihil 0 (twoModeAnnihil 1 (twoModeSqueezeSchwartz (-r) Ψ))) :=
    (congrArg (twoModeSqueezeSchwartz r) (squeezeGenSchwartz_apply _)).trans
      ((twoModeSqueezeSchwartz r).toLinearMap.map_sub _ _)
  have h3 := squeezeGen_cancel_alg (Real.cosh r : ℂ) (Real.sinh r : ℂ)
    (twoModeCreate 0 (twoModeCreate 1 Ψ)) (twoModeCreate 1 (twoModeCreate 0 Ψ))
    (twoModeAnnihil 0 (twoModeAnnihil 1 Ψ)) (twoModeAnnihil 1 (twoModeAnnihil 0 Ψ))
    (twoModeCreate 0 (twoModeAnnihil 0 Ψ)) (twoModeAnnihil 0 (twoModeCreate 0 Ψ))
    (twoModeAnnihil 1 (twoModeCreate 1 Ψ)) (twoModeCreate 1 (twoModeAnnihil 1 Ψ))
    Ψ hhyp hcommC hcommA (hccr 0) (hccr 1)
  exact h1.trans ((congrArg₂ (· - ·) hC hA).trans (h3.trans (squeezeGenSchwartz_apply Ψ).symm))

/-- Commutation of `twoModeSqueezeSchwartz r` and `squeezeGenSchwartz`. -/
theorem twoModeSqueezeSchwartz_comm_squeezeGenSchwartz (r : ℝ)
    (Ψ : SchwartzFock TwoModeOneParticle) :
    squeezeGenSchwartz (twoModeSqueezeSchwartz r Ψ) =
      twoModeSqueezeSchwartz r (squeezeGenSchwartz Ψ) := by
  have h := twoModeSqueezeSchwartz_conj_squeezeGenSchwartz r (twoModeSqueezeSchwartz r Ψ)
  rw [twoModeSqueezeSchwartz_comp, neg_add_cancel, twoModeSqueezeSchwartz_zero] at h
  exact h.symm

private lemma hasDerivAt_tanh (t : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh t)⁻¹ ^ 2) t := by
  have h := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · exact Real.tanh_eq_sinh_div_cosh s
  · have hsq : Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 := by
      simpa [sq] using Real.cosh_sq_sub_sinh_sq t
    rw [hsq, one_div, inv_pow]

private lemma inner_expVec_twoModeSqueezeOp_expVec (t : ℝ) (g : TwoModeOneParticle) :
    ⟪expVec g, twoModeSqueezeOp t (expVec g)⟫_ℂ =
      (Real.cosh t : ℂ)⁻¹ * Complex.exp
        (((‖g‖ ^ 2 : ℝ) : ℂ) / (Real.cosh t : ℂ) +
          (conj (g 0 * g 1) - g 0 * g 1) * (Real.tanh t : ℂ)) := by
  rw [twoModeSqueezeOp_expVec, ← twoModeBargmannEquiv_symm_bargmannExpVec g,
    twoModeBargmannEquiv.symm.inner_map_map]
  have heq : bargmannExpVec g =
      bargmannExpVec (WithLp.toLp 2 (fun j : Fin 2 ↦ conj (conj (g j)))) := by
    congr 1; ext j; simp
  rw [heq, ← multiBargmannFockSpace_apply_eq_inner, bargmannSqueezeVec_apply]
  have hnorm : g 0 * conj (g 0) + g 1 * conj (g 1) = ((‖g‖ ^ 2 : ℝ) : ℂ) := by
    have hsq := norm_sq_twoModeOneParticle g
    have h0 : g 0 * conj (g 0) = ((‖g 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have h1 : g 1 * conj (g 1) = ((‖g 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [h0, h1, ← Complex.ofReal_add, ← hsq]
  congr 1; congr 1
  calc (Real.cosh t : ℂ)⁻¹ * (g 0 * conj (g 0) + g 1 * conj (g 1)) +
        (Real.tanh t : ℂ) * conj (g 0) * conj (g 1) - (Real.tanh t : ℂ) * g 0 * g 1
      = (g 0 * conj (g 0) + g 1 * conj (g 1)) / (Real.cosh t : ℂ) +
          (conj (g 0 * g 1) - g 0 * g 1) * (Real.tanh t : ℂ) := by
        rw [map_mul, div_eq_inv_mul]; ring
    _ = ((‖g‖ ^ 2 : ℝ) : ℂ) / (Real.cosh t : ℂ) +
          (conj (g 0 * g 1) - g 0 * g 1) * (Real.tanh t : ℂ) := by
        rw [hnorm]

private lemma twoModeAnnihil_expVecSchwartz (j : Fin 2) (g : TwoModeOneParticle) :
    twoModeAnnihil j (expVecSchwartz g) = g j • expVecSchwartz g := by
  apply Subtype.ext
  change (annihilSchwartz (twoModeBasisVec j) (expVecSchwartz g) : SymFock _) = g j • expVec g
  have hsub : (⟨(expVecSchwartz g : SymFock TwoModeOneParticle),
      schwartzFock_le_numberOpSqrt_domain (expVecSchwartz g).2⟩ :
      (annihilOp (twoModeBasisVec j)).domain) =
      ⟨expVec g, expVec_mem_numberOpSqrt_domain g⟩ := Subtype.ext rfl
  rw [coe_annihilSchwartz, hsub, annihilOp_expVec, inner_twoModeBasisVec_left]

private lemma twoModeAnnihil_zero_one_expVecSchwartz (g : TwoModeOneParticle) :
    twoModeAnnihil 0 (twoModeAnnihil 1 (expVecSchwartz g)) = (g 0 * g 1) • expVecSchwartz g :=
  (congrArg (twoModeAnnihil 0) (twoModeAnnihil_expVecSchwartz 1 g)).trans
    (((twoModeAnnihil 0).map_smul (g 1) _).trans
      ((congrArg ((g 1) • ·) (twoModeAnnihil_expVecSchwartz 0 g)).trans
        ((smul_smul (g 1) (g 0) _).trans (congrArg (· • _) (mul_comm (g 1) (g 0))))))

private lemma twoModeSqueezeSchwartz_annihil_apply_aux (t : ℝ)
    (A B : SchwartzFock TwoModeOneParticle →ₗ[ℂ] SchwartzFock TwoModeOneParticle)
    (hconj : ∀ Φ, twoModeSqueezeSchwartz (-t) (A (twoModeSqueezeSchwartz (-(-t)) Φ)) =
      (Real.cosh (-t) : ℂ) • A Φ - (Real.sinh (-t) : ℂ) • B Φ)
    (Φ : SchwartzFock TwoModeOneParticle) :
    A (twoModeSqueezeSchwartz t Φ) =
      twoModeSqueezeSchwartz t ((Real.cosh t : ℂ) • A Φ + (Real.sinh t : ℂ) • B Φ) := by
  have hsub : ∀ (a b : ℂ) (x y : SchwartzFock TwoModeOneParticle),
      a • x - (-b) • y = a • x + b • y := fun a b x y ↦ by rw [neg_smul b y, sub_neg_eq_add]
  have h1 : (Real.cosh (-t) : ℂ) • A Φ - (Real.sinh (-t) : ℂ) • B Φ =
      (Real.cosh t : ℂ) • A Φ + (Real.sinh t : ℂ) • B Φ := by
    rw [Real.cosh_neg, Real.sinh_neg, Complex.ofReal_neg]; exact hsub _ _ _ _
  have h2 : twoModeSqueezeSchwartz (-t) (A (twoModeSqueezeSchwartz t Φ)) =
      (Real.cosh t : ℂ) • A Φ + (Real.sinh t : ℂ) • B Φ := by
    have hz := hconj Φ; rw [neg_neg] at hz; exact hz.trans h1
  have hlhs : twoModeSqueezeSchwartz t
      (twoModeSqueezeSchwartz (-t) (A (twoModeSqueezeSchwartz t Φ))) =
      A (twoModeSqueezeSchwartz t Φ) := by
    rw [twoModeSqueezeSchwartz_comp, add_neg_cancel, twoModeSqueezeSchwartz_zero]
  exact hlhs.symm.trans (congrArg (twoModeSqueezeSchwartz t) h2)

private lemma twoModeSqueezeSchwartz_annihil_zero_apply (t : ℝ)
    (Φ : SchwartzFock TwoModeOneParticle) :
    twoModeAnnihil 0 (twoModeSqueezeSchwartz t Φ) =
      twoModeSqueezeSchwartz t ((Real.cosh t : ℂ) • twoModeAnnihil 0 Φ +
        (Real.sinh t : ℂ) • twoModeCreate 1 Φ) :=
  twoModeSqueezeSchwartz_annihil_apply_aux t (twoModeAnnihil 0) (twoModeCreate 1)
    (twoModeSqueezeSchwartz_conj_annihil_zero (-t)) Φ

private lemma twoModeSqueezeSchwartz_annihil_one_apply (t : ℝ)
    (Φ : SchwartzFock TwoModeOneParticle) :
    twoModeAnnihil 1 (twoModeSqueezeSchwartz t Φ) =
      twoModeSqueezeSchwartz t ((Real.cosh t : ℂ) • twoModeAnnihil 1 Φ +
        (Real.sinh t : ℂ) • twoModeCreate 0 Φ) :=
  twoModeSqueezeSchwartz_annihil_apply_aux t (twoModeAnnihil 1) (twoModeCreate 0)
    (twoModeSqueezeSchwartz_conj_annihil_one (-t)) Φ

private lemma twoModeSqueezeSchwartz_create_zero_apply (t : ℝ)
    (Φ : SchwartzFock TwoModeOneParticle) :
    twoModeSqueezeSchwartz t (twoModeCreate 0 Φ) =
      (Real.cosh t : ℂ) • twoModeCreate 0 (twoModeSqueezeSchwartz t Φ) -
        (Real.sinh t : ℂ) • twoModeAnnihil 1 (twoModeSqueezeSchwartz t Φ) := by
  have hz := twoModeSqueezeSchwartz_conj_create_zero t (twoModeSqueezeSchwartz t Φ)
  rw [twoModeSqueezeSchwartz_comp, neg_add_cancel, twoModeSqueezeSchwartz_zero] at hz
  exact hz

private lemma twoModeSqueezeSchwartz_create_one_apply (t : ℝ)
    (Φ : SchwartzFock TwoModeOneParticle) :
    twoModeSqueezeSchwartz t (twoModeCreate 1 Φ) =
      (Real.cosh t : ℂ) • twoModeCreate 1 (twoModeSqueezeSchwartz t Φ) -
        (Real.sinh t : ℂ) • twoModeAnnihil 0 (twoModeSqueezeSchwartz t Φ) := by
  have hz := twoModeSqueezeSchwartz_conj_create_one t (twoModeSqueezeSchwartz t Φ)
  rw [twoModeSqueezeSchwartz_comp, neg_add_cancel, twoModeSqueezeSchwartz_zero] at hz
  exact hz

private lemma solve_squeeze_linear_eq {t : ℝ} {X E C₀ C₁ : ℂ}
    (h1 : X = (Real.cosh t : ℂ) * C₀ * E +
      (Real.sinh t : ℂ) * ((Real.cosh t : ℂ) * C₁ * E - (Real.sinh t : ℂ) * X)) :
    X = (C₀ / (Real.cosh t : ℂ) + (Real.tanh t : ℂ) * C₁) * E := by
  have hc_pos : (Real.cosh t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos t).ne'
  have hc_sq_pos : (Real.cosh t : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hc_pos
  have hhyp : (Real.cosh t : ℂ) ^ 2 = (Real.sinh t : ℂ) ^ 2 + 1 := by
    exact_mod_cast Real.cosh_sq t
  have htanh : (Real.tanh t : ℂ) = (Real.sinh t : ℂ) / (Real.cosh t : ℂ) := by
    exact_mod_cast Real.tanh_eq_sinh_div_cosh t
  have hsys : (Real.cosh t : ℂ) ^ 2 * X =
      (Real.cosh t : ℂ) * (C₀ + (Real.sinh t : ℂ) * C₁) * E := by
    rw [hhyp]
    calc ((Real.sinh t : ℂ) ^ 2 + 1) * X
        = X + (Real.sinh t : ℂ) ^ 2 * X := by ring
      _ = ((Real.cosh t : ℂ) * C₀ * E +
            (Real.sinh t : ℂ) * ((Real.cosh t : ℂ) * C₁ * E - (Real.sinh t : ℂ) * X)) +
            (Real.sinh t : ℂ) ^ 2 * X := congrArg (· + (Real.sinh t : ℂ) ^ 2 * X) h1
      _ = (Real.cosh t : ℂ) * (C₀ + (Real.sinh t : ℂ) * C₁) * E := by ring
  calc X = ((Real.cosh t : ℂ) ^ 2 * X) / (Real.cosh t : ℂ) ^ 2 := by field_simp [hc_sq_pos]
    _ = ((Real.cosh t : ℂ) * (C₀ + (Real.sinh t : ℂ) * C₁) * E) / (Real.cosh t : ℂ) ^ 2 := by
        rw [hsys]
    _ = (C₀ / (Real.cosh t : ℂ) + (Real.tanh t : ℂ) * C₁) * E := by
        rw [htanh]; field_simp [hc_pos]

private lemma inner_right_lin_add_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y z : E) (a b : ℂ) :
    ⟪x, a • y + b • z⟫_ℂ = a * ⟪x, y⟫_ℂ + b * ⟪x, z⟫_ℂ := by
  rw [inner_add_right, inner_smul_right, inner_smul_right]

private lemma inner_right_lin_sub_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y z : E) (a b : ℂ) :
    ⟪x, a • y - b • z⟫_ℂ = a * ⟪x, y⟫_ℂ - b * ⟪x, z⟫_ℂ := by
  rw [inner_sub_right, inner_smul_right, inner_smul_right]

private lemma map_add_smul_smul_schwartz (t : ℝ) (a b : ℂ)
    (u v : SchwartzFock TwoModeOneParticle) :
    twoModeSqueezeSchwartz t (a • u + b • v) =
      a • twoModeSqueezeSchwartz t u + b • twoModeSqueezeSchwartz t v := by
  let L := (twoModeSqueezeSchwartz t).toLinearMap
  exact (L.map_add (a • u) (b • v)).trans
    (congrArg₂ (· + ·) (L.map_smul a u) (L.map_smul b v))

private lemma inner_create_one_expVec_squeeze (t : ℝ) (g : TwoModeOneParticle) :
    ⟪(twoModeCreate 1 (expVecSchwartz g) : SymFock TwoModeOneParticle),
      twoModeSqueezeOp t (expVec g)⟫_ℂ =
      (g 1 / (Real.cosh t : ℂ) + (Real.tanh t : ℂ) * conj (g 0)) *
        ⟪expVec g, twoModeSqueezeOp t (expVec g)⟫_ℂ := by
  let x : SchwartzFock TwoModeOneParticle := expVecSchwartz g
  let Ut : SchwartzFock TwoModeOneParticle := twoModeSqueezeSchwartz t x
  have hUt : (Ut : SymFock TwoModeOneParticle) = twoModeSqueezeOp t (expVec g) :=
    coe_twoModeSqueezeSchwartz t x
  rw [← hUt]
  have heq1 : ⟪(twoModeCreate 1 x : SymFock TwoModeOneParticle),
        (Ut : SymFock TwoModeOneParticle)⟫_ℂ =
      (Real.cosh t : ℂ) * g 1 * ⟪expVec g, (Ut : SymFock TwoModeOneParticle)⟫_ℂ +
        (Real.sinh t : ℂ) * ⟪(x : SymFock TwoModeOneParticle),
          (twoModeSqueezeSchwartz t (twoModeCreate 0 x) :
            SymFock TwoModeOneParticle)⟫_ℂ := by
    have ha := (inner_twoModeCreate_left 1 x Ut).trans
      (congrArg (fun v : SchwartzFock TwoModeOneParticle ↦
        ⟪(x : SymFock TwoModeOneParticle), (v : SymFock TwoModeOneParticle)⟫_ℂ)
        (twoModeSqueezeSchwartz_annihil_one_apply t x))
    have hb : twoModeAnnihil 1 x = g 1 • x := twoModeAnnihil_expVecSchwartz 1 g
    have hc : twoModeSqueezeSchwartz t ((Real.cosh t : ℂ) • twoModeAnnihil 1 x +
        (Real.sinh t : ℂ) • twoModeCreate 0 x) =
        ((Real.cosh t : ℂ) * g 1) • Ut +
        (Real.sinh t : ℂ) • twoModeSqueezeSchwartz t (twoModeCreate 0 x) := by
      have h1 := congrArg (fun w ↦ twoModeSqueezeSchwartz t
        ((Real.cosh t : ℂ) • w + (Real.sinh t : ℂ) • twoModeCreate 0 x)) hb
      have h2 := congrArg (fun w ↦ twoModeSqueezeSchwartz t
        (w + (Real.sinh t : ℂ) • twoModeCreate 0 x)) (smul_smul (Real.cosh t : ℂ) (g 1) x)
      exact h1.trans (h2.trans (map_add_smul_smul_schwartz t _ _ x (twoModeCreate 0 x)))
    refine ha.trans ?_
    rw [congrArg (fun v : SchwartzFock TwoModeOneParticle ↦
      (v : SymFock TwoModeOneParticle)) hc, Submodule.coe_add, Submodule.coe_smul,
      Submodule.coe_smul, inner_right_lin_add_smul, coe_expVecSchwartz]
  have heq2 : ⟪(x : SymFock TwoModeOneParticle),
        (twoModeSqueezeSchwartz t (twoModeCreate 0 x) : SymFock TwoModeOneParticle)⟫_ℂ =
      (Real.cosh t : ℂ) * conj (g 0) * ⟪expVec g, (Ut : SymFock TwoModeOneParticle)⟫_ℂ -
        (Real.sinh t : ℂ) * ⟪(twoModeCreate 1 x : SymFock TwoModeOneParticle),
          (Ut : SymFock TwoModeOneParticle)⟫_ℂ := by
    have hc := congrArg (fun v : SchwartzFock TwoModeOneParticle ↦
        ⟪(x : SymFock TwoModeOneParticle), (v : SymFock TwoModeOneParticle)⟫_ℂ)
      (twoModeSqueezeSchwartz_create_zero_apply t x)
    refine hc.trans ?_
    rw [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_smul, inner_right_lin_sub_smul]
    have hleft : ⟪(x : SymFock TwoModeOneParticle),
          (twoModeCreate 0 Ut : SymFock TwoModeOneParticle)⟫_ℂ =
        conj (g 0) * ⟪expVec g, (Ut : SymFock TwoModeOneParticle)⟫_ℂ := by
      rw [← inner_twoModeAnnihil_eq_inner_twoModeCreate 0 x Ut,
        twoModeAnnihil_expVecSchwartz 0 g, Submodule.coe_smul, inner_smul_left,
        coe_expVecSchwartz]
    have hright : ⟪(x : SymFock TwoModeOneParticle),
          (twoModeAnnihil 1 Ut : SymFock TwoModeOneParticle)⟫_ℂ =
        ⟪(twoModeCreate 1 x : SymFock TwoModeOneParticle),
          (Ut : SymFock TwoModeOneParticle)⟫_ℂ :=
      (inner_twoModeCreate_left 1 x Ut).symm
    rw [hleft, hright]
    ring
  exact solve_squeeze_linear_eq (heq1.trans (by rw [heq2]))

private lemma inner_create_create_expVec_squeeze (t : ℝ) (g : TwoModeOneParticle) :
    ⟪(twoModeCreate 0 (twoModeCreate 1 (expVecSchwartz g)) : SymFock TwoModeOneParticle),
      twoModeSqueezeOp t (expVec g)⟫_ℂ =
      ((g 0 / (Real.cosh t : ℂ) + (Real.tanh t : ℂ) * conj (g 1)) *
        (g 1 / (Real.cosh t : ℂ) + (Real.tanh t : ℂ) * conj (g 0)) + (Real.tanh t : ℂ)) *
        ⟪expVec g, twoModeSqueezeOp t (expVec g)⟫_ℂ := by
  let x : SchwartzFock TwoModeOneParticle := expVecSchwartz g
  let c1 : SchwartzFock TwoModeOneParticle := twoModeCreate 1 x
  let Ut : SchwartzFock TwoModeOneParticle := twoModeSqueezeSchwartz t x
  let U1 : SchwartzFock TwoModeOneParticle := twoModeSqueezeSchwartz t c1
  have hc_pos : (Real.cosh t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos t).ne'
  have hc_sq_pos : (Real.cosh t : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hc_pos
  have hUt : (Ut : SymFock TwoModeOneParticle) = twoModeSqueezeOp t (expVec g) :=
    coe_twoModeSqueezeSchwartz t x
  rw [← hUt]
  have hX1 : ⟪(c1 : SymFock TwoModeOneParticle), (Ut : SymFock TwoModeOneParticle)⟫_ℂ =
      (g 1 / (Real.cosh t : ℂ) + (Real.tanh t : ℂ) * conj (g 0)) *
        ⟪expVec g, (Ut : SymFock TwoModeOneParticle)⟫_ℂ := by
    have h1 := inner_create_one_expVec_squeeze t g
    rw [← hUt] at h1
    exact h1
  have hccr1 : twoModeAnnihil 1 c1 = g 1 • c1 + x := by
    have h := LinearMap.congr_fun (twoModeAnnihil_comp_twoModeCreate_same 1) x
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply] at h
    exact h.trans (congrArg (· + x)
      ((congrArg (twoModeCreate 1) (twoModeAnnihil_expVecSchwartz 1 g)).trans
        ((twoModeCreate 1).map_smul (g 1) x)))
  have hZ1 : ⟪(twoModeCreate 0 c1 : SymFock TwoModeOneParticle),
        (Ut : SymFock TwoModeOneParticle)⟫_ℂ =
      (Real.cosh t : ℂ) * g 0 *
        ⟪(c1 : SymFock TwoModeOneParticle), (Ut : SymFock TwoModeOneParticle)⟫_ℂ +
      (Real.sinh t : ℂ) *
        ⟪(c1 : SymFock TwoModeOneParticle), (U1 : SymFock TwoModeOneParticle)⟫_ℂ := by
    have ha := (inner_twoModeCreate_left 0 c1 Ut).trans
      (congrArg (fun v : SchwartzFock TwoModeOneParticle ↦
        ⟪(c1 : SymFock TwoModeOneParticle), (v : SymFock TwoModeOneParticle)⟫_ℂ)
        (twoModeSqueezeSchwartz_annihil_zero_apply t x))
    have hc : twoModeSqueezeSchwartz t ((Real.cosh t : ℂ) • twoModeAnnihil 0 x +
        (Real.sinh t : ℂ) • c1) =
        ((Real.cosh t : ℂ) * g 0) • Ut + (Real.sinh t : ℂ) • U1 := by
      have h1 := congrArg (fun w ↦ twoModeSqueezeSchwartz t
        ((Real.cosh t : ℂ) • w + (Real.sinh t : ℂ) • c1)) (twoModeAnnihil_expVecSchwartz 0 g)
      have h2 := congrArg (fun w ↦ twoModeSqueezeSchwartz t
        (w + (Real.sinh t : ℂ) • c1)) (smul_smul (Real.cosh t : ℂ) (g 0) x)
      exact h1.trans (h2.trans (map_add_smul_smul_schwartz t _ _ x c1))
    have hcoe : ((((Real.cosh t : ℂ) * g 0) • Ut + (Real.sinh t : ℂ) • U1 :
          SchwartzFock TwoModeOneParticle) : SymFock TwoModeOneParticle) =
        ((Real.cosh t : ℂ) * g 0) • (Ut : SymFock TwoModeOneParticle) +
        (Real.sinh t : ℂ) • (U1 : SymFock TwoModeOneParticle) := rfl
    exact ha.trans ((congrArg (fun v : SchwartzFock TwoModeOneParticle ↦
        ⟪(c1 : SymFock TwoModeOneParticle), (v : SymFock TwoModeOneParticle)⟫_ℂ) hc).trans
      ((congrArg (fun v : SymFock TwoModeOneParticle ↦
        ⟪(c1 : SymFock TwoModeOneParticle), v⟫_ℂ) hcoe).trans
      (inner_right_lin_add_smul _ _ _ _ _)))
  have hZ2 : ⟪(c1 : SymFock TwoModeOneParticle), (U1 : SymFock TwoModeOneParticle)⟫_ℂ =
      (Real.cosh t : ℂ) * (conj (g 1) *
        ⟪(c1 : SymFock TwoModeOneParticle), (Ut : SymFock TwoModeOneParticle)⟫_ℂ +
        ⟪expVec g, (Ut : SymFock TwoModeOneParticle)⟫_ℂ) -
      (Real.sinh t : ℂ) *
        ⟪(twoModeCreate 0 c1 : SymFock TwoModeOneParticle),
          (Ut : SymFock TwoModeOneParticle)⟫_ℂ := by
    have hc := congrArg (fun v : SchwartzFock TwoModeOneParticle ↦
        ⟪(c1 : SymFock TwoModeOneParticle), (v : SymFock TwoModeOneParticle)⟫_ℂ)
      (twoModeSqueezeSchwartz_create_one_apply t x)
    have hcoe : ((((Real.cosh t : ℂ) • twoModeCreate 1 Ut -
          (Real.sinh t : ℂ) • twoModeAnnihil 0 Ut : SchwartzFock TwoModeOneParticle) :
          SymFock TwoModeOneParticle)) =
        (Real.cosh t : ℂ) • (twoModeCreate 1 Ut : SymFock TwoModeOneParticle) -
        (Real.sinh t : ℂ) • (twoModeAnnihil 0 Ut : SymFock TwoModeOneParticle) := rfl
    have hstep := hc.trans ((congrArg (fun v : SymFock TwoModeOneParticle ↦
      ⟪(c1 : SymFock TwoModeOneParticle), v⟫_ℂ) hcoe).trans
      (inner_right_lin_sub_smul _ _ _ _ _))
    have hleft : ⟪(c1 : SymFock TwoModeOneParticle),
          (twoModeCreate 1 Ut : SymFock TwoModeOneParticle)⟫_ℂ =
        conj (g 1) * ⟪(c1 : SymFock TwoModeOneParticle), (Ut : SymFock TwoModeOneParticle)⟫_ℂ +
        ⟪expVec g, (Ut : SymFock TwoModeOneParticle)⟫_ℂ := by
      have ha := (inner_twoModeAnnihil_eq_inner_twoModeCreate 1 c1 Ut).symm
      have hb : ((g 1 • c1 + x : SchwartzFock TwoModeOneParticle) : SymFock TwoModeOneParticle) =
          g 1 • (c1 : SymFock TwoModeOneParticle) + expVec g := rfl
      have h1 := ha.trans ((congrArg (fun v : SchwartzFock TwoModeOneParticle ↦
          ⟪(v : SymFock TwoModeOneParticle), (Ut : SymFock TwoModeOneParticle)⟫_ℂ) hccr1).trans
        (congrArg (fun v : SymFock TwoModeOneParticle ↦
          ⟪v, (Ut : SymFock TwoModeOneParticle)⟫_ℂ) hb))
      exact h1.trans (by rw [inner_add_left, inner_smul_left])
    have hright : ⟪(c1 : SymFock TwoModeOneParticle),
          (twoModeAnnihil 0 Ut : SymFock TwoModeOneParticle)⟫_ℂ =
        ⟪(twoModeCreate 0 c1 : SymFock TwoModeOneParticle),
          (Ut : SymFock TwoModeOneParticle)⟫_ℂ :=
      (inner_twoModeCreate_left 0 c1 Ut).symm
    exact hstep.trans (congrArg₂ (· - ·)
      (congrArg ((Real.cosh t : ℂ) * ·) hleft) (congrArg ((Real.sinh t : ℂ) * ·) hright))
  have hhyp : (Real.cosh t : ℂ) ^ 2 = (Real.sinh t : ℂ) ^ 2 + 1 := by
    exact_mod_cast Real.cosh_sq t
  have htanh : (Real.tanh t : ℂ) = (Real.sinh t : ℂ) / (Real.cosh t : ℂ) := by
    exact_mod_cast Real.tanh_eq_sinh_div_cosh t
  let Z : ℂ := ⟪(twoModeCreate 0 c1 : SymFock TwoModeOneParticle),
    (Ut : SymFock TwoModeOneParticle)⟫_ℂ
  let X₁ : ℂ := ⟪(c1 : SymFock TwoModeOneParticle), (Ut : SymFock TwoModeOneParticle)⟫_ℂ
  let E₀ : ℂ := ⟪expVec g, (Ut : SymFock TwoModeOneParticle)⟫_ℂ
  have hZ1' : Z = (Real.cosh t : ℂ) * g 0 * X₁ +
      (Real.sinh t : ℂ) * ((Real.cosh t : ℂ) * (conj (g 1) * X₁ + E₀) -
        (Real.sinh t : ℂ) * Z) :=
    hZ1.trans (congrArg ((Real.cosh t : ℂ) * g 0 * X₁ + ·)
      (congrArg ((Real.sinh t : ℂ) * ·) hZ2))
  have hsys : (Real.cosh t : ℂ) ^ 2 * Z =
      ((Real.cosh t : ℂ) * (g 0 + (Real.sinh t : ℂ) * conj (g 1)) * X₁) +
      (Real.sinh t : ℂ) * (Real.cosh t : ℂ) * E₀ := by
    rw [hhyp]
    calc ((Real.sinh t : ℂ) ^ 2 + 1) * Z
        = Z + (Real.sinh t : ℂ) ^ 2 * Z := by ring
      _ = ((Real.cosh t : ℂ) * g 0 * X₁ +
            (Real.sinh t : ℂ) * ((Real.cosh t : ℂ) * (conj (g 1) * X₁ + E₀) -
              (Real.sinh t : ℂ) * Z)) + (Real.sinh t : ℂ) ^ 2 * Z :=
          congrArg (· + (Real.sinh t : ℂ) ^ 2 * Z) hZ1'
      _ = _ := by ring
  calc Z = ((Real.cosh t : ℂ) ^ 2 * Z) / (Real.cosh t : ℂ) ^ 2 := by field_simp [hc_sq_pos]
    _ = (((Real.cosh t : ℂ) * (g 0 + (Real.sinh t : ℂ) * conj (g 1)) *
          ((g 1 / (Real.cosh t : ℂ) + (Real.tanh t : ℂ) * conj (g 0)) * E₀)) +
          (Real.sinh t : ℂ) * (Real.cosh t : ℂ) * E₀) / (Real.cosh t : ℂ) ^ 2 := by
        rw [hsys]; exact congrArg (· / (Real.cosh t : ℂ) ^ 2)
          (congrArg (· + (Real.sinh t : ℂ) * (Real.cosh t : ℂ) * E₀)
            (congrArg (((Real.cosh t : ℂ) * (g 0 + (Real.sinh t : ℂ) * conj (g 1))) * ·) hX1))
    _ = ((g 0 / (Real.cosh t : ℂ) + (Real.tanh t : ℂ) * conj (g 1)) *
          (g 1 / (Real.cosh t : ℂ) + (Real.tanh t : ℂ) * conj (g 0)) + (Real.tanh t : ℂ)) * E₀ := by
        rw [htanh]; field_simp [hc_pos]

private lemma norm_sq_squeezeGen_expVec (g : TwoModeOneParticle) :
    ‖(squeezeGenSchwartz (expVecSchwartz g) : SymFock TwoModeOneParticle)‖ ^ 2 =
      (‖g‖ ^ 2 + 1 - ((conj (g 0 * g 1) - g 0 * g 1) ^ 2).re) * Real.exp (‖g‖ ^ 2) := by
  let x : SchwartzFock TwoModeOneParticle := expVecSchwartz g
  let v₁ : SchwartzFock TwoModeOneParticle := twoModeCreate 0 (twoModeCreate 1 x)
  let v₂ : SchwartzFock TwoModeOneParticle := twoModeAnnihil 0 (twoModeAnnihil 1 x)
  have hv₂ : v₂ = (g 0 * g 1) • x := twoModeAnnihil_zero_one_expVecSchwartz g
  have hxx : ⟪(x : SymFock TwoModeOneParticle), (x : SymFock TwoModeOneParticle)⟫_ℂ =
      (Real.exp (‖g‖ ^ 2) : ℂ) := by
    change ⟪expVec g, expVec g⟫_ℂ = _
    rw [inner_expVec, inner_self_eq_norm_sq_to_K, Complex.ofReal_exp]
    exact congrArg Complex.exp (Complex.ofReal_pow ‖g‖ 2).symm
  have hv₁x : ⟪(v₁ : SymFock TwoModeOneParticle), (x : SymFock TwoModeOneParticle)⟫_ℂ =
      (g 0 * g 1) * (Real.exp (‖g‖ ^ 2) : ℂ) := by
    have h0 := inner_create_create_expVec_squeeze 0 g
    rw [twoModeSqueezeOp_zero, Real.cosh_zero, Real.tanh_zero] at h0
    have h0' : ⟪(v₁ : SymFock TwoModeOneParticle), (x : SymFock TwoModeOneParticle)⟫_ℂ =
        ((g 0 / (1 : ℝ) + (0 : ℝ) * conj (g 1)) *
          (g 1 / (1 : ℝ) + (0 : ℝ) * conj (g 0)) + (0 : ℝ)) *
          ⟪(x : SymFock TwoModeOneParticle), (x : SymFock TwoModeOneParticle)⟫_ℂ := h0
    rw [h0', hxx]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, div_one, zero_mul, add_zero]
  have hv₁v₁ : ⟪(v₁ : SymFock TwoModeOneParticle), (v₁ : SymFock TwoModeOneParticle)⟫_ℂ =
      (((‖g 0‖ ^ 2 : ℝ) : ℂ) + 1) * (((‖g 1‖ ^ 2 : ℝ) : ℂ) + 1) *
        (Real.exp (‖g‖ ^ 2) : ℂ) := by
    have h01 : twoModeAnnihil 0 (twoModeCreate 1 x) = g 0 • twoModeCreate 1 x := by
      have h := LinearMap.congr_fun
        (twoModeAnnihil_comp_twoModeCreate_diff (i := 0) (j := 1) (by decide)) x
      exact h.trans ((congrArg (twoModeCreate 1) (twoModeAnnihil_expVecSchwartz 0 g)).trans
        ((twoModeCreate 1).map_smul (g 0) x))
    have ha0 : twoModeAnnihil 0 v₁ = g 0 • v₁ + twoModeCreate 1 x := by
      have hcomm := LinearMap.congr_fun (twoModeAnnihil_comp_twoModeCreate_same 0)
        (twoModeCreate 1 x)
      exact hcomm.trans (congrArg (· + twoModeCreate 1 x)
        ((congrArg (twoModeCreate 0) h01).trans ((twoModeCreate 0).map_smul (g 0) _)))
    have ha1 : twoModeAnnihil 1 (twoModeCreate 1 x) = g 1 • twoModeCreate 1 x + x := by
      have h := LinearMap.congr_fun (twoModeAnnihil_comp_twoModeCreate_same 1) x
      exact h.trans (congrArg (· + x)
        ((congrArg (twoModeCreate 1) (twoModeAnnihil_expVecSchwartz 1 g)).trans
          ((twoModeCreate 1).map_smul (g 1) x)))
    have hx_c1 : ⟪(x : SymFock TwoModeOneParticle),
          (twoModeCreate 1 x : SymFock TwoModeOneParticle)⟫_ℂ =
        conj (g 1) * (Real.exp (‖g‖ ^ 2) : ℂ) := by
      rw [← inner_twoModeAnnihil_eq_inner_twoModeCreate 1,
        congrArg (fun v : SchwartzFock TwoModeOneParticle ↦
          (v : SymFock TwoModeOneParticle)) (twoModeAnnihil_expVecSchwartz 1 g),
        Submodule.coe_smul, inner_smul_left, hxx]
    have hnorm_c : ∀ z : ℂ, z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hc1c1 : ⟪(twoModeCreate 1 x : SymFock TwoModeOneParticle),
          (twoModeCreate 1 x : SymFock TwoModeOneParticle)⟫_ℂ =
        (((‖g 1‖ ^ 2 : ℝ) : ℂ) + 1) * (Real.exp (‖g‖ ^ 2) : ℂ) := by
      rw [inner_twoModeCreate_left 1,
        congrArg (fun v : SchwartzFock TwoModeOneParticle ↦ (v : SymFock TwoModeOneParticle)) ha1,
        Submodule.coe_add, Submodule.coe_smul, inner_add_right, inner_smul_right,
        hx_c1, hxx, ← mul_assoc, hnorm_c (g 1)]
      ring
    have h01c : ⟪(twoModeCreate 1 x : SymFock TwoModeOneParticle),
          (g 0 • v₁ : SymFock TwoModeOneParticle)⟫_ℂ =
        ((‖g 0‖ ^ 2 : ℝ) : ℂ) * ⟪(twoModeCreate 1 x : SymFock TwoModeOneParticle),
          (twoModeCreate 1 x : SymFock TwoModeOneParticle)⟫_ℂ := by
      rw [inner_smul_right,
        ← inner_twoModeAnnihil_eq_inner_twoModeCreate 0 (twoModeCreate 1 x) (twoModeCreate 1 x),
        congrArg (fun v : SchwartzFock TwoModeOneParticle ↦ (v : SymFock TwoModeOneParticle)) h01,
        Submodule.coe_smul, inner_smul_left, ← mul_assoc, hnorm_c (g 0)]
    have hv₁_eq : ⟪(v₁ : SymFock TwoModeOneParticle), (v₁ : SymFock TwoModeOneParticle)⟫_ℂ =
        ⟪(twoModeCreate 1 x : SymFock TwoModeOneParticle),
          (twoModeAnnihil 0 v₁ : SymFock TwoModeOneParticle)⟫_ℂ :=
      inner_twoModeCreate_left 0 (twoModeCreate 1 x) v₁
    rw [hv₁_eq,
      congrArg (fun v : SchwartzFock TwoModeOneParticle ↦ (v : SymFock TwoModeOneParticle)) ha0,
      Submodule.coe_add, Submodule.coe_smul, inner_add_right, h01c, hc1c1]
    ring
  have hc_eq : ((‖(squeezeGenSchwartz x : SymFock TwoModeOneParticle)‖ ^ 2 : ℝ) : ℂ) =
      ⟪(v₁ : SymFock TwoModeOneParticle) - (v₂ : SymFock TwoModeOneParticle),
        (v₁ : SymFock TwoModeOneParticle) - (v₂ : SymFock TwoModeOneParticle)⟫_ℂ := by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (squeezeGenSchwartz x : SymFock TwoModeOneParticle)).symm
  let u : ℂ := g 0 * g 1
  have hexp_c : ⟪(v₁ : SymFock TwoModeOneParticle) - (v₂ : SymFock TwoModeOneParticle),
        (v₁ : SymFock TwoModeOneParticle) - (v₂ : SymFock TwoModeOneParticle)⟫_ℂ =
      ((((‖g 0‖ ^ 2 : ℝ) : ℂ) + 1) * (((‖g 1‖ ^ 2 : ℝ) : ℂ) + 1) - u ^ 2 -
        conj u ^ 2 + conj u * u) * (Real.exp (‖g‖ ^ 2) : ℂ) := by
    have hxv1 : ⟪(x : SymFock TwoModeOneParticle), (v₁ : SymFock TwoModeOneParticle)⟫_ℂ =
        conj u * (Real.exp (‖g‖ ^ 2) : ℂ) := by
      have hc := (@inner_conj_symm ℂ (SymFock TwoModeOneParticle) _ _ _
        (x : SymFock TwoModeOneParticle) (v₁ : SymFock TwoModeOneParticle)).symm
      rw [hc, hv₁x, map_mul, Complex.conj_ofReal]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hv₁v₁,
      congrArg (fun w : SchwartzFock TwoModeOneParticle ↦ (w : SymFock TwoModeOneParticle)) hv₂,
      Submodule.coe_smul, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_left,
      hv₁x, hxv1, hxx]
    dsimp [u]; ring
  have hprod : ((((‖g 0‖ ^ 2 : ℝ) : ℂ) + 1) * (((‖g 1‖ ^ 2 : ℝ) : ℂ) + 1) - u ^ 2 -
        conj u ^ 2 + conj u * u) =
      (((‖g‖ ^ 2 + 1 : ℝ) : ℂ) - (conj u - u) ^ 2) := by
    have h01 : conj u * u = ((‖g 0‖ ^ 2 * ‖g 1‖ ^ 2 : ℝ) : ℂ) := by
      dsimp [u]
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, mul_pow,
        Complex.ofReal_mul]
    have hsum : (‖g‖ ^ 2 : ℝ) = ‖g 0‖ ^ 2 + ‖g 1‖ ^ 2 := norm_sq_twoModeOneParticle g
    have h1 : (((‖g 0‖ ^ 2 : ℝ) : ℂ) + 1) * (((‖g 1‖ ^ 2 : ℝ) : ℂ) + 1) =
        ((‖g 0‖ ^ 2 * ‖g 1‖ ^ 2 : ℝ) : ℂ) + ((‖g‖ ^ 2 + 1 : ℝ) : ℂ) := by
      rw [hsum]; push_cast; ring
    rw [h1, ← h01]; ring
  have hc_re := congrArg Complex.re (hc_eq.trans (hexp_c.trans
    (congrArg (· * (Real.exp (‖g‖ ^ 2) : ℂ)) hprod)))
  rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.sub_re, Complex.ofReal_re] at hc_re
  exact hc_re

private lemma norm_sub_le_of_hasDerivAt_segment {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f f' : ℝ → E} {C t : ℝ}
    (hf : ∀ s : ℝ, HasDerivAt f (f' s) s) (hb : ∀ s : ℝ, |s| ≤ |t| → ‖f' s‖ ≤ C) :
    ‖f t - f 0‖ ≤ C * |t| := by
  have hd : ∀ x : ℝ, DifferentiableAt ℝ f x := fun x ↦ (hf x).differentiableAt
  rcases le_total 0 t with ht | ht
  · have hm := Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ hd x) (fun x hx ↦ by
      rw [(hf x).deriv]; exact hb x (by
        rw [abs_of_nonneg ht]; exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩))
      (convex_Icc 0 t) (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht, mul_comm |t| C] using hm
  · have hm := Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ hd x) (fun x hx ↦ by
      rw [(hf x).deriv]; exact hb x (by
        rw [abs_of_nonpos ht]; exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩))
      (convex_Icc t 0) (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
    rw [norm_sub_rev, zero_sub, Real.norm_eq_abs, abs_neg] at hm; exact hm

private lemma hasDerivAt_mul_continuousAt_zero {k : ℝ → ℝ} (hk : ContinuousAt k 0) :
    HasDerivAt (fun t : ℝ ↦ t * k t) (k 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hev : slope (fun t : ℝ ↦ t * k t) 0 =ᶠ[𝓝[≠] 0] k :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨{0}ᶜ, self_mem_nhdsWithin, fun t ht ↦ by
      simp only [slope_def_field, sub_zero, zero_mul]; exact mul_div_cancel_left₀ (k t) ht⟩
  exact (hk.mono_left nhdsWithin_le_nhds).congr' hev.symm

private lemma norm_sub_sq_complex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E) : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * (⟪u, v⟫_ℂ).re + ‖v‖ ^ 2 := by
  have hsq : ∀ w : E, ⟪w, w⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) := fun w ↦ by
    rw [inner_self_eq_norm_sq_to_K]; exact (Complex.ofReal_pow ‖w‖ 2).symm
  have h2 : ⟪u - v, u - v⟫_ℂ =
      ((‖u‖ ^ 2 : ℝ) : ℂ) - ⟪u, v⟫_ℂ - conj ⟪u, v⟫_ℂ + ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    have hvu : ⟪v, u⟫_ℂ = conj ⟪u, v⟫_ℂ := (@inner_conj_symm ℂ E _ _ _ v u).symm
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hsq u, hsq v, hvu]; ring
  have hre := congrArg Complex.re ((hsq (u - v)).symm.trans h2)
  simp only [Complex.ofReal_re, Complex.sub_re, Complex.add_re, Complex.conj_re] at hre; linarith

private lemma real_slope_sub_eq {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] {t : ℝ} (ht : t ≠ 0) (u x y : E) :
    t⁻¹ • (u - x) - y = ((t⁻¹ : ℝ) : ℂ) • (u - x - (t : ℂ) • y) := by
  have h1 : t⁻¹ • (u - x) = ((t⁻¹ : ℝ) : ℂ) • (u - x) := by
    rw [← algebraMap_smul ℂ t⁻¹ (u - x)]; rfl
  rw [h1, smul_sub ((t⁻¹ : ℝ) : ℂ) (u - x) ((t : ℂ) • y), smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ ht, Complex.ofReal_one, one_smul]

private lemma hasDerivAt_twoModeSqueezeOp_zero_expVec (g : TwoModeOneParticle) :
    HasDerivAt (fun t : ℝ ↦ twoModeSqueezeOp t (expVec g))
      (squeezeGenSchwartz (expVecSchwartz g) : SymFock TwoModeOneParticle) 0 := by
  let x : SymFock TwoModeOneParticle := expVec g
  let y : SymFock TwoModeOneParticle := (squeezeGenSchwartz (expVecSchwartz g) : SymFock _)
  let a : ℝ := ‖g‖ ^ 2
  let E : ℝ := Real.exp a
  let u : ℂ := g 0 * g 1
  let b : ℂ := conj u - u
  let φ : ℝ → ℂ := fun t ↦ (a : ℂ) / (Real.cosh t : ℂ) + b * (Real.tanh t : ℂ)
  let φ' : ℝ → ℂ := fun t ↦ -(a : ℂ) * (Real.sinh t : ℂ) / (Real.cosh t : ℂ) ^ 2 +
      b * (Real.cosh t : ℂ)⁻¹ ^ 2
  let h₁ : ℝ → ℂ := fun t ↦ (Real.cosh t : ℂ)⁻¹ * Complex.exp (φ t)
  let h₁' : ℝ → ℂ := fun t ↦
      (-(Real.sinh t : ℂ) / (Real.cosh t : ℂ) ^ 2 + (Real.cosh t : ℂ)⁻¹ * φ' t) *
        Complex.exp (φ t)
  let c : ℝ → ℂ := fun t ↦
      (g 0 / (Real.cosh t : ℂ) + (Real.tanh t : ℂ) * conj (g 1)) *
        (g 1 / (Real.cosh t : ℂ) + (Real.tanh t : ℂ) * conj (g 0)) +
        (Real.tanh t : ℂ) - conj u
  let d : ℝ → ℂ := fun t ↦
      (-g 0 * (Real.sinh t : ℂ) / (Real.cosh t : ℂ) ^ 2 + (Real.cosh t : ℂ)⁻¹ ^ 2 * conj (g 1)) *
        (g 1 / (Real.cosh t : ℂ) + (Real.tanh t : ℂ) * conj (g 0)) +
      (g 0 / (Real.cosh t : ℂ) + (Real.tanh t : ℂ) * conj (g 1)) *
        (-g 1 * (Real.sinh t : ℂ) / (Real.cosh t : ℂ) ^ 2 + (Real.cosh t : ℂ)⁻¹ ^ 2 * conj (g 0)) +
      (Real.cosh t : ℂ)⁻¹ ^ 2
  let h₂ : ℝ → ℂ := fun t ↦ c t * h₁ t
  let h₂' : ℝ → ℂ := fun t ↦ d t * h₁ t + c t * h₁' t
  let F : ℝ → ℝ := fun t ↦ 2 * E + t ^ 2 * ‖y‖ ^ 2 - 2 * (h₁ t).re - 2 * t * (h₂ t).re
  let F' : ℝ → ℝ := fun t ↦ 2 * t * ‖y‖ ^ 2 - 2 * (h₁' t).re - 2 * ((h₂ t).re + t * (h₂' t).re)
  have hhc : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (Real.cosh s : ℂ)) (Real.sinh t : ℂ) t :=
    fun t ↦ Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_cosh t)
  have hhs : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (Real.sinh s : ℂ)) (Real.cosh t : ℂ) t :=
    fun t ↦ Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_sinh t)
  have hht : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (Real.tanh s : ℂ)) ((Real.cosh t : ℂ)⁻¹ ^ 2) t :=
    fun t ↦ ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_tanh t)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp only [Complex.ofRealCLM_apply, Complex.ofReal_pow, Complex.ofReal_inv])
  have hhcinv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (Real.cosh s : ℂ)⁻¹)
      (-(Real.sinh t : ℂ) / (Real.cosh t : ℂ) ^ 2) t := fun t ↦
    ((hhc t).inv (Complex.ofReal_ne_zero.mpr (Real.cosh_pos t).ne')).congr_deriv (by ring)
  have hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦
    ((((hasDerivAt_const t (a : ℂ)).div (hhc t)
      (Complex.ofReal_ne_zero.mpr (Real.cosh_pos t).ne')).add
      ((hht t).const_mul b)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp [φ']; ring)
  have hh₁ : ∀ t : ℝ, HasDerivAt h₁ (h₁' t) t := fun t ↦
    (((hhcinv t).mul ((Complex.hasDerivAt_exp (φ t)).comp t (hφ t))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp [h₁']; ring)
  have hlin_c : ∀ (p q : ℂ) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ p / (Real.cosh s : ℂ) + (Real.tanh s : ℂ) * q)
        (-p * (Real.sinh t : ℂ) / (Real.cosh t : ℂ) ^ 2 + (Real.cosh t : ℂ)⁻¹ ^ 2 * q) t :=
    fun p q t ↦ ((((hasDerivAt_const t p).div (hhc t)
      (Complex.ofReal_ne_zero.mpr (Real.cosh_pos t).ne')).add
      ((hht t).mul_const q)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hc_deriv : ∀ t : ℝ, HasDerivAt c (d t) t := fun t ↦
    (((((hlin_c (g 0) (conj (g 1)) t).mul (hlin_c (g 1) (conj (g 0)) t)).add (hht t)).sub_const
      (conj u)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv rfl
  have hh₂ : ∀ t : ℝ, HasDerivAt h₂ (h₂' t) t := fun t ↦
    (((hc_deriv t).mul (hh₁ t)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv rfl
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t ↦ by
    have hre1 : HasDerivAt (fun s : ℝ ↦ (h₁ s).re) (h₁' t).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hh₁ t)
    have hre2 : HasDerivAt (fun s : ℝ ↦ (h₂ s).re) (h₂' t).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hh₂ t)
    have hmul : HasDerivAt (fun s : ℝ ↦ 2 * s * (h₂ s).re) (2 * ((h₂ t).re + t * (h₂' t).re)) t :=
      ((((hasDerivAt_id t).const_mul (2 : ℝ)).mul hre2).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp only [id_eq, mul_one]; ring)
    have hpoly : HasDerivAt (fun s : ℝ ↦ 2 * E + s ^ 2 * ‖y‖ ^ 2) (2 * t * ‖y‖ ^ 2) t :=
      ((((hasDerivAt_pow 2 t).mul_const (‖y‖ ^ 2)).const_add (2 * E)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
    exact (((hpoly.sub (hre1.const_mul 2)).sub hmul).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv rfl
  have hh₁0 : h₁ 0 = (E : ℂ) := by simp [h₁, φ, E, Complex.ofReal_exp]
  have hh₁'0 : h₁' 0 = b * (E : ℂ) := by simp [h₁', φ, φ', E, Complex.ofReal_exp]
  have hc0_val : c 0 = -b := by simp [c, b, u]
  have hd0_val : d 0 = (a + 1 : ℂ) := by
    have hna : g 0 * conj (g 0) + g 1 * conj (g 1) = (a : ℂ) := by
      have h0 : g 0 * conj (g 0) = ((‖g 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have h1 : g 1 * conj (g 1) = ((‖g 1‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      dsimp [a]; rw [h0, h1, ← Complex.ofReal_add, ← norm_sq_twoModeOneParticle g]
    simp only [d, Real.sinh_zero, Complex.ofReal_zero, Real.cosh_zero, Complex.ofReal_one,
      Real.tanh_zero, div_one, zero_mul, inv_one, one_pow, one_mul, add_zero]
    rw [show -g 0 * 0 = (0 : ℂ) by ring, show -g 1 * 0 = (0 : ℂ) by ring, zero_add, zero_add,
      ← hna]; ring
  have hy_sq : ‖y‖ ^ 2 = ((a + 1 : ℝ) - (b ^ 2).re) * E := norm_sq_squeezeGen_expVec g
  have hh₂'0 : h₂' 0 = (((a + 1 : ℂ) - b ^ 2) * (E : ℂ)) := by
    dsimp [h₂']; rw [hd0_val, hh₁0, hc0_val, hh₁'0]; ring
  have hh₂'0_re : (h₂' 0).re = ‖y‖ ^ 2 := by
    rw [hh₂'0, hy_sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re]
  have hF0 : F 0 = 0 := by dsimp [F]; rw [hh₁0, Complex.ofReal_re]; ring
  have hF'0 : F' 0 = 0 := by
    dsimp [F', h₂]; rw [hc0_val, hh₁0, hh₁'0, neg_mul, Complex.neg_re]; ring
  have hF'_deriv : HasDerivAt F' 0 0 := by
    have hφ'_deriv : HasDerivAt φ' (-(a : ℂ)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -(a : ℂ) * (Real.sinh s : ℂ) / (Real.cosh s : ℂ) ^ 2)
          (-(a : ℂ)) 0 := ((((hhs 0).const_mul (-(a : ℂ))).div ((hhc 0).pow 2)
        (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
      have h2 : HasDerivAt (fun s : ℝ ↦ b * ((Real.cosh s : ℂ)⁻¹ ^ 2)) 0 0 :=
        ((((hhcinv 0).pow 2).const_mul b).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
      exact ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (add_zero _)
    have hh₁'_deriv : HasDerivAt h₁' ((-1 - (a : ℂ) + b ^ 2) * (E : ℂ)) 0 := by
      have ha1 : HasDerivAt (fun s : ℝ ↦ -(Real.sinh s : ℂ) / (Real.cosh s : ℂ) ^ 2) (-1) 0 :=
        (((hhs 0).neg.div ((hhc 0).pow 2) (by simp)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
      have ha2 : HasDerivAt (fun s : ℝ ↦ (Real.cosh s : ℂ)⁻¹ * φ' s) (-(a : ℂ)) 0 :=
        (((hhcinv 0).mul hφ'_deriv).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
      have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (φ s)) (b * (E : ℂ)) 0 := by
        refine (((Complex.hasDerivAt_exp (φ 0)).comp 0 (hφ 0)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
        simp only [φ, φ', E, Real.cosh_zero, Real.sinh_zero, Real.tanh_zero, Complex.ofReal_one,
          Complex.ofReal_zero, div_one, mul_zero, add_zero, inv_one, one_pow, mul_one, zero_add,
          ← Complex.ofReal_exp]; ring
      refine (((ha1.add ha2).mul hexp).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      have hφ0 : φ 0 = (a : ℂ) := by simp [φ]
      have hφ'0 : φ' 0 = b := by simp [φ']
      dsimp only [Pi.add_apply]
      rw [hφ0, hφ'0, (Complex.ofReal_exp a).symm]
      simp only [Real.sinh_zero, Real.cosh_zero, Complex.ofReal_zero, Complex.ofReal_one,
        neg_zero, zero_div, inv_one, one_mul, zero_add]; ring
    have hre1' : HasDerivAt (fun s : ℝ ↦ (h₁' s).re) (((-1 - (a : ℂ) + b ^ 2) * (E : ℂ)).re) 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hh₁'_deriv
    have hre2 : HasDerivAt (fun s : ℝ ↦ (h₂ s).re) (h₂' 0).re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hh₂ 0)
    have hcont : ContinuousAt (fun s : ℝ ↦ (h₂' s).re) 0 := by
      have hcosh_c : Continuous fun s : ℝ ↦ (Real.cosh s : ℂ) :=
        Complex.continuous_ofReal.comp Real.continuous_cosh
      have hsinh_c : Continuous fun s : ℝ ↦ (Real.sinh s : ℂ) :=
        Complex.continuous_ofReal.comp Real.continuous_sinh
      have htanh_c : Continuous fun s : ℝ ↦ (Real.tanh s : ℂ) :=
        Complex.continuous_ofReal.comp
          ((Real.continuous_sinh.div Real.continuous_cosh fun s ↦ (Real.cosh_pos s).ne').congr
            fun s ↦ (Real.tanh_eq_sinh_div_cosh s).symm)
      have hc0_ne : (Real.cosh (0 : ℝ) : ℂ) ≠ 0 := by simp
      have hc0_sq_ne : (Real.cosh (0 : ℝ) : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hc0_ne
      have hca : ∀ p q : ℂ, ContinuousAt
          (fun s : ℝ ↦ -p * (Real.sinh s : ℂ) / (Real.cosh s : ℂ) ^ 2 +
            (Real.cosh s : ℂ)⁻¹ ^ 2 * q) 0 := fun p q ↦
        ((continuousAt_const.mul hsinh_c.continuousAt).div
          (hcosh_c.continuousAt.pow 2) hc0_sq_ne).add
          (((hcosh_c.continuousAt.inv₀ hc0_ne).pow 2).mul continuousAt_const)
      have hcb : ∀ p q : ℂ, ContinuousAt
          (fun s : ℝ ↦ p / (Real.cosh s : ℂ) + (Real.tanh s : ℂ) * q) 0 := fun p q ↦
        (continuousAt_const.div hcosh_c.continuousAt hc0_ne).add
          (htanh_c.continuousAt.mul continuousAt_const)
      have hd_cont : ContinuousAt d 0 :=
        (((hca (g 0) (conj (g 1))).mul (hcb (g 1) (conj (g 0)))).add
          ((hcb (g 0) (conj (g 1))).mul (hca (g 1) (conj (g 0))))).add
          ((hcosh_c.continuousAt.inv₀ hc0_ne).pow 2)
      exact Complex.reCLM.continuous.continuousAt.comp
        ((hd_cont.mul (hh₁ 0).continuousAt).add
          ((hc_deriv 0).continuousAt.mul hh₁'_deriv.continuousAt))
    have hmul : HasDerivAt (fun s : ℝ ↦ s * (h₂' s).re) (h₂' 0).re 0 :=
      hasDerivAt_mul_continuousAt_zero hcont
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s * ‖y‖ ^ 2) (2 * ‖y‖ ^ 2) 0 := by
      have hl := ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).mul_const (‖y‖ ^ 2)
      exact (hl.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
    have htot := (hlin.sub (hre1'.const_mul 2)).sub ((hre2.add hmul).const_mul 2)
    refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    rw [hh₂'0_re]
    have hre_id : ((-1 - (a : ℂ) + b ^ 2) * (E : ℂ)).re = -‖y‖ ^ 2 := by
      rw [hy_sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.ofReal_re]
      ring
    rw [hre_id]; ring
  have hF_eq : ∀ t : ℝ, ‖twoModeSqueezeOp t x - x - (t : ℂ) • y‖ ^ 2 = F t := fun t ↦ by
    have hxx_norm : ‖x‖ ^ 2 = E := by
      dsimp [x, a, E]
      rw [norm_expVec, ← Real.rpow_natCast, Nat.cast_two, ← Real.exp_mul]
      congr 1; ring
    have hnorm_U : ‖twoModeSqueezeOp t x‖ ^ 2 = E := by
      rw [(twoModeSqueezeOp t).norm_map, hxx_norm]
    have hyx_re : (⟪y, x⟫_ℂ).re = 0 := by
      have hskew := inner_squeezeGenSchwartz_left (expVecSchwartz g) (expVecSchwartz g)
      have hconj := @inner_conj_symm ℂ (SymFock TwoModeOneParticle) _ _ _ x y
      have hre := congrArg Complex.re hskew
      change (⟪y, x⟫_ℂ).re = (-⟪x, y⟫_ℂ).re at hre
      rw [Complex.neg_re, ← hconj, Complex.conj_re] at hre
      linarith
    have hh1_re : (⟪x, twoModeSqueezeOp t x⟫_ℂ).re = (h₁ t).re := by
      dsimp [x, h₁, φ, a, b, u]; rw [inner_expVec_twoModeSqueezeOp_expVec]
    have hh2_re : (⟪y, twoModeSqueezeOp t x⟫_ℂ).re = (h₂ t).re := by
      have ha01 : twoModeAnnihil 0 (twoModeAnnihil 1 (expVecSchwartz g)) =
          u • expVecSchwartz g := twoModeAnnihil_zero_one_expVecSchwartz g
      have h := congrArg₂ (· - ·)
        (inner_create_create_expVec_squeeze t g)
        (show ⟪(twoModeAnnihil 0 (twoModeAnnihil 1 (expVecSchwartz g)) : SymFock _),
            twoModeSqueezeOp t x⟫_ℂ = conj u * ⟪x, twoModeSqueezeOp t x⟫_ℂ by
          rw [congrArg (fun v : SchwartzFock TwoModeOneParticle ↦
            (v : SymFock TwoModeOneParticle)) ha01, Submodule.coe_smul, inner_smul_left]
          rfl)
      have hcoe : (twoModeCreate 0 (twoModeCreate 1 (expVecSchwartz g)) : SymFock _) -
          (twoModeAnnihil 0 (twoModeAnnihil 1 (expVecSchwartz g)) : SymFock _) = y := by
        change ((twoModeCreate 0 (twoModeCreate 1 (expVecSchwartz g)) -
          twoModeAnnihil 0 (twoModeAnnihil 1 (expVecSchwartz g)) : SchwartzFock _) : SymFock _) = y
        rfl
      rw [← inner_sub_left, hcoe, inner_expVec_twoModeSqueezeOp_expVec] at h
      have heq : ⟪y, twoModeSqueezeOp t x⟫_ℂ = h₂ t := by
        dsimp [x] at h; rw [h]; dsimp [h₂, c, h₁, φ, a, b, u]; ring
      rw [heq]
    have hexp1 := norm_sub_sq_complex (twoModeSqueezeOp t x - x) ((t : ℂ) • y)
    have hexp2 := norm_sub_sq_complex (twoModeSqueezeOp t x) x
    have hinner1 : (⟪twoModeSqueezeOp t x, x⟫_ℂ).re = (h₁ t).re := by
      have hc1 : ⟪twoModeSqueezeOp t x, x⟫_ℂ = conj ⟪x, twoModeSqueezeOp t x⟫_ℂ :=
        (@inner_conj_symm ℂ (SymFock TwoModeOneParticle) _ _ _ (twoModeSqueezeOp t x) x).symm
      rw [hc1, Complex.conj_re, hh1_re]
    have hinner2 : (⟪twoModeSqueezeOp t x - x, (t : ℂ) • y⟫_ℂ).re = t * (h₂ t).re := by
      have hc2 : ⟪twoModeSqueezeOp t x, y⟫_ℂ = conj ⟪y, twoModeSqueezeOp t x⟫_ℂ :=
        (@inner_conj_symm ℂ (SymFock TwoModeOneParticle) _ _ _ (twoModeSqueezeOp t x) y).symm
      have hc3 : ⟪x, y⟫_ℂ = conj ⟪y, x⟫_ℂ :=
        (@inner_conj_symm ℂ (SymFock TwoModeOneParticle) _ _ _ x y).symm
      rw [inner_sub_left, inner_smul_right, inner_smul_right, ← mul_sub, Complex.re_ofReal_mul,
        Complex.sub_re, hc2, Complex.conj_re, hh2_re, hc3, Complex.conj_re, hyx_re, sub_zero]
    rw [hexp1, hexp2, hnorm_U, hxx_norm, hinner1, hinner2, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp [F]; ring
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  have hf_slope : Tendsto (fun t : ℝ ↦ t⁻¹ * F' t) (𝓝[≠] 0) (𝓝 0) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hF'_deriv
    refine hs.congr' (Eventually.of_forall fun t ↦ ?_)
    simp [slope_def_field, hF'0, div_eq_inv_mul]
  rw [Metric.tendsto_nhdsWithin_nhds] at hf_slope
  obtain ⟨δ, hδ_pos, hδ⟩ := hf_slope (ε ^ 2 / 4) (by positivity)
  refine Filter.eventually_iff_exists_mem.mpr
    ⟨Metric.ball (0 : ℝ) δ \ {0}, sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 hδ_pos) {0},
      fun t ht ↦ ?_⟩
  rcases ht with ⟨htb, ht0⟩
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at htb
  have ht_ne : t ≠ 0 := ht0
  have hbound : ∀ s : ℝ, |s| ≤ |t| → ‖F' s‖ ≤ (ε ^ 2 / 4) * |t| := fun s hs ↦ by
    by_cases hs0 : s = 0
    · rw [hs0, hF'0, norm_zero]; positivity
    · have hs_ball : dist s 0 < δ := by
        simpa only [Real.dist_eq, sub_zero] using hs.trans_lt htb
      have hd := hδ hs0 hs_ball
      rw [Real.dist_eq, sub_zero, abs_mul, abs_inv] at hd
      have hs_pos : 0 < |s| := abs_pos.mpr hs0
      have hle : |F' s| ≤ (ε ^ 2 / 4) * |s| := by
        linarith [((inv_mul_lt_iff₀ hs_pos).mp hd).le]
      rw [Real.norm_eq_abs]
      exact hle.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  have hFmvt := norm_sub_le_of_hasDerivAt_segment hF_deriv hbound
  rw [hF0, sub_zero, Real.norm_eq_abs, ← hF_eq t, abs_of_nonneg (sq_nonneg _)] at hFmvt
  have hslope_eq : slope (fun s : ℝ ↦ twoModeSqueezeOp s x) 0 t - y =
      ((t⁻¹ : ℝ) : ℂ) • (twoModeSqueezeOp t x - x - (t : ℂ) • y) := by
    rw [slope_def_module, sub_zero, twoModeSqueezeOp_zero]
    exact real_slope_sub_eq ht_ne (twoModeSqueezeOp t x) x y
  rw [dist_eq_norm, hslope_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
  have hnorm_le : ‖twoModeSqueezeOp t x - x - (t : ℂ) • y‖ ≤ (ε / 2) * |t| := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, sq_abs]
    calc ‖twoModeSqueezeOp t x - x - (t : ℂ) • y‖ ^ 2
        ≤ (ε ^ 2 / 4) * |t| * |t| := hFmvt
      _ = (ε / 2) ^ 2 * t ^ 2 := by rw [mul_assoc, ← sq, sq_abs]; ring
  calc |t|⁻¹ * ‖twoModeSqueezeOp t x - x - (t : ℂ) • y‖
      ≤ |t|⁻¹ * ((ε / 2) * |t|) := mul_le_mul_of_nonneg_left hnorm_le (by positivity)
    _ = ε / 2 := by field_simp [abs_pos.mpr ht_ne]
    _ < ε := half_lt_self hε

private lemma hasDerivAt_twoModeSqueezeOp_zero_span
    (Φ : SymFock TwoModeOneParticle)
    (hΦ : Φ ∈ Submodule.span ℂ (Set.range (expVec (H := TwoModeOneParticle)))) :
    ∃ Φs : SchwartzFock TwoModeOneParticle,
      (Φs : SymFock TwoModeOneParticle) = Φ ∧
      HasDerivAt (fun t : ℝ ↦ twoModeSqueezeOp t Φ)
        (squeezeGenSchwartz Φs : SymFock TwoModeOneParticle) 0 := by
  induction hΦ using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨g, rfl⟩ := hu
    exact ⟨expVecSchwartz g, rfl, hasDerivAt_twoModeSqueezeOp_zero_expVec g⟩
  | zero =>
    refine ⟨0, rfl, ?_⟩
    exact (hasDerivAt_const (0 : ℝ) (0 : SymFock _)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ map_zero (twoModeSqueezeOp t)) |>.congr_deriv (by simp)
  | add u v _ _ ihu ihv =>
    obtain ⟨us, hus, hdu⟩ := ihu
    obtain ⟨vs, hvs, hdv⟩ := ihv
    refine ⟨us + vs, by rw [Submodule.coe_add, hus, hvs], ?_⟩
    exact ((hdu.add hdv).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ map_add (twoModeSqueezeOp t) u v)).congr_deriv
      (by rw [map_add, Submodule.coe_add])
  | smul c u _ ihu =>
    obtain ⟨us, hus, hdu⟩ := ihu
    refine ⟨c • us, by rw [Submodule.coe_smul, hus], ?_⟩
    exact ((hdu.const_smul c).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ map_smul (twoModeSqueezeOp t) c u)).congr_deriv
      (by rw [map_smul, Submodule.coe_smul])

private lemma norm_le_of_forall_span_expVec_inner_le {w : SymFock TwoModeOneParticle}
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ Φ ∈ Submodule.span ℂ (Set.range (expVec (H := TwoModeOneParticle))),
      ‖⟪Φ, w⟫_ℂ‖ ≤ B * ‖Φ‖) : ‖w‖ ≤ B := by
  have hcl : ∀ Φ : SymFock TwoModeOneParticle, ‖⟪Φ, w⟫_ℂ‖ ≤ B * ‖Φ‖ := by
    have hset : (Submodule.span ℂ (Set.range (expVec (H := TwoModeOneParticle))) :
        Set (SymFock TwoModeOneParticle)) ⊆ {Φ | ‖⟪Φ, w⟫_ℂ‖ ≤ B * ‖Φ‖} := h
    have hc : IsClosed {Φ : SymFock TwoModeOneParticle | ‖⟪Φ, w⟫_ℂ‖ ≤ B * ‖Φ‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    intro Φ
    have := hc.closure_subset_iff.mpr hset
    rw [dense_span_range_expVec.closure_eq] at this
    exact this (Set.mem_univ Φ)
  by_cases hw : w = 0
  · simpa [hw] using hB
  · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hsq := hcl w
    have hn : ‖⟪w, w⟫_ℂ‖ = ‖w‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg w)]
    rw [hn] at hsq
    nlinarith

private lemma hasDerivAt_shift_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {v : E} (hg : HasDerivAt g v 0) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ g (s - r)) v r := by
  have hs : HasDerivAt (fun s : ℝ ↦ s - r) (1 : ℝ) r := (hasDerivAt_id r).sub_const r
  have hg' : HasDerivAt g v (r - r) := by simpa only [sub_self] using hg
  exact (HasDerivAt.scomp (h := fun s : ℝ ↦ s - r) r hg' hs).congr_deriv (one_smul ℝ v)

private lemma hasDerivAt_neg_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {v : E} (hg : HasDerivAt g v 0) :
    HasDerivAt (fun h : ℝ ↦ g (-h)) (-v) 0 := by
  have hn : HasDerivAt (fun h : ℝ ↦ -h) (-1 : ℝ) 0 := (hasDerivAt_id (0 : ℝ)).neg
  have hg' : HasDerivAt g v (-(0 : ℝ)) := by simpa only [neg_zero] using hg
  exact (HasDerivAt.scomp (h := fun h : ℝ ↦ -h) 0 hg' hn).congr_deriv (neg_one_smul ℝ v)

private lemma hasDerivAt_inner_span_twoModeSqueezeOp
    {Φ : SymFock TwoModeOneParticle}
    (hΦ : Φ ∈ Submodule.span ℂ (Set.range (expVec (H := TwoModeOneParticle))))
    (Ψ : SchwartzFock TwoModeOneParticle) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ⟪Φ, twoModeSqueezeOp s (Ψ : SymFock TwoModeOneParticle)⟫_ℂ)
      ⟪Φ, twoModeSqueezeOp r (squeezeGenSchwartz Ψ : SymFock TwoModeOneParticle)⟫_ℂ r := by
  obtain ⟨Φs, hΦs, hdΦ⟩ := hasDerivAt_twoModeSqueezeOp_zero_span Φ hΦ
  let Ψr : SchwartzFock TwoModeOneParticle := twoModeSqueezeSchwartz r Ψ
  let L : SymFock TwoModeOneParticle →L[ℝ] ℂ :=
    (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.comp
      ((innerSL ℂ (Ψr : SymFock TwoModeOneParticle)).restrictScalars ℝ)
  have hL : ∀ u : SymFock TwoModeOneParticle,
      L u = ⟪u, (Ψr : SymFock TwoModeOneParticle)⟫_ℂ := fun u ↦ inner_conj_symm u _
  have hd_neg : HasDerivAt (fun h : ℝ ↦ twoModeSqueezeOp (-h) Φ)
      (-(squeezeGenSchwartz Φs : SymFock TwoModeOneParticle)) 0 :=
    hasDerivAt_neg_zero hdΦ
  have hd_h : HasDerivAt (fun h : ℝ ↦ ⟪twoModeSqueezeOp (-h) Φ,
        (Ψr : SymFock TwoModeOneParticle)⟫_ℂ)
      ⟪-(squeezeGenSchwartz Φs : SymFock TwoModeOneParticle),
        (Ψr : SymFock TwoModeOneParticle)⟫_ℂ 0 := by
    have hc := L.hasFDerivAt.comp_hasDerivAt 0 hd_neg
    exact (hc.congr_of_eventuallyEq
      (Eventually.of_forall fun h ↦ (hL _).symm)).congr_deriv (hL _)
  have hd_s := hasDerivAt_shift_sub hd_h r
  refine (hd_s.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · dsimp only
    rw [coe_twoModeSqueezeSchwartz,
      LinearIsometryEquiv.inner_map_eq_flip (twoModeSqueezeOp (-(s - r))) Φ _,
      twoModeSqueezeOp_symm, twoModeSqueezeOp_comp]
    rw [show - -(s - r) + r = s by ring]
  · rw [inner_neg_left, inner_squeezeGenSchwartz_left Φs Ψr, neg_neg, hΦs]
    have hcomm : squeezeGenSchwartz Ψr = twoModeSqueezeSchwartz r (squeezeGenSchwartz Ψ) :=
      twoModeSqueezeSchwartz_comm_squeezeGenSchwartz r Ψ
    rw [congrArg (fun v : SchwartzFock TwoModeOneParticle ↦
        (v : SymFock TwoModeOneParticle)) hcomm, coe_twoModeSqueezeSchwartz]

/-- First-order strong remainder bound for `twoModeSqueezeOp` on `SchwartzFock TwoModeOneParticle`:
`‖U(t) Ψ - Ψ‖ ≤ ‖K Ψ‖ * |t|`. -/
theorem norm_twoModeSqueezeOp_sub_self_le (Ψ : SchwartzFock TwoModeOneParticle) (t : ℝ) :
    ‖twoModeSqueezeOp t (Ψ : SymFock TwoModeOneParticle) -
      (Ψ : SymFock TwoModeOneParticle)‖ ≤
      ‖(squeezeGenSchwartz Ψ : SymFock TwoModeOneParticle)‖ * |t| := by
  refine norm_le_of_forall_span_expVec_inner_le (mul_nonneg (norm_nonneg _) (abs_nonneg _)) ?_
  intro Φ hΦ
  let f : ℝ → ℂ := fun s ↦ ⟪Φ, twoModeSqueezeOp s (Ψ : SymFock TwoModeOneParticle)⟫_ℂ
  let f' : ℝ → ℂ := fun s ↦
    ⟪Φ, twoModeSqueezeOp s (squeezeGenSchwartz Ψ : SymFock TwoModeOneParticle)⟫_ℂ
  have hf : ∀ s : ℝ, HasDerivAt f (f' s) s :=
    fun s ↦ hasDerivAt_inner_span_twoModeSqueezeOp hΦ Ψ s
  have hb : ∀ s : ℝ, |s| ≤ |t| →
      ‖f' s‖ ≤ ‖(squeezeGenSchwartz Ψ : SymFock TwoModeOneParticle)‖ * ‖Φ‖ := fun s _ ↦ by
    refine (norm_inner_le_norm Φ _).trans ?_
    rw [(twoModeSqueezeOp s).norm_map, mul_comm]
  have hm := norm_sub_le_of_hasDerivAt_segment hf hb
  have hsub : f t - f 0 = ⟪Φ, twoModeSqueezeOp t (Ψ : SymFock TwoModeOneParticle) -
      (Ψ : SymFock TwoModeOneParticle)⟫_ℂ := by
    dsimp [f]; rw [twoModeSqueezeOp_zero, inner_sub_right]
  rw [hsub] at hm
  exact hm.trans_eq (by ring)

/-- Second-order Taylor remainder bound for `twoModeSqueezeOp` on `SchwartzFock TwoModeOneParticle`:
`‖U(t) Ψ - Ψ - t • K Ψ‖ ≤ ‖K² Ψ‖ * |t| ^ 2`. -/
theorem norm_twoModeSqueezeOp_sub_self_sub_smul_le
    (Ψ : SchwartzFock TwoModeOneParticle) (t : ℝ) :
    ‖twoModeSqueezeOp t (Ψ : SymFock TwoModeOneParticle) -
        (Ψ : SymFock TwoModeOneParticle) -
        (t : ℂ) • (squeezeGenSchwartz Ψ : SymFock TwoModeOneParticle)‖ ≤
      ‖(squeezeGenSchwartz (squeezeGenSchwartz Ψ) : SymFock TwoModeOneParticle)‖ * |t| ^ 2 := by
  refine norm_le_of_forall_span_expVec_inner_le
    (mul_nonneg (norm_nonneg _) (sq_nonneg _)) ?_
  intro Φ hΦ
  let y : SymFock TwoModeOneParticle := (squeezeGenSchwartz Ψ : SymFock TwoModeOneParticle)
  let f : ℝ → ℂ := fun s ↦
    ⟪Φ, twoModeSqueezeOp s (Ψ : SymFock TwoModeOneParticle) -
      (Ψ : SymFock TwoModeOneParticle) - (s : ℂ) • y⟫_ℂ
  let f' : ℝ → ℂ := fun s ↦ ⟪Φ, twoModeSqueezeOp s y - y⟫_ℂ
  have hf : ∀ s : ℝ, HasDerivAt f (f' s) s := fun s ↦ by
    have h1 := hasDerivAt_inner_span_twoModeSqueezeOp hΦ Ψ s
    have hconst : HasDerivAt (fun _ : ℝ ↦ ⟪Φ, (Ψ : SymFock TwoModeOneParticle)⟫_ℂ) 0 s :=
      hasDerivAt_const s _
    have hlin : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * ⟪Φ, y⟫_ℂ) ⟪Φ, y⟫_ℂ s := by
      have hc := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)).mul_const
        ⟪Φ, y⟫_ℂ
      exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul])
    have htot := (h1.sub hconst).sub hlin
    refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
    · change ⟪Φ, twoModeSqueezeOp u (Ψ : SymFock TwoModeOneParticle) -
          (Ψ : SymFock TwoModeOneParticle) - (u : ℂ) • y⟫_ℂ =
        ⟪Φ, twoModeSqueezeOp u (Ψ : SymFock TwoModeOneParticle)⟫_ℂ -
          ⟪Φ, (Ψ : SymFock TwoModeOneParticle)⟫_ℂ - (u : ℂ) * ⟪Φ, y⟫_ℂ
      rw [inner_sub_right, inner_sub_right, inner_smul_right]
    · dsimp [f', y]; rw [sub_zero, inner_sub_right]
  have hb : ∀ s : ℝ, |s| ≤ |t| →
      ‖f' s‖ ≤ ‖(squeezeGenSchwartz (squeezeGenSchwartz Ψ) : SymFock TwoModeOneParticle)‖ *
        |t| * ‖Φ‖ := fun s hs ↦ by
    refine (norm_inner_le_norm Φ _).trans ?_
    have hn : ‖twoModeSqueezeOp s y - y‖ ≤
        ‖(squeezeGenSchwartz (squeezeGenSchwartz Ψ) : SymFock TwoModeOneParticle)‖ * |t| :=
      (norm_twoModeSqueezeOp_sub_self_le (squeezeGenSchwartz Ψ) s).trans
        (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
    calc ‖Φ‖ * ‖twoModeSqueezeOp s y - y‖
        ≤ ‖Φ‖ *
            (‖(squeezeGenSchwartz (squeezeGenSchwartz Ψ) : SymFock TwoModeOneParticle)‖ * |t|) :=
          mul_le_mul_of_nonneg_left hn (norm_nonneg Φ)
      _ = _ := by ring
  have hm := norm_sub_le_of_hasDerivAt_segment hf hb
  have h0 : f 0 = 0 := by simp [f, twoModeSqueezeOp_zero]
  rw [h0, sub_zero] at hm
  exact hm.trans_eq (by ring)

/-- Strong differentiability at `r = 0` of `twoModeSqueezeOp t Ψ` on
`SchwartzFock TwoModeOneParticle`:
$$\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t=0} \hat U(t)\Psi = \hat K\Psi
  = \bigl(\hat a_0^\dagger \hat a_1^\dagger - \hat a_0 \hat a_1\bigr)\Psi.$$ -/
theorem hasDerivAt_twoModeSqueezeOp_zero (Ψ : SchwartzFock TwoModeOneParticle) :
    HasDerivAt (fun t : ℝ ↦ twoModeSqueezeOp t (Ψ : SymFock TwoModeOneParticle))
      (squeezeGenSchwartz Ψ : SymFock TwoModeOneParticle) 0 := by
  let x : SymFock TwoModeOneParticle := (Ψ : SymFock TwoModeOneParticle)
  let y : SymFock TwoModeOneParticle := (squeezeGenSchwartz Ψ : SymFock TwoModeOneParticle)
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  let C : ℝ := ‖(squeezeGenSchwartz (squeezeGenSchwartz Ψ) : SymFock TwoModeOneParticle)‖ + 1
  have hC : 0 < C := by positivity
  refine Filter.eventually_iff_exists_mem.mpr
    ⟨Metric.ball (0 : ℝ) (ε / C) \ {0},
      sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 (div_pos hε hC)) {0},
      fun t ht ↦ ?_⟩
  rcases ht with ⟨htb, ht0⟩
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at htb
  have ht_ne : t ≠ 0 := ht0
  have hslope : slope (fun s : ℝ ↦ twoModeSqueezeOp s x) 0 t - y =
      ((t⁻¹ : ℝ) : ℂ) • (twoModeSqueezeOp t x - x - (t : ℂ) • y) := by
    rw [slope_def_module, sub_zero, twoModeSqueezeOp_zero]
    exact real_slope_sub_eq ht_ne (twoModeSqueezeOp t x) x y
  rw [dist_eq_norm, hslope, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
  have hle := (norm_twoModeSqueezeOp_sub_self_sub_smul_le Ψ t).trans
    (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith :
      ‖(squeezeGenSchwartz (squeezeGenSchwartz Ψ) : SymFock TwoModeOneParticle)‖ ≤ C)
      (sq_nonneg |t|))
  calc |t|⁻¹ * ‖twoModeSqueezeOp t x - x - (t : ℂ) • y‖
      ≤ |t|⁻¹ * (C * |t| ^ 2) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = C * |t| := by field_simp [abs_pos.mpr ht_ne]
    _ < C * (ε / C) := by gcongr
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- Strong differentiability at every `r : ℝ` of `twoModeSqueezeOp t Ψ` on
`SchwartzFock TwoModeOneParticle`:
$$\frac{\mathrm{d}}{\mathrm{d}r}\hat U(r)\Psi = \hat U(r)\hat K\Psi = \hat K\hat U(r)\Psi.$$ -/
theorem hasDerivAt_twoModeSqueezeOp (Ψ : SchwartzFock TwoModeOneParticle) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ twoModeSqueezeOp t (Ψ : SymFock TwoModeOneParticle))
      (twoModeSqueezeOp r (squeezeGenSchwartz Ψ : SymFock TwoModeOneParticle)) r := by
  let L : SymFock TwoModeOneParticle →L[ℝ] SymFock TwoModeOneParticle :=
    ((twoModeSqueezeOp r).toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ
  have hL : ∀ u : SymFock TwoModeOneParticle, L u = twoModeSqueezeOp r u := fun _ ↦ rfl
  have hd0 : HasDerivAt (fun h : ℝ ↦ twoModeSqueezeOp r
      (twoModeSqueezeOp h (Ψ : SymFock TwoModeOneParticle)))
      (twoModeSqueezeOp r (squeezeGenSchwartz Ψ : SymFock TwoModeOneParticle)) 0 := by
    have hc := L.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_twoModeSqueezeOp_zero Ψ)
    exact (hc.congr_of_eventuallyEq
      (Eventually.of_forall fun h ↦ (hL _).symm)).congr_deriv (hL _)
  have hd := hasDerivAt_shift_sub hd0 r
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv rfl
  dsimp only; rw [twoModeSqueezeOp_comp, show r + (t - r) = t by ring]

end SqueezingGenerator

section QuadraticBogoliubov

private lemma cosh_two_mul_eq (r : ℝ) :
    Real.cosh (2 * r) = Real.cosh r ^ 2 + Real.sinh r ^ 2 := by
  rw [two_mul, Real.cosh_add]; ring

private lemma sinh_two_mul_eq (r : ℝ) :
    Real.sinh (2 * r) = 2 * Real.sinh r * Real.cosh r := by
  rw [two_mul, Real.sinh_add]; ring

private lemma bogoliubov_offdiag_alg {M : Type*} [AddCommGroup M] [Module ℂ M]
    (u v c2 s2 : ℂ) (x x' y z : M)
    (hx : x' = x) (hc : c2 = u ^ 2 + v ^ 2) (hs : s2 = u * v) :
    u ^ 2 • x - (u * v) • y - (u * v) • z + v ^ 2 • x' = c2 • x - s2 • (y + z) := by
  rw [hx, hc, hs, add_smul, smul_add]; abel

private lemma bogoliubov_offdiag_alg' {M : Type*} [AddCommGroup M] [Module ℂ M]
    (u v c2 s2 : ℂ) (x x' y z : M)
    (hx : x' = x) (hc : c2 = u ^ 2 + v ^ 2) (hs : s2 = u * v) :
    u ^ 2 • x - (u * v) • y - (u * v) • z + v ^ 2 • x' = c2 • x - s2 • (z + y) := by
  rw [hx, hc, hs, add_smul, smul_add]; abel

private lemma bogoliubov_diag_alg {M : Type*} [AddCommGroup M] [Module ℂ M]
    (u v : ℂ) (x y y' z z' w w' : M)
    (hy : y' = y) (hz : z' = z) (hw : w' = w) :
    u ^ 2 • x - (u * v) • y' - (u * v) • z' + v ^ 2 • w' =
      u ^ 2 • x + v ^ 2 • w - (u * v) • (y + z) := by
  rw [hy, hz, hw, smul_add]; abel

private lemma bogoliubov_diff_alg {M : Type*} [AddCommGroup M] [Module ℂ M]
    (u v : ℂ) (huv : u ^ 2 - v ^ 2 = 1) (n₀ n₁ p q : M) :
    (u ^ 2 • n₀ + v ^ 2 • (n₁ + p) - (u * v) • q) -
      (u ^ 2 • n₁ + v ^ 2 • (n₀ + p) - (u * v) • q) = n₀ - n₁ := by
  have h1 : (u ^ 2 • n₀ + v ^ 2 • (n₁ + p) - (u * v) • q) -
      (u ^ 2 • n₁ + v ^ 2 • (n₀ + p) - (u * v) • q) = (u ^ 2 - v ^ 2) • (n₀ - n₁) := by
    simp only [smul_add, smul_sub, sub_smul]; abel
  rw [h1, huv, one_smul]

private lemma bogoliubov_sum_alg {M : Type*} [AddCommGroup M] [Module ℂ M]
    (u v w c2 s2 s2sq : ℂ) (n₀ n₁ p q : M)
    (hc : c2 = u + v) (hs : s2 = (2 : ℂ) * w) (hsq : s2sq = (2 : ℂ) * v) :
    (u • n₀ + v • (n₁ + p) - w • q) + (u • n₁ + v • (n₀ + p) - w • q) =
      c2 • (n₀ + n₁) - s2 • q + s2sq • p := by
  rw [hc, hs, hsq]
  have h2w : ((2 : ℂ) * w) • q = w • q + w • q := by rw [← add_smul]; congr 1; ring
  have h2v : ((2 : ℂ) * v) • p = v • p + v • p := by rw [← add_smul]; congr 1; ring
  rw [h2w, h2v, add_smul, smul_add, smul_add, smul_add, smul_add]; abel

/-- Bogoliubov conjugation of $\hat a_0^\dagger \hat a_1$ on `SchwartzFock TwoModeOneParticle`:
$$\hat U(r)\,\hat a_0^\dagger \hat a_1\,\hat U(r)^{-1}
  = \cosh(2r)\,\hat a_0^\dagger \hat a_1
    - \frac{1}{2}\sinh(2r)\,\bigl((\hat a_0^\dagger)^2 + \hat a_1^2\bigr).$$ -/
theorem twoModeSqueezeSchwartz_conj_create_zero_annihil_one (r : ℝ)
    (Ψ : SchwartzFock TwoModeOneParticle) :
    twoModeSqueezeSchwartz r
        (twoModeCreate 0 (twoModeAnnihil 1 (twoModeSqueezeSchwartz (-r) Ψ))) =
      (Real.cosh (2 * r) : ℂ) • twoModeCreate 0 (twoModeAnnihil 1 Ψ) -
      (Real.sinh (2 * r) / 2 : ℂ) •
        (twoModeCreate 0 (twoModeCreate 0 Ψ) + twoModeAnnihil 1 (twoModeAnnihil 1 Ψ)) := by
  have hexp := conj_two_ops_expand r (twoModeCreate 0) (twoModeAnnihil 1)
    (twoModeAnnihil 1) (twoModeCreate 0) Ψ
    (twoModeSqueezeSchwartz_conj_create_zero r) (twoModeSqueezeSchwartz_conj_annihil_one r)
  have h10 : twoModeAnnihil 1 (twoModeCreate 0 Ψ) = twoModeCreate 0 (twoModeAnnihil 1 Ψ) :=
    LinearMap.congr_fun (twoModeAnnihil_comp_twoModeCreate_diff (i := 1) (j := 0) (by decide)) Ψ
  have hc2 : (Real.cosh (2 * r) : ℂ) = (Real.cosh r : ℂ) ^ 2 + (Real.sinh r : ℂ) ^ 2 := by
    exact_mod_cast cosh_two_mul_eq r
  have hs2 : (Real.sinh (2 * r) / 2 : ℂ) = (Real.cosh r : ℂ) * (Real.sinh r : ℂ) := by
    exact_mod_cast (by rw [sinh_two_mul_eq]; ring :
      Real.sinh (2 * r) / 2 = Real.cosh r * Real.sinh r)
  exact hexp.trans (bogoliubov_offdiag_alg (Real.cosh r : ℂ) (Real.sinh r : ℂ)
    (Real.cosh (2 * r) : ℂ) (Real.sinh (2 * r) / 2 : ℂ)
    (twoModeCreate 0 (twoModeAnnihil 1 Ψ)) (twoModeAnnihil 1 (twoModeCreate 0 Ψ))
    (twoModeCreate 0 (twoModeCreate 0 Ψ)) (twoModeAnnihil 1 (twoModeAnnihil 1 Ψ)) h10 hc2 hs2)

/-- Bogoliubov conjugation of $\hat a_1^\dagger \hat a_0$ on `SchwartzFock TwoModeOneParticle`:
$$\hat U(r)\,\hat a_1^\dagger \hat a_0\,\hat U(r)^{-1}
  = \cosh(2r)\,\hat a_1^\dagger \hat a_0
    - \frac{1}{2}\sinh(2r)\,\bigl(\hat a_0^2 + (\hat a_1^\dagger)^2\bigr).$$ -/
theorem twoModeSqueezeSchwartz_conj_create_one_annihil_zero (r : ℝ)
    (Ψ : SchwartzFock TwoModeOneParticle) :
    twoModeSqueezeSchwartz r
        (twoModeCreate 1 (twoModeAnnihil 0 (twoModeSqueezeSchwartz (-r) Ψ))) =
      (Real.cosh (2 * r) : ℂ) • twoModeCreate 1 (twoModeAnnihil 0 Ψ) -
      (Real.sinh (2 * r) / 2 : ℂ) •
        (twoModeAnnihil 0 (twoModeAnnihil 0 Ψ) + twoModeCreate 1 (twoModeCreate 1 Ψ)) := by
  have hexp := conj_two_ops_expand r (twoModeCreate 1) (twoModeAnnihil 0)
    (twoModeAnnihil 0) (twoModeCreate 1) Ψ
    (twoModeSqueezeSchwartz_conj_create_one r) (twoModeSqueezeSchwartz_conj_annihil_zero r)
  have h01 : twoModeAnnihil 0 (twoModeCreate 1 Ψ) = twoModeCreate 1 (twoModeAnnihil 0 Ψ) :=
    LinearMap.congr_fun (twoModeAnnihil_comp_twoModeCreate_diff (i := 0) (j := 1) (by decide)) Ψ
  have hc2 : (Real.cosh (2 * r) : ℂ) = (Real.cosh r : ℂ) ^ 2 + (Real.sinh r : ℂ) ^ 2 := by
    exact_mod_cast cosh_two_mul_eq r
  have hs2 : (Real.sinh (2 * r) / 2 : ℂ) = (Real.cosh r : ℂ) * (Real.sinh r : ℂ) := by
    exact_mod_cast (by rw [sinh_two_mul_eq]; ring :
      Real.sinh (2 * r) / 2 = Real.cosh r * Real.sinh r)
  exact hexp.trans (bogoliubov_offdiag_alg' (Real.cosh r : ℂ) (Real.sinh r : ℂ)
    (Real.cosh (2 * r) : ℂ) (Real.sinh (2 * r) / 2 : ℂ)
    (twoModeCreate 1 (twoModeAnnihil 0 Ψ)) (twoModeAnnihil 0 (twoModeCreate 1 Ψ))
    (twoModeCreate 1 (twoModeCreate 1 Ψ)) (twoModeAnnihil 0 (twoModeAnnihil 0 Ψ)) h01 hc2 hs2)

private lemma twoModeSqueezeSchwartz_conj_number_zero (r : ℝ)
    (Ψ : SchwartzFock TwoModeOneParticle) :
    twoModeSqueezeSchwartz r (twoModeNumber 0 (twoModeSqueezeSchwartz (-r) Ψ)) =
      (Real.cosh r : ℂ) ^ 2 • twoModeNumber 0 Ψ +
      (Real.sinh r : ℂ) ^ 2 • (twoModeNumber 1 Ψ + Ψ) -
      ((Real.cosh r : ℂ) * (Real.sinh r : ℂ)) •
        (twoModeCreate 0 (twoModeCreate 1 Ψ) + twoModeAnnihil 0 (twoModeAnnihil 1 Ψ)) := by
  have hexp := conj_two_ops_expand r (twoModeCreate 0) (twoModeAnnihil 0)
    (twoModeAnnihil 1) (twoModeCreate 1) Ψ
    (twoModeSqueezeSchwartz_conj_create_zero r) (twoModeSqueezeSchwartz_conj_annihil_zero r)
  have hccr1 : twoModeAnnihil 1 (twoModeCreate 1 Ψ) = twoModeNumber 1 Ψ + Ψ :=
    LinearMap.congr_fun (twoModeAnnihil_comp_twoModeCreate_same 1) Ψ
  have hcommA : twoModeAnnihil 1 (twoModeAnnihil 0 Ψ) = twoModeAnnihil 0 (twoModeAnnihil 1 Ψ) :=
    LinearMap.congr_fun (twoModeAnnihil_comm 1 0) Ψ
  exact hexp.trans (bogoliubov_diag_alg (Real.cosh r : ℂ) (Real.sinh r : ℂ)
    (twoModeNumber 0 Ψ) (twoModeCreate 0 (twoModeCreate 1 Ψ))
    (twoModeCreate 0 (twoModeCreate 1 Ψ)) (twoModeAnnihil 0 (twoModeAnnihil 1 Ψ))
    (twoModeAnnihil 1 (twoModeAnnihil 0 Ψ)) (twoModeNumber 1 Ψ + Ψ)
    (twoModeAnnihil 1 (twoModeCreate 1 Ψ)) rfl hcommA hccr1)

private lemma twoModeSqueezeSchwartz_conj_number_one (r : ℝ)
    (Ψ : SchwartzFock TwoModeOneParticle) :
    twoModeSqueezeSchwartz r (twoModeNumber 1 (twoModeSqueezeSchwartz (-r) Ψ)) =
      (Real.cosh r : ℂ) ^ 2 • twoModeNumber 1 Ψ +
      (Real.sinh r : ℂ) ^ 2 • (twoModeNumber 0 Ψ + Ψ) -
      ((Real.cosh r : ℂ) * (Real.sinh r : ℂ)) •
        (twoModeCreate 0 (twoModeCreate 1 Ψ) + twoModeAnnihil 0 (twoModeAnnihil 1 Ψ)) := by
  have hexp := conj_two_ops_expand r (twoModeCreate 1) (twoModeAnnihil 1)
    (twoModeAnnihil 0) (twoModeCreate 0) Ψ
    (twoModeSqueezeSchwartz_conj_create_one r) (twoModeSqueezeSchwartz_conj_annihil_one r)
  have hccr0 : twoModeAnnihil 0 (twoModeCreate 0 Ψ) = twoModeNumber 0 Ψ + Ψ :=
    LinearMap.congr_fun (twoModeAnnihil_comp_twoModeCreate_same 0) Ψ
  have hcommC : twoModeCreate 1 (twoModeCreate 0 Ψ) = twoModeCreate 0 (twoModeCreate 1 Ψ) :=
    LinearMap.congr_fun (twoModeCreate_comm 1 0) Ψ
  exact hexp.trans (bogoliubov_diag_alg (Real.cosh r : ℂ) (Real.sinh r : ℂ)
    (twoModeNumber 1 Ψ) (twoModeCreate 0 (twoModeCreate 1 Ψ))
    (twoModeCreate 1 (twoModeCreate 0 Ψ)) (twoModeAnnihil 0 (twoModeAnnihil 1 Ψ))
    (twoModeAnnihil 0 (twoModeAnnihil 1 Ψ)) (twoModeNumber 0 Ψ + Ψ)
    (twoModeAnnihil 0 (twoModeCreate 0 Ψ)) hcommC rfl hccr0)

/-- Invariance of `twoModeNumber 0 - twoModeNumber 1` under two-mode squeezing:
$$\hat U(r)\,(\hat n_0 - \hat n_1)\,\hat U(r)^{-1} = \hat n_0 - \hat n_1.$$ -/
theorem twoModeSqueezeSchwartz_conj_number_diff (r : ℝ) (Ψ : SchwartzFock TwoModeOneParticle) :
    twoModeSqueezeSchwartz r ((twoModeNumber 0 - twoModeNumber 1) (twoModeSqueezeSchwartz (-r) Ψ)) =
      (twoModeNumber 0 - twoModeNumber 1) Ψ := by
  have h1 : twoModeSqueezeSchwartz r
      ((twoModeNumber 0 - twoModeNumber 1) (twoModeSqueezeSchwartz (-r) Ψ)) =
      twoModeSqueezeSchwartz r (twoModeNumber 0 (twoModeSqueezeSchwartz (-r) Ψ)) -
      twoModeSqueezeSchwartz r (twoModeNumber 1 (twoModeSqueezeSchwartz (-r) Ψ)) :=
    (twoModeSqueezeSchwartz r).toLinearMap.map_sub _ _
  exact h1.trans ((congrArg₂ (· - ·) (twoModeSqueezeSchwartz_conj_number_zero r Ψ)
    (twoModeSqueezeSchwartz_conj_number_one r Ψ)).trans (bogoliubov_diff_alg (Real.cosh r : ℂ)
    (Real.sinh r : ℂ) (by exact_mod_cast Real.cosh_sq_sub_sinh_sq r) (twoModeNumber 0 Ψ)
    (twoModeNumber 1 Ψ) Ψ
    (twoModeCreate 0 (twoModeCreate 1 Ψ) + twoModeAnnihil 0 (twoModeAnnihil 1 Ψ))))

/-- Bogoliubov conjugation of total boson number `twoModeNumber 0 + twoModeNumber 1`:
$$\hat U(r)\,(\hat n_0 + \hat n_1)\,\hat U(r)^{-1}
  = \cosh(2r)(\hat n_0 + \hat n_1)
    - \sinh(2r)(\hat a_0^\dagger \hat a_1^\dagger + \hat a_0 \hat a_1)
    + 2\sinh^2 r\,I.$$ -/
theorem twoModeSqueezeSchwartz_conj_number_sum (r : ℝ) (Ψ : SchwartzFock TwoModeOneParticle) :
    twoModeSqueezeSchwartz r ((twoModeNumber 0 + twoModeNumber 1) (twoModeSqueezeSchwartz (-r) Ψ)) =
      (Real.cosh (2 * r) : ℂ) • (twoModeNumber 0 + twoModeNumber 1) Ψ -
      (Real.sinh (2 * r) : ℂ) •
        (twoModeCreate 0 (twoModeCreate 1 Ψ) + twoModeAnnihil 0 (twoModeAnnihil 1 Ψ)) +
      ((2 * Real.sinh r ^ 2 : ℝ) : ℂ) • Ψ := by
  have h1 : twoModeSqueezeSchwartz r
      ((twoModeNumber 0 + twoModeNumber 1) (twoModeSqueezeSchwartz (-r) Ψ)) =
      twoModeSqueezeSchwartz r (twoModeNumber 0 (twoModeSqueezeSchwartz (-r) Ψ)) +
      twoModeSqueezeSchwartz r (twoModeNumber 1 (twoModeSqueezeSchwartz (-r) Ψ)) :=
    (twoModeSqueezeSchwartz r).toLinearMap.map_add _ _
  have hc2 : (Real.cosh (2 * r) : ℂ) = (Real.cosh r : ℂ) ^ 2 + (Real.sinh r : ℂ) ^ 2 := by
    exact_mod_cast cosh_two_mul_eq r
  have hs2 : (Real.sinh (2 * r) : ℂ) = (2 : ℂ) * ((Real.cosh r : ℂ) * (Real.sinh r : ℂ)) := by
    exact_mod_cast (by rw [sinh_two_mul_eq]; ring :
      Real.sinh (2 * r) = 2 * (Real.cosh r * Real.sinh r))
  exact h1.trans ((congrArg₂ (· + ·) (twoModeSqueezeSchwartz_conj_number_zero r Ψ)
    (twoModeSqueezeSchwartz_conj_number_one r Ψ)).trans (bogoliubov_sum_alg
    ((Real.cosh r : ℂ) ^ 2) ((Real.sinh r : ℂ) ^ 2) ((Real.cosh r : ℂ) * (Real.sinh r : ℂ))
    (Real.cosh (2 * r) : ℂ) (Real.sinh (2 * r) : ℂ) ((2 * Real.sinh r ^ 2 : ℝ) : ℂ)
    (twoModeNumber 0 Ψ) (twoModeNumber 1 Ψ) Ψ
    (twoModeCreate 0 (twoModeCreate 1 Ψ) + twoModeAnnihil 0 (twoModeAnnihil 1 Ψ))
    hc2 hs2 (by push_cast; ring)))

end QuadraticBogoliubov

end SymmetricFock

end
