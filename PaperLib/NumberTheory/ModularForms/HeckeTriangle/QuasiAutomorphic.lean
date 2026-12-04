/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.HeckeTriangle.Eisenstein

import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

/-!
# Quasi-Automorphic Forms on Hecke Triangle Groups

This module develops the theory of holomorphic quasi-automorphic forms $\widetilde{\mathcal{M}}
_k^{\le p}(\mathcal{G}_\mu)$ on the Hecke triangle groups $G_\mu \le \mathrm{SL}_2(\mathbb{R})$
($\mu \ge 3$), following.

Specifically, we define the connection $1$-cocycle
$\Lambda_\gamma(z) = (2\pi i)^{-1} \gamma_{1,0} / (\gamma_{1,0} z + \gamma_{1,1})$ on
$\mathrm{SL}_2(\mathbb{R})$, quasi-automorphic component witnesses
`PaperLib.ModularForm.IsHeckeQuasiAutomorphicWitness`,
the $\mathbb{C}$-subspace `PaperLib.ModularForm.heckeQuasiAutomorphicSubmodule μ k p`, depth-$0$
identification with `ModularForm (heckeGLGroup μ) k`, algebraic and differential closure under
$D = (2\pi i)^{-1} d/dz$, membership and non-modularity of $E_{2,\mu}$, witness uniqueness and
top-component modularity via Zariski density on $G_\mu$, and the canonical Kaneko–Zagier
$\mathbb{C}$-linear isomorphism
$$\prod_{j=0}^p \mathcal{M}_{k - 2j}(\mathcal{G}_\mu) \simeq_{\mathbb{C}}
\widetilde{\mathcal{M}}_k^{\le p}(\mathcal{G}_\mu).$$

## Main declarations

* `PaperLib.ModularForm.heckeAutomorphicDefect`,
  `PaperLib.ModularForm.heckeAutomorphicDefect_mul`: connection $1$-cocycle on
  $\mathrm{SL}_2(\mathbb{R})$.
* `PaperLib.ModularForm.IsHeckeQuasiAutomorphicWitness`,
  `PaperLib.ModularForm.heckeQuasiAutomorphicSubmodule`,
  `PaperLib.ModularForm.heckeQuasiAutomorphicDepthZeroEquiv`: component witnesses, subspaces, and
  depth-$0$ modular equivalence.
* `PaperLib.ModularForm.mono_depth_heckeQuasiAutomorphicSubmodule`,
  `PaperLib.ModularForm.mul_mem_heckeQuasiAutomorphicSubmodule`,
  `PaperLib.ModularForm.normalizedDerivOfComplex_mem_heckeQuasiAutomorphicSubmodule`: depth
  monotonicity, multiplicative grading, and closure under $D$.
* `PaperLib.ModularForm.isHeckeQuasiAutomorphicWitness_heckeEisenstein2`,
  `PaperLib.ModularForm.heckeEisenstein2_mem_heckeQuasiAutomorphicSubmodule`,
  `PaperLib.ModularForm.heckeEisenstein2_notMem_heckeQuasiAutomorphicSubmodule_zero`:
  quasi-automorphic membership and depth-$0$ separation of $E_{2,\mu}$.
* `PaperLib.ModularForm.IsHeckeQuasiAutomorphicWitness.unique`,
  `PaperLib.ModularForm.IsHeckeQuasiAutomorphicWitness.top_slash_invariant`,
  `PaperLib.ModularForm.heckeKanekoZagierEquiv`: uniqueness, top-component modularity, and
  Kaneko–Zagier decomposition on Hecke triangle groups.
-/

public section

noncomputable section

open Complex Filter MulAction OnePoint UpperHalfPlane Derivative
open scoped Manifold MatrixGroups ModularForm Polynomial

namespace PaperLib.ModularForm

/-! ### 1. Automorphic connection $1$-cocycle on `SL(2, ℝ)` -/

section ConnectionCocycle

/-- The normalized automorphic connection factor
`Λ_γ(z) = (2 π i)⁻¹ γ_{1,0} / (γ_{1,0} z + γ_{1,1})` for `γ : SL(2, ℝ)`. -/
def heckeAutomorphicDefect (γ : SL(2, ℝ)) (z : ℍ) : ℂ :=
  Derivative.slashConnection (Matrix.SpecialLinearGroup.mapGL ℝ γ) z

/-- Explicit function-level definition of `PaperLib.ModularForm.heckeAutomorphicDefect`. -/
theorem heckeAutomorphicDefect_def (γ : SL(2, ℝ)) :
    heckeAutomorphicDefect γ =
      fun z : ℍ ↦ Derivative.slashConnection (Matrix.SpecialLinearGroup.mapGL ℝ γ) z := by
  rfl

/-- Pointwise evaluation of `PaperLib.ModularForm.heckeAutomorphicDefect`. -/
@[grind =]
theorem heckeAutomorphicDefect_apply (γ : SL(2, ℝ)) (z : ℍ) :
    heckeAutomorphicDefect γ z =
      Derivative.slashConnection (Matrix.SpecialLinearGroup.mapGL ℝ γ) z := by
  rfl

/-- Function equality identifying `heckeAutomorphicDefect γ` with
`Derivative.slashConnection (mapGL ℝ γ)`. -/
theorem heckeAutomorphicDefect_eq_slashConnection (γ : SL(2, ℝ)) :
    heckeAutomorphicDefect γ =
      Derivative.slashConnection (Matrix.SpecialLinearGroup.mapGL ℝ γ) := by
  ext z
  rw [heckeAutomorphicDefect_apply]

/-- Vanishing `heckeAutomorphicDefect 1 = 0`. -/
@[simp]
theorem heckeAutomorphicDefect_one : heckeAutomorphicDefect 1 = 0 := by
  ext z
  rw [heckeAutomorphicDefect_apply, Derivative.slashConnection_apply]
  simp

/-- Vanishing `heckeAutomorphicDefect (heckeTMatrix μ) = 0`. -/
@[simp]
theorem heckeAutomorphicDefect_heckeTMatrix (μ : ℕ) :
    heckeAutomorphicDefect (heckeTMatrix μ) = 0 := by
  ext z
  rw [heckeAutomorphicDefect_apply, Derivative.slashConnection_apply]
  have h10 : ((Matrix.SpecialLinearGroup.mapGL ℝ (heckeTMatrix μ)) 1 0 : ℝ) = 0 := by
    change ((heckeTMatrix μ).map (algebraMap ℝ ℝ)) 1 0 = 0
    simp
  simp [h10]

/-- Explicit value of `heckeAutomorphicDefect` on the inversion matrix `heckeSMatrix`. -/
theorem heckeAutomorphicDefect_heckeSMatrix (z : ℍ) :
    heckeAutomorphicDefect heckeSMatrix z = (2 * Real.pi * Complex.I)⁻¹ / (z : ℂ) := by
  rw [heckeAutomorphicDefect_apply, Derivative.slashConnection_apply]
  have h10 : ((Matrix.SpecialLinearGroup.mapGL ℝ heckeSMatrix) 1 0 : ℝ) = 1 := by
    change (heckeSMatrix.map (algebraMap ℝ ℝ)) 1 0 = 1
    simp
  have hden : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ heckeSMatrix) z =
      (z : ℂ) := by
    simp [UpperHalfPlane.denom]
  rw [h10, Complex.ofReal_one, hden, mul_one_div]

private theorem slash_mapGL_apply (f : ℍ → ℂ) (k : ℤ) (γ : SL(2, ℝ)) (z : ℍ) :
    (f ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ) z =
      f (γ • z) * UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z ^ (-k) := by
  have hdet : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val := by simp
  have hsmul : Matrix.SpecialLinearGroup.mapGL ℝ γ • z = γ • z := rfl
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, ite_eq_left hdet, hsmul]
  simp

/-- Weight-`2` right $1$-cocycle law for `heckeAutomorphicDefect` on `SL(2, ℝ)`:
`Λ_{γ₁ γ₂} = (Λ_{γ₁} ∣₂ mapGL ℝ γ₂) + Λ_{γ₂}`. -/
theorem heckeAutomorphicDefect_mul (γ₁ γ₂ : SL(2, ℝ)) :
    heckeAutomorphicDefect (γ₁ * γ₂) =
      (heckeAutomorphicDefect γ₁ ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ₂) +
        heckeAutomorphicDefect γ₂ := by
  ext z
  have hdet₂ : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ γ₂).det.val := by simp
  have hcoc := UpperHalfPlane.denom_cocycle_σ (Matrix.SpecialLinearGroup.mapGL ℝ γ₁)
    (Matrix.SpecialLinearGroup.mapGL ℝ γ₂) z
  rw [UpperHalfPlane.σ, ite_eq_left hdet₂, ContinuousAlgEquiv.refl_apply] at hcoc
  have hsmul₂ : (Matrix.SpecialLinearGroup.mapGL ℝ γ₂ • z : ℍ) = γ₂ • z := rfl
  rw [hsmul₂, ← map_mul] at hcoc
  have hden₂ : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ₂) z ≠ 0 :=
    UpperHalfPlane.denom_ne_zero _ _
  have hden₁₂ : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ₁ * γ₂)) z ≠ 0 :=
    UpperHalfPlane.denom_ne_zero _ _
  rw [Pi.add_apply, slash_mapGL_apply]
  simp only [heckeAutomorphicDefect_apply, Derivative.slashConnection_apply]
  have hmul₁₂ : ((Matrix.SpecialLinearGroup.mapGL ℝ (γ₁ * γ₂)) 1 0 : ℂ) =
      (γ₁ 1 0 : ℂ) * (γ₂ 0 0 : ℂ) + (γ₁ 1 1 : ℂ) * (γ₂ 1 0 : ℂ) := by
    have hr : ((Matrix.SpecialLinearGroup.mapGL ℝ (γ₁ * γ₂)) 1 0 : ℝ) =
        γ₁ 1 0 * γ₂ 0 0 + γ₁ 1 1 * γ₂ 1 0 := by
      change (((γ₁ * γ₂ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0) = _
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact_mod_cast hr
  have hden₁₂_eq : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ₁ * γ₂)) z =
      ((γ₁ 1 0 : ℂ) * (γ₂ 0 0 : ℂ) + (γ₁ 1 1 : ℂ) * (γ₂ 1 0 : ℂ)) * (z : ℂ) +
        ((γ₁ 1 0 : ℂ) * (γ₂ 0 1 : ℂ) + (γ₁ 1 1 : ℂ) * (γ₂ 1 1 : ℂ)) := by
    rw [UpperHalfPlane.denom]
    have h10 : ((Matrix.SpecialLinearGroup.mapGL ℝ (γ₁ * γ₂)) 1 0 : ℝ) =
        γ₁ 1 0 * γ₂ 0 0 + γ₁ 1 1 * γ₂ 1 0 := by
      change (((γ₁ * γ₂ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0) = _
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    have h11 : ((Matrix.SpecialLinearGroup.mapGL ℝ (γ₁ * γ₂)) 1 1 : ℝ) =
        γ₁ 1 0 * γ₂ 0 1 + γ₁ 1 1 * γ₂ 1 1 := by
      change (((γ₁ * γ₂ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 1) = _
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h10, h11]
    push_cast
    ring
  have hden₂_eq : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ₂) z =
      (γ₂ 1 0 : ℂ) * (z : ℂ) + (γ₂ 1 1 : ℂ) := by
    rw [UpperHalfPlane.denom]
    have h10 : ((Matrix.SpecialLinearGroup.mapGL ℝ γ₂) 1 0 : ℝ) = γ₂ 1 0 := by rfl
    have h11 : ((Matrix.SpecialLinearGroup.mapGL ℝ γ₂) 1 1 : ℝ) = γ₂ 1 1 := by rfl
    rw [h10, h11]
  have hdet₂_eq : (γ₂ 0 0 : ℂ) * (γ₂ 1 1 : ℂ) - (γ₂ 0 1 : ℂ) * (γ₂ 1 0 : ℂ) = 1 := by
    have hd : (γ₂ : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := γ₂.prop
    rw [Matrix.det_fin_two] at hd
    exact_mod_cast hd
  have hc₁ : ((Matrix.SpecialLinearGroup.mapGL ℝ γ₁) 1 0 : ℂ) = (γ₁ 1 0 : ℂ) := by rfl
  have hc₂ : ((Matrix.SpecialLinearGroup.mapGL ℝ γ₂) 1 0 : ℂ) = (γ₂ 1 0 : ℂ) := by rfl
  rw [hc₁, hc₂, hmul₁₂]
  have hden₁_eq : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ₁) ↑(γ₂ • z) =
      UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ₁ * γ₂)) z /
        UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ₂) z := by
    exact eq_div_of_mul_eq hden₂ hcoc.symm
  rw [hden₁_eq]
  rw [zpow_neg, zpow_two]
  field_simp [hden₁₂, hden₂]
  rw [hden₁₂_eq, hden₂_eq]
  linear_combination (γ₁ 1 0 : ℂ) * hdet₂_eq

/-- Holomorphy of `heckeAutomorphicDefect γ`. -/
theorem heckeAutomorphicDefect_mdifferentiable (γ : SL(2, ℝ)) :
    MDiff (heckeAutomorphicDefect γ) :=
  Derivative.slashConnection_mdifferentiable _

/-- Riccati differential equation `D (Λ_γ) = -Λ_γ ^ 2`. -/
theorem normalizedDerivOfComplex_heckeAutomorphicDefect (γ : SL(2, ℝ)) :
    D (heckeAutomorphicDefect γ) = -heckeAutomorphicDefect γ ^ 2 :=
  Derivative.normalizedDerivOfComplex_slashConnection _

private theorem deriv_heckeAutomorphicDefect_pow (γ : SL(2, ℝ)) (m : ℕ) :
    D (heckeAutomorphicDefect γ ^ m) = -(m : ℂ) • heckeAutomorphicDefect γ ^ (m + 1) :=
  Derivative.normalizedDerivOfComplex_slashConnection_pow _ m

/-- Cusp boundedness of `heckeAutomorphicDefect γ` at `i∞`. -/
theorem isBoundedAtImInfty_heckeAutomorphicDefect (γ : SL(2, ℝ)) :
    IsBoundedAtImInfty (heckeAutomorphicDefect γ) :=
  Derivative.isBoundedAtImInfty_slashConnection _

/-- Explicit value `2 π i C_{2,μ} = 4 μ λ_μ / (μ - 2)`. -/
theorem two_mul_pi_mul_I_mul_heckeEisenstein2Anomaly (μ : ℕ) :
    2 * Real.pi * Complex.I * heckeEisenstein2Anomaly μ =
      4 * (μ : ℂ) * (PaperLib.UpperHalfPlane.heckeWidth μ : ℂ) / ((μ : ℂ) - 2) := by
  by_cases hμ2 : (μ : ℂ) - 2 = 0
  · simp [heckeEisenstein2Anomaly_def, hμ2]
  · have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [heckeEisenstein2Anomaly_def]
    field_simp [hμ2, hpi]
    rw [Complex.I_sq]
    ring

/-- For `3 ≤ μ`, the cocycle scalar `2 π i C_{2,μ}` is nonzero. -/
theorem two_mul_pi_mul_I_mul_heckeEisenstein2Anomaly_ne_zero {μ : ℕ} (hμ : 3 ≤ μ) :
    2 * Real.pi * Complex.I * heckeEisenstein2Anomaly μ ≠ 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero)
    (heckeEisenstein2Anomaly_ne_zero hμ)

/-- Cocycle slash formula `E_{2,μ} ∣₂ mapGL ℝ γ = E_{2,μ} + (2 π i C_{2,μ}) • Λ_γ` for
`γ ∈ heckeSLGroup μ`. -/
theorem heckeEisenstein2_slash_eq_add_smul_heckeAutomorphicDefect {μ : ℕ} (hμ : 3 ≤ μ)
    {γ : SL(2, ℝ)} (hγ : γ ∈ heckeSLGroup μ) :
    heckeEisenstein2 μ hμ ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ =
      heckeEisenstein2 μ hμ +
        (2 * Real.pi * Complex.I * heckeEisenstein2Anomaly μ) • heckeAutomorphicDefect γ :=
  heckeEisenstein2_slash_heckeSLGroup hμ hγ

end ConnectionCocycle

/-! ### 2. Quasi-automorphic component witnesses, submodules, and closure -/

section QuasiAutomorphicSpaces

private theorem mul_slash_mapGL (k₁ k₂ : ℤ) (γ : SL(2, ℝ)) (f g : ℍ → ℂ) :
    (f * g) ∣[k₁ + k₂] Matrix.SpecialLinearGroup.mapGL ℝ γ =
      (f ∣[k₁] Matrix.SpecialLinearGroup.mapGL ℝ γ) *
        (g ∣[k₂] Matrix.SpecialLinearGroup.mapGL ℝ γ) := by
  rw [ModularForm.mul_slash]
  have hdet : |(Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val| = 1 := by simp
  rw [hdet, one_smul]

private theorem pow_slash_mapGL (n : ℕ) (k : ℤ) (γ : SL(2, ℝ)) (f : ℍ → ℂ) :
    (f ^ n) ∣[(n : ℤ) * k] Matrix.SpecialLinearGroup.mapGL ℝ γ =
      (f ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ) ^ n := by
  rw [ModularForm.pow_slash]
  have hdet : |(Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val| = 1 := by simp
  rw [hdet, one_zpow, one_smul]

private theorem smul_slash_mapGL (k : ℤ) (γ : SL(2, ℝ)) (f : ℍ → ℂ) (c : ℂ) :
    (c • f) ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ =
      c • (f ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ) := by
  rw [ModularForm.smul_slash, UpperHalfPlane.σ, ite_eq_left (by simp),
    ContinuousAlgEquiv.refl_apply]

private theorem isBoundedAt_zero {c : OnePoint ℝ} {k : ℤ} :
    c.IsBoundedAt (0 : ℍ → ℂ) k :=
  fun _ _ ↦ by simpa using (UpperHalfPlane.zero_form_isBoundedAtImInfty (α := ℂ))

private theorem isBoundedAt_const_smul {c : OnePoint ℝ} {f : ℍ → ℂ} {k : ℤ} (a : ℂ)
    (hf : c.IsBoundedAt f k) : c.IsBoundedAt (a • f) k :=
  fun g hg ↦ by
    rw [ModularForm.smul_slash]
    exact (hf g hg).const_smul_left _

private theorem isBoundedAt_sum {ι : Type*} (s : Finset ι) {c : OnePoint ℝ}
    {f : ι → ℍ → ℂ} {k : ℤ} (hf : ∀ i ∈ s, c.IsBoundedAt (f i) k) :
    c.IsBoundedAt (∑ i ∈ s, f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBoundedAt_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem exists_SL2R_smul_infty_eq (c : OnePoint ℝ) :
    ∃ γ : SL(2, ℝ), Matrix.SpecialLinearGroup.mapGL ℝ γ • ∞ = c := by
  cases c with
  | infty => exact ⟨1, by simp⟩
  | coe x =>
    refine ⟨⟨!![x, -1; 1, 0], by simp⟩, ?_⟩
    rw [OnePoint.smul_infty_eq_ite]
    have h10 : ((Matrix.SpecialLinearGroup.mapGL ℝ
        (⟨!![x, -1; 1, 0], by simp⟩ : SL(2, ℝ))) 1 0 : ℝ) = 1 := by
      change (!![x, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1
      simp
    have h00 : ((Matrix.SpecialLinearGroup.mapGL ℝ
        (⟨!![x, -1; 1, 0], by simp⟩ : SL(2, ℝ))) 0 0 : ℝ) = x := by
      change (!![x, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = x
      simp
    simp [h10, h00]

private theorem isBoundedAt_hecke_const_zero {c : OnePoint ℝ} (x : ℂ) :
    c.IsBoundedAt (Function.const ℍ x) 0 := by
  intro g _
  rw [show (Function.const ℍ x ∣[(0 : ℤ)] g) =
      Function.const ℍ (UpperHalfPlane.σ g x * |g.det.val| ^ ((0 : ℤ) - 1)) by
    ext τ; simp [ModularForm.slash_apply]]
  exact atImInfty.const_boundedAtFilter _

private theorem isBoundedAt_hecke_mul {c : OnePoint ℝ} {f g : ℍ → ℂ} {k₁ k₂ : ℤ}
    (hf : c.IsBoundedAt f k₁) (hg : c.IsBoundedAt g k₂) : c.IsBoundedAt (f * g) (k₁ + k₂) :=
  fun γ hγ ↦ by rw [ModularForm.mul_slash]; exact ((hf γ hγ).mul (hg γ hγ)).const_smul_left _

private theorem isBoundedAt_hecke_deriv {f : ℍ → ℂ} {k : ℤ} {c : OnePoint ℝ}
    (hf : MDiff f) (hb : c.IsBoundedAt f k) :
    c.IsBoundedAt (D f) (k + 2) := by
  obtain ⟨γ, hfix⟩ := exists_SL2R_smul_infty_eq c
  rw [OnePoint.isBoundedAt_iff hfix] at hb ⊢
  have hbol := Derivative.normalizedDerivOfComplex_slash_eq_slashConnection (k := k) hf
    (by simp : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ γ).val.det)
  have hdet1 : ((Matrix.SpecialLinearGroup.mapGL ℝ γ).val.det : ℂ) = 1 := by simp
  rw [hdet1, inv_one, one_smul] at hbol
  have heq : D f ∣[k + 2] Matrix.SpecialLinearGroup.mapGL ℝ γ =
      D (f ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ) +
        (k : ℂ) • (heckeAutomorphicDefect γ * (f ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ)) := by
    ext τ
    have hτ := congrFun hbol τ
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
      heckeAutomorphicDefect_apply] at hτ ⊢
    linear_combination -hτ
  rw [heq]
  exact (isBoundedAtImInfty_normalizedDerivOfComplex (hf.slash k _) hb).add
    (((isBoundedAtImInfty_heckeAutomorphicDefect γ).mul hb).const_smul_left (k : ℂ))

private theorem deriv_finset_sum_hecke {ι : Type*} (s : Finset ι) (f : ι → ℍ → ℂ)
    (hf : ∀ i ∈ s, MDiff (f i)) : D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact normalizedDerivOfComplex_const 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      normalizedDerivOfComplex_add _ _ (hf a (Finset.mem_insert_self a s))
        (MDifferentiable.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- A tuple `F = (F_0, ..., F_p)` is a *quasi-automorphic component witness* of weight `k` and
depth `p` on `heckeGLGroup μ` for `f : ℍ → ℂ` if each `F_m` is holomorphic on `ℍ` and bounded in
weight `k - 2m` at every cusp of `heckeGLGroup μ`, and
`(f ∣[k] mapGL ℝ γ) τ = ∑ m, F_m τ * Λ_γ(τ)^m` for every `γ ∈ heckeSLGroup μ`. -/
def IsHeckeQuasiAutomorphicWitness (μ : ℕ) (k : ℤ) (p : ℕ)
    (f : ℍ → ℂ) (F : Fin (p + 1) → ℍ → ℂ) : Prop :=
  (∀ m, MDiff (F m)) ∧
    (∀ (m) {c}, IsCusp c (heckeGLGroup μ) → c.IsBoundedAt (F m) (k - 2 * (m : ℤ))) ∧
    (∀ γ ∈ heckeSLGroup μ, ∀ τ,
      (f ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ) τ =
        ∑ m, F m τ * heckeAutomorphicDefect γ τ ^ (m : ℕ))

/-- Explicit expansion of `PaperLib.ModularForm.IsHeckeQuasiAutomorphicWitness`. -/
theorem isHeckeQuasiAutomorphicWitness_def (μ : ℕ) (k : ℤ) (p : ℕ)
    (f : ℍ → ℂ) (F : Fin (p + 1) → ℍ → ℂ) :
    IsHeckeQuasiAutomorphicWitness μ k p f F =
      ((∀ m, MDiff (F m)) ∧
        (∀ (m) {c}, IsCusp c (heckeGLGroup μ) → c.IsBoundedAt (F m) (k - 2 * (m : ℤ))) ∧
        (∀ γ ∈ heckeSLGroup μ, ∀ τ,
          (f ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ) τ =
            ∑ m, F m τ * heckeAutomorphicDefect γ τ ^ (m : ℕ))) := by
  rfl

/-- Unfolded characterization of `PaperLib.ModularForm.IsHeckeQuasiAutomorphicWitness`. -/
@[grind =]
theorem isHeckeQuasiAutomorphicWitness_iff {μ : ℕ} {k : ℤ} {p : ℕ}
    {f : ℍ → ℂ} {F : Fin (p + 1) → ℍ → ℂ} :
    IsHeckeQuasiAutomorphicWitness μ k p f F ↔
      (∀ m, MDiff (F m)) ∧
        (∀ (m) {c}, IsCusp c (heckeGLGroup μ) → c.IsBoundedAt (F m) (k - 2 * (m : ℤ))) ∧
        (∀ γ ∈ heckeSLGroup μ, ∀ τ,
          (f ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ) τ =
            ∑ m, F m τ * heckeAutomorphicDefect γ τ ^ (m : ℕ)) :=
  Iff.rfl

/-- Evaluating a quasi-automorphic witness at `γ = 1` identifies `F 0 = f`. -/
theorem IsHeckeQuasiAutomorphicWitness.apply_zero {μ : ℕ} {k : ℤ} {p : ℕ}
    {f : ℍ → ℂ} {F : Fin (p + 1) → ℍ → ℂ} (hF : IsHeckeQuasiAutomorphicWitness μ k p f F) :
    F 0 = f := by
  ext τ
  have h1 := hF.2.2 1 (heckeSLGroup μ).one_mem τ
  rw [map_one, SlashAction.slash_one, Fin.sum_univ_succ] at h1
  simpa [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) ↦
    show F (Fin.succ i) τ *
        heckeAutomorphicDefect (1 : SL(2, ℝ)) τ ^ ((Fin.succ i : Fin (p + 1)) : ℕ) = 0 by
      simp] using h1.symm

/-- The zero function admits the zero quasi-automorphic witness. -/
theorem IsHeckeQuasiAutomorphicWitness.zero (μ : ℕ) (k : ℤ) (p : ℕ) :
    IsHeckeQuasiAutomorphicWitness μ k p 0 0 :=
  ⟨fun _ _ ↦ mdifferentiableAt_const, fun _ _ _ ↦ isBoundedAt_zero,
    fun _ _ _ ↦ by simp⟩

/-- Pointwise addition of quasi-automorphic witnesses. -/
theorem IsHeckeQuasiAutomorphicWitness.add {μ : ℕ} {k : ℤ} {p : ℕ}
    {f₁ f₂ : ℍ → ℂ} {F₁ F₂ : Fin (p + 1) → ℍ → ℂ}
    (h₁ : IsHeckeQuasiAutomorphicWitness μ k p f₁ F₁)
    (h₂ : IsHeckeQuasiAutomorphicWitness μ k p f₂ F₂) :
    IsHeckeQuasiAutomorphicWitness μ k p (f₁ + f₂) (F₁ + F₂) :=
  ⟨fun m ↦ (h₁.1 m).add (h₂.1 m), fun m _ hc ↦ (h₁.2.1 m hc).add (h₂.2.1 m hc),
    fun γ hγ τ ↦ by
      simp [SlashAction.add_slash, h₁.2.2 γ hγ τ, h₂.2.2 γ hγ τ, add_mul,
        Finset.sum_add_distrib]⟩

/-- Scalar multiplication of quasi-automorphic witnesses. -/
theorem IsHeckeQuasiAutomorphicWitness.smul {μ : ℕ} {k : ℤ} {p : ℕ}
    (c : ℂ) {f : ℍ → ℂ} {F : Fin (p + 1) → ℍ → ℂ}
    (hF : IsHeckeQuasiAutomorphicWitness μ k p f F) :
    IsHeckeQuasiAutomorphicWitness μ k p (c • f) (c • F) :=
  ⟨fun m ↦ (hF.1 m).const_smul c, fun m _ hc ↦ isBoundedAt_const_smul c (hF.2.1 m hc),
    fun γ hγ τ ↦ by
      simp [smul_slash_mapGL, hF.2.2 γ hγ τ, mul_assoc, ← Finset.mul_sum]⟩

/-- The `ℂ`-linear subspace `heckeQuasiAutomorphicSubmodule μ k p ⊆ (ℍ → ℂ)` of quasi-automorphic
forms of weight `k` and depth at most `p` on `heckeGLGroup μ`. -/
def heckeQuasiAutomorphicSubmodule (μ : ℕ) (k : ℤ) (p : ℕ) : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | ∃ F, IsHeckeQuasiAutomorphicWitness μ k p f F}
  zero_mem' := ⟨0, IsHeckeQuasiAutomorphicWitness.zero μ k p⟩
  add_mem' := fun ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ ⟨_, h₁.add h₂⟩
  smul_mem' := fun c _ ⟨_, hF⟩ ↦ ⟨_, hF.smul c⟩

/-- Underlying carrier set of `PaperLib.ModularForm.heckeQuasiAutomorphicSubmodule`. -/
theorem heckeQuasiAutomorphicSubmodule_def (μ : ℕ) (k : ℤ) (p : ℕ) :
    (heckeQuasiAutomorphicSubmodule μ k p : Set (ℍ → ℂ)) =
      {f | ∃ F, IsHeckeQuasiAutomorphicWitness μ k p f F} := by
  rfl

/-- Membership in `heckeQuasiAutomorphicSubmodule μ k p` is existence of a witness. -/
@[grind =]
theorem mem_heckeQuasiAutomorphicSubmodule_iff {μ : ℕ} {k : ℤ} {p : ℕ} {f : ℍ → ℂ} :
    f ∈ heckeQuasiAutomorphicSubmodule μ k p ↔ ∃ F, IsHeckeQuasiAutomorphicWitness μ k p f F :=
  Iff.rfl

/-- Depth-zero quasi-automorphic forms identify `ℂ`-linearly with
`ModularForm (heckeGLGroup μ) k`. -/
def heckeQuasiAutomorphicDepthZeroEquiv (μ : ℕ) (k : ℤ) :
    ModularForm (heckeGLGroup μ) k ≃ₗ[ℂ] heckeQuasiAutomorphicSubmodule μ k 0 where
  toFun g := ⟨g, fun _ ↦ g, fun _ ↦ g.holo',
    fun m _ hc ↦ by rw [Fin.eq_zero m]; simpa using g.bdd_at_cusps' hc,
    fun γ hγ τ ↦ by
      have hsl : (g : ℍ → ℂ) ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ = g :=
        g.slash_action_eq' _ (heckeGLGroup_def μ ▸ Subgroup.mem_map_of_mem _ hγ)
      simp [hsl]⟩
  invFun f :=
    { toFun := f.1
      holo' := by
        obtain ⟨F, hF⟩ := f.2
        have h0 := hF.1 0
        rwa [hF.apply_zero] at h0
      slash_action_eq' := by
        intro g hg
        rw [heckeGLGroup_def] at hg
        obtain ⟨γ, hγ, rfl⟩ := hg
        obtain ⟨F, hF⟩ := f.2
        ext τ
        have hτ := hF.2.2 γ hγ τ
        rwa [Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one, hF.apply_zero] at hτ
      bdd_at_cusps' hc := by
        obtain ⟨F, hF⟩ := f.2
        simpa [hF.apply_zero] using hF.2.1 0 hc }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- Underlying function of `PaperLib.ModularForm.heckeQuasiAutomorphicDepthZeroEquiv`. -/
@[simp]
theorem heckeQuasiAutomorphicDepthZeroEquiv_apply (μ : ℕ) (k : ℤ)
    (g : ModularForm (heckeGLGroup μ) k) :
    (heckeQuasiAutomorphicDepthZeroEquiv μ k g : ℍ → ℂ) = ⇑g := by
  rfl

/-- Underlying function of `(heckeQuasiAutomorphicDepthZeroEquiv μ k).symm`. -/
@[simp]
theorem heckeQuasiAutomorphicDepthZeroEquiv_symm_apply (μ : ℕ) (k : ℤ)
    (f : heckeQuasiAutomorphicSubmodule μ k 0) :
    ((heckeQuasiAutomorphicDepthZeroEquiv μ k).symm f : ℍ → ℂ) = f.1 := by
  rfl

/-- Depth-`0` quasi-automorphic forms coincide with modular forms in
`ModularForm (heckeGLGroup μ) k`. -/
theorem mem_heckeQuasiAutomorphicSubmodule_zero_iff {μ : ℕ} {k : ℤ} {f : ℍ → ℂ} :
    f ∈ heckeQuasiAutomorphicSubmodule μ k 0 ↔ ∃ g : ModularForm (heckeGLGroup μ) k, ⇑g = f :=
  ⟨fun hf ↦ ⟨(heckeQuasiAutomorphicDepthZeroEquiv μ k).symm ⟨f, hf⟩, rfl⟩,
    fun ⟨g, hg⟩ ↦ hg ▸ (heckeQuasiAutomorphicDepthZeroEquiv μ k g).2⟩

private lemma sum_dite_lt_eq_hecke {α : Type*} [AddCommMonoid α] {r s : ℕ} (hrs : r ≤ s)
    (g : Fin (r + 1) → α) :
    (∑ m : Fin (s + 1), if hm : (m : ℕ) < r + 1 then g ⟨m, hm⟩ else 0) = ∑ a, g a := by
  induction s with
  | zero => obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hrs; simp
  | succ s ih =>
    rcases hrs.eq_or_lt with rfl | hlt
    · exact Finset.sum_congr rfl fun m _ ↦ dite_eq_left m.isLt
    · rw [Fin.sum_univ_castSucc, dite_eq_right (by simp only [Fin.val_last]; omega), add_zero]
      exact ih (Nat.le_of_lt_succ hlt)

/-- Zero-padding monotonicity in depth:
`heckeQuasiAutomorphicSubmodule μ k p ≤ heckeQuasiAutomorphicSubmodule μ k q` for `p ≤ q`. -/
theorem mono_depth_heckeQuasiAutomorphicSubmodule {μ : ℕ} {k : ℤ} {p q : ℕ} (hpq : p ≤ q) :
    heckeQuasiAutomorphicSubmodule μ k p ≤ heckeQuasiAutomorphicSubmodule μ k q := by
  rintro f ⟨F, hF⟩
  let F' : Fin (q + 1) → ℍ → ℂ := fun m ↦ if hm : (m : ℕ) < p + 1 then F ⟨m, hm⟩ else 0
  refine ⟨F', fun m ↦ ?_, fun m _ hc ↦ ?_, fun γ hγ τ ↦ ?_⟩
  · dsimp only [F']; split_ifs with hm; exacts [hF.1 ⟨m, hm⟩, fun _ ↦ mdifferentiableAt_const]
  · dsimp only [F']; split_ifs with hm; exacts [hF.2.1 ⟨m, hm⟩ hc, isBoundedAt_zero]
  · rw [hF.2.2 γ hγ τ,
      ← sum_dite_lt_eq_hecke hpq (fun a ↦ F a τ * heckeAutomorphicDefect γ τ ^ (a : ℕ))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [F']
    split_ifs <;> simp

/-- Multiplicative closure: the product of quasi-automorphic forms of weights `(k₁, k₂)` and depths
`(p, q)` has weight `k₁ + k₂` and depth `p + q`. -/
theorem mul_mem_heckeQuasiAutomorphicSubmodule {μ : ℕ} {k₁ k₂ : ℤ} {p q : ℕ} {f g : ℍ → ℂ}
    (hf : f ∈ heckeQuasiAutomorphicSubmodule μ k₁ p)
    (hg : g ∈ heckeQuasiAutomorphicSubmodule μ k₂ q) :
    f * g ∈ heckeQuasiAutomorphicSubmodule μ (k₁ + k₂) (p + q) := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  let fib : Fin (p + 1) × Fin (q + 1) → Fin (p + q + 1) :=
    fun ab ↦ ⟨(ab.1 : ℕ) + (ab.2 : ℕ), by omega⟩
  refine ⟨fun m ↦ ∑ ab ∈ Finset.filter (fun ab ↦ fib ab = m) Finset.univ, F ab.1 * G ab.2,
    fun m ↦ MDifferentiable.sum fun ab _ ↦ (hF.1 ab.1).mul (hG.1 ab.2),
    fun m _ hc ↦ isBoundedAt_sum _ fun ab hab ↦ ?_, fun γ hγ τ ↦ ?_⟩
  · have : (ab.1 : ℕ) + (ab.2 : ℕ) = (m : ℕ) := congrArg Fin.val (Finset.mem_filter.mp hab).2
    rw [show k₁ + k₂ - 2 * (m : ℤ) = (k₁ - 2 * (ab.1 : ℤ)) + (k₂ - 2 * (ab.2 : ℤ)) by omega]
    exact isBoundedAt_hecke_mul (hF.2.1 ab.1 hc) (hG.2.1 ab.2 hc)
  · rw [mul_slash_mapGL, Pi.mul_apply, hF.2.2 γ hγ τ, hG.2.2 γ hγ τ, Finset.sum_mul_sum,
      ← Finset.sum_product']
    change (∑ ab ∈ (Finset.univ : Finset (Fin (p + 1) × Fin (q + 1))), _) = _
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := fib)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Finset.sum_apply, Pi.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ab hab ↦ by
      rw [← congrArg Fin.val (Finset.mem_filter.mp hab).2, pow_add]
      ring

private lemma deriv_witness_slash_hecke {μ : ℕ} {k : ℤ} {p : ℕ} {f : ℍ → ℂ}
    {F : Fin (p + 1) → ℍ → ℂ} (hF : IsHeckeQuasiAutomorphicWitness μ k p f F)
    {γ : SL(2, ℝ)} (hγ : γ ∈ heckeSLGroup μ) (τ : ℍ) :
    (D f ∣[k + 2] Matrix.SpecialLinearGroup.mapGL ℝ γ) τ =
      (∑ m : Fin (p + 1), D (F m) τ * heckeAutomorphicDefect γ τ ^ (m : ℕ)) +
        ∑ m : Fin (p + 1),
          ((k : ℂ) - (m : ℕ)) * F m τ * heckeAutomorphicDefect γ τ ^ ((m : ℕ) + 1) := by
  have hf_holo : MDiff f := by have h0 := hF.1 0; rwa [hF.apply_zero] at h0
  have hslash : f ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ =
      ∑ m : Fin (p + 1), F m * heckeAutomorphicDefect γ ^ (m : ℕ) := by
    ext z
    simpa using hF.2.2 γ hγ z
  have hbol := congrFun (Derivative.normalizedDerivOfComplex_slash_eq_slashConnection (k := k)
    hf_holo (by simp : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ γ).val.det)) τ
  have hdet1 : ((Matrix.SpecialLinearGroup.mapGL ℝ γ).val.det : ℂ) = 1 := by simp
  rw [hdet1, inv_one, one_smul] at hbol
  have h1 : (D f ∣[k + 2] Matrix.SpecialLinearGroup.mapGL ℝ γ) τ =
      D (f ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ) τ +
        (k : ℂ) * heckeAutomorphicDefect γ τ *
          (f ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ) τ := by
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
      heckeAutomorphicDefect_apply] at hbol ⊢
    linear_combination -hbol
  rw [h1, hslash, deriv_finset_sum_hecke _ _ fun m _ ↦
    (hF.1 m).mul ((heckeAutomorphicDefect_mdifferentiable γ).pow _)]
  simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [normalizedDerivOfComplex_mul _ _ (hF.1 m) ((heckeAutomorphicDefect_mdifferentiable γ).pow _),
    deriv_heckeAutomorphicDefect_pow]
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
  ring

/-- Differential closure under `D`:
`D(heckeQuasiAutomorphicSubmodule μ k p) ⊆ heckeQuasiAutomorphicSubmodule μ (k + 2) (p + 1)`. -/
theorem normalizedDerivOfComplex_mem_heckeQuasiAutomorphicSubmodule {μ : ℕ} {k : ℤ} {p : ℕ}
    {f : ℍ → ℂ} (hf : f ∈ heckeQuasiAutomorphicSubmodule μ k p) :
    D f ∈ heckeQuasiAutomorphicSubmodule μ (k + 2) (p + 1) := by
  obtain ⟨F, hF⟩ := hf
  let W : Fin (p + 2) → ℍ → ℂ :=
    Fin.snoc (fun m : Fin (p + 1) ↦ D (F m)) (0 : ℍ → ℂ) +
      Fin.cons (0 : ℍ → ℂ) (fun m : Fin (p + 1) ↦ ((k : ℂ) - (m : ℕ)) • F m)
  refine ⟨W, fun j ↦ MDifferentiable.add
    (j.lastCases (by rw [Fin.snoc_last]; exact fun _ ↦ mdifferentiableAt_const)
      fun m ↦ by rw [Fin.snoc_castSucc]; exact normalizedDerivOfComplex_mdifferentiable (hF.1 m))
    (Fin.cases (by rw [Fin.cons_zero]; exact fun _ ↦ mdifferentiableAt_const)
      (fun m ↦ by rw [Fin.cons_succ]; exact (hF.1 m).const_smul _) j),
    fun j _ hc ↦ OnePoint.IsBoundedAt.add
      (j.lastCases (by simpa using isBoundedAt_zero) fun m ↦ by
        simp only [Fin.snoc_castSucc, Fin.val_castSucc]
        rw [show k + 2 - 2 * (m : ℤ) = (k - 2 * (m : ℤ)) + 2 by ring]
        exact isBoundedAt_hecke_deriv (hF.1 m) (hF.2.1 m hc))
      (Fin.cases (by simpa using isBoundedAt_zero) (fun m ↦ by
        simp only [Fin.cons_succ, Fin.val_succ]
        rw [show k + 2 - 2 * (((m : ℕ) + 1 : ℕ) : ℤ) = k - 2 * (m : ℤ) by push_cast; ring]
        exact isBoundedAt_const_smul _ (hF.2.1 m hc)) j),
    fun γ hγ τ ↦ ?_⟩
  rw [deriv_witness_slash_hecke hF hγ τ]
  simp only [W, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  congr 1 <;> symm
  · rw [Fin.sum_univ_castSucc]; simp [Fin.val_castSucc]
  · rw [Fin.sum_univ_succ]; simp [mul_assoc]

/-- The pair `(E_{2,μ}, 2 π i C_{2,μ})` witnesses
`E_{2,μ} ∈ heckeQuasiAutomorphicSubmodule μ 2 1`. -/
theorem isHeckeQuasiAutomorphicWitness_heckeEisenstein2 {μ : ℕ} (hμ : 3 ≤ μ) :
    IsHeckeQuasiAutomorphicWitness μ 2 1 (heckeEisenstein2 μ hμ)
      ![heckeEisenstein2 μ hμ,
        Function.const ℍ (2 * Real.pi * Complex.I * heckeEisenstein2Anomaly μ)] := by
  refine ⟨fun m ↦ by
      fin_cases m
      · exact heckeEisenstein2_mdifferentiable μ hμ
      · exact fun _ ↦ mdifferentiableAt_const,
    fun m c hc ↦ by
      fin_cases m
      · obtain ⟨γ, hγ, hfix⟩ := (isCusp_heckeGLGroup_iff_exists_sl hμ c).mp hc
        rw [OnePoint.isBoundedAt_iff hfix]
        change IsBoundedAtImInfty
          (heckeEisenstein2 μ hμ ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ)
        rw [heckeEisenstein2_slash_eq_add_smul_heckeAutomorphicDefect hμ hγ]
        exact (isBoundedAtImInfty_heckeEisenstein2 μ hμ).add
          ((isBoundedAtImInfty_heckeAutomorphicDefect γ).const_smul_left _)
      · simpa using isBoundedAt_hecke_const_zero (c := c)
          (2 * Real.pi * Complex.I * heckeEisenstein2Anomaly μ),
    fun γ hγ τ ↦ by
      simp [heckeEisenstein2_slash_eq_add_smul_heckeAutomorphicDefect hμ hγ, Fin.sum_univ_two]⟩

/-- `heckeEisenstein2 μ hμ` is a weight-`2`, depth-`1` quasi-automorphic form on
`heckeGLGroup μ`. -/
theorem heckeEisenstein2_mem_heckeQuasiAutomorphicSubmodule {μ : ℕ} (hμ : 3 ≤ μ) :
    heckeEisenstein2 μ hμ ∈ heckeQuasiAutomorphicSubmodule μ 2 1 :=
  ⟨_, isHeckeQuasiAutomorphicWitness_heckeEisenstein2 hμ⟩

/-- Non-modularity: `heckeEisenstein2 μ hμ ∉ heckeQuasiAutomorphicSubmodule μ 2 0`. -/
theorem heckeEisenstein2_notMem_heckeQuasiAutomorphicSubmodule_zero {μ : ℕ} (hμ : 3 ≤ μ) :
    heckeEisenstein2 μ hμ ∉ heckeQuasiAutomorphicSubmodule μ 2 0 := by
  intro hmem
  obtain ⟨g, hg⟩ := mem_heckeQuasiAutomorphicSubmodule_zero_iff.mp hmem
  have hg0 : g = 0 := modularForm_heckeGLGroup_two_eq_zero hμ g
  have hE0 : heckeEisenstein2 μ hμ = 0 := by
    rw [← hg, hg0]
    rfl
  exact heckeEisenstein2_not_modularForm μ hμ (by simp [hE0])

/-- Negative witness: no depth-`0` tuple witnesses `heckeEisenstein2 μ hμ` in weight `2`. -/
theorem not_isHeckeQuasiAutomorphicWitness_heckeEisenstein2_zero {μ : ℕ} (hμ : 3 ≤ μ)
    (F : Fin 1 → ℍ → ℂ) :
    ¬ IsHeckeQuasiAutomorphicWitness μ 2 0 (heckeEisenstein2 μ hμ) F :=
  fun hF ↦ heckeEisenstein2_notMem_heckeQuasiAutomorphicSubmodule_zero hμ ⟨F, hF⟩

end QuasiAutomorphicSpaces

/-! ### 3. Uniqueness, top-component modularity, and Hecke Kaneko–Zagier equivalence -/

section KanekoZagier

private lemma polynomial_eq_zero_of_forall_heckeDefect {μ : ℕ} (hμ : 3 ≤ μ) (τ : ℍ)
    (P : ℂ[X]) (hP : ∀ γ : heckeSLGroup μ, P.eval (heckeAutomorphicDefect γ.1 τ) = 0) :
    P = 0 :=
  polynomial_eq_zero_of_forall_heckeSLGroup_slashConnection hμ τ
    (fun γ hγ ↦ hP ⟨γ, hγ⟩)

/-- **Uniqueness of quasi-automorphic witnesses** on `heckeGLGroup μ` (`3 ≤ μ`). -/
theorem IsHeckeQuasiAutomorphicWitness.unique {μ : ℕ} (hμ : 3 ≤ μ) {k : ℤ} {p : ℕ}
    {f : ℍ → ℂ} {F G : Fin (p + 1) → ℍ → ℂ}
    (hF : IsHeckeQuasiAutomorphicWitness μ k p f F)
    (hG : IsHeckeQuasiAutomorphicWitness μ k p f G) : F = G := by
  ext m τ
  let P : ℂ[X] := ∑ j : Fin (p + 1), Polynomial.C (F j τ - G j τ) * Polynomial.X ^ (j : ℕ)
  have hm := congrArg (fun q : ℂ[X] ↦ q.coeff (m : ℕ))
    (polynomial_eq_zero_of_forall_heckeDefect hμ τ P fun γ ↦ by
      rw [Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        sub_mul, Finset.sum_sub_distrib, ← hF.2.2 γ.1 γ.2 τ, ← hG.2.2 γ.1 γ.2 τ, sub_self])
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_boole, Polynomial.coeff_zero] at hm
  rw [Finset.sum_eq_single m
    (fun x _ hxm ↦ ite_eq_right (Fin.val_ne_of_ne hxm.symm)) (by simp), ite_eq_left rfl] at hm
  exact sub_eq_zero.mp hm

/-- On `heckeGLGroup μ` (`3 ≤ μ`), the top component `F_p` of a depth-`p` witness is weight
`k - 2p` slash-invariant under every `γ ∈ heckeSLGroup μ`. -/
theorem IsHeckeQuasiAutomorphicWitness.top_slash_invariant {μ : ℕ} (hμ : 3 ≤ μ) {k : ℤ} {p : ℕ}
    {f : ℍ → ℂ} {F : Fin (p + 1) → ℍ → ℂ}
    (hF : IsHeckeQuasiAutomorphicWitness μ k p f F) {γ₂ : SL(2, ℝ)} (hγ₂ : γ₂ ∈ heckeSLGroup μ) :
    F (Fin.last p) ∣[k - 2 * (p : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ₂ =
      F (Fin.last p) := by
  ext τ
  set a : ℂ := UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ₂) τ ^ (-2 : ℤ) with ha_def
  set b : ℂ := heckeAutomorphicDefect γ₂ τ with hb_def
  have ha : a ≠ 0 := zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ τ)
  let P : ℂ[X] := ∑ m : Fin (p + 1),
    (Polynomial.C (F m τ) * (Polynomial.C a * Polynomial.X + Polynomial.C b) ^ (m : ℕ) -
      Polynomial.C ((F m ∣[k - 2 * (m : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ₂) τ) *
        (Polynomial.C a * Polynomial.X) ^ (m : ℕ))
  have hP0 : P = 0 := polynomial_eq_zero_of_forall_heckeDefect hμ (γ₂ • τ) P fun γ₁ ↦ by
    set x := heckeAutomorphicDefect γ₁.1 (γ₂ • τ) with hx_def
    change P.eval x = 0
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Finset.sum_sub_distrib]
    have hlhs : ∑ m : Fin (p + 1), F m τ * (a * x + b) ^ (m : ℕ) =
        (f ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ (γ₁.1 * γ₂)) τ := by
      rw [hF.2.2 (γ₁.1 * γ₂) ((heckeSLGroup μ).mul_mem γ₁.2 hγ₂) τ]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [heckeAutomorphicDefect_mul, Pi.add_apply, slash_mapGL_apply, ← ha_def, ← hb_def,
        ← hx_def, mul_comm x a]
    have hrhs : ∑ m : Fin (p + 1),
        (F m ∣[k - 2 * (m : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ₂) τ * (a * x) ^ (m : ℕ) =
        ((f ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ₁.1) ∣[k]
          Matrix.SpecialLinearGroup.mapGL ℝ γ₂) τ := by
      rw [show f ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ₁.1 =
          ∑ m : Fin (p + 1), F m * heckeAutomorphicDefect γ₁.1 ^ (m : ℕ) by
        ext z; simpa using hF.2.2 γ₁.1 γ₁.2 z, SlashAction.sum_slash, Finset.sum_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      conv_rhs =>
        rw [show k = (k - 2 * (m : ℤ)) + (m : ℕ) * (2 : ℤ) by ring,
          mul_slash_mapGL, pow_slash_mapGL]
      simp only [Pi.mul_apply, Pi.pow_apply, slash_mapGL_apply, ← ha_def, ← hx_def, mul_comm x a]
    rw [hlhs, hrhs, map_mul, SlashAction.slash_mul, sub_self]
  have hcp : P.coeff p = 0 := by rw [hP0, Polynomial.coeff_zero]
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hcp
  have hcoeff1 (m : ℕ) : ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ m).coeff p =
      a ^ m * ((b / a) ^ (m - p) * (m.choose p : ℂ)) := by
    rw [show Polynomial.C a * Polynomial.X + Polynomial.C b =
        Polynomial.C a * (Polynomial.X + Polynomial.C (b / a)) by
      rw [mul_add, ← Polynomial.C_mul, mul_div_cancel₀ _ ha],
      mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
  rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero (s := Finset.univ) (fun (i : Fin p) _ ↦ by
    have hne : p ≠ (i : ℕ) := ne_of_gt i.isLt
    rw [hcoeff1, Fin.val_castSucc, Nat.choose_eq_zero_of_lt i.isLt, Nat.cast_zero, mul_pow,
      ← Polynomial.C_pow, Polynomial.coeff_C_mul_X_pow, ite_eq_right hne]
    ring)] at hcp
  simp only [Fin.val_last, zero_add] at hcp
  rw [hcoeff1 p, tsub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, mul_one, mul_pow,
    ← Polynomial.C_pow, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, ← sub_mul] at hcp
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hcp).resolve_right (pow_ne_zero p ha))).symm

private def heckeTermWitness {μ : ℕ} (hμ : 3 ≤ μ) {k : ℤ} {p : ℕ}
    (j : Fin (p + 1)) (gj : ModularForm (heckeGLGroup μ) (k - 2 * (j : ℤ))) :
    Fin (p + 1) → ℍ → ℂ := fun m ↦
  if (m : ℕ) < (j : ℕ) + 1 then
    (((j : ℕ).choose m : ℂ) *
      (2 * Real.pi * Complex.I * heckeEisenstein2Anomaly μ) ^ (m : ℕ)) •
      ((gj : ℍ → ℂ) * heckeEisenstein2 μ hμ ^ ((j : ℕ) - (m : ℕ)))
  else 0

private lemma heckeTermWitness_isHeckeQuasiAutomorphicWitness {μ : ℕ} (hμ : 3 ≤ μ)
    {k : ℤ} {p : ℕ} (j : Fin (p + 1)) (gj : ModularForm (heckeGLGroup μ) (k - 2 * (j : ℤ))) :
    IsHeckeQuasiAutomorphicWitness μ k p
      ((gj : ℍ → ℂ) * heckeEisenstein2 μ hμ ^ (j : ℕ)) (heckeTermWitness hμ j gj) := by
  have hbdd (n : ℕ) {c : OnePoint ℝ} (hc : IsCusp c (heckeGLGroup μ)) :
      c.IsBoundedAt (heckeEisenstein2 μ hμ ^ n) (2 * (n : ℤ)) := by
    induction n with
    | zero => simpa using isBoundedAt_hecke_const_zero (c := c) 1
    | succ n ih =>
      rw [pow_succ, show (2 * (((n : ℕ) + 1 : ℕ) : ℤ)) = 2 * (n : ℤ) + 2 by omega]
      obtain ⟨F, hF⟩ := heckeEisenstein2_mem_heckeQuasiAutomorphicSubmodule hμ
      have hbE : c.IsBoundedAt (heckeEisenstein2 μ hμ) 2 := by
        simpa [hF.apply_zero] using hF.2.1 0 hc
      exact isBoundedAt_hecke_mul ih hbE
  refine ⟨fun m ↦ by
      dsimp [heckeTermWitness]
      split_ifs
      exacts [((gj.holo'.mul ((heckeEisenstein2_mdifferentiable μ hμ).pow _)).const_smul _),
        fun _ ↦ mdifferentiableAt_const],
    fun m c hc ↦ ?_, fun γ hγ τ ↦ ?_⟩
  · dsimp [heckeTermWitness]
    split_ifs with hm
    · rw [show k - 2 * (m : ℤ) = (k - 2 * (j : ℤ)) + 2 * (((j : ℕ) - (m : ℕ) : ℕ) : ℤ)
        by omega]
      exact isBoundedAt_const_smul _ (isBoundedAt_hecke_mul (gj.bdd_at_cusps' hc)
        (hbdd _ hc))
    · exact isBoundedAt_zero
  · have hgj : (gj : ℍ → ℂ) ∣[k - 2 * (j : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ = gj :=
      gj.slash_action_eq' _ (heckeGLGroup_def μ ▸ Subgroup.mem_map_of_mem _ hγ)
    have hsl : ((gj : ℍ → ℂ) * heckeEisenstein2 μ hμ ^ (j : ℕ)) ∣[k]
        Matrix.SpecialLinearGroup.mapGL ℝ γ =
        (gj : ℍ → ℂ) *
          (heckeEisenstein2 μ hμ ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ) ^ (j : ℕ) := by
      simpa only [show (k - 2 * (j : ℤ)) + (j : ℕ) * (2 : ℤ) = k by ring,
        pow_slash_mapGL, hgj] using
        mul_slash_mapGL (k - 2 * (j : ℤ)) ((j : ℕ) * (2 : ℤ)) γ
          (gj : ℍ → ℂ) (heckeEisenstein2 μ hμ ^ (j : ℕ))
    rw [hsl, heckeEisenstein2_slash_eq_add_smul_heckeAutomorphicDefect hμ hγ, Pi.mul_apply,
      Pi.pow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_comm (heckeEisenstein2 μ hμ τ),
      add_pow, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum,
      ← sum_dite_lt_eq_hecke (Nat.le_of_lt_succ j.isLt) (fun a : Fin ((j : ℕ) + 1) ↦
        gj τ * (((2 * Real.pi * Complex.I * heckeEisenstein2Anomaly μ) *
          heckeAutomorphicDefect γ τ) ^ (a : ℕ) *
            heckeEisenstein2 μ hμ τ ^ ((j : ℕ) - a) * ((j : ℕ).choose a : ℂ)))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp [heckeTermWitness]
    split_ifs with hm
    · simp only [Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul, mul_pow]
      ring
    · simp

private def heckeKanekoZagierLinearMap (μ : ℕ) (hμ : 3 ≤ μ) (k : ℤ) (p : ℕ) :
    (∀ j : Fin (p + 1), ModularForm (heckeGLGroup μ) (k - 2 * (j : ℤ))) →ₗ[ℂ]
      heckeQuasiAutomorphicSubmodule μ k p where
  toFun g := ⟨∑ j : Fin (p + 1), (g j : ℍ → ℂ) * heckeEisenstein2 μ hμ ^ (j : ℕ),
    Submodule.sum_mem _ fun j _ ↦
      ⟨heckeTermWitness hμ j (g j), heckeTermWitness_isHeckeQuasiAutomorphicWitness hμ j (g j)⟩⟩
  map_add' _ _ := by ext τ; simp [Finset.sum_apply, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext τ; simp [Finset.sum_apply, Finset.mul_sum]

private lemma heckeKanekoZagierLinearMap_bijective (μ : ℕ) (hμ : 3 ≤ μ) (k : ℤ) (p : ℕ) :
    Function.Bijective (heckeKanekoZagierLinearMap μ hμ k p) := by
  let κ : ℂ := 2 * Real.pi * Complex.I * heckeEisenstein2Anomaly μ
  have hκ : κ ≠ 0 := two_mul_pi_mul_I_mul_heckeEisenstein2Anomaly_ne_zero hμ
  refine ⟨?_, ?_⟩
  · induction p generalizing k with
    | zero =>
      intro g₁ g₂ h
      ext j τ
      rw [Fin.eq_zero j]
      simpa [heckeKanekoZagierLinearMap] using congrFun (congrArg Subtype.val h) τ
    | succ p ih =>
      intro g₁ g₂ h
      let d := g₁ - g₂
      have hsum : (∑ j : Fin (p + 2), (d j : ℍ → ℂ) * heckeEisenstein2 μ hμ ^ (j : ℕ)) = 0 :=
        congrArg Subtype.val
          (by rw [map_sub, h, sub_self] : heckeKanekoZagierLinearMap μ hμ k (p + 1) d = 0)
      have hwit : IsHeckeQuasiAutomorphicWitness μ k (p + 1) 0
          (∑ j, heckeTermWitness hμ j (d j)) := by
        rw [← hsum]
        refine ⟨fun m ↦ by
            rw [Finset.sum_apply]
            exact MDifferentiable.sum fun j _ ↦
              (heckeTermWitness_isHeckeQuasiAutomorphicWitness hμ j (d j)).1 m,
          fun m _ hc ↦ by
            rw [Finset.sum_apply]
            exact isBoundedAt_sum Finset.univ fun j _ ↦
              (heckeTermWitness_isHeckeQuasiAutomorphicWitness hμ j (d j)).2.1 m hc,
          fun γ hγ τ ↦ ?_⟩
        rw [SlashAction.sum_slash, Finset.sum_apply]
        simp_rw [(heckeTermWitness_isHeckeQuasiAutomorphicWitness hμ _ (d _)).2.2 γ hγ τ]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.sum_apply, Finset.sum_mul]
      have huniq := hwit.unique hμ (IsHeckeQuasiAutomorphicWitness.zero μ k (p + 1))
      have hlast : d (Fin.last (p + 1)) = 0 := by
        ext τ
        have hτ := congrFun (congrFun huniq (Fin.last (p + 1))) τ
        simp only [Finset.sum_apply, Pi.zero_apply] at hτ
        rw [Finset.sum_eq_single (Fin.last (p + 1))] at hτ
        · simp only [heckeTermWitness, Fin.val_last, Nat.lt_succ_self, ite_true, Nat.choose_self,
            Nat.cast_one, one_mul, tsub_self, pow_zero, mul_one, Pi.smul_apply,
            smul_eq_mul] at hτ
          exact (mul_eq_zero.mp hτ).resolve_left (pow_ne_zero _ hκ)
        · intro j _ hj
          have hnot : ¬ ((Fin.last (p + 1) : Fin (p + 2)) : ℕ) < (j : ℕ) + 1 := by
            simp only [Fin.val_last]
            exact not_lt_of_ge (Nat.succ_le_of_lt
              (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (Fin.val_ne_of_ne hj)))
          rw [heckeTermWitness, ite_eq_right hnot, Pi.zero_apply]
        · simp
      have hd_eq : (fun i : Fin (p + 1) ↦ d i.castSucc) = 0 := ih k ((Subtype.ext <| by
        rw [Fin.sum_univ_castSucc] at hsum
        simpa [heckeKanekoZagierLinearMap, hlast] using hsum).trans (map_zero _).symm)
      exact funext fun j ↦ j.lastCases (sub_eq_zero.mp hlast)
        (fun i ↦ sub_eq_zero.mp (congrFun hd_eq i))
  · induction p generalizing k with
    | zero =>
      rintro ⟨f, hmem⟩
      obtain ⟨g0, rfl⟩ := mem_heckeQuasiAutomorphicSubmodule_zero_iff.mp hmem
      let g : ∀ j : Fin 1, ModularForm (heckeGLGroup μ) (k - 2 * (j : ℤ)) :=
        Fin.cons (α := fun j : Fin 1 ↦ ModularForm (heckeGLGroup μ) (k - 2 * (j : ℤ)))
          (g0.mcast (by simp) rfl) (fun i : Fin 0 ↦ i.elim0)
      exact ⟨g, Subtype.ext <| by
        change (∑ j : Fin 1, (g j : ℍ → ℂ) * heckeEisenstein2 μ hμ ^ (j : ℕ)) = g0
        simp [g]⟩
    | succ p ih =>
      rintro ⟨f, F, hF⟩
      let M_top : ModularForm (heckeGLGroup μ)
          (k - 2 * ((Fin.last (p + 1) : Fin (p + 2)) : ℤ)) :=
        { toFun := F _
          holo' := hF.1 _
          bdd_at_cusps' hc := hF.2.1 _ hc
          slash_action_eq' := by
            intro g hg
            rw [heckeGLGroup_def] at hg
            obtain ⟨γ, hγ, rfl⟩ := hg
            exact hF.top_slash_invariant hμ hγ }
      let g_top := (κ⁻¹ ^ (p + 1)) • M_top
      have htop_wit :=
        heckeTermWitness_isHeckeQuasiAutomorphicWitness hμ (p := p + 1) (Fin.last (p + 1)) g_top
      let f' : ℍ → ℂ :=
        f - (g_top : ℍ → ℂ) * heckeEisenstein2 μ hμ ^ ((Fin.last (p + 1) : Fin (p + 2)) : ℕ)
      let F' : Fin (p + 2) → ℍ → ℂ := F - heckeTermWitness hμ (Fin.last (p + 1)) g_top
      have hF'_last : F' (Fin.last (p + 1)) = 0 := by
        ext τ
        simp only [F', Pi.sub_apply, heckeTermWitness, Fin.val_last, Nat.lt_succ_self, ite_true,
          Nat.choose_self, Nat.cast_one, one_mul, tsub_self, pow_zero, mul_one, Pi.smul_apply,
          smul_eq_mul, g_top, M_top]
        have hκpow : κ ^ (p + 1) * κ⁻¹ ^ (p + 1) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hκ, one_pow]
        change F _ τ - κ ^ (p + 1) * (κ⁻¹ ^ (p + 1) * F _ τ) = 0
        linear_combination -F (Fin.last (p + 1)) τ * hκpow
      have hF'_init : IsHeckeQuasiAutomorphicWitness μ k p f'
          (fun i : Fin (p + 1) ↦ F' i.castSucc) := by
        have hF'_wit := hF.add (htop_wit.smul (-1 : ℂ))
        have hF'_eq : F' = F + (-1 : ℂ) • heckeTermWitness hμ (Fin.last (p + 1)) g_top := by
          ext m τ; simp [F', sub_eq_add_neg]
        refine ⟨fun i ↦ hF'_eq ▸ hF'_wit.1 i.castSucc,
          fun i _ hc ↦ hF'_eq ▸ hF'_wit.2.1 i.castSucc hc, fun γ hγ τ ↦ ?_⟩
        have hd : (f' ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ) τ =
            (f ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ) τ -
              (((g_top : ℍ → ℂ) *
                heckeEisenstein2 μ hμ ^ ((Fin.last (p + 1) : Fin (p + 2)) : ℕ)) ∣[k]
                Matrix.SpecialLinearGroup.mapGL ℝ γ) τ := by
          dsimp only [f']
          rw [SlashAction.sub_slash, Pi.sub_apply]
        have hsub : (f' ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ) τ =
            ∑ m : Fin (p + 2), F' m τ * heckeAutomorphicDefect γ τ ^ (m : ℕ) := by
          rw [hd, hF.2.2 γ hγ τ, htop_wit.2.2 γ hγ τ, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp [F', sub_mul]
        rw [hsub, Fin.sum_univ_castSucc, hF'_last]
        simp
      obtain ⟨g_init, hg_init⟩ := ih k ⟨f', _, hF'_init⟩
      let g : ∀ j : Fin (p + 2), ModularForm (heckeGLGroup μ) (k - 2 * (j : ℤ)) :=
        Fin.snoc (α := fun j : Fin (p + 2) ↦ ModularForm (heckeGLGroup μ) (k - 2 * (j : ℤ)))
          g_init g_top
      refine ⟨g, Subtype.ext ?_⟩
      change (∑ j : Fin (p + 2), (g j : ℍ → ℂ) * heckeEisenstein2 μ hμ ^ (j : ℕ)) = f
      rw [Fin.sum_univ_castSucc]
      simp only [g, Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last]
      have hgv : (∑ i : Fin (p + 1), (g_init i : ℍ → ℂ) * heckeEisenstein2 μ hμ ^ (i : ℕ)) = f' :=
        congrArg Subtype.val hg_init
      rw [hgv]
      dsimp only [f']
      abel

/-- **Kaneko–Zagier polynomial decomposition on Hecke triangle groups**: for `3 ≤ μ`,
`(g₀, ..., gₚ) ↦ ∑ j, gⱼ * E_{2,μ}^j` is a `ℂ`-linear isomorphism
`∏ j, ModularForm (heckeGLGroup μ) (k - 2j) ≃ₗ[ℂ] heckeQuasiAutomorphicSubmodule μ k p`. -/
def heckeKanekoZagierEquiv (μ : ℕ) (hμ : 3 ≤ μ) (k : ℤ) (p : ℕ) :
    (∀ j : Fin (p + 1), ModularForm (heckeGLGroup μ) (k - 2 * (j : ℤ))) ≃ₗ[ℂ]
      heckeQuasiAutomorphicSubmodule μ k p :=
  LinearEquiv.ofBijective (heckeKanekoZagierLinearMap μ hμ k p)
    (heckeKanekoZagierLinearMap_bijective μ hμ k p)

/-- Underlying function formula for `PaperLib.ModularForm.heckeKanekoZagierEquiv`. -/
@[simp]
theorem heckeKanekoZagierEquiv_apply (μ : ℕ) (hμ : 3 ≤ μ) (k : ℤ) (p : ℕ)
    (g : ∀ j : Fin (p + 1), ModularForm (heckeGLGroup μ) (k - 2 * (j : ℤ))) :
    (heckeKanekoZagierEquiv μ hμ k p g : ℍ → ℂ) =
      ∑ j : Fin (p + 1), (g j : ℍ → ℂ) * heckeEisenstein2 μ hμ ^ (j : ℕ) := by
  rfl

/-- Odd-weight vanishing: `heckeQuasiAutomorphicSubmodule μ k p = ⊥` for odd `k` (`3 ≤ μ`). -/
theorem heckeQuasiAutomorphicSubmodule_odd_eq_bot {μ : ℕ} (hμ : 3 ≤ μ) {k : ℤ}
    (hk : Odd k) (p : ℕ) : heckeQuasiAutomorphicSubmodule μ k p = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  obtain ⟨g, hg⟩ := (heckeKanekoZagierEquiv μ hμ k p).surjective ⟨f, hf⟩
  have hg0 : g = 0 := by
    ext j τ
    have hodd : Odd (k - 2 * (j : ℤ)) := hk.sub_even (even_two_mul _)
    simp [modularForm_heckeGLGroup_odd_eq_zero hodd (g j)]
  exact (Submodule.mem_bot ℂ).mpr (congrArg Subtype.val ((hg0 ▸ hg).symm.trans (map_zero _)))

/-- In weight `2` and depth `0`, `heckeQuasiAutomorphicSubmodule μ 2 0 = ⊥` (`3 ≤ μ`). -/
theorem heckeQuasiAutomorphicSubmodule_two_zero_eq_bot {μ : ℕ} (hμ : 3 ≤ μ) :
    heckeQuasiAutomorphicSubmodule μ 2 0 = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  obtain ⟨g, rfl⟩ := mem_heckeQuasiAutomorphicSubmodule_zero_iff.mp hf
  rw [modularForm_heckeGLGroup_two_eq_zero hμ g]
  exact (Submodule.mem_bot ℂ).mpr rfl

/-- Base case in weight `2` and depth `1`: every form in `heckeQuasiAutomorphicSubmodule μ 2 1`
is a scalar multiple of `heckeEisenstein2 μ hμ`. -/
theorem mem_heckeQuasiAutomorphicSubmodule_two_one_iff {μ : ℕ} (hμ : 3 ≤ μ) {f : ℍ → ℂ} :
    f ∈ heckeQuasiAutomorphicSubmodule μ 2 1 ↔ ∃ c : ℂ, f = c • heckeEisenstein2 μ hμ := by
  constructor
  · intro hf
    obtain ⟨g, hg⟩ := (heckeKanekoZagierEquiv μ hμ 2 1).surjective ⟨f, hf⟩
    have hg0 : g 0 = 0 := modularForm_heckeGLGroup_two_eq_zero hμ (g 0)
    have hconst : ∀ z : ℍ, (g 1 : ℍ → ℂ) z = (g 1 : ℍ → ℂ) UpperHalfPlane.I := fun z ↦
      modularForm_heckeGLGroup_zero_eq_const hμ (g 1) z UpperHalfPlane.I
    refine ⟨g 1 UpperHalfPlane.I, ?_⟩
    have hval : (∑ j : Fin 2, (g j : ℍ → ℂ) * heckeEisenstein2 μ hμ ^ (j : ℕ)) = f :=
      congrArg Subtype.val hg
    rw [Fin.sum_univ_two, hg0] at hval
    ext z
    have hz := congrFun hval z
    simp only [FunLike.coe_zero, zero_mul, zero_add, Fin.val_one, pow_one, Pi.mul_apply] at hz
    rw [← hz, hconst z]
    rfl
  · rintro ⟨c, rfl⟩
    exact (heckeQuasiAutomorphicSubmodule μ 2 1).smul_mem c
      (heckeEisenstein2_mem_heckeQuasiAutomorphicSubmodule hμ)

end KanekoZagier

end PaperLib.ModularForm

end
