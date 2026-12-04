/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ArchimedeanDoublingHoweKType.HuaMatrixBall
public import PaperLib.NumberTheory.LFunctions.ComplexGammaFactor

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases

/-!
# Siegel Induced Sections, $K$-Types, and Higher-Rank Archimedean Doubling Integrals

This module develops the archimedean Siegel parabolic induced representations of
$\mathrm{U}_{\mathrm{hyp}}(n, n; \mathbb{C})$ ($n = p + q$), their scalar $(a, b)$-type
sections on the maximal compact subgroup $K_n \simeq \mathrm{U}(n) \times \mathrm{U}(n)$, and the
higher-rank doubling zeta integral pairing over the contractive matrix ball $I_{p, q}$:

1. **Siegel parabolic subgroup and induced space**:
   `ArchimedeanDoubling.siegelParabolicSubgroup`, `ArchimedeanDoubling.siegelInducedChar`, and
   `ArchimedeanDoubling.SiegelInducedSpace`, establishing multiplicativity of the parabolic
   character `siegelInducedChar_mul`.
2. **Continuous $(a, b)$-type Siegel sections**:
   `ArchimedeanDoubling.siegelSectionNormSq` (proving strict positivity everywhere via positive
   definiteness of $g_{22} g_{22}^* + g_{21} g_{21}^*$),
   `ArchimedeanDoubling.siegelScalarKTypeSection`,
   continuity (`siegelScalarKTypeSection_continuous`),
   membership in `SiegelInducedSpace n (a + b) s`,
   and right $K_n$-equivariance `siegelScalarKTypeSection_right_compact` with character
   $(\det u_1)^a (\det u_2)^b$.
3. **Higher-rank doubling pairing and Godement normalization**:
   `ArchimedeanDoubling.holomorphicDiscreteMatrixCoeff`,
   `ArchimedeanDoubling.doublingBallZetaIntegral`,
   the exact pairing identity `doubling_pairing_eq_rectGenericNorm_cpow` equating the product of the
   scalar holomorphic discrete-series coefficient and the $(-m, l - m)$-type Siegel section on
   $(g_1, 1)$ to $\det(1 - Z Z^*)^{s + (l + p + q)/2}$, Hua ratio evaluation
   `doublingBallZetaIntegral_eq_huaGammaRatio`, explicit Pochhammer polynomial cancellation of
   `doublingBallZetaIntegral * siegelGodementFactor / doublingNormalizingFactor`, half-plane
   nonvanishing `doublingBallZetaIntegral_mul_godement_div_normalizing_ne_zero`, and a non-compact
   rank-$(2, 1)$ witness.
-/

namespace ArchimedeanDoubling

open scoped Matrix ComplexConjugate ComplexOrder ENNReal
open MeasureTheory Metric Set UnitaryHoweDuality

public section

/-! ### 1. Siegel Parabolic Subgroup and Induced Representation Space -/

section SiegelParabolic

/-- The Siegel parabolic subgroup $P_n \le \mathrm{U}_{\mathrm{hyp}}(n, n; \mathbb{C})$
consisting of block upper-triangular elements (`toBlocks₂₁ = 0`). -/
def siegelParabolicSubgroup (n : ℕ) : Subgroup (PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ) where
  carrier := {p | (p : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).toBlocks₂₁ = 0}
  one_mem' := by
    change (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).toBlocks₂₁ = 0
    ext i j
    simp [Matrix.toBlocks₂₁]
  mul_mem' {p₁ p₂} hp₁ hp₂ := by
    have hp1 : p₁.1 = Matrix.fromBlocks p₁.1.toBlocks₁₁ p₁.1.toBlocks₁₂ 0 p₁.1.toBlocks₂₂ := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks p₁.1, hp₁]
    have hp2 : p₂.1 = Matrix.fromBlocks p₂.1.toBlocks₁₁ p₂.1.toBlocks₁₂ 0 p₂.1.toBlocks₂₂ := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks p₂.1, hp₂]
    change (p₁.1 * p₂.1).toBlocks₂₁ = 0
    rw [hp1, hp2, Matrix.fromBlocks_multiply]
    simp
  inv_mem' {p} hp := by
    change (PaperLib.Matrix.splitHyperbolicForm n ℂ * p.1ᴴ *
      PaperLib.Matrix.splitHyperbolicForm n ℂ).toBlocks₂₁ = 0
    have hp1 : p.1 = Matrix.fromBlocks p.1.toBlocks₁₁ p.1.toBlocks₁₂ 0 p.1.toBlocks₂₂ := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks p.1, hp]
    rw [hp1, PaperLib.Matrix.splitHyperbolicForm_def, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp

@[simp]
theorem mem_siegelParabolicSubgroup_iff {n : ℕ} {p : PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ} :
    p ∈ siegelParabolicSubgroup n ↔
      (p : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).toBlocks₂₁ = 0 := by
  rfl

private lemma siegelParabolic_toBlocks₁₁_mul_toBlocks₂₂_conjTranspose {n : ℕ}
    (p : siegelParabolicSubgroup n) :
    (p.1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).toBlocks₁₁ *
      (p.1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).toBlocks₂₂ᴴ = 1 := by
  have hp : (p.1 : Matrix _ _ ℂ) =
      Matrix.fromBlocks p.1.1.toBlocks₁₁ p.1.1.toBlocks₁₂ 0 p.1.1.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks p.1.1, mem_siegelParabolicSubgroup_iff.mp p.2]
  have hmem := p.1.2
  rw [hp, PaperLib.Matrix.mem_hyperbolicUnitaryGroup_iff_blocks] at hmem
  simpa only [Matrix.conjTranspose_zero, Matrix.mul_zero, zero_add] using hmem.1

private lemma siegelParabolic_toBlocks₁₁_det_ne_zero {n : ℕ}
    (p : siegelParabolicSubgroup n) :
    (p.1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).toBlocks₁₁.det ≠ 0 := by
  intro h0
  have h := congrArg Matrix.det (siegelParabolic_toBlocks₁₁_mul_toBlocks₂₂_conjTranspose p)
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h
  exact zero_ne_one h

private lemma siegelParabolic_toBlocks₂₂_det {n : ℕ}
    (p : siegelParabolicSubgroup n) :
    (p.1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).toBlocks₂₂.det =
      (star (p.1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).toBlocks₁₁.det)⁻¹ := by
  have h := congrArg Matrix.det (siegelParabolic_toBlocks₁₁_mul_toBlocks₂₂_conjTranspose p)
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h
  have h1 : p.1.1.toBlocks₂₂.det * star p.1.1.toBlocks₁₁.det = 1 := by
    have hs := congrArg star h
    rw [star_mul, star_involutive, star_one] at hs
    exact hs
  exact eq_inv_of_mul_eq_one_left h1

private lemma siegelParabolic_mul_toBlocks₁₁ {n : ℕ} (p₁ p₂ : siegelParabolicSubgroup n) :
    ((p₁ * p₂ : siegelParabolicSubgroup n).1 :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).toBlocks₁₁ =
      (p₁.1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).toBlocks₁₁ *
        (p₂.1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).toBlocks₁₁ := by
  have hp1 : p₁.1.1 =
      Matrix.fromBlocks p₁.1.1.toBlocks₁₁ p₁.1.1.toBlocks₁₂ 0 p₁.1.1.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks p₁.1.1, mem_siegelParabolicSubgroup_iff.mp p₁.2]
  have hp2 : p₂.1.1 =
      Matrix.fromBlocks p₂.1.1.toBlocks₁₁ p₂.1.1.toBlocks₁₂ 0 p₂.1.1.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks p₂.1.1, mem_siegelParabolicSubgroup_iff.mp p₂.2]
  change (p₁.1.1 * p₂.1.1).toBlocks₁₁ = _
  rw [hp1, hp2, Matrix.fromBlocks_multiply]
  simp

/-- The normalized Siegel parabolic inducing character
$\chi_{s, k}(p) = |\det p_{11}|_{\mathbb{C}}^{s + n/2} (\det p_{11} / |\det p_{11}|)^k$. -/
noncomputable def siegelInducedChar (n : ℕ) (k : ℤ) (s : ℂ)
    (p : siegelParabolicSubgroup n) : ℂ :=
  Complex.archimedeanChar (s + (n : ℂ) / 2) k
    (p.1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).toBlocks₁₁.det

theorem siegelInducedChar_def (n : ℕ) (k : ℤ) (s : ℂ) (p : siegelParabolicSubgroup n) :
    siegelInducedChar n k s p =
      Complex.archimedeanChar (s + (n : ℂ) / 2) k
        (p.1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).toBlocks₁₁.det := by
  rfl

theorem siegelInducedChar_mul (n : ℕ) (k : ℤ) (s : ℂ)
    (p₁ p₂ : siegelParabolicSubgroup n) :
    siegelInducedChar n k s (p₁ * p₂) =
      siegelInducedChar n k s p₁ * siegelInducedChar n k s p₂ := by
  rw [siegelInducedChar_def, siegelInducedChar_def, siegelInducedChar_def,
    siegelParabolic_mul_toBlocks₁₁, Matrix.det_mul]
  exact Complex.archimedeanChar_mul _ _ (siegelParabolic_toBlocks₁₁_det_ne_zero p₁)
    (siegelParabolic_toBlocks₁₁_det_ne_zero p₂)

/-- The continuous Siegel degenerate principal series representation space
$I_n(s, k) = \mathrm{Ind}_{P_n}^{\mathrm{U}_{\mathrm{hyp}}(n, n)}(\chi_{s, k})$. -/
def SiegelInducedSpace (n : ℕ) (k : ℤ) (s : ℂ) :
    Set (PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ → ℂ) :=
  {f | Continuous f ∧ ∀ (p : siegelParabolicSubgroup n)
      (g : PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ),
    f (p.1 * g) = siegelInducedChar n k s p * f g}

theorem mem_SiegelInducedSpace_iff {n : ℕ} {k : ℤ} {s : ℂ}
    {f : PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ → ℂ} :
    f ∈ SiegelInducedSpace n k s ↔
      Continuous f ∧ ∀ (p : siegelParabolicSubgroup n)
          (g : PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ),
        f (p.1 * g) = siegelInducedChar n k s p * f g := by
  rfl

end SiegelParabolic

/-! ### 2. Continuous $(a, b)$-Type Siegel Sections -/

section SiegelKTypeSection

/-- Squared Siegel section norm $\det(g_{22} g_{22}^* + g_{21} g_{21}^*)$ on
`PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ`. -/
noncomputable def siegelSectionNormSq (n : ℕ)
    (g : PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ) : ℝ :=
  ((g.1.toBlocks₂₂ * g.1.toBlocks₂₂ᴴ + g.1.toBlocks₂₁ * g.1.toBlocks₂₁ᴴ).det).re

theorem siegelSectionNormSq_def (n : ℕ) (g : PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ) :
    siegelSectionNormSq n g =
      ((g.1.toBlocks₂₂ * g.1.toBlocks₂₂ᴴ + g.1.toBlocks₂₁ * g.1.toBlocks₂₁ᴴ).det).re := by
  rfl

private lemma hyperbolic_toBlocks_eqns {n : ℕ}
    (g : PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ) :
    g.1.toBlocks₁₂ * g.1.toBlocks₂₁ᴴ + g.1.toBlocks₁₁ * g.1.toBlocks₂₂ᴴ = 1 ∧
    g.1.toBlocks₂₂ * g.1.toBlocks₂₁ᴴ + g.1.toBlocks₂₁ * g.1.toBlocks₂₂ᴴ = 0 := by
  have hg : Matrix.fromBlocks g.1.toBlocks₁₁ g.1.toBlocks₁₂ g.1.toBlocks₂₁ g.1.toBlocks₂₂ ∈
      PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ := by
    rw [Matrix.fromBlocks_toBlocks]
    exact g.2
  rw [PaperLib.Matrix.mem_hyperbolicUnitaryGroup_iff_blocks] at hg
  exact ⟨hg.1, hg.2.2⟩

private lemma hyperbolic_toBlocks₂₂_mul_conjTranspose_add_posDef {n : ℕ}
    (g : PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ) :
    (g.1.toBlocks₂₂ * g.1.toBlocks₂₂ᴴ + g.1.toBlocks₂₁ * g.1.toBlocks₂₁ᴴ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.isHermitian_mul_conjTranspose_self _).add
      (Matrix.isHermitian_mul_conjTranspose_self _), fun v hv ↦ ?_⟩
  have h1 := (hyperbolic_toBlocks_eqns g).1
  have hne : g.1.toBlocks₂₂ᴴ *ᵥ v ≠ 0 ∨ g.1.toBlocks₂₁ᴴ *ᵥ v ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hv0 : v = 0 := by
      calc v = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
        _ = (g.1.toBlocks₁₂ * g.1.toBlocks₂₁ᴴ + g.1.toBlocks₁₁ * g.1.toBlocks₂₂ᴴ) *ᵥ v := by
            rw [h1]
        _ = g.1.toBlocks₁₂ *ᵥ (g.1.toBlocks₂₁ᴴ *ᵥ v) +
              g.1.toBlocks₁₁ *ᵥ (g.1.toBlocks₂₂ᴴ *ᵥ v) := by
            rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = 0 := by simp [hboth.1, hboth.2]
    exact hv hv0
  have hterm : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      star v ⬝ᵥ ((M * Mᴴ) *ᵥ v) =
        ((‖WithLp.toLp 2 (Mᴴ *ᵥ v)‖ ^ 2 : ℝ) : ℂ) := fun M ↦ by
    have hmul : star v ⬝ᵥ ((M * Mᴴ) *ᵥ v) = star (Mᴴ *ᵥ v) ⬝ᵥ (Mᴴ *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        show star v ᵥ* M = star (Mᴴ *ᵥ v) by
          rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]]
    rw [hmul, dotProduct_comm]
    have hin : (WithLp.toLp 2 (Mᴴ *ᵥ v)).ofLp ⬝ᵥ star (WithLp.toLp 2 (Mᴴ *ᵥ v)).ofLp =
        inner ℂ (WithLp.toLp 2 (Mᴴ *ᵥ v)) (WithLp.toLp 2 (Mᴴ *ᵥ v)) :=
      (EuclideanSpace.inner_eq_star_dotProduct _ _).symm
    change (WithLp.toLp 2 (Mᴴ *ᵥ v)).ofLp ⬝ᵥ star (WithLp.toLp 2 (Mᴴ *ᵥ v)).ofLp = _
    rw [hin, inner_self_eq_norm_sq_to_K]
    simp [sq]
  rw [Matrix.add_mulVec, dotProduct_add, hterm g.1.toBlocks₂₂, hterm g.1.toBlocks₂₁,
    ← Complex.ofReal_add, Complex.zero_lt_real]
  rcases hne with h22 | h21
  · have hn : WithLp.toLp 2 (g.1.toBlocks₂₂ᴴ *ᵥ v) ≠ 0 :=
      fun h ↦ h22 (congrArg WithLp.ofLp h)
    exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr hn) 2) (sq_nonneg _)
  · have hn : WithLp.toLp 2 (g.1.toBlocks₂₁ᴴ *ᵥ v) ≠ 0 :=
      fun h ↦ h21 (congrArg WithLp.ofLp h)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (norm_pos_iff.mpr hn) 2)

theorem siegelSectionNormSq_pos (n : ℕ) (g : PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ) :
    0 < siegelSectionNormSq n g :=
  (posDef_det_im_eq_zero_and_re_pos
    (hyperbolic_toBlocks₂₂_mul_conjTranspose_add_posDef g)).2

private lemma hyperbolic_toBlocks₂₂_add_toBlocks₂₁_mul_conjTranspose {n : ℕ}
    (g : PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ) :
    (g.1.toBlocks₂₂ + g.1.toBlocks₂₁) * (g.1.toBlocks₂₂ + g.1.toBlocks₂₁)ᴴ =
      g.1.toBlocks₂₂ * g.1.toBlocks₂₂ᴴ + g.1.toBlocks₂₁ * g.1.toBlocks₂₁ᴴ := by
  have h2 := (hyperbolic_toBlocks_eqns g).2
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  calc g.1.toBlocks₂₂ * g.1.toBlocks₂₂ᴴ + g.1.toBlocks₂₂ * g.1.toBlocks₂₁ᴴ +
        (g.1.toBlocks₂₁ * g.1.toBlocks₂₂ᴴ + g.1.toBlocks₂₁ * g.1.toBlocks₂₁ᴴ)
      = (g.1.toBlocks₂₂ * g.1.toBlocks₂₂ᴴ + g.1.toBlocks₂₁ * g.1.toBlocks₂₁ᴴ) +
          (g.1.toBlocks₂₂ * g.1.toBlocks₂₁ᴴ + g.1.toBlocks₂₁ * g.1.toBlocks₂₂ᴴ) := by abel
    _ = g.1.toBlocks₂₂ * g.1.toBlocks₂₂ᴴ + g.1.toBlocks₂₁ * g.1.toBlocks₂₁ᴴ := by
        rw [h2, add_zero]

private lemma hyperbolic_toBlocks₂₂_sub_toBlocks₂₁_mul_conjTranspose {n : ℕ}
    (g : PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ) :
    (g.1.toBlocks₂₂ - g.1.toBlocks₂₁) * (g.1.toBlocks₂₂ - g.1.toBlocks₂₁)ᴴ =
      g.1.toBlocks₂₂ * g.1.toBlocks₂₂ᴴ + g.1.toBlocks₂₁ * g.1.toBlocks₂₁ᴴ := by
  have h2 := (hyperbolic_toBlocks_eqns g).2
  rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  calc g.1.toBlocks₂₂ * g.1.toBlocks₂₂ᴴ - g.1.toBlocks₂₂ * g.1.toBlocks₂₁ᴴ -
        (g.1.toBlocks₂₁ * g.1.toBlocks₂₂ᴴ - g.1.toBlocks₂₁ * g.1.toBlocks₂₁ᴴ)
      = (g.1.toBlocks₂₂ * g.1.toBlocks₂₂ᴴ + g.1.toBlocks₂₁ * g.1.toBlocks₂₁ᴴ) -
          (g.1.toBlocks₂₂ * g.1.toBlocks₂₁ᴴ + g.1.toBlocks₂₁ * g.1.toBlocks₂₂ᴴ) := by abel
    _ = g.1.toBlocks₂₂ * g.1.toBlocks₂₂ᴴ + g.1.toBlocks₂₁ * g.1.toBlocks₂₁ᴴ := by
        rw [h2, sub_zero]

private lemma norm_det_toBlocks₂₂_add_toBlocks₂₁_sq {n : ℕ}
    (g : PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ) :
    ‖(g.1.toBlocks₂₂ + g.1.toBlocks₂₁).det‖ ^ 2 = siegelSectionNormSq n g := by
  have hdet := congrArg Matrix.det (hyperbolic_toBlocks₂₂_add_toBlocks₂₁_mul_conjTranspose g)
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq] at hdet
  have hre := congrArg Complex.re hdet
  rw [Complex.ofReal_re] at hre
  exact hre

private lemma norm_det_toBlocks₂₂_sub_toBlocks₂₁_sq {n : ℕ}
    (g : PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ) :
    ‖(g.1.toBlocks₂₂ - g.1.toBlocks₂₁).det‖ ^ 2 = siegelSectionNormSq n g := by
  have hdet := congrArg Matrix.det (hyperbolic_toBlocks₂₂_sub_toBlocks₂₁_mul_conjTranspose g)
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq] at hdet
  have hre := congrArg Complex.re hdet
  rw [Complex.ofReal_re] at hre
  exact hre

private lemma det_toBlocks₂₂_add_toBlocks₂₁_ne_zero {n : ℕ}
    (g : PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ) :
    (g.1.toBlocks₂₂ + g.1.toBlocks₂₁).det ≠ 0 := by
  intro h0
  have hsq := norm_det_toBlocks₂₂_add_toBlocks₂₁_sq g
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  exact (siegelSectionNormSq_pos n g).ne hsq

private lemma det_toBlocks₂₂_sub_toBlocks₂₁_ne_zero {n : ℕ}
    (g : PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ) :
    (g.1.toBlocks₂₂ - g.1.toBlocks₂₁).det ≠ 0 := by
  intro h0
  have hsq := norm_det_toBlocks₂₂_sub_toBlocks₂₁_sq g
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  exact (siegelSectionNormSq_pos n g).ne hsq

private lemma norm_inv_star_unit_div {z : ℂ} (hz : z ≠ 0) :
    (star z)⁻¹ / (‖(star z)⁻¹‖ : ℂ) = z / (‖z‖ : ℂ) := by
  rw [norm_inv, Complex.star_def, Complex.norm_conj, Complex.ofReal_inv, div_inv_eq_mul]
  have hstar : starRingEnd ℂ z ≠ 0 := (map_ne_zero _).mpr hz
  have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  field_simp [hstar, hnorm]
  rw [mul_comm (starRingEnd ℂ z) z, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow, sq]

/-- The standard scalar $(a, b)$-type Siegel section on
$\mathrm{U}_{\mathrm{hyp}}(n, n; \mathbb{C})$:
$$f_{s, a, b}(g) = \det(g_{22} g_{22}^* + g_{21} g_{21}^*)^{-(s + n/2)}
\left(\frac{\det(g_{22} + g_{21})}{|\det(g_{22} + g_{21})|}\right)^a
\left(\frac{\det(g_{22} - g_{21})}{|\det(g_{22} - g_{21})|}\right)^b.$$ -/
noncomputable def siegelScalarKTypeSection (n : ℕ) (a b : ℤ) (s : ℂ)
    (g : PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ) : ℂ :=
  let dPlus := (g.1.toBlocks₂₂ + g.1.toBlocks₂₁).det
  let dMinus := (g.1.toBlocks₂₂ - g.1.toBlocks₂₁).det
  (siegelSectionNormSq n g : ℂ) ^ (-(s + (n : ℂ) / 2)) *
    (dPlus / (‖dPlus‖ : ℂ)) ^ a * (dMinus / (‖dMinus‖ : ℂ)) ^ b

theorem siegelScalarKTypeSection_def (n : ℕ) (a b : ℤ) (s : ℂ)
    (g : PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ) :
    siegelScalarKTypeSection n a b s g =
      let dPlus := (g.1.toBlocks₂₂ + g.1.toBlocks₂₁).det
      let dMinus := (g.1.toBlocks₂₂ - g.1.toBlocks₂₁).det
      (siegelSectionNormSq n g : ℂ) ^ (-(s + (n : ℂ) / 2)) *
        (dPlus / (‖dPlus‖ : ℂ)) ^ a * (dMinus / (‖dMinus‖ : ℂ)) ^ b := by
  rfl

theorem siegelScalarKTypeSection_continuous (n : ℕ) (a b : ℤ) (s : ℂ) :
    Continuous (siegelScalarKTypeSection n a b s) := by
  have hg : Continuous (fun g : PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ ↦ g.1) :=
    continuous_subtype_val
  have h21 : Continuous (fun g : PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ ↦ g.1.toBlocks₂₁) :=
    continuous_matrix fun i j ↦ hg.matrix_elem (.inr i) (.inl j)
  have h22 : Continuous (fun g : PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ ↦ g.1.toBlocks₂₂) :=
    continuous_matrix fun i j ↦ hg.matrix_elem (.inr i) (.inr j)
  have hnormsq : Continuous (fun g : PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ ↦
      (siegelSectionNormSq n g : ℂ)) :=
    Complex.continuous_ofReal.comp <| Complex.continuous_re.comp <|
      ((h22.matrix_mul h22.matrix_conjTranspose).add
        (h21.matrix_mul h21.matrix_conjTranspose)).matrix_det
  have hcpow : Continuous (fun g : PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ ↦
      (siegelSectionNormSq n g : ℂ) ^ (-(s + (n : ℂ) / 2))) :=
    hnormsq.cpow continuous_const fun g ↦
      Complex.mem_slitPlane_iff.mpr (.inl (siegelSectionNormSq_pos n g))
  have hdPlus : Continuous (fun g : PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ ↦
      (g.1.toBlocks₂₂ + g.1.toBlocks₂₁).det) :=
    (h22.add h21).matrix_det
  have hdMinus : Continuous (fun g : PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ ↦
      (g.1.toBlocks₂₂ - g.1.toBlocks₂₁).det) :=
    (h22.sub h21).matrix_det
  have hzPlus : Continuous (fun g : PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ ↦
      ((g.1.toBlocks₂₂ + g.1.toBlocks₂₁).det /
        (‖(g.1.toBlocks₂₂ + g.1.toBlocks₂₁).det‖ : ℂ)) ^ a) := by
    refine Continuous.zpow₀ ?_ a fun g ↦ Or.inl ?_
    · exact hdPlus.div (Complex.continuous_ofReal.comp hdPlus.norm) fun g ↦
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (det_toBlocks₂₂_add_toBlocks₂₁_ne_zero g))
    · exact div_ne_zero (det_toBlocks₂₂_add_toBlocks₂₁_ne_zero g)
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
          (det_toBlocks₂₂_add_toBlocks₂₁_ne_zero g)))
  have hzMinus : Continuous (fun g : PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ ↦
      ((g.1.toBlocks₂₂ - g.1.toBlocks₂₁).det /
        (‖(g.1.toBlocks₂₂ - g.1.toBlocks₂₁).det‖ : ℂ)) ^ b) := by
    refine Continuous.zpow₀ ?_ b fun g ↦ Or.inl ?_
    · exact hdMinus.div (Complex.continuous_ofReal.comp hdMinus.norm) fun g ↦
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (det_toBlocks₂₂_sub_toBlocks₂₁_ne_zero g))
    · exact div_ne_zero (det_toBlocks₂₂_sub_toBlocks₂₁_ne_zero g)
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
          (det_toBlocks₂₂_sub_toBlocks₂₁_ne_zero g)))
  exact (hcpow.mul hzPlus).mul hzMinus

private lemma cpow_neg_ofReal_inv {r : ℝ} (hr : 0 < r) (w : ℂ) :
    (((r⁻¹ : ℝ) : ℂ)) ^ (-w) = (r : ℂ) ^ w := by
  have h1 : (((r⁻¹ : ℝ) : ℂ)) ^ (-w) * (r : ℂ) ^ (-w) = 1 := by
    rw [← Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr hr.le) hr.le,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne', Complex.ofReal_one, Complex.one_cpow]
  have h2 : (r : ℂ) ^ (-w) * (r : ℂ) ^ w = 1 := by
    rw [Complex.cpow_neg, inv_mul_cancel₀
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hr.ne')))]
  calc (((r⁻¹ : ℝ) : ℂ)) ^ (-w)
      = (((r⁻¹ : ℝ) : ℂ)) ^ (-w) * ((r : ℂ) ^ (-w) * (r : ℂ) ^ w) := by rw [h2, mul_one]
    _ = ((((r⁻¹ : ℝ) : ℂ)) ^ (-w) * (r : ℂ) ^ (-w)) * (r : ℂ) ^ w := by rw [mul_assoc]
    _ = (r : ℂ) ^ w := by rw [h1, one_mul]

/-- The scalar $(a, b)$-type Siegel section belongs to the induced space
`SiegelInducedSpace n (a + b) s`. -/
theorem siegelScalarKTypeSection_mem_SiegelInducedSpace (n : ℕ) (a b : ℤ) (s : ℂ) :
    siegelScalarKTypeSection n a b s ∈ SiegelInducedSpace n (a + b) s := by
  refine ⟨siegelScalarKTypeSection_continuous n a b s, fun p g ↦ ?_⟩
  have hp : p.1.1 = Matrix.fromBlocks p.1.1.toBlocks₁₁ p.1.1.toBlocks₁₂ 0 p.1.1.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks p.1.1, mem_siegelParabolicSubgroup_iff.mp p.2]
  have hg : g.1 = Matrix.fromBlocks g.1.toBlocks₁₁ g.1.toBlocks₁₂ g.1.toBlocks₂₁ g.1.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks g.1).symm
  have hmul : (p.1 * g).1 = Matrix.fromBlocks
      (p.1.1.toBlocks₁₁ * g.1.toBlocks₁₁ + p.1.1.toBlocks₁₂ * g.1.toBlocks₂₁)
      (p.1.1.toBlocks₁₁ * g.1.toBlocks₁₂ + p.1.1.toBlocks₁₂ * g.1.toBlocks₂₂)
      (p.1.1.toBlocks₂₂ * g.1.toBlocks₂₁)
      (p.1.1.toBlocks₂₂ * g.1.toBlocks₂₂) := by
    change p.1.1 * g.1 = _
    conv_lhs => rw [hp, hg, Matrix.fromBlocks_multiply]
    simp
  have h21 : (p.1 * g).1.toBlocks₂₁ = p.1.1.toBlocks₂₂ * g.1.toBlocks₂₁ := by
    rw [hmul, Matrix.toBlocks_fromBlocks₂₁]
  have h22 : (p.1 * g).1.toBlocks₂₂ = p.1.1.toBlocks₂₂ * g.1.toBlocks₂₂ := by
    rw [hmul, Matrix.toBlocks_fromBlocks₂₂]
  have hadd : (p.1 * g).1.toBlocks₂₂ + (p.1 * g).1.toBlocks₂₁ =
      p.1.1.toBlocks₂₂ * (g.1.toBlocks₂₂ + g.1.toBlocks₂₁) := by
    rw [h22, h21, Matrix.mul_add]
  have hsub : (p.1 * g).1.toBlocks₂₂ - (p.1 * g).1.toBlocks₂₁ =
      p.1.1.toBlocks₂₂ * (g.1.toBlocks₂₂ - g.1.toBlocks₂₁) := by
    rw [h22, h21, Matrix.mul_sub]
  set z := p.1.1.toBlocks₁₁.det
  have hz : z ≠ 0 := siegelParabolic_toBlocks₁₁_det_ne_zero p
  have hp22_det : p.1.1.toBlocks₂₂.det = (star z)⁻¹ := siegelParabolic_toBlocks₂₂_det p
  have hnorm_pg : siegelSectionNormSq n (p.1 * g) = (‖z‖ ^ 2)⁻¹ * siegelSectionNormSq n g := by
    rw [← norm_det_toBlocks₂₂_add_toBlocks₂₁_sq, hadd, Matrix.det_mul, hp22_det, norm_mul,
      norm_inv, Complex.star_def, Complex.norm_conj, mul_pow, inv_pow,
      norm_det_toBlocks₂₂_add_toBlocks₂₁_sq]
  have hnormsq_pos : 0 < siegelSectionNormSq n g := siegelSectionNormSq_pos n g
  have hz2_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hrad : (siegelSectionNormSq n (p.1 * g) : ℂ) ^ (-(s + (n : ℂ) / 2)) =
      ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (s + (n : ℂ) / 2) *
        (siegelSectionNormSq n g : ℂ) ^ (-(s + (n : ℂ) / 2)) := by
    rw [hnorm_pg, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr hz2_pos.le) hnormsq_pos.le,
      cpow_neg_ofReal_inv hz2_pos]
  have hphase_p :
      ((p.1 * g).1.toBlocks₂₂ + (p.1 * g).1.toBlocks₂₁).det /
        (‖((p.1 * g).1.toBlocks₂₂ + (p.1 * g).1.toBlocks₂₁).det‖ : ℂ) =
      (z / (‖z‖ : ℂ)) *
        ((g.1.toBlocks₂₂ + g.1.toBlocks₂₁).det /
          (‖(g.1.toBlocks₂₂ + g.1.toBlocks₂₁).det‖ : ℂ)) := by
    rw [hadd, Matrix.det_mul, hp22_det, norm_mul, Complex.ofReal_mul, mul_div_mul_comm,
      norm_inv_star_unit_div hz]
  have hphase_m :
      ((p.1 * g).1.toBlocks₂₂ - (p.1 * g).1.toBlocks₂₁).det /
        (‖((p.1 * g).1.toBlocks₂₂ - (p.1 * g).1.toBlocks₂₁).det‖ : ℂ) =
      (z / (‖z‖ : ℂ)) *
        ((g.1.toBlocks₂₂ - g.1.toBlocks₂₁).det /
          (‖(g.1.toBlocks₂₂ - g.1.toBlocks₂₁).det‖ : ℂ)) := by
    rw [hsub, Matrix.det_mul, hp22_det, norm_mul, Complex.ofReal_mul, mul_div_mul_comm,
      norm_inv_star_unit_div hz]
  have hz_norm : z / (‖z‖ : ℂ) ≠ 0 :=
    div_ne_zero hz (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
  rw [siegelScalarKTypeSection_def, siegelScalarKTypeSection_def, siegelInducedChar_def,
    Complex.archimedeanChar_of_ne_zero _ _ hz]
  dsimp only
  rw [hrad, hphase_p, hphase_m, mul_zpow, mul_zpow, zpow_add₀ hz_norm]
  ring

/-- Right $K_n$-equivariance of `siegelScalarKTypeSection`: for every compact element
$k \in K_n = \mathrm{U}_{\mathrm{hyp}}(n, n) \cap \mathrm{U}(2n)$ with Cayley image $(u_1, u_2) \in
\mathrm{U}(n) \times \mathrm{U}(n)$,
$$f_{s, a, b}(g k) = (\det u_1)^a (\det u_2)^b f_{s, a, b}(g).$$ -/
theorem siegelScalarKTypeSection_right_compact (n : ℕ) (a b : ℤ) (s : ℂ)
    (g : PaperLib.Matrix.hyperbolicUnitaryGroup n ℂ)
    (k : PaperLib.Matrix.hyperbolicCompactSubgroup n ℂ) :
    siegelScalarKTypeSection n a b s (g * k.1) =
      ((PaperLib.Matrix.hyperbolicCompactMulEquivUnitaryProd n k).1 :
        Matrix (Fin n) (Fin n) ℂ).det ^ a *
        ((PaperLib.Matrix.hyperbolicCompactMulEquivUnitaryProd n k).2 :
          Matrix (Fin n) (Fin n) ℂ).det ^ b *
        siegelScalarKTypeSection n a b s g := by
  let gM : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := g.1
  let kM : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := k.1.1
  have hk : kM = Matrix.fromBlocks kM.toBlocks₁₁ kM.toBlocks₁₂ kM.toBlocks₁₂ kM.toBlocks₁₁ :=
    PaperLib.Matrix.coe_eq_fromBlocks_toBlocks_of_mem_hyperbolicCompactSubgroup k.2
  have hg : gM = Matrix.fromBlocks gM.toBlocks₁₁ gM.toBlocks₁₂ gM.toBlocks₂₁ gM.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks gM).symm
  have hmul : (g * k.1).1 = Matrix.fromBlocks
      (gM.toBlocks₁₁ * kM.toBlocks₁₁ + gM.toBlocks₁₂ * kM.toBlocks₁₂)
      (gM.toBlocks₁₁ * kM.toBlocks₁₂ + gM.toBlocks₁₂ * kM.toBlocks₁₁)
      (gM.toBlocks₂₁ * kM.toBlocks₁₁ + gM.toBlocks₂₂ * kM.toBlocks₁₂)
      (gM.toBlocks₂₁ * kM.toBlocks₁₂ + gM.toBlocks₂₂ * kM.toBlocks₁₁) := by
    change gM * kM = _
    conv_lhs => rw [hg, hk, Matrix.fromBlocks_multiply]
  have h21 : (g * k.1).1.toBlocks₂₁ =
      gM.toBlocks₂₁ * kM.toBlocks₁₁ + gM.toBlocks₂₂ * kM.toBlocks₁₂ := by
    rw [hmul, Matrix.toBlocks_fromBlocks₂₁]
  have h22 : (g * k.1).1.toBlocks₂₂ =
      gM.toBlocks₂₁ * kM.toBlocks₁₂ + gM.toBlocks₂₂ * kM.toBlocks₁₁ := by
    rw [hmul, Matrix.toBlocks_fromBlocks₂₂]
  have hadd : (g * k.1).1.toBlocks₂₂ + (g * k.1).1.toBlocks₂₁ =
      (g.1.toBlocks₂₂ + g.1.toBlocks₂₁) *
        ((PaperLib.Matrix.hyperbolicCompactMulEquivUnitaryProd n k).1 :
          Matrix (Fin n) (Fin n) ℂ) := by
    rw [h22, h21, PaperLib.Matrix.coe_fst_hyperbolicCompactMulEquivUnitaryProd,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    abel
  have hsub : (g * k.1).1.toBlocks₂₂ - (g * k.1).1.toBlocks₂₁ =
      (g.1.toBlocks₂₂ - g.1.toBlocks₂₁) *
        ((PaperLib.Matrix.hyperbolicCompactMulEquivUnitaryProd n k).2 :
          Matrix (Fin n) (Fin n) ℂ) := by
    rw [h22, h21, PaperLib.Matrix.coe_snd_hyperbolicCompactMulEquivUnitaryProd,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    abel
  have hu1_norm :
      ‖((PaperLib.Matrix.hyperbolicCompactMulEquivUnitaryProd n k).1 :
        Matrix (Fin n) (Fin n) ℂ).det‖ = 1 := by
    have hmem := Matrix.det_of_mem_unitary
      (PaperLib.Matrix.hyperbolicCompactMulEquivUnitaryProd n k).1.2
    have hsq : ‖((PaperLib.Matrix.hyperbolicCompactMulEquivUnitaryProd n k).1 :
          Matrix (Fin n) (Fin n) ℂ).det‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hmem.2
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
        Complex.one_re] at hre
      exact hre
    nlinarith [norm_nonneg ((PaperLib.Matrix.hyperbolicCompactMulEquivUnitaryProd n k).1 :
      Matrix (Fin n) (Fin n) ℂ).det]
  have hu2_norm :
      ‖((PaperLib.Matrix.hyperbolicCompactMulEquivUnitaryProd n k).2 :
        Matrix (Fin n) (Fin n) ℂ).det‖ = 1 := by
    have hmem := Matrix.det_of_mem_unitary
      (PaperLib.Matrix.hyperbolicCompactMulEquivUnitaryProd n k).2.2
    have hsq : ‖((PaperLib.Matrix.hyperbolicCompactMulEquivUnitaryProd n k).2 :
          Matrix (Fin n) (Fin n) ℂ).det‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hmem.2
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
        Complex.one_re] at hre
      exact hre
    nlinarith [norm_nonneg ((PaperLib.Matrix.hyperbolicCompactMulEquivUnitaryProd n k).2 :
      Matrix (Fin n) (Fin n) ℂ).det]
  have hnorm_gk : siegelSectionNormSq n (g * k.1) = siegelSectionNormSq n g := by
    rw [← norm_det_toBlocks₂₂_add_toBlocks₂₁_sq, hadd, Matrix.det_mul, norm_mul, hu1_norm,
      mul_one, norm_det_toBlocks₂₂_add_toBlocks₂₁_sq]
  rw [siegelScalarKTypeSection_def, siegelScalarKTypeSection_def]
  dsimp only
  rw [hnorm_gk, hadd, hsub, Matrix.det_mul, Matrix.det_mul, norm_mul, norm_mul,
    hu1_norm, hu2_norm, mul_one, mul_one, mul_div_right_comm, mul_div_right_comm,
    mul_zpow, mul_zpow]
  ring

end SiegelKTypeSection

/-! ### 3. Doubling Pairing, Hua Evaluation, and Pochhammer Cancellation -/

section DoublingZetaPairing

/-- Matrix coefficient of the scalar holomorphic discrete series of $\mathrm{U}(p, q)$ of scalar
parameter $(m, l)$: $\Phi_{m, l}(g) = (\det g)^m (\det g_{22})^{-l}$. -/
noncomputable def holomorphicDiscreteMatrixCoeff (p q : ℕ) (m l : ℤ)
    (g : UnitaryHoweDuality.indefiniteUnitaryGroup p q) : ℂ :=
  g.1.det ^ m * g.1.toBlocks₂₂.det ^ (-l)

theorem holomorphicDiscreteMatrixCoeff_def (p q : ℕ) (m l : ℤ)
    (g : UnitaryHoweDuality.indefiniteUnitaryGroup p q) :
    holomorphicDiscreteMatrixCoeff p q m l g =
      g.1.det ^ m * g.1.toBlocks₂₂.det ^ (-l) := by
  rfl

/-- Higher-rank archimedean doubling matrix-ball zeta integral against the self-dual measure
$2^{p q}\,dZ$ on $I_{p, q}$:
$$\mathcal{Z}_{p, q}(l, s) = \int_{I_{p, q}} \det(1 - Z Z^*)^{s + \frac{l + p + q}{2} - p - q}\,
(2^{p q}\,dZ).$$ -/
noncomputable def doublingBallZetaIntegral (p q : ℕ) (l s : ℂ) : ℂ :=
  ∫ Z in contractiveMatrixBall p q,
    (rectGenericNorm p q Z Z) ^ (s + (l + (p : ℂ) + (q : ℂ)) / 2 - (p : ℂ) - (q : ℂ))
      ∂(((2 : ℝ≥0∞) ^ (p * q)) • volume)

theorem doublingBallZetaIntegral_def (p q : ℕ) (l s : ℂ) :
    doublingBallZetaIntegral p q l s =
      ∫ Z in contractiveMatrixBall p q,
        (rectGenericNorm p q Z Z) ^ (s + (l + (p : ℂ) + (q : ℂ)) / 2 - (p : ℂ) - (q : ℂ))
          ∂(((2 : ℝ≥0∞) ^ (p * q)) • volume) := by
  rfl

private lemma indefiniteUnitary_block_eqns {p q : ℕ}
    (g : UnitaryHoweDuality.indefiniteUnitaryGroup p q) :
    let A := g.1.toBlocks₁₁
    let B := g.1.toBlocks₁₂
    let C := g.1.toBlocks₂₁
    let D := g.1.toBlocks₂₂
    A * Aᴴ - B * Bᴴ = 1 ∧
    D * Dᴴ - C * Cᴴ = 1 ∧
    Dᴴ * D - Bᴴ * B = 1 ∧
    Dᴴ * C = Bᴴ * A := by
  intro A B C D
  have hgM : g.1 = Matrix.fromBlocks A B C D :=
    (Matrix.fromBlocks_toBlocks g.1).symm
  have hrow := mem_indefiniteUnitaryGroup_iff'.mp g.2
  have hcol := mem_indefiniteUnitaryGroup_iff.mp g.2
  rw [hgM, sigMatrix_eq_fromBlocks, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at hrow hcol
  have hAA : A * Aᴴ - B * Bᴴ = 1 := by
    have h11 := hrow.1
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg,
      Matrix.neg_mul] at h11
    rwa [← sub_eq_add_neg] at h11
  have hDD : D * Dᴴ - C * Cᴴ = 1 := by
    have h22 := hrow.2.2.2
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg,
      Matrix.neg_mul] at h22
    have hneg := congrArg Neg.neg h22
    rwa [neg_add, neg_neg, neg_neg, add_comm, ← sub_eq_add_neg] at hneg
  have hD'D : Dᴴ * D - Bᴴ * B = 1 := by
    have h22 := hcol.2.2.2
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg,
      Matrix.neg_mul] at h22
    have hneg := congrArg Neg.neg h22
    rwa [neg_add, neg_neg, neg_neg, add_comm, ← sub_eq_add_neg] at hneg
  have hDC : Dᴴ * C = Bᴴ * A := by
    have h21 := hcol.2.2.1
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg,
      Matrix.neg_mul] at h21
    exact (add_neg_eq_zero.mp h21).symm
  exact ⟨hAA, hDD, hD'D, hDC⟩

private lemma posDef_one_add_mul_conjTranspose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    (1 + M * Mᴴ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one.add (Matrix.isHermitian_mul_conjTranspose_self M), fun v hv ↦ ?_⟩
  have h1 : star v ⬝ᵥ v = ((‖WithLp.toLp 2 v‖ ^ 2 : ℝ) : ℂ) := by
    rw [dotProduct_comm]
    change (WithLp.toLp 2 v).ofLp ⬝ᵥ star (WithLp.toLp 2 v).ofLp = _
    rw [← EuclideanSpace.inner_eq_star_dotProduct]
    change inner ℂ (WithLp.toLp 2 v) (WithLp.toLp 2 v) = _
    rw [inner_self_eq_norm_sq_to_K]
    simp [sq]
  have h2 : star v ⬝ᵥ ((M * Mᴴ) *ᵥ v) =
      ((‖WithLp.toLp 2 (Mᴴ *ᵥ v)‖ ^ 2 : ℝ) : ℂ) := by
    have hmul : star v ⬝ᵥ ((M * Mᴴ) *ᵥ v) = star (Mᴴ *ᵥ v) ⬝ᵥ (Mᴴ *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        show star v ᵥ* M = star (Mᴴ *ᵥ v) by
          rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]]
    rw [hmul, dotProduct_comm]
    change (WithLp.toLp 2 (Mᴴ *ᵥ v)).ofLp ⬝ᵥ star (WithLp.toLp 2 (Mᴴ *ᵥ v)).ofLp = _
    rw [← EuclideanSpace.inner_eq_star_dotProduct]
    change inner ℂ (WithLp.toLp 2 (Mᴴ *ᵥ v)) (WithLp.toLp 2 (Mᴴ *ᵥ v)) = _
    rw [inner_self_eq_norm_sq_to_K]
    simp [sq]
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, h1, h2, ← Complex.ofReal_add,
    Complex.zero_lt_real]
  have hv' : WithLp.toLp 2 v ≠ 0 := fun h ↦ hv (congrArg WithLp.ofLp h)
  exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr hv') 2) (sq_nonneg _)

private lemma indefiniteUnitary_toBlocks₁₁_det_ne_zero {p q : ℕ}
    (g : UnitaryHoweDuality.indefiniteUnitaryGroup p q) :
    g.1.toBlocks₁₁.det ≠ 0 := by
  have hAA := (indefiniteUnitary_block_eqns g).1
  have hpos : (g.1.toBlocks₁₁ * g.1.toBlocks₁₁ᴴ).PosDef := by
    rw [show g.1.toBlocks₁₁ * g.1.toBlocks₁₁ᴴ =
      1 + g.1.toBlocks₁₂ * g.1.toBlocks₁₂ᴴ by exact eq_add_of_sub_eq hAA]
    exact posDef_one_add_mul_conjTranspose _
  have hdet := (posDef_det_im_eq_zero_and_re_pos hpos).2
  intro h0
  rw [Matrix.det_mul, h0, zero_mul, Complex.zero_re] at hdet
  exact lt_irrefl 0 hdet

private lemma indefiniteUnitary_toBlocks₂₂_det_ne_zero {p q : ℕ}
    (g : UnitaryHoweDuality.indefiniteUnitaryGroup p q) :
    g.1.toBlocks₂₂.det ≠ 0 := by
  have hDD := (indefiniteUnitary_block_eqns g).2.1
  have hpos : (g.1.toBlocks₂₂ * g.1.toBlocks₂₂ᴴ).PosDef := by
    rw [show g.1.toBlocks₂₂ * g.1.toBlocks₂₂ᴴ =
      1 + g.1.toBlocks₂₁ * g.1.toBlocks₂₁ᴴ by exact eq_add_of_sub_eq hDD]
    exact posDef_one_add_mul_conjTranspose _
  have hdet := (posDef_det_im_eq_zero_and_re_pos hpos).2
  intro h0
  rw [Matrix.det_mul, h0, zero_mul, Complex.zero_re] at hdet
  exact lt_irrefl 0 hdet

private lemma indefiniteUnitary_det_eq {p q : ℕ}
    (g : UnitaryHoweDuality.indefiniteUnitaryGroup p q) :
    g.1.det = g.1.toBlocks₁₁.det / star g.1.toBlocks₂₂.det := by
  set A := g.1.toBlocks₁₁
  set B := g.1.toBlocks₁₂
  set C := g.1.toBlocks₂₁
  set D := g.1.toBlocks₂₂
  have hAdet : A.det ≠ 0 := indefiniteUnitary_toBlocks₁₁_det_ne_zero g
  have hDdet : D.det ≠ 0 := indefiniteUnitary_toBlocks₂₂_det_ne_zero g
  let : Invertible A := Matrix.invertibleOfIsUnitDet A hAdet.isUnit
  have hgM : g.1 = Matrix.fromBlocks A B C D :=
    (Matrix.fromBlocks_toBlocks g.1).symm
  have hschur : Dᴴ * (D - C * ⅟A * B) = 1 := by
    have ⟨_, _, hD'D, hDC⟩ := indefiniteUnitary_block_eqns g
    rw [Matrix.mul_sub, Matrix.mul_assoc, ← Matrix.mul_assoc Dᴴ C, hDC, Matrix.mul_assoc,
      ← Matrix.mul_assoc A (⅟A) B, mul_invOf_self, Matrix.one_mul, hD'D]
  have hschur_det : (D - C * ⅟A * B).det = (star D.det)⁻¹ := by
    have h := congrArg Matrix.det hschur
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h
    exact eq_inv_of_mul_eq_one_right h
  rw [hgM, Matrix.det_fromBlocks₁₁, hschur_det, div_eq_mul_inv]

private lemma indefiniteUnitary_norm_det_eq_one {p q : ℕ}
    (g : UnitaryHoweDuality.indefiniteUnitaryGroup p q) :
    ‖g.1.det‖ = 1 := by
  have h := congrArg Matrix.det (mem_indefiniteUnitaryGroup_iff.mp g.2)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, det_sigMatrix] at h
  have hsig : ((-1 : ℂ) ^ q) ≠ 0 := pow_ne_zero q (by norm_num)
  have hnorm2 : ‖g.1.det‖ ^ 2 = 1 := by
    have h1 : g.1.det * starRingEnd ℂ g.1.det = 1 := by
      have h' : (star g.1.det * g.1.det) * (-1 : ℂ) ^ q =
          1 * (-1 : ℂ) ^ q := by linear_combination h
      have := mul_right_cancel₀ hsig h'
      simpa [mul_comm, Complex.star_def] using this
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
    exact Complex.ofReal_injective (by simpa using h1)
  nlinarith [norm_nonneg g.1.det]

private lemma indefiniteUnitary_norm_toBlocks₁₁_eq {p q : ℕ}
    (g : UnitaryHoweDuality.indefiniteUnitaryGroup p q) :
    ‖g.1.toBlocks₁₁.det‖ = ‖g.1.toBlocks₂₂.det‖ := by
  have h := indefiniteUnitary_det_eq g
  have hg := indefiniteUnitary_norm_det_eq_one g
  rw [h, norm_div, Complex.star_def, Complex.norm_conj] at hg
  have hD : ‖g.1.toBlocks₂₂.det‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (indefiniteUnitary_toBlocks₂₂_det_ne_zero g)
  exact eq_of_div_eq_one hg

private lemma contractive_of_indefiniteUnitary {p q : ℕ}
    (g : UnitaryHoweDuality.indefiniteUnitaryGroup p q) :
    let Z : EuclideanSpace ℂ (Fin p × Fin q) :=
      (toRectMatrix p q).symm (g.1.toBlocks₁₁⁻¹ * g.1.toBlocks₁₂)
    Z ∈ contractiveMatrixBall p q ∧
      rectGenericNorm p q Z Z = ((‖g.1.toBlocks₁₁.det‖ ^ 2 : ℝ)⁻¹ : ℂ) := by
  set A := g.1.toBlocks₁₁
  set B := g.1.toBlocks₁₂
  have hAdet : A.det ≠ 0 := indefiniteUnitary_toBlocks₁₁_det_ne_zero g
  have hA_unit : IsUnit A.det := hAdet.isUnit
  have hA_mul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA_unit
  have hA_inv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA_unit
  have hAh_inv : Aᴴ * (A⁻¹)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hA_inv, Matrix.conjTranspose_one]
  have hAA := (indefiniteUnitary_block_eqns g).1
  set Zmat := A⁻¹ * B
  have h1Z : 1 - Zmat * Zmatᴴ = A⁻¹ * (A⁻¹)ᴴ := by
    dsimp only [Zmat]
    rw [Matrix.conjTranspose_mul]
    calc 1 - (A⁻¹ * B) * (Bᴴ * (A⁻¹)ᴴ)
        = (A⁻¹ * A) * (Aᴴ * (A⁻¹)ᴴ) - A⁻¹ * (B * Bᴴ) * (A⁻¹)ᴴ := by
          rw [hA_inv, hAh_inv, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
      _ = A⁻¹ * (A * Aᴴ - B * Bᴴ) * (A⁻¹)ᴴ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = A⁻¹ * (A⁻¹)ᴴ := by rw [hAA, Matrix.mul_one]
  have hpos : (1 - Zmat * Zmatᴴ).PosDef := by
    rw [h1Z, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_mul_conjTranspose_self _, fun v hv ↦ ?_⟩
    have hne : (A⁻¹)ᴴ *ᵥ v ≠ 0 := fun h ↦ by
      have h1 := congrArg Aᴴ.mulVec h
      rw [Matrix.mulVec_mulVec, hAh_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact hv h1
    have hmul : star v ⬝ᵥ ((A⁻¹ * (A⁻¹)ᴴ) *ᵥ v) =
        star ((A⁻¹)ᴴ *ᵥ v) ⬝ᵥ ((A⁻¹)ᴴ *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        show star v ᵥ* A⁻¹ = star ((A⁻¹)ᴴ *ᵥ v) by
          rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]]
    rw [hmul, dotProduct_comm]
    have hin : (WithLp.toLp 2 ((A⁻¹)ᴴ *ᵥ v)).ofLp ⬝ᵥ
        star (WithLp.toLp 2 ((A⁻¹)ᴴ *ᵥ v)).ofLp =
        inner ℂ (WithLp.toLp 2 ((A⁻¹)ᴴ *ᵥ v)) (WithLp.toLp 2 ((A⁻¹)ᴴ *ᵥ v)) :=
      (EuclideanSpace.inner_eq_star_dotProduct _ _).symm
    change 0 < (WithLp.toLp 2 ((A⁻¹)ᴴ *ᵥ v)).ofLp ⬝ᵥ
        star (WithLp.toLp 2 ((A⁻¹)ᴴ *ᵥ v)).ofLp
    rw [hin, inner_self_eq_norm_sq_to_K]
    simp only [sq, Complex.coe_algebraMap, ← Complex.ofReal_mul, Complex.zero_lt_real]
    have hn : WithLp.toLp 2 ((A⁻¹)ᴴ *ᵥ v) ≠ 0 := fun h ↦ hne (congrArg WithLp.ofLp h)
    exact mul_pos (norm_pos_iff.mpr hn) (norm_pos_iff.mpr hn)
  have hdet : (1 - Zmat * Zmatᴴ).det = ((‖A.det‖ ^ 2 : ℝ)⁻¹ : ℂ) := by
    rw [h1Z, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv', Complex.star_def, map_inv₀, ← mul_inv,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  refine ⟨?_, ?_⟩
  · rw [mem_contractiveMatrixBall_iff, toRectMatrix_toRectMatrix_symm]
    exact hpos
  · rw [rectGenericNorm_def, toRectMatrix_toRectMatrix_symm]
    exact hdet

private lemma doublingEmbedding_right_one_det {p q : ℕ}
    (g₁ : UnitaryHoweDuality.indefiniteUnitaryGroup p q) :
    let h := UnitaryHoweDuality.indefiniteUnitaryEquivHyperbolicUnitary (p + q)
      (doublingEmbedding p q (g₁, 1))
    (h.1.toBlocks₂₂ + h.1.toBlocks₂₁).det = g₁.1.toBlocks₁₁.det ∧
    (h.1.toBlocks₂₂ - h.1.toBlocks₂₁).det = g₁.1.toBlocks₂₂.det := by
  intro h
  set M : Matrix (Fin (p + q) ⊕ Fin (p + q)) (Fin (p + q) ⊕ Fin (p + q)) ℂ :=
    (doublingEmbedding p q (g₁, 1)).1
  have hblocks : h.1 = cayleySigMatrix (p + q) * M * cayleySigMatrix (p + q) :=
    indefiniteUnitaryEquivHyperbolicUnitary_def (p + q) (doublingEmbedding p q (g₁, 1))
  have hM : M = Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks M).symm
  have hhalf : ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_ofNat]
    field_simp
    rw [sq, hs]
  have hcay : h.1 = Matrix.fromBlocks
      ((2 : ℂ)⁻¹ • (M.toBlocks₁₁ + M.toBlocks₂₁ + (M.toBlocks₁₂ + M.toBlocks₂₂)))
      ((2 : ℂ)⁻¹ • (M.toBlocks₁₁ + M.toBlocks₂₁ - (M.toBlocks₁₂ + M.toBlocks₂₂)))
      ((2 : ℂ)⁻¹ • (M.toBlocks₁₁ - M.toBlocks₂₁ + (M.toBlocks₁₂ - M.toBlocks₂₂)))
      ((2 : ℂ)⁻¹ • (M.toBlocks₁₁ - M.toBlocks₂₁ - (M.toBlocks₁₂ - M.toBlocks₂₂))) := by
    rw [hblocks, cayleySigMatrix_def]
    conv_lhs => rw [hM]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hhalf, Matrix.fromBlocks_multiply]
    ext (_ | _) (_ | _) <;> simp <;> ring
  have h21 : h.1.toBlocks₂₁ =
      (2 : ℂ)⁻¹ • (M.toBlocks₁₁ - M.toBlocks₂₁ + (M.toBlocks₁₂ - M.toBlocks₂₂)) := by
    rw [hcay, Matrix.toBlocks_fromBlocks₂₁]
  have h22 : h.1.toBlocks₂₂ =
      (2 : ℂ)⁻¹ • (M.toBlocks₁₁ - M.toBlocks₂₁ - (M.toBlocks₁₂ - M.toBlocks₂₂)) := by
    rw [hcay, Matrix.toBlocks_fromBlocks₂₂]
  have hsum_eq : h.1.toBlocks₂₂ + h.1.toBlocks₂₁ = M.toBlocks₁₁ - M.toBlocks₂₁ := by
    rw [h22, h21, ← smul_add, sub_add_add_cancel, ← two_smul ℂ, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  have hdiff_eq : h.1.toBlocks₂₂ - h.1.toBlocks₂₁ = M.toBlocks₂₂ - M.toBlocks₁₂ := by
    rw [h22, h21, ← smul_sub]
    have halg : (M.toBlocks₁₁ - M.toBlocks₂₁ - (M.toBlocks₁₂ - M.toBlocks₂₂)) -
        (M.toBlocks₁₁ - M.toBlocks₂₁ + (M.toBlocks₁₂ - M.toBlocks₂₂)) =
        (2 : ℂ) • (M.toBlocks₂₂ - M.toBlocks₁₂) := by
      rw [two_smul]; abel
    rw [halg, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hMsum : M.toBlocks₁₁ - M.toBlocks₂₁ =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks g₁.1.toBlocks₁₁ 0 (-g₁.1.toBlocks₂₁) 1) := by
    ext x y
    obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective x
    obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective y
    dsimp only [M]
    rw [Matrix.sub_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.of_apply,
      doublingEmbedding_apply]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases u with i₁ | j₁ <;> rcases v with i₂ | j₂
    · rw [show (doublingIndexEquiv p q).symm (.inl (finSumFinEquiv (.inl i₁))) =
            .inl (.inl i₁) from
          (Equiv.symm_apply_eq _).mpr (doublingIndexEquiv_inl_inl p q i₁).symm,
        show (doublingIndexEquiv p q).symm (.inl (finSumFinEquiv (.inl i₂))) =
            .inl (.inl i₂) from
          (Equiv.symm_apply_eq _).mpr (doublingIndexEquiv_inl_inl p q i₂).symm,
        show (doublingIndexEquiv p q).symm (.inr (finSumFinEquiv (.inl i₁))) =
            .inr (.inl i₁) from
          (Equiv.symm_apply_eq _).mpr (doublingIndexEquiv_inr_inl p q i₁).symm]
      simp [Matrix.fromBlocks_apply₁₁, Matrix.toBlocks₁₁]
    · rw [show (doublingIndexEquiv p q).symm (.inl (finSumFinEquiv (.inl i₁))) =
            .inl (.inl i₁) from
          (Equiv.symm_apply_eq _).mpr (doublingIndexEquiv_inl_inl p q i₁).symm,
        show (doublingIndexEquiv p q).symm (.inl (finSumFinEquiv (.inr j₂))) =
            .inr (.inr j₂) from
          (Equiv.symm_apply_eq _).mpr (doublingIndexEquiv_inr_inr p q j₂).symm,
        show (doublingIndexEquiv p q).symm (.inr (finSumFinEquiv (.inl i₁))) =
            .inr (.inl i₁) from
          (Equiv.symm_apply_eq _).mpr (doublingIndexEquiv_inr_inl p q i₁).symm]
      simp [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂]
    · rw [show (doublingIndexEquiv p q).symm (.inl (finSumFinEquiv (.inr j₁))) =
            .inr (.inr j₁) from
          (Equiv.symm_apply_eq _).mpr (doublingIndexEquiv_inr_inr p q j₁).symm,
        show (doublingIndexEquiv p q).symm (.inl (finSumFinEquiv (.inl i₂))) =
            .inl (.inl i₂) from
          (Equiv.symm_apply_eq _).mpr (doublingIndexEquiv_inl_inl p q i₂).symm,
        show (doublingIndexEquiv p q).symm (.inr (finSumFinEquiv (.inr j₁))) =
            .inl (.inr j₁) from
          (Equiv.symm_apply_eq _).mpr (doublingIndexEquiv_inl_inr p q j₁).symm]
      simp [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₁, Matrix.toBlocks₂₁]
    · rw [show (doublingIndexEquiv p q).symm (.inl (finSumFinEquiv (.inr j₁))) =
            .inr (.inr j₁) from
          (Equiv.symm_apply_eq _).mpr (doublingIndexEquiv_inr_inr p q j₁).symm,
        show (doublingIndexEquiv p q).symm (.inl (finSumFinEquiv (.inr j₂))) =
            .inr (.inr j₂) from
          (Equiv.symm_apply_eq _).mpr (doublingIndexEquiv_inr_inr p q j₂).symm,
        show (doublingIndexEquiv p q).symm (.inr (finSumFinEquiv (.inr j₁))) =
            .inl (.inr j₁) from
          (Equiv.symm_apply_eq _).mpr (doublingIndexEquiv_inl_inr p q j₁).symm]
      simp [Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂, Matrix.one_apply]
  have hMdiff : M.toBlocks₂₂ - M.toBlocks₁₂ =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks 1 (-g₁.1.toBlocks₁₂) 0 g₁.1.toBlocks₂₂) := by
    ext x y
    obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective x
    obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective y
    dsimp only [M]
    rw [Matrix.sub_apply, Matrix.toBlocks₂₂, Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.of_apply,
      doublingEmbedding_apply]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases u with i₁ | j₁ <;> rcases v with i₂ | j₂
    · rw [show (doublingIndexEquiv p q).symm (.inr (finSumFinEquiv (.inl i₁))) =
            .inr (.inl i₁) from
          (Equiv.symm_apply_eq _).mpr (doublingIndexEquiv_inr_inl p q i₁).symm,
        show (doublingIndexEquiv p q).symm (.inr (finSumFinEquiv (.inl i₂))) =
            .inr (.inl i₂) from
          (Equiv.symm_apply_eq _).mpr (doublingIndexEquiv_inr_inl p q i₂).symm,
        show (doublingIndexEquiv p q).symm (.inl (finSumFinEquiv (.inl i₁))) =
            .inl (.inl i₁) from
          (Equiv.symm_apply_eq _).mpr (doublingIndexEquiv_inl_inl p q i₁).symm]
      simp [Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂, Matrix.one_apply]
    · rw [show (doublingIndexEquiv p q).symm (.inr (finSumFinEquiv (.inl i₁))) =
            .inr (.inl i₁) from
          (Equiv.symm_apply_eq _).mpr (doublingIndexEquiv_inr_inl p q i₁).symm,
        show (doublingIndexEquiv p q).symm (.inr (finSumFinEquiv (.inr j₂))) =
            .inl (.inr j₂) from
          (Equiv.symm_apply_eq _).mpr (doublingIndexEquiv_inl_inr p q j₂).symm,
        show (doublingIndexEquiv p q).symm (.inl (finSumFinEquiv (.inl i₁))) =
            .inl (.inl i₁) from
          (Equiv.symm_apply_eq _).mpr (doublingIndexEquiv_inl_inl p q i₁).symm]
      simp [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₁, Matrix.toBlocks₁₂]
    · rw [show (doublingIndexEquiv p q).symm (.inr (finSumFinEquiv (.inr j₁))) =
            .inl (.inr j₁) from
          (Equiv.symm_apply_eq _).mpr (doublingIndexEquiv_inl_inr p q j₁).symm,
        show (doublingIndexEquiv p q).symm (.inr (finSumFinEquiv (.inl i₂))) =
            .inr (.inl i₂) from
          (Equiv.symm_apply_eq _).mpr (doublingIndexEquiv_inr_inl p q i₂).symm,
        show (doublingIndexEquiv p q).symm (.inl (finSumFinEquiv (.inr j₁))) =
            .inr (.inr j₁) from
          (Equiv.symm_apply_eq _).mpr (doublingIndexEquiv_inr_inr p q j₁).symm]
      simp [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂]
    · rw [show (doublingIndexEquiv p q).symm (.inr (finSumFinEquiv (.inr j₁))) =
            .inl (.inr j₁) from
          (Equiv.symm_apply_eq _).mpr (doublingIndexEquiv_inl_inr p q j₁).symm,
        show (doublingIndexEquiv p q).symm (.inr (finSumFinEquiv (.inr j₂))) =
            .inl (.inr j₂) from
          (Equiv.symm_apply_eq _).mpr (doublingIndexEquiv_inl_inr p q j₂).symm,
        show (doublingIndexEquiv p q).symm (.inl (finSumFinEquiv (.inr j₁))) =
            .inr (.inr j₁) from
          (Equiv.symm_apply_eq _).mpr (doublingIndexEquiv_inr_inr p q j₁).symm]
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.toBlocks₂₂]
  refine ⟨?_, ?_⟩
  · rw [hsum_eq, hMsum, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
      mul_one]
  · rw [hdiff_eq, hMdiff, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
      one_mul]

/-- **Exact Archimedean Doubling Matrix-Ball Pairing Identity**: for every $g_1 \in
\mathrm{U}(p, q)$ with Cayley doubling image $h = C_{p+q}\,\iota_{p,q}(g_1, 1)\,C_{p+q}$ and
associated Siegel coordinate $Z = g_{1,11}^{-1} g_{1,12}$, we have $Z \in I_{p, q}$ and
$$\Phi_{m, l}(g_1)\, f_{s, -m, l - m}(h) = \det(1 - Z Z^*)^{s + \frac{l + p + q}{2}}.$$ -/
theorem doubling_pairing_eq_rectGenericNorm_cpow (p q : ℕ) (m l : ℤ) (s : ℂ)
    (g₁ : UnitaryHoweDuality.indefiniteUnitaryGroup p q) :
    let h := UnitaryHoweDuality.indefiniteUnitaryEquivHyperbolicUnitary (p + q)
      (doublingEmbedding p q (g₁, 1))
    let Z : EuclideanSpace ℂ (Fin p × Fin q) :=
      (toRectMatrix p q).symm (g₁.1.toBlocks₁₁⁻¹ * g₁.1.toBlocks₁₂)
    Z ∈ contractiveMatrixBall p q ∧
      holomorphicDiscreteMatrixCoeff p q m l g₁ *
          siegelScalarKTypeSection (p + q) (-m) (l - m) s h =
        (rectGenericNorm p q Z Z) ^ (s + ((l : ℂ) + (p : ℂ) + (q : ℂ)) / 2) := by
  intro h Z
  obtain ⟨hZmem, hZdet⟩ := contractive_of_indefiniteUnitary g₁
  refine ⟨hZmem, ?_⟩
  obtain ⟨hdPlus, hdMinus⟩ := doublingEmbedding_right_one_det g₁
  set A := g₁.1.toBlocks₁₁
  set D := g₁.1.toBlocks₂₂
  have hAdet : A.det ≠ 0 := indefiniteUnitary_toBlocks₁₁_det_ne_zero g₁
  have hDdet : D.det ≠ 0 := indefiniteUnitary_toBlocks₂₂_det_ne_zero g₁
  have hnorm_eq : ‖A.det‖ = ‖D.det‖ := indefiniteUnitary_norm_toBlocks₁₁_eq g₁
  have hr_pos : 0 < ‖A.det‖ := norm_pos_iff.mpr hAdet
  have hr_ne : (‖A.det‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hr2_pos : 0 < ‖A.det‖ ^ 2 := sq_pos_of_pos hr_pos
  have hnormsq : siegelSectionNormSq (p + q) h = ‖A.det‖ ^ 2 := by
    rw [← norm_det_toBlocks₂₂_add_toBlocks₂₁_sq, hdPlus]
  have hr_half : (‖A.det‖ : ℂ) ^ (-l) =
      ((‖A.det‖ ^ 2 : ℝ) : ℂ) ^ (-(l : ℂ) / 2) := by
    rw [show -(l : ℂ) / 2 = (((-(l : ℝ) / 2 : ℝ) : ℂ)) by push_cast; ring,
      ← Complex.ofReal_cpow (sq_nonneg ‖A.det‖), ← Real.rpow_natCast ‖A.det‖ 2,
      ← Real.rpow_mul hr_pos.le, Nat.cast_ofNat,
      show (2 : ℝ) * (-(l : ℝ) / 2) = ((-l : ℤ) : ℝ) by push_cast; ring,
      Real.rpow_intCast, Complex.ofReal_zpow]
  have hrad : ((‖A.det‖ ^ 2 : ℝ) : ℂ) ^ (-(s + ((p + q : ℕ) : ℂ) / 2)) *
      (‖A.det‖ : ℂ) ^ (-l) =
      (rectGenericNorm p q Z Z) ^ (s + ((l : ℂ) + (p : ℂ) + (q : ℂ)) / 2) := by
    rw [hr_half, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hr2_pos.ne'),
      hZdet, ← cpow_neg_ofReal_inv hr2_pos]
    congr 1
    · exact Complex.ofReal_inv (‖A.det‖ ^ 2)
    · rw [Nat.cast_add]
      ring
  have hDstar : D.det * star D.det = (‖A.det‖ : ℂ) ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow,
      hnorm_eq]
  have hphase_cancel : ((A.det / star D.det) ^ m * D.det ^ (-l)) *
      ((A.det / (‖A.det‖ : ℂ)) ^ (-m) * (D.det / (‖A.det‖ : ℂ)) ^ (l - m)) =
      (‖A.det‖ : ℂ) ^ (-l) := by
    rw [div_zpow, div_zpow, div_zpow, zpow_neg A.det, zpow_neg (‖A.det‖ : ℂ),
      inv_div_inv, zpow_sub₀ hDdet, zpow_sub₀ hr_ne, zpow_neg D.det]
    have hDs : star D.det ≠ 0 := star_ne_zero.mpr hDdet
    have hAm : A.det ^ m ≠ 0 := zpow_ne_zero m hAdet
    have hDm : D.det ^ m ≠ 0 := zpow_ne_zero m hDdet
    have hDl : D.det ^ l ≠ 0 := zpow_ne_zero l hDdet
    have hDsm : (star D.det) ^ m ≠ 0 := zpow_ne_zero m hDs
    have hrm : (‖A.det‖ : ℂ) ^ m ≠ 0 := zpow_ne_zero m hr_ne
    have hrl : (‖A.det‖ : ℂ) ^ l ≠ 0 := zpow_ne_zero l hr_ne
    have hprod_m : D.det ^ m * (star D.det) ^ m = (‖A.det‖ : ℂ) ^ m * (‖A.det‖ : ℂ) ^ m := by
      rw [← mul_zpow, hDstar, sq, mul_zpow]
    calc (A.det ^ m / (star D.det) ^ m * (D.det ^ l)⁻¹) *
          ((‖A.det‖ : ℂ) ^ m / A.det ^ m * (D.det ^ l / D.det ^ m /
            ((‖A.det‖ : ℂ) ^ l / (‖A.det‖ : ℂ) ^ m)))
        = (A.det ^ m / A.det ^ m) * (D.det ^ l / D.det ^ l) *
            ((‖A.det‖ : ℂ) ^ m * (‖A.det‖ : ℂ) ^ m) /
            (D.det ^ m * (star D.det) ^ m) / (‖A.det‖ : ℂ) ^ l := by
          field_simp [hAdet, hDdet, hDs, hr_ne]
      _ = 1 * 1 * ((‖A.det‖ : ℂ) ^ m * (‖A.det‖ : ℂ) ^ m) /
            ((‖A.det‖ : ℂ) ^ m * (‖A.det‖ : ℂ) ^ m) / (‖A.det‖ : ℂ) ^ l := by
          rw [div_self hAm, div_self hDl, hprod_m]
      _ = (‖A.det‖ : ℂ) ^ (-l) := by
          rw [one_mul, one_mul, div_self (mul_ne_zero hrm hrm), one_div, zpow_neg]
  rw [holomorphicDiscreteMatrixCoeff_def, siegelScalarKTypeSection_def]
  dsimp only
  rw [hnormsq, hdPlus, hdMinus, ← hnorm_eq, indefiniteUnitary_det_eq g₁]
  calc (A.det / star D.det) ^ m * D.det ^ (-l) *
        (((‖A.det‖ ^ 2 : ℝ) : ℂ) ^ (-(s + ((p + q : ℕ) : ℂ) / 2)) *
          (A.det / (‖A.det‖ : ℂ)) ^ (-m) * (D.det / (‖A.det‖ : ℂ)) ^ (l - m))
      = ((‖A.det‖ ^ 2 : ℝ) : ℂ) ^ (-(s + ((p + q : ℕ) : ℂ) / 2)) *
          (((A.det / star D.det) ^ m * D.det ^ (-l)) *
            ((A.det / (‖A.det‖ : ℂ)) ^ (-m) * (D.det / (‖A.det‖ : ℂ)) ^ (l - m))) := by ring
    _ = ((‖A.det‖ ^ 2 : ℝ) : ℂ) ^ (-(s + ((p + q : ℕ) : ℂ) / 2)) * (‖A.det‖ : ℂ) ^ (-l) := by
        rw [hphase_cancel]
    _ = (rectGenericNorm p q Z Z) ^ (s + ((l : ℂ) + (p : ℂ) + (q : ℂ)) / 2) := hrad

/-- Evaluation of the higher-rank doubling ball zeta integral as Hua's multivariate Beta-Gamma
ratio `huaGammaRatio p q (s + (l + p + q) / 2)`. -/
theorem doublingBallZetaIntegral_eq_huaGammaRatio {p q : ℕ} {l s : ℂ}
    (hs : ((p : ℝ) + (q : ℝ) - l.re) / 2 - 1 < s.re) :
    doublingBallZetaIntegral p q l s = huaGammaRatio p q (s + (l + (p : ℂ) + (q : ℂ)) / 2) := by
  have hs' : ((p + q : ℕ) : ℝ) - 1 < (s + (l + (p : ℂ) + (q : ℂ)) / 2).re := by
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re, Nat.cast_add]
    linarith
  exact integral_contractiveMatrixBall_genericNorm_selfDual (p := p) (q := q) hs'

private lemma gamma_add_natCast_eq_prod_mul (a : ℂ) (ha : 0 < a.re) (t : ℕ) :
    Complex.Gamma (a + (t : ℂ)) = (∏ m : Fin t, (a + (m : ℂ))) * Complex.Gamma a := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hne : a + (t : ℂ) ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h
      simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) t]
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hne, ih, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

private lemma gammaC_add_natCast_div_gammaR {a : ℂ} (ha : 0 < a.re) (t : ℕ) :
    Complex.Gammaℂ (a + (t : ℂ)) / Complex.Gammaℝ (2 * a) =
      2 * (2 : ℂ) ^ (-(a + (t : ℂ))) * (Real.pi : ℂ) ^ (-(t : ℂ)) *
        ∏ m : Fin t, (a + (m : ℂ)) := by
  rw [Complex.Gammaℂ_def, Complex.Gammaℝ_def, gamma_add_natCast_eq_prod_mul a ha t]
  have h2a : (2 * a) / 2 = a := by ring
  have hneg : -(2 * a) / 2 = -a := by ring
  rw [h2a, hneg]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hG : Complex.Gamma a ≠ 0 := Complex.Gamma_ne_zero_of_re_pos ha
  have h2pi_split : (2 * (Real.pi : ℂ)) ^ (-(a + (t : ℂ))) =
      (2 : ℂ) ^ (-(a + (t : ℂ))) * (Real.pi : ℂ) ^ (-(a + (t : ℂ))) := by
    rw [← Complex.ofReal_ofNat 2, Complex.mul_cpow_ofReal_nonneg (by norm_num) Real.pi_nonneg]
  have hpi_split : (Real.pi : ℂ) ^ (-(a + (t : ℂ))) =
      (Real.pi : ℂ) ^ (-a) * (Real.pi : ℂ) ^ (-(t : ℂ)) := by
    rw [show -(a + (t : ℂ)) = (-a) + (-(t : ℂ)) by ring, Complex.cpow_add _ _ hpi]
  have hpi_ne : (Real.pi : ℂ) ^ (-a) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hpi)
  rw [h2pi_split, hpi_split]
  field_simp [hG, hpi_ne]

/-- **Godement-Normalized Doubling Identity and Explicit Pochhammer Cancellation**: for integers
$l \ge p + q$ and $k$ with $2 \mid (l - k)$, and for $\mathrm{Re}(s) > -1/2$, multiplying
`doublingBallZetaIntegral` by the Siegel–Godement factor yields the ratio
`scalarHolomorphicLFactor / doublingNormalizingFactor`, and every Gamma denominator pole cancels
explicitly into an entire rising-factorial product over $j \in \{0, \dots, p + q - 1\}$. -/
theorem doublingBallZetaIntegral_mul_godement_div_normalizing {p q : ℕ} {l k : ℤ} {s : ℂ}
    (hl : ((p + q : ℕ) : ℤ) ≤ l) (hk : 2 ∣ l - k) (hs : -(1 / 2 : ℝ) < s.re) :
    doublingBallZetaIntegral p q (l : ℂ) s *
        siegelGodementFactor (p + q) (l : ℂ) s /
        doublingNormalizingFactor (p + q) k s =
      scalarHolomorphicLFactor p q (l : ℂ) s /
        doublingNormalizingFactor (p + q) k s ∧
    siegelGodementFactor (p + q) (l : ℂ) s /
        doublingNormalizingFactor (p + q) k s =
      ∏ j : Fin (p + q),
        (2 * (2 : ℂ) ^ (-(s + ((l : ℂ) + ((p + q : ℕ) : ℂ)) / 2 - (j : ℂ))) *
          (Real.pi : ℂ) ^
            (-((Int.toNat ((l - (j : ℤ) - Int.emod (k + (j : ℤ)) 2) / 2) : ℕ) : ℂ)) *
          ∏ m : Fin (Int.toNat ((l - (j : ℤ) - Int.emod (k + (j : ℤ)) 2) / 2)),
            (s + (((p + q : ℕ) : ℂ) - (j : ℂ) + (Int.emod (k + (j : ℤ)) 2 : ℂ)) / 2 +
              (m : ℂ))) := by
  have hl_re : ((p : ℝ) + (q : ℝ)) ≤ (l : ℝ) := by
    have : ((p + q : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    simpa [Nat.cast_add] using this
  have hconv : ((p : ℝ) + (q : ℝ) - (l : ℂ).re) / 2 - 1 < s.re := by
    rw [Complex.intCast_re]
    linarith
  have hp_re : ((p : ℕ) : ℝ) - 1 < (s + ((l : ℂ) + (p : ℂ) + (q : ℂ)) / 2).re := by
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re, Complex.intCast_re]
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    linarith
  have hp : multivariateComplexGamma p (s + ((l : ℂ) + (p : ℂ) + (q : ℂ)) / 2) ≠ 0 :=
    multivariateComplexGamma_ne_zero_of_lt_re hp_re
  have hpart1 :
      doublingBallZetaIntegral p q (l : ℂ) s *
          siegelGodementFactor (p + q) (l : ℂ) s /
          doublingNormalizingFactor (p + q) k s =
        scalarHolomorphicLFactor p q (l : ℂ) s /
          doublingNormalizingFactor (p + q) k s := by
    rw [doublingBallZetaIntegral_eq_huaGammaRatio hconv,
      mul_comm (huaGammaRatio p q (s + ((l : ℂ) + (p : ℂ) + (q : ℂ)) / 2))
        (siegelGodementFactor (p + q) (l : ℂ) s),
      siegelGodementFactor_mul_huaGammaRatio hp]
  refine ⟨hpart1, ?_⟩
  rw [siegelGodementFactor_def, multivariateComplexGamma_def, doublingNormalizingFactor_def,
    ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl ?_
  intro j _
  let n : ℕ := p + q
  set δ := Int.emod (k + (j : ℤ)) 2
  set tj : ℕ := Int.toNat ((l - (j : ℤ) - δ) / 2)
  have hj_lt : (j : ℤ) + 1 ≤ (n : ℤ) := by exact_mod_cast j.isLt
  have hδ0 : 0 ≤ δ := Int.emod_nonneg _ (by norm_num)
  have hδ1 : δ ≤ 1 := by
    have h2 : Int.emod (k + (j : ℤ)) 2 < 2 :=
      Int.emod_lt_of_pos (k + (j : ℤ)) (by norm_num : (0 : ℤ) < 2)
    linarith
  have hdiv2 : (2 : ℤ) ∣ (l - (j : ℤ) - δ) := by
    rcases hk with ⟨m, hm⟩
    have hmod_eq : k + (j : ℤ) = 2 * ((k + (j : ℤ)) / 2) + δ :=
      (Int.mul_ediv_add_emod (k + (j : ℤ)) 2).symm
    refine ⟨m + (k + (j : ℤ)) / 2 - (j : ℤ), ?_⟩
    linarith
  have hnonneg : 0 ≤ (l - (j : ℤ) - δ) / 2 := by
    have hl' : (n : ℤ) ≤ l := hl
    have hnum : 0 ≤ l - (j : ℤ) - δ := by linarith
    exact Int.ediv_nonneg hnum (by norm_num)
  have htj_eq : (2 : ℤ) * (tj : ℤ) = l - (j : ℤ) - δ := by
    dsimp only [tj]
    rw [Int.toNat_of_nonneg hnonneg]
    exact Int.mul_ediv_cancel' hdiv2
  set a := s + ((n : ℂ) - (j : ℂ) + (δ : ℂ)) / 2
  have ha_re : 0 < a.re := by
    have hjr : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
    have hδr : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ0
    simp only [a, Complex.add_re, Complex.div_ofNat_re, Complex.sub_re, Complex.natCast_re,
      Complex.intCast_re]
    linarith
  have hw_eq : s + ((l : ℂ) + ((p + q : ℕ) : ℂ)) / 2 - (j : ℂ) = a + (tj : ℂ) := by
    have htj_c : (2 : ℂ) * (tj : ℂ) = (l : ℂ) - (j : ℂ) - (δ : ℂ) := by
      exact_mod_cast htj_eq
    dsimp only [a, n]
    linear_combination -htj_c / 2
  have hz_eq : 2 * s + ((p + q : ℕ) : ℂ) - (j : ℂ) + (δ : ℂ) = 2 * a := by
    dsimp only [a, n]
    ring
  rw [hw_eq, hz_eq, gammaC_add_natCast_div_gammaR ha_re tj]

/-- Nonvanishing of `doublingBallZetaIntegral * siegelGodementFactor / doublingNormalizingFactor`
in the convergence and normalizing half-plane. -/
theorem doublingBallZetaIntegral_mul_godement_div_normalizing_ne_zero {p q : ℕ} {l : ℂ} {k : ℤ}
    {s : ℂ} (hsl : ((p : ℝ) + (q : ℝ) - l.re) / 2 - 1 < s.re)
    (hs : -(1 / 2 : ℝ) < s.re) :
    doublingBallZetaIntegral p q l s *
        siegelGodementFactor (p + q) l s /
        doublingNormalizingFactor (p + q) k s ≠ 0 := by
  have hp_re : ((p : ℕ) : ℝ) - 1 < (s + (l + (p : ℂ) + (q : ℂ)) / 2).re := by
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re]
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    linarith
  have hp : multivariateComplexGamma p (s + (l + (p : ℂ) + (q : ℂ)) / 2) ≠ 0 :=
    multivariateComplexGamma_ne_zero_of_lt_re hp_re
  have hL : scalarHolomorphicLFactor p q l s ≠ 0 :=
    scalarHolomorphicLFactor_ne_zero_of_lt_re hsl
  have hD : doublingNormalizingFactor (p + q) k s ≠ 0 :=
    doublingNormalizingFactor_ne_zero_of_lt_re hs
  rw [doublingBallZetaIntegral_eq_huaGammaRatio hsl,
    mul_comm (huaGammaRatio p q (s + (l + (p : ℂ) + (q : ℂ)) / 2))
      (siegelGodementFactor (p + q) l s),
    siegelGodementFactor_mul_huaGammaRatio hp]
  exact div_ne_zero hL hD

end DoublingZetaPairing

/-! ### 4. Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuous rank-$(2, 1)$ witness on $\mathrm{U}(2, 1) \subset
\mathrm{U}_{\mathrm{hyp}}(3, 3)$: exhibits a non-compact hyperbolic boost $g_1 \notin K_{2,1}$,
$Z = g_{1,11}^{-1} g_{1,12} \in I_{2,1} \setminus \{0\}$ with $\det(1 - Z Z^*) = 16 / 25$,
membership of `siegelScalarKTypeSection 3 (-1) 3 0` in `SiegelInducedSpace 3 2 0`, exact
doubling pairing at $(m, l, k, s) = (1, 4, 2, 0)$, and nonvanishing of the Godement-normalized
doubling ball zeta integral. -/
theorem witness_doubling_siegel_ktype_pairing :
    ∃ (g₁ : UnitaryHoweDuality.indefiniteUnitaryGroup 2 1),
      let h := UnitaryHoweDuality.indefiniteUnitaryEquivHyperbolicUnitary 3
        (doublingEmbedding 2 1 (g₁, 1))
      let Z : EuclideanSpace ℂ (Fin 2 × Fin 1) :=
        (toRectMatrix 2 1).symm (g₁.1.toBlocks₁₁⁻¹ * g₁.1.toBlocks₁₂)
      g₁ ∉ maximalCompactSubgroup 2 1 ∧
      Z ≠ 0 ∧
      Z ∈ contractiveMatrixBall 2 1 ∧
      siegelScalarKTypeSection 3 (-1) 3 0 ∈ SiegelInducedSpace 3 2 0 ∧
      holomorphicDiscreteMatrixCoeff 2 1 1 4 g₁ *
          siegelScalarKTypeSection 3 (-1) 3 0 h =
        ((16 / 25 : ℝ) : ℂ) ^ ((7 : ℂ) / 2) ∧
      doublingBallZetaIntegral 2 1 (4 : ℂ) 0 *
          siegelGodementFactor 3 (4 : ℂ) 0 /
          doublingNormalizingFactor 3 2 0 =
        scalarHolomorphicLFactor 2 1 (4 : ℂ) 0 /
          doublingNormalizingFactor 3 2 0 ∧
      doublingBallZetaIntegral 2 1 (4 : ℂ) 0 *
          siegelGodementFactor 3 (4 : ℂ) 0 /
          doublingNormalizingFactor 3 2 0 ≠ 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![5 / 4, 0], ![0, 1]]
  let B : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![3 / 4], ![0]]
  let C : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![3 / 4, 0]]
  let D : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![5 / 4]]
  have hg₁_mem : Matrix.fromBlocks A B C D ∈ indefiniteUnitaryGroup 2 1 := by
    rw [mem_indefiniteUnitaryGroup_iff, sigMatrix_eq_fromBlocks, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, C, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          map_ofNat]; norm_num
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, B, C, D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          map_ofNat]; norm_num
    · ext i j
      fin_cases i; fin_cases j <;>
        simp [A, B, C, D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          map_ofNat]; norm_num
    · ext i j
      fin_cases i; fin_cases j;
        simp [B, D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          map_ofNat]; norm_num
  let g₁ : indefiniteUnitaryGroup 2 1 := ⟨Matrix.fromBlocks A B C D, hg₁_mem⟩
  have hAinv : A⁻¹ = Matrix.of ![![4 / 5, 0], ![0, 1]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [A]
  have hZmat : A⁻¹ * B = Matrix.of ![![3 / 5], ![0]] := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, hAinv]
    fin_cases i <;> fin_cases j <;> simp [B]
  refine ⟨g₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hk
    obtain ⟨u, v, heq⟩ := mem_maximalCompactSubgroup_iff_blocks.mp hk
    have hB0 : B 0 0 = 0 := by
      have he := congrFun (congrFun heq (.inl 0)) (.inr 0)
      simpa [g₁, Matrix.fromBlocks_apply₁₂] using he
    simp only [B, Matrix.of_apply, Matrix.cons_val_zero] at hB0
    norm_num at hB0
  · intro hZ0
    have h00 := congrArg (fun V : EuclideanSpace ℂ (Fin 2 × Fin 1) ↦ V.ofLp (0, 0)) hZ0
    simp only [g₁, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
      ofLp_toRectMatrix_symm, PiLp.zero_apply] at h00
    change (A⁻¹ * B) 0 0 = 0 at h00
    rw [hZmat, Matrix.of_apply] at h00
    norm_num at h00
  · exact (doubling_pairing_eq_rectGenericNorm_cpow 2 1 1 4 0 g₁).1
  · simpa using siegelScalarKTypeSection_mem_SiegelInducedSpace 3 (-1) 3 0
  · have hpair := (doubling_pairing_eq_rectGenericNorm_cpow 2 1 1 4 0 g₁).2
    have hnormZ :
        rectGenericNorm 2 1
          ((toRectMatrix 2 1).symm (g₁.1.toBlocks₁₁⁻¹ * g₁.1.toBlocks₁₂))
          ((toRectMatrix 2 1).symm (g₁.1.toBlocks₁₁⁻¹ * g₁.1.toBlocks₁₂)) =
        ((16 / 25 : ℝ) : ℂ) := by
      rw [rectGenericNorm_def, toRectMatrix_toRectMatrix_symm]
      change (1 - (A⁻¹ * B) * (A⁻¹ * B)ᴴ).det = _
      rw [hZmat]
      have hmat : (1 - (Matrix.of ![![3 / 5], ![0]] : Matrix (Fin 2) (Fin 1) ℂ) *
          (Matrix.of ![![3 / 5], ![0]] : Matrix (Fin 2) (Fin 1) ℂ)ᴴ) =
          Matrix.of ![![16 / 25, 0], ![0, 1]] := by
        ext i j
        rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one]
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.conjTranspose_apply]; norm_num
      rw [hmat, Matrix.det_fin_two]
      simp
    have hexp : (0 : ℂ) + ((4 : ℤ) + ((2 : ℕ) : ℂ) + ((1 : ℕ) : ℂ)) / 2 = (7 : ℂ) / 2 := by
      norm_num
    have hp' : holomorphicDiscreteMatrixCoeff 2 1 1 4 g₁ *
        siegelScalarKTypeSection (2 + 1) (-1) (4 - 1) 0
          (indefiniteUnitaryEquivHyperbolicUnitary (2 + 1) (doublingEmbedding 2 1 (g₁, 1))) =
        ((16 / 25 : ℝ) : ℂ) ^ ((7 : ℂ) / 2) := by
      rw [hpair, hnormZ, hexp]
    simpa only [show (2 + 1 : ℕ) = 3 by rfl, show (4 - 1 : ℤ) = 3 by rfl] using hp'
  · have h := (doublingBallZetaIntegral_mul_godement_div_normalizing (p := 2) (q := 1)
      (l := 4) (k := 2) (s := 0) (by norm_num) ⟨1, by norm_num⟩ (by norm_num)).1
    simpa only [show (2 + 1 : ℕ) = 3 by rfl, Int.cast_ofNat] using h
  · exact doublingBallZetaIntegral_mul_godement_div_normalizing_ne_zero (p := 2) (q := 1)
      (l := (4 : ℂ)) (k := 2) (s := 0) (by norm_num) (by norm_num)

end Witness

end

end ArchimedeanDoubling
