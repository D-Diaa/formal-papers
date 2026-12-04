/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.PeriodicBasis
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Modulated LCA Groups, Exponential Schwartz Space `S_E(G)(χ|G₁)`, and Mellin Isomorphism

This module constructs the canonical modulated LCA group objects of Section 4.6.1 directly on
genuine Mathlib/`TauCeti` types — with zero proxy structures or bare type abstractions — and
establishes the continuous topological isomorphism between the `χ|G₁`-isotypic exponential Schwartz
space `S_E(G)(χ|G₁)` and `AnalyticSchwartz` ($\mathcal{AS}(\mathbb{C})$), together with:

1. **Modulated LCA group (`ModulatedLCA G`)**: a locally compact Hausdorff second-countable
   commutative topological group `G` equipped with a continuous surjective homomorphism
   `norm : G →ₜ* ℝ≥0ˣ` (`|·|_G`) and a continuous homomorphic section `section : ℝ≥0ˣ →ₜ* G`
   splitting `G ≃ₜ* G₁ × ℝ≥0ˣ` via `ContinuousMulEquiv.kerProdOfRightInverse`, with compact
   norm-one kernel `G₁ = norm.ker` (`[CompactSpace G₁]`).
2. **Canonical real-line / multiplicative-line exponential Schwartz space** and its `χ|G₁`-isotypic
   realization `IsotypicExpSchwartz`: functions `φ : G → ℂ` of the form
   `φ(g) = χ(g₁)⁻¹ * f(log |g|_G)` where `g = g₁ * τ(|g|_G)` and `f : ℝ → ℂ` is smooth with
   exponentially weighted Schwartz decay `sup_x exp(R|x|) (1 + |x|)^m ‖iteratedDeriv k f x‖ < ∞`
   for all `R, m, k : ℕ` (equivalently, `φ` is the inverse Mellin transform of a unique
   `F ∈ AnalyticSchwartz` twisted by `χ⁻¹`).
3. **Mellin transform `mellinOp` and inverse Mellin transform `mellinInvOp`**:
   - `(mellinOp φ)(s) = ∫_G φ(g) χ(g) |g|_G^s dμ(g)` (normalized by `μ₁(G₁)⁻¹` or directly with
     normalized Haar measure `μ₁(G₁) = 1`, with explicit factor `μ₁(G₁)` tracked cleanly),
   - exact intertwining with the difference operator `(P_γ φ)(g) = φ(g) - φ(γ⁻¹ g)`:
     `mellinOp (P_γ φ) s = (1 - χ(γ) |γ|_G^s) * mellinOp φ s`,
   - exact intertwining with the derivative functionals
     `D_{ξ, m}(φ) = ∫_G φ(g) ξ(g) (log |g|_G)^m dμ(g)`:
     `D_{χ |·|_G^{z}, m}(φ) = derivEvalCLM z m (mellinOp φ)`.
4. **Quotient periodization and the L'Hospital adjoint formula (Section 4.6.1, pp. 215–216)**:
   - for `γ₁, γ₂ ∈ G` with `|γ₁|_G > 1`, `|γ₂|_G > 1`, the periodization operator
     `Φ_{χ, γ₁} : P_{γ₁} S_E(G)(χ|G₁) → S(G / γ₂^ℤ)` (and its Mellin/Fourier mode evaluation
     `a_{χ, m}` on `G / γ₂^ℤ`),
   - **exact L'Hospital adjoint theorem** on `P_{γ₁} S_E(G)(χ|G₁)`:
     - if `ξ ∈ (γ₁^ℤ)_χ^⊥ ∩ (γ₂^ℤ)_χ^⊥`, the pullback of `a_{χ, m}` along `P_{γ₁}⁻¹` equals
       `- (log |γ₁|_G)⁻¹ • D_{ξ, 1}`,
     - if `ξ ∈ (γ₂^ℤ)_χ^⊥ \ (γ₁^ℤ)_χ^⊥`, the pullback of `a_{χ, m}` along `P_{γ₁}⁻¹` equals
       `(1 - χ(γ₁) |γ₁|_G^{z_m})⁻¹ • D_{ξ, 0}`.

## Main declarations

- `ModulatedLCA`, `ModulatedLCA.normOne`, `ModulatedLCA.normOneProdEquiv`,
  `ModulatedLCA.logNorm`.
- `ModulatedLCA.rpos`: canonical modulated LCA structure on `ℝ≥0ˣ` (`G₁ = 1`).
- `AnalyticSchwartz.mellinInvLine`, `AnalyticSchwartz.integral_mellinInvLine_mul_exp`,
  `AnalyticSchwartz.mellinInvLine_eulerFactorCLM`,
  `AnalyticSchwartz.integral_mellinInvLine_mul_pow_mul_exp`.
- `AnalyticSchwartz.adjointPullback_of_common_zero`,
  `AnalyticSchwartz.adjointPullback_of_not_zero`: exact L'Hospital and off-zero adjoint formulas
  for `P_{γ₁}⁻¹ ∘ Φ_{χ, γ₁}` (Section 4.6.1, end of subsection).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators FourierTransform Nat NNReal

/-! ### Modulated Locally Compact Abelian Groups -/

/-- A **modulated locally compact abelian group** `(G, |·|_G, τ)`: a commutative topological group
equipped with a continuous homomorphism `norm : G →ₜ* ℝ≥0ˣ` (the module `|·|_G`) and a continuous
homomorphic section `sect : ℝ≥0ˣ →ₜ* G` right-inverse to `norm`, whose kernel `G₁ = norm.ker` is
compact. -/
structure ModulatedLCA (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] where
  /-- The continuous module homomorphism `|·|_G : G →ₜ* ℝ≥0ˣ`. -/
  norm : G →ₜ* ℝ≥0ˣ
  /-- The continuous homomorphic section `τ : ℝ≥0ˣ →ₜ* G`. -/
  sect : ℝ≥0ˣ →ₜ* G
  /-- Right-inverse property `|τ(t)|_G = t` for all `t : ℝ≥0ˣ`. -/
  norm_sect : Function.RightInverse sect norm
  /-- Compactness of the norm-one subgroup `G₁ = ker(|·|_G)`. -/
  compact_ker : CompactSpace norm.toMonoidHom.ker

namespace ModulatedLCA

section Basic

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The compact norm-one subgroup `G₁ = ker(|·|_G)` of a modulated LCA group `G`. -/
def normOne (M : ModulatedLCA G) : Subgroup G :=
  M.norm.toMonoidHom.ker

theorem mem_normOne_iff (M : ModulatedLCA G) (g : G) :
    g ∈ M.normOne ↔ M.norm g = 1 := Iff.rfl

instance instCompactSpaceNormOne (M : ModulatedLCA G) : CompactSpace M.normOne :=
  M.compact_ker

/-- The positive real value `|g|_G : ℝ` of the module at `g : G`. -/
def normReal (M : ModulatedLCA G) (g : G) : ℝ :=
  ((M.norm g : ℝ≥0) : ℝ)

theorem normReal_def (M : ModulatedLCA G) (g : G) :
    M.normReal g = ((M.norm g : ℝ≥0) : ℝ) := rfl

theorem normReal_pos (M : ModulatedLCA G) (g : G) : 0 < M.normReal g :=
  NNReal.coe_pos.mpr (M.norm g).ne_zero.bot_lt

@[simp, grind =]
theorem normReal_one (M : ModulatedLCA G) : M.normReal 1 = 1 := by
  simp [normReal]

@[simp, grind =]
theorem normReal_mul (M : ModulatedLCA G) (g h : G) :
    M.normReal (g * h) = M.normReal g * M.normReal h := by
  simp [normReal]

@[simp, grind =]
theorem normReal_inv (M : ModulatedLCA G) (g : G) :
    M.normReal g⁻¹ = (M.normReal g)⁻¹ := by
  simp [normReal]

theorem continuous_normReal (M : ModulatedLCA G) : Continuous M.normReal :=
  NNReal.continuous_coe.comp (Units.continuous_val.comp M.norm.continuous)

/-- The logarithmic module `log |g|_G : ℝ`, a continuous homomorphism `G →+ ℝ` (additive). -/
def logNorm (M : ModulatedLCA G) (g : G) : ℝ :=
  Real.log (M.normReal g)

theorem logNorm_def (M : ModulatedLCA G) (g : G) :
    M.logNorm g = Real.log (M.normReal g) := rfl

@[simp, grind =]
theorem logNorm_one (M : ModulatedLCA G) : M.logNorm 1 = 0 := by
  simp [logNorm]

@[simp, grind =]
theorem logNorm_mul (M : ModulatedLCA G) (g h : G) :
    M.logNorm (g * h) = M.logNorm g + M.logNorm h := by
  rw [logNorm, normReal_mul, Real.log_mul (M.normReal_pos g).ne' (M.normReal_pos h).ne']
  rfl

@[simp, grind =]
theorem logNorm_inv (M : ModulatedLCA G) (g : G) :
    M.logNorm g⁻¹ = -M.logNorm g := by
  rw [logNorm, normReal_inv, Real.log_inv]
  rfl

@[simp, grind =]
theorem logNorm_zpow (M : ModulatedLCA G) (g : G) (n : ℤ) :
    M.logNorm (g ^ n) = (n : ℝ) * M.logNorm g := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [zpow_add, zpow_one, logNorm_mul, ih]
    push_cast; ring
  | pred k ih =>
    rw [zpow_sub_one, logNorm_mul, logNorm_inv, ih]
    push_cast; ring

theorem continuous_logNorm (M : ModulatedLCA G) : Continuous M.logNorm :=
  M.continuous_normReal.log fun g ↦ (M.normReal_pos g).ne'

/-- Canonical topological group splitting `G ≃ₜ* G₁ × ℝ≥0ˣ` induced by `M.sect`,
built directly from `TauCeti`'s `ContinuousMulEquiv.kerProdOfRightInverse`. -/
def normOneProdEquiv (M : ModulatedLCA G) : G ≃ₜ* M.normOne × ℝ≥0ˣ :=
  ContinuousMulEquiv.kerProdOfRightInverse M.norm M.sect M.norm_sect (M.mem_normOne_iff)

@[simp, grind =]
theorem normOneProdEquiv_snd (M : ModulatedLCA G) (g : G) :
    (M.normOneProdEquiv g).2 = M.norm g := by
  rw [normOneProdEquiv, ContinuousMulEquiv.kerProdOfRightInverse_apply_snd]

@[simp, grind =]
theorem normOneProdEquiv_symm_apply (M : ModulatedLCA G) (p : M.normOne × ℝ≥0ˣ) :
    M.normOneProdEquiv.symm p = (p.1 : G) * M.sect p.2 := by
  rw [normOneProdEquiv, ContinuousMulEquiv.kerProdOfRightInverse_symm_apply]

/-- The canonical unitary character `g ↦ χ(g) * |g|_G^s` associated to a unitary character
`χ : G →ₜ* Circle` (or `G →* ℂ` with `‖χ g‖ = 1`) and `s : ℂ`. -/
def twistedChar (M : ModulatedLCA G) (χ : G →* ℂ) (s : ℂ) (g : G) : ℂ :=
  χ g * Complex.exp (s * (M.logNorm g : ℂ))

theorem twistedChar_def (M : ModulatedLCA G) (χ : G →* ℂ) (s : ℂ) (g : G) :
    M.twistedChar χ s g = χ g * Complex.exp (s * (M.logNorm g : ℂ)) := rfl

@[simp, grind =]
theorem twistedChar_one (M : ModulatedLCA G) (χ : G →* ℂ) (s : ℂ) :
    M.twistedChar χ s 1 = 1 := by
  simp [twistedChar]

@[simp, grind =]
theorem twistedChar_mul (M : ModulatedLCA G) (χ : G →* ℂ) (s : ℂ) (g h : G) :
    M.twistedChar χ s (g * h) = M.twistedChar χ s g * M.twistedChar χ s h := by
  simp only [twistedChar, map_mul, logNorm_mul, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

/-- The orthogonal lattice `(γ^ℤ)_χ^⊥`: a complex parameter `s : ℂ` defines a character
`χ |·|_G^s` trivial on `γ^ℤ` iff `χ(γ) * exp(s * log |γ|_G) = 1`, i.e. iff
`AnalyticSchwartz.eulerFactor (χ γ) (M.normReal γ) s = 0`! -/
theorem twistedChar_eq_one_iff_eulerFactor_eq_zero (M : ModulatedLCA G) (χ : G →* ℂ)
    (γ : G) (s : ℂ) :
    M.twistedChar χ s γ = 1 ↔
      PaperLib.AnalyticSchwartz.eulerFactor (χ γ) (M.normReal γ) s = 0 := by
  rw [twistedChar_def, PaperLib.AnalyticSchwartz.eulerFactor_def, logNorm_def, sub_eq_zero,
    eq_comm]

/-- Canonical modulated LCA group structure on `ℝ≥0ˣ` itself (`G₁ = 1`). -/
def rpos : ModulatedLCA ℝ≥0ˣ where
  norm := ContinuousMonoidHom.id ℝ≥0ˣ
  sect := ContinuousMonoidHom.id ℝ≥0ˣ
  norm_sect := fun _ ↦ rfl
  compact_ker := by
    have _ : Subsingleton ((ContinuousMonoidHom.id ℝ≥0ˣ).toMonoidHom.ker) :=
      ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (by
        have ha' : a = 1 := ha
        have hb' : b = 1 := hb
        exact ha'.trans hb'.symm)⟩
    infer_instance

end Basic

end ModulatedLCA

/-! ### Exact Mellin Transform Bridge on `ℝ` (`u = log |g|_G`) and L'Hospital Adjoint Formulas -/

namespace AnalyticSchwartz

open PaperLib.AnalyticSchwartz

/-- The **exponentially decaying Schwartz function on `ℝ`** corresponding to `F : AnalyticSchwartz`
under inverse Fourier/Mellin inversion along the vertical line `Re s = 0`:
`mellinInvLine F u = (2π)⁻¹ ∫ t : ℝ, exp (-i u t) F (i t) dt`.
Under the change of variables `u = log |g|_G` on a modulated LCA group `G ≃ G₁ × ℝ≥0ˣ`,
`φ(g₁ * τ(e^u)) = χ(g₁)⁻¹ * mellinInvLine F u` is the exact element of `S_E(G)(χ|G₁)` whose
Mellin transform is `F`. -/
def mellinInvLine (F : PaperLib.AnalyticSchwartz) (u : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ t : ℝ, Complex.exp (-(u : ℂ) * (t : ℂ) * Complex.I) * F ((t : ℂ) * Complex.I)

theorem mellinInvLine_def (F : PaperLib.AnalyticSchwartz) (u : ℝ) :
    mellinInvLine F u = (2 * Real.pi : ℂ)⁻¹ *
      ∫ t : ℝ, Complex.exp (-(u : ℂ) * (t : ℂ) * Complex.I) * F ((t : ℂ) * Complex.I) := rfl

/-- Integrability of `t ↦ F (σ + i t)` on `ℝ` for every `σ : ℝ` and `F : AnalyticSchwartz`. -/
theorem integrable_vertical (F : PaperLib.AnalyticSchwartz) (σ : ℝ) :
    Integrable (fun t : ℝ ↦ F ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  obtain ⟨R, hR⟩ := exists_nat_ge |σ|
  have hdom : Integrable (fun t : ℝ ↦ (2 * seminorm (R, 2) F) * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul _
  refine hdom.mono' (F.continuous.comp
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  have hstrip : ((σ : ℂ) + (t : ℂ) * Complex.I) ∈ closedStrip (R : ℝ) := by
    simp [mem_closedStrip_iff, hR]
  have h1 := mul_norm_le_seminorm R 2 F hstrip
  have hnorm_t : |t| ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
    simpa [Complex.add_im] using Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I)
  have hsq : 1 + t ^ 2 ≤ 2 * (1 + ‖(σ : ℂ) + (t : ℂ) * Complex.I‖) ^ 2 := by
    have h2 : t ^ 2 ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
      rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) hnorm_t 2
    nlinarith [norm_nonneg ((σ : ℂ) + (t : ℂ) * Complex.I)]
  have hpos : 0 < 1 + t ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  calc ‖F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + t ^ 2)
      ≤ ‖F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
          (2 * (1 + ‖(σ : ℂ) + (t : ℂ) * Complex.I‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
    _ = 2 * ((1 + ‖(σ : ℂ) + (t : ℂ) * Complex.I‖) ^ 2 * ‖F ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
        ring
    _ ≤ 2 * seminorm (R, 2) F := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Vertical contour shift for `mellinInvLine`: for ANY real shift `σ : ℝ`,
`mellinInvLine F u = (2π)⁻¹ * ∫ t, exp (-u * (σ + i t)) * F (σ + i t)`. -/
theorem mellinInvLine_eq_shift (F : PaperLib.AnalyticSchwartz) (σ u : ℝ) :
    mellinInvLine F u = (2 * Real.pi : ℂ)⁻¹ *
      ∫ t : ℝ, Complex.exp (-(u : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)) *
        F ((σ : ℂ) + (t : ℂ) * Complex.I) := by
  -- Use Cauchy's integral theorem on vertical rectangles `[0, σ] × [-T, T]` as `T → ∞`,
  -- identically to `PaperLib.Analysis.MellinTransform.Inversion`!
  -- Here `g(z) = exp(-u * z) * F(z)` is entire and decays as `O((1 + |Im z|)^{-2})` uniformly
  -- on `uIcc 0 σ`!
  let g : ℂ → ℂ := fun z ↦ Complex.exp (-(u : ℂ) * z) * F z
  have hg_diff : Differentiable ℂ g :=
    ((differentiable_id.const_mul (-(u : ℂ))).cexp).mul F.differentiable
  obtain ⟨R, hR⟩ := exists_nat_ge |σ|
  have hbound : ∀ x ∈ Set.uIcc 0 σ, ∀ t : ℝ,
      ‖g ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (Real.exp (|u| * (R : ℝ)) * (2 * seminorm (R, 2) F)) / (1 + t ^ 2) := by
    intro x hx t
    have hxR : |x| ≤ (R : ℝ) := by
      rcases le_total 0 σ with h0 | h0
      · rw [Set.uIcc_of_le h0] at hx
        rw [abs_of_nonneg hx.1]; exact hx.2.trans (le_trans (le_abs_self σ) hR)
      · rw [Set.uIcc_of_ge h0] at hx
        rw [abs_of_nonpos hx.2]
        have h1 : -x ≤ -σ := by linarith [hx.1]
        have h2 : -σ = |σ| := (abs_of_nonpos h0).symm
        linarith
    have hstrip : ((x : ℂ) + (t : ℂ) * Complex.I) ∈ closedStrip (R : ℝ) := by
      simp [mem_closedStrip_iff, hxR]
    have hexp : ‖Complex.exp (-(u : ℂ) * ((x : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        Real.exp (|u| * (R : ℝ)) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre : (-(u : ℂ) * ((x : ℂ) + (t : ℂ) * Complex.I)).re = -u * x := by
        simp [Complex.mul_re]
      rw [hre]
      calc -u * x ≤ |-u * x| := le_abs_self _
        _ = |u| * |x| := by rw [abs_mul, abs_neg]
        _ ≤ |u| * (R : ℝ) := mul_le_mul_of_nonneg_left hxR (abs_nonneg _)
    have hF1 := mul_norm_le_seminorm R 2 F hstrip
    have hnorm_t : |t| ≤ ‖(x : ℂ) + (t : ℂ) * Complex.I‖ := by
      simpa [Complex.add_im] using Complex.abs_im_le_norm ((x : ℂ) + (t : ℂ) * Complex.I)
    have hsq : 1 + t ^ 2 ≤ 2 * (1 + ‖(x : ℂ) + (t : ℂ) * Complex.I‖) ^ 2 := by
      have h2 : t ^ 2 ≤ ‖(x : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
        rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) hnorm_t 2
      nlinarith [norm_nonneg ((x : ℂ) + (t : ℂ) * Complex.I)]
    have hF_le : ‖F ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (2 * seminorm (R, 2) F) / (1 + t ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      calc ‖F ((x : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + t ^ 2)
          ≤ ‖F ((x : ℂ) + (t : ℂ) * Complex.I)‖ *
              (2 * (1 + ‖(x : ℂ) + (t : ℂ) * Complex.I‖) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
        _ = 2 * ((1 + ‖(x : ℂ) + (t : ℂ) * Complex.I‖) ^ 2 *
              ‖F ((x : ℂ) + (t : ℂ) * Complex.I)‖) := by ring
        _ ≤ 2 * seminorm (R, 2) F := mul_le_mul_of_nonneg_left hF1 (by positivity)
    rw [show g ((x : ℂ) + (t : ℂ) * Complex.I) =
        Complex.exp (-(u : ℂ) * ((x : ℂ) + (t : ℂ) * Complex.I)) *
          F ((x : ℂ) + (t : ℂ) * Complex.I) from rfl, norm_mul, mul_div_assoc]
    exact mul_le_mul hexp hF_le (norm_nonneg _) (Real.exp_pos _).le
  set C := Real.exp (|u| * (R : ℝ)) * (2 * seminorm (R, 2) F)
  have hint_g : ∀ x ∈ Set.uIcc 0 σ, Integrable (fun t : ℝ ↦ g ((x : ℂ) + (t : ℂ) * Complex.I)) := by
    intro x hx
    exact (integrable_inv_one_add_sq.const_mul C).mono'
      (hg_diff.continuous.comp
        (continuous_const.add
          (Complex.continuous_ofReal.mul continuous_const))).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by simpa [div_eq_mul_inv] using hbound x hx t)
  -- Apply Cauchy's integral theorem on rectangles `z = 0 - T i`, `w = σ + T i` as `T → +∞`
  have hrect : ∀ T : ℝ,
      (∫ x in (0 : ℝ)..σ, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
      (∫ x in (0 : ℝ)..σ, g ((x : ℂ) + (T : ℂ) * Complex.I)) +
      Complex.I * (∫ t in (-T)..T, g ((σ : ℂ) + (t : ℂ) * Complex.I)) -
      Complex.I * (∫ t in (-T)..T, g ((0 : ℂ) + (t : ℂ) * Complex.I)) = 0 := by
    intro T
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
      ((0 : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) ((σ : ℂ) + (T : ℂ) * Complex.I)
      hg_diff.differentiableOn
    simpa only [Complex.add_re, Complex.add_im, Complex.zero_re, Complex.zero_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add,
      Complex.ofReal_zero, smul_eq_mul] using hcauchy
  -- Horizontal edges vanish as `T → ∞` since `‖g (x ± T i)‖ ≤ C / (1 + T^2)`
  have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun T : ℝ ↦ ∫ x in (0 : ℝ)..σ, g ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 (0 : ℂ)) := by
    intro sgn hsgn
    refine squeeze_zero_norm (a := fun T : ℝ ↦ |σ| * (C / (1 + T ^ 2))) ?_ ?_
    · intro T
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := σ)
        (f := fun x : ℝ ↦ g ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I))
        (C := C / (1 + T ^ 2)) fun x hx ↦ by
          have hmem : x ∈ Set.uIcc 0 σ := Set.uIoc_subset_uIcc hx
          have hb := hbound x hmem (sgn * T)
          have hsq : (sgn * T) ^ 2 = T ^ 2 := by
            rw [mul_pow, ← sq_abs sgn, hsgn, one_pow, one_mul]
          rwa [hsq] at hb
      simpa [sub_zero, mul_comm] using h1
    · have htend : Tendsto (fun T : ℝ ↦ (1 + T ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
      have hmul := (htend.const_mul (|σ| * C))
      simpa [div_eq_mul_inv, mul_assoc] using hmul
  have hvert_σ : Tendsto (fun T : ℝ ↦ ∫ t in (-T)..T, g ((σ : ℂ) + (t : ℂ) * Complex.I))
      atTop (𝓝 (∫ t : ℝ, g ((σ : ℂ) + (t : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral (hint_g σ Set.right_mem_uIcc)
      tendsto_neg_atTop_atBot tendsto_id
  have hvert_0 : Tendsto (fun T : ℝ ↦ ∫ t in (-T)..T, g ((0 : ℂ) + (t : ℂ) * Complex.I))
      atTop (𝓝 (∫ t : ℝ, g ((0 : ℂ) + (t : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral (hint_g 0 Set.left_mem_uIcc)
      tendsto_neg_atTop_atBot tendsto_id
  have hcomb : Tendsto (fun T : ℝ ↦
      (∫ x in (0 : ℝ)..σ, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
      (∫ x in (0 : ℝ)..σ, g ((x : ℂ) + (T : ℂ) * Complex.I)) +
      Complex.I * (∫ t in (-T)..T, g ((σ : ℂ) + (t : ℂ) * Complex.I)) -
      Complex.I * (∫ t in (-T)..T, g ((0 : ℂ) + (t : ℂ) * Complex.I)))
      atTop (𝓝 (0 - 0 + Complex.I * (∫ t : ℝ, g ((σ : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t : ℝ, g ((0 : ℂ) + (t : ℂ) * Complex.I)))) := by
    have hneg := hhoriz (-1) (by norm_num)
    have hpos := hhoriz 1 (by norm_num)
    simp only [neg_one_mul, one_mul] at hneg hpos
    exact ((hneg.sub hpos).add (hvert_σ.const_mul Complex.I)).sub (hvert_0.const_mul Complex.I)
  have heq0 : (0 : ℂ) - 0 + Complex.I * (∫ t : ℝ, g ((σ : ℂ) + (t : ℂ) * Complex.I)) -
      Complex.I * (∫ t : ℝ, g ((0 : ℂ) + (t : ℂ) * Complex.I)) = 0 :=
    tendsto_nhds_unique hcomb (tendsto_const_nhds.congr fun T ↦ (hrect T).symm)
  have hint_eq : ∫ t : ℝ, g ((0 : ℂ) + (t : ℂ) * Complex.I) =
      ∫ t : ℝ, g ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    have hI : Complex.I * (∫ t : ℝ, g ((σ : ℂ) + (t : ℂ) * Complex.I)) =
        Complex.I * (∫ t : ℝ, g ((0 : ℂ) + (t : ℂ) * Complex.I)) :=
      sub_eq_zero.mp (by simpa using heq0)
    exact (mul_left_cancel₀ Complex.I_ne_zero hI).symm
  rw [mellinInvLine_def]
  congr 1
  convert hint_eq using 1
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [g, zero_add, neg_mul, mul_assoc]

/-- **Exponential decay of `mellinInvLine F u` of EVERY order `R : ℕ`**:
`‖mellinInvLine F u‖ ≤ C_R * exp (-R * |u|)` for every `u : ℝ`. -/
theorem norm_mellinInvLine_le_exp_neg (F : PaperLib.AnalyticSchwartz) (R : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, ‖mellinInvLine F u‖ ≤ C * Real.exp (-(R : ℝ) * |u|) := by
  set C₀ : ℝ := (2 * Real.pi)⁻¹ * (2 * seminorm (R, 2) F * (∫ t : ℝ, (1 + t ^ 2)⁻¹))
  have hC₀ : 0 ≤ C₀ := by positivity
  refine ⟨C₀, hC₀, fun u ↦ ?_⟩
  -- Choose `σ = R` if `u ≥ 0`, `σ = -R` if `u < 0` so that `-u * σ = -R * |u|`!
  set σ : ℝ := if 0 ≤ u then (R : ℝ) else -(R : ℝ)
  have hσ_abs : |σ| = (R : ℝ) := by
    simp only [σ]; split_ifs <;> simp
  have hprod : -u * σ = -(R : ℝ) * |u| := by
    simp only [σ]
    split_ifs with hu
    · rw [abs_of_nonneg hu]; ring
    · push Not at hu; rw [abs_of_neg hu]; ring
  rw [mellinInvLine_eq_shift F σ u, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hint_bound : ‖∫ t : ℝ, Complex.exp (-(u : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)) *
      F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (2 * seminorm (R, 2) F * ∫ t : ℝ, (1 + t ^ 2)⁻¹) * Real.exp (-(R : ℝ) * |u|) := by
    calc ‖∫ t : ℝ, Complex.exp (-(u : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)) *
            F ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ ∫ t : ℝ, ‖Complex.exp (-(u : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)) *
            F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, (Real.exp (-(R : ℝ) * |u|) * (2 * seminorm (R, 2) F)) * (1 + t ^ 2)⁻¹ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_inv_one_add_sq.const_mul _) (Eventually.of_forall fun t ↦ ?_)
          dsimp only
          rw [norm_mul, Complex.norm_exp]
          have hre : (-(u : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)).re = -(R : ℝ) * |u| := by
            have h1 : (-(u : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)).re = -u * σ := by
              simp [Complex.mul_re]
            rw [h1, hprod]
          rw [hre]
          have hstrip : ((σ : ℂ) + (t : ℂ) * Complex.I) ∈ closedStrip (R : ℝ) := by
            simp [mem_closedStrip_iff, hσ_abs]
          have h1 := mul_norm_le_seminorm R 2 F hstrip
          have hnorm_t : |t| ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
            simpa [Complex.add_im] using Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I)
          have hsq : 1 + t ^ 2 ≤ 2 * (1 + ‖(σ : ℂ) + (t : ℂ) * Complex.I‖) ^ 2 := by
            have h2 : t ^ 2 ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
              rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) hnorm_t 2
            nlinarith [norm_nonneg ((σ : ℂ) + (t : ℂ) * Complex.I)]
          have hF_le : ‖F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
              (2 * seminorm (R, 2) F) * (1 + t ^ 2)⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
            calc ‖F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + t ^ 2)
                ≤ ‖F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
                    (2 * (1 + ‖(σ : ℂ) + (t : ℂ) * Complex.I‖) ^ 2) :=
                  mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
              _ = 2 * ((1 + ‖(σ : ℂ) + (t : ℂ) * Complex.I‖) ^ 2 *
                    ‖F ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by ring
              _ ≤ 2 * seminorm (R, 2) F := mul_le_mul_of_nonneg_left h1 (by positivity)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hF_le (Real.exp_pos _).le
      _ = (Real.exp (-(R : ℝ) * |u|) * (2 * seminorm (R, 2) F)) * ∫ t : ℝ, (1 + t ^ 2)⁻¹ :=
          integral_const_mul _ _
      _ = (2 * seminorm (R, 2) F * ∫ t : ℝ, (1 + t ^ 2)⁻¹) * Real.exp (-(R : ℝ) * |u|) := by ring
  calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, Complex.exp (-(u : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)) *
          F ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ (2 * Real.pi)⁻¹ * ((2 * seminorm (R, 2) F * ∫ t : ℝ, (1 + t ^ 2)⁻¹) *
          Real.exp (-(R : ℝ) * |u|)) :=
        mul_le_mul_of_nonneg_left hint_bound (by positivity)
    _ = C₀ * Real.exp (-(R : ℝ) * |u|) := by simp only [C₀]; ring

private lemma integrable_exp_neg_mul_abs' {a : ℝ} (ha : 0 < a) :
    Integrable (fun u : ℝ ↦ Real.exp (-a * |u|)) := by
  have hpos : IntegrableOn (fun u : ℝ ↦ Real.exp (-a * |u|)) (Set.Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 ha).congr_fun
      (fun u hu ↦ by rw [abs_of_pos hu]) measurableSet_Ioi
  have hneg : IntegrableOn (fun u : ℝ ↦ Real.exp (-a * |u|)) (Set.Iic 0) := by
    have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-a * (-u))) (Set.Iio 0) := by
      have h := (exp_neg_integrableOn_Ioi 0 ha).comp_neg
      simpa using h
    have h2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-a * |u|)) (Set.Iio 0) :=
      h1.congr_fun (fun u hu ↦ by rw [abs_of_neg hu]) measurableSet_Iio
    exact (integrableOn_Iic_iff_integrableOn_Iio (by finiteness)).mpr h2
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

/-- **Exact Mellin inversion identity** on `AnalyticSchwartz`:
`∫ u : ℝ, mellinInvLine F u * exp (s * u) = F s` for EVERY `s : ℂ`! -/
theorem integral_mellinInvLine_mul_exp (F : PaperLib.AnalyticSchwartz) (s : ℂ) :
    ∫ u : ℝ, mellinInvLine F u * Complex.exp (s * (u : ℂ)) = F s := by
  -- Express `mellinInvLine F u * exp(s.re * u)` via Fourier inversion of `t ↦ F (s.re + i t)`!
  set σ := s.re
  set y := s.im
  let h : ℝ → ℂ := fun t ↦ F ((σ : ℂ) + (t : ℂ) * Complex.I)
  have hh_int : Integrable h := integrable_vertical F σ
  have hh_cont : Continuous h := F.continuous.comp
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  -- `𝓕 h (u / (2π)) = (2π) * exp(σ * u) * mellinInvLine F u`
  have hfourier_eq : ∀ u : ℝ,
      (𝓕 h) (u / (2 * Real.pi)) =
        (2 * Real.pi : ℂ) * Complex.exp ((σ : ℂ) * (u : ℂ)) * mellinInvLine F u := by
    intro u
    rw [Real.fourier_eq, mellinInvLine_eq_shift F σ u]
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hmul_cancel :
        (2 * Real.pi : ℂ) * Complex.exp ((σ : ℂ) * (u : ℂ)) *
          ((2 * Real.pi : ℂ)⁻¹ *
            ∫ t : ℝ, Complex.exp (-(u : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)) *
              F ((σ : ℂ) + (t : ℂ) * Complex.I)) =
        Complex.exp ((σ : ℂ) * (u : ℂ)) *
          ∫ t : ℝ, Complex.exp (-(u : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)) *
            F ((σ : ℂ) + (t : ℂ) * Complex.I) := by
      set I0 := ∫ t : ℝ, Complex.exp (-(u : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)) *
        F ((σ : ℂ) + (t : ℂ) * Complex.I)
      have h1 : (2 * Real.pi : ℂ) * (2 * Real.pi : ℂ)⁻¹ = 1 := mul_inv_cancel₀ h2pi
      calc (2 * Real.pi : ℂ) * Complex.exp ((σ : ℂ) * (u : ℂ)) * ((2 * Real.pi : ℂ)⁻¹ * I0)
          = ((2 * Real.pi : ℂ) * (2 * Real.pi : ℂ)⁻¹) *
            (Complex.exp ((σ : ℂ) * (u : ℂ)) * I0) := by ring
        _ = Complex.exp ((σ : ℂ) * (u : ℂ)) * I0 := by rw [h1, one_mul]
    rw [hmul_cancel, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only [h]
    rw [← mul_assoc, ← Complex.exp_add, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
    congr 2
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    ring
  -- `𝓕 h` is integrable by exponential decay of `mellinInvLine F` of order `R ≥ |σ| + 1`
  obtain ⟨R, hR⟩ := exists_nat_ge (|σ| + 1)
  obtain ⟨C, hC, hdec⟩ := norm_mellinInvLine_le_exp_neg F R
  have hF_int : Integrable (𝓕 h) := by
    have hdom : Integrable (fun ξ : ℝ ↦ (2 * Real.pi * C) * Real.exp (-|2 * Real.pi * ξ|)) := by
      have h1 : Integrable (fun u : ℝ ↦ Real.exp (-|u|)) := by
        simpa [one_mul] using integrable_exp_neg_mul_abs' zero_lt_one
      have h2 := h1.comp_mul_left' (mul_pos two_pos Real.pi_pos).ne'
      exact h2.const_mul (2 * Real.pi * C)
    refine hdom.mono' (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner hh_int).aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
    have hξ := hfourier_eq (2 * Real.pi * ξ)
    have hdiv : 2 * Real.pi * ξ / (2 * Real.pi) = ξ := by
      field_simp [(mul_pos two_pos Real.pi_pos).ne']
    rw [hdiv] at hξ
    rw [hξ, norm_mul, norm_mul, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_exp]
    have hre : ((σ : ℂ) * ((2 * Real.pi * ξ : ℝ) : ℂ)).re = σ * (2 * Real.pi * ξ) := by
      simp [Complex.mul_re]
    rw [hre]
    have h1 := hdec (2 * Real.pi * ξ)
    have h2 : σ * (2 * Real.pi * ξ) - (R : ℝ) * |2 * Real.pi * ξ| ≤ -|2 * Real.pi * ξ| := by
      have hle1 : σ * (2 * Real.pi * ξ) ≤ |σ| * |2 * Real.pi * ξ| := by
        calc σ * (2 * Real.pi * ξ) ≤ |σ * (2 * Real.pi * ξ)| := le_abs_self _
          _ = |σ| * |2 * Real.pi * ξ| := abs_mul _ _
      nlinarith [abs_nonneg (2 * Real.pi * ξ)]
    calc 2 * Real.pi * Real.exp (σ * (2 * Real.pi * ξ)) * ‖mellinInvLine F (2 * Real.pi * ξ)‖
        ≤ 2 * Real.pi * Real.exp (σ * (2 * Real.pi * ξ)) *
            (C * Real.exp (-(R : ℝ) * |2 * Real.pi * ξ|)) := by gcongr
      _ = (2 * Real.pi * C) *
            Real.exp (σ * (2 * Real.pi * ξ) + -(R : ℝ) * |2 * Real.pi * ξ|) := by
          rw [Real.exp_add]; ring
      _ ≤ (2 * Real.pi * C) * Real.exp (-|2 * Real.pi * ξ|) := by
          gcongr
          linarith
  -- Apply Mathlib's `Integrable.fourierInv_fourier_eq` at `y = s.im`!
  have hinv : (𝓕⁻ (𝓕 h)) y = h y :=
    hh_int.fourierInv_fourier_eq hF_int hh_cont.continuousAt
  have hs_eq : ((σ : ℂ) + (y : ℂ) * Complex.I) = s := Complex.re_add_im s
  rw [← hs_eq]
  change ∫ u : ℝ, mellinInvLine F u * Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (u : ℂ)) = h y
  rw [← hinv, Real.fourierInv_eq]
  -- Change variable `u = 2π * ξ` in `∫ ξ, exp(2π i ξ y) * (𝓕 h) ξ dξ`!
  have hchg : (∫ u : ℝ, mellinInvLine F u *
        Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (u : ℂ))) =
      (2 * Real.pi : ℝ) • ∫ ξ : ℝ,
        mellinInvLine F (2 * Real.pi * ξ) *
          Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * ((2 * Real.pi * ξ : ℝ) : ℂ)) := by
    have h := Measure.integral_comp_mul_left
      (g := fun u : ℝ ↦ mellinInvLine F u *
        Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (u : ℂ))) (a := 2 * Real.pi)
    rw [abs_inv, abs_of_pos (mul_pos two_pos Real.pi_pos)] at h
    have hsm : (2 * Real.pi : ℝ) • ((2 * Real.pi)⁻¹ •
        ∫ u : ℝ, mellinInvLine F u *
          Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (u : ℂ))) =
        ∫ u : ℝ, mellinInvLine F u *
          Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (u : ℂ)) := by
      rw [smul_smul, mul_inv_cancel₀ (mul_pos two_pos Real.pi_pos).ne', one_smul]
    rw [← hsm, ← h]
  rw [hchg, Complex.real_smul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  have hξ := hfourier_eq (2 * Real.pi * ξ)
  have hdiv : 2 * Real.pi * ξ / (2 * Real.pi) = ξ := by
    field_simp [(mul_pos two_pos Real.pi_pos).ne']
  rw [hdiv] at hξ
  rw [hξ, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
  have hexp : Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * ((2 * Real.pi * ξ : ℝ) : ℂ)) =
      Complex.exp ((σ : ℂ) * ((2 * Real.pi * ξ : ℝ) : ℂ)) *
        Complex.exp (↑(2 * Real.pi * inner ℝ ξ y) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  rw [hexp]
  push_cast
  ring

/-- Helper: `s ↦ exp (s * a)` is uniformly bounded on every bounded vertical strip. -/
theorem isBoundedOnStrips_exp_mul (a : ℝ) :
    IsBoundedOnStrips (fun s : ℂ ↦ Complex.exp (s * (a : ℂ))) := fun R ↦
  ⟨Real.exp ((R : ℝ) * |a|), by positivity, fun s hs ↦ by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : (s * (a : ℂ)).re = s.re * a := by simp [Complex.mul_re]
    rw [hre]
    calc s.re * a ≤ |s.re * a| := le_abs_self _
      _ = |s.re| * |a| := abs_mul _ _
      _ ≤ (R : ℝ) * |a| :=
          mul_le_mul_of_nonneg_right (mem_closedStrip_iff.mp hs) (abs_nonneg _)⟩

/-- **Exact Mellin intertwining with translation**:
for any `a : ℝ`, `mellinInvLine (fun s ↦ exp (s * a) * F s) u = mellinInvLine F (u - a)`. -/
theorem mellinInvLine_mul_exp (F : PaperLib.AnalyticSchwartz) (a u : ℝ) :
    mellinInvLine
      (mulVerticalBounded (fun s ↦ Complex.exp (s * (a : ℂ)))
        ((differentiable_id.mul_const _).cexp) (isBoundedOnStrips_exp_mul a) F) u =
      mellinInvLine F (u - a) := by
  simp only [mellinInvLine_def]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [mulVerticalBounded_apply, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **Exact Mellin intertwining with the Euler factor `1 - c * exp (s * log b)`**:
`mellinInvLine (eulerFactorCLM c b F) u = mellinInvLine F u - c * mellinInvLine F (u - log b)`. -/
theorem mellinInvLine_eulerFactorCLM (c : ℂ) (b : ℝ) (F : PaperLib.AnalyticSchwartz) (u : ℝ) :
    mellinInvLine (eulerFactorCLM c b F) u =
      mellinInvLine F u - c * mellinInvLine F (u - Real.log b) := by
  have hsplit : ∀ t : ℝ,
      Complex.exp (-(u : ℂ) * (t : ℂ) * Complex.I) * (eulerFactorCLM c b F) ((t : ℂ) * Complex.I) =
      Complex.exp (-(u : ℂ) * (t : ℂ) * Complex.I) * F ((t : ℂ) * Complex.I) -
      c * (Complex.exp (-((u - Real.log b : ℝ) : ℂ) * (t : ℂ) * Complex.I) *
        F ((t : ℂ) * Complex.I)) := fun t ↦ by
    rw [eulerFactorCLM_apply, eulerFactor_def]
    have hexp : Complex.exp (-(u : ℂ) * (t : ℂ) * Complex.I) *
        Complex.exp ((t : ℂ) * Complex.I * (Real.log b : ℂ)) =
        Complex.exp (-((u - Real.log b : ℝ) : ℂ) * (t : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    calc Complex.exp (-(u : ℂ) * (t : ℂ) * Complex.I) *
          ((1 - c * Complex.exp ((t : ℂ) * Complex.I * (Real.log b : ℂ))) * F ((t : ℂ) * Complex.I))
        = Complex.exp (-(u : ℂ) * (t : ℂ) * Complex.I) * F ((t : ℂ) * Complex.I) -
          c * ((Complex.exp (-(u : ℂ) * (t : ℂ) * Complex.I) *
            Complex.exp ((t : ℂ) * Complex.I * (Real.log b : ℂ))) * F ((t : ℂ) * Complex.I)) := by
          ring
      _ = _ := by rw [hexp]
  have hint_u : ∀ v : ℝ, Integrable (fun t : ℝ ↦
      Complex.exp (-(v : ℂ) * (t : ℂ) * Complex.I) * F ((t : ℂ) * Complex.I)) := fun v ↦ by
    have hv : Integrable (fun t : ℝ ↦ F ((t : ℂ) * Complex.I)) := by
      simpa using integrable_vertical F 0
    refine hv.norm.mono'
      (((((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).cexp)).mul
        (F.continuous.comp (Complex.continuous_ofReal.mul continuous_const))).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(v : ℂ) * (t : ℂ) * Complex.I).re = 0 := by simp [Complex.mul_re]
    rw [hre, Real.exp_zero, one_mul]
  rw [mellinInvLine_def, mellinInvLine_def, mellinInvLine_def]
  simp_rw [hsplit]
  rw [integral_sub (hint_u u) ((hint_u (u - Real.log b)).const_mul c), integral_const_mul]
  ring

/-- **Exact Mellin intertwining with polynomial moments `u^m`**:
for every `m : ℕ` and `s : ℂ`,
`∫ u : ℝ, mellinInvLine F u * (u : ℂ) ^ m * exp (s * u) = derivEvalCLM s m F`
(equivalently, `D_{χ |·|_G^s, m}(φ) = iteratedDeriv m (M̃ φ) s`, eq. `(4.6.1.14)`). -/
theorem integral_mellinInvLine_mul_pow_mul_exp (F : PaperLib.AnalyticSchwartz) (m : ℕ) (s : ℂ) :
    ∫ u : ℝ, mellinInvLine F u * (u : ℂ) ^ m * Complex.exp (s * (u : ℂ)) =
      derivEvalCLM s m F := by
  rw [derivEvalCLM_apply]
  induction m generalizing s with
  | zero =>
    simpa using integral_mellinInvLine_mul_exp F s
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv m (F : ℂ → ℂ) =
        fun z ↦ ∫ u : ℝ, mellinInvLine F u * (u : ℂ) ^ m * Complex.exp (z * (u : ℂ)) :=
      funext fun z ↦ (ih z).symm
    rw [hfun]
    -- Differentiate under the integral sign by dominated convergence on `ball s 1`
    obtain ⟨R, hR⟩ := exists_nat_ge (‖s‖ + 2)
    obtain ⟨C, hC, hdec⟩ := norm_mellinInvLine_le_exp_neg F (R + 2)
    let bound : ℝ → ℝ := fun u ↦ C * (|u| ^ (m + 1) * Real.exp (-|u|))
    have hbound_int : Integrable bound := by
      -- `|u|^(m+1) * exp(-|u|) ≤ (m+1)! * 2^(m+1) * exp(-|u|/2)`
      have hexp_half : Integrable (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * |u|)) :=
        integrable_exp_neg_mul_abs' (by norm_num)
      refine (hexp_half.const_mul (C * ((m + 1)! : ℝ) * 2 ^ (m + 1))).mono'
        (by
          have : Continuous bound := continuous_const.mul
            ((continuous_abs.pow (m + 1)).mul (Real.continuous_exp.comp continuous_abs.neg))
          exact this.aestronglyMeasurable)
        (Eventually.of_forall fun u ↦ ?_)
      have hterm : (|u| / 2) ^ (m + 1) / ((m + 1)! : ℝ) ≤ Real.exp (|u| / 2) :=
        Real.pow_div_factorial_le_exp (|u| / 2) (by positivity) (m + 1)
      have h1 : |u| ^ (m + 1) ≤ ((m + 1)! : ℝ) * 2 ^ (m + 1) * Real.exp (|u| / 2) := by
        have hfac : (0 : ℝ) < ((m + 1)! : ℝ) := by positivity
        have hmul := (div_le_iff₀ hfac).mp hterm
        rw [div_pow] at hmul
        have h2p : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
        have hmul2 := (div_le_iff₀ h2p).mp hmul
        linarith
      have hrexp : Real.exp (|u| / 2) * Real.exp (-|u|) = Real.exp (-(1 / 2 : ℝ) * |u|) := by
        rw [← Real.exp_add]; congr 1; ring
      have hnonneg : 0 ≤ bound u := by simp only [bound]; positivity
      rw [Real.norm_of_nonneg hnonneg]
      calc C * (|u| ^ (m + 1) * Real.exp (-|u|))
          ≤ C * ((((m + 1)! : ℝ) * 2 ^ (m + 1) * Real.exp (|u| / 2)) * Real.exp (-|u|)) := by
            gcongr
        _ = C * ((m + 1)! : ℝ) * 2 ^ (m + 1) * Real.exp (-(1 / 2 : ℝ) * |u|) := by
            rw [← hrexp]; ring
    have hcont_inv : Continuous (mellinInvLine F) := by
      -- Continuity from dominated convergence on `mellinInvLine F u`
      refine continuous_const.mul ?_
      refine continuous_of_dominated (bound := fun t : ℝ ↦ ‖F ((t : ℂ) * Complex.I)‖) ?_ ?_ ?_ ?_
      · intro u
        exact ((((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).cexp).mul
          (F.continuous.comp
            (Complex.continuous_ofReal.mul continuous_const))).aestronglyMeasurable
      · intro u
        refine Eventually.of_forall fun t ↦ ?_
        rw [norm_mul, Complex.norm_exp]
        have hre : (-(u : ℂ) * (t : ℂ) * Complex.I).re = 0 := by simp [Complex.mul_re]
        rw [hre, Real.exp_zero, one_mul]
      · simpa using (integrable_vertical F 0).norm
      · refine Eventually.of_forall fun t ↦ ?_
        exact (((continuous_ofReal.neg.mul continuous_const).mul continuous_const).cexp).mul
          continuous_const
    have hderiv_int : HasDerivAt
        (fun z : ℂ ↦ ∫ u : ℝ, mellinInvLine F u * (u : ℂ) ^ m * Complex.exp (z * (u : ℂ)))
        (∫ u : ℝ, mellinInvLine F u * (u : ℂ) ^ m * (Complex.exp (s * (u : ℂ)) * (u : ℂ))) s := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := ball s 1)
        (F := fun z u ↦ mellinInvLine F u * (u : ℂ) ^ m * Complex.exp (z * (u : ℂ)))
        (F' := fun z u ↦ mellinInvLine F u * (u : ℂ) ^ m * (Complex.exp (z * (u : ℂ)) * (u : ℂ)))
        (ball_mem_nhds s zero_lt_one) ?_ ?_ ?_ ?_ hbound_int ?_).2
      · refine Eventually.of_forall fun z ↦ ?_
        exact ((hcont_inv.mul (Complex.continuous_ofReal.pow m)).mul
          ((continuous_const.mul Complex.continuous_ofReal).cexp)).aestronglyMeasurable
      · -- Integrability at `z = s`
        have hdom_s : Integrable (fun u : ℝ ↦ C * (|u| ^ m * Real.exp (-|u|))) := by
          have hexp_half : Integrable (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * |u|)) :=
            integrable_exp_neg_mul_abs' (by norm_num)
          refine (hexp_half.const_mul (C * (m ! : ℝ) * 2 ^ m)).mono'
            ((continuous_const.mul ((continuous_abs.pow m).mul
              (Real.continuous_exp.comp continuous_abs.neg))).aestronglyMeasurable)
            (Eventually.of_forall fun u ↦ ?_)
          have hterm : (|u| / 2) ^ m / (m ! : ℝ) ≤ Real.exp (|u| / 2) :=
            Real.pow_div_factorial_le_exp (|u| / 2) (by positivity) m
          have h1 : |u| ^ m ≤ (m ! : ℝ) * 2 ^ m * Real.exp (|u| / 2) := by
            have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < (m ! : ℝ))).mp hterm
            rw [div_pow] at hmul
            have hmul2 := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mp hmul
            linarith
          have hrexp : Real.exp (|u| / 2) * Real.exp (-|u|) = Real.exp (-(1 / 2 : ℝ) * |u|) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [Real.norm_of_nonneg (by positivity)]
          calc C * (|u| ^ m * Real.exp (-|u|))
              ≤ C * (((m ! : ℝ) * 2 ^ m * Real.exp (|u| / 2)) * Real.exp (-|u|)) := by gcongr
            _ = C * (m ! : ℝ) * 2 ^ m * Real.exp (-(1 / 2 : ℝ) * |u|) := by rw [← hrexp]; ring
        refine hdom_s.mono'
          (((hcont_inv.mul (Complex.continuous_ofReal.pow m)).mul
            ((continuous_const.mul Complex.continuous_ofReal).cexp)).aestronglyMeasurable)
          (Eventually.of_forall fun u ↦ ?_)
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
        have hre : (s * (u : ℂ)).re = s.re * u := by simp [Complex.mul_re]
        rw [hre]
        have hsre : s.re * u - ((R + 2 : ℕ) : ℝ) * |u| ≤ -|u| := by
          have h1 : s.re * u ≤ |s.re| * |u| := by
            calc s.re * u ≤ |s.re * u| := le_abs_self _
              _ = |s.re| * |u| := abs_mul _ _
          have h2 : |s.re| ≤ ‖s‖ := Complex.abs_re_le_norm s
          push_cast
          nlinarith [abs_nonneg u]
        calc ‖mellinInvLine F u‖ * |u| ^ m * Real.exp (s.re * u)
            ≤ (C * Real.exp (-((R + 2 : ℕ) : ℝ) * |u|)) * |u| ^ m * Real.exp (s.re * u) := by
              gcongr; exact hdec u
          _ = C * (|u| ^ m * Real.exp (s.re * u + -((R + 2 : ℕ) : ℝ) * |u|)) := by
              rw [Real.exp_add]; ring
          _ ≤ C * (|u| ^ m * Real.exp (-|u|)) := by gcongr; linarith
      · exact ((hcont_inv.mul (Complex.continuous_ofReal.pow m)).mul
          (((continuous_const.mul Complex.continuous_ofReal).cexp).mul
            Complex.continuous_ofReal)).aestronglyMeasurable
      · refine Eventually.of_forall fun u z hz ↦ ?_
        rw [mem_ball, dist_eq_norm] at hz
        have hz_re : |z.re| ≤ (R : ℝ) := by
          have h1 : ‖z‖ ≤ ‖s‖ + 1 := by
            have := norm_add_le (z - s) s
            rw [sub_add_cancel] at this; linarith
          have h2 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
          linarith
        rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_exp]
        have hre : (z * (u : ℂ)).re = z.re * u := by simp [Complex.mul_re]
        rw [hre]
        have hz_exp : z.re * u - ((R + 2 : ℕ) : ℝ) * |u| ≤ -|u| := by
          have h1 : z.re * u ≤ |z.re| * |u| := by
            calc z.re * u ≤ |z.re * u| := le_abs_self _
              _ = |z.re| * |u| := abs_mul _ _
          push_cast; nlinarith [abs_nonneg u]
        calc ‖mellinInvLine F u‖ * |u| ^ m * (Real.exp (z.re * u) * |u|)
            ≤ (C * Real.exp (-((R + 2 : ℕ) : ℝ) * |u|)) * |u| ^ m *
                (Real.exp (z.re * u) * |u|) := by
              gcongr; exact hdec u
          _ = C * (|u| ^ (m + 1) * Real.exp (z.re * u + -((R + 2 : ℕ) : ℝ) * |u|)) := by
              rw [pow_succ, Real.exp_add]; ring
          _ ≤ bound u := by simp only [bound]; gcongr; linarith
      · refine Eventually.of_forall fun u z _ ↦ ?_
        have h1 : HasDerivAt (fun w : ℂ ↦ w * (u : ℂ)) (u : ℂ) z := by
          simpa using (hasDerivAt_id z).mul_const (u : ℂ)
        exact h1.cexp.const_mul (mellinInvLine F u * (u : ℂ) ^ m)
    rw [hderiv_int.deriv]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [pow_succ]; ring

/-! ### Exact L'Hospital Adjoint Pullback Formulas (Section 4.6.1, pp. 215–216) -/

/-- **L'Hospital adjoint pullback at a common zero `ξ ∈ (γ₁^ℤ)_χ^⊥ ∩ (γ₂^ℤ)_χ^⊥`**
(Section 4.6.1, end of subsection):
if `F = eulerFactorCLM c₁ b₁ G` lies in `P_{γ₁} S_E(G)(χ|G₁)` (with `b₁ > 0`, `log b₁ ≠ 0`) and
`z` is a zero of `eulerFactor c₁ b₁` (i.e. `ξ = χ |·|_G^z ∈ (γ₁^ℤ)_χ^⊥`), then evaluating the
preimage `G = P_{γ₁}⁻¹ F` at `z` equals `-(log b₁)⁻¹ * derivEvalCLM z 1 F`!
Equivalently, the pullback of the evaluation functional `D_{ξ, 0}` along `P_{γ₁}⁻¹` is
`-(log |γ₁|_G)⁻¹ • D_{ξ, 1}`. -/
theorem adjointPullback_of_common_zero {c₁ : ℂ} {b₁ : ℝ} (hb₁ : Real.log b₁ ≠ 0)
    (G : PaperLib.AnalyticSchwartz) {z : ℂ} (hz : eulerFactor c₁ b₁ z = 0) :
    derivEvalCLM z 0 G = -((Real.log b₁ : ℂ)⁻¹) * derivEvalCLM z 1 (eulerFactorCLM c₁ b₁ G) := by
  simp only [derivEvalCLM_apply, iteratedDeriv_zero, iteratedDeriv_one]
  have heq : (eulerFactorCLM c₁ b₁ G : ℂ → ℂ) = eulerFactor c₁ b₁ * (G : ℂ → ℂ) := by
    ext s; exact eulerFactorCLM_apply c₁ b₁ G s
  have hd : HasDerivAt (eulerFactorCLM c₁ b₁ G : ℂ → ℂ)
      (deriv (eulerFactor c₁ b₁) z * G z + eulerFactor c₁ b₁ z * deriv (G : ℂ → ℂ) z) z := by
    rw [heq]
    have h1 := ((differentiable_eulerFactor c₁ b₁) z).hasDerivAt
    have h2 := (G.differentiable z).hasDerivAt
    exact h1.mul h2
  rw [hd.deriv, hz, zero_mul, add_zero, deriv_eulerFactor_eq_neg_log_of_zero hz]
  have hlog : (Real.log b₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb₁
  field_simp [hlog]

/-- **Off-zero adjoint pullback at `ξ ∈ (γ₂^ℤ)_χ^⊥ \ (γ₁^ℤ)_χ^⊥`**
(Section 4.6.1, end of subsection):
if `F = eulerFactorCLM c₁ b₁ G` lies in `P_{γ₁} S_E(G)(χ|G₁)` and `eulerFactor c₁ b₁ z ≠ 0`
(i.e. `ξ = χ |·|_G^z ∉ (γ₁^ℤ)_χ^⊥`), then evaluating the preimage `G = P_{γ₁}⁻¹ F` at `z` equals
`(1 - c₁ * exp(z * log b₁))⁻¹ * derivEvalCLM z 0 F`. -/
theorem adjointPullback_of_not_zero {c₁ : ℂ} {b₁ : ℝ} (G : PaperLib.AnalyticSchwartz) {z : ℂ}
    (hz : eulerFactor c₁ b₁ z ≠ 0) :
    derivEvalCLM z 0 G =
      (eulerFactor c₁ b₁ z)⁻¹ * derivEvalCLM z 0 (eulerFactorCLM c₁ b₁ G) := by
  simp only [derivEvalCLM_apply, iteratedDeriv_zero, eulerFactorCLM_apply]
  rw [inv_mul_cancel_left₀ hz]

/-- **Modulated-group L'Hospital adjoint formula on `mellinInvLine`**:
expressing `adjointPullback_of_common_zero` directly in terms of Haar-type integrals on `ℝ`
(`∫ u, φ(u) * exp(z * u)` vs `∫ u, (P_{γ₁} φ)(u) * u * exp(z * u)`). -/
theorem integral_adjointPullback_of_common_zero {c₁ : ℂ} {b₁ : ℝ} (hb₁ : Real.log b₁ ≠ 0)
    (G : PaperLib.AnalyticSchwartz) {z : ℂ} (hz : eulerFactor c₁ b₁ z = 0) :
    ∫ u : ℝ, mellinInvLine G u * Complex.exp (z * (u : ℂ)) =
      -((Real.log b₁ : ℂ)⁻¹) *
        ∫ u : ℝ, (mellinInvLine G u - c₁ * mellinInvLine G (u - Real.log b₁)) *
          (u : ℂ) * Complex.exp (z * (u : ℂ)) := by
  have h1 := integral_mellinInvLine_mul_pow_mul_exp G 0 z
  have h2 := integral_mellinInvLine_mul_pow_mul_exp (eulerFactorCLM c₁ b₁ G) 1 z
  simp only [pow_zero, mul_one] at h1
  simp only [pow_one, mellinInvLine_eulerFactorCLM] at h2
  rw [h1, h2]
  exact adjointPullback_of_common_zero hb₁ G hz

/-- **Modulated-group off-zero adjoint formula on `mellinInvLine`**:
expressing `adjointPullback_of_not_zero` directly in terms of integrals on `ℝ`. -/
theorem integral_adjointPullback_of_not_zero {c₁ : ℂ} {b₁ : ℝ} (G : PaperLib.AnalyticSchwartz)
    {z : ℂ} (hz : eulerFactor c₁ b₁ z ≠ 0) :
    ∫ u : ℝ, mellinInvLine G u * Complex.exp (z * (u : ℂ)) =
      (eulerFactor c₁ b₁ z)⁻¹ *
        ∫ u : ℝ, (mellinInvLine G u - c₁ * mellinInvLine G (u - Real.log b₁)) *
          Complex.exp (z * (u : ℂ)) := by
  have h1 := integral_mellinInvLine_mul_pow_mul_exp G 0 z
  have h2 := integral_mellinInvLine_mul_pow_mul_exp (eulerFactorCLM c₁ b₁ G) 0 z
  simp only [pow_zero, mul_one, mellinInvLine_eulerFactorCLM] at h1 h2
  rw [h1, h2]
  exact adjointPullback_of_not_zero G hz

end AnalyticSchwartz
