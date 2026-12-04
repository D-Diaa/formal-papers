module

public import PaperLib.Dynamics.Teichmuller.ThurstonWeilPetersson
public import TauCeti.Analysis.Complex.UpperHalfPlane.SmulDeriv

import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation

/-!
# Fuchsian and Kleinian Automorphic Forms, Poincaré Density, and Kodaira--Serre Pairing

This module develops general weight-$(2k, 2\ell)$ Fuchsian automorphic forms on the upper
half-plane $\mathbb{H}$, their algebraic closure and submodule structure, the hyperbolic
Poincaré metric density, the Kodaira--Serre pairing with harmonic Beltrami duality, and
Kleinian automorphic forms on invariant planar domains with holomorphic equivariant pullbacks
under standard Lean axioms (`namespace Fuchsian`):

1. **General weight-$(2k, 2\ell)$ Fuchsian automorphic forms**: `Fuchsian.IsAutomorphicForm`,
   bridges to weight-$4$ quadratic differentials (`Fuchsian.isAutomorphicForm_two_zero_iff`) and
   $(-1, 1)$ Beltrami differentials (`Fuchsian.IsBeltramiDiff`,
   `Fuchsian.isBeltramiDiff_harmonicBeltrami`), ring/conjugate/submodule closure, and
   `Fuchsian.automorphicFormSubmodule`.
2. **Hyperbolic metric density and Kodaira--Serre duality**: `Fuchsian.poincareDensity`
   (a nowhere-vanishing weight-$(1, 1)$ form for all of $\mathrm{PSL}_2(\mathbb{R})$),
   `Fuchsian.kodairaSerrePointwise`, `Fuchsian.euclidAreaFactor`, the $\Gamma$-invariance law
   `Fuchsian.kodairaSerrePairing_smul_domain`, and the exact bridge
   `Fuchsian.kodairaSerrePairing_harmonicBeltrami_eq_weilPeterssonPairing` to
   `Fuchsian.weilPeterssonPairing`.
3. **Kleinian automorphic forms and equivariant pullbacks**: `Fuchsian.Kleinian.IsAutomorphicForm`,
   `Fuchsian.Kleinian.automorphicFormSubmodule`, `Fuchsian.Kleinian.uhpDeriv`,
   `Fuchsian.Kleinian.uhpPullback`, and pullback theorems along holomorphic equivariant maps
   $\mathbb{H} \to \Omega \subseteq \mathbb{C}$ (`Fuchsian.Kleinian.isAutomorphicForm_uhpPullback`,
   `Fuchsian.Kleinian.isAutomorphicForm_uhpPullback_nat`), together with explicit non-vacuity
   witnesses.

## Main declarations

* `Fuchsian.IsAutomorphicForm`, `Fuchsian.isAutomorphicForm_def`,
  `Fuchsian.isAutomorphicForm_iff`, `Fuchsian.isAutomorphicForm_two_zero_iff`,
  `Fuchsian.IsBeltramiDiff`, `Fuchsian.isBeltramiDiff_def`, `Fuchsian.isBeltramiDiff_iff`,
  `Fuchsian.isBeltramiDiff_harmonicBeltrami`, `Fuchsian.automorphicFormSubmodule`,
  `Fuchsian.mem_automorphicFormSubmodule`.
* `Fuchsian.poincareDensity`, `Fuchsian.poincareDensity_def`, `Fuchsian.poincareDensity_pos`,
  `Fuchsian.poincareDensity_ne_zero`, `Fuchsian.poincareDensity_smul`,
  `Fuchsian.isAutomorphicForm_poincareDensity`.
* `Fuchsian.kodairaSerrePointwise`, `Fuchsian.kodairaSerrePointwise_def`,
  `Fuchsian.kodairaSerrePointwise_apply`, `Fuchsian.euclidAreaFactor`,
  `Fuchsian.euclidAreaFactor_def`, `Fuchsian.kodairaSerrePointwise_smul`,
  `Fuchsian.kodairaSerrePointwise_harmonicBeltrami_eq`,
  `Fuchsian.kodairaSerrePointwise_harmonicBeltrami_div_poincareDensity`,
  `Fuchsian.kodairaSerrePointwise_harmonicBeltrami_mul_poincareDensity`,
  `Fuchsian.kodairaSerrePairing`, `Fuchsian.kodairaSerrePairing_def`,
  `Fuchsian.kodairaSerrePairing_smul_domain`,
  `Fuchsian.kodairaSerrePairing_harmonicBeltrami_eq_weilPeterssonPairing`.
* `Fuchsian.Kleinian.IsAutomorphicForm`, `Fuchsian.Kleinian.isAutomorphicForm_def`,
  `Fuchsian.Kleinian.isAutomorphicForm_iff`, `Fuchsian.Kleinian.automorphicFormSubmodule`,
  `Fuchsian.Kleinian.uhpDeriv`, `Fuchsian.Kleinian.uhpPullback`,
  `Fuchsian.Kleinian.uhpDeriv_equivariant_chain`,
  `Fuchsian.Kleinian.isAutomorphicForm_uhpPullback`,
  `Fuchsian.Kleinian.isAutomorphicForm_uhpPullback_nat`,
  `Fuchsian.isAutomorphicForm_const_zpowers_upperRightHom`,
  `Fuchsian.Kleinian.isAutomorphicForm_const_translation`.
-/

public section

noncomputable section

open MeasureTheory Set UpperHalfPlane Filter
open scoped MatrixGroups Pointwise UpperHalfPlane Topology

namespace Fuchsian

open Matrix.ProjectiveSpecialLinearGroup (smulDeriv smulDeriv_ne_zero upperRightHom)

/-! ### 1. General Weight-$(2k, 2\ell)$ Fuchsian Automorphic Forms on $\mathbb{H}$ -/

section WeightForms

/-- **Automorphic form of weight $(2k, 2\ell)$** for a subgroup $\Gamma \le
\mathrm{PSL}_2(\mathbb{R})$: a function $\varphi : \mathbb{H} \to \mathbb{C}$ satisfying
$\varphi(\gamma \cdot z)\, (\gamma'(z))^k\, (\overline{\gamma'(z)})^\ell = \varphi(z)$ for all
$\gamma \in \Gamma$ and $z \in \mathbb{H}$. -/
def IsAutomorphicForm (Γ : Subgroup PSL(2, ℝ)) (k l : ℤ) (φ : ℍ → ℂ) : Prop :=
  ∀ γ ∈ Γ, ∀ z : ℍ,
    φ (γ • z) * (automorphicFactor2 γ z) ^ k * (star (automorphicFactor2 γ z)) ^ l = φ z

/-- Definitional unfolding of `Fuchsian.IsAutomorphicForm`. -/
theorem isAutomorphicForm_def (Γ : Subgroup PSL(2, ℝ)) (k l : ℤ) (φ : ℍ → ℂ) :
    IsAutomorphicForm Γ k l φ =
      (∀ γ ∈ Γ, ∀ z : ℍ,
        φ (γ • z) * (automorphicFactor2 γ z) ^ k * (star (automorphicFactor2 γ z)) ^ l = φ z) :=
  by rfl

/-- Characterization of `Fuchsian.IsAutomorphicForm`. -/
@[simp, grind =]
theorem isAutomorphicForm_iff {Γ : Subgroup PSL(2, ℝ)} {k l : ℤ} {φ : ℍ → ℂ} :
    IsAutomorphicForm Γ k l φ ↔
      ∀ γ ∈ Γ, ∀ z : ℍ,
        φ (γ • z) * (automorphicFactor2 γ z) ^ k * (star (automorphicFactor2 γ z)) ^ l = φ z :=
  by rfl

/-- Weight-$(4, 0)$ automorphic forms coincide with `Fuchsian.IsAutomorphicQuadDiff4`. -/
theorem isAutomorphicForm_two_zero_iff (Γ : Subgroup PSL(2, ℝ)) (φ : ℍ → ℂ) :
    IsAutomorphicForm Γ 2 0 φ ↔ IsAutomorphicQuadDiff4 Γ φ := by
  simp only [isAutomorphicForm_iff, isAutomorphicQuadDiff4_iff, zpow_zero, mul_one]
  norm_cast

/-- **Beltrami differential** for $\Gamma \le \mathrm{PSL}_2(\mathbb{R})$: an automorphic form of
weight $(-2, 2)$, i.e., $(k, \ell) = (-1, 1)$. -/
def IsBeltramiDiff (Γ : Subgroup PSL(2, ℝ)) (μ : ℍ → ℂ) : Prop :=
  IsAutomorphicForm Γ (-1) 1 μ

/-- Definitional unfolding of `Fuchsian.IsBeltramiDiff`. -/
theorem isBeltramiDiff_def (Γ : Subgroup PSL(2, ℝ)) (μ : ℍ → ℂ) :
    IsBeltramiDiff Γ μ = IsAutomorphicForm Γ (-1) 1 μ := by rfl

/-- Characterization of `Fuchsian.IsBeltramiDiff`:
$\mu(\gamma \cdot z)\, \overline{\gamma'(z)} / \gamma'(z) = \mu(z)$. -/
@[simp, grind =]
theorem isBeltramiDiff_iff {Γ : Subgroup PSL(2, ℝ)} {μ : ℍ → ℂ} :
    IsBeltramiDiff Γ μ ↔
      ∀ γ ∈ Γ, ∀ z : ℍ,
        μ (γ • z) * (star (automorphicFactor2 γ z) / automorphicFactor2 γ z) = μ z := by
  rw [isBeltramiDiff_def, isAutomorphicForm_iff]
  constructor <;> intro h γ hγ z
  · have hz := h γ hγ z
    rwa [zpow_neg_one, zpow_one, mul_assoc, mul_comm (automorphicFactor2 γ z)⁻¹,
      ← div_eq_mul_inv] at hz
  · have hz := h γ hγ z
    rwa [zpow_neg_one, zpow_one, mul_assoc, mul_comm (automorphicFactor2 γ z)⁻¹,
      ← div_eq_mul_inv]

/-- Harmonic Beltrami differentials attached to weight-$4$ automorphic quadratic differentials are
Beltrami differentials for $\Gamma$. -/
theorem isBeltramiDiff_harmonicBeltrami {Γ : Subgroup PSL(2, ℝ)} {ψ : ℍ → ℂ}
    (hψ : IsAutomorphicQuadDiff4 Γ ψ) : IsBeltramiDiff Γ (harmonicBeltrami ψ) := by
  rw [isBeltramiDiff_iff]
  intro γ hγ z
  exact harmonicBeltrami_smul hψ hγ z

/-- Restriction to a subgroup preserves the automorphic transformation law. -/
theorem IsAutomorphicForm.mono {Γ₁ Γ₂ : Subgroup PSL(2, ℝ)} (hΓ : Γ₁ ≤ Γ₂)
    {k l : ℤ} {φ : ℍ → ℂ} (hφ : IsAutomorphicForm Γ₂ k l φ) :
    IsAutomorphicForm Γ₁ k l φ :=
  fun γ hγ z ↦ hφ γ (hΓ hγ) z

/-- The zero function is an automorphic form of every weight $(2k, 2\ell)$. -/
theorem isAutomorphicForm_zero (Γ : Subgroup PSL(2, ℝ)) (k l : ℤ) :
    IsAutomorphicForm Γ k l 0 := by
  intro γ _ z
  simp

/-- Sum of two automorphic forms of equal weight. -/
theorem IsAutomorphicForm.add {Γ : Subgroup PSL(2, ℝ)} {k l : ℤ} {φ₁ φ₂ : ℍ → ℂ}
    (h₁ : IsAutomorphicForm Γ k l φ₁) (h₂ : IsAutomorphicForm Γ k l φ₂) :
    IsAutomorphicForm Γ k l (φ₁ + φ₂) := by
  intro γ hγ z
  simp only [Pi.add_apply]
  calc
    (φ₁ (γ • z) + φ₂ (γ • z)) * automorphicFactor2 γ z ^ k *
          star (automorphicFactor2 γ z) ^ l
        = φ₁ (γ • z) * automorphicFactor2 γ z ^ k * star (automorphicFactor2 γ z) ^ l +
            φ₂ (γ • z) * automorphicFactor2 γ z ^ k * star (automorphicFactor2 γ z) ^ l := by
            ring
    _ = φ₁ z + φ₂ z := by rw [h₁ γ hγ z, h₂ γ hγ z]

/-- Negation of an automorphic form preserves its weight. -/
theorem IsAutomorphicForm.neg {Γ : Subgroup PSL(2, ℝ)} {k l : ℤ} {φ : ℍ → ℂ}
    (hφ : IsAutomorphicForm Γ k l φ) : IsAutomorphicForm Γ k l (-φ) := by
  intro γ hγ z
  simp only [Pi.neg_apply, neg_mul]
  rw [hφ γ hγ z]

/-- Difference of two automorphic forms of equal weight. -/
theorem IsAutomorphicForm.sub {Γ : Subgroup PSL(2, ℝ)} {k l : ℤ} {φ₁ φ₂ : ℍ → ℂ}
    (h₁ : IsAutomorphicForm Γ k l φ₁) (h₂ : IsAutomorphicForm Γ k l φ₂) :
    IsAutomorphicForm Γ k l (φ₁ - φ₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Constant scalar multiples preserve automorphic weights. -/
theorem IsAutomorphicForm.smul {Γ : Subgroup PSL(2, ℝ)} {k l : ℤ} {φ : ℍ → ℂ}
    (c : ℂ) (hφ : IsAutomorphicForm Γ k l φ) : IsAutomorphicForm Γ k l (c • φ) := by
  intro γ hγ z
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [← mul_assoc (φ (γ • z)), hφ γ hγ z]

/-- Multiplying a weight-$(2k, 2\ell)$ form by a $\Gamma$-invariant function preserves the weight.
-/
theorem IsAutomorphicForm.smul_invariant {Γ : Subgroup PSL(2, ℝ)} {k l : ℤ} {f φ : ℍ → ℂ}
    (hf : IsAutomorphicForm Γ 0 0 f) (hφ : IsAutomorphicForm Γ k l φ) :
    IsAutomorphicForm Γ k l (f • φ) := by
  intro γ hγ z
  have hfz : f (γ • z) = f z := by simpa only [zpow_zero, mul_one] using hf γ hγ z
  simp only [smul_eq_mul, Pi.mul_apply, hfz]
  calc
    f z * φ (γ • z) * automorphicFactor2 γ z ^ k * star (automorphicFactor2 γ z) ^ l
        = f z * (φ (γ • z) * automorphicFactor2 γ z ^ k *
            star (automorphicFactor2 γ z) ^ l) := by ring
    _ = f z * φ z := by rw [hφ γ hγ z]

/-- Complex conjugation swaps the holomorphic and antiholomorphic weights $(k, \ell) \mapsto
(\ell, k)$. -/
theorem IsAutomorphicForm.star {Γ : Subgroup PSL(2, ℝ)} {k l : ℤ} {φ : ℍ → ℂ}
    (hφ : IsAutomorphicForm Γ k l φ) :
    IsAutomorphicForm Γ l k (fun z ↦ star (φ z)) := by
  intro γ hγ z
  have hconj := congrArg Star.star (hφ γ hγ z)
  simp only [star_mul, star_zpow₀, star_star] at hconj
  calc
    Star.star (φ (γ • z)) * automorphicFactor2 γ z ^ l *
          Star.star (automorphicFactor2 γ z) ^ k
        = (Star.star (automorphicFactor2 γ z) ^ k * automorphicFactor2 γ z ^ l) *
            Star.star (φ (γ • z)) := by ring
    _ = Star.star (φ z) := by rw [← hconj]; ring

/-- Product of automorphic forms adds their weights: $(k_1, \ell_1) + (k_2, \ell_2)$. -/
theorem IsAutomorphicForm.mul {Γ : Subgroup PSL(2, ℝ)} {k₁ l₁ k₂ l₂ : ℤ} {φ₁ φ₂ : ℍ → ℂ}
    (h₁ : IsAutomorphicForm Γ k₁ l₁ φ₁) (h₂ : IsAutomorphicForm Γ k₂ l₂ φ₂) :
    IsAutomorphicForm Γ (k₁ + k₂) (l₁ + l₂) (φ₁ * φ₂) := by
  intro γ hγ z
  have hJ : automorphicFactor2 γ z ≠ 0 := smulDeriv_ne_zero γ z
  have hJs : Star.star (automorphicFactor2 γ z) ≠ 0 := star_ne_zero.mpr hJ
  simp only [Pi.mul_apply, zpow_add₀ hJ, zpow_add₀ hJs]
  calc
    φ₁ (γ • z) * φ₂ (γ • z) *
        (automorphicFactor2 γ z ^ k₁ * automorphicFactor2 γ z ^ k₂) *
        (Star.star (automorphicFactor2 γ z) ^ l₁ * Star.star (automorphicFactor2 γ z) ^ l₂)
        = (φ₁ (γ • z) * automorphicFactor2 γ z ^ k₁ *
              Star.star (automorphicFactor2 γ z) ^ l₁) *
            (φ₂ (γ • z) * automorphicFactor2 γ z ^ k₂ *
              Star.star (automorphicFactor2 γ z) ^ l₂) := by ring
    _ = φ₁ z * φ₂ z := by rw [h₁ γ hγ z, h₂ γ hγ z]

/-- Reciprocal of a nowhere-vanishing automorphic form negates its weights. -/
theorem IsAutomorphicForm.inv {Γ : Subgroup PSL(2, ℝ)} {k l : ℤ} {φ : ℍ → ℂ}
    (hφ : IsAutomorphicForm Γ k l φ) (hnz : ∀ z : ℍ, φ z ≠ 0) :
    IsAutomorphicForm Γ (-k) (-l) φ⁻¹ := by
  intro γ hγ z
  have hJ : automorphicFactor2 γ z ≠ 0 := smulDeriv_ne_zero γ z
  have hJs : Star.star (automorphicFactor2 γ z) ≠ 0 := star_ne_zero.mpr hJ
  have hJk : automorphicFactor2 γ z ^ k ≠ 0 := zpow_ne_zero k hJ
  have hJsl : Star.star (automorphicFactor2 γ z) ^ l ≠ 0 := zpow_ne_zero l hJs
  simp only [Pi.inv_apply, zpow_neg]
  calc
    (φ (γ • z))⁻¹ * (automorphicFactor2 γ z ^ k)⁻¹ *
          (Star.star (automorphicFactor2 γ z) ^ l)⁻¹
        = (φ (γ • z) * automorphicFactor2 γ z ^ k *
              Star.star (automorphicFactor2 γ z) ^ l)⁻¹ := by
            field_simp [hnz (γ • z), hJk, hJsl]
    _ = (φ z)⁻¹ := by rw [hφ γ hγ z]

/-- Quotient of automorphic forms with nowhere-vanishing denominator subtracts their weights. -/
theorem IsAutomorphicForm.div {Γ : Subgroup PSL(2, ℝ)} {k₁ l₁ k₂ l₂ : ℤ} {φ₁ φ₂ : ℍ → ℂ}
    (h₁ : IsAutomorphicForm Γ k₁ l₁ φ₁) (h₂ : IsAutomorphicForm Γ k₂ l₂ φ₂)
    (hnz : ∀ z : ℍ, φ₂ z ≠ 0) :
    IsAutomorphicForm Γ (k₁ - k₂) (l₁ - l₂) (φ₁ / φ₂) := by
  have h := h₁.mul (h₂.inv hnz)
  simpa only [div_eq_mul_inv, sub_eq_add_neg] using h

/-- Complex vector space of weight-$(2k, 2\ell)$ automorphic forms for $\Gamma \le
\mathrm{PSL}_2(\mathbb{R})$. -/
def automorphicFormSubmodule (Γ : Subgroup PSL(2, ℝ)) (k l : ℤ) : Submodule ℂ (ℍ → ℂ) where
  carrier := {φ | IsAutomorphicForm Γ k l φ}
  zero_mem' := isAutomorphicForm_zero Γ k l
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ hφ := hφ.smul c

/-- Membership characterization for `Fuchsian.automorphicFormSubmodule`. -/
@[simp, grind =]
theorem mem_automorphicFormSubmodule (Γ : Subgroup PSL(2, ℝ)) (k l : ℤ) (φ : ℍ → ℂ) :
    φ ∈ automorphicFormSubmodule Γ k l ↔ IsAutomorphicForm Γ k l φ := by rfl

end WeightForms

/-! ### 2. Poincaré Density, Kodaira--Serre Pairing, and Harmonic Beltrami Duality -/

section PoincareAndKodairaSerre

/-- **Hyperbolic Poincaré metric density** $\rho_{\mathbb{H}}(z) = (\mathrm{Im}\,z)^{-2}$ on
$\mathbb{H}$, corresponding to the hyperbolic metric $\rho_{\mathbb{H}}(z)\,|dz|^2$. -/
def poincareDensity (z : ℍ) : ℝ := (z.im)⁻¹ ^ 2

/-- Definitional unfolding of `Fuchsian.poincareDensity`. -/
theorem poincareDensity_def (z : ℍ) : poincareDensity z = (z.im)⁻¹ ^ 2 := by rfl

/-- Strict positivity of `Fuchsian.poincareDensity`. -/
theorem poincareDensity_pos (z : ℍ) : 0 < poincareDensity z := by
  rw [poincareDensity_def]
  exact sq_pos_of_pos (inv_pos.mpr z.im_pos)

/-- Nonvanishing of `Fuchsian.poincareDensity`. -/
theorem poincareDensity_ne_zero (z : ℍ) : poincareDensity z ≠ 0 :=
  (poincareDensity_pos z).ne'

/-- Transformation law of the Poincaré metric density under $\mathrm{PSL}_2(\mathbb{R})$:
$\rho_{\mathbb{H}}(\gamma \cdot z)\, |\gamma'(z)|^2 = \rho_{\mathbb{H}}(z)$. -/
theorem poincareDensity_smul (γ : PSL(2, ℝ)) (z : ℍ) :
    poincareDensity (γ • z) * ‖automorphicFactor2 γ z‖ ^ 2 = poincareDensity z := by
  have him : (γ • z).im = ‖automorphicFactor2 γ z‖ * z.im :=
    ((eq_div_iff z.im_pos.ne').mp (norm_automorphicFactor2 γ z)).symm
  have hJ : ‖automorphicFactor2 γ z‖ ≠ 0 := norm_ne_zero_iff.mpr (smulDeriv_ne_zero γ z)
  rw [poincareDensity_def, poincareDensity_def, him]
  field_simp [hJ, z.im_pos.ne']

/-- The Poincaré metric density is a weight-$(2, 2)$ automorphic form (i.e., $(k, \ell) = (1, 1)$)
for every subgroup $\Gamma \le \mathrm{PSL}_2(\mathbb{R})$. -/
theorem isAutomorphicForm_poincareDensity (Γ : Subgroup PSL(2, ℝ)) :
    IsAutomorphicForm Γ 1 1 (fun z ↦ (poincareDensity z : ℂ)) := by
  intro γ _ z
  have hsq : (automorphicFactor2 γ z) ^ (1 : ℤ) * (star (automorphicFactor2 γ z)) ^ (1 : ℤ) =
      ((‖automorphicFactor2 γ z‖ ^ 2 : ℝ) : ℂ) := by
    rw [zpow_one, zpow_one, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [mul_assoc, hsq, ← Complex.ofReal_mul, poincareDensity_smul]

/-- **Pointwise Kodaira--Serre pairing** $\mu(z)\, q(z)$ of a Beltrami differential $\mu$ and a
quadratic differential $q$ at $z \in \mathbb{H}$. -/
def kodairaSerrePointwise (μ q : ℍ → ℂ) (z : ℍ) : ℂ := μ z * q z

/-- Function-level unfolding of `Fuchsian.kodairaSerrePointwise`. -/
theorem kodairaSerrePointwise_def (μ q : ℍ → ℂ) :
    kodairaSerrePointwise μ q = fun z ↦ μ z * q z := by rfl

/-- Pointwise evaluation of `Fuchsian.kodairaSerrePointwise`. -/
@[simp, grind =]
theorem kodairaSerrePointwise_apply (μ q : ℍ → ℂ) (z : ℍ) :
    kodairaSerrePointwise μ q z = μ z * q z := by rfl

/-- **Euclidean area pullback factor** $|\gamma'(z)|^2$ for $\gamma \in \mathrm{PSL}_2(\mathbb{R})$
at $z \in \mathbb{H}$. -/
def euclidAreaFactor (γ : PSL(2, ℝ)) (z : ℍ) : ℝ := ‖automorphicFactor2 γ z‖ ^ 2

/-- Definitional unfolding of `Fuchsian.euclidAreaFactor`. -/
theorem euclidAreaFactor_def (γ : PSL(2, ℝ)) (z : ℍ) :
    euclidAreaFactor γ z = ‖automorphicFactor2 γ z‖ ^ 2 := by rfl

/-- Strict positivity of `Fuchsian.euclidAreaFactor`. -/
theorem euclidAreaFactor_pos (γ : PSL(2, ℝ)) (z : ℍ) : 0 < euclidAreaFactor γ z := by
  rw [euclidAreaFactor_def]
  exact sq_pos_of_pos (norm_pos_iff.mpr (smulDeriv_ne_zero γ z))

/-- Complex decomposition `euclidAreaFactor γ z = automorphicFactor2 γ z * star (automorphicFactor2
γ z)`. -/
theorem euclidAreaFactor_coe_eq_mul_star (γ : PSL(2, ℝ)) (z : ℍ) :
    (euclidAreaFactor γ z : ℂ) = automorphicFactor2 γ z * star (automorphicFactor2 γ z) := by
  rw [euclidAreaFactor_def, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Imaginary-part scaling identity `euclidAreaFactor γ z * z.im ^ 2 = (γ • z).im ^ 2`. -/
theorem euclidAreaFactor_mul_im_sq (γ : PSL(2, ℝ)) (z : ℍ) :
    euclidAreaFactor γ z * z.im ^ 2 = (γ • z).im ^ 2 := by
  have him : (γ • z).im = ‖automorphicFactor2 γ z‖ * z.im :=
    ((eq_div_iff z.im_pos.ne').mp (norm_automorphicFactor2 γ z)).symm
  rw [euclidAreaFactor_def, him, mul_pow]

/-- **Pointwise Kodaira--Serre transformation law**: for a Beltrami differential $\mu$ and a
weight-$4$ quadratic differential $q$ for $\Gamma$, $\mu(\gamma \cdot z)\, q(\gamma \cdot z)\,
|\gamma'(z)|^2 = \mu(z)\, q(z)$. -/
theorem kodairaSerrePointwise_smul {Γ : Subgroup PSL(2, ℝ)} {μ q : ℍ → ℂ}
    (hμ : IsBeltramiDiff Γ μ) (hq : IsAutomorphicQuadDiff4 Γ q)
    {γ : PSL(2, ℝ)} (hγ : γ ∈ Γ) (z : ℍ) :
    kodairaSerrePointwise μ q (γ • z) * (euclidAreaFactor γ z : ℂ) =
      kodairaSerrePointwise μ q z := by
  have h11 : IsAutomorphicForm Γ 1 1 (μ * q) := by
    have hμ' : IsAutomorphicForm Γ (-1) 1 μ := by rwa [← isBeltramiDiff_def]
    have hq' : IsAutomorphicForm Γ 2 0 q := (isAutomorphicForm_two_zero_iff Γ q).mpr hq
    simpa only [show (-1 : ℤ) + 2 = 1 by norm_num, add_zero] using hμ'.mul hq'
  have hev := h11 γ hγ z
  simp only [Pi.mul_apply, zpow_one] at hev
  rw [kodairaSerrePointwise_apply, kodairaSerrePointwise_apply, euclidAreaFactor_coe_eq_mul_star,
    ← mul_assoc, hev]

/-- Hyperbolic measure density invariance: `kodairaSerrePointwise μ q (γ • z) * (γ • z).im ^ 2 =
kodairaSerrePointwise μ q z * z.im ^ 2`. -/
theorem kodairaSerrePointwise_mul_im_sq_smul {Γ : Subgroup PSL(2, ℝ)} {μ q : ℍ → ℂ}
    (hμ : IsBeltramiDiff Γ μ) (hq : IsAutomorphicQuadDiff4 Γ q)
    {γ : PSL(2, ℝ)} (hγ : γ ∈ Γ) (z : ℍ) :
    kodairaSerrePointwise μ q (γ • z) * (γ • z).im ^ 2 =
      kodairaSerrePointwise μ q z * (z.im : ℂ) ^ 2 := by
  have harea : ((γ • z).im : ℂ) ^ 2 = (euclidAreaFactor γ z : ℂ) * (z.im : ℂ) ^ 2 := by
    exact_mod_cast (euclidAreaFactor_mul_im_sq γ z).symm
  rw [harea, ← mul_assoc, kodairaSerrePointwise_smul hμ hq hγ z]

/-- Bridge between `kodairaSerrePointwise` on `harmonicBeltrami ψ` and `weilPeterssonPointwise`:
$\mu_{\mathrm{harm}}(\psi)(z)\, \varphi(z)\, (\mathrm{Im}\,z)^2 =
\langle \varphi, \psi \rangle_{\mathrm{WP}, z}$. -/
theorem kodairaSerrePointwise_harmonicBeltrami_eq (φ ψ : ℍ → ℂ) (z : ℍ) :
    kodairaSerrePointwise (harmonicBeltrami ψ) φ z * (z.im : ℂ) ^ 2 =
      weilPeterssonPointwise φ ψ z := by
  rw [kodairaSerrePointwise_apply, mul_comm (harmonicBeltrami ψ z), harmonicBeltrami_duality]

/-- Bridge expressing `weilPeterssonPointwise` via `kodairaSerrePointwise` divided by
`poincareDensity`: $\mu_{\mathrm{harm}}(\psi)(z)\,\varphi(z) / \rho_{\mathbb{H}}(z) =
\langle \varphi, \psi \rangle_{\mathrm{WP}, z}$. -/
theorem kodairaSerrePointwise_harmonicBeltrami_div_poincareDensity (φ ψ : ℍ → ℂ) (z : ℍ) :
    kodairaSerrePointwise (harmonicBeltrami ψ) φ z / (poincareDensity z : ℂ) =
      weilPeterssonPointwise φ ψ z := by
  have him : (poincareDensity z : ℂ) = ((z.im : ℂ) ^ 2)⁻¹ := by
    rw [poincareDensity_def]
    push_cast
    rw [inv_pow]
  rw [him, div_inv_eq_mul, kodairaSerrePointwise_harmonicBeltrami_eq]

/-- Dual contraction identity $\mu_{\mathrm{harm}}(\psi)(z)\,\varphi(z)\,\rho_{\mathbb{H}}(z) =
\varphi(z)\,\overline{\psi(z)}$. -/
theorem kodairaSerrePointwise_harmonicBeltrami_mul_poincareDensity (φ ψ : ℍ → ℂ) (z : ℍ) :
    kodairaSerrePointwise (harmonicBeltrami ψ) φ z * (poincareDensity z : ℂ) =
      φ z * star (ψ z) := by
  have hz_ne : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_pos.ne'
  rw [kodairaSerrePointwise_apply, harmonicBeltrami_def, poincareDensity_def]
  push_cast
  field_simp [hz_ne]

/-- **Kodaira--Serre integral pairing** $\int_D \mu(z)\, q(z)\, dx\, dy =
\int_D \mu(z)\, q(z)\, (\mathrm{Im}\,z)^2\, d\mathrm{vol}_{\mathbb{H}}(z)$ over $D \subseteq
\mathbb{H}$. -/
def kodairaSerrePairing (D : Set ℍ) (μ q : ℍ → ℂ) : ℂ :=
  ∫ z in D, kodairaSerrePointwise μ q z * (z.im : ℂ) ^ 2 ∂(volume : Measure ℍ)

/-- Definitional unfolding of `Fuchsian.kodairaSerrePairing`. -/
theorem kodairaSerrePairing_def (D : Set ℍ) (μ q : ℍ → ℂ) :
    kodairaSerrePairing D μ q =
      ∫ z in D, kodairaSerrePointwise μ q z * (z.im : ℂ) ^ 2 ∂(volume : Measure ℍ) := by rfl

/-- **Fundamental-domain invariance of `kodairaSerrePairing`** under $\gamma \in \Gamma$ for
`IsBeltramiDiff Γ μ` and `IsAutomorphicQuadDiff4 Γ q`. -/
theorem kodairaSerrePairing_smul_domain {Γ : Subgroup PSL(2, ℝ)} {μ q : ℍ → ℂ}
    (hμ : IsBeltramiDiff Γ μ) (hq : IsAutomorphicQuadDiff4 Γ q)
    {γ : PSL(2, ℝ)} (hγ : γ ∈ Γ) (D : Set ℍ) :
    kodairaSerrePairing (γ • D) μ q = kodairaSerrePairing D μ q := by
  have hemb : MeasurableEmbedding (fun z : ℍ ↦ γ • z) :=
    (Homeomorph.smul γ).measurableEmbedding
  have hmp : MeasurePreserving (fun z : ℍ ↦ γ • z) (volume : Measure ℍ)
      (volume : Measure ℍ) :=
    measurePreserving_smul γ (volume : Measure ℍ)
  rw [kodairaSerrePairing_def, ← Set.image_smul, hmp.setIntegral_image_emb hemb]
  simp_rw [kodairaSerrePointwise_mul_im_sq_smul hμ hq hγ, kodairaSerrePairing_def]

/-- **Kodaira--Serre / Weil--Petersson duality theorem**: pairing `harmonicBeltrami ψ` against `φ`
under `kodairaSerrePairing` equals `weilPeterssonPairing D φ ψ`. -/
theorem kodairaSerrePairing_harmonicBeltrami_eq_weilPeterssonPairing
    (D : Set ℍ) (φ ψ : ℍ → ℂ) :
    kodairaSerrePairing D (harmonicBeltrami ψ) φ = weilPeterssonPairing D φ ψ := by
  rw [kodairaSerrePairing_def, weilPeterssonPairing_def]
  simp_rw [kodairaSerrePointwise_harmonicBeltrami_eq]

end PoincareAndKodairaSerre

/-! ### 3. Planar/Kleinian Automorphic Forms and Equivariant Covering Pullbacks -/

namespace Kleinian

/-- **Kleinian automorphic form of weight $(2k, 2\ell)$** on a planar domain $\Omega \subseteq
\mathbb{C}$ for a family of maps $G \subseteq (\mathbb{C} \to \mathbb{C})$:
$\varphi(\sigma(w))\, (\sigma'(w))^k\, (\overline{\sigma'(w)})^\ell = \varphi(w)$ for all
$\sigma \in G$ and $w \in \Omega$. -/
def IsAutomorphicForm (Ω : Set ℂ) (G : Set (ℂ → ℂ)) (k l : ℤ) (φ : ℂ → ℂ) : Prop :=
  ∀ σ ∈ G, ∀ w ∈ Ω, φ (σ w) * deriv σ w ^ k * star (deriv σ w) ^ l = φ w

/-- Definitional unfolding of `Fuchsian.Kleinian.IsAutomorphicForm`. -/
theorem isAutomorphicForm_def (Ω : Set ℂ) (G : Set (ℂ → ℂ)) (k l : ℤ) (φ : ℂ → ℂ) :
    IsAutomorphicForm Ω G k l φ =
      (∀ σ ∈ G, ∀ w ∈ Ω, φ (σ w) * deriv σ w ^ k * star (deriv σ w) ^ l = φ w) := by rfl

/-- Characterization of `Fuchsian.Kleinian.IsAutomorphicForm`. -/
@[simp, grind =]
theorem isAutomorphicForm_iff {Ω : Set ℂ} {G : Set (ℂ → ℂ)} {k l : ℤ} {φ : ℂ → ℂ} :
    IsAutomorphicForm Ω G k l φ ↔
      ∀ σ ∈ G, ∀ w ∈ Ω, φ (σ w) * deriv σ w ^ k * star (deriv σ w) ^ l = φ w := by rfl

/-- The zero function is a Kleinian automorphic form of every weight $(2k, 2\ell)$. -/
theorem isAutomorphicForm_zero (Ω : Set ℂ) (G : Set (ℂ → ℂ)) (k l : ℤ) :
    IsAutomorphicForm Ω G k l 0 := by
  intro σ _ w _
  simp

/-- Sum of two Kleinian automorphic forms of equal weight. -/
theorem IsAutomorphicForm.add {Ω : Set ℂ} {G : Set (ℂ → ℂ)} {k l : ℤ} {φ₁ φ₂ : ℂ → ℂ}
    (h₁ : IsAutomorphicForm Ω G k l φ₁) (h₂ : IsAutomorphicForm Ω G k l φ₂) :
    IsAutomorphicForm Ω G k l (φ₁ + φ₂) := by
  intro σ hσ w hw
  simp only [Pi.add_apply]
  calc
    (φ₁ (σ w) + φ₂ (σ w)) * deriv σ w ^ k * star (deriv σ w) ^ l
        = φ₁ (σ w) * deriv σ w ^ k * star (deriv σ w) ^ l +
            φ₂ (σ w) * deriv σ w ^ k * star (deriv σ w) ^ l := by ring
    _ = φ₁ w + φ₂ w := by rw [h₁ σ hσ w hw, h₂ σ hσ w hw]

/-- Negation of a Kleinian automorphic form preserves its weight. -/
theorem IsAutomorphicForm.neg {Ω : Set ℂ} {G : Set (ℂ → ℂ)} {k l : ℤ} {φ : ℂ → ℂ}
    (hφ : IsAutomorphicForm Ω G k l φ) : IsAutomorphicForm Ω G k l (-φ) := by
  intro σ hσ w hw
  simp only [Pi.neg_apply, neg_mul]
  rw [hφ σ hσ w hw]

/-- Difference of two Kleinian automorphic forms of equal weight. -/
theorem IsAutomorphicForm.sub {Ω : Set ℂ} {G : Set (ℂ → ℂ)} {k l : ℤ} {φ₁ φ₂ : ℂ → ℂ}
    (h₁ : IsAutomorphicForm Ω G k l φ₁) (h₂ : IsAutomorphicForm Ω G k l φ₂) :
    IsAutomorphicForm Ω G k l (φ₁ - φ₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Constant scalar multiples preserve Kleinian automorphic weights. -/
theorem IsAutomorphicForm.smul {Ω : Set ℂ} {G : Set (ℂ → ℂ)} {k l : ℤ} {φ : ℂ → ℂ}
    (c : ℂ) (hφ : IsAutomorphicForm Ω G k l φ) : IsAutomorphicForm Ω G k l (c • φ) := by
  intro σ hσ w hw
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [← mul_assoc (φ (σ w)), hφ σ hσ w hw]

/-- Complex conjugation swaps Kleinian weights $(k, \ell) \mapsto (\ell, k)$. -/
theorem IsAutomorphicForm.star {Ω : Set ℂ} {G : Set (ℂ → ℂ)} {k l : ℤ} {φ : ℂ → ℂ}
    (hφ : IsAutomorphicForm Ω G k l φ) :
    IsAutomorphicForm Ω G l k (fun w ↦ star (φ w)) := by
  intro σ hσ w hw
  have hconj := congrArg Star.star (hφ σ hσ w hw)
  simp only [star_mul, star_zpow₀, star_star] at hconj
  calc
    Star.star (φ (σ w)) * deriv σ w ^ l * Star.star (deriv σ w) ^ k
        = (Star.star (deriv σ w) ^ k * deriv σ w ^ l) * Star.star (φ (σ w)) := by ring
    _ = Star.star (φ w) := by rw [← hconj]; ring

/-- Product of Kleinian automorphic forms (when `deriv σ w ≠ 0` on `Ω`) adds their weights. -/
theorem IsAutomorphicForm.mul {Ω : Set ℂ} {G : Set (ℂ → ℂ)} {k₁ l₁ k₂ l₂ : ℤ}
    {φ₁ φ₂ : ℂ → ℂ} (h₁ : IsAutomorphicForm Ω G k₁ l₁ φ₁) (h₂ : IsAutomorphicForm Ω G k₂ l₂ φ₂)
    (hd : ∀ σ ∈ G, ∀ w ∈ Ω, deriv σ w ≠ 0) :
    IsAutomorphicForm Ω G (k₁ + k₂) (l₁ + l₂) (φ₁ * φ₂) := by
  intro σ hσ w hw
  have hJ : deriv σ w ≠ 0 := hd σ hσ w hw
  have hJs : Star.star (deriv σ w) ≠ 0 := star_ne_zero.mpr hJ
  simp only [Pi.mul_apply, zpow_add₀ hJ, zpow_add₀ hJs]
  calc
    φ₁ (σ w) * φ₂ (σ w) * (deriv σ w ^ k₁ * deriv σ w ^ k₂) *
          (Star.star (deriv σ w) ^ l₁ * Star.star (deriv σ w) ^ l₂)
        = (φ₁ (σ w) * deriv σ w ^ k₁ * Star.star (deriv σ w) ^ l₁) *
            (φ₂ (σ w) * deriv σ w ^ k₂ * Star.star (deriv σ w) ^ l₂) := by ring
    _ = φ₁ w * φ₂ w := by rw [h₁ σ hσ w hw, h₂ σ hσ w hw]

/-- Quotient of Kleinian automorphic forms with nonvanishing derivative and denominator subtracts
their weights. -/
theorem IsAutomorphicForm.div {Ω : Set ℂ} {G : Set (ℂ → ℂ)} {k₁ l₁ k₂ l₂ : ℤ}
    {φ₁ φ₂ : ℂ → ℂ} (h₁ : IsAutomorphicForm Ω G k₁ l₁ φ₁) (h₂ : IsAutomorphicForm Ω G k₂ l₂ φ₂)
    (hd : ∀ σ ∈ G, ∀ w ∈ Ω, deriv σ w ≠ 0)
    (h₂nz : ∀ σ ∈ G, ∀ w ∈ Ω, φ₂ (σ w) ≠ 0) :
    IsAutomorphicForm Ω G (k₁ - k₂) (l₁ - l₂) (φ₁ / φ₂) := by
  intro σ hσ w hw
  have hJ : deriv σ w ≠ 0 := hd σ hσ w hw
  have hJs : Star.star (deriv σ w) ≠ 0 := star_ne_zero.mpr hJ
  have h2σ : φ₂ (σ w) ≠ 0 := h₂nz σ hσ w hw
  have h2w : φ₂ w ≠ 0 := by
    rw [← h₂ σ hσ w hw]
    exact mul_ne_zero (mul_ne_zero h2σ (zpow_ne_zero k₂ hJ)) (zpow_ne_zero l₂ hJs)
  simp only [Pi.div_apply, zpow_sub₀ hJ, zpow_sub₀ hJs]
  have e1 := h₁ σ hσ w hw
  have e2 := h₂ σ hσ w hw
  calc
    φ₁ (σ w) / φ₂ (σ w) * (deriv σ w ^ k₁ / deriv σ w ^ k₂) *
          (Star.star (deriv σ w) ^ l₁ / Star.star (deriv σ w) ^ l₂)
        = (φ₁ (σ w) * deriv σ w ^ k₁ * Star.star (deriv σ w) ^ l₁) /
            (φ₂ (σ w) * deriv σ w ^ k₂ * Star.star (deriv σ w) ^ l₂) := by
            field_simp [h2σ, zpow_ne_zero k₂ hJ, zpow_ne_zero l₂ hJs]
    _ = φ₁ w / φ₂ w := by rw [e1, e2]

/-- Complex vector space of weight-$(2k, 2\ell)$ Kleinian automorphic forms on `Ω` for `G`. -/
def automorphicFormSubmodule (Ω : Set ℂ) (G : Set (ℂ → ℂ)) (k l : ℤ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {φ | IsAutomorphicForm Ω G k l φ}
  zero_mem' := isAutomorphicForm_zero Ω G k l
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ hφ := hφ.smul c

/-- Membership characterization for `Fuchsian.Kleinian.automorphicFormSubmodule`. -/
@[simp, grind =]
theorem mem_automorphicFormSubmodule (Ω : Set ℂ) (G : Set (ℂ → ℂ)) (k l : ℤ) (φ : ℂ → ℂ) :
    φ ∈ automorphicFormSubmodule Ω G k l ↔ IsAutomorphicForm Ω G k l φ := by rfl

/-- Complex derivative of a map `J : ℍ → ℂ` at `z : ℍ`, read through `UpperHalfPlane.ofComplex`.
-/
def uhpDeriv (J : ℍ → ℂ) (z : ℍ) : ℂ :=
  deriv (fun w : ℂ ↦ J (ofComplex w)) (z : ℂ)

/-- Definitional unfolding of `Fuchsian.Kleinian.uhpDeriv`. -/
theorem uhpDeriv_def (J : ℍ → ℂ) (z : ℍ) :
    uhpDeriv J z = deriv (fun w : ℂ ↦ J (ofComplex w)) (z : ℂ) := by rfl

/-- For a map `f : ℂ → ℂ` restricted to `ℍ`, `uhpDeriv` agrees with `deriv f`. -/
@[simp]
theorem uhpDeriv_comp_coe (f : ℂ → ℂ) (z : ℍ) :
    uhpDeriv (fun w : ℍ ↦ f (w : ℂ)) z = deriv f (z : ℂ) := by
  have hev : (fun w : ℂ ↦ f ((ofComplex w : ℍ) : ℂ)) =ᶠ[𝓝 (z : ℂ)] f := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.2] with w hw
    rw [ofComplex_apply_of_im_pos hw]
  rw [uhpDeriv_def, hev.deriv_eq]

/-- **Weight-$(2k, 2\ell)$ pullback** of a planar form $\varphi : \mathbb{C} \to \mathbb{C}$
along $J : \mathbb{H} \to \mathbb{C}$, defined by
$(J^* \varphi)(z) = \varphi(J(z))\, (J'(z))^k\, (\overline{J'(z)})^\ell$. -/
def uhpPullback (k l : ℤ) (J : ℍ → ℂ) (φ : ℂ → ℂ) (z : ℍ) : ℂ :=
  φ (J z) * uhpDeriv J z ^ k * star (uhpDeriv J z) ^ l

/-- Function-level unfolding of `Fuchsian.Kleinian.uhpPullback`. -/
theorem uhpPullback_def (k l : ℤ) (J : ℍ → ℂ) (φ : ℂ → ℂ) :
    uhpPullback k l J φ = fun z ↦ φ (J z) * uhpDeriv J z ^ k * star (uhpDeriv J z) ^ l := by rfl

/-- Pointwise evaluation of `Fuchsian.Kleinian.uhpPullback`. -/
@[simp, grind =]
theorem uhpPullback_apply (k l : ℤ) (J : ℍ → ℂ) (φ : ℂ → ℂ) (z : ℍ) :
    uhpPullback k l J φ z = φ (J z) * uhpDeriv J z ^ k * star (uhpDeriv J z) ^ l := by rfl

/-- **Equivariant holomorphic chain rule** for $J : \mathbb{H} \to \mathbb{C}$ satisfying
$J(\gamma \cdot w) = \sigma(J(w))$ on $\mathbb{H}$:
$J'(\gamma \cdot z)\, \gamma'(z) = \sigma'(J(z))\, J'(z)$. -/
theorem uhpDeriv_equivariant_chain {J : ℍ → ℂ} {γ : PSL(2, ℝ)} {σ : ℂ → ℂ} {z : ℍ}
    (hJz : DifferentiableAt ℂ (fun w : ℂ ↦ J (ofComplex w)) (z : ℂ))
    (hJγz : DifferentiableAt ℂ (fun w : ℂ ↦ J (ofComplex w)) ((γ • z : ℍ) : ℂ))
    (hσ : DifferentiableAt ℂ σ (J z))
    (heq : ∀ w : ℍ, J (γ • w) = σ (J w)) :
    uhpDeriv J (γ • z) * automorphicFactor2 γ z = deriv σ (J z) * uhpDeriv J z := by
  have hev : (fun w : ℂ ↦ J (ofComplex ((γ • ofComplex w : ℍ) : ℂ))) =ᶠ[𝓝 (z : ℂ)]
      fun w : ℂ ↦ σ (J (ofComplex w)) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.2] with w _
    rw [ofComplex_apply, heq]
  have hL : HasDerivAt (fun w : ℂ ↦ J (ofComplex ((γ • ofComplex w : ℍ) : ℂ)))
      (uhpDeriv J (γ • z) * automorphicFactor2 γ z) (z : ℂ) := by
    have hg := (Matrix.ProjectiveSpecialLinearGroup.hasStrictDerivAt_coe_smul γ z).hasDerivAt
    exact hJγz.hasDerivAt.comp_of_eq (z : ℂ) hg (by rw [ofComplex_apply])
  have hR : HasDerivAt (fun w : ℂ ↦ σ (J (ofComplex w)))
      (deriv σ (J z) * uhpDeriv J z) (z : ℂ) := by
    have hJz' : HasDerivAt (fun w : ℂ ↦ J (ofComplex w)) (uhpDeriv J z) (z : ℂ) :=
      hJz.hasDerivAt
    exact hσ.hasDerivAt.comp_of_eq (z : ℂ) hJz' (by rw [ofComplex_apply])
  rw [← hL.deriv, hev.deriv_eq, hR.deriv]

/-- **Equivariant pullback of Kleinian automorphic forms (integer weights)**: pulling back a
weight-$(2k, 2\ell)$ Kleinian form $\varphi$ on $\Omega$ along a holomorphic equivariant covering
map $J : \mathbb{H} \to \Omega$ with nowhere-vanishing derivative yields a weight-$(2k, 2\ell)$
Fuchsian automorphic form on $\mathbb{H}$. -/
theorem isAutomorphicForm_uhpPullback {Ω : Set ℂ} {G : Set (ℂ → ℂ)} {Γ : Subgroup PSL(2, ℝ)}
    {k l : ℤ} {φ : ℂ → ℂ} {J : ℍ → ℂ}
    (hφ : IsAutomorphicForm Ω G k l φ)
    (hJ_mem : ∀ z : ℍ, J z ∈ Ω)
    (hJ_diff : ∀ z : ℍ, DifferentiableAt ℂ (fun w : ℂ ↦ J (ofComplex w)) (z : ℂ))
    (hJ_ne : ∀ z : ℍ, uhpDeriv J z ≠ 0)
    (hJ_equiv : ∀ γ ∈ Γ, ∃ σ ∈ G,
      (∀ z : ℍ, DifferentiableAt ℂ σ (J z)) ∧ ∀ z : ℍ, J (γ • z) = σ (J z)) :
    Fuchsian.IsAutomorphicForm Γ k l (uhpPullback k l J φ) := by
  intro γ hγ z
  obtain ⟨σ, hσG, hσ_diff, heq⟩ := hJ_equiv γ hγ
  have hchain := uhpDeriv_equivariant_chain (hJ_diff z) (hJ_diff (γ • z)) (hσ_diff z) heq
  have hL_ne : uhpDeriv J (γ • z) * automorphicFactor2 γ z ≠ 0 :=
    mul_ne_zero (hJ_ne (γ • z)) (smulDeriv_ne_zero γ z)
  have hR_ne : deriv σ (J z) * uhpDeriv J z ≠ 0 := hchain ▸ hL_ne
  have hσ_ne : deriv σ (J z) ≠ 0 := left_ne_zero_of_mul hR_ne
  have hchain_star : star (uhpDeriv J (γ • z)) * star (automorphicFactor2 γ z) =
      star (deriv σ (J z)) * star (uhpDeriv J z) := by
    calc
      star (uhpDeriv J (γ • z)) * star (automorphicFactor2 γ z)
          = star (automorphicFactor2 γ z * uhpDeriv J (γ • z)) := (star_mul _ _).symm
      _ = star (uhpDeriv J (γ • z) * automorphicFactor2 γ z) := by rw [mul_comm]
      _ = star (deriv σ (J z) * uhpDeriv J z) := by rw [hchain]
      _ = star (deriv σ (J z)) * star (uhpDeriv J z) := by rw [star_mul, mul_comm]
  rw [uhpPullback_apply, uhpPullback_apply, heq z]
  calc
    φ (σ (J z)) * uhpDeriv J (γ • z) ^ k * star (uhpDeriv J (γ • z)) ^ l *
          automorphicFactor2 γ z ^ k * star (automorphicFactor2 γ z) ^ l
        = φ (σ (J z)) * (uhpDeriv J (γ • z) * automorphicFactor2 γ z) ^ k *
            (star (uhpDeriv J (γ • z)) * star (automorphicFactor2 γ z)) ^ l := by
            rw [mul_zpow, mul_zpow]; ring
    _ = φ (σ (J z)) * (deriv σ (J z) * uhpDeriv J z) ^ k *
          (star (deriv σ (J z)) * star (uhpDeriv J z)) ^ l := by rw [hchain, hchain_star]
    _ = (φ (σ (J z)) * deriv σ (J z) ^ k * star (deriv σ (J z)) ^ l) *
          uhpDeriv J z ^ k * star (uhpDeriv J z) ^ l := by
          rw [mul_zpow, mul_zpow]; ring
    _ = φ (J z) * uhpDeriv J z ^ k * star (uhpDeriv J z) ^ l := by
          rw [hφ σ hσG (J z) (hJ_mem z)]

/-- **Equivariant pullback of Kleinian automorphic forms (nonnegative weights)**: for natural
weights $(k, \ell) \in \mathbb{N}^2$, equivariant pullback requires no nonvanishing assumption on
`uhpDeriv J`. -/
theorem isAutomorphicForm_uhpPullback_nat {Ω : Set ℂ} {G : Set (ℂ → ℂ)}
    {Γ : Subgroup PSL(2, ℝ)} {k l : ℕ} {φ : ℂ → ℂ} {J : ℍ → ℂ}
    (hφ : IsAutomorphicForm Ω G k l φ)
    (hJ_mem : ∀ z : ℍ, J z ∈ Ω)
    (hJ_diff : ∀ z : ℍ, DifferentiableAt ℂ (fun w : ℂ ↦ J (ofComplex w)) (z : ℂ))
    (hJ_equiv : ∀ γ ∈ Γ, ∃ σ ∈ G,
      (∀ z : ℍ, DifferentiableAt ℂ σ (J z)) ∧ ∀ z : ℍ, J (γ • z) = σ (J z)) :
    Fuchsian.IsAutomorphicForm Γ k l (uhpPullback k l J φ) := by
  intro γ hγ z
  obtain ⟨σ, hσG, hσ_diff, heq⟩ := hJ_equiv γ hγ
  have hchain := uhpDeriv_equivariant_chain (hJ_diff z) (hJ_diff (γ • z)) (hσ_diff z) heq
  have hchain_star : star (uhpDeriv J (γ • z)) * star (automorphicFactor2 γ z) =
      star (deriv σ (J z)) * star (uhpDeriv J z) := by
    calc
      star (uhpDeriv J (γ • z)) * star (automorphicFactor2 γ z)
          = star (automorphicFactor2 γ z * uhpDeriv J (γ • z)) := (star_mul _ _).symm
      _ = star (uhpDeriv J (γ • z) * automorphicFactor2 γ z) := by rw [mul_comm]
      _ = star (deriv σ (J z) * uhpDeriv J z) := by rw [hchain]
      _ = star (deriv σ (J z)) * star (uhpDeriv J z) := by rw [star_mul, mul_comm]
  rw [uhpPullback_apply, uhpPullback_apply, heq z]
  norm_cast
  calc
    φ (σ (J z)) * uhpDeriv J (γ • z) ^ k * star (uhpDeriv J (γ • z)) ^ l *
          automorphicFactor2 γ z ^ k * star (automorphicFactor2 γ z) ^ l
        = φ (σ (J z)) * (uhpDeriv J (γ • z) * automorphicFactor2 γ z) ^ k *
            (star (uhpDeriv J (γ • z)) * star (automorphicFactor2 γ z)) ^ l := by
            rw [mul_pow, mul_pow]; ring
    _ = φ (σ (J z)) * (deriv σ (J z) * uhpDeriv J z) ^ k *
          (star (deriv σ (J z)) * star (uhpDeriv J z)) ^ l := by rw [hchain, hchain_star]
    _ = (φ (σ (J z)) * deriv σ (J z) ^ k * star (deriv σ (J z)) ^ l) *
          uhpDeriv J z ^ k * star (uhpDeriv J z) ^ l := by
          rw [mul_pow, mul_pow]; ring
    _ = φ (J z) * uhpDeriv J z ^ k * star (uhpDeriv J z) ^ l := by
          have hσ_eq := hφ σ hσG (J z) (hJ_mem z)
          norm_cast at hσ_eq
          rw [hσ_eq]

end Kleinian

/-! ### 4. Non-Vacuity Witnesses -/

section Witnesses

/-- **Full-group non-vacuity witness**: the Poincaré density defines a nonvanishing weight-$(2, 2)$
automorphic form for all of $\mathrm{PSL}_2(\mathbb{R})$, taking value `1` at `UpperHalfPlane.I`. -/
theorem isAutomorphicForm_poincareDensity_witness :
    IsAutomorphicForm (⊤ : Subgroup PSL(2, ℝ)) 1 1 (fun z ↦ (poincareDensity z : ℂ)) ∧
      (poincareDensity UpperHalfPlane.I : ℂ) = 1 := by
  refine ⟨isAutomorphicForm_poincareDensity ⊤, ?_⟩
  simp [poincareDensity_def]

/-- **Parabolic subgroup witness**: every constant function is an automorphic form of arbitrary
weight $(2k, 2\ell)$ for any parabolic translation subgroup $\langle z \mapsto z + w \rangle \le
\mathrm{PSL}_2(\mathbb{R})$. -/
theorem isAutomorphicForm_const_zpowers_upperRightHom (w : ℝ) (k l : ℤ) (c : ℂ) :
    IsAutomorphicForm (Subgroup.zpowers (upperRightHom w)) k l (fun _ : ℍ ↦ c) := by
  intro γ hγ z
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hγ
  have hpow : upperRightHom w ^ n = upperRightHom (n • w) :=
    (AddChar.map_zsmul_eq_zpow upperRightHom n w).symm
  change c * smulDeriv (upperRightHom w ^ n) z ^ k *
      star (smulDeriv (upperRightHom w ^ n) z) ^ l = c
  rw [hpow, TauCeti.UpperHalfPlane.smulDeriv_upperRightHom, one_zpow, star_one, one_zpow,
    mul_one, mul_one]

/-- **Kleinian translation witness**: every constant function is a weight-$(2k, 2\ell)$ Kleinian
automorphic form for the planar translation `z ↦ z + w` on `Set.univ`. -/
theorem Kleinian.isAutomorphicForm_const_translation (w : ℂ) (k l : ℤ) (c : ℂ) :
    Kleinian.IsAutomorphicForm Set.univ {fun z : ℂ ↦ z + w} k l (fun _ : ℂ ↦ c) := by
  intro σ hσ z _
  rcases Set.mem_singleton_iff.mp hσ with rfl
  have hd : deriv (fun u : ℂ ↦ u + w) z = 1 := by
    rw [deriv_add_const, deriv_id'']
  rw [hd, one_zpow, star_one, one_zpow, mul_one, mul_one]

end Witnesses

end Fuchsian
